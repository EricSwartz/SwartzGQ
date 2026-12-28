import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonexistence of generalized quadrangles of order (s, s² − s) for s ≥ 3
Eric Swartz, revised ten-page manuscript GQnonexistence(2).pdf, 28 December 2026. Lean and mathlib v4.19.0.

The public statements in the point-line model are Swartz.theorem_1_1,
Swartz.dual_theorem_1_1 and Swartz.corollary_1_2. See Swartz.IsGQ for
the hypotheses. In the projection argument G.cone p is the closed p-perp,
G.Root p f means f belongs to R_p, and G.D p q f denotes D_q f at base p.
The general argument is independent of the optional small examples.
See F_at_root for the unrestricted Lemma 2.3(iv), D_cross for the evaluation
at p in Lemma 2.6(ii), and cone_product for Equation (1) on page 9.

This file adapts the earlier GQNonexistence.lean and the point-count
calculation in GQTriadMoments.lean supplied in the author's project.
-/

/-!
## Incidence and two double counts

Lines are their point sets. All sums used for the projection argument are rational.
No assumptions on the point graph, its spectrum or the total number of points
are needed.
-/

open Finset

/-- A generalized quadrangle of order (s,t) on P. We impose nonemptiness and
finiteness of P in the nonexistence theorem. -/
structure GQ (P : Type*) [DecidableEq P] (s t : ℕ) where
  lines : Finset (Finset P)
  size : ∀ L ∈ lines, L.card = s + 1
  degree : ∀ p : P, (lines.filter (p ∈ ·)).card = t + 1
  unique : ∀ L ∈ lines, ∀ M ∈ lines, ∀ x y : P, x ≠ y →
    x ∈ L → y ∈ L → x ∈ M → y ∈ M → L = M
  foot : ∀ L ∈ lines, ∀ x : P, x ∉ L →
    ∃! y, y ∈ L ∧ ∃ M ∈ lines, x ∈ M ∧ y ∈ M

namespace GQ

variable {P : Type*} [DecidableEq P] {s t : ℕ} (G : GQ P s t)

/-- The lines through a point. -/
def pencil (p : P) := G.lines.filter (p ∈ ·)

/-- Closed neighborhood in the collinearity graph. -/
def cone (p : P) := (G.pencil p).biUnion id

lemma mem_cone {x p : P} :
    x ∈ G.cone p ↔ ∃ L ∈ G.lines, p ∈ L ∧ x ∈ L := by
  simp [cone, pencil, and_assoc]

lemma cone_symm {x p : P} : x ∈ G.cone p ↔ p ∈ G.cone x := by
  simp only [mem_cone, and_comm (a := x ∈ _) (b := p ∈ _)]

lemma on_line (p : P) : ∃ L ∈ G.lines, p ∈ L := by
  obtain ⟨L,hL⟩ := card_pos.mp (show 0 < (G.pencil p).card by
    rw [pencil, G.degree]; exact Nat.succ_pos _)
  exact ⟨L, mem_filter.mp hL⟩

@[simp] lemma apex (p : P) : p ∈ G.cone p := by
  obtain ⟨L,hL,h⟩ := G.on_line p
  exact G.mem_cone.mpr ⟨L,hL,h,h⟩

lemma line_subset {L : Finset P} {p : P} (hL : L ∈ G.lines) (hp : p ∈ L) :
    L ⊆ G.cone p := fun _ hx => G.mem_cone.mpr ⟨L,hL,hp,hx⟩

lemma one_foot {L : Finset P} {p : P} (hL : L ∈ G.lines) (hp : p ∉ L) :
    ∃ y, L ∩ G.cone p = {y} := by
  obtain ⟨y,hy,hu⟩ := G.foot L hL p hp
  refine ⟨y, ?_⟩
  ext z
  rw [mem_inter, mem_cone, mem_singleton]
  exact ⟨hu z, fun h => h.symm ▸ hy⟩

lemma adjacent_inter {L : Finset P} {p x : P} (hL : L ∈ G.lines)
    (hp : p ∈ L) (hx : x ∈ L) (hne : p ≠ x) :
    G.cone p ∩ G.cone x = L := by
  apply Subset.antisymm _ (subset_inter (G.line_subset hL hp) (G.line_subset hL hx))
  intro z hz
  by_contra hn
  obtain ⟨_,_,hu⟩ := G.foot L hL z hn
  obtain ⟨hzp,hzx⟩ := mem_inter.mp hz
  exact hne ((hu p ⟨hp,G.mem_cone.mp (G.cone_symm.mp hzp)⟩).trans
    (hu x ⟨hx,G.mem_cone.mp (G.cone_symm.mp hzx)⟩).symm)

lemma line_weight {L : Finset P} (hL : L ∈ G.lines) (p : P) :
    (∑ x ∈ L, if x ∈ G.cone p then (1:ℚ) else 0) =
      1 + if p ∈ L then (s:ℚ) else 0 := by
  rw [sum_ite_mem L (G.cone p) (fun _ => (1:ℚ))]
  by_cases hp : p ∈ L
  · rw [inter_eq_left.mpr (G.line_subset hL hp), if_pos hp, sum_const, G.size L hL]
    simp [add_comm]
  · obtain ⟨y,hy⟩ := G.one_foot hL hp
    simp [hy,hp]

lemma pencil_count (p x : P) :
    (((G.pencil p).filter (x ∈ ·)).card : ℚ) =
      (if x ∈ G.cone p then 1 else 0) + if x = p then (t:ℚ) else 0 := by
  by_cases he : x = p
  · subst x
    simp [pencil, filter_filter, G.degree, add_comm]
  rw [if_neg he, add_zero]
  by_cases hx : x ∈ G.cone p
  · obtain ⟨L,hL,hp,hlx⟩ := G.mem_cone.mp hx
    have h : (G.pencil p).filter (x ∈ ·) = {L} := by
      ext M
      simp only [pencil, mem_filter, mem_singleton]
      exact ⟨fun h => G.unique M h.1.1 L hL x p he h.2 h.1.2 hlx hp,
        fun h => h.symm ▸ And.intro (And.intro hL hp) hlx⟩
    simp [h,hx]
  · have h : (G.pencil p).filter (x ∈ ·) = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro M hM
      simp only [pencil, mem_filter] at hM
      exact hx (G.mem_cone.mpr ⟨M,hM.1.1,hM.1.2,hM.2⟩)
    simp [h,hx]

variable [Fintype P]

lemma incidence_sum (F : Finset (Finset P)) (f : P → ℚ) :
    (∑ L ∈ F, ∑ x ∈ L, f x) = ∑ x, ((F.filter (x ∈ ·)).card : ℚ) * f x := by
  calc
    _ = ∑ L ∈ F, ∑ x : P, if x ∈ L then f x else 0 := by simp [sum_ite_mem]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← sum_filter, sum_const, nsmul_eq_mul]

lemma pencil_sum (p : P) (f : P → ℚ) :
    (∑ L ∈ G.pencil p, ∑ x ∈ L, f x) =
      (∑ x ∈ G.cone p, f x) + t * f p := by
  rw [incidence_sum]
  simp_rw [G.pencil_count, add_mul, ite_mul, one_mul, zero_mul]
  rw [sum_add_distrib, sum_ite_mem, univ_inter]
  simp

lemma cone_size (p : P) :
    ((G.cone p).card : ℚ) = 1 + s * ((t:ℚ) + 1) := by
  have h := G.pencil_sum p (fun _ => 1)
  have h' : (∑ L ∈ G.pencil p, ∑ _x ∈ L, (1:ℚ)) =
      ∑ _L ∈ G.pencil p, ((s:ℚ)+1) := by
    refine sum_congr rfl fun L hL => ?_
    simp [G.size L (mem_filter.mp hL).1]
  rw [h'] at h
  simp only [sum_const, nsmul_eq_mul, pencil, G.degree, Nat.cast_add, Nat.cast_one] at h
  linarith

lemma distant_size {a p : P} (hap : a ∉ G.cone p) :
    ((G.cone a ∩ G.cone p).card : ℚ) = t + 1 := by
  have h := G.pencil_sum a (fun x => if x ∈ G.cone p then 1 else 0)
  have h' : (∑ L ∈ G.pencil a, ∑ x ∈ L, if x ∈ G.cone p then (1:ℚ) else 0) =
      ∑ _L ∈ G.pencil a, (1:ℚ) := by
    refine sum_congr rfl fun L hL => ?_
    obtain ⟨hl,ha⟩ := mem_filter.mp hL
    have hp : p ∉ L := fun hp => hap (G.line_subset hl hp ha)
    rw [G.line_weight hl, if_neg hp, add_zero]
  rw [h', if_neg hap, sum_ite_mem (G.cone a) (G.cone p) (fun _ => (1:ℚ))] at h
  simpa [pencil, G.degree] using h.symm

/-- Each point off L occurs once. Each point of L occurs s+1 times. -/
lemma along_line {L : Finset P} (hL : L ∈ G.lines) (f : P → ℚ) :
    (∑ a ∈ L, ∑ x ∈ G.cone a, f x) = (∑ x, f x) + s * ∑ x ∈ L, f x := by
  calc
    _ = ∑ a ∈ L, ∑ x : P, (if a ∈ G.cone x then (1:ℚ) else 0) * f x := by
      refine sum_congr rfl fun a _ => ?_
      simp only [ite_mul, one_mul, zero_mul]
      simp_rw [show ∀ x, a ∈ G.cone x ↔ x ∈ G.cone a from fun _ => G.cone_symm]
      rw [sum_ite_mem, univ_inter]
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_mul, G.line_weight hL, add_mul, one_mul, ite_mul, zero_mul]
      rw [sum_add_distrib, sum_ite_mem, univ_inter, mul_sum]

end GQ

/-!
## Projection onto functions vanishing on a cone

When t = s(s-1), the elementary kernel e is scaled by s² and F by s.
Consequently the reproducing kernel K on a root space is scaled by s³.
-/
open Finset

namespace GQ

variable {P : Type*} [DecidableEq P] {s t : ℕ} (G : GQ P s t)

/-- Functions with zero sum on every line. -/
def Balanced (f : P → ℚ) : Prop := ∀ L ∈ G.lines, ∑ x ∈ L, f x = 0

/-- The root space at p. -/
structure Root (p : P) (f : P → ℚ) : Prop where
  bal : G.Balanced f
  zero : ∀ x ∈ G.cone p, f x = 0

/-- Column of the scaled projector onto balanced functions. -/
def e (p x : P) : ℚ :=
  (if p = x then (s:ℚ) else 0) - (if x ∈ G.cone p then 1 else 0) + 1 / (s + 1 : ℚ)

/-- Lemma 2.2(i). -/
lemma e_bal (p : P) : G.Balanced (G.e p) := by
  intro L hL
  unfold e
  rw [sum_add_distrib, sum_sub_distrib, G.line_weight hL, sum_const, G.size L hL,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, sum_ite_eq L p (fun _ => (s:ℚ))]
  have hn : (s:ℚ) + 1 ≠ 0 := by positivity
  field_simp

/-- On balanced functions F a is s times orthogonal projection to the root space at a. -/
def F (a : P) (f : P → ℚ) (x : P) : ℚ :=
  s * f x - (∑ y ∈ G.cone a, f y * G.e y x) + ((s:ℚ)-1) * f a * G.e a x

def K (a p : P) : P → ℚ := G.F a (G.e p)

lemma F_bal {f : P → ℚ} (hf : G.Balanced f) (a : P) : G.Balanced (G.F a f) := by
  intro L hL
  unfold F
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hf L hL, sum_comm,
    ← mul_sum, G.e_bal a L hL]
  simp_rw [← mul_sum, fun y => G.e_bal y L hL, mul_zero, sum_const_zero]
  ring

/-- Lemma 2.3(iii) on the target subspace. -/
lemma F_fixes {p : P} {f : P → ℚ} (hf : G.Root p f) : G.F p f = (s:ℚ) • f := by
  funext x
  rw [F, hf.zero p (G.apex p), sum_eq_zero (fun y hy => by rw [hf.zero y hy, zero_mul])]
  simp

variable [Fintype P]

/-- Ordinary rational dot product on the point set. -/
def pair (f g : P → ℚ) : ℚ := ∑ x, f x * g x

omit [DecidableEq P] in
lemma pair_comm (f g : P → ℚ) : pair f g = pair g f := by
  unfold pair
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Lemma 2.1(i). -/
lemma total_zero {f : P → ℚ} (hf : G.Balanced f) : ∑ x, f x = 0 := by
  have h : (∑ L ∈ G.lines, ∑ x ∈ L, f x) = 0 := sum_eq_zero hf
  rw [incidence_sum] at h
  simp_rw [G.degree, Nat.cast_add, Nat.cast_one, ← mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

/-- Lemma 2.1(ii) for general t. -/
lemma cone_sum {f : P → ℚ} (hf : G.Balanced f) (a : P) :
    ∑ y ∈ G.cone a, f y = -(t:ℚ) * f a := by
  have h := G.pencil_sum a f
  rw [sum_eq_zero (s := G.pencil a) (fun L hL => hf L (mem_filter.mp hL).1)] at h
  linarith

variable (ht : (t:ℚ) = s * ((s:ℚ)-1))

include ht in
/-- Lemma 2.2(ii). -/
lemma e_pair {g : P → ℚ} (hg : G.Balanced g) (y : P) :
    pair (G.e y) g = (s:ℚ)^2 * g y := by
  unfold pair e
  simp only [add_mul, sub_mul, ite_mul, zero_mul, one_mul]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, G.total_zero hg,
    sum_ite_mem, univ_inter, G.cone_sum hg, sum_ite_eq, if_pos (mem_univ _), ht]
  ring

include ht in
/-- Lemma 2.3(ii). -/
lemma F_pair (a : P) (f : P → ℚ) {g : P → ℚ} (hg : G.Balanced g) :
    pair (G.F a f) g = s * pair f g - (s:ℚ)^2 * (∑ y ∈ G.cone a, f y * g y)
      + (s:ℚ)^2 * ((s:ℚ)-1) * f a * g a := by
  unfold pair F
  simp only [add_mul, sub_mul, sum_mul, mul_assoc, sum_add_distrib, sum_sub_distrib]
  rw [sum_comm (s := univ) (t := G.cone a)]
  have hh (y : P) : (∑ x, G.e y x * g x) = (s:ℚ)^2 * g y := G.e_pair ht hg y
  simp_rw [← mul_sum, hh]
  have heq : (∑ y ∈ G.cone a, f y * ((s:ℚ)^2 * g y)) =
      (s:ℚ)^2 * ∑ y ∈ G.cone a, f y * g y := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [heq]
  ring

/- Lemma 2.3(i). Evaluation by closed neighborhoods. -/
include ht in
lemma F_eval (a x : P) {f : P → ℚ} (hf : G.Balanced f) :
    G.F a f x = s * f x - (if x ∈ G.cone a then s * f x else 0)
      + (∑ y ∈ G.cone a ∩ G.cone x, f y)
      + ((s:ℚ)-1) * f a * ((if a = x then (s:ℚ) else 0) -
        (if x ∈ G.cone a then 1 else 0) + 1) := by
  have hex : (∑ y ∈ G.cone a, f y * G.e y x) =
      (if x ∈ G.cone a then s * f x else 0) -
      (∑ y ∈ G.cone a ∩ G.cone x, f y) + (∑ y ∈ G.cone a, f y) * (1 / (s + 1 : ℚ)) := by
    unfold e
    simp only [mul_add, mul_sub, mul_ite, mul_zero, mul_one, sum_add_distrib, sum_sub_distrib]
    simp_rw [show ∀ y, x ∈ G.cone y ↔ y ∈ G.cone x from fun _ => G.cone_symm]
    rw [sum_ite_mem, ← sum_mul, sum_ite_eq', mul_comm (f x)]
    simp only [G.cone_symm (x := a) (p := x)]
  rw [F, hex, G.cone_sum hf, ht, e]
  have hn : (s:ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

include ht in
/-- Lemma 2.3(iii). -/
lemma F_root (a : P) {f : P → ℚ} (hf : G.Balanced f) : G.Root a (G.F a f) := by
  refine ⟨G.F_bal hf a, ?_⟩
  intro x hx
  rw [G.F_eval ht a x hf, if_pos hx, if_pos hx]
  by_cases h : a = x
  · subst x
    rw [inter_self, G.cone_sum hf, ht, if_pos rfl]
    ring
  · obtain ⟨L,hL,ha,hx'⟩ := G.mem_cone.mp hx
    rw [G.adjacent_inter hL ha hx' h, hf L hL, if_neg h]
    ring

include ht in
lemma K_root (a p : P) : G.Root a (G.K a p) := G.F_root ht a (G.e_bal p)

include ht in
/-- Lemma 2.4(ii). -/
lemma K_pair {f : P → ℚ} {a : P} (hf : G.Root a f) (x : P) :
    pair (G.K a x) f = (s:ℚ)^3 * f x := by
  rw [K, G.F_pair ht a _ hf.bal, G.e_pair ht hf.bal, hf.zero a (G.apex a),
    sum_eq_zero (fun y hy => by rw [hf.zero y hy, mul_zero])]
  ring

include ht in
/-- Lemma 2.4(iii). -/
lemma K_gram (p x y : P) : pair (G.K p x) (G.K p y) = (s:ℚ)^3 * G.K p x y := by
  rw [pair_comm, G.K_pair ht (G.K_root ht p x)]

include ht in
/-- Lemma 2.4(v), diagonal case. -/
lemma K_diag {p x : P} (hx : x ∉ G.cone p) : G.K p x x = (s:ℚ)-1 := by
  have hne : p ≠ x := by rintro rfl; exact hx (G.apex _)
  have hpx : p ∉ G.cone x := fun h => hx (G.cone_symm.mp h)
  have hsum : (∑ y ∈ G.cone p ∩ G.cone x, G.e x y) =
      ((t:ℚ)+1) * (-1 + 1 / (s + 1 : ℚ)) := by
    rw [← G.distant_size hpx, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨hp,hy'⟩ := mem_inter.mp hy
    have hxy : x ≠ y := by rintro rfl; exact hx hp
    simp [e,hxy,hy']
  rw [K, G.F_eval ht p x (G.e_bal x), if_neg hx, if_neg hx, if_neg hne, hsum, ht]
  simp only [e, if_true, apex, if_neg (Ne.symm hne), if_neg hpx]
  have hn : (s:ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

end GQ

/-!
## The local inequality

For f in the root space at p, remove the component along K a p from F a f.
The squared norm of the remainder is s² times the difference between the
global energy and s times the energy on the cone of a.
-/
open Finset

namespace GQ
variable {P : Type*} [DecidableEq P] [Fintype P] {s t : ℕ} (G : GQ P s t)

omit [DecidableEq P] in
lemma pair_nonneg (f : P → ℚ) : 0 ≤ pair f f :=
  sum_nonneg fun _ _ => mul_self_nonneg _

omit [DecidableEq P] in
lemma pair_zero {f : P → ℚ} (h : pair f f = 0) (x : P) : f x = 0 := by
  have hx := (sum_eq_zero_iff_of_nonneg
    (f := fun y => f y * f y) (fun _ _ => mul_self_nonneg _)).mp h x (mem_univ x)
  exact mul_self_eq_zero.mp hx

/-- The remainder after removing one direction. -/
def D (p a : P) (f : P → ℚ) (x : P) := G.F a f x - f a * G.K a p x

lemma D_pair (p a : P) (f g : P → ℚ) :
    pair (G.D p a f) g = pair (G.F a f) g - f a * pair (G.K a p) g := by
  simp only [pair, D, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]

variable (ht : (t:ℚ) = s * ((s:ℚ)-1))
include ht

lemma F_selfAdjoint (a : P) {f g : P → ℚ} (hf : G.Balanced f) (hg : G.Balanced g) :
    pair (G.F a f) g = pair (G.F a g) f := by
  rw [G.F_pair ht a _ hg, G.F_pair ht a _ hf, pair_comm f g]
  simp_rw [show ∀ y, f y * g y = g y * f y from fun _ => mul_comm _ _]
  ring

/-- Lemma 2.3(iv), including the collinear case. -/
lemma F_at_root {p : P} {f : P → ℚ} (hf : G.Root p f) (a : P) :
    G.F a f p = ((s:ℚ)-1) * f a := by
  have hsum : ∑ y ∈ G.cone a ∩ G.cone p, f y = 0 :=
    sum_eq_zero fun y hy => hf.zero y (mem_inter.mp hy).2
  rw [G.F_eval ht a p hf.bal, hf.zero p (G.apex p), hsum]
  by_cases h : p ∈ G.cone a
  · rw [hf.zero a (G.cone_symm.mp h)]
    simp
  · have hne : a ≠ p := by rintro rfl; exact h (G.apex _)
    simp [h,hne]

lemma D_root {p : P} {f : P → ℚ} (hf : G.Root p f) (a : P) :
    G.Root a (G.D p a f) := by
  have h₁ := G.F_root ht a hf.bal
  have h₂ := G.K_root ht a p
  constructor
  · intro L hL
    unfold D
    rw [sum_sub_distrib, ← mul_sum, h₁.bal L hL, h₂.bal L hL, mul_zero, sub_zero]
  · intro x hx
    simp [D,h₁.zero x hx,h₂.zero x hx]

/-- Lemma 2.5. -/
lemma D_at_root {p : P} {f : P → ℚ} (hf : G.Root p f) (a : P) :
    G.D p a f p = 0 := by
  rw [D, G.F_at_root ht hf]
  by_cases h : p ∈ G.cone a
  · simp [hf.zero a (G.cone_symm.mp h)]
  · rw [G.K_diag ht h]
    ring

/-- The cancellation on page 7 uses Lemma 2.3(iv) for arbitrary q. -/
lemma root_pair_K {p : P} {g : P → ℚ} (hg : G.Root p g) (q : P) :
    pair (G.K q p) g = (s:ℚ)^2 * ((s:ℚ)-1) * g q := by
  rw [K, G.F_selfAdjoint ht q (G.e_bal p) hg.bal, pair_comm, G.e_pair ht
    (G.F_bal hg.bal q), G.F_at_root ht hg, mul_assoc]

/-- Lemma 2.6(i). -/
lemma D_on_root {p : P} {f g : P → ℚ} (hg : G.Root p g) (a : P) :
    pair (G.D p a f) g = s * (pair f g - s * ∑ y ∈ G.cone a, f y * g y) := by
  rw [G.D_pair, G.F_pair ht a _ hg.bal, G.root_pair_K ht hg]
  ring

/-- Page 8. The row of K_q is indexed by p, so reproduction evaluates at p. -/
lemma D_cross {p : P} {f : P → ℚ} (hf : G.Root p f) (q : P) :
    pair (G.K q p) (G.D p q f) = 0 := by
  rw [G.K_pair ht (G.D_root ht hf q) p, G.D_at_root ht hf q, mul_zero]

/-- Lemma 2.6(ii). -/
lemma D_norm {p : P} {f : P → ℚ} (hf : G.Root p f) (a : P) :
    pair (G.D p a f) (G.D p a f) =
      (s:ℚ)^2 * (pair f f - s * ∑ y ∈ G.cone a, f y * f y) := by
  have h := G.D_root ht hf a
  calc
    _ = pair (G.F a f) (G.D p a f) - f a * pair (G.K a p) (G.D p a f) :=
      G.D_pair p a f (G.D p a f)
    _ = pair f (G.F a (G.D p a f)) := by
      rw [G.D_cross ht hf a, mul_zero, sub_zero, G.F_selfAdjoint ht a hf.bal h.bal,
        pair_comm]
    _ = pair f ((s:ℚ) • G.D p a f) := by rw [G.F_fixes h]
    _ = (s:ℚ) * pair (G.D p a f) f := by
      rw [pair_comm]
      simp only [pair, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]
    _ = _ := by rw [G.D_on_root ht hf]; ring

variable (hs : (0:ℚ) < s)
include hs

lemma local_bound {p : P} {f : P → ℚ} (hf : G.Root p f) (a : P) :
    0 ≤ pair f f - s * ∑ y ∈ G.cone a, f y * f y := by
  have h := pair_nonneg (G.D p a f)
  rw [G.D_norm ht hf a] at h
  exact nonneg_of_mul_nonneg_right h (pow_pos hs 2)

/-- The local quantity d_q(f), independent of the choice of p. -/
def deficit (q : P) (f : P → ℚ) := pair f f - s * ∑ y ∈ G.cone q, f y ^ 2

omit hs in
lemma deficit_identity {p : P} {f : P → ℚ} (hf : G.Root p f) (q : P) :
    pair (G.D p q f) (G.D p q f) = (s:ℚ)^2 * G.deficit q f := by
  simpa only [deficit, sq] using G.D_norm ht hf q

/-- Lemma 2.6, including both directions of the equality case. -/
theorem deficit_nonnegative {p : P} {f : P → ℚ} (hf : G.Root p f) (q : P) :
    0 ≤ G.deficit q f ∧ (G.deficit q f = 0 ↔ G.D p q f = 0) := by
  have h := G.deficit_identity ht hf q
  refine ⟨by simpa only [deficit, sq] using G.local_bound ht hs hf q, ?_⟩
  constructor
  · intro he
    rw [he, mul_zero] at h
    exact funext (pair_zero h)
  · intro he
    rw [he, show pair (0 : P → ℚ) 0 = 0 by simp [pair]] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_pos hs 2).ne'

lemma local_equality {p a : P} {f g : P → ℚ} (hf : G.Root p f) (hg : G.Root p g)
    (he : pair f f - s * ∑ y ∈ G.cone a, f y * f y = 0) :
    pair f g = s * ∑ y ∈ G.cone a, f y * g y := by
  have hd := G.D_norm ht hf a
  rw [he, mul_zero] at hd
  have h : pair (G.D p a f) g = 0 := by
    exact sum_eq_zero fun y _ => by rw [pair_zero hd y, zero_mul]
  rw [G.D_on_root ht hg] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hs.ne')

end GQ

/-!
## Equality along a line

For the reproducing column at x, sum the nonnegative defects along any
line through x. The values at x and at the foot of p force equality.
-/
open Finset

namespace GQ
variable {P : Type*} [DecidableEq P] [Fintype P] {s t : ℕ} (G : GQ P s t)

lemma sum_deficits {L : Finset P} (hL : L ∈ G.lines) (f : P → ℚ) :
    (∑ a ∈ L, (pair f f - s * ∑ y ∈ G.cone a, f y * f y)) =
      pair f f - (s:ℚ)^2 * ∑ y ∈ L, f y * f y := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, G.size L hL, Nat.cast_add, Nat.cast_one,
    ← mul_sum, G.along_line hL (fun y => f y * f y)]
  unfold pair
  ring

omit [Fintype P] in
/-- The foot contributes 1 and x contributes s² to the shifted sum of squares. -/
lemma line_lower {p x : P} {L : Finset P} (hL : L ∈ G.lines) (hx : x ∈ L)
    (hxp : x ∉ G.cone p) {f : P → ℚ} (hf : G.Root p f) (hfx : f x = (s:ℚ)-1) :
    (s:ℚ) * ((s:ℚ)-1) ≤ ∑ y ∈ L, f y * f y := by
  have hp : p ∉ L := fun hp => hxp (G.line_subset hL hp hx)
  obtain ⟨z,hz⟩ := G.one_foot hL hp
  have hz' : z ∈ L ∩ G.cone p := by rw [hz]; exact mem_singleton_self _
  obtain ⟨hzL,hzp⟩ := mem_inter.mp hz'
  have hne : x ≠ z := by rintro rfl; exact hxp hzp
  have hsub : ({x,z} : Finset P) ⊆ L := insert_subset hx (singleton_subset_iff.mpr hzL)
  have hsum := sum_le_sum_of_subset_of_nonneg (f := fun y => (f y + 1)^2)
    hsub (fun _ _ _ => sq_nonneg _)
  rw [sum_pair hne, hfx, hf.zero z hzp] at hsum
  have he : (∑ y ∈ L, (f y + 1)^2) = (∑ y ∈ L, f y * f y) + (s+1:ℚ) := by
    simp_rw [show ∀ y, (f y + 1)^2 = f y * f y + 2 * f y + 1 from fun y => by ring]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hf.bal L hL, sum_const, G.size L hL]
    simp
  rw [he] at hsum
  linarith

variable (ht : (t:ℚ) = s * ((s:ℚ)-1)) (hs : (0:ℚ) < s)
include ht hs

lemma K_symm (p x y : P) : G.K p x y = G.K p y x := by
  apply mul_left_cancel₀ (pow_pos hs 3).ne'
  rw [← G.K_pair ht (G.K_root ht p x) y, ← G.K_pair ht (G.K_root ht p y) x,
    pair_comm]

/-- Lemma 2.7 in the equivalent deficit formulation. -/
lemma saturated {a x : P} (p : P) (hax : x ∈ G.cone a) :
    pair (G.K p x) (G.K p x) - s * ∑ y ∈ G.cone a, G.K p x y * G.K p x y = 0 := by
  have hf := G.K_root ht p x
  by_cases hxp : x ∈ G.cone p
  · have h : pair (G.K p x) (G.K p x) = 0 := by
      rw [G.K_pair ht hf, hf.zero x hxp, mul_zero]
    simp [h, pair_zero h]
  obtain ⟨L,hL,ha,hx⟩ := G.mem_cone.mp hax
  have lower := G.line_lower hL hx hxp hf (G.K_diag ht hxp)
  have upper : (∑ b ∈ L, (pair (G.K p x) (G.K p x) -
      s * ∑ y ∈ G.cone b, G.K p x y * G.K p x y)) ≤ 0 := by
    rw [G.sum_deficits hL, G.K_pair ht hf, G.K_diag ht hxp]
    linarith only [mul_le_mul_of_nonneg_left lower (sq_nonneg (s:ℚ))]
  exact le_antisymm ((single_le_sum
    (fun b _ => G.local_bound ht hs hf b) ha).trans upper) (G.local_bound ht hs hf a)

/-- Lemma 2.7. No assumption on the relative positions of p and q. -/
theorem lemma_2_7 (p : P) {x q : P} (hx : x ∈ G.cone q) :
    G.D p q (G.K p x) = 0 := by
  apply (G.deficit_nonnegative ht hs (G.K_root ht p x) q).2.mp
  simpa only [deficit, sq] using G.saturated ht hs p hx

/-- Equation (1). Only the first index needs to be in the second cone. -/
lemma cone_product (p a x y : P) (hx : x ∈ G.cone a) :
    (∑ z ∈ G.cone a, G.K p x z * G.K p z y) = (s:ℚ)^2 * G.K p x y := by
  have he := G.D_on_root ht (f := G.K p x) (G.K_root ht p y) a
  rw [G.lemma_2_7 ht hs p hx, show pair (0 : P → ℚ) (G.K p y) = 0 by simp [pair],
      G.K_gram ht] at he
  have h := sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hs.ne')
  simp_rw [show ∀ z, G.K p y z = G.K p z y from fun z => G.K_symm ht hs p y z] at h
  apply mul_left_cancel₀ hs.ne'
  rw [← h]
  ring

end GQ

/-!
## A nonintegral trace

Compress the scaled root kernel to the closed cone at a noncollinear point.
Its normalized trace would have to be an integer.
-/

open Finset

namespace GQ
variable {P : Type*} [DecidableEq P] [Fintype P] {s t : ℕ} (G : GQ P s t)

/-- The normalized principal matrix on the closed cone of a. -/
def compression (p a : P) : Matrix ↥(G.cone a) ↥(G.cone a) ℚ :=
  Matrix.of fun x y => G.K p x y / (s:ℚ)^2

lemma trace_nat {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ)
    (h : A * A = A) : ∃ r : ℕ, A.trace = (r:ℚ) := by
  have hid : A.toLin'.comp A.toLin' = A.toLin' := by rw [← Matrix.toLin'_mul, h]
  have hp : LinearMap.IsProj (LinearMap.range A.toLin') A.toLin' := by
    refine ⟨fun x => ⟨x,rfl⟩, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact DFunLike.congr_fun hid x
  refine ⟨Module.finrank ℚ (LinearMap.range A.toLin'), ?_⟩
  have he := hp.trace
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ ι),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at he
  exact he

variable (ht : (t:ℚ) = s * ((s:ℚ)-1)) (hs : (0:ℚ) < s)

include ht hs in
lemma idempotent (p a : P) :
    G.compression p a * G.compression p a = G.compression p a := by
  ext x y
  simp only [Matrix.mul_apply, compression, Matrix.of_apply, div_mul_div_comm]
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← sum_subtype (G.cone a) (fun _ => Iff.rfl)
    (fun z => G.K p x z * G.K p z y), G.cone_product ht hs p a x y x.property]
  simp only [← div_eq_mul_inv]
  field_simp
  ring

include ht in
lemma compression_trace {p a : P} (ha : a ∉ G.cone p) :
    (G.compression p a).trace =
      ((1 + s * ((t:ℚ)+1)) - (t+1:ℚ)) * (((s:ℚ)-1) / (s:ℚ)^2) := by
  have hd (x : P) : G.K p x x / (s:ℚ)^2 =
      ((s:ℚ)-1) / (s:ℚ)^2 - (if x ∈ G.cone p then ((s:ℚ)-1)/(s:ℚ)^2 else 0) := by
    by_cases hx : x ∈ G.cone p
    · rw [if_pos hx, (G.K_root ht p x).zero x hx, zero_div, sub_self]
    · rw [if_neg hx, sub_zero, G.K_diag ht hx]
  simp only [Matrix.trace, Matrix.diag_apply, compression, Matrix.of_apply]
  rw [← sum_subtype (G.cone a) (fun _ => Iff.rfl) (fun x => G.K p x x / (s:ℚ)^2)]
  simp_rw [hd]
  rw [sum_sub_distrib, sum_ite_mem (G.cone a) (G.cone p)
    (fun _ => ((s:ℚ)-1)/(s:ℚ)^2), sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    G.cone_size, G.distant_size ha, sub_mul]

omit [Fintype P] in
/-- Two distinct lines through a point give a noncollinear pair. -/
lemma distant_pair [Nonempty P] (hs' : 0 < s) (ht' : 0 < t) :
    ∃ p a : P, a ∉ G.cone p := by
  obtain ⟨b⟩ := ‹Nonempty P›
  obtain ⟨L,hL,hb⟩ := G.on_line b
  have hdeg : 1 < (G.pencil b).card := by rw [pencil, G.degree]; omega
  obtain ⟨M,hM,hne⟩ := exists_mem_ne hdeg L
  obtain ⟨hm,hbm⟩ := mem_filter.mp hM
  obtain ⟨p,hp,hpb⟩ := exists_mem_ne (show 1 < L.card by rw [G.size L hL]; omega) b
  have hpm : p ∉ M := fun h => hne (G.unique M hm L hL p b hpb h hbm hp hb)
  obtain ⟨a,ha,hab⟩ := exists_mem_ne (show 1 < M.card by rw [G.size M hm]; omega) b
  refine ⟨p,a,fun h => ?_⟩
  obtain ⟨_,_,hu⟩ := G.foot M hm p hpm
  exact hab ((hu a ⟨ha,G.mem_cone.mp h⟩).trans (hu b ⟨hbm,L,hL,hp,hb⟩).symm)

/-- After cancellation the trace is s² - 3s + 4 - 2/s. -/
lemma impossible_trace (hs' : 3 ≤ s) (r : ℕ)
    (h : (r:ℚ) * s = (s:ℚ) * ((s:ℚ)^2 - 3*s + 4) - 2) : False := by
  have hz : (2:ℤ) = (s:ℤ) * ((s:ℤ)^2 - 3*s + 4 - r) := by
    have hq : (2:ℚ) = (s:ℚ) * ((s:ℚ)^2 - 3*s + 4 - r) := by linarith
    exact_mod_cast hq
  have hdiv : (s:ℤ) ∣ 2 := ⟨_,hz⟩
  have hle := Int.le_of_dvd (by decide : (0:ℤ) < 2) hdiv
  omega

include G in
theorem obstruction [Nonempty P] (hs' : 3 ≤ s) (ht' : t = s * (s-1)) : False := by
  have hpos : 0 < s := by omega
  have htp : 0 < t := by rw [ht']; exact Nat.mul_pos hpos (by omega)
  have hsq : (0:ℚ) < s := by exact_mod_cast hpos
  have htq : (t:ℚ) = s * ((s:ℚ)-1) := by
    rw [ht', Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
  obtain ⟨p,a,ha⟩ := G.distant_pair hpos htp
  obtain ⟨r,hr⟩ := trace_nat _ (G.idempotent htq hsq p a)
  apply impossible_trace hs' r
  rw [← hr, G.compression_trace htq ha, htq]
  field_simp
  ring

end GQ

/-!
## Eigenspace characterization and explicit intermediate statements
-/
open Finset
namespace GQ
variable {P : Type*} [DecidableEq P] [Fintype P] {s t : ℕ} (G : GQ P s t)

/-- The point graph has open neighborhoods obtained by removing the apex. -/
def adjacency (f : P → ℚ) (x : P) := ∑ y ∈ (G.cone x).erase x, f y

lemma incidence_energy (f : P → ℚ) :
    (∑ L ∈ G.lines, (∑ x ∈ L, f x)^2) =
      ∑ x, f x * (∑ L ∈ G.pencil x, ∑ y ∈ L, f y) := by
  calc
    _ = ∑ L ∈ G.lines, ∑ x : P, if x ∈ L then f x * (∑ y ∈ L, f y) else 0 := by
      refine sum_congr rfl fun L _ => ?_
      rw [sum_ite_mem, univ_inter, ← sum_mul, sq]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter, ← mul_sum, pencil]

/-- The assertion immediately before Lemma 2.1, including the converse. -/
theorem balanced_iff_eigen (f : P → ℚ) :
    G.Balanced f ↔ ∀ x, G.adjacency f x = -(t+1:ℚ) * f x := by
  have he (x : P) : G.adjacency f x + f x = ∑ y ∈ G.cone x, f y :=
    sum_erase_add _ _ (G.apex x)
  constructor
  · intro hf x
    linarith only [he x, G.cone_sum hf x]
  intro hf
  have hz (x : P) : (∑ L ∈ G.pencil x, ∑ y ∈ L, f y) = 0 := by
    rw [G.pencil_sum]
    linarith only [he x, hf x]
  have hsum : ∑ L ∈ G.lines, (∑ x ∈ L, f x)^2 = 0 := by
    rw [G.incidence_energy]
    simp [hz]
  intro L hL
  have h := (sum_eq_zero_iff_of_nonneg (f := fun B => (∑ x ∈ B, f x)^2)
    (fun _ _ => sq_nonneg _)).mp hsum L hL
  exact sq_eq_zero_iff.mp h

omit [Fintype P] in
lemma e_values (p x : P) :
    (s+1:ℚ) * G.e p x =
      if x = p then (s:ℚ)^2 else if x ∈ G.cone p then -(s:ℚ) else 1 := by
  have hn : (s+1:ℚ) ≠ 0 := by positivity
  by_cases hx : x = p
  · subst x
    rw [e, if_pos rfl, if_pos (G.apex p), if_pos rfl]
    field_simp
    ring
  rw [e, if_neg (Ne.symm hx), if_neg hx]
  split_ifs <;> field_simp
  ring

end GQ

/-!
## Rational orthogonal projections (Lemmas 2.3 and 2.4)

Orthogonality is expressed by the rational dot product. A projection
T : U → V takes values in V, fixes V and has residual perpendicular to V.
We state these properties for ambient linear maps restricted to U.
-/
open Finset
namespace GQ
variable {P : Type*} [DecidableEq P] {s t : ℕ} (G : GQ P s t)

def balancedSpace : Submodule ℚ (P → ℚ) where
  carrier := {f | G.Balanced f}
  zero_mem' := by intro L _; simp
  add_mem' := by
    intro f g hf hg L hL
    simp only [Pi.add_apply, sum_add_distrib, hf L hL, hg L hL, add_zero]
  smul_mem' := by
    intro c f hf L hL
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hf L hL, mul_zero]

def rootSpace (p : P) : Submodule ℚ (P → ℚ) where
  carrier := {f | G.Root p f}
  zero_mem' := ⟨G.balancedSpace.zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨G.balancedSpace.add_mem hf.bal hg.bal,fun x hx => by
      simp [hf.zero x hx, hg.zero x hx]⟩
  smul_mem' := by
    intro c f hf
    exact ⟨G.balancedSpace.smul_mem c hf.bal,fun x hx => by simp [hf.zero x hx]⟩

def FLinear (p : P) : Module.End ℚ (P → ℚ) where
  toFun := G.F p
  map_add' := by
    intro f g
    funext x
    simp only [F, Pi.add_apply, add_mul, sum_add_distrib]
    ring
  map_smul' := by
    intro c f
    funext x
    simp only [F, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
    ring

def DLinear (p q : P) : Module.End ℚ (P → ℚ) where
  toFun := G.D p q
  map_add' := by
    intro f g
    have he : G.F q (f+g) = G.F q f + G.F q g := (G.FLinear q).map_add f g
    funext x
    simp only [D, he, Pi.add_apply]
    ring
  map_smul' := by
    intro c f
    have he : G.F q (c • f) = c • G.F q f := (G.FLinear q).map_smul c f
    funext x
    simp only [D, he, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    ring

variable [Fintype P]

def OrthogonalProjection (U V : Submodule ℚ (P → ℚ)) (T : Module.End ℚ (P → ℚ)) : Prop :=
  V ≤ U ∧ (∀ f ∈ U, T f ∈ V) ∧ (∀ f ∈ V, T f = f) ∧
    ∀ f ∈ U, ∀ g ∈ V, pair (f - T f) g = 0

omit [DecidableEq P] in
lemma pair_residual (c : ℚ) (f u g : P → ℚ) :
    pair (f - c • u) g = pair f g - c * pair u g := by
  simp only [pair, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
    sum_sub_distrib, mul_sum]

/-- The matrix operator with rows k_{p,x}. -/
def KLinear (p : P) : Module.End ℚ (P → ℚ) where
  toFun f x := pair (G.K p x) f
  map_add' := by
    intro f g
    funext x
    simp [pair, mul_add, sum_add_distrib]
  map_smul' := by
    intro c f
    funext x
    simp only [pair, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun y _ => by ring

lemma KLinear_matrix (p : P) :
    G.KLinear p = (Matrix.of (G.K p)).toLin' := by
  ext f x
  rfl

variable (ht : (t:ℚ) = s * ((s:ℚ)-1))

/-- The actual map D_q with p explicit and its prescribed source and target. -/
def Dmap (ht' : (t:ℚ) = s * ((s:ℚ)-1)) (p q : P) : G.rootSpace p →ₗ[ℚ] G.rootSpace q :=
  ((G.DLinear p q).domRestrict (G.rootSpace p)).codRestrict (G.rootSpace q)
    (fun f => G.D_root ht' f.property q)

include ht
variable (hs : (0:ℚ) < s)
include hs

/-- Lemma 2.3(iii), including orthogonality on the balanced subspace. -/
theorem F_projection (p : P) :
    OrthogonalProjection G.balancedSpace (G.rootSpace p) ((s:ℚ)⁻¹ • G.FLinear p) := by
  refine ⟨fun _ h => h.bal, ?_, ?_, ?_⟩
  · intro f hf
    exact (G.rootSpace p).smul_mem _ (G.F_root ht p hf)
  · intro f hf
    change (s:ℚ)⁻¹ • G.F p f = f
    rw [G.F_fixes hf, inv_smul_smul₀ hs.ne']
  · intro f hf g hg
    change pair (f - (s:ℚ)⁻¹ • G.F p f) g = 0
    have hz : G.Root p g := hg
    rw [pair_residual, G.F_pair ht p _ hz.bal, hz.zero p (G.apex p),
      sum_eq_zero (fun y hy => by rw [hz.zero y hy, mul_zero])]
    field_simp

lemma KLinear_root (p : P) (f : P → ℚ) : G.Root p (G.KLinear p f) := by
  have he : G.KLinear p f = ∑ x, f x • G.K p x := by
    funext y
    change (∑ x, G.K p y x * f x) = _
    rw [sum_apply]
    exact sum_congr rfl fun x _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm, G.K_symm ht hs]
  rw [he]
  exact (G.rootSpace p).sum_mem (fun x _ => (G.rootSpace p).smul_mem _ (G.K_root ht p x))

lemma KLinear_symmetric (p : P) (f g : P → ℚ) :
    pair (G.KLinear p f) g = pair f (G.KLinear p g) := by
  change (∑ x, (∑ y, G.K p x y * f y) * g x) =
    ∑ y, f y * (∑ x, G.K p y x * g x)
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [G.K_symm ht hs]
  ring

/-- Lemma 2.4(iv) on the whole rational function space. -/
theorem K_projection (p : P) :
    OrthogonalProjection ⊤ (G.rootSpace p) (((s:ℚ)^3)⁻¹ • G.KLinear p) := by
  have hfix (g : P → ℚ) (hg : G.Root p g) : G.KLinear p g = (s:ℚ)^3 • g :=
    funext (G.K_pair ht hg)
  refine ⟨le_top, ?_, ?_, ?_⟩
  · intro f _
    exact (G.rootSpace p).smul_mem _ (G.KLinear_root ht hs p f)
  · intro f hf
    change ((s:ℚ)^3)⁻¹ • G.KLinear p f = f
    rw [hfix f hf, inv_smul_smul₀ (pow_pos hs 3).ne']
  · intro f _ g hg
    change pair (f - ((s:ℚ)^3)⁻¹ • G.KLinear p f) g = 0
    rw [pair_residual, G.KLinear_symmetric ht hs, hfix g hg]
    have he : pair f ((s:ℚ)^3 • g) = (s:ℚ)^3 * pair f g := by
      simp only [pair, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [he, inv_mul_cancel_left₀ (pow_pos hs 3).ne', sub_self]

end GQ

/-!
## The full kernel and its entries (Lemma 2.4)

Common neighbors mean an intersection of closed neighborhoods, even if
some of the arguments coincide.
-/
open Finset
namespace GQ
variable {P : Type*} [DecidableEq P] [Fintype P] {s t : ℕ} (G : GQ P s t)

/-- Section 2. The perpendicular of B consists of the common neighbors of B. -/
noncomputable def perp (B : Finset P) : Finset P := by
  classical
  exact univ.filter fun y => ∀ x ∈ B, y ∈ G.cone x

lemma mem_perp {B : Finset P} {y : P} :
    y ∈ G.perp B ↔ ∀ x ∈ B, y ∈ G.cone x := by
  classical
  simp only [perp, mem_filter, mem_univ, true_and]

lemma perp_singleton (p : P) : G.perp {p} = G.cone p := by
  ext y
  simp [G.mem_perp]

def centers (p x y : P) : Finset P := G.cone p ∩ (G.cone x ∩ G.cone y)

lemma perp_triple (p x y : P) : G.perp {p,x,y} = G.centers p x y := by
  ext z
  simp [G.mem_perp, centers]

def b (x y : P) : ℚ := if y ∈ G.cone x then 1 else 0

omit [Fintype P] in
lemma center_count (p x y : P) :
    (∑ z ∈ G.cone p, G.b x z * G.b y z) = ((G.centers p x y).card : ℚ) := by
  have hval : (∑ z ∈ G.cone p, G.b x z * G.b y z) =
      ∑ z ∈ G.cone p, if z ∈ G.cone x ∩ G.cone y then (1:ℚ) else 0 := by
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ G.cone x <;> simp [b,hz]
  rw [hval, sum_ite_mem _ _ (fun _ => (1:ℚ)), sum_const, nsmul_eq_mul, mul_one]
  rfl

variable (ht : (t:ℚ) = s * ((s:ℚ)-1))
include ht

lemma affine_gram {p : P} {x y : P} (hx : x ∉ G.cone p) (hy : y ∉ G.cone p) :
    G.K p x y = (s:ℚ)^2 * (if x = y then 1 else 0) - s * G.b x y + s -
      ∑ z ∈ G.cone p, G.b x z * G.b y z := by
  have hpy : p ≠ y := by rintro rfl; exact hy (G.apex _)
  have hxp : x ≠ p := by rintro rfl; exact hx (G.apex _)
  have hpx : p ∉ G.cone x := fun h => hx (G.cone_symm.mp h)
  have he : (∑ z ∈ G.cone p ∩ G.cone y, G.e x z) =
      ((t:ℚ)+1) * (1 / (s+1:ℚ)) - (∑ z ∈ G.cone p, G.b x z * G.b y z) := by
    have hval : (∑ z ∈ G.cone p ∩ G.cone y, G.e x z) =
        ∑ z ∈ G.cone p ∩ G.cone y, (1 / (s+1:ℚ) - G.b x z) := by
      refine sum_congr rfl fun z hz => ?_
      have hn : x ≠ z := by rintro rfl; exact hx (mem_inter.mp hz).1
      unfold e b
      rw [if_neg hn]
      ring
    rw [hval, sum_sub_distrib, sum_const, nsmul_eq_mul,
      G.distant_size (show p ∉ G.cone y from fun h => hy (G.cone_symm.mp h))]
    simp only [b, mul_ite, mul_one, mul_zero, sum_ite_mem]
  rw [K, G.F_eval ht p y (G.e_bal x), if_neg hy, if_neg hy, if_neg hpy, he, ht]
  have hδ : (if x = y then (s:ℚ) else 0) = (s:ℚ) * if x = y then 1 else 0 := by
    simp [mul_ite]
  rw [e, e, if_neg hxp, if_neg hpx, hδ]
  unfold b
  have hn : (s:ℚ) + 1 ≠ 0 := by positivity
  field_simp
  split_ifs <;> ring

variable (hs : (0:ℚ) < s)
include hs

/-- Lemma 2.4(v), all cases including collinear and coincident points. -/
theorem K_entries (p x y : P) :
    G.K p x y =
      if x ∈ G.cone p ∨ y ∈ G.cone p then 0
      else if x = y then (s:ℚ)-1
      else if y ∈ G.cone x then -1
      else (s:ℚ) - (G.centers p x y).card := by
  by_cases h : x ∈ G.cone p ∨ y ∈ G.cone p
  · rw [if_pos h]
    rcases h with hx | hy
    · rw [G.K_symm ht hs]
      exact (G.K_root ht p y).zero x hx
    · exact (G.K_root ht p x).zero y hy
  rw [if_neg h]
  obtain ⟨hx,hy⟩ := not_or.mp h
  by_cases he : x = y
  · subst y
    rw [if_pos rfl, G.K_diag ht hx]
  rw [if_neg he, G.affine_gram ht hx hy, if_neg he, G.center_count, b]
  by_cases hc : y ∈ G.cone x
  · obtain ⟨L,hL,hxl,hyl⟩ := G.mem_cone.mp hc
    obtain ⟨u,hu⟩ := G.one_foot hL (show p ∉ L from fun hp => hx (G.line_subset hL hp hxl))
    rw [if_pos hc, if_pos hc, centers, G.adjacent_inter hL hxl hyl he,
      inter_comm, hu, card_singleton, Nat.cast_one]
    ring
  · rw [if_neg hc, if_neg hc]
    ring

/-- Exact value of the trace displayed on page 9. -/
lemma trace_formula {p q : P} (h : q ∉ G.cone p) :
    (G.compression p q).trace = (s:ℚ)^2 - 3*s + 4 - 2/s := by
  rw [G.compression_trace ht h, ht]
  field_simp
  ring

end GQ

/-!
## Corollary 1.2

We derive the classical gap bound from incidence. For arbitrary orders use
the full balanced-space projector with numerator e and denominator s+t.
-/
namespace GQ
open Finset
variable {P : Type*} [DecidableEq P] [Fintype P] {s t : ℕ} (G : GQ P s t)

include G in
lemma point_count [Nonempty P] :
    ((univ : Finset P).card : ℚ) = (s+1:ℚ)*(s*t+1:ℚ) := by
  obtain ⟨p⟩ := ‹Nonempty P›
  have h := G.total_zero (G.e_bal p)
  unfold e at h
  rw [sum_add_distrib, sum_sub_distrib, sum_ite_eq, if_pos (mem_univ _),
    sum_ite_mem _ _ (fun _ => (1:ℚ)), univ_inter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, G.cone_size] at h
  have hn : (s:ℚ)+1 ≠ 0 := by positivity
  field_simp at h
  rw [card_univ]
  linarith

lemma e_pair_general {g : P → ℚ} (hg : G.Balanced g) (y : P) :
    pair (G.e y) g = (s+t:ℚ) * g y := by
  unfold pair e
  simp only [add_mul, sub_mul, ite_mul, zero_mul, one_mul]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, G.total_zero hg,
    sum_ite_mem, univ_inter, G.cone_sum hg, sum_ite_eq, if_pos (mem_univ _)]
  ring

omit [Fintype P] in
lemma e_symm (x y : P) : G.e x y = G.e y x := by
  simp only [e, eq_comm (a := x) (b := y), G.cone_symm (x := y) (p := x)]

def fullProjection : Matrix P P ℚ := Matrix.of fun x y => G.e x y / (s+t:ℚ)

lemma full_idempotent (hs : 0 < s) :
    G.fullProjection * G.fullProjection = G.fullProjection := by
  have hst : (s+t:ℚ) ≠ 0 := by positivity
  ext x y
  simp only [Matrix.mul_apply, fullProjection, Matrix.of_apply, div_mul_div_comm]
  simp only [div_eq_mul_inv]
  simp_rw [show ∀ z, G.e z y = G.e y z from fun z => G.e_symm z y]
  rw [← sum_mul]
  have he := G.e_pair_general (G.e_bal y) x
  unfold pair at he
  rw [he]
  field_simp
  ring

include G in
lemma multiplicity [Nonempty P] (hs : 0 < s) :
    ∃ r : ℕ, (s+t:ℤ) * r = (s:ℤ)^2 * (s*t+1:ℤ) := by
  have hst : (s+t:ℚ) ≠ 0 := by positivity
  have hd : ∀ x, G.e x x = (s:ℚ)-1+1/(s+1:ℚ) := by simp [e]
  obtain ⟨r,hr⟩ := trace_nat _ (G.full_idempotent hs)
  simp only [Matrix.trace, Matrix.diag_apply, fullProjection, Matrix.of_apply, hd,
    sum_const, nsmul_eq_mul, G.point_count] at hr
  have hq : (s+t:ℚ)*r = (s:ℚ)^2 * (s*t+1:ℚ) := by
    rw [← hr]
    field_simp
    ring
  exact ⟨r, by exact_mod_cast hq⟩

include G in
/-- For 0 < d = s² - t < s, the positive integer d(2s-d) would be strictly
less than s+t, yet the integral multiplicity makes it a multiple of s+t. -/
theorem classical_gap [Nonempty P] (hs : 0 < s) (hlt : t < s^2) : t + s ≤ s^2 := by
  obtain ⟨r,hr⟩ := G.multiplicity hs
  by_contra h
  let d : ℤ := (s:ℤ)^2 - t
  have hpos : 0 < d := sub_pos.mpr (by exact_mod_cast hlt)
  have hlt' : (s:ℤ)^2 < (t:ℤ) + s := by exact_mod_cast Nat.lt_of_not_ge h
  have hd : d < s := by unfold d; linarith
  have hdiv : (s+t:ℤ) ∣ d * (2*s-d) := by
    refine ⟨(r:ℤ) - (s:ℤ)^3 + 2*(s:ℤ)^2 - (s+t:ℤ), ?_⟩
    unfold d
    linear_combination -hr
  have hle := Int.le_of_dvd (mul_pos hpos (show 0 < 2*(s:ℤ)-d by linarith)) hdiv
  linarith only [hle, hlt', sq_nonneg ((s:ℤ)-d)]

/-- Theorem 1.1 for the line-set model, in the notation of the paper. -/
theorem theorem_1_1 [Nonempty P] (hs : 3 ≤ s) :
    IsEmpty (GQ P s (s^2 - s)) := by
  refine ⟨fun H => H.obstruction hs ?_⟩
  rw [Nat.mul_sub, mul_one, sq]

include G in
/-- Corollary 1.2. The conclusion uses natural-number subtraction. -/
theorem corollary_1_2 [Nonempty P] (hs : 3 ≤ s) (hlt : t < s^2) :
    t ≤ s^2 - s - 1 := by
  have hle := G.classical_gap (by omega) hlt
  have hne : t ≠ s^2 - s := by
    intro he
    exact G.obstruction hs (by rw [he, Nat.mul_sub, mul_one, sq])
  omega

end GQ

/-!
## Classical parameter restrictions mentioned in the introduction

The codimension of the balanced subspace gives Feit–Higman divisibility.
For Higman's inequality, use positivity of the entrywise square of e
on each row of e. The resulting sum is (s+t) times the sum of the cubes of its entries.
-/
namespace GQ
open Finset
variable {P : Type*} [DecidableEq P] [Fintype P] {s t : ℕ} (G : GQ P s t)

include G in
theorem divisibility [Nonempty P] (hs : 0 < s) :
    (s + t) ∣ s * t * (s + 1) * (t + 1) := by
  obtain ⟨r,hr⟩ := G.multiplicity hs
  have hd : (s+t:ℤ) ∣ (s:ℤ)*t*(s+1:ℤ)*(t+1:ℤ) := by
    refine ⟨(s+1:ℤ)*(s*t+1:ℤ)-1-r, ?_⟩
    linear_combination hr
  exact_mod_cast hd

lemma e_product (x y : P) :
    (∑ z, G.e x z * G.e y z) = (s+t:ℚ) * G.e x y := by
  rw [G.e_symm x y]
  exact G.e_pair_general (G.e_bal y) x

lemma e_nonnegative (hs : 0 < s) (f : P → ℚ) :
    0 ≤ ∑ x, ∑ y, f x * f y * G.e x y := by
  have h : (0:ℚ) ≤ ∑ z, (∑ x, f x * G.e x z)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have he : (∑ z, (∑ x, f x * G.e x z)^2) =
      (s+t:ℚ) * (∑ x, ∑ y, f x * f y * G.e x y) := by
    simp only [sq, sum_mul_sum]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    calc
      _ = f x * f y * ∑ z, G.e x z * G.e y z := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [G.e_product]; ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

lemma square_nonnegative (hs : 0 < s) (f : P → ℚ) :
    0 ≤ ∑ x, ∑ y, f x * f y * G.e x y ^ 2 := by
  have h := sum_nonneg (s := (univ : Finset P)) (fun p _ => G.e_nonnegative hs (fun x => f x * G.e p x))
  have he : (∑ p, ∑ x, ∑ y, f x * G.e p x * (f y * G.e p y) * G.e x y) =
      (s+t:ℚ) * (∑ x, ∑ y, f x * f y * G.e x y ^ 2) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have hxy : (∑ p, G.e p x * G.e p y) = (s+t:ℚ) * G.e x y := by
      rw [← G.e_product]
      exact sum_congr rfl fun p _ => by rw [G.e_symm p x, G.e_symm p y]
    calc
      _ = f x * f y * (∑ p, G.e p x * G.e p y) * G.e x y := by
        rw [mul_sum, sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hxy]; ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

lemma cube_nonnegative (hs : 0 < s) : 0 ≤ ∑ x, ∑ y, G.e x y ^ 3 := by
  have h := sum_nonneg (s := (univ : Finset P)) (fun p _ => G.square_nonnegative hs (G.e p))
  have he : (∑ p, ∑ x, ∑ y, G.e p x * G.e p y * G.e x y ^ 2) =
      (s+t:ℚ) * (∑ x, ∑ y, G.e x y ^ 3) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul]
    have hxy : (∑ p, G.e p x * G.e p y) = (s+t:ℚ) * G.e x y := by
      rw [← G.e_product]
      exact sum_congr rfl fun p _ => by rw [G.e_symm p x, G.e_symm p y]
    rw [hxy]
    ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

lemma cube_sum (x : P) :
    (s+1:ℚ)^3 * (∑ y, G.e x y ^ 3) =
      (s:ℚ)^2 * ((s:ℚ)^2 - 1) * ((s:ℚ)^2-t) := by
  letI : Nonempty P := ⟨x⟩
  have he (y : P) : (s+1:ℚ)^3 * G.e x y ^ 3 =
      (1:ℚ) - (if y ∈ G.cone x then (s:ℚ)^3 + 1 else 0) +
      (if x = y then (s:ℚ)^6 + (s:ℚ)^3 else 0) := by
    have hn : (s+1:ℚ) ≠ 0 := by positivity
    rw [e]
    by_cases hy : x = y
    · subst y
      rw [if_pos rfl, if_pos (G.apex x), if_pos (G.apex x), if_pos rfl]
      field_simp
      ring
    · rw [if_neg hy, if_neg hy]
      split_ifs <;> field_simp
      ring
  rw [mul_sum]
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, G.point_count,
    sum_ite_mem _ _ (fun _ => (s:ℚ)^3 + 1), univ_inter, sum_const, nsmul_eq_mul,
    G.cone_size, sum_ite_eq _ _ (fun _ => (s:ℚ)^6 + (s:ℚ)^3), if_pos (mem_univ _)]
  ring

include G in
theorem higman [Nonempty P] (hs : 1 < s) : t ≤ s^2 := by
  have h := mul_nonneg (show (0:ℚ) ≤ (s+1:ℚ)^3 by positivity)
    (G.cube_nonnegative (by omega))
  rw [mul_sum] at h
  simp_rw [G.cube_sum] at h
  rw [sum_const, nsmul_eq_mul, ← mul_assoc] at h
  have hsq : (1:ℚ) < s := by exact_mod_cast hs
  have hp : (0:ℚ) < (s:ℚ)^2 - 1 := by nlinarith
  have hc : 0 < (univ : Finset P).card := card_pos.mpr univ_nonempty
  have hr := nonneg_of_mul_nonneg_right h (by positivity)
  exact_mod_cast sub_nonneg.mp hr

end GQ

/-!
## The paper's two-sorted incidence axioms

An incidence relation has distinct point and line types. The third axiom
gives a unique pair. Transposing incidence exchanges the two types.
-/
open Finset
namespace Swartz

structure IsGQ {P L : Type*} (I : P → L → Prop) (s t : ℕ) : Prop where
  inhabited : Nonempty P
  degree : ∀ p, Nat.card {l // I p l} = t + 1
  size : ∀ l, Nat.card {p // I p l} = s + 1
  join : ∀ {p q l m}, p ≠ q → I p l → I q l → I p m → I q m → l = m
  meet : ∀ {l m p q}, l ≠ m → I p l → I p m → I q l → I q m → p = q
  axiomGQ : ∀ p l, ¬ I p l → ∃! u : P × L, I p u.2 ∧ I u.1 u.2 ∧ I u.1 l

namespace IsGQ
variable {P L : Type*} {I : P → L → Prop} {s t : ℕ} (H : IsGQ I s t)

include H in
/-- Nonemptiness of the line set in the revised definition follows from (i). -/
theorem lines_nonempty : Nonempty L := by
  obtain ⟨p⟩ := H.inhabited
  have h : Nonempty {l // I p l} :=
    Nat.card_pos_iff.mp (by rw [H.degree]; omega) |>.1
  exact ⟨h.some.val⟩

include H in
theorem dual : IsGQ (fun l p => I p l) t s := by
  refine ⟨H.lines_nonempty, H.size, H.degree, H.meet, H.join, ?_⟩
  intro l x hn
  obtain ⟨⟨y,m⟩,⟨hxm,hym,hyl⟩,hu⟩ := H.axiomGQ x l hn
  refine ⟨(m,y), ⟨hyl,hym,hxm⟩, ?_⟩
  rintro ⟨n,z⟩ ⟨hzl,hzn,hxn⟩
  exact congrArg Prod.swap (hu (z,n) ⟨hxn,hzn,hzl⟩)

variable [Fintype P]

/-- Realize each abstract line as its set of incident points. -/
noncomputable def block (I : P → L → Prop) (l : L) : Finset P := by
  classical
  exact univ.filter (fun p => I p l)

@[simp] lemma mem_block {l : L} {p : P} : p ∈ block I l ↔ I p l := by
  classical
  simp [block]

include H in
lemma block_card (l : L) : (block I l).card = s+1 := by
  classical
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, block] using H.size l

include H in
lemma block_injective (hs : 0 < s) : Function.Injective (block I) := by
  classical
  intro l m h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (block I l).card by rw [H.block_card]; omega)
  obtain ⟨y,hy,hyx⟩ := exists_mem_ne (show 1 < (block I l).card by rw [H.block_card]; omega) x
  exact H.join hyx (mem_block.mp hy) (mem_block.mp hx)
    (mem_block.mp (h ▸ hy)) (mem_block.mp (h ▸ hx))

variable [Fintype L]

noncomputable def toGQ [DecidableEq P] (hs : 0 < s) (A : IsGQ I s t) : GQ P s t := by
  classical
  refine ⟨univ.image (block I), ?_, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨l,_,rfl⟩ := mem_image.mp hB
    exact A.block_card l
  · intro x
    have h : (univ.image (block I)).filter (x ∈ ·) =
        (univ.filter (fun l => I x l)).image (block I) := by
      ext B
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨l,rfl⟩,hx⟩
        exact ⟨l,mem_block.mp hx,rfl⟩
      · rintro ⟨l,hx,rfl⟩
        exact ⟨⟨l,rfl⟩,mem_block.mpr hx⟩
    rw [h, card_image_of_injective _ (A.block_injective hs)]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using A.degree x
  · intro B hB C hC x y hne
    obtain ⟨l,_,rfl⟩ := mem_image.mp hB
    obtain ⟨m,_,rfl⟩ := mem_image.mp hC
    simp only [mem_block]
    exact fun a b c d => congrArg (block I) (A.join hne a b c d)
  · intro B hB x hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hB
    obtain ⟨⟨y,m⟩,⟨hxm,hym,hyl⟩,hu⟩ := A.axiomGQ x l (fun h => hx (mem_block.mpr h))
    refine ⟨y,⟨mem_block.mpr hyl,block I m,mem_image_of_mem _ (mem_univ _),
      mem_block.mpr hxm,mem_block.mpr hym⟩,?_⟩
    rintro z ⟨hz,C,hC,hxC,hzC⟩
    obtain ⟨n,_,rfl⟩ := mem_image.mp hC
    exact congrArg Prod.fst (hu (z,n) ⟨mem_block.mp hxC,mem_block.mp hzC,mem_block.mp hz⟩)

end IsGQ

variable {P L : Type*} [Fintype P] [Fintype L] {s t : ℕ}

/-- Theorem 1.1 directly from the point-line axioms. -/
theorem theorem_1_1 (hs : 3 ≤ s) (I : P → L → Prop) : ¬ IsGQ I s (s^2-s) := by
  classical
  intro H
  letI := H.inhabited
  exact (GQ.theorem_1_1 (P := P) hs).false (H.toGQ (by omega))

/-- The dual assertion immediately following Theorem 1.1. -/
theorem dual_theorem_1_1 (ht : 3 ≤ t) (I : P → L → Prop) : ¬ IsGQ I (t^2-t) t :=
  fun H => theorem_1_1 ht _ H.dual

/-- Corollary 1.2 directly from the point-line axioms. -/
theorem corollary_1_2 (hs : 3 ≤ s) {I : P → L → Prop} (H : IsGQ I s t)
    (hlt : t < s^2) : t ≤ s^2 - s - 1 := by
  classical
  letI := H.inhabited
  exact (H.toGQ (by omega)).corollary_1_2 hs hlt

end Swartz

/-!
## Realizing a line-set geometry as a two-sorted incidence structure
-/
namespace GQ
open Finset
variable {P : Type*} [DecidableEq P] [Nonempty P] {s t : ℕ} (G : GQ P s t)

def incident (x : P) (L : ↥G.lines) := x ∈ L.val

theorem incidence_axioms : Swartz.IsGQ G.incident s t := by
  classical
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    let e : {l : ↥G.lines // G.incident x l} ≃ ↥(G.pencil x) :=
      { toFun := fun l => ⟨l.val.val, mem_filter.mpr ⟨l.val.property,l.property⟩⟩
        invFun := fun l => ⟨⟨l.val,(mem_filter.mp l.property).1⟩,(mem_filter.mp l.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, pencil, G.degree]
  · intro L
    change Nat.card ↥L.val = s + 1
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, G.size _ L.property]
  · intro x y L M hn hx hy hx' hy'
    exact Subtype.ext (G.unique _ L.property _ M.property _ _ hn hx hy hx' hy')
  · intro L M x y hn hx hx' hy hy'
    by_contra h
    exact hn (Subtype.ext (G.unique _ L.property _ M.property _ _ h hx hy hx' hy'))
  · intro x L hx
    obtain ⟨y,⟨hy,M,hM,hxM,hyM⟩,hu⟩ := G.foot _ L.property x hx
    refine ⟨(y,⟨M,hM⟩),⟨hxM,hyM,hy⟩,?_⟩
    rintro ⟨z,N⟩ ⟨hxN,hzN,hz⟩
    have hz' := hu z ⟨hz,N.val,N.property,hxN,hzN⟩
    subst z
    have hn : x ≠ y := by rintro rfl; exact hx hy
    exact Prod.ext rfl (Subtype.ext (G.unique _ N.property _ hM _ _ hn hxN hzN hxM hyM))

end GQ

namespace Swartz
variable {P L : Type*} [Fintype P] [Fintype L] {I : P → L → Prop} {s t : ℕ}

/-- The two classical restrictions from the introduction, in integral form. -/
theorem parameter_bounds (H : IsGQ I s t) (hs : 1 < s) (ht : 1 < t) :
    (s+t) ∣ s*t*(s+1)*(t+1) ∧ s ≤ t^2 ∧ t ≤ s^2 := by
  classical
  letI := H.inhabited
  letI := H.dual.inhabited
  have A := H.toGQ (by omega)
  have B := H.dual.toGQ (by omega)
  exact ⟨A.divisibility (by omega), B.higman ht, A.higman hs⟩

end Swartz
