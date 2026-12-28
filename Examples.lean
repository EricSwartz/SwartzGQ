import SwartzGQ

/-!
## The exceptional order (2,2)

Index the 15 pairs of a six-set lexicographically, starting at zero.
The masks list the 15 partitions into three disjoint pairs.
-/
namespace Swartz.Small
open Finset
abbrev Pt := Fin 15

def mask : Pt → ℕ :=
  ![16897,9217,6145,16450,8322,4354,16420,2180,1284,8232,2120,776,4144,1104,656]

def Inc (p l : Pt) : Prop := (mask l).testBit p = true

instance : DecidableRel Inc := fun p l => inferInstanceAs (Decidable ((mask l).testBit p = true))

set_option maxHeartbeats 1000000 in
lemma degree : ∀ p, (univ.filter (fun l => Inc p l)).card = 3 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma size : ∀ l, (univ.filter (fun p => Inc p l)).card = 3 := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma join : ∀ p q l m, p ≠ q → Inc p l → Inc q l → Inc p m → Inc q m → l = m := by
  decide +kernel

set_option maxHeartbeats 3000000 in
lemma foot : ∀ p l, ¬ Inc p l →
    ∃ y, ∀ z, (Inc z l ∧ ∃ m, Inc p m ∧ Inc z m) ↔ z = y := by
  decide +kernel

theorem example_2_2 : IsGQ Inc 2 2 := by
  refine ⟨inferInstance, ?_, ?_, fun a b c d e => join _ _ _ _ a b c d e, ?_, ?_⟩
  · intro p
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact degree p
  · intro l
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact size l
  · intro l m x y hn hx hx' hy hy'
    by_contra h
    exact hn (join x y l m h hx hy hx' hy')
  intro p l hp
  obtain ⟨y,hy⟩ := foot p l hp
  obtain ⟨hyl,m,hpm,hym⟩ := (hy y).mpr rfl
  refine ⟨(y,m), ⟨hpm,hym,hyl⟩, ?_⟩
  rintro ⟨z,n⟩ ⟨hpn,hzn,hzl⟩
  have hzy := (hy z).mp ⟨hzl,n,hpn,hzn⟩
  subst z
  have hpy : p ≠ y := by rintro rfl; exact hp hyl
  rw [join p y n m hpy hpn hzn hpm hym]

end Swartz.Small

/-!
## The sharp case of Corollary 1.2

Use the 64 points of the binary vector space of dimension six. Each
row below gives the four elements of one two-dimensional subspace.
Lines are all translates of these six subspaces.
-/
namespace Swartz.Sharp
open Finset

abbrev V := BitVec 6
abbrev Dir := Fin 6
abbrev Index := Fin 4

def step : Dir → Index → V :=
  ![![0,1,2,3], ![0,21,42,63], ![0,57,30,39],
    ![0,45,54,27], ![0,4,8,12], ![0,16,32,48]]

set_option maxHeartbeats 2000000 in
lemma inj : ∀ d i j, step d i = step d j → i = j := by decide +kernel

lemma origin : ∀ d, step d 0 = 0 := by decide +kernel

lemma independent : ∀ d e i j, step d i ≠ 0 → step d i = step e j → d = e := by
  decide +kernel

lemma closed : ∀ d i j, ∃ k, step d i ^^^ step d j = step d k := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma foot_test : ∀ (d : Dir) (v : V), (¬ ∃ i, v = step d i) →
    ∃ i, ∀ j, (∃ e k, v ^^^ step d j = step e k) ↔ j = i := by
  decide +kernel

end Swartz.Sharp

namespace Swartz.Sharp
open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

/-- Use the natural indexing of six-bit words. -/
instance : Fintype V :=
  Fintype.ofEquiv (Fin (2^6)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl, fun _ => rfl⟩

lemma cancel (x y : V) : x ^^^ (x ^^^ y) = y := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

def line (p : V) (d : Dir) := univ.image fun i => p ^^^ step d i

def lines : Finset (Finset V) := univ.image fun w : V × Dir => line w.1 w.2

lemma mem_lines (p : V) (d : Dir) : line p d ∈ lines :=
  by unfold lines; exact mem_image.mpr ⟨(p,d),mem_univ _,rfl⟩

lemma mem_line {p x : V} {d : Dir} : x ∈ line p d ↔ ∃ i, p ^^^ x = step d i := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨i,cancel _ _⟩
  · rintro ⟨i,hi⟩
    exact mem_image.mpr ⟨i,mem_univ _,by rw [← hi, cancel]⟩

lemma self_mem (p : V) (d : Dir) : p ∈ line p d :=
  mem_line.mpr ⟨0, by rw [BitVec.xor_self, origin]; rfl⟩

lemma shift {p x : V} {d : Dir} (h : x ∈ line p d) :
    line p d ⊆ line x d := by
  intro y hy
  obtain ⟨i,hi⟩ := mem_line.mp h
  obtain ⟨j,hj⟩ := mem_line.mp hy
  obtain ⟨k,hk⟩ := closed d i j
  refine mem_line.mpr ⟨k,?_⟩
  rw [← hk, ← hi, ← hj, BitVec.xor_comm p x, BitVec.xor_assoc, cancel]

lemma rebase {p x : V} {d : Dir} (h : x ∈ line p d) :
    line p d = line x d :=
  Subset.antisymm (shift h) (shift (shift h (self_mem p d)))

lemma line_size (p : V) (d : Dir) : (line p d).card = 4 := by
  have hi : Function.Injective (fun i => p ^^^ step d i) := by
    intro i j he
    have hh := congrArg (fun z => p ^^^ z) he
    dsimp at hh
    rw [cancel, cancel] at hh
    exact inj d i j hh
  rw [line, card_image_of_injective _ hi, card_univ, Fintype.card_fin]

lemma unique_dir {x y : V} {d e : Dir} (hne : x ≠ y)
    (hd : y ∈ line x d) (he : y ∈ line x e) : d = e := by
  obtain ⟨i,hi⟩ := mem_line.mp hd
  obtain ⟨j,hj⟩ := mem_line.mp he
  exact independent d e i j (by rw [← hi]; exact mt BitVec.xor_eq_zero_iff.mp hne)
    (hi.symm.trans hj)

lemma line_injective (x : V) : Function.Injective (line x) := by
  intro d e he
  obtain ⟨y,hy,hne⟩ := exists_mem_ne (show 1 < (line x d).card by rw [line_size]; decide) x
  exact unique_dir hne.symm hy (he ▸ hy)

lemma col (x y : V) :
    (∃ M ∈ lines, x ∈ M ∧ y ∈ M) ↔ ∃ e k, x ^^^ y = step e k := by
  constructor
  · rintro ⟨M,hM,hx,hy⟩
    unfold lines at hM
    obtain ⟨⟨p,e⟩,_,rfl⟩ := mem_image.mp hM
    exact ⟨e,mem_line.mp (shift hx hy)⟩
  · rintro ⟨e,h⟩
    exact ⟨line x e,mem_lines x e,self_mem x e,mem_line.mpr h⟩

/-- The bound is attained for s = 3. -/
def example_3_5 : GQ V 3 5 where
  lines := lines
  size := by
    intro L hL
    unfold lines at hL
    obtain ⟨⟨p,d⟩,_,rfl⟩ := mem_image.mp hL
    exact line_size p d
  degree := by
    intro x
    have h : lines.filter (x ∈ ·) = univ.image (line x) := by
      ext L
      rw [mem_filter, mem_image]
      constructor
      · rintro ⟨hL,hx⟩
        unfold lines at hL
        obtain ⟨⟨p,d⟩,_,rfl⟩ := mem_image.mp hL
        exact ⟨d,mem_univ _,(rebase hx).symm⟩
      · rintro ⟨d,_,rfl⟩
        exact ⟨mem_lines x d, self_mem x d⟩
    rw [h, card_image_of_injective _ (line_injective x), card_univ, Fintype.card_fin]
  unique := by
    intro L hL M hM x y hn hx hy hx' hy'
    unfold lines at hL
    obtain ⟨⟨p,d⟩,_,rfl⟩ := mem_image.mp hL
    unfold lines at hM
    obtain ⟨⟨q,e⟩,_,rfl⟩ := mem_image.mp hM
    have he := unique_dir hn (shift hx hy) (shift hx' hy')
    exact (rebase hx).trans ((congrArg (line x) he).trans (rebase hx').symm)
  foot := by
    intro L hL x hn
    unfold lines at hL
    obtain ⟨⟨p,d⟩,_,rfl⟩ := mem_image.mp hL
    obtain ⟨i,hi⟩ := foot_test d (x ^^^ p) (by
      rw [BitVec.xor_comm]
      exact mt mem_line.mpr hn)
    refine ⟨p ^^^ step d i,⟨mem_image_of_mem _ (mem_univ i), (col _ _).mpr ?_⟩, ?_⟩
    · rw [← BitVec.xor_assoc]
      exact (hi i).mpr rfl
    · rintro y ⟨hy,hxy⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      have h := (col _ _).mp hxy
      rw [← BitVec.xor_assoc] at h
      rw [(hi j).mp h]

theorem sharp : Nonempty (GQ V 3 (3^2 - 3 - 1)) := ⟨example_3_5⟩

end Swartz.Sharp

namespace Swartz.Sharp
/-- The same example in the two-sorted incidence formulation of Corollary 1.2. -/
theorem example_3_5_incidence : IsGQ example_3_5.incident 3 (3^2-3-1) :=
  example_3_5.incidence_axioms
end Swartz.Sharp
