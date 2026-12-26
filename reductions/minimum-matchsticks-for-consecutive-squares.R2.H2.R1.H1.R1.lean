import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R2_H2_R1

-- Credit: @S-Cassini-5895
-- Uses the torus model of @ArcaneSgtPepper and the independent reflections
-- of @justinehler. Each branch is a finite test. Neither is assumed proved.
namespace OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H2_R1_H1_R1
open Finset

/- V and H are actual vertical and horizontal unit edges already used.
   Q projects the same vertical edges to starts at zero. The largest missing
   difference charges its value per fresh endpoint. Its continuation cost
   is reserved on lines outside the support of each current edge set.
   The tests split according to whether the first 45-pair touches an old
   line. They quantify over no unknown height or position functions. -/

def H1 : Prop :=
  let ends (a : (ZMod 144)) (k : ℕ) : Finset (ZMod 144) := {a,a+k}
  let strip (a b : (ZMod 144)) (k : ℕ) : (Finset ((ZMod 144) × (ZMod 144))) :=
    ends a k ×ˢ ((range k).image fun i : ℕ => b+i)
  let gap (A : Finset (ZMod 144)) :=
    ((Icc 1 47).filter fun k : ℕ => ∀ a ∈ A, a+(k : (ZMod 144)) ∉ A).sup id
  let step (f : Finset (ZMod 144) → ℕ) (A : Finset (ZMod 144)) : ℕ :=
    let k := gap A
    if k = 0 then 0 else
      univ.inf' univ_nonempty fun a : (ZMod 144) =>
        let B := A ∪ ends a k
        (B \ A).card * k + f B
  let price := step^[47] (fun _ => 0)
  let closed (V H Q : (Finset ((ZMod 144) × (ZMod 144)))) : Prop :=
    470 ≤ Q.card + price (Q.image Prod.fst) ∨
    939 ≤ V.card + price (V.image Prod.fst) + (H.card + price (H.image Prod.fst))
  let next (k : ℕ) (f : (Finset ((ZMod 144) × (ZMod 144))) → (Finset ((ZMod 144) × (ZMod 144))) → (Finset ((ZMod 144) × (ZMod 144))) → Prop) (V H Q : (Finset ((ZMod 144) × (ZMod 144)))) : Prop :=
    closed V H Q ∨ ∀ a b : (ZMod 144),
      f (V ∪ strip a b (k+1)) (H ∪ strip b a (k+1)) (Q ∪ strip a 0 (k+1))
  let safe (n : ℕ) := Nat.rec (motive := fun _ => (Finset ((ZMod 144) × (ZMod 144))) → (Finset ((ZMod 144) × (ZMod 144))) → (Finset ((ZMod 144) × (ZMod 144))) → Prop) closed next n
  let block := strip 0 0 47 ∪ strip 0 0 46
  ∀ a b : (ZMod 144), (a ∈ ({0,46,47} : Finset (ZMod 144)) ∨ a + 45 ∈ ({0,46,47} : Finset (ZMod 144))) →
    safe 44 (block ∪ strip a b 45) (block ∪ strip b a 45) (block ∪ strip a 0 45)

def H2 : Prop :=
  let ends (a : (ZMod 144)) (k : ℕ) : Finset (ZMod 144) := {a,a+k}
  let strip (a b : (ZMod 144)) (k : ℕ) : (Finset ((ZMod 144) × (ZMod 144))) :=
    ends a k ×ˢ ((range k).image fun i : ℕ => b+i)
  let gap (A : Finset (ZMod 144)) :=
    ((Icc 1 47).filter fun k : ℕ => ∀ a ∈ A, a+(k : (ZMod 144)) ∉ A).sup id
  let step (f : Finset (ZMod 144) → ℕ) (A : Finset (ZMod 144)) : ℕ :=
    let k := gap A
    if k = 0 then 0 else
      univ.inf' univ_nonempty fun a : (ZMod 144) =>
        let B := A ∪ ends a k
        (B \ A).card * k + f B
  let price := step^[47] (fun _ => 0)
  let closed (V H Q : (Finset ((ZMod 144) × (ZMod 144)))) : Prop :=
    470 ≤ Q.card + price (Q.image Prod.fst) ∨
    939 ≤ V.card + price (V.image Prod.fst) + (H.card + price (H.image Prod.fst))
  let next (k : ℕ) (f : (Finset ((ZMod 144) × (ZMod 144))) → (Finset ((ZMod 144) × (ZMod 144))) → (Finset ((ZMod 144) × (ZMod 144))) → Prop) (V H Q : (Finset ((ZMod 144) × (ZMod 144)))) : Prop :=
    closed V H Q ∨ ∀ a b : (ZMod 144),
      f (V ∪ strip a b (k+1)) (H ∪ strip b a (k+1)) (Q ∪ strip a 0 (k+1))
  let safe (n : ℕ) := Nat.rec (motive := fun _ => (Finset ((ZMod 144) × (ZMod 144))) → (Finset ((ZMod 144) × (ZMod 144))) → (Finset ((ZMod 144) × (ZMod 144))) → Prop) closed next n
  let block := strip 0 0 47 ∪ strip 0 0 46
  ∀ a b : (ZMod 144), ¬ (a ∈ ({0,46,47} : Finset (ZMod 144)) ∨ a + 45 ∈ ({0,46,47} : Finset (ZMod 144))) →
    safe 44 (block ∪ strip a b 45) (block ∪ strip b a 45) (block ∪ strip a 0 45)

section
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 5000 in
theorem main : H1 → H2 → OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H2_R1.H1 := by
  let ends (a : (ZMod 144)) (k : ℕ) : Finset (ZMod 144) := {a,a+k}
  let strip (a b : (ZMod 144)) (k : ℕ) : (Finset ((ZMod 144) × (ZMod 144))) :=
    ends a k ×ˢ ((range k).image fun i : ℕ => b+i)
  let gap (A : Finset (ZMod 144)) :=
    ((Icc 1 47).filter fun k : ℕ => ∀ a ∈ A, a+(k : (ZMod 144)) ∉ A).sup id
  let step (f : Finset (ZMod 144) → ℕ) (A : Finset (ZMod 144)) : ℕ :=
    let k := gap A
    if k = 0 then 0 else
      univ.inf' univ_nonempty fun a : (ZMod 144) =>
        let B := A ∪ ends a k
        (B \ A).card * k + f B
  let price := step^[47] (fun _ => 0)
  let closed (V H Q : (Finset ((ZMod 144) × (ZMod 144)))) : Prop :=
    470 ≤ Q.card + price (Q.image Prod.fst) ∨
    939 ≤ V.card + price (V.image Prod.fst) + (H.card + price (H.image Prod.fst))
  let next (k : ℕ) (f : (Finset ((ZMod 144) × (ZMod 144))) → (Finset ((ZMod 144) × (ZMod 144))) → (Finset ((ZMod 144) × (ZMod 144))) → Prop) (V H Q : (Finset ((ZMod 144) × (ZMod 144)))) : Prop :=
    closed V H Q ∨ ∀ a b : (ZMod 144),
      f (V ∪ strip a b (k+1)) (H ∪ strip b a (k+1)) (Q ∪ strip a 0 (k+1))
  let safe (n : ℕ) := Nat.rec (motive := fun _ => (Finset ((ZMod 144) × (ZMod 144))) → (Finset ((ZMod 144) × (ZMod 144))) → (Finset ((ZMod 144) × (ZMod 144))) → Prop) closed next n
  let D (x y : ℕ → (ZMod 144)) := (Icc 1 47).biUnion fun k => strip (x k) (y k) k
  let outside (S : (Finset ((ZMod 144) × (ZMod 144)))) (A : Finset (ZMod 144)) := S.filter fun p => p.1 ∉ A
  have reserve (x y : ℕ → (ZMod 144)) (A : Finset (ZMod 144)) :
      price A ≤ (outside (D x y) A).card := by
    unfold price
    generalize (47 : ℕ) = n
    induction n generalizing A with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      by_cases z : gap A = 0
      · simp only [step, if_pos z, Nat.zero_le]
      let k := gap A
      have hk : k ∈ Icc 1 47 := by
        have hi : k ≤ 47 :=
          Finset.sup_le fun i hi => (mem_Icc.mp (mem_filter.mp hi).1).2
        exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr z, hi⟩
      let B := A ∪ ends (x k) k
      let L := (range k).image fun i : ℕ => y k + i
      have len : L.card = k := by
        unfold L
        rw [card_image_of_injOn,card_range]
        intro i hi j hj e
        have v := congrArg ZMod.val (add_left_cancel e)
        have h := (mem_Icc.mp hk).2
        have a := mem_range.mp hi
        have b := mem_range.mp hj
        rw [ZMod.val_natCast_of_lt (by omega : i < 144),
          ZMod.val_natCast_of_lt (by omega : j < 144)] at v
        exact v
      let T := (B \ A) ×ˢ L
      have sub : T ∪ outside (D x y) B ⊆ outside (D x y) A := by
        intro p hp
        rcases mem_union.mp hp with h|h
        · obtain ⟨u,v⟩ := mem_product.mp h
          obtain ⟨u₁,u₂⟩ := mem_sdiff.mp u
          have hu := (mem_union.mp u₁).resolve_left u₂
          exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨k,hk,mem_product.mpr ⟨hu,v⟩⟩,u₂⟩
        · obtain ⟨hp₁,hp₂⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨hp₁,fun ha => hp₂ (mem_union_left _ ha)⟩
      have dis : Disjoint T (outside (D x y) B) := by
        rw [disjoint_left]
        intro p hp hw
        exact (mem_filter.mp hw).2 (mem_sdiff.mp (mem_product.mp hp).1).1
      have ub := card_le_card sub
      rw [card_union_of_disjoint dis,show T.card = (B \ A).card * k by
        rw [show T = (B \ A) ×ˢ L from rfl,card_product,len]] at ub
      simp only [step, if_neg z]
      exact le_trans (Finset.inf'_le _ (mem_univ (x k)))
        ((Nat.add_le_add_left (ih B) _).trans ub)
  have lower (x y : ℕ → (ZMod 144)) (V : (Finset ((ZMod 144) × (ZMod 144)))) (hV : V ⊆ D x y) :
      V.card + price (V.image Prod.fst) ≤ (D x y).card := by
    let T := outside (D x y) (V.image Prod.fst)
    have dis : Disjoint V T := by
      rw [disjoint_left]
      exact fun _ hp h => (mem_filter.mp h).2 (mem_image_of_mem _ hp)
    have sub : V ∪ T ⊆ D x y := union_subset hV (filter_subset _ _)
    have ub := card_le_card sub
    rw [card_union_of_disjoint dis] at ub
    exact (Nat.add_le_add_left (reserve x y _) _).trans ub
  have sound (x y : ℕ → (ZMod 144)) (small : (D x 0).card ≤ 469) (n : ℕ) (hn : n ≤ 47)
      (V H Q : (Finset ((ZMod 144) × (ZMod 144)))) (hv : V ⊆ D x y) (hh : H ⊆ D y x) (hq : Q ⊆ D x 0)
      (test : safe n V H Q) : 939 ≤ (D x y).card + (D y x).card := by
    have finish (V H Q : (Finset ((ZMod 144) × (ZMod 144)))) (hv : V ⊆ D x y) (hh : H ⊆ D y x) (hq : Q ⊆ D x 0)
        (ok : closed V H Q) : 939 ≤ (D x y).card + (D y x).card := by
      rcases ok with h|h
      · exact False.elim (Nat.not_succ_le_self 469 ((h.trans (lower x 0 Q hq)).trans small))
      exact h.trans (Nat.add_le_add (lower x y V hv) (lower y x H hh))
    induction n generalizing V H Q with
    | zero => exact finish _ _ _ hv hh hq test
    | succ n ih =>
      change next n (safe n) V H Q at test
      rcases test with h|h
      · exact finish _ _ _ hv hh hq h
      have extend (a b : ℕ → (ZMod 144)) : strip (a (n+1)) (b (n+1)) (n+1) ⊆ D a b :=
        fun _ he => mem_biUnion.mpr ⟨n+1,mem_Icc.mpr ⟨by omega,hn⟩,he⟩
      exact ih (by omega) _ _ _ (union_subset hv (extend x y)) (union_subset hh (extend y x))
        (union_subset hq (extend x 0)) (h (x (n+1)) (y (n+1)))
  intro one two x y x47 y47 x46 y46 _ _ small _ _ _
  let block := strip 0 0 47 ∪ strip 0 0 46
  have covers (a b : ℕ → (ZMod 144)) (a₁ : a 47 = 0) (b₁ : b 47 = 0)
      (a₂ : a 46 = 0) (b₂ : b 46 = 0) :
      block ∪ strip (a 45) (b 45) 45 ⊆ D a b := by
    have e (k : ℕ) (h : k ∈ Icc 1 47) : strip (a k) (b k) k ⊆ D a b :=
      fun _ hp => mem_biUnion.mpr ⟨k,h,hp⟩
    exact union_subset (union_subset (by simpa only [a₁,b₁] using e 47 (by decide))
      (by simpa only [a₂,b₂] using e 46 (by decide))) (e 45 (by decide))
  refine sound x y small 44 (by decide) _ _ _ (covers x y x47 y47 x46 y46)
    (covers y x y47 x47 y46 x46) (covers x 0 x47 rfl x46 rfl) ?_
  by_cases h : x 45 ∈ ({0,46,47} : Finset (ZMod 144)) ∨ x 45 + 45 ∈ ({0,46,47} : Finset (ZMod 144))
  · exact one _ _ h
  exact two _ _ h

end
end OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H2_R1_H1_R1
