import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H3_R1
import Mathlib

-- Credit: @S-Cassini-5895
-- Outward cutoff, building on PR #378892 and the wide-chain argument of
-- @yi908478-oss, PR #378133 (Apache-2.0). The Stick helpers below are
-- from the latter, including its attribution to @justinehler.
-- Source: https://github.com/yi908478-oss/open-math-agents/blob/c9913d89229f1f861da78383ea849a7f1c8d3c9e/proofs/minimum-matchsticks-for-consecutive-squares.R2.H1.R1.H2.lean
-- The new part allows missing distances at termination. A final gap g
-- pays one virtual point on levels 1 through g. Whenever g is positive,
-- eight extensions already give eleven actual points at those levels.
-- Thus the eleven-point level for the energy argument must be above g.
-- No unproved wide-chain theorem is imported or assumed.

namespace Stick

open Finset

def anchors : Finset (ZMod 144) := {0, 47, 93}

-- In increasing order of the representative, the six possible arcs are
-- 47-d, d, 93-d, 47+d, 144-d and 93+d. In the gaps the value is outside
-- the label interval [26,45].
def tag (t : ZMod 144) : ℕ :=
  if t.val ≤ 21 then 47 - t.val
  else if t.val ≤ 45 then t.val
  else if t.val ≤ 67 then 93 - t.val
  else if t.val ≤ 92 then t.val - 47
  else if t.val ≤ 118 then 144 - t.val
  else t.val - 93

def far (t : ZMod 144) : ZMod 144 :=
  if t.val ≤ 45 then 93 else if t.val ≤ 92 then 0 else 47

private def shortArc (x y : ZMod 144) : ℕ :=
  min (x - y).val (y - x).val

private abbrev anchorSpec (t : ZMod 144) (d : ℕ) : Prop :=
  t ∉ anchors ∧ tag t = d ∧ far t ∈ anchors ∧
    48 ≤ shortArc t (far t) ∧ shortArc t (far t) ≤ 98 - d

-- Check both directions at each of the three anchors, with twenty labels.
set_option maxHeartbeats 1600000 in
private theorem anchorCases (a : ZMod 144) (ha : a ∈ anchors) (i : Fin 20) :
    anchorSpec (a + ((26 + i.val : ℕ) : ZMod 144)) (26 + i.val) ∧
    anchorSpec (a - ((26 + i.val : ℕ) : ZMod 144)) (26 + i.val) := by
  simp only [anchors, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;> revert i <;> decide

theorem anchored (u : ZMod 144) (d : ℕ) (hl : 26 ≤ d) (hr : d ≤ 45)
    (ha : u ∈ anchors ∨ u + d ∈ anchors) :
    ∃ t : ZMod 144, (t = u ∨ t = u + d) ∧ t ∉ anchors ∧ tag t = d ∧ far t ∈ anchors ∧
      ∃ e : ℕ, 48 ≤ e ∧ e ≤ 98 - d ∧ (t + e = far t ∨ far t + e = t) := by
  let i : Fin 20 := ⟨d - 26, by omega⟩
  have hlabel : 26 + i.val = d := by
    change 26 + (d - 26) = d
    omega
  have hcase : ∃ t : ZMod 144, (t = u ∨ t = u + d) ∧ anchorSpec t d := by
    rcases ha with ha | ha
    · have h := (anchorCases u ha i).1
      rw [hlabel] at h
      exact ⟨u + d, Or.inr rfl, h⟩
    · have h := (anchorCases (u + d) ha i).2
      rw [hlabel, add_sub_cancel_right] at h
      exact ⟨u, Or.inl rfl, h⟩
  obtain ⟨t, ht, hna, htag, hf, hmin, hmax⟩ := hcase
  refine ⟨t, ht, hna, htag, hf, shortArc t (far t), hmin, hmax, ?_⟩
  unfold shortArc
  by_cases h : (t - far t).val ≤ (far t - t).val
  · right
    rw [min_eq_left h, ZMod.natCast_zmod_val]
    ring
  · left
    rw [min_eq_right (show (far t - t).val ≤ (t - far t).val by omega), ZMod.natCast_zmod_val]
    ring

end Stick

namespace Stick

open Finset

-- Adapted from @justinehler's mantel_level_ge_24 (Apache-2.0).
-- https://github.com/lefttosolve2/open-math-agents/blob/a477e4f74600d919d4686561cd1d0b33c9c436df/reductions/minimum-matchsticks-for-consecutive-squares.R2.H1.R1.lean#L332-L522
-- Here the allowed labels may have gaps. Both orientations of every label
-- occur among directed differences, and no three such differences sum to zero.

private theorem no_three_steps (a b c : ℕ)
    (ha : (26 ≤ a ∧ a ≤ 45) ∨ (99 ≤ a ∧ a ≤ 118))
    (hb : (26 ≤ b ∧ b ≤ 45) ∨ (99 ≤ b ∧ b ≤ 118))
    (hc : (26 ≤ c ∧ c ≤ 45) ∨ (99 ≤ c ∧ c ≤ 118))
    (hz : (a + b + c) % 144 = 0) : False := by
  omega

theorem mantel (A : Finset (ZMod 144)) (D : Finset ℕ)
    (hb : ∀ d ∈ D, 26 ≤ d ∧ d ≤ 45)
    (hc : ∀ d ∈ D, ∃ u ∈ A, u + (d : ZMod 144) ∈ A) :
    4 * D.card ≤ A.card ^ 2 := by
  by_cases hD : D.card = 0
  · simp [hD]
  let isEdge (u v : ZMod 144) : Prop := (v - u).val ∈ D ∨ (u - v).val ∈ D
  let E := (A ×ˢ A).filter fun p => isEdge p.1 p.2
  let N (u : ZMod 144) := A.filter fun v => isEdge u v
  have hsymm (u v : ZMod 144) : isEdge u v ↔ isEdge v u := by
    exact or_comm
  have hneg (u v : ZMod 144) (h : (v - u).val ∈ D) :
      (u - v).val = 144 - (v - u).val := by
    have hp := hb _ h
    have hn : v - u ≠ 0 := ZMod.val_pos.mp (by omega)
    rw [← neg_sub v u, ZMod.neg_val, if_neg hn]
  have hE_lb : 2 * D.card ≤ E.card := by
    let flipDist (d : ℕ) := 144 - d
    let diff (p : ZMod 144 × ZMod 144) := (p.2 - p.1).val
    have hpair (d : ℕ) (hd : d ∈ D) :
        d ∈ E.image diff ∧ flipDist d ∈ E.image diff := by
      obtain ⟨u, hu, hv⟩ := hc d hd
      let v := u + (d : ZMod 144)
      have hlim := hb d hd
      have hvu : (v - u).val = d := by
        have hdiff : v - u = (d : ZMod 144) := by
          unfold v
          ring
        rw [hdiff, ZMod.val_natCast_of_lt (by omega)]
      have h : (v - u).val ∈ D := by
        rw [hvu]
        exact hd
      constructor
      · exact mem_image.mpr ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, Or.inl h⟩, hvu⟩
      · refine mem_image.mpr ⟨(v, u), mem_filter.mpr ⟨mem_product.mpr ⟨hv, hu⟩, Or.inr h⟩, ?_⟩
        change (u - v).val = 144 - d
        rw [hneg u v h, hvu]
    have hdis : Disjoint D (D.image flipDist) := by
      rw [disjoint_left]
      intro x hx hrev
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hrev
      have h₁ := hb d hd
      have h₂ := hb _ hx
      unfold flipDist at h₂
      omega
    have hinj : Set.InjOn flipDist ↑D := by
      intro x hx y hy heq
      have h₁ := hb x hx
      have h₂ := hb y hy
      unfold flipDist at heq
      omega
    have hsub : D ∪ D.image flipDist ⊆ E.image diff := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · exact (hpair x h).1
      · obtain ⟨d, hd, rfl⟩ := mem_image.mp h
        exact (hpair d hd).2
    have hcount := (card_le_card hsub).trans card_image_le
    rw [card_union_of_disjoint hdis, card_image_of_injOn hinj] at hcount
    omega
  have hrange (u v : ZMod 144) (h : isEdge u v) :
      (26 ≤ (v - u).val ∧ (v - u).val ≤ 45) ∨
      (99 ≤ (v - u).val ∧ (v - u).val ≤ 118) := by
    rcases h with h | h
    · exact Or.inl (hb _ h)
    · right
      rw [hneg v u h]
      have := hb _ h
      omega
  have hno_tri (u v : ZMod 144) (huv : isEdge u v) : Disjoint (N u) (N v) := by
    rw [disjoint_left]
    intro w hwu hwv
    have huw : isEdge u w := (mem_filter.mp hwu).2
    have hvw : isEdge v w := (mem_filter.mp hwv).2
    apply no_three_steps _ _ _ (hrange u v huv) (hrange v w hvw) (hrange w u ((hsymm u w).mp huw))
    have hz : (((v - u).val + (w - v).val + (u - w).val : ℕ) : ZMod 144) = 0 := by
      simp only [Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    rw [← ZMod.val_natCast, hz, ZMod.val_zero]
  have hdeg_sum (p : ZMod 144 × ZMod 144) (hp : p ∈ E) :
      (N p.1).card + (N p.2).card ≤ A.card := by
    have huv : isEdge p.1 p.2 := (mem_filter.mp hp).2
    rw [← card_union_of_disjoint (hno_tri p.1 p.2 huv)]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  -- Count each vertex once for each directed edge starting there.
  have hsum (f : ZMod 144 → ℕ) :
      ∑ p ∈ E, f p.1 = ∑ u ∈ A, (N u).card * f u := by
    unfold E
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    change (∑ v ∈ A, if isEdge u v then f u else 0) = _
    rw [← Finset.sum_filter (fun v => isEdge u v) (fun _ => f u), Finset.sum_const, smul_eq_mul]
  have hE_card : E.card = ∑ u ∈ A, (N u).card := by
    simpa using hsum (fun _ => 1)
  have hsum1 : ∑ p ∈ E, (N p.1).card = ∑ u ∈ A, (N u).card ^ 2 := by
    simpa only [sq] using hsum (fun u => (N u).card)
  have hsum2 : ∑ p ∈ E, (N p.2).card = ∑ u ∈ A, (N u).card ^ 2 := by
    rw [← hsum1]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨u, v⟩ hp
      simp only [E, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, (hsymm u v).mp hp.2⟩
    · rintro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · rintro ⟨u, v⟩ hp
      refine ⟨(v, u), ?_, rfl⟩
      simp only [E, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, (hsymm u v).mp hp.2⟩
    · intro p _
      rfl
  have h2sum_sq : 2 * ∑ u ∈ A, (N u).card ^ 2 ≤ E.card * A.card := by
    have h := Finset.sum_le_sum hdeg_sum
    rw [Finset.sum_add_distrib, hsum1, hsum2, Finset.sum_const, smul_eq_mul] at h
    omega
  have hcs : E.card ^ 2 ≤ A.card * ∑ u ∈ A, (N u).card ^ 2 := by
    rw [hE_card]
    have h := sq_sum_le_card_mul_sum_sq (s := A) (f := fun u => ((N u).card : ℤ))
    exact_mod_cast h
  have hE_pos : 0 < E.card := by omega
  have h2E_le : 2 * E.card ≤ A.card ^ 2 := by
    refine Nat.le_of_mul_le_mul_right ?_ hE_pos
    calc
      _ = 2 * E.card ^ 2 := by ring
      _ ≤ 2 * (A.card * ∑ u ∈ A, (N u).card ^ 2) := Nat.mul_le_mul_left 2 hcs
      _ = A.card * (2 * ∑ u ∈ A, (N u).card ^ 2) := by ring
      _ ≤ A.card * (E.card * A.card) := Nat.mul_le_mul_left A.card h2sum_sq
      _ = A.card ^ 2 * E.card := by ring
  omega

end Stick

namespace Stick

open Finset

-- An anchor label determines a distinct point outside the three anchors.
-- Every remaining label is realized entirely among those outside points.
theorem layer (L : Finset (ZMod 144)) (k : ℕ) (hk : k ∈ Icc 26 45)
    (ha : anchors ⊆ L) (f : ℕ → ZMod 144) (E : Finset ℕ)
    (hf : ∀ d ∈ Icc k 45, f d ∈ L ∧ f d + d ∈ L)
    (he : ∀ d ∈ Icc k 45, d ∈ E ↔ f d ∈ anchors ∨ f d + d ∈ anchors)
    (t : ℕ → ZMod 144)
    (ht : ∀ d ∈ Icc k 45, d ∈ E → t d ∈ L ∧ t d ∉ anchors ∧ tag (t d) = d) :
    3 + (E ∩ Icc k 45).card ≤ L.card ∧
      4 * (46 - k - (E ∩ Icc k 45).card) ≤ (L.card - 3) ^ 2 := by
  have hthree : anchors.card = 3 := by decide
  constructor
  · have hcount : (E ∩ Icc k 45).card ≤ (L \ anchors).card := by
      refine card_le_card_of_injOn t ?_ ?_
      · intro d hd
        obtain ⟨hE, hi⟩ := mem_inter.mp hd
        obtain ⟨hl, hn, _⟩ := ht d hi hE
        exact mem_sdiff.mpr ⟨hl, hn⟩
      · intro a ha' b hb' hab
        obtain ⟨haE, hai⟩ := mem_inter.mp ha'
        obtain ⟨hbE, hbi⟩ := mem_inter.mp hb'
        exact (ht a hai haE).2.2.symm.trans ((congrArg tag hab).trans (ht b hbi hbE).2.2)
    have hsize := card_sdiff_add_card_eq_card ha
    omega
  · have hbounds (d : ℕ) (hd : d ∈ Icc k 45 \ E) : 26 ≤ d ∧ d ≤ 45 := by
      obtain ⟨hl, hr⟩ := mem_Icc.mp (mem_sdiff.mp hd).1
      exact ⟨(mem_Icc.mp hk).1.trans hl, hr⟩
    have hcover (d : ℕ) (hd : d ∈ Icc k 45 \ E) :
        ∃ u ∈ L \ anchors, u + (d : ZMod 144) ∈ L \ anchors := by
      obtain ⟨hi, hne⟩ := mem_sdiff.mp hd
      obtain ⟨hu, hv⟩ := hf d hi
      have hn := mt (he d hi).mpr hne
      exact ⟨f d, mem_sdiff.mpr ⟨hu, fun h => hn (Or.inl h)⟩,
        mem_sdiff.mpr ⟨hv, fun h => hn (Or.inr h)⟩⟩
    have h := mantel (L \ anchors) (Icc k 45 \ E) hbounds hcover
    rw [card_sdiff, Nat.card_Icc, card_sdiff_of_subset ha, hthree] at h
    exact h

theorem qdiff (E : Finset ℕ) (k : ℕ) (hk : k ≤ 45) :
    (E ∩ Icc k 45).card = (E ∩ Icc (k + 1) 45).card + if k ∈ E then 1 else 0 := by
  have hnext : (E ∩ Icc k 45).erase k = E ∩ Icc (k + 1) 45 := by
    ext d
    simp only [mem_erase, mem_inter, mem_Icc]
    constructor
    · rintro ⟨hne, hd, hl, hr⟩
      exact ⟨hd, by omega, hr⟩
    · rintro ⟨hd, hl, hr⟩
      exact ⟨by omega, hd, by omega, hr⟩
  rw [← hnext]
  by_cases h : k ∈ E
  · rw [if_pos h]
    exact (card_erase_add_one (mem_inter.mpr ⟨h, mem_Icc.mpr ⟨le_rfl, hk⟩⟩)).symm
  · have hmiss : k ∉ E ∩ Icc k 45 := fun ht => h (mem_inter.mp ht).1
    rw [if_neg h, erase_eq_of_notMem hmiss, add_zero]

end Stick

namespace Stick

open Finset

-- The first obstruction at each level follows by allowing as many
-- occupied anchor labels as there are non-anchor points.
def layerFloor (k : ℕ) : ℕ :=
  if k ≤ 26 then 11 else if k ≤ 30 then 10 else
  if k ≤ 34 then 9 else if k ≤ 37 then 8 else
  if k ≤ 40 then 7 else if k ≤ 42 then 6 else
  if k ≤ 44 then 5 else 4

theorem layerGap (k : ℕ) (hk : k ∈ Icc 26 45) :
    (layerFloor k - 4)^2 < 4 * (46 - k - (layerFloor k - 4)) := by
  have check : ∀ j : Fin 20, (layerFloor (26+j.val) - 4)^2 <
      4 * (46 - (26+j.val) - (layerFloor (26+j.val) - 4)) := by decide
  obtain ⟨lo, hi⟩ := mem_Icc.mp hk
  have t := check ⟨k-26, by omega⟩
  change (layerFloor (26+(k-26)) - 4)^2 <
    4 * (46 - (26+(k-26)) - (layerFloor (26+(k-26)) - 4)) at t
  rw [show 26+(k-26) = k by omega] at t
  exact t

theorem layerBound (k n q : ℕ) (hk : k ∈ Icc 26 45)
    (hn : 3 + q ≤ n) (he : 4 * (46-k-q) ≤ (n-3)^2) :
    layerFloor k ≤ n := by
  by_contra h
  have gap := layerGap k hk
  have sq : (n-3)^2 ≤ (layerFloor k - 4)^2 :=
    Nat.pow_le_pow_left (by omega) 2
  omega

set_option maxHeartbeats 1600000 in
theorem bounds (N q : ℕ → ℕ) (ht : (∑ k ∈ Icc 1 47, N k) ≤ 447) (hm : Antitone N)
    (h46 : 3 ≤ N 46) (h47 : 2 ≤ N 47)
    (h : ∀ k ∈ Icc 26 45, 3 + q k ≤ N k ∧ 4 * (46-k-q k) ≤ (N k-3)^2) :
    ∃ i ∈ Icc 1 10, N i = 11 ∧ (∑ k ∈ Icc 27 45, N k) ≤ 157-i := by
  have floorAt (k : ℕ) (hk : k ∈ Icc 26 45) : layerFloor k ≤ N k :=
    layerBound k (N k) (q k) hk (h k hk).1 (h k hk).2
  have low (k : ℕ) (hk : k ≤ 26) : 11 ≤ N k := by
    have h26 : 11 ≤ N 26 := floorAt 26 (by decide)
    exact h26.trans (hm hk)
  have middle : 147 ≤ ∑ k ∈ Icc 27 45, N k := by
    have total : (∑ k ∈ Icc 27 45, layerFloor k) = 147 := by decide
    rw [← total]
    refine sum_le_sum fun k hk => floorAt k ?_
    obtain ⟨l, u⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨by omega, u⟩
  have head : (∑ k ∈ Icc 1 26, N k) = 286 + ∑ k ∈ Icc 1 26, (N k-11) := by
    calc
      _ = ∑ k ∈ Icc 1 26, (11 + (N k-11)) := by
        refine sum_congr rfl fun k hk => ?_
        have := low k (mem_Icc.mp hk).2
        omega
      _ = _ := by rw [sum_add_distrib, sum_const]; norm_num [Nat.card_Icc]
  have partition : Icc (1 : ℕ) 47 =
      (Icc 1 26 ∪ Icc 27 45) ∪ {46,47} := by
    ext k
    simp only [mem_Icc, mem_union, mem_insert, mem_singleton]
    omega
  have d₁ : Disjoint (Icc (1 : ℕ) 26) (Icc 27 45) := by
    rw [disjoint_left]
    intro k h₁ h₂
    have left := (mem_Icc.mp h₁).2
    have right := (mem_Icc.mp h₂).1
    omega
  have d₂ : Disjoint (Icc (1 : ℕ) 26 ∪ Icc 27 45) {46,47} := by
    rw [disjoint_left]
    intro k h₁ h₂
    simp only [mem_union, mem_Icc] at h₁
    simp only [mem_insert, mem_singleton] at h₂
    omega
  rw [partition, sum_union d₂, sum_union d₁, sum_pair (by decide : (46 : ℕ) ≠ 47),
    head] at ht
  -- Choose the first index whose whole prefix could not have an extra point.
  let i := 157 - ∑ k ∈ Icc 27 45, N k
  have hi : 1 ≤ i ∧ i ≤ 10 := by dsimp only [i]; omega
  refine ⟨i, mem_Icc.mpr hi, ?_, by dsimp only [i]; omega⟩
  have h₀ := low i (by omega)
  by_contra hne
  have hsub : Icc 1 i ⊆ Icc 1 26 := by
    intro k hk
    exact mem_Icc.mpr ⟨(mem_Icc.mp hk).1, (mem_Icc.mp hk).2.trans (by omega)⟩
  have extra : i ≤ ∑ k ∈ Icc 1 26, (N k-11) := by
    calc
      i = ∑ _k ∈ Icc 1 i, (1 : ℕ) := by simp [Nat.card_Icc]
      _ ≤ ∑ k ∈ Icc 1 i, (N k-11) := by
        refine sum_le_sum fun k hk => ?_
        have := hm (mem_Icc.mp hk).2
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  dsimp only [i] at extra
  omega

end Stick

namespace Stick

open Finset

-- Lower bounds for the extra unordered pairs, in units of 1/10000.
def budget (k : ℕ) : ℕ :=
  match k with
  | 27 => 76
  | 28 => 304
  | 29 => 682
  | 30 => 1206
  | 31 => 1874
  | 32 => 2680
  | 33 => 3616
  | 34 => 4678
  | 35 => 5858
  | 36 => 7144
  | 37 => 8528
  | 38 => 9999
  | 39 => 11547
  | 40 => 13158
  | 41 => 14822
  | 42 => 16526
  | 43 => 18256
  | 44 => 20000
  | 45 => 21741
  | _ => 0

def costRead (p a b c d e f g h i : ℕ) : ℕ :=
  match p with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e
  | 5 => f | 6 => g | 7 => h | 8 => i | _ => 0

-- At the entrance to level k the state p counts the anchor labels
-- already seen at levels k through 45. The potential accounts for all
-- smaller levels down to 27. Only feasible transitions are needed.
def costAt (k p : ℕ) : ℕ :=
  match k with
  | 28 => costRead p 600000 600000 34176 34100 34100 34100 31076 31000 34100
  | 29 => costRead p 600000 68580 68276 68200 68200 62380 62076 62000 68200
  | 30 => costRead p 103362 102680 102376 102300 94062 93380 93076 93000 102300
  | 31 => costRead p 137462 136780 136476 126268 125062 124380 124076 124000 136400
  | 32 => costRead p 171562 170880 159142 157268 156062 153850 151976 155000 170500
  | 33 => costRead p 205662 192822 190142 188268 184430 181750 179876 186000 204600
  | 34 => costRead p 227438 223822 221142 215946 212330 209650 207776 217000 238700
  | 35 => costRead p 258438 254822 248524 243846 240230 237550 235676 248000 272800
  | 36 => costRead p 289438 282282 276424 271746 268130 262350 263576 279000 306900
  | 37 => costRead p 317326 310182 304324 299646 292930 287150 291476 310000 341000
  | 38 => costRead p 345226 338082 332224 324446 317730 311950 319376 341000 375100
  | 39 => costRead p 373126 365982 357024 349246 339430 336750 347276 372000 409200
  | 40 => costRead p 401026 390782 381824 370946 361130 361550 375176 403000 443300
  | 41 => costRead p 425826 415582 403524 392646 382830 386350 403076 434000 477400
  | 42 => costRead p 450626 437282 425224 411246 404530 411150 430976 465000 511500
  | 43 => costRead p 472326 458982 443824 429846 426230 435950 458876 496000 545600
  | 44 => costRead p 494026 477580 459324 448446 447930 460750 486776 527000 579700
  | 45 => costRead p 512626 493080 474824 467046 469630 485550 514676 558000 600000
  | 46 => costRead p 527221 505480 490324 485646 491330 510350 542576 589000 600000
  | _ => 0

abbrev dynRow (k : ℕ) : Prop :=
  ∀ (p : Fin 9) (e : Fin 2) (n : Fin 9),
    p.val + e.val ≤ n.val →
    4 * (46 - k - (p.val + e.val)) ≤ n.val ^ 2 →
    costAt (k+1) p.val ≤
      costAt k (p.val + e.val) + 3100 * (n.val + 3) + e.val * budget k

set_option maxHeartbeats 1600000 in
theorem cost27 : dynRow 27 := by decide

set_option maxHeartbeats 1600000 in
theorem cost28 : dynRow 28 := by decide

set_option maxHeartbeats 1600000 in
theorem cost29 : dynRow 29 := by decide

set_option maxHeartbeats 1600000 in
theorem cost30 : dynRow 30 := by decide

set_option maxHeartbeats 1600000 in
theorem cost31 : dynRow 31 := by decide

set_option maxHeartbeats 1600000 in
theorem cost32 : dynRow 32 := by decide

set_option maxHeartbeats 1600000 in
theorem cost33 : dynRow 33 := by decide

set_option maxHeartbeats 1600000 in
theorem cost34 : dynRow 34 := by decide

set_option maxHeartbeats 1600000 in
theorem cost35 : dynRow 35 := by decide

set_option maxHeartbeats 1600000 in
theorem cost36 : dynRow 36 := by decide

set_option maxHeartbeats 1600000 in
theorem cost37 : dynRow 37 := by decide

set_option maxHeartbeats 1600000 in
theorem cost38 : dynRow 38 := by decide

set_option maxHeartbeats 1600000 in
theorem cost39 : dynRow 39 := by decide

set_option maxHeartbeats 1600000 in
theorem cost40 : dynRow 40 := by decide

set_option maxHeartbeats 1600000 in
theorem cost41 : dynRow 41 := by decide

set_option maxHeartbeats 1600000 in
theorem cost42 : dynRow 42 := by decide

set_option maxHeartbeats 1600000 in
theorem cost43 : dynRow 43 := by decide

set_option maxHeartbeats 1600000 in
theorem cost44 : dynRow 44 := by decide

set_option maxHeartbeats 1600000 in
theorem cost45 : dynRow 45 := by decide

theorem costTable (k : ℕ) (hk : k ∈ Icc 27 45) : dynRow k := by
  obtain ⟨lo, hi⟩ := mem_Icc.mp hk
  interval_cases k
  · exact cost27
  · exact cost28
  · exact cost29
  · exact cost30
  · exact cost31
  · exact cost32
  · exact cost33
  · exact cost34
  · exact cost35
  · exact cost36
  · exact cost37
  · exact cost38
  · exact cost39
  · exact cost40
  · exact cost41
  · exact cost42
  · exact cost43
  · exact cost44
  · exact cost45

set_option maxHeartbeats 1600000 in
theorem dyn (N q W : ℕ → ℕ) (hq : q 46 = 0)
    (h : ∀ k ∈ Icc 27 45, q (k+1) ≤ q k ∧ q k ≤ q (k+1)+1 ∧
      3 + q k ≤ N k ∧ N k ≤ 11 ∧ 4 * (46-k-q k) ≤ (N k-3)^2)
    (hw : ∀ k ∈ Icc 27 45, budget k ≤ W (98-k)) :
    527200 ≤ 3100 * (∑ k ∈ Icc 27 45, N k) +
      ∑ k ∈ Icc 27 45, (q k - q (k+1)) * W (98-k) := by
  have step (k : ℕ) (hk : k ∈ Icc 27 45) :
      costAt (k+1) (q (k+1)) ≤ costAt k (q k) + 3100 * N k +
        (q k - q (k+1)) * W (98-k) := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h k hk
    have eq : q (k+1) + (q k - q (k+1)) = q k := by omega
    have z := costTable k hk ⟨q (k+1), by omega⟩
      ⟨q k - q (k+1), by omega⟩ ⟨N k - 3, by omega⟩
    change q (k+1) + (q k - q (k+1)) ≤ N k - 3 →
      4 * (46 - k - (q (k+1) + (q k - q (k+1)))) ≤ (N k - 3)^2 →
      costAt (k+1) (q (k+1)) ≤ costAt k (q (k+1) + (q k - q (k+1))) +
        3100 * (N k - 3 + 3) + (q k - q (k+1)) * budget k at z
    rw [eq] at z
    have cert := z (by omega) h₅
    rw [Nat.sub_add_cancel (by omega : 3 ≤ N k)] at cert
    have inc := Nat.mul_le_mul_left (q k - q (k+1)) (hw k hk)
    omega
  have accum (j : ℕ) (hj : j ≤ 19) :
      costAt (27+j) (q (27+j)) ≤
        3100 * (∑ k ∈ Ico 27 (27+j), N k) +
          ∑ k ∈ Ico 27 (27+j), (q k - q (k+1)) * W (98-k) := by
    induction j with
    | zero =>
      change 0 ≤ _
      exact Nat.zero_le _
    | succ j ih =>
      have prev := ih (by omega)
      have nxt := step (27+j) (mem_Icc.mpr ⟨by omega, by omega⟩)
      have si : Ico 27 (27+j.succ) = insert (27+j) (Ico 27 (27+j)) := by
        ext t
        simp only [mem_Ico, mem_insert]
        omega
      have hn : 27+j ∉ Ico 27 (27+j) := by simp
      rw [si, sum_insert hn, sum_insert hn, Nat.mul_add, show 27+j.succ = 27+j+1 by omega]
      omega
  have z := accum 19 (by decide)
  have hi : Ico 27 (27+19) = Icc 27 45 := by
    ext t
    simp only [mem_Ico, mem_Icc]
    omega
  rw [hi, show (27:ℕ)+19 = 46 by decide, hq] at z
  exact le_trans (by decide : 527200 ≤ costAt 46 0) z

end Stick

namespace Stick

open Finset

-- The integer vector method and the quadratic sum identities are adapted
-- from @justinehler's fourier_level_19 (Apache-2.0).
-- https://github.com/lefttosolve2/open-math-agents/blob/4542515b24457fd39c6664400e056afa2a474747/reductions/minimum-matchsticks-for-consecutive-squares.R2.H1.R1.lean#L118-L328
-- The radius here is 10000. The full table includes the distances of
-- extra pairs beyond 47. No real-valued approximation enters the proof.

def coordX (i : ℕ) : ℤ :=
  match i with
  | 0 => 10000 | 1 => 9961 | 2 => 9848 | 3 => 9659 | 4 => 9396 | 5 => 9063
  | 6 => 8660 | 7 => 8191 | 8 => 7660 | 9 => 7071 | 10 => 6427 | 11 => 5735
  | 12 => 5000 | 13 => 4226 | 14 => 3420 | 15 => 2588 | 16 => 1736 | 17 => 871
  | 18 => 0 | 19 => -871 | 20 => -1736 | 21 => -2588 | 22 => -3420 | 23 => -4226
  | 24 => -4999 | 25 => -5735 | 26 => -6427 | 27 => -7071 | 28 => -7660 | 29 => -8191
  | 30 => -8660 | 31 => -9063 | 32 => -9396 | 33 => -9659 | 34 => -9848 | 35 => -9961
  | _ => 0

def coordY (i : ℕ) : ℤ :=
  match i with
  | 0 => 0 | 1 => 871 | 2 => 1736 | 3 => 2588 | 4 => 3420 | 5 => 4226
  | 6 => 4999 | 7 => 5735 | 8 => 6427 | 9 => 7071 | 10 => 7660 | 11 => 8191
  | 12 => 8660 | 13 => 9063 | 14 => 9396 | 15 => 9659 | 16 => 9848 | 17 => 9961
  | 18 => 10000 | 19 => 9961 | 20 => 9848 | 21 => 9659 | 22 => 9396 | 23 => 9063
  | 24 => 8660 | 25 => 8191 | 26 => 7660 | 27 => 7071 | 28 => 6427 | 29 => 5735
  | 30 => 5000 | 31 => 4226 | 32 => 3420 | 33 => 2588 | 34 => 1736 | 35 => 871
  | _ => 0

def W (i : ℕ) : ℕ :=
  match i with
  | 0 => 0 | 1 => 76 | 2 => 304 | 3 => 682 | 4 => 1206 | 5 => 1874
  | 6 => 2680 | 7 => 3616 | 8 => 4678 | 9 => 5858 | 10 => 7144 | 11 => 8528
  | 12 => 9999 | 13 => 11547 | 14 => 13158 | 15 => 14822 | 16 => 16526 | 17 => 18256
  | 18 => 20000 | 19 => 21741 | 20 => 23470 | 21 => 25173 | 22 => 26838 | 23 => 28450
  | 24 => 29997 | 25 => 31467 | 26 => 32852 | 27 => 34138 | 28 => 35317 | 29 => 36379
  | 30 => 37317 | 31 => 38122 | 32 => 38790 | 33 => 39314 | 34 => 39692 | 35 => 39920
  | 36 => 39996 | 37 => 39920 | 38 => 39692 | 39 => 39314 | 40 => 38790 | 41 => 38122
  | 42 => 37317 | 43 => 36379 | 44 => 35317 | 45 => 34138 | 46 => 32852 | 47 => 31467
  | 48 => 29997 | 49 => 28450 | 50 => 26838 | 51 => 25173 | 52 => 23470 | 53 => 21741
  | 54 => 20000 | 55 => 18256 | 56 => 16526 | 57 => 14822 | 58 => 13158 | 59 => 11547
  | 60 => 9999 | 61 => 8528 | 62 => 7144 | 63 => 5858 | 64 => 4678 | 65 => 3616
  | 66 => 2680 | 67 => 1874 | 68 => 1206 | 69 => 682 | 70 => 304 | 71 => 76
  | 72 => 0
  | _ => 0

def wave72 (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n % 72 < 36 then f (n % 72) else -f (n % 72 - 36)

def vx (u : ZMod 144) : ℤ := wave72 coordX u.val

def vy (u : ZMod 144) : ℤ := wave72 coordY u.val

def ker (u v : ZMod 144) : ℤ :=
  100000000 - (vx u * vx v + vy u * vy v)

theorem kerSymm (u v : ZMod 144) : ker u v = ker v u := by
  unfold ker
  rw [mul_comm (vx u), mul_comm (vy u)]

theorem vecNorm (u : ZMod 144) : vx u ^ 2 + vy u ^ 2 ≤ 100000000 := by
  have tab : ∀ i : Fin 36, coordX i.val ^ 2 + coordY i.val ^ 2 ≤ 100000000 := by decide
  dsimp only [vx, vy, wave72]
  split_ifs with h
  · exact tab ⟨u.val % 72, h⟩
  · simpa only [neg_sq] using tab ⟨u.val % 72 - 36, by omega⟩

theorem kerNN (u v : ZMod 144) : 0 ≤ ker u v := by
  have hsq : 0 ≤ (vx u - vx v)^2 + (vy u - vy v)^2 := by positivity
  unfold ker
  nlinarith only [vecNorm u, vecNorm v, hsq]

theorem kerUpper (A : Finset (ZMod 144)) :
    (∑ p ∈ A ×ˢ A, ker p.1 p.2) ≤ 100000000 * (A.card : ℤ)^2 := by
  have square (f : ZMod 144 → ℤ) :
      (∑ u ∈ A, ∑ v ∈ A, f u * f v) = (∑ u ∈ A, f u)^2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
  have splitSum : (∑ p ∈ A ×ˢ A, ker p.1 p.2) =
      100000000 * (A.card : ℤ)^2 - ((∑ u ∈ A, vx u)^2 + (∑ u ∈ A, vy u)^2) := by
    rw [Finset.sum_product]
    simp only [ker, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul]
    rw [square vx, square vy]
    ring
  rw [splitSum]
  exact sub_le_self _ (by positivity)

theorem waveHalf (f : ℕ → ℤ) (n : ℕ) : wave72 f (n+36) = -wave72 f n := by
  dsimp only [wave72]
  split_ifs with h₁ h₂ h₃
  · omega
  · have hd : (n+36) % 72 = n % 72 - 36 := by omega
    rw [hd, neg_neg]
  · have hd : (n+36) % 72 - 36 = n % 72 := by omega
    rw [hd]
  · omega

theorem waveAdd (f : ℕ → ℤ) (u : ZMod 144) (d : ℕ) (hd : d ≤ 71) :
    wave72 f (u + d).val = wave72 f (u.val % 72 + d) := by
  have hval : (u + (d : ZMod 144)).val % 72 = (u.val + d) % 72 := by
    rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega)]
    exact Nat.mod_mod_of_dvd (u.val + d) (by decide : 72 ∣ 144)
  dsimp only [wave72]
  rw [hval, Nat.mod_add_mod]

abbrev kerEntry (i d : ℕ) : Prop :=
  10000 * (W d : ℤ) ≤ 2 * (100000000 -
    (wave72 coordX i * wave72 coordX (i+d) +
      wave72 coordY i * wave72 coordY (i+d)))

set_option maxHeartbeats 2200000 in
theorem kerBlock0 : ∀ (i : Fin 36) (d : Fin 18),
    kerEntry i.val (d.val + 0) := by decide

set_option maxHeartbeats 2200000 in
theorem kerBlock18 : ∀ (i : Fin 36) (d : Fin 18),
    kerEntry i.val (d.val + 18) := by decide

set_option maxHeartbeats 2200000 in
theorem kerBlock36 : ∀ (i : Fin 36) (d : Fin 18),
    kerEntry i.val (d.val + 36) := by decide

set_option maxHeartbeats 2200000 in
theorem kerBlock54 : ∀ (i : Fin 36) (d : Fin 18),
    kerEntry i.val (d.val + 54) := by decide

theorem kerFirst (i d : ℕ) (hi : i < 36) (hd : d ≤ 71) : kerEntry i d := by
  by_cases h₁ : d < 18
  · exact kerBlock0 ⟨i, hi⟩ ⟨d, h₁⟩
  by_cases h₂ : d < 36
  · simpa only [Nat.sub_add_cancel (by omega : 18 ≤ d)] using
      kerBlock18 ⟨i, hi⟩ ⟨d-18, by omega⟩
  by_cases h₃ : d < 54
  · simpa only [Nat.sub_add_cancel (by omega : 36 ≤ d)] using
      kerBlock36 ⟨i, hi⟩ ⟨d-36, by omega⟩
  · simpa only [Nat.sub_add_cancel (by omega : 54 ≤ d)] using
      kerBlock54 ⟨i, hi⟩ ⟨d-54, by omega⟩

theorem kerBound (u : ZMod 144) (d : ℕ) (hd : d ≤ 71) :
    10000 * (W d : ℤ) ≤ 2 * ker u (u + d) := by
  have period (f : ℕ → ℤ) : wave72 f u.val = wave72 f (u.val % 72) := by
    simp [wave72]
  unfold ker vx vy
  rw [waveAdd coordX u d hd, waveAdd coordY u d hd, period coordX, period coordY]
  by_cases h : u.val % 72 < 36
  · exact kerFirst _ _ h hd
  · set r := u.val % 72 - 36
    have hr : r < 36 := by omega
    have hu : u.val % 72 = r + 36 := by omega
    have ha : r + 36 + d = r + d + 36 := by omega
    rw [hu, ha, waveHalf coordX r, waveHalf coordY r, waveHalf coordX (r+d),
      waveHalf coordY (r+d), neg_mul_neg, neg_mul_neg]
    exact kerFirst _ _ hr hd

set_option maxHeartbeats 1600000 in
theorem Wmono (d e : ℕ) (h : 48 ≤ d) (hde : d ≤ e) (he : e ≤ 71) : W e ≤ W d := by
  have tab : ∀ i j : Fin 24, i.val ≤ j.val → W (48+j.val) ≤ W (48+i.val) := by decide
  have t := tab ⟨d-48, by omega⟩ ⟨e-48, by omega⟩
    (by change d-48 ≤ e-48; omega)
  change W (48+(e-48)) ≤ W (48+(d-48)) at t
  rw [show 48+(e-48) = e by omega, show 48+(d-48) = d by omega] at t
  exact t

set_option maxHeartbeats 1600000 in
theorem Wcap (i : ℕ) (hi : i ∈ Icc 1 10) :
    3100*(157-i) + 1210000 < 527200 + W 51 + ∑ j ∈ Icc i 47, W j := by
  obtain ⟨lo, hi'⟩ := mem_Icc.mp hi
  interval_cases i <;> decide

theorem above (k : ℕ) (hk : k ∈ Icc 27 45) : budget k ≤ W (98-k) := by
  obtain ⟨lo, hi⟩ := mem_Icc.mp hk
  interval_cases k <;> decide

end Stick

namespace Stick

open Finset

-- Select one orientation of each pair. The opposite orientations have
-- the same weight and form a second, disjoint set of ordered pairs.
set_option maxHeartbeats 1600000 in
theorem energy (A : Finset (ZMod 144)) (I J : Finset ℕ)
    (P Q : ℕ → ZMod 144 × ZMod 144) (R : ZMod 144 × ZMod 144)
    (w : ℕ → ℕ) (v : ℕ) (z : ℕ → ℕ)
    (hP : ∀ i ∈ I, P i ∈ A ×ˢ A ∧ 10000 * (w i : ℤ) ≤ 2 * ker (P i).1 (P i).2)
    (hR : R ∈ A ×ˢ A ∧ 10000 * (v : ℤ) ≤ 2 * ker R.1 R.2)
    (hQ : ∀ j ∈ J, Q j ∈ A ×ˢ A ∧ 10000 * (z j : ℤ) ≤ 2 * ker (Q j).1 (Q j).2)
    (ip : Set.InjOn P ↑I) (iq : Set.InjOn Q ↑J)
    (pr : ∀ i ∈ I, P i ≠ R) (pq : ∀ i ∈ I, ∀ j ∈ J, P i ≠ Q j)
    (rq : ∀ j ∈ J, R ≠ Q j)
    (anti : ∀ x ∈ insert R ((I.image P) ∪ (J.image Q)),
      x.swap ∉ insert R ((I.image P) ∪ (J.image Q))) :
    (∑ i ∈ I, w i) + v + (∑ j ∈ J, z j) ≤ 10000 * A.card ^ 2 := by
  let F := insert R (I.image P ∪ J.image Q)
  let K := fun x : ZMod 144 × ZMod 144 => ker x.1 x.2
  have sub : F ⊆ A ×ˢ A := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hu
    · exact hR.1
    rcases mem_union.mp hu with hp | hq
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      exact (hP i hi).1
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hq
      exact (hQ j hj).1
  have both : F ∪ F.image Prod.swap ⊆ A ×ˢ A := by
    intro x hx
    rcases mem_union.mp hx with hp | hq
    · exact sub hp
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
      obtain ⟨a, b⟩ := mem_product.mp (sub hy)
      exact mem_product.mpr ⟨b, a⟩
  have dis : Disjoint F (F.image Prod.swap) := by
    rw [disjoint_left]
    intro x hx hs
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    exact anti y hy hx
  have rev : (∑ y ∈ F.image Prod.swap, K y) = ∑ x ∈ F, K x := by
    have inj : Set.InjOn Prod.swap (F : Set (ZMod 144 × ZMod 144)) := by
      intro x _ y _ he
      simpa only [Prod.swap_swap] using congrArg Prod.swap he
    rw [sum_image inj]
    exact sum_congr rfl fun x _ => kerSymm x.2 x.1
  have upper : (∑ x ∈ F ∪ F.image Prod.swap, K x) ≤ 100000000 * (A.card : ℤ)^2 := by
    calc
      _ ≤ ∑ x ∈ A ×ˢ A, K x :=
        sum_le_sum_of_subset_of_nonneg both fun x _ _ => kerNN x.1 x.2
      _ ≤ _ := kerUpper A
  have sep : Disjoint (I.image P) (J.image Q) := by
    rw [disjoint_left]
    intro x hp hq
    obtain ⟨i, hi, h₁⟩ := mem_image.mp hp
    obtain ⟨j, hj, h₂⟩ := mem_image.mp hq
    exact pq i hi j hj (h₁.trans h₂.symm)
  have fresh : R ∉ I.image P ∪ J.image Q := by
    intro hr
    rcases mem_union.mp hr with hp | hq
    · obtain ⟨i, hi, he⟩ := mem_image.mp hp
      exact pr i hi he
    · obtain ⟨j, hj, he⟩ := mem_image.mp hq
      exact rq j hj he.symm
  have part : (∑ x ∈ F, K x) =
      K R + ((∑ i ∈ I, K (P i)) + (∑ j ∈ J, K (Q j))) := by
    dsimp only [F]
    rw [sum_insert fresh, sum_union sep, sum_image ip, sum_image iq]
  rw [sum_union dis, rev, part] at upper
  have wp : 10000 * (∑ i ∈ I, (w i : ℤ)) ≤ 2 * (∑ i ∈ I, K (P i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact sum_le_sum fun i hi => (hP i hi).2
  have wq : 10000 * (∑ j ∈ J, (z j : ℤ)) ≤ 2 * (∑ j ∈ J, K (Q j)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact sum_le_sum fun j hj => (hQ j hj).2
  have wr : 10000 * (v : ℤ) ≤ 2 * K R := hR.2
  have ret : (∑ i ∈ I, (w i : ℤ)) + (v : ℤ) + (∑ j ∈ J, (z j : ℤ)) ≤
      10000 * (A.card : ℤ)^2 := by
    linarith only [upper, wp, wq, wr]
  apply Int.ofNat_le.mp
  push_cast
  exact ret

end Stick

namespace Stick
open Finset
abbrev Site := ZMod 144
abbrev Edge := Site × Site

def span (x : Edge) := (x.2 - x.1).val

theorem span_add (u : Site) (d : ℕ) (h : d < 144) : span (u,u+d) = d := by
  change (u + (d : Site) - u).val = d
  rw [add_sub_cancel_left, ZMod.val_natCast_of_lt h]

theorem noReverse (B : Finset Edge) (h : ∀ x ∈ B, 1 ≤ span x ∧ span x ≤ 71) :
    ∀ x ∈ B, x.swap ∉ B := by
  intro x hx hy
  have lo := h x hx
  have hi := h x.swap hy
  change 1 ≤ (x.1 - x.2).val ∧ (x.1 - x.2).val ≤ 71 at hi
  have e : x.1 - x.2 = -(x.2 - x.1) := (neg_sub _ _).symm
  have ne : x.2 - x.1 ≠ 0 := by
    intro he
    have l := lo.1
    simp [span, he] at l
  let _ : NeZero (x.2 - x.1) := ⟨ne⟩
  rw [e, ZMod.val_neg_of_ne_zero] at hi
  unfold span at lo
  omega

/-- Orient a pair along its shorter arc. -/
def short (u v : Site) : Edge := if span (u,v) ≤ 71 then (u,v) else (v,u)

theorem short_eq (u v : Site) (e : ℕ) (hl : 48 ≤ e) (hh : e ≤ 71)
    (h : u + e = v ∨ v + e = u) :
    span (short u v) = e := by
  rcases h with rfl | rfl
  · have hu := span_add u e (by omega)
    simp only [short, hu, hh, if_true]
  · have hn : ¬ span (v + e,v) ≤ 71 := by
      have ne : (e : Site) ≠ 0 := by
        intro he
        have h' : (e : Site).val = e := ZMod.val_natCast_of_lt (by omega)
        rw [he, ZMod.val_zero] at h'
        omega
      let _ : NeZero (e : Site) := ⟨ne⟩
      change ¬(v - (v + (e : Site))).val ≤ 71
      rw [show v - (v + (e : Site)) = -(e : Site) by abel,
        ZMod.val_neg_of_ne_zero, ZMod.val_natCast_of_lt (by omega : e < 144)]
      omega
    rw [short, if_neg hn, span_add _ _ (by omega)]

theorem kerEdge (x : Edge) (h : span x ≤ 71) :
    10000 * (W (span x) : ℤ) ≤ 2 * ker x.1 x.2 := by
  have a := kerBound x.1 (span x) h
  have b : x.1 + (span x : Site) = x.2 := by
    unfold span
    rw [ZMod.natCast_zmod_val]
    abel
  rwa [b] at a

theorem short_side (u : Site) (hf : far u ∈ anchors) :
    let x := short u (far u)
    (x.1 = u ∧ x.2 ∈ anchors) ∨ (x.2 = u ∧ x.1 ∈ anchors) := by
  dsimp only [short]
  split
  · exact Or.inl ⟨rfl, hf⟩
  · exact Or.inr ⟨rfl, hf⟩

set_option maxHeartbeats 2000000 in
theorem charge (i : ℕ) (hi : i ∈ Icc 1 10) (A : Finset Site) (ha : anchors ⊆ A)
    (f : ℕ → Site) (hf : ∀ d ∈ Icc i 47, f d ∈ A ∧ f d + d ∈ A)
    (J : Finset ℕ) (t : ℕ → Site)
    (ht : ∀ d ∈ J, 27 ≤ d ∧ d ≤ 45 ∧ t d ∈ A ∧ t d ∉ anchors ∧
      tag (t d) = d ∧ far (t d) ∈ anchors ∧
      ∃ e : ℕ, 48 ≤ e ∧ e ≤ 98-d ∧ (t d + e = far (t d) ∨ far (t d) + e = t d)) :
    (∑ d ∈ Icc i 47, W d) + W 51 + (∑ d ∈ J, W (98-d)) ≤ 10000 * A.card ^ 2 := by
  let P (d : ℕ) : Edge := (f d, f d + d)
  let Q (d : ℕ) : Edge := short (t d) (far (t d))
  let R : Edge := (93,0)
  have pr (d : ℕ) (hd : d ∈ Icc i 47) : span (P d) = d :=
    span_add _ _ ((mem_Icc.mp hd).2.trans_lt (by decide))
  have rr : span R = 51 := by decide
  have qr (d : ℕ) (hd : d ∈ J) : 48 ≤ span (Q d) ∧ span (Q d) ≤ 98-d ∧ 98-d ≤ 71 := by
    obtain ⟨hl,_,_,_,_,_,e,el,er,he⟩ := ht _ hd
    rw [show span (Q d) = e from short_eq _ _ _ el (by omega) he]
    exact ⟨el,er,by omega⟩
  have side (d : ℕ) (hd : d ∈ J) :
      ((Q d).1 = t d ∧ (Q d).2 ∈ anchors) ∨ ((Q d).2 = t d ∧ (Q d).1 ∈ anchors) := by
    obtain ⟨_,_,_,_,_,hf',_⟩ := ht _ hd
    exact short_side _ hf'
  have r1 : R.1 ∈ anchors := by decide
  have r2 : R.2 ∈ anchors := by decide
  apply energy A (Icc i 47) J P Q R W (W 51) (fun d => W (98-d))
  · intro d hd
    refine ⟨mem_product.mpr (hf _ hd), ?_⟩
    have b := kerEdge (P d) (by rw [pr d hd]; exact (mem_Icc.mp hd).2.trans (by decide))
    rwa [pr d hd] at b
  · refine ⟨mem_product.mpr ⟨ha r1, ha r2⟩, ?_⟩
    have b := kerEdge R (by rw [rr]; decide)
    rwa [rr] at b
  · intro d hd
    obtain ⟨_,_,atd,_,_,aft,_⟩ := ht _ hd
    obtain ⟨lo,le,hi'⟩ := qr _ hd
    refine ⟨?_, le_trans ?_ (kerEdge (Q d) (le.trans hi'))⟩
    · unfold Q short
      split
      · exact mem_product.mpr ⟨atd,ha aft⟩
      · exact mem_product.mpr ⟨ha aft,atd⟩
    · exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Wmono _ _ lo le hi')) (by decide)
  · intro d hd e he eqn
    exact (pr _ hd).symm.trans ((congrArg span eqn).trans (pr _ he))
  · intro d hd e he eqn
    obtain ⟨_,_,_,hne,te,_,_⟩ := ht _ he
    obtain ⟨_,_,_,_,td,_,_⟩ := ht _ hd
    have sd := side _ hd
    rw [eqn] at sd
    have eqt : t d = t e := by
      rcases sd with ⟨a,b⟩|⟨a,b⟩ <;> rcases side _ he with ⟨c,y⟩|⟨c,y⟩
      · exact a.symm.trans c
      · exact False.elim (hne (c ▸ b))
      · exact False.elim (hne (c ▸ b))
      · exact a.symm.trans c
    exact td.symm.trans ((congrArg tag eqt).trans te)
  · intro d hd eqn
    have eq := pr d hd
    rw [eqn,rr] at eq
    have := (mem_Icc.mp hd).2
    omega
  · intro d hd e he eqn
    have eq := pr d hd
    rw [eqn] at eq
    have := (qr _ he).1
    have := (mem_Icc.mp hd).2
    omega
  · intro d hd eqn
    have h := side d hd
    rw [← eqn] at h
    obtain ⟨_,_,_,hn,_,_,_⟩ := ht d hd
    rcases h with ⟨a,_⟩|⟨a,_⟩
    · exact hn (a ▸ r1)
    · exact hn (a ▸ r2)
  · apply noReverse
    intro x hx
    rcases mem_insert.mp hx with rfl | rest
    · rw [rr]
      decide
    rcases mem_union.mp rest with l | r
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp l
      rw [pr _ hd]
      exact ⟨(mem_Icc.mp hi).1.trans (mem_Icc.mp hd).1, (mem_Icc.mp hd).2.trans (by decide)⟩
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp r
      obtain ⟨a,b,c⟩ := qr _ hd
      omega

end Stick


namespace CassiniCut
open Stick Finset OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1

/- The paid terminal gap counts like an extra point, only at low levels. -/
set_option maxHeartbeats 4000000 in
theorem terminal (M : Site → ℕ) (m0 : M 0 = 47) (m47 : M 47 = 47)
    (hm : ∀ u, M u ≤ 47) (m93 : 46 ≤ M 93)
    (g : ℕ) (hg : g ≤ 45)
    (below : ∀ k : ℕ, k ≤ g → 11 ≤ (univ.filter fun u => k ≤ M u).card)
    (cover : ∀ d ∈ Icc (g+1) 47, ∃ u : Site, d ≤ M u ∧ d ≤ M (u+d)) :
    448 ≤ (∑ u, M u) + g := by
  classical
  by_contra hbad
  let L (k : ℕ) := univ.filter fun u : Site => k ≤ M u
  let N (k : ℕ) := (L k).card + if k ≤ g then 1 else 0
  have total : (∑ k ∈ Icc 1 47, N k) ≤ 447 := by
    have a := sum_M_eq_sum_levels M hm
    change (∑ u, M u) = ∑ k ∈ Icc 1 47, (L k).card at a
    have filt : (Icc 1 47).filter (fun k : ℕ => k ≤ g) = Icc 1 g := by
      ext k
      simp only [mem_filter,mem_Icc]
      omega
    dsimp only [N]
    rw [sum_add_distrib, ← a, ← sum_filter, filt, sum_const, Nat.card_Icc, smul_eq_mul]
    omega
  have mem (x : Site) (k : ℕ) : x ∈ L k ↔ k ≤ M x := by simp [L]
  have mono : Antitone N := by
    intro k l h
    have sub : L l ⊆ L k := fun x hx => (mem _ _).mpr (h.trans ((mem _ _).mp hx))
    apply Nat.add_le_add (card_le_card sub)
    split <;> split <;> omega
  have real (k : ℕ) (hk : g < k) : N k = (L k).card := by simp [N,not_le.mpr hk]
  have large (k : ℕ) (hk : k ≤ g) : 12 ≤ N k := by
    have h : 11 ≤ (L k).card := below k hk
    simp only [N,if_pos hk]
    omega
  have ha (k : ℕ) (hk : k ≤ 46) : anchors ⊆ L k := by
    intro x hx
    rw [mem]
    simp only [anchors,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> omega
  have top : 2 ≤ N 47 := by
    rw [real 47 (by omega)]
    have sub : ({0,47} : Finset Site) ⊆ L 47 := by
      intro x hx
      rw [mem]
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl <;> omega
    exact le_trans (by decide) (card_le_card sub)
  have third : 3 ≤ N 46 := by
    rw [real 46 (by omega)]
    exact le_trans (by decide) (card_le_card (ha 46 le_rfl))
  choose! f hf using cover
  have pair (k d : ℕ) (hk : g < k) (hd : d ∈ Icc k 47) :
      f d ∈ L k ∧ f d + d ∈ L k := by
    obtain ⟨l,h⟩ := mem_Icc.mp hd
    obtain ⟨a,b⟩ := hf d (mem_Icc.mpr ⟨by omega,h⟩)
    exact ⟨(mem _ _).mpr (l.trans a), (mem _ _).mpr (l.trans b)⟩
  let E := (Icc 26 45).filter (fun d : ℕ => f d ∈ anchors ∨ f d + d ∈ anchors)
  let q (k : ℕ) := (E ∩ Icc k 45).card
  have rep (d : ℕ) (hd : d ∈ E) := anchored (f d) d
    (mem_Icc.mp (mem_filter.mp hd).1).1 (mem_Icc.mp (mem_filter.mp hd).1).2 (mem_filter.mp hd).2
  choose! t ht using rep
  have tm (k d : ℕ) (lo : g < k) (le : k ≤ d) (hd : d ∈ E) : t d ∈ L k := by
    have up := (mem_Icc.mp (mem_filter.mp hd).1).2
    have pp := pair k d lo (mem_Icc.mpr ⟨le,by omega⟩)
    rcases (ht d hd).1 with l|r
    · rw [l]; exact pp.1
    · rw [r]; exact pp.2
  have low (k : ℕ) (kg : g < k) (hk : k ∈ Icc 26 45) :
      3 + q k ≤ N k ∧ 4 * (46-k-q k) ≤ (N k-3)^2 := by
    obtain ⟨l,h⟩ := mem_Icc.mp hk
    rw [real k kg]
    apply layer (L k) k hk (ha k (by omega)) f E _ _ t
    · intro d hd ed
      exact ⟨tm k d kg (mem_Icc.mp hd).1 ed, (ht d ed).2.1, (ht d ed).2.2.1⟩
    · intro d hd
      obtain ⟨u,v⟩ := mem_Icc.mp hd
      exact pair k d kg (mem_Icc.mpr ⟨u,by omega⟩)
    · intro d hd
      have sub : d ∈ Icc 26 45 :=
        mem_Icc.mpr ⟨l.trans (mem_Icc.mp hd).1, (mem_Icc.mp hd).2⟩
      simp only [E, mem_filter, sub, true_and]
  -- At levels at or below g there is no promise of a distance witness.
  -- Twelve points suffice for the numerical layer inequalities with q = 0.
  let q' (k : ℕ) := if k ≤ g then 0 else q k
  have allLayers (k : ℕ) (hk : k ∈ Icc 26 45) :
      3 + q' k ≤ N k ∧ 4 * (46-k-q' k) ≤ (N k-3)^2 := by
    dsimp only [q']
    split
    · rename_i hkg
      have h := large k hkg
      have hh := Nat.pow_le_pow_left (show 9 ≤ N k - 3 by omega) 2
      have lo := (mem_Icc.mp hk).1
      constructor <;> omega
    · exact low k (by omega) hk
  obtain ⟨i,hi,eq,bs⟩ := bounds N q' total mono third top allLayers
  have gi : g < i := by
    by_contra! bad
    have := large i bad
    omega
  obtain ⟨ilo,ihi⟩ := mem_Icc.mp hi
  have dp := dyn N q W (by simp [q]) (by
    intro k hk
    obtain ⟨l,r⟩ := mem_Icc.mp hk
    obtain ⟨a,b⟩ := low k (by omega) (mem_Icc.mpr ⟨by omega,r⟩)
    have diff : q k = q (k+1) + if k ∈ E then 1 else 0 := qdiff E k r
    have ub := (mono (show i ≤ k by omega)).trans_eq eq
    exact ⟨by omega, by split at diff <;> omega, a,ub,b⟩) above
  let J := E ∩ Icc 27 45
  have extra : (∑ k ∈ Icc 27 45, (q k - q (k+1)) * W (98-k)) =
      ∑ d ∈ J, W (98-d) := by
    have je : J = (Icc 27 45).filter fun k : ℕ => k ∈ E := by
      ext x
      simp [J,and_comm]
    rw [je,sum_filter]
    refine sum_congr rfl fun k hk => ?_
    have diff : q k = q (k+1) + if k ∈ E then 1 else 0 := qdiff E k (mem_Icc.mp hk).2
    rw [diff]
    by_cases z : k ∈ E <;> simp [z]
  rw [extra] at dp
  have ch := charge i hi (L i) (ha i (by omega)) f (fun d h => pair i d gi h) J t (by
    intro d hd
    obtain ⟨h,j⟩ := mem_inter.mp hd
    obtain ⟨l,r⟩ := mem_Icc.mp j
    exact ⟨l,r,tm i d gi (by omega) h,(ht d h).2⟩)
  rw [real i gi] at eq
  rw [eq] at ch
  have cap := Wcap i hi
  omega

/- These definitions unfold to the exact terms in PR #378892. -/
def gap (A : Finset Site) : ℕ :=
  ((Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : Site) ∉ A).sup id

def step (f : Finset Site → ℕ) (A : Finset Site) : ℕ :=
  let k := gap A
  univ.inf' univ_nonempty fun x : Site =>
    let B := insert x (insert (x + (k : Site)) A)
    (B \ A).card * k + f B

theorem gap_le (A : Finset Site) : gap A ≤ 45 := by
  unfold gap
  apply Finset.sup_le
  intro i hi
  exact (mem_Icc.mp (mem_filter.mp hi).1).2

theorem anti {A B : Finset Site} (h : A ⊆ B) : gap B ≤ gap A := by
  unfold gap
  apply Finset.sup_le
  intro d hd
  obtain ⟨hi,hn⟩ := mem_filter.mp hd
  exact le_sup (f := id) (mem_filter.mpr ⟨hi, fun x hx hy => hn x (h hx) (h hy)⟩)

theorem present (B : Finset Site) (d : ℕ) (hl : gap B < d) (hu : d ≤ 45) :
    ∃ x ∈ B, x + (d : Site) ∈ B := by
  by_contra h
  push Not at h
  have hd : d ≤ gap B :=
    le_sup (f := id) (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hu⟩,h⟩)
  omega

theorem grows (A : Finset Site) (h : 0 < gap A) (x : Site) :
    A.card < (insert x (insert (x + (gap A : Site)) A)).card := by
  let F := ((Icc 1 45).filter fun k : ℕ => ∀ u ∈ A, u + (k : Site) ∉ A)
  have ne : F.Nonempty := by
    by_contra hz
    rw [not_nonempty_iff_eq_empty] at hz
    change 0 < F.sup id at h
    rw [hz, sup_empty] at h
    exact (lt_irrefl 0) h
  obtain ⟨d,hd,he⟩ := sup_mem_of_nonempty (f := id) ne
  change d = gap A at he
  subst d
  apply card_lt_card
  rw [ssubset_iff_of_subset ((subset_insert _ A).trans (subset_insert _ _))]
  by_cases hx : x ∈ A
  · exact ⟨_, mem_insert_of_mem (mem_insert_self _ _), (mem_filter.mp hd).2 x hx⟩
  · exact ⟨x, mem_insert_self _ _, hx⟩

/- The invariant is valid even for paths that will never become full
   profiles. All distances above the gap have paid witnesses. Every
   selected mark has already paid at least the current gap. -/
set_option maxHeartbeats 3000000 in
theorem descend (n : ℕ) (A : Finset Site) (M : Site → ℕ)
    (m0 : M 0 = 47) (m47 : M 47 = 47)
    (hm : ∀ u, M u ≤ 47) (m93 : 46 ≤ M 93)
    (many : 11 ≤ A.card + n)
    (paid : ∀ u ∈ A, gap A ≤ M u)
    (cover : ∀ d ∈ Icc (gap A + 1) 47, ∃ u : Site, d ≤ M u ∧ d ≤ M (u+d)) :
    448 ≤ (∑ u, M u) + step^[n] gap A := by
  induction n generalizing A M with
  | zero =>
    apply terminal M m0 m47 hm m93 (gap A) (gap_le A) _ cover
    intro k hk
    have sub : A ⊆ univ.filter fun u => k ≤ M u :=
      fun u hu => mem_filter.mpr ⟨mem_univ _, hk.trans (paid u hu)⟩
    exact (show 11 ≤ A.card by omega).trans (card_le_card sub)
  | succ n ih =>
    by_cases hz : gap A = 0
    · have hlow : ∀ k : ℕ, k ≤ gap A → 11 ≤ (univ.filter fun u => k ≤ M u).card := by
        intro k hk
        have : k = 0 := by omega
        subst k
        simp
      have h := terminal M m0 m47 hm m93 (gap A) (gap_le A) hlow cover
      omega
    rw [Function.iterate_succ_apply']
    apply Nat.sub_le_iff_le_add'.mp
    unfold step
    apply le_inf'
    intro x _
    let B := insert x (insert (x + (gap A : Site)) A)
    let N := fun u => max (M u) (if u ∈ B \ A then gap A else 0)
    have sub : A ⊆ B := (subset_insert _ A).trans (subset_insert _ _)
    have inc : A.card < B.card := grows A (Nat.pos_of_ne_zero hz) x
    have hi := gap_le A
    have mono (u : Site) : M u ≤ N u := le_max_left _ _
    have cap (u : Site) : N u ≤ 47 := by
      apply max_le (hm u)
      split <;> omega
    have cost : (∑ u, N u) ≤ (∑ u, M u) + (B \ A).card * gap A := by
      calc
        _ ≤ ∑ u : Site, (M u + if u ∈ B \ A then gap A else 0) := by
          apply sum_le_sum
          intro u _
          dsimp only [N]
          split <;> omega
        _ = _ := by
          rw [sum_add_distrib, ← sum_filter]
          have filt : univ.filter (fun u => u ∈ B \ A) = B \ A := by ext; simp
          rw [filt,sum_const,smul_eq_mul]
    have allB (u : Site) (hu : u ∈ B) : gap A ≤ N u := by
      by_cases old : u ∈ A
      · exact (paid u old).trans (mono _)
      · have fresh := mem_sdiff.mpr ⟨hu,old⟩
        exact le_trans (le_of_eq (if_pos fresh).symm) (le_max_right _ _)
    have next (d : ℕ) (hd : d ∈ Icc (gap B + 1) 47) :
        ∃ u : Site, d ≤ N u ∧ d ≤ N (u+d) := by
      obtain ⟨l,r⟩ := mem_Icc.mp hd
      by_cases high : gap A < d
      · obtain ⟨u,hu,hv⟩ := cover d (mem_Icc.mpr ⟨high,r⟩)
        exact ⟨u,hu.trans (mono _),hv.trans (mono _)⟩
      · obtain ⟨u,hu,hv⟩ := present B d l (by omega)
        have le : d ≤ gap A := le_of_not_gt high
        exact ⟨u,le.trans (allB _ hu),le.trans (allB _ hv)⟩
    have res := ih B N (le_antisymm (cap _) (m0 ▸ mono 0 : 47 ≤ N 0))
      (le_antisymm (cap _) (m47 ▸ mono 47 : 47 ≤ N 47)) cap (m93.trans (mono _))
      (by omega) (fun u hu => (anti sub).trans (allB u hu)) next
    change 448 - (∑ u, M u) ≤ (B \ A).card * gap A + step^[n] gap B
    omega

def initial (x : Site) : ℕ :=
  if x = 0 ∨ x = 47 then 47 else if x = 93 then 46 else 0

theorem anchorGap : gap anchors = 45 := by decide +kernel
theorem anchorSum : (∑ u, initial u) = 140 := by decide +kernel

theorem outward (n : ℕ) (hn : 8 ≤ n) : 308 ≤ step^[n] gap anchors := by
  have hcount : anchors.card = 3 := by decide
  have paid : ∀ u ∈ anchors, gap anchors ≤ initial u := by rw [anchorGap]; decide +kernel
  have cov : ∀ d ∈ Icc (gap anchors + 1) 47, ∃ u : Site,
      d ≤ initial u ∧ d ≤ initial (u+d) := by
    rw [anchorGap]
    intro d hd
    obtain ⟨l,r⟩ := mem_Icc.mp hd
    interval_cases d
    · exact ⟨47,by decide,by decide⟩
    · exact ⟨0,by decide,by decide⟩
  have res := descend n anchors initial (by decide) (by decide) (by decide +kernel)
    (by decide) (by omega) paid cov
  rw [anchorSum] at res
  omega

end CassiniCut

theorem OMA.solution : OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H3_R1.H2 :=
  CassiniCut.outward 8 le_rfl
