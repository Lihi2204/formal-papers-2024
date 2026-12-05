module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish Chandramouleeswaran, Prajakta
   Nimbhorkar, Nidhi Rathi, "Fair Division in a Variable Setting", arXiv:2410.14421,
   https://arxiv.org/abs/2410.14421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14421.Defs
public import Mathlib.Algebra.Order.Group.Int

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# EF1-Restoration for Orientations under Graphical Valuations

This module formalizes Section 4 (`sec:orientations`) and Theorem 3.6 (`thm:orientations`) of
*Fair Division in a Variable Setting* (`arXiv:2410.14421`):

* **Lemma 4.1 (`lem:basic_orientation`)**: for additive binary orientations, every agent values
  her own bundle at its cardinality (`≥` any other agent's valuation of it), every directed envy
  path of length `d` increases own-bundle value by at least `d`, and the envy graph `G_envy(X)` is
  acyclic.
* **Algorithm 2 & Theorem 4.2 (`thm:near-EF1_orientation_upper_bound`)**: on multi-graphs with
  additive binary valuations, iteratively transferring a positively valued item from a reachable
  sink in `G_envy(X)` to its predecessor restores an EF1 orientation in at most `K * (n - 1)`
  valid orientation-preserving transfers, where `K = max(0, max_j ε_{u → j}(X))`.
* **Theorem 4.3 (`thm:near-EF1_orientation_lower_bound`)**: for every `n ≥ 2`, there exists a
  graphical additive binary instance with `m = (n^2 + 3n - 2) / 2` items and a near-EF1
  orientation (`K = 1`) requiring at least `n - 1` valid orientation-preserving transfers to move
  even a single positively valued item to the unhappy agent or to restore EF1.
* **Theorem 3.6 (`thm:orientations`)**: combines Theorems 4.2 and 4.3.
-/

public section

namespace Papers.arxiv_2410_14421

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Binary valuation counts and Lemma 4.1 (`lem:basic_orientation`) -/

section OrientationBasic

variable {n m : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] [One R]

/-- Number of items in `S` valued at `1` by agent `i`. -/
@[expose] def binVal (W : AdditiveValuation n m R) (i : Fin n) (S : Finset (Fin m)) : ℕ :=
  (S.filter fun g => W.weight i g = 1).card

omit [IsOrderedAddMonoid R] in
/-- For an additive binary valuation, `W.bundleVal i S = binVal W i S • (1 : R)`. -/
theorem bundleVal_eq_binVal_smul {W : AdditiveValuation n m R} (hBin : IsAdditiveBinary W)
    (i : Fin n) (S : Finset (Fin m)) :
    W.bundleVal i S = binVal W i S • (1 : R) := by
  have hpart := (Finset.sum_filter_add_sum_filter_not S (fun g => W.weight i g = 1)
    (W.weight i)).symm
  have hzero : ∑ g ∈ S.filter (fun g => ¬ W.weight i g = 1), W.weight i g = 0 := by
    refine Finset.sum_eq_zero fun g hg => ?_
    rcases hBin i g with h0 | h1
    · exact h0
    · exact absurd h1 (Finset.mem_filter.1 hg).2
  have hones : ∑ g ∈ S.filter (fun g => W.weight i g = 1), W.weight i g =
      binVal W i S • (1 : R) := by
    rw [Finset.sum_congr rfl fun g hg => (Finset.mem_filter.1 hg).2, Finset.sum_const]
    rfl
  rw [AdditiveValuation.bundleVal, hpart, hones, hzero, add_zero]

/-- Strict inequality on `W.bundleVal` corresponds to strict inequality on `binVal`. -/
theorem bundleVal_lt_iff_binVal_lt {W : AdditiveValuation n m R} (h01 : (0 : R) < 1)
    (hBin : IsAdditiveBinary W) (i : Fin n) (S T : Finset (Fin m)) :
    W.bundleVal i S < W.bundleVal i T ↔ binVal W i S < binVal W i T := by
  rw [bundleVal_eq_binVal_smul hBin, bundleVal_eq_binVal_smul hBin]
  constructor
  · intro h
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (nsmul_le_nsmul_left h01.le hge) h
  · intro h
    have hsucc : binVal W i S + 1 ≤ binVal W i T := h
    have h1 : binVal W i S • (1 : R) < (binVal W i S + 1) • (1 : R) := by
      rw [add_nsmul, one_nsmul]
      exact lt_add_of_pos_right _ h01
    exact lt_of_lt_of_le h1 (nsmul_le_nsmul_left h01.le hsucc)

/-- Non-strict inequality on `W.bundleVal` corresponds to non-strict inequality on `binVal`. -/
theorem bundleVal_le_iff_binVal_le {W : AdditiveValuation n m R} (h01 : (0 : R) < 1)
    (hBin : IsAdditiveBinary W) (i : Fin n) (S T : Finset (Fin m)) :
    W.bundleVal i S ≤ W.bundleVal i T ↔ binVal W i S ≤ binVal W i T := by
  rw [← not_lt, ← not_lt, bundleVal_lt_iff_binVal_lt h01 hBin]

omit [IsOrderedAddMonoid R] in
/-- For an additive binary valuation, `binVal W i S ≤ S.card`. -/
theorem binVal_le_card (W : AdditiveValuation n m R) (i : Fin n) (S : Finset (Fin m)) :
    binVal W i S ≤ S.card :=
  Finset.card_filter_le S _

omit [IsOrderedAddMonoid R] in
/-- In an orientation under an additive binary valuation,
`binVal W i (A.bundle i) = (A.bundle i).card`. -/
theorem binVal_own_bundle_of_orientation {W : AdditiveValuation n m R} (hBin : IsAdditiveBinary W)
    {A : BundleAllocation n m} (hOrient : IsOrientation W A) (i : Fin n) :
    binVal W i (A.bundle i) = (A.bundle i).card := by
  unfold binVal
  rw [Finset.filter_true_of_mem]
  intro g hg
  have hpos := hOrient i g hg
  rcases hBin i g with h0 | h1
  · exfalso; rw [h0] at hpos; exact lt_irrefl 0 hpos
  · exact h1

/-- **Lemma 4.1(1) (`lem:basic_orientation`, `itm:own-bundle`)**: in an orientation under an
additive binary valuation, every agent values her own bundle at its cardinality, which is at least
any other agent's value for that bundle. -/
theorem lem_basic_orientation_own_bundle {W : AdditiveValuation n m R} (h01 : (0 : R) < 1)
    (hBin : IsAdditiveBinary W) {A : BundleAllocation n m} (hOrient : IsOrientation W A)
    (i j : Fin n) :
    W.bundleVal i (A.bundle i) = (A.bundle i).card • (1 : R) ∧
      W.bundleVal j (A.bundle i) ≤ W.bundleVal i (A.bundle i) := by
  have hown := binVal_own_bundle_of_orientation hBin hOrient i
  refine ⟨by rw [bundleVal_eq_binVal_smul hBin, hown], ?_⟩
  rw [bundleVal_eq_binVal_smul hBin, bundleVal_eq_binVal_smul hBin, hown]
  exact nsmul_le_nsmul_left h01.le (binVal_le_card W j (A.bundle i))

/-- Single envy edge in an additive binary orientation increases own-bundle cardinality by `≥ 1`.
-/
theorem card_add_one_le_of_envies {W : AdditiveValuation n m R} (h01 : (0 : R) < 1)
    (hBin : IsAdditiveBinary W) {A : BundleAllocation n m} (hOrient : IsOrientation W A)
    {i j : Fin n} (hEnv : Envies W.toMonotoneValuation A i j) :
    (A.bundle i).card + 1 ≤ (A.bundle j).card := by
  have hlt : binVal W i (A.bundle i) < binVal W i (A.bundle j) :=
    (bundleVal_lt_iff_binVal_lt h01 hBin i _ _).1 hEnv
  have hi : binVal W i (A.bundle i) = (A.bundle i).card :=
    binVal_own_bundle_of_orientation hBin hOrient i
  have hj : binVal W i (A.bundle j) ≤ (A.bundle j).card := binVal_le_card W i (A.bundle j)
  omega

/-- **Lemma 4.1(2) (`lem:basic_orientation`, `itm:d-length`)**: along any directed path of length
`d` from `i₀` to `i_d` in `G_envy(A)`, own-bundle value increases by at least `d` (in both
cardinality and valuation). -/
theorem lem_basic_orientation_path {W : AdditiveValuation n m R} (h01 : (0 : R) < 1)
    (hBin : IsAdditiveBinary W) {A : BundleAllocation n m} (hOrient : IsOrientation W A)
    {d : ℕ} {i₀ i_d : Fin n} (hp : StepPath (Envies W.toMonotoneValuation A) d i₀ i_d) :
    (A.bundle i₀).card + d ≤ (A.bundle i_d).card ∧
      W.bundleVal i₀ (A.bundle i₀) + d • (1 : R) ≤ W.bundleVal i_d (A.bundle i_d) := by
  have hCard : (A.bundle i₀).card + d ≤ (A.bundle i_d).card := by
    induction hp with
    | zero _ => omega
    | tail _ hstep ih =>
      have h1 := card_add_one_le_of_envies h01 hBin hOrient hstep
      omega
  refine ⟨hCard, ?_⟩
  rw [(lem_basic_orientation_own_bundle h01 hBin hOrient i₀ i₀).1,
    (lem_basic_orientation_own_bundle h01 hBin hOrient i_d i_d).1, ← add_nsmul]
  exact nsmul_le_nsmul_left h01.le hCard

/-- **Lemma 4.1(3) (`lem:basic_orientation`)**: the envy graph `G_envy(A)` of any additive binary
orientation is acyclic (contains no directed cycle of positive length `d ≥ 1`). -/
theorem lem_basic_orientation_acyclic {W : AdditiveValuation n m R} (h01 : (0 : R) < 1)
    (hBin : IsAdditiveBinary W) {A : BundleAllocation n m} (hOrient : IsOrientation W A)
    {d : ℕ} (hd : 1 ≤ d) (i : Fin n) :
    ¬ StepPath (Envies W.toMonotoneValuation A) d i i := by
  intro hp
  have hle := (lem_basic_orientation_path h01 hBin hOrient hp).1
  omega

/-- Every directed path in an additive binary orientation has length at most `n - 1`. -/
theorem envyPath_length_le {W : AdditiveValuation n m R} (h01 : (0 : R) < 1)
    (hBin : IsAdditiveBinary W) {A : BundleAllocation n m} (hOrient : IsOrientation W A)
    {d : ℕ} {i₀ i_d : Fin n} (hp : StepPath (Envies W.toMonotoneValuation A) d i₀ i_d) :
    d ≤ n - 1 := by
  have hVerts : ∀ {k : ℕ} {a b : Fin n}, StepPath (Envies W.toMonotoneValuation A) k a b →
      ∃ f : Fin (k + 1) → Fin n,
        f ⟨0, Nat.zero_lt_succ k⟩ = a ∧ f ⟨k, Nat.lt_succ_self k⟩ = b ∧
        ∀ p q : Fin (k + 1), p < q → (A.bundle (f p)).card < (A.bundle (f q)).card := by
    intro k a b hpath
    induction hpath with
    | zero x =>
      exact ⟨fun _ => x, rfl, rfl, fun p q hpq => by omega⟩
    | @tail k x y z _ hstep ih =>
      obtain ⟨f, hf0, hfk, hstrict⟩ := ih
      let f' : Fin (k + 2) → Fin n := fun r =>
        if h : r.val < k + 1 then f ⟨r.val, h⟩ else z
      refine ⟨f', ?_, ?_, ?_⟩
      · simp only [f', Nat.zero_lt_succ, ↓reduceDIte]; exact hf0
      · simp [f']
      · intro p q hpq
        have hp_lt : p.val < k + 1 := by omega
        by_cases hq_lt : q.val < k + 1
        · simp only [f', dite_eq_left hp_lt, dite_eq_left hq_lt]
          exact hstrict ⟨p.val, hp_lt⟩ ⟨q.val, hq_lt⟩ hpq
        · simp only [f', dite_eq_left hp_lt, dite_eq_right hq_lt]
          have hstep_lt : (A.bundle y).card < (A.bundle z).card := by
            have := card_add_one_le_of_envies h01 hBin hOrient hstep; omega
          by_cases hpk : p.val = k
          · have hfp : f ⟨p.val, hp_lt⟩ = y := by
              have : (⟨p.val, hp_lt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hpk
              rw [this, hfk]
            rw [hfp]; exact hstep_lt
          · have hlt_pk : (⟨p.val, hp_lt⟩ : Fin (k + 1)) < ⟨k, Nat.lt_succ_self k⟩ :=
              Fin.mk_lt_mk.2 (by omega)
            exact (hstrict _ _ hlt_pk).trans (hfk ▸ hstep_lt)
  obtain ⟨f, _, _, hstrict⟩ := hVerts hp
  have hinj : Function.Injective f := fun p q hEq => by
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · exact absurd (hEq ▸ hstrict p q hlt) (lt_irrefl _)
    · rfl
    · exact absurd (hEq ▸ hstrict q p hgt) (lt_irrefl _)
  have hcard : d + 1 ≤ n := by
    have := Fintype.card_le_of_injective f hinj
    simpa using this
  omega

end OrientationBasic

/-! ### Algorithm 2 and Theorem 4.2 (`thm:near-EF1_orientation_upper_bound`) -/

section OrientationUpperBound

variable {n m : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] [One R]

/-- A sink in the envy graph `G_envy(A)`: an agent who does not envy anyone. -/
@[expose] def IsEnvySink (W : AdditiveValuation n m R) (A : BundleAllocation n m) (s : Fin n) :
    Prop :=
  ∀ j : Fin n, ¬ Envies W.toMonotoneValuation A s j

/-- For additive binary valuations, integer EF1-envy amount of `u` toward `j` (clamped at `0`). -/
@[expose] def binEF1Envy (W : AdditiveValuation n m R) (A : BundleAllocation n m)
    (u j : Fin n) : ℕ :=
  (binVal W u (A.bundle j) - 1) - binVal W u (A.bundle u)

/-- Exact maximum nonnegative EF1-envy `K = max(0, max_{j ∈ [n]} ε_{u → j}(A))` for additive
binary valuations (Theorem 3.6 and Theorem 4.2). -/
@[expose] def maxBinEF1Envy (W : AdditiveValuation n m R) (u : Fin n)
    (A : BundleAllocation n m) : ℕ :=
  (Finset.univ.image fun j : Fin n => binEF1Envy W A u j).max'
    (Finset.univ_nonempty_iff.2 ⟨u⟩ |>.image _)

/-- For additive binary valuations, `valMinusBest` of `S` drops `binVal` by `1` when positive. -/
theorem valMinusBest_binVal {W : AdditiveValuation n m R} (h01 : (0 : R) < 1)
    (hBin : IsAdditiveBinary W) (i : Fin n) (S : Finset (Fin m)) :
    valMinusBest (W.bundleVal i) S = (binVal W i S - 1) • (1 : R) := by
  by_cases hpos : 0 < binVal W i S
  · obtain ⟨g, hg⟩ := Finset.card_pos.1 hpos
    obtain ⟨hgS, hgw⟩ := Finset.mem_filter.1 hg
    have hS : S.Nonempty := ⟨g, hgS⟩
    have hsub_eq (x : Fin m) (hx : x ∈ S) :
        binVal W i (S \ {x}) = binVal W i S - if W.weight i x = 1 then 1 else 0 := by
      unfold binVal
      have hfs : (S \ {x}).filter (fun y => W.weight i y = 1) =
          (S.filter fun y => W.weight i y = 1) \ {x} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]; tauto
      rw [hfs]
      by_cases hwx : W.weight i x = 1
      · rw [ite_eq_left hwx,
          Finset.card_sdiff_of_subset
            (Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨hx, hwx⟩)),
          Finset.card_singleton]
      · rw [ite_eq_right hwx, Nat.sub_zero, Finset.sdiff_singleton_eq_erase,
          Finset.erase_eq_of_notMem (a := x) (fun h => hwx (Finset.mem_filter.1 h).2)]
    apply le_antisymm
    · have hle : valMinusBest (W.bundleVal i) S ≤ W.bundleVal i (S \ {g}) := valMinusBest_le hgS
      rw [bundleVal_eq_binVal_smul hBin, hsub_eq g hgS, ite_eq_left hgw] at hle
      exact hle
    · obtain ⟨x, hxS, hxEq⟩ := exists_mem_valMinusBest_eq (v := W.bundleVal i) hS
      rw [← hxEq, bundleVal_eq_binVal_smul hBin, hsub_eq x hxS]
      refine nsmul_le_nsmul_left h01.le ?_
      split_ifs <;> omega
  · have hzero : binVal W i S = 0 := by omega
    rw [hzero, Nat.zero_sub, zero_nsmul]
    apply le_antisymm
    · exact (valMinusBest_le_val (fun h => W.toMonotoneValuation.mono i h) S).trans
        (by rw [AdditiveValuation.toMonotoneValuation_val, bundleVal_eq_binVal_smul hBin, hzero,
          zero_nsmul])
    · by_cases hS : S.Nonempty
      · obtain ⟨x, _, hxEq⟩ := exists_mem_valMinusBest_eq (v := W.bundleVal i) hS
        rw [← hxEq]
        exact W.bundleVal_nonneg i _
      · rw [Finset.not_nonempty_iff_eq_empty.1 hS, valMinusBest_empty, W.bundleVal_empty]

/-- Exact characterization of `binEF1Envy` vs `ef1EnvyAmount`: `binEF1Envy > 0` iff `EF1Envies`,
and when `EF1Envies` holds, `ef1EnvyAmount = binEF1Envy • 1`. -/
theorem binEF1Envy_spec {W : AdditiveValuation n m R} (h01 : (0 : R) < 1)
    (hBin : IsAdditiveBinary W) (A : BundleAllocation n m) (u j : Fin n) :
    (0 < binEF1Envy W A u j ↔ EF1Envies W.toMonotoneValuation A u j) ∧
      (0 < binEF1Envy W A u j →
        ef1EnvyAmount W.toMonotoneValuation A u j = binEF1Envy W A u j • (1 : R)) := by
  have heq : ef1EnvyAmount W.toMonotoneValuation A u j =
      (binVal W u (A.bundle j) - 1) • (1 : R) - binVal W u (A.bundle u) • (1 : R) := by
    rw [ef1EnvyAmount_eq]
    change valMinusBest (W.bundleVal u) (A.bundle j) - W.bundleVal u (A.bundle u) = _
    rw [valMinusBest_binVal h01 hBin, bundleVal_eq_binVal_smul hBin]
  have hiff : 0 < binEF1Envy W A u j ↔ EF1Envies W.toMonotoneValuation A u j := by
    rw [← ef1EnvyAmount_pos_iff, heq, sub_pos]
    unfold binEF1Envy
    constructor
    · intro h
      have hsucc : binVal W u (A.bundle u) + 1 ≤ binVal W u (A.bundle j) - 1 := by omega
      have h1 : binVal W u (A.bundle u) • (1 : R) < (binVal W u (A.bundle u) + 1) • (1 : R) := by
        rw [add_nsmul, one_nsmul]; exact lt_add_of_pos_right _ h01
      exact lt_of_lt_of_le h1 (nsmul_le_nsmul_left h01.le hsucc)
    · intro h
      by_contra hle
      push Not at hle
      have hle' : binVal W u (A.bundle j) - 1 ≤ binVal W u (A.bundle u) := by omega
      exact not_lt_of_ge (nsmul_le_nsmul_left h01.le hle') h
  refine ⟨hiff, fun hpos => ?_⟩
  rw [heq]
  unfold binEF1Envy at hpos ⊢
  have hle : binVal W u (A.bundle u) ≤ binVal W u (A.bundle j) - 1 := by omega
  have hadd : (binVal W u (A.bundle j) - 1 - binVal W u (A.bundle u)) • (1 : R) +
      binVal W u (A.bundle u) • (1 : R) = (binVal W u (A.bundle j) - 1) • (1 : R) := by
    rw [← add_nsmul, Nat.sub_add_cancel hle]
  exact (eq_sub_of_add_eq hadd).symm

/-- For a near-EF1 allocation under additive binary valuations, `A` is EF1 iff
`maxBinEF1Envy W u A = 0`. -/
theorem maxBinEF1Envy_eq_zero_iff {W : AdditiveValuation n m R} (h01 : (0 : R) < 1)
    (hBin : IsAdditiveBinary W) {u : Fin n} {A : BundleAllocation n m}
    (hNear : IsNearEF1 W.toMonotoneValuation u A) :
    maxBinEF1Envy W u A = 0 ↔ W.toMonotoneValuation.IsEF1 A := by
  rw [isEF1_iff_forall_isEF1Happy]
  constructor
  · intro h0 i j
    by_cases hiu : i = u
    · subst hiu
      rw [← (binEF1Envy_spec h01 hBin A i j).1]
      have hle : binEF1Envy W A i j ≤ maxBinEF1Envy W i A :=
        Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      omega
    · exact hNear i hiu j
  · intro hAll
    apply Nat.eq_zero_of_le_zero
    refine Finset.max'_le _ _ _ fun y hy => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
    have hnot := hAll u j
    rw [← (binEF1Envy_spec h01 hBin A u j).1] at hnot
    omega

/-- In an additive binary orientation, every agent can reach some sink in `G_envy(A)`. -/
theorem exists_reachable_sink {W : AdditiveValuation n m R} (h01 : (0 : R) < 1)
    (hBin : IsAdditiveBinary W) {A : BundleAllocation n m} (hOrient : IsOrientation W A)
    (x : Fin n) :
    ∃ (s : Fin n) (d : ℕ), IsEnvySink W A s ∧ StepPath (Envies W.toMonotoneValuation A) d x s := by
  have hAux : ∀ (fuel : ℕ) (y : Fin n), m - (A.bundle y).card ≤ fuel →
      ∃ (s : Fin n) (d : ℕ),
        IsEnvySink W A s ∧ StepPath (Envies W.toMonotoneValuation A) d y s := by
    intro fuel
    induction fuel with
    | zero =>
      intro y hfuel
      refine ⟨y, 0, fun j hEnv => ?_, .zero y⟩
      have h1 := card_add_one_le_of_envies h01 hBin hOrient hEnv
      have hle : (A.bundle j).card ≤ m := by simpa using Finset.card_le_univ (A.bundle j)
      have hley : (A.bundle y).card ≤ m := by simpa using Finset.card_le_univ (A.bundle y)
      omega
    | succ fuel ih =>
      intro y hfuel
      by_cases hSink : IsEnvySink W A y
      · exact ⟨y, 0, hSink, .zero y⟩
      · unfold IsEnvySink at hSink
        push Not at hSink
        obtain ⟨z, hEnv⟩ := hSink
        have h1 := card_add_one_le_of_envies h01 hBin hOrient hEnv
        obtain ⟨s, d, hsSink, hPath⟩ := ih z (by omega)
        have hStep : StepPath (Envies W.toMonotoneValuation A) 1 y z := (StepPath.zero y).tail hEnv
        exact ⟨s, 1 + d, hsSink, hStep.trans hPath⟩
  exact hAux (m - (A.bundle x).card) x le_rfl

/-- Helper: preserving an envy path `u →^k b` when `g` moves from `s` to `p` and every vertex on
the path has bundle cardinality strictly below `(A.bundle s).card` and every non-final vertex has
bundle cardinality strictly below `(A.bundle p).card`. -/
private theorem envyPath_preserved_of_transfer {W : AdditiveValuation n m R} (h01 : (0 : R) < 1)
    (hBin : IsAdditiveBinary W) {A : BundleAllocation n m} (hOrient : IsOrientation W A)
    {p s : Fin n} (hps : p ≠ s) {g : Fin m} (hg : g ∈ A.bundle s)
    {k : ℕ} {a b : Fin n}
    (hp : StepPath (Envies W.toMonotoneValuation A) k a b)
    (hb_le : (A.bundle b).card ≤ (A.bundle p).card)
    (hp_lt_s : (A.bundle p).card < (A.bundle s).card) :
    StepPath (Envies W.toMonotoneValuation (A.transferGood s p g hg)) k a b := by
  let Y := A.transferGood s p g hg
  have hYp : Y.bundle p = insert g (A.bundle p) := BundleAllocation.transferGood_bundle_target ..
  induction hp with
  | zero x => exact .zero x
  | @tail r x y z hp_xy hEnv_yz ih =>
    have hyz : (A.bundle y).card + 1 ≤ (A.bundle z).card :=
      card_add_one_le_of_envies h01 hBin hOrient hEnv_yz
    have hy_lt_p : (A.bundle y).card < (A.bundle p).card := by omega
    have hyp : y ≠ p := fun hEq => by rw [hEq] at hy_lt_p; omega
    have hys : y ≠ s := fun hEq => by rw [hEq] at hy_lt_p; omega
    have hzs : z ≠ s := fun hEq => by rw [hEq] at hb_le; omega
    have hYy : Y.bundle y = A.bundle y :=
      BundleAllocation.transferGood_bundle_other A g hg hyp hys
    have hYz_sup : A.bundle z ⊆ Y.bundle z := by
      rcases eq_or_ne z p with rfl | hzp
      · rw [hYp]; exact Finset.subset_insert g _
      · rw [BundleAllocation.transferGood_bundle_other A g hg hzp hzs]
    have hEnvY : Envies W.toMonotoneValuation Y y z := by
      rw [envies_iff, hYy]
      exact lt_of_lt_of_le hEnv_yz (W.toMonotoneValuation.mono y hYz_sup)
    exact (ih (by omega)).tail hEnvY

/-- Core single-step progress lemma for Algorithm 2 (`algo:EF1_orientation`): given a near-EF1
orientation `A` and a sink `s` reachable via `u →^d p → s` in `G_envy(A)`, transferring an item
`g ∈ A.bundle s` valued `1` by `p` from `s` to `p` is a valid orientation-preserving transfer
yielding `Y` such that:
- if `d = 0` (`p = u`), `maxBinEF1Envy W u Y ≤ maxBinEF1Envy W u A - 1`;
- if `0 < d`, `p` is a sink in `G_envy(Y)` with a path `u →^d p` in `G_envy(Y)` and
  `maxBinEF1Envy W u Y ≤ maxBinEF1Envy W u A`. -/
theorem orientation_step_progress {W : AdditiveValuation n m R} (h01 : (0 : R) < 1)
    (hBin : IsAdditiveBinary W) (hGraph : IsGraphical W) {u : Fin n} {A : BundleAllocation n m}
    (hOrient : IsOrientation W A) (hNear : IsNearEF1 W.toMonotoneValuation u A)
    {d : ℕ} {p s : Fin n} (hsSink : IsEnvySink W A s)
    (hPathUp : StepPath (Envies W.toMonotoneValuation A) d u p)
    (hEdgePs : Envies W.toMonotoneValuation A p s) :
    ∃ Y : BundleAllocation n m,
      IsValidOrientationTransfer W u A Y ∧
      ((d = 0 ∧ maxBinEF1Envy W u Y ≤ maxBinEF1Envy W u A - 1) ∨
        (0 < d ∧ IsEnvySink W Y p ∧ StepPath (Envies W.toMonotoneValuation Y) d u p ∧
          maxBinEF1Envy W u Y ≤ maxBinEF1Envy W u A)) := by
  have hps_ne : p ≠ s := fun hEq => lt_irrefl _ (hEq ▸ hEdgePs)
  have hpos_ps : 0 < binVal W p (A.bundle s) := by
    have := (bundleVal_lt_iff_binVal_lt h01 hBin p _ _).1 hEdgePs
    omega
  obtain ⟨g, hgFilter⟩ := Finset.card_pos.1 hpos_ps
  obtain ⟨hgMem, hpg⟩ := Finset.mem_filter.1 hgFilter
  have hsg_pos : 0 < W.weight s g := hOrient s g hgMem
  have hsg : W.weight s g = 1 := by
    rcases hBin s g with h0 | h1
    · exfalso; rw [h0] at hsg_pos; exact lt_irrefl 0 hsg_pos
    · exact h1
  have hOtherZero : ∀ k : Fin n, k ≠ p → k ≠ s → W.weight k g = 0 := fun k hkp hks =>
    hGraph.weight_eq_zero_of_ne hps_ne (hpg ▸ h01) hsg_pos hkp hks
  let Y := A.transferGood s p g hgMem
  have hYp : Y.bundle p = insert g (A.bundle p) := BundleAllocation.transferGood_bundle_target ..
  have hYs : Y.bundle s = A.bundle s \ {g} :=
    BundleAllocation.transferGood_bundle_source A g hgMem hps_ne.symm
  have hg_not_p : g ∉ A.bundle p := fun hgp => hps_ne (A.eq_of_mem_bundle hgp hgMem)
  have hbin_other_val (k : Fin n) (hkp : k ≠ p) (hks : k ≠ s) (S : Finset (Fin m)) :
      binVal W k (insert g S) = binVal W k S := by
    unfold binVal
    rw [Finset.filter_insert, ite_eq_right]
    rw [hOtherZero k hkp hks]; exact h01.ne
  have hbin_p_inc : binVal W p (Y.bundle p) = binVal W p (A.bundle p) + 1 := by
    unfold binVal
    rw [hYp, Finset.filter_insert, ite_eq_left hpg,
      Finset.card_insert_of_notMem (fun h => hg_not_p (Finset.mem_filter.1 h).1)]
  have hbin_s_dec : binVal W s (Y.bundle s) = binVal W s (A.bundle s) - 1 := by
    unfold binVal
    rw [hYs]
    have hfs : (A.bundle s \ {g}).filter (fun x => W.weight s x = 1) =
        (A.bundle s |>.filter fun x => W.weight s x = 1) \ {g} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]; tauto
    rw [hfs, Finset.card_sdiff_of_subset
      (Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨hgMem, hsg⟩)), Finset.card_singleton]
  have hbin_sub (k : Fin n) (S T : Finset (Fin m)) (hST : S ⊆ T) : binVal W k S ≤ binVal W k T :=
    Finset.card_le_card (Finset.filter_subset_filter _ hST)
  have hOrientY : IsOrientation W Y := by
    intro a x hx
    rcases eq_or_ne a p with rfl | hap
    · rw [hYp] at hx
      rcases Finset.mem_insert.1 hx with rfl | hxP
      · exact hpg ▸ h01
      · exact hOrient a x hxP
    · rcases eq_or_ne a s with rfl | has
      · rw [hYs] at hx
        exact hOrient a x (Finset.mem_sdiff.1 hx).1
      · rw [BundleAllocation.transferGood_bundle_other A g hgMem hap has] at hx
        exact hOrient a x hx
  have hp_sink (hpu : p ≠ u) : IsEnvySink W Y p := by
    intro b hEnv
    have hlt := (bundleVal_lt_iff_binVal_lt h01 hBin p _ _).1 hEnv
    rw [hbin_p_inc] at hlt
    have hb_sub : Y.bundle b ⊆ A.bundle b := by
      rcases eq_or_ne b p with rfl | hbp
      · exfalso; exact lt_irrefl _ hEnv
      · rcases eq_or_ne b s with rfl | hbs
        · rw [hYs]; exact Finset.sdiff_subset
        · rw [BundleAllocation.transferGood_bundle_other A g hgMem hbp hbs]
    have hb_le : binVal W p (Y.bundle b) ≤ binVal W p (A.bundle b) := hbin_sub p _ _ hb_sub
    have hnot : ¬ EF1Envies W.toMonotoneValuation A p b := hNear p hpu b
    rw [← (binEF1Envy_spec h01 hBin A p b).1] at hnot
    unfold binEF1Envy at hnot
    omega
  have hNearY : IsNearEF1 W.toMonotoneValuation u Y := by
    intro a hau b
    rw [← (binEF1Envy_spec h01 hBin Y a b).1]
    unfold binEF1Envy
    rcases eq_or_ne a p with rfl | hap
    · have hnoEnv : ¬ Envies W.toMonotoneValuation Y a b := hp_sink hau b
      rw [envies_iff, AdditiveValuation.toMonotoneValuation_val,
        AdditiveValuation.toMonotoneValuation_val, bundleVal_lt_iff_binVal_lt h01 hBin] at hnoEnv
      omega
    · rcases eq_or_ne a s with rfl | has
      · have hs_own : binVal W a (A.bundle a) = (A.bundle a).card :=
          binVal_own_bundle_of_orientation hBin hOrient a
        rw [hbin_s_dec]
        rcases eq_or_ne b p with rfl | hbp
        · have h1 : binVal W a (Y.bundle b) ≤ binVal W a (A.bundle b) + 1 := by
            rw [hYp]; unfold binVal
            rw [Finset.filter_insert]
            by_cases hw : W.weight a g = 1
            · rw [ite_eq_left hw]
              exact Finset.card_insert_le _ _
            · rw [ite_eq_right hw]
              omega
          have h2 : binVal W a (A.bundle b) ≤ (A.bundle b).card := binVal_le_card W a _
          have h3 : (A.bundle b).card + 1 ≤ (A.bundle a).card :=
            card_add_one_le_of_envies h01 hBin hOrient hEdgePs
          omega
        · rcases eq_or_ne b a with rfl | hba
          · rw [hbin_s_dec]; omega
          · rw [BundleAllocation.transferGood_bundle_other A g hgMem hbp hba]
            have hnoEnv : ¬ Envies W.toMonotoneValuation A a b := hsSink b
            rw [envies_iff, AdditiveValuation.toMonotoneValuation_val,
              AdditiveValuation.toMonotoneValuation_val,
              bundleVal_lt_iff_binVal_lt h01 hBin] at hnoEnv
            omega
      · rw [BundleAllocation.transferGood_bundle_other A g hgMem hap has]
        have hnot : ¬ EF1Envies W.toMonotoneValuation A a b := hNear a hau b
        rw [← (binEF1Envy_spec h01 hBin A a b).1] at hnot
        unfold binEF1Envy at hnot
        have hb_le : binVal W a (Y.bundle b) ≤ binVal W a (A.bundle b) := by
          rcases eq_or_ne b p with rfl | hbp
          · rw [hYp, hbin_other_val a hap has (A.bundle b)]
          · rcases eq_or_ne b s with rfl | hbs
            · rw [hYs]; exact hbin_sub a _ _ Finset.sdiff_subset
            · rw [BundleAllocation.transferGood_bundle_other A g hgMem hbp hbs]
        omega
  have hus : u ≠ s := fun hEq =>
    lem_basic_orientation_acyclic h01 hBin hOrient (Nat.succ_pos d) u
      (hEq ▸ hPathUp.tail hEdgePs)
  have hu_le : binVal W u (A.bundle u) ≤ binVal W u (Y.bundle u) := by
    rcases eq_or_ne u p with rfl | hup
    · rw [hbin_p_inc]; omega
    · rw [BundleAllocation.transferGood_bundle_other A g hgMem hup hus]
  have hj_le (j : Fin n) (hju : j ≠ u) : binVal W u (Y.bundle j) ≤ binVal W u (A.bundle j) := by
    rcases eq_or_ne j p with rfl | hjp
    · rw [hYp, hbin_other_val u (Ne.symm hju) hus (A.bundle j)]
    · rcases eq_or_ne j s with rfl | hjs
      · rw [hYs]; exact hbin_sub u _ _ Finset.sdiff_subset
      · rw [BundleAllocation.transferGood_bundle_other A g hgMem hjp hjs]
  have hEnvyLe : ∀ j : Fin n, j ≠ u →
      ef1EnvyAmount W.toMonotoneValuation Y u j ≤ ef1EnvyAmount W.toMonotoneValuation A u j := by
    intro j hju
    rw [ef1EnvyAmount_eq, ef1EnvyAmount_eq]
    change valMinusBest (W.bundleVal u) (Y.bundle j) - W.bundleVal u (Y.bundle u) ≤
      valMinusBest (W.bundleVal u) (A.bundle j) - W.bundleVal u (A.bundle u)
    rw [valMinusBest_binVal h01 hBin, valMinusBest_binVal h01 hBin,
      bundleVal_eq_binVal_smul hBin, bundleVal_eq_binVal_smul hBin]
    exact sub_le_sub (nsmul_le_nsmul_left h01.le (Nat.sub_le_sub_right (hj_le j hju) 1))
      (nsmul_le_nsmul_left h01.le hu_le)
  have hValid : IsValidOrientationTransfer W u A Y :=
    ⟨hOrient, hOrientY, ⟨hNear, ⟨s, p, g, hgMem, hps_ne.symm, rfl⟩, hNearY, hEnvyLe⟩⟩
  refine ⟨Y, hValid, ?_⟩
  cases d with
  | zero =>
    left
    cases hPathUp
    refine ⟨rfl, ?_⟩
    refine Finset.max'_le _ _ _ fun y hy => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
    have hj_max : binEF1Envy W A u j ≤ maxBinEF1Envy W u A :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    rcases eq_or_ne j u with rfl | hju
    · unfold binEF1Envy; omega
    · have hj_le' := hj_le j hju
      unfold binEF1Envy at hj_max ⊢
      rw [hbin_p_inc]
      omega
  | succ d' =>
    right
    have hpu : p ≠ u := fun hEq =>
      lem_basic_orientation_acyclic h01 hBin hOrient (by omega) u (hEq ▸ hPathUp)
    have hp_lt_s : (A.bundle p).card < (A.bundle s).card := by
      have := card_add_one_le_of_envies h01 hBin hOrient hEdgePs; omega
    have hPathY : StepPath (Envies W.toMonotoneValuation Y) (d' + 1) u p :=
      envyPath_preserved_of_transfer h01 hBin hOrient hps_ne hgMem hPathUp le_rfl hp_lt_s
    have hMaxLe : maxBinEF1Envy W u Y ≤ maxBinEF1Envy W u A := by
      refine Finset.max'_le _ _ _ fun y hy => ?_
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
      have hj_max : binEF1Envy W A u j ≤ maxBinEF1Envy W u A :=
        Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      rcases eq_or_ne j u with rfl | hju
      · unfold binEF1Envy; omega
      · have hj_le' := hj_le j hju
        unfold binEF1Envy at hj_max ⊢
        omega
    exact ⟨Nat.succ_pos d', hp_sink hpu, hPathY, hMaxLe⟩

/-- **Theorem 4.2 (`thm:near-EF1_orientation_upper_bound`)**: for any graphical additive binary
valuation and any near-EF1 orientation `A`, Algorithm 2 terminates at an EF1 orientation `B` in at
most `K * (n - 1)` valid orientation-preserving transfers, where `K = maxBinEF1Envy W u A`. -/
theorem thm_near_EF1_orientation_upper_bound {W : AdditiveValuation n m R} (h01 : (0 : R) < 1)
    (hBin : IsAdditiveBinary W) (hGraph : IsGraphical W) {u : Fin n} {A : BundleAllocation n m}
    (hOrient : IsOrientation W A) (hNear : IsNearEF1 W.toMonotoneValuation u A) :
    ∃ (B : BundleAllocation n m) (k : ℕ),
      W.toMonotoneValuation.IsEF1 B ∧
      IsOrientation W B ∧
      StepPath (IsValidOrientationTransfer W u) k A B ∧
      k ≤ maxBinEF1Envy W u A * (n - 1) := by
  -- Induct on the potential `Φ`: if `K = 0`, done in `0` steps; if `K ≥ 1` and a sink is at
  -- distance `d` (`1 ≤ d ≤ n - 1`), then `(K - 1) * (n - 1) + d ≤ Φ` strictly decreases by 1!
  have hPot : ∀ (Φ : ℕ) (X : BundleAllocation n m),
      IsOrientation W X → IsNearEF1 W.toMonotoneValuation u X →
      (∀ (d : ℕ) (s : Fin n), 1 ≤ d → IsEnvySink W X s →
        StepPath (Envies W.toMonotoneValuation X) d u s →
        (maxBinEF1Envy W u X - 1) * (n - 1) + d ≤ Φ →
        ∃ (B : BundleAllocation n m) (k : ℕ),
          W.toMonotoneValuation.IsEF1 B ∧ IsOrientation W B ∧
          StepPath (IsValidOrientationTransfer W u) k X B ∧ k ≤ Φ) := by
    intro Φ
    induction Φ with
    | zero =>
      intro X hOX hNX d s hd _ _ hle
      omega
    | succ Φ ih =>
      intro X hOX hNX d s hd hsSink hPath hle
      by_cases hEF1 : W.toMonotoneValuation.IsEF1 X
      · exact ⟨X, 0, hEF1, hOX, .zero X, Nat.zero_le _⟩
      · have hKpos : 0 < maxBinEF1Envy W u X := by
          have hne := mt (maxBinEF1Envy_eq_zero_iff h01 hBin hNX).1 hEF1
          omega
        -- Decompose `hPath : StepPath ... d u s` (`d ≥ 1`) into `u →^{d-1} p → s`.
        cases hPath with
        | zero _ => omega
        | @tail d' _ p _ hPathUp hEdgePs =>
          obtain ⟨Y, hValid, hProg⟩ :=
            orientation_step_progress h01 hBin hGraph hOX hNX hsSink hPathUp hEdgePs
          have hOY : IsOrientation W Y := hValid.2.1
          have hNY : IsNearEF1 W.toMonotoneValuation u Y := hValid.2.2.2.2.1
          rcases hProg with ⟨hd0, hKdec⟩ | ⟨hdPos, hpSink, hPathYp, hKle⟩
          · -- `d' = 0`, so `K` strictly decreased!
            by_cases hEF1Y : W.toMonotoneValuation.IsEF1 Y
            · exact ⟨Y, 1, hEF1Y, hOY, (StepPath.zero X).tail hValid, by omega⟩
            · have hKYpos : 0 < maxBinEF1Envy W u Y := by
                have hne := mt (maxBinEF1Envy_eq_zero_iff h01 hBin hNY).1 hEF1Y
                omega
              -- Find any sink reachable from `u` in `G_envy(Y)` (distance `1 ≤ dY ≤ n - 1`).
              obtain ⟨sY, dY, hsYSink, hPathY⟩ := exists_reachable_sink h01 hBin hOY u
              have hdY_pos : 1 ≤ dY := by
                by_contra h0
                have hdY0 : dY = 0 := by omega
                subst hdY0
                cases hPathY
                -- `u` is a sink in `G_envy(Y)`, contradicting `¬ IsEF1 Y`!
                apply hEF1Y
                rw [isEF1_iff_forall_isEF1Happy]
                intro i j
                by_cases hiu : i = u
                · subst hiu
                  exact fun hE => hsYSink j hE.envies
                · exact hNY i hiu j
              have hdY_le : dY ≤ n - 1 := envyPath_length_le h01 hBin hOY hPathY
              have hPotY : (maxBinEF1Envy W u Y - 1) * (n - 1) + dY ≤ Φ := by
                have hmul : (maxBinEF1Envy W u Y - 1) * (n - 1) + (n - 1) ≤
                    (maxBinEF1Envy W u X - 1) * (n - 1) := by
                  have : (maxBinEF1Envy W u Y - 1 + 1) * (n - 1) =
                      (maxBinEF1Envy W u Y - 1) * (n - 1) + (n - 1) := by ring
                  rw [← this]
                  exact Nat.mul_le_mul_right (n - 1) (by omega)
                omega
              obtain ⟨B, k, hEF1B, hOB, hPathB, hkLe⟩ :=
                ih Y hOY hNY dY sY hdY_pos hsYSink hPathY hPotY
              have hFirst : StepPath (IsValidOrientationTransfer W u) 1 X Y :=
                (StepPath.zero X).tail hValid
              exact ⟨B, 1 + k, hEF1B, hOB, hFirst.trans hPathB, by omega⟩
          · -- `d' > 0`, so `p` is a sink at distance `d' = d - 1` and `K` did not increase!
            have hPotY : (maxBinEF1Envy W u Y - 1) * (n - 1) + d' ≤ Φ := by
              have hmul : (maxBinEF1Envy W u Y - 1) * (n - 1) ≤
                  (maxBinEF1Envy W u X - 1) * (n - 1) :=
                Nat.mul_le_mul_right (n - 1) (by omega)
              omega
            obtain ⟨B, k, hEF1B, hOB, hPathB, hkLe⟩ :=
              ih Y hOY hNY d' p hdPos hpSink hPathYp hPotY
            have hFirst : StepPath (IsValidOrientationTransfer W u) 1 X Y :=
              (StepPath.zero X).tail hValid
            exact ⟨B, 1 + k, hEF1B, hOB, hFirst.trans hPathB, by omega⟩
  by_cases hEF1 : W.toMonotoneValuation.IsEF1 A
  · exact ⟨A, 0, hEF1, hOrient, .zero A, Nat.zero_le _⟩
  · have hKpos : 0 < maxBinEF1Envy W u A := by
      have hne := mt (maxBinEF1Envy_eq_zero_iff h01 hBin hNear).1 hEF1
      omega
    obtain ⟨s, d, hsSink, hPath⟩ := exists_reachable_sink h01 hBin hOrient u
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0
      cases hPath
      apply hEF1
      rw [isEF1_iff_forall_isEF1Happy]
      intro i j
      by_cases hiu : i = u
      · subst hiu; exact fun hE => hsSink j hE.envies
      · exact hNear i hiu j
    have hd_le : d ≤ n - 1 := envyPath_length_le h01 hBin hOrient hPath
    have hPotA : (maxBinEF1Envy W u A - 1) * (n - 1) + d ≤ maxBinEF1Envy W u A * (n - 1) := by
      have : maxBinEF1Envy W u A * (n - 1) =
          (maxBinEF1Envy W u A - 1) * (n - 1) + (n - 1) := by
        have hK1 : maxBinEF1Envy W u A = (maxBinEF1Envy W u A - 1) + 1 := by omega
        calc maxBinEF1Envy W u A * (n - 1)
            = ((maxBinEF1Envy W u A - 1) + 1) * (n - 1) := by rw [← hK1]
          _ = (maxBinEF1Envy W u A - 1) * (n - 1) + (n - 1) := by ring
      omega
    exact hPot (maxBinEF1Envy W u A * (n - 1)) A hOrient hNear d s hd_pos hsSink hPath hPotA

end OrientationUpperBound

/-! ### Theorem 4.3 (`thm:near-EF1_orientation_lower_bound`) and Theorem 3.6 (`thm:orientations`) -/

section OrientationLowerBound

/-- Cumulative bundle size offsets for the lower-bound construction of Theorem 4.3:
agent `0` gets `1` item, and each agent `i ≥ 1` gets `i + 2` items (corresponding to 1-indexed
`|X_1| = 1`, `|X_i| = i + 1` for `i ≥ 2`). -/
@[expose] def orientLBOffset : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => orientLBOffset (k + 1) + (k + 3)

/-- Closed-form formula `orientLBOffset n = (n^2 + 3n - 2) / 2` for all `n ≥ 1`. -/
theorem orientLBOffset_formula (n : ℕ) (hn : 1 ≤ n) :
    orientLBOffset n = (n * n + 3 * n - 2) / 2 := by
  have h2 : ∀ k, 1 ≤ k → 2 * orientLBOffset k + 2 = k * k + 3 * k := by
    intro k hk
    induction k with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero => rfl
      | succ j =>
        have ihj := ih (by omega)
        simp only [orientLBOffset]
        have hmul : (j + 1 + 1) * (j + 1 + 1) + 3 * (j + 1 + 1) =
            (j + 1) * (j + 1) + 3 * (j + 1) + 2 * (j + 3) := by ring
        rw [hmul, ← ihj]
        ring
  have := h2 n hn
  omega

private theorem orientLBOffset_strictMono : StrictMono orientLBOffset := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  cases k with
  | zero => simp [orientLBOffset]
  | succ r => simp [orientLBOffset]

private theorem orientLBOffset_step (i : ℕ) :
    orientLBOffset (i + 1) - orientLBOffset i = if i = 0 then 1 else i + 2 := by
  cases i with
  | zero => simp [orientLBOffset]
  | succ r => simp [orientLBOffset]

private def orientLBOwner (n : ℕ) (hn : 1 ≤ n) (g : Fin (orientLBOffset n)) : Fin n :=
  let s := Finset.univ.filter fun i : Fin n => orientLBOffset i.val ≤ g.val
  s.max' <| ⟨⟨0, hn⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [orientLBOffset]⟩⟩

private theorem orientLBOwner_spec (n : ℕ) (hn : 1 ≤ n) (g : Fin (orientLBOffset n)) (i : Fin n) :
    orientLBOwner n hn g = i ↔
      orientLBOffset i.val ≤ g.val ∧ g.val < orientLBOffset (i.val + 1) := by
  let s := Finset.univ.filter fun j : Fin n => orientLBOffset j.val ≤ g.val
  have hne : s.Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [orientLBOffset]⟩⟩
  have hmax_mem : orientLBOwner n hn g ∈ s := Finset.max'_mem s hne
  have hmax_le : orientLBOffset (orientLBOwner n hn g).val ≤ g.val :=
    (Finset.mem_filter.1 hmax_mem).2
  have hmax_lt : g.val < orientLBOffset ((orientLBOwner n hn g).val + 1) := by
    by_contra hge
    push Not at hge
    by_cases hlt : (orientLBOwner n hn g).val + 1 < n
    · let nxt : Fin n := ⟨(orientLBOwner n hn g).val + 1, hlt⟩
      have hnxt_mem : nxt ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩
      have hle := Finset.le_max' s nxt hnxt_mem
      have : nxt.val ≤ (orientLBOwner n hn g).val := hle
      dsimp [nxt] at this
      omega
    · have hEq : (orientLBOwner n hn g).val + 1 = n := by omega
      rw [hEq] at hge
      exact not_lt_of_ge hge g.isLt
  constructor
  · rintro rfl; exact ⟨hmax_le, hmax_lt⟩
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy (orientLBOwner n hn g) i with hlt | hEq | hgt
    · have hstep : (orientLBOwner n hn g).val + 1 ≤ i.val := hlt
      have hmono := orientLBOffset_strictMono.monotone hstep
      omega
    · exact hEq
    · have hstep : i.val + 1 ≤ (orientLBOwner n hn g).val := hgt
      have hmono := orientLBOffset_strictMono.monotone hstep
      omega

private theorem orientLB_bundle_card (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    ((BundleAllocation.ofAssignment (orientLBOwner n hn)).bundle i).card =
      if i.val = 0 then 1 else i.val + 2 := by
  have hmem : ∀ g : Fin (orientLBOffset n),
      g ∈ (BundleAllocation.ofAssignment (orientLBOwner n hn)).bundle i ↔
        orientLBOffset i.val ≤ g.val ∧ g.val < orientLBOffset (i.val + 1) := fun g => by
    rw [BundleAllocation.mem_ofAssignment, orientLBOwner_spec]
  let a := orientLBOffset i.val
  let b := orientLBOffset (i.val + 1)
  have hb_le : b ≤ orientLBOffset n := orientLBOffset_strictMono.monotone i.isLt
  have ha_le_b : a ≤ b := orientLBOffset_strictMono.monotone (Nat.le_succ _)
  let f : Fin (b - a) → Fin (orientLBOffset n) := fun r => ⟨a + r.val, by omega⟩
  have hf_inj : Function.Injective f := fun r₁ r₂ hEq =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val hEq))
  have hEqSet : (BundleAllocation.ofAssignment (orientLBOwner n hn)).bundle i =
      Finset.univ.image f := by
    ext g
    rw [hmem, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨g.val - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [f]; omega)⟩
    · rintro ⟨r, _, rfl⟩
      dsimp [f]; omega
  rw [hEqSet, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  exact orientLBOffset_step i.val

/-- **Theorem 4.3 (`thm:near-EF1_orientation_lower_bound`)**: for every `n ≥ 2`, there exists a
graphical additive binary instance with `m = (n^2 + 3n - 2) / 2` items and a complete near-EF1
orientation `X` (with `K = 1`) such that every sequence of valid orientation-preserving transfers
that either delivers a positively valued item to agent `0` or reaches an EF1 allocation requires at
least `n - 1` transfers. -/
theorem thm_near_EF1_orientation_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ (W : AdditiveValuation n ((n * n + 3 * n - 2) / 2) ℤ)
      (X : BundleAllocation n ((n * n + 3 * n - 2) / 2)),
      IsAdditiveBinary W ∧
      IsGraphical W ∧
      X.IsComplete ∧
      IsOrientation W X ∧
      IsNearEF1 W.toMonotoneValuation ⟨0, by omega⟩ X ∧
      maxBinEF1Envy W ⟨0, by omega⟩ X = 1 ∧
      (∀ (k : ℕ) (Y : BundleAllocation n ((n * n + 3 * n - 2) / 2)),
        StepPath (IsValidOrientationTransfer W ⟨0, by omega⟩) k X Y →
        (∃ g ∈ Y.bundle ⟨0, by omega⟩ \ X.bundle ⟨0, by omega⟩,
          0 < W.weight ⟨0, by omega⟩ g) → n - 1 ≤ k) ∧
      (∀ (k : ℕ) (Y : BundleAllocation n ((n * n + 3 * n - 2) / 2)),
        StepPath (IsValidOrientationTransfer W ⟨0, by omega⟩) k X Y →
        W.toMonotoneValuation.IsEF1 Y → n - 1 ≤ k) := by
  have hmEq : (n * n + 3 * n - 2) / 2 = orientLBOffset n :=
    (orientLBOffset_formula n (by omega)).symm
  rw [hmEq]
  have hn1 : 1 ≤ n := by omega
  let owner := orientLBOwner n hn1
  let X : BundleAllocation n (orientLBOffset n) := BundleAllocation.ofAssignment owner
  let W : AdditiveValuation n (orientLBOffset n) ℤ :=
    { weight := fun i g =>
        if owner g = i ∨ (owner g).val = i.val + 1 then 1 else 0
      weight_nonneg := fun _ _ => by split_ifs <;> omega }
  have hBin : IsAdditiveBinary W := fun i g => by
    dsimp [W]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hGraph : IsGraphical W := by
    intro g
    let a := owner g
    by_cases ha0 : a.val = 0
    · have hsub : (Finset.univ.filter fun i : Fin n => 0 < W.weight i g) ⊆ {a} := by
        intro i hi
        have hpos := (Finset.mem_filter.1 hi).2
        dsimp [W] at hpos
        split_ifs at hpos with hc
        · rcases hc with hEq | hsucc
          · exact Finset.mem_singleton.2 hEq.symm
          · omega
        · omega
      exact (Finset.card_le_card hsub).trans (by simp)
    · let prev : Fin n := ⟨a.val - 1, by omega⟩
      have hsub : (Finset.univ.filter fun i : Fin n => 0 < W.weight i g) ⊆ {a, prev} := by
        intro i hi
        have hpos := (Finset.mem_filter.1 hi).2
        dsimp [W] at hpos
        split_ifs at hpos with hc
        · rcases hc with hEq | hsucc
          · exact hEq ▸ Finset.mem_insert_self a _
          · exact Finset.mem_insert_of_mem
              (Finset.mem_singleton.2 (Fin.ext (by dsimp [prev]; omega)))
        · omega
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  have hComp : X.IsComplete := BundleAllocation.isComplete_ofAssignment owner
  have hOrient : IsOrientation W X := by
    intro i g hg
    have hEq : owner g = i := (BundleAllocation.mem_ofAssignment (f := owner)).1 hg
    dsimp [W]; rw [ite_eq_left (Or.inl hEq)]; omega
  have hCard (i : Fin n) : (X.bundle i).card = if i.val = 0 then 1 else i.val + 2 :=
    orientLB_bundle_card n hn1 i
  have hBinValX (i j : Fin n) :
      binVal W i (X.bundle j) =
        if j = i ∨ j.val = i.val + 1 then (X.bundle j).card else 0 := by
    unfold binVal
    split_ifs with hji
    · rw [Finset.filter_true_of_mem]
      intro g hg
      have hEq : owner g = j := (BundleAllocation.mem_ofAssignment (f := owner)).1 hg
      dsimp [W]
      rw [ite_eq_left (by
        rcases hji with rfl | hsucc
        · exact Or.inl hEq
        · exact Or.inr (hEq ▸ hsucc))]
    · rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
      intro g hg
      have hEq : owner g = j := (BundleAllocation.mem_ofAssignment (f := owner)).1 hg
      dsimp [W]
      rw [ite_eq_right (by
        rintro (h1 | h2)
        · exact hji (Or.inl (hEq.symm.trans h1))
        · exact hji (Or.inr (hEq ▸ h2)))]
      omega
  have hNear : IsNearEF1 W.toMonotoneValuation ⟨0, by omega⟩ X := by
    intro i hi0 j
    rw [← (binEF1Envy_spec (show (0 : ℤ) < 1 by omega) hBin X i j).1]
    unfold binEF1Envy
    rw [hBinValX i j, hBinValX i i, ite_eq_left (Or.inl rfl)]
    have hi_ne0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
    split_ifs with hji
    · rcases hji with rfl | hsucc
      · omega
      · have hci := hCard i
        have hcj := hCard j
        rw [ite_eq_right hi_ne0] at hci
        rw [ite_eq_right (by omega : j.val ≠ 0)] at hcj
        omega
    · omega
  have hK1 : maxBinEF1Envy W ⟨0, by omega⟩ X = 1 := by
    let u₀ : Fin n := ⟨0, by omega⟩
    let a₁ : Fin n := ⟨1, by omega⟩
    have ha1_val : binEF1Envy W X u₀ a₁ = 1 := by
      unfold binEF1Envy
      rw [hBinValX u₀ a₁, hBinValX u₀ u₀, ite_eq_left (Or.inr (by simp [u₀, a₁])),
        ite_eq_left (Or.inl rfl), hCard a₁, hCard u₀]
      simp [a₁, u₀]
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun y hy => ?_
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
      unfold binEF1Envy
      rw [hBinValX u₀ j, hBinValX u₀ u₀, ite_eq_left (Or.inl rfl), hCard u₀]
      simp only [u₀, ↓reduceIte]
      split_ifs with hj
      · rcases hj with rfl | hsucc
        · rw [hCard ⟨0, by omega⟩]; simp
        · have hcj := hCard j
          rw [ite_eq_right (by omega : j.val ≠ 0)] at hcj
          omega
      · omega
    · exact ha1_val ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ a₁))
  -- Core prefix-preservation invariant: after `k` valid orientation transfers from `X`,
  -- for every `i` with `i.val + 1 + k < n`, `Y.bundle i = X.bundle i` and
  -- `X.bundle ⟨i.val + 1, _⟩ ⊆ Y.bundle ⟨i.val + 1, _⟩`.
  have hPrefix : ∀ {k : ℕ} {A₀ Y : BundleAllocation n (orientLBOffset n)},
      StepPath (IsValidOrientationTransfer W ⟨0, by omega⟩) k A₀ Y → A₀ = X →
      ∀ (i : Fin n) (hi : i.val + 1 + k < n),
        Y.bundle i = X.bundle i ∧
          X.bundle ⟨i.val + 1, by omega⟩ ⊆ Y.bundle ⟨i.val + 1, by omega⟩ := by
    intro k A₀ Y hp hEqA
    induction hp with
    | zero _ =>
      subst hEqA
      intro i _; exact ⟨rfl, Finset.Subset.rfl⟩
    | @tail r _ B C _ hstep ih =>
      have ih' := ih hEqA
      obtain ⟨hOB, hOC, _, ⟨a, b, g, hgB, hab, rfl⟩, hNC, _⟩ := hstep
      -- First prove `n - 1 - r ≤ a.val` (so donor `a` cannot be any index `< n - 1 - r`).
      have ha_ge : n - 1 ≤ a.val + r := by
        by_contra hlt
        push Not at hlt
        have ha_inv := ih' a (by omega)
        have hBa : B.bundle a = X.bundle a := ha_inv.1
        have hBa_next : X.bundle ⟨a.val + 1, by omega⟩ ⊆ B.bundle ⟨a.val + 1, by omega⟩ := ha_inv.2
        have hgX : g ∈ X.bundle a := hBa ▸ hgB
        have howner_g : owner g = a := (BundleAllocation.mem_ofAssignment (f := owner)).1 hgX
        by_cases ha0 : a.val = 0
        · -- Agent `0` cannot transfer any item of `X.bundle 0` because no `b ≠ 0` values it.
          have hpos_b : 0 < W.weight b g :=
            hOC b g (by simp [BundleAllocation.transferGood_bundle_target])
          dsimp [W] at hpos_b
          rw [howner_g] at hpos_b
          split_ifs at hpos_b with hc
          · rcases hc with hEq | hsucc
            · exact hab hEq
            · omega
          · omega
        · -- Agent `a ≥ 1` loses `g` from `X.bundle a`, dropping `|C.bundle a| = a + 1`,
          -- while `C.bundle (a + 1) ⊇ X.bundle (a + 1)` has `a + 3` items valued 1 by `a`,
          -- so `a ≠ 0` EF1-envies `a + 1` in `C`, contradicting `hNC`!
          have ha_ne0 : a ≠ ⟨0, by omega⟩ := fun hEq => ha0 (congrArg Fin.val hEq)
          let nxt : Fin n := ⟨a.val + 1, by omega⟩
          have hnotEnv : ¬ EF1Envies W.toMonotoneValuation (B.transferGood a b g hgB) a nxt :=
            hNC a ha_ne0 nxt
          rw [← (binEF1Envy_spec (show (0 : ℤ) < 1 by omega) hBin _ a nxt).1] at hnotEnv
          unfold binEF1Envy at hnotEnv
          have hCa_own : binVal W a ((B.transferGood a b g hgB).bundle a) =
              ((B.transferGood a b g hgB).bundle a).card :=
            binVal_own_bundle_of_orientation hBin hOC a
          have hCa_card : ((B.transferGood a b g hgB).bundle a).card = a.val + 1 := by
            rw [BundleAllocation.transferGood_bundle_source B g hgB hab,
              Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hgB),
              Finset.card_singleton, hBa, hCard a, ite_eq_right ha0]
            omega
          have hCnxt_sup : X.bundle nxt ⊆ (B.transferGood a b g hgB).bundle nxt := by
            have hanxt : nxt ≠ a := fun hEq => by
              have := congrArg Fin.val hEq; dsimp [nxt] at this; omega
            rcases eq_or_ne nxt b with rfl | hnb
            · rw [BundleAllocation.transferGood_bundle_target]
              exact hBa_next.trans (Finset.subset_insert g _)
            · rw [BundleAllocation.transferGood_bundle_other B g hgB hnb hanxt]
              exact hBa_next
          have hCnxt_ge : a.val + 3 ≤ binVal W a ((B.transferGood a b g hgB).bundle nxt) := by
            have h1 : binVal W a (X.bundle nxt) ≤
                binVal W a ((B.transferGood a b g hgB).bundle nxt) :=
              Finset.card_le_card (Finset.filter_subset_filter _ hCnxt_sup)
            rw [hBinValX a nxt, ite_eq_left (Or.inr rfl), hCard nxt,
              ite_eq_right (by dsimp [nxt]; omega)] at h1
            dsimp [nxt] at h1
            omega
          omega
      -- Moreover `b` values `g` positively, and `a` values `g` positively, so `b.val ≥ a.val - 1`
      -- (in fact `|owner g - a| ≤ 1` and `|owner g - b| ≤ 1`? Wait: check `b.val` carefully!
      -- Could `owner g = a + 1` and `b = a - 1`? No! `owner g` is ONLY valued by `owner g` and
      -- `owner g - 1`! Since BOTH `a` and `b` are in `{owner g, owner g - 1}` and `a ≠ b`,
      -- we have `a.val = b.val + 1` OR `b.val = a.val + 1`, hence `a.val ≤ b.val + 1`!).
      have hb_ge : a.val ≤ b.val + 1 := by
        have hpos_a : 0 < W.weight a g := hOB a g hgB
        have hpos_b : 0 < W.weight b g :=
          hOC b g (by simp [BundleAllocation.transferGood_bundle_target])
        have hwa : owner g = a ∨ (owner g).val = a.val + 1 := by
          dsimp [W] at hpos_a; split_ifs at hpos_a with h
          · exact h
          · omega
        have hwb : owner g = b ∨ (owner g).val = b.val + 1 := by
          dsimp [W] at hpos_b; split_ifs at hpos_b with h
          · exact h
          · omega
        rcases hwa with h1 | h1 <;> rcases hwb with h2 | h2
        · exfalso; exact hab (h1.symm.trans h2)
        · rw [h1] at h2; omega
        · rw [h2] at h1; omega
        · exfalso; exact hab (Fin.ext (by omega))
      intro i hi
      have hi_prev := ih' i (by omega)
      have hia : i ≠ a := fun hEq => by rw [hEq] at hi; omega
      have hib : i ≠ b := fun hEq => by rw [hEq] at hi; omega
      have hnext_a : (⟨i.val + 1, by omega⟩ : Fin n) ≠ a := fun hEq => by
        have := congrArg Fin.val hEq; dsimp at this; omega
      refine ⟨?_, ?_⟩
      · rw [BundleAllocation.transferGood_bundle_other B g hgB hib hia, hi_prev.1]
      · rcases eq_or_ne (⟨i.val + 1, by omega⟩ : Fin n) b with hEq | hnb
        · rw [hEq, BundleAllocation.transferGood_bundle_target]
          exact (hEq ▸ hi_prev.2).trans (Finset.subset_insert g _)
        · rw [BundleAllocation.transferGood_bundle_other B g hgB hnb hnext_a]
          exact hi_prev.2
  refine ⟨W, X, hBin, hGraph, hComp, hOrient, hNear, hK1, ?_, ?_⟩
  · intro k Y hPath ⟨g, hg, _⟩
    by_contra hlt
    push Not at hlt
    have h0 := (hPrefix hPath rfl ⟨0, by omega⟩ (show 0 + 1 + k < n by omega)).1
    rw [h0, Finset.sdiff_self] at hg
    simp at hg
  · intro k Y hPath hEF1
    by_contra hlt
    push Not at hlt
    have h0 := hPrefix hPath rfl ⟨0, by omega⟩ (show 0 + 1 + k < n by omega)
    have hnot : ¬ EF1Envies W.toMonotoneValuation Y ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      (isEF1_iff_forall_isEF1Happy W.toMonotoneValuation Y).1 hEF1 ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [← (binEF1Envy_spec (show (0 : ℤ) < 1 by omega) hBin Y
      ⟨0, by omega⟩ ⟨1, by omega⟩).1] at hnot
    unfold binEF1Envy at hnot
    have hY0 : binVal W ⟨0, by omega⟩ (Y.bundle ⟨0, by omega⟩) = 1 := by
      rw [h0.1, hBinValX ⟨0, by omega⟩ ⟨0, by omega⟩, ite_eq_left (Or.inl rfl),
        hCard ⟨0, by omega⟩]
      simp
    have hY1 : 3 ≤ binVal W ⟨0, by omega⟩ (Y.bundle ⟨1, by omega⟩) := by
      have h1 : binVal W ⟨0, by omega⟩ (X.bundle ⟨1, by omega⟩) ≤
          binVal W ⟨0, by omega⟩ (Y.bundle ⟨1, by omega⟩) :=
        Finset.card_le_card (Finset.filter_subset_filter _ h0.2)
      rw [hBinValX ⟨0, by omega⟩ ⟨1, by omega⟩, ite_eq_left (Or.inr rfl),
        hCard ⟨1, by omega⟩] at h1
      simpa using h1
    omega

/-- **Theorem 3.6 (`thm:orientations`)**: combines the upper bound `K * (n - 1)` of Theorem 4.2
with the tight `n - 1` (`K = 1`) lower bound of Theorem 4.3 for graphical additive binary
orientations. -/
theorem thm_orientations {n m : ℕ} {W : AdditiveValuation n m ℤ}
    (hBin : IsAdditiveBinary W) (hGraph : IsGraphical W) {u : Fin n}
    {A : BundleAllocation n m} (hOrient : IsOrientation W A)
    (hNear : IsNearEF1 W.toMonotoneValuation u A) :
    ∃ (B : BundleAllocation n m) (k : ℕ),
      W.toMonotoneValuation.IsEF1 B ∧
      IsOrientation W B ∧
      StepPath (IsValidOrientationTransfer W u) k A B ∧
      k ≤ maxBinEF1Envy W u A * (n - 1) :=
  thm_near_EF1_orientation_upper_bound (show (0 : ℤ) < 1 by omega) hBin hGraph hOrient hNear

end OrientationLowerBound

end Papers.arxiv_2410_14421
