module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Boczek, Tomasz Józefiak, Marek
   Kaluszka, Andrzej Okolewski, "The Choquet-like operator with respect to an admissible order
   as a tool for aggregating multivalued data", arXiv:2404.07994 (v1),
   https://arxiv.org/abs/2404.07994v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07994.SpecialC1
public import Papers.arxiv_2404_07994.SpecialC2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Counterexamples and Joint Intended-Domain Non-Vacuity Witnesses

This module provides machine-checked counterexamples for the four compiled source discrepancies in
Boczek, Józefiak, Kaluszka, and Okolewski (`arXiv:2404.07994v1`) documented in
`README.md#formalization-notes`, together with concrete non-degenerate intended-domain
witnesses demonstrating that the hypotheses of the main theorems are jointly satisfiable.

## Main declarations

- **Erratum 1** (missing range closure `ChoquetRangeClosed` in Section 4):
  - `erratum1_iv_satisfies_monoBoundary_I`, `erratum1_iv_satisfies_monoBoundary_II`,
    `erratum1_iv_not_aggregation_I`, `erratum1_iv_not_aggregation_II`: on `ivUnitK` with the
    Xu-Yager order `alphaBetaOrder (1/2) 1`, for every `3 ≤ n`, an explicit operator satisfies
    all stated conditions of Theorem 4.1 (`tw:ag`), Corollary 4.3 (`cor1:1`), Corollary 4.9
    (`cor:4.9`), Corollary 4.12 (`cor:4.12`), and the repaired (`≤_a`-monotone) Corollary 4.10,
    yet maps `([1/2, 1/2], ...)` to `[0, 3/2] ∉ ivUnitK`.
  - `erratum1_vv_repaired_cor411_counterexample`: on `vvUnitK 2` with `lexOrderVec 2`, for every
    `3 ≤ n`, an explicit operator satisfies all conditions of the repaired (`≤_a`-monotone)
    Corollary 4.11, yet maps `((1/2, 1/2), ...)` to `(0, 3/2) ∉ vvUnitK 2`.
  - `erratum1_cor45_star_counterexample`: on a star-shaped subset `starVecK ⊆ [0, 1]^2` with
    `lexOrderVec 2` and `vvMul`, Corollary 4.5's stated condition holds yet `ChoquetRangeClosed`
    fails.
  - `erratum1_cor413_star_counterexample`: on `starVecK` with `lexOrderVec 2` and `vvMul`, a
    3-stratum dissimilarity `starStratumDissim` satisfies all hypotheses and `DissimAddCond` of
    Corollary 4.13 for `n = 3`, yet outputs `(1/2, 1) ∉ starVecK`.
- **Erratum 2** (`0 + 0 ∈ K` vs `0 + 0 = 0` in Remark 4.2 and Corollary 4.9, plus `n = 2`):
  - `ShiftedNNReal`, `erratum2_cor49_shifted_counterexample`: `x ⊕ y = x + y + 1/10` on `ℝ≥0`
    satisfies `0 ⊕ 0 ∈ [0, 1]`, strict order compatibility, `ChoquetRangeClosed`, and all stated
    conditions of Corollary 4.9 (`cor:4.9`), yet `C^I((0, 0, 0), μ) = 1/5 ≠ 0`.
  - `erratum2_rem42_n2_counterexample`: for `n = 2` on standard `ℝ≥0`, Theorem 4.1(b) holds
    without `L(0, 0, b₁, b₂) = 0` for all `b₂ ≤ b₁`.
- **Erratum 3** (Corollaries 4.10 and 4.11: `[0, 1]` codomain for `C^i` and componentwise
  monotonicity):
  - `erratum3_negative_slope_real`: for `k = 1, n = 3`, a genuine real-valued aggregation
    function requires `C(1/2) = -1/10 < 0`.
  - `erratum3_iv_choquet_not_componentwise_mono`, `erratum3_vv_choquet_not_componentwise_mono`:
    the standard IV (Xu-Yager) and VV (`lexOrderVec 2`) Choquet integrals are aggregation
    functions whose coordinate functions fail to be monotone w.r.t. `leA`.
- **Erratum 4** (Proposition 5.2 / `prop:takac` and Appendix C line 1973):
  - `not_isDissimilarityFun_takacMap`: for every `α, β ∈ (0, 1)` (`α ≠ β`), every symmetric
    `IsBinaryAggregation M`, and every `IsStrictlyMonotoneRealDissim δ`, `takacMap` fails
    `IsDissimilarityFun` (`def:dis`(d)).
  - `erratum4_concrete_takac`: explicit instantiation with `α = 1/2, β = 3/4`, arithmetic mean
    `M`, and `δ(u, v) = |u - v|`.
  - `appendixC_line1973_bound`: for `δ(u, v) = |u - v|`, intervals `[0, x_i]` satisfy
    `δ(K_α([0, x_i]), 0) ≤ α`, never reaching `(α, 1]`.
- **Intended-domain non-vacuity witnesses**:
  - `realAbsDissim`, `isStrictlyMonotoneRealDissim_realAbsDissim`, `ivPureKAlphaDissim`,
    `witness_cor_4_14_aggregation`.

## Source correspondence

- `main.tex` (`arXiv:2404.07994v1`): Sections 4, 4.1.1, 4.1.2,
  4.2, 4.2.1, and Appendix C; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_07994

section CanonicalDissimilarities

/-- Standard real absolute-difference dissimilarity `δ(u, v) = |u - v|` on `unitInterval`. -/
def realAbsDissim (u v : unitInterval) : unitInterval :=
  ⟨|(u : ℝ) - (v : ℝ)|, by
    have := u.2.1; have := u.2.2; have := v.2.1; have := v.2.2
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩⟩

/-- Real coercion of `realAbsDissim`. -/
@[simp, grind =]
lemma realAbsDissim_coe (u v : unitInterval) :
    (realAbsDissim u v : ℝ) = |(u : ℝ) - (v : ℝ)| := by
  rfl

/-- `realAbsDissim` is a real-valued dissimilarity function. -/
theorem isDissimilarityFun_realAbsDissim :
    IsDissimilarityFun (inferInstance : LinearOrder ℝ) (0 : unitInterval) (1 : unitInterval)
      realAbsDissim := by
  refine isDissimilarityFun_iff.mpr ⟨fun u v ↦ Subtype.ext (by simp [abs_sub_comm]),
    Subtype.ext (by simp), fun u ↦ Subtype.ext (by simp), ?_⟩
  intro x y z hxy hyz
  have hx : (x : ℝ) ≤ (y : ℝ) := hxy
  have hy : (y : ℝ) ≤ (z : ℝ) := hyz
  simp only [realAbsDissim_coe]
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  exact ⟨by linarith, by linarith⟩

/-- `realAbsDissim` is a strictly monotone real-valued dissimilarity function. -/
theorem isStrictlyMonotoneRealDissim_realAbsDissim :
    IsStrictlyMonotoneRealDissim realAbsDissim := by
  refine isStrictlyMonotoneRealDissim_iff.mpr ⟨isDissimilarityFun_realAbsDissim, ?_, ?_⟩
  · intro x y z hxy hyz
    have hx : (x : ℝ) ≤ (y : ℝ) := Subtype.coe_le_coe.mpr hxy
    have hy : (y : ℝ) < (z : ℝ) := Subtype.coe_lt_coe.mpr hyz
    change (realAbsDissim x y : ℝ) < (realAbsDissim x z : ℝ)
    simp only [realAbsDissim_coe]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · intro x y z hxy hyz
    have hx : (x : ℝ) < (y : ℝ) := Subtype.coe_lt_coe.mpr hxy
    have hy : (y : ℝ) ≤ (z : ℝ) := Subtype.coe_le_coe.mpr hyz
    change (realAbsDissim y z : ℝ) < (realAbsDissim x z : ℝ)
    simp only [realAbsDissim_coe]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-- `realAbsDissim` satisfies equation `(rdes:1)` (`realDissimDiffCond`). -/
theorem realDissimDiffCond_realAbsDissim : realDissimDiffCond realAbsDissim := by
  rw [realDissimDiffCond_iff]
  intro b₁ b₂ hb
  have hle : (b₂ : ℝ) ≤ (b₁ : ℝ) := Subtype.coe_le_coe.mpr hb
  have h1 := b₁.2.1; have h2 := b₂.2.1
  simp only [realAbsDissim_coe, Set.Icc.coe_zero, sub_zero]
  rw [abs_of_nonneg (by linarith), abs_of_nonneg h1, abs_of_nonneg h2]

/-- `realAbsDissim (·, 0)` is surjective onto `unitInterval`. -/
theorem realAbsDissim_surj (t : unitInterval) : ∃ s : unitInterval, realAbsDissim s 0 = t :=
  ⟨t, Subtype.ext (by simp [abs_of_nonneg t.2.1])⟩

end CanonicalDissimilarities

section Erratum1

/-- The midpoint `1/2` as an element of `unitInterval`. -/
noncomputable def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Real coercion of `halfUnit`. -/
@[simp, grind =]
lemma halfUnit_coe : (halfUnit : ℝ) = 1 / 2 := by rfl

/-- `halfUnit ≠ 1` in `unitInterval`. -/
lemma halfUnit_ne_one : halfUnit ≠ (1 : unitInterval) := by
  intro h
  have := congrArg Subtype.val h
  norm_num [halfUnit_coe] at this

/-- The Xu-Yager admissible order `≤_(1/2, 1)` on `NonemptyInterval ℝ≥0`. -/
@[instance_reducible]
noncomputable def xuYagerOrder : LinearOrder (NonemptyInterval NNReal) :=
  alphaBetaOrder halfUnit 1 halfUnit_ne_one

/-- Constant-in-weight interval operator `F(0, a) = [0, 0]`, `F(1, a) = [1/n, 1/n]`, and
`F(x, a) = [0, 3/(2n)]` for `x ∈ ivUnitK \ {[0, 0], [1, 1]}`. -/
noncomputable def ivRangeFailF (n : ℕ) (hn : 3 ≤ n) (x : ivUnitK) (_ : unitInterval) : ivUnitK :=
  if x.1 = ivZero then ⟨ivZero, ivZero_mem_ivUnitK⟩
  else if x.1 = ivOne then
    ⟨NonemptyInterval.pure (1 / (n : NNReal)), mem_ivUnitK_iff.mpr <| by
      change (1 : NNReal) / (n : NNReal) ≤ 1
      have hn1 : (1 : NNReal) ≤ (n : NNReal) := by exact_mod_cast (by omega : 1 ≤ n)
      exact div_le_one_of_le₀ hn1 zero_le⟩
  else
    ⟨⟨(0, 3 / (2 * (n : NNReal))), zero_le⟩, mem_ivUnitK_iff.mpr <| by
      change (3 : NNReal) / (2 * (n : NNReal)) ≤ 1
      have h3 : (3 : NNReal) ≤ 2 * (n : NNReal) := by exact_mod_cast (by omega : 3 ≤ 2 * n)
      exact div_le_one_of_le₀ h3 zero_le⟩

private lemma ivOne_ne_ivZero : ivOne ≠ ivZero := by
  intro h; have := congrArg (·.fst) h; simp at this

private lemma isNonDecreasingOn_three_tier {U : Type*} {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U} {f : K → U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA) (a b c : U)
    (hf0 : ∀ x : K, x.1 = zeroK → f x = a) (hf1 : ∀ x : K, x.1 = oneK → f x = c)
    (hfm : ∀ x : K, x.1 ≠ zeroK → x.1 ≠ oneK → f x = b)
    (hab : leA.le a b) (hbc : leA.le b c) :
    IsNonDecreasingOn leA Set.univ f := by
  refine isNonDecreasingOn_iff.mpr fun x₁ x₂ _ _ hle ↦ ?_
  by_cases h10 : x₁.1 = zeroK
  · rw [hf0 x₁ h10]
    by_cases h20 : x₂.1 = zeroK
    · rw [hf0 x₂ h20]; exact leA.le_refl _
    · by_cases h21 : x₂.1 = oneK
      · rw [hf1 x₂ h21]; exact leA.le_trans _ _ _ hab hbc
      · rw [hfm x₂ h20 h21]; exact hab
  · by_cases h11 : x₁.1 = oneK
    · have h21 : x₂.1 = oneK :=
        leA.le_antisymm _ _ (hK.le_admissible hadm x₂.2).2 (h11 ▸ hle)
      rw [hf1 x₁ h11, hf1 x₂ h21]; exact leA.le_refl _
    · rw [hfm x₁ h10 h11]
      by_cases h20 : x₂.1 = zeroK
      · exact absurd (leA.le_antisymm _ _ (h20 ▸ hle) (hK.le_admissible hadm x₁.2).1) h10
      · by_cases h21 : x₂.1 = oneK
        · rw [hf1 x₂ h21]; exact hbc
        · rw [hfm x₂ h20 h21]; exact leA.le_refl _

private lemma nnreal_mul_three_div_two_mul (n : ℕ) (hn : 0 < n) :
    (n : NNReal) * (3 / (2 * (n : NNReal))) = 3 / 2 := by
  have hR : ((n : NNReal) * (3 / (2 * (n : NNReal))) : ℝ) = 3 / 2 := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast; field_simp
  exact NNReal.coe_injective (by simpa using hR)

private lemma ivRangeFailF_mono (n : ℕ) (hn : 3 ≤ n) (a : unitInterval) :
    IsNonDecreasingOn xuYagerOrder Set.univ (fun x ↦ (ivRangeFailF n hn x a).1) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_mid : kAlpha halfUnit (⟨(0, 3 / (2 * (n : NNReal))), zero_le⟩ :
      NonemptyInterval NNReal) = 3 / (4 * (n : ℝ)) := by
    rw [kAlpha_apply, halfUnit_coe]; push_cast; field_simp; ring
  have hk_one : kAlpha halfUnit (NonemptyInterval.pure (1 / (n : NNReal))) = 1 / (n : ℝ) := by
    rw [kAlpha_pure]; push_cast; rfl
  have hk_zero : kAlpha halfUnit ivZero = 0 := by rw [ivZero_def, kAlpha_pure]; simp
  refine isNonDecreasingOn_three_tier isBoundedSubset_ivUnitK
    (isAdmissibleOrder_alphaBetaOrder halfUnit 1 halfUnit_ne_one)
    ivZero ⟨(0, 3 / (2 * (n : NNReal))), zero_le⟩ (NonemptyInterval.pure (1 / (n : NNReal)))
    (fun x hx ↦ by simp only [ivRangeFailF, hx, ↓reduceIte])
    (fun x hx ↦ by simp only [ivRangeFailF, hx, ivOne_ne_ivZero, ↓reduceIte])
    (fun x hx0 hx1 ↦ by simp only [ivRangeFailF, hx0, hx1, ↓reduceIte]) ?_ ?_
  · rw [xuYagerOrder, alphaBetaOrder_le_iff]; left; rw [hk_zero, hk_mid]; positivity
  · rw [xuYagerOrder, alphaBetaOrder_le_iff]; left; rw [hk_mid, hk_one]
    have hlt : 3 / (4 * (n : ℝ)) < 4 / (4 * (n : ℝ)) :=
      div_lt_div_of_pos_right (by norm_num) (by positivity)
    have heq : 4 / (4 * (n : ℝ)) = 1 / (n : ℝ) := by field_simp
    linarith

private lemma ivRangeFailF_finSum_one (n : ℕ) (hn : 3 ≤ n) :
    finSum (by omega : 0 < n)
      (fun _ : Fin n ↦ (ivRangeFailF n hn ⟨ivOne, ivOne_mem_ivUnitK⟩ 0).1) = ivOne := by
  have hval : (ivRangeFailF n hn ⟨ivOne, ivOne_mem_ivUnitK⟩ 0).1 =
      NonemptyInterval.pure (1 / (n : NNReal)) := by
    simp [ivRangeFailF, ivOne_ne_ivZero]
  have hsum : finSum (by omega : 0 < n)
      (fun _ : Fin n ↦ NonemptyInterval.pure (1 / (n : NNReal))) = ivOne := by
    rw [finSum_eq_sum]
    apply NonemptyInterval.toProd_injective
    have hnn : (n : NNReal) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hfst : (∑ _i : Fin n, NonemptyInterval.pure (1 / (n : NNReal))).fst =
        ∑ _i : Fin n, (1 / (n : NNReal)) :=
      map_sum (⟨⟨fun x : NonemptyInterval NNReal ↦ x.fst, rfl⟩, fun _ _ ↦ rfl⟩ :
        NonemptyInterval NNReal →+ NNReal) _ Finset.univ
    have hsnd : (∑ _i : Fin n, NonemptyInterval.pure (1 / (n : NNReal))).snd =
        ∑ _i : Fin n, (1 / (n : NNReal)) :=
      map_sum (⟨⟨fun x : NonemptyInterval NNReal ↦ x.snd, rfl⟩, fun _ _ ↦ rfl⟩ :
        NonemptyInterval NNReal →+ NNReal) _ Finset.univ
    refine Prod.ext ?_ ?_
    · rw [hfst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hnn, ivOne_fst]
    · rw [hsnd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hnn, ivOne_snd]
  simpa [hval] using hsum

/-- Erratum 1 (Type-I): for every `3 ≤ n`, `ivRangeFailF` satisfies `IsChoquetMonoBoundary`
(and hence all stated hypotheses and conditions of Theorem 4.1, Corollary 4.3, Corollary 4.9,
and the repaired `≤_a`-monotone Corollary 4.10) on `ivUnitK` with the Xu-Yager order
`alphaBetaOrder (1/2) 1`. -/
theorem erratum1_iv_satisfies_monoBoundary_I (n : ℕ) (hn : 3 ≤ n) :
    IsChoquetMonoBoundary xuYagerOrder
      ⟨ivZero, ivZero_mem_ivUnitK⟩ ⟨ivOne, ivOne_mem_ivUnitK⟩ (by omega : 0 < n)
      (fun x _ b₁ b₂ ↦ ivRangeFailF n hn x (subUnit b₁ b₂)) := by
  dsimp only [xuYagerOrder]
  rw [isChoquetMonoBoundary_I_sub_iff isBoundedSubset_ivUnitK
    (isAdmissibleOrder_alphaBetaOrder halfUnit 1 halfUnit_ne_one)
    (isStrictOrderCompatAdd_alphaBetaOrder halfUnit 1 halfUnit_ne_one)
    (ivZero_add ivZero) hn]
  refine ⟨fun _ _ _ ↦ rfl, fun b ↦ ivRangeFailF_mono n hn b, fun _ ↦ by simp [ivRangeFailF],
    fun _ _ ↦ ivRangeFailF_finSum_one n hn⟩

/-- Erratum 1 (Type-II): for every `3 ≤ n`, `ivRangeFailF` also satisfies `IsChoquetMonoBoundary`
(and hence all stated conditions of Corollary 4.12) as a Type-II operator on `ivUnitK`. -/
theorem erratum1_iv_satisfies_monoBoundary_II (n : ℕ) (hn : 3 ≤ n) :
    IsChoquetMonoBoundary xuYagerOrder
      ⟨ivZero, ivZero_mem_ivUnitK⟩ ⟨ivOne, ivOne_mem_ivUnitK⟩ (by omega : 0 < n)
      (fun x₁ _ _ _ ↦ ivRangeFailF n hn x₁ 0) := by
  dsimp only [xuYagerOrder]
  rw [isChoquetMonoBoundary_II_ge_three_iff isBoundedSubset_ivUnitK
    (isAdmissibleOrder_alphaBetaOrder halfUnit 1 halfUnit_ne_one)
    (isStrictOrderCompatAdd_alphaBetaOrder halfUnit 1 halfUnit_ne_one) hn
    (fun x₁ _ _ ↦ ivRangeFailF n hn x₁ 0)]
  refine ⟨fun _ _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · intro u v _ _ _ _
    refine isNonDecreasingOn_iff.mpr fun x₁ x₂ _ _ hle ↦ ?_
    have hcomp := isOrderCompatAdd_of_strict
      (isStrictOrderCompatAdd_alphaBetaOrder halfUnit 1 halfUnit_ne_one)
    exact hcomp.add_le_add
      (isNonDecreasingOn_iff.mp (ivRangeFailF_mono n hn 0) trivial trivial hle)
      (xuYagerOrder.le_refl _)
  · intro u _
    exact isNonDecreasingOn_iff.mpr fun x₁ x₂ _ _ hle ↦
      isNonDecreasingOn_iff.mp (ivRangeFailF_mono n hn 0) trivial trivial hle
  · have hz : (ivRangeFailF n hn ⟨ivZero, ivZero_mem_ivUnitK⟩ 0).1 = ivZero := by
      simp [ivRangeFailF]
    simpa [hz] using finSum_const_of_idempotent (ivZero_add ivZero) (hn := (by omega : 0 < n))
  · exact (finSum_congr (by omega) fun i ↦ by split_ifs <;> rfl).trans
      (ivRangeFailF_finSum_one n hn)

private noncomputable def erratum1Mid : ivUnitK :=
  ⟨NonemptyInterval.pure (1 / 2 : NNReal),
    mem_ivUnitK_iff.mpr (NNReal.coe_le_coe.mp (by norm_num))⟩

private noncomputable def erratum1Cap (n : ℕ) (hn : 0 < n) : Capacity n :=
  capacityOfChain hn (fun i ↦ if i.val = 0 then 1 else 0) (by simp) (by
    intro i j hij; have : i.val ≤ j.val := hij; dsimp only; split_ifs
    all_goals first | exact le_rfl | exact unitInterval.nonneg' | omega)

private lemma erratum1_iv_eval_mid (n : ℕ) (hn : 3 ≤ n) :
    choquetOp ⟨ivZero, ivZero_mem_ivUnitK⟩ (by omega : 0 < n)
      (fun x _ b₁ b₂ ↦ ivRangeFailF n hn x (subUnit b₁ b₂)) (fun _ ↦ erratum1Mid)
      (erratum1Cap n (by omega)) 1 ∉ ivUnitK := by
  intro hmem
  have hne0 : erratum1Mid.1 ≠ ivZero := by
    intro h; have := congrArg (·.fst) h
    have hR := congrArg NNReal.toReal this
    simp [erratum1Mid] at hR
  have hne1 : erratum1Mid.1 ≠ ivOne := by
    intro h; have := congrArg (·.fst) h
    have hR := congrArg NNReal.toReal this
    simp [erratum1Mid] at hR
  have hval : ∀ i : Fin n, (ivRangeFailF n hn erratum1Mid
      (subUnit (erratum1Cap n (by omega) (upperSet 1 i))
        (erratum1Cap n (by omega) (nextUpperSet 1 i)))).1.snd = 3 / (2 * (n : NNReal)) := by
    intro _; simp [ivRangeFailF, hne0, hne1]
  have hsnd : (choquetOp ⟨ivZero, ivZero_mem_ivUnitK⟩ (by omega : 0 < n)
      (fun x _ b₁ b₂ ↦ ivRangeFailF n hn x (subUnit b₁ b₂)) (fun _ ↦ erratum1Mid)
      (erratum1Cap n (by omega)) 1).snd ≤ 1 :=
    mem_ivUnitK_iff.mp hmem
  rw [choquetOp_def, finSum_iv_snd] at hsnd
  have hsum : ∑ i : Fin n, (ivRangeFailF n hn erratum1Mid
      (subUnit (erratum1Cap n (by omega) (upperSet 1 i))
        (erratum1Cap n (by omega) (nextUpperSet 1 i)))).1.snd = 3 / 2 := by
    simp only [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact nnreal_mul_three_div_two_mul n (by omega)
  rw [hsum] at hsnd
  have : (3 / 2 : ℝ) ≤ 1 := by exact_mod_cast hsnd
  linarith

/-- Erratum 1 (Type-I): `ivRangeFailF` fails `IsChoquetAggregation` because its output on
`([1/2, 1/2], ..., [1/2, 1/2])` is `[0, 3/2] ∉ ivUnitK`. -/
theorem erratum1_iv_not_aggregation_I (n : ℕ) (hn : 3 ≤ n) :
    ¬ IsChoquetAggregation xuYagerOrder
      ⟨ivZero, ivZero_mem_ivUnitK⟩ ⟨ivOne, ivOne_mem_ivUnitK⟩ (by omega : 0 < n)
      (fun x _ b₁ b₂ ↦ ivRangeFailF n hn x (subUnit b₁ b₂)) := by
  intro hag
  have hrc := choquetRangeClosed_iff.mp (isChoquetAggregation_iff.mp hag).2
  exact erratum1_iv_eval_mid n hn (hrc (fun _ ↦ erratum1Mid) (erratum1Cap n (by omega)) 1
    (isAdmissiblePerm_iff.mpr fun _ _ _ ↦ xuYagerOrder.le_refl _))

/-- Erratum 1 (Type-II): `ivRangeFailF` likewise fails `IsChoquetAggregation` as a Type-II
operator (Corollary 4.12). -/
theorem erratum1_iv_not_aggregation_II (n : ℕ) (hn : 3 ≤ n) :
    ¬ IsChoquetAggregation xuYagerOrder
      ⟨ivZero, ivZero_mem_ivUnitK⟩ ⟨ivOne, ivOne_mem_ivUnitK⟩ (by omega : 0 < n)
      (fun x₁ _ _ _ ↦ ivRangeFailF n hn x₁ 0) := by
  intro hag
  have hrc := choquetRangeClosed_iff.mp (isChoquetAggregation_iff.mp hag).2
  exact erratum1_iv_eval_mid n hn (hrc (fun _ ↦ erratum1Mid) (erratum1Cap n (by omega)) 1
    (isAdmissiblePerm_iff.mpr fun _ _ _ ↦ xuYagerOrder.le_refl _))

/-- Constant-in-weight vector operator `F((0, 0), a) = (0, 0)`, `F((1, 1), a) = (1/n, 1/n)`, and
`F(x, a) = (0, 3/(2n))` for `x ∈ vvUnitK 2 \ {(0, 0), (1, 1)}`. -/
noncomputable def vvRangeFailF (n : ℕ) (hn : 3 ≤ n) (x : vvUnitK 2) (_ : unitInterval) :
    vvUnitK 2 :=
  if x.1 = vvZero 2 then ⟨vvZero 2, vvZero_mem_vvUnitK 2⟩
  else if x.1 = vvOne 2 then
    ⟨fun _ ↦ 1 / (n : NNReal), mem_vvUnitK_iff.mpr fun _ ↦
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n)) zero_le⟩
  else
    ⟨fun i ↦ if i = 0 then 0 else 3 / (2 * (n : NNReal)), mem_vvUnitK_iff.mpr fun i ↦ by
      fin_cases i
      · simp
      · exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 3 ≤ 2 * n)) zero_le⟩

private lemma vvOne_ne_vvZero : vvOne 2 ≠ vvZero 2 := by
  intro h; have := congrFun h 0; simp at this

/-- Erratum 1 (repaired Corollary 4.11): for every `3 ≤ n`, `vvRangeFailF` satisfies
`IsChoquetMonoBoundary` (and hence all conditions of the repaired `≤_a`-monotone Corollary 4.11)
on `vvUnitK 2` with `lexOrderVec 2`, yet fails `IsChoquetAggregation` because its output on
`((1/2, 1/2), ..., (1/2, 1/2))` is `(0, 3/2) ∉ vvUnitK 2`. -/
theorem erratum1_vv_repaired_cor411_counterexample (n : ℕ) (hn : 3 ≤ n) :
    IsChoquetMonoBoundary (lexOrderVec 2)
      ⟨vvZero 2, vvZero_mem_vvUnitK 2⟩ ⟨vvOne 2, vvOne_mem_vvUnitK 2⟩ (by omega : 0 < n)
      (fun x _ b₁ b₂ ↦ vvRangeFailF n hn x (subUnit b₁ b₂)) ∧
    ¬ IsChoquetAggregation (lexOrderVec 2)
      ⟨vvZero 2, vvZero_mem_vvUnitK 2⟩ ⟨vvOne 2, vvOne_mem_vvUnitK 2⟩ (by omega : 0 < n)
      (fun x _ b₁ b₂ ↦ vvRangeFailF n hn x (subUnit b₁ b₂)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  constructor
  · rw [isChoquetMonoBoundary_I_sub_iff (isBoundedSubset_vvUnitK 2)
      (isAdmissibleOrder_lexOrderVec 2) (isStrictOrderCompatAdd_lexOrderVec 2)
      (by ext i; simp [vvZero_apply]) hn]
    refine ⟨fun _ _ _ ↦ rfl, fun b ↦ ?_, fun _ ↦ by simp [vvRangeFailF], fun _ _ ↦ ?_⟩
    · refine isNonDecreasingOn_three_tier (isBoundedSubset_vvUnitK 2)
        (isAdmissibleOrder_lexOrderVec 2) (vvZero 2)
        (fun i ↦ if i = 0 then 0 else 3 / (2 * (n : NNReal))) (fun _ ↦ 1 / (n : NNReal))
        (fun x hx ↦ by simp only [vvRangeFailF, hx, ↓reduceIte])
        (fun x hx ↦ by simp only [vvRangeFailF, hx, vvOne_ne_vvZero, ↓reduceIte])
        (fun x hx0 hx1 ↦ by simp only [vvRangeFailF, hx0, hx1, ↓reduceIte]) ?_ ?_
      · exact lexOrderVec_le_iff.mpr (Or.inr ⟨1, fun k hk ↦ by
          fin_cases k
          · simp [vvZero_apply]
          · exact absurd hk (lt_irrefl _),
          NNReal.coe_lt_coe.mp (by
            simp only [vvZero_apply, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte]
            change (0 : ℝ) < 3 / (2 * (n : ℝ)); positivity)⟩)
      · exact lexOrderVec_le_iff.mpr (Or.inr ⟨0, fun k hk ↦ absurd hk (Fin.not_lt_zero k),
          NNReal.coe_lt_coe.mp (by
            simp only [↓reduceIte]
            change (0 : ℝ) < 1 / (n : ℝ); positivity)⟩)
    · rw [finSum_eq_sum]
      funext j
      simp only [vvRangeFailF, vvOne_ne_vvZero, ↓reduceIte, Finset.sum_apply, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, vvOne_apply]
      exact mul_one_div_cancel (by exact_mod_cast (by omega : n ≠ 0))
  · intro hag
    let midV : vvUnitK 2 :=
      ⟨fun _ ↦ (1 / 2 : NNReal), mem_vvUnitK_iff.mpr fun _ ↦ NNReal.coe_le_coe.mp (by norm_num)⟩
    have hne0 : midV.1 ≠ vvZero 2 := by
      intro h; have := congrArg NNReal.toReal (congrFun h 0); norm_num [midV] at this
    have hne1 : midV.1 ≠ vvOne 2 := by
      intro h; have := congrArg NNReal.toReal (congrFun h 0); norm_num [midV] at this
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hrc := choquetRangeClosed_iff.mp (isChoquetAggregation_iff.mp hag).2
    have hmem := hrc (fun _ ↦ midV) (erratum1Cap n (by omega)) 1
      (isAdmissiblePerm_iff.mpr fun _ _ _ ↦ (lexOrderVec 2).le_refl _)
    have h1 := mem_vvUnitK_iff.mp hmem 1
    rw [choquetOp_def, finSum_eq_sum, Finset.sum_apply] at h1
    simp only [vvRangeFailF, hne0, hne1, h10, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, nnreal_mul_three_div_two_mul n (by omega)] at h1
    have : (3 / 2 : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith

/-- Star-shaped bounded subset `K_star ⊆ [0, 1]^2` consisting of the diagonal and the two axes. -/
def starVecK : Set (Fin 2 → NNReal) :=
  {x ∈ vvUnitK 2 | x 0 = x 1 ∨ x 0 = 0 ∨ x 1 = 0}

/-- `starVecK` is bounded with endpoints `vvZero 2` and `vvOne 2`. -/
lemma starVecK_bounded :
    IsBoundedSubset (inferInstance : PartialOrder (Fin 2 → NNReal))
      starVecK (vvZero 2) (vvOne 2) :=
  isBoundedSubset_iff.mpr
    ⟨⟨vvZero_mem_vvUnitK 2, Or.inl (by simp)⟩, ⟨vvOne_mem_vvUnitK 2, Or.inl (by simp)⟩,
      fun _ hx ↦ ⟨fun i ↦ by rw [vvZero_apply]; exact zero_le,
        fun i ↦ by rw [vvOne_apply]; exact mem_vvUnitK_iff.mp hx.1 i⟩⟩

/-- Scaling by any `c ∈ [0, 1]` preserves `starVecK`. -/
lemma vvMul_mem_starVecK (c : unitInterval) (x : starVecK) :
    vvMul (unitInterval.toNNReal c) x.1 ∈ starVecK := by
  refine ⟨vvMul_mem_vvUnitK (unitInterval.toNNReal_le_one c) x.2.1, ?_⟩
  rcases x.2.2 with heq | h0 | h1
  · exact Or.inl (by simp [vvMul_apply, heq])
  · exact Or.inr (Or.inl (by simp [vvMul_apply, h0]))
  · exact Or.inr (Or.inr (by simp [vvMul_apply, h1]))

private def starE1 : starVecK :=
  ⟨fun i ↦ if i = 0 then 0 else 1,
    ⟨mem_vvUnitK_iff.mpr fun i ↦ by fin_cases i <;> simp, Or.inr (Or.inl rfl)⟩⟩

private def starE0 : starVecK :=
  ⟨fun i ↦ if i = 0 then 1 else 0,
    ⟨mem_vvUnitK_iff.mpr fun i ↦ by fin_cases i <;> simp, Or.inr (Or.inr rfl)⟩⟩

private lemma not_mem_starVecK_of_coe {x : Fin 2 → NNReal} (h01 : (x 0 : ℝ) ≠ (x 1 : ℝ))
    (h0 : (x 0 : ℝ) ≠ 0) (h1 : (x 1 : ℝ) ≠ 0) : x ∉ starVecK := by
  intro hx
  rcases hx.2 with heq | hz0 | hz1
  · exact h01 (congrArg NNReal.toReal heq)
  · exact h0 (congrArg NNReal.toReal hz0)
  · exact h1 (congrArg NNReal.toReal hz1)

/-- Erratum 1 (Corollary 4.5): on the star-shaped subset `starVecK ⊆ [0, 1]^2` with
`lexOrderVec 2` and `vvMul`, all hypotheses and condition `(rdes:1)` of Corollary 4.5 hold for
`δ = realAbsDissim`, yet `IsChoquetAggregation` fails because `(1/3, 2/3) ∉ starVecK`. -/
theorem erratum1_cor45_star_counterexample :
    IsChoquetMonoBoundary (lexOrderVec 2)
      ⟨vvZero 2, starVecK_bounded.zero_mem⟩ ⟨vvOne 2, starVecK_bounded.one_mem⟩
      (by decide : 0 < 3)
      (fun x _ b₁ b₂ ↦ ⟨vvMul (unitInterval.toNNReal (realAbsDissim b₁ b₂)) x.1,
        vvMul_mem_starVecK (realAbsDissim b₁ b₂) x⟩) ∧
    ¬ IsChoquetAggregation (lexOrderVec 2)
      ⟨vvZero 2, starVecK_bounded.zero_mem⟩ ⟨vvOne 2, starVecK_bounded.one_mem⟩
      (by decide : 0 < 3)
      (fun x _ b₁ b₂ ↦ ⟨vvMul (unitInterval.toNNReal (realAbsDissim b₁ b₂)) x.1,
        vvMul_mem_starVecK (realAbsDissim b₁ b₂) x⟩) := by
  have hmb : IsChoquetMonoBoundary (lexOrderVec 2)
      ⟨vvZero 2, starVecK_bounded.zero_mem⟩ ⟨vvOne 2, starVecK_bounded.one_mem⟩
      (by decide : 0 < 3)
      (fun x _ b₁ b₂ ↦ ⟨vvMul (unitInterval.toNNReal (realAbsDissim b₁ b₂)) x.1,
        vvMul_mem_starVecK (realAbsDissim b₁ b₂) x⟩) := by
    rw [isChoquetMonoBoundary_I_dissim_iff starVecK_bounded
      (isAdmissibleOrder_lexOrderVec 2) (isStrictOrderCompatAdd_lexOrderVec 2)
      (by decide : 3 ≤ 3) (fun c (x : starVecK) ↦ vvMul c x.1) vvMul_mem_starVecK
      (isMulOp_iff.mpr ⟨fun x ↦ one_vvMul x.1, fun c ↦ vvMul_vvZero _⟩)
      (isMulRightDistrib_iff.mpr fun c₁ c₂ x ↦ add_vvMul _ _ x.1)
      (hasMulCancel_iff.mpr fun c₁ c₂ h ↦ Subtype.ext (by
        have hnn := vvMul_cancel_one (by decide : 0 < 2) h
        simpa [unitInterval.coe_toNNReal] using congrArg NNReal.toReal hnn))
      (isOrderCompatMul_iff.mpr fun c x y hxy ↦ lexOrderVec_compat_vvMul 2 _ x.1 y.1 hxy)
      realAbsDissim isDissimilarityFun_realAbsDissim]
    exact realDissimDiffCond_realAbsDissim
  refine ⟨hmb, fun hag ↦ ?_⟩
  have hrc := choquetRangeClosed_iff.mp (isChoquetAggregation_iff.mp hag).2
  let X : Fin 3 → starVecK := fun i ↦ if i = 0 then starE1 else starE0
  have hadmX : IsAdmissiblePerm (lexOrderVec 2) X 1 := by
    refine isAdmissiblePerm_iff.mpr fun i j hij ↦ ?_
    have hlt : (lexOrderVec 2).le starE1.1 starE0.1 := lexOrderVec_le_iff.mpr
      (Or.inr ⟨0, fun k hk ↦ absurd hk (Fin.not_lt_zero k), by simp [starE1, starE0]⟩)
    have hle : i.val ≤ j.val := hij
    dsimp only [Equiv.Perm.one_apply, X]
    split_ifs
    all_goals first | exact (lexOrderVec 2).le_refl _ | exact hlt | omega
  let third : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let ch : Fin 3 → unitInterval := fun i ↦ if i.val = 0 then 1 else if i.val = 1 then third else 0
  have hanti : Antitone ch := by
    intro i j hij; have : i.val ≤ j.val := hij; dsimp only [ch]; split_ifs
    all_goals
      first | exact le_rfl | exact unitInterval.le_one _ | exact unitInterval.nonneg' | omega
  let μ : Capacity 3 := capacityOfChain (by decide : 0 < 3) ch rfl hanti
  have hmem := hrc X μ 1 hadmX
  have hup1 : μ (upperSet 1 (1 : Fin 3)) = third := capacityOfChain_upperSet_id _ ch rfl hanti 1
  have hup2 : μ (upperSet 1 (2 : Fin 3)) = 0 := capacityOfChain_upperSet_id _ ch rfl hanti 2
  have h0 : (unitInterval.toNNReal (realAbsDissim 1 third) : ℝ) = 2 / 3 := by
    rw [unitInterval.coe_toNNReal, realAbsDissim_coe]; norm_num [third]
  have h1 : (unitInterval.toNNReal (realAbsDissim third 0) : ℝ) = 1 / 3 := by
    rw [unitInterval.coe_toNNReal, realAbsDissim_coe]; norm_num [third]
  have h2 : (unitInterval.toNNReal (realAbsDissim 0 0) : ℝ) = 0 := by
    rw [unitInterval.coe_toNNReal, realAbsDissim_coe]; norm_num
  have hcoord0 : ((choquetOp ⟨vvZero 2, starVecK_bounded.zero_mem⟩ (by decide : 0 < 3)
      (fun x _ b₁ b₂ ↦ ⟨vvMul (unitInterval.toNNReal (realAbsDissim b₁ b₂)) x.1,
        vvMul_mem_starVecK (realAbsDissim b₁ b₂) x⟩) X μ 1 0 : NNReal) : ℝ) = 1 / 3 := by
    rw [choquetOp_three]
    simp only [Equiv.Perm.one_apply, hup1, hup2, X, starE0, starE1, Pi.add_apply, vvMul_apply,
      NNReal.coe_add, NNReal.coe_mul, h0, h1, h2]
    norm_num
  have hcoord1 : ((choquetOp ⟨vvZero 2, starVecK_bounded.zero_mem⟩ (by decide : 0 < 3)
      (fun x _ b₁ b₂ ↦ ⟨vvMul (unitInterval.toNNReal (realAbsDissim b₁ b₂)) x.1,
        vvMul_mem_starVecK (realAbsDissim b₁ b₂) x⟩) X μ 1 1 : NNReal) : ℝ) = 2 / 3 := by
    rw [choquetOp_three]
    simp only [Equiv.Perm.one_apply, hup1, hup2, X, starE0, starE1, Pi.add_apply, vvMul_apply,
      NNReal.coe_add, NNReal.coe_mul, h0, h1, h2]
    norm_num
  exact not_mem_starVecK_of_coe (by rw [hcoord0, hcoord1]; norm_num)
    (by rw [hcoord0]; norm_num) (by rw [hcoord1]; norm_num) hmem

private noncomputable def starStratum (x : starVecK) : Fin 3 :=
  if x.1 = vvZero 2 then 0 else if x.1 0 = 0 then 1 else 2

private lemma starStratum_mono {x y : starVecK} (hxy : (lexOrderVec 2).le x.1 y.1) :
    starStratum x ≤ starStratum y := by
  by_cases hx0 : x.1 = vvZero 2
  · simp [starStratum, hx0]
  · have hy0 : y.1 ≠ vvZero 2 := by
      intro hy
      exact hx0 ((lexOrderVec 2).le_antisymm _ _ (hy ▸ hxy)
        (starVecK_bounded.le_admissible (isAdmissibleOrder_lexOrderVec 2) x.2).1)
    by_cases hx00 : x.1 0 = 0
    · simp only [starStratum, hx0, hx00, hy0, ↓reduceIte]
      split_ifs <;> decide
    · have hy00 : y.1 0 ≠ 0 := by
        intro hy'
        have hxle : x.1 0 ≤ y.1 0 := by
          rcases lexOrderVec_le_iff.mp hxy with heq | ⟨k, hprev, hlt⟩
          · exact le_of_eq (congrFun heq 0)
          · fin_cases k
            · exact le_of_lt hlt
            · exact le_of_eq (hprev 0 (by decide))
        exact hx00 (le_antisymm (hy' ▸ hxle) zero_le)
      simp [starStratum, hx0, hx00, hy0, hy00]

private def stratumDissimVal : Fin 3 → Fin 3 → starVecK
  | 0, 1 | 1, 0 => starE1
  | 1, 2 | 2, 1 => starE0
  | 0, 2 | 2, 0 => ⟨vvOne 2, starVecK_bounded.one_mem⟩
  | _, _ => ⟨vvZero 2, starVecK_bounded.zero_mem⟩

/-- Three-stratum dissimilarity function on `starVecK` w.r.t. `lexOrderVec 2`:
`d(0, 1) = (0, 1)`, `d(1, 2) = (1, 0)`, `d(0, 2) = (1, 1)`, and `0` on identical strata. -/
noncomputable def starStratumDissim (x y : starVecK) : starVecK :=
  stratumDissimVal (starStratum x) (starStratum y)

private lemma condC1_lexOrderVec_starVecK :
    CondC1 (lexOrderVec 2) (K := starVecK) (fun c x ↦ vvMul c x.1) := by
  rw [condC1_iff]
  intro b₁ b₂ hb u₁ u₂ v₁ v₂ hu _ heq _
  set c₁ : NNReal := unitInterval.toNNReal b₁
  set c₂ : NNReal := unitInterval.toNNReal b₂
  have hc : (c₂ : ℝ) ≤ (c₁ : ℝ) := by
    rw [unitInterval.coe_toNNReal, unitInterval.coe_toNNReal]
    exact Subtype.coe_le_coe.mpr hb
  have hdiff : ∀ i : Fin 2,
      ((vvMul c₁ u₂.1 + vvMul c₂ v₁.1) i : ℝ) - ((vvMul c₁ u₁.1 + vvMul c₂ v₂.1) i : ℝ) =
        ((c₁ : ℝ) - (c₂ : ℝ)) * ((u₂.1 i : ℝ) - (u₁.1 i : ℝ)) := by
    intro i
    have hi : (u₁.1 i : ℝ) + (v₂.1 i : ℝ) = (u₂.1 i : ℝ) + (v₁.1 i : ℝ) := by
      have := congrArg NNReal.toReal (congrFun heq i)
      simpa [Pi.add_apply] using this
    simp only [Pi.add_apply, vvMul_apply, NNReal.coe_add, NNReal.coe_mul]
    have hv1 : (v₁.1 i : ℝ) = (u₁.1 i : ℝ) + (v₂.1 i : ℝ) - (u₂.1 i : ℝ) := by linarith
    rw [hv1]; ring
  rcases eq_or_lt_of_le hc with hceq | hclt
  · apply lexOrderVec_le_iff.mpr; left
    ext i
    have hd := hdiff i; rw [hceq, sub_self, zero_mul] at hd; linarith
  · rcases lexOrderVec_le_iff.mp hu with hueq | ⟨k, hprev, hlt⟩
    · apply lexOrderVec_le_iff.mpr; left
      ext i
      have hd := hdiff i; rw [hueq, sub_self, mul_zero] at hd; rw [hueq]; linarith
    · apply lexOrderVec_le_iff.mpr; right
      refine ⟨k, fun j hj ↦ NNReal.coe_injective ?_, NNReal.coe_lt_coe.mp ?_⟩
      · have hd := hdiff j; rw [hprev j hj, sub_self, mul_zero] at hd; linarith
      · have hd := hdiff k
        have hpos : 0 < ((c₁ : ℝ) - (c₂ : ℝ)) * ((u₂.1 k : ℝ) - (u₁.1 k : ℝ)) :=
          mul_pos (sub_pos.mpr hclt) (sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt))
        linarith

/-- Erratum 1 (Corollary 4.13): on the star-shaped bounded subset `starVecK ⊆ [0, 1]^2` with
`lexOrderVec 2` and `vvMul`, `starStratumDissim` satisfies `IsDissimilarityFun`, `DissimAddCond`,
`IsMulLeftDistrib`, `CondC1`, and `IsChoquetMonoBoundary` for `n = 3`, yet fails
`IsChoquetAggregation` because `C^II(((0, 1), (1, 1), (1, 1)), μ) = (1/2, 1) ∉ starVecK`. -/
theorem erratum1_cor413_star_counterexample :
    IsDissimilarityFun (lexOrderVec 2)
      ⟨vvZero 2, starVecK_bounded.zero_mem⟩ ⟨vvOne 2, starVecK_bounded.one_mem⟩
      starStratumDissim ∧
    DissimAddCond (lexOrderVec 2) ⟨vvZero 2, starVecK_bounded.zero_mem⟩ starStratumDissim ∧
    IsMulLeftDistrib (K := starVecK) (fun c x ↦ vvMul c x.1) ∧
    CondC1 (lexOrderVec 2) (K := starVecK) (fun c x ↦ vvMul c x.1) ∧
    IsChoquetMonoBoundary (lexOrderVec 2)
      ⟨vvZero 2, starVecK_bounded.zero_mem⟩ ⟨vvOne 2, starVecK_bounded.one_mem⟩
      (by decide : 0 < 3)
      (fun x₁ x₂ b₁ _ ↦ ⟨vvMul (unitInterval.toNNReal b₁) (starStratumDissim x₁ x₂).1,
        vvMul_mem_starVecK b₁ (starStratumDissim x₁ x₂)⟩) ∧
    ¬ IsChoquetAggregation (lexOrderVec 2)
      ⟨vvZero 2, starVecK_bounded.zero_mem⟩ ⟨vvOne 2, starVecK_bounded.one_mem⟩
      (by decide : 0 < 3)
      (fun x₁ x₂ b₁ _ ↦ ⟨vvMul (unitInterval.toNNReal b₁) (starStratumDissim x₁ x₂).1,
        vvMul_mem_starVecK b₁ (starStratumDissim x₁ x₂)⟩) := by
  have hz_e1 : (lexOrderVec 2).le (vvZero 2) starE1.1 :=
    (starVecK_bounded.le_admissible (isAdmissibleOrder_lexOrderVec 2) starE1.2).1
  have hz_e0 : (lexOrderVec 2).le (vvZero 2) starE0.1 :=
    (starVecK_bounded.le_admissible (isAdmissibleOrder_lexOrderVec 2) starE0.2).1
  have hz_1 : (lexOrderVec 2).le (vvZero 2) (vvOne 2) :=
    (starVecK_bounded.le_admissible (isAdmissibleOrder_lexOrderVec 2) starVecK_bounded.one_mem).1
  have he1_1 : (lexOrderVec 2).le starE1.1 (vvOne 2) :=
    (starVecK_bounded.le_admissible (isAdmissibleOrder_lexOrderVec 2) starE1.2).2
  have he0_1 : (lexOrderVec 2).le starE0.1 (vvOne 2) :=
    (starVecK_bounded.le_admissible (isAdmissibleOrder_lexOrderVec 2) starE0.2).2
  have hst0 : starStratum ⟨vvZero 2, starVecK_bounded.zero_mem⟩ = 0 := by simp [starStratum]
  have hst1 : starStratum ⟨vvOne 2, starVecK_bounded.one_mem⟩ = 2 := by
    simp [starStratum, vvOne_ne_vvZero]
  have hdis : IsDissimilarityFun (lexOrderVec 2)
      ⟨vvZero 2, starVecK_bounded.zero_mem⟩ ⟨vvOne 2, starVecK_bounded.one_mem⟩
      starStratumDissim := by
    refine isDissimilarityFun_iff.mpr ⟨fun x y ↦ ?_, ?_, fun x ↦ ?_, fun x y z hxy hyz ↦ ?_⟩
    · dsimp only [starStratumDissim]
      generalize starStratum x = a; generalize starStratum y = b
      fin_cases a <;> fin_cases b <;> rfl
    · simp [starStratumDissim, hst0, hst1, stratumDissimVal]
    · dsimp only [starStratumDissim]
      generalize starStratum x = a; fin_cases a <;> rfl
    · have hab := starStratum_mono hxy
      have hbc := starStratum_mono hyz
      dsimp only [starStratumDissim]
      generalize starStratum x = a at hab ⊢
      generalize starStratum y = b at hab hbc ⊢
      generalize starStratum z = c at hbc ⊢
      fin_cases a <;> fin_cases b <;> fin_cases c
      all_goals
        first
        | exact absurd hab (by decide)
        | exact absurd hbc (by decide)
        | exact ⟨(lexOrderVec 2).le_refl _, (lexOrderVec 2).le_refl _⟩
        | exact ⟨hz_e1, (lexOrderVec 2).le_refl _⟩
        | exact ⟨hz_1, (lexOrderVec 2).le_refl _⟩
        | exact ⟨(lexOrderVec 2).le_refl _, hz_e1⟩
        | exact ⟨he1_1, he0_1⟩
        | exact ⟨(lexOrderVec 2).le_refl _, hz_1⟩
        | exact ⟨hz_e0, (lexOrderVec 2).le_refl _⟩
        | exact ⟨(lexOrderVec 2).le_refl _, hz_e0⟩
  have hadd : DissimAddCond (lexOrderVec 2) ⟨vvZero 2, starVecK_bounded.zero_mem⟩
      starStratumDissim := by
    refine dissimAddCond_iff.mpr fun x₁ x₂ hle ↦ ?_
    have hab := starStratum_mono hle
    dsimp only [starStratumDissim]
    rw [hst0]
    generalize starStratum x₁ = a at hab ⊢
    generalize starStratum x₂ = b at hab ⊢
    fin_cases a <;> fin_cases b
    all_goals
      first
      | exact absurd hab (by decide)
      | (ext i; fin_cases i <;> simp [stratumDissimVal, starE1, starE0])
  have hldist : IsMulLeftDistrib (K := starVecK) (fun c x ↦ vvMul c x.1) :=
    isMulLeftDistrib_iff.mpr fun _ x z _ ↦ vvMul_add _ x.1 z.1
  have hc1 := condC1_lexOrderVec_starVecK
  have hmb : IsChoquetMonoBoundary (lexOrderVec 2)
      ⟨vvZero 2, starVecK_bounded.zero_mem⟩ ⟨vvOne 2, starVecK_bounded.one_mem⟩
      (by decide : 0 < 3)
      (fun x₁ x₂ b₁ _ ↦ ⟨vvMul (unitInterval.toNNReal b₁) (starStratumDissim x₁ x₂).1,
        vvMul_mem_starVecK b₁ (starStratumDissim x₁ x₂)⟩) :=
    (isChoquetMonoBoundary_II_dissim_iff starVecK_bounded (isAdmissibleOrder_lexOrderVec 2)
      (isStrictOrderCompatAdd_lexOrderVec 2) (fun x ↦ by ext i; simp [vvZero_apply])
      (by decide : 3 ≤ 3) (fun c (x : starVecK) ↦ vvMul c x.1) vvMul_mem_starVecK
      (isMulOp_iff.mpr ⟨fun x ↦ one_vvMul x.1, fun c ↦ vvMul_vvZero _⟩) hldist
      (isOrderCompatMul_iff.mpr fun c x y hxy ↦ lexOrderVec_compat_vvMul 2 _ x.1 y.1 hxy)
      hc1 starStratumDissim hdis).mpr hadd
  refine ⟨hdis, hadd, hldist, hc1, hmb, fun hag ↦ ?_⟩
  have hrc := choquetRangeClosed_iff.mp (isChoquetAggregation_iff.mp hag).2
  let oK : starVecK := ⟨vvOne 2, starVecK_bounded.one_mem⟩
  let X : Fin 3 → starVecK := fun i ↦ if i = 0 then starE1 else oK
  have hadmX : IsAdmissiblePerm (lexOrderVec 2) X 1 := by
    refine isAdmissiblePerm_iff.mpr fun i j hij ↦ ?_
    have hle : i.val ≤ j.val := hij
    dsimp only [Equiv.Perm.one_apply, X]
    split_ifs
    all_goals first | exact (lexOrderVec 2).le_refl _ | exact he1_1 | omega
  let ch : Fin 3 → unitInterval :=
    fun i ↦ if i.val = 0 then 1 else if i.val = 1 then halfUnit else 0
  have hanti : Antitone ch := by
    intro i j hij; have : i.val ≤ j.val := hij; dsimp only [ch]; split_ifs
    all_goals
      first | exact le_rfl | exact unitInterval.le_one _ | exact unitInterval.nonneg' | omega
  let μ : Capacity 3 := capacityOfChain (by decide : 0 < 3) ch rfl hanti
  have hmem := hrc X μ 1 hadmX
  have hup1 : μ (upperSet 1 (1 : Fin 3)) = halfUnit := capacityOfChain_upperSet_id _ ch rfl hanti 1
  have hup2 : μ (upperSet 1 (2 : Fin 3)) = 0 := capacityOfChain_upperSet_id _ ch rfl hanti 2
  have hstE1 : starStratum starE1 = 1 := by
    have hne : starE1.1 ≠ vvZero 2 := by intro h; have := congrFun h 1; simp [starE1] at this
    have h0 : starE1.1 0 = 0 := rfl
    simp only [starStratum, hne, h0, ↓reduceIte]
  have hd0 : starStratumDissim starE1 ⟨vvZero 2, starVecK_bounded.zero_mem⟩ = starE1 := by
    simp [starStratumDissim, hstE1, hst0, stratumDissimVal]
  have hd1 : starStratumDissim oK starE1 = starE0 := by
    simp [starStratumDissim, oK, hst1, hstE1, stratumDissimVal]
  have hd2 : starStratumDissim oK oK = ⟨vvZero 2, starVecK_bounded.zero_mem⟩ := by
    simp [starStratumDissim, oK, hst1, stratumDissimVal]
  have hX0 : X 0 = starE1 := rfl
  have hX1 : X 1 = oK := rfl
  have hX2 : X 2 = oK := rfl
  have hchoq : choquetOp ⟨vvZero 2, starVecK_bounded.zero_mem⟩ (by decide : 0 < 3)
      (fun x₁ x₂ b₁ _ ↦ ⟨vvMul (unitInterval.toNNReal b₁) (starStratumDissim x₁ x₂).1,
        vvMul_mem_starVecK b₁ (starStratumDissim x₁ x₂)⟩) X μ 1 =
      vvMul (unitInterval.toNNReal 1) starE1.1 + vvMul (unitInterval.toNNReal halfUnit) starE0.1 +
        vvMul (unitInterval.toNNReal 0) (vvZero 2) := by
    rw [choquetOp_three]
    simp only [Equiv.Perm.one_apply, hup1, hup2, hX0, hX1, hX2, hd0, hd1, hd2]
  have hcoord0 : ((choquetOp ⟨vvZero 2, starVecK_bounded.zero_mem⟩ (by decide : 0 < 3)
      (fun x₁ x₂ b₁ _ ↦ ⟨vvMul (unitInterval.toNNReal b₁) (starStratumDissim x₁ x₂).1,
        vvMul_mem_starVecK b₁ (starStratumDissim x₁ x₂)⟩) X μ 1 0 : NNReal) : ℝ) = 1 / 2 := by
    rw [hchoq]
    simp only [Pi.add_apply, vvMul_apply, starE0, starE1, vvZero_apply, NNReal.coe_add,
      NNReal.coe_mul, unitInterval.coe_toNNReal, halfUnit_coe]
    norm_num
  have hcoord1 : ((choquetOp ⟨vvZero 2, starVecK_bounded.zero_mem⟩ (by decide : 0 < 3)
      (fun x₁ x₂ b₁ _ ↦ ⟨vvMul (unitInterval.toNNReal b₁) (starStratumDissim x₁ x₂).1,
        vvMul_mem_starVecK b₁ (starStratumDissim x₁ x₂)⟩) X μ 1 1 : NNReal) : ℝ) = 1 := by
    rw [hchoq]
    simp only [Pi.add_apply, vvMul_apply, starE0, starE1, vvZero_apply, NNReal.coe_add,
      NNReal.coe_mul, unitInterval.coe_toNNReal, halfUnit_coe]
    norm_num
  exact not_mem_starVecK_of_coe (by rw [hcoord0, hcoord1]; norm_num)
    (by rw [hcoord0]; norm_num) (by rw [hcoord1]; norm_num) hmem

end Erratum1

section Erratum2

/-- `ℝ≥0` equipped with the shifted associative commutative addition `a ⊕ b = a + b + 1/10`,
illustrating that `0 ⊕ 0 ∈ K` does not imply `0 ⊕ 0 = 0` in Remark 4.2 and Corollary 4.9. -/
@[ext]
structure ShiftedNNReal where
  /-- Underlying nonnegative real value. -/
  val : NNReal

/-- Shifted addition `a ⊕ b = a + b + 1/10` on `ShiftedNNReal`. -/
noncomputable instance instAddCommSemigroupShiftedNNReal : AddCommSemigroup ShiftedNNReal where
  add a b := ⟨a.val + b.val + 1 / 10⟩
  add_assoc a b c := ShiftedNNReal.ext (NNReal.coe_injective (by
    change (a.val : ℝ) + b.val + 1 / 10 + c.val + 1 / 10 =
      (a.val : ℝ) + (b.val + c.val + 1 / 10) + 1 / 10; ring))
  add_comm a b := ShiftedNNReal.ext (NNReal.coe_injective (by
    change (a.val : ℝ) + b.val + 1 / 10 = (b.val : ℝ) + a.val + 1 / 10; ring))

/-- Linear order on `ShiftedNNReal` inherited from `ℝ≥0`. -/
noncomputable instance instLinearOrderShiftedNNReal : LinearOrder ShiftedNNReal :=
  LinearOrder.lift' ShiftedNNReal.val (fun _ _ h ↦ ShiftedNNReal.ext h)

/-- Unit interval `[0, 1]` inside `ShiftedNNReal`. -/
def shiftedUnitK : Set ShiftedNNReal := {x | x.val ≤ 1}

/-- `shiftedUnitK` is bounded with endpoints `⟨0⟩` and `⟨1⟩`. -/
lemma shiftedUnitK_bounded :
    IsBoundedSubset (inferInstance : LinearOrder ShiftedNNReal).toPartialOrder
      shiftedUnitK ⟨0⟩ ⟨1⟩ :=
  isBoundedSubset_iff.mpr ⟨by simp [shiftedUnitK], by simp [shiftedUnitK],
    fun _ hx ↦ ⟨(zero_le : (0 : NNReal) ≤ _), hx⟩⟩

/-- Strict order on `ShiftedNNReal` is compatible with shifted addition. -/
lemma shifted_strictCompat :
    IsStrictOrderCompatAdd (inferInstance : LinearOrder ShiftedNNReal).toPartialOrder :=
  isStrictOrderCompatAdd_iff.mpr fun a b v h ↦ by
    have h' : a.val < b.val := h
    change a.val + v.val + 1 / 10 < b.val + v.val + 1 / 10
    exact add_lt_add_left (add_lt_add_left h' v.val) (1 / 10 : NNReal)

/-- Operator `F(0, a) = 0`, `F(x, a) = 4/15` (`x > 0`) on `ShiftedNNReal`. -/
noncomputable def shiftedF (x : shiftedUnitK) (_ : unitInterval) : shiftedUnitK :=
  if x.1.val = 0 then ⟨⟨0⟩, by simp [shiftedUnitK]⟩
  else ⟨⟨4 / 15⟩, NNReal.coe_le_coe.mp (by norm_num)⟩

/-- Erratum 2 (Corollary 4.9): on `ShiftedNNReal` with `K = [0, 1]` and `n = 3`, `0 ⊕ 0 = 1/10 ∈ K`,
`<` is strictly compatible with `⊕`, and `shiftedF` satisfies all four conditions (a)–(d) of
Corollary 4.9 as well as `ChoquetRangeClosed`, yet `C^I((0, 0, 0), μ) = 1/5 ≠ 0` so it is not an
aggregation function. -/
theorem erratum2_cor49_shifted_counterexample :
    ((⟨0⟩ : ShiftedNNReal) + ⟨0⟩) ∈ shiftedUnitK ∧
    IsStrictOrderCompatAdd (inferInstance : LinearOrder ShiftedNNReal).toPartialOrder ∧
    (∀ (x : shiftedUnitK) (a b : unitInterval),
      (shiftedF x a).1 + (shiftedF x b).1 =
        (shiftedF x (midUnit a b)).1 + (shiftedF x (midUnit a b)).1) ∧
    (∀ b : unitInterval, IsNonDecreasingOn (inferInstance : LinearOrder ShiftedNNReal) Set.univ
      (fun x ↦ (shiftedF x b).1)) ∧
    (∀ b : unitInterval, (shiftedF ⟨⟨0⟩, shiftedUnitK_bounded.zero_mem⟩ b).1 = ⟨0⟩) ∧
    (∀ w : Fin 3 → unitInterval, (∑ i : Fin 3, (w i : ℝ)) = 1 →
      finSum (by decide : 0 < 3)
        (fun i ↦ (shiftedF ⟨⟨1⟩, shiftedUnitK_bounded.one_mem⟩ (w i)).1) = ⟨1⟩) ∧
    ChoquetRangeClosed (inferInstance : LinearOrder ShiftedNNReal)
      ⟨⟨0⟩, shiftedUnitK_bounded.zero_mem⟩ (by decide : 0 < 3)
      (fun x _ b₁ b₂ ↦ shiftedF x (subUnit b₁ b₂)) ∧
    ¬ IsChoquetAggregation (inferInstance : LinearOrder ShiftedNNReal)
      ⟨⟨0⟩, shiftedUnitK_bounded.zero_mem⟩ ⟨⟨1⟩, shiftedUnitK_bounded.one_mem⟩
      (by decide : 0 < 3) (fun x _ b₁ b₂ ↦ shiftedF x (subUnit b₁ b₂)) := by
  refine ⟨NNReal.coe_le_coe.mp (by
      change (((0 : NNReal) + 0 + 1 / 10 : NNReal) : ℝ) ≤ (1 : NNReal)
      push_cast; norm_num),
    shifted_strictCompat, fun _ _ _ ↦ rfl, ?_, fun _ ↦ by simp [shiftedF], ?_, ?_, ?_⟩
  · intro _
    refine isNonDecreasingOn_iff.mpr fun x₁ x₂ _ _ hle ↦ ?_
    by_cases h1 : x₁.1.val = 0
    · by_cases h2 : x₂.1.val = 0
      · simp [shiftedF, h1, h2]
      · simp only [shiftedF, h1, h2, ↓reduceIte]
        exact NNReal.coe_le_coe.mp (by change (0 : ℝ) ≤ (4 / 15 : NNReal); positivity)
    · have h2 : x₂.1.val ≠ 0 := by
        intro h0
        have hle' : x₁.1.val ≤ x₂.1.val := hle
        exact h1 (le_antisymm (h0 ▸ hle') zero_le)
      simp [shiftedF, h1, h2]
  · intro w _
    rw [finSum_three]
    apply ShiftedNNReal.ext
    apply NNReal.coe_injective
    have hval : ∀ i : Fin 3, (shiftedF ⟨⟨1⟩, shiftedUnitK_bounded.one_mem⟩ (w i)).1 = ⟨4 / 15⟩ :=
      fun _ ↦ by simp [shiftedF]
    simp only [hval]
    change (((4 / 15 : NNReal) + 4 / 15 + 1 / 10 + 4 / 15 + 1 / 10 : NNReal) : ℝ) = (1 : NNReal)
    push_cast; norm_num
  · refine choquetRangeClosed_iff.mpr fun X μ σ _ ↦ ?_
    have hle : ∀ (x : shiftedUnitK) (a : unitInterval), ((shiftedF x a).1.val : ℝ) ≤ 4 / 15 := by
      intro x a
      by_cases h : x.1.val = 0
      · simp only [shiftedF, h, ↓reduceIte]; change (0 : ℝ) ≤ 4 / 15; norm_num
      · simp only [shiftedF, h, ↓reduceIte]; change ((4 / 15 : NNReal) : ℝ) ≤ 4 / 15
        push_cast; exact le_rfl
    rw [choquetOp_three]
    apply NNReal.coe_le_coe.mp
    have h0 := hle (X (σ 0)) (subUnit 1 (μ (upperSet σ 1)))
    have h1 := hle (X (σ 1)) (subUnit (μ (upperSet σ 1)) (μ (upperSet σ 2)))
    have h2 := hle (X (σ 2)) (subUnit (μ (upperSet σ 2)) 0)
    change ((shiftedF (X (σ 0)) _).1.val : ℝ) + ((shiftedF (X (σ 1)) _).1.val : ℝ) + 1 / 10 +
      ((shiftedF (X (σ 2)) _).1.val : ℝ) + 1 / 10 ≤ 1
    linarith
  · intro hag
    have h0 := (isChoquetMonoBoundary_iff.mp (isChoquetAggregation_iff.mp hag).1).2.1
    have hspec := h0 (erratum1Cap 3 (by decide)) 1
    rw [choquetOp_three] at hspec
    have hv := congrArg (fun z : ShiftedNNReal ↦ (z.val : ℝ)) hspec
    have hz : ∀ a, (shiftedF ⟨⟨0⟩, shiftedUnitK_bounded.zero_mem⟩ a).1 = ⟨0⟩ := fun _ ↦ by
      simp [shiftedF]
    simp only [hz] at hv
    change (((0 : NNReal) + 0 + 1 / 10 + 0 + 1 / 10 : NNReal) : ℝ) = (0 : NNReal) at hv
    push_cast at hv; norm_num at hv

/-- Erratum 2 (Remark 4.2, `n = 2`): even on standard `ℝ≥0` (where `0 + 0 = 0`), for `n = 2`
condition (b) of Theorem 4.1 holds without `L(0, 0, b₁, b₂) = 0` for all `b₂ ≤ b₁`. -/
theorem erratum2_rem42_n2_counterexample :
    ∃ L : realUnitK → realUnitK → unitInterval → unitInterval → realUnitK,
      (∀ (b : Fin 2 → unitInterval), b 0 = 1 → Antitone b →
        finSum (by decide : 0 < 2)
          (fun i ↦ (L ⟨0, isBoundedSubset_realUnitK.zero_mem⟩
            ⟨0, isBoundedSubset_realUnitK.zero_mem⟩ (b i) (chainNext b i)).1) = 0) ∧
      ¬ ∀ b₁ b₂ : unitInterval, b₂ ≤ b₁ →
        (L ⟨0, isBoundedSubset_realUnitK.zero_mem⟩
          ⟨0, isBoundedSubset_realUnitK.zero_mem⟩ b₁ b₂).1 = 0 := by
  classical
  let L : realUnitK → realUnitK → unitInterval → unitInterval → realUnitK :=
    fun _ _ b₁ b₂ ↦
      if b₁ = 1 ∨ b₂ = 0 then ⟨0, isBoundedSubset_realUnitK.zero_mem⟩
      else ⟨1, isBoundedSubset_realUnitK.one_mem⟩
  refine ⟨L, ?_, ?_⟩
  · intro b hb0 _
    rw [finSum_two]
    have hcn1 : chainNext b (1 : Fin 2) = 0 := chainNext_last (k := 1) b
    simp [L, hb0, hcn1]
  · intro hall
    have h := hall halfUnit halfUnit le_rfl
    have hne1 : halfUnit ≠ (1 : unitInterval) := halfUnit_ne_one
    have hne0 : halfUnit ≠ (0 : unitInterval) := by
      intro h0; have := congrArg Subtype.val h0; norm_num [halfUnit_coe] at this
    simp [L, hne1, hne0] at h

end Erratum2

section Erratum3

/-- Real-valued operator `F(0, a) = 0`, `F(x, a) = 2/10 - a/10` (`0 < x < 1`),
`F(1, a) = 3/10 + a/10`, which yields a genuine 3-ary aggregation function with negative slope
`C(1/2) = -1/10 < 0`. -/
noncomputable def negSlopeF (x : realUnitK) (a : unitInterval) : realUnitK :=
  if x.1 = 0 then ⟨0, isBoundedSubset_realUnitK.zero_mem⟩
  else if x.1 = 1 then
    ⟨⟨3 / 10 + (a : ℝ) / 10, by have := a.2.1; linarith⟩,
      mem_realUnitK_iff.mpr (NNReal.coe_le_coe.mp (by
        change (3 / 10 + (a : ℝ) / 10 : ℝ) ≤ 1; have := a.2.2; linarith))⟩
  else
    ⟨⟨2 / 10 - (a : ℝ) / 10, by have := a.2.2; linarith⟩,
      mem_realUnitK_iff.mpr (NNReal.coe_le_coe.mp (by
        change (2 / 10 - (a : ℝ) / 10 : ℝ) ≤ 1; have := a.2.1; linarith))⟩

/-- Erratum 3(a): for `k = 1, n = 3`, `negSlopeF` defines a genuine 3-ary real-valued aggregation
function via `C^I`, yet admits no affine representation `a C(x) + D(x)` with
`C, D : [0, 1] → [0, 1]` (since `C(1/2) = -1/10 < 0`). -/
theorem erratum3_negative_slope_real :
    IsChoquetAggregation (inferInstance : LinearOrder NNReal)
      ⟨0, isBoundedSubset_realUnitK.zero_mem⟩ ⟨1, isBoundedSubset_realUnitK.one_mem⟩
      (by decide : 0 < 3) (fun x _ b₁ b₂ ↦ negSlopeF x (subUnit b₁ b₂)) ∧
    ¬ ∃ (C D : realUnitK → unitInterval), ∀ (x : realUnitK) (a : unitInterval),
      ((negSlopeF x a).1 : ℝ) = (a : ℝ) * (C x : ℝ) + (D x : ℝ) := by
  constructor
  · rw [isChoquetAggregation_I_sub_real_iff (by decide : 3 ≤ 3) negSlopeF]
    let C : realUnitK → ℝ := fun x ↦
      if x.1 = 0 then 0 else if x.1 = 1 then 1 / 10 else -1 / 10
    let D : realUnitK → ℝ := fun x ↦
      if x.1 = 0 then 0 else if x.1 = 1 then 3 / 10 else 2 / 10
    refine ⟨C, D, ?_, ?_, ?_, ?_, ?_⟩
    · intro x a
      by_cases h0 : x.1 = 0
      · simp [negSlopeF, C, D, h0]
      · by_cases h1 : x.1 = 1
        · simp only [negSlopeF, C, D, h1, one_ne_zero, ↓reduceIte]
          change (3 / 10 + (a : ℝ) / 10 : ℝ) = (a : ℝ) * (1 / 10) + 3 / 10; ring
        · simp only [negSlopeF, C, D, h0, h1, ↓reduceIte]
          change (2 / 10 - (a : ℝ) / 10 : ℝ) = (a : ℝ) * (-1 / 10) + 2 / 10; ring
    · intro x a
      have ha0 := a.2.1; have ha1 := a.2.2
      by_cases h0 : x.1 = 0
      · simp [C, D, h0]
      · by_cases h1 : x.1 = 1
        · simp only [C, D, h1, one_ne_zero, ↓reduceIte]; constructor <;> linarith
        · simp only [C, D, h0, h1, ↓reduceIte]; constructor <;> linarith
    · intro a
      have ha0 := a.2.1; have ha1 := a.2.2
      refine isNonDecreasingOn_iff.mpr fun x₁ x₂ _ _ hle ↦ ?_
      apply NNReal.coe_le_coe.mp
      by_cases h10 : x₁.1 = 0
      · by_cases h20 : x₂.1 = 0
        · simp [negSlopeF, h10, h20]
        · by_cases h21 : x₂.1 = 1
          · simp only [negSlopeF, h10, h21, one_ne_zero, ↓reduceIte]
            change (0 : ℝ) ≤ 3 / 10 + (a : ℝ) / 10; linarith
          · simp only [negSlopeF, h10, h20, h21, ↓reduceIte]
            change (0 : ℝ) ≤ 2 / 10 - (a : ℝ) / 10; linarith
      · by_cases h11 : x₁.1 = 1
        · have h21 : x₂.1 = 1 := le_antisymm (mem_realUnitK_iff.mp x₂.2) (h11 ▸ hle)
          simp [negSlopeF, h11, h21]
        · by_cases h20 : x₂.1 = 0
          · exact absurd (le_antisymm (h20 ▸ hle) zero_le) h10
          · by_cases h21 : x₂.1 = 1
            · simp only [negSlopeF, h10, h11, h21, one_ne_zero, ↓reduceIte]
              change 2 / 10 - (a : ℝ) / 10 ≤ 3 / 10 + (a : ℝ) / 10; linarith
            · simp [negSlopeF, h10, h11, h20, h21]
    · simp [C, D]
    · simp only [C, D, one_ne_zero, ↓reduceIte]; norm_num
  · rintro ⟨C, D, hrepr⟩
    let mid : realUnitK := ⟨1 / 2, mem_realUnitK_iff.mpr (NNReal.coe_le_coe.mp (by norm_num))⟩
    have h0 := hrepr mid 0
    have h1 := hrepr mid 1
    have hm0 : mid.1 ≠ 0 := by intro h; have := congrArg NNReal.toReal h; norm_num [mid] at this
    have hm1 : mid.1 ≠ 1 := by intro h; have := congrArg NNReal.toReal h; norm_num [mid] at this
    simp only [negSlopeF, hm0, hm1, ↓reduceIte, Set.Icc.coe_zero, Set.Icc.coe_one] at h0 h1
    have hC0 : (0 : ℝ) ≤ (C mid : ℝ) := (C mid).2.1
    change (2 / 10 - 0 / 10 : ℝ) = 0 * (C mid : ℝ) + (D mid : ℝ) at h0
    change (2 / 10 - 1 / 10 : ℝ) = 1 * (C mid : ℝ) + (D mid : ℝ) at h1
    linarith

/-- Erratum 3(b): the standard 3-ary IV Choquet integral w.r.t. the Xu-Yager order is a genuine
IV aggregation function, yet its lower-endpoint function `x ↦ (F x 1)^l` is not non-decreasing
w.r.t. `xuYagerOrder`. -/
theorem erratum3_iv_choquet_not_componentwise_mono :
    IsChoquetAggregation xuYagerOrder
      ⟨ivZero, ivZero_mem_ivUnitK⟩ ⟨ivOne, ivOne_mem_ivUnitK⟩ (by decide : 0 < 3)
      (fun x _ b₁ b₂ ↦ ⟨ivMul (unitInterval.toNNReal (realAbsDissim b₁ b₂)) x.1,
        ivMul_mem_ivUnitK (NNReal.coe_le_coe.mp (realAbsDissim b₁ b₂).2.2) x.2⟩) ∧
    ∃ x₁ x₂ : ivUnitK, xuYagerOrder.le x₁.1 x₂.1 ∧ x₂.1.fst < x₁.1.fst := by
  refine ⟨?_, ?_⟩
  · exact (isChoquetAggregation_I_dissim_alphaBeta_iff halfUnit 1 halfUnit_ne_one
      (by decide : 3 ≤ 3) realAbsDissim isDissimilarityFun_realAbsDissim).mpr
      realDissimDiffCond_realAbsDissim
  · let x₁ : ivUnitK := ⟨⟨(1 / 5, 2 / 5), NNReal.coe_le_coe.mp (by norm_num)⟩,
      mem_ivUnitK_iff.mpr (NNReal.coe_le_coe.mp (by norm_num))⟩
    let x₂ : ivUnitK := ⟨⟨(1 / 10, 7 / 10), NNReal.coe_le_coe.mp (by norm_num)⟩,
      mem_ivUnitK_iff.mpr (NNReal.coe_le_coe.mp (by norm_num))⟩
    refine ⟨x₁, x₂, ?_, NNReal.coe_lt_coe.mp (by change (1 / 10 : ℝ) < 1 / 5; norm_num)⟩
    rw [xuYagerOrder, alphaBetaOrder_le_iff]; left
    rw [kAlpha_apply, kAlpha_apply, halfUnit_coe]
    change (1 - 1 / 2) * (1 / 5 : ℝ) + 1 / 2 * (2 / 5 : ℝ) <
      (1 - 1 / 2) * (1 / 10 : ℝ) + 1 / 2 * (7 / 10 : ℝ)
    norm_num

/-- Erratum 3(b) (vector setting): the standard 3-ary VV Choquet integral w.r.t. `lexOrderVec 2`
is a genuine VV aggregation function, yet its second coordinate `x ↦ x 1` is not non-decreasing
w.r.t. `lexOrderVec 2`. -/
theorem erratum3_vv_choquet_not_componentwise_mono :
    IsChoquetAggregation (lexOrderVec 2)
      ⟨vvZero 2, vvZero_mem_vvUnitK 2⟩ ⟨vvOne 2, vvOne_mem_vvUnitK 2⟩ (by decide : 0 < 3)
      (fun x _ b₁ b₂ ↦ ⟨vvMul (unitInterval.toNNReal (realAbsDissim b₁ b₂)) x.1,
        vvMul_mem_vvUnitK (NNReal.coe_le_coe.mp (realAbsDissim b₁ b₂).2.2) x.2⟩) ∧
    ∃ x₁ x₂ : vvUnitK 2, (lexOrderVec 2).le x₁.1 x₂.1 ∧ x₂.1 1 < x₁.1 1 := by
  refine ⟨?_, ?_⟩
  · exact (isChoquetAggregation_I_dissim_lexVec_iff (by decide : 0 < 2)
      (by decide : 3 ≤ 3) realAbsDissim isDissimilarityFun_realAbsDissim).mpr
      realDissimDiffCond_realAbsDissim
  · let x₁ : vvUnitK 2 := ⟨fun i ↦ if i = 0 then 1 / 10 else 9 / 10,
      mem_vvUnitK_iff.mpr fun i ↦ by fin_cases i <;> exact NNReal.coe_le_coe.mp (by norm_num)⟩
    let x₂ : vvUnitK 2 := ⟨fun i ↦ if i = 0 then 2 / 10 else 1 / 10,
      mem_vvUnitK_iff.mpr fun i ↦ by fin_cases i <;> exact NNReal.coe_le_coe.mp (by norm_num)⟩
    refine ⟨x₁, x₂, lexOrderVec_le_iff.mpr (Or.inr ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j),
      NNReal.coe_lt_coe.mp (by change (1 / 10 : ℝ) < 2 / 10; norm_num)⟩),
      NNReal.coe_lt_coe.mp (by change (1 / 10 : ℝ) < 9 / 10; norm_num)⟩

end Erratum3

section Erratum4

private noncomputable def maxWidthInterval (α : unitInterval) (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) (t : unitInterval) : ivUnitK :=
  if hle : (t : ℝ) ≤ (α : ℝ) then
    ⟨⟨(0, ⟨(t : ℝ) / (α : ℝ), div_nonneg t.2.1 hα0.le⟩), zero_le⟩,
      mem_ivUnitK_iff.mpr (NNReal.coe_le_coe.mp (by
        change (t : ℝ) / (α : ℝ) ≤ 1; exact (div_le_one hα0).mpr hle))⟩
  else
    have hgt : (α : ℝ) < (t : ℝ) := lt_of_not_ge hle
    have h1a : 0 < 1 - (α : ℝ) := by linarith
    ⟨⟨(⟨((t : ℝ) - (α : ℝ)) / (1 - (α : ℝ)), div_nonneg (by linarith) h1a.le⟩, 1),
        NNReal.coe_le_coe.mp (by
          change ((t : ℝ) - (α : ℝ)) / (1 - (α : ℝ)) ≤ 1
          rw [div_le_one h1a]; linarith [t.2.2])⟩,
      mem_ivUnitK_iff.mpr le_rfl⟩

private lemma kAlpha_maxWidthInterval (α : unitInterval) (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (t : unitInterval) : kAlpha α (maxWidthInterval α hα0 hα1 t).1 = (t : ℝ) := by
  have h1a : (1 - (α : ℝ)) ≠ 0 := by linarith
  have hαne : (α : ℝ) ≠ 0 := hα0.ne'
  unfold maxWidthInterval
  split_ifs with hle
  · rw [kAlpha_apply]; change (1 - (α : ℝ)) * 0 + (α : ℝ) * ((t : ℝ) / (α : ℝ)) = (t : ℝ)
    field_simp; ring
  · rw [kAlpha_apply]
    change (1 - (α : ℝ)) * (((t : ℝ) - (α : ℝ)) / (1 - (α : ℝ))) + (α : ℝ) * 1 = (t : ℝ)
    field_simp; ring

private lemma ivWidth_maxWidthInterval (α : unitInterval) (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (t : unitInterval) :
    ivWidth (maxWidthInterval α hα0 hα1 t) = maxWidthAt α (t : ℝ) := by
  have h1a : (1 - (α : ℝ)) ≠ 0 := by linarith
  unfold maxWidthInterval
  split_ifs with hle
  · rw [ivWidth_apply, (maxWidthAt_eq_left_iff hα0 hα1 _).mpr hle]
    change (t : ℝ) / (α : ℝ) - 0 = (t : ℝ) / (α : ℝ)
    ring
  · have hgt : (α : ℝ) < (t : ℝ) := lt_of_not_ge hle
    rw [ivWidth_apply, maxWidthAt_eq_right_of_le hα0 hα1 hgt.le]
    change 1 - ((t : ℝ) - (α : ℝ)) / (1 - (α : ℝ)) = (1 - (t : ℝ)) / (1 - (α : ℝ))
    field_simp; ring

private lemma lambdaAlphaUnit_maxWidthInterval (α : unitInterval) (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) {t : unitInterval} (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    lambdaAlphaUnit α hα0 hα1 (maxWidthInterval α hα0 hα1 t) = 1 := by
  apply Subtype.ext
  rw [coe_lambdaAlphaUnit, lambdaAlpha_def, kAlpha_maxWidthInterval, ivWidth_maxWidthInterval]
  exact div_self (maxWidthAt_pos hα0 hα1 ht0 ht1).ne'

/-- Degenerate interval `[t, t]` inside `ivUnitK` for `t ∈ unitInterval`. -/
def pureUnit (t : unitInterval) : ivUnitK :=
  ⟨NonemptyInterval.pure (unitInterval.toNNReal t),
    mem_ivUnitK_iff.mpr (unitInterval.toNNReal_le_one t)⟩

private lemma kAlpha_pureUnit (α t : unitInterval) : kAlpha α (pureUnit t).1 = (t : ℝ) := by
  rw [pureUnit, kAlpha_pure, unitInterval.coe_toNNReal]

private lemma ivWidth_pureUnit (t : unitInterval) : ivWidth (pureUnit t) = 0 :=
  ivWidth_pure (unitInterval.toNNReal t) (mem_ivUnitK_iff.mpr (unitInterval.toNNReal_le_one t))

private lemma lambdaAlphaUnit_pureUnit (α : unitInterval) (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) (t : unitInterval) :
    lambdaAlphaUnit α hα0 hα1 (pureUnit t) = 0 := by
  apply Subtype.ext
  rw [coe_lambdaAlphaUnit, lambdaAlpha_def, ivWidth_pureUnit, zero_div]
  rfl

/-- Erratum 4 (universal refutation of Proposition 5.2 / `prop:takac`): for every
`α, β ∈ (0, 1)` with `α ≠ β`, every symmetric binary aggregation function `M`, and every strictly
monotone real dissimilarity function `δ`, the map `takacMap α hα0 hα1 M δ` fails monotonicity
condition `(d)` of `IsDissimilarityFun` with respect to `alphaBetaOrder α β hαβ`. -/
theorem not_isDissimilarityFun_takacMap (α β : unitInterval) (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) (hαβ : α ≠ β) (M : unitInterval → unitInterval → unitInterval)
    (hM : IsBinaryAggregation M) (hMsym : ∀ u v, M u v = M v u)
    (δ : unitInterval → unitInterval → unitInterval) (hδ : IsStrictlyMonotoneRealDissim δ) :
    ¬ IsDissimilarityFun (alphaBetaOrder α β hαβ)
      ⟨ivZero, ivZero_mem_ivUnitK⟩ ⟨ivOne, ivOne_mem_ivUnitK⟩ (takacMap α hα0 hα1 M δ) := by
  intro hdis
  rcases isStrictlyMonotoneRealDissim_iff.mp hδ with ⟨hδdis, hδr, hδl⟩
  rcases isDissimilarityFun_iff.mp hδdis with ⟨_, hδ01, hδdiag, _⟩
  have hdis_mono := (isDissimilarityFun_iff.mp hdis).2.2.2
  let t : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let s : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  have ht0 : 0 < (t : ℝ) := by norm_num [t]
  have ht1 : (t : ℝ) < 1 := by norm_num [t]
  have hs0 : 0 < (s : ℝ) := by norm_num [s]
  have hs1 : (s : ℝ) < 1 := by norm_num [s]
  have hts : t < s := Subtype.coe_lt_coe.mp (by change (1 / 3 : ℝ) < 2 / 3; norm_num)
  have hδ_pos : 0 < (δ t s : ℝ) := by
    have hlt := hδr (le_refl t) hts
    rw [hδdiag t] at hlt
    exact Subtype.coe_lt_coe.mpr hlt
  have hδ_lt1 : (δ t s : ℝ) < 1 := by
    have ht_pos : (0 : unitInterval) < t := Subtype.coe_lt_coe.mp (by simpa using ht0)
    have hs_lt1 : s < (1 : unitInterval) := Subtype.coe_lt_coe.mp (by simpa using hs1)
    have h1 : (δ t s : ℝ) < (δ 0 s : ℝ) := Subtype.coe_lt_coe.mpr (hδl ht_pos hts.le)
    have h2 : (δ 0 s : ℝ) < 1 := by
      have h2' := hδr unitInterval.nonneg' hs_lt1
      rw [hδ01] at h2'
      exact Subtype.coe_lt_coe.mpr h2'
    exact lt_trans h1 h2
  have hmw_pos : 0 < maxWidthAt α (δ t s : ℝ) := maxWidthAt_pos hα0 hα1 hδ_pos hδ_lt1
  let pt := pureUnit t
  let mt := maxWidthInterval α hα0 hα1 t
  let ps := pureUnit s
  let ms := maxWidthInterval α hα0 hα1 s
  have hkt : kAlpha α pt.1 = (t : ℝ) := kAlpha_pureUnit α t
  have hkmt : kAlpha α mt.1 = (t : ℝ) := kAlpha_maxWidthInterval α hα0 hα1 t
  have hks : kAlpha α ps.1 = (s : ℝ) := kAlpha_pureUnit α s
  have hkms : kAlpha α ms.1 = (s : ℝ) := kAlpha_maxWidthInterval α hα0 hα1 s
  have hw_mt : 0 < ivWidth mt := by
    rw [ivWidth_maxWidthInterval]; exact maxWidthAt_pos hα0 hα1 ht0 ht1
  have hw_pt : ivWidth pt = 0 := ivWidth_pureUnit t
  have hlt_ab : (α : ℝ) < (β : ℝ) ∨ (β : ℝ) < (α : ℝ) :=
    lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hαβ)
  have hsub : ∀ z : ivUnitK, kAlpha β z.1 - kAlpha α z.1 = ((β : ℝ) - (α : ℝ)) * ivWidth z :=
    fun z ↦ kAlpha_sub_kAlpha β α z
  have hk_d : ∀ (a b : ivUnitK), kAlphaUnit α a = t → kAlphaUnit α b = s →
      kAlpha α (takacMap α hα0 hα1 M δ a b).1 = (δ t s : ℝ) := by
    intro a b ha hb; rw [kAlpha_takacMap, ha, hb]
  have hw_d : ∀ (a b : ivUnitK), kAlphaUnit α a = t → kAlphaUnit α b = s →
      ivWidth (takacMap α hα0 hα1 M δ a b) =
        (M (lambdaAlphaUnit α hα0 hα1 a) (lambdaAlphaUnit α hα0 hα1 b) : ℝ) *
          maxWidthAt α (δ t s : ℝ) := by
    intro a b ha hb; rw [ivWidth_takacMap, ha, hb]
  have hku_pt : kAlphaUnit α pt = t := Subtype.ext (by rw [coe_kAlphaUnit, hkt])
  have hku_mt : kAlphaUnit α mt = t := Subtype.ext (by rw [coe_kAlphaUnit, hkmt])
  have hku_ps : kAlphaUnit α ps = s := Subtype.ext (by rw [coe_kAlphaUnit, hks])
  have hku_ms : kAlphaUnit α ms = s := Subtype.ext (by rw [coe_kAlphaUnit, hkms])
  have hl_pt : lambdaAlphaUnit α hα0 hα1 pt = 0 := lambdaAlphaUnit_pureUnit α hα0 hα1 t
  have hl_mt : lambdaAlphaUnit α hα0 hα1 mt = 1 :=
    lambdaAlphaUnit_maxWidthInterval α hα0 hα1 ht0 ht1
  have hl_ps : lambdaAlphaUnit α hα0 hα1 ps = 0 := lambdaAlphaUnit_pureUnit α hα0 hα1 s
  have hl_ms : lambdaAlphaUnit α hα0 hα1 ms = 1 :=
    lambdaAlphaUnit_maxWidthInterval α hα0 hα1 hs0 hs1
  rcases hlt_ab with hab | hba
  · have hpm : (alphaBetaOrder α β hαβ).le pt.1 mt.1 := by
      rw [alphaBetaOrder_le_iff]; right; refine ⟨by rw [hkt, hkmt], ?_⟩
      have := hsub pt; have := hsub mt; rw [hkt, hkmt, hw_pt] at *; nlinarith
    have hms_le : (alphaBetaOrder α β hαβ).le mt.1 ms.1 := by
      rw [alphaBetaOrder_le_iff]; left; rw [hkmt, hkms]; exact Subtype.coe_lt_coe.mpr hts
    have hps_le : (alphaBetaOrder α β hαβ).le mt.1 ps.1 := by
      rw [alphaBetaOrder_le_iff]; left; rw [hkmt, hks]; exact Subtype.coe_lt_coe.mpr hts
    have h1 := (hdis_mono hpm hms_le).2
    have h2 := (hdis_mono hpm hps_le).2
    rw [alphaBetaOrder_le_iff, hk_d mt ms hku_mt hku_ms, hk_d pt ms hku_pt hku_ms] at h1
    rw [alphaBetaOrder_le_iff, hk_d mt ps hku_mt hku_ps, hk_d pt ps hku_pt hku_ps] at h2
    have h1b : kAlpha β (takacMap α hα0 hα1 M δ mt ms).1 ≤
        kAlpha β (takacMap α hα0 hα1 M δ pt ms).1 :=
      h1.elim (fun h ↦ absurd h (lt_irrefl _)) (fun h ↦ h.2)
    have h2b : kAlpha β (takacMap α hα0 hα1 M δ mt ps).1 ≤
        kAlpha β (takacMap α hα0 hα1 M δ pt ps).1 :=
      h2.elim (fun h ↦ absurd h (lt_irrefl _)) (fun h ↦ h.2)
    have hsub1 := hsub (takacMap α hα0 hα1 M δ mt ms)
    have hsub2 := hsub (takacMap α hα0 hα1 M δ pt ms)
    have hsub3 := hsub (takacMap α hα0 hα1 M δ mt ps)
    have hsub4 := hsub (takacMap α hα0 hα1 M δ pt ps)
    rw [hk_d mt ms hku_mt hku_ms, hw_d mt ms hku_mt hku_ms, hl_mt, hl_ms, hM.map_one_one] at hsub1
    rw [hk_d pt ms hku_pt hku_ms, hw_d pt ms hku_pt hku_ms, hl_pt, hl_ms] at hsub2
    rw [hk_d mt ps hku_mt hku_ps, hw_d mt ps hku_mt hku_ps, hl_mt, hl_ps] at hsub3
    rw [hk_d pt ps hku_pt hku_ps, hw_d pt ps hku_pt hku_ps, hl_pt, hl_ps, hM.map_zero_zero] at hsub4
    have hsym01 : (M 1 0 : ℝ) = (M 0 1 : ℝ) := congrArg Subtype.val (hMsym 1 0)
    have hpos_prod : 0 < ((β : ℝ) - (α : ℝ)) * maxWidthAt α (δ t s : ℝ) :=
      mul_pos (by linarith) hmw_pos
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero] at hsub1 hsub4
    nlinarith
  · have hmp : (alphaBetaOrder α β hαβ).le mt.1 pt.1 := by
      rw [alphaBetaOrder_le_iff]; right; refine ⟨by rw [hkmt, hkt], ?_⟩
      have := hsub pt; have := hsub mt; rw [hkt, hkmt, hw_pt] at *; nlinarith
    have hps_le : (alphaBetaOrder α β hαβ).le pt.1 ps.1 := by
      rw [alphaBetaOrder_le_iff]; left; rw [hkt, hks]; exact Subtype.coe_lt_coe.mpr hts
    have hms_le : (alphaBetaOrder α β hαβ).le pt.1 ms.1 := by
      rw [alphaBetaOrder_le_iff]; left; rw [hkt, hkms]; exact Subtype.coe_lt_coe.mpr hts
    have h1 := (hdis_mono hmp hms_le).2
    have h2 := (hdis_mono hmp hps_le).2
    rw [alphaBetaOrder_le_iff, hk_d pt ms hku_pt hku_ms, hk_d mt ms hku_mt hku_ms] at h1
    rw [alphaBetaOrder_le_iff, hk_d pt ps hku_pt hku_ps, hk_d mt ps hku_mt hku_ps] at h2
    have h1b : kAlpha β (takacMap α hα0 hα1 M δ pt ms).1 ≤
        kAlpha β (takacMap α hα0 hα1 M δ mt ms).1 :=
      h1.elim (fun h ↦ absurd h (lt_irrefl _)) (fun h ↦ h.2)
    have h2b : kAlpha β (takacMap α hα0 hα1 M δ pt ps).1 ≤
        kAlpha β (takacMap α hα0 hα1 M δ mt ps).1 :=
      h2.elim (fun h ↦ absurd h (lt_irrefl _)) (fun h ↦ h.2)
    have hsub1 := hsub (takacMap α hα0 hα1 M δ mt ms)
    have hsub2 := hsub (takacMap α hα0 hα1 M δ pt ms)
    have hsub3 := hsub (takacMap α hα0 hα1 M δ mt ps)
    have hsub4 := hsub (takacMap α hα0 hα1 M δ pt ps)
    rw [hk_d mt ms hku_mt hku_ms, hw_d mt ms hku_mt hku_ms, hl_mt, hl_ms, hM.map_one_one] at hsub1
    rw [hk_d pt ms hku_pt hku_ms, hw_d pt ms hku_pt hku_ms, hl_pt, hl_ms] at hsub2
    rw [hk_d mt ps hku_mt hku_ps, hw_d mt ps hku_mt hku_ps, hl_mt, hl_ps] at hsub3
    rw [hk_d pt ps hku_pt hku_ps, hw_d pt ps hku_pt hku_ps, hl_pt, hl_ps, hM.map_zero_zero] at hsub4
    have hsym01 : (M 1 0 : ℝ) = (M 0 1 : ℝ) := congrArg Subtype.val (hMsym 1 0)
    have hneg_prod : ((β : ℝ) - (α : ℝ)) * maxWidthAt α (δ t s : ℝ) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hmw_pos
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero] at hsub1 hsub4
    nlinarith

/-- Concrete instantiation of Erratum 4 for `α = 1/2`, `β = 3/4`, the arithmetic mean
`M(u, v) = (u + v) / 2`, and `δ(u, v) = |u - v|`. -/
theorem erratum4_concrete_takac :
    let α : unitInterval := halfUnit
    let β : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    have hα0 : 0 < (α : ℝ) := by norm_num [α, halfUnit_coe]
    have hα1 : (α : ℝ) < 1 := by norm_num [α, halfUnit_coe]
    have hαβ : α ≠ β := by
      intro h; have := congrArg Subtype.val h; norm_num [α, β, halfUnit_coe] at this
    ¬ IsDissimilarityFun (alphaBetaOrder α β hαβ)
      ⟨ivZero, ivZero_mem_ivUnitK⟩ ⟨ivOne, ivOne_mem_ivUnitK⟩
      (takacMap α hα0 hα1 midUnit realAbsDissim) := by
  intro α β hα0 hα1 hαβ
  have hM : IsBinaryAggregation midUnit :=
    isBinaryAggregation_iff.mpr ⟨Subtype.ext (by simp), Subtype.ext (by simp),
      fun _ _ _ _ hx hy ↦ Subtype.coe_le_coe.mp (by
        rw [midUnit_coe, midUnit_coe]
        have hx' : (_ : ℝ) ≤ _ := Subtype.coe_le_coe.mpr hx
        have hy' : (_ : ℝ) ≤ _ := Subtype.coe_le_coe.mpr hy
        linarith)⟩
  have hMsym : ∀ u v, midUnit u v = midUnit v u := fun u v ↦ Subtype.ext (by simp [add_comm])
  exact not_isDissimilarityFun_takacMap α β hα0 hα1 hαβ midUnit hM hMsym realAbsDissim
    isStrictlyMonotoneRealDissim_realAbsDissim

/-- Proof-step gap on line 1973/2040 of Appendix C: for `δ(u, v) = |u - v|`, every interval
`[0, x]` with `x ∈ [0, 1]` satisfies `δ(K_α([0, x]), 0) = α x ≤ α`, so no pair `x₁, x₂ ∈ (0, 1]`
reaches `A₂ > α`. (The Appendix C nonexistence theorem itself still holds via the repaired family
in `SpecialC2.takacMap_not_dissimAddCond`.) -/
theorem appendixC_line1973_bound (α : unitInterval) (x : unitInterval) :
    let X : ivUnitK := ⟨⟨(0, unitInterval.toNNReal x), zero_le⟩,
      mem_ivUnitK_iff.mpr (unitInterval.toNNReal_le_one x)⟩
    (realAbsDissim (kAlphaUnit α X) 0 : ℝ) ≤ (α : ℝ) := by
  intro X
  have hx0 := x.2.1; have hx1 := x.2.2; have hα0 := α.2.1
  rw [realAbsDissim_coe, Set.Icc.coe_zero, sub_zero, coe_kAlphaUnit, kAlpha_apply]
  change |(1 - (α : ℝ)) * (0 : ℝ) + (α : ℝ) * (unitInterval.toNNReal x : ℝ)| ≤ (α : ℝ)
  rw [unitInterval.coe_toNNReal, mul_zero, zero_add, abs_of_nonneg (mul_nonneg hα0 hx0)]
  nlinarith

end Erratum4

section NonVacuityWitnesses

/-- Non-degenerate IV dissimilarity `d_α(x, y) = [|K_α(x) - K_α(y)|, |K_α(x) - K_α(y)|]`
satisfying `IsDissimilarityFun` and `DissimAddCond` w.r.t. `alphaBetaOrder α β hαβ`. -/
noncomputable def ivPureKAlphaDissim (α : unitInterval) (x y : ivUnitK) : ivUnitK :=
  pureUnit (realAbsDissim (kAlphaUnit α x) (kAlphaUnit α y))

/-- `ivPureKAlphaDissim α` is an IV dissimilarity function w.r.t. `alphaBetaOrder α β hαβ`. -/
theorem isDissimilarityFun_ivPureKAlphaDissim (α β : unitInterval) (hαβ : α ≠ β) :
    IsDissimilarityFun (alphaBetaOrder α β hαβ)
      ⟨ivZero, ivZero_mem_ivUnitK⟩ ⟨ivOne, ivOne_mem_ivUnitK⟩ (ivPureKAlphaDissim α) := by
  rcases isDissimilarityFun_iff.mp isDissimilarityFun_realAbsDissim with
    ⟨hδsym, hδ01, hδdiag, hδmono⟩
  refine isDissimilarityFun_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · intro x z
    simp only [ivPureKAlphaDissim, hδsym]
  · apply Subtype.ext; apply NonemptyInterval.toProd_injective
    have hk0 : kAlphaUnit α ⟨ivZero, ivZero_mem_ivUnitK⟩ = 0 := Subtype.ext <| by
      rw [coe_kAlphaUnit]; change kAlpha α ivZero = 0; rw [ivZero_def, kAlpha_pure]; simp
    have hk1 : kAlphaUnit α ⟨ivOne, ivOne_mem_ivUnitK⟩ = 1 := Subtype.ext <| by
      rw [coe_kAlphaUnit]; change kAlpha α ivOne = 1; rw [ivOne_def, kAlpha_pure]; simp
    dsimp only [ivPureKAlphaDissim, pureUnit]
    rw [hk0, hk1, hδ01, unitInterval.toNNReal_one, ivOne_def]
  · intro x
    apply Subtype.ext; apply NonemptyInterval.toProd_injective
    dsimp only [ivPureKAlphaDissim, pureUnit]
    rw [hδdiag, unitInterval.toNNReal_zero, ivZero_def]
  · intro x y z hxy hyz
    have hkx : (kAlphaUnit α x : ℝ) ≤ (kAlphaUnit α y : ℝ) := by
      rw [coe_kAlphaUnit, coe_kAlphaUnit]
      rw [alphaBetaOrder_le_iff] at hxy
      exact hxy.elim le_of_lt (fun h ↦ le_of_eq h.1)
    have hky : (kAlphaUnit α y : ℝ) ≤ (kAlphaUnit α z : ℝ) := by
      rw [coe_kAlphaUnit, coe_kAlphaUnit]
      rw [alphaBetaOrder_le_iff] at hyz
      exact hyz.elim le_of_lt (fun h ↦ le_of_eq h.1)
    have hmono := hδmono hkx hky
    have hpure : ∀ u v : unitInterval, (u : ℝ) ≤ (v : ℝ) →
        (alphaBetaOrder α β hαβ).le (pureUnit u).1 (pureUnit v).1 := fun u v huv ↦ by
      rw [alphaBetaOrder_le_iff, kAlpha_pureUnit, kAlpha_pureUnit, kAlpha_pureUnit, kAlpha_pureUnit]
      exact (lt_or_eq_of_le huv).imp_right fun heq ↦ ⟨heq, le_of_eq heq⟩
    exact ⟨hpure _ _ hmono.1, hpure _ _ hmono.2⟩

/-- `ivPureKAlphaDissim α` satisfies `DissimAddCond` (`(dis:2)`). -/
theorem dissimAddCond_ivPureKAlphaDissim (α β : unitInterval) (hαβ : α ≠ β) :
    DissimAddCond (alphaBetaOrder α β hαβ) ⟨ivZero, ivZero_mem_ivUnitK⟩
      (ivPureKAlphaDissim α) := by
  rw [dissimAddCond_iff]
  intro x₁ x₂ hle
  have hk1 : kAlpha α x₁.1 ≤ kAlpha α x₂.1 := by
    rw [alphaBetaOrder_le_iff] at hle
    exact hle.elim le_of_lt (fun h ↦ le_of_eq h.1)
  have hk0 : kAlpha α ivZero = 0 := by rw [ivZero_def, kAlpha_pure]; simp
  have h10 : 0 ≤ kAlpha α x₁.1 := (kAlpha_mem_unitInterval α x₁.2).1
  have h20 : 0 ≤ kAlpha α x₂.1 := (kAlpha_mem_unitInterval α x₂.2).1
  apply NonemptyInterval.toProd_injective
  have heqR : |(kAlpha α x₁.1) - 0| + |(kAlpha α x₂.1) - (kAlpha α x₁.1)| =
      |(kAlpha α x₂.1) - 0| := by
    rw [sub_zero, sub_zero, abs_of_nonneg h10, abs_of_nonneg (by linarith), abs_of_nonneg h20]
    ring
  have hnn : unitInterval.toNNReal (realAbsDissim (kAlphaUnit α x₁)
        (kAlphaUnit α ⟨ivZero, ivZero_mem_ivUnitK⟩)) +
      unitInterval.toNNReal (realAbsDissim (kAlphaUnit α x₂) (kAlphaUnit α x₁)) =
      unitInterval.toNNReal (realAbsDissim (kAlphaUnit α x₂)
        (kAlphaUnit α ⟨ivZero, ivZero_mem_ivUnitK⟩)) := by
    apply NNReal.coe_injective
    have hk0' : (kAlphaUnit α ⟨ivZero, ivZero_mem_ivUnitK⟩ : ℝ) = 0 := by
      rw [coe_kAlphaUnit]; exact hk0
    simpa [unitInterval.coe_toNNReal, realAbsDissim_coe, coe_kAlphaUnit, hk0'] using heqR
  exact Prod.ext hnn hnn

/-- Intended-domain non-vacuity witness for Corollary 4.14 (`cor:4.14`): for every `3 ≤ n` and
distinct `α ≠ β`, `ivPureKAlphaDissim α` generates a genuine `n`-ary IV aggregation function via
`C^II` and satisfies all three equivalent conditions (a), (b), and (c). -/
theorem witness_cor_4_14_aggregation (n : ℕ) (hn : 3 ≤ n) (α β : unitInterval) (hαβ : α ≠ β) :
    IsChoquetAggregation (alphaBetaOrder α β hαβ)
      ⟨ivZero, ivZero_mem_ivUnitK⟩ ⟨ivOne, ivOne_mem_ivUnitK⟩ (by omega : 0 < n)
      (fun x₁ x₂ b₁ _ ↦ ⟨ivMul (unitInterval.toNNReal b₁) (ivPureKAlphaDissim α x₁ x₂).1,
        ivMul_mem_ivUnitK (unitInterval.toNNReal_le_one b₁) (ivPureKAlphaDissim α x₁ x₂).2⟩) ∧
    TakacMonoCond α β hαβ n (ivPureKAlphaDissim α) := by
  have hd := isDissimilarityFun_ivPureKAlphaDissim α β hαβ
  have hadd := dissimAddCond_ivPureKAlphaDissim α β hαβ
  exact ⟨(cor_4_14_a_iff_b hn α β hαβ _ hd).mpr hadd, (cor_4_14_b_iff_c hn α β hαβ _ hd).mp hadd⟩

end NonVacuityWitnesses

end Papers.arxiv_2404_07994
