module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier and Nicolas Gast,
"Accuracy of the Graphon Mean Field Approximation for Interacting Particle Systems",
arXiv:2405.08623 (v1), https://arxiv.org/abs/2405.08623v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_08623/README.md.
-/

public import Papers.arxiv_2405_08623.DiscretizationError
public import Papers.arxiv_2405_08623.MeanFieldODE
public import Papers.arxiv_2405_08623.ParticleSystem
public import Papers.arxiv_2405_08623.SchurMultiplier

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuum-to-Discrete Drift Difference Bounds

Bridge identities between the finite-`N` particle drift `discreteDriftL2` and the continuum
graphon mean-field drift `graphonDrift` evaluated at grid-sampled continuum rates, together with
sharp `L²` and directional-derivative `L¹` drift difference bounds for Allmeier and Gast
(`arXiv:2405.08623v1`).

## Main declarations

- **Sampled continuum rates and discrete-drift bridge**: `sampledContinuumUniRates`,
  `sampledContinuumPairRates`, `continuumUniMatrix_sampledContinuumUniRates`,
  `continuumPairMatrix_sampledContinuumPairRates`, `isBoundedRates_sampledContinuum`,
  `discreteDriftL2_eq_graphonDrift_sampled`.
- **Explicit drift-difference constants**: `driftDiffLipConst`, `driftDiffJumpConst`,
  `driftDiffGraphonConst`.
- **Sharp `L²` drift discretization and graphon difference bounds**:
  `norm_graphonDrift_sub_sampled_le`, `norm_graphonDrift_sub_sampled_le_of_gridAligned`,
  `norm_graphonDrift_sub_discreteDriftL2_config_le`,
  `norm_graphonDrift_sub_discreteDriftL2_config_le_of_gridAligned`.
- **Directional-derivative `L¹` integral corollaries**: `sum_integral_abs_clm_apply_le`,
  `sum_integral_abs_apply_graphonDrift_sub_le`,
  `sum_integral_abs_apply_graphonDrift_sub_le_of_gridAligned`,
  `sum_integral_abs_apply_graphonDrift_sub_discreteDriftL2_config_le`,
  `sum_integral_abs_apply_graphonDrift_sub_discreteDriftL2_config_le_of_gridAligned`.

## Source correspondence

- `arXiv:2405.08623v1`, Section 2.4 and Section 4.1: `sampledContinuumUniRates`,
  `sampledContinuumPairRates`,
  `discreteDriftL2_eq_graphonDrift_sampled`.
- `arXiv:2405.08623v1`, Appendix A.3: `norm_graphonDrift_sub_sampled_le`,
  `norm_graphonDrift_sub_sampled_le_of_gridAligned`,
  `norm_graphonDrift_sub_discreteDriftL2_config_le`,
  `sum_integral_abs_apply_graphonDrift_sub_le`.

## Formalization Notes

- In `arXiv:2405.08623v1`, Appendix A.3 (`\label{lemma:drift_difference_bound}`, Lemma 7), the
  displayed rate-discretization error inherits the omitted outer square root from Appendix A.4
  (`\label{lemma:lipschtiz_discretization_error}`, Lemma 8). When `P_R` has `K_R ≥ 1` interior
  breakpoints not aligned with the `1 / N` grid, the sharp `L²` rate-discretization error is
  `O(1 / N + √(K_R / N))` (`norm_graphonDrift_sub_sampled_le`), while `K_R = 0`
  (`isGridAlignedPartition_trivialIocPartition`) or `IsGridAlignedPartition P_R N` recovers the
  exact `O(1 / N + ‖|G - G^N‖|)` rate (`norm_graphonDrift_sub_sampled_le_of_gridAligned`).
- Decomposing `R^{pair} G - R^{N, pair} G^N = R^{pair} (G - G^N) + (R^{pair} - R^{N, pair}) G^N`
  keeps the Schur multiplier `R^{pair}` on the fixed `K_R`-breakpoint partition `P_R` (with
  `N`-independent constant `driftDiffGraphonConst`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08623

open Finset Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Sampled Continuum Rates and Bridge to `discreteDriftL2` -/

/-- Piecewise-constant continuum unilateral transition rates on `(0, 1]` obtained by uniform-grid
discretization of `rUni` at size `N`. -/
def sampledContinuumUniRates {S : Type*} (rUni : ℝ → S → S → ℝ) (N : ℕ) (u : ℝ) (s s' : S) : ℝ :=
  detSampleFun1D (fun u' ↦ rUni u' s s') N u

/-- Unapplied definitional equality for `sampledContinuumUniRates`. -/
theorem sampledContinuumUniRates_def {S : Type*} (rUni : ℝ → S → S → ℝ) (N : ℕ) :
    sampledContinuumUniRates rUni N =
      fun u s s' ↦ detSampleFun1D (fun u' ↦ rUni u' s s') N u := by rfl

/-- Pointwise evaluation of `sampledContinuumUniRates`. -/
@[simp, grind =]
theorem sampledContinuumUniRates_apply {S : Type*} (rUni : ℝ → S → S → ℝ) (N : ℕ) (u : ℝ)
    (s s' : S) :
    sampledContinuumUniRates rUni N u s s' = detSampleFun1D (fun u' ↦ rUni u' s s') N u := by rfl

/-- Piecewise-constant continuum pairwise transition rates on `(0, 1]²` obtained by uniform-grid
discretization of `rPair` at size `N`. -/
def sampledContinuumPairRates {S : Type*} (rPair : ℝ → ℝ → S → S → S → ℝ) (N : ℕ) (u v : ℝ)
    (s s' sl : S) : ℝ :=
  detSampleKernel (fun u' v' ↦ rPair u' v' s s' sl) N u v

/-- Unapplied definitional equality for `sampledContinuumPairRates`. -/
theorem sampledContinuumPairRates_def {S : Type*} (rPair : ℝ → ℝ → S → S → S → ℝ) (N : ℕ) :
    sampledContinuumPairRates rPair N =
      fun u v s s' sl ↦ detSampleKernel (fun u' v' ↦ rPair u' v' s s' sl) N u v := by rfl

/-- Pointwise evaluation of `sampledContinuumPairRates`. -/
@[simp, grind =]
theorem sampledContinuumPairRates_apply {S : Type*} (rPair : ℝ → ℝ → S → S → S → ℝ) (N : ℕ)
    (u v : ℝ) (s s' sl : S) :
    sampledContinuumPairRates rPair N u v s s' sl =
      detSampleKernel (fun u' v' ↦ rPair u' v' s s' sl) N u v := by rfl

/-- Commutation of `continuumUniMatrix` with uniform-grid step sampling `detSampleFun1D`. -/
theorem continuumUniMatrix_sampledContinuumUniRates {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (N : ℕ) (u : ℝ) (s s' : S) :
    continuumUniMatrix (sampledContinuumUniRates rUni N) u s s' =
      detSampleFun1D (fun u' ↦ continuumUniMatrix rUni u' s s') N u := by
  by_cases hex : ∃ k : Fin N, u ∈ iocCell N k
  · rcases hex with ⟨k, hk⟩
    rw [detSampleFun1D_apply_of_mem _ hk]
    simp only [continuumUniMatrix_apply, sampledContinuumUniRates_apply]
    split_ifs with h
    · congr 1; exact Finset.sum_congr rfl fun st _ ↦ detSampleFun1D_apply_of_mem _ hk
    · exact detSampleFun1D_apply_of_mem _ hk
  · push Not at hex
    have hzero (g : ℝ → ℝ) : vecStepFun (detSampleVec g N) u = 0 :=
      Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hex k) _
    simp only [continuumUniMatrix_apply, sampledContinuumUniRates_apply, detSampleFun1D_apply,
      hzero, Finset.sum_const_zero, neg_zero, ite_self]

/-- Commutation of `continuumPairMatrix` with uniform-grid kernel sampling `detSampleKernel`. -/
theorem continuumPairMatrix_sampledContinuumPairRates {S : Type*} [Fintype S] [DecidableEq S]
    (rPair : ℝ → ℝ → S → S → S → ℝ) (N : ℕ) (u v : ℝ) (s s' sl : S) :
    continuumPairMatrix (sampledContinuumPairRates rPair N) u v s s' sl =
      detSampleKernel (fun u' v' ↦ continuumPairMatrix rPair u' v' s s' sl) N u v := by
  by_cases hex : ∃ k l : Fin N, u ∈ iocCell N k ∧ v ∈ iocCell N l
  · rcases hex with ⟨k, l, hk, hl⟩
    rw [detSampleKernel_apply_of_mem _ hk hl]
    simp only [continuumPairMatrix_apply, sampledContinuumPairRates_apply]
    split_ifs with h
    · congr 1; exact Finset.sum_congr rfl fun st _ ↦ detSampleKernel_apply_of_mem _ hk hl
    · exact detSampleKernel_apply_of_mem _ hk hl
  · have hzero (B : ℝ → ℝ → ℝ) : detSampleKernel B N u v = 0 := by
      rw [detSampleKernel_def, matrixStepKernel_def]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hk : u ∈ iocCell N k
      · simp [hk, show v ∉ iocCell N l from fun hl ↦ hex ⟨k, l, hk, hl⟩]
      · simp [hk]
    simp only [continuumPairMatrix_apply, sampledContinuumPairRates_apply, hzero,
      Finset.sum_const_zero, neg_zero, ite_self]

/-- Uniform-grid sampled continuum rates inherit `IsBoundedRates` with the same bound `C_R`. -/
theorem isBoundedRates_sampledContinuum {S : Type*} {C_R : ℝ} {rUni : ℝ → S → S → ℝ}
    {rPair : ℝ → ℝ → S → S → S → ℝ} (hR : IsBoundedRates C_R rUni rPair) (N : ℕ) :
    IsBoundedRates C_R (sampledContinuumUniRates rUni N) (sampledContinuumPairRates rPair N) := by
  rw [isBoundedRates_iff] at hR ⊢
  refine ⟨hR.1, fun s s' ↦ ?_, fun s s' sl ↦ ?_, fun s s' u hu ↦ ?_, fun s s' sl u hu v hv ↦ ?_⟩
  · simp_rw [sampledContinuumUniRates_apply, detSampleFun1D_apply]
    exact (measurable_vecStepFun _).aestronglyMeasurable
  · exact (isBoundedKernelOnIoc_detSampleKernel _ N).1
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [sampledContinuumUniRates_apply, detSampleFun1D_apply, vecStepFun_def, hR.1]
    · rcases exists_mem_iocCell hN hu with ⟨k, hk⟩
      rw [sampledContinuumUniRates_apply, detSampleFun1D_apply_of_mem _ hk]
      exact hR.2.2.2.1 s s' (gridPoint N k) (gridPoint_mem_Ioc k)
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [sampledContinuumPairRates_apply, detSampleKernel_def, matrixStepKernel_def, hR.1]
    · rcases exists_mem_iocCell hN hu with ⟨k, hk⟩
      rcases exists_mem_iocCell hN hv with ⟨l, hl⟩
      rw [sampledContinuumPairRates_apply, detSampleKernel_apply_of_mem _ hk hl]
      exact hR.2.2.2.2 s s' sl (gridPoint N k) (gridPoint_mem_Ioc k)
        (gridPoint N l) (gridPoint_mem_Ioc l)

/-- Exact Hilbert-space bridge identity identifying `discreteDriftL2` with `graphonDrift`
evaluated on `sampledContinuumUniRates`, `sampledContinuumPairRates`, `matrixStepKernel GN`, and
`stateStepL2 X`. -/
theorem discreteDriftL2_eq_graphonDrift_sampled {S : Type*} [Fintype S] [DecidableEq S]
    {N : ℕ} (hN : 0 < N) {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (GN : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → S → ℝ) :
    discreteDriftL2 (sampleUniRates rUni N) (samplePairRates rPair N) GN X =
      graphonDrift (sampledContinuumUniRates rUni N) (sampledContinuumPairRates rPair N)
        (matrixStepKernel GN) (stateStepL2 X) := by
  ext s : 1; rw [Lp.ext_iff]
  have hRs := isBoundedRates_sampledContinuum hR N
  have hGN_ker := isBoundedKernelOnIoc_matrixStepKernel GN
  have hX_coe : ∀ᵐ u ∂unitIocMeasure, ∀ s' : S,
      (stateStepL2 X s' : ℝ → ℝ) u = vecStepFun (fun k ↦ X k s') u :=
    ae_all_iff.mpr fun s' ↦ coeFn_vecStepL2 (fun k ↦ X k s')
  filter_upwards [ae_mem_Ioc_unitIocMeasure,
    coeFn_discreteDriftL2 (sampleUniRates rUni N) (samplePairRates rPair N) GN X s,
    coeFn_graphonDrift hRs hGN_ker (stateStepL2 X) s, hX_coe] with u hu hlhs hrhs hXu
  rcases exists_mem_iocCell hN hu with ⟨k, hk⟩
  rw [hlhs, vecStepFun_apply_of_mem _ hk,
    discreteDrift_eq_integral_of_mem_iocCell _ _ GN X hk s, hrhs]
  congr 1
  · refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [hXu s', vecStepFun_apply_of_mem _ hk, continuumUniMatrix_sampledContinuumUniRates,
      detSampleFun1D_apply_of_mem _ hk]
    simp only [discreteUniMatrix_def, continuumUniMatrix_apply, sampleUniRates_apply]
  · refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [hXu s']; congr 1
    have hMpair_eq (sl : S) (v : ℝ) :
        matrixStepKernel (Matrix.of fun k' l' ↦
          discretePairMatrix (samplePairRates rPair N) k' l' s s' sl) u v =
        continuumPairMatrix (sampledContinuumPairRates rPair N) u v s s' sl := by
      rw [continuumPairMatrix_sampledContinuumPairRates, detSampleKernel_def]
      congr 1; ext k' l'
      simp only [Matrix.of_apply, discretePairMatrix_def, detSampleMatrix_apply,
        continuumPairMatrix_apply, samplePairRates_apply]
    have hint (sl : S) : Integrable (fun v ↦
        continuumPairMatrix (sampledContinuumPairRates rPair N) u v s s' sl *
          matrixStepKernel GN u v * (stateStepL2 X sl : ℝ → ℝ) v) unitIocMeasure := by
      have hm1 : Measurable (fun v ↦
          continuumPairMatrix (sampledContinuumPairRates rPair N) u v s s' sl *
            matrixStepKernel GN u v) := by
        simp_rw [← hMpair_eq sl]
        exact ((measurable_uncurry_matrixStepKernel _).comp measurable_prodMk_left).mul
          ((measurable_uncurry_matrixStepKernel GN).comp measurable_prodMk_left)
      let B1 := ∑ k' : Fin N, ∑ l' : Fin N,
        |discretePairMatrix (samplePairRates rPair N) k' l' s s' sl|
      let B2 := ∑ k' : Fin N, ∑ l' : Fin N, |GN k' l'|
      refine (integrable_unitIocL2 (stateStepL2 X sl)).bdd_mul (c := B1 * B2)
        hm1.aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, ← hMpair_eq sl]
      exact mul_le_mul (abs_matrixStepKernel_le _ u v) (abs_matrixStepKernel_le GN u v)
        (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    rw [integral_finsetSum Finset.univ fun sl _ ↦ hint sl]
    refine Finset.sum_congr rfl fun sl _ ↦ integral_congr_ae (hX_coe.mono fun v hv ↦ ?_)
    dsimp only; rw [hMpair_eq sl v, hv sl]; ring

/-! ### 2. Explicit Drift-Difference Constants -/

/-- Coefficient of `1 / N` in the `L²` drift discretization bound. -/
def driftDiffLipConst (S : Type*) [Fintype S] (L_R : ℝ) : ℝ :=
  6 * (Fintype.card S : ℝ) ^ 2 * L_R

/-- Unapplied definitional equality for `driftDiffLipConst`. -/
theorem driftDiffLipConst_def (S : Type*) [Fintype S] (L_R : ℝ) :
    driftDiffLipConst S L_R = 6 * (Fintype.card S : ℝ) ^ 2 * L_R := by rfl

/-- Nonnegativity of `driftDiffLipConst` when `0 ≤ L_R`. -/
theorem driftDiffLipConst_nonneg (S : Type*) [Fintype S] {L_R : ℝ} (hL : 0 ≤ L_R) :
    0 ≤ driftDiffLipConst S L_R := by rw [driftDiffLipConst_def]; positivity

/-- Coefficient of `√(K_R / N)` in the general `L²` drift discretization bound when `P_R` has
interior breakpoints not aligned with the uniform `1 / N` grid. -/
def driftDiffJumpConst (S : Type*) [Fintype S] (C_R : ℝ) : ℝ :=
  12 * (Fintype.card S : ℝ) ^ 2 * C_R

/-- Unapplied definitional equality for `driftDiffJumpConst`. -/
theorem driftDiffJumpConst_def (S : Type*) [Fintype S] (C_R : ℝ) :
    driftDiffJumpConst S C_R = 12 * (Fintype.card S : ℝ) ^ 2 * C_R := by rfl

/-- Nonnegativity of `driftDiffJumpConst` when `0 ≤ C_R`. -/
theorem driftDiffJumpConst_nonneg (S : Type*) [Fintype S] {C_R : ℝ} (hC : 0 ≤ C_R) :
    0 ≤ driftDiffJumpConst S C_R := by rw [driftDiffJumpConst_def]; positivity

/-- Coefficient of `kernelL2OpNorm (G - matrixStepKernel GN)` in the `L²` drift difference bound,
incorporating the piecewise-Lipschitz Schur multiplier factor `(K_R + 1)² (C_R + 12 L_R)`. -/
def driftDiffGraphonConst (S : Type*) [Fintype S] (K_R : ℕ) (C_R L_R : ℝ) : ℝ :=
  2 * (Fintype.card S : ℝ) ^ 2 * ((K_R + 1 : ℝ) ^ 2 * (C_R + 12 * L_R))

/-- Unapplied definitional equality for `driftDiffGraphonConst`. -/
theorem driftDiffGraphonConst_def (S : Type*) [Fintype S] (K_R : ℕ) (C_R L_R : ℝ) :
    driftDiffGraphonConst S K_R C_R L_R =
      2 * (Fintype.card S : ℝ) ^ 2 * ((K_R + 1 : ℝ) ^ 2 * (C_R + 12 * L_R)) := by rfl

/-- Nonnegativity of `driftDiffGraphonConst` when `0 ≤ C_R` and `0 ≤ L_R`. -/
theorem driftDiffGraphonConst_nonneg (S : Type*) [Fintype S] (K_R : ℕ) {C_R L_R : ℝ}
    (hC : 0 ≤ C_R) (hL : 0 ≤ L_R) :
    0 ≤ driftDiffGraphonConst S K_R C_R L_R := by rw [driftDiffGraphonConst_def]; positivity

/-! ### 3. Internal Rate-Matrix and Kernel-Discretization Helpers -/

private def diagMult {S : Type*} [Fintype S] [DecidableEq S] (s s' : S) : ℝ :=
  if s' = s then ((Finset.univ.erase s).card : ℝ) else 1

private lemma diagMult_nonneg {S : Type*} [Fintype S] [DecidableEq S] (s s' : S) :
    0 ≤ diagMult s s' := by dsimp [diagMult]; split_ifs <;> positivity

private lemma sum_diagMult_le {S : Type*} [Fintype S] [DecidableEq S] (s : S) :
    ∑ s' : S, diagMult s s' ≤ 2 * (Fintype.card S : ℝ) := by
  have hcard : ((Finset.univ.erase s).card : ℝ) ≤ (Fintype.card S : ℝ) := by
    exact_mod_cast Finset.card_le_univ _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  simp only [diagMult, ↓reduceIte]
  have hrest : ∑ x ∈ Finset.univ.erase s,
      (if x = s then ((Finset.univ.erase s).card : ℝ) else 1) =
      ((Finset.univ.erase s).card : ℝ) := by
    rw [Finset.sum_congr rfl fun x hx ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hx)]; simp
  linarith

private lemma isPiecewiseLipschitz1D_continuumUniMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {K_R : ℕ} {P_R : IocPartition K_R} {C_R L_R : ℝ}
    {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair) (s s' : S) :
    IsPiecewiseLipschitz1D P_R (diagMult s s' * L_R) (fun u ↦ continuumUniMatrix rUni u s s') := by
  rw [isPiecewiseLipschitzRates_iff] at hR
  have hL : 0 ≤ L_R := ((isPiecewiseLipschitz1D_def _ _ _).mp (hR.2.2.2.2.1 s s')).1
  refine ⟨mul_nonneg (diagMult_nonneg s s') hL, fun i u hu u' hu' ↦ ?_⟩
  simp only [continuumUniMatrix_apply, diagMult]; split_ifs with h
  · rw [neg_sub_neg, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ st ∈ Finset.univ.erase s, |rUni u' s st - rUni u s st|
        ≤ ∑ _st ∈ Finset.univ.erase s, L_R * |u - u'| :=
          Finset.sum_le_sum fun st _ ↦ by
            rw [abs_sub_comm]
            exact ((isPiecewiseLipschitz1D_def _ _ _).mp (hR.2.2.2.2.1 s st)).2 i u hu u' hu'
      _ = ((Finset.univ.erase s).card : ℝ) * L_R * |u - u'| := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · simpa only [one_mul] using
      ((isPiecewiseLipschitz1D_def _ _ _).mp (hR.2.2.2.2.1 s' s)).2 i u hu u' hu'

private lemma abs_continuumUniMatrix_le_diagMult {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) (s s' : S) :
    |continuumUniMatrix rUni u s s'| ≤ diagMult s s' * C_R := by
  rcases (isBoundedRates_iff C_R rUni rPair).mp hR with ⟨_, _, _, hbU, _⟩
  simp only [continuumUniMatrix_apply, diagMult]; split_ifs
  · rw [abs_neg]; exact (Finset.abs_sum_le_sum_abs _ _).trans <| by
      simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ C_R fun st _ ↦ hbU s st u hu
  · simpa only [one_mul] using hbU s' s u hu

private lemma isPiecewiseLipschitzOn_continuumPairMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {K_R : ℕ} {P_R : IocPartition K_R} {C_R L_R : ℝ}
    {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair) (s s' sl : S) :
    IsPiecewiseLipschitzOn P_R (diagMult s s' * L_R)
      (fun u v ↦ continuumPairMatrix rPair u v s s' sl) := by
  rw [isPiecewiseLipschitzRates_iff] at hR
  have hL : 0 ≤ L_R := ((isPiecewiseLipschitzOn_def _ _ _).mp (hR.2.2.2.2.2 s s' sl)).1
  refine ⟨mul_nonneg (diagMult_nonneg s s') hL, fun i j u hu u' hu' v hv v' hv' ↦ ?_⟩
  simp only [continuumPairMatrix_apply, diagMult]; split_ifs with h
  · rw [neg_sub_neg, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ st ∈ Finset.univ.erase s, |rPair u' v' s st sl - rPair u v s st sl|
        ≤ ∑ _st ∈ Finset.univ.erase s, L_R * (|u - u'| + |v - v'|) :=
          Finset.sum_le_sum fun st _ ↦ by
            rw [abs_sub_comm]
            exact ((isPiecewiseLipschitzOn_def _ _ _).mp
              (hR.2.2.2.2.2 s st sl)).2 i j u hu u' hu' v hv v' hv'
      _ = ((Finset.univ.erase s).card : ℝ) * L_R * (|u - u'| + |v - v'|) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · simpa only [one_mul] using
      ((isPiecewiseLipschitzOn_def _ _ _).mp (hR.2.2.2.2.2 s' s sl)).2 i j u hu u' hu' v hv v' hv'

private lemma abs_continuumPairMatrix_le_diagMult {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {u v : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) (hv : v ∈ Set.Ioc (0 : ℝ) 1) (s s' sl : S) :
    |continuumPairMatrix rPair u v s s' sl| ≤ diagMult s s' * C_R := by
  rcases (isBoundedRates_iff C_R rUni rPair).mp hR with ⟨_, _, _, _, hbP⟩
  simp only [continuumPairMatrix_apply, diagMult]; split_ifs
  · rw [abs_neg]; exact (Finset.abs_sum_le_sum_abs _ _).trans <| by
      simpa only [nsmul_eq_mul] using
        Finset.sum_le_card_nsmul _ _ C_R fun st _ ↦ hbP s st sl u hu v hv
  · simpa only [one_mul] using hbP s' s sl u hu v hv

private lemma norm_unitIocL2_le_sum_of_ae_abs {ι : Type*} (I : Finset ι) (g : UnitIocL2)
    (f : ι → UnitIocL2) (h : ∀ᵐ u ∂unitIocMeasure, |g u| ≤ ∑ i ∈ I, |f i u|) :
    ‖g‖ ≤ ∑ i ∈ I, ‖f i‖ := by
  let af (i : ι) : UnitIocL2 := (Lp.memLp (f i)).abs.toLp (fun u ↦ |f i u|)
  have haf_norm (i : ι) : ‖af i‖ = ‖f i‖ := by
    have hsq : ‖af i‖ ^ 2 = ‖f i‖ ^ 2 := by
      rw [norm_sq_unitIocL2, norm_sq_unitIocL2]
      refine integral_congr_ae ((Lp.memLp (f i)).abs.coeFn_toLp.mono fun u hu ↦ ?_)
      change (af i u) ^ 2 = (f i u) ^ 2; have hu' : af i u = |f i u| := hu; rw [hu', sq_abs]
    nlinarith [norm_nonneg (af i), norm_nonneg (f i)]
  have hsum_coe : ∀ (J : Finset ι),
      ((∑ i ∈ J, af i : UnitIocL2) : ℝ → ℝ) =ᵐ[unitIocMeasure] fun u ↦ ∑ i ∈ J, af i u := by
    classical
    intro J; induction J using Finset.induction_on with
    | empty =>
      exact (Lp.coeFn_zero ℝ 2 unitIocMeasure).mono fun u hu ↦ by
        simpa only [Finset.sum_empty, Pi.zero_apply] using hu
    | @insert a J ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (af a) (∑ i ∈ J, af i), ih] with u hadd hsum
      rw [hadd, Pi.add_apply, hsum, Finset.sum_insert ha]
  let F : UnitIocL2 := ∑ i ∈ I, af i
  have hsq : ‖g‖ ^ 2 ≤ ‖F‖ ^ 2 := by
    rw [norm_sq_unitIocL2, norm_sq_unitIocL2]
    refine integral_mono_ae ((Lp.memLp g).integrable_sq) ((Lp.memLp F).integrable_sq) ?_
    have hall : ∀ᵐ u ∂unitIocMeasure, ∀ i ∈ I, af i u = |f i u| :=
      (ae_ball_iff I.countable_toSet).mpr fun i _ ↦ (Lp.memLp (f i)).abs.coeFn_toLp
    filter_upwards [h, hsum_coe I, hall] with u hgu hFu hai
    have hFeq : F u = ∑ i ∈ I, |f i u| := hFu.trans (Finset.sum_congr rfl fun i hi ↦ hai i hi)
    rw [← sq_abs (g u), hFeq]; exact pow_le_pow_left₀ (abs_nonneg _) hgu 2
  calc ‖g‖ ≤ ‖F‖ := le_of_sq_le_sq hsq (norm_nonneg F)
    _ ≤ ∑ i ∈ I, ‖af i‖ := norm_sum_le I af
    _ = ∑ i ∈ I, ‖f i‖ := Finset.sum_congr rfl fun i _ ↦ haf_norm i

private lemma isBoundedKernelOnIoc_mul {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁ : IsBoundedKernelOnIoc K₁) (hK₂ : IsBoundedKernelOnIoc K₂) :
    IsBoundedKernelOnIoc (fun u v ↦ K₁ u v * K₂ u v) := by
  rcases hK₁ with ⟨hm₁, C₁, hC₁, hb₁⟩; rcases hK₂ with ⟨hm₂, C₂, hC₂, hb₂⟩
  exact ⟨hm₁.mul hm₂, C₁ * C₂, mul_nonneg hC₁ hC₂, fun u hu v hv ↦ by
    rw [abs_mul]; exact mul_le_mul (hb₁ u hu v hv) (hb₂ u hu v hv) (abs_nonneg _) hC₁⟩

private lemma abs_matrixStepKernel_le_one_of_le_one {N : ℕ} {GN : Matrix (Fin N) (Fin N) ℝ}
    (hGN : ∀ k l, |GN k l| ≤ 1) (u v : ℝ) : |matrixStepKernel GN u v| ≤ 1 := by
  by_cases hex : ∃ k l : Fin N, u ∈ iocCell N k ∧ v ∈ iocCell N l
  · rcases hex with ⟨k, l, hk, hl⟩; rw [matrixStepKernel_apply_of_mem GN hk hl]; exact hGN k l
  · have h0 : matrixStepKernel GN u v = 0 := by
      rw [matrixStepKernel_def]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hk : u ∈ iocCell N k
      · simp [hk, show v ∉ iocCell N l from fun hl ↦ hex ⟨k, l, hk, hl⟩]
      · simp [hk]
    rw [h0, abs_zero]; exact zero_le_one

private lemma kernelL2OpNorm_sub_detSampleKernel_mul_le_of_gridAligned {K : ℕ}
    {P : IocPartition K} {L_B C_B : ℝ} {B M : ℝ → ℝ → ℝ}
    (hB : IsPiecewiseLipschitzOn P L_B B) (hC : 0 ≤ C_B)
    (hbdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |B u v| ≤ C_B)
    (hM : IsBoundedKernelOnIoc M)
    (hMbdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |M u v| ≤ 1)
    {N : ℕ} (hN : 0 < N) (halign : IsGridAlignedPartition P N) :
    kernelL2OpNorm (fun u v ↦ (B u v - detSampleKernel B N u v) * M u v) ≤
      2 * L_B / (N : ℝ) := by
  have hL : 0 ≤ L_B := ((isPiecewiseLipschitzOn_def P L_B B).mp hB).1
  have hrhs : 0 ≤ 2 * L_B / (N : ℝ) := by positivity
  have hE : IsBoundedKernelOnIoc (fun u v ↦ (B u v - detSampleKernel B N u v) * M u v) :=
    isBoundedKernelOnIoc_mul
      ((hB.isBoundedKernelOnIoc hC hbdd).sub (isBoundedKernelOnIoc_detSampleKernel B N)) hM
  have hint_sq := integrable_sq_prod_of_isBoundedKernelOnIoc hE
  have hprod_mem : ∀ᵐ z ∂(unitIocMeasure.prod unitIocMeasure),
      z.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ z.2 ∈ Set.Ioc (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
      (ae_mem_Ioc_unitIocMeasure.mono fun u hu ↦
        ae_mem_Ioc_unitIocMeasure.mono fun v hv ↦ ⟨hu, hv⟩)
  have hhs : ∫ u, ∫ v, ((B u v - detSampleKernel B N u v) * M u v) ^ 2
      ∂unitIocMeasure ∂unitIocMeasure ≤ (2 * L_B / (N : ℝ)) ^ 2 := by
    rw [← integral_prod _ hint_sq]
    refine (integral_mono_ae hint_sq (integrable_const ((2 * L_B / (N : ℝ)) ^ 2))
      (hprod_mem.mono fun ⟨u, v⟩ ⟨hu, hv⟩ ↦ ?_)).trans_eq (by simp)
    dsimp only; rw [← sq_abs ((B u v - detSampleKernel B N u v) * M u v), abs_mul]
    have hpt : |B u v - detSampleKernel B N u v| * |M u v| ≤ 2 * L_B / (N : ℝ) :=
      (mul_le_mul (abs_sub_detSampleKernel_le_of_gridAligned hB hN halign hu hv)
        (hMbdd u hu v hv) (abs_nonneg _) hrhs).trans_eq (mul_one _)
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hpt 2
  exact (kernelL2OpNorm_le_sqrt_integral_sq hE).trans
    ((Real.sqrt_le_sqrt hhs).trans_eq (Real.sqrt_sq hrhs))

private lemma kernelL2OpNorm_sub_detSampleKernel_mul_le {K : ℕ} {P : IocPartition K}
    {L_B C_B : ℝ} {B M : ℝ → ℝ → ℝ} (hB : IsPiecewiseLipschitzOn P L_B B) (hC : 0 ≤ C_B)
    (hbdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |B u v| ≤ C_B)
    (hM : IsBoundedKernelOnIoc M)
    (hMbdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |M u v| ≤ 1)
    {N : ℕ} (hN : 0 < N) :
    kernelL2OpNorm (fun u v ↦ (B u v - detSampleKernel B N u v) * M u v) ≤
      2 * L_B / (N : ℝ) + 4 * C_B * Real.sqrt ((K : ℝ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hL : 0 ≤ L_B := ((isPiecewiseLipschitzOn_def P L_B B).mp hB).1
  have hDiff : IsBoundedKernelOnIoc (fun u v ↦ B u v - detSampleKernel B N u v) :=
    (hB.isBoundedKernelOnIoc hC hbdd).sub (isBoundedKernelOnIoc_detSampleKernel B N)
  have hE : IsBoundedKernelOnIoc (fun u v ↦ (B u v - detSampleKernel B N u v) * M u v) :=
    isBoundedKernelOnIoc_mul hDiff hM
  have hint_E := integrable_sq_prod_of_isBoundedKernelOnIoc hE
  have hint_D := integrable_sq_prod_of_isBoundedKernelOnIoc hDiff
  have hprod_mem : ∀ᵐ z ∂(unitIocMeasure.prod unitIocMeasure),
      z.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ z.2 ∈ Set.Ioc (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
      (ae_mem_Ioc_unitIocMeasure.mono fun u hu ↦
        ae_mem_Ioc_unitIocMeasure.mono fun v hv ↦ ⟨hu, hv⟩)
  have hle_D : ∫ u, ∫ v, ((B u v - detSampleKernel B N u v) * M u v) ^ 2
      ∂unitIocMeasure ∂unitIocMeasure ≤
      ∫ u, ∫ v, (B u v - detSampleKernel B N u v) ^ 2 ∂unitIocMeasure ∂unitIocMeasure := by
    rw [← integral_prod _ hint_E, ← integral_prod _ hint_D]
    refine integral_mono_ae hint_E hint_D (hprod_mem.mono fun ⟨u, v⟩ ⟨hu, hv⟩ ↦ ?_)
    dsimp only; rw [mul_pow]
    have hm2 : (M u v) ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow 2] using pow_le_pow_left₀ (abs_nonneg _) (hMbdd u hu v hv) 2
    exact (mul_le_mul_of_nonneg_left hm2 (sq_nonneg _)).trans_eq (mul_one _)
  have hD_bound : ∫ u, ∫ v, (B u v - detSampleKernel B N u v) ^ 2
      ∂unitIocMeasure ∂unitIocMeasure ≤
      4 * L_B ^ 2 / (N : ℝ) ^ 2 + 16 * C_B ^ 2 * ((K : ℝ) / (N : ℝ)) := by
    by_cases hKN : 2 * K ≤ N
    · have h1 := integral_sq_sub_detSampleKernel_le_of_two_mul_le hB hbdd hN hKN
      have hnn : 0 ≤ 16 * C_B ^ 2 * (K : ℝ) ^ 2 / (N : ℝ) ^ 2 := by positivity
      linarith [show 16 * C_B ^ 2 * (K : ℝ) / (N : ℝ) =
        16 * C_B ^ 2 * ((K : ℝ) / (N : ℝ)) by ring]
    · have hNK : (N : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * K)
      have h1le : 1 ≤ 2 * ((K : ℝ) / (N : ℝ)) := by
        rw [← mul_div_assoc]; exact ( one_le_div hNpos ).mpr hNK
      have h4C : ∫ u, ∫ v, (B u v - detSampleKernel B N u v) ^ 2
          ∂unitIocMeasure ∂unitIocMeasure ≤ 4 * C_B ^ 2 := by
        rw [← integral_prod _ hint_D]
        refine (integral_mono_ae hint_D (integrable_const (4 * C_B ^ 2))
          (hprod_mem.mono fun ⟨u, v⟩ ⟨hu, hv⟩ ↦ ?_)).trans_eq (by simp)
        dsimp only
        rcases exists_mem_iocCell hN hu with ⟨k, hk⟩
        rcases exists_mem_iocCell hN hv with ⟨l, hl⟩
        rw [detSampleKernel_apply_of_mem B hk hl]
        have habs : |B u v - B (gridPoint N k) (gridPoint N l)| ≤ 2 * C_B := by
          linarith [abs_sub (B u v) (B (gridPoint N k) (gridPoint N l)), hbdd u hu v hv,
            hbdd (gridPoint N k) (gridPoint_mem_Ioc k) (gridPoint N l) (gridPoint_mem_Ioc l)]
        exact (sq_abs _).symm.trans_le
          ((pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring))
      have hnnL : 0 ≤ 4 * L_B ^ 2 / (N : ℝ) ^ 2 := by positivity
      have hnnC : 0 ≤ C_B ^ 2 := sq_nonneg C_B
      have hnnK : 0 ≤ (K : ℝ) / (N : ℝ) := by positivity
      nlinarith
  let R : ℝ := 2 * L_B / (N : ℝ) + 4 * C_B * Real.sqrt ((K : ℝ) / (N : ℝ))
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have hR_sq : 4 * L_B ^ 2 / (N : ℝ) ^ 2 + 16 * C_B ^ 2 * ((K : ℝ) / (N : ℝ)) ≤ R ^ 2 := by
    have hA : 0 ≤ 2 * L_B / (N : ℝ) := by positivity
    have hB2 : 0 ≤ 4 * C_B * Real.sqrt ((K : ℝ) / (N : ℝ)) := by positivity
    have hsq1 : (2 * L_B / (N : ℝ)) ^ 2 = 4 * L_B ^ 2 / (N : ℝ) ^ 2 := by ring
    have hsq2 : (4 * C_B * Real.sqrt ((K : ℝ) / (N : ℝ))) ^ 2 =
        16 * C_B ^ 2 * ((K : ℝ) / (N : ℝ)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (K : ℝ) / (N : ℝ))]; ring
    dsimp only [R]; nlinarith [mul_nonneg hA hB2, hsq1, hsq2]
  exact (kernelL2OpNorm_le_sqrt_integral_sq hE).trans
    ((Real.sqrt_le_sqrt ((hle_D.trans hD_bound).trans hR_sq)).trans_eq (Real.sqrt_sq hR_nn))

private lemma norm_graphonDrift_sub_sampled_le_aux {S : Type*} [Fintype S] [DecidableEq S]
    {K_R : ℕ} {P_R : IocPartition K_R} {C_R L_R : ℝ}
    {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsBoundedKernelOnIoc G) (N : ℕ) {GN : Matrix (Fin N) (Fin N) ℝ}
    {x : GraphonStateL2 S} (hx_norm : ‖x‖ ≤ 1)
    (hx_ae : ∀ s : S, ∀ᵐ u ∂unitIocMeasure, |x s u| ≤ 1)
    {E₁ E₂ : ℝ} (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (hcell : ∀ s s' : S, ∃ f_diff : UnitIocL2,
      (f_diff : ℝ → ℝ) =ᵐ[unitIocMeasure]
        (fun u ↦ continuumUniMatrix rUni u s s' -
          detSampleFun1D (fun u' ↦ continuumUniMatrix rUni u' s s') N u) ∧
      ‖f_diff‖ ≤ diagMult s s' * E₁)
    (hK₂_bound : ∀ s s' sl : S,
      kernelL2OpNorm (fun u v ↦
        (continuumPairMatrix rPair u v s s' sl -
          detSampleKernel (fun u' v' ↦ continuumPairMatrix rPair u' v' s s' sl) N u v) *
          matrixStepKernel GN u v) ≤ diagMult s s' * E₂) :
    ‖graphonDrift rUni rPair G x -
        graphonDrift (sampledContinuumUniRates rUni N) (sampledContinuumPairRates rPair N)
          (matrixStepKernel GN) x‖ ≤
      2 * (Fintype.card S : ℝ) ^ 2 * (E₁ + E₂) +
        driftDiffGraphonConst S K_R C_R L_R *
          kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel GN u v) := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · have hcard0 : (Fintype.card S : ℝ) = 0 := by simp [Fintype.card_eq_zero]
    have hzero : ‖graphonDrift rUni rPair G x -
        graphonDrift (sampledContinuumUniRates rUni N) (sampledContinuumPairRates rPair N)
          (matrixStepKernel GN) x‖ = 0 := by
      rw [Subsingleton.elim
        (graphonDrift rUni rPair G x -
          graphonDrift (sampledContinuumUniRates rUni N) (sampledContinuumPairRates rPair N)
            (matrixStepKernel GN) x) 0, norm_zero]
    rw [hzero, driftDiffGraphonConst_def, hcard0]; simp
  have hRb := hR.isBoundedRates
  have hRs := isBoundedRates_sampledContinuum hRb N
  have hC : 0 ≤ C_R := ((isBoundedRates_iff C_R rUni rPair).mp hRb).1
  have hL : 0 ≤ L_R := ((isPiecewiseLipschitz1D_def _ _ _).mp
    (((isPiecewiseLipschitzRates_iff P_R C_R L_R rUni rPair).mp hR).2.2.2.2.1 s₀ s₀)).1
  have huni : ‖graphonUniCLM rUni x - graphonUniCLM (sampledContinuumUniRates rUni N) x‖ ≤
      2 * (Fintype.card S : ℝ) ^ 2 * E₁ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [PiLp.norm_sq_eq_of_L2]
    have hcoord (s : S) :
        ‖(graphonUniCLM rUni x - graphonUniCLM (sampledContinuumUniRates rUni N) x) s‖ ≤
          2 * (Fintype.card S : ℝ) * E₁ := by
      let f (s' : S) : UnitIocL2 := Classical.choose (hcell s s')
      have hf_spec (s' : S) := Classical.choose_spec (hcell s s')
      have hae : ∀ᵐ u ∂unitIocMeasure,
          |((graphonUniCLM rUni x - graphonUniCLM (sampledContinuumUniRates rUni N) x) s :
              ℝ → ℝ) u| ≤ ∑ s' : S, |f s' u| := by
        filter_upwards [Lp.coeFn_sub (graphonUniCLM rUni x s)
            (graphonUniCLM (sampledContinuumUniRates rUni N) x s),
          coeFn_graphonUniCLM hRb x s, coeFn_graphonUniCLM hRs x s,
          ae_all_iff.mpr hx_ae, ae_all_iff.mpr fun s' ↦ (hf_spec s').1] with u hsub h1 h2 hx hf
        change |(graphonUniCLM rUni x s -
          graphonUniCLM (sampledContinuumUniRates rUni N) x s : UnitIocL2) u| ≤ _
        rw [hsub, Pi.sub_apply, h1, h2, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)
        rw [← sub_mul, abs_mul, continuumUniMatrix_sampledContinuumUniRates, ← hf s']
        exact (mul_le_mul_of_nonneg_left (hx s') (abs_nonneg _)).trans_eq (mul_one _)
      calc ‖(graphonUniCLM rUni x - graphonUniCLM (sampledContinuumUniRates rUni N) x) s‖
          ≤ ∑ s' : S, ‖f s'‖ := norm_unitIocL2_le_sum_of_ae_abs Finset.univ _ f hae
        _ ≤ ∑ s' : S, diagMult s s' * E₁ := Finset.sum_le_sum fun s' _ ↦ (hf_spec s').2
        _ = (∑ s' : S, diagMult s s') * E₁ := (Finset.sum_mul _ _ E₁).symm
        _ ≤ 2 * (Fintype.card S : ℝ) * E₁ := mul_le_mul_of_nonneg_right (sum_diagMult_le s) hE₁
    have hc1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨s₀⟩
    have hc3 : (0 : ℝ) ≤ (Fintype.card S : ℝ) ^ 3 := by positivity
    have hpow : (Fintype.card S : ℝ) ^ 3 ≤ (Fintype.card S : ℝ) ^ 4 := by nlinarith
    calc ∑ s : S, ‖(graphonUniCLM rUni x - graphonUniCLM (sampledContinuumUniRates rUni N) x) s‖ ^ 2
        ≤ ∑ _s : S, (2 * (Fintype.card S : ℝ) * E₁) ^ 2 :=
          Finset.sum_le_sum fun s _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord s) 2
      _ = 4 * (Fintype.card S : ℝ) ^ 3 * E₁ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (2 * (Fintype.card S : ℝ) ^ 2 * E₁) ^ 2 := by nlinarith [sq_nonneg E₁]
  have hGN_ker := isBoundedKernelOnIoc_matrixStepKernel GN
  let D : ℝ → ℝ → ℝ := fun u v ↦ G u v - matrixStepKernel GN u v
  have hD : IsBoundedKernelOnIoc D := hG.sub hGN_ker
  let A : ℝ := E₂ + ((K_R + 1 : ℝ) ^ 2 * (C_R + 12 * L_R)) * kernelL2OpNorm D
  have hA : 0 ≤ A := by dsimp [A]; have := kernelL2OpNorm_nonneg D; positivity
  have hsum_x : (∑ sl : S, ‖x sl‖) ^ 2 ≤ (Fintype.card S : ℝ) := by
    calc (∑ sl : S, ‖x sl‖) ^ 2 = (∑ sl : S, ‖x sl‖ * 1) ^ 2 := by simp_rw [mul_one]
      _ ≤ (∑ sl : S, ‖x sl‖ ^ 2) * (∑ _sl : S, (1 : ℝ) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun sl ↦ ‖x sl‖) (fun _ ↦ 1)
      _ = (Fintype.card S : ℝ) * ‖x‖ ^ 2 := by simp [PiLp.norm_sq_eq_of_L2, mul_comm]
      _ ≤ (Fintype.card S : ℝ) * 1 := mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (norm_nonneg x) hx_norm 2).trans_eq (one_pow 2)) (Nat.cast_nonneg _)
      _ = (Fintype.card S : ℝ) := mul_one _
  have hpair : ‖graphonPairBilin rPair G x x -
      graphonPairBilin (sampledContinuumPairRates rPair N) (matrixStepKernel GN) x x‖ ≤
      2 * (Fintype.card S : ℝ) ^ 2 * A := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [PiLp.norm_sq_eq_of_L2]
    have hcoord (s : S) :
        ‖(graphonPairBilin rPair G x x -
            graphonPairBilin (sampledContinuumPairRates rPair N) (matrixStepKernel GN) x x) s‖ ^ 2 ≤
          4 * (Fintype.card S : ℝ) ^ 3 * A ^ 2 := by
      let K_diff (p : S × S) (u v : ℝ) : ℝ :=
        continuumPairMatrix rPair u v s p.1 p.2 * G u v -
          continuumPairMatrix (sampledContinuumPairRates rPair N) u v s p.1 p.2 *
            matrixStepKernel GN u v
      have hB_pl (p : S × S) := isPiecewiseLipschitzOn_continuumPairMatrix hR s p.1 p.2
      have hB_ker (p : S × S) : IsBoundedKernelOnIoc
          (fun u v ↦ continuumPairMatrix rPair u v s p.1 p.2) :=
        (hB_pl p).isBoundedKernelOnIoc (mul_nonneg (diagMult_nonneg s p.1) hC)
          fun u hu v hv ↦ abs_continuumPairMatrix_le_diagMult hRb hu hv s p.1 p.2
      have hBs_ker (p : S × S) : IsBoundedKernelOnIoc
          (fun u v ↦ continuumPairMatrix (sampledContinuumPairRates rPair N) u v s p.1 p.2) := by
        simpa only [continuumPairMatrix_sampledContinuumPairRates] using
          isBoundedKernelOnIoc_detSampleKernel
            (fun u' v' ↦ continuumPairMatrix rPair u' v' s p.1 p.2) N
      have hKd (p : S × S) : IsBoundedKernelOnIoc (K_diff p) :=
        (isBoundedKernelOnIoc_mul (hB_ker p) hG).sub
          (isBoundedKernelOnIoc_mul (hBs_ker p) hGN_ker)
      let f (p : S × S) : UnitIocL2 := kernelIntegralCLM (K_diff p) (hKd p) (x p.2)
      have hae : ∀ᵐ u ∂unitIocMeasure,
          |((graphonPairBilin rPair G x x -
              graphonPairBilin (sampledContinuumPairRates rPair N) (matrixStepKernel GN) x x) s :
                ℝ → ℝ) u| ≤ ∑ p : S × S, |f p u| := by
        have hint1 := ae_all_iff.mpr fun p : S × S ↦
          ae_integrable_kernel_mul _ (isBoundedKernelOnIoc_mul (hB_ker p) hG) (x p.2)
        have hint2 := ae_all_iff.mpr fun p : S × S ↦
          ae_integrable_kernel_mul _ (isBoundedKernelOnIoc_mul (hBs_ker p) hGN_ker) (x p.2)
        have hcoe_f := ae_all_iff.mpr fun p : S × S ↦
          coeFn_kernelIntegralCLM (K_diff p) (hKd p) (x p.2)
        filter_upwards [Lp.coeFn_sub (graphonPairBilin rPair G x x s)
            (graphonPairBilin (sampledContinuumPairRates rPair N) (matrixStepKernel GN) x x s),
          coeFn_graphonPairBilin hRb hG x x s, coeFn_graphonPairBilin hRs hGN_ker x x s,
          ae_all_iff.mpr hx_ae, hint1, hint2, hcoe_f] with u hsub h1 h2 hx hi1 hi2 hf
        change |(graphonPairBilin rPair G x x s -
          graphonPairBilin (sampledContinuumPairRates rPair N) (matrixStepKernel GN) x x s :
            UnitIocL2) u| ≤ _
        rw [hsub, Pi.sub_apply, h1, h2, ← Finset.sum_sub_distrib]
        have hinner (s' : S) :
            x s' u * (∫ v, (∑ sl : S, continuumPairMatrix rPair u v s s' sl * G u v * x sl v)
              ∂unitIocMeasure) -
            x s' u * (∫ v, (∑ sl : S, continuumPairMatrix (sampledContinuumPairRates rPair N)
              u v s s' sl * matrixStepKernel GN u v * x sl v) ∂unitIocMeasure) =
            x s' u * ∑ sl : S, f (s', sl) u := by
          rw [← mul_sub, integral_finsetSum Finset.univ fun sl _ ↦ hi1 (s', sl),
            integral_finsetSum Finset.univ fun sl _ ↦ hi2 (s', sl), ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun sl _ ↦ ?_
          rw [← integral_sub (hi1 (s', sl)) (hi2 (s', sl)), hf (s', sl)]
          exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by dsimp [K_diff]; ring)
        simp_rw [hinner]; rw [Fintype.sum_prod_type]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)
        rw [abs_mul]
        exact (mul_le_mul (hx s') (Finset.abs_sum_le_sum_abs _ _)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hop_p (p : S × S) : kernelL2OpNorm (K_diff p) ≤ diagMult s p.1 * A := by
        let K₁ (u v : ℝ) : ℝ := continuumPairMatrix rPair u v s p.1 p.2 * D u v
        let K₂ (u v : ℝ) : ℝ :=
          (continuumPairMatrix rPair u v s p.1 p.2 -
            detSampleKernel (fun u' v' ↦ continuumPairMatrix rPair u' v' s p.1 p.2) N u v) *
            matrixStepKernel GN u v
        have hdecomp_K : K_diff p = fun u v ↦ K₁ u v + K₂ u v := by
          ext u v
          simp only [K_diff, K₁, K₂, D, continuumPairMatrix_sampledContinuumPairRates]; ring
        have hK₁_le : kernelL2OpNorm K₁ ≤
            diagMult s p.1 * (((K_R + 1 : ℝ) ^ 2 * (C_R + 12 * L_R)) * kernelL2OpNorm D) :=
          (kernelL2OpNorm_mul_le_of_isPiecewiseLipschitzOn hD
            (mul_nonneg (diagMult_nonneg s p.1) hC) (hB_pl p)
            (fun u hu v hv ↦ abs_continuumPairMatrix_le_diagMult hRb hu hv s p.1 p.2)).trans_eq
            (by ring)
        rw [hdecomp_K]
        exact (kernelL2OpNorm_add_le (isBoundedKernelOnIoc_mul (hB_ker p) hD)
          (isBoundedKernelOnIoc_mul ((hB_ker p).sub
            (isBoundedKernelOnIoc_detSampleKernel _ N)) hGN_ker)).trans
          ((add_le_add hK₁_le (hK₂_bound s p.1 p.2)).trans_eq (by dsimp [A]; ring))
      have hnorm_le :
          ‖(graphonPairBilin rPair G x x -
              graphonPairBilin (sampledContinuumPairRates rPair N) (matrixStepKernel GN) x x) s‖ ≤
            (2 * (Fintype.card S : ℝ) * A) * ∑ sl : S, ‖x sl‖ := by
        calc ‖(graphonPairBilin rPair G x x -
                graphonPairBilin (sampledContinuumPairRates rPair N) (matrixStepKernel GN) x x) s‖
            ≤ ∑ p : S × S, ‖f p‖ := norm_unitIocL2_le_sum_of_ae_abs Finset.univ _ f hae
          _ ≤ ∑ p : S × S, (diagMult s p.1 * A) * ‖x p.2‖ :=
              Finset.sum_le_sum fun p _ ↦ (norm_kernelIntegralCLM_apply_le (hKd p) (x p.2)).trans
                (mul_le_mul_of_nonneg_right (hop_p p) (norm_nonneg _))
          _ = ((∑ s' : S, diagMult s s') * A) * ∑ sl : S, ‖x sl‖ := by
              rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ ≤ (2 * (Fintype.card S : ℝ) * A) * ∑ sl : S, ‖x sl‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sum_diagMult_le s) hA)
                (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      calc ‖(graphonPairBilin rPair G x x -
              graphonPairBilin (sampledContinuumPairRates rPair N) (matrixStepKernel GN) x x) s‖ ^ 2
          ≤ ((2 * (Fintype.card S : ℝ) * A) * ∑ sl : S, ‖x sl‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ = 4 * (Fintype.card S : ℝ) ^ 2 * A ^ 2 * (∑ sl : S, ‖x sl‖) ^ 2 := by ring
        _ ≤ 4 * (Fintype.card S : ℝ) ^ 2 * A ^ 2 * (Fintype.card S : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_x (by positivity)
        _ = 4 * (Fintype.card S : ℝ) ^ 3 * A ^ 2 := by ring
    calc ∑ s : S, ‖(graphonPairBilin rPair G x x -
            graphonPairBilin (sampledContinuumPairRates rPair N) (matrixStepKernel GN) x x) s‖ ^ 2
        ≤ ∑ _s : S, 4 * (Fintype.card S : ℝ) ^ 3 * A ^ 2 :=
          Finset.sum_le_sum fun s _ ↦ hcoord s
      _ = (2 * (Fintype.card S : ℝ) ^ 2 * A) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsplit : graphonDrift rUni rPair G x -
      graphonDrift (sampledContinuumUniRates rUni N) (sampledContinuumPairRates rPair N)
        (matrixStepKernel GN) x =
      (graphonUniCLM rUni x - graphonUniCLM (sampledContinuumUniRates rUni N) x) +
        (graphonPairBilin rPair G x x -
          graphonPairBilin (sampledContinuumPairRates rPair N) (matrixStepKernel GN) x x) := by
    simp only [graphonDrift_apply]; abel
  rw [hsplit]
  have htri := norm_add_le
    (graphonUniCLM rUni x - graphonUniCLM (sampledContinuumUniRates rUni N) x)
    (graphonPairBilin rPair G x x -
      graphonPairBilin (sampledContinuumPairRates rPair N) (matrixStepKernel GN) x x)
  have hrhs_eq : 2 * (Fintype.card S : ℝ) ^ 2 * E₁ + 2 * (Fintype.card S : ℝ) ^ 2 * A =
      2 * (Fintype.card S : ℝ) ^ 2 * (E₁ + E₂) +
        driftDiffGraphonConst S K_R C_R L_R * kernelL2OpNorm D := by
    dsimp [A]; rw [driftDiffGraphonConst_def]; ring
  linarith

/-! ### 4. Sharp `L²` Drift Discretization and Graphon Difference Bounds -/

/-- **General `L²` drift difference bound**: for arbitrary `K_R`-breakpoint piecewise Lipschitz
continuum rates `rUni, rPair`, any bounded measurable kernel `G`, any `[-1, 1]`-valued matrix `GN`,
and any `x : GraphonStateL2 S` with `‖x‖ ≤ 1` and `|x s u| ≤ 1` a.e., the `L²` difference between
`graphonDrift` and its `N`-grid sampled counterpart is bounded by
`O(1 / N + √(K_R / N) + ‖|G - G^N‖|)`. -/
theorem norm_graphonDrift_sub_sampled_le {S : Type*} [Fintype S] [DecidableEq S]
    {K_R : ℕ} {P_R : IocPartition K_R} {C_R L_R : ℝ}
    {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsBoundedKernelOnIoc G)
    {N : ℕ} (hN : 0 < N) {GN : Matrix (Fin N) (Fin N) ℝ} (hGN : ∀ k l, |GN k l| ≤ 1)
    {x : GraphonStateL2 S} (hx_norm : ‖x‖ ≤ 1)
    (hx_ae : ∀ s : S, ∀ᵐ u ∂unitIocMeasure, |x s u| ≤ 1) :
    ‖graphonDrift rUni rPair G x -
        graphonDrift (sampledContinuumUniRates rUni N) (sampledContinuumPairRates rPair N)
          (matrixStepKernel GN) x‖ ≤
      driftDiffLipConst S L_R / (N : ℝ) +
        driftDiffJumpConst S C_R * Real.sqrt ((K_R : ℝ) / (N : ℝ)) +
        driftDiffGraphonConst S K_R C_R L_R *
          kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel GN u v) := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · have hcard0 : (Fintype.card S : ℝ) = 0 := by simp [Fintype.card_eq_zero]
    rw [Subsingleton.elim (graphonDrift rUni rPair G x - _) 0, norm_zero,
      driftDiffLipConst_def, driftDiffJumpConst_def, driftDiffGraphonConst_def, hcard0]; simp
  have hRb := hR.isBoundedRates
  have hC : 0 ≤ C_R := ((isBoundedRates_iff C_R rUni rPair).mp hRb).1
  have hL : 0 ≤ L_R := ((isPiecewiseLipschitz1D_def _ _ _).mp
    (((isPiecewiseLipschitzRates_iff P_R C_R L_R rUni rPair).mp hR).2.2.2.2.1 s₀ s₀)).1
  refine (norm_graphonDrift_sub_sampled_le_aux hR hG N hx_norm hx_ae
    (E₁ := L_R / (N : ℝ) + 2 * C_R * Real.sqrt ((K_R : ℝ) / (N : ℝ)))
    (E₂ := 2 * L_R / (N : ℝ) + 4 * C_R * Real.sqrt ((K_R : ℝ) / (N : ℝ)))
    (by positivity) (by positivity)
    (fun s s' ↦ by
      let g : ℝ → ℝ := fun u ↦ continuumUniMatrix rUni u s s'
      have hg : IsPiecewiseLipschitz1D P_R (diagMult s s' * L_R) g :=
        isPiecewiseLipschitz1D_continuumUniMatrix hR s s'
      have hgm := hg.aestronglyMeasurable
      have hgbdd : ∀ᵐ u ∂unitIocMeasure, ‖g u‖ ≤ diagMult s s' * C_R :=
        ae_mem_Ioc_unitIocMeasure.mono fun u hu ↦ by
          rw [Real.norm_eq_abs]; exact abs_continuumUniMatrix_le_diagMult hRb hu s s'
      refine ⟨toUnitIocL2 g hgm _ hgbdd - vecStepL2 (detSampleVec g N), ?_, ?_⟩
      · filter_upwards [Lp.coeFn_sub (toUnitIocL2 g hgm _ hgbdd) (vecStepL2 (detSampleVec g N)),
          coeFn_toUnitIocL2 g hgm _ hgbdd, coeFn_vecStepL2 (detSampleVec g N)] with u hs h1 h2
        rw [hs, Pi.sub_apply, h1, h2, detSampleFun1D_apply]
      · exact (norm_toUnitIocL2_sub_vecStepL2_detSampleVec_le hg hgm
          (mul_nonneg (diagMult_nonneg s s') hC)
          (fun u hu ↦ abs_continuumUniMatrix_le_diagMult hRb hu s s') hgbdd hN).trans_eq (by ring))
    (fun s s' sl ↦
      (kernelL2OpNorm_sub_detSampleKernel_mul_le
        (isPiecewiseLipschitzOn_continuumPairMatrix hR s s' sl)
        (mul_nonneg (diagMult_nonneg s s') hC)
        (fun u hu v hv ↦ abs_continuumPairMatrix_le_diagMult hRb hu hv s s' sl)
        (isBoundedKernelOnIoc_matrixStepKernel GN)
        (fun u _ v _ ↦ abs_matrixStepKernel_le_one_of_le_one hGN u v) hN).trans_eq
        (by ring))).trans_eq ?_
  rw [driftDiffLipConst_def, driftDiffJumpConst_def]; ring

/-- **Grid-aligned `L²` drift difference bound**: when `IsGridAlignedPartition P_R N` holds
(in particular for globally Lipschitz rates `K_R = 0` via
`isGridAlignedPartition_trivialIocPartition`), the `√(K_R / N)` jump term vanishes and the `L²`
drift difference achieves the exact `O(1 / N + ‖|G - G^N‖|)` scaling. -/
theorem norm_graphonDrift_sub_sampled_le_of_gridAligned {S : Type*} [Fintype S] [DecidableEq S]
    {K_R : ℕ} {P_R : IocPartition K_R} {C_R L_R : ℝ}
    {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsBoundedKernelOnIoc G)
    {N : ℕ} (hN : 0 < N) (halign : IsGridAlignedPartition P_R N)
    {GN : Matrix (Fin N) (Fin N) ℝ} (hGN : ∀ k l, |GN k l| ≤ 1)
    {x : GraphonStateL2 S} (hx_norm : ‖x‖ ≤ 1)
    (hx_ae : ∀ s : S, ∀ᵐ u ∂unitIocMeasure, |x s u| ≤ 1) :
    ‖graphonDrift rUni rPair G x -
        graphonDrift (sampledContinuumUniRates rUni N) (sampledContinuumPairRates rPair N)
          (matrixStepKernel GN) x‖ ≤
      driftDiffLipConst S L_R / (N : ℝ) +
        driftDiffGraphonConst S K_R C_R L_R *
          kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel GN u v) := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · have hcard0 : (Fintype.card S : ℝ) = 0 := by simp [Fintype.card_eq_zero]
    rw [Subsingleton.elim (graphonDrift rUni rPair G x - _) 0, norm_zero,
      driftDiffLipConst_def, driftDiffGraphonConst_def, hcard0]; simp
  have hRb := hR.isBoundedRates
  have hC : 0 ≤ C_R := ((isBoundedRates_iff C_R rUni rPair).mp hRb).1
  have hL : 0 ≤ L_R := ((isPiecewiseLipschitz1D_def _ _ _).mp
    (((isPiecewiseLipschitzRates_iff P_R C_R L_R rUni rPair).mp hR).2.2.2.2.1 s₀ s₀)).1
  refine (norm_graphonDrift_sub_sampled_le_aux hR hG N hx_norm hx_ae
    (E₁ := L_R / (N : ℝ)) (E₂ := 2 * L_R / (N : ℝ)) (by positivity) (by positivity)
    (fun s s' ↦ by
      let g : ℝ → ℝ := fun u ↦ continuumUniMatrix rUni u s s'
      have hg : IsPiecewiseLipschitz1D P_R (diagMult s s' * L_R) g :=
        isPiecewiseLipschitz1D_continuumUniMatrix hR s s'
      have hgm := hg.aestronglyMeasurable
      have hgbdd : ∀ᵐ u ∂unitIocMeasure, ‖g u‖ ≤ diagMult s s' * C_R :=
        ae_mem_Ioc_unitIocMeasure.mono fun u hu ↦ by
          rw [Real.norm_eq_abs]; exact abs_continuumUniMatrix_le_diagMult hRb hu s s'
      refine ⟨toUnitIocL2 g hgm _ hgbdd - vecStepL2 (detSampleVec g N), ?_, ?_⟩
      · filter_upwards [Lp.coeFn_sub (toUnitIocL2 g hgm _ hgbdd) (vecStepL2 (detSampleVec g N)),
          coeFn_toUnitIocL2 g hgm _ hgbdd, coeFn_vecStepL2 (detSampleVec g N)] with u hs h1 h2
        rw [hs, Pi.sub_apply, h1, h2, detSampleFun1D_apply]
      · exact (norm_toUnitIocL2_sub_vecStepL2_detSampleVec_le_of_gridAligned hg hgm hgbdd hN
          halign).trans_eq (by ring))
    (fun s s' sl ↦
      (kernelL2OpNorm_sub_detSampleKernel_mul_le_of_gridAligned
        (isPiecewiseLipschitzOn_continuumPairMatrix hR s s' sl)
        (mul_nonneg (diagMult_nonneg s s') hC)
        (fun u hu v hv ↦ abs_continuumPairMatrix_le_diagMult hRb hu hv s s' sl)
        (isBoundedKernelOnIoc_matrixStepKernel GN)
        (fun u _ v _ ↦ abs_matrixStepKernel_le_one_of_le_one hGN u v) hN halign).trans_eq
        (by ring))).trans_eq ?_
  rw [driftDiffLipConst_def]; ring

private lemma ae_abs_configStepL2_le_one {N : ℕ} {S : Type*} [DecidableEq S]
    (σ : Fin N → S) (s : S) : ∀ᵐ u ∂unitIocMeasure, |configStepL2 σ s u| ≤ 1 := by
  rw [configStepL2_apply]
  refine (coeFn_vecStepL2 (fun k ↦ configIndicator σ k s)).mono fun u hu ↦ ?_
  rw [hu]
  by_cases hex : ∃ k : Fin N, u ∈ iocCell N k
  · rcases hex with ⟨k, hk⟩
    rw [vecStepFun_apply_of_mem _ hk, abs_of_nonneg (configIndicator_nonneg σ k s)]
    exact configIndicator_le_one σ k s
  · push Not at hex
    rw [show vecStepFun (fun k ↦ configIndicator σ k s) u = 0 from
      Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hex k) _, abs_zero]
    exact zero_le_one

/-- Specialization of `norm_graphonDrift_sub_sampled_le` to a discrete particle configuration
`σ : Fin N → S` via `discreteDriftL2_eq_graphonDrift_sampled`. -/
theorem norm_graphonDrift_sub_discreteDriftL2_config_le {S : Type*} [Fintype S] [DecidableEq S]
    {K_R : ℕ} {P_R : IocPartition K_R} {C_R L_R : ℝ}
    {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsBoundedKernelOnIoc G)
    {N : ℕ} (hN : 0 < N) {GN : Matrix (Fin N) (Fin N) ℝ} (hGN : ∀ k l, |GN k l| ≤ 1)
    (σ : Fin N → S) :
    ‖graphonDrift rUni rPair G (configStepL2 σ) -
        discreteDriftL2 (sampleUniRates rUni N) (samplePairRates rPair N) GN
          (configIndicator σ)‖ ≤
      driftDiffLipConst S L_R / (N : ℝ) +
        driftDiffJumpConst S C_R * Real.sqrt ((K_R : ℝ) / (N : ℝ)) +
        driftDiffGraphonConst S K_R C_R L_R *
          kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel GN u v) := by
  rw [discreteDriftL2_eq_graphonDrift_sampled hN hR.isBoundedRates GN (configIndicator σ),
    ← configStepL2_def]
  exact norm_graphonDrift_sub_sampled_le hR hG hN hGN (norm_configStepL2 hN σ).le
    (ae_abs_configStepL2_le_one σ)

/-- Specialization of `norm_graphonDrift_sub_sampled_le_of_gridAligned` to a discrete particle
configuration `σ : Fin N → S` via `discreteDriftL2_eq_graphonDrift_sampled`. -/
theorem norm_graphonDrift_sub_discreteDriftL2_config_le_of_gridAligned {S : Type*} [Fintype S]
    [DecidableEq S] {K_R : ℕ} {P_R : IocPartition K_R} {C_R L_R : ℝ}
    {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsBoundedKernelOnIoc G)
    {N : ℕ} (hN : 0 < N) (halign : IsGridAlignedPartition P_R N)
    {GN : Matrix (Fin N) (Fin N) ℝ} (hGN : ∀ k l, |GN k l| ≤ 1)
    (σ : Fin N → S) :
    ‖graphonDrift rUni rPair G (configStepL2 σ) -
        discreteDriftL2 (sampleUniRates rUni N) (samplePairRates rPair N) GN
          (configIndicator σ)‖ ≤
      driftDiffLipConst S L_R / (N : ℝ) +
        driftDiffGraphonConst S K_R C_R L_R *
          kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel GN u v) := by
  rw [discreteDriftL2_eq_graphonDrift_sampled hN hR.isBoundedRates GN (configIndicator σ),
    ← configStepL2_def]
  exact norm_graphonDrift_sub_sampled_le_of_gridAligned hR hG hN halign hGN
    (norm_configStepL2 hN σ).le (ae_abs_configStepL2_le_one σ)

/-! ### 5. Directional-Derivative `L¹` Integral Corollaries -/

/-- State-summed `L¹((0, 1])` bound `∑ s : S, ∫ v, |D y s v| ≤ √|S| * ‖D‖ * ‖y‖` for any continuous
linear operator `D : GraphonStateL2 S →L[ℝ] GraphonStateL2 S`. -/
theorem sum_integral_abs_clm_apply_le {S : Type*} [Fintype S]
    (D : GraphonStateL2 S →L[ℝ] GraphonStateL2 S) (y : GraphonStateL2 S) :
    ∑ s : S, ∫ v, |D y s v| ∂unitIocMeasure ≤
      Real.sqrt (Fintype.card S : ℝ) * ‖D‖ * ‖y‖ := by
  have h1 : ∑ s : S, ∫ v, |D y s v| ∂unitIocMeasure ≤ ∑ s : S, ‖D y s‖ :=
    Finset.sum_le_sum fun s _ ↦ integral_abs_le_norm_unitIocL2 (D y s)
  have hsq : (∑ s : S, ‖D y s‖) ^ 2 ≤ (Real.sqrt (Fintype.card S : ℝ) * ‖D y‖) ^ 2 := by
    calc (∑ s : S, ‖D y s‖) ^ 2 = (∑ s : S, ‖D y s‖ * 1) ^ 2 := by simp_rw [mul_one]
      _ ≤ (∑ s : S, ‖D y s‖ ^ 2) * (∑ _s : S, (1 : ℝ) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s ↦ ‖D y s‖) (fun _ ↦ 1)
      _ = (Real.sqrt (Fintype.card S : ℝ) * ‖D y‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), PiLp.norm_sq_eq_of_L2]; simp [mul_comm]
  have h2 : ∑ s : S, ‖D y s‖ ≤ Real.sqrt (Fintype.card S : ℝ) * ‖D y‖ :=
    le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  calc ∑ s : S, ∫ v, |D y s v| ∂unitIocMeasure
      ≤ Real.sqrt (Fintype.card S : ℝ) * ‖D y‖ := h1.trans h2
    _ ≤ Real.sqrt (Fintype.card S : ℝ) * (‖D‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (D.le_opNorm y) (Real.sqrt_nonneg _)
    _ = Real.sqrt (Fintype.card S : ℝ) * ‖D‖ * ‖y‖ := by ring

/-- Directional-derivative `L¹` integral bound for bounded linear maps `D` on general
`K_R`-breakpoint rate partitions. -/
theorem sum_integral_abs_apply_graphonDrift_sub_le {S : Type*} [Fintype S] [DecidableEq S]
    {K_R : ℕ} {P_R : IocPartition K_R} {C_R L_R : ℝ}
    {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsBoundedKernelOnIoc G)
    {N : ℕ} (hN : 0 < N) {GN : Matrix (Fin N) (Fin N) ℝ} (hGN : ∀ k l, |GN k l| ≤ 1)
    {x : GraphonStateL2 S} (hx_norm : ‖x‖ ≤ 1)
    (hx_ae : ∀ s : S, ∀ᵐ u ∂unitIocMeasure, |x s u| ≤ 1)
    (D : GraphonStateL2 S →L[ℝ] GraphonStateL2 S) :
    ∑ s : S, ∫ v, |D (graphonDrift rUni rPair G x -
        graphonDrift (sampledContinuumUniRates rUni N) (sampledContinuumPairRates rPair N)
          (matrixStepKernel GN) x) s v| ∂unitIocMeasure ≤
      Real.sqrt (Fintype.card S : ℝ) * ‖D‖ *
        (driftDiffLipConst S L_R / (N : ℝ) +
          driftDiffJumpConst S C_R * Real.sqrt ((K_R : ℝ) / (N : ℝ)) +
          driftDiffGraphonConst S K_R C_R L_R *
            kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel GN u v)) :=
  (sum_integral_abs_clm_apply_le D _).trans <|
    mul_le_mul_of_nonneg_left (norm_graphonDrift_sub_sampled_le hR hG hN hGN hx_norm hx_ae)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg D))

/-- Grid-aligned directional-derivative `L¹` integral bound with `O(1 / N + ‖|G - G^N‖|)`
scaling. -/
theorem sum_integral_abs_apply_graphonDrift_sub_le_of_gridAligned {S : Type*} [Fintype S]
    [DecidableEq S] {K_R : ℕ} {P_R : IocPartition K_R} {C_R L_R : ℝ}
    {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsBoundedKernelOnIoc G)
    {N : ℕ} (hN : 0 < N) (halign : IsGridAlignedPartition P_R N)
    {GN : Matrix (Fin N) (Fin N) ℝ} (hGN : ∀ k l, |GN k l| ≤ 1)
    {x : GraphonStateL2 S} (hx_norm : ‖x‖ ≤ 1)
    (hx_ae : ∀ s : S, ∀ᵐ u ∂unitIocMeasure, |x s u| ≤ 1)
    (D : GraphonStateL2 S →L[ℝ] GraphonStateL2 S) :
    ∑ s : S, ∫ v, |D (graphonDrift rUni rPair G x -
        graphonDrift (sampledContinuumUniRates rUni N) (sampledContinuumPairRates rPair N)
          (matrixStepKernel GN) x) s v| ∂unitIocMeasure ≤
      Real.sqrt (Fintype.card S : ℝ) * ‖D‖ *
        (driftDiffLipConst S L_R / (N : ℝ) +
          driftDiffGraphonConst S K_R C_R L_R *
            kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel GN u v)) :=
  (sum_integral_abs_clm_apply_le D _).trans <|
    mul_le_mul_of_nonneg_left
      (norm_graphonDrift_sub_sampled_le_of_gridAligned hR hG hN halign hGN hx_norm hx_ae)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg D))

/-- Configuration specialization of `sum_integral_abs_apply_graphonDrift_sub_le` at
`configStepL2 σ` against `discreteDriftL2`. -/
theorem sum_integral_abs_apply_graphonDrift_sub_discreteDriftL2_config_le {S : Type*} [Fintype S]
    [DecidableEq S] {K_R : ℕ} {P_R : IocPartition K_R} {C_R L_R : ℝ}
    {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsBoundedKernelOnIoc G)
    {N : ℕ} (hN : 0 < N) {GN : Matrix (Fin N) (Fin N) ℝ} (hGN : ∀ k l, |GN k l| ≤ 1)
    (σ : Fin N → S) (D : GraphonStateL2 S →L[ℝ] GraphonStateL2 S) :
    ∑ s : S, ∫ v, |D (graphonDrift rUni rPair G (configStepL2 σ) -
        discreteDriftL2 (sampleUniRates rUni N) (samplePairRates rPair N) GN
          (configIndicator σ)) s v| ∂unitIocMeasure ≤
      Real.sqrt (Fintype.card S : ℝ) * ‖D‖ *
        (driftDiffLipConst S L_R / (N : ℝ) +
          driftDiffJumpConst S C_R * Real.sqrt ((K_R : ℝ) / (N : ℝ)) +
          driftDiffGraphonConst S K_R C_R L_R *
            kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel GN u v)) :=
  (sum_integral_abs_clm_apply_le D _).trans <|
    mul_le_mul_of_nonneg_left (norm_graphonDrift_sub_discreteDriftL2_config_le hR hG hN hGN σ)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg D))

/-- Grid-aligned configuration specialization of
`sum_integral_abs_apply_graphonDrift_sub_le_of_gridAligned` at `configStepL2 σ` against
`discreteDriftL2`. -/
theorem sum_integral_abs_apply_graphonDrift_sub_discreteDriftL2_config_le_of_gridAligned
    {S : Type*} [Fintype S] [DecidableEq S] {K_R : ℕ} {P_R : IocPartition K_R} {C_R L_R : ℝ}
    {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsBoundedKernelOnIoc G)
    {N : ℕ} (hN : 0 < N) (halign : IsGridAlignedPartition P_R N)
    {GN : Matrix (Fin N) (Fin N) ℝ} (hGN : ∀ k l, |GN k l| ≤ 1)
    (σ : Fin N → S) (D : GraphonStateL2 S →L[ℝ] GraphonStateL2 S) :
    ∑ s : S, ∫ v, |D (graphonDrift rUni rPair G (configStepL2 σ) -
        discreteDriftL2 (sampleUniRates rUni N) (samplePairRates rPair N) GN
          (configIndicator σ)) s v| ∂unitIocMeasure ≤
      Real.sqrt (Fintype.card S : ℝ) * ‖D‖ *
        (driftDiffLipConst S L_R / (N : ℝ) +
          driftDiffGraphonConst S K_R C_R L_R *
            kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel GN u v)) :=
  (sum_integral_abs_clm_apply_le D _).trans <|
    mul_le_mul_of_nonneg_left
      (norm_graphonDrift_sub_discreteDriftL2_config_le_of_gridAligned hR hG hN halign hGN σ)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg D))

end Papers.arxiv_2405_08623
