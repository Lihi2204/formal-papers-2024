module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuto Miyatake, Kaoru Irie, Takeru Matsuda,
"Quantifying uncertainty in the numerical integration of evolution equations based on Bayesian
isotonic regression", arXiv:2411.08338 (v1), https://arxiv.org/abs/2411.08338. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2411_08338.GibbsFiberBounds

import Mathlib.Probability.Distributions.Gamma

/-!
# Algorithm 1 Gibbs Sampler, $O(n^2)$ Recurrences, and Posterior Invariance

This module formalizes Section 2.3.2 (Algorithm 1 and Remark 6) of Yuto Miyatake, Kaoru Irie,
and Takeru Matsuda, *"Quantifying uncertainty in the numerical integration of evolution equations
based on Bayesian isotonic regression"* (`arXiv:2411.08338v1`, `Bayes_v1.tex`, lines 576–620):

1. **$O(n^2)$ recursive updates for $k_{i,j}$ and suffix precisions (Remark 6)**:
   `etaPosLikePrec_last`, `etaPosLikePrec_castSucc`, `etaPosShift_zero_eq`, and
   `etaPosShift_succ_step`.
2. **Single-coordinate Gibbs updates and full Algorithm 1 sweep stationarity**:
   `finTenUniformMeasure`, `sCoordUpdate`, `etaUpdate`, `nuUpdate`, `tauUpdate`, `xiUpdate`,
   `lamUpdate`, `gibbsSweepKernel`, `isMarkovKernel_gibbsSweepKernel`, `invariant_gibbsSweepKernel`,
   `tauZeroConditional_ne_tauPosConditional`, and the non-vacuous joint witness
   `exists_mixtureGibbs_witness`.

## Formalization notes

- **Algorithm 1 line 10 target index (`Bayes_v1.tex`, line 593, `arXiv:2411.08338v1`)**:
  Line 10 of Algorithm 1 prints `\tau_1^{(t)} \sim P(\tau_j \mid \eta_j^{(t)}, \nu_j^{(t)})`
  for $j = 2, \dots, n$, writing $\tau_1$ instead of $\tau_j$ on the left-hand side (and omitting
  $\lambda$). The conditionals of $\tau_0$ ($\mathrm{GIG}(2\nu_0, (\eta_0 - \log \gamma^2)^2,
  \tfrac{1}{2})$) and $\tau_j$ ($\mathrm{GIG}(2\nu_j, \eta_j^2 / \lambda, 0)$) are distinct even at
  matched parameters (`tauZeroConditional_ne_tauPosConditional`); updating coordinate `τ j` leaves
  `augmentedPosteriorMeasure γSq z` invariant (`invariant_gibbsSweepKernel`).

## References

* Y. Miyatake, K. Irie, and T. Matsuda, *"Quantifying uncertainty in the numerical integration
  of evolution equations based on Bayesian isotonic regression"*, `arXiv:2411.08338v1` (2024),
  Section 2.3.2, Algorithm 1, and Remark 6 (`Bayes_v1.tex`,
  lines 576–620).
-/

public section

namespace Papers.arxiv_2411_08338

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Remark 6 $O(n^2)$ recursive updates for $k_{i,j}$ and suffix precisions -/

section Remark6Recurrences

/-- Base case of the suffix precision recursion (`Bayes_v1.tex`, lines 604–609): at the final
observation index $j = n - 1$, $\sum_{i=j}^n v_{s_i}^{-2} = v_{s_{n-1}}^{-2}$. -/
theorem etaPosLikePrec_last {n : ℕ} (s : Fin (n + 1) → Fin 10) :
    etaPosLikePrec s (Fin.last n) = (omoriVar (s (Fin.last n)))⁻¹ := by
  have hIci : Finset.Ici (Fin.last n) = {Fin.last n} := by
    ext i
    simp
  rw [etaPosLikePrec_def, hIci, Finset.sum_singleton]

/-- Backward recursion for the suffix precision sum (`Bayes_v1.tex`, lines 604–609):
$\sum_{i=j}^n v_{s_i}^{-2} = v_{s_j}^{-2} + \sum_{i=j+1}^n v_{s_i}^{-2}$. -/
theorem etaPosLikePrec_castSucc {n : ℕ} (s : Fin (n + 1) → Fin 10) (j : Fin n) :
    etaPosLikePrec s j.castSucc =
      (omoriVar (s j.castSucc))⁻¹ + etaPosLikePrec s j.succ := by
  rw [etaPosLikePrec_def, etaPosLikePrec_def]
  have hmem : j.castSucc ∈ Finset.Ici j.castSucc := Finset.mem_Ici.mpr le_rfl
  rw [← Finset.add_sum_erase _ _ hmem]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  cases i with
  | mk ival _ =>
    cases j with
    | mk jval _ =>
      simp only [Finset.mem_erase, ne_eq, Finset.mem_Ici, Fin.ext_iff, Fin.le_def,
        Fin.val_castSucc]
      change ival ≠ jval ∧ jval ≤ ival ↔ jval + 1 ≤ ival
      omega

/-- At index $j = 0$, the shift $k_{i,0}$ coincides with `etaZeroShift z s η i`. -/
theorem etaPosShift_zero_eq {n : ℕ} [NeZero n] (z : Fin n → ℝ) (s : Fin n → Fin 10)
    (η : Fin n → ℝ) (i : Fin n) :
    etaPosShift z s η i 0 = etaZeroShift z s η i := by
  rw [etaPosShift_def, etaZeroShift_def]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext l
  simp only [Finset.mem_erase, ne_eq, Finset.mem_Iic, Finset.mem_filter, Fin.ext_iff, Fin.val_zero]
  omega

/-- $O(1)$-per-entry recurrence for $k_{i,j}$ (`Bayes_v1.tex`, Remark 6, lines 605–609):
for $j + 1 \le i$, $k_{i, j+1} = k_{i, j} - \eta_j + \eta_{j+1}$, allowing all $k_{i,j}$
($1 \le j \le i \le n$) to be computed in $O(n^2)$ operations per Gibbs sweep. -/
theorem etaPosShift_succ_step {n : ℕ} (z : Fin (n + 1) → ℝ) (s : Fin (n + 1) → Fin 10)
    (η : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (j : Fin n) (hle : j.succ ≤ i) :
    etaPosShift z s η i j.succ =
      etaPosShift z s η i j.castSucc - η j.castSucc + η j.succ := by
  have hmem1 : j.succ ∈ Finset.Iic i := Finset.mem_Iic.mpr hle
  have hmem0 : j.castSucc ∈ Finset.Iic i :=
    Finset.mem_Iic.mpr (le_trans (Fin.castSucc_lt_succ (i := j)).le hle)
  have hsum1 := eq_sub_of_add_eq' (Finset.add_sum_erase (Finset.Iic i) η hmem1)
  have hsum0 := eq_sub_of_add_eq' (Finset.add_sum_erase (Finset.Iic i) η hmem0)
  rw [etaPosShift_def, etaPosShift_def, hsum1, hsum0]
  ring

end Remark6Recurrences

/-! ### 2. Single-coordinate Gibbs kernels, Algorithm 1 sweep, and stationarity -/

section Algorithm1Sweep

/-- Uniform categorical probability measure on `Fin 10`, used as the null-fiber fallback in
Algorithm 1 line 4 (`s_i` update). -/
noncomputable def finTenUniformMeasure : Measure (Fin 10) :=
  ((10 : ℝ≥0∞)⁻¹) • Measure.count

theorem isProbabilityMeasure_finTenUniformMeasure :
    IsProbabilityMeasure finTenUniformMeasure where
  measure_univ := by
    rw [finTenUniformMeasure, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Single-coordinate Gibbs update kernel for $s_i$ (`Algorithm 1`, line 587). -/
noncomputable def sCoordUpdate {n : ℕ} (γSq : ℝ) (z : Fin n → ℝ) (i : Fin n) :
    Kernel (GibbsState n) (GibbsState n) :=
  coordGibbsKernel (sCoordEquiv n i) Measure.count finTenUniformMeasure
    (augmentedPosteriorDensity γSq z) (measurable_augmentedPosteriorDensity γSq z)

/-- Single-coordinate Gibbs update kernel for $\eta_j$ (`Algorithm 1`, lines 588–589). -/
noncomputable def etaUpdate {n : ℕ} (γSq : ℝ) (z : Fin n → ℝ) (j : Fin n) :
    Kernel (GibbsState n) (GibbsState n) :=
  coordGibbsKernel (ηCoordEquiv n j) volume (gaussianReal 0 1)
    (augmentedPosteriorDensity γSq z) (measurable_augmentedPosteriorDensity γSq z)

/-- Single-coordinate Gibbs update kernel for $\nu_j$ (`Algorithm 1`, lines 590 & 592). -/
noncomputable def nuUpdate {n : ℕ} (γSq : ℝ) (z : Fin n → ℝ) (j : Fin n) :
    Kernel (GibbsState n) (GibbsState n) :=
  coordGibbsKernel (νCoordEquiv n j) volume (gammaMeasure 1 1)
    (augmentedPosteriorDensity γSq z) (measurable_augmentedPosteriorDensity γSq z)

/-- Single-coordinate Gibbs update kernel for $\tau_j$ (`Algorithm 1`, lines 591 & 593). -/
noncomputable def tauUpdate {n : ℕ} (γSq : ℝ) (z : Fin n → ℝ) (j : Fin n) :
    Kernel (GibbsState n) (GibbsState n) :=
  coordGibbsKernel (τCoordEquiv n j) volume (gammaMeasure 1 1)
    (augmentedPosteriorDensity γSq z) (measurable_augmentedPosteriorDensity γSq z)

/-- Single-coordinate Gibbs update kernel for $\xi$ (`Algorithm 1`, line 594). -/
noncomputable def xiUpdate {n : ℕ} (γSq : ℝ) (z : Fin n → ℝ) :
    Kernel (GibbsState n) (GibbsState n) :=
  coordGibbsKernel (ξCoordEquiv n) volume (gammaMeasure 1 1)
    (augmentedPosteriorDensity γSq z) (measurable_augmentedPosteriorDensity γSq z)

/-- Single-coordinate Gibbs update kernel for $\lambda$ (`Algorithm 1`, line 595). -/
noncomputable def lamUpdate {n : ℕ} (γSq : ℝ) (z : Fin n → ℝ) :
    Kernel (GibbsState n) (GibbsState n) :=
  coordGibbsKernel (lamCoordEquiv n) volume (gammaMeasure 1 1)
    (augmentedPosteriorDensity γSq z) (measurable_augmentedPosteriorDensity γSq z)

private lemma invariant_sCoordUpdate {n : ℕ} (γSq : ℝ) (z : Fin n → ℝ) (i : Fin n) :
    (sCoordUpdate γSq z i).Invariant (augmentedPosteriorMeasure γSq z) := by
  have : SigmaFinite (gibbsRefMeasure n) := sigmaFinite_gibbsRefMeasure n
  have : SigmaFinite (sRestMeasure n i) := sigmaFinite_sRestMeasure n i
  have : IsProbabilityMeasure finTenUniformMeasure := isProbabilityMeasure_finTenUniformMeasure
  rw [sCoordUpdate, augmentedPosteriorMeasure_def]
  exact invariant_coordGibbsKernel (gibbsRefMeasure n) (sRestMeasure n i) Measure.count
    finTenUniformMeasure (sCoordEquiv n i) (measurePreserving_sCoordEquiv n i)
    (augmentedPosteriorDensity γSq z) (measurable_augmentedPosteriorDensity γSq z)
    (ae_of_all _ fun a ↦ by
      rw [lintegral_count, tsum_fintype]
      refine ENNReal.sum_ne_top.mpr fun k _ ↦ ?_
      by_cases hpos : ((sCoordEquiv n i).symm (a, k)).toLatent.IsPos
      · rw [augmentedPosteriorDensity_of_isPos hpos]
        exact ENNReal.ofReal_ne_top
      · rw [augmentedPosteriorDensity_of_not_isPos hpos]
        exact ENNReal.zero_ne_top)

private lemma invariant_etaUpdate {n : ℕ} [NeZero n] (γSq : ℝ) (z : Fin n → ℝ) (j : Fin n) :
    (etaUpdate γSq z j).Invariant (augmentedPosteriorMeasure γSq z) := by
  have : SigmaFinite (gibbsRefMeasure n) := sigmaFinite_gibbsRefMeasure n
  have : SigmaFinite (ηRestMeasure n j) := sigmaFinite_ηRestMeasure n j
  rw [etaUpdate, augmentedPosteriorMeasure_def]
  exact invariant_coordGibbsKernel (gibbsRefMeasure n) (ηRestMeasure n j) volume
    (gaussianReal 0 1) (ηCoordEquiv n j) (measurePreserving_ηCoordEquiv n j)
    (augmentedPosteriorDensity γSq z) (measurable_augmentedPosteriorDensity γSq z)
    (ae_lintegral_ηCoord_ne_top γSq z j)

private lemma invariant_nuUpdate {n : ℕ} [NeZero n] (γSq : ℝ) (z : Fin n → ℝ) (j : Fin n) :
    (nuUpdate γSq z j).Invariant (augmentedPosteriorMeasure γSq z) := by
  have : SigmaFinite (gibbsRefMeasure n) := sigmaFinite_gibbsRefMeasure n
  have : SigmaFinite (νRestMeasure n j) := sigmaFinite_νRestMeasure n j
  have : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  rw [nuUpdate, augmentedPosteriorMeasure_def]
  exact invariant_coordGibbsKernel (gibbsRefMeasure n) (νRestMeasure n j) volume
    (gammaMeasure 1 1) (νCoordEquiv n j) (measurePreserving_νCoordEquiv n j)
    (augmentedPosteriorDensity γSq z) (measurable_augmentedPosteriorDensity γSq z)
    (ae_lintegral_νCoord_ne_top γSq z j)

private lemma invariant_tauUpdate {n : ℕ} [NeZero n] (γSq : ℝ) (z : Fin n → ℝ) (j : Fin n) :
    (tauUpdate γSq z j).Invariant (augmentedPosteriorMeasure γSq z) := by
  have : SigmaFinite (gibbsRefMeasure n) := sigmaFinite_gibbsRefMeasure n
  have : SigmaFinite (τRestMeasure n j) := sigmaFinite_τRestMeasure n j
  have : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  rw [tauUpdate, augmentedPosteriorMeasure_def]
  exact invariant_coordGibbsKernel (gibbsRefMeasure n) (τRestMeasure n j) volume
    (gammaMeasure 1 1) (τCoordEquiv n j) (measurePreserving_τCoordEquiv n j)
    (augmentedPosteriorDensity γSq z) (measurable_augmentedPosteriorDensity γSq z)
    (ae_lintegral_τCoord_ne_top γSq z j)

private lemma invariant_xiUpdate {n : ℕ} (γSq : ℝ) (z : Fin n → ℝ) :
    (xiUpdate γSq z).Invariant (augmentedPosteriorMeasure γSq z) := by
  have : SigmaFinite (gibbsRefMeasure n) := sigmaFinite_gibbsRefMeasure n
  have : SigmaFinite (ξRestMeasure n) := sigmaFinite_ξRestMeasure n
  have : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  rw [xiUpdate, augmentedPosteriorMeasure_def]
  exact invariant_coordGibbsKernel (gibbsRefMeasure n) (ξRestMeasure n) volume
    (gammaMeasure 1 1) (ξCoordEquiv n) (measurePreserving_ξCoordEquiv n)
    (augmentedPosteriorDensity γSq z) (measurable_augmentedPosteriorDensity γSq z)
    (ae_lintegral_ξCoord_ne_top γSq z)

private lemma invariant_lamUpdate {n : ℕ} [NeZero n] (γSq : ℝ) (z : Fin n → ℝ) :
    (lamUpdate γSq z).Invariant (augmentedPosteriorMeasure γSq z) := by
  have : SigmaFinite (gibbsRefMeasure n) := sigmaFinite_gibbsRefMeasure n
  have : SigmaFinite (ξRestMeasure n) := sigmaFinite_ξRestMeasure n
  have : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  rw [lamUpdate, augmentedPosteriorMeasure_def]
  exact invariant_coordGibbsKernel (gibbsRefMeasure n) (ξRestMeasure n) volume
    (gammaMeasure 1 1) (lamCoordEquiv n) (measurePreserving_lamCoordEquiv n)
    (augmentedPosteriorDensity γSq z) (measurable_augmentedPosteriorDensity γSq z)
    (ae_lintegral_lamCoord_ne_top γSq z)

/-- Full single-iteration Gibbs sweep transition kernel (`Bayes_v1.tex`, Algorithm 1, lines
587–595), updating sequentially:
1. $s_1, \dots, s_n$,
2. $\eta_1$, then $\eta_j$ for $j = 2, \dots, n$,
3. $\nu_1$, then $\tau_1$,
4. $\nu_j$ for $j = 2, \dots, n$, then $\tau_j$ for $j = 2, \dots, n$,
5. $\xi$, then $\lambda$. -/
noncomputable def gibbsSweepKernel {n : ℕ} [NeZero n] (γSq : ℝ) (z : Fin n → ℝ) :
    Kernel (GibbsState n) (GibbsState n) :=
  let posIdx : List (Fin n) := (List.finRange n).filter (fun j : Fin n ↦ 0 < j.val)
  composeKernelList
    ((List.finRange n).map (sCoordUpdate γSq z) ++
      [etaUpdate γSq z 0] ++
      posIdx.map (etaUpdate γSq z) ++
      [nuUpdate γSq z 0, tauUpdate γSq z 0] ++
      posIdx.map (nuUpdate γSq z) ++
      posIdx.map (tauUpdate γSq z) ++
      [xiUpdate γSq z, lamUpdate γSq z])

/-- **Algorithm 1 Markov property**: `gibbsSweepKernel γSq z` is a genuine Markov transition
kernel on `GibbsState n`. -/
theorem isMarkovKernel_gibbsSweepKernel {n : ℕ} [NeZero n] (γSq : ℝ) (z : Fin n → ℝ) :
    IsMarkovKernel (gibbsSweepKernel γSq z) := by
  have : IsProbabilityMeasure finTenUniformMeasure := isProbabilityMeasure_finTenUniformMeasure
  have : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  refine isMarkovKernel_composeKernelList _ fun κ hκ ↦ ?_
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hκ
  rcases hκ with (((((⟨i, _, rfl⟩ | rfl) | ⟨j, _, rfl⟩) | (rfl | rfl)) | ⟨j, _, rfl⟩) |
    ⟨j, _, rfl⟩) | (rfl | rfl)
  · rw [sCoordUpdate]; exact isMarkovKernel_coordGibbsKernel _ _ _ _ _
  · rw [etaUpdate]; exact isMarkovKernel_coordGibbsKernel _ _ _ _ _
  · rw [etaUpdate]; exact isMarkovKernel_coordGibbsKernel _ _ _ _ _
  · rw [nuUpdate]; exact isMarkovKernel_coordGibbsKernel _ _ _ _ _
  · rw [tauUpdate]; exact isMarkovKernel_coordGibbsKernel _ _ _ _ _
  · rw [nuUpdate]; exact isMarkovKernel_coordGibbsKernel _ _ _ _ _
  · rw [tauUpdate]; exact isMarkovKernel_coordGibbsKernel _ _ _ _ _
  · rw [xiUpdate]; exact isMarkovKernel_coordGibbsKernel _ _ _ _ _
  · rw [lamUpdate]; exact isMarkovKernel_coordGibbsKernel _ _ _ _ _

/-- **Main stationarity theorem for Algorithm 1 (`Bayes_v1.tex`, Section 2.3.2)**: a full Gibbs
sweep `gibbsSweepKernel γSq z` preserves the joint augmented posterior measure
`augmentedPosteriorMeasure γSq z`. -/
theorem invariant_gibbsSweepKernel {n : ℕ} [NeZero n] (γSq : ℝ) (z : Fin n → ℝ) :
    (gibbsSweepKernel γSq z).Invariant (augmentedPosteriorMeasure γSq z) := by
  refine invariant_composeKernelList _ fun κ hκ ↦ ?_
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hκ
  rcases hκ with (((((⟨i, _, rfl⟩ | rfl) | ⟨j, _, rfl⟩) | (rfl | rfl)) | ⟨j, _, rfl⟩) |
    ⟨j, _, rfl⟩) | (rfl | rfl)
  · exact invariant_sCoordUpdate γSq z i
  · exact invariant_etaUpdate γSq z 0
  · exact invariant_etaUpdate γSq z j
  · exact invariant_nuUpdate γSq z 0
  · exact invariant_tauUpdate γSq z 0
  · exact invariant_nuUpdate γSq z j
  · exact invariant_tauUpdate γSq z j
  · exact invariant_xiUpdate γSq z
  · exact invariant_lamUpdate γSq z

/-- **Algorithm 1 line 10 counterexample (`Bayes_v1.tex`, line 593, Erratum 7)**: line 10 of
Algorithm 1 prints `τ_1^{(t)} ~ P(τ_j | η_j^{(t)}, ν_j^{(t)})` for `j = 2, ..., n`, updating
`τ_1` (`τ 0`) from the conditional distribution of `τ_j` (with `λ` also omitted on line 10)
instead of updating `τ_j`. Even at matched valid parameters `γ^2 = 1`, `η = (1, 1)`, `ν = (1, 1)`,
`τ = (1, 1)`, `ξ = 1`, `λ = 1`, the true `τ_0`-conditional `GIG(2, 1, 1/2)` and the
`τ_1`-conditional `GIG(2, 1, 0)` cannot agree on both `τ = 1` and `τ = 2` (their density ratio
differs by a factor of `2^{-1/2}`), whereas the repaired update `tauUpdate γSq z j` on `τ j`
is invariant for `augmentedPosteriorMeasure γSq z` (`invariant_gibbsSweepKernel`). -/
theorem tauZeroConditional_ne_tauPosConditional :
    let γSq : ℝ := 1
    let r : Fin 2 → ℝ := ![0, 0]
    let ηVec : Fin 2 → ℝ := ![1, 1]
    let u : ShrinkageLatent 2 := { ν := ![1, 1], τ := ![1, 1], ξ := 1, lam := 1 }
    0 < γSq ∧
      Real.log γSq < ηVec 0 ∧
      0 < ηVec 1 ∧
      u.IsPos ∧
      (∀ τ : ℝ,
        exactJointPosteriorKernel γSq r ηVec (u.withTau 0 τ) /
            (∫ y, exactJointPosteriorKernel γSq r ηVec (u.withTau 0 y)) =
          gigPDFReal (1 / 2) 2 1 τ) ∧
      (∀ τ : ℝ,
        exactJointPosteriorKernel γSq r ηVec (u.withTau 1 τ) /
            (∫ y, exactJointPosteriorKernel γSq r ηVec (u.withTau 1 y)) =
          gigPDFReal 0 2 1 τ) ∧
      (gigPDFReal (1 / 2) 2 1 1 ≠ gigPDFReal 0 2 1 1 ∨
        gigPDFReal (1 / 2) 2 1 2 ≠ gigPDFReal 0 2 1 2) ∧
      (tauUpdate γSq ![0, 0] 1).Invariant (augmentedPosteriorMeasure γSq ![0, 0]) := by
  intro γSq r ηVec u
  have hu : u.IsPos := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, one_pos, one_pos⟩ <;> fin_cases i <;> exact one_pos
  have hη : ∀ j : Fin 2, 0 < (j : ℕ) → 0 ≤ ηVec j := fun j _ ↦ by
    fin_cases j <;> norm_num [ηVec]
  have h0 : ∀ τ : ℝ,
      exactJointPosteriorKernel γSq r ηVec (u.withTau 0 τ) /
          (∫ y, exactJointPosteriorKernel γSq r ηVec (u.withTau 0 y)) =
        gigPDFReal (1 / 2) 2 1 τ := fun τ ↦ by
    simpa [γSq, ηVec, u, Matrix.cons_val_zero] using
      conditionalPosterior_tau_zero (n := 2) (γSq := γSq) (r := r) (η := ηVec) (u := u)
        (by norm_num [γSq, ηVec]) hη hu τ
  have h1 : ∀ τ : ℝ,
      exactJointPosteriorKernel γSq r ηVec (u.withTau 1 τ) /
          (∫ y, exactJointPosteriorKernel γSq r ηVec (u.withTau 1 y)) =
        gigPDFReal 0 2 1 τ := fun τ ↦ by
    simpa [γSq, ηVec, u, Matrix.cons_val_one] using
      conditionalPosterior_tau_pos (n := 2) (γSq := γSq) (r := r) (η := ηVec) (u := u)
        (j := 1) (by decide) (by norm_num [γSq, ηVec]) hη (by norm_num [ηVec]) hu τ
  refine ⟨one_pos, by norm_num [γSq, ηVec], by norm_num [ηVec], hu, h0, h1, ?_,
    invariant_tauUpdate γSq ![0, 0] 1⟩
  rw [← not_and_or]
  rintro ⟨heq1, heq2⟩
  have hpos1a : 0 < gigPDFReal (1 / 2) 2 1 1 := gigPDFReal_pos (1 / 2) two_pos one_pos one_pos
  have hpos1b : 0 < gigPDFReal 0 2 1 1 := gigPDFReal_pos 0 two_pos one_pos one_pos
  have hrat :
      gigPDFReal (1 / 2) 2 1 2 / gigPDFReal (1 / 2) 2 1 1 =
        gigPDFReal 0 2 1 2 / gigPDFReal 0 2 1 1 := by
    rw [heq1, heq2]
  rw [gigPDFReal_of_pos (1 / 2) two_pos one_pos two_pos,
    gigPDFReal_of_pos (1 / 2) two_pos one_pos one_pos,
    gigPDFReal_of_pos 0 two_pos one_pos two_pos,
    gigPDFReal_of_pos 0 two_pos one_pos one_pos] at hrat
  have hnc1 : gigNormConst (1 / 2) 2 1 ≠ 0 := (gigNormConst_pos (1 / 2) two_pos one_pos).ne'
  have hnc0 : gigNormConst 0 2 1 ≠ 0 := (gigNormConst_pos 0 two_pos one_pos).ne'
  rw [div_div_div_cancel_right₀ hnc1, div_div_div_cancel_right₀ hnc0] at hrat
  have hexp_pos : 0 < Real.exp (-(2 * 2 + 1 / 2) / 2) / Real.exp (-(2 * 1 + 1 / 1) / 2) := by
    positivity
  have hrat' : (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) = (2 : ℝ) ^ ((0 : ℝ) - 1) := by
    simp only [Real.one_rpow, one_mul] at hrat
    have hmul : (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) *
          (Real.exp (-(2 * 2 + 1 / 2) / 2) / Real.exp (-(2 * 1 + 1 / 1) / 2)) =
        (2 : ℝ) ^ ((0 : ℝ) - 1) *
          (Real.exp (-(2 * 2 + 1 / 2) / 2) / Real.exp (-(2 * 1 + 1 / 1) / 2)) := by
      simpa [mul_div_assoc] using hrat
    exact mul_right_cancel₀ hexp_pos.ne' hmul
  have hpow_ne : (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) ≠ (2 : ℝ) ^ ((0 : ℝ) - 1) := by
    intro hpow
    have hinj := (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective hpow
    norm_num at hinj
  exact hpow_ne hrat'

/-- Non-vacuous joint domain witness for `n = 2` (`Bayes_v1.tex`, Section 2.3): exhibits an
augmented state `x : GibbsState 2` and noise level `γSq = 1` with strictly positive joint
posterior kernel density, monotone variance readout (`gibbsVarianceReadout x 0 ≤ ... x 1`),
and an invariant Markov Gibbs sweep `gibbsSweepKernel 1 z`. -/
theorem exists_mixtureGibbs_witness :
    let z : Fin 2 → ℝ := ![0, 0]
    let x : GibbsState 2 :=
      (![3, 3], ![1, 1], ![1, 1], ![1, 1], 1, 1)
    0 < augmentedMixturePosteriorKernel 1 z x.s x.η x.toLatent ∧
      gibbsVarianceReadout x 0 ≤ gibbsVarianceReadout x 1 ∧
      IsMarkovKernel (gibbsSweepKernel 1 z) ∧
      (gibbsSweepKernel 1 z).Invariant (augmentedPosteriorMeasure 1 z) := by
  intro z x
  refine ⟨?_, ?_, isMarkovKernel_gibbsSweepKernel 1 z, invariant_gibbsSweepKernel 1 z⟩
  · rw [augmentedMixturePosteriorKernel_def, augmentedMixtureLikelihood_def,
      shrinkagePriorPDFReal_def]
    refine mul_pos (Finset.prod_pos fun i _ ↦ mul_pos (omoriWeight_pos _)
      (gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr (omoriVar_pos _)).ne'))
      (mul_pos (Finset.prod_pos fun j _ ↦ ?_)
        (mul_pos (gammaPDFReal_pos (by norm_num) (by simp [x]) (by simp [x]))
          (gammaPDFReal_pos (by norm_num) zero_lt_one (by simp [x]))))
    rw [shrinkageStepPriorPDFReal_def]
    fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte, x, GibbsState.η_mk, GibbsState.ν_mk,
        GibbsState.τ_mk, GibbsState.toLatent_ν, GibbsState.toLatent_τ,
        Matrix.cons_val_zero, Real.log_one]
      have hv1 : (1 : ℝ).toNNReal ≠ 0 := by simp
      rw [truncatedNormalPDFReal_Ici_self 0 hv1 1, ite_eq_left zero_le_one]
      exact mul_pos (mul_pos (mul_pos two_pos (gaussianPDFReal_pos 0 _ 1 hv1))
        (gammaPDFReal_pos zero_lt_one zero_lt_one zero_lt_one))
        (gammaPDFReal_pos (by norm_num) zero_lt_one zero_lt_one)
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, x, GibbsState.η_mk,
        GibbsState.ν_mk, GibbsState.τ_mk, GibbsState.lam_mk, GibbsState.toLatent_ν,
        GibbsState.toLatent_τ, GibbsState.toLatent_lam, Matrix.cons_val_one,
        Matrix.cons_val_zero, one_mul]
      have hv1 : (1 : ℝ).toNNReal ≠ 0 := by simp
      rw [truncatedNormalPDFReal_Ici_self 0 hv1 1, ite_eq_left zero_le_one]
      exact mul_pos (mul_pos (mul_pos two_pos (gaussianPDFReal_pos 0 _ 1 hv1))
        (gammaPDFReal_pos (by norm_num) zero_lt_one zero_lt_one))
        (gammaPDFReal_pos (by norm_num) zero_lt_one zero_lt_one)
  · have hmono := (monotone_gibbsVarianceReadout_of_nonneg x zero_lt_one
      (by simp [x]) fun j hj ↦ by
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
        · simp at hj
        · simp [x]).2
    exact hmono (by decide)

end Algorithm1Sweep

end Papers.arxiv_2411_08338

end
