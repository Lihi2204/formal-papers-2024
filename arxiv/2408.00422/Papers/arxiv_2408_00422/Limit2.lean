module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edith J. Zhang, James Scott, Qiang Du, Mason A. Porter,
"Ginzburg--Landau Functionals in the Large-Graph Limit", arXiv:2408.00422 (v8),
https://arxiv.org/abs/2408.00422. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.CalculusOfVariations.FilterGamma
public import Papers.arxiv_2408_00422.CutNorm
public import Papers.arxiv_2408_00422.Limit1
public import Papers.arxiv_2408_00422.ProductYoungMeasures

import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2408_00422.Prohorov
import Papers.arxiv_2408_00422.ValadierBinary

/-!
# Limit (2): Large-Graph Total Variation Limit `TV^{W_n} →_Γ TV^W`

This module formalizes Section 5.2 ("Limit (2): TV^{W_n} Γ→ TV^W") of Zhang--Scott--Du--Porter
(*Ginzburg--Landau Functionals in the Large-Graph Limit*, `arXiv:2408.00422v8`), establishing:

1. **Cut-norm convergence of `graphonFunctional`**:
   - Uniform `L¹` boundedness of nonnegative kernels converging in cut norm
     (`l1_bdd_of_tendstoCutNorm_nonneg`).
   - Joint narrow + cut-norm convergence `graphonFunctional (W_n n) f (ν n).toFun →
     graphonFunctional W f ν₀.toFun` on `BoundedYoungMeasure ℝ unitMeasure R` under a uniform
     `L¹` bound (or nonnegativity of `W_n`), both for `f : ℝ × ℝ →ᵇ ℝ` and for arbitrary
     continuous `f : ℝ × ℝ → ℝ` via `clamp2DBCF`.
   - Joint narrow + cut-norm convergence on full `YoungMeasureSpace ℝ unitMeasure` for uniformly
     `L^∞`-bounded kernels `W_n` (`graphonFunctional_tendsto_of_bounded_Linf`), corresponding to
     Braides--Cicalese--Ruf's theorem.
2. **`Γ`-convergence of general nonlocal functionals (`I_n →_Γ I`)**:
   - `tendstoGamma_graphonFunctional` and `tendstoGammaFilter_graphonFunctional` on
     `YoungMeasureSpace ℝ unitMeasure`, as well as `tendstoGamma_graphonFunctional_bounded` on
     `BoundedYoungMeasure ℝ unitMeasure R`.
3. **`Γ`-convergence of graph and graphon total variation (`TV^{W_n} →_Γ TV^W`)**:
   - `tendstoGamma_graphonTV` on `YoungMeasureSpace ℝ unitMeasure` via `tvClampedBCF` and
     closedness of `IsBinaryYoungMeasure`.
   - `tendstoGamma_stepGraphTV` and `tendstoGamma_stepGraphTV_nonneg` on
     `BoundedYoungMeasure ℝ unitMeasure R` (`1 ≤ R`) for the discrete step-graph total variation
     functional `stepTVFunctional`, using binary Valadier recovery for the `limsup` bound.
4. **Compactness of sublevel sets for `graphTVScaled`**:
   - `exists_subseq_tendstoNarrowly_of_graphTVScaled_lt`, extracting a binary step-graph sequence
     and a narrowly convergent subsequence to a binary Young measure via Prohorov's theorem.

## Main declarations

- `Papers.arxiv_2408_00422.tvClampedBCF`, `Papers.arxiv_2408_00422.clamp2DBCF`,
  `Papers.arxiv_2408_00422.graphonFunctional_tvClampedBCF_of_isBinary`,
  `Papers.arxiv_2408_00422.graphonFunctional_clamp2DBCF_of_isBoundedYoungMeasure`.
- `Papers.arxiv_2408_00422.l1_bdd_of_tendstoCutNorm_nonneg`,
  `Papers.arxiv_2408_00422.graphonFunctional_tendsto_of_boundedYoungMeasure`,
  `Papers.arxiv_2408_00422.graphonFunctional_tendsto_of_boundedYoungMeasure_nonneg`,
  `Papers.arxiv_2408_00422.graphonFunctional_tendsto_of_boundedYoungMeasure_continuous`,
  `Papers.arxiv_2408_00422.graphonFunctional_tendsto_of_boundedYoungMeasure_continuous_nonneg`,
  `Papers.arxiv_2408_00422.graphonFunctional_tendsto_of_bounded_Linf`.
- `Papers.arxiv_2408_00422.tendstoGamma_graphonFunctional`,
  `Papers.arxiv_2408_00422.tendstoGammaFilter_graphonFunctional`,
  `Papers.arxiv_2408_00422.tendstoGamma_graphonFunctional_bounded`,
  `Papers.arxiv_2408_00422.tendstoGammaFilter_graphonFunctional_bounded`,
  `Papers.arxiv_2408_00422.tendstoGamma_graphonFunctional_bounded_nonneg`.
- `Papers.arxiv_2408_00422.tendstoGamma_graphonTV`,
  `Papers.arxiv_2408_00422.tendstoGammaFilter_graphonTV`,
  `Papers.arxiv_2408_00422.stepTVFunctional`,
  `Papers.arxiv_2408_00422.tendstoGamma_stepGraphTV`,
  `Papers.arxiv_2408_00422.tendstoGammaFilter_stepGraphTV`,
  `Papers.arxiv_2408_00422.tendstoGamma_stepGraphTV_nonneg`.
- `Papers.arxiv_2408_00422.exists_subseq_tendstoNarrowly_of_graphTVScaled_lt`.

## Source correspondence

Corresponds to `GL-reformatted-v8-clean-arXiv.tex`
(`arXiv:2408.00422v8`), Section 5.2 (`\label{sec: limit (2)}`, lines 698–734):
- Lines 700–715 (`I_n \gamra I`): `graphonFunctional_tendsto_of_bounded_Linf`,
  `tendstoGamma_graphonFunctional`, `tendstoGammaFilter_graphonFunctional`,
  `tendstoGamma_graphonFunctional_bounded`.
- Lines 718–724 (`TV^{W_n} \gamra TV^W`): `tvClampedBCF`, `tendstoGamma_graphonTV`,
  `stepTVFunctional`, `tendstoGamma_stepGraphTV`, `tendstoGamma_stepGraphTV_nonneg`.
- Lines 727–733 (Compactness Proposition):
  `exists_subseq_tendstoNarrowly_of_graphTVScaled_lt`.

## Source notes

- In lines 708–715, the source writes `f ∈ C^b((0, 1)^2)` while integrating `f(λ, μ)` over `ℝ^2`
  in lines 702–703 (as in lines 705 and 821); we take `f : ℝ × ℝ →ᵇ ℝ`. The `L^∞` kernel bound
  `|W_n n| ≤ M_W` matches the dense graph/graphon hypothesis (`W_n →_□ W ∈ W₀`).
- In lines 718–724, `f(s, t) = |s - t|` is unbounded on `ℝ^2` and `TV^W` enforces binary support
  `{-1, 1}` with factor `2`; we clamp via `tvClampedBCF` on `{-1, 1}^2` and match `graphTVScaled`
  for `stepTVFunctional`.
- In lines 727–733, compactness from `graphTVScaled (m n) (A n) (u n) < M` and `0 < m n` holds
  without needing cut-norm convergence of `A n` or `0 < M`.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2408_00422

section ClampedTestFunctions

/-- Bounded continuous surrogate `(λ, μ) ↦ |clampVal 1 λ - clampVal 1 μ|` agreeing with
`|λ - μ|` on `[-1, 1]^2`, used to evaluate `graphonTV` via bounded continuous pairings. -/
noncomputable def tvClampedBCF : ℝ × ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun q : ℝ × ℝ ↦ |clampVal 1 q.1 - clampVal 1 q.2|)
    (((continuous_clampVal 1).comp continuous_fst).sub
      ((continuous_clampVal 1).comp continuous_snd)).abs
    2 fun q ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      have h1 : |clampVal 1 q.1| ≤ 1 := abs_clampVal_le zero_le_one q.1
      have h2 : |clampVal 1 q.2| ≤ 1 := abs_clampVal_le zero_le_one q.2
      linarith [abs_sub (clampVal 1 q.1) (clampVal 1 q.2)]

/-- Pointwise evaluation of `tvClampedBCF`. -/
@[simp]
theorem tvClampedBCF_apply (q : ℝ × ℝ) :
    tvClampedBCF q = |clampVal 1 q.1 - clampVal 1 q.2| := rfl

/-- On any binary Young measure `ν`, `graphonFunctional W (fun q ↦ |q.1 - q.2|) ν` agrees with
`graphonFunctional W tvClampedBCF ν`. -/
theorem graphonFunctional_tvClampedBCF_of_isBinary (W : ℝ → ℝ → ℝ) {ν : ℝ → Measure ℝ}
    (hν : IsBinaryYoungMeasure ν) :
    graphonFunctional W (fun q ↦ |q.1 - q.2|) ν = graphonFunctional W tvClampedBCF ν := by
  rw [graphonFunctional_def, graphonFunctional_def]
  have hae : ∀ᵐ p : ℝ × ℝ ∂unitProdMeasure,
      ν p.1 ({-1, 1} : Set ℝ)ᶜ = 0 ∧ ν p.2 ({-1, 1} : Set ℝ)ᶜ = 0 :=
    ((Measure.quasiMeasurePreserving_fst (μ := unitMeasure) (ν := unitMeasure)).ae hν.2).and
      ((Measure.quasiMeasurePreserving_snd (μ := unitMeasure) (ν := unitMeasure)).ae hν.2)
  refine integral_congr_ae (hae.mono fun p ⟨hp1, hp2⟩ ↦ ?_)
  dsimp only
  have := hν.1.isProbabilityMeasure p.1
  have := hν.1.isProbabilityMeasure p.2
  have hq : ∀ᵐ q : ℝ × ℝ ∂((ν p.1).prod (ν p.2)),
      |q.1 - q.2| = tvClampedBCF q := by
    have hq1 : ∀ᵐ s ∂(ν p.1), s = -1 ∨ s = 1 := by
      rw [ae_iff]
      convert hp1 using 2
      ext a
      simp [not_or]
    have hq2 : ∀ᵐ t ∂(ν p.2), t = -1 ∨ t = 1 := by
      rw [ae_iff]
      convert hp2 using 2
      ext a
      simp [not_or]
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := ν p.1) (ν := ν p.2)).ae hq1
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := ν p.1) (ν := ν p.2)).ae hq2
    filter_upwards [h1, h2] with q h1q h2q
    have hm1 : q.1 ∈ Set.Icc (-1 : ℝ) 1 := by
      rcases h1q with h | h <;> rw [h] <;> norm_num
    have hm2 : q.2 ∈ Set.Icc (-1 : ℝ) 1 := by
      rcases h2q with h | h <;> rw [h] <;> norm_num
    rw [tvClampedBCF_apply, clampVal_eq_self hm1, clampVal_eq_self hm2]
  rw [integral_congr_ae hq]

/-- Clamping both coordinates to `[-R, R]` turns any continuous `f : ℝ × ℝ → ℝ` into a bounded
continuous function agreeing with `f` on `[-R, R]^2`. -/
noncomputable def clamp2DBCF {R : ℝ} (hR : 0 ≤ R) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ℝ × ℝ →ᵇ ℝ :=
  let hbdd : BddAbove ((fun q : ℝ × ℝ ↦ |f q|) '' (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)) :=
    ((isCompact_Icc.prod isCompact_Icc).image hf.abs).bddAbove
  let M : ℝ := sSup ((fun q : ℝ × ℝ ↦ |f q|) '' (Set.Icc (-R) R ×ˢ Set.Icc (-R) R))
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun q : ℝ × ℝ ↦ f (clampVal R q.1, clampVal R q.2))
    (hf.comp (((continuous_clampVal R).comp continuous_fst).prodMk
      ((continuous_clampVal R).comp continuous_snd)))
    M fun q ↦ by
      simpa only [Real.norm_eq_abs] using
        le_csSup hbdd ⟨(clampVal R q.1, clampVal R q.2),
          ⟨clampVal_mem_Icc hR q.1, clampVal_mem_Icc hR q.2⟩, rfl⟩

/-- Pointwise evaluation of `clamp2DBCF`. -/
@[simp]
theorem clamp2DBCF_apply {R : ℝ} (hR : 0 ≤ R) {f : ℝ × ℝ → ℝ} (hf : Continuous f) (q : ℝ × ℝ) :
    clamp2DBCF hR hf q = f (clampVal R q.1, clampVal R q.2) := rfl

/-- On `[-R, R]^2`, `clamp2DBCF hR hf` agrees with `f`. -/
theorem clamp2DBCF_eq_of_mem_Icc {R : ℝ} (hR : 0 ≤ R) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {q : ℝ × ℝ} (hq : q ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R) :
    clamp2DBCF hR hf q = f q := by
  rw [clamp2DBCF_apply, clampVal_eq_self hq.1, clampVal_eq_self hq.2]

/-- On any `ν : BoundedYoungMeasure ℝ unitMeasure R`, `graphonFunctional W f ν.toFun` agrees with
`graphonFunctional W (clamp2DBCF ν.isBounded.nonneg hf) ν.toFun`. -/
theorem graphonFunctional_clamp2DBCF_of_isBoundedYoungMeasure (W : ℝ → ℝ → ℝ) {R : ℝ}
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) (ν : BoundedYoungMeasure ℝ unitMeasure R) :
    graphonFunctional W f ν.toFun =
      graphonFunctional W (clamp2DBCF ν.isBounded.nonneg hf) ν.toFun := by
  rw [graphonFunctional_def, graphonFunctional_def]
  have hae := ae_prod_mem_Icc_of_isBoundedYoungMeasure ν.isBounded ν.isBounded
  refine integral_congr_ae (hae.mono fun p hp ↦ ?_)
  dsimp only
  rw [prodYoungMeasure_apply] at hp
  have hq : (fun q ↦ f q) =ᵐ[(ν.toFun p.1).prod (ν.toFun p.2)]
      fun q ↦ clamp2DBCF ν.isBounded.nonneg hf q :=
    hp.mono fun q hq ↦ (clamp2DBCF_eq_of_mem_Icc ν.isBounded.nonneg hf hq).symm
  rw [integral_congr_ae hq]

end ClampedTestFunctions

section CutNormHelpers

private lemma exists_upper_bound_of_tendsto {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    ∃ C : ℝ, ∀ n, u n ≤ C := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hu 1 zero_lt_one
  refine ⟨max (L + 1) (∑ k ∈ Finset.range N, |u k|), fun n ↦ ?_⟩
  by_cases hn : n < N
  · have hle : u n ≤ ∑ k ∈ Finset.range N, |u k| :=
      (le_abs_self (u n)).trans
        (Finset.single_le_sum (fun k _ ↦ abs_nonneg (u k)) (Finset.mem_range.2 hn))
    exact hle.trans (le_max_right _ _)
  · have hge : N ≤ n := Nat.le_of_not_lt hn
    have hlt := hN n hge
    rw [Real.dist_eq, abs_sub_lt_iff] at hlt
    exact (by linarith : u n ≤ L + 1).trans (le_max_left _ _)

private lemma integrable_uncurry_mul_youngPairing {W : ℝ → ℝ → ℝ}
    (hW : Integrable (Function.uncurry W) unitProdMeasure) {ν : ℝ → Measure ℝ}
    (hν : IsYoungMeasure ν) (f : ℝ × ℝ →ᵇ ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ W p.1 p.2 * youngPairing (prodYoungMeasure ν ν p) f)
      unitProdMeasure := by
  have hprod := IsYoungMeasure.prod_self hν
  have hsm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ youngPairing (prodYoungMeasure ν ν p) f)
      unitProdMeasure :=
    (hprod.stronglyMeasurable_youngPairing f.continuous.stronglyMeasurable).aestronglyMeasurable
  have hbdd : ∀ᵐ p ∂unitProdMeasure, |youngPairing (prodYoungMeasure ν ν p) f| ≤ ‖f‖ :=
    .of_forall fun p ↦ by
      have := hprod.isProbabilityMeasure p
      exact abs_youngPairing_boundedContinuousFunction_le _ f
  have hint := integrable_mul_of_ae_abs_le hsm hbdd hW
  exact hint.congr (.of_forall fun p ↦ mul_comm _ _)

private lemma abs_integral_mul_tensorSum_le_cutNormBilin {D : ℝ → ℝ → ℝ}
    (hD : Integrable (Function.uncurry D) unitProdMeasure) {ν : ℝ → Measure ℝ}
    (hν : IsYoungMeasure ν) {m : ℕ} (a b : Fin m → ℝ →ᵇ ℝ) :
    |∫ p, D p.1 p.2 *
        (∫ q, (∑ i : Fin m, a i q.1 * b i q.2) ∂((ν p.1).prod (ν p.2))) ∂unitProdMeasure| ≤
      (∑ i : Fin m, max ‖a i‖ 1 * max ‖b i‖ 1) * cutNormBilin D := by
  have hinner : ∀ p : ℝ × ℝ,
      ∫ q, (∑ i : Fin m, a i q.1 * b i q.2) ∂((ν p.1).prod (ν p.2)) =
        ∑ i : Fin m, youngPairing (ν p.1) (a i) * youngPairing (ν p.2) (b i) := fun p ↦ by
    have := hν.isProbabilityMeasure p.1
    have := hν.isProbabilityMeasure p.2
    have hi : ∀ i : Fin m, Integrable (fun q : ℝ × ℝ ↦ a i q.1 * b i q.2)
        ((ν p.1).prod (ν p.2)) := fun i ↦ by
      refine Integrable.of_bound
        (((a i).continuous.comp continuous_fst).mul
          ((b i).continuous.comp continuous_snd)).aestronglyMeasurable
        (‖a i‖ * ‖b i‖) (.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((a i).norm_coe_le_norm q.1) ((b i).norm_coe_le_norm q.2)
        (abs_nonneg _) (norm_nonneg _)
    rw [integral_finsetSum _ fun i _ ↦ hi i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [youngPairing_apply, youngPairing_apply, integral_prod_mul]
  have hterm_int : ∀ i : Fin m,
      Integrable (fun p : ℝ × ℝ ↦ D p.1 p.2 *
        (youngPairing (ν p.1) (a i) * youngPairing (ν p.2) (b i))) unitProdMeasure := fun i ↦ by
    have hsm1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ youngPairing (ν p.1) (a i))
        unitProdMeasure :=
      ((hν.stronglyMeasurable_youngPairing (a i).continuous.stronglyMeasurable).comp_measurable
        measurable_fst).aestronglyMeasurable
    have hsm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ youngPairing (ν p.2) (b i))
        unitProdMeasure :=
      ((hν.stronglyMeasurable_youngPairing (b i).continuous.stronglyMeasurable).comp_measurable
        measurable_snd).aestronglyMeasurable
    have hbdd : ∀ᵐ p : ℝ × ℝ ∂unitProdMeasure,
        |youngPairing (ν p.1) (a i) * youngPairing (ν p.2) (b i)| ≤ ‖a i‖ * ‖b i‖ :=
      .of_forall fun p ↦ by
        have := hν.isProbabilityMeasure p.1
        have := hν.isProbabilityMeasure p.2
        rw [abs_mul]
        exact mul_le_mul (abs_youngPairing_boundedContinuousFunction_le _ (a i))
          (abs_youngPairing_boundedContinuousFunction_le _ (b i))
          (abs_nonneg _) (norm_nonneg _)
    exact (integrable_mul_of_ae_abs_le (hsm1.mul hsm2) hbdd hD).congr
      (.of_forall fun p ↦ mul_comm _ _)
  have heq : (fun p : ℝ × ℝ ↦
        D p.1 p.2 * ∫ q, (∑ i : Fin m, a i q.1 * b i q.2) ∂((ν p.1).prod (ν p.2))) =
      fun p ↦ ∑ i : Fin m, D p.1 p.2 *
        (youngPairing (ν p.1) (a i) * youngPairing (ν p.2) (b i)) := by
    ext p
    rw [hinner p, Finset.mul_sum]
  rw [heq, integral_finsetSum _ fun i _ ↦ hterm_int i]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set M_i : ℝ := max ‖a i‖ 1
  set N_i : ℝ := max ‖b i‖ 1
  have hMi_pos : 0 < M_i := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hNi_pos : 0 < N_i := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let φ : ℝ → ℝ := fun x ↦ M_i⁻¹ * youngPairing (ν x) (a i)
  let ψ : ℝ → ℝ := fun y ↦ N_i⁻¹ * youngPairing (ν y) (b i)
  have hφ_meas : Measurable φ :=
    (hν.measurable_youngPairing (a i).continuous.stronglyMeasurable).const_mul M_i⁻¹
  have hψ_meas : Measurable ψ :=
    (hν.measurable_youngPairing (b i).continuous.stronglyMeasurable).const_mul N_i⁻¹
  have hφ_le : ∀ x, |φ x| ≤ 1 := fun x ↦ by
    have := hν.isProbabilityMeasure x
    rw [abs_mul, abs_of_pos (inv_pos.mpr hMi_pos)]
    calc M_i⁻¹ * |youngPairing (ν x) (a i)| ≤ M_i⁻¹ * ‖a i‖ :=
          mul_le_mul_of_nonneg_left (abs_youngPairing_boundedContinuousFunction_le _ _)
            (inv_pos.mpr hMi_pos).le
      _ ≤ M_i⁻¹ * M_i := mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_pos.mpr hMi_pos).le
      _ = 1 := inv_mul_cancel₀ hMi_pos.ne'
  have hψ_le : ∀ y, |ψ y| ≤ 1 := fun y ↦ by
    have := hν.isProbabilityMeasure y
    rw [abs_mul, abs_of_pos (inv_pos.mpr hNi_pos)]
    calc N_i⁻¹ * |youngPairing (ν y) (b i)| ≤ N_i⁻¹ * ‖b i‖ :=
          mul_le_mul_of_nonneg_left (abs_youngPairing_boundedContinuousFunction_le _ _)
            (inv_pos.mpr hNi_pos).le
      _ ≤ N_i⁻¹ * N_i := mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_pos.mpr hNi_pos).le
      _ = 1 := inv_mul_cancel₀ hNi_pos.ne'
  have hmul : (fun p : ℝ × ℝ ↦ D p.1 p.2 *
        (youngPairing (ν p.1) (a i) * youngPairing (ν p.2) (b i))) =
      fun p ↦ (M_i * N_i) * (D p.1 p.2 * φ p.1 * ψ p.2) := by
    ext p
    simp only [φ, ψ]
    have h1 : M_i * M_i⁻¹ = 1 := mul_inv_cancel₀ hMi_pos.ne'
    have h2 : N_i * N_i⁻¹ = 1 := mul_inv_cancel₀ hNi_pos.ne'
    calc D p.1 p.2 * (youngPairing (ν p.1) (a i) * youngPairing (ν p.2) (b i))
        = (M_i * M_i⁻¹) * (N_i * N_i⁻¹) *
            (D p.1 p.2 * (youngPairing (ν p.1) (a i) * youngPairing (ν p.2) (b i))) := by
          rw [h1, h2, one_mul, one_mul]
      _ = (M_i * N_i) *
            (D p.1 p.2 * (M_i⁻¹ * youngPairing (ν p.1) (a i)) *
              (N_i⁻¹ * youngPairing (ν p.2) (b i))) := by ring
  rw [hmul, integral_const_mul, abs_mul, abs_of_pos (mul_pos hMi_pos hNi_pos)]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_mul_le_cutNormBilin hD hφ_meas hφ_le hψ_meas hψ_le) (mul_pos hMi_pos hNi_pos).le

private lemma abs_tensorPlateau_le {m : ℕ} {a b : Fin m → ℝ →ᵇ ℝ} {f : ℝ × ℝ →ᵇ ℝ}
    {K : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (happrox : ∀ s t : ℝ, s ∈ Set.Icc (-((K : ℝ) + 1)) ((K : ℝ) + 1) →
      t ∈ Set.Icc (-((K : ℝ) + 1)) ((K : ℝ) + 1) →
      |∑ i : Fin m, a i s * b i t - f (s, t)| < δ)
    (q : ℝ × ℝ) :
    |∑ i : Fin m, (a i * plateauBCF (K : ℝ)) q.1 * (b i * plateauBCF (K : ℝ)) q.2| ≤
      ‖f‖ + δ := by
  have hPeq : (∑ i : Fin m, (a i * plateauBCF (K : ℝ)) q.1 * (b i * plateauBCF (K : ℝ)) q.2) =
      (∑ i : Fin m, a i q.1 * b i q.2) *
        (plateauBCF (K : ℝ) q.1 * plateauBCF (K : ℝ) q.2) := by
    simp only [FunLike.coe_mul, Pi.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hPeq]
  set χ₁ := plateauBCF (K : ℝ) q.1
  set χ₂ := plateauBCF (K : ℝ) q.2
  by_cases hq1 : (K : ℝ) + 1 ≤ |q.1|
  · have h0 : χ₁ = 0 := plateauBCF_eq_zero_of_abs_ge hq1
    rw [h0, zero_mul, mul_zero, abs_zero]
    linarith [norm_nonneg f]
  · by_cases hq2 : (K : ℝ) + 1 ≤ |q.2|
    · have h0 : χ₂ = 0 := plateauBCF_eq_zero_of_abs_ge hq2
      rw [h0, mul_zero, mul_zero, abs_zero]
      linarith [norm_nonneg f]
    · push Not at hq1 hq2
      have hχ_nn : 0 ≤ χ₁ * χ₂ := mul_nonneg (plateauBCF_nonneg _ _) (plateauBCF_nonneg _ _)
      have hχ_le : χ₁ * χ₂ ≤ 1 :=
        (mul_le_mul (plateauBCF_le_one _ _) (plateauBCF_le_one _ _)
          (plateauBCF_nonneg _ _) zero_le_one).trans_eq (mul_one 1)
      have hnear := happrox q.1 q.2 (abs_le.mp hq1.le) (abs_le.mp hq2.le)
      have hsum_le : |∑ i : Fin m, a i q.1 * b i q.2| ≤ ‖f‖ + δ := by
        have h1 : |∑ i : Fin m, a i q.1 * b i q.2| - |f q| ≤
            |(∑ i : Fin m, a i q.1 * b i q.2) - f q| := abs_sub_abs_le_abs_sub _ _
        have hfq : |f q| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm q
        linarith
      rw [abs_mul, abs_of_nonneg hχ_nn]
      exact (mul_le_of_le_one_right (abs_nonneg _) hχ_le).trans hsum_le

end CutNormHelpers

section CutNormConvergence

/-- If a sequence of integrable kernels `W_n` is almost everywhere nonnegative and converges to an
`L¹` kernel `W` in cut norm, then `∫ W_n → ∫ W` and `sup_n ∫ |W_n| < ∞`. -/
theorem l1_bdd_of_tendstoCutNorm_nonneg {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hW_nn : ∀ n, ∀ᵐ p ∂unitProdMeasure, 0 ≤ W_n n p.1 p.2)
    (hW_n_int : ∀ n, Integrable (Function.uncurry (W_n n)) unitProdMeasure)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (hcut : TendstoCutNorm W_n W) :
    Tendsto (fun n ↦ ∫ p, W_n n p.1 p.2 ∂unitProdMeasure) atTop
        (𝓝 (∫ p, W p.1 p.2 ∂unitProdMeasure)) ∧
      ∃ C : ℝ, ∀ n, ∫ p, |W_n n p.1 p.2| ∂unitProdMeasure ≤ C := by
  have hdiff_le : ∀ n, |∫ p, W_n n p.1 p.2 ∂unitProdMeasure -
      ∫ p, W p.1 p.2 ∂unitProdMeasure| ≤ cutNormBilin (fun x y ↦ W_n n x y - W x y) := by
    intro n
    have hsub_int : Integrable (Function.uncurry fun x y ↦ W_n n x y - W x y) unitProdMeasure :=
      (hW_n_int n).sub hW_int
    have hsub_eq : ∫ p, (W_n n p.1 p.2 - W p.1 p.2) * (1 : ℝ) * (1 : ℝ) ∂unitProdMeasure =
        ∫ p, W_n n p.1 p.2 ∂unitProdMeasure - ∫ p, W p.1 p.2 ∂unitProdMeasure := by
      simp only [mul_one]
      exact integral_sub (hW_n_int n) hW_int
    rw [← hsub_eq]
    exact abs_integral_mul_le_cutNormBilin hsub_int measurable_const (fun _ ↦ by norm_num)
      measurable_const (fun _ ↦ by norm_num)
  have hlim_abs : Tendsto (fun n ↦ |∫ p, W_n n p.1 p.2 ∂unitProdMeasure -
      ∫ p, W p.1 p.2 ∂unitProdMeasure|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) hdiff_le (tendstoCutNorm_iff.mp hcut)
  have hlim : Tendsto (fun n ↦ ∫ p, W_n n p.1 p.2 ∂unitProdMeasure) atTop
      (𝓝 (∫ p, W p.1 p.2 ∂unitProdMeasure)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hlim_abs)
  obtain ⟨C, hC⟩ := exists_upper_bound_of_tendsto hlim
  refine ⟨hlim, C, fun n ↦ ?_⟩
  have heq : ∫ p, |W_n n p.1 p.2| ∂unitProdMeasure = ∫ p, W_n n p.1 p.2 ∂unitProdMeasure :=
    integral_congr_ae ((hW_nn n).mono fun p hp ↦ abs_of_nonneg hp)
  rw [heq]
  exact hC n

/-- **Cut-norm + narrow continuity on `BoundedYoungMeasure`**: if `W_n →_□ W` in cut norm with
`W ∈ L¹` and `sup_n ‖W_n‖₁ ≤ C_W`, and `ν n → ν₀` in `BoundedYoungMeasure ℝ unitMeasure R`, then
`graphonFunctional (W_n n) f (ν n).toFun → graphonFunctional W f ν₀.toFun` for every
`f : ℝ × ℝ →ᵇ ℝ`. -/
theorem graphonFunctional_tendsto_of_boundedYoungMeasure {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm W_n W) (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (hW_n_int : ∀ n, Integrable (Function.uncurry (W_n n)) unitProdMeasure)
    {C_W : ℝ} (hW_n_L1 : ∀ n, ∫ p, |W_n n p.1 p.2| ∂unitProdMeasure ≤ C_W)
    (f : ℝ × ℝ →ᵇ ℝ) {R : ℝ}
    {ν : ℕ → BoundedYoungMeasure ℝ unitMeasure R} {ν₀ : BoundedYoungMeasure ℝ unitMeasure R}
    (hν : Tendsto ν atTop (𝓝 ν₀)) :
    Tendsto (fun n ↦ graphonFunctional (W_n n) f (ν n).toFun) atTop
      (𝓝 (graphonFunctional W f ν₀.toFun)) := by
  have hR : 0 ≤ R := ν₀.isBounded.nonneg
  have hC_W : 0 ≤ C_W := (integral_nonneg fun _ ↦ abs_nonneg _).trans (hW_n_L1 0)
  let g_n : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    youngPairing (prodYoungMeasure (ν n).toFun (ν n).toFun p) f
  let g₀ : ℝ × ℝ → ℝ := fun p ↦ youngPairing (prodYoungMeasure ν₀.toFun ν₀.toFun p) f
  have hII_lim : Tendsto (fun n ↦ ∫ p, W p.1 p.2 * g_n n p ∂unitProdMeasure) atTop
      (𝓝 (∫ p, W p.1 p.2 * g₀ p ∂unitProdMeasure)) := by
    have ht := (tendstoNarrowly_prod_of_isBoundedYoungMeasure hν) f (Function.uncurry W) hW_int
    rw [← unitProdMeasure_def] at ht
    change Tendsto (fun n ↦ ∫ p, g_n n p * W p.1 p.2 ∂unitProdMeasure) atTop
      (𝓝 (∫ p, g₀ p * W p.1 p.2 ∂unitProdMeasure)) at ht
    have heq_n : ∀ n, ∫ p, g_n n p * W p.1 p.2 ∂unitProdMeasure =
        ∫ p, W p.1 p.2 * g_n n p ∂unitProdMeasure := fun n ↦
      integral_congr_ae (.of_forall fun p ↦ mul_comm _ _)
    have heq_0 : ∫ p, g₀ p * W p.1 p.2 ∂unitProdMeasure =
        ∫ p, W p.1 p.2 * g₀ p ∂unitProdMeasure :=
      integral_congr_ae (.of_forall fun p ↦ mul_comm _ _)
    simpa only [heq_n, heq_0] using ht
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hII_lim (ε / 3) (by positivity)
  let L1_bd : ℝ := C_W + ∫ p, |W p.1 p.2| ∂unitProdMeasure
  have hL1_nn : 0 ≤ L1_bd := add_nonneg hC_W (integral_nonneg fun _ ↦ abs_nonneg _)
  let δ : ℝ := ε / (3 * (L1_bd + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨m, a, b, happrox⟩ := exists_tensorBCF_near_clamped hR f hδ
  let S : ℝ := ∑ i : Fin m, max ‖a i‖ 1 * max ‖b i‖ 1
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (le_trans zero_le_one (le_max_right _ _))
  have hcut_mul : Tendsto (fun n ↦ S * cutNormBilin (fun x y ↦ W_n n x y - W x y)) atTop
      (𝓝 0) := by
    simpa only [mul_zero] using (tendstoCutNorm_iff.mp hcut).const_mul S
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hcut_mul (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  have hI_n_eq : graphonFunctional (W_n n) f (ν n).toFun =
      ∫ p, W_n n p.1 p.2 * g_n n p ∂unitProdMeasure := by
    simp only [graphonFunctional_def, g_n, youngPairing_apply, prodYoungMeasure_apply]
  have hI_0_eq : graphonFunctional W f ν₀.toFun =
      ∫ p, W p.1 p.2 * g₀ p ∂unitProdMeasure := by
    simp only [graphonFunctional_def, g₀, youngPairing_apply, prodYoungMeasure_apply]
  have hW_n_g_int : Integrable (fun p : ℝ × ℝ ↦ W_n n p.1 p.2 * g_n n p) unitProdMeasure :=
    integrable_uncurry_mul_youngPairing (hW_n_int n) (ν n).isBounded.isYoungMeasure f
  have hW_g_int : Integrable (fun p : ℝ × ℝ ↦ W p.1 p.2 * g_n n p) unitProdMeasure :=
    integrable_uncurry_mul_youngPairing hW_int (ν n).isBounded.isYoungMeasure f
  have hsplit : graphonFunctional (W_n n) f (ν n).toFun - graphonFunctional W f ν₀.toFun =
      (∫ p, (W_n n p.1 p.2 - W p.1 p.2) * g_n n p ∂unitProdMeasure) +
        (∫ p, W p.1 p.2 * g_n n p ∂unitProdMeasure -
          ∫ p, W p.1 p.2 * g₀ p ∂unitProdMeasure) := by
    have hdiff_eq : ∫ p, (W_n n p.1 p.2 - W p.1 p.2) * g_n n p ∂unitProdMeasure =
        ∫ p, W_n n p.1 p.2 * g_n n p ∂unitProdMeasure -
          ∫ p, W p.1 p.2 * g_n n p ∂unitProdMeasure := by
      rw [← integral_sub hW_n_g_int hW_g_int]
      congr 1; ext p; ring
    rw [hI_n_eq, hI_0_eq, hdiff_eq]
    ring
  let P_n : ℝ × ℝ → ℝ := fun p ↦
    ∫ q, (∑ i : Fin m, a i q.1 * b i q.2) ∂(((ν n).toFun p.1).prod ((ν n).toFun p.2))
  let P_bcf : ℝ × ℝ →ᵇ ℝ :=
    ∑ i : Fin m, (BoundedContinuousFunction.compContinuous (a i) ⟨Prod.fst, continuous_fst⟩) *
      (BoundedContinuousFunction.compContinuous (b i) ⟨Prod.snd, continuous_snd⟩)
  have hP_eq : P_n = fun p ↦ youngPairing (prodYoungMeasure (ν n).toFun (ν n).toFun p) P_bcf := by
    ext p
    simp only [P_n, P_bcf, youngPairing_apply, prodYoungMeasure_apply]
    congr 1
    ext q
    simp
  have hD_int : Integrable (Function.uncurry fun x y ↦ W_n n x y - W x y) unitProdMeasure :=
    (hW_n_int n).sub hW_int
  have hD_g_int : Integrable (fun p : ℝ × ℝ ↦ (W_n n p.1 p.2 - W p.1 p.2) * g_n n p)
      unitProdMeasure :=
    integrable_uncurry_mul_youngPairing hD_int (ν n).isBounded.isYoungMeasure f
  have hD_P_int : Integrable (fun p : ℝ × ℝ ↦ (W_n n p.1 p.2 - W p.1 p.2) * P_n p)
      unitProdMeasure := by
    rw [hP_eq]
    exact integrable_uncurry_mul_youngPairing hD_int (ν n).isBounded.isYoungMeasure P_bcf
  have hdiff_P : |∫ p, (W_n n p.1 p.2 - W p.1 p.2) * g_n n p ∂unitProdMeasure -
      ∫ p, (W_n n p.1 p.2 - W p.1 p.2) * P_n p ∂unitProdMeasure| < ε / 3 := by
    rw [← integral_sub hD_g_int hD_P_int]
    refine abs_integral_le_integral_abs.trans_lt ?_
    have hae_supp := ae_prod_mem_Icc_of_isBoundedYoungMeasure (ν n).isBounded (ν n).isBounded
    have hW_n_abs : Integrable (fun p : ℝ × ℝ ↦ |W_n n p.1 p.2|) unitProdMeasure :=
      (hW_n_int n).abs
    have hW_abs : Integrable (fun p : ℝ × ℝ ↦ |W p.1 p.2|) unitProdMeasure := hW_int.abs
    have hrhs_int : Integrable (fun p : ℝ × ℝ ↦ (|W_n n p.1 p.2| + |W p.1 p.2|) * δ)
        unitProdMeasure :=
      (hW_n_abs.add hW_abs).mul_const δ
    have hmono : ∫ p, |(W_n n p.1 p.2 - W p.1 p.2) * g_n n p -
          (W_n n p.1 p.2 - W p.1 p.2) * P_n p| ∂unitProdMeasure ≤
        ∫ p, (|W_n n p.1 p.2| + |W p.1 p.2|) * δ ∂unitProdMeasure := by
      refine integral_mono_ae (hD_g_int.sub hD_P_int).abs hrhs_int (hae_supp.mono fun p hp ↦ ?_)
      dsimp only
      have hprod_ym := IsYoungMeasure.prod_self (ν n).isBounded.isYoungMeasure
      have := hprod_ym.isProbabilityMeasure p
      have := (ν n).isBounded.isYoungMeasure.isProbabilityMeasure p.1
      have := (ν n).isBounded.isYoungMeasure.isProbabilityMeasure p.2
      have hsub_eq : (W_n n p.1 p.2 - W p.1 p.2) * g_n n p -
            (W_n n p.1 p.2 - W p.1 p.2) * P_n p =
          (W_n n p.1 p.2 - W p.1 p.2) * (g_n n p - P_n p) := by ring
      rw [hsub_eq, abs_mul]
      have hinner_diff : |g_n n p - P_n p| ≤ δ := by
        have hP_int : Integrable (fun q : ℝ × ℝ ↦ ∑ i : Fin m, a i q.1 * b i q.2)
            (((ν n).toFun p.1).prod ((ν n).toFun p.2)) := by
          have hEq : (fun q : ℝ × ℝ ↦ ∑ i : Fin m, a i q.1 * b i q.2) = fun q ↦ P_bcf q := by
            ext q; simp [P_bcf]
          rw [hEq]
          exact P_bcf.integrable _
        rw [prodYoungMeasure_apply] at hp
        dsimp only [g_n, P_n]
        rw [youngPairing_apply, prodYoungMeasure_apply,
          ← integral_sub (f.integrable _) hP_int]
        refine abs_integral_le_integral_abs.trans ?_
        have h1 : ∫ q, |f q - ∑ i : Fin m, a i q.1 * b i q.2|
            ∂(((ν n).toFun p.1).prod ((ν n).toFun p.2)) ≤
            ∫ _q : ℝ × ℝ, δ ∂(((ν n).toFun p.1).prod ((ν n).toFun p.2)) := by
          refine integral_mono_ae ((f.integrable _).sub hP_int).abs (integrable_const δ)
            (hp.mono fun q hq ↦ ?_)
          dsimp only
          rw [abs_sub_comm]
          exact (happrox q.1 q.2 hq.1 hq.2).le
        simpa [integral_const, smul_eq_mul, probReal_univ] using h1
      exact mul_le_mul (abs_sub _ _) hinner_diff (abs_nonneg _)
        (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have hint_le : ∫ p, (|W_n n p.1 p.2| + |W p.1 p.2|) * δ ∂unitProdMeasure ≤ L1_bd * δ := by
      rw [integral_mul_const, integral_add hW_n_abs hW_abs]
      exact mul_le_mul_of_nonneg_right (add_le_add (hW_n_L1 n) le_rfl) hδ.le
    have hL1δ : L1_bd * δ < ε / 3 := by
      simp only [δ]
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
      nlinarith
    exact (hmono.trans hint_le).trans_lt hL1δ
  have hP_cut : |∫ p, (W_n n p.1 p.2 - W p.1 p.2) * P_n p ∂unitProdMeasure| < ε / 3 := by
    have hle := abs_integral_mul_tensorSum_le_cutNormBilin hD_int (ν n).isBounded.isYoungMeasure a b
    have hlt := hN₂ n hn₂
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hS_nn (cutNormBilin_nonneg _))] at hlt
    exact hle.trans_lt hlt
  have hII_lt : |∫ p, W p.1 p.2 * g_n n p ∂unitProdMeasure -
      ∫ p, W p.1 p.2 * g₀ p ∂unitProdMeasure| < ε / 3 := by
    simpa only [Real.dist_eq] using hN₁ n hn₁
  rw [Real.dist_eq, hsplit]
  have htri1 := abs_add_le (∫ p, (W_n n p.1 p.2 - W p.1 p.2) * g_n n p ∂unitProdMeasure)
    (∫ p, W p.1 p.2 * g_n n p ∂unitProdMeasure - ∫ p, W p.1 p.2 * g₀ p ∂unitProdMeasure)
  have htri2 := abs_add_le
    (∫ p, (W_n n p.1 p.2 - W p.1 p.2) * g_n n p ∂unitProdMeasure -
      ∫ p, (W_n n p.1 p.2 - W p.1 p.2) * P_n p ∂unitProdMeasure)
    (∫ p, (W_n n p.1 p.2 - W p.1 p.2) * P_n p ∂unitProdMeasure)
  rw [sub_add_cancel] at htri2
  linarith

/-- Nonnegative-kernel variant of `graphonFunctional_tendsto_of_boundedYoungMeasure`, deriving the
uniform `L¹` bound automatically from `0 ≤ W_n` a.e. and cut-norm convergence. -/
theorem graphonFunctional_tendsto_of_boundedYoungMeasure_nonneg {W_n : ℕ → ℝ → ℝ → ℝ}
    {W : ℝ → ℝ → ℝ} (hcut : TendstoCutNorm W_n W)
    (hW_nn : ∀ n, ∀ᵐ p ∂unitProdMeasure, 0 ≤ W_n n p.1 p.2)
    (hW_n_int : ∀ n, Integrable (Function.uncurry (W_n n)) unitProdMeasure)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (f : ℝ × ℝ →ᵇ ℝ) {R : ℝ}
    {ν : ℕ → BoundedYoungMeasure ℝ unitMeasure R} {ν₀ : BoundedYoungMeasure ℝ unitMeasure R}
    (hν : Tendsto ν atTop (𝓝 ν₀)) :
    Tendsto (fun n ↦ graphonFunctional (W_n n) f (ν n).toFun) atTop
      (𝓝 (graphonFunctional W f ν₀.toFun)) := by
  obtain ⟨_, C_W, hC_W⟩ := l1_bdd_of_tendstoCutNorm_nonneg hW_nn hW_n_int hW_int hcut
  exact graphonFunctional_tendsto_of_boundedYoungMeasure hcut hW_int hW_n_int hC_W f hν

/-- Continuous-integrand version of `graphonFunctional_tendsto_of_boundedYoungMeasure` for
`BoundedYoungMeasure ℝ unitMeasure R` (via `clamp2DBCF`). -/
theorem graphonFunctional_tendsto_of_boundedYoungMeasure_continuous {W_n : ℕ → ℝ → ℝ → ℝ}
    {W : ℝ → ℝ → ℝ} (hcut : TendstoCutNorm W_n W)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (hW_n_int : ∀ n, Integrable (Function.uncurry (W_n n)) unitProdMeasure)
    {C_W : ℝ} (hW_n_L1 : ∀ n, ∫ p, |W_n n p.1 p.2| ∂unitProdMeasure ≤ C_W)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) {R : ℝ}
    {ν : ℕ → BoundedYoungMeasure ℝ unitMeasure R} {ν₀ : BoundedYoungMeasure ℝ unitMeasure R}
    (hν : Tendsto ν atTop (𝓝 ν₀)) :
    Tendsto (fun n ↦ graphonFunctional (W_n n) f (ν n).toFun) atTop
      (𝓝 (graphonFunctional W f ν₀.toFun)) := by
  let fb : ℝ × ℝ →ᵇ ℝ := clamp2DBCF ν₀.isBounded.nonneg hf
  have hseq : (fun n ↦ graphonFunctional (W_n n) f (ν n).toFun) =
      fun n ↦ graphonFunctional (W_n n) fb (ν n).toFun := funext fun n ↦
    graphonFunctional_clamp2DBCF_of_isBoundedYoungMeasure (W_n n) hf (ν n)
  have hlim : graphonFunctional W f ν₀.toFun = graphonFunctional W fb ν₀.toFun :=
    graphonFunctional_clamp2DBCF_of_isBoundedYoungMeasure W hf ν₀
  rw [hseq, hlim]
  exact graphonFunctional_tendsto_of_boundedYoungMeasure hcut hW_int hW_n_int hW_n_L1 fb hν

/-- Nonnegative-kernel continuous-integrand version of
`graphonFunctional_tendsto_of_boundedYoungMeasure`. -/
theorem graphonFunctional_tendsto_of_boundedYoungMeasure_continuous_nonneg
    {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ} (hcut : TendstoCutNorm W_n W)
    (hW_nn : ∀ n, ∀ᵐ p ∂unitProdMeasure, 0 ≤ W_n n p.1 p.2)
    (hW_n_int : ∀ n, Integrable (Function.uncurry (W_n n)) unitProdMeasure)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) {R : ℝ}
    {ν : ℕ → BoundedYoungMeasure ℝ unitMeasure R} {ν₀ : BoundedYoungMeasure ℝ unitMeasure R}
    (hν : Tendsto ν atTop (𝓝 ν₀)) :
    Tendsto (fun n ↦ graphonFunctional (W_n n) f (ν n).toFun) atTop
      (𝓝 (graphonFunctional W f ν₀.toFun)) := by
  obtain ⟨_, C_W, hC_W⟩ := l1_bdd_of_tendstoCutNorm_nonneg hW_nn hW_n_int hW_int hcut
  exact graphonFunctional_tendsto_of_boundedYoungMeasure_continuous hcut hW_int hW_n_int hC_W hf hν

private lemma integral_prod_tail_rhs {c d e : ℝ} {t : ℝ → ℝ}
    (ht : Integrable t unitMeasure) {w : ℝ × ℝ → ℝ} (hw : Integrable w unitProdMeasure) :
    ∫ p : ℝ × ℝ, (c * (d + e * (t p.1 + t p.2)) + (2 * e + d) * w p) ∂unitProdMeasure =
      c * (d + 2 * e * ∫ x, t x ∂unitMeasure) + (2 * e + d) * ∫ p, w p ∂unitProdMeasure := by
  have h1 : Integrable (fun p : ℝ × ℝ ↦ t p.1) unitProdMeasure := ht.comp_fst unitMeasure
  have h2 : Integrable (fun p : ℝ × ℝ ↦ t p.2) unitProdMeasure := ht.comp_snd unitMeasure
  have hr1 : Integrable (fun p : ℝ × ℝ ↦ c * (d + e * (t p.1 + t p.2))) unitProdMeasure :=
    ((integrable_const d).add ((h1.add h2).const_mul e)).const_mul c
  have hr2 : Integrable (fun p : ℝ × ℝ ↦ (2 * e + d) * w p) unitProdMeasure := hw.const_mul _
  have ha : ∫ p : ℝ × ℝ, (c * (d + e * (t p.1 + t p.2)) + (2 * e + d) * w p) ∂unitProdMeasure =
      (∫ p, c * (d + e * (t p.1 + t p.2)) ∂unitProdMeasure) +
        ∫ p, (2 * e + d) * w p ∂unitProdMeasure := integral_add hr1 hr2
  have hb : ∫ p : ℝ × ℝ, (d + e * (t p.1 + t p.2)) ∂unitProdMeasure =
      (∫ _ : ℝ × ℝ, d ∂unitProdMeasure) + ∫ p, e * (t p.1 + t p.2) ∂unitProdMeasure :=
    integral_add (integrable_const d) ((h1.add h2).const_mul e)
  have hc : ∫ p : ℝ × ℝ, (t p.1 + t p.2) ∂unitProdMeasure =
      (∫ p, t p.1 ∂unitProdMeasure) + ∫ p, t p.2 ∂unitProdMeasure := integral_add h1 h2
  rw [ha, integral_const_mul, integral_const_mul, hb, integral_const, smul_eq_mul, probReal_univ,
    one_mul, integral_const_mul, hc, unitProdMeasure_def, integral_fun_fst, integral_fun_snd,
    smul_eq_mul, probReal_univ, one_mul]
  ring

private lemma prod_tail_diff_bound {W_n : ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (hW_n_meas : AEStronglyMeasurable (Function.uncurry W_n) unitProdMeasure)
    {M_W : ℝ} (hW_n_bdd : ∀ᵐ p ∂unitProdMeasure, |W_n p.1 p.2| ≤ M_W)
    (f : ℝ × ℝ →ᵇ ℝ) {η : ℝ → Measure ℝ} (hη : IsYoungMeasure η) (B K : ℕ)
    {m : ℕ} {a b : Fin m → ℝ →ᵇ ℝ} {δ : ℝ} (hδ : 0 < δ)
    (happrox : ∀ s t : ℝ, s ∈ Set.Icc (-((K : ℝ) + 1)) ((K : ℝ) + 1) →
      t ∈ Set.Icc (-((K : ℝ) + 1)) ((K : ℝ) + 1) →
      |∑ i : Fin m, a i s * b i t - f (s, t)| < δ) :
    let Ptilde : ℝ × ℝ → ℝ := fun q ↦
      ∑ i : Fin m, (a i * plateauBCF (K : ℝ)) q.1 * (b i * plateauBCF (K : ℝ)) q.2
    let ptilde_η : ℝ × ℝ → ℝ := fun p ↦ ∫ q, Ptilde q ∂((η p.1).prod (η p.2))
    let g_η : ℝ × ℝ → ℝ := fun p ↦ youngPairing (prodYoungMeasure η η p) f
    |∫ p, (W_n p.1 p.2 - W p.1 p.2) * g_η p ∂unitProdMeasure -
        ∫ p, (W_n p.1 p.2 - W p.1 p.2) * ptilde_η p ∂unitProdMeasure| ≤
      (M_W + (B : ℝ)) * (δ + 2 * ‖f‖ *
        ∫ x, (1 - youngPairing (η x) (plateauBCF (K : ℝ))) ∂unitMeasure) +
      (2 * ‖f‖ + δ) * ∫ p, |W p.1 p.2 - clampVal (B : ℝ) (W p.1 p.2)| ∂unitProdMeasure := by
  intro Ptilde ptilde_η g_η
  have hW_n_int : Integrable (Function.uncurry W_n) unitProdMeasure :=
    Integrable.of_bound hW_n_meas M_W (hW_n_bdd.mono fun _ hp ↦ by
      rw [Real.norm_eq_abs]; change |W_n _ _| ≤ M_W; exact hp)
  have hD_int : Integrable (Function.uncurry fun x y ↦ W_n x y - W x y) unitProdMeasure :=
    hW_n_int.sub hW_int
  let PtildeBCF : ℝ × ℝ →ᵇ ℝ :=
    ∑ i : Fin m, (BoundedContinuousFunction.compContinuous (a i * plateauBCF (K : ℝ))
        ⟨Prod.fst, continuous_fst⟩) *
      (BoundedContinuousFunction.compContinuous (b i * plateauBCF (K : ℝ))
        ⟨Prod.snd, continuous_snd⟩)
  have hPtilde_eq : ∀ q : ℝ × ℝ, Ptilde q = PtildeBCF q := fun q ↦ by simp [Ptilde, PtildeBCF]
  have hptilde_eq : ptilde_η = fun p ↦ youngPairing (prodYoungMeasure η η p) PtildeBCF := by
    ext p; simp only [ptilde_η, youngPairing_apply, prodYoungMeasure_apply]
    congr 1; ext q; exact hPtilde_eq q
  have hD_g_int := integrable_uncurry_mul_youngPairing hD_int hη f
  have hD_P_int : Integrable (fun p : ℝ × ℝ ↦ (W_n p.1 p.2 - W p.1 p.2) * ptilde_η p)
      unitProdMeasure := by
    rw [hptilde_eq]; exact integrable_uncurry_mul_youngPairing hD_int hη PtildeBCF
  have hprod := IsYoungMeasure.prod_self hη
  have hPtilde_bdd : ∀ q : ℝ × ℝ, |Ptilde q| ≤ ‖f‖ + δ := abs_tensorPlateau_le hδ happrox
  have h_ptwise_q : ∀ q : ℝ × ℝ,
      |f q - Ptilde q| ≤ δ + ‖f‖ * ((1 - plateauBCF (K : ℝ) q.1) +
        (1 - plateauBCF (K : ℝ) q.2)) := fun q ↦ by
    have hPeq : Ptilde q = (∑ i : Fin m, a i q.1 * b i q.2) *
        (plateauBCF (K : ℝ) q.1 * plateauBCF (K : ℝ) q.2) := by
      simp only [Ptilde, FunLike.coe_mul, Pi.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    set χ₁ := plateauBCF (K : ℝ) q.1
    set χ₂ := plateauBCF (K : ℝ) q.2
    have hχ₁_nn : 0 ≤ χ₁ := plateauBCF_nonneg _ _
    have hχ₁_le : χ₁ ≤ 1 := plateauBCF_le_one _ _
    have hχ₂_nn : 0 ≤ χ₂ := plateauBCF_nonneg _ _
    have hχ₂_le : χ₂ ≤ 1 := plateauBCF_le_one _ _
    have hχ_nn : 0 ≤ χ₁ * χ₂ := mul_nonneg hχ₁_nn hχ₂_nn
    have hχ_le : χ₁ * χ₂ ≤ 1 := (mul_le_mul hχ₁_le hχ₂_le hχ₂_nn zero_le_one).trans_eq (mul_one 1)
    have h1mχ : 1 - χ₁ * χ₂ ≤ (1 - χ₁) + (1 - χ₂) := by nlinarith
    have h1nn : 0 ≤ 1 - χ₁ * χ₂ := by linarith
    have hfirst : |(f q - ∑ i : Fin m, a i q.1 * b i q.2) * (χ₁ * χ₂)| ≤ δ := by
      by_cases hq1 : (K : ℝ) + 1 ≤ |q.1|
      · simpa [show χ₁ = 0 from plateauBCF_eq_zero_of_abs_ge hq1] using hδ.le
      · by_cases hq2 : (K : ℝ) + 1 ≤ |q.2|
        · simpa [show χ₂ = 0 from plateauBCF_eq_zero_of_abs_ge hq2] using hδ.le
        · push Not at hq1 hq2
          have hnear := happrox q.1 q.2 (abs_le.mp hq1.le) (abs_le.mp hq2.le)
          rw [abs_sub_comm] at hnear
          rw [abs_mul, abs_of_nonneg hχ_nn]
          exact (mul_le_of_le_one_right (abs_nonneg _) hχ_le).trans hnear.le
    have hdecomp : f q - Ptilde q =
        (f q - ∑ i : Fin m, a i q.1 * b i q.2) * (χ₁ * χ₂) + f q * (1 - χ₁ * χ₂) := by
      rw [hPeq]; ring
    have hsecond : |f q * (1 - χ₁ * χ₂)| ≤ ‖f‖ * ((1 - χ₁) + (1 - χ₂)) := by
      have hfq : |f q| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm q
      rw [abs_mul, abs_of_nonneg h1nn]
      exact mul_le_mul hfq h1mχ h1nn (norm_nonneg f)
    rw [hdecomp]
    exact (abs_add_le _ _).trans (add_le_add hfirst hsecond)
  have h_fiber : ∀ p : ℝ × ℝ, |g_η p - ptilde_η p| ≤
      δ + ‖f‖ * ((1 - youngPairing (η p.1) (plateauBCF (K : ℝ))) +
        (1 - youngPairing (η p.2) (plateauBCF (K : ℝ)))) := fun p ↦ by
    have := hprod.isProbabilityMeasure p
    have := hη.isProbabilityMeasure p.1
    have := hη.isProbabilityMeasure p.2
    have hPt_int : Integrable Ptilde ((η p.1).prod (η p.2)) := by
      rw [show Ptilde = fun q ↦ PtildeBCF q from funext hPtilde_eq]; exact PtildeBCF.integrable _
    dsimp only [g_η, ptilde_η]
    rw [youngPairing_apply, prodYoungMeasure_apply, ← integral_sub (f.integrable _) hPt_int]
    refine abs_integral_le_integral_abs.trans ?_
    have hp1_int : Integrable (fun q : ℝ × ℝ ↦ 1 - plateauBCF (K : ℝ) q.1)
        ((η p.1).prod (η p.2)) :=
      Integrable.of_bound (aestronglyMeasurable_const.sub
        ((plateauBCF (K : ℝ)).continuous.comp continuous_fst).aestronglyMeasurable) 2
        (.of_forall fun q ↦ by
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [plateauBCF_nonneg (K : ℝ) q.1, plateauBCF_le_one (K : ℝ) q.1])
    have hp2_int : Integrable (fun q : ℝ × ℝ ↦ 1 - plateauBCF (K : ℝ) q.2)
        ((η p.1).prod (η p.2)) :=
      Integrable.of_bound (aestronglyMeasurable_const.sub
        ((plateauBCF (K : ℝ)).continuous.comp continuous_snd).aestronglyMeasurable) 2
        (.of_forall fun q ↦ by
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [plateauBCF_nonneg (K : ℝ) q.2, plateauBCF_le_one (K : ℝ) q.2])
    have hrhs_int : Integrable (fun q : ℝ × ℝ ↦
        δ + ‖f‖ * ((1 - plateauBCF (K : ℝ) q.1) + (1 - plateauBCF (K : ℝ) q.2)))
        ((η p.1).prod (η p.2)) :=
      (integrable_const δ).add ((hp1_int.add hp2_int).const_mul ‖f‖)
    refine (integral_mono ((f.integrable _).sub hPt_int).abs hrhs_int h_ptwise_q).trans_eq ?_
    have hq1 : ∫ q : ℝ × ℝ, (1 - plateauBCF (K : ℝ) q.1) ∂((η p.1).prod (η p.2)) =
        1 - youngPairing (η p.1) (plateauBCF (K : ℝ)) := by
      let φ : ℝ → ℝ := fun t ↦ 1 - plateauBCF (K : ℝ) t
      have hfst : ∫ q : ℝ × ℝ, φ q.1 ∂((η p.1).prod (η p.2)) =
          (η p.2).real univ • ∫ t, φ t ∂(η p.1) := integral_fun_fst φ
      change ∫ q : ℝ × ℝ, φ q.1 ∂((η p.1).prod (η p.2)) = _
      rw [hfst, smul_eq_mul, probReal_univ, one_mul,
        integral_sub (integrable_const 1) ((plateauBCF (K : ℝ)).integrable _),
        integral_const, smul_eq_mul, probReal_univ, one_mul, youngPairing_apply]
    have hq2 : ∫ q : ℝ × ℝ, (1 - plateauBCF (K : ℝ) q.2) ∂((η p.1).prod (η p.2)) =
        1 - youngPairing (η p.2) (plateauBCF (K : ℝ)) := by
      let φ : ℝ → ℝ := fun t ↦ 1 - plateauBCF (K : ℝ) t
      have hsnd : ∫ q : ℝ × ℝ, φ q.2 ∂((η p.1).prod (η p.2)) =
          (η p.1).real univ • ∫ t, φ t ∂(η p.2) := integral_fun_snd φ
      change ∫ q : ℝ × ℝ, φ q.2 ∂((η p.1).prod (η p.2)) = _
      rw [hsnd, smul_eq_mul, probReal_univ, one_mul,
        integral_sub (integrable_const 1) ((plateauBCF (K : ℝ)).integrable _),
        integral_const, smul_eq_mul, probReal_univ, one_mul, youngPairing_apply]
    have hsum : ∫ q : ℝ × ℝ, ((1 - plateauBCF (K : ℝ) q.1) + (1 - plateauBCF (K : ℝ) q.2))
        ∂((η p.1).prod (η p.2)) =
        (∫ q : ℝ × ℝ, (1 - plateauBCF (K : ℝ) q.1) ∂((η p.1).prod (η p.2))) +
          ∫ q : ℝ × ℝ, (1 - plateauBCF (K : ℝ) q.2) ∂((η p.1).prod (η p.2)) :=
      integral_add hp1_int hp2_int
    have hconst_mul : ∫ q : ℝ × ℝ,
          ‖f‖ * ((1 - plateauBCF (K : ℝ) q.1) + (1 - plateauBCF (K : ℝ) q.2))
          ∂((η p.1).prod (η p.2)) =
        ‖f‖ * ∫ q : ℝ × ℝ, ((1 - plateauBCF (K : ℝ) q.1) + (1 - plateauBCF (K : ℝ) q.2))
          ∂((η p.1).prod (η p.2)) := integral_const_mul _ _
    have houter : ∫ q : ℝ × ℝ,
          (δ + ‖f‖ * ((1 - plateauBCF (K : ℝ) q.1) + (1 - plateauBCF (K : ℝ) q.2)))
          ∂((η p.1).prod (η p.2)) =
        (∫ _ : ℝ × ℝ, δ ∂((η p.1).prod (η p.2))) +
          ∫ q : ℝ × ℝ, ‖f‖ * ((1 - plateauBCF (K : ℝ) q.1) + (1 - plateauBCF (K : ℝ) q.2))
            ∂((η p.1).prod (η p.2)) :=
      integral_add (integrable_const δ) ((hp1_int.add hp2_int).const_mul ‖f‖)
    rw [houter, hconst_mul, hsum, integral_const, smul_eq_mul, probReal_univ, one_mul, hq1, hq2]
  have h_ptile_le : ∀ p : ℝ × ℝ, |g_η p - ptilde_η p| ≤ 2 * ‖f‖ + δ := fun p ↦ by
    have := hprod.isProbabilityMeasure p
    have := hη.isProbabilityMeasure p.1
    have := hη.isProbabilityMeasure p.2
    have hg_le : |g_η p| ≤ ‖f‖ := abs_youngPairing_boundedContinuousFunction_le _ f
    have hpt_le : |ptilde_η p| ≤ ‖f‖ + δ := by
      dsimp only [ptilde_η]
      have hPt_int : Integrable Ptilde ((η p.1).prod (η p.2)) := by
        rw [show Ptilde = fun q ↦ PtildeBCF q from funext hPtilde_eq]; exact PtildeBCF.integrable _
      have h1 := integral_mono hPt_int.abs (integrable_const (‖f‖ + δ)) hPtilde_bdd
      simp only [integral_const, smul_eq_mul, probReal_univ, one_mul] at h1
      exact abs_integral_le_integral_abs.trans h1
    exact (abs_sub _ _).trans (by linarith)
  have h1m_int_1d : Integrable (fun x : ℝ ↦ 1 - youngPairing (η x) (plateauBCF (K : ℝ)))
      unitMeasure := by
    refine Integrable.of_bound (aestronglyMeasurable_const.sub
      (hη.stronglyMeasurable_youngPairing
        (plateauBCF (K : ℝ)).continuous.stronglyMeasurable).aestronglyMeasurable)
      2 (.of_forall fun x ↦ ?_)
    have := hη.isProbabilityMeasure x
    have hle : |youngPairing (η x) (plateauBCF (K : ℝ))| ≤ 1 :=
      (abs_youngPairing_boundedContinuousFunction_le (η x) _).trans
        ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (plateauBCF_nonneg _ _)]; exact plateauBCF_le_one _ _)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [abs_le.mp hle]
  have hWB_int : Integrable (fun p : ℝ × ℝ ↦ clampVal (B : ℝ) (W p.1 p.2)) unitProdMeasure :=
    Integrable.mono' hW_int.abs
      ((continuous_clampVal (B : ℝ)).comp_aestronglyMeasurable hW_int.aestronglyMeasurable)
      (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; exact abs_clampVal_le_abs (Nat.cast_nonneg B) (W p.1 p.2))
  have hrhs1_int : Integrable (fun p : ℝ × ℝ ↦ (M_W + (B : ℝ)) * (δ + ‖f‖ *
      ((1 - youngPairing (η p.1) (plateauBCF (K : ℝ))) +
        (1 - youngPairing (η p.2) (plateauBCF (K : ℝ)))))) unitProdMeasure :=
    ((integrable_const δ).add (((h1m_int_1d.comp_fst unitMeasure).add
      (h1m_int_1d.comp_snd unitMeasure)).const_mul ‖f‖)).const_mul (M_W + (B : ℝ))
  have hrhs2_int : Integrable (fun p : ℝ × ℝ ↦
      (2 * ‖f‖ + δ) * |W p.1 p.2 - clampVal (B : ℝ) (W p.1 p.2)|) unitProdMeasure :=
    (hW_int.sub hWB_int).abs.const_mul (2 * ‖f‖ + δ)
  rw [← integral_sub hD_g_int hD_P_int]
  refine abs_integral_le_integral_abs.trans ?_
  have hmono : ∫ p, |(W_n p.1 p.2 - W p.1 p.2) * g_η p -
        (W_n p.1 p.2 - W p.1 p.2) * ptilde_η p| ∂unitProdMeasure ≤
      ∫ p, ((M_W + (B : ℝ)) * (δ + ‖f‖ *
          ((1 - youngPairing (η p.1) (plateauBCF (K : ℝ))) +
            (1 - youngPairing (η p.2) (plateauBCF (K : ℝ))))) +
        (2 * ‖f‖ + δ) * |W p.1 p.2 - clampVal (B : ℝ) (W p.1 p.2)|) ∂unitProdMeasure := by
    refine integral_mono_ae (hD_g_int.sub hD_P_int).abs (hrhs1_int.add hrhs2_int)
      (hW_n_bdd.mono fun p hp ↦ ?_)
    dsimp only
    have hsub_eq : (W_n p.1 p.2 - W p.1 p.2) * g_η p -
          (W_n p.1 p.2 - W p.1 p.2) * ptilde_η p =
        ((W_n p.1 p.2 - clampVal (B : ℝ) (W p.1 p.2)) +
          (clampVal (B : ℝ) (W p.1 p.2) - W p.1 p.2)) * (g_η p - ptilde_η p) := by ring
    rw [hsub_eq, abs_mul]
    have hdiff_bdd : |W_n p.1 p.2 - clampVal (B : ℝ) (W p.1 p.2)| ≤ M_W + (B : ℝ) :=
      (abs_sub _ _).trans (add_le_add hp (abs_clampVal_le (Nat.cast_nonneg B) (W p.1 p.2)))
    have htri : |(W_n p.1 p.2 - clampVal (B : ℝ) (W p.1 p.2)) +
          (clampVal (B : ℝ) (W p.1 p.2) - W p.1 p.2)| * |g_η p - ptilde_η p| ≤
        |W_n p.1 p.2 - clampVal (B : ℝ) (W p.1 p.2)| * |g_η p - ptilde_η p| +
          |clampVal (B : ℝ) (W p.1 p.2) - W p.1 p.2| * |g_η p - ptilde_η p| := by
      calc _ ≤ (|W_n p.1 p.2 - clampVal (B : ℝ) (W p.1 p.2)| +
              |clampVal (B : ℝ) (W p.1 p.2) - W p.1 p.2|) * |g_η p - ptilde_η p| :=
            mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
        _ = _ := add_mul _ _ _
    refine htri.trans (add_le_add ?_ ?_)
    · exact mul_le_mul hdiff_bdd (h_fiber p) (abs_nonneg _) ((abs_nonneg _).trans hdiff_bdd)
    · rw [abs_sub_comm (clampVal (B : ℝ) (W p.1 p.2)) (W p.1 p.2), mul_comm]
      exact mul_le_mul_of_nonneg_right (h_ptile_le p) (abs_nonneg _)
  exact hmono.trans_eq (integral_prod_tail_rhs h1m_int_1d (hW_int.sub hWB_int).abs)

/-- **Braides--Cicalese--Ruf convergence on `YoungMeasureSpace ℝ unitMeasure`**: if `W_n →_□ W` in
cut norm with `W ∈ L¹` and uniformly `L^∞`-bounded measurable kernels `|W_n n| ≤ M_W` a.e., and
`ν n → ν₀` narrowly in `YoungMeasureSpace ℝ unitMeasure`, then
`graphonFunctional (W_n n) f (ν n).toFun → graphonFunctional W f ν₀.toFun` for every
`f : ℝ × ℝ →ᵇ ℝ`. -/
theorem graphonFunctional_tendsto_of_bounded_Linf {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm W_n W) (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (hW_n_meas : ∀ n, AEStronglyMeasurable (Function.uncurry (W_n n)) unitProdMeasure)
    {M_W : ℝ} (hW_n_bdd : ∀ n, ∀ᵐ p ∂unitProdMeasure, |W_n n p.1 p.2| ≤ M_W)
    (f : ℝ × ℝ →ᵇ ℝ) {ν : ℕ → YoungMeasureSpace ℝ unitMeasure}
    {ν₀ : YoungMeasureSpace ℝ unitMeasure} (hν : Tendsto ν atTop (𝓝 ν₀)) :
    Tendsto (fun n ↦ graphonFunctional (W_n n) f (ν n).toFun) atTop
      (𝓝 (graphonFunctional W f ν₀.toFun)) := by
  have hM_W : 0 ≤ M_W := by
    obtain ⟨p, hp⟩ := (hW_n_bdd 0).exists
    exact (abs_nonneg _).trans hp
  have hW_n_int : ∀ n, Integrable (Function.uncurry (W_n n)) unitProdMeasure := fun n ↦
    Integrable.of_bound (hW_n_meas n) M_W ((hW_n_bdd n).mono fun _ hp ↦ by
      rw [Real.norm_eq_abs]
      change |W_n n _ _| ≤ M_W
      exact hp)
  let g_n : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    youngPairing (prodYoungMeasure (ν n).toFun (ν n).toFun p) f
  let g₀ : ℝ × ℝ → ℝ := fun p ↦ youngPairing (prodYoungMeasure ν₀.toFun ν₀.toFun p) f
  have hnarrow : TendstoNarrowly unitMeasure (fun n ↦ (ν n).toFun) ν₀.toFun :=
    YoungMeasureSpace.tendsto_iff_tendstoNarrowly.mp hν
  have hII_lim : Tendsto (fun n ↦ ∫ p, W p.1 p.2 * g_n n p ∂unitProdMeasure) atTop
      (𝓝 (∫ p, W p.1 p.2 * g₀ p ∂unitProdMeasure)) := by
    have ht := (tendstoNarrowly_prod_self (fun n ↦ (ν n).isYoung) ν₀.isYoung hnarrow) f
      (Function.uncurry W) hW_int
    rw [← unitProdMeasure_def] at ht
    change Tendsto (fun n ↦ ∫ p, g_n n p * W p.1 p.2 ∂unitProdMeasure) atTop
      (𝓝 (∫ p, g₀ p * W p.1 p.2 ∂unitProdMeasure)) at ht
    have heq_n : ∀ n, ∫ p, g_n n p * W p.1 p.2 ∂unitProdMeasure =
        ∫ p, W p.1 p.2 * g_n n p ∂unitProdMeasure := fun n ↦
      integral_congr_ae (.of_forall fun p ↦ mul_comm _ _)
    have heq_0 : ∫ p, g₀ p * W p.1 p.2 ∂unitProdMeasure =
        ∫ p, W p.1 p.2 * g₀ p ∂unitProdMeasure :=
      integral_congr_ae (.of_forall fun p ↦ mul_comm _ _)
    simpa only [heq_n, heq_0] using ht
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hII_lim (ε / 4) (by positivity)
  have hW_clamp := tendsto_integral_abs_sub_clampVal hW_int
  let η₁ : ℝ := ε / (4 * (2 * ‖f‖ + 2))
  have hη₁ : 0 < η₁ := by positivity
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.1 hW_clamp η₁ hη₁
  have hW_B_lt : (2 * ‖f‖ + 1) *
      ∫ p, |W p.1 p.2 - clampVal (B : ℝ) (W p.1 p.2)| ∂unitProdMeasure < ε / 4 := by
    have h1 := hB B le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h1
    have h2 : (2 * ‖f‖ + 1) * η₁ < ε / 4 := by
      simp only [η₁]; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg f]
    exact (mul_le_mul_of_nonneg_left h1.le (by positivity)).trans_lt h2
  let M_B : ℝ := M_W + (B : ℝ)
  have hM_B_nn : 0 ≤ M_B := add_nonneg hM_W (Nat.cast_nonneg B)
  let δ : ℝ := min 1 (ε / (9 * (M_B + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hMB_δ : M_B * δ < ε / 8 := by
    have h2 : M_B * (ε / (9 * (M_B + 1))) < ε / 8 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hM_B_nn]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_B_nn).trans_lt h2
  let τ : ℝ := ε / (33 * (M_B + 1) * (‖f‖ + 1))
  have hτ : 0 < τ := by positivity
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1
    (tendsto_integral_one_sub_plateauBCF (μ := unitMeasure) ν₀.isYoung) τ hτ
  have hν₀_tail : ∫ x, (1 - youngPairing (ν₀.toFun x) (plateauBCF (K : ℝ))) ∂unitMeasure < τ := by
    have hk := hK K le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x ↦
      zero_le_one_sub_youngPairing_plateauBCF ν₀.isYoung (K : ℝ) x)] at hk
  have htail_conv :
      Tendsto (fun n ↦ ∫ x, (1 - youngPairing ((ν n).toFun x) (plateauBCF (K : ℝ))) ∂unitMeasure)
        atTop (𝓝 (∫ x, (1 - youngPairing (ν₀.toFun x) (plateauBCF (K : ℝ))) ∂unitMeasure)) := by
    have heq : ∀ {σ : ℝ → Measure ℝ}, IsYoungMeasure σ →
        ∫ x, (1 - youngPairing (σ x) (plateauBCF (K : ℝ))) ∂unitMeasure =
          1 - ∫ x, youngPairing (σ x) (plateauBCF (K : ℝ)) * (1 : ℝ) ∂unitMeasure := fun {σ} hσ ↦ by
      have hint1 : Integrable (fun x ↦ youngPairing (σ x) (plateauBCF (K : ℝ))) unitMeasure :=
        Integrable.of_bound (hσ.stronglyMeasurable_youngPairing
          (plateauBCF (K : ℝ)).continuous.stronglyMeasurable).aestronglyMeasurable 1
          (.of_forall fun x ↦ by
            have := hσ.isProbabilityMeasure x
            rw [Real.norm_eq_abs]
            exact (abs_youngPairing_boundedContinuousFunction_le (σ x) _).trans
              ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun t ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (plateauBCF_nonneg _ _)]
                exact plateauBCF_le_one _ _))
      rw [integral_sub (integrable_const 1) hint1, integral_const, smul_eq_mul, probReal_univ,
        mul_one]
      simp_rw [mul_one]
    simp_rw [heq (ν _).isYoung, heq ν₀.isYoung]
    exact tendsto_const_nhds.sub (hnarrow (plateauBCF (K : ℝ)) (fun _ ↦ 1) (integrable_const 1))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 htail_conv τ hτ
  obtain ⟨m, a, b, happrox⟩ :=
    exists_tensorBCF_near_clamped (R := (K : ℝ) + 1) (by positivity) f hδ
  let ã : Fin m → ℝ →ᵇ ℝ := fun i ↦ a i * plateauBCF (K : ℝ)
  let btilde : Fin m → ℝ →ᵇ ℝ := fun i ↦ b i * plateauBCF (K : ℝ)
  let S : ℝ := ∑ i : Fin m, max ‖ã i‖ 1 * max ‖btilde i‖ 1
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (le_trans zero_le_one (le_max_right _ _))
  have hcut_mul : Tendsto (fun n ↦ S * cutNormBilin (fun x y ↦ W_n n x y - W x y)) atTop
      (𝓝 0) := by
    simpa only [mul_zero] using (tendstoCutNorm_iff.mp hcut).const_mul S
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.1 hcut_mul (ε / 4) (by positivity)
  refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn₃ : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hI_n_eq : graphonFunctional (W_n n) f (ν n).toFun =
      ∫ p, W_n n p.1 p.2 * g_n n p ∂unitProdMeasure := by
    simp only [graphonFunctional_def, g_n, youngPairing_apply, prodYoungMeasure_apply]
  have hI_0_eq : graphonFunctional W f ν₀.toFun =
      ∫ p, W p.1 p.2 * g₀ p ∂unitProdMeasure := by
    simp only [graphonFunctional_def, g₀, youngPairing_apply, prodYoungMeasure_apply]
  have hW_n_g_int : Integrable (fun p : ℝ × ℝ ↦ W_n n p.1 p.2 * g_n n p) unitProdMeasure :=
    integrable_uncurry_mul_youngPairing (hW_n_int n) (ν n).isYoung f
  have hW_g_int : Integrable (fun p : ℝ × ℝ ↦ W p.1 p.2 * g_n n p) unitProdMeasure :=
    integrable_uncurry_mul_youngPairing hW_int (ν n).isYoung f
  have hsplit : graphonFunctional (W_n n) f (ν n).toFun - graphonFunctional W f ν₀.toFun =
      (∫ p, (W_n n p.1 p.2 - W p.1 p.2) * g_n n p ∂unitProdMeasure) +
        (∫ p, W p.1 p.2 * g_n n p ∂unitProdMeasure -
          ∫ p, W p.1 p.2 * g₀ p ∂unitProdMeasure) := by
    have hdiff_eq : ∫ p, (W_n n p.1 p.2 - W p.1 p.2) * g_n n p ∂unitProdMeasure =
        ∫ p, W_n n p.1 p.2 * g_n n p ∂unitProdMeasure -
          ∫ p, W p.1 p.2 * g_n n p ∂unitProdMeasure := by
      rw [← integral_sub hW_n_g_int hW_g_int]
      congr 1; ext p; ring
    rw [hI_n_eq, hI_0_eq, hdiff_eq]
    ring
  let Ptilde : ℝ × ℝ → ℝ := fun q ↦ ∑ i : Fin m, ã i q.1 * btilde i q.2
  let ptilde_n : ℝ × ℝ → ℝ := fun p ↦ ∫ q, Ptilde q ∂(((ν n).toFun p.1).prod ((ν n).toFun p.2))
  have hν_tail : ∫ x, (1 - youngPairing ((ν n).toFun x) (plateauBCF (K : ℝ))) ∂unitMeasure <
      2 * τ := by
    have hdist := hN₂ n hn₂; rw [Real.dist_eq] at hdist; linarith [(abs_sub_lt_iff.mp hdist).1]
  have hMB_tail : M_B * (2 * ‖f‖ *
      ∫ x, (1 - youngPairing ((ν n).toFun x) (plateauBCF (K : ℝ))) ∂unitMeasure) < ε / 8 := by
    have h1 : M_B * (2 * ‖f‖ *
          ∫ x, (1 - youngPairing ((ν n).toFun x) (plateauBCF (K : ℝ))) ∂unitMeasure) ≤
        M_B * (2 * ‖f‖ * (2 * τ)) := by gcongr
    have h2 : M_B * (2 * ‖f‖ * (2 * τ)) < ε / 8 := by
      have hprod_eq : M_B * (2 * ‖f‖ * (2 * τ)) =
          (4 * M_B * ‖f‖ / (33 * (M_B + 1) * (‖f‖ + 1))) * ε := by simp only [τ]; field_simp; ring
      have hrat : 4 * M_B * ‖f‖ / (33 * (M_B + 1) * (‖f‖ + 1)) < 1 / 8 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hM_B_nn, norm_nonneg f]
      rw [hprod_eq]; nlinarith
    exact h1.trans_lt h2
  have hdiff_tail : |∫ p, (W_n n p.1 p.2 - W p.1 p.2) * g_n n p ∂unitProdMeasure -
      ∫ p, (W_n n p.1 p.2 - W p.1 p.2) * ptilde_n p ∂unitProdMeasure| < ε / 2 := by
    have hb := prod_tail_diff_bound hW_int (hW_n_meas n) (hW_n_bdd n) f (ν n).isYoung B K
      hδ happrox
    have hW_diff_nn : 0 ≤ ∫ p, |W p.1 p.2 - clampVal (B : ℝ) (W p.1 p.2)| ∂unitProdMeasure :=
      integral_nonneg fun _ ↦ abs_nonneg _
    have h2fd : (2 * ‖f‖ + δ) *
          ∫ p, |W p.1 p.2 - clampVal (B : ℝ) (W p.1 p.2)| ∂unitProdMeasure ≤
        (2 * ‖f‖ + 1) * ∫ p, |W p.1 p.2 - clampVal (B : ℝ) (W p.1 p.2)| ∂unitProdMeasure := by
      gcongr
    have hsplit_rhs : M_B * (δ + 2 * ‖f‖ *
          ∫ x, (1 - youngPairing ((ν n).toFun x) (plateauBCF (K : ℝ))) ∂unitMeasure) =
        M_B * δ + M_B * (2 * ‖f‖ *
          ∫ x, (1 - youngPairing ((ν n).toFun x) (plateauBCF (K : ℝ))) ∂unitMeasure) := by ring
    dsimp only [g_n, ptilde_n, Ptilde, ã, btilde, M_B] at hb hsplit_rhs ⊢
    linarith [hb]
  have hD_int : Integrable (Function.uncurry fun x y ↦ W_n n x y - W x y) unitProdMeasure :=
    (hW_n_int n).sub hW_int
  have hP_cut : |∫ p, (W_n n p.1 p.2 - W p.1 p.2) * ptilde_n p ∂unitProdMeasure| < ε / 4 := by
    have hle := abs_integral_mul_tensorSum_le_cutNormBilin hD_int (ν n).isYoung ã btilde
    have hlt := hN₃ n hn₃
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hS_nn (cutNormBilin_nonneg _))] at hlt
    exact hle.trans_lt hlt
  have hII_lt : |∫ p, W p.1 p.2 * g_n n p ∂unitProdMeasure -
      ∫ p, W p.1 p.2 * g₀ p ∂unitProdMeasure| < ε / 4 := by
    simpa only [Real.dist_eq] using hN₁ n hn₁
  rw [Real.dist_eq, hsplit]
  have htri1 := abs_add_le (∫ p, (W_n n p.1 p.2 - W p.1 p.2) * g_n n p ∂unitProdMeasure)
    (∫ p, W p.1 p.2 * g_n n p ∂unitProdMeasure - ∫ p, W p.1 p.2 * g₀ p ∂unitProdMeasure)
  have htri2 := abs_add_le
    (∫ p, (W_n n p.1 p.2 - W p.1 p.2) * g_n n p ∂unitProdMeasure -
      ∫ p, (W_n n p.1 p.2 - W p.1 p.2) * ptilde_n p ∂unitProdMeasure)
    (∫ p, (W_n n p.1 p.2 - W p.1 p.2) * ptilde_n p ∂unitProdMeasure)
  rw [sub_add_cancel] at htri2
  linarith

end CutNormConvergence

section Limit2Gamma

private lemma tendstoGamma_of_tendsto_real {X : Type*} [TopologicalSpace X]
    {F : ℕ → X → ℝ} {F₀ : X → ℝ}
    (hpt : ∀ ⦃ν : ℕ → X⦄ ⦃ν₀ : X⦄, Tendsto ν atTop (𝓝 ν₀) →
      Tendsto (fun n ↦ F n (ν n)) atTop (𝓝 (F₀ ν₀))) :
    TauCeti.TendstoGamma (fun n x ↦ (F n x : EReal)) (fun x ↦ (F₀ x : EReal)) where
  le_liminf ν₀ ν hν := by
    have hlim : Tendsto (fun n ↦ (F n (ν n) : EReal)) atTop (𝓝 (F₀ ν₀ : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp (hpt hν)
    rw [hlim.liminf_eq]
  exists_tendsto_limsup_le ν₀ := by
    refine ⟨fun _ ↦ ν₀, tendsto_const_nhds, ?_⟩
    have hlim : Tendsto (fun n ↦ (F n ν₀ : EReal)) atTop (𝓝 (F₀ ν₀ : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp (hpt tendsto_const_nhds)
    rw [hlim.limsup_eq]

/-- **Limit (2) Theorem (`I_n →_Γ I` on `YoungMeasureSpace`)**: under cut-norm convergence
`W_n →_□ W` with `W ∈ L¹` and uniformly `L^∞`-bounded measurable kernels `|W_n n| ≤ M_W` a.e.,
`graphonFunctional (W_n n) f` `Γ`-converges sequentially to `graphonFunctional W f` in the narrow
topology on `YoungMeasureSpace ℝ unitMeasure` for every `f : ℝ × ℝ →ᵇ ℝ`. -/
theorem tendstoGamma_graphonFunctional {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm W_n W) (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (hW_n_meas : ∀ n, AEStronglyMeasurable (Function.uncurry (W_n n)) unitProdMeasure)
    {M_W : ℝ} (hW_n_bdd : ∀ n, ∀ᵐ p ∂unitProdMeasure, |W_n n p.1 p.2| ≤ M_W)
    (f : ℝ × ℝ →ᵇ ℝ) :
    TauCeti.TendstoGamma
      (fun n (ν : YoungMeasureSpace ℝ unitMeasure) ↦
        (graphonFunctional (W_n n) f ν.toFun : EReal))
      (fun ν ↦ (graphonFunctional W f ν.toFun : EReal)) :=
  tendstoGamma_of_tendsto_real fun _ _ hν ↦
    graphonFunctional_tendsto_of_bounded_Linf hcut hW_int hW_n_meas hW_n_bdd f hν

/-- Filter-indexed version of `tendstoGamma_graphonFunctional` along `atTop`. -/
theorem tendstoGammaFilter_graphonFunctional {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm W_n W) (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (hW_n_meas : ∀ n, AEStronglyMeasurable (Function.uncurry (W_n n)) unitProdMeasure)
    {M_W : ℝ} (hW_n_bdd : ∀ n, ∀ᵐ p ∂unitProdMeasure, |W_n n p.1 p.2| ≤ M_W)
    (f : ℝ × ℝ →ᵇ ℝ) :
    TauCeti.TendstoGammaFilter atTop
      (fun n (ν : YoungMeasureSpace ℝ unitMeasure) ↦
        (graphonFunctional (W_n n) f ν.toFun : EReal))
      (fun ν ↦ (graphonFunctional W f ν.toFun : EReal)) :=
  PaperLib.Analysis.CalculusOfVariations.TendstoGamma.tendstoGammaFilter
    (tendstoGamma_graphonFunctional hcut hW_int hW_n_meas hW_n_bdd f)

/-- **Limit (2) on `BoundedYoungMeasure`**: under cut-norm convergence `W_n →_□ W` with `W ∈ L¹`
and uniform `L¹` bound `sup_n ‖W_n‖₁ ≤ C_W`, `graphonFunctional (W_n n) f` `Γ`-converges
sequentially to `graphonFunctional W f` on `BoundedYoungMeasure ℝ unitMeasure R`. -/
theorem tendstoGamma_graphonFunctional_bounded {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm W_n W) (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (hW_n_int : ∀ n, Integrable (Function.uncurry (W_n n)) unitProdMeasure)
    {C_W : ℝ} (hW_n_L1 : ∀ n, ∫ p, |W_n n p.1 p.2| ∂unitProdMeasure ≤ C_W)
    (f : ℝ × ℝ →ᵇ ℝ) (R : ℝ) :
    TauCeti.TendstoGamma
      (fun n (ν : BoundedYoungMeasure ℝ unitMeasure R) ↦
        (graphonFunctional (W_n n) f ν.toFun : EReal))
      (fun ν ↦ (graphonFunctional W f ν.toFun : EReal)) :=
  tendstoGamma_of_tendsto_real fun _ _ hν ↦
    graphonFunctional_tendsto_of_boundedYoungMeasure hcut hW_int hW_n_int hW_n_L1 f hν

/-- Filter-indexed version of `tendstoGamma_graphonFunctional_bounded` along `atTop`. -/
theorem tendstoGammaFilter_graphonFunctional_bounded {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm W_n W) (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (hW_n_int : ∀ n, Integrable (Function.uncurry (W_n n)) unitProdMeasure)
    {C_W : ℝ} (hW_n_L1 : ∀ n, ∫ p, |W_n n p.1 p.2| ∂unitProdMeasure ≤ C_W)
    (f : ℝ × ℝ →ᵇ ℝ) (R : ℝ) :
    TauCeti.TendstoGammaFilter atTop
      (fun n (ν : BoundedYoungMeasure ℝ unitMeasure R) ↦
        (graphonFunctional (W_n n) f ν.toFun : EReal))
      (fun ν ↦ (graphonFunctional W f ν.toFun : EReal)) :=
  PaperLib.Analysis.CalculusOfVariations.TendstoGamma.tendstoGammaFilter
    (tendstoGamma_graphonFunctional_bounded hcut hW_int hW_n_int hW_n_L1 f R)

/-- Nonnegative-kernel variant of `tendstoGamma_graphonFunctional_bounded`. -/
theorem tendstoGamma_graphonFunctional_bounded_nonneg {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm W_n W)
    (hW_nn : ∀ n, ∀ᵐ p ∂unitProdMeasure, 0 ≤ W_n n p.1 p.2)
    (hW_n_int : ∀ n, Integrable (Function.uncurry (W_n n)) unitProdMeasure)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (f : ℝ × ℝ →ᵇ ℝ) (R : ℝ) :
    TauCeti.TendstoGamma
      (fun n (ν : BoundedYoungMeasure ℝ unitMeasure R) ↦
        (graphonFunctional (W_n n) f ν.toFun : EReal))
      (fun ν ↦ (graphonFunctional W f ν.toFun : EReal)) :=
  tendstoGamma_of_tendsto_real fun _ _ hν ↦
    graphonFunctional_tendsto_of_boundedYoungMeasure_nonneg hcut hW_nn hW_n_int hW_int f hν

end Limit2Gamma

section Limit2TV

private lemma graphonTV_eq_two_mul_tvClampedBCF (W : ℝ → ℝ → ℝ) {ν : ℝ → Measure ℝ}
    (hν : IsBinaryYoungMeasure ν) :
    graphonTV W ν = ((2 * graphonFunctional W tvClampedBCF ν : ℝ) : EReal) := by
  rw [graphonTV_of_isBinary hν, graphonFunctional_tvClampedBCF_of_isBinary W hν]

private lemma two_mul_tvClampedBCF_le_graphonTV (W : ℝ → ℝ → ℝ) (ν : ℝ → Measure ℝ) :
    ((2 * graphonFunctional W tvClampedBCF ν : ℝ) : EReal) ≤ graphonTV W ν := by
  by_cases hbin : IsBinaryYoungMeasure ν
  · rw [graphonTV_eq_two_mul_tvClampedBCF W hbin]
  · rw [graphonTV_of_not_isBinary hbin]
    exact le_top

/-- **Limit (2) Corollary (`TV^{W_n} →_Γ TV^W` on `YoungMeasureSpace`)**: under cut-norm
convergence `W_n →_□ W` with `W ∈ L¹` and uniformly `L^∞`-bounded measurable kernels
`|W_n n| ≤ M_W` a.e., `graphonTV (W_n n)` `Γ`-converges to `graphonTV W` on
`YoungMeasureSpace ℝ unitMeasure`. -/
theorem tendstoGamma_graphonTV {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm W_n W) (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (hW_n_meas : ∀ n, AEStronglyMeasurable (Function.uncurry (W_n n)) unitProdMeasure)
    {M_W : ℝ} (hW_n_bdd : ∀ n, ∀ᵐ p ∂unitProdMeasure, |W_n n p.1 p.2| ≤ M_W) :
    TauCeti.TendstoGamma
      (fun n (ν : YoungMeasureSpace ℝ unitMeasure) ↦ graphonTV (W_n n) ν.toFun)
      (fun ν ↦ graphonTV W ν.toFun) where
  le_liminf ν₀ ν hν := by
    by_cases hbin : IsBinaryYoungMeasure ν₀.toFun
    · have hpt := graphonFunctional_tendsto_of_bounded_Linf hcut hW_int hW_n_meas hW_n_bdd
        tvClampedBCF hν
      have hlim : Tendsto (fun n ↦
          ((2 * graphonFunctional (W_n n) tvClampedBCF (ν n).toFun : ℝ) : EReal)) atTop
          (𝓝 ((2 * graphonFunctional W tvClampedBCF ν₀.toFun : ℝ) : EReal)) :=
        (continuous_coe_real_ereal.tendsto _).comp (hpt.const_mul 2)
      rw [graphonTV_eq_two_mul_tvClampedBCF W hbin, ← hlim.liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall fun n ↦
        two_mul_tvClampedBCF_le_graphonTV (W_n n) (ν n).toFun)
    · rw [graphonTV_of_not_isBinary hbin]
      have hopen : IsOpen {η : YoungMeasureSpace ℝ unitMeasure | IsBinaryYoungMeasure η.toFun}ᶜ :=
        isClosed_isBinaryYoungMeasure.isOpen_compl
      have hev_not : ∀ᶠ n in atTop, ¬ IsBinaryYoungMeasure (ν n).toFun :=
        hν.eventually (hopen.mem_nhds hbin)
      have hev_top : (fun n ↦ graphonTV (W_n n) (ν n).toFun) =ᶠ[atTop] fun _ ↦ (⊤ : EReal) :=
        hev_not.mono fun n hn ↦ graphonTV_of_not_isBinary hn
      rw [liminf_congr hev_top, liminf_const]
  exists_tendsto_limsup_le ν₀ := by
    refine ⟨fun _ ↦ ν₀, tendsto_const_nhds, ?_⟩
    by_cases hbin : IsBinaryYoungMeasure ν₀.toFun
    · have hpt := graphonFunctional_tendsto_of_bounded_Linf hcut hW_int hW_n_meas hW_n_bdd
        tvClampedBCF (tendsto_const_nhds (x := ν₀))
      have hlim : Tendsto (fun n ↦ graphonTV (W_n n) ν₀.toFun) atTop
          (𝓝 (graphonTV W ν₀.toFun)) := by
        simp_rw [graphonTV_eq_two_mul_tvClampedBCF _ hbin]
        exact (continuous_coe_real_ereal.tendsto _).comp (hpt.const_mul 2)
      rw [hlim.limsup_eq]
    · rw [graphonTV_of_not_isBinary hbin]
      exact le_top

/-- Filter-indexed version of `tendstoGamma_graphonTV` along `atTop`. -/
theorem tendstoGammaFilter_graphonTV {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm W_n W) (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (hW_n_meas : ∀ n, AEStronglyMeasurable (Function.uncurry (W_n n)) unitProdMeasure)
    {M_W : ℝ} (hW_n_bdd : ∀ n, ∀ᵐ p ∂unitProdMeasure, |W_n n p.1 p.2| ≤ M_W) :
    TauCeti.TendstoGammaFilter atTop
      (fun n (ν : YoungMeasureSpace ℝ unitMeasure) ↦ graphonTV (W_n n) ν.toFun)
      (fun ν ↦ graphonTV W ν.toFun) :=
  PaperLib.Analysis.CalculusOfVariations.TendstoGamma.tendstoGammaFilter
    (tendstoGamma_graphonTV hcut hW_int hW_n_meas hW_n_bdd)

private lemma stepInterval_nonempty {m : ℕ} (hm : 0 < m) (i : Fin m) :
    ∃ x : ℝ, x ∈ stepInterval m i := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  by_cases hi0 : i.val = 0
  · refine ⟨1 / (2 * (m : ℝ)), ?_⟩
    rw [stepInterval_zero i hi0]
    exact ⟨by positivity, by
      rw [one_div, one_div, inv_lt_inv₀ (by positivity) hm_pos]
      linarith⟩
  · refine ⟨(i.val : ℝ) / (m : ℝ), ?_⟩
    rw [stepInterval_of_ne_zero i hi0]
    exact ⟨le_rfl, div_lt_div_of_pos_right (by linarith) hm_pos⟩

/-- The map sending `u : Fin m → ℝ` to its step-function Dirac Young measure
`x ↦ Measure.dirac (stepGraphFunction m u x)` is injective. -/
theorem stepGraphFunction_dirac_injective (m : ℕ) :
    Function.Injective (fun u : Fin m → ℝ ↦ fun x ↦ Measure.dirac (stepGraphFunction m u x)) := by
  intro u₁ u₂ heq
  by_cases hm : m = 0
  · subst hm
    exact funext fun i ↦ i.elim0
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    ext i
    obtain ⟨x, hx⟩ := stepInterval_nonempty hm_pos i
    have hdir : Measure.dirac (u₁ i) = Measure.dirac (u₂ i) := by
      have h1 := congrFun heq x
      dsimp only at h1
      rwa [stepGraphFunction_apply_of_mem u₁ hx, stepGraphFunction_apply_of_mem u₂ hx] at h1
    have heval := congrArg (fun μ : Measure ℝ ↦ ∫ t, t ∂μ) hdir
    simpa only [integral_dirac] using heval

/-- Extended-real discrete step-graph total variation functional on
`BoundedYoungMeasure ℝ unitMeasure R`: equal to `graphTVScaled m A u` when `ν.toFun` is the Dirac
Young measure of `stepGraphFunction m u` for a binary `u : Fin m → {-1, 1}`, and `⊤` otherwise. -/
noncomputable def stepTVFunctional {R : ℝ} (m : ℕ) (A : Fin m → Fin m → ℝ)
    (ν : BoundedYoungMeasure ℝ unitMeasure R) : EReal := by
  classical
  exact if h : ∃ u : Fin m → ℝ, IsBinaryGraphFn u ∧
      ν.toFun = fun x ↦ Measure.dirac (stepGraphFunction m u x) then
    graphTVScaled m A h.choose
  else ⊤

/-- Evaluation of `stepTVFunctional` at the Dirac Young measure of a binary step graph function. -/
theorem stepTVFunctional_eq_graphTVScaled {R : ℝ} {m : ℕ} (A : Fin m → Fin m → ℝ)
    {ν : BoundedYoungMeasure ℝ unitMeasure R} {u : Fin m → ℝ} (hu : IsBinaryGraphFn u)
    (hν : ν.toFun = fun x ↦ Measure.dirac (stepGraphFunction m u x)) :
    stepTVFunctional m A ν = graphTVScaled m A u := by
  have hex : ∃ u' : Fin m → ℝ, IsBinaryGraphFn u' ∧
      ν.toFun = fun x ↦ Measure.dirac (stepGraphFunction m u' x) := ⟨u, hu, hν⟩
  unfold stepTVFunctional
  split_ifs
  congr 1
  exact stepGraphFunction_dirac_injective m (hex.choose_spec.2.symm.trans hν)

/-- Outside the binary step-graph Dirac locus, `stepTVFunctional` evaluates to `⊤`. -/
theorem stepTVFunctional_of_not_exists {R : ℝ} {m : ℕ} (A : Fin m → Fin m → ℝ)
    {ν : BoundedYoungMeasure ℝ unitMeasure R}
    (h : ¬ ∃ u : Fin m → ℝ, IsBinaryGraphFn u ∧
      ν.toFun = fun x ↦ Measure.dirac (stepGraphFunction m u x)) :
    stepTVFunctional m A ν = ⊤ := by
  unfold stepTVFunctional
  split_ifs
  rfl

/-- On the binary step-graph Dirac locus for `0 < m`, `stepTVFunctional m A ν` coincides with
`graphonTV (stepGraphonFn m A) ν.toFun`. -/
theorem stepTVFunctional_eq_graphonTV {R : ℝ} {m : ℕ} (hm : 0 < m) (A : Fin m → Fin m → ℝ)
    {ν : BoundedYoungMeasure ℝ unitMeasure R} {u : Fin m → ℝ} (hu : IsBinaryGraphFn u)
    (hν : ν.toFun = fun x ↦ Measure.dirac (stepGraphFunction m u x)) :
    stepTVFunctional m A ν = graphonTV (stepGraphonFn m A) ν.toFun := by
  rw [stepTVFunctional_eq_graphTVScaled A hu hν,
    graphTVScaled_eq_graphonTV_dirac_stepGraphFunction hm A hu, hν]

private lemma integral_abs_stepGraphonFn {m : ℕ} (hm : 0 < m) (A : Fin m → Fin m → ℝ) :
    ∫ p, |stepGraphonFn m A p.1 p.2| ∂unitProdMeasure =
      (1 / (m : ℝ) ^ 2) * ∑ i : Fin m, ∑ j : Fin m, |A i j| := by
  have heq := integral_stepGraphonFn_mul_comp hm (fun i j ↦ |A i j|) (fun _ ↦ (1 : ℝ))
    (fun _ ↦ (1 : ℝ))
  have hae : ∀ᵐ p : ℝ × ℝ ∂unitProdMeasure,
      p.1 ∈ unitOpenInterval ∧ p.2 ∈ unitOpenInterval :=
    ((Measure.quasiMeasurePreserving_fst (μ := unitMeasure) (ν := unitMeasure)).ae
      ae_mem_unitOpenInterval).and
      ((Measure.quasiMeasurePreserving_snd (μ := unitMeasure) (ν := unitMeasure)).ae
        ae_mem_unitOpenInterval)
  have hkern : (fun p : ℝ × ℝ ↦ stepGraphonFn m (fun i j ↦ |A i j|) p.1 p.2 * 1) =ᵐ[
      unitProdMeasure] fun p ↦ |stepGraphonFn m A p.1 p.2| := by
    refine hae.mono fun p ⟨hp1, hp2⟩ ↦ ?_
    rw [← iUnion_stepInterval_eq_unitOpenInterval hm, Set.mem_iUnion] at hp1 hp2
    obtain ⟨i, hi⟩ := hp1
    obtain ⟨j, hj⟩ := hp2
    dsimp only
    rw [stepGraphonFn_apply_of_mem (fun i j ↦ |A i j|) hi hj, stepGraphonFn_apply_of_mem A hi hj,
      mul_one]
  rw [← integral_congr_ae hkern]
  simpa only [mul_one] using heq

private lemma stepGraphonFn_nonneg {m : ℕ} {A : Fin m → Fin m → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (x y : ℝ) : 0 ≤ stepGraphonFn m A x y := by
  rw [stepGraphonFn_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    Set.indicator_nonneg (fun _ _ ↦ hA i j) _

/-- **Limit (2) Corollary (`TV^{W_n} →_Γ TV^W` for discrete binary step functions on
`BoundedYoungMeasure`)**: if `m n > 0`, `m n → ∞`, `stepGraphonFn (m n) (A n) →_□ W` in cut norm
with `W ∈ L¹` and uniform discrete `L¹` bound `(1 / m n^2) ∑_{i, j} |A n i j| ≤ C_W`, and
`1 ≤ R`, then `stepTVFunctional (m n) (A n)` `Γ`-converges sequentially to `graphonTV W` on
`BoundedYoungMeasure ℝ unitMeasure R`. -/
theorem tendstoGamma_stepGraphTV {m : ℕ → ℕ} (hm : ∀ n, 0 < m n) (hm_top : Tendsto m atTop atTop)
    (A : ∀ n, Fin (m n) → Fin (m n) → ℝ) {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm (fun n ↦ stepGraphonFn (m n) (A n)) W)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    {C_W : ℝ} (hA_L1 : ∀ n, (1 / (m n : ℝ) ^ 2) * ∑ i, ∑ j, |A n i j| ≤ C_W)
    {R : ℝ} (hR : 1 ≤ R) :
    TauCeti.TendstoGamma
      (fun n (ν : BoundedYoungMeasure ℝ unitMeasure R) ↦ stepTVFunctional (m n) (A n) ν)
      (fun ν ↦ graphonTV W ν.toFun) := by
  have hW_n_int : ∀ n, Integrable (Function.uncurry (stepGraphonFn (m n) (A n)))
      unitProdMeasure := fun n ↦ integrable_uncurry_stepGraphonFn (m n) (A n)
  have hW_n_L1 : ∀ n, ∫ p, |stepGraphonFn (m n) (A n) p.1 p.2| ∂unitProdMeasure ≤ C_W := fun n ↦ by
    rw [integral_abs_stepGraphonFn (hm n) (A n)]
    exact hA_L1 n
  refine ⟨fun ν₀ ν hν ↦ ?_, fun ν₀ ↦ ?_⟩
  · by_cases hbin : IsBinaryYoungMeasure ν₀.toFun
    · have hpt := graphonFunctional_tendsto_of_boundedYoungMeasure hcut hW_int hW_n_int hW_n_L1
        tvClampedBCF hν
      have hlim : Tendsto (fun n ↦ ((2 * graphonFunctional (stepGraphonFn (m n) (A n))
          tvClampedBCF (ν n).toFun : ℝ) : EReal)) atTop
          (𝓝 ((2 * graphonFunctional W tvClampedBCF ν₀.toFun : ℝ) : EReal)) :=
        (continuous_coe_real_ereal.tendsto _).comp (hpt.const_mul 2)
      rw [graphonTV_eq_two_mul_tvClampedBCF W hbin, ← hlim.liminf_eq]
      refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
      by_cases hex : ∃ u : Fin (m n) → ℝ, IsBinaryGraphFn u ∧
          (ν n).toFun = fun x ↦ Measure.dirac (stepGraphFunction (m n) u x)
      · obtain ⟨u, hu, heq⟩ := hex
        rw [stepTVFunctional_eq_graphonTV (hm n) (A n) hu heq]
        exact two_mul_tvClampedBCF_le_graphonTV (stepGraphonFn (m n) (A n)) (ν n).toFun
      · rw [stepTVFunctional_of_not_exists (A n) hex]
        exact le_top
    · rw [graphonTV_of_not_isBinary hbin]
      have hopen : IsOpen {η : BoundedYoungMeasure ℝ unitMeasure R |
          IsBinaryYoungMeasure η.toFun}ᶜ :=
        (isClosed_isBinaryYoungMeasure_bounded R).isOpen_compl
      have hev_not : ∀ᶠ n in atTop, ¬ IsBinaryYoungMeasure (ν n).toFun :=
        hν.eventually (hopen.mem_nhds hbin)
      have hev_top : (fun n ↦ stepTVFunctional (m n) (A n) (ν n)) =ᶠ[atTop]
          fun _ ↦ (⊤ : EReal) := by
        refine hev_not.mono fun n hn ↦ ?_
        refine stepTVFunctional_of_not_exists (A n) fun ⟨u, hu, heq⟩ ↦ hn ?_
        rw [heq]
        exact isBinaryYoungMeasure_dirac_stepGraphFunction (hm n) hu
      rw [liminf_congr hev_top, liminf_const]
  · by_cases hbin : IsBinaryYoungMeasure ν₀.toFun
    · obtain ⟨u, hu_bin, hu_bdd, hlim⟩ :=
        exists_binary_stepGraphFunction_tendsto_boundedYoungMeasure hR ν₀ hbin hm hm_top
      let ν_rec : ℕ → BoundedYoungMeasure ℝ unitMeasure R := fun n ↦
        ⟨fun x ↦ Measure.dirac (stepGraphFunction (m n) (u n) x), hu_bdd n⟩
      refine ⟨ν_rec, hlim, ?_⟩
      have hpt := graphonFunctional_tendsto_of_boundedYoungMeasure hcut hW_int hW_n_int hW_n_L1
        tvClampedBCF hlim
      have hev_eq : ∀ n, stepTVFunctional (m n) (A n) (ν_rec n) =
          ((2 * graphonFunctional (stepGraphonFn (m n) (A n))
            tvClampedBCF (ν_rec n).toFun : ℝ) : EReal) := fun n ↦ by
        rw [stepTVFunctional_eq_graphonTV (hm n) (A n) (hu_bin n) rfl,
          graphonTV_eq_two_mul_tvClampedBCF (stepGraphonFn (m n) (A n))
            (isBinaryYoungMeasure_dirac_stepGraphFunction (hm n) (hu_bin n))]
      simp_rw [hev_eq]
      have hlim_ereal : Tendsto (fun n ↦ ((2 * graphonFunctional (stepGraphonFn (m n) (A n))
          tvClampedBCF (ν_rec n).toFun : ℝ) : EReal)) atTop
          (𝓝 ((2 * graphonFunctional W tvClampedBCF ν₀.toFun : ℝ) : EReal)) :=
        (continuous_coe_real_ereal.tendsto _).comp (hpt.const_mul 2)
      rw [hlim_ereal.limsup_eq, graphonTV_eq_two_mul_tvClampedBCF W hbin]
    · rw [graphonTV_of_not_isBinary hbin]
      exact ⟨fun _ ↦ ν₀, tendsto_const_nhds, le_top⟩

/-- Filter-indexed version of `tendstoGamma_stepGraphTV` along `atTop`. -/
theorem tendstoGammaFilter_stepGraphTV {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (hm_top : Tendsto m atTop atTop) (A : ∀ n, Fin (m n) → Fin (m n) → ℝ) {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm (fun n ↦ stepGraphonFn (m n) (A n)) W)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    {C_W : ℝ} (hA_L1 : ∀ n, (1 / (m n : ℝ) ^ 2) * ∑ i, ∑ j, |A n i j| ≤ C_W)
    {R : ℝ} (hR : 1 ≤ R) :
    TauCeti.TendstoGammaFilter atTop
      (fun n (ν : BoundedYoungMeasure ℝ unitMeasure R) ↦ stepTVFunctional (m n) (A n) ν)
      (fun ν ↦ graphonTV W ν.toFun) :=
  PaperLib.Analysis.CalculusOfVariations.TendstoGamma.tendstoGammaFilter
    (tendstoGamma_stepGraphTV hm hm_top A hcut hW_int hA_L1 hR)

/-- Nonnegative-weight variant of `tendstoGamma_stepGraphTV`, deriving the uniform `L¹` bound
automatically from `0 ≤ A n i j` and cut-norm convergence. -/
theorem tendstoGamma_stepGraphTV_nonneg {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (hm_top : Tendsto m atTop atTop) {A : ∀ n, Fin (m n) → Fin (m n) → ℝ}
    (hA_nn : ∀ n i j, 0 ≤ A n i j) {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm (fun n ↦ stepGraphonFn (m n) (A n)) W)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure) {R : ℝ} (hR : 1 ≤ R) :
    TauCeti.TendstoGamma
      (fun n (ν : BoundedYoungMeasure ℝ unitMeasure R) ↦ stepTVFunctional (m n) (A n) ν)
      (fun ν ↦ graphonTV W ν.toFun) := by
  have hW_nn : ∀ n, ∀ᵐ p ∂unitProdMeasure, 0 ≤ stepGraphonFn (m n) (A n) p.1 p.2 := fun n ↦
    .of_forall fun p ↦ stepGraphonFn_nonneg (hA_nn n) p.1 p.2
  have hW_n_int : ∀ n, Integrable (Function.uncurry (stepGraphonFn (m n) (A n)))
      unitProdMeasure := fun n ↦ integrable_uncurry_stepGraphonFn (m n) (A n)
  obtain ⟨_, C_W, hC_W⟩ := l1_bdd_of_tendstoCutNorm_nonneg hW_nn hW_n_int hW_int hcut
  have hA_L1 : ∀ n, (1 / (m n : ℝ) ^ 2) * ∑ i, ∑ j, |A n i j| ≤ C_W := fun n ↦ by
    rw [← integral_abs_stepGraphonFn (hm n) (A n)]
    exact hC_W n
  exact tendstoGamma_stepGraphTV hm hm_top A hcut hW_int hA_L1 hR

end Limit2TV

section Limit2Compactness

/-- **Limit (2) Compactness Proposition**: if `0 < m n` and `graphTVScaled (m n) (A n) (u n) < M`
for all `n`, then every `u n` is binary (`IsBinaryGraphFn (u n)`) and there exist a strictly
increasing subsequence `φ : ℕ → ℕ` and a binary bounded Young measure
`ν : BoundedYoungMeasure ℝ unitMeasure 1` (`IsBinaryYoungMeasure ν.toFun`) such that the Dirac
Young measures `x ↦ Measure.dirac (stepGraphFunction (m (φ k)) (u (φ k)) x)` converge narrowly
to `ν.toFun`, as well as topologically in both `BoundedYoungMeasure ℝ unitMeasure 1` and
`YoungMeasureSpace ℝ unitMeasure`. -/
theorem exists_subseq_tendstoNarrowly_of_graphTVScaled_lt {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (A : ∀ n, Fin (m n) → Fin (m n) → ℝ) (u : ∀ n, Fin (m n) → ℝ) {M : ℝ}
    (hTV : ∀ n, graphTVScaled (m n) (A n) (u n) < (M : EReal)) :
    (∀ n, IsBinaryGraphFn (u n)) ∧
      ∃ (φ : ℕ → ℕ) (ν : BoundedYoungMeasure ℝ unitMeasure 1),
        StrictMono φ ∧
        IsBinaryYoungMeasure ν.toFun ∧
        TendstoNarrowly unitMeasure
          (fun k x ↦ Measure.dirac (stepGraphFunction (m (φ k)) (u (φ k)) x)) ν.toFun ∧
        (∃ hb : ∀ k, IsBoundedYoungMeasure unitMeasure
            (fun x ↦ Measure.dirac (stepGraphFunction (m (φ k)) (u (φ k)) x)) 1,
          Tendsto (fun k ↦ (⟨fun x ↦ Measure.dirac (stepGraphFunction (m (φ k)) (u (φ k)) x),
            hb k⟩ : BoundedYoungMeasure ℝ unitMeasure 1)) atTop (𝓝 ν)) ∧
        Tendsto (fun k ↦ (⟨fun x ↦ Measure.dirac (stepGraphFunction (m (φ k)) (u (φ k)) x),
          isYoungMeasure_dirac (measurable_stepGraphFunction (m (φ k)) (u (φ k)))⟩ :
            YoungMeasureSpace ℝ unitMeasure)) atTop (𝓝 ν.toYoungMeasureSpace) := by
  have hu_bin : ∀ n, IsBinaryGraphFn (u n) := fun n ↦ by
    rw [isBinaryGraphFn_iff]
    by_contra hnot
    have htop : graphTVScaled (m n) (A n) (u n) = ⊤ := by
      rw [graphTVScaled_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    have hlt := hTV n
    rw [htop] at hlt
    exact not_top_lt hlt
  have hu_abs : ∀ n i, |u n i| ≤ 1 := fun n i ↦ by
    rcases hu_bin n i with h | h <;> rw [h] <;> norm_num
  have hu_L1 : ∀ n, (1 / (m n : ℝ)) * ∑ i : Fin (m n), |u n i| ≤ 1 := fun n ↦ by
    have hsum : ∑ i : Fin (m n), |u n i| ≤ (m n : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ hu_abs n i).trans_eq (by simp)
    calc (1 / (m n : ℝ)) * ∑ i : Fin (m n), |u n i|
        ≤ (1 / (m n : ℝ)) * (m n : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel (Nat.cast_pos.mpr (hm n)).ne'
  obtain ⟨φ, ν₀, hφ, hnarrow⟩ :=
    exists_subseq_tendstoNarrowly_stepGraphFunction_of_L1_bdd hm u hu_L1
  have hlim_ym : Tendsto (fun k ↦
      (⟨fun x ↦ Measure.dirac (stepGraphFunction (m (φ k)) (u (φ k)) x),
        isYoungMeasure_dirac (measurable_stepGraphFunction (m (φ k)) (u (φ k)))⟩ :
          YoungMeasureSpace ℝ unitMeasure)) atTop (𝓝 ν₀) :=
    YoungMeasureSpace.tendsto_iff_tendstoNarrowly.mpr hnarrow
  have hν₀_bin : IsBinaryYoungMeasure ν₀.toFun :=
    isClosed_isBinaryYoungMeasure.mem_of_tendsto hlim_ym
      (Eventually.of_forall fun k ↦ isBinaryYoungMeasure_dirac_stepGraphFunction (hm (φ k))
        (hu_bin (φ k)))
  let ν : BoundedYoungMeasure ℝ unitMeasure 1 := ⟨ν₀.toFun, hν₀_bin.isBoundedYoungMeasure⟩
  have hν_ym : ν.toYoungMeasureSpace = ν₀ := YoungMeasureSpace.ext rfl
  have hb : ∀ k, IsBoundedYoungMeasure unitMeasure
      (fun x ↦ Measure.dirac (stepGraphFunction (m (φ k)) (u (φ k)) x)) 1 := fun k ↦
    isBoundedYoungMeasure_dirac_stepGraphFunction zero_le_one (hu_abs (φ k))
  refine ⟨hu_bin, φ, ν, hφ, hν₀_bin, hnarrow, ⟨hb, ?_⟩, ?_⟩
  · exact BoundedYoungMeasure.tendsto_iff_tendstoNarrowly.mpr hnarrow
  · rw [hν_ym]
    exact hlim_ym

end Limit2Compactness

end Papers.arxiv_2408_00422
