module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Wada, "Exponential decay property
   for eigenfunctions of quantum walks", arXiv:2403.04214 (v1),
   https://arxiv.org/abs/2403.04214. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04214.Setup
public import Papers.arxiv_2403_04214.SpectralCutoff

import PaperLib.Analysis.UnboundedOperator.StrongResolvent
import PaperLib.Analysis.OperatorIdeal.FiniteRank
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral
import TauCeti.Analysis.Normed.Operator.LinearPMap.Cayley
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

/-!
# Exponential Decay of Discrete-Spectrum Eigenfunctions

Formalizes `expMulOp` (`e^{\delta A}`), the main abstract exponential decay theorem for
eigenfunctions associated with discrete spectrum under finite propagation, and a concrete
infinite-dimensional non-vacuity witness on `ℓ²(ℕ, ℂ)` from Kazuyuki Wada, "Exponential decay
property for eigenfunctions of quantum walks" (`arXiv:2403.04214v1`, Section 2, lines 155–170
and 338–368: `\label{thm:main}`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2403.04214».expMulOp`
* `Papers.«arxiv-2403.04214».expStepWeightOp_domain_le_expMulOp_domain`
* `Papers.«arxiv-2403.04214».mem_domain_exp_of_mem_ker_discreteSpectrum`
* `Papers.«arxiv-2403.04214».mem_domain_exp_of_mem_ker_discreteSpectrum_dist`
* `Papers.«arxiv-2403.04214».exists_unitary_finitelyPropagates_discreteSpectrum`
-/

public section

noncomputable section

open Complex MeasureTheory Filter Topology Set ContinuousLinearMap TauCeti Function
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2403_04214

section ExponentialOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Unbounded exponential operator `e^{\delta A}` defined via the unbounded Borel functional
calculus of a self-adjoint operator `A`. -/
def expMulOp (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (δ : ℝ) : H →ₗ.[ℂ] H :=
  LinearPMap.borelFunc A hA (fun r ↦ Real.exp (δ * r))
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))

/-- Definitional unfolding of `expMulOp`. -/
theorem expMulOp_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (δ : ℝ) :
    expMulOp A hA δ = LinearPMap.borelFunc A hA (fun r ↦ Real.exp (δ * r))
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)) := (rfl)

/-- Domain membership characterization for `expMulOp`. -/
@[simp] theorem mem_expMulOp_domain_iff {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {δ : ℝ} (ψ : H) :
    ψ ∈ (expMulOp A hA δ).domain ↔
      Integrable (fun r : ℝ ↦ Real.exp (δ * r) ^ 2) ((A.spectralPVM hA).diag ψ) := by
  rw [expMulOp_def, LinearPMap.mem_borelFunc_domain_iff]

/-- Vector norm identity for `expMulOp`. -/
theorem norm_sq_expMulOp_apply {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {δ : ℝ}
    (ψ : (expMulOp A hA δ).domain) :
    ‖expMulOp A hA δ ψ‖ ^ 2 =
      ∫ r : ℝ, Real.exp (δ * r) ^ 2 ∂((A.spectralPVM hA).diag (ψ : H)) :=
  LinearPMap.norm_sq_borelFunc_apply hA _ ψ

/-- `expMulOp A hA δ` is self-adjoint. -/
theorem isSelfAdjoint_expMulOp (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (δ : ℝ) :
    IsSelfAdjoint (expMulOp A hA δ) :=
  LinearPMap.isSelfAdjoint_borelFunc hA _

/-- For a nonnegative self-adjoint operator `A` and `0 < b`, `0 ≤ δ`, the domain of
`e^{\Lambda(A)}` is contained in the domain of `e^{\delta A}`. -/
theorem expStepWeightOp_domain_le_expMulOp_domain {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    (hA_nn : A.IsNonnegative) {b δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) :
    (expStepWeightOp A hA b δ).domain ≤ (expMulOp A hA δ).domain := by
  intro ψ hψ
  rw [mem_expStepWeightOp_domain_iff] at hψ
  rw [mem_expMulOp_domain_iff]
  refine hψ.mono'
    ((Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id)).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [(A.spectralPVM hA).ae_diag_of_ae ψ
    (hA_nn.spectralPVM_ae_nonneg hA)] with r hr
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (mul_le_stepWeight hb hδ hr)) 2

end ExponentialOperator

section MainTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma proj_Ico_zero_add_proj_Ici_eq_one {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    (hA_nn : A.IsNonnegative) {R : ℝ} (hR : 0 ≤ R) :
    (A.spectralPVM hA).proj (Set.Ico 0 R) measurableSet_Ico +
      (A.spectralPVM hA).proj (Set.Ici R) measurableSet_Ici = 1 := by
  set P := A.spectralPVM hA
  have hsplit : (Set.Iio (0 : ℝ) ∪ Set.Ico 0 R) = Set.Iio R := by
    ext r; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ico]
    exact ⟨(·.elim (·.trans_le hR) (·.2)),
      fun hr ↦ if h0 : r < 0 then Or.inl h0 else Or.inr ⟨not_lt.mp h0, hr⟩⟩
  have hIioR : P.proj (Set.Ico 0 R) measurableSet_Ico = P.proj (Set.Iio R) measurableSet_Iio := by
    rw [← P.proj_congr hsplit (measurableSet_Iio.union measurableSet_Ico) measurableSet_Iio,
      P.proj_union measurableSet_Iio measurableSet_Ico
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1),
      hA_nn.spectralPVM_proj_Iio_zero hA, zero_add]
  rw [hIioR, ContinuousLinearMap.one_def,
    P.proj_congr (Set.compl_Iio (a := R)).symm measurableSet_Ici measurableSet_Iio.compl,
    P.proj_compl (Set.Iio R) measurableSet_Iio, add_sub_cancel]

/-- **Main exponential decay theorem**: if `U` is unitary, `A` is nonnegative self-adjoint,
`U` finitely propagates at step `b` with respect to `A`, `lam ∈ discreteSpectrum ℂ U`, and
`ψ ∈ ker(U - lam • 1)`, then `ψ ∈ dom(e^{\delta A})` for every `δ > 0` satisfying
`ENNReal.ofReal (2 * sinh (δ * b)) < spectralGap U lam`. -/
theorem mem_domain_exp_of_mem_ker_discreteSpectrum
    {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} (hA_nn : A.IsNonnegative)
    {b : ℝ} (hprop : FinitelyPropagatesAt U A hA b)
    {lam : ℂ} (hlam : lam ∈ discreteSpectrum ℂ U)
    {ψ : H} (hψ : ψ ∈ (U - lam • (1 : H →L[ℂ] H)).ker)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ENNReal.ofReal (2 * Real.sinh (δ * b)) < spectralGap U lam) :
    ψ ∈ (expMulOp A hA δ).domain := by
  have hb : 0 < b := (finitelyPropagatesAt_iff.mp hprop).1
  set P := A.spectralPVM hA
  set s := 2 * Real.sinh (δ * b)
  have hs_pos : 0 < s := by
    have hsinh : 0 < Real.sinh (δ * b) := by
      rw [Real.sinh_eq]
      linarith [Real.exp_lt_exp.mpr (show -(δ * b) < δ * b by nlinarith)]
    exact mul_pos two_pos hsinh
  obtain ⟨a, hsa, ha_gap⟩ : ∃ a : ℝ, s < a ∧ ENNReal.ofReal a < spectralGap U lam := by
    by_cases htop : spectralGap U lam = ⊤
    · exact ⟨s + 1, by linarith, htop ▸ ENNReal.ofReal_lt_top⟩
    · set gval : ℝ := (spectralGap U lam).toReal
      have hgpos : 0 < gval :=
        ENNReal.toReal_pos (spectralGap_pos_of_mem_discreteSpectrum hlam).ne' htop
      have hsg : s < gval := by
        rw [← ENNReal.ofReal_lt_ofReal_iff hgpos, ENNReal.ofReal_toReal htop]
        exact hgap
      refine ⟨(s + gval) / 2, by linarith, ?_⟩
      rw [show spectralGap U lam = ENNReal.ofReal gval from (ENNReal.ofReal_toReal htop).symm]
      exact (ENNReal.ofReal_lt_ofReal_iff hgpos).mpr (by linarith)
  obtain ⟨R, hR, hR_bd⟩ := norm_sub_smul_ge_of_proj_Ico_eq_zero hU hA hA_nn hlam ha_gap
  let P_lt : H →L[ℂ] H := P.proj (Set.Ico 0 R) measurableSet_Ico
  let P_R : H →L[ℂ] H := P.proj (Set.Ici R) measurableSet_Ici
  have hsplit_ψ : P_lt ψ + P_R ψ = ψ := by
    simpa [P_lt, P_R] using congrArg (· ψ) (proj_Ico_zero_add_proj_Ici_eq_one hA_nn hR.le)
  have hP_lt_mem : P_lt ψ ∈ (expStepWeightOp A hA b δ).domain :=
    (proj_mem_expStepWeightOp_domain_of_bdd (Real.exp_pos _).le measurableSet_Ico
      (fun r hr ↦ Real.exp_le_exp.mpr (stepWeight_le_ceilStep hb hδ.le hr.1 hr.2)) ψ).1
  let M : ℝ := (Real.exp (δ * ceilStep b (R + b)) + Real.exp (δ * ceilStep b R)) * ‖ψ‖
  let C : ℝ := M / (a - s)
  have hUψ : U ψ = lam • ψ := sub_eq_zero.mp (LinearMap.mem_ker.mp hψ)
  have hf_unif (N : ℕ) : ‖expCutoffOp A hA b δ N (P_R ψ)‖ ≤ C := by
    let E_N := expCutoffOp A hA b δ N
    let E_N_inv := expNegCutoffOp A hA b δ N
    let fN : H := E_N (P_R ψ)
    have hsupp : P_lt fN = 0 := by
      have hcomm := commute_expCutoffOp_proj A hA b δ N (Set.Ico 0 R) measurableSet_Ico
      have hdisj : Disjoint (Set.Ico 0 R) (Set.Ici R) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2 h1.2
      calc P_lt fN = (P_lt * E_N * P_R) ψ := rfl
        _ = (E_N * (P_lt * P_R)) ψ := by rw [← hcomm.eq, mul_assoc]
        _ = 0 := by rw [P.proj_mul_eq_zero_of_disjoint _ _ hdisj, mul_zero, zero_apply]
    have hlow : a * ‖fN‖ ≤ ‖U fN - lam • fN‖ := hR_bd fN hsupp
    have hid : U fN - lam • fN =
        ((U * E_N - E_N * U) * E_N_inv) fN + E_N ((U * P_R - P_R * U) ψ) := by
      have hlam_eq : lam • fN = (E_N * P_R * U) ψ := by
        change lam • E_N (P_R ψ) = E_N (P_R (U ψ))
        rw [hUψ, map_smul, map_smul]
      have halg : (U * (E_N * P_R) - (E_N * P_R) * U) =
          ((U * E_N - E_N * U) * E_N_inv) * (E_N * P_R) + E_N * (U * P_R - P_R * U) := by
        rw [mul_assoc ((U * E_N - E_N * U)) E_N_inv (E_N * P_R),
          ← mul_assoc E_N_inv E_N P_R, expNegCutoffOp_mul_expCutoffOp, one_mul]
        noncomm_ring
      calc U fN - lam • fN = (U * (E_N * P_R) - (E_N * P_R) * U) ψ := by
            rw [hlam_eq]; rfl
        _ = ((U * E_N - E_N * U) * E_N_inv) fN + E_N ((U * P_R - P_R * U) ψ) := by
            rw [halg]; rfl
    have hup : ‖U fN - lam • fN‖ ≤ s * ‖fN‖ + M := by
      rw [hid]
      exact (norm_add_le _ _).trans (add_le_add
        ((le_opNorm _ fN).trans (mul_le_mul_of_nonneg_right
          (norm_comm_expCutoffOp_mul_expNegCutoffOp_le hU hA_nn hprop hδ.le N) (norm_nonneg fN)))
        (norm_expCutoffOp_comm_proj_Ici_le hU hA_nn hprop hδ.le hR N ψ))
    exact (le_div_iff₀ (sub_pos.mpr hsa)).mpr (by nlinarith)
  have hP_R_mem : P_R ψ ∈ (expStepWeightOp A hA b δ).domain := by
    rw [mem_expStepWeightOp_domain_iff]
    let g : ℕ → ℝ → ℝ≥0∞ := fun N r ↦ ENNReal.ofReal (Real.exp (stepWeightCutoff b δ N r) ^ 2)
    let g_lim : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (Real.exp (stepWeight b δ r) ^ 2)
    have hg_meas (N : ℕ) : Measurable (g N) :=
      ((Real.continuous_exp.measurable.comp (measurable_stepWeightCutoff b δ N)).pow_const 2)
        |>.ennreal_ofReal
    have hg_mono : Monotone g := fun M N hMN r ↦ ENNReal.ofReal_le_ofReal <|
      pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr
        (stepWeightCutoff_mono_nat hb hδ.le hMN r)) 2
    have hg_tend (r : ℝ) : Tendsto (fun N : ℕ ↦ g N r) atTop (𝓝 (g_lim r)) := by
      refine ENNReal.tendsto_ofReal (((Real.continuous_exp.tendsto _).comp
        (tendsto_stepWeightCutoff hb r)).pow 2)
    have hlint := lintegral_tendsto_of_tendsto_of_monotone (μ := P.diag (P_R ψ))
      (fun N ↦ (hg_meas N).aemeasurable)
      (Eventually.of_forall fun r _ _ hMN ↦ hg_mono hMN r) (Eventually.of_forall hg_tend)
    have hlint_bd (N : ℕ) : ∫⁻ r : ℝ, g N r ∂(P.diag (P_R ψ)) ≤ ENNReal.ofReal (C ^ 2) := by
      have hintN : Integrable (fun r : ℝ ↦ Real.exp (stepWeightCutoff b δ N r) ^ 2)
          (P.diag (P_R ψ)) :=
        Integrable.of_bound
          ((Real.continuous_exp.measurable.comp
            (measurable_stepWeightCutoff b δ N)).pow_const 2).aestronglyMeasurable
          (Real.exp (|δ| * (N : ℝ) * |b|) ^ 2) (Eventually.of_forall fun r ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr
              ((le_abs_self _).trans (abs_stepWeightCutoff_le_abs b δ N r))) 2)
      rw [← ofReal_integral_eq_lintegral_ofReal hintN (Eventually.of_forall fun _ ↦ sq_nonneg _),
        ← norm_sq_expCutoffOp_apply A hA b δ N (P_R ψ)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hf_unif N) 2)
    have hfin : ∫⁻ r : ℝ, g_lim r ∂(P.diag (P_R ψ)) < ⊤ :=
      (le_of_tendsto hlint (Eventually.of_forall hlint_bd)).trans_lt ENNReal.ofReal_lt_top
    refine ⟨((Real.continuous_exp.measurable.comp
        (measurable_stepWeight b δ)).pow_const 2).aestronglyMeasurable, ?_⟩
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (sq_nonneg _), g_lim] using hfin
  have hψ_step : ψ ∈ (expStepWeightOp A hA b δ).domain := by
    rw [← hsplit_ψ]; exact Submodule.add_mem _ hP_lt_mem hP_R_mem
  exact expStepWeightOp_domain_le_expMulOp_domain hA_nn hb hδ.le hψ_step

/-- Corollary of `mem_domain_exp_of_mem_ker_discreteSpectrum` when `essentialSpectrum ℂ U` is
nonempty, phrased directly with `spectralDist U lam`. -/
theorem mem_domain_exp_of_mem_ker_discreteSpectrum_dist
    {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} (hA_nn : A.IsNonnegative)
    {b : ℝ} (hprop : FinitelyPropagatesAt U A hA b)
    {lam : ℂ} (hlam : lam ∈ discreteSpectrum ℂ U)
    (hess : (essentialSpectrum ℂ U).Nonempty)
    {ψ : H} (hψ : ψ ∈ (U - lam • (1 : H →L[ℂ] H)).ker)
    {δ : ℝ} (hδ : 0 < δ)
    (hdist : 2 * Real.sinh (δ * b) < spectralDist U lam) :
    ψ ∈ (expMulOp A hA δ).domain := by
  refine mem_domain_exp_of_mem_ker_discreteSpectrum hU hA_nn hprop hlam hψ hδ ?_
  rw [← ofReal_spectralDist_eq_spectralGap hess lam]
  exact (ENNReal.ofReal_lt_ofReal_iff
    (spectralDist_pos_of_mem_discreteSpectrum hess hlam)).mpr hdist

end MainTheorem

section ConcreteWitness

private lemma pvm_proj_range_mono {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (P : ProjValMeasure ℝ H)
    {S T : Set ℝ} (hST : S ⊆ T) (hS : MeasurableSet S) (hT : MeasurableSet T)
    {v : H} (hv : v ∈ (P.proj S hS).range) : v ∈ (P.proj T hT).range := by
  obtain ⟨x, rfl⟩ := hv
  have hmul : P.proj T hT * P.proj S hS = P.proj S hS := by
    rw [← P.integral_indicator hT, ← P.integral_indicator hS, ← map_mul]
    congr 1
    ext r
    by_cases hr : r ∈ S
    · simp [hr, hST hr]
    · simp [hr]
  exact ⟨P.proj S hS x, by
    change (P.proj T hT * P.proj S hS) x = P.proj S hS x
    rw [hmul]⟩

/-- Non-vacuity witness for `mem_domain_exp_of_mem_ker_discreteSpectrum` on the
infinite-dimensional Hilbert space `ℓ²(ℕ, ℂ)` using `A := LinearPMap.natShiftDiag` and the
rank-1 Householder reflection `U := 1 - 2 • |e₀⟩⟨e₀|`. -/
theorem exists_unitary_finitelyPropagates_discreteSpectrum :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (U : H →L[ℂ] H) (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (b : ℝ) (lam : ℂ) (ψ : H)
      (δ : ℝ),
      ¬ FiniteDimensional ℂ H ∧
      U ∈ unitary (H →L[ℂ] H) ∧ A.IsNonnegative ∧ FinitelyPropagatesAt U A hA b ∧
      lam ∈ discreteSpectrum ℂ U ∧ ψ ≠ 0 ∧ ψ ∈ (U - lam • (1 : H →L[ℂ] H)).ker ∧
      0 < δ ∧ ENNReal.ofReal (2 * Real.sinh (δ * b)) < spectralGap U lam ∧
      ψ ∈ (expMulOp A hA δ).domain := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let A := LinearPMap.natShiftDiag
  have hA : IsSelfAdjoint A := LinearPMap.isSelfAdjoint_natShiftDiag
  have hA_nn : A.IsNonnegative := LinearPMap.isNonnegative_natShiftDiag
  let e₀ : H := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1
  have he₀_norm : ‖e₀‖ = 1 := by rw [lp.norm_single (by norm_num), norm_one]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simp [h0] at he₀_norm
  have he₀_inner : ⟪e₀, e₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he₀_norm]; simp
  let P₀ : H →L[ℂ] H := (innerSL ℂ e₀).smulRight e₀
  have hP₀_apply (x : H) : P₀ x = ⟪e₀, x⟫_ℂ • e₀ := rfl
  have hP₀_idem : P₀ * P₀ = P₀ := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change P₀ (P₀ x) = P₀ x
    rw [hP₀_apply, hP₀_apply, inner_smul_right, he₀_inner, mul_one]
  have hP₀_sa : IsSelfAdjoint P₀ := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪P₀ x, y⟫_ℂ = ⟪x, P₀ y⟫_ℂ
    simp only [hP₀_apply, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
  let K : H →L[ℂ] H := (-2 : ℂ) • P₀
  have hK_eq : K = (innerSL ℂ e₀).smulRight ((-2 : ℂ) • e₀) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [K, hP₀_apply, smul_smul, mul_comm]
  have hK_cpt : IsCompactOperator K := by
    rw [hK_eq]
    exact ContinuousLinearMap.isCompactOperator_of_mem_finiteRankTwoSidedIdeal
      (ContinuousLinearMap.smulRight_mem_finiteRankTwoSidedIdeal _ _)
  let U : H →L[ℂ] H := (1 : H →L[ℂ] H) + K
  have hU_sa : IsSelfAdjoint U := by
    have h1_sa : IsSelfAdjoint (1 : H →L[ℂ] H) := by simp [isSelfAdjoint_iff]
    have hK_sa : IsSelfAdjoint K := by
      change star K = K
      rw [show K = (-2 : ℂ) • P₀ from rfl, star_smul, hP₀_sa.star_eq]; simp
    exact IsSelfAdjoint.add h1_sa hK_sa
  have hU_unit : U ∈ unitary (H →L[ℂ] H) := by
    have hU_sq : U * U = 1 := by
      calc U * U = (1 + (-2 : ℂ) • P₀) * (1 + (-2 : ℂ) • P₀) := rfl
        _ = 1 + (-4 : ℂ) • P₀ + (4 : ℂ) • (P₀ * P₀) := by
            simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
            module
        _ = 1 := by rw [hP₀_idem]; module
    exact Unitary.mem_iff.mpr
      ⟨by rw [ContinuousLinearMap.star_eq_adjoint, hU_sa.adjoint_eq, hU_sq],
        by rw [ContinuousLinearMap.star_eq_adjoint, hU_sa.adjoint_eq, hU_sq]⟩
  have hP₀_inter : A.Intertwines A P₀ := by
    have he₀_dom : e₀ ∈ A.domain := LinearPMap.single_mem_natShiftDiag_domain 0
    have he₀_eig : A ⟨e₀, he₀_dom⟩ = e₀ := by
      simpa using LinearPMap.natShiftDiag_single 0
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [hP₀_apply]; exact A.domain.smul_mem _ he₀_dom
    · have hinner_eq : ⟪e₀, A x⟫_ℂ = ⟪e₀, (x : H)⟫_ℂ := by
        have hsym := (hA.isFormalAdjoint ⟨e₀, he₀_dom⟩ x).symm
        rwa [he₀_eig] at hsym
      change P₀ (A x) = A ⟨P₀ (x : H), _⟩
      rw [show (⟨P₀ (x : H), A.domain.smul_mem ⟪e₀, (x : H)⟫_ℂ he₀_dom⟩ : A.domain) =
          ⟪e₀, (x : H)⟫_ℂ • (⟨e₀, he₀_dom⟩ : A.domain) from rfl,
        LinearPMap.map_smul, he₀_eig, hP₀_apply, hinner_eq]
  have hU_comm_cayley : Commute U A.cayley := by
    have hP₀_cay := hP₀_inter.comp_cayley_eq hA.neg_I_mem_resolventSet hA.neg_I_mem_resolventSet
    have hP₀_comm : Commute P₀ A.cayley := by
      change P₀ * A.cayley = A.cayley * P₀
      simpa only [ContinuousLinearMap.mul_def] using hP₀_cay
    exact (Commute.one_left A.cayley).add_left (hP₀_comm.smul_left (-2 : ℂ))
  have hU_comm_proj (B : Set ℝ) (hB : MeasurableSet B) :
      Commute U ((A.spectralPVM hA).proj B hB) := by
    have := hA.isStarNormal_cayley
    rw [LinearPMap.spectralPVM_def, TauCeti.ProjValMeasure.map_proj]
    exact (A.cayley.forall_commute_spectralPVM_proj_iff U).mpr hU_comm_cayley _ _
  have hprop : FinitelyPropagatesAt U A hA 1 := by
    rw [finitelyPropagatesAt_iff]
    refine ⟨zero_lt_one, fun R₁ R₂ hR v hv ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hv
    have hcomm := (hU_comm_proj (Set.Ico R₁ R₂) measurableSet_Ico).eq
    have hmem : U ((A.spectralPVM hA).proj (Set.Ico R₁ R₂) measurableSet_Ico x) ∈
        ((A.spectralPVM hA).proj (Set.Ico R₁ R₂) measurableSet_Ico).range :=
      ⟨U x, by
        change ((A.spectralPVM hA).proj (Set.Ico R₁ R₂) measurableSet_Ico * U) x =
          (U * (A.spectralPVM hA).proj (Set.Ico R₁ R₂) measurableSet_Ico) x
        rw [hcomm]⟩
    exact pvm_proj_range_mono (A.spectralPVM hA) (Set.Ico_subset_Ico (by linarith) (by linarith))
      measurableSet_Ico measurableSet_Ico hmem
  have hUe₀ : U e₀ = (-1 : ℂ) • e₀ := by
    change ((1 : H →L[ℂ] H) + (-2 : ℂ) • P₀) e₀ = (-1 : ℂ) • e₀
    rw [_root_.add_apply, one_apply_eq_self, _root_.smul_apply, hP₀_apply, he₀_inner, one_smul]
    module
  have he₀_ker : e₀ ∈ (U - (-1 : ℂ) • (1 : H →L[ℂ] H)).ker := by
    rw [LinearMap.mem_ker]
    change (U - (-1 : ℂ) • (1 : H →L[ℂ] H)) e₀ = 0
    rw [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, hUe₀, sub_self]
  have hneg1_spec : (-1 : ℂ) ∈ _root_.spectrum ℂ U := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hu
    have h1 : ((-1 : ℂ) • (1 : H →L[ℂ] H) - U) e₀ = 0 := by
      rw [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, hUe₀, sub_self]
    have hunit_eq : ((-1 : ℂ) • (1 : H →L[ℂ] H) - U) = (↑hu.unit : H →L[ℂ] H) :=
      hu.unit_spec.symm
    have he₀_zero : e₀ = 0 := by
      have h2 := congrArg (fun T : H →L[ℂ] H ↦ (↑hu.unit⁻¹ : H →L[ℂ] H) (T e₀)) hunit_eq
      rw [h1, map_zero, ← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self] at h2
      exact h2.symm
    exact he₀_ne he₀_zero
  have hess_eq : essentialSpectrum ℂ U = {1} := by
    change essentialSpectrum ℂ ((1 : H →L[ℂ] H) + K) = {1}
    rw [ContinuousLinearMap.essentialSpectrum_add_of_isCompactOperator _ hK_cpt,
      show (1 : H →L[ℂ] H) = 0 + (1 : ℂ) • (1 : H →L[ℂ] H) by simp,
      ContinuousLinearMap.essentialSpectrum_add_smul,
      ContinuousLinearMap.essentialSpectrum_zero_of_not_finiteDimensional
        lp.not_finiteDimensional_l2_nat_complex]
    simp
  have hneg1_disc : (-1 : ℂ) ∈ discreteSpectrum ℂ U := by
    rw [mem_discreteSpectrum_iff]
    refine ⟨hneg1_spec, ?_⟩
    rw [hess_eq, Set.mem_singleton_iff]
    norm_num
  have hgap_eq : spectralGap U (-1) = ENNReal.ofReal 2 := by
    rw [spectralGap_def, hess_eq, Metric.infEDist_singleton, edist_dist]
    congr 1
    rw [Complex.dist_eq, show (-1 : ℂ) - 1 = (-2 : ℂ) by norm_num, norm_neg, Complex.norm_ofNat]
  have hgap_lt : ENNReal.ofReal (2 * Real.sinh ((1 / 2 : ℝ) * 1)) < spectralGap U (-1) := by
    rw [hgap_eq]
    refine (ENNReal.ofReal_lt_ofReal_iff two_pos).mpr ?_
    have hexp_sq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      exact Real.exp_one_lt_d9.trans (by norm_num)
    have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hs_eq : 2 * Real.sinh ((1 / 2 : ℝ) * 1) = Real.exp (1 / 2) - Real.exp (-(1 / 2)) := by
      rw [mul_one, Real.sinh_eq]; ring
    linarith [Real.exp_pos (-(1 / 2 : ℝ))]
  exact ⟨H, inferInstance, inferInstance, inferInstance, U, A, hA, 1, -1, e₀, 1 / 2,
    lp.not_finiteDimensional_l2_nat_complex, hU_unit, hA_nn, hprop, hneg1_disc, he₀_ne, he₀_ker,
    by norm_num, hgap_lt,
    mem_domain_exp_of_mem_ker_discreteSpectrum hU_unit hA_nn hprop hneg1_disc he₀_ker
      (by norm_num) hgap_lt⟩

end ConcreteWitness

end Papers.arxiv_2403_04214

end
