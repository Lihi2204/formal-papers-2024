/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. D. Appleby, Emmet Lawless,
   "Weighted $L_\infty$ Asymptotic Characterisation of Perturbed Autonomous Linear Ordinary and
   Stochastic Differential Equations: Part I -- ODEs", arXiv:2410.16421,
   https://arxiv.org/abs/2410.16421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.SubexponentialWeight
public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Papers.arxiv_2410_16421.Decomposition
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Perron-Type Converse for Subexponential Weights and Spectral-Abscissa Semigroup Bounds

Multidimensional matrix semigroup growth bounds and Perron-type converse admissibility for
finite-lag subexponential weights under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.16421».exists_exp_spectralAbscissa_bound`
- `Papers.«arxiv-2410.16421».perron_subexponential`,
  `Papers.«arxiv-2410.16421».perron_subexponential_clm`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.16421v1`):
- `\label{thm.perronsubexponential}`: `perron_subexponential`, `perron_subexponential_clm`.
- Section 5.6 semigroup spectral-abscissa bound (`main.tex`, line 2277):
  `exists_exp_spectralAbscissa_bound`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Asymptotics BoundedContinuousFunction InnerProductSpace Matrix Topology

namespace Papers.arxiv_2410_16421

/-! ### 1. Exponential Spectral-Abscissa Envelope -/

/-- Exponential semigroup envelope on `EuclideanSpace ℝ (Fin d)`: for every `ε > 0`, there exists
`K > 0` such that
`‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A)‖ ≤ K * exp ((α(A) + ε) * t)`
for all `t ≥ 0`. -/
theorem exists_exp_spectralAbscissa_bound {d : ℕ} [NeZero d]
    (A : Matrix (Fin d) (Fin d) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K > 0, ∀ t ≥ 0,
      ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A)‖ ≤
        K * Real.exp ((A.spectralAbscissa + ε) * t) := by
  let c : ℝ := A.spectralAbscissa + ε
  let M : Matrix (Fin d) (Fin d) ℝ := A + (-c) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hM_spec : M.spectralAbscissa = A.spectralAbscissa + (-c) :=
    Matrix.spectralAbscissa_add_ofReal_smul_one A (-c)
  have hM_hurwitz : M.IsHurwitzStable :=
    (Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero M).mpr (by linarith)
  have hM_clm : (Matrix.toEuclideanCLM (𝕜 := ℝ) M).IsHurwitzStable :=
    (Matrix.isHurwitzStable_toEuclideanCLM_iff M).mpr hM_hurwitz
  obtain ⟨K, α, hK, hα, hdecay⟩ := hM_clm.exists_exp_decay
  refine ⟨K, hK, fun t ht ↦ ?_⟩
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    .restrictScalars ℚ ℝ _
  have hA_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) A =
      Matrix.toEuclideanCLM (𝕜 := ℝ) M +
        c • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := by
    have hMat : A = M + c • (1 : Matrix (Fin d) (Fin d) ℝ) := by simp [M]
    conv_lhs => rw [hMat]
    rw [map_add, map_smul, map_one]
  have htA : t • Matrix.toEuclideanCLM (𝕜 := ℝ) A =
      (c * t) • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) +
        t • Matrix.toEuclideanCLM (𝕜 := ℝ) M := by
    rw [hA_eq, smul_add, smul_smul, mul_comm t c, add_comm]
  have hcomm : Commute
      ((c * t) • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
      (t • Matrix.toEuclideanCLM (𝕜 := ℝ) M) := ContinuousLinearMap.ext fun x ↦ by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      smul_apply, one_apply_eq_self, map_smul]
    rw [smul_comm]
  have hexp : NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A) =
      Real.exp (c * t) • NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) M) := by
    rw [htA, NormedSpace.exp_add_of_commute hcomm, NormedSpace.exp_real_smul_one, smul_mul_assoc,
      one_mul]
  have hexp_decay : ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) M)‖ ≤ K := by
    have hexp_le : Real.exp (-α * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) ht)
    exact (hdecay t ht).trans (mul_le_of_le_one_right hK.le hexp_le)
  calc ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A)‖
      = Real.exp (c * t) * ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) M)‖ := by
          rw [hexp, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ Real.exp (c * t) * K := mul_le_mul_of_nonneg_left hexp_decay (Real.exp_pos _).le
    _ = K * Real.exp ((A.spectralAbscissa + ε) * t) := mul_comm _ _

/-! ### 2. Variation-of-Constants and Banach–Steinhaus Operator Helpers -/

section Helpers

private lemma isLinearCaratheodorySolFrom_exp_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (ζ : E) :
    ODE.IsLinearCaratheodorySolFrom A 0 0 (fun t ↦ NormedSpace.exp (t • A) ζ) := by
  refine ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt (fun t _ ↦ ?_)
    (fun T _ ↦ intervalIntegrable_const)
  have hd := (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t ζ)
  refine hd.congr_deriv ?_
  rw [Pi.zero_apply, add_zero, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    map_zero, add_zero]

private lemma isLinearCaratheodorySolFrom_integral_exp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) {F : ℝ → E} (hF : ContinuousOn F (Ici 0)) :
    let y : ℝ → E := fun t ↦ ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (F (max s 0))
    y 0 = 0 ∧ Continuous y ∧ ODE.IsLinearCaratheodorySolFrom A F 0 y := by
  intro y
  let F₀ : ℝ → E := fun s ↦ F (max s 0)
  have hF₀ : Continuous F₀ :=
    hF.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  let g : ℝ → E := fun s ↦ NormedSpace.exp ((-s) • A) (F₀ s)
  have hg : Continuous g :=
    ((differentiable_exp_smul_const ℝ A).continuous.comp continuous_neg).clm_apply hF₀
  let G : ℝ → E := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (g t) t := fun t ↦
    (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hy_eq : ∀ t : ℝ, y t = NormedSpace.exp (t • A) (G t) := fun t ↦ by
    have hrw : (fun s ↦ NormedSpace.exp ((t - s) • A) (F (max s 0))) =
        fun s ↦ NormedSpace.exp (t • A) (g s) := by
      ext s
      dsimp only [g, F₀]
      rw [← ContinuousLinearMap.exp_add_smul_apply, ← sub_eq_add_neg]
    dsimp only [y, G]
    rw [hrw, ← (NormedSpace.exp (t • A)).intervalIntegral_comp_comm (hg.intervalIntegrable 0 t)]
  have hy_cont : Continuous y := by
    have hfun : y = fun t ↦ NormedSpace.exp (t • A) (G t) := funext hy_eq
    rw [hfun]
    exact (differentiable_exp_smul_const ℝ A).continuous.clm_apply
      (continuous_iff_continuousAt.mpr fun t ↦ (hG_deriv t).continuousAt)
  have hy_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt y (A (y t) + F t) t := by
    intro t ht
    have hfun : y = fun r ↦ NormedSpace.exp (r • A) (G r) := funext hy_eq
    rw [hfun]
    have hd := (hasDerivAt_exp_smul_const' A t).clm_apply (hG_deriv t)
    refine hd.congr_deriv ?_
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    dsimp only [g, F₀]
    rw [← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, one_apply_eq_self, max_eq_left ht]
  have hy0 : y 0 = 0 := by simp [y]
  have hF_int : ∀ T > (0 : ℝ), IntervalIntegrable F volume 0 T := fun T hT ↦
    (hF.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
  exact ⟨hy0, hy_cont, ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt hy_deriv hF_int⟩

private noncomputable def weightedForcing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → ℝ) (Ftilde : Ici (0 : ℝ) →ᵇ E) (s : ℝ) : E :=
  γ (max s 0) • Ftilde ⟨max s 0, le_max_right s 0⟩

private lemma continuous_weightedForcing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → ℝ} (hγ : Asymptotics.IsFiniteLagSubexponential γ) (Ftilde : Ici (0 : ℝ) →ᵇ E) :
    Continuous (weightedForcing γ Ftilde) := by
  have hγ_cont : Continuous fun s : ℝ ↦ γ (max s 0) :=
    hγ.continuousOn.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  have hσ : Continuous fun s : ℝ ↦ (⟨max s 0, le_max_right s 0⟩ : Ici (0 : ℝ)) :=
    (continuous_id.max continuous_const).subtype_mk _
  exact hγ_cont.smul (Ftilde.continuous.comp hσ)

private lemma isBigO_weightedForcing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → ℝ} (hγ : Asymptotics.IsFiniteLagSubexponential γ) (Ftilde : Ici (0 : ℝ) →ᵇ E) :
    weightedForcing γ Ftilde =O[atTop] γ := by
  refine Asymptotics.isBigO_iff.mpr ⟨‖Ftilde‖, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  have hγs : 0 < γ s := hγ.pos hs
  simp only [weightedForcing, max_eq_left hs, norm_smul, Real.norm_of_nonneg hγs.le]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Ftilde.norm_coe_le_norm _) hγs.le

private noncomputable def weightedResolvOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) {γ : ℝ → ℝ} (hγ : Asymptotics.IsFiniteLagSubexponential γ)
    (t : Ici (0 : ℝ)) : (Ici (0 : ℝ) →ᵇ E) →L[ℝ] E :=
  let ht : 0 ≤ t.1 := t.2
  let C : ℝ := (γ t.1)⁻¹ * Real.exp (t.1 * ‖A‖) * ∫ s in (0 : ℝ)..t.1, γ s
  have hcont_exp : Continuous fun s : ℝ ↦ NormedSpace.exp ((t.1 - s) • A) :=
    (differentiable_exp_smul_const ℝ A).continuous.comp (continuous_const.sub continuous_id)
  have hint_exp : ∀ Ftilde : Ici (0 : ℝ) →ᵇ E,
      IntervalIntegrable (fun s ↦ NormedSpace.exp ((t.1 - s) • A) (weightedForcing γ Ftilde s))
        volume 0 t.1 := fun Ftilde ↦
    (hcont_exp.clm_apply (continuous_weightedForcing hγ Ftilde)).intervalIntegrable 0 t.1
  LinearMap.mkContinuous
    { toFun := fun Ftilde ↦
        (γ t.1)⁻¹ • ∫ s in (0 : ℝ)..t.1,
          NormedSpace.exp ((t.1 - s) • A) (weightedForcing γ Ftilde s)
      map_add' := fun F₁ F₂ ↦ by
        have hfun : (fun s ↦ NormedSpace.exp ((t.1 - s) • A) (weightedForcing γ (F₁ + F₂) s)) =
            fun s ↦ NormedSpace.exp ((t.1 - s) • A) (weightedForcing γ F₁ s) +
              NormedSpace.exp ((t.1 - s) • A) (weightedForcing γ F₂ s) :=
          funext fun s ↦ by
            simp only [weightedForcing, FunLike.coe_add, Pi.add_apply, smul_add, map_add]
        rw [hfun, intervalIntegral.integral_add (hint_exp F₁) (hint_exp F₂), smul_add]
      map_smul' := fun c Ftilde ↦ by
        have hfun : (fun s ↦ NormedSpace.exp ((t.1 - s) • A) (weightedForcing γ (c • Ftilde) s)) =
            fun s ↦ c • NormedSpace.exp ((t.1 - s) • A) (weightedForcing γ Ftilde s) :=
          funext fun s ↦ by
            simp only [weightedForcing, FunLike.coe_smul, Pi.smul_apply]
            rw [smul_comm, map_smul]
        rw [hfun, intervalIntegral.integral_smul, RingHom.id_apply, smul_comm] }
    C
    (fun Ftilde ↦ by
      have hγt : 0 < γ t.1 := hγ.pos ht
      have hint_le : ‖∫ s in (0 : ℝ)..t.1,
            NormedSpace.exp ((t.1 - s) • A) (weightedForcing γ Ftilde s)‖ ≤
          (Real.exp (t.1 * ‖A‖) * ‖Ftilde‖) * ∫ s in (0 : ℝ)..t.1, γ s := by
        refine (intervalIntegral.norm_integral_le_of_norm_le ht ?_
          ((hγ.intervalIntegrable le_rfl ht).const_mul _)).trans_eq
          (intervalIntegral.integral_const_mul _ _)
        filter_upwards with s hs
        have hs0 : 0 ≤ s := hs.1.le
        have hts : 0 ≤ t.1 - s := sub_nonneg.mpr hs.2
        have hexp_norm : ‖NormedSpace.exp ((t.1 - s) • A)‖ ≤ Real.exp (t.1 * ‖A‖) := by
          let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
          refine (TauCeti.norm_exp_le_exp_norm ContinuousLinearMap.norm_id_le _).trans
            (Real.exp_le_exp.mpr ?_)
          rw [norm_smul, Real.norm_of_nonneg hts]
          exact mul_le_mul_of_nonneg_right (sub_le_self t.1 hs0) (norm_nonneg A)
        have hγs : 0 < γ s := hγ.pos hs0
        have hF_norm : ‖weightedForcing γ Ftilde s‖ ≤ γ s * ‖Ftilde‖ := by
          simp only [weightedForcing, max_eq_left hs0, norm_smul, Real.norm_of_nonneg hγs.le]
          exact mul_le_mul_of_nonneg_left (Ftilde.norm_coe_le_norm _) hγs.le
        calc ‖NormedSpace.exp ((t.1 - s) • A) (weightedForcing γ Ftilde s)‖
            ≤ ‖NormedSpace.exp ((t.1 - s) • A)‖ * ‖weightedForcing γ Ftilde s‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ Real.exp (t.1 * ‖A‖) * (γ s * ‖Ftilde‖) :=
              mul_le_mul hexp_norm hF_norm (norm_nonneg _) (Real.exp_pos _).le
          _ = (Real.exp (t.1 * ‖A‖) * ‖Ftilde‖) * γ s := by ring
      change ‖(γ t.1)⁻¹ • ∫ s in (0 : ℝ)..t.1,
          NormedSpace.exp ((t.1 - s) • A) (weightedForcing γ Ftilde s)‖ ≤ C * ‖Ftilde‖
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγt.le)]
      calc (γ t.1)⁻¹ * ‖∫ s in (0 : ℝ)..t.1,
              NormedSpace.exp ((t.1 - s) • A) (weightedForcing γ Ftilde s)‖
          ≤ (γ t.1)⁻¹ * ((Real.exp (t.1 * ‖A‖) * ‖Ftilde‖) * ∫ s in (0 : ℝ)..t.1, γ s) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hγt.le)
        _ = C * ‖Ftilde‖ := by dsimp only [C]; ring)

private lemma weightedResolvOp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) {γ : ℝ → ℝ} (hγ : Asymptotics.IsFiniteLagSubexponential γ)
    (t : Ici (0 : ℝ)) (Ftilde : Ici (0 : ℝ) →ᵇ E) :
    weightedResolvOp A hγ t Ftilde =
      (γ t.1)⁻¹ • ∫ s in (0 : ℝ)..t.1,
        NormedSpace.exp ((t.1 - s) • A) (weightedForcing γ Ftilde s) := rfl

private lemma abs_sub_le_sq_div_sqrt (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    |a| - ε ≤ a ^ 2 / Real.sqrt (a ^ 2 + ε ^ 2) := by
  set r : ℝ := Real.sqrt (a ^ 2 + ε ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = a ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have har : |a| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hεr : ε ≤ r := by
    rw [← Real.sqrt_sq hε.le]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg a])
  have hmul : (|a| - ε) * r ≤ a ^ 2 := by
    calc (|a| - ε) * r ≤ (r - ε) * r := mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
      _ = r ^ 2 - ε * r := by ring
      _ ≤ r ^ 2 - ε ^ 2 := by nlinarith
      _ = a ^ 2 := by linarith
  exact (le_div_iff₀ hr_pos).mpr hmul

private lemma opNorm_le_sum_abs_inner_single {d : ℕ}
    (S : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖S‖ ≤ ∑ i : Fin d, ∑ j : Fin d,
      |⟪EuclideanSpace.single i (1 : ℝ), S (EuclideanSpace.single j (1 : ℝ))⟫_ℝ| := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hb_eq : ∀ k : Fin d, b k = EuclideanSpace.single k (1 : ℝ) := fun k ↦
    EuclideanSpace.basisFun_apply (Fin d) ℝ k
  have hb_norm : ∀ k : Fin d, ‖b k‖ = 1 := fun k ↦ b.orthonormal.norm_eq_one k
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun x ↦ ?_
  have hx_repr : ∑ j : Fin d, ⟪b j, x⟫_ℝ • b j = x := b.sum_repr' x
  have hnorm_Sx : ‖S x‖ ≤ ∑ i : Fin d, |⟪b i, S x⟫_ℝ| := by
    calc ‖S x‖ = ‖∑ i : Fin d, ⟪b i, S x⟫_ℝ • b i‖ := by rw [b.sum_repr' (S x)]
      _ ≤ ∑ i : Fin d, ‖⟪b i, S x⟫_ℝ • b i‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, |⟪b i, S x⟫_ℝ| := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, hb_norm i, mul_one]
  have hinner_bound : ∀ i : Fin d,
      |⟪b i, S x⟫_ℝ| ≤ (∑ j : Fin d, |⟪b i, S (b j)⟫_ℝ|) * ‖x‖ := fun i ↦ by
    have hinner_expand : ⟪b i, S x⟫_ℝ = ∑ j : Fin d, ⟪b j, x⟫_ℝ * ⟪b i, S (b j)⟫_ℝ := by
      conv_lhs => rw [← hx_repr, map_sum]
      simp [inner_sum, real_inner_smul_right]
    calc |⟪b i, S x⟫_ℝ|
        = |∑ j : Fin d, ⟪b j, x⟫_ℝ * ⟪b i, S (b j)⟫_ℝ| := by rw [hinner_expand]
      _ ≤ ∑ j : Fin d, |⟪b j, x⟫_ℝ| * |⟪b i, S (b j)⟫_ℝ| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
      _ ≤ ∑ j : Fin d, ‖x‖ * |⟪b i, S (b j)⟫_ℝ| :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            (by simpa [hb_norm j] using abs_real_inner_le_norm (b j) x) (abs_nonneg _)
      _ = (∑ j : Fin d, |⟪b i, S (b j)⟫_ℝ|) * ‖x‖ := by rw [← Finset.mul_sum, mul_comm]
  calc ‖S x‖ ≤ ∑ i : Fin d, |⟪b i, S x⟫_ℝ| := hnorm_Sx
    _ ≤ ∑ i : Fin d, (∑ j : Fin d, |⟪b i, S (b j)⟫_ℝ|) * ‖x‖ :=
        Finset.sum_le_sum fun i _ ↦ hinner_bound i
    _ = (∑ i : Fin d, ∑ j : Fin d,
          |⟪EuclideanSpace.single i (1 : ℝ), S (EuclideanSpace.single j (1 : ℝ))⟫_ℝ|) * ‖x‖ := by
        rw [← Finset.sum_mul]
        simp_rw [hb_eq]

private lemma entry_integral_bound_of_opNorm_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {γ : ℝ → ℝ} (hγ : Asymptotics.IsFiniteLagSubexponential γ) {M : ℝ} (hM : 0 ≤ M)
    (hT : ∀ t : Ici (0 : ℝ),
      ‖weightedResolvOp (Matrix.toEuclideanCLM (𝕜 := ℝ) A) hγ t‖ ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin d) :
    (γ t)⁻¹ * ∫ s in (0 : ℝ)..t,
      γ s * |⟪EuclideanSpace.single i (1 : ℝ),
        NormedSpace.exp ((t - s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)
          (EuclideanSpace.single j (1 : ℝ))⟫_ℝ| ≤
      M := by
  let A_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  have hei_norm : ‖ei‖ = 1 := by simp [ei]
  have hej_norm : ‖ej‖ = 1 := by simp [ej]
  let φ : ℝ → ℝ := fun s ↦ ⟪ei, NormedSpace.exp ((t - s) • A_clm) ej⟫_ℝ
  have hφ_cont : Continuous φ :=
    continuous_const.inner
      (((differentiable_exp_smul_const ℝ A_clm).continuous.comp
        (continuous_const.sub continuous_id)).clm_apply continuous_const)
  have hγt : 0 < γ t := hγ.pos ht
  have hint_γ : IntervalIntegrable γ volume 0 t := hγ.intervalIntegrable le_rfl ht
  have hint_φ : IntervalIntegrable (fun s ↦ γ s * |φ s|) volume 0 t :=
    (hγ.continuousOn.mul (hφ_cont.abs.continuousOn)).mono
      (fun _ h ↦ (uIcc_of_le ht ▸ h).1) |>.intervalIntegrable
  have h_eps : ∀ ε > 0, (γ t)⁻¹ * ∫ s in (0 : ℝ)..t, γ s * |φ s| ≤
      M + ε * ((γ t)⁻¹ * ∫ s in (0 : ℝ)..t, γ s) := by
    intro ε hε
    let ψ : ℝ → ℝ := fun s ↦ φ s / Real.sqrt (φ s ^ 2 + ε ^ 2)
    have hψ_cont : Continuous ψ :=
      hφ_cont.div (((hφ_cont.pow 2).add continuous_const).sqrt)
        fun s ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    have hψ_abs : ∀ s : ℝ, |ψ s| ≤ 1 := fun s ↦ by
      have hr_pos : 0 < Real.sqrt (φ s ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hle : |φ s| ≤ Real.sqrt (φ s ^ 2 + ε ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      rw [abs_div, abs_of_pos hr_pos]
      exact (div_le_one hr_pos).mpr hle
    let Ftilde : Ici (0 : ℝ) →ᵇ EuclideanSpace ℝ (Fin d) :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun s ↦ ψ s.1 • ej)
        ((hψ_cont.comp continuous_subtype_val).smul continuous_const)
        1
        (fun s ↦ by
          rw [norm_smul, hej_norm, mul_one, Real.norm_eq_abs]
          exact hψ_abs s.1)
    have hFtilde_norm : ‖Ftilde‖ ≤ 1 :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _
    have hT_norm : ‖weightedResolvOp A_clm hγ ⟨t, ht⟩ Ftilde‖ ≤ M :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (by simpa only [mul_one] using mul_le_mul (hT ⟨t, ht⟩) hFtilde_norm (norm_nonneg _) hM)
    have hinner_le_M : ⟪ei, weightedResolvOp A_clm hγ ⟨t, ht⟩ Ftilde⟫_ℝ ≤ M :=
      (real_inner_le_norm _ _).trans (by simpa [hei_norm] using hT_norm)
    have hcont_integrand : Continuous
        (fun s ↦ NormedSpace.exp ((t - s) • A_clm) (weightedForcing γ Ftilde s)) :=
      ((differentiable_exp_smul_const ℝ A_clm).continuous.comp
        (continuous_const.sub continuous_id)).clm_apply (continuous_weightedForcing hγ Ftilde)
    have hinner_eq : ⟪ei, weightedResolvOp A_clm hγ ⟨t, ht⟩ Ftilde⟫_ℝ =
        (γ t)⁻¹ * ∫ s in (0 : ℝ)..t, γ s * (φ s * ψ s) := by
      rw [weightedResolvOp_apply, real_inner_smul_right]
      congr 1
      change (innerSL ℝ ei) (∫ s in (0 : ℝ)..t,
          NormedSpace.exp ((t - s) • A_clm) (weightedForcing γ Ftilde s)) = _
      rw [← (innerSL ℝ ei).intervalIntegral_comp_comm (hcont_integrand.intervalIntegrable 0 t)]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      have hs0 : 0 ≤ s := hs.1
      simp only [innerSL_apply_apply, weightedForcing, max_eq_left hs0, Ftilde,
        BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      rw [map_smul, map_smul, real_inner_smul_right, real_inner_smul_right]
      change γ s * (ψ s * φ s) = γ s * (φ s * ψ s)
      ring
    have hint_φψ : IntervalIntegrable (fun s ↦ γ s * (φ s * ψ s)) volume 0 t :=
      (hγ.continuousOn.mul ((hφ_cont.mul hψ_cont).continuousOn)).mono
        (fun _ h ↦ (uIcc_of_le ht ▸ h).1) |>.intervalIntegrable
    have hmono : ∫ s in (0 : ℝ)..t, (γ s * |φ s| - ε * γ s) ≤
        ∫ s in (0 : ℝ)..t, γ s * (φ s * ψ s) := by
      refine intervalIntegral.integral_mono_on ht (hint_φ.sub (hint_γ.const_mul ε)) hint_φψ
        fun s hs ↦ ?_
      have hγs : 0 ≤ γ s := (hγ.pos hs.1).le
      have hineq := abs_sub_le_sq_div_sqrt (φ s) hε
      have hmul_eq : φ s * ψ s = φ s ^ 2 / Real.sqrt (φ s ^ 2 + ε ^ 2) := by
        dsimp only [ψ]; ring
      rw [hmul_eq]
      nlinarith
    rw [intervalIntegral.integral_sub hint_φ (hint_γ.const_mul ε),
      intervalIntegral.integral_const_mul] at hmono
    have hscaled := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hγt.le)
    rw [← hinner_eq] at hscaled
    have hres := hscaled.trans hinner_le_M
    linarith
  set a : ℝ := (γ t)⁻¹ * ∫ s in (0 : ℝ)..t, γ s * |φ s|
  set b : ℝ := (γ t)⁻¹ * ∫ s in (0 : ℝ)..t, γ s
  have hb : 0 ≤ b := mul_nonneg (inv_nonneg.mpr hγt.le)
    (intervalIntegral.integral_nonneg ht fun s hs ↦ (hγ.pos hs.1).le)
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (a - M) / (2 * (b + 1))
  have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
  have h1 := h_eps ε hε_pos
  have h2 : ε * b < (a - M) / 2 := by
    have hlt_b : b < b + 1 := lt_add_one b
    calc ε * b < ε * (b + 1) := mul_lt_mul_of_pos_left hlt_b hε_pos
      _ = (a - M) / 2 := by dsimp only [ε]; field_simp [(by linarith : b + 1 ≠ 0)]
  linarith

private lemma integral_opNorm_exp_le_of_bound {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {γ : ℝ → ℝ} (hγ : Asymptotics.IsFiniteLagSubexponential γ) {M : ℝ} (hM : 0 ≤ M)
    (hT : ∀ t : Ici (0 : ℝ),
      ‖weightedResolvOp (Matrix.toEuclideanCLM (𝕜 := ℝ) A) hγ t‖ ≤ M) :
    ∀ T ≥ (0 : ℝ),
      ∫ u in (0 : ℝ)..T, ‖NormedSpace.exp (u • Matrix.toEuclideanCLM (𝕜 := ℝ) A)‖ ≤
        2 * (d : ℝ) ^ 2 * M := by
  intro T hT0
  let A_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have h_weighted : ∀ t ≥ (0 : ℝ),
      (γ t)⁻¹ * ∫ s in (0 : ℝ)..t, γ s * ‖NormedSpace.exp ((t - s) • A_clm)‖ ≤
        (d : ℝ) ^ 2 * M := by
    intro t ht
    have hγt : 0 < γ t := hγ.pos ht
    have hcont_exp : Continuous fun s : ℝ ↦ NormedSpace.exp ((t - s) • A_clm) :=
      (differentiable_exp_smul_const ℝ A_clm).continuous.comp (continuous_const.sub continuous_id)
    have hint_norm : IntervalIntegrable
        (fun s ↦ γ s * ‖NormedSpace.exp ((t - s) • A_clm)‖) volume 0 t :=
      (hγ.continuousOn.mul hcont_exp.norm.continuousOn).mono
        (fun _ h ↦ (uIcc_of_le ht ▸ h).1) |>.intervalIntegrable
    have hint_ij : ∀ i j : Fin d, IntervalIntegrable (fun s ↦ γ s *
        |⟪EuclideanSpace.single i (1 : ℝ),
          NormedSpace.exp ((t - s) • A_clm) (EuclideanSpace.single j (1 : ℝ))⟫_ℝ|) volume 0 t :=
      fun i j ↦
        (hγ.continuousOn.mul (((continuous_const.inner
          (hcont_exp.clm_apply continuous_const)).abs).continuousOn)).mono
          (fun _ h ↦ (uIcc_of_le ht ▸ h).1) |>.intervalIntegrable
    have hint_i : ∀ i : Fin d, IntervalIntegrable (fun s ↦ ∑ j : Fin d, γ s *
        |⟪EuclideanSpace.single i (1 : ℝ),
          NormedSpace.exp ((t - s) • A_clm) (EuclideanSpace.single j (1 : ℝ))⟫_ℝ|) volume 0 t :=
      fun i ↦ by
        convert IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_ij i j using 1
        ext s; simp only [Finset.sum_apply]
    have hint_sum : IntervalIntegrable (fun s ↦ ∑ i : Fin d, ∑ j : Fin d, γ s *
        |⟪EuclideanSpace.single i (1 : ℝ),
          NormedSpace.exp ((t - s) • A_clm) (EuclideanSpace.single j (1 : ℝ))⟫_ℝ|) volume 0 t := by
      convert IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_i i using 1
      ext s; simp only [Finset.sum_apply]
    have hmono : ∫ s in (0 : ℝ)..t, γ s * ‖NormedSpace.exp ((t - s) • A_clm)‖ ≤
        ∫ s in (0 : ℝ)..t, ∑ i : Fin d, ∑ j : Fin d, γ s *
          |⟪EuclideanSpace.single i (1 : ℝ),
            NormedSpace.exp ((t - s) • A_clm) (EuclideanSpace.single j (1 : ℝ))⟫_ℝ| := by
      refine intervalIntegral.integral_mono_on ht hint_norm hint_sum fun s hs ↦ ?_
      simp_rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (opNorm_le_sum_abs_inner_single _) (hγ.pos hs.1).le
    have hswap : ∫ s in (0 : ℝ)..t, ∑ i : Fin d, ∑ j : Fin d, γ s *
          |⟪EuclideanSpace.single i (1 : ℝ),
            NormedSpace.exp ((t - s) • A_clm) (EuclideanSpace.single j (1 : ℝ))⟫_ℝ| =
        ∑ i : Fin d, ∑ j : Fin d, ∫ s in (0 : ℝ)..t, γ s *
          |⟪EuclideanSpace.single i (1 : ℝ),
            NormedSpace.exp ((t - s) • A_clm) (EuclideanSpace.single j (1 : ℝ))⟫_ℝ| := by
      rw [intervalIntegral.integral_finsetSum fun i _ ↦ hint_i i]
      exact Finset.sum_congr rfl fun i _ ↦
        intervalIntegral.integral_finsetSum fun j _ ↦ hint_ij i j
    have hscaled := mul_le_mul_of_nonneg_left (hmono.trans_eq hswap) (inv_nonneg.mpr hγt.le)
    rw [Finset.mul_sum] at hscaled
    have hsum_le : ∑ i : Fin d, (γ t)⁻¹ * ∑ j : Fin d, ∫ s in (0 : ℝ)..t, γ s *
          |⟪EuclideanSpace.single i (1 : ℝ),
            NormedSpace.exp ((t - s) • A_clm) (EuclideanSpace.single j (1 : ℝ))⟫_ℝ| ≤
        (d : ℝ) ^ 2 * M := by
      simp_rw [Finset.mul_sum]
      calc ∑ i : Fin d, ∑ j : Fin d, (γ t)⁻¹ * ∫ s in (0 : ℝ)..t, γ s *
              |⟪EuclideanSpace.single i (1 : ℝ),
                NormedSpace.exp ((t - s) • A_clm) (EuclideanSpace.single j (1 : ℝ))⟫_ℝ|
          ≤ ∑ _i : Fin d, ∑ _j : Fin d, M :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              entry_integral_bound_of_opNorm_le A hγ hM hT ht i j
        _ = (d : ℝ) ^ 2 * M := by simp [sq]; ring
    exact hscaled.trans hsum_le
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hγ.eventually_bounds_sub T)
  let t : ℝ := max T T₁
  have htT : T ≤ t := le_max_left T T₁
  have htT₁ : T₁ ≤ t := le_max_right T T₁
  have ht0 : 0 ≤ t := hT0.trans htT
  have hγt : 0 < γ t := hγ.pos ht0
  have hcont_u : Continuous fun u : ℝ ↦ ‖NormedSpace.exp (u • A_clm)‖ :=
    (differentiable_exp_smul_const ℝ A_clm).continuous.norm
  have hint_t : IntervalIntegrable (fun u ↦ γ (t - u) * ‖NormedSpace.exp (u • A_clm)‖)
      volume 0 t :=
    ((hγ.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
      fun _ (hu : _ ∈ Icc 0 t) ↦ mem_Ici.mpr (sub_nonneg.mpr hu.2)).mul
        hcont_u.continuousOn).intervalIntegrable_of_Icc ht0
  have hint_T := hint_t.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hT0 htT))
  have hint_Tt := hint_t.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hT0 htT) right_mem_uIcc)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_T hint_Tt
  have htail_nn : 0 ≤ ∫ u in T..t, γ (t - u) * ‖NormedSpace.exp (u • A_clm)‖ :=
    intervalIntegral.integral_nonneg htT fun u hu ↦
      mul_nonneg (hγ.pos (sub_nonneg.mpr hu.2)).le (norm_nonneg _)
  have h_cov : ∫ s in (0 : ℝ)..t, γ s * ‖NormedSpace.exp ((t - s) • A_clm)‖ =
      ∫ u in (0 : ℝ)..t, γ (t - u) * ‖NormedSpace.exp (u • A_clm)‖ := by
    simpa only [sub_self, sub_zero, sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
      (fun u ↦ γ (t - u) * ‖NormedSpace.exp (u • A_clm)‖) t (a := (0 : ℝ)) (b := t)
  have hT_le_t : ∫ u in (0 : ℝ)..T, γ (t - u) * ‖NormedSpace.exp (u • A_clm)‖ ≤
      ∫ s in (0 : ℝ)..t, γ s * ‖NormedSpace.exp ((t - s) • A_clm)‖ := by
    rw [h_cov, ← hsplit]; linarith
  have hlow : ((1 / 2 : ℝ) * γ t) * ∫ u in (0 : ℝ)..T, ‖NormedSpace.exp (u • A_clm)‖ ≤
      ∫ u in (0 : ℝ)..T, γ (t - u) * ‖NormedSpace.exp (u • A_clm)‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hT0
      ((hcont_u.intervalIntegrable 0 T).const_mul ((1 / 2 : ℝ) * γ t)) hint_T fun u hu ↦
        mul_le_mul_of_nonneg_right (hT₁ t htT₁ u hu).1 (norm_nonneg _)
  have hupp : (γ t)⁻¹ * ∫ u in (0 : ℝ)..T, γ (t - u) * ‖NormedSpace.exp (u • A_clm)‖ ≤
      (d : ℝ) ^ 2 * M :=
    (mul_le_mul_of_nonneg_left hT_le_t (inv_nonneg.mpr hγt.le)).trans (h_weighted t ht0)
  have hhalf : (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..T, ‖NormedSpace.exp (u • A_clm)‖ ≤
      (d : ℝ) ^ 2 * M := by
    have h1 := (mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hγt.le)).trans hupp
    rwa [show (γ t)⁻¹ * (((1 / 2 : ℝ) * γ t) *
        ∫ u in (0 : ℝ)..T, ‖NormedSpace.exp (u • A_clm)‖) =
        (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..T, ‖NormedSpace.exp (u • A_clm)‖ by
      field_simp [hγt.ne']] at h1
  linarith

private lemma one_le_two_mul_opNorm_exp_of_eigenvector {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) {z : ℂ} {v : Fin d → ℂ} (hv : v ≠ 0)
    (hmv : (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) (hz : 0 ≤ z.re) :
    ∀ t ≥ (0 : ℝ), (1 / 2 : ℝ) ≤ ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A)‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  let A_clm : E →L[ℝ] E := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let u₀ : Fin d → ℝ := fun i ↦ (v i).re
  let w₀ : Fin d → ℝ := fun i ↦ (v i).im
  let u : E := WithLp.toLp 2 u₀
  let w : E := WithLp.toLp 2 w₀
  have hAu₀ : A *ᵥ u₀ = z.re • u₀ - z.im • w₀ := by
    ext i
    have hi := congrArg Complex.re (congrFun hmv i)
    simpa [u₀, w₀, Matrix.mulVec, dotProduct, Complex.re_sum] using hi
  have hAw₀ : A *ᵥ w₀ = z.im • u₀ + z.re • w₀ := by
    ext i
    have hi := congrArg Complex.im (congrFun hmv i)
    simpa [u₀, w₀, Matrix.mulVec, dotProduct, Complex.im_sum, add_comm] using hi
  have hAu : A_clm u = z.re • u - z.im • w := by
    dsimp only [A_clm, u, w]
    rw [Matrix.toEuclideanCLM_toLp, hAu₀]
    rfl
  have hAw : A_clm w = z.im • u + z.re • w := by
    dsimp only [A_clm, u, w]
    rw [Matrix.toEuclideanCLM_toLp, hAw₀]
    rfl
  let sol : E → E → ℝ → E := fun a b t ↦
    Real.exp (z.re * t) • (Real.cos (z.im * t) • a - Real.sin (z.im * t) • b)
  have hsol : ∀ (a b : E), A_clm a = z.re • a - z.im • b → A_clm b = z.im • a + z.re • b →
      ODE.IsLinearSol A_clm 0 (sol a b) := by
    intro a b ha hb
    refine ODE.isLinearSol_iff.mpr fun s ↦ ?_
    have de := (Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul z.re)
    have dc := (Real.hasDerivAt_cos _).comp s ((hasDerivAt_id s).const_mul z.im)
    have ds := (Real.hasDerivAt_sin _).comp s ((hasDerivAt_id s).const_mul z.im)
    refine (de.smul ((dc.smul_const a).sub (ds.smul_const b))).congr_deriv ?_
    dsimp only [sol, Function.comp_def, id_eq, Pi.sub_apply]
    rw [Pi.zero_apply, add_zero, map_smul, map_sub, map_smul, map_smul, ha, hb]
    module
  have hsol_uw := hsol u w hAu hAw
  have hsol_wu := hsol w (-u) (by rw [hAw, smul_neg, sub_neg_eq_add, add_comm])
    (by rw [map_neg, hAu, smul_neg]; abel)
  have huw_pos : 0 < ‖u‖ + ‖w‖ := by
    by_contra hle
    push Not at hle
    have hu0 : u = 0 := norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg w]) (norm_nonneg u))
    have hw0 : w = 0 := norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg u]) (norm_nonneg w))
    refine hv (funext fun i ↦ Complex.ext ?_ ?_)
    · exact congrArg (fun x : E ↦ x.ofLp i) hu0
    · exact congrArg (fun x : E ↦ x.ofLp i) hw0
  intro t ht
  have heq_uw : sol u w t = NormedSpace.exp (t • A_clm) u := by
    simpa only [sol, zero_mul, mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, one_smul,
      zero_smul, sub_zero] using ODE.eq_exp_smul_of_isLinearSol_zero hsol_uw t 0
  have heq_wu : sol w (-u) t = NormedSpace.exp (t • A_clm) w := by
    simpa only [sol, zero_mul, mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, one_smul,
      zero_smul, sub_zero] using ODE.eq_exp_smul_of_isLinearSol_zero hsol_wu t 0
  have hcomb : ∀ (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x : E),
      a • sol u w t + b • sol w (-u) t = Real.exp (z.re * t) • x →
      Real.exp (z.re * t) * ‖x‖ ≤ ‖NormedSpace.exp (t • A_clm)‖ * (‖u‖ + ‖w‖) := by
    intro a b ha hb x hx
    calc Real.exp (z.re * t) * ‖x‖
        = ‖a • sol u w t + b • sol w (-u) t‖ := by
          rw [hx, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ |a| * ‖sol u w t‖ + |b| * ‖sol w (-u) t‖ := by
          simpa only [norm_smul, Real.norm_eq_abs] using
            norm_add_le (a • sol u w t) (b • sol w (-u) t)
      _ ≤ 1 * ‖sol u w t‖ + 1 * ‖sol w (-u) t‖ := by gcongr
      _ = ‖NormedSpace.exp (t • A_clm) u‖ + ‖NormedSpace.exp (t • A_clm) w‖ := by
          rw [one_mul, one_mul, heq_uw, heq_wu]
      _ ≤ ‖NormedSpace.exp (t • A_clm)‖ * ‖u‖ + ‖NormedSpace.exp (t • A_clm)‖ * ‖w‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
      _ = ‖NormedSpace.exp (t • A_clm)‖ * (‖u‖ + ‖w‖) := by ring
  have hsc : Real.cos (z.im * t) ^ 2 + Real.sin (z.im * t) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (z.im * t)
  have hnu := hcomb (Real.cos (z.im * t)) (Real.sin (z.im * t))
    (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) u (by
      dsimp only [sol]
      rw [show Real.cos (z.im * t) • (Real.exp (z.re * t) •
            (Real.cos (z.im * t) • u - Real.sin (z.im * t) • w)) +
          Real.sin (z.im * t) • (Real.exp (z.re * t) •
            (Real.cos (z.im * t) • w - Real.sin (z.im * t) • (-u))) =
          Real.exp (z.re * t) • ((Real.cos (z.im * t) ^ 2 + Real.sin (z.im * t) ^ 2) • u) by
        module, hsc, one_smul])
  have hnw := hcomb (-Real.sin (z.im * t)) (Real.cos (z.im * t))
    (by simpa using Real.abs_sin_le_one _) (Real.abs_cos_le_one _) w (by
      dsimp only [sol]
      rw [show (-Real.sin (z.im * t)) • (Real.exp (z.re * t) •
            (Real.cos (z.im * t) • u - Real.sin (z.im * t) • w)) +
          Real.cos (z.im * t) • (Real.exp (z.re * t) •
            (Real.cos (z.im * t) • w - Real.sin (z.im * t) • (-u))) =
          Real.exp (z.re * t) • ((Real.cos (z.im * t) ^ 2 + Real.sin (z.im * t) ^ 2) • w) by
        module, hsc, one_smul])
  have hexp_le : Real.exp (z.re * t) ≤ 2 * ‖NormedSpace.exp (t • A_clm)‖ :=
    le_of_mul_le_mul_right (by linarith : Real.exp (z.re * t) * (‖u‖ + ‖w‖) ≤
      2 * ‖NormedSpace.exp (t • A_clm)‖ * (‖u‖ + ‖w‖)) huw_pos
  have hone_le : 1 ≤ Real.exp (z.re * t) := Real.one_le_exp (mul_nonneg hz ht)
  linarith

end Helpers

/-! ### 3. Perron-Type Converse Theorem -/

/-- Perron-type converse for finite-lag subexponential weights: if `γ` is finite-lag
subexponential and for every continuous forcing `F` with `F = O(γ)` the solution `x` of
`x'(t) = A x(t) + F(t)` with `x(0) = ζ` satisfies `x = O(γ)`, then `A` is Hurwitz stable. -/
theorem perron_subexponential {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (ζ : EuclideanSpace ℝ (Fin d)) {γ : ℝ → ℝ} (hγ : Asymptotics.IsFiniteLagSubexponential γ)
    (h_adm : ∀ (F : ℝ → EuclideanSpace ℝ (Fin d)),
      ContinuousOn F (Ici 0) → F =O[atTop] γ →
      ∀ (x : ℝ → EuclideanSpace ℝ (Fin d)),
        x 0 = ζ → ODE.IsLinearCaratheodorySolFrom (Matrix.toEuclideanCLM (𝕜 := ℝ) A) F 0 x →
        x =O[atTop] γ) :
    A.IsHurwitzStable := by
  by_cases hd : d = 0
  · subst hd
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro z v hv _
    exact absurd (Subsingleton.elim v 0) hv
  let A_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let x₀ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ NormedSpace.exp (t • A_clm) ζ
  have hx₀_zero : x₀ 0 = ζ := by
    dsimp only [x₀]
    rw [zero_smul ℝ A_clm, NormedSpace.exp_zero, one_apply_eq_self]
  have hx₀_sol : ODE.IsLinearCaratheodorySolFrom A_clm 0 0 x₀ :=
    isLinearCaratheodorySolFrom_exp_apply A_clm ζ
  have hx₀_bigO : x₀ =O[atTop] γ :=
    h_adm 0 continuousOn_const (Asymptotics.isBigO_zero _ _) x₀ hx₀_zero hx₀_sol
  have h_ptwise : ∀ Ftilde : Ici (0 : ℝ) →ᵇ EuclideanSpace ℝ (Fin d),
      ∃ C, ∀ t : Ici (0 : ℝ), ‖weightedResolvOp A_clm hγ t Ftilde‖ ≤ C := by
    intro Ftilde
    let F := weightedForcing γ Ftilde
    have hF_cont : ContinuousOn F (Ici 0) := (continuous_weightedForcing hγ Ftilde).continuousOn
    have hF_bigO : F =O[atTop] γ := isBigO_weightedForcing hγ Ftilde
    let y : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun t ↦ ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A_clm) (F (max s 0))
    obtain ⟨hy0, hy_cont, hy_sol⟩ := isLinearCaratheodorySolFrom_integral_exp A_clm hF_cont
    let x := x₀ + y
    have hx_zero : x 0 = ζ := by simp [x, hx₀_zero, show y 0 = 0 from hy0]
    have hx_sol : ODE.IsLinearCaratheodorySolFrom A_clm F 0 x := by
      simpa only [zero_add] using hx₀_sol.add hy_sol
    have hx_bigO : x =O[atTop] γ := h_adm F hF_cont hF_bigO x hx_zero hx_sol
    have hy_bigO : y =O[atTop] γ := by simpa [x] using hx_bigO.sub hx₀_bigO
    obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp hy_bigO
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hC₁
    let T : ℝ := max T₀ 0
    have hT0 : 0 ≤ T := le_max_right T₀ 0
    have h_op_eq : ∀ t ≥ (0 : ℝ), ∀ ht : 0 ≤ t,
        weightedResolvOp A_clm hγ ⟨t, ht⟩ Ftilde = (γ t)⁻¹ • y t := by
      intro t ht _
      rw [weightedResolvOp_apply]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      simp [F, max_eq_left hs.1]
    have hcont_norm : ContinuousOn (fun t ↦ (γ t)⁻¹ • y t) (Icc 0 T) := by
      have h1 : ContinuousOn (fun t ↦ (γ t)⁻¹) (Icc 0 T) :=
        (hγ.continuousOn.mono Icc_subset_Ici_self).inv₀ fun t ht ↦ (hγ.pos ht.1).ne'
      exact h1.smul hy_cont.continuousOn
    obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_norm
    refine ⟨max C₀ C₁, fun ⟨t, ht⟩ ↦ ?_⟩
    rw [h_op_eq t ht ht]
    rcases le_or_gt t T with htT | hTt
    · exact (hC₀ t ⟨ht, htT⟩).trans (le_max_left C₀ C₁)
    · have hγt : 0 < γ t := hγ.pos ht
      have hbound := hT₀ t ((le_max_left T₀ 0).trans hTt.le)
      rw [Real.norm_of_nonneg hγt.le] at hbound
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγt.le)]
      have hdiv : (γ t)⁻¹ * ‖y t‖ ≤ C₁ :=
        (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hγt.le)).trans_eq
          (by field_simp [hγt.ne'])
      exact hdiv.trans (le_max_right C₀ C₁)
  obtain ⟨M₀, hM₀⟩ := banach_steinhaus h_ptwise
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hT_bound : ∀ t : Ici (0 : ℝ), ‖weightedResolvOp A_clm hγ t‖ ≤ M :=
    fun t ↦ (hM₀ t).trans (le_max_left M₀ 0)
  have hint_bound := integral_opNorm_exp_le_of_bound A hγ hM_nn hT_bound
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  by_contra hge
  push Not at hge
  have hlower := one_le_two_mul_opNorm_exp_of_eigenvector A hv hmv hge
  let T : ℝ := 4 * (d : ℝ) ^ 2 * M + 1
  have hT0 : 0 ≤ T := by positivity
  have hcont_exp : Continuous fun u : ℝ ↦ ‖NormedSpace.exp (u • A_clm)‖ :=
    (differentiable_exp_smul_const ℝ A_clm).continuous.norm
  have h_int_low : (1 / 2 : ℝ) * T ≤ ∫ u in (0 : ℝ)..T, ‖NormedSpace.exp (u • A_clm)‖ := by
    have hconst : ∫ _u in (0 : ℝ)..T, (1 / 2 : ℝ) = (1 / 2 : ℝ) * T := by
      simp [smul_eq_mul, mul_comm]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hT0 intervalIntegrable_const
      (hcont_exp.intervalIntegrable 0 T) fun u hu ↦ hlower u hu.1
  have h_int_upp : ∫ u in (0 : ℝ)..T, ‖NormedSpace.exp (u • A_clm)‖ ≤ 2 * (d : ℝ) ^ 2 * M :=
    hint_bound T hT0
  dsimp only [T] at h_int_low
  linarith

/-- Operator-form corollary of `perron_subexponential`: under the same hypotheses,
`Matrix.toEuclideanCLM (𝕜 := ℝ) A` is Hurwitz stable. -/
theorem perron_subexponential_clm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (ζ : EuclideanSpace ℝ (Fin d)) {γ : ℝ → ℝ} (hγ : Asymptotics.IsFiniteLagSubexponential γ)
    (h_adm : ∀ (F : ℝ → EuclideanSpace ℝ (Fin d)),
      ContinuousOn F (Ici 0) → F =O[atTop] γ →
      ∀ (x : ℝ → EuclideanSpace ℝ (Fin d)),
        x 0 = ζ → ODE.IsLinearCaratheodorySolFrom (Matrix.toEuclideanCLM (𝕜 := ℝ) A) F 0 x →
        x =O[atTop] γ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).IsHurwitzStable :=
  (Matrix.isHurwitzStable_toEuclideanCLM_iff A).mpr (perron_subexponential A ζ hγ h_adm)

end Papers.arxiv_2410_16421
