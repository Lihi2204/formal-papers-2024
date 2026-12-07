module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Gonzalez Martinez, Juan Ricardo
   Muñoz, "Feedback boundary stabilization for the Hirota-Satsuma system with time-delay",
   arXiv:2408.15705, https://arxiv.org/abs/2408.15705. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2408_15705.GainMatrices
public import Papers.arxiv_2408_15705.LinearObservabilityBounds
public import Papers.arxiv_2408_15705.LinearOperator
public import Papers.arxiv_2408_15705.LinearSemigroup
public import Papers.arxiv_2408_15705.StateSpace

import PaperLib.Analysis.Sobolev.IntervalDirichletCalculus
import PaperLib.Analysis.Sobolev.IntervalSobolevLifts
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Domain Counterexamples to Four Source-Paper Formulas in `arXiv:2408.15705v2`

This module constructs genuine domain counterexamples under all standing assumptions (`0 < L`,
`0 < β`, `0 < h`, `IsAdmissibleGain α β`) disproving four uncorrected formulas in
`arXiv:2408.15705v2` (matching `README.md#formalization-notes`):

1. `erratum_adjoint_off_diagonal_counterexample`: Section 2.1 (`\label{eq:Aadj}`,
   `main.tex:323–330`) writes off-diagonal entries `α * β` instead of `2 * α * β` in
   $\tilde{\Phi}_{\alpha,\beta}$.
2. `erratum_kato1_missing_delay_weight_counterexample`: Proposition `pr:Kato` (`\label{eq:Kato1}`,
   `main.tex:357–359`) omits the delay factor `h` on `β * ‖z‖ ^ 2`.
3. `erratum_katotr0_missing_constant_counterexample`: Proposition `pr:Kato` (`\label{eq:Katotr0}`,
   `main.tex:361–363`) omits `1 / (2 * 𝒦)` and `β * h` in the boundary trace energy bound.
4. `erratum_transport_left_trace_counterexample`: Section 3.2 (`main.tex:707`) prints `u_x^2(t, 0)`
   instead of `z(t, 0)^2 = u_x(t, L)^2` in the delay transport energy conservation identity.
-/

public section

noncomputable section

open Filter IntervalSobolev MeasureTheory Set TauCeti TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2408_15705

local instance instFactPosOneEC : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instFactPosOneFourthEC : Fact (0 < (1 / 4 : ℝ)) := ⟨by norm_num⟩
local instance instFactPosTwoEC : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
local instance instFactPosFourEC : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
local instance instFactPosFiveEC : Fact (0 < (5 : ℝ)) := ⟨by norm_num⟩

private lemma l2_inner_unit_eq_setIntegral (f g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ⟪f, g⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, f x * g x := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial,
    mul_comm])

private lemma setIntegral_unit_sq_eq_norm_sq (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∫ x in Ioo (0 : ℝ) 1, (f x) ^ 2 = ‖f‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq f]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])

private lemma mk_pureDelay_mem_hsGeneratorDomain (β h : ℝ) (uHat : IntervalH3 0 1)
    (hu0 : Wkp.firstOrder 2 uHat ∈ w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (huda : derivRepH3L zero_lt_one uHat ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0)
    (hudb : derivRepH3L zero_lt_one uHat ⟨1, right_mem_Icc.2 zero_le_one⟩ = 1) :
    (⟨Wkp.value 3 uHat, 0, W1p.value (W1p.intervalLiftL 0 1 (1, 0))⟩ :
        HirotaSatsumaState 1 β h) ∈ hsGeneratorDomain 1 0 β h := by
  have hv0 : Wkp.firstOrder 2 (0 : IntervalH3 0 1) ∈
      w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := by
    rw [← Wkp.firstOrderL_apply 2, map_zero]; exact (w1p0Submodule _ _ _).zero_mem
  rw [mem_hsGeneratorDomain_iff]
  refine ⟨uHat, 0, W1p.intervalLiftL 0 1 (1, 0), rfl, ?_, rfl, hu0, hv0, huda, ?_, ?_⟩
  · rw [← Wkp.valueL_apply, map_zero]
  · rw [W1p.intervalRepresentativeL_intervalLiftL, hudb]; norm_num
  · rw [map_zero, ContinuousMap.zero_apply, W1p.intervalRepresentativeL_intervalLiftL]; ring

/-- **Erratum 1 counterexample (`\label{eq:Aadj}`, Section 2.1, `main.tex:323–330`).**
At `(L, α, β, h) = (1, 1 / 8, 1 / 4, 2)` with `IsAdmissibleGain (1 / 8) (1 / 4)`, there exists
`W ∈ hsAdjointDomain 1 (1 / 8) (1 / 4) 2` with pinned boundary traces `ω_x(1) = 1`, `θ(0) = 3 / 2`,
and `η_x(0) = 0` strictly violating the compiled inequality `⟪A* W, W⟫_H ≤ (1/2) (ω_x(L), θ(0))^T
\tilde{\Phi} (ω_x(L), θ(0))` when off-diagonal entries `α * β` are used in `\tilde{\Phi}`
(`-29 / 64 < -26 / 64`). -/
theorem erratum_adjoint_off_diagonal_counterexample :
    IsAdmissibleGain (1 / 8) (1 / 4) ∧
      ∃ (W : HirotaSatsumaState 1 (1 / 4) 2) (hW : W ∈ hsAdjointDomain 1 (1 / 8) (1 / 4) 2),
        derivRepH3L zero_lt_one (hsAdjLiftOmega hW) ⟨1, right_mem_Icc.2 zero_le_one⟩ = 1 ∧
          W1p.intervalRepresentativeL zero_lt_one (hsAdjLiftTheta hW)
              ⟨0, left_mem_Icc.2 zero_le_one⟩ = 3 / 2 ∧
            derivRepH3L zero_lt_one (hsAdjLiftEta hW) ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 ∧
              (1 / 2 : ℝ) * quadForm2
                  (Matrix.of ![![2 * (1 / 8 : ℝ) ^ 2 + 1 / 4 - 1, (1 / 8) * (1 / 4)],
                    ![(1 / 8) * (1 / 4), 2 * (1 / 4) ^ 2 - 1 / 4]]) 1 (3 / 2) <
                ⟪hsAdjointGenerator 1 (1 / 8) (1 / 4) 2 ⟨W, hW⟩, W⟫_ℝ := by
  refine ⟨isAdmissibleGain_one_eighth_one_fourth, ?_⟩
  obtain ⟨ηHat, hη0, hηda, hηdb, -, -⟩ := exists_intervalH3_w1p0_boundary_jet zero_lt_one 0 1 0 0
  obtain ⟨ωHat, hω0, hωda, hωdb, -, -⟩ := exists_intervalH3_w1p0_boundary_jet zero_lt_one 0 1 0 0
  let θHat : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := W1p.intervalLiftL 0 1 (3 / 2, 1)
  have hθ0 : W1p.intervalRepresentativeL zero_lt_one θHat ⟨0, left_mem_Icc.2 zero_le_one⟩ =
      3 / 2 := by simp only [θHat, W1p.intervalRepresentativeL_intervalLiftL]; norm_num
  have hθ1 : W1p.intervalRepresentativeL zero_lt_one θHat ⟨1, right_mem_Icc.2 zero_le_one⟩ =
      1 := by simp only [θHat, W1p.intervalRepresentativeL_intervalLiftL]; norm_num
  let W : HirotaSatsumaState 1 (1 / 4) 2 := ⟨Wkp.value 3 ηHat, Wkp.value 3 ωHat, W1p.value θHat⟩
  have hW : W ∈ hsAdjointDomain 1 (1 / 8) (1 / 4) 2 := by
    rw [mem_hsAdjointDomain_iff]
    exact ⟨ηHat, ωHat, θHat, rfl, rfl, rfl, hη0, hω0, hωda, by rw [hθ1, hωdb],
      by rw [hηdb, hωdb, hθ0]; norm_num⟩
  refine ⟨W, hW, ?_, ?_, ?_, ?_⟩
  · rw [hsAdjLiftOmega_eq_of_value_eq hW rfl, hωdb]
  · rw [hsAdjLiftTheta_eq_of_value_eq hW rfl, hθ0]
  · rw [hsAdjLiftEta_eq_of_value_eq hW rfl, hηda]
  · rw [inner_hsAdjointGenerator_self_eq 1 (1 / 8) (1 / 4) 2 ⟨W, hW⟩]; dsimp only
    rw [hsAdjLiftEta_eq_of_value_eq hW rfl, hsAdjLiftOmega_eq_of_value_eq hW rfl,
      hsAdjLiftTheta_eq_of_value_eq hW rfl, hηda, hωdb, hθ0, quadForm2_adjointBoundaryMatrix,
      quadForm2_def]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- **Erratum 2 counterexample (`\label{eq:Kato1}`, Proposition `pr:Kato`, `main.tex:357–359`).**
At `(L, α, β, h) = (1, 0, 1 / 4, 1 / 4)` with `IsAdmissibleGain 0 (1 / 4)`, there exists
`U₀ ∈ hsGeneratorDomain 1 0 (1 / 4) (1 / 4)` whose actual semigroup orbit `U(t) = S(t) U₀` has
initial right-derivative `1 / 2 > 0` for the unweighted functional
`t ↦ ‖(U t).u‖ ^ 2 + ‖(U t).v‖ ^ 2 + (1 / 4) * ‖(U t).z‖ ^ 2`, strictly exceeding its initial
value at some `t > 0`. -/
theorem erratum_kato1_missing_delay_weight_counterexample :
    ∃ hcond : IsAdmissibleGain 0 (1 / 4),
      ∃ U₀ : HirotaSatsumaState 1 (1 / 4) (1 / 4),
        U₀ ∈ hsGeneratorDomain 1 0 (1 / 4) (1 / 4) ∧
          let U : ℝ → HirotaSatsumaState 1 (1 / 4) (1 / 4) := fun t ↦
            (hsSemigroup 1 0 (1 / 4) (1 / 4) hcond).toStronglyContinuousSemigroup.realOperator t U₀
          HasDerivWithinAt
            (fun t ↦ ‖(U t).u‖ ^ 2 + ‖(U t).v‖ ^ 2 + (1 / 4 : ℝ) * ‖(U t).z‖ ^ 2)
            (1 / 2) (Set.Ici 0) 0 ∧
          ∃ t > 0,
            ‖U₀.u‖ ^ 2 + ‖U₀.v‖ ^ 2 + (1 / 4 : ℝ) * ‖U₀.z‖ ^ 2 <
              ‖(U t).u‖ ^ 2 + ‖(U t).v‖ ^ 2 + (1 / 4 : ℝ) * ‖(U t).z‖ ^ 2 := by
  let hcond : IsAdmissibleGain 0 (1 / 4) := isAdmissibleGain_zero_left (by norm_num) (by norm_num)
  obtain ⟨uHat, hu0, huda, hudb, -, -⟩ := exists_intervalH3_w1p0_boundary_jet zero_lt_one 0 1 0 0
  let zHat : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := W1p.intervalLiftL 0 1 (1, 0)
  let U₀ : HirotaSatsumaState 1 (1 / 4) (1 / 4) := ⟨Wkp.value 3 uHat, 0, W1p.value zHat⟩
  have hU₀ : U₀ ∈ hsGeneratorDomain 1 0 (1 / 4) (1 / 4) :=
    mk_pureDelay_mem_hsGeneratorDomain (1 / 4) (1 / 4) uHat hu0 huda hudb
  refine ⟨hcond, U₀, hU₀, ?_⟩
  let S := (hsSemigroup 1 0 (1 / 4) (1 / 4) hcond).toStronglyContinuousSemigroup
  let U : ℝ → HirotaSatsumaState 1 (1 / 4) (1 / 4) := fun t ↦ S.realOperator t U₀
  let A₀ := hsGenerator 1 0 (1 / 4) (1 / 4) ⟨U₀, hU₀⟩
  let U₀' : S.domain := ⟨U₀, (hsSemigroup_domain 1 0 (1 / 4) (1 / 4) hcond).symm ▸ hU₀⟩
  have hUder : HasDerivWithinAt U A₀ (Set.Ici 0) 0 := by
    have horb := S.realOperator_hasDerivWithinAt_Ici U₀' le_rfl
    have hgen_eq :
        S.generator ⟨S.realOperator 0 (U₀' : HirotaSatsumaState 1 (1 / 4) (1 / 4)),
          by rw [S.generator_domain]; exact S.realOperator_mem_domain U₀'.property⟩ = A₀ := by
      have hdom0 : S.realOperator 0 U₀ ∈ hsGeneratorDomain 1 0 (1 / 4) (1 / 4) :=
        hsSemigroup_realOperator_mem_domain 1 0 (1 / 4) (1 / 4) hcond hU₀ 0
      have h1 := LinearPMap.congr_fun (hsSemigroup_generator 1 0 (1 / 4) (1 / 4) hcond)
        (by rw [S.generator_domain]; exact S.realOperator_mem_domain U₀'.property) hdom0
      exact h1.trans (congrArg (hsGenerator 1 0 (1 / 4) (1 / 4))
        (Subtype.ext (S.realOperator_zero_apply U₀)))
    simpa only [U, hgen_eq] using horb
  have hU0 : U 0 = U₀ := S.realOperator_zero_apply U₀
  have hrate : HasDerivWithinAt
      (fun t ↦ ‖(U t).u‖ ^ 2 + ‖(U t).v‖ ^ 2 + (1 / 4 : ℝ) * ‖(U t).z‖ ^ 2)
      (2 * ⟪(U 0).u, A₀.u⟫_ℝ + 2 * ⟪(U 0).v, A₀.v⟫_ℝ +
        (1 / 4 : ℝ) * (2 * ⟪(U 0).z, A₀.z⟫_ℝ)) (Ici 0) 0 := by
    have hr :=
      (((HirotaSatsumaState.uCLM.hasFDerivAt.comp_hasDerivWithinAt 0 hUder).norm_sq).fun_add
        ((HirotaSatsumaState.vCLM.hasFDerivAt.comp_hasDerivWithinAt 0 hUder).norm_sq)).fun_add
        (((HirotaSatsumaState.zCLM.hasFDerivAt.comp_hasDerivWithinAt 0 hUder).norm_sq).const_mul
          (1 / 4 : ℝ))
    simpa only [Function.comp_apply, HirotaSatsumaState.uCLM_apply,
      HirotaSatsumaState.vCLM_apply, HirotaSatsumaState.zCLM_apply] using hr
  have hval : 2 * ⟪(U 0).u, A₀.u⟫_ℝ + 2 * ⟪(U 0).v, A₀.v⟫_ℝ +
      (1 / 4 : ℝ) * (2 * ⟪(U 0).z, A₀.z⟫_ℝ) = 1 / 2 := by
    rw [hU0]
    have hAu : ⟪U₀.u, A₀.u⟫_ℝ = -(1 / 4 : ℝ) := by
      rw [real_inner_comm]
      change ⟪(1 / 2 : ℝ) • thirdDerivLpL 0 1 (hsLiftU hU₀), Wkp.value 3 uHat⟫_ℝ = _
      rw [hsLiftU_eq_of_value_eq hU₀ rfl, inner_smul_left, RCLike.conj_to_real,
        l2_inner_unit_eq_setIntegral,
        setIntegral_thirdDerivLpL_mul_value_self_of_mem_w1p0 zero_lt_one hu0, huda, hudb]; norm_num
    have hAv : ⟪U₀.v, A₀.v⟫_ℝ = 0 := by simp [U₀]
    have hAz : ⟪U₀.z, A₀.z⟫_ℝ = 2 := by
      rw [real_inner_comm]
      change ⟪-(1 / (1 / 4 : ℝ)) • W1p.gradient (hsLiftZ hU₀), W1p.value zHat⟫_ℝ = _
      rw [hsLiftZ_eq_of_value_eq hU₀ rfl, inner_smul_left, RCLike.conj_to_real,
        l2_inner_unit_eq_setIntegral]
      have hcomm : ∫ ρ in Ioo (0 : ℝ) 1, W1p.gradient zHat ρ * W1p.value zHat ρ =
          ∫ ρ in Ioo (0 : ℝ) 1, W1p.value zHat ρ * W1p.gradient zHat ρ :=
        integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
      rw [hcomm, setIntegral_value_mul_gradient_eq_half_sub_sq zero_lt_one zHat]
      simp only [zHat, W1p.intervalRepresentativeL_intervalLiftL]; norm_num
    rw [hAu, hAv, hAz]; norm_num
  rw [hval] at hrate
  refine ⟨hrate, ?_⟩
  let F : ℝ → ℝ := fun t ↦ ‖(U t).u‖ ^ 2 + ‖(U t).v‖ ^ 2 + (1 / 4 : ℝ) * ‖(U t).z‖ ^ 2
  have hslope : Tendsto (slope F 0) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (1 / 2)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hrate).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ⟨hx.le, hx.ne'⟩)
  have hev : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0, (1 / 4 : ℝ) < slope F 0 t :=
    (tendsto_order.mp hslope).1 (1 / 4) (by norm_num)
  have hne : (𝓝[Ioi (0 : ℝ)] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  obtain ⟨t, ht_gt, ht_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  rw [slope_def_field, sub_zero, lt_div_iff₀ ht_pos] at ht_gt
  exact ⟨t, ht_pos, by dsimp only [F] at ht_gt; rw [hU0] at ht_gt; linarith⟩

private lemma exists_errata_small_state (h : ℝ) :
    ∃ (uHat : IntervalH3 0 1) (zHat : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2),
      let U₀ : HirotaSatsumaState 1 (1 / 4) h := ⟨Wkp.value 3 uHat, 0, W1p.value zHat⟩
      U₀ ∈ hsGeneratorDomain 1 0 (1 / 4) h ∧
        derivRepH3L zero_lt_one uHat ⟨1, right_mem_Icc.2 zero_le_one⟩ = 1 ∧
        ‖U₀.u‖ ^ 2 ≤ 1 / 16 ∧ ‖U₀.v‖ ^ 2 = 0 ∧ ‖U₀.z‖ ^ 2 = 1 / 3 := by
  let f : ℝ → ℝ := fun x ↦ 2 * x ^ 4 - 3 * x ^ 3 + x ^ 2
  let f₁ : ℝ → ℝ := fun x ↦ 8 * x ^ 3 - 9 * x ^ 2 + 2 * x
  have hf_der : ∀ x : ℝ, HasDerivAt f (f₁ x) x := fun x ↦ by
    have hx := hasDerivAt_id' x
    exact (((hx.pow 4).const_mul 2).fun_sub ((hx.pow 3).const_mul 3)).fun_add (hx.pow 2) |>
      fun hd ↦ by convert hd using 1; push_cast; ring
  have hf_cd : ContDiff ℝ 3 f := by dsimp only [f]; fun_prop
  obtain ⟨uHat, hu_val, hu_der, -, -⟩ := exists_intervalH3_of_contDiff zero_lt_one hf_cd
  have hderiv_f : deriv f = f₁ := funext fun x ↦ (hf_der x).deriv
  have huda : derivRepH3L zero_lt_one uHat ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := by
    rw [hu_der, hderiv_f]; dsimp only [f₁]; norm_num
  have hudb : derivRepH3L zero_lt_one uHat ⟨1, right_mem_Icc.2 zero_le_one⟩ = 1 := by
    rw [hu_der, hderiv_f]; dsimp only [f₁]; norm_num
  have hu0 : Wkp.firstOrder 2 uHat ∈ w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := by
    rw [W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by simp) zero_lt_one,
      W1p.intervalTraceL_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    exact ⟨by rw [← valRepH3L_def, hu_val ⟨0, left_mem_Icc.2 zero_le_one⟩]; dsimp [f]; norm_num,
      by have h1 := hu_val ⟨1, right_mem_Icc.2 zero_le_one⟩
         rw [← valRepH3L_def]; exact h1.trans (by dsimp [f]; norm_num)⟩
  let zHat : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := W1p.intervalLiftL 0 1 (1, 0)
  let U₀ : HirotaSatsumaState 1 (1 / 4) h := ⟨Wkp.value 3 uHat, 0, W1p.value zHat⟩
  have hU₀ : U₀ ∈ hsGeneratorDomain 1 0 (1 / 4) h :=
    mk_pureDelay_mem_hsGeneratorDomain (1 / 4) h uHat hu0 huda hudb
  have hu_norm : ‖U₀.u‖ ^ 2 ≤ 1 / 16 := by
    change ‖Wkp.value 3 uHat‖ ^ 2 ≤ 1 / 16
    rw [← setIntegral_unit_sq_eq_norm_sq]
    have hae : (fun x ↦ (Wkp.value 3 uHat x) ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ (f x) ^ 2 := by
      filter_upwards [value_ae_eq_valRepH3L zero_lt_one uHat,
        ae_restrict_mem measurableSet_Ioo] with x hx hxI
      rw [hx, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxI),
        hu_val ⟨x, Ioo_subset_Icc_self hxI⟩]
    rw [integral_congr_ae hae]
    have hle : ∫ x in Ioo (0 : ℝ) 1, (f x) ^ 2 ≤ ∫ _ in Ioo (0 : ℝ) 1, (1 / 16 : ℝ) := by
      refine setIntegral_mono_on ((hf_cd.continuous.pow 2).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self) (integrableOn_const (hs := by simp)) measurableSet_Ioo
        fun x hx ↦ ?_
      have h0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)
      have h1 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
      have hsq1 : (x * (1 - x)) ^ 2 ≤ 1 / 16 := by nlinarith
      have hsq2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have hsq3 : (1 - 2 * x) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      calc (f x) ^ 2 = x ^ 2 * (x * (1 - x)) ^ 2 * (1 - 2 * x) ^ 2 := by dsimp [f]; ring
        _ ≤ 1 * (1 / 16) * 1 := mul_le_mul (mul_le_mul hsq2 hsq1 (sq_nonneg _) zero_le_one)
          hsq3 (sq_nonneg _) (by norm_num)
        _ = 1 / 16 := by norm_num
    exact hle.trans_eq (by simp [measureReal_def])
  have hz_norm : ‖U₀.z‖ ^ 2 = 1 / 3 := by
    change ‖W1p.value zHat‖ ^ 2 = 1 / 3
    rw [← setIntegral_unit_sq_eq_norm_sq]
    have hae : (fun ρ ↦ (W1p.value zHat ρ) ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun ρ ↦ (1 - ρ) ^ 2 := by
      filter_upwards [W1p.value_ae_eq_intervalRepresentativeL zero_lt_one zHat,
        ae_restrict_mem measurableSet_Ioo] with ρ hρ hρI
      rw [hρ, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hρI)]
      dsimp [zHat]; rw [W1p.intervalRepresentativeL_intervalLiftL]; ring
    rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hprim : ∀ ρ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ 3 / 3) ((1 - ρ) ^ 2) ρ := fun ρ _ ↦ by
      convert (((hasDerivAt_id' ρ).const_sub 1).pow 3).neg.div_const 3 using 1; push_cast; ring
    rw [integral_eq_sub_of_hasDerivAt hprim
      (((continuous_const.sub continuous_id').pow 2).intervalIntegrable 0 1)]; norm_num
  exact ⟨uHat, zHat, hU₀, hudb, hu_norm, by simp, hz_norm⟩

/-- **Erratum 3 counterexample (`\label{eq:Katotr0}`, Proposition `pr:Kato`, `main.tex:361–363`).**
At `(L, α, β, h, T) = (1, 0, 1 / 4, 4, 5)` (`β * h = 1` and `IsAdmissibleGain 0 (1 / 4)`), there
exists `U₀ ∈ hsGeneratorDomain 1 0 (1 / 4) 4` with `‖U₀.u‖² + ‖U₀.v‖² + ‖U₀.z‖² = ‖U₀‖² < 1`,
whose genuine semigroup boundary trace energy `‖trUx‖² + ‖trZ1‖² ≥ 4 / 3` strictly exceeds
`‖U₀.u‖² + ‖U₀.v‖² + ‖U₀.z‖²`. -/
theorem erratum_katotr0_missing_constant_counterexample :
    ∃ hcond : IsAdmissibleGain 0 (1 / 4),
      ∃ U₀ : HirotaSatsumaState 1 (1 / 4) 4,
        U₀ ∈ hsGeneratorDomain 1 0 (1 / 4) 4 ∧
          ‖U₀.u‖ ^ 2 + ‖U₀.v‖ ^ 2 + ‖U₀.z‖ ^ 2 < 1 ∧
          ‖U₀.u‖ ^ 2 + ‖U₀.v‖ ^ 2 + ‖U₀.z‖ ^ 2 <
            ‖linearTraceUxRCLM 1 0 (1 / 4) 4 hcond 5 U₀‖ ^ 2 +
              ‖linearTraceZ1RCLM 1 0 (1 / 4) 4 hcond 5 U₀‖ ^ 2 := by
  let hcond : IsAdmissibleGain 0 (1 / 4) := isAdmissibleGain_zero_left (by norm_num) (by norm_num)
  obtain ⟨uHat, zHat, hU₀, -, hu_norm, hv0_norm, hz_norm⟩ := exists_errata_small_state 4
  let U₀ : HirotaSatsumaState 1 (1 / 4) 4 := ⟨Wkp.value 3 uHat, 0, W1p.value zHat⟩
  have hlt1 : ‖U₀.u‖ ^ 2 + ‖U₀.v‖ ^ 2 + ‖U₀.z‖ ^ 2 < 1 := by linarith
  have hdelay := norm_z_sq_le_traces_of_lt 1 0 (1 / 4) 4 hcond 5 (by norm_num : (4 : ℝ) < 5) U₀
  refine ⟨hcond, U₀, hU₀, hlt1, ?_⟩
  linarith [hdelay, hz_norm, hu_norm, hv0_norm]

/-- **Erratum 4 counterexample (`main.tex:707`, proof of `\eqref{eq:Kato.delay}`).**
At `(L, α, β, h, T) = (1, 0, 1 / 4, 1, 1)` under `IsAdmissibleGain 0 (1 / 4)`, there exists
`U₀ ∈ hsGeneratorDomain 1 0 (1 / 4) 1` whose classical semigroup orbit satisfies `u_x(t, 0) = 0`
for all `t : ℝ`, yet `0 + h * ‖U₀.z‖² < ‖trZ1‖² + h * ‖(S(1) U₀).z‖²` because `‖trUx‖² > 0`. -/
theorem erratum_transport_left_trace_counterexample :
    ∃ hcond : IsAdmissibleGain 0 (1 / 4),
      ∃ (U₀ : HirotaSatsumaState 1 (1 / 4) 1) (hU₀ : U₀ ∈ hsGeneratorDomain 1 0 (1 / 4) 1),
        (∀ t : ℝ,
          derivRepH3L zero_lt_one
            (hsLiftU (hsSemigroup_realOperator_mem_domain 1 0 (1 / 4) 1 hcond hU₀ t))
            ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0) ∧
          (0 : ℝ) + (1 : ℝ) * ‖U₀.z‖ ^ 2 <
            ‖linearTraceZ1RCLM 1 0 (1 / 4) 1 hcond 1 U₀‖ ^ 2 +
              (1 : ℝ) *
                ‖((hsSemigroup 1 0 (1 / 4) 1 hcond).toStronglyContinuousSemigroup.realOperator
                  1 U₀).z‖ ^ 2 := by
  let hcond : IsAdmissibleGain 0 (1 / 4) := isAdmissibleGain_zero_left (by norm_num) (by norm_num)
  obtain ⟨uHat, zHat, hU₀, hudb, -, -, -⟩ := exists_errata_small_state 1
  let U₀ : HirotaSatsumaState 1 (1 / 4) 1 := ⟨Wkp.value 3 uHat, 0, W1p.value zHat⟩
  refine ⟨hcond, U₀, hU₀, fun t ↦ derivRep_hsLiftU_left
    (hsSemigroup_realOperator_mem_domain 1 0 (1 / 4) 1 hcond hU₀ t), ?_⟩
  let hUt := fun t ↦ hsSemigroup_realOperator_mem_domain 1 0 (1 / 4) 1 hcond hU₀ t
  let uxL : ℝ → ℝ := fun t ↦
    derivRepH3L zero_lt_one (hsLiftU (hUt t)) ⟨1, right_mem_Icc.2 zero_le_one⟩
  have huxL_cont : Continuous uxL := continuous_linearTraceUxRFun 1 0 (1 / 4) 1 hcond ⟨U₀, hU₀⟩
  have huxL_0 : uxL 0 = 1 := by
    dsimp only [uxL]
    have hlift0 : hsLiftU (hUt 0) = uHat := by
      refine hsLiftU_eq_of_value_eq _ ?_
      rw [(hsSemigroup 1 0 (1 / 4) 1 hcond).toStronglyContinuousSemigroup.realOperator_zero_apply]
    rw [hlift0, hudb]
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (huxL_cont.continuousAt (x := 0)) (1 / 2) (by norm_num)
  let δ₁ : ℝ := min (δ / 2) 1
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ_pos) zero_lt_one
  have hδ₁_le : δ₁ ≤ 1 := min_le_right _ _
  have hux_pos : 0 < ‖linearTraceUxRCLM 1 0 (1 / 4) 1 hcond 1 U₀‖ ^ 2 := by
    change 0 < ‖linearTraceUxRCLM 1 0 (1 / 4) 1 hcond 1
      ((⟨U₀, hU₀⟩ : hsGeneratorDomain 1 0 (1 / 4) 1) : HirotaSatsumaState 1 (1 / 4) 1)‖ ^ 2
    rw [linearTraceUxRCLM_apply_coe, ← setIntegral_unit_sq_eq_norm_sq]
    have hae : (fun t ↦
        ((memLp_linearTraceUxR 1 0 (1 / 4) 1 hcond 1 ⟨U₀, hU₀⟩).toLp uxL t) ^ 2) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) 1)] fun t ↦ (uxL t) ^ 2 := by
      filter_upwards [(memLp_linearTraceUxR 1 0 (1 / 4) 1 hcond 1 ⟨U₀, hU₀⟩).coeFn_toLp] with
        t ht
      dsimp only [uxL] at ht ⊢; rw [ht]
    rw [integral_congr_ae hae]
    have hint_sub : ∫ _ in Ioo (0 : ℝ) δ₁, (1 / 4 : ℝ) ≤ ∫ t in Ioo (0 : ℝ) δ₁, (uxL t) ^ 2 := by
      refine setIntegral_mono_on (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((huxL_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        measurableSet_Ioo fun t ht ↦ ?_
      have ht_dist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact ht.2.trans_le ((min_le_left _ _).trans (half_lt_self hδ_pos).le)
      have hux_gt : (1 / 2 : ℝ) < uxL t := by
        have hlt := hδ ht_dist
        rw [Real.dist_eq, huxL_0] at hlt
        linarith [(abs_lt.mp hlt).1]
      nlinarith
    have hint_mono : ∫ t in Ioo (0 : ℝ) δ₁, (uxL t) ^ 2 ≤ ∫ t in Ioo (0 : ℝ) 1, (uxL t) ^ 2 :=
      setIntegral_mono_set
        ((huxL_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (Eventually.of_forall fun t ↦ sq_nonneg (uxL t))
        (Eventually.of_forall fun _ ht ↦ Ioo_subset_Ioo_right hδ₁_le ht)
    have hval_δ₁ : ∫ _ in Ioo (0 : ℝ) δ₁, (1 / 4 : ℝ) = (1 / 4 : ℝ) * δ₁ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hδ₁_pos.le, mul_comm]
    linarith [hint_sub, hint_mono, hval_δ₁]
  have htrans := transport_energy_identity 1 0 (1 / 4) 1 hcond 1 U₀
  linarith [htrans, hux_pos]

end Papers.arxiv_2408_15705

end
