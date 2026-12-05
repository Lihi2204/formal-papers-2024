module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Agrachev, Bettina Kazandjian,
   "Optimal Control for Linear Systems with L1-norm cost", arXiv:2404.07913,
   https://arxiv.org/abs/2404.07913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2404_07913.InfiniteHorizon
public import Papers.arxiv_2404_07913.HyperbolicDiag2D
public import Papers.arxiv_2404_07913.HyperbolicShear2D
public import Papers.arxiv_2404_07913.HyperbolicSpiral2D

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg

/-!
# Two-Dimensional Hyperbolic Systems: Infinite-Horizon Optimality and Synthesis

Infinite-horizon optimal control synthesis, general input-vector reductions, and the full real
normal-form classification for Section 4.2 (`\subsection{Hyperbolic systems}`, lines 656–926) of
Andrei Agrachev and Bettina Kazandjian, *Optimal Control for Linear Systems with $L^1$-norm Cost*,
`arXiv:2404.07913`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2404.07913».tendsto_stateTrajectory_conj_iff`,
  `Papers.«arxiv-2404.07913».isOptimalInf_conj_iff`,
  `Papers.«arxiv-2404.07913».isOptimalInf_conj_inv_iff`,
  `Papers.«arxiv-2404.07913».mem_attainableSetInf_conj_inv_iff`,
  `Papers.«arxiv-2404.07913».optCostInf_conj_inv`:
  basis-change transport of infinite-horizon stabilization, attainability, and optimality.
- `Papers.«arxiv-2404.07913».neg_diagMat2_isHurwitzStable`,
  `Papers.«arxiv-2404.07913».neg_shearMat2_isHurwitzStable`,
  `Papers.«arxiv-2404.07913».neg_spiralMat2_isHurwitzStable`:
  anti-Hurwitz stability of the three positive-real-part 2D normal forms.
- `Papers.«arxiv-2404.07913».exists_firstHit_optimalInf_of_antiHurwitz`,
  `Papers.«arxiv-2404.07913».exists_twoBranchSwitch_isOptimalInf_of_finite`:
  first-hit finite-horizon reduction and two-branch switching lift for anti-Hurwitz systems.
- `Papers.«arxiv-2404.07913».existsUnique_twoBranchSwitch_isOptimalInf_diag`,
  `Papers.«arxiv-2404.07913».existsUnique_twoBranchSwitch_isOptimalInf_diag_general`,
  `Papers.«arxiv-2404.07913».mem_attainableSetInf_diag_general_iff`,
  `Papers.«arxiv-2404.07913».isOpen_attainableSetInf_diag_general`:
  Proposition 7 and Theorem 7 (`L1.tex:678–753`) on the infinite horizon for general `(b₁, b₂)`.
- `Papers.«arxiv-2404.07913».existsUnique_twoBranchSwitch_isOptimalInf_shear`,
  `Papers.«arxiv-2404.07913».existsUnique_twoBranchSwitch_isOptimalInf_shear_general`,
  `Papers.«arxiv-2404.07913».mem_attainableSetInf_shear_general_iff`,
  `Papers.«arxiv-2404.07913».isOpen_attainableSetInf_shear_general`:
  Proposition 8 and Theorem 8 (`L1.tex:793–862`) on the infinite horizon for general `(b₁, b₂)`.
- `Papers.«arxiv-2404.07913».existsUnique_spiralSwitching_isOptimalInf`,
  `Papers.«arxiv-2404.07913».existsUnique_spiralSwitching_isOptimalInf_general`,
  `Papers.«arxiv-2404.07913».mem_attainableSetInf_spiral_general_iff`,
  `Papers.«arxiv-2404.07913».isOpen_attainableSetInf_spiral_general`,
  `Papers.«arxiv-2404.07913».spiralSwitching_shift_invariant`,
  `Papers.«arxiv-2404.07913».spiralSwitching_backward_isOptimalInf`,
  `Papers.«arxiv-2404.07913».spiralSwitching_earliestThreshold_strict`:
  Proposition 9 and backward spiral synthesis (`L1.tex:871–913`).
- `Papers.«arxiv-2404.07913».existsUnique_optimalInf_of_neg_isHurwitzStable_fin_two`:
  unified infinite-horizon existence, a.e.-uniqueness, and switching classification for all
  controllable 2D anti-Hurwitz systems (`L1.tex:658–677`).

## Source correspondence

Formalizes the infinite-horizon theorems and reductions of Section 4.2 (`L1.tex:656–913`) of
`L1.tex`.
-/

public section

open Filter MeasureTheory NormedSpace Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_07913

/-! ### Basis-Change Transport and 2D Anti-Hurwitz Stability -/

section TransportAndHurwitz

variable {n m : ℕ}

private theorem isSpectrallyHyperbolic_of_antiHurwitz' {A : Matrix (Fin n) (Fin n) ℝ}
    (hanti : (-A).IsHurwitzStable) : A.IsSpectrallyHyperbolic :=
  Matrix.isSpectrallyHyperbolic_iff.mpr fun z hz ↦ by
    have hneg : Polynomial.aeval (-z) (-A).charpoly = 0 := by
      rw [Matrix.charpoly_neg, map_mul, Polynomial.aeval_comp, Polynomial.aeval_neg,
        Polynomial.aeval_X, neg_neg, hz, mul_zero]
    have hlt := (Matrix.isHurwitzStable_iff.mp hanti) (-z) hneg
    simp only [Complex.neg_re, neg_lt_zero] at hlt
    exact hlt.ne'

private theorem inv_inv_eq_of_det_ne_zero {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.det ≠ 0) :
    (Q⁻¹)⁻¹ = Q :=
  Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hQ))

private theorem det_inv_ne_zero {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.det ≠ 0) :
    (Q⁻¹).det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero hQ

private theorem matCLM_inv_injective {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.det ≠ 0) :
    Function.Injective (matCLM P) := by
  have hPdet : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  intro x y hxy
  have h1 := congrArg (matCLM P⁻¹) hxy
  rwa [← matCLM_mul, ← matCLM_mul, Matrix.nonsing_inv_mul P hPdet, matCLM_one,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply] at h1

private theorem stateTrajectory_eq_of_ae_eq_Ici
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    (hae : u =ᵐ[volume.restrict (Ici 0)] v) {t : ℝ} (ht : 0 ≤ t) :
    stateTrajectory A B x₀ u t = stateTrajectory A B x₀ v t := by
  rw [stateTrajectory_def, stateTrajectory_def]
  congr 2
  refine intervalIntegral.integral_congr_ae ?_
  have hsub : u =ᵐ[volume.restrict (Ioc 0 t)] v :=
    ae_mono (Measure.restrict_mono (fun _ (h : _ ∈ Ioc (0 : ℝ) t) ↦ (h.1.le : _ ∈ Ici (0 : ℝ)))
      le_rfl) hae
  rw [Set.uIoc_of_le ht]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hsub] with τ hτ hτmem
  rw [hτ hτmem]

private theorem costInf_eq_of_ae_eq_Ici {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    (hae : u =ᵐ[volume.restrict (Ici 0)] v) :
    costInf u = costInf v := by
  rw [costInf_def, costInf_def]
  exact setIntegral_congr_ae measurableSet_Ici
    ((ae_restrict_iff' measurableSet_Ici).mp hae |>.mono fun t ht htmem ↦ by rw [ht htmem])

private theorem isAdmissibleControlInf_of_ae_eq {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : IsAdmissibleControlInf u) (hae : u =ᵐ[volume.restrict (Ici 0)] v)
    (hbdd : ∀ t : ℝ, 0 ≤ t → ‖v t‖ ≤ 1) :
    IsAdmissibleControlInf v :=
  ⟨hu.1.congr_fun_ae hae, hbdd⟩

private theorem colVec2_of_mat (B : Matrix (Fin 2) (Fin 1) ℝ) :
    colVec2 (B 0 0) (B 1 0) = B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [colVec2_apply]

/-- Invertible linear change of state coordinates `x = P y` (`P.det ≠ 0`) preserves
convergence of `stateTrajectory` to `0` as `t → ∞`. -/
theorem tendsto_stateTrajectory_conj_iff {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.det ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : IsAdmissibleControlInf u) :
    Tendsto (stateTrajectory (P * A * P⁻¹) (P * B) (matCLM P x₀) u) atTop (𝓝 0) ↔
      Tendsto (stateTrajectory A B x₀ u) atTop (𝓝 0) := by
  have hPdet : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hev : ∀ᶠ t : ℝ in atTop,
      stateTrajectory (P * A * P⁻¹) (P * B) (matCLM P x₀) u t =
        matCLM P (stateTrajectory A B x₀ u t) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact stateTrajectory_conj hP x₀ u ht (isAdmissibleControl_of_inf hu)
  rw [tendsto_congr' hev]
  constructor
  · intro htend
    have hcomp := ((matCLM P⁻¹).continuous.tendsto 0).comp htend
    rw [map_zero] at hcomp
    refine hcomp.congr fun t ↦ ?_
    dsimp only [Function.comp_def]
    rw [← matCLM_mul, Matrix.nonsing_inv_mul P hPdet, matCLM_one, ContinuousLinearMap.id_apply]
  · intro htend
    have hcomp := ((matCLM P).continuous.tendsto 0).comp htend
    rwa [map_zero] at hcomp

/-- Invertible linear state transformation preserves `IsOptimalInf`. -/
theorem isOptimalInf_conj_iff {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.det ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsOptimalInf (P * A * P⁻¹) (P * B) (matCLM P x₀) u ↔ IsOptimalInf A B x₀ u := by
  simp only [isOptimalInf_iff, optCostInf_conj hP]
  constructor <;> rintro ⟨hu, ht, hcost⟩ <;> refine ⟨hu, ?_, hcost⟩
  · exact (tendsto_stateTrajectory_conj_iff hP x₀ hu).mp ht
  · exact (tendsto_stateTrajectory_conj_iff hP x₀ hu).mpr ht

/-- Similarity `Q⁻¹ * A * Q`, `Q⁻¹ * B` preserves `IsOptimalInf`. -/
theorem isOptimalInf_conj_inv_iff {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.det ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsOptimalInf (Q⁻¹ * A * Q) (Q⁻¹ * B) (matCLM Q⁻¹ x₀) u ↔ IsOptimalInf A B x₀ u := by
  have h := isOptimalInf_conj_iff (A := A) (B := B) (det_inv_ne_zero hQ) x₀ u
  rwa [inv_inv_eq_of_det_ne_zero hQ] at h

/-- Similarity `Q⁻¹ * A * Q`, `Q⁻¹ * B` preserves `attainableSetInf`. -/
theorem mem_attainableSetInf_conj_inv_iff {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.det ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    matCLM Q⁻¹ x₀ ∈ attainableSetInf (Q⁻¹ * A * Q) (Q⁻¹ * B) ↔ x₀ ∈ attainableSetInf A B := by
  have h := mem_attainableSetInf_conj_iff (A := A) (B := B) (det_inv_ne_zero hQ) x₀
  rwa [inv_inv_eq_of_det_ne_zero hQ] at h

/-- Similarity `Q⁻¹ * A * Q`, `Q⁻¹ * B` preserves `optCostInf`. -/
theorem optCostInf_conj_inv {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.det ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    optCostInf (Q⁻¹ * A * Q) (Q⁻¹ * B) (matCLM Q⁻¹ x₀) = optCostInf A B x₀ := by
  have h := optCostInf_conj (A := A) (B := B) (det_inv_ne_zero hQ) x₀
  rwa [inv_inv_eq_of_det_ne_zero hQ] at h

/-- `-diagMat2 lam₁ lam₂` is Hurwitz stable whenever `0 < lam₁` and `0 < lam₂`. -/
theorem neg_diagMat2_isHurwitzStable {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h2 : 0 < lam₂) :
    (-diagMat2 lam₁ lam₂).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.neg_apply, diagMat2_apply, Fin.isValue, and_self, ↓reduceIte, zero_ne_one,
    one_ne_zero, and_false, false_and, neg_zero, mul_zero, sub_zero]
  exact ⟨by linarith, by nlinarith⟩

/-- `-shearMat2 lam` is Hurwitz stable whenever `0 < lam`. -/
theorem neg_shearMat2_isHurwitzStable {lam : ℝ} (hlam : 0 < lam) :
    (-shearMat2 lam).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.neg_apply, shearMat2_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
    and_self, one_ne_zero, neg_zero, mul_zero, sub_zero]
  exact ⟨by linarith, by nlinarith⟩

/-- `-spiralMat2 α β` is Hurwitz stable whenever `0 < α`. -/
theorem neg_spiralMat2_isHurwitzStable {α : ℝ} (hα : 0 < α) (β : ℝ) :
    (-spiralMat2 α β).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.neg_apply, spiralMat2_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
    and_self, one_ne_zero, neg_neg]
  exact ⟨by linarith, by nlinarith [sq_nonneg β]⟩

end TransportAndHurwitz

/-! ### First-Hit Reduction and Two-Branch Lift for Anti-Hurwitz Systems -/

section FirstHitAndLift

variable {n m : ℕ}

private theorem continuousOn_stateTrajectory
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControl T u) :
    ContinuousOn (stateTrajectory A B x₀ u) (Icc 0 T) := by
  let f : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ matCLM (exp ((-τ) • A) * B) (u τ)
  have hint : IntervalIntegrable f volume 0 T := intervalIntegrable_exp_mul_control hT hu
  have hprim : ContinuousOn (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, f τ) (Icc 0 T) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hint
      (show (0 : ℝ) ∈ Set.uIcc 0 T by rw [Set.uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)
    rwa [Set.uIcc_of_le hT] at h1
  have hexp : Continuous (fun t : ℝ ↦ matCLM (exp (t • A))) := by
    have hcont : Continuous (fun t : ℝ ↦ exp (t • A)) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt
    exact continuous_matCLM.comp hcont
  have hsum : ContinuousOn (fun t : ℝ ↦ x₀ + ∫ τ in (0 : ℝ)..t, f τ) (Icc 0 T) :=
    continuousOn_const.add hprim
  exact hexp.continuousOn.clm_apply hsum

/-- For a controllable anti-Hurwitz system and nonzero `x₀ ∈ attainableSetInf A B`, there exists
an infinite-horizon optimal control `u` and a first hitting time `T > 0` such that `u` vanishes on
`(T, ∞)`, `IsOptimalFinite A B T x₀ u`, and `x(t; u) ≠ 0` for all `t ∈ [0, T)`. -/
theorem exists_firstHit_optimalInf_of_antiHurwitz {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hctrl : Matrix.IsControllable A B)
    (hanti : (-A).IsHurwitzStable) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ attainableSetInf A B) (hx₀_ne : x₀ ≠ 0) :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin m)) (T : ℝ),
      0 < T ∧
      IsOptimalInf A B x₀ u ∧
      IsOptimalFinite A B T x₀ u ∧
      stateTrajectory A B x₀ u T = 0 ∧
      (∀ t ∈ Ico (0 : ℝ) T, stateTrajectory A B x₀ u t ≠ 0) ∧
      (∀ t : ℝ, T < t → u t = 0) := by
  have hhyp : A.IsSpectrallyHyperbolic := isSpectrallyHyperbolic_of_antiHurwitz' hanti
  obtain ⟨u₀, hu₀_inf, T₁, hT₁, hu₀_zero, _, hcost_fin⟩ :=
    exists_optimalControlInf_of_isSpectrallyHyperbolic hctrl hhyp hx₀
  have hu₀_admT1 : IsAdmissibleControl T₁ u₀ := isAdmissibleControl_of_inf hu₀_inf.1
  have hxT1 : stateTrajectory A B x₀ u₀ T₁ = 0 := by
    obtain ⟨K, α, hK, _, hdec⟩ := exists_exp_neg_decay_of_antiHurwitz hanti
    have htend0 : Tendsto (fun t : ℝ ↦ K * ‖stateTrajectory A B x₀ u₀ t‖) atTop (𝓝 0) := by
      simpa using hu₀_inf.tendsto_stateTrajectory_zero.norm.const_mul K
    have hnorm0 : ‖stateTrajectory A B x₀ u₀ T₁‖ ≤ 0 := by
      refine ge_of_tendsto htend0 ?_
      filter_upwards [eventually_ge_atTop T₁] with t ht
      have hzero_Ioc : ∀ᵐ τ ∂volume.restrict (Ioc T₁ t), u₀ τ = 0 :=
        ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ hu₀_zero τ hτ.1
      have hev := stateTrajectory_eq_exp_sub_of_ae_zero A B x₀ hT₁.le ht
        (isAdmissibleControl_of_inf hu₀_inf.1) hzero_Ioc
      have hcancel := congrArg (matCLM (exp (-(t - T₁) • A))) hev
      rw [matCLM_exp_neg_cancel] at hcancel
      have hexp_le : Real.exp (-α * (t - T₁)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr ht])
      calc ‖stateTrajectory A B x₀ u₀ T₁‖
          = ‖matCLM (exp (-(t - T₁) • A)) (stateTrajectory A B x₀ u₀ t)‖ := by rw [hcancel]
        _ ≤ (K * Real.exp (-α * (t - T₁))) * ‖stateTrajectory A B x₀ u₀ t‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hdec (t - T₁) (sub_nonneg.mpr ht)) (norm_nonneg _))
        _ ≤ (K * 1) * ‖stateTrajectory A B x₀ u₀ t‖ := by gcongr
        _ = K * ‖stateTrajectory A B x₀ u₀ t‖ := by ring
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) T₁ | stateTrajectory A B x₀ u₀ t = 0}
  have hS_ne : S.Nonempty := ⟨T₁, ⟨hT₁.le, le_rfl⟩, hxT1⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hS_closed : IsClosed S :=
    (continuousOn_stateTrajectory A B x₀ hT₁.le hu₀_admT1).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  let T : ℝ := sInf S
  have hT_mem : T ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hT_le : T ≤ T₁ := hT_mem.1.2
  have hT_nonneg : 0 ≤ T := hT_mem.1.1
  have hx₀_T : stateTrajectory A B x₀ u₀ T = 0 := hT_mem.2
  have hT_pos : 0 < T := by
    refine lt_of_le_of_ne hT_nonneg fun h0 ↦ hx₀_ne ?_
    simpa [← h0] using hx₀_T
  let u : ℝ → EuclideanSpace ℝ (Fin m) := extendControlByZero T u₀
  have hu_admT : IsAdmissibleControl T u :=
    (isAdmissibleControl_of_inf hu₀_inf.1).extendControlByZero
  have hu_admT_u0 : IsAdmissibleControl T u₀ := isAdmissibleControl_of_inf hu₀_inf.1
  have hu_eq_traj (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) :
      stateTrajectory A B x₀ u t = stateTrajectory A B x₀ u₀ t := by
    rw [stateTrajectory_def, stateTrajectory_def]
    congr 2
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht0] at hτ
    dsimp only [u]; rw [extendControlByZero_of_le (hτ.2.trans htT)]
  have hxT : stateTrajectory A B x₀ u T = 0 := (hu_eq_traj T hT_pos.le le_rfl).trans hx₀_T
  have hxne : ∀ t ∈ Ico (0 : ℝ) T, stateTrajectory A B x₀ u t ≠ 0 := by
    intro t ht hzero
    have ht_mem : t ∈ S := ⟨⟨ht.1, ht.2.le.trans hT_le⟩,
      (hu_eq_traj t ht.1 ht.2.le).symm.trans hzero⟩
    exact ht.2.not_ge (csInf_le hS_bdd ht_mem)
  have hu_inf_adm : IsAdmissibleControlInf u :=
    isAdmissibleControlInf_extendControlByZero hu_admT_u0
  have hu_tend : Tendsto (stateTrajectory A B x₀ u) atTop (𝓝 0) :=
    tendsto_atTop_of_eventually_const (i₀ := T) fun t ht ↦
      stateTrajectory_extendControlByZero_eq_zero A B x₀ hT_pos.le ht hu_admT_u0 hx₀_T
  have hcost_u_eq : costInf u = costFinite T u := costInf_extendControlByZero hT_pos.le u₀ |>.trans
    (by
      rw [costFinite_def, costFinite_def]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le hT_pos.le] at hτ
      dsimp only [u]; rw [extendControlByZero_of_le hτ.2])
  have hcost_le_u0 : costFinite T u ≤ costFinite T₁ u₀ := by
    rw [costFinite_def, costFinite_def, intervalIntegral.integral_of_le hT_pos.le,
      intervalIntegral.integral_of_le hT₁.le]
    have hnorm1 : (∫ t in Ioc 0 T, ‖u t‖) = ∫ t in Ioc 0 T, ‖u₀ t‖ :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        simp [u, extendControlByZero_of_le ht.2]
    rw [hnorm1]
    exact setIntegral_mono_set
      (IntegrableOn.mono_set (integrableOn_Icc_of_isAdmissibleControl hu₀_admT1).norm
        Ioc_subset_Icc_self)
      (ae_of_all _ fun _ ↦ norm_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right hT_le))
  have hcost_inf_eq : costInf u = optCostInf A B x₀ :=
    le_antisymm (by linarith [hcost_u_eq, hcost_le_u0, hcost_fin])
      (optCostInf_le_costInf hu_inf_adm hu_tend)
  have hu_fin_opt : IsOptimalFinite A B T x₀ u := by
    refine ⟨hu_admT, hxT, le_antisymm ?_ (optCostFinite_le_costFinite hT_pos.le hu_admT hxT)⟩
    refine le_csInf ⟨costFinite T u, u, ⟨hu_admT, hxT⟩, rfl⟩ ?_
    rintro _ ⟨w, ⟨hw, hxw⟩, rfl⟩
    have hw_inf := isAdmissibleControlInf_extendControlByZero hw
    have hxw_tend : Tendsto (stateTrajectory A B x₀ (extendControlByZero T w)) atTop (𝓝 0) :=
      tendsto_atTop_of_eventually_const (i₀ := T) fun t ht ↦
        stateTrajectory_extendControlByZero_eq_zero A B x₀ hT_pos.le ht hw hxw
    rw [← hcost_u_eq, hcost_inf_eq, ← costInf_extendControlByZero hT_pos.le w]
    exact optCostInf_le_costInf hw_inf hxw_tend
  exact ⟨u, T, hT_pos, ⟨hu_inf_adm, hu_tend, hcost_inf_eq⟩, hu_fin_opt, hxT, hxne,
    fun t ht ↦ extendControlByZero_of_gt ht u₀⟩

/-- Lifts finite-horizon two-branch bang-off-bang structure (`IsTwoBranchSwitchControl`) to the
infinite-horizon optimal control of a controllable 2D anti-Hurwitz system (handling `x₀ = 0`
separately). -/
theorem exists_twoBranchSwitch_isOptimalInf_of_finite
    {A : Matrix (Fin 2) (Fin 2) ℝ} {B : Matrix (Fin 2) (Fin 1) ℝ}
    (hctrl : Matrix.IsControllable A B) (hanti : (-A).IsHurwitzStable)
    (hfin : ∀ {T : ℝ}, 0 < T → ∀ {x₀ : EuclideanSpace ℝ (Fin 2)}
      {u : ℝ → EuclideanSpace ℝ (Fin 1)}, IsOptimalFinite A B T x₀ u →
        ∃ v : ℝ → EuclideanSpace ℝ (Fin 1), IsTwoBranchSwitchControl v ∧
          u =ᵐ[volume.restrict (Icc 0 T)] v ∧ ∀ t : ℝ, T < t → v t = 0)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ attainableSetInf A B) :
    ∃ v : ℝ → EuclideanSpace ℝ (Fin 1),
      IsTwoBranchSwitchControl v ∧
      IsOptimalInf A B x₀ v ∧
      (∀ w : ℝ → EuclideanSpace ℝ (Fin 1),
        IsOptimalInf A B x₀ w → w =ᵐ[volume.restrict (Ici 0)] v) := by
  have hhyp : A.IsSpectrallyHyperbolic := isSpectrallyHyperbolic_of_antiHurwitz' hanti
  by_cases hx0 : x₀ = 0
  · subst hx0
    let v : ℝ → EuclideanSpace ℝ (Fin 1) := 0
    have hv_sw : IsTwoBranchSwitchControl v :=
      ⟨1, Or.inl rfl, Or.inl ⟨0, le_rfl, fun _ ht ↦ by ext i; simp [v, not_lt.mpr ht]⟩⟩
    have hv_zero (t : ℝ) : v t = 0 := rfl
    have hv_adm : IsAdmissibleControlInf v :=
      ⟨integrableOn_zero, fun _ _ ↦ by simp [v]⟩
    have hv_traj (t : ℝ) : stateTrajectory A B 0 v t = 0 := by
      rw [stateTrajectory_def, zero_add]; simp [v]
    have hv_tend : Tendsto (stateTrajectory A B 0 v) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun t ↦ (hv_traj t).symm
    have hcost0 : costInf v = 0 := by
      rw [costInf_def]; simp [v]
    have hv_opt : IsOptimalInf A B 0 v :=
      ⟨hv_adm, hv_tend, le_antisymm (hcost0 ▸ optCostInf_nonneg A B 0)
        (optCostInf_le_costInf hv_adm hv_tend)⟩
    exact ⟨v, hv_sw, hv_opt, fun w hw ↦
      ae_eq_of_isOptimalInf_of_isSpectrallyHyperbolic hctrl hhyp hw hv_opt⟩
  · obtain ⟨u, T, hT, hu_inf, hu_fin, _, _, hu_zero⟩ :=
      exists_firstHit_optimalInf_of_antiHurwitz hctrl hanti hx₀ hx0
    obtain ⟨v, hv_sw, huv_Icc, hv_zero⟩ := hfin hT hu_fin
    have huv_Ioi : u =ᵐ[volume.restrict (Ioi T)] v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hu_zero t ht, hv_zero t ht]
    have huv_Ici : u =ᵐ[volume.restrict (Ici 0)] v := by
      change ∀ᵐ t ∂volume.restrict (Ici 0), u t = v t
      rw [← Icc_union_Ioi_eq_Ici hT.le, ae_restrict_union_iff]
      exact ⟨huv_Icc, huv_Ioi⟩
    have hv_bdd (t : ℝ) (ht : 0 ≤ t) : ‖v t‖ ≤ 1 := by
      rcases hv_sw with ⟨ε, hε, h1 | h2 | h3⟩
      · obtain ⟨t₁, _, hv_eq⟩ := h1; rw [hv_eq t ht]; split_ifs
        · rcases hε with rfl | rfl <;> simp
        · simp
      · obtain ⟨t₁, t₂, _, _, hv_eq⟩ := h2; rw [hv_eq t ht]; split_ifs
        · rcases hε with rfl | rfl <;> simp
        · simp
      · obtain ⟨t₁, t₂, t₃, _, _, _, hv_eq⟩ := h3; rw [hv_eq t ht]; split_ifs
        · rcases hε with rfl | rfl <;> simp
        · rcases hε with rfl | rfl <;> simp
        · simp
    have hv_adm : IsAdmissibleControlInf v :=
      isAdmissibleControlInf_of_ae_eq hu_inf.1 huv_Ici hv_bdd
    have hv_tend : Tendsto (stateTrajectory A B x₀ v) atTop (𝓝 0) :=
      hu_inf.tendsto_stateTrajectory_zero.congr' (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact stateTrajectory_eq_of_ae_eq_Ici A B x₀ huv_Ici ht)
    have hv_cost : costInf v = optCostInf A B x₀ :=
      (costInf_eq_of_ae_eq_Ici huv_Ici).symm.trans hu_inf.costInf_eq
    have hv_opt : IsOptimalInf A B x₀ v := ⟨hv_adm, hv_tend, hv_cost⟩
    exact ⟨v, hv_sw, hv_opt, fun w hw ↦
      ae_eq_of_isOptimalInf_of_isSpectrallyHyperbolic hctrl hhyp hw hv_opt⟩

end FirstHitAndLift

/-! ### Proposition 7 & Theorem 7: First Hyperbolic Case on Infinite Horizon (`L1.tex:678–753`) -/

section DiagInfiniteAndGeneral

/-- **Proposition 7 (`L1.tex:703–737`, infinite horizon)**: for `0 < lam₁, lam₂` (`lam₁ ≠ lam₂`)
and `x₀ ∈ attainableSetInf (diagMat2 lam₁ lam₂) (colVec2 1 1)`, there exists an a.e.-unique
infinite-horizon optimal control `v`, and `v` has one of the three finite-switch bang-off-bang
forms `IsTwoBranchSwitchControl`. -/
theorem existsUnique_twoBranchSwitch_isOptimalInf_diag {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁)
    (h2 : 0 < lam₂) (hne : lam₁ ≠ lam₂) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ attainableSetInf (diagMat2 lam₁ lam₂) (colVec2 1 1)) :
    ∃ v : ℝ → EuclideanSpace ℝ (Fin 1),
      IsTwoBranchSwitchControl v ∧
      IsOptimalInf (diagMat2 lam₁ lam₂) (colVec2 1 1) x₀ v ∧
      (∀ w : ℝ → EuclideanSpace ℝ (Fin 1),
        IsOptimalInf (diagMat2 lam₁ lam₂) (colVec2 1 1) x₀ w →
          w =ᵐ[volume.restrict (Ici 0)] v) :=
  exists_twoBranchSwitch_isOptimalInf_of_finite
    ((isControllable_diagMat2_iff lam₁ lam₂ 1 1).mpr ⟨one_ne_zero, one_ne_zero, hne⟩)
    (neg_diagMat2_isHurwitzStable h1 h2)
    (fun {_} hT {_ _} hu ↦ exists_twoBranchSwitch_ae_of_isOptimalFinite_diag h1 h2 hne hT hu)
    hx₀

/-- **Proposition 7 for general `(b₁, b₂)` (`L1.tex:683–737`)**: for `0 < lam₁, lam₂`,
`lam₁ ≠ lam₂`, `b₁ ≠ 0`, `b₂ ≠ 0`, and `x₀ ∈ attainableSetInf (diagMat2 lam₁ lam₂) (colVec2 b₁ b₂)`,
there exists an a.e.-unique infinite-horizon optimal control `v` satisfying
`IsTwoBranchSwitchControl`. -/
theorem existsUnique_twoBranchSwitch_isOptimalInf_diag_general {lam₁ lam₂ b₁ b₂ : ℝ}
    (h1 : 0 < lam₁) (h2 : 0 < lam₂) (hne : lam₁ ≠ lam₂) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ attainableSetInf (diagMat2 lam₁ lam₂) (colVec2 b₁ b₂)) :
    ∃ v : ℝ → EuclideanSpace ℝ (Fin 1),
      IsTwoBranchSwitchControl v ∧
      IsOptimalInf (diagMat2 lam₁ lam₂) (colVec2 b₁ b₂) x₀ v ∧
      (∀ w : ℝ → EuclideanSpace ℝ (Fin 1),
        IsOptimalInf (diagMat2 lam₁ lam₂) (colVec2 b₁ b₂) x₀ w →
          w =ᵐ[volume.restrict (Ici 0)] v) := by
  let P := diagReduceMat b₁ b₂
  have hP := diagReduceMat_det_ne_zero hb₁ hb₂
  obtain ⟨hA, hB⟩ := diagReduceMat_conj_eq lam₁ lam₂ hb₁ hb₂
  have hx₀' : matCLM P x₀ ∈ attainableSetInf (diagMat2 lam₁ lam₂) (colVec2 1 1) :=
    (attainableSetInf_optCostInf_diag_reduce lam₁ lam₂ hb₁ hb₂ x₀).1.mpr hx₀
  obtain ⟨v, hv_sw, hv_opt, hv_uniq⟩ :=
    existsUnique_twoBranchSwitch_isOptimalInf_diag h1 h2 hne hx₀'
  refine ⟨v, hv_sw, ?_, fun w hw ↦ ?_⟩
  · have htr := (isOptimalInf_conj_iff (A := diagMat2 lam₁ lam₂) (B := colVec2 b₁ b₂) hP x₀ v)
    rw [hA, hB] at htr; exact htr.mp hv_opt
  · have htr := (isOptimalInf_conj_iff (A := diagMat2 lam₁ lam₂) (B := colVec2 b₁ b₂) hP x₀ w)
    rw [hA, hB] at htr; exact hv_uniq w (htr.mpr hw)

/-- **Theorem 7 for general `(b₁, b₂)` (`L1.tex:683–686, 739–744`)**: global attainable region of
`(diagMat2 lam₁ lam₂, colVec2 b₁ b₂)` (`lam₁, lam₂ > 0`, `lam₁ ≠ lam₂`, `b₁, b₂ ≠ 0`). -/
theorem mem_attainableSetInf_diag_general_iff {lam₁ lam₂ b₁ b₂ : ℝ} (h1 : 0 < lam₁)
    (h2 : 0 < lam₂) (hne : lam₁ ≠ lam₂) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    x₀ ∈ attainableSetInf (diagMat2 lam₁ lam₂) (colVec2 b₁ b₂) ↔
      |x₀.ofLp 0 / b₁| < 1 / lam₁ ∧
      min (diagBoundaryPlus lam₁ lam₂ (x₀.ofLp 0 / b₁))
          (diagBoundaryMinus lam₁ lam₂ (x₀.ofLp 0 / b₁)) < x₀.ofLp 1 / b₂ ∧
      x₀.ofLp 1 / b₂ <
        max (diagBoundaryPlus lam₁ lam₂ (x₀.ofLp 0 / b₁))
          (diagBoundaryMinus lam₁ lam₂ (x₀.ofLp 0 / b₁)) := by
  rw [← (attainableSetInf_optCostInf_diag_reduce lam₁ lam₂ hb₁ hb₂ x₀).1,
    mem_attainableSetInf_diag_iff h1 h2 hne]
  have h0 : (matCLM (diagReduceMat b₁ b₂) x₀).ofLp 0 = x₀.ofLp 0 / b₁ := by
    simp [diagReduceMat_def, matCLM_apply, Matrix.mulVec, dotProduct, div_eq_inv_mul]
  have h1' : (matCLM (diagReduceMat b₁ b₂) x₀).ofLp 1 = x₀.ofLp 1 / b₂ := by
    simp [diagReduceMat_def, matCLM_apply, Matrix.mulVec, dotProduct, div_eq_inv_mul]
  rw [h0, h1']

/-- Openness of `attainableSetInf (diagMat2 lam₁ lam₂) (colVec2 b₁ b₂)` for `lam₁, lam₂ > 0`,
`lam₁ ≠ lam₂`, `b₁, b₂ ≠ 0`. -/
theorem isOpen_attainableSetInf_diag_general {lam₁ lam₂ b₁ b₂ : ℝ} (h1 : 0 < lam₁)
    (h2 : 0 < lam₂) (hne : lam₁ ≠ lam₂) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    IsOpen (attainableSetInf (diagMat2 lam₁ lam₂) (colVec2 b₁ b₂)) := by
  have heq : attainableSetInf (diagMat2 lam₁ lam₂) (colVec2 b₁ b₂) =
      (matCLM (diagReduceMat b₁ b₂)) ⁻¹'
        attainableSetInf (diagMat2 lam₁ lam₂) (colVec2 1 1) := by
    ext x₀; exact (attainableSetInf_optCostInf_diag_reduce lam₁ lam₂ hb₁ hb₂ x₀).1.symm
  rw [heq]
  exact (isOpen_attainableSetInf_diag h1 h2 hne).preimage (matCLM (diagReduceMat b₁ b₂)).continuous

end DiagInfiniteAndGeneral

/-! ### Proposition 8 & Theorem 8: Second Hyperbolic Case on Infinite Horizon (`L1.tex:793–862`) -/

section ShearInfiniteAndGeneral

/-- **Proposition 8 (`L1.tex:818–845`, infinite horizon)**: for `0 < lam`, `b : ℝ`, and
`x₀ ∈ attainableSetInf (shearMat2 lam) (colVec2 b 1)`, there exists an a.e.-unique
infinite-horizon optimal control `v` satisfying `IsTwoBranchSwitchControl`. -/
theorem existsUnique_twoBranchSwitch_isOptimalInf_shear {lam : ℝ} (hlam : 0 < lam) (b : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ attainableSetInf (shearMat2 lam) (colVec2 b 1)) :
    ∃ v : ℝ → EuclideanSpace ℝ (Fin 1),
      IsTwoBranchSwitchControl v ∧
      IsOptimalInf (shearMat2 lam) (colVec2 b 1) x₀ v ∧
      (∀ w : ℝ → EuclideanSpace ℝ (Fin 1),
        IsOptimalInf (shearMat2 lam) (colVec2 b 1) x₀ w →
          w =ᵐ[volume.restrict (Ici 0)] v) :=
  exists_twoBranchSwitch_isOptimalInf_of_finite
    ((isControllable_shearMat2_iff lam b 1).mpr one_ne_zero)
    (neg_shearMat2_isHurwitzStable hlam)
    (fun {_} hT {_ _} hu ↦ exists_twoBranchSwitch_ae_of_isOptimalFinite_shear hlam b hT hu)
    hx₀

/-- **Proposition 8 for general `(b₁, b₂)` (`L1.tex:798–845`)**: for `0 < lam`, `b₂ ≠ 0`, and
`x₀ ∈ attainableSetInf (shearMat2 lam) (colVec2 b₁ b₂)`, there exists an a.e.-unique
infinite-horizon optimal control `v` satisfying `IsTwoBranchSwitchControl`. -/
theorem existsUnique_twoBranchSwitch_isOptimalInf_shear_general {lam b₁ b₂ : ℝ} (hlam : 0 < lam)
    (hb₂ : b₂ ≠ 0) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ attainableSetInf (shearMat2 lam) (colVec2 b₁ b₂)) :
    ∃ v : ℝ → EuclideanSpace ℝ (Fin 1),
      IsTwoBranchSwitchControl v ∧
      IsOptimalInf (shearMat2 lam) (colVec2 b₁ b₂) x₀ v ∧
      (∀ w : ℝ → EuclideanSpace ℝ (Fin 1),
        IsOptimalInf (shearMat2 lam) (colVec2 b₁ b₂) x₀ w →
          w =ᵐ[volume.restrict (Ici 0)] v) := by
  let P := shearReduceMat b₂
  have hP := shearReduceMat_det_ne_zero hb₂
  obtain ⟨hA, hB⟩ := shearReduceMat_conj_eq lam b₁ hb₂
  have hx₀' : matCLM P x₀ ∈ attainableSetInf (shearMat2 lam) (colVec2 (b₁ / b₂) 1) :=
    (attainableSetInf_optCostInf_shear_reduce lam b₁ hb₂ x₀).1.mpr hx₀
  obtain ⟨v, hv_sw, hv_opt, hv_uniq⟩ :=
    existsUnique_twoBranchSwitch_isOptimalInf_shear hlam (b₁ / b₂) hx₀'
  refine ⟨v, hv_sw, ?_, fun w hw ↦ ?_⟩
  · have htr := isOptimalInf_conj_iff (A := shearMat2 lam) (B := colVec2 b₁ b₂) hP x₀ v
    rw [hA, hB] at htr; exact htr.mp hv_opt
  · have htr := isOptimalInf_conj_iff (A := shearMat2 lam) (B := colVec2 b₁ b₂) hP x₀ w
    rw [hA, hB] at htr; exact hv_uniq w (htr.mpr hw)

/-- **Theorem 8 for general `(b₁, b₂)` (`L1.tex:798–801, 847–852`)**: global attainable region of
`(shearMat2 lam, colVec2 b₁ b₂)` (`0 < lam`, `b₂ ≠ 0`). -/
theorem mem_attainableSetInf_shear_general_iff {lam b₁ b₂ : ℝ} (hlam : 0 < lam) (hb₂ : b₂ ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    x₀ ∈ attainableSetInf (shearMat2 lam) (colVec2 b₁ b₂) ↔
      |x₀.ofLp 1 / b₂| < 1 / lam ∧
      shearBoundaryPlus lam (b₁ / b₂) (x₀.ofLp 1 / b₂) < x₀.ofLp 0 / b₂ ∧
      x₀.ofLp 0 / b₂ < shearBoundaryMinus lam (b₁ / b₂) (x₀.ofLp 1 / b₂) := by
  rw [← (attainableSetInf_optCostInf_shear_reduce lam b₁ hb₂ x₀).1,
    mem_attainableSetInf_shear_iff hlam (b₁ / b₂)]
  have h0 : (matCLM (shearReduceMat b₂) x₀).ofLp 0 = x₀.ofLp 0 / b₂ := by
    simp [shearReduceMat_def, matCLM_apply, Matrix.mulVec, dotProduct, div_eq_inv_mul]
  have h1 : (matCLM (shearReduceMat b₂) x₀).ofLp 1 = x₀.ofLp 1 / b₂ := by
    simp [shearReduceMat_def, matCLM_apply, Matrix.mulVec, dotProduct, div_eq_inv_mul]
  rw [h0, h1]

/-- Openness of `attainableSetInf (shearMat2 lam) (colVec2 b₁ b₂)` for `0 < lam`, `b₂ ≠ 0`. -/
theorem isOpen_attainableSetInf_shear_general {lam b₁ b₂ : ℝ} (hlam : 0 < lam) (hb₂ : b₂ ≠ 0) :
    IsOpen (attainableSetInf (shearMat2 lam) (colVec2 b₁ b₂)) := by
  have heq : attainableSetInf (shearMat2 lam) (colVec2 b₁ b₂) =
      (matCLM (shearReduceMat b₂)) ⁻¹'
        attainableSetInf (shearMat2 lam) (colVec2 (b₁ / b₂) 1) := by
    ext x₀; exact (attainableSetInf_optCostInf_shear_reduce lam b₁ hb₂ x₀).1.symm
  rw [heq]
  exact (isOpen_attainableSetInf_shear hlam (b₁ / b₂)).preimage
    (matCLM (shearReduceMat b₂)).continuous

end ShearInfiniteAndGeneral

/-! ### Proposition 9 and Backward Spiral Synthesis (`L1.tex:871–913`) -/

section SpiralInfiniteAndSynthesis

private theorem norm_spiralSwitching_le_one (f : ℝ → ℝ) (t : ℝ) :
    ‖if 1 ≤ |f t| then EuclideanSpace.single (0 : Fin 1) (Real.sign (f t)) else 0‖ ≤ 1 := by
  split_ifs with h
  · rw [PiLp.norm_single]
    rcases Real.sign_apply_eq (f t) with hs | hs | hs <;> simp [hs]
  · simp

private theorem norm_spiralSwitching_eq_one_of_gt {f : ℝ → ℝ} {t : ℝ} (h : 1 < |f t|) :
    ‖if 1 ≤ |f t| then EuclideanSpace.single (0 : Fin 1) (Real.sign (f t)) else 0‖ = 1 := by
  rw [ite_eq_left_of_eq_true _ _ (eq_true h.le), PiLp.norm_single]
  have hne : f t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at h; linarith
  rcases Real.sign_apply_eq_of_ne_zero (f t) hne with hs | hs <;> simp [hs]

/-- **Proposition 9 (`L1.tex:898–900`, infinite-horizon existence, uniqueness, and switching
structure)**: for `0 < α`, `β ≠ 0`, and `x₀ ∈ attainableSetInf (spiralMat2 α β) (colVec2 0 1)`,
there exist `T > 0`, `r₀ > 0`, `θ₀ ∈ [0, 2π)`, and an a.e.-unique infinite-horizon optimal control
`v` vanishing on `(T, ∞)` with `x(T; v) = 0` and
`v t = if 1 ≤ |f t| then single 0 (sign (f t)) else 0` on `[0, T]`, where
`f t = r₀ e^{-α t} sin(θ₀ - β t)`. Both `v` (a.e. on `[0, ∞)`) and its trajectory `x(t; v)`
(everywhere on `[0, ∞)`) are unique, and when `x₀ ≠ 0`, `x(t; v) ≠ 0` on `[0, T)`. -/
theorem existsUnique_spiralSwitching_isOptimalInf {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ attainableSetInf (spiralMat2 α β) (colVec2 0 1)) :
    ∃ (v : ℝ → EuclideanSpace ℝ (Fin 1)) (T r₀ θ₀ : ℝ),
      0 < T ∧ 0 < r₀ ∧ θ₀ ∈ Ico (0 : ℝ) (2 * Real.pi) ∧
      IsOptimalInf (spiralMat2 α β) (colVec2 0 1) x₀ v ∧
      stateTrajectory (spiralMat2 α β) (colVec2 0 1) x₀ v T = 0 ∧
      (x₀ ≠ 0 → ∀ t ∈ Ico (0 : ℝ) T,
        stateTrajectory (spiralMat2 α β) (colVec2 0 1) x₀ v t ≠ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        let f : ℝ := r₀ * Real.exp (-α * t) * Real.sin (θ₀ - β * t)
        v t = if 1 ≤ |f| then EuclideanSpace.single 0 (Real.sign f) else 0) ∧
      (∀ t : ℝ, T < t → v t = 0) ∧
      (∀ w : ℝ → EuclideanSpace ℝ (Fin 1),
        IsOptimalInf (spiralMat2 α β) (colVec2 0 1) x₀ w →
          w =ᵐ[volume.restrict (Ici 0)] v ∧
          ∀ t : ℝ, 0 ≤ t →
            stateTrajectory (spiralMat2 α β) (colVec2 0 1) x₀ w t =
            stateTrajectory (spiralMat2 α β) (colVec2 0 1) x₀ v t) := by
  have hctrl : Matrix.IsControllable (spiralMat2 α β) (colVec2 0 1) :=
    (isControllable_spiralMat2_iff α β 0 1).mpr ⟨hβ, by norm_num⟩
  have hanti : (-spiralMat2 α β).IsHurwitzStable := neg_spiralMat2_isHurwitzStable hα β
  have hhyp : (spiralMat2 α β).IsSpectrallyHyperbolic :=
    (isSpectrallyHyperbolic_spiralMat2_iff α β).mpr hα.ne'
  by_cases hx0 : x₀ = 0
  · subst hx0
    refine ⟨0, 1, 1 / 2, 0, zero_lt_one, by positivity, ⟨le_rfl, by positivity⟩,
      ?_, ?_, fun h0 ↦ absurd rfl h0, fun t ht ↦ ?_, fun t _ ↦ rfl, fun w hw ↦ ?_⟩
    · have h0_adm : IsAdmissibleControlInf (0 : ℝ → EuclideanSpace ℝ (Fin 1)) :=
        ⟨integrableOn_zero, fun _ _ ↦ by simp⟩
      have h0_traj (t : ℝ) : stateTrajectory (spiralMat2 α β) (colVec2 0 1) 0 0 t = 0 := by
        rw [stateTrajectory_def, zero_add]; simp
      have h0_tend : Tendsto (stateTrajectory (spiralMat2 α β) (colVec2 0 1) 0 0) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun t ↦ (h0_traj t).symm
      have h0_cost : costInf (0 : ℝ → EuclideanSpace ℝ (Fin 1)) = 0 := by
        rw [costInf_def]; simp
      exact ⟨h0_adm, h0_tend, le_antisymm (h0_cost ▸ optCostInf_nonneg _ _ 0)
        (optCostInf_le_costInf h0_adm h0_tend)⟩
    · rw [stateTrajectory_def, zero_add]; simp
    · have hexp_le : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have habs : |(1 / 2 : ℝ) * Real.exp (-α * t) * Real.sin (0 - β * t)| < 1 := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
          abs_of_pos (Real.exp_pos _)]
        calc (1 / 2 : ℝ) * Real.exp (-α * t) * |Real.sin (0 - β * t)|
            ≤ (1 / 2 : ℝ) * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity))
              (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
          _ < 1 := by norm_num
      dsimp only
      rw [ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr habs))]
      rfl
    · have hae := ae_eq_of_isOptimalInf_of_isSpectrallyHyperbolic hctrl hhyp hw
        (by
          have h0_adm : IsAdmissibleControlInf (0 : ℝ → EuclideanSpace ℝ (Fin 1)) :=
            ⟨integrableOn_zero, fun _ _ ↦ by simp⟩
          have h0_tend :
              Tendsto (stateTrajectory (spiralMat2 α β) (colVec2 0 1) 0 0) atTop (𝓝 0) :=
            tendsto_const_nhds.congr fun t ↦ by
              rw [stateTrajectory_def, zero_add]; simp
          have h0_cost : costInf (0 : ℝ → EuclideanSpace ℝ (Fin 1)) = 0 := by
            rw [costInf_def]; simp
          exact ⟨h0_adm, h0_tend, le_antisymm (h0_cost ▸ optCostInf_nonneg _ _ 0)
            (optCostInf_le_costInf h0_adm h0_tend)⟩)
      exact ⟨hae, fun t ht ↦ stateTrajectory_eq_of_ae_eq_Ici _ _ _ hae ht⟩
  · obtain ⟨u, T, hT, hu_inf, _, hxT, hxne, hu_zero⟩ :=
      exists_firstHit_optimalInf_of_antiHurwitz hctrl hanti hx₀ hx0
    obtain ⟨p₀, hp₀_max, hnormT, _⟩ :=
      (optimalInf_iff_isNormalExtremal_of_antiHurwitz_of_eq_zero_gt hctrl hanti hu_inf.1 hT
        hxT hxne hu_zero).mp hu_inf
    have hp₀ : p₀ ≠ 0 := fun h0 ↦ by simp [h0, adjointTrajectory_def] at hnormT
    obtain ⟨r₀, θ₀, hr₀, hθ₀, hf_eq⟩ := exists_polar_switchingFun_spiralMat2 α β hp₀
    let f : ℝ → ℝ := fun t ↦ r₀ * Real.exp (-α * t) * Real.sin (θ₀ - β * t)
    let v : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦
      if t ≤ T then if 1 ≤ |f t| then EuclideanSpace.single 0 (Real.sign (f t)) else 0 else 0
    have hf_lim : Tendsto f atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ ↦ r₀ * Real.exp (-α * t)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul r₀
      refine squeeze_zero_norm (fun t ↦ ?_) hexp
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr₀, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have hf_an : AnalyticOnNhd ℝ f univ := by
      let pr0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
          (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
      have hf_proj : f =
          fun t ↦ pr0 (matCLM (colVec2 0 1)ᵀ (adjointTrajectory (spiralMat2 α β) p₀ t)) :=
        funext fun t ↦ (hf_eq t).symm
      rw [hf_proj]
      exact (pr0.analyticOnNhd univ).comp
        (analyticOnNhd_adjointTrajectory_mul (spiralMat2 α β) (colVec2 0 1) p₀) (mapsTo_univ _ _)
    have hnot_one : ∃ t : ℝ, f t - 1 ≠ 0 := by
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hf_lim (1 / 2) (by norm_num)
      refine ⟨M, fun h0 ↦ ?_⟩
      have h1 := hM M le_rfl; rw [Real.dist_eq, sub_zero] at h1
      linarith [abs_lt.mp h1, sub_eq_zero.mp h0]
    have hnot_neg_one : ∃ t : ℝ, f t + 1 ≠ 0 := by
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hf_lim (1 / 2) (by norm_num)
      refine ⟨M, fun h0 ↦ ?_⟩
      have h1 := hM M le_rfl; rw [Real.dist_eq, sub_zero] at h1
      linarith [abs_lt.mp h1, add_eq_zero_iff_eq_neg.mp h0]
    have hae_ne1 : ∀ᵐ t ∂volume, f t ≠ 1 ∧ f t ≠ -1 := by
      have h1 := analyticOnNhd_ne_zero_ae (hf_an.sub analyticOnNhd_const) hnot_one
      have h2 := analyticOnNhd_ne_zero_ae (hf_an.add analyticOnNhd_const) hnot_neg_one
      filter_upwards [h1, h2] with t ht1 ht2
      have ht2' : f t + 1 ≠ 0 := ht2
      exact ⟨sub_ne_zero.mp ht1, fun heq ↦ ht2' (by linarith)⟩
    have huv_Icc : u =ᵐ[volume.restrict (Icc 0 T)] v := by
      filter_upwards [hp₀_max,
        ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hu_inf.1.2 t ht.1,
        ae_restrict_of_ae hae_ne1,
        ae_restrict_mem measurableSet_Icc] with t ht_max hut ⟨hne1, hnem1⟩ htIcc
      obtain ⟨hgt, hlt, _⟩ := (normalHamiltonian_max_iff (spiralMat2 α β) (colVec2 0 1) _ _
        hut).mp ht_max
      have hnorm_eq :
          ‖matCLM (colVec2 0 1)ᵀ (adjointTrajectory (spiralMat2 α β) p₀ t)‖ = |f t| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
          Real.sqrt_sq_eq_abs, abs_abs, hf_eq]
      rw [hnorm_eq] at hgt hlt
      dsimp only [v]; rw [ite_eq_left_of_eq_true _ _ (eq_true htIcc.2)]
      by_cases h1 : 1 ≤ |f t|
      · have hgt1 : 1 < |f t| := lt_of_le_of_ne h1 fun heq ↦ by
          rcases abs_eq zero_le_one |>.mp heq.symm with hf1 | hfm1
          · exact hne1 hf1
          · exact hnem1 hfm1
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
        have hsmul := hgt hgt1
        have hfne : f t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hgt1; linarith
        ext j; fin_cases j
        rw [hsmul, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, hf_eq]
        change |f t|⁻¹ * f t = (EuclideanSpace.single (0 : Fin 1) (Real.sign (f t))).ofLp 0
        rcases lt_or_gt_of_ne hfne with hneg | hpos
        · rw [abs_of_neg hneg, Real.sign_of_neg hneg, inv_neg, neg_mul, inv_mul_cancel₀ hfne]
          simp
        · rw [abs_of_pos hpos, Real.sign_of_pos hpos, inv_mul_cancel₀ hfne]
          simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
        exact hlt (lt_of_not_ge h1)
    have huv_Ioi : u =ᵐ[volume.restrict (Ioi T)] v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : T < t)
      rw [hu_zero t ht]; simp [v, not_le.mpr ht]
    have huv_Ici : u =ᵐ[volume.restrict (Ici 0)] v := by
      change ∀ᵐ t ∂volume.restrict (Ici 0), u t = v t
      rw [← Icc_union_Ioi_eq_Ici hT.le, ae_restrict_union_iff]
      exact ⟨huv_Icc, huv_Ioi⟩
    have hv_bdd (t : ℝ) (_ : 0 ≤ t) : ‖v t‖ ≤ 1 := by
      dsimp only [v]
      by_cases ht : t ≤ T
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
        exact norm_spiralSwitching_le_one f t
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
        simp
    have hv_adm : IsAdmissibleControlInf v :=
      isAdmissibleControlInf_of_ae_eq hu_inf.1 huv_Ici hv_bdd
    have hv_traj (t : ℝ) (ht : 0 ≤ t) :
        stateTrajectory (spiralMat2 α β) (colVec2 0 1) x₀ v t =
          stateTrajectory (spiralMat2 α β) (colVec2 0 1) x₀ u t :=
      (stateTrajectory_eq_of_ae_eq_Ici _ _ _ huv_Ici ht).symm
    have hv_tend : Tendsto (stateTrajectory (spiralMat2 α β) (colVec2 0 1) x₀ v) atTop (𝓝 0) :=
      hu_inf.tendsto_stateTrajectory_zero.congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hv_traj t ht).symm)
    have hv_opt : IsOptimalInf (spiralMat2 α β) (colVec2 0 1) x₀ v :=
      ⟨hv_adm, hv_tend, (costInf_eq_of_ae_eq_Ici huv_Ici).symm.trans hu_inf.costInf_eq⟩
    refine ⟨v, T, r₀, θ₀, hT, hr₀, hθ₀, hv_opt, (hv_traj T hT.le).trans hxT,
      fun _ t ht ↦ by rw [hv_traj t ht.1]; exact hxne t ht,
      fun t ht ↦ by dsimp only [v]; rw [ite_eq_left_of_eq_true _ _ (eq_true ht.2)],
      fun t ht ↦ by simp [v, not_le.mpr ht], fun w hw ↦ ?_⟩
    have hae := ae_eq_of_isOptimalInf_of_isSpectrallyHyperbolic hctrl hhyp hw hv_opt
    exact ⟨hae, fun t ht ↦ stateTrajectory_eq_of_ae_eq_Ici _ _ _ hae ht⟩

/-- **Proposition 9 for general `(b₁, b₂)` (`L1.tex:876–900`)**: for `0 < α`, `β ≠ 0`,
`b₁ ^ 2 + b₂ ^ 2 ≠ 0`, and `x₀ ∈ attainableSetInf (spiralMat2 α β) (colVec2 b₁ b₂)`, there exist
`T > 0`, `r₀ > 0`, `θ₀ ∈ [0, 2π)`, and an a.e.-unique infinite-horizon optimal control `v`
with the damped sinusoidal switching structure of Proposition 9. -/
theorem existsUnique_spiralSwitching_isOptimalInf_general {α β b₁ b₂ : ℝ} (hα : 0 < α)
    (hβ : β ≠ 0) (hb : b₁ ^ 2 + b₂ ^ 2 ≠ 0) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ attainableSetInf (spiralMat2 α β) (colVec2 b₁ b₂)) :
    ∃ (v : ℝ → EuclideanSpace ℝ (Fin 1)) (T r₀ θ₀ : ℝ),
      0 < T ∧ 0 < r₀ ∧ θ₀ ∈ Ico (0 : ℝ) (2 * Real.pi) ∧
      IsOptimalInf (spiralMat2 α β) (colVec2 b₁ b₂) x₀ v ∧
      stateTrajectory (spiralMat2 α β) (colVec2 b₁ b₂) x₀ v T = 0 ∧
      (x₀ ≠ 0 → ∀ t ∈ Ico (0 : ℝ) T,
        stateTrajectory (spiralMat2 α β) (colVec2 b₁ b₂) x₀ v t ≠ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        let f : ℝ := r₀ * Real.exp (-α * t) * Real.sin (θ₀ - β * t)
        v t = if 1 ≤ |f| then EuclideanSpace.single 0 (Real.sign f) else 0) ∧
      (∀ t : ℝ, T < t → v t = 0) ∧
      (∀ w : ℝ → EuclideanSpace ℝ (Fin 1),
        IsOptimalInf (spiralMat2 α β) (colVec2 b₁ b₂) x₀ w →
          w =ᵐ[volume.restrict (Ici 0)] v ∧
          ∀ t : ℝ, 0 ≤ t →
            stateTrajectory (spiralMat2 α β) (colVec2 b₁ b₂) x₀ w t =
            stateTrajectory (spiralMat2 α β) (colVec2 b₁ b₂) x₀ v t) := by
  let P := spiralReduceMat b₁ b₂
  have hP := spiralReduceMat_det_ne_zero hb
  have hinj := matCLM_inv_injective hP
  obtain ⟨hA, hB⟩ := spiralReduceMat_conj_eq α β hb
  have hx₀' : matCLM P x₀ ∈ attainableSetInf (spiralMat2 α β) (colVec2 0 1) :=
    (attainableSetInf_optCostInf_spiral_reduce α β hb x₀).1.mpr hx₀
  obtain ⟨v, T, r₀, θ₀, hT, hr₀, hθ₀, hv_opt, hv_T, hv_ne, hv_form, hv_zero, hv_uniq⟩ :=
    existsUnique_spiralSwitching_isOptimalInf hα hβ hx₀'
  have hv_opt_orig : IsOptimalInf (spiralMat2 α β) (colVec2 b₁ b₂) x₀ v := by
    have htr := isOptimalInf_conj_iff (A := spiralMat2 α β) (B := colVec2 b₁ b₂) hP x₀ v
    rw [hA, hB] at htr; exact htr.mp hv_opt
  have hv_T_orig : stateTrajectory (spiralMat2 α β) (colVec2 b₁ b₂) x₀ v T = 0 := by
    refine hinj ?_
    have hc := stateTrajectory_conj (A := spiralMat2 α β) (B := colVec2 b₁ b₂) hP x₀ v hT.le
      (isAdmissibleControl_of_inf hv_opt.1)
    rw [hA, hB] at hc; rw [← hc, hv_T, map_zero]
  refine ⟨v, T, r₀, θ₀, hT, hr₀, hθ₀, hv_opt_orig, hv_T_orig, ?_, hv_form, hv_zero, ?_⟩
  · intro hx0 t ht hzt
    have hx0' : matCLM P x₀ ≠ 0 := fun h0 ↦ hx0 (hinj (h0.trans (map_zero _).symm))
    apply hv_ne hx0' t ht
    have hc := stateTrajectory_conj (A := spiralMat2 α β) (B := colVec2 b₁ b₂) hP x₀ v ht.1
      (isAdmissibleControl_of_inf hv_opt.1)
    rw [hA, hB] at hc; rw [hc, hzt, map_zero]
  · intro w hw
    have hw' : IsOptimalInf (spiralMat2 α β) (colVec2 0 1) (matCLM P x₀) w := by
      have htr := isOptimalInf_conj_iff (A := spiralMat2 α β) (B := colVec2 b₁ b₂) hP x₀ w
      rw [hA, hB] at htr; exact htr.mpr hw
    obtain ⟨hae, _⟩ := hv_uniq w hw'
    exact ⟨hae, fun t ht ↦ stateTrajectory_eq_of_ae_eq_Ici _ _ _ hae ht⟩

/-- Global attainable region of `(spiralMat2 α β, colVec2 b₁ b₂)` (`0 < α`, `β ≠ 0`,
`b₁ ^ 2 + b₂ ^ 2 ≠ 0`) via the commuting spiral reduction (`L1.tex:876–879, 896`). -/
theorem mem_attainableSetInf_spiral_general_iff {α β b₁ b₂ : ℝ} (hα : 0 < α) (hβ : β ≠ 0)
    (hb : b₁ ^ 2 + b₂ ^ 2 ≠ 0) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    x₀ ∈ attainableSetInf (spiralMat2 α β) (colVec2 b₁ b₂) ↔
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        (Complex.exp (-(θ : ℂ) * Complex.I) *
          toComplex2 (matCLM (spiralReduceMat b₁ b₂) x₀)).re < spiralSupport α β θ := by
  rw [← (attainableSetInf_optCostInf_spiral_reduce α β hb x₀).1,
    mem_attainableSetInf_spiral_iff hα hβ]

/-- Openness of `attainableSetInf (spiralMat2 α β) (colVec2 b₁ b₂)` for `0 < α`, `β ≠ 0`,
`b₁ ^ 2 + b₂ ^ 2 ≠ 0`. -/
theorem isOpen_attainableSetInf_spiral_general {α β b₁ b₂ : ℝ} (hα : 0 < α) (hβ : β ≠ 0)
    (hb : b₁ ^ 2 + b₂ ^ 2 ≠ 0) :
    IsOpen (attainableSetInf (spiralMat2 α β) (colVec2 b₁ b₂)) := by
  have heq : attainableSetInf (spiralMat2 α β) (colVec2 b₁ b₂) =
      (matCLM (spiralReduceMat b₁ b₂)) ⁻¹'
        attainableSetInf (spiralMat2 α β) (colVec2 0 1) := by
    ext x₀; exact (attainableSetInf_optCostInf_spiral_reduce α β hb x₀).1.symm
  rw [heq]
  exact (isOpen_attainableSetInf_spiral hα hβ).preimage (matCLM (spiralReduceMat b₁ b₂)).continuous

/-- Time-shift invariance of the spiral switching function family (`L1.tex:903–904`):
if `f(t) = r₀ e^{-α t} sin(θ₀ - β t)` (`r₀ > 0`, `θ₀ ∈ [0, 2π)`), then `t ↦ f(t + s)` also belongs
to this family for every `s ∈ ℝ`. -/
theorem spiralSwitching_shift_invariant (α β : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (θ₀ : ℝ) (s : ℝ) :
    ∃ r₁ θ₁ : ℝ, 0 < r₁ ∧ θ₁ ∈ Ico (0 : ℝ) (2 * Real.pi) ∧
      ∀ t : ℝ,
        r₀ * Real.exp (-α * (t + s)) * Real.sin (θ₀ - β * (t + s)) =
          r₁ * Real.exp (-α * t) * Real.sin (θ₁ - β * t) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let θ_raw : ℝ := θ₀ - β * s
  let k : ℤ := Int.floor (θ_raw / (2 * Real.pi))
  let θ₁ : ℝ := θ_raw - (k : ℝ) * (2 * Real.pi)
  refine ⟨r₀ * Real.exp (-α * s), θ₁, mul_pos hr₀ (Real.exp_pos _), ?_, fun t ↦ ?_⟩
  · dsimp only [θ₁]
    exact ⟨sub_nonneg.mpr ((le_div_iff₀ h2pi_pos).mp (Int.floor_le _)),
      by linarith [(div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ_raw / (2 * Real.pi)))]⟩
  · have hexp : Real.exp (-α * (t + s)) = Real.exp (-α * s) * Real.exp (-α * t) := by
      rw [← Real.exp_add]; ring_nf
    have hsin : Real.sin (θ₀ - β * (t + s)) = Real.sin (θ₁ - β * t) := by
      have ha : θ₀ - β * (t + s) = (θ₁ - β * t) + (k : ℤ) * (2 * Real.pi) := by
        dsimp only [θ₁, θ_raw]; ring
      rw [ha, Real.sin_add_int_mul_two_pi]
    rw [hexp, hsin]; ring

/-- **Backward synthesis for Proposition 9 (`L1.tex:905–913`)**: for any `α > 0`, `β, r₀, θ₀ : ℝ`,
`T > 0`, and any tail-threshold time `s_f` satisfying `∀ t ≥ s_f, |f(t)| ≤ 1` (for
`f(t) = r₀ e^{-α t} sin(θ₀ - β t)`), the shifted feedback `u(t) = sign(f(t + s_f - T))` if
`|f(t + s_f - T)| > 1` else `0` steers `x₀ = -∫₀^T e^{-τ A} B u(τ) dτ` to `0` at time `T` and is
infinite-horizon optimal for `x₀`. -/
theorem spiralSwitching_backward_isOptimalInf {α β : ℝ} (hα : 0 < α)
    {r₀ : ℝ} (θ₀ s_f : ℝ) {T : ℝ} (hT : 0 < T)
    (h_tail : ∀ t : ℝ, s_f ≤ t → |r₀ * Real.exp (-α * t) * Real.sin (θ₀ - β * t)| ≤ 1) :
    let f : ℝ → ℝ := fun t ↦ r₀ * Real.exp (-α * t) * Real.sin (θ₀ - β * t)
    let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦
      if 1 < |f (t + s_f - T)| then EuclideanSpace.single 0 (Real.sign (f (t + s_f - T))) else 0
    let x₀ : EuclideanSpace ℝ (Fin 2) :=
      -∫ τ in (0 : ℝ)..T, matCLM (NormedSpace.exp ((-τ) • spiralMat2 α β) * colVec2 0 1) (u τ)
    IsAdmissibleControlInf u ∧
      stateTrajectory (spiralMat2 α β) (colVec2 0 1) x₀ u T = 0 ∧
      (∀ t : ℝ, T ≤ t → u t = 0) ∧
      IsOptimalInf (spiralMat2 α β) (colVec2 0 1) x₀ u := by
  intro f u x₀
  have hanti : (-spiralMat2 α β).IsHurwitzStable := neg_spiralMat2_isHurwitzStable hα β
  have hu_zero : ∀ t : ℝ, T ≤ t → u t = 0 := fun t ht ↦ by
    have hge : s_f ≤ t + s_f - T := by linarith
    dsimp only [u]; rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr (h_tail _ hge)))]
  have hu_aestrong : AEStronglyMeasurable u volume := by
    let uScalar : ℝ → ℝ := fun t ↦
      if 1 < |f (t + s_f - T)| then Real.sign (f (t + s_f - T)) else 0
    have hf_shift_meas : Measurable fun t : ℝ ↦ f (t + s_f - T) := by
      have hcont : Continuous fun t : ℝ ↦ f (t + s_f - T) := by dsimp only [f]; fun_prop
      exact hcont.measurable
    have hcond : MeasurableSet {t : ℝ | 1 < |f (t + s_f - T)|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hf_shift_meas)
    have hpos : MeasurableSet {t : ℝ | 0 < f (t + s_f - T)} :=
      measurableSet_lt measurable_const hf_shift_meas
    have hneg : MeasurableSet {t : ℝ | f (t + s_f - T) < 0} :=
      measurableSet_lt hf_shift_meas measurable_const
    have hsign : Measurable fun t : ℝ ↦ Real.sign (f (t + s_f - T)) := by
      have heq : (fun t : ℝ ↦ Real.sign (f (t + s_f - T))) =
          fun t ↦ if 0 < f (t + s_f - T) then (1 : ℝ)
            else if f (t + s_f - T) < 0 then -1 else 0 := by
        ext t; rcases lt_trichotomy (f (t + s_f - T)) 0 with hlt | heq | hgt
        · simp [Real.sign_of_neg hlt, hlt, hlt.not_gt]
        · simp [heq]
        · simp [Real.sign_of_pos hgt, hgt]
      rw [heq]
      exact Measurable.ite hpos measurable_const
        (Measurable.ite hneg measurable_const measurable_const)
    have huScalar_meas : Measurable uScalar := Measurable.ite hcond hsign measurable_const
    have hu_eq : u = fun t ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ : Fin 1 ↦ uScalar t) := by
      ext t j; fin_cases j; dsimp only [u, uScalar]; split_ifs <;> simp
    rw [hu_eq]
    exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp_aestronglyMeasurable
      (measurable_pi_iff.mpr fun _ ↦ huScalar_meas).aestronglyMeasurable
  have hu_bdd (t : ℝ) : ‖u t‖ ≤ 1 := by
    dsimp only [u]; split_ifs
    · rw [PiLp.norm_single]
      rcases Real.sign_apply_eq (f (t + s_f - T)) with hs | hs | hs <;> simp [hs]
    · simp
  have hu_admT : IsAdmissibleControl T u :=
    ⟨hu_aestrong.restrict, fun t _ ↦ hu_bdd t⟩
  have hu_inf_adm : IsAdmissibleControlInf u := by
    refine ⟨?_, fun t _ ↦ hu_bdd t⟩
    rw [← Icc_union_Ioi_eq_Ici hT.le]
    refine IntegrableOn.union (integrableOn_Icc_of_isAdmissibleControl hu_admT) ?_
    exact (integrableOn_zero (μ := volume) (s := Ioi T)).congr_fun
      (fun t ht ↦ (hu_zero t ht.le).symm) measurableSet_Ioi
  have hxT : stateTrajectory (spiralMat2 α β) (colVec2 0 1) x₀ u T = 0 :=
    (stateTrajectory_eq_zero_iff (spiralMat2 α β) (colVec2 0 1) x₀ u T).mpr rfl
  have hx_zero_ge (t : ℝ) (ht : T ≤ t) :
      stateTrajectory (spiralMat2 α β) (colVec2 0 1) x₀ u t = 0 := by
    have hzero_Ioc : ∀ᵐ τ ∂volume.restrict (Ioc T t), u τ = 0 :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ hu_zero τ hτ.1.le
    rw [stateTrajectory_eq_exp_sub_of_ae_zero (spiralMat2 α β) (colVec2 0 1) x₀ hT.le ht
      (isAdmissibleControl_of_inf hu_inf_adm) hzero_Ioc, hxT, map_zero]
  have hx_tend : Tendsto (stateTrajectory (spiralMat2 α β) (colVec2 0 1) x₀ u) atTop (𝓝 0) :=
    tendsto_atTop_of_eventually_const (i₀ := T) hx_zero_ge
  let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r₀ * Real.cos θ₀, r₀ * Real.sin θ₀]
  let p₀ : EuclideanSpace ℝ (Fin 2) := adjointTrajectory (spiralMat2 α β) q₀ (s_f - T)
  have hadj_shift (a b : ℝ) :
      adjointTrajectory (spiralMat2 α β) (adjointTrajectory (spiralMat2 α β) q₀ a) b =
        adjointTrajectory (spiralMat2 α β) q₀ (a + b) := by
    simp only [adjointTrajectory_def]
    rw [add_comm a b, neg_add, ← matCLM_exp_add]
  have hsw_val (t : ℝ) :
      (matCLM (colVec2 0 1)ᵀ (adjointTrajectory (spiralMat2 α β) p₀ t)).ofLp 0 =
        f (t + s_f - T) := by
    dsimp only [p₀]
    rw [hadj_shift, switchingFun_spiralMat2]
    have hq0 : q₀.ofLp 0 = r₀ * Real.cos θ₀ := rfl
    have hq1 : q₀.ofLp 1 = r₀ * Real.sin θ₀ := rfl
    rw [hq0, hq1, show s_f - T + t = t + s_f - T by ring]
    dsimp only [f]
    rw [Real.sin_sub]; ring
  have hmax (t : ℝ) (v : EuclideanSpace ℝ (Fin 1)) (hv : ‖v‖ ≤ 1) :
      inner ℝ (matCLM (colVec2 0 1)ᵀ (adjointTrajectory (spiralMat2 α β) p₀ t)) v - ‖v‖ ≤
        inner ℝ (matCLM (colVec2 0 1)ᵀ (adjointTrajectory (spiralMat2 α β) p₀ t)) (u t) -
          ‖u t‖ := by
    have hv_abs : |v.ofLp 0| ≤ 1 := by
      rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
        Real.sqrt_sq_eq_abs, abs_abs] at hv
    have hv_norm : ‖v‖ = |v.ofLp 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
        Real.sqrt_sq_eq_abs, abs_abs]
    have h_inner (w : EuclideanSpace ℝ (Fin 1)) :
        inner ℝ (matCLM (colVec2 0 1)ᵀ (adjointTrajectory (spiralMat2 α β) p₀ t)) w =
          f (t + s_f - T) * w.ofLp 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, star_trivial,
        hsw_val]; ring
    rw [h_inner v, h_inner (u t), hv_norm]
    have hgv : f (t + s_f - T) * v.ofLp 0 ≤ |f (t + s_f - T)| * |v.ofLp 0| := by
      rw [← abs_mul]; exact le_abs_self _
    dsimp only [u]; split_ifs with hgt
    · have hne : f (t + s_f - T) ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hgt; linarith
      have hu_norm : ‖EuclideanSpace.single (0 : Fin 1) (Real.sign (f (t + s_f - T)))‖ = 1 := by
        rw [PiLp.norm_single]
        rcases Real.sign_apply_eq_of_ne_zero (f (t + s_f - T)) hne with hs | hs <;> simp [hs]
      have hgu : f (t + s_f - T) *
          (EuclideanSpace.single (0 : Fin 1) (Real.sign (f (t + s_f - T)))).ofLp 0 =
          |f (t + s_f - T)| := by
        simp only [PiLp.single_apply, Fin.isValue, ↓reduceIte]
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
        · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; ring
      rw [hu_norm, hgu]
      nlinarith
    · simp only [PiLp.zero_apply, mul_zero, norm_zero, sub_self]
      have hle : |f (t + s_f - T)| ≤ 1 := not_lt.mp hgt
      nlinarith [abs_nonneg (v.ofLp 0)]
  have hu_opt : IsOptimalInf (spiralMat2 α β) (colVec2 0 1) x₀ u := by
    refine ⟨hu_inf_adm, hx_tend, le_antisymm ?_ (optCostInf_le_costInf hu_inf_adm hx_tend)⟩
    refine le_csInf ⟨costInf u, u, ⟨hu_inf_adm, hx_tend⟩, rfl⟩ ?_
    rintro _ ⟨w, ⟨hw, hxw⟩, rfl⟩
    obtain ⟨hI_u, heq_u⟩ := integral_Ici_inner_adjoint_mul_eq (colVec2 0 1) hanti p₀ hu_inf_adm
      hx_tend
    obtain ⟨hI_w, heq_w⟩ := integral_Ici_inner_adjoint_mul_eq (colVec2 0 1) hanti p₀ hw hxw
    have hae_le : (fun t ↦ inner ℝ (matCLM (colVec2 0 1)ᵀ (adjointTrajectory (spiralMat2 α β) p₀ t))
          (w t) - ‖w t‖) ≤ᵐ[volume.restrict (Ici 0)]
        fun t ↦ inner ℝ (matCLM (colVec2 0 1)ᵀ (adjointTrajectory (spiralMat2 α β) p₀ t))
          (u t) - ‖u t‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact hmax t (w t) (hw.2 t ht)
    have hint_le := integral_mono_ae (hI_w.sub hw.1.norm) (hI_u.sub hu_inf_adm.1.norm) hae_le
    simp only [Pi.sub_apply] at hint_le
    rw [integral_sub hI_w hw.1.norm, integral_sub hI_u hu_inf_adm.1.norm, heq_w, heq_u] at hint_le
    change inner ℝ p₀ (-x₀) - costInf w ≤ inner ℝ p₀ (-x₀) - costInf u at hint_le
    linarith
  exact ⟨hu_inf_adm, hxT, hu_zero, hu_opt⟩

/-- **Earliest tail threshold strictness (`L1.tex:904–913`)**: taking `s_f` to be the infimum of
`{s : ℝ | ∀ t ≥ s, |f(t)| ≤ 1}` yields `|f(s_f)| = 1`, `∀ t ≥ s_f, |f(t)| ≤ 1`, AND guarantees
strictly positive reaching time `T > 0` with `x₀ ≠ 0` and `x(t; u) ≠ 0` on `[0, T)`. -/
theorem spiralSwitching_earliestThreshold_strict {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (θ₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    let f : ℝ → ℝ := fun t ↦ r₀ * Real.exp (-α * t) * Real.sin (θ₀ - β * t)
    let s_f : ℝ := sInf {s : ℝ | ∀ t : ℝ, s ≤ t → |f t| ≤ 1}
    let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦
      if 1 < |f (t + s_f - T)| then EuclideanSpace.single 0 (Real.sign (f (t + s_f - T))) else 0
    let x₀ : EuclideanSpace ℝ (Fin 2) :=
      -∫ τ in (0 : ℝ)..T, matCLM (NormedSpace.exp ((-τ) • spiralMat2 α β) * colVec2 0 1) (u τ)
    |f s_f| = 1 ∧
      (∀ t : ℝ, s_f ≤ t → |f t| ≤ 1) ∧
      x₀ ≠ 0 ∧
      (∀ t ∈ Ico (0 : ℝ) T, stateTrajectory (spiralMat2 α β) (colVec2 0 1) x₀ u t ≠ 0) ∧
      IsOptimalInf (spiralMat2 α β) (colVec2 0 1) x₀ u := by
  intro f s_f u x₀
  let S : Set ℝ := {s : ℝ | ∀ t : ℝ, s ≤ t → |f t| ≤ 1}
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hS_ne : S.Nonempty := by
    refine ⟨max 0 (Real.log (r₀ + 1) / α), fun t ht ↦ ?_⟩
    have ht_log : Real.log (r₀ + 1) / α ≤ t := (le_max_right _ _).trans ht
    have hexp_le : r₀ * Real.exp (-α * t) ≤ 1 := by
      have h1 : Real.log (r₀ + 1) ≤ α * t := by linarith [(div_le_iff₀ hα).mp ht_log]
      have h2 : r₀ + 1 ≤ Real.exp (α * t) := by
        simpa [Real.exp_log (by linarith : 0 < r₀ + 1)] using Real.exp_le_exp.mpr h1
      rw [show -α * t = -(α * t) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_one (Real.exp_pos _)]
      linarith
    calc |f t| = r₀ * Real.exp (-α * t) * |Real.sin (θ₀ - β * t)| := by
          dsimp only [f]; rw [abs_mul, abs_mul, abs_of_pos hr₀, abs_of_pos (Real.exp_pos _)]
      _ ≤ r₀ * Real.exp (-α * t) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ ≤ 1 := by linarith
  have exists_gt_one_lt (a : ℝ) : ∃ t : ℝ, t < a ∧ 1 < |f t| := by
    have hP : 0 < 2 * Real.pi / |β| := div_pos (by positivity) (abs_pos.mpr hβ)
    let M : ℝ := min a (-Real.log (2 / r₀) / α)
    obtain ⟨k, hk⟩ := exists_nat_gt (((θ₀ - Real.pi / 2) / β - M) / (2 * Real.pi / |β|))
    let t : ℝ := (θ₀ - Real.pi / 2) / β - (k : ℝ) * (2 * Real.pi / |β|)
    have htM : t < M := by
      have h1 := (div_lt_iff₀ hP).mp hk
      dsimp only [t]; linarith
    have ht_a : t < a := htM.trans_le (min_le_left _ _)
    have ht_log : t < -Real.log (2 / r₀) / α := htM.trans_le (min_le_right _ _)
    have hsin : |Real.sin (θ₀ - β * t)| = 1 := by
      rcases lt_or_gt_of_ne hβ with hbn | hbp
      · have harg : θ₀ - β * t = Real.pi / 2 + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
          dsimp only [t]; rw [abs_of_neg hbn]; push_cast; field_simp [hβ]; ring
        rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two, abs_one]
      · have harg : θ₀ - β * t = Real.pi / 2 + ((k : ℤ) : ℝ) * (2 * Real.pi) := by
          dsimp only [t]; rw [abs_of_pos hbp]; push_cast; field_simp [hβ]; ring
        rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two, abs_one]
    have hlog : Real.log (2 / r₀) < -α * t := by
      have := (lt_div_iff₀ hα).mp ht_log; linarith
    have hexp : 2 / r₀ < Real.exp (-α * t) := by
      simpa [Real.exp_log (by positivity : 0 < 2 / r₀)] using Real.exp_lt_exp.mpr hlog
    have hft : 1 < |f t| := by
      dsimp only [f]
      rw [abs_mul, abs_mul, abs_of_pos hr₀, abs_of_pos (Real.exp_pos _), hsin, mul_one]
      have := mul_lt_mul_of_pos_left hexp hr₀
      rw [mul_div_cancel₀ _ hr₀.ne'] at this; linarith
    exact ⟨t, ht_a, hft⟩
  have hS_bdd : BddBelow S := by
    obtain ⟨t₀, _, ht₀⟩ := exists_gt_one_lt 0
    refine ⟨t₀, fun s hs ↦ ?_⟩
    by_contra hlt; push Not at hlt
    linarith [hs t₀ hlt.le]
  have hs_tail : ∀ t : ℝ, s_f ≤ t → |f t| ≤ 1 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · by_contra hgt; push Not at hgt
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hf_cont.abs) s_f hgt
      obtain ⟨s, hsS, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne (show s_f < s_f + δ / 2 by linarith)
      have hmem : s_f + δ / 2 ∈ Metric.ball s_f δ := by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith
      exact absurd (hball hmem) (not_lt.mpr (hsS _ hs_lt.le))
    · obtain ⟨s, hsS, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt
      exact hsS t hs_lt.le
  have hs_eq : |f s_f| = 1 := by
    refine le_antisymm (hs_tail s_f le_rfl) ?_
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hf_cont.abs continuous_const) s_f hlt
    have hs_sub : s_f - δ / 2 ∈ S := by
      intro t ht
      by_cases htl : t < s_f
      · exact (hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr htl)]; linarith)).le
      · exact hs_tail t (not_lt.mp htl)
    linarith [csInf_le hS_bdd hs_sub]
  obtain ⟨hu_inf_adm, hxT, _, hu_opt⟩ :=
    spiralSwitching_backward_isOptimalInf hα θ₀ s_f hT hs_tail
  have hxne : ∀ t ∈ Ico (0 : ℝ) T,
      stateTrajectory (spiralMat2 α β) (colVec2 0 1) x₀ u t ≠ 0 := by
    intro t₀ ht₀ hzero
    have ha : t₀ + s_f - T < s_f := by linarith [ht₀.2]
    have hnotS : t₀ + s_f - T ∉ S := fun hmem ↦ ha.not_ge (csInf_le hS_bdd hmem)
    dsimp only [S] at hnotS
    change ¬ (∀ t : ℝ, t₀ + s_f - T ≤ t → |f t| ≤ 1) at hnotS
    push Not at hnotS
    obtain ⟨s₁, hs₁_ge, hs₁_gt⟩ := hnotS
    have hs₁_lt : s₁ < s_f := by
      by_contra hge; push Not at hge; linarith [hs_tail s₁ hge]
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hf_cont.abs) s₁ hs₁_gt
    let c : ℝ := max (t₀ + s_f - T) (s₁ - δ / 2)
    let d : ℝ := min s_f (s₁ + δ / 2)
    have hcd : c < d := by
      dsimp only [c, d]
      refine max_lt (lt_min ha (by linarith)) (lt_min (by linarith) (by linarith))
    have hsub_u : ∀ τ ∈ Ioo (c + T - s_f) (d + T - s_f), ‖u τ‖ = 1 := fun τ hτ ↦ by
      have hsh : τ + s_f - T ∈ Metric.ball s₁ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hc1 : s₁ - δ / 2 ≤ c := le_max_right _ _
        have hd1 : d ≤ s₁ + δ / 2 := min_le_right _ _
        exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hgt : 1 < |f (τ + s_f - T)| := hball hsh
      have hne : f (τ + s_f - T) ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hgt; linarith
      dsimp only [u]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hgt), PiLp.norm_single]
      rcases Real.sign_apply_eq_of_ne_zero (f (τ + s_f - T)) hne with hs | hs <;> simp [hs]
    have h_pos_int : 0 < ∫ τ in Ioc t₀ T, ‖u τ‖ := by
      have ha1 : t₀ ≤ c + T - s_f := by
        have hc0 : t₀ + s_f - T ≤ c := le_max_left _ _
        linarith
      have hb1 : d + T - s_f ≤ T := by
        have hd0 : d ≤ s_f := min_le_left _ _
        linarith
      have hsub_set : Ioc (c + T - s_f) (d + T - s_f) ⊆ Ioc t₀ T :=
        Ioc_subset_Ioc ha1 hb1
      have hpos1 : (0 : ℝ) < (d + T - s_f) - (c + T - s_f) := by linarith
      have hint_sub : (∫ τ in Ioc (c + T - s_f) (d + T - s_f), ‖u τ‖) =
          (d + T - s_f) - (c + T - s_f) := by
        have h1 : (∫ τ in Ioc (c + T - s_f) (d + T - s_f), ‖u τ‖) =
            ∫ _ in Ioc (c + T - s_f) (d + T - s_f), (1 : ℝ) := by
          rw [MeasureTheory.integral_Ioc_eq_integral_Ioo,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ hsub_u τ hτ
        rw [h1, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith), mul_one]
      have hle_int := setIntegral_mono_set
        (IntegrableOn.mono_set hu_inf_adm.1.norm
          (fun _ (h : _ ∈ Ioc t₀ T) ↦ ht₀.1.trans h.1.le))
        (ae_of_all _ fun _ ↦ norm_nonneg _) (Eventually.of_forall hsub_set)
      linarith
    let u' : ℝ → EuclideanSpace ℝ (Fin 1) := extendControlByZero t₀ u
    have hu'_adm : IsAdmissibleControlInf u' :=
      isAdmissibleControlInf_extendControlByZero (isAdmissibleControl_of_inf hu_inf_adm)
    have hu'_tend : Tendsto (stateTrajectory (spiralMat2 α β) (colVec2 0 1) x₀ u') atTop (𝓝 0) :=
      tendsto_atTop_of_eventually_const (i₀ := t₀) fun t ht ↦
        stateTrajectory_extendControlByZero_eq_zero (spiralMat2 α β) (colVec2 0 1) x₀
          ht₀.1 ht (isAdmissibleControl_of_inf hu_inf_adm) hzero
    have hu'_cost : costInf u' = ∫ τ in Ioc 0 t₀, ‖u τ‖ := by
      rw [costInf_extendControlByZero ht₀.1, costFinite_def, intervalIntegral.integral_of_le ht₀.1]
    have hu_cost_ge : (∫ τ in Ioc 0 t₀, ‖u τ‖) + (∫ τ in Ioc t₀ T, ‖u τ‖) ≤ costInf u := by
      have hun' : IntegrableOn (fun τ ↦ ‖u τ‖) (Ioc 0 T) :=
        IntegrableOn.mono_set hu_inf_adm.1.norm fun _ h ↦ h.1.le
      have hdisj : Disjoint (Ioc (0 : ℝ) t₀) (Ioc t₀ T) := Ioc_disjoint_Ioc_of_le le_rfl
      have hunion : Ioc (0 : ℝ) t₀ ∪ Ioc t₀ T = Ioc 0 T := Ioc_union_Ioc_eq_Ioc ht₀.1 ht₀.2.le
      rw [← setIntegral_union hdisj measurableSet_Ioc
        (hun'.mono_set (Ioc_subset_Ioc_right ht₀.2.le))
        (hun'.mono_set (Ioc_subset_Ioc_left ht₀.1)), hunion, costInf_def]
      exact setIntegral_mono_set hu_inf_adm.1.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ h ↦ h.1.le)
    have hopt_le := hu_opt.costInf_eq ▸ optCostInf_le_costInf hu'_adm hu'_tend
    linarith
  exact ⟨hs_eq, hs_tail,
    (stateTrajectory_zero (spiralMat2 α β) (colVec2 0 1) x₀ u).symm ▸ hxne 0 ⟨le_rfl, hT⟩,
    hxne, hu_opt⟩

end SpiralInfiniteAndSynthesis

/-! ### Unified 2D Anti-Hurwitz Classification (`L1.tex:658–677`) -/

section Unified2D

/-- **Unified 2D anti-Hurwitz infinite-horizon theorem (`L1.tex:658–677`)**: for every
controllable 2D system `(A, B)` with single scalar input (`m = 1`) and `(-A).IsHurwitzStable`,
`attainableSetInf A B` is open, `A` is similar over `ℝ` to a controllable `diagMat2` (`λ₁ ≠ λ₂`),
`shearMat2`, or `spiralMat2` normal form with positive real-part eigenvalues, and every
`x₀ ∈ attainableSetInf A B` admits an a.e.-unique infinite-horizon optimal control `v` vanishing in
finite time with either `IsTwoBranchSwitchControl v` or the damped sinusoidal switching structure of
Proposition 9. -/
theorem existsUnique_optimalInf_of_neg_isHurwitzStable_fin_two
    {A : Matrix (Fin 2) (Fin 2) ℝ} {B : Matrix (Fin 2) (Fin 1) ℝ}
    (hctrl : Matrix.IsControllable A B) (hanti : (-A).IsHurwitzStable) :
    IsOpen (attainableSetInf A B) ∧
    (∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.det ≠ 0 ∧
      ((∃ lam₁ lam₂ : ℝ, 0 < lam₁ ∧ 0 < lam₂ ∧ lam₁ ≠ lam₂ ∧
          Q⁻¹ * A * Q = diagMat2 lam₁ lam₂) ∨
       (∃ lam : ℝ, 0 < lam ∧ Q⁻¹ * A * Q = shearMat2 lam) ∨
       (∃ α β : ℝ, 0 < α ∧ β ≠ 0 ∧ Q⁻¹ * A * Q = spiralMat2 α β))) ∧
    ∀ x₀ ∈ attainableSetInf A B, ∃ v : ℝ → EuclideanSpace ℝ (Fin 1),
      IsOptimalInf A B x₀ v ∧
      (∀ w : ℝ → EuclideanSpace ℝ (Fin 1),
        IsOptimalInf A B x₀ w → w =ᵐ[volume.restrict (Ici 0)] v) ∧
      (IsTwoBranchSwitchControl v ∨
        ∃ α β T r₀ θ₀ : ℝ, 0 < α ∧ β ≠ 0 ∧ 0 < T ∧ 0 < r₀ ∧
          θ₀ ∈ Ico (0 : ℝ) (2 * Real.pi) ∧
          (∀ t ∈ Icc (0 : ℝ) T,
            let f : ℝ := r₀ * Real.exp (-α * t) * Real.sin (θ₀ - β * t)
            v t = if 1 ≤ |f| then EuclideanSpace.single 0 (Real.sign f) else 0) ∧
          (∀ t : ℝ, T < t → v t = 0)) := by
  obtain ⟨Q, hQ, hsim⟩ := exists_similarity_fin_two_of_neg_isHurwitzStable hanti
  let B' : Matrix (Fin 2) (Fin 1) ℝ := Q⁻¹ * B
  have hB'_eq : colVec2 (B' 0 0) (B' 1 0) = B' := colVec2_of_mat B'
  have hctrl' : Matrix.IsControllable (Q⁻¹ * A * Q) B' := isControllable_conj hQ hctrl
  refine ⟨isOpen_attainableSetInf hctrl, ⟨Q, hQ, ?_⟩, fun x₀ hx₀ ↦ ?_⟩
  · rcases hsim with ⟨lam₁, lam₂, h1, h2, hA⟩ | ⟨lam, hlam, hA⟩ | ⟨α, β, hα, hβ, hA⟩
    · left
      rw [hA, ← hB'_eq, isControllable_diagMat2_iff] at hctrl'
      exact ⟨lam₁, lam₂, h1, h2, hctrl'.2.2, hA⟩
    · right; left; exact ⟨lam, hlam, hA⟩
    · right; right; exact ⟨α, β, hα, hβ, hA⟩
  · have hx₀' : matCLM Q⁻¹ x₀ ∈ attainableSetInf (Q⁻¹ * A * Q) B' :=
      (mem_attainableSetInf_conj_inv_iff hQ x₀).mpr hx₀
    rcases hsim with ⟨lam₁, lam₂, h1, h2, hA⟩ | ⟨lam, hlam, hA⟩ | ⟨α, β, hα, hβ, hA⟩
    · rw [hA, ← hB'_eq] at hctrl' hx₀'
      have hkc := (isControllable_diagMat2_iff lam₁ lam₂ (B' 0 0) (B' 1 0)).mp hctrl'
      obtain ⟨v, hv_sw, hv_opt, hv_uniq⟩ := existsUnique_twoBranchSwitch_isOptimalInf_diag_general
        h1 h2 hkc.2.2 hkc.1 hkc.2.1 hx₀'
      rw [hB'_eq, ← hA] at hv_opt hv_uniq
      refine ⟨v, (isOptimalInf_conj_inv_iff hQ x₀ v).mp hv_opt,
        fun w hw ↦ hv_uniq w ((isOptimalInf_conj_inv_iff hQ x₀ w).mpr hw), Or.inl hv_sw⟩
    · rw [hA, ← hB'_eq] at hctrl' hx₀'
      have hb₂ := (isControllable_shearMat2_iff lam (B' 0 0) (B' 1 0)).mp hctrl'
      obtain ⟨v, hv_sw, hv_opt, hv_uniq⟩ := existsUnique_twoBranchSwitch_isOptimalInf_shear_general
        hlam hb₂ hx₀'
      rw [hB'_eq, ← hA] at hv_opt hv_uniq
      refine ⟨v, (isOptimalInf_conj_inv_iff hQ x₀ v).mp hv_opt,
        fun w hw ↦ hv_uniq w ((isOptimalInf_conj_inv_iff hQ x₀ w).mpr hw), Or.inl hv_sw⟩
    · rw [hA, ← hB'_eq] at hctrl' hx₀'
      have hkc := (isControllable_spiralMat2_iff α β (B' 0 0) (B' 1 0)).mp hctrl'
      obtain ⟨v, T, r₀, θ₀, hT, hr₀, hθ₀, hv_opt, _, _, hv_form, hv_zero, hv_uniq⟩ :=
        existsUnique_spiralSwitching_isOptimalInf_general hα hkc.1 hkc.2 hx₀'
      rw [hB'_eq, ← hA] at hv_opt hv_uniq
      refine ⟨v, (isOptimalInf_conj_inv_iff hQ x₀ v).mp hv_opt,
        fun w hw ↦ (hv_uniq w ((isOptimalInf_conj_inv_iff hQ x₀ w).mpr hw)).1,
        Or.inr ⟨α, β, T, r₀, θ₀, hα, hβ, hT, hr₀, hθ₀, hv_form, hv_zero⟩⟩

end Unified2D

end Papers.arxiv_2404_07913
