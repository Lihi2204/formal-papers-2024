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

public import Papers.arxiv_2404_07913.MaximumPrinciple
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Optimization.Control.Controllability.Basic

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg

/-!
# Uniqueness of Finite-Horizon $L^1$-Optimal Controls

Formalization of Proposition 3, Lemma 1 (with its $n = m = 2$ counterexample), and Lemma 2 from
Section 2 (`\section{Finite Horizon}`, lines 195–251) of Andrei Agrachev and Bettina Kazandjian,
*Optimal Control for Linear Systems with $L^1$-norm Cost*, `arXiv:2404.07913`, under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2404.07913».HasNonUnitAdjoint`,
  `Papers.«arxiv-2404.07913».ae_eq_of_isOptimalFinite_of_hasNonUnitAdjoint`: Proposition 3
  (`L1.tex:195–197`), a.e.-uniqueness of optimal controls when no nontrivial adjoint has
  $\|B^{\mathsf{T}} e^{-t A^{\mathsf{T}}} p_0\| \equiv 1$.
- `Papers.«arxiv-2404.07913».hasNonUnitAdjoint_iff_det_ne_zero_fin_one`,
  `Papers.«arxiv-2404.07913».exists_not_hasNonUnitAdjoint_det_ne_zero_fin_two`: Lemma 1
  (`L1.tex:222–223`) and its $n = m = 2$ counterexample (`L1.tex:233–236`).
- `Papers.«arxiv-2404.07913».hasNonUnitAdjoint_of_isSpectrallyHyperbolic`,
  `Papers.«arxiv-2404.07913».ae_eq_of_isOptimalFinite_of_isSpectrallyHyperbolic`: Lemma 2
  (`L1.tex:243–244`), uniqueness of optimal controls for spectrally hyperbolic systems.

## Source correspondence

Formalizes lines 195–251 of `L1.tex` (Proposition 3, Lemma 1,
$2 \times 2$ counterexample, and Lemma 2).

## Formalization notes

See `README.md#formalization-notes` for typographical notes on `L1.tex:195` and `L1.tex:235`.
-/

public section

open Filter MeasureTheory NormedSpace Set Topology
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_07913

/-! ### Section 4: Proposition 3 — Uniqueness under Non-Unit Adjoint (`L1.tex:195–197`) -/

section PropositionThree

variable {n m : ℕ}

/-- Property that no nontrivial adjoint trajectory satisfies `‖Bᵀ e^{-t Aᵀ} p₀‖ = 1` identically
on `ℝ` (`L1.tex:195`, corrected with `Bᵀ` as in its proof and Lemmas 1–2). -/
@[expose]
def HasNonUnitAdjoint (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ p₀ : EuclideanSpace ℝ (Fin n), p₀ ≠ 0 →
    ∃ t₀ : ℝ, ‖matCLM Bᵀ (adjointTrajectory A p₀ t₀)‖ ≠ 1

/-- Definitional unfolding of `HasNonUnitAdjoint`. -/
theorem hasNonUnitAdjoint_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    HasNonUnitAdjoint A B =
      (∀ p₀ : EuclideanSpace ℝ (Fin n), p₀ ≠ 0 →
        ∃ t₀ : ℝ, ‖matCLM Bᵀ (adjointTrajectory A p₀ t₀)‖ ≠ 1) :=
  rfl

/-- Characterization of `HasNonUnitAdjoint`. -/
@[simp, grind =]
theorem hasNonUnitAdjoint_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} :
    HasNonUnitAdjoint A B ↔
      ∀ p₀ : EuclideanSpace ℝ (Fin n), p₀ ≠ 0 →
        ∃ t₀ : ℝ, ‖matCLM Bᵀ (adjointTrajectory A p₀ t₀)‖ ≠ 1 :=
  Iff.rfl

/-- Under `HasNonUnitAdjoint A B` and `p₀ ≠ 0`, `‖Bᵀ e^{-t Aᵀ} p₀‖ ≠ 1` almost everywhere on `ℝ`. -/
private theorem norm_adjoint_mul_ne_one_ae
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hnonunit : HasNonUnitAdjoint A B) {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ≠ 0) :
    ∀ᵐ t ∂volume, ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ ≠ 1 := by
  let g : ℝ → ℝ := fun t ↦
    inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t))
      (matCLM Bᵀ (adjointTrajectory A p₀ t)) - 1
  have hq_an := analyticOnNhd_adjointTrajectory_mul A B p₀
  have hg_an : AnalyticOnNhd ℝ g univ := fun t ht ↦ by
    have hcd : ContDiffAt ℝ ω (fun s ↦ matCLM Bᵀ (adjointTrajectory A p₀ s)) t :=
      (hq_an t ht).contDiffAt
    exact ((hcd.inner ℝ hcd).sub contDiffAt_const).analyticAt
  obtain ⟨t₀, ht₀⟩ := hnonunit p₀ hp₀
  have hgt₀ : g t₀ ≠ 0 := by
    dsimp only [g]; rw [real_inner_self_eq_norm_sq, sub_ne_zero]
    intro hsq; exact ht₀ (by nlinarith [norm_nonneg (matCLM Bᵀ (adjointTrajectory A p₀ t₀))])
  refine (analyticOnNhd_ne_zero_ae hg_an ⟨t₀, hgt₀⟩).mono fun t hgt hnorm1 ↦ hgt ?_
  dsimp only [g]; rw [real_inner_self_eq_norm_sq, hnorm1]; norm_num

/-- **Proposition 3 (`L1.tex:195–197`)**: under Kalman controllability and `HasNonUnitAdjoint A B`,
any two optimal admissible controls for `(T, x₀)` (`0 < T`) agree almost everywhere on `[0, T]`. -/
theorem ae_eq_of_isOptimalFinite_of_hasNonUnitAdjoint
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) (hnonunit : HasNonUnitAdjoint A B)
    {T : ℝ} (hT : 0 < T) {x₀ : EuclideanSpace ℝ (Fin n)}
    {u w : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : IsAdmissibleControl T u) (hxu : stateTrajectory A B x₀ u T = 0)
    (hw : IsAdmissibleControl T w) (hxw : stateTrajectory A B x₀ w T = 0)
    (hu_opt : ∀ v : ℝ → EuclideanSpace ℝ (Fin m),
      IsAdmissibleControl T v → stateTrajectory A B x₀ v T = 0 →
      costFinite T u ≤ costFinite T v)
    (hw_opt : ∀ v : ℝ → EuclideanSpace ℝ (Fin m),
      IsAdmissibleControl T v → stateTrajectory A B x₀ v T = 0 →
      costFinite T w ≤ costFinite T v) :
    u =ᵐ[volume.restrict (Icc 0 T)] w := by
  rcases exists_extremal_of_optimalFinite hctrl hT hu hxu hu_opt with hnorm | habn
  · obtain ⟨_, _, p₀, hp₀_max⟩ := hnorm
    by_cases hp₀ : p₀ = 0
    · have hu_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t = 0 := by
        filter_upwards [hp₀_max,
          ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hu.2 t ht] with t ht_max hut
        refine ((normalHamiltonian_max_iff A B _ _ hut).mp ht_max).2.1 ?_
        simp [hp₀, adjointTrajectory_def]
      have hcost_u0 : costFinite T u = 0 := by
        rw [costFinite_def, intervalIntegral.integral_of_le hT.le,
          Measure.restrict_congr_set Ioc_ae_eq_Icc]
        exact MeasureTheory.integral_eq_zero_of_ae (hu_ae.mono fun t ht ↦ by simp [ht])
      have hcost_w0 : costFinite T w = 0 :=
        le_antisymm (hcost_u0 ▸ hw_opt u hu hxu) (costFinite_nonneg hT.le w)
      have hw_ae_uIoc := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hw.intervalIntegrable hT.le).norm).mp hcost_w0
      have hw_ae_Ioc : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖w t‖ = 0 :=
        ae_restrict_of_ae_restrict_of_subset Set.subset_union_left hw_ae_uIoc
      have hw_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), w t = 0 := by
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        exact hw_ae_Ioc.mono fun t ht ↦ norm_eq_zero.mp ht
      filter_upwards [hu_ae, hw_ae] with t htu htw
      exact htu.trans htw.symm
    · have hcost_eq : costFinite T u = costFinite T w :=
        le_antisymm (hu_opt w hw hxw) (hw_opt u hu hxu)
      rw [costFinite_def, costFinite_def] at hcost_eq
      have hle : (fun t ↦ inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (w t) - ‖w t‖) ≤ᵐ[
          volume.restrict (Icc 0 T)]
          fun t ↦ inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (u t) - ‖u t‖ := by
        filter_upwards [hp₀_max,
          ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hw.2 t ht] with t ht_max hwt
        have h1 := ht_max (w t) hwt
        rw [normalHamiltonian_eq_add, normalHamiltonian_eq_add] at h1; linarith
      have hint :
          (∫ t in (0 : ℝ)..T,
            (inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (u t) - ‖u t‖)) ≤
          ∫ t in (0 : ℝ)..T,
            (inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (w t) - ‖w t‖) := by
        rw [intervalIntegral.integral_sub
            (intervalIntegrable_inner_adjoint_mul_control A B p₀ hT.le hu)
            (hu.intervalIntegrable hT.le).norm,
          intervalIntegral.integral_sub
            (intervalIntegrable_inner_adjoint_mul_control A B p₀ hT.le hw)
            (hw.intervalIntegrable hT.le).norm,
          integral_inner_adjoint_mul_control A B p₀ hT.le hu,
          integral_inner_adjoint_mul_control A B p₀ hT.le hw,
          ← neg_neg (∫ t in (0 : ℝ)..T, matCLM (exp ((-t) • A) * B) (u t)),
          ← neg_neg (∫ t in (0 : ℝ)..T, matCLM (exp ((-t) • A) * B) (w t)),
          ← (stateTrajectory_eq_zero_iff A B x₀ u T).mp hxu,
          ← (stateTrajectory_eq_zero_iff A B x₀ w T).mp hxw]
        linarith
      have hae_Icc := ae_eq_of_le_ae_of_integral_ge hT.le
        ((intervalIntegrable_inner_adjoint_mul_control A B p₀ hT.le hu).sub
          (hu.intervalIntegrable hT.le).norm)
        ((intervalIntegrable_inner_adjoint_mul_control A B p₀ hT.le hw).sub
          (hw.intervalIntegrable hT.le).norm) hle hint
      filter_upwards [hp₀_max, hae_Icc,
        ae_restrict_of_ae (norm_adjoint_mul_ne_one_ae hnonunit hp₀),
        ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hu.2 t ht,
        ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hw.2 t ht]
        with t ht_max heq hne1 hut hwt
      have hw_max : ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 →
          normalHamiltonian A B (adjointTrajectory A p₀ t) (stateTrajectory A B x₀ u t) v ≤
            normalHamiltonian A B
              (adjointTrajectory A p₀ t) (stateTrajectory A B x₀ u t) (w t) := by
        intro v hv; have h1 := ht_max v hv
        rw [normalHamiltonian_eq_add, normalHamiltonian_eq_add] at h1 ⊢; linarith
      obtain ⟨hu_gt, hu_lt, _⟩ := (normalHamiltonian_max_iff A B _ _ hut).mp ht_max
      obtain ⟨hw_gt, hw_lt, _⟩ := (normalHamiltonian_max_iff A B _ _ hwt).mp hw_max
      rcases lt_trichotomy ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ 1 with hlt | heq1 | hgt
      · exact (hu_lt hlt).trans (hw_lt hlt).symm
      · exact absurd heq1 hne1
      · exact (hu_gt hgt).trans (hw_gt hgt).symm
  · exact ae_eq_of_isAbnormalExtremal hctrl hT habn hw hxw

end PropositionThree

/-! ### Section 5: Lemma 1 (`m = 1` Determinant Test) and `n = m = 2` Counterexample -/

section LemmaOne

/-- Norm in `EuclideanSpace ℝ (Fin 1)` equals absolute value of the unique coordinate. -/
private theorem norm_euclideanSpace_fin_one (y : EuclideanSpace ℝ (Fin 1)) :
    ‖y‖ = |y.ofLp 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

/-- Derivative of the scalar adjoint-input pairing for `m = 1`. -/
private theorem hasDerivAt_adjointTrajectory_mul_fin_one {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (matCLM Bᵀ (adjointTrajectory A p₀ s)).ofLp 0)
      (-(matCLM Bᵀ (adjointTrajectory A (matCLM Aᵀ p₀) t)).ofLp 0) t := by
  let φ : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      ((EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap.comp
        ((matCLM Bᵀ).comp (evalMatCLM p₀)))
  have hexp : HasDerivAt (fun s : ℝ ↦ exp ((-s) • Aᵀ))
      ((-1 : ℝ) • (exp ((-t) • Aᵀ) * Aᵀ)) t := by
    convert (hasDerivAt_exp_smul_const Aᵀ (-t)).scomp t (hasDerivAt_neg t) using 1
    ext; simp
  have hfun : (fun s : ℝ ↦ (matCLM Bᵀ (adjointTrajectory A p₀ s)).ofLp 0) =
      fun s ↦ φ (exp ((-s) • Aᵀ)) := by
    funext s; simp [φ, evalMatCLM_apply, adjointTrajectory_def]
  rw [hfun]
  refine (φ.hasFDerivAt.comp_hasDerivAt t hexp).congr_deriv ?_
  change φ ((-1 : ℝ) • (exp ((-t) • Aᵀ) * Aᵀ)) = _
  rw [map_smul, smul_eq_mul, neg_one_mul]
  congr 1; simp [φ, evalMatCLM_apply, adjointTrajectory_def]

/-- **Lemma 1 (`L1.tex:222–223`)**: for single-input controllable systems (`m = 1`),
`HasNonUnitAdjoint A B` holds if and only if `det(A) ≠ 0`. -/
theorem hasNonUnitAdjoint_iff_det_ne_zero_fin_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    (hctrl : Matrix.IsControllable A B) :
    HasNonUnitAdjoint A B ↔ A.det ≠ 0 := by
  constructor
  · intro hnonunit hdet
    have hdetT : Aᵀ.det = 0 := by rw [Matrix.det_transpose, hdet]
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    let p₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hp₀_ne : p₀ ≠ 0 := fun h ↦ hv_ne (congrArg WithLp.ofLp h)
    have hAp₀ : matCLM Aᵀ p₀ = 0 := by ext i; simp [p₀, matCLM_apply, hv_ker]
    let f : ℝ → ℝ := fun t ↦ (matCLM Bᵀ (adjointTrajectory A p₀ t)).ofLp 0
    have hf_deriv (t : ℝ) : HasDerivAt f 0 t := by
      have hd := hasDerivAt_adjointTrajectory_mul_fin_one A B p₀ t
      change HasDerivAt f _ t at hd
      rw [hAp₀, adjointTrajectory_def, map_zero, map_zero] at hd; simpa using hd
    have hf_const : ∀ t : ℝ, f t = f 0 := by
      intro t
      by_cases ht : t = 0
      · simp [ht]
      · rcases lt_or_gt_of_ne ht with hlt | hgt
        · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt
            (fun s _ ↦ (hf_deriv s).continuousAt.continuousWithinAt)
            (fun s _ ↦ hf_deriv s)
          have h0 : (f 0 - f t) / (0 - t) = 0 := hc.symm
          have hsub : f 0 - f t = 0 :=
            (div_eq_zero_iff.mp h0).resolve_right (sub_ne_zero.mpr hlt.ne')
          linarith
        · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hgt
            (fun s _ ↦ (hf_deriv s).continuousAt.continuousWithinAt)
            (fun s _ ↦ hf_deriv s)
          have h0 : (f t - f 0) / (t - 0) = 0 := hc.symm
          have hsub : f t - f 0 = 0 :=
            (div_eq_zero_iff.mp h0).resolve_right (sub_ne_zero.mpr hgt.ne')
          linarith
    have hf0_ne : f 0 ≠ 0 := by
      intro hf0; apply hp₀_ne
      refine eq_zero_of_forall_adjointTrajectory_mul_eq_zero hctrl fun t ↦ ?_
      ext i; fin_cases i; exact (hf_const t).trans hf0
    let c : ℝ := |f 0|⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (abs_pos.mpr hf0_ne)
    obtain ⟨t₀, ht₀⟩ := hnonunit (c • p₀) (smul_ne_zero hc_pos.ne' hp₀_ne)
    apply ht₀
    rw [norm_euclideanSpace_fin_one]
    have hval : (matCLM Bᵀ (adjointTrajectory A (c • p₀) t₀)).ofLp 0 = c * f t₀ := by
      simp [f, adjointTrajectory_def]
    rw [hval, hf_const t₀, abs_mul, abs_of_pos hc_pos]
    exact inv_mul_cancel₀ (abs_ne_zero.mpr hf0_ne)
  · intro hdet p₀ hp₀
    by_contra hnot; push Not at hnot
    let f : ℝ → ℝ := fun t ↦ (matCLM Bᵀ (adjointTrajectory A p₀ t)).ofLp 0
    have hf_abs (t : ℝ) : |f t| = 1 := by rw [← norm_euclideanSpace_fin_one]; exact hnot t
    have hf_cont : Continuous f :=
      ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous).comp
        (continuous_adjointTrajectory_mul A B p₀)
    have hf_const : ∀ t : ℝ, f t = f 0 := by
      intro t; by_contra hne
      have h0_mem : (0 : ℝ) ∈ Set.uIcc (f 0) (f t) := by
        rw [Set.mem_uIcc]
        rcases abs_eq (zero_le_one' ℝ) |>.mp (hf_abs 0) with h0 | h0 <;>
          rcases abs_eq (zero_le_one' ℝ) |>.mp (hf_abs t) with ht | ht <;>
          simp [h0, ht] at hne ⊢
      obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hf_cont.continuousOn h0_mem
      have habs := hf_abs s; rw [hs, abs_zero] at habs; exact zero_ne_one habs
    have hAp₀_zero : matCLM Aᵀ p₀ = 0 := by
      refine eq_zero_of_forall_adjointTrajectory_mul_eq_zero hctrl fun t ↦ ?_
      have hd1 := hasDerivAt_adjointTrajectory_mul_fin_one A B p₀ t
      have hd0 : HasDerivAt f 0 t :=
        (hasDerivAt_const t (f 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall hf_const)
      ext i; fin_cases i; exact neg_eq_zero.mp (hd1.unique hd0)
    have hdetT : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    have hp₀_lp : p₀.ofLp = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdetT (by
      simpa [matCLM_apply] using congrArg WithLp.ofLp hAp₀_zero)
    exact hp₀ (WithLp.ofLp_injective _ hp₀_lp)

/-- **`n = m = 2` counterexample (`L1.tex:233–236`)**: for `A = !![0, -1; 1, 0]` and `B = 1` on
`ℝ²`, `(A, B)` is controllable and `det(A) = 1 ≠ 0`, yet `p₀ = e₁` gives
`‖Bᵀ e^{-t Aᵀ} p₀‖ = 1` for all `t ∈ ℝ`. -/
theorem exists_not_hasNonUnitAdjoint_det_ne_zero_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ),
      Matrix.IsControllable A B ∧ A.det ≠ 0 ∧ ¬ HasNonUnitAdjoint A B := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  refine ⟨A, B, ?_, ?_, ?_⟩
  · rw [Matrix.isControllable_iff, eq_top_iff]
    intro v _; simpa [B] using Matrix.mulVec_mem_reachableSubmodule A B v
  · simp [A, Matrix.det_fin_two]
  · intro hnonunit
    let p₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hp₀ : p₀ ≠ 0 := by
      intro h; have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h
      simp [p₀] at h0
    obtain ⟨t₀, ht₀⟩ := hnonunit p₀ hp₀
    apply ht₀
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t]
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((-1 : ℝ) • Aᵀ)
    have hγ_sol : ODE.IsLinearSol L 0 γ := ODE.isLinearSol_iff.mpr fun t ↦ by
      have hcoord : HasDerivAt (fun s : ℝ ↦ (![Real.cos s, Real.sin s] : Fin 2 → ℝ))
          ![-Real.sin t, Real.cos t] t := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · simpa using Real.hasDerivAt_cos t
        · simpa using Real.hasDerivAt_sin t
      let toLpCLM : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
      refine (toLpCLM.hasFDerivAt.comp_hasDerivAt t hcoord).congr_deriv ?_
      ext i; fin_cases i <;>
        simp [toLpCLM, L, γ, A, Matrix.toEuclideanCLM_apply]
    have hγ_eq (t : ℝ) : γ t = adjointTrajectory A p₀ t := by
      have hode := ODE.eq_exp_smul_of_isLinearSol_zero hγ_sol t 0
      rw [sub_zero] at hode
      have hγ0 : γ 0 = p₀ := by ext i; fin_cases i <;> simp [γ, p₀]
      rw [hγ0] at hode
      rw [hode, adjointTrajectory_def, matCLM_exp_smul_eq]
      have hmat : t • L = (-t) • Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ := by
        ext x i; simp [L, Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct]
      rw [hmat]
    rw [← hγ_eq t₀]
    have hB1 : matCLM Bᵀ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by simp [B]
    rw [hB1, ContinuousLinearMap.id_apply, EuclideanSpace.norm_eq]
    simp [γ, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

end LemmaOne

/-! ### Section 6: Lemma 2 — Spectrally Hyperbolic Systems (`L1.tex:243–244`) -/

section LemmaTwo

variable {n m : ℕ}

/-- Semigroup law `exp ((s + t) • L) x = exp (s • L) (exp (t • L) x)` for a bounded linear
operator `L`. -/
private theorem exp_add_smul_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] E) (s t : ℝ) (x : E) :
    exp ((s + t) • L) x = exp (s • L) (exp (t • L) x) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  have hcomm : Commute (s • L) (t • L) := ((Commute.refl L).smul_left s).smul_right t
  rw [add_smul, NormedSpace.exp_add_of_commute hcomm]
  rfl

/-- Negating a spectrally hyperbolic matrix preserves spectral hyperbolicity. -/
private theorem isSpectrallyHyperbolic_neg {A : Matrix (Fin n) (Fin n) ℝ}
    (hhyp : A.IsSpectrallyHyperbolic) : (-A).IsSpectrallyHyperbolic := by
  rw [Matrix.isSpectrallyHyperbolic_iff] at hhyp ⊢
  intro z hz
  have hz_neg : Polynomial.aeval (-z) A.charpoly = 0 := by
    rw [Matrix.charpoly_neg, map_mul, map_pow, map_neg, map_one,
      Polynomial.aeval_comp, map_neg, Polynomial.aeval_X, mul_eq_zero] at hz
    rcases hz with hsign | hroot
    · exact absurd hsign (pow_ne_zero _ (by norm_num))
    · exact hroot
  simpa using hhyp (-z) hz_neg

/-- Core subspace annihilation lemma: if a one-parameter linear flow `T_flow` expands
exponentially on an invariant submodule `U` (`‖u‖ ≤ K e^{-α t} ‖T_flow t u‖` for `t ≥ 0`), and
`s ↦ inner ℝ p₀ (T_flow s w)` is bounded on `[0, ∞)` for some `w ∈ U`, then
`inner ℝ p₀ (T_flow s w) = 0` for all `s ≥ 0`. -/
private theorem inner_exp_eq_zero_of_expanding_subspace
    {T_flow : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hT_add : ∀ s t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      T_flow (s + t) x = T_flow s (T_flow t x))
    (hT_zero : ∀ x : EuclideanSpace ℝ (Fin n), T_flow 0 x = x)
    {U : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hU_exp : ∀ t : ℝ, ∀ u ∈ U, T_flow t u ∈ U)
    {K α : ℝ} (hK : 0 ≤ K) (hα : 0 < α)
    (hexp_grow : ∀ t : ℝ, 0 ≤ t → ∀ u ∈ U, ‖u‖ ≤ K * Real.exp (-α * t) * ‖T_flow t u‖)
    (p₀ : EuclideanSpace ℝ (Fin n)) {w : EuclideanSpace ℝ (Fin n)} (hwU : w ∈ U)
    {M : ℝ} (hbdd : ∀ s : ℝ, 0 ≤ s → |inner ℝ p₀ (T_flow s w)| ≤ M) :
    ∀ s : ℝ, 0 ≤ s → inner ℝ p₀ (T_flow s w) = 0 := by
  let U₀ : Submodule ℝ U :=
    { carrier := {u : U |
        ∀ s : ℝ, 0 ≤ s → inner ℝ p₀ (T_flow s (u : EuclideanSpace ℝ (Fin n))) = 0}
      zero_mem' := fun s _ ↦ by simp
      add_mem' := fun {a b} ha hb s hs ↦ by
        simp only [Submodule.coe_add, map_add, inner_add_right, ha s hs, hb s hs, add_zero]
      smul_mem' := fun c {a} ha s hs ↦ by
        simp only [Submodule.coe_smul, map_smul, inner_smul_right, ha s hs, mul_zero] }
  have : FiniteDimensional ℝ U := Submodule.finiteDimensional_of_le (le_top : U ≤ ⊤)
  have : FiniteDimensional ℝ U₀ := Submodule.finiteDimensional_of_le (le_top : U₀ ≤ ⊤)
  have : FiniteDimensional ℝ ↥(U₀ᗮ) := Submodule.finiteDimensional_of_le (le_top : U₀ᗮ ≤ ⊤)
  have : NormedSpace ℝ ↥(U₀ᗮ) := Submodule.normedSpace U₀ᗮ
  let expU (t : ℝ) : U →ₗ[ℝ] U :=
    { toFun := fun u ↦ ⟨T_flow t (u : EuclideanSpace ℝ (Fin n)), hU_exp t u u.2⟩
      map_add' := fun a b ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun c a ↦ Subtype.ext (by simp [map_smul]) }
  have hexpU_inj (t : ℝ) : Function.Injective (expU t) := by
    intro a b hab
    have h1 : T_flow t (a : EuclideanSpace ℝ (Fin n)) =
        T_flow t (b : EuclideanSpace ℝ (Fin n)) := congrArg Subtype.val hab
    have h2 := congrArg (fun x ↦ T_flow (-t) x) h1
    rw [← hT_add, ← hT_add, neg_add_cancel, hT_zero, hT_zero] at h2
    exact Subtype.ext h2
  have hU₀_surj (t : ℝ) (ht : 0 ≤ t) (y₀ : U₀) : ∃ u₀ : U₀, expU t u₀.1 = y₀.1 := by
    let expU₀ : U₀ →ₗ[ℝ] U₀ :=
      { toFun := fun u₀ ↦ ⟨expU t u₀.1, fun s hs ↦ by
          change inner ℝ p₀ (T_flow s (T_flow t (u₀.1 : EuclideanSpace ℝ (Fin n)))) = 0
          rw [← hT_add]; exact u₀.2 (s + t) (add_nonneg hs ht)⟩
        map_add' := fun a b ↦ Subtype.ext (map_add (expU t) a.1 b.1)
        map_smul' := fun c a ↦ Subtype.ext (map_smul (expU t) c a.1) }
    have hinj₀ : Function.Injective expU₀ := fun a b hab ↦
      Subtype.ext (hexpU_inj t (congrArg Subtype.val hab))
    obtain ⟨u₀, hu₀⟩ := LinearMap.surjective_of_injective hinj₀ y₀
    exact ⟨u₀, congrArg Subtype.val hu₀⟩
  let ℓ (s : {r : ℝ // 0 ≤ r}) : ↥(U₀ᗮ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ inner ℝ p₀ (T_flow s.1 ((y : U) : EuclideanSpace ℝ (Fin n)))
      map_add' := fun a b ↦ by simp [map_add, inner_add_right]
      map_smul' := fun c a ↦ by simp [map_smul, inner_smul_right] }
  have hker_iInf : (⨅ s : {r : ℝ // 0 ≤ r}, (LinearMap.ker (ℓ s) : Submodule ℝ ↥(U₀ᗮ))) = ⊥ := by
    rw [eq_bot_iff]; intro y hy
    have hy₀ : (y : U) ∈ U₀ := fun s hs ↦ (Submodule.mem_iInf _).mp hy ⟨s, hs⟩
    have hbot : (y : U) ∈ U₀ ⊓ U₀ᗮ := ⟨hy₀, y.2⟩
    rw [Submodule.inf_orthogonal_eq_bot U₀, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  let _ : DecidableEq {r : ℝ // 0 ≤ r} := Classical.decEq _
  have hex_fin : ∃ F : Finset {r : ℝ // 0 ≤ r},
      (⨅ s ∈ F, (LinearMap.ker (ℓ s) : Submodule ℝ ↥(U₀ᗮ))) = ⊥ := by
    suffices h : ∀ (d : ℕ) (F : Finset {r : ℝ // 0 ≤ r}),
        Module.finrank ℝ ↥(⨅ s ∈ F, (LinearMap.ker (ℓ s) : Submodule ℝ ↥(U₀ᗮ))) ≤ d →
        ∃ F' : Finset {r : ℝ // 0 ≤ r},
          (⨅ s ∈ F', (LinearMap.ker (ℓ s) : Submodule ℝ ↥(U₀ᗮ))) = ⊥ by
      exact h (Module.finrank ℝ ↥(U₀ᗮ)) ∅ (Submodule.finrank_le _)
    intro d
    induction d with
    | zero => intro F hd; exact ⟨F, Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)⟩
    | succ d ih =>
      intro F hd
      set K_F : Submodule ℝ ↥(U₀ᗮ) := ⨅ s ∈ F, LinearMap.ker (ℓ s)
      by_cases hbot : K_F = ⊥
      · exact ⟨F, hbot⟩
      · obtain ⟨y, hyK, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        have hnot_all : ¬ ∀ s : {r : ℝ // 0 ≤ r}, y ∈ LinearMap.ker (ℓ s) := by
          intro hall; apply hy0
          rw [← Submodule.mem_bot (R := ℝ), ← hker_iInf]; exact (Submodule.mem_iInf _).mpr hall
        push Not at hnot_all; obtain ⟨s₀, hs₀⟩ := hnot_all
        refine ih (insert s₀ F) ?_
        have hlt_sub :
            (⨅ s ∈ insert s₀ F, (LinearMap.ker (ℓ s) : Submodule ℝ ↥(U₀ᗮ))) < K_F := by
          rw [Finset.iInf_insert]
          refine lt_of_le_of_ne inf_le_right fun heq ↦ hs₀ ?_
          have hmem : y ∈ LinearMap.ker (ℓ s₀) ⊓ K_F := by rw [heq]; exact hyK
          exact hmem.1
        have hlt_dim := Submodule.finrank_lt_finrank_of_lt hlt_sub; omega
  obtain ⟨F, hF_bot⟩ := hex_fin
  let Φ_F : ↥(U₀ᗮ) →ₗ[ℝ] (F → ℝ) :=
    { toFun := fun y s ↦ ℓ s.1 y
      map_add' := fun a b ↦ by ext s; simp [map_add]
      map_smul' := fun c a ↦ by ext s; simp [map_smul] }
  have hΦ_inj : Function.Injective Φ_F := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro y hy
    have hq_eq : Φ_F y = 0 := hy
    rw [← hF_bot]
    refine (Submodule.mem_iInf _).mpr fun s ↦ (Submodule.mem_iInf _).mpr fun hsF ↦ ?_
    simpa [Φ_F] using congrFun hq_eq ⟨s, hsF⟩
  obtain ⟨Ψ_F, hΨ_left⟩ := Φ_F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hΦ_inj)
  let Ψ_emb : (F → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    U.subtype.comp (U₀ᗮ.subtype.comp Ψ_F)
  let Ψ_clm : (F → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) := LinearMap.toContinuousLinearMap Ψ_emb
  let C_F : ℝ := ‖Ψ_clm‖
  obtain ⟨w₀, hw₀, wW, hwW, hw_decomp⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := U₀) (⟨w, hwU⟩ : U)
  have hwW_zero : wW = 0 := by
    by_contra hne0
    have hnorm_pos : 0 < ‖wW‖ := norm_pos_iff.mpr hne0
    have htend : Tendsto (fun t : ℝ ↦ K * Real.exp (-α * t) * (C_F * max M 0)) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul K).mul_const
        (C_F * max M 0)
    have hle0 : ‖wW‖ ≤ 0 := by
      refine ge_of_tendsto htend ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      obtain ⟨y₀, hy₀, yW, hyW, hdecomp⟩ :=
        Submodule.exists_add_mem_mem_orthogonal (K := U₀) (expU t ⟨w, hwU⟩)
      obtain ⟨u₀, hu₀_eq⟩ := hU₀_surj t ht ⟨y₀, hy₀⟩
      have hyW_ub : ‖yW‖ ≤ C_F * max M 0 := by
        have h1 : Ψ_clm (Φ_F ⟨yW, hyW⟩) = (yW : EuclideanSpace ℝ (Fin n)) := by
          change ((Ψ_F (Φ_F ⟨yW, hyW⟩) : U) : EuclideanSpace ℝ (Fin n)) = _
          exact congrArg (fun z : ↥(U₀ᗮ) ↦ ((z : U) : EuclideanSpace ℝ (Fin n)))
            (DFunLike.congr_fun hΨ_left ⟨yW, hyW⟩)
        have h2 : ‖yW‖ ≤ C_F * ‖Φ_F ⟨yW, hyW⟩‖ := by
          rw [← Submodule.norm_coe yW, ← h1]; exact Ψ_clm.le_opNorm _
        refine h2.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg Ψ_clm))
        rw [pi_norm_le_iff_of_nonneg (le_max_right _ _)]
        intro s; rw [Real.norm_eq_abs]
        have hsub_y : (yW : EuclideanSpace ℝ (Fin n)) =
            (expU t ⟨w, hwU⟩ : EuclideanSpace ℝ (Fin n)) - (y₀ : EuclideanSpace ℝ (Fin n)) := by
          have := congrArg Subtype.val hdecomp; simpa using eq_sub_of_add_eq' this.symm
        change |inner ℝ p₀ (T_flow s.1 (yW : EuclideanSpace ℝ (Fin n)))| ≤ max M 0
        rw [hsub_y, map_sub, inner_sub_right, hy₀ s.1.1 s.1.2, sub_zero]
        change |inner ℝ p₀ (T_flow s.1 (T_flow t w))| ≤ max M 0
        rw [← hT_add]
        exact (hbdd (s.1.1 + t) (add_nonneg s.1.2 ht)).trans (le_max_left _ _)
      have horth_le : ‖wW‖ ≤ ‖(⟨w, hwU⟩ : U) - u₀.1‖ := by
        have hdiff : (⟨w, hwU⟩ : U) - u₀.1 = wW + (w₀ - u₀.1) := by rw [hw_decomp]; abel
        have horth : inner ℝ wW (w₀ - u₀.1) = 0 :=
          @Submodule.inner_left_of_mem_orthogonal ℝ U _ _ _ U₀ (w₀ - u₀.1) wW
            (U₀.sub_mem hw₀ u₀.2) hwW
        have hsq : ‖wW‖ ^ 2 ≤ ‖(⟨w, hwU⟩ : U) - u₀.1‖ ^ 2 := by
          rw [hdiff, norm_add_sq_real, horth]; nlinarith [norm_nonneg (w₀ - u₀.1)]
        nlinarith [norm_nonneg wW, norm_nonneg ((⟨w, hwU⟩ : U) - u₀.1)]
      have hexp_diff : expU t ((⟨w, hwU⟩ : U) - u₀.1) = yW := by
        rw [map_sub, hu₀_eq, hdecomp, add_sub_cancel_left]
      have hexpU_coe (u : U) :
          (expU t u : EuclideanSpace ℝ (Fin n)) = T_flow t (u : EuclideanSpace ℝ (Fin n)) := rfl
      have hexp_val :
          T_flow t (((⟨w, hwU⟩ : U) - u₀.1 : U) : EuclideanSpace ℝ (Fin n)) =
            (yW : EuclideanSpace ℝ (Fin n)) := by
        rw [← hexpU_coe]; exact congrArg Subtype.val hexp_diff
      have hnorm_eq :
          ‖T_flow t (((⟨w, hwU⟩ : U) - u₀.1 : U) : EuclideanSpace ℝ (Fin n))‖ =
            ‖(yW : EuclideanSpace ℝ (Fin n))‖ :=
        congrArg norm hexp_val
      calc ‖wW‖ ≤ ‖(⟨w, hwU⟩ : U) - u₀.1‖ := horth_le
        _ ≤ K * Real.exp (-α * t) * ‖T_flow t (((⟨w, hwU⟩ : U) - u₀.1 : U) :
              EuclideanSpace ℝ (Fin n))‖ := hexp_grow t ht _ ((⟨w, hwU⟩ : U) - u₀.1).2
        _ = K * Real.exp (-α * t) * ‖yW‖ := by rw [hnorm_eq, Submodule.norm_coe]
        _ ≤ K * Real.exp (-α * t) * (C_F * max M 0) :=
            mul_le_mul_of_nonneg_left hyW_ub (mul_nonneg hK (Real.exp_pos _).le)
    exact not_lt_of_ge hle0 hnorm_pos
  have hw_in_U₀ : (⟨w, hwU⟩ : U) ∈ U₀ := by
    rw [hw_decomp, hwW_zero, add_zero]; exact hw₀
  intro s hs
  exact hw_in_U₀ s hs

/-- **Lemma 2 (`L1.tex:243–244`)**: if `(A, B)` is controllable and `A` is spectrally hyperbolic,
then `HasNonUnitAdjoint A B` holds. -/
theorem hasNonUnitAdjoint_of_isSpectrallyHyperbolic
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) (hhyp : A.IsSpectrallyHyperbolic) :
    HasNonUnitAdjoint A B := by
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    .restrictScalars ℚ ℝ _
  intro p₀ hp₀; by_contra hnot; push Not at hnot
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (-A)
  have hL_hyp : L.IsSpectrallyHyperbolic :=
    (Matrix.isSpectrallyHyperbolic_toEuclideanCLM_iff (-A)).mpr (isSpectrallyHyperbolic_neg hhyp)
  obtain ⟨P, hP_idem, hLP_comm, K, α, _, hα, hs_dec, hu_dec⟩ := hL_hyp.exists_dichotomy
  have hP_apply (x : EuclideanSpace ℝ (Fin n)) : P (P x) = P x :=
    DFunLike.congr_fun hP_idem.eq x
  have hP_exp (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : P (exp (t • L) x) = exp (t • L) (P x) :=
    (DFunLike.congr_fun ((hLP_comm.smul_left t).exp_left.eq) x).symm
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker P.toLinearMap
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range P.toLinearMap
  have hU_exp (t : ℝ) (u : EuclideanSpace ℝ (Fin n)) (hu : u ∈ U) : exp (t • L) u ∈ U := by
    change P (exp (t • L) u) = 0; rw [hP_exp, show P u = 0 from hu, map_zero]
  have hS_exp (t : ℝ) (s : EuclideanSpace ℝ (Fin n)) (hs : s ∈ S) : exp (t • (-L)) s ∈ S := by
    obtain ⟨y, rfl⟩ := hs; refine ⟨exp (t • (-L)) y, ?_⟩
    change P (exp (t • (-L)) y) = exp (t • (-L)) (P y); rw [smul_neg, ← neg_smul, hP_exp]
  have hU_grow (t : ℝ) (ht : 0 ≤ t) (u : EuclideanSpace ℝ (Fin n)) (hu : u ∈ U) :
      ‖u‖ ≤ (K : ℝ) * Real.exp (-(α : ℝ) * t) * ‖exp (t • L) u‖ := by
    have hP0 : P (exp (t • L) u) = 0 := hU_exp t u hu
    have h1 := hu_dec (-t) (by linarith) (exp (t • L) u)
    rw [hP0, sub_zero, ← exp_add_smul_clm, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero, mul_neg, ← neg_mul] at h1
    simpa using h1
  have hS_grow (t : ℝ) (ht : 0 ≤ t) (s : EuclideanSpace ℝ (Fin n)) (hs : s ∈ S) :
      ‖s‖ ≤ (K : ℝ) * Real.exp (-(α : ℝ) * t) * ‖exp (t • (-L)) s‖ := by
    obtain ⟨y, rfl⟩ := hs
    have h1 := hs_dec t ht (exp (t • (-L)) (P y))
    have hPs : P (exp (t • (-L)) (P y)) = exp (t • (-L)) (P y) := by
      rw [smul_neg, ← neg_smul, hP_exp, hP_apply]
    rw [hPs, smul_neg, ← neg_smul, ← exp_add_smul_clm, add_neg_cancel,
      zero_smul, NormedSpace.exp_zero] at h1
    simpa [smul_neg, ← neg_smul] using h1
  have hcol_zero (j : Fin m) :
      ∀ s : ℝ, inner ℝ p₀ (matCLM (exp ((-s) • A)) (matCLM B (EuclideanSpace.single j 1))) = 0 := by
    let b : EuclideanSpace ℝ (Fin n) := matCLM B (EuclideanSpace.single j 1)
    have hexp_eq (s : ℝ) : exp (s • L) b = matCLM (exp ((-s) • A)) b := by
      have hmat : s • L = (-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
        dsimp only [L]; rw [map_neg, smul_neg, ← neg_smul]
      rw [matCLM_exp_smul_eq, hmat]
    have hsingle_norm : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin m))‖ = 1 := by
      rw [PiLp.norm_single, norm_one]
    have hb_bdd (s : ℝ) : |inner ℝ p₀ (exp (s • L) b)| ≤ 1 := by
      rw [hexp_eq, ← matCLM_mul, ← inner_adjointTrajectory_mul_control]
      calc |inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ s)) (EuclideanSpace.single j 1)|
          ≤ ‖matCLM Bᵀ (adjointTrajectory A p₀ s)‖ * ‖(EuclideanSpace.single j 1 :
              EuclideanSpace ℝ (Fin m))‖ := abs_real_inner_le_norm _ _
        _ = 1 * 1 := by rw [hnot s, hsingle_norm]
        _ = 1 := mul_one _
    have hflow_zero (T_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (x : EuclideanSpace ℝ (Fin n)) : exp ((0 : ℝ) • T_op) x = x := by
      have h0 : (0 : ℝ) • T_op = 0 := zero_smul ℝ T_op
      rw [h0, NormedSpace.exp_zero]; rfl
    let wU : EuclideanSpace ℝ (Fin n) := b - P b
    have hwU_mem : wU ∈ U := by change P (b - P b) = 0; rw [map_sub, hP_apply, sub_self]
    have hwU_bdd (s : ℝ) (hs : 0 ≤ s) :
        |inner ℝ p₀ (exp (s • L) wU)| ≤ 1 + ‖p₀‖ * (K : ℝ) * ‖b‖ := by
      rw [show exp (s • L) wU = exp (s • L) b - exp (s • L) (P b) from map_sub _ _ _,
        inner_sub_right]
      have hexp_le : Real.exp (-(α : ℝ) * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg α])
      have h2 : |inner ℝ p₀ (exp (s • L) (P b))| ≤ ‖p₀‖ * (K : ℝ) * ‖b‖ := by
        calc |inner ℝ p₀ (exp (s • L) (P b))|
            ≤ ‖p₀‖ * ‖exp (s • L) (P b)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖p₀‖ * ((K : ℝ) * Real.exp (-(α : ℝ) * s) * ‖b‖) :=
              mul_le_mul_of_nonneg_left (hs_dec s hs b) (norm_nonneg p₀)
          _ ≤ ‖p₀‖ * ((K : ℝ) * 1 * ‖b‖) := by gcongr
          _ = ‖p₀‖ * (K : ℝ) * ‖b‖ := by ring
      exact (abs_sub _ _).trans (add_le_add (hb_bdd s) h2)
    have hwU_zero := inner_exp_eq_zero_of_expanding_subspace
      (exp_add_smul_clm L) (hflow_zero L) hU_exp K.coe_nonneg
      (NNReal.coe_pos.mpr hα) hU_grow p₀ hwU_mem hwU_bdd
    let wS : EuclideanSpace ℝ (Fin n) := P b
    have hwS_mem : wS ∈ S := ⟨b, rfl⟩
    have hwS_bdd (s : ℝ) (hs : 0 ≤ s) :
        |inner ℝ p₀ (exp (s • (-L)) wS)| ≤ 1 + ‖p₀‖ * (K : ℝ) * ‖b‖ := by
      have hneg_eq : exp (s • (-L)) wS = exp ((-s) • L) b - exp ((-s) • L) wU := by
        rw [smul_neg, ← neg_smul, ← map_sub]; congr 1; simp [wS, wU]
      rw [hneg_eq, inner_sub_right]
      have hexp_le : Real.exp ((α : ℝ) * (-s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg α])
      have h2 : |inner ℝ p₀ (exp ((-s) • L) wU)| ≤ ‖p₀‖ * (K : ℝ) * ‖b‖ := by
        calc |inner ℝ p₀ (exp ((-s) • L) wU)|
            ≤ ‖p₀‖ * ‖exp ((-s) • L) (b - P b)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖p₀‖ * ((K : ℝ) * Real.exp ((α : ℝ) * (-s)) * ‖b‖) :=
              mul_le_mul_of_nonneg_left (hu_dec (-s) (by linarith) b) (norm_nonneg p₀)
          _ ≤ ‖p₀‖ * ((K : ℝ) * 1 * ‖b‖) := by gcongr
          _ = ‖p₀‖ * (K : ℝ) * ‖b‖ := by ring
      exact (abs_sub _ _).trans (add_le_add (hb_bdd (-s)) h2)
    have hwS_zero := inner_exp_eq_zero_of_expanding_subspace
      (exp_add_smul_clm (-L)) (hflow_zero (-L)) hS_exp K.coe_nonneg
      (NNReal.coe_pos.mpr hα) hS_grow p₀ hwS_mem hwS_bdd
    have h_analytic_ext {T_op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
        {v : EuclideanSpace ℝ (Fin n)}
        (hpos : ∀ r : ℝ, 0 ≤ r → inner ℝ p₀ (exp (r • T_op) v) = 0) :
        ∀ r : ℝ, inner ℝ p₀ (exp (r • T_op) v) = 0 := by
      let lin2 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] ℝ :=
        { toFun := fun M ↦ inner ℝ p₀ (M v)
          map_add' := fun M₁ M₂ ↦ by simp [inner_add_right]
          map_smul' := fun c M ↦ by simp [inner_smul_right] }
      have han : AnalyticOnNhd ℝ (fun r : ℝ ↦ inner ℝ p₀ (exp (r • T_op) v)) univ :=
        (lin2.toContinuousLinearMap.analyticOnNhd univ).comp
          (analyticOnNhd_exp_smul T_op) (mapsTo_univ _ _)
      have hev : ∀ᶠ r : ℝ in 𝓝[≠] (1 : ℝ), 0 < r :=
        (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
      have hfreq : ∃ᶠ r in 𝓝[≠] (1 : ℝ), inner ℝ p₀ (exp (r • T_op) v) = 0 :=
        hev.frequently.mono fun r hr ↦ hpos r hr.le
      have heq := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (mem_univ (1 : ℝ)) hfreq
      exact fun r ↦ heq (mem_univ r)
    have hwU_all := h_analytic_ext hwU_zero
    have hwS_all := h_analytic_ext hwS_zero
    intro s
    rw [← hexp_eq s, show b = wS + wU by simp [wS, wU], map_add, inner_add_right, hwU_all s]
    have hS_s : exp (s • L) wS = exp ((-s) • (-L)) wS := by rw [smul_neg, neg_smul, neg_neg]
    rw [hS_s, hwS_all (-s), add_zero]
  apply hp₀
  refine eq_zero_of_forall_adjointTrajectory_mul_eq_zero hctrl fun s ↦ ?_
  ext j
  have h1 := hcol_zero j s
  rw [← matCLM_mul, ← inner_adjointTrajectory_mul_control] at h1
  simpa [EuclideanSpace.inner_single_right] using h1

/-- **Lemma 2 corollary (`L1.tex:243–244`)**: for a controllable, spectrally hyperbolic linear
system, any two optimal admissible controls for `(T, x₀)` (`0 < T`) agree almost everywhere on
`[0, T]`. -/
theorem ae_eq_of_isOptimalFinite_of_isSpectrallyHyperbolic
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) (hhyp : A.IsSpectrallyHyperbolic)
    {T : ℝ} (hT : 0 < T) {x₀ : EuclideanSpace ℝ (Fin n)}
    {u w : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : IsAdmissibleControl T u) (hxu : stateTrajectory A B x₀ u T = 0)
    (hw : IsAdmissibleControl T w) (hxw : stateTrajectory A B x₀ w T = 0)
    (hu_opt : ∀ v : ℝ → EuclideanSpace ℝ (Fin m),
      IsAdmissibleControl T v → stateTrajectory A B x₀ v T = 0 →
      costFinite T u ≤ costFinite T v)
    (hw_opt : ∀ v : ℝ → EuclideanSpace ℝ (Fin m),
      IsAdmissibleControl T v → stateTrajectory A B x₀ v T = 0 →
      costFinite T w ≤ costFinite T v) :
    u =ᵐ[volume.restrict (Icc 0 T)] w :=
  ae_eq_of_isOptimalFinite_of_hasNonUnitAdjoint hctrl
    (hasNonUnitAdjoint_of_isSpectrallyHyperbolic hctrl hhyp)
    hT hu hxu hw hxw hu_opt hw_opt

end LemmaTwo

end Papers.arxiv_2404_07913
