module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Iterative
   approximations of periodic trajectories for nonlinear systems with discontinuous inputs",
   arXiv:2401.00310 (v1), https://arxiv.org/abs/2401.00310v1, DOI:
   https://doi.org/10.1109/LCSYS.2025.3579409. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.SpecificLimits.Normed
public import Papers.arxiv_2401_00310.Defs
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3 Variational Equations and Fundamental Matrix Bounds

This module formalizes Section 3 (equations (3.1), (3.4), (3.6), (3.9)–(3.11) and Lemmas 3.1–3.2)
together with the Appendix proof of Lemma 3.2 of Zuyev and Benner (`arXiv:2401.00310v1`):

- Periodic Picard operator $\mathcal{F}(x)$ (`periodicPicardOperator`), periodic defect operator
  $P(x) = \mathcal{F}(x) - x$ in (3.1) (`periodicDefectOperator`), linearized operators
  $c'_x$ (`periodicConstDerivCLM`), $\mathcal{F}'(x)$ (`periodicPicardDerivCLM`), and
  $P'(x) = \mathcal{F}'(x) - I$ (`periodicDefectDerivCLM`), and the exponential-weighted
  reformulation (3.4) (`periodicDefectDerivCLM_eq_iff_exp_neg`).
- Variational generator $A + g'(x(t))$ (`variationalGenerator`), fundamental matrix $\Phi_x(t)$
  in (3.6) (`fundamentalMatrix`), exponential growth envelope $\phi_L(t) = \sqrt{n} e^{(\|A\|+L)t}$
  (`phiLBound`), and Grönwall norm bounds on $\Phi_x(t)$ and $\Phi_x^{-1}(t)$ (**Lemma 3.1**,
  `norm_fundamentalMatrix_le_phiLBound` and `norm_inv_fundamentalMatrix_le_phiLBound`).
- Resolvent norm $R_\tau = \|(e^{-\tau A} - I)^{-1}\|$ in (3.11) (`resolventNormR`), Neumann series
  threshold $S$ in $(A5)$ (`neumannThresholdS`), auxiliary matrix $B$ (`variationalAuxMatrix`),
  variational matrix $M_x = B - I$ in (3.9) (`variationalMatrix`), and Neumann series invertibility
  and norm bound $\|M_x^{-1}\| \le (1 - S)^{-1}$ (**Lemma 3.2**, `isUnit_variationalMatrix`,
  `det_variationalMatrix_ne_zero`, `inv_variationalMatrix_eq_neg_tsum`, and
  `norm_inv_variationalMatrix_le`).

The explicit inverse operator $[P'(x)]^{-1}$ in (3.7)–(3.8) and **Lemma 3.3** are formalized in
`Papers.arxiv_2401_00310.DefectInverse`.
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2401_00310

/-! ### Section 3: Periodic Defect Operator $P(x) = \mathcal{F}(x) - x$ and Derivative $P'(x)$ -/

/-- Periodic Picard operator
$\mathcal{F}(x)(t) = e^{tA} c(x) + \int_0^t e^{(t-s)A}[g(x(s))+u(s)]\,ds$
with periodic initial value functional $c(x)$ from (1.4) / (2.9). -/
noncomputable def periodicPicardOperator {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n) (u : ℝ → StateVec n)
    (x : TrajSpace n τ) : TrajSpace n τ :=
  expTrajCLM A (periodicInitialValue hτ A g u x) +
    volterraForcingTraj hτ A (fun s ↦ g (trajAt hτ x s) + u s)

theorem periodicPicardOperator_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n) (u : ℝ → StateVec n)
    (x : TrajSpace n τ) :
    periodicPicardOperator hτ A g u x =
      expTrajCLM A (periodicInitialValue hτ A g u x) +
        volterraForcingTraj hτ A (fun s ↦ g (trajAt hτ x s) + u s) := by rfl

/-- Nonlinear defect operator $P(x) = \mathcal{F}(x) - x$ from equation (3.1). -/
noncomputable def periodicDefectOperator {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n) (u : ℝ → StateVec n)
    (x : TrajSpace n τ) : TrajSpace n τ :=
  periodicPicardOperator hτ A g u x - x

theorem periodicDefectOperator_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n) (u : ℝ → StateVec n)
    (x : TrajSpace n τ) :
    periodicDefectOperator hτ A g u x = periodicPicardOperator hτ A g u x - x := by rfl

@[simp]
theorem periodicDefectOperator_eq_zero_iff {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n) (u : ℝ → StateVec n)
    (x : TrajSpace n τ) :
    periodicDefectOperator hτ A g u x = 0 ↔ periodicPicardOperator hτ A g u x = x :=
  sub_eq_zero

private lemma continuous_matCLM {n : ℕ} :
    Continuous (matCLM (n := n)) := by
  have heq : (matCLM (n := n)) = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) :=
    funext matCLM_def
  rw [heq]
  exact Matrix.continuous_toEuclideanCLM

private lemma continuous_g'_trajAt_of_continuousOn {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {x : TrajSpace n τ}
    (hg' : ContinuousOn g' (Set.range x)) :
    Continuous (fun s ↦ g' (trajAt hτ x s)) :=
  hg'.comp_continuous (continuous_trajAt hτ x) fun s ↦ by
    rw [trajAt_def]
    exact Set.mem_range_self _

private lemma integrableOn_matCLM_g'_trajAt {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {x : TrajSpace n τ}
    (hcont : Continuous (fun s ↦ g' (trajAt hτ x s))) (δx : TrajSpace n τ) :
    IntegrableOn (fun s ↦ matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s))
      (Set.Icc 0 τ) volume := by
  have hc : Continuous (fun s ↦ matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s)) :=
    (continuous_matCLM.comp hcont).clm_apply (continuous_trajAt hτ δx)
  exact hc.continuousOn.integrableOn_Icc

private lemma intervalIntegrable_exp_matCLM_g'_trajAt {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (δx : TrajSpace n τ) (t a b : ℝ) :
    IntervalIntegrable
      (fun s ↦ matExpCLM A (t - s) (matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s)))
      volume a b := by
  have hc : Continuous
      (fun s ↦ matExpCLM A (t - s) (matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s))) :=
    ((continuous_matExpCLM A).comp (continuous_const.sub continuous_id)).clm_apply
      ((continuous_matCLM.comp hcont).clm_apply (continuous_trajAt hτ δx))
  exact hc.intervalIntegrable a b

private lemma intervalIntegrable_exp_neg_matCLM_g'_trajAt {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (δx : TrajSpace n τ) (a b : ℝ) :
    IntervalIntegrable
      (fun s ↦ matExpCLM A (-s) (matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s)))
      volume a b := by
  have hc : Continuous
      (fun s ↦ matExpCLM A (-s) (matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s))) :=
    ((continuous_matExpCLM A).comp continuous_neg).clm_apply
      ((continuous_matCLM.comp hcont).clm_apply (continuous_trajAt hτ δx))
  exact hc.intervalIntegrable a b

/-- Linearized Volterra operator $\delta x \mapsto \left(t \mapsto \int_0^t e^{(t-s)A} g'(x(s))
\delta x(s)\,ds\right)$ as a continuous linear operator on $X = C([0, \tau]; \mathbb{R}^n)$. -/
noncomputable def periodicVolterraLinearCLM {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) : TrajSpace n τ →L[ℝ] TrajSpace n τ := by
  classical
  exact if hcont : Continuous (fun s ↦ g' (trajAt hτ x s)) then
    LinearMap.mkContinuous
      { toFun := fun δx ↦
          volterraForcingTraj hτ A (fun s ↦ matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s))
        map_add' := fun δx₁ δx₂ ↦ by
          apply ContinuousMap.ext; intro t
          rw [volterraForcingTraj_apply_of_integrableOn hτ A
              (integrableOn_matCLM_g'_trajAt hτ hcont (δx₁ + δx₂)),
            ContinuousMap.add_apply,
            volterraForcingTraj_apply_of_integrableOn hτ A
              (integrableOn_matCLM_g'_trajAt hτ hcont δx₁),
            volterraForcingTraj_apply_of_integrableOn hτ A
              (integrableOn_matCLM_g'_trajAt hτ hcont δx₂)]
          have h1 := intervalIntegrable_exp_matCLM_g'_trajAt hτ A hcont δx₁ (t : ℝ) 0 (t : ℝ)
          have h2 := intervalIntegrable_exp_matCLM_g'_trajAt hτ A hcont δx₂ (t : ℝ) 0 (t : ℝ)
          rw [← intervalIntegral.integral_add h1 h2]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          simp [trajAt_add, map_add]
        map_smul' := fun c δx ↦ by
          apply ContinuousMap.ext; intro t
          rw [volterraForcingTraj_apply_of_integrableOn hτ A
              (integrableOn_matCLM_g'_trajAt hτ hcont (c • δx)),
            RingHom.id_apply, ContinuousMap.smul_apply,
            volterraForcingTraj_apply_of_integrableOn hτ A
              (integrableOn_matCLM_g'_trajAt hτ hcont δx),
            ← intervalIntegral.integral_smul c]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          simp [trajAt_smul, map_smul] }
      (τ * (sSup ((fun s ↦ ‖matExp A s‖) '' Set.Icc (-τ) τ)) *
        (sSup ((fun s ↦ ‖g' (trajAt hτ x s)‖) '' Set.Icc 0 τ)))
      (fun δx ↦ by
        let K₁ := sSup ((fun s ↦ ‖matExp A s‖) '' Set.Icc (-τ) τ)
        let K₂ := sSup ((fun s ↦ ‖g' (trajAt hτ x s)‖) '' Set.Icc 0 τ)
        have hbdd₁ : BddAbove ((fun s ↦ ‖matExp A s‖) '' Set.Icc (-τ) τ) :=
          (isCompact_Icc.image (continuous_matExp A).norm).bddAbove
        have hbdd₂ : BddAbove ((fun s ↦ ‖g' (trajAt hτ x s)‖) '' Set.Icc 0 τ) :=
          (isCompact_Icc.image hcont.norm).bddAbove
        have hK₁0 : 0 ≤ K₁ :=
          le_csSup_of_le hbdd₁ ⟨0, ⟨by linarith, hτ⟩, rfl⟩ (norm_nonneg _)
        have hK₂0 : 0 ≤ K₂ :=
          le_csSup_of_le hbdd₂ ⟨0, Set.left_mem_Icc.mpr hτ, rfl⟩ (norm_nonneg _)
        have hC0 : 0 ≤ τ * K₁ * K₂ * ‖δx‖ := by positivity
        refine (ContinuousMap.norm_le _ hC0).mpr fun t ↦ ?_
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [volterraForcingTraj_apply_of_integrableOn hτ A
          (integrableOn_matCLM_g'_trajAt hτ hcont δx)]
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have htτ : (t : ℝ) ≤ τ := t.2.2
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (C := K₁ * K₂ * ‖δx‖) (a := (0 : ℝ)) (b := (t : ℝ)) fun s hs ↦ by
            rw [Set.uIoc_of_le ht0] at hs
            have hs_mem : s ∈ Set.Icc 0 τ := ⟨le_of_lt hs.1, hs.2.trans htτ⟩
            have hts_mem : (t : ℝ) - s ∈ Set.Icc (-τ) τ :=
              ⟨by linarith [hs.2, ht0], by linarith [hs.1, htτ]⟩
            have h1 : ‖matExpCLM A ((t : ℝ) - s)‖ ≤ K₁ := by
              rw [norm_matExpCLM]
              exact le_csSup hbdd₁ ⟨(t : ℝ) - s, hts_mem, rfl⟩
            have h2 : ‖matCLM (g' (trajAt hτ x s))‖ ≤ K₂ := by
              rw [norm_matCLM]
              exact le_csSup hbdd₂ ⟨s, hs_mem, rfl⟩
            calc ‖matExpCLM A ((t : ℝ) - s) (matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s))‖
                ≤ ‖matExpCLM A ((t : ℝ) - s)‖ *
                    ‖matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s)‖ :=
                  (matExpCLM A ((t : ℝ) - s)).le_opNorm _
              _ ≤ K₁ * (‖matCLM (g' (trajAt hτ x s))‖ * ‖trajAt hτ δx s‖) :=
                  mul_le_mul h1 ((matCLM (g' (trajAt hτ x s))).le_opNorm _)
                    (norm_nonneg _) hK₁0
              _ ≤ K₁ * (K₂ * ‖δx‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul h2 (norm_trajAt_le hτ δx s) (norm_nonneg _) hK₂0) hK₁0
              _ = K₁ * K₂ * ‖δx‖ := by ring
        rw [sub_zero, abs_of_nonneg ht0] at hle
        calc ‖∫ s in (0 : ℝ)..(t : ℝ),
              matExpCLM A ((t : ℝ) - s) (matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s))‖
            ≤ K₁ * K₂ * ‖δx‖ * (t : ℝ) := hle
          _ ≤ K₁ * K₂ * ‖δx‖ * τ :=
              mul_le_mul_of_nonneg_left htτ (by positivity)
          _ = τ * K₁ * K₂ * ‖δx‖ := by ring)
  else 0

theorem periodicVolterraLinearCLM_apply_of_continuous {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (δx : TrajSpace n τ) :
    periodicVolterraLinearCLM hτ A g' x δx =
      volterraForcingTraj hτ A (fun s ↦ matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s)) := by
  unfold periodicVolterraLinearCLM
  rw [dite_eq_left_of_eq_true (eq_true hcont)]
  rfl

theorem periodicVolterraLinearCLM_apply_eval {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (δx : TrajSpace n τ) (t : TimeInterval τ) :
    periodicVolterraLinearCLM hτ A g' x δx t =
      ∫ s in (0 : ℝ)..(t : ℝ),
        matExpCLM A ((t : ℝ) - s) (matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s)) := by
  rw [periodicVolterraLinearCLM_apply_of_continuous hτ A hcont δx,
    volterraForcingTraj_apply_of_integrableOn hτ A (integrableOn_matCLM_g'_trajAt hτ hcont δx)]

theorem periodicVolterraLinearCLM_apply_of_continuousOn {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hg' : ContinuousOn g' (Set.range x))
    (δx : TrajSpace n τ) (t : TimeInterval τ) :
    periodicVolterraLinearCLM hτ A g' x δx t =
      ∫ s in (0 : ℝ)..(t : ℝ),
        matExpCLM A ((t : ℝ) - s) (matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s)) :=
  periodicVolterraLinearCLM_apply_eval hτ A (continuous_g'_trajAt_of_continuousOn hτ hg') δx t

/-- Linearized periodic initial value functional $c'_x : X \to \mathbb{R}^n$ from equation (2.8):
$c'_x(\delta x) = (e^{-\tau A} - I)^{-1} \int_0^\tau e^{-sA} g'(x(s)) \delta x(s)\,ds$. -/
noncomputable def periodicConstDerivCLM {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) : TrajSpace n τ →L[ℝ] StateVec n :=
  (matCLM (matExp A (-τ) - 1)⁻¹).comp
    ((matExpCLM A (-τ)).comp
      ((evalTrajCLM (finalTime hτ)).comp (periodicVolterraLinearCLM hτ A g' x)))

theorem periodicConstDerivCLM_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) :
    periodicConstDerivCLM hτ A g' x =
      (matCLM (matExp A (-τ) - 1)⁻¹).comp
        ((matExpCLM A (-τ)).comp
          ((evalTrajCLM (finalTime hτ)).comp (periodicVolterraLinearCLM hτ A g' x))) := by rfl

theorem periodicConstDerivCLM_apply {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (δx : TrajSpace n τ) :
    periodicConstDerivCLM hτ A g' x δx =
      matCLM (matExp A (-τ) - 1)⁻¹
        (∫ s in (0 : ℝ)..τ,
          matExpCLM A (-s) (matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s))) := by
  simp only [periodicConstDerivCLM, ContinuousLinearMap.comp_apply, evalTrajCLM_apply,
    periodicVolterraLinearCLM_apply_eval hτ A hcont, coe_finalTime]
  congr 1
  have hint := intervalIntegrable_exp_matCLM_g'_trajAt hτ A hcont δx τ 0 τ
  rw [← (matExpCLM A (-τ)).intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← matExpCLM_add_apply, show -τ + (τ - s) = -s by ring]

/-- Fréchet derivative $\mathcal{F}'(x) : X \to X$ of the periodic Picard operator from (2.6) and
(2.8): $\mathcal{F}'(x)(\delta x)(t) = e^{tA} c'_x(\delta x) + \int_0^t e^{(t-s)A} g'(x(s))
\delta x(s)\,ds$. -/
noncomputable def periodicPicardDerivCLM {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) : TrajSpace n τ →L[ℝ] TrajSpace n τ :=
  (expTrajCLM A).comp (periodicConstDerivCLM hτ A g' x) + periodicVolterraLinearCLM hτ A g' x

theorem periodicPicardDerivCLM_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) :
    periodicPicardDerivCLM hτ A g' x =
      (expTrajCLM A).comp (periodicConstDerivCLM hτ A g' x) +
        periodicVolterraLinearCLM hτ A g' x := by rfl

/-- Fréchet derivative $P'(x) = \mathcal{F}'(x) - I : X \to X$ of the periodic defect operator
$P(x) = \mathcal{F}(x) - x$. -/
noncomputable def periodicDefectDerivCLM {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) : TrajSpace n τ →L[ℝ] TrajSpace n τ :=
  periodicPicardDerivCLM hτ A g' x - ContinuousLinearMap.id ℝ (TrajSpace n τ)

theorem periodicDefectDerivCLM_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) :
    periodicDefectDerivCLM hτ A g' x =
      periodicPicardDerivCLM hτ A g' x - ContinuousLinearMap.id ℝ (TrajSpace n τ) := by rfl

/-- **Equation (3.4)**: the linearized equation $P'(x)\delta x = \delta y$ is
equivalent to $c'_x(\delta x) + \int_0^t e^{-sA} g'(x(s)) \delta x(s)\,ds - e^{-tA} \delta x(t) =
e^{-tA} \delta y(t)$ for all $t \in [0, \tau]$. -/
theorem periodicDefectDerivCLM_eq_iff_exp_neg {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (δx δy : TrajSpace n τ) :
    periodicDefectDerivCLM hτ A g' x δx = δy ↔
      ∀ t : TimeInterval τ,
        periodicConstDerivCLM hτ A g' x δx +
          (∫ s in (0 : ℝ)..(t : ℝ),
            matExpCLM A (-s) (matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s))) -
          matExpCLM A (-(t : ℝ)) (δx t) =
          matExpCLM A (-(t : ℝ)) (δy t) := by
  have hpoint : ∀ t : TimeInterval τ,
      matExpCLM A (-(t : ℝ)) (periodicDefectDerivCLM hτ A g' x δx t) =
        periodicConstDerivCLM hτ A g' x δx +
          (∫ s in (0 : ℝ)..(t : ℝ),
            matExpCLM A (-s) (matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s))) -
          matExpCLM A (-(t : ℝ)) (δx t) := fun t ↦ by
    simp only [periodicDefectDerivCLM, periodicPicardDerivCLM, sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousMap.sub_apply,
      ContinuousMap.add_apply, expTrajCLM_apply, periodicVolterraLinearCLM_apply_eval hτ A hcont,
      map_sub, map_add, matExpCLM_neg_apply_self]
    congr 2
    have hint := intervalIntegrable_exp_matCLM_g'_trajAt hτ A hcont δx (t : ℝ) 0 (t : ℝ)
    rw [← (matExpCLM A (-(t : ℝ))).intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← matExpCLM_add_apply, show -(t : ℝ) + ((t : ℝ) - s) = -s by ring]
  rw [ContinuousMap.ext_iff]
  refine forall_congr' fun t ↦ ?_
  rw [← hpoint t]
  constructor
  · intro h; rw [h]
  · intro h
    have h' := congrArg (matExpCLM A (t : ℝ)) h
    simpa using h'

/-! ### Fundamental Matrix $\Phi_x(t)$ (3.6) and Lemma 3.1 -/

/-- Time-varying generator $A + g'(x(t))$ of the homogeneous variational equation (3.6). -/
noncomputable def variationalGenerator {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A + g' (trajAt hτ x t)

theorem variationalGenerator_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) (t : ℝ) :
    variationalGenerator hτ A g' x t = A + g' (trajAt hτ x t) := by rfl

private lemma continuous_variationalGenerator {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s))) :
    Continuous (variationalGenerator hτ A g' x) :=
  continuous_const.add hcont

/-- Fundamental matrix $\Phi_x(t) \in \mathrm{Mat}(n \times n, \mathbb{R})$ solving the Cauchy
problem (3.6): $\Phi_x(0) = I$, $\dot{\Phi}_x(t) = (A + g'(x(t))) \Phi_x(t)$. -/
noncomputable def fundamentalMatrix {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ltvStateTransition (variationalGenerator hτ A g' x) t 0

theorem fundamentalMatrix_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) (t : ℝ) :
    fundamentalMatrix hτ A g' x t =
      ltvStateTransition (variationalGenerator hτ A g' x) t 0 := by rfl

@[simp]
theorem fundamentalMatrix_zero {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) :
    fundamentalMatrix hτ A g' x 0 = 1 :=
  ltvStateTransition_zero_zero (variationalGenerator hτ A g' x)

theorem continuous_fundamentalMatrix {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s))) :
    Continuous (fundamentalMatrix hτ A g' x) :=
  continuous_ltvStateTransition (continuous_variationalGenerator hτ A hcont) 0

theorem hasDerivAt_fundamentalMatrix {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s))) (t : ℝ) :
    HasDerivAt (fundamentalMatrix hτ A g' x)
      ((A + g' (trajAt hτ x t)) * fundamentalMatrix hτ A g' x t) t :=
  hasDerivAt_ltvStateTransition (continuous_variationalGenerator hτ A hcont) t 0

theorem isUnit_fundamentalMatrix {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s))) (t : ℝ) :
    IsUnit (fundamentalMatrix hτ A g' x t) :=
  isUnit_ltvStateTransition (continuous_variationalGenerator hτ A hcont) t 0

theorem inv_fundamentalMatrix {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s))) (t : ℝ) :
    (fundamentalMatrix hτ A g' x t)⁻¹ =
      ltvStateTransition (variationalGenerator hτ A g' x) 0 t :=
  inv_ltvStateTransition (continuous_variationalGenerator hτ A hcont) t 0

theorem fundamentalMatrix_mul_inv {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s))) (t : ℝ) :
    fundamentalMatrix hτ A g' x t * (fundamentalMatrix hτ A g' x t)⁻¹ = 1 := by
  rw [inv_fundamentalMatrix hτ A hcont t, fundamentalMatrix_def]
  exact ltvStateTransition_mul_swap_eq_one
    (continuous_variationalGenerator hτ A hcont) t 0

theorem inv_mul_fundamentalMatrix {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s))) (t : ℝ) :
    (fundamentalMatrix hτ A g' x t)⁻¹ * fundamentalMatrix hτ A g' x t = 1 := by
  rw [inv_fundamentalMatrix hτ A hcont t, fundamentalMatrix_def]
  exact ltvStateTransition_mul_swap_eq_one
    (continuous_variationalGenerator hτ A hcont) 0 t

theorem continuous_inv_fundamentalMatrix {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s))) :
    Continuous (fun t ↦ (fundamentalMatrix hτ A g' x t)⁻¹) := by
  have heq : (fun t ↦ (fundamentalMatrix hτ A g' x t)⁻¹) =
      fun t ↦ ltvStateTransition (variationalGenerator hτ A g' x) 0 t :=
    funext (inv_fundamentalMatrix hτ A hcont)
  rw [heq]
  exact continuous_ltvStateTransition_right
    (continuous_variationalGenerator hτ A hcont) 0

theorem hasDerivAt_inv_fundamentalMatrix {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s))) (t : ℝ) :
    HasDerivAt (fun s ↦ (fundamentalMatrix hτ A g' x s)⁻¹)
      (-((fundamentalMatrix hτ A g' x t)⁻¹ * (A + g' (trajAt hτ x t)))) t := by
  have heq : (fun s ↦ (fundamentalMatrix hτ A g' x s)⁻¹) =
      fun s ↦ ltvStateTransition (variationalGenerator hτ A g' x) 0 s :=
    funext (inv_fundamentalMatrix hτ A hcont)
  rw [heq, inv_fundamentalMatrix hτ A hcont t]
  exact hasDerivAt_ltvStateTransition_right
    (continuous_variationalGenerator hτ A hcont) 0 t

/-- Exponential bound function $\phi_L(t) = \sqrt{n} e^{(\|A\| + L) t}$ from equation (3.10). -/
noncomputable def phiLBound (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (L t : ℝ) : ℝ :=
  Real.sqrt n * Real.exp ((‖A‖ + L) * t)

theorem phiLBound_def (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (L t : ℝ) :
    phiLBound n A L t = Real.sqrt n * Real.exp ((‖A‖ + L) * t) := by rfl

theorem phiLBound_nonneg (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (L t : ℝ) :
    0 ≤ phiLBound n A L t :=
  mul_nonneg (Real.sqrt_nonneg n) (Real.exp_nonneg _)

@[simp]
theorem phiLBound_zero (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (L : ℝ) :
    phiLBound n A L 0 = Real.sqrt n := by
  simp [phiLBound]

theorem phiLBound_mono {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {L t₁ t₂ : ℝ}
    (hL : 0 ≤ L) (ht : t₁ ≤ t₂) :
    phiLBound n A L t₁ ≤ phiLBound n A L t₂ := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg n)
  exact mul_le_mul_of_nonneg_left ht (add_nonneg (norm_nonneg A) hL)

/-- **Equation (3.10)**: $\phi_L(t) / \sqrt{n} = e^{(\|A\| + L) t}$ for $n > 0$. -/
theorem phiLBound_div_sqrt {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (L t : ℝ) :
    phiLBound n A L t / Real.sqrt n = Real.exp ((‖A‖ + L) * t) := by
  rw [phiLBound]
  have hne : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn)
  exact mul_div_cancel_left₀ _ hne

private lemma norm_one_matrix_le_one (n : ℕ) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  rw [← norm_matCLM (1 : Matrix (Fin n) (Fin n) ℝ), matCLM_one]
  exact ContinuousLinearMap.norm_id_le

private lemma norm_one_matrix_le_sqrt (n : ℕ) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : Subsingleton (Matrix (Fin 0) (Fin 0) ℝ) := inferInstance
    rw [Subsingleton.elim (1 : Matrix (Fin 0) (Fin 0) ℝ) 0, norm_zero,
      Nat.cast_zero, Real.sqrt_zero]
  · refine (norm_one_matrix_le_one n).trans ?_
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)

private lemma norm_matrix_le_phiLBound_of_hasDerivAt {n : ℕ} {τ L : ℝ}
    (hL : 0 ≤ L) (A : Matrix (Fin n) (Fin n) ℝ)
    {Ψ Ψ' : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hΨ0 : Ψ 0 = 1) (hΨ_cont : Continuous Ψ) (hΨ'_cont : Continuous Ψ')
    (hderiv : ∀ s, HasDerivAt Ψ (Ψ' s) s)
    (hbnd : ∀ s ∈ Set.Icc 0 τ, ‖Ψ' s‖ ≤ (‖A‖ + L) * ‖Ψ s‖)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    ‖Ψ t‖ ≤ phiLBound n A L t := by
  have hle : ∀ s ∈ Set.Icc 0 τ,
      ‖Ψ s‖ ≤ Real.sqrt n + ∫ r in (0 : ℝ)..s, (‖A‖ + L) * ‖Ψ r‖ := fun s hs ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hderiv r) (hΨ'_cont.intervalIntegrable 0 s)
    have hΨs : Ψ s = 1 + ∫ r in (0 : ℝ)..s, Ψ' r := by
      rw [hftc, hΨ0, add_sub_cancel]
    calc ‖Ψ s‖
        = ‖(1 : Matrix (Fin n) (Fin n) ℝ) + ∫ r in (0 : ℝ)..s, Ψ' r‖ := by rw [hΨs]
      _ ≤ ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + ‖∫ r in (0 : ℝ)..s, Ψ' r‖ := norm_add_le _ _
      _ ≤ Real.sqrt n + ∫ r in (0 : ℝ)..s, ‖Ψ' r‖ :=
          add_le_add (norm_one_matrix_le_sqrt n)
            (intervalIntegral.norm_integral_le_integral_norm hs.1)
      _ ≤ Real.sqrt n + ∫ r in (0 : ℝ)..s, (‖A‖ + L) * ‖Ψ r‖ := by
          refine add_le_add le_rfl ?_
          refine intervalIntegral.integral_mono_on hs.1
            (hΨ'_cont.norm.intervalIntegrable 0 s)
            ((continuous_const.mul hΨ_cont.norm).intervalIntegrable 0 s) fun r hr ↦ ?_
          exact hbnd r ⟨hr.1, hr.2.trans hs.2⟩
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (u := fun s ↦ ‖Ψ s‖) (k := fun _ ↦ ‖A‖ + L) (a := 0) (b := τ) (C := Real.sqrt n)
    hΨ_cont.norm.continuousOn continuousOn_const.integrableOn_Icc
    (Filter.Eventually.of_forall fun _ ↦ add_nonneg (norm_nonneg A) hL)
    hle t ht
  rw [phiLBound]
  have hint_eq : (∫ _ in (0 : ℝ)..t, (‖A‖ + L)) = (‖A‖ + L) * t := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rwa [hint_eq] at hgron

/-- **Lemma 3.1 (`\label{lemma_X}`, first estimate in (3.10))**:
$\|\Phi_x(t)\| \le \phi_L(t)$ for all $t \in [0, \tau]$. -/
theorem norm_fundamentalMatrix_le_phiLBound {n : ℕ} {τ L : ℝ} (hτ : 0 ≤ τ) (hL : 0 ≤ L)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hbnd : ∀ s ∈ Set.Icc 0 τ, ‖g' (trajAt hτ x s)‖ ≤ L)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    ‖fundamentalMatrix hτ A g' x t‖ ≤ phiLBound n A L t := by
  refine norm_matrix_le_phiLBound_of_hasDerivAt hL A
    (Ψ' := fun s ↦ (A + g' (trajAt hτ x s)) * fundamentalMatrix hτ A g' x s)
    (fundamentalMatrix_zero hτ A g' x)
    (continuous_fundamentalMatrix hτ A hcont)
    ((continuous_const.add hcont).mul (continuous_fundamentalMatrix hτ A hcont))
    (hasDerivAt_fundamentalMatrix hτ A hcont)
    (fun s hs ↦ ?_) ht
  calc ‖(A + g' (trajAt hτ x s)) * fundamentalMatrix hτ A g' x s‖
      ≤ ‖A + g' (trajAt hτ x s)‖ * ‖fundamentalMatrix hτ A g' x s‖ := norm_mul_le _ _
    _ ≤ (‖A‖ + L) * ‖fundamentalMatrix hτ A g' x s‖ :=
        mul_le_mul_of_nonneg_right
          ((norm_add_le _ _).trans (add_le_add le_rfl (hbnd s hs)))
          (norm_nonneg _)

/-- **Lemma 3.1 (`\label{lemma_X}`, second estimate in (3.10))**:
$\|\Phi_x^{-1}(t)\| \le \phi_L(t)$ for all $t \in [0, \tau]$. -/
theorem norm_inv_fundamentalMatrix_le_phiLBound {n : ℕ} {τ L : ℝ} (hτ : 0 ≤ τ) (hL : 0 ≤ L)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hbnd : ∀ s ∈ Set.Icc 0 τ, ‖g' (trajAt hτ x s)‖ ≤ L)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    ‖(fundamentalMatrix hτ A g' x t)⁻¹‖ ≤ phiLBound n A L t := by
  refine norm_matrix_le_phiLBound_of_hasDerivAt hL A
    (Ψ' := fun s ↦ -((fundamentalMatrix hτ A g' x s)⁻¹ * (A + g' (trajAt hτ x s))))
    (by simp)
    (continuous_inv_fundamentalMatrix hτ A hcont)
    (((continuous_inv_fundamentalMatrix hτ A hcont).mul (continuous_const.add hcont)).neg)
    (hasDerivAt_inv_fundamentalMatrix hτ A hcont)
    (fun s hs ↦ ?_) ht
  rw [norm_neg]
  calc ‖(fundamentalMatrix hτ A g' x s)⁻¹ * (A + g' (trajAt hτ x s))‖
      ≤ ‖(fundamentalMatrix hτ A g' x s)⁻¹‖ * ‖A + g' (trajAt hτ x s)‖ := norm_mul_le _ _
    _ ≤ ‖(fundamentalMatrix hτ A g' x s)⁻¹‖ * (‖A‖ + L) :=
        mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (add_le_add le_rfl (hbnd s hs)))
          (norm_nonneg _)
    _ = (‖A‖ + L) * ‖(fundamentalMatrix hτ A g' x s)⁻¹‖ := mul_comm _ _

/-! ### Matrix $M_x$ (3.9), Constant $R_\tau$ (3.11), and Lemma 3.2 -/

/-- Resolvent norm constant $R_\tau = \|(e^{-\tau A} - I)^{-1}\|$ from equation (3.11). -/
noncomputable def resolventNormR {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) : ℝ :=
  ‖(matExp A (-τ) - 1)⁻¹‖

theorem resolventNormR_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) :
    resolventNormR A τ = ‖(matExp A (-τ) - 1)⁻¹‖ := by rfl

theorem resolventNormR_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) :
    0 ≤ resolventNormR A τ :=
  norm_nonneg _

/-- Neumann series threshold $S = \frac{\sqrt{n} M L R_\tau (e^{(\|A\|+L+\omega)\tau}-1)}
{\|A\|+L+\omega}$ from assumption $(A5)$. -/
noncomputable def neumannThresholdS (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (τ M L ω : ℝ) : ℝ :=
  (Real.sqrt n * M * L * resolventNormR A τ * (Real.exp ((‖A‖ + L + ω) * τ) - 1)) /
    (‖A‖ + L + ω)

theorem neumannThresholdS_def (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (τ M L ω : ℝ) :
    neumannThresholdS n A τ M L ω =
      (Real.sqrt n * M * L * resolventNormR A τ * (Real.exp ((‖A‖ + L + ω) * τ) - 1)) /
        (‖A‖ + L + ω) := by rfl

theorem neumannThresholdS_nonneg (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) {τ M L ω : ℝ}
    (hτ : 0 ≤ τ) (hM : 0 ≤ M) (hL : 0 ≤ L) (hω : 0 < ω) :
    0 ≤ neumannThresholdS n A τ M L ω := by
  rw [neumannThresholdS]
  have hc : 0 < ‖A‖ + L + ω := by linarith [norm_nonneg A]
  have hexp : 0 ≤ Real.exp ((‖A‖ + L + ω) * τ) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hc.le hτ))
  have hR : 0 ≤ resolventNormR A τ := resolventNormR_nonneg A τ
  positivity

/-- Auxiliary matrix $B = (e^{-\tau A} - I)^{-1} \int_0^\tau e^{-tA} g'(x(t)) \Phi_x(t)\,dt$
from the Appendix proof of Lemma 3.2. -/
noncomputable def variationalAuxMatrix {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) : Matrix (Fin n) (Fin n) ℝ :=
  (matExp A (-τ) - 1)⁻¹ *
    ∫ t in (0 : ℝ)..τ, matExp A (-t) * g' (trajAt hτ x t) * fundamentalMatrix hτ A g' x t

theorem variationalAuxMatrix_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) :
    variationalAuxMatrix hτ A g' x =
      (matExp A (-τ) - 1)⁻¹ *
        ∫ t in (0 : ℝ)..τ,
          matExp A (-t) * g' (trajAt hτ x t) * fundamentalMatrix hτ A g' x t := by rfl

/-- Variational matrix $M_x = (e^{-\tau A} - I)^{-1} \int_0^\tau e^{-tA} g'(x(t)) \Phi_x(t)\,dt - I$
from equation (3.9). -/
noncomputable def variationalMatrix {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) : Matrix (Fin n) (Fin n) ℝ :=
  variationalAuxMatrix hτ A g' x - 1

theorem variationalMatrix_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) :
    variationalMatrix hτ A g' x = variationalAuxMatrix hτ A g' x - 1 := by rfl

private lemma integral_exp_mul_const {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ t in a..b, Real.exp (c * t)) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ Real.exp (c * s) / c) (Real.exp (c * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have h2 := (h1.exp).div_const c
    simpa [mul_div_cancel_right₀ _ hc] using h2
  have hint : IntervalIntegrable (fun t ↦ Real.exp (c * t)) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, sub_div]

/-- Appendix bound under $(A1)$ and $(A2)$:
$\|B\| \le R_\tau M L \int_0^\tau e^{\omega t} \phi_L(t)\,dt = S$. -/
theorem norm_variationalAuxMatrix_le_neumannThresholdS {n : ℕ} {τ M L ω : ℝ}
    (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hM : 1 ≤ M) (hω : 0 < ω)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA1 : HasNonresonantPeriod A τ)
    (hexp : ∀ t ∈ Set.Icc (-τ) τ, ‖matExp A t‖ ≤ M * Real.exp (ω * |t|))
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {x : TrajSpace n τ}
    (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hbnd : ∀ s ∈ Set.Icc 0 τ, ‖g' (trajAt hτ x s)‖ ≤ L) :
    ‖variationalAuxMatrix hτ A g' x‖ ≤ neumannThresholdS n A τ M L ω := by
  have hM0 : 0 ≤ M := by linarith
  have hc_pos : 0 < ‖A‖ + L + ω := by linarith [norm_nonneg A]
  have hint_cont : Continuous
      (fun t ↦ matExp A (-t) * g' (trajAt hτ x t) * fundamentalMatrix hτ A g' x t) :=
    (((continuous_matExp A).comp continuous_neg).mul hcont).mul
      (continuous_fundamentalMatrix hτ A hcont)
  have hpoint : ∀ t ∈ Set.Icc 0 τ,
      ‖matExp A (-t) * g' (trajAt hτ x t) * fundamentalMatrix hτ A g' x t‖ ≤
        (Real.sqrt n * M * L) * Real.exp ((‖A‖ + L + ω) * t) := fun t ht ↦ by
    have hnt : -t ∈ Set.Icc (-τ) τ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 : ‖matExp A (-t)‖ ≤ M * Real.exp (ω * t) := by
      simpa [abs_neg, abs_of_nonneg ht.1] using hexp (-t) hnt
    have h2 : ‖g' (trajAt hτ x t)‖ ≤ L := hbnd t ht
    have h3 : ‖fundamentalMatrix hτ A g' x t‖ ≤ phiLBound n A L t :=
      norm_fundamentalMatrix_le_phiLBound hτ hL A hcont hbnd ht
    calc ‖matExp A (-t) * g' (trajAt hτ x t) * fundamentalMatrix hτ A g' x t‖
        ≤ ‖matExp A (-t) * g' (trajAt hτ x t)‖ * ‖fundamentalMatrix hτ A g' x t‖ :=
          norm_mul_le _ _
      _ ≤ (‖matExp A (-t)‖ * ‖g' (trajAt hτ x t)‖) * ‖fundamentalMatrix hτ A g' x t‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (M * Real.exp (ω * t) * L) * phiLBound n A L t :=
          mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3
            (norm_nonneg _) (by positivity)
      _ = (Real.sqrt n * M * L) * (Real.exp ((‖A‖ + L) * t) * Real.exp (ω * t)) := by
          rw [phiLBound]; ring
      _ = (Real.sqrt n * M * L) * Real.exp ((‖A‖ + L + ω) * t) := by
          rw [← Real.exp_add]; ring_nf
  have hint_le : ‖∫ t in (0 : ℝ)..τ,
      matExp A (-t) * g' (trajAt hτ x t) * fundamentalMatrix hτ A g' x t‖ ≤
        (Real.sqrt n * M * L) *
          ((Real.exp ((‖A‖ + L + ω) * τ) - 1) / (‖A‖ + L + ω)) := by
    calc ‖∫ t in (0 : ℝ)..τ,
          matExp A (-t) * g' (trajAt hτ x t) * fundamentalMatrix hτ A g' x t‖
        ≤ ∫ t in (0 : ℝ)..τ,
            ‖matExp A (-t) * g' (trajAt hτ x t) * fundamentalMatrix hτ A g' x t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hτ
      _ ≤ ∫ t in (0 : ℝ)..τ, (Real.sqrt n * M * L) * Real.exp ((‖A‖ + L + ω) * t) :=
          intervalIntegral.integral_mono_on hτ (hint_cont.norm.intervalIntegrable 0 τ)
            ((continuous_const.mul
              (Real.continuous_exp.comp
                (continuous_const.mul continuous_id))).intervalIntegrable 0 τ)
            hpoint
      _ = (Real.sqrt n * M * L) *
            ((Real.exp ((‖A‖ + L + ω) * τ) - 1) / (‖A‖ + L + ω)) := by
          rw [intervalIntegral.integral_const_mul, integral_exp_mul_const hc_pos.ne' 0 τ,
            mul_zero, Real.exp_zero]
  have hunit : IsUnit (matExp A (-τ) - 1).det :=
    isUnit_iff_ne_zero.mpr (hasNonresonantPeriod_iff.mp hA1)
  have hB_mul : (matExp A (-τ) - 1) * variationalAuxMatrix hτ A g' x =
      ∫ t in (0 : ℝ)..τ,
        matExp A (-t) * g' (trajAt hτ x t) * fundamentalMatrix hτ A g' x t := by
    rw [variationalAuxMatrix, ← mul_assoc, Matrix.mul_nonsing_inv _ hunit, one_mul]
  calc ‖variationalAuxMatrix hτ A g' x‖
      = ‖(matExp A (-τ) - 1)⁻¹ *
          ((matExp A (-τ) - 1) * variationalAuxMatrix hτ A g' x)‖ := by
        rw [← mul_assoc, Matrix.nonsing_inv_mul _ hunit, one_mul]
    _ = ‖(matExp A (-τ) - 1)⁻¹ *
          ∫ t in (0 : ℝ)..τ,
            matExp A (-t) * g' (trajAt hτ x t) * fundamentalMatrix hτ A g' x t‖ := by
        rw [hB_mul]
    _ ≤ resolventNormR A τ *
          ‖∫ t in (0 : ℝ)..τ,
            matExp A (-t) * g' (trajAt hτ x t) * fundamentalMatrix hτ A g' x t‖ :=
        norm_mul_le _ _
    _ ≤ resolventNormR A τ *
          ((Real.sqrt n * M * L) *
            ((Real.exp ((‖A‖ + L + ω) * τ) - 1) / (‖A‖ + L + ω))) :=
        mul_le_mul_of_nonneg_left hint_le (resolventNormR_nonneg A τ)
    _ = neumannThresholdS n A τ M L ω := by
        rw [neumannThresholdS]; ring

/-- **Lemma 3.2 (Neumann series convergence)**: under $(A1)$, $(A2)$, and $(A5)$ ($S < 1$), the
Neumann series $\sum_{k=0}^\infty B^k$ for $B = \mathrm{variationalAuxMatrix}$ is summable. -/
theorem summable_pow_variationalAuxMatrix {n : ℕ} {τ M L ω : ℝ}
    (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hM : 1 ≤ M) (hω : 0 < ω)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA1 : HasNonresonantPeriod A τ)
    (hexp : ∀ t ∈ Set.Icc (-τ) τ, ‖matExp A t‖ ≤ M * Real.exp (ω * |t|))
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {x : TrajSpace n τ}
    (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hbnd : ∀ s ∈ Set.Icc 0 τ, ‖g' (trajAt hτ x s)‖ ≤ L)
    (hS : neumannThresholdS n A τ M L ω < 1) :
    Summable (fun k : ℕ ↦ (variationalAuxMatrix hτ A g' x) ^ k) :=
  summable_geometric_of_norm_lt_one
    ((norm_variationalAuxMatrix_le_neumannThresholdS
      hτ hL hM hω A hA1 hexp hcont hbnd).trans_lt hS)

private lemma variationalMatrix_mul_neg_tsum {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) (hB : ‖variationalAuxMatrix hτ A g' x‖ < 1) :
    variationalMatrix hτ A g' x * (-∑' k : ℕ, (variationalAuxMatrix hτ A g' x) ^ k) = 1 := by
  have h1 := mul_neg_geom_series (variationalAuxMatrix hτ A g' x) hB
  calc variationalMatrix hτ A g' x * (-∑' k : ℕ, (variationalAuxMatrix hτ A g' x) ^ k)
      = (1 - variationalAuxMatrix hτ A g' x) * ∑' k : ℕ, (variationalAuxMatrix hτ A g' x) ^ k := by
        rw [variationalMatrix]; noncomm_ring
    _ = 1 := h1

/-- **Lemma 3.2 (`\label{lemma_Y}`, nonsingularity of $M_x$)**: under $(A1)$, $(A2)$, and $(A5)$
($S < 1$), $\det(M_x) \neq 0$. -/
theorem det_variationalMatrix_ne_zero {n : ℕ} {τ M L ω : ℝ}
    (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hM : 1 ≤ M) (hω : 0 < ω)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA1 : HasNonresonantPeriod A τ)
    (hexp : ∀ t ∈ Set.Icc (-τ) τ, ‖matExp A t‖ ≤ M * Real.exp (ω * |t|))
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {x : TrajSpace n τ}
    (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hbnd : ∀ s ∈ Set.Icc 0 τ, ‖g' (trajAt hτ x s)‖ ≤ L)
    (hS : neumannThresholdS n A τ M L ω < 1) :
    (variationalMatrix hτ A g' x).det ≠ 0 := by
  have hB : ‖variationalAuxMatrix hτ A g' x‖ < 1 :=
    (norm_variationalAuxMatrix_le_neumannThresholdS hτ hL hM hω A hA1 hexp hcont hbnd).trans_lt hS
  have hmul := variationalMatrix_mul_neg_tsum hτ A g' x hB
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact left_ne_zero_of_mul_eq_one hdet

/-- **Lemma 3.2 (`\label{lemma_Y}`, invertibility of $M_x$)**: under $(A1)$, $(A2)$, and $(A5)$
($S < 1$), $M_x$ is a unit in $\mathrm{Mat}(n \times n, \mathbb{R})$. -/
theorem isUnit_variationalMatrix {n : ℕ} {τ M L ω : ℝ}
    (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hM : 1 ≤ M) (hω : 0 < ω)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA1 : HasNonresonantPeriod A τ)
    (hexp : ∀ t ∈ Set.Icc (-τ) τ, ‖matExp A t‖ ≤ M * Real.exp (ω * |t|))
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {x : TrajSpace n τ}
    (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hbnd : ∀ s ∈ Set.Icc 0 τ, ‖g' (trajAt hτ x s)‖ ≤ L)
    (hS : neumannThresholdS n A τ M L ω < 1) :
    IsUnit (variationalMatrix hτ A g' x) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_variationalMatrix_ne_zero hτ hL hM hω A hA1 hexp hcont hbnd hS))

/-- **Appendix equation (A.1)**: under $(A1)$, $(A2)$, and $(A5)$ ($S < 1$),
$M_x^{-1} = -(I - B)^{-1} = -\sum_{k=0}^\infty B^k$. -/
theorem inv_variationalMatrix_eq_neg_tsum {n : ℕ} {τ M L ω : ℝ}
    (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hM : 1 ≤ M) (hω : 0 < ω)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA1 : HasNonresonantPeriod A τ)
    (hexp : ∀ t ∈ Set.Icc (-τ) τ, ‖matExp A t‖ ≤ M * Real.exp (ω * |t|))
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {x : TrajSpace n τ}
    (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hbnd : ∀ s ∈ Set.Icc 0 τ, ‖g' (trajAt hτ x s)‖ ≤ L)
    (hS : neumannThresholdS n A τ M L ω < 1) :
    (variationalMatrix hτ A g' x)⁻¹ = -∑' k : ℕ, (variationalAuxMatrix hτ A g' x) ^ k := by
  have hB : ‖variationalAuxMatrix hτ A g' x‖ < 1 :=
    (norm_variationalAuxMatrix_le_neumannThresholdS hτ hL hM hω A hA1 hexp hcont hbnd).trans_lt hS
  exact Matrix.inv_eq_right_inv (variationalMatrix_mul_neg_tsum hτ A g' x hB)

/-- **Lemma 3.2 (`\label{lemma_Y}`, norm bound on $M_x^{-1}$)**: under $(A1)$, $(A2)$, and $(A5)$
($S < 1$), $\|M_x^{-1}\| \le \frac{1}{1 - S}$. -/
theorem norm_inv_variationalMatrix_le {n : ℕ} {τ M L ω : ℝ}
    (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hM : 1 ≤ M) (hω : 0 < ω)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA1 : HasNonresonantPeriod A τ)
    (hexp : ∀ t ∈ Set.Icc (-τ) τ, ‖matExp A t‖ ≤ M * Real.exp (ω * |t|))
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {x : TrajSpace n τ}
    (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hbnd : ∀ s ∈ Set.Icc 0 τ, ‖g' (trajAt hτ x s)‖ ≤ L)
    (hS : neumannThresholdS n A τ M L ω < 1) :
    ‖(variationalMatrix hτ A g' x)⁻¹‖ ≤ 1 / (1 - neumannThresholdS n A τ M L ω) := by
  let B := variationalAuxMatrix hτ A g' x
  let S := neumannThresholdS n A τ M L ω
  have hBS : ‖B‖ ≤ S :=
    norm_variationalAuxMatrix_le_neumannThresholdS hτ hL hM hω A hA1 hexp hcont hbnd
  have hB1 : ‖B‖ < 1 := hBS.trans_lt hS
  have hS0 : 0 ≤ S := (norm_nonneg B).trans hBS
  have hpow : ∀ k : ℕ, ‖B ^ k‖ ≤ S ^ k := fun k ↦ by
    rcases k with _ | m
    · simpa using norm_one_matrix_le_one n
    · exact (norm_pow_le' B (Nat.succ_pos m)).trans
        (pow_le_pow_left₀ (norm_nonneg B) hBS (m + 1))
  rw [inv_variationalMatrix_eq_neg_tsum hτ hL hM hω A hA1 hexp hcont hbnd hS, norm_neg]
  calc ‖∑' k : ℕ, B ^ k‖
      ≤ ∑' k : ℕ, ‖B ^ k‖ :=
        norm_tsum_le_tsum_norm (summable_norm_geometric_of_norm_lt_one hB1)
    _ ≤ ∑' k : ℕ, S ^ k :=
        (summable_norm_geometric_of_norm_lt_one hB1).tsum_le_tsum hpow
          (summable_geometric_of_lt_one hS0 hS)
    _ = 1 / (1 - S) := by
        rw [tsum_geometric_of_lt_one hS0 hS, one_div]

end Papers.arxiv_2401_00310
