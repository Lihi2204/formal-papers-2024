module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ales Wodecki, Jakub Marecek, Vyacheslav
   Kungurtsev, Pavel Eichler, Georgios Korpas, Philip Intallura, "Spectral Methods for Quantum
   Optimal Control: Artificial Boundary Conditions", arXiv:2403.14436 (v1),
   https://arxiv.org/abs/2403.14436v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14436.StructuredControls
public import Papers.arxiv_2403_14436.TransparentBC

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact

/-!
# Direct and Spectral Formulations of the Quantum Optimal Control Problem

Formalization of Sections 3 and 4 of Wodecki, Marecek, Kungurtsev, Eichler, Korpas, and Intallura,
*Spectral Methods for Quantum Optimal Control: Artificial Boundary Conditions*
(`arXiv:2403.14436v1`) under standard Lean axioms: direct cost, controllability reduction,
semi-spectral counterexamples,
regularized Bromwich inversion, and spectral cost.

## Main declarations

- `Papers.arxiv_2403_14436.controlEffortCost`,
  `Papers.arxiv_2403_14436.directObjective`,
  `Papers.arxiv_2403_14436.directObjective_nonneg`
- `Papers.arxiv_2403_14436.paperExteriorTraceLaplace`,
  `Papers.arxiv_2403_14436.paperExteriorTraceLaplace_left_counterexample`,
  `Papers.arxiv_2403_14436.repairedExteriorTraceLaplace`,
  `Papers.arxiv_2403_14436.repairedExteriorTraceLaplace_memLp`
- `Papers.arxiv_2403_14436.IsDirectAdmissible`,
  `Papers.arxiv_2403_14436.IsExactTargetAdmissible`,
  `Papers.arxiv_2403_14436.directObjective_eq_controlEffort_of_exactTarget`,
  `Papers.arxiv_2403_14436.sInf_directObjective_exactTarget_eq`
- `Papers.arxiv_2403_14436.paperSemiSpectralInterior_initial_counterexample`,
  `Papers.arxiv_2403_14436.paperSemiSpectralFarField_zero_counterexample`
- `Papers.arxiv_2403_14436.semiSpectralObjective`,
  `Papers.arxiv_2403_14436.regularizedBromwichInv`,
  `Papers.arxiv_2403_14436.oneSidedLaplace_regularizedBromwichInv_eq`,
  `Papers.arxiv_2403_14436.regularizedBromwichInv_oneSidedLaplace_eq`,
  `Papers.arxiv_2403_14436.repairedSemiSpectralObjective`,
  `Papers.arxiv_2403_14436.repairedSemiSpectralObjective_eq_semiSpectralObjective_of_zero_init`,
  `Papers.arxiv_2403_14436.IsRepairedSemiSpectralAdmissible`,
  `Papers.arxiv_2403_14436.directAdmissible_implies_semiSpectralAdmissible`,
  `Papers.arxiv_2403_14436.HasInteriorLaplaceDecay`,
  `Papers.arxiv_2403_14436.repairedSemiSpectralObjective_eq_directObjective`,
  `Papers.arxiv_2403_14436.sInf_repairedSemiSpectralObjective_eq_sInf_directObjective`
- `Papers.arxiv_2403_14436.spectralControlEffortCost`,
  `Papers.arxiv_2403_14436.fullySpectralObjective`,
  `Papers.arxiv_2403_14436.fullySpectralObjective_const_target_eq`,
  `Papers.arxiv_2403_14436.fullySpectralObjective_nonneg`,
  `Papers.arxiv_2403_14436.exists_direct_and_semiSpectral_admissible_witness`

## Source correspondence

- `main.tex` (`arXiv:2403.14436v1`, Sections 3 and 4):
  - Section 3: `controlEffortCost`, `directObjective`,
    `directObjective_nonneg`, `IsDirectAdmissible`, `IsExactTargetAdmissible`,
    `directObjective_eq_controlEffort_of_exactTarget`, `sInf_directObjective_exactTarget_eq`.
  - Section 3: `paperExteriorTraceLaplace`,
    `paperExteriorTraceLaplace_left_counterexample`, `repairedExteriorTraceLaplace`,
    `repairedExteriorTraceLaplace_memLp`.
  - Section 4:
    `paperSemiSpectralInterior_initial_counterexample`,
    `paperSemiSpectralFarField_zero_counterexample`, `semiSpectralObjective`,
    `regularizedBromwichInv`, `repairedSemiSpectralObjective`, `IsRepairedSemiSpectralAdmissible`,
    `directAdmissible_implies_semiSpectralAdmissible`,
    `repairedSemiSpectralObjective_eq_directObjective`,
    `sInf_repairedSemiSpectralObjective_eq_sInf_directObjective`,
    `exists_direct_and_semiSpectral_admissible_witness`.
  - Section 4 (fully spectral problem, eq. (4.2)): `spectralControlEffortCost`,
    `fullySpectralObjective`, `fullySpectralObjective_const_target_eq`,
    `fullySpectralObjective_nonneg`.

## Formalization Notes

- In `main.tex` (`arXiv:2403.14436v1`), Section 3, eq.
  (`\label{g_def}`, p. 6) defines $g(\eta) = e^{-\sqrt{-is + V_r}(x - x_r)} \widehat{v}(x_r, s)$
  globally for $w = \mathcal{L}^{-1}(g(\eta))$ on $\{x_l, x_r\} \times \mathbb{R}_0^+$, which
  fails to match $\widehat{v}(x_l, s)$ at $x = x_l < x_r$ (when $\widehat{v}(x_l, s) =
  \widehat{v}(x_r, s) \ne 0$, $\mathrm{Re}(s) > 0$) and fails $L^2(\Omega_l)$ integrability
  (`paperExteriorTraceLaplace_left_counterexample`). Repaired by the piecewise outgoing trace
  formula `repairedExteriorTraceLaplace` (`repairedExteriorTraceLaplace_memLp`).
- In Section 4, eq. (`\label{semi-spectral-problem}`, p. 7) omits the initial-value term
  $-i\psi_{\mathrm{ini}}$ from $is\widehat{v} + \partial_x^2\widehat{v} - i\psi_{\mathrm{ini}} =
  \mathcal{L}(V(\eta)v)$, imposes the incompatible constraint
  $\widehat{v} = \frac{1}{s}\psi_{\mathrm{ini}}$
  (`paperSemiSpectralInterior_initial_counterexample`), and writes
  $\lim_{|x|\to 0} \widehat{w} = 0$ instead of $\lim_{|x|\to \infty} \widehat{w} = 0$
  (`paperSemiSpectralFarField_zero_counterexample`). Repaired via `IsRepairedSemiSpectralAdmissible`
  and `regularizedBromwichInv`.
-/

public section
namespace Papers.arxiv_2403_14436
open Complex Filter MeasureTheory PaleyWiener Set Topology

/-! ### 1. Control Effort and Direct Optimization Cost Functional -/

/-- Spacetime $L^q$ control effort under product Lebesgue measure. -/
noncomputable def controlEffortCost (q : ℕ) (μ : ℝ → ℝ) (η : ℝ → ℝ → ℝ) : ℝ :=
  ∫ r : ℝ × ℝ in univ ×ˢ Ici (0 : ℝ), (μ (η r.1 r.2)) ^ q
/-- Definitional unfolding of `controlEffortCost`. -/
lemma controlEffortCost_def (q : ℕ) (μ : ℝ → ℝ) (η : ℝ → ℝ → ℝ) :
    controlEffortCost q μ η = ∫ r : ℝ × ℝ in univ ×ˢ Ici (0 : ℝ), (μ (η r.1 r.2)) ^ q := by
  rfl

/-- Direct time-domain quantum optimal control cost functional. -/
noncomputable def directObjective (x_l x_r α β T : ℝ) (p q : ℕ) (ψ_bar : ℝ → ℂ) (μ : ℝ → ℝ)
    (η : ℝ → ℝ → ℝ) (v : ℝ → ℝ → ℂ) : ℝ :=
  (α / (p : ℝ)) * (∫ x in interiorDomain x_l x_r, ‖v x T - ψ_bar x‖ ^ p) +
    (β / (q : ℝ)) * controlEffortCost q μ η
/-- Definitional unfolding of `directObjective`. -/
lemma directObjective_def (x_l x_r α β T : ℝ) (p q : ℕ) (ψ_bar : ℝ → ℂ) (μ : ℝ → ℝ)
    (η : ℝ → ℝ → ℝ) (v : ℝ → ℝ → ℂ) : directObjective x_l x_r α β T p q ψ_bar μ η v =
      (α / (p : ℝ)) * (∫ x in interiorDomain x_l x_r, ‖v x T - ψ_bar x‖ ^ p) +
        (β / (q : ℝ)) * controlEffortCost q μ η := by
  rfl
/-- Nonnegativity of `directObjective` for $\alpha, \beta \ge 0$ and $\mu \ge 0$. -/
theorem directObjective_nonneg {x_l x_r α β T : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (p q : ℕ)
    (ψ_bar : ℝ → ℂ) {μ : ℝ → ℝ} (hμ : ∀ u, 0 ≤ μ u) (η : ℝ → ℝ → ℝ) (v : ℝ → ℝ → ℂ) :
    0 ≤ directObjective x_l x_r α β T p q ψ_bar μ η v := by
  rw [directObjective_def, controlEffortCost_def]
  exact add_nonneg (mul_nonneg (div_nonneg hα (Nat.cast_nonneg p))
    (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) p)) (mul_nonneg
      (div_nonneg hβ (Nat.cast_nonneg q)) (integral_nonneg fun r ↦ pow_nonneg (hμ (η r.1 r.2)) q))

/-! ### 2. Exterior Trace Laplace Formula: Left-Ray Counterexample and Piecewise Repair -/

/-- Single-branch right-ray exterior trace Laplace formula. -/
noncomputable def paperExteriorTraceLaplace (V_r : ℝ) (vHat : ℝ → ℂ → ℂ) (x_r x : ℝ)
    (s : ℂ) : ℂ :=
  Complex.exp (-PDE.schrodingerDispersionRoot s V_r * ((x - x_r : ℝ) : ℂ)) * vHat x_r s
/-- Function-level unfolding of `paperExteriorTraceLaplace`. -/
lemma paperExteriorTraceLaplace_def (V_r : ℝ) (vHat : ℝ → ℂ → ℂ) :
    paperExteriorTraceLaplace V_r vHat = fun x_r x s ↦
      Complex.exp (-PDE.schrodingerDispersionRoot s V_r * ((x - x_r : ℝ) : ℂ)) * vHat x_r s := by
  rfl
/-- Pointwise evaluation of `paperExteriorTraceLaplace`. -/
@[simp, grind =] lemma paperExteriorTraceLaplace_apply (V_r : ℝ) (vHat : ℝ → ℂ → ℂ) (x_r x : ℝ)
    (s : ℂ) : paperExteriorTraceLaplace V_r vHat x_r x s =
      Complex.exp (-PDE.schrodingerDispersionRoot s V_r * ((x - x_r : ℝ) : ℂ)) * vHat x_r s := by
  rfl
/-- Counterexample refuting `paperExteriorTraceLaplace` at $x_l$ and on $\Omega_l$. -/
theorem paperExteriorTraceLaplace_left_counterexample {x_l x_r : ℝ} (hxlr : x_l < x_r) {s : ℂ}
    (hs : 0 < s.re) (V_r : ℝ) {vHat : ℝ → ℂ → ℂ} (hv : vHat x_r s ≠ 0) :
    (vHat x_l s = vHat x_r s → paperExteriorTraceLaplace V_r vHat x_r x_l s ≠ vHat x_l s) ∧
    ¬ MemLp (fun x ↦ paperExteriorTraceLaplace V_r vHat x_r x s) 2
      (volume.restrict (leftExteriorDomain x_l)) := by
  set lam : ℂ := PDE.schrodingerDispersionRoot s V_r
  have hlam : 0 < lam.re := PDE.re_schrodingerDispersionRoot_pos hs V_r
  refine ⟨fun hsym heq ↦ ?_, ?_⟩
  · have hn : ‖paperExteriorTraceLaplace V_r vHat x_r x_l s‖ = ‖vHat x_r s‖ := by rw [heq, hsym]
    rw [paperExteriorTraceLaplace_apply, norm_mul, Complex.norm_exp,
      show (-lam * ((x_l - x_r : ℝ) : ℂ)).re = lam.re * (x_r - x_l) by
        simp only [mul_re, neg_re, neg_im, ofReal_re, ofReal_im, mul_zero, sub_zero]; ring] at hn
    nlinarith [Real.one_lt_exp_iff.mpr (mul_pos hlam (sub_pos.mpr hxlr)), norm_pos_iff.mpr hv]
  · rw [leftExteriorDomain_def, show (fun x : ℝ ↦ paperExteriorTraceLaplace V_r vHat x_r x s) =
        fun x : ℝ ↦ (0 : ℂ) * Complex.exp (lam * x) +
          (Complex.exp (lam * x_r) * vHat x_r s) * Complex.exp (-lam * x) by
      ext x; simp only [paperExteriorTraceLaplace_apply, zero_mul, zero_add]
      rw [show -lam * ((x - x_r : ℝ) : ℂ) = lam * x_r + -lam * x by push_cast; ring,
        Complex.exp_add]; ring]
    exact (PDE.memLp_Iio_cexp_add_iff hlam x_l).not.mpr (mul_ne_zero (Complex.exp_ne_zero _) hv)

/-- Repaired piecewise outgoing exterior Laplace trace formula. -/
noncomputable def repairedExteriorTraceLaplace (x_l x_r V_l V_r : ℝ) (vHat : ℝ → ℂ → ℂ)
    (x : ℝ) (s : ℂ) : ℂ :=
  if x_r ≤ x then repairedRightExteriorLaplace (vHat x_r s) V_r s x_r x
  else if x ≤ x_l then repairedLeftExteriorLaplace (vHat x_l s) V_l s x_l x else 0
/-- Definitional unfolding of `repairedExteriorTraceLaplace`. -/
lemma repairedExteriorTraceLaplace_def (x_l x_r V_l V_r : ℝ) (vHat : ℝ → ℂ → ℂ) (x : ℝ) (s : ℂ) :
    repairedExteriorTraceLaplace x_l x_r V_l V_r vHat x s =
      if x_r ≤ x then repairedRightExteriorLaplace (vHat x_r s) V_r s x_r x
      else if x ≤ x_l then repairedLeftExteriorLaplace (vHat x_l s) V_l s x_l x else 0 := by
  rfl
private lemma repairedExteriorTraceLaplace_of_ge_right {x_l x_r x : ℝ} (hx : x_r ≤ x)
    (V_l V_r : ℝ) (vHat : ℝ → ℂ → ℂ) (s : ℂ) :
    repairedExteriorTraceLaplace x_l x_r V_l V_r vHat x s =
      repairedRightExteriorLaplace (vHat x_r s) V_r s x_r x := by
  rw [repairedExteriorTraceLaplace_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
private lemma repairedExteriorTraceLaplace_of_le_left {x_l x_r x : ℝ} (hxlr : x_l < x_r)
    (hx : x ≤ x_l) (V_l V_r : ℝ) (vHat : ℝ → ℂ → ℂ) (s : ℂ) :
    repairedExteriorTraceLaplace x_l x_r V_l V_r vHat x s =
      repairedLeftExteriorLaplace (vHat x_l s) V_l s x_l x := by
  rw [repairedExteriorTraceLaplace_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (hx.trans_lt hxlr)),
    ite_eq_left_iff.mpr fun h ↦ absurd hx h]
/-- Evaluation of `repairedExteriorTraceLaplace` at $x = x_r$. -/
@[simp, grind =] lemma repairedExteriorTraceLaplace_right (x_l x_r V_l V_r : ℝ) (vHat : ℝ → ℂ → ℂ)
    (s : ℂ) : repairedExteriorTraceLaplace x_l x_r V_l V_r vHat x_r s = vHat x_r s := by
  rw [repairedExteriorTraceLaplace_of_ge_right le_rfl, repairedRightExteriorLaplace_apply]; simp
/-- Evaluation of `repairedExteriorTraceLaplace` at $x = x_l$ when $x_l < x_r$. -/
lemma repairedExteriorTraceLaplace_left {x_l x_r : ℝ} (hxlr : x_l < x_r) (V_l V_r : ℝ)
    (vHat : ℝ → ℂ → ℂ) (s : ℂ) :
    repairedExteriorTraceLaplace x_l x_r V_l V_r vHat x_l s = vHat x_l s := by
  rw [repairedExteriorTraceLaplace_of_le_left hxlr le_rfl, repairedLeftExteriorLaplace_apply]
  simp
/-- Outgoing $L^2$ radiation membership of `repairedExteriorTraceLaplace`. -/
theorem repairedExteriorTraceLaplace_memLp {x_l x_r : ℝ} (hxlr : x_l < x_r) {s : ℂ}
    (hs : 0 < s.re) (V_l V_r : ℝ) (vHat : ℝ → ℂ → ℂ) :
    MemLp (fun x ↦ repairedExteriorTraceLaplace x_l x_r V_l V_r vHat x s) 2
        (volume.restrict (rightExteriorDomain x_r)) ∧
      MemLp (fun x ↦ repairedExteriorTraceLaplace x_l x_r V_l V_r vHat x s) 2
        (volume.restrict (leftExteriorDomain x_l)) :=
  ⟨rightExteriorDomain_def x_r ▸ (repairedRightExteriorLaplace_memLp_and_deriv hs V_r x_r
      (vHat x_r s)).1.ae_eq ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦
      (repairedExteriorTraceLaplace_of_ge_right (mem_Ioi.mp hx).le V_l V_r vHat s).symm),
    leftExteriorDomain_def x_l ▸ (repairedLeftExteriorLaplace_memLp_and_deriv hs V_l x_l
      (vHat x_l s)).1.ae_eq ((ae_restrict_mem measurableSet_Iio).mono fun _ hx ↦
      (repairedExteriorTraceLaplace_of_le_left hxlr (mem_Iio.mp hx).le V_l V_r vHat s).symm)⟩

/-! ### 3. Direct Admissibility and Exact-Target Controllability Reduction -/

/-- Direct time-domain admissibility of $(\eta, v, w)$. -/
def IsDirectAdmissible (x_l x_r V_l V_r σ : ℝ) (V_map : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (C_set : Set (ℝ → ℝ → ℝ)) (ψ_ini : ℝ → ℂ) (η : ℝ → ℝ → ℝ) (v w : ℝ → ℝ → ℂ) : Prop :=
  η ∈ C_set ∧ IsReducedInteriorTBC x_l x_r V_l V_r σ (V_map η) ψ_ini v ∧
  (∀ x ∈ exteriorDomain x_l x_r, ∀ t ∈ Ioi (0 : ℝ),
    I * deriv (w x) t + deriv (fun y ↦ deriv (fun z ↦ w z t) y) x = (V_map η x t : ℂ) * w x t) ∧
  (∀ xb ∈ ({x_l, x_r} : Set ℝ), ∀ t ∈ Ioi (0 : ℝ), w xb t = bromwichHalfPlane σ
    (repairedExteriorTraceLaplace x_l x_r V_l V_r (fun y z ↦ oneSidedLaplace (v y) z) xb) t) ∧
  (∀ t ∈ Ioi (0 : ℝ), Tendsto (fun x ↦ w x t) (cocompact ℝ) (nhds 0)) ∧
  (∀ x ∈ exteriorDomain x_l x_r, w x 0 = 0)
/-- Unfolding characterization of `IsDirectAdmissible`. -/
@[simp, grind =] theorem isDirectAdmissible_iff {x_l x_r V_l V_r σ : ℝ}
    {V_map : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {C_set : Set (ℝ → ℝ → ℝ)} {ψ_ini : ℝ → ℂ} {η : ℝ → ℝ → ℝ}
    {v w : ℝ → ℝ → ℂ} : IsDirectAdmissible x_l x_r V_l V_r σ V_map C_set ψ_ini η v w ↔
      η ∈ C_set ∧ IsReducedInteriorTBC x_l x_r V_l V_r σ (V_map η) ψ_ini v ∧
      (∀ x ∈ exteriorDomain x_l x_r, ∀ t ∈ Ioi (0 : ℝ),
        I * deriv (w x) t + deriv (fun y ↦ deriv (fun z ↦ w z t) y) x =
          (V_map η x t : ℂ) * w x t) ∧
      (∀ xb ∈ ({x_l, x_r} : Set ℝ), ∀ t ∈ Ioi (0 : ℝ), w xb t = bromwichHalfPlane σ
        (repairedExteriorTraceLaplace x_l x_r V_l V_r (fun y z ↦ oneSidedLaplace (v y) z) xb) t) ∧
      (∀ t ∈ Ioi (0 : ℝ), Tendsto (fun x ↦ w x t) (cocompact ℝ) (nhds 0)) ∧
      (∀ x ∈ exteriorDomain x_l x_r, w x 0 = 0) := Iff.rfl

/-- Exact-target direct admissibility on $\Omega_{\mathrm{in}}$ at terminal time $T$. -/
def IsExactTargetAdmissible (x_l x_r V_l V_r σ : ℝ) (V_map : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (C_set : Set (ℝ → ℝ → ℝ)) (ψ_ini : ℝ → ℂ) (T : ℝ) (ψ_bar : ℝ → ℂ) (η : ℝ → ℝ → ℝ)
    (v w : ℝ → ℝ → ℂ) : Prop :=
  IsDirectAdmissible x_l x_r V_l V_r σ V_map C_set ψ_ini η v w ∧
  ∀ x ∈ interiorDomain x_l x_r, v x T = ψ_bar x
/-- Unfolding characterization of `IsExactTargetAdmissible`. -/
@[simp, grind =] theorem isExactTargetAdmissible_iff {x_l x_r V_l V_r σ : ℝ}
    {V_map : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {C_set : Set (ℝ → ℝ → ℝ)} {ψ_ini : ℝ → ℂ} {T : ℝ}
    {ψ_bar : ℝ → ℂ} {η : ℝ → ℝ → ℝ} {v w : ℝ → ℝ → ℂ} :
    IsExactTargetAdmissible x_l x_r V_l V_r σ V_map C_set ψ_ini T ψ_bar η v w ↔
      IsDirectAdmissible x_l x_r V_l V_r σ V_map C_set ψ_ini η v w ∧
      ∀ x ∈ interiorDomain x_l x_r, v x T = ψ_bar x := Iff.rfl
/-- Reduction of `directObjective` to control effort under exact terminal matching ($p \ge 1$). -/
theorem directObjective_eq_controlEffort_of_exactTarget {x_l x_r V_l V_r σ : ℝ} (α β T : ℝ)
    {p : ℕ} (hp : 1 ≤ p) (q : ℕ) {V_map : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {C_set : Set (ℝ → ℝ → ℝ)}
    {ψ_ini ψ_bar : ℝ → ℂ} (μ : ℝ → ℝ) {η : ℝ → ℝ → ℝ} {v w : ℝ → ℝ → ℂ}
    (hexact : IsExactTargetAdmissible x_l x_r V_l V_r σ V_map C_set ψ_ini T ψ_bar η v w) :
    directObjective x_l x_r α β T p q ψ_bar μ η v = (β / (q : ℝ)) * controlEffortCost q μ η := by
  rw [directObjective_def, setIntegral_congr_fun (isOpen_interiorDomain x_l x_r).measurableSet
    (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
      simp [(isExactTargetAdmissible_iff.mp hexact).2 x hx, zero_pow (by omega : p ≠ 0)]]
  rw [integral_zero, mul_zero, zero_add]
/-- Infimum equivalence under exact controllability for $p \ge 1$. -/
theorem sInf_directObjective_exactTarget_eq (x_l x_r V_l V_r σ α β T : ℝ) {p : ℕ} (hp : 1 ≤ p)
    (q : ℕ) (V_map : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (C_set : Set (ℝ → ℝ → ℝ))
    (ψ_ini ψ_bar : ℝ → ℂ) (μ : ℝ → ℝ) :
    sInf {c : ℝ | ∃ η v w, IsExactTargetAdmissible x_l x_r V_l V_r σ V_map C_set ψ_ini T ψ_bar
      η v w ∧ c = directObjective x_l x_r α β T p q ψ_bar μ η v} =
    sInf {c : ℝ | ∃ η v w, IsExactTargetAdmissible x_l x_r V_l V_r σ V_map C_set ψ_ini T ψ_bar
      η v w ∧ c = (β / (q : ℝ)) * controlEffortCost q μ η} := by
  congr 1; ext c; constructor <;> rintro ⟨η, v, w, hadm, rfl⟩
  · exact ⟨η, v, w, hadm, directObjective_eq_controlEffort_of_exactTarget α β T hp q μ hadm⟩
  · exact ⟨η, v, w, hadm,
      (directObjective_eq_controlEffort_of_exactTarget α β T hp q μ hadm).symm⟩

/-! ### 4. Source Discrepancies in the Printed Semi-Spectral Problem -/

private lemma hasDerivAt_cexp_const_mul_real (c : ℂ) (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
  exact hlin.cexp.congr_deriv (by ring)
private lemma oneSidedLaplace_cexp_neg_I {s : ℂ} (hs : 0 < s.re) :
    oneSidedLaplace (fun t : ℝ ↦ Complex.exp (-I * t)) s = (s + I)⁻¹ := by
  have h := oneSidedLaplace_exp_neg (s := s + I - 1) (by simp; linarith)
  rw [show s + I - 1 + 1 = s + I by ring] at h
  exact (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring).trans h

/-- Standing-wave counterexample refuting omitted $-i\psi_{\mathrm{ini}}$ and
$\widehat{v} = \psi_{\mathrm{ini}}/s$. -/
theorem paperSemiSpectralInterior_initial_counterexample :
    let v : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp (-I * t) * Complex.sin x
    let ψ_ini : ℝ → ℂ := fun x ↦ Complex.sin x
    (∀ x : ℝ, ∀ t ∈ Ioi (0 : ℝ),
      I * deriv (v x) t + deriv (fun y ↦ deriv (fun z ↦ v z t) y) x = 0) ∧
    (∀ x : ℝ, v x 0 = ψ_ini x) ∧
    (I * (1 : ℂ) * oneSidedLaplace (v (Real.pi / 2)) 1 +
        deriv (deriv (fun y ↦ oneSidedLaplace (v y) 1)) (Real.pi / 2) ≠
      oneSidedLaplace (fun t ↦ (0 : ℂ) * v (Real.pi / 2) t) 1) ∧
    (oneSidedLaplace (v (Real.pi / 2)) 1 ≠ (1 / (1 : ℂ)) * ψ_ini (Real.pi / 2)) := by
  intro v ψ_ini
  have hsin : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  refine ⟨fun x t _ ↦ ?_, fun x ↦ by simp [v, ψ_ini], ?_, ?_⟩
  · have ht : deriv (v x) t = -I * Complex.exp (-I * t) * Complex.sin x :=
      ((hasDerivAt_cexp_const_mul_real (-I) t).mul_const (Complex.sin (x : ℂ))).deriv
    have hx1 : deriv (fun z : ℝ ↦ v z t) = fun y : ℝ ↦ Complex.exp (-I * t) * Complex.cos (y : ℂ) :=
      funext fun y : ℝ ↦ (((Complex.hasDerivAt_sin (y : ℂ)).comp_ofReal).const_mul _).deriv
    rw [ht, hx1, show deriv (fun y : ℝ ↦ Complex.exp (-I * t) * Complex.cos (y : ℂ)) x =
        -(Complex.exp (-I * t) * Complex.sin x) by
      convert (((Complex.hasDerivAt_cos (x : ℂ)).comp_ofReal).const_mul _).deriv using 1; ring]
    linear_combination -Complex.I_mul_I * (Complex.exp (-I * t) * Complex.sin x)
  · have hw := PDE.laplace_schrodinger_standingWave_witness (Real.pi / 2) (s := 1) (by norm_num)
    change I * 1 * oneSidedLaplace (v (Real.pi / 2)) 1 +
      deriv (deriv (fun y ↦ oneSidedLaplace (v y) 1)) (Real.pi / 2) -
      I * Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 0 at hw
    rw [hsin, mul_one] at hw
    simp only [zero_mul]
    rw [oneSidedLaplace_const (by norm_num : (0 : ℝ) < (1 : ℂ).re) 0, zero_div]
    exact fun heq ↦ Complex.I_ne_zero (by linear_combination heq - hw)
  · rw [show v (Real.pi / 2) = fun t : ℝ ↦ Complex.exp (-I * t) by
        ext t; dsimp [v]; rw [hsin, mul_one],
      oneSidedLaplace_cexp_neg_I (by norm_num : 0 < (1 : ℂ).re)]
    dsimp [ψ_ini]; rw [hsin, one_div, inv_one, mul_one]
    exact fun h ↦ by have h1 := inv_eq_one.mp h; norm_num [Complex.ext_iff] at h1

/-- Counterexample refuting $\lim_{|x| \to 0} \widehat{w} = 0$ on $x_l = -2 < -1 = x_r$. -/
theorem paperSemiSpectralFarField_zero_counterexample :
    let wHat : ℝ → ℂ := repairedRightExteriorLaplace 1 0 1 (-1)
    (0 : ℝ) ∈ rightExteriorDomain (-1) ∧ Tendsto wHat atTop (nhds 0) ∧
    ¬ Tendsto wHat (nhds 0) (nhds 0) ∧ ¬ Tendsto wHat (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
  intro wHat; set lam : ℂ := PDE.schrodingerDispersionRoot 1 0
  have hlam : 0 < lam.re := PDE.re_schrodingerDispersionRoot_pos (by norm_num) 0
  have hcont : Continuous wHat := by
    rw [show wHat = fun x : ℝ ↦ Complex.exp (-lam * ((x - (-1 : ℝ) : ℝ) : ℂ)) * 1 from
      funext (repairedRightExteriorLaplace_apply 1 0 1 (-1))]; fun_prop
  have hw0 : wHat 0 ≠ 0 := by
    dsimp [wHat]; rw [repairedRightExteriorLaplace_apply, mul_one]; exact exp_ne_zero _
  have hnp : ¬ Tendsto wHat (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := fun h0 ↦
    hw0 (tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h0)
  refine ⟨by simp, ?_, fun h0 ↦ hnp (h0.mono_left nhdsWithin_le_nhds), hnp⟩
  rw [tendsto_zero_iff_norm_tendsto_zero,
    show (fun x : ℝ ↦ ‖wHat x‖) = fun x : ℝ ↦ Real.exp (-lam.re * (x + 1)) by
      ext x; dsimp [wHat]; rw [repairedRightExteriorLaplace_apply, mul_one, Complex.norm_exp]
      congr 1; simp only [mul_re, neg_re, neg_im, ofReal_re, ofReal_im, mul_zero, sub_zero]; ring]
  exact Real.tendsto_exp_atBot.comp
    ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))

/-! ### 5. Regularized Bromwich Inversion and Semi-Spectral Equivalence -/

/-- Literal semi-spectral cost functional using unregularized `bromwichHalfPlane` at time $T$. -/
noncomputable def semiSpectralObjective (x_l x_r σ α β T : ℝ) (p q : ℕ) (ψ_bar : ℝ → ℂ)
    (μ : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (vHat : ℝ → ℂ → ℂ) : ℝ :=
  (α / (p : ℝ)) *
      (∫ x in interiorDomain x_l x_r, ‖bromwichHalfPlane σ (vHat x) T - ψ_bar x‖ ^ p) +
    (β / (q : ℝ)) * controlEffortCost q μ η
/-- Definitional unfolding of `semiSpectralObjective`. -/
lemma semiSpectralObjective_def (x_l x_r σ α β T : ℝ) (p q : ℕ) (ψ_bar : ℝ → ℂ) (μ : ℝ → ℝ)
    (η : ℝ → ℝ → ℝ) (vHat : ℝ → ℂ → ℂ) :
    semiSpectralObjective x_l x_r σ α β T p q ψ_bar μ η vHat =
      (α / (p : ℝ)) *
        (∫ x in interiorDomain x_l x_r, ‖bromwichHalfPlane σ (vHat x) T - ψ_bar x‖ ^ p) +
        (β / (q : ℝ)) * controlEffortCost q μ η := by
  rfl

/-- Initial-value regularized Bromwich inverse Laplace operator. -/
noncomputable def regularizedBromwichInv (σ : ℝ) (ψ₀ : ℂ) (F : ℂ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-(t : ℂ)) * ψ₀ + bromwichHalfPlane σ (fun s ↦ F s - ψ₀ / (s + 1)) t
/-- Definitional unfolding of `regularizedBromwichInv`. -/
lemma regularizedBromwichInv_def (σ : ℝ) (ψ₀ : ℂ) (F : ℂ → ℂ) (t : ℝ) :
    regularizedBromwichInv σ ψ₀ F t =
      Complex.exp (-(t : ℂ)) * ψ₀ + bromwichHalfPlane σ (fun s ↦ F s - ψ₀ / (s + 1)) t := by
  rfl
/-- For $\psi_0 = 0$, `regularizedBromwichInv` coincides with `bromwichHalfPlane`. -/
@[simp, grind =] lemma regularizedBromwichInv_zero_init (σ : ℝ) (F : ℂ → ℂ) (t : ℝ) :
    regularizedBromwichInv σ 0 F t = bromwichHalfPlane σ F t := by
  simp [regularizedBromwichInv_def]
/-- At $t = 0$, `regularizedBromwichInv σ ψ₀ F 0 = ψ₀` when $\sigma_0 < \sigma$. -/
theorem regularizedBromwichInv_zero {σ₀ σ : ℝ} {ψ₀ : ℂ} {F : ℂ → ℂ}
    (hdecay : HasHalfPlaneDecay σ₀ 0 (fun s ↦ F s - ψ₀ / (s + 1))) (hσ : σ₀ < σ) :
    regularizedBromwichInv σ ψ₀ F 0 = ψ₀ := by
  rw [regularizedBromwichInv_def, bromwichHalfPlane_eq_zero_of_nonpos hdecay hσ le_rfl]; simp
/-- Continuity of `regularizedBromwichInv σ ψ₀ F` on $\mathbb{R}$. -/
theorem continuous_regularizedBromwichInv {σ₀ σ : ℝ} {ψ₀ : ℂ} {F : ℂ → ℂ}
    (hdecay : HasHalfPlaneDecay σ₀ 0 (fun s ↦ F s - ψ₀ / (s + 1))) (hσ : σ₀ < σ) :
    Continuous (regularizedBromwichInv σ ψ₀ F) :=
  (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(t : ℂ)) * ψ₀).add
    (continuous_bromwichHalfPlane hdecay hσ)

private lemma integrableOn_cexp_of_exp_bound (u : ℝ → ℂ) (M σ₀ : ℝ) {z : ℂ}
    (hu_cont : ContinuousOn u (Ioi (0 : ℝ)))
    (hu_bound : ∀ t ∈ Ioi (0 : ℝ), ‖u t‖ ≤ M * Real.exp (σ₀ * t)) (hz : σ₀ < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) * u t) (Ioi (0 : ℝ)) := by
  refine ((exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hz)).const_mul M).mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (hu_cont.aestronglyMeasurable measurableSet_Ioi))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  rw [norm_mul, Complex.norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]
  exact (mul_le_mul_of_nonneg_left (hu_bound t ht) (Real.exp_pos _).le).trans_eq
    (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
private lemma integrableOn_cexp_init (ψ₀ : ℂ) {z : ℂ} (hz : -1 < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) * (Complex.exp (-(t : ℂ)) * ψ₀)) (Ioi 0) :=
  integrableOn_cexp_of_exp_bound _ ‖ψ₀‖ (-1) (by fun_prop) (fun t _ ↦ by
    rw [norm_mul, Complex.norm_exp, show (-(t : ℂ)).re = -t by simp, mul_comm]
    exact le_of_eq (by ring_nf)) hz

/-- Unilateral Laplace transform recovery for `regularizedBromwichInv`. -/
theorem oneSidedLaplace_regularizedBromwichInv_eq {σ₀ σ : ℝ} (ψ₀ : ℂ) {F : ℂ → ℂ}
    (hdecay : HasHalfPlaneDecay σ₀ 0 (fun s ↦ F s - ψ₀ / (s + 1))) (hσ : σ₀ < σ) {z : ℂ}
    (hz : max (-1) σ₀ < z.re) : oneSidedLaplace (regularizedBromwichInv σ ψ₀ F) z = F z := by
  obtain ⟨hz1, hz2⟩ := max_lt_iff.mp hz
  have hint2 := (integrableOn_cexp_neg_mul_bromwichHalfPlane hdecay hσ hz2).mono_set
    Ioi_subset_Ici_self
  have h1 : oneSidedLaplace (fun t : ℝ ↦ Complex.exp (-(t : ℂ)) * ψ₀) z = ψ₀ / (z + 1) := by
    rw [show (fun t : ℝ ↦ Complex.exp (-(t : ℂ)) * ψ₀) = ψ₀ • fun t : ℝ ↦ Complex.exp (-(t : ℂ))
        by ext t; simp [mul_comm],
      oneSidedLaplace_smul, oneSidedLaplace_exp_neg hz1, div_eq_mul_inv]
  simp only [oneSidedLaplace_def, regularizedBromwichInv_def, mul_add] at h1 ⊢
  rw [integral_add (integrableOn_cexp_init ψ₀ hz1) hint2, h1,
    integral_Ioi_cexp_neg_mul_bromwichHalfPlane_eq hdecay hσ hz2]; ring

private lemma eqOn_Ioi_of_oneSidedLaplace_eq_clm (L : ℂ →L[ℝ] ℝ) {f g : ℝ → ℂ} {s₀ : ℝ}
    (hf_cont : ContinuousOn f (Ioi (0 : ℝ))) (hg_cont : ContinuousOn g (Ioi (0 : ℝ)))
    (hf_int : ∀ s : ℝ, s₀ ≤ s → IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f t) (Ioi 0))
    (hg_int : ∀ s : ℝ, s₀ ≤ s → IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * g t) (Ioi 0))
    (hlap : ∀ s : ℝ, s₀ ≤ s → oneSidedLaplace f s = oneSidedLaplace g s) :
    EqOn (fun t ↦ L (f t)) (fun t ↦ L (g t)) (Ioi (0 : ℝ)) := by
  have hmul : ∀ (r t : ℝ) (z : ℂ),
      L (Complex.exp (-(r : ℂ) * (t : ℂ)) * z) = Real.exp (-(r * t)) * L z := fun r t z ↦ by
    rw [show -(r : ℂ) * (t : ℂ) = ((-(r * t) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.real_smul, L.map_smul, smul_eq_mul]
  exact eq_of_laplace_eq_of_continuousOn
    (L.continuous.comp_continuousOn hf_cont) (L.continuous.comp_continuousOn hg_cont)
    ((L.integrableOn_comp (hf_int s₀ le_rfl)).congr_fun (fun t _ ↦ hmul s₀ t (f t))
      measurableSet_Ioi)
    ((L.integrableOn_comp (hg_int s₀ le_rfl)).congr_fun (fun t _ ↦ hmul s₀ t (g t))
      measurableSet_Ioi) fun s hs ↦ by
      have heq := congrArg L (hlap s hs); simp only [oneSidedLaplace_def] at heq
      rw [← L.integral_comp_comm (hf_int s hs), ← L.integral_comp_comm (hg_int s hs)] at heq
      exact (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ (hmul s t (f t)).symm).trans
        (heq.trans (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hmul s t (g t)))

/-- Pointwise recovery of a continuous exponentially bounded trajectory $u$ on $(0, \infty)$. -/
theorem regularizedBromwichInv_oneSidedLaplace_eq {u : ℝ → ℂ} {M σ₀ σ : ℝ} (ψ₀ : ℂ)
    (hu_cont : ContinuousOn u (Ioi 0))
    (hu_bound : ∀ t ∈ Ioi (0 : ℝ), ‖u t‖ ≤ M * Real.exp (σ₀ * t))
    (hdecay : HasHalfPlaneDecay σ₀ 0 (fun s ↦ oneSidedLaplace u s - ψ₀ / (s + 1)))
    (hσ : σ₀ < σ) {t : ℝ} (ht : 0 < t) :
    regularizedBromwichInv σ ψ₀ (oneSidedLaplace u) t = u t := by
  let s₀ : ℝ := max (-1) σ₀ + 1
  have hs₀1 : -1 < s₀ := by dsimp [s₀]; linarith [le_max_left (-1) σ₀]
  have hs₀2 : σ₀ < s₀ := by dsimp [s₀]; linarith [le_max_right (-1) σ₀]
  have hreg_int : ∀ s : ℝ, s₀ ≤ s → IntegrableOn (fun r : ℝ ↦ Complex.exp (-s * r) *
      regularizedBromwichInv σ ψ₀ (oneSidedLaplace u) r) (Ioi 0) := fun s hs ↦
    ((integrableOn_cexp_init ψ₀ (z := (s : ℂ)) (by simpa using hs₀1.trans_le hs)).add
      ((integrableOn_cexp_neg_mul_bromwichHalfPlane hdecay hσ
        (z := (s : ℂ)) (by simpa using hs₀2.trans_le hs)).mono_set Ioi_subset_Ici_self)).congr_fun
      (fun r _ ↦ by rw [Pi.add_apply, regularizedBromwichInv_def, mul_add]) measurableSet_Ioi
  have hu_int : ∀ s : ℝ, s₀ ≤ s →
      IntegrableOn (fun r : ℝ ↦ Complex.exp (-s * r) * u r) (Ioi 0) := fun s hs ↦
    integrableOn_cexp_of_exp_bound u M σ₀ (z := (s : ℂ)) hu_cont hu_bound
      (by simpa using hs₀2.trans_le hs)
  have hlap : ∀ s : ℝ, s₀ ≤ s →
      oneSidedLaplace (regularizedBromwichInv σ ψ₀ (oneSidedLaplace u)) s = oneSidedLaplace u s :=
    fun s hs ↦ oneSidedLaplace_regularizedBromwichInv_eq ψ₀ hdecay hσ
      (by simpa using (max_lt hs₀1 hs₀2).trans_le hs)
  have hreg_c := (continuous_regularizedBromwichInv hdecay hσ).continuousOn (s := Ioi 0)
  exact Complex.ext
    (eqOn_Ioi_of_oneSidedLaplace_eq_clm Complex.reCLM hreg_c hu_cont hreg_int hu_int hlap ht)
    (eqOn_Ioi_of_oneSidedLaplace_eq_clm Complex.imCLM hreg_c hu_cont hreg_int hu_int hlap ht)

/-- Repaired semi-spectral cost functional using `regularizedBromwichInv`. -/
noncomputable def repairedSemiSpectralObjective (x_l x_r σ α β T : ℝ) (p q : ℕ)
    (ψ_ini ψ_bar : ℝ → ℂ) (μ : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (vHat : ℝ → ℂ → ℂ) : ℝ :=
  (α / (p : ℝ)) * (∫ x in interiorDomain x_l x_r,
    ‖regularizedBromwichInv σ (ψ_ini x) (vHat x) T - ψ_bar x‖ ^ p) +
    (β / (q : ℝ)) * controlEffortCost q μ η
/-- Definitional unfolding of `repairedSemiSpectralObjective`. -/
lemma repairedSemiSpectralObjective_def (x_l x_r σ α β T : ℝ) (p q : ℕ) (ψ_ini ψ_bar : ℝ → ℂ)
    (μ : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (vHat : ℝ → ℂ → ℂ) :
    repairedSemiSpectralObjective x_l x_r σ α β T p q ψ_ini ψ_bar μ η vHat =
      (α / (p : ℝ)) * (∫ x in interiorDomain x_l x_r,
        ‖regularizedBromwichInv σ (ψ_ini x) (vHat x) T - ψ_bar x‖ ^ p) +
        (β / (q : ℝ)) * controlEffortCost q μ η := by
  rfl
/-- Reduction of `repairedSemiSpectralObjective` when $\psi_{\mathrm{ini}} = 0$. -/
theorem repairedSemiSpectralObjective_eq_semiSpectralObjective_of_zero_init (x_l x_r σ α β T : ℝ)
    (p q : ℕ) {ψ_ini : ℝ → ℂ} (ψ_bar : ℝ → ℂ) (μ : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (vHat : ℝ → ℂ → ℂ)
    (hψ₀ : ∀ x ∈ interiorDomain x_l x_r, ψ_ini x = 0) :
    repairedSemiSpectralObjective x_l x_r σ α β T p q ψ_ini ψ_bar μ η vHat =
      semiSpectralObjective x_l x_r σ α β T p q ψ_bar μ η vHat := by
  rw [repairedSemiSpectralObjective_def, semiSpectralObjective_def]; congr 2
  exact setIntegral_congr_fun (isOpen_interiorDomain x_l x_r).measurableSet
    fun x hx ↦ by rw [hψ₀ x hx, regularizedBromwichInv_zero_init]

/-- Repaired semi-spectral admissibility on $\{s \in \mathbb{C} : \sigma_0 < \mathrm{Re}(s)\}$. -/
def IsRepairedSemiSpectralAdmissible (x_l x_r V_l V_r σ₀ : ℝ) (V_map : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (C_set : Set (ℝ → ℝ → ℝ)) (ψ_ini : ℝ → ℂ) (η : ℝ → ℝ → ℝ) (v w : ℝ → ℝ → ℂ)
    (vHat wHat : ℝ → ℂ → ℂ) : Prop :=
  η ∈ C_set ∧
  (∀ x ∈ interiorDomain x_l x_r, ∀ s : ℂ, σ₀ < s.re →
    I * s * vHat x s + deriv (deriv (fun y ↦ vHat y s)) x - I * ψ_ini x =
      oneSidedLaplace (fun t ↦ (V_map η x t : ℂ) * v x t) s) ∧
  (∀ xb ∈ ({x_l, x_r} : Set ℝ), ∀ s : ℂ, σ₀ < s.re →
    deriv (fun y ↦ vHat y s) xb = tbcBoundarySymbol x_l x_r V_l V_r vHat xb s) ∧
  (∀ x ∈ exteriorDomain x_l x_r, ∀ s : ℂ, σ₀ < s.re →
    I * s * wHat x s + deriv (deriv (fun y ↦ wHat y s)) x =
      oneSidedLaplace (fun t ↦ (V_map η x t : ℂ) * w x t) s) ∧
  (∀ xb ∈ ({x_l, x_r} : Set ℝ), ∀ s : ℂ, σ₀ < s.re →
    wHat xb s = repairedExteriorTraceLaplace x_l x_r V_l V_r vHat xb s) ∧
  (∀ s : ℂ, σ₀ < s.re → Tendsto (fun x ↦ wHat x s) (cocompact ℝ) (nhds 0))
/-- Unfolding characterization of `IsRepairedSemiSpectralAdmissible`. -/
@[simp, grind =] theorem isRepairedSemiSpectralAdmissible_iff {x_l x_r V_l V_r σ₀ : ℝ}
    {V_map : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {C_set : Set (ℝ → ℝ → ℝ)} {ψ_ini : ℝ → ℂ} {η : ℝ → ℝ → ℝ}
    {v w : ℝ → ℝ → ℂ} {vHat wHat : ℝ → ℂ → ℂ} :
    IsRepairedSemiSpectralAdmissible x_l x_r V_l V_r σ₀ V_map C_set ψ_ini η v w vHat wHat ↔
      η ∈ C_set ∧
      (∀ x ∈ interiorDomain x_l x_r, ∀ s : ℂ, σ₀ < s.re →
        I * s * vHat x s + deriv (deriv (fun y ↦ vHat y s)) x - I * ψ_ini x =
          oneSidedLaplace (fun t ↦ (V_map η x t : ℂ) * v x t) s) ∧
      (∀ xb ∈ ({x_l, x_r} : Set ℝ), ∀ s : ℂ, σ₀ < s.re →
        deriv (fun y ↦ vHat y s) xb = tbcBoundarySymbol x_l x_r V_l V_r vHat xb s) ∧
      (∀ x ∈ exteriorDomain x_l x_r, ∀ s : ℂ, σ₀ < s.re →
        I * s * wHat x s + deriv (deriv (fun y ↦ wHat y s)) x =
          oneSidedLaplace (fun t ↦ (V_map η x t : ℂ) * w x t) s) ∧
      (∀ xb ∈ ({x_l, x_r} : Set ℝ), ∀ s : ℂ, σ₀ < s.re →
        wHat xb s = repairedExteriorTraceLaplace x_l x_r V_l V_r vHat xb s) ∧
      (∀ s : ℂ, σ₀ < s.re → Tendsto (fun x ↦ wHat x s) (cocompact ℝ) (nhds 0)) := Iff.rfl

private lemma laplace_pde_of_bounds {U : Set ℝ} (hU : IsOpen U) {u : ℝ → ℝ → ℂ} {V : ℝ → ℝ → ℝ}
    {M σ₀ : ℝ} (hb : HasHalfPlaneSchrodingerBounds U u M σ₀)
    (hpde : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ),
      I * deriv (u x) t + deriv (fun y ↦ deriv (fun z ↦ u z t) y) x = (V x t : ℂ) * u x t)
    {s : ℂ} (hs : σ₀ < s.re) {x : ℝ} (hx : x ∈ U) :
    I * s * oneSidedLaplace (u x) s + deriv (deriv (fun y ↦ oneSidedLaplace (u y) s)) x -
      I * u x 0 = oneSidedLaplace (fun t ↦ (V x t : ℂ) * u x t) s := by
  obtain ⟨hc, hd, hm, hxd, hxxd, h1, h2, h3, h4⟩ := hasHalfPlaneSchrodingerBounds_iff.mp hb
  exact PDE.laplace_schrodinger_pde_eq U hU u _ _ V M σ₀ hc
    (fun y hy t ht ↦ (hd y hy t ht).hasDerivAt) hm hxd
    (fun y hy t ht ↦ (hxxd y hy t ht).hasDerivAt) h1 h2 h3 h4 hpde hs hx

/-- Forward Laplace transformation from `IsDirectAdmissible` to
`IsRepairedSemiSpectralAdmissible`. -/
theorem directAdmissible_implies_semiSpectralAdmissible {x_l x_r V_l V_r σ₀ σ M : ℝ}
    (hxlr : x_l ≤ x_r) (hσ : σ₀ < σ) {U : Set ℝ} (hU : IsOpen U) (hIcc : Icc x_l x_r ⊆ U)
    {V_map : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {C_set : Set (ℝ → ℝ → ℝ)} {ψ_ini : ℝ → ℂ}
    {η : ℝ → ℝ → ℝ} {v w : ℝ → ℝ → ℂ}
    (hadm : IsDirectAdmissible x_l x_r V_l V_r σ V_map C_set ψ_ini η v w)
    (hv_reg : HasHalfPlaneSchrodingerBounds U v M σ₀)
    (hw_reg : HasHalfPlaneSchrodingerBounds (exteriorDomain x_l x_r) w M σ₀)
    (hf_decay : ∀ xb ∈ ({x_l, x_r} : Set ℝ), HasHalfPlaneDecay σ₀ 0
      (tbcBoundarySymbol x_l x_r V_l V_r (fun y z ↦ oneSidedLaplace (v y) z) xb))
    (hg_decay : ∀ xb ∈ ({x_l, x_r} : Set ℝ), HasHalfPlaneDecay σ₀ 0
      (repairedExteriorTraceLaplace x_l x_r V_l V_r (fun y z ↦ oneSidedLaplace (v y) z) xb)) :
    IsRepairedSemiSpectralAdmissible x_l x_r V_l V_r σ₀ V_map C_set ψ_ini η v w
      (fun y s ↦ oneSidedLaplace (v y) s) (fun y s ↦ oneSidedLaplace (w y) s) := by
  obtain ⟨hη, htbc, hpde_out, htr_out, hfar_out, hic_out⟩ := isDirectAdmissible_iff.mp hadm
  obtain ⟨hpde_in, hbc_in, hic_in⟩ := isReducedInteriorTBC_iff.mp htbc
  obtain ⟨hvt_c, hvt_d, hvt_m, hvx_d, hvxx_d, hvb, hvbt, hvbx, hvbxx⟩ :=
    hasHalfPlaneSchrodingerBounds_iff.mp hv_reg
  have hin : interiorDomain x_l x_r ⊆ U := fun _ hx ↦
    hIcc ⟨(mem_interiorDomain.mp hx).1.le, (mem_interiorDomain.mp hx).2.le⟩
  have hv_in : HasHalfPlaneSchrodingerBounds (interiorDomain x_l x_r) v M σ₀ :=
    hasHalfPlaneSchrodingerBounds_iff.mpr ⟨fun y hy ↦ hvt_c y (hin hy),
      fun y hy ↦ hvt_d y (hin hy), fun y hy ↦ hvt_m y (hin hy), fun y hy ↦ hvx_d y (hin hy),
      fun y hy ↦ hvxx_d y (hin hy), fun y hy ↦ hvb y (hin hy), fun y hy ↦ hvbt y (hin hy),
      fun y hy ↦ hvbx y (hin hy), fun y hy ↦ hvbxx y (hin hy)⟩
  refine ⟨hη, fun x hx s hs ↦ ?_, fun xb hxb s hs ↦ ?_, fun x hx s hs ↦ ?_,
    fun xb hxb s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have heq := laplace_pde_of_bounds (isOpen_interiorDomain x_l x_r) hv_in hpde_in hs hx
    rwa [hic_in x hx] at heq
  · have hxb_U : xb ∈ U := hIcc <| by
      rcases hxb with rfl | rfl; exacts [⟨le_rfl, hxlr⟩, ⟨hxlr, le_rfl⟩]
    have hd := (hasDerivAt_oneSidedLaplace_param U hU v (fun y t ↦ deriv (fun z ↦ v z t) y) M σ₀
      (fun y hy ↦ ((hvt_c y hy).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      (fun y hy t ht ↦ (hvx_d y hy t ht).hasDerivAt) hvb hvbx hs hxb_U).deriv
    rw [oneSidedLaplace_def] at hd
    exact hd.trans <| (setIntegral_congr_fun measurableSet_Ioi fun (t : ℝ) ht ↦
      congrArg (Complex.exp (-s * (t : ℂ)) * ·) (hbc_in xb hxb t ht)).trans
      (integral_Ioi_cexp_neg_mul_bromwichHalfPlane_eq (hf_decay xb hxb) hσ hs)
  · have heq := laplace_pde_of_bounds (isOpen_exteriorDomain x_l x_r) hw_reg hpde_out hs hx
    rwa [hic_out x hx, mul_zero, sub_zero] at heq
  · dsimp only
    rw [oneSidedLaplace_def]
    exact (setIntegral_congr_fun measurableSet_Ioi fun (t : ℝ) ht ↦
      congrArg (Complex.exp (-s * (t : ℂ)) * ·) (htr_out xb hxb t ht)).trans
      (integral_Ioi_cexp_neg_mul_bromwichHalfPlane_eq (hg_decay xb hxb) hσ hs)
  · obtain ⟨hwt_c, _, _, _, _, hwb, _, _, _⟩ := hasHalfPlaneSchrodingerBounds_iff.mp hw_reg
    have hext : ∀ᶠ x in cocompact ℝ, x ∈ exteriorDomain x_l x_r :=
      mem_of_superset (isCompact_Icc (a := x_l) (b := x_r)).compl_mem_cocompact fun x hx ↦ by
        rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
        exact mem_exteriorDomain.mpr hx
    have hmeas : ∀ᶠ x in cocompact ℝ, AEStronglyMeasurable
        (fun t : ℝ ↦ Complex.exp (-s * t) * w x t) (volume.restrict (Ioi (0 : ℝ))) :=
      hext.mono fun x hx ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul
        (((hwt_c x hx).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    have hbound : ∀ᶠ x in cocompact ℝ, ∀ᵐ (t : ℝ) ∂volume.restrict (Ioi (0 : ℝ)),
        ‖Complex.exp (-s * t) * w x t‖ ≤ M * Real.exp (-(s.re - σ₀) * t) :=
      hext.mono fun x hx ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        rw [norm_mul, Complex.norm_exp, show (-s * (t : ℂ)).re = -s.re * t by simp]
        exact (mul_le_mul_of_nonneg_left (hwb x hx t ht) (Real.exp_pos _).le).trans_eq
          (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
    have hpt : ∀ᵐ (t : ℝ) ∂volume.restrict (Ioi (0 : ℝ)),
        Tendsto (fun x : ℝ ↦ Complex.exp (-s * t) * w x t) (cocompact ℝ) (nhds 0) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        simpa using (hfar_out t ht).const_mul (Complex.exp (-s * t))
    have : (cocompact ℝ).IsCountablyGenerated := cocompact_eq_atBot_atTop (α := ℝ) ▸ inferInstance
    simpa [oneSidedLaplace_def] using
      tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
        (f := fun _ ↦ (0 : ℂ)) (fun t : ℝ ↦ M * Real.exp (-(s.re - σ₀) * t)) hmeas hbound
        ((exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hs)).const_mul M) hpt

/-- Exponential growth and regularized `HasHalfPlaneDecay` of the interior trajectory $v$. -/
def HasInteriorLaplaceDecay (x_l x_r σ₀ : ℝ) (ψ_ini : ℝ → ℂ) (v : ℝ → ℝ → ℂ) : Prop :=
  ∃ M : ℝ, (∀ x ∈ interiorDomain x_l x_r, ContinuousOn (v x) (Ioi 0)) ∧
    (∀ x ∈ interiorDomain x_l x_r, ∀ t ∈ Ioi (0 : ℝ), ‖v x t‖ ≤ M * Real.exp (σ₀ * t)) ∧
    (∀ x ∈ interiorDomain x_l x_r,
      HasHalfPlaneDecay σ₀ 0 (fun s ↦ oneSidedLaplace (v x) s - ψ_ini x / (s + 1)))
/-- Unfolding characterization of `HasInteriorLaplaceDecay`. -/
@[simp, grind =] theorem hasInteriorLaplaceDecay_iff {x_l x_r σ₀ : ℝ} {ψ_ini : ℝ → ℂ}
    {v : ℝ → ℝ → ℂ} : HasInteriorLaplaceDecay x_l x_r σ₀ ψ_ini v ↔
      ∃ M : ℝ, (∀ x ∈ interiorDomain x_l x_r, ContinuousOn (v x) (Ioi 0)) ∧
        (∀ x ∈ interiorDomain x_l x_r, ∀ t ∈ Ioi (0 : ℝ), ‖v x t‖ ≤ M * Real.exp (σ₀ * t)) ∧
        (∀ x ∈ interiorDomain x_l x_r,
          HasHalfPlaneDecay σ₀ 0 (fun s ↦ oneSidedLaplace (v x) s - ψ_ini x / (s + 1))) := Iff.rfl
/-- Objective equality for $T > 0$ under `HasInteriorLaplaceDecay`. -/
theorem repairedSemiSpectralObjective_eq_directObjective {x_l x_r σ₀ σ α β T : ℝ} (hσ : σ₀ < σ)
    (hT : 0 < T) (p q : ℕ) {ψ_ini : ℝ → ℂ} (ψ_bar : ℝ → ℂ) (μ : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    {v : ℝ → ℝ → ℂ} (hdec : HasInteriorLaplaceDecay x_l x_r σ₀ ψ_ini v) :
    repairedSemiSpectralObjective x_l x_r σ α β T p q ψ_ini ψ_bar μ η
        (fun y s ↦ oneSidedLaplace (v y) s) = directObjective x_l x_r α β T p q ψ_bar μ η v := by
  obtain ⟨M, hv_cont, hv_bound, hdecay⟩ := hasInteriorLaplaceDecay_iff.mp hdec
  rw [repairedSemiSpectralObjective_def, directObjective_def]; congr 2
  exact setIntegral_congr_fun (isOpen_interiorDomain x_l x_r).measurableSet fun x hx ↦ by
    rw [regularizedBromwichInv_oneSidedLaplace_eq (ψ_ini x) (hv_cont x hx) (hv_bound x hx)
      (hdecay x hx) hσ hT]
/-- Optimal value (`sInf`) equality between `repairedSemiSpectralObjective` and
`directObjective`. -/
theorem sInf_repairedSemiSpectralObjective_eq_sInf_directObjective
    {x_l x_r V_l V_r σ₀ σ α β T : ℝ} (hσ : σ₀ < σ) (hT : 0 < T) (p q : ℕ)
    (V_map : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (C_set : Set (ℝ → ℝ → ℝ))
    (ψ_ini ψ_bar : ℝ → ℂ) (μ : ℝ → ℝ) :
    sInf {c : ℝ | ∃ η v w, IsDirectAdmissible x_l x_r V_l V_r σ V_map C_set ψ_ini η v w ∧
      HasInteriorLaplaceDecay x_l x_r σ₀ ψ_ini v ∧
      c = repairedSemiSpectralObjective x_l x_r σ α β T p q ψ_ini ψ_bar μ η
        (fun y s ↦ oneSidedLaplace (v y) s)} =
    sInf {c : ℝ | ∃ η v w, IsDirectAdmissible x_l x_r V_l V_r σ V_map C_set ψ_ini η v w ∧
      HasInteriorLaplaceDecay x_l x_r σ₀ ψ_ini v ∧
      c = directObjective x_l x_r α β T p q ψ_bar μ η v} := by
  congr 1; ext c; constructor <;> rintro ⟨η, v, w, hadm, hdec, rfl⟩
  · exact ⟨η, v, w, hadm, hdec,
      repairedSemiSpectralObjective_eq_directObjective hσ hT p q ψ_bar μ η hdec⟩
  · exact ⟨η, v, w, hadm, hdec,
      (repairedSemiSpectralObjective_eq_directObjective hσ hT p q ψ_bar μ η hdec).symm⟩

/-! ### 6. Fully Spectral Cost Functional and Joint Non-Vacuity Witness -/

/-- Frequency-space $L^q$ control effort under product Lebesgue measure. -/
noncomputable def spectralControlEffortCost (q : ℕ) (μ_hat : ℂ → ℝ) (η_hat : ℝ → ℝ → ℂ) : ℝ :=
  ∫ r : ℝ × ℝ in univ ×ˢ Ici (0 : ℝ), (μ_hat (η_hat r.1 r.2)) ^ q
/-- Definitional unfolding of `spectralControlEffortCost`. -/
lemma spectralControlEffortCost_def (q : ℕ) (μ_hat : ℂ → ℝ) (η_hat : ℝ → ℝ → ℂ) :
    spectralControlEffortCost q μ_hat η_hat =
      ∫ r : ℝ × ℝ in univ ×ˢ Ici (0 : ℝ), (μ_hat (η_hat r.1 r.2)) ^ q := by
  rfl
/-- Fully spectral cost functional in frequency space. -/
noncomputable def fullySpectralObjective (x_l x_r α β : ℝ) (p q : ℕ) (s : ℂ) (ψ_bar : ℝ → ℂ)
    (μ_hat : ℂ → ℝ) (η_hat : ℝ → ℝ → ℂ) (vHat : ℝ → ℂ → ℂ) : ℝ :=
  (α / (p : ℝ)) *
      (∫ x in interiorDomain x_l x_r, ‖vHat x s - oneSidedLaplace (fun _ : ℝ ↦ ψ_bar x) s‖ ^ p) +
    (β / (q : ℝ)) * spectralControlEffortCost q μ_hat η_hat
/-- Definitional unfolding of `fullySpectralObjective`. -/
lemma fullySpectralObjective_def (x_l x_r α β : ℝ) (p q : ℕ) (s : ℂ) (ψ_bar : ℝ → ℂ)
    (μ_hat : ℂ → ℝ) (η_hat : ℝ → ℝ → ℂ) (vHat : ℝ → ℂ → ℂ) :
    fullySpectralObjective x_l x_r α β p q s ψ_bar μ_hat η_hat vHat = (α / (p : ℝ)) *
      (∫ x in interiorDomain x_l x_r, ‖vHat x s - oneSidedLaplace (fun _ : ℝ ↦ ψ_bar x) s‖ ^ p) +
        (β / (q : ℝ)) * spectralControlEffortCost q μ_hat η_hat := by
  rfl
/-- Right half-plane evaluation of `fullySpectralObjective` ($\mathrm{Re}(s) > 0$). -/
theorem fullySpectralObjective_const_target_eq (x_l x_r α β : ℝ) (p q : ℕ) {s : ℂ} (hs : 0 < s.re)
    (ψ_bar : ℝ → ℂ) (μ_hat : ℂ → ℝ) (η_hat : ℝ → ℝ → ℂ) (vHat : ℝ → ℂ → ℂ) :
    fullySpectralObjective x_l x_r α β p q s ψ_bar μ_hat η_hat vHat =
      (α / (p : ℝ)) * (∫ x in interiorDomain x_l x_r, ‖vHat x s - ψ_bar x / s‖ ^ p) +
        (β / (q : ℝ)) * spectralControlEffortCost q μ_hat η_hat := by
  rw [fullySpectralObjective_def]; congr 2
  exact setIntegral_congr_fun (isOpen_interiorDomain x_l x_r).measurableSet
    fun x _ ↦ by rw [oneSidedLaplace_const hs (ψ_bar x)]
/-- Nonnegativity of `fullySpectralObjective` for $\alpha, \beta, \widehat{\mu} \ge 0$. -/
theorem fullySpectralObjective_nonneg {x_l x_r α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (p q : ℕ)
    (s : ℂ) (ψ_bar : ℝ → ℂ) {μ_hat : ℂ → ℝ} (hμ : ∀ z, 0 ≤ μ_hat z) (η_hat : ℝ → ℝ → ℂ)
    (vHat : ℝ → ℂ → ℂ) : 0 ≤ fullySpectralObjective x_l x_r α β p q s ψ_bar μ_hat η_hat vHat := by
  rw [fullySpectralObjective_def, spectralControlEffortCost_def]
  exact add_nonneg (mul_nonneg (div_nonneg hα (Nat.cast_nonneg p))
    (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) p)) (mul_nonneg (div_nonneg hβ
      (Nat.cast_nonneg q)) (integral_nonneg fun r ↦ pow_nonneg (hμ (η_hat r.1 r.2)) q))

private lemma hasHalfPlaneDecay_witness_mode (c : ℂ) :
    HasHalfPlaneDecay 0 0
      (fun s ↦ oneSidedLaplace (fun t : ℝ ↦ Complex.exp (-I * t) * c) s - c / (s + 1)) := by
  let H₀ : ℂ → ℂ := fun z ↦ c * (1 - I) / ((z + I) * (z + 1))
  have hden : ∀ {z : ℂ}, 0 < z.re → z + I ≠ 0 ∧ z + 1 ≠ 0 := fun hz ↦
    ⟨fun h0 ↦ by have h := congrArg Complex.re h0; simp at h; linarith,
      fun h0 ↦ by have h := congrArg Complex.re h0; simp at h; linarith⟩
  have heq : EqOn (fun s : ℂ ↦ oneSidedLaplace (fun t : ℝ ↦ Complex.exp (-I * t) * c) s -
      c / (s + 1)) H₀ {z | 0 < z.re} := fun z hz ↦ by
    dsimp only [H₀]; rw [show (fun t : ℝ ↦ Complex.exp (-I * t) * c) =
        c • fun t : ℝ ↦ Complex.exp (-I * t) by ext t; simp [mul_comm],
      oneSidedLaplace_smul, oneSidedLaplace_cexp_neg_I hz]
    obtain ⟨hzI, hz1⟩ := hden hz; field_simp [hzI, hz1]; ring
  refine ⟨(DifferentiableOn.div (differentiableOn_const (c * (1 - I)))
    (((differentiableOn_id.add (differentiableOn_const I)).mul
      (differentiableOn_id.add (differentiableOn_const 1))))
    fun z hz ↦ mul_ne_zero (hden hz).1 (hden hz).2).congr heq, fun σ₁ hσ₁ ↦ ?_⟩
  let r : ℝ := min 1 σ₁; have hr : 0 < r := lt_min zero_lt_one hσ₁
  refine ⟨‖c * (1 - I)‖ * (1 + 2 / r) ^ 2, by positivity, fun z hz ↦ ?_⟩
  rw [heq (hσ₁.trans_le hz)]; dsimp only [H₀]
  have hb : ∀ {w : ℂ}, ‖w‖ = 1 → r ≤ (z + w).re → 0 < ‖z + w‖ ∧ 1 + ‖z‖ ≤ (1 + 2 / r) * ‖z + w‖ :=
    fun {w} hw hre ↦ by
      have hnw : r ≤ ‖z + w‖ := hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      have h2 : 2 ≤ (2 / r) * ‖z + w‖ := by rw [div_mul_eq_mul_div, le_div_iff₀ hr]; linarith
      have hnz : ‖z‖ ≤ ‖z + w‖ + 1 := by simpa [hw] using norm_sub_le (z + w) w
      have hmul : ‖z + w‖ + (2 / r) * ‖z + w‖ = (1 + 2 / r) * ‖z + w‖ := by ring
      exact ⟨hr.trans_le hnw, by linarith⟩
  obtain ⟨hpI, hleI⟩ := hb Complex.norm_I
    (by rw [add_re, I_re, add_zero]; exact (min_le_right 1 σ₁).trans hz)
  obtain ⟨hp1, hle1⟩ := hb norm_one
    (by rw [add_re, one_re]; linarith [min_le_left 1 σ₁, hσ₁.trans_le hz])
  have hp_pos : 0 < ‖(z + I) * (z + 1)‖ := by rw [norm_mul]; exact mul_pos hpI hp1
  have hsq : (1 + ‖z‖) ^ 2 ≤ (1 + 2 / r) ^ 2 * ‖(z + I) * (z + 1)‖ := by
    rw [sq, norm_mul]
    exact (mul_le_mul hleI hle1 (by positivity) (by positivity)).trans_eq (by ring)
  rw [norm_div, show ‖c * (1 - I)‖ / ‖(z + I) * (z + 1)‖ =
      (‖c * (1 - I)‖ * (1 + 2 / r) ^ 2) / ((1 + 2 / r) ^ 2 * ‖(z + I) * (z + 1)‖) by
    have hne : (1 + 2 / r) ^ 2 ≠ 0 := by positivity
    field_simp [hne, hp_pos.ne']]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq

/-- Joint non-vacuity witness simultaneously satisfying `IsDirectAdmissible`,
`HasInteriorLaplaceDecay`, `IsRepairedSemiSpectralAdmissible`, and objective equality. -/
theorem exists_direct_and_semiSpectral_admissible_witness {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {α β T : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (ψ_bar : ℝ → ℂ) :
    ∃ (V_map : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (C_set : Set (ℝ → ℝ → ℝ)) (ψ_ini : ℝ → ℂ)
      (η : ℝ → ℝ → ℝ) (v w : ℝ → ℝ → ℂ), (-1 : ℝ) < 1 ∧ ψ_ini 0 ≠ 0 ∧ η (5 / 2) 0 ≠ 0 ∧
      IsDirectAdmissible (-1) 1 0 0 1 V_map C_set ψ_ini η v w ∧
      HasInteriorLaplaceDecay (-1) 1 0 ψ_ini v ∧
      IsRepairedSemiSpectralAdmissible (-1) 1 0 0 0 V_map C_set ψ_ini η v w
        (fun y s ↦ oneSidedLaplace (v y) s) (fun y s ↦ oneSidedLaplace (w y) s) ∧
      directObjective (-1) 1 α β T p q (fun x ↦ v x T) abs η v = β / (q : ℝ) ∧
      0 < directObjective (-1) 1 α β T p q (fun x ↦ v x T - 1) abs η v ∧
      0 < (β / (q : ℝ)) * controlEffortCost q abs η ∧
      repairedSemiSpectralObjective (-1) 1 1 α β T p q ψ_ini ψ_bar abs η
        (fun y s ↦ oneSidedLaplace (v y) s) = directObjective (-1) 1 α β T p q ψ_bar abs η v := by
  let φ : ℝ → ℝ := fun x ↦ (1 - x ^ 2) ^ 2
  let V_map : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ := fun ξ x t ↦ 1 + (12 * x ^ 2 - 4) / φ x + ξ x t
  let C_set : Set (ℝ → ℝ → ℝ) := {ξ | ∀ x ∈ interiorDomain (-1) 1, ∀ t : ℝ, ξ x t = 0}
  let ψ_ini : ℝ → ℂ := fun x ↦ Complex.ofReal (φ x)
  let η : ℝ → ℝ → ℝ := fun x t ↦ (Icc (2 : ℝ) 3).indicator 1 x * (Icc (0 : ℝ) 1).indicator 1 t
  let v : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp (-I * t) * Complex.ofReal (φ x)
  let w : ℝ → ℝ → ℂ := fun _ _ ↦ 0
  have hη_mem : η ∈ C_set := fun x hx t ↦ by
    have hx_not : x ∉ Icc (2 : ℝ) 3 := fun h ↦ by linarith [(mem_interiorDomain.mp hx).2, h.1]
    dsimp [η]; rw [indicator_of_notMem hx_not, zero_mul]
  have hd1 : ∀ x : ℝ, HasDerivAt φ (-4 * x * (1 - x ^ 2)) x := fun x ↦ by
    convert ((hasDerivAt_pow 2 x).const_sub (1 : ℝ)).pow 2 using 1; ring
  have hd2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ -4 * y * (1 - y ^ 2)) (12 * x ^ 2 - 4) x :=
    fun x ↦ by
      convert (((hasDerivAt_id' x).const_mul (-4)).fun_mul ((hasDerivAt_pow 2 x).const_sub (1 : ℝ)))
        using 1; push_cast; ring
  have hvt_eq : ∀ x t : ℝ, deriv (v x) t = -I * Complex.exp (-I * t) * Complex.ofReal (φ x) :=
    fun x t ↦ ((hasDerivAt_cexp_const_mul_real (-I) t).mul_const _).deriv
  have hvx_eq : ∀ t : ℝ, deriv (fun z ↦ v z t) =
      fun x : ℝ ↦ Complex.exp (-I * t) * Complex.ofReal (-4 * x * (1 - x ^ 2)) :=
    fun t ↦ funext fun x ↦ (((hd1 x).ofReal_comp).const_mul _).deriv
  have hvxx_eq : ∀ x t : ℝ, deriv (fun y ↦ deriv (fun z ↦ v z t) y) x =
      Complex.exp (-I * t) * Complex.ofReal (12 * x ^ 2 - 4) := fun x t ↦ by
    rw [hvx_eq t]; exact (((hd2 x).ofReal_comp).const_mul _).deriv
  have hbd_mode : ∀ {f : ℝ → ℝ} {x : ℝ}, |f x| ≤ 50 → ∀ t : ℝ,
      ‖Complex.exp (-I * (t : ℂ)) * Complex.ofReal (f x)‖ ≤ 50 * Real.exp (0 * t) := fun hf t ↦ by
    rw [norm_mul, Complex.norm_exp, show (-I * (t : ℂ)).re = 0 by simp, Real.exp_zero, one_mul,
      Complex.norm_real, Real.norm_eq_abs, zero_mul, Real.exp_zero, mul_one]; exact hf
  have hpoly : ∀ {x : ℝ}, x ∈ Ioo (-2 : ℝ) 2 →
      |φ x| ≤ 50 ∧ |-4 * x * (1 - x ^ 2)| ≤ 50 ∧ |12 * x ^ 2 - 4| ≤ 50 := fun {x} hx ↦ by
    have h1 : |x| ≤ 2 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
    have h2 : |1 - x ^ 2| ≤ 4 :=
      abs_le.mpr ⟨by nlinarith [hx.1, hx.2], by nlinarith [sq_nonneg x]⟩
    refine ⟨by dsimp [φ]; rw [abs_pow]; nlinarith [abs_nonneg (1 - x ^ 2)], ?_,
      abs_le.mpr ⟨by nlinarith [sq_nonneg x], by nlinarith [hx.1, hx.2]⟩⟩
    rw [show |-4 * x * (1 - x ^ 2)| = 4 * |x| * |1 - x ^ 2| by rw [abs_mul, abs_mul]; norm_num]
    nlinarith [abs_nonneg x, abs_nonneg (1 - x ^ 2)]
  have hv_bounds : HasHalfPlaneSchrodingerBounds (Ioo (-2 : ℝ) 2) v 50 0 :=
    hasHalfPlaneSchrodingerBounds_iff.mpr
      ⟨fun _ _ ↦ by dsimp [v]; fun_prop, fun _ _ _ _ ↦ by dsimp [v]; fun_prop,
        fun x _ ↦ by simp_rw [hvt_eq x]; fun_prop,
        fun x _ _ _ ↦ (((hd1 x).ofReal_comp).const_mul _).differentiableAt,
        fun x _ t _ ↦ by
          rw [hvx_eq t]; exact (((hd2 x).ofReal_comp).const_mul _).differentiableAt,
        fun _ hx t _ ↦ hbd_mode (hpoly hx).1 t,
        fun x hx t _ ↦ by
          rw [hvt_eq x t, mul_assoc, norm_mul, norm_neg, Complex.norm_I, one_mul]
          exact hbd_mode (hpoly hx).1 t,
        fun x hx t _ ↦ by rw [hvx_eq t]; exact hbd_mode (hpoly hx).2.1 t,
        fun x hx t _ ↦ by rw [hvxx_eq x t]; exact hbd_mode (hpoly hx).2.2 t⟩
  have hw_bounds : HasHalfPlaneSchrodingerBounds (exteriorDomain (-1) 1) w 50 0 :=
    hasHalfPlaneSchrodingerBounds_iff.mpr ⟨fun _ _ ↦ continuousOn_const,
      fun _ _ _ _ ↦ differentiableAt_const 0, fun _ _ ↦ by simp [w, aestronglyMeasurable_const],
      fun _ _ _ _ ↦ differentiableAt_const 0, fun _ _ _ _ ↦ by simp [w],
      fun _ _ _ _ ↦ by simp [w], fun _ _ _ _ ↦ by simp [w],
      fun _ _ _ _ ↦ by simp [w], fun _ _ _ _ ↦ by simp [w]⟩
  have hbd_sym : ∀ xb ∈ ({(-1 : ℝ), 1} : Set ℝ),
      tbcBoundarySymbol (-1) 1 0 0 (fun y z ↦ oneSidedLaplace (v y) z) xb = 0 ∧
      repairedExteriorTraceLaplace (-1) 1 0 0 (fun y z ↦ oneSidedLaplace (v y) z) xb = 0 :=
    fun xb hxb ↦ by
      have hv_m1 : v (-1) = 0 := by ext t; simp [v, φ]
      have hv_p1 : v 1 = 0 := by ext t; simp [v, φ]
      refine ⟨?_, ?_⟩ <;> ext s <;> rcases hxb with rfl | rfl <;>
        simp [tbcBoundarySymbol_left (by norm_num : (-1 : ℝ) ≠ 1),
          repairedExteriorTraceLaplace_left (by norm_num : (-1 : ℝ) < 1), hv_m1, hv_p1]
  have hdir : IsDirectAdmissible (-1) 1 0 0 1 V_map C_set ψ_ini η v w := by
    refine ⟨hη_mem, isReducedInteriorTBC_iff.mpr ⟨fun x hx t _ ↦ ?_, fun xb hxb t _ ↦ ?_,
      fun x _ ↦ by simp [v, ψ_ini]⟩, fun _ _ _ _ ↦ by simp [w], fun xb hxb t _ ↦ ?_,
      fun _ _ ↦ tendsto_const_nhds, fun _ _ ↦ rfl⟩
    · have hφ_ne : φ x ≠ 0 := by
        obtain ⟨h1, h2⟩ := mem_interiorDomain.mp hx; dsimp [φ]; exact pow_ne_zero 2 (by nlinarith)
      rw [hvt_eq x t, hvxx_eq x t]; dsimp [V_map, v]; rw [hη_mem x hx t, add_zero,
        show Complex.ofReal (1 + (12 * x ^ 2 - 4) / φ x) *
          (Complex.exp (-I * t) * Complex.ofReal (φ x)) =
          Complex.exp (-I * t) * Complex.ofReal ((1 + (12 * x ^ 2 - 4) / φ x) * φ x) by
          push_cast; ring,
        show (1 + (12 * x ^ 2 - 4) / φ x) * φ x = φ x + (12 * x ^ 2 - 4) by field_simp [hφ_ne],
        Complex.ofReal_add]
      linear_combination -Complex.I_mul_I * Complex.exp (-I * t) * Complex.ofReal (φ x)
    · rw [hvx_eq t, (hbd_sym xb hxb).1]
      exact (by rcases hxb with rfl | rfl <;> simp : _ = (0 : ℂ)).trans
        (bromwichHalfPlane_zero 1 t).symm
    · rw [(hbd_sym xb hxb).2]; exact (bromwichHalfPlane_zero 1 t).symm
  have hdec : HasInteriorLaplaceDecay (-1) 1 0 ψ_ini v :=
    ⟨50, fun _ _ ↦ by dsimp [v]; fun_prop, fun x hx t ht ↦
      (hasHalfPlaneSchrodingerBounds_iff.mp hv_bounds).2.2.2.2.2.1 x
        ⟨by linarith [(mem_interiorDomain.mp hx).1], by linarith [(mem_interiorDomain.mp hx).2]⟩
        t ht, fun x _ ↦ hasHalfPlaneDecay_witness_mode (Complex.ofReal (φ x))⟩
  have hsemi := directAdmissible_implies_semiSpectralAdmissible (by norm_num) zero_lt_one
    isOpen_Ioo (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) hdir hv_bounds hw_bounds
    (fun xb hxb ↦ (hbd_sym xb hxb).1 ▸ hasHalfPlaneDecay_zero 0 0)
    (fun xb hxb ↦ (hbd_sym xb hxb).2 ▸ hasHalfPlaneDecay_zero 0 0)
  have hctrl_val : controlEffortCost q abs η = 1 := by
    rw [controlEffortCost_def]
    simp_rw [show ∀ r : ℝ × ℝ, |η r.1 r.2| ^ q =
        (Icc (2 : ℝ) 3).indicator (fun _ ↦ (1 : ℝ)) r.1 *
          (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) r.2 from fun r ↦ by
      dsimp [η]; by_cases h1 : r.1 ∈ Icc (2 : ℝ) 3 <;>
        by_cases h2 : r.2 ∈ Icc (0 : ℝ) 1 <;> simp [h1, h2, zero_pow (by omega : q ≠ 0)]]
    rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod_mul, Measure.restrict_univ,
      integral_indicator measurableSet_Icc, setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr Icc_subset_Ici_self, setIntegral_const, setIntegral_const,
      Real.volume_real_Icc_of_le (by norm_num), Real.volume_real_Icc_of_le zero_le_one]; norm_num
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨V_map, C_set, ψ_ini, η, v, w, by norm_num, by simp [ψ_ini, φ],
    by dsimp [η]; rw [indicator_of_mem (by norm_num), indicator_of_mem (by norm_num)]; norm_num,
    hdir, hdec, hsemi,
    by rw [directObjective_eq_controlEffort_of_exactTarget α β T hp q abs
         (isExactTargetAdmissible_iff.mpr ⟨hdir, fun _ _ ↦ rfl⟩), hctrl_val, mul_one],
    by rw [directObjective_def, hctrl_val, mul_one, interiorDomain_def,
         show (fun x : ℝ ↦ ‖v x T - (v x T - 1)‖ ^ p) = fun _ ↦ (1 : ℝ) by ext x; simp,
         setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num), smul_eq_mul]; positivity,
    by rw [hctrl_val, mul_one]; exact div_pos hβ hq_pos,
    repairedSemiSpectralObjective_eq_directObjective zero_lt_one hT p q ψ_bar abs η hdec⟩

end Papers.arxiv_2403_14436
