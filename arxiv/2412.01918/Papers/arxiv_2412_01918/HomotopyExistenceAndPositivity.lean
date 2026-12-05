module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph W. Jerome, "Linear Reduction and
   Homotopy Control for Steady Drift-Diffusion Systems in Narrow Convex Domains",
   arXiv:2412.01918 (v1), https://arxiv.org/abs/2412.01918. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Papers.arxiv_2412_01918.BanachHomotopy
public import Papers.arxiv_2412_01918.DriftDiffusionLipschitz
public import Papers.arxiv_2412_01918.LinearInverse

import PaperLib.Analysis.ConvexPolyhedronSobolev.BoxRegularity
import PaperLib.Analysis.EllipticBoundaryContinuity.CapacitaryPotential
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Existence and Positivity of Drift-Diffusion Homotopy Solution Curves

This module formalizes Sections 3.6 and 3.7 (`Remark 3.3`, `Theorem 3.1`, and `Theorem 3.2`) of
Joseph W. Jerome, *Linear Reduction and Homotopy Control for Steady Drift-Diffusion Systems in
Narrow Convex Domains* (`arXiv:2412.01918v1`), together with a simultaneous non-vacuity
verification on narrow rectangular domains, under standard Lean axioms:

* `homotopyBallRadius`, `homotopyBoundWidthThreshold`: the ball radius
  $r = \frac{1}{1 - \alpha_0 / 2}\max(C, M)(1 + \|a_n\|_{L^2} + \|a_p\|_{L^2}) +
  \frac{\alpha_0}{2 - \alpha_0} \|h_0\|_{\mathcal{H}}$ and width threshold
  $d_2(\alpha_0) = \frac{\alpha_0}{2\sqrt{2}\max(C, M)}$ from `Remark 3.3` (with
  $M = \text{linearInverseNormBound}$ from the repaired `Proposition 3.4`).
* `exists_driftDiffusion_homotopy_curve_at`, `exists_driftDiffusion_homotopy_curve`: existence of
  a homotopy solution curve $h_\lambda \in B_r(h_0)$ for $\lambda \in [0, 1]$ (`Theorem 3.1`),
  combining `existsUnique_zeroParam_solution`, `norm_driftDiffusionFh_sub_le`,
  `norm_driftDiffusionFlam_sub_le_homotopyLipConst`, `norm_driftDiffusionFlam_le`,
  `driftDiffusionFhCLE`, and `exists_homotopy_solution_curve_of_bound`.
* `nonnegWidthThreshold`, `ae_nonneg_densities_of_homotopy_solution`: Stampacchia negative-part
  positivity (`Theorem 3.2`) showing $n_\lambda \ge 0$ and $p_\lambda \ge 0$ a.e. on $\Omega$ for
  $d < D_0(R)$ when $a_n, a_p \ge 0$ on $\partial\Omega$ in the trace sense
  $(-a_n)^+, (-a_p)^+ \in H^1_0(\Omega)$.
* `exists_nonvacuous_driftDiffusion_homotopy_and_nonneg`: explicit joint realization of all
  hypotheses of `Theorem 3.1` and `Theorem 3.2` on a narrow rectangular box with positive
  transport coefficients and positive constant ion boundary densities.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2412_01918

/-! ### Section 1: Homotopy Ball Radius, Width Bound, and `Theorem 3.1` (`Remark 3.3`) -/

section HomotopyCurveExistence

/-- Ball radius $r$ around $h_0$ from `Remark 3.3` (with sharp inverse bound
`M = linearInverseNormBound` from the repaired `Proposition 3.4`):
$$r = \frac{1}{1 - \alpha_0 / 2} \max(C, M)\bigl(1 + \|a_n\|_{L^2(\Omega)} +
  \|a_p\|_{L^2(\Omega)}\bigr) + \frac{\alpha_0}{2 - \alpha_0}\|h_0\|_{\mathcal{H}}.$$ -/
def homotopyBallRadius {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (α₀ : ℝ) (h₀ : DriftDiffusionState N Omega) : ℝ :=
  let C := homotopyLipConst hN hbdd hconv P
  let M := linearInverseNormBound hN hne hbdd hconv P
  (1 / (1 - α₀ / 2)) * max C M *
    (1 + ‖TauCeti.W1p.value P.a_n‖ + ‖TauCeti.W1p.value P.a_p‖) +
    (α₀ / (2 - α₀)) * ‖h₀‖

/-- Width threshold $d_2(\alpha_0) = \frac{\alpha_0}{2\sqrt{2}\max(C, M)}$ from `Remark 3.3`
ensuring `(2 d / √2) max(C, M) ≤ α₀ / 2`. -/
def homotopyBoundWidthThreshold {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (α₀ : ℝ) : ℝ :=
  let C := homotopyLipConst hN hbdd hconv P
  let M := linearInverseNormBound hN hne hbdd hconv P
  α₀ / (2 * Real.sqrt 2 * max C M)

/-- Positivity of `homotopyBallRadius` for `α₀ ∈ (0, 1]`. -/
theorem homotopyBallRadius_pos {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) {α₀ : ℝ} (hα_pos : 0 < α₀) (hα_le : α₀ ≤ 1)
    (h₀ : DriftDiffusionState N Omega) :
    0 < homotopyBallRadius hN hne hbdd hconv P α₀ h₀ := by
  dsimp only [homotopyBallRadius]
  have hC : 0 < homotopyLipConst hN hbdd hconv P :=
    homotopyLipConst_pos hN hbdd hconv P
  have hM : 0 < linearInverseNormBound hN hne hbdd hconv P :=
    linearInverseNormBound_pos hN hne hbdd hconv P
  have hρ : 0 < max (homotopyLipConst hN hbdd hconv P)
      (linearInverseNormBound hN hne hbdd hconv P) := lt_max_of_lt_left hC
  have h1 : 0 < 1 - α₀ / 2 := by linarith
  have h2 : 0 < 2 - α₀ := by linarith
  have hterm1 : 0 < (1 / (1 - α₀ / 2)) *
      max (homotopyLipConst hN hbdd hconv P) (linearInverseNormBound hN hne hbdd hconv P) *
      (1 + ‖TauCeti.W1p.value P.a_n‖ + ‖TauCeti.W1p.value P.a_p‖) := by
    positivity
  have hterm2 : 0 ≤ (α₀ / (2 - α₀)) * ‖h₀‖ := by positivity
  linarith

/-- Positivity of `homotopyBoundWidthThreshold` for `0 < α₀`. -/
theorem homotopyBoundWidthThreshold_pos {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) {α₀ : ℝ} (hα_pos : 0 < α₀) :
    0 < homotopyBoundWidthThreshold hN hne hbdd hconv P α₀ := by
  dsimp only [homotopyBoundWidthThreshold]
  have hC : 0 < homotopyLipConst hN hbdd hconv P :=
    homotopyLipConst_pos hN hbdd hconv P
  have hρ : 0 < max (homotopyLipConst hN hbdd hconv P)
      (linearInverseNormBound hN hne hbdd hconv P) := lt_max_of_lt_left hC
  positivity

private lemma clm_right_inv_admissible {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (E : X ≃L[ℝ] Y) (Fw : X →L[ℝ] Y) (Fy : Y) {M : ℝ} (hM : 0 ≤ M)
    (hFw : ∀ x, E x = Fw x) (hnorm : ‖(E.symm : Y →L[ℝ] X)‖ ≤ M) (z : Y)
    (x_inv : X) (hx_inv : x_inv = E.symm z) :
    ‖Fw x_inv - z‖ ≤ M * ‖Fy‖ * ‖z‖ ∧ ‖x_inv‖ ≤ M * ‖z‖ := by
  subst hx_inv
  refine ⟨?_, ?_⟩
  · have hres : Fw (E.symm z) - z = 0 := by
      rw [← hFw (E.symm z), E.apply_symm_apply z, sub_self]
    rw [hres, norm_zero]
    positivity
  · exact ((E.symm : Y →L[ℝ] X).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg z))

private noncomputable def homotopyApproxInv {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) {R d : ℝ}
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd_lin : d ≤ linearInverseWidthThreshold hN hne hbdd hconv P R)
    (v : DriftDiffusionState N Omega) (lam : ℝ) (g : DriftDiffusionCodomain N Omega) :
    DriftDiffusionState N Omega :=
  @dite _ (‖v‖ ≤ R) (Classical.propDecidable _)
    (fun hv ↦ @dite _ (lam ∈ Set.Icc (0 : ℝ) 1) (Classical.propDecidable _)
      (fun hlam ↦
        (driftDiffusionFhCLE hN hne hbdd hconv P v hv hlam hwidth hd_lin).symm g)
      (fun _ ↦ 0))
    (fun _ ↦ 0)

private lemma dite_dite_eq {α : Type*} {p q : Prop} (hp : p) (hq : q)
    (f : p → q → α) (a₀ : α) :
    @dite α p (Classical.propDecidable _)
      (fun hp' ↦ @dite α q (Classical.propDecidable _) (fun hq' ↦ f hp' hq') (fun _ ↦ a₀))
      (fun _ ↦ a₀) = f hp hq :=
  (@dite_eq_left p (Classical.propDecidable _) hp _ _ _).trans
    (@dite_eq_left q (Classical.propDecidable _) hq _ _ _)

private lemma homotopyApproxInv_admissible {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) {R d : ℝ}
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd_lin : d ≤ linearInverseWidthThreshold hN hne hbdd hconv P R)
    {v : DriftDiffusionState N Omega} {lam : ℝ}
    (hv : ‖v‖ ≤ R) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (z : DriftDiffusionCodomain N Omega) :
    ‖driftDiffusionFh hN hbdd hconv P v lam
        (homotopyApproxInv hN hne hbdd hconv P hwidth hd_lin v lam z) - z‖ ≤
      linearInverseNormBound hN hne hbdd hconv P *
        ‖driftDiffusionF hN hbdd hconv P v lam‖ * ‖z‖ ∧
    ‖homotopyApproxInv hN hne hbdd hconv P hwidth hd_lin v lam z‖ ≤
      linearInverseNormBound hN hne hbdd hconv P * ‖z‖ :=
  clm_right_inv_admissible
    (X := DriftDiffusionState N Omega) (Y := DriftDiffusionCodomain N Omega)
    (driftDiffusionFhCLE hN hne hbdd hconv P v hv hlam hwidth hd_lin)
    (driftDiffusionFh hN hbdd hconv P v lam) (driftDiffusionF hN hbdd hconv P v lam)
    (linearInverseNormBound_pos hN hne hbdd hconv P).le
    (fun x ↦ driftDiffusionFhCLE_apply hN hne hbdd hconv P v hv hlam hwidth hd_lin x)
    (norm_driftDiffusionFhCLE_symm_le hN hne hbdd hconv P v hv hlam hwidth hd_lin) z
    (homotopyApproxInv hN hne hbdd hconv P hwidth hd_lin v lam z)
    (dite_dite_eq (α := DriftDiffusionState N Omega) hv hlam
      (fun hv' hlam' ↦
        (driftDiffusionFhCLE hN hne hbdd hconv P v hv' hlam' hwidth hd_lin).symm z) 0)

/-- Continuation half of `Theorem 3.1`: starting from any zero-parameter solution
`driftDiffusionF ... P h₀ 0 = 0`, if `0 < α₀ ≤ 1` and the domain width `d` satisfies both
`d ≤ homotopyBoundWidthThreshold ... α₀` and `d ≤ linearInverseWidthThreshold ... (r + ‖h₀‖)`
with `r = homotopyBallRadius ... α₀ h₀`, then there exists a homotopy solution curve
`h : ℝ → ℋ` in `Metric.ball h₀ r` solving `driftDiffusionF ... P (h λ) λ = 0` for all
`λ ∈ [0, 1]`. -/
theorem exists_driftDiffusion_homotopy_curve_at {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) {d α₀ : ℝ}
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hα_pos : 0 < α₀) (hα_le : α₀ ≤ 1)
    (h₀ : DriftDiffusionState N Omega)
    (hh₀ : driftDiffusionF hN hbdd hconv P h₀ 0 = 0)
    (hd_bound : d ≤ homotopyBoundWidthThreshold hN hne hbdd hconv P α₀)
    (hd_lin : d ≤ linearInverseWidthThreshold hN hne hbdd hconv P
      (homotopyBallRadius hN hne hbdd hconv P α₀ h₀ + ‖h₀‖)) :
    ∃ h : ℝ → DriftDiffusionState N Omega,
      ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        h lam ∈ Metric.ball h₀ (homotopyBallRadius hN hne hbdd hconv P α₀ h₀) ∧
        driftDiffusionF hN hbdd hconv P (h lam) lam = 0 := by
  let C := homotopyLipConst hN hbdd hconv P
  let M := linearInverseNormBound hN hne hbdd hconv P
  let r := homotopyBallRadius hN hne hbdd hconv P α₀ h₀
  let R := r + ‖h₀‖
  have hr_pos : 0 < r := homotopyBallRadius_pos hN hne hbdd hconv P hα_pos hα_le h₀
  have hC_pos : 0 < C := homotopyLipConst_pos hN hbdd hconv P
  have hM_pos : 0 < M := linearInverseNormBound_pos hN hne hbdd hconv P
  have hρ_pos : 0 < max C M := lt_max_of_lt_left hC_pos
  have hd_pos : 0 < d := (hasDomainWidth_def _ _).1 hwidth |>.1
  have hcl : closure (Metric.ball h₀ r) = Metric.closedBall h₀ r := closure_ball h₀ hr_pos.ne'
  have hnorm_cl : ∀ v ∈ closure (Metric.ball h₀ r), ‖v‖ ≤ R := by
    intro v hv
    rw [hcl, Metric.mem_closedBall, dist_eq_norm] at hv
    calc ‖v‖ = ‖(v - h₀) + h₀‖ := by abel_nf
      _ ≤ ‖v - h₀‖ + ‖h₀‖ := norm_add_le _ _
      _ ≤ r + ‖h₀‖ := add_le_add hv le_rfl
  let H := homotopyApproxInv hN hne hbdd hconv P hwidth hd_lin
  have hadm : IsHomotopyAdmissible (Metric.ball h₀ r) (Set.Icc (0 : ℝ) 1)
      (driftDiffusionF hN hbdd hconv P)
      (driftDiffusionFh hN hbdd hconv P)
      (fun v _ ↦ driftDiffusionFlam P v) H C M := by
    refine ⟨Metric.isOpen_ball, (convex_ball h₀ r).isConnected (Metric.nonempty_ball.2 hr_pos),
      Metric.isBounded_Icc 0 1, isConnected_Icc zero_le_one, isClosed_Icc, hC_pos.le, hM_pos.le,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro w _ mu _
      exact (hasFDerivAt_driftDiffusionF_state hN hbdd hconv P w mu).hasFDerivWithinAt
    · intro w _ mu _
      exact (hasFDerivAt_driftDiffusionF_param hN hbdd hconv P w mu).hasFDerivWithinAt
    · intro v _ w _ lam _ mu _
      exact norm_driftDiffusionFh_sub_le hN hbdd hconv P w v mu lam
    · intro v _ w _ lam _ mu _
      exact norm_driftDiffusionFlam_sub_le_homotopyLipConst hN hbdd hconv P w v mu lam
    · intro w hw mu hmu z
      exact homotopyApproxInv_admissible hN hne hbdd hconv P hwidth hd_lin
        (hnorm_cl w hw) hmu z
  let K_mu : ℝ :=
    ‖TauCeti.W1p.value P.a_n‖ + ‖TauCeti.W1p.value P.a_p‖ + (2 * d / Real.sqrt 2) * R
  have hK_mu : ∀ v ∈ Metric.closedBall h₀ r, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      ‖driftDiffusionFlam P v‖ ≤ K_mu := by
    intro v hv _ _
    have hv_cl : v ∈ closure (Metric.ball h₀ r) := hcl ▸ hv
    exact norm_driftDiffusionFlam_le hN P v hwidth (hnorm_cl v hv_cl)
  have hprod_le : max C M * (2 * d / Real.sqrt 2) ≤ α₀ / 2 := by
    have hd' : d ≤ α₀ / (2 * Real.sqrt 2 * max C M) := hd_bound
    have h2 : 2 * d / Real.sqrt 2 ≤ 2 * (α₀ / (2 * Real.sqrt 2 * max C M)) / Real.sqrt 2 := by
      gcongr
    have hcancel : 2 * (α₀ / (2 * Real.sqrt 2 * max C M)) / Real.sqrt 2 =
        α₀ / (2 * max C M) := by
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hs, hρ_pos.ne']
      linarith [hsq]
    have hmul : max C M * (2 * d / Real.sqrt 2) ≤ max C M * (α₀ / (2 * max C M)) :=
      mul_le_mul_of_nonneg_left (h2.trans_eq hcancel) hρ_pos.le
    refine hmul.trans_eq ?_
    field_simp [hρ_pos.ne']
  have hr_bound : max C M * (1 - 0) * (1 + K_mu) ≤ r := by
    have hR_nn : 0 ≤ R := (norm_nonneg h₀).trans (le_add_of_nonneg_left hr_pos.le)
    have h1 : 1 - α₀ / 2 ≠ 0 := by linarith
    have h2 : 2 - α₀ ≠ 0 := by linarith
    have hr_id : max C M * (1 + ‖TauCeti.W1p.value P.a_n‖ + ‖TauCeti.W1p.value P.a_p‖) +
        (α₀ / 2) * (r + ‖h₀‖) = r := by
      have hr_eq : r = (1 / (1 - α₀ / 2)) * max C M *
          (1 + ‖TauCeti.W1p.value P.a_n‖ + ‖TauCeti.W1p.value P.a_p‖) +
          (α₀ / (2 - α₀)) * ‖h₀‖ := rfl
      rw [hr_eq]
      field_simp [h1, h2]
      ring
    calc max C M * (1 - 0) * (1 + K_mu)
        = max C M * (1 + ‖TauCeti.W1p.value P.a_n‖ + ‖TauCeti.W1p.value P.a_p‖) +
            (max C M * (2 * d / Real.sqrt 2)) * R := by
          dsimp only [K_mu]
          ring
      _ ≤ max C M * (1 + ‖TauCeti.W1p.value P.a_n‖ + ‖TauCeti.W1p.value P.a_p‖) +
            (α₀ / 2) * (r + ‖h₀‖) := by
          gcongr
      _ = r := hr_id
  exact exists_homotopy_solution_curve_of_bound zero_le_one hr_pos hadm hh₀ hK_mu hr_bound

/-- Main homotopy existence theorem (`Theorem 3.1`): for $N \in \{2, 3\}$, nonempty bounded open
convex $\Omega \subset \mathbb{R}^N$ of width $d$, and $0 < \alpha_0 \le 1$, if $d < d_0(P)$
(`Proposition 3.1`), $d \le d_2(\alpha_0)$ (`Remark 3.3`), and $d \le d_1(\|h_0\| + r)$
(`Proposition 3.4`) at the unique zero-parameter solution $h_0$, then there exists a unique
$h_0 \in \mathcal{H}$ with $F(h_0, 0) = 0$ and a homotopy solution curve $h_\lambda \in B_r(h_0)$
solving $F(h_\lambda, \lambda) = 0$ for all $\lambda \in [0, 1]$. -/
theorem exists_driftDiffusion_homotopy_curve {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) {d α₀ : ℝ}
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd0 : d < zeroParamWidthThreshold P)
    (hα_pos : 0 < α₀) (hα_le : α₀ ≤ 1)
    (hd_bound : d ≤ homotopyBoundWidthThreshold hN hne hbdd hconv P α₀)
    (hd_lin : ∀ h₀ : DriftDiffusionState N Omega,
      driftDiffusionF hN hbdd hconv P h₀ 0 = 0 →
      d ≤ linearInverseWidthThreshold hN hne hbdd hconv P
        (homotopyBallRadius hN hne hbdd hconv P α₀ h₀ + ‖h₀‖)) :
    ∃ h₀ : DriftDiffusionState N Omega,
      driftDiffusionF hN hbdd hconv P h₀ 0 = 0 ∧
      (∀ h', driftDiffusionF hN hbdd hconv P h' 0 = 0 → h' = h₀) ∧
      ∃ h : ℝ → DriftDiffusionState N Omega,
        ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          h lam ∈ Metric.ball h₀ (homotopyBallRadius hN hne hbdd hconv P α₀ h₀) ∧
          driftDiffusionF hN hbdd hconv P (h lam) lam = 0 := by
  obtain ⟨h₀, hh₀, huniq⟩ :=
    existsUnique_zeroParam_solution hN hne hbdd hconv P hwidth hd0
  obtain ⟨h, hh⟩ := exists_driftDiffusion_homotopy_curve_at hN hne hbdd hconv P hwidth hα_pos
    hα_le h₀ hh₀ hd_bound (hd_lin h₀ hh₀)
  exact ⟨h₀, hh₀, fun h' hh' ↦ huniq h' hh', h, hh⟩

end HomotopyCurveExistence

/-! ### Section 2: Nonnegativity of Carrier Densities (`Theorem 3.2`) -/

section DensityPositivity

private instance instFactOneLeFourHP : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma holderTriple_four_four_two_HP : ENNReal.HolderTriple 4 4 2 := ⟨by
  change ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv (by positivity),
    ← ENNReal.coe_add, ENNReal.coe_inj]
  norm_num⟩

private lemma holderTriple_two_two_one_HP : ENNReal.HolderTriple 2 2 1 := ⟨by
  change ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((1 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv (by positivity),
    ← ENNReal.coe_add, ENNReal.coe_inj]
  norm_num⟩

private lemma setIntegral_abs_mul_le_l2_HP {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, |f x| * |g x| ∂μ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one_HP
  have hmul := eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable
    (hpqr := holderTriple_two_two_one_HP)
  have hint : Integrable (fun x ↦ |f x| * |g x|) μ := hf.norm.integrable_mul hg.norm
  have hof : ENNReal.ofReal (∫ x, |f x| * |g x| ∂μ) = ∫⁻ x, ‖(f • g) x‖ₑ ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr fun x ↦ ?_
    change ENNReal.ofReal (|f x| * |g x|) = ‖f x * g x‖ₑ
    rw [← ofReal_norm, Real.norm_eq_abs, abs_mul]
  have hle_enn : ENNReal.ofReal (∫ x, |f x| * |g x| ∂μ) ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
    rw [hof,
      ← eLpNorm_one_eq_lintegral_eNorm (hf.aestronglyMeasurable.smul hg.aestronglyMeasurable)]
    exact hmul
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hle_enn
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity), ENNReal.toReal_mul] at hto

private lemma abs_setIntegral_mul_sq_le {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : MemLp f 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : MemLp g 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (hg2 : MemLp g 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) :
    |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), f x * g x ^ 2| ≤
      (eLpNorm f 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal *
        (eLpNorm g 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal *
        (eLpNorm g 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two_HP
  have hfg : MemLp (fun x ↦ f x * g x) 2 μ := hf.fun_mul hg
  have hint : Integrable (fun x ↦ |f x * g x| * |g x|) μ := hfg.norm.integrable_mul hg2.norm
  have habs_le : |∫ x in (Omega : Set _), f x * g x ^ 2| ≤
      ∫ x in (Omega : Set _), |f x * g x| * |g x| := by
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hint
      (Filter.Eventually.of_forall fun x ↦ ?_))
    dsimp only
    rw [sq, ← mul_assoc, abs_mul]
  have hcs := setIntegral_abs_mul_le_l2_HP hfg hg2
  have hmul := eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable
    (hpqr := holderTriple_four_four_two_HP)
  have h2 : (eLpNorm (fun x ↦ f x * g x) 2 μ).toReal ≤
      (eLpNorm f 4 μ).toReal * (eLpNorm g 4 μ).toReal := by
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hmul
    rwa [ENNReal.toReal_mul] at hto
  calc |∫ x in (Omega : Set _), f x * g x ^ 2|
      ≤ (eLpNorm (fun x ↦ f x * g x) 2 μ).toReal * (eLpNorm g 2 μ).toReal :=
        habs_le.trans hcs
    _ ≤ ((eLpNorm f 4 μ).toReal * (eLpNorm g 4 μ).toReal) * (eLpNorm g 2 μ).toReal :=
        mul_le_mul_of_nonneg_right h2 ENNReal.toReal_nonneg

private noncomputable def nonnegLaplaceScale {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (R : ℝ) : ℝ :=
  let C₄ := Classical.choose (exists_h1_l4_bound hN hbdd hconv)
  (3 / 2) * C₄ ^ 2 * (2 * max R 0 + ‖P.a_n‖ + ‖P.a_p‖) + ‖P.D‖ / 2

/-- Explicit domain-width threshold $D_0 = D_0(R)$ for `Theorem 3.2` guaranteeing
nonnegativity of both electron and hole densities `n_λ, p_λ` along a bounded homotopy solution
curve `‖h_λ‖ ≤ R` whenever `d < D_0(R)`. -/
def nonnegWidthThreshold {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (R : ℝ) : ℝ :=
  let K_lap := nonnegLaplaceScale hN hbdd hconv P R
  min 1 (2 / max 1 (K_lap * max (P.c_n / P.d_n) (P.c_p / P.d_p)))

/-- Positivity of `nonnegWidthThreshold`. -/
theorem nonnegWidthThreshold_pos {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (R : ℝ) :
    0 < nonnegWidthThreshold hN hbdd hconv P R := by
  dsimp only [nonnegWidthThreshold]
  have h1 : 0 < max 1 (nonnegLaplaceScale hN hbdd hconv P R *
      max (P.c_n / P.d_n) (P.c_p / P.d_p)) := lt_max_of_lt_left one_pos
  exact lt_min one_pos (div_pos (by norm_num) h1)

private lemma norm_w1p0_le_three_halves_grad {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {d : ℝ}
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd1 : d ≤ 1) (w : TauCeti.W1p0 volume Omega 2) :
    ‖w‖ ≤ (3 / 2 : ℝ) * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Omega 2)‖ := by
  have : NeZero N := ⟨by omega⟩
  have hd_pos : 0 < d := (hasDomainWidth_def _ _).1 hwidth |>.1
  have hpoinc : ‖TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2)‖ ≤
      (d / Real.sqrt 2) * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Omega 2)‖ :=
    poincare_l2_le_width_div_sqrt_two hwidth w
  have hsq_eq : ‖w‖ ^ 2 =
      ‖TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2)‖ ^ 2 +
        ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Omega 2)‖ ^ 2 :=
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (w : TauCeti.W1p volume Omega 2)
  have h_real : ∀ (n v g : ℝ), 0 ≤ n → 0 ≤ v → 0 ≤ g →
      n ^ 2 = v ^ 2 + g ^ 2 → v ≤ (d / Real.sqrt 2) * g → n ≤ (3 / 2) * g := by
    intro n v g hn hv hg hnsq hvp
    have h1 : v ^ 2 ≤ ((d / Real.sqrt 2) * g) ^ 2 := (sq_le_sq₀ hv (by positivity)).2 hvp
    have h2 : ((d / Real.sqrt 2) * g) ^ 2 = (d ^ 2 / 2) * g ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    have h3 : d ^ 2 ≤ 1 := by
      calc d ^ 2 = d * d := sq d
        _ ≤ 1 * 1 := mul_le_mul hd1 hd1 hd_pos.le zero_le_one
        _ = 1 := one_mul 1
    have h4 : d ^ 2 / 2 ≤ 1 / 2 := by linarith
    have h5 : v ^ 2 ≤ (1 / 2) * g ^ 2 :=
      (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg g))
    have h6 : n ^ 2 ≤ ((3 / 2) * g) ^ 2 := by
      have hg2 : 0 ≤ g ^ 2 := sq_nonneg g
      linarith
    exact (sq_le_sq₀ hn (by positivity)).1 h6
  exact h_real ‖w‖ _ _ (norm_nonneg w) (norm_nonneg _) (norm_nonneg _) hsq_eq hpoinc

private lemma setIntegral_wkpLaplacian_mul_sq_le {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (h : DriftDiffusionState N Omega)
    {lam d R : ℝ} (hh : ‖h‖ ≤ R) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd1 : d ≤ 1)
    (hf1 : driftDiffusionF1 hbdd P h lam = 0)
    (w : TauCeti.W1p0 volume Omega 2) :
    |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        wkpLaplacian ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u) x *
          (TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2) x) ^ 2| ≤
      d * nonnegLaplaceScale hN hbdd hconv P R *
        ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Omega 2)‖ ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  have hd_pos : 0 < d := (hasDomainWidth_def _ _).1 hwidth |>.1
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  let u : TauCeti.Wkp volume Omega 2 2 := (h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u
  let n : TauCeti.W1p volume Omega 2 := (h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n
  let p : TauCeti.W1p volume Omega 2 := (h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p
  let w₁ : TauCeti.W1p volume Omega 2 := w
  have hlap_eq : wkpLaplacian u =
      lam • (TauCeti.W1p.value n - TauCeti.W1p.value p) - P.dopingL2 hbdd := by
    rw [driftDiffusionF1_apply] at hf1
    have hsub := eq_of_sub_eq_zero hf1
    have hneg : -wkpLaplacian u = P.dopingL2 hbdd -
        lam • (TauCeti.W1p.value n - TauCeti.W1p.value p) := eq_sub_of_add_eq hsub
    calc wkpLaplacian u = -(-wkpLaplacian u) := (neg_neg _).symm
      _ = -(P.dopingL2 hbdd - lam • (TauCeti.W1p.value n - TauCeti.W1p.value p)) := by rw [hneg]
      _ = lam • (TauCeti.W1p.value n - TauCeti.W1p.value p) - P.dopingL2 hbdd := by abel
  have hlap_ae : (wkpLaplacian u : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ]
      fun x ↦ lam * (TauCeti.W1p.value n x - TauCeti.W1p.value p x) -
        (P.D : EuclideanSpace ℝ (Fin N) → ℝ) x := by
    rw [hlap_eq]
    filter_upwards [Lp.coeFn_sub (lam • (TauCeti.W1p.value n - TauCeti.W1p.value p))
        (P.dopingL2 hbdd),
      Lp.coeFn_smul lam (TauCeti.W1p.value n - TauCeti.W1p.value p),
      Lp.coeFn_sub (TauCeti.W1p.value n) (TauCeti.W1p.value p),
      P.dopingL2_apply_ae hbdd] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4]
  have hw4 : MemLp (TauCeti.W1p.value w₁) 4 μ := memLp_value_l4_of_convex hN hbdd hconv w₁
  have hnp4 : MemLp (fun x ↦ lam * (TauCeti.W1p.value n x - TauCeti.W1p.value p x)) 4 μ :=
    ((memLp_value_l4_of_convex hN hbdd hconv n).sub
      (memLp_value_l4_of_convex hN hbdd hconv p)).const_mul lam
  have hw_sq_l2 : MemLp (fun x ↦ (TauCeti.W1p.value w₁ x) ^ 2) 2 μ := by
    have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two_HP
    simpa [sq] using hw4.fun_mul hw4
  have hint1 : Integrable (fun x ↦
      lam * (TauCeti.W1p.value n x - TauCeti.W1p.value p x) * (TauCeti.W1p.value w₁ x) ^ 2) μ := by
    have hprod2 : MemLp (fun x ↦
        lam * (TauCeti.W1p.value n x - TauCeti.W1p.value p x) * TauCeti.W1p.value w₁ x) 2 μ := by
      have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two_HP
      exact hnp4.fun_mul hw4
    have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one_HP
    exact (hprod2.integrable_mul (Lp.memLp (TauCeti.W1p.value w₁))).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; rw [sq]; ring)
  have hint2 : Integrable (fun x ↦
      (P.D : EuclideanSpace ℝ (Fin N) → ℝ) x * (TauCeti.W1p.value w₁ x) ^ 2) μ := by
    have hD_ae := MeasureTheory.Lp.ae_norm_le_norm_top P.D
    have hval_sq_int : Integrable (fun x ↦ (TauCeti.W1p.value w₁ x) ^ 2) μ := by
      have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one_HP
      exact ((Lp.memLp (TauCeti.W1p.value w₁)).norm.integrable_mul
        (Lp.memLp (TauCeti.W1p.value w₁)).norm).congr
        (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply, Real.norm_eq_abs, ← sq,
          sq_abs])
    refine (hval_sq_int.const_mul ‖P.D‖).mono'
      ((Lp.aestronglyMeasurable P.D).mul hval_sq_int.aestronglyMeasurable) ?_
    filter_upwards [hD_ae] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (TauCeti.W1p.value w₁ x)),
      ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have hsplit : ∫ x in (Omega : Set _), wkpLaplacian u x * (TauCeti.W1p.value w₁ x) ^ 2 =
      (∫ x in (Omega : Set _),
        lam * (TauCeti.W1p.value n x - TauCeti.W1p.value p x) * (TauCeti.W1p.value w₁ x) ^ 2) -
      (∫ x in (Omega : Set _),
        (P.D : EuclideanSpace ℝ (Fin N) → ℝ) x * (TauCeti.W1p.value w₁ x) ^ 2) := by
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae ?_
    filter_upwards [hlap_ae] with x hx
    rw [hx]; ring
  let C₄ := Classical.choose (exists_h1_l4_bound hN hbdd hconv)
  have hCv4 := Classical.choose_spec (exists_h1_l4_bound hN hbdd hconv)
  have hpoinc := poincare_l2_le_width_div_sqrt_two hwidth w
  have hw_l2 : (eLpNorm (TauCeti.W1p.value w₁) 2 μ).toReal ≤
      (d / Real.sqrt 2) * ‖TauCeti.W1p.gradient w₁‖ := by
    rw [← Lp.norm_def]; exact hpoinc
  have hw_norm : ‖w‖ ≤ (3 / 2 : ℝ) * ‖TauCeti.W1p.gradient w₁‖ :=
    norm_w1p0_le_three_halves_grad hN hwidth hd1 w
  have hw_l4 : (eLpNorm (TauCeti.W1p.value w₁) 4 μ).toReal ≤
      C₄ * ((3 / 2 : ℝ) * ‖TauCeti.W1p.gradient w₁‖) :=
    (hCv4.2 w₁).trans (mul_le_mul_of_nonneg_left hw_norm hCv4.1.le)
  have hnp_l4 : (eLpNorm (fun x ↦ lam * (TauCeti.W1p.value n x - TauCeti.W1p.value p x))
      4 μ).toReal ≤ C₄ * (2 * max R 0 + ‖P.a_n‖ + ‖P.a_p‖) := by
    have hlam_abs : |lam| ≤ 1 := abs_le.2 ⟨by linarith [hlam.1], hlam.2⟩
    have hn_le : ‖n‖ ≤ max R 0 + ‖P.a_n‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((((le_max_left ‖h.2.1‖ ‖h.2.2‖).trans (le_max_right ‖h.1‖ ‖h.2‖)).trans hh).trans
          (le_max_left _ _)) le_rfl)
    have hp_le : ‖p‖ ≤ max R 0 + ‖P.a_p‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((((le_max_right ‖h.2.1‖ ‖h.2.2‖).trans (le_max_right ‖h.1‖ ‖h.2‖)).trans hh).trans
          (le_max_left _ _)) le_rfl)
    have hsub_ae : (fun x ↦ TauCeti.W1p.value n x - TauCeti.W1p.value p x) =ᵐ[μ]
        TauCeti.W1p.value (n - p) := by
      have hv : TauCeti.W1p.value (n - p) = TauCeti.W1p.value n - TauCeti.W1p.value p := by
        rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
          TauCeti.W1p.valueL_apply]
      rw [hv]; exact (Lp.coeFn_sub (TauCeti.W1p.value n) (TauCeti.W1p.value p)).symm
    have hmul_const := eLpNorm_const_smul lam
      (fun x ↦ TauCeti.W1p.value n x - TauCeti.W1p.value p x) 4 μ
    change eLpNorm (fun x ↦ lam * (TauCeti.W1p.value n x - TauCeti.W1p.value p x)) 4 μ =
      ‖lam‖ₑ * eLpNorm (fun x ↦ TauCeti.W1p.value n x - TauCeti.W1p.value p x) 4 μ at hmul_const
    rw [hmul_const, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg lam), eLpNorm_congr_ae hsub_ae]
    have hnp_norm : ‖n - p‖ ≤ 2 * max R 0 + ‖P.a_n‖ + ‖P.a_p‖ :=
      (norm_sub_le n p).trans (by linarith)
    calc |lam| * (eLpNorm (TauCeti.W1p.value (n - p)) 4 μ).toReal
        ≤ 1 * (C₄ * ‖n - p‖) := mul_le_mul hlam_abs (hCv4.2 (n - p)) ENNReal.toReal_nonneg
          zero_le_one
      _ ≤ C₄ * (2 * max R 0 + ‖P.a_n‖ + ‖P.a_p‖) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hnp_norm hCv4.1.le
  have hb1 : |∫ x in (Omega : Set _),
      lam * (TauCeti.W1p.value n x - TauCeti.W1p.value p x) * (TauCeti.W1p.value w₁ x) ^ 2| ≤
      d * ((3 / 2) * C₄ ^ 2 * (2 * max R 0 + ‖P.a_n‖ + ‖P.a_p‖)) *
        ‖TauCeti.W1p.gradient w₁‖ ^ 2 := by
    have hraw := abs_setIntegral_mul_sq_le hnp4 hw4 (Lp.memLp (TauCeti.W1p.value w₁))
    have hR_nn : 0 ≤ 2 * max R 0 + ‖P.a_n‖ + ‖P.a_p‖ := by positivity
    have hC4_nn := hCv4.1.le
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hd_sqrt : d / Real.sqrt 2 ≤ d := div_le_self hd_pos.le hsqrt_ge
    have h12 :
        (eLpNorm (fun x ↦ lam * (TauCeti.W1p.value n x - TauCeti.W1p.value p x)) 4 μ).toReal *
          (eLpNorm (TauCeti.W1p.value w₁) 4 μ).toReal ≤
        (C₄ * (2 * max R 0 + ‖P.a_n‖ + ‖P.a_p‖)) *
          (C₄ * ((3 / 2 : ℝ) * ‖TauCeti.W1p.gradient w₁‖)) :=
      mul_le_mul hnp_l4 hw_l4 ENNReal.toReal_nonneg (mul_nonneg hC4_nn hR_nn)
    have h123 :
        (eLpNorm (fun x ↦ lam * (TauCeti.W1p.value n x - TauCeti.W1p.value p x)) 4 μ).toReal *
          (eLpNorm (TauCeti.W1p.value w₁) 4 μ).toReal *
          (eLpNorm (TauCeti.W1p.value w₁) 2 μ).toReal ≤
        (C₄ * (2 * max R 0 + ‖P.a_n‖ + ‖P.a_p‖)) *
          (C₄ * ((3 / 2 : ℝ) * ‖TauCeti.W1p.gradient w₁‖)) *
          ((d / Real.sqrt 2) * ‖TauCeti.W1p.gradient w₁‖) :=
      mul_le_mul h12 hw_l2 ENNReal.toReal_nonneg
        (mul_nonneg (mul_nonneg hC4_nn hR_nn) (mul_nonneg hC4_nn (by positivity)))
    calc |∫ x in (Omega : Set _),
          lam * (TauCeti.W1p.value n x - TauCeti.W1p.value p x) * (TauCeti.W1p.value w₁ x) ^ 2|
        ≤ (C₄ * (2 * max R 0 + ‖P.a_n‖ + ‖P.a_p‖)) *
            (C₄ * ((3 / 2 : ℝ) * ‖TauCeti.W1p.gradient w₁‖)) *
            ((d / Real.sqrt 2) * ‖TauCeti.W1p.gradient w₁‖) := hraw.trans h123
      _ = (d / Real.sqrt 2) * ((3 / 2) * C₄ ^ 2 * (2 * max R 0 + ‖P.a_n‖ + ‖P.a_p‖)) *
            ‖TauCeti.W1p.gradient w₁‖ ^ 2 := by ring
      _ ≤ d * ((3 / 2) * C₄ ^ 2 * (2 * max R 0 + ‖P.a_n‖ + ‖P.a_p‖)) *
            ‖TauCeti.W1p.gradient w₁‖ ^ 2 := by
          gcongr
  have hb2 : |∫ x in (Omega : Set _),
      (P.D : EuclideanSpace ℝ (Fin N) → ℝ) x * (TauCeti.W1p.value w₁ x) ^ 2| ≤
      d * (‖P.D‖ / 2) * ‖TauCeti.W1p.gradient w₁‖ ^ 2 := by
    have hD_ae := MeasureTheory.Lp.ae_norm_le_norm_top P.D
    have hval_sq_int : Integrable (fun x ↦ (TauCeti.W1p.value w₁ x) ^ 2) μ := by
      have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one_HP
      exact ((Lp.memLp (TauCeti.W1p.value w₁)).norm.integrable_mul
        (Lp.memLp (TauCeti.W1p.value w₁)).norm).congr
        (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply, Real.norm_eq_abs, ← sq,
          sq_abs])
    have hD_le_ae : ∀ᵐ x ∂μ,
        |(P.D : EuclideanSpace ℝ (Fin N) → ℝ) x * (TauCeti.W1p.value w₁ x) ^ 2| ≤
          ‖P.D‖ * (TauCeti.W1p.value w₁ x) ^ 2 := by
      filter_upwards [hD_ae] with x hx
      rw [abs_mul, abs_of_nonneg (sq_nonneg (TauCeti.W1p.value w₁ x)), ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    have habs_int : |∫ x in (Omega : Set _),
        (P.D : EuclideanSpace ℝ (Fin N) → ℝ) x * (TauCeti.W1p.value w₁ x) ^ 2| ≤
        ‖P.D‖ * ‖TauCeti.W1p.value w₁‖ ^ 2 := by
      have hval_sq_eq : ∫ x in (Omega : Set _), (TauCeti.W1p.value w₁ x) ^ 2 =
          ‖TauCeti.W1p.value w₁‖ ^ 2 := by
        rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.value w₁)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [Real.norm_eq_abs, sq_abs]
      rw [← hval_sq_eq, ← integral_const_mul]
      exact abs_integral_le_integral_abs.trans (integral_mono_ae hint2.norm
        (hval_sq_int.const_mul ‖P.D‖) hD_le_ae)
    have hpoinc_sq : ‖TauCeti.W1p.value w₁‖ ^ 2 ≤
        (d ^ 2 / 2) * ‖TauCeti.W1p.gradient w₁‖ ^ 2 := by
      have h1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hpoinc
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)] at h1
      exact h1
    have hd_sq : d ^ 2 / 2 ≤ d / 2 := by
      have hdd : d ^ 2 ≤ d := by
        calc d ^ 2 = d * d := sq d
          _ ≤ d * 1 := mul_le_mul_of_nonneg_left hd1 hd_pos.le
          _ = d := mul_one d
      linarith
    calc |∫ x in (Omega : Set _),
          (P.D : EuclideanSpace ℝ (Fin N) → ℝ) x * (TauCeti.W1p.value w₁ x) ^ 2|
        ≤ ‖P.D‖ * ((d ^ 2 / 2) * ‖TauCeti.W1p.gradient w₁‖ ^ 2) :=
          habs_int.trans (mul_le_mul_of_nonneg_left hpoinc_sq (norm_nonneg _))
      _ ≤ ‖P.D‖ * ((d / 2) * ‖TauCeti.W1p.gradient w₁‖ ^ 2) := by gcongr
      _ = d * (‖P.D‖ / 2) * ‖TauCeti.W1p.gradient w₁‖ ^ 2 := by ring
  rw [hsplit]
  calc |(_ - _)| ≤ |_| + |_| := abs_sub _ _
    _ ≤ d * ((3 / 2) * C₄ ^ 2 * (2 * max R 0 + ‖P.a_n‖ + ‖P.a_p‖)) *
          ‖TauCeti.W1p.gradient w₁‖ ^ 2 +
        d * (‖P.D‖ / 2) * ‖TauCeti.W1p.gradient w₁‖ ^ 2 := add_le_add hb1 hb2
    _ = d * nonnegLaplaceScale hN hbdd hconv P R *
          ‖TauCeti.W1p.gradient w₁‖ ^ 2 := by
        dsimp only [nonnegLaplaceScale]; ring

private lemma neg_test_flux_eq {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (d_diff c : ℝ) (u : TauCeti.Wkp volume Omega 2 2) (z : TauCeti.W1p volume Omega 2)
    (sgn : ℝ) (w : TauCeti.W1p0 volume Omega 2)
    (hw_eq : (w : TauCeti.W1p volume Omega 2) = TauCeti.W1p.posPart (by norm_num) (-z))
    (hflux0 : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      ⟪d_diff • TauCeti.W1p.gradient z x +
          sgn • ((c * TauCeti.W1p.value z x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x),
        TauCeti.W1p.gradient (w : TauCeti.W1p volume Omega 2) x⟫_ℝ = 0) :
    d_diff * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Omega 2)‖ ^ 2 -
      sgn * (c / 2) * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        wkpLaplacian u x * (TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2) x) ^ 2 = 0 := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  let w₁ : TauCeti.W1p volume Omega 2 := w
  have hv_ae : TauCeti.W1p.value w₁ =ᵐ[μ] fun x ↦ max (-TauCeti.W1p.value z x) 0 := by
    have h1 : TauCeti.W1p.value w₁ = Lp.posPart (TauCeti.W1p.value (-z)) := by
      change TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2) = _
      rw [hw_eq, TauCeti.W1p.value_posPart]
    rw [h1]
    filter_upwards [Lp.coeFn_posPart (TauCeti.W1p.value (-z)),
      TauCeti.W1p.value_neg_ae (mu := volume) (Omega := Omega) (p := 2) z] with x hx1 hx2
    rw [hx1, hx2, Pi.neg_apply]
  have hg_ae : TauCeti.W1p.gradient w₁ =ᵐ[μ]
      {x | 0 < TauCeti.W1p.value (-z) x}.indicator (TauCeti.W1p.gradient (-z)) := by
    change TauCeti.W1p.gradient (w : TauCeti.W1p volume Omega 2) =ᵐ[μ] _
    rw [hw_eq]
    exact TauCeti.W1p.gradient_posPart_ae (by norm_num) (-z)
  have hintegrand : ∀ᵐ x ∂μ,
      -(⟪d_diff • TauCeti.W1p.gradient z x +
          sgn • ((c * TauCeti.W1p.value z x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x),
        TauCeti.W1p.gradient w₁ x⟫_ℝ) =
      d_diff * ‖TauCeti.W1p.gradient w₁ x‖ ^ 2 +
        sgn * (c / 2) * ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
          (2 * TauCeti.W1p.value w₁ x) • TauCeti.W1p.gradient w₁ x⟫_ℝ := by
    have hg_neg : TauCeti.W1p.gradient (-z) = -TauCeti.W1p.gradient z :=
      TauCeti.W1p.gradient_neg z
    filter_upwards [hv_ae, hg_ae,
      TauCeti.W1p.value_neg_ae (mu := volume) (Omega := Omega) (p := 2) z,
      Lp.coeFn_neg (TauCeti.W1p.gradient z)] with x hv hg hvn hgn
    rw [Pi.neg_apply] at hvn
    rw [hg]
    by_cases hpos : 0 < TauCeti.W1p.value (-z) x
    · have hzx : TauCeti.W1p.value z x < 0 := by linarith
      have hwx : TauCeti.W1p.value w₁ x = -TauCeti.W1p.value z x := by
        rw [hv, max_eq_left (by linarith)]
      have hgwx : {y | 0 < TauCeti.W1p.value (-z) y}.indicator
          (TauCeti.W1p.gradient (-z) : _ → EuclideanSpace ℝ (Fin N)) x =
          -TauCeti.W1p.gradient z x := by
        rw [indicator_of_mem hpos, hg_neg, hgn, Pi.neg_apply]
      rw [hgwx, hwx]
      simp only [inner_neg_right, inner_add_left, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, norm_neg, real_inner_comm,
        real_inner_self_eq_norm_sq]
      ring
    · have hnot : 0 ≤ TauCeti.W1p.value z x := by linarith
      have hwx : TauCeti.W1p.value w₁ x = 0 := by
        rw [hv, max_eq_right (by linarith)]
      have hgwx : {y | 0 < TauCeti.W1p.value (-z) y}.indicator
          (TauCeti.W1p.gradient (-z) : _ → EuclideanSpace ℝ (Fin N)) x = 0 := by
        rw [indicator_of_notMem hpos]
      rw [hgwx, hwx]
      simp
  have h1 : ∫ x in (Omega : Set _),
      (d_diff * ‖TauCeti.W1p.gradient w₁ x‖ ^ 2 +
        sgn * (c / 2) * ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
          (2 * TauCeti.W1p.value w₁ x) • TauCeti.W1p.gradient w₁ x⟫_ℝ) = 0 := by
    have hneg_zero : ∫ x in (Omega : Set _),
        -(⟪d_diff • TauCeti.W1p.gradient z x +
            sgn • ((c * TauCeti.W1p.value z x) •
              TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x),
          TauCeti.W1p.gradient w₁ x⟫_ℝ) = 0 := by
      rw [integral_neg, hflux0, neg_zero]
    rw [← hneg_zero]
    exact integral_congr_ae (Filter.EventuallyEq.symm hintegrand)
  have hi_a : Integrable (fun x ↦ d_diff * ‖TauCeti.W1p.gradient w₁ x‖ ^ 2) μ := by
    have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one_HP
    exact (((Lp.memLp (TauCeti.W1p.gradient w₁)).norm.integrable_mul
      (Lp.memLp (TauCeti.W1p.gradient w₁)).norm).const_mul d_diff).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply, ← sq])
  have hi_b : Integrable (fun x ↦ sgn * (c / 2) *
      ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
        (2 * TauCeti.W1p.value w₁ x) • TauCeti.W1p.gradient w₁ x⟫_ℝ) μ := by
    have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two_HP
    have hv2 : MemLp (fun x ↦ 2 * TauCeti.W1p.value w₁ x) 4 μ :=
      (memLp_value_l4_of_convex hN hbdd hconv w₁).const_mul 2
    have hprod : MemLp (fun x ↦ (2 * TauCeti.W1p.value w₁ x) •
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x) 2 μ :=
      hv2.smul (memLp_grad_wkp2_l4 hN hbdd hconv u)
    have hint_raw : Integrable (fun x ↦ ⟪(2 * TauCeti.W1p.value w₁ x) •
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
          TauCeti.W1p.gradient w₁ x⟫_ℝ) μ := by
      have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one_HP
      exact (hprod.norm.integrable_mul (Lp.memLp (TauCeti.W1p.gradient w₁)).norm).mono'
        (hprod.aestronglyMeasurable.inner (Lp.memLp _).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
    refine (hint_raw.const_mul (sgn * (c / 2))).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [integral_add hi_a hi_b, integral_const_mul, integral_const_mul,
    TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
    setIntegral_inner_gradient_mul_self_wkp2_w1p0 hN hbdd hconv u w] at h1
  linarith

private lemma ae_nonneg_of_neg_test_flux {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (h : DriftDiffusionState N Omega)
    {lam d R d_diff c sgn : ℝ} (hd_diff : 0 < d_diff) (hc : 0 < c) (hsgn : |sgn| = 1)
    (hcd : c / d_diff ≤ max (P.c_n / P.d_n) (P.c_p / P.d_p))
    (hh : ‖h‖ ≤ R) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd : d < nonnegWidthThreshold hN hbdd hconv P R)
    (hf1 : driftDiffusionF1 hbdd P h lam = 0)
    (ζ : TauCeti.W1p0 volume Omega 2) (a : TauCeti.W1p volume Omega 2)
    (ha_nn : TauCeti.W1p.posPart (by norm_num) (-a) ∈ TauCeti.w1p0Submodule volume Omega 2)
    (hflux : ∀ φ : TauCeti.W1p0 volume Omega 2,
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪d_diff • TauCeti.W1p.gradient ((ζ : TauCeti.W1p volume Omega 2) + a) x +
            sgn • ((c * TauCeti.W1p.value ((ζ : TauCeti.W1p volume Omega 2) + a) x) •
              TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
                ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) x),
          TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ = 0) :
    ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
      0 ≤ TauCeti.W1p.value ((ζ : TauCeti.W1p volume Omega 2) + a) x := by
  have : NeZero N := ⟨by omega⟩
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hd_pos : 0 < d := (hasDomainWidth_def _ _).1 hwidth |>.1
  have hd1 : d ≤ 1 := hd.le.trans (min_le_left _ _)
  let u : TauCeti.Wkp volume Omega 2 2 := (h.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u
  let z : TauCeti.W1p volume Omega 2 := (ζ : TauCeti.W1p volume Omega 2) + a
  let w₀ : TauCeti.W1p volume Omega 2 := TauCeti.W1p.posPart (by norm_num) (-z)
  have hw₀_mem : w₀ ∈ TauCeti.w1p0Submodule volume Omega 2 := by
    have huz : -z - -a ∈ TauCeti.w1p0Submodule volume Omega 2 := by
      have heq : -z - -a = -(ζ : TauCeti.W1p volume Omega 2) := by dsimp only [z]; abel
      rw [heq]
      exact Submodule.neg_mem _ ζ.2
    have hgw : TauCeti.W1p.posPart (by norm_num) (-a - 0) ∈
        TauCeti.w1p0Submodule volume Omega 2 := by
      rw [sub_zero]
      exact ha_nn
    have hmem : TauCeti.W1p.posPart (by norm_num) (-z - 0) ∈
        TauCeti.w1p0Submodule volume Omega 2 :=
      TauCeti.PDE.posPart_sub_mem_w1p0Submodule huz hgw
    rw [sub_zero] at hmem
    exact hmem
  let w : TauCeti.W1p0 volume Omega 2 := ⟨w₀, hw₀_mem⟩
  have hneg := neg_test_flux_eq hN hbdd hconv d_diff c u z sgn w rfl (hflux w)
  have hlap := setIntegral_wkpLaplacian_mul_sq_le hN hbdd hconv P h hh hlam hwidth hd1 hf1 w
  let K_lap := nonnegLaplaceScale hN hbdd hconv P R
  have hK_nn : 0 ≤ K_lap := by
    dsimp only [K_lap, nonnegLaplaceScale]
    have hC4 := (Classical.choose_spec (exists_h1_l4_bound hN hbdd hconv)).1.le
    positivity
  have hd2 : d < 2 / max 1 (K_lap * max (P.c_n / P.d_n) (P.c_p / P.d_p)) :=
    lt_of_lt_of_le hd (min_le_right _ _)
  let M := max 1 (K_lap * max (P.c_n / P.d_n) (P.c_p / P.d_p))
  have hM_pos : 0 < M := lt_max_of_lt_left one_pos
  have hdM : d * M < 2 := (lt_div_iff₀ hM_pos).1 hd2
  have hKM : K_lap * (c / d_diff) ≤ M :=
    (mul_le_mul_of_nonneg_left hcd hK_nn).trans (le_max_right _ _)
  have hstrict : (c / 2) * (d * K_lap) < d_diff := by
    have h1 : d * (K_lap * (c / d_diff)) ≤ d * M := mul_le_mul_of_nonneg_left hKM hd_pos.le
    have h2 : d * (K_lap * (c / d_diff)) < 2 := lt_of_le_of_lt h1 hdM
    have h3 : (d_diff / 2) * (d * (K_lap * (c / d_diff))) < (d_diff / 2) * 2 :=
      mul_lt_mul_of_pos_left h2 (by positivity)
    have hL : (d_diff / 2) * (d * (K_lap * (c / d_diff))) = (c / 2) * (d * K_lap) := by
      field_simp [hd_diff.ne']
    have hR : (d_diff / 2) * 2 = d_diff := by ring
    rwa [hL, hR] at h3
  have hquad : d_diff * ‖TauCeti.W1p.gradient w₀‖ ^ 2 ≤
      (c / 2) * (d * K_lap) * ‖TauCeti.W1p.gradient w₀‖ ^ 2 := by
    have heq : d_diff * ‖TauCeti.W1p.gradient w₀‖ ^ 2 =
        sgn * (c / 2) * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          wkpLaplacian u x * (TauCeti.W1p.value w₀ x) ^ 2 := by
      linarith [hneg]
    calc d_diff * ‖TauCeti.W1p.gradient w₀‖ ^ 2
        = sgn * (c / 2) * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            wkpLaplacian u x * (TauCeti.W1p.value w₀ x) ^ 2 := heq
      _ ≤ |sgn * (c / 2) * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            wkpLaplacian u x * (TauCeti.W1p.value w₀ x) ^ 2| := le_abs_self _
      _ = (c / 2) * |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            wkpLaplacian u x * (TauCeti.W1p.value w₀ x) ^ 2| := by
          rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos (by positivity)]
      _ ≤ (c / 2) * (d * K_lap * ‖TauCeti.W1p.gradient w₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hlap (by positivity)
      _ = (c / 2) * (d * K_lap) * ‖TauCeti.W1p.gradient w₀‖ ^ 2 := by ring
  have hg_sq0 : ‖TauCeti.W1p.gradient w₀‖ ^ 2 = 0 := by
    by_contra hne0
    have hpos : 0 < ‖TauCeti.W1p.gradient w₀‖ ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne0)
    have := mul_lt_mul_of_pos_right hstrict hpos
    linarith
  have hg0 : ‖TauCeti.W1p.gradient w₀‖ = 0 := sq_eq_zero_iff.1 hg_sq0
  have hv0 : TauCeti.W1p.value w₀ = 0 := by
    have hp := poincare_l2_le_width_div_sqrt_two hwidth w
    change ‖TauCeti.W1p.value w₀‖ ≤ (d / Real.sqrt 2) * ‖TauCeti.W1p.gradient w₀‖ at hp
    rw [hg0, mul_zero] at hp
    exact norm_eq_zero.1 (le_antisymm hp (norm_nonneg _))
  have hv_ae : TauCeti.W1p.value w₀ =ᵐ[μ] fun x ↦ max (-TauCeti.W1p.value z x) 0 := by
    change TauCeti.W1p.value (TauCeti.W1p.posPart (by norm_num) (-z)) =ᵐ[μ] _
    rw [TauCeti.W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (TauCeti.W1p.value (-z)),
      TauCeti.W1p.value_neg_ae (mu := volume) (Omega := Omega) (p := 2) z] with x hx1 hx2
    rw [hx1, hx2, Pi.neg_apply]
  filter_upwards [hv_ae, hv0 ▸ Lp.coeFn_zero ℝ 2 μ] with x hx1 hx2
  have hmax : max (-TauCeti.W1p.value z x) 0 = 0 := hx1.symm.trans hx2
  have hneg_le : -TauCeti.W1p.value z x ≤ 0 := (le_max_left _ _).trans_eq hmax
  linarith

private lemma flux_eq_zero_of_F2_eq_zero {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (hh : DriftDiffusionState N Omega)
    (hf2 : driftDiffusionF2 hN hbdd hconv P hh = 0)
    (φ : TauCeti.W1p0 volume Omega 2) :
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      ⟪P.d_n • TauCeti.W1p.gradient ((hh.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) x +
          (-1 : ℝ) • ((P.c_n * TauCeti.W1p.value
            ((hh.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
              ((hh.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) x),
        TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ = 0 := by
  have h0 : driftDiffusionF2 hN hbdd hconv P hh φ = 0 :=
    congrArg (fun g : StrongDual ℝ (TauCeti.W1p0 volume Omega 2) ↦ g φ) hf2
  rw [driftDiffusionF2_apply hN hbdd hconv P hh φ] at h0
  have hint :
      (fun x ↦ ⟪P.d_n • TauCeti.W1p.gradient
          ((hh.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) x +
          (-1 : ℝ) • ((P.c_n * TauCeti.W1p.value
            ((hh.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
              ((hh.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) x),
        TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ) =
      (fun x ↦ ⟪P.d_n • TauCeti.W1p.gradient
          ((hh.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) x -
          (P.c_n * TauCeti.W1p.value
            ((hh.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
              ((hh.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) x,
        TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ) := by
    funext x
    rw [neg_one_smul, ← sub_eq_add_neg]
  rw [hint]
  exact h0

private lemma flux_eq_zero_of_F3_eq_zero {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) (hh : DriftDiffusionState N Omega)
    (hf3 : driftDiffusionF3 hN hbdd hconv P hh = 0)
    (ψ : TauCeti.W1p0 volume Omega 2) :
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      ⟪P.d_p • TauCeti.W1p.gradient ((hh.2.2 : TauCeti.W1p volume Omega 2) + P.a_p) x +
          (1 : ℝ) • ((P.c_p * TauCeti.W1p.value
            ((hh.2.2 : TauCeti.W1p volume Omega 2) + P.a_p) x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
              ((hh.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) x),
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ = 0 := by
  have h0 : driftDiffusionF3 hN hbdd hconv P hh ψ = 0 :=
    congrArg (fun g : StrongDual ℝ (TauCeti.W1p0 volume Omega 2) ↦ g ψ) hf3
  rw [driftDiffusionF3_apply hN hbdd hconv P hh ψ] at h0
  have hint :
      (fun x ↦ ⟪P.d_p • TauCeti.W1p.gradient
          ((hh.2.2 : TauCeti.W1p volume Omega 2) + P.a_p) x +
          (1 : ℝ) • ((P.c_p * TauCeti.W1p.value
            ((hh.2.2 : TauCeti.W1p volume Omega 2) + P.a_p) x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
              ((hh.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) x),
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ) =
      (fun x ↦ ⟪P.d_p • TauCeti.W1p.gradient
          ((hh.2.2 : TauCeti.W1p volume Omega 2) + P.a_p) x +
          (P.c_p * TauCeti.W1p.value
            ((hh.2.2 : TauCeti.W1p volume Omega 2) + P.a_p) x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
              ((hh.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) x,
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ) := by
    funext x
    rw [one_smul]
  rw [hint]
  exact h0

/-- Nonnegativity of carrier densities (`Theorem 3.2`): if $h_\lambda = (\rho_\lambda,
\sigma_\lambda, \tau_\lambda)$ solves $F(h_\lambda, \lambda) = 0$ with $\|h_\lambda\| \le R$
for $\lambda \in [0, 1]$, the boundary data $a_n, a_p$ are nonnegative on $\partial\Omega$ in the
trace sense $(-a_n)^+, (-a_p)^+ \in H^1_0(\Omega)$, and the domain width satisfies
$d < D_0(R)$ (`nonnegWidthThreshold`), then $n_\lambda \ge 0$ and $p_\lambda \ge 0$ almost
everywhere on $\Omega$ for all $\lambda \in [0, 1]$. -/
theorem ae_nonneg_densities_of_homotopy_solution {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) {d R : ℝ}
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd : d < nonnegWidthThreshold hN hbdd hconv P R)
    (ha_n : TauCeti.W1p.posPart (by norm_num) (-P.a_n) ∈ TauCeti.w1p0Submodule volume Omega 2)
    (ha_p : TauCeti.W1p.posPart (by norm_num) (-P.a_p) ∈ TauCeti.w1p0Submodule volume Omega 2)
    (h : ℝ → DriftDiffusionState N Omega)
    (hbound : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ‖h lam‖ ≤ R)
    (hsol : ∀ lam ∈ Set.Icc (0 : ℝ) 1, driftDiffusionF hN hbdd hconv P (h lam) lam = 0) :
    ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
        0 ≤ TauCeti.W1p.value (((h lam).2.1 : TauCeti.W1p volume Omega 2) + P.a_n) x) ∧
      (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
        0 ≤ TauCeti.W1p.value (((h lam).2.2 : TauCeti.W1p volume Omega 2) + P.a_p) x) := by
  intro lam hlam
  have hF := hsol lam hlam
  have hf1 : driftDiffusionF1 hbdd P (h lam) lam = 0 := congrArg Prod.fst hF
  have hf2 : driftDiffusionF2 hN hbdd hconv P (h lam) = 0 :=
    congrArg (fun g : DriftDiffusionCodomain N Omega ↦ g.2.1) hF
  have hf3 : driftDiffusionF3 hN hbdd hconv P (h lam) = 0 :=
    congrArg (fun g : DriftDiffusionCodomain N Omega ↦ g.2.2) hF
  exact
    ⟨ae_nonneg_of_neg_test_flux hN hbdd hconv P (h lam) (sgn := -1)
        P.hd_n P.hc_n (by norm_num) (le_max_left _ _) (hbound lam hlam) hlam hwidth hd hf1
        (h lam).2.1 P.a_n ha_n (flux_eq_zero_of_F2_eq_zero hN hbdd hconv P (h lam) hf2),
     ae_nonneg_of_neg_test_flux hN hbdd hconv P (h lam) (sgn := 1)
        P.hd_p P.hc_p (by norm_num) (le_max_right _ _) (hbound lam hlam) hlam hwidth hd hf1
        (h lam).2.2 P.a_p ha_p (flux_eq_zero_of_F3_eq_zero hN hbdd hconv P (h lam) hf3)⟩

end DensityPositivity

/-! ### Section 3: Simultaneous Non-Vacuity on Narrow Rectangular Boxes -/

section NonVacuity

private lemma ae_eq_zero_of_lp_eq_zero_HP {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : Lp E 2 μ} (hf : f = 0) : ∀ᵐ x ∂μ, f x = 0 := by
  rw [hf]
  exact Lp.coeFn_zero E 2 μ

private lemma add_zero_smul_sub_zero_HP {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b c : E} (ha : a = 0) (hc : c = 0) : -a + (0 : ℝ) • b - c = 0 := by
  rw [ha, hc, neg_zero, zero_smul, add_zero, sub_zero]

private lemma nonvac_F_zero {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega)
    (hD : P.D = 0) (ha_u : P.a_u = 0)
    (hgn : TauCeti.W1p.gradient P.a_n = 0) (hgp : TauCeti.W1p.gradient P.a_p = 0) :
    driftDiffusionF hN hbdd hconv P 0 0 = 0 := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hcoe_u0 : ((0 : DriftDiffusionState N Omega).1 : TauCeti.Wkp volume Omega 2 2) = 0 := rfl
  have hcoe_n0 : ((0 : DriftDiffusionState N Omega).2.1 : TauCeti.W1p volume Omega 2) = 0 := rfl
  have hcoe_p0 : ((0 : DriftDiffusionState N Omega).2.2 : TauCeti.W1p volume Omega 2) = 0 := rfl
  have hgu0_glob : TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
      (((0 : DriftDiffusionState N Omega).1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) = 0 := by
    rw [hcoe_u0, ha_u, zero_add, ← TauCeti.Wkp.firstOrderL_apply, ← TauCeti.W1p.gradientL_apply,
      map_zero, map_zero]
  have hgu0_ae := ae_eq_zero_of_lp_eq_zero_HP hgu0_glob
  rw [driftDiffusionF_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have h1 : wkpLaplacian
        (((0 : DriftDiffusionState N Omega).1 : TauCeti.Wkp volume Omega 2 2) + P.a_u) = 0 := by
      rw [hcoe_u0, ha_u, zero_add, ← wkpLaplacianL_apply, map_zero]
    have h2 : P.dopingL2 hbdd = 0 := by
      refine Lp.ext ?_
      filter_upwards [P.dopingL2_apply_ae hbdd, Lp.coeFn_zero ℝ 2 μ, Lp.coeFn_zero ℝ ∞ μ]
        with x hx hz1 hz2
      have h0_pt : ∀ (a b c : ℝ), a = b → b = c → a = c := fun _ _ _ ha hb ↦ ha.trans hb
      have hD_pt : (P.D : _ → ℝ) x = 0 := by rw [hD]; exact hz2
      exact h0_pt _ _ _ hx (hD_pt.trans hz1.symm)
    exact (driftDiffusionF1_apply hbdd P 0 0).trans (add_zero_smul_sub_zero_HP h1 h2)
  · refine ContinuousLinearMap.ext fun φ ↦ ?_
    change driftDiffusionF2 hN hbdd hconv P 0 φ = 0
    refine (driftDiffusionF2_apply hN hbdd hconv P 0 φ).trans ?_
    have hg0 : TauCeti.W1p.gradient
        (((0 : DriftDiffusionState N Omega).2.1 : TauCeti.W1p volume Omega 2) + P.a_n) = 0 := by
      rw [hcoe_n0, zero_add, hgn]
    have hgn_ae := ae_eq_zero_of_lp_eq_zero_HP hg0
    have hcongr : ∀ᵐ x ∂μ,
        ⟪P.d_n • TauCeti.W1p.gradient
            (((0 : DriftDiffusionState N Omega).2.1 : TauCeti.W1p volume Omega 2) + P.a_n) x -
            (P.c_n * TauCeti.W1p.value
              (((0 : DriftDiffusionState N Omega).2.1 : TauCeti.W1p volume Omega 2) + P.a_n) x) •
              TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
                (((0 : DriftDiffusionState N Omega).1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) x,
          TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ = 0 := by
      filter_upwards [hgn_ae, hgu0_ae] with x hgn_pt hgu_pt
      have h0_pt : ∀ (g gu : EuclideanSpace ℝ (Fin N)) (v : ℝ),
          g = 0 → gu = 0 →
          ⟪P.d_n • g - (P.c_n * v) • gu,
            TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ = 0 := by
        rintro _ _ _ rfl rfl
        simp only [smul_zero, sub_zero, inner_zero_left]
      exact h0_pt _ _ _ hgn_pt hgu_pt
    rw [integral_congr_ae hcongr, integral_zero]
  · refine ContinuousLinearMap.ext fun ψ ↦ ?_
    change driftDiffusionF3 hN hbdd hconv P 0 ψ = 0
    refine (driftDiffusionF3_apply hN hbdd hconv P 0 ψ).trans ?_
    have hg0 : TauCeti.W1p.gradient
        (((0 : DriftDiffusionState N Omega).2.2 : TauCeti.W1p volume Omega 2) + P.a_p) = 0 := by
      rw [hcoe_p0, zero_add, hgp]
    have hgp_ae := ae_eq_zero_of_lp_eq_zero_HP hg0
    have hcongr : ∀ᵐ x ∂μ,
        ⟪P.d_p • TauCeti.W1p.gradient
            (((0 : DriftDiffusionState N Omega).2.2 : TauCeti.W1p volume Omega 2) + P.a_p) x +
            (P.c_p * TauCeti.W1p.value
              (((0 : DriftDiffusionState N Omega).2.2 : TauCeti.W1p volume Omega 2) + P.a_p) x) •
              TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
                (((0 : DriftDiffusionState N Omega).1 : TauCeti.Wkp volume Omega 2 2) + P.a_u)) x,
          TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ = 0 := by
      filter_upwards [hgp_ae, hgu0_ae] with x hgp_pt hgu_pt
      have h0_pt : ∀ (g gu : EuclideanSpace ℝ (Fin N)) (v : ℝ),
          g = 0 → gu = 0 →
          ⟪P.d_p • g + (P.c_p * v) • gu,
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ = 0 := by
        rintro _ _ _ rfl rfl
        simp only [smul_zero, add_zero, inner_zero_left]
      exact h0_pt _ _ _ hgp_pt hgu_pt
    rw [integral_congr_ae hcongr, integral_zero]

private lemma norm_le_of_mem_ball_eq_zero {X : Type*} [NormedAddCommGroup X]
    {x h₀ : X} {r R : ℝ} (hz : h₀ = 0) (hball : x ∈ Metric.ball h₀ r) (hr : r ≤ R) :
    ‖x‖ ≤ R := by
  subst hz
  rw [Metric.mem_ball, dist_zero_right] at hball
  exact hball.le.trans hr

private lemma nonvac_homotopy_from_params {N : ℕ} (hN : N = 2 ∨ N = 3)
    (Omega : Opens (EuclideanSpace ℝ (Fin N)))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) {d R_ub : ℝ}
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd0 : d < zeroParamWidthThreshold P)
    (hd_bound : d ≤ homotopyBoundWidthThreshold hN hne hbdd hconv P 1)
    (hF0 : driftDiffusionF hN hbdd hconv P 0 0 = 0)
    (hr0_bd : homotopyBallRadius hN hne hbdd hconv P 1 0 ≤ R_ub)
    (hd_lin : ∀ h₀' : DriftDiffusionState N Omega,
      driftDiffusionF hN hbdd hconv P h₀' 0 = 0 →
      d ≤ linearInverseWidthThreshold hN hne hbdd hconv P
        (homotopyBallRadius hN hne hbdd hconv P 1 h₀' + ‖h₀'‖))
    (hd_nonneg : d < nonnegWidthThreshold hN hbdd hconv P R_ub)
    (hconst_n : TauCeti.W1p.posPart (by norm_num) (-P.a_n) ∈
      TauCeti.w1p0Submodule volume Omega 2)
    (hconst_p : TauCeti.W1p.posPart (by norm_num) (-P.a_p) ∈
      TauCeti.w1p0Submodule volume Omega 2)
    (ha_ae : ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
      TauCeti.W1p.value P.a_n x = 1 ∧ TauCeti.W1p.value P.a_p x = 1) :
    ∃ (P' : DriftDiffusionParams N Omega) (R : ℝ)
      (h₀ : DriftDiffusionState N Omega) (h : ℝ → DriftDiffusionState N Omega),
      d < zeroParamWidthThreshold P' ∧
      d ≤ homotopyBoundWidthThreshold hN hne hbdd hconv P' 1 ∧
      d ≤ linearInverseWidthThreshold hN hne hbdd hconv P'
        (homotopyBallRadius hN hne hbdd hconv P' 1 h₀ + ‖h₀‖) ∧
      d < nonnegWidthThreshold hN hbdd hconv P' R ∧
      TauCeti.W1p.posPart (by norm_num) (-P'.a_n) ∈ TauCeti.w1p0Submodule volume Omega 2 ∧
      TauCeti.W1p.posPart (by norm_num) (-P'.a_p) ∈ TauCeti.w1p0Submodule volume Omega 2 ∧
      (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
        TauCeti.W1p.value P'.a_n x = 1 ∧ TauCeti.W1p.value P'.a_p x = 1) ∧
      driftDiffusionF hN hbdd hconv P' h₀ 0 = 0 ∧
      (∀ h', driftDiffusionF hN hbdd hconv P' h' 0 = 0 → h' = h₀) ∧
      ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        h lam ∈ Metric.ball h₀ (homotopyBallRadius hN hne hbdd hconv P' 1 h₀) ∧
        ‖h lam‖ ≤ R ∧
        driftDiffusionF hN hbdd hconv P' (h lam) lam = 0 ∧
        (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
          0 ≤ TauCeti.W1p.value (((h lam).2.1 : TauCeti.W1p volume Omega 2) + P'.a_n) x) ∧
        (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
          0 ≤ TauCeti.W1p.value (((h lam).2.2 : TauCeti.W1p volume Omega 2) + P'.a_p) x) := by
  obtain ⟨h₀, hh₀, huniq, h, hh⟩ := exists_driftDiffusion_homotopy_curve hN hne hbdd hconv P hwidth
    hd0 zero_lt_one le_rfl hd_bound hd_lin
  have hzero_h0 : h₀ = 0 := (huniq 0 hF0).symm
  have hr_le : homotopyBallRadius hN hne hbdd hconv P 1 h₀ ≤ R_ub :=
    (congrArg (homotopyBallRadius hN hne hbdd hconv P 1) hzero_h0).le.trans hr0_bd
  have hbound_h : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ‖h lam‖ ≤ R_ub :=
    fun lam hlam ↦ norm_le_of_mem_ball_eq_zero (X := DriftDiffusionState N Omega)
      hzero_h0 (hh lam hlam).1 hr_le
  have hnonneg := ae_nonneg_densities_of_homotopy_solution hN hbdd hconv P hwidth hd_nonneg
    hconst_n hconst_p h hbound_h (fun lam hlam ↦ (hh lam hlam).2)
  exact ⟨P, R_ub, h₀, h, hd0, hd_bound, hd_lin h₀ hh₀,
    hd_nonneg, hconst_n, hconst_p, ha_ae, hh₀, huniq, fun lam hlam ↦
      ⟨(hh lam hlam).1, hbound_h lam hlam, (hh lam hlam).2,
        (hnonneg lam hlam).1, (hnonneg lam hlam).2⟩⟩

private lemma nonvac_core {N : ℕ} (hN : N = 2 ∨ N = 3)
    (Omega : Opens (EuclideanSpace ℝ (Fin N)))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hfin : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    {d : ℝ} (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd1 : d ≤ 1) (hd_sixteenth : d ≤ Real.sqrt 2 / 16)
    (hd_frac : d ≤ 1 / 100)
    (hcomp1 : d ≤ Real.sqrt 2 / (4 * max 1
      ‖((convexDirichletLaplacianCLE hN hne hbdd hconv).symm :
        Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
          TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2)‖))
    (hM4 : ∀ P : DriftDiffusionParams N Omega, 1 ≤ P.d_n → 1 ≤ P.d_p →
      linearInverseNormBound hN hne hbdd hconv P ≤ 4) :
    ∃ (P : DriftDiffusionParams N Omega) (R : ℝ)
      (h₀ : DriftDiffusionState N Omega) (h : ℝ → DriftDiffusionState N Omega),
      d < zeroParamWidthThreshold P ∧
      d ≤ homotopyBoundWidthThreshold hN hne hbdd hconv P 1 ∧
      d ≤ linearInverseWidthThreshold hN hne hbdd hconv P
        (homotopyBallRadius hN hne hbdd hconv P 1 h₀ + ‖h₀‖) ∧
      d < nonnegWidthThreshold hN hbdd hconv P R ∧
      TauCeti.W1p.posPart (by norm_num) (-P.a_n) ∈ TauCeti.w1p0Submodule volume Omega 2 ∧
      TauCeti.W1p.posPart (by norm_num) (-P.a_p) ∈ TauCeti.w1p0Submodule volume Omega 2 ∧
      (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
        TauCeti.W1p.value P.a_n x = 1 ∧ TauCeti.W1p.value P.a_p x = 1) ∧
      driftDiffusionF hN hbdd hconv P h₀ 0 = 0 ∧
      (∀ h', driftDiffusionF hN hbdd hconv P h' 0 = 0 → h' = h₀) ∧
      ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        h lam ∈ Metric.ball h₀ (homotopyBallRadius hN hne hbdd hconv P 1 h₀) ∧
        ‖h lam‖ ≤ R ∧
        driftDiffusionF hN hbdd hconv P (h lam) lam = 0 ∧
        (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
          0 ≤ TauCeti.W1p.value (((h lam).2.1 : TauCeti.W1p volume Omega 2) + P.a_n) x) ∧
        (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
          0 ≤ TauCeti.W1p.value (((h lam).2.2 : TauCeti.W1p volume Omega 2) + P.a_p) x) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have : IsFiniteMeasure μ := hfin
  let a1 : TauCeti.W1p volume Omega 2 := TauCeti.W1p.const 1
  have ha1_ae : TauCeti.W1p.value a1 =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    dsimp only [a1]
    rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const 2 μ (1 : ℝ)
  have hconst_pos : TauCeti.W1p.posPart (by norm_num) (-a1) ∈
      TauCeti.w1p0Submodule volume Omega 2 := by
    have hz0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Omega 2) = 0 := by
      rw [← TauCeti.W1p.valueL_apply (mu := volume) (Omega := Omega) (p := 2), map_zero]
    have hzero : TauCeti.W1p.posPart (by norm_num) (-a1) = 0 := by
      apply TauCeti.W1p.ext_value
      rw [TauCeti.W1p.value_posPart, hz0]
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_posPart (TauCeti.W1p.value (-a1)),
        TauCeti.W1p.value_neg_ae (mu := volume) (Omega := Omega) (p := 2) a1,
        ha1_ae, Lp.coeFn_zero ℝ 2 μ] with x hpp hneg ha1 hz
      change (Lp.posPart (TauCeti.W1p.value (-a1)) : _ → ℝ) x =
        ((0 : Lp ℝ 2 μ) : _ → ℝ) x
      rw [hpp, hneg, Pi.neg_apply, ha1, hz]
      norm_num
    rw [hzero]
    exact Submodule.zero_mem _
  let R_ub : ℝ := 8 * (1 + 2 * ‖TauCeti.W1p.value a1‖)
  have hR_ub_nn : 0 ≤ R_ub :=
    mul_nonneg (by norm_num) (add_nonneg zero_le_one (mul_nonneg (by norm_num) (norm_nonneg _)))
  let C_v4 := Classical.choose (exists_h1_l4_bound hN hbdd hconv)
  let C_g4 := Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv)
  have hCv4 := (Classical.choose_spec (exists_h1_l4_bound hN hbdd hconv)).1.le
  have hCg4 := (Classical.choose_spec (exists_grad_wkp2_l4_bound hN hbdd hconv)).1.le
  let c_lip : ℝ := 1 / (4 * max 1 (C_v4 * C_g4))
  have hclip_pos : 0 < c_lip :=
    div_pos one_pos (mul_pos (by norm_num) (lt_max_of_lt_left one_pos))
  have hex_lin := exists_pos_coeff_le_linearInverseWidthThreshold
    hN hne hbdd hconv (d_n := 10) (d_p := 10) (by norm_num) (by norm_num) 0 0 a1 a1 R_ub d
    hd1 hd_sixteenth hcomp1
  let c_lin : ℝ := hex_lin.choose
  have hclin_pos : 0 < c_lin := hex_lin.choose_spec.1
  have hc_lin := hex_lin.choose_spec.2
  let K_lap : ℝ := (3 / 2) * C_v4 ^ 2 * (2 * max R_ub 0 + ‖a1‖ + ‖a1‖)
  have hK_lap_nn : 0 ≤ K_lap :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg C_v4))
      (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (norm_nonneg _))
        (norm_nonneg _))
  let c_nn : ℝ := 10 / max 1 K_lap
  have hcnn_pos : 0 < c_nn := div_pos (by norm_num) (lt_max_of_lt_left one_pos)
  let c₀ : ℝ := min c_lip (min c_lin c_nn)
  have hc0_pos : 0 < c₀ := lt_min hclip_pos (lt_min hclin_pos hcnn_pos)
  let P : DriftDiffusionParams N Omega :=
    ⟨10, c₀, 10, c₀, by norm_num, hc0_pos, by norm_num, hc0_pos, 0, 0, a1, a1⟩
  have hd0 : d < zeroParamWidthThreshold P := by
    have hden : ‖P.D‖ +
        (eLpNorm (TauCeti.Wkp.value 2 P.a_u) ∞ μ).toReal = 0 := by
      have ha : TauCeti.Wkp.value 2 P.a_u = 0 := by
        change TauCeti.Wkp.value 2 (0 : TauCeti.Wkp volume Omega 2 2) = 0
        rw [← TauCeti.Wkp.valueL_apply, map_zero]
      rw [ha, eLpNorm_congr_ae (Lp.coeFn_zero ℝ 2 μ), eLpNorm_zero]
      simp [P]
    have hz : zeroParamWidthThreshold P = 1 := zeroParamWidthThreshold_eq_one P hden
    linarith [hd1, hz]
  have hC_le : homotopyLipConst hN hbdd hconv P ≤ 4 := by
    rw [homotopyLipConst_def]
    dsimp only [P]
    have hc1 : 2 * (c₀ + c₀) * (C_v4 * C_g4) ≤ 1 := by
      have hc_le : c₀ ≤ c_lip := min_le_left _ _
      calc 2 * (c₀ + c₀) * (C_v4 * C_g4)
          = 4 * c₀ * (C_v4 * C_g4) := by ring
        _ ≤ 4 * (1 / (4 * max 1 (C_v4 * C_g4))) * max 1 (C_v4 * C_g4) := by
            have h1 : 0 < max 1 (C_v4 * C_g4) := lt_max_of_lt_left one_pos
            have h2 : C_v4 * C_g4 ≤ max 1 (C_v4 * C_g4) := le_max_right _ _
            gcongr
        _ = 1 := by
            have h1 : (max 1 (C_v4 * C_g4) : ℝ) ≠ 0 := (lt_max_of_lt_left one_pos).ne'
            field_simp [h1]
    linarith
  have hM_le : linearInverseNormBound hN hne hbdd hconv P ≤ 4 :=
    hM4 P (by norm_num [P]) (by norm_num [P])
  have hmax_le : max (homotopyLipConst hN hbdd hconv P)
      (linearInverseNormBound hN hne hbdd hconv P) ≤ 4 := max_le hC_le hM_le
  have hmax_pos : 0 < max (homotopyLipConst hN hbdd hconv P)
      (linearInverseNormBound hN hne hbdd hconv P) :=
    lt_max_of_lt_left (homotopyLipConst_pos hN hbdd hconv P)
  have hd_bound : d ≤ homotopyBoundWidthThreshold hN hne hbdd hconv P 1 := by
    dsimp only [homotopyBoundWidthThreshold]
    have hden : 2 * Real.sqrt 2 * max (homotopyLipConst hN hbdd hconv P)
        (linearInverseNormBound hN hne hbdd hconv P) ≤ 8 * Real.sqrt 2 := by
      calc 2 * Real.sqrt 2 * max (homotopyLipConst hN hbdd hconv P)
              (linearInverseNormBound hN hne hbdd hconv P)
          ≤ 2 * Real.sqrt 2 * 4 := by gcongr
        _ = 8 * Real.sqrt 2 := by ring
    have h8_le : 8 * Real.sqrt 2 ≤ 100 := by
      have hsq : (8 * Real.sqrt 2) ^ 2 ≤ (100 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      exact (sq_le_sq₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg 2)) (by norm_num)).1 hsq
    calc d ≤ 1 / 100 := hd_frac
      _ ≤ 1 / (8 * Real.sqrt 2) :=
          div_le_div_of_nonneg_left one_pos.le
            (mul_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))) h8_le
      _ ≤ 1 / (2 * Real.sqrt 2 * max (homotopyLipConst hN hbdd hconv P)
            (linearInverseNormBound hN hne hbdd hconv P)) :=
          div_le_div_of_nonneg_left one_pos.le
            (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))) hmax_pos) hden
  have hr0_le : homotopyBallRadius hN hne hbdd hconv P 1 0 +
      ‖(0 : DriftDiffusionState N Omega)‖ ≤ R_ub := by
    dsimp only [homotopyBallRadius, R_ub, P]
    rw [norm_zero, mul_zero, add_zero, add_zero]
    have hhalf : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
    rw [hhalf]
    have hnn : 0 ≤ 1 + ‖TauCeti.W1p.value a1‖ + ‖TauCeti.W1p.value a1‖ :=
      add_nonneg (add_nonneg zero_le_one (norm_nonneg _)) (norm_nonneg _)
    calc 2 * max (homotopyLipConst hN hbdd hconv P)
            (linearInverseNormBound hN hne hbdd hconv P) *
          (1 + ‖TauCeti.W1p.value a1‖ + ‖TauCeti.W1p.value a1‖)
        ≤ 2 * 4 * (1 + ‖TauCeti.W1p.value a1‖ + ‖TauCeti.W1p.value a1‖) := by gcongr
      _ = 8 * (1 + 2 * ‖TauCeti.W1p.value a1‖) := by ring
  have hgn_a1 : TauCeti.W1p.gradient a1 = 0 := TauCeti.W1p.gradient_const 1
  have hF0 : driftDiffusionF hN hbdd hconv P 0 0 = 0 :=
    nonvac_F_zero hN hbdd hconv P rfl rfl hgn_a1 hgn_a1
  have hd_lin_R : d ≤ linearInverseWidthThreshold hN hne hbdd hconv P R_ub :=
    hc_lin c₀ c₀ hc0_pos hc0_pos ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_left _ _))
  have hd_lin : ∀ h₀' : DriftDiffusionState N Omega,
      driftDiffusionF hN hbdd hconv P h₀' 0 = 0 →
      d ≤ linearInverseWidthThreshold hN hne hbdd hconv P
        (homotopyBallRadius hN hne hbdd hconv P 1 h₀' + ‖h₀'‖) := by
    intro h₀' hh₀'
    have hzero : h₀' = 0 :=
      (existsUnique_zeroParam_solution hN hne hbdd hconv P hwidth hd0).unique hh₀' hF0
    subst hzero
    exact hd_lin_R.trans (linearInverseWidthThreshold_anti_radius hN hne hbdd hconv P hr0_le)
  have hd_nonneg : d < nonnegWidthThreshold hN hbdd hconv P R_ub := by
    dsimp only [nonnegWidthThreshold]
    have hK_eq : nonnegLaplaceScale hN hbdd hconv P R_ub = K_lap := by
      dsimp only [nonnegLaplaceScale, K_lap, P]
      rw [norm_zero, zero_div, add_zero]
    have hc_le_nn : c₀ ≤ c_nn := (min_le_right _ _).trans (min_le_right _ _)
    have hprod : K_lap * max (P.c_n / P.d_n) (P.c_p / P.d_p) ≤ 1 := by
      have hratio : max (P.c_n / P.d_n) (P.c_p / P.d_p) = c₀ / 10 := by
        dsimp only [P]; simp [max_self]
      rw [hratio]
      calc K_lap * (c₀ / 10)
          ≤ K_lap * (c_nn / 10) := by gcongr
        _ = K_lap / max 1 K_lap := by
            dsimp only [c_nn]
            have h1 : (max 1 K_lap : ℝ) ≠ 0 := (lt_max_of_lt_left one_pos).ne'
            field_simp [h1]
        _ ≤ 1 := (div_le_one (lt_max_of_lt_left one_pos)).2 (le_max_right _ _)
    have hmax1 : max 1 (nonnegLaplaceScale hN hbdd hconv P R_ub *
        max (P.c_n / P.d_n) (P.c_p / P.d_p)) = 1 :=
      max_eq_left (hK_eq ▸ hprod)
    rw [hmax1]
    exact lt_min (by linarith [hd_frac]) (by linarith [hd_frac])
  have hr0_bd : homotopyBallRadius hN hne hbdd hconv P 1 0 ≤ R_ub := by
    linarith [hr0_le, norm_zero (E := DriftDiffusionState N Omega)]
  have ha_ae : ∀ᵐ x ∂μ, TauCeti.W1p.value P.a_n x = 1 ∧ TauCeti.W1p.value P.a_p x = 1 := by
    filter_upwards [ha1_ae] with x hx
    exact ⟨hx, hx⟩
  exact nonvac_homotopy_from_params hN Omega hne hbdd hconv P hwidth hd0 hd_bound hF0
    hr0_bd hd_lin hd_nonneg hconst_pos hconst_pos ha_ae

/-- Simultaneous non-vacuity of `Theorem 3.1` (`exists_driftDiffusion_homotopy_curve`) and
`Theorem 3.2` (`ae_nonneg_densities_of_homotopy_solution`): for every $N \in \{2, 3\}$, there exist
a nonempty bounded open convex domain $\Omega \subset \mathbb{R}^N$ of positive width $d$,
physical transport parameters $P$ with $d_n = d_p = 10$ and $c_n = c_p > 0$, strictly positive
constant carrier boundary lifts $a_n = a_p = 1$, and radius $R > 0$ satisfying all four width
hypotheses $d < d_0(P)$, $d \le d_2(1)$, $d \le d_1(r + \|h_0\|)$, and $d < D_0(R)$ together with
the unique zero-parameter state $h_0$ and a nonnegative homotopy solution curve
$h_\lambda \in B_r(h_0)$ for all $\lambda \in [0, 1]$. -/
theorem exists_nonvacuous_driftDiffusion_homotopy_and_nonneg {N : ℕ} (hN : N = 2 ∨ N = 3) :
    ∃ (Omega : Opens (EuclideanSpace ℝ (Fin N)))
      (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
      (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
      (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
      (P : DriftDiffusionParams N Omega) (d R : ℝ)
      (_hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
      (h₀ : DriftDiffusionState N Omega) (h : ℝ → DriftDiffusionState N Omega),
      d < zeroParamWidthThreshold P ∧
      d ≤ homotopyBoundWidthThreshold hN hne hbdd hconv P 1 ∧
      d ≤ linearInverseWidthThreshold hN hne hbdd hconv P
        (homotopyBallRadius hN hne hbdd hconv P 1 h₀ + ‖h₀‖) ∧
      d < nonnegWidthThreshold hN hbdd hconv P R ∧
      TauCeti.W1p.posPart (by norm_num) (-P.a_n) ∈ TauCeti.w1p0Submodule volume Omega 2 ∧
      TauCeti.W1p.posPart (by norm_num) (-P.a_p) ∈ TauCeti.w1p0Submodule volume Omega 2 ∧
      (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
        TauCeti.W1p.value P.a_n x = 1 ∧ TauCeti.W1p.value P.a_p x = 1) ∧
      driftDiffusionF hN hbdd hconv P h₀ 0 = 0 ∧
      (∀ h', driftDiffusionF hN hbdd hconv P h' 0 = 0 → h' = h₀) ∧
      ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        h lam ∈ Metric.ball h₀ (homotopyBallRadius hN hne hbdd hconv P 1 h₀) ∧
        ‖h lam‖ ≤ R ∧
        driftDiffusionF hN hbdd hconv P (h lam) lam = 0 ∧
        (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
          0 ≤ TauCeti.W1p.value (((h lam).2.1 : TauCeti.W1p volume Omega 2) + P.a_n) x) ∧
        (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
          0 ≤ TauCeti.W1p.value (((h lam).2.2 : TauCeti.W1p volume Omega 2) + P.a_p) x) := by
  have : NeZero N := ⟨by omega⟩
  let a : Fin N → ℝ := fun _ ↦ 0
  let b : Fin N → ℝ := fun m ↦ if m = 0 then (1 / 100 : ℝ) else 1
  have hab : ∀ m : Fin N, a m < b m := fun m ↦ by
    by_cases hm : m = 0
    · simp [a, b, hm]
    · simp [a, b, hm]
  let Omega := TauCeti.polyhedronBox a b
  let hne := TauCeti.nonempty_polyhedronBox hab
  let hbdd := TauCeti.isBounded_polyhedronBox a b
  let hconv := convex_polyhedronBox a b
  have hfin : IsFiniteMeasure
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hbdd.measure_lt_top⟩
  let d : ℝ := 1 / 100
  have hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d := by
    have h := hasDomainWidth_polyhedronBox a b hab
    rw [hasDomainWidth_def] at h ⊢
    simpa [Omega, a, b, d, TauCeti.mem_polyhedronBox_iff] using h
  have hd1 : d ≤ 1 := by norm_num [d]
  have hd_sixteenth : d ≤ Real.sqrt 2 / 16 := by
    have hsq : (1 / 100 : ℝ) ^ 2 ≤ (Real.sqrt 2 / 16) ^ 2 := by
      calc (1 / 100 : ℝ) ^ 2 ≤ 2 / 256 := by norm_num
        _ = (Real.sqrt 2) ^ 2 / 16 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        _ = (Real.sqrt 2 / 16) ^ 2 := (div_pow (Real.sqrt 2) 16 2).symm
    exact (sq_le_sq₀ (by norm_num) (div_nonneg (Real.sqrt_nonneg 2) (by norm_num))).1 hsq
  have hbox_norm := norm_convexDirichletLaplacianCLE_symm_polyhedronBox_le hN hab hwidth hd1
  have hcomp1 : d ≤ Real.sqrt 2 / (4 * max 1
      ‖((convexDirichletLaplacianCLE hN hne hbdd hconv).symm :
        Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
          TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2)‖) := by
    have hmax : max 1 ‖((convexDirichletLaplacianCLE hN hne hbdd hconv).symm :
        Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
          TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2)‖ ≤ 2 :=
      max_le (by norm_num) hbox_norm
    have hden : 0 < 4 * max 1 ‖((convexDirichletLaplacianCLE hN hne hbdd hconv).symm :
        Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
          TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2)‖ :=
      mul_pos (by norm_num) (lt_max_of_lt_left one_pos)
    have hle : Real.sqrt 2 / 8 ≤ Real.sqrt 2 / (4 * max 1
        ‖((convexDirichletLaplacianCLE hN hne hbdd hconv).symm :
          Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
            TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2)‖) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg 2) hden (by linarith)
    have h16 : d ≤ Real.sqrt 2 / 8 := hd_sixteenth.trans (by
      have := Real.sqrt_nonneg 2; linarith)
    exact h16.trans hle
  have hM4 : ∀ P : DriftDiffusionParams N Omega, 1 ≤ P.d_n → 1 ≤ P.d_p →
      linearInverseNormBound hN hne hbdd hconv P ≤ 4 :=
    fun P hdn hdp ↦ linearInverseNormBound_polyhedronBox_le_four hN hab hwidth hd1 P hdn hdp
  have hcore := nonvac_core hN Omega hne hbdd hconv hfin hwidth hd1 hd_sixteenth le_rfl
    hcomp1 hM4
  exact ⟨Omega, hne, hbdd, hconv, hcore.choose, d, hcore.choose_spec.choose, hwidth,
    hcore.choose_spec.choose_spec.choose, hcore.choose_spec.choose_spec.choose_spec.choose,
    hcore.choose_spec.choose_spec.choose_spec.choose_spec⟩

end NonVacuity

end Papers.arxiv_2412_01918
