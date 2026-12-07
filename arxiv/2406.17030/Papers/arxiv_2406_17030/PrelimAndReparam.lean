/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Shiu, Flavio Tonioni, Hung V. Tran,
   "Analytic bounds on late-time axion-scalar cosmologies", arXiv:2406.17030 (v2),
   https://arxiv.org/abs/2406.17030. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.BarbalatSplit
public import PaperLib.Analysis.ODE.IntegratingFactor
public import PaperLib.Analysis.ODE.LyapunovComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2406_17030.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp

/-!
# Preliminary Lemmas, Time Reparametrization, and ODE Asymptotics

Formalizes Appendix A.1 (`main.tex:755-805`) and reusable ODE / integral asymptotic tools for
`IsAutonomousSol` and `IsRescaledSol`:

* `f_pos_of_isAutonomousSol`, `f_ge_inv_linear`, `tendsto_integral_f_atTop`: Lemma 1
  (`main.tex:758-764`).
* `w_eq_zero_of_init_eq_zero`, `y_eq_zero_of_init_eq_zero`, `w_pos_of_init_pos`,
  `w_ne_zero_of_init_ne_zero`, `y_pos_of_init_pos`: Lemma 2 (`main.tex:772-774`) and strict sign
  invariance via integrating factors.
* `hasDerivWithinAt_f_lt_zero_of_w_ne_zero`: Appendix A.1 Corollary (`main.tex:786-791`, repaired
  under nontrivial initial axion velocity `∃ r, w t₀ r ≠ 0`).
* `rescaledTime`, `rescaledTime_init`, `hasDerivWithinAt_rescaledTime`,
  `tendsto_rescaledTime_atTop`, `isRescaledSol_of_isAutonomousSol`,
  `tendsto_comp_rescaledTime_iff`: time reparametrization `s'(t) = 1/f(s(t))`.
* Reusable ODE comparison, Barbalat `y^2 → 0` / `∫ y^2 < ∞`, integrating-factor decay, and
  logistic-inequality asymptotic lemmas used across `Antialignment`, `Alignment`, and
  `MisalignmentAndCritical`.

## Source correspondence

* `main.tex` (`arXiv:2406.17030v2`):
  - Appendix A.1 (`General preliminary results`, lines 755–805).
  - Also encapsulates standard integrating-factor and Barbalat steps used in Appendix A.2
    (`main.tex:853-1120`).

## Formalization Notes

* Appendix A.1 Corollary (`main.tex:786-791`) asserts `f'(t) < 0` unconditionally. When `p = 0`
  (or `w(t₀) = 0`) and `x(t₀) = 0`, `ξ(t₀) = 0` so `f'(t₀) = 0`; the repaired theorem includes
  `∃ r, w t₀ r ≠ 0` (witnessed in `Errata.lean`).
-/

public section

open Filter Set MeasureTheory
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2406_17030

section ContinuityAndBasic

theorem IsAutonomousSol.continuousOn_f {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) : ContinuousOn f (Ici t₀) := fun t ht ↦
  (hsol t ht).2.2.2.1.continuousWithinAt

theorem IsAutonomousSol.continuousOn_x {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) : ContinuousOn x (Ici t₀) := fun t ht ↦
  (hsol t ht).1.continuousWithinAt

theorem IsAutonomousSol.continuousOn_w {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (r : Fin p) :
    ContinuousOn (fun s ↦ w s r) (Ici t₀) := fun t ht ↦
  ((hsol t ht).2.1 r).continuousWithinAt

theorem IsAutonomousSol.continuousOn_y {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (i : Fin m) :
    ContinuousOn (fun s ↦ y s i) (Ici t₀) := fun t ht ↦
  ((hsol t ht).2.2.1 i).continuousWithinAt

theorem IsRescaledSol.continuousOn_x {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) : ContinuousOn x (Ici t₀) := fun t ht ↦
  (hsol t ht).1.continuousWithinAt

theorem IsRescaledSol.continuousOn_w {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) (r : Fin p) :
    ContinuousOn (fun s ↦ w s r) (Ici t₀) := fun t ht ↦
  ((hsol t ht).2.1 r).continuousWithinAt

theorem IsRescaledSol.continuousOn_y {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) (i : Fin m) :
    ContinuousOn (fun s ↦ y s i) (Ici t₀) := fun t ht ↦
  ((hsol t ht).2.2.1 i).continuousWithinAt

theorem IsRescaledSol.continuousOn_ySq {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) :
    ContinuousOn (fun s ↦ ∑ i : Fin m, (y s i) ^ 2) (Ici t₀) :=
  continuousOn_finsetSum Finset.univ fun i _ ↦ (hsol.continuousOn_y i).pow 2

theorem IsRescaledSol.continuousOn_wSq {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) :
    ContinuousOn (fun s ↦ ∑ r : Fin p, (w s r) ^ 2) (Ici t₀) :=
  continuousOn_finsetSum Finset.univ fun r _ ↦ (hsol.continuousOn_w r).pow 2

theorem IsRescaledSol.continuousOn_xiAut {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) :
    ContinuousOn (fun s ↦ xiAut (x s) (w s)) (Ici t₀) := by
  have h1 : ContinuousOn (fun s ↦ ‖x s‖ ^ 2) (Ici t₀) := ((hsol.continuousOn_x).norm).pow 2
  have h2 := hsol.continuousOn_wSq
  simpa only [xiAut_def] using h1.fun_add h2

theorem IsRescaledSol.norm_x_le_one {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) {t : ℝ} (ht : t ∈ Ici t₀) : ‖x t‖ ≤ 1 :=
  (norm_le_one_of_xiAut_add_sq_eq_one (hsol.sphere ht)).1

theorem IsRescaledSol.ySq_nonneg_le_one {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) {t : ℝ} (ht : t ∈ Ici t₀) :
    0 ≤ ∑ i : Fin m, (y t i) ^ 2 ∧ ∑ i : Fin m, (y t i) ^ 2 ≤ 1 := by
  have h0 : 0 ≤ ∑ i : Fin m, (y t i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : ∑ i : Fin m, (y t i) ^ 2 ≤ 1 := by
    linarith [xiAut_nonneg (x t) (w t), hsol.sphere ht]
  exact ⟨h0, h1⟩

end ContinuityAndBasic

section ScalarSignAndPositivity

/-- Solving `g' s = a s * g s` on `Ici t₀` expresses `g t = g t₀ * exp (∫ a)`. -/
theorem eq_mul_exp_of_hasDerivWithinAt_Ici {t₀ : ℝ} {a g : ℝ → ℝ}
    (ha : ContinuousOn a (Ici t₀))
    (hg : ∀ s ∈ Ici t₀, HasDerivWithinAt g (a s * g s) (Ici t₀) s)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    g t = g t₀ * Real.exp (∫ s in t₀..t, a s) := by
  have heq := ODE.eq_forwardIntegratingFactor_of_hasDerivWithinAt (h := (0 : ℝ → ℝ))
    ordConnected_Ici self_mem_Ici ha continuousOn_const
    rfl (fun s hs ↦ by simpa only [Pi.zero_apply, add_zero] using hg s hs) t ht
  simpa only [ODE.forwardIntegratingFactor_hom] using heq

/-- If `g' = a * g` on `[t₀, ∞)` and `g t₀ = 0`, then `g t = 0` for all `t ≥ t₀`. -/
private lemma eq_zero_of_hasDerivWithinAt_mul_zero {t₀ : ℝ} {a g : ℝ → ℝ}
    (ha : ContinuousOn a (Ici t₀))
    (hg : ∀ s ∈ Ici t₀, HasDerivWithinAt g (a s * g s) (Ici t₀) s)
    (hg0 : g t₀ = 0) {t : ℝ} (ht : t ∈ Ici t₀) : g t = 0 := by
  rw [eq_mul_exp_of_hasDerivWithinAt_Ici ha hg ht, hg0, zero_mul]

/-- If `g' = a * g` on `[t₀, ∞)` and `g t₀ > 0`, then `g t > 0` for all `t ≥ t₀`. -/
private lemma pos_of_hasDerivWithinAt_mul_pos {t₀ : ℝ} {a g : ℝ → ℝ}
    (ha : ContinuousOn a (Ici t₀))
    (hg : ∀ s ∈ Ici t₀, HasDerivWithinAt g (a s * g s) (Ici t₀) s)
    (hg0 : 0 < g t₀) {t : ℝ} (ht : t ∈ Ici t₀) : 0 < g t := by
  rw [eq_mul_exp_of_hasDerivWithinAt_Ici ha hg ht]
  exact mul_pos hg0 (Real.exp_pos _)

/-- If `g' = a * g` on `[t₀, ∞)` and `g t₀ ≠ 0`, then `g t ≠ 0` for all `t ≥ t₀`. -/
private lemma ne_zero_of_hasDerivWithinAt_mul_ne_zero {t₀ : ℝ} {a g : ℝ → ℝ}
    (ha : ContinuousOn a (Ici t₀))
    (hg : ∀ s ∈ Ici t₀, HasDerivWithinAt g (a s * g s) (Ici t₀) s)
    (hg0 : g t₀ ≠ 0) {t : ℝ} (ht : t ∈ Ici t₀) : g t ≠ 0 := by
  rw [eq_mul_exp_of_hasDerivWithinAt_Ici ha hg ht]
  exact mul_ne_zero hg0 (Real.exp_ne_zero _)

end ScalarSignAndPositivity

section Lemma1AndLemma2

/-- Strict positivity `f t > 0` on `[t₀, ∞)` for any `IsAutonomousSol` with `f t₀ > 0`. -/
theorem f_pos_of_isAutonomousSol {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀)
    {t : ℝ} (ht : t ∈ Ici t₀) : 0 < f t := by
  let a : ℝ → ℝ := fun s ↦ -xiAut (x s) (w s) * f s
  have ha : ContinuousOn a (Ici t₀) := by
    have h1 : ContinuousOn (fun s ↦ ‖x s‖ ^ 2) (Ici t₀) :=
      ((hsol.continuousOn_x).norm).pow 2
    have h2 : ContinuousOn (fun s ↦ ∑ r : Fin p, (w s r) ^ 2) (Ici t₀) :=
      continuousOn_finsetSum Finset.univ fun r _ ↦ (hsol.continuousOn_w r).pow 2
    have hxi : ContinuousOn (fun s ↦ xiAut (x s) (w s)) (Ici t₀) := by
      simpa only [xiAut_def] using h1.fun_add h2
    exact (hxi.neg).mul hsol.continuousOn_f
  have hf_lin : ∀ s ∈ Ici t₀, HasDerivWithinAt f (a s * f s) (Ici t₀) s := by
    intro s hs
    have hd := (hsol s hs).2.2.2.1
    refine hd.congr_deriv ?_
    simp only [a]; ring
  exact pos_of_hasDerivWithinAt_mul_pos ha hf_lin hf0 ht

/-- **Appendix A.1 Lemma 1 (`main.tex:758-764`)**: for any `IsAutonomousSol` with `f t₀ > 0`,
`f(t) ≥ 1 / (t - t₀ + 1 / f(t₀))` for all `t ≥ t₀`. -/
theorem f_ge_inv_linear {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    1 / (t - t₀ + 1 / f t₀) ≤ f t := by
  have hfpos : ∀ s ∈ Ici t₀, 0 < f s := fun s hs ↦ f_pos_of_isAutonomousSol hsol hf0 hs
  let g : ℝ → ℝ := fun s ↦ (f s)⁻¹ - (s - t₀ + (f t₀)⁻¹)
  have hg_cont : ContinuousOn g (Ici t₀) :=
    ((hsol.continuousOn_f).inv₀ (fun s hs ↦ (hfpos s hs).ne')).sub
      ((continuousOn_id.sub continuousOn_const).add continuousOn_const)
  have hg_deriv : ∀ s ∈ Ici t₀, HasDerivWithinAt g (xiAut (x s) (w s) - 1) (Ici t₀) s := by
    intro s hs
    have hfinv : HasDerivWithinAt (fun u ↦ (f u)⁻¹) (xiAut (x s) (w s)) (Ici t₀) s := by
      have hi := (hsol s hs).2.2.2.1.inv (hfpos s hs).ne'
      refine hi.congr_deriv ?_
      have hfs : f s ≠ 0 := (hfpos s hs).ne'
      field_simp [hfs]
    have hlin : HasDerivWithinAt (fun u ↦ u - t₀ + (f t₀)⁻¹) 1 (Ici t₀) s :=
      ((hasDerivWithinAt_id s (Ici t₀)).sub_const t₀).add_const _
    exact hfinv.sub hlin
  have hg_nonpos : ∀ s ∈ Ici t₀, xiAut (x s) (w s) - 1 ≤ 0 := fun s hs ↦ by
    have hxi1 : xiAut (x s) (w s) ≤ 1 :=
      (norm_le_one_of_xiAut_add_sq_eq_one (hsol s hs).2.2.2.2).2.2.2
    linarith
  have hg_anti : AntitoneOn g (Ici t₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s ↦ xiAut (x s) (w s) - 1) (convex_Ici t₀) hg_cont ?_ ?_
    · intro s hs
      exact (hg_deriv s (interior_subset hs)).mono interior_subset
    · intro s hs
      exact hg_nonpos s (interior_subset hs)
  have hgle : g t ≤ g t₀ := hg_anti self_mem_Ici ht ht
  have hg0 : g t₀ = 0 := by simp [g]
  rw [hg0] at hgle
  have hfinv_le : (f t)⁻¹ ≤ t - t₀ + (f t₀)⁻¹ := by linarith
  have hft_pos : 0 < f t := hfpos t ht
  have hdenom_pos : 0 < t - t₀ + 1 / f t₀ := by
    have ht0 : 0 ≤ t - t₀ := sub_nonneg.mpr ht
    positivity
  calc 1 / (t - t₀ + 1 / f t₀)
    _ = (t - t₀ + (f t₀)⁻¹)⁻¹ := by rw [one_div, one_div]
    _ ≤ ((f t)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hft_pos) hfinv_le
    _ = f t := inv_inv (f t)

/-- **Appendix A.1 Lemma 1 integral divergence (`main.tex:763`)**:
`∫_{t₀}^T f(t) dt → +∞` as `T → +∞`. -/
theorem tendsto_integral_f_atTop {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀) :
    Tendsto (fun T ↦ ∫ t in t₀..T, f t) atTop atTop := by
  have hlog : Tendsto (fun T ↦ Real.log (T - t₀ + 1 / f t₀) - Real.log (1 / f t₀))
      atTop atTop := by
    have hsub : Tendsto (fun T : ℝ ↦ T - t₀ + 1 / f t₀) atTop atTop :=
      tendsto_atTop_add_const_right atTop _ (tendsto_atTop_add_const_right atTop _ tendsto_id)
    have hcomp := (Real.tendsto_log_atTop.comp hsub)
    have hadd := tendsto_atTop_add_const_right atTop (-Real.log (1 / f t₀)) hcomp
    refine hadd.congr fun T ↦ ?_
    simp [sub_eq_add_neg]
  refine tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [eventually_ge_atTop t₀] with T hT
  have hf_int : IntervalIntegrable f volume t₀ T :=
    (hsol.continuousOn_f.mono (Icc_subset_Ici_self)).intervalIntegrable_of_Icc hT
  have hlog_int : IntervalIntegrable (fun t ↦ 1 / (t - t₀ + 1 / f t₀)) volume t₀ T := by
    refine ContinuousOn.intervalIntegrable_of_Icc hT ?_
    intro s hs
    have hpos : s - t₀ + 1 / f t₀ ≠ 0 := by
      have : 0 ≤ s - t₀ := sub_nonneg.mpr hs.1
      have : 0 < 1 / f t₀ := one_div_pos.mpr hf0
      linarith
    exact (continuousAt_const.div
      ((continuousAt_id.sub continuousAt_const).add continuousAt_const) hpos).continuousWithinAt
  have hmono : ∫ t in t₀..T, 1 / (t - t₀ + 1 / f t₀) ≤ ∫ t in t₀..T, f t := by
    refine intervalIntegral.integral_mono_on hT hlog_int hf_int fun s hs ↦ ?_
    exact f_ge_inv_linear hsol hf0 hs.1
  have hftc : ∫ t in t₀..T, 1 / (t - t₀ + 1 / f t₀) =
      Real.log (T - t₀ + 1 / f t₀) - Real.log (1 / f t₀) := by
    have hd : ∀ s ∈ uIcc t₀ T,
        HasDerivAt (fun u ↦ Real.log (u - t₀ + 1 / f t₀)) (1 / (s - t₀ + 1 / f t₀)) s := by
      intro s hs
      have hpos : s - t₀ + 1 / f t₀ ≠ 0 := by
        rw [uIcc_of_le hT] at hs
        have : 0 ≤ s - t₀ := sub_nonneg.mpr hs.1
        have : 0 < 1 / f t₀ := one_div_pos.mpr hf0
        linarith
      have hlin : HasDerivAt (fun u ↦ u - t₀ + 1 / f t₀) 1 s :=
        ((hasDerivAt_id s).sub_const t₀).add_const _
      simpa only [one_div, mul_one, div_eq_mul_inv] using hlin.log hpos
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hlog_int
    simpa only [sub_self, zero_add] using hint
  linarith

/-- **Appendix A.1 Lemma 2 (`main.tex:772-774`)** for `w`: if `w t₀ r = 0`, then `w t r = 0`
for all `t ≥ t₀` (rescaled autonomous system). -/
theorem w_eq_zero_of_init_eq_zero {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) {r : Fin p} (hw0 : w t₀ r = 0)
    {t : ℝ} (ht : t ∈ Ici t₀) : w t r = 0 := by
  let a : ℝ → ℝ := fun s ↦ -(∑ i : Fin m, (y s i) ^ 2) + ⟪l r, x s⟫
  have ha : ContinuousOn a (Ici t₀) :=
    (hsol.continuousOn_ySq.neg).add
      ((continuous_const.inner continuous_id).comp_continuousOn hsol.continuousOn_x)
  exact eq_zero_of_hasDerivWithinAt_mul_zero ha (fun s hs ↦ hsol.hasDerivWithinAt_w hs r) hw0 ht

/-- **Appendix A.1 Lemma 2 (`main.tex:772-774`)** for `y`: if `y t₀ i = 0`, then `y t i = 0`
for all `t ≥ t₀` (rescaled autonomous system). -/
theorem y_eq_zero_of_init_eq_zero {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) {i : Fin m} (hy0 : y t₀ i = 0)
    {t : ℝ} (ht : t ∈ Ici t₀) : y t i = 0 := by
  let a : ℝ → ℝ := fun s ↦ 1 - ∑ j : Fin m, (y s j) ^ 2 - ⟪c i, x s⟫
  have ha : ContinuousOn a (Ici t₀) :=
    (continuousOn_const.sub hsol.continuousOn_ySq).sub
      ((continuous_const.inner continuous_id).comp_continuousOn hsol.continuousOn_x)
  exact eq_zero_of_hasDerivWithinAt_mul_zero ha (fun s hs ↦ hsol.hasDerivWithinAt_y hs i) hy0 ht

/-- **Appendix A.1 Lemma 2 (`main.tex:772-774`)** for `w` in the unrescaled autonomous system
`IsAutonomousSol`: if `w t₀ r = 0`, then `w t r = 0` for all `t ≥ t₀`. -/
theorem w_eq_zero_of_init_eq_zero_aut {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) {r : Fin p} (hw0 : w t₀ r = 0)
    {t : ℝ} (ht : t ∈ Ici t₀) : w t r = 0 := by
  let a : ℝ → ℝ := fun s ↦ (-(∑ i : Fin m, (y s i) ^ 2) + ⟪l r, x s⟫) * f s
  have ha : ContinuousOn a (Ici t₀) :=
    (((continuousOn_finsetSum Finset.univ fun i _ ↦ (hsol.continuousOn_y i).pow 2).neg).add
      ((continuous_const.inner continuous_id).comp_continuousOn hsol.continuousOn_x)).mul
      hsol.continuousOn_f
  exact eq_zero_of_hasDerivWithinAt_mul_zero ha
    (fun s hs ↦ ((hsol s hs).2.1 r).congr_deriv (by dsimp only [a]; ring)) hw0 ht

/-- **Appendix A.1 Lemma 2 (`main.tex:772-774`)** for `y` in the unrescaled autonomous system
`IsAutonomousSol`: if `y t₀ i = 0`, then `y t i = 0` for all `t ≥ t₀`. -/
theorem y_eq_zero_of_init_eq_zero_aut {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) {i : Fin m} (hy0 : y t₀ i = 0)
    {t : ℝ} (ht : t ∈ Ici t₀) : y t i = 0 := by
  let a : ℝ → ℝ := fun s ↦ (1 - ∑ j : Fin m, (y s j) ^ 2 - ⟪c i, x s⟫) * f s
  have ha : ContinuousOn a (Ici t₀) :=
    ((continuousOn_const.sub
      (continuousOn_finsetSum Finset.univ fun j _ ↦ (hsol.continuousOn_y j).pow 2)).sub
      ((continuous_const.inner continuous_id).comp_continuousOn hsol.continuousOn_x)).mul
      hsol.continuousOn_f
  exact eq_zero_of_hasDerivWithinAt_mul_zero ha
    (fun s hs ↦ ((hsol s hs).2.2.1 i).congr_deriv (by dsimp only [a]; ring)) hy0 ht

/-- Strict positivity preservation `0 < w t r` for `0 < w t₀ r` in `IsRescaledSol`. -/
theorem w_pos_of_init_pos {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) {r : Fin p} (hw0 : 0 < w t₀ r)
    {t : ℝ} (ht : t ∈ Ici t₀) : 0 < w t r := by
  let a : ℝ → ℝ := fun s ↦ -(∑ i : Fin m, (y s i) ^ 2) + ⟪l r, x s⟫
  have ha : ContinuousOn a (Ici t₀) :=
    (hsol.continuousOn_ySq.neg).add
      ((continuous_const.inner continuous_id).comp_continuousOn hsol.continuousOn_x)
  exact pos_of_hasDerivWithinAt_mul_pos ha (fun s hs ↦ hsol.hasDerivWithinAt_w hs r) hw0 ht

/-- Non-vanishing preservation `w t r ≠ 0` for `w t₀ r ≠ 0` in `IsRescaledSol`. -/
theorem w_ne_zero_of_init_ne_zero {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) {r : Fin p} (hw0 : w t₀ r ≠ 0)
    {t : ℝ} (ht : t ∈ Ici t₀) : w t r ≠ 0 := by
  let a : ℝ → ℝ := fun s ↦ -(∑ i : Fin m, (y s i) ^ 2) + ⟪l r, x s⟫
  have ha : ContinuousOn a (Ici t₀) :=
    (hsol.continuousOn_ySq.neg).add
      ((continuous_const.inner continuous_id).comp_continuousOn hsol.continuousOn_x)
  exact ne_zero_of_hasDerivWithinAt_mul_ne_zero ha (fun s hs ↦ hsol.hasDerivWithinAt_w hs r) hw0 ht

/-- Strict positivity preservation `0 < y t i` for `0 < y t₀ i` in `IsRescaledSol`. -/
theorem y_pos_of_init_pos {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) {i : Fin m} (hy0 : 0 < y t₀ i)
    {t : ℝ} (ht : t ∈ Ici t₀) : 0 < y t i := by
  let a : ℝ → ℝ := fun s ↦ 1 - ∑ j : Fin m, (y s j) ^ 2 - ⟪c i, x s⟫
  have ha : ContinuousOn a (Ici t₀) :=
    (continuousOn_const.sub hsol.continuousOn_ySq).sub
      ((continuous_const.inner continuous_id).comp_continuousOn hsol.continuousOn_x)
  exact pos_of_hasDerivWithinAt_mul_pos ha (fun s hs ↦ hsol.hasDerivWithinAt_y hs i) hy0 ht

/-- Explicit integral formula for `log (w t r / w t₀ r)` (eq. 964). -/
theorem log_w_div_init {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) {r : Fin p} (hw0 : 0 < w t₀ r)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    Real.log (w t r / w t₀ r) =
      -(∫ s in t₀..t, ∑ i : Fin m, (y s i) ^ 2) + ⟪l r, ∫ s in t₀..t, x s⟫ := by
  let a : ℝ → ℝ := fun s ↦ -(∑ i : Fin m, (y s i) ^ 2) + ⟪l r, x s⟫
  have ha : ContinuousOn a (Ici t₀) :=
    (hsol.continuousOn_ySq.neg).add
      ((continuous_const.inner continuous_id).comp_continuousOn hsol.continuousOn_x)
  have heq := eq_mul_exp_of_hasDerivWithinAt_Ici ha (fun s hs ↦ hsol.hasDerivWithinAt_w hs r) ht
  have hdiv : w t r / w t₀ r = Real.exp (∫ s in t₀..t, a s) := by
    rw [heq, mul_div_cancel_left₀ _ hw0.ne']
  rw [hdiv, Real.log_exp]
  have hyInt : IntervalIntegrable (fun s ↦ ∑ i : Fin m, (y s i) ^ 2) volume t₀ t :=
    (hsol.continuousOn_ySq.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hxInt : IntervalIntegrable x volume t₀ t :=
    (hsol.continuousOn_x.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hlInt : IntervalIntegrable (fun s ↦ ⟪l r, x s⟫) volume t₀ t :=
    ((continuous_const.inner continuous_id |>.comp_continuousOn hsol.continuousOn_x).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hinner_int : ∫ s in t₀..t, ⟪l r, x s⟫ = ⟪l r, ∫ s in t₀..t, x s⟫ := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (l r)
    exact L.intervalIntegral_comp_comm hxInt
  have hadd : (∫ s in t₀..t, -(∑ i : Fin m, (y s i) ^ 2) + ⟪l r, x s⟫) =
      (∫ s in t₀..t, -(∑ i : Fin m, (y s i) ^ 2)) + ∫ s in t₀..t, ⟪l r, x s⟫ :=
    intervalIntegral.integral_add hyInt.neg hlInt
  simp only [a]
  rw [hadd, intervalIntegral.integral_neg, hinner_int]

/-- Explicit integral formula for `log (y t i / y t₀ i)` (eq. 965). -/
theorem log_y_div_init {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) {i : Fin m} (hy0 : 0 < y t₀ i)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    Real.log (y t i / y t₀ i) =
      -(∫ s in t₀..t, ∑ j : Fin m, (y s j) ^ 2) - ⟪c i, ∫ s in t₀..t, x s⟫ + (t - t₀) := by
  let a : ℝ → ℝ := fun s ↦ 1 - ∑ j : Fin m, (y s j) ^ 2 - ⟪c i, x s⟫
  have ha : ContinuousOn a (Ici t₀) :=
    (continuousOn_const.sub hsol.continuousOn_ySq).sub
      ((continuous_const.inner continuous_id).comp_continuousOn hsol.continuousOn_x)
  have heq := eq_mul_exp_of_hasDerivWithinAt_Ici ha (fun s hs ↦ hsol.hasDerivWithinAt_y hs i) ht
  have hdiv : y t i / y t₀ i = Real.exp (∫ s in t₀..t, a s) := by
    rw [heq, mul_div_cancel_left₀ _ hy0.ne']
  rw [hdiv, Real.log_exp]
  have h1Int : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume t₀ t :=
    intervalIntegrable_const
  have hyInt : IntervalIntegrable (fun s ↦ ∑ j : Fin m, (y s j) ^ 2) volume t₀ t :=
    (hsol.continuousOn_ySq.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hxInt : IntervalIntegrable x volume t₀ t :=
    (hsol.continuousOn_x.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hcInt : IntervalIntegrable (fun s ↦ ⟪c i, x s⟫) volume t₀ t :=
    ((continuous_const.inner continuous_id |>.comp_continuousOn hsol.continuousOn_x).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hinner_int : ∫ s in t₀..t, ⟪c i, x s⟫ = ⟪c i, ∫ s in t₀..t, x s⟫ := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (c i)
    exact L.intervalIntegral_comp_comm hxInt
  have hsub1 : (∫ s in t₀..t, (1 - ∑ j : Fin m, (y s j) ^ 2) - ⟪c i, x s⟫) =
      (∫ s in t₀..t, 1 - ∑ j : Fin m, (y s j) ^ 2) - ∫ s in t₀..t, ⟪c i, x s⟫ :=
    intervalIntegral.integral_sub (h1Int.sub hyInt) hcInt
  have hsub2 : (∫ s in t₀..t, (1 : ℝ) - ∑ j : Fin m, (y s j) ^ 2) =
      (∫ _ in t₀..t, (1 : ℝ)) - ∫ s in t₀..t, ∑ j : Fin m, (y s j) ^ 2 :=
    intervalIntegral.integral_sub h1Int hyInt
  simp only [a]
  rw [hsub1, hsub2, intervalIntegral.integral_const, smul_eq_mul, mul_one, hinner_int]
  ring

/-- **Appendix A.1 Corollary (repaired, `main.tex:786-791`)**: when at least one axion mode is
initially excited (`∃ r, w t₀ r ≠ 0`) and `f t₀ > 0`, `w t r ≠ 0` and hence `f'(t) < 0` on all of
`[t₀, ∞)`. (Unconditionally without `w t₀ r ≠ 0`, `f'(t₀) = 0` can occur at `x = 0, w = 0`, as
witnessed in `Errata.lean`.) -/
theorem hasDerivWithinAt_f_lt_zero_of_w_ne_zero {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀)
    (hw0 : ∃ r : Fin p, w t₀ r ≠ 0) {t : ℝ} (ht : t ∈ Ici t₀) :
    derivWithin f (Ici t₀) t < 0 := by
  obtain ⟨r, hr0⟩ := hw0
  have ha : ContinuousOn (fun s ↦ (-(∑ i : Fin m, (y s i) ^ 2) + ⟪l r, x s⟫) * f s)
      (Ici t₀) := by
    have h1 : ContinuousOn (fun s ↦ ∑ i : Fin m, (y s i) ^ 2) (Ici t₀) :=
      continuousOn_finsetSum Finset.univ fun i _ ↦ (hsol.continuousOn_y i).pow 2
    have h2 : ContinuousOn (fun s ↦ ⟪l r, x s⟫) (Ici t₀) :=
      (continuous_const.inner continuous_id).comp_continuousOn hsol.continuousOn_x
    exact ((h1.neg).add h2).mul hsol.continuousOn_f
  have hwd : ∀ s ∈ Ici t₀, HasDerivWithinAt (fun u ↦ w u r)
      (((-(∑ i : Fin m, (y s i) ^ 2) + ⟪l r, x s⟫) * f s) * w s r) (Ici t₀) s := by
    intro s hs
    refine ((hsol s hs).2.1 r).congr_deriv ?_
    ring
  have hwt : w t r ≠ 0 := ne_zero_of_hasDerivWithinAt_mul_ne_zero ha hwd hr0 ht
  have hw_sq_pos : 0 < (w t r) ^ 2 := sq_pos_of_ne_zero hwt
  have hsum_pos : 0 < ∑ r' : Fin p, (w t r') ^ 2 :=
    lt_of_lt_of_le hw_sq_pos
      (Finset.single_le_sum (fun r' _ ↦ sq_nonneg (w t r')) (Finset.mem_univ r))
  have hxi_pos : 0 < xiAut (x t) (w t) := by
    rw [xiAut_def]
    linarith [sq_nonneg ‖x t‖]
  have hft : 0 < f t := f_pos_of_isAutonomousSol hsol hf0 ht
  have hdf : derivWithin f (Ici t₀) t = -xiAut (x t) (w t) * (f t) ^ 2 :=
    (hsol t ht).2.2.2.1.derivWithin (uniqueDiffOn_Ici t₀ t ht)
  rw [hdf]
  nlinarith [sq_pos_of_pos hft]

end Lemma1AndLemma2

section TimeReparametrization

/-- Forward clock `Φ(s) = t₀ + ∫_{t₀}^s f(u) du` mapping `[t₀, ∞)` bijectively onto `[t₀, ∞)`. -/
noncomputable def forwardClock (t₀ : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  t₀ + ∫ u in t₀..s, f u

/-- Rescaled time map `s : ℝ → ℝ` with `s t₀ = t₀` and `s'(t) = 1 / f(s(t))` on `[t₀, ∞)`, defined
as the inverse function of `forwardClock t₀ f` on `Ici t₀`. -/
noncomputable def rescaledTime (t₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if _h : t ∈ Ici t₀ then sInf {s ∈ Ici t₀ | t ≤ forwardClock t₀ f s} else t₀

theorem forwardClock_init (t₀ : ℝ) (f : ℝ → ℝ) : forwardClock t₀ f t₀ = t₀ := by
  simp [forwardClock]

theorem hasDerivWithinAt_forwardClock {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) {s : ℝ} (hs : s ∈ Ici t₀) :
    HasDerivWithinAt (forwardClock t₀ f) (f s) (Ici t₀) s := by
  have hint : IntervalIntegrable f volume t₀ s :=
    (hsol.continuousOn_f.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs
  have hf_meas : StronglyMeasurableAtFilter f (𝓝[Icc t₀ (s + 1)] s) volume :=
    (hsol.continuousOn_f.mono Icc_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
      measurableSet_Icc s
  have hf_cont : ContinuousWithinAt f (Icc t₀ (s + 1)) s :=
    (hsol.continuousOn_f s hs).mono Icc_subset_Ici_self
  have : Fact (s ∈ Icc t₀ (s + 1)) := ⟨⟨hs, by linarith [mem_Ici.mp hs]⟩⟩
  have hd_Icc : HasDerivWithinAt (fun u ↦ t₀ + ∫ r in t₀..u, f r) (f s) (Icc t₀ (s + 1)) s := by
    have hd := (intervalIntegral.integral_hasDerivWithinAt_right
      (s := Icc t₀ (s + 1)) (t := Icc t₀ (s + 1)) hint hf_meas hf_cont).const_add t₀
    simpa only [add_zero] using hd
  have hnhds : Icc t₀ (s + 1) ∈ 𝓝[Ici t₀] s :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio (s + 1), Iio_mem_nhds (by linarith), fun u hu ↦ ⟨hu.2, hu.1.le⟩⟩
  exact hd_Icc.mono_of_mem_nhdsWithin hnhds

theorem continuousOn_forwardClock {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) :
    ContinuousOn (forwardClock t₀ f) (Ici t₀) := fun _ hs ↦
  (hasDerivWithinAt_forwardClock hsol hs).continuousWithinAt

theorem strictMonoOn_forwardClock {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀) :
    StrictMonoOn (forwardClock t₀ f) (Ici t₀) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici t₀) (continuousOn_forwardClock hsol)
  intro s hs
  have hd := (hasDerivWithinAt_forwardClock hsol (interior_subset hs)).hasDerivAt
    (mem_interior_iff_mem_nhds.mp hs)
  rw [hd.deriv]
  exact f_pos_of_isAutonomousSol hsol hf0 (interior_subset hs)

theorem tendsto_forwardClock_atTop {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀) :
    Tendsto (forwardClock t₀ f) atTop atTop :=
  tendsto_atTop_add_const_left atTop t₀ (tendsto_integral_f_atTop hsol hf0)

theorem exists_eq_forwardClock {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    ∃ s ∈ Ici t₀, forwardClock t₀ f s = t := by
  have hcont := continuousOn_forwardClock hsol
  obtain ⟨M, hM_val, hM_ge⟩ := ((tendsto_atTop.mp (tendsto_forwardClock_atTop hsol hf0) t).and
    (eventually_ge_atTop t₀)).exists
  have hIVT := intermediate_value_Icc hM_ge (hcont.mono Icc_subset_Ici_self)
  have ht_mem : t ∈ Icc (forwardClock t₀ f t₀) (forwardClock t₀ f M) := by
    rw [forwardClock_init]
    exact ⟨ht, hM_val⟩
  obtain ⟨s, hsIcc, hs_eq⟩ := hIVT ht_mem
  exact ⟨s, hsIcc.1, hs_eq⟩

theorem rescaledTime_mem_Ici {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    rescaledTime t₀ f t ∈ Ici t₀ := by
  obtain ⟨s, hs, hs_eq⟩ := exists_eq_forwardClock hsol hf0 ht
  have hmono := strictMonoOn_forwardClock hsol hf0
  have hset : {u ∈ Ici t₀ | t ≤ forwardClock t₀ f u} = Ici s := by
    ext u
    simp only [mem_ofPred_eq, mem_Ici]
    constructor
    · rintro ⟨hu, htu⟩
      by_contra hlt
      push Not at hlt
      have hfl := hmono hu hs hlt
      linarith
    · intro hsu
      exact ⟨hs.trans hsu, hs_eq ▸ hmono.monotoneOn hs (hs.trans hsu) hsu⟩
  rw [rescaledTime, dite_eq_left ht, hset, csInf_Ici]
  exact hs

theorem forwardClock_rescaledTime {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    forwardClock t₀ f (rescaledTime t₀ f t) = t := by
  obtain ⟨s, hs, hs_eq⟩ := exists_eq_forwardClock hsol hf0 ht
  have hmono := strictMonoOn_forwardClock hsol hf0
  have hset : {u ∈ Ici t₀ | t ≤ forwardClock t₀ f u} = Ici s := by
    ext u
    simp only [mem_ofPred_eq, mem_Ici]
    constructor
    · rintro ⟨hu, htu⟩
      by_contra hlt
      push Not at hlt
      have hfl := hmono hu hs hlt
      linarith
    · intro hsu
      exact ⟨hs.trans hsu, hs_eq ▸ hmono.monotoneOn hs (hs.trans hsu) hsu⟩
  rw [rescaledTime, dite_eq_left ht, hset, csInf_Ici]
  exact hs_eq

theorem rescaledTime_forwardClock {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀)
    {s : ℝ} (hs : s ∈ Ici t₀) :
    rescaledTime t₀ f (forwardClock t₀ f s) = s := by
  have hft : forwardClock t₀ f s ∈ Ici t₀ := by
    change t₀ ≤ forwardClock t₀ f s
    calc t₀ = forwardClock t₀ f t₀ := (forwardClock_init t₀ f).symm
      _ ≤ forwardClock t₀ f s :=
        (strictMonoOn_forwardClock hsol hf0).monotoneOn self_mem_Ici hs hs
  have heq := forwardClock_rescaledTime hsol hf0 hft
  exact (strictMonoOn_forwardClock hsol hf0).injOn
    (rescaledTime_mem_Ici hsol hf0 hft) hs heq

theorem rescaledTime_init {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀) :
    rescaledTime t₀ f t₀ = t₀ := by
  simpa only [forwardClock_init] using rescaledTime_forwardClock hsol hf0 self_mem_Ici

theorem strictMonoOn_rescaledTime {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀) :
    StrictMonoOn (rescaledTime t₀ f) (Ici t₀) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  by_contra hnot
  push Not at hnot
  have hle := (strictMonoOn_forwardClock hsol hf0).monotoneOn
    (rescaledTime_mem_Ici hsol hf0 ht₂) (rescaledTime_mem_Ici hsol hf0 ht₁) hnot
  rw [forwardClock_rescaledTime hsol hf0 ht₁, forwardClock_rescaledTime hsol hf0 ht₂] at hle
  linarith

theorem tendsto_rescaledTime_atTop {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀) :
    Tendsto (rescaledTime t₀ f) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  let M' := max t₀ M
  refine ⟨forwardClock t₀ f M', fun t ht ↦ ?_⟩
  have hM'_mem : M' ∈ Ici t₀ := le_max_left t₀ M
  have hfc_mem : forwardClock t₀ f M' ∈ Ici t₀ := by
    change t₀ ≤ forwardClock t₀ f M'
    calc t₀ = forwardClock t₀ f t₀ := (forwardClock_init t₀ f).symm
      _ ≤ forwardClock t₀ f M' :=
        (strictMonoOn_forwardClock hsol hf0).monotoneOn self_mem_Ici hM'_mem hM'_mem
  have hle := (strictMonoOn_rescaledTime hsol hf0).monotoneOn hfc_mem (hfc_mem.trans ht) ht
  rw [rescaledTime_forwardClock hsol hf0 hM'_mem] at hle
  exact (le_max_right t₀ M).trans hle

theorem continuousOn_rescaledTime {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀) :
    ContinuousOn (rescaledTime t₀ f) (Ici t₀) := by
  have hmono := strictMonoOn_rescaledTime hsol hf0
  have hfc := strictMonoOn_forwardClock hsol hf0
  intro t ht
  have hright : ContinuousWithinAt (rescaledTime t₀ f) (Ici t) t := by
    refine (hmono.mono fun u hu ↦ ht.trans hu).continuousWithinAt_right_of_surjOn
      self_mem_nhdsWithin ?_
    intro s hs
    have hs_Ici : s ∈ Ici t₀ := (rescaledTime_mem_Ici hsol hf0 ht).trans hs.le
    refine ⟨forwardClock t₀ f s, ?_, rescaledTime_forwardClock hsol hf0 hs_Ici⟩
    change t ≤ forwardClock t₀ f s
    rw [← forwardClock_rescaledTime hsol hf0 ht]
    exact (hfc (rescaledTime_mem_Ici hsol hf0 ht) hs_Ici hs).le
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_gt
  · exact hright
  · have hleft : ContinuousWithinAt (rescaledTime t₀ f) (Iic t) t := by
      refine (hmono.mono Icc_subset_Ici_self).continuousWithinAt_left_of_exists_between
        (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Ioi t₀, Ioi_mem_nhds ht_gt, fun u hu ↦ ⟨hu.1.le, hu.2⟩⟩) ?_
      intro b hb
      let b' := max t₀ b
      have hb'_Ici : b' ∈ Ici t₀ := le_max_left t₀ b
      have hb'_lt : b' < rescaledTime t₀ f t := by
        refine max_lt ?_ hb
        have ht0_lt : rescaledTime t₀ f t₀ < rescaledTime t₀ f t := hmono self_mem_Ici ht ht_gt
        rwa [rescaledTime_init hsol hf0] at ht0_lt
      have hfc_le : t₀ ≤ forwardClock t₀ f b' := by
        calc t₀ = forwardClock t₀ f t₀ := (forwardClock_init t₀ f).symm
          _ ≤ forwardClock t₀ f b' := hfc.monotoneOn self_mem_Ici hb'_Ici hb'_Ici
      have hfc_lt : forwardClock t₀ f b' < t := by
        rw [← forwardClock_rescaledTime hsol hf0 ht]
        exact hfc hb'_Ici (rescaledTime_mem_Ici hsol hf0 ht) hb'_lt
      refine ⟨forwardClock t₀ f b', ⟨hfc_le, hfc_lt.le⟩, ?_⟩
      rw [rescaledTime_forwardClock hsol hf0 hb'_Ici]
      exact ⟨le_max_right t₀ b, hb'_lt⟩
    have hcontAt : ContinuousAt (rescaledTime t₀ f) t :=
      continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
    exact hcontAt.continuousWithinAt

theorem hasDerivWithinAt_rescaledTime {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (rescaledTime t₀ f) (1 / f (rescaledTime t₀ f t)) (Ici t₀) t := by
  have hst : rescaledTime t₀ f t ∈ Ici t₀ := rescaledTime_mem_Ici hsol hf0 ht
  have hf_pos : 0 < f (rescaledTime t₀ f t) := f_pos_of_isAutonomousSol hsol hf0 hst
  have hfc_d := hasDerivWithinAt_forwardClock hsol hst
  have hs_cont := continuousOn_rescaledTime hsol hf0 t ht
  have hmap : MapsTo (rescaledTime t₀ f) (Ici t₀) (Ici t₀) :=
    fun u hu ↦ rescaledTime_mem_Ici hsol hf0 hu
  have hslope_fc := hasDerivWithinAt_iff_tendsto_slope.mp hfc_d
  have hs_ne : ∀ u ∈ Ici t₀ \ {t}, rescaledTime t₀ f u ≠ rescaledTime t₀ f t := by
    intro u hu heq
    have hu_eq : u = t := (strictMonoOn_rescaledTime hsol hf0).injOn hu.1 ht heq
    exact hu.2 hu_eq
  have hcomp_s : Tendsto (fun u ↦ slope (forwardClock t₀ f) (rescaledTime t₀ f t)
      (rescaledTime t₀ f u)) (𝓝[Ici t₀ \ {t}] t) (𝓝 (f (rescaledTime t₀ f t))) := by
    refine hslope_fc.comp ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact hs_cont.mono_left (nhdsWithin_mono t sdiff_subset)
    · exact eventually_nhdsWithin_of_forall fun u hu ↦ ⟨hmap hu.1, hs_ne u hu⟩
  have hinv_slope : Tendsto (slope (rescaledTime t₀ f) t) (𝓝[Ici t₀ \ {t}] t)
      (𝓝 (1 / f (rescaledTime t₀ f t))) := by
    have hinv_lim : Tendsto (fun u ↦ (slope (forwardClock t₀ f) (rescaledTime t₀ f t)
        (rescaledTime t₀ f u))⁻¹) (𝓝[Ici t₀ \ {t}] t)
        (𝓝 (1 / f (rescaledTime t₀ f t))) := by
      simpa only [one_div] using hcomp_s.inv₀ hf_pos.ne'
    refine hinv_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hne : rescaledTime t₀ f u - rescaledTime t₀ f t ≠ 0 := sub_ne_zero.mpr (hs_ne u hu)
    have hut : u - t ≠ 0 := sub_ne_zero.mpr hu.2
    rw [slope_def_field, slope_def_field, forwardClock_rescaledTime hsol hf0 hu.1,
      forwardClock_rescaledTime hsol hf0 ht]
    field_simp [hne, hut]
  exact hasDerivWithinAt_iff_tendsto_slope.mpr hinv_slope

/-- **Time reparametrization (`main.tex:800-805`)**: if `(x, w, y, f)` is an `IsAutonomousSol`
with `0 < f t₀`, then `(x ∘ s, w ∘ s, y ∘ s)` is an `IsRescaledSol`, where `s = rescaledTime t₀ f`
solves `s'(t) = 1 / f(s(t))` with `s t₀ = t₀`. -/
theorem isRescaledSol_of_isAutonomousSol {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀) :
    IsRescaledSol c l t₀ (x ∘ rescaledTime t₀ f) (w ∘ rescaledTime t₀ f)
      (y ∘ rescaledTime t₀ f) := by
  intro t ht
  let s := rescaledTime t₀ f
  have hst : s t ∈ Ici t₀ := rescaledTime_mem_Ici hsol hf0 ht
  have hmap : MapsTo s (Ici t₀) (Ici t₀) := fun u hu ↦ rescaledTime_mem_Ici hsol hf0 hu
  have hs_d := hasDerivWithinAt_rescaledTime hsol hf0 ht
  have hf_ne : f (s t) ≠ 0 := (f_pos_of_isAutonomousSol hsol hf0 hst).ne'
  obtain ⟨hxd, hwd, hyd, _, hsph⟩ := hsol (s t) hst
  refine ⟨?_, fun r ↦ ?_, fun i ↦ ?_, hsph⟩
  · have hcomp := hxd.scomp t hs_d hmap
    refine hcomp.congr_deriv ?_
    change (1 / f (s t)) • f (s t) • ((-(∑ i : Fin m, (y (s t) i) ^ 2) • x (s t) +
        ∑ i : Fin m, (y (s t) i) ^ 2 • c i - ∑ r : Fin p, (w (s t) r) ^ 2 • l r)) =
      -(∑ i : Fin m, (y (s t) i) ^ 2) • x (s t) + ∑ i : Fin m, (y (s t) i) ^ 2 • c i -
        ∑ r : Fin p, (w (s t) r) ^ 2 • l r
    rw [smul_smul, one_div_mul_cancel hf_ne, one_smul]
  · have hcomp := (hwd r).comp t hs_d hmap
    refine hcomp.congr_deriv ?_
    change ((-∑ i : Fin m, (y (s t) i) ^ 2 + ⟪l r, x (s t)⟫) * w (s t) r * f (s t)) *
        (1 / f (s t)) =
      (-∑ i : Fin m, (y (s t) i) ^ 2 + ⟪l r, x (s t)⟫) * w (s t) r
    field_simp [hf_ne]
  · have hcomp := (hyd i).comp t hs_d hmap
    refine hcomp.congr_deriv ?_
    change ((1 - ∑ j : Fin m, (y (s t) j) ^ 2 - ⟪c i, x (s t)⟫) * y (s t) i * f (s t)) *
        (1 / f (s t)) =
      (1 - ∑ j : Fin m, (y (s t) j) ^ 2 - ⟪c i, x (s t)⟫) * y (s t) i
    field_simp [hf_ne]

/-- Equivalence of asymptotic limits along physical time `s` and rescaled time
`s ∘ rescaledTime t₀ f`: for any `g : ℝ → α`, `Tendsto g atTop l ↔ Tendsto (g ∘ rescaledTime t₀ f)
atTop l`. -/
theorem tendsto_comp_rescaledTime_iff {n m p : ℕ} {α : Type*}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀)
    {g : ℝ → α} {L : Filter α} :
    Tendsto g atTop L ↔ Tendsto (g ∘ rescaledTime t₀ f) atTop L := by
  constructor
  · intro hg
    exact hg.comp (tendsto_rescaledTime_atTop hsol hf0)
  · intro hgs
    have hcomp := hgs.comp (tendsto_forwardClock_atTop hsol hf0)
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with u hu
    change g (rescaledTime t₀ f (forwardClock t₀ f u)) = g u
    rw [rescaledTime_forwardClock hsol hf0 hu]

/-- Equivalence of `liminf` along physical time and rescaled time for bounded-on-tail `g`. -/
theorem liminf_comp_rescaledTime {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀)
    {g : ℝ → ℝ} {a b : ℝ} (hg_tail : ∀ t ∈ Ici t₀, a ≤ g t ∧ g t ≤ b) :
    liminf (g ∘ rescaledTime t₀ f) atTop = liminf g atTop := by
  have hg_bdd_ge : atTop.IsBoundedUnder (· ≥ ·) g :=
    ⟨a, eventually_ge_atTop t₀ |>.mono fun t ht ↦ (hg_tail t ht).1⟩
  have hcomp_bdd_ge : atTop.IsBoundedUnder (· ≥ ·) (g ∘ rescaledTime t₀ f) :=
    ⟨a, eventually_ge_atTop t₀ |>.mono fun t ht ↦
      (hg_tail _ (rescaledTime_mem_Ici hsol hf0 ht)).1⟩
  have hcob_g : (map (rescaledTime t₀ f) atTop).IsCoboundedUnder (· ≥ ·) g :=
    IsBoundedUnder.isCoboundedUnder_ge ⟨b, eventually_map.mpr (eventually_ge_atTop t₀ |>.mono
      fun t ht ↦ (hg_tail _ (rescaledTime_mem_Ici hsol hf0 ht)).2)⟩
  have hcob_fc : (map (forwardClock t₀ f) atTop).IsCoboundedUnder (· ≥ ·)
      (g ∘ rescaledTime t₀ f) :=
    IsBoundedUnder.isCoboundedUnder_ge ⟨b, eventually_map.mpr (eventually_ge_atTop t₀ |>.mono
      fun t ht ↦ (hg_tail _ (rescaledTime_mem_Ici hsol hf0 (by
        change t₀ ≤ forwardClock t₀ f t
        calc t₀ = forwardClock t₀ f t₀ := (forwardClock_init t₀ f).symm
          _ ≤ forwardClock t₀ f t :=
            (strictMonoOn_forwardClock hsol hf0).monotoneOn self_mem_Ici ht ht))).2)⟩
  have h1 : liminf g atTop ≤ liminf (g ∘ rescaledTime t₀ f) atTop :=
    (tendsto_rescaledTime_atTop hsol hf0).liminf_le_liminf_comp hcob_g hg_bdd_ge
  have h2 : liminf (g ∘ rescaledTime t₀ f) atTop ≤
      liminf ((g ∘ rescaledTime t₀ f) ∘ forwardClock t₀ f) atTop :=
    (tendsto_forwardClock_atTop hsol hf0).liminf_le_liminf_comp hcob_fc hcomp_bdd_ge
  have h3 : liminf ((g ∘ rescaledTime t₀ f) ∘ forwardClock t₀ f) atTop = liminf g atTop := by
    refine liminf_congr ?_
    filter_upwards [eventually_ge_atTop t₀] with u hu
    change g (rescaledTime t₀ f (forwardClock t₀ f u)) = g u
    rw [rescaledTime_forwardClock hsol hf0 hu]
  exact le_antisymm (h2.trans_eq h3) h1

/-- Equivalence of `limsup` along physical time and rescaled time for bounded-on-tail `g`. -/
theorem limsup_comp_rescaledTime {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀)
    {g : ℝ → ℝ} {a b : ℝ} (hg_tail : ∀ t ∈ Ici t₀, a ≤ g t ∧ g t ≤ b) :
    limsup (g ∘ rescaledTime t₀ f) atTop = limsup g atTop := by
  have hg_bdd_le : atTop.IsBoundedUnder (· ≤ ·) g :=
    ⟨b, eventually_ge_atTop t₀ |>.mono fun t ht ↦ (hg_tail t ht).2⟩
  have hcomp_bdd_le : atTop.IsBoundedUnder (· ≤ ·) (g ∘ rescaledTime t₀ f) :=
    ⟨b, eventually_ge_atTop t₀ |>.mono fun t ht ↦
      (hg_tail _ (rescaledTime_mem_Ici hsol hf0 ht)).2⟩
  have hcob_g : (map (rescaledTime t₀ f) atTop).IsCoboundedUnder (· ≤ ·) g :=
    IsBoundedUnder.isCoboundedUnder_le ⟨a, eventually_map.mpr (eventually_ge_atTop t₀ |>.mono
      fun t ht ↦ (hg_tail _ (rescaledTime_mem_Ici hsol hf0 ht)).1)⟩
  have hcob_fc : (map (forwardClock t₀ f) atTop).IsCoboundedUnder (· ≤ ·)
      (g ∘ rescaledTime t₀ f) :=
    IsBoundedUnder.isCoboundedUnder_le ⟨a, eventually_map.mpr (eventually_ge_atTop t₀ |>.mono
      fun t ht ↦ (hg_tail _ (rescaledTime_mem_Ici hsol hf0 (by
        change t₀ ≤ forwardClock t₀ f t
        calc t₀ = forwardClock t₀ f t₀ := (forwardClock_init t₀ f).symm
          _ ≤ forwardClock t₀ f t :=
            (strictMonoOn_forwardClock hsol hf0).monotoneOn self_mem_Ici ht ht))).1)⟩
  have h1 : limsup (g ∘ rescaledTime t₀ f) atTop ≤ limsup g atTop :=
    (tendsto_rescaledTime_atTop hsol hf0).limsup_comp_le_limsup hcob_g hg_bdd_le
  have h2 : limsup ((g ∘ rescaledTime t₀ f) ∘ forwardClock t₀ f) atTop ≤
      limsup (g ∘ rescaledTime t₀ f) atTop :=
    (tendsto_forwardClock_atTop hsol hf0).limsup_comp_le_limsup hcob_fc hcomp_bdd_le
  have h3 : limsup ((g ∘ rescaledTime t₀ f) ∘ forwardClock t₀ f) atTop = limsup g atTop := by
    refine limsup_congr ?_
    filter_upwards [eventually_ge_atTop t₀] with u hu
    change g (rescaledTime t₀ f (forwardClock t₀ f u)) = g u
    rw [rescaledTime_forwardClock hsol hf0 hu]
  exact le_antisymm h1 (h3.symm.trans_le h2)

end TimeReparametrization

section AsymptoticLemmas

/-- In any `IsRescaledSol`, `y^2` has bounded derivative on `[t₀, ∞)`, hence if `∫_{[t₀, ∞)} y^2`
converges (i.e. finite limit of `∫_{t₀}^T y^2`), then `y^2(t) → 0` and `xiAut(t) → 1`. -/
theorem tendsto_ySq_zero_of_bddAbove_integral {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y)
    {M : ℝ} (hbdd : ∀ t ∈ Ici t₀, ∫ s in t₀..t, ∑ i : Fin m, (y s i) ^ 2 ≤ M) :
    Tendsto (fun t ↦ ∑ i : Fin m, (y t i) ^ 2) atTop (𝓝 0) := by
  let u : ℝ → ℝ := fun t ↦ ∑ i : Fin m, (y t i) ^ 2
  have hu_cont : ContinuousOn u (Ici t₀) := hsol.continuousOn_ySq
  have hu_nonneg : ∀ t ∈ Ici t₀, 0 ≤ u t := fun t _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hu_int_loc : ∀ t ≥ t₀, IntervalIntegrable u volume t₀ t := fun t ht ↦
    (hu_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hu_int : IntegrableOn u (Ici t₀) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded M t₀
      (fun T ↦ by
        rcases le_total t₀ T with hT | hT
        · rw [max_eq_right hT]
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (hu_int_loc T hT)
        · rw [max_eq_left hT]; simp)
      (tendsto_atTop_mono (fun T ↦ le_max_right t₀ T) tendsto_id) ?_
    filter_upwards [eventually_ge_atTop t₀] with T hT
    rw [max_eq_right hT]
    have hcongr : ∫ t in t₀..T, ‖u t‖ = ∫ t in t₀..T, u t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hT] at ht
        exact Real.norm_of_nonneg (hu_nonneg t ht.1)
    rw [hcongr]
    exact hbdd T hT
  let u' : ℝ → ℝ := fun t ↦
    ∑ i : Fin m, 2 * (1 - ∑ j : Fin m, (y t j) ^ 2 - ⟪c i, x t⟫) * (y t i) ^ 2
  have hu_deriv : ∀ t > t₀, HasDerivWithinAt u (0 + u' t) (Ioi t) t := by
    intro t ht
    rw [zero_add]
    have hterm : ∀ i : Fin m, HasDerivWithinAt (fun s ↦ (y s i) ^ 2)
        (2 * (1 - ∑ j : Fin m, (y t j) ^ 2 - ⟪c i, x t⟫) * (y t i) ^ 2) (Ici t₀) t :=
      fun i ↦ ((hsol.hasDerivWithinAt_y ht.le i).pow 2).congr_deriv (by ring)
    have hsum : HasDerivWithinAt (fun s ↦ ∑ i : Fin m, (y s i) ^ 2) (u' t) (Ici t₀) t :=
      HasDerivWithinAt.fun_sum fun i _ ↦ hterm i
    exact hsum.mono fun s (hs : t < s) ↦ ht.le.trans hs.le
  let B : ℝ := ∑ i : Fin m, 2 * (2 + ‖c i‖)
  have hν_cont : ContinuousOn u' (Ici t₀) := by
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hinner : ContinuousOn (fun s ↦ ⟪c i, x s⟫) (Ici t₀) :=
      (continuous_const.inner continuous_id).comp_continuousOn hsol.continuousOn_x
    have hfac : ContinuousOn (fun s ↦ 2 * (1 - ∑ j : Fin m, (y s j) ^ 2 - ⟪c i, x s⟫))
        (Ici t₀) :=
      continuousOn_const.mul ((continuousOn_const.sub hsol.continuousOn_ySq).sub hinner)
    exact hfac.mul ((hsol.continuousOn_y i).pow 2)
  have hν_meas : AEStronglyMeasurable u' (volume.restrict (Ici t₀)) :=
    hν_cont.aestronglyMeasurable measurableSet_Ici
  have hν_bd : ∀ᵐ t ∂(volume.restrict (Ici t₀)), ‖u' t‖ ≤ B := by
    refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht ↦ ?_)
    have h1 := norm_le_one_of_xiAut_add_sq_eq_one (hsol.sphere ht)
    have hy_le : ∑ j : Fin m, (y t j) ^ 2 ≤ 1 := (hsol.ySq_nonneg_le_one ht).2
    have hy_nn : 0 ≤ ∑ j : Fin m, (y t j) ^ 2 := (hsol.ySq_nonneg_le_one ht).1
    have hc_le : ∀ i : Fin m, |1 - ∑ j : Fin m, (y t j) ^ 2 - ⟪c i, x t⟫| ≤ 2 + ‖c i‖ := fun i ↦ by
      have hcs : |⟪c i, x t⟫| ≤ ‖c i‖ * ‖x t‖ := abs_real_inner_le_norm _ _
      have hcx : |⟪c i, x t⟫| ≤ ‖c i‖ := hcs.trans (mul_le_of_le_one_right (norm_nonneg _) h1.1)
      rw [abs_le] at hcx ⊢
      constructor <;> linarith
    have hsum_le : |u' t| ≤ ∑ i : Fin m, 2 * (2 + ‖c i‖) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hyi : (y t i) ^ 2 ≤ 1 := by
        have := h1.2.2.1 i
        nlinarith [abs_le.mp this]
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
        abs_of_nonneg (sq_nonneg (y t i))]
      calc 2 * |1 - ∑ j : Fin m, (y t j) ^ 2 - ⟪c i, x t⟫| * (y t i) ^ 2
        _ ≤ 2 * (2 + ‖c i‖) * (y t i) ^ 2 := by gcongr; exact hc_le i
        _ ≤ 2 * (2 + ‖c i‖) * 1 := by gcongr
        _ = 2 * (2 + ‖c i‖) := mul_one _
    simpa only [Real.norm_eq_abs] using hsum_le
  have hν_mem : MemLp u' ⊤ (volume.restrict (Ici t₀)) := memLp_top_of_bound hν_meas B hν_bd
  exact (ODE.tendsto_zero_of_integrableOn_of_hasDerivWithinAt_add hu_int hu_cont hu_deriv
    integrableOn_zero hν_mem).2

/-- Consequent convergence `xiAut → 1` when `∫ y^2` is bounded above. -/
theorem tendsto_xiAut_one_of_bddAbove_integral {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ}
    {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y)
    {M : ℝ} (hbdd : ∀ t ∈ Ici t₀, ∫ s in t₀..t, ∑ i : Fin m, (y s i) ^ 2 ≤ M) :
    Tendsto (fun t ↦ xiAut (x t) (w t)) atTop (𝓝 1) := by
  have hy0 := tendsto_ySq_zero_of_bddAbove_integral hsol hbdd
  have h1 : Tendsto (fun t ↦ 1 - ∑ i : Fin m, (y t i) ^ 2) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hy0
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  linarith [hsol.sphere ht]

/-- Forward integrating-factor lower bound: if `g' t ≥ (-g t + A) * ySq t` on `[t₀, ∞)`,
then `g t ≥ A + (g t₀ - A) * exp (-∫_{t₀}^t ySq)`. -/
theorem le_of_hasDerivWithinAt_ge_sub_mul {t₀ A : ℝ} {g g' ySq : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici t₀)) (hy_cont : ContinuousOn ySq (Ici t₀))
    (hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt g (g' t) (Ici t₀) t)
    (hge : ∀ t ∈ Ici t₀, (-g t + A) * ySq t ≤ g' t)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    A + (g t₀ - A) * Real.exp (-∫ s in t₀..t, ySq s) ≤ g t := by
  let Φ : ℝ → ℝ := fun s ↦ ∫ r in t₀..s, ySq r
  let z : ℝ → ℝ := fun s ↦ (g s - A) * Real.exp (Φ s)
  have hΦ_d : ∀ s ∈ Ici t₀, HasDerivWithinAt Φ (ySq s) (Ici t₀) s := by
    intro s hs
    have hint : IntervalIntegrable ySq volume t₀ s :=
      (hy_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs
    have hm : StronglyMeasurableAtFilter ySq (𝓝[Icc t₀ (s + 1)] s) volume :=
      (hy_cont.mono Icc_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Icc s
    have hc : ContinuousWithinAt ySq (Icc t₀ (s + 1)) s :=
      (hy_cont s hs).mono Icc_subset_Ici_self
    have : Fact (s ∈ Icc t₀ (s + 1)) := ⟨⟨hs, by linarith [mem_Ici.mp hs]⟩⟩
    have hd := intervalIntegral.integral_hasDerivWithinAt_right
      (s := Icc t₀ (s + 1)) (t := Icc t₀ (s + 1)) hint hm hc
    have hnhds : Icc t₀ (s + 1) ∈ 𝓝[Ici t₀] s :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio (s + 1), Iio_mem_nhds (by linarith), fun u hu ↦ ⟨hu.2, hu.1.le⟩⟩
    exact hd.mono_of_mem_nhdsWithin hnhds
  have hz_cont : ContinuousOn z (Ici t₀) :=
    (hg_cont.sub continuousOn_const).mul (Real.continuous_exp.comp_continuousOn
      fun s hs ↦ (hΦ_d s hs).continuousWithinAt)
  have hz_d : ∀ s ∈ Ici t₀, HasDerivWithinAt z ((g' s + (g s - A) * ySq s) * Real.exp (Φ s))
      (Ici t₀) s := by
    intro s hs
    exact (((hderiv s hs).sub_const A).mul (hΦ_d s hs).exp).congr_deriv (by ring)
  have hz_mono : MonotoneOn z (Ici t₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun s ↦ (g' s + (g s - A) * ySq s) * Real.exp (Φ s))
      (convex_Ici t₀) hz_cont ?_ ?_
    · intro s hs
      exact (hz_d s (interior_subset hs)).mono interior_subset
    · intro s hs
      have h1 : 0 ≤ g' s + (g s - A) * ySq s := by linarith [hge s (interior_subset hs)]
      exact mul_nonneg h1 (Real.exp_pos _).le
  have hzle : z t₀ ≤ z t := hz_mono self_mem_Ici ht ht
  have hz0 : z t₀ = g t₀ - A := by simp [z, Φ]
  rw [hz0] at hzle
  have hmul : (g t₀ - A) * Real.exp (-Φ t) ≤ g t - A := by
    have hexp_pos : 0 < Real.exp (-Φ t) := Real.exp_pos _
    have h1 := mul_le_mul_of_nonneg_right hzle hexp_pos.le
    calc (g t₀ - A) * Real.exp (-Φ t)
      _ ≤ ((g t - A) * Real.exp (Φ t)) * Real.exp (-Φ t) := h1
      _ = (g t - A) * (Real.exp (Φ t) * Real.exp (-Φ t)) := by ring
      _ = g t - A := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  dsimp only [Φ] at hmul
  linarith

/-- Forward integrating-factor upper bound: if `g' t ≤ (-g t + A) * ySq t` on `[t₀, ∞)`,
then `g t ≤ A + (g t₀ - A) * exp (-∫_{t₀}^t ySq)`. -/
theorem le_of_hasDerivWithinAt_le_sub_mul {t₀ A : ℝ} {g g' ySq : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici t₀)) (hy_cont : ContinuousOn ySq (Ici t₀))
    (hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt g (g' t) (Ici t₀) t)
    (hle : ∀ t ∈ Ici t₀, g' t ≤ (-g t + A) * ySq t)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    g t ≤ A + (g t₀ - A) * Real.exp (-∫ s in t₀..t, ySq s) := by
  have hneg := le_of_hasDerivWithinAt_ge_sub_mul (A := -A) (g := fun s ↦ -g s)
    (g' := fun s ↦ -g' s) hg_cont.neg hy_cont (fun s hs ↦ (hderiv s hs).neg)
    (fun s hs ↦ by linarith [hle s hs]) ht
  have hcalc : -(A + (g t₀ - A) * Real.exp (-∫ s in t₀..t, ySq s)) =
      -A + (-g t₀ - -A) * Real.exp (-∫ s in t₀..t, ySq s) := by ring
  linarith

/-- Asymptotic `liminf` lower bound from `g(t) ≥ A + (g t₀ - A) * exp(-∫ ySq)` when
`∫_{t₀}^t ySq → +∞`. -/
theorem le_liminf_of_hasDerivWithinAt_ge_sub_mul {t₀ A : ℝ} {g g' ySq : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici t₀)) (hy_cont : ContinuousOn ySq (Ici t₀))
    (hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt g (g' t) (Ici t₀) t)
    (hge : ∀ t ∈ Ici t₀, (-g t + A) * ySq t ≤ g' t)
    (hdiv : Tendsto (fun t ↦ ∫ s in t₀..t, ySq s) atTop atTop)
    {M : ℝ} (hbd : ∀ t ∈ Ici t₀, g t ≤ M) :
    A ≤ liminf g atTop := by
  have hlim : Tendsto (fun t ↦ A + (g t₀ - A) * Real.exp (-∫ s in t₀..t, ySq s)) atTop (𝓝 A) := by
    have hexp : Tendsto (fun t ↦ Real.exp (-∫ s in t₀..t, ySq s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr hdiv)
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hexp.const_mul (g t₀ - A))
  have hcob : atTop.IsCoboundedUnder (· ≥ ·) g :=
    IsBoundedUnder.isCoboundedUnder_ge ⟨M, eventually_ge_atTop t₀ |>.mono fun t ht ↦ hbd t ht⟩
  have hle_lim : liminf (fun t ↦ A + (g t₀ - A) * Real.exp (-∫ s in t₀..t, ySq s)) atTop ≤
      liminf g atTop := by
    refine liminf_le_liminf ?_ ?_ hcob
    · filter_upwards [eventually_ge_atTop t₀] with t ht
      exact le_of_hasDerivWithinAt_ge_sub_mul hg_cont hy_cont hderiv hge ht
    · exact hlim.isBoundedUnder_ge
  rw [hlim.liminf_eq] at hle_lim
  exact hle_lim

/-- Asymptotic `limsup` upper bound from `g(t) ≤ A + (g t₀ - A) * exp(-∫ ySq)` when
`∫_{t₀}^t ySq → +∞`. -/
theorem limsup_le_of_hasDerivWithinAt_le_sub_mul {t₀ A : ℝ} {g g' ySq : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici t₀)) (hy_cont : ContinuousOn ySq (Ici t₀))
    (hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt g (g' t) (Ici t₀) t)
    (hle : ∀ t ∈ Ici t₀, g' t ≤ (-g t + A) * ySq t)
    (hdiv : Tendsto (fun t ↦ ∫ s in t₀..t, ySq s) atTop atTop)
    {m : ℝ} (hbd : ∀ t ∈ Ici t₀, m ≤ g t) :
    limsup g atTop ≤ A := by
  have hlim : Tendsto (fun t ↦ A + (g t₀ - A) * Real.exp (-∫ s in t₀..t, ySq s)) atTop (𝓝 A) := by
    have hexp : Tendsto (fun t ↦ Real.exp (-∫ s in t₀..t, ySq s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr hdiv)
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hexp.const_mul (g t₀ - A))
  have hcob : atTop.IsCoboundedUnder (· ≤ ·) g :=
    IsBoundedUnder.isCoboundedUnder_le ⟨m, eventually_ge_atTop t₀ |>.mono fun t ht ↦ hbd t ht⟩
  have hlim_le : limsup g atTop ≤
      limsup (fun t ↦ A + (g t₀ - A) * Real.exp (-∫ s in t₀..t, ySq s)) atTop := by
    refine limsup_le_limsup ?_ hcob hlim.isBoundedUnder_le
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact le_of_hasDerivWithinAt_le_sub_mul hg_cont hy_cont hderiv hle ht
  rw [hlim.limsup_eq] at hlim_le
  exact hlim_le

/-- Logistic comparison lower bound used in Theorem 6 (`main.tex:1063-1067`):
if `0 < ζ s ≤ 1` for `s ≥ t_*` and `ζ' s ≥ 2 * ζ s * (α - ζ s)` with `α ≥ 0` on `[t_*, ∞)`,
then `α ≤ liminf ζ atTop` (including the critical boundary `α = 0` via positivity,
and for `α > 0` via the Bernoulli substitution `u = ζ⁻¹ - α⁻¹`). -/
theorem le_liminf_of_hasDerivWithinAt_logistic {tstar α : ℝ} {ζ ζ' : ℝ → ℝ}
    (hα : 0 ≤ α) (hζ_cont : ContinuousOn ζ (Ici tstar))
    (hζ_pos : ∀ s ∈ Ici tstar, 0 < ζ s) (hζ_le : ∀ s ∈ Ici tstar, ζ s ≤ 1)
    (hderiv : ∀ s ∈ Ici tstar, HasDerivWithinAt ζ (ζ' s) (Ici tstar) s)
    (hge : ∀ s ∈ Ici tstar, 2 * ζ s * (α - ζ s) ≤ ζ' s) :
    α ≤ liminf ζ atTop := by
  have hcob : atTop.IsCoboundedUnder (· ≥ ·) ζ :=
    IsBoundedUnder.isCoboundedUnder_ge ⟨1, eventually_ge_atTop tstar |>.mono fun s hs ↦ hζ_le s hs⟩
  rcases hα.eq_or_lt with rfl | hα_pos
  · exact le_liminf_of_le hcob (eventually_ge_atTop tstar |>.mono fun s hs ↦ (hζ_pos s hs).le)
  · let z : ℝ → ℝ := fun s ↦ (ζ s)⁻¹ - α⁻¹
    have hz_cont : ContinuousOn z (Ici tstar) :=
      (hζ_cont.inv₀ fun s hs ↦ (hζ_pos s hs).ne').sub continuousOn_const
    have hz_d : ∀ s ∈ Ici tstar,
        HasDerivWithinAt z (-ζ' s / (ζ s) ^ 2) (Ici tstar) s := by
      intro s hs
      exact ((hderiv s hs).inv (hζ_pos s hs).ne').sub_const α⁻¹ |>.congr_deriv (by ring)
    have hz_le : ∀ s ∈ Ici tstar, -ζ' s / (ζ s) ^ 2 ≤ -(2 * α) * z s := by
      intro s hs
      have hzs : 0 < ζ s := hζ_pos s hs
      have hdiv : -ζ' s / (ζ s) ^ 2 ≤ -(2 * ζ s * (α - ζ s)) / (ζ s) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith [hge s hs]) (sq_nonneg _)
      refine hdiv.trans_eq ?_
      dsimp only [z]
      field_simp [hzs.ne', hα_pos.ne']
    have hz_bound : ∀ t ∈ Ici tstar, z t ≤ z tstar * Real.exp (-(2 * α) * (t - tstar)) := by
      intro t ht
      exact ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hz_cont
        (fun s hs ↦ (hz_d s hs).mono (Ici_subset_Ici.mpr hs)) hz_le ht
    have hz_lim : Tendsto (fun t ↦ z tstar * Real.exp (-(2 * α) * (t - tstar))) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t ↦ Real.exp (-(2 * α) * (t - tstar))) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have h1 : Tendsto (fun t : ℝ ↦ t - tstar) atTop atTop :=
          tendsto_atTop_add_const_right atTop (-tstar) tendsto_id
        exact h1.const_mul_atTop_of_neg (by linarith)
      simpa only [mul_zero] using hexp.const_mul (z tstar)
    have hlt : ∀ b < α, b ≤ liminf ζ atTop := by
      intro b hb
      rcases le_or_gt b 0 with hb0 | hb0
      · exact hb0.trans (le_liminf_of_le hcob (eventually_ge_atTop tstar |>.mono fun s hs ↦
          (hζ_pos s hs).le))
      · refine le_liminf_of_le hcob ?_
        have hgap : 0 < b⁻¹ - α⁻¹ := sub_pos.mpr (inv_strictAnti₀ hb0 hb)
        have hbound_ev : ∀ᶠ t in atTop,
            z tstar * Real.exp (-(2 * α) * (t - tstar)) ≤ b⁻¹ - α⁻¹ :=
          hz_lim.eventually (Iic_mem_nhds hgap)
        filter_upwards [eventually_ge_atTop tstar, hbound_ev] with t ht hzt
        have hinv_le : (ζ t)⁻¹ ≤ b⁻¹ := by
          have h1 := hz_bound t ht
          dsimp only [z] at h1
          linarith
        exact (inv_le_inv₀ (hζ_pos t ht) hb0).mp hinv_le
    exact le_of_forall_lt_imp_le_of_dense fun b hb ↦ hlt b hb

end AsymptoticLemmas

end Papers.arxiv_2406_17030
