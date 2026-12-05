module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cashous Bortner, John Gilliana, Dev Patel,
   Zaia Tamras, "Graph-Based Proofs of Indistinguishability of Linear Compartmental Models",
   arXiv:2412.01135, https://arxiv.org/abs/2412.01135. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01135.Examples

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Differential Elimination Example and Intermediate-Step Errata (`ex:ioequation`)

Formalization of the step-by-step differential elimination procedure for the running skeletal path
model $\mathcal{M}_3$ (`Example ex:ioequation`, `indist-ug.tex:484-544`) from Cashous Bortner,
John Gilliana, Dev Patel, and Zaia Tamras, *Graph-Based Proofs of Indistinguishability of Linear
Compartmental Models* (`arXiv:2412.01135`, submitted 2024-12-02), together with repaired
intermediate elimination identities and explicit smooth trajectory counterexamples witnessing four
compiled intermediate arithmetic typos in `indist-ug.tex:510,519,524,532-533`.

## Main declarations

- `Papers.arxiv_2412_01135.LinearCompartmentalModel.modelM3_elim_x3`,
  `LinearCompartmentalModel.modelM3_elim_step3`,
  `LinearCompartmentalModel.modelM3_elim_x2`,
  `LinearCompartmentalModel.modelM3_elim_x2_deriv`,
  `LinearCompartmentalModel.modelM3_elim_step5_repaired`,
  `LinearCompartmentalModel.modelM3_elim_x1_repaired`,
  `LinearCompartmentalModel.modelM3_elim_x1_deriv_repaired`,
  `LinearCompartmentalModel.modelM3_elim_io_equation`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.m3WitnessParam`, `m3WitnessX`,
  `m3WitnessU`, `m3WitnessY`, `m3WitnessParam_pos`, `isCompartmentalTrajectory_m3Witness`,
  `erratum_ex_ioequation_line510`, `erratum_ex_ioequation_line519`,
  `erratum_ex_ioequation_line524`, `erratum_ex_ioequation_line532`

## Source correspondence

- `indist-ug.tex` (`\label{ex:ioequation}`, `L484-544`):
  - Exact steps `L487-501`: `modelM3_elim_x3`, `modelM3_elim_step3`, `modelM3_elim_x2`,
    `modelM3_elim_x2_deriv`.
  - Repaired intermediate steps (`L510,519,524,532-533`): `modelM3_elim_step5_repaired`,
    `modelM3_elim_x1_repaired`, `modelM3_elim_x1_deriv_repaired`, and direct derivation of
    `modelM3_elim_io_equation` (`L540-541`).

## Formalization Notes

- Under every standing assumption of `Example ex:ioequation` (`0 < a p`, smooth trajectory of
  `modelM3`), `m3WitnessParam`, `m3WitnessX`, `m3WitnessU`, `m3WitnessY` satisfy
  `modelM3.IsCompartmentalTrajectory` with strictly positive parameters (`0 < m3WitnessParam p`)
  and `ContDiff ℝ 4` (indeed smooth) coordinates, yet violate:
  - `indist-ug.tex:510` (missing cancellation of $a_{32}$ in $-\frac{a_{32}}{a_{43}} y_4''$):
    `2 ≠ 0` (`erratum_ex_ioequation_line510`).
  - `indist-ug.tex:519` (propagated $a_{32}/a_{43}$ error and omitted division by $a_{21}$):
    `2 * t + 2 ≠ 4 * t + 6` for `0 ≤ t` (`2 ≠ 6` at `t = 0`, `erratum_ex_ioequation_line519`).
  - `indist-ug.tex:524` (differentiated form of `L519`): `2 ≠ 4` (`erratum_ex_ioequation_line524`).
  - `indist-ug.tex:532-533` (substitution of `L519,524` into `eq:iofind1`): `4 ≠ -4 * t - 6` for
    `0 ≤ t` (`4 ≠ -6` at `t = 0`, `erratum_ex_ioequation_line532`).
-/

public section

namespace Papers.arxiv_2412_01135

namespace LinearCompartmentalModel

section EliminationExamples

/-! ### Valid and Repaired Differential Elimination Identities (`ex:ioequation`) -/

private lemma iteratedDeriv_eq_deriv_of_hasDerivAt {f df : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (df t) t) (t : ℝ) : iteratedDeriv 1 f t = df t := by
  rw [iteratedDeriv_one, (hf t).deriv]

private lemma hasDerivAt_iteratedDeriv_of_contDiff4 {m : ℕ} (hm : m < 4) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 4 f) (t : ℝ) :
    HasDerivAt (fun s ↦ iteratedDeriv m f s) (iteratedDeriv (m + 1) f t) t := by
  have hd := (hf.differentiable_iteratedDeriv m (by exact_mod_cast hm) t).hasDerivAt
  rwa [← congrFun iteratedDeriv_succ t] at hd

private lemma contDiff_y3_of_traj {a : modelM3.Param → ℝ} {x u y : ℝ → Fin 4 → ℝ}
    (htraj : modelM3.IsCompartmentalTrajectory a x u y)
    (hx : ∀ v, ContDiff ℝ 4 (fun t ↦ x t v)) : ContDiff ℝ 4 (fun s ↦ y s 3) := by
  have hy3 : (fun s ↦ y s 3) = (fun s ↦ x s 3) := funext fun s ↦
    ((isCompartmentalTrajectory_modelM3_iff a x u y).mp htraj).1 s |>.2.2.2
  rw [hy3]; exact hx 3

/-- Step 1--2 (`indist-ug.tex:487,489`): solving $y_4' = a_{43} x_3$ for $x_3$. -/
theorem modelM3_elim_x3 {a : modelM3.Param → ℝ} {x u y : ℝ → Fin 4 → ℝ}
    (htraj : modelM3.IsCompartmentalTrajectory a x u y) (ha43 : a m3a43 ≠ 0) (t : ℝ) :
    iteratedDeriv 1 (fun s ↦ y s 3) t = a m3a43 * x t 2 ∧
      x t 2 = (1 / a m3a43) * iteratedDeriv 1 (fun s ↦ y s 3) t := by
  obtain ⟨huy, _, _, _, h3⟩ := (isCompartmentalTrajectory_modelM3_iff a x u y).mp htraj
  have hy3 : ∀ s, y s 3 = x s 3 := fun s ↦ (huy s).2.2.2
  have hd : ∀ s, HasDerivAt (fun τ ↦ y τ 3) (a m3a43 * x s 2) s := fun s ↦ by
    simpa only [hy3] using h3 s
  have h1 : iteratedDeriv 1 (fun s ↦ y s 3) t = a m3a43 * x t 2 :=
    iteratedDeriv_eq_deriv_of_hasDerivAt hd t
  refine ⟨h1, ?_⟩
  rw [h1]; field_simp [ha43]

/-- Step 3 (`indist-ug.tex:491-492`): substituting $x_3 = y_4'/a_{43}$ into \eqref{eq:iofind3}. -/
theorem modelM3_elim_step3 {a : modelM3.Param → ℝ} {x u y : ℝ → Fin 4 → ℝ}
    (htraj : modelM3.IsCompartmentalTrajectory a x u y)
    (hx : ∀ v, ContDiff ℝ 4 (fun t ↦ x t v)) (ha43 : a m3a43 ≠ 0) (t : ℝ) :
    (1 / a m3a43) * iteratedDeriv 2 (fun s ↦ y s 3) t =
      a m3a32 * x t 1 - (a m3a03 / a m3a43 + 1) * iteratedDeriv 1 (fun s ↦ y s 3) t := by
  have hy3_cd := contDiff_y3_of_traj htraj hx
  have hx3 := fun s ↦ (modelM3_elim_x3 htraj ha43 s).2
  have h2 := ((isCompartmentalTrajectory_modelM3_iff a x u y).mp htraj).2.2.2.1 t
  have hy1d : HasDerivAt (fun s ↦ (1 / a m3a43) * iteratedDeriv 1 (fun τ ↦ y τ 3) s)
      ((1 / a m3a43) * iteratedDeriv 2 (fun τ ↦ y τ 3) t) t :=
    (hasDerivAt_iteratedDeriv_of_contDiff4 (by omega) hy3_cd t).const_mul (1 / a m3a43)
  have hcongr : (fun s ↦ x s 2) = fun s ↦ (1 / a m3a43) * iteratedDeriv 1 (fun τ ↦ y τ 3) s :=
    funext hx3
  have heq : (1 / a m3a43) * iteratedDeriv 2 (fun τ ↦ y τ 3) t =
      a m3a32 * x t 1 - (a m3a03 + a m3a43) * x t 2 :=
    (hcongr ▸ h2).unique hy1d |>.symm
  rw [heq, hx3 t]; field_simp [ha43]

/-- Step 4 (`indist-ug.tex:497,501`): eliminating $x_2$ and differentiating $x_2'$. -/
theorem modelM3_elim_x2 {a : modelM3.Param → ℝ} {x u y : ℝ → Fin 4 → ℝ}
    (htraj : modelM3.IsCompartmentalTrajectory a x u y)
    (hx : ∀ v, ContDiff ℝ 4 (fun t ↦ x t v)) (ha43 : a m3a43 ≠ 0) (ha32 : a m3a32 ≠ 0)
    (t : ℝ) :
    x t 1 = (1 / (a m3a43 * a m3a32)) * iteratedDeriv 2 (fun s ↦ y s 3) t +
      (a m3a03 / (a m3a43 * a m3a32) + 1 / a m3a32) * iteratedDeriv 1 (fun s ↦ y s 3) t := by
  have hs3 := modelM3_elim_step3 htraj hx ha43 t
  have hx1 : a m3a32 * x t 1 = (1 / a m3a43) * iteratedDeriv 2 (fun s ↦ y s 3) t +
      (a m3a03 / a m3a43 + 1) * iteratedDeriv 1 (fun s ↦ y s 3) t := by linarith
  field_simp [ha32, ha43]
  have hx1' : a m3a32 * (a m3a43 * x t 1) =
      iteratedDeriv 2 (fun s ↦ y s 3) t +
        (a m3a03 + a m3a43) * iteratedDeriv 1 (fun s ↦ y s 3) t := by
    have hmul := congrArg (a m3a43 * ·) hx1
    field_simp [ha43] at hmul
    linarith
  nlinarith

/-- Step 4 derivative (`indist-ug.tex:501`): expression for $x_2'(t)$. -/
theorem modelM3_elim_x2_deriv {a : modelM3.Param → ℝ} {x u y : ℝ → Fin 4 → ℝ}
    (htraj : modelM3.IsCompartmentalTrajectory a x u y)
    (hx : ∀ v, ContDiff ℝ 4 (fun t ↦ x t v)) (ha43 : a m3a43 ≠ 0) (ha32 : a m3a32 ≠ 0)
    (t : ℝ) :
    deriv (fun s ↦ x s 1) t =
      (1 / (a m3a43 * a m3a32)) * iteratedDeriv 3 (fun s ↦ y s 3) t +
        (a m3a03 / (a m3a43 * a m3a32) + 1 / a m3a32) * iteratedDeriv 2 (fun s ↦ y s 3) t := by
  have hy3_cd := contDiff_y3_of_traj htraj hx
  have hfn : (fun s ↦ x s 1) = fun s ↦
      (1 / (a m3a43 * a m3a32)) * iteratedDeriv 2 (fun τ ↦ y τ 3) s +
        (a m3a03 / (a m3a43 * a m3a32) + 1 / a m3a32) * iteratedDeriv 1 (fun τ ↦ y τ 3) s :=
    funext fun s ↦ modelM3_elim_x2 htraj hx ha43 ha32 s
  have hd2 := hasDerivAt_iteratedDeriv_of_contDiff4 (m := 2) (by omega) hy3_cd t
  have hd1 := hasDerivAt_iteratedDeriv_of_contDiff4 (m := 1) (by omega) hy3_cd t
  have hd_sum := (hd2.const_mul (1 / (a m3a43 * a m3a32))).add
    (hd1.const_mul (a m3a03 / (a m3a43 * a m3a32) + 1 / a m3a32))
  rw [hfn]
  exact hd_sum.deriv

/-- Repaired Step 5 (`indist-ug.tex:507-510`): substituting $x_2, x_2'$ into \eqref{eq:iofind2}
yields $-\frac{1}{a_{43}} y_4''$ rather than $-\frac{a_{32}}{a_{43}} y_4''$. -/
theorem modelM3_elim_step5_repaired {a : modelM3.Param → ℝ} {x u y : ℝ → Fin 4 → ℝ}
    (htraj : modelM3.IsCompartmentalTrajectory a x u y)
    (hx : ∀ v, ContDiff ℝ 4 (fun t ↦ x t v)) (ha43 : a m3a43 ≠ 0) (ha32 : a m3a32 ≠ 0)
    (t : ℝ) :
    (1 / (a m3a43 * a m3a32)) * iteratedDeriv 3 (fun s ↦ y s 3) t +
        (a m3a03 / (a m3a43 * a m3a32) + 1 / a m3a32) * iteratedDeriv 2 (fun s ↦ y s 3) t =
      a m3a21 * x t 0 - (1 / a m3a43) * iteratedDeriv 2 (fun s ↦ y s 3) t -
        (a m3a03 / a m3a43 + 1) * iteratedDeriv 1 (fun s ↦ y s 3) t := by
  have h1 := ((isCompartmentalTrajectory_modelM3_iff a x u y).mp htraj).2.2.1 t
  rw [← modelM3_elim_x2_deriv htraj hx ha43 ha32 t, h1.deriv,
    modelM3_elim_x2 htraj hx ha43 ha32 t]
  field_simp [ha32, ha43]; ring

/-- Repaired Step 6 (`indist-ug.tex:519`): solving repaired Step 5 for $x_1(t)$ (including
division by $a_{21}$ and the corrected $1 / (a_{43} a_{21})$ coefficient). -/
theorem modelM3_elim_x1_repaired {a : modelM3.Param → ℝ} {x u y : ℝ → Fin 4 → ℝ}
    (htraj : modelM3.IsCompartmentalTrajectory a x u y)
    (hx : ∀ v, ContDiff ℝ 4 (fun t ↦ x t v)) (ha43 : a m3a43 ≠ 0) (ha32 : a m3a32 ≠ 0)
    (ha21 : a m3a21 ≠ 0) (t : ℝ) :
    x t 0 = (1 / (a m3a43 * a m3a32 * a m3a21)) * iteratedDeriv 3 (fun s ↦ y s 3) t +
      (a m3a03 / (a m3a43 * a m3a32 * a m3a21) + 1 / (a m3a32 * a m3a21) +
        1 / (a m3a43 * a m3a21)) * iteratedDeriv 2 (fun s ↦ y s 3) t +
      (a m3a03 / (a m3a43 * a m3a21) + 1 / a m3a21) * iteratedDeriv 1 (fun s ↦ y s 3) t := by
  have hs5 := modelM3_elim_step5_repaired htraj hx ha43 ha32 t
  have hmul : a m3a21 * (a m3a43 * a m3a32 * x t 0) =
      iteratedDeriv 3 (fun s ↦ y s 3) t +
        (a m3a03 + a m3a43 + a m3a32) * iteratedDeriv 2 (fun s ↦ y s 3) t +
        a m3a32 * (a m3a03 + a m3a43) * iteratedDeriv 1 (fun s ↦ y s 3) t := by
    have hs := congrArg (a m3a43 * a m3a32 * ·) hs5
    field_simp [ha43, ha32] at hs
    linarith
  field_simp [ha43, ha32, ha21]
  nlinarith

/-- Repaired Step 6 derivative (`indist-ug.tex:524`): expression for $x_1'(t)$. -/
theorem modelM3_elim_x1_deriv_repaired {a : modelM3.Param → ℝ} {x u y : ℝ → Fin 4 → ℝ}
    (htraj : modelM3.IsCompartmentalTrajectory a x u y)
    (hx : ∀ v, ContDiff ℝ 4 (fun t ↦ x t v)) (ha43 : a m3a43 ≠ 0) (ha32 : a m3a32 ≠ 0)
    (ha21 : a m3a21 ≠ 0) (t : ℝ) :
    deriv (fun s ↦ x s 0) t =
      (1 / (a m3a43 * a m3a32 * a m3a21)) * iteratedDeriv 4 (fun s ↦ y s 3) t +
        (a m3a03 / (a m3a43 * a m3a32 * a m3a21) + 1 / (a m3a32 * a m3a21) +
          1 / (a m3a43 * a m3a21)) * iteratedDeriv 3 (fun s ↦ y s 3) t +
        (a m3a03 / (a m3a43 * a m3a21) + 1 / a m3a21) * iteratedDeriv 2 (fun s ↦ y s 3) t := by
  have hy3_cd := contDiff_y3_of_traj htraj hx
  have hfn : (fun s ↦ x s 0) = fun s ↦
      (1 / (a m3a43 * a m3a32 * a m3a21)) * iteratedDeriv 3 (fun τ ↦ y τ 3) s +
        (a m3a03 / (a m3a43 * a m3a32 * a m3a21) + 1 / (a m3a32 * a m3a21) +
          1 / (a m3a43 * a m3a21)) * iteratedDeriv 2 (fun τ ↦ y τ 3) s +
        (a m3a03 / (a m3a43 * a m3a21) + 1 / a m3a21) * iteratedDeriv 1 (fun τ ↦ y τ 3) s :=
    funext fun s ↦ modelM3_elim_x1_repaired htraj hx ha43 ha32 ha21 s
  have hd3 := hasDerivAt_iteratedDeriv_of_contDiff4 (m := 3) (by omega) hy3_cd t
  have hd2 := hasDerivAt_iteratedDeriv_of_contDiff4 (m := 2) (by omega) hy3_cd t
  have hd1 := hasDerivAt_iteratedDeriv_of_contDiff4 (m := 1) (by omega) hy3_cd t
  have hd_sum := ((hd3.const_mul (1 / (a m3a43 * a m3a32 * a m3a21))).add
    (hd2.const_mul (a m3a03 / (a m3a43 * a m3a32 * a m3a21) + 1 / (a m3a32 * a m3a21) +
      1 / (a m3a43 * a m3a21)))).add
    (hd1.const_mul (a m3a03 / (a m3a43 * a m3a21) + 1 / a m3a21))
  rw [hfn]
  exact hd_sum.deriv

/-- Repaired Step 7 (`indist-ug.tex:532-541`): substituting repaired `x_1, x_1'` into
\eqref{eq:iofind1} and clearing denominators by `a₂₁ a₃₂ a₄₃` recovers the target input-output
equation of $\mathcal{M}_3$ directly by differential elimination. -/
theorem modelM3_elim_io_equation {a : modelM3.Param → ℝ} {x u y : ℝ → Fin 4 → ℝ}
    (htraj : modelM3.IsCompartmentalTrajectory a x u y)
    (hx : ∀ v, ContDiff ℝ 4 (fun t ↦ x t v)) (ha43 : a m3a43 ≠ 0) (ha32 : a m3a32 ≠ 0)
    (ha21 : a m3a21 ≠ 0) (t : ℝ) :
    iteratedDeriv 4 (fun s ↦ y s 3) t +
        (a m3a21 + a m3a32 + a m3a03 + a m3a43) * iteratedDeriv 3 (fun s ↦ y s 3) t +
        (a m3a21 * a m3a32 + a m3a21 * a m3a03 + a m3a21 * a m3a43 +
          a m3a32 * a m3a03 + a m3a32 * a m3a43) * iteratedDeriv 2 (fun s ↦ y s 3) t +
        (a m3a21 * a m3a32 * a m3a43 + a m3a21 * a m3a32 * a m3a03) *
          iteratedDeriv 1 (fun s ↦ y s 3) t =
      (a m3a21 * a m3a32 * a m3a43) * u t 0 := by
  have h0 := ((isCompartmentalTrajectory_modelM3_iff a x u y).mp htraj).2.1 t
  have hs := h0.deriv
  rw [modelM3_elim_x1_deriv_repaired htraj hx ha43 ha32 ha21 t,
    modelM3_elim_x1_repaired htraj hx ha43 ha32 ha21 t] at hs
  have hclr := congrArg (a m3a43 * a m3a32 * a m3a21 * ·) hs
  field_simp [ha43, ha32, ha21] at hclr
  linarith

/-! ### Smooth Positive Trajectory Counterexamples to Intermediate `ex:ioequation` Steps -/

/-- Positive parameter assignment `(a₂₁ = 2, a₃₂ = 2, a₄₃ = 1, a₀₃ = 1)` for `modelM3`. -/
def m3WitnessParam (p : modelM3.Param) : ℝ :=
  match p.1 with
  | .edge 0 1 => 2
  | .edge 1 2 => 2
  | .edge 2 3 => 1
  | .leak 2 => 1
  | _ => 0

lemma m3WitnessParam_def (p : modelM3.Param) :
    m3WitnessParam p = match p.1 with
      | .edge 0 1 => 2
      | .edge 1 2 => 2
      | .edge 2 3 => 1
      | .leak 2 => 1
      | _ => 0 := by
  unfold m3WitnessParam; rfl

@[simp] theorem m3WitnessParam_m3a21 : m3WitnessParam m3a21 = 2 := by
  rw [m3WitnessParam_def, m3a21_coe]; rfl
@[simp] theorem m3WitnessParam_m3a32 : m3WitnessParam m3a32 = 2 := by
  rw [m3WitnessParam_def, m3a32_coe]; rfl
@[simp] theorem m3WitnessParam_m3a43 : m3WitnessParam m3a43 = 1 := by
  rw [m3WitnessParam_def, m3a43_coe]; rfl
@[simp] theorem m3WitnessParam_m3a03 : m3WitnessParam m3a03 = 1 := by
  rw [m3WitnessParam_def, m3a03_coe]; rfl

/-- All parameter rates of `m3WitnessParam` are strictly positive. -/
theorem m3WitnessParam_pos (p : modelM3.Param) : 0 < m3WitnessParam p := by
  have hp : p ∈ ({m3a03, m3a21, m3a32, m3a43} : Finset modelM3.Param) := by
    rw [← univ_param_modelM3]; exact Finset.mem_univ p
  rcases Finset.mem_insert.mp hp with rfl | hp
  · norm_num
  · rcases Finset.mem_insert.mp hp with rfl | hp
    · norm_num
    · rcases Finset.mem_insert.mp hp with rfl | hp
      · norm_num
      · rw [Finset.mem_singleton] at hp; subst hp; norm_num

/-- Polynomial state trajectory `(2t+2, 2t+1, 2t, t²)` solving `modelM3` under `m3WitnessParam`. -/
def m3WitnessX (t : ℝ) : Fin 4 → ℝ
  | 0 => 2 * t + 2
  | 1 => 2 * t + 1
  | 2 => 2 * t
  | 3 => t ^ 2

/-- Input trajectory `(4t+6, 0, 0, 0)` driving `m3WitnessX`. -/
def m3WitnessU (t : ℝ) : Fin 4 → ℝ
  | 0 => 4 * t + 6
  | _ => 0

/-- Output trajectory `(0, 0, 0, t²)` observed at compartment `4` (`Fin 4` index `3`). -/
def m3WitnessY (t : ℝ) : Fin 4 → ℝ
  | 3 => t ^ 2
  | _ => 0

lemma m3WitnessX_def (t : ℝ) :
    m3WitnessX t = ![2 * t + 2, 2 * t + 1, 2 * t, t ^ 2] := by
  ext i; fin_cases i <;> rfl

lemma m3WitnessU_def (t : ℝ) :
    m3WitnessU t = ![4 * t + 6, 0, 0, 0] := by
  ext i; fin_cases i <;> rfl

lemma m3WitnessY_def (t : ℝ) :
    m3WitnessY t = ![0, 0, 0, t ^ 2] := by
  ext i; fin_cases i <;> rfl

/-- `m3WitnessX` is $C^4$ (in fact polynomial) in every coordinate. -/
theorem m3WitnessX_contDiff (v : Fin 4) : ContDiff ℝ 4 (fun t ↦ m3WitnessX t v) := by
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> simp
  rcases hv with rfl | rfl | rfl | rfl
  · exact (contDiff_const.mul contDiff_id).add contDiff_const
  · exact (contDiff_const.mul contDiff_id).add contDiff_const
  · exact contDiff_const.mul contDiff_id
  · exact contDiff_id.pow 2

/-- `m3WitnessU` is $C^4$ (in fact affine) in every coordinate. -/
theorem m3WitnessU_contDiff (v : Fin 4) : ContDiff ℝ 4 (fun t ↦ m3WitnessU t v) := by
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> simp
  rcases hv with rfl | rfl | rfl | rfl
  · exact (contDiff_const.mul contDiff_id).add contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

/-- `(m3WitnessX, m3WitnessU, m3WitnessY)` is a genuine compartmental trajectory of `modelM3` under
`m3WitnessParam`. -/
theorem isCompartmentalTrajectory_m3Witness :
    modelM3.IsCompartmentalTrajectory m3WitnessParam m3WitnessX m3WitnessU m3WitnessY := by
  rw [isCompartmentalTrajectory_modelM3_iff]
  have hx0 : (fun t ↦ m3WitnessX t 0) = fun t ↦ 2 * t + 2 := funext fun _ ↦ rfl
  have hx1 : (fun t ↦ m3WitnessX t 1) = fun t ↦ 2 * t + 1 := funext fun _ ↦ rfl
  have hx2 : (fun t ↦ m3WitnessX t 2) = fun t ↦ 2 * t := funext fun _ ↦ rfl
  have hx3 : (fun t ↦ m3WitnessX t 3) = fun t ↦ t ^ 2 := funext fun _ ↦ rfl
  refine ⟨fun t ↦ ⟨rfl, rfl, rfl, rfl⟩, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [hx0]
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * s + 2) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).add_const 2
    convert hd using 1
    simp [m3WitnessX, m3WitnessU]; ring
  · rw [hx1]
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * s + 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).add_const 1
    convert hd using 1
    simp [m3WitnessX]; ring
  · rw [hx2]
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    convert hd using 1
    simp [m3WitnessX]; ring
  · rw [hx3]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    convert hd using 1
    simp [m3WitnessX]

private lemma m3WitnessY_iteratedDeriv (t : ℝ) :
    iteratedDeriv 1 (fun s ↦ m3WitnessY s 3) t = 2 * t ∧
      iteratedDeriv 2 (fun s ↦ m3WitnessY s 3) t = 2 ∧
      iteratedDeriv 3 (fun s ↦ m3WitnessY s 3) t = 0 ∧
      iteratedDeriv 4 (fun s ↦ m3WitnessY s 3) t = 0 := by
  have hy : (fun s ↦ m3WitnessY s 3) = (· ^ 2) := funext fun _ ↦ rfl
  simp only [hy, iteratedDeriv_pow]
  norm_num [Nat.descFactorial]

/-- Counterexample to `indist-ug.tex:510`: under `m3WitnessParam` (all rates strictly positive) and
smooth trajectory `(m3WitnessX, m3WitnessU, m3WitnessY)` of `modelM3`, the LHS of `L507` equals `2`
at every `t : ℝ`, whereas the printed RHS of `L510` equals `0`. -/
theorem erratum_ex_ioequation_line510 (t : ℝ) :
    (1 / (m3WitnessParam m3a43 * m3WitnessParam m3a32)) *
        iteratedDeriv 3 (fun s ↦ m3WitnessY s 3) t +
      (m3WitnessParam m3a03 / (m3WitnessParam m3a43 * m3WitnessParam m3a32) +
        1 / m3WitnessParam m3a32) * iteratedDeriv 2 (fun s ↦ m3WitnessY s 3) t ≠
      m3WitnessParam m3a21 * m3WitnessX t 0 -
        (m3WitnessParam m3a32 / m3WitnessParam m3a43) * iteratedDeriv 2 (fun s ↦ m3WitnessY s 3) t -
        (m3WitnessParam m3a03 / m3WitnessParam m3a43 + 1) *
          iteratedDeriv 1 (fun s ↦ m3WitnessY s 3) t := by
  obtain ⟨h1, h2, h3, _⟩ := m3WitnessY_iteratedDeriv t
  have hx0 : m3WitnessX t 0 = 2 * t + 2 := rfl
  rw [h1, h2, h3, hx0]
  simp only [m3WitnessParam_m3a21, m3WitnessParam_m3a32, m3WitnessParam_m3a43, m3WitnessParam_m3a03]
  norm_num; linarith

/-- Counterexample to `indist-ug.tex:519`: under `m3WitnessParam` and `m3WitnessX`, the true value
`x₁(t) = 2t + 2` disagrees with the printed RHS `4t + 6` for every `t ≥ 0` (in particular `2 ≠ 6` at
`t = 0`). -/
theorem erratum_ex_ioequation_line519 {t : ℝ} (ht : 0 ≤ t) :
    m3WitnessX t 0 ≠
      (1 / (m3WitnessParam m3a43 * m3WitnessParam m3a32)) *
          iteratedDeriv 3 (fun s ↦ m3WitnessY s 3) t +
        (m3WitnessParam m3a03 / (m3WitnessParam m3a43 * m3WitnessParam m3a32) +
          1 / m3WitnessParam m3a32 + m3WitnessParam m3a32 / m3WitnessParam m3a43) *
          iteratedDeriv 2 (fun s ↦ m3WitnessY s 3) t +
        (m3WitnessParam m3a03 / m3WitnessParam m3a43 + 1) *
          iteratedDeriv 1 (fun s ↦ m3WitnessY s 3) t := by
  obtain ⟨h1, h2, h3, _⟩ := m3WitnessY_iteratedDeriv t
  have hx0 : m3WitnessX t 0 = 2 * t + 2 := rfl
  rw [h1, h2, h3, hx0]
  simp only [m3WitnessParam_m3a32, m3WitnessParam_m3a43, m3WitnessParam_m3a03]
  norm_num; linarith

/-- Counterexample to `indist-ug.tex:524`: under `m3WitnessParam` and `m3WitnessX`, `x₁'(t) = 2`
disagrees with the printed RHS `4` at every `t : ℝ`. -/
theorem erratum_ex_ioequation_line524 (t : ℝ) :
    deriv (fun s ↦ m3WitnessX s 0) t ≠
      (1 / (m3WitnessParam m3a43 * m3WitnessParam m3a32)) *
          iteratedDeriv 4 (fun s ↦ m3WitnessY s 3) t +
        (m3WitnessParam m3a03 / (m3WitnessParam m3a43 * m3WitnessParam m3a32) +
          1 / m3WitnessParam m3a32 + m3WitnessParam m3a32 / m3WitnessParam m3a43) *
          iteratedDeriv 3 (fun s ↦ m3WitnessY s 3) t +
        (m3WitnessParam m3a03 / m3WitnessParam m3a43 + 1) *
          iteratedDeriv 2 (fun s ↦ m3WitnessY s 3) t := by
  obtain ⟨_, h2, h3, h4⟩ := m3WitnessY_iteratedDeriv t
  have hd : deriv (fun s ↦ m3WitnessX s 0) t = 2 := by
    have hx0 : (fun s ↦ m3WitnessX s 0) = fun s : ℝ ↦ 2 * s + 2 := funext fun _ ↦ rfl
    rw [hx0]
    simp
  rw [hd, h2, h3, h4]
  simp only [m3WitnessParam_m3a32, m3WitnessParam_m3a43, m3WitnessParam_m3a03]
  norm_num

/-- Counterexample to `indist-ug.tex:532-533`: under `m3WitnessParam` and
`(m3WitnessX, m3WitnessU, m3WitnessY)`, the printed LHS equals `4` while the printed RHS equals
`-4t - 6` for every `t ≥ 0` (in particular `4 ≠ -6` at `t = 0`). -/
theorem erratum_ex_ioequation_line532 {t : ℝ} (ht : 0 ≤ t) :
    (1 / (m3WitnessParam m3a43 * m3WitnessParam m3a32)) *
          iteratedDeriv 4 (fun s ↦ m3WitnessY s 3) t +
        (m3WitnessParam m3a03 / (m3WitnessParam m3a43 * m3WitnessParam m3a32) +
          1 / m3WitnessParam m3a32 + m3WitnessParam m3a32 / m3WitnessParam m3a43) *
          iteratedDeriv 3 (fun s ↦ m3WitnessY s 3) t +
        (m3WitnessParam m3a03 / m3WitnessParam m3a43 + 1) *
          iteratedDeriv 2 (fun s ↦ m3WitnessY s 3) t ≠
      -m3WitnessParam m3a21 *
        ((1 / (m3WitnessParam m3a43 * m3WitnessParam m3a32)) *
            iteratedDeriv 3 (fun s ↦ m3WitnessY s 3) t +
          (m3WitnessParam m3a03 / (m3WitnessParam m3a43 * m3WitnessParam m3a32) +
            1 / m3WitnessParam m3a32 + m3WitnessParam m3a32 / m3WitnessParam m3a43) *
            iteratedDeriv 2 (fun s ↦ m3WitnessY s 3) t +
          (m3WitnessParam m3a03 / m3WitnessParam m3a43 + 1) *
            iteratedDeriv 1 (fun s ↦ m3WitnessY s 3) t) + m3WitnessU t 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := m3WitnessY_iteratedDeriv t
  have hu0 : m3WitnessU t 0 = 4 * t + 6 := rfl
  rw [h1, h2, h3, h4, hu0]
  simp only [m3WitnessParam_m3a21, m3WitnessParam_m3a32, m3WitnessParam_m3a43, m3WitnessParam_m3a03]
  norm_num; linarith

end EliminationExamples

end LinearCompartmentalModel

end Papers.arxiv_2412_01135
