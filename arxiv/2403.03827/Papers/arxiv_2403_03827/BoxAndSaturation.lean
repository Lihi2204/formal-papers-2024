module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, "An L-BFGS-B approach for
   linear and nonlinear system identification under $\ell_1$ and group-Lasso regularization",
   arXiv:2403.03827 (v3), https://arxiv.org/abs/2403.03827. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Box-Constraint Splitting and Hard/Soft State Saturation

This module formalizes Sections 3.1 and 3.2 of Alberto Bemporad, "An L-BFGS-B approach for
linear and nonlinear system identification under $\ell_1$ and group-Lasso regularization"
(`arXiv:2403.03827v3`), using only standard Lean axioms:

1. **Box constraints under nonnegative variable splitting (Section 3.1)**:
   For a parameter vector split as $x = y - z$ with $y \ge 0$, $z \ge 0$, and complementarity
   $y_i z_i = 0$, box constraints $x_{\min} \le x \le x_{\max}$ reduce to decoupled bound
   constraints on $y$ and $z$, with variable elimination whenever $x_{\min, i} > 0$ ($z_i = 0$,
   $y_i \ge x_{\min, i}$) or $x_{\max, i} < 0$ ($y_i = 0$, $z_i \ge -x_{\max, i}$).
2. **Hard and soft state saturation for numerical overflow prevention (Section 3.2)**:
   Componentwise hard saturation $\mathrm{sat}(x, x_{\mathrm{sat}}) =
   \min(\max(x, -x_{\mathrm{sat}}), x_{\mathrm{sat}})$, trajectory non-activation along bounded
   rollouts, and smooth soft saturation
   $$\mathrm{sat}_\gamma(x, x_{\mathrm{sat}}) = x_{\mathrm{sat}} + \frac{1}{\gamma}
   \log\frac{1 + e^{-\gamma(x + x_{\mathrm{sat}})}}{1 + e^{-\gamma(x - x_{\mathrm{sat}})}}$$
   with odd symmetry, $C^\infty$ smoothness, strict monotonicity, uniform $(\log 2)/\gamma$
   approximation error bound, and convergence $\mathrm{sat}_\gamma \to \mathrm{sat}$ as
   $\gamma \to +\infty$.

## Source correspondence

In `main.tex` (`arXiv:2403.03827v3`):
- Section 3.1 (`lines 440–458`): `split_nonneg_iff_neg_part_eq_zero`,
  `split_nonpos_iff_pos_part_eq_zero`, `split_mem_Icc_iff_of_nonpos_nonneg`,
  `split_le_iff_of_neg`, `le_split_iff_of_pos`, `split_mem_Icc_iff_of_pos`,
  `split_mem_Icc_iff_of_neg`, `vec_split_mem_Icc_iff`,
  `split_lowerBound_neg_sign_counterexample`.
- Section 3.2 (`lines 459–473`): `hardSat`, `vecHardSat`, `hardSat_of_abs_le`,
  `hardSat_of_le_neg`, `hardSat_of_ge`, `neg_le_hardSat`, `hardSat_le`, `abs_hardSat_le`,
  `hardSat_neg`, `hardSat_zero`, `monotone_hardSat`, `abs_hardSat_sub_hardSat_le`,
  `hardSat_eq_add_max_sub_max`, `vecHardSat_of_abs_le`,
  `stateRollout_vecHardSat_eq_of_abs_le`, `rolledOutOutput_vecHardSat_eq_of_abs_le`,
  `softSat`, `vecSoftSat`, `softSat_eq_sub_log`, `softSat_neg`, `softSat_zero`,
  `contDiff_softSat`, `hasDerivAt_softSat`, `deriv_softSat`, `deriv_softSat_pos`,
  `deriv_softSat_mem_Icc`, `strictMono_softSat`, `abs_softSat_sub_hardSat_le_log_two_div`,
  `tendsto_softSat_atTop_hardSat`.

## Formalization notes

In `main.tex` (Section 3.1, line 448, `arXiv:2403.03827v3`), the
compiled text states that if $x_{\min, i} > 0$, one can constrain $y_i \ge -x_{\min, i}$ and
remove $z_i$. Because $y_i \ge 0$ and $-x_{\min, i} < 0$, the constraint $y_i \ge -x_{\min, i}$ is
vacuous and does not enforce $y_i - z_i \ge x_{\min, i}$; the sharp lower bound is
$y_i \ge x_{\min, i}$ (with $z_i = 0$). Both the counterexample to the literal sign and the sharp
equivalence are proved in `split_lowerBound_neg_sign_counterexample` and `le_split_iff_of_pos`.
-/

public section

open Filter PaperLib Set
open scoped Topology

namespace Papers.arxiv_2403_03827

/-! ### Box constraints on split variables -/

section BoxConstraints

/-- Under a nonnegative split `x = y - z` (`0 ≤ y`, `0 ≤ z`) with complementarity `y * z = 0`,
nonnegativity `0 ≤ y - z` is equivalent to vanishing of the negative part `z = 0`. -/
theorem split_nonneg_iff_neg_part_eq_zero {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyz : y * z = 0) : 0 ≤ y - z ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simpa using hy⟩
  rcases mul_eq_zero.mp hyz with rfl | h
  · linarith
  · exact h

/-- Under a nonnegative split `x = y - z` (`0 ≤ y`, `0 ≤ z`) with complementarity `y * z = 0`,
nonpositivity `y - z ≤ 0` is equivalent to vanishing of the positive part `y = 0`. -/
theorem split_nonpos_iff_pos_part_eq_zero {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyz : y * z = 0) : y - z ≤ 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; linarith⟩
  rcases mul_eq_zero.mp hyz with h | rfl
  · exact h
  · linarith

/-- Under `0 ≤ y`, `0 ≤ z`, and `y * z = 0`, a box constraint `xMin ≤ y - z ≤ xMax` containing `0`
(`xMin ≤ 0` and `0 ≤ xMax`) is equivalent to the decoupled upper bounds `y ≤ xMax ∧ z ≤ -xMin`. -/
theorem split_mem_Icc_iff_of_nonpos_nonneg {y z xMin xMax : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyz : y * z = 0) (hMin : xMin ≤ 0) (hMax : 0 ≤ xMax) :
    (xMin ≤ y - z ∧ y - z ≤ xMax) ↔ (y ≤ xMax ∧ z ≤ -xMin) := by
  rcases mul_eq_zero.mp hyz with rfl | rfl
  · constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Under `0 ≤ y`, `0 ≤ z`, and `y * z = 0`, a strictly negative upper bound `y - z ≤ xMax`
with `xMax < 0` forces `y = 0` and `-xMax ≤ z`, eliminating the positive part `y`. -/
theorem split_le_iff_of_neg {y z xMax : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyz : y * z = 0) (hMax : xMax < 0) :
    y - z ≤ xMax ↔ y = 0 ∧ -xMax ≤ z := by
  refine ⟨fun h ↦ ?_, fun ⟨hy0, hzMax⟩ ↦ by linarith⟩
  rcases mul_eq_zero.mp hyz with rfl | rfl
  · exact ⟨rfl, by linarith⟩
  · linarith

/-- Under `0 ≤ y`, `0 ≤ z`, and `y * z = 0`, a strictly positive lower bound `xMin ≤ y - z`
with `0 < xMin` forces `z = 0` and `xMin ≤ y`, eliminating the negative part `z`
(sharp lower bound for Section 3.1, `main.tex:448`). -/
theorem le_split_iff_of_pos {y z xMin : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyz : y * z = 0) (hMin : 0 < xMin) :
    xMin ≤ y - z ↔ z = 0 ∧ xMin ≤ y := by
  refine ⟨fun h ↦ ?_, fun ⟨hz0, hyMin⟩ ↦ by linarith⟩
  rcases mul_eq_zero.mp hyz with rfl | rfl
  · linarith
  · exact ⟨rfl, by linarith⟩

/-- Counterexample to the literal lower-bound sign in Section 3.1 (`main.tex:448`) for a
strictly positive lower bound `0 < xMin`, which constrains `y ≥ -xMin` with `z = 0`: with
`xMin = 1`, `y = 0`, and `z = 0`, we have `0 < xMin`, `0 ≤ y`, `0 ≤ z`, `y * z = 0`, `z = 0`,
and `-xMin ≤ y`, yet `¬ (xMin ≤ y - z)`. The sharp equivalence is `le_split_iff_of_pos`
(`z = 0 ∧ xMin ≤ y`). -/
theorem split_lowerBound_neg_sign_counterexample :
    ∃ xMin y z : ℝ, 0 < xMin ∧ 0 ≤ y ∧ 0 ≤ z ∧ y * z = 0 ∧
      z = 0 ∧ -xMin ≤ y ∧ ¬ (xMin ≤ y - z) :=
  ⟨1, 0, 0, by norm_num⟩

/-- Under `0 ≤ y`, `0 ≤ z`, and `y * z = 0`, a strictly positive box `0 < xMin ≤ xMax` reduces
`xMin ≤ y - z ≤ xMax` to `z = 0 ∧ xMin ≤ y ∧ y ≤ xMax`. -/
theorem split_mem_Icc_iff_of_pos {y z xMin xMax : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyz : y * z = 0) (hMin : 0 < xMin) :
    (xMin ≤ y - z ∧ y - z ≤ xMax) ↔ (z = 0 ∧ xMin ≤ y ∧ y ≤ xMax) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hz0, h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  obtain ⟨hz0, hyMin⟩ := (le_split_iff_of_pos hy hz hyz hMin).mp h1
  exact ⟨hz0, hyMin, by linarith⟩

/-- Under `0 ≤ y`, `0 ≤ z`, and `y * z = 0`, a strictly negative box `xMin ≤ xMax < 0` reduces
`xMin ≤ y - z ≤ xMax` to `y = 0 ∧ -xMax ≤ z ∧ z ≤ -xMin`. -/
theorem split_mem_Icc_iff_of_neg {y z xMin xMax : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyz : y * z = 0) (hMax : xMax < 0) :
    (xMin ≤ y - z ∧ y - z ≤ xMax) ↔ (y = 0 ∧ -xMax ≤ z ∧ z ≤ -xMin) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hy0, h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  obtain ⟨hy0, hzMax⟩ := (split_le_iff_of_neg hy hz hyz hMax).mp h2
  exact ⟨hy0, hzMax, by linarith⟩

/-- Componentwise box-constraint reduction for vector split variables `x = y - z` on `Fin n → ℝ`
when `xMin i ≤ 0 ≤ xMax i`, `0 ≤ y i`, `0 ≤ z i`, and `y i * z i = 0`. -/
theorem vec_split_mem_Icc_iff {n : ℕ} {y z xMin xMax : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i) (hyz : ∀ i, y i * z i = 0)
    (hMin : ∀ i, xMin i ≤ 0) (hMax : ∀ i, 0 ≤ xMax i) :
    (∀ i, xMin i ≤ y i - z i ∧ y i - z i ≤ xMax i) ↔
      (∀ i, y i ≤ xMax i ∧ z i ≤ -xMin i) :=
  forall_congr' fun i ↦
    split_mem_Icc_iff_of_nonpos_nonneg (hy i) (hz i) (hyz i) (hMin i) (hMax i)

end BoxConstraints

/-! ### Hard and soft state saturation -/

section HardSaturation

/-- Scalar symmetric hard-saturation function
`hardSat x xSat = min (max x (-xSat)) xSat`. -/
def hardSat (x xSat : ℝ) : ℝ :=
  min (max x (-xSat)) xSat

/-- Definitional unfolding of `hardSat`. -/
theorem hardSat_def (x xSat : ℝ) :
    hardSat x xSat = min (max x (-xSat)) xSat := by rfl

/-- Componentwise vector hard-saturation function on `Fin n → ℝ`. -/
def vecHardSat {n : ℕ} (x xSat : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ hardSat (x i) (xSat i)

/-- Definitional unfolding of `vecHardSat`. -/
theorem vecHardSat_def {n : ℕ} (x xSat : Fin n → ℝ) :
    vecHardSat x xSat = fun i ↦ hardSat (x i) (xSat i) := by rfl

/-- Componentwise evaluation of `vecHardSat`. -/
@[simp, grind =]
lemma vecHardSat_apply {n : ℕ} (x xSat : Fin n → ℝ) (i : Fin n) :
    vecHardSat x xSat i = hardSat (x i) (xSat i) := by rfl

/-- Hard saturation acts as the identity whenever `|x| ≤ xSat`. -/
theorem hardSat_of_abs_le {x xSat : ℝ} (hx : |x| ≤ xSat) :
    hardSat x xSat = x := by
  rcases abs_le.mp hx with ⟨hlo, hhi⟩
  rw [hardSat_def, max_eq_left hlo, min_eq_left hhi]

/-- Hard saturation clips to `-xSat` when `x ≤ -xSat` and `0 ≤ xSat`. -/
theorem hardSat_of_le_neg {x xSat : ℝ} (hSat : 0 ≤ xSat) (hx : x ≤ -xSat) :
    hardSat x xSat = -xSat := by
  rw [hardSat_def, max_eq_right hx, min_eq_left (by linarith)]

/-- Hard saturation clips to `xSat` when `xSat ≤ x` and `0 ≤ xSat`. -/
theorem hardSat_of_ge {x xSat : ℝ} (hSat : 0 ≤ xSat) (hx : xSat ≤ x) :
    hardSat x xSat = xSat := by
  rw [hardSat_def, max_eq_left (by linarith), min_eq_right hx]

/-- Lower bound `-xSat ≤ hardSat x xSat` when `0 ≤ xSat`. -/
theorem neg_le_hardSat {x xSat : ℝ} (hSat : 0 ≤ xSat) :
    -xSat ≤ hardSat x xSat := by
  rw [hardSat_def]
  exact le_min (le_max_right x (-xSat)) (by linarith)

/-- Upper bound `hardSat x xSat ≤ xSat`. -/
theorem hardSat_le (x xSat : ℝ) :
    hardSat x xSat ≤ xSat := by
  rw [hardSat_def]
  exact min_le_right (max x (-xSat)) xSat

/-- Absolute-value bound `|hardSat x xSat| ≤ xSat` when `0 ≤ xSat`. -/
theorem abs_hardSat_le {x xSat : ℝ} (hSat : 0 ≤ xSat) :
    |hardSat x xSat| ≤ xSat :=
  abs_le.mpr ⟨neg_le_hardSat hSat, hardSat_le x xSat⟩

/-- Odd symmetry of hard saturation: `hardSat (-x) xSat = -hardSat x xSat` for `0 ≤ xSat`. -/
theorem hardSat_neg {x xSat : ℝ} (hSat : 0 ≤ xSat) :
    hardSat (-x) xSat = -hardSat x xSat := by
  rcases lt_trichotomy x (-xSat) with hlt | rfl | hgt
  · rw [hardSat_of_le_neg hSat hlt.le, hardSat_of_ge hSat (by linarith), neg_neg]
  · rw [neg_neg, hardSat_of_ge hSat le_rfl, hardSat_of_le_neg hSat le_rfl, neg_neg]
  · rcases le_or_gt x xSat with hle | hgt2
    · rw [hardSat_of_abs_le (abs_le.mpr ⟨hgt.le, hle⟩),
        hardSat_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)]
    · rw [hardSat_of_ge hSat hgt2.le, hardSat_of_le_neg hSat (by linarith)]

/-- At `x = 0`, `hardSat 0 xSat = 0` whenever `0 ≤ xSat`. -/
theorem hardSat_zero {xSat : ℝ} (hSat : 0 ≤ xSat) :
    hardSat 0 xSat = 0 :=
  hardSat_of_abs_le (by simpa using hSat)

/-- Monotonicity of `x ↦ hardSat x xSat` for any threshold `xSat`. -/
theorem monotone_hardSat (xSat : ℝ) :
    Monotone (fun x ↦ hardSat x xSat) := by
  intro x y hxy
  dsimp only
  rw [hardSat_def, hardSat_def]
  exact min_le_min_right xSat (max_le_max_right (-xSat) hxy)

/-- Non-expansiveness (`1`-Lipschitz continuity) of `x ↦ hardSat x xSat`. -/
theorem abs_hardSat_sub_hardSat_le (x y xSat : ℝ) :
    |hardSat x xSat - hardSat y xSat| ≤ |x - y| := by
  rw [hardSat_def, hardSat_def]
  have h1 := (abs_min_sub_min_le_max (max x (-xSat)) xSat (max y (-xSat)) xSat).trans_eq
    (by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)])
  have h2 := (abs_max_sub_max_le_max x (-xSat) y (-xSat)).trans_eq
    (by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)])
  exact h1.trans h2

/-- Decomposition of `hardSat x xSat` as a combination of `max · 0` terms when `0 ≤ xSat`:
`hardSat x xSat = xSat + max (-(x + xSat)) 0 - max (-(x - xSat)) 0`. -/
theorem hardSat_eq_add_max_sub_max {x xSat : ℝ} (hSat : 0 ≤ xSat) :
    hardSat x xSat = xSat + max (-(x + xSat)) 0 - max (-(x - xSat)) 0 := by
  rcases le_total x (-xSat) with h1 | h1
  · rw [hardSat_of_le_neg hSat h1, max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rcases le_total x xSat with h2 | h2
    · rw [hardSat_of_abs_le (abs_le.mpr ⟨h1, h2⟩), max_eq_right (by linarith),
        max_eq_left (by linarith)]; ring
    · rw [hardSat_of_ge hSat h2, max_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-- Vector hard saturation acts as the identity when every component satisfies
`|x i| ≤ xSat i`. -/
theorem vecHardSat_of_abs_le {n : ℕ} {x xSat : Fin n → ℝ} (hx : ∀ i, |x i| ≤ xSat i) :
    vecHardSat x xSat = x :=
  funext fun i ↦ hardSat_of_abs_le (hx i)

/-- **Trajectory non-activation of hard state saturation**: if the unsaturated state rollout of
`f` from `x₀` under input `u` stays within the componentwise saturation bounds `xSat` up to step
`T`, then saturating the state transition at every step produces the exact same state trajectory
on `0 ≤ k ≤ T`. -/
theorem stateRollout_vecHardSat_eq_of_abs_le {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (x₀ xSat : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (T : ℕ)
    (hb : ∀ k ≤ T, ∀ i, |Dynamics.stateRollout (fun _ x v ↦ f x v) x₀ u k i| ≤ xSat i)
    {k : ℕ} (hk : k ≤ T) :
    Dynamics.stateRollout (fun _ x v ↦ vecHardSat (f x v) xSat) x₀ u k =
      Dynamics.stateRollout (fun _ x v ↦ f x v) x₀ u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Dynamics.stateRollout_succ, Dynamics.stateRollout_succ, ih (Nat.le_of_succ_le hk)]
    exact vecHardSat_of_abs_le (hb (k + 1) hk)

/-- **Output rollout non-activation of hard state saturation**: when the unsaturated state rollout
stays within `xSat` up to horizon `T`, the rolled-out output under saturated state transitions
coincides with the unsaturated rolled-out output for all `k ≤ T`. -/
theorem rolledOutOutput_vecHardSat_eq_of_abs_le {n m p : ℕ}
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin p → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (x₀ xSat : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (T : ℕ)
    (hb : ∀ k ≤ T, ∀ i, |Dynamics.stateRollout (fun _ x v ↦ f x v) x₀ u k i| ≤ xSat i)
    {k : ℕ} (hk : k ≤ T) :
    Dynamics.rolledOutOutput (fun _ ↦ g) (fun _ x v ↦ vecHardSat (f x v) xSat) x₀ u k =
      Dynamics.rolledOutOutput (fun _ ↦ g) (fun _ x v ↦ f x v) x₀ u k := by
  simp only [Dynamics.rolledOutOutput_apply,
    stateRollout_vecHardSat_eq_of_abs_le f x₀ xSat u T hb hk]

end HardSaturation

section SoftSaturation

/-- Smooth soft-saturation function with sharpness parameter `γ`:
`softSat γ x xSat = xSat + (1 / γ) * log ((1 + exp (-γ * (x + xSat))) /
(1 + exp (-γ * (x - xSat))))`. -/
noncomputable def softSat (γ x xSat : ℝ) : ℝ :=
  xSat + (1 / γ) * Real.log
    ((1 + Real.exp (-γ * (x + xSat))) / (1 + Real.exp (-γ * (x - xSat))))

/-- Definitional unfolding of `softSat`. -/
theorem softSat_def (γ x xSat : ℝ) :
    softSat γ x xSat = xSat + (1 / γ) * Real.log
      ((1 + Real.exp (-γ * (x + xSat))) / (1 + Real.exp (-γ * (x - xSat)))) := by rfl

/-- Componentwise vector soft-saturation function on `Fin n → ℝ`. -/
noncomputable def vecSoftSat {n : ℕ} (γ : ℝ) (x xSat : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ softSat γ (x i) (xSat i)

/-- Definitional unfolding of `vecSoftSat`. -/
theorem vecSoftSat_def {n : ℕ} (γ : ℝ) (x xSat : Fin n → ℝ) :
    vecSoftSat γ x xSat = fun i ↦ softSat γ (x i) (xSat i) := by rfl

/-- Componentwise evaluation of `vecSoftSat`. -/
@[simp, grind =]
lemma vecSoftSat_apply {n : ℕ} (γ : ℝ) (x xSat : Fin n → ℝ) (i : Fin n) :
    vecSoftSat γ x xSat i = softSat γ (x i) (xSat i) := by rfl

/-- Logarithmic difference expansion of `softSat γ x xSat`. -/
theorem softSat_eq_sub_log (γ x xSat : ℝ) :
    softSat γ x xSat = xSat + (1 / γ) *
      (Real.log (1 + Real.exp (-γ * (x + xSat))) -
        Real.log (1 + Real.exp (-γ * (x - xSat)))) := by
  rw [softSat_def, Real.log_div (by positivity) (by positivity)]

private lemma log_one_add_exp_neg (u : ℝ) :
    Real.log (1 + Real.exp (-u)) = -u + Real.log (1 + Real.exp u) := by
  have hfac : 1 + Real.exp (-u) = Real.exp (-u) * (1 + Real.exp u) := by
    rw [mul_add, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring
  rw [hfac, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]

/-- Odd symmetry of soft saturation: `softSat γ (-x) xSat = -softSat γ x xSat` for `γ ≠ 0`. -/
theorem softSat_neg {γ : ℝ} (hγ : γ ≠ 0) (x xSat : ℝ) :
    softSat γ (-x) xSat = -softSat γ x xSat := by
  rw [softSat_eq_sub_log, softSat_eq_sub_log]
  have h1 : -γ * (-x + xSat) = -(-γ * (x - xSat)) := by ring
  have h2 : -γ * (-x - xSat) = -(-γ * (x + xSat)) := by ring
  rw [h1, h2, log_one_add_exp_neg (-γ * (x - xSat)), log_one_add_exp_neg (-γ * (x + xSat))]
  field_simp [hγ]
  ring

/-- At `x = 0`, `softSat γ 0 xSat = 0` for `γ ≠ 0`. -/
@[simp, grind =]
theorem softSat_zero {γ : ℝ} (hγ : γ ≠ 0) (xSat : ℝ) :
    softSat γ 0 xSat = 0 := by
  have h := softSat_neg hγ 0 xSat
  rw [neg_zero] at h
  linarith

/-- Smoothness (`C^\infty`) of `x ↦ softSat γ x xSat` on `ℝ`. -/
theorem contDiff_softSat (γ xSat : ℝ) :
    ContDiff ℝ ⊤ (fun x ↦ softSat γ x xSat) := by
  rw [show (fun x ↦ softSat γ x xSat) = fun x ↦ xSat + (1 / γ) *
      (Real.log (1 + Real.exp (-γ * (x + xSat))) -
        Real.log (1 + Real.exp (-γ * (x - xSat)))) from
    funext fun x ↦ softSat_eq_sub_log γ x xSat]
  have h1 : ContDiff ℝ ⊤ (fun x : ℝ ↦ 1 + Real.exp (-γ * (x + xSat))) :=
    contDiff_const.add (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_id.add contDiff_const)))
  have h2 : ContDiff ℝ ⊤ (fun x : ℝ ↦ 1 + Real.exp (-γ * (x - xSat))) :=
    contDiff_const.add (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  exact contDiff_const.add (contDiff_const.mul
    ((h1.log fun _ ↦ by positivity).sub (h2.log fun _ ↦ by positivity)))

/-- Exact pointwise derivative of `x ↦ softSat γ x xSat` for `γ ≠ 0`:
`(1 / (1 + exp (-γ * (x + xSat)))) - (1 / (1 + exp (-γ * (x - xSat))))`. -/
theorem hasDerivAt_softSat {γ : ℝ} (hγ : γ ≠ 0) (x xSat : ℝ) :
    HasDerivAt (fun t ↦ softSat γ t xSat)
      (1 / (1 + Real.exp (-γ * (x + xSat))) - 1 / (1 + Real.exp (-γ * (x - xSat)))) x := by
  rw [show (fun t ↦ softSat γ t xSat) = fun t ↦ xSat + (1 / γ) *
      (Real.log (1 + Real.exp (-γ * (t + xSat))) -
        Real.log (1 + Real.exp (-γ * (t - xSat)))) from
    funext fun t ↦ softSat_eq_sub_log γ t xSat]
  have hlin1 : HasDerivAt (fun t : ℝ ↦ -γ * (t + xSat)) (-γ) x := by
    have h := ((hasDerivAt_id' x).add_const xSat).const_mul (-γ)
    change HasDerivAt (fun t : ℝ ↦ -γ * (t + xSat)) _ x at h
    exact h.congr_deriv (by ring)
  have hlin2 : HasDerivAt (fun t : ℝ ↦ -γ * (t - xSat)) (-γ) x := by
    have h := ((hasDerivAt_id' x).sub_const xSat).const_mul (-γ)
    change HasDerivAt (fun t : ℝ ↦ -γ * (t - xSat)) _ x at h
    exact h.congr_deriv (by ring)
  have hlog1 := (hlin1.exp.const_add 1).log (by positivity)
  have hlog2 := (hlin2.exp.const_add 1).log (by positivity)
  have hall := ((hlog1.sub hlog2).const_mul (1 / γ)).const_add xSat
  change HasDerivAt (fun t ↦ xSat + (1 / γ) *
    (Real.log (1 + Real.exp (-γ * (t + xSat))) -
      Real.log (1 + Real.exp (-γ * (t - xSat))))) _ x at hall
  refine hall.congr_deriv ?_
  have hd1 : 1 + Real.exp (-γ * (x + xSat)) ≠ 0 := by positivity
  have hd2 : 1 + Real.exp (-γ * (x - xSat)) ≠ 0 := by positivity
  field_simp [hγ, hd1, hd2]
  ring

/-- Evaluation of `deriv (fun t ↦ softSat γ t xSat) x` for `γ ≠ 0`. -/
theorem deriv_softSat {γ : ℝ} (hγ : γ ≠ 0) (x xSat : ℝ) :
    deriv (fun t ↦ softSat γ t xSat) x =
      1 / (1 + Real.exp (-γ * (x + xSat))) - 1 / (1 + Real.exp (-γ * (x - xSat))) :=
  (hasDerivAt_softSat hγ x xSat).deriv

/-- For `0 < γ` and `0 < xSat`, the derivative of `softSat γ · xSat` is strictly positive
everywhere on `ℝ`. -/
theorem deriv_softSat_pos {γ xSat : ℝ} (hγ : 0 < γ) (hSat : 0 < xSat) (x : ℝ) :
    0 < deriv (fun t ↦ softSat γ t xSat) x := by
  rw [deriv_softSat hγ.ne']
  have hexp : Real.exp (-γ * (x + xSat)) < Real.exp (-γ * (x - xSat)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))

/-- For `0 < γ` and `0 ≤ xSat`, the derivative of `softSat γ · xSat` lies in `[0, 1]`. -/
theorem deriv_softSat_mem_Icc {γ xSat : ℝ} (hγ : 0 < γ) (hSat : 0 ≤ xSat) (x : ℝ) :
    deriv (fun t ↦ softSat γ t xSat) x ∈ Icc (0 : ℝ) 1 := by
  rw [deriv_softSat hγ.ne']
  have hexp : Real.exp (-γ * (x + xSat)) ≤ Real.exp (-γ * (x - xSat)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hle : 1 / (1 + Real.exp (-γ * (x - xSat))) ≤ 1 / (1 + Real.exp (-γ * (x + xSat))) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hhi : 1 / (1 + Real.exp (-γ * (x + xSat))) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Real.exp_pos (-γ * (x + xSat))]) (by positivity)
  have hlo : 0 < 1 / (1 + Real.exp (-γ * (x - xSat))) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Strict monotonicity of `x ↦ softSat γ x xSat` for `0 < γ` and `0 < xSat`. -/
theorem strictMono_softSat {γ xSat : ℝ} (hγ : 0 < γ) (hSat : 0 < xSat) :
    StrictMono (fun x ↦ softSat γ x xSat) :=
  strictMono_of_deriv_pos (deriv_softSat_pos hγ hSat)

private lemma log_one_add_exp_neg_sub_max_mem_Icc {γ : ℝ} (hγ : 0 < γ) (u : ℝ) :
    (1 / γ) * Real.log (1 + Real.exp (-γ * u)) - max (-u) 0 ∈ Icc 0 (Real.log 2 / γ) := by
  rcases le_or_gt 0 u with hu | hu
  · rw [max_eq_right (neg_nonpos.mpr hu), sub_zero, one_div_mul_eq_div]
    have hexp : Real.exp (-γ * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) hu)
    refine ⟨div_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-γ * u)])) hγ.le,
      div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) hγ.le⟩
  · rw [max_eq_left (neg_nonneg.mpr hu.le), sub_neg_eq_add,
      show -γ * u = -(γ * u) by ring, log_one_add_exp_neg (γ * u)]
    have halg : (1 / γ) * (-(γ * u) + Real.log (1 + Real.exp (γ * u))) + u =
        Real.log (1 + Real.exp (γ * u)) / γ := by
      field_simp [hγ.ne']
      ring
    rw [halg]
    have hexp : Real.exp (γ * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hγ.le hu.le)
    refine ⟨div_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (γ * u)])) hγ.le,
      div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) hγ.le⟩

/-- **Uniform approximation error bound for soft saturation**: for all `0 < γ`, `0 ≤ xSat`, and
`x : ℝ`, `|softSat γ x xSat - hardSat x xSat| ≤ Real.log 2 / γ`. -/
theorem abs_softSat_sub_hardSat_le_log_two_div {γ xSat : ℝ} (hγ : 0 < γ) (hSat : 0 ≤ xSat)
    (x : ℝ) :
    |softSat γ x xSat - hardSat x xSat| ≤ Real.log 2 / γ := by
  obtain ⟨h1_lo, h1_hi⟩ := log_one_add_exp_neg_sub_max_mem_Icc hγ (x + xSat)
  obtain ⟨h2_lo, h2_hi⟩ := log_one_add_exp_neg_sub_max_mem_Icc hγ (x - xSat)
  rw [softSat_eq_sub_log, hardSat_eq_add_max_sub_max hSat]
  have hdiff : xSat + (1 / γ) * (Real.log (1 + Real.exp (-γ * (x + xSat))) -
        Real.log (1 + Real.exp (-γ * (x - xSat)))) -
      (xSat + max (-(x + xSat)) 0 - max (-(x - xSat)) 0) =
      ((1 / γ) * Real.log (1 + Real.exp (-γ * (x + xSat))) - max (-(x + xSat)) 0) -
      ((1 / γ) * Real.log (1 + Real.exp (-γ * (x - xSat))) - max (-(x - xSat)) 0) := by ring
  rw [hdiff]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Convergence of soft saturation to hard saturation as `γ → +∞`**: for `0 ≤ xSat` and any
`x : ℝ`, `softSat γ x xSat → hardSat x xSat` along `Filter.atTop`. -/
theorem tendsto_softSat_atTop_hardSat {xSat : ℝ} (hSat : 0 ≤ xSat) (x : ℝ) :
    Tendsto (fun γ ↦ softSat γ x xSat) atTop (𝓝 (hardSat x xSat)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun γ : ℝ ↦ Real.log 2 / γ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  simpa [Real.norm_eq_abs] using abs_softSat_sub_hardSat_le_log_two_div hγ hSat x

end SoftSaturation

end Papers.arxiv_2403_03827
