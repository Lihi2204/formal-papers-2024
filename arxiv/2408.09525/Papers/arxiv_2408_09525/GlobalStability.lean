module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idan Sorin, Michael Tulchinsky, "Infinite
   Bifurcations in Thomas system", arXiv:2408.09525 (v1), https://arxiv.org/abs/2408.09525v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.GlobalLyapunov
public import PaperLib.Analysis.ODE.SpectralInstability
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2408_09525.Basic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global Asymptotic Stability for `b ≥ 1` and Origin Stability Transition at `b = 1`

Formalization of §2.1 (`The case b > 1`, `main.tex:90–112`) and the origin linear-stability loss in
§2.2 (`main.tex:117–118`) of Sorin and Tulchinsky, `arXiv:2408.09525v1`:

1. **Origin spectrum and local stability transition**:
   - For `b > 1`, the origin is the unique global equilibrium on `ℝ³`, with stable-spiral spectrum
     `λ₀ = 1 - b < 0` and `λ₁,₂ = -(b + 1 / 2) ± i √3 / 2`, Hurwitz Jacobian, and local exponential
     stability (`isLocallyExpStable_thomasField_zero`).
   - For `b < 1`, `λ₀ = 1 - b > 0` (while `Re λ₁,₂ = -(b + 1 / 2) < 0` for `b > -1 / 2`), and the
     origin is Lyapunov unstable (`not_isLyapunovStable_thomasField_zero`).
2. **Global quadratic Lyapunov analysis (`main.tex:96–111`)**:
   - Exact analytical proof that `x sin y + y sin z + z sin x ≤ x² + y² + z²` on all of `ℝ³`, with
     equality if and only if `(x, y, z) = (0, 0, 0)` (`cyclic_sin_sum_eq_sum_sq_iff`), replacing
     the numerical surface check in `main.tex:104–106`.
   - Strict orbital dissipation `V̇(u) ≤ 2 (1 - b) V(u)` and `V̇(u) < 0` for all `u ≠ 0` when
     `b ≥ 1`, global forward existence/uniqueness, global asymptotic stability in `Set.univ`
     (`isGloballyAsymptoticallyStableIn_thomasField_zero`), and global Euclidean `L²` exponential
     decay `‖u(t)‖₂ ≤ ‖u(0)‖₂ e^{(1 - b) t}` for `b > 1`.

## Main declarations

- `Papers.arxiv_2408_09525.locallyLipschitzOn_thomasField`
- `Papers.arxiv_2408_09525.thomasField_eq_zero_iff_of_one_le`
- `Papers.arxiv_2408_09525.isHurwitzStable_thomasJacobian_zero`,
  `Papers.arxiv_2408_09525.isLocallyExpStable_thomasField_zero`,
  `Papers.arxiv_2408_09525.not_isLyapunovStable_thomasField_zero`
- `Papers.arxiv_2408_09525.thomasLyapunov`, `Papers.arxiv_2408_09525.thomasLyapunovGrad`,
  `Papers.arxiv_2408_09525.cyclic_sin_sum_le_sum_sq`,
  `Papers.arxiv_2408_09525.cyclic_sin_sum_eq_sum_sq_iff`
- `Papers.arxiv_2408_09525.isGloballyAsymptoticallyStableIn_thomasField_zero`,
  `Papers.arxiv_2408_09525.thomasLyapunov_exp_decay`,
  `Papers.arxiv_2408_09525.euclideanNorm_exp_decay_of_one_lt`

## Source correspondence

- `main.tex` (`arXiv:2408.09525v1`):
  - `§2.1` (`main.tex:92–94`): `thomasField_eq_zero_iff_of_one_le`,
    `isHurwitzStable_thomasJacobian_zero`, `isLocallyExpStable_thomasField_zero`.
  - `§2.1` (`main.tex:96–111`): `thomasLyapunov`, `hasFDerivAt_thomasLyapunov`,
    `cyclic_sin_sum_le_sum_sq`, `cyclic_sin_sum_eq_sum_sq_iff`,
    `thomasLyapunovGrad_apply_thomasField_neg`,
    `isGloballyAsymptoticallyStableIn_thomasField_zero`,
    `thomasLyapunov_exp_decay`, `euclideanNorm_exp_decay_of_one_lt`.
  - `§2.2` (`main.tex:117–118`): `not_isLyapunovStable_thomasField_zero`.

## Formalization Notes

None in this module (the numerical check of `x² + y² + z² = x sin y + y sin z + z sin x` on
`main.tex:104–106` is confirmed analytically on all of `ℝ³` by `cyclic_sin_sum_eq_sum_sq_iff`).
-/

public section

open Bornology Filter Matrix Metric Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2408_09525

/-! ### 1. Local Lipschitz Regularity and Origin Equilibrium Uniqueness -/

/-- `thomasField b` is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_thomasField (b : ℝ) :
    LocallyLipschitzOn Set.univ (thomasField b) := fun u _ ↦ by
  obtain ⟨K, U, hU, hK⟩ :=
    ((contDiff_thomasField b (n := 1)).contDiffAt (x := u)).exists_lipschitzOnWith
  exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hK⟩

/-- For `b ≥ 1`, the origin `0` is the unique equilibrium of `thomasField b` on `Fin 3 → ℝ`
(`main.tex:92`). -/
theorem thomasField_eq_zero_iff_of_one_le {b : ℝ} (hb : 1 ≤ b) (u : Fin 3 → ℝ) :
    thomasField b u = 0 ↔ u = 0 :=
  ⟨eq_zero_of_thomasField_eq_zero_of_one_le hb, fun h ↦ by rw [h, thomasField_zero_vec]⟩

/-! ### 2. Origin Spectrum, Stable Spiral for `b > 1`, and Instability for `b < 1` -/

/-- At the origin (`c = cos 0 = 1`), the real eigenvalue is `λ₀ = 1 - b`, the conjugate pair has
real part `-(b + 1 / 2)` and nonzero imaginary part `± √3 / 2` (`main.tex:94`). -/
theorem origin_eigenvalues_spec (b : ℝ) :
    thomasEig0 b (Real.cos 0) = 1 - b ∧
      (thomasEig1 b (Real.cos 0)).re = -(b + 1 / 2) ∧
      (thomasEig1 b (Real.cos 0)).im = Real.sqrt 3 / 2 ∧
      (thomasEig2 b (Real.cos 0)).re = -(b + 1 / 2) ∧
      (thomasEig2 b (Real.cos 0)).im = -(Real.sqrt 3 / 2) ∧
      (thomasEig1 b (Real.cos 0)).im ≠ 0 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  simp [Real.cos_zero, h3.ne']

/-- For `b > 1`, `thomasJacobian b 0` is Hurwitz stable (`main.tex:94`). -/
theorem isHurwitzStable_thomasJacobian_zero {b : ℝ} (hb : 1 < b) :
    (thomasJacobian b 0).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [← thomasDiag_zero, aeval_charpoly_thomasJacobian_thomasDiag_eq_zero_iff] at hz
  rcases hz with rfl | rfl | rfl <;> simp [Real.cos_zero] <;> linarith

/-- For `b > 1`, the origin `0` is locally exponentially stable for `thomasField b`
(`main.tex:94`). -/
theorem isLocallyExpStable_thomasField_zero {b : ℝ} (hb : 1 < b) :
    ODE.IsLocallyExpStable (thomasField b) 0 :=
  ODE.isLocallyExpStable_of_hasFDerivAt_matrix_isHurwitzStable
    (thomasField_zero_vec b) (hasFDerivAt_thomasField b 0)
    (isHurwitzStable_thomasJacobian_zero hb)

/-- For `b < 1`, the real eigenvalue `λ₀ = 1 - b` at the origin becomes strictly positive (while
`Re λ₁,₂ = -(b + 1 / 2) < 0` for `b > -1 / 2`), and the origin loses Lyapunov stability
(`main.tex:117–118`). -/
theorem not_isLyapunovStable_thomasField_zero {b : ℝ} (hb : b < 1) :
    ¬ ODE.IsLyapunovStable (thomasField b) 0 := by
  refine ODE.not_isLyapunovStable_of_contDiffAt_matrix_mulVec_pos
    (thomasField_zero_vec b) ((contDiff_thomasField b (n := 1)).contDiffAt)
    (hasFDerivAt_thomasField b 0) ⟨1 - b, thomasDiag 1, by linarith, ?_, ?_⟩
  · intro h
    have h0 : (1 : ℝ) = 0 := by simpa using congrFun h 0
    norm_num at h0
  · simpa [Real.cos_zero, thomasEig0_apply] using thomasJacobian_thomasDiag_mulVec_ones b 0

/-! ### 3. Global Quadratic Lyapunov Function and Exponential `L²` Decay (`§2.1`) -/

/-- Quadratic Lyapunov function `V(x, y, z) = (x² + y² + z²) / 2` (`main.tex:97`). -/
noncomputable def thomasLyapunov (u : Fin 3 → ℝ) : ℝ :=
  ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2) / 2

theorem thomasLyapunov_def (u : Fin 3 → ℝ) :
    thomasLyapunov u = ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2) / 2 := by rfl

@[simp, grind =]
theorem thomasLyapunov_apply (u : Fin 3 → ℝ) :
    thomasLyapunov u = ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2) / 2 := by rfl

theorem thomasLyapunov_zero : thomasLyapunov 0 = 0 := by
  simp

theorem thomasLyapunov_nonneg (u : Fin 3 → ℝ) : 0 ≤ thomasLyapunov u := by
  dsimp [thomasLyapunov]; positivity

theorem thomasLyapunov_pos_of_ne_zero {u : Fin 3 → ℝ} (hu : u ≠ 0) : 0 < thomasLyapunov u := by
  by_contra hle
  push Not at hle
  apply hu
  dsimp [thomasLyapunov] at hle
  have h0 : u 0 = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)])
  have h1 : u 1 = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)])
  have h2 : u 2 = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)])
  ext i; fin_cases i <;> assumption

/-- Bridge to the Euclidean `L²` norm on `EuclideanSpace ℝ (Fin 3)`:
`thomasLyapunov u = ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm u‖ ^ 2 / 2`. -/
theorem thomasLyapunov_eq_half_euclideanNorm_sq (u : Fin 3 → ℝ) :
    thomasLyapunov u = ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm u‖ ^ 2 / 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_three, add_assoc]

private lemma abs_sin_lt_abs_of_ne {x : ℝ} (hx : x ≠ 0) : |Real.sin x| < |x| := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · simpa [Real.sin_neg, abs_neg] using Real.abs_sin_lt_abs (ne_of_gt (neg_pos.mpr hneg))
  · exact Real.abs_sin_lt_abs hx

/-- Global cyclic-sine quadratic inequality (`main.tex:102–106`):
`x sin y + y sin z + z sin x ≤ x² + y² + z²` for all `(x, y, z) ∈ ℝ³`. -/
theorem cyclic_sin_sum_le_sum_sq (u : Fin 3 → ℝ) :
    u 0 * Real.sin (u 1) + u 1 * Real.sin (u 2) + u 2 * Real.sin (u 0) ≤
      (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
  have hterm : ∀ a c : ℝ, a * Real.sin c ≤ (a ^ 2 + c ^ 2) / 2 := fun a c ↦ by
    have h1 : a * Real.sin c ≤ |a| * |Real.sin c| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |a| * |Real.sin c| ≤ |a| * |c| :=
      mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg a)
    have h3 : |a| * |c| ≤ (a ^ 2 + c ^ 2) / 2 := by
      nlinarith [sq_nonneg (|a| - |c|), sq_abs a, sq_abs c]
    exact (h1.trans h2).trans h3
  linarith [hterm (u 0) (u 1), hterm (u 1) (u 2), hterm (u 2) (u 0)]

/-- **Analytical uniqueness on the zero-dissipation surface (`main.tex:104–106`)**:
`x sin y + y sin z + z sin x = x² + y² + z²` holds on `ℝ³` iff `(x, y, z) = (0, 0, 0)`. -/
theorem cyclic_sin_sum_eq_sum_sq_iff (u : Fin 3 → ℝ) :
    u 0 * Real.sin (u 1) + u 1 * Real.sin (u 2) + u 2 * Real.sin (u 0) =
      (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 ↔ u = 0 := by
  refine ⟨fun heq ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hm0 : u 0 * Real.sin (u 1) ≤ |u 0| * |Real.sin (u 1)| := by
    rw [← abs_mul]; exact le_abs_self _
  have hm1 : u 1 * Real.sin (u 2) ≤ |u 1| * |Real.sin (u 2)| := by
    rw [← abs_mul]; exact le_abs_self _
  have hm2 : u 2 * Real.sin (u 0) ≤ |u 2| * |Real.sin (u 0)| := by
    rw [← abs_mul]; exact le_abs_self _
  have hs0 : |u 0| * |Real.sin (u 1)| ≤ |u 0| * |u 1| :=
    mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _)
  have hs1 : |u 1| * |Real.sin (u 2)| ≤ |u 1| * |u 2| :=
    mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _)
  have hs2 : |u 2| * |Real.sin (u 0)| ≤ |u 2| * |u 0| :=
    mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _)
  have hsq : ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2) -
      (|u 0| * |u 1| + |u 1| * |u 2| + |u 2| * |u 0|) =
      ((|u 0| - |u 1|) ^ 2 + (|u 1| - |u 2|) ^ 2 + (|u 2| - |u 0|) ^ 2) / 2 := by
    nlinarith [sq_abs (u 0), sq_abs (u 1), sq_abs (u 2)]
  have hdiff0 : (|u 0| - |u 1|) ^ 2 = 0 ∧ (|u 1| - |u 2|) ^ 2 = 0 := by
    constructor <;>
      nlinarith [sq_nonneg (|u 0| - |u 1|), sq_nonneg (|u 1| - |u 2|),
        sq_nonneg (|u 2| - |u 0|)]
  have habs01 : |u 0| = |u 1| := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff0.1)
  have habs12 : |u 1| = |u 2| := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff0.2)
  have hu1_zero : u 1 = 0 := by
    by_contra h1
    have hlt : |Real.sin (u 1)| < |u 1| := abs_sin_lt_abs_of_ne h1
    have hpos0 : 0 < |u 0| := by rw [habs01]; exact abs_pos.mpr h1
    have hstrict : |u 0| * |Real.sin (u 1)| < |u 0| * |u 1| := mul_lt_mul_of_pos_left hlt hpos0
    nlinarith [sq_nonneg (|u 0| - |u 1|), sq_nonneg (|u 1| - |u 2|), sq_nonneg (|u 2| - |u 0|)]
  have hu0_zero : u 0 = 0 := abs_eq_zero.mp (by rw [habs01, hu1_zero, abs_zero])
  have hu2_zero : u 2 = 0 := abs_eq_zero.mp (by rw [← habs12, hu1_zero, abs_zero])
  ext i; fin_cases i <;> assumption

/-- Fréchet derivative functional `dV(u)` of `thomasLyapunov` at `u : Fin 3 → ℝ`. -/
noncomputable def thomasLyapunovGrad (u : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  u 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
    u 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
    u 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2

theorem thomasLyapunovGrad_def (u : Fin 3 → ℝ) :
    thomasLyapunovGrad u =
      u 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
        u 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
        u 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2 := by rfl

@[simp, grind =]
theorem thomasLyapunovGrad_apply (u v : Fin 3 → ℝ) :
    thomasLyapunovGrad u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [thomasLyapunovGrad_def]

/-- `thomasLyapunov` has Fréchet derivative `thomasLyapunovGrad u` at every `u : Fin 3 → ℝ`. -/
theorem hasFDerivAt_thomasLyapunov (u : Fin 3 → ℝ) :
    HasFDerivAt thomasLyapunov (thomasLyapunovGrad u) u := by
  have hsq : ∀ i : Fin 3, HasFDerivAt (fun w : Fin 3 → ℝ ↦ (w i) ^ 2)
      ((2 * u i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) u := fun i ↦ by
    let pi_i : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
    have hp := pi_i.hasFDerivAt (x := u)
    refine ((hp.mul hp).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simp [pi_i, sq])).congr_fderiv ?_
    ext v
    simp [pi_i]
    ring
  have hsum := ((hsq 0).add (hsq 1)).add (hsq 2)
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have hdiv : HasFDerivAt (fun w : Fin 3 → ℝ ↦ ((w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2) * (1 / 2))
      ((1 / 2 : ℝ) • (((2 * u 0) • p0 + (2 * u 1) • p1) + (2 * u 2) • p2)) u := by
    simpa [p0, p1, p2, mul_comm] using hsum.mul_const (1 / 2 : ℝ)
  refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
    simp [div_eq_mul_inv])).congr_fderiv ?_
  ext v
  simp [thomasLyapunovGrad_def, p0, p1, p2]
  ring

/-- Orbital derivative identity (`main.tex:100`):
`V̇(x, y, z) = -b (x² + y² + z²) + x sin y + y sin z + z sin x`. -/
theorem thomasLyapunovGrad_apply_thomasField (b : ℝ) (u : Fin 3 → ℝ) :
    thomasLyapunovGrad u (thomasField b u) =
      -b * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2) +
        (u 0 * Real.sin (u 1) + u 1 * Real.sin (u 2) + u 2 * Real.sin (u 0)) := by
  simp [thomasLyapunovGrad_apply, thomasField_apply]
  ring

/-- Quantitative global dissipation bound: `V̇(u) ≤ 2 * (1 - b) * V(u)` for all `b : ℝ` and
`u : Fin 3 → ℝ`. -/
theorem thomasLyapunovGrad_apply_thomasField_le (b : ℝ) (u : Fin 3 → ℝ) :
    thomasLyapunovGrad u (thomasField b u) ≤ 2 * (1 - b) * thomasLyapunov u := by
  rw [thomasLyapunovGrad_apply_thomasField, thomasLyapunov_def]
  linarith [cyclic_sin_sum_le_sum_sq u]

/-- Strict global dissipation (`main.tex:107–111`): for all `b ≥ 1` and `u ≠ 0`,
`thomasLyapunovGrad u (thomasField b u) < 0`. -/
theorem thomasLyapunovGrad_apply_thomasField_neg {b : ℝ} (hb : 1 ≤ b) {u : Fin 3 → ℝ}
    (hu : u ≠ 0) :
    thomasLyapunovGrad u (thomasField b u) < 0 := by
  rw [thomasLyapunovGrad_apply_thomasField]
  have hpos : 0 < (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
    have := thomasLyapunov_pos_of_ne_zero hu
    dsimp [thomasLyapunov] at this
    linarith
  have hle := cyclic_sin_sum_le_sum_sq u
  have hne : u 0 * Real.sin (u 1) + u 1 * Real.sin (u 2) + u 2 * Real.sin (u 0) ≠
      (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 :=
    fun heq ↦ hu ((cyclic_sin_sum_eq_sum_sq_iff u).mp heq)
  have hlt : u 0 * Real.sin (u 1) + u 1 * Real.sin (u 2) + u 2 * Real.sin (u 0) <
      (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := lt_of_le_of_ne hle hne
  have hmul : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 ≤
      b * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2) := by nlinarith
  linarith

/-- Radial unboundedness (`V(u) → +∞` as `‖u‖ → +∞`) of `thomasLyapunov`. -/
theorem tendsto_thomasLyapunov_cobounded_atTop :
    Tendsto thomasLyapunov (cobounded (Fin 3 → ℝ)) atTop := by
  rw [ODE.tendsto_cobounded_atTop_iff]
  intro M
  refine ⟨max (2 * M) 1, fun u hu ↦ ?_⟩
  have hnorm_sq : ‖u‖ ^ 2 ≤ (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
    have hle_sqrt : ‖u‖ ≤ Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j ↦ ?_
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      fin_cases j <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)])
    have hmul := mul_self_le_mul_self (norm_nonneg u) hle_sqrt
    rwa [← sq, Real.mul_self_sqrt (by positivity)] at hmul
  have h1 : 1 ≤ ‖u‖ := (le_max_right _ _).trans hu
  have h2M : 2 * M ≤ ‖u‖ := (le_max_left _ _).trans hu
  have hsq_ge : 2 * M ≤ ‖u‖ ^ 2 := by nlinarith
  dsimp [thomasLyapunov]
  linarith

/-- **Global existence and uniqueness of forward trajectories (`b ≥ 1`)**: for every initial state
`u₀ : Fin 3 → ℝ`, `thomasField b` admits a unique global forward solution on `[0, ∞)`, along which
`thomasLyapunov` is nonincreasing. -/
theorem existsUnique_globalForwardODESol_thomasField {b : ℝ} (hb : 1 ≤ b) (u₀ : Fin 3 → ℝ) :
    ∃ u : ℝ → Fin 3 → ℝ, ODE.IsGlobalForwardODESol (thomasField b) Set.univ u₀ u ∧
      (∀ t ≥ (0 : ℝ), thomasLyapunov (u t) ≤ thomasLyapunov u₀) ∧
      ∀ v : ℝ → Fin 3 → ℝ, ODE.IsGlobalForwardODESol (thomasField b) Set.univ u₀ v →
        EqOn v u (Ici 0) :=
  ODE.existsUnique_globalForwardODESol_of_strictLyapunov
    (locallyLipschitzOn_thomasField b) (thomasField_zero_vec b)
    tendsto_thomasLyapunov_cobounded_atTop hasFDerivAt_thomasLyapunov
    (fun _ hu ↦ thomasLyapunovGrad_apply_thomasField_neg hb hu) u₀

/-- **Global Asymptotic Stability of the Origin (`§2.1`, `main.tex:95–111`)**: for every `b ≥ 1`,
the origin `0` is globally asymptotically stable in `Set.univ` for `thomasField b`. -/
theorem isGloballyAsymptoticallyStableIn_thomasField_zero {b : ℝ} (hb : 1 ≤ b) :
    ODE.IsGloballyAsymptoticallyStableIn (thomasField b) Set.univ 0 := by
  refine ODE.isGloballyAsymptoticallyStableIn_univ_of_strictLyapunov
    (locallyLipschitzOn_thomasField b) (thomasField_zero_vec b) thomasLyapunov_zero
    (fun _ hu ↦ thomasLyapunov_pos_of_ne_zero hu) tendsto_thomasLyapunov_cobounded_atTop
    hasFDerivAt_thomasLyapunov ?_ (fun _ hu ↦ thomasLyapunovGrad_apply_thomasField_neg hb hu)
  have hcont : Continuous fun u : Fin 3 → ℝ ↦
      -b * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2) +
        (u 0 * Real.sin (u 1) + u 1 * Real.sin (u 2) + u 2 * Real.sin (u 0)) := by fun_prop
  exact hcont.congr fun u ↦ (thomasLyapunovGrad_apply_thomasField b u).symm

/-- **Global exponential decay of `thomasLyapunov`**: along every global forward solution `u` of
`thomasField b` (`b : ℝ`), `V(u(t)) ≤ V(u(0)) * exp (2 * (1 - b) * t)` for all `t ≥ 0`. -/
theorem thomasLyapunov_exp_decay (b : ℝ) {u : ℝ → Fin 3 → ℝ}
    (hu : ODE.IsGlobalForwardODESol (thomasField b) Set.univ (u 0) u) {t : ℝ} (ht : 0 ≤ t) :
    thomasLyapunov (u t) ≤ thomasLyapunov (u 0) * Real.exp (2 * (1 - b) * t) := by
  have hV_cont : Continuous thomasLyapunov :=
    continuous_iff_continuousAt.mpr fun w ↦ (hasFDerivAt_thomasLyapunov w).continuousAt
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (V := fun s ↦ thomasLyapunov (u s))
    (V' := fun s ↦ thomasLyapunovGrad (u s) (thomasField b (u s)))
    (a := 0) (lam := 2 * (b - 1))
    (hV_cont.comp_continuousOn hu.continuousOn)
    (fun s hs ↦ (hasFDerivAt_thomasLyapunov (u s)).comp_hasDerivWithinAt s
      (hu.hasDerivWithinAt_Ici hs))
    (fun s _ ↦ by
      have := thomasLyapunovGrad_apply_thomasField_le b (u s)
      linarith)
    ht
  convert hle using 2
  congr 1
  ring

/-- **Global Euclidean `L²` exponential contraction (`b > 1`)**: along every global forward solution
`u` of `thomasField b`, `‖u(t)‖₂ ≤ ‖u(0)‖₂ * exp ((1 - b) * t)` for all `t ≥ 0` (with strict decay
rate `1 - b < 0`). -/
theorem euclideanNorm_exp_decay_of_one_lt {b : ℝ} (hb : 1 < b) {u : ℝ → Fin 3 → ℝ}
    (hu : ODE.IsGlobalForwardODESol (thomasField b) Set.univ (u 0) u) {t : ℝ} (ht : 0 ≤ t) :
    1 - b < 0 ∧ ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm (u t)‖ ≤
      ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm (u 0)‖ * Real.exp ((1 - b) * t) := by
  refine ⟨by linarith, ?_⟩
  have hdec := thomasLyapunov_exp_decay b hu ht
  rw [thomasLyapunov_eq_half_euclideanNorm_sq, thomasLyapunov_eq_half_euclideanNorm_sq] at hdec
  have hsq : ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm (u t)‖ ^ 2 ≤
      (‖(EuclideanSpace.equiv (Fin 3) ℝ).symm (u 0)‖ * Real.exp ((1 - b) * t)) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have hexp : ((2 : ℕ) : ℝ) * ((1 - b) * t) = 2 * (1 - b) * t := by push_cast; ring
    rw [hexp]
    linarith
  have hrhs_nn : 0 ≤ ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm (u 0)‖ * Real.exp ((1 - b) * t) :=
    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs_nn] at hsqrt

end Papers.arxiv_2408_09525
