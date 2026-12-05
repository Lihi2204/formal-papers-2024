module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Shiozaki, "A discrete formulation for
   three-dimensional winding number", arXiv:2403.05291 (v3), https://arxiv.org/abs/2403.05291,
   DOI: https://doi.org/10.21468/SciPostPhysCore.9.2.026. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Branch-Cut Logarithm and $\theta$-Gap Condition

Formalization of the $\theta$-gap condition for complex matrices, the branch-cut argument
$\arg_\theta z \in [\theta, \theta + 2\pi)$ and logarithm
$\log_\theta z = \log |z| + i \arg_\theta z$, holomorphicity away from the branch-cut ray
$\{r e^{i\theta} : r \ge 0\}$, the difference formula for $\log_{\theta_1} z - \log_{\theta_2} z$,
and the diagonal spectral indicator projector $P_{\theta_1, \theta_2}$.

All results are proven under standard Lean axioms inside `namespace Papers.arxiv_2403_05291`.
-/

public section

namespace Papers.arxiv_2403_05291

open Complex Matrix

/-! ### The $\theta$-Gap Condition for Matrices -/

/-- A complex $N \times N$ matrix $g$ exhibits a $\theta$-gap if $e^{i\theta}$ is not in its
spectrum. -/
def HasThetaGap {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (θ : ℝ) : Prop :=
  Complex.exp (Complex.I * θ) ∉ spectrum ℂ g

/-- Definitional unfolding of `HasThetaGap`. -/
theorem hasThetaGap_def {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (θ : ℝ) :
    HasThetaGap g θ ↔ Complex.exp (Complex.I * θ) ∉ spectrum ℂ g := Iff.rfl

/-- `HasThetaGap g θ` holds iff $e^{i\theta} I - g$ is invertible. -/
theorem hasThetaGap_iff_isUnit_sub {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (θ : ℝ) :
    HasThetaGap g θ ↔
      IsUnit (Complex.exp (Complex.I * θ) • (1 : Matrix (Fin N) (Fin N) ℂ) - g) := by
  rw [hasThetaGap_def, spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one]

/-- `HasThetaGap g θ` holds iff $g - e^{i\theta} I$ is invertible. -/
theorem hasThetaGap_iff_isUnit {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (θ : ℝ) :
    HasThetaGap g θ ↔
      IsUnit (g - Complex.exp (Complex.I * θ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  rw [hasThetaGap_iff_isUnit_sub]
  exact ⟨fun h ↦ by simpa [neg_sub] using h.neg, fun h ↦ by simpa [neg_sub] using h.neg⟩

/-- `HasThetaGap g θ` holds iff $\det(g - e^{i\theta} I) \neq 0$. -/
theorem hasThetaGap_iff_det_ne_zero {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (θ : ℝ) :
    HasThetaGap g θ ↔
      (g - Complex.exp (Complex.I * θ) • (1 : Matrix (Fin N) (Fin N) ℂ)).det ≠ 0 := by
  rw [hasThetaGap_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- `HasThetaGap g θ` holds iff $e^{i\theta}$ is not a root of $g$'s characteristic polynomial. -/
theorem hasThetaGap_iff_not_isRoot_charpoly {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (θ : ℝ) :
    HasThetaGap g θ ↔ ¬ g.charpoly.IsRoot (Complex.exp (Complex.I * θ)) := by
  rw [hasThetaGap_def, Matrix.mem_spectrum_iff_isRoot_charpoly]

/-- The $\theta$-gap condition is $2\pi$-periodic in $\theta$. -/
theorem hasThetaGap_add_two_pi {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (θ : ℝ) :
    HasThetaGap g (θ + 2 * Real.pi) ↔ HasThetaGap g θ := by
  have hexp : Complex.exp (Complex.I * ↑(θ + 2 * Real.pi)) = Complex.exp (Complex.I * θ) := by
    push_cast
    rw [mul_add, Complex.exp_add, mul_comm Complex.I (2 * ↑Real.pi),
      Complex.exp_two_pi_mul_I, mul_one]
  simp only [hasThetaGap_def, hexp]

/-- A diagonal matrix $\mathrm{diag}(\Lambda)$ exhibits a $\theta$-gap iff every entry avoids
$e^{i\theta}$. -/
theorem hasThetaGap_diagonal_iff {N : ℕ} (Λ : Fin N → ℂ) (θ : ℝ) :
    HasThetaGap (Matrix.diagonal Λ) θ ↔ ∀ n : Fin N, Λ n ≠ Complex.exp (Complex.I * θ) := by
  have hmat : Matrix.diagonal Λ - Complex.exp (Complex.I * θ) • (1 : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.diagonal (fun n ↦ Λ n - Complex.exp (Complex.I * θ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> simp
  rw [hasThetaGap_iff_det_ne_zero, hmat, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
  exact ⟨fun h n ↦ sub_ne_zero.mp (h n (Finset.mem_univ n)), fun h n _ ↦ sub_ne_zero.mpr (h n)⟩

/-- A unitarily diagonalized matrix $\gamma \mathrm{diag}(\Lambda) \gamma^\dagger$ exhibits a
$\theta$-gap iff $\Lambda_n \neq e^{i\theta}$ for all $n$. -/
theorem hasThetaGap_conj_unitary_iff {N : ℕ} (γ : Matrix.unitaryGroup (Fin N) ℂ)
    (Λ : Fin N → ℂ) (θ : ℝ) :
    HasThetaGap ((γ : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal Λ *
      star (γ : Matrix (Fin N) (Fin N) ℂ)) θ ↔
      ∀ n : Fin N, Λ n ≠ Complex.exp (Complex.I * θ) := by
  let u : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
    ⟨γ, star (γ : Matrix (Fin N) (Fin N) ℂ),
      Matrix.mem_unitaryGroup_iff.mp γ.2, Matrix.UnitaryGroup.star_mul_self γ⟩
  have hu : (γ : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal Λ *
      star (γ : Matrix (Fin N) (Fin N) ℂ) =
      (u : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal Λ *
        (↑(u⁻¹) : Matrix (Fin N) (Fin N) ℂ) := rfl
  rw [hasThetaGap_def, hu, spectrum.units_conjugate, ← hasThetaGap_def, hasThetaGap_diagonal_iff]

/-! ### Branch-Cut Argument $\arg_\theta z \in [\theta, \theta + 2\pi)$ -/

/-- The branch-cut argument $\arg_\theta z \in [\theta, \theta + 2\pi)$. -/
noncomputable def branchArg (θ : ℝ) (z : ℂ) : ℝ :=
  Complex.arg z + 2 * Real.pi * ⌈(θ - Complex.arg z) / (2 * Real.pi)⌉

/-- Definitional unfolding of `branchArg`. -/
theorem branchArg_def (θ : ℝ) (z : ℂ) :
    branchArg θ z = Complex.arg z + 2 * Real.pi * ⌈(θ - Complex.arg z) / (2 * Real.pi)⌉ := by
  rfl

/-- Lower bound $\theta \le \arg_\theta z$. -/
theorem theta_le_branchArg (θ : ℝ) (z : ℂ) : θ ≤ branchArg θ z := by
  rw [branchArg_def]
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hmul := mul_le_mul_of_nonneg_left
    (Int.le_ceil ((θ - Complex.arg z) / (2 * Real.pi))) hpi.le
  rw [mul_div_cancel₀ _ hpi.ne'] at hmul
  linarith

/-- Strict upper bound $\arg_\theta z < \theta + 2\pi$. -/
theorem branchArg_lt_add_two_pi (θ : ℝ) (z : ℂ) : branchArg θ z < θ + 2 * Real.pi := by
  rw [branchArg_def]
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hmul := mul_lt_mul_of_pos_left
    (Int.ceil_lt_add_one ((θ - Complex.arg z) / (2 * Real.pi))) hpi
  rw [mul_add, mul_div_cancel₀ _ hpi.ne', mul_one] at hmul
  linarith

/-- `branchArg θ z` lies in $[\theta, \theta + 2\pi)$. -/
theorem branchArg_mem_Ico (θ : ℝ) (z : ℂ) : branchArg θ z ∈ Set.Ico θ (θ + 2 * Real.pi) :=
  ⟨theta_le_branchArg θ z, branchArg_lt_add_two_pi θ z⟩

/-- For $\theta = 0$, `branchArg 0 z` lies in $[0, 2\pi)$. -/
theorem branchArg_zero_mem_Ico (z : ℂ) : branchArg 0 z ∈ Set.Ico 0 (2 * Real.pi) := by
  simpa using branchArg_mem_Ico 0 z

private lemma exp_I_mul_arg_div_norm {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (Complex.I * Complex.arg z) = z / ‖z‖ := by
  apply eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  rw [mul_comm (Complex.exp _), mul_comm Complex.I]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- Polar factorization $e^{i \arg_\theta z} = z / \|z\|$ for $z \neq 0$. -/
theorem exp_I_mul_branchArg {z : ℂ} (hz : z ≠ 0) (θ : ℝ) :
    Complex.exp (Complex.I * branchArg θ z) = z / ‖z‖ := by
  rw [branchArg_def]; push_cast
  rw [mul_add, Complex.exp_add, exp_I_mul_arg_div_norm hz]
  have hmul : Complex.I * (2 * (Real.pi : ℂ) * ↑⌈(θ - Complex.arg z) / (2 * Real.pi)⌉) =
      ↑⌈(θ - Complex.arg z) / (2 * Real.pi)⌉ * (2 * Real.pi * Complex.I) := by ring
  rw [hmul, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Polar decomposition $\|z\| e^{i \arg_\theta z} = z$ for every $z \in \mathbb{C}$. -/
theorem norm_mul_exp_I_mul_branchArg (z : ℂ) (θ : ℝ) :
    (‖z‖ : ℂ) * Complex.exp (Complex.I * branchArg θ z) = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [exp_I_mul_branchArg hz θ,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

/-- Uniqueness of the argument in $[\theta, \theta + 2\pi)$. -/
theorem branchArg_eq_of_mem_Ico {θ : ℝ} {z : ℂ} {φ : ℝ}
    (hφ : φ ∈ Set.Ico θ (θ + 2 * Real.pi))
    (heq : Complex.exp (Complex.I * φ) = z / ‖z‖) (hz : z ≠ 0) :
    branchArg θ z = φ := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    ((exp_I_mul_branchArg hz θ).trans heq.symm)
  have him : branchArg θ z = φ + (k : ℝ) * (2 * Real.pi) := by
    have := congr_arg Complex.im hk; simpa [mul_comm Complex.I] using this
  have h1 := theta_le_branchArg θ z
  have h2 := branchArg_lt_add_two_pi θ z
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hk_lt : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [hφ.1])
  have hk_gt : -1 < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by nlinarith [hφ.2])
  have hk_zero : k = 0 := by omega
  simp [him, hk_zero]

/-- Shifting the branch cut by $2\pi$ shifts `branchArg` by $2\pi$. -/
theorem branchArg_add_two_pi (θ : ℝ) (z : ℂ) :
    branchArg (θ + 2 * Real.pi) z = branchArg θ z + 2 * Real.pi := by
  rw [branchArg_def, branchArg_def]
  have hdiv : (θ + 2 * Real.pi - Complex.arg z) / (2 * Real.pi) =
      (θ - Complex.arg z) / (2 * Real.pi) + 1 := by
    rw [add_sub_right_comm, add_div, div_self Real.two_pi_pos.ne']
  rw [hdiv, Int.ceil_add_one]; push_cast; ring

/-- For $\theta \ge 0$, if $\theta \le \arg_0 z$, then $\arg_\theta z = \arg_0 z$. -/
theorem branchArg_eq_branchArg_zero_of_le {θ : ℝ} (hθ₀ : 0 ≤ θ)
    {z : ℂ} (harg : θ ≤ branchArg 0 z) :
    branchArg θ z = branchArg 0 z := by
  by_cases hz : z = 0
  · subst hz
    have h0 : branchArg 0 0 = 0 := by simp [branchArg_def, Complex.arg_zero]
    have hθ_eq : θ = 0 := le_antisymm (h0 ▸ harg) hθ₀
    simp [hθ_eq, h0]
  · refine branchArg_eq_of_mem_Ico ⟨harg, ?_⟩ (exp_I_mul_branchArg hz 0) hz
    have hlt := (branchArg_zero_mem_Ico z).2; linarith

/-- For $\theta < 2\pi$, if $\arg_0 z < \theta$, then $\arg_\theta z = \arg_0 z + 2\pi$. -/
theorem branchArg_eq_branchArg_zero_add_two_pi_of_lt {θ : ℝ}
    (hθ₂ : θ < 2 * Real.pi) {z : ℂ} (harg : branchArg 0 z < θ) :
    branchArg θ z = branchArg 0 z + 2 * Real.pi := by
  by_cases hz : z = 0
  · subst hz
    have h0 : branchArg 0 0 = 0 := by simp [branchArg_def, Complex.arg_zero]
    have hpos : 0 < θ := by linarith
    have hceil : ⌈θ / (2 * Real.pi)⌉ = 1 := by
      rw [Int.ceil_eq_iff]
      refine ⟨?_, ?_⟩
      · rw [Int.cast_one, sub_self]; exact div_pos hpos Real.two_pi_pos
      · rw [Int.cast_one, div_le_iff₀ Real.two_pi_pos]; linarith
    simp [branchArg_def, Complex.arg_zero, hceil]
  · have hge := (branchArg_zero_mem_Ico z).1
    have hexp : Complex.exp (Complex.I * ↑(branchArg 0 z + 2 * Real.pi)) = z / ‖z‖ := by
      push_cast
      rw [mul_add, Complex.exp_add, mul_comm Complex.I (2 * ↑Real.pi),
        Complex.exp_two_pi_mul_I, mul_one, exp_I_mul_branchArg hz 0]
    exact branchArg_eq_of_mem_Ico ⟨by linarith, by linarith⟩ hexp hz

/-- For $\varphi \in [0, 2\pi)$, $\arg_0(e^{i\varphi}) = \varphi$. -/
theorem branchArg_zero_eq_exp_I_mul {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₂ : φ < 2 * Real.pi) :
    branchArg 0 (Complex.exp (Complex.I * φ)) = φ := by
  have hnorm : ‖Complex.exp (Complex.I * φ)‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  refine branchArg_eq_of_mem_Ico ⟨by simpa using hφ₀, by simpa using hφ₂⟩ ?_ (exp_ne_zero _)
  rw [hnorm, Complex.ofReal_one, div_one]

/-! ### Branch-Cut Ray, Shifted Principal Branch, and Holomorphicity -/

/-- The branch-cut ray $\{r e^{i\theta} : r \ge 0\} \subset \mathbb{C}$. -/
def branchCutRay (θ : ℝ) : Set ℂ :=
  {z : ℂ | ∃ r : ℝ, 0 ≤ r ∧ z = r * Complex.exp (Complex.I * θ)}

/-- Membership characterization for `branchCutRay`. -/
theorem mem_branchCutRay_iff {θ : ℝ} {z : ℂ} :
    z ∈ branchCutRay θ ↔ ∃ r : ℝ, 0 ≤ r ∧ z = r * Complex.exp (Complex.I * θ) := Iff.rfl

/-- The origin belongs to every `branchCutRay θ`. -/
theorem zero_mem_branchCutRay (θ : ℝ) : (0 : ℂ) ∈ branchCutRay θ := ⟨0, le_rfl, by simp⟩

/-- A unit-modulus complex number $z \neq e^{i\theta}$ avoids `branchCutRay θ`. -/
theorem not_mem_branchCutRay_of_norm_eq_one {θ : ℝ} {z : ℂ}
    (hnorm : ‖z‖ = 1) (hz : z ≠ Complex.exp (Complex.I * θ)) :
    z ∉ branchCutRay θ := by
  rintro ⟨r, hr, hzr⟩
  have hr1 : r = 1 := by
    have hn : ‖z‖ = r := by
      rw [hzr, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    linarith
  apply hz
  rw [hzr, hr1, Complex.ofReal_one, one_mul]

private lemma norm_mul_exp_neg_I_add_pi (z : ℂ) (θ : ℝ) :
    ‖z * Complex.exp (-Complex.I * (θ + Real.pi))‖ = ‖z‖ := by
  have hrot : -Complex.I * (↑θ + ↑Real.pi : ℂ) = ↑(-(θ + Real.pi)) * Complex.I := by
    push_cast; ring
  rw [norm_mul, hrot, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma exp_neg_I_add_pi_mul_exp_I_add_pi (θ : ℝ) :
    Complex.exp (-Complex.I * (θ + Real.pi)) * Complex.exp (Complex.I * (θ + Real.pi)) = 1 := by
  rw [← Complex.exp_add]
  have hexp0 : -Complex.I * (↑θ + ↑Real.pi : ℂ) + Complex.I * (↑θ + ↑Real.pi) = 0 := by ring
  rw [hexp0, Complex.exp_zero]

/-- Off `branchCutRay θ`, $z e^{-i(\theta + \pi)}$ lies in `Complex.slitPlane`. -/
theorem mul_exp_neg_I_mem_slitPlane {θ : ℝ} {z : ℂ} (hz : z ∉ branchCutRay θ) :
    z * Complex.exp (-Complex.I * (θ + Real.pi)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨hre, him⟩ := hnot
  have hz0 : z ≠ 0 := fun h ↦ hz (h ▸ zero_mem_branchCutRay θ)
  set w : ℂ := z * Complex.exp (-Complex.I * (θ + Real.pi))
  have hw0 : w ≠ 0 := mul_ne_zero hz0 (Complex.exp_ne_zero _)
  have hw_eq : w = (w.re : ℂ) := Complex.ext rfl him
  have hre_neg : w.re < 0 := lt_of_le_of_ne hre fun heq ↦ hw0 (by rw [hw_eq, heq, ofReal_zero])
  refine hz ⟨-w.re, by linarith, ?_⟩
  have hrot : z = w * Complex.exp (Complex.I * (θ + Real.pi)) := by
    dsimp [w]; rw [mul_assoc, exp_neg_I_add_pi_mul_exp_I_add_pi, mul_one]
  rw [hrot, hw_eq, mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ),
    Complex.exp_pi_mul_I]
  simp only [Complex.ofReal_re, Complex.ofReal_neg]
  ring

/-- Off `branchCutRay θ`, `branchArg θ z` equals $\arg(z e^{-i(\theta + \pi)}) + \theta + \pi$. -/
theorem branchArg_eq_arg_mul_exp_add {θ : ℝ} {z : ℂ} (hz : z ∉ branchCutRay θ) :
    branchArg θ z =
      Complex.arg (z * Complex.exp (-Complex.I * (θ + Real.pi))) + (θ + Real.pi) := by
  have hz0 : z ≠ 0 := fun h ↦ hz (h ▸ zero_mem_branchCutRay θ)
  set w : ℂ := z * Complex.exp (-Complex.I * (θ + Real.pi))
  have hw_slit : w ∈ Complex.slitPlane := mul_exp_neg_I_mem_slitPlane hz
  have harg_gt : -Real.pi < Complex.arg w := Complex.neg_pi_lt_arg w
  have harg_lt : Complex.arg w < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi w) (Complex.slitPlane_arg_ne_pi hw_slit)
  have hexp : Complex.exp (Complex.I * ↑(Complex.arg w + (θ + Real.pi))) = z / ‖z‖ := by
    push_cast
    rw [mul_add, Complex.exp_add, exp_I_mul_arg_div_norm (Complex.slitPlane_ne_zero hw_slit),
      norm_mul_exp_neg_I_add_pi, div_mul_eq_mul_div]
    dsimp [w]
    rw [mul_assoc, exp_neg_I_add_pi_mul_exp_I_add_pi, mul_one]
  exact branchArg_eq_of_mem_Ico ⟨by linarith, by linarith⟩ hexp hz0

/-- Off `branchCutRay θ`, the inequality $\theta < \arg_\theta z$ is strict. -/
theorem theta_lt_branchArg_of_notMem_branchCutRay {θ : ℝ} {z : ℂ} (hz : z ∉ branchCutRay θ) :
    θ < branchArg θ z := by
  rw [branchArg_eq_arg_mul_exp_add hz]
  have hgt := Complex.neg_pi_lt_arg (z * Complex.exp (-Complex.I * (θ + Real.pi)))
  linarith

/-! ### Branch-Cut Logarithm $\log_\theta z$ and Difference Formula -/

/-- The branch-cut complex logarithm $\log_\theta z = \log \|z\| + i \arg_\theta z$. -/
noncomputable def branchLog (θ : ℝ) (z : ℂ) : ℂ :=
  Real.log ‖z‖ + Complex.I * branchArg θ z

/-- Definitional unfolding of `branchLog`. -/
theorem branchLog_def (θ : ℝ) (z : ℂ) :
    branchLog θ z = Real.log ‖z‖ + Complex.I * branchArg θ z := by rfl

/-- Real part of `branchLog θ z`. -/
@[simp] theorem branchLog_re (θ : ℝ) (z : ℂ) : (branchLog θ z).re = Real.log ‖z‖ := by
  simp [branchLog_def]

/-- Imaginary part of `branchLog θ z`. -/
@[simp] theorem branchLog_im (θ : ℝ) (z : ℂ) : (branchLog θ z).im = branchArg θ z := by
  simp [branchLog_def]

/-- `branchLog θ` is a right inverse to `Complex.exp` on $\mathbb{C}^\times$. -/
theorem exp_branchLog {z : ℂ} (hz : z ≠ 0) (θ : ℝ) : Complex.exp (branchLog θ z) = z := by
  rw [branchLog_def, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log (norm_pos_iff.mpr hz), norm_mul_exp_I_mul_branchArg]

/-- Off `branchCutRay θ`, `branchLog θ z` agrees with
$\log(z e^{-i(\theta + \pi)}) + i(\theta + \pi)$. -/
theorem branchLog_eq_log_mul_exp_add {θ : ℝ} {z : ℂ} (hz : z ∉ branchCutRay θ) :
    branchLog θ z =
      Complex.log (z * Complex.exp (-Complex.I * (θ + Real.pi))) +
        Complex.I * (θ + Real.pi) := by
  apply Complex.ext
  · rw [branchLog_re, Complex.add_re, Complex.log_re, norm_mul_exp_neg_I_add_pi]; simp
  · simp [branchLog_def, Complex.log_im, branchArg_eq_arg_mul_exp_add hz]

private lemma eventuallyEq_branchLog_log {θ : ℝ} {z : ℂ} (hz : z ∉ branchCutRay θ) :
    branchLog θ =ᶠ[nhds z]
      fun x : ℂ ↦ Complex.log (x * Complex.exp (-Complex.I * (θ + Real.pi))) +
        Complex.I * (θ + Real.pi) := by
  set c : ℂ := Complex.exp (-Complex.I * (θ + Real.pi))
  have hslit : z * c ∈ Complex.slitPlane := mul_exp_neg_I_mem_slitPlane hz
  have hopen : IsOpen ((fun x : ℂ ↦ x * c) ⁻¹' Complex.slitPlane) :=
    Complex.isOpen_slitPlane.preimage (continuous_id.mul continuous_const)
  filter_upwards [hopen.mem_nhds hslit] with x hx
  have hx_not : x ∉ branchCutRay θ := by
    rintro ⟨r, hr, rfl⟩
    change (r : ℂ) * Complex.exp (Complex.I * θ) * c ∈ Complex.slitPlane at hx
    rw [Complex.mem_slitPlane_iff] at hx
    have hxc : (r : ℂ) * Complex.exp (Complex.I * θ) * c = (-r : ℝ) := by
      dsimp [c]; rw [mul_assoc, ← Complex.exp_add]
      have harg : Complex.I * ↑θ + -Complex.I * (↑θ + ↑Real.pi : ℂ) =
          -(Real.pi * Complex.I) := by ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]; push_cast; ring
    rw [hxc] at hx
    simp only [Complex.ofReal_re, Left.neg_pos_iff, Complex.ofReal_im, ne_eq,
      not_true_eq_false, or_false] at hx
    linarith
  exact branchLog_eq_log_mul_exp_add hx_not

/-- `branchLog θ` is complex-differentiable with derivative $z^{-1}$ off `branchCutRay θ`. -/
theorem hasDerivAt_branchLog {θ : ℝ} {z : ℂ} (hz : z ∉ branchCutRay θ) :
    HasDerivAt (branchLog θ) z⁻¹ z := by
  set c : ℂ := Complex.exp (-Complex.I * (θ + Real.pi))
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  have hlog : HasDerivAt (fun x : ℂ ↦ Complex.log (x * c) + Complex.I * (θ + Real.pi))
      ((1 * c) / (z * c)) z :=
    ((hasDerivAt_id z).mul_const c).clog (mul_exp_neg_I_mem_slitPlane hz) |>.add_const _
  have hderiv_eq : (1 * c) / (z * c) = z⁻¹ := by
    rw [one_mul, mul_comm z c, div_mul_eq_div_div, div_self hc0, one_div]
  rw [hderiv_eq] at hlog
  exact hlog.congr_of_eventuallyEq (eventuallyEq_branchLog_log hz)

/-- `branchLog θ` is smooth (and complex-analytic) away from `branchCutRay θ`. -/
theorem contDiffAt_branchLog {θ : ℝ} {z : ℂ} (hz : z ∉ branchCutRay θ) {n : WithTop ℕ∞} :
    ContDiffAt ℂ n (branchLog θ) z := by
  set c : ℂ := Complex.exp (-Complex.I * (θ + Real.pi))
  have hcd : ContDiffAt ℂ n
      (fun x : ℂ ↦ Complex.log (x * c) + Complex.I * (θ + Real.pi)) z :=
    ((Complex.contDiffAt_log (mul_exp_neg_I_mem_slitPlane hz)).comp z
      (contDiffAt_id.mul contDiffAt_const)).add contDiffAt_const
  exact hcd.congr_of_eventuallyEq (eventuallyEq_branchLog_log hz)

/-- `branchArg θ` is real-smooth away from `branchCutRay θ`. -/
theorem contDiffAt_branchArg {θ : ℝ} {z : ℂ} (hz : z ∉ branchCutRay θ) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (branchArg θ) z := by
  have hfun : branchArg θ = Complex.imCLM ∘ branchLog θ := by ext x; simp
  rw [hfun]
  exact Complex.imCLM.contDiff.contDiffAt.comp z ((contDiffAt_branchLog hz).restrict_scalars ℝ)

/-- Difference of branch-cut arguments $\arg_{\theta_1} z - \arg_{\theta_2} z$ for
$\theta_1, \theta_2 \in [0, 2\pi)$ when $z$ avoids both branch-cut rays. -/
theorem branchArg_sub_branchArg {θ₁ θ₂ : ℝ} (hθ₁₀ : 0 ≤ θ₁) (hθ₁₂ : θ₁ < 2 * Real.pi)
    (hθ₂₀ : 0 ≤ θ₂) (hθ₂₂ : θ₂ < 2 * Real.pi)
    {z : ℂ} (hz₁ : z ∉ branchCutRay θ₁) (hz₂ : z ∉ branchCutRay θ₂) :
    branchArg θ₁ z - branchArg θ₂ z =
      if min θ₁ θ₂ < branchArg 0 z ∧ branchArg 0 z < max θ₁ θ₂ then
        2 * Real.pi * Real.sign (θ₁ - θ₂)
      else 0 := by
  have hne₁ : branchArg 0 z ≠ θ₁ := fun heq ↦ hz₁ ⟨‖z‖, norm_nonneg z, by
    rw [← heq, norm_mul_exp_I_mul_branchArg]⟩
  have hne₂ : branchArg 0 z ≠ θ₂ := fun heq ↦ hz₂ ⟨‖z‖, norm_nonneg z, by
    rw [← heq, norm_mul_exp_I_mul_branchArg]⟩
  set a : ℝ := branchArg 0 z
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have ha₁ : a < θ₁ ∨ θ₁ < a := lt_or_gt_of_ne hne₁
  have ha₂ : a < θ₂ ∨ θ₂ < a := lt_or_gt_of_ne hne₂
  have h1 : branchArg θ₁ z = if θ₁ < a then a else a + 2 * Real.pi := by
    split_ifs with hlt
    · exact branchArg_eq_branchArg_zero_of_le hθ₁₀ hlt.le
    · exact branchArg_eq_branchArg_zero_add_two_pi_of_lt hθ₁₂
        (lt_of_le_of_ne (not_lt.mp hlt) hne₁)
  have h2 : branchArg θ₂ z = if θ₂ < a then a else a + 2 * Real.pi := by
    split_ifs with hlt
    · exact branchArg_eq_branchArg_zero_of_le hθ₂₀ hlt.le
    · exact branchArg_eq_branchArg_zero_add_two_pi_of_lt hθ₂₂
        (lt_of_le_of_ne (not_lt.mp hlt) hne₂)
  rw [h1, h2]
  rcases lt_trichotomy θ₁ θ₂ with hlt | rfl | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le, Real.sign_of_neg (sub_neg.mpr hlt)]
    split_ifs <;> rcases ha₁ with _ | _ <;> rcases ha₂ with _ | _ <;> first | tauto | linarith
  · simp
  · rw [min_eq_right hgt.le, max_eq_left hgt.le, Real.sign_of_pos (sub_pos.mpr hgt)]
    split_ifs <;> rcases ha₁ with _ | _ <;> rcases ha₂ with _ | _ <;> first | tauto | linarith

/-- Difference formula for $\log_{\theta_1} z - \log_{\theta_2} z$ between two $\theta$-gaps
$\theta_1, \theta_2 \in [0, 2\pi)$ when $z$ avoids both branch-cut rays. -/
theorem branchLog_sub_branchLog {θ₁ θ₂ : ℝ} (hθ₁₀ : 0 ≤ θ₁) (hθ₁₂ : θ₁ < 2 * Real.pi)
    (hθ₂₀ : 0 ≤ θ₂) (hθ₂₂ : θ₂ < 2 * Real.pi)
    {z : ℂ} (hz₁ : z ∉ branchCutRay θ₁) (hz₂ : z ∉ branchCutRay θ₂) :
    branchLog θ₁ z - branchLog θ₂ z =
      if min θ₁ θ₂ < branchArg 0 z ∧ branchArg 0 z < max θ₁ θ₂ then
        2 * Real.pi * Complex.I * Real.sign (θ₁ - θ₂)
      else 0 := by
  have hsub : branchLog θ₁ z - branchLog θ₂ z =
      Complex.I * ↑(branchArg θ₁ z - branchArg θ₂ z) := by
    simp only [branchLog_def, Complex.ofReal_sub]; ring
  rw [hsub, branchArg_sub_branchArg hθ₁₀ hθ₁₂ hθ₂₀ hθ₂₂ hz₁ hz₂]
  split_ifs
  · push_cast; ring
  · simp

/-- Difference formula for $\log_{\theta_1} z - \log_{\theta_2} z$ on the unit circle $\|z\| = 1$
with $z \neq e^{i\theta_1}$ and $z \neq e^{i\theta_2}$. -/
theorem branchLog_sub_branchLog_of_norm_eq_one {θ₁ θ₂ : ℝ} (hθ₁₀ : 0 ≤ θ₁)
    (hθ₁₂ : θ₁ < 2 * Real.pi) (hθ₂₀ : 0 ≤ θ₂) (hθ₂₂ : θ₂ < 2 * Real.pi)
    {z : ℂ} (hnorm : ‖z‖ = 1)
    (hz₁ : z ≠ Complex.exp (Complex.I * θ₁)) (hz₂ : z ≠ Complex.exp (Complex.I * θ₂)) :
    branchLog θ₁ z - branchLog θ₂ z =
      if min θ₁ θ₂ < branchArg 0 z ∧ branchArg 0 z < max θ₁ θ₂ then
        2 * Real.pi * Complex.I * Real.sign (θ₁ - θ₂)
      else 0 :=
  branchLog_sub_branchLog hθ₁₀ hθ₁₂ hθ₂₀ hθ₂₂
    (not_mem_branchCutRay_of_norm_eq_one hnorm hz₁)
    (not_mem_branchCutRay_of_norm_eq_one hnorm hz₂)

/-! ### Diagonal Branch Logarithm and Spectral Indicator Projector -/

/-- Diagonal matrix $\log_\theta \Lambda = \mathrm{diag}(\log_\theta \lambda_1, \dots,
\log_\theta \lambda_N)$. -/
noncomputable def diagBranchLog {N : ℕ} (θ : ℝ) (Λ : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n ↦ branchLog θ (Λ n))

/-- Definitional unfolding of `diagBranchLog`. -/
theorem diagBranchLog_def {N : ℕ} (θ : ℝ) (Λ : Fin N → ℂ) :
    diagBranchLog θ Λ = Matrix.diagonal (fun n ↦ branchLog θ (Λ n)) := by rfl

/-- Entrywise evaluation of `diagBranchLog`. -/
@[simp] theorem diagBranchLog_apply {N : ℕ} (θ : ℝ) (Λ : Fin N → ℂ) (i j : Fin N) :
    diagBranchLog θ Λ i j = if i = j then branchLog θ (Λ i) else 0 := by
  simp [diagBranchLog_def, Matrix.diagonal_apply]

/-- Diagonal spectral indicator projector $D_{\theta_1, \theta_2}$ onto eigenvalues with
$\min(\theta_1, \theta_2) < \arg_0 \lambda_n < \max(\theta_1, \theta_2)$. -/
noncomputable def spectralIndicatorDiag {N : ℕ} (θ₁ θ₂ : ℝ) (Λ : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n ↦
    if min θ₁ θ₂ < branchArg 0 (Λ n) ∧ branchArg 0 (Λ n) < max θ₁ θ₂ then 1 else 0)

/-- Definitional unfolding of `spectralIndicatorDiag`. -/
theorem spectralIndicatorDiag_def {N : ℕ} (θ₁ θ₂ : ℝ) (Λ : Fin N → ℂ) :
    spectralIndicatorDiag θ₁ θ₂ Λ =
      Matrix.diagonal (fun n ↦
        if min θ₁ θ₂ < branchArg 0 (Λ n) ∧ branchArg 0 (Λ n) < max θ₁ θ₂ then 1 else 0) := by
  rfl

/-- Entrywise evaluation of `spectralIndicatorDiag`. -/
@[simp] theorem spectralIndicatorDiag_apply {N : ℕ} (θ₁ θ₂ : ℝ) (Λ : Fin N → ℂ) (i j : Fin N) :
    spectralIndicatorDiag θ₁ θ₂ Λ i j =
      if i = j then
        (if min θ₁ θ₂ < branchArg 0 (Λ i) ∧ branchArg 0 (Λ i) < max θ₁ θ₂ then 1 else 0)
      else 0 := by
  simp [spectralIndicatorDiag_def, Matrix.diagonal_apply]

/-- Equal gap angles yield the zero spectral indicator. -/
@[simp] theorem spectralIndicatorDiag_self {N : ℕ} (θ : ℝ) (Λ : Fin N → ℂ) :
    spectralIndicatorDiag θ θ Λ = 0 := by
  ext i j
  simp only [spectralIndicatorDiag_apply, min_self, max_self, Matrix.zero_apply]
  split_ifs with hij hlt
  · linarith [hlt.1, hlt.2]
  · rfl
  · rfl

/-- Symmetry of `spectralIndicatorDiag` in $\theta_1, \theta_2$. -/
theorem spectralIndicatorDiag_symm {N : ℕ} (θ₁ θ₂ : ℝ) (Λ : Fin N → ℂ) :
    spectralIndicatorDiag θ₂ θ₁ Λ = spectralIndicatorDiag θ₁ θ₂ Λ := by
  ext i j; simp only [spectralIndicatorDiag_apply, min_comm, max_comm]

/-- Idempotence $D_{\theta_1, \theta_2}^2 = D_{\theta_1, \theta_2}$. -/
@[simp] theorem spectralIndicatorDiag_idempotent {N : ℕ} (θ₁ θ₂ : ℝ) (Λ : Fin N → ℂ) :
    spectralIndicatorDiag θ₁ θ₂ Λ * spectralIndicatorDiag θ₁ θ₂ Λ =
      spectralIndicatorDiag θ₁ θ₂ Λ := by
  rw [spectralIndicatorDiag_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext n; split_ifs <;> simp

/-- Self-adjointness $D_{\theta_1, \theta_2}^\dagger = D_{\theta_1, \theta_2}$. -/
@[simp] theorem spectralIndicatorDiag_conjTranspose {N : ℕ} (θ₁ θ₂ : ℝ) (Λ : Fin N → ℂ) :
    (spectralIndicatorDiag θ₁ θ₂ Λ)ᴴ = spectralIndicatorDiag θ₁ θ₂ Λ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, spectralIndicatorDiag_apply]
  by_cases hij : i = j
  · subst hij; split_ifs <;> simp
  · simp [hij, Ne.symm hij]

/-- `spectralIndicatorDiag θ₁ θ₂ Λ` is Hermitian. -/
theorem spectralIndicatorDiag_isHermitian {N : ℕ} (θ₁ θ₂ : ℝ) (Λ : Fin N → ℂ) :
    (spectralIndicatorDiag θ₁ θ₂ Λ).IsHermitian :=
  spectralIndicatorDiag_conjTranspose θ₁ θ₂ Λ

/-- Matrix difference formula $\log_{\theta_1} \Lambda - \log_{\theta_2} \Lambda =
2\pi i \, \mathrm{sgn}(\theta_1 - \theta_2) D_{\theta_1, \theta_2}$ off both branch cuts. -/
theorem diagBranchLog_sub_diagBranchLog {N : ℕ} {θ₁ θ₂ : ℝ} (hθ₁₀ : 0 ≤ θ₁)
    (hθ₁₂ : θ₁ < 2 * Real.pi) (hθ₂₀ : 0 ≤ θ₂) (hθ₂₂ : θ₂ < 2 * Real.pi)
    {Λ : Fin N → ℂ} (hΛ : ∀ n : Fin N, Λ n ∉ branchCutRay θ₁ ∧ Λ n ∉ branchCutRay θ₂) :
    diagBranchLog θ₁ Λ - diagBranchLog θ₂ Λ =
      (2 * Real.pi * Complex.I * Real.sign (θ₁ - θ₂)) • spectralIndicatorDiag θ₁ θ₂ Λ := by
  ext i j
  simp only [Matrix.sub_apply, diagBranchLog_apply, Matrix.smul_apply,
    spectralIndicatorDiag_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    rw [branchLog_sub_branchLog hθ₁₀ hθ₁₂ hθ₂₀ hθ₂₂ (hΛ i).1 (hΛ i).2]
    split_ifs <;> ring
  · simp [hij]

/-- Matrix difference formula for unit-modulus eigenvalues $\|\Lambda_n\| = 1$ with
$\Lambda_n \neq e^{i\theta_1}$ and $\Lambda_n \neq e^{i\theta_2}$. -/
theorem diagBranchLog_sub_diagBranchLog_of_norm_eq_one {N : ℕ} {θ₁ θ₂ : ℝ} (hθ₁₀ : 0 ≤ θ₁)
    (hθ₁₂ : θ₁ < 2 * Real.pi) (hθ₂₀ : 0 ≤ θ₂) (hθ₂₂ : θ₂ < 2 * Real.pi) {Λ : Fin N → ℂ}
    (hΛ : ∀ n : Fin N,
      ‖Λ n‖ = 1 ∧ Λ n ≠ Complex.exp (Complex.I * θ₁) ∧ Λ n ≠ Complex.exp (Complex.I * θ₂)) :
    diagBranchLog θ₁ Λ - diagBranchLog θ₂ Λ =
      (2 * Real.pi * Complex.I * Real.sign (θ₁ - θ₂)) • spectralIndicatorDiag θ₁ θ₂ Λ :=
  diagBranchLog_sub_diagBranchLog hθ₁₀ hθ₁₂ hθ₂₀ hθ₂₂ fun n ↦
    ⟨not_mem_branchCutRay_of_norm_eq_one (hΛ n).1 (hΛ n).2.1,
     not_mem_branchCutRay_of_norm_eq_one (hΛ n).1 (hΛ n).2.2⟩

/-! ### Openness of the $\theta$-Gap Locus and Finite Open Covers -/

/-- For an entrywise continuous matrix-valued map $g : X \to M_N(\mathbb{C})$, the locus where
$g(x)$ exhibits a $\theta$-gap is open in $X$. -/
theorem isOpen_hasThetaGap {X : Type*} [TopologicalSpace X] {N : ℕ}
    {g : X → Matrix (Fin N) (Fin N) ℂ}
    (hg : ∀ i j : Fin N, Continuous fun x ↦ g x i j) (θ : ℝ) :
    IsOpen {x : X | HasThetaGap (g x) θ} := by
  have hset : {x : X | HasThetaGap (g x) θ} =
      {x : X | (g x - Complex.exp (Complex.I * θ) • (1 : Matrix (Fin N) (Fin N) ℂ)).det ≠ 0} := by
    ext x
    exact hasThetaGap_iff_det_ne_zero (g x) θ
  rw [hset]
  have hcont : Continuous fun x : X ↦
      g x - Complex.exp (Complex.I * θ) • (1 : Matrix (Fin N) (Fin N) ℂ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (hg i j).sub continuous_const
  exact isOpen_ne_fun hcont.matrix_det continuous_const

/-- Every $N \times N$ complex matrix exhibits a $\theta$-gap for some $\theta \in [0, 2\pi)$. -/
theorem exists_thetaGap_at {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) :
    ∃ θ ∈ Set.Ico 0 (2 * Real.pi), HasThetaGap g θ := by
  let f : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * θ)
  have hinf : (Set.Ico (0 : ℝ) (2 * Real.pi)).Infinite := Set.Ico_infinite Real.two_pi_pos
  have hinj : Set.InjOn f (Set.Ico 0 (2 * Real.pi)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have h1 := branchArg_zero_eq_exp_I_mul hθ₁.1 hθ₁.2
    have h2 := branchArg_zero_eq_exp_I_mul hθ₂.1 hθ₂.2
    rw [← h1, ← h2]
    exact congr_arg (branchArg 0) heq
  have hfin : (Set.Ico (0 : ℝ) (2 * Real.pi) ∩
      (f ⁻¹' (g.charpoly.roots.toFinset : Set ℂ))).Finite :=
    Set.Finite.of_finite_image
      ((g.charpoly.roots.toFinset.finite_toSet).subset
        fun _ ⟨_, hx, hfx⟩ ↦ hfx ▸ hx.2)
      (hinj.mono Set.inter_subset_left)
  obtain ⟨θ, hθI, hθnot⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨θ, hθI, ?_⟩
  rw [hasThetaGap_iff_not_isRoot_charpoly]
  intro hroot
  apply hθnot
  refine ⟨hθI, ?_⟩
  simp only [f, Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_roots (Matrix.charpoly_monic g).ne_zero).mpr hroot

/-- Around every point $x \in X$ of an entrywise continuous map $g : X \to M_N(\mathbb{C})$,
there exist an open neighborhood $U$ of $x$ and a gap angle $\theta \in [0, 2\pi)$ valid
throughout $U$. -/
theorem exists_open_nhds_hasThetaGap {X : Type*} [TopologicalSpace X] {N : ℕ}
    {g : X → Matrix (Fin N) (Fin N) ℂ}
    (hg : ∀ i j : Fin N, Continuous fun x ↦ g x i j) (x : X) :
    ∃ (U : Set X) (θ : ℝ),
      IsOpen U ∧ x ∈ U ∧ θ ∈ Set.Ico 0 (2 * Real.pi) ∧ ∀ y ∈ U, HasThetaGap (g y) θ := by
  obtain ⟨θ, hθ, hx⟩ := exists_thetaGap_at (g x)
  exact ⟨{y : X | HasThetaGap (g y) θ}, θ, isOpen_hasThetaGap hg θ, hx, hθ, fun _ hy ↦ hy⟩

/-- Every compact subset $K \subseteq X$ (in particular, a closed manifold $X$) admits a finite
open cover $\{U_i\}_{i=0}^{k-1}$ such that $g(y)$ exhibits a constant $\theta_i$-gap
($\theta_i \in [0, 2\pi)$) on each patch $U_i$ (Section II.A). -/
theorem exists_finset_open_cover_hasThetaGap {X : Type*} [TopologicalSpace X] {N : ℕ}
    {g : X → Matrix (Fin N) (Fin N) ℂ}
    (hg : ∀ i j : Fin N, Continuous fun x ↦ g x i j)
    {K : Set X} (hK : IsCompact K) :
    ∃ (k : ℕ) (U : Fin k → Set X) (θ : Fin k → ℝ),
      (∀ i : Fin k, IsOpen (U i) ∧ θ i ∈ Set.Ico 0 (2 * Real.pi) ∧
        ∀ y ∈ U i, HasThetaGap (g y) (θ i)) ∧
      K ⊆ ⋃ i : Fin k, U i := by
  choose U θ hU_open hxU hθI hgap using exists_open_nhds_hasThetaGap hg
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU_open fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩
  let e := t.equivFin
  refine ⟨t.card, fun i ↦ U (e.symm i).1, fun i ↦ θ (e.symm i).1,
    fun i ↦ ⟨hU_open _, hθI _, hgap _⟩, fun x hx ↦ ?_⟩
  obtain ⟨y, hy_mem, hyU⟩ := Set.mem_iUnion₂.mp (ht hx)
  exact Set.mem_iUnion.mpr ⟨e ⟨y, hy_mem⟩, by simpa using hyU⟩

end Papers.arxiv_2403_05291
