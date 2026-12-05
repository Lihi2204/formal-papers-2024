module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor González-Tabernero, José Germán
   López-Salas, Manuel Jesús Castro-Díaz, José Antonio García-Rodríguez, "Boundary Treatment for
   High-Order IMEX Runge–Kutta Local Discontinuous Galerkin Schemes for Multidimensional
   Nonlinear Parabolic PDEs", arXiv:2410.02927, https://arxiv.org/abs/2410.02927, DOI:
   https://doi.org/10.1137/23m1612184. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02927.AlgorithmConvergence
import Papers.arxiv_2410_02927.BoundaryTreatment

/-!
# 1D Linear Convective Heat Test Problem and Appendix A (`\label{subsec:1dheat}`, `\label{app:A}`)

Formalizes the boundary treatment specializations and numerical test problem for the 1D linear
convective heat PDE with source term from Section 5.1 (`\label{subsec:1dheat}`, lines 585–648)
and Appendix A (`\label{app:A}`, lines 875–1019) of González-Tabernero, López-Salas, Castro-Díaz,
and García-Rodríguez (`arXiv:2410.02927`).

## Main declarations

- `linearHeat1DStage1Ux`, `linearHeat1DStage1Opt1`, `linearHeat1DStage1Opt2`,
  `linearHeat1DStage2Opt1`, `linearHeat1DStage2Opt2`, `linearHeat1DStage3Opt1`,
  `linearHeat1DStage3Opt2`, `linearHeat1DStage1Opt1_iff`, `linearHeat1DStage2Opt1_iff`,
  `linearHeat1DStage3Opt1_iff`, `linearHeat1D_alg1_alg2_eq`,
  `convHeat1DSol_appendixA_readout_isBigO`, `convHeat1DSol_benchmark_den_pos`.

## Source correspondence

- `main.tex` (`arXiv:2410.02927`):
  - Section 5.1 (lines 585–648) and Appendix A (lines 875–1019).

## Formalization notes

None.
-/

@[expose] public section

open Filter NumericalAnalysis Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2410_02927

/-! ### Private Helpers -/

private lemma tendsto_add_mul_nhds' (t₀ c : ℝ) :
    Tendsto (fun τ : ℝ ↦ t₀ + c * τ) (𝓝 0) (𝓝 t₀) := by
  simpa using (tendsto_const_nhds (x := t₀)).add
    ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul c)

private lemma continuous_comp_isBigO_one'' {f : ℝ → ℝ} (hf : Continuous f) (t₀ c : ℝ)
    {l : Filter ℝ} (hl : l ≤ 𝓝 0) : (fun τ ↦ f (t₀ + c * τ)) =O[l] (fun _ ↦ (1 : ℝ)) :=
  (((hf.tendsto t₀).comp (tendsto_add_mul_nhds' t₀ c)).mono_left hl).isBigO_one ℝ

private lemma isBigO_pow_le' {l : Filter ℝ} (hl : l ≤ 𝓝 0) {m n : ℕ} (hmn : m ≤ n) :
    (fun τ : ℝ ↦ τ ^ n) =O[l] (fun τ ↦ τ ^ m) :=
  (Asymptotics.isBigO_iff.mpr ⟨1, by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with τ hτ
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hτ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      show n = m + (n - m) from (Nat.add_sub_cancel' hmn).symm, pow_add, abs_mul, abs_pow,
      abs_pow]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (abs_nonneg τ) hτ.le)⟩).mono hl

private lemma den_ne_zero_of_ball {x : ℝ} (h : x ∈ Metric.ball (1 : ℝ) (1 / 2)) : x ≠ 0 := by
  simp only [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at h
  linarith

private lemma isBigO_inv_one_of_tendsto {den : ℝ → ℝ} {l : Filter ℝ}
    (hden : Tendsto den l (𝓝 1)) : (fun τ ↦ (den τ)⁻¹) =O[l] (fun _ ↦ (1 : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
  filter_upwards [hden (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))] with τ hτ
  have hmem := abs_sub_lt_iff.mp (Metric.mem_ball.mp hτ)
  have hgt : (1 / 2 : ℝ) < den τ := by linarith [hmem.1, hmem.2]
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_inv, abs_of_pos (by linarith),
    inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

private lemma isBigO_div_one {num den g : ℝ → ℝ} {l : Filter ℝ}
    (hden : Tendsto den l (𝓝 1)) (hnum : num =O[l] g) : (fun τ ↦ num τ / den τ) =O[l] g :=
  (hnum.mul (isBigO_inv_one_of_tendsto hden)).congr
    (fun _ ↦ (div_eq_mul_inv _ _).symm) (fun _ ↦ mul_one _)

private lemma isBigO_inv_sub_inv_of_tendsto {num d1 d2 g : ℝ → ℝ} {l : Filter ℝ}
    (hd1 : Tendsto d1 l (𝓝 1)) (hd2 : Tendsto d2 l (𝓝 1))
    (hnum : num =O[l] (fun _ ↦ (1 : ℝ))) (hdiff : (fun τ ↦ d2 τ - d1 τ) =O[l] g) :
    (fun τ ↦ num τ / d1 τ - num τ / d2 τ) =O[l] g := by
  have hinv : (fun τ ↦ (d1 τ * d2 τ)⁻¹) =O[l] (fun _ ↦ (1 : ℝ)) :=
    ((isBigO_inv_one_of_tendsto hd1).mul (isBigO_inv_one_of_tendsto hd2)).congr
      (fun _ ↦ (mul_inv _ _).symm) (fun _ ↦ mul_one _)
  refine ((hnum.mul hdiff).mul hinv).congr' ?_ (Eventually.of_forall fun _ ↦ by ring)
  filter_upwards [hd1 (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2)),
    hd2 (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))] with τ h1 h2
  have hn1 := den_ne_zero_of_ball h1
  have hn2 := den_ne_zero_of_ball h2
  field_simp [hn1, hn2]

private lemma contDiff_one_sub_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (t₀ c : ℝ) :
    (fun τ : ℝ ↦ f (t₀ + c * τ) - f t₀) =O[𝓝 0] (fun τ ↦ τ) := by
  have hc : ContDiff ℝ 1 (fun τ ↦ f (t₀ + c * τ)) :=
    hf.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  simpa [algTaylor_one, iteratedDeriv_zero] using
    (algTaylor_iteratedDeriv_sub_isBigO (m := 1) le_rfl hc 0 1).neg_left.congr
      (fun _ ↦ by simp) (fun _ ↦ by simp)

/-! ### 1. Section 5.1 & Appendix A: 1D Linear Convective Heat PDE -/

section AppendixA

/-- Appendix A.1 Stage 1 explicit spatial derivative $u_x^{n,1}$ for
$u_t = C u_x + (D - 1) u + D u_{xx}$. -/
noncomputable def linearHeat1DStage1Ux (γ C D τ ux0 uxx0 uxxx0 : ℝ) : ℝ :=
  ux0 + γ * τ * ((D - 1) * ux0 + C * uxx0 + D * uxxx0)

lemma linearHeat1DStage1Ux_def (γ C D τ ux0 uxx0 uxxx0 : ℝ) :
    linearHeat1DStage1Ux γ C D τ ux0 uxx0 uxxx0 =
      ux0 + γ * τ * ((D - 1) * ux0 + C * uxx0 + D * uxxx0) := rfl

@[simp, grind =] lemma linearHeat1DStage1Ux_apply (γ C D τ ux0 uxx0 uxxx0 : ℝ) :
    linearHeat1DStage1Ux γ C D τ ux0 uxx0 uxxx0 =
      ux0 + γ * τ * ((D - 1) * ux0 + C * uxx0 + D * uxxx0) := rfl

/-- Appendix A.1 Stage 1 Option 1 (algebraic rational solve) for
$u_t = C u_x + (D - 1) u + D u_{xx}$. -/
noncomputable def linearHeat1DStage1Opt1 (γ C D τ un ux0 uxx0 uxxx0 ut1 : ℝ) : ℝ :=
  un + (1 / (1 + γ * τ * (D - 1))) *
    (γ * τ * ut1 - γ ^ 2 * τ ^ 2 * C * ((D - 1) * ux0 + C * uxx0 + D * uxxx0))

lemma linearHeat1DStage1Opt1_def (γ C D τ un ux0 uxx0 uxxx0 ut1 : ℝ) :
    linearHeat1DStage1Opt1 γ C D τ un ux0 uxx0 uxxx0 ut1 =
      un + (1 / (1 + γ * τ * (D - 1))) *
        (γ * τ * ut1 - γ ^ 2 * τ ^ 2 * C * ((D - 1) * ux0 + C * uxx0 + D * uxxx0)) := rfl

@[simp, grind =] lemma linearHeat1DStage1Opt1_apply (γ C D τ un ux0 uxx0 uxxx0 ut1 : ℝ) :
    linearHeat1DStage1Opt1 γ C D τ un ux0 uxx0 uxxx0 ut1 =
      un + (1 / (1 + γ * τ * (D - 1))) *
        (γ * τ * ut1 - γ ^ 2 * τ ^ 2 * C * ((D - 1) * ux0 + C * uxx0 + D * uxxx0)) := rfl

/-- Appendix A.1 Stage 1 Option 2 (Taylorized update) for $u_t = C u_x + (D - 1) u + D u_{xx}$. -/
noncomputable def linearHeat1DStage1Opt2 (γ C D τ un ux0 uxx0 uxxx0 ut0 ut1 : ℝ) : ℝ :=
  un + γ * τ * ut1 - γ ^ 2 * τ ^ 2 * (D - 1) * ut0 -
    γ ^ 2 * τ ^ 2 * C * ((D - 1) * ux0 + C * uxx0 + D * uxxx0)

lemma linearHeat1DStage1Opt2_def (γ C D τ un ux0 uxx0 uxxx0 ut0 ut1 : ℝ) :
    linearHeat1DStage1Opt2 γ C D τ un ux0 uxx0 uxxx0 ut0 ut1 =
      un + γ * τ * ut1 - γ ^ 2 * τ ^ 2 * (D - 1) * ut0 -
        γ ^ 2 * τ ^ 2 * C * ((D - 1) * ux0 + C * uxx0 + D * uxxx0) := rfl

@[simp, grind =] lemma linearHeat1DStage1Opt2_apply (γ C D τ un ux0 uxx0 uxxx0 ut0 ut1 : ℝ) :
    linearHeat1DStage1Opt2 γ C D τ un ux0 uxx0 uxxx0 ut0 ut1 =
      un + γ * τ * ut1 - γ ^ 2 * τ ^ 2 * (D - 1) * ut0 -
        γ ^ 2 * τ ^ 2 * C * ((D - 1) * ux0 + C * uxx0 + D * uxxx0) := rfl

/-- Appendix A.2 Stage 2 Option 1 (algebraic rational solve). -/
noncomputable def linearHeat1DStage2Opt1 (γ α1 C D τ un u1 ux0 ux1 ut1 ut2 : ℝ) : ℝ :=
  un + (τ / (1 + τ * γ * (D - 1))) * (α1 * ut1 + γ * ut2 +
    ((1 - γ) / 2 - α1) * ((u1 - un) / (γ * τ)) - C * ((1 + γ) / 2) * (ux1 - ux0))

lemma linearHeat1DStage2Opt1_def (γ α1 C D τ un u1 ux0 ux1 ut1 ut2 : ℝ) :
    linearHeat1DStage2Opt1 γ α1 C D τ un u1 ux0 ux1 ut1 ut2 =
      un + (τ / (1 + τ * γ * (D - 1))) * (α1 * ut1 + γ * ut2 +
        ((1 - γ) / 2 - α1) * ((u1 - un) / (γ * τ)) - C * ((1 + γ) / 2) * (ux1 - ux0)) := rfl

@[simp, grind =] lemma linearHeat1DStage2Opt1_apply (γ α1 C D τ un u1 ux0 ux1 ut1 ut2 : ℝ) :
    linearHeat1DStage2Opt1 γ α1 C D τ un u1 ux0 ux1 ut1 ut2 =
      un + (τ / (1 + τ * γ * (D - 1))) * (α1 * ut1 + γ * ut2 +
        ((1 - γ) / 2 - α1) * ((u1 - un) / (γ * τ)) - C * ((1 + γ) / 2) * (ux1 - ux0)) := rfl

/-- Appendix A.2 Stage 2 Option 2 (Taylorized update). -/
noncomputable def linearHeat1DStage2Opt2 (γ α1 C D τ un u1 ux0 ux1 ut0 ut1 ut2 : ℝ) : ℝ :=
  un + α1 * τ * ut1 + γ * τ * ut2 + ((1 - γ) / 2 - α1) * ((u1 - un) / γ) -
    C * ((1 + γ) / 2) * τ * (ux1 - ux0) - γ * τ ^ 2 * (D - 1) * ((1 + γ) / 2 * ut0)

lemma linearHeat1DStage2Opt2_def (γ α1 C D τ un u1 ux0 ux1 ut0 ut1 ut2 : ℝ) :
    linearHeat1DStage2Opt2 γ α1 C D τ un u1 ux0 ux1 ut0 ut1 ut2 =
      un + α1 * τ * ut1 + γ * τ * ut2 + ((1 - γ) / 2 - α1) * ((u1 - un) / γ) -
        C * ((1 + γ) / 2) * τ * (ux1 - ux0) - γ * τ ^ 2 * (D - 1) * ((1 + γ) / 2 * ut0) := rfl

@[simp, grind =] lemma linearHeat1DStage2Opt2_apply
    (γ α1 C D τ un u1 ux0 ux1 ut0 ut1 ut2 : ℝ) :
    linearHeat1DStage2Opt2 γ α1 C D τ un u1 ux0 ux1 ut0 ut1 ut2 =
      un + α1 * τ * ut1 + γ * τ * ut2 + ((1 - γ) / 2 - α1) * ((u1 - un) / γ) -
        C * ((1 + γ) / 2) * τ * (ux1 - ux0) - γ * τ ^ 2 * (D - 1) * ((1 + γ) / 2 * ut0) := rfl

/-- Appendix A.3 Stage 3 Option 1 (algebraic rational solve). -/
noncomputable def linearHeat1DStage3Opt1
    (γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 ut1 ut2 ut3 : ℝ) : ℝ :=
  un + (τ / (1 + γ * τ * (D - 1))) *
    ((1 - α2 - (β2 - α2) * α1 / γ) * ut1 + α2 * ut2 + γ * ut3 +
      (α2 + β1 - 1 - (β2 - α2) / γ * ((1 - γ) / 2 - α1)) * ((u1 - un) / (γ * τ)) +
      (β2 - α2) / γ * ((u2 - un) / τ) - C * (ux1 - ux0))

lemma linearHeat1DStage3Opt1_def (γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 ut1 ut2 ut3 : ℝ) :
    linearHeat1DStage3Opt1 γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 ut1 ut2 ut3 =
      un + (τ / (1 + γ * τ * (D - 1))) *
        ((1 - α2 - (β2 - α2) * α1 / γ) * ut1 + α2 * ut2 + γ * ut3 +
          (α2 + β1 - 1 - (β2 - α2) / γ * ((1 - γ) / 2 - α1)) * ((u1 - un) / (γ * τ)) +
          (β2 - α2) / γ * ((u2 - un) / τ) - C * (ux1 - ux0)) := rfl

@[simp, grind =] lemma linearHeat1DStage3Opt1_apply
    (γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 ut1 ut2 ut3 : ℝ) :
    linearHeat1DStage3Opt1 γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 ut1 ut2 ut3 =
      un + (τ / (1 + γ * τ * (D - 1))) *
        ((1 - α2 - (β2 - α2) * α1 / γ) * ut1 + α2 * ut2 + γ * ut3 +
          (α2 + β1 - 1 - (β2 - α2) / γ * ((1 - γ) / 2 - α1)) * ((u1 - un) / (γ * τ)) +
          (β2 - α2) / γ * ((u2 - un) / τ) - C * (ux1 - ux0)) := rfl

/-- Appendix A.3 Stage 3 Option 2 (Taylorized update). -/
noncomputable def linearHeat1DStage3Opt2
    (γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 ut0 ut1 ut2 ut3 : ℝ) : ℝ :=
  un + (1 - α2 - (β2 - α2) * α1 / γ) * τ * ut1 + α2 * τ * ut2 + γ * τ * ut3 +
    (α2 + β1 - 1 - (β2 - α2) / γ * ((1 - γ) / 2 - α1)) * ((u1 - un) / γ) +
    (β2 - α2) / γ * (u2 - un) - C * τ * (ux1 - ux0) - γ * τ ^ 2 * (D - 1) * ut0

lemma linearHeat1DStage3Opt2_def
    (γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 ut0 ut1 ut2 ut3 : ℝ) :
    linearHeat1DStage3Opt2 γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 ut0 ut1 ut2 ut3 =
      un + (1 - α2 - (β2 - α2) * α1 / γ) * τ * ut1 + α2 * τ * ut2 + γ * τ * ut3 +
        (α2 + β1 - 1 - (β2 - α2) / γ * ((1 - γ) / 2 - α1)) * ((u1 - un) / γ) +
        (β2 - α2) / γ * (u2 - un) - C * τ * (ux1 - ux0) - γ * τ ^ 2 * (D - 1) * ut0 := rfl

@[simp, grind =] lemma linearHeat1DStage3Opt2_apply
    (γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 ut0 ut1 ut2 ut3 : ℝ) :
    linearHeat1DStage3Opt2 γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 ut0 ut1 ut2 ut3 =
      un + (1 - α2 - (β2 - α2) * α1 / γ) * τ * ut1 + α2 * τ * ut2 + γ * τ * ut3 +
        (α2 + β1 - 1 - (β2 - α2) / γ * ((1 - γ) / 2 - α1)) * ((u1 - un) / γ) +
        (β2 - α2) / γ * (u2 - un) - C * τ * (ux1 - ux0) - γ * τ ^ 2 * (D - 1) * ut0 := rfl

/-- Exact algebraic equivalence between the Stage 1 linear PDE elimination equation and Option 1
(`linearHeat1DStage1Opt1`) whenever `1 + γ * τ * (D - 1) ≠ 0`. -/
theorem linearHeat1DStage1Opt1_iff {γ C D τ un u1 ux0 uxx0 uxxx0 ut1 : ℝ}
    (hden : 1 + γ * τ * (D - 1) ≠ 0) :
    u1 - un = γ * τ * (ut1 - (D - 1) * (u1 - un)) -
        γ ^ 2 * τ ^ 2 * C * ((D - 1) * ux0 + C * uxx0 + D * uxxx0) ↔
      u1 = linearHeat1DStage1Opt1 γ C D τ un ux0 uxx0 uxxx0 ut1 := by
  rw [linearHeat1DStage1Opt1_apply]
  constructor
  · intro h
    have hmul : (1 + γ * τ * (D - 1)) * (u1 - un) =
        γ * τ * ut1 - γ ^ 2 * τ ^ 2 * C * ((D - 1) * ux0 + C * uxx0 + D * uxxx0) := by linarith
    have hdiv : u1 - un = (1 / (1 + γ * τ * (D - 1))) *
        (γ * τ * ut1 - γ ^ 2 * τ ^ 2 * C * ((D - 1) * ux0 + C * uxx0 + D * uxxx0)) := by
      field_simp [hden]; linarith
    linarith
  · intro h; rw [h]; field_simp [hden]; ring

/-- Exact algebraic equivalence between the Stage 2 linear PDE elimination equation and Option 1
(`linearHeat1DStage2Opt1`) whenever `γ ≠ 0`, `τ ≠ 0`, and `1 + τ * γ * (D - 1) ≠ 0`. -/
theorem linearHeat1DStage2Opt1_iff {γ α1 C D τ un u1 u2 ux0 ux1 ut1 ut2 : ℝ}
    (hγ : γ ≠ 0) (hτ : τ ≠ 0) (hden : 1 + τ * γ * (D - 1) ≠ 0) :
    (u2 - un) / τ = α1 * ut1 + γ * ut2 + γ * (-(D - 1)) * (u2 - un) +
        ((1 - γ) / 2 - α1) * ((u1 - un) / (γ * τ)) - C * ((1 + γ) / 2) * (ux1 - ux0) ↔
      u2 = linearHeat1DStage2Opt1 γ α1 C D τ un u1 ux0 ux1 ut1 ut2 := by
  rw [linearHeat1DStage2Opt1_apply]
  constructor
  · intro h
    have heq : u2 - un = τ * (α1 * ut1 + γ * ut2 + γ * (-(D - 1)) * (u2 - un) +
        ((1 - γ) / 2 - α1) * ((u1 - un) / (γ * τ)) - C * ((1 + γ) / 2) * (ux1 - ux0)) := by
      simpa [mul_div_cancel₀ _ hτ] using congrArg (τ * ·) h
    have hbal : (1 + τ * γ * (D - 1)) * (u2 - un) = τ * (α1 * ut1 + γ * ut2 +
        ((1 - γ) / 2 - α1) * ((u1 - un) / (γ * τ)) - C * ((1 + γ) / 2) * (ux1 - ux0)) := by
      linarith
    have hdiv : u2 - un = (τ / (1 + τ * γ * (D - 1))) * (α1 * ut1 + γ * ut2 +
        ((1 - γ) / 2 - α1) * ((u1 - un) / (γ * τ)) - C * ((1 + γ) / 2) * (ux1 - ux0)) := by
      rw [div_mul_eq_mul_div, eq_div_iff hden]; linarith
    linarith
  · intro h; rw [h]; field_simp [hγ, hτ, hden]; ring

/-- Exact algebraic equivalence between the Stage 3 linear PDE elimination equation and Option 1
(`linearHeat1DStage3Opt1`) whenever `τ ≠ 0` and `1 + γ * τ * (D - 1) ≠ 0`. -/
theorem linearHeat1DStage3Opt1_iff {γ α1 α2 β1 β2 C D τ un u1 u2 u3 ux0 ux1 ut1 ut2 ut3 : ℝ}
    (hτ : τ ≠ 0) (hden : 1 + γ * τ * (D - 1) ≠ 0) :
    (u3 - un) / τ = (1 - α2 - (β2 - α2) * α1 / γ) * ut1 + α2 * ut2 + γ * ut3 +
        γ * (-(D - 1)) * (u3 - un) +
        (α2 + β1 - 1 - (β2 - α2) / γ * ((1 - γ) / 2 - α1)) * ((u1 - un) / (γ * τ)) +
        (β2 - α2) / γ * ((u2 - un) / τ) - C * (ux1 - ux0) ↔
      u3 = linearHeat1DStage3Opt1 γ α1 α2 β1 β2 C D τ un u1 u2 ux0 ux1 ut1 ut2 ut3 := by
  rw [linearHeat1DStage3Opt1_apply]
  constructor
  · intro h
    have heq : u3 - un = τ * ((1 - α2 - (β2 - α2) * α1 / γ) * ut1 + α2 * ut2 + γ * ut3 +
        γ * (-(D - 1)) * (u3 - un) +
        (α2 + β1 - 1 - (β2 - α2) / γ * ((1 - γ) / 2 - α1)) * ((u1 - un) / (γ * τ)) +
        (β2 - α2) / γ * ((u2 - un) / τ) - C * (ux1 - ux0)) := by
      simpa [mul_div_cancel₀ _ hτ] using congrArg (τ * ·) h
    have hbal : (1 + γ * τ * (D - 1)) * (u3 - un) = τ *
        ((1 - α2 - (β2 - α2) * α1 / γ) * ut1 + α2 * ut2 + γ * ut3 +
          (α2 + β1 - 1 - (β2 - α2) / γ * ((1 - γ) / 2 - α1)) * ((u1 - un) / (γ * τ)) +
          (β2 - α2) / γ * ((u2 - un) / τ) - C * (ux1 - ux0)) := by linarith
    have hdiv : u3 - un = (τ / (1 + γ * τ * (D - 1))) *
        ((1 - α2 - (β2 - α2) * α1 / γ) * ut1 + α2 * ut2 + γ * ut3 +
          (α2 + β1 - 1 - (β2 - α2) / γ * ((1 - γ) / 2 - α1)) * ((u1 - un) / (γ * τ)) +
          (β2 - α2) / γ * ((u2 - un) / τ) - C * (ux1 - ux0)) := by
      rw [div_mul_eq_mul_div, eq_div_iff hden]; linarith
    linarith
  · intro h
    set R := (1 - α2 - (β2 - α2) * α1 / γ) * ut1 + α2 * ut2 + γ * ut3 +
      (α2 + β1 - 1 - (β2 - α2) / γ * ((1 - γ) / 2 - α1)) * ((u1 - un) / (γ * τ)) +
      (β2 - α2) / γ * ((u2 - un) / τ) - C * (ux1 - ux0)
    have h1 : u3 - un = τ * R / (1 + γ * τ * (D - 1)) := by rw [h]; ring
    have h2 : (1 + γ * τ * (D - 1)) * (u3 - un) = τ * R := by rw [h1, mul_div_cancel₀ _ hden]
    have h3 : (u3 - un) / τ = R - γ * (D - 1) * (u3 - un) := by
      rw [div_eq_iff hτ]; linear_combination h2
    dsimp only [R] at h3; rw [h3]; ring

/-- Exact correspondence between Appendix A Option 2 and Algorithms 1–2 (`k = 2`) with
`calvo3Tableau`: Stage 1 agrees identically, while Stages 2 and 3 match up to the explicit
$\mathcal{O}(\tau^3)$ reaction-derivative cross-terms dropped in `eq:IMEX_2_2-u_x` and
`eq:approx_x_n3_x_n` (and coincide identically when $D = 1$ or $C = 0$). -/
theorem linearHeat1D_alg1_alg2_eq (C D τ un ux0 uxx0 uxxx0 ut0 ut1 ut2 ut3 : ℝ) :
    let utDeriv0 : ℕ → ℝ := fun r ↦ if r = 0 then un else ut0
    let ξOp : ℕ → ℝ → ℝ → ℝ := fun _ ux u ↦ C * ux + (D - 1) * u
    let ξxOp : ℕ → ℝ → ℝ → ℝ := fun _ uxx ux ↦ C * uxx + (D - 1) * ux
    let u1Alg := alg1StageU 2 calvo3Tableau ux0 utDeriv0 ![ut0, ut1, ut2, ut3]
      (fun _ ↦ uxx0) (fun _ ↦ D * uxxx0) ξOp ξxOp τ 1
    let u2Alg := alg1StageU 2 calvo3Tableau ux0 utDeriv0 ![ut0, ut1, ut2, ut3]
      (fun _ ↦ uxx0) (fun _ ↦ D * uxxx0) ξOp ξxOp τ 2
    let u3Alg := alg1StageU 2 calvo3Tableau ux0 utDeriv0 ![ut0, ut1, ut2, ut3]
      (fun _ ↦ uxx0) (fun _ ↦ D * uxxx0) ξOp ξxOp τ 3
    let ux1 := linearHeat1DStage1Ux dirk3Nu C D τ ux0 uxx0 uxxx0
    (∀ i : Fin 4, alg2StageU 2 calvo3Tableau ux0 utDeriv0 ![ut0, ut1, ut2, ut3]
        (fun _ ↦ uxx0) (fun _ ↦ D * uxxx0) (fun _ _ ↦ D * uxxx0) ξOp ξxOp τ i =
      alg1StageU 2 calvo3Tableau ux0 utDeriv0 ![ut0, ut1, ut2, ut3]
        (fun _ ↦ uxx0) (fun _ ↦ D * uxxx0) ξOp ξxOp τ i) ∧
    u1Alg = linearHeat1DStage1Opt2 dirk3Nu C D τ un ux0 uxx0 uxxx0 ut0 ut1 ∧
    u2Alg - linearHeat1DStage2Opt2 dirk3Nu calvo3Alpha1 C D τ un u1Alg ux0 ux1 ut0 ut1 ut2 =
      -C * dirk3Nu * calvo3Alpha1 * (D - 1) * τ ^ 2 * (ux1 - ux0) ∧
    u3Alg - linearHeat1DStage3Opt2 dirk3Nu calvo3Alpha1 calvo3Alpha2 dirk3Beta1 dirk3Beta2
        C D τ un u1Alg u2Alg ux0 ux1 ut0 ut1 ut2 ut3 =
      -C * dirk3Nu * (D - 1) * τ ^ 2 *
        ((1 - calvo3Alpha2) * (ux1 - ux0) +
          calvo3Alpha2 * ((1 + dirk3Nu) / 2 * (ux1 - ux0) / dirk3Nu +
            calvo3Alpha1 * (D - 1) * τ * (ux1 - ux0))) := by
  intro utDeriv0 ξOp ξxOp u1Alg u2Alg u3Alg ux1
  have hps : ∀ j : Fin 4, j.1 ≠ 0 →
      alg1StagePsix 2 calvo3Tableau (fun _ ↦ D * uxxx0) τ j = D * uxxx0 := fun j hj ↦ by
    rw [alg1StagePsix_apply_pos (hj := hj), show 2 - 1 = 1 by rfl, algTaylor_one]
  have huh : ∀ i : Fin 4, i.1 ≠ 0 →
      alg1StageUh 2 calvo3Tableau utDeriv0 τ i = un + ut0 * (calvo3Tableau.explicit.nodes i * τ) :=
    fun i hi ↦ by
      rw [alg1StageUh_apply_pos (hi := hi), algTaylor_two]
      change (if (0 : ℕ) = 0 then un else ut0) + (if (1 : ℕ) = 0 then un else ut0) * _ = _
      simp [mul_comm]
  have hux1 : alg1StageUx 2 calvo3Tableau ux0 (fun _ ↦ uxx0) (fun _ ↦ D * uxxx0) ξxOp τ 1 =
      ux1 := by
    rw [alg1StageUx_apply_pos (i := 1) (hi := by decide),
      show Finset.univ.filter (· < (1 : Fin 4)) = {0} by decide,
      show Finset.univ.filter (· ≤ (1 : Fin 4)) = {0, 1} by decide,
      Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_singleton,
      hps 1 (by decide)]
    simp only [alg1StageUx_zero, alg1StageUxx_apply, alg1StagePsix_zero, show 2 - 1 = 1 by rfl,
      algTaylor_one, calvo3Tableau_explicit_matrix_one_zero,
      calvo3Tableau_implicit_matrix_one_zero, calvo3Tableau_implicit_matrix_one_one]
    dsimp only [ux1, ξxOp]; simp only [linearHeat1DStage1Ux_apply]; ring
  have hux2 : alg1StageUx 2 calvo3Tableau ux0 (fun _ ↦ uxx0) (fun _ ↦ D * uxxx0) ξxOp τ 2 =
      ux0 + ((1 + dirk3Nu) / 2) * (ux1 - ux0) / dirk3Nu +
        calvo3Alpha1 * (D - 1) * τ * (ux1 - ux0) := by
    rw [alg1StageUx_apply_pos (i := 2) (hi := by decide),
      show Finset.univ.filter (· < (2 : Fin 4)) = {0, 1} by decide,
      show Finset.univ.filter (· ≤ (2 : Fin 4)) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hps 1 (by decide), hps 2 (by decide)]
    simp only [alg1StageUx_zero, hux1, alg1StageUxx_apply, alg1StagePsix_zero,
      calvo3Tableau_explicit_matrix_two_zero, calvo3Tableau_explicit_matrix_two_one,
      calvo3Tableau_implicit_matrix_two_zero, calvo3Tableau_implicit_matrix_two_one,
      calvo3Tableau_implicit_matrix_two_two, show 2 - 1 = 1 by rfl, algTaylor_one]
    dsimp only [ux1, ξxOp]; simp only [linearHeat1DStage1Ux_apply]
    field_simp [dirk3Nu_ne_zero]; ring
  have hux3 : alg1StageUx 2 calvo3Tableau ux0 (fun _ ↦ uxx0) (fun _ ↦ D * uxxx0) ξxOp τ 3 =
      ux0 + τ * ((1 - calvo3Alpha2) * (C * uxx0 + (D - 1) * ux1) +
        calvo3Alpha2 * (C * uxx0 + (D - 1) * (ux0 + ((1 + dirk3Nu) / 2) * (ux1 - ux0) /
          dirk3Nu + calvo3Alpha1 * (D - 1) * τ * (ux1 - ux0))) +
        (dirk3Beta1 + dirk3Beta2 + dirk3Nu) * (D * uxxx0)) := by
    rw [alg1StageUx_apply_pos (i := 3) (hi := by decide),
      show Finset.univ.filter (· < (3 : Fin 4)) = {0, 1, 2} by decide,
      show Finset.univ.filter (· ≤ (3 : Fin 4)) = {0, 1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      hps 1 (by decide), hps 2 (by decide), hps 3 (by decide)]
    simp only [hux1, hux2, alg1StageUxx_apply, alg1StagePsix_zero,
      calvo3Tableau_explicit_matrix_three_zero, calvo3Tableau_explicit_matrix_three_one,
      calvo3Tableau_explicit_matrix_three_two, calvo3Tableau_implicit_matrix_three_zero,
      calvo3Tableau_implicit_matrix_three_one, calvo3Tableau_implicit_matrix_three_two,
      calvo3Tableau_implicit_matrix_three_three, show 2 - 1 = 1 by rfl, algTaylor_one]
    dsimp only [ξxOp]; ring
  have hu1_eq : u1Alg = un + dirk3Nu * τ * ((C * ux0 + (D - 1) * un) +
      (ut1 - (C * ux1 + (D - 1) * (un + ut0 * (dirk3Nu * τ))))) := by
    dsimp only [u1Alg]
    rw [alg1StageU_apply_pos (i := 1) (hi := by decide),
      show Finset.univ.filter (· < (1 : Fin 4)) = {0} by decide,
      show Finset.univ.filter (· ≤ (1 : Fin 4)) = {0, 1} by decide,
      Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [alg1StageXi_apply, alg1StageUx_zero, alg1StageUh_zero, hux1,
      calvo3Tableau_explicit_matrix_one_zero, calvo3Tableau_implicit_matrix_one_zero,
      calvo3Tableau_implicit_matrix_one_one]
    rw [huh 1 (by decide), calvo3Tableau_explicit_nodes_one]
    dsimp only [utDeriv0, ξOp]
    rw [show (if (0 : ℕ) = 0 then un else ut0) = un from rfl,
      show ![ut0, ut1, ut2, ut3] 0 = ut0 from rfl,
      show ![ut0, ut1, ut2, ut3] 1 = ut1 from rfl]
    ring
  have hu2_eq : u2Alg = un + τ * (((1 + dirk3Nu) / 2 - calvo3Alpha1) * (C * ux0 + (D - 1) * un) +
      calvo3Alpha1 * (C * ux1 + (D - 1) * (un + ut0 * (dirk3Nu * τ))) +
      ((1 - dirk3Nu) / 2) * (ut1 - (C * ux1 + (D - 1) * (un + ut0 * (dirk3Nu * τ)))) +
      dirk3Nu * (ut2 - (C * (ux0 + ((1 + dirk3Nu) / 2) * (ux1 - ux0) / dirk3Nu +
        calvo3Alpha1 * (D - 1) * τ * (ux1 - ux0)) +
        (D - 1) * (un + ut0 * ((1 + dirk3Nu) / 2 * τ))))) := by
    dsimp only [u2Alg]
    rw [alg1StageU_apply_pos (i := 2) (hi := by decide),
      show Finset.univ.filter (· < (2 : Fin 4)) = {0, 1} by decide,
      show Finset.univ.filter (· ≤ (2 : Fin 4)) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [alg1StageXi_apply, alg1StageUx_zero, alg1StageUh_zero, hux1, hux2,
      calvo3Tableau_explicit_matrix_two_zero, calvo3Tableau_explicit_matrix_two_one,
      calvo3Tableau_implicit_matrix_two_zero, calvo3Tableau_implicit_matrix_two_one,
      calvo3Tableau_implicit_matrix_two_two]
    rw [huh 1 (by decide), huh 2 (by decide), calvo3Tableau_explicit_nodes_one,
      calvo3Tableau_explicit_nodes_two]
    dsimp only [utDeriv0, ξOp]
    rw [show (if (0 : ℕ) = 0 then un else ut0) = un from rfl,
      show ![ut0, ut1, ut2, ut3] 0 = ut0 from rfl,
      show ![ut0, ut1, ut2, ut3] 1 = ut1 from rfl,
      show ![ut0, ut1, ut2, ut3] 2 = ut2 from rfl]
    ring
  refine ⟨fun i ↦ (alg2_eq_alg1_of_k_two_frozen calvo3Tableau ux0 utDeriv0 ![ut0, ut1, ut2, ut3]
    (fun _ ↦ uxx0) (fun _ ↦ D * uxxx0) (fun _ _ ↦ D * uxxx0) ξOp ξxOp τ
    (fun _ ↦ uxx0) (fun _ ↦ D * uxxx0) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) i).2.2.2,
    ?_, ?_, ?_⟩
  · rw [hu1_eq, linearHeat1DStage1Opt2_apply]; dsimp only [ux1]
    simp only [linearHeat1DStage1Ux_apply]; ring
  · rw [hu2_eq, linearHeat1DStage2Opt2_apply, hu1_eq]
    field_simp [dirk3Nu_ne_zero]; ring
  · have hbeta : dirk3Beta1 = 1 - dirk3Beta2 - dirk3Nu := by linarith [dirk3Beta1_add_beta2_add_nu]
    dsimp only [u3Alg]
    rw [alg1StageU_apply_pos (i := 3) (hi := by decide),
      show Finset.univ.filter (· < (3 : Fin 4)) = {0, 1, 2} by decide,
      show Finset.univ.filter (· ≤ (3 : Fin 4)) = {0, 1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [alg1StageXi_apply, alg1StageUx_zero, alg1StageUh_zero, hux1, hux2, hux3,
      calvo3Tableau_explicit_matrix_three_zero, calvo3Tableau_explicit_matrix_three_one,
      calvo3Tableau_explicit_matrix_three_two, calvo3Tableau_implicit_matrix_three_zero,
      calvo3Tableau_implicit_matrix_three_one, calvo3Tableau_implicit_matrix_three_two,
      calvo3Tableau_implicit_matrix_three_three]
    rw [huh 1 (by decide), huh 2 (by decide), huh 3 (by decide),
      calvo3Tableau_explicit_nodes_one, calvo3Tableau_explicit_nodes_two,
      calvo3Tableau_explicit_nodes_three]
    dsimp only [utDeriv0, ξOp]
    rw [show (if (0 : ℕ) = 0 then un else ut0) = un from rfl,
      show ![ut0, ut1, ut2, ut3] 0 = ut0 from rfl,
      show ![ut0, ut1, ut2, ut3] 1 = ut1 from rfl,
      show ![ut0, ut1, ut2, ut3] 2 = ut2 from rfl,
      show ![ut0, ut1, ut2, ut3] 3 = ut3 from rfl]
    rw [linearHeat1DStage3Opt2_apply, hu1_eq, hu2_eq, hbeta]
    simp only [ux1, linearHeat1DStage1Ux_apply]
    field_simp [dirk3Nu_ne_zero]; ring

/-- On `convHeat1DSol C` ($u_t = C u_x + (D - 1) u + D u_{xx}$), Option 1 agrees with Option 2
up to $\mathcal{O}(\tau^3)$ at Stage 1, and on any boundary point $x$ (`x = ±1`) the test satisfies
`IsParabolicIBVP1D`, `IsFirstOrderPDESystem1D`, $\mathcal{O}(\tau^3)$ stage accuracy with
`fdForward2`, and $\mathcal{O}(\tau^4)$ readout accuracy. -/
theorem convHeat1DSol_appendixA_readout_isBigO (C D x t₀ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    let u := convHeat1DSol C
    let ω : ℝ → ℝ := fun t ↦ u x t
    let ux0 := deriv (fun x' ↦ u x' t₀) x
    let uxx0 := iteratedDeriv 2 (fun x' ↦ u x' t₀) x
    let uxxx0 := iteratedDeriv 3 (fun x' ↦ u x' t₀) x
    let uxx : ℝ → ℝ := fun t ↦ iteratedDeriv 2 (fun x' ↦ u x' t) x
    let ψx : ℝ → ℝ := fun t ↦ D * iteratedDeriv 3 (fun x' ↦ u x' t) x
    let ξOp : ℕ → ℝ → ℝ → ℝ := fun _ uxVal uVal ↦ C * uxVal + (D - 1) * uVal
    let ξxOp : ℕ → ℝ → ℝ → ℝ := fun _ uxxVal uxVal ↦ C * uxxVal + (D - 1) * uxVal
    let ψxFD : ℝ → Fin 4 → ℝ := fun τ j ↦ D * fdForward2 (lam * τ)
      (fun x' ↦ deriv (fun y ↦ u y (t₀ + calvo3Tableau.implicit.nodes j * τ)) x') x
    IsParabolicIBVP1D (fun z ↦ -C * z) (fun q ↦ D * q) (fun z _ _ ↦ (D - 1) * z)
      (fun x' ↦ u x' 0) u (-1) 1 5 u ∧
    IsFirstOrderPDESystem1D (fun z ↦ -C * z) (fun q ↦ D * q) (fun z _ _ ↦ (D - 1) * z)
      (fun x' ↦ u x' 0) u (-1) 1 5 u (fun x' t ↦ Real.exp (-t) * Real.cos (x' + C * t)) ∧
    ((fun τ ↦ linearHeat1DStage1Opt1 dirk3Nu C D τ (ω t₀) ux0 uxx0 uxxx0
        (deriv ω (t₀ + dirk3Nu * τ)) -
      linearHeat1DStage1Opt2 dirk3Nu C D τ (ω t₀) ux0 uxx0 uxxx0
        (deriv ω t₀) (deriv ω (t₀ + dirk3Nu * τ))) =O[𝓝 0] (fun τ ↦ τ ^ 3)) ∧
    (∀ i : Fin 4, (fun τ : ℝ ↦ alg2StageU 2 calvo3Tableau ux0 (fun r ↦ iteratedDeriv r ω t₀)
        (fun j ↦ deriv ω (t₀ + calvo3Tableau.implicit.nodes j * τ))
        (fun j ↦ uxx (t₀ + calvo3Tableau.explicit.nodes j * τ)) (ψxFD τ)
        (fun j r ↦ iteratedDeriv r ψx (t₀ + calvo3Tableau.implicit.nodes j * τ)) ξOp ξxOp τ i -
      exactIMEXStageU calvo3Tableau ux0 ω uxx ψx ξOp ξxOp t₀ τ i) =O[𝓝[≠] 0]
        (fun τ ↦ τ ^ 3)) ∧
    ((fun τ ↦ ω t₀ + τ * ∑ i : Fin 4, calvo3Tableau.explicit.weights i *
          (ξOp i.1 (deriv (fun x' ↦ u x' (t₀ + calvo3Tableau.explicit.nodes i * τ)) x)
            (ω (t₀ + calvo3Tableau.explicit.nodes i * τ))) +
        τ * ∑ i : Fin 4, calvo3Tableau.implicit.weights i *
          (D * iteratedDeriv 2 (fun x' ↦ u x' (t₀ + calvo3Tableau.implicit.nodes i * τ)) x) -
        ω (t₀ + τ)) =O[𝓝 0] (fun τ ↦ τ ^ 4)) := by
  intro u ω ux0 uxx0 uxxx0 uxx ψx ξOp ξxOp ψxFD
  have hω : ContDiff ℝ 4 ω := by
    have h : ω = (fun p : ℝ × ℝ ↦ convHeat1DSol C p.1 p.2) ∘ (fun t ↦ (x, t)) := rfl
    rw [h]
    exact ((contDiff_convHeat1DSol C).of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨convHeat1DSol_isParabolicIBVP1D C D, convHeat1DSol_isFirstOrderPDESystem1D C D,
    ?_, fun i ↦ ?_, ?_⟩
  · have hden_lim : Tendsto (fun τ : ℝ ↦ 1 + dirk3Nu * τ * (D - 1)) (𝓝 0) (𝓝 1) := by
      have hc : Continuous (fun τ : ℝ ↦ 1 + dirk3Nu * τ * (D - 1)) := by fun_prop
      simpa using hc.tendsto 0
    have hnum_O : (fun τ : ℝ ↦
        (dirk3Nu * τ * deriv ω (t₀ + dirk3Nu * τ) -
          dirk3Nu ^ 2 * τ ^ 2 * C * ((D - 1) * ux0 + C * uxx0 + D * uxxx0)) -
        (1 + dirk3Nu * τ * (D - 1)) * (dirk3Nu * τ * deriv ω (t₀ + dirk3Nu * τ) -
          dirk3Nu ^ 2 * τ ^ 2 * (D - 1) * deriv ω t₀ -
          dirk3Nu ^ 2 * τ ^ 2 * C * ((D - 1) * ux0 + C * uxx0 + D * uxxx0)))
        =O[𝓝 0] (fun τ ↦ τ ^ 3) := by
      have hd1 : (fun τ : ℝ ↦ τ ^ 2 * (deriv ω (t₀ + dirk3Nu * τ) - deriv ω t₀)) =O[𝓝 0]
          (fun τ ↦ τ ^ 3) :=
        ((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ ^ 2) (𝓝 0)).mul
          (contDiff_one_sub_isBigO ((hω.of_le (by norm_num)).deriv' (n := 1)) t₀
            dirk3Nu)).congr_right fun τ ↦ by ring
      have hcomb := (hd1.const_mul_left (-(dirk3Nu ^ 2 * (D - 1)))).add
        ((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ ^ 3) (𝓝 0)).const_mul_left
          (dirk3Nu ^ 3 * (D - 1) * ((D - 1) * deriv ω t₀ + C * ((D - 1) * ux0 + C * uxx0 +
            D * uxxx0))))
      refine hcomb.congr (fun τ ↦ by ring) (fun _ ↦ by ring)
    refine (isBigO_div_one hden_lim hnum_O).congr' ?_ EventuallyEq.rfl
    filter_upwards [hden_lim (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))] with τ hτ
    have hne := den_ne_zero_of_ball hτ
    rw [linearHeat1DStage1Opt1_apply, linearHeat1DStage1Opt2_apply]
    field_simp [hne]; ring
  · exact alg2_u_convHeat1DSol_fdForward2_isBigO calvo3Tableau rfl C D x t₀ hlam i
  · refine boundary_treatment_readout_isBigO calvo3Tableau_isIMEXOrderThree.2.1
      calvo3Tableau_explicit_weights_eq_implicit hω t₀ fun τ i ↦ Or.inr ?_
    have hpde := (convHeat1DSol_solves_pde C D x (t₀ + calvo3Tableau.implicit.nodes i * τ)).deriv
    rw [((hasDerivAt_x_convHeat1DSol C x _).const_mul (-C)).deriv] at hpde
    have hd2 :
        deriv (fun y ↦ D * deriv (fun z ↦ u z (t₀ + calvo3Tableau.implicit.nodes i * τ)) y) x =
          D * iteratedDeriv 2 (fun x' ↦ u x' (t₀ + calvo3Tableau.implicit.nodes i * τ)) x := by
      rw [show (fun y ↦ D * deriv (fun z ↦ u z (t₀ + calvo3Tableau.implicit.nodes i * τ)) y) =
          D • deriv (fun z ↦ u z (t₀ + calvo3Tableau.implicit.nodes i * τ)) from rfl,
        deriv_const_smul _ (hasDerivAt_deriv_x_convHeat1DSol C x _).differentiableAt]
      simp only [smul_eq_mul, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ]
      rfl
    have hnode : calvo3Tableau.explicit.nodes i = calvo3Tableau.implicit.nodes i :=
      congrFun calvo3Tableau_hasSharedNodes i
    dsimp only [ω, u, ξOp]; rw [hd2] at hpde; rw [hnode, deriv_x_convHeat1DSol]; linarith

/-- Benchmark parameters ($C = 0.1$, $D = 2$) for Section 5.1 / Table 1: the Option 1 denominator
`1 + dirk3Nu * τ * (D - 1)` is strictly positive for all `τ ≥ 0`. -/
theorem convHeat1DSol_benchmark_den_pos {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < 1 + dirk3Nu * τ * (2 - 1 : ℝ) := by
  have h1 : 0 ≤ dirk3Nu * τ * (2 - 1 : ℝ) := mul_nonneg (mul_nonneg dirk3Nu_pos.le hτ) (by norm_num)
  linarith

end AppendixA

end Papers.arxiv_2410_02927
