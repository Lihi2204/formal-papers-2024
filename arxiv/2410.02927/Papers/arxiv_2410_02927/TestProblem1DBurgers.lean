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
# 1D Diffusive Burgers Test Problem and Appendix B (`\label{subsec:1dburgers}`, `\label{app:B}`)

Formalizes the boundary treatment specializations, test problem verification, and Stage 2 Option 1
denominator discrepancy disproof for the 1D nonlinear diffusive Burgers PDE with source term from
Section 5.2 (`\label{subsec:1dburgers}`, lines 658–718) and Appendix B (`\label{app:B}`,
lines 1021–1131) of González-Tabernero, López-Salas, Castro-Díaz, and García-Rodríguez
(`arXiv:2410.02927`).

## Main declarations

- `burgers1DXi`, `burgers1DXix`, `burgers1DStage1Ux`, `burgers1DStage1Opt1`,
  `burgers1DStage1Opt2`, `burgers1DStage1Opt1_iff`, `burgers1DStage2Num`,
  `burgers1DStage2DenExact`, `burgers1DStage2DenRepaired`, `burgers1DStage2DenUnrepaired`,
  `burgers1DStage2Opt1Exact`, `burgers1DStage2Opt1Repaired`, `burgers1DStage2Opt1Unrepaired`,
  `burgers1DStage2Opt2`, `burgers1DStage2Opt1Exact_iff`,
  `burgers1DStage2Unrepaired_erratum_tendsto`, `burgers1DStage2Unrepaired_erratum_not_isBigO`,
  `burgers1DStage3Num`, `burgers1DStage3DenExact`, `burgers1DStage3DenLine1121`,
  `burgers1DStage3Opt1Exact`, `burgers1DStage3Opt1`, `burgers1DStage3Opt2`,
  `burgers1DStage3Opt1Exact_iff`, `burgers1D_opt2_diff_identities`,
  `diffBurgers1DSol_appendixB_readout_isBigO`.

## Source correspondence

- `main.tex` (`arXiv:2410.02927`):
  - Section 5.2 (lines 658–718) and Appendix B (lines 1021–1131).

## Formalization notes

- Appendix B.2, Stage 2 Option 1 (`main.tex` line 1087): the denominator prints
  `-\gamma^2 \tau^2 (u_x^n/(\gamma\tau) + (\frac{1+\gamma}{2}-\alpha_1)\xi_x^n +
  \alpha_1 \xi_x^{n,1} + \frac{1+\gamma}{2} D u_{xxx}^n)`, inserting an extra factor `\gamma`
  on the `\tau^2` terms relative to `\gamma \tau^2`. On `diffBurgers1DSol` ($D = 2$, $x = 1$,
  $t = 0$) with `calvo3Tableau`, the literal formula violates Stage 2 PDE elimination and deviates
  from the repaired solution at `\Theta(\tau^2)`
  (`burgers1DStage2Unrepaired_erratum_tendsto`, `burgers1DStage2Unrepaired_erratum_not_isBigO`).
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

/-! ### 2. Section 5.2 & Appendix B: 1D Diffusive Burgers Equation and Stage 2 Erratum -/

section AppendixB

/-- Explicit operator $\xi(u, u_x) = -u u_x + p u$ for the 1D diffusive Burgers PDE. -/
def burgers1DXi (p ux u : ℝ) : ℝ := -u * ux + p * u
lemma burgers1DXi_def (p ux u : ℝ) : burgers1DXi p ux u = -u * ux + p * u := rfl
@[simp, grind =] lemma burgers1DXi_apply (p ux u : ℝ) :
    burgers1DXi p ux u = -u * ux + p * u := rfl

/-- Spatial derivative $\xi_x = -u_x^2 - u u_{xx} + p_x u + p u_x$ for Burgers. -/
def burgers1DXix (p px u ux uxx : ℝ) : ℝ := -(ux ^ 2) - u * uxx + px * u + p * ux
lemma burgers1DXix_def (p px u ux uxx : ℝ) :
    burgers1DXix p px u ux uxx = -(ux ^ 2) - u * uxx + px * u + p * ux := rfl
@[simp, grind =] lemma burgers1DXix_apply (p px u ux uxx : ℝ) :
    burgers1DXix p px u ux uxx = -(ux ^ 2) - u * uxx + px * u + p * ux := rfl

/-- Appendix B.1 Stage 1 spatial derivative `u_x^{n,1}` for Burgers (`eq:uxn1-general-1d`). -/
def burgers1DStage1Ux (γ D τ un ux0 uxx0 uxxx0 p0 px0 : ℝ) : ℝ :=
  ux0 + γ * τ * (burgers1DXix p0 px0 un ux0 uxx0 + D * uxxx0)
lemma burgers1DStage1Ux_def (γ D τ un ux0 uxx0 uxxx0 p0 px0 : ℝ) :
    burgers1DStage1Ux γ D τ un ux0 uxx0 uxxx0 p0 px0 =
      ux0 + γ * τ * (burgers1DXix p0 px0 un ux0 uxx0 + D * uxxx0) := rfl
@[simp, grind =] lemma burgers1DStage1Ux_apply (γ D τ un ux0 uxx0 uxxx0 p0 px0 : ℝ) :
    burgers1DStage1Ux γ D τ un ux0 uxx0 uxxx0 p0 px0 =
      ux0 + γ * τ * (burgers1DXix p0 px0 un ux0 uxx0 + D * uxxx0) := rfl

/-- Appendix B.1 Stage 1 Option 1 (exact rational solve, line 1057). -/
noncomputable def burgers1DStage1Opt1 (γ D τ un ux0 uxx0 uxxx0 p0 px0 p1 ut1 : ℝ) : ℝ :=
  (un + γ * τ * (-un * ux0 + p0 * un + ut1)) /
    (1 - γ ^ 2 * τ ^ 2 * (-p1 / (γ * τ) + ux0 / (γ * τ) - ux0 ^ 2 - un * uxx0 +
      px0 * un + p0 * ux0 + D * uxxx0))
lemma burgers1DStage1Opt1_def (γ D τ un ux0 uxx0 uxxx0 p0 px0 p1 ut1 : ℝ) :
    burgers1DStage1Opt1 γ D τ un ux0 uxx0 uxxx0 p0 px0 p1 ut1 =
      (un + γ * τ * (-un * ux0 + p0 * un + ut1)) /
        (1 - γ ^ 2 * τ ^ 2 * (-p1 / (γ * τ) + ux0 / (γ * τ) - ux0 ^ 2 - un * uxx0 +
          px0 * un + p0 * ux0 + D * uxxx0)) := rfl
@[simp, grind =] lemma burgers1DStage1Opt1_apply (γ D τ un ux0 uxx0 uxxx0 p0 px0 p1 ut1 : ℝ) :
    burgers1DStage1Opt1 γ D τ un ux0 uxx0 uxxx0 p0 px0 p1 ut1 =
      (un + γ * τ * (-un * ux0 + p0 * un + ut1)) /
        (1 - γ ^ 2 * τ ^ 2 * (-p1 / (γ * τ) + ux0 / (γ * τ) - ux0 ^ 2 - un * uxx0 +
          px0 * un + p0 * ux0 + D * uxxx0)) := rfl

/-- Appendix B.1 Stage 1 Option 2 (Taylorized update, lines 1062–1065). -/
def burgers1DStage1Opt2 (γ D τ un ux0 uxx0 uxxx0 p0 px0 p1 ut0 ut1 : ℝ) : ℝ :=
  un + γ * τ * (ut1 + p0 * un - un * ux0) +
    γ * τ * (un + γ * τ * ut0) * (-p1 + burgers1DStage1Ux γ D τ un ux0 uxx0 uxxx0 p0 px0)
lemma burgers1DStage1Opt2_def (γ D τ un ux0 uxx0 uxxx0 p0 px0 p1 ut0 ut1 : ℝ) :
    burgers1DStage1Opt2 γ D τ un ux0 uxx0 uxxx0 p0 px0 p1 ut0 ut1 =
      un + γ * τ * (ut1 + p0 * un - un * ux0) +
        γ * τ * (un + γ * τ * ut0) *
          (-p1 + burgers1DStage1Ux γ D τ un ux0 uxx0 uxxx0 p0 px0) := rfl
@[simp, grind =] lemma burgers1DStage1Opt2_apply
    (γ D τ un ux0 uxx0 uxxx0 p0 px0 p1 ut0 ut1 : ℝ) :
    burgers1DStage1Opt2 γ D τ un ux0 uxx0 uxxx0 p0 px0 p1 ut0 ut1 =
      un + γ * τ * (ut1 + p0 * un - un * ux0) +
        γ * τ * (un + γ * τ * ut0) *
          (-p1 + burgers1DStage1Ux γ D τ un ux0 uxx0 uxxx0 p0 px0) := rfl

/-- Exact algebraic equivalence between the Stage 1 Burgers PDE elimination equation (lines
1050–1051) and Option 1 (`burgers1DStage1Opt1`). -/
theorem burgers1DStage1Opt1_iff {γ D τ un u1 ux0 uxx0 uxxx0 p0 px0 p1 ut1 : ℝ}
    (hγ : γ ≠ 0) (hτ : τ ≠ 0)
    (hden : 1 - γ ^ 2 * τ ^ 2 * (-p1 / (γ * τ) + ux0 / (γ * τ) - ux0 ^ 2 - un * uxx0 +
      px0 * un + p0 * ux0 + D * uxxx0) ≠ 0) :
    u1 = un + γ * τ * (ut1 + p0 * un - un * ux0) - γ * τ * p1 * u1 +
        γ * τ * u1 * burgers1DStage1Ux γ D τ un ux0 uxx0 uxxx0 p0 px0 ↔
      u1 = burgers1DStage1Opt1 γ D τ un ux0 uxx0 uxxx0 p0 px0 p1 ut1 := by
  rw [burgers1DStage1Opt1_apply, eq_div_iff hden]
  have hid : 1 - γ ^ 2 * τ ^ 2 * (-p1 / (γ * τ) + ux0 / (γ * τ) - ux0 ^ 2 - un * uxx0 +
      px0 * un + p0 * ux0 + D * uxxx0) =
      1 + γ * τ * p1 - γ * τ * burgers1DStage1Ux γ D τ un ux0 uxx0 uxxx0 p0 px0 := by
    simp only [burgers1DStage1Ux_apply, burgers1DXix_apply]; field_simp [hγ, hτ]; ring
  rw [hid]
  constructor <;> intro h <;> linarith

/-- Appendix B.2 Stage 2 numerator (`u^n + τ [...]`). -/
noncomputable def burgers1DStage2Num (γ α1 τ un u1 ux0 p0 ut1 ut2 : ℝ) : ℝ :=
  un + τ * (α1 * ut1 + γ * ut2 + ((1 - γ) / 2 - α1) * ((u1 - un) / (γ * τ)) +
    γ * (-un * ux0 + p0 * un))
lemma burgers1DStage2Num_def (γ α1 τ un u1 ux0 p0 ut1 ut2 : ℝ) :
    burgers1DStage2Num γ α1 τ un u1 ux0 p0 ut1 ut2 =
      un + τ * (α1 * ut1 + γ * ut2 + ((1 - γ) / 2 - α1) * ((u1 - un) / (γ * τ)) +
        γ * (-un * ux0 + p0 * un)) := rfl
@[simp, grind =] lemma burgers1DStage2Num_apply (γ α1 τ un u1 ux0 p0 ut1 ut2 : ℝ) :
    burgers1DStage2Num γ α1 τ un u1 ux0 p0 ut1 ut2 =
      un + τ * (α1 * ut1 + γ * ut2 + ((1 - γ) / 2 - α1) * ((u1 - un) / (γ * τ)) +
        γ * (-un * ux0 + p0 * un)) := rfl

/-- Exact algebraic denominator for the Stage 2 Burgers equation (lines 1078–1079). -/
noncomputable def burgers1DStage2DenExact (γ τ ux0 ux1 p2 : ℝ) : ℝ :=
  1 + γ * τ * p2 - γ * τ * (ux0 + ((1 + γ) / 2) * ((ux1 - ux0) / γ))
lemma burgers1DStage2DenExact_def (γ τ ux0 ux1 p2 : ℝ) :
    burgers1DStage2DenExact γ τ ux0 ux1 p2 =
      1 + γ * τ * p2 - γ * τ * (ux0 + ((1 + γ) / 2) * ((ux1 - ux0) / γ)) := rfl
@[simp, grind =] lemma burgers1DStage2DenExact_apply (γ τ ux0 ux1 p2 : ℝ) :
    burgers1DStage2DenExact γ τ ux0 ux1 p2 =
      1 + γ * τ * p2 - γ * τ * (ux0 + ((1 + γ) / 2) * ((ux1 - ux0) / γ)) := rfl

/-- Repaired Appendix B.2 Stage 2 Option 1 denominator (`-γ τ^2` replacing `-γ^2 τ^2`). -/
noncomputable def burgers1DStage2DenRepaired (γ α1 D τ ux0 ξx0 ξx1 uxxx0 p2 : ℝ) : ℝ :=
  1 + γ * τ * p2 - γ * τ ^ 2 * (ux0 / τ + ((1 + γ) / 2 - α1) * ξx0 + α1 * ξx1 +
    ((1 + γ) / 2) * (D * uxxx0))
lemma burgers1DStage2DenRepaired_def (γ α1 D τ ux0 ξx0 ξx1 uxxx0 p2 : ℝ) :
    burgers1DStage2DenRepaired γ α1 D τ ux0 ξx0 ξx1 uxxx0 p2 =
      1 + γ * τ * p2 - γ * τ ^ 2 * (ux0 / τ + ((1 + γ) / 2 - α1) * ξx0 + α1 * ξx1 +
        ((1 + γ) / 2) * (D * uxxx0)) := rfl
@[simp, grind =] lemma burgers1DStage2DenRepaired_apply
    (γ α1 D τ ux0 ξx0 ξx1 uxxx0 p2 : ℝ) :
    burgers1DStage2DenRepaired γ α1 D τ ux0 ξx0 ξx1 uxxx0 p2 =
      1 + γ * τ * p2 - γ * τ ^ 2 * (ux0 / τ + ((1 + γ) / 2 - α1) * ξx0 + α1 * ξx1 +
        ((1 + γ) / 2) * (D * uxxx0)) := rfl

/-- Literal unrepaired Appendix B.2 Stage 2 Option 1 denominator (`main.tex` line 1087). -/
noncomputable def burgers1DStage2DenUnrepaired (γ α1 D τ ux0 ξx0 ξx1 uxxx0 p2 : ℝ) : ℝ :=
  1 + γ * τ * p2 - γ ^ 2 * τ ^ 2 * (ux0 / (γ * τ) + ((1 + γ) / 2 - α1) * ξx0 + α1 * ξx1 +
    ((1 + γ) / 2) * (D * uxxx0))
lemma burgers1DStage2DenUnrepaired_def (γ α1 D τ ux0 ξx0 ξx1 uxxx0 p2 : ℝ) :
    burgers1DStage2DenUnrepaired γ α1 D τ ux0 ξx0 ξx1 uxxx0 p2 =
      1 + γ * τ * p2 - γ ^ 2 * τ ^ 2 * (ux0 / (γ * τ) + ((1 + γ) / 2 - α1) * ξx0 + α1 * ξx1 +
        ((1 + γ) / 2) * (D * uxxx0)) := rfl
@[simp, grind =] lemma burgers1DStage2DenUnrepaired_apply
    (γ α1 D τ ux0 ξx0 ξx1 uxxx0 p2 : ℝ) :
    burgers1DStage2DenUnrepaired γ α1 D τ ux0 ξx0 ξx1 uxxx0 p2 =
      1 + γ * τ * p2 - γ ^ 2 * τ ^ 2 * (ux0 / (γ * τ) + ((1 + γ) / 2 - α1) * ξx0 + α1 * ξx1 +
        ((1 + γ) / 2) * (D * uxxx0)) := rfl

/-- Exact algebraic solution of the Stage 2 Burgers equation (lines 1078–1079). -/
noncomputable def burgers1DStage2Opt1Exact (γ α1 τ un u1 ux0 ux1 p0 p2 ut1 ut2 : ℝ) : ℝ :=
  burgers1DStage2Num γ α1 τ un u1 ux0 p0 ut1 ut2 / burgers1DStage2DenExact γ τ ux0 ux1 p2
lemma burgers1DStage2Opt1Exact_def (γ α1 τ un u1 ux0 ux1 p0 p2 ut1 ut2 : ℝ) :
    burgers1DStage2Opt1Exact γ α1 τ un u1 ux0 ux1 p0 p2 ut1 ut2 =
      burgers1DStage2Num γ α1 τ un u1 ux0 p0 ut1 ut2 /
        burgers1DStage2DenExact γ τ ux0 ux1 p2 := rfl
@[simp, grind =] lemma burgers1DStage2Opt1Exact_apply
    (γ α1 τ un u1 ux0 ux1 p0 p2 ut1 ut2 : ℝ) :
    burgers1DStage2Opt1Exact γ α1 τ un u1 ux0 ux1 p0 p2 ut1 ut2 =
      burgers1DStage2Num γ α1 τ un u1 ux0 p0 ut1 ut2 /
        burgers1DStage2DenExact γ τ ux0 ux1 p2 := rfl

/-- Repaired Appendix B.2 Stage 2 Option 1 update (`burgers1DStage2DenRepaired`). -/
noncomputable def burgers1DStage2Opt1Repaired
    (γ α1 D τ un u1 ux0 ξx0 ξx1 uxxx0 p0 p2 ut1 ut2 : ℝ) : ℝ :=
  burgers1DStage2Num γ α1 τ un u1 ux0 p0 ut1 ut2 /
    burgers1DStage2DenRepaired γ α1 D τ ux0 ξx0 ξx1 uxxx0 p2
lemma burgers1DStage2Opt1Repaired_def (γ α1 D τ un u1 ux0 ξx0 ξx1 uxxx0 p0 p2 ut1 ut2 : ℝ) :
    burgers1DStage2Opt1Repaired γ α1 D τ un u1 ux0 ξx0 ξx1 uxxx0 p0 p2 ut1 ut2 =
      burgers1DStage2Num γ α1 τ un u1 ux0 p0 ut1 ut2 /
        burgers1DStage2DenRepaired γ α1 D τ ux0 ξx0 ξx1 uxxx0 p2 := rfl
@[simp, grind =] lemma burgers1DStage2Opt1Repaired_apply
    (γ α1 D τ un u1 ux0 ξx0 ξx1 uxxx0 p0 p2 ut1 ut2 : ℝ) :
    burgers1DStage2Opt1Repaired γ α1 D τ un u1 ux0 ξx0 ξx1 uxxx0 p0 p2 ut1 ut2 =
      burgers1DStage2Num γ α1 τ un u1 ux0 p0 ut1 ut2 /
        burgers1DStage2DenRepaired γ α1 D τ ux0 ξx0 ξx1 uxxx0 p2 := rfl

/-- Literal unrepaired Appendix B.2 Stage 2 Option 1 update (`main.tex` line 1087). -/
noncomputable def burgers1DStage2Opt1Unrepaired
    (γ α1 D τ un u1 ux0 ξx0 ξx1 uxxx0 p0 p2 ut1 ut2 : ℝ) : ℝ :=
  burgers1DStage2Num γ α1 τ un u1 ux0 p0 ut1 ut2 /
    burgers1DStage2DenUnrepaired γ α1 D τ ux0 ξx0 ξx1 uxxx0 p2
lemma burgers1DStage2Opt1Unrepaired_def (γ α1 D τ un u1 ux0 ξx0 ξx1 uxxx0 p0 p2 ut1 ut2 : ℝ) :
    burgers1DStage2Opt1Unrepaired γ α1 D τ un u1 ux0 ξx0 ξx1 uxxx0 p0 p2 ut1 ut2 =
      burgers1DStage2Num γ α1 τ un u1 ux0 p0 ut1 ut2 /
        burgers1DStage2DenUnrepaired γ α1 D τ ux0 ξx0 ξx1 uxxx0 p2 := rfl
@[simp, grind =] lemma burgers1DStage2Opt1Unrepaired_apply
    (γ α1 D τ un u1 ux0 ξx0 ξx1 uxxx0 p0 p2 ut1 ut2 : ℝ) :
    burgers1DStage2Opt1Unrepaired γ α1 D τ un u1 ux0 ξx0 ξx1 uxxx0 p0 p2 ut1 ut2 =
      burgers1DStage2Num γ α1 τ un u1 ux0 p0 ut1 ut2 /
        burgers1DStage2DenUnrepaired γ α1 D τ ux0 ξx0 ξx1 uxxx0 p2 := rfl

/-- Appendix B.2 Stage 2 Option 2 (Taylorized update, lines 1092–1093). -/
noncomputable def burgers1DStage2Opt2 (γ α1 τ un u1 ux0 ux1 p0 p2 ut0 ut1 ut2 : ℝ) : ℝ :=
  burgers1DStage2Num γ α1 τ un u1 ux0 p0 ut1 ut2 +
    γ * τ * (un + (1 + γ) / 2 * τ * ut0) * (ux0 + ((1 + γ) / 2) * ((ux1 - ux0) / γ) - p2)
lemma burgers1DStage2Opt2_def (γ α1 τ un u1 ux0 ux1 p0 p2 ut0 ut1 ut2 : ℝ) :
    burgers1DStage2Opt2 γ α1 τ un u1 ux0 ux1 p0 p2 ut0 ut1 ut2 =
      burgers1DStage2Num γ α1 τ un u1 ux0 p0 ut1 ut2 +
        γ * τ * (un + (1 + γ) / 2 * τ * ut0) *
          (ux0 + ((1 + γ) / 2) * ((ux1 - ux0) / γ) - p2) := rfl
@[simp, grind =] lemma burgers1DStage2Opt2_apply
    (γ α1 τ un u1 ux0 ux1 p0 p2 ut0 ut1 ut2 : ℝ) :
    burgers1DStage2Opt2 γ α1 τ un u1 ux0 ux1 p0 p2 ut0 ut1 ut2 =
      burgers1DStage2Num γ α1 τ un u1 ux0 p0 ut1 ut2 +
        γ * τ * (un + (1 + γ) / 2 * τ * ut0) *
          (ux0 + ((1 + γ) / 2) * ((ux1 - ux0) / γ) - p2) := rfl

/-- Exact algebraic equivalence between the Stage 2 Burgers equation (lines 1078–1079) and
`burgers1DStage2Opt1Exact` whenever `γ ≠ 0`, `τ ≠ 0`, and `burgers1DStage2DenExact ≠ 0`. -/
theorem burgers1DStage2Opt1Exact_iff {γ α1 τ un u1 u2 ux0 ux1 p0 p2 ut1 ut2 : ℝ}
    (hγ : γ ≠ 0) (hτ : τ ≠ 0) (hden : burgers1DStage2DenExact γ τ ux0 ux1 p2 ≠ 0) :
    u2 = un + α1 * τ * ut1 + γ * τ * ut2 + ((1 - γ) / 2 - α1) * ((u1 - un) / γ) +
        γ * τ * (-un * ux0 + p0 * un) +
        γ * τ * u2 * (ux0 + ((1 + γ) / 2) * ((ux1 - ux0) / γ) - p2) ↔
      u2 = burgers1DStage2Opt1Exact γ α1 τ un u1 ux0 ux1 p0 p2 ut1 ut2 := by
  rw [burgers1DStage2Opt1Exact_apply, eq_div_iff hden, burgers1DStage2Num_apply,
    burgers1DStage2DenExact_apply]
  have hnum : un + τ * (α1 * ut1 + γ * ut2 + ((1 - γ) / 2 - α1) * ((u1 - un) / (γ * τ)) +
      γ * (-un * ux0 + p0 * un)) =
      un + α1 * τ * ut1 + γ * τ * ut2 + ((1 - γ) / 2 - α1) * ((u1 - un) / γ) +
        γ * τ * (-un * ux0 + p0 * un) := by
    field_simp [hγ, hτ]; ring
  rw [hnum]
  constructor <;> intro h <;> linarith

/-- **Source erratum disproof (Appendix B.2, line 1087, asymptotic limit)**: on the exact
diffusive Burgers solution `diffBurgers1DSol` ($D = 2$, $x = 1$, $t = 0$) with `calvo3Tableau`,
the difference `(burgers1DStage2Opt1Unrepaired - burgers1DStage2Opt1Exact) / τ ^ 2` converges as
`τ → 0` (`τ ≠ 0`) to a strictly positive limit
`sin 1 * dirk3Nu * (1 - dirk3Nu) * ((1 + dirk3Nu) / 2) * cos 1 > 0`. -/
theorem burgers1DStage2Unrepaired_erratum_tendsto :
    let u := diffBurgers1DSol
    let p := diffBurgers1DP 2
    let un := u 1 0
    let ux0 := deriv (fun x' ↦ u x' 0) 1
    let uxx0 := iteratedDeriv 2 (fun x' ↦ u x' 0) 1
    let uxxx0 := iteratedDeriv 3 (fun x' ↦ u x' 0) 1
    let px0 := -Real.sin 1
    let ξx0 := burgers1DXix (p 1 0) px0 un ux0 uxx0
    let u1 : ℝ → ℝ := fun τ ↦ burgers1DStage1Opt1 dirk3Nu 2 τ un ux0 uxx0 uxxx0 (p 1 0) px0
      (p 1 (dirk3Nu * τ)) (deriv (u 1) (dirk3Nu * τ))
    let ux1 : ℝ → ℝ := fun τ ↦ burgers1DStage1Ux dirk3Nu 2 τ un ux0 uxx0 uxxx0 (p 1 0) px0
    let ξx1 : ℝ → ℝ := fun τ ↦ Real.exp (-(dirk3Nu * τ)) * Real.cos 1
    let u2Unrep : ℝ → ℝ := fun τ ↦ burgers1DStage2Opt1Unrepaired dirk3Nu calvo3Alpha1 2 τ un (u1 τ)
      ux0 ξx0 (ξx1 τ) uxxx0 (p 1 0) (p 1 ((1 + dirk3Nu) / 2 * τ))
      (deriv (u 1) (dirk3Nu * τ)) (deriv (u 1) ((1 + dirk3Nu) / 2 * τ))
    let u2Exact : ℝ → ℝ := fun τ ↦ burgers1DStage2Opt1Exact dirk3Nu calvo3Alpha1 τ un (u1 τ)
      ux0 (ux1 τ) (p 1 0) (p 1 ((1 + dirk3Nu) / 2 * τ))
      (deriv (u 1) (dirk3Nu * τ)) (deriv (u 1) ((1 + dirk3Nu) / 2 * τ))
    Tendsto (fun τ ↦ (u2Unrep τ - u2Exact τ) / τ ^ 2) (𝓝[≠] 0)
      (𝓝 (Real.sin 1 * dirk3Nu * (1 - dirk3Nu) * ((1 + dirk3Nu) / 2) * Real.cos 1)) := by
  intro u p un ux0 uxx0 uxxx0 px0 ξx0 u1 ux1 ξx1 u2Unrep u2Exact
  have hun : un = Real.sin 1 := by simp [un, u, diffBurgers1DSol_apply]
  have hux0 : ux0 = Real.cos 1 := (deriv_x_diffBurgers1DSol 1 0).trans (by simp)
  have huxx0 : uxx0 = -Real.sin 1 := by
    rw [show uxx0 = iteratedDeriv 2 (fun x' ↦ diffBurgers1DSol x' 0) 1 from rfl,
      iteratedDeriv_two_x_diffBurgers1DSol]
    simp [diffBurgers1DSol_apply]
  have huxxx0 : uxxx0 = -Real.cos 1 := by
    have hu_eq : (fun x' ↦ u x' 0) = Real.sin := by
      ext x'; simp [u, diffBurgers1DSol_apply]
    rw [show uxxx0 = iteratedDeriv 3 (fun x' ↦ u x' 0) 1 from rfl, hu_eq,
      show (3 : ℕ) = 2 * 1 + 1 by rfl, Real.iteratedDeriv_odd_sin]
    simp
  have hp0 : p 1 0 = 1 + Real.cos 1 := by simp [p, diffBurgers1DP_apply]; norm_num
  have hξx0 : ξx0 = Real.cos 1 := by
    simp only [ξx0, burgers1DXix_apply, hun, hux0, huxx0, hp0, px0]
    nlinarith [Real.sin_sq_add_cos_sq 1]
  have hdut : ∀ t : ℝ, deriv (u 1) t = -u 1 t := fun t ↦
    (hasDerivAt_t_diffBurgers1DSol 1 t).deriv
  have hd1_lim : Tendsto (fun τ : ℝ ↦
      1 - dirk3Nu ^ 2 * τ ^ 2 * (-p 1 (dirk3Nu * τ) / (dirk3Nu * τ) + ux0 / (dirk3Nu * τ) -
        ux0 ^ 2 - un * uxx0 + px0 * un + p 1 0 * ux0 + 2 * uxxx0)) (𝓝[≠] 0) (𝓝 1) := by
    have hpol : Continuous fun τ : ℝ ↦ 1 + dirk3Nu * τ * p 1 (dirk3Nu * τ) - dirk3Nu * τ * ux0 -
        dirk3Nu ^ 2 * τ ^ 2 * (-(ux0 ^ 2) - un * uxx0 + px0 * un + p 1 0 * ux0 + 2 * uxxx0) := by
      dsimp only [p]; simp only [diffBurgers1DP_apply]; fun_prop
    refine ((hpol.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans (by simp)
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
    field_simp [dirk3Nu_ne_zero, hτ]; ring
  have hu1_lim : Tendsto u1 (𝓝[≠] 0) (𝓝 un) := by
    have hnum1 : Tendsto (fun τ : ℝ ↦ un + dirk3Nu * τ * (-un * ux0 + p 1 0 * un +
        deriv (u 1) (dirk3Nu * τ))) (𝓝[≠] 0) (𝓝 un) := by
      have hc : Continuous fun τ : ℝ ↦ un + dirk3Nu * τ * (-un * ux0 + p 1 0 * un +
          (-u 1 (dirk3Nu * τ))) := by
        dsimp only [u]; simp only [diffBurgers1DSol_apply]; fun_prop
      simpa [hdut] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim := hnum1.div hd1_lim one_ne_zero
    rw [div_one] at hlim
    exact hlim.congr fun _ ↦ by simp [u1, burgers1DStage1Opt1_apply]
  have hnum2_lim : Tendsto (fun τ : ℝ ↦ burgers1DStage2Num dirk3Nu calvo3Alpha1 τ un (u1 τ) ux0
      (p 1 0) (deriv (u 1) (dirk3Nu * τ)) (deriv (u 1) ((1 + dirk3Nu) / 2 * τ)))
      (𝓝[≠] 0) (𝓝 un) := by
    have hdiff1 : Tendsto (fun τ : ℝ ↦ (u1 τ - un) / (dirk3Nu * τ)) (𝓝[≠] 0) (𝓝 (-un)) := by
      have hsub : ∀ᶠ τ in 𝓝[≠] 0,
          (-un * ux0 + p 1 0 * un + deriv (u 1) (dirk3Nu * τ) +
            (-p 1 (dirk3Nu * τ) + ux0 + dirk3Nu * τ * (-(ux0 ^ 2) - un * uxx0 +
              px0 * un + p 1 0 * ux0 + 2 * uxxx0)) * u1 τ) =
          (u1 τ - un) / (dirk3Nu * τ) := by
        filter_upwards [self_mem_nhdsWithin,
          hd1_lim (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))] with τ (hτ : τ ≠ 0) hbd
        have hden_ne := den_ne_zero_of_ball hbd
        have hrel : (u1 τ = un + dirk3Nu * τ * (deriv (u 1) (dirk3Nu * τ) + p 1 0 * un -
              un * ux0) - dirk3Nu * τ * p 1 (dirk3Nu * τ) * u1 τ + dirk3Nu * τ * u1 τ *
              burgers1DStage1Ux dirk3Nu 2 τ un ux0 uxx0 uxxx0 (p 1 0) px0) :=
          (burgers1DStage1Opt1_iff dirk3Nu_ne_zero hτ hden_ne).mpr rfl
        rw [burgers1DStage1Ux_apply, burgers1DXix_apply] at hrel
        have hdiff : u1 τ - un = dirk3Nu * τ * (-un * ux0 + p 1 0 * un +
            deriv (u 1) (dirk3Nu * τ) + (-p 1 (dirk3Nu * τ) + ux0 +
              dirk3Nu * τ * (-(ux0 ^ 2) - un * uxx0 + px0 * un + p 1 0 * ux0 +
                2 * uxxx0)) * u1 τ) := by linarith
        rw [hdiff, mul_div_cancel_left₀ _ (mul_ne_zero dirk3Nu_ne_zero hτ)]
      refine Tendsto.congr' hsub ?_
      have hzero : Tendsto (fun τ : ℝ ↦ (-p 1 (dirk3Nu * τ) + ux0 +
          dirk3Nu * τ * (-(ux0 ^ 2) - un * uxx0 + px0 * un + p 1 0 * ux0 + 2 * uxxx0)) *
          u1 τ) (𝓝[≠] 0) (𝓝 ((-p 1 0 + ux0) * un)) := by
        have hp_c : Continuous fun τ : ℝ ↦ -p 1 (dirk3Nu * τ) + ux0 +
            dirk3Nu * τ * (-(ux0 ^ 2) - un * uxx0 + px0 * un + p 1 0 * ux0 + 2 * uxxx0) := by
          dsimp only [p]; simp only [diffBurgers1DP_apply]; fun_prop
        have hp_lim : Tendsto (fun τ : ℝ ↦ -p 1 (dirk3Nu * τ) + ux0 +
            dirk3Nu * τ * (-(ux0 ^ 2) - un * uxx0 + px0 * un + p 1 0 * ux0 + 2 * uxxx0))
            (𝓝[≠] 0) (𝓝 (-p 1 (dirk3Nu * 0) + ux0 +
              dirk3Nu * 0 * (-(ux0 ^ 2) - un * uxx0 + px0 * un + p 1 0 * ux0 + 2 * uxxx0))) :=
          (hp_c.tendsto 0).mono_left nhdsWithin_le_nhds
        simp only [mul_zero, add_zero, zero_mul] at hp_lim
        exact hp_lim.mul hu1_lim
      have hmain : Tendsto (fun τ : ℝ ↦ -un * ux0 + p 1 0 * un + deriv (u 1) (dirk3Nu * τ))
          (𝓝[≠] 0) (𝓝 (-un * ux0 + p 1 0 * un - un)) := by
        have hc2 : Continuous fun τ : ℝ ↦ -un * ux0 + p 1 0 * un + (-u 1 (dirk3Nu * τ)) := by
          dsimp only [u]; simp only [diffBurgers1DSol_apply]; fun_prop
        have hlim : Tendsto (fun τ : ℝ ↦ -un * ux0 + p 1 0 * un + -u 1 (dirk3Nu * τ))
            (𝓝[≠] 0) (𝓝 (-un * ux0 + p 1 0 * un + -u 1 (dirk3Nu * 0))) :=
          (hc2.tendsto 0).mono_left nhdsWithin_le_nhds
        have hc2_eq : -un * ux0 + p 1 0 * un + -u 1 (dirk3Nu * 0) =
            -un * ux0 + p 1 0 * un - un := by
          simp [un]; ring
        rw [hc2_eq] at hlim
        exact hlim.congr fun τ ↦ by simp [hdut]
      convert hmain.add hzero using 2
      ring
    have hrest : Tendsto (fun τ : ℝ ↦ calvo3Alpha1 * deriv (u 1) (dirk3Nu * τ) +
        dirk3Nu * deriv (u 1) ((1 + dirk3Nu) / 2 * τ) +
        ((1 - dirk3Nu) / 2 - calvo3Alpha1) * ((u1 τ - un) / (dirk3Nu * τ)) +
        dirk3Nu * (-un * ux0 + p 1 0 * un)) (𝓝[≠] 0)
        (𝓝 (calvo3Alpha1 * (-un) + dirk3Nu * (-un) + ((1 - dirk3Nu) / 2 - calvo3Alpha1) * (-un) +
          dirk3Nu * (-un * ux0 + p 1 0 * un))) := by
      have hc1 : Continuous fun τ : ℝ ↦ calvo3Alpha1 * (-u 1 (dirk3Nu * τ)) +
          dirk3Nu * (-u 1 ((1 + dirk3Nu) / 2 * τ)) := by
        dsimp only [u]; simp only [diffBurgers1DSol_apply]; fun_prop
      have h1 : Tendsto (fun τ : ℝ ↦ calvo3Alpha1 * deriv (u 1) (dirk3Nu * τ) +
          dirk3Nu * deriv (u 1) ((1 + dirk3Nu) / 2 * τ)) (𝓝[≠] 0)
          (𝓝 (calvo3Alpha1 * (-un) + dirk3Nu * (-un))) := by
        simpa [hdut] using (hc1.tendsto 0).mono_left nhdsWithin_le_nhds
      exact (h1.add (hdiff1.const_mul _)).add tendsto_const_nhds
    simpa [burgers1DStage2Num_apply] using
      tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hrest)
  have hde_lim : Tendsto (fun τ : ℝ ↦ burgers1DStage2DenExact dirk3Nu τ ux0 (ux1 τ)
      (p 1 ((1 + dirk3Nu) / 2 * τ))) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous fun τ : ℝ ↦ 1 + dirk3Nu * τ * p 1 ((1 + dirk3Nu) / 2 * τ) -
        dirk3Nu * τ * (ux0 + ((1 + dirk3Nu) / 2) * (τ * (ξx0 + 2 * uxxx0))) := by
      dsimp only [p]; simp only [diffBurgers1DP_apply]; fun_prop
    refine ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans (by simp)
    filter_upwards [self_mem_nhdsWithin] with τ _
    simp only [burgers1DStage2DenExact_apply, ux1, burgers1DStage1Ux_apply, ξx0]
    field_simp [dirk3Nu_ne_zero]; ring
  have hdu_lim : Tendsto (fun τ : ℝ ↦ burgers1DStage2DenUnrepaired dirk3Nu calvo3Alpha1 2 τ ux0
      ξx0 (ξx1 τ) uxxx0 (p 1 ((1 + dirk3Nu) / 2 * τ))) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous fun τ : ℝ ↦ 1 + dirk3Nu * τ * p 1 ((1 + dirk3Nu) / 2 * τ) -
        dirk3Nu * τ * ux0 - dirk3Nu ^ 2 * τ ^ 2 *
          (((1 + dirk3Nu) / 2 - calvo3Alpha1) * ξx0 + calvo3Alpha1 * ξx1 τ +
            ((1 + dirk3Nu) / 2) * (2 * uxxx0)) := by
      dsimp only [p, ξx1]; simp only [diffBurgers1DP_apply]; fun_prop
    refine ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans (by simp)
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
    simp only [burgers1DStage2DenUnrepaired_apply]
    field_simp [dirk3Nu_ne_zero, hτ]; ring
  have hddiff_lim : Tendsto (fun τ : ℝ ↦ (burgers1DStage2DenExact dirk3Nu τ ux0 (ux1 τ)
      (p 1 ((1 + dirk3Nu) / 2 * τ)) -
      burgers1DStage2DenUnrepaired dirk3Nu calvo3Alpha1 2 τ ux0 ξx0 (ξx1 τ) uxxx0
        (p 1 ((1 + dirk3Nu) / 2 * τ))) / τ ^ 2) (𝓝[≠] 0)
      (𝓝 (dirk3Nu * (1 - dirk3Nu) * ((1 + dirk3Nu) / 2) * Real.cos 1)) := by
    have hc : Continuous fun τ : ℝ ↦
        dirk3Nu * ((1 + dirk3Nu) / 2) * (ξx0 + 2 * uxxx0) * (-1) +
        dirk3Nu ^ 2 * (((1 + dirk3Nu) / 2 - calvo3Alpha1) * ξx0 + calvo3Alpha1 * ξx1 τ +
          ((1 + dirk3Nu) / 2) * (2 * uxxx0)) := by dsimp only [ξx1]; fun_prop
    have heq_lim : dirk3Nu * ((1 + dirk3Nu) / 2) * (ξx0 + 2 * uxxx0) * (-1) +
        dirk3Nu ^ 2 * (((1 + dirk3Nu) / 2 - calvo3Alpha1) * ξx0 + calvo3Alpha1 * ξx1 0 +
          ((1 + dirk3Nu) / 2) * (2 * uxxx0)) =
        dirk3Nu * (1 - dirk3Nu) * ((1 + dirk3Nu) / 2) * Real.cos 1 := by
      simp only [ξx1, mul_zero, neg_zero, Real.exp_zero, one_mul, hξx0, huxxx0]; ring
    rw [← heq_lim]
    refine ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
    simp only [burgers1DStage2DenExact_apply, burgers1DStage2DenUnrepaired_apply, ux1,
      burgers1DStage1Ux_apply, ξx0]
    field_simp [dirk3Nu_ne_zero, hτ]; ring
  have hratio : Tendsto (fun τ : ℝ ↦ (burgers1DStage2Num dirk3Nu calvo3Alpha1 τ un (u1 τ) ux0
      (p 1 0) (deriv (u 1) (dirk3Nu * τ)) (deriv (u 1) ((1 + dirk3Nu) / 2 * τ))) *
      ((burgers1DStage2DenExact dirk3Nu τ ux0 (ux1 τ) (p 1 ((1 + dirk3Nu) / 2 * τ)) -
        burgers1DStage2DenUnrepaired dirk3Nu calvo3Alpha1 2 τ ux0 ξx0 (ξx1 τ) uxxx0
          (p 1 ((1 + dirk3Nu) / 2 * τ))) / τ ^ 2) /
      (burgers1DStage2DenUnrepaired dirk3Nu calvo3Alpha1 2 τ ux0 ξx0 (ξx1 τ) uxxx0
        (p 1 ((1 + dirk3Nu) / 2 * τ)) *
       burgers1DStage2DenExact dirk3Nu τ ux0 (ux1 τ) (p 1 ((1 + dirk3Nu) / 2 * τ)))) (𝓝[≠] 0)
      (𝓝 (un * (dirk3Nu * (1 - dirk3Nu) * ((1 + dirk3Nu) / 2) * Real.cos 1) / (1 * 1))) :=
    (hnum2_lim.mul hddiff_lim).div (hdu_lim.mul hde_lim) (by norm_num)
  have heq_out : un * (dirk3Nu * (1 - dirk3Nu) * ((1 + dirk3Nu) / 2) * Real.cos 1) / (1 * 1) =
      Real.sin 1 * dirk3Nu * (1 - dirk3Nu) * ((1 + dirk3Nu) / 2) * Real.cos 1 := by
    simp only [hun]; ring
  rw [← heq_out]
  refine hratio.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    hde_lim (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2)),
    hdu_lim (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))] with τ (hτ : τ ≠ 0) hbe hbu
  have hne1 := den_ne_zero_of_ball hbe
  have hne2 := den_ne_zero_of_ball hbu
  dsimp only [u2Unrep, u2Exact]
  rw [burgers1DStage2Opt1Unrepaired_apply, burgers1DStage2Opt1Exact_apply]
  set num := burgers1DStage2Num dirk3Nu calvo3Alpha1 τ un (u1 τ) ux0 (p 1 0)
    (deriv (u 1) (dirk3Nu * τ)) (deriv (u 1) ((1 + dirk3Nu) / 2 * τ))
  set d1 := burgers1DStage2DenExact dirk3Nu τ ux0 (ux1 τ) (p 1 ((1 + dirk3Nu) / 2 * τ))
  set d2 := burgers1DStage2DenUnrepaired dirk3Nu calvo3Alpha1 2 τ ux0 ξx0 (ξx1 τ) uxxx0
    (p 1 ((1 + dirk3Nu) / 2 * τ))
  have hd1 : d1 ≠ 0 := hne1
  have hd2 : d2 ≠ 0 := hne2
  change num * ((d1 - d2) / τ ^ 2) / (d2 * d1) = (num / d2 - num / d1) / τ ^ 2
  field_simp [hd1, hd2, hτ]

/-- Corollary of `burgers1DStage2Unrepaired_erratum_tendsto`: the literal unrepaired formula of
line 1087 is not $\mathcal{O}(\tau^3)$-accurate relative to the Stage 2 PDE solution on
`diffBurgers1DSol` ($D = 2$, $x = 1$, $t = 0$). -/
theorem burgers1DStage2Unrepaired_erratum_not_isBigO :
    let u := diffBurgers1DSol
    let p := diffBurgers1DP 2
    let un := u 1 0
    let ux0 := deriv (fun x' ↦ u x' 0) 1
    let uxx0 := iteratedDeriv 2 (fun x' ↦ u x' 0) 1
    let uxxx0 := iteratedDeriv 3 (fun x' ↦ u x' 0) 1
    let px0 := -Real.sin 1
    let ξx0 := burgers1DXix (p 1 0) px0 un ux0 uxx0
    let u1 : ℝ → ℝ := fun τ ↦ burgers1DStage1Opt1 dirk3Nu 2 τ un ux0 uxx0 uxxx0 (p 1 0) px0
      (p 1 (dirk3Nu * τ)) (deriv (u 1) (dirk3Nu * τ))
    let ux1 : ℝ → ℝ := fun τ ↦ burgers1DStage1Ux dirk3Nu 2 τ un ux0 uxx0 uxxx0 (p 1 0) px0
    let ξx1 : ℝ → ℝ := fun τ ↦ Real.exp (-(dirk3Nu * τ)) * Real.cos 1
    let u2Unrep : ℝ → ℝ := fun τ ↦ burgers1DStage2Opt1Unrepaired dirk3Nu calvo3Alpha1 2 τ un (u1 τ)
      ux0 ξx0 (ξx1 τ) uxxx0 (p 1 0) (p 1 ((1 + dirk3Nu) / 2 * τ))
      (deriv (u 1) (dirk3Nu * τ)) (deriv (u 1) ((1 + dirk3Nu) / 2 * τ))
    let u2Exact : ℝ → ℝ := fun τ ↦ burgers1DStage2Opt1Exact dirk3Nu calvo3Alpha1 τ un (u1 τ)
      ux0 (ux1 τ) (p 1 0) (p 1 ((1 + dirk3Nu) / 2 * τ))
      (deriv (u 1) (dirk3Nu * τ)) (deriv (u 1) ((1 + dirk3Nu) / 2 * τ))
    ¬ (fun τ ↦ u2Unrep τ - u2Exact τ) =O[𝓝[≠] 0] (fun τ ↦ τ ^ 3) := by
  intro u p un ux0 uxx0 uxxx0 px0 ξx0 u1 ux1 ξx1 u2Unrep u2Exact hO
  have hdiv0 : Tendsto (fun τ : ℝ ↦ (u2Unrep τ - u2Exact τ) / τ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hO1 : (fun τ : ℝ ↦ (u2Unrep τ - u2Exact τ) / τ ^ 2) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
      refine (hO.mul (Asymptotics.isBigO_refl (fun τ : ℝ ↦ (τ ^ 2)⁻¹) (𝓝[≠] 0))).congr' ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with τ _; rw [div_eq_mul_inv]
      · filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
        rw [show τ ^ 3 = τ * τ ^ 2 by ring, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hτ), mul_one]
    exact hO1.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
  have huniq := tendsto_nhds_unique burgers1DStage2Unrepaired_erratum_tendsto hdiv0
  have hpos : 0 < Real.sin 1 * dirk3Nu * (1 - dirk3Nu) * ((1 + dirk3Nu) / 2) * Real.cos 1 := by
    have hsin : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    have h1mnu : 0 < 1 - dirk3Nu := by linarith [dirk3Nu_mem_Icc.2]
    have h1pnu : 0 < (1 + dirk3Nu) / 2 := by linarith [dirk3Nu_pos]
    exact mul_pos (mul_pos (mul_pos (mul_pos hsin dirk3Nu_pos) h1mnu) h1pnu) Real.cos_one_pos
  linarith

/-- Appendix B.3 Stage 3 numerator `Num` (`lines 1118–1120`). -/
noncomputable def burgers1DStage3Num
    (γ α1 α2 β1 β2 τ un u1 u2 ux0 p0 ut1 ut2 ut3 : ℝ) : ℝ :=
  (1 - α2) * ut1 + β2 * ut2 + γ * ut3 + (α2 + β1 - 1) * ((u1 - un) / (γ * τ)) +
    (β2 - α2) * ((u2 - un) / (γ * τ) - (α1 / γ) * ut1 - ut2 -
      ((1 - γ) / 2 - α1) * ((u1 - un) / (γ ^ 2 * τ))) +
    γ * (-un * ux0 + p0 * un)
lemma burgers1DStage3Num_def (γ α1 α2 β1 β2 τ un u1 u2 ux0 p0 ut1 ut2 ut3 : ℝ) :
    burgers1DStage3Num γ α1 α2 β1 β2 τ un u1 u2 ux0 p0 ut1 ut2 ut3 =
      (1 - α2) * ut1 + β2 * ut2 + γ * ut3 + (α2 + β1 - 1) * ((u1 - un) / (γ * τ)) +
        (β2 - α2) * ((u2 - un) / (γ * τ) - (α1 / γ) * ut1 - ut2 -
          ((1 - γ) / 2 - α1) * ((u1 - un) / (γ ^ 2 * τ))) +
        γ * (-un * ux0 + p0 * un) := rfl
@[simp, grind =] lemma burgers1DStage3Num_apply
    (γ α1 α2 β1 β2 τ un u1 u2 ux0 p0 ut1 ut2 ut3 : ℝ) :
    burgers1DStage3Num γ α1 α2 β1 β2 τ un u1 u2 ux0 p0 ut1 ut2 ut3 =
      (1 - α2) * ut1 + β2 * ut2 + γ * ut3 + (α2 + β1 - 1) * ((u1 - un) / (γ * τ)) +
        (β2 - α2) * ((u2 - un) / (γ * τ) - (α1 / γ) * ut1 - ut2 -
          ((1 - γ) / 2 - α1) * ((u1 - un) / (γ ^ 2 * τ))) +
        γ * (-un * ux0 + p0 * un) := rfl

/-- Exact denominator solving the Stage 3 Burgers equation (`lines 1104–1106`). -/
noncomputable def burgers1DStage3DenExact (γ τ ux0 ux1 p3 : ℝ) : ℝ :=
  1 + γ * τ * p3 - γ * τ * (ux0 + (ux1 - ux0) / γ)
lemma burgers1DStage3DenExact_def (γ τ ux0 ux1 p3 : ℝ) :
    burgers1DStage3DenExact γ τ ux0 ux1 p3 =
      1 + γ * τ * p3 - γ * τ * (ux0 + (ux1 - ux0) / γ) := rfl
@[simp, grind =] lemma burgers1DStage3DenExact_apply (γ τ ux0 ux1 p3 : ℝ) :
    burgers1DStage3DenExact γ τ ux0 ux1 p3 =
      1 + γ * τ * p3 - γ * τ * (ux0 + (ux1 - ux0) / γ) := rfl

/-- Appendix B.3 Stage 3 denominator `Den` (`line 1121`). -/
noncomputable def burgers1DStage3DenLine1121 (γ α2 D τ ux0 ξx1 ξx2 uxxx0 p3 : ℝ) : ℝ :=
  1 + γ * τ * p3 - γ * τ ^ 2 * (ux0 / τ + (1 - α2) * ξx1 + α2 * ξx2 + D * uxxx0)
lemma burgers1DStage3DenLine1121_def (γ α2 D τ ux0 ξx1 ξx2 uxxx0 p3 : ℝ) :
    burgers1DStage3DenLine1121 γ α2 D τ ux0 ξx1 ξx2 uxxx0 p3 =
      1 + γ * τ * p3 - γ * τ ^ 2 * (ux0 / τ + (1 - α2) * ξx1 + α2 * ξx2 + D * uxxx0) := rfl
@[simp, grind =] lemma burgers1DStage3DenLine1121_apply
    (γ α2 D τ ux0 ξx1 ξx2 uxxx0 p3 : ℝ) :
    burgers1DStage3DenLine1121 γ α2 D τ ux0 ξx1 ξx2 uxxx0 p3 =
      1 + γ * τ * p3 - γ * τ ^ 2 * (ux0 / τ + (1 - α2) * ξx1 + α2 * ξx2 + D * uxxx0) := rfl

/-- Exact algebraic rational solve of Stage 3 Burgers (`lines 1104–1106`). -/
noncomputable def burgers1DStage3Opt1Exact
    (γ α1 α2 β1 β2 τ un u1 u2 ux0 ux1 p0 p3 ut1 ut2 ut3 : ℝ) : ℝ :=
  (un + τ * burgers1DStage3Num γ α1 α2 β1 β2 τ un u1 u2 ux0 p0 ut1 ut2 ut3) /
    burgers1DStage3DenExact γ τ ux0 ux1 p3
lemma burgers1DStage3Opt1Exact_def
    (γ α1 α2 β1 β2 τ un u1 u2 ux0 ux1 p0 p3 ut1 ut2 ut3 : ℝ) :
    burgers1DStage3Opt1Exact γ α1 α2 β1 β2 τ un u1 u2 ux0 ux1 p0 p3 ut1 ut2 ut3 =
      (un + τ * burgers1DStage3Num γ α1 α2 β1 β2 τ un u1 u2 ux0 p0 ut1 ut2 ut3) /
        burgers1DStage3DenExact γ τ ux0 ux1 p3 := rfl
@[simp, grind =] lemma burgers1DStage3Opt1Exact_apply
    (γ α1 α2 β1 β2 τ un u1 u2 ux0 ux1 p0 p3 ut1 ut2 ut3 : ℝ) :
    burgers1DStage3Opt1Exact γ α1 α2 β1 β2 τ un u1 u2 ux0 ux1 p0 p3 ut1 ut2 ut3 =
      (un + τ * burgers1DStage3Num γ α1 α2 β1 β2 τ un u1 u2 ux0 p0 ut1 ut2 ut3) /
        burgers1DStage3DenExact γ τ ux0 ux1 p3 := rfl

/-- Appendix B.3 Stage 3 Option 1 formula (`lines 1114–1121`). -/
noncomputable def burgers1DStage3Opt1
    (γ α1 α2 β1 β2 D τ un u1 u2 ux0 ξx1 ξx2 uxxx0 p0 p3 ut1 ut2 ut3 : ℝ) : ℝ :=
  (un + τ * burgers1DStage3Num γ α1 α2 β1 β2 τ un u1 u2 ux0 p0 ut1 ut2 ut3) /
    burgers1DStage3DenLine1121 γ α2 D τ ux0 ξx1 ξx2 uxxx0 p3
lemma burgers1DStage3Opt1_def
    (γ α1 α2 β1 β2 D τ un u1 u2 ux0 ξx1 ξx2 uxxx0 p0 p3 ut1 ut2 ut3 : ℝ) :
    burgers1DStage3Opt1 γ α1 α2 β1 β2 D τ un u1 u2 ux0 ξx1 ξx2 uxxx0 p0 p3 ut1 ut2 ut3 =
      (un + τ * burgers1DStage3Num γ α1 α2 β1 β2 τ un u1 u2 ux0 p0 ut1 ut2 ut3) /
        burgers1DStage3DenLine1121 γ α2 D τ ux0 ξx1 ξx2 uxxx0 p3 := rfl
@[simp, grind =] lemma burgers1DStage3Opt1_apply
    (γ α1 α2 β1 β2 D τ un u1 u2 ux0 ξx1 ξx2 uxxx0 p0 p3 ut1 ut2 ut3 : ℝ) :
    burgers1DStage3Opt1 γ α1 α2 β1 β2 D τ un u1 u2 ux0 ξx1 ξx2 uxxx0 p0 p3 ut1 ut2 ut3 =
      (un + τ * burgers1DStage3Num γ α1 α2 β1 β2 τ un u1 u2 ux0 p0 ut1 ut2 ut3) /
        burgers1DStage3DenLine1121 γ α2 D τ ux0 ξx1 ξx2 uxxx0 p3 := rfl

/-- Appendix B.3 Stage 3 Option 2 (Taylorized update, lines 1126–1128). -/
noncomputable def burgers1DStage3Opt2
    (γ α1 α2 β1 β2 τ un u1 u2 ux0 ux1 p0 p3 ut0 ut1 ut2 ut3 : ℝ) : ℝ :=
  un + τ * burgers1DStage3Num γ α1 α2 β1 β2 τ un u1 u2 ux0 p0 ut1 ut2 ut3 +
    γ * τ * (un + τ * ut0) * (ux0 + (ux1 - ux0) / γ - p3)
lemma burgers1DStage3Opt2_def
    (γ α1 α2 β1 β2 τ un u1 u2 ux0 ux1 p0 p3 ut0 ut1 ut2 ut3 : ℝ) :
    burgers1DStage3Opt2 γ α1 α2 β1 β2 τ un u1 u2 ux0 ux1 p0 p3 ut0 ut1 ut2 ut3 =
      un + τ * burgers1DStage3Num γ α1 α2 β1 β2 τ un u1 u2 ux0 p0 ut1 ut2 ut3 +
        γ * τ * (un + τ * ut0) * (ux0 + (ux1 - ux0) / γ - p3) := rfl
@[simp, grind =] lemma burgers1DStage3Opt2_apply
    (γ α1 α2 β1 β2 τ un u1 u2 ux0 ux1 p0 p3 ut0 ut1 ut2 ut3 : ℝ) :
    burgers1DStage3Opt2 γ α1 α2 β1 β2 τ un u1 u2 ux0 ux1 p0 p3 ut0 ut1 ut2 ut3 =
      un + τ * burgers1DStage3Num γ α1 α2 β1 β2 τ un u1 u2 ux0 p0 ut1 ut2 ut3 +
        γ * τ * (un + τ * ut0) * (ux0 + (ux1 - ux0) / γ - p3) := rfl

/-- Exact algebraic equivalence between the Stage 3 Burgers equation (`lines 1104–1106`) and
`burgers1DStage3Opt1Exact`. -/
theorem burgers1DStage3Opt1Exact_iff
    {γ α1 α2 β1 β2 τ un u1 u2 u3 ux0 ux1 p0 p3 ut1 ut2 ut3 : ℝ}
    (hγ : γ ≠ 0) (hτ : τ ≠ 0) (hden : burgers1DStage3DenExact γ τ ux0 ux1 p3 ≠ 0) :
    u3 = un + (1 - α2 - (β2 - α2) * α1 / γ) * τ * ut1 + α2 * τ * ut2 + γ * τ * ut3 +
        (α2 + β1 - 1 - (β2 - α2) / γ * ((1 - γ) / 2 - α1)) * ((u1 - un) / γ) +
        (β2 - α2) / γ * (u2 - un) - γ * τ * (un * ux0 - p0 * un) +
        γ * τ * u3 * (ux0 + (ux1 - ux0) / γ - p3) ↔
      u3 = burgers1DStage3Opt1Exact γ α1 α2 β1 β2 τ un u1 u2 ux0 ux1 p0 p3 ut1 ut2 ut3 := by
  rw [burgers1DStage3Opt1Exact_apply, eq_div_iff hden, burgers1DStage3Num_apply,
    burgers1DStage3DenExact_apply]
  have hnum : un + τ * ((1 - α2) * ut1 + β2 * ut2 + γ * ut3 + (α2 + β1 - 1) * ((u1 - un) /
      (γ * τ)) + (β2 - α2) * ((u2 - un) / (γ * τ) - (α1 / γ) * ut1 - ut2 -
        ((1 - γ) / 2 - α1) * ((u1 - un) / (γ ^ 2 * τ))) + γ * (-un * ux0 + p0 * un)) =
      un + (1 - α2 - (β2 - α2) * α1 / γ) * τ * ut1 + α2 * τ * ut2 + γ * τ * ut3 +
        (α2 + β1 - 1 - (β2 - α2) / γ * ((1 - γ) / 2 - α1)) * ((u1 - un) / γ) +
        (β2 - α2) / γ * (u2 - un) - γ * τ * (un * ux0 - p0 * un) := by
    field_simp [hγ, hτ]; ring
  rw [hnum]
  constructor <;> intro h <;> linarith

/-- Section 5.2 / Appendix B verification on `diffBurgers1DSol` ($D = 2$): the solution satisfies
`IsParabolicIBVP1D` and `IsFirstOrderPDESystem1D` on `(-1, 1) × (0, 5]`, Stage 2 Repaired Option 1
and Stage 3 line 1121 Option 1 agree with the exact stage solves up to $\mathcal{O}(\tau^3)$, and
the IMEX step readout achieves $\mathcal{O}(\tau^4)$ accuracy. -/
theorem diffBurgers1DSol_appendixB_readout_isBigO (D x t₀ : ℝ) :
    let u := diffBurgers1DSol
    let p := diffBurgers1DP D
    let ω : ℝ → ℝ := fun t ↦ u x t
    let un := ω t₀
    let ux0 := deriv (fun x' ↦ u x' t₀) x
    let uxx0 := iteratedDeriv 2 (fun x' ↦ u x' t₀) x
    let uxxx0 := iteratedDeriv 3 (fun x' ↦ u x' t₀) x
    let px0 := -Real.exp (-t₀) * Real.sin x
    let ξx0 := burgers1DXix (p x t₀) px0 un ux0 uxx0
    let u1 : ℝ → ℝ := fun τ ↦ burgers1DStage1Opt1 dirk3Nu D τ un ux0 uxx0 uxxx0 (p x t₀) px0
      (p x (t₀ + dirk3Nu * τ)) (deriv ω (t₀ + dirk3Nu * τ))
    let ux1 : ℝ → ℝ := fun τ ↦ burgers1DStage1Ux dirk3Nu D τ un ux0 uxx0 uxxx0 (p x t₀) px0
    let ξx1 : ℝ → ℝ := fun τ ↦ (D - 1) * Real.exp (-(t₀ + dirk3Nu * τ)) * Real.cos x
    let ξx2 : ℝ → ℝ := fun τ ↦ (D - 1) * Real.exp (-(t₀ + (1 + dirk3Nu) / 2 * τ)) * Real.cos x
    let u2Rep : ℝ → ℝ := fun τ ↦ burgers1DStage2Opt1Repaired dirk3Nu calvo3Alpha1 D τ un (u1 τ)
      ux0 ξx0 (ξx1 τ) uxxx0 (p x t₀) (p x (t₀ + (1 + dirk3Nu) / 2 * τ))
      (deriv ω (t₀ + dirk3Nu * τ)) (deriv ω (t₀ + (1 + dirk3Nu) / 2 * τ))
    let u2Exact : ℝ → ℝ := fun τ ↦ burgers1DStage2Opt1Exact dirk3Nu calvo3Alpha1 τ un (u1 τ)
      ux0 (ux1 τ) (p x t₀) (p x (t₀ + (1 + dirk3Nu) / 2 * τ))
      (deriv ω (t₀ + dirk3Nu * τ)) (deriv ω (t₀ + (1 + dirk3Nu) / 2 * τ))
    let u3Opt1 : ℝ → ℝ := fun τ ↦ burgers1DStage3Opt1 dirk3Nu calvo3Alpha1 calvo3Alpha2
      dirk3Beta1 dirk3Beta2 D τ un (u1 τ) (u2Exact τ) ux0 (ξx1 τ) (ξx2 τ) uxxx0 (p x t₀)
      (p x (t₀ + τ)) (deriv ω (t₀ + dirk3Nu * τ)) (deriv ω (t₀ + (1 + dirk3Nu) / 2 * τ))
      (deriv ω (t₀ + τ))
    let u3Exact : ℝ → ℝ := fun τ ↦ burgers1DStage3Opt1Exact dirk3Nu calvo3Alpha1 calvo3Alpha2
      dirk3Beta1 dirk3Beta2 τ un (u1 τ) (u2Exact τ) ux0 (ux1 τ) (p x t₀) (p x (t₀ + τ))
      (deriv ω (t₀ + dirk3Nu * τ)) (deriv ω (t₀ + (1 + dirk3Nu) / 2 * τ)) (deriv ω (t₀ + τ))
    IsParabolicIBVP1D (fun z ↦ z ^ 2 / 2) (fun q ↦ D * q) (fun z x' t ↦ p x' t * z)
      (fun x' ↦ u x' 0) u (-1) 1 5 u ∧
    IsFirstOrderPDESystem1D (fun z ↦ z ^ 2 / 2) (fun q ↦ D * q) (fun z x' t ↦ p x' t * z)
      (fun x' ↦ u x' 0) u (-1) 1 5 u (fun x' t ↦ Real.exp (-t) * Real.cos x') ∧
    ((fun τ ↦ u2Rep τ - u2Exact τ) =O[𝓝[≠] 0] (fun τ ↦ τ ^ 3)) ∧
    ((fun τ ↦ u3Opt1 τ - u3Exact τ) =O[𝓝[≠] 0] (fun τ ↦ τ ^ 3)) ∧
    ((fun τ ↦ ω t₀ + τ * ∑ i : Fin 4, calvo3Tableau.explicit.weights i *
          burgers1DXi (p x (t₀ + calvo3Tableau.explicit.nodes i * τ))
            (deriv (fun x' ↦ u x' (t₀ + calvo3Tableau.explicit.nodes i * τ)) x)
            (ω (t₀ + calvo3Tableau.explicit.nodes i * τ)) +
        τ * ∑ i : Fin 4, calvo3Tableau.implicit.weights i *
          (D * iteratedDeriv 2 (fun x' ↦ u x' (t₀ + calvo3Tableau.implicit.nodes i * τ)) x) -
        ω (t₀ + τ)) =O[𝓝 0] (fun τ ↦ τ ^ 4)) := by
  intro u p ω un ux0 uxx0 uxxx0 px0 ξx0 u1 ux1 ξx1 ξx2 u2Rep u2Exact u3Opt1 u3Exact
  have hω : ContDiff ℝ 4 ω := by
    have h : ω = (fun q : ℝ × ℝ ↦ diffBurgers1DSol q.1 q.2) ∘ (fun t ↦ (x, t)) := rfl
    rw [h]
    exact (contDiff_diffBurgers1DSol.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have hun : un = Real.exp (-t₀) * Real.sin x := rfl
  have hux0 : ux0 = Real.exp (-t₀) * Real.cos x := deriv_x_diffBurgers1DSol x t₀
  have huxx0 : uxx0 = -Real.exp (-t₀) * Real.sin x := by
    rw [show uxx0 = iteratedDeriv 2 (fun x' ↦ diffBurgers1DSol x' t₀) x from rfl,
      iteratedDeriv_two_x_diffBurgers1DSol]
    simp [diffBurgers1DSol_apply]
  have hξx0 : ξx0 = (D - 1) * Real.exp (-t₀) * Real.cos x := by
    simp only [ξx0, burgers1DXix_apply, hun, hux0, huxx0, p, diffBurgers1DP_apply, px0]
    nlinarith [Real.sin_sq_add_cos_sq x, mul_self_nonneg (Real.exp (-t₀))]
  have hdut : ∀ t : ℝ, deriv ω t = -ω t := fun t ↦ (hasDerivAt_t_diffBurgers1DSol x t).deriv
  have hω_bd : ∀ c : ℝ, (fun τ ↦ deriv ω (t₀ + c * τ)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := fun c ↦ by
    have hc : Continuous fun τ ↦ -ω (t₀ + c * τ) := by
      dsimp only [ω, u]; simp only [diffBurgers1DSol_apply]; fun_prop
    simpa [hdut] using ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have hd1_lim : Tendsto (fun τ : ℝ ↦
      1 - dirk3Nu ^ 2 * τ ^ 2 * (-p x (t₀ + dirk3Nu * τ) / (dirk3Nu * τ) + ux0 / (dirk3Nu * τ) -
        ux0 ^ 2 - un * uxx0 + px0 * un + p x t₀ * ux0 + D * uxxx0)) (𝓝[≠] 0) (𝓝 1) := by
    have hpol : Continuous fun τ : ℝ ↦ 1 + dirk3Nu * τ * p x (t₀ + dirk3Nu * τ) -
        dirk3Nu * τ * ux0 - dirk3Nu ^ 2 * τ ^ 2 * (-(ux0 ^ 2) - un * uxx0 + px0 * un +
          p x t₀ * ux0 + D * uxxx0) := by
      dsimp only [p]; simp only [diffBurgers1DP_apply]; fun_prop
    refine ((hpol.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans (by simp)
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
    field_simp [dirk3Nu_ne_zero, hτ]; ring
  have hu1_O1 : u1 =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
    have hnum1 : (fun τ : ℝ ↦ un + dirk3Nu * τ * (-un * ux0 + p x t₀ * un +
        deriv ω (t₀ + dirk3Nu * τ))) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
      have ht : (fun τ : ℝ ↦ τ) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) :=
        ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
      have hun_O : (fun _ : ℝ ↦ un) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) :=
        ((continuous_const.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
      exact hun_O.add (((ht.const_mul_left dirk3Nu).mul
        ((continuous_comp_isBigO_one'' (f := fun _ ↦ -un * ux0 + p x t₀ * un) continuous_const
          t₀ 0 nhdsWithin_le_nhds).add (hω_bd dirk3Nu))).congr_right fun _ ↦ one_mul _)
    exact (isBigO_div_one hd1_lim hnum1).congr (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hdiff1_O1 : (fun τ : ℝ ↦ (u1 τ - un) / (dirk3Nu * τ)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
    have hnum_u1 : (fun τ : ℝ ↦ -un * ux0 + p x t₀ * un + deriv ω (t₀ + dirk3Nu * τ) +
        (-p x (t₀ + dirk3Nu * τ) + ux0 + dirk3Nu * τ * (-(ux0 ^ 2) - un * uxx0 +
          px0 * un + p x t₀ * ux0 + D * uxxx0)) * u1 τ) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
      have ha := (continuous_comp_isBigO_one'' (f := fun _ ↦ -un * ux0 + p x t₀ * un)
        continuous_const t₀ 0 nhdsWithin_le_nhds).add (hω_bd dirk3Nu)
      have hc : Continuous fun τ : ℝ ↦ -p x (t₀ + dirk3Nu * τ) + ux0 +
          dirk3Nu * τ * (-(ux0 ^ 2) - un * uxx0 + px0 * un + p x t₀ * ux0 + D * uxxx0) := by
        dsimp only [p]; simp only [diffBurgers1DP_apply]; fun_prop
      have hb : (fun τ : ℝ ↦ -p x (t₀ + dirk3Nu * τ) + ux0 +
          dirk3Nu * τ * (-(ux0 ^ 2) - un * uxx0 + px0 * un + p x t₀ * ux0 + D * uxxx0)) =O[𝓝[≠] 0]
          (fun _ ↦ (1 : ℝ)) :=
        ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
      exact ha.add (by simpa using hb.mul hu1_O1)
    refine hnum_u1.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin,
      hd1_lim (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))] with τ (hτ : τ ≠ 0) hbd
    have hden_ne := den_ne_zero_of_ball hbd
    have hrel : u1 τ = un + dirk3Nu * τ * (deriv ω (t₀ + dirk3Nu * τ) + p x t₀ * un - un * ux0) -
        dirk3Nu * τ * p x (t₀ + dirk3Nu * τ) * u1 τ + dirk3Nu * τ * u1 τ *
        burgers1DStage1Ux dirk3Nu D τ un ux0 uxx0 uxxx0 (p x t₀) px0 :=
      (burgers1DStage1Opt1_iff dirk3Nu_ne_zero hτ hden_ne).mpr rfl
    rw [burgers1DStage1Ux_apply, burgers1DXix_apply] at hrel
    have hdiff : u1 τ - un = dirk3Nu * τ * (-un * ux0 + p x t₀ * un +
        deriv ω (t₀ + dirk3Nu * τ) + (-p x (t₀ + dirk3Nu * τ) + ux0 +
          dirk3Nu * τ * (-(ux0 ^ 2) - un * uxx0 + px0 * un + p x t₀ * ux0 + D * uxxx0)) *
        u1 τ) := by linarith
    rw [hdiff, mul_div_cancel_left₀ _ (mul_ne_zero dirk3Nu_ne_zero hτ)]
  have hnum2_sub : (fun τ : ℝ ↦ burgers1DStage2Num dirk3Nu calvo3Alpha1 τ un (u1 τ) ux0
      (p x t₀) (deriv ω (t₀ + dirk3Nu * τ)) (deriv ω (t₀ + (1 + dirk3Nu) / 2 * τ)) - un) =O[𝓝[≠] 0]
      (fun τ ↦ τ) := by
    have hc_br : (fun τ : ℝ ↦ calvo3Alpha1 * deriv ω (t₀ + dirk3Nu * τ) +
        dirk3Nu * deriv ω (t₀ + (1 + dirk3Nu) / 2 * τ) +
        ((1 - dirk3Nu) / 2 - calvo3Alpha1) * ((u1 τ - un) / (dirk3Nu * τ)) +
        dirk3Nu * (-un * ux0 + p x t₀ * un)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) :=
      (((((hω_bd dirk3Nu).const_mul_left calvo3Alpha1).add
          ((hω_bd ((1 + dirk3Nu) / 2)).const_mul_left dirk3Nu)).add
        (hdiff1_O1.const_mul_left ((1 - dirk3Nu) / 2 - calvo3Alpha1))).add
        (continuous_comp_isBigO_one'' (f := fun _ ↦ dirk3Nu * (-un * ux0 + p x t₀ * un))
          continuous_const t₀ 0 nhdsWithin_le_nhds))
    exact ((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ) (𝓝[≠] 0)).mul hc_br).congr
      (fun _ ↦ by simp only [burgers1DStage2Num_apply]; ring) (fun _ ↦ by simp)
  have hnum2_O1 : (fun τ : ℝ ↦ burgers1DStage2Num dirk3Nu calvo3Alpha1 τ un (u1 τ) ux0
      (p x t₀) (deriv ω (t₀ + dirk3Nu * τ)) (deriv ω (t₀ + (1 + dirk3Nu) / 2 * τ)))
      =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
    have hO := hnum2_sub.trans
      ((isBigO_pow_le' (l := 𝓝[≠] 0) nhdsWithin_le_nhds (m := 0) (n := 1) (by omega)).congr
        (fun τ ↦ pow_one τ) (fun τ ↦ pow_zero τ))
    exact ((((continuous_const : Continuous fun _ : ℝ ↦ un).tendsto 0).mono_left
      nhdsWithin_le_nhds).isBigO_one ℝ |>.add hO).congr (fun _ ↦ by ring) (fun _ ↦ by simp)
  have hde2_lim : Tendsto (fun τ : ℝ ↦ burgers1DStage2DenExact dirk3Nu τ ux0 (ux1 τ)
      (p x (t₀ + (1 + dirk3Nu) / 2 * τ))) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous fun τ : ℝ ↦ 1 + dirk3Nu * τ * p x (t₀ + (1 + dirk3Nu) / 2 * τ) -
        dirk3Nu * τ * (ux0 + ((1 + dirk3Nu) / 2) * (τ * (ξx0 + D * uxxx0))) := by
      dsimp only [p]; simp only [diffBurgers1DP_apply]; fun_prop
    refine ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans (by simp)
    filter_upwards [self_mem_nhdsWithin] with τ _
    simp only [burgers1DStage2DenExact_apply, ux1, burgers1DStage1Ux_apply, ξx0]
    field_simp [dirk3Nu_ne_zero]; ring
  have hdr2_lim : Tendsto (fun τ : ℝ ↦ burgers1DStage2DenRepaired dirk3Nu calvo3Alpha1 D τ ux0
      ξx0 (ξx1 τ) uxxx0 (p x (t₀ + (1 + dirk3Nu) / 2 * τ))) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous fun τ : ℝ ↦ 1 + dirk3Nu * τ * p x (t₀ + (1 + dirk3Nu) / 2 * τ) -
        dirk3Nu * τ * ux0 - dirk3Nu * τ ^ 2 * (((1 + dirk3Nu) / 2 - calvo3Alpha1) * ξx0 +
          calvo3Alpha1 * ξx1 τ + ((1 + dirk3Nu) / 2) * (D * uxxx0)) := by
      dsimp only [p, ξx1]; simp only [diffBurgers1DP_apply]; fun_prop
    refine ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans (by simp)
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
    simp only [burgers1DStage2DenRepaired_apply]; field_simp [hτ]; ring
  refine ⟨diffBurgers1DSol_isParabolicIBVP1D D, diffBurgers1DSol_isFirstOrderPDESystem1D D,
    ?_, ?_, ?_⟩
  · have hddiff : (fun τ : ℝ ↦ burgers1DStage2DenExact dirk3Nu τ ux0 (ux1 τ)
        (p x (t₀ + (1 + dirk3Nu) / 2 * τ)) -
        burgers1DStage2DenRepaired dirk3Nu calvo3Alpha1 D τ ux0 ξx0 (ξx1 τ) uxxx0
          (p x (t₀ + (1 + dirk3Nu) / 2 * τ))) =O[𝓝[≠] 0] (fun τ ↦ τ ^ 3) := by
      have hexp : (fun τ : ℝ ↦ Real.exp (-(t₀ + dirk3Nu * τ)) - Real.exp (-t₀)) =O[𝓝[≠] 0]
          (fun τ ↦ τ) :=
        (contDiff_one_sub_isBigO (by fun_prop : ContDiff ℝ 1 fun s ↦ Real.exp (-s)) t₀
          dirk3Nu).mono nhdsWithin_le_nhds
      have hτ2 : (fun τ : ℝ ↦ dirk3Nu * τ ^ 2 * (calvo3Alpha1 * (D - 1) * Real.cos x *
          (Real.exp (-(t₀ + dirk3Nu * τ)) - Real.exp (-t₀)))) =O[𝓝[≠] 0] (fun τ ↦ τ ^ 3) :=
        (((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ ^ 2) (𝓝[≠] 0)).const_mul_left dirk3Nu).mul
          (hexp.const_mul_left (calvo3Alpha1 * (D - 1) * Real.cos x))).congr
          (fun _ ↦ by ring) (fun _ ↦ by ring)
      refine hτ2.congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
      simp only [burgers1DStage2DenExact_apply, burgers1DStage2DenRepaired_apply, ux1,
        burgers1DStage1Ux_apply, ξx0, ξx1, hξx0]
      field_simp [dirk3Nu_ne_zero, hτ]; ring
    exact isBigO_inv_sub_inv_of_tendsto hdr2_lim hde2_lim hnum2_O1 hddiff
  · have hnum3_O1 : (fun τ : ℝ ↦ un + τ * burgers1DStage3Num dirk3Nu calvo3Alpha1 calvo3Alpha2
        dirk3Beta1 dirk3Beta2 τ un (u1 τ) (u2Exact τ) ux0 (p x t₀)
        (deriv ω (t₀ + dirk3Nu * τ)) (deriv ω (t₀ + (1 + dirk3Nu) / 2 * τ)) (deriv ω (t₀ + τ)))
        =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
      have hsub2 : (fun τ : ℝ ↦ (u2Exact τ - un) / (dirk3Nu * τ)) =O[𝓝[≠] 0]
          (fun _ ↦ (1 : ℝ)) := by
        have hden_sub : (fun τ : ℝ ↦ 1 - burgers1DStage2DenExact dirk3Nu τ ux0 (ux1 τ)
            (p x (t₀ + (1 + dirk3Nu) / 2 * τ))) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
          have hc : Continuous fun τ : ℝ ↦ -dirk3Nu * p x (t₀ + (1 + dirk3Nu) / 2 * τ) +
              dirk3Nu * (ux0 + ((1 + dirk3Nu) / 2) * (τ * (ξx0 + D * uxxx0))) := by
            dsimp only [p]; simp only [diffBurgers1DP_apply]; fun_prop
          exact ((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ) (𝓝[≠] 0)).mul
            (((hc.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ)).congr
            (fun τ ↦ by
              simp only [burgers1DStage2DenExact_apply, ux1, burgers1DStage1Ux_apply]
              field_simp [dirk3Nu_ne_zero]; ring) (fun _ ↦ by simp)
        have hu2sub : (fun τ : ℝ ↦ u2Exact τ - un) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
          refine ((hnum2_sub.add (hden_sub.const_mul_left un)).mul
            (isBigO_inv_one_of_tendsto hde2_lim)).congr' ?_ (Eventually.of_forall fun _ ↦ by simp)
          filter_upwards [hde2_lim (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))]
            with τ hτ
          have hne := den_ne_zero_of_ball hτ
          dsimp only [u2Exact]
          rw [burgers1DStage2Opt1Exact_apply]
          set num := burgers1DStage2Num dirk3Nu calvo3Alpha1 τ un (u1 τ) ux0 (p x t₀)
            (deriv ω (t₀ + dirk3Nu * τ)) (deriv ω (t₀ + (1 + dirk3Nu) / 2 * τ))
          set d := burgers1DStage2DenExact dirk3Nu τ ux0 (ux1 τ)
            (p x (t₀ + (1 + dirk3Nu) / 2 * τ))
          have hd : d ≠ 0 := hne
          change ((num - un) + un * (1 - d)) * d⁻¹ = num / d - un
          field_simp [hd]; ring
        refine ((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ⁻¹) (𝓝[≠] 0)).mul
          hu2sub).const_mul_left dirk3Nu⁻¹ |>.congr' ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
          field_simp [dirk3Nu_ne_zero, hτ]
        · filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
          simp [inv_mul_cancel₀ hτ]
      have hterm1 : (fun τ : ℝ ↦ τ * ((1 - calvo3Alpha2) * deriv ω (t₀ + dirk3Nu * τ) +
          dirk3Beta2 * deriv ω (t₀ + (1 + dirk3Nu) / 2 * τ) + dirk3Nu * deriv ω (t₀ + τ) +
          (calvo3Alpha2 + dirk3Beta1 - 1) * ((u1 τ - un) / (dirk3Nu * τ)) +
          (dirk3Beta2 - calvo3Alpha2) * ((u2Exact τ - un) / (dirk3Nu * τ) -
            (calvo3Alpha1 / dirk3Nu) * deriv ω (t₀ + dirk3Nu * τ) -
            deriv ω (t₀ + (1 + dirk3Nu) / 2 * τ)) +
          dirk3Nu * (-un * ux0 + p x t₀ * un))) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
        have ht := (((continuous_id : Continuous fun τ : ℝ ↦ τ).tendsto 0).mono_left
          (@nhdsWithin_le_nhds ℝ _ 0 {0}ᶜ)).isBigO_one ℝ
        have h1 : (fun τ : ℝ ↦ (1 - calvo3Alpha2) * deriv ω (t₀ + dirk3Nu * τ) +
            dirk3Beta2 * deriv ω (t₀ + (1 + dirk3Nu) / 2 * τ) + dirk3Nu * deriv ω (t₀ + τ))
            =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) :=
          (((hω_bd dirk3Nu).const_mul_left (1 - calvo3Alpha2)).add
            ((hω_bd ((1 + dirk3Nu) / 2)).const_mul_left dirk3Beta2)).add
            (((hω_bd 1).congr_left fun _ ↦ by rw [one_mul]).const_mul_left dirk3Nu)
        have h2 := (hsub2.sub ((hω_bd dirk3Nu).const_mul_left (calvo3Alpha1 / dirk3Nu))).sub
          (hω_bd ((1 + dirk3Nu) / 2))
        have hbr : (fun τ : ℝ ↦ (1 - calvo3Alpha2) * deriv ω (t₀ + dirk3Nu * τ) +
            dirk3Beta2 * deriv ω (t₀ + (1 + dirk3Nu) / 2 * τ) + dirk3Nu * deriv ω (t₀ + τ) +
            (calvo3Alpha2 + dirk3Beta1 - 1) * ((u1 τ - un) / (dirk3Nu * τ)) +
            (dirk3Beta2 - calvo3Alpha2) * ((u2Exact τ - un) / (dirk3Nu * τ) -
              (calvo3Alpha1 / dirk3Nu) * deriv ω (t₀ + dirk3Nu * τ) -
              deriv ω (t₀ + (1 + dirk3Nu) / 2 * τ)) +
            dirk3Nu * (-un * ux0 + p x t₀ * un)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) :=
          (((h1.add (hdiff1_O1.const_mul_left (calvo3Alpha2 + dirk3Beta1 - 1))).add
              (h2.const_mul_left (dirk3Beta2 - calvo3Alpha2))).add
            (continuous_comp_isBigO_one'' (f := fun _ ↦ dirk3Nu * (-un * ux0 + p x t₀ * un))
              continuous_const t₀ 0 nhdsWithin_le_nhds))
        exact (ht.mul hbr).congr_right fun _ ↦ one_mul _
      have hterm2 : (fun τ : ℝ ↦ (dirk3Beta2 - calvo3Alpha2) * ((1 - dirk3Nu) / 2 - calvo3Alpha1) *
          ((u1 τ - un) / (dirk3Nu ^ 2))) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) :=
        (((hu1_O1.sub (continuous_comp_isBigO_one'' (f := fun _ ↦ un) continuous_const t₀ 0
          nhdsWithin_le_nhds)).const_mul_left (dirk3Nu ^ 2)⁻¹).const_mul_left
          ((dirk3Beta2 - calvo3Alpha2) * ((1 - dirk3Nu) / 2 - calvo3Alpha1))).congr_left
          fun τ ↦ by rw [div_eq_mul_inv (u1 τ - un)]; ring
      refine ((((continuous_const : Continuous fun _ : ℝ ↦ un).tendsto 0).mono_left
        nhdsWithin_le_nhds).isBigO_one ℝ |>.add hterm1 |>.sub hterm2).congr' ?_
        EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
      rw [burgers1DStage3Num_apply]; field_simp [dirk3Nu_ne_zero, hτ]; ring
    have hde3_lim : Tendsto (fun τ : ℝ ↦ burgers1DStage3DenExact dirk3Nu τ ux0 (ux1 τ)
        (p x (t₀ + τ))) (𝓝[≠] 0) (𝓝 1) := by
      have hc : Continuous fun τ : ℝ ↦ 1 + dirk3Nu * τ * p x (t₀ + τ) -
          dirk3Nu * τ * (ux0 + τ * (ξx0 + D * uxxx0)) := by
        dsimp only [p]; simp only [diffBurgers1DP_apply]; fun_prop
      refine ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans (by simp)
      filter_upwards [self_mem_nhdsWithin] with τ _
      simp only [burgers1DStage3DenExact_apply, ux1, burgers1DStage1Ux_apply, ξx0]
      field_simp [dirk3Nu_ne_zero]; ring
    have hd3_lim : Tendsto (fun τ : ℝ ↦ burgers1DStage3DenLine1121 dirk3Nu calvo3Alpha2 D τ ux0
        (ξx1 τ) (ξx2 τ) uxxx0 (p x (t₀ + τ))) (𝓝[≠] 0) (𝓝 1) := by
      have hc : Continuous fun τ : ℝ ↦ 1 + dirk3Nu * τ * p x (t₀ + τ) - dirk3Nu * τ * ux0 -
          dirk3Nu * τ ^ 2 * ((1 - calvo3Alpha2) * ξx1 τ + calvo3Alpha2 * ξx2 τ + D * uxxx0) := by
        dsimp only [p, ξx1, ξx2]; simp only [diffBurgers1DP_apply]; fun_prop
      refine ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans (by simp)
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
      simp only [burgers1DStage3DenLine1121_apply]; field_simp [hτ]; ring
    have hddiff3 : (fun τ : ℝ ↦ burgers1DStage3DenExact dirk3Nu τ ux0 (ux1 τ) (p x (t₀ + τ)) -
        burgers1DStage3DenLine1121 dirk3Nu calvo3Alpha2 D τ ux0 (ξx1 τ) (ξx2 τ) uxxx0
          (p x (t₀ + τ))) =O[𝓝[≠] 0] (fun τ ↦ τ ^ 3) := by
      have he1 : (fun τ : ℝ ↦ Real.exp (-(t₀ + dirk3Nu * τ)) - Real.exp (-t₀)) =O[𝓝[≠] 0]
          (fun τ ↦ τ) :=
        (contDiff_one_sub_isBigO (by fun_prop : ContDiff ℝ 1 fun s ↦ Real.exp (-s)) t₀
          dirk3Nu).mono nhdsWithin_le_nhds
      have he2 : (fun τ : ℝ ↦ Real.exp (-(t₀ + (1 + dirk3Nu) / 2 * τ)) - Real.exp (-t₀))
          =O[𝓝[≠] 0] (fun τ ↦ τ) :=
        (contDiff_one_sub_isBigO (by fun_prop : ContDiff ℝ 1 fun s ↦ Real.exp (-s)) t₀
          ((1 + dirk3Nu) / 2)).mono nhdsWithin_le_nhds
      have hcomb := (he1.const_mul_left ((1 - calvo3Alpha2) * (D - 1) * Real.cos x)).add
        (he2.const_mul_left (calvo3Alpha2 * (D - 1) * Real.cos x))
      have hτ2 : (fun τ : ℝ ↦ dirk3Nu * τ ^ 2 * ((1 - calvo3Alpha2) * (D - 1) * Real.cos x *
            (Real.exp (-(t₀ + dirk3Nu * τ)) - Real.exp (-t₀)) +
          calvo3Alpha2 * (D - 1) * Real.cos x *
            (Real.exp (-(t₀ + (1 + dirk3Nu) / 2 * τ)) - Real.exp (-t₀)))) =O[𝓝[≠] 0]
          (fun τ ↦ τ ^ 3) :=
        (((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ ^ 2) (𝓝[≠] 0)).const_mul_left dirk3Nu).mul
          hcomb).congr (fun _ ↦ by ring) (fun _ ↦ by ring)
      refine hτ2.congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
      simp only [burgers1DStage3DenExact_apply, burgers1DStage3DenLine1121_apply, ux1,
        burgers1DStage1Ux_apply, ξx0, ξx1, ξx2, hξx0]
      field_simp [dirk3Nu_ne_zero, hτ]; ring
    exact isBigO_inv_sub_inv_of_tendsto hd3_lim hde3_lim hnum3_O1 hddiff3
  · refine boundary_treatment_readout_isBigO calvo3Tableau_isIMEXOrderThree.2.1
      calvo3Tableau_explicit_weights_eq_implicit hω t₀ fun τ i ↦ Or.inr ?_
    have hpde := (diffBurgers1DSol_solves_pde D x (t₀ + calvo3Tableau.implicit.nodes i * τ)).deriv
    have hsq : deriv (fun y ↦ (u y (t₀ + calvo3Tableau.implicit.nodes i * τ)) ^ 2 / 2) x =
        ω (t₀ + calvo3Tableau.implicit.nodes i * τ) *
          deriv (fun x' ↦ u x' (t₀ + calvo3Tableau.implicit.nodes i * τ)) x := by
      have hd : HasDerivAt (fun y ↦ (u y (t₀ + calvo3Tableau.implicit.nodes i * τ)) ^ 2 / 2)
          (ω (t₀ + calvo3Tableau.implicit.nodes i * τ) *
            (Real.exp (-(t₀ + calvo3Tableau.implicit.nodes i * τ)) * Real.cos x)) x :=
        (((hasDerivAt_x_diffBurgers1DSol x
          (t₀ + calvo3Tableau.implicit.nodes i * τ)).pow 2).div_const 2).congr_deriv
          (by dsimp only [ω, u]; simp only [diffBurgers1DSol_apply]; ring)
      rw [hd.deriv, deriv_x_diffBurgers1DSol]
    have hd2 :
        deriv (fun y ↦ D * deriv (fun z ↦ u z (t₀ + calvo3Tableau.implicit.nodes i * τ)) y) x =
          D * iteratedDeriv 2 (fun x' ↦ u x' (t₀ + calvo3Tableau.implicit.nodes i * τ)) x := by
      rw [show (fun y ↦ D * deriv (fun z ↦ u z (t₀ + calvo3Tableau.implicit.nodes i * τ)) y) =
          D • deriv (fun z ↦ u z (t₀ + calvo3Tableau.implicit.nodes i * τ)) from rfl,
        deriv_const_smul _ (hasDerivAt_deriv_x_diffBurgers1DSol x _).differentiableAt]
      simp only [smul_eq_mul, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ]
      rfl
    have hnode : calvo3Tableau.explicit.nodes i = calvo3Tableau.implicit.nodes i :=
      congrFun calvo3Tableau_hasSharedNodes i
    rw [hsq, hd2] at hpde
    dsimp only [ω, u, burgers1DXi]
    rw [hnode]
    linarith

/-- Exact residual identities between the Stage 1–3 Appendix B Option 2 Taylorized formulas and
the Option 1 rational solutions: whenever each stage satisfies its Option 1 equation, the difference
from Option 2 factors through `τ * (u^{n,i} - (u^n + c_i τ u_t^n))`, confirming
$\mathcal{O}(\tau^3)$ agreement. -/
theorem burgers1D_opt2_diff_identities
    {γ α1 α2 β1 β2 D τ un u1 u2 u3 ux0 ux1 uxx0 uxxx0 p0 px0 p1 p2 p3 ut0 ut1 ut2 ut3 : ℝ}
    (hγ : γ ≠ 0) (hτ : τ ≠ 0)
    (hd1 : 1 - γ ^ 2 * τ ^ 2 * (-p1 / (γ * τ) + ux0 / (γ * τ) - ux0 ^ 2 - un * uxx0 +
      px0 * un + p0 * ux0 + D * uxxx0) ≠ 0)
    (hd2 : burgers1DStage2DenExact γ τ ux0 ux1 p2 ≠ 0)
    (hd3 : burgers1DStage3DenExact γ τ ux0 ux1 p3 ≠ 0)
    (hu1 : u1 = burgers1DStage1Opt1 γ D τ un ux0 uxx0 uxxx0 p0 px0 p1 ut1)
    (hu2 : u2 = burgers1DStage2Opt1Exact γ α1 τ un u1 ux0 ux1 p0 p2 ut1 ut2)
    (hu3 : u3 = burgers1DStage3Opt1Exact γ α1 α2 β1 β2 τ un u1 u2 ux0 ux1 p0 p3 ut1 ut2 ut3) :
    u1 - burgers1DStage1Opt2 γ D τ un ux0 uxx0 uxxx0 p0 px0 p1 ut0 ut1 =
      γ * τ * (u1 - (un + γ * τ * ut0)) *
        (-p1 + burgers1DStage1Ux γ D τ un ux0 uxx0 uxxx0 p0 px0) ∧
    u2 - burgers1DStage2Opt2 γ α1 τ un u1 ux0 ux1 p0 p2 ut0 ut1 ut2 =
      γ * τ * (u2 - (un + (1 + γ) / 2 * τ * ut0)) *
        (ux0 + ((1 + γ) / 2) * ((ux1 - ux0) / γ) - p2) ∧
    u3 - burgers1DStage3Opt2 γ α1 α2 β1 β2 τ un u1 u2 ux0 ux1 p0 p3 ut0 ut1 ut2 ut3 =
      γ * τ * (u3 - (un + τ * ut0)) * (ux0 + (ux1 - ux0) / γ - p3) := by
  have heq1 := (burgers1DStage1Opt1_iff hγ hτ hd1).mpr hu1
  have heq2 := (burgers1DStage2Opt1Exact_iff hγ hτ hd2).mpr hu2
  have heq3 := (burgers1DStage3Opt1Exact_iff hγ hτ hd3).mpr hu3
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [heq1, burgers1DStage1Opt2_apply]
    ring
  · conv_lhs => rw [heq2, burgers1DStage2Opt2_apply, burgers1DStage2Num_apply]
    field_simp [hγ, hτ]; ring
  · conv_lhs => rw [heq3, burgers1DStage3Opt2_apply, burgers1DStage3Num_apply]
    field_simp [hγ, hτ]; ring

end AppendixB

end Papers.arxiv_2410_02927
