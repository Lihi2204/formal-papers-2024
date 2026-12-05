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

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Order.IntermediateValue

/-!
# Thomas Cyclically Symmetric Dynamical System: Symmetries, Equilibria, and Linearization

Foundational definitions and analytical properties of Thomas' cyclically symmetric system from §§1–2
of Idan Sorin and Michael Tulchinsky, *Infinite Bifurcations in Thomas system* (*Thomas Attractor*),
`arXiv:2408.09525v1`:

1. **System (1) and smoothness**: `thomasField` and `thomasParamField`, coordinate formulas, and
   $C^\infty$ regularity on $\mathbb{R}^3$ (`Fin 3 → ℝ`) and $\mathbb{R} \times \mathbb{R}^3$.
2. **Cyclic and reflection symmetries**: `cyclicPerm` ($\sigma(x, y, z) = (y, z, x)$), equivariance
   $F_b(\sigma u) = \sigma(F_b u)$, odd symmetry $F_b(-u) = -F_b(u)$, and diagonal embedding
   `thomasDiag` ($(x^*, x^*, x^*)$) solving $b x^* = \sin x^*$ (`Eq. (2)`).
3. **Equilibrium discrepancy repair (`main.tex:61`)**:
   - Counterexamples showing non-diagonal fixed points exist both at $b = 0$ (e.g. $(\pi, 0, 0)$)
     and for every $b \in (0, \pi^{-1}]$ (in particular $b = 1 / 5 > 0$).
   - Sharp repairs: (a) for all $b \ge 1$, every fixed point on $\mathbb{R}^3$ is $0$ (hence
     diagonal), and (b) for all $b \in \mathbb{R}$, $\sigma$-invariant fixed points are precisely
     the diagonal solutions of $b x^* = \sin x^*$.
4. **Jacobian, higher Fréchet derivatives, circulant form, and eigenvalues (`Eqs. (3)–(4)`)**:
   `thomasJacobian`, bridge to `fderiv` and `Dynamics.coordJacobianMatrix`, explicit second and
   third Fréchet derivatives `iteratedFDeriv ℝ 2` and `iteratedFDeriv ℝ 3`, circulant form
   `Matrix.circulant ![-b, 0, Real.cos x]` at `thomasDiag x`, characteristic polynomial
   $(X + b)^3 - c^3$, and exact complex eigenvalues $\lambda_0 = c - b$ and
   $\lambda_{1,2} = -(b + c / 2) \pm i \frac{\sqrt{3}}{2} c$.

## Main declarations

- `Papers.arxiv_2408_09525.thomasField`, `Papers.arxiv_2408_09525.thomasParamField`
- `Papers.arxiv_2408_09525.cyclicPerm`, `Papers.arxiv_2408_09525.thomasDiag`
- `Papers.arxiv_2408_09525.thomasField_cyclicPerm`, `Papers.arxiv_2408_09525.thomasField_neg`
- `Papers.arxiv_2408_09525.thomasField_thomasDiag_eq_zero_iff`
- `Papers.arxiv_2408_09525.exists_nonDiagonal_equilibrium_of_pos_le_inv_pi`,
  `Papers.arxiv_2408_09525.not_forall_equilibrium_diagonal_of_pos`,
  `Papers.arxiv_2408_09525.eq_zero_of_thomasField_eq_zero_of_one_le`,
  `Papers.arxiv_2408_09525.thomasField_eq_zero_and_cyclicPerm_iff`
- `Papers.arxiv_2408_09525.thomasJacobian`, `Papers.arxiv_2408_09525.hasFDerivAt_thomasField`,
  `Papers.arxiv_2408_09525.iteratedFDeriv_two_thomasField_apply`,
  `Papers.arxiv_2408_09525.iteratedFDeriv_three_thomasField_apply`
- `Papers.arxiv_2408_09525.thomasJacobian_thomasDiag_eq_circulant`,
  `Papers.arxiv_2408_09525.charpoly_thomasJacobian_thomasDiag`,
  `Papers.arxiv_2408_09525.thomasEig0`, `Papers.arxiv_2408_09525.thomasEig1`,
  `Papers.arxiv_2408_09525.thomasEig2`,
  `Papers.arxiv_2408_09525.aeval_charpoly_thomasJacobian_thomasDiag_eq_zero_iff`

## Source correspondence

- `main.tex` (`arXiv:2408.09525v1`):
  - `Eq. (1)` (`main.tex:39–47`): `thomasField`, `thomasParamField`, `contDiff_thomasField`.
  - `§2`, `Eq. (2)` (`main.tex:61–63`): `cyclicPerm`, `thomasDiag`, `thomasField_cyclicPerm`,
    `thomasField_neg`, `thomasField_thomasDiag_eq_zero_iff`,
    `exists_nonDiagonal_equilibrium_of_pos_le_inv_pi`, `not_forall_equilibrium_diagonal_of_pos`,
    `eq_zero_of_thomasField_eq_zero_of_one_le`, `thomasField_eq_zero_and_cyclicPerm_iff`.
  - `§2`, Jacobian & `Eqs. (3)–(4)` (`main.tex:64–88`): `thomasJacobian`, `hasFDerivAt_thomasField`,
    `thomasJacobian_thomasDiag_eq_circulant`, `charpoly_thomasJacobian_thomasDiag`,
    `thomasEig0`, `thomasEig1`, `thomasEig2`,
    `aeval_charpoly_thomasJacobian_thomasDiag_eq_zero_iff`.

## Formalization Notes

In `main.tex:61` (`arXiv:2408.09525v1`), cyclic equivariance of System (1) is used to infer that
every fixed point has the diagonal form `(x*, x*, x*)`. While cyclic equivariance preserves the set
of fixed points, individual fixed points need not be fixed by the cyclic permutation when `b < 1`:
`exists_nonDiagonal_equilibrium_of_pos_le_inv_pi` and `not_forall_equilibrium_diagonal_of_pos`
exhibit non-diagonal fixed points for all `0 < b ≤ π⁻¹` (e.g. `b = 1 / 5`) as well as at `b = 0`.
The sharp statements are `eq_zero_of_thomasField_eq_zero_of_one_le` (for `b ≥ 1`, the unique fixed
point on `ℝ³` is `0`, which is diagonal) and `thomasField_eq_zero_and_cyclicPerm_iff` (for any
`b : ℝ`, cyclic-invariant fixed points are precisely the diagonal solutions of `b * x* = sin x*`).
See `README.md#formalization-notes`.
-/

public section

open PaperLib
open Filter Matrix Polynomial Set Topology
open scoped ContDiff

namespace Papers.arxiv_2408_09525

/-! ### 1. System (1), Smoothness, Symmetries, and Diagonal Equilibria -/

/-- Thomas' cyclically symmetric vector field
`F_b(x, y, z) = (sin y - b x, sin z - b y, sin x - b z)` on `Fin 3 → ℝ`
(`Eq. (1)`, `main.tex:39–46`). -/
noncomputable def thomasField (b : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ Real.sin (u (i + 1)) - b * u i

theorem thomasField_def (b : ℝ) (u : Fin 3 → ℝ) :
    thomasField b u = fun i ↦ Real.sin (u (i + 1)) - b * u i := by rfl

@[simp, grind =]
theorem thomasField_apply (b : ℝ) (u : Fin 3 → ℝ) (i : Fin 3) :
    thomasField b u i = Real.sin (u (i + 1)) - b * u i := by rfl

theorem thomasField_apply_zero (b : ℝ) (u : Fin 3 → ℝ) :
    thomasField b u 0 = Real.sin (u 1) - b * u 0 := by rfl

theorem thomasField_apply_one (b : ℝ) (u : Fin 3 → ℝ) :
    thomasField b u 1 = Real.sin (u 2) - b * u 1 := by rfl

theorem thomasField_apply_two (b : ℝ) (u : Fin 3 → ℝ) :
    thomasField b u 2 = Real.sin (u 0) - b * u 2 := by rfl

@[simp]
theorem thomasField_zero_vec (b : ℝ) : thomasField b 0 = 0 := by
  ext i; simp

/-- Parameterized Thomas vector field `(b, u) ↦ thomasField b u` on `ℝ × (Fin 3 → ℝ)`. -/
noncomputable def thomasParamField (p : ℝ × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  thomasField p.1 p.2

theorem thomasParamField_def (p : ℝ × (Fin 3 → ℝ)) :
    thomasParamField p = thomasField p.1 p.2 := by rfl

@[simp, grind =]
theorem thomasParamField_apply (b : ℝ) (u : Fin 3 → ℝ) :
    thomasParamField (b, u) = thomasField b u := by rfl

/-- `thomasField b` is $C^\infty$ on `Fin 3 → ℝ`. -/
theorem contDiff_thomasField (b : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (thomasField b) := by
  rw [contDiff_pi]
  intro i
  change ContDiff ℝ n fun u : Fin 3 → ℝ ↦ Real.sin (u (i + 1)) - b * u i
  fun_prop

/-- `thomasParamField` is jointly $C^\infty$ on `ℝ × (Fin 3 → ℝ)`. -/
theorem contDiff_thomasParamField {n : ℕ∞ω} : ContDiff ℝ n thomasParamField := by
  rw [contDiff_pi]
  intro i
  change ContDiff ℝ n fun p : ℝ × (Fin 3 → ℝ) ↦ Real.sin (p.2 (i + 1)) - p.1 * p.2 i
  fun_prop

/-- Cyclic coordinate permutation `σ(x, y, z) = (y, z, x)` on `Fin 3 → ℝ` (`main.tex:61`). -/
def cyclicPerm (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ u (i + 1)

theorem cyclicPerm_def (u : Fin 3 → ℝ) : cyclicPerm u = fun i ↦ u (i + 1) := by rfl

@[simp, grind =]
theorem cyclicPerm_apply (u : Fin 3 → ℝ) (i : Fin 3) : cyclicPerm u i = u (i + 1) := by rfl

@[simp]
theorem cyclicPerm_zero : cyclicPerm 0 = 0 := by rfl

theorem cyclicPerm_cubed (u : Fin 3 → ℝ) :
    cyclicPerm (cyclicPerm (cyclicPerm u)) = u := by
  ext i; fin_cases i <;> rfl

/-- Cyclic equivariance of System (1) (`main.tex:61`): `F_b(σ u) = σ(F_b u)`. -/
theorem thomasField_cyclicPerm (b : ℝ) (u : Fin 3 → ℝ) :
    thomasField b (cyclicPerm u) = cyclicPerm (thomasField b u) := by
  ext i; simp [add_assoc]

/-- The set of equilibria of `thomasField b` is invariant under `cyclicPerm`. -/
theorem thomasField_eq_zero_cyclicPerm {b : ℝ} {u : Fin 3 → ℝ} (hu : thomasField b u = 0) :
    thomasField b (cyclicPerm u) = 0 := by
  rw [thomasField_cyclicPerm, hu, cyclicPerm_zero]

/-- Odd reflection symmetry of System (1) (`main.tex:62`): `F_b(-u) = -F_b(u)`. -/
theorem thomasField_neg (b : ℝ) (u : Fin 3 → ℝ) :
    thomasField b (-u) = -thomasField b u := by
  ext i; simp [Real.sin_neg]; ring

/-- Reflection preserves equilibria of `thomasField b`: `F_b(-u) = 0 ↔ F_b(u) = 0`. -/
theorem thomasField_neg_eq_zero_iff (b : ℝ) (u : Fin 3 → ℝ) :
    thomasField b (-u) = 0 ↔ thomasField b u = 0 := by
  rw [thomasField_neg, neg_eq_zero]

/-- Diagonal embedding `x ↦ (x, x, x)` into `Fin 3 → ℝ`. -/
def thomasDiag (x : ℝ) : Fin 3 → ℝ :=
  fun _ ↦ x

theorem thomasDiag_def (x : ℝ) : thomasDiag x = fun _ ↦ x := by rfl

@[simp, grind =]
theorem thomasDiag_apply (x : ℝ) (i : Fin 3) : thomasDiag x i = x := by rfl

@[simp]
theorem thomasDiag_zero : thomasDiag 0 = 0 := by rfl

@[simp]
theorem thomasDiag_neg (x : ℝ) : thomasDiag (-x) = -thomasDiag x := by rfl

theorem thomasDiag_injective : Function.Injective thomasDiag := fun _ _ h ↦
  congrFun h 0

@[simp]
theorem cyclicPerm_thomasDiag (x : ℝ) : cyclicPerm (thomasDiag x) = thomasDiag x := by rfl

/-- A vector in `Fin 3 → ℝ` is fixed by `cyclicPerm` if and only if it is diagonal. -/
theorem cyclicPerm_eq_self_iff_exists_thomasDiag (u : Fin 3 → ℝ) :
    cyclicPerm u = u ↔ ∃ x : ℝ, u = thomasDiag x := by
  refine ⟨fun h ↦ ⟨u 0, ?_⟩, fun ⟨x, hx⟩ ↦ by rw [hx, cyclicPerm_thomasDiag]⟩
  have h0 : u 1 = u 0 := congrFun h 0
  have h1 : u 2 = u 1 := congrFun h 1
  ext i; fin_cases i <;> simp [h0, h1]

/-- Diagonal equilibrium equation `Eq. (2)` (`main.tex:61`):
`thomasField b (x*, x*, x*) = 0 ↔ b * x* = Real.sin x*`. -/
@[simp]
theorem thomasField_thomasDiag_eq_zero_iff (b x : ℝ) :
    thomasField b (thomasDiag x) = 0 ↔ b * x = Real.sin x := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simp only [thomasField_apply, thomasDiag_apply, Pi.zero_apply, sub_eq_zero] at h0
    exact h0.symm
  · intro h
    ext i
    simp [h]

/-! ### 2. Equilibrium Discrepancy Counterexamples and Sharp Repairs (`main.tex:61`) -/

/-- At `b = 0`, `(π, 0, 0)` is a non-diagonal equilibrium of `thomasField 0`
(`main.tex:61, 260`). -/
theorem nonDiagonal_equilibrium_zero :
    thomasField 0 ![Real.pi, 0, 0] = 0 ∧
      ¬ ∃ x : ℝ, (![Real.pi, 0, 0] : Fin 3 → ℝ) = thomasDiag x := by
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i <;> simp
  · rintro ⟨x, hx⟩
    have h0 : Real.pi = x := congrFun hx 0
    have h1 : (0 : ℝ) = x := congrFun hx 1
    linarith [Real.pi_pos]

/-- **Non-diagonal equilibria for positive damping `0 < b ≤ π⁻¹`**: for every `b ∈ (0, π⁻¹]`,
`thomasField b` admits an equilibrium `u` with `u 0 < π / 6 < π / 2 < u 1`, which is therefore not
of the diagonal form `thomasDiag x*`. -/
theorem exists_nonDiagonal_equilibrium_of_pos_le_inv_pi {b : ℝ} (hb₀ : 0 < b)
    (hb₁ : b ≤ Real.pi⁻¹) :
    ∃ u : Fin 3 → ℝ, thomasField b u = 0 ∧ ¬ ∃ x : ℝ, u = thomasDiag x := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpb_le_one : Real.pi * b ≤ 1 := by
    simpa [mul_inv_cancel₀ hpi_pos.ne'] using mul_le_mul_of_nonneg_left hb₁ hpi_pos.le
  have hpb_pos : 0 < Real.pi * b := mul_pos hpi_pos hb₀
  have hsin_cont_six : ContinuousOn Real.sin (Icc 0 (Real.pi / 6)) :=
    Real.continuous_sin.continuousOn
  have hsin_cont_two : ContinuousOn Real.sin (Icc 0 (Real.pi / 2)) :=
    Real.continuous_sin.continuousOn
  have hz₁_mem : Real.pi * b / 2 ∈ Real.sin '' Icc 0 (Real.pi / 6) :=
    intermediate_value_Icc (by positivity) hsin_cont_six
      ⟨by rw [Real.sin_zero]; positivity, by rw [Real.sin_pi_div_six]; linarith⟩
  obtain ⟨z₁, hz₁_Icc, hz₁_sin⟩ := hz₁_mem
  have hz₂_mem : Real.pi * b ∈ Real.sin '' Icc 0 (Real.pi / 2) :=
    intermediate_value_Icc (by positivity) hsin_cont_two
      ⟨by rw [Real.sin_zero]; positivity, by rw [Real.sin_pi_div_two]; exact hpb_le_one⟩
  obtain ⟨z₂, hz₂_Icc, hz₂_sin⟩ := hz₂_mem
  have hz₁_pos : 0 < z₁ := lt_of_le_of_ne hz₁_Icc.1 fun h ↦ by
    rw [← h, Real.sin_zero] at hz₁_sin; linarith
  have hz₁_lt_z₂ : z₁ < z₂ := by
    have hlt_sin : Real.sin z₁ < Real.sin z₂ := by rw [hz₁_sin, hz₂_sin]; linarith
    by_contra hge
    push Not at hge
    have hmono := Real.strictMonoOn_sin
      (show z₂ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [hz₂_Icc.1], hz₂_Icc.2⟩)
      (show z₁ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [hz₁_Icc.1], by linarith [hz₁_Icc.2]⟩)
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact lt_irrefl _ hlt_sin
    · exact not_lt_of_gt (hmono hgt) hlt_sin
  have hbz₂_le_half : b * z₂ ≤ 1 / 2 := by
    calc b * z₂ ≤ b * (Real.pi / 2) := mul_le_mul_of_nonneg_left hz₂_Icc.2 hb₀.le
      _ = Real.pi * b / 2 := by ring
      _ ≤ 1 / 2 := by linarith
  have hx₁_mem : b * z₁ ∈ Real.sin '' Icc 0 (Real.pi / 6) :=
    intermediate_value_Icc (by positivity) hsin_cont_six
      ⟨by rw [Real.sin_zero]; exact mul_nonneg hb₀.le hz₁_Icc.1, by
        rw [Real.sin_pi_div_six]; linarith [mul_lt_mul_of_pos_left hz₁_lt_z₂ hb₀]⟩
  obtain ⟨x₁, hx₁_Icc, hx₁_sin⟩ := hx₁_mem
  have hx₂_mem : b * z₂ ∈ Real.sin '' Icc 0 (Real.pi / 6) :=
    intermediate_value_Icc (by positivity) hsin_cont_six
      ⟨by rw [Real.sin_zero]; exact mul_nonneg hb₀.le hz₂_Icc.1,
        by rw [Real.sin_pi_div_six]; exact hbz₂_le_half⟩
  obtain ⟨x₂, hx₂_Icc, hx₂_sin⟩ := hx₂_mem
  have hx₂_pos : 0 < x₂ := lt_of_le_of_ne hx₂_Icc.1 fun h ↦ by
    rw [← h, Real.sin_zero] at hx₂_sin
    have : 0 < b * z₂ := mul_pos hb₀ (hz₁_pos.trans hz₁_lt_z₂)
    linarith
  have hx₁_lt_x₂ : x₁ < x₂ := by
    have hlt_sin : Real.sin x₁ < Real.sin x₂ := by
      rw [hx₁_sin, hx₂_sin]; exact mul_lt_mul_of_pos_left hz₁_lt_z₂ hb₀
    by_contra hge
    push Not at hge
    have hmono := Real.strictMonoOn_sin
      (show x₂ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [hx₂_Icc.1], by linarith [hx₂_Icc.2]⟩)
      (show x₁ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [hx₁_Icc.1], by linarith [hx₁_Icc.2]⟩)
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact lt_irrefl _ hlt_sin
    · exact not_lt_of_gt (hmono hgt) hlt_sin
  let zf : ℝ → ℝ := fun x ↦ Real.sin x / b
  let yf : ℝ → ℝ := fun x ↦ Real.sin (zf x) / b
  let gf : ℝ → ℝ := fun x ↦ Real.sin (yf x) - b * x
  have hzf_x₁ : zf x₁ = z₁ := by dsimp [zf]; rw [hx₁_sin, mul_div_cancel_left₀ _ hb₀.ne']
  have hzf_x₂ : zf x₂ = z₂ := by dsimp [zf]; rw [hx₂_sin, mul_div_cancel_left₀ _ hb₀.ne']
  have hyf_x₁ : yf x₁ = Real.pi / 2 := by
    dsimp [yf]; rw [hzf_x₁, hz₁_sin]; field_simp [hb₀.ne']
  have hyf_x₂ : yf x₂ = Real.pi := by
    dsimp [yf]; rw [hzf_x₂, hz₂_sin]; field_simp [hb₀.ne']
  have hgf_x₁ : 0 < gf x₁ := by
    dsimp [gf]
    rw [hyf_x₁, Real.sin_pi_div_two]
    have hbx₁ : b * x₁ ≤ 1 / 6 := by
      calc b * x₁ ≤ b * (Real.pi / 6) := mul_le_mul_of_nonneg_left hx₁_Icc.2 hb₀.le
        _ = Real.pi * b / 6 := by ring
        _ ≤ 1 / 6 := by linarith
    linarith
  have hgf_x₂ : gf x₂ < 0 := by
    dsimp [gf]; rw [hyf_x₂, Real.sin_pi, zero_sub]; linarith [mul_pos hb₀ hx₂_pos]
  have hgf_cont : ContinuousOn gf (Icc x₁ x₂) := by
    dsimp [gf, yf, zf]; fun_prop
  have hzero_mem : (0 : ℝ) ∈ gf '' Icc x₁ x₂ :=
    intermediate_value_Icc' hx₁_lt_x₂.le hgf_cont ⟨hgf_x₂.le, hgf_x₁.le⟩
  obtain ⟨x₀, hx₀_Icc, hx₀_gf⟩ := hzero_mem
  let u : Fin 3 → ℝ := ![x₀, yf x₀, zf x₀]
  refine ⟨u, ?_, ?_⟩
  · ext i
    fin_cases i
    · simpa [u, gf] using hx₀_gf
    · change Real.sin (zf x₀) - b * yf x₀ = 0
      dsimp [yf]
      rw [mul_div_cancel₀ _ hb₀.ne', sub_self]
    · change Real.sin x₀ - b * zf x₀ = 0
      dsimp [zf]
      rw [mul_div_cancel₀ _ hb₀.ne', sub_self]
  · rintro ⟨x, hx⟩
    have hu0 : x₀ = x := congrFun hx 0
    have hu1 : yf x₀ = x := congrFun hx 1
    have hsin_mono : z₁ ≤ zf x₀ ∧ zf x₀ ≤ z₂ := by
      have h1 : Real.sin x₁ ≤ Real.sin x₀ := Real.monotoneOn_sin
        (show x₁ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
          ⟨by linarith [hx₁_Icc.1], by linarith [hx₁_Icc.2]⟩)
        (show x₀ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
          ⟨by linarith [hx₁_Icc.1, hx₀_Icc.1], by linarith [hx₀_Icc.2, hx₂_Icc.2]⟩)
        hx₀_Icc.1
      have h2 : Real.sin x₀ ≤ Real.sin x₂ := Real.monotoneOn_sin
        (show x₀ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
          ⟨by linarith [hx₁_Icc.1, hx₀_Icc.1], by linarith [hx₀_Icc.2, hx₂_Icc.2]⟩)
        (show x₂ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
          ⟨by linarith [hx₂_Icc.1], by linarith [hx₂_Icc.2]⟩)
        hx₀_Icc.2
      exact ⟨by rw [← hzf_x₁]; exact div_le_div_of_nonneg_right h1 hb₀.le,
        by rw [← hzf_x₂]; exact div_le_div_of_nonneg_right h2 hb₀.le⟩
    have hy₀_ge : Real.pi / 2 ≤ yf x₀ := by
      have hsin_z : Real.sin z₁ ≤ Real.sin (zf x₀) := Real.monotoneOn_sin
        (show z₁ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
          ⟨by linarith [hz₁_Icc.1], by linarith [hz₁_Icc.2]⟩)
        (show zf x₀ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
          ⟨by linarith [hz₁_Icc.1, hsin_mono.1], by linarith [hsin_mono.2, hz₂_Icc.2]⟩)
        hsin_mono.1
      rw [← hyf_x₁]
      dsimp [yf]
      rw [hzf_x₁]
      exact div_le_div_of_nonneg_right hsin_z hb₀.le
    have hx₀_le : x₀ ≤ Real.pi / 6 := hx₀_Icc.2.trans hx₂_Icc.2
    linarith

/-- Standing-hypothesis non-vacuity witness for `main.tex:47, 61`: `b = 1 / 5` satisfies `0 < b`
and `b ≤ π⁻¹`, hence admits non-diagonal equilibria. -/
theorem nonDiagonal_standing_witness :
    (0 : ℝ) < 1 / 5 ∧ (1 / 5 : ℝ) ≤ Real.pi⁻¹ ∧
      ∃ u : Fin 3 → ℝ, thomasField (1 / 5) u = 0 ∧ ¬ ∃ x : ℝ, u = thomasDiag x := by
  have hpi_lt : Real.pi < 5 := by linarith [Real.pi_lt_four]
  have hle : (1 / 5 : ℝ) ≤ Real.pi⁻¹ := by
    rw [one_div]
    exact inv_anti₀ Real.pi_pos hpi_lt.le
  exact ⟨by norm_num, hle, exists_nonDiagonal_equilibrium_of_pos_le_inv_pi (by norm_num) hle⟩

/-- **Refutation of the unqualified diagonal-fixed-point claim (`main.tex:61`)**: under the standing
assumption `b > 0`, it is not true that every equilibrium of `thomasField b` on `Fin 3 → ℝ` has the
diagonal form `thomasDiag x*`. -/
theorem not_forall_equilibrium_diagonal_of_pos :
    ¬ ∀ b : ℝ, 0 < b → ∀ u : Fin 3 → ℝ, thomasField b u = 0 → ∃ x : ℝ, u = thomasDiag x := by
  intro hall
  obtain ⟨hb, _, u, hu0, hndiag⟩ := nonDiagonal_standing_witness
  exact hndiag (hall (1 / 5) hb u hu0)

private lemma abs_sin_lt_abs_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |Real.sin x| < |x| := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hpos' : 0 < -x := neg_pos.mpr hneg
    have hlt : |Real.sin (-x)| < |-x| := Real.abs_sin_lt_abs (ne_of_gt hpos')
    simpa [Real.sin_neg, abs_neg] using hlt
  · exact Real.abs_sin_lt_abs hx

/-- **Sharp Repair (a)**: for all `b ≥ 1`, every equilibrium of `thomasField b` on
`Fin 3 → ℝ` is `0` (and in particular diagonal). -/
theorem eq_zero_of_thomasField_eq_zero_of_one_le {b : ℝ} (hb : 1 ≤ b) {u : Fin 3 → ℝ}
    (hu : thomasField b u = 0) : u = 0 := by
  have h0 : b * u 0 = Real.sin (u 1) := by
    have := congrFun hu 0; simp only [thomasField_apply, Pi.zero_apply, sub_eq_zero] at this
    exact this.symm
  have h1 : b * u 1 = Real.sin (u 2) := by
    have := congrFun hu 1; simp only [thomasField_apply, Pi.zero_apply, sub_eq_zero] at this
    exact this.symm
  have h2 : b * u 2 = Real.sin (u 0) := by
    have := congrFun hu 2; simp only [thomasField_apply, Pi.zero_apply, sub_eq_zero] at this
    exact this.symm
  have hb_pos : 0 < b := by linarith
  have habs : ∀ i : Fin 3, |u i| ≤ |Real.sin (u (i + 1))| := fun i ↦ by
    have hi : b * u i = Real.sin (u (i + 1)) := by fin_cases i <;> assumption
    calc |u i| = 1 * |u i| := (one_mul _).symm
      _ ≤ b * |u i| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      _ = |b * u i| := by rw [abs_mul, abs_of_pos hb_pos]
      _ = |Real.sin (u (i + 1))| := by rw [hi]
  have habs0 : |u 0| ≤ |Real.sin (u 1)| := habs 0
  have habs1 : |u 1| ≤ |Real.sin (u 2)| := habs 1
  have habs2 : |u 2| ≤ |Real.sin (u 0)| := habs 2
  have hle01 : |u 0| ≤ |u 1| := habs0.trans Real.abs_sin_le_abs
  have hle12 : |u 1| ≤ |u 2| := habs1.trans Real.abs_sin_le_abs
  have hle20 : |u 2| ≤ |u 0| := habs2.trans Real.abs_sin_le_abs
  by_contra hne
  by_cases h0z : u 0 ≠ 0
  · linarith [abs_sin_lt_abs_of_ne_zero h0z]
  · push Not at h0z
    by_cases h1z : u 1 ≠ 0
    · linarith [abs_sin_lt_abs_of_ne_zero h1z]
    · push Not at h1z
      have h2z : u 2 ≠ 0 := fun h2z ↦ hne (by ext i; fin_cases i <;> assumption)
      linarith [abs_sin_lt_abs_of_ne_zero h2z]

/-- **Sharp Repair (b)**: for every `b : ℝ`, the equilibria of `thomasField b` fixed by the
cyclic permutation `cyclicPerm` are precisely the diagonal vectors `thomasDiag x` solving
`b * x = Real.sin x` (`Eq. (2)`). -/
theorem thomasField_eq_zero_and_cyclicPerm_iff (b : ℝ) (u : Fin 3 → ℝ) :
    thomasField b u = 0 ∧ cyclicPerm u = u ↔ ∃ x : ℝ, u = thomasDiag x ∧ b * x = Real.sin x := by
  rw [cyclicPerm_eq_self_iff_exists_thomasDiag]
  constructor
  · rintro ⟨hu0, x, rfl⟩
    exact ⟨x, rfl, (thomasField_thomasDiag_eq_zero_iff b x).mp hu0⟩
  · rintro ⟨x, rfl, hbx⟩
    exact ⟨(thomasField_thomasDiag_eq_zero_iff b x).mpr hbx, x, rfl⟩

/-! ### 3. Jacobian Matrix, Higher Fréchet Derivatives, Circulant Form, and Eigenvalues -/

/-- Jacobian matrix `J_b(x, y, z)` of `thomasField b` at `u : Fin 3 → ℝ` (`main.tex:65–70`). -/
noncomputable def thomasJacobian (b : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if j = i then -b else if j = i + 1 then Real.cos (u (i + 1)) else 0

theorem thomasJacobian_def (b : ℝ) (u : Fin 3 → ℝ) :
    thomasJacobian b u = Matrix.of fun i j ↦
      if j = i then -b else if j = i + 1 then Real.cos (u (i + 1)) else 0 := by rfl

@[simp, grind =]
theorem thomasJacobian_apply (b : ℝ) (u : Fin 3 → ℝ) (i j : Fin 3) :
    thomasJacobian b u i j =
      if j = i then -b else if j = i + 1 then Real.cos (u (i + 1)) else 0 := by rfl

/-- Explicit action of `(thomasJacobian b u).mulVec` on a tangent vector `v : Fin 3 → ℝ`. -/
@[simp]
theorem thomasJacobian_mulVec_apply (b : ℝ) (u v : Fin 3 → ℝ) (i : Fin 3) :
    (thomasJacobian b u *ᵥ v) i = Real.cos (u (i + 1)) * v (i + 1) - b * v i := by
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, thomasJacobian_apply] <;>
    ring

/-- Fréchet derivative of `thomasField b` at `u` equals `(thomasJacobian b u).mulVecLin`. -/
theorem hasFDerivAt_thomasField (b : ℝ) (u : Fin 3 → ℝ) :
    HasFDerivAt (thomasField b)
      (LinearMap.toContinuousLinearMap (thomasJacobian b u).mulVecLin) u := by
  have hpi : HasFDerivAt (thomasField b)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        Real.cos (u (i + 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (i + 1) -
        b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) u := by
    rw [hasFDerivAt_pi]
    intro i
    let pNext : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (i + 1)
    let pCurr : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
    have h1 : HasFDerivAt (fun w : Fin 3 → ℝ ↦ Real.sin (w (i + 1)))
        (Real.cos (u (i + 1)) • pNext) u := by
      simpa [Function.comp_def, pNext] using
        (Real.hasDerivAt_sin (u (i + 1))).comp_hasFDerivAt u pNext.hasFDerivAt
    have h2 : HasFDerivAt (fun w : Fin 3 → ℝ ↦ b * w i) (b • pCurr) u := by
      simpa [pCurr] using (pCurr.hasFDerivAt (x := u)).const_mul b
    exact h1.sub h2
  refine hpi.congr_fderiv ?_
  ext v i
  simp [thomasJacobian_mulVec_apply]

theorem fderiv_thomasField (b : ℝ) (u : Fin 3 → ℝ) :
    fderiv ℝ (thomasField b) u =
      LinearMap.toContinuousLinearMap (thomasJacobian b u).mulVecLin :=
  (hasFDerivAt_thomasField b u).fderiv

@[simp]
theorem fderiv_thomasField_apply (b : ℝ) (u v : Fin 3 → ℝ) (i : Fin 3) :
    fderiv ℝ (thomasField b) u v i = Real.cos (u (i + 1)) * v (i + 1) - b * v i := by
  rw [fderiv_thomasField]
  exact thomasJacobian_mulVec_apply b u v i

/-- Agreement between `thomasJacobian` and `Dynamics.coordJacobianMatrix`. -/
theorem coordJacobianMatrix_thomasField (b : ℝ) (u : Fin 3 → ℝ) :
    Dynamics.coordJacobianMatrix (thomasField b) u = thomasJacobian b u := by
  ext i j
  let pi_i : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hcoord : HasFDerivAt (fun w : Fin 3 → ℝ ↦ thomasField b w i)
      (pi_i.comp (LinearMap.toContinuousLinearMap (thomasJacobian b u).mulVecLin)) u :=
    pi_i.hasFDerivAt.comp u (hasFDerivAt_thomasField b u)
  rw [Dynamics.coordJacobianMatrix_def, Matrix.of_apply, Dynamics.partialDeriv_def]
  dsimp only
  rw [hcoord.fderiv]
  fin_cases i <;> fin_cases j <;> simp [pi_i]

private noncomputable def shiftBasisCLM (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (i + 1))

private noncomputable def shiftBilinCLM (i : Fin 3) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (i + 1)).smulRight (shiftBasisCLM i)

private noncomputable def shiftTrilinCLM (i : Fin 3) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (i + 1)).smulRight (shiftBilinCLM i)

private lemma fderiv_thomasField_eq_sum (b : ℝ) :
    fderiv ℝ (thomasField b) = fun u : Fin 3 → ℝ ↦
      (Real.cos (u 1) • shiftBasisCLM 0 + Real.cos (u 2) • shiftBasisCLM 1 +
        Real.cos (u 0) • shiftBasisCLM 2) -
        b • ContinuousLinearMap.id ℝ (Fin 3 → ℝ) := by
  ext u v j
  fin_cases j <;> simp [fderiv_thomasField_apply, shiftBasisCLM]

private lemma hasFDerivAt_fderiv_thomasField (b : ℝ) (u : Fin 3 → ℝ) :
    HasFDerivAt (fderiv ℝ (thomasField b))
      ((-Real.sin (u 1)) • shiftBilinCLM 0 + (-Real.sin (u 2)) • shiftBilinCLM 1 +
        (-Real.sin (u 0)) • shiftBilinCLM 2) u := by
  rw [fderiv_thomasField_eq_sum]
  have hterm : ∀ i : Fin 3, HasFDerivAt
      (fun w : Fin 3 → ℝ ↦ Real.cos (w (i + 1)) • shiftBasisCLM i)
      ((-Real.sin (u (i + 1))) • shiftBilinCLM i) u := fun i ↦ by
    let pNext : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (i + 1)
    have hcos : HasFDerivAt (fun w : Fin 3 → ℝ ↦ Real.cos (w (i + 1)))
        ((-Real.sin (u (i + 1))) • pNext) u := by
      simpa [Function.comp_def, pNext] using
        (Real.hasDerivAt_cos (u (i + 1))).comp_hasFDerivAt u pNext.hasFDerivAt
    refine (hcos.smul_const (shiftBasisCLM i)).congr_fderiv ?_
    ext v w j
    simp [shiftBilinCLM, pNext, mul_assoc]
  have hsum := ((hterm 0).add (hterm 1)).add (hterm 2)
  simpa using hsum.sub_const (b • ContinuousLinearMap.id ℝ (Fin 3 → ℝ))

private lemma hasFDerivAt_fderiv_fderiv_thomasField (b : ℝ) (u : Fin 3 → ℝ) :
    HasFDerivAt (fderiv ℝ (fderiv ℝ (thomasField b)))
      ((-Real.cos (u 1)) • shiftTrilinCLM 0 + (-Real.cos (u 2)) • shiftTrilinCLM 1 +
        (-Real.cos (u 0)) • shiftTrilinCLM 2) u := by
  have heq : fderiv ℝ (fderiv ℝ (thomasField b)) = fun w : Fin 3 → ℝ ↦
      (-Real.sin (w 1)) • shiftBilinCLM 0 + (-Real.sin (w 2)) • shiftBilinCLM 1 +
        (-Real.sin (w 0)) • shiftBilinCLM 2 :=
    funext fun w ↦ (hasFDerivAt_fderiv_thomasField b w).fderiv
  rw [heq]
  have hterm : ∀ i : Fin 3, HasFDerivAt
      (fun w : Fin 3 → ℝ ↦ (-Real.sin (w (i + 1))) • shiftBilinCLM i)
      ((-Real.cos (u (i + 1))) • shiftTrilinCLM i) u := fun i ↦ by
    let pNext : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (i + 1)
    have hsin : HasFDerivAt (fun w : Fin 3 → ℝ ↦ Real.sin (w (i + 1)))
        (Real.cos (u (i + 1)) • pNext) u := by
      simpa [Function.comp_def, pNext] using
        (Real.hasDerivAt_sin (u (i + 1))).comp_hasFDerivAt u pNext.hasFDerivAt
    have hsmul := (hsin.smul_const (shiftBilinCLM i)).neg
    refine (hsmul.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simp [neg_smul])).congr_fderiv ?_
    ext v₁ v₂ v₃ j
    simp [shiftTrilinCLM, pNext, mul_assoc]
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

/-- Explicit second Fréchet derivative of `thomasField b`:
`(D² F_b(u)[v, w])_i = -sin(u_{i+1}) v_{i+1} w_{i+1}` (independent of `b`). -/
@[simp]
theorem iteratedFDeriv_two_thomasField_apply (b : ℝ) (u : Fin 3 → ℝ)
    (m : Fin 2 → Fin 3 → ℝ) (i : Fin 3) :
    iteratedFDeriv ℝ 2 (thomasField b) u m i =
      -Real.sin (u (i + 1)) * m 0 (i + 1) * m 1 (i + 1) := by
  rw [iteratedFDeriv_two_apply, (hasFDerivAt_fderiv_thomasField b u).fderiv]
  fin_cases i <;>
    simp [shiftBilinCLM, shiftBasisCLM] <;> ring

/-- Explicit third Fréchet derivative of `thomasField b`:
`(D³ F_b(u)[v₀, v₁, v₂])_i = -cos(u_{i+1}) v₀_{i+1} v₁_{i+1} v₂_{i+1}` (independent of `b`). -/
@[simp]
theorem iteratedFDeriv_three_thomasField_apply (b : ℝ) (u : Fin 3 → ℝ)
    (m : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    iteratedFDeriv ℝ 3 (thomasField b) u m i =
      -Real.cos (u (i + 1)) * m 0 (i + 1) * m 1 (i + 1) * m 2 (i + 1) := by
  change iteratedFDeriv ℝ (2 + 1) (thomasField b) u m i = _
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply,
    (hasFDerivAt_fderiv_fderiv_thomasField b u).fderiv]
  have hinit0 : Fin.init m 0 = m 0 := rfl
  have hinit1 : Fin.init m 1 = m 1 := rfl
  have hlast : m (Fin.last 2) = m 2 := rfl
  rw [hinit0, hinit1, hlast]
  fin_cases i <;>
    simp [shiftTrilinCLM, shiftBilinCLM, shiftBasisCLM] <;> ring

/-- Circulant specialization `Eq. (3)` (`main.tex:73–84`): at a diagonal point `thomasDiag x`,
`thomasJacobian b (thomasDiag x)` equals `Matrix.circulant ![-b, 0, Real.cos x]`. -/
theorem thomasJacobian_thomasDiag_eq_circulant (b x : ℝ) :
    thomasJacobian b (thomasDiag x) = Matrix.circulant ![-b, 0, Real.cos x] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.circulant, thomasJacobian_apply]

/-- Trace of `thomasJacobian b u` equals `-3 * b` everywhere on `ℝ³` (`main.tex:150`). -/
@[simp]
theorem trace_thomasJacobian (b : ℝ) (u : Fin 3 → ℝ) :
    (thomasJacobian b u).trace = -3 * b := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, thomasJacobian_apply, ↓reduceIte]
  ring

/-- Characteristic polynomial of the circulant Jacobian at `thomasDiag x`:
`det (X I - J_b(x, x, x)) = (X + b)^3 - (cos x)^3`. -/
theorem charpoly_thomasJacobian_thomasDiag (b x : ℝ) :
    (thomasJacobian b (thomasDiag x)).charpoly =
      (Polynomial.X + Polynomial.C b) ^ 3 - Polynomial.C (Real.cos x ^ 3) := by
  rw [Matrix.charpoly, Matrix.charmatrix]
  simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  simp [thomasJacobian_apply, thomasDiag_apply]
  ring

/-- Real eigenvalue `λ₀ = c - b` of the circulant Jacobian (`Eq. (4)`, `main.tex:86`). -/
def thomasEig0 (b c : ℝ) : ℝ :=
  c - b

theorem thomasEig0_def (b c : ℝ) : thomasEig0 b c = c - b := by rfl

@[simp, grind =]
theorem thomasEig0_apply (b c : ℝ) : thomasEig0 b c = c - b := by rfl

/-- Complex eigenvalue `λ₁ = -(b + c / 2) + i (√3 / 2) c` of the circulant Jacobian
(`Eq. (4)`, `main.tex:86`). -/
noncomputable def thomasEig1 (b c : ℝ) : ℂ :=
  ⟨-(b + c / 2), Real.sqrt 3 / 2 * c⟩

theorem thomasEig1_def (b c : ℝ) :
    thomasEig1 b c = ⟨-(b + c / 2), Real.sqrt 3 / 2 * c⟩ := by rfl

@[simp]
theorem thomasEig1_re (b c : ℝ) : (thomasEig1 b c).re = -(b + c / 2) := by rfl

@[simp]
theorem thomasEig1_im (b c : ℝ) : (thomasEig1 b c).im = Real.sqrt 3 / 2 * c := by rfl

/-- Conjugate complex eigenvalue `λ₂ = -(b + c / 2) - i (√3 / 2) c` of the circulant Jacobian
(`Eq. (4)`, `main.tex:86`). -/
noncomputable def thomasEig2 (b c : ℝ) : ℂ :=
  ⟨-(b + c / 2), -(Real.sqrt 3 / 2 * c)⟩

theorem thomasEig2_def (b c : ℝ) :
    thomasEig2 b c = ⟨-(b + c / 2), -(Real.sqrt 3 / 2 * c)⟩ := by rfl

@[simp]
theorem thomasEig2_re (b c : ℝ) : (thomasEig2 b c).re = -(b + c / 2) := by rfl

@[simp]
theorem thomasEig2_im (b c : ℝ) : (thomasEig2 b c).im = -(Real.sqrt 3 / 2 * c) := by rfl

@[simp]
theorem conj_thomasEig1 (b c : ℝ) : starRingEnd ℂ (thomasEig1 b c) = thomasEig2 b c := by
  apply Complex.ext <;> simp

/-- Diagonal eigenvector identity: `(1, 1, 1)` is a real eigenvector of
`thomasJacobian b (thomasDiag x)` with eigenvalue `thomasEig0 b (Real.cos x)`. -/
theorem thomasJacobian_thomasDiag_mulVec_ones (b x : ℝ) :
    thomasJacobian b (thomasDiag x) *ᵥ thomasDiag 1 =
      thomasEig0 b (Real.cos x) • thomasDiag 1 := by
  ext i
  simp [thomasJacobian_mulVec_apply, thomasEig0_apply]

/-- Complete complex eigenvalue factorization (`Eq. (4)`, `main.tex:85–88`): the complex roots of
`(thomasJacobian b (thomasDiag x)).charpoly` are precisely `thomasEig0 b (Real.cos x)`,
`thomasEig1 b (Real.cos x)`, and `thomasEig2 b (Real.cos x)`. -/
theorem aeval_charpoly_thomasJacobian_thomasDiag_eq_zero_iff (b x : ℝ) (z : ℂ) :
    aeval z (thomasJacobian b (thomasDiag x)).charpoly = 0 ↔
      z = (thomasEig0 b (Real.cos x) : ℂ) ∨
        z = thomasEig1 b (Real.cos x) ∨
        z = thomasEig2 b (Real.cos x) := by
  set c : ℝ := Real.cos x
  rw [charpoly_thomasJacobian_thomasDiag]
  simp only [map_sub, map_pow, map_add, aeval_X, aeval_C, Complex.coe_algebraMap]
  have hsq3 : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have heig1 : thomasEig1 b c =
      -((b : ℂ) + (c : ℂ) / 2) + (Real.sqrt 3 : ℂ) / 2 * (c : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [thomasEig1_def]
  have heig2 : thomasEig2 b c =
      -((b : ℂ) + (c : ℂ) / 2) - (Real.sqrt 3 : ℂ) / 2 * (c : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [thomasEig2_def]
  have h34 : (3 : ℂ) / 4 * (c : ℂ) ^ 2 =
      -(((Real.sqrt 3 : ℂ) / 2 * (c : ℂ) * Complex.I) ^ 2) := by
    calc (3 : ℂ) / 4 * (c : ℂ) ^ 2
        = ((Real.sqrt 3 : ℂ) ^ 2) / 4 * (c : ℂ) ^ 2 := by rw [hsq3]
      _ = -(((Real.sqrt 3 : ℂ) / 2 * (c : ℂ) * Complex.I) ^ 2) := by
            rw [mul_pow, Complex.I_sq]; ring
  have hfac : (z + (b : ℂ)) ^ 3 - (c : ℂ) ^ 3 =
      (z - ((thomasEig0 b c : ℝ) : ℂ)) * (z - thomasEig1 b c) * (z - thomasEig2 b c) := by
    rw [heig1, heig2, thomasEig0_def, Complex.ofReal_sub]
    calc (z + (b : ℂ)) ^ 3 - (c : ℂ) ^ 3
        = (z - ((c : ℂ) - (b : ℂ))) *
            ((z + (b : ℂ) + (c : ℂ) / 2) ^ 2 + (3 : ℂ) / 4 * (c : ℂ) ^ 2) := by ring
      _ = (z - ((c : ℂ) - (b : ℂ))) *
            ((z + (b : ℂ) + (c : ℂ) / 2) ^ 2 -
              ((Real.sqrt 3 : ℂ) / 2 * (c : ℂ) * Complex.I) ^ 2) := by
            rw [h34]; ring
      _ = (z - ((c : ℂ) - (b : ℂ))) *
            (z - (-((b : ℂ) + (c : ℂ) / 2) + (Real.sqrt 3 : ℂ) / 2 * (c : ℂ) * Complex.I)) *
            (z - (-((b : ℂ) + (c : ℂ) / 2) - (Real.sqrt 3 : ℂ) / 2 * (c : ℂ) * Complex.I)) := by
            ring
  change (z + (b : ℂ)) ^ 3 - (c : ℂ) ^ 3 = 0 ↔ _
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, or_assoc]

end Papers.arxiv_2408_09525
