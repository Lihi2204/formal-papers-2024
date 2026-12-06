module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Engin Danis, Duc P. Truong, Derek
   DeSantis, Mark Petersen, Kim O. Rasmussen, Boian S. Alexandrov, "High-order Tensor-Train
   Finite Volume Method for Shallow Water Equations", arXiv:2408.03483 (v1),
   https://arxiv.org/abs/2408.03483v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FiniteVolume.TENO
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# High-Order Dimension-by-Dimension Finite-Volume Reconstructions (Upwind3, Upwind5, WENO5)

Complete formalization under standard Lean axioms of the two-step high-order
dimension-by-dimension finite-volume reconstruction operators (`Upwind3`, `Upwind5`, and `WENO5`)
for `arXiv:2408.03483v1`:

1. **Step 1 — 1D cell-average-to-interface reconstruction**: substencils, linear weights, centered
   stencil vectors (`upwind3Step1Minus`, `upwind3Step1Plus`, `upwind5Step1Minus`,
   `upwind5Step1Plus`, `upwind3Step1Stencil`, `upwind5Step1Stencil`), exact cell-average polynomial
   reproduction of degrees `2` and `4` with degree-`3`/`5` sharpness, unique quadratic substencil
   polynomials `weno5SubstencilPoly`, the exact Jiang–Shu integral identity
   `weno5Smoothness_eq_integral`, and nonlinear `weno5Step1Minus`/`weno5Step1Plus`
   ($\varepsilon = \Delta x^2$).
2. **Step 2 — 1D cell-average-to-Gauss–Legendre-node reconstruction**: shifted 2- and 3-point
   Gauss–Legendre rules (`gl2_quadrature_exact`, `gl3_quadrature_exact`), printed rational
   convergent tables (`upwind3PrintedC`, `upwind5PrintedC`, `upwind5PrintedGamma`) with
   constant-state non-reproduction witnesses and `< 2 / 1000000` proximity bounds to exact
   $\mathbb{Q}(\sqrt{3})$ and $\mathbb{Q}(\sqrt{15})$ tables (`upwind3ExactC`, `upwind5ExactC`,
   `upwind5ExactGammaLeft`, `upwind5ExactGammaRight`), Shi–Hu–Shu midpoint splitting, exact degree
   `2`/`4` reproduction for `upwind3Step2`/`upwind5Step2`, nonlinear `weno5Step2`, and full 2D
   separable polynomial pointwise and interface-quadrature exactness.

## Main declarations

- Step 1 (`Papers.arxiv_2408_03483`): `upwind3SubMinus`, `upwind3SubPlus`, `upwind3Step1Weights`,
  `upwind3Step1Minus`, `upwind3Step1Plus`, `upwind3Step1Stencil`, `upwind3Step1Minus_poly_exact`,
  `upwind3Step1Plus_poly_exact`, `upwind3Step1Minus_cubic_ne`, `upwind5SubMinus`, `upwind5SubPlus`,
  `upwind5Step1Weights`, `upwind5Step1Minus`, `upwind5Step1Plus`, `upwind5Step1Stencil`,
  `upwind5Step1Minus_poly_exact`, `upwind5Step1Plus_poly_exact`, `upwind5Step1Minus_quintic_ne`,
  `weno5Smoothness`, `weno5SubstencilPoly`, `weno5SubstencilPoly_unique`,
  `weno5Smoothness_eq_integral`, `weno5Step1Minus`, `weno5Step1Plus`.
- Step 2 & 2D (`Papers.arxiv_2408_03483`): `gl2Node`, `gl2Weight`, `gl2_quadrature_exact`,
  `gl3Node`, `gl3Weight`, `gl3_quadrature_exact`, `step2Substencil`, `upwind3PrintedC`,
  `upwind5PrintedC`, `upwind5PrintedGamma`, `upwind3PrintedStep2_const_ne_one`,
  `upwind5PrintedStep2_const_ne_one`, `upwind3ExactC`, `upwind5ExactC`, `upwind5ExactGammaLeft`,
  `upwind5ExactGammaRight`, `upwind5GammaMidPlus`, `upwind5GammaMidMinus`, `shiHuShuSigmaPlus`,
  `shiHuShuSigmaMinus`, `upwind3Step2`, `upwind5Step2`, `weno5Step2`, `upwind3Step2Stencil`,
  `upwind5Step2Stencil`, `upwind3Step2_poly_exact`, `upwind5Step2_poly_exact`, `cellAverage2D`,
  `upwind3DimByDimXMinus_poly_exact`, `upwind5DimByDimXMinus_poly_exact`,
  `upwind3DimByDimXMinus_quadrature_exact`, `upwind5DimByDimXMinus_quadrature_exact`.

## Source correspondence

- `text.tex` (`arXiv:2408.03483v1`), Section 2.3: Figure 1, Section 2.3.1 (lines
  197–230), and Section 2.3.2 (Eq. (15), lines 231–331).

## Formalization Notes

- In Section 2.3.2 (`arXiv:2408.03483v1`, lines 247–257, 264–281, and 288–289), the irrational
  entries of $C^{m=1}, C^{m=2}$ for `Upwind3` (in $\mathbb{Q}(\sqrt{3})$) and $C^{m=1}, C^{m=3},
  \gamma_{m=1}^{(r)}, \gamma_{m=3}^{(r)}$ for `Upwind5`/`WENO5` (in $\mathbb{Q}(\sqrt{15})$) are
  displayed as 6-digit continued-fraction convergents (within $2 \times 10^{-6}$), whereas rational
  entries $(C^{m=1})_{1,1} = 14/15$, $C^{m=2}$, $\gamma_{m=1}^{(1)} = 403/655$, $\gamma_{m=2}^\pm$,
  and $\sigma^\pm$ are exact. Consequently, the printed tables evaluate on $u \equiv 1$ to
  $1694155 / 1694154 \neq 1$ (`upwind3PrintedStep2_const_ne_one`) and a nonzero discrepancy for
  `Upwind5` (`upwind5PrintedStep2_const_ne_one`). Both printed and exact algebraic tables are
  formalized below with `< 2 / 1000000` proximity bounds.
-/

public section

namespace Papers.arxiv_2408_03483

open NumericalAnalysis.FiniteVolume

/-! ### Internal Helpers & Polynomial Cell-Average Moment Infrastructure -/

private theorem fin2_eq (m : Fin 2) : m = 0 ∨ m = 1 := by fin_cases m <;> simp
private theorem fin3_eq (r : Fin 3) : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
private theorem v2_0 {α : Type*} (a b : α) : ![a, b] 0 = a := rfl
private theorem v2_1 {α : Type*} (a b : α) : ![a, b] 1 = b := rfl
private theorem v3_0 {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private theorem v3_1 {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private theorem v3_2 {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl
private theorem v5_0 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 0 = a := rfl
private theorem v5_1 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 1 = b := rfl
private theorem v5_2 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 2 = c := rfl
private theorem v5_3 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 3 = d := rfl
private theorem v5_4 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 4 = e := rfl
/-- Periodic index lookup on `Fin 5` for local 5-cell stencil representations. -/
def extend5 (s : Fin 5 → ℝ) (k : ℤ) : ℝ := s ⟨k.toNat % 5, Nat.mod_lt _ (by decide)⟩
attribute [local simp] v2_0 v2_1 v3_0 v3_1 v3_2 v5_0 v5_1 v5_2 v5_3 v5_4

private theorem extend5_shift (v : ℤ → ℝ) (i : ℤ) :
    let s : Fin 5 → ℝ := fun l ↦ v (i - 2 + l)
    extend5 s 0 = v (i - 2) ∧ extend5 s 1 = v (i - 1) ∧ extend5 s 2 = v i ∧
      extend5 s 3 = v (i + 1) ∧ extend5 s 4 = v (i + 2) :=
  ⟨by change v (i - 2 + 0) = _; congr 1; omega,
   by change v (i - 2 + 1) = _; congr 1; omega,
   by change v (i - 2 + 2) = _; congr 1; omega,
   by change v (i - 2 + 3) = _; congr 1; omega,
   by change v (i - 2 + 4) = _; congr 1; omega⟩

private theorem integral_finset_range_sum (f : ℕ → ℝ → ℝ) (a b : ℝ) (M : ℕ)
    (hf : ∀ k < M, IntervalIntegrable (f k) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ k ∈ Finset.range M, f k x = ∑ k ∈ Finset.range M, ∫ x in a..b, f k x := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hsum : IntervalIntegrable (fun x ↦ ∑ k ∈ Finset.range m, f k x)
        MeasureTheory.volume a b := by
      clear ih; induction m with
      | zero => simp
      | succ l ihl =>
        simp only [Finset.sum_range_succ]
        exact (ihl fun k hk ↦ hf k (by omega)).add (hf l (by omega))
    simp only [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add hsum (hf m (by omega)), ih fun k hk ↦ hf k (by omega)]

private theorem integral_shifted_pow {dx : ℝ} (hdx : dx ≠ 0) (c a b : ℝ) (k : ℕ) :
    ∫ x in a..b, ((x - c) / dx) ^ k =
      dx / (k + 1 : ℝ) * (((b - c) / dx) ^ (k + 1) - ((a - c) / dx) ^ (k + 1)) := by
  let F : ℝ → ℝ := fun x ↦ dx / (k + 1 : ℝ) * ((x - c) * dx⁻¹) ^ (k + 1)
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (((x - c) / dx) ^ k) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ (y - c) * dx⁻¹) ((1 - 0) * dx⁻¹) x :=
      ((hasDerivAt_id x).sub (hasDerivAt_const x c)).mul_const dx⁻¹
    have h2 := HasDerivAt.const_mul (dx / (k + 1 : ℝ)) (HasDerivAt.pow h1 (k + 1))
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    convert h2 using 1
    simp only [div_eq_mul_inv, sub_zero, Nat.add_sub_cancel]; push_cast; field_simp [hdx, hk]
  have hint : IntervalIntegrable (fun x : ℝ ↦ ((x - c) / dx) ^ k) MeasureTheory.volume a b :=
    (by fun_prop : Continuous fun x : ℝ ↦ ((x - c) / dx) ^ k).intervalIntegrable a b
  simpa [F, div_eq_mul_inv, mul_sub] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private theorem cellAverageInt_local_pow {dx : ℝ} (hdx : dx ≠ 0) (i s : ℤ) (k : ℕ) :
    cellAverageInt dx (fun x ↦ ((x - cellCenter dx i) / dx) ^ k) (i + s) =
      (((s : ℝ) + 1 / 2) ^ (k + 1) - ((s : ℝ) - 1 / 2) ^ (k + 1)) / (k + 1 : ℝ) := by
  rw [cellAverageInt_def, smul_eq_mul, integral_shifted_pow hdx (cellCenter dx i)]
  have hR : (cellRightEdge dx (i + s) - cellCenter dx i) / dx = (s : ℝ) + 1 / 2 := by
    rw [cellRightEdge_def, cellCenter_def, Int.cast_add]; field_simp [hdx]; ring
  have hL : (cellLeftEdge dx (i + s) - cellCenter dx i) / dx = (s : ℝ) - 1 / 2 := by
    rw [cellLeftEdge_def, cellCenter_def, Int.cast_add]; field_simp [hdx]; ring
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [hR, hL]; field_simp [hdx, hk]

private theorem poly_eval_local_expansion {dx : ℝ} (hdx : dx ≠ 0) (P : Polynomial ℝ) {n : ℕ}
    (hP : P.degree ≤ (n : WithBot ℕ)) (i : ℤ) : ∃ c : ℕ → ℝ, ∀ x : ℝ,
      P.eval x = ∑ k ∈ Finset.range (n + 1), c k * ((x - cellCenter dx i) / dx) ^ k := by
  let L : Polynomial ℝ := Polynomial.C (cellCenter dx i) + Polynomial.C dx * Polynomial.X
  let Q : Polynomial ℝ := P.comp L
  have hL_deg : L.natDegree ≤ 1 := le_trans (Polynomial.natDegree_add_le _ _)
    (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by simp)))
  have hQ_deg : Q.natDegree < n + 1 := by
    have hPn := Polynomial.natDegree_le_of_degree_le hP
    have hmul := Nat.mul_le_mul hPn hL_deg
    have hcomp : Q.natDegree ≤ P.natDegree * L.natDegree := Polynomial.natDegree_comp_le
    omega
  refine ⟨fun k ↦ Q.coeff k, fun x ↦ ?_⟩
  have hx : L.eval ((x - cellCenter dx i) / dx) = x := by
    simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hdx]; ring
  have hQeq := Polynomial.as_sum_range_C_mul_X_pow' Q hQ_deg
  calc P.eval x = P.eval (L.eval ((x - cellCenter dx i) / dx)) := by rw [hx]
    _ = Q.eval ((x - cellCenter dx i) / dx) := Polynomial.eval_comp.symm
    _ = ∑ k ∈ Finset.range (n + 1), Q.coeff k * ((x - cellCenter dx i) / dx) ^ k := by
      conv_lhs => rw [hQeq, ← Polynomial.coe_evalRingHom, map_sum]; simp

private theorem cellAverageInt_sum_pow {dx : ℝ} (hdx : dx ≠ 0) (c : ℕ → ℝ) (n : ℕ) (i s : ℤ) :
    cellAverageInt dx
        (fun x ↦ ∑ k ∈ Finset.range (n + 1), c k * ((x - cellCenter dx i) / dx) ^ k) (i + s) =
      ∑ k ∈ Finset.range (n + 1),
        c k * ((((s : ℝ) + 1 / 2) ^ (k + 1) - ((s : ℝ) - 1 / 2) ^ (k + 1)) / (k + 1 : ℝ)) := by
  rw [cellAverageInt_def, smul_eq_mul, integral_finset_range_sum _ _ _ (n + 1) fun k _ ↦
    (by fun_prop : Continuous fun x : ℝ ↦
      c k * ((x - cellCenter dx i) / dx) ^ k).intervalIntegrable _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h := cellAverageInt_local_pow hdx i s k
  rw [cellAverageInt_def, smul_eq_mul] at h
  rw [intervalIntegral.integral_const_mul, ← mul_left_comm, h]
private theorem cellAverageInt_sum_pow_zero {dx : ℝ} (hdx : dx ≠ 0) (c : ℕ → ℝ) (n : ℕ) (i : ℤ) :
    cellAverageInt dx
        (fun x ↦ ∑ k ∈ Finset.range (n + 1), c k * ((x - cellCenter dx i) / dx) ^ k) i =
      ∑ k ∈ Finset.range (n + 1),
        c k * ((((0 : ℝ) + 1 / 2) ^ (k + 1) - ((0 : ℝ) - 1 / 2) ^ (k + 1)) / (k + 1 : ℝ)) := by
  simpa using cellAverageInt_sum_pow hdx c n i 0

private theorem stencil_reproduces_poly_of_moments {M : ℕ} (w : Fin M → ℝ) (off : Fin M → ℤ)
    (ξ : ℝ) (n : ℕ)
    (hmom : ∀ k ∈ Finset.range (n + 1), ∑ l : Fin M,
      w l * ((((off l : ℝ) + 1 / 2) ^ (k + 1) - ((off l : ℝ) - 1 / 2) ^ (k + 1)) /
        (k + 1 : ℝ)) = ξ ^ k)
    {dx : ℝ} (hdx : dx ≠ 0) (P : Polynomial ℝ) (hP : P.degree ≤ (n : WithBot ℕ)) (i : ℤ) :
    (∑ l : Fin M, w l * cellAverageInt dx (fun x ↦ P.eval x) (i + off l)) =
      P.eval (cellCenter dx i + ξ * dx) := by
  obtain ⟨c, hc⟩ := poly_eval_local_expansion hdx P hP i
  rw [funext hc]; simp_rw [cellAverageInt_sum_pow hdx c n i, Finset.mul_sum]; rw [Finset.sum_comm]
  have hξ : (cellCenter dx i + ξ * dx - cellCenter dx i) / dx = ξ := by field_simp [hdx]; ring
  rw [hc (cellCenter dx i + ξ * dx), hξ]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← hmom k hk, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem sqrt3_bounds :
    17320508 / 10000000 < Real.sqrt 3 ∧ Real.sqrt 3 < 17320509 / 10000000 :=
  ⟨by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17320508 / 10000000)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num),
   (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
private theorem sqrt15_bounds :
    38729833 / 10000000 < Real.sqrt 15 ∧ Real.sqrt 15 < 38729834 / 10000000 :=
  ⟨by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 38729833 / 10000000)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num),
   (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
private theorem inv_two_mul_sqrt3 : 1 / (2 * Real.sqrt 3) = Real.sqrt 3 / 6 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := fun h ↦ by rw [h, mul_zero] at hsq; norm_num at hsq
  field_simp [hne]; linarith
private theorem neg_inv_two_mul_sqrt3 : -1 / (2 * Real.sqrt 3) = -Real.sqrt 3 / 6 := by
  calc -1 / (2 * Real.sqrt 3) = -(1 / (2 * Real.sqrt 3)) := by ring
    _ = -Real.sqrt 3 / 6 := by rw [inv_two_mul_sqrt3]; ring

/-! ### Step 1: 1D Cell-Average-to-Interface Reconstructions (`Upwind3`, `Upwind5`, `WENO5`) -/

/-- Candidate two-cell linear substencil approximations at $x_{i+1/2}^-$ from cell averages `v`. -/
noncomputable def upwind3SubMinus (v : ℤ → ℝ) (i : ℤ) : Fin 2 → ℝ :=
  ![(1 / 2) * (v i + v (i + 1)), (1 / 2) * (-v (i - 1) + 3 * v i)]
/-- Mirror-symmetric candidate two-cell substencil approximations at $x_{i-1/2}^+$ from cell $i$. -/
noncomputable def upwind3SubPlus (v : ℤ → ℝ) (i : ℤ) : Fin 2 → ℝ :=
  ![(1 / 2) * (v i + v (i - 1)), (1 / 2) * (-v (i + 1) + 3 * v i)]
/-- Ideal third-order linear weights $\omega_0 = 2/3, \omega_1 = 1/3$ for `Upwind3` Step 1. -/
noncomputable def upwind3Step1Weights : Fin 2 → ℝ := ![2 / 3, 1 / 3]
/-- Third-order upwind-biased Step 1 interface reconstruction $\widetilde{u}_{i+1/2}^-$. -/
noncomputable def upwind3Step1Minus (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑ r : Fin 2, upwind3Step1Weights r * upwind3SubMinus v i r
/-- Mirror-symmetric third-order upwind-biased Step 1 reconstruction $\widetilde{u}_{i-1/2}^+$. -/
noncomputable def upwind3Step1Plus (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑ r : Fin 2, upwind3Step1Weights r * upwind3SubPlus v i r
/-- Centered 3-cell linear stencil weights `![-1/6, 5/6, 1/3]` on $(v_{i-1}, v_i, v_{i+1})$. -/
noncomputable def upwind3Step1Stencil : Fin 3 → ℝ := ![-1 / 6, 5 / 6, 1 / 3]
/-- Centered 3-cell linear stencil weights `![1/3, 5/6, -1/6]` for `upwind3Step1Plus`. -/
noncomputable def upwind3Step1PlusStencil : Fin 3 → ℝ := ![1 / 3, 5 / 6, -1 / 6]

theorem upwind3SubMinus_def (v : ℤ → ℝ) (i : ℤ) :
    upwind3SubMinus v i = ![(1 / 2) * (v i + v (i + 1)), (1 / 2) * (-v (i - 1) + 3 * v i)] := by rfl
theorem upwind3SubPlus_def (v : ℤ → ℝ) (i : ℤ) :
    upwind3SubPlus v i = ![(1 / 2) * (v i + v (i - 1)), (1 / 2) * (-v (i + 1) + 3 * v i)] := by rfl
theorem upwind3Step1Weights_def : upwind3Step1Weights = ![2 / 3, 1 / 3] := by rfl
theorem upwind3Step1Minus_def (v : ℤ → ℝ) (i : ℤ) :
    upwind3Step1Minus v i = ∑ r : Fin 2, upwind3Step1Weights r * upwind3SubMinus v i r := by rfl
theorem upwind3Step1Plus_def (v : ℤ → ℝ) (i : ℤ) :
    upwind3Step1Plus v i = ∑ r : Fin 2, upwind3Step1Weights r * upwind3SubPlus v i r := by rfl
theorem upwind3Step1Stencil_def : upwind3Step1Stencil = ![-1 / 6, 5 / 6, 1 / 3] := by rfl
theorem upwind3Step1PlusStencil_def : upwind3Step1PlusStencil = ![1 / 3, 5 / 6, -1 / 6] := by rfl
@[simp, grind =] theorem upwind3SubMinus_zero (v : ℤ → ℝ) (i : ℤ) :
    upwind3SubMinus v i 0 = (1 / 2) * (v i + v (i + 1)) := by rfl
@[simp, grind =] theorem upwind3SubMinus_one (v : ℤ → ℝ) (i : ℤ) :
    upwind3SubMinus v i 1 = (1 / 2) * (-v (i - 1) + 3 * v i) := by rfl
@[simp, grind =] theorem upwind3SubPlus_zero (v : ℤ → ℝ) (i : ℤ) :
    upwind3SubPlus v i 0 = (1 / 2) * (v i + v (i - 1)) := by rfl
@[simp, grind =] theorem upwind3SubPlus_one (v : ℤ → ℝ) (i : ℤ) :
    upwind3SubPlus v i 1 = (1 / 2) * (-v (i + 1) + 3 * v i) := by rfl
@[simp, grind =] theorem upwind3Step1Weights_zero : upwind3Step1Weights 0 = 2 / 3 := by rfl
@[simp, grind =] theorem upwind3Step1Weights_one : upwind3Step1Weights 1 = 1 / 3 := by rfl
theorem upwind3Step1Weights_pos (r : Fin 2) : 0 < upwind3Step1Weights r := by
  rcases fin2_eq r with rfl | rfl <;> norm_num
@[grind =] theorem sum_upwind3Step1Weights : ∑ r : Fin 2, upwind3Step1Weights r = 1 := by
  simp [Fin.sum_univ_two]; norm_num

private theorem sum_shift3 (w : Fin 3 → ℝ) (g : ℤ → ℝ) (i : ℤ) :
    (∑ s : Fin 3, w s * g (i - 1 + s)) = ∑ s : Fin 3, w s * g (i + ![-1, 0, 1] s) := by
  simp only [Fin.sum_univ_three, v3_0, v3_1, v3_2, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero, sub_add_cancel]
  have h0 : i + -1 = i - 1 := by omega
  have h2 : i - 1 + 2 = i + 1 := by omega
  rw [h0, h2]
private theorem sum_shift5 (w : Fin 5 → ℝ) (g : ℤ → ℝ) (i : ℤ) :
    (∑ s : Fin 5, w s * g (i - 2 + s)) = ∑ s : Fin 5, w s * g (i + ![-2, -1, 0, 1, 2] s) := by
  simp only [Fin.sum_univ_five, v5_0, v5_1, v5_2, v5_3, v5_4]
  have a0 : i - 2 + ((0 : Fin 5) : ℤ) = i + -2 := by change i - 2 + 0 = i + -2; omega
  have a1 : i - 2 + ((1 : Fin 5) : ℤ) = i + -1 := by change i - 2 + 1 = i + -1; omega
  have a2 : i - 2 + ((2 : Fin 5) : ℤ) = i + 0 := by change i - 2 + 2 = i + 0; omega
  have a3 : i - 2 + ((3 : Fin 5) : ℤ) = i + 1 := by change i - 2 + 3 = i + 1; omega
  have a4 : i - 2 + ((4 : Fin 5) : ℤ) = i + 2 := by change i - 2 + 4 = i + 2; omega
  rw [a0, a1, a2, a3, a4]

/-- Centered 3-cell stencil expansion of `upwind3Step1Minus` over $\{i - 1, i, i + 1\}$. -/
theorem upwind3Step1Minus_eq_stencil (v : ℤ → ℝ) (i : ℤ) :
    upwind3Step1Minus v i = ∑ s : Fin 3, upwind3Step1Stencil s * v (i - 1 + s) := by
  rw [sum_shift3, upwind3Step1Minus_def, Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [upwind3Step1Stencil, v3_0, v3_1, v3_2, add_zero, upwind3Step1Weights_zero,
    upwind3Step1Weights_one, upwind3SubMinus_zero, upwind3SubMinus_one]
  have h0 : i + -1 = i - 1 := by omega
  rw [h0]; ring
/-- Centered 3-cell stencil expansion of `upwind3Step1Plus` over $\{i - 1, i, i + 1\}$. -/
theorem upwind3Step1Plus_eq_stencil (v : ℤ → ℝ) (i : ℤ) :
    upwind3Step1Plus v i = ∑ s : Fin 3, upwind3Step1PlusStencil s * v (i - 1 + s) := by
  rw [sum_shift3, upwind3Step1Plus_def, Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [upwind3Step1PlusStencil, v3_0, v3_1, v3_2, add_zero, upwind3Step1Weights_zero,
    upwind3Step1Weights_one, upwind3SubPlus_zero, upwind3SubPlus_one]
  have h0 : i + -1 = i - 1 := by omega
  rw [h0]; ring
@[simp] theorem upwind3Step1Minus_const (c : ℝ) (i : ℤ) : upwind3Step1Minus (fun _ ↦ c) i = c := by
  rw [upwind3Step1Minus_eq_stencil, Fin.sum_univ_three]; simp [upwind3Step1Stencil]; ring
@[simp] theorem upwind3Step1Plus_const (c : ℝ) (i : ℤ) : upwind3Step1Plus (fun _ ↦ c) i = c := by
  rw [upwind3Step1Plus_eq_stencil, Fin.sum_univ_three]; simp [upwind3Step1PlusStencil]; ring

/-- Mirror reflection identity relating `upwind3Step1Plus` and `upwind3Step1Minus`. -/
theorem upwind3Step1Plus_eq_reflect (v : ℤ → ℝ) (i : ℤ) :
    upwind3Step1Plus v i = upwind3Step1Minus (fun k ↦ v (2 * i - k)) i := by
  simp only [upwind3Step1Plus_def, upwind3Step1Minus_def, Fin.sum_univ_two, upwind3SubPlus_zero,
    upwind3SubPlus_one, upwind3SubMinus_zero, upwind3SubMinus_one]
  have h0 : 2 * i - i = i := by omega
  have h1 : 2 * i - (i + 1) = i - 1 := by omega
  have h2 : 2 * i - (i - 1) = i + 1 := by omega
  rw [h0, h1, h2]
/-- Exact quadratic polynomial cell-average reproduction for `upwind3Step1Minus`. -/
theorem upwind3Step1Minus_poly_exact {dx : ℝ} (hdx : dx ≠ 0) (P : Polynomial ℝ)
    (hP : P.degree ≤ 2) (i : ℤ) :
    upwind3Step1Minus (cellAverageInt dx (fun x ↦ P.eval x)) i = P.eval (cellRightEdge dx i) := by
  have hedge : cellRightEdge dx i = cellCenter dx i + (1 / 2 : ℝ) * dx := by
    rw [cellRightEdge_def, cellCenter_def]; ring
  rw [upwind3Step1Minus_eq_stencil, sum_shift3, hedge]
  refine stencil_reproduces_poly_of_moments upwind3Step1Stencil ![-1, 0, 1] (1 / 2) 2 ?_ hdx P hP i
  intro k hk; fin_cases hk <;> simp [Fin.sum_univ_three, upwind3Step1Stencil_def] <;> norm_num
/-- Exact quadratic polynomial cell-average reproduction for `upwind3Step1Plus`. -/
theorem upwind3Step1Plus_poly_exact {dx : ℝ} (hdx : dx ≠ 0) (P : Polynomial ℝ)
    (hP : P.degree ≤ 2) (i : ℤ) :
    upwind3Step1Plus (cellAverageInt dx (fun x ↦ P.eval x)) i = P.eval (cellLeftEdge dx i) := by
  have hedge : cellLeftEdge dx i = cellCenter dx i + (-1 / 2 : ℝ) * dx := by
    rw [cellLeftEdge_def, cellCenter_def]; ring
  rw [upwind3Step1Plus_eq_stencil, sum_shift3, hedge]
  refine stencil_reproduces_poly_of_moments upwind3Step1PlusStencil ![-1, 0, 1] (-1 / 2) 2 ?_ hdx P
    hP i
  intro k hk; fin_cases hk <;> simp [Fin.sum_univ_three, upwind3Step1PlusStencil_def] <;> norm_num
/-- Degree-sharpness witness for `Upwind3` Step 1 on $P(x) = x^3$ at $\Delta x = 1, i = 0$. -/
theorem upwind3Step1Minus_cubic_ne :
    upwind3Step1Minus (cellAverageInt 1 (fun x ↦ (Polynomial.X ^ 3 : Polynomial ℝ).eval x)) 0 ≠
      (Polynomial.X ^ 3 : Polynomial ℝ).eval (cellRightEdge 1 0) := by
  have havg : ∀ s : ℤ, cellAverageInt 1 (fun x ↦ (Polynomial.X ^ 3 : Polynomial ℝ).eval x) s =
      (((s : ℝ) + 1 / 2) ^ 4 - ((s : ℝ) - 1 / 2) ^ 4) / (3 + 1 : ℝ) := fun s ↦ by
    simpa [cellCenter_zero, Polynomial.eval_pow, Polynomial.eval_X] using
      cellAverageInt_local_pow one_ne_zero 0 s 3
  rw [upwind3Step1Minus_eq_stencil, Fin.sum_univ_three]; simp_rw [havg]
  simp only [upwind3Step1Stencil, v3_0, v3_1, v3_2, Fin.val_zero, Fin.val_one, Fin.val_two,
    Polynomial.eval_pow, Polynomial.eval_X, cellRightEdge_def]; norm_num

/-- Candidate three-cell quadratic substencil approximations at $x_{i+1/2}^-$. -/
noncomputable def upwind5SubMinus (v : ℤ → ℝ) (i : ℤ) : Fin 3 → ℝ :=
  ![(1 / 6) * (2 * v i + 5 * v (i + 1) - v (i + 2)),
    (1 / 6) * (-v (i - 1) + 5 * v i + 2 * v (i + 1)),
    (1 / 6) * (2 * v (i - 2) - 7 * v (i - 1) + 11 * v i)]
/-- Mirror-symmetric candidate three-cell quadratic substencil approximations at $x_{i-1/2}^+$. -/
noncomputable def upwind5SubPlus (v : ℤ → ℝ) (i : ℤ) : Fin 3 → ℝ :=
  ![(1 / 6) * (2 * v i + 5 * v (i - 1) - v (i - 2)),
    (1 / 6) * (-v (i + 1) + 5 * v i + 2 * v (i - 1)),
    (1 / 6) * (2 * v (i + 2) - 7 * v (i + 1) + 11 * v i)]
/-- Ideal fifth-order linear weights $d_0 = 3/10, d_1 = 3/5, d_2 = 1/10$ for Step 1. -/
noncomputable def upwind5Step1Weights : Fin 3 → ℝ := ![3 / 10, 3 / 5, 1 / 10]
/-- Fifth-order upwind-biased Step 1 interface reconstruction $\widetilde{u}_{i+1/2}^-$. -/
noncomputable def upwind5Step1Minus (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑ r : Fin 3, upwind5Step1Weights r * upwind5SubMinus v i r
/-- Mirror-symmetric fifth-order upwind-biased Step 1 reconstruction $\widetilde{u}_{i-1/2}^+$. -/
noncomputable def upwind5Step1Plus (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑ r : Fin 3, upwind5Step1Weights r * upwind5SubPlus v i r
/-- Centered 5-cell linear stencil weights `![1/30, -13/60, 47/60, 9/20, -1/20]`. -/
noncomputable def upwind5Step1Stencil : Fin 5 → ℝ := ![1 / 30, -13 / 60, 47 / 60, 9 / 20, -1 / 20]
/-- Centered 5-cell linear stencil weights `![-1/20, 9/20, 47/60, -13/60, 1/30]` for `Plus`. -/
noncomputable def upwind5Step1PlusStencil : Fin 5 → ℝ :=
  ![-1 / 20, 9 / 20, 47 / 60, -13 / 60, 1 / 30]

theorem upwind5SubMinus_def (v : ℤ → ℝ) (i : ℤ) : upwind5SubMinus v i =
    ![(1 / 6) * (2 * v i + 5 * v (i + 1) - v (i + 2)),
      (1 / 6) * (-v (i - 1) + 5 * v i + 2 * v (i + 1)),
      (1 / 6) * (2 * v (i - 2) - 7 * v (i - 1) + 11 * v i)] := by rfl
theorem upwind5SubPlus_def (v : ℤ → ℝ) (i : ℤ) : upwind5SubPlus v i =
    ![(1 / 6) * (2 * v i + 5 * v (i - 1) - v (i - 2)),
      (1 / 6) * (-v (i + 1) + 5 * v i + 2 * v (i - 1)),
      (1 / 6) * (2 * v (i + 2) - 7 * v (i + 1) + 11 * v i)] := by rfl
theorem upwind5Step1Weights_def : upwind5Step1Weights = ![3 / 10, 3 / 5, 1 / 10] := by rfl
theorem upwind5Step1Minus_def (v : ℤ → ℝ) (i : ℤ) :
    upwind5Step1Minus v i = ∑ r : Fin 3, upwind5Step1Weights r * upwind5SubMinus v i r := by rfl
theorem upwind5Step1Plus_def (v : ℤ → ℝ) (i : ℤ) :
    upwind5Step1Plus v i = ∑ r : Fin 3, upwind5Step1Weights r * upwind5SubPlus v i r := by rfl
theorem upwind5Step1Stencil_def :
    upwind5Step1Stencil = ![1 / 30, -13 / 60, 47 / 60, 9 / 20, -1 / 20] := by rfl
theorem upwind5Step1PlusStencil_def :
    upwind5Step1PlusStencil = ![-1 / 20, 9 / 20, 47 / 60, -13 / 60, 1 / 30] := by rfl
@[simp, grind =] theorem upwind5SubMinus_zero (v : ℤ → ℝ) (i : ℤ) :
    upwind5SubMinus v i 0 = (1 / 6) * (2 * v i + 5 * v (i + 1) - v (i + 2)) := by rfl
@[simp, grind =] theorem upwind5SubMinus_one (v : ℤ → ℝ) (i : ℤ) :
    upwind5SubMinus v i 1 = (1 / 6) * (-v (i - 1) + 5 * v i + 2 * v (i + 1)) := by rfl
@[simp, grind =] theorem upwind5SubMinus_two (v : ℤ → ℝ) (i : ℤ) :
    upwind5SubMinus v i 2 = (1 / 6) * (2 * v (i - 2) - 7 * v (i - 1) + 11 * v i) := by rfl
@[simp, grind =] theorem upwind5SubPlus_zero (v : ℤ → ℝ) (i : ℤ) :
    upwind5SubPlus v i 0 = (1 / 6) * (2 * v i + 5 * v (i - 1) - v (i - 2)) := by rfl
@[simp, grind =] theorem upwind5SubPlus_one (v : ℤ → ℝ) (i : ℤ) :
    upwind5SubPlus v i 1 = (1 / 6) * (-v (i + 1) + 5 * v i + 2 * v (i - 1)) := by rfl
@[simp, grind =] theorem upwind5SubPlus_two (v : ℤ → ℝ) (i : ℤ) :
    upwind5SubPlus v i 2 = (1 / 6) * (2 * v (i + 2) - 7 * v (i + 1) + 11 * v i) := by rfl
@[simp, grind =] theorem upwind5Step1Weights_zero : upwind5Step1Weights 0 = 3 / 10 := by rfl
@[simp, grind =] theorem upwind5Step1Weights_one : upwind5Step1Weights 1 = 3 / 5 := by rfl
@[simp, grind =] theorem upwind5Step1Weights_two : upwind5Step1Weights 2 = 1 / 10 := by rfl
theorem upwind5Step1Weights_pos (r : Fin 3) : 0 < upwind5Step1Weights r := by
  rcases fin3_eq r with rfl | rfl | rfl <;> norm_num
theorem upwind5Step1Weights_nonneg (r : Fin 3) : 0 ≤ upwind5Step1Weights r :=
  (upwind5Step1Weights_pos r).le
@[simp, grind =] theorem sum_upwind5Step1Weights : ∑ r : Fin 3, upwind5Step1Weights r = 1 := by
  simp [Fin.sum_univ_three]; norm_num

/-- Centered 5-cell stencil expansion of `upwind5Step1Minus`. -/
theorem upwind5Step1Minus_eq_stencil (v : ℤ → ℝ) (i : ℤ) :
    upwind5Step1Minus v i = ∑ s : Fin 5, upwind5Step1Stencil s * v (i - 2 + s) := by
  rw [sum_shift5, upwind5Step1Minus_def, Fin.sum_univ_three, Fin.sum_univ_five]
  simp only [upwind5Step1Stencil, v5_0, v5_1, v5_2, v5_3, v5_4, add_zero,
    upwind5Step1Weights_zero, upwind5Step1Weights_one, upwind5Step1Weights_two,
    upwind5SubMinus_zero, upwind5SubMinus_one, upwind5SubMinus_two]
  have h1 : i + -2 = i - 2 := by omega
  have h2 : i + -1 = i - 1 := by omega
  rw [h1, h2]; ring
/-- Centered 5-cell stencil expansion of `upwind5Step1Plus`. -/
theorem upwind5Step1Plus_eq_stencil (v : ℤ → ℝ) (i : ℤ) :
    upwind5Step1Plus v i = ∑ s : Fin 5, upwind5Step1PlusStencil s * v (i - 2 + s) := by
  rw [sum_shift5, upwind5Step1Plus_def, Fin.sum_univ_three, Fin.sum_univ_five]
  simp only [upwind5Step1PlusStencil, v5_0, v5_1, v5_2, v5_3, v5_4, add_zero,
    upwind5Step1Weights_zero, upwind5Step1Weights_one, upwind5Step1Weights_two,
    upwind5SubPlus_zero, upwind5SubPlus_one, upwind5SubPlus_two]
  have h1 : i + -2 = i - 2 := by omega
  have h2 : i + -1 = i - 1 := by omega
  rw [h1, h2]; ring
@[simp] theorem upwind5Step1Minus_const (c : ℝ) (i : ℤ) : upwind5Step1Minus (fun _ ↦ c) i = c := by
  rw [upwind5Step1Minus_eq_stencil, Fin.sum_univ_five]; simp [upwind5Step1Stencil]; ring
@[simp] theorem upwind5Step1Plus_const (c : ℝ) (i : ℤ) : upwind5Step1Plus (fun _ ↦ c) i = c := by
  rw [upwind5Step1Plus_eq_stencil, Fin.sum_univ_five]; simp [upwind5Step1PlusStencil]; ring
/-- Mirror reflection identity relating `upwind5Step1Plus` and `upwind5Step1Minus`. -/
theorem upwind5Step1Plus_eq_reflect (v : ℤ → ℝ) (i : ℤ) :
    upwind5Step1Plus v i = upwind5Step1Minus (fun k ↦ v (2 * i - k)) i := by
  simp only [upwind5Step1Plus_def, upwind5Step1Minus_def, Fin.sum_univ_three, upwind5SubPlus_zero,
    upwind5SubPlus_one, upwind5SubPlus_two, upwind5SubMinus_zero, upwind5SubMinus_one,
    upwind5SubMinus_two]
  have h0 : 2 * i - i = i := by omega
  have h1 : 2 * i - (i + 1) = i - 1 := by omega
  have h2 : 2 * i - (i + 2) = i - 2 := by omega
  have h3 : 2 * i - (i - 1) = i + 1 := by omega
  have h4 : 2 * i - (i - 2) = i + 2 := by omega
  rw [h0, h1, h2, h3, h4]
/-- Exact quartic polynomial cell-average reproduction for `upwind5Step1Minus`. -/
theorem upwind5Step1Minus_poly_exact {dx : ℝ} (hdx : dx ≠ 0) (P : Polynomial ℝ)
    (hP : P.degree ≤ 4) (i : ℤ) :
    upwind5Step1Minus (cellAverageInt dx (fun x ↦ P.eval x)) i = P.eval (cellRightEdge dx i) := by
  have hedge : cellRightEdge dx i = cellCenter dx i + (1 / 2 : ℝ) * dx := by
    rw [cellRightEdge_def, cellCenter_def]; ring
  rw [upwind5Step1Minus_eq_stencil, sum_shift5, hedge]
  refine stencil_reproduces_poly_of_moments upwind5Step1Stencil ![-2, -1, 0, 1, 2] (1 / 2) 4 ?_
    hdx P hP i
  intro k hk; fin_cases hk <;> simp [Fin.sum_univ_five, upwind5Step1Stencil_def] <;> norm_num
/-- Exact quartic polynomial cell-average reproduction for `upwind5Step1Plus`. -/
theorem upwind5Step1Plus_poly_exact {dx : ℝ} (hdx : dx ≠ 0) (P : Polynomial ℝ)
    (hP : P.degree ≤ 4) (i : ℤ) :
    upwind5Step1Plus (cellAverageInt dx (fun x ↦ P.eval x)) i = P.eval (cellLeftEdge dx i) := by
  have hedge : cellLeftEdge dx i = cellCenter dx i + (-1 / 2 : ℝ) * dx := by
    rw [cellLeftEdge_def, cellCenter_def]; ring
  rw [upwind5Step1Plus_eq_stencil, sum_shift5, hedge]
  refine stencil_reproduces_poly_of_moments upwind5Step1PlusStencil ![-2, -1, 0, 1, 2] (-1 / 2) 4
    ?_ hdx P hP i
  intro k hk; fin_cases hk <;> simp [Fin.sum_univ_five, upwind5Step1PlusStencil_def] <;> norm_num
/-- Degree-sharpness witness for `Upwind5` Step 1 on $P(x) = x^5$ at $\Delta x = 1, i = 0$. -/
theorem upwind5Step1Minus_quintic_ne :
    upwind5Step1Minus (cellAverageInt 1 (fun x ↦ (Polynomial.X ^ 5 : Polynomial ℝ).eval x)) 0 ≠
      (Polynomial.X ^ 5 : Polynomial ℝ).eval (cellRightEdge 1 0) := by
  have havg : ∀ s : ℤ, cellAverageInt 1 (fun x ↦ (Polynomial.X ^ 5 : Polynomial ℝ).eval x) s =
      (((s : ℝ) + 1 / 2) ^ 6 - ((s : ℝ) - 1 / 2) ^ 6) / (5 + 1 : ℝ) := fun s ↦ by
    simpa [cellCenter_zero, Polynomial.eval_pow, Polynomial.eval_X] using
      cellAverageInt_local_pow one_ne_zero 0 s 5
  rw [upwind5Step1Minus_eq_stencil, sum_shift5, Fin.sum_univ_five]; simp_rw [havg]
  simp only [upwind5Step1Stencil, v5_0, v5_1, v5_2, v5_3, v5_4, Polynomial.eval_pow,
    Polynomial.eval_X, cellRightEdge_def]; norm_num

/-! ### WENO5 Smoothness Indicators, Quadratic Substencil Polynomials, & Jiang–Shu Identity -/

/-- Classical fifth-order Jiang–Shu smoothness indicators $\beta_0, \beta_1, \beta_2$. -/
noncomputable def weno5Smoothness (v : ℤ → ℝ) (i : ℤ) : Fin 3 → ℝ :=
  ![(13 / 12) * (v i - 2 * v (i + 1) + v (i + 2)) ^ 2 +
      (1 / 4) * (3 * v i - 4 * v (i + 1) + v (i + 2)) ^ 2,
    (13 / 12) * (v (i - 1) - 2 * v i + v (i + 1)) ^ 2 + (1 / 4) * (v (i - 1) - v (i + 1)) ^ 2,
    (13 / 12) * (v (i - 2) - 2 * v (i - 1) + v i) ^ 2 +
      (1 / 4) * (v (i - 2) - 4 * v (i - 1) + 3 * v i) ^ 2]
/-- Mirror-symmetric fifth-order Jiang–Shu smoothness indicators for $x_{i-1/2}^+$. -/
noncomputable def weno5SmoothnessPlus (v : ℤ → ℝ) (i : ℤ) : Fin 3 → ℝ :=
  ![(13 / 12) * (v i - 2 * v (i - 1) + v (i - 2)) ^ 2 +
      (1 / 4) * (3 * v i - 4 * v (i - 1) + v (i - 2)) ^ 2,
    (13 / 12) * (v (i + 1) - 2 * v i + v (i - 1)) ^ 2 + (1 / 4) * (v (i + 1) - v (i - 1)) ^ 2,
    (13 / 12) * (v (i + 2) - 2 * v (i + 1) + v i) ^ 2 +
      (1 / 4) * (v (i + 2) - 4 * v (i + 1) + 3 * v i) ^ 2]

theorem weno5Smoothness_def (v : ℤ → ℝ) (i : ℤ) :
    weno5Smoothness v i =
      ![(13 / 12) * (v i - 2 * v (i + 1) + v (i + 2)) ^ 2 +
          (1 / 4) * (3 * v i - 4 * v (i + 1) + v (i + 2)) ^ 2,
        (13 / 12) * (v (i - 1) - 2 * v i + v (i + 1)) ^ 2 +
          (1 / 4) * (v (i - 1) - v (i + 1)) ^ 2,
        (13 / 12) * (v (i - 2) - 2 * v (i - 1) + v i) ^ 2 +
          (1 / 4) * (v (i - 2) - 4 * v (i - 1) + 3 * v i) ^ 2] := by rfl
theorem weno5SmoothnessPlus_def (v : ℤ → ℝ) (i : ℤ) :
    weno5SmoothnessPlus v i =
      ![(13 / 12) * (v i - 2 * v (i - 1) + v (i - 2)) ^ 2 +
          (1 / 4) * (3 * v i - 4 * v (i - 1) + v (i - 2)) ^ 2,
        (13 / 12) * (v (i + 1) - 2 * v i + v (i - 1)) ^ 2 +
          (1 / 4) * (v (i + 1) - v (i - 1)) ^ 2,
        (13 / 12) * (v (i + 2) - 2 * v (i + 1) + v i) ^ 2 +
          (1 / 4) * (v (i + 2) - 4 * v (i + 1) + 3 * v i) ^ 2] := by rfl
@[simp, grind =] theorem weno5Smoothness_zero (v : ℤ → ℝ) (i : ℤ) :
    weno5Smoothness v i 0 = (13 / 12) * (v i - 2 * v (i + 1) + v (i + 2)) ^ 2 +
      (1 / 4) * (3 * v i - 4 * v (i + 1) + v (i + 2)) ^ 2 := by rfl
@[simp, grind =] theorem weno5Smoothness_one (v : ℤ → ℝ) (i : ℤ) :
    weno5Smoothness v i 1 = (13 / 12) * (v (i - 1) - 2 * v i + v (i + 1)) ^ 2 +
      (1 / 4) * (v (i - 1) - v (i + 1)) ^ 2 := by rfl
@[simp, grind =] theorem weno5Smoothness_two (v : ℤ → ℝ) (i : ℤ) :
    weno5Smoothness v i 2 = (13 / 12) * (v (i - 2) - 2 * v (i - 1) + v i) ^ 2 +
      (1 / 4) * (v (i - 2) - 4 * v (i - 1) + 3 * v i) ^ 2 := by rfl
theorem weno5Smoothness_nonneg (v : ℤ → ℝ) (i : ℤ) (r : Fin 3) : 0 ≤ weno5Smoothness v i r := by
  rcases fin3_eq r with rfl | rfl | rfl <;>
    simp only [weno5Smoothness_zero, weno5Smoothness_one, weno5Smoothness_two] <;> positivity
theorem weno5SmoothnessPlus_nonneg (v : ℤ → ℝ) (i : ℤ) (r : Fin 3) :
    0 ≤ weno5SmoothnessPlus v i r := by
  rcases fin3_eq r with rfl | rfl | rfl <;>
    simp only [weno5SmoothnessPlus_def, v3_0, v3_1, v3_2] <;> positivity
@[simp] theorem weno5Smoothness_const (c : ℝ) (i : ℤ) (r : Fin 3) :
    weno5Smoothness (fun _ ↦ c) i r = 0 := by
  rcases fin3_eq r with rfl | rfl | rfl <;> simp <;> ring
@[simp] theorem weno5SmoothnessPlus_const (c : ℝ) (i : ℤ) (r : Fin 3) :
    weno5SmoothnessPlus (fun _ ↦ c) i r = 0 := by
  rcases fin3_eq r with rfl | rfl | rfl <;> simp [weno5SmoothnessPlus_def] <;> ring

/-- Unique quadratic reconstruction polynomial matching `v` on $\{i - r, i - r + 1, i - r + 2\}$. -/
noncomputable def weno5SubstencilPoly (dx : ℝ) (v : ℤ → ℝ) (i : ℤ) (r : Fin 3) : Polynomial ℝ :=
  let v₀ := v (i - r + 0); let v₁ := v (i - r + 1); let v₂ := v (i - r + 2)
  let z := Polynomial.C dx⁻¹ * (Polynomial.X - Polynomial.C (cellCenter dx (i - r + 1)))
  Polynomial.C ((-1 / 24) * v₀ + (13 / 12) * v₁ - (1 / 24) * v₂) +
    Polynomial.C ((v₂ - v₀) / 2) * z + Polynomial.C ((v₀ - 2 * v₁ + v₂) / 2) * z ^ 2

theorem weno5SubstencilPoly_def (dx : ℝ) (v : ℤ → ℝ) (i : ℤ) (r : Fin 3) :
    weno5SubstencilPoly dx v i r =
      let v₀ := v (i - r + 0); let v₁ := v (i - r + 1); let v₂ := v (i - r + 2)
      let z := Polynomial.C dx⁻¹ * (Polynomial.X - Polynomial.C (cellCenter dx (i - r + 1)))
      Polynomial.C ((-1 / 24) * v₀ + (13 / 12) * v₁ - (1 / 24) * v₂) +
        Polynomial.C ((v₂ - v₀) / 2) * z + Polynomial.C ((v₀ - 2 * v₁ + v₂) / 2) * z ^ 2 := by rfl

theorem weno5SubstencilPoly_eval (dx : ℝ) (v : ℤ → ℝ) (i : ℤ) (r : Fin 3) (x : ℝ) :
    (weno5SubstencilPoly dx v i r).eval x =
      let v₀ := v (i - r + 0); let v₁ := v (i - r + 1); let v₂ := v (i - r + 2)
      let z := (x - cellCenter dx (i - r + 1)) / dx
      ((-1 / 24) * v₀ + (13 / 12) * v₁ - (1 / 24) * v₂) +
        ((v₂ - v₀) / 2) * z + ((v₀ - 2 * v₁ + v₂) / 2) * z ^ 2 := by
  simp only [weno5SubstencilPoly_def, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, div_eq_inv_mul]

/-- Every substencil polynomial `weno5SubstencilPoly dx v i r` has degree at most `2`. -/
theorem weno5SubstencilPoly_degree_le (dx : ℝ) (v : ℤ → ℝ) (i : ℤ) (r : Fin 3) :
    (weno5SubstencilPoly dx v i r).degree ≤ 2 := by
  dsimp only [weno5SubstencilPoly]
  set z : Polynomial ℝ :=
    Polynomial.C dx⁻¹ * (Polynomial.X - Polynomial.C (cellCenter dx (i - r + 1)))
  have hz : z.degree ≤ 1 := by
    refine le_trans (Polynomial.degree_mul_le _ _) ?_
    have hsub : (Polynomial.X - Polynomial.C (cellCenter dx (i - r + 1))).degree ≤ 1 :=
      le_trans (Polynomial.degree_sub_le _ _)
        (max_le (by simp) (le_trans Polynomial.degree_C_le (by decide)))
    exact le_trans (add_le_add Polynomial.degree_C_le hsub) (by simp)
  refine le_trans (Polynomial.degree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (Polynomial.degree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans Polynomial.degree_C_le (by decide)
    · exact le_trans (Polynomial.degree_mul_le _ _)
        (le_trans (add_le_add Polynomial.degree_C_le hz) (by decide))
  · refine le_trans (Polynomial.degree_mul_le _ _) ?_
    have hz2 : (z ^ 2).degree ≤ 2 := by
      rw [sq]; exact le_trans (Polynomial.degree_mul_le _ _) (add_le_add hz hz)
    exact le_trans (add_le_add Polynomial.degree_C_le hz2) (by simp)

/-- For `dx ≠ 0`, `weno5SubstencilPoly dx v i r` matches `v` on `{i - r, i - r + 1, i - r + 2}`. -/
theorem cellAverageInt_weno5SubstencilPoly {dx : ℝ} (hdx : dx ≠ 0) (v : ℤ → ℝ) (i : ℤ)
    (r l : Fin 3) :
    cellAverageInt dx (fun x ↦ (weno5SubstencilPoly dx v i r).eval x) (i - r + l) =
      v (i - r + l) := by
  set c₀ := (-1 / 24) * v (i - r + 0) + (13 / 12) * v (i - r + 1) - (1 / 24) * v (i - r + 2)
  set c₁ := (v (i - r + 2) - v (i - r + 0)) / 2
  set c₂ := (v (i - r + 0) - 2 * v (i - r + 1) + v (i - r + 2)) / 2
  let coeffFn : ℕ → ℝ := fun k ↦ match k with | 0 => c₀ | 1 => c₁ | 2 => c₂ | _ => 0
  have hfun : (fun x ↦ (weno5SubstencilPoly dx v i r).eval x) = fun x ↦ ∑ k ∈ Finset.range 3,
      coeffFn k * ((x - cellCenter dx (i - r + 1)) / dx) ^ k := by
    ext x; rw [weno5SubstencilPoly_eval]; simp [Finset.sum_range_succ, coeffFn, c₀, c₁, c₂]
  have hidx : i - (r : ℤ) + (l : ℤ) = (i - r + 1) + ((l : ℤ) - 1) := by ring
  conv_lhs => rw [hfun, hidx, cellAverageInt_sum_pow hdx coeffFn 2 (i - r + 1) ((l : ℤ) - 1)]
  rcases fin3_eq l with rfl | rfl | rfl <;>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, coeffFn, c₀, c₁, c₂,
      Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      Int.cast_sub, Int.cast_one] <;> ring

/-- Uniqueness of `weno5SubstencilPoly`: any polynomial `P` of degree at most `2` matching `v` on
`{i - r, i - r + 1, i - r + 2}` equals `weno5SubstencilPoly dx v i r`. -/
theorem weno5SubstencilPoly_unique {dx : ℝ} (hdx : dx ≠ 0) (v : ℤ → ℝ) (i : ℤ) (r : Fin 3)
    {P : Polynomial ℝ} (hdeg : P.degree ≤ 2)
    (havg : ∀ l : Fin 3, cellAverageInt dx (fun x ↦ P.eval x) (i - r + l) = v (i - r + l)) :
    P = weno5SubstencilPoly dx v i r := by
  obtain ⟨c, hc⟩ := poly_eval_local_expansion hdx P hdeg (i - r + 1)
  have hmom : ∀ l : Fin 3,
      ∑ k ∈ Finset.range 3,
        c k * (((((l : ℤ) - 1 : ℤ) : ℝ) + 1 / 2) ^ (k + 1) -
          ((((l : ℤ) - 1 : ℤ) : ℝ) - 1 / 2) ^ (k + 1)) / (k + 1 : ℝ) = v (i - r + l) := fun l ↦ by
    have h := havg l
    have hidx : i - (r : ℤ) + (l : ℤ) = (i - r + 1) + ((l : ℤ) - 1) := by ring
    conv at h => lhs; rw [funext hc, hidx, cellAverageInt_sum_pow hdx c 2 (i - r + 1) ((l : ℤ) - 1)]
    simpa [mul_div_assoc] using h
  have eq0 := hmom 0; have eq1 := hmom 1; have eq2 := hmom 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.cast_sub,
    Int.cast_one] at eq0 eq1 eq2
  have hc0 : c 0 = (-1 / 24) * v (i - r + 0) + (13 / 12) * v (i - r + 1) -
      (1 / 24) * v (i - r + 2) := by linarith
  have hc1 : c 1 = (v (i - r + 2) - v (i - r + 0)) / 2 := by linarith
  have hc2 : c 2 = (v (i - r + 0) - 2 * v (i - r + 1) + v (i - r + 2)) / 2 := by linarith
  refine Polynomial.funext fun x ↦ ?_
  rw [hc x, weno5SubstencilPoly_eval]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hc0, hc1, hc2]; ring

/-- Evaluating `weno5SubstencilPoly dx v i r` at $x_{i+1/2}$ recovers `upwind5SubMinus v i r`. -/
theorem weno5SubstencilPoly_eval_rightEdge {dx : ℝ} (hdx : dx ≠ 0) (v : ℤ → ℝ) (i : ℤ)
    (r : Fin 3) :
    (weno5SubstencilPoly dx v i r).eval (cellRightEdge dx i) = upwind5SubMinus v i r := by
  rw [weno5SubstencilPoly_eval]
  have hz : (cellRightEdge dx i - cellCenter dx (i - r + 1)) / dx = (r : ℝ) - 1 / 2 := by
    rw [cellRightEdge_def, cellCenter_def]; push_cast; field_simp [hdx]; ring
  rw [hz]; rcases fin3_eq r with rfl | rfl | rfl
  · simp only [Fin.val_zero, Nat.cast_zero, sub_zero, add_zero, upwind5SubMinus_zero]; ring
  · simp only [Fin.val_one, Nat.cast_one, add_zero, upwind5SubMinus_one]
    have h1 : i - 1 + 1 = i := by omega
    have h2 : i - 1 + 2 = i + 1 := by omega
    rw [h1, h2]; ring
  · simp only [Fin.val_two, Nat.cast_ofNat, add_zero, upwind5SubMinus_two]
    have h1 : i - 2 + 1 = i - 1 := by omega
    have h2 : i - 2 + 2 = i := by omega
    rw [h1, h2]; ring

private theorem weno5SubstencilPoly_deriv_eval (dx : ℝ) (v : ℤ → ℝ) (i : ℤ) (r : Fin 3) (x : ℝ) :
    (weno5SubstencilPoly dx v i r).derivative.eval x =
      dx⁻¹ * ((v (i - r + 2) - v (i - r + 0)) / 2 +
        (v (i - r + 0) - 2 * v (i - r + 1) + v (i - r + 2)) *
          ((x - cellCenter dx (i - r + 1)) / dx)) ∧
    (weno5SubstencilPoly dx v i r).derivative.derivative.eval x =
      (dx⁻¹) ^ 2 * (v (i - r + 0) - 2 * v (i - r + 1) + v (i - r + 2)) := by
  dsimp only [weno5SubstencilPoly]
  set v₀ := v (i - r + 0); set v₁ := v (i - r + 1); set v₂ := v (i - r + 2)
  set xc := cellCenter dx (i - r + 1)
  set z : Polynomial ℝ := Polynomial.C dx⁻¹ * (Polynomial.X - Polynomial.C xc)
  have hz' : z.derivative = Polynomial.C dx⁻¹ := by simp [z]
  have hz2' : (z ^ 2).derivative = Polynomial.C (2 * dx⁻¹) * z := by
    rw [sq, Polynomial.derivative_mul, hz', mul_comm z (Polynomial.C dx⁻¹)]
    ext n; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]; ring
  have hp1 : (Polynomial.C ((-1 / 24) * v₀ + (13 / 12) * v₁ - (1 / 24) * v₂) +
      Polynomial.C ((v₂ - v₀) / 2) * z +
      Polynomial.C ((v₀ - 2 * v₁ + v₂) / 2) * z ^ 2).derivative =
      Polynomial.C (((v₂ - v₀) / 2) * dx⁻¹) +
        Polynomial.C ((v₀ - 2 * v₁ + v₂) * dx⁻¹) * z := by
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, hz', hz2', ← mul_assoc, ← Polynomial.C_mul]
    congr 3; ring
  rw [hp1]; constructor
  · simp only [z, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, div_eq_inv_mul]; ring
  · simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, hz', ← Polynomial.C_mul, Polynomial.eval_C]; ring

/-- **Exact Jiang–Shu Smoothness Indicator Integral Identity**: for every substencil
$r \in \{0, 1, 2\}$ and `dx ≠ 0`, `weno5Smoothness v i r` equals
$\int_{x_{i-1/2}}^{x_{i+1/2}} (\Delta x\,(q_r'(x))^2 + \Delta x^3\,(q_r''(x))^2)\,dx$. -/
theorem weno5Smoothness_eq_integral {dx : ℝ} (hdx : dx ≠ 0) (v : ℤ → ℝ) (i : ℤ) (r : Fin 3) :
    weno5Smoothness v i r =
      ∫ x in cellLeftEdge dx i..cellRightEdge dx i,
        (dx * ((weno5SubstencilPoly dx v i r).derivative.eval x) ^ 2 +
          dx ^ 3 * ((weno5SubstencilPoly dx v i r).derivative.derivative.eval x) ^ 2) := by
  set v₀ := v (i - r + 0); set v₁ := v (i - r + 1); set v₂ := v (i - r + 2)
  set b := (v₂ - v₀) / 2 + (v₀ - 2 * v₁ + v₂) * ((r : ℝ) - 1); set d := v₀ - 2 * v₁ + v₂
  have hint_eq : ∀ x : ℝ,
      dx * ((weno5SubstencilPoly dx v i r).derivative.eval x) ^ 2 +
        dx ^ 3 * ((weno5SubstencilPoly dx v i r).derivative.derivative.eval x) ^ 2 =
      dx⁻¹ * ((b ^ 2 + d ^ 2) * ((x - cellCenter dx i) / dx) ^ 0 +
        (2 * b * d) * ((x - cellCenter dx i) / dx) ^ 1 +
        d ^ 2 * ((x - cellCenter dx i) / dx) ^ 2) := fun x ↦ by
    obtain ⟨hd1, hd2⟩ := weno5SubstencilPoly_deriv_eval dx v i r x
    have hshift : (x - cellCenter dx (i - r + 1)) / dx =
        (x - cellCenter dx i) / dx + ((r : ℝ) - 1) := by
      rw [cellCenter_def, cellCenter_def]; push_cast; field_simp [hdx]; ring
    rw [hd1, hd2, hshift]; dsimp only [v₀, v₁, v₂, b, d]; field_simp [hdx]; ring
  simp_rw [hint_eq]; rw [intervalIntegral.integral_const_mul]
  let coeffFn : ℕ → ℝ := fun k ↦
    match k with | 0 => b ^ 2 + d ^ 2 | 1 => 2 * b * d | 2 => d ^ 2 | _ => 0
  have hsum_fn : (fun x : ℝ ↦ (b ^ 2 + d ^ 2) * ((x - cellCenter dx i) / dx) ^ 0 +
      (2 * b * d) * ((x - cellCenter dx i) / dx) ^ 1 +
      d ^ 2 * ((x - cellCenter dx i) / dx) ^ 2) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range 3, coeffFn k * ((x - cellCenter dx i) / dx) ^ k := by
    ext x; simp [Finset.sum_range_succ, coeffFn, add_assoc]
  rw [hsum_fn, ← smul_eq_mul, ← cellAverageInt_def, cellAverageInt_sum_pow_zero hdx coeffFn 2 i]
  dsimp only [coeffFn, b, d, v₀, v₁, v₂]
  rcases fin3_eq r with rfl | rfl | rfl
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Fin.val_zero,
      Nat.cast_zero, sub_zero, add_zero, weno5Smoothness_zero]; ring
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Fin.val_one,
      Nat.cast_one, add_zero, weno5Smoothness_one]
    have h1 : i - 1 + 1 = i := by omega
    have h2 : i - 1 + 2 = i + 1 := by omega
    rw [h1, h2]; ring
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Fin.val_two,
      Nat.cast_ofNat, add_zero, weno5Smoothness_two]
    have h1 : i - 2 + 1 = i - 1 := by omega
    have h2 : i - 2 + 2 = i := by omega
    rw [h1, h2]; ring

/-- Characterization-based Jiang–Shu integral identity for any quadratic polynomial `q`. -/
theorem weno5Smoothness_eq_integral_of_cellAverage {dx : ℝ} (hdx : dx ≠ 0) (v : ℤ → ℝ) (i : ℤ)
    (r : Fin 3) {q : Polynomial ℝ} (hdeg : q.degree ≤ 2)
    (havg : ∀ l : Fin 3, cellAverageInt dx (fun x ↦ q.eval x) (i - r + l) = v (i - r + l)) :
    weno5Smoothness v i r =
      ∫ x in cellLeftEdge dx i..cellRightEdge dx i,
        (dx * (q.derivative.eval x) ^ 2 + dx ^ 3 * (q.derivative.derivative.eval x) ^ 2) := by
  rw [weno5SubstencilPoly_unique hdx v i r hdeg havg]; exact weno5Smoothness_eq_integral hdx v i r

/-! ### Nonlinear WENO5 Step 1 Reconstruction -/

/-- Nonlinear `WENO5` Step 1 weights with $\varepsilon = \Delta x^2$. -/
noncomputable def weno5Step1Weights (dx : ℝ) (v : ℤ → ℝ) (i : ℤ) : Fin 3 → ℝ :=
  wenoJSWeight 2 (dx ^ 2) upwind5Step1Weights (weno5Smoothness v i)
/-- Mirror-symmetric nonlinear `WENO5` Step 1 weights at $x_{i-1/2}^+$. -/
noncomputable def weno5Step1PlusWeights (dx : ℝ) (v : ℤ → ℝ) (i : ℤ) : Fin 3 → ℝ :=
  wenoJSWeight 2 (dx ^ 2) upwind5Step1Weights (weno5SmoothnessPlus v i)
/-- Fifth-order nonlinear `WENO5` Step 1 reconstruction $\widetilde{u}_{i+1/2}^-$ with
$\varepsilon = \Delta x^2$. -/
noncomputable def weno5Step1Minus (dx : ℝ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑ r : Fin 3, weno5Step1Weights dx v i r * upwind5SubMinus v i r
/-- Mirror-symmetric fifth-order nonlinear `WENO5` Step 1 reconstruction $\widetilde{u}_{i-1/2}^+$.
-/
noncomputable def weno5Step1Plus (dx : ℝ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑ r : Fin 3, weno5Step1PlusWeights dx v i r * upwind5SubPlus v i r
/-- Local 5-cell stencil form of `weno5Step1Minus` on `s : Fin 5 → ℝ`. -/
noncomputable def weno5Step1MinusLocal (dx : ℝ) (s : Fin 5 → ℝ) : ℝ :=
  weno5Step1Minus dx (extend5 s) 2
/-- Local 5-cell stencil form of `weno5Step1Plus` on `s : Fin 5 → ℝ`. -/
noncomputable def weno5Step1PlusLocal (dx : ℝ) (s : Fin 5 → ℝ) : ℝ :=
  weno5Step1Plus dx (extend5 s) 2

theorem weno5Step1Weights_def (dx : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    weno5Step1Weights dx v i =
      wenoJSWeight 2 (dx ^ 2) upwind5Step1Weights (weno5Smoothness v i) := by rfl
theorem weno5Step1PlusWeights_def (dx : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    weno5Step1PlusWeights dx v i =
      wenoJSWeight 2 (dx ^ 2) upwind5Step1Weights (weno5SmoothnessPlus v i) := by rfl
theorem weno5Step1Minus_def (dx : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    weno5Step1Minus dx v i = ∑ r : Fin 3, weno5Step1Weights dx v i r * upwind5SubMinus v i r := by
  rfl
theorem weno5Step1Plus_def (dx : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    weno5Step1Plus dx v i =
      ∑ r : Fin 3, weno5Step1PlusWeights dx v i r * upwind5SubPlus v i r := by rfl
theorem weno5Step1Weights_pos {dx : ℝ} (hdx : dx ≠ 0) (v : ℤ → ℝ) (i : ℤ) (r : Fin 3) :
    0 < weno5Step1Weights dx v i r :=
  wenoJSWeight_pos 2 upwind5Step1Weights_nonneg (upwind5Step1Weights_pos r)
    (sq_pos_of_ne_zero hdx) (weno5Smoothness_nonneg v i)
theorem weno5Step1PlusWeights_pos {dx : ℝ} (hdx : dx ≠ 0) (v : ℤ → ℝ) (i : ℤ) (r : Fin 3) :
    0 < weno5Step1PlusWeights dx v i r :=
  wenoJSWeight_pos 2 upwind5Step1Weights_nonneg (upwind5Step1Weights_pos r)
    (sq_pos_of_ne_zero hdx) (weno5SmoothnessPlus_nonneg v i)
@[simp, grind =] theorem sum_weno5Step1Weights {dx : ℝ} (hdx : dx ≠ 0) (v : ℤ → ℝ) (i : ℤ) :
    ∑ r : Fin 3, weno5Step1Weights dx v i r = 1 :=
  sum_wenoJSWeight_eq_one 2 upwind5Step1Weights_nonneg
    (by rw [sum_upwind5Step1Weights]; exact one_pos)
    (sq_pos_of_ne_zero hdx) (weno5Smoothness_nonneg v i)
@[simp, grind =] theorem sum_weno5Step1PlusWeights {dx : ℝ} (hdx : dx ≠ 0) (v : ℤ → ℝ) (i : ℤ) :
    ∑ r : Fin 3, weno5Step1PlusWeights dx v i r = 1 :=
  sum_wenoJSWeight_eq_one 2 upwind5Step1Weights_nonneg
    (by rw [sum_upwind5Step1Weights]; exact one_pos)
    (sq_pos_of_ne_zero hdx) (weno5SmoothnessPlus_nonneg v i)
@[simp] theorem weno5Step1Minus_const {dx : ℝ} (hdx : dx ≠ 0) (c : ℝ) (i : ℤ) :
    weno5Step1Minus dx (fun _ ↦ c) i = c := by
  have hsub : ∀ r : Fin 3, upwind5SubMinus (fun _ ↦ c) i r = c := fun r ↦ by
    rcases fin3_eq r with rfl | rfl | rfl <;> simp <;> ring
  simp_rw [weno5Step1Minus_def, hsub, ← Finset.sum_mul, sum_weno5Step1Weights hdx, one_mul]
@[simp] theorem weno5Step1Plus_const {dx : ℝ} (hdx : dx ≠ 0) (c : ℝ) (i : ℤ) :
    weno5Step1Plus dx (fun _ ↦ c) i = c := by
  have hsub : ∀ r : Fin 3, upwind5SubPlus (fun _ ↦ c) i r = c := fun r ↦ by
    rcases fin3_eq r with rfl | rfl | rfl <;> simp <;> ring
  simp_rw [weno5Step1Plus_def, hsub, ← Finset.sum_mul, sum_weno5Step1PlusWeights hdx, one_mul]

/-- Reduction of `weno5Step1Minus` to `upwind5Step1Minus` under uniform smoothness indicators. -/
theorem weno5Step1Minus_eq_upwind5_of_const_smoothness {dx β : ℝ} (hdx : dx ≠ 0) {v : ℤ → ℝ}
    {i : ℤ} (hsi : ∀ r : Fin 3, weno5Smoothness v i r = β) :
    weno5Step1Minus dx v i = upwind5Step1Minus v i := by
  have hβ : 0 ≤ β := hsi 0 ▸ weno5Smoothness_nonneg v i 0
  have hdx2 : 0 < dx ^ 2 := sq_pos_of_ne_zero hdx
  rw [weno5Step1Minus_def, upwind5Step1Minus_def]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [weno5Step1Weights_def,
      wenoJSWeight_of_const_si 2 (by linarith) sum_upwind5Step1Weights hsi r]

/-- Reduction of `weno5Step1Plus` to `upwind5Step1Plus` under uniform smoothness indicators. -/
theorem weno5Step1Plus_eq_upwind5_of_const_smoothness {dx β : ℝ} (hdx : dx ≠ 0) {v : ℤ → ℝ}
    {i : ℤ} (hsi : ∀ r : Fin 3, weno5SmoothnessPlus v i r = β) :
    weno5Step1Plus dx v i = upwind5Step1Plus v i := by
  have hβ : 0 ≤ β := hsi 0 ▸ weno5SmoothnessPlus_nonneg v i 0
  have hdx2 : 0 < dx ^ 2 := sq_pos_of_ne_zero hdx
  rw [weno5Step1Plus_def, upwind5Step1Plus_def]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [weno5Step1PlusWeights_def,
      wenoJSWeight_of_const_si 2 (by linarith) sum_upwind5Step1Weights hsi r]

theorem weno5Step1Minus_eq_local (dx : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    weno5Step1Minus dx v i = weno5Step1MinusLocal dx (fun s : Fin 5 ↦ v (i - 2 + s)) := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := extend5_shift v i
  have hsi : weno5Smoothness v i = weno5Smoothness (extend5 fun s : Fin 5 ↦ v (i - 2 + s)) 2 := by
    ext r; rcases fin3_eq r with rfl | rfl | rfl <;>
      simp only [weno5Smoothness_zero, weno5Smoothness_one, weno5Smoothness_two] <;> norm_num <;>
      (repeat rw [e0]) <;> (repeat rw [e1]) <;> (repeat rw [e2]) <;> (repeat rw [e3]);
      repeat rw [e4]
  have hsub : upwind5SubMinus v i = upwind5SubMinus (extend5 fun s : Fin 5 ↦ v (i - 2 + s)) 2 := by
    ext r; rcases fin3_eq r with rfl | rfl | rfl <;>
      simp only [upwind5SubMinus_zero, upwind5SubMinus_one, upwind5SubMinus_two] <;> norm_num <;>
      (repeat rw [e0]) <;> (repeat rw [e1]) <;> (repeat rw [e2]) <;> (repeat rw [e3]);
      repeat rw [e4]
  simp only [weno5Step1MinusLocal, weno5Step1Minus_def, weno5Step1Weights_def, hsi, hsub]

theorem weno5Step1Plus_eq_local (dx : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    weno5Step1Plus dx v i = weno5Step1PlusLocal dx (fun s : Fin 5 ↦ v (i - 2 + s)) := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := extend5_shift v i
  have hsi : weno5SmoothnessPlus v i =
      weno5SmoothnessPlus (extend5 fun s : Fin 5 ↦ v (i - 2 + s)) 2 := by
    ext r; rcases fin3_eq r with rfl | rfl | rfl <;>
      simp only [weno5SmoothnessPlus_def, v3_0, v3_1, v3_2] <;> norm_num <;>
      (repeat rw [e0]) <;> (repeat rw [e1]) <;> (repeat rw [e2]) <;> (repeat rw [e3]);
      repeat rw [e4]
  have hsub : upwind5SubPlus v i = upwind5SubPlus (extend5 fun s : Fin 5 ↦ v (i - 2 + s)) 2 := by
    ext r; rcases fin3_eq r with rfl | rfl | rfl <;>
      simp only [upwind5SubPlus_zero, upwind5SubPlus_one, upwind5SubPlus_two] <;> norm_num <;>
      (repeat rw [e0]) <;> (repeat rw [e1]) <;> (repeat rw [e2]) <;> (repeat rw [e3]);
      repeat rw [e4]
  simp only [weno5Step1PlusLocal, weno5Step1Plus_def, weno5Step1PlusWeights_def, hsi, hsub]

/-! ### Step 2: Shifted Gauss–Legendre Quadrature Rules on `[-1/2, 1/2]` -/

/-- Shifted 2-point Gauss–Legendre quadrature nodes $\mp 1 / (2\sqrt{3})$ on $[-1/2, 1/2]$. -/
noncomputable def gl2Node : Fin 2 → ℝ := ![-1 / (2 * Real.sqrt 3), 1 / (2 * Real.sqrt 3)]
/-- Shifted 2-point Gauss–Legendre quadrature weights $(1/2, 1/2)$ on $[-1/2, 1/2]$. -/
noncomputable def gl2Weight : Fin 2 → ℝ := ![1 / 2, 1 / 2]
/-- Shifted 3-point Gauss–Legendre quadrature nodes $(-\sqrt{15}/10, 0, \sqrt{15}/10)$. -/
noncomputable def gl3Node : Fin 3 → ℝ := ![-Real.sqrt 15 / 10, 0, Real.sqrt 15 / 10]
/-- Shifted 3-point Gauss–Legendre quadrature weights $(5/18, 8/18, 5/18)$ on $[-1/2, 1/2]$. -/
noncomputable def gl3Weight : Fin 3 → ℝ := ![5 / 18, 8 / 18, 5 / 18]
theorem gl2Node_def : gl2Node = ![-1 / (2 * Real.sqrt 3), 1 / (2 * Real.sqrt 3)] := by rfl
theorem gl2Weight_def : gl2Weight = ![1 / 2, 1 / 2] := by rfl
theorem gl3Node_def : gl3Node = ![-Real.sqrt 15 / 10, 0, Real.sqrt 15 / 10] := by rfl
theorem gl3Weight_def : gl3Weight = ![5 / 18, 8 / 18, 5 / 18] := by rfl
@[simp, grind =] theorem gl2Node_zero : gl2Node 0 = -1 / (2 * Real.sqrt 3) := by rfl
@[simp, grind =] theorem gl2Node_one : gl2Node 1 = 1 / (2 * Real.sqrt 3) := by rfl
@[simp, grind =] theorem gl2Weight_zero : gl2Weight 0 = 1 / 2 := by rfl
@[simp, grind =] theorem gl2Weight_one : gl2Weight 1 = 1 / 2 := by rfl
@[simp, grind =] theorem gl3Node_zero : gl3Node 0 = -Real.sqrt 15 / 10 := by rfl
@[simp, grind =] theorem gl3Node_one : gl3Node 1 = 0 := by rfl
@[simp, grind =] theorem gl3Node_two : gl3Node 2 = Real.sqrt 15 / 10 := by rfl
@[simp, grind =] theorem gl3Weight_zero : gl3Weight 0 = 5 / 18 := by rfl
@[simp, grind =] theorem gl3Weight_one : gl3Weight 1 = 8 / 18 := by rfl
@[simp, grind =] theorem gl3Weight_two : gl3Weight 2 = 5 / 18 := by rfl
theorem gl2Weight_pos (m : Fin 2) : 0 < gl2Weight m := by
  rcases fin2_eq m with rfl | rfl <;> norm_num
@[grind =] theorem sum_gl2Weight : ∑ m : Fin 2, gl2Weight m = 1 := by
  simp [Fin.sum_univ_two]; norm_num
theorem gl2Node_mem_Ioo (m : Fin 2) : gl2Node m ∈ Set.Ioo (-1 / 2) (1 / 2) := by
  obtain ⟨hlo, hhi⟩ := sqrt3_bounds
  rcases fin2_eq m with rfl | rfl
  · rw [gl2Node_zero, neg_inv_two_mul_sqrt3, Set.mem_Ioo]; constructor <;> linarith
  · rw [gl2Node_one, inv_two_mul_sqrt3, Set.mem_Ioo]; constructor <;> linarith

/-- Exactness of the shifted 2-point Gauss–Legendre quadrature rule up to polynomial degree `3`. -/
theorem gl2_quadrature_exact {dy : ℝ} (hdy : dy ≠ 0) (P : Polynomial ℝ) (hP : P.degree ≤ 3)
    (j : ℤ) : ∑ m : Fin 2, gl2Weight m * P.eval (cellCenter dy j + gl2Node m * dy) =
      cellAverageInt dy (fun y ↦ P.eval y) j := by
  obtain ⟨c, hc⟩ := poly_eval_local_expansion hdy P hP j
  rw [funext hc, cellAverageInt_sum_pow_zero hdy c 3 j]
  have hpt : ∀ m : Fin 2, P.eval (cellCenter dy j + gl2Node m * dy) =
      ∑ k ∈ Finset.range 4, c k * gl2Node m ^ k := fun m ↦ by
    rw [hc]; congr 1; ext k; congr 2; field_simp [hdy]; ring
  simp_rw [hpt, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases hk <;>
    simp only [Fin.sum_univ_two, gl2Weight_zero, gl2Weight_one, gl2Node_zero, gl2Node_one,
      neg_inv_two_mul_sqrt3, inv_two_mul_sqrt3] <;> ring_nf; rw [hs2]; ring

theorem gl3Weight_pos (m : Fin 3) : 0 < gl3Weight m := by
  rcases fin3_eq m with rfl | rfl | rfl <;> norm_num
@[simp, grind =] theorem sum_gl3Weight : ∑ m : Fin 3, gl3Weight m = 1 := by
  simp [Fin.sum_univ_three]; norm_num
theorem gl3Node_mem_Ioo (m : Fin 3) : gl3Node m ∈ Set.Ioo (-1 / 2) (1 / 2) := by
  obtain ⟨hlo, hhi⟩ := sqrt15_bounds
  rcases fin3_eq m with rfl | rfl | rfl <;>
    simp only [gl3Node_zero, gl3Node_one, gl3Node_two, Set.mem_Ioo] <;> constructor <;> linarith

/-- Exactness of the shifted 3-point Gauss–Legendre quadrature rule up to polynomial degree `5`. -/
theorem gl3_quadrature_exact {dy : ℝ} (hdy : dy ≠ 0) (P : Polynomial ℝ) (hP : P.degree ≤ 5)
    (j : ℤ) : ∑ m : Fin 3, gl3Weight m * P.eval (cellCenter dy j + gl3Node m * dy) =
      cellAverageInt dy (fun y ↦ P.eval y) j := by
  obtain ⟨c, hc⟩ := poly_eval_local_expansion hdy P hP j
  rw [funext hc, cellAverageInt_sum_pow_zero hdy c 5 j]
  have hpt : ∀ m : Fin 3, P.eval (cellCenter dy j + gl3Node m * dy) =
      ∑ k ∈ Finset.range 6, c k * gl3Node m ^ k := fun m ↦ by
    rw [hc]; congr 1; ext k; congr 2; field_simp [hdy]; ring
  simp_rw [hpt, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hs2 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hs4 : Real.sqrt 15 ^ 4 = 225 := by
    calc Real.sqrt 15 ^ 4 = (Real.sqrt 15 ^ 2) ^ 2 := by ring
      _ = 225 := by rw [hs2]; norm_num
  fin_cases hk <;>
    simp only [Fin.sum_univ_three, gl3Weight_zero, gl3Weight_one, gl3Weight_two, gl3Node_zero,
      gl3Node_one, gl3Node_two] <;> ring_nf <;> (repeat rw [hs4]) <;> (repeat rw [hs2]) <;> ring

/-! ### Step 2: Printed Rational Convergent Tables vs Exact Algebraic Shi–Hu–Shu Tables -/

/-- Substencil linear combination $v_m^{(r)} = \sum_{l=0}^k c_{rl}^m v_{j - r + l}$. -/
noncomputable def step2Substencil {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (v : ℤ → ℝ) (j : ℤ)
    (r : Fin n) : ℝ := ∑ l : Fin n, C r l * v (j - r + l)
theorem step2Substencil_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (v : ℤ → ℝ) (j : ℤ)
    (r : Fin n) : step2Substencil C v j r = ∑ l : Fin n, C r l * v (j - r + l) := by rfl
/-- Printed 6-digit rational convergent Step 2 coefficient matrices for `Upwind3`. -/
noncomputable def upwind3PrintedC : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => ![![808 / 627, -390 / 1351], ![390 / 1351, 961 / 1351]]
  | 1 => ![![961 / 1351, 390 / 1351], ![-390 / 1351, 808 / 627]]
/-- Uniform linear weights $(1/2, 1/2)$ for `Upwind3` Step 2. -/
noncomputable def upwind3Step2Weights : Fin 2 → ℝ := ![1 / 2, 1 / 2]
/-- Step 2 evaluation for `Upwind3` using the printed rational matrices `upwind3PrintedC`. -/
noncomputable def upwind3PrintedStep2 (m : Fin 2) (v : ℤ → ℝ) (j : ℤ) : ℝ :=
  ∑ r : Fin 2, upwind3Step2Weights r * step2Substencil (upwind3PrintedC m) v j r
/-- Printed 6-digit rational convergent Step 2 coefficient matrices for `Upwind5` and `WENO5`. -/
noncomputable def upwind5PrintedC : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => ![![4725 / 2927, -2051 / 2438, 249 / 1097], ![249 / 1097, 14 / 15, -467 / 2913],
           ![-467 / 2913, 366 / 517, 2209 / 4883]]
  | 1 => ![![23 / 24, 1 / 12, -1 / 24], ![-1 / 24, 13 / 12, -1 / 24], ![-1 / 24, 1 / 12, 23 / 24]]
  | 2 => ![![2209 / 4883, 366 / 517, -467 / 2913], ![-467 / 2913, 14 / 15, 249 / 1097],
           ![249 / 1097, -2051 / 2438, 4725 / 2927]]
/-- Printed 6-digit rational convergent outer-node linear weights for `Upwind5` and `WENO5`. -/
noncomputable def upwind5PrintedGamma : Fin 2 → Fin 3 → ℝ
  | 0 => ![882 / 6305, 403 / 655, 463 / 1891]
  | 1 => ![463 / 1891, 403 / 655, 882 / 6305]
/-- Shi–Hu–Shu positive split weights $(9/214, 98/107, 9/214)$ at the midpoint node. -/
noncomputable def upwind5GammaMidPlus : Fin 3 → ℝ := ![9 / 214, 98 / 107, 9 / 214]
/-- Shi–Hu–Shu negative split weights $(9/67, 49/67, 9/67)$ at the midpoint node. -/
noncomputable def upwind5GammaMidMinus : Fin 3 → ℝ := ![9 / 67, 49 / 67, 9 / 67]
/-- Shi–Hu–Shu positive scaling constant $\sigma^+ = 107 / 40$. -/
noncomputable def shiHuShuSigmaPlus : ℝ := 107 / 40
/-- Shi–Hu–Shu negative scaling constant $\sigma^- = 67 / 40$. -/
noncomputable def shiHuShuSigmaMinus : ℝ := 67 / 40
/-- Unsplit ideal fifth-order midpoint linear weights $(-9/80, 49/40, -9/80)$ at $\delta_2 = 0$. -/
noncomputable def upwind5IdealGammaMid : Fin 3 → ℝ := ![-9 / 80, 49 / 40, -9 / 80]
/-- Step 2 evaluation for `Upwind5` using `upwind5PrintedC` and `upwind5PrintedGamma`. -/
noncomputable def upwind5PrintedStep2 (m : Fin 3) (v : ℤ → ℝ) (j : ℤ) : ℝ :=
  match m with
  | 0 => ∑ r : Fin 3, upwind5PrintedGamma 0 r * step2Substencil (upwind5PrintedC 0) v j r
  | 1 => shiHuShuSigmaPlus *
        (∑ r : Fin 3, upwind5GammaMidPlus r * step2Substencil (upwind5PrintedC 1) v j r) -
      shiHuShuSigmaMinus *
        (∑ r : Fin 3, upwind5GammaMidMinus r * step2Substencil (upwind5PrintedC 1) v j r)
  | 2 => ∑ r : Fin 3, upwind5PrintedGamma 1 r * step2Substencil (upwind5PrintedC 2) v j r

/-- Exact rational value $1694155 / 1694154$ of `upwind3PrintedStep2 0` on $u \equiv 1$ (`dy ≠ 0`).
-/
theorem upwind3PrintedStep2_const_eq {dy : ℝ} (hdy : dy ≠ 0) (j : ℤ) :
    upwind3PrintedStep2 0 (cellAverageInt dy (fun _ ↦ (1 : ℝ))) j = 1694155 / 1694154 := by
  rw [funext (cellAverageInt_const hdy 1)]
  simp [upwind3PrintedStep2, step2Substencil, upwind3PrintedC, upwind3Step2Weights,
    Fin.sum_univ_two]; norm_num
/-- Compiling constant-state non-reproduction counterexample for `upwind3PrintedC`. -/
theorem upwind3PrintedStep2_const_ne_one {dy : ℝ} (hdy : dy ≠ 0) (j : ℤ) :
    upwind3PrintedStep2 0 (cellAverageInt dy (fun _ ↦ (1 : ℝ))) j ≠ 1 := by
  rw [upwind3PrintedStep2_const_eq hdy j]; norm_num
/-- Compiling constant-state non-reproduction counterexample for `upwind5PrintedC` and
`upwind5PrintedGamma`. -/
theorem upwind5PrintedStep2_const_ne_one {dy : ℝ} (hdy : dy ≠ 0) (j : ℤ) :
    upwind5PrintedStep2 0 (cellAverageInt dy (fun _ ↦ (1 : ℝ))) j ≠ 1 := by
  rw [funext (cellAverageInt_const hdy 1)]
  simp [upwind5PrintedStep2, step2Substencil, upwind5PrintedC, upwind5PrintedGamma,
    Fin.sum_univ_three]; norm_num

/-- Exact algebraic Step 2 Gauss–Legendre coefficient matrices for `Upwind3`. -/
noncomputable def upwind3ExactC (m : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1 - gl2Node m, gl2Node m], ![-gl2Node m, 1 + gl2Node m]]
/-- Exact algebraic Step 2 Gauss–Legendre coefficient matrices for `Upwind5` and `WENO5`. -/
noncomputable def upwind5ExactC (m : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r : Fin 3 ↦
    let z := gl3Node m - (1 - (r : ℝ))
    ![-1 / 24 - z / 2 + z ^ 2 / 2, 13 / 12 - z ^ 2, -1 / 24 + z / 2 + z ^ 2 / 2]
/-- Exact algebraic Shi–Hu–Shu linear weights at $\delta_0 = -\sqrt{15}/10$. -/
noncomputable def upwind5ExactGammaLeft : Fin 3 → ℝ :=
  ![126 / 655 - 71 / 5240 * Real.sqrt 15, 403 / 655, 126 / 655 + 71 / 5240 * Real.sqrt 15]
/-- Exact algebraic Shi–Hu–Shu linear weights at $\delta_2 = +\sqrt{15}/10$. -/
noncomputable def upwind5ExactGammaRight : Fin 3 → ℝ :=
  ![126 / 655 + 71 / 5240 * Real.sqrt 15, 403 / 655, 126 / 655 - 71 / 5240 * Real.sqrt 15]
theorem upwind3ExactC_def (m : Fin 2) :
    upwind3ExactC m = ![![1 - gl2Node m, gl2Node m], ![-gl2Node m, 1 + gl2Node m]] := by rfl
theorem upwind5ExactGammaLeft_def : upwind5ExactGammaLeft =
    ![126 / 655 - 71 / 5240 * Real.sqrt 15, 403 / 655, 126 / 655 + 71 / 5240 * Real.sqrt 15] := by
  rfl
theorem upwind5ExactGammaRight_def : upwind5ExactGammaRight =
    ![126 / 655 + 71 / 5240 * Real.sqrt 15, 403 / 655, 126 / 655 - 71 / 5240 * Real.sqrt 15] := by
  rfl

/-- Explicit $\mathbb{Q}(\sqrt{15})$ form of `upwind5ExactC 0` at $\delta_0 = -\sqrt{15}/10$. -/
theorem upwind5ExactC_zero_eq : upwind5ExactC 0 =
    let s := Real.sqrt 15
    ![![31 / 30 + 3 / 20 * s, -1 / 15 - 1 / 5 * s, 1 / 30 + 1 / 20 * s],
      ![1 / 30 + 1 / 20 * s, 14 / 15, 1 / 30 - 1 / 20 * s],
      ![1 / 30 - 1 / 20 * s, -1 / 15 + 1 / 5 * s, 31 / 30 - 3 / 20 * s]] := by
  have hs2 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  ext r l; rcases fin3_eq r with rfl | rfl | rfl <;> rcases fin3_eq l with rfl | rfl | rfl <;>
    (simp only [upwind5ExactC, Matrix.of_apply, gl3Node_zero, v3_0, v3_1, v3_2, Fin.val_zero,
      Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring_nf;
      repeat rw [hs2]; ring)
/-- Exact coincidence `upwind5ExactC 1 = upwind5PrintedC 1` at the midpoint node $\delta_1 = 0$. -/
@[simp] theorem upwind5ExactC_one_eq_printed : upwind5ExactC 1 = upwind5PrintedC 1 := by
  ext r l; rcases fin3_eq r with rfl | rfl | rfl <;> rcases fin3_eq l with rfl | rfl | rfl <;>
    simp [upwind5ExactC, upwind5PrintedC] <;> norm_num
/-- Explicit $\mathbb{Q}(\sqrt{15})$ form of `upwind5ExactC 2` at $\delta_2 = +\sqrt{15}/10$. -/
theorem upwind5ExactC_two_eq : upwind5ExactC 2 =
    let s := Real.sqrt 15
    ![![31 / 30 - 3 / 20 * s, -1 / 15 + 1 / 5 * s, 1 / 30 - 1 / 20 * s],
      ![1 / 30 - 1 / 20 * s, 14 / 15, 1 / 30 + 1 / 20 * s],
      ![1 / 30 + 1 / 20 * s, -1 / 15 - 1 / 5 * s, 31 / 30 + 3 / 20 * s]] := by
  have hs2 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  ext r l; rcases fin3_eq r with rfl | rfl | rfl <;> rcases fin3_eq l with rfl | rfl | rfl <;>
    (simp only [upwind5ExactC, Matrix.of_apply, gl3Node_two, v3_0, v3_1, v3_2, Fin.val_zero,
      Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring_nf;
      repeat rw [hs2]; ring)
/-- Exact rational central entry `(upwind5ExactC 0) 1 1 = 14 / 15`. -/
@[simp, grind =] theorem upwind5ExactC_zero_one_one : upwind5ExactC 0 1 1 = 14 / 15 := by
  rw [upwind5ExactC_zero_eq]; simp

/-- Pointwise evaluation identity `step2Substencil (upwind5ExactC m) = weno5SubstencilPoly.eval`. -/
theorem step2Substencil_upwind5ExactC_eq_eval {dy : ℝ} (hdy : dy ≠ 0) (m : Fin 3) (v : ℤ → ℝ)
    (j : ℤ) (r : Fin 3) : step2Substencil (upwind5ExactC m) v j r =
      (weno5SubstencilPoly dy v j r).eval (cellCenter dy j + gl3Node m * dy) := by
  rw [step2Substencil_def, weno5SubstencilPoly_eval, Fin.sum_univ_three]
  have hz : (cellCenter dy j + gl3Node m * dy - cellCenter dy (j - r + 1)) / dy =
      gl3Node m - (1 - (r : ℝ)) := by
    rw [cellCenter_def, cellCenter_def]; push_cast; field_simp [hdy]; ring
  rw [hz]; simp only [upwind5ExactC, Matrix.of_apply, v3_0, v3_1, v3_2, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring

@[simp, grind =] theorem upwind5ExactGammaLeft_one : upwind5ExactGammaLeft 1 = 403 / 655 := by rfl
@[simp, grind =] theorem upwind5ExactGammaRight_one : upwind5ExactGammaRight 1 = 403 / 655 := by rfl
theorem upwind5ExactGammaLeft_pos (r : Fin 3) : 0 < upwind5ExactGammaLeft r := by
  obtain ⟨hlo, hhi⟩ := sqrt15_bounds
  rcases fin3_eq r with rfl | rfl | rfl <;>
    simp only [upwind5ExactGammaLeft_def, v3_0, v3_1, v3_2] <;> linarith
theorem upwind5ExactGammaLeft_nonneg (r : Fin 3) : 0 ≤ upwind5ExactGammaLeft r :=
  (upwind5ExactGammaLeft_pos r).le
theorem upwind5ExactGammaRight_pos (r : Fin 3) : 0 < upwind5ExactGammaRight r := by
  obtain ⟨hlo, hhi⟩ := sqrt15_bounds
  rcases fin3_eq r with rfl | rfl | rfl <;>
    simp only [upwind5ExactGammaRight_def, v3_0, v3_1, v3_2] <;> linarith
theorem upwind5ExactGammaRight_nonneg (r : Fin 3) : 0 ≤ upwind5ExactGammaRight r :=
  (upwind5ExactGammaRight_pos r).le
@[simp, grind =] theorem sum_upwind5ExactGammaLeft : ∑ r : Fin 3, upwind5ExactGammaLeft r = 1 := by
  simp [Fin.sum_univ_three, upwind5ExactGammaLeft_def]; ring
@[simp, grind =]
theorem sum_upwind5ExactGammaRight : ∑ r : Fin 3, upwind5ExactGammaRight r = 1 := by
  simp [Fin.sum_univ_three, upwind5ExactGammaRight_def]; ring

/-- Entrywise proximity bound `< 2 / 1000000` between `upwind3PrintedC` and `upwind3ExactC`. -/
theorem abs_upwind3PrintedC_sub_exact_lt (m r l : Fin 2) :
    |upwind3PrintedC m r l - upwind3ExactC m r l| < 2 / 1000000 := by
  obtain ⟨hlo, hhi⟩ := sqrt3_bounds
  rcases fin2_eq m with rfl | rfl <;> rcases fin2_eq r with rfl | rfl <;>
    rcases fin2_eq l with rfl | rfl <;>
    simp only [upwind3PrintedC, upwind3ExactC, gl2Node_zero, gl2Node_one, neg_inv_two_mul_sqrt3,
      inv_two_mul_sqrt3, v2_0, v2_1, abs_lt] <;> constructor <;> linarith
/-- Entrywise proximity bound `< 2 / 1000000` between `upwind5PrintedC` and `upwind5ExactC`. -/
theorem abs_upwind5PrintedC_sub_exact_lt (m r l : Fin 3) :
    |upwind5PrintedC m r l - upwind5ExactC m r l| < 2 / 1000000 := by
  obtain ⟨hlo, hhi⟩ := sqrt15_bounds
  rcases fin3_eq m with rfl | rfl | rfl
  · rw [upwind5ExactC_zero_eq]
    rcases fin3_eq r with rfl | rfl | rfl <;> rcases fin3_eq l with rfl | rfl | rfl <;>
      simp only [upwind5PrintedC, v3_0, v3_1, v3_2, abs_lt] <;> constructor <;> linarith
  · rw [upwind5ExactC_one_eq_printed, sub_self, abs_zero]; norm_num
  · rw [upwind5ExactC_two_eq]
    rcases fin3_eq r with rfl | rfl | rfl <;> rcases fin3_eq l with rfl | rfl | rfl <;>
      simp only [upwind5PrintedC, v3_0, v3_1, v3_2, abs_lt] <;> constructor <;> linarith
/-- Entrywise proximity bound `< 2 / 1000000` between `upwind5PrintedGamma 0` and
`upwind5ExactGammaLeft`. -/
theorem abs_upwind5PrintedGamma_zero_sub_exact_lt (r : Fin 3) :
    |upwind5PrintedGamma 0 r - upwind5ExactGammaLeft r| < 2 / 1000000 := by
  obtain ⟨hlo, hhi⟩ := sqrt15_bounds
  rcases fin3_eq r with rfl | rfl | rfl <;>
    simp only [upwind5PrintedGamma, upwind5ExactGammaLeft_def, v3_0, v3_1, v3_2, abs_lt] <;>
    constructor <;> linarith
/-- Entrywise proximity bound `< 2 / 1000000` between `upwind5PrintedGamma 1` and
`upwind5ExactGammaRight`. -/
theorem abs_upwind5PrintedGamma_one_sub_exact_lt (r : Fin 3) :
    |upwind5PrintedGamma 1 r - upwind5ExactGammaRight r| < 2 / 1000000 := by
  obtain ⟨hlo, hhi⟩ := sqrt15_bounds
  rcases fin3_eq r with rfl | rfl | rfl <;>
    simp only [upwind5PrintedGamma, upwind5ExactGammaRight_def, v3_0, v3_1, v3_2, abs_lt] <;>
    constructor <;> linarith

/-! ### Shi–Hu–Shu Negative-Weight Splitting Properties -/

@[simp, grind =] theorem shiHuShuSigma_sub : shiHuShuSigmaPlus - shiHuShuSigmaMinus = 1 := by
  norm_num [shiHuShuSigmaPlus, shiHuShuSigmaMinus]
theorem shiHuShuSigmaPlus_pos : 0 < shiHuShuSigmaPlus := by norm_num [shiHuShuSigmaPlus]
theorem shiHuShuSigmaMinus_pos : 0 < shiHuShuSigmaMinus := by norm_num [shiHuShuSigmaMinus]
theorem upwind5GammaMidPlus_pos (r : Fin 3) : 0 < upwind5GammaMidPlus r := by
  rcases fin3_eq r with rfl | rfl | rfl <;> norm_num [upwind5GammaMidPlus]
theorem upwind5GammaMidPlus_nonneg (r : Fin 3) : 0 ≤ upwind5GammaMidPlus r :=
  (upwind5GammaMidPlus_pos r).le
theorem upwind5GammaMidMinus_pos (r : Fin 3) : 0 < upwind5GammaMidMinus r := by
  rcases fin3_eq r with rfl | rfl | rfl <;> norm_num [upwind5GammaMidMinus]
theorem upwind5GammaMidMinus_nonneg (r : Fin 3) : 0 ≤ upwind5GammaMidMinus r :=
  (upwind5GammaMidMinus_pos r).le
@[simp, grind =] theorem sum_upwind5GammaMidPlus : ∑ r : Fin 3, upwind5GammaMidPlus r = 1 := by
  simp [Fin.sum_univ_three, upwind5GammaMidPlus]; norm_num
@[simp, grind =] theorem sum_upwind5GammaMidMinus : ∑ r : Fin 3, upwind5GammaMidMinus r = 1 := by
  simp [Fin.sum_univ_three, upwind5GammaMidMinus]; norm_num
/-- Exact Shi–Hu–Shu weight decomposition recovering `upwind5IdealGammaMid`. -/
@[simp, grind =] theorem shiHuShu_split_eq_ideal (r : Fin 3) :
    shiHuShuSigmaPlus * upwind5GammaMidPlus r - shiHuShuSigmaMinus * upwind5GammaMidMinus r =
      upwind5IdealGammaMid r := by
  rcases fin3_eq r with rfl | rfl | rfl <;>
    norm_num [shiHuShuSigmaPlus, shiHuShuSigmaMinus, upwind5GammaMidPlus, upwind5GammaMidMinus,
      upwind5IdealGammaMid]

/-! ### Exact Step 2 Reconstructions (`Upwind3`, `Upwind5`, `WENO5`) & Stencil Representations -/

/-- Exact third-order `Upwind3` Step 2 reconstruction at Gauss–Legendre node $m \in \{0, 1\}$. -/
noncomputable def upwind3Step2 (m : Fin 2) (v : ℤ → ℝ) (j : ℤ) : ℝ :=
  ∑ r : Fin 2, upwind3Step2Weights r * step2Substencil (upwind3ExactC m) v j r
/-- Centered 3-cell stencil weights `![-gl2Node m / 2, 1, gl2Node m / 2]` for `upwind3Step2 m`. -/
noncomputable def upwind3Step2Stencil (m : Fin 2) : Fin 3 → ℝ := ![-gl2Node m / 2, 1, gl2Node m / 2]
/-- Exact fifth-order `Upwind5` Step 2 reconstruction at Gauss–Legendre node $m \in \{0, 1, 2\}$. -/
noncomputable def upwind5Step2 (m : Fin 3) (v : ℤ → ℝ) (j : ℤ) : ℝ :=
  match m with
  | 0 => ∑ r : Fin 3, upwind5ExactGammaLeft r * step2Substencil (upwind5ExactC 0) v j r
  | 1 => shiHuShuSigmaPlus *
        (∑ r : Fin 3, upwind5GammaMidPlus r * step2Substencil (upwind5ExactC 1) v j r) -
      shiHuShuSigmaMinus *
        (∑ r : Fin 3, upwind5GammaMidMinus r * step2Substencil (upwind5ExactC 1) v j r)
  | 2 => ∑ r : Fin 3, upwind5ExactGammaRight r * step2Substencil (upwind5ExactC 2) v j r
/-- Unified effective linear weights for `Upwind5` Step 2 across $m \in \{0, 1, 2\}$. -/
noncomputable def upwind5Step2Gamma : Fin 3 → Fin 3 → ℝ
  | 0 => upwind5ExactGammaLeft
  | 1 => upwind5IdealGammaMid
  | 2 => upwind5ExactGammaRight
/-- Centered 5-cell linear stencil weights for `upwind5Step2 m`. -/
noncomputable def upwind5Step2Stencil (m : Fin 3) : Fin 5 → ℝ :=
  let γ := upwind5Step2Gamma m; let C := upwind5ExactC m
  ![γ 2 * C 2 0, γ 1 * C 1 0 + γ 2 * C 2 1, γ 0 * C 0 0 + γ 1 * C 1 1 + γ 2 * C 2 2,
    γ 0 * C 0 1 + γ 1 * C 1 2, γ 0 * C 0 2]
theorem upwind3Step2_def (m : Fin 2) (v : ℤ → ℝ) (j : ℤ) : upwind3Step2 m v j =
    ∑ r : Fin 2, upwind3Step2Weights r * step2Substencil (upwind3ExactC m) v j r := by rfl
theorem upwind3Step2Stencil_def (m : Fin 2) :
    upwind3Step2Stencil m = ![-gl2Node m / 2, 1, gl2Node m / 2] := by rfl

/-- Centered 3-cell stencil expansion of `upwind3Step2` over $\{j - 1, j, j + 1\}$. -/
theorem upwind3Step2_eq_stencil (m : Fin 2) (v : ℤ → ℝ) (j : ℤ) :
    upwind3Step2 m v j = ∑ s : Fin 3, upwind3Step2Stencil m s * v (j - 1 + s) := by
  rw [sum_shift3, upwind3Step2_def, Fin.sum_univ_two, Fin.sum_univ_three, step2Substencil_def,
    step2Substencil_def, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [upwind3Step2Stencil, upwind3Step2Weights, upwind3ExactC, v2_0, v2_1, v3_0, v3_1, v3_2,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero, add_zero, sub_add_cancel]
  have h0 : j + -1 = j - 1 := by omega
  rw [h0]; ring

/-- Unified substencil-sum representation of `upwind5Step2` across all three nodes. -/
theorem upwind5Step2_eq_sum_gamma (m : Fin 3) (v : ℤ → ℝ) (j : ℤ) : upwind5Step2 m v j =
    ∑ r : Fin 3, upwind5Step2Gamma m r * step2Substencil (upwind5ExactC m) v j r := by
  rcases fin3_eq m with rfl | rfl | rfl
  · rfl
  · simp only [upwind5Step2, upwind5Step2Gamma, Fin.sum_univ_three, ← shiHuShu_split_eq_ideal]; ring
  · rfl

/-- Centered 5-cell stencil expansion of `upwind5Step2` over $\{j - 2, j - 1, j, j + 1, j + 2\}$. -/
theorem upwind5Step2_eq_stencil (m : Fin 3) (v : ℤ → ℝ) (j : ℤ) :
    upwind5Step2 m v j = ∑ s : Fin 5, upwind5Step2Stencil m s * v (j - 2 + s) := by
  have halg : ∀ (γ : Fin 3 → ℝ) (C : Fin 3 → Fin 3 → ℝ),
      γ 0 * (C 0 0 * v j + C 0 1 * v (j + 1) + C 0 2 * v (j + 2)) +
      γ 1 * (C 1 0 * v (j - 1) + C 1 1 * v j + C 1 2 * v (j + 1)) +
      γ 2 * (C 2 0 * v (j - 2) + C 2 1 * v (j - 1) + C 2 2 * v j) =
      γ 2 * C 2 0 * v (j - 2) + (γ 1 * C 1 0 + γ 2 * C 2 1) * v (j - 1) +
      (γ 0 * C 0 0 + γ 1 * C 1 1 + γ 2 * C 2 2) * v j +
      (γ 0 * C 0 1 + γ 1 * C 1 2) * v (j + 1) + γ 0 * C 0 2 * v (j + 2) := fun _ _ ↦ by ring
  have a0 : j - 2 + ((0 : Fin 5) : ℤ) = j - 2 := by change j - 2 + 0 = j - 2; omega
  have a1 : j - 2 + ((1 : Fin 5) : ℤ) = j - 1 := by change j - 2 + 1 = j - 1; omega
  have a2 : j - 2 + ((2 : Fin 5) : ℤ) = j := by change j - 2 + 2 = j; omega
  have a3 : j - 2 + ((3 : Fin 5) : ℤ) = j + 1 := by change j - 2 + 3 = j + 1; omega
  have a4 : j - 2 + ((4 : Fin 5) : ℤ) = j + 2 := by change j - 2 + 4 = j + 2; omega
  have b1 : v (j - 1 + 2) = v (j + 1) := congrArg v (by omega)
  have b2 : v (j - 2 + 1) = v (j - 1) := congrArg v (by omega)
  rw [upwind5Step2_eq_sum_gamma, Fin.sum_univ_three, Fin.sum_univ_five, a0, a1, a2, a3, a4]
  simp only [step2Substencil_def, Fin.sum_univ_three, upwind5Step2Stencil, v5_0, v5_1, v5_2, v5_3,
    v5_4, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    sub_zero, add_zero, sub_add_cancel, b1, b2]
  exact halg (upwind5Step2Gamma m) fun r l ↦ upwind5ExactC m r l

@[simp] theorem upwind3Step2_const (m : Fin 2) (c : ℝ) (j : ℤ) :
    upwind3Step2 m (fun _ ↦ c) j = c := by
  rw [upwind3Step2_eq_stencil, Fin.sum_univ_three]; simp [upwind3Step2Stencil]; ring
@[simp] theorem upwind5Step2_const (m : Fin 3) (c : ℝ) (j : ℤ) :
    upwind5Step2 m (fun _ ↦ c) j = c := by
  have hsub : ∀ r : Fin 3, step2Substencil (upwind5ExactC m) (fun _ ↦ c) j r = c := fun r ↦ by
    rw [step2Substencil_def, Fin.sum_univ_three]; simp [upwind5ExactC]; ring
  rw [upwind5Step2_eq_sum_gamma]; simp_rw [hsub, ← Finset.sum_mul]
  rcases fin3_eq m with rfl | rfl | rfl
  · simp [upwind5Step2Gamma]
  · simp [upwind5Step2Gamma, Fin.sum_univ_three, upwind5IdealGammaMid]; ring
  · simp [upwind5Step2Gamma]

/-- Exact quadratic polynomial cell-average reproduction for `upwind3Step2`. -/
theorem upwind3Step2_poly_exact {dy : ℝ} (hdy : dy ≠ 0) (m : Fin 2) (P : Polynomial ℝ)
    (hP : P.degree ≤ 2) (j : ℤ) : upwind3Step2 m (cellAverageInt dy (fun y ↦ P.eval y)) j =
      P.eval (cellCenter dy j + gl2Node m * dy) := by
  rw [upwind3Step2_eq_stencil, sum_shift3]
  refine stencil_reproduces_poly_of_moments (upwind3Step2Stencil m) ![-1, 0, 1] (gl2Node m) 2 ?_
    hdy P hP j
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro k hk; rcases fin2_eq m with rfl | rfl <;> fin_cases hk <;>
    simp only [Fin.sum_univ_three, upwind3Step2Stencil_def, gl2Node_zero, gl2Node_one,
      neg_inv_two_mul_sqrt3, inv_two_mul_sqrt3, v3_0, v3_1, v3_2] <;> ring_nf <;>
    (repeat rw [hs2]) <;> ring

private abbrev step2MomOk (m : Fin 3) : Prop :=
  ∀ k ∈ Finset.range (4 + 1), ∑ l : Fin 5, upwind5Step2Stencil m l *
    ((((![(-2 : ℤ), -1, 0, 1, 2] l : ℝ) + 1 / 2) ^ (k + 1) -
      ((![(-2 : ℤ), -1, 0, 1, 2] l : ℝ) - 1 / 2) ^ (k + 1)) / (k + 1 : ℝ)) = gl3Node m ^ k
private theorem upwind5Step2_moments_zero : step2MomOk 0 := by
  have hs2 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 15 ^ 3 = 15 * Real.sqrt 15 := by rw [pow_succ, hs2]
  have hs4 : Real.sqrt 15 ^ 4 = 225 := by
    calc Real.sqrt 15 ^ 4 = (Real.sqrt 15 ^ 2) ^ 2 := by ring
      _ = 225 := by rw [hs2]; norm_num
  intro k hk; fin_cases hk <;>
    simp only [Fin.sum_univ_five, upwind5Step2Stencil, upwind5Step2Gamma,
      upwind5ExactGammaLeft_def, upwind5ExactC_zero_eq, gl3Node_zero, v5_0, v5_1, v5_2, v5_3, v5_4,
      v3_0, v3_1, v3_2, Int.cast_neg, Int.cast_zero, Int.cast_one, Int.cast_ofNat] <;> ring_nf <;>
    (repeat rw [hs4]) <;> (repeat rw [hs3]) <;> (repeat rw [hs2]) <;> ring
private theorem upwind5Step2_moments_one : step2MomOk 1 := by
  intro k hk; fin_cases hk <;>
    simp only [Fin.sum_univ_five, upwind5Step2Stencil, upwind5Step2Gamma, upwind5IdealGammaMid,
      upwind5ExactC_one_eq_printed, upwind5PrintedC, gl3Node_one, v5_0, v5_1, v5_2, v5_3, v5_4,
      v3_0, v3_1, v3_2] <;> norm_num
private theorem upwind5Step2_moments_two : step2MomOk 2 := by
  have hs2 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 15 ^ 3 = 15 * Real.sqrt 15 := by rw [pow_succ, hs2]
  have hs4 : Real.sqrt 15 ^ 4 = 225 := by
    calc Real.sqrt 15 ^ 4 = (Real.sqrt 15 ^ 2) ^ 2 := by ring
      _ = 225 := by rw [hs2]; norm_num
  intro k hk; fin_cases hk <;>
    simp only [Fin.sum_univ_five, upwind5Step2Stencil, upwind5Step2Gamma,
      upwind5ExactGammaRight_def, upwind5ExactC_two_eq, gl3Node_two, v5_0, v5_1, v5_2, v5_3, v5_4,
      v3_0, v3_1, v3_2, Int.cast_neg, Int.cast_zero, Int.cast_one, Int.cast_ofNat] <;> ring_nf <;>
    (repeat rw [hs4]) <;> (repeat rw [hs3]) <;> (repeat rw [hs2]) <;> ring

/-- Exact quartic polynomial cell-average reproduction for `upwind5Step2`. -/
theorem upwind5Step2_poly_exact {dy : ℝ} (hdy : dy ≠ 0) (m : Fin 3) (P : Polynomial ℝ)
    (hP : P.degree ≤ 4) (j : ℤ) : upwind5Step2 m (cellAverageInt dy (fun y ↦ P.eval y)) j =
      P.eval (cellCenter dy j + gl3Node m * dy) := by
  rw [upwind5Step2_eq_stencil, sum_shift5]
  rcases fin3_eq m with rfl | rfl | rfl
  · exact stencil_reproduces_poly_of_moments (upwind5Step2Stencil 0) ![-2, -1, 0, 1, 2] (gl3Node 0)
      4 upwind5Step2_moments_zero hdy P hP j
  · exact stencil_reproduces_poly_of_moments (upwind5Step2Stencil 1) ![-2, -1, 0, 1, 2] (gl3Node 1)
      4 upwind5Step2_moments_one hdy P hP j
  · exact stencil_reproduces_poly_of_moments (upwind5Step2Stencil 2) ![-2, -1, 0, 1, 2] (gl3Node 2)
      4 upwind5Step2_moments_two hdy P hP j

/-- Fifth-order nonlinear `WENO5` Step 2 reconstruction at Gauss–Legendre node $m \in \{0, 1, 2\}$
with $\varepsilon = \Delta y^2$. -/
noncomputable def weno5Step2 (dy : ℝ) (m : Fin 3) (v : ℤ → ℝ) (j : ℤ) : ℝ :=
  let si := weno5Smoothness v j
  match m with
  | 0 => ∑ r : Fin 3, wenoJSWeight 2 (dy ^ 2) upwind5ExactGammaLeft si r *
      step2Substencil (upwind5ExactC 0) v j r
  | 1 => shiHuShuSigmaPlus * (∑ r : Fin 3, wenoJSWeight 2 (dy ^ 2) upwind5GammaMidPlus si r *
        step2Substencil (upwind5ExactC 1) v j r) -
      shiHuShuSigmaMinus * (∑ r : Fin 3, wenoJSWeight 2 (dy ^ 2) upwind5GammaMidMinus si r *
        step2Substencil (upwind5ExactC 1) v j r)
  | 2 => ∑ r : Fin 3, wenoJSWeight 2 (dy ^ 2) upwind5ExactGammaRight si r *
      step2Substencil (upwind5ExactC 2) v j r
/-- Local 5-cell stencil form of `weno5Step2` on `s : Fin 5 → ℝ`. -/
noncomputable def weno5Step2Local (dy : ℝ) (m : Fin 3) (s : Fin 5 → ℝ) : ℝ :=
  weno5Step2 dy m (extend5 s) 2

/-- Exact constant-state reproduction for `weno5Step2` at every Gauss–Legendre node `m`. -/
@[simp] theorem weno5Step2_const {dy : ℝ} (hdy : dy ≠ 0) (m : Fin 3) (c : ℝ) (j : ℤ) :
    weno5Step2 dy m (fun _ ↦ c) j = c := by
  have hdy2 : 0 < dy ^ 2 := sq_pos_of_ne_zero hdy
  have hsi := weno5Smoothness_nonneg (fun _ ↦ c) j
  have hsub : ∀ n r : Fin 3, step2Substencil (upwind5ExactC n) (fun _ ↦ c) j r = c := fun n r ↦ by
    rw [step2Substencil_def, Fin.sum_univ_three]; simp [upwind5ExactC]; ring
  rcases fin3_eq m with rfl | rfl | rfl
  · simp only [weno5Step2, hsub 0, ← Finset.sum_mul]
    rw [sum_wenoJSWeight_eq_one 2 upwind5ExactGammaLeft_nonneg
      (by rw [sum_upwind5ExactGammaLeft]; exact one_pos) hdy2 hsi, one_mul]
  · simp only [weno5Step2, hsub 1, ← Finset.sum_mul]
    rw [sum_wenoJSWeight_eq_one 2 upwind5GammaMidPlus_nonneg
      (by rw [sum_upwind5GammaMidPlus]; exact one_pos) hdy2 hsi,
      sum_wenoJSWeight_eq_one 2 upwind5GammaMidMinus_nonneg
      (by rw [sum_upwind5GammaMidMinus]; exact one_pos) hdy2 hsi]
    calc shiHuShuSigmaPlus * (1 * c) - shiHuShuSigmaMinus * (1 * c) =
        (shiHuShuSigmaPlus - shiHuShuSigmaMinus) * c := by ring
      _ = c := by rw [shiHuShuSigma_sub, one_mul]
  · simp only [weno5Step2, hsub 2, ← Finset.sum_mul]
    rw [sum_wenoJSWeight_eq_one 2 upwind5ExactGammaRight_nonneg
      (by rw [sum_upwind5ExactGammaRight]; exact one_pos) hdy2 hsi, one_mul]

/-- Reduction of `weno5Step2` to `upwind5Step2` under uniform smoothness indicators. -/
theorem weno5Step2_eq_upwind5_of_const_smoothness {dy β : ℝ} (hdy : dy ≠ 0) (m : Fin 3)
    {v : ℤ → ℝ} {j : ℤ} (hsi : ∀ r : Fin 3, weno5Smoothness v j r = β) :
    weno5Step2 dy m v j = upwind5Step2 m v j := by
  have hβ : 0 ≤ β := hsi 0 ▸ weno5Smoothness_nonneg v j 0
  have hdy2 : 0 < dy ^ 2 := sq_pos_of_ne_zero hdy
  have hpos : 0 < β + dy ^ 2 := by linarith
  rcases fin3_eq m with rfl | rfl | rfl
  · simp only [weno5Step2, upwind5Step2]; exact Finset.sum_congr rfl fun r _ ↦ by
      rw [wenoJSWeight_of_const_si 2 hpos sum_upwind5ExactGammaLeft hsi r]
  · simp only [weno5Step2, upwind5Step2]
    congr 1 <;> congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_
    · rw [wenoJSWeight_of_const_si 2 hpos sum_upwind5GammaMidPlus hsi r]
    · rw [wenoJSWeight_of_const_si 2 hpos sum_upwind5GammaMidMinus hsi r]
  · simp only [weno5Step2, upwind5Step2]; exact Finset.sum_congr rfl fun r _ ↦ by
      rw [wenoJSWeight_of_const_si 2 hpos sum_upwind5ExactGammaRight hsi r]

theorem weno5Step2_eq_local (dy : ℝ) (m : Fin 3) (v : ℤ → ℝ) (j : ℤ) :
    weno5Step2 dy m v j = weno5Step2Local dy m (fun s : Fin 5 ↦ v (j - 2 + s)) := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := extend5_shift v j
  have hsi : weno5Smoothness v j = weno5Smoothness (extend5 fun s : Fin 5 ↦ v (j - 2 + s)) 2 := by
    ext r; rcases fin3_eq r with rfl | rfl | rfl <;>
      simp only [weno5Smoothness_zero, weno5Smoothness_one, weno5Smoothness_two] <;> norm_num <;>
      (repeat rw [e0]) <;> (repeat rw [e1]) <;> (repeat rw [e2]) <;> (repeat rw [e3]);
      repeat rw [e4]
  have hsub : ∀ C : Matrix (Fin 3) (Fin 3) ℝ, ∀ r : Fin 3,
      step2Substencil C v j r = step2Substencil C (extend5 fun s : Fin 5 ↦ v (j - 2 + s)) 2 r := by
    intro C r; rcases fin3_eq r with rfl | rfl | rfl <;>
      simp only [step2Substencil_def, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, add_zero]
    · norm_num; simp only [e2, e3, e4]
    · have h1 : j - 1 + 1 = j := by omega
      have h2 : j - 1 + 2 = j + 1 := by omega
      rw [h1, h2]; norm_num; simp only [e1, e2, e3]
    · have h1 : j - 2 + 1 = j - 1 := by omega
      have h2 : j - 2 + 2 = j := by omega
      rw [h1, h2]; norm_num; simp only [e0, e1, e2]
  rcases fin3_eq m with rfl | rfl | rfl <;> simp only [weno5Step2Local, weno5Step2, hsi, hsub]

/-! ### Full 2D Dimension-by-Dimension Reconstruction & Interface Quadrature Exactness -/

/-- Exact 2D Cartesian cell average on cell $(i, j)$ of widths `dx` and `dy`. -/
noncomputable def cellAverage2D (dx dy : ℝ) (u : ℝ → ℝ → ℝ) (i j : ℤ) : ℝ :=
  cellAverageInt dx (fun x ↦ cellAverageInt dy (fun y ↦ u x y) j) i
theorem cellAverage2D_def (dx dy : ℝ) (u : ℝ → ℝ → ℝ) (i j : ℤ) : cellAverage2D dx dy u i j =
    cellAverageInt dx (fun x ↦ cellAverageInt dy (fun y ↦ u x y) j) i := by rfl
theorem cellAverage2D_mul (dx dy : ℝ) {f g : ℝ → ℝ} (i j : ℤ) :
    cellAverage2D dx dy (fun x y ↦ f x * g y) i j =
      cellAverageInt dx f i * cellAverageInt dy g j := by
  simp only [cellAverage2D_def, cellAverageInt_def, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]; ring

/-- Two-step 2D `Upwind3` reconstruction at $(x_{i+1/2}^-, y_j + \delta_m \Delta y)$. -/
noncomputable def upwind3DimByDimXMinus (uAvg : ℤ → ℤ → ℝ) (i j : ℤ) (m : Fin 2) : ℝ :=
  upwind3Step2 m (fun k ↦ upwind3Step1Minus (fun l ↦ uAvg l k) i) j
/-- Two-step 2D `Upwind3` reconstruction at $(x_{i-1/2}^+, y_j + \delta_m \Delta y)$. -/
noncomputable def upwind3DimByDimXPlus (uAvg : ℤ → ℤ → ℝ) (i j : ℤ) (m : Fin 2) : ℝ :=
  upwind3Step2 m (fun k ↦ upwind3Step1Plus (fun l ↦ uAvg l k) i) j
/-- Two-step 2D `Upwind3` reconstruction at $(x_i + \delta_m \Delta x, y_{j+1/2}^-)$. -/
noncomputable def upwind3DimByDimYMinus (uAvg : ℤ → ℤ → ℝ) (i j : ℤ) (m : Fin 2) : ℝ :=
  upwind3Step2 m (fun l ↦ upwind3Step1Minus (fun k ↦ uAvg l k) j) i
/-- Two-step 2D `Upwind5` reconstruction at $(x_{i+1/2}^-, y_j + \delta_m \Delta y)$. -/
noncomputable def upwind5DimByDimXMinus (uAvg : ℤ → ℤ → ℝ) (i j : ℤ) (m : Fin 3) : ℝ :=
  upwind5Step2 m (fun k ↦ upwind5Step1Minus (fun l ↦ uAvg l k) i) j
/-- Two-step 2D `Upwind5` reconstruction at $(x_{i-1/2}^+, y_j + \delta_m \Delta y)$. -/
noncomputable def upwind5DimByDimXPlus (uAvg : ℤ → ℤ → ℝ) (i j : ℤ) (m : Fin 3) : ℝ :=
  upwind5Step2 m (fun k ↦ upwind5Step1Plus (fun l ↦ uAvg l k) i) j
/-- Two-step 2D `Upwind5` reconstruction at $(x_i + \delta_m \Delta x, y_{j+1/2}^-)$. -/
noncomputable def upwind5DimByDimYMinus (uAvg : ℤ → ℤ → ℝ) (i j : ℤ) (m : Fin 3) : ℝ :=
  upwind5Step2 m (fun l ↦ upwind5Step1Minus (fun k ↦ uAvg l k) j) i
/-- Two-step 2D `WENO5` reconstruction at $(x_{i+1/2}^-, y_j + \delta_m \Delta y)$. -/
noncomputable def weno5DimByDimXMinus (dx dy : ℝ) (uAvg : ℤ → ℤ → ℝ) (i j : ℤ) (m : Fin 3) : ℝ :=
  weno5Step2 dy m (fun k ↦ weno5Step1Minus dx (fun l ↦ uAvg l k) i) j

theorem upwind3DimByDimXPlus_def (uAvg : ℤ → ℤ → ℝ) (i j : ℤ) (m : Fin 2) :
    upwind3DimByDimXPlus uAvg i j m =
      upwind3Step2 m (fun k ↦ upwind3Step1Plus (fun l ↦ uAvg l k) i) j := by rfl
theorem upwind5DimByDimXPlus_def (uAvg : ℤ → ℤ → ℝ) (i j : ℤ) (m : Fin 3) :
    upwind5DimByDimXPlus uAvg i j m =
      upwind5Step2 m (fun k ↦ upwind5Step1Plus (fun l ↦ uAvg l k) i) j := by rfl

/-- Commutativity of Step 1 in $x$ and Step 2 in $y$ for linear `Upwind3` reconstruction. -/
theorem upwind3DimByDimXMinus_comm (uAvg : ℤ → ℤ → ℝ) (i j : ℤ) (m : Fin 2) :
    upwind3DimByDimXMinus uAvg i j m =
      upwind3Step1Minus (fun l ↦ upwind3Step2 m (fun k ↦ uAvg l k) j) i := by
  simp only [upwind3DimByDimXMinus, upwind3Step2_eq_stencil, upwind3Step1Minus_eq_stencil,
    Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Commutativity of Step 1 in $x$ and Step 2 in $y$ for linear `Upwind5` reconstruction. -/
theorem upwind5DimByDimXMinus_comm (uAvg : ℤ → ℤ → ℝ) (i j : ℤ) (m : Fin 3) :
    upwind5DimByDimXMinus uAvg i j m =
      upwind5Step1Minus (fun l ↦ upwind5Step2 m (fun k ↦ uAvg l k) j) i := by
  simp only [upwind5DimByDimXMinus, upwind5Step2_eq_stencil, upwind5Step1Minus_eq_stencil,
    Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem linear_step_mul_const_upwind3Step1Minus (f : ℤ → ℝ) (c : ℝ) (i : ℤ) :
    upwind3Step1Minus (fun l ↦ f l * c) i = upwind3Step1Minus f i * c := by
  simp only [upwind3Step1Minus_eq_stencil, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem linear_step_const_mul_upwind3Step2 (m : Fin 2) (c : ℝ) (g : ℤ → ℝ) (j : ℤ) :
    upwind3Step2 m (fun k ↦ c * g k) j = c * upwind3Step2 m g j := by
  simp only [upwind3Step2_eq_stencil, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem linear_step_mul_const_upwind5Step1Minus (f : ℤ → ℝ) (c : ℝ) (i : ℤ) :
    upwind5Step1Minus (fun l ↦ f l * c) i = upwind5Step1Minus f i * c := by
  simp only [upwind5Step1Minus_eq_stencil, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem linear_step_const_mul_upwind5Step2 (m : Fin 3) (c : ℝ) (g : ℤ → ℝ) (j : ℤ) :
    upwind5Step2 m (fun k ↦ c * g k) j = c * upwind5Step2 m g j := by
  simp only [upwind5Step2_eq_stencil, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Full 2D Dimension-by-Dimension `Upwind3` Pointwise Exactness** on separable polynomials of
bidegree at most `(2, 2)`. -/
theorem upwind3DimByDimXMinus_poly_exact {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (P Q : Polynomial ℝ) (hP : P.degree ≤ 2) (hQ : Q.degree ≤ 2) (i j : ℤ) (m : Fin 2) :
    upwind3DimByDimXMinus (cellAverage2D dx dy (fun x y ↦ P.eval x * Q.eval y)) i j m =
      P.eval (cellRightEdge dx i) * Q.eval (cellCenter dy j + gl2Node m * dy) := by
  simp only [upwind3DimByDimXMinus, cellAverage2D_mul]
  simp_rw [linear_step_mul_const_upwind3Step1Minus, upwind3Step1Minus_poly_exact hdx P hP i,
    linear_step_const_mul_upwind3Step2, upwind3Step2_poly_exact hdy m Q hQ j]
/-- **Full 2D Dimension-by-Dimension `Upwind3` Interface Quadrature Exactness** on separable
polynomials of bidegree at most `(2, 2)`. -/
theorem upwind3DimByDimXMinus_quadrature_exact {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (P Q : Polynomial ℝ) (hP : P.degree ≤ 2) (hQ : Q.degree ≤ 2) (i j : ℤ) :
    ∑ m : Fin 2, gl2Weight m *
      upwind3DimByDimXMinus (cellAverage2D dx dy (fun x y ↦ P.eval x * Q.eval y)) i j m =
      dy⁻¹ * ∫ y in cellLeftEdge dy j..cellRightEdge dy j,
        P.eval (cellRightEdge dx i) * Q.eval y := by
  simp_rw [upwind3DimByDimXMinus_poly_exact hdx hdy P Q hP hQ i j, ← mul_left_comm (P.eval _)]
  rw [← Finset.mul_sum, gl2_quadrature_exact hdy Q (le_trans hQ (by decide)) j,
    cellAverageInt_def, smul_eq_mul, intervalIntegral.integral_const_mul]; ring
/-- **Full 2D Dimension-by-Dimension `Upwind5` Pointwise Exactness** on separable polynomials of
bidegree at most `(4, 4)`. -/
theorem upwind5DimByDimXMinus_poly_exact {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (P Q : Polynomial ℝ) (hP : P.degree ≤ 4) (hQ : Q.degree ≤ 4) (i j : ℤ) (m : Fin 3) :
    upwind5DimByDimXMinus (cellAverage2D dx dy (fun x y ↦ P.eval x * Q.eval y)) i j m =
      P.eval (cellRightEdge dx i) * Q.eval (cellCenter dy j + gl3Node m * dy) := by
  simp only [upwind5DimByDimXMinus, cellAverage2D_mul]
  simp_rw [linear_step_mul_const_upwind5Step1Minus, upwind5Step1Minus_poly_exact hdx P hP i,
    linear_step_const_mul_upwind5Step2, upwind5Step2_poly_exact hdy m Q hQ j]
/-- **Full 2D Dimension-by-Dimension `Upwind5` Interface Quadrature Exactness** on separable
polynomials of bidegree at most `(4, 4)`. -/
theorem upwind5DimByDimXMinus_quadrature_exact {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (P Q : Polynomial ℝ) (hP : P.degree ≤ 4) (hQ : Q.degree ≤ 4) (i j : ℤ) :
    ∑ m : Fin 3, gl3Weight m *
      upwind5DimByDimXMinus (cellAverage2D dx dy (fun x y ↦ P.eval x * Q.eval y)) i j m =
      dy⁻¹ * ∫ y in cellLeftEdge dy j..cellRightEdge dy j,
        P.eval (cellRightEdge dx i) * Q.eval y := by
  simp_rw [upwind5DimByDimXMinus_poly_exact hdx hdy P Q hP hQ i j, ← mul_left_comm (P.eval _)]
  rw [← Finset.mul_sum, gl3_quadrature_exact hdy Q (le_trans hQ (by decide)) j,
    cellAverageInt_def, smul_eq_mul, intervalIntegral.integral_const_mul]; ring
/-- Exact 2D constant-state reproduction for two-step nonlinear `weno5DimByDimXMinus`. -/
@[simp] theorem weno5DimByDimXMinus_const {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (c : ℝ)
    (i j : ℤ) (m : Fin 3) :
    weno5DimByDimXMinus dx dy (cellAverage2D dx dy (fun _ _ ↦ c)) i j m = c := by
  have havg : cellAverage2D dx dy (fun _ _ ↦ c) = fun _ _ ↦ c := by
    ext l k; simp [cellAverage2D_def, cellAverageInt_const hdy, cellAverageInt_const hdx]
  rw [havg]; simp [weno5DimByDimXMinus, weno5Step1Minus_const hdx, weno5Step2_const hdy]

end Papers.arxiv_2408_03483
