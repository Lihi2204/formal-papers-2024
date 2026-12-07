module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo M. G. Vila, Eric C. Kerrigan, Paul
   Bruce, "Tight Bounds on Polynomials and Its Application to Dynamic Optimization Problems",
   arXiv:2403.07707 (v4), https://arxiv.org/abs/2403.07707, DOI:
   https://doi.org/10.1109/TAC.2026.3678437. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussRadau
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2403_07707.BernsteinBounds

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Lagrange-to-Bernstein Conversion Matrix and Interval Bounds

Conversion matrix $C = B V^{-1}$ mapping nodal values $y \in \mathbb{R}^{n_p + 1}$ at distinct
interpolation points $\{\tau^y_j\}_{j=0}^{n_p}$ to Bernstein coefficients $\beta = C y$ on $[0, 1]$
via the Vandermonde matrix $V$ of the scaled nodes $\{0.5 \tau^y_j + 0.5\}_{j=0}^{n_p}$,
rigorous uniform enclosure $y_\ell \le C y \le y_u \implies y_\ell \le \tilde{y}(\tau; y) \le y_u$
on $[-1, 1]$, and a nodal-only counterexample on 3-point Legendre–Gauss–Radau nodes.

## Main declarations

- `Papers.arxiv_2403_07707.scaledNodes`, `Papers.arxiv_2403_07707.scaledVandermonde`: affine
  rescaling $s_j = 0.5 \tau^y_j + 0.5$ from $[-1, 1]$ to $[0, 1]$ and its Vandermonde matrix $V$.
- `Papers.arxiv_2403_07707.lagrangeToBernsteinMatrix`: conversion matrix $C = B V^{-1}$
  mapping nodal values $y$ to degree-$n_p$ Bernstein coefficients $\beta = C y$.
- `Papers.arxiv_2403_07707.bernsteinEval_lagrangeToBernsteinMatrix_mulVec`: exact identity
  $\mathrm{bernsteinEval}\ n_p\ (C y)\ (0.5 \tau + 0.5) =
  \mathrm{Lagrange.nodalReconstruct}\ \tau^y\ y\ \tau$.
- `Papers.arxiv_2403_07707.lagrange_mem_Icc_of_coeff_mem_Icc`: rigorous interval containment
  $y_\ell \le C y \le y_u \implies y_\ell \le \tilde{y}(\tau; y) \le y_u$ for all
  $\tau \in [-1, 1]$.
- `Papers.arxiv_2403_07707.lgr3_nodal_bounds_insufficient`: explicit 3-point LGR nodal
  trajectory satisfying $0 \le y_j \le 1$ at all nodes while exceeding $1$ at $\tau = -1/5$.

## Source correspondence

From `brief.tex` (`arXiv:2403.07707v4`, Sections IV-E–IV-F):
- Eq. (41): `scaledNodes`, `scaledVandermonde`,
  `lagrangeToBernsteinMatrix`, `bernsteinEval_lagrangeToBernsteinMatrix_mulVec`.
- Eq. (42): `lagrange_mem_Icc_of_coeff_mem_Icc`.
- Eqs. (39)–(40): `lgr3_nodal_bounds_insufficient`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_07707

open Matrix Polynomial
open scoped Polynomial

section LagrangeToBernstein

/-- Linearly scaled interpolation nodes $s_j = 0.5 \tau^y_j + 0.5$ mapping $[-1, 1]$ onto
$[0, 1]$. -/
@[expose, nolint defsWithUnderscore] noncomputable def scaledNodes
    (n : ℕ) (τ : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun j ↦ (1 / 2 : ℝ) * τ j + (1 / 2 : ℝ)

lemma scaledNodes_def (n : ℕ) (τ : Fin (n + 1) → ℝ) :
    scaledNodes n τ = fun j ↦ (1 / 2 : ℝ) * τ j + (1 / 2 : ℝ) := rfl

@[simp, grind =]
lemma scaledNodes_apply (n : ℕ) (τ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    scaledNodes n τ j = (1 / 2 : ℝ) * τ j + (1 / 2 : ℝ) := rfl

/-- Scaling by $t \mapsto 0.5 t + 0.5$ preserves injectivity of interpolation nodes. -/
theorem injective_scaledNodes {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : Function.Injective τ) :
    Function.Injective (scaledNodes n τ) := by
  intro i j hij
  simp only [scaledNodes_apply] at hij
  exact hτ (by linarith)

/-- Nodes in $[-1, 1]$ map under `scaledNodes` into $[0, 1]$. -/
theorem scaledNodes_mem_Icc {n : ℕ} {τ : Fin (n + 1) → ℝ}
    (hτ : ∀ j, τ j ∈ Set.Icc (-1 : ℝ) 1) (j : Fin (n + 1)) :
    scaledNodes n τ j ∈ Set.Icc (0 : ℝ) 1 := by
  have hj := hτ j
  simp only [scaledNodes_apply, Set.mem_Icc] at hj ⊢
  exact ⟨by linarith [hj.1], by linarith [hj.2]⟩

/-- Vandermonde matrix $V_{j,k} = (0.5 \tau^y_j + 0.5)^k$ for the scaled interpolation nodes. -/
@[expose, nolint defsWithUnderscore] noncomputable def scaledVandermonde
    (n : ℕ) (τ : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.vandermonde (scaledNodes n τ)

lemma scaledVandermonde_def (n : ℕ) (τ : Fin (n + 1) → ℝ) :
    scaledVandermonde n τ = Matrix.vandermonde (scaledNodes n τ) := rfl

/-- For pairwise distinct nodes $\tau^y$, `scaledVandermonde n τ` has invertible determinant. -/
theorem isUnit_det_scaledVandermonde {n : ℕ} {τ : Fin (n + 1) → ℝ}
    (hτ : Function.Injective τ) :
    IsUnit (scaledVandermonde n τ).det := by
  rw [isUnit_iff_ne_zero, scaledVandermonde_def, Matrix.det_vandermonde_ne_zero_iff]
  exact injective_scaledNodes hτ

/-- Right inverse identity $V V^{-1} = I$ for pairwise distinct nodes. -/
theorem scaledVandermonde_mul_nonsing_inv {n : ℕ} {τ : Fin (n + 1) → ℝ}
    (hτ : Function.Injective τ) :
    scaledVandermonde n τ * (scaledVandermonde n τ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_scaledVandermonde hτ)

/-- Left inverse identity $V^{-1} V = I$ for pairwise distinct nodes. -/
theorem nonsing_inv_mul_scaledVandermonde {n : ℕ} {τ : Fin (n + 1) → ℝ}
    (hτ : Function.Injective τ) :
    (scaledVandermonde n τ)⁻¹ * scaledVandermonde n τ = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_scaledVandermonde hτ)

/-- Lagrange-to-Bernstein conversion matrix $C = B V^{-1}$ (Eq. (41))
mapping nodal values $y \in \mathbb{R}^{n_p + 1}$ at $\{\tau^y_j\}_{j=0}^{n_p}$ to Bernstein
coefficients $\beta = C y$ on $[0, 1]$. -/
@[expose, nolint defsWithUnderscore] noncomputable def lagrangeToBernsteinMatrix
    (n : ℕ) (τ : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  bernsteinCoeffMatrix n * (scaledVandermonde n τ)⁻¹

lemma lagrangeToBernsteinMatrix_def (n : ℕ) (τ : Fin (n + 1) → ℝ) :
    lagrangeToBernsteinMatrix n τ = bernsteinCoeffMatrix n * (scaledVandermonde n τ)⁻¹ := rfl

/-- Exact polynomial identity (Eq. (41)): evaluating the Bernstein
polynomial with coefficients $\beta = C y$ at $0.5 \tau + 0.5$ equals the Lagrange interpolating
polynomial $\tilde{y}(\tau; y)$ at nodes $\tau^y$. -/
theorem bernsteinEval_lagrangeToBernsteinMatrix_mulVec {n : ℕ} {τ : Fin (n + 1) → ℝ}
    (hτ : Function.Injective τ) (y : Fin (n + 1) → ℝ) (t : ℝ) :
    bernsteinEval n ((lagrangeToBernsteinMatrix n τ).mulVec y) ((1 / 2 : ℝ) * t + (1 / 2 : ℝ)) =
      Lagrange.nodalReconstruct τ y t := by
  let α : Fin (n + 1) → ℝ := (scaledVandermonde n τ)⁻¹.mulVec y
  have hC : (lagrangeToBernsteinMatrix n τ).mulVec y = (bernsteinCoeffMatrix n).mulVec α := by
    rw [lagrangeToBernsteinMatrix_def, ← Matrix.mulVec_mulVec]
  rw [hC, bernsteinEval_apply, sum_bernsteinCoeffMatrix_mulVec_mul_eval]
  let q : ℝ[X] := ∑ k : Fin (n + 1), Polynomial.C (α k) * Polynomial.X ^ k.1
  have hq_eval : ∀ s : ℝ, q.eval s = ∑ k : Fin (n + 1), α k * s ^ k.1 := by
    intro s
    simp [q, Polynomial.eval_finsetSum]
  rw [← hq_eval]
  have hq_deg : q.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (n + 1))).mpr fun k _ ↦ ?_
    calc (Polynomial.C (α k) * Polynomial.X ^ k.1).degree
        ≤ (Polynomial.C (α k)).degree + (Polynomial.X ^ k.1).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + (k.1 : WithBot ℕ) := by
          gcongr
          · exact Polynomial.degree_C_le
          · exact Polynomial.degree_X_pow_le k.1
      _ = (k.1 : WithBot ℕ) := zero_add _
      _ < ((n + 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr k.2
  have hs_inj : Function.Injective (scaledNodes n τ) := injective_scaledNodes hτ
  have hq_nodes : ∀ i : Fin (n + 1), q.eval (scaledNodes n τ i) = y i := by
    intro i
    rw [hq_eval]
    have hVα : ((scaledVandermonde n τ).mulVec α) i = y i := by
      dsimp only [α]
      rw [Matrix.mulVec_mulVec, scaledVandermonde_mul_nonsing_inv hτ, Matrix.one_mulVec]
    simpa [scaledVandermonde_def, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply,
      mul_comm] using hVα
  have hq_interp : q = Lagrange.interpolate Finset.univ (scaledNodes n τ) y := by
    have heq := Lagrange.eq_interpolate hs_inj.injOn hq_deg
    have hfun : (fun i : Fin (n + 1) ↦ q.eval (scaledNodes n τ i)) = y := funext hq_nodes
    rwa [hfun] at heq
  rw [hq_interp, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  simp only [Lagrange.nodalReconstruct_apply, Polynomial.eval_mul, Polynomial.eval_C,
    smul_eq_mul, mul_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have haff := Lagrange.eval_basis_affine (s := Finset.univ) (ξ := τ)
    (t₀ := (1 / 2 : ℝ)) hhalf j t
  have hnodes : (fun k ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * τ k) = scaledNodes n τ := by
    funext k
    simp [scaledNodes_apply]
    ring
  have harg : (1 / 2 : ℝ) + (1 / 2 : ℝ) * t = t * (1 / 2 : ℝ) + (1 / 2 : ℝ) := by ring
  rwa [hnodes, harg] at haff

/-- **Rigorous interval bounds on interpolating polynomials (Eq. (42))**:
if $y_\ell \le (C y)_j \le y_u$ for every $j \in \{0, \dots, n_p\}$, then
$y_\ell \le \tilde{y}(\tau; y) \le y_u$ for all $\tau \in [-1, 1]$. -/
theorem lagrange_mem_Icc_of_coeff_mem_Icc {n : ℕ} {τ : Fin (n + 1) → ℝ}
    (hτ : Function.Injective τ) (y : Fin (n + 1) → ℝ) {y_l y_u : ℝ}
    (hCy : ∀ j : Fin (n + 1), (lagrangeToBernsteinMatrix n τ).mulVec y j ∈ Set.Icc y_l y_u)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    Lagrange.nodalReconstruct τ y t ∈ Set.Icc y_l y_u := by
  rw [← bernsteinEval_lagrangeToBernsteinMatrix_mulVec hτ y t]
  have hs : (1 / 2 : ℝ) * t + (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact bernsteinEval_mem_Icc_of_coeff_mem_Icc n ((lagrangeToBernsteinMatrix n τ).mulVec y) hCy hs

/-- Non-constant witness for `lagrange_mem_Icc_of_coeff_mem_Icc`: for nodes $\tau = (-1, 1)$
and nodal values $y = (0, 1)$, the Bernstein coefficients are $\beta = Cy = (0, 1) \in [0, 1]^2$,
yielding $0 \le \tilde{y}(\tau; y) \le 1$ on $[-1, 1]$ with $\tilde{y}(1/2; y) = 3/4$. -/
theorem lagrange_mem_Icc_witness :
    let τ : Fin 2 → ℝ := ![-1, 1]
    let y : Fin 2 → ℝ := ![0, 1]
    Function.Injective τ ∧
      (∀ j : Fin 2, (lagrangeToBernsteinMatrix 1 τ).mulVec y j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, Lagrange.nodalReconstruct τ y t ∈ Set.Icc (0 : ℝ) 1) ∧
      Lagrange.nodalReconstruct τ y (1 / 2 : ℝ) = 3 / 4 := by
  dsimp only
  set τ : Fin 2 → ℝ := ![-1, 1]
  set y : Fin 2 → ℝ := ![0, 1]
  have hτ : Function.Injective τ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [τ] <;> norm_num at hij
  have hV_mul : (scaledVandermonde 1 τ).mulVec ![0, 1] = y := by
    ext i
    fin_cases i <;> simp [scaledVandermonde_def, scaledNodes_apply, Matrix.mulVec, dotProduct,
      Matrix.vandermonde_apply, τ, y]; norm_num
  have hCy_eq : (lagrangeToBernsteinMatrix 1 τ).mulVec y = ![0, 1] := by
    rw [lagrangeToBernsteinMatrix_def, ← hV_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      nonsing_inv_mul_scaledVandermonde hτ, Matrix.mul_one]
    ext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, bernsteinCoeffMatrix_def]
  have hCy : ∀ j : Fin 2, (lagrangeToBernsteinMatrix 1 τ).mulVec y j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    rw [hCy_eq]
    fin_cases j <;> simp
  have heval : Lagrange.nodalReconstruct τ y (1 / 2 : ℝ) = 3 / 4 := by
    have hp : (Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) * Polynomial.X).natDegree ≤
        1 := by compute_degree!
    have hy : y = fun j ↦ (Polynomial.C (1 / 2 : ℝ) +
        Polynomial.C (1 / 2 : ℝ) * Polynomial.X).eval (τ j) := by
      ext j; fin_cases j <;> simp [τ, y]; norm_num
    rw [hy, Lagrange.nodalReconstruct_eval_poly hτ hp]
    simp; norm_num
  exact ⟨hτ, hCy, fun t ht ↦ lagrange_mem_Icc_of_coeff_mem_Icc hτ y hCy ht, heval⟩

end LagrangeToBernstein

section NodalOnlyCounterexample

/-- Closed-form evaluation of the Jacobi polynomial $P_2^{(0, 1)}(x) = (5x^2 - 2x - 1)/2$. -/
private lemma eval_jacobiPoly_zero_one_two (x : ℝ) :
    (Polynomial.jacobiPoly ℝ 0 1 2).eval x = (5 * x ^ 2 - 2 * x - 1) / 2 := by
  rw [Polynomial.jacobiPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.cast_ofNat, zero_add, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  have hc0 : Ring.choose (2 : ℝ) 0 = 1 := by simp
  have hc1 : Ring.choose (2 : ℝ) 1 = 2 := by
    rw [← Nat.cast_ofNat, Ring.choose_natCast]
    norm_num
  have hc2 : Ring.choose (2 : ℝ) 2 = 1 := by
    rw [← Nat.cast_ofNat, Ring.choose_natCast]
    norm_num
  have hd0 : Ring.choose ((1 : ℝ) + 2) 0 = 1 := by
    rw [show (1 : ℝ) + 2 = 3 by norm_num]
    simp
  have hd1 : Ring.choose ((1 : ℝ) + 2) 1 = 3 := by
    rw [show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]
    norm_num
  have hd2 : Ring.choose ((1 : ℝ) + 2) 2 = 3 := by
    rw [show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]
    norm_num
  rw [hc0, hc1, hc2, hd0, hd1, hd2]
  ring

/-- The two interior nodes of the 3-point Legendre–Gauss–Radau quadrature rule are
$\tau_1 = (1 - \sqrt{6})/5$ and $\tau_2 = (1 + \sqrt{6})/5$. -/
private lemma lgrNode_three_interior :
    Quadrature.lgrNode 3 1 = (1 - Real.sqrt 6) / 5 ∧
      Quadrature.lgrNode 3 2 = (1 + Real.sqrt 6) / 5 := by
  set r₁ : ℝ := Quadrature.lgrNode 3 1
  set r₂ : ℝ := Quadrature.lgrNode 3 2
  have hr₁_eq : r₁ = Polynomial.jacobiZero 0 1 2 0 := Quadrature.lgrNode_succ 2 0
  have hr₂_eq : r₂ = Polynomial.jacobiZero 0 1 2 1 := Quadrature.lgrNode_succ 2 1
  have hr₁_lt_r₂ : r₁ < r₂ := by
    rw [hr₁_eq, hr₂_eq]
    exact Polynomial.strictMono_jacobiZero (by norm_num) (by norm_num) 2 (by decide)
  have hquad : ∀ r : ℝ, (Polynomial.jacobiPoly ℝ 0 1 2).eval r = 0 →
      r = (1 - Real.sqrt 6) / 5 ∨ r = (1 + Real.sqrt 6) / 5 := by
    intro r hr
    rw [eval_jacobiPoly_zero_one_two] at hr
    have hsq : (5 * r - 1) ^ 2 = (Real.sqrt 6) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · right; linarith
    · left; linarith
  have hroot₁ : r₁ = (1 - Real.sqrt 6) / 5 ∨ r₁ = (1 + Real.sqrt 6) / 5 :=
    hquad r₁ (hr₁_eq ▸ Polynomial.eval_jacobiZero (by norm_num) (by norm_num) 2 0)
  have hroot₂ : r₂ = (1 - Real.sqrt 6) / 5 ∨ r₂ = (1 + Real.sqrt 6) / 5 :=
    hquad r₂ (hr₂_eq ▸ Polynomial.eval_jacobiZero (by norm_num) (by norm_num) 2 1)
  have hsqrt_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  rcases hroot₁ with h₁ | h₁ <;> rcases hroot₂ with h₂ | h₂
  · exfalso; linarith
  · exact ⟨h₁, h₂⟩
  · exfalso; linarith
  · exfalso; linarith

/-- Explicit nodal values $y = (0, 1, 0)$ at the 3 Legendre–Gauss–Radau nodes
$\tau_0 = -1, \tau_1 = (1 - \sqrt{6})/5, \tau_2 = (1 + \sqrt{6})/5$, showing that enforcing
pointwise bounds $0 \le y_j \le 1$ only at the collocation nodes (Eq. (39))
fails to enforce $0 \le \tilde{y}(\tau; y) \le 1$ across $[-1, 1]$ (Eq. (40)). -/
theorem lgr3_nodal_bounds_insufficient :
    let y : Fin 3 → ℝ := ![0, 1, 0]
    (∀ j : Fin 3, y j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∃ t ∈ Set.Icc (-1 : ℝ) 1, 1 < Lagrange.nodalReconstruct (Quadrature.lgrNode 3) y t := by
  dsimp only
  set y : Fin 3 → ℝ := ![0, 1, 0]
  refine ⟨?_, -1 / 5, ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro j
    fin_cases j <;> simp [y]
  · rw [Lagrange.nodalReconstruct_apply, Fin.sum_univ_three]
    have hy0 : y 0 = 0 := rfl
    have hy1 : y 1 = 1 := rfl
    have hy2 : y 2 = 0 := rfl
    rw [hy0, hy1, hy2, smul_zero, zero_add, smul_zero, add_zero, smul_eq_mul, mul_one]
    have h0 : Quadrature.lgrNode 3 0 = -1 := Quadrature.lgrNode_zero 2
    have h1 : Quadrature.lgrNode 3 1 = (1 - Real.sqrt 6) / 5 := lgrNode_three_interior.1
    have h2 : Quadrature.lgrNode 3 2 = (1 + Real.sqrt 6) / 5 := lgrNode_three_interior.2
    have herase : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
    have hprod : ∀ f : Fin 3 → ℝ,
        ∏ j ∈ Finset.univ.erase (1 : Fin 3), f j = f 0 * f 2 := by
      intro f
      rw [herase, Finset.prod_pair (by decide)]
    simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, hprod, h0, h1, h2]
    have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hsqrt_gt : (12 / 5 : ℝ) < Real.sqrt 6 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt_lt : Real.sqrt 6 < (5 / 2 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hden_pos : 0 < 3 * Real.sqrt 6 - 3 := by linarith
    have ha : ((1 - Real.sqrt 6) / 5 - -1) * (6 + Real.sqrt 6) = 6 := by
      calc ((1 - Real.sqrt 6) / 5 - -1) * (6 + Real.sqrt 6)
          = (36 - Real.sqrt 6 ^ 2) / 5 := by ring
        _ = 6 := by rw [hsq6]; norm_num
    have hb : ((1 - Real.sqrt 6) / 5 - (1 + Real.sqrt 6) / 5) * (-5 * Real.sqrt 6) = 12 := by
      calc ((1 - Real.sqrt 6) / 5 - (1 + Real.sqrt 6) / 5) * (-5 * Real.sqrt 6)
          = 2 * Real.sqrt 6 ^ 2 := by ring
        _ = 12 := by rw [hsq6]; norm_num
    have hinv1 : ((1 - Real.sqrt 6) / 5 - -1)⁻¹ = (6 + Real.sqrt 6) / 6 :=
      inv_eq_of_mul_eq_one_right (by linarith [ha])
    have hinv2 : ((1 - Real.sqrt 6) / 5 - (1 + Real.sqrt 6) / 5)⁻¹ = (-5 * Real.sqrt 6) / 12 :=
      inv_eq_of_mul_eq_one_right (by linarith [hb])
    have hval :
        ((1 - Real.sqrt 6) / 5 - -1)⁻¹ * (-1 / 5 - -1) *
          (((1 - Real.sqrt 6) / 5 - (1 + Real.sqrt 6) / 5)⁻¹ * (-1 / 5 - (1 + Real.sqrt 6) / 5)) =
        (2 + Real.sqrt 6) / (3 * Real.sqrt 6 - 3) := by
      rw [hinv1, hinv2, eq_div_iff hden_pos.ne']
      calc (6 + Real.sqrt 6) / 6 * (-1 / 5 - -1) *
            ((-5 * Real.sqrt 6) / 12 * (-1 / 5 - (1 + Real.sqrt 6) / 5)) * (3 * Real.sqrt 6 - 3)
          = (6 + Real.sqrt 6) * (2 + Real.sqrt 6) *
              (Real.sqrt 6 * (Real.sqrt 6 - 1)) / 30 := by ring
        _ = (12 + 8 * Real.sqrt 6 + Real.sqrt 6 ^ 2) *
              (Real.sqrt 6 ^ 2 - Real.sqrt 6) / 30 := by ring
        _ = (18 + 8 * Real.sqrt 6) * (6 - Real.sqrt 6) / 30 := by rw [hsq6]; ring
        _ = (108 + 30 * Real.sqrt 6 - 8 * Real.sqrt 6 ^ 2) / 30 := by ring
        _ = 2 + Real.sqrt 6 := by rw [hsq6]; ring
    rw [hval, one_lt_div hden_pos]
    linarith

end NodalOnlyCounterexample

end Papers.arxiv_2403_07707
