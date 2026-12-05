module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Kucherova, Gbocho M. Terasaki, Selma
   Strango, Maxime Theillard, "Least SQuares Discretizations (LSQD): a robust and versatile
   meshless paradigm for solving elliptic PDEs", arXiv:2406.13872,
   https://arxiv.org/abs/2406.13872. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Convex-Hull Vicinities and Centered Rescaled Local Polynomial Bases for LSQD

Formalizes the geometric vicinities and centered rescaled local polynomial bases of the Least
Squares Discretizations (LSQD) method from Sections 2.1, 2.3, and 3.1 of Kucherova, Terasaki,
Strango, and Theillard (`arXiv:2406.13872`).

## Main declarations

* `vicinity`, `vicinity_def`, `mem_vicinity_of_mem`, `convex_vicinity`, `segment_subset_vicinity`,
  `abs_sub_le_of_mem_vicinity`: convex-hull local vicinities and coordinatewise box bounds.
* `patchRadius1D`, `patchRadius1D_nonneg`, `abs_sub_le_patchRadius1D`, `patchRadius1D_pos`:
  one-dimensional neighborhood rescaling radius.
* `basis1D`, `basis1D_def`, `basis1D_zero`, `basis1D_self`, `abs_basis1D_le_one`,
  `abs_basis1D_le_one_of_mem_vicinity`, `contDiff_basis1D`, `deriv_basis1D`, `deriv2_basis1D`,
  `linearIndependent_basis1D`, `poly_eval_eq_sum_basis1D`, `exists_coeffs_eq_poly_1D`:
  one-dimensional centered rescaled monomial basis, derivatives, linear independence, and exact
  Taylor-rescaled polynomial reproduction.
* `bivariateExponents`, `two_mul_card_bivariateExponents`, `card_bivariateExponents`,
  `finrank_polyFunSubmodule_two_eq_card_bivariateExponents`: planar total-degree exponent set,
  exact cardinality `(P + 1) * (P + 2) / 2`, and dimension bridge to `Module.polyFunSubmodule`.
* `basis2D`, `basis2D_def`, `basis2D_zero`, `basis2D_self`, `abs_basis2D_le_one`,
  `abs_basis2D_le_one_of_mem_vicinity`, `contDiff_basis2D`, `fderiv_basis2D_single_zero`,
  `fderiv_basis2D_single_one`, `gradient_basis2D`, `laplacian_basis2D`, `linearIndependent_basis2D`,
  `exists_coeffs_eq_mvPolynomial_2D`: planar centered rescaled tensor-product basis, directional
  derivatives, gradient, Laplacian, linear independence, and bivariate polynomial reproduction.

## Source correspondence

* Section 2.1 ("General Presentation"): `vicinity`, `mem_vicinity_of_mem`, `convex_vicinity`,
  `segment_subset_vicinity`, `abs_sub_le_of_mem_vicinity`.
* Section 2.3, eq. (12): `patchRadius1D`, `basis1D`, `abs_basis1D_le_one`, `contDiff_basis1D`,
  `deriv_basis1D`, `deriv2_basis1D`, `linearIndependent_basis1D`, `exists_coeffs_eq_poly_1D`.
* Section 3.1, eqs. (14)--(17): `bivariateExponents`, `two_mul_card_bivariateExponents`,
  `card_bivariateExponents`, `finrank_polyFunSubmodule_two_eq_card_bivariateExponents`, `basis2D`,
  `abs_basis2D_le_one`, `contDiff_basis2D`, `fderiv_basis2D_single_zero`,
  `fderiv_basis2D_single_one`, `gradient_basis2D`, `laplacian_basis2D`, `linearIndependent_basis2D`,
  `exists_coeffs_eq_mvPolynomial_2D`.
-/

@[expose] public section

namespace Papers.arxiv_2406_13872

open Laplacian

/-! ### 1. Convex-Hull Vicinities -/

section Vicinity

/-- Local vicinity defined as the real convex hull of a finite neighbor set `V`. -/
def vicinity {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))

/-- Definitional formula for `vicinity`. -/
theorem vicinity_def {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d))) :
    vicinity V = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))) := rfl

/-- Every neighbor point in `V` belongs to `vicinity V`. -/
theorem mem_vicinity_of_mem {d : ℕ} {V : Finset (EuclideanSpace ℝ (Fin d))}
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ V) : y ∈ vicinity V :=
  subset_convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))) hy

/-- Every local vicinity `vicinity V` is convex. -/
theorem convex_vicinity {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ (vicinity V) :=
  convex_convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))

/-- The closed line segment joining any two points of `vicinity V` stays in `vicinity V`. -/
theorem segment_subset_vicinity {d : ℕ} {V : Finset (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ vicinity V) (hy : y ∈ vicinity V) :
    segment ℝ x y ⊆ vicinity V :=
  (convex_vicinity V).segment_subset hx hy

/-- Coordinatewise `ℓ^∞` box bounds on `V` propagate to the entire convex hull `vicinity V`. -/
theorem abs_sub_le_of_mem_vicinity {d : ℕ} {V : Finset (EuclideanSpace ℝ (Fin d))}
    {c x : EuclideanSpace ℝ (Fin d)} {k : Fin d} {h : ℝ}
    (hV : ∀ y ∈ V, |y k - c k| ≤ h) (hx : x ∈ vicinity V) : |x k - c k| ≤ h := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {z | |z k - c k| ≤ h}
  have hconv : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    change |((a • u + b • v) k - c k)| ≤ h
    have hsplit : (a • u + b • v) k - c k = a * (u k - c k) + b * (v k - c k) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc
        a * u k + b * v k - c k = a * u k + b * v k - (a + b) * c k := by rw [hab, one_mul]
        _ = a * (u k - c k) + b * (v k - c k) := by ring
    rw [hsplit]
    calc
      |a * (u k - c k) + b * (v k - c k)| ≤ |a * (u k - c k)| + |b * (v k - c k)| :=
        abs_add_le _ _
      _ = a * |u k - c k| + b * |v k - c k| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * h + b * h :=
        add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
      _ = h := by rw [← add_mul, hab, one_mul]
  exact convexHull_min (fun y hy ↦ hV y hy) hconv hx

end Vicinity

/-! ### 2. One-Dimensional Centered Rescaled Monomial Basis -/

section OneDimensional

/-- One-dimensional neighborhood rescaling radius `max_{y ∈ V} |y - x₀|` (`0` if `V` is empty). -/
def patchRadius1D (x₀ : ℝ) (V : Finset ℝ) : ℝ :=
  if hV : V.Nonempty then V.sup' hV (fun y ↦ |y - x₀|) else 0

/-- The one-dimensional patch radius is always nonnegative. -/
theorem patchRadius1D_nonneg (x₀ : ℝ) (V : Finset ℝ) : 0 ≤ patchRadius1D x₀ V := by
  rw [patchRadius1D]
  split_ifs with hV
  · obtain ⟨y, hy⟩ := hV
    exact le_trans (abs_nonneg (y - x₀)) (Finset.le_sup' (fun z ↦ |z - x₀|) hy)
  · exact le_rfl

/-- Every member `y ∈ V` satisfies `|y - x₀| ≤ patchRadius1D x₀ V`. -/
theorem abs_sub_le_patchRadius1D {x₀ : ℝ} {V : Finset ℝ} {y : ℝ} (hy : y ∈ V) :
    |y - x₀| ≤ patchRadius1D x₀ V := by
  rw [patchRadius1D]
  split_ifs with hV
  · exact Finset.le_sup' (fun z ↦ |z - x₀|) hy
  · exact False.elim (hV ⟨y, hy⟩)

/-- If `V` contains at least one point distinct from `x₀`, then `patchRadius1D x₀ V` is positive. -/
theorem patchRadius1D_pos {x₀ : ℝ} {V : Finset ℝ} (h : ∃ y ∈ V, y ≠ x₀) :
    0 < patchRadius1D x₀ V := by
  obtain ⟨y, hy, hyne⟩ := h
  exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hyne)) (abs_sub_le_patchRadius1D hy)

/-- One-dimensional centered rescaled monomial basis function `((x - x₀) / h) ^ q`. -/
noncomputable def basis1D (x₀ h : ℝ) (q : ℕ) (x : ℝ) : ℝ :=
  ((x - x₀) / h) ^ q

/-- Definitional formula for `basis1D`. -/
theorem basis1D_def (x₀ h : ℝ) (q : ℕ) (x : ℝ) :
    basis1D x₀ h q x = ((x - x₀) / h) ^ q := rfl

/-- The degree-`0` basis function is identically `1`. -/
@[simp, grind =]
theorem basis1D_zero (x₀ h x : ℝ) : basis1D x₀ h 0 x = 1 :=
  pow_zero _

/-- Value of `basis1D x₀ h q` at the center `x₀`: `1` for `q = 0` and `0` for `q ≠ 0`. -/
theorem basis1D_self (x₀ h : ℝ) (q : ℕ) :
    basis1D x₀ h q x₀ = if q = 0 then 1 else 0 := by
  rw [basis1D_def, sub_self, zero_div]
  cases q with
  | zero => simp
  | succ n => simp

/-- On the rescaled interval `|x - x₀| ≤ h` (`0 < h`), every `basis1D x₀ h q` is bounded by `1`. -/
theorem abs_basis1D_le_one {x₀ h : ℝ} (hh : 0 < h) (q : ℕ) {x : ℝ} (hx : |x - x₀| ≤ h) :
    |basis1D x₀ h q x| ≤ 1 := by
  rw [basis1D_def, abs_pow, abs_div, abs_of_pos hh]
  exact pow_le_one₀ (div_nonneg (abs_nonneg _) hh.le) ((div_le_one hh).mpr hx)

/-- Boundedness of `basis1D` throughout a 1D convex-hull vicinity. -/
theorem abs_basis1D_le_one_of_mem_vicinity {V : Finset (EuclideanSpace ℝ (Fin 1))}
    {x₀ x : EuclideanSpace ℝ (Fin 1)} {h : ℝ} (hh : 0 < h)
    (hV : ∀ y ∈ V, |y 0 - x₀ 0| ≤ h) (q : ℕ) (hx : x ∈ vicinity V) :
    |basis1D (x₀ 0) h q (x 0)| ≤ 1 :=
  abs_basis1D_le_one hh q (abs_sub_le_of_mem_vicinity hV hx)

/-- Every one-dimensional centered rescaled monomial basis function is `C^∞`. -/
theorem contDiff_basis1D (x₀ h : ℝ) (q : ℕ) : ContDiff ℝ ⊤ (basis1D x₀ h q) := by
  have hlin : ContDiff ℝ ⊤ (fun x : ℝ ↦ (x - x₀) / h) :=
    (contDiff_id.sub contDiff_const).div_const h
  exact hlin.pow q

/-- Exact first derivative of `basis1D x₀ h q`. -/
theorem deriv_basis1D (x₀ h : ℝ) (q : ℕ) (x : ℝ) :
    deriv (basis1D x₀ h q) x = ((q : ℝ) / h) * basis1D x₀ h (q - 1) x := by
  have hd : HasDerivAt (basis1D x₀ h q)
      ((q : ℝ) * ((x - x₀) / h) ^ (q - 1) * (1 / h)) x :=
    (((hasDerivAt_id x).sub_const x₀).div_const h).fun_pow q
  rw [hd.deriv, basis1D_def]
  ring

/-- Exact second derivative of `basis1D x₀ h q`. -/
theorem deriv2_basis1D (x₀ h : ℝ) (q : ℕ) (x : ℝ) :
    deriv (deriv (basis1D x₀ h q)) x =
      ((q : ℝ) * ((q - 1 : ℕ) : ℝ) / h ^ 2) * basis1D x₀ h (q - 2) x := by
  have hd : deriv (basis1D x₀ h q) = fun y ↦ ((q : ℝ) / h) * basis1D x₀ h (q - 1) y :=
    funext (deriv_basis1D x₀ h q)
  have hdiff : DifferentiableAt ℝ (basis1D x₀ h (q - 1)) x :=
    (contDiff_basis1D x₀ h (q - 1)).differentiable (by decide : (⊤ : WithTop ℕ∞) ≠ 0) x
  rw [hd, deriv_const_mul _ hdiff, deriv_basis1D, Nat.sub_sub]
  ring

/-- For nonzero rescaling radius `h ≠ 0`, the functions `basis1D x₀ h q` (`q ≤ P`) are linearly
independent over `ℝ`. -/
theorem linearIndependent_basis1D (P : ℕ) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    LinearIndependent ℝ (fun q : Fin (P + 1) ↦ basis1D x₀ h q.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  let p : Polynomial ℝ := ∑ r : Fin (P + 1), Polynomial.monomial r.1 (c r)
  have hpeval : ∀ y : ℝ, p.eval y = 0 := by
    intro y
    have hsum := congrFun hc (x₀ + h * y)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, basis1D_def,
      add_sub_cancel_left, mul_div_cancel_left₀ _ hh] at hsum
    have hev : p.eval y = ∑ r : Fin (P + 1), c r * y ^ r.1 := by
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Polynomial.eval_monomial]
    exact hev.trans hsum
  have hpzero : p = 0 := Polynomial.funext fun y ↦ by simp [hpeval y]
  have hcoeff : p.coeff q.1 = 0 := hpzero ▸ rfl
  rw [← Polynomial.lcoeff_apply, map_sum] at hcoeff
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
    Fin.val_inj] at hcoeff
  simpa using hcoeff

/-- Explicit Taylor-rescaled expansion of any univariate polynomial of degree `≤ P` in terms of
`basis1D x₀ h q` (`q ≤ P`) when `h ≠ 0`. -/
theorem poly_eval_eq_sum_basis1D {P : ℕ} {p : Polynomial ℝ} (hp : p.natDegree ≤ P)
    (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    p.eval x = ∑ q : Fin (P + 1),
      (h ^ q.1 * (Polynomial.derivative^[q.1] p).eval x₀ / (q.1.factorial : ℝ)) *
        basis1D x₀ h q.1 x := by
  have hdeg : (Polynomial.taylor x₀ p).natDegree < P + 1 := by
    rw [Polynomial.natDegree_taylor]
    exact Nat.lt_succ_of_le hp
  have htay := (Polynomial.taylor x₀ p).eval_eq_sum_range' hdeg (x - x₀)
  rw [Polynomial.taylor_eval_sub, ← Fin.sum_univ_eq_sum_range] at htay
  rw [htay]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Polynomial.taylor_coeff]
  have hfac : ((q.1.factorial : ℝ)) * (Polynomial.hasseDeriv q.1 p).eval x₀ =
      (Polynomial.derivative^[q.1] p).eval x₀ := by
    have hsmul := congrArg (Polynomial.eval x₀)
      (congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) q.1) p)
    simpa [smul_eq_mul] using hsmul
  have hfac_ne : (q.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q.1)
  have hhasse : (Polynomial.hasseDeriv q.1 p).eval x₀ =
      (Polynomial.derivative^[q.1] p).eval x₀ / (q.1.factorial : ℝ) :=
    eq_div_of_mul_eq hfac_ne (by rw [mul_comm]; exact hfac)
  have hpow : (x - x₀) ^ q.1 = h ^ q.1 * basis1D x₀ h q.1 x := by
    rw [basis1D_def, ← mul_pow, mul_div_cancel₀ _ hh]
  rw [hhasse, hpow]
  ring

/-- Polynomial reproduction in 1D: every `p : Polynomial ℝ` with `p.natDegree ≤ P` is a linear
combination of `basis1D x₀ h q` (`q ≤ P`) when `h ≠ 0`. -/
theorem exists_coeffs_eq_poly_1D {P : ℕ} {p : Polynomial ℝ} (hp : p.natDegree ≤ P)
    (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    ∃ c : Fin (P + 1) → ℝ, ∀ x : ℝ,
      p.eval x = ∑ q : Fin (P + 1), c q * basis1D x₀ h q.1 x :=
  ⟨fun q ↦ h ^ q.1 * (Polynomial.derivative^[q.1] p).eval x₀ / (q.1.factorial : ℝ),
    fun x ↦ poly_eval_eq_sum_basis1D hp x₀ hh x⟩

end OneDimensional

/-! ### 3. Two-Dimensional Centered Rescaled Tensor-Product Polynomial Basis -/

section TwoDimensional

/-- Multi-index set `{(p_x, p_y) | p_x + p_y ≤ P}` for planar polynomials of total degree `≤ P`. -/
def bivariateExponents (P : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (P + 1)) ×ˢ (Finset.range (P + 1))).filter (fun α ↦ α.1 + α.2 ≤ P)

/-- Definitional formula for `bivariateExponents`. -/
theorem bivariateExponents_def (P : ℕ) :
    bivariateExponents P =
      ((Finset.range (P + 1)) ×ˢ (Finset.range (P + 1))).filter (fun α ↦ α.1 + α.2 ≤ P) :=
  rfl

/-- Membership characterization for `bivariateExponents P`:
`α ∈ bivariateExponents P ↔ α.1 + α.2 ≤ P`. -/
@[simp, grind =]
theorem mem_bivariateExponents {P : ℕ} {α : ℕ × ℕ} :
    α ∈ bivariateExponents P ↔ α.1 + α.2 ≤ P := by
  simp only [bivariateExponents, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- Twice the cardinality of `bivariateExponents P` equals `(P + 1) * (P + 2)`. -/
theorem two_mul_card_bivariateExponents (P : ℕ) :
    2 * (bivariateExponents P).card = (P + 1) * (P + 2) := by
  induction P with
  | zero =>
    have h0 : bivariateExponents 0 = {(0, 0)} := by
      ext ⟨a, b⟩
      simp only [mem_bivariateExponents, Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [h0, Finset.card_singleton]
  | succ P ih =>
    let diag : Finset (ℕ × ℕ) := (Finset.range (P + 2)).image (fun i ↦ (i, P + 1 - i))
    have hunion : bivariateExponents (P + 1) = bivariateExponents P ∪ diag := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, mem_bivariateExponents, diag, Finset.mem_image,
        Finset.mem_range, Prod.mk.injEq]
      constructor
      · intro h
        by_cases hle : a + b ≤ P
        · exact Or.inl hle
        · exact Or.inr ⟨a, by omega, rfl, by omega⟩
      · rintro (h | ⟨i, hi, rfl, rfl⟩) <;> omega
    have hdisj : Disjoint (bivariateExponents P) diag := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [mem_bivariateExponents] at h1
      simp only [diag, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h2
      obtain ⟨i, hi, rfl, rfl⟩ := h2
      omega
    have hdiag_card : diag.card = P + 2 := by
      rw [Finset.card_image_of_injective _ (fun i j h ↦ (Prod.ext_iff.mp h).1),
        Finset.card_range]
    rw [hunion, Finset.card_union_of_disjoint hdisj, hdiag_card, mul_add, ih]
    ring

/-- Exact cardinality `Q = (P + 1) * (P + 2) / 2` of the planar degree-`≤ P` exponent set. -/
theorem card_bivariateExponents (P : ℕ) :
    (bivariateExponents P).card = (P + 1) * (P + 2) / 2 := by
  rw [← two_mul_card_bivariateExponents P, Nat.mul_div_cancel_left _ (by decide)]

/-- Bridge to `Module.polyFunSubmodule`: the dimension of planar polynomial functions of total
degree `≤ P` equals `(bivariateExponents P).card`. -/
theorem finrank_polyFunSubmodule_two_eq_card_bivariateExponents (P : ℕ) :
    Module.finrank ℝ (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) P) =
      (bivariateExponents P).card := by
  have hch : (P + 2).choose P = (P + 2).choose 2 := by
    conv_lhs => arg 2; rw [show P = (P + 2) - 2 from by omega]
    rw [Nat.choose_symm (by omega : 2 ≤ P + 2)]
  rw [Module.finrank_polyFunSubmodule, finrank_euclideanSpace_fin, add_comm 2 P, hch,
    Nat.choose_two_right, show P + 2 - 1 = P + 1 from by omega, mul_comm,
    card_bivariateExponents]

/-- Two-dimensional centered rescaled tensor-product monomial basis function around `x₀` with
coordinatewise rescaling radii `hx`, `hy`. -/
noncomputable def basis2D (x₀ : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) (α : ℕ × ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((x 0 - x₀ 0) / hx) ^ α.1 * ((x 1 - x₀ 1) / hy) ^ α.2

/-- Definitional formula for `basis2D`. -/
theorem basis2D_def (x₀ : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) (α : ℕ × ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    basis2D x₀ hx hy α x = ((x 0 - x₀ 0) / hx) ^ α.1 * ((x 1 - x₀ 1) / hy) ^ α.2 := rfl

/-- Tensor-product factorization of `basis2D` into two 1D centered rescaled basis functions. -/
theorem basis2D_eq_mul_basis1D (x₀ : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) (α : ℕ × ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    basis2D x₀ hx hy α x = basis1D (x₀ 0) hx α.1 (x 0) * basis1D (x₀ 1) hy α.2 (x 1) := rfl

/-- The multi-index `(0, 0)` basis function is identically `1`. -/
@[simp, grind =]
theorem basis2D_zero (x₀ : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    basis2D x₀ hx hy 0 x = 1 := by
  simp [basis2D_eq_mul_basis1D]

/-- Value of `basis2D x₀ hx hy α` at the center `x₀`: `1` for `α = 0` and `0` otherwise. -/
theorem basis2D_self (x₀ : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) (α : ℕ × ℕ) :
    basis2D x₀ hx hy α x₀ = if α = 0 then 1 else 0 := by
  rw [basis2D_eq_mul_basis1D, basis1D_self, basis1D_self]
  rcases α with ⟨a, b⟩
  cases a <;> cases b <;> simp

/-- On the rescaled rectangle `|x 0 - x₀ 0| ≤ hx`, `|x 1 - x₀ 1| ≤ hy` (`0 < hx, 0 < hy`),
every `basis2D x₀ hx hy α` is bounded in absolute value by `1`. -/
theorem abs_basis2D_le_one {x₀ : EuclideanSpace ℝ (Fin 2)} {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (α : ℕ × ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : |x 0 - x₀ 0| ≤ hx) (hx1 : |x 1 - x₀ 1| ≤ hy) :
    |basis2D x₀ hx hy α x| ≤ 1 := by
  rw [basis2D_eq_mul_basis1D, abs_mul]
  exact (mul_le_mul (abs_basis1D_le_one hhx α.1 hx0) (abs_basis1D_le_one hhy α.2 hx1)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Boundedness of `basis2D` throughout a 2D convex-hull vicinity. -/
theorem abs_basis2D_le_one_of_mem_vicinity {V : Finset (EuclideanSpace ℝ (Fin 2))}
    {x₀ x : EuclideanSpace ℝ (Fin 2)} {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    (hVx : ∀ y ∈ V, |y 0 - x₀ 0| ≤ hx) (hVy : ∀ y ∈ V, |y 1 - x₀ 1| ≤ hy)
    (α : ℕ × ℕ) (hxV : x ∈ vicinity V) :
    |basis2D x₀ hx hy α x| ≤ 1 :=
  abs_basis2D_le_one hhx hhy α
    (abs_sub_le_of_mem_vicinity hVx hxV) (abs_sub_le_of_mem_vicinity hVy hxV)

private noncomputable def coordProj2D (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single i (1 : ℝ))

private lemma coordProj2D_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordProj2D i x = x i := by
  simp [coordProj2D, ← EuclideanSpace.basisFun_apply]

/-- Every two-dimensional centered rescaled basis function is `C^∞`. -/
theorem contDiff_basis2D (x₀ : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) (α : ℕ × ℕ) :
    ContDiff ℝ ⊤ (basis2D x₀ hx hy α) := by
  have hfun0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ basis1D (x₀ 0) hx α.1 (x 0)) =
      basis1D (x₀ 0) hx α.1 ∘ coordProj2D 0 :=
    funext fun x ↦ by rw [Function.comp_apply, coordProj2D_apply]
  have hfun1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ basis1D (x₀ 1) hy α.2 (x 1)) =
      basis1D (x₀ 1) hy α.2 ∘ coordProj2D 1 :=
    funext fun x ↦ by rw [Function.comp_apply, coordProj2D_apply]
  have h0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ basis1D (x₀ 0) hx α.1 (x 0)) := by
    rw [hfun0]
    exact (contDiff_basis1D (x₀ 0) hx α.1).comp (coordProj2D 0).contDiff
  have h1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ basis1D (x₀ 1) hy α.2 (x 1)) := by
    rw [hfun1]
    exact (contDiff_basis1D (x₀ 1) hy α.2).comp (coordProj2D 1).contDiff
  exact h0.mul h1

private lemma hasFDerivAt_basis2D (x₀ : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) (α : ℕ × ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (basis2D x₀ hx hy α)
      ((basis1D (x₀ 0) hx α.1 (x 0) * deriv (basis1D (x₀ 1) hy α.2) (x 1)) • coordProj2D 1 +
       (basis1D (x₀ 1) hy α.2 (x 1) * deriv (basis1D (x₀ 0) hx α.1) (x 0)) • coordProj2D 0) x := by
  have htop : (⊤ : WithTop ℕ∞) ≠ 0 := by decide
  have hfun0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ basis1D (x₀ 0) hx α.1 (y 0)) =
      basis1D (x₀ 0) hx α.1 ∘ coordProj2D 0 :=
    funext fun y ↦ by rw [Function.comp_apply, coordProj2D_apply]
  have hfun1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ basis1D (x₀ 1) hy α.2 (y 1)) =
      basis1D (x₀ 1) hy α.2 ∘ coordProj2D 1 :=
    funext fun y ↦ by rw [Function.comp_apply, coordProj2D_apply]
  have hf0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ basis1D (x₀ 0) hx α.1 (y 0))
      (deriv (basis1D (x₀ 0) hx α.1) (x 0) • coordProj2D 0) x := by
    rw [hfun0]
    have hcomp := ((contDiff_basis1D (x₀ 0) hx α.1).differentiable
      htop (coordProj2D 0 x)).hasDerivAt.comp_hasFDerivAt x (coordProj2D 0).hasFDerivAt
    simpa [coordProj2D_apply] using hcomp
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ basis1D (x₀ 1) hy α.2 (y 1))
      (deriv (basis1D (x₀ 1) hy α.2) (x 1) • coordProj2D 1) x := by
    rw [hfun1]
    have hcomp := ((contDiff_basis1D (x₀ 1) hy α.2).differentiable
      htop (coordProj2D 1 x)).hasDerivAt.comp_hasFDerivAt x (coordProj2D 1).hasFDerivAt
    simpa [coordProj2D_apply] using hcomp
  have hmul := hf0.fun_mul hf1
  have hbasis : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      basis1D (x₀ 0) hx α.1 (y 0) * basis1D (x₀ 1) hy α.2 (y 1)) = basis2D x₀ hx hy α :=
    funext fun y ↦ (basis2D_eq_mul_basis1D x₀ hx hy α y).symm
  rw [hbasis] at hmul
  convert hmul using 1
  ext v
  simp [smul_smul]

/-- Exact directional derivative of `basis2D x₀ hx hy α` along the first coordinate direction. -/
theorem fderiv_basis2D_single_zero (x₀ : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) (α : ℕ × ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (basis2D x₀ hx hy α) x (EuclideanSpace.single 0 1) =
      ((α.1 : ℝ) / hx) * basis2D x₀ hx hy (α.1 - 1, α.2) x := by
  rw [(hasFDerivAt_basis2D x₀ hx hy α x).fderiv]
  simp only [add_apply, smul_apply, coordProj2D_apply, PiLp.single_apply, Fin.isValue,
    one_ne_zero, ↓reduceIte, smul_eq_mul, deriv_basis1D, basis2D_eq_mul_basis1D]
  ring

/-- Exact directional derivative of `basis2D x₀ hx hy α` along the second coordinate direction. -/
theorem fderiv_basis2D_single_one (x₀ : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) (α : ℕ × ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (basis2D x₀ hx hy α) x (EuclideanSpace.single 1 1) =
      ((α.2 : ℝ) / hy) * basis2D x₀ hx hy (α.1, α.2 - 1) x := by
  rw [(hasFDerivAt_basis2D x₀ hx hy α x).fderiv]
  simp only [add_apply, smul_apply, coordProj2D_apply, PiLp.single_apply, Fin.isValue,
    zero_ne_one, ↓reduceIte, smul_eq_mul, deriv_basis1D, basis2D_eq_mul_basis1D]
  ring

/-- Exact gradient of `basis2D x₀ hx hy α` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem gradient_basis2D (x₀ : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) (α : ℕ × ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (basis2D x₀ hx hy α) x =
      (((α.1 : ℝ) / hx) * basis2D x₀ hx hy (α.1 - 1, α.2) x) •
          EuclideanSpace.single 0 (1 : ℝ) +
        (((α.2 : ℝ) / hy) * basis2D x₀ hx hy (α.1, α.2 - 1) x) •
          EuclideanSpace.single 1 (1 : ℝ) := by
  ext i
  let g : EuclideanSpace ℝ (Fin 2) := gradient (basis2D x₀ hx hy α) x
  have hi : g i = fderiv ℝ (basis2D x₀ hx hy α) x (EuclideanSpace.single i (1 : ℝ)) := by
    rw [← EuclideanSpace.basisFun_inner (Fin 2) ℝ g i, real_inner_comm,
      ← InnerProductSpace.toDual_apply_apply, toDual_gradient, EuclideanSpace.basisFun_apply]
  change g i = _
  rw [hi]
  fin_cases i
  · simp [fderiv_basis2D_single_zero]
  · simp [fderiv_basis2D_single_one]

private lemma iteratedFDeriv_two_apply_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ⊤ f) (x v : E) :
    iteratedFDeriv ℝ 2 f x ![v, v] = fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v := by
  rw [iteratedFDeriv_two_apply]
  have htop : (⊤ : WithTop ℕ∞) ≠ 0 := by decide
  have hf1 : ContDiff ℝ ⊤ (fderiv ℝ f) := hf.fderiv_right le_rfl
  have hcomp : HasFDerivAt (fun y ↦ ContinuousLinearMap.apply ℝ ℝ v (fderiv ℝ f y))
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
      (hf1.differentiable htop x).hasFDerivAt
  have hfd := hcomp.fderiv
  exact (DFunLike.congr_fun hfd v).symm

/-- Exact Laplacian `Δ φ = ∂₀² φ + ∂₁² φ` of `basis2D x₀ hx hy α` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem laplacian_basis2D (x₀ : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ) (α : ℕ × ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (basis2D x₀ hx hy α) x =
      ((α.1 : ℝ) * ((α.1 - 1 : ℕ) : ℝ) / hx ^ 2) * basis2D x₀ hx hy (α.1 - 2, α.2) x +
      ((α.2 : ℝ) * ((α.2 - 1 : ℕ) : ℝ) / hy ^ 2) * basis2D x₀ hx hy (α.1, α.2 - 2) x := by
  have htop : (⊤ : WithTop ℕ∞) ≠ 0 := by decide
  have hlap := congrFun
    (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (basis2D x₀ hx hy α) (EuclideanSpace.basisFun (Fin 2) ℝ)) x
  rw [hlap, Fin.sum_univ_two]
  simp only [EuclideanSpace.basisFun_apply, Fin.isValue]
  rw [iteratedFDeriv_two_apply_diag (contDiff_basis2D x₀ hx hy α),
    iteratedFDeriv_two_apply_diag (contDiff_basis2D x₀ hx hy α)]
  have hd0 : (fun y ↦ fderiv ℝ (basis2D x₀ hx hy α) y (EuclideanSpace.single 0 1)) =
      fun y ↦ ((α.1 : ℝ) / hx) * basis2D x₀ hx hy (α.1 - 1, α.2) y :=
    funext (fderiv_basis2D_single_zero x₀ hx hy α)
  have hd1 : (fun y ↦ fderiv ℝ (basis2D x₀ hx hy α) y (EuclideanSpace.single 1 1)) =
      fun y ↦ ((α.2 : ℝ) / hy) * basis2D x₀ hx hy (α.1, α.2 - 1) y :=
    funext (fderiv_basis2D_single_one x₀ hx hy α)
  rw [hd0, hd1,
    fderiv_const_mul ((contDiff_basis2D x₀ hx hy (α.1 - 1, α.2)).differentiable htop x),
    fderiv_const_mul ((contDiff_basis2D x₀ hx hy (α.1, α.2 - 1)).differentiable htop x)]
  simp only [smul_apply, smul_eq_mul, fderiv_basis2D_single_zero, fderiv_basis2D_single_one,
    Nat.sub_sub]
  ring

private noncomputable def expToFinsupp (α : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 α.1 + Finsupp.single 1 α.2

private lemma expToFinsupp_apply_zero (α : ℕ × ℕ) : expToFinsupp α 0 = α.1 := by
  simp [expToFinsupp]

private lemma expToFinsupp_apply_one (α : ℕ × ℕ) : expToFinsupp α 1 = α.2 := by
  simp [expToFinsupp]

private lemma expToFinsupp_injective : Function.Injective expToFinsupp := by
  intro α β h
  ext
  · simpa [expToFinsupp] using DFunLike.congr_fun h 0
  · simpa [expToFinsupp] using DFunLike.congr_fun h 1

private lemma expToFinsupp_pair (s : Fin 2 →₀ ℕ) : expToFinsupp (s 0, s 1) = s := by
  ext i
  fin_cases i <;> simp [expToFinsupp]

private lemma eval_monomial_expToFinsupp (y : Fin 2 → ℝ) (α : ℕ × ℕ) (r : ℝ) :
    MvPolynomial.eval y (MvPolynomial.monomial (expToFinsupp α) r) =
      r * y 0 ^ α.1 * y 1 ^ α.2 := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_two, expToFinsupp_apply_zero, expToFinsupp_apply_one, mul_assoc]

/-- For nonzero rescaling radii `hx ≠ 0` and `hy ≠ 0`, the planar basis functions
`basis2D x₀ hx hy α` (`α ∈ bivariateExponents P`) are linearly independent over `ℝ`. -/
theorem linearIndependent_basis2D (P : ℕ) (x₀ : EuclideanSpace ℝ (Fin 2))
    {hx hy : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0) :
    LinearIndependent ℝ (fun α : bivariateExponents P ↦ basis2D x₀ hx hy α.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc α
  let p : MvPolynomial (Fin 2) ℝ :=
    ∑ β : bivariateExponents P, MvPolynomial.monomial (expToFinsupp β.1) (c β)
  have hpeval : ∀ y : Fin 2 → ℝ, MvPolynomial.eval y p = 0 := by
    intro y
    let x : EuclideanSpace ℝ (Fin 2) := !₂[x₀ 0 + hx * y 0, x₀ 1 + hy * y 1]
    have hx0 : (x 0 - x₀ 0) / hx = y 0 := by
      simp [x, mul_div_cancel_left₀ _ hhx]
    have hx1 : (x 1 - x₀ 1) / hy = y 1 := by
      simp [x, mul_div_cancel_left₀ _ hhy]
    have hsum := congrFun hc x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, basis2D_def,
      hx0, hx1] at hsum
    simpa [p, map_sum, eval_monomial_expToFinsupp, mul_assoc] using hsum
  have hpzero : p = 0 := MvPolynomial.funext fun y ↦ by simp [hpeval y]
  have hcoeff : p.coeff (expToFinsupp α.1) = 0 := hpzero ▸ rfl
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α] at hcoeff
  · simpa using hcoeff
  · intro β _ hne
    rw [MvPolynomial.coeff_monomial,
      ite_eq_right (fun h ↦ hne (Subtype.ext (expToFinsupp_injective h)))]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ α))

/-- Planar polynomial reproduction: every bivariate polynomial `p` of total degree `≤ P` is a
linear combination of `basis2D x₀ hx hy α` (`α ∈ bivariateExponents P`) when `hx ≠ 0, hy ≠ 0`. -/
theorem exists_coeffs_eq_mvPolynomial_2D {P : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ P)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {hx hy : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0) :
    ∃ c : bivariateExponents P → ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
      MvPolynomial.eval x.ofLp p = ∑ α : bivariateExponents P, c α * basis2D x₀ hx hy α.1 x := by
  classical
  let f : Fin 2 → MvPolynomial (Fin 2) ℝ :=
    ![MvPolynomial.C (x₀ 0) + MvPolynomial.C hx * MvPolynomial.X 0,
      MvPolynomial.C (x₀ 1) + MvPolynomial.C hy * MvPolynomial.X 1]
  have hf : ∀ i : Fin 2, (f i).totalDegree ≤ 1 := by
    intro i
    fin_cases i
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
  obtain ⟨q, hq, heval⟩ : ∃ q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ P,
      ∀ x : EuclideanSpace ℝ (Fin 2),
        MvPolynomial.eval x.ofLp p =
          MvPolynomial.eval ![(x 0 - x₀ 0) / hx, (x 1 - x₀ 1) / hy] q := by
    refine ⟨MvPolynomial.aeval f p, MvPolynomial.aeval_mem_restrictTotalDegree hf hp, fun x ↦ ?_⟩
    let y : Fin 2 → ℝ := ![(x 0 - x₀ 0) / hx, (x 1 - x₀ 1) / hy]
    have hyf : (fun i : Fin 2 ↦ MvPolynomial.eval y (f i)) = x.ofLp := by
      ext i
      fin_cases i <;> simp [f, y, mul_div_cancel₀ _ hhx, mul_div_cancel₀ _ hhy]
    conv_lhs => rw [← hyf]
    simp_rw [← MvPolynomial.aeval_eq_eval]
    exact (MvPolynomial.comp_aeval_apply (f := f) (MvPolynomial.aeval y) p).symm
  refine ⟨fun α ↦ q.coeff (expToFinsupp α.1), fun x ↦ ?_⟩
  let y : Fin 2 → ℝ := ![(x 0 - x₀ 0) / hx, (x 1 - x₀ 1) / hy]
  rw [heval x, MvPolynomial.eval_eq']
  have hsub : q.support ⊆ (bivariateExponents P).image expToFinsupp := by
    intro s hs
    have hsdeg : s.degree ≤ P := by
      by_contra! hlt
      exact (MvPolynomial.mem_support_iff.mp hs)
        (MvPolynomial.coeff_eq_zero_of_mem_restrictTotalDegree hq hlt)
    have hsum : s 0 + s 1 ≤ P := by
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hsdeg
    exact Finset.mem_image.mpr ⟨(s 0, s 1), mem_bivariateExponents.mpr hsum, expToFinsupp_pair s⟩
  have hsum_img : ∑ s ∈ (bivariateExponents P).image expToFinsupp,
      q.coeff s * ∏ i : Fin 2, y i ^ s i =
      ∑ s ∈ q.support, q.coeff s * ∏ i : Fin 2, y i ^ s i := by
    symm
    refine Finset.sum_subset hsub fun s _ hs ↦ ?_
    rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul]
  rw [← hsum_img,
    Finset.sum_image (f := fun s ↦ q.coeff s * ∏ i : Fin 2, y i ^ s i)
      (fun α _ β _ h ↦ expToFinsupp_injective h),
    ← Finset.sum_coe_sort (bivariateExponents P)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Fin.prod_univ_two, expToFinsupp_apply_zero, expToFinsupp_apply_one, basis2D_def]
  simp [y]

/-- Every `basis2D x₀ hx hy α` with `α ∈ bivariateExponents P` defines a function in
`Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) P`. -/
theorem basis2D_mem_polyFunSubmodule {P : ℕ} (x₀ : EuclideanSpace ℝ (Fin 2)) (hx hy : ℝ)
    {α : ℕ × ℕ} (hα : α ∈ bivariateExponents P) :
    basis2D x₀ hx hy α ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) P := by
  rw [Module.mem_polyFunSubmodule_euclidean_iff]
  let p : MvPolynomial (Fin 2) ℝ :=
    ((MvPolynomial.X 0 - MvPolynomial.C (x₀ 0)) * MvPolynomial.C hx⁻¹) ^ α.1 *
      ((MvPolynomial.X 1 - MvPolynomial.C (x₀ 1)) * MvPolynomial.C hy⁻¹) ^ α.2
  have hdeg0 : ((MvPolynomial.X 0 - MvPolynomial.C (x₀ 0)) *
      MvPolynomial.C hx⁻¹ : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hsub : (MvPolynomial.X 0 - MvPolynomial.C (x₀ 0) :
        MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (MvPolynomial.totalDegree_X 0).le (by simp))
    simpa using add_le_add hsub (by simp : (MvPolynomial.C hx⁻¹ :
      MvPolynomial (Fin 2) ℝ).totalDegree ≤ 0)
  have hdeg1 : ((MvPolynomial.X 1 - MvPolynomial.C (x₀ 1)) *
      MvPolynomial.C hy⁻¹ : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hsub : (MvPolynomial.X 1 - MvPolynomial.C (x₀ 1) :
        MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (MvPolynomial.totalDegree_X 1).le (by simp))
    simpa using add_le_add hsub (by simp : (MvPolynomial.C hy⁻¹ :
      MvPolynomial (Fin 2) ℝ).totalDegree ≤ 0)
  have hpdeg : p.totalDegree ≤ P := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hp0 := (MvPolynomial.totalDegree_pow _ α.1).trans
      (by simpa using Nat.mul_le_mul_left α.1 hdeg0)
    have hp1 := (MvPolynomial.totalDegree_pow _ α.2).trans
      (by simpa using Nat.mul_le_mul_left α.2 hdeg1)
    exact (add_le_add hp0 hp1).trans (mem_bivariateExponents.mp hα)
  refine ⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin 2) P p).mpr hpdeg, fun x ↦ ?_⟩
  simp [p, basis2D_def, div_eq_mul_inv]

/-- For `hx ≠ 0` and `hy ≠ 0`, the centered rescaled basis functions `basis2D x₀ hx hy α`
(`α ∈ bivariateExponents P`) span `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) P`. -/
theorem span_basis2D_eq_polyFunSubmodule (P : ℕ) (x₀ : EuclideanSpace ℝ (Fin 2))
    {hx hy : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0) :
    Submodule.span ℝ (Set.range fun α : bivariateExponents P ↦ basis2D x₀ hx hy α.1) =
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) P := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    exact basis2D_mem_polyFunSubmodule x₀ hx hy α.2
  · intro f hf
    obtain ⟨p, hp, hfp⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hf
    obtain ⟨c, hpc⟩ := exists_coeffs_eq_mvPolynomial_2D hp x₀ hhx hhy
    have hfeq : f = ∑ α : bivariateExponents P, c α • basis2D x₀ hx hy α.1 := by
      ext x
      rw [hfp x, hpc x]
      simp [smul_eq_mul]
    rw [hfeq]
    exact Submodule.sum_mem _ fun α _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)

end TwoDimensional

end Papers.arxiv_2406_13872

end
