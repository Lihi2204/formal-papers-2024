module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "An explicit formula for
   zonal polynomials", arXiv:2410.13558, https://arxiv.org/abs/2410.13558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13558/README.md.
-/

public import PaperLib.Algebra.Polynomial.DividedDifference
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Instances.Matrix
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Vandermonde Limits, Divided Differences, and the Weyl Dimension Formula

This module formalizes the determinantal limit calculus for Vandermonde and alternant matrices
as their arguments coalesce. Using Newton interpolation and repeated applications of Rolle's
theorem, we establish the Cauchy mean value theorem for divided differences, deduce the Wronskian
limit of ratios of function determinants by Vandermonde difference products, and evaluate the
resulting Weyl dimension / Schur multiplicity ratio for alternant determinants.

## Main declarations

- `Papers.arxiv_2410_13558.vandermondeDiff`: ordered Vandermonde difference product
  `D(x₁, …, xₙ) = ∏_{i < j} (x i - x j)`.
- `Papers.arxiv_2410_13558.vandermondeDiff_eq_neg_one_pow_mul_det_vandermonde` and
  `Papers.arxiv_2410_13558.vandermondeDiff_eq_lagrange_vandermondeProd`: sign relations
  connecting `vandermondeDiff` to `Matrix.det (Matrix.vandermonde x)` and
  `Lagrange.vandermondeProd x`.
- `Papers.arxiv_2410_13558.vandermondeDiff_ne_zero_iff`: nonvanishing of `vandermondeDiff` over
  an integral domain if and only if the tuple of nodes is injective.
- `Papers.arxiv_2410_13558.divDiff` and
  `Papers.arxiv_2410_13558.divDiff_eq_lagrange_dividedDiff`: recursive Newton divided difference
  along a list of real nodes and its bridge to `Lagrange.dividedDiff`.
- `Papers.arxiv_2410_13558.det_eq_vandermonde_det_mul_det_divDiff`: factorization of
  `det (hⱼ(xᵢ))` into `det (Matrix.vandermonde x)` times a determinant of divided differences.
- `Papers.arxiv_2410_13558.exists_divDiff_eq_iteratedDeriv_div_factorial`: Cauchy mean value
  theorem expressing a `k`-th divided difference as `iteratedDeriv k h ξ / k!`.
- `Papers.arxiv_2410_13558.tendsto_divDiff_of_contDiffAt` and
  `Papers.arxiv_2410_13558.tendsto_divDiff_of_analyticAt`: convergence of divided differences to
  normalized derivatives at coalescing nodes.
- `Papers.arxiv_2410_13558.tendsto_det_div_vandermondeDiff_of_contDiffAt` and
  `Papers.arxiv_2410_13558.tendsto_det_div_vandermondeDiff`: Wronskian limit of
  `det (hⱼ(yᵢ)) / D(y₁, …, yₙ)` as `y → (x, …, x)` along injective tuples.
- `Papers.arxiv_2410_13558.alternantDet`, `Papers.arxiv_2410_13558.weylDim`,
  `Papers.arxiv_2410_13558.weylDim_eq_tauCeti_weylDimension`,
  `Papers.arxiv_2410_13558.tendsto_alternantDet_div_vandermondeDiff`, and
  `Papers.arxiv_2410_13558.tendsto_alternantDet_div_vandermondeDiff_at`: alternant determinant
  `M_{f₁, …, fₙ}(x₁, …, xₙ)`, rational ratio `N(f₁, …, fₙ)`, its bridge to `TauCeti.weylDimension`,
  its limit at `(1, …, 1)`, and its general coalescence limit `x ^ (∑ i, f i) * N(f₁, …, fₙ)` at
  `(x, …, x)`.
- `Papers.arxiv_2410_13558.erratum_line232_alternant_limit_at_two`: counterexample at `n = 2`,
  `f = ![1, 0]`, `x = 2` showing the coalescence limit equals `4` rather than `N(1, 0) = 2`.

## Source correspondence

Formalizes Section 2 ("Characters of symmetric groups", lines 189–237) of
`inventiones.tex` (`arXiv:2410.13558`):
- Definition of `D(x₁, …, xₙ)` (line 191) → `vandermondeDiff`.
- Theorem 2.1 (lines 192–215) → `tendsto_det_div_vandermondeDiff`.
- Alternant determinant `M_{f₁, …, fₙ}` and base identity `M_{0, …, 0} = D` (lines 217–230) →
  `alternantDet` and `alternantDet_zero_eq_vandermondeDiff`.
- Ratio `N(f₁, …, fₙ)` and Eq. (2.2) (lines 231–237) → `weylDim`, `weylDim_zero`,
  `tendsto_alternantDet_div_vandermondeDiff`, and `tendsto_alternantDet_div_vandermondeDiff_at`.

## Formalization notes

- In `inventiones.tex` Section 2 (lines 232–236), the paper sets
  `N(f₁, …, fₙ) = lim_{xᵢ → x} M_{f₁, …, fₙ}(x₁, …, xₙ) / D(x₁, …, xₙ)` at an arbitrary
  coalescence point `x` and equates it to `D(f₁ + n - 1, …, fₙ) / D(n - 1, …, 0)`. Because
  `M_{f₁, …, fₙ}` is homogeneous of degree `(∑ i, fᵢ) + n(n - 1)/2` while `D` is homogeneous of
  degree `n(n - 1)/2`, the coalescence limit at general `x : ℝ` carries the factor
  `x ^ (∑ i, fᵢ)` (`tendsto_alternantDet_div_vandermondeDiff_at`), specializing to `weylDim n f`
  at `x = 1` (`tendsto_alternantDet_div_vandermondeDiff`). At `n = 2`, `f = (1, 0)`, `x = 2`, the
  limit equals `4 ≠ 2 = N(1, 0)` (`erratum_line232_alternant_limit_at_two`).
-/

public section

namespace Papers.arxiv_2410_13558

open Filter Finset Matrix Polynomial
open scoped Topology

/-! ### Ordered Vandermonde difference product -/

/-- The ordered Vandermonde difference product
`D(x₁, …, xₙ) = ∏_{i : Fin n} ∏_{j ∈ Finset.Ioi i} (x i - x j)`. -/
def vandermondeDiff {R : Type*} [CommRing R] (n : ℕ) (x : Fin n → R) : R :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j)

@[simp]
theorem vandermondeDiff_zero {R : Type*} [CommRing R] (x : Fin 0 → R) :
    vandermondeDiff 0 x = 1 := by
  simp [vandermondeDiff]

@[simp]
theorem vandermondeDiff_one {R : Type*} [CommRing R] (x : Fin 1 → R) :
    vandermondeDiff 1 x = 1 := by
  simp [vandermondeDiff]

/-- Splitting the first factor `i = 0` out of `vandermondeDiff (n + 1) x`. -/
theorem vandermondeDiff_succ {R : Type*} [CommRing R] (n : ℕ) (x : Fin (n + 1) → R) :
    vandermondeDiff (n + 1) x =
      (∏ j : Fin n, (x 0 - x j.succ)) * vandermondeDiff n (Fin.tail x) := by
  simp only [vandermondeDiff, Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Finset.prod_map,
    Fin.coe_succEmb, Fin.prod_Ioi_succ]
  rfl

/-- Relationship between `vandermondeDiff n x` and `(Matrix.vandermonde x).det`:
`D(x₁, …, xₙ) = (-1) ^ (n * (n - 1) / 2) * det (Matrix.vandermonde x)`. -/
theorem vandermondeDiff_eq_neg_one_pow_mul_det_vandermonde
    {R : Type*} [CommRing R] (n : ℕ) (x : Fin n → R) :
    vandermondeDiff n x = (-1 : R) ^ (n * (n - 1) / 2) * (Matrix.vandermonde x).det := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hvd_succ : (Matrix.vandermonde x).det =
        (∏ j : Fin n, (x j.succ - x 0)) * (Matrix.vandermonde (Fin.tail x)).det := by
      simp only [Matrix.det_vandermonde, Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Finset.prod_map,
        Fin.coe_succEmb, Fin.prod_Ioi_succ]
      rfl
    rw [vandermondeDiff_succ, ih, hvd_succ]
    have hneg : (∏ j : Fin n, (x 0 - x j.succ)) =
        (-1 : R) ^ n * ∏ j : Fin n, (x j.succ - x 0) := by
      have hterm : ∀ j : Fin n, x 0 - x j.succ = (-1 : R) * (x j.succ - x 0) := fun j ↦ by ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hexp : (n + 1) * n / 2 = n + n * (n - 1) / 2 := by
      cases n with
      | zero => simp
      | succ m =>
        have h1 : (m + 1 + 1) * (m + 1) = 2 * (m + 1) + (m + 1) * m := by ring
        have hsub : m + 1 - 1 = m := rfl
        rw [hsub]
        omega
    rw [hneg, Nat.add_sub_cancel, hexp, pow_add]
    ring

/-- Bridge identifying `vandermondeDiff n x` with `Lagrange.vandermondeProd x` up to the reversal
sign `(-1) ^ (n * (n - 1) / 2)`. -/
theorem vandermondeDiff_eq_lagrange_vandermondeProd
    {R : Type*} [CommRing R] (n : ℕ) (x : Fin n → R) :
    vandermondeDiff n x = (-1 : R) ^ (n * (n - 1) / 2) * Lagrange.vandermondeProd x := by
  rw [Lagrange.vandermondeProd_eq_det_vandermonde,
    vandermondeDiff_eq_neg_one_pow_mul_det_vandermonde]

/-- Over an integral domain, `vandermondeDiff n x ≠ 0` if and only if `x` is injective. -/
theorem vandermondeDiff_ne_zero_iff
    {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} {x : Fin n → R} :
    vandermondeDiff n x ≠ 0 ↔ Function.Injective x := by
  rw [vandermondeDiff_eq_neg_one_pow_mul_det_vandermonde, mul_ne_zero_iff,
    Matrix.det_vandermonde_ne_zero_iff]
  simp

/-! ### Newton divided differences and interpolation -/

/-- Recursive Newton divided difference `h[x₀, …, xₖ]` of `h : ℝ → ℝ` along a list of nodes. -/
noncomputable def divDiff (h : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | [x₀] => h x₀
  | x₀ :: x₁ :: xs => (divDiff h (x₁ :: xs) - divDiff h (x₀ :: xs)) / (x₁ - x₀)

@[simp]
theorem divDiff_nil (h : ℝ → ℝ) : divDiff h [] = 0 := by simp [divDiff]

@[simp]
theorem divDiff_singleton (h : ℝ → ℝ) (x₀ : ℝ) : divDiff h [x₀] = h x₀ := by simp [divDiff]

@[simp]
theorem divDiff_cons_cons (h : ℝ → ℝ) (x₀ x₁ : ℝ) (xs : List ℝ) :
    divDiff h (x₀ :: x₁ :: xs) =
      (divDiff h (x₁ :: xs) - divDiff h (x₀ :: xs)) / (x₁ - x₀) := by simp [divDiff]

private theorem divDiff_swap_head (h : ℝ → ℝ) (x₀ x₁ : ℝ) (xs : List ℝ) :
    divDiff h (x₀ :: x₁ :: xs) = divDiff h (x₁ :: x₀ :: xs) := by
  rw [divDiff_cons_cons, divDiff_cons_cons, ← neg_sub (divDiff h (x₁ :: xs)), ← neg_sub x₁ x₀,
    neg_div_neg_eq]

private theorem divDiff_swap_second (h : ℝ → ℝ) {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (xs : List ℝ) :
    divDiff h (a :: b :: c :: xs) = divDiff h (a :: c :: b :: xs) := by
  have hab' : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hac' : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  have hbc' : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have hcb' : b - c ≠ 0 := sub_ne_zero.mpr hbc
  simp only [divDiff_cons_cons]
  field_simp [hab', hac', hbc', hcb']
  ring

private theorem divDiff_swap_adj (h : ℝ → ℝ) :
    ∀ {xs ys : List ℝ} {a b : ℝ}, (xs ++ a :: b :: ys).Nodup →
      divDiff h (xs ++ a :: b :: ys) = divDiff h (xs ++ b :: a :: ys)
  | [], _, _, _, _ => divDiff_swap_head h _ _ _
  | [x₀], ys, a, b, hnd => by
    simp only [List.singleton_append] at hnd ⊢
    rw [List.nodup_cons] at hnd
    have hxa : x₀ ≠ a := fun heq ↦ hnd.1 (heq ▸ List.mem_cons_self ..)
    have hxb : x₀ ≠ b := fun heq ↦ hnd.1 (heq ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hab : a ≠ b := fun heq ↦ (List.nodup_cons.mp hnd.2).1 (heq ▸ List.mem_cons_self ..)
    exact divDiff_swap_second h hxa hxb hab ys
  | x₀ :: x₁ :: xs, ys, a, b, hnd => by
    have hnd1 : (x₁ :: xs ++ a :: b :: ys).Nodup := (List.nodup_cons.mp hnd).2
    have hnd0 : (x₀ :: xs ++ a :: b :: ys).Nodup := hnd.sublist (by simp)
    have h1 := divDiff_swap_adj h hnd1
    have h0 := divDiff_swap_adj h hnd0
    simp only [List.cons_append] at h1 h0 ⊢
    rw [divDiff_cons_cons, divDiff_cons_cons, h1, h0]

private theorem divDiff_append_perm (h : ℝ → ℝ) {xs ys : List ℝ} (hp : xs.Perm ys) :
    ∀ (zs : List ℝ), (zs ++ xs).Nodup → divDiff h (zs ++ xs) = divDiff h (zs ++ ys) := by
  induction hp with
  | nil => intro _ _; rfl
  | @cons x l₁ l₂ _ ih =>
    intro zs hnd
    have h1 : zs ++ x :: l₁ = (zs ++ [x]) ++ l₁ := by simp
    have h2 : zs ++ x :: l₂ = (zs ++ [x]) ++ l₂ := by simp
    rw [h1, h2]
    exact ih (zs ++ [x]) (by simpa [List.append_assoc] using hnd)
  | swap _ _ _ => intro zs hnd; exact divDiff_swap_adj h hnd
  | trans p₁ _ ih₁ ih₂ =>
    intro zs hnd
    exact (ih₁ zs hnd).trans (ih₂ zs ((List.Perm.append_left zs p₁).nodup_iff.mp hnd))

private theorem divDiff_reverse (h : ℝ → ℝ) {xs : List ℝ} (hnd : xs.Nodup) :
    divDiff h xs.reverse = divDiff h xs :=
  divDiff_append_perm h (List.reverse_perm xs) [] (List.nodup_reverse.mpr hnd)

private noncomputable def linearProd (l : List ℝ) : ℝ[X] :=
  (l.map fun y ↦ X - C y).prod

private theorem linearProd_monic : ∀ (l : List ℝ), (linearProd l).Monic
  | [] => by simp [linearProd]
  | y :: ys => by simpa [linearProd] using (monic_X_sub_C y).mul (linearProd_monic ys)

private theorem linearProd_natDegree : ∀ (l : List ℝ), (linearProd l).natDegree = l.length
  | [] => by simp [linearProd]
  | y :: ys => by
    change ((X - C y) * linearProd ys).natDegree = ys.length + 1
    rw [natDegree_mul (monic_X_sub_C y).ne_zero (linearProd_monic ys).ne_zero,
      natDegree_X_sub_C, linearProd_natDegree ys, add_comm]

/-- Recursive Newton polynomial associated to `h` and a node list `xs`. -/
private noncomputable def newtonPoly (h : ℝ → ℝ) : List ℝ → ℝ[X]
  | [] => 0
  | x₀ :: xs => C (divDiff h (x₀ :: xs)) * linearProd xs + newtonPoly h xs

private theorem newtonPoly_eval_of_mem (h : ℝ → ℝ) (x₀ : ℝ) {xs : List ℝ} {y : ℝ}
    (hy : y ∈ xs) : (newtonPoly h (x₀ :: xs)).eval y = (newtonPoly h xs).eval y := by
  have hprod : (linearProd xs).eval y = 0 := by
    rw [linearProd, Polynomial.eval_list_prod]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨X - C y, List.mem_map.mpr ⟨y, hy, rfl⟩, by simp⟩)
  simp [newtonPoly, hprod]

private theorem newtonPoly_eval_head (h : ℝ → ℝ) (x₀ : ℝ) :
    ∀ {xs : List ℝ}, (x₀ :: xs).Nodup → (newtonPoly h (x₀ :: xs)).eval x₀ = h x₀
  | [], _ => by simp [newtonPoly, linearProd]
  | x₁ :: ys, hnd => by
    have h01 : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm fun heq ↦
      (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self ..))
    have heval : (newtonPoly h (x₀ :: x₁ :: ys)).eval x₀ = (newtonPoly h (x₀ :: ys)).eval x₀ := by
      simp only [newtonPoly, divDiff_cons_cons, linearProd, eval_add, eval_mul, eval_C,
        List.map_cons, List.prod_cons, eval_sub, eval_X]
      field_simp [h01]
      ring
    rw [heval, newtonPoly_eval_head h x₀ (hnd.sublist (by simp))]

private theorem newtonPoly_eval_eq_of_mem (h : ℝ → ℝ) :
    ∀ {xs : List ℝ}, xs.Nodup → ∀ {z : ℝ}, z ∈ xs → (newtonPoly h xs).eval z = h z
  | [], _, _, hz => absurd hz List.not_mem_nil
  | x₀ :: xs, hnd, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact newtonPoly_eval_head h z hnd
    · rw [newtonPoly_eval_of_mem h x₀ hz',
        newtonPoly_eval_eq_of_mem h (List.nodup_cons.mp hnd).2 hz']

private theorem newtonPoly_natDegree_le (h : ℝ → ℝ) :
    ∀ (xs : List ℝ), (newtonPoly h xs).natDegree ≤ xs.length - 1
  | [] => by simp [newtonPoly]
  | x₀ :: xs => by
    simp only [newtonPoly, List.length_cons, Nat.add_sub_cancel]
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (natDegree_C_mul_le _ _) (by simp [linearProd_natDegree])
    · exact le_trans (newtonPoly_natDegree_le h xs) (Nat.sub_le _ _)

private theorem newtonPoly_coeff_length (h : ℝ → ℝ) (x₀ : ℝ) (xs : List ℝ) :
    (newtonPoly h (x₀ :: xs)).coeff xs.length = divDiff h (x₀ :: xs) := by
  simp only [newtonPoly, coeff_add, coeff_C_mul]
  have hc1 : (linearProd xs).coeff xs.length = 1 := by
    simpa [linearProd_natDegree xs] using (linearProd_monic xs).coeff_natDegree
  have hc2 : (newtonPoly h xs).coeff xs.length = 0 := by
    cases xs with
    | nil => simp [newtonPoly]
    | cons y ys =>
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (newtonPoly_natDegree_le h (y :: ys)) (by simp))
  rw [hc1, hc2, mul_one, add_zero]

/-- Bridge identifying the recursive Newton divided difference `divDiff h (List.ofFn x)` with
the canonical `Lagrange.dividedDiff x h` on any injective node tuple `x : Fin (m + 1) → ℝ`. -/
theorem divDiff_eq_lagrange_dividedDiff {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : Function.Injective x) (h : ℝ → ℝ) :
    divDiff h (List.ofFn x) = Lagrange.dividedDiff x h := by
  rw [Lagrange.dividedDiff_eq_coeff_interpolate hx h, Nat.add_sub_cancel]
  let P : ℝ[X] := newtonPoly h (List.ofFn x)
  have hP_deg : P.degree < ↑(#(Finset.univ : Finset (Fin (m + 1)))) := by
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    have hnat : P.natDegree < m + 1 :=
      Nat.lt_succ_of_le (by simpa [P] using newtonPoly_natDegree_le h (List.ofFn x))
    rw [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hnat
  have hP_eq : P = Lagrange.interpolate Finset.univ x (h ∘ x) :=
    Lagrange.eq_interpolate_of_eval_eq (h ∘ x) hx.injOn hP_deg fun i _ ↦
      newtonPoly_eval_eq_of_mem h (List.nodup_ofFn.mpr hx) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  rw [← hP_eq]
  have hlist : List.ofFn x = x 0 :: List.ofFn (Fin.tail x) := by
    rw [List.ofFn_succ]; rfl
  dsimp only [P]
  rw [hlist]
  convert (newtonPoly_coeff_length h (x 0) (List.ofFn (Fin.tail x))).symm using 2
  exact List.length_ofFn.symm

private theorem newtonPoly_reverse_take_eq_sum (g : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) :
    ∀ {r : ℕ}, r ≤ n →
      newtonPoly g ((List.ofFn x).take r).reverse =
        ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m.1 < r),
          C (divDiff g ((List.ofFn x).take (m.1 + 1))) * linearProd ((List.ofFn x).take m.1)
  | 0, _ => by simp [newtonPoly]
  | r + 1, hr => by
    have htake : ((List.ofFn x).take (r + 1)).reverse =
        x ⟨r, hr⟩ :: ((List.ofFn x).take r).reverse := by
      simp [List.take_add_one, Nat.lt_of_succ_le hr]
    have hnd : ((List.ofFn x).take (r + 1)).Nodup :=
      (List.nodup_ofFn.mpr hx).sublist (List.take_sublist _ _)
    have hrev : divDiff g (x ⟨r, hr⟩ :: ((List.ofFn x).take r).reverse) =
        divDiff g ((List.ofFn x).take (r + 1)) := by
      rw [← htake]; exact divDiff_reverse g hnd
    have hprod_rev : linearProd ((List.ofFn x).take r).reverse =
        linearProd ((List.ofFn x).take r) := by
      simp [linearProd, List.map_reverse, List.prod_reverse]
    rw [htake, newtonPoly, hrev, hprod_rev,
      newtonPoly_reverse_take_eq_sum g x hx (Nat.le_of_succ_le hr)]
    have hfilter : Finset.univ.filter (fun m : Fin n ↦ m.1 < r + 1) =
        insert ⟨r, hr⟩ (Finset.univ.filter (fun m : Fin n ↦ m.1 < r)) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hfilter, Finset.sum_insert (by simp)]

/-- Matrix determinant factorization into a Vandermonde determinant and a determinant of
Newton divided differences, valid for any node tuple `x : Fin n → ℝ`. -/
theorem det_eq_vandermonde_det_mul_det_divDiff
    (n : ℕ) (h : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n ↦ h j (x i)).det =
      (Matrix.vandermonde x).det *
        (Matrix.of fun i j : Fin n ↦ divDiff (h j) ((List.ofFn x).take (i.1 + 1))).det := by
  by_cases hx : Function.Injective x
  · cases n with
    | zero => simp
    | succ m =>
      let p : Fin (m + 1) → ℝ[X] := fun j ↦ newtonPoly (h j) (List.ofFn x).reverse
      let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        Matrix.of fun k r : Fin (m + 1) ↦ (linearProd ((List.ofFn x).take r.1)).coeff k.1
      let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        Matrix.of fun r j : Fin (m + 1) ↦ divDiff (h j) ((List.ofFn x).take (r.1 + 1))
      have hcoeff_sum : ∀ (s : Finset (Fin (m + 1))) (f : Fin (m + 1) → ℝ[X]) (d : ℕ),
          (∑ r ∈ s, f r).coeff d = ∑ r ∈ s, (f r).coeff d := by
        intro s f d
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha _ => simp [Finset.sum_insert ha]
      have hmat : (Matrix.of fun i j : Fin (m + 1) ↦ h j (x i)) =
          Matrix.vandermonde x * (L * D) := by
        ext i j
        have heval : h j (x i) = (p j).eval (x i) :=
          (newtonPoly_eval_eq_of_mem (h j) (List.nodup_reverse.mpr (List.nodup_ofFn.mpr hx))
            (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))).symm
        have hdeg : (p j).natDegree < m + 1 :=
          lt_of_le_of_lt (newtonPoly_natDegree_le (h j) _) (by simp)
        rw [Matrix.of_apply, heval, eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range,
          Matrix.mul_apply]
        refine Finset.sum_congr rfl (fun k _ ↦ ?_)
        rw [Matrix.vandermonde_apply, mul_comm, Matrix.mul_apply]
        congr 1
        have hp_eq : p j = ∑ r : Fin (m + 1),
            C (divDiff (h j) ((List.ofFn x).take (r.1 + 1))) *
              linearProd ((List.ofFn x).take r.1) := by
          have h1 := newtonPoly_reverse_take_eq_sum (h j) x hx (le_refl (m + 1))
          rw [List.take_of_length_le (by simp)] at h1
          rwa [Finset.filter_true_of_mem fun r _ ↦ r.2] at h1
        rw [hp_eq, hcoeff_sum]
        refine Finset.sum_congr rfl (fun r _ ↦ ?_)
        rw [coeff_C_mul]
        change divDiff (h j) ((List.ofFn x).take (r.1 + 1)) *
          (linearProd ((List.ofFn x).take r.1)).coeff k.1 = L k r * D r j
        simp only [L, D, Matrix.of_apply, mul_comm]
      have hL_deg : ∀ r : Fin (m + 1),
          (linearProd ((List.ofFn x).take r.1)).natDegree = r.1 := by
        intro r; rw [linearProd_natDegree]; simp [r.2.le]
      have hL_tri : L.BlockTriangular id := by
        intro k r hkr
        simp only [id_eq] at hkr
        simp only [L, Matrix.of_apply]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_eq_of_lt (hL_deg r) hkr)
      have hL_det : L.det = 1 := by
        rw [Matrix.det_of_isUpperTriangular hL_tri]
        refine Finset.prod_eq_one (fun r _ ↦ ?_)
        simp only [L, Matrix.of_apply]
        have hdeg := hL_deg r
        have hmon := linearProd_monic ((List.ofFn x).take r.1)
        exact (congrArg ((linearProd ((List.ofFn x).take r.1)).coeff) hdeg.symm).trans
          hmon.coeff_natDegree
      rw [hmat, Matrix.det_mul, Matrix.det_mul, hL_det, one_mul]
  · have hvd : (Matrix.vandermonde x).det = 0 := by
      contrapose! hx; exact Matrix.det_vandermonde_ne_zero_iff.mp hx
    have hnot : ¬ ∀ i j : Fin n, x i = x j → i = j := hx
    push Not at hnot
    obtain ⟨i₁, i₂, hxeq, hine⟩ := hnot
    rw [Matrix.det_zero_of_row_eq hine (funext fun j ↦ by simp [hxeq]), hvd, zero_mul]

/-! ### Cauchy mean value theorem for divided differences -/

private theorem iteratedDeriv_poly_of_natDegree_le {k : ℕ} (P : ℝ[X]) (hdeg : P.natDegree ≤ k)
    (ξ : ℝ) : iteratedDeriv k (fun t ↦ P.eval t) ξ = (k.factorial : ℝ) * P.coeff k := by
  have heval : (fun t ↦ P.eval t) = fun t ↦ ∑ m ∈ Finset.range (k + 1), P.coeff m * t ^ m := by
    ext t; exact P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) t
  rw [heval, iteratedDeriv_fun_sum (fun m _ ↦ by fun_prop), Finset.sum_eq_single k]
  · rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self,
      pow_zero, mul_one, mul_comm]
  · intro m hm hmk
    have hlt : m < k := by have := Finset.mem_range.mp hm; omega
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow,
      Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul, mul_zero]
  · intro hk
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk

/-- Repeated Rolle's theorem: `m + 1` strictly increasing zeros in `[a, b]` of a `C^m` function
yield a zero of its `m`-th derivative strictly inside `(a, b)`. -/
private theorem exists_iteratedDeriv_eq_zero_of_strictMono :
    ∀ {m : ℕ} {a b : ℝ} {φ : ℝ → ℝ}, 1 ≤ m → ContDiffOn ℝ m φ (Set.Icc a b) →
      ∀ (t : Fin (m + 1) → ℝ), StrictMono t → t 0 ∈ Set.Icc a b →
        t (Fin.last m) ∈ Set.Icc a b → (∀ i, φ (t i) = 0) →
        ∃ ξ ∈ Set.Ioo a b, iteratedDeriv m φ ξ = 0
  | 0, _, _, _, hm, _, _, _, _, _, _ => absurd hm (by omega)
  | 1, a, b, φ, _, hφ, t, ht_mono, ht0, ht1, hzero => by
    have h0 : φ (t 0) = 0 := hzero 0
    have h1 : φ (t (Fin.last 1)) = 0 := hzero (Fin.last 1)
    obtain ⟨ξ, hξ, hderiv⟩ := exists_deriv_eq_zero (ht_mono (by decide))
      ((hφ.continuousOn).mono (Set.Icc_subset_Icc ht0.1 ht1.2)) (h0.trans h1.symm)
    exact ⟨ξ, ⟨lt_of_le_of_lt ht0.1 hξ.1, lt_of_lt_of_le hξ.2 ht1.2⟩,
      by simpa [iteratedDeriv_one] using hderiv⟩
  | m + 2, a, b, φ, _, hφ, t, ht_mono, ht0, htlast, hzero => by
    have hrolle : ∀ i : Fin (m + 2), ∃ s ∈ Set.Ioo (t i.castSucc) (t i.succ), deriv φ s = 0 := by
      intro i
      refine exists_deriv_eq_zero (ht_mono Fin.castSucc_lt_succ) ((hφ.continuousOn).mono ?_)
        (by rw [hzero i.castSucc, hzero i.succ])
      exact Set.Icc_subset_Icc (le_trans ht0.1 (ht_mono.monotone (Fin.zero_le _)))
        (le_trans (ht_mono.monotone (Fin.le_last _)) htlast.2)
    choose s hs_mem hs_deriv using hrolle
    have hs_mono : StrictMono s := fun i j hij ↦ lt_trans (hs_mem i).2
      (lt_of_le_of_lt (ht_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)) (hs_mem j).1)
    have hsub_open : Set.Icc (s 0) (s (Fin.last (m + 1))) ⊆ Set.Ioo a b := fun z hz ↦
      ⟨lt_of_lt_of_le (lt_of_le_of_lt ht0.1 (hs_mem 0).1) hz.1,
       lt_of_le_of_lt hz.2 (lt_of_lt_of_le (hs_mem (Fin.last (m + 1))).2 htlast.2)⟩
    have hdφ : ContDiffOn ℝ (m + 1) (deriv φ) (Set.Icc (s 0) (s (Fin.last (m + 1)))) :=
      ((hφ.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (le_refl _)).mono hsub_open
    obtain ⟨ξ, hξ, hiter⟩ := exists_iteratedDeriv_eq_zero_of_strictMono
      (m := m + 1) (by omega) hdφ s hs_mono
      (Set.left_mem_Icc.mpr (hs_mono.monotone (Fin.zero_le _)))
      (Set.right_mem_Icc.mpr (hs_mono.monotone (Fin.zero_le _))) hs_deriv
    exact ⟨ξ, hsub_open (Set.Ioo_subset_Icc_self hξ), by rwa [iteratedDeriv_succ']⟩

/-- Cauchy mean value theorem for divided differences: for a `C^k` function `h` on `[a, b]`
and `k + 1` pairwise distinct nodes `xs` in `[a, b]`, `divDiff h xs = iteratedDeriv k h ξ / k!`
for some `ξ ∈ Set.Icc a b`. -/
theorem exists_divDiff_eq_iteratedDeriv_div_factorial
    {k : ℕ} {a b : ℝ} {h : ℝ → ℝ} (hh : ContDiffOn ℝ k h (Set.Icc a b))
    {xs : List ℝ} (hlen : xs.length = k + 1) (hnodup : xs.Nodup)
    (hxs : ∀ z ∈ xs, z ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Icc a b, divDiff h xs = iteratedDeriv k h ξ / (k.factorial : ℝ) := by
  cases k with
  | zero =>
    cases xs with
    | nil => simp at hlen
    | cons x₀ tl =>
      cases tl with
      | nil => exact ⟨x₀, hxs x₀ (List.mem_cons_self ..), by simp⟩
      | cons _ _ => simp at hlen
  | succ m =>
    let P : ℝ[X] := newtonPoly h xs
    let φ : ℝ → ℝ := fun t ↦ h t - P.eval t
    have hP_cd : ContDiff ℝ (m + 1) (fun t ↦ P.eval t) := by
      have hev : (fun t ↦ P.eval t) =
          fun t ↦ ∑ d ∈ Finset.range (P.natDegree + 1), P.coeff d * t ^ d := by
        ext t; exact P.eval_eq_sum_range t
      rw [hev]; fun_prop
    have hcard : xs.toFinset.card = m + 2 := by rw [List.toFinset_card_of_nodup hnodup, hlen]
    let emb : Fin (m + 2) ↪o ℝ := xs.toFinset.orderEmbOfFin hcard
    have ht_mem : ∀ i, emb i ∈ xs := fun i ↦
      List.mem_toFinset.mp (Finset.orderEmbOfFin_mem xs.toFinset hcard i)
    obtain ⟨ξ, hξ_ioo, hξ_iter⟩ := exists_iteratedDeriv_eq_zero_of_strictMono
      (m := m + 1) (by omega) (hh.sub hP_cd.contDiffOn) emb
      (fun _ _ hij ↦ emb.lt_iff_lt.mpr hij)
      (hxs _ (ht_mem 0)) (hxs _ (ht_mem (Fin.last (m + 1))))
      (fun i ↦ by simp only [P, newtonPoly_eval_eq_of_mem h hnodup (ht_mem i), sub_self])
    refine ⟨ξ, Set.Ioo_subset_Icc_self hξ_ioo, ?_⟩
    have hh_at : ContDiffAt ℝ (m + 1) h ξ :=
      hh.contDiffAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hξ_ioo) Set.Ioo_subset_Icc_self)
    have hsub_deriv : iteratedDeriv (m + 1) φ ξ =
        iteratedDeriv (m + 1) h ξ - iteratedDeriv (m + 1) (fun z ↦ P.eval z) ξ :=
      iteratedDeriv_sub hh_at hP_cd.contDiffAt
    have hP_coeff : P.coeff (m + 1) = divDiff h xs := by
      cases xs with
      | nil => simp at hlen
      | cons x₀ tl =>
        have htl : tl.length = m + 1 := by simp only [List.length_cons] at hlen; omega
        rw [← htl]; exact newtonPoly_coeff_length h x₀ tl
    have hP_iter : iteratedDeriv (m + 1) (fun z ↦ P.eval z) ξ =
        ((m + 1).factorial : ℝ) * divDiff h xs := by
      rw [iteratedDeriv_poly_of_natDegree_le P
        (le_trans (newtonPoly_natDegree_le h xs) (by omega)), hP_coeff]
    rw [hsub_deriv, hP_iter, sub_eq_zero] at hξ_iter
    have hfact_ne : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hξ_iter, mul_comm, mul_div_cancel_right₀ _ hfact_ne]

/-! ### Convergence of divided differences and the Wronskian Vandermonde limit -/

/-- As `k + 1` pairwise distinct nodes `y` coalesce at `x`, `divDiff h (List.ofFn y)` converges
to `iteratedDeriv k h x / k!` whenever `h` is `C^k` at `x`. -/
theorem tendsto_divDiff_of_contDiffAt
    {k : ℕ} {h : ℝ → ℝ} {x : ℝ} (hh : ContDiffAt ℝ k h x) :
    Filter.Tendsto (fun y : Fin (k + 1) → ℝ ↦ divDiff h (List.ofFn y))
      (nhdsWithin (fun _ ↦ x) {y : Fin (k + 1) → ℝ | Function.Injective y})
      (nhds (iteratedDeriv k h x / (k.factorial : ℝ))) := by
  obtain ⟨U, hU_nhds, hU_cd⟩ :=
    (contDiffWithinAt_iff_contDiffOn_nhds (by simp)).mp hh.contDiffWithinAt
  rw [Set.insert_eq_of_mem (Set.mem_univ x), nhdsWithin_univ] at hU_nhds
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := (Metric.mem_nhds_iff).mp hU_nhds
  have hcont_iter : ContinuousAt (fun z ↦ iteratedDeriv k h z / (k.factorial : ℝ)) x := by
    obtain ⟨V, hV_sub, hV_open, hV_mem⟩ := mem_nhds_iff.mp hU_nhds
    have hV_cont : ContinuousOn (iteratedDeriv k h) V := by
      rw [iteratedDeriv_eq_equiv_comp]
      exact (LinearIsometryEquiv.continuous _).comp_continuousOn
        (((hU_cd.mono hV_sub).continuousOn_iteratedFDerivWithin le_rfl hV_open.uniqueDiffOn).congr
          fun z hz ↦ (iteratedFDerivWithin_of_isOpen k hV_open hz).symm)
    exact (hV_cont.continuousAt (hV_open.mem_nhds hV_mem)).div_const _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁_close⟩ := (Metric.mem_nhds_iff).mp
    (Metric.tendsto_nhds.mp hcont_iter ε hε)
  let δ := min (δ₀ / 2) (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos hδ₁_pos)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (fun _ : Fin (k + 1) ↦ x) hδ_pos] with y hy hy_inj
  have hy_coord : ∀ i : Fin (k + 1), y i ∈ Set.Icc (x - δ) (x + δ) := by
    intro i
    have hi : dist (y i) x < δ := lt_of_le_of_lt (dist_le_pi_dist y (fun _ ↦ x) i) hy
    rw [Real.dist_eq, abs_lt] at hi
    exact ⟨by linarith, by linarith⟩
  have hIcc_sub : Set.Icc (x - δ) (x + δ) ⊆ U := by
    intro z hz
    apply hδ₀_ball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hδ_le : δ ≤ δ₀ / 2 := min_le_left _ _
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_divDiff_eq_iteratedDeriv_div_factorial
    (hU_cd.mono hIcc_sub) List.length_ofFn (List.nodup_ofFn.mpr hy_inj) (fun z hz ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz; exact hy_coord i)
  rw [hξ_eq]
  apply hδ₁_close
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have hδ_le : δ ≤ δ₁ / 2 := min_le_right _ _
  exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩

/-- Specialization of `tendsto_divDiff_of_contDiffAt` to functions analytic at `x`. -/
theorem tendsto_divDiff_of_analyticAt
    (k : ℕ) {h : ℝ → ℝ} {x : ℝ} (hh : AnalyticAt ℝ h x) :
    Filter.Tendsto (fun y : Fin (k + 1) → ℝ ↦ divDiff h (List.ofFn y))
      (nhdsWithin (fun _ ↦ x) {y : Fin (k + 1) → ℝ | Function.Injective y})
      (nhds (iteratedDeriv k h x / (k.factorial : ℝ))) :=
  tendsto_divDiff_of_contDiffAt hh.contDiffAt

/-- `C^n` version of the Vandermonde Wronskian limit: as `y → (x, …, x)` through tuples with
pairwise distinct coordinates, `det (hⱼ(yᵢ)) / D(y₁, …, yₙ)` converges to the normalized
Wronskian determinant. -/
theorem tendsto_det_div_vandermondeDiff_of_contDiffAt
    (n : ℕ) (h : Fin n → ℝ → ℝ) (x : ℝ) (hh : ∀ j : Fin n, ContDiffAt ℝ n (h j) x) :
    Filter.Tendsto
      (fun y : Fin n → ℝ ↦ (Matrix.of fun i j : Fin n ↦ h j (y i)).det / vandermondeDiff n y)
      (nhdsWithin (fun _ ↦ x) {y : Fin n → ℝ | Function.Injective y})
      (nhds (((-1 : ℝ) ^ (n * (n - 1) / 2) / (∏ k ∈ Finset.range n, (k.factorial : ℝ))) *
        (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.1 (h j) x).det)) := by
  let s : Set (Fin n → ℝ) := {y : Fin n → ℝ | Function.Injective y}
  let π (i : Fin n) (y : Fin n → ℝ) : Fin (i.1 + 1) → ℝ := fun m ↦ y ⟨m.1, by omega⟩
  have hπ_tendsto : ∀ i : Fin n,
      Filter.Tendsto (π i) (nhdsWithin (fun _ ↦ x) s)
        (nhdsWithin (fun _ ↦ x) {z | Function.Injective z}) := fun i ↦
    tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_pi fun _ ↦ continuous_apply _).tendsto _).mono_left nhdsWithin_le_nhds,
       Filter.eventually_of_mem self_mem_nhdsWithin fun _ hy _ _ hab ↦
         Fin.ext (Fin.mk.inj (hy hab))⟩
  have hentry_tendsto : ∀ i j : Fin n,
      Filter.Tendsto (fun y : Fin n → ℝ ↦ divDiff (h j) ((List.ofFn y).take (i.1 + 1)))
        (nhdsWithin (fun _ ↦ x) s)
        (nhds (iteratedDeriv i.1 (h j) x / (i.1.factorial : ℝ))) := by
    intro i j
    have htake : ∀ y : Fin n → ℝ, (List.ofFn y).take (i.1 + 1) = List.ofFn (π i y) := fun y ↦
      List.ext_getElem (by simp) (fun a _ _ ↦ by
        rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn])
    simp_rw [htake]
    exact (tendsto_divDiff_of_contDiffAt ((hh j).of_le (Nat.cast_le.mpr (by omega)))).comp
      (hπ_tendsto i)
  have hdet_tendsto :
      Filter.Tendsto
        (fun y : Fin n → ℝ ↦
          (-1 : ℝ) ^ (n * (n - 1) / 2) *
            (Matrix.of fun i j : Fin n ↦ divDiff (h j) ((List.ofFn y).take (i.1 + 1))).det)
        (nhdsWithin (fun _ ↦ x) s)
        (nhds ((-1 : ℝ) ^ (n * (n - 1) / 2) *
          (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.1 (h j) x / (i.1.factorial : ℝ)).det)) :=
    tendsto_const_nhds.mul (((Continuous.matrix_det continuous_id).tendsto _).comp
      (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hentry_tendsto i j))
  have hev :
      (fun y : Fin n → ℝ ↦ (Matrix.of fun i j : Fin n ↦ h j (y i)).det / vandermondeDiff n y)
        =ᶠ[nhdsWithin (fun _ ↦ x) s]
      (fun y : Fin n → ℝ ↦ (-1 : ℝ) ^ (n * (n - 1) / 2) *
        (Matrix.of fun i j : Fin n ↦ divDiff (h j) ((List.ofFn y).take (i.1 + 1))).det) := by
    refine eventuallyEq_nhdsWithin_of_eqOn fun y hy ↦ ?_
    have hvd_ne : (Matrix.vandermonde y).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hy
    rw [det_eq_vandermonde_det_mul_det_divDiff, vandermondeDiff_eq_neg_one_pow_mul_det_vandermonde,
      mul_comm ((-1 : ℝ) ^ _) _, mul_div_mul_left _ _ hvd_ne, div_eq_mul_inv, ← inv_pow, inv_neg,
      inv_one, mul_comm]
  have hlim_eq :
      (-1 : ℝ) ^ (n * (n - 1) / 2) *
        (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.1 (h j) x / (i.1.factorial : ℝ)).det =
      ((-1 : ℝ) ^ (n * (n - 1) / 2) / (∏ k ∈ Finset.range n, (k.factorial : ℝ))) *
        (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.1 (h j) x).det := by
    have hrow :
        (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.1 (h j) x / (i.1.factorial : ℝ))ᵀ =
          Matrix.of fun j i : Fin n ↦ ((i.1.factorial : ℝ)⁻¹) * iteratedDeriv i.1 (h j) x := by
      ext j i; simp [div_eq_mul_inv, mul_comm]
    have hrow2 :
        (Matrix.of fun j i : Fin n ↦ ((i.1.factorial : ℝ)⁻¹) * iteratedDeriv i.1 (h j) x).det =
          (∏ i : Fin n, (i.1.factorial : ℝ)⁻¹) *
            (Matrix.of fun j i : Fin n ↦ iteratedDeriv i.1 (h j) x).det :=
      Matrix.det_mul_row _ _
    have htr :
        (Matrix.of fun j i : Fin n ↦ iteratedDeriv i.1 (h j) x).det =
          (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.1 (h j) x).det := by
      rw [← Matrix.det_transpose]; rfl
    have hprod_inv :
        (∏ i : Fin n, (i.1.factorial : ℝ)⁻¹) = ∏ k ∈ Finset.range n, (k.factorial : ℝ)⁻¹ :=
      Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹) n
    rw [← Matrix.det_transpose (Matrix.of fun i j : Fin n ↦
      iteratedDeriv i.1 (h j) x / (i.1.factorial : ℝ)), hrow, hrow2, htr, hprod_inv,
      Finset.prod_inv_distrib]
    ring
  rw [← hlim_eq]
  exact hdet_tendsto.congr' hev.symm

/-- Vandermonde Wronskian limit for real analytic functions `h₁, …, hₙ`: as `y → (x, …, x)`
through tuples with pairwise distinct coordinates, `det (hⱼ(yᵢ)) / D(y₁, …, yₙ)` converges to
`(-1)^(n(n-1)/2) / (1! 2! … (n-1)!) * det (hⱼ^(i)(x))`. -/
theorem tendsto_det_div_vandermondeDiff
    (n : ℕ) (h : Fin n → ℝ → ℝ) (x : ℝ) (hh : ∀ j : Fin n, AnalyticAt ℝ (h j) x) :
    Filter.Tendsto
      (fun y : Fin n → ℝ ↦ (Matrix.of fun i j : Fin n ↦ h j (y i)).det / vandermondeDiff n y)
      (nhdsWithin (fun _ ↦ x) {y : Fin n → ℝ | Function.Injective y})
      (nhds (((-1 : ℝ) ^ (n * (n - 1) / 2) / (∏ k ∈ Finset.range n, (k.factorial : ℝ))) *
        (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.1 (h j) x).det)) :=
  tendsto_det_div_vandermondeDiff_of_contDiffAt n h x (fun j ↦ (hh j).contDiffAt)

/-! ### Alternant determinants and the Weyl dimension formula -/

/-- The alternant determinant `M_{f₁, …, fₙ}(x₁, …, xₙ) = det (xⱼ ^ (fᵢ + n - 1 - i))`. -/
def alternantDet {R : Type*} [CommRing R] (n : ℕ) (f : Fin n → ℕ) (x : Fin n → R) : R :=
  (Matrix.of fun i j : Fin n ↦ x j ^ (f i + (n - 1 - i.1))).det

theorem alternantDet_def {R : Type*} [CommRing R] (n : ℕ) (f : Fin n → ℕ) (x : Fin n → R) :
    alternantDet n f x = (Matrix.of fun i j : Fin n ↦ x j ^ (f i + (n - 1 - i.1))).det := by rfl

/-- At the zero weight `f = 0`, `alternantDet n 0 x` equals `vandermondeDiff n x`. -/
@[simp]
theorem alternantDet_zero_eq_vandermondeDiff {R : Type*} [CommRing R] (n : ℕ) (x : Fin n → R) :
    alternantDet n 0 x = vandermondeDiff n x := by
  have hsub : (Matrix.vandermonde x).submatrix id Fin.revPerm =
      Matrix.of fun j i : Fin n ↦ x j ^ (n - 1 - i.1) := by
    ext j i
    simp only [Matrix.submatrix_apply, id_eq, Matrix.vandermonde_apply, Fin.revPerm_apply,
      Fin.val_rev]
    congr 1; omega
  rw [alternantDet, ← Matrix.det_transpose]
  have hT : (Matrix.of fun i j : Fin n ↦ x j ^ ((0 : Fin n → ℕ) i + (n - 1 - i.1)))ᵀ =
      Matrix.of fun j i : Fin n ↦ x j ^ (n - 1 - i.1) := by ext j i; simp
  rw [hT, ← hsub, Matrix.det_permute' Fin.revPerm (Matrix.vandermonde x), Fin.sign_revPerm,
    Nat.choose_two_right, vandermondeDiff_eq_neg_one_pow_mul_det_vandermonde]
  simp

/-- The Weyl dimension / Schur multiplicity ratio
`N(f₁, …, fₙ) = D(f₁ + n - 1, …, fₙ) / D(n - 1, …, 0)`. -/
def weylDim (n : ℕ) (f : Fin n → ℕ) : ℚ :=
  vandermondeDiff n (fun i : Fin n ↦ (f i + (n - 1 - i.1) : ℚ)) /
    vandermondeDiff n (fun i : Fin n ↦ ((n - 1 - i.1 : ℕ) : ℚ))

/-- At the zero weight `f = 0`, `weylDim n 0 = 1`. -/
@[simp]
theorem weylDim_zero (n : ℕ) : weylDim n 0 = 1 := by
  have hden : vandermondeDiff n (fun i : Fin n ↦ ((n - 1 - i.1 : ℕ) : ℚ)) ≠ 0 := by
    rw [vandermondeDiff_ne_zero_iff]
    intro i j hij
    have h1 : n - 1 - i.1 = n - 1 - j.1 := Nat.cast_injective hij
    exact Fin.ext (by omega)
  have hnum : (fun i : Fin n ↦ (((0 : Fin n → ℕ) i : ℚ) + ((n : ℚ) - 1 - (i.1 : ℚ)))) =
      fun i : Fin n ↦ ((n - 1 - i.1 : ℕ) : ℚ) := by
    ext i
    have hi : i.1 ≤ n - 1 := by omega
    have h1 : 1 ≤ n := by omega
    simp only [Pi.zero_apply, Nat.cast_zero, zero_add]
    rw [Nat.cast_sub hi, Nat.cast_sub h1, Nat.cast_one]
  simp only [weylDim, hnum]
  exact div_self hden

/-- Bridge identifying `weylDim n f` with the canonical `TauCeti.weylDimension` of the
associated dominant weight `l = (f 0, …, f (n - 1))` when `f : Fin n → ℕ` is antitone. -/
theorem weylDim_eq_tauCeti_weylDimension {n : ℕ} {f : Fin n → ℕ} (hf : Antitone f) :
    weylDim n f =
      (TauCeti.weylDimension
        (⟨fun i ↦ (f i : ℤ), fun _ _ hij ↦ Int.ofNat_le.mpr (hf hij)⟩ :
          TauCeti.DominantWeight n) : ℚ) := by
  rw [TauCeti.weylDimension_eq_prod_prod_div, weylDim, vandermondeDiff, vandermondeDiff]
  simp_rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
  have hij : i < j := Finset.mem_Ioi.mp hj
  have hij_val : i.1 < j.1 := hij
  have hi : i.1 ≤ n - 1 := by omega
  have hj' : j.1 ≤ n - 1 := by omega
  have h1 : 1 ≤ n := by omega
  simp only [Nat.cast_sub hi, Nat.cast_sub hj', Nat.cast_sub h1, Nat.cast_one, Int.cast_natCast]
  ring

private theorem superFactorial_cast_eq_prod {R : Type*} [CommRing R] :
    ∀ (m : ℕ), (m.superFactorial : R) = ∏ k ∈ Finset.range (m + 1), (k.factorial : R)
  | 0 => by simp [Nat.superFactorial]
  | m + 1 => by
    rw [Nat.superFactorial, Nat.cast_mul, Finset.prod_range_succ,
      superFactorial_cast_eq_prod m, mul_comm]

/-- Evaluation of `vandermondeDiff n` on the descending staircase `(n - 1, …, 0)`. -/
private theorem vandermondeDiff_staircase {R : Type*} [CommRing R] (n : ℕ) :
    vandermondeDiff n (fun i : Fin n ↦ ((n - 1 - i.1 : ℕ) : R)) =
      ∏ k ∈ Finset.range n, (k.factorial : R) := by
  cases n with
  | zero => simp
  | succ m =>
    have hsub : (Matrix.vandermonde (fun i : Fin (m + 1) ↦ (i.1 : R))).submatrix
        Fin.revPerm id = Matrix.of fun i j : Fin (m + 1) ↦ ((m - i.1 : ℕ) : R) ^ j.1 := by
      ext i j; simp [Matrix.vandermonde_apply, Fin.val_rev]
    have hvd_eq : Matrix.vandermonde (fun i : Fin (m + 1) ↦ ((m - i.1 : ℕ) : R)) =
        Matrix.of fun i j : Fin (m + 1) ↦ ((m - i.1 : ℕ) : R) ^ j.1 := rfl
    rw [vandermondeDiff_eq_neg_one_pow_mul_det_vandermonde]
    simp only [Nat.add_sub_cancel]
    rw [hvd_eq, ← hsub, Matrix.det_permute, Fin.sign_revPerm, Nat.choose_two_right,
      Matrix.det_vandermonde_id_eq_superFactorial]
    push_cast
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
      superFactorial_cast_eq_prod]

/-- Schur / Weyl dimension limit: for `n : ℕ` and `f : Fin n → ℕ`, as `y → (1, …, 1)` through
tuples with pairwise distinct coordinates, `alternantDet n f y / vandermondeDiff n y` converges
to `(weylDim n f : ℝ)`. -/
theorem tendsto_alternantDet_div_vandermondeDiff
    (n : ℕ) (f : Fin n → ℕ) :
    Filter.Tendsto
      (fun y : Fin n → ℝ ↦ alternantDet n f y / vandermondeDiff n y)
      (nhdsWithin (fun _ ↦ (1 : ℝ)) {y : Fin n → ℝ | Function.Injective y})
      (nhds (weylDim n f : ℝ)) := by
  let a : Fin n → ℕ := fun i ↦ f i + (n - 1 - i.1)
  let h : Fin n → ℝ → ℝ := fun j t ↦ t ^ a j
  have halt_eq : ∀ y : Fin n → ℝ,
      alternantDet n f y = (Matrix.of fun i j : Fin n ↦ h j (y i)).det := by
    intro y; rw [alternantDet, ← Matrix.det_transpose]; rfl
  simp_rw [halt_eq]
  have hlim := tendsto_det_div_vandermondeDiff n h 1 (fun j ↦ analyticAt_id.pow (a j))
  have htarget :
      ((-1 : ℝ) ^ (n * (n - 1) / 2) / (∏ k ∈ Finset.range n, (k.factorial : ℝ))) *
        (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.1 (h j) 1).det = (weylDim n f : ℝ) := by
    have hmat : (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.1 (h j) 1) =
        (Matrix.of fun j i : Fin n ↦ (descPochhammer ℝ i.1).eval (a j : ℝ))ᵀ := by
      ext i j; simp [h, iteratedDeriv_pow, descPochhammer_eval_eq_descFactorial]
    have hwronsk : (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.1 (h j) 1).det =
        (Matrix.vandermonde (fun i : Fin n ↦ (a i : ℝ))).det := by
      rw [hmat, Matrix.det_transpose, Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
        (fun i : Fin n ↦ (a i : ℝ)) (fun i : Fin n ↦ descPochhammer ℝ i.1)
        (fun i ↦ descPochhammer_natDegree ℝ i.1)
        (fun i ↦ monic_descPochhammer ℝ i.1)]
    rw [hwronsk, div_mul_eq_mul_div, ← vandermondeDiff_eq_neg_one_pow_mul_det_vandermonde,
      ← vandermondeDiff_staircase (R := ℝ) n]
    simp only [weylDim, Rat.cast_div, Rat.cast_prod, Rat.cast_sub, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_one, vandermondeDiff, a]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    have hi : i.1 ≤ n - 1 := by omega
    have hj : j.1 ≤ n - 1 := by omega
    have h1 : 1 ≤ n := by omega
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hi, Nat.cast_sub hj, Nat.cast_sub h1, Nat.cast_one]
  rwa [htarget] at hlim

private theorem alternantDet_mul_const {R : Type*} [CommRing R] (n : ℕ) (f : Fin n → ℕ)
    (c : R) (y : Fin n → R) :
    alternantDet n f (fun j ↦ c * y j) =
      c ^ (∑ i : Fin n, (f i + (n - 1 - i.1))) * alternantDet n f y := by
  have hcol :
      (Matrix.of fun i j : Fin n ↦ (c * y j) ^ (f i + (n - 1 - i.1))) =
        Matrix.of fun i j : Fin n ↦
          c ^ (f i + (n - 1 - i.1)) *
            (Matrix.of fun r s : Fin n ↦ y s ^ (f r + (n - 1 - r.1))) i j := by
    ext i j; simp [mul_pow]
  rw [alternantDet, hcol,
    Matrix.det_mul_column (fun i : Fin n ↦ c ^ (f i + (n - 1 - i.1)))
      (Matrix.of fun r s : Fin n ↦ y s ^ (f r + (n - 1 - r.1))),
    Finset.prod_pow_eq_pow_sum]
  rfl

/-- General coalescence limit for the alternant ratio: for any `n : ℕ`, `f : Fin n → ℕ`, and
coalescence point `x : ℝ`, as `y → (x, …, x)` through tuples with pairwise distinct coordinates,
`alternantDet n f y / vandermondeDiff n y` converges to `x ^ (∑ i, f i) * (weylDim n f : ℝ)`. -/
theorem tendsto_alternantDet_div_vandermondeDiff_at (n : ℕ) (f : Fin n → ℕ) (x : ℝ) :
    Tendsto (fun y : Fin n → ℝ ↦ alternantDet n f y / vandermondeDiff n y)
      (nhdsWithin (fun _ : Fin n ↦ x) {y : Fin n → ℝ | Function.Injective y})
      (nhds (x ^ (∑ i : Fin n, f i) * (weylDim n f : ℝ))) := by
  by_cases hx : x = 0
  · subst hx
    by_cases hsum : ∑ i : Fin n, f i = 0
    · have hf0 : f = 0 := by
        ext i
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)).trans hsum.le)
      subst hf0
      simp only [Pi.zero_apply, Finset.sum_const_zero, pow_zero, weylDim_zero, Rat.cast_one,
        mul_one, alternantDet_zero_eq_vandermondeDiff]
      exact tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_of_eqOn fun y hy ↦
        (div_self (vandermondeDiff_ne_zero_iff.mpr hy)).symm)
    · rw [zero_pow hsum, zero_mul]
      let a : Fin n → ℕ := fun i ↦ f i + (n - 1 - i.1)
      let h : Fin n → ℝ → ℝ := fun j t ↦ t ^ a j
      have halt_eq : ∀ y : Fin n → ℝ,
          alternantDet n f y = (Matrix.of fun i j : Fin n ↦ h j (y i)).det := fun y ↦ by
        rw [alternantDet, ← Matrix.det_transpose]; rfl
      simp_rw [halt_eq]
      have hlim := tendsto_det_div_vandermondeDiff n h 0 (fun j ↦ analyticAt_id.pow (a j))
      have hdet0 : (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.1 (h j) 0).det = 0 := by
        rw [Matrix.det_apply]
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        have hex : ∃ i : Fin n, (σ i).1 ≠ a i := by
          by_contra hall
          push Not at hall
          have h1 : ∑ i : Fin n, (σ i).1 = ∑ i : Fin n, a i :=
            Finset.sum_congr rfl fun i _ ↦ hall i
          have h2 : ∑ i : Fin n, (σ i).1 = ∑ i : Fin n, i.1 := Equiv.sum_comp σ Fin.val
          have h3 : ∑ i : Fin n, a i = (∑ i : Fin n, f i) + ∑ i : Fin n, (n - 1 - i.1) :=
            Finset.sum_add_distrib
          have h4 : ∑ j : Fin n, (n - 1 - j.1) = ∑ i : Fin n, i.1 := by
            have hrev : ∀ j : Fin n, n - 1 - j.1 = (Fin.revPerm j).1 := fun j ↦ by
              simp only [Fin.revPerm_apply, Fin.val_rev]; omega
            simp_rw [hrev]
            exact Equiv.sum_comp Fin.revPerm Fin.val
          omega
        obtain ⟨i, hi⟩ := hex
        have h0 : iteratedDeriv (σ i).1 (h i) 0 = 0 := by
          simp only [h, iteratedDeriv_pow]
          rcases lt_or_gt_of_ne hi with hlt | hgt
          · rw [zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]
          · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, Nat.cast_zero, zero_mul]
        have hprod :
            (∏ j : Fin n, (Matrix.of fun r s : Fin n ↦ iteratedDeriv r.1 (h s) 0) (σ j) j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using h0)
        rw [hprod, smul_zero]
      simpa [hdet0] using hlim
  · let scaleInv : (Fin n → ℝ) → (Fin n → ℝ) := fun y j ↦ x⁻¹ * y j
    have hscale_tendsto : Tendsto scaleInv
        (nhdsWithin (fun _ : Fin n ↦ x) {y : Fin n → ℝ | Function.Injective y})
        (nhdsWithin (fun _ : Fin n ↦ (1 : ℝ)) {z : Fin n → ℝ | Function.Injective z}) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous scaleInv :=
          continuous_pi fun j ↦ continuous_const.mul (continuous_apply j)
        have hpt : scaleInv (fun _ ↦ x) = fun _ ↦ (1 : ℝ) := by ext j; simp [scaleInv, hx]
        exact (hpt ▸ hcont.tendsto (fun _ ↦ x)).mono_left nhdsWithin_le_nhds
      · exact Filter.eventually_of_mem self_mem_nhdsWithin fun y hy a b hab ↦
          hy (mul_left_cancel₀ (inv_ne_zero hx) hab)
    have hratio : (fun y : Fin n → ℝ ↦ alternantDet n f y / vandermondeDiff n y) =
        fun y : Fin n → ℝ ↦ x ^ (∑ i : Fin n, f i) *
          (alternantDet n f (scaleInv y) / vandermondeDiff n (scaleInv y)) := by
      ext y
      have hy_eq : y = fun j ↦ x * scaleInv y j := by
        ext j; simp [scaleInv, mul_inv_cancel_left₀ hx]
      conv_lhs => rw [hy_eq]
      have hnum := alternantDet_mul_const n f x (scaleInv y)
      have hden := alternantDet_mul_const n 0 x (scaleInv y)
      simp only [Pi.zero_apply, zero_add, alternantDet_zero_eq_vandermondeDiff] at hden
      rw [hnum, hden, Finset.sum_add_distrib, pow_add, mul_assoc, mul_div_assoc,
        mul_div_mul_left _ _ (pow_ne_zero _ hx)]
    rw [hratio]
    exact tendsto_const_nhds.mul
      ((tendsto_alternantDet_div_vandermondeDiff n f).comp hscale_tendsto)

/-- Counterexample to omitting `x ^ (∑ i, f i)` in the coalescence limit: for `n = 2`,
`f = ![1, 0]`, and `x = 2`, the ratio `alternantDet 2 ![1, 0] y / vandermondeDiff 2 y` converges
as injective `y → (2, 2)` to `4`, whereas `(weylDim 2 ![1, 0] : ℝ) = 2 ≠ 4`. -/
theorem erratum_line232_alternant_limit_at_two :
    Tendsto (fun y : Fin 2 → ℝ ↦ alternantDet 2 ![1, 0] y / vandermondeDiff 2 y)
      (nhdsWithin (fun _ : Fin 2 ↦ (2 : ℝ)) {y : Fin 2 → ℝ | Function.Injective y})
      (nhds (4 : ℝ)) ∧
    (weylDim 2 ![1, 0] : ℝ) = 2 ∧
    (4 : ℝ) ≠ (weylDim 2 ![1, 0] : ℝ) ∧
    ¬ Tendsto (fun y : Fin 2 → ℝ ↦ alternantDet 2 ![1, 0] y / vandermondeDiff 2 y)
      (nhdsWithin (fun _ : Fin 2 ↦ (2 : ℝ)) {y : Fin 2 → ℝ | Function.Injective y})
      (nhds (weylDim 2 ![1, 0] : ℝ)) := by
  have hweyl : (weylDim 2 ![1, 0] : ℝ) = 2 := by
    have hq : weylDim 2 ![1, 0] = 2 := by
      simp only [weylDim, vandermondeDiff_succ, Fin.prod_univ_one]
      norm_num
    exact_mod_cast hq
  have hlim : Tendsto (fun y : Fin 2 → ℝ ↦ alternantDet 2 ![1, 0] y / vandermondeDiff 2 y)
      (nhdsWithin (fun _ : Fin 2 ↦ (2 : ℝ)) {y : Fin 2 → ℝ | Function.Injective y})
      (nhds (4 : ℝ)) := by
    have h := tendsto_alternantDet_div_vandermondeDiff_at 2 ![1, 0] 2
    have hval : (2 : ℝ) ^ (∑ i : Fin 2, (![1, 0] : Fin 2 → ℕ) i) * (weylDim 2 ![1, 0] : ℝ) = 4 := by
      rw [Fin.sum_univ_two, hweyl]
      norm_num
    rwa [hval] at h
  have hne : (4 : ℝ) ≠ (weylDim 2 ![1, 0] : ℝ) := by rw [hweyl]; norm_num
  refine ⟨hlim, hweyl, hne, fun hbad ↦ ?_⟩
  let seq : ℕ → Fin 2 → ℝ := fun k i ↦ if i.1 = 0 then 2 else 2 + ((k : ℝ) + 1)⁻¹
  have hseq : Tendsto seq atTop
      (nhdsWithin (fun _ : Fin 2 ↦ (2 : ℝ)) {y : Fin 2 → ℝ | Function.Injective y}) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr fun i ↦ ?_,
      Filter.Eventually.of_forall fun k a b hab ↦ ?_⟩
    · fin_cases i
      · exact tendsto_const_nhds
      · have h1 : Tendsto (fun k : ℕ ↦ (2 : ℝ) + ((k : ℝ) + 1)⁻¹) atTop (nhds (2 + 0)) :=
          tendsto_const_nhds.add
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [add_zero] at h1
        exact h1
    · fin_cases a <;> fin_cases b
      · rfl
      · exfalso
        have hpos : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
        simp only [seq, ↓reduceIte, one_ne_zero] at hab
        linarith
      · exfalso
        have hpos : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
        simp only [seq, one_ne_zero, ↓reduceIte] at hab
        linarith
      · rfl
  exact hne (tendsto_nhds_unique (hlim.comp hseq) (hbad.comp hseq))

end Papers.arxiv_2410_13558
