module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Skandera, Daniel Soskin, "Permanental
   Inequalities for Totally Positive Matrices", arXiv:2406.00963,
   https://arxiv.org/abs/2406.00963v1, DOI: https://doi.org/10.37236/13098. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00963.Defs
public import TauCeti.GroupTheory.Coxeter.Bruhat
public import TauCeti.GroupTheory.Perm.Coxeter
import PaperLib.GroupTheory.Perm.Bruhat
import PaperLib.LinearAlgebra.Permanent.TotallyNonneg

/-!
# Bruhat Order on Permutation Monomials, Total Nonnegativity Order, and Permanent Bounds

Formalizes Theorem 2.4 (`\label{t:DGS}`, Drake–Gerrish–Skandera characterization of totally
nonnegative permutation monomial differences via strong Bruhat order), the total nonnegativity
partial order `\leq_T` on monic monomials in `\mathbb{Z}[x]`, Lemma 2.5 (`\label{eq:monomials}`,
comparability under `\leq_T` implies identical row and column multiset marginals), and
Proposition 3.2 (`\label{p:perminmax}`, diagonal lower and `n!`-scaled upper bounds on the
permanent of a totally nonnegative matrix, together with generalized submatrix and polynomial
counterparts) from `arXiv:2406.00963` (`arXiv:2406.00963v1`).

## Main declarations

* Permutation monomials & Theorem 2.4 (`t:DGS`): `diagPermMonomial`, `permMonomial_sub_mul_swap`,
  `isTotallyNonnegPoly_permMonomial_sub_of_bruhatLE`,
  `isTotallyNonnegPoly_diagPermMonomial_sub_iff`
* Total nonnegativity partial order (`\leq_T`): `MonomialTNNLE`, `MonomialZx`, `MonomialZx.ofExp`,
  `expMonomial_eq_of_monomialTNNLE_antisymm`, `instPartialOrderMonomialZx`
* Multigraded comparability (Lemma 2.5): `marginals_eq_of_monomialTNNLE`,
  `comparable_monomialTNNLE_same_marginals`, `comparable_monomialTNNLE_eq_multisets`,
  `comparable_permMonomial_same_marginals`
* Permanent bounds (Proposition 3.2): `permanent_bounds_of_isTotallyNonneg`,
  `permanent_submatrix_bounds_of_isTotallyNonneg`,
  `isTotallyNonnegPoly_permanent_submatrix_sub_permMonomial`,
  `isTotallyNonnegPoly_factorial_mul_permMonomial_sub_permanent_submatrix`,
  `isTotallyNonnegPoly_permanent_sub_diag`, `isTotallyNonnegPoly_factorial_mul_diag_sub_permanent`,
  `erratum_prop32_proof_ineq_reversed`

## Source correspondence

* `main.tex` (`arXiv:2406.00963v1`):
  - `\label{t:DGS}` (Theorem 2.4, lines 1341–1347) -> `diagPermMonomial`,
    `permMonomial_sub_mul_swap`, `isTotallyNonnegPoly_permMonomial_sub_of_bruhatLE`,
    `isTotallyNonnegPoly_diagPermMonomial_sub_iff`
  - Total nonnegativity order `\leq_T` on monomials (lines 1352–1360) -> `MonomialTNNLE`,
    `MonomialZx`, `expMonomial_eq_of_monomialTNNLE_antisymm`, `instPartialOrderMonomialZx`
  - `\label{eq:monomials}` (Lemma 2.5, lines 1374–1428) -> `marginals_eq_of_monomialTNNLE`,
    `comparable_monomialTNNLE_same_marginals`, `comparable_monomialTNNLE_eq_multisets`,
    `comparable_permMonomial_same_marginals`
  - `\label{p:perminmax}` (Proposition 3.2, lines 1700–1710 & Section 4, lines 2054–2058) ->
    `permanent_bounds_of_isTotallyNonneg`, `permanent_submatrix_bounds_of_isTotallyNonneg`,
    `isTotallyNonnegPoly_permanent_sub_diag`,
    `isTotallyNonnegPoly_factorial_mul_diag_sub_permanent`, `erratum_prop32_proof_ineq_reversed`

## Formalization Notes

* In the proof prose of Proposition 3.2 (`\label{p:perminmax}`, `main.tex` lines 1707–1708,
  `arXiv:2406.00963v1`), `$a_{1, w_1} \cdots a_{n, w_n} > 0$` should read `$\geq 0$` (since `$A$`
  is totally nonnegative, so entries may vanish), and `$a_{1,1} \cdots a_{n,n} \leq
  a_{1, w_1} \cdots a_{n, w_n}$` has a reversed inequality sign
  (`erratum_prop32_proof_ineq_reversed` exhibits a totally positive `2 × 2` matrix refuting it for
  `w = (1, 2)`) and should read `$a_{1, w_1} \cdots a_{n, w_n} \leq a_{1,1} \cdots a_{n,n}$` (by
  Theorem 2.4 applied to `$e \leq w$` in Bruhat order, which yields the stated upper bound
  `$\mathrm{per}(A) \leq n! \cdot a_{1,1} \cdots a_{n,n}$`). The statement of Proposition 3.2
  itself is exact and unaffected.
-/

public section

namespace Papers.arxiv_2406_00963

open scoped Matrix BigOperators

/-! ### 1. Permutation monomials `x^{v, w}` and Theorem 2.4 (Drake–Gerrish–Skandera) -/

/-- Full-matrix permutation monomial `x^{v, w} = ∏ i, X (v i, w i)` corresponding to `M = O = 1^n`
(`OrderHom.id`). -/
noncomputable def diagPermMonomial (R : Type*) [CommSemiring R] {n : ℕ}
    (v w : Equiv.Perm (Fin n)) : MvPolynomial (Fin n × Fin n) R :=
  permMonomial R OrderHom.id OrderHom.id v w
theorem diagPermMonomial_def (R : Type*) [CommSemiring R] {n : ℕ}
    (v w : Equiv.Perm (Fin n)) :
    diagPermMonomial R v w = permMonomial R OrderHom.id OrderHom.id v w := by rfl
@[simp, grind =] theorem evalMatrix_diagPermMonomial {R S : Type*} [CommSemiring R]
    [CommSemiring S] [Algebra R S] {n : ℕ} (A : Matrix (Fin n) (Fin n) S)
    (v w : Equiv.Perm (Fin n)) :
    evalMatrix A (diagPermMonomial R v w) = ∏ i : Fin n, A (v i) (w i) := by
  simp [diagPermMonomial]

private lemma prod_univ_split_two {M : Type*} [CommMonoid M] {r : ℕ} (f : Fin r → M)
    {a b : Fin r} (hab : a ≠ b) :
    (∏ k : Fin r, f k) =
      (f a * f b) * ∏ k ∈ (Finset.univ.erase a).erase b, f k := by
  have ha : a ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ a
  have hb : b ∈ (Finset.univ : Finset (Fin r)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.mul_prod_erase Finset.univ f ha,
    ← Finset.mul_prod_erase (Finset.univ.erase a) f hb, mul_assoc]

/-- **Single Bruhat-step minor factorization**: for any ordered multisets `M, O : Fin r →o Fin n`,
permutation `y : Equiv.Perm (Fin r)`, and indices `a < b`, the difference
`(x_{M, O})^{e, y} - (x_{M, O})^{e, y (a b)}` factors as the `2 × 2` minor on rows `[M a, M b]`
and columns `[O (y a), O (y b)]` times the complementary coordinate product. -/
theorem permMonomial_sub_mul_swap {R : Type*} [CommRing R] {n r : ℕ}
    (M O : Fin r →o Fin n) (y : Equiv.Perm (Fin r)) {a b : Fin r} (hab : a < b) :
    permMonomial R M O 1 y - permMonomial R M O 1 (y * Equiv.swap a b) =
      ((indeterminateMatrix R n).submatrix ![M a, M b] ![O (y a), O (y b)]).det *
        ∏ k ∈ (Finset.univ.erase a).erase b, MvPolynomial.X (M k, O (y k)) := by
  rw [permMonomial_def, permMonomial_def,
    prod_univ_split_two _ hab.ne, prod_univ_split_two _ hab.ne, Matrix.det_fin_two]
  have hrest :
      (∏ k ∈ (Finset.univ.erase a).erase b,
          (MvPolynomial.X (M ((1 : Equiv.Perm (Fin r)) k), O ((y * Equiv.swap a b) k)) :
            MvPolynomial (Fin n × Fin n) R)) =
        ∏ k ∈ (Finset.univ.erase a).erase b, MvPolynomial.X (M k, O (y k)) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
    have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [Equiv.swap_apply_of_ne_of_ne hka hkb]
  have hrest1 :
      (∏ k ∈ (Finset.univ.erase a).erase b,
          (MvPolynomial.X (M ((1 : Equiv.Perm (Fin r)) k), O (y k)) :
            MvPolynomial (Fin n × Fin n) R)) =
        ∏ k ∈ (Finset.univ.erase a).erase b, MvPolynomial.X (M k, O (y k)) := by simp
  rw [hrest, hrest1]
  simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Matrix.submatrix_apply, indeterminateMatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma monotone_vec2 {α : Type*} [Preorder α] {x y : α} (h : x ≤ y) :
    Monotone ![x, y] := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; have hij' : i ≤ j := hij
  match i, j with
  | 0, 0 => exact le_rfl
  | 0, 1 => exact h
  | 1, 0 => omega
  | 1, 1 => exact le_rfl
  | _ + 2, _ => omega
  | _, _ + 2 => omega

/-- If `v ≤ w` in strong Bruhat order on `Equiv.Perm (Fin r)`, then for any ordered multisets
`M, O : Fin r →o Fin n`, the monomial difference `(x_{M, O})^{e, v} - (x_{M, O})^{e, w}` is a
totally nonnegative polynomial. -/
theorem isTotallyNonnegPoly_permMonomial_sub_of_bruhatLE {n r : ℕ}
    (M O : Fin r →o Fin n) {v w : Equiv.Perm (Fin r)}
    (hvw : (TauCeti.permCoxeterSystem r).BruhatLE v w) :
    IsTotallyNonnegPoly (permMonomial ℤ M O 1 v - permMonomial ℤ M O 1 w) := by
  rw [CoxeterSystem.bruhatLE_iff_reflTransGen] at hvw
  induction hvw with
  | refl => rw [sub_self]; exact isTotallyNonnegPoly_zero
  | @tail u u' _ hstep ih =>
    obtain ⟨a, b, hab, huab, rfl⟩ := Equiv.Perm.bruhatStep_permCoxeterSystem_iff.mp hstep
    have hsplit : permMonomial ℤ M O 1 v - permMonomial ℤ M O 1 (u * Equiv.swap a b) =
        (permMonomial ℤ M O 1 v - permMonomial ℤ M O 1 u) +
          (permMonomial ℤ M O 1 u - permMonomial ℤ M O 1 (u * Equiv.swap a b)) := by ring
    rw [hsplit]; refine ih.add ?_; rw [permMonomial_sub_mul_swap M O u hab]
    exact (isTotallyNonnegPoly_det_submatrix_monotone (monotone_vec2 (M.monotone hab.le))
      (monotone_vec2 (O.monotone huab.le))).mul
      (IsTotallyNonnegPoly.prod _ fun _ _ ↦ isTotallyNonnegPoly_X _)

private lemma evalMatrix_stepMatrix_diagPermMonomial {n : ℕ} (a b : Fin n) (t : ℝ)
    (u : Equiv.Perm (Fin n)) :
    evalMatrix (stepMatrix a b t) (diagPermMonomial ℤ 1 u) =
      t ^ (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ u i ≤ b).card := by
  simp only [evalMatrix_diagPermMonomial, Equiv.Perm.coe_one, id_eq, stepMatrix_apply,
    ← Finset.prod_filter, Finset.prod_const]

/-- Drake–Gerrish–Skandera Bruhat criterion: for permutations `v, w ∈ Equiv.Perm (Fin n)`, the
polynomial `x^{e, v} - x^{e, w}` is totally nonnegative if and only if `v ≤ w` in strong Bruhat
order on `Equiv.Perm (Fin n)`. -/
theorem isTotallyNonnegPoly_diagPermMonomial_sub_iff {n : ℕ}
    (v w : Equiv.Perm (Fin n)) :
    IsTotallyNonnegPoly (diagPermMonomial ℤ 1 v - diagPermMonomial ℤ 1 w) ↔
      (TauCeti.permCoxeterSystem n).BruhatLE v w := by
  refine ⟨fun h ↦ (Equiv.Perm.bruhatLE_permCoxeterSystem_iff_rank_ge v w).mpr fun a b ↦ ?_,
    fun hvw ↦ isTotallyNonnegPoly_permMonomial_sub_of_bruhatLE OrderHom.id OrderHom.id hvw⟩
  rw [isTotallyNonnegPoly_iff] at h
  have hstep := h (stepMatrix a b 2) (isTotallyNonneg_stepMatrix_of_one_le a b (by norm_num))
  rw [map_sub, sub_nonneg, evalMatrix_stepMatrix_diagPermMonomial,
    evalMatrix_stepMatrix_diagPermMonomial] at hstep
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hstep

/-! ### 2. Total nonnegativity partial order `≤_T` on monic monomials in `ℤ[x]` -/

/-- The **total nonnegativity relation** `f ≤_T g` on polynomials in `ℤ[x]`, defined by requiring
`g - f` to be a totally nonnegative polynomial. -/
def MonomialTNNLE {n : ℕ} (f g : MvPolynomial (Fin n × Fin n) ℤ) : Prop :=
  IsTotallyNonnegPoly (g - f)
theorem monomialTNNLE_def {n : ℕ} (f g : MvPolynomial (Fin n × Fin n) ℤ) :
    MonomialTNNLE f g ↔ IsTotallyNonnegPoly (g - f) := Iff.rfl
@[simp, grind =] theorem monomialTNNLE_iff {n : ℕ} (f g : MvPolynomial (Fin n × Fin n) ℤ) :
    MonomialTNNLE f g ↔ IsTotallyNonnegPoly (g - f) := Iff.rfl

/-- `MonomialTNNLE` is reflexive. -/
@[refl] theorem monomialTNNLE_refl {n : ℕ} (f : MvPolynomial (Fin n × Fin n) ℤ) :
    MonomialTNNLE f f := by
  rw [monomialTNNLE_iff, sub_self]; exact isTotallyNonnegPoly_zero

/-- `MonomialTNNLE` is transitive. -/
theorem MonomialTNNLE.trans {n : ℕ} {f g h : MvPolynomial (Fin n × Fin n) ℤ}
    (hfg : MonomialTNNLE f g) (hgh : MonomialTNNLE g h) : MonomialTNNLE f h := by
  rw [monomialTNNLE_iff] at hfg hgh ⊢
  have hsplit : h - f = (h - g) + (g - f) := by ring
  rw [hsplit]; exact hgh.add hfg

/-- Restating `isTotallyNonnegPoly_permMonomial_sub_of_bruhatLE` in `MonomialTNNLE` order: Bruhat
order `v ≤ w` implies `(x_{M, O})^{e, w} ≤_T (x_{M, O})^{e, v}`. -/
theorem monomialTNNLE_permMonomial_of_bruhatLE {n r : ℕ} (M O : Fin r →o Fin n)
    {v w : Equiv.Perm (Fin r)} (hvw : (TauCeti.permCoxeterSystem r).BruhatLE v w) :
    MonomialTNNLE (permMonomial ℤ M O 1 w) (permMonomial ℤ M O 1 v) :=
  isTotallyNonnegPoly_permMonomial_sub_of_bruhatLE M O hvw

/-- Order-reversing characterization on full permutation monomials: `x^{e, w} ≤_T x^{e, v}` iff
`v ≤ w` in strong Bruhat order on `Equiv.Perm (Fin n)`. -/
theorem monomialTNNLE_diagPermMonomial_iff {n : ℕ} (v w : Equiv.Perm (Fin n)) :
    MonomialTNNLE (diagPermMonomial ℤ 1 w) (diagPermMonomial ℤ 1 v) ↔
      (TauCeti.permCoxeterSystem n).BruhatLE v w :=
  isTotallyNonnegPoly_diagPermMonomial_sub_iff v w

/-- Carrier of monic monomials `∏ i, ∏ j, x_{i, j}^{c_{i, j}}` in `ℤ[x_{1,1}, …, x_{n,n}]`. -/
@[expose] def MonomialZx (n : ℕ) : Type :=
  {f : MvPolynomial (Fin n × Fin n) ℤ // ∃ C : Matrix (Fin n) (Fin n) ℕ, f = expMonomial ℤ C}
theorem monomialZx_def (n : ℕ) :
    MonomialZx n =
      {f : MvPolynomial (Fin n × Fin n) ℤ //
        ∃ C : Matrix (Fin n) (Fin n) ℕ, f = expMonomial ℤ C} := by rfl
@[ext] theorem MonomialZx.ext {n : ℕ} {f g : MonomialZx n} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- Construct a monic monomial in `MonomialZx n` from its exponent matrix `C`. -/
noncomputable def MonomialZx.ofExp {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ) : MonomialZx n :=
  ⟨expMonomial ℤ C, C, rfl⟩
theorem MonomialZx.ofExp_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ) :
    MonomialZx.ofExp C = ⟨expMonomial ℤ C, C, rfl⟩ := by rfl
@[simp, grind =] theorem MonomialZx.val_ofExp {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ) :
    (MonomialZx.ofExp C).1 = expMonomial ℤ C := by rfl

/-- **Antisymmetry of `≤_T` on monic monomials**: if `expMonomial ℤ C ≤_T expMonomial ℤ D` and
`expMonomial ℤ D ≤_T expMonomial ℤ C`, then `C = D`. -/
theorem expMonomial_eq_of_monomialTNNLE_antisymm {n : ℕ} {C D : Matrix (Fin n) (Fin n) ℕ}
    (hCD : MonomialTNNLE (expMonomial ℤ C) (expMonomial ℤ D))
    (hDC : MonomialTNNLE (expMonomial ℤ D) (expMonomial ℤ C)) : C = D := by
  rw [monomialTNNLE_iff, isTotallyNonnegPoly_iff] at hCD hDC
  refine prefixSum_injective ?_; ext k l
  have h1 := hCD (stepMatrix k l 2) (isTotallyNonneg_stepMatrix_of_one_le k l (by norm_num))
  have h2 := hDC (stepMatrix k l 2) (isTotallyNonneg_stepMatrix_of_one_le k l (by norm_num))
  rw [map_sub, sub_nonneg, evalMatrix_expMonomial_stepMatrix,
    evalMatrix_expMonomial_stepMatrix] at h1 h2
  exact le_antisymm
    ((pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h1)
    ((pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2)

/-- The **total nonnegativity partial order** `≤_T` on monic monomials `MonomialZx n`. -/
instance instPartialOrderMonomialZx (n : ℕ) : PartialOrder (MonomialZx n) where
  le f g := MonomialTNNLE f.1 g.1
  le_refl f := monomialTNNLE_refl f.1
  le_trans _ _ _ hfg hgh := hfg.trans hgh
  le_antisymm f g hfg hgf := by
    rcases f with ⟨_, C, rfl⟩; rcases g with ⟨_, D, rfl⟩
    exact Subtype.ext (congrArg (expMonomial ℤ)
      (expMonomial_eq_of_monomialTNNLE_antisymm hfg hgf))

/-- Ordering characterization on `MonomialZx n` via `MonomialTNNLE`. -/
@[simp, grind =] theorem monomialZx_le_iff {n : ℕ} (f g : MonomialZx n) :
    f ≤ g ↔ MonomialTNNLE f.1 g.1 := Iff.rfl

/-! ### 3. Lemma 2.5: Comparability in `≤_T` preserves multigraded components -/

private lemma le_of_half_pow_le {a b : ℕ} (h : (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ b) : b ≤ a := by
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (a + b) := by positivity
  have hmul := mul_le_mul_of_nonneg_right h hpos
  have hlhs : (1 / 2 : ℝ) ^ a * (2 : ℝ) ^ (a + b) = (2 : ℝ) ^ b := by
    rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
  have hrhs : (1 / 2 : ℝ) ^ b * (2 : ℝ) ^ (a + b) = (2 : ℝ) ^ a := by
    rw [add_comm, pow_add, ← mul_assoc, ← mul_pow]; norm_num
  rw [hlhs, hrhs] at hmul
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hmul

private lemma prefixSum_eq_of_stepMatrix_both {n : ℕ} {C D : Matrix (Fin n) (Fin n) ℕ}
    (h : MonomialTNNLE (expMonomial ℤ C) (expMonomial ℤ D)) {k l : Fin n}
    (h2 : (stepMatrix k l 2).IsTotallyNonneg)
    (hhalf : (stepMatrix k l (1 / 2)).IsTotallyNonneg) :
    prefixSum C k l = prefixSum D k l := by
  rw [monomialTNNLE_iff, isTotallyNonnegPoly_iff] at h
  have heval2 := h (stepMatrix k l 2) h2
  have hevalHalf := h (stepMatrix k l (1 / 2)) hhalf
  rw [map_sub, sub_nonneg, evalMatrix_expMonomial_stepMatrix,
    evalMatrix_expMonomial_stepMatrix] at heval2 hevalHalf
  exact le_antisymm
    ((pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp heval2)
    (le_of_half_pow_le hevalHalf)

private lemma sum_Iic_eq_add_sum_Iio {n : ℕ} (f : Fin n → ℕ) (k : Fin n) :
    ∑ i ∈ Finset.Iic k, f i = f k + ∑ i ∈ Finset.Iio k, f i := by
  have hmem : k ∉ Finset.Iio k := by simp
  have hins : Finset.Iic k = insert k (Finset.Iio k) := by
    ext i; simp [le_iff_eq_or_lt]
  rw [hins, Finset.sum_insert hmem]

private lemma eq_of_least_index_sum_Iic {n : ℕ} {α α' : Fin n → ℕ}
    (h : ∀ k : Fin n, ∑ i ∈ Finset.Iic k, α i = ∑ i ∈ Finset.Iic k, α' i) :
    ∀ i : Fin n, α i = α' i := by
  intro i₀; by_contra hne
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ α i ≠ α' i
  have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hne⟩⟩
  let k : Fin n := S.min' hS
  have hprev : (∑ i ∈ Finset.Iio k, α i) = ∑ i ∈ Finset.Iio k, α' i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hnotmem : i ∉ S := fun him ↦
      not_le_of_gt (Finset.mem_Iio.mp hi) (Finset.min'_le S i him)
    simpa [S] using hnotmem
  have hk := h k
  rw [sum_Iic_eq_add_sum_Iio α k, sum_Iic_eq_add_sum_Iio α' k, hprev] at hk
  exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2 (Nat.add_right_cancel hk)

/-- If `expMonomial ℤ C ≤_T expMonomial ℤ D`, then `C` and `D` have identical row sums and
identical column sums, proved by evaluating at `E^{k, n}(t)` and `E^{n, l}(t)` at the least index
where the marginals would differ for `t = 2 > 1` and `t = 1 / 2 < 1`. -/
theorem marginals_eq_of_monomialTNNLE {n : ℕ} {C D : Matrix (Fin n) (Fin n) ℕ}
    (h : MonomialTNNLE (expMonomial ℤ C) (expMonomial ℤ D)) :
    (∀ i : Fin n, ∑ j : Fin n, C i j = ∑ j : Fin n, D i j) ∧
      (∀ j : Fin n, ∑ i : Fin n, C i j = ∑ i : Fin n, D i j) := by
  refine ⟨eq_of_least_index_sum_Iic fun k ↦ ?_, eq_of_least_index_sum_Iic fun l ↦ ?_⟩
  · let top : Fin n := ⟨n - 1, by have := k.isLt; omega⟩
    have htop : ∀ j : Fin n, j ≤ top := fun j ↦
      Fin.le_def.mpr (by dsimp only [top]; have := j.isLt; omega)
    have hIic_top : Finset.Iic top = Finset.univ := by ext j; simp [htop j]
    have hpref := prefixSum_eq_of_stepMatrix_both h
      (isTotallyNonneg_stepMatrix_of_col_top k htop (by norm_num))
      (isTotallyNonneg_stepMatrix_of_col_top k htop (by norm_num))
    rwa [prefixSum_apply, prefixSum_apply, hIic_top] at hpref
  · let top : Fin n := ⟨n - 1, by have := l.isLt; omega⟩
    have htop : ∀ i : Fin n, i ≤ top := fun i ↦
      Fin.le_def.mpr (by dsimp only [top]; have := i.isLt; omega)
    have hIic_top : Finset.Iic top = Finset.univ := by ext i; simp [htop i]
    have hpref := prefixSum_eq_of_stepMatrix_both h
      (isTotallyNonneg_stepMatrix_of_row_top htop l (by norm_num))
      (isTotallyNonneg_stepMatrix_of_row_top htop l (by norm_num))
    have hswap (M : Matrix (Fin n) (Fin n) ℕ) :
        (∑ i' : Fin n, ∑ j' ∈ Finset.Iic l, M i' j') =
          ∑ j' ∈ Finset.Iic l, ∑ i' : Fin n, M i' j' := Finset.sum_comm
    rwa [prefixSum_apply, prefixSum_apply, hIic_top, hswap C, hswap D] at hpref

/-- If two monic monomials `expMonomial ℤ C ∈ A_{M₁, O₁}` and `expMonomial ℤ D ∈ A_{M₂, O₂}` are
comparable in the total nonnegativity order `≤_T`, then they belong to the same multigraded
component (`r₁ = r₂`, `M₁ ≍ M₂`, and `O₁ ≍ O₂`). -/
theorem comparable_monomialTNNLE_same_marginals {n r₁ r₂ : ℕ}
    {M₁ O₁ : Fin r₁ →o Fin n} {M₂ O₂ : Fin r₂ →o Fin n}
    {C D : Matrix (Fin n) (Fin n) ℕ}
    (hC : HasMarginals M₁ O₁ C) (hD : HasMarginals M₂ O₂ D)
    (hcomp : MonomialTNNLE (expMonomial ℤ C) (expMonomial ℤ D) ∨
      MonomialTNNLE (expMonomial ℤ D) (expMonomial ℤ C)) :
    r₁ = r₂ ∧ HEq M₁ M₂ ∧ HEq O₁ O₂ := by
  obtain ⟨hC1, hC2⟩ := (hasMarginals_iff M₁ O₁ C).mp hC
  have hmarg : HasMarginals M₁ O₁ D := by
    rw [hasMarginals_iff]
    rcases hcomp with hCD | hDC
    · obtain ⟨hrow, hcol⟩ := marginals_eq_of_monomialTNNLE hCD
      exact ⟨fun i ↦ (hrow i).symm.trans (hC1 i), fun j ↦ (hcol j).symm.trans (hC2 j)⟩
    · obtain ⟨hrow, hcol⟩ := marginals_eq_of_monomialTNNLE hDC
      exact ⟨fun i ↦ (hrow i).trans (hC1 i), fun j ↦ (hcol j).trans (hC2 j)⟩
  have hr : r₁ = r₂ := eq_size_of_hasMarginals hmarg hD
  subst hr; obtain ⟨hM, hO⟩ := eq_of_hasMarginals hmarg hD
  exact ⟨rfl, heq_of_eq hM, heq_of_eq hO⟩

/-- Comparable monic monomials of fixed degree `r` in `A_{M₁, O₁}` and `A_{M₂, O₂}` satisfy
`M₁ = M₂` and `O₁ = O₂`. -/
theorem comparable_monomialTNNLE_eq_multisets {n r : ℕ}
    {M₁ O₁ M₂ O₂ : Fin r →o Fin n} {C D : Matrix (Fin n) (Fin n) ℕ}
    (hC : HasMarginals M₁ O₁ C) (hD : HasMarginals M₂ O₂ D)
    (hcomp : MonomialTNNLE (expMonomial ℤ C) (expMonomial ℤ D) ∨
      MonomialTNNLE (expMonomial ℤ D) (expMonomial ℤ C)) :
    M₁ = M₂ ∧ O₁ = O₂ := by
  obtain ⟨_, hM, hO⟩ := comparable_monomialTNNLE_same_marginals hC hD hcomp
  exact ⟨eq_of_heq hM, eq_of_heq hO⟩

/-- Two generalized permutation monomials `(x_{M₁, O₁})^{v₁, w₁}` and `(x_{M₂, O₂})^{v₂, w₂}` are
comparable in `≤_T` only if their row and column multisets coincide. -/
theorem comparable_permMonomial_same_marginals {n r₁ r₂ : ℕ}
    {M₁ O₁ : Fin r₁ →o Fin n} {M₂ O₂ : Fin r₂ →o Fin n}
    (v₁ w₁ : Equiv.Perm (Fin r₁)) (v₂ w₂ : Equiv.Perm (Fin r₂))
    (hcomp : MonomialTNNLE (permMonomial ℤ M₁ O₁ v₁ w₁) (permMonomial ℤ M₂ O₂ v₂ w₂) ∨
      MonomialTNNLE (permMonomial ℤ M₂ O₂ v₂ w₂) (permMonomial ℤ M₁ O₁ v₁ w₁)) :
    r₁ = r₂ ∧ HEq M₁ M₂ ∧ HEq O₁ O₂ := by
  rw [permMonomial_eq_expMonomial, permMonomial_eq_expMonomial] at hcomp
  exact comparable_monomialTNNLE_same_marginals (hasMarginals_expMatrixOfPerm M₁ O₁ v₁ w₁)
    (hasMarginals_expMatrixOfPerm M₂ O₂ v₂ w₂) hcomp

/-! ### 4. Permanent bounds on totally nonnegative matrices and polynomials -/

/-- For any ordered multisets `M, O : Fin r →o Fin n`, the polynomial
`perm(x_{M, O}) - (x_{M, O})^{e, e}` is totally nonnegative. -/
theorem isTotallyNonnegPoly_permanent_submatrix_sub_permMonomial {n r : ℕ}
    (M O : Fin r →o Fin n) :
    IsTotallyNonnegPoly
      (((indeterminateMatrix ℤ n).submatrix M O).permanent - permMonomial ℤ M O 1 1) := by
  rw [permanent_indeterminateMatrix_submatrix]
  have hmem : (1 : Equiv.Perm (Fin r)) ∈ (Finset.univ : Finset (Equiv.Perm (Fin r))) :=
    Finset.mem_univ 1
  rw [← Finset.add_sum_erase Finset.univ (fun σ ↦ permMonomial ℤ M O σ 1) hmem,
    add_sub_cancel_left]
  refine IsTotallyNonnegPoly.sum _ fun σ _ ↦ ?_
  rw [permMonomial_def]; exact IsTotallyNonnegPoly.prod _ fun _ _ ↦ isTotallyNonnegPoly_X _

/-- For any ordered multisets `M, O : Fin r →o Fin n`, the polynomial
`r! · (x_{M, O})^{e, e} - perm(x_{M, O})` is totally nonnegative. -/
theorem isTotallyNonnegPoly_factorial_mul_permMonomial_sub_permanent_submatrix {n r : ℕ}
    (M O : Fin r →o Fin n) :
    IsTotallyNonnegPoly
      (MvPolynomial.C (r.factorial : ℤ) * permMonomial ℤ M O 1 1 -
        ((indeterminateMatrix ℤ n).submatrix M O).permanent) := by
  have hperm : ((indeterminateMatrix ℤ n).submatrix M O).permanent =
      ∑ σ : Equiv.Perm (Fin r), permMonomial ℤ M O 1 σ⁻¹ := by
    rw [permanent_indeterminateMatrix_submatrix]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [permMonomial_def, permMonomial_def,
      ← Equiv.prod_comp σ⁻¹ (fun k ↦ MvPolynomial.X (M (σ k), O ((1 : Equiv.Perm (Fin r)) k)))]
    simp
  have hfact : MvPolynomial.C (r.factorial : ℤ) * permMonomial ℤ M O 1 1 =
      ∑ _σ : Equiv.Perm (Fin r), permMonomial ℤ M O 1 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    simp
  rw [hperm, hfact, ← Finset.sum_sub_distrib]
  exact IsTotallyNonnegPoly.sum _ fun σ _ ↦
    isTotallyNonnegPoly_permMonomial_sub_of_bruhatLE M O
      ((TauCeti.permCoxeterSystem r).one_bruhatLE σ⁻¹)

/-- Polynomial permanent lower bound: `perm(x) - x_{1,1} ⋯ x_{n,n}` is a totally nonnegative
polynomial. -/
theorem isTotallyNonnegPoly_permanent_sub_diag (n : ℕ) :
    IsTotallyNonnegPoly
      ((indeterminateMatrix ℤ n).permanent - diagPermMonomial ℤ (n := n) 1 1) := by
  simpa [diagPermMonomial] using
    isTotallyNonnegPoly_permanent_submatrix_sub_permMonomial
      (OrderHom.id : Fin n →o Fin n) OrderHom.id

/-- Polynomial permanent upper bound: `n! · x_{1,1} ⋯ x_{n,n} - perm(x)` is a totally nonnegative
polynomial. -/
theorem isTotallyNonnegPoly_factorial_mul_diag_sub_permanent (n : ℕ) :
    IsTotallyNonnegPoly
      (MvPolynomial.C (n.factorial : ℤ) * diagPermMonomial ℤ (n := n) 1 1 -
        (indeterminateMatrix ℤ n).permanent) := by
  simpa [diagPermMonomial] using
    isTotallyNonnegPoly_factorial_mul_permMonomial_sub_permanent_submatrix
      (OrderHom.id : Fin n →o Fin n) OrderHom.id

/-- For any `n × n` real totally nonnegative matrix `A`, its permanent satisfies
`∏ i, A i i ≤ A.permanent ≤ n! * ∏ i, A i i`. -/
theorem permanent_bounds_of_isTotallyNonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyNonneg) :
    (∏ i : Fin n, A i i) ≤ A.permanent ∧
      A.permanent ≤ (n.factorial : ℝ) * ∏ i : Fin n, A i i := by
  refine ⟨hA.prod_diag_le_permanent, ?_⟩
  have hpoly := (isTotallyNonnegPoly_iff _).mp
    (isTotallyNonnegPoly_factorial_mul_diag_sub_permanent n) A hA
  have hperm_eval : evalMatrix A ((indeterminateMatrix ℤ n).permanent) = A.permanent := by
    simpa using evalMatrix_permanent_submatrix (R := ℤ) A id id
  rw [map_sub, map_mul, evalMatrix_C, evalMatrix_diagPermMonomial, hperm_eval,
    sub_nonneg] at hpoly
  simpa using hpoly

/-- For any `n × n` real totally nonnegative matrix `A` and ordered multisets
`M, O : Fin r →o Fin n`, `∏ k, A (M k) (O k) ≤ (A.submatrix M O).permanent ≤
r! * ∏ k, A (M k) (O k)`. -/
theorem permanent_submatrix_bounds_of_isTotallyNonneg {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyNonneg) (M O : Fin r →o Fin n) :
    (∏ k : Fin r, A (M k) (O k)) ≤ (A.submatrix M O).permanent ∧
      (A.submatrix M O).permanent ≤ (r.factorial : ℝ) * ∏ k : Fin r, A (M k) (O k) :=
  permanent_bounds_of_isTotallyNonneg (isTotallyNonneg_submatrix_monotone hA M O)

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness on `Fin 2`: `x_{0,0} x_{1,1} - x_{0,1} x_{1,0}` is totally nonnegative
while `x_{0,1} x_{1,0} - x_{0,0} x_{1,1}` is not. -/
theorem diagPermMonomial_finTwo_witness :
    IsTotallyNonnegPoly
        (diagPermMonomial ℤ (n := 2) 1 1 - diagPermMonomial ℤ 1 (Equiv.swap 0 1)) ∧
      ¬ IsTotallyNonnegPoly
        (diagPermMonomial ℤ (n := 2) 1 (Equiv.swap 0 1) - diagPermMonomial ℤ 1 1) := by
  rw [isTotallyNonnegPoly_diagPermMonomial_sub_iff, isTotallyNonnegPoly_diagPermMonomial_sub_iff,
    CoxeterSystem.bruhatLE_one_iff]
  exact ⟨(TauCeti.permCoxeterSystem 2).one_bruhatLE _, by decide⟩

/-- Every totally positive `2 × 2` matrix satisfies `A 0 1 * A 1 0 < A 0 0 * A 1 1`, refuting the
reversed inequality `A 0 0 * A 1 1 ≤ A 0 1 * A 1 0` for `w = swap 0 1` on `TP_2`. -/
theorem erratum_prop32_proof_ineq_reversed :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsTotallyPositive ∧
      ¬ (A 0 0 * A 1 1 ≤ A 0 1 * A 1 0) := by
  obtain ⟨A, hA, _⟩ := Matrix.exists_isTotallyPositive_finTwo
  exact ⟨A, hA, not_le_of_gt (hA.pairMinor_pos (by decide) (by decide))⟩

/-- Upper-bound sharpness witness: the `n × n` all-ones matrix is totally nonnegative and attains
`A.permanent = n! * ∏ i, A i i` for every `n`. -/
theorem permanent_upper_bound_sharp_allOnes (n : ℕ) :
    let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
    J.IsTotallyNonneg ∧ J.permanent = (n.factorial : ℝ) * ∏ i : Fin n, J i i := by
  intro J
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · intro m rows _ _ _
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · exact Fin.elim0 (rows ⟨0, hm⟩)
    · have hJ : J = stepMatrix ⟨0, hn⟩ ⟨0, hn⟩ 1 := by ext i j; simp [J]
      rw [hJ]
      exact isTotallyNonneg_stepMatrix_of_one_le _ _ le_rfl
  · simp [J, Matrix.permanent, Fintype.card_perm]

end Papers.arxiv_2406_00963
