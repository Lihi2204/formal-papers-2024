module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Kölsch, Lucas Krompholz, Gohar M.
   Kyureghyan, "Factorization and irreducibility of composed products", arXiv:2402.14613 (v1),
   https://arxiv.org/abs/2402.14613v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2402_14613.PhiCore

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linearized Coefficient-Polynomial Criteria and Cyclic-Shift Matrix Tests

Subsection 4.1 of Kölsch, Krompholz, and Kyureghyan (*Factorization and irreducibility of composed
products*, `arXiv:2402.14613v1`): conjugate cancellation on normal elements for bilinear
$\phi$-products via $q$-linearized coefficient polynomials, cyclic-shift Frobenius matrices, and
small-degree $q$-polynomials.

## Main declarations

- `bilinearQPoly`, `colQPoly`, `rowQPoly`: bilinear $q$-polynomial $\sum c_{ij} X^{q^i} Y^{q^j}$
  and its column/row $q$-polynomials.
- `bilinear_conjugateCancellation_normalElements_tfae`,
  `satisfiesConjugateCancellation_normalElements_iff_exists`,
  `satisfiesConjugateCancellation_normalElements_iff_forall`.
- `bilinearQPoly_conjugateCancellation_normalElements_tfae`,
  `satisfiesConjugateCancellation_bilinearQPoly_iff_exists`,
  `satisfiesConjugateCancellation_bilinearQPoly_iff_forall`: column/row $q$-polynomial corollary.
- `cyclicShiftMatrix`, `toMatrix_frobeniusLinearMap_normalBasis`,
  `satisfiesConjugateCancellation_bilinearQPoly_iff_cyclicShiftMatrix`,
  `satisfiesConjugateCancellation_bilinearQPoly_iff_cyclicShiftMatrix_prime`.
- `aeval_mem_primitiveElements_of_isQLinearized`,
  `aeval_mem_primitiveElements_of_isQLinearized_of_largest_proper_dvd`,
  `satisfiesConjugateCancellation_bilinearQPoly_of_exists_natDegree_lt`,
  and `linearized_zero_poly_counterexample`.

## Source correspondence

- `conjugate-cancellation.tex` lines 788–853.

## Formalization Notes

- Theorem 4.2 (, `conjugate-cancellation.tex:846–848`) omits $\psi \neq 0$;
  `linearized_zero_poly_counterexample` exhibits $\psi = 0$ at $(q, m) = (2, 2)$, and the formal
  theorems supply the repaired nonzero hypotheses. See `README.md#formalization-notes` Item 5.
-/

public section

open scoped IntermediateField Polynomial Polynomial.Bivariate
open Polynomial

namespace Papers.arxiv_2402_14613

/-! ### 1. Bilinear $q$-Polynomials and Column/Row Decompositions -/

section BilinearQPoly

variable (F : Type*) [Field F] {m n : ℕ}

/-- The $j$-th column $q$-polynomial $\sum_{i=0}^{m-1} c_{ij} X^{q^i} \in F[X]$ of `C`. -/
noncomputable def colQPoly (C : Matrix (Fin m) (Fin n) F) (j : Fin n) : F[X] :=
  ∑ i : Fin m, Polynomial.C (C i j) * Polynomial.X ^ Nat.card F ^ (i : ℕ)

/-- Definitional unfolding of `colQPoly`. -/
theorem colQPoly_def (C : Matrix (Fin m) (Fin n) F) (j : Fin n) :
    colQPoly F C j = ∑ i : Fin m, Polynomial.C (C i j) * X ^ Nat.card F ^ (i : ℕ) := by rfl

/-- The $i$-th row $q$-polynomial $\sum_{j=0}^{n-1} c_{ij} X^{q^j} \in F[X]$ of `C`. -/
noncomputable def rowQPoly (C : Matrix (Fin m) (Fin n) F) (i : Fin m) : F[X] :=
  ∑ j : Fin n, Polynomial.C (C i j) * Polynomial.X ^ Nat.card F ^ (j : ℕ)

/-- Definitional unfolding of `rowQPoly`. -/
theorem rowQPoly_def (C : Matrix (Fin m) (Fin n) F) (i : Fin m) :
    rowQPoly F C i = ∑ j : Fin n, Polynomial.C (C i j) * X ^ Nat.card F ^ (j : ℕ) := by rfl

/-- Row $q$-polynomials of `C` coincide with column $q$-polynomials of `C.transpose`. -/
theorem rowQPoly_eq_colQPoly_transpose (C : Matrix (Fin m) (Fin n) F) (i : Fin m) :
    rowQPoly F C i = colQPoly F C.transpose i := by rfl

/-- The bilinear $q$-polynomial $\sum_{i=0}^{m-1} \sum_{j=0}^{n-1} c_{ij} X^{q^i} Y^{q^j}$ in
`F[X][Y]` associated to `C : Matrix (Fin m) (Fin n) F` (`q = Nat.card F`). -/
noncomputable def bilinearQPoly (C : Matrix (Fin m) (Fin n) F) : F[X][Y] :=
  ∑ i : Fin m, ∑ j : Fin n,
    Polynomial.C (Polynomial.C (C i j) * Polynomial.X ^ Nat.card F ^ (i : ℕ)) *
      (Polynomial.X : F[X][Y]) ^ Nat.card F ^ (j : ℕ)

/-- Definitional unfolding of `bilinearQPoly`. -/
theorem bilinearQPoly_def (C : Matrix (Fin m) (Fin n) F) :
    bilinearQPoly F C = ∑ i : Fin m, ∑ j : Fin n,
      Polynomial.C (Polynomial.C (C i j) * Polynomial.X ^ Nat.card F ^ (i : ℕ)) *
        (Polynomial.X : F[X][Y]) ^ Nat.card F ^ (j : ℕ) := by rfl

/-- Column decomposition $\sum_{j=0}^{n-1} \psi_j(X) Y^{q^j}$ of `bilinearQPoly F C`. -/
theorem bilinearQPoly_eq_bivariateTensorSum_col (C : Matrix (Fin m) (Fin n) F) :
    bilinearQPoly F C = bivariateTensorSum (colQPoly F C)
      (fun j : Fin n ↦ (Polynomial.X : F[X]) ^ Nat.card F ^ (j : ℕ)) := by
  rw [bilinearQPoly_def, bivariateTensorSum_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [colQPoly_def, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.map_pow, Polynomial.map_X]

/-- Row decomposition $\sum_{i=0}^{m-1} X^{q^i} \chi_i(Y)$ of `bilinearQPoly F C`. -/
theorem bilinearQPoly_eq_bivariateTensorSum_row (C : Matrix (Fin m) (Fin n) F) :
    bilinearQPoly F C = bivariateTensorSum
      (fun i : Fin m ↦ (Polynomial.X : F[X]) ^ Nat.card F ^ (i : ℕ)) (rowQPoly F C) := by
  rw [bilinearQPoly_def, bivariateTensorSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rowQPoly_def, Polynomial.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    ← mul_assoc, ← Polynomial.C_mul, mul_comm (Polynomial.X ^ Nat.card F ^ (i : ℕ))]

/-- Every column polynomial `colQPoly F C j` is `Nat.card F`-linearized. -/
theorem isQLinearized_colQPoly (C : Matrix (Fin m) (Fin n) F) (j : Fin n) :
    (colQPoly F C j).IsQLinearized (Nat.card F) := by
  rw [colQPoly_def, ← Polynomial.mem_qLinearizedSubmodule]
  exact Submodule.sum_mem _ fun i _ ↦ Polynomial.IsQLinearized.C_mul_X_pow (Nat.card F) i (C i j)

/-- Every row polynomial `rowQPoly F C i` is `Nat.card F`-linearized. -/
theorem isQLinearized_rowQPoly (C : Matrix (Fin m) (Fin n) F) (i : Fin m) :
    (rowQPoly F C i).IsQLinearized (Nat.card F) :=
  isQLinearized_colQPoly F C.transpose i

/-- Every column polynomial `colQPoly F C j` has `natDegree < Nat.card F ^ m`. -/
theorem natDegree_colQPoly_lt [Finite F] (C : Matrix (Fin m) (Fin n) F) (j : Fin n) :
    (colQPoly F C j).natDegree < Nat.card F ^ m := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hpos : 0 < Nat.card F ^ m := pow_pos (zero_lt_one.trans hq) m
  have hsum : ∀ s : Finset (Fin m),
      (∑ i ∈ s, Polynomial.C (C i j) * X ^ Nat.card F ^ (i : ℕ)).natDegree < Nat.card F ^ m := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Polynomial.natDegree_zero]; exact hpos
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt
        ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt
          ((Nat.pow_lt_pow_iff_right hq).mpr i.2)) ih)
  exact hsum Finset.univ

/-- Every row polynomial `rowQPoly F C i` has `natDegree < Nat.card F ^ n`. -/
theorem natDegree_rowQPoly_lt [Finite F] (C : Matrix (Fin m) (Fin n) F) (i : Fin m) :
    (rowQPoly F C i).natDegree < Nat.card F ^ n :=
  natDegree_colQPoly_lt F C.transpose i

end BilinearQPoly

/-- Evaluation of the $j$-th column $q$-polynomial `colQPoly F C j` at `α : K`. -/
@[simp]
theorem aeval_colQPoly {F K : Type*} [Field F] [Field K] [Algebra F K] {m n : ℕ}
    (C : Matrix (Fin m) (Fin n) F) (j : Fin n) (α : K) :
    aeval α (colQPoly F C j) = ∑ i : Fin m, algebraMap F K (C i j) * α ^ Nat.card F ^ (i : ℕ) := by
  rw [colQPoly_def, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Evaluation of the $i$-th row $q$-polynomial `rowQPoly F C i` at `β : K`. -/
@[simp]
theorem aeval_rowQPoly {F K : Type*} [Field F] [Field K] [Algebra F K] {m n : ℕ}
    (C : Matrix (Fin m) (Fin n) F) (i : Fin m) (β : K) :
    aeval β (rowQPoly F C i) = ∑ j : Fin n, algebraMap F K (C i j) * β ^ Nat.card F ^ (j : ℕ) := by
  rw [rowQPoly_def, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Evaluation of `phiOp F K (bilinearQPoly F C)` at `(α, β)`. -/
@[simp]
theorem phiOp_bilinearQPoly (F K : Type*) [Field F] [Field K] [Algebra F K]
    {m n : ℕ} (C : Matrix (Fin m) (Fin n) F) (α β : K) :
    phiOp F K (bilinearQPoly F C) α β =
      ∑ i : Fin m, ∑ j : Fin n,
        algebraMap F K (C i j) * α ^ Nat.card F ^ (i : ℕ) * β ^ Nat.card F ^ (j : ℕ) := by
  rw [bilinearQPoly_eq_bivariateTensorSum_col, phiOp_bivariateTensorSum]
  simp_rw [aeval_colQPoly, aeval_X_pow, Finset.sum_mul]; exact Finset.sum_comm

/-! ### 2. Linearized Coefficient-Polynomial Criterion -/

private lemma aeval_mem_frobeniusPow {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {m : ℕ} {α : K} (hα : α ∈ IntermediateField.frobeniusPow F K m) (p : F[X]) :
    Polynomial.aeval α p ∈ IntermediateField.frobeniusPow F K m := by
  let E := IntermediateField.frobeniusPow F K m
  exact (Polynomial.aeval_algHom_apply E.val (⟨α, hα⟩ : E) p).symm ▸
    (Polynomial.aeval (⟨α, hα⟩ : E) p).2

private lemma eq_sum_fin_of_isQLinearized_of_natDegree_lt {R : Type*} [Semiring R]
    {q n : ℕ} (hq : 1 < q) {p : R[X]} (hp : p.IsQLinearized q) (hdeg : p.natDegree < q ^ n) :
    p = ∑ j : Fin n, Polynomial.C (p.coeff (q ^ (j : ℕ))) * Polynomial.X ^ q ^ (j : ℕ) := by
  ext k; rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hpk : p.coeff k = 0
  · rw [hpk]; symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hkj <;> [rwa [← hkj]; rfl]
  · obtain ⟨j₀, rfl⟩ := hp k hpk
    have hj₀ := (Nat.pow_lt_pow_iff_right hq).mp
      ((Polynomial.le_natDegree_of_ne_zero hpk).trans_lt hdeg)
    symm; rw [Finset.sum_eq_single ⟨j₀, hj₀⟩]
    · simp
    · exact fun j _ hne ↦ ite_eq_right fun hpow ↦
        hne (Fin.ext (Nat.pow_right_injective hq hpow).symm)
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))

private lemma linearIndependent_X_pow_natCard_pow (F : Type*) [Field F] [Finite F] (n : ℕ) :
    LinearIndependent F (fun j : Fin n ↦ (Polynomial.X : F[X]) ^ Nat.card F ^ (j : ℕ)) := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hcoeff := congrArg (fun p : F[X] ↦ p.coeff (Nat.card F ^ (j : ℕ))) hc
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff
  simp_rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, smul_eq_mul, mul_ite,
    mul_one, mul_zero] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · simpa using hcoeff
  · exact fun i _ hij ↦ ite_eq_right fun hpow ↦
      hij (Fin.ext (Nat.pow_right_injective hq hpow).symm)
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ j))

section CoeffPolysLinear

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra.IsAlgebraic F K] [IsAlgClosed K]

/-- If `m, n > 0` are coprime, `β ∈ normalElements F K n`, and `v : ι → F[X]` is an `F`-linearly
independent finite family of `Nat.card F`-linearized polynomials of degree `< Nat.card F ^ n`,
then `(aeval β (v s))_{s : ι}` is linearly independent over `frobeniusPow F K m`. -/
theorem linearIndependent_aeval_of_isQLinearized_of_mem_normalElements
    {ι : Type*} [Finite ι] {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    {β : K} (hβ : β ∈ normalElements F K n) {v : ι → F[X]}
    (hv_q : ∀ s : ι, (v s).IsQLinearized (Nat.card F))
    (hv_deg : ∀ s : ι, (v s).natDegree < Nat.card F ^ n) (hv_lin : LinearIndependent F v) :
    LinearIndependent ↥(IntermediateField.frobeniusPow F K m)
      (fun s : ι ↦ Polynomial.aeval β (v s)) := by
  let instF : Fintype F := Fintype.ofFinite F; let instι : Fintype ι := Fintype.ofFinite ι
  let M := IntermediateField.frobeniusPow F K m; let E := IntermediateField.frobeniusPow F K n
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hdegM : Module.finrank F M = m := finrank_frobeniusPow_eq hm
  have hdegE : Module.finrank F E = n := finrank_frobeniusPow_eq hn
  obtain ⟨_, hβ_norm⟩ := mem_normalElements.mp hβ
  have hcop' : Nat.Coprime (Module.finrank F M) (Module.finrank F E) := by rwa [hdegM, hdegE]
  have hli_orb : LinearIndependent M (fun j : Fin n ↦ β ^ Nat.card F ^ (j : ℕ)) :=
    (hβ_norm.linearIndependent_of_coprime hcop').comp (finCongr hdegE.symm) (Equiv.injective _)
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hv_exp : ∀ s : ι, aeval β (v s) = ∑ j : Fin n,
      algebraMap F K ((v s).coeff (Nat.card F ^ (j : ℕ))) * β ^ Nat.card F ^ (j : ℕ) := fun s ↦ by
    conv_lhs => rw [eq_sum_fin_of_isQLinearized_of_natDegree_lt hq (hv_q s) (hv_deg s)]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hsum_orb : ∑ j : Fin n,
      (∑ s : ι, ((v s).coeff (Nat.card F ^ (j : ℕ))) • c s) • (β ^ Nat.card F ^ (j : ℕ)) = 0 := by
    rw [← hc]
    have hsmul : ∀ (x : M) (y : K), x • y = M.val x * y := fun _ _ ↦ rfl
    simp_rw [hsmul, hv_exp, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [map_smul, Algebra.smul_def]; ring
  have hj_zero := Fintype.linearIndependent_iff.mp hli_orb _ hsum_orb
  let b := Module.Basis.ofVectorSpace F M
  intro s; apply b.repr.injective; rw [map_zero]; ext idx; rw [Finsupp.coe_zero, Pi.zero_apply]
  have hcomb : ∑ t : ι, (b.repr (c t) idx) • v t = 0 := by
    ext k; rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
    simp_rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    conv_lhs =>
      arg 2; ext t; rw [eq_sum_fin_of_isQLinearized_of_natDegree_lt hq (hv_q t) (hv_deg t),
        Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hkj : k = Nat.card F ^ (j : ℕ)
    · simp_rw [ite_eq_left hkj]
      simpa [map_sum, mul_comm] using congrArg (fun x : M ↦ b.repr x idx) (hj_zero j)
    · simp_rw [ite_eq_right hkj, mul_zero]; exact Finset.sum_const_zero
  exact Fintype.linearIndependent_iff.mp hv_lin (fun t ↦ b.repr (c t) idx) hcomb s

/-- If `α ∈ normalElements F K m` (`0 < m`), `x ∈ frobeniusPow F K m`, and `ψ : F[X]` is
`Nat.card F`-linearized, then `aeval x ψ ∈ IntermediateField.adjoin F {aeval α ψ}`. -/
theorem aeval_mem_adjoin_of_isQLinearized_of_mem_normalElements
    {m : ℕ} (hm : 0 < m) {α x : K} (hα : α ∈ normalElements F K m)
    (hx : x ∈ IntermediateField.frobeniusPow F K m) {ψ : F[X]} (hψ : ψ.IsQLinearized (Nat.card F)) :
    Polynomial.aeval x ψ ∈ IntermediateField.adjoin F {Polynomial.aeval α ψ} := by
  let instF : Fintype F := Fintype.ofFinite F; let E := IntermediateField.frobeniusPow F K m
  have hfdE : FiniteDimensional F E := finiteDimensional_frobeniusPow_of_pos F K hm
  have hfinE : Finite E := Module.finite_of_finite F
  obtain ⟨_, hα_norm⟩ := mem_normalElements.mp hα
  let b := hα_norm.basis F; let xE : E := ⟨x, hx⟩
  have hx_sum : x = ∑ i : Fin (Module.finrank F E),
      algebraMap F K (b.repr xE i) * α ^ Nat.card F ^ (i : ℕ) := by
    have h1 := congrArg E.val (b.sum_repr xE).symm
    change x = E.val _ at h1; rw [h1, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Algebra.smul_def, FiniteField.IsNormalElement.basis_apply, map_pow,
      Nat.card_eq_fintype_card]; rfl
  have hψK : (ψ.map (algebraMap F K)).IsQLinearized (Nat.card F) := hψ.map (algebraMap F K)
  have haeval_eq : ∀ y : K, aeval y ψ = hψK.evalLinearMap y := fun y ↦ by
    rw [Polynomial.IsQLinearized.evalLinearMap_apply, Polynomial.eval_map, Polynomial.aeval_def]
  rw [haeval_eq x, hx_sum]
  have hlin_sum : hψK.evalLinearMap
      (∑ i : Fin (Module.finrank F E), algebraMap F K (b.repr xE i) * α ^ Nat.card F ^ (i : ℕ)) =
      ∑ i : Fin (Module.finrank F E),
        algebraMap F K (b.repr xE i) * (aeval α ψ) ^ Nat.card F ^ (i : ℕ) := by
    simp_rw [← Algebra.smul_def]; rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul, ← haeval_eq]; congr 1
    simpa [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card] using
      Polynomial.aeval_algHom_apply (FiniteField.frobeniusAlgHom F K ^ (i : ℕ)) α ψ
  rw [hlin_sum]; refine sum_mem fun i _ ↦ mul_mem (IntermediateField.algebraMap_mem _ _) ?_
  exact pow_mem (IntermediateField.mem_adjoin_simple_self F (aeval α ψ)) _

private lemma adjoin_range_aeval_eq_of_mem_normalElements {ι : Type*} {m : ℕ} (hm : 0 < m) {α γ : K}
    (hα : α ∈ normalElements F K m) (hγ : γ ∈ normalElements F K m)
    {u : ι → F[X]} (hu_q : ∀ s : ι, (u s).IsQLinearized (Nat.card F)) :
    IntermediateField.adjoin F (Set.range fun s : ι ↦ aeval α (u s)) =
      IntermediateField.adjoin F (Set.range fun s : ι ↦ aeval γ (u s)) := by
  have hle : ∀ {x y : K}, x ∈ normalElements F K m → y ∈ normalElements F K m →
      IntermediateField.adjoin F (Set.range fun s : ι ↦ aeval x (u s)) ≤
        IntermediateField.adjoin F (Set.range fun s : ι ↦ aeval y (u s)) := by
    intro x y hx hy; rw [IntermediateField.adjoin_le_iff, Set.range_subset_iff]; intro s
    have hmem := aeval_mem_adjoin_of_isQLinearized_of_mem_normalElements hm hy
      (mem_normalElements.mp hx).1 (hu_q s)
    have hsub : aeval y (u s) ∈ IntermediateField.adjoin F (Set.range fun t : ι ↦ aeval y (u t)) :=
      IntermediateField.subset_adjoin F _ ⟨s, rfl⟩
    exact (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hsub)) hmem
  exact le_antisymm (hle hα hγ) (hle hγ hα)

private lemma exists_normalElements_adjoin_iff_forall {ι₁ ι₂ : Type*} {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) {u : ι₁ → F[X]} {v : ι₂ → F[X]}
    (hu_q : ∀ s, (u s).IsQLinearized (Nat.card F)) (hv_q : ∀ t, (v t).IsQLinearized (Nat.card F)) :
    (∃ α ∈ normalElements F K m, ∃ β ∈ normalElements F K n,
        IntermediateField.adjoin F (Set.range fun s ↦ aeval α (u s)) =
          IntermediateField.frobeniusPow F K m ∧
        IntermediateField.adjoin F (Set.range fun t ↦ aeval β (v t)) =
          IntermediateField.frobeniusPow F K n) ↔
      (∀ α ∈ normalElements F K m, ∀ β ∈ normalElements F K n,
        IntermediateField.adjoin F (Set.range fun s ↦ aeval α (u s)) =
          IntermediateField.frobeniusPow F K m ∧
        IntermediateField.adjoin F (Set.range fun t ↦ aeval β (v t)) =
          IntermediateField.frobeniusPow F K n) := by
  refine ⟨fun ⟨α₀, hα₀, β₀, hβ₀, hu, hv⟩ α hα β hβ ↦ ?_, fun hall ↦ ?_⟩
  · rw [← adjoin_range_aeval_eq_of_mem_normalElements hm hα₀ hα hu_q,
      ← adjoin_range_aeval_eq_of_mem_normalElements hn hβ₀ hβ hv_q]; exact ⟨hu, hv⟩
  · obtain ⟨α, hα⟩ := normalElements_nonempty F K hm
    obtain ⟨β, hβ⟩ := normalElements_nonempty F K hn; exact ⟨α, hα, β, hβ, hall α hα β hβ⟩

private lemma cc_normalElements_iff_exists_aux {r₁ r₂ m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) (φ : F[X][Y]) {uL vL : Fin r₁ → F[X]} {uR vR : Fin r₂ → F[X]}
    (hφL : φ = bivariateTensorSum uL vL) (hφR : φ = bivariateTensorSum uR vR)
    (huL_q : ∀ s, (uL s).IsQLinearized (Nat.card F))
    (hvR_q : ∀ t, (vR t).IsQLinearized (Nat.card F))
    (hvL_ind : ∀ β ∈ normalElements F K n, LinearIndependent ↥(IntermediateField.frobeniusPow F K m)
      (fun s : Fin r₁ ↦ aeval β (vL s)))
    (huR_ind : ∀ α ∈ normalElements F K m, LinearIndependent ↥(IntermediateField.frobeniusPow F K n)
      (fun t : Fin r₂ ↦ aeval α (uR t))) :
    SatisfiesConjugateCancellation F K (normalElements F K m) (normalElements F K n)
        (phiOp F K φ) m n ↔
      ∃ α ∈ normalElements F K m, ∃ β ∈ normalElements F K n,
        IntermediateField.adjoin F (Set.range fun s : Fin r₁ ↦ aeval α (uL s)) =
          IntermediateField.frobeniusPow F K m ∧
        IntermediateField.adjoin F (Set.range fun t : Fin r₂ ↦ aeval β (vR t)) =
          IntermediateField.frobeniusPow F K n := by
  rw [satisfiesConjugateCancellation_iff_orig F K _ _ _ hcop,
    satisfiesOrigConjugateCancellation_def]
  constructor
  · intro hcc
    obtain ⟨α, hα⟩ := normalElements_nonempty F K hm
    obtain ⟨β, hβ⟩ := normalElements_nonempty F K hn
    have hα_prim := normalElements_subset_primitiveElements F K hm hα
    have hβ_prim := normalElements_subset_primitiveElements F K hn hβ
    have hα_sl := mem_primitiveSlice.mpr ⟨hα, hα_prim⟩
    have hβ_sl := mem_primitiveSlice.mpr ⟨hβ, hβ_prim⟩
    exact ⟨α, hα, β, hβ,
      (forall_phiOp_frobZPow_left_imp_iff hm hα_prim (hvL_ind β hβ)).mp fun k ↦
        hφL ▸ (hcc k hα_sl hβ_sl).1,
      (forall_phiOp_frobZPow_right_imp_iff hn hβ_prim (huR_ind α hα)).mp fun k ↦
        hφR ▸ (hcc k hα_sl hβ_sl).2⟩
  · rintro ⟨α₀, hα₀, β₀, hβ₀, hadj_u, hadj_v⟩ k α hα_sl β hβ_sl
    obtain ⟨hα, hα_prim⟩ := mem_primitiveSlice.mp hα_sl
    obtain ⟨hβ, hβ_prim⟩ := mem_primitiveSlice.mp hβ_sl
    rw [adjoin_range_aeval_eq_of_mem_normalElements hm hα₀ hα huL_q] at hadj_u
    rw [adjoin_range_aeval_eq_of_mem_normalElements hn hβ₀ hβ hvR_q] at hadj_v
    exact ⟨hφL.symm ▸ (forall_phiOp_frobZPow_left_imp_iff hm hα_prim (hvL_ind β hβ)).mpr hadj_u k,
      hφR.symm ▸ (forall_phiOp_frobZPow_right_imp_iff hn hβ_prim (huR_ind α hα)).mpr hadj_v k⟩

/-- Existential form `(1) ↔ (2)` of the linearized coefficient-polynomial criterion. -/
theorem satisfiesConjugateCancellation_normalElements_iff_exists {r m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (hcop : Nat.Coprime m n) {u v : Fin r → F[X]}
    (hu_q : ∀ s, (u s).IsQLinearized (Nat.card F)) (hv_q : ∀ s, (v s).IsQLinearized (Nat.card F))
    (hu_deg : ∀ s, (u s).natDegree < Nat.card F ^ m)
    (hv_deg : ∀ s, (v s).natDegree < Nat.card F ^ n)
    (hu_lin : LinearIndependent F u) (hv_lin : LinearIndependent F v) :
    SatisfiesConjugateCancellation F K (normalElements F K m) (normalElements F K n)
        (phiOp F K (bivariateTensorSum u v)) m n ↔
      ∃ α ∈ normalElements F K m, ∃ β ∈ normalElements F K n,
        IntermediateField.adjoin F (Set.range fun s : Fin r ↦ aeval α (u s)) =
          IntermediateField.frobeniusPow F K m ∧
        IntermediateField.adjoin F (Set.range fun s : Fin r ↦ aeval β (v s)) =
          IntermediateField.frobeniusPow F K n :=
  cc_normalElements_iff_exists_aux hm hn hcop (bivariateTensorSum u v) rfl rfl hu_q hv_q
    (fun _ hβ ↦ linearIndependent_aeval_of_isQLinearized_of_mem_normalElements
      hm hn hcop hβ hv_q hv_deg hv_lin)
    (fun _ hα ↦ linearIndependent_aeval_of_isQLinearized_of_mem_normalElements
      hn hm hcop.symm hα hu_q hu_deg hu_lin)

/-- Universal form `(1) ↔ (3)` of the linearized coefficient-polynomial criterion. -/
theorem satisfiesConjugateCancellation_normalElements_iff_forall {r m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (hcop : Nat.Coprime m n) {u v : Fin r → F[X]}
    (hu_q : ∀ s, (u s).IsQLinearized (Nat.card F)) (hv_q : ∀ s, (v s).IsQLinearized (Nat.card F))
    (hu_deg : ∀ s, (u s).natDegree < Nat.card F ^ m)
    (hv_deg : ∀ s, (v s).natDegree < Nat.card F ^ n)
    (hu_lin : LinearIndependent F u) (hv_lin : LinearIndependent F v) :
    SatisfiesConjugateCancellation F K (normalElements F K m) (normalElements F K n)
        (phiOp F K (bivariateTensorSum u v)) m n ↔
      ∀ α ∈ normalElements F K m, ∀ β ∈ normalElements F K n,
        IntermediateField.adjoin F (Set.range fun s : Fin r ↦ aeval α (u s)) =
          IntermediateField.frobeniusPow F K m ∧
        IntermediateField.adjoin F (Set.range fun s : Fin r ↦ aeval β (v s)) =
          IntermediateField.frobeniusPow F K n :=
  (satisfiesConjugateCancellation_normalElements_iff_exists hm hn hcop hu_q hv_q hu_deg hv_deg
    hu_lin hv_lin).trans (exists_normalElements_adjoin_iff_forall hm hn hu_q hv_q)

/-- **Linearized Coefficient-Polynomial Criterion**: for coprime `m, n > 0` and `F`-linearly
independent `Nat.card F`-linearized families `u, v : Fin r → F[X]` of degrees `< Nat.card F ^ m`
and `< Nat.card F ^ n`, conjugate cancellation on `normalElements F K m × normalElements F K n` is
equivalent to subfield generation at some or all normal pairs `(α, β)`. -/
theorem bilinear_conjugateCancellation_normalElements_tfae {r m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) {u v : Fin r → F[X]}
    (hu_q : ∀ s, (u s).IsQLinearized (Nat.card F)) (hv_q : ∀ s, (v s).IsQLinearized (Nat.card F))
    (hu_deg : ∀ s, (u s).natDegree < Nat.card F ^ m)
    (hv_deg : ∀ s, (v s).natDegree < Nat.card F ^ n)
    (hu_lin : LinearIndependent F u) (hv_lin : LinearIndependent F v) :
    List.TFAE
      [SatisfiesConjugateCancellation F K (normalElements F K m) (normalElements F K n)
          (phiOp F K (bivariateTensorSum u v)) m n,
        ∃ α ∈ normalElements F K m, ∃ β ∈ normalElements F K n,
          IntermediateField.adjoin F (Set.range fun s : Fin r ↦ aeval α (u s)) =
            IntermediateField.frobeniusPow F K m ∧
          IntermediateField.adjoin F (Set.range fun s : Fin r ↦ aeval β (v s)) =
            IntermediateField.frobeniusPow F K n,
        ∀ α ∈ normalElements F K m, ∀ β ∈ normalElements F K n,
          IntermediateField.adjoin F (Set.range fun s : Fin r ↦ aeval α (u s)) =
            IntermediateField.frobeniusPow F K m ∧
          IntermediateField.adjoin F (Set.range fun s : Fin r ↦ aeval β (v s)) =
            IntermediateField.frobeniusPow F K n] := by
  tfae_have 1 ↔ 2 := satisfiesConjugateCancellation_normalElements_iff_exists hm hn hcop
    hu_q hv_q hu_deg hv_deg hu_lin hv_lin
  tfae_have 1 ↔ 3 := satisfiesConjugateCancellation_normalElements_iff_forall hm hn hcop
    hu_q hv_q hu_deg hv_deg hu_lin hv_lin
  tfae_finish

/-- Existential column/row $q$-polynomial criterion `(1) ↔ (2)` for `bilinearQPoly F C`. -/
theorem satisfiesConjugateCancellation_bilinearQPoly_iff_exists
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) (C : Matrix (Fin m) (Fin n) F) :
    SatisfiesConjugateCancellation F K (normalElements F K m) (normalElements F K n)
        (phiOp F K (bilinearQPoly F C)) m n ↔
      ∃ α ∈ normalElements F K m, ∃ β ∈ normalElements F K n,
        IntermediateField.adjoin F (Set.range fun j : Fin n ↦ aeval α (colQPoly F C j)) =
          IntermediateField.frobeniusPow F K m ∧
        IntermediateField.adjoin F (Set.range fun i : Fin m ↦ aeval β (rowQPoly F C i)) =
          IntermediateField.frobeniusPow F K n := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  exact cc_normalElements_iff_exists_aux hm hn hcop (bilinearQPoly F C)
    (bilinearQPoly_eq_bivariateTensorSum_col F C) (bilinearQPoly_eq_bivariateTensorSum_row F C)
    (isQLinearized_colQPoly F C) (isQLinearized_rowQPoly F C)
    (fun _ hβ ↦ linearIndependent_aeval_of_isQLinearized_of_mem_normalElements hm hn hcop hβ
      (fun j : Fin n ↦ Polynomial.IsQLinearized.X_pow _ (j : ℕ))
      (fun j ↦ by rw [Polynomial.natDegree_X_pow]; exact (Nat.pow_lt_pow_iff_right hq).mpr j.2)
      (linearIndependent_X_pow_natCard_pow F n))
    (fun _ hα ↦ linearIndependent_aeval_of_isQLinearized_of_mem_normalElements hn hm hcop.symm hα
      (fun i : Fin m ↦ Polynomial.IsQLinearized.X_pow _ (i : ℕ))
      (fun i ↦ by rw [Polynomial.natDegree_X_pow]; exact (Nat.pow_lt_pow_iff_right hq).mpr i.2)
      (linearIndependent_X_pow_natCard_pow F m))

/-- Universal column/row $q$-polynomial criterion `(1) ↔ (3)` for `bilinearQPoly F C`. -/
theorem satisfiesConjugateCancellation_bilinearQPoly_iff_forall
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) (C : Matrix (Fin m) (Fin n) F) :
    SatisfiesConjugateCancellation F K (normalElements F K m) (normalElements F K n)
        (phiOp F K (bilinearQPoly F C)) m n ↔
      ∀ α ∈ normalElements F K m, ∀ β ∈ normalElements F K n,
        IntermediateField.adjoin F (Set.range fun j : Fin n ↦ aeval α (colQPoly F C j)) =
          IntermediateField.frobeniusPow F K m ∧
        IntermediateField.adjoin F (Set.range fun i : Fin m ↦ aeval β (rowQPoly F C i)) =
          IntermediateField.frobeniusPow F K n :=
  (satisfiesConjugateCancellation_bilinearQPoly_iff_exists hm hn hcop C).trans
    (exists_normalElements_adjoin_iff_forall hm hn
      (isQLinearized_colQPoly F C) (isQLinearized_rowQPoly F C))

/-- **Column/Row $q$-Polynomial Criterion for `bilinearQPoly`**: for coprime `m, n > 0` and any
`C : Matrix (Fin m) (Fin n) F`, `bilinearQPoly F C` satisfies conjugate cancellation on
`normalElements F K m × normalElements F K n` iff for some (equivalently all) normal pairs
`(α, β)`, the column/row $q$-polynomials generate `frobeniusPow F K m` and `frobeniusPow F K n`. -/
theorem bilinearQPoly_conjugateCancellation_normalElements_tfae
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) (C : Matrix (Fin m) (Fin n) F) :
    List.TFAE
      [SatisfiesConjugateCancellation F K (normalElements F K m) (normalElements F K n)
          (phiOp F K (bilinearQPoly F C)) m n,
        ∃ α ∈ normalElements F K m, ∃ β ∈ normalElements F K n,
          IntermediateField.adjoin F (Set.range fun j : Fin n ↦ aeval α (colQPoly F C j)) =
            IntermediateField.frobeniusPow F K m ∧
          IntermediateField.adjoin F (Set.range fun i : Fin m ↦ aeval β (rowQPoly F C i)) =
            IntermediateField.frobeniusPow F K n,
        ∀ α ∈ normalElements F K m, ∀ β ∈ normalElements F K n,
          IntermediateField.adjoin F (Set.range fun j : Fin n ↦ aeval α (colQPoly F C j)) =
            IntermediateField.frobeniusPow F K m ∧
          IntermediateField.adjoin F (Set.range fun i : Fin m ↦ aeval β (rowQPoly F C i)) =
            IntermediateField.frobeniusPow F K n] := by
  tfae_have 1 ↔ 2 := satisfiesConjugateCancellation_bilinearQPoly_iff_exists hm hn hcop C
  tfae_have 1 ↔ 3 := satisfiesConjugateCancellation_bilinearQPoly_iff_forall hm hn hcop C
  tfae_finish

end CoeffPolysLinear

/-! ### 3. Cyclic-Shift Frobenius Matrix and Arithmetic-Free Cancellation Test -/

/-- The $m \times m$ cyclic-shift permutation matrix over `R` sending standard basis vector `j` to
`((j + 1) \bmod m)`. -/
def cyclicShiftMatrix (R : Type*) [Semiring R] (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun (i j : Fin m) ↦ if (i : ℕ) = ((j : ℕ) + 1) % m then (1 : R) else 0

/-- Definitional unfolding of `cyclicShiftMatrix`. -/
theorem cyclicShiftMatrix_def (R : Type*) [Semiring R] (m : ℕ) :
    cyclicShiftMatrix R m =
      Matrix.of fun (i j : Fin m) ↦ if (i : ℕ) = ((j : ℕ) + 1) % m then (1 : R) else 0 := by rfl

/-- Entry formula for `cyclicShiftMatrix R m`. -/
@[simp]
theorem cyclicShiftMatrix_apply (R : Type*) [Semiring R] {m : ℕ} (i j : Fin m) :
    cyclicShiftMatrix R m i j = if (i : ℕ) = ((j : ℕ) + 1) % m then 1 else 0 := by rfl

/-- Explicit entry formula for the $d$-th power of `cyclicShiftMatrix R m`. -/
theorem cyclicShiftMatrix_pow_apply (R : Type*) [Semiring R] {m : ℕ} (d : ℕ) (i j : Fin m) :
    (cyclicShiftMatrix R m ^ d) i j = if (i : ℕ) = ((j : ℕ) + d) % m then 1 else 0 := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.2
  induction d generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, add_zero, Nat.mod_eq_of_lt j.2]
    by_cases hij : i = j <;> [subst hij; skip]
    · simp
    · simp [hij, show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hij (Fin.ext h)]
  | succ d ih =>
    rw [pow_succ, Matrix.mul_apply]
    let k₀ : Fin m := ⟨((j : ℕ) + 1) % m, Nat.mod_lt _ hm⟩
    rw [Finset.sum_eq_single k₀]
    · simp only [ih i k₀, cyclicShiftMatrix_apply, k₀, ↓reduceIte, mul_one]
      rw [Nat.mod_add_mod, add_assoc, add_comm 1 d]
    · exact fun k _ hk ↦ by
        rw [cyclicShiftMatrix_apply, ite_eq_right (fun h ↦ hk (Fin.ext h)), mul_zero]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ k₀))

/-- In the normal basis `(α, α^q, ..., α^{q^{m-1}})` of a finite field extension `E / F` generated
by `α : E`, the matrix of `FiniteField.frobeniusLinearMap F E` is `cyclicShiftMatrix F`. -/
theorem toMatrix_frobeniusLinearMap_normalBasis
    {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    {α : E} (hα : FiniteField.IsNormalElement F α) :
    LinearMap.toMatrix (hα.basis F) (hα.basis F) (FiniteField.frobeniusLinearMap F E) =
      cyclicShiftMatrix F (Module.finrank F E) := by
  have hfd : FiniteDimensional F E := Module.Finite.of_finite
  ext i j; have hm : 0 < Module.finrank F E := Nat.zero_lt_of_lt i.2
  rw [LinearMap.toMatrix_apply, cyclicShiftMatrix_apply]
  let k : Fin (Module.finrank F E) := ⟨((j : ℕ) + 1) % Module.finrank F E, Nat.mod_lt _ hm⟩
  have hmap : FiniteField.frobeniusLinearMap F E (hα.basis F j) = hα.basis F k := by
    rw [FiniteField.IsNormalElement.basis_apply, FiniteField.IsNormalElement.basis_apply,
      FiniteField.frobeniusLinearMap_apply, ← pow_mul, ← pow_succ]
    rcases lt_or_eq_of_le (Nat.add_one_le_iff.mpr j.2) with hlt | heq
    · rw [show (k : ℕ) = (j : ℕ) + 1 from Nat.mod_eq_of_lt hlt]
    · have hk0 : (k : ℕ) = 0 := by
        change ((j : ℕ) + 1) % Module.finrank F E = 0; rw [heq, Nat.mod_self]
      let instE : Fintype E := Fintype.ofFinite E
      rw [hk0, pow_zero, pow_one, heq, ← Module.card_eq_pow_finrank (K := F) (V := E)]
      exact FiniteField.pow_card α
  rw [hmap, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hik : k = i
  · rw [ite_eq_left hik, ite_eq_left (congrArg Fin.val hik.symm)]
  · rw [ite_eq_right hik, ite_eq_right fun h ↦ hik (Fin.ext h.symm)]

section CyclicShiftMatrix

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra.IsAlgebraic F K] [IsAlgClosed K]

private lemma cyclicShiftMatrix_pow_sub_one_mul_eq_zero_iff
    {m n : ℕ} (hm : 0 < m) (C : Matrix (Fin m) (Fin n) F)
    {α : K} (hα : α ∈ normalElements F K m) (d : ℕ) :
    (cyclicShiftMatrix F m ^ d - 1) * C = 0 ↔
      ∀ j : Fin n, aeval α (colQPoly F C j) ∈ IntermediateField.frobeniusPow F K d := by
  let instF : Fintype F := Fintype.ofFinite F; let E := IntermediateField.frobeniusPow F K m
  have hdegE : Module.finrank F E = m := finrank_frobeniusPow_eq hm
  obtain ⟨hα_mem, hα_norm⟩ := mem_normalElements.mp hα
  have hli : LinearIndependent F (fun i : Fin m ↦ α ^ Nat.card F ^ (i : ℕ)) := by
    have hnorm_li := (FiniteField.isNormalElement_def F (⟨α, hα_mem⟩ : E)).mp hα_norm
    have h1 := E.val.toLinearMap.linearIndependent_iff
      (LinearMap.ker_eq_bot.mpr E.val.injective) |>.mpr hnorm_li
    convert h1.comp (finCongr hdegE.symm) (Equiv.injective _) using 1; ext i
    simp [FiniteField.frobeniusOrbitTuple_apply, Nat.card_eq_fintype_card]
  have hα_mod : ∀ r : ℕ, α ^ Nat.card F ^ r = α ^ Nat.card F ^ (r % m) := fun r ↦ by
    have h := frobZPow_eq_of_modEq hα_mem (Int.natCast_modEq_iff.mpr (Nat.mod_modEq r m).symm)
    rwa [frobZPow_natCast, frobZPow_natCast] at h
  let D : Matrix (Fin m) (Fin n) F := (cyclicShiftMatrix F m ^ d - 1) * C
  have hpow_col : ∀ j : Fin n, (aeval α (colQPoly F C j)) ^ Nat.card F ^ d =
      ∑ i : Fin m, algebraMap F K (((cyclicShiftMatrix F m ^ d) * C) i j) *
        α ^ Nat.card F ^ (i : ℕ) := fun j ↦ by
    rw [← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F K d, aeval_colQPoly, map_sum]
    have hstep : ∀ k : Fin m,
        (FiniteField.frobeniusAlgHom F K ^ d) (algebraMap F K (C k j) * α ^ Nat.card F ^ (k : ℕ)) =
          algebraMap F K (C k j) * α ^ Nat.card F ^ (((k : ℕ) + d) % m) := fun k ↦ by
      rw [map_mul, AlgHom.commutes, TauCeti.FiniteField.frobeniusAlgHom_pow_apply, ← pow_mul,
        ← pow_add, hα_mod]
    simp_rw [hstep]; symm
    simp_rw [Matrix.mul_apply, cyclicShiftMatrix_pow_apply, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    let i₀ : Fin m := ⟨((k : ℕ) + d) % m, Nat.mod_lt _ hm⟩
    rw [Finset.sum_eq_single i₀]
    · simp [i₀]
    · intro i _ hi; rw [ite_eq_right (fun h ↦ hi (Fin.ext h)), zero_mul, map_zero, zero_mul]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ i₀))
  have hdiff : ∀ j : Fin n, (aeval α (colQPoly F C j)) ^ Nat.card F ^ d - aeval α (colQPoly F C j) =
      ∑ i : Fin m, (D i j) • (α ^ Nat.card F ^ (i : ℕ)) := fun j ↦ by
    rw [hpow_col j, aeval_colQPoly, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hDij : D i j = ((cyclicShiftMatrix F m ^ d) * C) i j - C i j := by
      simp [D, Matrix.sub_mul, Matrix.one_mul]
    rw [hDij, Algebra.smul_def, map_sub, sub_mul]
  refine ⟨fun hzero j ↦ ?_, fun hall ↦ ?_⟩
  · have hD0 : D = 0 := hzero
    rw [IntermediateField.mem_frobeniusPow, ← sub_eq_zero, hdiff j, hD0]; simp
  · change D = 0; ext i j; rw [Matrix.zero_apply]
    have h0 : ∑ k : Fin m, (D k j) • (α ^ Nat.card F ^ (k : ℕ)) = 0 := by
      rw [← hdiff j, sub_eq_zero, ← IntermediateField.mem_frobeniusPow]; exact hall j
    exact Fintype.linearIndependent_iff.mp hli _ h0 i

private lemma adjoin_colQPoly_eq_iff_cyclicShiftMatrix_prime
    {m n : ℕ} (hm : 0 < m) (C : Matrix (Fin m) (Fin n) F) {α : K} (hα : α ∈ normalElements F K m) :
    IntermediateField.adjoin F (Set.range fun j : Fin n ↦ aeval α (colQPoly F C j)) =
      IntermediateField.frobeniusPow F K m ↔
    ∀ p : ℕ, p.Prime → p ∣ m → (cyclicShiftMatrix F m ^ (m / p) - 1) * C ≠ 0 := by
  rw [adjoin_range_eq_frobeniusPow_iff_forall_prime_dvd hm
    (fun j ↦ aeval_mem_frobeniusPow (mem_normalElements.mp hα).1 (colQPoly F C j))]
  refine forall_congr' fun p ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [ne_eq, cyclicShiftMatrix_pow_sub_one_mul_eq_zero_iff hm C hα (m / p)]
  simp only [IntermediateField.mem_frobeniusPow, not_forall]

/-- **Cyclic-Shift Matrix Criterion (Prime-Divisor Form)**: for `m, n > 0` coprime and `C`,
`bilinearQPoly F C` satisfies conjugate cancellation on normal pairs `(α, β)` iff
`(cyclicShiftMatrix F m ^ (m / p) - 1) * C ≠ 0` for all primes `p ∣ m` and
`(cyclicShiftMatrix F n ^ (n / p) - 1) * C.transpose ≠ 0` for all primes `p ∣ n`. -/
theorem satisfiesConjugateCancellation_bilinearQPoly_iff_cyclicShiftMatrix_prime
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) (C : Matrix (Fin m) (Fin n) F) :
    SatisfiesConjugateCancellation F K (normalElements F K m) (normalElements F K n)
        (phiOp F K (bilinearQPoly F C)) m n ↔
      (∀ p : ℕ, p.Prime → p ∣ m → (cyclicShiftMatrix F m ^ (m / p) - 1) * C ≠ 0) ∧
      (∀ p : ℕ, p.Prime → p ∣ n → (cyclicShiftMatrix F n ^ (n / p) - 1) * C.transpose ≠ 0) := by
  obtain ⟨α, hα⟩ := normalElements_nonempty F K hm
  obtain ⟨β, hβ⟩ := normalElements_nonempty F K hn
  have hcol := adjoin_colQPoly_eq_iff_cyclicShiftMatrix_prime hm C hα
  have hrow := adjoin_colQPoly_eq_iff_cyclicShiftMatrix_prime hn C.transpose hβ
  simp_rw [← rowQPoly_eq_colQPoly_transpose] at hrow
  refine ⟨fun hcc ↦ ?_, fun ⟨hm_mat, hn_mat⟩ ↦
    (satisfiesConjugateCancellation_bilinearQPoly_iff_exists hm hn hcop C).mpr
      ⟨α, hα, β, hβ, hcol.mpr hm_mat, hrow.mpr hn_mat⟩⟩
  have hall := (satisfiesConjugateCancellation_bilinearQPoly_iff_forall hm hn hcop C).mp hcc
  exact ⟨hcol.mp (hall α hα β hβ).1, hrow.mp (hall α hα β hβ).2⟩

/-- **Cyclic-Shift Matrix Criterion (Proper-Divisor Form)**: for `m, n > 0` coprime and `C`,
`bilinearQPoly F C` satisfies conjugate cancellation on normal pairs `(α, β)` iff
`(cyclicShiftMatrix F m ^ d - 1) * C ≠ 0` for every proper divisor `0 < d < m` of `m` and
`(cyclicShiftMatrix F n ^ d - 1) * C.transpose ≠ 0` for every proper divisor `0 < d < n` of `n`. -/
theorem satisfiesConjugateCancellation_bilinearQPoly_iff_cyclicShiftMatrix
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) (C : Matrix (Fin m) (Fin n) F) :
    SatisfiesConjugateCancellation F K (normalElements F K m) (normalElements F K n)
        (phiOp F K (bilinearQPoly F C)) m n ↔
      (∀ d : ℕ, 0 < d → d ∣ m → d < m → (cyclicShiftMatrix F m ^ d - 1) * C ≠ 0) ∧
      (∀ d : ℕ, 0 < d → d ∣ n → d < n → (cyclicShiftMatrix F n ^ d - 1) * C.transpose ≠ 0) := by
  rw [satisfiesConjugateCancellation_bilinearQPoly_iff_cyclicShiftMatrix_prime hm hn hcop C]
  have hdiv_iff : ∀ {k : ℕ} (hk : 0 < k) {r : ℕ} (M : Matrix (Fin k) (Fin r) F),
      (∀ p : ℕ, p.Prime → p ∣ k → (cyclicShiftMatrix F k ^ (k / p) - 1) * M ≠ 0) ↔
      (∀ d : ℕ, 0 < d → d ∣ k → d < k → (cyclicShiftMatrix F k ^ d - 1) * M ≠ 0) := by
    intro k hk r M; obtain ⟨γ, hγ⟩ := normalElements_nonempty F K hk
    refine ⟨fun hprime d hd_pos hdk hd_lt hzero ↦ ?_, fun hdiv p hp hpk ↦
      hdiv (k / p) (Nat.div_pos (Nat.le_of_dvd hk hpk) hp.pos)
        (Nat.div_dvd_of_dvd hpk) (Nat.div_lt_self hk hp.one_lt)⟩
    have hq_gt : 1 < k / d := by
      have hmul : d * (k / d) = k := Nat.mul_div_cancel' hdk
      rcases Nat.eq_zero_or_pos (k / d) with h0 | _
      · rw [h0, mul_zero] at hmul; omega
      · by_contra hle1; rw [show k / d = 1 by omega, mul_one] at hmul; omega
    let p := (k / d).minFac; have hp : p.Prime := Nat.minFac_prime hq_gt.ne'
    obtain ⟨u, hu⟩ := Nat.minFac_dvd (k / d)
    have hmul : k = p * (d * u) := by
      calc k = d * (k / d) := (Nat.mul_div_cancel' hdk).symm
        _ = p * (d * u) := by rw [hu]; ring
    have hd_kp : d ∣ k / p := by
      rw [hmul, Nat.mul_div_cancel_left _ hp.pos]; exact dvd_mul_right d u
    have hall_d := (cyclicShiftMatrix_pow_sub_one_mul_eq_zero_iff hk M hγ d).mp hzero
    exact hprime p hp ⟨d * u, hmul⟩
      ((cyclicShiftMatrix_pow_sub_one_mul_eq_zero_iff hk M hγ (k / p)).mpr
        fun j ↦ IntermediateField.frobeniusPow_le_of_dvd hd_kp (hall_d j))
  exact and_congr (hdiv_iff hm C) (hdiv_iff hn C.transpose)

end CyclicShiftMatrix

/-! ### 4. Small-Degree Linearized Polynomial Criterion -/

/-- For `1 < m`, `m / m.minFac` is uniquely characterized as the largest proper divisor of `m`. -/
theorem eq_div_minFac_of_largest_proper_dvd {m m₁ : ℕ} (hm : 1 < m)
    (hm₁_dvd : m₁ ∣ m) (hm₁_lt : m₁ < m) (hm₁_max : ∀ d : ℕ, d ∣ m → d < m → d ≤ m₁) :
    m₁ = m / m.minFac := by
  obtain ⟨hdvd, hlt⟩ := Nat.div_minFac_dvd_and_lt hm
  exact le_antisymm (Nat.le_div_minFac_of_dvd_of_lt hm hm₁_dvd hm₁_lt) (hm₁_max _ hdvd hlt)

section SmallDegreeLinearized

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra.IsAlgebraic F K] [IsAlgClosed K]

/-- **Small-Degree Linearized Polynomial Criterion**: if `1 < m` and `ψ : F[X]` is a nonzero
`Nat.card F`-linearized polynomial with `ψ.natDegree < Nat.card F ^ (m - m / m.minFac)`, then
`aeval α ψ ∈ primitiveElements F K m` for every normal element `α ∈ normalElements F K m`. -/
theorem aeval_mem_primitiveElements_of_isQLinearized {m : ℕ} (hm : 1 < m) {ψ : F[X]}
    (hψ_lin : ψ.IsQLinearized (Nat.card F)) (hψ0 : ψ ≠ 0)
    (hdeg : ψ.natDegree < Nat.card F ^ (m - m / m.minFac))
    {α : K} (hα : α ∈ normalElements F K m) :
    Polynomial.aeval α ψ ∈ primitiveElements F K m := by
  have hm0 : 0 < m := zero_lt_one.trans hm; have hq : 1 < Nat.card F := Finite.one_lt_card
  let E := IntermediateField.frobeniusPow F K m; let L := IntermediateField.adjoin F {aeval α ψ}
  have hfdE : FiniteDimensional F E := finiteDimensional_frobeniusPow_of_pos F K hm0
  have hdegE : Module.finrank F E = m := finrank_frobeniusPow_eq hm0
  have hψα_mem : aeval α ψ ∈ E := aeval_mem_frobeniusPow (mem_normalElements.mp hα).1 ψ
  have hLE : L ≤ E := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hψα_mem)
  let LE : IntermediateField F E := L.comap E.val
  set k := Module.finrank F LE
  have hk_dvd : k ∣ m :=
    ⟨Module.finrank LE E, ((Module.finrank_mul_finrank F LE E).trans hdegE).symm⟩
  let T : E →ₗ[F] E := (hψ_lin.map (algebraMap F E)).evalLinearMap
  have hrange_le : LinearMap.range T ≤ LE.toSubalgebra.toSubmodule := by
    rintro _ ⟨x, rfl⟩
    have hval : (T x : K) = aeval (x : K) ψ := by
      rw [Polynomial.IsQLinearized.evalLinearMap_apply, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact (Polynomial.aeval_algHom_apply E.val x ψ).symm
    exact show (T x : K) ∈ L from
      hval ▸ aeval_mem_adjoin_of_isQLinearized_of_mem_normalElements hm0 hα x.2 hψ_lin
  have hrange_dim : Module.finrank F (LinearMap.range T) ≤ k := Submodule.finrank_mono hrange_le
  have hrn : Module.finrank F (LinearMap.range T) + Module.finrank F (LinearMap.ker T) = m := by
    rw [LinearMap.finrank_range_add_finrank_ker, hdegE]
  have hker_bound : Nat.card F ^ Module.finrank F (LinearMap.ker T) ≤ ψ.natDegree :=
    (hψ_lin.natCard_pow_finrank_ker_le_natDegree (E := E) hψ0).2
  have hexp_lt : m - k < m - m / m.minFac := (Nat.pow_lt_pow_iff_right hq).mp
    ((Nat.pow_le_pow_right (zero_lt_one.trans hq) (by omega)).trans_lt (hker_bound.trans_lt hdeg))
  have hkm : k = m := by
    by_contra hne
    have := Nat.le_div_minFac_of_dvd_of_lt hm hk_dvd
      (lt_of_le_of_ne (Nat.le_of_dvd hm0 hk_dvd) hne)
    omega
  have hsub_top : LE.toSubalgebra.toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hkm.trans hdegE.symm)
  refine mem_primitiveElements.mpr ⟨hψα_mem, le_antisymm hLE fun x hx ↦ ?_⟩
  exact show (⟨x, hx⟩ : E) ∈ LE.toSubalgebra.toSubmodule from hsub_top ▸ trivial

/-- Largest-proper-divisor formulation of `aeval_mem_primitiveElements_of_isQLinearized`. -/
theorem aeval_mem_primitiveElements_of_isQLinearized_of_largest_proper_dvd
    {m m₁ : ℕ} (hm : 1 < m) (hm₁_dvd : m₁ ∣ m) (hm₁_lt : m₁ < m)
    (hm₁_max : ∀ d : ℕ, d ∣ m → d < m → d ≤ m₁)
    {ψ : F[X]} (hψ_lin : ψ.IsQLinearized (Nat.card F)) (hψ0 : ψ ≠ 0)
    (hdeg : ψ.natDegree < Nat.card F ^ (m - m₁)) {α : K} (hα : α ∈ normalElements F K m) :
    Polynomial.aeval α ψ ∈ primitiveElements F K m := by
  rw [eq_div_minFac_of_largest_proper_dvd hm hm₁_dvd hm₁_lt hm₁_max] at hdeg
  exact aeval_mem_primitiveElements_of_isQLinearized hm hψ_lin hψ0 hdeg hα

/-- Sufficient criterion for conjugate cancellation on normal elements via small-degree column
and row $q$-polynomials. -/
theorem satisfiesConjugateCancellation_bilinearQPoly_of_exists_natDegree_lt
    {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (hcop : Nat.Coprime m n) (C : Matrix (Fin m) (Fin n) F)
    (hcol : ∃ j : Fin n, colQPoly F C j ≠ 0 ∧
      (colQPoly F C j).natDegree < Nat.card F ^ (m - m / m.minFac))
    (hrow : ∃ i : Fin m, rowQPoly F C i ≠ 0 ∧
      (rowQPoly F C i).natDegree < Nat.card F ^ (n - n / n.minFac)) :
    SatisfiesConjugateCancellation F K (normalElements F K m) (normalElements F K n)
      (phiOp F K (bilinearQPoly F C)) m n := by
  obtain ⟨j₀, hj₀_ne, hj₀_deg⟩ := hcol; obtain ⟨i₀, hi₀_ne, hi₀_deg⟩ := hrow
  rw [satisfiesConjugateCancellation_bilinearQPoly_iff_forall
    (zero_lt_one.trans hm) (zero_lt_one.trans hn) hcop C]
  intro α hα β hβ
  have hprim_col := aeval_mem_primitiveElements_of_isQLinearized hm
    (isQLinearized_colQPoly F C j₀) hj₀_ne hj₀_deg hα
  have hprim_row := aeval_mem_primitiveElements_of_isQLinearized hn
    (isQLinearized_rowQPoly F C i₀) hi₀_ne hi₀_deg hβ
  refine ⟨le_antisymm (IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun j ↦
      aeval_mem_frobeniusPow (mem_normalElements.mp hα).1 (colQPoly F C j))) ?_,
    le_antisymm (IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun i ↦
      aeval_mem_frobeniusPow (mem_normalElements.mp hβ).1 (rowQPoly F C i))) ?_⟩
  · rw [← (mem_primitiveElements.mp hprim_col).2, IntermediateField.adjoin_le_iff]
    exact Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin F _ ⟨j₀, rfl⟩)
  · rw [← (mem_primitiveElements.mp hprim_row).2, IntermediateField.adjoin_le_iff]
    exact Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin F _ ⟨i₀, rfl⟩)

/-- Counterexample showing why `ψ ≠ 0` is required in Theorem 4.2:
over `F = ZMod 2` at `m = 2` (largest proper divisor `m₁ = 1`), the zero polynomial `ψ = 0` is
`2`-linearized of `natDegree = 0 < 2 ^ (2 - 1)`, yet `aeval α 0 = 0 ∉ primitiveElements _ _ 2`
for a normal element `α`. -/
theorem linearized_zero_poly_counterexample :
    (0 : (ZMod 2)[X]).IsQLinearized (Nat.card (ZMod 2)) ∧
      (0 : (ZMod 2)[X]).natDegree < Nat.card (ZMod 2) ^ (2 - 2 / (2 : ℕ).minFac) ∧
      ∃ α ∈ normalElements (ZMod 2) (AlgebraicClosure (ZMod 2)) 2,
        Polynomial.aeval α (0 : (ZMod 2)[X]) ∉
          primitiveElements (ZMod 2) (AlgebraicClosure (ZMod 2)) 2 := by
  have hmin2 : (2 : ℕ).minFac = 2 := Nat.Prime.minFac_eq (by decide)
  obtain ⟨α, hα⟩ :=
    normalElements_nonempty (ZMod 2) (AlgebraicClosure (ZMod 2)) (by decide : 0 < 2)
  refine ⟨Polynomial.IsQLinearized.zero (Nat.card (ZMod 2)), ?_, α, hα, ?_⟩
  · rw [Polynomial.natDegree_zero, Nat.card_zmod, hmin2]
    decide
  · rw [map_zero, mem_primitiveElements_iff_natDegree_minpoly, minpoly.zero,
      Polynomial.natDegree_X]
    decide

end SmallDegreeLinearized

end Papers.arxiv_2402_14613
