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

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2402_14613.BivariateCriteria

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_14613.Factorization

/-!
# Petr–Berlekamp Matrix Criterion and Concrete $\mathbb{F}_3$ Example

Formalization of the matrix formulation of conjugate cancellation (Proposition 3.9) and the worked
$\mathbb{F}_3$-example (Example 3.10) from Subsection 3.3 of Kölsch, Krompholz, and Kyureghyan
(`arXiv:2402.14613v1`).

## Main declarations
- `powerBasisOfPrimitive`, `powerBasisOfPrimitive_apply`, `petrBerlekampMatrix`,
  `petrBerlekampMatrix_def`, `petrBerlekampMatrix_eq_iff`,
  `petrBerlekampMatrix_pow_sub_one_mul_eq_zero_iff`,
  `satisfiesConjugateCancellationFor_iff_petrBerlekamp` (Proposition 3.9)
- `example310_f`, `example310_g`, `example310_A`, `example310_B`, `example310_C_phi`,
  `example310_C_zeta`, `monic_example310_f`, `natDegree_example310_f`, `irreducible_example310_f`,
  `monic_example310_g`, `natDegree_example310_g`, `irreducible_example310_g`,
  `petrBerlekampMatrix_example310_f`, `petrBerlekampMatrix_example310_g`,
  `example310_matrix_checks`, `example310_phi_cc_and_irreducible`,
  `example310_zeta_not_cc_and_not_irreducible` (Example 3.10)

## Source correspondence
- `conjugate-cancellation.tex:678–733` (Proposition 3.9 and Example 3.10).

## Formalization Notes
None in this module.
-/

public section
open scoped IntermediateField Matrix Polynomial Polynomial.Bivariate
namespace Papers.arxiv_2402_14613

/-! ### 4. Petr–Berlekamp Matrix Criterion (Proposition 3.9) -/

section PetrBerlekamp

private noncomputable def frobeniusEnd (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (m : ℕ) : Module.End F ↥(IntermediateField.frobeniusPow F K m) :=
  let _ : Fintype F := Fintype.ofFinite F
  FiniteField.frobeniusLinearMap F ↥(IntermediateField.frobeniusPow F K m)

private lemma frobeniusEnd_apply {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {m : ℕ} (x : ↥(IntermediateField.frobeniusPow F K m)) :
    (frobeniusEnd F K m x : K) = (x : K) ^ Nat.card F := by
  let _ : Fintype F := Fintype.ofFinite F
  simp [frobeniusEnd, Nat.card_eq_fintype_card]

private lemma frobeniusEnd_pow_apply {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {m : ℕ} (d : ℕ) (x : ↥(IntermediateField.frobeniusPow F K m)) :
    ((frobeniusEnd F K m ^ d) x : K) = (x : K) ^ Nat.card F ^ d := by
  let _ : Fintype F := Fintype.ofFinite F
  simpa [frobeniusEnd, Nat.card_eq_fintype_card] using
    congrArg Subtype.val
      (FiniteField.frobeniusLinearMap_pow_apply F ↥(IntermediateField.frobeniusPow F K m) d x)

private lemma linearIndependent_pow_of_primitive {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m : ℕ} (hm : 0 < m)
    {α : K} (hα : α ∈ primitiveElements F K m) :
    LinearIndependent F fun i : Fin m ↦
      (⟨α ^ (i : ℕ), pow_mem (mem_primitiveElements.mp hα).1 (i : ℕ)⟩ :
        ↥(IntermediateField.frobeniusPow F K m)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  let P : F[X] := ∑ j : Fin m, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
  have hP0 : P = 0 := by
    by_contra hne
    have haev : Polynomial.aeval α P = 0 := by
      have hval := congrArg Subtype.val hc
      simpa [P, map_sum, Algebra.smul_def, IntermediateField.coe_sum] using hval
    have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd F α haev) hne
    have hlt : P.natDegree < m :=
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
        Nat.le_sub_one_of_lt ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt j.2)).trans_lt
        (Nat.sub_lt hm Nat.one_pos)
    have hmin := (mem_primitiveElements_iff_natDegree_minpoly m α).mp hα
    omega
  have hcoeff : P.coeff (i : ℕ) = 0 := by rw [hP0, Polynomial.coeff_zero]
  simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using hcoeff

/-- Ordered `F`-basis `(1, α, ..., α^(m-1))` of `frobeniusPow F K m` for `α ∈ primitiveElements F K
m` (`0 < m`). -/
noncomputable def powerBasisOfPrimitive {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m : ℕ} (hm : 0 < m)
    {α : K} (hα : α ∈ primitiveElements F K m) :
    Module.Basis (Fin m) F ↥(IntermediateField.frobeniusPow F K m) :=
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pow_of_primitive hm hα)
    (by rw [Fintype.card_fin, finrank_frobeniusPow_eq hm])

@[simp]
theorem powerBasisOfPrimitive_apply {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m : ℕ} (hm : 0 < m)
    {α : K} (hα : α ∈ primitiveElements F K m) (i : Fin m) :
    ((powerBasisOfPrimitive hm hα i : ↥(IntermediateField.frobeniusPow F K m)) : K) =
      α ^ (i : ℕ) := by
  simp [powerBasisOfPrimitive, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- The **Petr–Berlekamp matrix** of `α ∈ primitiveElements F K m` (`0 < m`): the matrix of the
`F`-linear Frobenius endomorphism `x ↦ x ^ Nat.card F` on `frobeniusPow F K m` with respect to
`powerBasisOfPrimitive hm hα`. -/
noncomputable def petrBerlekampMatrix {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m : ℕ} (hm : 0 < m)
    {α : K} (hα : α ∈ primitiveElements F K m) : Matrix (Fin m) (Fin m) F :=
  LinearMap.toMatrix (powerBasisOfPrimitive hm hα) (powerBasisOfPrimitive hm hα)
    (frobeniusEnd F K m)

/-- Definitional unfolding of `petrBerlekampMatrix`. -/
theorem petrBerlekampMatrix_def {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m : ℕ} (hm : 0 < m)
    {α : K} (hα : α ∈ primitiveElements F K m) :
    petrBerlekampMatrix hm hα =
      let _ : Fintype F := Fintype.ofFinite F
      LinearMap.toMatrix (powerBasisOfPrimitive hm hα) (powerBasisOfPrimitive hm hα)
        (FiniteField.frobeniusLinearMap F ↥(IntermediateField.frobeniusPow F K m)) := by
  rfl

private lemma repr_sum_basis {R ι M : Type*} [Semiring R] [Fintype ι]
    [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M) (c : ι → R) (i : ι) :
    b.repr (∑ k : ι, c k • b k) i = c i := by
  classical
  simp [map_sum, map_smul, Finsupp.single_apply]

private lemma colPoly_eq_sum {F : Type*} [Field F] {m n : ℕ} (hm : 0 < m)
    (C : Matrix (Fin m) (Fin n) F) (j : Fin n) :
    colPoly C j = ∑ i : Fin m, Polynomial.C (C i j) * Polynomial.X ^ (i : ℕ) := by
  rw [Polynomial.as_sum_range' (colPoly C j) m (natDegree_colPoly_lt hm C j),
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Polynomial.C_mul_X_pow_eq_monomial, coeff_colPoly]

/-- Column-action characterization of `petrBerlekampMatrix`: `petrBerlekampMatrix hm hα = A` iff
`(α ^ j) ^ Nat.card F = ∑ i, algebraMap F K (A i j) * α ^ i` for every `j : Fin m`. -/
theorem petrBerlekampMatrix_eq_iff {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m : ℕ} (hm : 0 < m)
    {α : K} (hα : α ∈ primitiveElements F K m) (A : Matrix (Fin m) (Fin m) F) :
    petrBerlekampMatrix hm hα = A ↔
      ∀ j : Fin m, (α ^ (j : ℕ)) ^ Nat.card F =
        ∑ i : Fin m, algebraMap F K (A i j) * α ^ (i : ℕ) := by
  let b := powerBasisOfPrimitive hm hα
  dsimp [petrBerlekampMatrix]
  constructor
  · intro hA j
    have hsum : frobeniusEnd F K m (b j) = ∑ i : Fin m, A i j • b i := by
      conv_lhs => rw [← b.sum_repr (frobeniusEnd F K m (b j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← LinearMap.toMatrix_apply b b (frobeniusEnd F K m) i j, hA]
    have hval := congrArg Subtype.val hsum
    simpa [b, frobeniusEnd_apply, Algebra.smul_def, IntermediateField.coe_sum,
      powerBasisOfPrimitive_apply] using hval
  · intro h
    apply Matrix.ext; intro i j
    have hcol : frobeniusEnd F K m (b j) = ∑ k : Fin m, A k j • b k := by
      apply Subtype.ext
      simpa [b, frobeniusEnd_apply, Algebra.smul_def, IntermediateField.coe_sum,
        powerBasisOfPrimitive_apply] using h j
    rw [LinearMap.toMatrix_apply, hcol, repr_sum_basis]

/-- **Matrix Fixed-Point Criterion**: `(petrBerlekampMatrix hm hα ^ d - 1) * C = 0` iff every
column polynomial evaluation `Polynomial.aeval α (colPoly C j)` lies in `frobeniusPow F K d`. -/
theorem petrBerlekampMatrix_pow_sub_one_mul_eq_zero_iff {F K : Type*} [Field F] [Finite F]
    [Field K] [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m n : ℕ} (hm : 0 < m)
    {α : K} (hα : α ∈ primitiveElements F K m) (C : Matrix (Fin m) (Fin n) F) (d : ℕ) :
    (petrBerlekampMatrix hm hα ^ d - 1) * C = 0 ↔
      ∀ j : Fin n, Polynomial.aeval α (colPoly C j) ∈ IntermediateField.frobeniusPow F K d := by
  let b := powerBasisOfPrimitive hm hα
  let E := IntermediateField.frobeniusPow F K m
  have hα_mem : α ∈ E := (mem_primitiveElements.mp hα).1
  let y : Fin n → E := fun j ↦ ⟨Polynomial.aeval α (colPoly C j),
    (Polynomial.aeval_algHom_apply E.val (⟨α, hα_mem⟩ : E) (colPoly C j)).symm ▸
      (Polynomial.aeval (⟨α, hα_mem⟩ : E) (colPoly C j)).2⟩
  have hy_sum : ∀ j : Fin n, y j = ∑ i : Fin m, C i j • b i := fun j ↦ Subtype.ext <| by
    simp [b, y, colPoly_eq_sum hm C j, map_sum, Algebra.smul_def, powerBasisOfPrimitive_apply]
  have hy_repr : ∀ (j : Fin n) (k : Fin m), b.repr (y j) k = C k j := fun j k ↦ by
    rw [hy_sum j, repr_sum_basis]
  let M : Matrix (Fin m) (Fin n) F := (petrBerlekampMatrix hm hα ^ d - 1) * C
  have hentry : ∀ (i : Fin m) (j : Fin n),
      M i j = b.repr ((frobeniusEnd F K m ^ d) (y j) - y j) i := fun i j ↦ by
    have hmul : M i j = ((petrBerlekampMatrix hm hα ^ d - 1) *ᵥ ⇑(b.repr (y j))) i := by
      dsimp [M]; rw [Matrix.mul_apply]; simp [Matrix.mulVec, dotProduct, hy_repr]
    dsimp [petrBerlekampMatrix] at hmul
    rw [hmul, Matrix.sub_mulVec, Matrix.one_mulVec, LinearMap.toMatrix_pow,
      LinearMap.toMatrix_mulVec_repr]
    dsimp [b]
    simp
  change M = 0 ↔ _
  rw [← Matrix.ext_iff]
  simp only [Matrix.zero_apply, hentry]
  constructor
  · intro h j
    have h0 : b.repr ((frobeniusEnd F K m ^ d) (y j) - y j) = 0 :=
      Finsupp.ext fun i ↦ h i j
    have hsub : (frobeniusEnd F K m ^ d) (y j) - y j = 0 := b.repr.injective (by simpa using h0)
    have hval := congrArg Subtype.val (sub_eq_zero.mp hsub)
    rw [frobeniusEnd_pow_apply] at hval
    exact IntermediateField.mem_frobeniusPow.mpr hval
  · intro h i j
    have hval : ((frobeniusEnd F K m ^ d) (y j) : K) = (y j : K) := by
      rw [frobeniusEnd_pow_apply]
      exact IntermediateField.mem_frobeniusPow.mp (h j)
    have h0 : (frobeniusEnd F K m ^ d) (y j) - y j = 0 := sub_eq_zero.mpr (Subtype.ext hval)
    rw [h0, map_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- **Proposition 3.9 (Petr–Berlekamp Matrix Criterion for Conjugate Cancellation)**: for coprime
`m, n > 0`, `phiOp F K (bivariateFromMatrix C)` satisfies conjugate cancellation on `(α, β)` iff
`(A ^ (m / p) - 1) * C ≠ 0` for all prime divisors `p ∣ m` and `(B ^ (n / p) - 1) * Cᵀ ≠ 0` for
all prime divisors `p ∣ n`, where `A, B` are the Petr–Berlekamp matrices of `α, β`. -/
theorem satisfiesConjugateCancellationFor_iff_petrBerlekamp {F K : Type*} [Field F] [Finite F]
    [Field K] [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (hcop : Nat.Coprime m n) (C : Matrix (Fin m) (Fin n) F) {α β : K}
    (hα : α ∈ primitiveElements F K m) (hβ : β ∈ primitiveElements F K n) :
    SatisfiesConjugateCancellationFor F K (phiOp F K (bivariateFromMatrix C)) m n α β ↔
      (∀ p ∈ m.primeFactors, (petrBerlekampMatrix hm hα ^ (m / p) - 1) * C ≠ 0) ∧
      (∀ p ∈ n.primeFactors, (petrBerlekampMatrix hn hβ ^ (n / p) - 1) * Cᵀ ≠ 0) := by
  have hα_mem := (mem_primitiveElements.mp hα).1
  have hβ_mem := (mem_primitiveElements.mp hβ).1
  have hmem_col : ∀ j : Fin n, Polynomial.aeval α (colPoly C j) ∈
      IntermediateField.frobeniusPow F K m := fun j ↦
    (Polynomial.aeval_algHom_apply (IntermediateField.frobeniusPow F K m).val
      (⟨α, hα_mem⟩ : IntermediateField.frobeniusPow F K m) (colPoly C j)).symm ▸
      (Polynomial.aeval (⟨α, hα_mem⟩ : IntermediateField.frobeniusPow F K m) (colPoly C j)).2
  have hmem_row : ∀ i : Fin m, Polynomial.aeval β (rowPoly C i) ∈
      IntermediateField.frobeniusPow F K n := fun i ↦
    (Polynomial.aeval_algHom_apply (IntermediateField.frobeniusPow F K n).val
      (⟨β, hβ_mem⟩ : IntermediateField.frobeniusPow F K n) (rowPoly C i)).symm ▸
      (Polynomial.aeval (⟨β, hβ_mem⟩ : IntermediateField.frobeniusPow F K n) (rowPoly C i)).2
  rw [satisfiesConjugateCancellationFor_bivariateFromMatrix_iff hm hn hcop C hα hβ,
    adjoin_range_eq_frobeniusPow_iff_forall_prime_dvd hm hmem_col,
    adjoin_range_eq_frobeniusPow_iff_forall_prime_dvd hn hmem_row]
  simp only [Nat.mem_primeFactors, ne_eq, and_imp]
  refine and_congr ?_ ?_
  · refine ⟨fun h p hp hpm _ h0 ↦ ?_, fun h p hp hpm ↦ ?_⟩
    · obtain ⟨j, hj⟩ := h p hp hpm
      exact hj (IntermediateField.mem_frobeniusPow.mp
        ((petrBerlekampMatrix_pow_sub_one_mul_eq_zero_iff hm hα C (m / p)).mp h0 j))
    · by_contra hnot; push Not at hnot
      exact h p hp hpm hm.ne' ((petrBerlekampMatrix_pow_sub_one_mul_eq_zero_iff hm hα C (m / p)).mpr
        fun j ↦ IntermediateField.mem_frobeniusPow.mpr (hnot j))
  · refine ⟨fun h p hp hpn _ h0 ↦ ?_, fun h p hp hpn ↦ ?_⟩
    · obtain ⟨i, hi⟩ := h p hp hpn
      have hi' : Polynomial.aeval β (colPoly Cᵀ i) ∈
          IntermediateField.frobeniusPow F K (n / p) :=
        (petrBerlekampMatrix_pow_sub_one_mul_eq_zero_iff hn hβ Cᵀ (n / p)).mp h0 i
      rw [← rowPoly_eq_colPoly_transpose, IntermediateField.mem_frobeniusPow] at hi'
      exact hi hi'
    · by_contra hnot; push Not at hnot
      exact h p hp hpn hn.ne' ((petrBerlekampMatrix_pow_sub_one_mul_eq_zero_iff hn hβ Cᵀ
        (n / p)).mpr fun i ↦ by
          rw [← rowPoly_eq_colPoly_transpose, IntermediateField.mem_frobeniusPow]
          exact hnot i)

end PetrBerlekamp

/-! ### 5. Worked $\mathbb{F}_3$ Example (Example 3.10) -/

section Example310

/-- Degree-4 monic irreducible polynomial `f = X^4 + X^2 + 2` over `ZMod 3` in Example 3.10. -/
noncomputable def example310_f : (ZMod 3)[X] :=
  Polynomial.X ^ 4 + Polynomial.X ^ 2 + 2

/-- Degree-3 monic irreducible polynomial `g = X^3 + 2 * X + 1` over `ZMod 3` in Example 3.10. -/
noncomputable def example310_g : (ZMod 3)[X] :=
  Polynomial.X ^ 3 + 2 * Polynomial.X + 1

/-- Petr–Berlekamp matrix `A` for `f = X^4 + X^2 + 2` over `ZMod 3` in Example 3.10. -/
def example310_A : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1
    | 0, 2 => 2
    | 1, 3 => 2
    | 2, 2 => 2
    | 3, 1 => 1
    | _, _ => 0

/-- Petr–Berlekamp matrix `B` for `g = X^3 + 2 * X + 1` over `ZMod 3` in Example 3.10. -/
def example310_B : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => 2
    | 0, 2 => 1
    | 1, 1 => 1
    | 1, 2 => 1
    | 2, 2 => 1
    | _, _ => 0

/-- Coefficient matrix `C_φ` for `φ(z₁, z₂) = z₁^2 + z₂^2 + z₁ + 2*z₂` in Example 3.10. -/
def example310_C_phi : Matrix (Fin 4) (Fin 3) (ZMod 3) :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 1 => 2
    | 0, 2 => 1
    | 1, 0 => 1
    | 2, 0 => 1
    | _, _ => 0

/-- Coefficient matrix `C_ζ` for `ζ(z₁, z₂) = z₁^2 + z₂^2 + 2*z₂` in Example 3.10. -/
def example310_C_zeta : Matrix (Fin 4) (Fin 3) (ZMod 3) :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 1 => 2
    | 0, 2 => 1
    | 2, 0 => 1
    | _, _ => 0

private noncomputable def hornerPolyZ3 (cs : List (ZMod 3)) : (ZMod 3)[X] :=
  cs.foldr (fun c acc ↦ Polynomial.C c + Polynomial.X * acc) 0

private lemma degree_hornerPolyZ3_lt (cs : List (ZMod 3)) :
    (hornerPolyZ3 cs).degree < (cs.length : ℕ) := by
  induction cs with
  | nil => simp [hornerPolyZ3]
  | cons c cs ih =>
    rw [hornerPolyZ3, List.foldr_cons, List.length_cons]
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos _)
    · refine ((Polynomial.degree_mul_le Polynomial.X (hornerPolyZ3 cs)).trans
        (add_le_add_left (Polynomial.degree_X_le (R := ZMod 3)) _)).trans_lt ?_
      rw [add_comm (1 : WithBot ℕ), Nat.cast_succ]
      exact WithBot.add_lt_add_right (by simp) ih

private lemma monic_and_natDegree_of_eq_horner {p : (ZMod 3)[X]} (cs : List (ZMod 3))
    (hp : p = Polynomial.X ^ cs.length + hornerPolyZ3 cs) :
    p.Monic ∧ p.natDegree = cs.length := by
  have hlt := degree_hornerPolyZ3_lt cs
  refine ⟨hp ▸ Polynomial.monic_X_pow_add hlt, ?_⟩
  rw [hp]
  have hdeg : (Polynomial.X ^ cs.length + hornerPolyZ3 cs).degree = (cs.length : WithBot ℕ) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by simpa using hlt), Polynomial.degree_X_pow]
  exact Polynomial.natDegree_eq_of_degree_eq_some hdeg

private lemma eq_quad_of_natDegree_le_two {p : (ZMod 3)[X]} (hp : p.natDegree ≤ 2) :
    p = Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 0) := by
  ext k
  rcases Nat.lt_trichotomy k 2 with hk | rfl | hk
  · interval_cases k <;> simp
  · simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hk)]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
      show k ≠ 2 by omega, show (1 : ℕ) ≠ k by omega, show k ≠ 0 by omega]

private lemma monic_factor_pair_of_dvd {f q : (ZMod 3)[X]} (hf_mon : f.Monic)
    (hq_lt : q.degree ≤ ↑(f.natDegree / 2)) (hq_dvd : q ∣ f) (hqu : ¬ IsUnit q) :
    ∃ (q' r' : (ZMod 3)[X]), f = q' * r' ∧ q'.Monic ∧ r'.Monic ∧
      0 < q'.natDegree ∧ q'.natDegree ≤ f.natDegree / 2 ∧
      q'.natDegree + r'.natDegree = f.natDegree := by
  rcases hq_dvd with ⟨r, hqr⟩
  have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hqr; exact hf_mon.ne_zero hqr
  have hq_pos : 0 < q.natDegree := by
    by_contra h0
    have hdeg0 : q.natDegree = 0 := by omega
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : q.coeff 0 ≠ 0 := fun hc ↦ hq0 (by rw [hqC, hc, map_zero])
    exact hqu (hqC ▸ Polynomial.isUnit_C.mpr (Ne.isUnit hc0))
  have hq_le : q.natDegree ≤ f.natDegree / 2 := Polynomial.natDegree_le_of_degree_le hq_lt
  have hqlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
  let q' := Polynomial.C q.leadingCoeff⁻¹ * q
  let r' := Polynomial.C q.leadingCoeff * r
  have hq'mon : q'.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hqlc]
  have hfr' : f = q' * r' := by
    rw [hqr]; dsimp [q', r']
    calc q * r = Polynomial.C (q.leadingCoeff⁻¹ * q.leadingCoeff) * (q * r) := by
          rw [inv_mul_cancel₀ hqlc, map_one, one_mul]
      _ = (Polynomial.C q.leadingCoeff⁻¹ * q) * (Polynomial.C q.leadingCoeff * r) := by
          rw [map_mul]; ring
  have hr'0 : r' ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hfr'; exact hf_mon.ne_zero hfr'
  have hr'mon : r'.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hfr'
    rw [hf_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hq'mon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq'deg : q'.natDegree = q.natDegree := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hqlc)]
  have hsum : q'.natDegree + r'.natDegree = f.natDegree := by
    rw [hfr', Polynomial.natDegree_mul hq'mon.ne_zero hr'0]
  exact ⟨q', r', hfr', hq'mon, hr'mon, hq'deg ▸ hq_pos, hq'deg ▸ hq_le, hsum⟩

/-- `example310_f` is monic of degree 4. -/
theorem monic_and_natDegree_example310_f :
    example310_f.Monic ∧ example310_f.natDegree = 4 :=
  monic_and_natDegree_of_eq_horner [2, 0, 1, 0]
    (by simp [example310_f, hornerPolyZ3, map_ofNat]; ring)

theorem monic_example310_f : example310_f.Monic := monic_and_natDegree_example310_f.1
theorem natDegree_example310_f : example310_f.natDegree = 4 := monic_and_natDegree_example310_f.2

/-- `example310_f = X^4 + X^2 + 2` is irreducible over `ZMod 3`. -/
theorem irreducible_example310_f : Irreducible example310_f := by
  have hf_ne1 : example310_f ≠ 1 := fun h1 ↦ by
    have := natDegree_example310_f; rw [h1, Polynomial.natDegree_one] at this; omega
  rw [monic_example310_f.irreducible_iff_degree_lt hf_ne1]
  intro q hq_lt hq_dvd
  by_contra hqu
  obtain ⟨q', r', hfr', hq'mon, hr'mon, hq'pos, hq'le, hsum⟩ :=
    monic_factor_pair_of_dvd monic_example310_f hq_lt hq_dvd hqu
  rw [natDegree_example310_f] at hq'le hsum
  have hq'deg : q'.natDegree = 1 ∨ q'.natDegree = 2 := by omega
  rcases hq'deg with h1 | h2
  · have hq'eq : q' = Polynomial.X + Polynomial.C (q'.coeff 0) := by
      have h := Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
      have hc1 : q'.coeff 1 = 1 := h1 ▸ hq'mon.leadingCoeff
      simpa [hc1] using h
    have hq0 : Polynomial.eval (-q'.coeff 0) q' = 0 := by
      calc Polynomial.eval (-q'.coeff 0) q'
          = Polynomial.eval (-q'.coeff 0) (Polynomial.X + Polynomial.C (q'.coeff 0)) :=
            congrArg _ hq'eq
        _ = 0 := by simp
    have hev := congrArg (Polynomial.eval (-q'.coeff 0)) hfr'
    rw [Polynomial.eval_mul, hq0, zero_mul] at hev
    have hroot : (-q'.coeff 0) ^ 4 + (-q'.coeff 0) ^ 2 + 2 = 0 := by
      simpa [example310_f] using hev
    exact (by decide : ∀ x : ZMod 3, x ^ 4 + x ^ 2 + 2 ≠ 0) (-q'.coeff 0) hroot
  · have hr'2 : r'.natDegree = 2 := by omega
    have hq'eq : q' = Polynomial.X ^ 2 + Polynomial.C (q'.coeff 1) * Polynomial.X +
        Polynomial.C (q'.coeff 0) := by
      have h := eq_quad_of_natDegree_le_two h2.le
      have hc2 : q'.coeff 2 = 1 := h2 ▸ hq'mon.leadingCoeff
      simpa [hc2] using h
    have hr'eq : r' = Polynomial.X ^ 2 + Polynomial.C (r'.coeff 1) * Polynomial.X +
        Polynomial.C (r'.coeff 0) := by
      have h := eq_quad_of_natDegree_le_two hr'2.le
      have hc2 : r'.coeff 2 = 1 := hr'2 ▸ hr'mon.leadingCoeff
      simpa [hc2] using h
    let a := q'.coeff 1; let b := q'.coeff 0; let c := r'.coeff 1; let d := r'.coeff 0
    have hmul : (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b) *
        (Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C d) =
        Polynomial.X ^ 4 + Polynomial.C (a + c) * Polynomial.X ^ 3 +
          Polynomial.C (b + d + a * c) * Polynomial.X ^ 2 +
          Polynomial.C (a * d + b * c) * Polynomial.X + Polynomial.C (b * d) := by
      simp only [map_add, map_mul]; ring
    have hfr'' : example310_f = Polynomial.X ^ 4 + Polynomial.C (a + c) * Polynomial.X ^ 3 +
        Polynomial.C (b + d + a * c) * Polynomial.X ^ 2 +
        Polynomial.C (a * d + b * c) * Polynomial.X + Polynomial.C (b * d) := by
      calc example310_f = q' * r' := hfr'
        _ = (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b) *
            (Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C d) := by
          rw [hq'eq, hr'eq]
        _ = _ := hmul
    have hc3 := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 3) hfr''
    have hc2 := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 2) hfr''
    have hc1 := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 1) hfr''
    have hc0 := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 0) hfr''
    simp only [example310_f, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      Polynomial.coeff_ofNat_zero, Polynomial.coeff_ofNat_succ] at hc3 hc2 hc1 hc0
    norm_num at hc3 hc2 hc1 hc0
    exact (by decide : ∀ x y z w : ZMod 3,
      ¬ (x + z = 0 ∧ y + w + x * z = 1 ∧ x * w + y * z = 0 ∧ y * w = 2)) a b c d
      ⟨hc3.symm, hc2.symm, hc1.symm, hc0.symm⟩

/-- `example310_g` is monic of degree 3. -/
theorem monic_and_natDegree_example310_g :
    example310_g.Monic ∧ example310_g.natDegree = 3 :=
  monic_and_natDegree_of_eq_horner [1, 2, 0]
    (by simp [example310_g, hornerPolyZ3, map_ofNat]; ring)

theorem monic_example310_g : example310_g.Monic := monic_and_natDegree_example310_g.1
theorem natDegree_example310_g : example310_g.natDegree = 3 := monic_and_natDegree_example310_g.2

/-- `example310_g = X^3 + 2*X + 1` is irreducible over `ZMod 3`. -/
theorem irreducible_example310_g : Irreducible example310_g := by
  have hg_ne1 : example310_g ≠ 1 := fun h1 ↦ by
    have := natDegree_example310_g; rw [h1, Polynomial.natDegree_one] at this; omega
  rw [monic_example310_g.irreducible_iff_degree_lt hg_ne1]
  intro q hq_lt hq_dvd
  by_contra hqu
  obtain ⟨q', _, hgr', hq'mon, _, hq'pos, hq'le, _⟩ :=
    monic_factor_pair_of_dvd monic_example310_g hq_lt hq_dvd hqu
  rw [natDegree_example310_g] at hq'le
  have hq'deg : q'.natDegree = 1 := by omega
  have hq'eq : q' = Polynomial.X + Polynomial.C (q'.coeff 0) := by
    have h := Polynomial.eq_X_add_C_of_natDegree_le_one hq'deg.le
    have hc1 : q'.coeff 1 = 1 := hq'deg ▸ hq'mon.leadingCoeff
    simpa [hc1] using h
  have hq0 : Polynomial.eval (-q'.coeff 0) q' = 0 := by
    calc Polynomial.eval (-q'.coeff 0) q'
        = Polynomial.eval (-q'.coeff 0) (Polynomial.X + Polynomial.C (q'.coeff 0)) :=
          congrArg _ hq'eq
      _ = 0 := by simp
  have hev := congrArg (Polynomial.eval (-q'.coeff 0)) hgr'
  rw [Polynomial.eval_mul, hq0, zero_mul] at hev
  have hroot : (-q'.coeff 0) ^ 3 + 2 * (-q'.coeff 0) + 1 = 0 := by
    simpa [example310_g] using hev
  exact (by decide : ∀ x : ZMod 3, x ^ 3 + 2 * x + 1 ≠ 0) (-q'.coeff 0) hroot

private lemma charP_three_of_algebra_zmod3 {K : Type*} [Field K] [Algebra (ZMod 3) K] :
    (3 : K) = 0 := by
  have h := congrArg (algebraMap (ZMod 3) K) (by decide : (3 : ZMod 3) = 0)
  simpa only [map_ofNat, map_zero] using h

/-- For any root `α : K` of `example310_f`, `α ∈ primitiveElements (ZMod 3) K 4` and its
Petr–Berlekamp matrix is `example310_A`. -/
theorem petrBerlekampMatrix_example310_f {K : Type*} [Field K] [Algebra (ZMod 3) K]
    [Algebra.IsAlgebraic (ZMod 3) K] [IsAlgClosed K] {α : K}
    (hα : Polynomial.aeval α example310_f = 0) :
    ∃ hα_prim : α ∈ primitiveElements (ZMod 3) K 4,
      petrBerlekampMatrix (by decide : 0 < 4) hα_prim = example310_A := by
  have hmin : minpoly (ZMod 3) α = example310_f :=
    (minpoly.eq_of_irreducible_of_monic irreducible_example310_f hα monic_example310_f).symm
  have hα_prim : α ∈ primitiveElements (ZMod 3) K 4 :=
    (mem_primitiveElements_iff_natDegree_minpoly 4 α).mpr (by rw [hmin, natDegree_example310_f])
  refine ⟨hα_prim, (petrBerlekampMatrix_eq_iff (by decide : 0 < 4) hα_prim example310_A).mpr
    fun j ↦ ?_⟩
  have h3 : (3 : K) = 0 := charP_three_of_algebra_zmod3
  have hf : α ^ 4 + α ^ 2 + 2 = 0 := by simpa [example310_f, map_ofNat] using hα
  rw [Nat.card_zmod, Fin.sum_univ_four]
  fin_cases j <;> simp only [Fin.isValue, example310_A, Matrix.of_apply, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  · simp
  · simp
  · simp [map_ofNat]; linear_combination (α ^ 2 - 1) * hf - α ^ 2 * h3
  · simp [map_ofNat]; linear_combination α * (α ^ 4 - α ^ 2 - 1) * hf + α ^ 3 * h3

/-- For any root `β : K` of `example310_g`, `β ∈ primitiveElements (ZMod 3) K 3` and its
Petr–Berlekamp matrix is `example310_B`. -/
theorem petrBerlekampMatrix_example310_g {K : Type*} [Field K] [Algebra (ZMod 3) K]
    [Algebra.IsAlgebraic (ZMod 3) K] [IsAlgClosed K] {β : K}
    (hβ : Polynomial.aeval β example310_g = 0) :
    ∃ hβ_prim : β ∈ primitiveElements (ZMod 3) K 3,
      petrBerlekampMatrix (by decide : 0 < 3) hβ_prim = example310_B := by
  have hmin : minpoly (ZMod 3) β = example310_g :=
    (minpoly.eq_of_irreducible_of_monic irreducible_example310_g hβ monic_example310_g).symm
  have hβ_prim : β ∈ primitiveElements (ZMod 3) K 3 :=
    (mem_primitiveElements_iff_natDegree_minpoly 3 β).mpr (by rw [hmin, natDegree_example310_g])
  refine ⟨hβ_prim, (petrBerlekampMatrix_eq_iff (by decide : 0 < 3) hβ_prim example310_B).mpr
    fun j ↦ ?_⟩
  have h3 : (3 : K) = 0 := charP_three_of_algebra_zmod3
  have hg : β ^ 3 + 2 * β + 1 = 0 := by simpa [example310_g, map_ofNat] using hβ
  rw [Nat.card_zmod, Fin.sum_univ_three]
  fin_cases j <;> simp only [Fin.isValue, example310_B, Matrix.of_apply, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  · simp
  · simp [map_ofNat]; linear_combination hg - (β + 1) * h3
  · simp; linear_combination (β ^ 3 + β + 2) * hg - (β + 1) * (β ^ 3 + β + 1) * h3

/-- Explicit matrix products in Example 3.10. -/
theorem example310_matrix_checks :
    (example310_A ^ 2 - 1) * example310_C_phi =
        Matrix.of (fun (i : Fin 4) (j : Fin 3) ↦ if i = 1 ∧ j = 0 then 1 else 0) ∧
      (example310_A ^ 2 - 1) * example310_C_phi ≠ 0 ∧
      (example310_B - 1) * example310_C_phiᵀ ≠ 0 ∧
      (example310_A ^ 2 - 1) * example310_C_zeta = 0 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

private structure F3Cube where
  c0 : ZMod 3
  c1 : ZMod 3
  c2 : ZMod 3
  deriving DecidableEq

private def F3Cube.add (x y : F3Cube) : F3Cube :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩

private def F3Cube.mul (x y : F3Cube) : F3Cube :=
  let p0 := x.c0 * y.c0
  let p1 := x.c0 * y.c1 + x.c1 * y.c0
  let p2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let p3 := x.c1 * y.c2 + x.c2 * y.c1
  let p4 := x.c2 * y.c2
  ⟨p0 + 2 * p3, p1 + p3 + 2 * p4, p2 + p4⟩

private noncomputable def F3Cube.eval {K : Type*} [Field K] [Algebra (ZMod 3) K]
    (β : K) (x : F3Cube) : K :=
  algebraMap (ZMod 3) K x.c0 + algebraMap (ZMod 3) K x.c1 * β +
    algebraMap (ZMod 3) K x.c2 * β ^ 2

private lemma F3Cube.eval_add {K : Type*} [Field K] [Algebra (ZMod 3) K]
    (β : K) (x y : F3Cube) : (x.add y).eval β = x.eval β + y.eval β := by
  simp [F3Cube.add, F3Cube.eval, map_add]; ring

private lemma F3Cube.eval_mul {K : Type*} [Field K] [Algebra (ZMod 3) K]
    {β : K} (hβ : Polynomial.aeval β example310_g = 0) (x y : F3Cube) :
    (x.mul y).eval β = x.eval β * y.eval β := by
  have hg : β ^ 3 + 2 * β + 1 = 0 := by simpa [example310_g, map_ofNat] using hβ
  have h3 : (3 : K) = 0 := charP_three_of_algebra_zmod3
  simp only [F3Cube.mul, F3Cube.eval, map_add, map_mul, map_ofNat]
  let a0 := algebraMap (ZMod 3) K x.c0; let a1 := algebraMap (ZMod 3) K x.c1
  let a2 := algebraMap (ZMod 3) K x.c2; let b0 := algebraMap (ZMod 3) K y.c0
  let b1 := algebraMap (ZMod 3) K y.c1; let b2 := algebraMap (ZMod 3) K y.c2
  change (a0 * b0 + 2 * (a1 * b2 + a2 * b1)) +
      (a0 * b1 + a1 * b0 + (a1 * b2 + a2 * b1) + 2 * (a2 * b2)) * β +
      (a0 * b2 + a1 * b1 + a2 * b0 + a2 * b2) * β ^ 2 =
    (a0 + a1 * β + a2 * β ^ 2) * (b0 + b1 * β + b2 * β ^ 2)
  linear_combination -(a1 * b2 + a2 * b1 + a2 * b2 * β) * hg +
    ((a1 * b2 + a2 * b1) * (β + 1) + a2 * b2 * (β ^ 2 + β)) * h3

private structure F3Poly4 where
  a0 : F3Cube
  a1 : F3Cube
  a2 : F3Cube
  a3 : F3Cube
  deriving DecidableEq

private def F3Poly4.zero : F3Poly4 :=
  ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩

private def F3Poly4.const (c : ZMod 3) : F3Poly4 :=
  ⟨⟨c, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩

private def F3Poly4.add (x y : F3Poly4) : F3Poly4 :=
  ⟨x.a0.add y.a0, x.a1.add y.a1, x.a2.add y.a2, x.a3.add y.a3⟩

private def F3Poly4.mul (x y : F3Poly4) : F3Poly4 :=
  let s0 := x.a0.mul y.a0
  let s1 := (x.a0.mul y.a1).add (x.a1.mul y.a0)
  let s2 := ((x.a0.mul y.a2).add (x.a1.mul y.a1)).add (x.a2.mul y.a0)
  let s3 := (((x.a0.mul y.a3).add (x.a1.mul y.a2)).add (x.a2.mul y.a1)).add (x.a3.mul y.a0)
  let s4 := ((x.a1.mul y.a3).add (x.a2.mul y.a2)).add (x.a3.mul y.a1)
  let s5 := (x.a2.mul y.a3).add (x.a3.mul y.a2)
  let s6 := x.a3.mul y.a3
  ⟨(s0.add s4).add (s6.add s6), s1.add s5, ((s2.add s4).add s4).add (s6.add s6),
    (s3.add s5).add s5⟩

private noncomputable def F3Poly4.eval {K : Type*} [Field K] [Algebra (ZMod 3) K]
    (α β : K) (x : F3Poly4) : K :=
  x.a0.eval β + x.a1.eval β * α + x.a2.eval β * α ^ 2 + x.a3.eval β * α ^ 3

private lemma F3Poly4.eval_add {K : Type*} [Field K] [Algebra (ZMod 3) K]
    (α β : K) (x y : F3Poly4) : (x.add y).eval α β = x.eval α β + y.eval α β := by
  simp only [F3Poly4.add, F3Poly4.eval, F3Cube.eval_add]; ring

private lemma F3Poly4.eval_mul {K : Type*} [Field K] [Algebra (ZMod 3) K]
    {α β : K} (hα : Polynomial.aeval α example310_f = 0)
    (hβ : Polynomial.aeval β example310_g = 0) (x y : F3Poly4) :
    (x.mul y).eval α β = x.eval α β * y.eval α β := by
  have hf : α ^ 4 + α ^ 2 + 2 = 0 := by simpa [example310_f, map_ofNat] using hα
  have h3 : (3 : K) = 0 := charP_three_of_algebra_zmod3
  simp only [F3Poly4.mul, F3Poly4.eval, F3Cube.eval_add, F3Cube.eval_mul hβ]
  let a0 := x.a0.eval β; let a1 := x.a1.eval β; let a2 := x.a2.eval β; let a3 := x.a3.eval β
  let b0 := y.a0.eval β; let b1 := y.a1.eval β; let b2 := y.a2.eval β; let b3 := y.a3.eval β
  change (a0 * b0 + (a1 * b3 + a2 * b2 + a3 * b1) + (a3 * b3 + a3 * b3)) +
      (a0 * b1 + a1 * b0 + (a2 * b3 + a3 * b2)) * α +
      (a0 * b2 + a1 * b1 + a2 * b0 + (a1 * b3 + a2 * b2 + a3 * b1) +
        (a1 * b3 + a2 * b2 + a3 * b1) + (a3 * b3 + a3 * b3)) * α ^ 2 +
      (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + (a2 * b3 + a3 * b2) +
        (a2 * b3 + a3 * b2)) * α ^ 3 =
    (a0 + a1 * α + a2 * α ^ 2 + a3 * α ^ 3) * (b0 + b1 * α + b2 * α ^ 2 + b3 * α ^ 3)
  linear_combination -((a1 * b3 + a2 * b2 + a3 * b1) + (a2 * b3 + a3 * b2) * α +
      a3 * b3 * (α ^ 2 - 1)) * hf +
    ((a1 * b3 + a2 * b2 + a3 * b1) * (α ^ 2 + 1) + (a2 * b3 + a3 * b2) * (α ^ 3 + α) +
      a3 * b3 * α ^ 2) * h3

private def hornerF3Poly4 (cs : List (ZMod 3)) (x : F3Poly4) : F3Poly4 :=
  cs.foldr (fun c acc ↦ (F3Poly4.const c).add (x.mul acc)) F3Poly4.zero

private lemma aeval_hornerPolyZ3_F3Poly4 {K : Type*} [Field K] [Algebra (ZMod 3) K]
    {α β : K} (hα : Polynomial.aeval α example310_f = 0)
    (hβ : Polynomial.aeval β example310_g = 0) (cs : List (ZMod 3)) (x : F3Poly4) :
    Polynomial.aeval (x.eval α β) (hornerPolyZ3 cs) = (hornerF3Poly4 cs x).eval α β := by
  induction cs with
  | nil => simp [hornerPolyZ3, hornerF3Poly4, F3Poly4.zero, F3Poly4.eval, F3Cube.eval]
  | cons c cs ih =>
    rw [hornerPolyZ3, List.foldr_cons, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      hornerF3Poly4, List.foldr_cons, F3Poly4.eval_add, F3Poly4.eval_mul hα hβ]
    change algebraMap (ZMod 3) K c +
        F3Poly4.eval α β x * Polynomial.aeval (F3Poly4.eval α β x) (hornerPolyZ3 cs) =
      (F3Poly4.const c).eval α β + F3Poly4.eval α β x * (hornerF3Poly4 cs x).eval α β
    rw [ih]
    congr 1; simp [F3Poly4.const, F3Poly4.eval, F3Cube.eval]

private lemma phiOp_example310_phi_eq {K : Type*} [Field K] [Algebra (ZMod 3) K] (α β : K) :
    phiOp (ZMod 3) K (bivariateFromMatrix example310_C_phi) α β =
      F3Poly4.eval α β ⟨⟨0, 2, 1⟩, ⟨1, 0, 0⟩, ⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩ := by
  rw [phiOp_bivariateFromMatrix, Fin.sum_univ_four]
  simp [Fin.sum_univ_three, example310_C_phi, F3Poly4.eval, F3Cube.eval]

private lemma phiOp_example310_zeta_eq {K : Type*} [Field K] [Algebra (ZMod 3) K] (α β : K) :
    phiOp (ZMod 3) K (bivariateFromMatrix example310_C_zeta) α β =
      F3Poly4.eval α β ⟨⟨0, 2, 1⟩, ⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩ := by
  rw [phiOp_bivariateFromMatrix, Fin.sum_univ_four]
  simp [Fin.sum_univ_three, example310_C_zeta, F3Poly4.eval, F3Cube.eval]

/-- **Example 3.10 ($\phi$-product)**: `example310_C_phi` satisfies conjugate cancellation on roots
`α, β` of `example310_f, example310_g`, and `composedProduct (ZMod 3) K _ example310_f
example310_g` is irreducible and equals `X^12 + X^11 + X^10 + X^8 + 2*X^7 + X^6 + X^5 + X^3 +
2*X^2 + X + 2`. -/
theorem example310_phi_cc_and_irreducible {K : Type*} [Field K] [Algebra (ZMod 3) K]
    [Algebra.IsAlgebraic (ZMod 3) K] [IsAlgClosed K] {α β : K}
    (hα : Polynomial.aeval α example310_f = 0) (hβ : Polynomial.aeval β example310_g = 0) :
    SatisfiesConjugateCancellationFor (ZMod 3) K
        (phiOp (ZMod 3) K (bivariateFromMatrix example310_C_phi)) 4 3 α β ∧
      Irreducible (composedProduct (ZMod 3) K
        (phiOp (ZMod 3) K (bivariateFromMatrix example310_C_phi)) example310_f example310_g) ∧
      composedProduct (ZMod 3) K (phiOp (ZMod 3) K (bivariateFromMatrix example310_C_phi))
        example310_f example310_g =
        Polynomial.X ^ 12 + Polynomial.X ^ 11 + Polynomial.X ^ 10 + Polynomial.X ^ 8 +
          2 * Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 3 +
          2 * Polynomial.X ^ 2 + Polynomial.X + 2 := by
  obtain ⟨hα_prim, hA⟩ := petrBerlekampMatrix_example310_f hα
  obtain ⟨hβ_prim, hB⟩ := petrBerlekampMatrix_example310_g hβ
  have hcc : SatisfiesConjugateCancellationFor (ZMod 3) K
      (phiOp (ZMod 3) K (bivariateFromMatrix example310_C_phi)) 4 3 α β := by
    rw [satisfiesConjugateCancellationFor_iff_petrBerlekamp (by decide) (by decide) (by decide)
      example310_C_phi hα_prim hβ_prim, hA, hB]
    have hp4 : (4 : ℕ).primeFactors = {2} := by
      simpa using Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) (by decide : Nat.Prime 2)
    have hp3 : (3 : ℕ).primeFactors = {3} := (by decide : Nat.Prime 3).primeFactors
    rw [hp4, hp3]
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [Finset.mem_singleton] at hp; subst hp; exact example310_matrix_checks.2.1
    · rw [Finset.mem_singleton] at hp; subst hp; simpa using example310_matrix_checks.2.2.1
  have hα_sl := mem_primitiveSlice.mpr ⟨Set.mem_univ α, hα_prim⟩
  have hβ_sl := mem_primitiveSlice.mpr ⟨Set.mem_univ β, hβ_prim⟩
  have hdiam := isDiamondProduct_phiOp (ZMod 3) K Set.univ Set.univ
    (bivariateFromMatrix example310_C_phi)
  have hop_prim := (satisfiesConjugateCancellationFor_iff_mem_primitiveElements_mul
    (isFrobeniusInvariant_univ (ZMod 3) K) (isFrobeniusInvariant_univ (ZMod 3) K) hdiam
    (by decide) (by decide) (by decide) hα_sl hβ_sl).mp hcc
  have hα_mem : α ∈ (example310_f.map (algebraMap (ZMod 3) K)).roots :=
    (Polynomial.mem_roots (Polynomial.map_ne_zero irreducible_example310_f.ne_zero)).mpr (by
      rwa [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def])
  have hβ_mem : β ∈ (example310_g.map (algebraMap (ZMod 3) K)).roots :=
    (Polynomial.mem_roots (Polynomial.map_ne_zero irreducible_example310_g.ne_zero)).mpr (by
      rwa [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def])
  have hmin_α : minpoly (ZMod 3) α = example310_f :=
    (minpoly.eq_of_irreducible_of_monic irreducible_example310_f hα monic_example310_f).symm
  have hmin_β : minpoly (ZMod 3) β = example310_g :=
    (minpoly.eq_of_irreducible_of_monic irreducible_example310_g hβ monic_example310_g).symm
  set op := phiOp (ZMod 3) K (bivariateFromMatrix example310_C_phi)
  have hint := (Algebra.IsAlgebraic.isAlgebraic (R := ZMod 3) (op α β)).isIntegral
  have hmin_dvd := ((irreducible_dvd_composedProduct_minpoly_iff
    (isFrobeniusInvariant_univ (ZMod 3) K) (isFrobeniusInvariant_univ (ZMod 3) K) hdiam
    (by decide) (by decide) hα_sl hβ_sl (minpoly.monic hint)).mpr
    ⟨0, by decide, by simp [op]⟩).2
  have hdeg_comp :
      (composedProduct (ZMod 3) K op (minpoly (ZMod 3) α) (minpoly (ZMod 3) β)).natDegree =
        12 := by
    rw [natDegree_composedProduct hdiam (IsAlgClosed.splits _) (IsAlgClosed.splits _)
      (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _), hmin_α, hmin_β,
      natDegree_example310_f, natDegree_example310_g]
  have hcomp_eq : composedProduct (ZMod 3) K op example310_f example310_g =
      minpoly (ZMod 3) (op α β) := by
    rw [composedProduct_eq_composedProduct_minpoly_of_irreducible _ irreducible_example310_f
      irreducible_example310_g hα_mem hβ_mem]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (monic_composedProduct (ZMod 3) K op _ _) hmin_dvd
      (by rw [hdeg_comp, (mem_primitiveElements_iff_natDegree_minpoly 12 _).mp hop_prim])
  let p0 := hornerPolyZ3 [2, 1, 2, 1]
  let p1 := hornerPolyZ3 [0, 1, 1, 2]
  let p2 := hornerPolyZ3 [1, 0, 1, 1, 1]
  let P := p0 + Polynomial.X ^ 4 * (p1 + Polynomial.X ^ 4 * p2)
  have hP_eq : Polynomial.X ^ 12 + Polynomial.X ^ 11 + Polynomial.X ^ 10 + Polynomial.X ^ 8 +
      2 * Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 3 +
      2 * Polynomial.X ^ 2 + Polynomial.X + 2 = P := by
    simp [P, p0, p1, p2, hornerPolyZ3, map_ofNat]; ring
  have haev_P : Polynomial.aeval (op α β) P = 0 := by
    let x0 : F3Poly4 := ⟨⟨0, 2, 1⟩, ⟨1, 0, 0⟩, ⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩
    have hx0 : op α β = x0.eval α β := phiOp_example310_phi_eq α β
    let x2 := x0.mul x0
    let x4 := x2.mul x2
    have hx4 : (x0.eval α β) ^ 4 = x4.eval α β := by
      rw [show (x0.eval α β) ^ 4 = (x0.eval α β * x0.eval α β) *
        (x0.eval α β * x0.eval α β) by ring]
      simp only [x4, x2, F3Poly4.eval_mul hα hβ]
    let y0 := hornerF3Poly4 [2, 1, 2, 1] x0
    let y1 := hornerF3Poly4 [0, 1, 1, 2] x0
    let y2 := hornerF3Poly4 [1, 0, 1, 1, 1] x0
    have hP_eval : Polynomial.aeval (op α β) P =
        (y0.add (x4.mul (y1.add (x4.mul y2)))).eval α β := by
      rw [hx0]
      simp only [P, p0, p1, p2, map_add, map_mul, map_pow, Polynomial.aeval_X]
      rw [hx4, aeval_hornerPolyZ3_F3Poly4 hα hβ, aeval_hornerPolyZ3_F3Poly4 hα hβ,
        aeval_hornerPolyZ3_F3Poly4 hα hβ]
      rw [F3Poly4.eval_add α β y0 (x4.mul (y1.add (x4.mul y2))),
        F3Poly4.eval_mul hα hβ x4 (y1.add (x4.mul y2)),
        F3Poly4.eval_add α β y1 (x4.mul y2),
        F3Poly4.eval_mul hα hβ x4 y2]
    have hzero : y0.add (x4.mul (y1.add (x4.mul y2))) = F3Poly4.zero := by decide
    rw [hP_eval, hzero]; simp [F3Poly4.zero, F3Poly4.eval, F3Cube.eval]
  have hP_mon_deg := monic_and_natDegree_of_eq_horner
    (p := Polynomial.X ^ 12 + hornerPolyZ3 [2, 1, 2, 1, 0, 1, 1, 2, 1, 0, 1, 1])
    [2, 1, 2, 1, 0, 1, 1, 2, 1, 0, 1, 1] rfl
  have hP_eq' : P = Polynomial.X ^ 12 + hornerPolyZ3 [2, 1, 2, 1, 0, 1, 1, 2, 1, 0, 1, 1] := by
    simp [P, p0, p1, p2, hornerPolyZ3, map_ofNat]; ring
  have hP_mon : P.Monic := hP_eq'.symm ▸ hP_mon_deg.1
  have hP_deg : P.natDegree = 12 := hP_eq'.symm ▸ hP_mon_deg.2
  have hmin_eq : minpoly (ZMod 3) (op α β) = P :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hP_mon
      (minpoly.dvd (ZMod 3) (op α β) haev_P)
      (by rw [hP_deg, (mem_primitiveElements_iff_natDegree_minpoly 12 _).mp hop_prim])).symm
  refine ⟨hcc, hcomp_eq ▸ minpoly.irreducible hint, hcomp_eq.trans (hmin_eq.trans hP_eq.symm)⟩

/-- **Example 3.10 ($\zeta$-product)**: `example310_C_zeta` fails conjugate cancellation on roots
`α, β` of `example310_f, example310_g`, and `composedProduct (ZMod 3) K _ example310_f
example310_g` equals `(X^6 + 2*X^5 + X^3 + X^2 + 2*X + 1)^2` and is not irreducible. -/
theorem example310_zeta_not_cc_and_not_irreducible {K : Type*} [Field K] [Algebra (ZMod 3) K]
    [Algebra.IsAlgebraic (ZMod 3) K] [IsAlgClosed K] {α β : K}
    (hα : Polynomial.aeval α example310_f = 0) (hβ : Polynomial.aeval β example310_g = 0) :
    ¬ SatisfiesConjugateCancellationFor (ZMod 3) K
        (phiOp (ZMod 3) K (bivariateFromMatrix example310_C_zeta)) 4 3 α β ∧
      composedProduct (ZMod 3) K (phiOp (ZMod 3) K (bivariateFromMatrix example310_C_zeta))
        example310_f example310_g =
        (Polynomial.X ^ 6 + 2 * Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 +
          2 * Polynomial.X + 1) ^ 2 ∧
      ¬ Irreducible (composedProduct (ZMod 3) K
        (phiOp (ZMod 3) K (bivariateFromMatrix example310_C_zeta)) example310_f example310_g) := by
  obtain ⟨hα_prim, hA⟩ := petrBerlekampMatrix_example310_f hα
  obtain ⟨hβ_prim, _⟩ := petrBerlekampMatrix_example310_g hβ
  have hnot_cc : ¬ SatisfiesConjugateCancellationFor (ZMod 3) K
      (phiOp (ZMod 3) K (bivariateFromMatrix example310_C_zeta)) 4 3 α β := by
    rw [satisfiesConjugateCancellationFor_iff_petrBerlekamp (by decide) (by decide) (by decide)
      example310_C_zeta hα_prim hβ_prim, hA]
    intro h
    have h2 : (2 : ℕ) ∈ (4 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
    exact h.1 2 h2 example310_matrix_checks.2.2.2
  have h3 : (3 : K) = 0 := charP_three_of_algebra_zmod3
  have hf : α ^ 4 + α ^ 2 + 2 = 0 := by simpa [example310_f, map_ofNat] using hα
  have hg : β ^ 3 + 2 * β + 1 = 0 := by simpa [example310_g, map_ofNat] using hβ
  have hα9 : α ^ 9 = -α := by
    linear_combination α * (α ^ 4 - α ^ 2 - 1) * hf + (α ^ 3 + α) * h3
  have hα2_9 : (α ^ 2) ^ 9 = α ^ 2 := by rw [show (α ^ 2) ^ 9 = (α ^ 9) ^ 2 by ring, hα9]; ring
  have hα2_3 : (α ^ 2) ^ 3 = 2 * α ^ 2 + 2 := by
    linear_combination (α ^ 2 - 1) * hf - α ^ 2 * h3
  have hβ3 : β ^ 3 = β + 2 := by linear_combination hg - (β + 1) * h3
  have hβ9 : β ^ 9 = β + 1 := by
    rw [show β ^ 9 = (β ^ 3) ^ 3 by ring, hβ3]
    linear_combination hg + (2 * β ^ 2 + 3 * β + 2) * h3
  have hβ27 : β ^ 27 = β := by
    rw [show β ^ 27 = (β ^ 9) ^ 3 by ring, hβ9]
    linear_combination hg + β ^ 2 * h3
  set op := phiOp (ZMod 3) K (bivariateFromMatrix example310_C_zeta)
  have hop_eq : ∀ x y : K, op x y = x ^ 2 + y ^ 2 + 2 * y := fun x y ↦ by
    dsimp [op]
    rw [phiOp_bivariateFromMatrix, Fin.sum_univ_four]
    simp [Fin.sum_univ_three, example310_C_zeta, map_ofNat]
    ring
  set z := op α β
  have hz_eq : z = α ^ 2 + β ^ 2 + 2 * β := hop_eq α β
  let σ : K →ₐ[ZMod 3] K := FiniteField.frobeniusAlgHom (ZMod 3) K
  have hσ_pow : ∀ (k : ℕ) (x : K), (σ ^ k) x = x ^ 3 ^ k := fun k x ↦ by
    simp [σ, TauCeti.FiniteField.frobeniusAlgHom_pow_apply]
  have hz9 : z ^ 3 ^ 2 = α ^ 2 + β ^ 2 + β := by
    rw [← hσ_pow 2 z, hz_eq, map_add, map_add, map_mul, map_ofNat,
      hσ_pow 2 (α ^ 2), map_pow _ β 2, hσ_pow 2 β, show 3 ^ 2 = 9 by decide, hα2_9, hβ9]
    linear_combination (β + 1) * h3
  have hz27 : z ^ 3 ^ 3 = 2 * α ^ 2 + 2 + β ^ 2 + 2 * β := by
    rw [← hσ_pow 3 z, hz_eq, map_add, map_add, map_mul, map_ofNat,
      hσ_pow 3 (α ^ 2), map_pow _ β 2, hσ_pow 3 β,
      show (α ^ 2) ^ 3 ^ 3 = ((α ^ 2) ^ 3) ^ 9 by ring,
      hα2_3, show (2 * α ^ 2 + 2) ^ 9 = (σ ^ 2) (2 * α ^ 2 + 2) by
        rw [hσ_pow, show (3 : ℕ) ^ 2 = 9 by decide],
      map_add, map_mul, map_ofNat, hσ_pow, show (3 : ℕ) ^ 2 = 9 by decide,
      show (3 : ℕ) ^ 3 = 27 by decide, hα2_9, hβ27]
  have hz729 : z ∈ IntermediateField.frobeniusPow (ZMod 3) K 6 := by
    have hα2_81 : (α ^ 2) ^ 81 = α ^ 2 := by
      rw [show (α ^ 2) ^ 81 = ((α ^ 2) ^ 9) ^ 9 by ring, hα2_9, hα2_9]
    rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod, ← hσ_pow 6 z, hz_eq, map_add, map_add,
      map_mul, map_ofNat, hσ_pow 6 (α ^ 2), map_pow _ β 2, hσ_pow 6 β,
      show (α ^ 2) ^ 3 ^ 6 = ((α ^ 2) ^ 9) ^ 81 by ring, hα2_9, hα2_81,
      show β ^ 3 ^ 6 = (β ^ 27) ^ 27 by ring, hβ27, hβ27]
  have hz_prim : z ∈ primitiveElements (ZMod 3) K 6 := by
    rw [mem_primitiveElements]; refine ⟨hz729, ?_⟩
    have hrng : ({z} : Set K) = Set.range (fun _ : Unit ↦ z) := by ext; simp
    rw [hrng, adjoin_range_eq_frobeniusPow_iff_forall_prime_dvd (by decide : 0 < 6)
      (fun _ ↦ hz729)]
    intro p hp hp6
    have := hp.two_le; have := Nat.le_of_dvd (by decide) hp6
    interval_cases p
    · refine ⟨(), ?_⟩
      rw [Nat.card_zmod, show 6 / 2 = 3 by decide, hz27, hz_eq]
      intro h
      have ha1 : α ^ 2 = 1 := by linear_combination h - h3
      have : (1 : K) = 0 := by linear_combination hf - (α ^ 2 + 2) * ha1 - h3
      exact one_ne_zero this
    · refine ⟨(), ?_⟩
      rw [Nat.card_zmod, show 6 / 3 = 2 by decide, hz9, hz_eq]
      intro h
      have hb0 : β = 0 := by linear_combination -h
      rw [hb0] at hg; norm_num at hg
    all_goals exact False.elim (by first | (revert hp; decide) | (revert hp6; decide))
  let Qcs : List (ZMod 3) := [1, 2, 1, 1, 0, 2, 1]
  have hQ_eq : Polynomial.X ^ 6 + 2 * Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 +
      2 * Polynomial.X + 1 = hornerPolyZ3 Qcs := by
    simp [Qcs, hornerPolyZ3, map_ofNat]; ring
  have haev_Q : Polynomial.aeval z (hornerPolyZ3 Qcs) = 0 := by
    rw [show z = _ from phiOp_example310_zeta_eq α β, aeval_hornerPolyZ3_F3Poly4 hα hβ Qcs]
    have hzero : hornerF3Poly4 Qcs ⟨⟨0, 2, 1⟩, ⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩ = F3Poly4.zero := by
      decide
    rw [hzero]; simp [F3Poly4.zero, F3Poly4.eval, F3Cube.eval]
  have hQ_mon_deg := monic_and_natDegree_of_eq_horner
    (p := Polynomial.X ^ 6 + hornerPolyZ3 [1, 2, 1, 1, 0, 2]) [1, 2, 1, 1, 0, 2] rfl
  have hQ_eq' : hornerPolyZ3 Qcs = Polynomial.X ^ 6 + hornerPolyZ3 [1, 2, 1, 1, 0, 2] := by
    simp [Qcs, hornerPolyZ3, map_ofNat]; ring
  have hQ_mon : (hornerPolyZ3 Qcs).Monic := hQ_eq'.symm ▸ hQ_mon_deg.1
  have hQ_deg : (hornerPolyZ3 Qcs).natDegree = 6 := hQ_eq'.symm ▸ hQ_mon_deg.2
  have hint_z := (Algebra.IsAlgebraic.isAlgebraic (R := ZMod 3) z).isIntegral
  have hmin_Q : minpoly (ZMod 3) z = hornerPolyZ3 Qcs :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint_z) hQ_mon
      (minpoly.dvd (ZMod 3) z haev_Q)
      (by rw [hQ_deg, (mem_primitiveElements_iff_natDegree_minpoly 6 _).mp hz_prim])).symm
  have hmin_α : minpoly (ZMod 3) α = example310_f :=
    (minpoly.eq_of_irreducible_of_monic irreducible_example310_f hα monic_example310_f).symm
  have hmin_β : minpoly (ZMod 3) β = example310_g :=
    (minpoly.eq_of_irreducible_of_monic irreducible_example310_g hβ monic_example310_g).symm
  have hmap_comp := map_composedProduct_minpoly (isFrobeniusInvariant_univ (ZMod 3) K)
    (isFrobeniusInvariant_univ (ZMod 3) K)
    (isDiamondProduct_phiOp (ZMod 3) K Set.univ Set.univ (bivariateFromMatrix example310_C_zeta))
    (by decide : 0 < 4) (by decide : 0 < 3) (Set.mem_univ α) (Set.mem_univ β) hα_prim hβ_prim
  rw [hmin_α, hmin_β, Nat.card_zmod] at hmap_comp
  have hrow_shift : ∀ (i : ℕ) (j : ℕ),
      op (α ^ 3 ^ (i + 2)) (β ^ 3 ^ j) = op (α ^ 3 ^ i) (β ^ 3 ^ j) := fun i j ↦ by
    have hpow : α ^ 3 ^ (i + 2) = -α ^ 3 ^ i := by
      calc α ^ 3 ^ (i + 2) = (α ^ 9) ^ 3 ^ i := by rw [pow_add, pow_mul]; ring
        _ = (-α) ^ 3 ^ i := by rw [hα9]
        _ = -α ^ 3 ^ i := Odd.neg_pow (Odd.pow (by decide : Odd 3)) α
    rw [hop_eq, hop_eq, hpow, neg_sq]
  have hprod_split :
      (∏ i ∈ Finset.range 4, ∏ j ∈ Finset.range 3,
          (Polynomial.X - Polynomial.C (op (α ^ 3 ^ i) (β ^ 3 ^ j)))) =
        (∏ i ∈ Finset.range 2, ∏ j ∈ Finset.range 3,
          (Polynomial.X - Polynomial.C (op (α ^ 3 ^ i) (β ^ 3 ^ j)))) ^ 2 := by
    rw [show (4 : ℕ) = 2 + 2 by decide, Finset.prod_range_add, sq]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [add_comm 2 i, hrow_shift i j]
  let e : Fin 6 ≃ Fin 2 × Fin 3 :=
    { toFun := fun k ↦ (⟨(k : ℕ) % 2, Nat.mod_lt _ (by decide)⟩,
        ⟨(k : ℕ) % 3, Nat.mod_lt _ (by decide)⟩)
      invFun := fun p ↦ ⟨(3 * (p.1 : ℕ) + 4 * (p.2 : ℕ)) % 6, Nat.mod_lt _ (by decide)⟩
      left_inv := fun k ↦ by fin_cases k <;> decide
      right_inv := fun p ↦ by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide }
  have h6_prod :
      (∏ i ∈ Finset.range 2, ∏ j ∈ Finset.range 3,
          (Polynomial.X - Polynomial.C (op (α ^ 3 ^ i) (β ^ 3 ^ j)))) =
        ∏ k ∈ Finset.range 6, (Polynomial.X - Polynomial.C (z ^ 3 ^ k)) := by
    simp_rw [← Fin.prod_univ_eq_prod_range]
    rw [← Fintype.prod_prod_type (fun p : Fin 2 × Fin 3 ↦
      Polynomial.X - Polynomial.C (op (α ^ 3 ^ (p.1 : ℕ)) (β ^ 3 ^ (p.2 : ℕ)))), ← e.prod_comp]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hzk : z ^ 3 ^ (k : ℕ) =
        op (α ^ 3 ^ ((e k).1 : ℕ)) (β ^ 3 ^ ((e k).2 : ℕ)) := by
      have hk_op : z ^ 3 ^ (k : ℕ) = op (α ^ 3 ^ (k : ℕ)) (β ^ 3 ^ (k : ℕ)) := by
        rw [← hσ_pow (k : ℕ) z, hz_eq, map_add, map_add, map_mul, map_pow, map_pow, map_ofNat,
          hσ_pow, hσ_pow, hop_eq]
      rw [hk_op, hop_eq, hop_eq]
      have hα_mod : (α ^ 3 ^ (k : ℕ)) ^ 2 = (α ^ 3 ^ ((k : ℕ) % 2)) ^ 2 := by
        have hk2 : ∀ t : ℕ, (α ^ 2) ^ 3 ^ t = (α ^ 2) ^ 3 ^ (t % 2) := fun t ↦ by
          have hmul : ∀ c : ℕ, (α ^ 2) ^ 3 ^ (2 * c) = α ^ 2 := fun c ↦ by
            induction c with
            | zero => simp
            | succ c ih =>
              rw [mul_add, mul_one, pow_add, pow_mul, ih, show (3 : ℕ) ^ 2 = 9 by decide, hα2_9]
          conv_lhs => rw [(Nat.div_add_mod t 2).symm, pow_add, pow_mul, hmul (t / 2)]
        rw [← pow_mul, mul_comm (3 ^ (k : ℕ)) 2, pow_mul, hk2 (k : ℕ), ← pow_mul, mul_comm 2,
          pow_mul]
      have hβ_mod : β ^ 3 ^ (k : ℕ) = β ^ 3 ^ ((k : ℕ) % 3) := by
        have hmul : ∀ c : ℕ, β ^ 3 ^ (3 * c) = β := fun c ↦ by
          induction c with
          | zero => simp
          | succ c ih =>
            rw [mul_add, mul_one, pow_add, pow_mul, ih, show (3 : ℕ) ^ 3 = 27 by decide, hβ27]
        conv_lhs => rw [(Nat.div_add_mod (k : ℕ) 3).symm, pow_add, pow_mul, hmul ((k : ℕ) / 3)]
      rw [hα_mod, hβ_mod]; rfl
    rw [hzk]
  have hQ_map : (hornerPolyZ3 Qcs).map (algebraMap (ZMod 3) K) =
      ∏ k ∈ Finset.range 6, (Polynomial.X - Polynomial.C (z ^ 3 ^ k)) := by
    rw [← hmin_Q]
    have hmon_map := (minpoly.monic hint_z).map (algebraMap (ZMod 3) K)
    conv_lhs =>
      rw [(IsAlgClosed.splits ((minpoly (ZMod 3) z).map (algebraMap (ZMod 3) K))).eq_prod_roots,
        hmon_map.leadingCoeff, Polynomial.C_1, one_mul]
    rw [roots_minpoly_of_mem_primitiveElements (by decide : 0 < 6) hz_prim, Nat.card_zmod,
      Multiset.map_map, ← Finset.prod_eq_multiset_prod]
    rfl
  have hcomp_eq : composedProduct (ZMod 3) K op example310_f example310_g =
      (hornerPolyZ3 Qcs) ^ 2 := by
    apply Polynomial.map_injective (algebraMap (ZMod 3) K) (algebraMap (ZMod 3) K).injective
    rw [hmap_comp, hprod_split, h6_prod, ← hQ_map, Polynomial.map_pow]
  rw [hcomp_eq]
  refine ⟨hnot_cc, by rw [hQ_eq], fun hirr ↦ ?_⟩
  have hnu : ¬ IsUnit (hornerPolyZ3 Qcs) := Polynomial.not_isUnit_of_natDegree_pos _
    (by rw [hQ_deg]; decide)
  rw [sq] at hirr
  exact Or.elim (hirr.isUnit_or_isUnit rfl) hnu hnu

end Example310

end Papers.arxiv_2402_14613
