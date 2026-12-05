module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Sherstov, Andrey A.
   Storozhenko, "The Communication Complexity of Approximating Matrix Rank", arXiv:2410.20094,
   https://arxiv.org/abs/2410.20094. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Algebraic Preliminaries and Gaussian Binomial Coefficients

Formalization of Sections 2.2 and 2.5 of Alexander A. Sherstov and Andrey A. Storozhenko,
*The Communication Complexity of Approximating Matrix Rank* (`arXiv:2410.20094`), under standard
Lean axioms.

## Main definitions

* `Papers.arxiv_2410_20094.matInner`: entrywise matrix inner product
  `⟨A, B⟩ = ∑ i, ∑ j, A i j * B i j`.
* `Papers.arxiv_2410_20094.orthComp`: orthogonal complement `S⊥` in `Fin n → F` with respect to
  the standard dot product.
* `Papers.arxiv_2410_20094.SubspaceOfDim`: the type `S(F^n, k)` of `k`-dimensional subspaces of
  `Fin n → F`.
* `Papers.arxiv_2410_20094.qBinom`: Gaussian (`q`-binomial) coefficient `binom(n, m)_q` extended
  to all integers `n, m : ℤ` (vanishing when `min n m < 0` or `m > n`).

## Main results

* `fact:rank-of-product` (`sylvester_rank_ineq`), `fact:inner-product-vs-trace`
  (`matInner_eq_trace_mul_transpose`, `matInner_mul_left_right`),
  `fact:sum-intersection-subspaces` (`subspace_inf_sup_eq`),
  `fact:Aperp-intersect-Bperp` (`orthComp_sup`, `orthComp_inf`, `finrank_inf_eq_add_orthComp`),
  `fact:diff-eigens-orthog` (`dotProduct_eq_zero_of_isSymm_eigenvectors`).
* `fact:qbinprop` (`card_subspaceOfDim`), `fact:q-binomial-monotone` (`qBinom_le_of_mem_Icc`),
  `prop:prodprop` (`prod_one_sub_inv_pow_bounds`), `cor:qbinbound` (`qBinom_bounds`),
  `eq:cauchybinom` (`cauchy_qBinom_theorem`), `cor:qbinompoly`
  (`sum_alternating_qBinom_poly_eq_zero`).
-/

public section

namespace Papers.arxiv_2410_20094

open Finset Module Matrix

/-! ### Section 2.2: Linear-algebraic preliminaries -/

section LinearAlgebraPrelims

/-- **Sylvester's rank inequality** (`fact:rank-of-product`, `ff-rank.tex:1629`):
for square matrices `A, B` of order `n` over a field `F`, `rk(A) + rk(B) ≤ rk(A * B) + n`. -/
theorem sylvester_rank_ineq {F : Type*} [Field F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) :
    A.rank + B.rank ≤ (A * B).rank + n := by
  have hAB : (A * B).mulVecLin = A.mulVecLin.comp B.mulVecLin := by
    ext v i; simp
  have hker_le : finrank F (LinearMap.ker (A.mulVecLin.comp B.mulVecLin)) ≤
      finrank F (LinearMap.ker A.mulVecLin) + finrank F (LinearMap.ker B.mulVecLin) := by
    let φ : LinearMap.ker (A.mulVecLin.comp B.mulVecLin) →ₗ[F] LinearMap.ker A.mulVecLin :=
      { toFun := fun x ↦ ⟨B.mulVecLin x.1, x.2⟩
        map_add' := fun x y ↦ by ext i; exact congrFun (map_add B.mulVecLin x.1 y.1) i
        map_smul' := fun c x ↦ by ext i; exact congrFun (map_smul B.mulVecLin c x.1) i }
    have hkerφ : finrank F (LinearMap.ker φ) ≤ finrank F (LinearMap.ker B.mulVecLin) := by
      let ψ : LinearMap.ker φ →ₗ[F] LinearMap.ker B.mulVecLin :=
        { toFun := fun x ↦ ⟨x.1.1, by
            have hx := x.2
            rw [LinearMap.mem_ker, Subtype.ext_iff] at hx
            simpa [φ] using hx⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hψ : Function.Injective ψ := fun x y hxy ↦ by
        rcases x with ⟨⟨x, hx1⟩, hx2⟩
        rcases y with ⟨⟨y, hy1⟩, hy2⟩
        simp only [Subtype.mk.injEq]
        exact congrArg Subtype.val hxy
      exact LinearMap.finrank_le_finrank_of_injective hψ
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hrg : finrank F (LinearMap.range φ) ≤ finrank F (LinearMap.ker A.mulVecLin) :=
      Submodule.finrank_le _
    omega
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have h3 := LinearMap.finrank_range_add_finrank_ker (A * B).mulVecLin
  simp only [finrank_fin_fun] at h1 h2 h3
  rw [hAB] at h3
  change finrank F (LinearMap.range A.mulVecLin) + finrank F (LinearMap.range B.mulVecLin) ≤
    finrank F (LinearMap.range (A * B).mulVecLin) + n
  rw [hAB]
  omega

/-- Entrywise matrix inner product `⟨A, B⟩ = ∑ i, ∑ j, A i j * B i j`. -/
@[expose] def matInner {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R]
    (A B : Matrix m n R) : R :=
  ∑ i, ∑ j, A i j * B i j

/-- Sum expansion of `matInner`. -/
theorem matInner_eq_sum {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R]
    (A B : Matrix m n R) : matInner A B = ∑ i, ∑ j, A i j * B i j := rfl

/-- Symmetry of the entrywise matrix inner product over a commutative semiring. -/
theorem matInner_comm {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R]
    (A B : Matrix m n R) : matInner A B = matInner B A := by
  simp only [matInner, mul_comm]

/-- Left additivity of the entrywise matrix inner product. -/
theorem matInner_add_left {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R]
    (A₁ A₂ B : Matrix m n R) : matInner (A₁ + A₂) B = matInner A₁ B + matInner A₂ B := by
  simp only [matInner, Matrix.add_apply, add_mul, sum_add_distrib]

/-- Right additivity of the entrywise matrix inner product. -/
theorem matInner_add_right {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R]
    (A B₁ B₂ : Matrix m n R) : matInner A (B₁ + B₂) = matInner A B₁ + matInner A B₂ := by
  simp only [matInner, Matrix.add_apply, mul_add, sum_add_distrib]

/-- Negation on the left of the entrywise matrix inner product. -/
theorem matInner_neg_left {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]
    (A B : Matrix m n R) : matInner (-A) B = -matInner A B := by
  simp only [matInner, Matrix.neg_apply, neg_mul, sum_neg_distrib]

/-- Negation on the right of the entrywise matrix inner product. -/
theorem matInner_neg_right {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]
    (A B : Matrix m n R) : matInner A (-B) = -matInner A B := by
  simp only [matInner, Matrix.neg_apply, mul_neg, sum_neg_distrib]

/-- **Inner product as trace** (`fact:inner-product-vs-trace` (i), `ff-rank.tex:1660`):
`⟨A, B⟩ = tr(A Bᵀ)`. -/
theorem matInner_eq_trace_mul_transpose {n R : Type*} [Fintype n] [CommSemiring R]
    (A B : Matrix n n R) : matInner A B = (A * Bᵀ).trace := by
  simp [matInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]

/-- **Inner product as trace** (`fact:inner-product-vs-trace` (i), `ff-rank.tex:1660`):
`⟨A, B⟩ = tr(Aᵀ B)`. -/
theorem matInner_eq_trace_transpose_mul {n R : Type*} [Fintype n] [CommSemiring R]
    (A B : Matrix n n R) : matInner A B = (Aᵀ * B).trace := by
  rw [matInner_eq_trace_mul_transpose, ← Matrix.trace_transpose (A * Bᵀ),
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]

/-- **Inner product transfer** (`fact:inner-product-vs-trace` (ii), `ff-rank.tex:1661`):
`⟨A, C₁ B C₂⟩ = ⟨C₁ᵀ A C₂ᵀ, B⟩`. -/
theorem matInner_mul_left_right {n R : Type*} [Fintype n] [CommSemiring R]
    (A B C₁ C₂ : Matrix n n R) :
    matInner A (C₁ * B * C₂) = matInner (C₁ᵀ * A * C₂ᵀ) B := by
  rw [matInner_eq_trace_mul_transpose, matInner_eq_trace_mul_transpose,
    Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm C₁ᵀ]
  simp only [Matrix.mul_assoc]

/-- **Modular law for subspaces** (`fact:sum-intersection-subspaces`, `ff-rank.tex:1693`):
if `S' ≤ S`, then `S ⊓ (S' ⊔ T) = S' ⊔ (S ⊓ T)`. -/
theorem subspace_inf_sup_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S S' T : Submodule F V} (h : S' ≤ S) :
    S ⊓ (S' ⊔ T) = S' ⊔ (S ⊓ T) := by
  rw [inf_comm S, inf_comm S T]
  exact sup_inf_assoc_of_le T h

/-- Orthogonal complement `S⊥ = {x | ∀ y ∈ S, x ⬝ᵥ y = 0}` of a subspace `S ≤ (Fin n → F)`
with respect to the standard dot product. -/
def orthComp {F : Type*} [Field F] {n : ℕ} (S : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) where
  carrier := {x | ∀ y ∈ S, x ⬝ᵥ y = 0}
  add_mem' := fun hx hy y hS ↦ by rw [add_dotProduct, hx y hS, hy y hS, add_zero]
  zero_mem' := fun _ _ ↦ zero_dotProduct _
  smul_mem' := fun c x hx y hS ↦ by rw [smul_dotProduct, hx y hS, smul_zero]

/-- Membership characterization for `orthComp`. -/
theorem mem_orthComp {F : Type*} [Field F] {n : ℕ} {S : Submodule F (Fin n → F)}
    {x : Fin n → F} : x ∈ orthComp S ↔ ∀ y ∈ S, x ⬝ᵥ y = 0 :=
  Iff.rfl

/-- Antitonicity of `orthComp`. -/
theorem orthComp_anti {F : Type*} [Field F] {n : ℕ} {S T : Submodule F (Fin n → F)}
    (h : S ≤ T) : orthComp T ≤ orthComp S :=
  fun _ hx y hy ↦ hx y (h hy)

private noncomputable def dotDualEquiv (F : Type*) [Field F] (n : ℕ) :
    (Fin n → F) ≃ₗ[F] Module.Dual F (Fin n → F) where
  toFun x :=
    { toFun := fun y ↦ x ⬝ᵥ y
      map_add' := fun y z ↦ dotProduct_add x y z
      map_smul' := fun c y ↦ by simp [dotProduct_smul] }
  map_add' x y := by ext z; simp [add_dotProduct]
  map_smul' c x := by ext z; simp [smul_dotProduct]
  invFun φ i := φ (Pi.single i 1)
  left_inv x := by
    ext i; simp [dotProduct_single]
  right_inv φ := by
    apply LinearMap.ext; intro y
    change (fun i ↦ φ (Pi.single i 1)) ⬝ᵥ y = φ y
    conv_rhs => rw [← Finset.univ_sum_single y]
    simp only [map_sum, dotProduct, mul_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    ext j
    simp [Pi.single_apply]

/-- Dimension of the orthogonal complement: `dim(S⊥) = n - dim(S)`. -/
theorem finrank_orthComp {F : Type*} [Field F] {n : ℕ} (S : Submodule F (Fin n → F)) :
    finrank F (orthComp S) = n - finrank F S := by
  have hle : finrank F S ≤ n := by
    simpa [finrank_fin_fun] using Submodule.finrank_le S
  let e := dotDualEquiv F n
  have hmap : S.dualAnnihilator = (orthComp S).map e.toLinearMap := by
    ext φ
    simp only [Submodule.mem_dualAnnihilator, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · intro hφ
      refine ⟨e.symm φ, ?_, e.apply_symm_apply φ⟩
      intro y hy
      have := hφ y hy
      simpa [e, dotDualEquiv, LinearEquiv.apply_symm_apply] using
        congrArg (fun f : Module.Dual F (Fin n → F) ↦ f y) (e.apply_symm_apply φ) |>.trans this
    · rintro ⟨x, hx, rfl⟩ y hy
      exact hx y hy
  have h1 : finrank F (orthComp S) = finrank F S.dualAnnihilator := by
    rw [hmap, LinearEquiv.finrank_map_eq]
  have h2 : finrank F S.dualAnnihilator = finrank F ((Fin n → F) ⧸ S) :=
    (Subspace.quotEquivAnnihilator S).finrank_eq.symm
  have h3 := Submodule.finrank_quotient_add_finrank S
  simp only [finrank_fin_fun] at h3
  omega

/-- Double orthogonal complement identity: `(S⊥)⊥ = S`. -/
theorem orthComp_orthComp {F : Type*} [Field F] {n : ℕ} (S : Submodule F (Fin n → F)) :
    orthComp (orthComp S) = S := by
  have hsub : S ≤ orthComp (orthComp S) := fun x hx y hy ↦ by
    rw [dotProduct_comm]; exact hy x hx
  have hle : finrank F S ≤ n := by
    simpa [finrank_fin_fun] using Submodule.finrank_le S
  have hdim : finrank F S = finrank F (orthComp (orthComp S)) := by
    rw [finrank_orthComp, finrank_orthComp]; omega
  exact (Submodule.eq_of_le_of_finrank_eq hsub hdim).symm

/-- **Orthogonal complement of sum** (`fact:Aperp-intersect-Bperp`, `eq:aUNIONb-perp`,
`ff-rank.tex:1714`): `(S + T)⊥ = S⊥ ∩ T⊥`. -/
theorem orthComp_sup {F : Type*} [Field F] {n : ℕ} (S T : Submodule F (Fin n → F)) :
    orthComp (S ⊔ T) = orthComp S ⊓ orthComp T := by
  ext x
  simp only [Submodule.mem_inf, mem_orthComp]
  constructor
  · intro hx
    exact ⟨fun y hy ↦ hx y (Submodule.mem_sup_left hy),
      fun y hy ↦ hx y (Submodule.mem_sup_right hy)⟩
  · rintro ⟨hS, hT⟩ y hy
    rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, rfl⟩
    rw [dotProduct_add, hS u hu, hT v hv, add_zero]

/-- **Orthogonal complement of intersection** (`fact:Aperp-intersect-Bperp`, `eq:aINTERSECTb-perp`,
`ff-rank.tex:1715`): `(S ∩ T)⊥ = S⊥ + T⊥`. -/
theorem orthComp_inf {F : Type*} [Field F] {n : ℕ} (S T : Submodule F (Fin n → F)) :
    orthComp (S ⊓ T) = orthComp S ⊔ orthComp T := by
  have h := congrArg orthComp (orthComp_sup (orthComp S) (orthComp T))
  simpa only [orthComp_orthComp] using h.symm

/-- **Intersection dimension via orthogonal complements** (`fact:Aperp-intersect-Bperp`,
`eq:AperpBperp-AplusB`, `ff-rank.tex:1716`):
`dim(S ∩ T) + n = dim(S) + dim(T) + dim(S⊥ ∩ T⊥)`. -/
theorem finrank_inf_eq_add_orthComp {F : Type*} [Field F] {n : ℕ}
    (S T : Submodule F (Fin n → F)) :
    finrank F ↥(S ⊓ T) + n =
      finrank F S + finrank F T + finrank F ↥(orthComp S ⊓ orthComp T) := by
  have h1 : finrank F ↥(orthComp S ⊓ orthComp T) = n - finrank F ↥(S ⊔ T) := by
    rw [← orthComp_sup, finrank_orthComp]
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq S T
  have h3 : finrank F ↥(S ⊔ T) ≤ n := by
    simpa [finrank_fin_fun] using Submodule.finrank_le (S ⊔ T)
  omega

/-- **Orthogonality of eigenvectors of a symmetric real matrix** (`fact:diff-eigens-orthog`,
`ff-rank.tex:1743`): eigenvectors of a symmetric real matrix for distinct eigenvalues are
orthogonal. -/
theorem dotProduct_eq_zero_of_isSymm_eigenvectors {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) {u v : ι → ℝ} {α β : ℝ}
    (hu : M *ᵥ u = α • u) (hv : M *ᵥ v = β • v) (hαβ : α ≠ β) :
    u ⬝ᵥ v = 0 := by
  have h1 : (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
    calc (M *ᵥ u) ⬝ᵥ v = v ⬝ᵥ (M *ᵥ u) := dotProduct_comm _ _
      _ = (v ᵥ* M) ⬝ᵥ u := Matrix.dotProduct_mulVec v M u
      _ = (Mᵀ *ᵥ v) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]
      _ = u ⬝ᵥ (M *ᵥ v) := by rw [hM.eq, dotProduct_comm]
  rw [hu, hv, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
  have h2 : (α - β) * (u ⬝ᵥ v) = 0 := by linarith
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hαβ)

end LinearAlgebraPrelims

/-! ### Section 2.5: Gaussian binomial coefficients -/

section GaussianBinomial

/-- **Gaussian (`q`-binomial) coefficient** `\binom{n}{m}_q`, extended to all `n, m : ℤ`
with `\binom{n}{m}_q = 0` whenever `min n m < 0` or `m > n` (`ff-rank.tex:1959-1973`). -/
noncomputable def qBinom (q : ℝ) (n m : ℤ) : ℝ :=
  if 0 ≤ m ∧ m ≤ n then
    ∏ i ∈ Finset.range m.toNat, (q ^ (n.toNat - i) - 1) / (q ^ (m.toNat - i) - 1)
  else 0

/-- `qBinom q n 0 = 1` for `0 ≤ n`. -/
theorem qBinom_zero_right (q : ℝ) {n : ℤ} (hn : 0 ≤ n) : qBinom q n 0 = 1 := by
  simp [qBinom, hn]

/-- `qBinom q n m = 0` when `m < 0`. -/
theorem qBinom_of_neg_right (q : ℝ) (n : ℤ) {m : ℤ} (hm : m < 0) : qBinom q n m = 0 := by
  simp [qBinom, not_le.mpr hm]

/-- `qBinom q n m = 0` when `n < m`. -/
theorem qBinom_of_lt (q : ℝ) {n m : ℤ} (h : n < m) : qBinom q n m = 0 := by
  simp [qBinom, not_le.mpr h]

/-- `qBinom q n m = 0` when `n < 0`. -/
theorem qBinom_of_neg_left (q : ℝ) {n : ℤ} (hn : n < 0) (m : ℤ) : qBinom q n m = 0 := by
  by_cases hm : 0 ≤ m
  · exact qBinom_of_lt q (by omega)
  · exact qBinom_of_neg_right q n (by omega)

/-- Natural-number form of `qBinom`: product of `(q^(n-i) - 1) / (q^(m-i) - 1)` for `i < m`. -/
theorem qBinom_nat_eq (q : ℝ) {n m : ℕ} (h : m ≤ n) :
    qBinom q n m = ∏ i ∈ Finset.range m, (q ^ (n - i) - 1) / (q ^ (m - i) - 1) := by
  simp [qBinom, h]

/-- Equivalent product form (`eq:gbinom-def1`, `ff-rank.tex:1959`):
`\binom{n}{m}_q = ∏_{i < m} (q^n - q^i) / (q^m - q^i)`. -/
theorem qBinom_nat_eq_pow_sub {q : ℝ} (hq : 1 < q) {n m : ℕ} (h : m ≤ n) :
    qBinom q n m = ∏ i ∈ Finset.range m, (q ^ n - q ^ i) / (q ^ m - q ^ i) := by
  rw [qBinom_nat_eq q h]
  have hq0 : q ≠ 0 := by linarith
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  have hin : i < n := him.trans_le h
  have h1 : q ^ n - q ^ i = q ^ i * (q ^ (n - i) - 1) := by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hin.le]
  have h2 : q ^ m - q ^ i = q ^ i * (q ^ (m - i) - 1) := by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' him.le]
  rw [h1, h2, mul_div_mul_left _ _ (pow_ne_zero i hq0)]

/-- Reversed index form: `\binom{n}{m}_q = ∏_{j < m} (q^(n - m + 1 + j) - 1) / (q^(j + 1) - 1)`. -/
theorem qBinom_nat_eq_asc (q : ℝ) {n m : ℕ} (h : m ≤ n) :
    qBinom q n m =
      ∏ j ∈ Finset.range m, (q ^ (n - m + 1 + j) - 1) / (q ^ (j + 1) - 1) := by
  rw [qBinom_nat_eq q h]
  refine Finset.prod_bij (fun i _ ↦ m - 1 - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
    (fun j hj ↦ ?_) (fun i hi ↦ ?_)
  · rw [Finset.mem_range] at hi ⊢; omega
  · rw [Finset.mem_range] at hi₁ hi₂; omega
  · rw [Finset.mem_range] at hj
    exact ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
  · rw [Finset.mem_range] at hi
    congr 2 <;> congr 1 <;> omega

/-- Positivity of `qBinom q n m` for `0 ≤ m ≤ n` and `q > 1`. -/
theorem qBinom_pos {q : ℝ} (hq : 1 < q) {n m : ℤ} (h0 : 0 ≤ m) (hmn : m ≤ n) :
    0 < qBinom q n m := by
  simp only [qBinom, h0, hmn, and_self, ↓reduceIte]
  refine Finset.prod_pos fun i hi ↦ ?_
  have him : i < m.toNat := Finset.mem_range.mp hi
  have hin : i < n.toNat := lt_of_lt_of_le him (Int.toNat_le_toNat hmn)
  exact div_pos (sub_pos.mpr (one_lt_pow₀ hq (by omega)))
    (sub_pos.mpr (one_lt_pow₀ hq (by omega)))

/-- Nonnegativity of `qBinom q n m` for `q > 1`. -/
theorem qBinom_nonneg {q : ℝ} (hq : 1 < q) (n m : ℤ) : 0 ≤ qBinom q n m := by
  by_cases h : 0 ≤ m ∧ m ≤ n
  · exact (qBinom_pos hq h.1 h.2).le
  · simp [qBinom, h]

/-- `qBinom q n n = 1` for `0 ≤ n` and `q > 1`. -/
theorem qBinom_self {q : ℝ} (hq : 1 < q) {n : ℤ} (hn : 0 ≤ n) : qBinom q n n = 1 := by
  simp only [qBinom, hn, le_refl, and_self, ↓reduceIte]
  refine Finset.prod_eq_one fun i hi ↦ ?_
  have hin : i < n.toNat := Finset.mem_range.mp hi
  exact div_self (sub_ne_zero.mpr (one_lt_pow₀ hq (by omega)).ne')

/-- Ratio step for `qBinom`: `\binom{n}{m+1}_q = \binom{n}{m}_q * (q^(n-m) - 1) / (q^(m+1) - 1)`. -/
theorem qBinom_nat_succ_right {q : ℝ} (hq : 1 < q) {n m : ℕ} (h : m + 1 ≤ n) :
    qBinom q n (m + 1 : ℕ) = qBinom q n m * ((q ^ (n - m) - 1) / (q ^ (m + 1) - 1)) := by
  rw [qBinom_nat_eq q h, qBinom_nat_eq q (by omega),
    Finset.prod_div_distrib, Finset.prod_div_distrib]
  have hden : ∏ x ∈ Finset.range (m + 1), (q ^ (m + 1 - x) - 1) =
      (q ^ (m + 1) - 1) * ∏ x ∈ Finset.range m, (q ^ (m - x) - 1) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.sub_zero, Nat.reduceSubDiff]
    rw [mul_comm]
  rw [Finset.prod_range_succ, hden]
  have hne1 : q ^ (m + 1) - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hq (by omega)).ne'
  have hne2 : ∏ x ∈ Finset.range m, (q ^ (m - x) - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x hx ↦
      sub_ne_zero.mpr (one_lt_pow₀ hq (by have := Finset.mem_range.mp hx; omega)).ne'
  field_simp [hne1, hne2]

/-- **Symmetry of Gaussian binomial coefficients** (`eq:gbinom-symmetry`, `ff-rank.tex:1976`):
`\binom{n}{m}_q = \binom{n}{n-m}_q` for all `n, m : ℤ` and `q > 1`. -/
theorem qBinom_symm {q : ℝ} (hq : 1 < q) (n m : ℤ) : qBinom q n m = qBinom q n (n - m) := by
  by_cases h : 0 ≤ m ∧ m ≤ n
  · lift m to ℕ using h.1
    have hn0 : (0 : ℤ) ≤ n := le_trans (Int.natCast_nonneg m) h.2
    lift n to ℕ using hn0
    have hmn : m ≤ n := Int.ofNat_le.mp h.2
    rw [show (n : ℤ) - (m : ℤ) = ((n - m : ℕ) : ℤ) by omega,
      qBinom_nat_eq_asc q hmn, qBinom_nat_eq_asc q (Nat.sub_le n m)]
    have hqpow (k : ℕ) (hk : 0 < k) : q ^ k - 1 ≠ 0 :=
      sub_ne_zero.mpr (one_lt_pow₀ hq hk.ne').ne'
    have hfac (a b : ℕ) (hab : a ≤ b) :
        ∏ j ∈ Finset.range (b - a), (q ^ (a + 1 + j) - 1) =
          (∏ j ∈ Finset.range b, (q ^ (j + 1) - 1)) /
            ∏ j ∈ Finset.range a, (q ^ (j + 1) - 1) := by
      have hden : ∏ j ∈ Finset.range a, (q ^ (j + 1) - 1) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ hqpow _ (by omega)
      rw [eq_div_iff hden, mul_comm]
      have hsplit : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
      conv_rhs => rw [hsplit, Finset.prod_range_add]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 2; omega
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib,
      show n - (n - m) = m by omega]
    have h1 := hfac (n - m) n (Nat.sub_le n m)
    rw [show n - (n - m) = m by omega] at h1
    have h2 := hfac m n hmn
    rw [h1, h2]
    have hd1 : ∏ j ∈ Finset.range (n - m), (q ^ (j + 1) - 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hqpow _ (by omega)
    have hd2 : ∏ j ∈ Finset.range m, (q ^ (j + 1) - 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hqpow _ (by omega)
    field_simp [hd1, hd2]
  · have h' : ¬(0 ≤ n - m ∧ n - m ≤ n) := by omega
    simp only [qBinom, h, h', ↓reduceIte]

/-- Pascal identity for `q`-binomial coefficients:
`\binom{n+1}{m+1}_q = q^(m+1) \binom{n}{m+1}_q + \binom{n}{m}_q` for `n, m : ℕ` and `q > 1`. -/
theorem qBinom_pascal {q : ℝ} (hq : 1 < q) (n m : ℕ) :
    qBinom q (n + 1 : ℕ) (m + 1 : ℕ) =
      q ^ (m + 1) * qBinom q n (m + 1 : ℕ) + qBinom q n m := by
  by_cases h1 : n < m
  · rw [qBinom_of_lt q (by omega), qBinom_of_lt q (by omega), qBinom_of_lt q (by omega)]
    ring
  · by_cases h2 : n = m
    · subst h2
      rw [qBinom_self hq (by omega), qBinom_of_lt q (by omega), qBinom_self hq (by omega)]
      ring
    · have hmn : m + 1 ≤ n := by omega
      rw [qBinom_nat_succ_right hq hmn]
      have htop : qBinom q (n + 1 : ℕ) (m + 1 : ℕ) =
          qBinom q n m * ((q ^ (n + 1) - 1) / (q ^ (m + 1) - 1)) := by
        rw [qBinom_nat_eq q (by omega), qBinom_nat_eq q (by omega),
          Finset.prod_div_distrib, Finset.prod_div_distrib,
          Finset.prod_range_succ', Finset.prod_range_succ']
        simp only [Nat.sub_zero, Nat.reduceSubDiff]
        have hden1 : q ^ (m + 1) - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hq (by omega)).ne'
        have hden2 : ∏ k ∈ Finset.range m, (q ^ (m - k) - 1) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k hk ↦
            sub_ne_zero.mpr (one_lt_pow₀ hq (by have := Finset.mem_range.mp hk; omega)).ne'
        field_simp [hden1, hden2]
      rw [htop]
      have hden : q ^ (m + 1) - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hq (by omega)).ne'
      have hpow : q ^ (m + 1) * (q ^ (n - m) - 1) + (q ^ (m + 1) - 1) = q ^ (n + 1) - 1 := by
        rw [mul_sub, mul_one, ← pow_add, show m + 1 + (n - m) = n + 1 by omega]; ring
      calc qBinom q n m * ((q ^ (n + 1) - 1) / (q ^ (m + 1) - 1))
          = qBinom q n m * ((q ^ (m + 1) * (q ^ (n - m) - 1) + (q ^ (m + 1) - 1)) /
              (q ^ (m + 1) - 1)) := by rw [hpow]
        _ = q ^ (m + 1) * (qBinom q n m * ((q ^ (n - m) - 1) / (q ^ (m + 1) - 1))) +
              qBinom q n m := by field_simp [hden]

/-- The type of `k`-dimensional linear subspaces of `Fin n → F`, denoted `S(F^n, k)`. -/
abbrev SubspaceOfDim (F : Type*) [Field F] (n k : ℕ) : Type _ :=
  {S : Submodule F (Fin n → F) // finrank F S = k}

/-- Orthogonal complement induces an equivalence between `SubspaceOfDim F n d` and
`SubspaceOfDim F n (n - d)` for `d ≤ n`. -/
def orthCompEquiv {F : Type*} [Field F] {n d : ℕ} (hd : d ≤ n) :
    SubspaceOfDim F n d ≃ SubspaceOfDim F n (n - d) where
  toFun S := ⟨orthComp S.1, by rw [finrank_orthComp, S.2]⟩
  invFun T := ⟨orthComp T.1, by rw [finrank_orthComp, T.2]; omega⟩
  left_inv S := Subtype.ext (orthComp_orthComp S.1)
  right_inv T := Subtype.ext (orthComp_orthComp T.1)

/-- Underlying subspace of `orthCompEquiv hd S`. -/
theorem orthCompEquiv_val {F : Type*} [Field F] {n d : ℕ} (hd : d ≤ n)
    (S : SubspaceOfDim F n d) : (orthCompEquiv hd S).1 = orthComp S.1 := by
  unfold orthCompEquiv; rfl

/-- Underlying subspace of `(orthCompEquiv hd).symm T`. -/
theorem orthCompEquiv_symm_val {F : Type*} [Field F] {n d : ℕ} (hd : d ≤ n)
    (T : SubspaceOfDim F n (n - d)) : ((orthCompEquiv hd).symm T).1 = orthComp T.1 := by
  unfold orthCompEquiv; rfl

/-- **Counting `m`-dimensional subspaces** (`fact:qbinprop`, `ff-rank.tex:1980`):
over a finite field `F` of size `q`, the number of `m`-dimensional subspaces of `F^n` is
`qBinom q n m`. -/
theorem card_subspaceOfDim (F : Type*) [Field F] [Fintype F] (n m : ℕ) :
    (Nat.card (SubspaceOfDim F n m) : ℝ) = qBinom (Fintype.card F) n m := by
  classical
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  by_cases hmn : m ≤ n
  · -- Count ordered bases of `m`-dimensional subspaces via `card_linearIndependent`.
    let Bases := {v : Fin m → (Fin n → F) // LinearIndependent F v}
    let f : Bases → SubspaceOfDim F n m := fun v ↦
      ⟨Submodule.span F (Set.range v.1), by
        rw [finrank_span_eq_card v.2, Fintype.card_fin]⟩
    have hcard_total :
        Nat.card Bases = ∏ i : Fin m, (Fintype.card F ^ n - Fintype.card F ^ i.1) := by
      have h := card_linearIndependent (K := F) (V := Fin n → F) (k := m) (by
        simpa [finrank_fin_fun] using hmn)
      simpa [Bases, finrank_fin_fun] using h
    have hcard_fiber (S : SubspaceOfDim F n m) :
        Nat.card {v : Bases // f v = S} =
          ∏ i : Fin m, (Fintype.card F ^ m - Fintype.card F ^ i.1) := by
      let e : {v : Bases // f v = S} ≃ {v : Fin m → S.1 // LinearIndependent F v} :=
        { toFun := fun v ↦
            ⟨fun i ↦ ⟨v.1.1 i, by
                have hmem : v.1.1 i ∈ Submodule.span F (Set.range v.1.1) :=
                  Submodule.subset_span ⟨i, rfl⟩
                exact congrArg Subtype.val v.2 ▸ hmem⟩,
             by
               have hli := v.1.2
               exact LinearIndependent.of_comp S.1.subtype hli⟩
          invFun := fun w ↦
            ⟨⟨fun i ↦ (w.1 i).1, w.2.map' S.1.subtype (Submodule.ker_subtype S.1)⟩, by
              apply Subtype.ext
              have hle : Submodule.span F (Set.range (fun i ↦ (w.1 i).1)) ≤ S.1 :=
                Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (w.1 i).2)
              have hdim : finrank F (Submodule.span F (Set.range (fun i ↦ (w.1 i).1))) =
                  finrank F S.1 := by
                have hli : LinearIndependent F (fun i ↦ (w.1 i : Fin n → F)) :=
                  w.2.map' S.1.subtype (Submodule.ker_subtype S.1)
                rw [finrank_span_eq_card hli, Fintype.card_fin, S.2]
              exact Submodule.eq_of_le_of_finrank_eq hle hdim⟩
          left_inv := fun v ↦ by ext i j; rfl
          right_inv := fun w ↦ by ext i j; rfl }
      rw [Nat.card_congr e]
      have h := card_linearIndependent (K := F) (V := S.1) (k := m) (by rw [S.2])
      simpa [S.2] using h
    have hmul :
        Nat.card Bases =
          Nat.card (SubspaceOfDim F n m) *
            ∏ i : Fin m, (Fintype.card F ^ m - Fintype.card F ^ i.1) := by
      have hfinB : Finite Bases := Finite.of_fintype _
      have hfinS : Finite (SubspaceOfDim F n m) := by
        have : Finite (Submodule F (Fin n → F)) :=
          Finite.of_injective (fun W : Submodule F (Fin n → F) ↦ (W : Set (Fin n → F)))
            (fun _ _ h ↦ SetLike.coe_injective h)
        exact Subtype.finite
      let := Fintype.ofFinite Bases
      let := Fintype.ofFinite (SubspaceOfDim F n m)
      simp only [Nat.card_eq_fintype_card] at hcard_fiber ⊢
      have hpart : Fintype.card Bases =
          ∑ S : SubspaceOfDim F n m, Fintype.card {v : Bases // f v = S} := by
        rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm]
      rw [hpart]
      have hfib (S : SubspaceOfDim F n m) :
          Fintype.card {v : Bases // f v = S} =
            ∏ i : Fin m, (Fintype.card F ^ m - Fintype.card F ^ i.1) := hcard_fiber S
      simp [hfib, Finset.sum_const, smul_eq_mul]
    rw [hcard_total] at hmul
    have hmulR : ((∏ i : Fin m, (Fintype.card F ^ n - Fintype.card F ^ i.1) : ℕ) : ℝ) =
        (Nat.card (SubspaceOfDim F n m) : ℝ) *
          ((∏ i : Fin m, (Fintype.card F ^ m - Fintype.card F ^ i.1) : ℕ) : ℝ) := by
      exact_mod_cast hmul
    have hq_nat : 1 < Fintype.card F := Fintype.one_lt_card
    have hcast_num : ((∏ i : Fin m, (Fintype.card F ^ n - Fintype.card F ^ i.1) : ℕ) : ℝ) =
        ∏ i ∈ Finset.range m, ((Fintype.card F : ℝ) ^ n - (Fintype.card F : ℝ) ^ i) := by
      rw [Nat.cast_prod,
        Fin.prod_univ_eq_prod_range (fun i ↦ ((Fintype.card F ^ n - Fintype.card F ^ i : ℕ) : ℝ))]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n := (Finset.mem_range.mp hi).le.trans hmn
      rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) hi_le), Nat.cast_pow, Nat.cast_pow]
    have hcast_den : ((∏ i : Fin m, (Fintype.card F ^ m - Fintype.card F ^ i.1) : ℕ) : ℝ) =
        ∏ i ∈ Finset.range m, ((Fintype.card F : ℝ) ^ m - (Fintype.card F : ℝ) ^ i) := by
      rw [Nat.cast_prod,
        Fin.prod_univ_eq_prod_range (fun i ↦ ((Fintype.card F ^ m - Fintype.card F ^ i : ℕ) : ℝ))]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ m := (Finset.mem_range.mp hi).le
      rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) hi_le), Nat.cast_pow, Nat.cast_pow]
    have hden_ne :
        (∏ i ∈ Finset.range m, ((Fintype.card F : ℝ) ^ m - (Fintype.card F : ℝ) ^ i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦
        sub_ne_zero.mpr (pow_lt_pow_right₀ hq (Finset.mem_range.mp hi)).ne'
    rw [hcast_num, hcast_den] at hmulR
    rw [qBinom_nat_eq_pow_sub hq hmn, Finset.prod_div_distrib, eq_div_iff hden_ne]
    exact hmulR.symm
  · have hlt : n < m := not_le.mp hmn
    have hemp : IsEmpty (SubspaceOfDim F n m) := ⟨fun S ↦ by
      have hle : finrank F S.1 ≤ n := by
        simpa [finrank_fin_fun] using Submodule.finrank_le S.1
      omega⟩
    have hzero : Nat.card (SubspaceOfDim F n m) = 0 := Nat.card_eq_zero.mpr (Or.inl hemp)
    rw [hzero, Nat.cast_zero, qBinom_of_lt _ (by omega)]

/-- **Monotonicity of Gaussian binomial coefficients** (`fact:q-binomial-monotone`,
`eq:n-m-ell-monotone`, `ff-rank.tex:1996`):
for `0 ≤ m ≤ ℓ ≤ n - m` and `q > 1`, `\binom{n}{m}_q ≤ \binom{n}{ℓ}_q`. -/
theorem qBinom_le_of_mem_Icc {q : ℝ} (hq : 1 < q) {n m ℓ : ℕ}
    (hm : m ≤ ℓ) (hℓ : ℓ ≤ n - m) :
    qBinom q n m ≤ qBinom q n ℓ := by
  have hstep : ∀ k : ℕ, m ≤ k → 2 * k ≤ n → qBinom q n m ≤ qBinom q n k := by
    intro k hmk hk2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    induction d with
    | zero => simp
    | succ d ih =>
      have hk1 : m + d + 1 ≤ n := by omega
      rw [show m + (d + 1) = (m + d) + 1 by omega, qBinom_nat_succ_right hq hk1]
      have hge1 : 1 ≤ (q ^ (n - (m + d)) - 1) / (q ^ (m + d + 1) - 1) := by
        rw [one_le_div (sub_pos.mpr (one_lt_pow₀ hq (by omega)))]
        have : q ^ (m + d + 1) ≤ q ^ (n - (m + d)) :=
          pow_le_pow_right₀ hq.le (by omega)
        linarith
      calc qBinom q n m ≤ qBinom q n (m + d : ℕ) := ih (by omega) (by omega)
        _ = qBinom q n (m + d : ℕ) * 1 := (mul_one _).symm
        _ ≤ qBinom q n (m + d : ℕ) * ((q ^ (n - (m + d)) - 1) / (q ^ (m + d + 1) - 1)) :=
          mul_le_mul_of_nonneg_left hge1 (qBinom_nonneg hq _ _)
  by_cases hhalf : 2 * ℓ ≤ n
  · exact hstep ℓ hm hhalf
  · have hsym := qBinom_symm hq n ℓ
    rw [show (n : ℤ) - (ℓ : ℤ) = ((n - ℓ : ℕ) : ℤ) by omega] at hsym
    rw [hsym]
    exact hstep (n - ℓ) (by omega) (by omega)

/-- **Product bound** (`prop:prodprop`, `ff-rank.tex:2021`):
for any finite set `I` of positive integers and `x ≥ 2`,
`1/4 ≤ ∏_{i ∈ I} (1 - x^{-i}) ≤ 1`. -/
theorem prod_one_sub_inv_pow_bounds {I : Finset ℕ} (hI : ∀ i ∈ I, 1 ≤ i)
    {x : ℝ} (hx : 2 ≤ x) :
    (1 / 4 : ℝ) ≤ ∏ i ∈ I, (1 - 1 / x ^ i) ∧ ∏ i ∈ I, (1 - 1 / x ^ i) ≤ 1 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hterm (i : ℕ) (hi : 1 ≤ i) : 0 ≤ 1 - 1 / x ^ i ∧ 1 - 1 / x ^ i ≤ 1 := by
    have h1 : 1 ≤ x ^ i := one_le_pow₀ (by linarith)
    have h2 : 0 < x ^ i := pow_pos hx0 i
    constructor
    · rw [sub_nonneg, div_le_one h2]; exact h1
    · linarith [div_pos zero_lt_one h2]
  constructor
  · -- Reduce to `I ⊆ Icc 1 N` for `N = I.sup id + 1`.
    set N := I.sup id + 1
    have hsub : I ⊆ Finset.Icc 1 N := fun i hi ↦
      Finset.mem_Icc.mpr ⟨hI i hi, Nat.le_succ_of_le (Finset.le_sup (f := id) hi)⟩
    have hmono : ∏ i ∈ Finset.Icc 1 N, (1 - 1 / x ^ i) ≤ ∏ i ∈ I, (1 - 1 / x ^ i) := by
      have hsdiff : ∏ i ∈ Finset.Icc 1 N, (1 - 1 / x ^ i) =
          (∏ i ∈ Finset.Icc 1 N \ I, (1 - 1 / x ^ i)) * ∏ i ∈ I, (1 - 1 / x ^ i) :=
        (Finset.prod_sdiff hsub).symm
      rw [hsdiff]
      have hle1 : ∏ i ∈ Finset.Icc 1 N \ I, (1 - 1 / x ^ i) ≤ 1 :=
        Finset.prod_le_one₀
          (fun i hi ↦ (hterm i (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hi).1).1).1)
          (fun i hi ↦ (hterm i (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hi).1).1).2)
      have hnn : 0 ≤ ∏ i ∈ I, (1 - 1 / x ^ i) :=
        Finset.prod_nonneg fun i hi ↦ (hterm i (hI i hi)).1
      nlinarith
    -- Bernoulli / union-bound induction: `∏_{i ∈ S} (1 - a_i) ≥ 1 - ∑_{i ∈ S} a_i`.
    have hbern : ∀ (S : Finset ℕ) (a : ℕ → ℝ), (∀ i ∈ S, 0 ≤ a i ∧ a i ≤ 1) →
        1 - ∑ i ∈ S, a i ≤ ∏ i ∈ S, (1 - a i) := by
      intro S a ha
      induction S using Finset.cons_induction with
      | empty => simp
      | cons j T hj ih =>
        rw [Finset.sum_cons, Finset.prod_cons]
        have hj0 := ha j (Finset.mem_cons_self j T)
        have hT := ih fun i hi ↦ ha i (Finset.mem_cons_of_mem hi)
        have h1 : 0 ≤ 1 - a j := by linarith
        have h2 : (1 - a j) * (1 - ∑ i ∈ T, a i) ≤ (1 - a j) * ∏ i ∈ T, (1 - a i) :=
          mul_le_mul_of_nonneg_left hT h1
        have hsum_nn : 0 ≤ ∑ i ∈ T, a i :=
          Finset.sum_nonneg fun i hi ↦ (ha i (Finset.mem_cons_of_mem hi)).1
        nlinarith
    have hsplit : Finset.Icc 1 N = cons 1 (Finset.Icc 2 N) (by simp) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_cons]; omega
    rw [hsplit, Finset.prod_cons] at hmono
    have htail : 1 - ∑ i ∈ Finset.Icc 2 N, (1 / x ^ i) ≤
        ∏ i ∈ Finset.Icc 2 N, (1 - 1 / x ^ i) := by
      refine hbern _ _ fun i hi ↦ ?_
      have hi1 : 1 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
      have hpos : 0 < x ^ i := pow_pos hx0 i
      exact ⟨by positivity, (div_le_one hpos).mpr (one_le_pow₀ (by linarith))⟩
    have hgeom : ∑ i ∈ Finset.Icc 2 N, (1 / x ^ i) ≤ 1 / (x * (x - 1)) := by
      have hshift : ∑ i ∈ Finset.Icc 2 N, (1 / x ^ i) =
          (1 / x ^ 2) * ∑ j ∈ Finset.range (N - 1), (1 / x) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun i _ ↦ i - 2) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
          (fun j hj ↦ ?_) (fun i hi ↦ ?_)
        · rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
        · rw [Finset.mem_Icc] at hi₁ hi₂; omega
        · rw [Finset.mem_range] at hj
          exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · rw [Finset.mem_Icc] at hi
          rw [one_div_pow, one_div_mul_one_div, ← pow_add, show 2 + (i - 2) = i by omega]
      rw [hshift, geom_sum_eq (by
        have : 1 / x < 1 := (div_lt_one hx0).mpr (by linarith)
        exact this.ne)]
      have h1 : 1 - (1 / x) ^ (N - 1) ≤ 1 := by
        have : 0 ≤ (1 / x) ^ (N - 1) := by positivity
        linarith
      have h2 : 0 < 1 - 1 / x := by
        have : 1 / x < 1 := (div_lt_one hx0).mpr (by linarith)
        linarith
      have hdiv : ((1 / x) ^ (N - 1) - 1) / (1 / x - 1) =
          (1 - (1 / x) ^ (N - 1)) / (1 - 1 / x) := by
        rw [← neg_sub 1 ((1 / x) ^ (N - 1)), ← neg_sub 1 (1 / x), neg_div_neg_eq]
      rw [hdiv]
      calc (1 / x ^ 2) * ((1 - (1 / x) ^ (N - 1)) / (1 - 1 / x))
          ≤ (1 / x ^ 2) * (1 / (1 - 1 / x)) := by gcongr
        _ = 1 / (x * (x - 1)) := by
            have hx1 : x - 1 ≠ 0 := by linarith
            field_simp [hx0.ne', hx1]
    have hprod_ge : (1 / 4 : ℝ) ≤ (1 - 1 / x ^ 1) * (1 - 1 / (x * (x - 1))) := by
      have hx1 : (0 : ℝ) < x - 1 := by linarith
      have h1 : (1 / 2 : ℝ) ≤ 1 - 1 / x ^ 1 := by
        rw [pow_one, le_sub_comm, div_le_iff₀ hx0]; linarith
      have h2 : (1 / 2 : ℝ) ≤ 1 - 1 / (x * (x - 1)) := by
        rw [le_sub_comm, div_le_iff₀ (mul_pos hx0 hx1)]; nlinarith
      nlinarith
    have h1x_nn : 0 ≤ 1 - 1 / x ^ 1 := (hterm 1 le_rfl).1
    calc (1 / 4 : ℝ) ≤ (1 - 1 / x ^ 1) * (1 - 1 / (x * (x - 1))) := hprod_ge
      _ ≤ (1 - 1 / x ^ 1) * (1 - ∑ i ∈ Finset.Icc 2 N, 1 / x ^ i) :=
          mul_le_mul_of_nonneg_left (by linarith) h1x_nn
      _ ≤ (1 - 1 / x ^ 1) * ∏ i ∈ Finset.Icc 2 N, (1 - 1 / x ^ i) :=
          mul_le_mul_of_nonneg_left htail h1x_nn
      _ ≤ ∏ i ∈ I, (1 - 1 / x ^ i) := hmono
  · exact Finset.prod_le_one₀ (fun i hi ↦ (hterm i (hI i hi)).1)
      (fun i hi ↦ (hterm i (hI i hi)).2)

/-- **Bounds on Gaussian binomial coefficients** (`cor:qbinbound`, `ff-rank.tex:2043`):
for integers `0 ≤ m ≤ n` and real `q ≥ 2`,
`q^(m*(n-m)) ≤ \binom{n}{m}_q ≤ 4 * q^(m*(n-m))`. -/
theorem qBinom_bounds {q : ℝ} (hq : 2 ≤ q) {n m : ℕ} (hmn : m ≤ n) :
    q ^ (m * (n - m)) ≤ qBinom q n m ∧ qBinom q n m ≤ 4 * q ^ (m * (n - m)) := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  rw [qBinom_nat_eq_pow_sub hq1 hmn]
  constructor
  · have hterm (i : ℕ) (hi : i < m) : q ^ (n - m) ≤ (q ^ n - q ^ i) / (q ^ m - q ^ i) := by
      have hden : 0 < q ^ m - q ^ i := sub_pos.mpr (pow_lt_pow_right₀ hq1 hi)
      rw [le_div_iff₀ hden, mul_sub, ← pow_add, Nat.sub_add_cancel hmn]
      have : q ^ i ≤ q ^ (n - m) * q ^ i :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq1.le)
      linarith
    calc q ^ (m * (n - m)) = ∏ _i ∈ Finset.range m, q ^ (n - m) := by
          rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
      _ ≤ ∏ i ∈ Finset.range m, (q ^ n - q ^ i) / (q ^ m - q ^ i) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
            (fun i hi ↦ hterm i (Finset.mem_range.mp hi))
  · have hnum : ∏ i ∈ Finset.range m, (q ^ n - q ^ i) ≤ q ^ (m * n) := by
      calc ∏ i ∈ Finset.range m, (q ^ n - q ^ i)
          ≤ ∏ _i ∈ Finset.range m, q ^ n :=
            Finset.prod_le_prod₀
              (fun i hi ↦ sub_nonneg.mpr (pow_le_pow_right₀ hq1.le
                ((Finset.mem_range.mp hi).le.trans hmn)))
              (fun i _ ↦ by linarith [pow_pos hq0 i])
        _ = q ^ (m * n) := by rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
    have hden_eq : ∏ i ∈ Finset.range m, (q ^ m - q ^ i) =
        q ^ (m * m) * ∏ j ∈ Finset.Icc 1 m, (1 - 1 / q ^ j) := by
      have hfac (i : ℕ) (hi : i < m) :
          q ^ m - q ^ i = q ^ m * (1 - 1 / q ^ (m - i)) := by
        rw [mul_sub, mul_one, mul_one_div]
        congr 1
        rw [eq_div_iff (pow_pos hq0 _).ne', ← pow_add, Nat.add_sub_cancel' hi.le]
      calc ∏ i ∈ Finset.range m, (q ^ m - q ^ i)
          = ∏ i ∈ Finset.range m, (q ^ m * (1 - 1 / q ^ (m - i))) :=
            Finset.prod_congr rfl fun i hi ↦ hfac i (Finset.mem_range.mp hi)
        _ = (∏ _i ∈ Finset.range m, q ^ m) * ∏ i ∈ Finset.range m, (1 - 1 / q ^ (m - i)) :=
            Finset.prod_mul_distrib
        _ = q ^ (m * m) * ∏ j ∈ Finset.Icc 1 m, (1 - 1 / q ^ j) := by
            rw [Finset.prod_const, Finset.card_range, ← pow_mul]
            congr 1
            refine Finset.prod_bij (fun i _ ↦ m - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
              (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
            · rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
            · rw [Finset.mem_range] at hi₁ hi₂; omega
            · rw [Finset.mem_Icc] at hj
              exact ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩
    have hprod_lb : (1 / 4 : ℝ) ≤ ∏ j ∈ Finset.Icc 1 m, (1 - 1 / q ^ j) :=
      (prod_one_sub_inv_pow_bounds (fun j hj ↦ (Finset.mem_Icc.mp hj).1) hq).1
    have hden_pos : 0 < ∏ i ∈ Finset.range m, (q ^ m - q ^ i) :=
      Finset.prod_pos fun i hi ↦ sub_pos.mpr (pow_lt_pow_right₀ hq1 (Finset.mem_range.mp hi))
    have hden_lb : (1 / 4 : ℝ) * q ^ (m * m) ≤ ∏ i ∈ Finset.range m, (q ^ m - q ^ i) := by
      rw [hden_eq]; nlinarith [pow_pos hq0 (m * m)]
    rw [Finset.prod_div_distrib, div_le_iff₀ hden_pos]
    have hpow_eq : q ^ (m * n) = q ^ (m * (n - m)) * q ^ (m * m) := by
      rw [← pow_add, ← mul_add, Nat.sub_add_cancel hmn]
    calc ∏ i ∈ Finset.range m, (q ^ n - q ^ i)
        ≤ q ^ (m * n) := hnum
      _ = 4 * q ^ (m * (n - m)) * ((1 / 4 : ℝ) * q ^ (m * m)) := by rw [hpow_eq]; ring
      _ ≤ 4 * q ^ (m * (n - m)) * ∏ i ∈ Finset.range m, (q ^ m - q ^ i) :=
          mul_le_mul_of_nonneg_left hden_lb (by positivity)

/-- **Cauchy binomial theorem** (`eq:cauchybinom`, `ff-rank.tex:2060`):
in `ℝ[X]`, `∏_{i < n} (1 + q^i X) = ∑_{i ≤ n} q^{i.choose 2} \binom{n}{i}_q X^i`
for any `q > 1` and `n : ℕ`. -/
theorem cauchy_qBinom_theorem {q : ℝ} (hq : 1 < q) (n : ℕ) :
    ∏ i ∈ Finset.range n, (1 + Polynomial.C (q ^ i) * Polynomial.X) =
      ∑ i ∈ Finset.range (n + 1),
        Polynomial.C (q ^ i.choose 2 * qBinom q n i) * Polynomial.X ^ i := by
  induction n with
  | zero =>
    simp [qBinom_zero_right]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, mul_add, mul_one]
    ext k
    have hcoeff_sum (N : ℕ) (f : ℕ → Polynomial ℝ) :
        (∑ i ∈ Finset.range N, f i).coeff k = ∑ i ∈ Finset.range N, (f i).coeff k :=
      map_sum (Polynomial.lcoeff ℝ k) f (Finset.range N)
    rw [Polynomial.coeff_add, hcoeff_sum, hcoeff_sum]
    simp only [Polynomial.coeff_C_mul_X_pow]
    have hL1 : ∑ x ∈ Finset.range (n + 1), (if k = x then q ^ x.choose 2 * qBinom q n x else 0) =
        if k ≤ n then q ^ k.choose 2 * qBinom q n k else 0 := by
      by_cases hk : k ≤ n
      · rw [Finset.sum_eq_single k]
        · simp [hk]
        · intro x _ hxk; simp [Ne.symm hxk]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), Finset.sum_eq_zero]
        intro x hx; simp [show k ≠ x by have := Finset.mem_range.mp hx; omega]
    have hL2 :
        ((∑ i ∈ Finset.range (n + 1),
            Polynomial.C (q ^ i.choose 2 * qBinom q n i) * Polynomial.X ^ i) *
          (Polynomial.C (q ^ n) * Polynomial.X)).coeff k =
        if 1 ≤ k ∧ k ≤ n + 1 then
          q ^ (k - 1).choose 2 * qBinom q n (k - 1 : ℕ) * q ^ n
        else 0 := by
      have hrewrite :
          (∑ i ∈ Finset.range (n + 1),
              Polynomial.C (q ^ i.choose 2 * qBinom q n i) * Polynomial.X ^ i) *
            (Polynomial.C (q ^ n) * Polynomial.X) =
          ∑ i ∈ Finset.range (n + 1),
            Polynomial.C (q ^ i.choose 2 * qBinom q n i * q ^ n) * Polynomial.X ^ (i + 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Polynomial.C_mul, pow_succ]
        ring
      rw [hrewrite, hcoeff_sum]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hk : 1 ≤ k ∧ k ≤ n + 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), Finset.sum_eq_single (k - 1)]
        · rw [ite_eq_left_iff.mpr (fun h ↦ by omega)]
        · intro x _ hxk; simp [show k ≠ x + 1 by omega]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), Finset.sum_eq_zero]
        intro x hx; simp [show k ≠ x + 1 by have := Finset.mem_range.mp hx; omega]
    have hR :
        ∑ x ∈ Finset.range (n + 1 + 1),
          (if k = x then q ^ x.choose 2 * qBinom q (n + 1 : ℕ) x else 0) =
        if k ≤ n + 1 then q ^ k.choose 2 * qBinom q (n + 1 : ℕ) k else 0 := by
      by_cases hk : k ≤ n + 1
      · rw [Finset.sum_eq_single k]
        · simp [hk]
        · intro x _ hxk; simp [Ne.symm hxk]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), Finset.sum_eq_zero]
        intro x hx; simp [show k ≠ x by have := Finset.mem_range.mp hx; omega]
    rw [hL2, hL1, hR]
    rcases k with _ | k
    · simp only [Nat.zero_le, ↓reduceIte, Nat.choose_zero_succ, pow_zero, one_mul,
        Nat.cast_zero, nonpos_iff_eq_zero, one_ne_zero, false_and, add_zero]
      rw [qBinom_zero_right q (by omega), qBinom_zero_right q (by omega)]
    · by_cases hk : k ≤ n
      · simp only [Nat.add_le_add_iff_right, hk, ↓reduceIte, Nat.le_add_left, true_and,
          Nat.add_sub_cancel]
        -- Use `qBinom_pascal` with `(n + 1 - (k + 1))` symmetry or direct algebra!
        have hch : (k + 1).choose 2 = k.choose 2 + k := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
        by_cases hkn : k + 1 ≤ n
        · simp only [hkn, ↓reduceIte]
          -- Symmetric Pascal: `\binom{n+1}{k+1}_q = \binom{n}{k+1}_q + q^(n-k) \binom{n}{k}_q`.
          have hsym_pasc : qBinom q (n + 1 : ℕ) (k + 1 : ℕ) =
              qBinom q n (k + 1 : ℕ) + q ^ (n - k) * qBinom q n k := by
            have h1 := qBinom_symm hq (n + 1 : ℕ) (k + 1 : ℕ)
            have h2 := qBinom_symm hq n (k + 1 : ℕ)
            have h3 := qBinom_symm hq n k
            have h4 := qBinom_pascal hq n (n - k - 1)
            have he1 : ((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = ((n - k - 1 + 1 : ℕ) : ℤ) := by
              omega
            have he2 : (n : ℤ) - ((k + 1 : ℕ) : ℤ) = ((n - k - 1 : ℕ) : ℤ) := by omega
            have he3 : (n : ℤ) - (k : ℤ) = ((n - k - 1 + 1 : ℕ) : ℤ) := by omega
            rw [he1] at h1; rw [he2] at h2; rw [he3] at h3
            rw [h1, h2, h3, h4, show n - k - 1 + 1 = n - k by omega]
            ring
          rw [hsym_pasc, hch, pow_add, mul_add]
          have hpow : q ^ k.choose 2 * q ^ k * (q ^ (n - k) * qBinom q n k) =
              q ^ k.choose 2 * qBinom q n k * q ^ n := by
            have : q ^ k * q ^ (n - k) = q ^ n := by
              rw [← pow_add, Nat.add_sub_cancel' hk]
            calc q ^ k.choose 2 * q ^ k * (q ^ (n - k) * qBinom q n k)
                = q ^ k.choose 2 * (q ^ k * q ^ (n - k)) * qBinom q n k := by ring
              _ = q ^ k.choose 2 * q ^ n * qBinom q n k := by rw [this]
              _ = q ^ k.choose 2 * qBinom q n k * q ^ n := by ring
          linarith
        · have rfl_kn : k = n := by omega
          subst rfl_kn
          simp only [show ¬(k + 1 ≤ k) by omega, ↓reduceIte, zero_add]
          rw [qBinom_self hq (by omega), qBinom_self hq (by omega), mul_one, mul_one, hch, pow_add]
      · have hk1 : ¬(k + 1 ≤ n + 1) := by omega
        have hk2 : ¬(k + 1 ≤ n) := by omega
        simp [hk1, hk2]

/-- **Polynomial orthogonality from Cauchy binomial theorem** (`cor:qbinompoly`,
`eq:orthog-binom`, `ff-rank.tex:2068`): for `n ≥ 1`, `q > 1`, and any real polynomial `g`
with `g.degree < n`, `∑_{i=0}^n (-1)^i q^{i.choose 2} \binom{n}{i}_q g(q^{-i}) = 0`. -/
theorem sum_alternating_qBinom_poly_eq_zero {q : ℝ} (hq : 1 < q) {n : ℕ}
    (g : Polynomial ℝ) (hg : g.degree < n) :
    ∑ i ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ i * q ^ i.choose 2 * qBinom q n i * g.eval (q ^ (-(i : ℤ))) = 0 := by
  have hq0 : q ≠ 0 := by linarith
  have hmonom (d : ℕ) (hd : d < n) :
      ∑ i ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ i * q ^ i.choose 2 * qBinom q n i * (q ^ (-(i : ℤ))) ^ d = 0 := by
    have hcauchy := congrArg (Polynomial.evalRingHom (-q ^ (-(d : ℤ)))) (cauchy_qBinom_theorem hq n)
    rw [map_prod, map_sum] at hcauchy
    simp only [Polynomial.coe_evalRingHom] at hcauchy
    have hlhs :
        ∏ i ∈ Finset.range n,
          Polynomial.eval (-q ^ (-(d : ℤ))) (1 + Polynomial.C (q ^ i) * Polynomial.X) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hd) ?_
      simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, mul_neg]
      rw [← zpow_natCast, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero, add_neg_cancel]
    rw [hlhs] at hcauchy
    rw [hcauchy]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [neg_pow (q ^ (-(d : ℤ))) i, ← zpow_natCast (q ^ (-(d : ℤ))) i, ← zpow_mul,
      ← zpow_natCast (q ^ (-(i : ℤ))) d, ← zpow_mul]
    have hmul : (-(d : ℤ)) * (i : ℤ) = (-(i : ℤ)) * (d : ℤ) := by ring
    rw [hmul]; ring
  -- Expand `g.eval` as a finite sum over `d < n`.
  have heval' (x : ℝ) : g.eval x = ∑ d ∈ Finset.range n, g.coeff d * x ^ d := by
    by_cases hg0 : g = 0
    · simp [hg0]
    · have hnd : g.natDegree < n := by
        rw [Polynomial.degree_eq_natDegree hg0] at hg
        exact WithBot.coe_lt_coe.mp hg
      exact Polynomial.eval_eq_sum_range' hnd x
  simp_rw [heval', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hpull :
      ∑ i ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ i * q ^ i.choose 2 * qBinom q n i * (g.coeff d * (q ^ (-(i : ℤ))) ^ d) =
      g.coeff d * ∑ i ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ i * q ^ i.choose 2 * qBinom q n i * (q ^ (-(i : ℤ))) ^ d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hpull, hmonom d (Finset.mem_range.mp hd), mul_zero]

end GaussianBinomial

end Papers.arxiv_2410_20094
