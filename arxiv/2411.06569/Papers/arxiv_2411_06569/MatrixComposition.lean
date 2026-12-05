module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G V Sumukha Bharadwaj, S Raja, "Randomized
   Black-Box PIT for Small Depth +-Regular Non-commutative Circuits", arXiv:2411.06569,
   https://arxiv.org/abs/2411.06569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06569.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod

/-!
# Composing substitution matrices via Kronecker products (Section 3, Appendix B)

This module formalizes Lemma `composing-substitution-mat` (`main.tex:398-408`, Appendix B,
`main.tex:1554-1622`): a sequence of `K` linear matrix substitutions
`A_i = (A_{i,1}, ..., A_{i,n_i})` of dimensions `d_1, ..., d_K` can be collapsed into a single
matrix substitution `C = (C_1, ..., C_n)` of dimension `∏ i, d_i` via iterated Kronecker products,
such that evaluating `f` on `C` yields the exact sequential evaluation at the corresponding product
entry (and more generally at arbitrary multi-entry linear combinations over accepting states).

## Main definitions

* `LinearMatrixSub`: a family of matrices `M_x = ∑ z, A_x^(z) · z` that are homogeneous linear in
  the next alphabet `Z`.
* `kroneckerCompose`: one-step Kronecker composition `C_x = ∑ z, A_x^(z) ⊗ M₂ z`.
* `SubChain`: a chain of `K` composable linear matrix substitutions of dimensions `d_1, ..., d_K`.

## Main results

* `eval_kroneckerCompose_apply`: exact two-step composition identity at every matrix entry
  `((p₁, p₂), (q₁, q₂))`.
* `eval_kroneckerCompose_sum`: multi-entry accepting-state composition identity.
* `composing_substitution_matrices`: Lemma `composing-substitution-mat` (`main.tex:398-408`) for
  any chain of `K` linear substitution matrices, yielding a single matrix substitution of dimension
  `∏ i, d_i` matching the sequential `[1, d_i]`-entry evaluation.
-/

public section

namespace Papers.arxiv_2411_06569

open FreeAlgebra

/-- A linear matrix substitution from alphabet `X` into `Q × Q` matrices over `FreeAlgebra K Z`,
represented by its scalar coefficient matrices `coeff x z : Matrix Q Q K` so that
`mat x = ∑ z, coeff x z · z` (`main.tex:403`). -/
structure LinearMatrixSub (K : Type*) [CommSemiring K] (Q X Z : Type*) [Fintype Z] where
  /-- Scalar matrix `A_{x}^{(z)} ∈ K^{Q × Q}` multiplying the variable `z ∈ Z`. -/
  coeff : X → Z → Matrix Q Q K

namespace LinearMatrixSub

variable {K Q X Z : Type*} [CommSemiring K] [Fintype Z]

/-- The matrix `A_x = ∑ z, A_x^{(z)} · ι_K(z)` over `FreeAlgebra K Z`. -/
noncomputable def toMatrix (L : LinearMatrixSub K Q X Z) (x : X) :
    Matrix Q Q (FreeAlgebra K Z) :=
  Matrix.of fun p q => ∑ z : Z, L.coeff x z p q • FreeAlgebra.ι K z

/-- Evaluating `f : FreeAlgebra K X` at the linear substitution matrices `L.toMatrix`. -/
noncomputable def eval [Fintype Q] [DecidableEq Q] (L : LinearMatrixSub K Q X Z) :
    FreeAlgebra K X →ₐ[K] Matrix Q Q (FreeAlgebra K Z) :=
  FreeAlgebra.lift K L.toMatrix

/-- Entry `(p, q)` of `L.toMatrix x` is `∑ z, L.coeff x z p q • ι K z`. -/
@[simp] theorem toMatrix_apply (L : LinearMatrixSub K Q X Z) (x : X) (p q : Q) :
    L.toMatrix x p q = ∑ z : Z, L.coeff x z p q • FreeAlgebra.ι K z := by
  rw [toMatrix]
  rfl

/-- Evaluating a single variable `ι K x` under `L.eval` gives `L.toMatrix x`. -/
@[simp] theorem eval_ι [Fintype Q] [DecidableEq Q] (L : LinearMatrixSub K Q X Z) (x : X) :
    L.eval (FreeAlgebra.ι K x) = L.toMatrix x :=
  FreeAlgebra.lift_ι_apply L.toMatrix x

end LinearMatrixSub

/-- Compose a linear matrix substitution `L : LinearMatrixSub K Q₁ X Z` with an arbitrary matrix
substitution `M₂ : Z → Matrix Q₂ Q₂ A` into a single `Q₁ × Q₂` matrix substitution over any
`K`-algebra `A`, via `C x = ∑ z, L.coeff x z ⊗ M₂ z` (`main.tex:1578`). -/
def kroneckerCompose {K Q₁ Q₂ X Z A : Type*} [CommSemiring K] [Fintype Z]
    [Semiring A] [Algebra K A]
    (L : LinearMatrixSub K Q₁ X Z) (M₂ : Z → Matrix Q₂ Q₂ A) (x : X) :
    Matrix (Q₁ × Q₂) (Q₁ × Q₂) A :=
  ∑ z : Z, Matrix.kroneckerMap (· • ·) (L.coeff x z) (M₂ z)

/-- Entrywise formula for `kroneckerCompose`. -/
theorem kroneckerCompose_apply {K Q₁ Q₂ X Z A : Type*} [CommSemiring K] [Fintype Z]
    [Semiring A] [Algebra K A]
    (L : LinearMatrixSub K Q₁ X Z) (M₂ : Z → Matrix Q₂ Q₂ A) (x : X)
    (p₁ q₁ : Q₁) (p₂ q₂ : Q₂) :
    kroneckerCompose L M₂ x (p₁, p₂) (q₁, q₂) =
      ∑ z : Z, L.coeff x z p₁ q₁ • M₂ z p₂ q₂ := by
  simp [kroneckerCompose, Matrix.sum_apply, Matrix.kroneckerMap_apply]

/-- The block-matrix `K`-algebra homomorphism `Matrix Q₁ Q₁ B →ₐ[K] Matrix (Q₁ × Q₂) (Q₁ × Q₂) A`
induced by applying an algebra homomorphism `φ : B →ₐ[K] Matrix Q₂ Q₂ A` entrywise. -/
private def blockEvalAlgHom {K Q₁ Q₂ B A : Type*} [CommSemiring K]
    [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    [Semiring B] [Algebra K B] [Semiring A] [Algebra K A]
    (φ : B →ₐ[K] Matrix Q₂ Q₂ A) :
    Matrix Q₁ Q₁ B →ₐ[K] Matrix (Q₁ × Q₂) (Q₁ × Q₂) A where
  toFun M := Matrix.of fun p q => φ (M p.1 q.1) p.2 q.2
  map_one' := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    by_cases h1 : p₁ = q₁
    · subst h1
      simp [Matrix.one_apply]
    · simp [Matrix.one_apply, h1]
  map_mul' M N := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply]
    rw [Fintype.sum_prod_type]
  map_zero' := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp
  map_add' M N := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp
  commutes' c := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    by_cases h1 : p₁ = q₁
    · subst h1
      by_cases h2 : p₂ = q₂
      · subst h2
        simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
      · simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, h2]
    · simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, h1]

/-- Two-step matrix composition identity (Base case `K = 2` of Lemma `composing-substitution-mat`,
`main.tex:1561-1603`): evaluating `f` on `kroneckerCompose L M₂` at entry `((p₁, p₂), (q₁, q₂))`
equals sequentially evaluating `f` on `L`, taking entry `(p₁, q₁)`, evaluating on `M₂`, and taking
entry `(p₂, q₂)`. -/
theorem eval_kroneckerCompose_apply {K Q₁ Q₂ X Z A : Type*} [CommSemiring K]
    [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] [Fintype Z]
    [Semiring A] [Algebra K A]
    (L : LinearMatrixSub K Q₁ X Z) (M₂ : Z → Matrix Q₂ Q₂ A)
    (f : FreeAlgebra K X) (p₁ q₁ : Q₁) (p₂ q₂ : Q₂) :
    FreeAlgebra.lift K (kroneckerCompose L M₂) f (p₁, p₂) (q₁, q₂) =
      FreeAlgebra.lift K M₂ (L.eval f p₁ q₁) p₂ q₂ := by
  let ψ := blockEvalAlgHom (Q₁ := Q₁) (FreeAlgebra.lift K M₂)
  have hhom : FreeAlgebra.lift K (kroneckerCompose L M₂) = ψ.comp L.eval := by
    apply FreeAlgebra.hom_ext
    funext x
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply,
      LinearMatrixSub.eval_ι, kroneckerCompose_apply, ψ, blockEvalAlgHom, AlgHom.coe_mk,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
      LinearMatrixSub.toMatrix_apply, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]
  have hval := congrArg (fun M => M (p₁, p₂) (q₁, q₂)) (congrArg (fun h => h f) hhom)
  simpa [ψ, blockEvalAlgHom] using hval

/-- Multi-entry two-step matrix composition identity (`main.tex:907-916`): summing over product
accepting states `F₁ × F₂` of `kroneckerCompose L M₂` equals sequentially taking the `F₁`-sum
output of `L` followed by the `F₂`-sum output of `M₂`. -/
theorem eval_kroneckerCompose_sum {K Q₁ Q₂ X Z A : Type*} [CommSemiring K]
    [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] [Fintype Z]
    [Semiring A] [Algebra K A]
    (L : LinearMatrixSub K Q₁ X Z) (M₂ : Z → Matrix Q₂ Q₂ A)
    (f : FreeAlgebra K X) (p₁ : Q₁) (p₂ : Q₂) (F₁ : Finset Q₁) (F₂ : Finset Q₂) :
    ∑ q ∈ F₁ ×ˢ F₂, FreeAlgebra.lift K (kroneckerCompose L M₂) f (p₁, p₂) q =
      ∑ q₂ ∈ F₂, FreeAlgebra.lift K M₂ (∑ q₁ ∈ F₁, L.eval f p₁ q₁) p₂ q₂ := by
  rw [Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₂ _ => ?_
  rw [map_sum]
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  exact eval_kroneckerCompose_apply L M₂ f p₁ q₁ p₂ q₂

/-- Composing two linear matrix substitutions yields a linear matrix substitution on the product
state space `Q₁ × Q₂`. -/
def LinearMatrixSub.comp {K Q₁ Q₂ X Z W : Type*} [CommSemiring K]
    [Fintype Z] [Fintype W]
    (L₁ : LinearMatrixSub K Q₁ X Z) (L₂ : LinearMatrixSub K Q₂ Z W) :
    LinearMatrixSub K (Q₁ × Q₂) X W where
  coeff x w := ∑ z : Z, Matrix.kronecker (L₁.coeff x z) (L₂.coeff z w)

/-- The matrix of `L₁.comp L₂` agrees with `kroneckerCompose L₁ L₂.toMatrix`. -/
theorem LinearMatrixSub.toMatrix_comp {K Q₁ Q₂ X Z W : Type*} [CommSemiring K]
    [Fintype Z] [Fintype W]
    (L₁ : LinearMatrixSub K Q₁ X Z) (L₂ : LinearMatrixSub K Q₂ Z W) (x : X) :
    (L₁.comp L₂).toMatrix x = kroneckerCompose L₁ L₂.toMatrix x := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [toMatrix_apply, LinearMatrixSub.comp, Matrix.sum_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply, kroneckerCompose_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]

/-- Reindexing the state space of a linear matrix substitution along an equivalence `e : Q ≃ Q'`. -/
def LinearMatrixSub.reindex {K Q Q' X Z : Type*} [CommSemiring K] [Fintype Z]
    (e : Q ≃ Q') (L : LinearMatrixSub K Q X Z) : LinearMatrixSub K Q' X Z where
  coeff x z := Matrix.reindex e e (L.coeff x z)

/-- The `K`-algebra homomorphism induced by reindexing rows and columns along `e : Q ≃ Q'`. -/
private def reindexMatrixAlgHom {K Q Q' A : Type*} [CommSemiring K]
    [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']
    [Semiring A] [Algebra K A] (e : Q ≃ Q') :
    Matrix Q Q A →ₐ[K] Matrix Q' Q' A where
  toFun M := Matrix.reindex e e M
  map_one' := by
    ext p q
    simp [Matrix.one_apply]
  map_mul' M N := by
    ext p q
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact Fintype.sum_equiv e _ _ fun r => by simp
  map_zero' := by ext p q; simp
  map_add' M N := by ext p q; simp
  commutes' c := by
    ext p q
    by_cases h : p = q
    · subst h; simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one, h]

/-- Evaluating a reindexed linear matrix substitution commutes with `Matrix.reindex`. -/
theorem LinearMatrixSub.eval_reindex {K Q Q' X Z : Type*} [CommSemiring K]
    [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q'] [Fintype Z]
    (e : Q ≃ Q') (L : LinearMatrixSub K Q X Z) (f : FreeAlgebra K X) (p q : Q') :
    (L.reindex e).eval f p q = L.eval f (e.symm p) (e.symm q) := by
  let ψ := reindexMatrixAlgHom (K := K) (A := FreeAlgebra K Z) e
  have hhom : (L.reindex e).eval = ψ.comp L.eval := by
    apply FreeAlgebra.hom_ext
    funext x
    ext a b
    simp [LinearMatrixSub.reindex, ψ, reindexMatrixAlgHom]
  have hval := congrArg (fun M => M p q) (congrArg (fun h => h f) hhom)
  simpa [ψ, reindexMatrixAlgHom] using hval

/-- A composable chain of `k` linear matrix substitutions of dimensions `d_1, ..., d_k` over `K`,
mapping an input alphabet `Fin n_0` through intermediate alphabets `Fin n_1, ..., Fin n_k`
(Lemma `composing-substitution-mat`, `main.tex:398-408`). -/
inductive SubChain (K : Type*) [CommSemiring K] : ℕ → ℕ → ℕ → Type _ where
  /-- Single substitution step (`k = 1`) of positive dimension `d`. -/
  | single {n₀ n₁ d : ℕ} (hd : 0 < d) (L : LinearMatrixSub K (Fin d) (Fin n₀) (Fin n₁)) :
      SubChain K 1 n₀ n₁
  /-- Append one more substitution step of positive dimension `d` to a `k`-step chain. -/
  | snoc {k n₀ n₁ n₂ d : ℕ} (hd : 0 < d)
      (init : SubChain K k n₀ n₁)
      (last : LinearMatrixSub K (Fin d) (Fin n₁) (Fin n₂)) :
      SubChain K (k + 1) n₀ n₂

namespace SubChain

variable {K : Type*} [CommSemiring K]

/-- Product `∏_{i=1}^k d_i` of the matrix dimensions in the chain. -/
def prodDim : {k n₀ n₁ : ℕ} → SubChain K k n₀ n₁ → ℕ
  | _, _, _, .single (d := d) _ _ => d
  | _, _, _, .snoc (d := d) _ init _ => init.prodDim * d

/-- The product dimension of a chain is strictly positive. -/
theorem prodDim_pos : {k n₀ n₁ : ℕ} → (ch : SubChain K k n₀ n₁) → 0 < ch.prodDim
  | _, _, _, .single hd _ => hd
  | _, _, _, .snoc hd init _ => Nat.mul_pos init.prodDim_pos hd

/-- Sequential evaluation `f_k` along the chain, taking the `(0, d_i - 1)` (1-indexed `[1, d_i]`)
entry at each step (`main.tex:403`). -/
noncomputable def seqEval : {k n₀ n₁ : ℕ} → (ch : SubChain K k n₀ n₁) →
    FreeAlgebra K (Fin n₀) → FreeAlgebra K (Fin n₁)
  | _, _, _, .single hd L, f =>
      L.eval f ⟨0, hd⟩ ⟨_ - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  | _, _, _, .snoc hd init last, f =>
      last.eval (init.seqEval f) ⟨0, hd⟩ ⟨_ - 1, Nat.sub_lt hd Nat.zero_lt_one⟩

/-- Canonical flattening equivalence `Fin a × Fin b ≃ Fin (a * b)` preserving first and last
elements. -/
private def prodFinEquiv (a b : ℕ) : Fin a × Fin b ≃ Fin (a * b) :=
  finProdFinEquiv

private theorem prodFinEquiv_symm_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (prodFinEquiv a b).symm ⟨0, Nat.mul_pos ha hb⟩ = (⟨0, ha⟩, ⟨0, hb⟩) := by
  apply (prodFinEquiv a b).injective
  ext
  simp [prodFinEquiv, finProdFinEquiv]

private theorem prodFinEquiv_symm_last {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (prodFinEquiv a b).symm ⟨a * b - 1, Nat.sub_lt (Nat.mul_pos ha hb) Nat.zero_lt_one⟩ =
      (⟨a - 1, Nat.sub_lt ha Nat.zero_lt_one⟩, ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩) := by
  apply (prodFinEquiv a b).injective
  ext
  simp only [Equiv.apply_symm_apply, prodFinEquiv, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
  have ha1 : a - 1 + 1 = a := Nat.sub_add_cancel ha
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  calc a * b - 1
      = (a - 1 + 1) * b - 1 := by rw [ha1]
    _ = (a - 1) * b + b - 1 := by rw [Nat.add_mul, one_mul]
    _ = (a - 1) * b + (b - 1) := by omega
    _ = b - 1 + b * (a - 1) := by rw [Nat.mul_comm, Nat.add_comm]

/-- Collapsed single linear matrix substitution of dimension `ch.prodDim` obtained by iterated
Kronecker products (`main.tex:405-406`, `main.tex:1617-1618`). -/
def collapse : {k n₀ n₁ : ℕ} → (ch : SubChain K k n₀ n₁) →
    LinearMatrixSub K (Fin ch.prodDim) (Fin n₀) (Fin n₁)
  | _, _, _, .single _ L => L
  | _, _, _, .snoc _ init last =>
      (init.collapse.comp last).reindex (prodFinEquiv init.prodDim _)

/-- **Lemma `composing-substitution-mat`** (`main.tex:398-408`, Appendix B `main.tex:1554-1622`):
for any chain of `k` linear matrix substitutions of dimensions `d_1, ..., d_k`, the collapsed
matrix substitution `C = ch.collapse` of dimension `∏ i, d_i` satisfies that `f_k = ch.seqEval f`
equals the `(0, ∏ d_i - 1)` (1-indexed `[1, ∏ d_i]`) entry of `f(C_1, ..., C_n)`. -/
theorem composing_substitution_matrices {k n₀ n₁ : ℕ} (ch : SubChain K k n₀ n₁)
    (f : FreeAlgebra K (Fin n₀)) :
    ch.seqEval f =
      ch.collapse.eval f ⟨0, ch.prodDim_pos⟩
        ⟨ch.prodDim - 1, Nat.sub_lt ch.prodDim_pos Nat.zero_lt_one⟩ := by
  induction ch with
  | single hd L => rfl
  | snoc hd init last ih =>
    rename_i d
    have hre := LinearMatrixSub.eval_reindex (prodFinEquiv init.prodDim d)
      (init.collapse.comp last) f
      ⟨0, Nat.mul_pos init.prodDim_pos hd⟩
      ⟨init.prodDim * d - 1, Nat.sub_lt (Nat.mul_pos init.prodDim_pos hd) Nat.zero_lt_one⟩
    have hcomp : (init.collapse.comp last).eval =
        FreeAlgebra.lift K (kroneckerCompose init.collapse last.toMatrix) := by
      apply FreeAlgebra.hom_ext
      funext x
      simp [LinearMatrixSub.toMatrix_comp]
    calc (SubChain.snoc hd init last).seqEval f
        = last.eval (init.seqEval f) ⟨0, hd⟩ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ := rfl
      _ = last.eval (init.collapse.eval f ⟨0, init.prodDim_pos⟩
            ⟨init.prodDim - 1, Nat.sub_lt init.prodDim_pos Nat.zero_lt_one⟩)
            ⟨0, hd⟩ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ := by rw [ih]
      _ = FreeAlgebra.lift K (kroneckerCompose init.collapse last.toMatrix) f
            (⟨0, init.prodDim_pos⟩, ⟨0, hd⟩)
            (⟨init.prodDim - 1, Nat.sub_lt init.prodDim_pos Nat.zero_lt_one⟩,
              ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩) :=
          (eval_kroneckerCompose_apply init.collapse last.toMatrix f _ _ _ _).symm
      _ = (init.collapse.comp last).eval f
            ((prodFinEquiv init.prodDim d).symm ⟨0, Nat.mul_pos init.prodDim_pos hd⟩)
            ((prodFinEquiv init.prodDim d).symm
              ⟨init.prodDim * d - 1,
                Nat.sub_lt (Nat.mul_pos init.prodDim_pos hd) Nat.zero_lt_one⟩) := by
          rw [← hcomp, prodFinEquiv_symm_zero init.prodDim_pos hd,
            prodFinEquiv_symm_last init.prodDim_pos hd]
      _ = (SubChain.snoc hd init last).collapse.eval f
            ⟨0, (SubChain.snoc hd init last).prodDim_pos⟩
            ⟨(SubChain.snoc hd init last).prodDim - 1,
              Nat.sub_lt (SubChain.snoc hd init last).prodDim_pos Nat.zero_lt_one⟩ := hre.symm

end SubChain

end Papers.arxiv_2411_06569
