module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Yury Volkov,
   "Degenerations of noncommutative Heisenberg algebras", arXiv:2406.07557,
   https://arxiv.org/abs/2406.07557, DOI: https://doi.org/10.1080/00927872.2023.2202752. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_07557/README.md.
-/

public import Papers.arxiv_2406_07557.HeisenbergAlgebra
public import TauCeti.Algebra.Lie.Derivation.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Derivation and Twisted-Center Dimension Formulas for Matrix Heisenberg Algebras

This module establishes exact linear-algebraic formulas for the dimensions of the derivation
Lie algebra $\mathfrak{Der}(\mathfrak{H}(M))$ and the $\xi$-twisted center
$Z_\xi(\mathfrak{H}(M))$ of an $(n + 1)$-dimensional noncommutative Heisenberg algebra
$\mathfrak{H}(M)$ with $M \ne 0$, from Ivan Kaygorodov and Yury Volkov, *Degenerations of
noncommutative Heisenberg algebras*, Communications in Algebra (2023) (`arXiv:2406.07557v1`).

## Main declarations

* `Papers.arxiv_2406_07557.matrixDerivMap`: the $K$-linear operator
  $(A, \alpha) \mapsto A^T M + M A - \alpha M$ on $M_n(K) \times K$.
* `Papers.arxiv_2406_07557.finrank_derivationLieAlgebra_heisenbergStructOfMatrix`: for $M \ne 0$,
  $\dim_K \mathfrak{Der}(\mathfrak{H}(M)) = n + \dim_K \ker(\mathrm{matrixDerivMap}\,M)$.
* `Papers.arxiv_2406_07557.finrank_twistedCenter_heisenbergStructOfMatrix`: for $M \ne 0$,
  $\dim_K Z_\xi(\mathfrak{H}(M)) = (n + 1) - \mathrm{rank}(M^T - \xi M)$.

## Source correspondence

* `main.tex`, lines 398–480 (derivation dimensions in Theorem 3)
  and lines 234–237, 944–969 ($\xi$-twisted center obstructions in Theorem 4).
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open AlgebraVariety
open scoped Matrix

/-! ### Derivation Lie Algebra Dimension of $\mathfrak{H}(M)$ -/

section DerivationFormula

/-- The $K$-linear matrix-derivation operator $(A, \alpha) \mapsto A^T M + M A - \alpha M$ on
$M_n(K) \times K$. -/
def matrixDerivMap {K : Type*} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    (Matrix (Fin n) (Fin n) K × K) →ₗ[K] Matrix (Fin n) (Fin n) K where
  toFun p := p.1ᵀ * M + M * p.1 - p.2 • M
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.transpose_add, add_mul, mul_add, add_smul]
    abel
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_add]

@[simp, grind =] lemma matrixDerivMap_apply {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (p : Matrix (Fin n) (Fin n) K × K) :
    matrixDerivMap M p = p.1ᵀ * M + M * p.1 - p.2 • M := rfl

private noncomputable def buildHeisenbergDeriv {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (u : Fin n → K) (p : LinearMap.ker (matrixDerivMap M)) :
    TauCeti.derivationLieAlgebra K (heisenbergStructOfMatrix M).Alg :=
  ⟨{ toFun := fun x ↦ LinearMap.toBilinAlg (heisenbergStructOfMatrix M).toBilinMap
       (Fin.lastCases ((∑ j, u j * x.val j.castSucc) + p.1.2 * x.val (Fin.last n))
         (fun i ↦ ∑ j, p.1.1 i j * x.val j.castSucc))
     map_add' := fun x y ↦ by
       ext a; refine Fin.lastCases ?_ (fun i ↦ ?_) a <;>
         simp [LinearMap.BilinAlg.add_val, mul_add, Finset.sum_add_distrib]; ring
     map_smul' := fun r x ↦ by
       ext a; refine Fin.lastCases ?_ (fun i ↦ ?_) a
       · simp only [LinearMap.BilinAlg.smul_val, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
           LinearMap.toBilinAlg_val, Fin.lastCases_last]
         rw [mul_add, Finset.mul_sum]
         congr 1
         · refine Finset.sum_congr rfl fun j _ ↦ by ring
         · ring
       · simp only [LinearMap.BilinAlg.smul_val, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
           LinearMap.toBilinAlg_val, Fin.lastCases_castSucc, Finset.mul_sum]
         refine Finset.sum_congr rfl fun j _ ↦ by ring },
   TauCeti.mem_derivationLieAlgebra.mpr fun x y ↦ by
     have hker : p.1.1ᵀ * M + M * p.1.1 = p.1.2 • M := sub_eq_zero.mp p.2
     ext a
     refine Fin.lastCases ?_ (fun i ↦ ?_) a
     · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.BilinAlg.add_val, Pi.add_apply,
         heisenbergStructOfMatrix_mul_val, ↓reduceIte, LinearMap.toBilinAlg_val,
         Fin.lastCases_last, Fin.lastCases_castSucc, Fin.castSucc_ne_last, mul_zero,
         Finset.sum_const_zero, zero_add]
       have hlhs : p.1.2 * (∑ i : Fin n, ∑ j : Fin n, x.val i.castSucc * y.val j.castSucc * M i j) =
           ∑ i : Fin n, ∑ j : Fin n, x.val i.castSucc * y.val j.castSucc * (p.1.2 • M) i j := by
         simp only [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
         refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
       rw [hlhs, ← hker]
       simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, mul_add,
         Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
       congr 1
       · conv_lhs => rw [Finset.sum_comm]
         conv_rhs => rw [Finset.sum_comm]
         refine Finset.sum_congr rfl fun j _ ↦ ?_
         rw [Finset.sum_comm]
         refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
       · refine Finset.sum_congr rfl fun i _ ↦ ?_
         rw [Finset.sum_comm]
         refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
     · simp [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.BilinAlg.add_val, Pi.add_apply,
         heisenbergStructOfMatrix_mul_val, Fin.castSucc_ne_last]⟩

/-- For any nonzero $n \times n$ matrix $M$, the derivation Lie algebra of the $(n + 1)$-dimensional
noncommutative Heisenberg algebra $\mathfrak{H}(M)$ has dimension
$n + \dim_K \ker((A, \alpha) \mapsto A^T M + M A - \alpha M)$. -/
theorem finrank_derivationLieAlgebra_heisenbergStructOfMatrix {K : Type*} [Field K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} (hM : M ≠ 0) :
    Module.finrank K (TauCeti.derivationLieAlgebra K (heisenbergStructOfMatrix M).Alg) =
      n + Module.finrank K (LinearMap.ker (matrixDerivMap M)) := by
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hM (Matrix.ext hall)
  let c := heisenbergStructOfMatrix M
  have hv_zero : ∀ D : TauCeti.derivationLieAlgebra K c.Alg, ∀ p : Fin n,
      (D.1 (c.basisElem (Fin.last n))).val p.castSucc = 0 := by
    intro D p
    have hleib := TauCeti.mem_derivationLieAlgebra.mp D.2
      (c.basisElem i₀.castSucc) (c.basisElem j₀.castSucc)
    have hmul : c.basisElem i₀.castSucc * c.basisElem j₀.castSucc =
        M i₀ j₀ • c.basisElem (Fin.last n) := by
      ext a
      dsimp only [c]
      rw [heisenbergStructOfMatrix_mul_val, LinearMap.BilinAlg.smul_val, AlgStruct.basisElem_val,
        AlgStruct.basisElem_val, AlgStruct.basisElem_val]
      split_ifs with ha
      · subst ha
        rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _)]
        · rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _)]
          · simp
          · intro j _ hj; simp [hj]
        · intro i _ hi; simp [hi]
      · simp [Ne.symm ha]
    rw [hmul, map_smul] at hleib
    have hp := congrArg (fun z : c.Alg ↦ z.val p.castSucc) hleib
    dsimp only [c] at hp
    simp only [LinearMap.BilinAlg.smul_val, LinearMap.BilinAlg.add_val, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, heisenbergStructOfMatrix_mul_val,
      (Fin.castSucc_ne_last p), ↓reduceIte, add_zero] at hp
    exact (mul_eq_zero.mp hp).resolve_left hij₀
  have hker_mem : ∀ D : TauCeti.derivationLieAlgebra K c.Alg,
      (Matrix.of fun i j : Fin n ↦ (D.1 (c.basisElem j.castSucc)).val i.castSucc,
       (D.1 (c.basisElem (Fin.last n))).val (Fin.last n)) ∈ LinearMap.ker (matrixDerivMap M) := by
    intro D
    rw [LinearMap.mem_ker, matrixDerivMap_apply, sub_eq_zero]
    ext i j
    have hleib := TauCeti.mem_derivationLieAlgebra.mp D.2
      (c.basisElem i.castSucc) (c.basisElem j.castSucc)
    have hmul : c.basisElem i.castSucc * c.basisElem j.castSucc =
        M i j • c.basisElem (Fin.last n) := by
      ext a
      dsimp only [c]
      rw [heisenbergStructOfMatrix_mul_val, LinearMap.BilinAlg.smul_val, AlgStruct.basisElem_val,
        AlgStruct.basisElem_val, AlgStruct.basisElem_val]
      split_ifs with ha
      · subst ha
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
        · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
          · simp
          · intro b _ hb; simp [hb]
        · intro a' _ ha'; simp [ha']
      · simp [Ne.symm ha]
    rw [hmul, map_smul] at hleib
    have hlast := congrArg (fun z : c.Alg ↦ z.val (Fin.last n)) hleib
    dsimp only [c] at hlast
    simp only [LinearMap.BilinAlg.smul_val, LinearMap.BilinAlg.add_val, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, heisenbergStructOfMatrix_mul_val, ↓reduceIte,
      AlgStruct.basisElem_val, Pi.single_apply, Fin.castSucc_inj, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hlast
    rw [Finset.sum_comm] at hlast
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hlast
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    calc
      ∑ r : Fin n, (D.1 (c.basisElem i.castSucc)).val r.castSucc * M r j +
          ∑ r : Fin n, M i r * (D.1 (c.basisElem j.castSucc)).val r.castSucc
          = ∑ r : Fin n, (D.1 (c.basisElem i.castSucc)).val r.castSucc * M r j +
              ∑ r : Fin n, (D.1 (c.basisElem j.castSucc)).val r.castSucc * M i r := by
            congr 1; refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      _ = M i j * (D.1 (c.basisElem (Fin.last n))).val (Fin.last n) := hlast.symm
      _ = (D.1 (c.basisElem (Fin.last n))).val (Fin.last n) * M i j := mul_comm _ _
  let e : TauCeti.derivationLieAlgebra K c.Alg ≃ₗ[K]
      (Fin n → K) × LinearMap.ker (matrixDerivMap M) :=
    { toFun := fun D ↦
        (fun j ↦ (D.1 (c.basisElem j.castSucc)).val (Fin.last n),
         ⟨(Matrix.of fun i j ↦ (D.1 (c.basisElem j.castSucc)).val i.castSucc,
           (D.1 (c.basisElem (Fin.last n))).val (Fin.last n)), hker_mem D⟩)
      invFun := fun q ↦ buildHeisenbergDeriv M q.1 q.2
      left_inv := fun D ↦ by
        apply Subtype.ext; apply LinearMap.ext; intro x
        have hx : x = ∑ a : Fin (n + 1), x.val a • c.basisElem a := by
          ext b
          have hsum : (∑ a : Fin (n + 1), x.val a • c.basisElem a).val =
              ∑ a : Fin (n + 1), x.val a • (c.basisElem a).val :=
            map_sum (LinearMap.ofBilinAlg c.toBilinMap)
              (fun a ↦ x.val a • c.basisElem a) Finset.univ
          rw [hsum]; simp [Pi.single_apply]
        conv_lhs => rw [hx]; simp only [map_sum, map_smul]
        conv_rhs => rw [hx]; simp only [map_sum, map_smul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1; ext b
        refine Fin.lastCases ?_ (fun i ↦ ?_) a
        · refine Fin.lastCases ?_ (fun j ↦ ?_) b
          · simp [buildHeisenbergDeriv, AlgStruct.basisElem_val]
          · simp [buildHeisenbergDeriv, AlgStruct.basisElem_val, hv_zero D j]
        · refine Fin.lastCases ?_ (fun j ↦ ?_) b
          · simp [buildHeisenbergDeriv, AlgStruct.basisElem_val, Pi.single_apply, Fin.castSucc_inj]
          · simp [buildHeisenbergDeriv, AlgStruct.basisElem_val, Pi.single_apply, Fin.castSucc_inj]
      right_inv := fun q ↦ by
        rcases q with ⟨u, ⟨⟨A, α⟩, hker⟩⟩
        ext
        · simp [buildHeisenbergDeriv, AlgStruct.basisElem_val, Pi.single_apply]
        · simp [buildHeisenbergDeriv, AlgStruct.basisElem_val, Pi.single_apply]
        · simp [buildHeisenbergDeriv, AlgStruct.basisElem_val]
      map_add' := fun D₁ D₂ ↦ by ext <;> simp
      map_smul' := fun r D ↦ by ext <;> simp }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]

end DerivationFormula

/-! ### Twisted Center Dimension of $\mathfrak{H}(M)$ -/

section TwistedCenterFormula

/-- For any nonzero $n \times n$ matrix $M$ and scalar $\xi \in K$, the $\xi$-twisted center of
$\mathfrak{H}(M)$ has dimension $(n + 1) - \mathrm{rank}(M^T - \xi M)$. -/
theorem finrank_twistedCenter_heisenbergStructOfMatrix {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (ξ : K) :
    Module.finrank K (twistedCenter K ξ (heisenbergStructOfMatrix M).Alg) =
      (n + 1) - (Mᵀ - ξ • M).rank := by
  let c := heisenbergStructOfMatrix M
  set L : Matrix (Fin n) (Fin n) K := Mᵀ - ξ • M
  have hmem_iff (x : c.Alg) :
      x ∈ twistedCenter K ξ c.Alg ↔ L.mulVec (fun i : Fin n ↦ x.val i.castSucc) = 0 := by
    rw [mem_twistedCenter_iff]
    constructor
    · intro h
      ext j
      have hj := congrArg (fun z : c.Alg ↦ z.val (Fin.last n)) (h (c.basisElem j.castSucc))
      dsimp only [c] at hj
      simp only [LinearMap.BilinAlg.smul_val, Pi.smul_apply, smul_eq_mul,
        heisenbergStructOfMatrix_mul_val, ↓reduceIte, AlgStruct.basisElem_val,
        Pi.single_apply, Fin.castSucc_inj, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
      rw [Finset.sum_comm] at hj
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, L,
        Matrix.sub_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, sub_mul]
      rw [Finset.sum_sub_distrib]
      have h1 : (∑ i : Fin n, M i j * x.val i.castSucc) =
          ∑ i : Fin n, x.val i.castSucc * M i j :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have h2 : (∑ i : Fin n, ξ * M j i * x.val i.castSucc) =
          ξ * ∑ i : Fin n, x.val i.castSucc * M j i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, h2, hj, sub_self]
    · intro hker y
      ext a
      refine Fin.lastCases ?_ (fun i ↦ ?_) a
      · dsimp only [c]
        simp only [LinearMap.BilinAlg.smul_val, Pi.smul_apply, smul_eq_mul,
          heisenbergStructOfMatrix_mul_val, ↓reduceIte]
        have hsum : ∑ j : Fin n, y.val j.castSucc *
            (L.mulVec (fun i : Fin n ↦ x.val i.castSucc)) j = 0 := by
          rw [hker]; simp
        simp only [Matrix.mulVec, dotProduct, L, Matrix.sub_apply, Matrix.transpose_apply,
          Matrix.smul_apply, smul_eq_mul, sub_mul, mul_sub, Finset.sum_sub_distrib] at hsum
        have hrewrite1 : (∑ j : Fin n, y.val j.castSucc * ∑ i : Fin n, M i j * x.val i.castSucc) =
            ∑ i : Fin n, ∑ j : Fin n, x.val i.castSucc * y.val j.castSucc * M i j := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        have hrewrite2 :
            (∑ j : Fin n, y.val j.castSucc * ∑ i : Fin n, ξ * M j i * x.val i.castSucc) =
            ξ * ∑ i : Fin n, ∑ j : Fin n, y.val i.castSucc * x.val j.castSucc * M i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hrewrite1, hrewrite2] at hsum
        exact sub_eq_zero.mp hsum
      · dsimp only [c]
        simp [heisenbergStructOfMatrix_mul_val, Fin.castSucc_ne_last i]
  let e : twistedCenter K ξ c.Alg ≃ₗ[K] LinearMap.ker L.mulVecLin × K :=
    { toFun := fun x ↦
        (⟨fun i : Fin n ↦ x.1.val i.castSucc, (hmem_iff x.1).mp x.2⟩,
         x.1.val (Fin.last n))
      invFun := fun p ↦
        ⟨LinearMap.toBilinAlg c.toBilinMap (Fin.lastCases p.2 (fun i ↦ p.1.1 i)),
         (hmem_iff _).mpr (by
           ext i
           simp only [LinearMap.toBilinAlg_val, Fin.lastCases_castSucc]
           exact congrFun (LinearMap.mem_ker.mp p.1.2) i)⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; ext a
        refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> simp
      right_inv := fun p ↦ by
        rcases p with ⟨⟨v, hv⟩, s⟩
        ext i <;> simp
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun r x ↦ by ext <;> simp }
  have hrk : L.rank + Module.finrank K (LinearMap.ker L.mulVecLin) = n := by
    have hrr : L.rank = Module.finrank K (LinearMap.range L.mulVecLin) := rfl
    rw [hrr]
    simpa [Module.finrank_pi, Fintype.card_fin] using
      LinearMap.finrank_range_add_finrank_ker L.mulVecLin
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]
  omega

end TwistedCenterFormula

end Papers.arxiv_2406_07557
