module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Yury Volkov,
   "Degenerations of noncommutative Heisenberg algebras", arXiv:2406.07557,
   https://arxiv.org/abs/2406.07557, DOI: https://doi.org/10.1080/00927872.2023.2202752. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.07557/README.md.
-/

public import Papers.arxiv_2406_07557.HeisenbergAlgebra
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Variety of Noncommutative Heisenberg Algebras and Zariski Closedness

This module defines the variety `noncommHeisenbergVariety K n` of $n$-dimensional noncommutative
Heisenberg algebras over an arbitrary field $K$, proves its $\mathrm{GL}_n(K)$-invariance,
Zariski-closedness (`isZariskiClosed_noncommHeisenbergVariety`), and closure under Zariski
degenerations (`noncommHeisenbergVariety_mem_of_degeneratesTo`), from Ivan Kaygorodov and Yury
Volkov, *Degenerations of noncommutative Heisenberg algebras*, Communications in Algebra (2023)
(`arXiv:2406.07557v1`). Every theorem is proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2406.07557».noncommHeisenbergVariety`,
  `Papers.«arxiv-2406.07557».isNoncommHeisenberg_congr`,
  `Papers.«arxiv-2406.07557».isInvariant_noncommHeisenbergVariety`,
  `Papers.«arxiv-2406.07557».heisenbergStructOfMatrix_mem_noncommHeisenbergVariety`,
  `Papers.«arxiv-2406.07557».zero_mem_noncommHeisenbergVariety`,
  `Papers.«arxiv-2406.07557».isZariskiClosed_noncommHeisenbergVariety`,
  `Papers.«arxiv-2406.07557».noncommHeisenbergVariety_mem_of_degeneratesTo`: isomorphism and
  $\mathrm{GL}_n(K)$-invariance, Zariski-closedness over any field via $2 \times 2$ minors and
  degree-$2$ triple-product polynomials, and degeneration stability.

## Source correspondence

* `main.tex`, lines 149–256 (algebra varieties, noncommutative
  Heisenberg algebras, and Zariski-closedness).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open AlgebraVariety
open scoped Matrix

/-! ### Variety of Noncommutative Heisenberg Algebras and Zariski Closedness -/

section Variety

/-- The variety of $n$-dimensional noncommutative Heisenberg algebras over a field $K$. -/
def noncommHeisenbergVariety (K : Type*) [Field K] (n : ℕ) : Set (AlgStruct K n) :=
  {c | IsNoncommHeisenberg c}

lemma noncommHeisenbergVariety_def (K : Type*) [Field K] (n : ℕ) :
    noncommHeisenbergVariety K n = {c | IsNoncommHeisenberg c} := rfl

@[simp, grind =] lemma mem_noncommHeisenbergVariety_iff {K : Type*} [Field K] {n : ℕ}
    {c : AlgStruct K n} : c ∈ noncommHeisenbergVariety K n ↔ IsNoncommHeisenberg c := Iff.rfl

private lemma algSquareSubmodule_eq_span {K : Type*} [Field K] {n : ℕ} (c : AlgStruct K n) :
    algSquareSubmodule c = Submodule.span K {z : c.Alg | ∃ x y : c.Alg, x * y = z} := rfl

/-- `IsNoncommHeisenberg` is invariant under non-unital algebra isomorphisms. -/
theorem isNoncommHeisenberg_congr {K : Type*} [Field K] {n : ℕ} {c₁ c₂ : AlgStruct K n}
    (h : Isomorphic c₁ c₂) : IsNoncommHeisenberg c₁ ↔ IsNoncommHeisenberg c₂ := by
  rcases isomorphic_iff_nonempty_algEquiv.mp h with ⟨e⟩
  let eL : c₁.Alg ≃ₗ[K] c₂.Alg :=
    { toEquiv := e.toEquiv, map_add' := map_add e, map_smul' := map_smul e }
  have hmap : Submodule.map eL.toLinearMap (algSquareSubmodule c₁) = algSquareSubmodule c₂ := by
    rw [algSquareSubmodule_eq_span, algSquareSubmodule_eq_span, Submodule.map_span]
    congr 1; ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, LinearEquiv.coe_coe]
    change (∃ z, (∃ x y : c₁.Alg, x * y = z) ∧ e z = w) ↔ ∃ x y : c₂.Alg, x * y = w
    constructor
    · rintro ⟨z, ⟨x, y, rfl⟩, rfl⟩; exact ⟨e x, e y, (map_mul e x y).symm⟩
    · rintro ⟨x, y, rfl⟩; exact ⟨e.symm x * e.symm y, ⟨e.symm x, e.symm y, rfl⟩, by simp⟩
  have hfin : Module.finrank K (algSquareSubmodule c₁) =
      Module.finrank K (algSquareSubmodule c₂) := by
    rw [(eL.submoduleMap (algSquareSubmodule c₁)).finrank_eq]
    exact congrArg (fun S : Submodule K c₂.Alg ↦ Module.finrank K S) hmap
  have htri : (∀ x y z : c₁.Alg, (x * y) * z = 0 ∧ x * (y * z) = 0) ↔
      (∀ x y z : c₂.Alg, (x * y) * z = 0 ∧ x * (y * z) = 0) := by
    constructor
    · intro hc x y z
      have h0 := hc (e.symm x) (e.symm y) (e.symm z)
      exact ⟨by simpa using congrArg e h0.1, by simpa using congrArg e h0.2⟩
    · intro hc x y z
      have h0 := hc (e x) (e y) (e z)
      exact ⟨by simpa using congrArg e.symm h0.1, by simpa using congrArg e.symm h0.2⟩
  rw [isNoncommHeisenberg_iff, isNoncommHeisenberg_iff, hfin, htri]

/-- `noncommHeisenbergVariety K n` is $\mathrm{GL}_n(K)$-invariant. -/
theorem isInvariant_noncommHeisenbergVariety {K : Type*} [Field K] {n : ℕ}
    (g : GL (Fin n) K) (c : AlgStruct K n) :
    conjAction g c ∈ noncommHeisenbergVariety K n ↔ c ∈ noncommHeisenbergVariety K n := by
  rw [mem_noncommHeisenbergVariety_iff, mem_noncommHeisenbergVariety_iff]
  exact (isNoncommHeisenberg_congr ⟨g, rfl⟩).symm

/-- Every matrix Heisenberg tensor `heisenbergStructOfMatrix M` belongs to
`noncommHeisenbergVariety K (n + 1)`. -/
theorem heisenbergStructOfMatrix_mem_noncommHeisenbergVariety {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) :
    heisenbergStructOfMatrix M ∈ noncommHeisenbergVariety K (n + 1) :=
  isNoncommHeisenberg_heisenbergStructOfMatrix M

/-- The zero structure constant tensor belongs to `noncommHeisenbergVariety K n`. -/
theorem zero_mem_noncommHeisenbergVariety (K : Type*) [Field K] (n : ℕ) :
    (0 : AlgStruct K n) ∈ noncommHeisenbergVariety K n :=
  isNoncommHeisenberg_zero

private def sqMatrix {K : Type*} {n : ℕ} (c : AlgStruct K n) :
    Matrix (Fin n) (Fin n × Fin n) K :=
  Matrix.of fun k ij ↦ c (ij.1, ij.2, k)

private noncomputable def univSqMatrix (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin n) (Fin n × Fin n) (MvPolynomial (Fin n × Fin n × Fin n) K) :=
  Matrix.of fun k ij ↦ MvPolynomial.X (ij.1, ij.2, k)

private lemma univSqMatrix_map_aeval {K : Type*} [Field K] {n : ℕ} (c : AlgStruct K n) :
    (univSqMatrix K n).map (MvPolynomial.aeval c) = sqMatrix c := by
  ext k ⟨i, j⟩
  simp [univSqMatrix, sqMatrix]

private lemma algSquareSubmodule_map_eq_range_sqMatrix {K : Type*} [Field K] {n : ℕ}
    (c : AlgStruct K n) :
    Submodule.map (LinearMap.toBilinAlg c.toBilinMap).symm.toLinearMap (algSquareSubmodule c) =
      LinearMap.range (sqMatrix c).mulVecLin := by
  rw [algSquareSubmodule_eq_span, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (LinearMap.range_le_iff_comap.mpr ?_)
  · rintro _ ⟨_, ⟨x, y, rfl⟩, rfl⟩
    refine ⟨fun ij ↦ x.val ij.1 * y.val ij.2, ?_⟩
    ext k
    change ∑ ij : Fin n × Fin n, c (ij.1, ij.2, k) * (x.val ij.1 * y.val ij.2) =
      ∑ i : Fin n, ∑ j : Fin n, x.val i * y.val j * c (i, j, k)
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [← top_le_iff]
    intro v _
    have hv : v = ∑ ij : Fin n × Fin n, v ij • Pi.single ij (1 : K) := by
      ext p; simp [Finset.sum_apply, Pi.single_apply]
    change (sqMatrix c).mulVec v ∈ Submodule.span K _
    rw [hv, Matrix.mulVec_sum]
    refine Submodule.sum_mem _ fun ij _ ↦ ?_
    rw [Matrix.mulVec_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨c.basisElem ij.1 * c.basisElem ij.2, ⟨c.basisElem ij.1, c.basisElem ij.2, rfl⟩, ?_⟩
    ext k
    have hmul : (c.basisElem ij.1 * c.basisElem ij.2).val k = c (ij.1, ij.2, k) := by
      simpa [LinearMap.BilinAlg.mul_val] using c.toBilinMap_single_single ij.1 ij.2 k
    change (c.basisElem ij.1 * c.basisElem ij.2).val k =
      ((sqMatrix c).mulVec (Pi.single ij 1)) k
    rw [hmul, Matrix.mulVec, dotProduct]
    simp [sqMatrix, Pi.single_apply]

private lemma finrank_algSquareSubmodule_le_one_iff {K : Type*} [Field K] {n : ℕ}
    (c : AlgStruct K n) :
    Module.finrank K (algSquareSubmodule c) ≤ 1 ↔
      ∀ (r : Fin 2 ↪ Fin n) (col : Fin 2 ↪ Fin n × Fin n),
        ((sqMatrix c).submatrix r col).det = 0 := by
  have hfin : Module.finrank K (algSquareSubmodule c) = (sqMatrix c).rank := by
    rw [((LinearMap.toBilinAlg c.toBilinMap).symm.submoduleMap
      (algSquareSubmodule c)).finrank_eq]
    exact (congrArg (fun S : Submodule K (Fin n → K) ↦ Module.finrank K S)
      (algSquareSubmodule_map_eq_range_sqMatrix c))
  rw [hfin, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]

private lemma triple_mul_eq_zero_iff {K : Type*} [Field K] {n : ℕ} (c : AlgStruct K n) :
    (∀ x y z : c.Alg, (x * y) * z = 0 ∧ x * (y * z) = 0) ↔
      ∀ i j r t : Fin n,
        (∑ k : Fin n, c (i, j, k) * c (k, r, t)) = 0 ∧
        (∑ k : Fin n, c (j, r, k) * c (i, k, t)) = 0 := by
  constructor
  · intro hc i j r t
    have h := hc (c.basisElem i) (c.basisElem j) (c.basisElem r)
    have hl := congrArg (fun z : c.Alg ↦ z.val t) h.1
    have hr := congrArg (fun z : c.Alg ↦ z.val t) h.2
    have hij (a b q : Fin n) : (c.basisElem a * c.basisElem b).val q = c (a, b, q) := by
      simpa [LinearMap.BilinAlg.mul_val] using c.toBilinMap_single_single a b q
    change ∑ p : Fin n, ∑ q : Fin n,
        (c.basisElem i * c.basisElem j).val p * (c.basisElem r).val q * c (p, q, t) = 0 at hl
    change ∑ p : Fin n, ∑ q : Fin n,
        (c.basisElem i).val p * (c.basisElem j * c.basisElem r).val q * c (p, q, t) = 0 at hr
    rw [Finset.sum_comm] at hr
    simp only [hij, AlgStruct.basisElem_val, Pi.single_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hl hr
    exact ⟨hl, hr⟩
  · intro hc x y z
    have hL (t : Fin n) : ((x * y) * z).val t = 0 := by
      change ∑ k : Fin n, ∑ r : Fin n,
          (∑ i : Fin n, ∑ j : Fin n, x.val i * y.val j * c (i, j, k)) * z.val r * c (k, r, t) = 0
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : ∑ k : Fin n, x.val i * y.val j * z.val r * (c (i, j, k) * c (k, r, t)) = 0 := by
        rw [← Finset.mul_sum, (hc i j r t).1, mul_zero]
      rw [← h0]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hR (t : Fin n) : (x * (y * z)).val t = 0 := by
      change ∑ i : Fin n, ∑ k : Fin n,
          x.val i * (∑ j : Fin n, ∑ r : Fin n, y.val j * z.val r * c (j, r, k)) * c (i, k, t) = 0
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have h0 : ∑ k : Fin n, x.val i * y.val j * z.val r * (c (j, r, k) * c (i, k, t)) = 0 := by
        rw [← Finset.mul_sum, (hc i j r t).2, mul_zero]
      rw [← h0]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    exact ⟨LinearMap.BilinAlg.ext (funext hL), LinearMap.BilinAlg.ext (funext hR)⟩

/-- Over any field $K$ and dimension $n$, `noncommHeisenbergVariety K n` is Zariski-closed in
`AlgStruct K n`. -/
theorem isZariskiClosed_noncommHeisenbergVariety (K : Type*) [Field K] (n : ℕ) :
    IsZariskiClosed (noncommHeisenbergVariety K n) := by
  let eqs : Set (MvPolynomial (Fin n × Fin n × Fin n) K) :=
    {q | ∃ (r : Fin 2 ↪ Fin n) (col : Fin 2 ↪ Fin n × Fin n),
      q = ((univSqMatrix K n).submatrix r col).det} ∪
    {q | ∃ i j r t : Fin n,
      q = ∑ k : Fin n, MvPolynomial.X (i, j, k) * MvPolynomial.X (k, r, t)} ∪
    {q | ∃ i j r t : Fin n,
      q = ∑ k : Fin n, MvPolynomial.X (j, r, k) * MvPolynomial.X (i, k, t)}
  refine isZariskiClosed_iff_exists_ideal.mpr ⟨Ideal.span eqs, ?_⟩
  rw [MvPolynomial.zeroLocus_span]
  ext c
  rw [mem_noncommHeisenbergVariety_iff, Set.mem_ofPred_eq, isNoncommHeisenberg_iff,
    finrank_algSquareSubmodule_le_one_iff, triple_mul_eq_zero_iff]
  have hdet (r : Fin 2 ↪ Fin n) (col : Fin 2 ↪ Fin n × Fin n) :
      MvPolynomial.aeval c ((univSqMatrix K n).submatrix r col).det =
        ((sqMatrix c).submatrix r col).det := by
    rw [AlgHom.map_det (MvPolynomial.aeval c), AlgHom.mapMatrix_apply,
      ← Matrix.submatrix_map, univSqMatrix_map_aeval]
  constructor
  · intro h
    refine ⟨fun r col ↦ ?_, fun i j r t ↦ ⟨?_, ?_⟩⟩
    · rw [← hdet r col]; exact h _ (Or.inl (Or.inl ⟨r, col, rfl⟩))
    · simpa [map_sum, map_mul] using h _ (Or.inl (Or.inr ⟨i, j, r, t, rfl⟩))
    · simpa [map_sum, map_mul] using h _ (Or.inr ⟨i, j, r, t, rfl⟩)
  · rintro ⟨h1, h2⟩ q hq
    rcases hq with (⟨r, col, rfl⟩ | ⟨i, j, r, t, rfl⟩) | ⟨i, j, r, t, rfl⟩
    · rw [hdet r col]; exact h1 r col
    · simpa [map_sum, map_mul] using (h2 i j r t).1
    · simpa [map_sum, map_mul] using (h2 i j r t).2

/-- `noncommHeisenbergVariety K n` is closed under Zariski degenerations. -/
theorem noncommHeisenbergVariety_mem_of_degeneratesTo {K : Type*} [Field K] {n : ℕ}
    {c₁ c₂ : AlgStruct K n} (h₁ : c₁ ∈ noncommHeisenbergVariety K n) (hdeg : DegeneratesTo c₁ c₂) :
    c₂ ∈ noncommHeisenbergVariety K n :=
  hdeg.mem_of_isZariskiClosed (isZariskiClosed_noncommHeisenbergVariety K n)
    (fun g c hc ↦ (isInvariant_noncommHeisenbergVariety g c).mpr hc) h₁

end Variety

end Papers.arxiv_2406_07557
