module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili, "The criteria for the
   uniqueness of a weight homomorphism of a baric algebra", arXiv:2412.04612,
   https://arxiv.org/abs/2412.04612v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.BaricAlgebra
public import PaperLib.LinearAlgebra.Matrix.StochasticGroup
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2412_04612.EtheringtonCriteria
public import Papers.arxiv_2412_04612.TransitionMatrices

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Pullback Square, Left-Coset Quotient, and Final Uniqueness Criteria

This module formalizes Section 4 of Dali Zangurashvili, *"The criteria for the uniqueness of a
weight homomorphism of a baric algebra"* (`arXiv:2412.04612`), including the pullback square
relating semi-natural bases to Etherington's solutions, the left-coset quotient bijection
`S / ~ ≃ W`, and the coset/image characterizations of unique weight homomorphisms (with the
sharp `IsBaric` repair for Corollary 4.8 and an explicit non-baric counterexample).

## Main declarations

* `Papers.arxiv_2412_04612.NonzeroTuple`,
  `Papers.arxiv_2412_04612.rowSumMap`,
  `Papers.arxiv_2412_04612.rowSumMap_not_mul`,
  `Papers.arxiv_2412_04612.lemma_4_1`: the row-sum map `F : GL_n(K) → K^n \ {0}` and its
  surjectivity.
* `Papers.arxiv_2412_04612.SemiNaturalBasis`,
  `Papers.arxiv_2412_04612.semiNaturalTransitionMap`,
  `Papers.arxiv_2412_04612.inducedEtheringtonMap`,
  `Papers.arxiv_2412_04612.lemma_4_2_commutes`,
  `Papers.arxiv_2412_04612.lemma_4_2_unique`,
  `Papers.arxiv_2412_04612.lemma_4_2_isPullback`,
  `Papers.arxiv_2412_04612.corollary43`: pullback square and fiber bijection.
* `Papers.arxiv_2412_04612.semiNaturalWeightMap`,
  `Papers.arxiv_2412_04612.lemma_4_4`,
  `Papers.arxiv_2412_04612.lemma_4_5`,
  `Papers.arxiv_2412_04612.lemma_4_6`: the weight-assignment map `G : S → W` and its fibers.
* `Papers.arxiv_2412_04612.semiNaturalCosetSetoid`,
  `Papers.arxiv_2412_04612.proposition47`: bijection between left-coset classes of
  semi-natural bases and weight homomorphisms.
* `Papers.arxiv_2412_04612.corollary_4_8_equiv_iii_iv`,
  `Papers.arxiv_2412_04612.corollary_4_8_imp_ii_of_i`,
  `Papers.arxiv_2412_04612.corollary_4_8_baric_equiv_i_ii`,
  `Papers.arxiv_2412_04612.corollary_4_8_semiNatural_tfae`,
  `Papers.arxiv_2412_04612.corollary_4_8_unrepaired_counterexample`: Corollary 4.8 and its
  non-baric counterexample.

## Source correspondence

* `main.tex` (`arXiv:2412.04612`), Section 4:
  - Row-sum map `F` and non-multiplicativity (lines 332–338) -> `NonzeroTuple`, `rowSumMap`,
    `rowSumMap_not_mul`
  - Lemma 4.1 (lines 341–343) -> `lemma_4_1`
  - Lemma 4.2 (lines 352–360) -> `SemiNaturalBasis`, `semiNaturalTransitionMap`,
    `inducedEtheringtonMap`, `lemma_4_2_commutes`, `lemma_4_2_unique`, `lemma_4_2_isPullback`
  - Corollary 4.3 (lines 362–364) -> `corollary43`
  - Lemma 4.4 (lines 369–384) -> `semiNaturalWeightMap`, `lemma_4_4`
  - Lemma 4.5 (lines 388–394) -> `lemma_4_5`
  - Lemma 4.6 (lines 396–402) -> `lemma_4_6`
  - Proposition 4.7 (lines 405–411) -> `semiNaturalCosetSetoid`, `proposition47`
  - Corollary 4.8 (lines 414–432) -> `corollary_4_8_equiv_iii_iv`, `corollary_4_8_imp_ii_of_iii`,
    `corollary_4_8_imp_i_of_iii`, `corollary_4_8_imp_ii_of_i`,
    `corollary_4_8_baric_equiv_i_ii`, `corollary_4_8_semiNatural_tfae`,
    `corollary_4_8_unrepaired_counterexample`

## Formalization Notes

* `main.tex`, Corollary 4.8 (lines 414–432): asserts `(i) ⇔ (ii)`
  for an arbitrary basis `f` of an algebra `A` without assuming `A` is baric. When `A` is not
  baric (`W = ∅`, `S = ∅`), `(ii)` holds vacuously while `(i)` fails; see
  `ZeroMulOneDimAlgebra` and `corollary_4_8_unrepaired_counterexample`, and
  `corollary_4_8_baric_equiv_i_ii` for the sharp repair assuming `NonAssocRing.IsBaric K A`.
-/

public section

namespace Papers.arxiv_2412_04612

open scoped Matrix

section RowSumMap

/-- The subtype `K^ι \ {0}` of nonzero `ι`-tuples over `K`. -/
@[expose] def NonzeroTuple (ι K : Type*) [Zero K] : Type _ :=
  {α : ι → K // α ≠ 0}

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The row-sum map `F : GL_ι(K) → K^ι \ {0}` sending `M` to `M.val *ᵥ 1`. -/
@[expose] def rowSumMap [Nonempty ι] (M : Matrix.GeneralLinearGroup ι K) : NonzeroTuple ι K :=
  ⟨M.val *ᵥ 1,
    (lemma_3_2 (M.val *ᵥ 1)).mp ⟨M, fun i => by simp [Matrix.mulVec, dotProduct]⟩⟩

@[simp]
lemma rowSumMap_val [Nonempty ι] (M : Matrix.GeneralLinearGroup ι K) :
    (rowSumMap M).1 = M.val *ᵥ 1 :=
  rfl

/-- For `2 ≤ n` and any field `K`, the row-sum map `M ↦ M.val *ᵥ 1` on `GL_n(K)` does not
preserve matrix multiplication under componentwise multiplication on `Fin n → K` (taking
`A = B = 1 + E_{1,0}` gives `(A * B) *ᵥ 1` with entry `3` at index `1`, whereas
`((A *ᵥ 1) * (B *ᵥ 1))` has entry `4` at index `1`). -/
theorem rowSumMap_not_mul {n : ℕ} (hn : 2 ≤ n) :
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    ∃ A B : Matrix.GeneralLinearGroup (Fin n) K,
      (rowSumMap (A * B)).1 ≠ (rowSumMap A).1 * (rowSumMap B).1 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by
    intro h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let E : Matrix (Fin n) (Fin n) K := Matrix.single i₁ i₀ 1
  have hEE : E * E = 0 := by
    ext i j
    simp only [Matrix.mul_apply, E, Matrix.single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : i₁ = i ∧ i₀ = k
    · by_cases h2 : i₁ = k ∧ i₀ = j
      · exact absurd (h1.2.trans h2.1.symm) h01
      · simp [h2]
    · simp [h1]
  have hmul1 : (1 + E) * (1 - E) = 1 := by
    rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, hEE]
    simp
  have hmul2 : (1 - E) * (1 + E) = 1 := by
    rw [sub_mul, mul_add, mul_add, one_mul, mul_one, hEE]
    simp
  let A : Matrix.GeneralLinearGroup (Fin n) K :=
    { val := 1 + E, inv := 1 - E, val_inv := hmul1, inv_val := hmul2 }
  refine ⟨A, A, fun heq => ?_⟩
  have h1 := congrFun heq i₁
  have hE_row : (E *ᵥ (1 : Fin n → K)) i₁ = 1 := by
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, E, Matrix.single_apply]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  have hA_val : A.val = 1 + E := rfl
  have hA_row : ((1 + E) *ᵥ (1 : Fin n → K)) i₁ = 2 := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.one_apply, hE_row]
    norm_num
  have hAA_val : (A * A).val = 1 + E + E := by
    change (1 + E) * (1 + E) = 1 + E + E
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, hEE]
    simp
  have hAA_row : ((1 + E + E) *ᵥ (1 : Fin n → K)) i₁ = 3 := by
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.add_apply,
      Pi.one_apply, hE_row]
    norm_num
  simp only [rowSumMap_val, Pi.mul_apply, hAA_val, hAA_row, hA_val, hA_row] at h1
  have hcontra : (1 : K) = 0 := by linear_combination -h1
  exact one_ne_zero hcontra

/-- **Lemma 4.1**: For any nonempty finite index type `ι`, the row-sum map
`rowSumMap : GL_ι(K) → K^ι \ {0}` is surjective. -/
lemma lemma_4_1 [Nonempty ι] : Function.Surjective (rowSumMap (ι := ι) (K := K)) := by
  intro ⟨α, hα⟩
  obtain ⟨M, hM⟩ := (lemma_3_2 α).mpr hα
  refine ⟨M, Subtype.ext ?_⟩
  ext i
  simpa [rowSumMap, Matrix.mulVec, dotProduct] using hM i

end RowSumMap

section PullbackAndQuotient

/-- The set `S` of semi-natural bases of `A` indexed by `ι`. -/
@[expose] def SemiNaturalBasis (ι K A : Type*) [Fintype ι] [Field K]
    [NonUnitalNonAssocRing A] [Module K A] : Type _ :=
  {e : Module.Basis ι K A // e.IsSemiNatural}

variable {ι K A : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]

/-- The map `M : S → GL_ι(K)` sending a semi-natural basis `e` to the transition matrix from `e`
to a fixed basis `f`. -/
@[expose] noncomputable def semiNaturalTransitionMap (f : Module.Basis ι K A)
    (e : SemiNaturalBasis ι K A) : Matrix.GeneralLinearGroup ι K :=
  transitionMatrix e.1 f

omit [SMulCommClass K A A] [IsScalarTower K A A] in
lemma semiNaturalTransitionMap_injective (f : Module.Basis ι K A) :
    Function.Injective (semiNaturalTransitionMap f) := by
  intro e₁ e₂ heq
  apply Subtype.ext
  have h1 := basisOfTransitionMatrix_transitionMatrix e₁.1 f
  have h2 := basisOfTransitionMatrix_transitionMatrix e₂.1 f
  rw [← h1, ← h2]
  exact congrArg (basisOfTransitionMatrix f) heq

/-- The induced map `F' : S → Eth(f)` sending a semi-natural basis `e` to the row-sum tuple of
its transition matrix to `f`. -/
@[expose] noncomputable def inducedEtheringtonMap [Nonempty ι] (f : Module.Basis ι K A)
    (e : SemiNaturalBasis ι K A) : f.etheringtonSolutions :=
  ⟨(rowSumMap (semiNaturalTransitionMap f e)).1,
    Module.Basis.mem_etheringtonSolutions.mpr
      ⟨(rowSumMap (semiNaturalTransitionMap f e)).2,
        (proposition_3_1 e.1 f).mp e.2⟩⟩

/-- **Lemma 4.2 (Commutativity)**: The square formed by `semiNaturalTransitionMap f`, `rowSumMap`,
`inducedEtheringtonMap f`, and the inclusion `Eth(f) ↪ K^ι \ {0}` commutes. -/
lemma lemma_4_2_commutes [Nonempty ι] (f : Module.Basis ι K A) (e : SemiNaturalBasis ι K A) :
    (⟨(inducedEtheringtonMap f e).1,
        (Module.Basis.mem_etheringtonSolutions.mp (inducedEtheringtonMap f e).2).1⟩ :
      NonzeroTuple ι K) =
      rowSumMap (semiNaturalTransitionMap f e) :=
  rfl

/-- **Lemma 4.2 (Uniqueness of `F'`)**: `inducedEtheringtonMap f` is the unique map
`S → Eth(f)` making the square commute. -/
lemma lemma_4_2_unique [Nonempty ι] (f : Module.Basis ι K A)
    (F' : SemiNaturalBasis ι K A → f.etheringtonSolutions)
    (hcomm : ∀ e : SemiNaturalBasis ι K A,
      (⟨(F' e).1, (Module.Basis.mem_etheringtonSolutions.mp (F' e).2).1⟩ : NonzeroTuple ι K) =
        rowSumMap (semiNaturalTransitionMap f e)) :
    F' = inducedEtheringtonMap f := by
  funext e
  apply Subtype.ext
  dsimp [inducedEtheringtonMap]
  exact congrArg Subtype.val (hcomm e)

/-- **Lemma 4.2 (Universal pullback property)**: For any type `X` and maps
`g : X → GL_ι(K)` and `h : X → Eth(f)` satisfying `rowSumMap (g x) = ⟨(h x).1, ...⟩`,
there exists a unique map `u : X → SemiNaturalBasis ι K A` mediating the pullback square. -/
theorem lemma_4_2_isPullback [Nonempty ι] (f : Module.Basis ι K A) {X : Type*}
    (g : X → Matrix.GeneralLinearGroup ι K) (h : X → f.etheringtonSolutions)
    (hcomm : ∀ x : X,
      rowSumMap (g x) =
        ⟨(h x).1, (Module.Basis.mem_etheringtonSolutions.mp (h x).2).1⟩) :
    ∃! u : X → SemiNaturalBasis ι K A,
      (∀ x : X, semiNaturalTransitionMap f (u x) = g x) ∧
        (∀ x : X, inducedEtheringtonMap f (u x) = h x) := by
  have hsn : ∀ x : X, (basisOfTransitionMatrix f (g x)).IsSemiNatural := by
    intro x
    rw [proposition_3_1 _ f, transitionMatrix_basisOfTransitionMatrix]
    have hgx : (g x).val *ᵥ 1 = (h x).1 := congrArg Subtype.val (hcomm x)
    rw [hgx]
    exact (Module.Basis.mem_etheringtonSolutions.mp (h x).2).2
  refine ⟨fun x => ⟨basisOfTransitionMatrix f (g x), hsn x⟩, ?_, ?_⟩
  · refine ⟨fun x => transitionMatrix_basisOfTransitionMatrix f (g x), fun x => ?_⟩
    apply Subtype.ext
    change (rowSumMap (transitionMatrix (basisOfTransitionMatrix f (g x)) f)).1 = (h x).1
    rw [transitionMatrix_basisOfTransitionMatrix]
    exact congrArg Subtype.val (hcomm x)
  · intro u ⟨hu_g, _⟩
    funext x
    exact semiNaturalTransitionMap_injective f
      ((hu_g x).trans (transitionMatrix_basisOfTransitionMatrix f (g x)).symm)

/-- **Corollary 4.3**: For any basis `f` of `A`, the set `S` of semi-natural bases is in
bijection with the preimage of `Eth(f)` under `rowSumMap : GL_ι(K) → K^ι \ {0}`. -/
noncomputable def corollary43 [Nonempty ι] (f : Module.Basis ι K A) :
    SemiNaturalBasis ι K A ≃
      {M : Matrix.GeneralLinearGroup ι K // (rowSumMap M).1 ∈ f.etheringtonSolutions} where
  toFun e := ⟨semiNaturalTransitionMap f e, (inducedEtheringtonMap f e).2⟩
  invFun M :=
    ⟨basisOfTransitionMatrix f M.1, by
      rw [proposition_3_1 _ f, transitionMatrix_basisOfTransitionMatrix]
      exact (Module.Basis.mem_etheringtonSolutions.mp M.2).2⟩
  left_inv e := by
    apply Subtype.ext
    exact basisOfTransitionMatrix_transitionMatrix e.1 f
  right_inv M := by
    apply Subtype.ext
    exact transitionMatrix_basisOfTransitionMatrix f M.1

/-- The map `G : S → W` sending a semi-natural basis `e` to the unique weight homomorphism
taking value `1` on every basis vector `e i`. -/
noncomputable def semiNaturalWeightMap [Nonempty ι] (e : SemiNaturalBasis ι K A) :
    NonAssocRing.weightHomSet K A :=
  (proposition_2_1 e.1).symm ⟨fun _ : ι => (1 : K), (lemma_2_5 e.1).mp e.2⟩

omit [DecidableEq ι] in
lemma semiNaturalWeightMap_apply_basis [Nonempty ι] (e : SemiNaturalBasis ι K A) (i : ι) :
    (semiNaturalWeightMap e).1 (e.1 i) = 1 := by
  let w := semiNaturalWeightMap e
  have hw : proposition_2_1 e.1 w = ⟨fun _ : ι => (1 : K), (lemma_2_5 e.1).mp e.2⟩ :=
    (proposition_2_1 e.1).apply_symm_apply _
  have h := congrFun (congrArg Subtype.val hw) i
  simpa using h

/-- **Lemma 4.4**: For two semi-natural bases `e` and `e'` with transition matrix `N` from `e` to
`e'`, the following are equivalent:
(i) `semiNaturalWeightMap e = semiNaturalWeightMap e'`;
(ii) there exists a weight homomorphism `ω` sending both `e i` and `e' i` to `1` for all `i`;
(iii) `N.val *ᵥ 1 = 1`;
(iv) `N ∈ Matrix.rowSumOneSubgroup ι K`. -/
lemma lemma_4_4 [Nonempty ι] (e e' : SemiNaturalBasis ι K A) :
    List.TFAE
      [semiNaturalWeightMap e = semiNaturalWeightMap e',
       ∃ ω : NonAssocRing.weightHomSet K A,
         (∀ i : ι, ω.1 (e.1 i) = 1) ∧ (∀ i : ι, ω.1 (e'.1 i) = 1),
       (transitionMatrix e.1 e'.1).val *ᵥ 1 = 1,
       transitionMatrix e.1 e'.1 ∈ Matrix.rowSumOneSubgroup ι K] := by
  tfae_have 1 → 2 := by
    intro h1
    refine ⟨semiNaturalWeightMap e, semiNaturalWeightMap_apply_basis e, fun i => ?_⟩
    rw [h1]
    exact semiNaturalWeightMap_apply_basis e' i
  tfae_have 2 → 3 := by
    rintro ⟨ω, he, he'⟩
    ext i
    have hbasis : e'.1 i = ∑ k : ι, (transitionMatrix e.1 e'.1).val i k • e.1 k :=
      basis_eq_sum_transitionMatrix e.1 e'.1 i
    have h1 := he' i
    rw [hbasis, map_sum] at h1
    simpa [map_smul, smul_eq_mul, he, Matrix.mulVec, dotProduct] using h1
  tfae_have 3 → 4 := fun h3 => Matrix.mem_rowSumOneSubgroup.mpr h3
  tfae_have 4 → 1 := by
    intro h4
    have hrow : (transitionMatrix e.1 e'.1).val *ᵥ 1 = 1 := Matrix.mem_rowSumOneSubgroup.mp h4
    have hval : ∀ i : ι, (semiNaturalWeightMap e).1 (e'.1 i) = 1 := by
      intro i
      rw [basis_eq_sum_transitionMatrix e.1 e'.1 i, map_sum]
      simp only [map_smul, smul_eq_mul, semiNaturalWeightMap_apply_basis e, mul_one]
      simpa [Matrix.mulVec, dotProduct] using congrFun hrow i
    have hp : proposition_2_1 e'.1 (semiNaturalWeightMap e) =
        ⟨fun _ : ι => (1 : K), (lemma_2_5 e'.1).mp e'.2⟩ := by
      apply Subtype.ext
      ext i
      simp only [proposition_2_1_apply]
      exact hval i
    exact (Equiv.eq_symm_apply (proposition_2_1 e'.1)).mpr hp
  tfae_finish

/-- **Lemma 4.5**: For any basis `f` of `A`, `inducedEtheringtonMap f` factors as
`proposition_2_1 f ∘ semiNaturalWeightMap`. -/
lemma lemma_4_5 [Nonempty ι] (f : Module.Basis ι K A) (e : SemiNaturalBasis ι K A) :
    inducedEtheringtonMap f e = proposition_2_1 f (semiNaturalWeightMap e) := by
  apply Subtype.ext
  ext i
  change ((transitionMatrix e.1 f).val *ᵥ 1) i = (proposition_2_1 f (semiNaturalWeightMap e)).1 i
  rw [proposition_2_1_apply, basis_eq_sum_transitionMatrix e.1 f i, map_sum]
  simp [map_smul, smul_eq_mul, semiNaturalWeightMap_apply_basis e, Matrix.mulVec, dotProduct]

omit [DecidableEq ι] in
/-- **Lemma 4.6**: If `A` admits a nonempty finite basis `f`, then `semiNaturalWeightMap : S → W`
is surjective. -/
lemma lemma_4_6 [Nonempty ι] (f : Module.Basis ι K A) :
    Function.Surjective (semiNaturalWeightMap (ι := ι) (K := K) (A := A)) := by
  classical
  intro ω
  let x := proposition_2_1 f ω
  have hx_ne : x.1 ≠ 0 := (Module.Basis.mem_etheringtonSolutions.mp x.2).1
  obtain ⟨M, hM⟩ := lemma_4_1 (⟨x.1, hx_ne⟩ : NonzeroTuple ι K)
  have hM_mulVec : M.val *ᵥ 1 = x.1 := congrArg Subtype.val hM
  have hM_mem : (rowSumMap M).1 ∈ f.etheringtonSolutions := by
    rw [rowSumMap_val, hM_mulVec]
    exact x.2
  let e : SemiNaturalBasis ι K A := (corollary43 f).symm ⟨M, hM_mem⟩
  refine ⟨e, (proposition_2_1 f).injective ?_⟩
  rw [← lemma_4_5 f e]
  apply Subtype.ext
  have hMe : semiNaturalTransitionMap f e = M :=
    congrArg Subtype.val ((corollary43 f).apply_symm_apply ⟨M, hM_mem⟩)
  change (rowSumMap (semiNaturalTransitionMap f e)).1 = x.1
  rw [hMe, rowSumMap_val, hM_mulVec]

/-- The equivalence relation on semi-natural bases `S` induced by left cosets of
`Matrix.rowSumOneSubgroup ι K` in `GL_ι(K)` via `semiNaturalTransitionMap f`. -/
def semiNaturalCosetSetoid (f : Module.Basis ι K A) : Setoid (SemiNaturalBasis ι K A) where
  r e e' :=
    ∃ R ∈ Matrix.rowSumOneSubgroup ι K,
      semiNaturalTransitionMap f e = semiNaturalTransitionMap f e' * R
  iseqv :=
    { refl := fun _ => ⟨1, (Matrix.rowSumOneSubgroup ι K).one_mem, (mul_one _).symm⟩
      symm := by
        rintro e e' ⟨R, hR, heq⟩
        refine ⟨R⁻¹, (Matrix.rowSumOneSubgroup ι K).inv_mem hR, ?_⟩
        rw [heq, mul_assoc, mul_inv_cancel, mul_one]
      trans := by
        rintro e₁ e₂ e₃ ⟨R₁, hR₁, h12⟩ ⟨R₂, hR₂, h23⟩
        refine ⟨R₂ * R₁, (Matrix.rowSumOneSubgroup ι K).mul_mem hR₂ hR₁, ?_⟩
        rw [h12, h23, mul_assoc] }

lemma semiNaturalCosetSetoid_iff_weightMap_eq [Nonempty ι] (f : Module.Basis ι K A)
    (e e' : SemiNaturalBasis ι K A) :
    semiNaturalCosetSetoid f e e' ↔ semiNaturalWeightMap e = semiNaturalWeightMap e' := by
  have htrans : semiNaturalTransitionMap f e =
      semiNaturalTransitionMap f e' * transitionMatrix e.1 e'.1 :=
    transitionMatrix_trans e.1 e'.1 f
  have hcoset :
      semiNaturalCosetSetoid f e e' ↔
        transitionMatrix e.1 e'.1 ∈ Matrix.rowSumOneSubgroup ι K := by
    constructor
    · rintro ⟨R, hR, heq⟩
      have hR_eq : transitionMatrix e.1 e'.1 = R :=
        mul_left_cancel (htrans.symm.trans heq)
      rwa [hR_eq]
    · intro hN
      exact ⟨transitionMatrix e.1 e'.1, hN, htrans⟩
  rw [hcoset]
  exact (lemma_4_4 e e').out 4 1

/-- **Proposition 4.7**: The set `NonAssocRing.weightHomSet K A` of weight homomorphisms of `A`
is in bijection with the quotient `Quotient (semiNaturalCosetSetoid f)` of semi-natural bases by
left-coset equivalence modulo `Matrix.rowSumOneSubgroup ι K`. -/
noncomputable def proposition47 [Nonempty ι] (f : Module.Basis ι K A) :
    Quotient (semiNaturalCosetSetoid f) ≃ NonAssocRing.weightHomSet K A :=
  Equiv.ofBijective
    (Quotient.lift semiNaturalWeightMap (fun _ _ h =>
      (semiNaturalCosetSetoid_iff_weightMap_eq f _ _).mp h))
    ⟨fun q₁ q₂ h =>
      Quotient.inductionOn₂ q₁ q₂
        (fun e₁ e₂ heq =>
          Quotient.sound ((semiNaturalCosetSetoid_iff_weightMap_eq f e₁ e₂).mpr heq)) h,
     fun ω =>
      let ⟨e, he⟩ := lemma_4_6 f ω
      ⟨Quotient.mk _ e, he⟩⟩

/-- **Corollary 4.8 (Equivalence of (iii) and (iv))**: For any basis `f`, the image of `S` under
`semiNaturalTransitionMap f` equals `RS_n(K)` if and only if the preimage of `Eth(f)` under
`rowSumMap` equals `RS_n(K)`. -/
theorem corollary_4_8_equiv_iii_iv [Nonempty ι] (f : Module.Basis ι K A) :
    Set.range (semiNaturalTransitionMap f) =
        (Matrix.rowSumOneSubgroup ι K : Set (Matrix.GeneralLinearGroup ι K)) ↔
      {M : Matrix.GeneralLinearGroup ι K | (rowSumMap M).1 ∈ f.etheringtonSolutions} =
        (Matrix.rowSumOneSubgroup ι K : Set (Matrix.GeneralLinearGroup ι K)) := by
  have hrange :
      Set.range (semiNaturalTransitionMap f) =
        {M : Matrix.GeneralLinearGroup ι K | (rowSumMap M).1 ∈ f.etheringtonSolutions} := by
    ext M
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨e, rfl⟩
      exact (inducedEtheringtonMap f e).2
    · intro hM
      exact ⟨(corollary43 f).symm ⟨M, hM⟩,
        congrArg Subtype.val ((corollary43 f).apply_symm_apply ⟨M, hM⟩)⟩
  rw [hrange]

omit [SMulCommClass K A A] [IsScalarTower K A A] in
/-- **Corollary 4.8 ((iii) ⇒ (ii))**: If `Set.range (semiNaturalTransitionMap f) = RS_n(K)`,
then any two semi-natural bases have transition matrices to `f` in the same left coset of
`RS_n(K)`. -/
theorem corollary_4_8_imp_ii_of_iii (f : Module.Basis ι K A)
    (hiii : Set.range (semiNaturalTransitionMap f) =
      (Matrix.rowSumOneSubgroup ι K : Set (Matrix.GeneralLinearGroup ι K))) :
    ∀ e e' : SemiNaturalBasis ι K A,
      ∃ R ∈ Matrix.rowSumOneSubgroup ι K,
        semiNaturalTransitionMap f e = semiNaturalTransitionMap f e' * R := by
  intro e e'
  have he : semiNaturalTransitionMap f e ∈ Matrix.rowSumOneSubgroup ι K := by
    rw [← SetLike.mem_coe, ← hiii]
    exact ⟨e, rfl⟩
  have he' : semiNaturalTransitionMap f e' ∈ Matrix.rowSumOneSubgroup ι K := by
    rw [← SetLike.mem_coe, ← hiii]
    exact ⟨e', rfl⟩
  refine ⟨(semiNaturalTransitionMap f e')⁻¹ * semiNaturalTransitionMap f e,
    (Matrix.rowSumOneSubgroup ι K).mul_mem ((Matrix.rowSumOneSubgroup ι K).inv_mem he') he, ?_⟩
  rw [← mul_assoc, mul_inv_cancel, one_mul]

/-- **Corollary 4.8 ((iii) ⇒ (i))**: If `Set.range (semiNaturalTransitionMap f) = RS_n(K)`,
then `A` has a unique weight homomorphism. -/
theorem corollary_4_8_imp_i_of_iii [Nonempty ι] (f : Module.Basis ι K A)
    (hiii : Set.range (semiNaturalTransitionMap f) =
      (Matrix.rowSumOneSubgroup ι K : Set (Matrix.GeneralLinearGroup ι K))) :
    ∃! ω : A →ₙₐ[K] K, ω ≠ 0 := by
  have hone : (1 : Matrix.GeneralLinearGroup ι K) ∈ Set.range (semiNaturalTransitionMap f) := by
    rw [hiii]
    exact (Matrix.rowSumOneSubgroup ι K).one_mem
  obtain ⟨e₀, _⟩ := hone
  have hbaric : NonAssocRing.IsBaric K A := (theorem_2_4 f).mpr ⟨e₀.1, e₀.2⟩
  obtain ⟨ω₀, hω₀⟩ := (NonAssocRing.isBaric_iff K A).mp hbaric
  refine ⟨ω₀, hω₀, fun ω hω => ?_⟩
  let q := (proposition47 f).symm ⟨ω, (NonAssocRing.mem_weightHomSet K A).mpr hω⟩
  let q₀ := (proposition47 f).symm ⟨ω₀, (NonAssocRing.mem_weightHomSet K A).mpr hω₀⟩
  have hqq₀ : q = q₀ := by
    refine Quotient.inductionOn₂ q q₀ fun e e' => Quotient.sound ?_
    exact corollary_4_8_imp_ii_of_iii f hiii e e'
  have hw := congrArg (fun z => ((proposition47 f) z).1) hqq₀
  simpa [q, q₀] using hw

/-- **Corollary 4.8 ((i) ⇒ (ii))**: If `A` has a unique weight homomorphism, then for any basis
`f`, all semi-natural bases have transition matrices to `f` in the same left coset of
`RS_n(K)` (this direction holds without assuming `IsBaric K A` separately). -/
theorem corollary_4_8_imp_ii_of_i [Nonempty ι] (f : Module.Basis ι K A)
    (hi : ∃! ω : A →ₙₐ[K] K, ω ≠ 0) :
    ∀ e e' : SemiNaturalBasis ι K A,
      ∃ R ∈ Matrix.rowSumOneSubgroup ι K,
        semiNaturalTransitionMap f e = semiNaturalTransitionMap f e' * R := by
  rcases hi with ⟨_, _, huniq⟩
  intro e e'
  have hw_eq : semiNaturalWeightMap e = semiNaturalWeightMap e' := by
    apply Subtype.ext
    exact
      (huniq _ ((NonAssocRing.mem_weightHomSet K A).mp (semiNaturalWeightMap e).2)).trans
        (huniq _ ((NonAssocRing.mem_weightHomSet K A).mp (semiNaturalWeightMap e').2)).symm
  exact (semiNaturalCosetSetoid_iff_weightMap_eq f e e').mpr hw_eq

/-- **Corollary 4.8 (Repaired equivalence `(i) ⇔ (ii)` for baric algebras)**: When `A` is baric,
`A` has a unique weight homomorphism if and only if for any basis `f`, all semi-natural bases
have transition matrices to `f` in the same left coset of `RS_n(K)`. -/
theorem corollary_4_8_baric_equiv_i_ii [Nonempty ι] (f : Module.Basis ι K A)
    (hbaric : NonAssocRing.IsBaric K A) :
    (∃! ω : A →ₙₐ[K] K, ω ≠ 0) ↔
      ∀ e e' : SemiNaturalBasis ι K A,
        ∃ R ∈ Matrix.rowSumOneSubgroup ι K,
          semiNaturalTransitionMap f e = semiNaturalTransitionMap f e' * R := by
  constructor
  · exact corollary_4_8_imp_ii_of_i f
  · intro hii
    obtain ⟨ω₀, hω₀⟩ := (NonAssocRing.isBaric_iff K A).mp hbaric
    refine ⟨ω₀, hω₀, fun ω hω => ?_⟩
    let q := (proposition47 f).symm ⟨ω, (NonAssocRing.mem_weightHomSet K A).mpr hω⟩
    let q₀ := (proposition47 f).symm ⟨ω₀, (NonAssocRing.mem_weightHomSet K A).mpr hω₀⟩
    have hqq₀ : q = q₀ :=
      Quotient.inductionOn₂ q q₀ fun e e' => Quotient.sound (hii e e')
    have hw := congrArg (fun z => ((proposition47 f) z).1) hqq₀
    simpa [q, q₀] using hw

/-- **Corollary 4.8 (Four-way equivalence when `f` is semi-natural)**: If `f` is a semi-natural
basis of `A`, then conditions `(i)`, `(ii)`, `(iii)`, and `(iv)` are all equivalent. -/
theorem corollary_4_8_semiNatural_tfae [Nonempty ι] (f : Module.Basis ι K A)
    (hf : f.IsSemiNatural) :
    List.TFAE
      [∃! ω : A →ₙₐ[K] K, ω ≠ 0,
       ∀ e e' : SemiNaturalBasis ι K A,
         ∃ R ∈ Matrix.rowSumOneSubgroup ι K,
           semiNaturalTransitionMap f e = semiNaturalTransitionMap f e' * R,
       Set.range (semiNaturalTransitionMap f) =
         (Matrix.rowSumOneSubgroup ι K : Set (Matrix.GeneralLinearGroup ι K)),
       {M : Matrix.GeneralLinearGroup ι K | (rowSumMap M).1 ∈ f.etheringtonSolutions} =
         (Matrix.rowSumOneSubgroup ι K : Set (Matrix.GeneralLinearGroup ι K))] := by
  have hbaric : NonAssocRing.IsBaric K A := (theorem_2_4 f).mpr ⟨f, hf⟩
  tfae_have 1 ↔ 2 := corollary_4_8_baric_equiv_i_ii f hbaric
  tfae_have 3 ↔ 4 := corollary_4_8_equiv_iii_iv f
  tfae_have 3 → 2 := corollary_4_8_imp_ii_of_iii f
  tfae_have 1 → 4 := by
    intro hi
    ext M
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Matrix.mem_rowSumOneSubgroup]
    constructor
    · intro hM
      obtain ⟨x₀, _, hx₀_uniq⟩ := (theorem_2_6 f).mp hi
      have h1 : (fun _ : ι => (1 : K)) ∈ f.etheringtonSolutions := (lemma_2_5 f).mp hf
      exact (hx₀_uniq _ hM).trans (hx₀_uniq _ h1).symm
    · intro hM
      rw [rowSumMap_val, hM]
      exact (lemma_2_5 f).mp hf
  tfae_finish

end PullbackAndQuotient

section Corollary4_8Counterexample

/-- A `1`-dimensional real algebra with identically zero multiplication (`x * y = 0`), used to
show that Corollary 4.8's `(ii) ⇒ (i)` fails for arbitrary bases of non-baric algebras. -/
@[ext]
structure ZeroMulOneDimAlgebra where
  /-- Scalar coordinate in `ℝ`. -/
  val : ℝ

namespace ZeroMulOneDimAlgebra

instance : Zero ZeroMulOneDimAlgebra := ⟨⟨0⟩⟩
instance : Add ZeroMulOneDimAlgebra := ⟨fun u v => ⟨u.val + v.val⟩⟩
instance : Neg ZeroMulOneDimAlgebra := ⟨fun u => ⟨-u.val⟩⟩
instance : Sub ZeroMulOneDimAlgebra := ⟨fun u v => ⟨u.val - v.val⟩⟩
instance : SMul ℕ ZeroMulOneDimAlgebra := ⟨fun n u => ⟨n • u.val⟩⟩
instance : SMul ℤ ZeroMulOneDimAlgebra := ⟨fun n u => ⟨n • u.val⟩⟩
instance : SMul ℝ ZeroMulOneDimAlgebra := ⟨fun r u => ⟨r * u.val⟩⟩

instance : AddCommGroup ZeroMulOneDimAlgebra where
  add_assoc u v w := by ext; exact add_assoc _ _ _
  zero_add u := by ext; exact zero_add _
  add_zero u := by ext; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero u := by ext; exact zero_nsmul _
  nsmul_succ n u := by ext; exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' u := by ext; exact zero_zsmul _
  zsmul_succ' n u := by ext; exact SubNegMonoid.zsmul_succ' n u.val
  zsmul_neg' n u := by ext; exact SubNegMonoid.zsmul_neg' n u.val
  neg_add_cancel u := by ext; exact neg_add_cancel _
  add_comm u v := by ext; exact add_comm _ _

instance : Module ℝ ZeroMulOneDimAlgebra where
  one_smul u := by ext; exact one_mul _
  mul_smul r s u := by ext; exact mul_assoc _ _ _
  smul_zero r := by ext; exact mul_zero _
  smul_add r u v := by ext; exact mul_add _ _ _
  add_smul r s u := by ext; exact add_mul _ _ _
  zero_smul u := by ext; exact zero_mul _

instance : NonUnitalNonAssocRing ZeroMulOneDimAlgebra where
  mul _ _ := 0
  left_distrib _ _ _ := by
    ext
    change (0 : ℝ) = 0 + 0
    ring
  right_distrib _ _ _ := by
    ext
    change (0 : ℝ) = 0 + 0
    ring
  zero_mul _ := rfl
  mul_zero _ := rfl

instance : SMulCommClass ℝ ZeroMulOneDimAlgebra ZeroMulOneDimAlgebra where
  smul_comm _ _ _ := by
    ext
    change _ * (0 : ℝ) = 0
    ring

instance : IsScalarTower ℝ ZeroMulOneDimAlgebra ZeroMulOneDimAlgebra where
  smul_assoc _ _ _ := by
    ext
    change (0 : ℝ) = _ * (0 : ℝ)
    ring

/-- Coordinate linear equivalence `ZeroMulOneDimAlgebra ≃ₗ[ℝ] (Fin 1 → ℝ)`. -/
def coordEquiv : ZeroMulOneDimAlgebra ≃ₗ[ℝ] (Fin 1 → ℝ) where
  toFun u := fun _ => u.val
  invFun x := ⟨x 0⟩
  left_inv _ := rfl
  right_inv x := by
    ext i
    fin_cases i
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Standard `1`-element basis of `ZeroMulOneDimAlgebra`. -/
noncomputable def basis : Module.Basis (Fin 1) ℝ ZeroMulOneDimAlgebra :=
  Module.Basis.ofEquivFun coordEquiv

end ZeroMulOneDimAlgebra

/-- **Counterexample to unrepaired Corollary 4.8**: On `ZeroMulOneDimAlgebra` (which is
`1`-dimensional over `ℝ` with zero multiplication, hence not baric), condition `(ii)` holds
vacuously for the standard basis `f` since `S = ∅`, whereas `(i)` fails because there is no
weight homomorphism. -/
theorem corollary_4_8_unrepaired_counterexample :
    let f := ZeroMulOneDimAlgebra.basis
    (∀ e e' : SemiNaturalBasis (Fin 1) ℝ ZeroMulOneDimAlgebra,
      ∃ R ∈ Matrix.rowSumOneSubgroup (Fin 1) ℝ,
        semiNaturalTransitionMap f e = semiNaturalTransitionMap f e' * R) ∧
      ¬ (∃! ω : ZeroMulOneDimAlgebra →ₙₐ[ℝ] ℝ, ω ≠ 0) := by
  dsimp only
  have hno_sn : IsEmpty (SemiNaturalBasis (Fin 1) ℝ ZeroMulOneDimAlgebra) := by
    refine ⟨fun e => ?_⟩
    have h00 := (Module.Basis.isSemiNatural_iff e.1).mp e.2 0 0
    have hmul : e.1 0 * e.1 0 = 0 := rfl
    simp [Module.Basis.structureConstants_apply, hmul] at h00
  refine ⟨fun e => False.elim (hno_sn.false e), ?_⟩
  rintro ⟨ω, hω, _⟩
  apply hω
  ext u
  have hu : u = u.val • (⟨1⟩ : ZeroMulOneDimAlgebra) := by
    ext
    change u.val = u.val * 1
    ring
  have h1 : ω ⟨1⟩ = 0 := by
    have hmul : (⟨1⟩ : ZeroMulOneDimAlgebra) * ⟨1⟩ = 0 := rfl
    have h := map_mul ω (⟨1⟩ : ZeroMulOneDimAlgebra) ⟨1⟩
    rw [hmul, map_zero] at h
    exact mul_self_eq_zero.mp h.symm
  rw [hu, map_smul, h1, smul_zero, NonUnitalAlgHom.zero_apply]

end Corollary4_8Counterexample

end Papers.arxiv_2412_04612
