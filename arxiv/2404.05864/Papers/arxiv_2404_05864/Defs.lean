module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Alrabiah, Venkatesan Guruswami,
   "Near-Tight Bounds for 3-Query Locally Correctable Binary Linear Codes via Rainbow Cycles",
   arXiv:2404.05864, https://arxiv.org/abs/2404.05864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SymmDiffTranslate
public import PaperLib.Combinatorics.Hypergraph.LooseForest
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Locally Correctable and Locally Decodable Linear Codes: Foundational Definitions and Bridges

Foundational definitions, basis-invariance equivalences, oracle-to-combinatorial bridges, dual
covering-radius reductions, and `[Nontrivial]` witnesses for *Near-Tight Bounds for 3-Query Locally
Correctable Binary Linear Codes via Rainbow Cycles* (`3-lcc.tex`,
Sections 1, 2.1, and Appendix A up to Remark A.1):

1. **Multiset odd-multiplicity support and symmetric-difference sums over `ZMod 2`**:
   `Multiset.card_oddSupport_le_card`, `Multiset.sum_oddSupport_eq_sum_map` (reusing
   `Multiset.oddSupport` from `PaperLib.Combinatorics.Additive.SymmDiffTranslate`),
   `Finset.sum_symmDiff_zmod2`, and `Finset.sum_fold_symmDiff_zmod2`.
2. **Column generator matrices and dual covering-radius bridge**:
   `TauCeti.LinearCode.IsColumnGeneratorMatrix`, dimension and row-span characterizations,
   row-subset representation over `ZMod 2` (`IsColumnGeneratorMatrix.exists_finset_sum_eq`),
   change-of-basis equivalence (`IsColumnGeneratorMatrix.exists_linearEquiv_rows_eq`), and the
   reduction to `TauCeti.coveringRadius` of `C.euclideanDual`
   (`IsColumnGeneratorMatrix.coveringRadius_euclideanDual_le_of_forall_sum_rows`).
3. **Adaptive oracle query decision trees and local-decoder LCCs**:
   `TauCeti.LocalQueryTree`, `TauCeti.LocalQueryTree.eval`, and
   `TauCeti.LinearCode.IsOracleLocallyCorrectable`.
4. **Combinatorial binary linear `(r, δ)`-LCCs and basis invariance**:
   `Matrix.IsLocallyCorrectableMatrix`, `TauCeti.LinearCode.IsLocallyCorrectable`, basis invariance
   (`IsColumnGeneratorMatrix.isLocallyCorrectableMatrix_iff`,
   `isLocallyCorrectable_iff_forall_isColumnGeneratorMatrix`), block-length bound
   (`IsLocallyCorrectable.le_card`), and the `(r, δ)`-combinatorial to `(r, δ / 3)`-oracle local
   decoder bridge (`IsLocallyCorrectable.isOracleLocallyCorrectable`).
5. **Normal-form linear `(r, δ)`-LDCs over general fields and basis dependence**:
   `Matrix.IsLocallyDecodable`, `Matrix.isLocallyDecodable_zmod_two_iff`,
   `Matrix.IsLocallyDecodable.le_card`, and
   `Matrix.exists_same_code_isLocallyDecodable_and_not_isLocallyDecodable`.
6. **Domain-authentic `[Nontrivial]` binary linear `(3, δ)`-LCC witnesses**:
   the `[8, 4]` binary first-order Reed–Muller code `TauCeti.LinearCode.affineRM3Code` with column
   generator matrix `TauCeti.LinearCode.affineRM3Matrix`, positive `(3, 1 / 8)`-LCC and
   `(3, 1 / 24)`-oracle-LCC proofs, and negative witnesses on `⊤ : LinearCode (ZMod 2) (Fin 3)`.

## Main declarations

* `Multiset.card_oddSupport_le_card`, `Multiset.sum_oddSupport_eq_sum_map`,
  `Finset.sum_symmDiff_zmod2`, `Finset.sum_fold_symmDiff_zmod2`.
* `TauCeti.LinearCode.IsColumnGeneratorMatrix`, `TauCeti.LinearCode.isColumnGeneratorMatrix_def`,
  `TauCeti.LinearCode.isColumnGeneratorMatrix_iff`,
  `TauCeti.LinearCode.IsColumnGeneratorMatrix.finrank_eq_card`,
  `TauCeti.LinearCode.exists_isColumnGeneratorMatrix`,
  `TauCeti.LinearCode.IsColumnGeneratorMatrix.span_rows_eq_top`,
  `TauCeti.LinearCode.IsColumnGeneratorMatrix.exists_finset_sum_eq`,
  `TauCeti.LinearCode.IsColumnGeneratorMatrix.exists_linearEquiv_rows_eq`,
  `TauCeti.LinearCode.IsColumnGeneratorMatrix.coveringRadius_euclideanDual_le_of_forall_sum_rows`.
* `TauCeti.LocalQueryTree`, `TauCeti.LocalQueryTree.eval`, `TauCeti.LocalQueryTree.eval_ret`,
  `TauCeti.LocalQueryTree.eval_query`, `TauCeti.LocalQueryTree.sumList`,
  `TauCeti.LocalQueryTree.eval_sumList`, `TauCeti.LinearCode.IsOracleLocallyCorrectable`,
  `TauCeti.LinearCode.isOracleLocallyCorrectable_def`,
  `TauCeti.LinearCode.isOracleLocallyCorrectable_iff`.
* `Matrix.IsLocallyCorrectableMatrix`, `Matrix.isLocallyCorrectableMatrix_def`,
  `Matrix.isLocallyCorrectableMatrix_iff`, `TauCeti.LinearCode.IsLocallyCorrectable`,
  `TauCeti.LinearCode.isLocallyCorrectable_def`, `TauCeti.LinearCode.isLocallyCorrectable_iff`,
  `TauCeti.LinearCode.IsColumnGeneratorMatrix.isLocallyCorrectableMatrix_iff`,
  `TauCeti.LinearCode.isLocallyCorrectable_iff_forall_isColumnGeneratorMatrix`,
  `TauCeti.LinearCode.IsLocallyCorrectable.le_card`,
  `TauCeti.LinearCode.IsLocallyCorrectable.isOracleLocallyCorrectable`.
* `Matrix.IsLocallyDecodable`, `Matrix.isLocallyDecodable_def`, `Matrix.isLocallyDecodable_iff`,
  `Matrix.isLocallyDecodable_zmod_two_iff`, `Matrix.IsLocallyDecodable.le_card`,
  `Matrix.exists_same_code_isLocallyDecodable_and_not_isLocallyDecodable`.
* `TauCeti.LinearCode.affineRM3Matrix`, `TauCeti.LinearCode.affineRM3Code`,
  `TauCeti.LinearCode.isColumnGeneratorMatrix_affineRM3`,
  `TauCeti.LinearCode.not_isColumnGeneratorMatrix_affineRM3_zero`,
  `TauCeti.LinearCode.finrank_affineRM3Code`, `TauCeti.LinearCode.instNontrivialAffineRM3Code`,
  `TauCeti.LinearCode.isLocallyCorrectableMatrix_affineRM3Matrix`,
  `TauCeti.LinearCode.isLocallyCorrectable_affineRM3Code`,
  `TauCeti.LinearCode.isOracleLocallyCorrectable_affineRM3Code`,
  `TauCeti.LinearCode.not_isLocallyCorrectableMatrix_one_fin_three`,
  `TauCeti.LinearCode.not_isLocallyCorrectable_top_fin_three`,
  `TauCeti.LinearCode.not_isOracleLocallyCorrectable_top_fin_three_zero`.

## Source correspondence

Anchored to `3-lcc.tex`:
* `\label{sec:intro}` (lines 98–126): column generator matrices (`IsColumnGeneratorMatrix`) and the
  parity-check / dual covering-radius bridge
  (`IsColumnGeneratorMatrix.coveringRadius_euclideanDual_le_of_forall_sum_rows`).
* `\label{sec:prelims}` (lines 289–292, 400–407): multiset odd-multiplicity support bounds and
  symmetric-difference parity sums over $\mathbb{F}_2$-modules (`Multiset.card_oddSupport_le_card`,
  `Multiset.sum_oddSupport_eq_sum_map`, `Finset.sum_symmDiff_zmod2`,
  `Finset.sum_fold_symmDiff_zmod2`), reusing `Multiset.oddSupport`, `TauCeti.UniformHypergraph`, and
  `TauCeti.UniformHypergraph.IsEdgeMatching`.
* `\label{def:lcc-local-dec}` (lines 300–303): `TauCeti.LocalQueryTree` and
  `TauCeti.LinearCode.IsOracleLocallyCorrectable` (correcting the minor prose variable typo
  `d(x, c)` to `d(y, c)` for the received word `y`).
* `\label{def:lcc-combi}` and Remark 2.1 (lines 307–316): `Matrix.IsLocallyCorrectableMatrix`,
  `TauCeti.LinearCode.IsLocallyCorrectable`,
  `TauCeti.LinearCode.IsColumnGeneratorMatrix.exists_linearEquiv_rows_eq`,
  `TauCeti.LinearCode.IsColumnGeneratorMatrix.isLocallyCorrectableMatrix_iff`,
  `TauCeti.LinearCode.isLocallyCorrectable_iff_forall_isColumnGeneratorMatrix`, and
  `TauCeti.LinearCode.IsLocallyCorrectable.isOracleLocallyCorrectable`.
* `\label{def:2-ldc}` and Remark A.1 (lines 519–526): `Matrix.IsLocallyDecodable`,
  `Matrix.isLocallyDecodable_zmod_two_iff`, `Matrix.IsLocallyDecodable.le_card`, and
  `Matrix.exists_same_code_isLocallyDecodable_and_not_isLocallyDecodable`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Matrix
open scoped BigOperators ENNReal symmDiff

/-! ### 1. Multiset Odd-Multiplicity Support and Symmetric-Difference Sums over `ZMod 2` -/

private lemma zmod2_add_self_eq_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (m : M) :
    m + m = 0 := by
  simpa [show (1 : ZMod 2) + 1 = 0 from rfl] using (add_smul (1 : ZMod 2) 1 m).symm

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

namespace Multiset

section OddSupport

variable {α M : Type*} [DecidableEq α]

/-- The cardinality of `s.oddSupport` never exceeds the multiset cardinality `s.card`. -/
theorem card_oddSupport_le_card (s : Multiset α) : s.oddSupport.card ≤ s.card := by
  rw [oddSupport_def]
  exact (Finset.card_filter_le _ _).trans (Multiset.toFinset_card_le s)

/-- Over any `ZMod 2`-module `M`, summing `v` over `s.oddSupport` equals the multiset sum
`(s.map v).sum`, as even-multiplicity occurrences cancel in pairs. -/
theorem sum_oddSupport_eq_sum_map [AddCommGroup M] [Module (ZMod 2) M]
    (s : Multiset α) (v : α → M) :
    ∑ a ∈ s.oddSupport, v a = (s.map v).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ← ih]
    by_cases hb : b ∈ t.oddSupport
    · have hodd : Odd (t.count b) := mem_oddSupport_iff.mp hb
      have hsupp : (b ::ₘ t).oddSupport = t.oddSupport.erase b := by
        ext a; simp only [mem_oddSupport_iff, Finset.mem_erase, Multiset.count_cons]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false]
          exact Nat.not_odd_iff_even.mpr hodd.add_one
        · simp [hab]
      rw [hsupp, ← Finset.add_sum_erase _ _ hb, ← add_assoc, zmod2_add_self_eq_zero, zero_add]
    · have heven : Even (t.count b) := Nat.not_odd_iff_even.mp (mt mem_oddSupport_iff.mpr hb)
      have hsupp : (b ::ₘ t).oddSupport = insert b t.oddSupport := by
        ext a; simp only [mem_oddSupport_iff, Finset.mem_insert, Multiset.count_cons]
        by_cases hab : a = b
        · subst hab; simp [heven.add_one]
        · simp [hab]
      rw [hsupp, Finset.sum_insert hb]

end OddSupport
end Multiset

namespace Finset
section SymmDiffSums

variable {κ α M : Type*} [AddCommGroup M] [Module (ZMod 2) M]

/-- Over any `ZMod 2`-module `M`, summing `v` over `symmDiff A B` equals the sum of the two finset
sums `(∑ a ∈ A, v a) + (∑ a ∈ B, v a)`. -/
theorem sum_symmDiff_zmod2 [DecidableEq α] (A B : Finset α) (v : α → M) :
    ∑ a ∈ symmDiff A B, v a = (∑ a ∈ A, v a) + (∑ a ∈ B, v a) := by
  have hA : ∑ a ∈ A, v a = (∑ a ∈ A \ B, v a) + (∑ a ∈ A ∩ B, v a) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), sdiff_union_inter]
  have hB : ∑ a ∈ B, v a = (∑ a ∈ B \ A, v a) + (∑ a ∈ A ∩ B, v a) := by
    rw [Finset.inter_comm A B, ← Finset.sum_union (Finset.disjoint_sdiff_inter B A),
      sdiff_union_inter]
  rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff, hA, hB]
  calc (∑ a ∈ A \ B, v a) + (∑ a ∈ B \ A, v a)
      = (∑ a ∈ A \ B, v a) + (∑ a ∈ B \ A, v a) +
          ((∑ a ∈ A ∩ B, v a) + (∑ a ∈ A ∩ B, v a)) := by
        rw [zmod2_add_self_eq_zero, add_zero]
    _ = ((∑ a ∈ A \ B, v a) + (∑ a ∈ A ∩ B, v a)) +
          ((∑ a ∈ B \ A, v a) + (∑ a ∈ A ∩ B, v a)) := by abel

/-- Over any `ZMod 2`-module `M`, summing `v` over an iterated finset symmetric difference
`S.fold symmDiff ∅ E` equals the double sum `∑ t ∈ S, ∑ a ∈ E t, v a`. -/
theorem sum_fold_symmDiff_zmod2 [DecidableEq α]
    (S : Finset κ) (E : κ → Finset α) (v : α → M) :
    ∑ a ∈ S.fold symmDiff ∅ E, v a = ∑ t ∈ S, ∑ a ∈ E t, v a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert k T hk ih =>
    rw [Finset.fold_insert hk, Finset.sum_symmDiff_zmod2, ih, Finset.sum_insert hk]

end SymmDiffSums
end Finset

/-! ### 2. Column Generator Matrices and Dual Covering-Radius Bridge -/

namespace TauCeti
namespace LinearCode

section ColumnGeneratorGeneral

variable {F ι ρ ρ₁ ρ₂ : Type*} [Field F]

/-- A matrix `M : Matrix ι ρ F` is a column generator matrix of a linear code `C : LinearCode F ι`
when its transpose generates `C` by rows and its columns are linearly independent over `F`. -/
def IsColumnGeneratorMatrix [Fintype ρ] (C : LinearCode F ι) (M : Matrix ι ρ F) : Prop :=
  C.IsGeneratorMatrix M.transpose ∧ LinearIndependent F M.col

/-- Definitional expansion of `TauCeti.LinearCode.IsColumnGeneratorMatrix`. -/
theorem isColumnGeneratorMatrix_def [Fintype ρ] (C : LinearCode F ι) (M : Matrix ι ρ F) :
    C.IsColumnGeneratorMatrix M = (C.IsGeneratorMatrix M.transpose ∧ LinearIndependent F M.col) :=
  rfl

@[simp, grind =]
theorem isColumnGeneratorMatrix_iff [Fintype ρ] {C : LinearCode F ι} {M : Matrix ι ρ F} :
    C.IsColumnGeneratorMatrix M ↔ C.IsGeneratorMatrix M.transpose ∧ LinearIndependent F M.col :=
  Iff.rfl

/-- If `M : Matrix ι ρ F` is a column generator matrix of `C`, the dimension `Module.finrank F C`
equals the column count `Fintype.card ρ`. -/
theorem IsColumnGeneratorMatrix.finrank_eq_card [Fintype ρ]
    {C : LinearCode F ι} {M : Matrix ι ρ F} (hM : C.IsColumnGeneratorMatrix M) :
    Module.finrank F C = Fintype.card ρ :=
  (card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hM.1 hM.2).symm

/-- Every linear code `C` on a finite coordinate type `ι` admits a column generator matrix indexed
by `Fin (Module.finrank F C)`. -/
theorem exists_isColumnGeneratorMatrix [Finite ι] (C : LinearCode F ι) :
    ∃ M : Matrix ι (Fin (Module.finrank F C)) F, C.IsColumnGeneratorMatrix M :=
  let ⟨G, hG, hli⟩ := exists_isGeneratorMatrix C; ⟨G.transpose, hG, hli⟩

/-- The rows of any column generator matrix `M : Matrix ι ρ F` span the entire message space
`ρ → F`. -/
theorem IsColumnGeneratorMatrix.span_rows_eq_top [Finite ι] [Fintype ρ]
    {C : LinearCode F ι} {M : Matrix ι ρ F} (hM : C.IsColumnGeneratorMatrix M) :
    Submodule.span F (Set.range M) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have hrow : Set.range M = Set.range M.row := rfl
  rw [hrow, ← M.rank_eq_finrank_span_row, M.rank_eq_finrank_span_cols, finrank_span_eq_card hM.2,
    Module.finrank_fintype_fun_eq_card]

private lemma adjointLinearMap_inv {σ₁ σ₂ : Type*} [Fintype σ₁] [Fintype σ₂]
    [DecidableEq σ₁] [DecidableEq σ₂] (e : (σ₂ → F) ≃ₗ[F] (σ₁ → F)) (v : σ₁ → F) :
    (fun r₁ ↦ e.symm (Pi.single r₁ 1) ⬝ᵥ fun r₂ ↦ e (Pi.single r₂ 1) ⬝ᵥ v) = v := by
  ext r₁
  have hdecomp : ∀ x : σ₂ → F, ∑ r₂ : σ₂, x r₂ • (Pi.single r₂ (1 : F) : σ₂ → F) = x := fun x ↦ by
    ext s; simp [Finset.sum_apply, Pi.single_apply]
  have hψ : ∑ r₂ : σ₂, (e.symm (Pi.single r₁ 1) r₂) • e (Pi.single r₂ 1) = Pi.single r₁ 1 := by
    simp_rw [← e.map_smul]; rw [← map_sum e, hdecomp, e.apply_symm_apply]
  have hψ_at : ∀ s₁ : σ₁,
      (∑ r₂ : σ₂, e.symm (Pi.single r₁ 1) r₂ * e (Pi.single r₂ 1) s₁) =
        (Pi.single r₁ (1 : F) : σ₁ → F) s₁ := fun s₁ ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hψ s₁
  change ∑ r₂ : σ₂, e.symm (Pi.single r₁ 1) r₂ * (∑ s₁ : σ₁, e (Pi.single r₂ 1) s₁ * v s₁) = v r₁
  simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hψ_at, Pi.single_apply, ite_mul, one_mul, zero_mul]; simp

/-- **Change-of-basis characterization for column generator matrices**: if `M₁ : Matrix ι ρ₁ F` and
`M₂ : Matrix ι ρ₂ F` are both column generator matrices of `C`, there exists an `F`-linear
equivalence `φ : (ρ₁ → F) ≃ₗ[F] (ρ₂ → F)` transporting every row `M₁ i` to `M₂ i`. -/
theorem IsColumnGeneratorMatrix.exists_linearEquiv_rows_eq [Fintype ρ₁] [Fintype ρ₂]
    {C : LinearCode F ι} {M₁ : Matrix ι ρ₁ F} {M₂ : Matrix ι ρ₂ F}
    (hM₁ : C.IsColumnGeneratorMatrix M₁) (hM₂ : C.IsColumnGeneratorMatrix M₂) :
    ∃ φ : (ρ₁ → F) ≃ₗ[F] (ρ₂ → F), ∀ i : ι, M₂ i = φ (M₁ i) := by
  classical
  rcases hM₁ with ⟨hG₁, hli₁⟩; rcases hM₂ with ⟨hG₂, hli₂⟩
  have hli₁' : LinearIndependent F M₁.transpose.row := hli₁
  have hli₂' : LinearIndependent F M₂.transpose.row := hli₂
  let e₁ : (ρ₁ → F) ≃ₗ[F] C := hG₁.encodingEquiv hli₁'
  let e₂ : (ρ₂ → F) ≃ₗ[F] C := hG₂.encodingEquiv hli₂'
  let ψ : (ρ₂ → F) ≃ₗ[F] (ρ₁ → F) := e₂.trans e₁.symm
  let toMap : (ρ₁ → F) →ₗ[F] (ρ₂ → F) :=
    { toFun := fun v r₂ ↦ ψ (Pi.single r₂ 1) ⬝ᵥ v
      map_add' := fun v w ↦ funext fun r₂ ↦ dotProduct_add _ v w
      map_smul' := fun c v ↦ funext fun r₂ ↦ by simp [dotProduct_smul] }
  let invMap : (ρ₂ → F) →ₗ[F] (ρ₁ → F) :=
    { toFun := fun w r₁ ↦ ψ.symm (Pi.single r₁ 1) ⬝ᵥ w
      map_add' := fun v w ↦ funext fun r₁ ↦ dotProduct_add _ v w
      map_smul' := fun c w ↦ funext fun r₁ ↦ by simp [dotProduct_smul] }
  let φ : (ρ₁ → F) ≃ₗ[F] (ρ₂ → F) := LinearEquiv.ofLinearMap toMap invMap
    (LinearMap.ext fun w ↦ adjointLinearMap_inv ψ.symm w)
    (LinearMap.ext fun v ↦ adjointLinearMap_inv ψ v)
  refine ⟨φ, fun i ↦ funext fun r₂ ↦ ?_⟩
  have henc : (e₁ (ψ (Pi.single r₂ 1)) : ι → F) = (e₂ (Pi.single r₂ 1) : ι → F) := by simp [ψ]
  have hi := congrFun henc i
  dsimp only [e₁, e₂] at hi
  rw [IsGeneratorMatrix.coe_encodingEquiv_apply, IsGeneratorMatrix.coe_encodingEquiv_apply] at hi
  simpa [φ, toMap, Matrix.vecMul_apply, dotProduct, Matrix.transpose_apply, Pi.single_apply] using
    hi.symm

end ColumnGeneratorGeneral

section ColumnGeneratorZMod2

/-- Over `ZMod 2`, every vector `x : ρ → ZMod 2` is the sum of some subset `I : Finset ι` of rows
of any column generator matrix `M : Matrix ι ρ (ZMod 2)`. -/
theorem IsColumnGeneratorMatrix.exists_finset_sum_eq {ι ρ : Type*} [Finite ι] [Fintype ρ]
    {C : LinearCode (ZMod 2) ι} {M : Matrix ι ρ (ZMod 2)}
    (hM : C.IsColumnGeneratorMatrix M) (x : ρ → ZMod 2) :
    ∃ I : Finset ι, ∑ i ∈ I, M i = x := by
  classical
  let _ := Fintype.ofFinite ι
  have hx : x ∈ M.generatedBy := by
    rw [M.generatedBy_eq_span_rows]; exact hM.span_rows_eq_top ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hx
  refine ⟨Finset.univ.filter fun i ↦ a i = 1, ?_⟩
  rw [← ha]; ext j
  rw [Finset.sum_apply j _ (fun i ↦ M i), Matrix.vecMul_apply, dotProduct, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod2_eq_zero_or_one (a i) with h0 | h1 <;> [simp [h0]; simp [h1]]

/-- **Dual covering-radius bridge**: if `M : Matrix ι ρ (ZMod 2)` is a column generator matrix of
`C` such that every `x : ρ → ZMod 2` is a sum of at most `B` rows of `M`, then the Euclidean dual
code `C.euclideanDual` has covering radius at most `B`. -/
theorem IsColumnGeneratorMatrix.coveringRadius_euclideanDual_le_of_forall_sum_rows
    {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    {C : LinearCode (ZMod 2) ι} {M : Matrix ι ρ (ZMod 2)} {B : ℕ}
    (hM : C.IsColumnGeneratorMatrix M)
    (hsum : ∀ x : ρ → ZMod 2, ∃ I : Finset ι, I.card ≤ B ∧ ∑ i ∈ I, M i = x) :
    coveringRadius (C.euclideanDual : Set (ι → ZMod 2)) ≤ B := by
  classical
  have hpc : IsParityCheckMatrix C.euclideanDual M.transpose :=
    isGeneratorMatrix_iff_isParityCheckMatrix_euclideanDual.mp hM.1
  rw [coveringRadius_le_iff ⟨0, C.euclideanDual.zero_mem⟩]; intro y
  obtain ⟨I, hI_card, hI_sum⟩ := hsum (M.transpose *ᵥ y)
  let e : ι → ZMod 2 := fun i ↦ if i ∈ I then 1 else 0
  have he_mul : M.transpose *ᵥ e = M.transpose *ᵥ y := by
    ext r
    calc (M.transpose *ᵥ e) r
        = ∑ i : ι, M i r * (if i ∈ I then (1 : ZMod 2) else 0) := by
          simp [e, Matrix.mulVec, dotProduct]
      _ = ∑ i ∈ I, M i r := by simp [mul_ite]
      _ = (∑ i ∈ I, M i) r := (Finset.sum_apply r I (fun i ↦ M i)).symm
      _ = (M.transpose *ᵥ y) r := by rw [hI_sum]
  have hc_mem : y - e ∈ C.euclideanDual := by
    rw [isParityCheckMatrix_iff_mem.mp hpc (y - e), Matrix.mulVec_sub, he_mul, sub_self]
  refine ⟨y - e, hc_mem, mem_hammingBall.mpr ?_⟩
  have hfilt : (Finset.univ.filter fun i : ι ↦ (y - e) i ≠ y i) = I := by
    ext i; simp [e, sub_eq_self]
  exact (congrArg Finset.card hfilt).trans_le hI_card

end ColumnGeneratorZMod2
end LinearCode

/-! ### 3. Depth-Bounded Adaptive Query Trees and Oracle Local-Decoder LCCs -/

/-- An adaptive oracle query decision tree of depth bound `r` querying coordinates in `ι` with
answers in `α` and returning an output in `β`. -/
inductive LocalQueryTree (ι α β : Type*) : ℕ → Type _
  /-- Immediately return an output value without making further oracle queries. -/
  | ret {k : ℕ} : β → LocalQueryTree ι α β k
  /-- Query coordinate `i : ι` and branch on the oracle answer in `α`. -/
  | query {k : ℕ} : ι → (α → LocalQueryTree ι α β k) → LocalQueryTree ι α β (k + 1)

namespace LocalQueryTree

/-- Evaluates a query decision tree `T` against an oracle word `y : ι → α`. -/
def eval {ι α β : Type*} {r : ℕ} : LocalQueryTree ι α β r → (ι → α) → β
  | .ret b, _ => b
  | .query j next, y => (next (y j)).eval y

@[simp, grind =]
theorem eval_ret {ι α β : Type*} {r : ℕ} (b : β) (y : ι → α) :
    (ret b : LocalQueryTree ι α β r).eval y = b := rfl

@[simp, grind =]
theorem eval_query {ι α β : Type*} {r : ℕ} (j : ι) (next : α → LocalQueryTree ι α β r)
    (y : ι → α) : (query j next).eval y = (next (y j)).eval y := rfl

/-- Queries each coordinate in `l : List ι` sequentially and returns `acc + (l.map y).sum`. -/
def sumList {ι α : Type*} [AddZeroClass α] : (l : List ι) → α → LocalQueryTree ι α α l.length
  | [], acc => .ret acc
  | j :: js, acc => .query j fun val ↦ sumList js (acc + val)

/-- Evaluating `sumList l acc` against `y` computes `acc + (l.map y).sum`. -/
theorem eval_sumList {ι α : Type*} [AddCommMonoid α] (l : List ι) (acc : α) (y : ι → α) :
    (sumList l acc).eval y = acc + (l.map y).sum := by
  induction l generalizing acc with
  | nil => simp [sumList]
  | cons j js ih =>
    simp only [sumList, eval_query, ih, List.map_cons, List.sum_cons]; rw [add_assoc]

end LocalQueryTree

namespace LinearCode

/-- Oracle local-decoder definition of a binary linear `(r, δ)`-locally correctable code: there
exists a family of randomized `r`-query decision trees `D : ι → PMF (LocalQueryTree ι (ZMod 2)
(ZMod 2) r)` such that for every received word `y`, codeword `c ∈ C`, and coordinate `i : ι` with
`(hammingDist y c : ℝ) ≤ δ * (Fintype.card ι : ℝ)`, `D i` outputs `c i` with probability at least
`2 / 3`. -/
def IsOracleLocallyCorrectable {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod 2) ι) (r : ℕ) (δ : ℝ) : Prop :=
  ∃ D : ι → PMF (LocalQueryTree ι (ZMod 2) (ZMod 2) r),
    ∀ (y : ι → ZMod 2), ∀ c ∈ C, ∀ (i : ι),
      (hammingDist y c : ℝ) ≤ δ * (Fintype.card ι : ℝ) →
        (2 / 3 : ENNReal) ≤ ((D i).map fun T ↦ T.eval y) (c i)

/-- Definitional expansion of `TauCeti.LinearCode.IsOracleLocallyCorrectable`. -/
theorem isOracleLocallyCorrectable_def {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod 2) ι) (r : ℕ) (δ : ℝ) :
    C.IsOracleLocallyCorrectable r δ =
      ∃ D : ι → PMF (LocalQueryTree ι (ZMod 2) (ZMod 2) r),
        ∀ (y : ι → ZMod 2), ∀ c ∈ C, ∀ (i : ι),
          (hammingDist y c : ℝ) ≤ δ * (Fintype.card ι : ℝ) →
            (2 / 3 : ENNReal) ≤ ((D i).map fun T ↦ T.eval y) (c i) := rfl

@[grind =]
theorem isOracleLocallyCorrectable_iff {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} {r : ℕ} {δ : ℝ} :
    C.IsOracleLocallyCorrectable r δ ↔
      ∃ D : ι → PMF (LocalQueryTree ι (ZMod 2) (ZMod 2) r),
        ∀ (y : ι → ZMod 2), ∀ c ∈ C, ∀ (i : ι),
          (hammingDist y c : ℝ) ≤ δ * (Fintype.card ι : ℝ) →
            (2 / 3 : ENNReal) ≤ ((D i).map fun T ↦ T.eval y) (c i) := Iff.rfl

end LinearCode
end TauCeti

/-! ### 4. Combinatorial Binary Linear `(r, δ)`-LCCs and Basis Invariance -/

namespace Matrix

/-- Combinatorial `(r, δ)`-local correctability of a binary matrix `M : Matrix ι ρ (ZMod 2)`: for
each coordinate `i : ι`, there is an `r`-uniform edge matching `H i` on `ι` of size at least
`δ * Fintype.card ι` such that every hyperedge `E ∈ (H i).edges` sums to row `M i`. -/
def IsLocallyCorrectableMatrix {ι ρ : Type*} [Fintype ι]
    (M : Matrix ι ρ (ZMod 2)) (r : ℕ) (δ : ℝ) : Prop :=
  ∃ H : ι → TauCeti.UniformHypergraph r ι,
    (∀ i, (H i).IsEdgeMatching) ∧
    (∀ i, δ * (Fintype.card ι : ℝ) ≤ ((H i).edges.card : ℝ)) ∧
    ∀ i, ∀ E ∈ (H i).edges, M i = ∑ a ∈ E, M a

/-- Definitional expansion of `Matrix.IsLocallyCorrectableMatrix`. -/
theorem isLocallyCorrectableMatrix_def {ι ρ : Type*} [Fintype ι]
    (M : Matrix ι ρ (ZMod 2)) (r : ℕ) (δ : ℝ) :
    M.IsLocallyCorrectableMatrix r δ =
      ∃ H : ι → TauCeti.UniformHypergraph r ι,
        (∀ i, (H i).IsEdgeMatching) ∧
        (∀ i, δ * (Fintype.card ι : ℝ) ≤ ((H i).edges.card : ℝ)) ∧
        ∀ i, ∀ E ∈ (H i).edges, M i = ∑ a ∈ E, M a := rfl

@[grind =]
theorem isLocallyCorrectableMatrix_iff {ι ρ : Type*} [Fintype ι]
    {M : Matrix ι ρ (ZMod 2)} {r : ℕ} {δ : ℝ} :
    M.IsLocallyCorrectableMatrix r δ ↔
      ∃ H : ι → TauCeti.UniformHypergraph r ι,
        (∀ i, (H i).IsEdgeMatching) ∧
        (∀ i, δ * (Fintype.card ι : ℝ) ≤ ((H i).edges.card : ℝ)) ∧
        ∀ i, ∀ E ∈ (H i).edges, M i = ∑ a ∈ E, M a := Iff.rfl

end Matrix

namespace TauCeti
namespace LinearCode

/-- Combinatorial definition of a binary linear `(r, δ)`-locally correctable code: `C` admits a
column generator matrix `M : Matrix ι (Fin k) (ZMod 2)` satisfying
`M.IsLocallyCorrectableMatrix r δ`. -/
def IsLocallyCorrectable {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod 2) ι) (r : ℕ) (δ : ℝ) : Prop :=
  ∃ (k : ℕ) (M : Matrix ι (Fin k) (ZMod 2)),
    C.IsColumnGeneratorMatrix M ∧ M.IsLocallyCorrectableMatrix r δ

/-- Definitional expansion of `TauCeti.LinearCode.IsLocallyCorrectable`. -/
theorem isLocallyCorrectable_def {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod 2) ι) (r : ℕ) (δ : ℝ) :
    C.IsLocallyCorrectable r δ =
      ∃ (k : ℕ) (M : Matrix ι (Fin k) (ZMod 2)),
        C.IsColumnGeneratorMatrix M ∧ M.IsLocallyCorrectableMatrix r δ := rfl

@[grind =]
theorem isLocallyCorrectable_iff {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} {r : ℕ} {δ : ℝ} :
    C.IsLocallyCorrectable r δ ↔
      ∃ (k : ℕ) (M : Matrix ι (Fin k) (ZMod 2)),
        C.IsColumnGeneratorMatrix M ∧ M.IsLocallyCorrectableMatrix r δ := Iff.rfl

private lemma isLocallyCorrectableMatrix_of_isColumnGeneratorMatrix
    {ι ρ₁ ρ₂ : Type*} [Fintype ι] [Fintype ρ₁] [Fintype ρ₂]
    {C : LinearCode (ZMod 2) ι} {M₁ : Matrix ι ρ₁ (ZMod 2)} {M₂ : Matrix ι ρ₂ (ZMod 2)}
    (hM₁ : C.IsColumnGeneratorMatrix M₁) (hM₂ : C.IsColumnGeneratorMatrix M₂)
    {r : ℕ} {δ : ℝ} (h : M₁.IsLocallyCorrectableMatrix r δ) :
    M₂.IsLocallyCorrectableMatrix r δ := by
  obtain ⟨φ, hφ⟩ := hM₁.exists_linearEquiv_rows_eq hM₂
  obtain ⟨H, hmatch, hcard, hsum⟩ := Matrix.isLocallyCorrectableMatrix_iff.mp h
  refine Matrix.isLocallyCorrectableMatrix_iff.mpr ⟨H, hmatch, hcard, fun i E hE ↦ ?_⟩
  rw [hφ i, hsum i E hE]
  exact (map_sum φ (fun a : ι ↦ M₁ a) E).trans (Finset.sum_congr rfl fun a _ ↦ (hφ a).symm)

/-- **Basis invariance of combinatorial local correctability**: any two column generator matrices
`M₁` and `M₂` of the same binary linear code `C` satisfy `M₁.IsLocallyCorrectableMatrix r δ` if and
only if `M₂.IsLocallyCorrectableMatrix r δ`. -/
theorem IsColumnGeneratorMatrix.isLocallyCorrectableMatrix_iff
    {ι ρ₁ ρ₂ : Type*} [Fintype ι] [Fintype ρ₁] [Fintype ρ₂]
    {C : LinearCode (ZMod 2) ι} {M₁ : Matrix ι ρ₁ (ZMod 2)} {M₂ : Matrix ι ρ₂ (ZMod 2)}
    (hM₁ : C.IsColumnGeneratorMatrix M₁) (hM₂ : C.IsColumnGeneratorMatrix M₂)
    {r : ℕ} {δ : ℝ} :
    M₁.IsLocallyCorrectableMatrix r δ ↔ M₂.IsLocallyCorrectableMatrix r δ :=
  ⟨isLocallyCorrectableMatrix_of_isColumnGeneratorMatrix hM₁ hM₂,
   isLocallyCorrectableMatrix_of_isColumnGeneratorMatrix hM₂ hM₁⟩

/-- Universal characterization of `IsLocallyCorrectable`: `C.IsLocallyCorrectable r δ` holds if and
only if every column generator matrix `M` of `C` satisfies `M.IsLocallyCorrectableMatrix r δ`. -/
theorem isLocallyCorrectable_iff_forall_isColumnGeneratorMatrix.{u, v}
    {ι : Type u} [Fintype ι] {C : LinearCode (ZMod 2) ι} {r : ℕ} {δ : ℝ} :
    C.IsLocallyCorrectable r δ ↔
      ∀ {ρ : Type v} [Fintype ρ] (M : Matrix ι ρ (ZMod 2)),
        C.IsColumnGeneratorMatrix M → M.IsLocallyCorrectableMatrix r δ := by
  constructor
  · rintro ⟨k, M₀, hM₀, hLCC⟩ ρ _ M hM
    exact (hM₀.isLocallyCorrectableMatrix_iff hM).mp hLCC
  · intro h
    obtain ⟨M₀, hM₀⟩ := exists_isColumnGeneratorMatrix C
    let M' : Matrix ι (ULift.{v} (Fin (Module.finrank (ZMod 2) C))) (ZMod 2) :=
      M₀.submatrix id ULift.down
    have hM' : C.IsColumnGeneratorMatrix M' := by
      refine ⟨?_, hM₀.2.comp ULift.down ULift.down_injective⟩
      rw [isGeneratorMatrix_def]
      refine le_antisymm (Matrix.generatedBy_le_iff.mpr fun r' ↦ ?_)
        (le_trans (le_of_eq ((isGeneratorMatrix_def C M₀.transpose).mp hM₀.1).symm)
          (Matrix.generatedBy_le_iff.mpr fun r₀ ↦ M'.transpose.row_mem_generatedBy (ULift.up r₀)))
      have hmem := M₀.transpose.row_mem_generatedBy r'.down
      rwa [(isGeneratorMatrix_def C M₀.transpose).mp hM₀.1] at hmem
    exact ⟨_, M₀, hM₀, (hM'.isLocallyCorrectableMatrix_iff hM₀).mp (h M' hM')⟩

/-- Any binary linear `(r, δ)`-locally correctable code on a nonempty finite coordinate type `ι`
with `0 < δ` has query locality at most the block length: `r ≤ Fintype.card ι`. -/
theorem IsLocallyCorrectable.le_card {ι : Type*} [Fintype ι] [Nonempty ι]
    {C : LinearCode (ZMod 2) ι} {r : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hC : C.IsLocallyCorrectable r δ) : r ≤ Fintype.card ι := by
  obtain ⟨_, _, -, hLCC⟩ := isLocallyCorrectable_iff.mp hC
  obtain ⟨H, -, hcard, -⟩ := Matrix.isLocallyCorrectableMatrix_iff.mp hLCC
  let i₀ : ι := Classical.arbitrary ι
  have hpos_real : (0 : ℝ) < ((H i₀).edges.card : ℝ) :=
    lt_of_lt_of_le (mul_pos hδ (Nat.cast_pos.mpr Fintype.card_pos)) (hcard i₀)
  obtain ⟨E, hE⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos_real)
  exact ((H i₀).edge_card E hE).symm.trans_le (Finset.card_le_univ E)

private lemma eval_cast_localQueryTree {ι α β : Type*} {k r : ℕ} (hk : k = r)
    (T : LocalQueryTree ι α β k) (y : ι → α) : (hk ▸ T).eval y = T.eval y := by
  subst hk; rfl

/-- **Combinatorial-to-oracle local correction**: every binary linear `(r, δ)`-locally correctable
code on a nonempty finite coordinate type `ι` with `0 < δ` is `(r, δ / 3)`-oracle locally
correctable via the uniform hyperedge-sum query decoder. -/
theorem IsLocallyCorrectable.isOracleLocallyCorrectable {ι : Type*} [Fintype ι] [Nonempty ι]
    {C : LinearCode (ZMod 2) ι} {r : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hC : C.IsLocallyCorrectable r δ) :
    C.IsOracleLocallyCorrectable r (δ / 3) := by
  classical
  obtain ⟨k, M, hM, hLCC⟩ := isLocallyCorrectable_iff.mp hC
  obtain ⟨H, hmatch, hcard, hsum_row⟩ := Matrix.isLocallyCorrectableMatrix_iff.mp hLCC
  have hS_pos : ∀ i : ι, 0 < (H i).edges.card := fun i ↦
    Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hδ (Nat.cast_pos.mpr Fintype.card_pos)) (hcard i))
  let treeOf : ∀ {E : Finset ι}, E.card = r → LocalQueryTree ι (ZMod 2) (ZMod 2) r :=
    fun {E} hE ↦ (E.length_toList.trans hE) ▸ LocalQueryTree.sumList E.toList 0
  have heval_treeOf : ∀ (E : Finset ι) (hE : E.card = r) (y : ι → ZMod 2),
      (treeOf hE).eval y = ∑ a ∈ E, y a := fun E hE y ↦ by
    dsimp only [treeOf]; rw [eval_cast_localQueryTree, LocalQueryTree.eval_sumList, zero_add]
    have hcoe : (E.toList.map y).sum = ((E.toList : Multiset ι).map y).sum := rfl
    rw [hcoe, Finset.coe_toList]; rfl
  have hunif_sum : ∀ i : ι, ∑ _e : ↥(H i).edges, (((H i).edges.card : ENNReal)⁻¹) = 1 := fun i ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (hS_pos i).ne') (ENNReal.natCast_ne_top _)
  let D : ι → PMF (LocalQueryTree ι (ZMod 2) (ZMod 2) r) := fun i ↦
    (PMF.ofFintype (fun _ : ↥(H i).edges ↦ (((H i).edges.card : ENNReal)⁻¹)) (hunif_sum i)).map
      fun e ↦ treeOf ((H i).edge_card e.1 e.2)
  refine isOracleLocallyCorrectable_iff.mpr ⟨D, fun y c hc i hdist ↦ ?_⟩
  let S : Finset (Finset ι) := (H i).edges
  have hc_sum : ∀ E ∈ S, c i = ∑ a ∈ E, c a := fun E hE ↦ by
    have hc_gen : c ∈ M.transpose.generatedBy := (isGeneratorMatrix_def C M.transpose).mp hM.1 ▸ hc
    obtain ⟨x, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc_gen
    have hcoord : ∀ j : ι, (x ᵥ* M.transpose) j = x ⬝ᵥ M j := fun j ↦ by
      simp [Matrix.vecMul_apply, dotProduct, Matrix.transpose_apply]
    rw [hcoord i, hsum_row i E hE]
    exact (dotProduct_sum x E (fun a : ι ↦ M a)).trans
      (Finset.sum_congr rfl fun a _ ↦ (hcoord a).symm)
  let Diff : Finset ι := Finset.univ.filter fun a ↦ y a ≠ c a
  let Good : Finset (Finset ι) := S.filter fun E ↦ Disjoint E Diff
  let Bad : Finset (Finset ι) := S.filter fun E ↦ ¬ Disjoint E Diff
  have hpart : Good.card + Bad.card = S.card := Finset.card_filter_add_card_filter_not _
  have hBad_le : Bad.card ≤ hammingDist y c := by
    have hdisj_bad : (Bad : Set (Finset ι)).PairwiseDisjoint fun E ↦ E ∩ Diff :=
      fun E₁ hE₁ E₂ hE₂ hne ↦ Disjoint.mono inf_le_left inf_le_left
        (UniformHypergraph.isEdgeMatching_iff.mp (hmatch i)
          (Finset.mem_filter.mp hE₁).1 (Finset.mem_filter.mp hE₂).1 hne)
    calc Bad.card = ∑ _E ∈ Bad, 1 := Finset.card_eq_sum_ones Bad
      _ ≤ ∑ E ∈ Bad, (E ∩ Diff).card := Finset.sum_le_sum fun E hE ↦
          Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp
            (Finset.mem_filter.mp hE).2)
      _ = (Bad.biUnion fun E ↦ E ∩ Diff).card := (Finset.card_biUnion hdisj_bad).symm
      _ ≤ Diff.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ inter_subset_right)
  have hBad_three : 3 * Bad.card ≤ S.card := by
    have hreal : (3 * Bad.card : ℝ) ≤ (S.card : ℝ) := by
      linarith [Nat.cast_le (α := ℝ).mpr hBad_le, hcard i]
    exact_mod_cast hreal
  have hGood_three : 2 * S.card ≤ 3 * Good.card := by omega
  have hpmf : ((D i).map fun T ↦ T.eval y) (c i) =
      ∑ E ∈ S, if c i = ∑ a ∈ E, y a then (S.card : ENNReal)⁻¹ else 0 := by
    dsimp only [D]; rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
    simp only [Function.comp_apply, PMF.ofFintype_apply, heval_treeOf]
    exact Finset.sum_coe_sort S fun E ↦ if c i = ∑ a ∈ E, y a then (S.card : ENNReal)⁻¹ else 0
  have hGood_le_sum : (Good.card : ENNReal) * (S.card : ENNReal)⁻¹ ≤
      ∑ E ∈ S, if c i = ∑ a ∈ E, y a then (S.card : ENNReal)⁻¹ else 0 := by
    rw [show (Good.card : ENNReal) * (S.card : ENNReal)⁻¹ = ∑ _E ∈ Good, (S.card : ENNReal)⁻¹ by
      rw [Finset.sum_const, nsmul_eq_mul]]
    refine le_trans (Finset.sum_congr rfl fun E hE ↦ ?_).le
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ S))
    have hyc : ∑ a ∈ E, y a = ∑ a ∈ E, c a := Finset.sum_congr rfl fun a ha ↦ by
      by_contra hne
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp hE).2 ha
        (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
    simp only [hyc, hc_sum E (Finset.mem_filter.mp hE).1, ↓reduceIte]
  rw [hpmf]; refine le_trans ?_ hGood_le_sum
  have hS0 : (S.card : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (hS_pos i).ne'
  have hStop : (S.card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h23 : (2 : ENNReal) * (S.card : ENNReal) ≤ 3 * (Good.card : ENNReal) := by
    exact_mod_cast hGood_three
  calc (2 / 3 : ENNReal)
      = (2 / 3 : ENNReal) * ((S.card : ENNReal) * (S.card : ENNReal)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hS0 hStop, mul_one]
    _ = ((3 : ENNReal)⁻¹ * (2 * (S.card : ENNReal))) * (S.card : ENNReal)⁻¹ := by
        rw [ENNReal.div_eq_inv_mul, ← mul_assoc, mul_assoc (3 : ENNReal)⁻¹ 2 (S.card : ENNReal)]
    _ ≤ ((3 : ENNReal)⁻¹ * (3 * (Good.card : ENNReal))) * (S.card : ENNReal)⁻¹ := by gcongr
    _ = (Good.card : ENNReal) * (S.card : ENNReal)⁻¹ := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]

end LinearCode
end TauCeti

/-! ### 5. Linear `(r, δ)`-LDCs over General Fields and Basis Dependence -/

namespace Matrix

/-- Normal-form definition of a linear `(r, δ)`-locally decodable matrix `M : Matrix ι ρ F`: for
each message coordinate `i : ρ`, there is an `r`-uniform edge matching `H i` on `ι` with at least
`δ * Fintype.card ι` hyperedges such that every hyperedge `E ∈ (H i).edges` expresses the standard
basis vector `Pi.single i 1` as a nonzero-scalar linear combination of rows of `M` in `E`. -/
def IsLocallyDecodable {F ι ρ : Type*} [Field F] [Fintype ι] [DecidableEq ρ]
    (M : Matrix ι ρ F) (r : ℕ) (δ : ℝ) : Prop :=
  ∃ H : ρ → TauCeti.UniformHypergraph r ι,
    (∀ i, (H i).IsEdgeMatching) ∧
    (∀ i, δ * (Fintype.card ι : ℝ) ≤ ((H i).edges.card : ℝ)) ∧
    ∀ i, ∀ E ∈ (H i).edges, ∃ α : ι → Fˣ, Pi.single i (1 : F) = ∑ a ∈ E, (α a : F) • M a

/-- Definitional expansion of `Matrix.IsLocallyDecodable`. -/
theorem isLocallyDecodable_def {F ι ρ : Type*} [Field F] [Fintype ι] [DecidableEq ρ]
    (M : Matrix ι ρ F) (r : ℕ) (δ : ℝ) :
    M.IsLocallyDecodable r δ =
      ∃ H : ρ → TauCeti.UniformHypergraph r ι,
        (∀ i, (H i).IsEdgeMatching) ∧
        (∀ i, δ * (Fintype.card ι : ℝ) ≤ ((H i).edges.card : ℝ)) ∧
        ∀ i, ∀ E ∈ (H i).edges,
          ∃ α : ι → Fˣ, Pi.single i (1 : F) = ∑ a ∈ E, (α a : F) • M a := rfl

@[grind =]
theorem isLocallyDecodable_iff {F ι ρ : Type*} [Field F] [Fintype ι] [DecidableEq ρ]
    {M : Matrix ι ρ F} {r : ℕ} {δ : ℝ} :
    M.IsLocallyDecodable r δ ↔
      ∃ H : ρ → TauCeti.UniformHypergraph r ι,
        (∀ i, (H i).IsEdgeMatching) ∧
        (∀ i, δ * (Fintype.card ι : ℝ) ≤ ((H i).edges.card : ℝ)) ∧
        ∀ i, ∀ E ∈ (H i).edges,
          ∃ α : ι → Fˣ, Pi.single i (1 : F) = ∑ a ∈ E, (α a : F) • M a := Iff.rfl

/-- Over `ZMod 2`, every unit scalar in `(ZMod 2)ˣ` equals `1`, simplifying `IsLocallyDecodable`
to unweighted hyperedge sums `Pi.single i 1 = ∑ a ∈ E, M a`. -/
theorem isLocallyDecodable_zmod_two_iff {ι ρ : Type*} [Fintype ι] [DecidableEq ρ]
    {M : Matrix ι ρ (ZMod 2)} {r : ℕ} {δ : ℝ} :
    M.IsLocallyDecodable r δ ↔
      ∃ H : ρ → TauCeti.UniformHypergraph r ι,
        (∀ i, (H i).IsEdgeMatching) ∧
        (∀ i, δ * (Fintype.card ι : ℝ) ≤ ((H i).edges.card : ℝ)) ∧
        ∀ i, ∀ E ∈ (H i).edges, Pi.single i (1 : ZMod 2) = ∑ a ∈ E, M a := by
  rw [isLocallyDecodable_iff]
  refine exists_congr fun H ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun i ↦ forall₂_congr fun E _ ↦ ?_
  constructor
  · rintro ⟨α, hα⟩; rw [hα]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hu : (α a : ZMod 2) = 1 :=
      (zmod2_eq_zero_or_one (α a : ZMod 2)).resolve_left (Units.ne_zero (α a))
    ext j; simp [hu]
  · intro hsum; refine ⟨fun _ ↦ 1, ?_⟩; rw [hsum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; ext j; simp

/-- Any `(r, δ)`-locally decodable matrix on nonempty coordinate types `ι` and `ρ` with `0 < δ`
satisfies `r ≤ Fintype.card ι`. -/
theorem IsLocallyDecodable.le_card {F ι ρ : Type*} [Field F] [Fintype ι] [DecidableEq ρ]
    [Nonempty ι] [Nonempty ρ] {M : Matrix ι ρ F} {r : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hM : M.IsLocallyDecodable r δ) : r ≤ Fintype.card ι := by
  obtain ⟨H, -, hcard, -⟩ := isLocallyDecodable_iff.mp hM
  let i₀ : ρ := Classical.arbitrary ρ
  have hpos_real : (0 : ℝ) < ((H i₀).edges.card : ℝ) :=
    lt_of_lt_of_le (mul_pos hδ (Nat.cast_pos.mpr Fintype.card_pos)) (hcard i₀)
  obtain ⟨E, hE⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos_real)
  exact ((H i₀).edge_card E hE).symm.trans_le (Finset.card_le_univ E)

/-- **Basis dependence of `Matrix.IsLocallyDecodable`**: there exist a `[4, 3]` binary linear code
`C : LinearCode (ZMod 2) (Fin 4)` and two column generator matrices `M₁` and `M₂` of `C` such that
`M₁.IsLocallyDecodable 2 (1 / 4)` holds while `M₂.IsLocallyDecodable 2 δ` fails for all `0 < δ`. -/
theorem exists_same_code_isLocallyDecodable_and_not_isLocallyDecodable :
    ∃ (C : TauCeti.LinearCode (ZMod 2) (Fin 4)) (M₁ M₂ : Matrix (Fin 4) (Fin 3) (ZMod 2)),
      C.IsColumnGeneratorMatrix M₁ ∧ C.IsColumnGeneratorMatrix M₂ ∧
      M₁.IsLocallyDecodable 2 (1 / 4) ∧ ∀ δ : ℝ, 0 < δ → ¬ M₂.IsLocallyDecodable 2 δ := by
  let M₁ : Matrix (Fin 4) (Fin 3) (ZMod 2) := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let M₂ : Matrix (Fin 4) (Fin 3) (ZMod 2) :=
    Matrix.of fun i j ↦ if i = 0 ∨ i.val = j.val then 1 else 0
  let C : TauCeti.LinearCode (ZMod 2) (Fin 4) := M₁.transpose.generatedBy
  have hli₁ : LinearIndependent (ZMod 2) M₁.col := by
    rw [Fintype.linearIndependent_iff]; intro a ha j
    fin_cases j
    · simpa [M₁, Finset.sum_apply, Matrix.col_apply, Pi.smul_apply, Fin.sum_univ_three] using
        congrFun ha 0
    · simpa [M₁, Finset.sum_apply, Matrix.col_apply, Pi.smul_apply, Fin.sum_univ_three] using
        congrFun ha 1
    · simpa [M₁, Finset.sum_apply, Matrix.col_apply, Pi.smul_apply, Fin.sum_univ_three] using
        congrFun ha 2
  have hli₂ : LinearIndependent (ZMod 2) M₂.col := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have h0 := congrFun ha 0; have h1 := congrFun ha 1; have h2 := congrFun ha 2
    simp only [M₂, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Finset.sum_apply,
      Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_three] at h0 h1 h2
    have ha1 : a 1 = 0 := by simpa using h1
    have ha2 : a 2 = 0 := by simpa using h2
    have ha0 : a 0 = 0 := by simpa [ha1, ha2] using h0
    intro j; fin_cases j <;> assumption
  have hgen₂ : C.IsGeneratorMatrix M₂.transpose := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def]; ext x
    rw [Matrix.mem_generatedBy_iff, Matrix.mem_generatedBy_iff]; constructor
    · rintro ⟨b, rfl⟩; refine ⟨fun j ↦ if j = 0 then b 0 + b 1 + b 2 else b j, ?_⟩
      ext i; fin_cases i <;> simp [M₁, M₂, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_three]
    · rintro ⟨a, rfl⟩; refine ⟨fun j ↦ if j = 0 then a 0 + a 1 + a 2 else a j, ?_⟩
      ext i; fin_cases i
      · suffices a 0 + a 1 + a 2 + a 1 + a 2 = a 0 by
          simpa [M₁, M₂, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_three] using this
        calc a 0 + a 1 + a 2 + a 1 + a 2
            = a 0 + (a 1 + a 1) + (a 2 + a 2) := by abel
          _ = a 0 := by rw [zmod2_add_self_eq_zero, zmod2_add_self_eq_zero, add_zero, add_zero]
      · simp [M₁, M₂, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_three]
      · simp [M₁, M₂, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_three]
      · simp [M₁, M₂, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_three]
  have hldc₁ : M₁.IsLocallyDecodable 2 (1 / 4) := by
    rw [isLocallyDecodable_zmod_two_iff]
    let edgeOf : Fin 3 → Finset (Fin 4) := fun j ↦ {⟨j.val, by omega⟩, 3}
    have hne : ∀ j : Fin 3, (⟨j.val, by omega⟩ : Fin 4) ≠ 3 := fun j heq ↦ by
      have hval := congrArg Fin.val heq; dsimp at hval; omega
    let H : Fin 3 → TauCeti.UniformHypergraph 2 (Fin 4) := fun j ↦
      ⟨{edgeOf j}, fun E hE ↦ by rw [Finset.mem_singleton.mp hE]; exact Finset.card_pair (hne j)⟩
    refine ⟨H, fun j ↦ ?_, fun j ↦ ?_, fun j E hE ↦ ?_⟩
    · rw [TauCeti.UniformHypergraph.isEdgeMatching_iff]; intro e₁ he₁ e₂ he₂ hne'
      exact absurd ((Finset.mem_singleton.mp he₁).trans (Finset.mem_singleton.mp he₂).symm) hne'
    · simp only [H, Finset.card_singleton, Fintype.card_fin]; norm_num
    · rw [Finset.mem_singleton.mp hE]; ext k
      rw [Finset.sum_apply k (edgeOf j) (fun a ↦ M₁ a), Finset.sum_pair (hne j)]
      fin_cases j <;> fin_cases k <;> simp [M₁]
  have hnldc₂ : ∀ δ : ℝ, 0 < δ → ¬ M₂.IsLocallyDecodable 2 δ := by
    intro δ hδ hldc
    obtain ⟨H, -, hcard, hsum⟩ := isLocallyDecodable_zmod_two_iff.mp hldc
    have hpos : 0 < (H 0).edges.card :=
      Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hδ (by simp)) (hcard 0))
    obtain ⟨E, hE⟩ := Finset.card_pos.mp hpos
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ((H 0).edge_card E hE)
    have hrow := hsum 0 {a, b} hE
    have hrow_at : ∀ k : Fin 3,
        (Pi.single (0 : Fin 3) (1 : ZMod 2) : Fin 3 → ZMod 2) k = M₂ a k + M₂ b k :=
      fun k ↦ (congrFun hrow k).trans
        ((Finset.sum_apply k {a, b} (fun x ↦ M₂ x)).trans (Finset.sum_pair hab))
    have h0 := hrow_at 0; have h1 := hrow_at 1; have h2 := hrow_at 2
    clear hE hrow hrow_at H hcard hsum hpos hldc hδ hldc₁ hgen₂ hli₂ hli₁ C
    dsimp only [M₂, Matrix.of_apply] at h0 h1 h2
    revert h0 h1 h2 hab; revert a b; decide
  exact ⟨C, M₁, M₂, ⟨Matrix.isGeneratorMatrix_generatedBy _, hli₁⟩, ⟨hgen₂, hli₂⟩, hldc₁, hnldc₂⟩

end Matrix

/-! ### 6. Domain-Authentic `[Nontrivial]` Binary Linear `(3, δ)`-LCC Witnesses -/

namespace TauCeti
namespace LinearCode

/-- Explicit `8 × 4` column generator matrix of the binary first-order Reed–Muller code on
`Fin 3 → ZMod 2`, whose row at `x` is `(1, x 0, x 1, x 2)`. -/
def affineRM3Matrix : Matrix (Fin 3 → ZMod 2) (Fin 4) (ZMod 2) :=
  Matrix.of fun x j ↦
    match j with
    | 0 => 1
    | 1 => x 0
    | 2 => x 1
    | 3 => x 2

/-- Definitional expansion of `TauCeti.LinearCode.affineRM3Matrix`. -/
theorem affineRM3Matrix_def :
    affineRM3Matrix = Matrix.of fun (x : Fin 3 → ZMod 2) (j : Fin 4) ↦
      match j with
      | 0 => 1
      | 1 => x 0
      | 2 => x 1
      | 3 => x 2 := rfl

@[simp, grind =]
theorem affineRM3Matrix_apply_zero (x : Fin 3 → ZMod 2) : affineRM3Matrix x 0 = 1 := rfl

@[simp, grind =]
theorem affineRM3Matrix_apply_one (x : Fin 3 → ZMod 2) : affineRM3Matrix x 1 = x 0 := rfl

@[simp, grind =]
theorem affineRM3Matrix_apply_two (x : Fin 3 → ZMod 2) : affineRM3Matrix x 2 = x 1 := rfl

@[simp, grind =]
theorem affineRM3Matrix_apply_three (x : Fin 3 → ZMod 2) : affineRM3Matrix x 3 = x 2 := rfl

/-- The `[8, 4]` binary first-order Reed–Muller (affine linear evaluation) code on
`Fin 3 → ZMod 2`, generated by the columns of `affineRM3Matrix`. -/
def affineRM3Code : LinearCode (ZMod 2) (Fin 3 → ZMod 2) :=
  affineRM3Matrix.transpose.generatedBy

/-- Definitional expansion of `TauCeti.LinearCode.affineRM3Code`. -/
theorem affineRM3Code_def : affineRM3Code = affineRM3Matrix.transpose.generatedBy := rfl

/-- **Positive `[Nontrivial]` witness for `IsColumnGeneratorMatrix`**: `affineRM3Matrix` is a
column generator matrix of `affineRM3Code`. -/
theorem isColumnGeneratorMatrix_affineRM3 :
    affineRM3Code.IsColumnGeneratorMatrix affineRM3Matrix := by
  refine ⟨Matrix.isGeneratorMatrix_generatedBy _, Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_⟩
  have evalAt (x : Fin 3 → ZMod 2) : c 0 + c 1 * x 0 + c 2 * x 1 + c 3 * x 2 = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Fin.sum_univ_four, add_assoc] using
      congrFun hc x
  have hc0 : c 0 = 0 := by simpa using evalAt 0
  have hc1 : c 1 = 0 := by simpa [hc0] using evalAt ![1, 0, 0]
  have hc2 : c 2 = 0 := by simpa [hc0] using evalAt ![0, 1, 0]
  have hc3 : c 3 = 0 := by simpa [hc0] using evalAt ![0, 0, 1]
  intro j; fin_cases j <;> assumption

/-- **Negative `[Nontrivial]` witness for `IsColumnGeneratorMatrix`**: the zero `8 × 4` matrix is
not a column generator matrix of `affineRM3Code`. -/
theorem not_isColumnGeneratorMatrix_affineRM3_zero :
    ¬ affineRM3Code.IsColumnGeneratorMatrix (0 : Matrix (Fin 3 → ZMod 2) (Fin 4) (ZMod 2)) :=
  fun h ↦ LinearIndependent.ne_zero (0 : Fin 4) h.2 rfl

/-- The `[8, 4]` affine evaluation code `affineRM3Code` has exact `ZMod 2`-dimension `4`. -/
@[simp]
theorem finrank_affineRM3Code : Module.finrank (ZMod 2) affineRM3Code = 4 := by
  rw [isColumnGeneratorMatrix_affineRM3.finrank_eq_card, Fintype.card_fin]

/-- `affineRM3Code` is a nontrivial `ZMod 2`-submodule of `(Fin 3 → ZMod 2) → ZMod 2`. -/
instance instNontrivialAffineRM3Code : Nontrivial affineRM3Code := by
  refine ⟨⟨0, affineRM3Code.zero_mem⟩, ⟨affineRM3Matrix.transpose.row 0, ?_⟩, fun heq ↦ ?_⟩
  · rw [affineRM3Code_def]; exact affineRM3Matrix.transpose.row_mem_generatedBy 0
  · have h0 := congrFun (congrArg Subtype.val heq) 0
    simp [Matrix.row_apply, Matrix.transpose_apply] at h0

/-- **Positive `[Nontrivial]` witness for `Matrix.IsLocallyCorrectableMatrix`**: `affineRM3Matrix`
is `(3, 1 / 8)`-locally correctable via the `2`-dimensional affine plane complements
`{u + ![1, 0, 0], u + ![0, 1, 0], u + ![1, 1, 0]}`. -/
theorem isLocallyCorrectableMatrix_affineRM3Matrix :
    affineRM3Matrix.IsLocallyCorrectableMatrix 3 (1 / 8) := by
  classical
  let d₁ : Fin 3 → ZMod 2 := ![1, 0, 0]
  let d₂ : Fin 3 → ZMod 2 := ![0, 1, 0]
  let d₃ : Fin 3 → ZMod 2 := ![1, 1, 0]
  have hd12 : d₁ ≠ d₂ := fun h ↦ by simpa [d₁, d₂] using congrFun h 0
  have hd13 : d₁ ≠ d₃ := fun h ↦ by simpa [d₁, d₃] using congrFun h 1
  have hd23 : d₂ ≠ d₃ := fun h ↦ by simpa [d₂, d₃] using congrFun h 0
  let edgeOf : (Fin 3 → ZMod 2) → Finset (Fin 3 → ZMod 2) := fun u ↦ {u + d₁, u + d₂, u + d₃}
  have hedge_card : ∀ u : Fin 3 → ZMod 2, (edgeOf u).card = 3 := fun u ↦ by
    have hnot1 : u + d₁ ∉ ({u + d₂, u + d₃} : Finset (Fin 3 → ZMod 2)) := by simp [hd12, hd13]
    rw [show edgeOf u = insert (u + d₁) {u + d₂, u + d₃} from rfl,
      Finset.card_insert_of_notMem hnot1, Finset.card_pair fun h ↦ hd23 (add_left_cancel h)]
  let H : (Fin 3 → ZMod 2) → UniformHypergraph 3 (Fin 3 → ZMod 2) := fun u ↦
    ⟨{edgeOf u}, fun E hE ↦ by rw [Finset.mem_singleton.mp hE]; exact hedge_card u⟩
  refine Matrix.isLocallyCorrectableMatrix_iff.mpr ⟨H, fun u ↦ ?_, fun u ↦ ?_, fun u E hE ↦ ?_⟩
  · rw [UniformHypergraph.isEdgeMatching_iff]; intro e₁ he₁ e₂ he₂ hne
    exact absurd ((Finset.mem_singleton.mp he₁).trans (Finset.mem_singleton.mp he₂).symm) hne
  · simp only [H, Finset.card_singleton, Fintype.card_pi, ZMod.card, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]; norm_num
  · rw [Finset.mem_singleton.mp hE]
    have hnot1 : u + d₁ ∉ ({u + d₂, u + d₃} : Finset (Fin 3 → ZMod 2)) := by simp [hd12, hd13]
    ext j
    rw [Finset.sum_apply j (edgeOf u) (fun a ↦ affineRM3Matrix a),
      show edgeOf u = insert (u + d₁) {u + d₂, u + d₃} from rfl, Finset.sum_insert hnot1,
      Finset.sum_pair fun h ↦ hd23 (add_left_cancel h)]
    have cancel3 (w : ZMod 2) : w + (w + w) = w := by rw [zmod2_add_self_eq_zero, add_zero]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl | rfl
    · change (1 : ZMod 2) = 1 + (1 + 1); decide
    · change u 0 = (u 0 + 1) + ((u 0 + 0) + (u 0 + 1))
      calc u 0 = (u 0 + (u 0 + u 0)) + ((1 : ZMod 2) + 1) := by
            rw [cancel3, zmod2_add_self_eq_zero, add_zero]
        _ = (u 0 + 1) + ((u 0 + 0) + (u 0 + 1)) := by abel
    · change u 1 = (u 1 + 0) + ((u 1 + 1) + (u 1 + 1))
      calc u 1 = (u 1 + (u 1 + u 1)) + ((1 : ZMod 2) + 1) := by
            rw [cancel3, zmod2_add_self_eq_zero, add_zero]
        _ = (u 1 + 0) + ((u 1 + 1) + (u 1 + 1)) := by abel
    · change u 2 = (u 2 + 0) + ((u 2 + 0) + (u 2 + 0)); rw [add_zero, cancel3]

/-- **Positive `[Nontrivial]` witness for `IsLocallyCorrectable`**: the `[8, 4]` binary first-order
Reed–Muller code `affineRM3Code` is `(3, 1 / 8)`-locally correctable. -/
theorem isLocallyCorrectable_affineRM3Code : affineRM3Code.IsLocallyCorrectable 3 (1 / 8) :=
  ⟨4, affineRM3Matrix, isColumnGeneratorMatrix_affineRM3,
    isLocallyCorrectableMatrix_affineRM3Matrix⟩

/-- **Positive `[Nontrivial]` witness for `IsOracleLocallyCorrectable`**: the `[8, 4]` binary
first-order Reed–Muller code `affineRM3Code` is `(3, 1 / 24)`-oracle locally correctable. -/
theorem isOracleLocallyCorrectable_affineRM3Code :
    affineRM3Code.IsOracleLocallyCorrectable 3 (1 / 24) := by
  have h := isLocallyCorrectable_affineRM3Code.isOracleLocallyCorrectable (by norm_num)
  norm_num at h; exact h

/-- **Negative `[Nontrivial]` witness for `Matrix.IsLocallyCorrectableMatrix`**: the `3 × 3`
identity matrix over `ZMod 2` is not `(3, δ)`-locally correctable for any `0 < δ`. -/
theorem not_isLocallyCorrectableMatrix_one_fin_three {δ : ℝ} (hδ : 0 < δ) :
    ¬ (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).IsLocallyCorrectableMatrix 3 δ := by
  intro hLCC
  obtain ⟨H, -, hcard, hsum⟩ := Matrix.isLocallyCorrectableMatrix_iff.mp hLCC
  have hpos : 0 < (H 0).edges.card :=
    Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hδ (by simp)) (hcard 0))
  obtain ⟨E, hE⟩ := Finset.card_pos.mp hpos
  have hE_univ : E = Finset.univ :=
    Finset.eq_univ_of_card E (((H 0).edge_card E hE).trans (Fintype.card_fin 3).symm)
  have h1 := congrFun (hE_univ ▸ hsum 0 E hE) 1
  rw [Finset.sum_apply 1 Finset.univ (fun a ↦ (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) a),
    Fin.sum_univ_three] at h1
  revert h1; decide

/-- **Negative `[Nontrivial]` witness for `IsLocallyCorrectable`**: the full ambient code
`⊤ : LinearCode (ZMod 2) (Fin 3)` is not `(3, δ)`-locally correctable for any `0 < δ`. -/
theorem not_isLocallyCorrectable_top_fin_three {δ : ℝ} (hδ : 0 < δ) :
    ¬ (⊤ : LinearCode (ZMod 2) (Fin 3)).IsLocallyCorrectable 3 δ := by
  intro hC
  have hcol : (⊤ : LinearCode (ZMod 2) (Fin 3)).IsColumnGeneratorMatrix
      (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) := by
    refine ⟨?_, Fintype.linearIndependent_iff.mpr fun a ha i ↦ ?_⟩
    · rw [isGeneratorMatrix_def, Matrix.transpose_one]
      exact top_unique fun x _ ↦ Matrix.mem_generatedBy_iff.mpr ⟨x, Matrix.vecMul_one x⟩
    · simpa [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Matrix.one_apply] using
        congrFun ha i
  exact not_isLocallyCorrectableMatrix_one_fin_three hδ
    (isLocallyCorrectable_iff_forall_isColumnGeneratorMatrix.mp hC _ hcol)

/-- **Negative `[Nontrivial]` witness for `IsOracleLocallyCorrectable`**: the full ambient code
`⊤ : LinearCode (ZMod 2) (Fin 3)` is not `(0, 0)`-oracle locally correctable. -/
theorem not_isOracleLocallyCorrectable_top_fin_three_zero :
    ¬ (⊤ : LinearCode (ZMod 2) (Fin 3)).IsOracleLocallyCorrectable 0 0 := by
  intro hC
  obtain ⟨D, hD⟩ := isOracleLocallyCorrectable_iff.mp hC
  have heval_const : ∀ (T : LocalQueryTree (Fin 3) (ZMod 2) (ZMod 2) 0)
      (y₁ y₂ : Fin 3 → ZMod 2), T.eval y₁ = T.eval y₂ := fun T _ _ ↦ by cases T; rfl
  let y₀ : Fin 3 → ZMod 2 := 0
  let y₁ : Fin 3 → ZMod 2 := fun _ ↦ 1
  have hmap_eq : ((D 0).map fun T ↦ T.eval y₁) = ((D 0).map fun T ↦ T.eval y₀) := by
    congr 1; ext T; exact heval_const T y₁ y₀
  let p : PMF (ZMod 2) := (D 0).map fun T ↦ T.eval y₀
  have hp0 : (2 / 3 : ENNReal) ≤ p 0 := by
    simpa [p, y₀] using hD y₀ y₀ Submodule.mem_top 0 (by simp)
  have hp1 : (2 / 3 : ENNReal) ≤ p 1 := by
    simpa [p, y₁, hmap_eq] using hD y₁ y₁ Submodule.mem_top 0 (by simp)
  have hsum : p 0 + p 1 = 1 := by
    have htsum := p.tsum_coe; rw [tsum_fintype] at htsum
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rwa [huniv, Finset.sum_pair (by decide)] at htsum
  have hge : (4 / 3 : ENNReal) ≤ 1 := calc
    (4 / 3 : ENNReal) = (2 / 3 : ENNReal) + (2 / 3 : ENNReal) := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_add]; norm_num
    _ ≤ p 0 + p 1 := add_le_add hp0 hp1
    _ = 1 := hsum
  have hlt : (1 : ENNReal) < (4 / 3 : ENNReal) := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by simp))]; norm_num
  exact hlt.not_ge hge

end LinearCode
end TauCeti
