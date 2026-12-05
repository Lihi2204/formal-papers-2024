module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han,
   "$r$-Minimal Codes with Respect to Rank Metric", arXiv:2408.15592 (v1),
   https://arxiv.org/abs/2408.15592, DOI:
   https://doi.org/10.1109/tit.2025.3585604. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.LinearizedGabidulin
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Rank Support, Dual Identities, Minimality, and Generalized Rank Weights

This module develops the foundational linear-algebraic infrastructure for rank-metric codes over an
arbitrary (possibly infinite) field extension $\mathbb{E}/\mathbb{F}$:

1. **Coordinate embedding and set-level Euclidean duals (`RankMetric.embedWord`,
   `euclideanDualSet`)**: the canonical $\mathbb{F}$-linear inclusion
   $\mathbb{F}^n \hookrightarrow \mathbb{E}^n$ and the Euclidean orthogonal complement
   $A^\bot \le_{\mathbb{E}} \mathbb{E}^s$ of an arbitrary subset $A \subseteq \mathbb{E}^s$.
2. **Coordinate-free rank support and rank weight (`_root_.RankMetric.rowSupport`,
   `RankMetric.rankSupport`, `RankMetric.rankWeight`)**: for $\alpha \in \mathbb{E}^n$,
   $\mathrm{rsupp}(\alpha) \le_{\mathbb{F}} \mathbb{F}^n$ is the canonical row support
   `_root_.RankMetric.rowSupport F E α`, provably agreeing with the row space of the coordinate
   matrix `_root_.RankMetric.basisCoordMatrix τ α` in any ordered $\mathbb{F}$-basis $\tau$ of
   $\mathbb{E}$ (`RankMetric.rowSupport_eq_generatedBy_basisCoordMatrix`); for
   $A \subseteq \mathbb{E}^n$, $\chi(A) = \bigsqcup_{\alpha \in A} \mathrm{rsupp}(\alpha)$ and
   $\mathrm{wt}(A) = \dim_{\mathbb{F}} \chi(A)$.
3. **Dual and generator-matrix identities (Lemma 2.1 & Corollary 2.1)**:
   * Lemma 2.1(1): $A^\bot \cap \mathbb{F}^n = \chi(A)^\bot$ and
     $\mathrm{wt}(A) = n - \dim_{\mathbb{F}}(A^\bot \cap \mathbb{F}^n)$
     (`RankMetric.comap_embedWord_euclideanDualSet`,
     `RankMetric.rankWeight_eq_sub_finrank_comap_euclideanDualSet`).
   * Lemma 2.1(2): for $G \in M_{k \times n}(\mathbb{E})$ with column evaluation map
     $\varphi(\theta) = G\theta^T$ (`RankMetric.colEvalMap`) and column span
     $U = \langle \mathrm{col}(G) \rangle_{\mathbb{F}}$,
     $\mathrm{ran}(\varphi) = U$, $\ker(\varphi) = C^\bot \cap \mathbb{F}^n$,
     $\mathrm{wt}(C) = \dim_{\mathbb{F}} U$,
     $\varphi^{-1}[B^\bot \cap U] = D^\bot \cap \mathbb{F}^n$,
     $\mathrm{wt}(D) = \dim_{\mathbb{F}} U - \dim_{\mathbb{F}}(B^\bot \cap U)$, and
     $\chi(Q) \le \chi(D) \iff B^\bot \cap U \le P^\bot$.
   * Corollary 2.1: for an $[n, k]$ code $C$ with generator matrix
     $G \in M_{k \times n}(\mathbb{E})$, $\mathrm{wt}(C) \le \dim_{\mathbb{F}} C$, with equality
     iff $U = \mathbb{E}^k$, in which case every subcode $D \le_{\mathbb{E}} C$ satisfies
     $\mathrm{wt}(D) = \dim_{\mathbb{F}} D$.
4. **$r$-Minimality and generalized rank weights (Definitions 2.1–2.2)**:
   `RankMetric.IsRankMinimalIn`, `RankMetric.IsRankMinimalCode`, and `RankMetric.genRankWeight`.

## Main declarations

* `RankMetric.embedWord`, `euclideanDualSet`: coordinate embedding and set Euclidean dual.
* `RankMetric.rowSupport_eq_generatedBy_basisCoordMatrix`, `RankMetric.rankSupport`,
  `RankMetric.rankWeight`: rank support and rank weight API built on `_root_.RankMetric.rowSupport`
  and `_root_.RankMetric.basisCoordMatrix`.
* `RankMetric.comap_embedWord_euclideanDualSet`,
  `RankMetric.rankWeight_eq_sub_finrank_comap_euclideanDualSet`, `RankMetric.colEvalMap`,
  `RankMetric.range_colEvalMap`, `RankMetric.ker_colEvalMap`, `RankMetric.rankWeight_generatedBy`,
  `RankMetric.comap_colEvalMap_euclideanDualSet_inf`, `RankMetric.rankWeight_image_vecMul`,
  `RankMetric.rankSupport_image_vecMul_le_iff`: Lemma 2.1 identities.
* `RankMetric.rankWeight_le_finrank`, `RankMetric.rankWeight_eq_finrank_iff_span_cols_eq_top`,
  `RankMetric.rankWeight_eq_finrank_subcode_of_rankWeight_eq_finrank`: Corollary 2.1.
* `RankMetric.IsRankMinimalIn`, `RankMetric.IsRankMinimalCode`, `RankMetric.isRankMinimalCode_one`,
  `RankMetric.isRankMinimalCode_zero`, `RankMetric.IsRankMinimalCode.mono_subcode`,
  `RankMetric.genRankWeight`, `RankMetric.genRankWeight_zero`, `RankMetric.genRankWeight_finrank`,
  `RankMetric.genRankWeight_le`, `RankMetric.le_genRankWeight_iff`,
  `RankMetric.exists_subcode_rankWeight_eq_genRankWeight`: Definitions 2.1–2.2.

## Source correspondence

* `main.tex`:
  * Section 2.1 (lines 139–215): Equations (2.1)–(2.3), Lemma 2.1, Corollary 2.1,
    Definitions 2.1–2.2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_15592

/-! ### Set-level Euclidean duals -/


section EuclideanDualSet

variable {E ι : Type*} [CommSemiring E] [Fintype ι]

/-- Set-level Euclidean dual `A^⊥` of a subset `A : Set (ι → E)`, defined as the Euclidean dual
of its `E`-linear span. -/
def euclideanDualSet (A : Set (ι → E)) : Submodule E (ι → E) :=
  (Submodule.span E A).euclideanDual

/-- Definitional expansion of `euclideanDualSet`. -/
theorem euclideanDualSet_def (A : Set (ι → E)) :
    euclideanDualSet A = (Submodule.span E A).euclideanDual :=
  rfl

/-- Membership characterization of `euclideanDualSet`: `β ∈ euclideanDualSet A` if and
only if `α ⬝ᵥ β = 0` for all `α ∈ A`. -/
@[simp, grind =]
theorem mem_euclideanDualSet {A : Set (ι → E)} {β : ι → E} :
    β ∈ euclideanDualSet A ↔ ∀ α ∈ A, α ⬝ᵥ β = 0 := by
  rw [euclideanDualSet_def, Submodule.mem_euclideanDual_span]

/-- On an `E`-submodule `C`, `euclideanDualSet (C : Set _)` equals `C.euclideanDual`. -/
@[simp]
theorem euclideanDualSet_coe (C : Submodule E (ι → E)) :
    euclideanDualSet (C : Set (ι → E)) = C.euclideanDual := by
  rw [euclideanDualSet_def, Submodule.span_eq]

/-- `euclideanDualSet` reverses set inclusion. -/
theorem euclideanDualSet_antitone {A B : Set (ι → E)} (h : A ⊆ B) :
    euclideanDualSet B ≤ euclideanDualSet A :=
  Submodule.euclideanDual_antitone (Submodule.span_mono h)

/-- The set Euclidean dual of the empty set is `⊤`. -/
@[simp]
theorem euclideanDualSet_empty : euclideanDualSet (∅ : Set (ι → E)) = ⊤ := by
  ext β; simp

/-- Passing to the `E`-linear span leaves `euclideanDualSet` unchanged. -/
theorem euclideanDualSet_span (A : Set (ι → E)) :
    euclideanDualSet (Submodule.span E A : Set (ι → E)) = euclideanDualSet A := by
  rw [euclideanDualSet_def, Submodule.span_eq, euclideanDualSet_def]

end EuclideanDualSet


/-! ### Coordinate embedding, rank support, and rank weight -/

namespace RankMetric

section EmbedWord

/-- Canonical `F`-linear inclusion `(Fin n → F) →ₗ[F] (Fin n → E)` induced by `algebraMap F E`. -/
def embedWord (F E : Type*) [CommSemiring F] [CommSemiring E] [Algebra F E] (n : ℕ) :
    (Fin n → F) →ₗ[F] (Fin n → E) where
  toFun v j := algebraMap F E (v j)
  map_add' u v := by ext j; simp
  map_smul' c v := by ext j; simp [Algebra.smul_def]

/-- Definitional expansion of `RankMetric.embedWord`. -/
theorem embedWord_def (F E : Type*) [CommSemiring F] [CommSemiring E] [Algebra F E] (n : ℕ)
    (v : Fin n → F) (j : Fin n) :
    embedWord F E n v j = algebraMap F E (v j) :=
  rfl

/-- Coordinate evaluation of `RankMetric.embedWord`. -/
@[simp, grind =]
theorem embedWord_apply {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E] {n : ℕ}
    (v : Fin n → F) (j : Fin n) :
    embedWord F E n v j = algebraMap F E (v j) :=
  rfl

/-- Over fields `F` and `E`, `RankMetric.embedWord F E n` is injective. -/
theorem embedWord_injective (F E : Type*) [Field F] [Field E] [Algebra F E] (n : ℕ) :
    Function.Injective (embedWord F E n) := by
  intro u v huv
  ext j
  exact (algebraMap F E).injective (congrFun huv j)

/-- Dot product compatibility for `RankMetric.embedWord`. -/
theorem dotProduct_embedWord {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E] {n : ℕ}
    (u v : Fin n → F) :
    embedWord F E n u ⬝ᵥ embedWord F E n v = algebraMap F E (u ⬝ᵥ v) := by
  simp [dotProduct, map_sum, map_mul]

/-- Dot product against an embedded word `embedWord F E n β` expands as a scalar combination. -/
theorem dotProduct_embedWord_eq_sum {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {n : ℕ} (α : Fin n → E) (β : Fin n → F) :
    α ⬝ᵥ embedWord F E n β = ∑ j : Fin n, β j • α j := by
  simp only [dotProduct, embedWord_apply, Algebra.smul_def, mul_comm]

end EmbedWord

section RowSupportAndBasisCoord

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}

/-- The row support of the zero vector is `⊥`. -/
theorem rowSupport_zero : _root_.RankMetric.rowSupport F E (0 : Fin n → E) = ⊥ := by
  ext v
  simp [_root_.RankMetric.mem_rowSupport_iff, funext_iff, eq_comm]

private lemma exists_linearMap_apply_ne_zero {x : E} (hx : x ≠ 0) :
    ∃ f : E →ₗ[F] F, f x ≠ 0 := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span F {x})
  have hmem : x ∈ Submodule.span F {x} := Submodule.subset_span rfl
  let g : Submodule.span F {x} →ₗ[F] F :=
    { toFun := fun y ↦ Classical.choose (Submodule.mem_span_singleton.mp y.2)
      map_add' := fun y₁ y₂ ↦ by
        have hy₁ := Classical.choose_spec (Submodule.mem_span_singleton.mp y₁.2)
        have hy₂ := Classical.choose_spec (Submodule.mem_span_singleton.mp y₂.2)
        have hy₁₂ := Classical.choose_spec (Submodule.mem_span_singleton.mp (y₁ + y₂).2)
        have hsum :
            (Classical.choose (Submodule.mem_span_singleton.mp (y₁ + y₂).2)) • x =
              (Classical.choose (Submodule.mem_span_singleton.mp y₁.2) +
                Classical.choose (Submodule.mem_span_singleton.mp y₂.2)) • x := by
          rw [add_smul, hy₁, hy₂]
          exact hy₁₂
        exact smul_left_injective F hx hsum
      map_smul' := fun c y ↦ by
        have hy := Classical.choose_spec (Submodule.mem_span_singleton.mp y.2)
        have hcy := Classical.choose_spec (Submodule.mem_span_singleton.mp (c • y).2)
        have hsm :
            (Classical.choose (Submodule.mem_span_singleton.mp (c • y).2)) • x =
              (c * Classical.choose (Submodule.mem_span_singleton.mp y.2)) • x := by
          rw [mul_smul, hy]
          exact hcy
        exact smul_left_injective F hx hsm }
  let f : E →ₗ[F] F := g.comp (Submodule.projectionOnto (Submodule.span F {x}) W hW)
  refine ⟨f, ?_⟩
  have hproj : Submodule.projectionOnto (Submodule.span F {x}) W hW x = ⟨x, hmem⟩ :=
    Submodule.projectionOnto_apply_left hW ⟨x, hmem⟩
  have hgx : g ⟨x, hmem⟩ = 1 := by
    have hspec := Classical.choose_spec (Submodule.mem_span_singleton.mp hmem)
    have h1 : Classical.choose (Submodule.mem_span_singleton.mp hmem) = 1 :=
      smul_left_injective F hx (by simpa only [one_smul] using hspec)
    exact h1
  simp [f, hproj, hgx]

/-- `_root_.RankMetric.rowSupport F E α = ⊥` if and only if `α = 0`. -/
theorem rowSupport_eq_bot_iff {α : Fin n → E} :
    _root_.RankMetric.rowSupport F E α = ⊥ ↔ α = 0 := by
  rw [← Submodule.finrank_eq_zero, ← _root_.RankMetric.rankWeight_eq_finrank_rowSupport,
    _root_.RankMetric.rankWeight_eq_zero_iff]

/-- Sum bound on word row supports: `rsupp(α + β) ≤ rsupp(α) ⊔ rsupp(β)`. -/
theorem rowSupport_add_le (α β : Fin n → E) :
    _root_.RankMetric.rowSupport F E (α + β) ≤
      _root_.RankMetric.rowSupport F E α ⊔ _root_.RankMetric.rowSupport F E β := by
  rintro v hv
  obtain ⟨φ, hφ⟩ := (_root_.RankMetric.mem_rowSupport_iff F E _ v).mp hv
  have h1 : (fun j ↦ φ (α j)) ∈ _root_.RankMetric.rowSupport F E α :=
    (_root_.RankMetric.mem_rowSupport_iff F E α _).mpr ⟨φ, fun _ ↦ rfl⟩
  have h2 : (fun j ↦ φ (β j)) ∈ _root_.RankMetric.rowSupport F E β :=
    (_root_.RankMetric.mem_rowSupport_iff F E β _).mpr ⟨φ, fun _ ↦ rfl⟩
  have heq : v = (fun j ↦ φ (α j)) + (fun j ↦ φ (β j)) := by
    ext j
    simpa only [Pi.add_apply, map_add] using (hφ j).symm
  rw [heq]
  exact Submodule.add_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)

/-- Scalar multiplication by `e : E` can only shrink `_root_.RankMetric.rowSupport`. -/
theorem rowSupport_smul_le (e : E) (α : Fin n → E) :
    _root_.RankMetric.rowSupport F E (e • α) ≤ _root_.RankMetric.rowSupport F E α := by
  rintro v hv
  obtain ⟨φ, hφ⟩ := (_root_.RankMetric.mem_rowSupport_iff F E _ v).mp hv
  let ψ : E →ₗ[F] F := φ.comp (LinearMap.mulLeft F e)
  refine (_root_.RankMetric.mem_rowSupport_iff F E α _).mpr ⟨ψ, fun j ↦ ?_⟩
  simpa [ψ] using hφ j

/-- Scalar multiplication by a nonzero element `e : E` preserves `_root_.RankMetric.rowSupport`. -/
theorem rowSupport_smul {e : E} (he : e ≠ 0) (α : Fin n → E) :
    _root_.RankMetric.rowSupport F E (e • α) = _root_.RankMetric.rowSupport F E α := by
  refine le_antisymm (rowSupport_smul_le e α) ?_
  calc _root_.RankMetric.rowSupport F E α
      = _root_.RankMetric.rowSupport F E (e⁻¹ • (e • α)) := by rw [inv_smul_smul₀ he]
    _ ≤ _root_.RankMetric.rowSupport F E (e • α) := rowSupport_smul_le e⁻¹ (e • α)

/-- Reconstruction identity `α j = ∑ i, _root_.RankMetric.basisCoordMatrix τ α i j • τ i`. -/
theorem basis_sum_basisCoordMatrix {m : ℕ} (τ : Module.Basis (Fin m) F E) (α : Fin n → E)
    (j : Fin n) :
    ∑ i : Fin m, _root_.RankMetric.basisCoordMatrix τ α i j • τ i = α j := by
  simp [_root_.RankMetric.basisCoordMatrix_apply]

/-- Uniqueness of the coordinate matrix `M` satisfying `∀ j, ∑ i, M i j • τ i = α j`. -/
theorem existsUnique_matrix_eq_basis_sum {m : ℕ} (τ : Module.Basis (Fin m) F E)
    (α : Fin n → E) :
    ∃! M : Matrix (Fin m) (Fin n) F, ∀ j : Fin n, ∑ i : Fin m, M i j • τ i = α j := by
  refine ⟨_root_.RankMetric.basisCoordMatrix τ α, basis_sum_basisCoordMatrix τ α, fun M hM ↦ ?_⟩
  ext i j
  have hrepr := congrArg (fun x ↦ τ.repr x i) (hM j)
  rw [map_sum] at hrepr
  simpa [τ.repr_self, Finsupp.single_apply] using hrepr

/-- Basis independence of `_root_.RankMetric.rowSupport`: in any ordered basis
`τ : Module.Basis (Fin m) F E`, `_root_.RankMetric.rowSupport F E α` equals the row space
`(_root_.RankMetric.basisCoordMatrix τ α).generatedBy`. -/
theorem rowSupport_eq_generatedBy_basisCoordMatrix {m : ℕ}
    (τ : Module.Basis (Fin m) F E) (α : Fin n → E) :
    _root_.RankMetric.rowSupport F E α = (_root_.RankMetric.basisCoordMatrix τ α).generatedBy := by
  rw [Matrix.generatedBy_def]
  exact _root_.RankMetric.rowSupport_eq_range_vecMulLinear F E τ α

/-- `Module.finrank F (_root_.RankMetric.rowSupport F E α) ≤ n`. -/
theorem finrank_rowSupport_le_length (α : Fin n → E) :
    Module.finrank F (_root_.RankMetric.rowSupport F E α) ≤ n :=
  (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun F)

/-- If `[FiniteDimensional F E]`, then
`Module.finrank F (_root_.RankMetric.rowSupport F E α) ≤ Module.finrank F E`. -/
theorem finrank_rowSupport_le_finrank [FiniteDimensional F E] (α : Fin n → E) :
    Module.finrank F (_root_.RankMetric.rowSupport F E α) ≤ Module.finrank F E := by
  rw [← _root_.RankMetric.rankWeight_eq_finrank_rowSupport]
  exact _root_.RankMetric.rankWeight_le_finrank F E α

end RowSupportAndBasisCoord

section RankSupportAndWeightDefs

/-- The rank support `χ(A) ≤_F F^n` of a subset `A : Set (Fin n → E)`, defined as the `F`-span
of `⋃ α ∈ A, _root_.RankMetric.rowSupport F E α`. -/
noncomputable def rankSupport (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (A : Set (Fin n → E)) : Submodule F (Fin n → F) :=
  ⨆ α ∈ A, _root_.RankMetric.rowSupport F E α

/-- Definitional expansion of `RankMetric.rankSupport`. -/
theorem rankSupport_def (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (A : Set (Fin n → E)) :
    rankSupport F A = ⨆ α ∈ A, _root_.RankMetric.rowSupport F E α :=
  rfl

/-- The rank support weight `wt(A) := dim_F χ(A)` of a subset `A : Set (Fin n → E)`. -/
noncomputable def rankWeight (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (A : Set (Fin n → E)) : ℕ :=
  Module.finrank F (rankSupport F A)

/-- Definitional expansion of `RankMetric.rankWeight`. -/
theorem rankWeight_def (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (A : Set (Fin n → E)) :
    rankWeight F A = Module.finrank F (rankSupport F A) :=
  rfl

end RankSupportAndWeightDefs

section RankSupportAndWeightProps

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}

/-- `rankSupport F A` equals
`Submodule.span F (⋃ α ∈ A, (_root_.RankMetric.rowSupport F E α : Set _))`. -/
theorem rankSupport_eq_span (A : Set (Fin n → E)) :
    rankSupport F A =
      Submodule.span F (⋃ α ∈ A, (_root_.RankMetric.rowSupport F E α : Set (Fin n → F))) := by
  rw [rankSupport_def, Submodule.span_iUnion₂]
  refine iSup_congr fun α ↦ iSup_congr fun _ ↦ ?_
  exact (Submodule.span_eq (_root_.RankMetric.rowSupport F E α)).symm

/-- Order characterization of `rankSupport F A ≤ U`. -/
theorem rankSupport_le_iff {A : Set (Fin n → E)} {U : Submodule F (Fin n → F)} :
    rankSupport F A ≤ U ↔ ∀ α ∈ A, _root_.RankMetric.rowSupport F E α ≤ U := by
  rw [rankSupport_def, iSup₂_le_iff]

/-- Every `α ∈ A` has `_root_.RankMetric.rowSupport F E α ≤ rankSupport F A`. -/
theorem rowSupport_le_rankSupport {A : Set (Fin n → E)} {α : Fin n → E} (hα : α ∈ A) :
    _root_.RankMetric.rowSupport F E α ≤ rankSupport F A :=
  rankSupport_le_iff.mp le_rfl α hα

/-- Monotonicity of `RankMetric.rankSupport` with respect to set inclusion. -/
theorem rankSupport_mono {A B : Set (Fin n → E)} (hAB : A ⊆ B) :
    rankSupport F A ≤ rankSupport F B :=
  rankSupport_le_iff.mpr fun _ hα ↦ rowSupport_le_rankSupport (hAB hα)

/-- The rank support of the empty set is `⊥`. -/
@[simp]
theorem rankSupport_empty : rankSupport F (∅ : Set (Fin n → E)) = ⊥ := by
  rw [rankSupport_def]; simp

/-- The rank support of `⊥ : Submodule E (Fin n → E)` is `⊥`. -/
theorem rankSupport_bot : rankSupport F ((⊥ : Submodule E (Fin n → E)) : Set (Fin n → E)) = ⊥ := by
  rw [le_bot_iff.symm]
  exact rankSupport_le_iff.mpr fun α hα ↦ by
    rw [SetLike.mem_coe, Submodule.mem_bot] at hα
    rw [hα, rowSupport_zero]

/-- The rank support of a singleton `{α}` equals `_root_.RankMetric.rowSupport F E α`. -/
@[simp]
theorem rankSupport_singleton (α : Fin n → E) :
    rankSupport F ({α} : Set (Fin n → E)) = _root_.RankMetric.rowSupport F E α := by
  rw [rankSupport_def]; simp

/-- Union law for `RankMetric.rankSupport`. -/
theorem rankSupport_union (A B : Set (Fin n → E)) :
    rankSupport F (A ∪ B) = rankSupport F A ⊔ rankSupport F B := by
  refine le_antisymm ?_ (sup_le (rankSupport_mono Set.subset_union_left)
    (rankSupport_mono Set.subset_union_right))
  rw [rankSupport_le_iff]
  rintro α (hα | hα)
  · exact (rowSupport_le_rankSupport hα).trans le_sup_left
  · exact (rowSupport_le_rankSupport hα).trans le_sup_right

/-- Passing to the `E`-linear span leaves `RankMetric.rankSupport` unchanged. -/
@[simp]
theorem rankSupport_span (A : Set (Fin n → E)) :
    rankSupport F (Submodule.span E A : Set (Fin n → E)) = rankSupport F A := by
  refine le_antisymm ?_ (rankSupport_mono Submodule.subset_span)
  rw [rankSupport_le_iff]
  intro α hα
  rw [SetLike.mem_coe] at hα
  induction hα using Submodule.span_induction with
  | mem x hx => exact rowSupport_le_rankSupport hx
  | zero => rw [rowSupport_zero]; exact bot_le
  | add x y _ _ hx hy => exact (rowSupport_add_le x y).trans (sup_le hx hy)
  | smul e x _ hx => exact (rowSupport_smul_le e x).trans hx

/-- Rank support of a matrix-generated code equals the rank support of its rows. -/
theorem rankSupport_generatedBy {k : ℕ} (G : Matrix (Fin k) (Fin n) E) :
    rankSupport F (G.generatedBy : Set (Fin n → E)) = rankSupport F (Set.range G.row) := by
  rw [Matrix.generatedBy_eq_span_rows, rankSupport_span]

/-- Monotonicity of `RankMetric.rankWeight` under set inclusion. -/
theorem rankWeight_mono {A B : Set (Fin n → E)} (hAB : A ⊆ B) :
    rankWeight F A ≤ rankWeight F B :=
  Submodule.finrank_mono (rankSupport_mono hAB)

/-- The rank weight of any subset of `Fin n → E` is at most `n`. -/
theorem rankWeight_le_length (A : Set (Fin n → E)) : rankWeight F A ≤ n :=
  (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun F)

/-- The rank weight of the empty set is `0`. -/
@[simp]
theorem rankWeight_empty : rankWeight F (∅ : Set (Fin n → E)) = 0 := by
  rw [rankWeight_def, rankSupport_empty, finrank_bot]

/-- The rank weight of the zero code `⊥` is `0`. -/
theorem rankWeight_bot : rankWeight F ((⊥ : Submodule E (Fin n → E)) : Set (Fin n → E)) = 0 := by
  rw [rankWeight_def, rankSupport_bot, finrank_bot]

/-- Passing to the `E`-linear span leaves `RankMetric.rankWeight` unchanged. -/
@[simp]
theorem rankWeight_span (A : Set (Fin n → E)) :
    rankWeight F (Submodule.span E A : Set (Fin n → E)) = rankWeight F A := by
  rw [rankWeight_def, rankSupport_span, rankWeight_def]

/-- `rankWeight F A = 0` if and only if every element of `A` is `0`. -/
theorem rankWeight_eq_zero_iff {A : Set (Fin n → E)} :
    rankWeight F A = 0 ↔ ∀ α ∈ A, α = 0 := by
  rw [rankWeight_def, Submodule.finrank_eq_zero, ← le_bot_iff, rankSupport_le_iff]
  refine forall₂_congr fun α _ ↦ ?_
  rw [le_bot_iff, rowSupport_eq_bot_iff]

end RankSupportAndWeightProps

/-! ### Lemma 2.1 and Corollary 2.1 -/

section Lemma21Part1

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {k n : ℕ}

/-- For any `A : Set (Fin n → E)`, the `F^n`-intersection of `A^⊥` equals the Euclidean dual of
`χ(A)` in `Fin n → F`. -/
theorem comap_embedWord_euclideanDualSet (A : Set (Fin n → E)) :
    ((euclideanDualSet A).restrictScalars F).comap (embedWord F E n) =
      (rankSupport F A).euclideanDual := by
  ext β
  simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, mem_euclideanDualSet,
    Submodule.mem_euclideanDual, dotProduct_embedWord_eq_sum]
  constructor
  · intro h x hx
    rw [rankSupport_eq_span] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rw [Set.mem_iUnion₂] at hy
      obtain ⟨α, hαA, hyα⟩ := hy
      obtain ⟨f, hf⟩ := (_root_.RankMetric.mem_rowSupport_iff F E α _).mp hyα
      have hy_eq : y = fun j ↦ f (α j) := funext fun j ↦ (hf j).symm
      have hdot : (fun j ↦ f (α j)) ⬝ᵥ β = f (∑ j : Fin n, β j • α j) := by
        simp [dotProduct, map_sum, mul_comm]
      rw [hy_eq, hdot, h α hαA, map_zero]
    | zero => simp
    | add x y _ _ hx hy => simp [add_dotProduct, hx, hy]
    | smul c x _ hx => simp [smul_dotProduct, hx]
  · intro h α hαA
    by_contra hne
    obtain ⟨f, hf⟩ := exists_linearMap_apply_ne_zero (F := F) hne
    have hmem : (fun j ↦ f (α j)) ∈ rankSupport F A :=
      rowSupport_le_rankSupport hαA
        ((_root_.RankMetric.mem_rowSupport_iff F E α _).mpr ⟨f, fun _ ↦ rfl⟩)
    have h0 := h _ hmem
    have hdot : (fun j ↦ f (α j)) ⬝ᵥ β = f (∑ j : Fin n, β j • α j) := by
      simp [dotProduct, map_sum, mul_comm]
    exact hf (hdot ▸ h0)

/-- Submodule specialization of `comap_embedWord_euclideanDualSet`. -/
theorem comap_embedWord_euclideanDual (C : Submodule E (Fin n → E)) :
    (C.euclideanDual.restrictScalars F).comap (embedWord F E n) =
      (rankSupport F (C : Set (Fin n → E))).euclideanDual := by
  simpa using comap_embedWord_euclideanDualSet (F := F) (C : Set (Fin n → E))

/-- For any `A : Set (Fin n → E)`, `rankWeight F A` equals
`n - Module.finrank F (((euclideanDualSet A).restrictScalars F).comap
  (embedWord F E n))`. -/
theorem rankWeight_eq_sub_finrank_comap_euclideanDualSet (A : Set (Fin n → E)) :
    rankWeight F A =
      n - Module.finrank F
        (((euclideanDualSet A).restrictScalars F).comap (embedWord F E n)) := by
  have hsum := Submodule.finrank_add_finrank_euclideanDual (rankSupport F A)
  rw [Fintype.card_fin] at hsum
  rw [rankWeight_def, comap_embedWord_euclideanDualSet]
  omega

end Lemma21Part1

section ColEvalMapDef

/-- The `F`-linear column evaluation map `φ : (Fin n → F) →ₗ[F] (Fin k → E)` sending
`θ ↦ Matrix.mulVec G (embedWord F E n θ)`. -/
def colEvalMap (F : Type*) {E : Type*} [CommSemiring F] [CommSemiring E]
    [Algebra F E] {k n : ℕ} (G : Matrix (Fin k) (Fin n) E) :
    (Fin n → F) →ₗ[F] (Fin k → E) :=
  (G.mulVecLin.restrictScalars F).comp (embedWord F E n)

/-- Definitional expansion of `RankMetric.colEvalMap`. -/
theorem colEvalMap_def (F : Type*) {E : Type*} [CommSemiring F] [CommSemiring E]
    [Algebra F E] {k n : ℕ} (G : Matrix (Fin k) (Fin n) E) :
    colEvalMap F G = (G.mulVecLin.restrictScalars F).comp (embedWord F E n) :=
  rfl

/-- Application formula `colEvalMap F G θ = Matrix.mulVec G (embedWord F E n θ)`. -/
@[simp, grind =]
theorem colEvalMap_apply (F : Type*) {E : Type*} [CommSemiring F] [CommSemiring E]
    [Algebra F E] {k n : ℕ} (G : Matrix (Fin k) (Fin n) E) (θ : Fin n → F) :
    colEvalMap F G θ = Matrix.mulVec G (embedWord F E n θ) :=
  rfl

end ColEvalMapDef

section Lemma21Part2

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {k n : ℕ}

/-- `LinearMap.range (colEvalMap F G)` equals the `F`-span of the columns of `G`. -/
theorem range_colEvalMap (G : Matrix (Fin k) (Fin n) E) :
    LinearMap.range (colEvalMap F G) = Submodule.span F (Set.range G.col) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨θ, rfl⟩
    have hsum : colEvalMap F G θ = ∑ j : Fin n, θ j • G.col j := by
      ext i
      simp only [colEvalMap_apply, Matrix.mulVec, dotProduct, embedWord_apply,
        Finset.sum_apply, Pi.smul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, mul_comm]
      rfl
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j (1 : F), ?_⟩
    ext i
    simp [colEvalMap_apply, Matrix.mulVec, dotProduct, Matrix.col, Pi.single_apply]

/-- `LinearMap.ker (colEvalMap F G)` equals `G.generatedBy^⊥ ∩ F^n`. -/
theorem ker_colEvalMap (G : Matrix (Fin k) (Fin n) E) :
    LinearMap.ker (colEvalMap F G) =
      (G.generatedBy.euclideanDual.restrictScalars F).comap (embedWord F E n) := by
  ext θ
  rw [LinearMap.mem_ker, colEvalMap_apply, Submodule.mem_comap,
    Submodule.restrictScalars_mem, ← Matrix.mem_checkedBy_iff,
    Matrix.checkedBy_eq_orthogonal_generatedBy, LinearMap.BilinForm.mem_orthogonal_iff,
    Submodule.mem_euclideanDual]
  simp only [dotProductBilin_apply_apply]

/-- `rankWeight F G.generatedBy` equals `Module.finrank F (Submodule.span F (Set.range G.col))`. -/
theorem rankWeight_generatedBy (G : Matrix (Fin k) (Fin n) E) :
    rankWeight F (G.generatedBy : Set (Fin n → E)) =
      Module.finrank F (Submodule.span F (Set.range G.col)) := by
  have h1 := rankWeight_eq_sub_finrank_comap_euclideanDualSet
    (F := F) (G.generatedBy : Set (Fin n → E))
  rw [euclideanDualSet_coe, ← ker_colEvalMap] at h1
  have hrn := (colEvalMap F G).finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun F, range_colEvalMap] at hrn
  omega

/-- Submodule preimage identity `φ⁻¹[B^⊥ ∩ U] = D^⊥ ∩ F^n`. -/
theorem comap_colEvalMap_euclideanDualSet_inf (G : Matrix (Fin k) (Fin n) E) (B : Set (Fin k → E)) :
    ((euclideanDualSet B).restrictScalars F ⊓
        Submodule.span F (Set.range G.col)).comap (colEvalMap F G) =
      ((euclideanDualSet
        ((fun γ : Fin k → E ↦ Matrix.vecMul γ G) '' B)).restrictScalars F).comap
        (embedWord F E n) := by
  ext θ
  simp only [Submodule.mem_comap, Submodule.mem_inf, Submodule.restrictScalars_mem,
    mem_euclideanDualSet, colEvalMap_apply, Set.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  have hmemU : Matrix.mulVec G (embedWord F E n θ) ∈ Submodule.span F (Set.range G.col) := by
    rw [← range_colEvalMap]
    exact ⟨θ, rfl⟩
  simp only [hmemU, and_true]
  refine forall₂_congr fun γ _ ↦ ?_
  rw [Matrix.dotProduct_mulVec]

/-- Set-level preimage form of `comap_colEvalMap_euclideanDualSet_inf`. -/
theorem preimage_colEvalMap_euclideanDualSet_inter (G : Matrix (Fin k) (Fin n) E)
    (B : Set (Fin k → E)) :
    (colEvalMap F G) ⁻¹'
        ((euclideanDualSet B : Set (Fin k → E)) ∩
          (Submodule.span F (Set.range G.col) : Set (Fin k → E))) =
      (((euclideanDualSet
        ((fun γ : Fin k → E ↦ Matrix.vecMul γ G) '' B)).restrictScalars F).comap
        (embedWord F E n) : Set (Fin n → F)) := by
  ext θ
  simp only [Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe]
  rw [← Submodule.restrictScalars_mem F (euclideanDualSet B), ← Submodule.mem_inf,
    ← Submodule.mem_comap, comap_colEvalMap_euclideanDualSet_inf]

private lemma finrank_comap_eq_finrank_ker_add {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module F V₁] [FiniteDimensional F V₁] [AddCommGroup V₂] [Module F V₂]
    (φ : V₁ →ₗ[F] V₂) {K : Submodule F V₂} (hK : K ≤ LinearMap.range φ) :
    Module.finrank F (K.comap φ) = Module.finrank F (LinearMap.ker φ) + Module.finrank F K := by
  let ψ : K.comap φ →ₗ[F] K := (φ.domRestrict (K.comap φ)).codRestrict K fun x ↦ x.2
  have hsurj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨x, hx⟩ := hK y.2
    exact ⟨⟨x, by simp [hx, y.2]⟩, Subtype.ext hx⟩
  have hrn := ψ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
  let e : LinearMap.ker ψ ≃ₗ[F] LinearMap.ker φ :=
    { toFun := fun x ↦ ⟨x.1.1, by have h := congrArg Subtype.val x.2; exact h⟩
      invFun := fun x ↦ ⟨⟨x.1, by simp⟩, Subtype.ext x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← hrn, e.finrank_eq, add_comm]

/-- Rank-weight formula `wt(D) = dim_F U - dim_F(B^⊥ ∩ U)` for `D = {γ G | γ ∈ B}`. -/
theorem rankWeight_image_vecMul (G : Matrix (Fin k) (Fin n) E) (B : Set (Fin k → E)) :
    rankWeight F ((fun γ : Fin k → E ↦ Matrix.vecMul γ G) '' B) =
      Module.finrank F (Submodule.span F (Set.range G.col)) -
        Module.finrank F
          ↥((euclideanDualSet B).restrictScalars F ⊓
            Submodule.span F (Set.range G.col)) := by
  rw [rankWeight_eq_sub_finrank_comap_euclideanDualSet, ← comap_colEvalMap_euclideanDualSet_inf]
  have hcomap := finrank_comap_eq_finrank_ker_add (colEvalMap F G)
    (K := (euclideanDualSet B).restrictScalars F ⊓ Submodule.span F (Set.range G.col))
    (by rw [range_colEvalMap]; exact inf_le_right)
  have hrn := (colEvalMap F G).finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun F, range_colEvalMap] at hrn
  omega

/-- Support containment equivalence `χ(Q) ≤ χ(D) ↔ B^⊥ ∩ U ≤ P^⊥` for images under
`vecMul · G`. -/
theorem rankSupport_image_vecMul_le_iff (G : Matrix (Fin k) (Fin n) E) (B P : Set (Fin k → E)) :
    rankSupport F ((fun γ : Fin k → E ↦ Matrix.vecMul γ G) '' P) ≤
        rankSupport F ((fun γ : Fin k → E ↦ Matrix.vecMul γ G) '' B) ↔
      (euclideanDualSet B).restrictScalars F ⊓ Submodule.span F (Set.range G.col) ≤
        (euclideanDualSet P).restrictScalars F := by
  set U := Submodule.span F (Set.range G.col)
  rw [← Submodule.euclideanDual_le_euclideanDual_iff, ← comap_embedWord_euclideanDualSet,
    ← comap_embedWord_euclideanDualSet, ← comap_colEvalMap_euclideanDualSet_inf,
    ← comap_colEvalMap_euclideanDualSet_inf]
  constructor
  · intro h x ⟨hxB, hxU⟩
    have hxU' : x ∈ LinearMap.range (colEvalMap F G) := range_colEvalMap (F := F) G ▸ hxU
    obtain ⟨θ, rfl⟩ := hxU'
    have hmem : θ ∈ ((euclideanDualSet B).restrictScalars F ⊓ U).comap (colEvalMap F G) :=
      ⟨hxB, hxU⟩
    exact (h hmem).1
  · intro h θ ⟨hxB, hxU⟩
    exact ⟨h ⟨hxB, hxU⟩, hxU⟩

/-- Submodule-valued version of `rankWeight_image_vecMul`. -/
theorem rankWeight_map_vecMulLinear (G : Matrix (Fin k) (Fin n) E) (B : Submodule E (Fin k → E)) :
    rankWeight F ((B.map G.vecMulLinear : Submodule E (Fin n → E)) : Set (Fin n → E)) =
      Module.finrank F (Submodule.span F (Set.range G.col)) -
        Module.finrank F
          ↥(B.euclideanDual.restrictScalars F ⊓ Submodule.span F (Set.range G.col)) := by
  have himg : ((B.map G.vecMulLinear : Submodule E (Fin n → E)) : Set (Fin n → E)) =
      (fun γ : Fin k → E ↦ Matrix.vecMul γ G) '' (B : Set (Fin k → E)) := by
    ext x; simp
  rw [himg, rankWeight_image_vecMul, euclideanDualSet_coe]

/-- Submodule-valued version of `rankSupport_image_vecMul_le_iff`. -/
theorem rankSupport_map_vecMulLinear_le_iff (G : Matrix (Fin k) (Fin n) E)
    (B P : Submodule E (Fin k → E)) :
    rankSupport F ((P.map G.vecMulLinear : Submodule E (Fin n → E)) : Set (Fin n → E)) ≤
        rankSupport F ((B.map G.vecMulLinear : Submodule E (Fin n → E)) : Set (Fin n → E)) ↔
      B.euclideanDual.restrictScalars F ⊓ Submodule.span F (Set.range G.col) ≤
        P.euclideanDual.restrictScalars F := by
  have himgB : ((B.map G.vecMulLinear : Submodule E (Fin n → E)) : Set (Fin n → E)) =
      (fun γ : Fin k → E ↦ Matrix.vecMul γ G) '' (B : Set (Fin k → E)) := by
    ext x; simp
  have himgP : ((P.map G.vecMulLinear : Submodule E (Fin n → E)) : Set (Fin n → E)) =
      (fun γ : Fin k → E ↦ Matrix.vecMul γ G) '' (P : Set (Fin k → E)) := by
    ext x; simp
  rw [himgB, himgP, rankSupport_image_vecMul_le_iff, euclideanDualSet_coe,
    euclideanDualSet_coe]

private lemma vecMulLinear_injective_of_isGeneratorMatrix {C : Submodule E (Fin n → E)}
    {G : Matrix (Fin k) (Fin n) E} (hC : Module.finrank E C = k)
    (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) :
    Function.Injective G.vecMulLinear := by
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hrank : G.rank = k := by rw [← Matrix.finrank_generatedBy, hgen, hC]
  have hrow : LinearIndependent E G.row := by
    rw [Matrix.rank_eq_finrank_span_row, eq_comm] at hrank
    exact linearIndependent_iff_card_eq_finrank_span.mpr
      (by rw [Set.finrank, ← hrank, Fintype.card_fin])
  intro a b hab
  have h0 : Matrix.vecMul (a - b) G = 0 := by
    change G.vecMulLinear (a - b) = 0
    rw [map_sub, hab, sub_self]
  have hlin : ∑ i : Fin k, (a - b) i • G.row i = 0 := by
    ext j
    simpa only [Matrix.vecMul, dotProduct, Matrix.row, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] using congrFun h0 j
  have hcoeff := Fintype.linearIndependent_iff.mp hrow (a - b) hlin
  ext i
  exact sub_eq_zero.mp (hcoeff i)

/-- For an `[n, k]` code `C` with generator matrix `G : Matrix (Fin k) (Fin n) E`,
`rankWeight F (C : Set _) ≤ Module.finrank F C`. -/
theorem rankWeight_le_finrank [FiniteDimensional F E] {C : Submodule E (Fin n → E)}
    (hC : Module.finrank E C = k) {G : Matrix (Fin k) (Fin n) E}
    (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) :
    rankWeight F (C : Set (Fin n → E)) ≤ Module.finrank F C := by
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  rw [← hgen, rankWeight_generatedBy]
  have hle : Module.finrank F (Submodule.span F (Set.range G.col)) ≤ Module.finrank F (Fin k → E) :=
    Submodule.finrank_le _
  have hfinC : Module.finrank F C = Module.finrank F (Fin k → E) := by
    rw [← Module.finrank_mul_finrank F E C, hC, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]
  rwa [hgen, hfinC]

/-- `rankWeight F (C : Set _) = Module.finrank F C` if and only if the `F`-span of the columns of
`G` is `⊤ : Submodule F (Fin k → E)`. -/
theorem rankWeight_eq_finrank_iff_span_cols_eq_top [FiniteDimensional F E]
    {C : Submodule E (Fin n → E)} (hC : Module.finrank E C = k) {G : Matrix (Fin k) (Fin n) E}
    (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) :
    rankWeight F (C : Set (Fin n → E)) = Module.finrank F C ↔
      Submodule.span F (Set.range G.col) = ⊤ := by
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hfinC : Module.finrank F C = Module.finrank F (Fin k → E) := by
    rw [← Module.finrank_mul_finrank F E C, hC, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]
  rw [← hgen, rankWeight_generatedBy, hgen, hfinC]
  exact ⟨fun h ↦ Submodule.eq_top_of_finrank_eq h, fun h ↦ by rw [h, finrank_top]⟩

/-- If `rankWeight F (C : Set _) = Module.finrank F C`, then every `E`-subcode `D ≤ C` satisfies
`rankWeight F (D : Set _) = Module.finrank F D`. -/
theorem rankWeight_eq_finrank_subcode_of_rankWeight_eq_finrank [FiniteDimensional F E]
    {C : Submodule E (Fin n → E)} (hC : Module.finrank E C = k) {G : Matrix (Fin k) (Fin n) E}
    (hG : TauCeti.LinearCode.IsGeneratorMatrix C G)
    (heq : rankWeight F (C : Set (Fin n → E)) = Module.finrank F C)
    {D : Submodule E (Fin n → E)} (hDC : D ≤ C) :
    rankWeight F (D : Set (Fin n → E)) = Module.finrank F D := by
  have hU : Submodule.span F (Set.range G.col) = ⊤ :=
    (rankWeight_eq_finrank_iff_span_cols_eq_top hC hG).mp heq
  have hinj : Function.Injective G.vecMulLinear := vecMulLinear_injective_of_isGeneratorMatrix hC hG
  let B : Submodule E (Fin k → E) := D.comap G.vecMulLinear
  have hD_map : B.map G.vecMulLinear = D := by
    rw [Submodule.map_comap_eq, ← Matrix.generatedBy_def,
      (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG]
    exact inf_eq_right.mpr hDC
  have hBD_dim : Module.finrank E B = Module.finrank E D := by
    rw [← hD_map]
    exact (Submodule.equivMapOfInjective G.vecMulLinear hinj B).finrank_eq
  rw [← hD_map, rankWeight_map_vecMulLinear, hU, finrank_top, inf_top_eq]
  have hBdual := Submodule.finrank_add_finrank_euclideanDual B
  rw [Fintype.card_fin] at hBdual
  have hm_top : Module.finrank F (Fin k → E) = Module.finrank F E * k := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]
  have hm_dual : Module.finrank F (B.euclideanDual.restrictScalars F) =
      Module.finrank F E * Module.finrank E B.euclideanDual :=
    (Module.finrank_mul_finrank F E B.euclideanDual).symm
  have hm_D : Module.finrank F ↥(B.map G.vecMulLinear) =
      Module.finrank F E * Module.finrank E D := by
    rw [hD_map, ← Module.finrank_mul_finrank F E D]
  rw [hm_top, hm_dual, hm_D, ← hBD_dim]
  have hmul : Module.finrank F E * k =
      Module.finrank F E * Module.finrank E B.euclideanDual +
        Module.finrank F E * Module.finrank E B := by
    nlinarith
  omega

end Lemma21Part2

/-! ### Rank-minimal subcodes, $r$-minimal codes, and generalized rank weights -/

section MinimalityAndGenRankWeightDefs

/-- An `E`-subspace `D ≤ C` is *rank minimal in `C`* if for every `E`-subspace `B ≤ C` with
`Module.finrank E B = Module.finrank E D` and `rankSupport F B ≤ rankSupport F D`, we have
`rankSupport F B = rankSupport F D`. -/
def IsRankMinimalIn (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (D C : Submodule E (Fin n → E)) : Prop :=
  D ≤ C ∧ ∀ ⦃B : Submodule E (Fin n → E)⦄,
    B ≤ C → Module.finrank E B = Module.finrank E D →
      rankSupport F (B : Set (Fin n → E)) ≤ rankSupport F (D : Set (Fin n → E)) →
        rankSupport F (B : Set (Fin n → E)) = rankSupport F (D : Set (Fin n → E))

/-- Definitional expansion of `RankMetric.IsRankMinimalIn`. -/
theorem isRankMinimalIn_def (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (D C : Submodule E (Fin n → E)) :
    IsRankMinimalIn F D C =
      (D ≤ C ∧ ∀ ⦃B : Submodule E (Fin n → E)⦄,
        B ≤ C → Module.finrank E B = Module.finrank E D →
          rankSupport F (B : Set (Fin n → E)) ≤ rankSupport F (D : Set (Fin n → E)) →
            rankSupport F (B : Set (Fin n → E)) = rankSupport F (D : Set (Fin n → E))) :=
  rfl

/-- A code `C : Submodule E (Fin n → E)` is *$r$-minimal with respect to rank metric* if every
`r`-dimensional `E`-subspace `D ≤ C` is rank minimal in `C`. -/
def IsRankMinimalCode (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (C : Submodule E (Fin n → E)) (r : ℕ) : Prop :=
  ∀ ⦃D : Submodule E (Fin n → E)⦄, D ≤ C → Module.finrank E D = r → IsRankMinimalIn F D C

/-- Definitional expansion of `RankMetric.IsRankMinimalCode`. -/
theorem isRankMinimalCode_def (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (C : Submodule E (Fin n → E)) (r : ℕ) :
    IsRankMinimalCode F C r =
      ∀ ⦃D : Submodule E (Fin n → E)⦄, D ≤ C → Module.finrank E D = r → IsRankMinimalIn F D C :=
  rfl

/-- The $r$-th generalized rank weight $\mathbf{d}_r(C)$, defined as the minimum of
`rankWeight F (D : Set _)` over all `r`-dimensional `E`-subcodes `D ≤ C` (with `sInf ∅ = 0` when
`r > Module.finrank E C`). -/
noncomputable def genRankWeight (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (C : Submodule E (Fin n → E)) (r : ℕ) : ℕ :=
  sInf {w : ℕ | ∃ D : Submodule E (Fin n → E),
    D ≤ C ∧ Module.finrank E D = r ∧ rankWeight F (D : Set (Fin n → E)) = w}

/-- Definitional expansion of `RankMetric.genRankWeight`. -/
theorem genRankWeight_def (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (C : Submodule E (Fin n → E)) (r : ℕ) :
    genRankWeight F C r =
      sInf {w : ℕ | ∃ D : Submodule E (Fin n → E),
        D ≤ C ∧ Module.finrank E D = r ∧ rankWeight F (D : Set (Fin n → E)) = w} :=
  rfl

end MinimalityAndGenRankWeightDefs

section MinimalityAndGenRankWeight

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}

/-- Unfolding characterization of `RankMetric.IsRankMinimalIn`. -/
@[simp, grind =]
theorem isRankMinimalIn_iff {D C : Submodule E (Fin n → E)} :
    IsRankMinimalIn F D C ↔
      D ≤ C ∧ ∀ ⦃B : Submodule E (Fin n → E)⦄,
        B ≤ C → Module.finrank E B = Module.finrank E D →
          rankSupport F (B : Set (Fin n → E)) ≤ rankSupport F (D : Set (Fin n → E)) →
            rankSupport F (B : Set (Fin n → E)) = rankSupport F (D : Set (Fin n → E)) :=
  Iff.rfl

/-- Under `D ≤ C`, `IsRankMinimalIn F D C` drops the containment conjunct. -/
theorem isRankMinimalIn_iff_of_le {D C : Submodule E (Fin n → E)} (hDC : D ≤ C) :
    IsRankMinimalIn F D C ↔
      ∀ ⦃B : Submodule E (Fin n → E)⦄,
        B ≤ C → Module.finrank E B = Module.finrank E D →
          rankSupport F (B : Set (Fin n → E)) ≤ rankSupport F (D : Set (Fin n → E)) →
            rankSupport F (B : Set (Fin n → E)) = rankSupport F (D : Set (Fin n → E)) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hDC, h⟩⟩

/-- Every rank-minimal subcode `D` in `C` is contained in `C`. -/
theorem IsRankMinimalIn.le {D C : Submodule E (Fin n → E)} (h : IsRankMinimalIn F D C) : D ≤ C :=
  h.1

/-- Minimality in `C` passes down to any intermediate code `D ≤ W ≤ C`. -/
theorem IsRankMinimalIn.mono {D W C : Submodule E (Fin n → E)} (hDW : D ≤ W) (hWC : W ≤ C)
    (hDC : IsRankMinimalIn F D C) :
    IsRankMinimalIn F D W :=
  ⟨hDW, fun _ hBW hdim hsupp ↦ hDC.2 (hBW.trans hWC) hdim hsupp⟩

/-- Unfolding characterization of `RankMetric.IsRankMinimalCode`. -/
@[simp, grind =]
theorem isRankMinimalCode_iff {C : Submodule E (Fin n → E)} {r : ℕ} :
    IsRankMinimalCode F C r ↔
      ∀ ⦃B D : Submodule E (Fin n → E)⦄, B ≤ C → D ≤ C →
        Module.finrank E B = r → Module.finrank E D = r →
          rankSupport F (B : Set (Fin n → E)) ≤ rankSupport F (D : Set (Fin n → E)) →
            rankSupport F (B : Set (Fin n → E)) = rankSupport F (D : Set (Fin n → E)) := by
  constructor
  · intro h B D hBC hDC hB hD hsupp
    exact (h hDC hD).2 hBC (hB.trans hD.symm) hsupp
  · intro h D hDC hD
    exact ⟨hDC, fun B hBC hB hsupp ↦ h hBC hDC (hB.trans hD) hD hsupp⟩

/-- Every code `C` is `0`-minimal with respect to rank metric. -/
theorem isRankMinimalCode_zero (C : Submodule E (Fin n → E)) : IsRankMinimalCode F C 0 := by
  rw [isRankMinimalCode_iff]
  intro B D _ _ hB hD _
  have hB0 : B = ⊥ := Submodule.finrank_eq_zero.mp hB
  have hD0 : D = ⊥ := Submodule.finrank_eq_zero.mp hD
  rw [hB0, hD0]

/-- Codeword characterization of `1`-minimal rank-metric codes: `IsRankMinimalCode F C 1` iff
`_root_.RankMetric.rowSupport F E β ≤ _root_.RankMetric.rowSupport F E α →
_root_.RankMetric.rowSupport F E β = _root_.RankMetric.rowSupport F E α` for all nonzero
`α, β ∈ C`. -/
theorem isRankMinimalCode_one {C : Submodule E (Fin n → E)} :
    IsRankMinimalCode F C 1 ↔
      ∀ ⦃α β : Fin n → E⦄, α ∈ C → α ≠ 0 → β ∈ C → β ≠ 0 →
        _root_.RankMetric.rowSupport F E β ≤ _root_.RankMetric.rowSupport F E α →
          _root_.RankMetric.rowSupport F E β = _root_.RankMetric.rowSupport F E α := by
  rw [isRankMinimalCode_iff]
  constructor
  · intro h α β hαC hα0 hβC hβ0 hsupp
    let D := Submodule.span E {α}
    let B := Submodule.span E {β}
    have hD_le : D ≤ C := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hαC)
    have hB_le : B ≤ C := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hβC)
    have hD1 : Module.finrank E D = 1 := finrank_span_singleton hα0
    have hB1 : Module.finrank E B = 1 := finrank_span_singleton hβ0
    have hsupD : rankSupport F (D : Set (Fin n → E)) = _root_.RankMetric.rowSupport F E α := by
      simp [D]
    have hsupB : rankSupport F (B : Set (Fin n → E)) = _root_.RankMetric.rowSupport F E β := by
      simp [B]
    rw [← hsupB, ← hsupD]
    exact h hB_le hD_le hB1 hD1 (by simpa only [hsupB, hsupD] using hsupp)
  · intro h B D hBC hDC hB1 hD1 hsupp
    obtain ⟨β, hβ0, hβspan⟩ := finrank_eq_one_iff'.mp hB1
    obtain ⟨α, hα0, hαspan⟩ := finrank_eq_one_iff'.mp hD1
    have hβ_ne : (β : Fin n → E) ≠ 0 := fun hz ↦ hβ0 (Subtype.ext hz)
    have hα_ne : (α : Fin n → E) ≠ 0 := fun hz ↦ hα0 (Subtype.ext hz)
    have hBeq : B = Submodule.span E {(β : Fin n → E)} := by
      refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr β.2))
      intro x hx
      obtain ⟨c, hc⟩ := hβspan ⟨x, hx⟩
      have hx_eq : x = c • (β : Fin n → E) := (congrArg Subtype.val hc).symm
      rw [hx_eq]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    have hDeq : D = Submodule.span E {(α : Fin n → E)} := by
      refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr α.2))
      intro x hx
      obtain ⟨c, hc⟩ := hαspan ⟨x, hx⟩
      have hx_eq : x = c • (α : Fin n → E) := (congrArg Subtype.val hc).symm
      rw [hx_eq]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    have hsupB : rankSupport F (B : Set (Fin n → E)) =
        _root_.RankMetric.rowSupport F E (β : Fin n → E) := by
      conv_lhs => rw [hBeq]
      simp
    have hsupD : rankSupport F (D : Set (Fin n → E)) =
        _root_.RankMetric.rowSupport F E (α : Fin n → E) := by
      conv_lhs => rw [hDeq]
      simp
    rw [hsupB, hsupD] at hsupp ⊢
    exact h (hDC α.2) hα_ne (hBC β.2) hβ_ne hsupp

/-- Subcodes inherit `RankMetric.IsRankMinimalCode`. -/
theorem IsRankMinimalCode.mono_subcode {C' C : Submodule E (Fin n → E)} {r : ℕ}
    (hC : IsRankMinimalCode F C r) (hC' : C' ≤ C) :
    IsRankMinimalCode F C' r :=
  fun _ hDD' hDr ↦ (hC (hDD'.trans hC') hDr).mono hDD' hC'

/-- Every code `C` is `r`-minimal for `Module.finrank E C ≤ r`. -/
theorem isRankMinimalCode_of_finrank_le {C : Submodule E (Fin n → E)} {r : ℕ}
    (hr : Module.finrank E C ≤ r) : IsRankMinimalCode F C r := by
  rw [isRankMinimalCode_iff]
  intro B D hBC hDC hB hD _
  have hleB := Submodule.finrank_mono hBC
  have hleD := Submodule.finrank_mono hDC
  have hBeq : B = C := Submodule.eq_of_le_of_finrank_eq hBC (by omega)
  have hDeq : D = C := Submodule.eq_of_le_of_finrank_eq hDC (by omega)
  rw [hBeq, hDeq]

/-- `genRankWeight F C 0 = 0` for every code `C`. -/
@[simp]
theorem genRankWeight_zero (C : Submodule E (Fin n → E)) : genRankWeight F C 0 = 0 := by
  rw [genRankWeight_def, Nat.sInf_eq_zero]
  exact Or.inl ⟨⊥, bot_le, finrank_bot E _, rankWeight_bot⟩

/-- Every `r`-dimensional subcode `D ≤ C` has rank weight at least `genRankWeight F C r`. -/
theorem genRankWeight_le {C D : Submodule E (Fin n → E)} {r : ℕ} (hDC : D ≤ C)
    (hDr : Module.finrank E D = r) :
    genRankWeight F C r ≤ rankWeight F (D : Set (Fin n → E)) :=
  Nat.sInf_le ⟨D, hDC, hDr, rfl⟩

/-- When `r ≤ Module.finrank E C`, there exists an `r`-dimensional subcode `D ≤ C` attaining
`genRankWeight F C r`. -/
theorem exists_subcode_rankWeight_eq_genRankWeight {C : Submodule E (Fin n → E)} {r : ℕ}
    (hr : r ≤ Module.finrank E C) :
    ∃ D : Submodule E (Fin n → E),
      D ≤ C ∧ Module.finrank E D = r ∧
        rankWeight F (D : Set (Fin n → E)) = genRankWeight F C r := by
  obtain ⟨D, hDC, hDr⟩ := Submodule.exists_le_and_finrank_eq C hr
  have hne : {w : ℕ | ∃ D : Submodule E (Fin n → E),
      D ≤ C ∧ Module.finrank E D = r ∧ rankWeight F (D : Set (Fin n → E)) = w}.Nonempty :=
    ⟨rankWeight F (D : Set (Fin n → E)), D, hDC, hDr, rfl⟩
  exact Nat.sInf_mem hne

/-- Lower-bound characterization for `genRankWeight F C r` when `r ≤ Module.finrank E C`. -/
theorem le_genRankWeight_iff {C : Submodule E (Fin n → E)} {r : ℕ}
    (hr : r ≤ Module.finrank E C) (w : ℕ) :
    w ≤ genRankWeight F C r ↔
      ∀ ⦃D : Submodule E (Fin n → E)⦄, D ≤ C → Module.finrank E D = r →
        w ≤ rankWeight F (D : Set (Fin n → E)) := by
  constructor
  · intro hw D hDC hDr
    exact hw.trans (genRankWeight_le hDC hDr)
  · intro h
    obtain ⟨D, hDC, hDr, hDw⟩ := exists_subcode_rankWeight_eq_genRankWeight (F := F) hr
    exact hDw ▸ h hDC hDr

/-- `genRankWeight F C (Module.finrank E C) = rankWeight F (C : Set _)`. -/
theorem genRankWeight_finrank (C : Submodule E (Fin n → E)) :
    genRankWeight F C (Module.finrank E C) = rankWeight F (C : Set (Fin n → E)) := by
  refine le_antisymm (genRankWeight_le le_rfl rfl) ?_
  rw [le_genRankWeight_iff (F := F) le_rfl]
  intro D hDC hD
  rw [Submodule.eq_of_le_of_finrank_eq hDC hD]

/-- `genRankWeight F C r ≤ n` for all `r : ℕ`. -/
theorem genRankWeight_le_length (C : Submodule E (Fin n → E)) (r : ℕ) :
    genRankWeight F C r ≤ n := by
  rcases le_or_gt r (Module.finrank E C) with hr | hgt
  · obtain ⟨D, _, _, hDw⟩ := exists_subcode_rankWeight_eq_genRankWeight (F := F) hr
    exact hDw ▸ rankWeight_le_length _
  · have hemp : {w : ℕ | ∃ D : Submodule E (Fin n → E),
        D ≤ C ∧ Module.finrank E D = r ∧ rankWeight F (D : Set (Fin n → E)) = w} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro D hDC hDr
      have hle := Submodule.finrank_mono hDC
      omega
    rw [genRankWeight_def, hemp, Nat.sInf_empty]
    exact Nat.zero_le n

end MinimalityAndGenRankWeight

end RankMetric

end Papers.arxiv_2408_15592
