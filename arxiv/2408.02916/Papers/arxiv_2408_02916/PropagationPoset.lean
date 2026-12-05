module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Camps-Moreno, Hiram H. López,
   Gretchen L. Matthews, Diego Ruano, Rodrigo San-José, Ivan Soprunov, "Binary Triorthogonal and
   CSS-T Codes for Quantum Error Correction", arXiv:2408.02916 (v1),
   https://arxiv.org/abs/2408.02916. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02916.Triorthogonal

import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Order.Max
import Mathlib.Tactic.FinCases

/-!
# Propagation Rules and the Poset of Binary Triorthogonal Codes

This module formalizes the dimension-reduction and single-step propagation rules, the poset of
binary triorthogonal codes, minimal and maximal element characterizations (together with sharp
repairs and counterexamples for the compiled claims), and CSS-T second-component maximality from
Section 3 of Camps-Moreno, López, Matthews, Ruano, San-José, and Soprunov (`arXiv:2408.02916v1`).

## Main declarations

* `Papers.arxiv_2408_02916.exists_triorthogonal_subcode_finrank_sub_one`: deleting a row from a
  triorthogonal generator matrix of a code of dimension at least `2` produces a triorthogonal
  subcode of codimension `1`.
* `Papers.arxiv_2408_02916.isTriorthogonalCode_sup_singleton`,
  `Papers.arxiv_2408_02916.hull_sup_singleton_of_odd`,
  `Papers.arxiv_2408_02916.hull_sup_singleton_of_even`: single-step extension `C ⊔ Span{v}` for
  `v ∈ (C^{⋆ 2})^⊥` (`T:step`) and the resulting hull formulas in the odd and even weight cases.
* `Papers.arxiv_2408_02916.corollary_propagation_odd_css`,
  `Papers.arxiv_2408_02916.corollary_propagation_odd`,
  `Papers.arxiv_2408_02916.counterexample_propagation_odd_cssDist_drop`,
  `Papers.arxiv_2408_02916.not_forall_propagation_odd_preserves_cssDist`,
  `Papers.arxiv_2408_02916.remark_propagation_even_css`,
  `Papers.arxiv_2408_02916.remark_propagation_even`: parameter propagation (`C:prop` and
  following Remark) and `[[16, 1, 3]] → [[16, 2, 1]]` counterexample showing exact CSS minimum
  distance can strictly decrease under odd-weight extension while `d(C + C^⊥)` is preserved.
* `Papers.arxiv_2408_02916.TriorthogonalCode`,
  `Papers.arxiv_2408_02916.instPartialOrderTriorthogonalCode`: the poset `𝒯` of binary
  triorthogonal codes ordered by `C ≤ C' ↔ C ⊆ C' ∧ Hull(C) ⊆ Hull(C')` (`def:tri_poset`).
* `Papers.arxiv_2408_02916.isMin_triorthogonalCode_iff`,
  `Papers.arxiv_2408_02916.counterexample_minimal_even_not_min`,
  `Papers.arxiv_2408_02916.not_isMin_of_finrank_eq_one_of_isEven`,
  `Papers.arxiv_2408_02916.isMin_pos_triorthogonalCode_iff`,
  `Papers.arxiv_2408_02916.counterexample_minimal_odd_in_pos`,
  `Papers.arxiv_2408_02916.not_isEven_of_isMin_pos_triorthogonalCode`,
  `Papers.arxiv_2408_02916.euclideanDual_schurSquare_eq_hull_of_isMax`,
  `Papers.arxiv_2408_02916.isTriorthogonalMatrix_extendRow_iff_mem_euclideanDual_schurSquare`,
  `Papers.arxiv_2408_02916.rowExtension_maximal_iff_euclideanDual_schurSquare_eq_hull`,
  `Papers.arxiv_2408_02916.counterexample_max_triorthogonal_not_sufficient`,
  `Papers.arxiv_2408_02916.not_isMax_of_euclideanDual_schurSquare_eq_hull`: minimal and maximal
  element characterizations in `𝒯` (`T:min_max`), exact equivalence for generator-row extension
  maximality, and `[2, 1]`, `[3, 1]`, and `[11, 5]` counterexamples.
* `Papers.arxiv_2408_02916.no_single_step_extension_without_hull_change_of_one_mem_schurSquare`,
  `Papers.arxiv_2408_02916.single_step_extension_strict_hull_of_one_mem_schurSquare`,
  `Papers.arxiv_2408_02916.rowExtension_strict_hull_of_one_mem_schurSquare`: single-step and
  generator-row extensions when `1 ∈ C^{⋆ 2}` strictly enlarge the hull.
* `Papers.arxiv_2408_02916.isMaxSecond_csstPair_hull`,
  `Papers.arxiv_2408_02916.triorthogonalCSSTPair_isMaxSecond`: for every binary triorthogonal
  code `C`, `(C, Hull(C))` is maximal in the second component of the CSS-T poset.

## Source correspondence

* `Allerton.tex` (`arXiv:2408.02916v1`), Section 3, lines 443–544:
  Section 3 Proposition (lines 443–445), `\label{T:step}` (lines 451–453),
  `\label{C:prop}` (lines 482–484), Section 3 Remark (lines 488–490),
  `\label{def:tri_poset}` (lines 498–502), `\label{T:min_max}` (lines 508–515),
  and the two concluding Corollaries of Section 3 (lines 532–534 and 542–544).

## Formalization notes

* In `\label{C:prop}` (lines 482–484), extending `C` by an odd-weight vector `v ∈ (C^{⋆ 2})^⊥`
  preserves `Hull(C)` and therefore preserves the CSS-T lower bound `d(C + C^⊥)`, whereas the
  exact quantum CSS minimum distance `d(Q(C, Hull(C)))` satisfies `d(Q') ≤ d(Q)` and can strictly
  drop (`counterexample_propagation_odd_cssDist_drop`: `[[16, 1, 3]] → [[16, 2, 1]]`).
* In `\label{T:min_max}`(1) (line 511), the unique minimal element of `𝒯` is the zero code `⊥`
  (`counterexample_minimal_even_not_min`), while among nonzero triorthogonal codes (`dim ≥ 1`) the
  minimal elements are all `1`-dimensional codes regardless of weight parity
  (`counterexample_minimal_odd_in_pos`).
* In `\label{T:min_max}`(2) (lines 512–513) and the Corollary on lines 532–534,
  `(C^{⋆ 2})^⊥ = Hull(C)` is necessary for maximality in `𝒯`
  (`euclideanDual_schurSquare_eq_hull_of_isMax`) and characterizes maximality under single-row
  extensions of a triorthogonal generator matrix
  (`rowExtension_maximal_iff_euclideanDual_schurSquare_eq_hull`), while `1 ∈ C^{⋆ 2}` rules out
  single-row hull-preserving extensions (`rowExtension_strict_hull_of_one_mem_schurSquare`), but
  neither prevents multi-step hull-preserving extensions in `𝒯`
  (`counterexample_max_triorthogonal_not_sufficient`: `[11, 5]_2` code `< TriorthogonalCode.univ`
  with `C^{⋆ 2} = ⊤` and `Hull(C) = ⊥ = Hull(⊤)`).
-/

public section

namespace Papers.arxiv_2408_02916

open Matrix Submodule TauCeti QuantumCoding

/-! ### Binary parity, dot-product, and codimension-one span helpers -/
section Helpers

private lemma finrank_sup_span_singleton_of_notMem {ι : Type*} [Finite ι]
    {M : LinearCode (ZMod 2) ι} {v : ι → ZMod 2} (hvM : v ∉ M) :
    Module.finrank (ZMod 2) ↥(M ⊔ Submodule.span (ZMod 2) {v}) =
      Module.finrank (ZMod 2) M + 1 := by
  have hv0 : v ≠ 0 := fun h ↦ hvM (h ▸ M.zero_mem)
  have hinf : M ⊓ Submodule.span (ZMod 2) {v} = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hxM, hxv⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxv
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) a with rfl | rfl
    · simp
    · exact absurd (by simpa using hxM) hvM
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq M (Submodule.span (ZMod 2) {v})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv0] at hadd
  exact hadd

variable {ι : Type*} [Fintype ι]

private lemma even_hammingNorm_mul_iff_dotProduct_eq_zero (x y : ι → ZMod 2) :
    Even (hammingNorm (x * y)) ↔ x ⬝ᵥ y = 0 := by
  rw [dotProduct_eq_card_support_inter, ← ZMod.natCast_eq_zero_iff_even]
  have hsupp : (Finset.univ.filter fun i ↦ x i ≠ 0 ∧ y i ≠ 0) =
      (Finset.univ.filter fun i ↦ (x * y) i ≠ 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.mul_apply, mul_ne_zero_iff]
  rw [hsupp]
  rfl

private lemma even_hammingNorm_iff_dotProduct_self_eq_zero (v : ι → ZMod 2) :
    Even (hammingNorm v) ↔ v ⬝ᵥ v = 0 := by
  rw [dotProduct_self_eq_hammingNorm, ZMod.natCast_eq_zero_iff_even]

private lemma odd_hammingNorm_iff_dotProduct_self_eq_one (v : ι → ZMod 2) :
    Odd (hammingNorm v) ↔ v ⬝ᵥ v = 1 := by
  rw [← Nat.not_even_iff_odd, even_hammingNorm_iff_dotProduct_self_eq_zero]
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (v ⬝ᵥ v) with h | h <;> simp [h]

private lemma notMem_of_mem_euclideanDual_of_odd {C : LinearCode (ZMod 2) ι} {v : ι → ZMod 2}
    (hv : v ∈ C.euclideanDual) (hodd : Odd (hammingNorm v)) :
    v ∉ C := by
  intro hvC
  have h0 : v ⬝ᵥ v = 0 := mem_euclideanDual.mp hv v hvC
  have h1 : v ⬝ᵥ v = 1 := odd_hammingNorm_iff_dotProduct_self_eq_one v |>.mp hodd
  rw [h0] at h1
  exact zero_ne_one h1

private lemma hull_le_hull_sup_singleton {C : LinearCode (ZMod 2) ι} {v : ι → ZMod 2}
    (hv : v ∈ C.euclideanDual) :
    C.hull ≤ (C ⊔ Submodule.span (ZMod 2) {v}).hull := by
  intro x hx
  rcases mem_hull_iff.mp hx with ⟨hxC, hxD⟩
  rw [mem_hull_iff, euclideanDual_sup]
  refine ⟨Submodule.mem_sup_left hxC, hxD, ?_⟩
  rw [SetLike.mem_coe, mem_euclideanDual_span]
  rintro _ rfl
  rw [dotProduct_comm]
  exact mem_euclideanDual.mp hv x hxC

end Helpers

/-! ### Dimension reduction and single-step propagation (`T:step`, `C:prop`) -/
section Propagation

variable {ι : Type*} [Fintype ι]

private lemma exists_triorthogonal_subcode_hull_le_finrank_sub_one {C : LinearCode (ZMod 2) ι}
    (hC : IsTriorthogonalCode C) (hdim : 2 ≤ Module.finrank (ZMod 2) C) :
    ∃ C' ≤ C, IsTriorthogonalCode C' ∧ C'.hull ≤ C.hull ∧
      Module.finrank (ZMod 2) C' + 1 = Module.finrank (ZMod 2) C := by
  rcases (isTriorthogonalCode_def C).mp hC with ⟨k, G, hgen, hli, hG⟩
  have hk : k = Module.finrank (ZMod 2) C := by
    have hcard := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hgen hli
    rw [Fintype.card_fin] at hcard
    exact hcard
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  let G' : Matrix (Fin (m + 1)) ι (ZMod 2) := G.submatrix Fin.castSucc id
  let C' : LinearCode (ZMod 2) ι := G'.generatedBy
  have hG' : IsTriorthogonalMatrix G' := hG.submatrix_row (Fin.castSucc_injective (m + 1))
  have hli' : LinearIndependent (ZMod 2) G'.row := by
    have hrow : G'.row = G.row ∘ Fin.castSucc := rfl
    rw [hrow]
    exact hli.comp Fin.castSucc (Fin.castSucc_injective (m + 1))
  have hle : C' ≤ C := by
    rw [← (LinearCode.isGeneratorMatrix_def C G).mp hgen, generatedBy_le_iff]
    intro i
    exact Matrix.row_mem_generatedBy G (Fin.castSucc i)
  have hhull : C'.hull ≤ C.hull := by
    rw [← hG'.generatedBy_evenRows_eq_hull (Matrix.isGeneratorMatrix_generatedBy G'),
      ← hG.generatedBy_evenRows_eq_hull hgen, generatedBy_le_iff]
    rintro ⟨i, hi⟩
    exact Matrix.row_mem_generatedBy
      (G.submatrix (Subtype.val : {r : Fin (m + 2) // Even (hammingNorm (G.row r))} → _) id)
      ⟨Fin.castSucc i, hi⟩
  have htri' : IsTriorthogonalCode C' := by
    rw [isTriorthogonalCode_def]
    exact ⟨m + 1, G', Matrix.isGeneratorMatrix_generatedBy G', hli', hG'⟩
  have hm : m + 1 = Module.finrank (ZMod 2) C' := by
    have hcard := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G') hli'
    rw [Fintype.card_fin] at hcard
    exact hcard
  exact ⟨C', hle, htri', hhull, by omega⟩

/-- Every binary triorthogonal code `C` of dimension at least `2` contains a binary triorthogonal
subcode `C' ≤ C` with `dim C' + 1 = dim C`. -/
theorem exists_triorthogonal_subcode_finrank_sub_one {C : LinearCode (ZMod 2) ι}
    (hC : IsTriorthogonalCode C) (hdim : 2 ≤ Module.finrank (ZMod 2) C) :
    ∃ C' ≤ C, IsTriorthogonalCode C' ∧
      Module.finrank (ZMod 2) C' + 1 = Module.finrank (ZMod 2) C := by
  obtain ⟨C', hle, htri', _, hdim'⟩ :=
    exists_triorthogonal_subcode_hull_le_finrank_sub_one hC hdim
  exact ⟨C', hle, htri', hdim'⟩

/-- Single-step propagation rule: if `C` is a binary triorthogonal code and `v ∈ (C^{⋆ 2})^⊥`,
then `C ⊔ Span{v}` is a binary triorthogonal code. -/
theorem isTriorthogonalCode_sup_singleton {C : LinearCode (ZMod 2) ι} {v : ι → ZMod 2}
    (hC : IsTriorthogonalCode C) (hv : v ∈ C.schurSquare.euclideanDual) :
    IsTriorthogonalCode (C ⊔ Submodule.span (ZMod 2) {v}) := by
  rcases (isTriorthogonalCode_def C).mp hC with ⟨k, G, hgen, _, hG⟩
  let Gv : Matrix Unit ι (ZMod 2) := Matrix.of fun _ ↦ v
  let G' : Matrix (Fin k ⊕ Unit) ι (ZMod 2) := Matrix.fromRows G Gv
  have hrowC : ∀ i : Fin k, G.row i ∈ C := fun i ↦ by
    rw [← (LinearCode.isGeneratorMatrix_def C G).mp hgen]
    exact Matrix.row_mem_generatedBy G i
  have hgen' : (C ⊔ Submodule.span (ZMod 2) {v}).IsGeneratorMatrix G' := by
    rw [LinearCode.isGeneratorMatrix_def, generatedBy_eq_span_rows]
    have hrange : Set.range G'.row = Set.range G.row ∪ {v} := by
      ext x
      simp only [Set.mem_range, Sum.exists, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro (⟨i, rfl⟩ | ⟨⟨⟩, rfl⟩)
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr rfl
      · rintro (⟨i, rfl⟩ | rfl)
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨(), rfl⟩
    rw [hrange, Submodule.span_union, ← generatedBy_eq_span_rows,
      (LinearCode.isGeneratorMatrix_def C G).mp hgen]
  have hG' : IsTriorthogonalMatrix G' := by
    rw [isTriorthogonalMatrix_fromRows_iff]
    refine ⟨hG, isTriorthogonalMatrix_iff.mpr ?_, fun i _ ↦ ?_, fun i₁ i₂ _ _ ↦ ?_,
      fun _ j₁ j₂ h12 ↦ absurd (Subsingleton.elim j₁ j₂) h12⟩
    · exact ⟨fun u₁ u₂ h ↦ absurd (Subsingleton.elim u₁ u₂) h,
        fun u₁ u₂ _ h _ _ ↦ absurd (Subsingleton.elim u₁ u₂) h⟩
    · rw [even_hammingNorm_mul_iff_dotProduct_eq_zero]
      exact mem_euclideanDual.mp hv (G.row i) (le_schurSquare_of_zmod_two C (hrowC i))
    · rw [even_hammingNorm_mul_iff_dotProduct_eq_zero]
      exact mem_euclideanDual.mp hv (G.row i₁ * G.row i₂)
        (mul_mem_schurSquare (hrowC i₁) (hrowC i₂))
  exact IsTriorthogonalCode.of_isGeneratorMatrix hgen' hG'

/-- Odd-weight hull invariance: if `v ∈ C^⊥` has odd Hamming weight, then adjoining `v` to `C`
leaves the Euclidean hull unchanged. -/
theorem hull_sup_singleton_of_odd {C : LinearCode (ZMod 2) ι} {v : ι → ZMod 2}
    (hv : v ∈ C.euclideanDual) (hodd : Odd (hammingNorm v)) :
    (C ⊔ Submodule.span (ZMod 2) {v}).hull = C.hull := by
  apply le_antisymm _ (hull_le_hull_sup_singleton hv)
  intro y hy
  rcases mem_hull_iff.mp hy with ⟨hy_mem, hy_dual⟩
  rcases Submodule.mem_sup.mp hy_mem with ⟨c, hc, u, hu, rfl⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hv_mem : v ∈ C ⊔ Submodule.span (ZMod 2) {v} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
  have hdot : (c + a • v) ⬝ᵥ v = 0 := mem_euclideanDual'.mp hy_dual v hv_mem
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul, mem_euclideanDual.mp hv c hc,
    odd_hammingNorm_iff_dotProduct_self_eq_one v |>.mp hodd, zero_add, mul_one] at hdot
  subst hdot
  rw [zero_smul, add_zero] at hy_dual ⊢
  exact mem_hull_iff.mpr ⟨hc, euclideanDual_antitone le_sup_left hy_dual⟩

/-- Even-weight hull expansion: if `v ∈ C^⊥` has even Hamming weight, then
`Hull(C ⊔ Span{v}) = Hull(C) ⊔ Span{v}`. -/
theorem hull_sup_singleton_of_even {C : LinearCode (ZMod 2) ι} {v : ι → ZMod 2}
    (hv : v ∈ C.euclideanDual) (heven : Even (hammingNorm v)) :
    (C ⊔ Submodule.span (ZMod 2) {v}).hull = C.hull ⊔ Submodule.span (ZMod 2) {v} := by
  have hv_dual' : v ∈ (C ⊔ Submodule.span (ZMod 2) {v}).euclideanDual := by
    rw [euclideanDual_sup]
    refine ⟨hv, ?_⟩
    rw [SetLike.mem_coe, mem_euclideanDual_span]
    intro u hu
    rw [Set.mem_singleton_iff.mp hu]
    exact even_hammingNorm_iff_dotProduct_self_eq_zero v |>.mp heven
  apply le_antisymm
  · intro y hy
    rcases mem_hull_iff.mp hy with ⟨hy_mem, hy_dual⟩
    rcases Submodule.mem_sup.mp hy_mem with ⟨c, hc, u, hu, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hc_dual' : c ∈ (C ⊔ Submodule.span (ZMod 2) {v}).euclideanDual := by
      have hsub : c = (c + a • v) - a • v := by simp
      rw [hsub]
      exact Submodule.sub_mem _ hy_dual (Submodule.smul_mem _ a hv_dual')
    have hc_hull : c ∈ C.hull :=
      mem_hull_iff.mpr ⟨hc, euclideanDual_antitone le_sup_left hc_dual'⟩
    exact Submodule.add_mem _ (Submodule.mem_sup_left hc_hull)
      (Submodule.mem_sup_right (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self v)))
  · refine sup_le (hull_le_hull_sup_singleton hv) ?_
    rw [Submodule.span_singleton_le_iff_mem, mem_hull_iff]
    exact ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self v), hv_dual'⟩

private lemma cssDistENat_mono_of_le_of_hull_eq {C C' : LinearCode (ZMod 2) ι}
    (hle : C ≤ C') (hhull : C'.hull = C.hull) :
    cssDistENat C' C'.hull ≤ cssDistENat C C.hull := by
  rw [cssDistENat_def, cssDistENat_def]
  refine min_le_min ?_ ?_
  · rw [le_cssDistX_iff]
    intro x hxC hxH
    exact cssDistX_le (hle hxC) (hhull ▸ hxH)
  · rw [le_cssDistZ_iff]
    intro z hzH hzD
    have hzH' : z ∈ C'.hull.euclideanDual := by rw [hhull]; exact hzH
    have hzD' : z ∉ C'.euclideanDual := fun h ↦ hzD (euclideanDual_antitone hle h)
    exact cssDistZ_le hzH' hzD'

/-- Odd-weight propagation on `cssStabilizerCode`: when `IsTriorthogonalCode C`,
`v ∈ (C^{⋆ 2})^⊥`, and `Odd (hammingNorm v)`, the extension `C' = C ⊔ Span{v}` is triorthogonal,
its stabilizer code dimension doubles (`k ↦ k + 1`), the CSS-T lower bound `d_∞(C + C^⊥)` is
unchanged, and `cssDistENat C' C'.hull ≤ cssDistENat C C.hull`. -/
theorem corollary_propagation_odd_css {C : LinearCode (ZMod 2) ι} {v : ι → ZMod 2}
    (hC : IsTriorthogonalCode C) (hv : v ∈ C.schurSquare.euclideanDual)
    (hodd : Odd (hammingNorm v)) :
    let C' := C ⊔ Submodule.span (ZMod 2) {v}
    IsTriorthogonalCode C' ∧
    Module.finrank ℂ (cssStabilizerCode C' C'.hull) =
      2 ^ (Module.finrank (ZMod 2) C - Module.finrank (ZMod 2) C.hull + 1) ∧
    Set.hammingMinDistENat ((C' ⊔ C'.euclideanDual : LinearCode (ZMod 2) ι) : Set (ι → ZMod 2)) =
      Set.hammingMinDistENat ((C ⊔ C.euclideanDual : LinearCode (ZMod 2) ι) : Set (ι → ZMod 2)) ∧
    Set.hammingMinDistENat ((C ⊔ C.euclideanDual : LinearCode (ZMod 2) ι) : Set (ι → ZMod 2)) ≤
      cssDistENat C' C'.hull ∧
    cssDistENat C' C'.hull ≤ cssDistENat C C.hull := by
  dsimp only
  set C' : LinearCode (ZMod 2) ι := C ⊔ Submodule.span (ZMod 2) {v}
  have hv_dual : v ∈ C.euclideanDual := euclideanDual_schurSquare_le_euclideanDual C hv
  have hv_notMem : v ∉ C := notMem_of_mem_euclideanDual_of_odd hv_dual hodd
  have hC' : IsTriorthogonalCode C' := isTriorthogonalCode_sup_singleton hC hv
  have hhull : C'.hull = C.hull := hull_sup_singleton_of_odd hv_dual hodd
  have hdimC' : Module.finrank (ZMod 2) C' = Module.finrank (ZMod 2) C + 1 :=
    finrank_sup_span_singleton_of_notMem hv_notMem
  have hle_dim : Module.finrank (ZMod 2) C.hull ≤ Module.finrank (ZMod 2) C :=
    Submodule.finrank_mono (hull_le_left C)
  have hsup_eq : C' ⊔ C'.euclideanDual = C ⊔ C.euclideanDual := by
    rw [← euclideanDual_hull C', hhull, euclideanDual_hull C]
  refine ⟨hC', ?_, ?_, ?_, cssDistENat_mono_of_le_of_hull_eq le_sup_left hhull⟩
  · rw [finrank_cssStabilizerCode (hull_le_left C'), hdimC', hhull]
    congr 1
    omega
  · rw [hsup_eq]
  · rw [← hsup_eq, ← euclideanDual_hull C']
    exact (prop_CSST_params_enat hC'.isCSSTPair_hull).2

/-- Even-weight propagation on `cssStabilizerCode`: when `IsTriorthogonalCode C`,
`v ∈ (C^{⋆ 2})^⊥`, `Even (hammingNorm v)`, and `v ∉ C`, the extension `C' = C ⊔ Span{v}` is
triorthogonal of dimension `dim C + 1` and hull dimension `dim C.hull + 1`, preserves quantum
dimension, and satisfies `d_∞(C + C^⊥) ≤ d_∞(C' + C'^⊥)`. -/
theorem remark_propagation_even_css {C : LinearCode (ZMod 2) ι} {v : ι → ZMod 2}
    (hC : IsTriorthogonalCode C) (hv : v ∈ C.schurSquare.euclideanDual)
    (heven : Even (hammingNorm v)) (hvC : v ∉ C) :
    let C' := C ⊔ Submodule.span (ZMod 2) {v}
    IsTriorthogonalCode C' ∧
    Module.finrank (ZMod 2) C' = Module.finrank (ZMod 2) C + 1 ∧
    Module.finrank (ZMod 2) C'.hull = Module.finrank (ZMod 2) C.hull + 1 ∧
    Module.finrank ℂ (cssStabilizerCode C' C'.hull) =
      Module.finrank ℂ (cssStabilizerCode C C.hull) ∧
    Set.hammingMinDistENat ((C ⊔ C.euclideanDual : LinearCode (ZMod 2) ι) : Set (ι → ZMod 2)) ≤
      Set.hammingMinDistENat
        ((C' ⊔ C'.euclideanDual : LinearCode (ZMod 2) ι) : Set (ι → ZMod 2)) := by
  dsimp only
  set C' : LinearCode (ZMod 2) ι := C ⊔ Submodule.span (ZMod 2) {v}
  have hv_dual : v ∈ C.euclideanDual := euclideanDual_schurSquare_le_euclideanDual C hv
  have hv_notHull : v ∉ C.hull := fun h ↦ hvC (hull_le_left C h)
  have hC' : IsTriorthogonalCode C' := isTriorthogonalCode_sup_singleton hC hv
  have hhull : C'.hull = C.hull ⊔ Submodule.span (ZMod 2) {v} :=
    hull_sup_singleton_of_even hv_dual heven
  have hdimC' : Module.finrank (ZMod 2) C' = Module.finrank (ZMod 2) C + 1 :=
    finrank_sup_span_singleton_of_notMem hvC
  have hdimH' : Module.finrank (ZMod 2) C'.hull = Module.finrank (ZMod 2) C.hull + 1 := by
    rw [hhull]
    exact finrank_sup_span_singleton_of_notMem hv_notHull
  refine ⟨hC', hdimC', hdimH', ?_, ?_⟩
  · rw [finrank_cssStabilizerCode (hull_le_left C'), finrank_cssStabilizerCode (hull_le_left C),
      hdimC', hdimH']
    congr 1
    omega
  · apply Set.hammingMinDistENat_antitone
    change (C' ⊔ C'.euclideanDual : LinearCode (ZMod 2) ι) ≤ C ⊔ C.euclideanDual
    rw [← euclideanDual_hull C', ← euclideanDual_hull C]
    exact euclideanDual_antitone (hhull ▸ le_sup_left)

end Propagation

/-! ### Counterexample for `C:prop`: exact CSS distance drop `[[16, 1, 3]] → [[16, 2, 1]]` -/
section PropagationCounterexample

private def bravyiHaah16Matrix : Matrix (Fin 5) (Fin 16) (ZMod 2) :=
  Matrix.of fun r j ↦
    match r.1 with
    | 0 => if j.1 = 0 then 0 else 1
    | 1 => if j.1.testBit 0 then 1 else 0
    | 2 => if j.1.testBit 1 then 1 else 0
    | 3 => if j.1.testBit 2 then 1 else 0
    | _ => if j.1.testBit 3 then 1 else 0

private lemma isTriorthogonalMatrix_bravyiHaah16 :
    IsTriorthogonalMatrix bravyiHaah16Matrix := by
  rw [isTriorthogonalMatrix_iff]
  decide

private lemma linearIndependent_bravyiHaah16 :
    LinearIndependent (ZMod 2) bravyiHaah16Matrix.row := by
  rw [Fintype.linearIndependent_iff]
  have hdec : ∀ a : Fin 5 → ZMod 2,
      (∑ i : Fin 5, a i • bravyiHaah16Matrix.row i) = 0 → ∀ i : Fin 5, a i = 0 := by
    decide
  exact hdec

private lemma bravyiHaah16_x_weight :
    ∀ a : Fin 5 → ZMod 2, a 0 ≠ 0 → 3 ≤ hammingNorm (a ᵥ* bravyiHaah16Matrix) := by
  decide

private lemma bravyiHaah16_z_no_weight1 :
    ∀ j : Fin 16, j ≠ 0 →
      ¬ ((∀ r : Fin 4, bravyiHaah16Matrix.row r.succ ⬝ᵥ Pi.single j (1 : ZMod 2) = 0)) := by
  decide

private lemma bravyiHaah16_z_no_weight2 :
    ∀ j₁ j₂ : Fin 16, j₁ ≠ j₂ →
      ¬ (∀ r : Fin 4,
        bravyiHaah16Matrix.row r.succ ⬝ᵥ
          (Pi.single j₁ (1 : ZMod 2) + Pi.single j₂ (1 : ZMod 2)) = 0) := by
  decide

private lemma support_card_eq_one_eq_single {n : ℕ} {z : Fin n → ZMod 2}
    (hcard : hammingNorm z = 1) :
    ∃ j : Fin n, z = Pi.single j 1 := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
  refine ⟨j, funext fun i ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    have hmem : i ∈ Finset.univ.filter (fun k ↦ z k ≠ 0) := hj ▸ Finset.mem_singleton_self i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (z i) with h | h
    · exact absurd h hmem
    · simp [h]
  · have hnmem : i ∉ Finset.univ.filter (fun k ↦ z k ≠ 0) := by
      rw [hj, Finset.mem_singleton]
      exact hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnmem
    simp [hnmem, hij]

private lemma support_card_eq_two_eq_add_single {n : ℕ} {z : Fin n → ZMod 2}
    (hcard : hammingNorm z = 2) :
    ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ z = Pi.single j₁ 1 + Pi.single j₂ 1 := by
  obtain ⟨j₁, j₂, hne, hj⟩ := Finset.card_eq_two.mp hcard
  refine ⟨j₁, j₂, hne, funext fun i ↦ ?_⟩
  by_cases hi : i = j₁ ∨ i = j₂
  · have hmem : i ∈ Finset.univ.filter (fun k ↦ z k ≠ 0) := by
      rw [hj, Finset.mem_insert, Finset.mem_singleton]
      exact hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hz1 : z i = 1 := by
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (z i) with h | h
      · exact absurd h hmem
      · exact h
    rcases hi with rfl | rfl
    · simp [hz1, hne]
    · simp [hz1, hne.symm]
  · push Not at hi
    have hnmem : i ∉ Finset.univ.filter (fun k ↦ z k ≠ 0) := by
      rw [hj, Finset.mem_insert, Finset.mem_singleton]
      push Not
      exact hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnmem
    simp [hnmem, hi.1, hi.2]

/-- Concrete `[[16, 1, 3]] → [[16, 2, 1]]` counterexample showing that exact quantum CSS minimum
distance can strictly drop under odd-weight propagation: there exist a binary triorthogonal code
`C` on `Fin 16` and an odd-weight vector `v ∈ (C^{⋆ 2})^⊥` such that `Q(C, Hull(C))` has complex
dimension `2 ^ 1` and exact CSS distance `3`, whereas `C' = C ⊔ Span{v}` gives complex dimension
`2 ^ 2` and exact CSS distance `1 < 3`. -/
theorem counterexample_propagation_odd_cssDist_drop :
    ∃ (C : LinearCode (ZMod 2) (Fin 16)) (v : Fin 16 → ZMod 2),
      IsTriorthogonalCode C ∧
      v ∈ C.schurSquare.euclideanDual ∧
      Odd (hammingNorm v) ∧
      Module.finrank ℂ (cssStabilizerCode C C.hull) = 2 ^ 1 ∧
      cssDist C C.hull = 3 ∧
      cssDist (C ⊔ Submodule.span (ZMod 2) {v}) (C ⊔ Submodule.span (ZMod 2) {v}).hull = 1 := by
  let C : LinearCode (ZMod 2) (Fin 16) := bravyiHaah16Matrix.generatedBy
  let v : Fin 16 → ZMod 2 := Pi.single 0 1
  have hgen : C.IsGeneratorMatrix bravyiHaah16Matrix :=
    Matrix.isGeneratorMatrix_generatedBy bravyiHaah16Matrix
  have hC : IsTriorthogonalCode C := by
    rw [isTriorthogonalCode_def]
    exact ⟨5, bravyiHaah16Matrix, hgen, linearIndependent_bravyiHaah16,
      isTriorthogonalMatrix_bravyiHaah16⟩
  have hv_dual_sq : v ∈ C.schurSquare.euclideanDual := by
    change v ∈ bravyiHaah16Matrix.generatedBy.schurSquare.euclideanDual
    rw [generatedBy_eq_span_rows, schurSquare_span, mem_euclideanDual_span]
    rintro _ ⟨_, ⟨r₁, rfl⟩, _, ⟨r₂, rfl⟩, rfl⟩
    have h0 : (bravyiHaah16Matrix.row r₁ * bravyiHaah16Matrix.row r₂) ⬝ᵥ v = 0 := by
      revert r₁ r₂
      decide
    exact h0
  have hv_odd : Odd (hammingNorm v) := by
    have hw : hammingNorm v = 1 := by decide
    rw [hw]
    exact odd_one
  have hrow_even_iff : ∀ r : Fin 5,
      Even (hammingNorm (bravyiHaah16Matrix.row r)) ↔ r ≠ 0 := by
    decide
  have hhull_rows : ∀ r : Fin 4, bravyiHaah16Matrix.row r.succ ∈ C.hull := by
    intro r
    rw [← isTriorthogonalMatrix_bravyiHaah16.generatedBy_evenRows_eq_hull hgen]
    have hev : Even (hammingNorm (bravyiHaah16Matrix.row r.succ)) :=
      (hrow_even_iff r.succ).mpr (Fin.succ_ne_zero r)
    exact Matrix.row_mem_generatedBy
      (bravyiHaah16Matrix.submatrix
        (Subtype.val : {i : Fin 5 // Even (hammingNorm (bravyiHaah16Matrix.row i))} → Fin 5) id)
      ⟨r.succ, hev⟩
  have hhull_span : C.hull =
      (bravyiHaah16Matrix.submatrix Fin.succ id).generatedBy := by
    rw [← isTriorthogonalMatrix_bravyiHaah16.generatedBy_evenRows_eq_hull hgen,
      generatedBy_eq_span_rows, generatedBy_eq_span_rows]
    congr 1
    ext x
    simp only [Set.mem_range, Subtype.exists]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hr0 : r ≠ 0 := (hrow_even_iff r).mp hr
      refine ⟨r.pred hr0, ?_⟩
      change bravyiHaah16Matrix.row (r.pred hr0).succ = bravyiHaah16Matrix.row r
      rw [Fin.succ_pred]
    · rintro ⟨r, rfl⟩
      exact ⟨r.succ, (hrow_even_iff r.succ).mpr (Fin.succ_ne_zero r), rfl⟩
  have hdimC : Module.finrank (ZMod 2) C = 5 := by
    have hcard := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      hgen linearIndependent_bravyiHaah16
    rw [Fintype.card_fin] at hcard
    exact hcard.symm
  have hdimH : Module.finrank (ZMod 2) C.hull = 4 := by
    rw [hhull_span]
    have hli4 : LinearIndependent (ZMod 2) (bravyiHaah16Matrix.submatrix Fin.succ id).row :=
      linearIndependent_bravyiHaah16.comp Fin.succ (Fin.succ_injective 4)
    have hcard := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy _) hli4
    rw [Fintype.card_fin] at hcard
    exact hcard.symm
  have hdistC_ge : (3 : ℕ∞) ≤ cssDistENat C C.hull := by
    rw [le_cssDistENat_iff]
    refine ⟨fun x hxC hxH ↦ ?_, fun z hzH hzD ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := mem_generatedBy_iff.mp hxC
      have ha0 : a 0 ≠ 0 := by
        intro ha0
        apply hxH
        rw [vecMul_eq_sum, Fin.sum_univ_succ, ha0, zero_smul, zero_add]
        exact Submodule.sum_mem _ fun r _ ↦ C.hull.smul_mem _ (hhull_rows r)
      exact Nat.cast_le.mpr (bravyiHaah16_x_weight a ha0)
    · by_contra hlt3
      have hlt3' : hammingNorm z < 3 := by
        exact_mod_cast not_le.mp hlt3
      have hz_orth : ∀ r : Fin 4, bravyiHaah16Matrix.row r.succ ⬝ᵥ z = 0 := fun r ↦
        mem_euclideanDual.mp hzH _ (hhull_rows r)
      interval_cases hnorm : hammingNorm z
      · have hz0 : z = 0 := hammingNorm_eq_zero.mp hnorm
        exact hzD (hz0 ▸ C.euclideanDual.zero_mem)
      · obtain ⟨j, rfl⟩ := support_card_eq_one_eq_single hnorm
        by_cases hj0 : j = 0
        · subst hj0
          exact hzD (euclideanDual_schurSquare_le_euclideanDual C hv_dual_sq)
        · exact bravyiHaah16_z_no_weight1 j hj0 hz_orth
      · obtain ⟨j₁, j₂, hne, rfl⟩ := support_card_eq_two_eq_add_single hnorm
        exact bravyiHaah16_z_no_weight2 j₁ j₂ hne hz_orth
  have hdistC_le : cssDistENat C C.hull ≤ 3 := by
    let z₃ : Fin 16 → ZMod 2 := Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1
    have hz₃_H : z₃ ∈ C.hull.euclideanDual := by
      rw [hhull_span, generatedBy_eq_span_rows, mem_euclideanDual_span]
      rintro _ ⟨r, rfl⟩
      change bravyiHaah16Matrix.row r.succ ⬝ᵥ z₃ = 0
      revert r
      decide
    have hz₃_notD : z₃ ∉ C.euclideanDual := by
      intro hzD
      have h0 := mem_euclideanDual.mp hzD (bravyiHaah16Matrix.row 0)
        (Matrix.row_mem_generatedBy bravyiHaah16Matrix 0)
      have h1 : bravyiHaah16Matrix.row 0 ⬝ᵥ z₃ = 1 := by decide
      rw [h1] at h0
      exact one_ne_zero h0
    have hw₃ : hammingNorm z₃ = 3 := by decide
    calc cssDistENat C C.hull ≤ cssDistZ C C.hull := by
          rw [cssDistENat_def]; exact min_le_right _ _
      _ ≤ (hammingNorm z₃ : ℕ∞) := cssDistZ_le hz₃_H hz₃_notD
      _ = 3 := by simp [hw₃]
  have hdistC : cssDist C C.hull = 3 := by
    have heq : cssDistENat C C.hull = 3 := le_antisymm hdistC_le hdistC_ge
    rw [cssDist_def, heq]
    rfl
  set C' : LinearCode (ZMod 2) (Fin 16) := C ⊔ Submodule.span (ZMod 2) {v}
  have hhull' : C'.hull = C.hull :=
    hull_sup_singleton_of_odd (euclideanDual_schurSquare_le_euclideanDual C hv_dual_sq) hv_odd
  have hv_notH' : v ∉ C'.hull := by
    rw [hhull']
    intro hvH
    exact notMem_of_mem_euclideanDual_of_odd
      (euclideanDual_schurSquare_le_euclideanDual C hv_dual_sq) hv_odd (hull_le_left C hvH)
  have hdistC'_le : cssDistENat C' C'.hull ≤ 1 := by
    have hvC' : v ∈ C' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
    have hwv : hammingNorm v = 1 := by decide
    calc cssDistENat C' C'.hull ≤ cssDistX C' C'.hull := by
          rw [cssDistENat_def]; exact min_le_left _ _
      _ ≤ (hammingNorm v : ℕ∞) := cssDistX_le hvC' hv_notH'
      _ = 1 := by simp [hwv]
  have hdistC'_ge : (1 : ℕ∞) ≤ cssDistENat C' C'.hull := by
    rw [le_cssDistENat_iff]
    refine ⟨fun x _ hxH ↦ ?_, fun z _ hzD ↦ ?_⟩
    · have hx0 : x ≠ 0 := fun h ↦ hxH (h ▸ C'.hull.zero_mem)
      exact Nat.cast_le.mpr (Nat.one_le_iff_ne_zero.mpr (hammingNorm_ne_zero_iff.mpr hx0))
    · have hz0 : z ≠ 0 := fun h ↦ hzD (h ▸ C'.euclideanDual.zero_mem)
      exact Nat.cast_le.mpr (Nat.one_le_iff_ne_zero.mpr (hammingNorm_ne_zero_iff.mpr hz0))
  have hdistC' : cssDist C' C'.hull = 1 := by
    have heq : cssDistENat C' C'.hull = 1 := le_antisymm hdistC'_le hdistC'_ge
    rw [cssDist_def, heq]
    rfl
  refine ⟨C, v, hC, hv_dual_sq, hv_odd, ?_, hdistC, hdistC'⟩
  rw [finrank_cssStabilizerCode (hull_le_left C), hdimC, hdimH]

end PropagationCounterexample

/-! ### The poset of binary triorthogonal codes (`def:tri_poset`) -/
section Poset

/-- Bundled binary triorthogonal code forming the poset `𝒯` of triorthogonal codes. -/
@[ext]
structure TriorthogonalCode (ι : Type*) [Fintype ι] where
  /-- Underlying binary linear code `C ≤ (ι → ZMod 2)`. -/
  code : LinearCode (ZMod 2) ι
  /-- Proof that `code` is a binary triorthogonal code. -/
  isTriorthogonal : IsTriorthogonalCode code

variable {ι : Type*} [Fintype ι]

/-- Partial order on `TriorthogonalCode ι`: `C ≤ C'` iff `C.code ≤ C'.code` and
`C.code.hull ≤ C'.code.hull`. -/
instance instPartialOrderTriorthogonalCode : PartialOrder (TriorthogonalCode ι) where
  le C C' := C.code ≤ C'.code ∧ C.code.hull ≤ C'.code.hull
  le_refl C := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨le_trans h1.1 h2.1, le_trans h1.2 h2.2⟩
  le_antisymm _ _ h1 h2 := TriorthogonalCode.ext (le_antisymm h1.1 h2.1)

/-- Characterization of `≤` in `TriorthogonalCode ι`. -/
@[simp]
theorem TriorthogonalCode.le_iff (C C' : TriorthogonalCode ι) :
    C ≤ C' ↔ C.code ≤ C'.code ∧ C.code.hull ≤ C'.code.hull := by rfl

/-- Characterization of `<` in `TriorthogonalCode ι`. -/
theorem TriorthogonalCode.lt_iff (C C' : TriorthogonalCode ι) :
    C < C' ↔ C.code < C'.code ∧ C.code.hull ≤ C'.code.hull := by
  rw [lt_iff_le_and_ne, TriorthogonalCode.le_iff]
  constructor
  · rintro ⟨⟨hle, hhull⟩, hne⟩
    exact ⟨lt_of_le_of_ne hle (fun h ↦ hne (TriorthogonalCode.ext h)), hhull⟩
  · rintro ⟨hlt, hhull⟩
    exact ⟨⟨hlt.le, hhull⟩, fun h ↦ hlt.ne (congrArg TriorthogonalCode.code h)⟩

/-- The zero binary code `⊥` is triorthogonal. -/
theorem isTriorthogonalCode_bot : IsTriorthogonalCode (⊥ : LinearCode (ZMod 2) ι) := by
  rw [isTriorthogonalCode_def]
  let G : Matrix (Fin 0) ι (ZMod 2) := Matrix.of Fin.elim0
  refine ⟨0, G, ?_, linearIndependent_empty_type,
    isTriorthogonalMatrix_iff.mpr ⟨fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩⟩
  rw [LinearCode.isGeneratorMatrix_def, generatedBy_eq_span_rows]
  simp [Set.range_eq_empty]

/-- The zero triorthogonal code is the bottom element of `TriorthogonalCode ι`. -/
instance instOrderBotTriorthogonalCode : OrderBot (TriorthogonalCode ι) where
  bot := ⟨⊥, isTriorthogonalCode_bot⟩
  bot_le C := ⟨bot_le, by simp⟩

/-- Underlying linear code of the bottom element `⊥ : TriorthogonalCode ι`. -/
@[simp]
theorem TriorthogonalCode.code_bot : (⊥ : TriorthogonalCode ι).code = ⊥ := by rfl

/-- The full ambient space `⊤ : LinearCode (ZMod 2) ι` is triorthogonal (generated by the
identity matrix of weight-`1` standard basis vectors). -/
theorem isTriorthogonalCode_top : IsTriorthogonalCode (⊤ : LinearCode (ZMod 2) ι) := by
  classical
  rw [isTriorthogonalCode_def]
  let e := Fintype.equivFin ι
  let G : Matrix (Fin (Fintype.card ι)) ι (ZMod 2) :=
    (1 : Matrix ι ι (ZMod 2)).submatrix e.symm id
  have hrow : ∀ r, G.row r = Pi.single (e.symm r) 1 := fun r ↦ by
    ext j
    simp [G, Matrix.one_apply, Pi.single_apply, eq_comm]
  refine ⟨Fintype.card ι, G, ?_, ?_, isTriorthogonalMatrix_iff.mpr ⟨?_, ?_⟩⟩
  · rw [LinearCode.isGeneratorMatrix_def, eq_top_iff]
    intro x _
    have hx : x = ∑ i : ι, x i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    have hi : Pi.single i (1 : ZMod 2) = G.row (e i) := by simp [hrow]
    rw [hi]
    exact Matrix.row_mem_generatedBy G (e i)
  · rw [Fintype.linearIndependent_iff]
    intro a ha r
    have hval := congrFun ha (e.symm r)
    simp only [Finset.sum_apply, Pi.smul_apply, hrow, smul_eq_mul, Pi.zero_apply] at hval
    rw [Finset.sum_eq_single r] at hval
    · simpa using hval
    · intro r' _ hr'
      have hne : e.symm r' ≠ e.symm r := e.symm.injective.ne hr'
      simp [Pi.single_eq_of_ne hne.symm]
    · intro hmem
      exact absurd (Finset.mem_univ r) hmem
  · intro r₁ r₂ h12
    have h0 : G.row r₁ * G.row r₂ = 0 := by
      ext j
      rw [Pi.mul_apply, hrow, hrow]
      by_cases hj : j = e.symm r₁
      · subst hj
        have hne : e.symm r₁ ≠ e.symm r₂ := e.symm.injective.ne h12
        simp [Pi.single_eq_of_ne hne]
      · simp [Pi.single_eq_of_ne hj]
    simp [h0]
  · intro r₁ r₂ r₃ h12 _ _
    have h0 : G.row r₁ * G.row r₂ * G.row r₃ = 0 := by
      ext j
      rw [Pi.mul_apply, Pi.mul_apply, hrow, hrow]
      by_cases hj : j = e.symm r₁
      · subst hj
        have hne : e.symm r₁ ≠ e.symm r₂ := e.symm.injective.ne h12
        simp [Pi.single_eq_of_ne hne]
      · simp [Pi.single_eq_of_ne hj]
    simp [h0]

/-- The full ambient space `⊤` as a bundled `TriorthogonalCode ι` (maximal in `𝒯`, with
`C ≤ TriorthogonalCode.univ ↔ C.code.hull = ⊥`; note `𝒯` has no greatest element for
`card ι ≥ 2`). -/
def TriorthogonalCode.univ : TriorthogonalCode ι :=
  ⟨⊤, isTriorthogonalCode_top⟩

/-- Underlying linear code of `TriorthogonalCode.univ`. -/
@[simp]
theorem TriorthogonalCode.code_univ : (TriorthogonalCode.univ : TriorthogonalCode ι).code = ⊤ := by
  rfl

/-- In `TriorthogonalCode ι`, `C ≤ TriorthogonalCode.univ` holds iff `C.code` is LCD
(`C.code.hull = ⊥`). -/
theorem TriorthogonalCode.le_univ_iff_hull_eq_bot (C : TriorthogonalCode ι) :
    C ≤ (TriorthogonalCode.univ : TriorthogonalCode ι) ↔ C.code.hull = ⊥ := by
  simp [TriorthogonalCode.le_iff, le_bot_iff]

end Poset

/-! ### Minimal and maximal elements in `𝒯` (`T:min_max`) and counterexamples -/
section MinMax

variable {ι : Type*} [Fintype ι]

private lemma isTriorthogonalCode_span_singleton (v : ι → ZMod 2) :
    IsTriorthogonalCode (Submodule.span (ZMod 2) {v}) := by
  let G : Matrix Unit ι (ZMod 2) := Matrix.of fun _ ↦ v
  have hgen : LinearCode.IsGeneratorMatrix (Submodule.span (ZMod 2) {v}) G := by
    rw [LinearCode.isGeneratorMatrix_def, generatedBy_eq_span_rows]
    congr 1
    ext x
    simp [G]
  have hG : IsTriorthogonalMatrix G := isTriorthogonalMatrix_iff.mpr
    ⟨fun u₁ u₂ h ↦ absurd (Subsingleton.elim u₁ u₂) h,
     fun u₁ u₂ _ h _ _ ↦ absurd (Subsingleton.elim u₁ u₂) h⟩
  exact IsTriorthogonalCode.of_isGeneratorMatrix hgen hG

/-- Characterization of minimal elements in the full poset `TriorthogonalCode ι`:
`C` is minimal in `𝒯` iff `C` is the zero code `⊥`. -/
theorem isMin_triorthogonalCode_iff {C : TriorthogonalCode ι} :
    IsMin C ↔ C.code = ⊥ := by
  rw [isMin_iff_eq_bot, TriorthogonalCode.ext_iff, TriorthogonalCode.code_bot]

/-- Counterexample in `TriorthogonalCode (Fin 2)` showing that a `1`-dimensional even
triorthogonal code is not minimal in the full poset `𝒯`: `Span{![1, 1]}` is triorthogonal, even,
and `1`-dimensional, yet `⊥ < Span{![1, 1]}`. -/
theorem counterexample_minimal_even_not_min :
    ∃ C : TriorthogonalCode (Fin 2),
      Module.finrank (ZMod 2) C.code = 1 ∧
      BinaryCode.IsEven C.code ∧
      (⊥ : TriorthogonalCode (Fin 2)) < C ∧
      ¬ IsMin C := by
  let v : Fin 2 → ZMod 2 := ![1, 1]
  let C : TriorthogonalCode (Fin 2) := ⟨Submodule.span (ZMod 2) {v},
    isTriorthogonalCode_span_singleton v⟩
  have hv0 : v ≠ 0 := by decide
  have hdim : Module.finrank (ZMod 2) C.code = 1 := finrank_span_singleton hv0
  have heven : BinaryCode.IsEven C.code := by
    rw [BinaryCode.isEven_iff_one_mem_euclideanDual, mem_euclideanDual_span]
    rintro _ rfl
    decide
  have hlt : (⊥ : TriorthogonalCode (Fin 2)) < C := by
    rw [TriorthogonalCode.lt_iff]
    refine ⟨lt_of_le_of_ne bot_le fun h ↦ ?_, by simp⟩
    have hd := congrArg (fun M : LinearCode (ZMod 2) (Fin 2) ↦ Module.finrank (ZMod 2) M) h.symm
    rw [hdim, TriorthogonalCode.code_bot] at hd
    simp at hd
  exact ⟨C, hdim, heven, hlt, not_isMin_of_lt hlt⟩

/-- Characterization of minimal elements among nonzero triorthogonal codes
(`{C : TriorthogonalCode ι // 1 ≤ Module.finrank (ZMod 2) C.code}`): `C` is minimal among
nonzero triorthogonal codes iff `dim C = 1`. -/
theorem isMin_pos_triorthogonalCode_iff
    {C : {C : TriorthogonalCode ι // 1 ≤ Module.finrank (ZMod 2) C.code}} :
    IsMin C ↔ Module.finrank (ZMod 2) C.1.code = 1 := by
  constructor
  · intro hmin
    by_contra hne1
    have h2 : 2 ≤ Module.finrank (ZMod 2) C.1.code := by
      have h1 := C.2
      omega
    obtain ⟨D, hle, hD, hhull, hdimD⟩ :=
      exists_triorthogonal_subcode_hull_le_finrank_sub_one C.1.isTriorthogonal h2
    let C' : {C : TriorthogonalCode ι // 1 ≤ Module.finrank (ZMod 2) C.code} :=
      ⟨⟨D, hD⟩, by dsimp; omega⟩
    have hle' : C' ≤ C := Subtype.mk_le_mk.mpr ⟨hle, hhull⟩
    have heq : C' = C := le_antisymm hle' (hmin hle')
    have hcode : D = C.1.code := congrArg (fun X ↦ X.1.code) heq
    rw [hcode] at hdimD
    omega
  · intro hdim1 C' hle
    have hcode_le : C'.1.code ≤ C.1.code := (Subtype.mk_le_mk.mp hle).1
    have hdim_le : Module.finrank (ZMod 2) C'.1.code ≤ Module.finrank (ZMod 2) C.1.code :=
      Submodule.finrank_mono hcode_le
    have hdim_eq : Module.finrank (ZMod 2) C'.1.code = Module.finrank (ZMod 2) C.1.code := by
      have h1 := C'.2
      omega
    have hcode_eq : C'.1.code = C.1.code := Submodule.eq_of_le_of_finrank_eq hcode_le hdim_eq
    have hC_eq : C' = C := Subtype.ext (TriorthogonalCode.ext hcode_eq)
    exact hC_eq ▸ le_rfl

/-- Counterexample among nonzero triorthogonal codes in `𝔽₂³`: the `[3, 1, 3]` repetition code
`Span{![1, 1, 1]}` has all nonzero coordinates and is minimal among nonzero triorthogonal codes,
yet is not an even code. -/
theorem counterexample_minimal_odd_in_pos :
    ∃ C : {C : TriorthogonalCode (Fin 3) // 1 ≤ Module.finrank (ZMod 2) C.code},
      IsMin C ∧ ¬ BinaryCode.IsEven C.1.code := by
  let v : Fin 3 → ZMod 2 := ![1, 1, 1]
  have hv0 : v ≠ 0 := by decide
  have hdim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v}) = 1 :=
    finrank_span_singleton hv0
  let C : {C : TriorthogonalCode (Fin 3) // 1 ≤ Module.finrank (ZMod 2) C.code} :=
    ⟨⟨Submodule.span (ZMod 2) {v}, isTriorthogonalCode_span_singleton v⟩, by dsimp; omega⟩
  refine ⟨C, isMin_pos_triorthogonalCode_iff.mpr hdim, ?_⟩
  rw [BinaryCode.isEven_iff]
  push Not
  refine ⟨v, Submodule.mem_span_singleton_self v, ?_⟩
  have hw : hammingNorm v = 3 := by decide
  rw [hw]
  decide

/-- Necessary condition for maximality in `TriorthogonalCode ι`: if `C` is maximal in `𝒯`, then
`(C^{⋆ 2})^⊥ = Hull(C)`. -/
theorem euclideanDual_schurSquare_eq_hull_of_isMax {C : TriorthogonalCode ι}
    (hmax : IsMax C) :
    C.code.schurSquare.euclideanDual = C.code.hull := by
  apply le_antisymm
  · intro v hv
    have hv_dual : v ∈ C.code.euclideanDual :=
      euclideanDual_schurSquare_le_euclideanDual C.code hv
    let D : LinearCode (ZMod 2) ι := C.code ⊔ Submodule.span (ZMod 2) {v}
    have hD : IsTriorthogonalCode D := isTriorthogonalCode_sup_singleton C.isTriorthogonal hv
    have hle : C ≤ ⟨D, hD⟩ := ⟨le_sup_left, hull_le_hull_sup_singleton hv_dual⟩
    have heq : ⟨D, hD⟩ ≤ C := hmax hle
    have hvC : v ∈ C.code :=
      heq.1 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
    exact mem_hull_iff.mpr ⟨hvC, hv_dual⟩
  · exact ((isCSSTPair_def C.code C.code.hull).mp C.isTriorthogonal.isCSSTPair_hull).2

/-- Appending a vector `v` as an additional row to a triorthogonal generator matrix `G` of `C`
produces a triorthogonal matrix if and only if `v ∈ (C^{⋆ 2})^⊥`. -/
theorem isTriorthogonalMatrix_extendRow_iff_mem_euclideanDual_schurSquare {ρ : Type*} [Fintype ρ]
    {C : LinearCode (ZMod 2) ι} {G : Matrix ρ ι (ZMod 2)}
    (hgen : C.IsGeneratorMatrix G) (hG : IsTriorthogonalMatrix G) (v : ι → ZMod 2) :
    IsTriorthogonalMatrix (Matrix.fromRows G (Matrix.of fun _ : Unit ↦ v)) ↔
      v ∈ C.schurSquare.euclideanDual := by
  have hrowC : ∀ r : ρ, G.row r ∈ C := fun r ↦ by
    rw [← (LinearCode.isGeneratorMatrix_def C G).mp hgen]
    exact Matrix.row_mem_generatedBy G r
  constructor
  · intro hG'
    obtain ⟨_, _, h10, h110, _⟩ := (isTriorthogonalMatrix_fromRows_iff G _).mp hG'
    rw [← (LinearCode.isGeneratorMatrix_def C G).mp hgen, generatedBy_eq_span_rows,
      schurSquare_span, mem_euclideanDual_span]
    rintro _ ⟨_, ⟨r₁, rfl⟩, _, ⟨r₂, rfl⟩, rfl⟩
    rw [← even_hammingNorm_mul_iff_dotProduct_eq_zero]
    by_cases h12 : r₁ = r₂
    · subst h12
      have hsq : G.row r₁ * G.row r₁ = G.row r₁ :=
        funext fun j ↦ (by decide : ∀ x : ZMod 2, x * x = x) (G.row r₁ j)
      rw [hsq]
      simpa using h10 r₁ ()
    · simpa using h110 r₁ r₂ () h12
  · intro hv
    rw [isTriorthogonalMatrix_fromRows_iff]
    refine ⟨hG, isTriorthogonalMatrix_iff.mpr ?_, fun r _ ↦ ?_, fun r₁ r₂ _ _ ↦ ?_,
      fun _ j₁ j₂ h12 ↦ absurd (Subsingleton.elim j₁ j₂) h12⟩
    · exact ⟨fun u₁ u₂ h ↦ absurd (Subsingleton.elim u₁ u₂) h,
        fun u₁ u₂ _ h _ _ ↦ absurd (Subsingleton.elim u₁ u₂) h⟩
    · rw [even_hammingNorm_mul_iff_dotProduct_eq_zero]
      exact mem_euclideanDual.mp hv (G.row r) (le_schurSquare_of_zmod_two C (hrowC r))
    · rw [even_hammingNorm_mul_iff_dotProduct_eq_zero]
      exact mem_euclideanDual.mp hv (G.row r₁ * G.row r₂)
        (mul_mem_schurSquare (hrowC r₁) (hrowC r₂))

/-- Exact generator-row extension maximality characterization: for any triorthogonal generator
matrix `G` of `C`, no vector `v ∉ C` can be appended to `G` to form a triorthogonal matrix if and
only if `(C^{⋆ 2})^⊥ = Hull(C)`. -/
theorem rowExtension_maximal_iff_euclideanDual_schurSquare_eq_hull {ρ : Type*} [Fintype ρ]
    {C : LinearCode (ZMod 2) ι} {G : Matrix ρ ι (ZMod 2)}
    (hgen : C.IsGeneratorMatrix G) (hG : IsTriorthogonalMatrix G) :
    (∀ v : ι → ZMod 2,
      IsTriorthogonalMatrix (Matrix.fromRows G (Matrix.of fun _ : Unit ↦ v)) → v ∈ C) ↔
      C.schurSquare.euclideanDual = C.hull := by
  have hC : IsTriorthogonalCode C := IsTriorthogonalCode.of_isGeneratorMatrix hgen hG
  have hhull_le_left : C.hull ≤ C.schurSquare.euclideanDual :=
    ((isCSSTPair_def C C.hull).mp hC.isCSSTPair_hull).2
  constructor
  · intro hmax
    apply le_antisymm _ hhull_le_left
    intro v hv
    have hvC : v ∈ C :=
      hmax v ((isTriorthogonalMatrix_extendRow_iff_mem_euclideanDual_schurSquare hgen hG v).mpr hv)
    exact mem_hull_iff.mpr ⟨hvC, euclideanDual_schurSquare_le_euclideanDual C hv⟩
  · intro heq v hG'
    have hv : v ∈ C.schurSquare.euclideanDual :=
      (isTriorthogonalMatrix_extendRow_iff_mem_euclideanDual_schurSquare hgen hG v).mp hG'
    rw [heq] at hv
    exact hull_le_left C hv

/-! ### `[11, 5]_2` counterexample to poset sufficiency in `T:min_max`(2) -/

private def weight35Cols11 : Fin 11 → Fin 5 → ZMod 2
  | ⟨0, _⟩ => ![1, 1, 1, 0, 0]
  | ⟨1, _⟩ => ![1, 1, 0, 1, 0]
  | ⟨2, _⟩ => ![1, 1, 0, 0, 1]
  | ⟨3, _⟩ => ![1, 0, 1, 1, 0]
  | ⟨4, _⟩ => ![1, 0, 1, 0, 1]
  | ⟨5, _⟩ => ![1, 0, 0, 1, 1]
  | ⟨6, _⟩ => ![0, 1, 1, 1, 0]
  | ⟨7, _⟩ => ![0, 1, 1, 0, 1]
  | ⟨8, _⟩ => ![0, 1, 0, 1, 1]
  | ⟨9, _⟩ => ![0, 0, 1, 1, 1]
  | ⟨10, _⟩ => ![1, 1, 1, 1, 1]

private def weight35Matrix11 : Matrix (Fin 5) (Fin 11) (ZMod 2) :=
  Matrix.of fun i j ↦ weight35Cols11 j i

private lemma isTriorthogonalMatrix_weight35Matrix11 :
    IsTriorthogonalMatrix weight35Matrix11 := by
  rw [isTriorthogonalMatrix_iff]
  decide

private lemma isOddRowMatrix_weight35Matrix11 :
    IsOddRowMatrix weight35Matrix11 := by
  rw [isOddRowMatrix_def]
  decide

private lemma linearIndependent_weight35Matrix11 :
    LinearIndependent (ZMod 2) weight35Matrix11.row := by
  rw [Fintype.linearIndependent_iff]
  have hdec : ∀ a : Fin 5 → ZMod 2,
      (∑ i : Fin 5, a i • weight35Matrix11.row i) = 0 → ∀ i : Fin 5, a i = 0 := by
    decide
  exact hdec

private lemma one_eq_sum_rows_weight35Matrix11 :
    (1 : Fin 11 → ZMod 2) = ∑ i : Fin 5, weight35Matrix11.row i := by
  decide

private lemma single_mem_schurSquare_weight35 :
    ∀ j : Fin 11,
      Pi.single j (1 : ZMod 2) ∈ weight35Matrix11.generatedBy.schurSquare := by
  let C11 := weight35Matrix11.generatedBy
  have hrow : ∀ i : Fin 5, weight35Matrix11.row i ∈ C11 :=
    Matrix.row_mem_generatedBy weight35Matrix11
  have hone : (1 : Fin 11 → ZMod 2) ∈ C11 := by
    rw [one_eq_sum_rows_weight35Matrix11]
    exact Submodule.sum_mem _ fun i _ ↦ hrow i
  have hpair : ∀ j : Fin 10, ∃ p q : Fin 5,
      Pi.single j.castSucc (1 : ZMod 2) =
        ((1 : Fin 11 → ZMod 2) + weight35Matrix11.row p) *
          ((1 : Fin 11 → ZMod 2) + weight35Matrix11.row q) := by
    decide
  have hcast : ∀ j : Fin 10, Pi.single j.castSucc (1 : ZMod 2) ∈ C11.schurSquare := fun j ↦ by
    obtain ⟨p, q, hpq⟩ := hpair j
    rw [hpq]
    exact mul_mem_schurSquare (C11.add_mem hone (hrow p)) (C11.add_mem hone (hrow q))
  intro j
  refine Fin.lastCases ?_ hcast j
  have h10 : Pi.single (Fin.last 10) (1 : ZMod 2) =
      (1 : Fin 11 → ZMod 2) + ∑ i : Fin 10, Pi.single i.castSucc (1 : ZMod 2) := by
    decide
  rw [h10]
  exact C11.schurSquare.add_mem (le_schurSquare_of_zmod_two C11 hone)
    (Submodule.sum_mem _ fun i _ ↦ hcast i)

/-- Concrete `[11, 5]_2` triorthogonal code `C < TriorthogonalCode.univ` (`Fin 11`) whose columns
are the `11` vectors in `𝔽₂⁵` of Hamming weight `3` or `5`, refuting poset-maximality sufficiency
of `(C^{⋆ 2})^⊥ = Hull(C)` and multi-step hull-preserving impossibility when `1 ∈ C^{⋆ 2}`: `C` has
`dim C = 5`, `C.hull = ⊥ = univ.hull`, `1 ∈ C^{⋆ 2}`, and `(C^{⋆ 2})^⊥ = ⊥ = C.hull`, yet
`C < TriorthogonalCode.univ` in `TriorthogonalCode (Fin 11)` (so `¬ IsMax C`). -/
theorem counterexample_max_triorthogonal_not_sufficient :
    ∃ (C : TriorthogonalCode (Fin 11)) (G : Matrix (Fin 5) (Fin 11) (ZMod 2)),
      C.code.IsGeneratorMatrix G ∧
      Module.finrank (ZMod 2) C.code = 5 ∧
      Set.range G.col =
        {w : Fin 5 → ZMod 2 | hammingNorm w = 3 ∨ hammingNorm w = 5} ∧
      C.code.hull = ⊥ ∧
      (TriorthogonalCode.univ : TriorthogonalCode (Fin 11)).code.hull = ⊥ ∧
      (1 : Fin 11 → ZMod 2) ∈ C.code.schurSquare ∧
      C.code.schurSquare.euclideanDual = C.code.hull ∧
      C < (TriorthogonalCode.univ : TriorthogonalCode (Fin 11)) ∧
      ¬ IsMax C := by
  have hgen : weight35Matrix11.generatedBy.IsGeneratorMatrix weight35Matrix11 :=
    Matrix.isGeneratorMatrix_generatedBy weight35Matrix11
  have htri : IsTriorthogonalCode weight35Matrix11.generatedBy := by
    rw [isTriorthogonalCode_def]
    exact ⟨5, weight35Matrix11, hgen, linearIndependent_weight35Matrix11,
      isTriorthogonalMatrix_weight35Matrix11⟩
  let C : TriorthogonalCode (Fin 11) := ⟨weight35Matrix11.generatedBy, htri⟩
  have hdim : Module.finrank (ZMod 2) C.code = 5 := by
    have hcard := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      hgen linearIndependent_weight35Matrix11
    rw [Fintype.card_fin] at hcard
    exact hcard.symm
  have hcols : Set.range weight35Matrix11.col =
      {w : Fin 5 → ZMod 2 | hammingNorm w = 3 ∨ hammingNorm w = 5} := by
    ext w
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    have hdec : (∃ j : Fin 11, weight35Matrix11.col j = w) ↔
        (hammingNorm w = 3 ∨ hammingNorm w = 5) := by
      revert w
      decide
    exact hdec
  have hhull : C.code.hull = ⊥ := by
    rw [← isTriorthogonalMatrix_weight35Matrix11.generatedBy_evenRows_eq_hull hgen,
      generatedBy_eq_span_rows, eq_bot_iff, Submodule.span_le]
    rintro _ ⟨⟨r, hr⟩, rfl⟩
    have hodd := (isOddRowMatrix_def weight35Matrix11).mp isOddRowMatrix_weight35Matrix11 r
    exact absurd hr (Nat.not_even_iff_odd.mpr hodd)
  have hsq_top : C.code.schurSquare = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ j : Fin 11, x j • Pi.single j (1 : ZMod 2) := by
      ext i
      simp [Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (single_mem_schurSquare_weight35 j)
  have hlt_top : C < (TriorthogonalCode.univ : TriorthogonalCode (Fin 11)) := by
    rw [TriorthogonalCode.lt_iff]
    refine ⟨lt_of_le_of_ne le_top fun htop ↦ ?_, by simp [hhull]⟩
    have hd := congrArg (fun M : LinearCode (ZMod 2) (Fin 11) ↦ Module.finrank (ZMod 2) M) htop
    rw [hdim, TriorthogonalCode.code_univ] at hd
    simp at hd
  refine ⟨C, weight35Matrix11, hgen, hdim, hcols, hhull, by simp, ?_, ?_, hlt_top,
    not_isMax_of_lt hlt_top⟩
  · rw [hsq_top]
    exact Submodule.mem_top
  · rw [hsq_top, euclideanDual_top_eq_bot, hhull]

end MinMax

/-! ### Single-step extension corollary (`1 ∈ C^{⋆ 2}`) and CSS-T second-component maximality -/
section Corollaries

variable {ι : Type*} [Fintype ι]

/-- Single-step extension when `1 ∈ C^{⋆ 2}`: if `C` is triorthogonal, `1 ∈ C^{⋆ 2}`, and
`v ∈ (C^{⋆ 2})^⊥ \ C`, then `C ⊔ Span{v}` is triorthogonal and strictly enlarges the hull
(`C.hull < (C ⊔ Span{v}).hull`). -/
theorem single_step_extension_strict_hull_of_one_mem_schurSquare
    {C : LinearCode (ZMod 2) ι} (hC : IsTriorthogonalCode C)
    (hone : (1 : ι → ZMod 2) ∈ C.schurSquare)
    {v : ι → ZMod 2} (hv : v ∈ C.schurSquare.euclideanDual) (hvC : v ∉ C) :
    IsTriorthogonalCode (C ⊔ Submodule.span (ZMod 2) {v}) ∧
      C.hull < (C ⊔ Submodule.span (ZMod 2) {v}).hull := by
  have heven_dual : BinaryCode.IsEven C.schurSquare.euclideanDual :=
    (one_mem_iff_isEven_euclideanDual C.schurSquare).mp hone
  have heven : Even (hammingNorm v) := BinaryCode.isEven_iff.mp heven_dual v hv
  have hv_dual : v ∈ C.euclideanDual := euclideanDual_schurSquare_le_euclideanDual C hv
  have hhull := hull_sup_singleton_of_even hv_dual heven
  refine ⟨isTriorthogonalCode_sup_singleton hC hv, ?_⟩
  rw [hhull]
  refine lt_of_le_of_ne le_sup_left fun heq ↦ hvC ?_
  have hv_mem : v ∈ C.hull ⊔ Submodule.span (ZMod 2) {v} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
  exact hull_le_left C (heq ▸ hv_mem)

/-- Generator-row extension when `1 ∈ C^{⋆ 2}`: if `G` is a triorthogonal generator matrix of `C`,
`1 ∈ C^{⋆ 2}`, `v ∉ C`, and appending `v` to `G` yields a triorthogonal matrix, then
`C ⊔ Span{v}` is triorthogonal and strictly enlarges the hull. -/
theorem rowExtension_strict_hull_of_one_mem_schurSquare {ρ : Type*} [Fintype ρ]
    {C : LinearCode (ZMod 2) ι} {G : Matrix ρ ι (ZMod 2)}
    (hgen : C.IsGeneratorMatrix G) (hG : IsTriorthogonalMatrix G)
    (hone : (1 : ι → ZMod 2) ∈ C.schurSquare)
    {v : ι → ZMod 2} (hvC : v ∉ C)
    (hG' : IsTriorthogonalMatrix (Matrix.fromRows G (Matrix.of fun _ : Unit ↦ v))) :
    IsTriorthogonalCode (C ⊔ Submodule.span (ZMod 2) {v}) ∧
      C.hull < (C ⊔ Submodule.span (ZMod 2) {v}).hull :=
  single_step_extension_strict_hull_of_one_mem_schurSquare
    (IsTriorthogonalCode.of_isGeneratorMatrix hgen hG) hone
    ((isTriorthogonalMatrix_extendRow_iff_mem_euclideanDual_schurSquare hgen hG v).mp hG') hvC

/-- If `1 ∈ C^{⋆ 2}`, then no vector `v ∈ (C^{⋆ 2})^⊥ \ C` produces a single-step extension
`C' = C ⊔ Span{v}` with `C'.hull = C.hull`. -/
theorem no_single_step_extension_without_hull_change_of_one_mem_schurSquare
    {C : LinearCode (ZMod 2) ι} (hone : (1 : ι → ZMod 2) ∈ C.schurSquare) :
    ¬ ∃ v ∈ C.schurSquare.euclideanDual,
      v ∉ C ∧ (C ⊔ Submodule.span (ZMod 2) {v}).hull = C.hull := by
  rintro ⟨v, hv, hvC, hhull_eq⟩
  have heven_dual : BinaryCode.IsEven C.schurSquare.euclideanDual :=
    (one_mem_iff_isEven_euclideanDual C.schurSquare).mp hone
  have heven : Even (hammingNorm v) := BinaryCode.isEven_iff.mp heven_dual v hv
  have hv_dual : v ∈ C.euclideanDual := euclideanDual_schurSquare_le_euclideanDual C hv
  have hhull := hull_sup_singleton_of_even hv_dual heven
  rw [hhull_eq] at hhull
  have hv_mem : v ∈ C.hull ⊔ Submodule.span (ZMod 2) {v} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
  exact hvC (hull_le_left C (hhull ▸ hv_mem))

/-- For every binary triorthogonal code `C`, the CSS-T pair `(C, C.hull)` is maximal in the second
component with respect to the CSS-T poset. -/
theorem isMaxSecond_csstPair_hull {C : LinearCode (ZMod 2) ι} (hC : IsTriorthogonalCode C) :
    (⟨C, C.hull, hC.isCSSTPair_hull⟩ : CSSTPair ι).IsMaxSecond := by
  rw [CSSTPair.isMaxSecond_iff]
  exact hC.relativeHull_schurSquare_eq_hull.symm

/-- Odd-weight propagation on `quantumTriorthogonalCode`: adjoining an odd-weight
`v ∈ (C^{⋆ 2})^⊥` increases logical qubit dimension from `k` to `k + 1` while preserving the
CSS-T minimum-distance lower bound `d_∞(C ⊔ C^⊥)`. -/
theorem corollary_propagation_odd {C : LinearCode (ZMod 2) ι}
    (hC : IsTriorthogonalCode C) {v : ι → ZMod 2}
    (hv : v ∈ C.schurSquare.euclideanDual) (hodd : Odd (hammingNorm v)) :
    let C' := C ⊔ Submodule.span (ZMod 2) {v}
    IsTriorthogonalCode C' ∧
    Module.finrank ℂ (quantumTriorthogonalCode C') =
      2 ^ (Module.finrank (ZMod 2) C - Module.finrank (ZMod 2) C.hull + 1) ∧
    Set.hammingMinDistENat ((C' ⊔ C'.euclideanDual : LinearCode (ZMod 2) ι) : Set (ι → ZMod 2)) =
      Set.hammingMinDistENat ((C ⊔ C.euclideanDual : LinearCode (ZMod 2) ι) : Set (ι → ZMod 2)) ∧
    Set.hammingMinDistENat ((C ⊔ C.euclideanDual : LinearCode (ZMod 2) ι) : Set (ι → ZMod 2)) ≤
      cssDistENat C' C'.hull ∧
    cssDistENat C' C'.hull ≤ cssDistENat C C.hull := by
  dsimp only
  rw [quantumTriorthogonalCode_def]
  exact corollary_propagation_odd_css hC hv hodd

/-- Even-weight propagation on `quantumTriorthogonalCode`: adjoining an even-weight
`v ∈ (C^{⋆ 2})^⊥` preserves the Hilbert-space dimension of `quantumTriorthogonalCode` while
non-strictly increasing the CSS-T minimum-distance lower bound `d_∞(C ⊔ C^⊥)`. -/
theorem remark_propagation_even {C : LinearCode (ZMod 2) ι}
    (hC : IsTriorthogonalCode C) {v : ι → ZMod 2}
    (hv : v ∈ C.schurSquare.euclideanDual) (heven : Even (hammingNorm v)) :
    let C' := C ⊔ Submodule.span (ZMod 2) {v}
    IsTriorthogonalCode C' ∧
    Module.finrank ℂ (quantumTriorthogonalCode C') =
      Module.finrank ℂ (quantumTriorthogonalCode C) ∧
    Set.hammingMinDistENat ((C ⊔ C.euclideanDual : LinearCode (ZMod 2) ι) : Set (ι → ZMod 2)) ≤
      Set.hammingMinDistENat
        ((C' ⊔ C'.euclideanDual : LinearCode (ZMod 2) ι) : Set (ι → ZMod 2)) := by
  dsimp only
  by_cases hvC : v ∈ C
  · have hsup : C ⊔ Submodule.span (ZMod 2) {v} = C :=
      sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem v C).mpr hvC)
    rw [hsup]
    exact ⟨hC, rfl, le_rfl⟩
  · rw [quantumTriorthogonalCode_def, quantumTriorthogonalCode_def]
    obtain ⟨h1, _, _, h4, h5⟩ := remark_propagation_even_css hC hv heven hvC
    exact ⟨h1, h4, h5⟩

/-- Second-component maximality of `triorthogonalCSSTPair hC` in the CSS-T poset. -/
theorem triorthogonalCSSTPair_isMaxSecond {C : LinearCode (ZMod 2) ι}
    (hC : IsTriorthogonalCode C) :
    (triorthogonalCSSTPair hC).IsMaxSecond := by
  rw [triorthogonalCSSTPair_def]
  exact isMaxSecond_csstPair_hull hC

/-! ### Explicit negations of unqualified literal statements -/

/-- Explicit negation of the unqualified literal reading of Corollary 3.15 (`C:prop`): it is false
that for all finite types `ι`, binary triorthogonal codes `C`, and odd-weight vectors
`v ∈ (C^{⋆ 2})^⊥`, adjoining `v` preserves the exact CSS minimum distance `cssDist`. -/
theorem not_forall_propagation_odd_preserves_cssDist :
    ¬ ∀ (n : ℕ) (C : LinearCode (ZMod 2) (Fin n)) (v : Fin n → ZMod 2),
      IsTriorthogonalCode C →
      v ∈ C.schurSquare.euclideanDual →
      Odd (hammingNorm v) →
      cssDist (C ⊔ Submodule.span (ZMod 2) {v}) (C ⊔ Submodule.span (ZMod 2) {v}).hull =
        cssDist C C.hull := by
  intro h
  obtain ⟨C, v, hC, hv, hodd, _, h3, h1⟩ := counterexample_propagation_odd_cssDist_drop
  have heq := h 16 C v hC hv hodd
  omega

/-- Explicit negation of the unqualified literal reading of Theorem 3.18(1) (`T:min_max`(1)):
in `TriorthogonalCode (Fin 2)`, being a `1`-dimensional even code does not imply `IsMin`. -/
theorem not_isMin_of_finrank_eq_one_of_isEven :
    ¬ ∀ C : TriorthogonalCode (Fin 2),
      Module.finrank (ZMod 2) C.code = 1 → BinaryCode.IsEven C.code → IsMin C := by
  intro h
  obtain ⟨C, hdim, heven, _, hnotmin⟩ := counterexample_minimal_even_not_min
  exact hnotmin (h C hdim heven)

/-- Explicit negation of the unqualified literal reading of Theorem 3.18(1) on nonzero codes:
among nonzero triorthogonal codes on `Fin 3`, minimality does not imply evenness. -/
theorem not_isEven_of_isMin_pos_triorthogonalCode :
    ¬ ∀ C : {C : TriorthogonalCode (Fin 3) // 1 ≤ Module.finrank (ZMod 2) C.code},
      IsMin C → BinaryCode.IsEven C.1.code := by
  intro h
  obtain ⟨C, hmin, hnoteven⟩ := counterexample_minimal_odd_in_pos
  exact hnoteven (h C hmin)

/-- Explicit negation of the unqualified literal reading of Theorem 3.18(2) (`T:min_max`(2)) and
Corollary 3.19: `(C^{⋆ 2})^⊥ = Hull(C)` (even with `1 ∈ C^{⋆ 2}`) does not imply `IsMax C` or
the non-existence of a strictly larger triorthogonal code `D` with `D.hull = C.hull`. -/
theorem not_isMax_of_euclideanDual_schurSquare_eq_hull :
    ¬ ∀ C : TriorthogonalCode (Fin 11),
      (1 : Fin 11 → ZMod 2) ∈ C.code.schurSquare →
      C.code.schurSquare.euclideanDual = C.code.hull →
      IsMax C ∧ ¬ ∃ D : TriorthogonalCode (Fin 11), C < D ∧ D.code.hull = C.code.hull := by
  intro h
  obtain ⟨C, _, _, _, _, hhullC, hhullUniv, hone, hdual, hlt, hnotmax⟩ :=
    counterexample_max_triorthogonal_not_sufficient
  exact hnotmax (h C hone hdual).1

end Corollaries

end Papers.arxiv_2408_02916
