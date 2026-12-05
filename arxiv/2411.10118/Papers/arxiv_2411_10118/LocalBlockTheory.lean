module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender K. Jain, André Leroy, Ajit Iqbal
   Singh, "Products of Idempotents in Banach Algebras of Operators", arXiv:2411.10118
   (arXiv:2411.10118v1), https://arxiv.org/abs/2411.10118v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachUniversality.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2411_10118.IdempotentIndexBounds

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Local Block Representations, Topological Dimension, and Minimal Residual Operators

This module formalizes Section 3.2 (Definition 3.10, Remark 3.11, Theorem 3.12, and Remark 3.13)
of Surender K. Jain, André Leroy, and Ajit Iqbal Singh,
*Products of Idempotents in Banach Algebras of Operators* (`arXiv:2411.10118v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2411_10118.hasNonzeroRightAnnihilator_blockOp_upper_iff` and
  `Papers.arxiv_2411_10118.IsLocalBlockRep.hasNonzeroRightAnnihilator_iff`: three-way
  characterization of nonzero right annihilators in local block representations (Definition 3.10).
* `Papers.arxiv_2411_10118.topDim_submodule_eq_of_dense`,
  `Papers.arxiv_2411_10118.topDim_topologicalClosure_eq`,
  `Papers.arxiv_2411_10118.topDim_eq_card_hilbertBasis`,
  `Papers.arxiv_2411_10118.topDim_le_iff_exists_isometry_adjoint_comp_eq_id`,
  `Papers.arxiv_2411_10118.topDim_le_of_isComplementedSubspaceIso`,
  `Papers.arxiv_2411_10118.isComplementedSubspaceIso_hilbert_iff_topDim_le`, and
  `Papers.arxiv_2411_10118.topDim_range_le`: topological dimension invariance, Hilbert-basis
  cardinality, and essential containment $\mathcal{K} \subset_e \mathcal{L}$ (Remark 3.11).
* `Papers.arxiv_2411_10118.minimal_factorization_range_first_mem_properComplemented`,
  `Papers.arxiv_2411_10118.minimal_factorization_isLocalBlockRep_and_idemp`,
  `Papers.arxiv_2411_10118.minimal_factorization_localBlockResidual`, and
  `Papers.arxiv_2411_10118.exists_minimal_factorization_not_isCompl_range_first_ker_last`:
  Theorem 3.12 and $\mathbb{C}^3$ counterexample to the parenthetical
  $\mathcal{L} = \mathcal{N}(E_t)$.
* `Papers.arxiv_2411_10118.localBlockIdemp_mul_eq_zero_iff`,
  `Papers.arxiv_2411_10118.localBlockIdemp_mul_eq_upper_iff_exists_localBlockResidual`,
  `Papers.arxiv_2411_10118.exists_localBlockIdemp_mul_lower_ne_zero`,
  `Papers.arxiv_2411_10118.ker_localBlockResidual_ne_bot_iff`,
  `nonempty_diff_left_of_range_localBlockResidual_le`,
  `nonempty_closure_range_localBlockResidual_diff_left`,
  `mem_inf_left_range_localBlockResidual_iff`,
  `nonempty_left_diff_range_localBlockResidual_of_sup_ne_top`,
  `nonempty_left_diff_closure_range_localBlockResidual_of_closure_sup_ne_top`, and
  `exists_counterexample_remark_residual_range_diff_necessity`: right-annihilator parameterization
  of $Q_B$, range-incomparability criteria and $\mathbb{C}^2$ counterexample for
  $\mathcal{K} \setminus \mathcal{K}' \neq \emptyset$, and nullspace criteria for $T_{B,C,D}$
  (Remark 3.13).

## Source correspondence

* Section 3.2 (lines 861–1029): `\label{Decomposition for a non regular operator}`
  (Definition 3.10), Remark 3.11(i)–(iv), `\label{rem:17}` (Theorem 3.12), and Remark 3.13(i)–(iv).

## Formalization Notes

* Theorem 3.12 (`\label{rem:17}`, line 905 in `arXiv:2411.10118v1`): parenthetical
  $\mathcal{L} = \mathcal{N}(E_t)$ need not complement $\mathcal{K} = \mathcal{R}(E_1)$, refuted
  on $\mathbb{C}^3$ (`exists_minimal_factorization_not_isCompl_range_first_ker_last`).
* Remark 3.13(i) (line 979 in `arXiv:2411.10118v1`): for $B \neq 0$, right annihilators of $Q_B$
  have the form $\begin{bmatrix} -BC & -BD \\ C & D \end{bmatrix}$ rather than
  $\begin{bmatrix} 0 & 0 \\ C & D \end{bmatrix}$ (`localBlockIdemp_mul_eq_zero_iff`,
  `exists_localBlockIdemp_mul_lower_ne_zero`).
* Remark 3.13(iii) (line 998 in `arXiv:2411.10118v1`): $\mathcal{R}(T_1 - B C) +
  \mathcal{R}(T_2 - B D) \neq \mathcal{K}$ (or properness of its closure in $\mathcal{K}$) is
  sufficient (`nonempty_left_diff_range_localBlockResidual_of_sup_ne_top`,
  `nonempty_left_diff_closure_range_localBlockResidual_of_closure_sup_ne_top`) rather than
  necessary for $\mathcal{K} \setminus \mathcal{K}' \neq \emptyset$ (exact intersection criterion
  in `mem_inf_left_range_localBlockResidual_iff`; refuted on $\mathbb{C}^2$ in
  `exists_counterexample_remark_residual_range_diff_necessity`).
-/

public section

universe u

namespace Papers.arxiv_2411_10118

open Set Submodule ContinuousLinearMap
open scoped InnerProductSpace

private lemma ne_bot_of_mem_ne_zero {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {p : Submodule ℂ M} {x : M} (hx : x ∈ p) (hx0 : x ≠ 0) : p ≠ ⊥ :=
  fun h => hx0 ((Submodule.mem_bot ℂ).mp (h ▸ hx))

private noncomputable def coordCLM {n : ℕ} (i : Fin n) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).toContinuousLinearMap

@[simp] private lemma coordCLM_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℂ (Fin n)) :
    coordCLM i x = x i := rfl

/-! ### 1. Right-Annihilator Criterion in Local Block Representations (Definition 3.10) -/

section Def310

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Three-way characterization of `HasNonzeroRightAnnihilator (blockOp hKL T₁ T₂ 0 0)`. -/
theorem hasNonzeroRightAnnihilator_blockOp_upper_iff {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K) (T₂ : L →L[ℂ] K) :
    HasNonzeroRightAnnihilator (blockOp hKL T₁ T₂ 0 0) ↔
      LinearMap.ker (T₁ : K →ₗ[ℂ] K) ≠ ⊥ ∨ LinearMap.ker (T₂ : L →ₗ[ℂ] K) ≠ ⊥ ∨
        LinearMap.range (T₁ : K →ₗ[ℂ] K) ⊓ LinearMap.range (T₂ : L →ₗ[ℂ] K) ≠ ⊥ := by
  rw [hasNonzeroRightAnnihilator_iff_ker_ne_bot]
  constructor
  · intro hker
    obtain ⟨x, hx_ker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    let k : K := K.projectionOntoL L hKL x; let l : L := L.projectionOntoL K hKL.symm x
    have hx_eq : (k : X) + (l : X) = x := Submodule.projectionL_add_projectionL_eq_self hKL x
    have hkl_zero : T₁ k + T₂ l = 0 := by
      have hTx : blockOp hKL T₁ T₂ 0 0 ((k : X) + (l : X)) = 0 := hx_eq.symm ▸ hx_ker
      exact ((blockOp_apply_add_eq_zero_iff hKL T₁ T₂ 0 0 k l).mp hTx).1
    by_cases hk0 : T₁ k = 0
    · have hl0 : T₂ l = 0 := by simpa [hk0] using hkl_zero
      by_cases hk_vec : k = 0
      · have hl_vec : l ≠ 0 := fun hl_vec => hx0 (by rw [← hx_eq, hk_vec, hl_vec]; simp)
        exact Or.inr (Or.inl (ne_bot_of_mem_ne_zero hl0 hl_vec))
      · exact Or.inl (ne_bot_of_mem_ne_zero hk0 hk_vec)
    · refine Or.inr (Or.inr (ne_bot_of_mem_ne_zero ⟨⟨k, rfl⟩, ⟨-l, ?_⟩⟩ hk0))
      change T₂ (-l) = T₁ k; rw [map_neg, eq_neg_of_add_eq_zero_left hkl_zero]
  · rintro (h1 | h2 | h12)
    · obtain ⟨k, hk_ker, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
      have hk0' : T₁ k = 0 := hk_ker
      exact ne_bot_of_mem_ne_zero
        (show blockOp hKL T₁ T₂ 0 0 (k : X) = 0 by simp [hk0']) fun h => hk0 (Subtype.ext h)
    · obtain ⟨l, hl_ker, hl0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
      have hl0' : T₂ l = 0 := hl_ker
      exact ne_bot_of_mem_ne_zero
        (show blockOp hKL T₁ T₂ 0 0 (l : X) = 0 by simp [hl0']) fun h => hl0 (Subtype.ext h)
    · obtain ⟨y, ⟨⟨k, hk⟩, ⟨l, hl⟩⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h12
      change T₁ k = y at hk; change T₂ l = y at hl
      have hk0 : k ≠ 0 := by rintro rfl; exact hy0 (by simpa using hk.symm)
      refine ne_bot_of_mem_ne_zero (x := (k : X) + ((-l : L) : X)) ?_ fun hsum0 => ?_
      · change blockOp hKL T₁ T₂ 0 0 ((k : X) + ((-l : L) : X)) = 0
        rw [blockOp_apply_add_eq_zero_iff]; exact ⟨by simp [hk, hl], by simp⟩
      · have heq : (k : X) = (l : X) := by simpa using eq_neg_of_add_eq_zero_left hsum0
        exact hk0 (Subtype.ext ((Submodule.mem_bot ℂ).mp
          (hKL.isCompl.inf_eq_bot ▸ (⟨k.2, heq ▸ l.2⟩ : (k : X) ∈ K ⊓ L))))

/-- Right-annihilator criterion specialized to `h : IsLocalBlockRep T K L`. -/
theorem IsLocalBlockRep.hasNonzeroRightAnnihilator_iff {K L : Submodule ℂ X} {T : X →L[ℂ] X}
    (h : IsLocalBlockRep T K L) :
    HasNonzeroRightAnnihilator T ↔
      LinearMap.ker (block11 h.isTopCompl T : K →ₗ[ℂ] K) ≠ ⊥ ∨
        LinearMap.ker (block12 h.isTopCompl T : L →ₗ[ℂ] K) ≠ ⊥ ∨
        LinearMap.range (block11 h.isTopCompl T : K →ₗ[ℂ] K) ⊓
          LinearMap.range (block12 h.isTopCompl T : L →ₗ[ℂ] K) ≠ ⊥ := by
  conv_lhs => rw [h.eq_blockOp]
  exact hasNonzeroRightAnnihilator_blockOp_upper_iff h.isTopCompl _ _

end Def310

/-! ### 2. Topological Dimension and Essential Containment (Remark 3.11) -/

section Remark311

/-- Topological dimension is preserved upon passing to any dense subspace of a complex normed
space. -/
theorem topDim_submodule_eq_of_dense {G : Type u} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (G₁ : Submodule ℂ G) (hG₁ : Dense (G₁ : Set G)) :
    topDim ℂ G₁ = topDim ℂ G := by
  apply le_antisymm
  · obtain ⟨S₀, hS₀_dense, hS₀_card⟩ := exists_dense_span_card_eq_topDim ℂ G
    by_cases hfin : S₀.Finite
    · have hfd_span : FiniteDimensional ℂ (Submodule.span ℂ S₀) :=
        Module.Finite.span_of_finite ℂ hfin
      have hspan_top : Submodule.span ℂ S₀ = ⊤ := by
        rw [← (Submodule.span ℂ S₀).isClosed_of_finiteDimensional.submodule_topologicalClosure_eq]
        exact (Submodule.dense_iff_topologicalClosure_eq_top).mp hS₀_dense
      have : FiniteDimensional ℂ (⊤ : Submodule ℂ G) := hspan_top ▸ hfd_span
      have : FiniteDimensional ℂ G := Module.Finite.equiv Submodule.topEquiv
      have hG₁_top : G₁ = ⊤ := by
        rw [← G₁.isClosed_of_finiteDimensional.submodule_topologicalClosure_eq]
        exact (Submodule.dense_iff_topologicalClosure_eq_top).mp hG₁
      let e : G₁ ≃L[ℂ] G :=
        ContinuousLinearEquiv.equivOfInverse G₁.subtypeL
          ((ContinuousLinearMap.id ℂ G).codRestrict G₁ fun _ => hG₁_top ▸ trivial)
          (fun _ => Subtype.ext rfl) (fun _ => rfl)
      exact (topDim_congr e).le
    · have hinf : S₀.Infinite := hfin
      have : Infinite S₀ := hinf.to_subtype
      have haleph : Cardinal.aleph0 ≤ Cardinal.mk S₀ := Cardinal.aleph0_le_mk S₀
      have hex : ∀ p : S₀ × ULift.{u} ℕ,
          ∃ g : G₁, dist (g : G) (p.1 : G) < 1 / ((p.2.down : ℝ) + 1) := fun ⟨s, m⟩ => by
        obtain ⟨y, hydist, hyG₁⟩ := Metric.dense_iff.mp hG₁ (s : G)
          (1 / ((m.down : ℝ) + 1)) (by positivity)
        exact ⟨⟨y, hyG₁⟩, Metric.mem_ball.mp hydist⟩
      choose φ hφ using hex
      let S₁ : Set G₁ := Set.range φ
      let W : Submodule ℂ G := ((Submodule.span ℂ S₁).map G₁.subtype).topologicalClosure
      have hS₀_le_W : S₀ ⊆ (W : Set G) := fun x hx => by
        let s : S₀ := ⟨x, hx⟩
        have hclW : IsClosed (W : Set G) :=
          ((Submodule.span ℂ S₁).map G₁.subtype).isClosed_topologicalClosure
        rw [← hclW.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        refine ⟨(φ (s, ULift.up n) : G), subset_closure ?_, ?_⟩
        · exact ⟨φ (s, ULift.up n), Submodule.subset_span ⟨(s, ULift.up n), rfl⟩, rfl⟩
        · rw [dist_comm]; exact (hφ (s, ULift.up n)).trans hn
      have hW_top : W = ⊤ := by
        rw [← top_le_iff, ← (Submodule.dense_iff_topologicalClosure_eq_top).mp hS₀_dense]
        exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hS₀_le_W)
          ((Submodule.span ℂ S₁).map G₁.subtype).isClosed_topologicalClosure
      have hd_map : Dense (((Submodule.span ℂ S₁).map G₁.subtype : Submodule ℂ G) : Set G) :=
        (Submodule.dense_iff_topologicalClosure_eq_top).mpr hW_top
      have hd_S₁ : Dense ((Submodule.span ℂ S₁ : Submodule ℂ G₁) : Set G₁) := by
        rw [Metric.dense_iff]; intro y ε hε
        obtain ⟨_, hz_dist, ⟨w, hw_span, rfl⟩⟩ := Metric.dense_iff.mp hd_map (y : G) ε hε
        exact ⟨w, by simpa [Metric.mem_ball, Subtype.dist_eq] using hz_dist, hw_span⟩
      have hcard_S₁ : Cardinal.mk S₁ ≤ Cardinal.mk S₀ := by
        calc Cardinal.mk S₁ ≤ Cardinal.mk (S₀ × ULift.{u} ℕ) := Cardinal.mk_range_le
          _ = Cardinal.mk S₀ * Cardinal.mk (ULift.{u} ℕ) := by
            simpa only [Cardinal.lift_id] using Cardinal.mk_prod S₀ (ULift.{u} ℕ)
          _ = Cardinal.mk S₀ * Cardinal.aleph0 := by simp
          _ = Cardinal.mk S₀ := Cardinal.mul_eq_left haleph haleph Cardinal.aleph0_ne_zero
      rw [← hS₀_card]
      exact (topDim_le_of_dense_span hd_S₁).trans hcard_S₁
  · obtain ⟨S₁, hS₁_dense, hS₁_card⟩ := exists_dense_span_card_eq_topDim ℂ G₁
    rw [← hS₁_card]
    have hd_range : DenseRange (Subtype.val : G₁ → G) :=
      fun x => by simpa [Subtype.range_coe_subtype] using hG₁ x
    have hd : Dense ((Submodule.span ℂ (Subtype.val '' S₁) : Submodule ℂ G) : Set G) := by
      change Dense ((Submodule.span ℂ (G₁.subtype '' S₁) : Submodule ℂ G) : Set G)
      rw [← LinearMap.map_span, Submodule.map_coe]
      exact hd_range.dense_image continuous_subtype_val hS₁_dense
    exact (topDim_le_of_dense_span hd).trans Cardinal.mk_image_le

/-- `topDim` of the topological closure of any submodule equals `topDim` of the submodule. -/
theorem topDim_topologicalClosure_eq {G : Type u} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (M : Submodule ℂ G) :
    topDim ℂ M.topologicalClosure = topDim ℂ M := by
  let M' : Submodule ℂ M.topologicalClosure := M.comap M.topologicalClosure.subtype
  have hd : Dense (M' : Set M.topologicalClosure) := by
    rw [Metric.dense_iff]; intro z ε hε
    obtain ⟨m, hmM, hdist⟩ := Metric.mem_closure_iff.mp z.2 ε hε
    exact ⟨⟨m, Submodule.le_topologicalClosure M hmM⟩,
      by simpa [Metric.mem_ball, Subtype.dist_eq, dist_comm] using hdist, hmM⟩
  let incM : M →L[ℂ] M' :=
    { toLinearMap := { toFun := fun x => ⟨⟨x.1, Submodule.le_topologicalClosure M x.2⟩, x.2⟩
                       map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      cont := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
  let outM : M' →L[ℂ] M :=
    { toLinearMap := { toFun := fun x => ⟨x.1.1, x.2⟩
                       map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      cont := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
  let e : M ≃L[ℂ] M' := ContinuousLinearEquiv.equivOfInverse incM outM (fun _ => rfl) (fun _ => rfl)
  rw [← topDim_submodule_eq_of_dense M' hd, topDim_congr e]

/-- On a complex inner product space `H`, `topDim ℂ H` equals the cardinality of any Hilbert basis
`b : HilbertBasis ι ℂ H` indexed in the same universe. -/
theorem topDim_eq_card_hilbertBasis {H ι : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) :
    topDim ℂ H = Cardinal.mk ι := by
  apply le_antisymm
  · exact (topDim_le_of_dense_span
      ((Submodule.dense_iff_topologicalClosure_eq_top).mpr b.dense_span)).trans Cardinal.mk_range_le
  · obtain ⟨S, hS_dense, hS_card⟩ := exists_dense_span_card_eq_topDim ℂ H
    rw [← hS_card]
    by_cases hfin : S.Finite
    · have : FiniteDimensional ℂ (Submodule.span ℂ S) := Module.Finite.span_of_finite ℂ hfin
      have hspan_top : Submodule.span ℂ S = ⊤ := by
        rw [← (Submodule.span ℂ S).isClosed_of_finiteDimensional.submodule_topologicalClosure_eq]
        exact (Submodule.dense_iff_topologicalClosure_eq_top).mp hS_dense
      calc Cardinal.mk ι ≤ Module.rank ℂ H := b.orthonormal.linearIndependent.cardinal_le_rank
        _ = Module.rank ℂ (⊤ : Submodule ℂ H) :=
          LinearEquiv.rank_eq (Submodule.topEquiv : (⊤ : Submodule ℂ H) ≃ₗ[ℂ] H).symm
        _ = Module.rank ℂ (Submodule.span ℂ S) := by rw [hspan_top]
        _ ≤ Cardinal.mk S := rank_span_le S
    · have hinf : S.Infinite := hfin
      have : Infinite S := hinf.to_subtype
      have haleph : Cardinal.aleph0 ≤ Cardinal.mk S := Cardinal.aleph0_le_mk S
      let supp : S → Set ι := fun s =>
        Function.support (fun i : ι => ⟪(s : H), b i⟫_ℂ * ⟪b i, (s : H)⟫_ℂ)
      have hcount : ∀ s : S, Cardinal.mk (supp s) ≤ Cardinal.aleph0 := fun s =>
        Cardinal.mk_le_aleph0_iff.mpr (b.summable_inner_mul_inner (s : H) (s : H)).countable_support
      have hsurj : Function.Surjective (fun p : (s : S) × supp s => p.2.1) := fun i => by
        by_contra hnone; push Not at hnone
        have hall_zero : ∀ s : S, ⟪b i, (s : H)⟫_ℂ = 0 := fun s => by
          by_contra hne
          have hne_conj : ⟪(s : H), b i⟫_ℂ ≠ 0 := by
            rw [← inner_conj_symm]; exact star_ne_zero.mpr hne
          exact hnone ⟨s, ⟨i, mul_ne_zero hne_conj hne⟩⟩ rfl
        let Ki : Submodule ℂ H := LinearMap.ker (innerSL ℂ (b i) : H →ₗ[ℂ] ℂ)
        have hKi_top : Ki = ⊤ := by
          rw [← top_le_iff, ← (Submodule.dense_iff_topologicalClosure_eq_top).mp hS_dense]
          exact Submodule.topologicalClosure_minimal _
            (Submodule.span_le.mpr fun x hx => hall_zero ⟨x, hx⟩) (innerSL ℂ (b i)).isClosed_ker
        have hbi_mem : b i ∈ Ki := by rw [hKi_top]; trivial
        have hnorm0 : b i = 0 := inner_self_eq_zero.mp hbi_mem
        have hn1 := b.orthonormal.1 i; rw [hnorm0, norm_zero] at hn1; exact zero_ne_one hn1
      calc Cardinal.mk ι ≤ Cardinal.mk ((s : S) × supp s) := Cardinal.mk_le_of_surjective hsurj
        _ = Cardinal.sum (fun s : S => Cardinal.mk (supp s)) := Cardinal.mk_sigma _
        _ ≤ Cardinal.sum (fun _ : S => Cardinal.aleph0) := Cardinal.sum_le_sum _ _ hcount
        _ = Cardinal.mk S * Cardinal.aleph0 := Cardinal.sum_const' _ _
        _ = Cardinal.mk S := Cardinal.mul_eq_left haleph haleph Cardinal.aleph0_ne_zero

/-- For complete complex Hilbert spaces `H` and `H'`, `topDim ℂ H ≤ topDim ℂ H'` iff there exists
an isometry `J : H →L[ℂ] H'` with `J.adjoint ∘L J = .id ℂ H`. -/
theorem topDim_le_iff_exists_isometry_adjoint_comp_eq_id {H H' : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] :
    topDim ℂ H ≤ topDim ℂ H' ↔
      ∃ J : H →L[ℂ] H', Isometry J ∧ J.adjoint ∘L J = .id ℂ H := by
  constructor
  · intro hle
    obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
    obtain ⟨w', b', -⟩ := exists_hilbertBasis ℂ H'
    rw [topDim_eq_card_hilbertBasis b, topDim_eq_card_hilbertBasis b'] at hle
    obtain ⟨f, hf⟩ := (Cardinal.le_def w w').mp hle
    have hv : Orthonormal ℂ (fun i : w => b' (f i)) := b'.orthonormal.comp f hf
    let J₀ : H →ₗᵢ[ℂ] H' := hv.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry
    refine ⟨J₀.toContinuousLinearMap, J₀.isometry, ?_⟩
    ext x; refine ext_inner_right ℂ fun y => ?_
    change ⟪J₀.toContinuousLinearMap.adjoint (J₀ x), y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left]; exact J₀.inner_map_map x y
  · rintro ⟨J, -, hJ⟩
    exact topDim_le_of_surjective_continuousLinearMap J.adjoint fun x =>
      ⟨J x, DFunLike.congr_fun hJ x⟩

/-- Complemented-subspace embeddability implies `topDim ℂ G ≤ topDim ℂ G'`. -/
theorem topDim_le_of_isComplementedSubspaceIso {G G' : Type u}
    [TopologicalSpace G] [AddCommGroup G] [Module ℂ G]
    [TopologicalSpace G'] [AddCommGroup G'] [Module ℂ G']
    (h : ContinuousLinearMap.IsComplementedSubspaceIso ℂ G G') :
    topDim ℂ G ≤ topDim ℂ G' := by
  obtain ⟨M, ⟨P, hP⟩, ⟨e⟩⟩ :=
    ContinuousLinearMap.isComplementedSubspaceIso_iff_exists_closedComplemented.mp h
  rw [topDim_congr e]
  exact topDim_le_of_surjective_continuousLinearMap P fun m => ⟨m, hP m⟩

/-- On complete complex Hilbert spaces, `IsComplementedSubspaceIso` is equivalent to `topDim`
inequality. -/
theorem isComplementedSubspaceIso_hilbert_iff_topDim_le {H H' : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] :
    ContinuousLinearMap.IsComplementedSubspaceIso ℂ H H' ↔ topDim ℂ H ≤ topDim ℂ H' := by
  refine ⟨topDim_le_of_isComplementedSubspaceIso, fun hle => ?_⟩
  obtain ⟨J, -, hJ⟩ := topDim_le_iff_exists_isometry_adjoint_comp_eq_id.mp hle
  exact ContinuousLinearMap.isComplementedSubspaceIso_iff.mpr ⟨J, J.adjoint, hJ⟩

/-- `topDim` of `range A` is at most `topDim ℂ G`. -/
theorem topDim_range_le {G G' : Type u}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup G'] [NormedSpace ℂ G']
    (A : G →L[ℂ] G') :
    topDim ℂ (LinearMap.range (A : G →ₗ[ℂ] G')) ≤ topDim ℂ G :=
  topDim_le_of_surjective_continuousLinearMap
    (A.codRestrict (LinearMap.range (A : G →ₗ[ℂ] G')) (LinearMap.mem_range_self (A : G →ₗ[ℂ] G')))
    fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩

/-- `topDim` of the closure of `range A` is at most `topDim ℂ G`. -/
theorem topDim_topologicalClosure_range_le {G G' : Type u}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup G'] [NormedSpace ℂ G']
    (A : G →L[ℂ] G') :
    topDim ℂ (LinearMap.range (A : G →ₗ[ℂ] G')).topologicalClosure ≤ topDim ℂ G := by
  rw [topDim_topologicalClosure_eq]; exact topDim_range_le A

end Remark311

/-! ### 3. Minimal Factorization Residuals and Right Annihilators (Theorem 3.12 & Remark 3.13) -/

section Theorem312AndRemark313

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma list_ofFn_prod_head_mul_tail {M : Type*} [Monoid M] {t : ℕ} (ht : 1 ≤ t)
    (E : Fin t → M) :
    E ⟨0, by omega⟩ * (List.ofFn (fun j : Fin (t - 1) => E ⟨j.1 + 1, by omega⟩)).prod =
      (List.ofFn E).prod := by
  cases t with
  | zero => omega
  | succ m => simp [List.ofFn_succ]; rfl

/-- In a minimal idempotent factorization of length `t ≥ 2`, `range (E 0)` is topologically
complemented by `ker (E 0)` and belongs to `properComplementedSubspaces ℂ X`. -/
theorem minimal_factorization_range_first_mem_properComplemented
    {t : ℕ} (ht : 2 ≤ t) {T : X →L[ℂ] X} {E : Fin t → (X →L[ℂ] X)}
    (hE : IsMinimalIdempotentFactorization T E) :
    (LinearMap.range (E ⟨0, by omega⟩ : X →ₗ[ℂ] X)).IsTopCompl
        (LinearMap.ker (E ⟨0, by omega⟩ : X →ₗ[ℂ] X)) ∧
      LinearMap.range (E ⟨0, by omega⟩ : X →ₗ[ℂ] X) ∈ properComplementedSubspaces ℂ X := by
  obtain ⟨ht1, hE_idem, hE_prod, hT_idx⟩ := isMinimalIdempotentFactorization_iff.mp hE
  let E₀ := E ⟨0, by omega⟩
  have hE₀_idem : IsIdempotentElem E₀ := hE_idem ⟨0, by omega⟩
  have htopCompl := hE₀_idem.isTopCompl
  let S := (List.ofFn (fun j : Fin (t - 1) => E ⟨j.1 + 1, by omega⟩)).prod
  have hTS : E₀ * S = T := (list_ofFn_prod_head_mul_tail ht1 E).trans hE_prod
  refine ⟨htopCompl, mem_properComplementedSubspaces_iff.mpr ⟨?_, ?_, htopCompl.closedComplemented⟩⟩
  · intro hbot
    have hE₀0 : E₀ = 0 := ContinuousLinearMap.ext fun x =>
      (Submodule.mem_bot ℂ).mp (hbot ▸ ⟨x, rfl⟩)
    have hT0 : T = 0 := by rw [← hTS, hE₀0, zero_mul]
    rw [hT0, IsIdempotentElem.idempotentIndex_eq_one IsIdempotentElem.zero] at hT_idx
    have ht_one : t = 1 := by exact_mod_cast hT_idx.symm
    omega
  · intro htop
    have hE₀1 : E₀ = 1 := ContinuousLinearMap.ext fun x => by
      rcases (show x ∈ LinearMap.range (E₀ : X →ₗ[ℂ] X) by rw [htop]; trivial) with ⟨y, rfl⟩
      exact DFunLike.congr_fun hE₀_idem y
    have hS_pow : T ∈ idempotentPow (X →L[ℂ] X) (t - 1) :=
      mem_idempotentPow_iff.mpr
        ⟨fun j => E ⟨j.1 + 1, by omega⟩, fun j => hE_idem _, by rw [← hTS, hE₀1, one_mul]⟩
    have hle := idempotentIndex_le_of_mem_idempotentPow (by omega : 1 ≤ t - 1) hS_pow
    rw [hT_idx, Nat.cast_le] at hle; omega

/-- Local block representation and canonical form of `E₀` for a minimal idempotent factorization
of length `t ≥ 2`. -/
theorem minimal_factorization_isLocalBlockRep_and_idemp
    {t : ℕ} (ht : 2 ≤ t) {T : X →L[ℂ] X} {E : Fin t → (X →L[ℂ] X)}
    (hE : IsMinimalIdempotentFactorization T E) {L : Submodule ℂ X}
    (hKL : (LinearMap.range (E ⟨0, by omega⟩ : X →ₗ[ℂ] X)).IsTopCompl L) :
    IsLocalBlockRep T (LinearMap.range (E ⟨0, by omega⟩ : X →ₗ[ℂ] X)) L ∧
      ∃ B : L →L[ℂ] LinearMap.range (E ⟨0, by omega⟩ : X →ₗ[ℂ] X),
        E ⟨0, by omega⟩ = localBlockIdemp hKL B := by
  obtain ⟨-, hK_prop⟩ := minimal_factorization_range_first_mem_properComplemented ht hE
  obtain ⟨ht1, hE_idem, hE_prod, hT_idx⟩ := isMinimalIdempotentFactorization_iff.mp hE
  set K := LinearMap.range (E ⟨0, by omega⟩ : X →ₗ[ℂ] X)
  let E₀ := E ⟨0, by omega⟩
  let S := (List.ofFn (fun j : Fin (t - 1) => E ⟨j.1 + 1, by omega⟩)).prod
  have hTS : E₀ * S = T := (list_ofFn_prod_head_mul_tail ht1 E).trans hE_prod
  have hK_bot := (mem_properComplementedSubspaces_iff.mp hK_prop).1
  have hK_top := (mem_properComplementedSubspaces_iff.mp hK_prop).2.1
  have hT0 : T ≠ 0 := by
    rintro rfl; rw [IsIdempotentElem.idempotentIndex_eq_one IsIdempotentElem.zero] at hT_idx
    have ht_one : t = 1 := by exact_mod_cast hT_idx.symm
    omega
  have hleft : HasNonzeroLeftAnnihilator T := by
    refine hasNonzeroLeftAnnihilator_iff.mpr ⟨1 - E₀, fun h0 => ?_, ?_⟩
    · have hE₀1 : E₀ = 1 := (sub_eq_zero.mp h0).symm
      exact hK_top (eq_top_iff.mpr fun x _ => ⟨x, by simp [E₀, hE₀1]⟩)
    · rw [← hTS, ← mul_assoc, sub_mul, one_mul, (hE_idem ⟨0, by omega⟩).eq, sub_self, zero_mul]
  have hcl_le : (LinearMap.range (T : X →ₗ[ℂ] X)).topologicalClosure ≤ K :=
    Submodule.topologicalClosure_minimal _
      (by rintro _ ⟨x, rfl⟩; rw [← hTS]; exact ⟨S x, rfl⟩) hKL.isClosed
  exact ⟨isLocalBlockRep_iff.mpr
    ⟨hT0, hleft, isProperTopCompl_iff_left_proper.mpr ⟨hK_bot, hK_top, hKL⟩, hcl_le⟩,
    (mem_idempotentsWithRange_iff_exists_localBlockIdemp hKL E₀).mp
      (mem_idempotentsWithRange_iff.mpr ⟨hE_idem ⟨0, by omega⟩, rfl⟩)⟩

/-- Residual representation, exact idempotent index `t - 1`, and topological-dimension lower bound
for the tail product `S = E₂ ⋯ E_t` of a minimal idempotent factorization. -/
theorem minimal_factorization_localBlockResidual
    {t : ℕ} (ht : 2 ≤ t) {T : X →L[ℂ] X} {E : Fin t → (X →L[ℂ] X)}
    (hE : IsMinimalIdempotentFactorization T E) {L : Submodule ℂ X}
    (hKL : (LinearMap.range (E ⟨0, by omega⟩ : X →ₗ[ℂ] X)).IsTopCompl L)
    {B : L →L[ℂ] LinearMap.range (E ⟨0, by omega⟩ : X →ₗ[ℂ] X)}
    (hE₀ : E ⟨0, by omega⟩ = localBlockIdemp hKL B) :
    let K := LinearMap.range (E ⟨0, by omega⟩ : X →ₗ[ℂ] X)
    let S := (List.ofFn (fun j : Fin (t - 1) => E ⟨j.1 + 1, by omega⟩)).prod
    (∃ (C : K →L[ℂ] L) (D : L →L[ℂ] L),
      S = localBlockResidual hKL (block11 hKL T) (block12 hKL T) B C D) ∧
      idempotentIndex S = ((t - 1 : ℕ) : ℕ∞) ∧
      topDim ℂ (LinearMap.range (T : X →ₗ[ℂ] X)).topologicalClosure ≤
        topDim ℂ (LinearMap.range (S : X →ₗ[ℂ] X)) := by
  intro K S
  obtain ⟨ht1, hE_idem, hE_prod, hT_idx⟩ := isMinimalIdempotentFactorization_iff.mp hE
  have hTS : E ⟨0, by omega⟩ * S = T := (list_ofFn_prod_head_mul_tail ht1 E).trans hE_prod
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨block21 hKL S, block22 hKL S, ?_⟩
    have hmul : localBlockIdemp hKL B * S = T := hE₀ ▸ hTS
    have h11 : block11 hKL S + B ∘L block21 hKL S = block11 hKL T := by
      simpa [block11_mul] using congrArg (block11 hKL) hmul
    have h12 : block12 hKL S + B ∘L block22 hKL S = block12 hKL T := by
      simpa [block12_mul] using congrArg (block12 hKL) hmul
    rw [localBlockResidual_def]; conv_lhs => rw [← blockOp_blocks hKL S]
    rw [eq_sub_of_add_eq h11, eq_sub_of_add_eq h12]
  · have hle := idempotentIndex_le_of_mem_idempotentPow (by omega : 1 ≤ t - 1)
      (mem_idempotentPow_iff.mpr ⟨fun j => E ⟨j.1 + 1, by omega⟩, fun _ => hE_idem _, rfl⟩)
    apply le_antisymm hle
    have hmul_idx := idempotentIndex_mul_le (E ⟨0, by omega⟩) S
    rw [hTS, hT_idx, IsIdempotentElem.idempotentIndex_eq_one (hE_idem ⟨0, by omega⟩)] at hmul_idx
    cases hs_eq : idempotentIndex S with
    | top => simp
    | coe u =>
      rw [hs_eq] at hmul_idx
      have htu : t ≤ 1 + u := by exact_mod_cast hmul_idx
      exact Nat.cast_le.mpr (by omega)
  · rw [topDim_topologicalClosure_eq]
    let Φ : LinearMap.range (S : X →ₗ[ℂ] X) →L[ℂ] LinearMap.range (T : X →ₗ[ℂ] X) :=
      (E ⟨0, by omega⟩ ∘L (LinearMap.range (S : X →ₗ[ℂ] X)).subtypeL).codRestrict
        (LinearMap.range (T : X →ₗ[ℂ] X)) fun ⟨y, x, hx⟩ => by
          change S x = y at hx
          exact ⟨x, by rw [← hTS]; change E ⟨0, by omega⟩ (S x) = E ⟨0, by omega⟩ y; rw [hx]⟩
    refine topDim_le_of_surjective_continuousLinearMap Φ fun ⟨z, x, hx⟩ =>
      ⟨⟨S x, x, rfl⟩, Subtype.ext ?_⟩
    change E ⟨0, by omega⟩ (S x) = z; change T x = z at hx; rw [← hx, ← hTS]; rfl

/-- Counterexample on $\mathbb{C}^3$ showing that in a minimal idempotent factorization of length
`t = 2`, `ker (E 1)` need not complement `range (E 0)`. -/
theorem exists_minimal_factorization_not_isCompl_range_first_ker_last :
    ∃ (T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
      (E : Fin 2 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))),
      T ∈ idempotentIndexStratum
        (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) 2 ∧
        IsMinimalIdempotentFactorization T E ∧
        ¬ IsCompl (LinearMap.range
            (E 0 : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)))
          (LinearMap.ker
            (E 1 : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))) := by
  let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 (1 : ℂ)
  let e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 (1 : ℂ)
  let E₀ := (coordCLM (0 : Fin 3) + coordCLM 1).smulRight e₀ + (coordCLM 2).smulRight e₂
  let E₁ := (coordCLM (0 : Fin 3)).smulRight (e₀ + e₁)
  have hE₀ : IsIdempotentElem E₀ := by ext x j; fin_cases j <;> simp [E₀, e₀, e₂]
  have hE₁ : IsIdempotentElem E₁ := by ext x j; fin_cases j <;> simp [E₁, e₀, e₁]
  let T := E₀ * E₁
  have hT_not_idem : ¬ IsIdempotentElem T := fun hT => by
    have hk := congrArg (fun M : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) =>
      M e₀ 0) hT.eq
    simp [T, E₀, E₁, e₀, e₁, e₂] at hk
  let E : Fin 2 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) := ![E₀, E₁]
  have hE_idem : ∀ i, IsIdempotentElem (E i) := fun i => by fin_cases i <;> assumption
  have hE_prod : (List.ofFn E).prod = T := by simp [E, T]
  have hT_idx : idempotentIndex T = 2 :=
    le_antisymm
      (idempotentIndex_le_of_mem_idempotentPow (by decide : 1 ≤ 2)
        (mem_idempotentPow_iff.mpr ⟨E, hE_idem, hE_prod⟩))
      (two_le_idempotentIndex_iff.mpr hT_not_idem)
  refine ⟨T, E, mem_idempotentIndexStratum_iff.mpr ⟨by decide, hT_idx⟩,
    isMinimalIdempotentFactorization_iff.mpr ⟨by decide, hE_idem, hE_prod, hT_idx⟩,
    fun hcompl => ?_⟩
  have he₂_range : e₂ ∈ LinearMap.range
      (E 0 : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) :=
    ⟨e₂, by ext j; fin_cases j <;> simp [E, E₀, e₀, e₂]⟩
  have he₂_ker : e₂ ∈ LinearMap.ker
      (E 1 : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) := by
    change E₁ e₂ = 0; ext j; fin_cases j <;> simp [E₁, e₀, e₁, e₂]
  have he₂0 : e₂ = 0 := (Submodule.mem_bot ℂ).mp (hcompl.inf_eq_bot ▸ ⟨he₂_range, he₂_ker⟩)
  have h10 : (e₂ 2 : ℂ) = 0 := by simp [he₂0]
  simp [e₂] at h10

/-- Right annihilators of `localBlockIdemp hKL 0` are precisely `blockOp hKL 0 0 C D`. -/
theorem localBlockIdemp_zero_mul_eq_zero_iff {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) (R : X →L[ℂ] X) :
    localBlockIdemp hKL 0 * R = 0 ↔
      ∃ (C : K →L[ℂ] L) (D : L →L[ℂ] L), R = blockOp hKL 0 0 C D := by
  constructor
  · intro h0
    have h11 : block11 hKL R = 0 := by simpa [block11_mul] using congrArg (block11 hKL) h0
    have h12 : block12 hKL R = 0 := by simpa [block12_mul] using congrArg (block12 hKL) h0
    exact ⟨block21 hKL R, block22 hKL R, by conv_lhs => rw [← blockOp_blocks hKL R, h11, h12]⟩
  · rintro ⟨C, D, rfl⟩; rw [localBlockIdemp_def, blockOp_mul]; simp

/-- Right annihilators of `localBlockIdemp hKL B` are precisely
`blockOp hKL (-B ∘L C) (-B ∘L D) C D`. -/
theorem localBlockIdemp_mul_eq_zero_iff {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) (B : L →L[ℂ] K) (R : X →L[ℂ] X) :
    localBlockIdemp hKL B * R = 0 ↔
      ∃ (C : K →L[ℂ] L) (D : L →L[ℂ] L),
        R = blockOp hKL (-B ∘L C) (-B ∘L D) C D := by
  constructor
  · intro h0
    have h11 : block11 hKL R + B ∘L block21 hKL R = 0 := by
      simpa [block11_mul] using congrArg (block11 hKL) h0
    have h12 : block12 hKL R + B ∘L block22 hKL R = 0 := by
      simpa [block12_mul] using congrArg (block12 hKL) h0
    refine ⟨block21 hKL R, block22 hKL R, ?_⟩
    conv_lhs => rw [← blockOp_blocks hKL R]
    rw [eq_neg_of_add_eq_zero_left h11, eq_neg_of_add_eq_zero_left h12, ← neg_comp, ← neg_comp]
  · rintro ⟨C, D, rfl⟩; rw [localBlockIdemp_def, blockOp_mul]; simp

/-- Solutions `S` to `localBlockIdemp hKL B * S = blockOp hKL T₁ T₂ 0 0` are precisely
`localBlockResidual hKL T₁ T₂ B C D`. -/
theorem localBlockIdemp_mul_eq_upper_iff_exists_localBlockResidual {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K) (S : X →L[ℂ] X) :
    localBlockIdemp hKL B * S = blockOp hKL T₁ T₂ 0 0 ↔
      ∃ (C : K →L[ℂ] L) (D : L →L[ℂ] L), S = localBlockResidual hKL T₁ T₂ B C D := by
  constructor
  · intro hmul
    have h11 : block11 hKL S + B ∘L block21 hKL S = T₁ := by
      simpa [block11_mul] using congrArg (block11 hKL) hmul
    have h12 : block12 hKL S + B ∘L block22 hKL S = T₂ := by
      simpa [block12_mul] using congrArg (block12 hKL) hmul
    refine ⟨block21 hKL S, block22 hKL S, ?_⟩
    rw [localBlockResidual_def]; conv_lhs => rw [← blockOp_blocks hKL S]
    rw [eq_sub_of_add_eq h11, eq_sub_of_add_eq h12]
  · rintro ⟨C, D, rfl⟩; exact localBlockIdemp_mul_localBlockResidual hKL T₁ T₂ B C D

/-- Counterexample on $\mathbb{C}^2$ showing that for `B ≠ 0`, `blockOp hKL 0 0 C D` need not be a
right annihilator of `localBlockIdemp hKL B`. -/
theorem exists_localBlockIdemp_mul_lower_ne_zero :
    ∃ (K L : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) (hKL : K.IsTopCompl L)
      (B : L →L[ℂ] K) (C : K →L[ℂ] L) (D : L →L[ℂ] L),
      IsProperTopCompl K L ∧ localBlockIdemp hKL B * blockOp hKL 0 0 C D ≠ 0 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (coordCLM 0).smulRight e₀
  have hP : IsIdempotentElem P := by ext x j; fin_cases j <;> simp [P, e₀]
  let K := LinearMap.range (P : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
  let L := LinearMap.ker (P : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
  have hKL : K.IsTopCompl L := hP.isTopCompl
  have he₀K : e₀ ∈ K := ⟨e₀, by ext j; fin_cases j <;> simp [P, e₀]⟩
  have he₁L : e₁ ∈ L := by change P e₁ = 0; ext j; fin_cases j <;> simp [P, e₀, e₁]
  have hProper : IsProperTopCompl K L := by
    refine isProperTopCompl_iff_left_proper.mpr ⟨?_, ?_, hKL⟩
    · refine ne_bot_of_mem_ne_zero he₀K fun h0 => ?_
      have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h0; simp [e₀] at h
    · intro htop
      have h0 : e₁ = 0 :=
        (Submodule.mem_bot ℂ).mp (hKL.isCompl.inf_eq_bot ▸ ⟨htop ▸ trivial, he₁L⟩)
      have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) h0; simp [e₁] at h
  let B : L →L[ℂ] K := ((coordCLM 1).comp L.subtypeL).smulRight ⟨e₀, he₀K⟩
  refine ⟨K, L, hKL, B, 0, .id ℂ L, hProper, fun h0 => ?_⟩
  rw [localBlockIdemp_def, blockOp_mul] at h0
  have hB0 : B = 0 := by simpa using congrArg (block12 hKL) h0
  have h1 := congrArg (fun u : K => (u : EuclideanSpace ℂ (Fin 2)) 0)
    (DFunLike.congr_fun hB0 ⟨e₁, he₁L⟩)
  simp [B, e₀, e₁] at h1

/-- Residual idempotent index upper bound:
`idempotentIndex (blockOp hKL T₁ T₂ 0 0) ≤ idempotentIndex (localBlockResidual hKL T₁ T₂ B C D) + 1`
in `ℕ∞`. -/
theorem idempotentIndex_blockOp_upper_le_localBlockResidual_add_one {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K)
    (C : K →L[ℂ] L) (D : L →L[ℂ] L) :
    idempotentIndex (blockOp hKL T₁ T₂ 0 0) ≤
      idempotentIndex (localBlockResidual hKL T₁ T₂ B C D) + 1 := by
  rw [← localBlockIdemp_mul_localBlockResidual hKL T₁ T₂ B C D, add_comm,
    ← IsIdempotentElem.idempotentIndex_eq_one (isIdempotentElem_localBlockIdemp hKL B)]
  exact idempotentIndex_mul_le _ _

/-- Pointwise kernel membership for `localBlockResidual hKL T₁ T₂ B C D`, independent of `B`. -/
theorem mem_ker_localBlockResidual_add_iff {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K)
    (C : K →L[ℂ] L) (D : L →L[ℂ] L) (k : K) (l : L) :
    (k : X) + (l : X) ∈ LinearMap.ker (localBlockResidual hKL T₁ T₂ B C D : X →ₗ[ℂ] X) ↔
      T₁ k + T₂ l = 0 ∧ C k + D l = 0 := by
  change localBlockResidual hKL T₁ T₂ B C D ((k : X) + (l : X)) = 0 ↔ _
  rw [localBlockResidual_def, blockOp_apply_add_eq_zero_iff]
  have hlin : (T₁ - B ∘L C) k + (T₂ - B ∘L D) l = T₁ k + T₂ l - B (C k + D l) := by
    simp [sub_apply, comp_apply, map_add]; abel
  rw [hlin]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by simpa [h2] using h1, h2⟩, fun ⟨h1, h2⟩ => ⟨by simp [h1, h2], h2⟩⟩

/-- Exact characterization of a nontrivial nullspace for `localBlockResidual hKL T₁ T₂ B C D`. -/
theorem ker_localBlockResidual_ne_bot_iff {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K)
    (C : K →L[ℂ] L) (D : L →L[ℂ] L) :
    LinearMap.ker (localBlockResidual hKL T₁ T₂ B C D : X →ₗ[ℂ] X) ≠ ⊥ ↔
      ∃ (k : K) (l : L), (k, l) ≠ (0, 0) ∧ T₁ k + T₂ l = 0 ∧ C k + D l = 0 := by
  constructor
  · intro hker
    obtain ⟨x, hx_ker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    let k : K := K.projectionOntoL L hKL x; let l : L := L.projectionOntoL K hKL.symm x
    have hx_eq : (k : X) + (l : X) = x := Submodule.projectionL_add_projectionL_eq_self hKL x
    have hkl_ne : (k, l) ≠ (0, 0) := fun h00 => by
      obtain ⟨hk0, hl0⟩ := Prod.mk.inj h00; exact hx0 (by rw [← hx_eq, hk0, hl0]; simp)
    have hmem : (k : X) + (l : X) ∈
        LinearMap.ker (localBlockResidual hKL T₁ T₂ B C D : X →ₗ[ℂ] X) := hx_eq.symm ▸ hx_ker
    obtain ⟨hT, hCD⟩ := (mem_ker_localBlockResidual_add_iff hKL T₁ T₂ B C D k l).mp hmem
    exact ⟨k, l, hkl_ne, hT, hCD⟩
  · rintro ⟨k, l, hkl_ne, hT, hCD⟩
    refine ne_bot_of_mem_ne_zero
      ((mem_ker_localBlockResidual_add_iff hKL T₁ T₂ B C D k l).mpr ⟨hT, hCD⟩) fun hsum0 => ?_
    have heq : (k : X) = -(l : X) := eq_neg_of_add_eq_zero_left hsum0
    have hk0 : (k : X) = 0 := (Submodule.mem_bot ℂ).mp
      (hKL.isCompl.inf_eq_bot ▸ (⟨k.2, heq ▸ neg_mem l.2⟩ : (k : X) ∈ K ⊓ L))
    have hl0 : (l : X) = 0 := by simpa [hk0] using hsum0
    exact hkl_ne (Prod.ext (Subtype.ext hk0) (Subtype.ext hl0))

/-- Three-way sufficient condition for `ker (localBlockResidual hKL T₁ T₂ B C D) ≠ ⊥` and its
induced kernel/range intersection consequence. -/
theorem ker_localBlockResidual_ne_bot_of_three_way {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K)
    (C : K →L[ℂ] L) (D : L →L[ℂ] L)
    (hsuff : LinearMap.ker (T₁ : K →ₗ[ℂ] K) ⊓ LinearMap.ker (C : K →ₗ[ℂ] L) ≠ ⊥ ∨
      LinearMap.ker (T₂ : L →ₗ[ℂ] K) ⊓ LinearMap.ker (D : L →ₗ[ℂ] L) ≠ ⊥ ∨
      ∃ (k : K) (l : L), T₁ k = -T₂ l ∧ T₁ k ≠ 0 ∧ C k = -D l ∧ C k ≠ 0) :
    LinearMap.ker (localBlockResidual hKL T₁ T₂ B C D : X →ₗ[ℂ] X) ≠ ⊥ ∧
      (LinearMap.ker (T₁ : K →ₗ[ℂ] K) ≠ ⊥ ∨ LinearMap.ker (T₂ : L →ₗ[ℂ] K) ≠ ⊥ ∨
        (LinearMap.range (T₁ : K →ₗ[ℂ] K) ⊓ LinearMap.range (T₂ : L →ₗ[ℂ] K) ≠ ⊥ ∧
          LinearMap.range (C : K →ₗ[ℂ] L) ⊓ LinearMap.range (D : L →ₗ[ℂ] L) ≠ ⊥)) := by
  rw [ker_localBlockResidual_ne_bot_iff]
  rcases hsuff with h1 | h2 | ⟨k, l, hT_eq, hT_ne, hC_eq, hC_ne⟩
  · obtain ⟨k, ⟨hkT, hkC⟩, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    have hkT0 : T₁ k = 0 := hkT; have hkC0 : C k = 0 := hkC
    exact ⟨⟨k, 0, fun h => hk0 (Prod.mk.inj h).1, by simp [hkT0], by simp [hkC0]⟩,
      Or.inl (ne_bot_of_mem_ne_zero hkT hk0)⟩
  · obtain ⟨l, ⟨hlT, hlD⟩, hl0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
    have hlT0 : T₂ l = 0 := hlT; have hlD0 : D l = 0 := hlD
    exact ⟨⟨0, l, fun h => hl0 (Prod.mk.inj h).2, by simp [hlT0], by simp [hlD0]⟩,
      Or.inr (Or.inl (ne_bot_of_mem_ne_zero hlT hl0))⟩
  · have hk0 : k ≠ 0 := by rintro rfl; exact hT_ne (map_zero T₁)
    refine ⟨⟨k, l, fun h => hk0 (Prod.mk.inj h).1, add_eq_zero_iff_eq_neg.mpr hT_eq,
      add_eq_zero_iff_eq_neg.mpr hC_eq⟩, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
    · refine ne_bot_of_mem_ne_zero ⟨⟨k, rfl⟩, ⟨-l, ?_⟩⟩ hT_ne
      change T₂ (-l) = T₁ k; rw [map_neg, hT_eq]
    · refine ne_bot_of_mem_ne_zero ⟨⟨k, rfl⟩, ⟨-l, ?_⟩⟩ hC_ne
      change D (-l) = C k; rw [map_neg, hC_eq]

/-- Whenever `K'` contains the range of `localBlockResidual hKL T₁ T₂ B C D` and `(C, D) ≠ (0, 0)`,
the set difference `(K' : Set X) \ (K : Set X)` is nonempty. -/
theorem nonempty_diff_left_of_range_localBlockResidual_le {K L K' : Submodule ℂ X}
    (hKL : K.IsTopCompl L) {T₁ : K →L[ℂ] K} {T₂ B : L →L[ℂ] K}
    {C : K →L[ℂ] L} {D : L →L[ℂ] L}
    (hK' : LinearMap.range (localBlockResidual hKL T₁ T₂ B C D : X →ₗ[ℂ] X) ≤ K')
    (hCD : (C, D) ≠ (0, 0)) :
    ((K' : Set X) \ (K : Set X)).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
  have hle : LinearMap.range (localBlockResidual hKL T₁ T₂ B C D : X →ₗ[ℂ] X) ≤ K :=
    hK'.trans (SetLike.coe_subset_coe.mp hempty)
  obtain ⟨hC, hD⟩ := (range_le_left_iff_blocks_eq_zero hKL _).mp hle
  rw [block21_localBlockResidual] at hC
  rw [block22_localBlockResidual] at hD
  exact hCD (Prod.ext hC hD)

/-- Whenever `(C, D) ≠ (0, 0)`, the closure of the range of
`localBlockResidual hKL T₁ T₂ B C D` contains elements outside `K`. -/
theorem nonempty_closure_range_localBlockResidual_diff_left {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K)
    {C : K →L[ℂ] L} {D : L →L[ℂ] L} (hCD : (C, D) ≠ (0, 0)) :
    (((LinearMap.range (localBlockResidual hKL T₁ T₂ B C D : X →ₗ[ℂ] X)).topologicalClosure :
        Set X) \ (K : Set X)).Nonempty :=
  nonempty_diff_left_of_range_localBlockResidual_le hKL
    (LinearMap.range (localBlockResidual hKL T₁ T₂ B C D : X →ₗ[ℂ] X)).le_topologicalClosure hCD

/-- Characterization of `K ⊓ range (localBlockResidual hKL T₁ T₂ B C D)` via coupled block
equations `C k + D l = 0` and `(T₁ - B ∘L C) k + (T₂ - B ∘L D) l = ⟨x, hx⟩`. -/
theorem mem_inf_left_range_localBlockResidual_iff {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K)
    (C : K →L[ℂ] L) (D : L →L[ℂ] L) {x : X} :
    x ∈ K ⊓ LinearMap.range (localBlockResidual hKL T₁ T₂ B C D : X →ₗ[ℂ] X) ↔
      ∃ (hx : x ∈ K) (k : K) (l : L),
        C k + D l = 0 ∧ (T₁ - B ∘L C) k + (T₂ - B ∘L D) l = ⟨x, hx⟩ := by
  constructor
  · rintro ⟨hxK, y, hy⟩
    change localBlockResidual hKL T₁ T₂ B C D y = x at hy
    let k : K := K.projectionOntoL L hKL y
    let l : L := L.projectionOntoL K hKL.symm y
    have hy_eq : (k : X) + (l : X) = y := Submodule.projectionL_add_projectionL_eq_self hKL y
    have hS_eq :
        (((T₁ - B ∘L C) k + (T₂ - B ∘L D) l : K) : X) + ((C k + D l : L) : X) = x := by
      rw [← hy, ← hy_eq, localBlockResidual_def, map_add, blockOp_apply_left,
        blockOp_apply_right, Submodule.coe_add, Submodule.coe_add, add_add_add_comm]
    have hCD : C k + D l = 0 := by
      have hp := congrArg (L.projectionOntoL K hKL.symm) hS_eq
      rw [map_add, Submodule.projectionOntoL_apply_right hKL.symm _,
        Submodule.projectionOntoL_apply_left hKL.symm _, zero_add,
        show x = ((⟨x, hxK⟩ : K) : X) from rfl,
        Submodule.projectionOntoL_apply_right hKL.symm (⟨x, hxK⟩ : K)] at hp
      exact hp
    refine ⟨hxK, k, l, hCD, Subtype.ext ?_⟩
    simpa [hCD] using hS_eq
  · rintro ⟨hxK, k, l, hCD, h12⟩
    refine ⟨hxK, (k : X) + (l : X), ?_⟩
    change localBlockResidual hKL T₁ T₂ B C D ((k : X) + (l : X)) = x
    rw [localBlockResidual_def, map_add, blockOp_apply_left, blockOp_apply_right,
      add_add_add_comm]
    have h1 : ((T₁ - B ∘L C) k : X) + ((T₂ - B ∘L D) l : X) = x := by
      rw [← Submodule.coe_add, h12]
    have h2 : (C k : X) + (D l : X) = 0 := by
      rw [← Submodule.coe_add, hCD, Submodule.coe_zero]
    rw [h1, h2, add_zero]

private lemma projectionOntoL_localBlockResidual_mem_sup {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K) (T₂ B : L →L[ℂ] K)
    (C : K →L[ℂ] L) (D : L →L[ℂ] L) (y : X) :
    K.projectionOntoL L hKL (localBlockResidual hKL T₁ T₂ B C D y) ∈
      LinearMap.range (T₁ - B ∘L C : K →ₗ[ℂ] K) ⊔
        LinearMap.range (T₂ - B ∘L D : L →ₗ[ℂ] K) := by
  rw [localBlockResidual_def, blockOp_apply]
  simp only [map_add, Submodule.projectionOntoL_apply_left hKL,
    Submodule.projectionOntoL_apply_right hKL, add_zero]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩

/-- If `range (T₁ - B ∘L C) ⊔ range (T₂ - B ∘L D) ≠ ⊤` in `K`, then `K` is not contained in the
range of `localBlockResidual hKL T₁ T₂ B C D`. -/
theorem nonempty_left_diff_range_localBlockResidual_of_sup_ne_top {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) {T₁ : K →L[ℂ] K} {T₂ B : L →L[ℂ] K}
    {C : K →L[ℂ] L} {D : L →L[ℂ] L}
    (hsup : LinearMap.range (T₁ - B ∘L C : K →ₗ[ℂ] K) ⊔
      LinearMap.range (T₂ - B ∘L D : L →ₗ[ℂ] K) ≠ ⊤) :
    ((K : Set X) \
      (LinearMap.range (localBlockResidual hKL T₁ T₂ B C D : X →ₗ[ℂ] X) : Set X)).Nonempty := by
  have hex : ∃ k₀ : K, k₀ ∉ LinearMap.range (T₁ - B ∘L C : K →ₗ[ℂ] K) ⊔
      LinearMap.range (T₂ - B ∘L D : L →ₗ[ℂ] K) := by
    by_contra hall; push Not at hall; exact hsup (eq_top_iff.mpr fun k _ => hall k)
  obtain ⟨k₀, hk₀⟩ := hex
  refine ⟨(k₀ : X), k₀.2, ?_⟩
  rintro ⟨y, hy⟩
  change localBlockResidual hKL T₁ T₂ B C D y = (k₀ : X) at hy
  have hmem := projectionOntoL_localBlockResidual_mem_sup hKL T₁ T₂ B C D y
  rw [hy, Submodule.projectionOntoL_apply_left hKL k₀] at hmem
  exact hk₀ hmem

/-- If the closure of `range (T₁ - B ∘L C) ⊔ range (T₂ - B ∘L D)` is a proper subspace of `K`,
then `K` contains elements outside the closure of the range of
`localBlockResidual hKL T₁ T₂ B C D`. -/
theorem nonempty_left_diff_closure_range_localBlockResidual_of_closure_sup_ne_top
    {K L : Submodule ℂ X} (hKL : K.IsTopCompl L) {T₁ : K →L[ℂ] K} {T₂ B : L →L[ℂ] K}
    {C : K →L[ℂ] L} {D : L →L[ℂ] L}
    (hcl : (LinearMap.range (T₁ - B ∘L C : K →ₗ[ℂ] K) ⊔
      LinearMap.range (T₂ - B ∘L D : L →ₗ[ℂ] K)).topologicalClosure ≠ ⊤) :
    ((K : Set X) \
      ((LinearMap.range
        (localBlockResidual hKL T₁ T₂ B C D : X →ₗ[ℂ] X)).topologicalClosure :
          Set X)).Nonempty := by
  set N := LinearMap.range (T₁ - B ∘L C : K →ₗ[ℂ] K) ⊔
    LinearMap.range (T₂ - B ∘L D : L →ₗ[ℂ] K)
  have hex : ∃ k₀ : K, k₀ ∉ N.topologicalClosure := by
    by_contra hall; push Not at hall; exact hcl (eq_top_iff.mpr fun k _ => hall k)
  obtain ⟨k₀, hk₀⟩ := hex
  let pK : X →L[ℂ] K := K.projectionOntoL L hKL
  have hcomap_closed :
      IsClosed ((N.topologicalClosure.comap (pK : X →ₗ[ℂ] K) : Submodule ℂ X) : Set X) :=
    N.isClosed_topologicalClosure.preimage pK.continuous
  have hle_comap :
      (LinearMap.range (localBlockResidual hKL T₁ T₂ B C D : X →ₗ[ℂ] X)).topologicalClosure ≤
        N.topologicalClosure.comap (pK : X →ₗ[ℂ] K) := by
    refine Submodule.topologicalClosure_minimal _ ?_ hcomap_closed
    rintro _ ⟨y, rfl⟩
    exact Submodule.le_topologicalClosure _
      (projectionOntoL_localBlockResidual_mem_sup hKL T₁ T₂ B C D y)
  refine ⟨(k₀ : X), k₀.2, fun hmem => hk₀ ?_⟩
  have hp : pK (k₀ : X) ∈ N.topologicalClosure := hle_comap hmem
  simpa [pK, Submodule.projectionOntoL_apply_left hKL k₀] using hp

/-- Counterexample on $\mathbb{C}^2$ showing that for a local block representation
$T = \begin{bmatrix} 0 & T_2 \\ 0 & 0 \end{bmatrix} \in \mathcal{F}$ with nonzero right
annihilator, $B = 0$, $C = 0$, and $D = I_L$, the residual operator
$S = T_{B,C,D} \in \mathcal{F}$ and $K' = \overline{\mathcal{R}(S)} \in \widehat{\mathcal{K}}$
satisfy both $(K' \setminus K) \neq \emptyset$ and $(K \setminus K') \neq \emptyset$, even though
$\mathcal{R}(0 - B C) + \mathcal{R}(T_2 - B D) = K$. -/
theorem exists_counterexample_remark_residual_range_diff_necessity :
    ∃ (K L : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) (hKL : K.IsTopCompl L)
      (T₂ : L →L[ℂ] K),
      let T := blockOp hKL 0 T₂ 0 0
      let B : L →L[ℂ] K := 0
      let C : K →L[ℂ] L := 0
      let D : L →L[ℂ] L := .id ℂ L
      let S := localBlockResidual hKL 0 T₂ B C D
      let K' := (LinearMap.range
        (S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))).topologicalClosure
      IsProperTopCompl K L ∧ IsLocalBlockRep T K L ∧
        T ∈ properIdempotentProducts
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
        HasNonzeroRightAnnihilator T ∧ (C, D) ≠ (0, 0) ∧
        S ∈ properIdempotentProducts
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
        K' ∈ properComplementedSubspaces ℂ (EuclideanSpace ℂ (Fin 2)) ∧
        ((K' : Set (EuclideanSpace ℂ (Fin 2))) \
          (K : Set (EuclideanSpace ℂ (Fin 2)))).Nonempty ∧
        ((K : Set (EuclideanSpace ℂ (Fin 2))) \
          (K' : Set (EuclideanSpace ℂ (Fin 2)))).Nonempty ∧
        LinearMap.range ((0 : K →L[ℂ] K) - B ∘L C : K →ₗ[ℂ] K) ⊔
          LinearMap.range (T₂ - B ∘L D : L →ₗ[ℂ] K) = ⊤ := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (coordCLM 0).smulRight e₀
  have hP : IsIdempotentElem P := by ext x j; fin_cases j <;> simp [P, e₀]
  let K := LinearMap.range (P : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
  let L := LinearMap.ker (P : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
  have hKL : K.IsTopCompl L := hP.isTopCompl
  have he₀_ne : e₀ ≠ 0 := fun h0 => by
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h0; simp [e₀] at h
  have he₁_ne : e₁ ≠ 0 := fun h0 => by
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) h0; simp [e₁] at h
  have he₀K : e₀ ∈ K := ⟨e₀, by ext j; fin_cases j <;> simp [P, e₀]⟩
  have he₁L : e₁ ∈ L := by change P e₁ = 0; ext j; fin_cases j <;> simp [P, e₀, e₁]
  have hProper : IsProperTopCompl K L := by
    refine isProperTopCompl_iff_left_proper.mpr ⟨ne_bot_of_mem_ne_zero he₀K he₀_ne, ?_, hKL⟩
    intro htop
    exact he₁_ne ((Submodule.mem_bot ℂ).mp
      (hKL.isCompl.inf_eq_bot ▸ ⟨htop ▸ trivial, he₁L⟩))
  let T₂ : L →L[ℂ] K := ((coordCLM 1).comp L.subtypeL).smulRight ⟨e₀, he₀K⟩
  let T := blockOp hKL 0 T₂ 0 0
  let B : L →L[ℂ] K := 0
  let C : K →L[ℂ] L := 0
  let D : L →L[ℂ] L := .id ℂ L
  let S := localBlockResidual hKL 0 T₂ B C D
  let K' := (LinearMap.range
    (S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))).topologicalClosure
  have hT₂_ne0 : T₂ ≠ 0 := fun h0 => he₀_ne <| by
    have h := congrArg Subtype.val (DFunLike.congr_fun h0 ⟨e₁, he₁L⟩)
    simpa [T₂, e₁] using h
  have hT_ne0 : T ≠ 0 := fun h0 => hT₂_ne0 (by simpa [T] using congrArg (block12 hKL) h0)
  have hT_ne1 : T ≠ 1 := fun h1 => by
    have h11 : (0 : K →L[ℂ] K) = 1 := by simpa [T] using congrArg (block11 hKL) h1
    exact he₀_ne (by simpa using congrArg Subtype.val (DFunLike.congr_fun h11.symm ⟨e₀, he₀K⟩))
  have hD_ne0 : D ≠ 0 := fun h0 =>
    he₁_ne (by simpa [D] using congrArg Subtype.val (DFunLike.congr_fun h0 ⟨e₁, he₁L⟩))
  have hT_left : HasNonzeroLeftAnnihilator T := by
    refine hasNonzeroLeftAnnihilator_iff.mpr ⟨blockOp hKL 0 0 0 D, ?_, ?_⟩
    · intro h0; exact hD_ne0 (by simpa using congrArg (block22 hKL) h0)
    · dsimp only [T]; rw [blockOp_mul]; simp
  have hT_cl :
      (LinearMap.range
        (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))).topologicalClosure ≤ K :=
    Submodule.topologicalClosure_minimal _
      ((blockOp_range_le_left_iff hKL 0 T₂ 0 0).mpr ⟨rfl, rfl⟩) hKL.isClosed
  have hT_loc : IsLocalBlockRep T K L :=
    isLocalBlockRep_iff.mpr ⟨hT_ne0, hT_left, hProper, hT_cl⟩
  have hT_prop : T ∈ properIdempotentProducts _ :=
    mem_properIdempotentProducts_iff.mpr
      ⟨mem_idempotentSemigroup_iff.mpr ⟨2, by decide,
        blockOp_upper_mem_idempotentPow hKL 0 T₂ (zero_mem_idempotentPow le_rfl)⟩,
       hT_ne0, hT_ne1⟩
  have hT_right : HasNonzeroRightAnnihilator T :=
    (hasNonzeroRightAnnihilator_blockOp_upper_iff hKL 0 T₂).mpr <|
      Or.inl (ne_bot_of_mem_ne_zero (x := ⟨e₀, he₀K⟩) rfl fun h => he₀_ne (congrArg Subtype.val h))
  have hCD : (C, D) ≠ (0, 0) := fun h => hD_ne0 (Prod.mk.inj h).2
  have hS_eq : S = blockOp hKL 0 T₂ 0 D := by simp [S, B, C, localBlockResidual_def]
  have hS_idem : IsIdempotentElem S := by rw [hS_eq, blockOp_isIdempotentElem_iff]; simp [D]
  have hS_ne0 : S ≠ 0 := fun h0 => hD_ne0 (by simpa [hS_eq] using congrArg (block22 hKL) h0)
  have hS_ne1 : S ≠ 1 := fun h1 => by
    have h11 : (0 : K →L[ℂ] K) = 1 := by simpa [hS_eq] using congrArg (block11 hKL) h1
    exact he₀_ne (by simpa using congrArg Subtype.val (DFunLike.congr_fun h11.symm ⟨e₀, he₀K⟩))
  have hS_prop : S ∈ properIdempotentProducts _ :=
    mem_properIdempotentProducts_iff.mpr
      ⟨idempotents_subset_idempotentSemigroup (mem_idempotents_iff.mpr hS_idem), hS_ne0, hS_ne1⟩
  have hK'_eq : K' = LinearMap.range
      (S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    hS_idem.isTopCompl.isClosed.submodule_topologicalClosure_eq
  have he₀_not_K' : e₀ ∉ K' := by
    rw [hK'_eq]; rintro ⟨y, hy⟩
    change S y = e₀ at hy
    have hSe₀ : S e₀ = e₀ := by rw [← hy]; exact DFunLike.congr_fun hS_idem y
    have hSe₀0 : S e₀ = 0 := by
      rw [hS_eq]; simpa using blockOp_apply_left hKL 0 T₂ 0 D ⟨e₀, he₀K⟩
    exact he₀_ne (hSe₀.symm.trans hSe₀0)
  have hK'_prop : K' ∈ properComplementedSubspaces ℂ (EuclideanSpace ℂ (Fin 2)) :=
    mem_properComplementedSubspaces_iff.mpr
      ⟨hK'_eq ▸ range_ne_bot_of_ne_zero hS_ne0,
       fun htop => he₀_not_K' (htop ▸ trivial),
       hK'_eq ▸ hS_idem.isTopCompl.closedComplemented⟩
  refine ⟨K, L, hKL, T₂, hProper, hT_loc, hT_prop, hT_right, hCD, hS_prop, hK'_prop,
    nonempty_closure_range_localBlockResidual_diff_left hKL 0 T₂ B hCD,
    ⟨e₀, he₀K, he₀_not_K'⟩, eq_top_iff.mpr fun k _ => Submodule.mem_sup_right ?_⟩
  refine ⟨((k : EuclideanSpace ℂ (Fin 2)) 0) • ⟨e₁, he₁L⟩, Subtype.ext ?_⟩
  rcases k.2 with ⟨x, hx⟩
  change P x = (k : EuclideanSpace ℂ (Fin 2)) at hx
  have hPk : P (k : EuclideanSpace ℂ (Fin 2)) = (k : EuclideanSpace ℂ (Fin 2)) := by
    rw [← hx]; exact DFunLike.congr_fun hP x
  change ((T₂ - B ∘L D) (((k : EuclideanSpace ℂ (Fin 2)) 0) • ⟨e₁, he₁L⟩) :
    EuclideanSpace ℂ (Fin 2)) = (k : EuclideanSpace ℂ (Fin 2))
  simpa [B, T₂, P, e₁] using hPk

end Theorem312AndRemark313

end Papers.arxiv_2411_10118
