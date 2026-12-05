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

public import Papers.arxiv_2411_10118.DouglasFactorization
public import Papers.arxiv_2411_10118.LocalBlockTheory

import Mathlib.Analysis.Real.Cardinality

/-!
# Products of Two Idempotents by Inspection

This module formalizes Section 4.1 (Lemma 4.1, Theorem 4.2, Theorem 4.3, and Remark 4.4) of
Surender K. Jain, André Leroy, and Ajit Iqbal Singh,
*Products of Idempotents in Banach Algebras of Operators* (`arXiv:2411.10118v1`), together with
standing-assumption-compliant counterexamples for the Banach-space kernel-complementedness and
essential-containment hypotheses, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_10118.isIdempotentElem_blockOp_lower_id`,
  `Papers.arxiv_2411_10118.localBlockIdemp_mul_blockOp_lower_id`,
  `Papers.arxiv_2411_10118.blockOp_lower_id_mul_localBlockIdemp`, and
  `Papers.arxiv_2411_10118.inspection_comp_blockOp_factorizations`: explicit two-idempotent
  products for $\begin{bmatrix} BC & B \\ 0 & 0 \end{bmatrix}$ and
  $\begin{bmatrix} 0 & 0 \\ C & CB \end{bmatrix}$ (Lemma 4.1).
* `Papers.arxiv_2411_10118.banach_upper_blockOp_factorization_of_range_le`,
  `Papers.arxiv_2411_10118.hilbert_upper_blockOp_factorization_of_range_le`,
  `Papers.arxiv_2411_10118.topDim_closure_range_blockOp_upper_le_of_range_le`,
  `Papers.arxiv_2411_10118.banach_lower_blockOp_factorization_of_range_le`,
  `Papers.arxiv_2411_10118.hilbert_lower_blockOp_factorization_of_range_le`, and
  `Papers.arxiv_2411_10118.topDim_closure_range_blockOp_lower_le_of_range_le`: Banach and
  Hilbert two-idempotent factorizations and topological dimension bounds under block range
  inclusions (Theorem 4.2).
* `Papers.arxiv_2411_10118.leftRangeFactorIdemp`,
  `Papers.arxiv_2411_10118.rightRangeFactorIdemp`,
  `Papers.arxiv_2411_10118.unitCircleParam`,
  `Papers.arxiv_2411_10118.banach_localBlockRep_factorizations_of_range_le`, and
  `Papers.arxiv_2411_10118.hilbert_localBlockRep_factorizations_of_topDim_le`: uncountably many
  distinct two-idempotent factorizations under $\mathcal{R}(T_2) \subseteq \mathcal{R}(T_1)$ and
  $\mathcal{K} \subset_e \mathcal{L}$ (Theorem 4.3).
* `Papers.arxiv_2411_10118.leftRangeFactorIdemp_mul_rightRangeFactorIdemp_of_range_le_ker` and
  `Papers.arxiv_2411_10118.blockOp_upperLeft_mem_idempotentPow_two_and_uncountable`:
  unconditional normed-space factorizations of $\begin{bmatrix} T_1 & 0 \\ 0 & 0 \end{bmatrix}$
  via kernel-valued perturbations (Remark 4.4).

## Source correspondence

* Section 4.1 (lines 1033–1197): `\label{tm:2}` (Lemma 4.1), `\label{cor:1}` (Theorem 4.2),
  `\label{tm:3}` (Theorem 4.3), and `\label{rem:7}` (Remark 4.4).

## Formalization Notes

* Theorem 4.2(i)(a) (`\label{cor:1}`, line 1095 in `arXiv:2411.10118v1`): on general Banach
  spaces, invoking Douglas factorization to write $T_1 = T_2 C$ requires $\mathcal{N}(T_2)$ to be
  topologically complemented in $\mathcal{L}$, refuted unconditionally on
  $((\ell^\infty / c_0) \times \ell^\infty)(\mathbb{N} \times \mathbb{Z})$
  (`banach_counterexample_upper_inspection_factorization`); in Theorem 4.2(ii)(a) (line 1112),
  the printed $\sigma_y = \sigma_3 B$ is a typographical slip for $\sigma_4 = \sigma_3 B$.
* Theorem 4.3 (`\label{tm:3}`, lines 1151 and 1163 in `arXiv:2411.10118v1`): condition (b) prints
  $\mathcal{K} \subset_e X$ while the "so that" clause and proof require
  $\mathcal{K} \subset_e \mathcal{L}$, refuted on $\mathbb{C}^3$ by $\mathrm{diag}(2, 2, 0)$
  (`hilbert_counterexample_essential_containment_in_ambient`); on general Banach spaces, invoking
  Douglas factorization to write $T_2 = T_1 B$ also requires $\mathcal{N}(T_1)$ to be
  topologically complemented in $\mathcal{K}$
  (`banach_counterexample_uncomplemented_ker_block11`).
-/

public section

universe u

namespace Papers.arxiv_2411_10118

open Set Submodule ContinuousLinearMap

/-! ### Private Product-Space and Subspace Helpers -/

private lemma ne_bot_of_mem_ne_zero {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {p : Submodule ℂ M} {x : M} (hx : x ∈ p) (hx0 : x ≠ 0) : p ≠ ⊥ :=
  fun h => hx0 ((Submodule.mem_bot ℂ).mp (h ▸ hx))

private noncomputable def coordThreeCLM (i : Fin 3) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => ℂ)).toContinuousLinearMap

@[simp] private lemma coordThreeCLM_apply (i : Fin 3) (x : EuclideanSpace ℂ (Fin 3)) :
    coordThreeCLM i x = x i := by rfl

section ProdSubmodules

private noncomputable def prodFstProj (G₁ G₂ : Type*)
    [NormedAddCommGroup G₁] [NormedSpace ℂ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] : (G₁ × G₂) →L[ℂ] (G₁ × G₂) :=
  (ContinuousLinearMap.inl ℂ G₁ G₂).comp (ContinuousLinearMap.fst ℂ G₁ G₂)

private noncomputable def inRangeInl (G₁ G₂ : Type*)
    [NormedAddCommGroup G₁] [NormedSpace ℂ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] :
    G₁ →L[ℂ] LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂) :=
  (ContinuousLinearMap.inl ℂ G₁ G₂).codRestrict _ fun x => ⟨x, rfl⟩

private noncomputable def outRangeInl (G₁ G₂ : Type*)
    [NormedAddCommGroup G₁] [NormedSpace ℂ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] :
    LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂) →L[ℂ] G₁ :=
  (ContinuousLinearMap.fst ℂ G₁ G₂).comp (Submodule.subtypeL _)

private noncomputable def inRangeInr (G₁ G₂ : Type*)
    [NormedAddCommGroup G₁] [NormedSpace ℂ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] :
    G₂ →L[ℂ] LinearMap.range (ContinuousLinearMap.inr ℂ G₁ G₂ : G₂ →ₗ[ℂ] G₁ × G₂) :=
  (ContinuousLinearMap.inr ℂ G₁ G₂).codRestrict _ fun y => ⟨y, rfl⟩

private noncomputable def outRangeInr (G₁ G₂ : Type*)
    [NormedAddCommGroup G₁] [NormedSpace ℂ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] :
    LinearMap.range (ContinuousLinearMap.inr ℂ G₁ G₂ : G₂ →ₗ[ℂ] G₁ × G₂) →L[ℂ] G₂ :=
  (ContinuousLinearMap.snd ℂ G₁ G₂).comp (Submodule.subtypeL _)

variable {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁]
  [NormedAddCommGroup G₂] [NormedSpace ℂ G₂]

private lemma inRangeInl_outRangeInl
    (k : LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂)) :
    inRangeInl G₁ G₂ (outRangeInl G₁ G₂ k) = k := by
  rcases k with ⟨⟨_, _⟩, _, hx⟩
  exact Subtype.ext (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx; rfl)

private noncomputable def liftProd11 (A₁ : G₁ →L[ℂ] G₁) :
    LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂) →L[ℂ]
      LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂) :=
  inRangeInl G₁ G₂ ∘L A₁ ∘L outRangeInl G₁ G₂

private noncomputable def liftProd12 (A₂ : G₂ →L[ℂ] G₁) :
    LinearMap.range (ContinuousLinearMap.inr ℂ G₁ G₂ : G₂ →ₗ[ℂ] G₁ × G₂) →L[ℂ]
      LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂) :=
  inRangeInl G₁ G₂ ∘L A₂ ∘L outRangeInr G₁ G₂

private lemma liftProd11_ne_zero {A₁ : G₁ →L[ℂ] G₁} (hA₁ : A₁ ≠ 0) :
    liftProd11 (G₂ := G₂) A₁ ≠ 0 := fun h0 =>
  hA₁ <| ContinuousLinearMap.ext fun x => by
    have h := congrArg (outRangeInl G₁ G₂) (DFunLike.congr_fun h0 (inRangeInl G₁ G₂ x))
    rw [zero_apply, map_zero] at h; exact h

private lemma liftProd11_ne_id {A₁ : G₁ →L[ℂ] G₁} (hA₁ : A₁ ≠ .id ℂ G₁) :
    liftProd11 (G₂ := G₂) A₁ ≠ .id ℂ _ := fun hid =>
  hA₁ <| ContinuousLinearMap.ext fun x =>
    congrArg (outRangeInl G₁ G₂) (DFunLike.congr_fun hid (inRangeInl G₁ G₂ x))

private lemma ker_liftProd11_ne_bot {A₁ : G₁ →L[ℂ] G₁}
    (hker : LinearMap.ker A₁.toLinearMap ≠ ⊥) :
    LinearMap.ker (liftProd11 (G₂ := G₂) A₁).toLinearMap ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ne_bot_of_mem_ne_zero (x := inRangeInl G₁ G₂ x) ?_ fun h0 =>
    hx0 (by have h := congrArg (outRangeInl G₁ G₂) h0; rwa [map_zero] at h)
  change inRangeInl G₁ G₂ (A₁ x) = 0; rw [show A₁ x = 0 from hx, map_zero]

private lemma ker_liftProd12_ne_bot {A₂ : G₂ →L[ℂ] G₁}
    (hker : LinearMap.ker A₂.toLinearMap ≠ ⊥) :
    LinearMap.ker (liftProd12 A₂).toLinearMap ≠ ⊥ := by
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ne_bot_of_mem_ne_zero (x := inRangeInr G₁ G₂ y) ?_ fun h0 =>
    hy0 (by have h := congrArg (outRangeInr G₁ G₂) h0; rwa [map_zero] at h)
  change inRangeInl G₁ G₂ (A₂ y) = 0; rw [show A₂ y = 0 from hy, map_zero]

private lemma range_liftProd11_le_liftProd12 {A₁ : G₁ →L[ℂ] G₁} {A₂ : G₂ →L[ℂ] G₁}
    (hR : LinearMap.range A₁.toLinearMap ≤ LinearMap.range A₂.toLinearMap) :
    LinearMap.range (liftProd11 (G₂ := G₂) A₁).toLinearMap ≤
      LinearMap.range (liftProd12 A₂).toLinearMap := by
  rintro _ ⟨k, rfl⟩
  obtain ⟨y, hy⟩ := hR ⟨outRangeInl G₁ G₂ k, rfl⟩
  exact ⟨inRangeInr G₁ G₂ y, congrArg (inRangeInl G₁ G₂) hy⟩

private lemma range_liftProd12_le_liftProd11 {A₁ : G₁ →L[ℂ] G₁} {A₂ : G₂ →L[ℂ] G₁}
    (hR : LinearMap.range A₂.toLinearMap ≤ LinearMap.range A₁.toLinearMap) :
    LinearMap.range (liftProd12 A₂).toLinearMap ≤
      LinearMap.range (liftProd11 (G₂ := G₂) A₁).toLinearMap := by
  rintro _ ⟨l, rfl⟩
  obtain ⟨x, hx⟩ := hR ⟨outRangeInr G₁ G₂ l, rfl⟩
  exact ⟨inRangeInl G₁ G₂ x, congrArg (inRangeInl G₁ G₂) hx⟩

private lemma not_exists_comp_liftProd12 {A₁ : G₁ →L[ℂ] G₁} {A₂ : G₂ →L[ℂ] G₁}
    (hno : ¬ ∃ W : G₁ →L[ℂ] G₂, A₁ = A₂ ∘L W) :
    ¬ ∃ C, liftProd11 (G₂ := G₂) A₁ = liftProd12 A₂ ∘L C := by
  rintro ⟨C, hC⟩
  exact hno ⟨outRangeInr G₁ G₂ ∘L C ∘L inRangeInl G₁ G₂, ContinuousLinearMap.ext fun x =>
    congrArg (outRangeInl G₁ G₂) (DFunLike.congr_fun hC (inRangeInl G₁ G₂ x))⟩

private lemma not_exists_comp_liftProd11 {A₁ : G₁ →L[ℂ] G₁} {A₂ : G₂ →L[ℂ] G₁}
    (hno : ¬ ∃ W : G₂ →L[ℂ] G₁, A₂ = A₁ ∘L W) :
    ¬ ∃ B, liftProd12 A₂ = liftProd11 (G₂ := G₂) A₁ ∘L B := by
  rintro ⟨B, hB⟩
  exact hno ⟨outRangeInl G₁ G₂ ∘L B ∘L inRangeInr G₁ G₂, ContinuousLinearMap.ext fun y =>
    congrArg (outRangeInl G₁ G₂) (DFunLike.congr_fun hB (inRangeInr G₁ G₂ y))⟩

private lemma isComplementedSubspaceIso_range_inl_inr (G : Type*)
    [NormedAddCommGroup G] [NormedSpace ℂ G] :
    ContinuousLinearMap.IsComplementedSubspaceIso ℂ
      (LinearMap.range (ContinuousLinearMap.inl ℂ G G : G →ₗ[ℂ] G × G))
      (LinearMap.range (ContinuousLinearMap.inr ℂ G G : G →ₗ[ℂ] G × G)) :=
  ContinuousLinearMap.isComplementedSubspaceIso_iff.mpr
    ⟨inRangeInr G G ∘L outRangeInl G G, inRangeInl G G ∘L outRangeInr G G,
     ContinuousLinearMap.ext inRangeInl_outRangeInl⟩

private lemma isTopCompl_range_inl_range_inr :
    (LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂)).IsTopCompl
      (LinearMap.range (ContinuousLinearMap.inr ℂ G₁ G₂ : G₂ →ₗ[ℂ] G₁ × G₂)) := by
  have hP : IsIdempotentElem (prodFstProj G₁ G₂) := by ext p <;> simp [prodFstProj]
  have hR : LinearMap.range (prodFstProj G₁ G₂ : (G₁ × G₂) →ₗ[ℂ] (G₁ × G₂)) =
      LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂) := by
    ext ⟨x, y⟩; simp only [LinearMap.mem_range, coe_coe, prodFstProj, comp_apply, coe_fst',
      inl_apply, Prod.mk.injEq]
    exact ⟨fun ⟨p, hp1, hp2⟩ => ⟨p.1, hp1, hp2⟩, fun ⟨g, hg1, hg2⟩ => ⟨(g, 0), hg1, hg2⟩⟩
  have hK : LinearMap.ker (prodFstProj G₁ G₂ : (G₁ × G₂) →ₗ[ℂ] (G₁ × G₂)) =
      LinearMap.range (ContinuousLinearMap.inr ℂ G₁ G₂ : G₂ →ₗ[ℂ] G₁ × G₂) := by
    ext ⟨x, y⟩; simp only [LinearMap.mem_ker, LinearMap.mem_range, coe_coe, prodFstProj,
      comp_apply, coe_fst', inl_apply, inr_apply, Prod.mk_eq_zero, Prod.mk.injEq, and_true]
    exact ⟨fun hx => ⟨y, hx.symm, rfl⟩, fun ⟨_, hx, _⟩ => hx.symm⟩
  rw [← hR, ← hK]; exact hP.isTopCompl

private lemma isProperTopCompl_range_inl_range_inr [Nontrivial G₁] [Nontrivial G₂] :
    IsProperTopCompl
      (LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂))
      (LinearMap.range (ContinuousLinearMap.inr ℂ G₁ G₂ : G₂ →ₗ[ℂ] G₁ × G₂)) := by
  have hKL := isTopCompl_range_inl_range_inr (G₁ := G₁) (G₂ := G₂)
  obtain ⟨g₁, hg₁⟩ := exists_ne (0 : G₁); obtain ⟨g₂, hg₂⟩ := exists_ne (0 : G₂)
  refine isProperTopCompl_iff_left_proper.mpr
    ⟨ne_bot_of_mem_ne_zero ⟨g₁, rfl⟩ fun h => hg₁ (Prod.mk.inj h).1, fun htop => ?_, hKL⟩
  have hmem : ((0 : G₁), g₂) ∈
      LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂) ⊓
        LinearMap.range (ContinuousLinearMap.inr ℂ G₁ G₂ : G₂ →ₗ[ℂ] G₁ × G₂) :=
    ⟨htop ▸ trivial, ⟨g₂, rfl⟩⟩
  rw [hKL.isCompl.inf_eq_bot, Submodule.mem_bot] at hmem; exact hg₂ (Prod.mk.inj hmem).2

private lemma isLocalBlockRep_prod_upper [Nontrivial G₁] [Nontrivial G₂]
    (hKL : (LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂)).IsTopCompl
      (LinearMap.range (ContinuousLinearMap.inr ℂ G₁ G₂ : G₂ →ₗ[ℂ] G₁ × G₂)))
    {T₁ : LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂) →L[ℂ]
      LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂)}
    (T₂ : LinearMap.range (ContinuousLinearMap.inr ℂ G₁ G₂ : G₂ →ₗ[ℂ] G₁ × G₂) →L[ℂ]
      LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂))
    (hT₁ : T₁ ≠ 0) :
    IsLocalBlockRep (blockOp hKL T₁ T₂ 0 0)
      (LinearMap.range (ContinuousLinearMap.inl ℂ G₁ G₂ : G₁ →ₗ[ℂ] G₁ × G₂))
      (LinearMap.range (ContinuousLinearMap.inr ℂ G₁ G₂ : G₂ →ₗ[ℂ] G₁ × G₂)) ∧
      blockOp hKL T₁ T₂ 0 0 ≠ 1 := by
  have hProper := isProperTopCompl_range_inl_range_inr (G₁ := G₁) (G₂ := G₂)
  have hT0 : blockOp hKL T₁ T₂ 0 0 ≠ 0 := fun h0 =>
    hT₁ ((blockOp_eq_zero_iff hKL).mp h0).1
  have hleft : HasNonzeroLeftAnnihilator (blockOp hKL T₁ T₂ 0 0) := by
    refine hasNonzeroLeftAnnihilator_iff.mpr ⟨1 - localBlockIdemp hKL 0, fun h0 => ?_, ?_⟩
    · have h1 : localBlockIdemp hKL 0 = 1 := (sub_eq_zero.mp h0).symm
      exact hProper.ne_top_left (by rw [← range_localBlockIdemp hKL 0, h1]; ext x; simp)
    · rw [sub_mul, one_mul, localBlockIdemp_mul_upper, sub_self]
  have hne1 : blockOp hKL T₁ T₂ 0 0 ≠ 1 := fun h1 => by
    have h22 := ((blockOp_eq_one_iff hKL).mp h1).2.2.2
    obtain ⟨y₀, hy₀⟩ := exists_ne (0 : G₂)
    have h := congrArg (outRangeInr G₁ G₂) (DFunLike.congr_fun h22 (inRangeInr G₁ G₂ y₀))
    rw [zero_apply, map_zero, one_apply_eq_self] at h
    exact hy₀ h.symm
  exact ⟨isLocalBlockRep_iff.mpr ⟨hT0, hleft, hProper, Submodule.topologicalClosure_minimal _
    ((blockOp_range_le_left_iff hKL T₁ T₂ 0 0).mpr ⟨rfl, rfl⟩) hKL.isClosed⟩, hne1⟩

end ProdSubmodules

/-! ### 1. Products of Upper and Lower Range-Indexed Idempotents (Lemma 4.1) -/

section Lemma41

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] {K L : Submodule ℂ X}

/-- For any topological direct sum `X = K ⊕ L` and bounded operator `C : K →L[ℂ] L`, the lower
block operator $\begin{bmatrix} 0 & 0 \\ C & I_L \end{bmatrix}$ is an idempotent in `X →L[ℂ] X`. -/
theorem isIdempotentElem_blockOp_lower_id (hKL : K.IsTopCompl L) (C : K →L[ℂ] L) :
    IsIdempotentElem (blockOp hKL (0 : K →L[ℂ] K) 0 C (.id ℂ L)) := by
  rw [blockOp_isIdempotentElem_iff]; simp

/-- Multiplying $Q_B = \begin{bmatrix} I_K & B \\ 0 & 0 \end{bmatrix}$ on the right by
$\begin{bmatrix} 0 & 0 \\ C & I_L \end{bmatrix}$ yields
$\begin{bmatrix} BC & B \\ 0 & 0 \end{bmatrix}$. -/
@[simp, grind =]
theorem localBlockIdemp_mul_blockOp_lower_id (hKL : K.IsTopCompl L)
    (B : L →L[ℂ] K) (C : K →L[ℂ] L) :
    localBlockIdemp hKL B * blockOp hKL 0 0 C (.id ℂ L) = blockOp hKL (B ∘L C) B 0 0 := by
  rw [localBlockIdemp_def, blockOp_mul]; simp

/-- Multiplying $\begin{bmatrix} 0 & 0 \\ C & I_L \end{bmatrix}$ on the right by
$Q_B = \begin{bmatrix} I_K & B \\ 0 & 0 \end{bmatrix}$ yields
$\begin{bmatrix} 0 & 0 \\ C & CB \end{bmatrix}$. -/
@[simp, grind =]
theorem blockOp_lower_id_mul_localBlockIdemp (hKL : K.IsTopCompl L)
    (B : L →L[ℂ] K) (C : K →L[ℂ] L) :
    blockOp hKL 0 0 C (.id ℂ L) * localBlockIdemp hKL B = blockOp hKL 0 0 C (C ∘L B) := by
  rw [localBlockIdemp_def, blockOp_mul]; simp

/-- Both $\begin{bmatrix} BC & B \\ 0 & 0 \end{bmatrix}$ and
$\begin{bmatrix} 0 & 0 \\ C & CB \end{bmatrix}$ factor as the two opposite-order products of the
idempotents $E_1 = \begin{bmatrix} I_K & B \\ 0 & 0 \end{bmatrix}$ and
$E_2 = \begin{bmatrix} 0 & 0 \\ C & I_L \end{bmatrix}$, and hence belong to
`idempotentPow (X →L[ℂ] X) 2`. -/
theorem inspection_comp_blockOp_factorizations (hKL : K.IsTopCompl L)
    (B : L →L[ℂ] K) (C : K →L[ℂ] L) :
    IsIdempotentElem (localBlockIdemp hKL B) ∧
      IsIdempotentElem (blockOp hKL 0 0 C (.id ℂ L)) ∧
      blockOp hKL (B ∘L C) B 0 0 = localBlockIdemp hKL B * blockOp hKL 0 0 C (.id ℂ L) ∧
      blockOp hKL 0 0 C (C ∘L B) = blockOp hKL 0 0 C (.id ℂ L) * localBlockIdemp hKL B ∧
      blockOp hKL (B ∘L C) B 0 0 ∈ idempotentPow (X →L[ℂ] X) 2 ∧
      blockOp hKL 0 0 C (C ∘L B) ∈ idempotentPow (X →L[ℂ] X) 2 := by
  have hE₁ := isIdempotentElem_localBlockIdemp hKL B
  have hE₂ := isIdempotentElem_blockOp_lower_id hKL C
  have h12 := (localBlockIdemp_mul_blockOp_lower_id hKL B C).symm
  have h21 := (blockOp_lower_id_mul_localBlockIdemp hKL B C).symm
  exact ⟨hE₁, hE₂, h12, h21,
    mem_idempotentPow_two_iff.mpr ⟨_, _, hE₁, hE₂, h12.symm⟩,
    mem_idempotentPow_two_iff.mpr ⟨_, _, hE₂, hE₁, h21.symm⟩⟩

/-- For any `B : L →L[ℂ] K` and `C : K →L[ℂ] L`, `blockOp hKL (B ∘L C) B 0 0` is a product of two
idempotents in `X →L[ℂ] X`. -/
theorem blockOp_comp_left_upper_mem_idempotentPow_two (hKL : K.IsTopCompl L)
    (B : L →L[ℂ] K) (C : K →L[ℂ] L) :
    blockOp hKL (B ∘L C) B 0 0 ∈ idempotentPow (X →L[ℂ] X) 2 :=
  (inspection_comp_blockOp_factorizations hKL B C).2.2.2.2.1

/-- For any `B : L →L[ℂ] K` and `C : K →L[ℂ] L`, `blockOp hKL 0 0 C (C ∘L B)` is a product of two
idempotents in `X →L[ℂ] X`. -/
theorem blockOp_comp_right_lower_mem_idempotentPow_two (hKL : K.IsTopCompl L)
    (B : L →L[ℂ] K) (C : K →L[ℂ] L) :
    blockOp hKL 0 0 C (C ∘L B) ∈ idempotentPow (X →L[ℂ] X) 2 :=
  (inspection_comp_blockOp_factorizations hKL B C).2.2.2.2.2

end Lemma41

/-! ### 2. Douglas Factorization Products and Topological Dimension Bounds (Theorem 4.2) -/

section Theorem42

section NormedBounds

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] {K L : Submodule ℂ X}

/-- The algebraic range of `blockOp hKL T₁ T₂ 0 0` coincides with `(range T₂).map K.subtype` if and
only if `range T₁ ≤ range T₂`. -/
theorem range_blockOp_upper_eq_map_right_iff (hKL : K.IsTopCompl L)
    (T₁ : K →L[ℂ] K) (T₂ : L →L[ℂ] K) :
    LinearMap.range (blockOp hKL T₁ T₂ 0 0 : X →ₗ[ℂ] X) =
        (LinearMap.range (T₂ : L →ₗ[ℂ] K)).map K.subtype ↔
      LinearMap.range (T₁ : K →ₗ[ℂ] K) ≤ LinearMap.range (T₂ : L →ₗ[ℂ] K) := by
  rw [range_blockOp_upper, sup_eq_right,
    Submodule.map_le_map_iff_of_injective Subtype.val_injective]

/-- Under `range T₁ ≤ range T₂`, `range (blockOp hKL T₁ T₂ 0 0)` equals `(range T₂).map K.subtype`
and its topological closure has `topDim` at most `topDim ℂ L`. -/
theorem topDim_closure_range_blockOp_upper_le_of_range_le (hKL : K.IsTopCompl L)
    {T₁ : K →L[ℂ] K} {T₂ : L →L[ℂ] K}
    (hRange : LinearMap.range (T₁ : K →ₗ[ℂ] K) ≤ LinearMap.range (T₂ : L →ₗ[ℂ] K)) :
    LinearMap.range (blockOp hKL T₁ T₂ 0 0 : X →ₗ[ℂ] X) =
        (LinearMap.range (T₂ : L →ₗ[ℂ] K)).map K.subtype ∧
      topDim ℂ (LinearMap.range (blockOp hKL T₁ T₂ 0 0 : X →ₗ[ℂ] X)).topologicalClosure ≤
        topDim ℂ L := by
  have hR := (range_blockOp_upper_eq_map_right_iff hKL T₁ T₂).mpr hRange
  refine ⟨hR, ?_⟩
  rw [topDim_topologicalClosure_eq, hR]
  let Φ : L →L[ℂ] (LinearMap.range (T₂ : L →ₗ[ℂ] K)).map K.subtype :=
    (K.subtypeL ∘L T₂).codRestrict _ fun l => ⟨T₂ l, ⟨l, rfl⟩, rfl⟩
  exact topDim_le_of_surjective_continuousLinearMap Φ fun ⟨_, _, ⟨l, rfl⟩, rfl⟩ =>
    ⟨l, Subtype.ext rfl⟩

/-- In any local block representation `h : IsLocalBlockRep T K L` with `range T₁ ≤ range T₂`, the
closure of `range T` has topological dimension at most `topDim ℂ L`. -/
theorem IsLocalBlockRep.topDim_closure_range_le_right_of_block11_range_le {T : X →L[ℂ] X}
    (h : IsLocalBlockRep T K L)
    (hRange : LinearMap.range (block11 h.isTopCompl T : K →ₗ[ℂ] K) ≤
      LinearMap.range (block12 h.isTopCompl T : L →ₗ[ℂ] K)) :
    LinearMap.range (T : X →ₗ[ℂ] X) =
        (LinearMap.range (block12 h.isTopCompl T : L →ₗ[ℂ] K)).map K.subtype ∧
      topDim ℂ (LinearMap.range (T : X →ₗ[ℂ] X)).topologicalClosure ≤ topDim ℂ L := by
  have hRT : LinearMap.range (T : X →ₗ[ℂ] X) =
      LinearMap.range (blockOp h.isTopCompl (block11 h.isTopCompl T)
        (block12 h.isTopCompl T) 0 0 : X →ₗ[ℂ] X) :=
    congrArg (fun S : X →L[ℂ] X => LinearMap.range (S : X →ₗ[ℂ] X)) h.eq_blockOp
  rw [hRT]
  exact topDim_closure_range_blockOp_upper_le_of_range_le h.isTopCompl hRange

/-- Algebraic range of a lower block operator `blockOp hKL 0 0 σ₃ σ₄` as the supremum of the images
of `σ₃` and `σ₄` inside `L`. -/
theorem range_blockOp_lower (hKL : K.IsTopCompl L) (σ₃ : K →L[ℂ] L) (σ₄ : L →L[ℂ] L) :
    LinearMap.range (blockOp hKL 0 0 σ₃ σ₄ : X →ₗ[ℂ] X) =
      (LinearMap.range (σ₃ : K →ₗ[ℂ] L)).map L.subtype ⊔
        (LinearMap.range (σ₄ : L →ₗ[ℂ] L)).map L.subtype := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change blockOp hKL 0 0 σ₃ σ₄ x ∈ _
    rw [blockOp_apply]; simp only [zero_apply, Submodule.coe_zero, add_zero, zero_add]
    exact Submodule.add_mem_sup
      ⟨σ₃ (K.projectionOntoL L hKL x), ⟨K.projectionOntoL L hKL x, rfl⟩, rfl⟩
      ⟨σ₄ (L.projectionOntoL K hKL.symm x), ⟨L.projectionOntoL K hKL.symm x, rfl⟩, rfl⟩
  · rw [sup_le_iff]; refine ⟨?_, ?_⟩
    · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨(k : X), by change blockOp hKL 0 0 σ₃ σ₄ (k : X) = (σ₃ k : X); simp⟩
    · rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact ⟨(l : X), by change blockOp hKL 0 0 σ₃ σ₄ (l : X) = (σ₄ l : X); simp⟩

/-- The algebraic range of `blockOp hKL 0 0 σ₃ σ₄` coincides with `(range σ₃).map L.subtype` if and
only if `range σ₄ ≤ range σ₃`. -/
theorem range_blockOp_lower_eq_map_left_iff (hKL : K.IsTopCompl L)
    (σ₃ : K →L[ℂ] L) (σ₄ : L →L[ℂ] L) :
    LinearMap.range (blockOp hKL 0 0 σ₃ σ₄ : X →ₗ[ℂ] X) =
        (LinearMap.range (σ₃ : K →ₗ[ℂ] L)).map L.subtype ↔
      LinearMap.range (σ₄ : L →ₗ[ℂ] L) ≤ LinearMap.range (σ₃ : K →ₗ[ℂ] L) := by
  rw [range_blockOp_lower, sup_eq_left,
    Submodule.map_le_map_iff_of_injective Subtype.val_injective]

/-- Under `range σ₄ ≤ range σ₃`, `range (blockOp hKL 0 0 σ₃ σ₄)` equals `(range σ₃).map L.subtype`
and its topological closure has `topDim` at most `topDim ℂ K`. -/
theorem topDim_closure_range_blockOp_lower_le_of_range_le (hKL : K.IsTopCompl L)
    {σ₃ : K →L[ℂ] L} {σ₄ : L →L[ℂ] L}
    (hRange : LinearMap.range (σ₄ : L →ₗ[ℂ] L) ≤ LinearMap.range (σ₃ : K →ₗ[ℂ] L)) :
    LinearMap.range (blockOp hKL 0 0 σ₃ σ₄ : X →ₗ[ℂ] X) =
        (LinearMap.range (σ₃ : K →ₗ[ℂ] L)).map L.subtype ∧
      topDim ℂ (LinearMap.range (blockOp hKL 0 0 σ₃ σ₄ : X →ₗ[ℂ] X)).topologicalClosure ≤
        topDim ℂ K := by
  have hR := (range_blockOp_lower_eq_map_left_iff hKL σ₃ σ₄).mpr hRange
  refine ⟨hR, ?_⟩
  rw [topDim_topologicalClosure_eq, hR]
  let Φ : K →L[ℂ] (LinearMap.range (σ₃ : K →ₗ[ℂ] L)).map L.subtype :=
    (L.subtypeL ∘L σ₃).codRestrict _ fun k => ⟨σ₃ k, ⟨k, rfl⟩, rfl⟩
  exact topDim_le_of_surjective_continuousLinearMap Φ fun ⟨_, _, ⟨k, rfl⟩, rfl⟩ =>
    ⟨k, Subtype.ext rfl⟩

end NormedBounds

section BanachAndHilbertFactorizations

/-- On a complete complex Banach space `X = K ⊕ L`, if `range T₁ ≤ range T₂` and `ker T₂` is
topologically complemented in `L`, then Douglas factorization yields `C : K →L[ℂ] L` with
`T₁ = T₂ ∘L C` and `ker C = ker T₁` factoring `blockOp hKL T₁ T₂ 0 0` as the product of the
idempotents `localBlockIdemp hKL T₂` and `blockOp hKL 0 0 C (.id ℂ L)`. -/
theorem banach_upper_blockOp_factorization_of_range_le {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) {T₁ : K →L[ℂ] K} {T₂ : L →L[ℂ] K}
    (hRange : LinearMap.range (T₁ : K →ₗ[ℂ] K) ≤ LinearMap.range (T₂ : L →ₗ[ℂ] K))
    (hCompl : (LinearMap.ker (T₂ : L →ₗ[ℂ] K)).ClosedComplemented) :
    ∃ C : K →L[ℂ] L,
      T₁ = T₂ ∘L C ∧
      LinearMap.ker (C : K →ₗ[ℂ] L) = LinearMap.ker (T₁ : K →ₗ[ℂ] K) ∧
      IsIdempotentElem (localBlockIdemp hKL T₂) ∧
      IsIdempotentElem (blockOp hKL 0 0 C (.id ℂ L)) ∧
      blockOp hKL T₁ T₂ 0 0 = localBlockIdemp hKL T₂ * blockOp hKL 0 0 C (.id ℂ L) ∧
      blockOp hKL T₁ T₂ 0 0 ∈ idempotentPow (X →L[ℂ] X) 2 := by
  have : CompleteSpace K := hKL.isClosed.completeSpace_coe
  have : CompleteSpace L := hKL.symm.isClosed.completeSpace_coe
  obtain ⟨C, hTC, hker⟩ := exists_comp_eq_and_ker_eq_of_closedComplemented_ker hCompl hRange
  obtain ⟨hE₁, hE₂, hmul, -, hpow, -⟩ := inspection_comp_blockOp_factorizations hKL T₂ C
  exact ⟨C, hTC, hker, hE₁, hE₂, hTC.symm ▸ hmul, hTC.symm ▸ hpow⟩

/-- Local-block-representation wrapper for Banach two-idempotent factorization when
`range T₁ ≤ range T₂` and `ker T₂` is topologically complemented in `L`. -/
theorem IsLocalBlockRep.banach_factorization_of_block11_range_le {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {K L : Submodule ℂ X} {T : X →L[ℂ] X} (h : IsLocalBlockRep T K L)
    (hRange : LinearMap.range (block11 h.isTopCompl T : K →ₗ[ℂ] K) ≤
      LinearMap.range (block12 h.isTopCompl T : L →ₗ[ℂ] K))
    (hCompl : (LinearMap.ker (block12 h.isTopCompl T : L →ₗ[ℂ] K)).ClosedComplemented) :
    ∃ C : K →L[ℂ] L,
      block11 h.isTopCompl T = block12 h.isTopCompl T ∘L C ∧
      LinearMap.ker (C : K →ₗ[ℂ] L) = LinearMap.ker (block11 h.isTopCompl T : K →ₗ[ℂ] K) ∧
      IsIdempotentElem (localBlockIdemp h.isTopCompl (block12 h.isTopCompl T)) ∧
      IsIdempotentElem (blockOp h.isTopCompl 0 0 C (.id ℂ L)) ∧
      T = localBlockIdemp h.isTopCompl (block12 h.isTopCompl T) *
        blockOp h.isTopCompl 0 0 C (.id ℂ L) ∧
      T ∈ idempotentPow (X →L[ℂ] X) 2 := by
  obtain ⟨C, hTC, hker, hE₁, hE₂, hmul, hpow⟩ :=
    banach_upper_blockOp_factorization_of_range_le h.isTopCompl hRange hCompl
  exact ⟨C, hTC, hker, hE₁, hE₂, h.eq_blockOp.trans hmul, h.eq_blockOp ▸ hpow⟩

/-- On a complete complex Hilbert space `H = K ⊕ L` (not necessarily an orthogonal sum),
`range T₁ ≤ range T₂` unconditionally yields `C : K →L[ℂ] L` with `T₁ = T₂ ∘L C` and
`ker C = ker T₁` factoring `blockOp hKL T₁ T₂ 0 0` into two idempotents. -/
theorem hilbert_upper_blockOp_factorization_of_range_le {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {K L : Submodule ℂ H}
    (hKL : K.IsTopCompl L) {T₁ : K →L[ℂ] K} {T₂ : L →L[ℂ] K}
    (hRange : LinearMap.range (T₁ : K →ₗ[ℂ] K) ≤ LinearMap.range (T₂ : L →ₗ[ℂ] K)) :
    ∃ C : K →L[ℂ] L,
      T₁ = T₂ ∘L C ∧
      LinearMap.ker (C : K →ₗ[ℂ] L) = LinearMap.ker (T₁ : K →ₗ[ℂ] K) ∧
      IsIdempotentElem (localBlockIdemp hKL T₂) ∧
      IsIdempotentElem (blockOp hKL 0 0 C (.id ℂ L)) ∧
      blockOp hKL T₁ T₂ 0 0 = localBlockIdemp hKL T₂ * blockOp hKL 0 0 C (.id ℂ L) ∧
      blockOp hKL T₁ T₂ 0 0 ∈ idempotentPow (H →L[ℂ] H) 2 := by
  have : CompleteSpace L := hKL.symm.isClosed.completeSpace_coe
  exact banach_upper_blockOp_factorization_of_range_le hKL hRange
    (closedComplemented_ker_of_hilbert T₂)

/-- Unconditional Hilbert local-block-representation wrapper for two-idempotent factorization when
`range T₁ ≤ range T₂`. -/
theorem IsLocalBlockRep.hilbert_factorization_of_block11_range_le {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K L : Submodule ℂ H} {T : H →L[ℂ] H} (h : IsLocalBlockRep T K L)
    (hRange : LinearMap.range (block11 h.isTopCompl T : K →ₗ[ℂ] K) ≤
      LinearMap.range (block12 h.isTopCompl T : L →ₗ[ℂ] K)) :
    ∃ C : K →L[ℂ] L,
      block11 h.isTopCompl T = block12 h.isTopCompl T ∘L C ∧
      LinearMap.ker (C : K →ₗ[ℂ] L) = LinearMap.ker (block11 h.isTopCompl T : K →ₗ[ℂ] K) ∧
      IsIdempotentElem (localBlockIdemp h.isTopCompl (block12 h.isTopCompl T)) ∧
      IsIdempotentElem (blockOp h.isTopCompl 0 0 C (.id ℂ L)) ∧
      T = localBlockIdemp h.isTopCompl (block12 h.isTopCompl T) *
        blockOp h.isTopCompl 0 0 C (.id ℂ L) ∧
      T ∈ idempotentPow (H →L[ℂ] H) 2 := by
  have : CompleteSpace L := h.isTopCompl.symm.isClosed.completeSpace_coe
  exact h.banach_factorization_of_block11_range_le hRange
    (closedComplemented_ker_of_hilbert (block12 h.isTopCompl T))

/-- On a complete complex Banach space `X = K ⊕ L`, if `range σ₄ ≤ range σ₃` and `ker σ₃` is
topologically complemented in `K`, then Douglas factorization yields `B : L →L[ℂ] K` with
`σ₄ = σ₃ ∘L B` and `ker B = ker σ₄` factoring `blockOp hKL 0 0 σ₃ σ₄` as the product of the
idempotents `blockOp hKL 0 0 σ₃ (.id ℂ L)` and `localBlockIdemp hKL B`. -/
theorem banach_lower_blockOp_factorization_of_range_le {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) {σ₃ : K →L[ℂ] L} {σ₄ : L →L[ℂ] L}
    (hRange : LinearMap.range (σ₄ : L →ₗ[ℂ] L) ≤ LinearMap.range (σ₃ : K →ₗ[ℂ] L))
    (hCompl : (LinearMap.ker (σ₃ : K →ₗ[ℂ] L)).ClosedComplemented) :
    ∃ B : L →L[ℂ] K,
      σ₄ = σ₃ ∘L B ∧
      LinearMap.ker (B : L →ₗ[ℂ] K) = LinearMap.ker (σ₄ : L →ₗ[ℂ] L) ∧
      IsIdempotentElem (blockOp hKL 0 0 σ₃ (.id ℂ L)) ∧
      IsIdempotentElem (localBlockIdemp hKL B) ∧
      blockOp hKL 0 0 σ₃ σ₄ = blockOp hKL 0 0 σ₃ (.id ℂ L) * localBlockIdemp hKL B ∧
      blockOp hKL 0 0 σ₃ σ₄ ∈ idempotentPow (X →L[ℂ] X) 2 := by
  have : CompleteSpace K := hKL.isClosed.completeSpace_coe
  have : CompleteSpace L := hKL.symm.isClosed.completeSpace_coe
  obtain ⟨B, hσB, hker⟩ := exists_comp_eq_and_ker_eq_of_closedComplemented_ker hCompl hRange
  obtain ⟨hE₁, hE₂, -, hmul, -, hpow⟩ := inspection_comp_blockOp_factorizations hKL B σ₃
  exact ⟨B, hσB, hker, hE₂, hE₁, hσB.symm ▸ hmul, hσB.symm ▸ hpow⟩

/-- On a complete complex Hilbert space `H = K ⊕ L`, `range σ₄ ≤ range σ₃` unconditionally yields
`B : L →L[ℂ] K` with `σ₄ = σ₃ ∘L B` and `ker B = ker σ₄` factoring `blockOp hKL 0 0 σ₃ σ₄` into
two idempotents. -/
theorem hilbert_lower_blockOp_factorization_of_range_le {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {K L : Submodule ℂ H}
    (hKL : K.IsTopCompl L) {σ₃ : K →L[ℂ] L} {σ₄ : L →L[ℂ] L}
    (hRange : LinearMap.range (σ₄ : L →ₗ[ℂ] L) ≤ LinearMap.range (σ₃ : K →ₗ[ℂ] L)) :
    ∃ B : L →L[ℂ] K,
      σ₄ = σ₃ ∘L B ∧
      LinearMap.ker (B : L →ₗ[ℂ] K) = LinearMap.ker (σ₄ : L →ₗ[ℂ] L) ∧
      IsIdempotentElem (blockOp hKL 0 0 σ₃ (.id ℂ L)) ∧
      IsIdempotentElem (localBlockIdemp hKL B) ∧
      blockOp hKL 0 0 σ₃ σ₄ = blockOp hKL 0 0 σ₃ (.id ℂ L) * localBlockIdemp hKL B ∧
      blockOp hKL 0 0 σ₃ σ₄ ∈ idempotentPow (H →L[ℂ] H) 2 := by
  have : CompleteSpace K := hKL.isClosed.completeSpace_coe
  exact banach_lower_blockOp_factorization_of_range_le hKL hRange
    (closedComplemented_ker_of_hilbert σ₃)

end BanachAndHilbertFactorizations

section BanachCounterexample42

/-- On the complete complex Banach space `c0TreeQuot × lInftyTree` of topological dimension at
least `2`, with `K = range inl` and `L = range inr`, `T₁ = 2 • id_K` and `T₂` induced by
`c0TreeMkQ` define an operator `T = blockOp hKL T₁ T₂ 0 0` satisfying every standing assumption
(`IsLocalBlockRep T K L`, `T ≠ 0`, `T ≠ 1`, nonzero left and right annihilators, `T₁ ≠ id_K`) and
`range T₁ ≤ range T₂`, yet no bounded `C : K →L[ℂ] L` satisfies `T₁ = T₂ ∘L C` or
`T = localBlockIdemp hKL T₂ * blockOp hKL 0 0 C (.id ℂ L)`. -/
theorem banach_counterexample_upper_inspection_factorization :
    let K : Submodule ℂ (c0TreeQuot × lInftyTree) :=
      LinearMap.range (ContinuousLinearMap.inl ℂ c0TreeQuot lInftyTree :
        c0TreeQuot →ₗ[ℂ] c0TreeQuot × lInftyTree)
    let L : Submodule ℂ (c0TreeQuot × lInftyTree) :=
      LinearMap.range (ContinuousLinearMap.inr ℂ c0TreeQuot lInftyTree :
        lInftyTree →ₗ[ℂ] c0TreeQuot × lInftyTree)
    2 ≤ topDim ℂ (c0TreeQuot × lInftyTree) ∧
      ∃ (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K) (T₂ : L →L[ℂ] K),
        let T := blockOp hKL T₁ T₂ 0 0
        IsLocalBlockRep T K L ∧
        T ≠ 0 ∧ T ≠ 1 ∧
        HasNonzeroLeftAnnihilator T ∧ HasNonzeroRightAnnihilator T ∧
        T₁ ≠ .id ℂ K ∧
        LinearMap.range (T₁ : K →ₗ[ℂ] K) ≤ LinearMap.range (T₂ : L →ₗ[ℂ] K) ∧
        ¬ (LinearMap.ker (T₂ : L →ₗ[ℂ] K)).ClosedComplemented ∧
        (¬ ∃ C : K →L[ℂ] L, T₁ = T₂ ∘L C) ∧
        ¬ ∃ C : K →L[ℂ] L, T = localBlockIdemp hKL T₂ * blockOp hKL 0 0 C (.id ℂ L) := by
  dsimp only
  have : Nontrivial lInftyTree := by
    obtain ⟨x, _, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot c0TreeSub_ne_bot
    exact ⟨x, 0, hx0⟩
  have hdim : 2 ≤ topDim ℂ (c0TreeQuot × lInftyTree) :=
    two_le_topDim_c0TreeQuot.trans (topDim_le_of_surjective_continuousLinearMap
      (ContinuousLinearMap.fst ℂ c0TreeQuot lInftyTree) fun q => ⟨(q, 0), rfl⟩)
  let hKL := isTopCompl_range_inl_range_inr (G₁ := c0TreeQuot) (G₂ := lInftyTree)
  let A₁ : c0TreeQuot →L[ℂ] c0TreeQuot := (2 : ℂ) • .id ℂ c0TreeQuot
  let T₁ := liftProd11 (G₂ := lInftyTree) A₁
  let T₂ := liftProd12 c0TreeMkQ
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : c0TreeQuot)
  have hA₁_ne0 : A₁ ≠ 0 := fun h0 => hq₀ <| by
    have h := DFunLike.congr_fun h0 q₀
    simp only [A₁, smul_apply, id_apply, zero_apply, smul_eq_zero] at h
    exact h.resolve_left two_ne_zero
  have hA₁_ne_id : A₁ ≠ .id ℂ c0TreeQuot := fun hid => hq₀ <| by
    have h := DFunLike.congr_fun hid q₀
    simp only [A₁, smul_apply, id_apply] at h
    have hsub : ((2 : ℂ) - 1) • q₀ = 0 := by rw [sub_smul, one_smul, h, sub_self]
    norm_num at hsub; exact hsub
  obtain ⟨hLocal, hT_ne1⟩ := isLocalBlockRep_prod_upper hKL T₂ (liftProd11_ne_zero hA₁_ne0)
  have hRight : HasNonzeroRightAnnihilator (blockOp hKL T₁ T₂ 0 0) :=
    (hasNonzeroRightAnnihilator_blockOp_upper_iff hKL T₁ T₂).mpr
      (Or.inr (Or.inl (ker_liftProd12_ne_bot ker_c0TreeMkQ_ne_bot)))
  have hRange := range_liftProd11_le_liftProd12 (range_smul_id_le_range_c0TreeMkQ 2)
  have hNoC := not_exists_comp_liftProd12 (not_exists_right_factor_c0TreeMkQ two_ne_zero)
  have hNoCompl : ¬ (LinearMap.ker T₂.toLinearMap).ClosedComplemented := fun hCompl => by
    have := hKL.isClosed.completeSpace_coe
    have := hKL.symm.isClosed.completeSpace_coe
    exact hNoC ((range_le_iff_exists_comp_eq_of_closedComplemented_ker T₁ T₂ hCompl).mp hRange)
  have hNoProd :
      ¬ ∃ C, blockOp hKL T₁ T₂ 0 0 =
        localBlockIdemp hKL T₂ * blockOp hKL 0 0 C (.id ℂ _) := by
    rintro ⟨C, hprod⟩
    rw [localBlockIdemp_mul_blockOp_lower_id] at hprod
    exact hNoC ⟨C, ((blockOp_eq_iff hKL).mp hprod).1⟩
  exact ⟨hdim, hKL, T₁, T₂, hLocal, hLocal.ne_zero, hT_ne1, hLocal.hasNonzeroLeftAnnihilator,
    hRight, liftProd11_ne_id hA₁_ne_id, hRange, hNoCompl, hNoC, hNoProd⟩

end BanachCounterexample42

end Theorem42

/-! ### 3. Essential Containment and Uncountably Many Idempotent Factorizations (Theorem 4.3) -/

section Theorem43

section FactorConstruction

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] {K L : Submodule ℂ X}

/-- Left idempotent factor $U = \begin{bmatrix} I_K & (T_1 - I_K) J^* + B \\ 0 & 0 \end{bmatrix}$
on `X = K ⊕ L` associated to `T₁ : K →L[ℂ] K`, `B : L →L[ℂ] K`, and `Jstar : L →L[ℂ] K`. -/
noncomputable def leftRangeFactorIdemp (hKL : K.IsTopCompl L)
    (T₁ : K →L[ℂ] K) (B Jstar : L →L[ℂ] K) : X →L[ℂ] X :=
  localBlockIdemp hKL ((T₁ - .id ℂ K) ∘L Jstar + B)

theorem leftRangeFactorIdemp_def (hKL : K.IsTopCompl L)
    (T₁ : K →L[ℂ] K) (B Jstar : L →L[ℂ] K) :
    leftRangeFactorIdemp hKL T₁ B Jstar = localBlockIdemp hKL ((T₁ - .id ℂ K) ∘L Jstar + B) := by
  rfl

@[simp, grind =] theorem block11_leftRangeFactorIdemp (hKL : K.IsTopCompl L)
    (T₁ : K →L[ℂ] K) (B Jstar : L →L[ℂ] K) :
    block11 hKL (leftRangeFactorIdemp hKL T₁ B Jstar) = .id ℂ K := by
  rw [leftRangeFactorIdemp_def, block11_localBlockIdemp]

@[simp, grind =] theorem block12_leftRangeFactorIdemp (hKL : K.IsTopCompl L)
    (T₁ : K →L[ℂ] K) (B Jstar : L →L[ℂ] K) :
    block12 hKL (leftRangeFactorIdemp hKL T₁ B Jstar) = (T₁ - .id ℂ K) ∘L Jstar + B := by
  rw [leftRangeFactorIdemp_def, block12_localBlockIdemp]

@[simp, grind =] theorem block21_leftRangeFactorIdemp (hKL : K.IsTopCompl L)
    (T₁ : K →L[ℂ] K) (B Jstar : L →L[ℂ] K) :
    block21 hKL (leftRangeFactorIdemp hKL T₁ B Jstar) = 0 := by
  rw [leftRangeFactorIdemp_def, block21_localBlockIdemp]

@[simp, grind =] theorem block22_leftRangeFactorIdemp (hKL : K.IsTopCompl L)
    (T₁ : K →L[ℂ] K) (B Jstar : L →L[ℂ] K) :
    block22 hKL (leftRangeFactorIdemp hKL T₁ B Jstar) = 0 := by
  rw [leftRangeFactorIdemp_def, block22_localBlockIdemp]

/-- `leftRangeFactorIdemp hKL T₁ B Jstar` is always an idempotent with range `K`. -/
@[simp]
theorem isIdempotentElem_leftRangeFactorIdemp (hKL : K.IsTopCompl L)
    (T₁ : K →L[ℂ] K) (B Jstar : L →L[ℂ] K) :
    IsIdempotentElem (leftRangeFactorIdemp hKL T₁ B Jstar) := by
  rw [leftRangeFactorIdemp_def]; exact isIdempotentElem_localBlockIdemp hKL _

/-- Right idempotent factor
$V = \begin{bmatrix} I_K - B J & B - B J B \\ J & J B \end{bmatrix}$ on `X = K ⊕ L` associated to
`B : L →L[ℂ] K` and `J : K →L[ℂ] L`. -/
noncomputable def rightRangeFactorIdemp (hKL : K.IsTopCompl L)
    (B : L →L[ℂ] K) (J : K →L[ℂ] L) : X →L[ℂ] X :=
  blockOp hKL (.id ℂ K - B ∘L J) (B - B ∘L J ∘L B) J (J ∘L B)

theorem rightRangeFactorIdemp_def (hKL : K.IsTopCompl L)
    (B : L →L[ℂ] K) (J : K →L[ℂ] L) :
    rightRangeFactorIdemp hKL B J =
      blockOp hKL (.id ℂ K - B ∘L J) (B - B ∘L J ∘L B) J (J ∘L B) := by rfl

@[simp, grind =] theorem block11_rightRangeFactorIdemp (hKL : K.IsTopCompl L)
    (B : L →L[ℂ] K) (J : K →L[ℂ] L) :
    block11 hKL (rightRangeFactorIdemp hKL B J) = .id ℂ K - B ∘L J := by
  rw [rightRangeFactorIdemp_def, block11_blockOp]

@[simp, grind =] theorem block12_rightRangeFactorIdemp (hKL : K.IsTopCompl L)
    (B : L →L[ℂ] K) (J : K →L[ℂ] L) :
    block12 hKL (rightRangeFactorIdemp hKL B J) = B - B ∘L J ∘L B := by
  rw [rightRangeFactorIdemp_def, block12_blockOp]

@[simp, grind =] theorem block21_rightRangeFactorIdemp (hKL : K.IsTopCompl L)
    (B : L →L[ℂ] K) (J : K →L[ℂ] L) :
    block21 hKL (rightRangeFactorIdemp hKL B J) = J := by
  rw [rightRangeFactorIdemp_def, block21_blockOp]

@[simp, grind =] theorem block22_rightRangeFactorIdemp (hKL : K.IsTopCompl L)
    (B : L →L[ℂ] K) (J : K →L[ℂ] L) :
    block22 hKL (rightRangeFactorIdemp hKL B J) = J ∘L B := by
  rw [rightRangeFactorIdemp_def, block22_blockOp]

/-- `rightRangeFactorIdemp hKL B J` is unconditionally an idempotent for every `B` and `J`. -/
@[simp]
theorem isIdempotentElem_rightRangeFactorIdemp (hKL : K.IsTopCompl L)
    (B : L →L[ℂ] K) (J : K →L[ℂ] L) :
    IsIdempotentElem (rightRangeFactorIdemp hKL B J) := by
  rw [rightRangeFactorIdemp_def, blockOp_isIdempotentElem_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext u <;> simp [sub_eq_add_neg, add_assoc]

/-- Distinct operators `J₁ ≠ J₂` yield distinct right idempotent factors
`rightRangeFactorIdemp hKL B J₁ ≠ rightRangeFactorIdemp hKL B J₂`. -/
theorem rightRangeFactorIdemp_ne_of_ne (hKL : K.IsTopCompl L) (B : L →L[ℂ] K)
    {J₁ J₂ : K →L[ℂ] L} (hJ : J₁ ≠ J₂) :
    rightRangeFactorIdemp hKL B J₁ ≠ rightRangeFactorIdemp hKL B J₂ := fun heq =>
  hJ (by simpa using congrArg (block21 hKL) heq)

/-- Whenever `Jstar ∘L J = .id ℂ K`, the product of `leftRangeFactorIdemp hKL T₁ B Jstar` and
`rightRangeFactorIdemp hKL B J` equals `blockOp hKL T₁ (T₁ ∘L B) 0 0`. -/
theorem leftRangeFactorIdemp_mul_rightRangeFactorIdemp (hKL : K.IsTopCompl L)
    (T₁ : K →L[ℂ] K) (B : L →L[ℂ] K) {J : K →L[ℂ] L} {Jstar : L →L[ℂ] K}
    (hJJ : Jstar ∘L J = .id ℂ K) :
    leftRangeFactorIdemp hKL T₁ B Jstar * rightRangeFactorIdemp hKL B J =
      blockOp hKL T₁ (T₁ ∘L B) 0 0 := by
  have hJstarJ : ∀ k : K, Jstar (J k) = k := fun k => DFunLike.congr_fun hJJ k
  rw [leftRangeFactorIdemp_def, localBlockIdemp_def, rightRangeFactorIdemp_def,
    blockOp_mul, blockOp_eq_iff]
  refine ⟨?_, ?_, by simp, by simp⟩ <;> ext u <;> simp [hJstarJ]

/-- The algebraic range of `blockOp hKL T₁ T₂ 0 0` coincides with `(range T₁).map K.subtype` if and
only if `range T₂ ≤ range T₁`. -/
theorem range_blockOp_upper_eq_map_left_iff (hKL : K.IsTopCompl L)
    (T₁ : K →L[ℂ] K) (T₂ : L →L[ℂ] K) :
    LinearMap.range (blockOp hKL T₁ T₂ 0 0 : X →ₗ[ℂ] X) =
        (LinearMap.range (T₁ : K →ₗ[ℂ] K)).map K.subtype ↔
      LinearMap.range (T₂ : L →ₗ[ℂ] K) ≤ LinearMap.range (T₁ : K →ₗ[ℂ] K) := by
  rw [range_blockOp_upper, sup_eq_left,
    Submodule.map_le_map_iff_of_injective Subtype.val_injective]

/-- In any local block representation `h : IsLocalBlockRep T K L`, `range T` equals
`(range T₁).map K.subtype` if and only if `range T₂ ≤ range T₁`. -/
theorem IsLocalBlockRep.range_eq_map_block11_iff {T : X →L[ℂ] X} (h : IsLocalBlockRep T K L) :
    LinearMap.range (T : X →ₗ[ℂ] X) =
        (LinearMap.range (block11 h.isTopCompl T : K →ₗ[ℂ] K)).map K.subtype ↔
      LinearMap.range (block12 h.isTopCompl T : L →ₗ[ℂ] K) ≤
        LinearMap.range (block11 h.isTopCompl T : K →ₗ[ℂ] K) := by
  have hRT : LinearMap.range (T : X →ₗ[ℂ] X) =
      LinearMap.range (blockOp h.isTopCompl (block11 h.isTopCompl T)
        (block12 h.isTopCompl T) 0 0 : X →ₗ[ℂ] X) :=
    congrArg (fun S : X →L[ℂ] X => LinearMap.range (S : X →ₗ[ℂ] X)) h.eq_blockOp
  rw [hRT]
  exact range_blockOp_upper_eq_map_left_iff h.isTopCompl _ _

end FactorConstruction

section UnitCircleFamily

/-- Rational stereographic parameterization $z(t) = \frac{(1 - t^2) + 2 i t}{1 + t^2}$ of the
complex unit circle minus $\{-1\}$. -/
noncomputable def unitCircleParam (t : ℝ) : ℂ :=
  (((1 - t ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) / ((1 + t ^ 2 : ℝ) : ℂ)

theorem unitCircleParam_def :
    unitCircleParam = fun t : ℝ =>
      (((1 - t ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) / ((1 + t ^ 2 : ℝ) : ℂ) := by
  rfl

theorem unitCircleParam_apply (t : ℝ) :
    unitCircleParam t =
      (((1 - t ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) / ((1 + t ^ 2 : ℝ) : ℂ) := by
  rfl

/-- Every point `unitCircleParam t` satisfies `star (unitCircleParam t) * unitCircleParam t = 1`. -/
theorem star_mul_unitCircleParam (t : ℝ) :
    star (unitCircleParam t) * unitCircleParam t = 1 := by
  have hden_pos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hden : ((1 + t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
  rw [unitCircleParam_apply]
  change (starRingEnd ℂ)
      ((((1 - t ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) / ((1 + t ^ 2 : ℝ) : ℂ)) *
      ((((1 - t ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) / ((1 + t ^ 2 : ℝ) : ℂ)) = 1
  rw [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hden hden)]
  calc
    (((1 - t ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * -Complex.I) *
        (((1 - t ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)
      = ((1 - t ^ 2 : ℝ) : ℂ) ^ 2 - ((2 * t : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 := by ring
    _ = ((1 + t ^ 2 : ℝ) : ℂ) * ((1 + t ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring

@[simp]
theorem conj_mul_unitCircleParam (t : ℝ) :
    (starRingEnd ℂ) (unitCircleParam t) * unitCircleParam t = 1 :=
  star_mul_unitCircleParam t

/-- Every point `unitCircleParam t` satisfies `unitCircleParam t * star (unitCircleParam t) = 1`. -/
theorem mul_star_unitCircleParam (t : ℝ) :
    unitCircleParam t * star (unitCircleParam t) = 1 := by
  rw [mul_comm, star_mul_unitCircleParam]

@[simp]
theorem mul_conj_unitCircleParam (t : ℝ) :
    unitCircleParam t * (starRingEnd ℂ) (unitCircleParam t) = 1 :=
  mul_star_unitCircleParam t

/-- Every point `unitCircleParam t` has unit complex norm `‖unitCircleParam t‖ = 1`. -/
@[simp]
theorem norm_unitCircleParam (t : ℝ) : ‖unitCircleParam t‖ = 1 := by
  have h1 : ‖star (unitCircleParam t) * unitCircleParam t‖ = ‖(1 : ℂ)‖ :=
    congrArg norm (star_mul_unitCircleParam t)
  rw [norm_mul, norm_star, norm_one] at h1
  nlinarith [norm_nonneg (unitCircleParam t)]

/-- The parameterization `unitCircleParam : ℝ → ℂ` is injective. -/
theorem unitCircleParam_injective : Function.Injective unitCircleParam := by
  intro s t hst
  have hs_pos : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have ht_pos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hs0 : ((1 + s ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have ht0 : ((1 + t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  rw [unitCircleParam_apply, unitCircleParam_apply, div_eq_div_iff hs0 ht0] at hst
  have hre : (1 - s ^ 2) * (1 + t ^ 2) = (1 - t ^ 2) * (1 + s ^ 2) := by
    have h := congrArg Complex.re hst
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, sub_zero] at h
    exact h
  have him : 2 * s * (1 + t ^ 2) = 2 * t * (1 + s ^ 2) := by
    have h := congrArg Complex.im hst
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at h
    exact h
  have hsq : s ^ 2 = t ^ 2 := by linarith
  rw [hsq] at him; nlinarith

/-- Rescaling `J` by `unitCircleParam t` and `Jstar` by `star (unitCircleParam t)` preserves the
left-inverse relation `Jstar ∘L J = .id ℂ K`. -/
theorem star_unitCircleParam_smul_comp_smul {K L : Type*}
    [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup L] [NormedSpace ℂ L]
    {J : K →L[ℂ] L} {Jstar : L →L[ℂ] K} (hJJ : Jstar ∘L J = .id ℂ K) (t : ℝ) :
    (star (unitCircleParam t) • Jstar) ∘L (unitCircleParam t • J) = .id ℂ K := by
  ext k
  simp only [comp_apply, smul_apply, map_smul, smul_smul, mul_star_unitCircleParam, one_smul]
  exact DFunLike.congr_fun hJJ k

/-- On any complex normed space `X = K ⊕ L` with `K ≠ ⊥`, whenever `T₂ = T₁ ∘L B` and
`Jstar ∘L J = .id ℂ K`, rotating `(J, Jstar)` along `unitCircleParam` produces an uncountable
family of distinct idempotent factorizations `(U, V)` of `blockOp hKL T₁ T₂ 0 0`. -/
theorem uncountable_idempotent_factorizations_of_comp_eq {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {K L : Submodule ℂ X}
    (hKL : K.IsTopCompl L) (hK : K ≠ ⊥) {T₁ : K →L[ℂ] K} {T₂ B : L →L[ℂ] K}
    (hTB : T₂ = T₁ ∘L B) {J : K →L[ℂ] L} {Jstar : L →L[ℂ] K} (hJJ : Jstar ∘L J = .id ℂ K) :
    blockOp hKL T₁ T₂ 0 0 ∈ idempotentPow (X →L[ℂ] X) 2 ∧
      Uncountable {p : (X →L[ℂ] X) × (X →L[ℂ] X) |
        IsIdempotentElem p.1 ∧ IsIdempotentElem p.2 ∧
          p.1 * p.2 = blockOp hKL T₁ T₂ 0 0} := by
  have hpow : blockOp hKL T₁ T₂ 0 0 ∈ idempotentPow (X →L[ℂ] X) 2 :=
    mem_idempotentPow_two_iff.mpr
      ⟨leftRangeFactorIdemp hKL T₁ B Jstar, rightRangeFactorIdemp hKL B J,
        isIdempotentElem_leftRangeFactorIdemp hKL T₁ B Jstar,
        isIdempotentElem_rightRangeFactorIdemp hKL B J,
        (leftRangeFactorIdemp_mul_rightRangeFactorIdemp hKL T₁ B hJJ).trans (hTB ▸ rfl)⟩
  obtain ⟨k₀, hk₀_mem, hk₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  let v₀ : K := ⟨k₀, hk₀_mem⟩
  have hJv₀ : J v₀ ≠ 0 := fun h0 => hk₀_ne <| congrArg Subtype.val <| by
    simpa [h0] using (DFunLike.congr_fun hJJ v₀).symm
  let Φ : ℝ → {p : (X →L[ℂ] X) × (X →L[ℂ] X) |
      IsIdempotentElem p.1 ∧ IsIdempotentElem p.2 ∧ p.1 * p.2 = blockOp hKL T₁ T₂ 0 0} :=
    fun t => ⟨(leftRangeFactorIdemp hKL T₁ B (star (unitCircleParam t) • Jstar),
        rightRangeFactorIdemp hKL B (unitCircleParam t • J)),
      isIdempotentElem_leftRangeFactorIdemp _ _ _ _,
      isIdempotentElem_rightRangeFactorIdemp _ _ _,
      (leftRangeFactorIdemp_mul_rightRangeFactorIdemp hKL T₁ B
        (star_unitCircleParam_smul_comp_smul hJJ t)).trans (hTB ▸ rfl)⟩
  have hΦ_inj : Function.Injective Φ := fun s t hst => by
    have hV : rightRangeFactorIdemp hKL B (unitCircleParam s • J) =
        rightRangeFactorIdemp hKL B (unitCircleParam t • J) :=
      (Prod.mk.inj (Subtype.ext_iff.mp hst)).2
    have hJst : unitCircleParam s • J = unitCircleParam t • J := by
      simpa using congrArg (block21 hKL) hV
    have hvec : (unitCircleParam s - unitCircleParam t) • J v₀ = 0 := by
      rw [sub_smul]; exact sub_eq_zero.mpr (DFunLike.congr_fun hJst v₀)
    exact unitCircleParam_injective (sub_eq_zero.mp ((smul_eq_zero.mp hvec).resolve_right hJv₀))
  exact ⟨hpow, hΦ_inj.uncountable⟩

end UnitCircleFamily

section MainTheorem43

/-- On a complete complex Banach space `X`, if `h : IsLocalBlockRep T K L` satisfies
`range T₂ ≤ range T₁`, `ker T₁` is topologically complemented in `K`, and `K` embeds as a
complemented subspace of `L`, then `T` is a product of two idempotents in uncountably many distinct
ways parameterized by left-invertible embeddings `J : K →L[ℂ] L`. -/
theorem banach_localBlockRep_factorizations_of_range_le {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {K L : Submodule ℂ X} {T : X →L[ℂ] X} (h : IsLocalBlockRep T K L)
    (hRange : LinearMap.range (block12 h.isTopCompl T : L →ₗ[ℂ] K) ≤
      LinearMap.range (block11 h.isTopCompl T : K →ₗ[ℂ] K))
    (hCompl : (LinearMap.ker (block11 h.isTopCompl T : K →ₗ[ℂ] K)).ClosedComplemented)
    (hIso : ContinuousLinearMap.IsComplementedSubspaceIso ℂ K L) :
    (∃ (J : K →L[ℂ] L) (Jstar : L →L[ℂ] K),
        Function.Injective J ∧
        (LinearMap.range (J : K →ₗ[ℂ] L)).ClosedComplemented ∧
        Jstar ∘L J = .id ℂ K) ∧
      (∃ B : L →L[ℂ] K,
        block12 h.isTopCompl T = block11 h.isTopCompl T ∘L B ∧
        LinearMap.ker (B : L →ₗ[ℂ] K) =
          LinearMap.ker (block12 h.isTopCompl T : L →ₗ[ℂ] K) ∧
        ∀ (J : K →L[ℂ] L) (Jstar : L →L[ℂ] K),
          Jstar ∘L J = .id ℂ K →
            IsIdempotentElem
              (leftRangeFactorIdemp h.isTopCompl (block11 h.isTopCompl T) B Jstar) ∧
            IsIdempotentElem (rightRangeFactorIdemp h.isTopCompl B J) ∧
            leftRangeFactorIdemp h.isTopCompl (block11 h.isTopCompl T) B Jstar *
              rightRangeFactorIdemp h.isTopCompl B J = T) ∧
      T ∈ idempotentPow (X →L[ℂ] X) 2 ∧
      Uncountable {p : (X →L[ℂ] X) × (X →L[ℂ] X) |
        IsIdempotentElem p.1 ∧ IsIdempotentElem p.2 ∧ p.1 * p.2 = T} := by
  have : CompleteSpace K := h.isTopCompl.isClosed.completeSpace_coe
  have : CompleteSpace L := h.isTopCompl.symm.isClosed.completeSpace_coe
  obtain ⟨J₀, Jstar₀, hJJ₀⟩ := ContinuousLinearMap.isComplementedSubspaceIso_iff.mp hIso
  have hLeft₀ : Function.LeftInverse Jstar₀ J₀ := fun k => DFunLike.congr_fun hJJ₀ k
  obtain ⟨B, hTB, hkerB⟩ := exists_comp_eq_and_ker_eq_of_closedComplemented_ker hCompl hRange
  obtain ⟨hpow_blk, hunc_blk⟩ := uncountable_idempotent_factorizations_of_comp_eq
    h.isTopCompl h.isProperTopCompl.ne_bot_left hTB hJJ₀
  refine ⟨⟨J₀, Jstar₀, hLeft₀.injective,
      J₀.closedComplemented_range_of_leftInverse Jstar₀ hLeft₀, hJJ₀⟩,
    ⟨B, hTB, hkerB, fun J Jstar hJJ =>
      ⟨isIdempotentElem_leftRangeFactorIdemp _ _ _ _,
       isIdempotentElem_rightRangeFactorIdemp _ _ _,
       (leftRangeFactorIdemp_mul_rightRangeFactorIdemp h.isTopCompl _ B hJJ).trans
         (hTB.symm ▸ h.eq_blockOp.symm)⟩⟩,
    h.eq_blockOp ▸ hpow_blk, h.eq_blockOp ▸ hunc_blk⟩

/-- On a complete complex Hilbert space `H`, if `h : IsLocalBlockRep T K L` satisfies
`range T₂ ≤ range T₁` and `topDim ℂ K ≤ topDim ℂ L`, then unconditionally (with no
kernel-complementedness hypothesis) `T` admits uncountably many distinct two-idempotent
factorizations. -/
theorem hilbert_localBlockRep_factorizations_of_topDim_le {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K L : Submodule ℂ H} {T : H →L[ℂ] H} (h : IsLocalBlockRep T K L)
    (hRange : LinearMap.range (block12 h.isTopCompl T : L →ₗ[ℂ] K) ≤
      LinearMap.range (block11 h.isTopCompl T : K →ₗ[ℂ] K))
    (hDim : topDim ℂ K ≤ topDim ℂ L) :
    (∃ (J : K →L[ℂ] L) (Jstar : L →L[ℂ] K),
        Function.Injective J ∧
        (LinearMap.range (J : K →ₗ[ℂ] L)).ClosedComplemented ∧
        Jstar ∘L J = .id ℂ K) ∧
      (∃ B : L →L[ℂ] K,
        block12 h.isTopCompl T = block11 h.isTopCompl T ∘L B ∧
        LinearMap.ker (B : L →ₗ[ℂ] K) =
          LinearMap.ker (block12 h.isTopCompl T : L →ₗ[ℂ] K) ∧
        ∀ (J : K →L[ℂ] L) (Jstar : L →L[ℂ] K),
          Jstar ∘L J = .id ℂ K →
            IsIdempotentElem
              (leftRangeFactorIdemp h.isTopCompl (block11 h.isTopCompl T) B Jstar) ∧
            IsIdempotentElem (rightRangeFactorIdemp h.isTopCompl B J) ∧
            leftRangeFactorIdemp h.isTopCompl (block11 h.isTopCompl T) B Jstar *
              rightRangeFactorIdemp h.isTopCompl B J = T) ∧
      T ∈ idempotentPow (H →L[ℂ] H) 2 ∧
      Uncountable {p : (H →L[ℂ] H) × (H →L[ℂ] H) |
        IsIdempotentElem p.1 ∧ IsIdempotentElem p.2 ∧ p.1 * p.2 = T} := by
  have : CompleteSpace K := h.isTopCompl.isClosed.completeSpace_coe
  have : CompleteSpace L := h.isTopCompl.symm.isClosed.completeSpace_coe
  exact banach_localBlockRep_factorizations_of_range_le h hRange
    (closedComplemented_ker_of_hilbert (block11 h.isTopCompl T))
    (isComplementedSubspaceIso_hilbert_iff_topDim_le.mpr hDim)

/-- Hilbert formulation in terms of `ContinuousLinearMap.IsComplementedSubspaceIso ℂ K L`,
unconditional with respect to kernel complementedness. -/
theorem hilbert_localBlockRep_factorizations_of_isComplementedSubspaceIso {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K L : Submodule ℂ H} {T : H →L[ℂ] H} (h : IsLocalBlockRep T K L)
    (hRange : LinearMap.range (block12 h.isTopCompl T : L →ₗ[ℂ] K) ≤
      LinearMap.range (block11 h.isTopCompl T : K →ₗ[ℂ] K))
    (hIso : ContinuousLinearMap.IsComplementedSubspaceIso ℂ K L) :
    T ∈ idempotentPow (H →L[ℂ] H) 2 ∧
      Uncountable {p : (H →L[ℂ] H) × (H →L[ℂ] H) |
        IsIdempotentElem p.1 ∧ IsIdempotentElem p.2 ∧ p.1 * p.2 = T} := by
  have : CompleteSpace K := h.isTopCompl.isClosed.completeSpace_coe
  have : CompleteSpace L := h.isTopCompl.symm.isClosed.completeSpace_coe
  have hres := banach_localBlockRep_factorizations_of_range_le h hRange
    (closedComplemented_ker_of_hilbert (block11 h.isTopCompl T)) hIso
  exact ⟨hres.2.2.1, hres.2.2.2⟩

end MainTheorem43

section Counterexamples43

private noncomputable def finThreeE (i : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  EuclideanSpace.single i (1 : ℂ)

private noncomputable def finThreeProj :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  (coordThreeCLM 0).smulRight (finThreeE 0) + (coordThreeCLM 1).smulRight (finThreeE 1)

private lemma isIdempotentElem_finThreeProj : IsIdempotentElem finThreeProj := by
  ext x j; fin_cases j <;> simp [finThreeProj, finThreeE]

private lemma finThreeProj_decomp (v : EuclideanSpace ℂ (Fin 3)) :
    finThreeProj v + v 2 • finThreeE 2 = v := by
  ext j; fin_cases j <;> simp [finThreeProj, finThreeE]

private noncomputable def finThreeK : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) :=
  LinearMap.range finThreeProj.toLinearMap

private noncomputable def finThreeL : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) :=
  LinearMap.ker finThreeProj.toLinearMap

private lemma finThreeK_isTopCompl : finThreeK.IsTopCompl finThreeL :=
  isIdempotentElem_finThreeProj.isTopCompl

private lemma finThree_no_factor_id :
    ¬ ∃ (C : finThreeK →L[ℂ] finThreeL) (B : finThreeL →L[ℂ] finThreeK),
      B ∘L C = .id ℂ finThreeK := by
  rintro ⟨C, B, hBC⟩
  have he₀K : finThreeE 0 ∈ finThreeK :=
    ⟨finThreeE 0, by ext j; fin_cases j <;> simp [finThreeProj, finThreeE]⟩
  have he₁K : finThreeE 1 ∈ finThreeK :=
    ⟨finThreeE 1, by ext j; fin_cases j <;> simp [finThreeProj, finThreeE]⟩
  have he₂L : finThreeE 2 ∈ finThreeL := by
    change finThreeProj (finThreeE 2) = 0; ext j; fin_cases j <;> simp [finThreeProj, finThreeE]
  have hmemL_eq : ∀ v : EuclideanSpace ℂ (Fin 3), v ∈ finThreeL → v = v 2 • finThreeE 2 :=
    fun v hv => by
      have hd := finThreeProj_decomp v
      rw [show finThreeProj v = 0 from hv, zero_add] at hd; exact hd.symm
  let k₀ : finThreeK := ⟨finThreeE 0, he₀K⟩
  let k₁ : finThreeK := ⟨finThreeE 1, he₁K⟩
  let l₀ : finThreeL := ⟨finThreeE 2, he₂L⟩
  have hl_eq : ∀ l : finThreeL, l = (l : EuclideanSpace ℂ (Fin 3)) 2 • l₀ :=
    fun l => Subtype.ext (hmemL_eq l.1 l.2)
  let c₀ : ℂ := (C k₀ : EuclideanSpace ℂ (Fin 3)) 2
  let c₁ : ℂ := (C k₁ : EuclideanSpace ℂ (Fin 3)) 2
  have hCk₀ : C k₀ = c₀ • l₀ := hl_eq (C k₀)
  have hCk₁ : C k₁ = c₁ • l₀ := hl_eq (C k₁)
  by_cases hc₀ : c₀ = 0
  · have hk₀0 : k₀ = 0 := by
      calc k₀ = (B ∘L C) k₀ := (DFunLike.congr_fun hBC k₀).symm
        _ = 0 := by change B (C k₀) = 0; simp [hCk₀, hc₀]
    have h10 := congrArg (fun u : finThreeK => (u : EuclideanSpace ℂ (Fin 3)) 0) hk₀0
    simp [k₀, finThreeE] at h10
  · have hC_comb : C (c₁ • k₀ - c₀ • k₁) = 0 := by
      rw [map_sub, map_smul, map_smul, hCk₀, hCk₁, smul_smul, smul_smul, mul_comm c₁ c₀, sub_self]
    have hcomb0 : c₁ • k₀ - c₀ • k₁ = 0 := by
      calc c₁ • k₀ - c₀ • k₁ = (B ∘L C) (c₁ • k₀ - c₀ • k₁) := (DFunLike.congr_fun hBC _).symm
        _ = 0 := by change B (C _) = 0; simp [hC_comb]
    have hcoord1 : c₀ = 0 := by
      have h1 := congrArg (fun u : finThreeK => (u : EuclideanSpace ℂ (Fin 3)) 1) hcomb0
      simpa [k₀, k₁, finThreeE] using h1
    exact hc₀ hcoord1

private lemma two_smul_finThreeProj_notMem_idempotentPow_two :
    ((2 : ℂ) • finThreeProj) ∉
      idempotentPow (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) 2 := by
  have hPe₀ : finThreeProj (finThreeE 0) = finThreeE 0 := by
    ext j; fin_cases j <;> simp [finThreeProj, finThreeE]
  have hmemL_eq : ∀ v : EuclideanSpace ℂ (Fin 3), v ∈ finThreeL → v = v 2 • finThreeE 2 :=
    fun v hv => by
      have hd := finThreeProj_decomp v
      rw [show finThreeProj v = 0 from hv, zero_add] at hd; exact hd.symm
  have hT_not_idem : ¬ IsIdempotentElem ((2 : ℂ) • finThreeProj) := fun hT => by
    have h := DFunLike.congr_fun hT.eq (finThreeE 0)
    change ((2 : ℂ) • finThreeProj) (((2 : ℂ) • finThreeProj) (finThreeE 0)) =
      ((2 : ℂ) • finThreeProj) (finThreeE 0) at h
    rw [smul_apply, smul_apply, hPe₀, map_smul, smul_smul, hPe₀] at h
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 0) h
    norm_num [finThreeE] at h0
  intro hpow2
  obtain ⟨E₁, E₂, hE₁, hE₂, hprod⟩ := mem_idempotentPow_two_iff.mp hpow2
  have hK_le_E₁ : finThreeK ≤ LinearMap.range E₁.toLinearMap := by
    rintro _ ⟨v, rfl⟩
    refine ⟨(2 : ℂ)⁻¹ • E₂ (finThreeProj v), ?_⟩
    change E₁ ((2 : ℂ)⁻¹ • E₂ (finThreeProj v)) = finThreeProj v
    have hTPv : (E₁ * E₂) (finThreeProj v) = (2 : ℂ) • finThreeProj v := by
      rw [hprod, smul_apply,
        show finThreeProj (finThreeProj v) = finThreeProj v from
          DFunLike.congr_fun isIdempotentElem_finThreeProj v]
    rw [map_smul]; change (2 : ℂ)⁻¹ • (E₁ * E₂) (finThreeProj v) = finThreeProj v
    rw [hTPv, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hE₁_le_K : LinearMap.range E₁.toLinearMap ≤ finThreeK := by
    rintro _ ⟨y, rfl⟩; change E₁ y ∈ finThreeK
    by_cases hc : (E₁ y) 2 = 0
    · rw [← finThreeProj_decomp (E₁ y), hc, zero_smul, add_zero]; exact ⟨E₁ y, rfl⟩
    · exfalso
      have he₂_mem : finThreeE 2 ∈ LinearMap.range E₁.toLinearMap := by
        have hsub : (E₁ y) 2 • finThreeE 2 ∈ LinearMap.range E₁.toLinearMap := by
          rw [← sub_eq_of_eq_add' (finThreeProj_decomp (E₁ y)).symm]
          exact Submodule.sub_mem _ ⟨y, rfl⟩ (hK_le_E₁ ⟨E₁ y, rfl⟩)
        simpa [smul_smul, inv_mul_cancel₀ hc] using
          Submodule.smul_mem (LinearMap.range E₁.toLinearMap) ((E₁ y) 2)⁻¹ hsub
      have hE₁_one : E₁ = 1 := ContinuousLinearMap.ext fun v => by
        have hv_mem : v ∈ LinearMap.range E₁.toLinearMap := by
          rw [← finThreeProj_decomp v]
          exact Submodule.add_mem _ (hK_le_E₁ ⟨v, rfl⟩) (Submodule.smul_mem _ (v 2) he₂_mem)
        rcases hv_mem with ⟨u, rfl⟩; exact DFunLike.congr_fun hE₁ u
      rw [hE₁_one, one_mul] at hprod; exact hT_not_idem (hprod ▸ hE₂)
  obtain ⟨B, hE₁_eq⟩ :=
    (mem_idempotentsWithRange_iff_exists_localBlockIdemp finThreeK_isTopCompl E₁).mp
      (mem_idempotentsWithRange_iff.mpr ⟨hE₁, le_antisymm hE₁_le_K hK_le_E₁⟩)
  have hkerE₂_le_L : ∀ z, E₂ z = 0 → z = z 2 • finThreeE 2 := fun z hz => by
    have hTz : ((2 : ℂ) • finThreeProj) z = 0 := by
      rw [← hprod]; change E₁ (E₂ z) = 0; simp [hz]
    rw [smul_apply, smul_eq_zero] at hTz
    exact hmemL_eq z (hTz.resolve_left two_ne_zero)
  have hE₂_e₂ : E₂ (finThreeE 2) = 0 := by
    by_contra hne
    have hker_diff : E₂ (finThreeE 2 - E₂ (finThreeE 2)) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr (DFunLike.congr_fun hE₂ (finThreeE 2)).symm
    have hd_eq := hkerE₂_le_L _ hker_diff
    have hd_smul : (finThreeE 2 - E₂ (finThreeE 2)) 2 • E₂ (finThreeE 2) = 0 := by
      rw [← map_smul, ← hd_eq, hker_diff]
    have hd0 : (finThreeE 2 - E₂ (finThreeE 2)) 2 = 0 := (smul_eq_zero.mp hd_smul).resolve_right hne
    rw [hd0, zero_smul] at hd_eq
    have hE₂_fix_e₂ : E₂ (finThreeE 2) = finThreeE 2 := (sub_eq_zero.mp hd_eq).symm
    have hE₂_one : E₂ = 1 := ContinuousLinearMap.ext fun v => by
      have hkv : E₂ (v - E₂ v) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr (DFunLike.congr_fun hE₂ v).symm
      have hv_eq := hkerE₂_le_L _ hkv
      have hc0 : (v - E₂ v) 2 • finThreeE 2 = 0 := by
        calc (v - E₂ v) 2 • finThreeE 2 = E₂ ((v - E₂ v) 2 • finThreeE 2) := by
              rw [map_smul, hE₂_fix_e₂]
          _ = 0 := by rw [← hv_eq, hkv]
      rw [hc0] at hv_eq; exact (sub_eq_zero.mp hv_eq).symm
    rw [hE₂_one, mul_one] at hprod; exact hT_not_idem (hprod ▸ hE₁)
  have hE₂_on_L : ∀ l : finThreeL, E₂ (l : EuclideanSpace ℂ (Fin 3)) = 0 := fun l => by
    rw [hmemL_eq l.1 l.2, map_smul, hE₂_e₂, smul_zero]
  have h12_E₂ : block12 finThreeK_isTopCompl E₂ = 0 :=
    ContinuousLinearMap.ext fun l => Subtype.ext (by simp [block12_def, hE₂_on_L l])
  have h22_E₂ : block22 finThreeK_isTopCompl E₂ = 0 :=
    ContinuousLinearMap.ext fun l => Subtype.ext (by simp [block22_def, hE₂_on_L l])
  let A := block11 finThreeK_isTopCompl E₂; let C := block21 finThreeK_isTopCompl E₂
  have hE₂_blk : E₂ = blockOp finThreeK_isTopCompl A 0 C 0 := by
    conv_lhs => rw [← blockOp_blocks finThreeK_isTopCompl E₂, h12_E₂, h22_E₂]
  have hE₂_idem_blk :=
    (blockOp_isIdempotentElem_iff finThreeK_isTopCompl A 0 C 0).mp (hE₂_blk ▸ hE₂)
  have hAA : A ∘L A = A := by simpa using hE₂_idem_blk.1
  have hCA : C ∘L A = C := by simpa using hE₂_idem_blk.2.2.1
  have hT_blk : (2 : ℂ) • finThreeProj =
      blockOp finThreeK_isTopCompl ((2 : ℂ) • .id ℂ finThreeK) 0 0 0 := by
    symm; apply ContinuousLinearMap.ext; intro v
    let k : finThreeK := ⟨finThreeProj v, ⟨v, rfl⟩⟩
    let l : finThreeL := ⟨v 2 • finThreeE 2, Submodule.smul_mem finThreeL (v 2) (by
      change finThreeProj (finThreeE 2) = 0; ext j; fin_cases j <;> simp [finThreeProj, finThreeE])⟩
    have hv_kl : v = (k : EuclideanSpace ℂ (Fin 3)) + (l : EuclideanSpace ℂ (Fin 3)) :=
      (finThreeProj_decomp v).symm
    rw [hv_kl, map_add, map_add]
    have hPl : finThreeProj (l : EuclideanSpace ℂ (Fin 3)) = 0 := l.2
    have hPk : finThreeProj (k : EuclideanSpace ℂ (Fin 3)) = k :=
      DFunLike.congr_fun isIdempotentElem_finThreeProj v
    simp [hPl, hPk]
  have hABC : A + B ∘L C = (2 : ℂ) • .id ℂ finThreeK := by
    rw [hE₁_eq, hE₂_blk, hT_blk, localBlockIdemp_def, blockOp_mul] at hprod
    simpa using ((blockOp_eq_iff finThreeK_isTopCompl).mp hprod).1
  have htwoA : (2 : ℂ) • A = (2 : ℂ) • .id ℂ finThreeK := by
    have hcomp := congrArg (fun M : finThreeK →L[ℂ] finThreeK => M ∘L A) hABC
    simp only [add_comp, ContinuousLinearMap.comp_assoc, hAA, hCA, smul_comp, id_comp] at hcomp
    exact hcomp.symm.trans hABC
  have hA_id : A = .id ℂ finThreeK :=
    smul_right_injective (finThreeK →L[ℂ] finThreeK) two_ne_zero htwoA
  rw [hA_id, two_smul] at hABC
  exact finThree_no_factor_id ⟨C, B, add_left_cancel hABC⟩

/-- On `H = EuclideanSpace ℂ (Fin 3)` (`2 ≤ topDim ℂ H`), `K = span {e₀, e₁}`, `L = span {e₂}`,
and `T = diag(2, 2, 0)` satisfy every standing and local assumption (`IsLocalBlockRep T K L`,
`T ≠ 0`, `T ≠ 1`, nonzero left and right annihilators, `T₁ ≠ id_K`, `range T = range T₁`, and
`IsComplementedSubspaceIso ℂ K H`), yet `¬ IsComplementedSubspaceIso ℂ K L` and
`T ∉ idempotentPow (H →L[ℂ] H) 2`. -/
theorem hilbert_counterexample_essential_containment_in_ambient :
    2 ≤ topDim ℂ (EuclideanSpace ℂ (Fin 3)) ∧
      ∃ (K L : Submodule ℂ (EuclideanSpace ℂ (Fin 3)))
        (T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
        (h : IsLocalBlockRep T K L),
        T ≠ 0 ∧ T ≠ 1 ∧
        HasNonzeroLeftAnnihilator T ∧ HasNonzeroRightAnnihilator T ∧
        block11 h.isTopCompl T ≠ .id ℂ K ∧
        LinearMap.range (T : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) =
          (LinearMap.range (block11 h.isTopCompl T : K →ₗ[ℂ] K)).map K.subtype ∧
        ContinuousLinearMap.IsComplementedSubspaceIso ℂ K (EuclideanSpace ℂ (Fin 3)) ∧
        ¬ ContinuousLinearMap.IsComplementedSubspaceIso ℂ K L ∧
        T ∉ idempotentPow (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) 2 := by
  have he₀_ne : finThreeE 0 ≠ 0 := fun h0 => by
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 0) h0; simp [finThreeE] at h
  have he₂_ne : finThreeE 2 ≠ 0 := fun h0 => by
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 2) h0; simp [finThreeE] at h
  have hdim : 2 ≤ topDim ℂ (EuclideanSpace ℂ (Fin 3)) :=
    two_le_topDim_of_ne_zero_of_forall_ne_smul (e₁ := finThreeE 0) (e₂ := finThreeE 1) he₀_ne
      fun c hc => by
        have h := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 1) hc; simp [finThreeE] at h
  have he₀K : finThreeE 0 ∈ finThreeK :=
    ⟨finThreeE 0, by ext j; fin_cases j <;> simp [finThreeProj, finThreeE]⟩
  have he₂L : finThreeE 2 ∈ finThreeL := by
    change finThreeProj (finThreeE 2) = 0; ext j; fin_cases j <;> simp [finThreeProj, finThreeE]
  have hPe₀ : finThreeProj (finThreeE 0) = finThreeE 0 := by
    ext j; fin_cases j <;> simp [finThreeProj, finThreeE]
  have hPe₂ : finThreeProj (finThreeE 2) = 0 := he₂L
  have hProper : IsProperTopCompl finThreeK finThreeL := isProperTopCompl_iff_left_proper.mpr
    ⟨ne_bot_of_mem_ne_zero he₀K he₀_ne, fun htop => he₂_ne
      ((Submodule.mem_bot ℂ).mp (finThreeK_isTopCompl.isCompl.inf_eq_bot ▸ ⟨htop ▸ trivial, he₂L⟩)),
      finThreeK_isTopCompl⟩
  let T₁ : finThreeK →L[ℂ] finThreeK := (2 : ℂ) • .id ℂ finThreeK
  let T := blockOp finThreeK_isTopCompl T₁ 0 0 0
  have hT_eq_twoP : T = (2 : ℂ) • finThreeProj := by
    apply ContinuousLinearMap.ext; intro v
    let k : finThreeK := ⟨finThreeProj v, ⟨v, rfl⟩⟩
    let l : finThreeL := ⟨v 2 • finThreeE 2, Submodule.smul_mem finThreeL (v 2) he₂L⟩
    have hv_kl : v = (k : EuclideanSpace ℂ (Fin 3)) + (l : EuclideanSpace ℂ (Fin 3)) :=
      (finThreeProj_decomp v).symm
    rw [hv_kl, map_add, map_add]
    have hPl : finThreeProj (l : EuclideanSpace ℂ (Fin 3)) = 0 := l.2
    have hPk : finThreeProj (k : EuclideanSpace ℂ (Fin 3)) = k :=
      DFunLike.congr_fun isIdempotentElem_finThreeProj v
    simp [T, T₁, hPl, hPk]
  have hT_ne0 : T ≠ 0 := fun h0 => he₀_ne <| by
    have h := congrArg (fun M : _ →L[ℂ] _ => M (finThreeE 0)) (h0.symm.trans hT_eq_twoP)
    simpa [hPe₀, two_ne_zero] using h.symm
  have hT_ne1 : T ≠ 1 := fun h1 => he₂_ne <| by
    have h := congrArg (fun M : _ →L[ℂ] _ => M (finThreeE 2)) (hT_eq_twoP.symm.trans h1)
    simpa [hPe₂] using h.symm
  have hLeft : HasNonzeroLeftAnnihilator T := by
    refine hasNonzeroLeftAnnihilator_iff.mpr ⟨1 - finThreeProj, fun h0 => ?_, ?_⟩
    · have hP1 : finThreeProj = 1 := (sub_eq_zero.mp h0).symm
      exact he₂_ne (by simpa [hP1] using hPe₂)
    · rw [hT_eq_twoP, mul_smul_comm, sub_mul, one_mul, isIdempotentElem_finThreeProj.eq,
        sub_self, smul_zero]
  have hRight : HasNonzeroRightAnnihilator T := by
    refine hasNonzeroRightAnnihilator_iff.mpr ⟨1 - finThreeProj, fun h0 => ?_, ?_⟩
    · have hP1 : finThreeProj = 1 := (sub_eq_zero.mp h0).symm
      exact he₂_ne (by simpa [hP1] using hPe₂)
    · rw [hT_eq_twoP, smul_mul_assoc, mul_sub, mul_one, isIdempotentElem_finThreeProj.eq,
        sub_self, smul_zero]
  have hLocal : IsLocalBlockRep T finThreeK finThreeL := isLocalBlockRep_iff.mpr
    ⟨hT_ne0, hLeft, hProper, Submodule.topologicalClosure_minimal _
      ((blockOp_range_le_left_iff finThreeK_isTopCompl T₁ 0 0 0).mpr ⟨rfl, rfl⟩)
      finThreeK_isTopCompl.isClosed⟩
  have hKL_eq : hLocal.isTopCompl = finThreeK_isTopCompl := rfl
  have h11_eq : block11 hLocal.isTopCompl T = T₁ := by rw [hKL_eq, block11_blockOp]
  have h12_eq : block12 hLocal.isTopCompl T = 0 := by rw [hKL_eq, block12_blockOp]
  have hT₁_ne_id : block11 hLocal.isTopCompl T ≠ .id ℂ finThreeK := by
    rw [h11_eq]; intro hid
    have h := congrArg (fun u : finThreeK => (u : EuclideanSpace ℂ (Fin 3)) 0)
      (DFunLike.congr_fun hid ⟨finThreeE 0, he₀K⟩)
    simp [T₁, finThreeE] at h
  have hRangeEq := hLocal.range_eq_map_block11_iff.mpr (by rw [h12_eq]; simp)
  have hIsoAmbient : ContinuousLinearMap.IsComplementedSubspaceIso ℂ finThreeK
      (EuclideanSpace ℂ (Fin 3)) :=
    ContinuousLinearMap.isComplementedSubspaceIso_iff.mpr
      ⟨finThreeK.subtypeL, finThreeProj.codRestrict finThreeK fun v => ⟨v, rfl⟩,
       ContinuousLinearMap.ext fun ⟨_, v, rfl⟩ =>
         Subtype.ext (DFunLike.congr_fun isIdempotentElem_finThreeProj v)⟩
  have hNoIsoKL : ¬ ContinuousLinearMap.IsComplementedSubspaceIso ℂ finThreeK finThreeL :=
    fun hIso => finThree_no_factor_id (ContinuousLinearMap.isComplementedSubspaceIso_iff.mp hIso)
  exact ⟨hdim, finThreeK, finThreeL, T, hLocal, hT_ne0, hT_ne1, hLeft, hRight, hT₁_ne_id,
    hRangeEq, hIsoAmbient, hNoIsoKL, hT_eq_twoP ▸ two_smul_finThreeProj_notMem_idempotentPow_two⟩

private noncomputable def treeProdA₁ :
    (lInftyTree × c0TreeQuot) →L[ℂ] (lInftyTree × c0TreeQuot) :=
  (ContinuousLinearMap.inr ℂ lInftyTree c0TreeQuot) ∘L
    c0TreeMkQ ∘L (ContinuousLinearMap.fst ℂ lInftyTree c0TreeQuot)

private noncomputable def treeProdA₂ :
    (lInftyTree × c0TreeQuot) →L[ℂ] (lInftyTree × c0TreeQuot) :=
  (ContinuousLinearMap.inr ℂ lInftyTree c0TreeQuot) ∘L
    (ContinuousLinearMap.snd ℂ lInftyTree c0TreeQuot)

private noncomputable def treeProdT₁ :
    LinearMap.range (ContinuousLinearMap.inl ℂ (lInftyTree × c0TreeQuot)
      (lInftyTree × c0TreeQuot) :
      (lInftyTree × c0TreeQuot) →ₗ[ℂ]
        (lInftyTree × c0TreeQuot) × (lInftyTree × c0TreeQuot)) →L[ℂ]
    LinearMap.range (ContinuousLinearMap.inl ℂ (lInftyTree × c0TreeQuot)
      (lInftyTree × c0TreeQuot) :
      (lInftyTree × c0TreeQuot) →ₗ[ℂ]
        (lInftyTree × c0TreeQuot) × (lInftyTree × c0TreeQuot)) :=
  liftProd11 (G₂ := lInftyTree × c0TreeQuot) treeProdA₁

private noncomputable def treeProdT₂ :
    LinearMap.range (ContinuousLinearMap.inr ℂ (lInftyTree × c0TreeQuot)
      (lInftyTree × c0TreeQuot) :
      (lInftyTree × c0TreeQuot) →ₗ[ℂ]
        (lInftyTree × c0TreeQuot) × (lInftyTree × c0TreeQuot)) →L[ℂ]
    LinearMap.range (ContinuousLinearMap.inl ℂ (lInftyTree × c0TreeQuot)
      (lInftyTree × c0TreeQuot) :
      (lInftyTree × c0TreeQuot) →ₗ[ℂ]
        (lInftyTree × c0TreeQuot) × (lInftyTree × c0TreeQuot)) :=
  liftProd12 (G₂ := lInftyTree × c0TreeQuot) treeProdA₂

private lemma treeProd_aux :
    treeProdA₁ ≠ 0 ∧ treeProdA₁ ≠ .id ℂ (lInftyTree × c0TreeQuot) ∧
      LinearMap.ker treeProdA₁.toLinearMap ≠ ⊥ ∧
      LinearMap.range treeProdA₂.toLinearMap ≤ LinearMap.range treeProdA₁.toLinearMap ∧
      LinearMap.range treeProdA₁.toLinearMap ≤ LinearMap.range treeProdA₂.toLinearMap ∧
      ¬ ∃ W : (lInftyTree × c0TreeQuot) →L[ℂ] (lInftyTree × c0TreeQuot),
        treeProdA₂ = treeProdA₁ ∘L W := by
  have : Nontrivial lInftyTree := by
    obtain ⟨x, _, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot c0TreeSub_ne_bot
    exact ⟨x, 0, hx0⟩
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : c0TreeQuot)
  obtain ⟨y₀, hy₀⟩ := surjective_c0TreeMkQ q₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h0 =>
      hq₀ (by simpa [treeProdA₁, hy₀] using congrArg Prod.snd (DFunLike.congr_fun h0 (y₀, 0)))
  · exact fun hid =>
      hq₀ (by simpa [treeProdA₁] using (congrArg Prod.snd (DFunLike.congr_fun hid (0, q₀))).symm)
  · exact ne_bot_of_mem_ne_zero (x := (0, q₀))
      (by change treeProdA₁ (0, q₀) = 0; simp [treeProdA₁]) fun h0 => hq₀ (Prod.mk.inj h0).2
  · rintro _ ⟨⟨_, q⟩, rfl⟩
    obtain ⟨y, hy⟩ := surjective_c0TreeMkQ q
    exact ⟨(y, 0),
      by change treeProdA₁ (y, 0) = treeProdA₂ (_, q); simp [treeProdA₁, treeProdA₂, hy]⟩
  · rintro _ ⟨⟨y, _⟩, rfl⟩
    exact ⟨(0, c0TreeMkQ y),
      by change treeProdA₂ (0, c0TreeMkQ y) = treeProdA₁ (y, _); simp [treeProdA₁, treeProdA₂]⟩
  · rintro ⟨W, hW⟩
    refine not_exists_right_inverse_c0TreeMkQ
      ⟨(ContinuousLinearMap.fst ℂ lInftyTree c0TreeQuot) ∘L W ∘L
        (ContinuousLinearMap.inr ℂ lInftyTree c0TreeQuot), ?_⟩
    ext q
    simpa [treeProdA₁, treeProdA₂] using congrArg Prod.snd (DFunLike.congr_fun hW (0, q))

/-- On the complete Banach space `(lInftyTree × c0TreeQuot) × (lInftyTree × c0TreeQuot)` of
topological dimension at least `2`, with `K = range inl` and `L = range inr`
(`IsComplementedSubspaceIso ℂ K L`), `T₁ (y, q) = (0, c0TreeMkQ y)` and `T₂ (y, q) = (0, q)`
satisfy every standing assumption and `range T₂ = range T₁` (`range T = range T₁`), yet `ker T₁`
is uncomplemented in `K` and no bounded `B : L →L[ℂ] K` satisfies `T₂ = T₁ ∘L B`. -/
theorem banach_counterexample_uncomplemented_ker_block11 :
    let G := lInftyTree × c0TreeQuot
    let K : Submodule ℂ (G × G) :=
      LinearMap.range (ContinuousLinearMap.inl ℂ G G : G →ₗ[ℂ] G × G)
    let L : Submodule ℂ (G × G) :=
      LinearMap.range (ContinuousLinearMap.inr ℂ G G : G →ₗ[ℂ] G × G)
    2 ≤ topDim ℂ (G × G) ∧
      ∃ (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K) (T₂ : L →L[ℂ] K),
        let T := blockOp hKL T₁ T₂ 0 0
        IsLocalBlockRep T K L ∧
        T ≠ 0 ∧ T ≠ 1 ∧
        HasNonzeroLeftAnnihilator T ∧ HasNonzeroRightAnnihilator T ∧
        T₁ ≠ .id ℂ K ∧
        LinearMap.range (T₂ : L →ₗ[ℂ] K) = LinearMap.range (T₁ : K →ₗ[ℂ] K) ∧
        LinearMap.range (T : (G × G) →ₗ[ℂ] (G × G)) =
          (LinearMap.range (T₁ : K →ₗ[ℂ] K)).map K.subtype ∧
        ContinuousLinearMap.IsComplementedSubspaceIso ℂ K L ∧
        ¬ (LinearMap.ker (T₁ : K →ₗ[ℂ] K)).ClosedComplemented ∧
        ¬ ∃ B : L →L[ℂ] K, T₂ = T₁ ∘L B := by
  dsimp only
  have hdim : 2 ≤ topDim ℂ ((lInftyTree × c0TreeQuot) × (lInftyTree × c0TreeQuot)) :=
    two_le_topDim_lInftyTree.trans (topDim_le_of_surjective_continuousLinearMap
      ((ContinuousLinearMap.fst ℂ lInftyTree c0TreeQuot).comp
        (ContinuousLinearMap.fst ℂ _ _)) fun y => ⟨((y, 0), (0, 0)), rfl⟩)
  have hKL := isTopCompl_range_inl_range_inr
    (G₁ := lInftyTree × c0TreeQuot) (G₂ := lInftyTree × c0TreeQuot)
  obtain ⟨hA₁_ne0, hA₁_ne_id, hker_A₁, hRA₁₂, hRA₂₁, hNoW⟩ := treeProd_aux
  obtain ⟨hLocal, hT_ne1⟩ :=
    isLocalBlockRep_prod_upper hKL treeProdT₂ (liftProd11_ne_zero hA₁_ne0)
  have hRight : HasNonzeroRightAnnihilator (blockOp hKL treeProdT₁ treeProdT₂ 0 0) :=
    (hasNonzeroRightAnnihilator_blockOp_upper_iff hKL treeProdT₁ treeProdT₂).mpr
      (Or.inl (ker_liftProd11_ne_bot hker_A₁))
  have hRangeEq12 := le_antisymm (range_liftProd12_le_liftProd11 hRA₁₂)
    (range_liftProd11_le_liftProd12 hRA₂₁)
  have hRangeT := (range_blockOp_upper_eq_map_left_iff hKL treeProdT₁ treeProdT₂).mpr hRangeEq12.le
  have hNoB := not_exists_comp_liftProd11 (G₂ := lInftyTree × c0TreeQuot) hNoW
  have hNoCompl : ¬ (LinearMap.ker treeProdT₁.toLinearMap).ClosedComplemented := fun hCompl => by
    have := hKL.isClosed.completeSpace_coe
    have := hKL.symm.isClosed.completeSpace_coe
    exact hNoB ((range_le_iff_exists_comp_eq_of_closedComplemented_ker
      treeProdT₂ treeProdT₁ hCompl).mp hRangeEq12.le)
  exact ⟨hdim, hKL, treeProdT₁, treeProdT₂, hLocal, hLocal.ne_zero, hT_ne1,
    hLocal.hasNonzeroLeftAnnihilator, hRight, liftProd11_ne_id hA₁_ne_id, hRangeEq12, hRangeT,
    isComplementedSubspaceIso_range_inl_inr (lInftyTree × c0TreeQuot), hNoCompl, hNoB⟩

end Counterexamples43

end Theorem43

/-! ### 4. Upper-Left Block Factorizations via Kernel-Valued Perturbations (Remark 4.4) -/

section Remark44

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] {K L : Submodule ℂ X}

/-- On any complex normed space `X = K ⊕ L` (without completeness or kernel-complementedness
hypotheses), whenever `range B ≤ ker T₁` and `Jstar ∘L J = .id ℂ K`, the idempotents
`leftRangeFactorIdemp hKL T₁ B Jstar` and `rightRangeFactorIdemp hKL B J` multiply to
`blockOp hKL T₁ 0 0 0`. -/
theorem leftRangeFactorIdemp_mul_rightRangeFactorIdemp_of_range_le_ker
    (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K) {B : L →L[ℂ] K}
    (hB : LinearMap.range (B : L →ₗ[ℂ] K) ≤ LinearMap.ker (T₁ : K →ₗ[ℂ] K))
    {J : K →L[ℂ] L} {Jstar : L →L[ℂ] K} (hJJ : Jstar ∘L J = .id ℂ K) :
    IsIdempotentElem (leftRangeFactorIdemp hKL T₁ B Jstar) ∧
      IsIdempotentElem (rightRangeFactorIdemp hKL B J) ∧
      leftRangeFactorIdemp hKL T₁ B Jstar * rightRangeFactorIdemp hKL B J =
        blockOp hKL T₁ 0 0 0 := by
  have hTB : T₁ ∘L B = 0 := ContinuousLinearMap.ext fun l => hB ⟨l, rfl⟩
  exact ⟨isIdempotentElem_leftRangeFactorIdemp hKL T₁ B Jstar,
    isIdempotentElem_rightRangeFactorIdemp hKL B J,
    (leftRangeFactorIdemp_mul_rightRangeFactorIdemp hKL T₁ B hJJ).trans (by rw [hTB])⟩

/-- Specialization to `B = 0`: whenever `Jstar ∘L J = .id ℂ K`,
`localBlockIdemp hKL ((T₁ - .id ℂ K) ∘L Jstar)` and `blockOp hKL (.id ℂ K) 0 J 0` are idempotents
multiplying to `blockOp hKL T₁ 0 0 0`. -/
theorem leftRangeFactorIdemp_zero_mul_rightRangeFactorIdemp_zero
    (hKL : K.IsTopCompl L) (T₁ : K →L[ℂ] K)
    {J : K →L[ℂ] L} {Jstar : L →L[ℂ] K} (hJJ : Jstar ∘L J = .id ℂ K) :
    IsIdempotentElem (localBlockIdemp hKL ((T₁ - .id ℂ K) ∘L Jstar)) ∧
      IsIdempotentElem (blockOp hKL (.id ℂ K) 0 J 0) ∧
      localBlockIdemp hKL ((T₁ - .id ℂ K) ∘L Jstar) * blockOp hKL (.id ℂ K) 0 J 0 =
        blockOp hKL T₁ 0 0 0 := by
  have h := leftRangeFactorIdemp_mul_rightRangeFactorIdemp_of_range_le_ker hKL T₁
    (B := 0) (by simp) hJJ
  simpa [leftRangeFactorIdemp_def, rightRangeFactorIdemp_def] using h

/-- Unconditional normed-space factorization of `blockOp hKL T₁ 0 0 0`: whenever `K` embeds as a
complemented subspace of `L`, `blockOp hKL T₁ 0 0 0 ∈ idempotentPow (X →L[ℂ] X) 2` for every
`T₁ : K →L[ℂ] K`, and if `K ≠ ⊥` there are uncountably many distinct two-idempotent
factorizations. -/
theorem blockOp_upperLeft_mem_idempotentPow_two_and_uncountable
    (hKL : K.IsTopCompl L) (hIso : ContinuousLinearMap.IsComplementedSubspaceIso ℂ K L)
    (T₁ : K →L[ℂ] K) :
    blockOp hKL T₁ 0 0 0 ∈ idempotentPow (X →L[ℂ] X) 2 ∧
      (K ≠ ⊥ → Uncountable {p : (X →L[ℂ] X) × (X →L[ℂ] X) |
        IsIdempotentElem p.1 ∧ IsIdempotentElem p.2 ∧
          p.1 * p.2 = blockOp hKL T₁ 0 0 0}) := by
  obtain ⟨J, Jstar, hJJ⟩ := ContinuousLinearMap.isComplementedSubspaceIso_iff.mp hIso
  obtain ⟨hU, hV, hmul⟩ := leftRangeFactorIdemp_zero_mul_rightRangeFactorIdemp_zero hKL T₁ hJJ
  refine ⟨mem_idempotentPow_two_iff.mpr ⟨_, _, hU, hV, hmul⟩, fun hK => ?_⟩
  exact (uncountable_idempotent_factorizations_of_comp_eq hKL hK (B := 0) (by simp) hJJ).2

end Remark44

end Papers.arxiv_2411_10118
