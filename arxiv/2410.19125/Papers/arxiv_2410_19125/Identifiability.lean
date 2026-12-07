module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renat Sergazinov, Armeen Taeb, Irina
   Gaynanova, "A spectral method for multi-view subspace learning using the product of
   projections", arXiv:2410.19125 (v2), https://arxiv.org/abs/2410.19125. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19125.Defs

import Mathlib.Tactic

/-!
# Identifiability, Noiseless Product of Projections, and AJIVE Comparison

Formalizes the two-view and multi-view subspace identifiability results, the noiseless
product-of-projections spectral decomposition, the algebraic comparison with AJIVE's averaged
projection operator, the product Marchenko–Pastur edge/density properties, and subspace F-score
bounds for `arXiv:2410.19125v2`.

## Main declarations

* `Papers.«arxiv-2410.19125».nonOrthIndiv_sup_orthIndiv_eq_indiv`,
  `Papers.«arxiv-2410.19125».jointSubspace_sup_indivSubspace`,
  `Papers.«arxiv-2410.19125».identifiability_existence`,
  `Papers.«arxiv-2410.19125».identifiability_uniqueness`,
  `Papers.«arxiv-2410.19125».identifiability_existsUnique`: two-view three-part identifiability
  (Lemma `lemma:identifiability`).
* `Papers.«arxiv-2410.19125».orthProj_eq_joint_add_indiv`,
  `Papers.«arxiv-2410.19125».prodProj_noiseless_decomp`,
  `Papers.«arxiv-2410.19125».symmProdProj_noiseless_decomp`,
  `Papers.«arxiv-2410.19125».spectralNorm_orthProj_nonOrthIndiv_lt_one`,
  `Papers.«arxiv-2410.19125».noiseless_prodProj_singularValues`,
  `Papers.«arxiv-2410.19125».noiseless_joint_recovery`,
  `Papers.«arxiv-2410.19125».noiseless_joint_recovery_right`,
  `Papers.«arxiv-2410.19125».orthProj_mul_one_sub_joint`,
  `Papers.«arxiv-2410.19125».noiseless_indiv_recovery`,
  `Papers.«arxiv-2410.19125».noiseless_indiv_recovery_right`,
  `Papers.«arxiv-2410.19125».finrank_view_sub_joint`: noiseless product-of-projections spectral
  clustering and subspace recovery (Section 3.1).
* `Papers.«arxiv-2410.19125».multiview_identifiability_existence`,
  `Papers.«arxiv-2410.19125».multiview_identifiability_uniqueness`: multi-view identifiability for
  `K ≥ 1` views (Lemma `lemma:identifiability-multiview`).
* `Papers.«arxiv-2410.19125».two_mul_sumAvgProj_sq_sub_eq_symmProdProj`,
  `Papers.«arxiv-2410.19125».sumAvgProj_threePart_decomp`,
  `Papers.«arxiv-2410.19125».sumAvgProj_mul_orthIndiv`,
  `Papers.«arxiv-2410.19125».sumAvgProj_eigengap_half`: AJIVE comparison (Appendix A.6).
* `Papers.«arxiv-2410.19125».productMpLowerEdge_nonneg`,
  `Papers.«arxiv-2410.19125».productMpLowerEdge_le_upperEdge`,
  `Papers.«arxiv-2410.19125».productMpUpperEdge_le_one`,
  `Papers.«arxiv-2410.19125».productMpUpperEdge_lt_one_of_sum_lt_one`,
  `Papers.«arxiv-2410.19125».productMpDensity_nonneg`,
  `Papers.«arxiv-2410.19125».trace_orthProj`,
  `Papers.«arxiv-2410.19125».subspaceTPP_nonneg`,
  `Papers.«arxiv-2410.19125».subspaceTPP_le_one`,
  `Papers.«arxiv-2410.19125».subspaceFDP_nonneg`,
  `Papers.«arxiv-2410.19125».subspaceFDP_le_one`,
  `Papers.«arxiv-2410.19125».subspaceFScore_nonneg`,
  `Papers.«arxiv-2410.19125».subspaceFScore_le_one`: random matrix noise bounds (`eqn:noise_bound`)
  and subspace F-score bounds (`eqn:fdr`).

## Source correspondence

* `paper_arxiv_R1.tex` (Sections 2.2, 3.1, 4, 5;
  `lemma:identifiability`, `eqn:noise_bound`, `eqn:fdr`).
* `supplement1_technical_details_v0_arxiv_R1.tex`
  (Appendices A.5, A.6; `lemma:identifiability-multiview`, `sec:comparison_ajive`).
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2410_19125

private theorem mul_toEuclideanLin_eq {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private theorem one_toEuclideanLin_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  ext i
  exact congrFun (Matrix.one_mulVec x.ofLp) i

private theorem sup_inf_orthogonal_eq_of_le {n : ℕ}
    {A B : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (h : A ≤ B) :
    A ⊔ (B ⊓ Aᗮ) = B := by
  simpa [inf_comm] using Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection h

private theorem inf_orthogonal_eq_of_sup_of_isOrtho {n : ℕ}
    {A B C : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hsup : C = A ⊔ B) (horth : A ⟂ B) :
    B = C ⊓ Aᗮ := by
  refine le_antisymm (le_inf (hsup ▸ le_sup_right) horth.symm) fun x ⟨hxC, hxAp⟩ ↦ ?_
  rw [hsup] at hxC
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hxC
  have ha0 : a = 0 := by
    have haAp : a ∈ Aᗮ := by
      have hsub : a = (a + b) - b := by abel
      rw [hsub]
      exact Aᗮ.sub_mem hxAp (horth.symm hb)
    exact Submodule.disjoint_def.mp (Submodule.isOrtho_orthogonal_right A).disjoint a ha haAp
  simpa [ha0] using hb

private theorem isTwoViewDecomp_symm {n : ℕ}
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (h : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂) :
    IsTwoViewDecomp C₂ C₁ J N₂ N₁ O₂ O₁ := by
  rw [isTwoViewDecomp_def] at h ⊢
  rcases h with ⟨hC₁, hC₂, hJ₁, hJ₂, hN₁O₁, hN₁O₂, hN₂O₁, hN₂O₂, hO₁O₂, hN₁₂, hAng⟩
  refine ⟨hC₂, hC₁, hJ₂, hJ₁, hN₂O₂, hN₂O₁, hN₁O₂, hN₁O₁, hO₁O₂.symm, ?_, ?_⟩
  · rw [inf_comm]; exact hN₁₂
  · rw [Submodule.maxPrincipalAngle_comm]; exact hAng

section TwoViewIdentifiability

variable {n : ℕ}

/-- The canonical non-orthogonal and orthogonal individual subspaces span `indivSubspace C₁ C₂`.
-/
theorem nonOrthIndiv_sup_orthIndiv_eq_indiv
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    nonOrthIndivSubspace C₁ C₂ ⊔ orthIndivSubspace C₁ C₂ = indivSubspace C₁ C₂ := by
  rw [nonOrthIndivSubspace_def, sup_comm]
  exact sup_inf_orthogonal_eq_of_le (by rw [orthIndivSubspace_def]; exact inf_le_left)

/-- The canonical joint and individual subspaces span `C₁`. -/
theorem jointSubspace_sup_indivSubspace
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    jointSubspace C₁ C₂ ⊔ indivSubspace C₁ C₂ = C₁ := by
  rw [indivSubspace_def]
  exact sup_inf_orthogonal_eq_of_le (by rw [jointSubspace_def]; exact inf_le_left)

/-- Existence of the canonical three-part two-view subspace decomposition for any pair of
subspaces `C₁, C₂` of `EuclideanSpace ℝ (Fin n)`. -/
theorem identifiability_existence (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    IsTwoViewDecomp C₁ C₂ (jointSubspace C₁ C₂)
      (nonOrthIndivSubspace C₁ C₂) (nonOrthIndivSubspace C₂ C₁)
      (orthIndivSubspace C₁ C₂) (orthIndivSubspace C₂ C₁) := by
  rw [isTwoViewDecomp_def]
  have hJsym : jointSubspace C₂ C₁ = jointSubspace C₁ C₂ := by
    rw [jointSubspace_def, jointSubspace_def, inf_comm]
  have hI₁ := nonOrthIndiv_sup_orthIndiv_eq_indiv C₁ C₂
  have hI₂ := nonOrthIndiv_sup_orthIndiv_eq_indiv C₂ C₁
  have hC₁ : C₁ = jointSubspace C₁ C₂ ⊔
      (nonOrthIndivSubspace C₁ C₂ ⊔ orthIndivSubspace C₁ C₂) := by
    rw [hI₁, jointSubspace_sup_indivSubspace]
  have hC₂ : C₂ = jointSubspace C₁ C₂ ⊔
      (nonOrthIndivSubspace C₂ C₁ ⊔ orthIndivSubspace C₂ C₁) := by
    rw [hI₂, ← hJsym, jointSubspace_sup_indivSubspace]
  have hJ₁ : jointSubspace C₁ C₂ ⟂
      (nonOrthIndivSubspace C₁ C₂ ⊔ orthIndivSubspace C₁ C₂) := by
    rw [hI₁, indivSubspace_def]
    exact (Submodule.isOrtho_orthogonal_right _).mono_right inf_le_right
  have hJ₂ : jointSubspace C₁ C₂ ⟂
      (nonOrthIndivSubspace C₂ C₁ ⊔ orthIndivSubspace C₂ C₁) := by
    rw [hI₂, indivSubspace_def, hJsym]
    exact (Submodule.isOrtho_orthogonal_right _).mono_right inf_le_right
  have hN₁O₁ : nonOrthIndivSubspace C₁ C₂ ⟂ orthIndivSubspace C₁ C₂ := by
    rw [nonOrthIndivSubspace_def]
    exact (Submodule.isOrtho_orthogonal_left _).mono_left inf_le_right
  have hN₂O₂ : nonOrthIndivSubspace C₂ C₁ ⟂ orthIndivSubspace C₂ C₁ := by
    rw [nonOrthIndivSubspace_def]
    exact (Submodule.isOrtho_orthogonal_left _).mono_left inf_le_right
  have hN₁O₂ : nonOrthIndivSubspace C₁ C₂ ⟂ orthIndivSubspace C₂ C₁ := by
    rw [nonOrthIndivSubspace_def, orthIndivSubspace_def C₂ C₁]
    exact (Submodule.isOrtho_orthogonal_right (indivSubspace C₁ C₂)).mono
      inf_le_left inf_le_right
  have hN₂O₁ : nonOrthIndivSubspace C₂ C₁ ⟂ orthIndivSubspace C₁ C₂ := by
    rw [nonOrthIndivSubspace_def, orthIndivSubspace_def C₁ C₂]
    exact (Submodule.isOrtho_orthogonal_right (indivSubspace C₂ C₁)).mono
      inf_le_left inf_le_right
  have hO₁O₂ : orthIndivSubspace C₁ C₂ ⟂ orthIndivSubspace C₂ C₁ := by
    rw [orthIndivSubspace_def, orthIndivSubspace_def]
    exact (Submodule.isOrtho_orthogonal_right (indivSubspace C₁ C₂)).mono
      inf_le_left inf_le_right
  have hN₁₂ : nonOrthIndivSubspace C₁ C₂ ⊓ nonOrthIndivSubspace C₂ C₁ = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx₁, hx₂⟩
    rw [nonOrthIndivSubspace_def, indivSubspace_def, jointSubspace_def] at hx₁ hx₂
    have hxJ : x ∈ jointSubspace C₁ C₂ := by
      rw [jointSubspace_def]; exact ⟨hx₁.1.1, hx₂.1.1⟩
    have hxJp : x ∈ (jointSubspace C₁ C₂)ᗮ := by
      rw [jointSubspace_def]; exact hx₁.1.2
    exact Submodule.disjoint_def.mp
      (Submodule.isOrtho_orthogonal_right (jointSubspace C₁ C₂)).disjoint x hxJ hxJp
  have hdisj (A B : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
      (hAB : nonOrthIndivSubspace A B ⟂ orthIndivSubspace B A)
      (hIB : nonOrthIndivSubspace B A ⊔ orthIndivSubspace B A = indivSubspace B A) :
      Disjoint (nonOrthIndivSubspace A B) (nonOrthIndivSubspace B A)ᗮ := by
    rw [Submodule.disjoint_def]
    intro x hxNA hxNBp
    have hxIA : x ∈ indivSubspace A B := by
      rw [nonOrthIndivSubspace_def] at hxNA; exact hxNA.1
    have hxIBp : x ∈ (indivSubspace B A)ᗮ := by
      rw [← hIB, ← Submodule.inf_orthogonal]
      exact ⟨hxNBp, hAB hxNA⟩
    have hxOA : x ∈ orthIndivSubspace A B := by
      rw [orthIndivSubspace_def]; exact ⟨hxIA, hxIBp⟩
    have hxOAp : x ∈ (orthIndivSubspace A B)ᗮ := by
      rw [nonOrthIndivSubspace_def] at hxNA; exact hxNA.2
    exact Submodule.disjoint_def.mp
      (Submodule.isOrtho_orthogonal_right (orthIndivSubspace A B)).disjoint x hxOA hxOAp
  have hgap : (nonOrthIndivSubspace C₁ C₂).projectionGap (nonOrthIndivSubspace C₂ C₁) < 1 := by
    rw [Submodule.projectionGap_eq_max, max_lt_iff]
    exact ⟨(Submodule.directedProjectionGap_lt_one_iff _ _).mpr (hdisj C₁ C₂ hN₁O₂ hI₂),
      (Submodule.directedProjectionGap_lt_one_iff _ _).mpr (hdisj C₂ C₁ hN₂O₁ hI₁)⟩
  have hAng : (nonOrthIndivSubspace C₁ C₂).maxPrincipalAngle (nonOrthIndivSubspace C₂ C₁) <
      Real.pi / 2 :=
    (Submodule.maxPrincipalAngle_lt_pi_div_two_iff _ _).mpr hgap
  exact ⟨hC₁, hC₂, hJ₁, hJ₂, hN₁O₁, hN₁O₂, hN₂O₁, hN₂O₂, hO₁O₂, hN₁₂, hAng⟩

/-- Uniqueness of the three-part two-view subspace decomposition: any five-tuple satisfying
`IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂` must coincide with the canonical subspaces. -/
theorem identifiability_uniqueness
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (h : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂) :
    J = jointSubspace C₁ C₂ ∧
      N₁ = nonOrthIndivSubspace C₁ C₂ ∧
      N₂ = nonOrthIndivSubspace C₂ C₁ ∧
      O₁ = orthIndivSubspace C₁ C₂ ∧
      O₂ = orthIndivSubspace C₂ C₁ := by
  rw [isTwoViewDecomp_def] at h
  rcases h with ⟨hC₁, hC₂, hJ₁, hJ₂, hN₁O₁, hN₁O₂, hN₂O₁, hN₂O₂, hO₁O₂, hN₁₂, hAng⟩
  have hJ : J = jointSubspace C₁ C₂ := by
    rw [jointSubspace_def]
    refine le_antisymm (le_inf (hC₁ ▸ le_sup_left) (hC₂ ▸ le_sup_left)) ?_
    intro x ⟨hx₁, hx₂⟩
    rw [hC₁] at hx₁
    rw [hC₂] at hx₂
    obtain ⟨j₁, hj₁, i₁, hi₁, rfl⟩ := Submodule.mem_sup.mp hx₁
    obtain ⟨j₂, hj₂, i₂, hi₂, hij⟩ := Submodule.mem_sup.mp hx₂
    have hj_eq : j₁ = j₂ := by
      have hdiffJ : j₁ - j₂ ∈ J := J.sub_mem hj₁ hj₂
      have hdiffJp : j₁ - j₂ ∈ Jᗮ := by
        have heq : j₁ - j₂ = i₂ - i₁ := by
          rw [sub_eq_sub_iff_add_eq_add]
          simpa [add_comm] using hij.symm
        rw [heq]
        exact Jᗮ.sub_mem (hJ₂.symm hi₂) (hJ₁.symm hi₁)
      exact sub_eq_zero.mp
        (Submodule.disjoint_def.mp (Submodule.isOrtho_orthogonal_right J).disjoint _ hdiffJ hdiffJp)
    have hi_eq : i₁ = i₂ := by simpa [hj_eq] using hij.symm
    obtain ⟨n₁, hn₁, o₁, ho₁, rfl⟩ := Submodule.mem_sup.mp hi₁
    obtain ⟨n₂, hn₂, o₂, ho₂, hno⟩ := Submodule.mem_sup.mp (hi_eq ▸ hi₂)
    have hno' : n₁ + o₁ = n₂ + o₂ := hno.symm
    have ho₁0 : o₁ = 0 := by
      have h1 : ⟪n₁ + o₁, o₁⟫_ℝ = ⟪n₂ + o₂, o₁⟫_ℝ := congrArg (fun z ↦ ⟪z, o₁⟫_ℝ) hno'
      rw [inner_add_left, inner_add_left,
        Submodule.isOrtho_iff_inner_eq.mp hN₁O₁ n₁ hn₁ o₁ ho₁,
        Submodule.isOrtho_iff_inner_eq.mp hN₂O₁ n₂ hn₂ o₁ ho₁,
        Submodule.isOrtho_iff_inner_eq.mp hO₁O₂.symm o₂ ho₂ o₁ ho₁,
        zero_add, zero_add] at h1
      exact inner_self_eq_zero.mp h1
    have ho₂0 : o₂ = 0 := by
      have h1 : ⟪n₁ + o₁, o₂⟫_ℝ = ⟪n₂ + o₂, o₂⟫_ℝ := congrArg (fun z ↦ ⟪z, o₂⟫_ℝ) hno'
      rw [inner_add_left, inner_add_left,
        Submodule.isOrtho_iff_inner_eq.mp hN₁O₂ n₁ hn₁ o₂ ho₂,
        Submodule.isOrtho_iff_inner_eq.mp hN₂O₂ n₂ hn₂ o₂ ho₂,
        Submodule.isOrtho_iff_inner_eq.mp hO₁O₂ o₁ ho₁ o₂ ho₂,
        zero_add, zero_add] at h1
      exact inner_self_eq_zero.mp h1.symm
    have hn₁0 : n₁ = 0 := by
      have hn_eq : n₁ = n₂ := by simpa [ho₁0, ho₂0] using hno'
      have hmem : n₁ ∈ N₁ ⊓ N₂ := ⟨hn₁, hn_eq ▸ hn₂⟩
      rwa [hN₁₂, Submodule.mem_bot] at hmem
    simpa [hn₁0, ho₁0] using hj₁
  have hI₁ : N₁ ⊔ O₁ = indivSubspace C₁ C₂ := by
    rw [indivSubspace_def, ← hJ]
    exact inf_orthogonal_eq_of_sup_of_isOrtho hC₁ hJ₁
  have hI₂ : N₂ ⊔ O₂ = indivSubspace C₂ C₁ := by
    have hJsym : jointSubspace C₂ C₁ = jointSubspace C₁ C₂ := by
      rw [jointSubspace_def, jointSubspace_def, inf_comm]
    rw [indivSubspace_def, hJsym, ← hJ]
    exact inf_orthogonal_eq_of_sup_of_isOrtho hC₂ hJ₂
  have hgap : N₁.projectionGap N₂ < 1 :=
    (Submodule.maxPrincipalAngle_lt_pi_div_two_iff N₁ N₂).mp hAng
  have hdisj₁ : Disjoint N₁ N₂ᗮ := (Submodule.directedProjectionGap_lt_one_iff N₁ N₂).mp
    (lt_of_le_of_lt (Submodule.directedProjectionGap_le_projectionGap N₁ N₂) hgap)
  have hdisj₂ : Disjoint N₂ N₁ᗮ := (Submodule.directedProjectionGap_lt_one_iff N₂ N₁).mp
    (lt_of_le_of_lt (Submodule.directedProjectionGap_le_projectionGap N₂ N₁)
      (Submodule.projectionGap_comm N₁ N₂ ▸ hgap))
  have hO_aux (Na Oa Nb Ob Ia Ib : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
      (hIa : Na ⊔ Oa = Ia) (hIb : Nb ⊔ Ob = Ib)
      (hNbOa : Nb ⟂ Oa) (hOaOb : Oa ⟂ Ob) (hdisj : Disjoint Na Nbᗮ) :
      Oa = Ia ⊓ Ibᗮ := by
    rw [← hIa, ← hIb]
    refine le_antisymm (le_inf le_sup_right ?_) ?_
    · rw [← Submodule.inf_orthogonal]
      exact le_inf hNbOa.symm hOaOb
    · intro x ⟨hxIa, hxIbp⟩
      obtain ⟨na, hna, oa, hoa, rfl⟩ := Submodule.mem_sup.mp hxIa
      have hna_mem : na ∈ Na ⊓ Nbᗮ := by
        refine ⟨hna, ?_⟩
        rw [← Submodule.inf_orthogonal] at hxIbp
        have hoa_mem : oa ∈ Nbᗮ := hNbOa.symm hoa
        have hsub : na = (na + oa) - oa := by abel
        rw [hsub]
        exact Nbᗮ.sub_mem hxIbp.1 hoa_mem
      have hna0 : na = 0 := Submodule.disjoint_def.mp hdisj na hna_mem.1 hna_mem.2
      simpa [hna0] using hoa
  have hO₁ : O₁ = orthIndivSubspace C₁ C₂ := by
    rw [orthIndivSubspace_def]
    exact hO_aux N₁ O₁ N₂ O₂ (indivSubspace C₁ C₂) (indivSubspace C₂ C₁)
      hI₁ hI₂ hN₂O₁ hO₁O₂ hdisj₁
  have hO₂ : O₂ = orthIndivSubspace C₂ C₁ := by
    rw [orthIndivSubspace_def]
    exact hO_aux N₂ O₂ N₁ O₁ (indivSubspace C₂ C₁) (indivSubspace C₁ C₂)
      hI₂ hI₁ hN₁O₂ hO₁O₂.symm hdisj₂
  have hN₁ : N₁ = nonOrthIndivSubspace C₁ C₂ := by
    rw [nonOrthIndivSubspace_def, ← hI₁, ← hO₁]
    exact inf_orthogonal_eq_of_sup_of_isOrtho (sup_comm N₁ O₁) hN₁O₁.symm
  have hN₂ : N₂ = nonOrthIndivSubspace C₂ C₁ := by
    rw [nonOrthIndivSubspace_def, ← hI₂, ← hO₂]
    exact inf_orthogonal_eq_of_sup_of_isOrtho (sup_comm N₂ O₂) hN₂O₂.symm
  exact ⟨hJ, hN₁, hN₂, hO₁, hO₂⟩

/-- Existence and uniqueness of the three-part two-view subspace decomposition. -/
theorem identifiability_existsUnique (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃! tup : Submodule ℝ (EuclideanSpace ℝ (Fin n)) ×
        Submodule ℝ (EuclideanSpace ℝ (Fin n)) ×
        Submodule ℝ (EuclideanSpace ℝ (Fin n)) ×
        Submodule ℝ (EuclideanSpace ℝ (Fin n)) ×
        Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      IsTwoViewDecomp C₁ C₂ tup.1 tup.2.1 tup.2.2.1 tup.2.2.2.1 tup.2.2.2.2 := by
  refine ⟨⟨jointSubspace C₁ C₂, nonOrthIndivSubspace C₁ C₂, nonOrthIndivSubspace C₂ C₁,
      orthIndivSubspace C₁ C₂, orthIndivSubspace C₂ C₁⟩,
    identifiability_existence C₁ C₂, ?_⟩
  rintro ⟨J, N₁, N₂, O₁, O₂⟩ h
  rcases identifiability_uniqueness h with ⟨rfl, rfl, rfl, rfl, rfl⟩
  rfl

end TwoViewIdentifiability

section NoiselessPPD

variable {n : ℕ}

/-- Orthogonal projection onto each view decomposes as `P_{C_k} = P_J + (P_{N_k} + P_{O_k})`. -/
theorem orthProj_eq_joint_add_indiv
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (h : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂) :
    orthProj C₁ = orthProj J + (orthProj N₁ + orthProj O₁) ∧
      orthProj C₂ = orthProj J + (orthProj N₂ + orthProj O₂) := by
  rw [isTwoViewDecomp_def] at h
  rcases h with ⟨hC₁, hC₂, hJ₁, hJ₂, hN₁O₁, _, _, hN₂O₂, _, _, _⟩
  refine ⟨?_, ?_⟩
  · rw [hC₁, orthProj_sup_of_isOrtho hJ₁, orthProj_sup_of_isOrtho hN₁O₁]
  · rw [hC₂, orthProj_sup_of_isOrtho hJ₂, orthProj_sup_of_isOrtho hN₂O₂]

/-- Noiseless decomposition of the product of projections `P_{C_1} P_{C_2} = P_J + P_{N_1} P_{N_2}`.
-/
theorem prodProj_noiseless_decomp
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (h : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂) :
    prodProj (orthProj C₁) (orthProj C₂) =
      orthProj J + prodProj (orthProj N₁) (orthProj N₂) := by
  obtain ⟨hP₁, hP₂⟩ := orthProj_eq_joint_add_indiv h
  rw [isTwoViewDecomp_def] at h
  rcases h with ⟨_, _, hJ₁, hJ₂, _, hN₁O₂, hN₂O₁, _, hO₁O₂, _, _⟩
  have hJN₂ : orthProj J * orthProj N₂ = 0 :=
    (orthProj_mul_eq_zero_iff J N₂).mpr (hJ₂.mono_right le_sup_left)
  have hJO₂ : orthProj J * orthProj O₂ = 0 :=
    (orthProj_mul_eq_zero_iff J O₂).mpr (hJ₂.mono_right le_sup_right)
  have hN₁J : orthProj N₁ * orthProj J = 0 :=
    (orthProj_mul_eq_zero_iff N₁ J).mpr (hJ₁.symm.mono_left le_sup_left)
  have hO₁J : orthProj O₁ * orthProj J = 0 :=
    (orthProj_mul_eq_zero_iff O₁ J).mpr (hJ₁.symm.mono_left le_sup_right)
  have hN₁O₂' : orthProj N₁ * orthProj O₂ = 0 := (orthProj_mul_eq_zero_iff N₁ O₂).mpr hN₁O₂
  have hO₁N₂ : orthProj O₁ * orthProj N₂ = 0 := (orthProj_mul_eq_zero_iff O₁ N₂).mpr hN₂O₁.symm
  have hO₁O₂' : orthProj O₁ * orthProj O₂ = 0 := (orthProj_mul_eq_zero_iff O₁ O₂).mpr hO₁O₂
  rw [prodProj_def, prodProj_def, hP₁, hP₂, add_mul, mul_add, mul_add, mul_add, mul_add,
    add_mul, add_mul, add_mul]
  rw [orthProj_mul_self, hJN₂, hJO₂, hN₁J, hO₁J, hN₁O₂', hO₁N₂, hO₁O₂']
  abel

/-- Noiseless decomposition of the symmetrized product of projections. -/
theorem symmProdProj_noiseless_decomp
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (h : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂) :
    symmProdProj (orthProj C₁) (orthProj C₂) =
      orthProj J + symmProdProj (orthProj N₁) (orthProj N₂) := by
  have h₁ : orthProj C₁ * orthProj C₂ = orthProj J + orthProj N₁ * orthProj N₂ := by
    simpa only [prodProj_def] using prodProj_noiseless_decomp h
  have h₂ : orthProj C₂ * orthProj C₁ = orthProj J + orthProj N₂ * orthProj N₁ := by
    simpa only [prodProj_def] using prodProj_noiseless_decomp (isTwoViewDecomp_symm h)
  rw [symmProdProj_def, symmProdProj_def, h₁, h₂]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- The product of projections onto the non-orthogonal individual subspaces has spectral norm
strictly less than `1`. -/
theorem spectralNorm_orthProj_nonOrthIndiv_lt_one
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (h : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂) :
    Matrix.spectralNorm (orthProj N₁ * orthProj N₂) < 1 := by
  set M₀ := orthProj N₁ * orthProj N₂
  have hle : Matrix.spectralNorm M₀ ≤ 1 := by
    refine le_trans (Matrix.spectralNorm_mul_le _ _) ?_
    have h₁ := spectralNorm_orthProj_le_one N₁
    have h₂ := spectralNorm_orthProj_le_one N₂
    nlinarith [Matrix.spectralNorm_nonneg (orthProj N₁),
      Matrix.spectralNorm_nonneg (orthProj N₂)]
  by_contra hnot
  have hge : 1 ≤ Matrix.spectralNorm M₀ := not_lt.mp hnot
  have heq : Matrix.spectralNorm M₀ = 1 := le_antisymm hle hge
  have hσ₀ : M₀.singularValue 0 = 1 := by
    rw [Matrix.singularValue_zero_eq_spectralNorm, heq]
  have hrank_pos : 0 < M₀.rank := by
    rw [← Matrix.singularValue_pos_iff, hσ₀]
    exact zero_lt_one
  have hdim_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
    lt_of_lt_of_le hrank_pos
      (by rw [Matrix.rank_eq_finrank_range_toEuclideanLin]; exact Submodule.finrank_le _)
  let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨0, hdim_pos⟩
  let v := M₀.toEuclideanLin.rightSingularBasis i₀
  have hv_norm : ‖v‖ = 1 := M₀.toEuclideanLin.rightSingularBasis.orthonormal.1 i₀
  have hMv_norm : ‖M₀.toEuclideanLin v‖ = 1 := by
    rw [M₀.toEuclideanLin.norm_apply_rightSingularBasis i₀, ← Matrix.singularValue_def]
    exact hσ₀
  have hMv_eq : M₀.toEuclideanLin v = N₁.starProjection (N₂.starProjection v) := by
    rw [mul_toEuclideanLin_eq, toEuclideanLin_orthProj, toEuclideanLin_orthProj]
    rfl
  have hN₂v_le : ‖N₂.starProjection v‖ ≤ 1 :=
    (N₂.norm_starProjection_apply_le v).trans_eq hv_norm
  have hN₁N₂_le : ‖N₁.starProjection (N₂.starProjection v)‖ ≤ ‖N₂.starProjection v‖ :=
    N₁.norm_starProjection_apply_le (N₂.starProjection v)
  have hN₂v_norm : ‖N₂.starProjection v‖ = 1 :=
    le_antisymm hN₂v_le (by rw [← hMv_norm, hMv_eq]; exact hN₁N₂_le)
  have hmem_of_norm : ∀ (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      ‖S.starProjection v‖ = 1 → v ∈ S := fun S hS ↦ by
    have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection v S
    rw [hv_norm, hS] at hpyth
    have h0 : Sᗮ.starProjection v = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hv_eq : v = S.starProjection v := by
      have := S.starProjection_add_starProjection_orthogonal v
      rw [h0, add_zero] at this
      exact this.symm
    rw [hv_eq]
    exact S.starProjection_apply_mem v
  have hN₂_mem : v ∈ N₂ := hmem_of_norm N₂ hN₂v_norm
  have hN₁_mem : v ∈ N₁ := hmem_of_norm N₁ (by
    rw [← hMv_norm, hMv_eq, Submodule.starProjection_eq_self_iff.mpr hN₂_mem])
  rw [isTwoViewDecomp_def] at h
  have hv_bot : v ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) := by
    rw [← h.2.2.2.2.2.2.2.2.2.1]; exact ⟨hN₁_mem, hN₂_mem⟩
  rw [Submodule.mem_bot] at hv_bot
  rw [hv_bot, norm_zero] at hv_norm
  exact zero_ne_one hv_norm

private theorem orthProj_nonOrthIndiv_mul_joint {n : ℕ}
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (h : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂) :
    (orthProj N₁ * orthProj N₂) * orthProj J = 0 ∧
      orthProj J * (orthProj N₁ * orthProj N₂) = 0 := by
  rw [isTwoViewDecomp_def] at h
  have hN₂J : orthProj N₂ * orthProj J = 0 :=
    (orthProj_mul_eq_zero_iff N₂ J).mpr (h.2.2.2.1.symm.mono_left le_sup_left)
  have hJN₁ : orthProj J * orthProj N₁ = 0 :=
    (orthProj_mul_eq_zero_iff J N₁).mpr (h.2.2.1.mono_right le_sup_left)
  exact ⟨by rw [Matrix.mul_assoc, hN₂J, Matrix.mul_zero],
    by rw [← Matrix.mul_assoc, hJN₁, Matrix.zero_mul]⟩

/-- Complete singular value description of the noiseless product
`prodProj (orthProj C₁) (orthProj C₂)` under `IsTwoViewDecomp`: `dim J` singular values equal
to `1`, `rank (orthProj N₁ * orthProj N₂)` singular values equal to those of
`orthProj N₁ * orthProj N₂` (strictly below `1`), and the remaining singular values equal to `0`. -/
theorem noiseless_prodProj_singularValues
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (h : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂) :
    (∀ i < Module.finrank ℝ J,
        (prodProj (orthProj C₁) (orthProj C₂)).singularValue i = 1) ∧
      (∀ i, Module.finrank ℝ J ≤ i → i < n →
        (prodProj (orthProj C₁) (orthProj C₂)).singularValue i =
          (orthProj N₁ * orthProj N₂).singularValue (i - Module.finrank ℝ J)) ∧
      (∀ i, Module.finrank ℝ J + (orthProj N₁ * orthProj N₂).rank ≤ i →
        (prodProj (orthProj C₁) (orthProj C₂)).singularValue i = 0) ∧
      (prodProj (orthProj C₁) (orthProj C₂)).rank =
        Module.finrank ℝ J + (orthProj N₁ * orthProj N₂).rank := by
  let M := prodProj (orthProj C₁) (orthProj C₂)
  let M₀ := orthProj N₁ * orthProj N₂
  let rJ := Module.finrank ℝ J
  let rN := M₀.rank
  have hM_eq : M = orthProj J + M₀ := by
    dsimp only [M, M₀]
    rw [← prodProj_def (orthProj N₁) (orthProj N₂)]
    exact prodProj_noiseless_decomp h
  have hM₀_J := orthProj_nonOrthIndiv_mul_joint h
  have hN₁_le : N₁ ≤ Jᗮ :=
    ((isTwoViewDecomp_def C₁ C₂ J N₁ N₂ O₁ O₂).mp h).2.2.1.symm.mono_left le_sup_left
  have hN₂_le : N₂ ≤ Jᗮ :=
    ((isTwoViewDecomp_def C₁ C₂ J N₁ N₂ O₁ O₂).mp h).2.2.2.1.symm.mono_left le_sup_left
  have hM₀_mem : ∀ x : EuclideanSpace ℝ (Fin n), M₀.toEuclideanLin x ∈ Jᗮ := fun x ↦ by
    rw [mul_toEuclideanLin_eq, toEuclideanLin_orthProj]
    exact hN₁_le (N₁.starProjection_apply_mem _)
  have hM₀t_mem : ∀ x : EuclideanSpace ℝ (Fin n), M₀ᵀ.toEuclideanLin x ∈ Jᗮ := fun x ↦ by
    have hM₀t : M₀ᵀ = orthProj N₂ * orthProj N₁ := by
      simp [M₀, Matrix.transpose_mul, orthProj_transpose]
    rw [hM₀t, mul_toEuclideanLin_eq, toEuclideanLin_orthProj]
    exact hN₂_le (N₂.starProjection_apply_mem _)
  let A₀ : Jᗮ →ₗ[ℝ] Jᗮ :=
    { toFun := fun x ↦ ⟨M₀.toEuclideanLin (x : EuclideanSpace ℝ (Fin n)), hM₀_mem x⟩
      map_add' := fun x y ↦ by ext i; simp [map_add]
      map_smul' := fun c x ↦ by ext i; simp [map_smul] }
  have hA₀_adj : ∀ x : Jᗮ, LinearMap.adjoint A₀ x =
      ⟨M₀ᵀ.toEuclideanLin (x : EuclideanSpace ℝ (Fin n)), hM₀t_mem x⟩ := fun x ↦ by
    refine ext_inner_left ℝ fun y ↦ ?_
    rw [LinearMap.adjoint_inner_right]
    have hconj : M₀ᵀ = M₀ᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
    change ⟪M₀.toEuclideanLin (y : EuclideanSpace ℝ (Fin n)),
        (x : EuclideanSpace ℝ (Fin n))⟫_ℝ =
      ⟪(y : EuclideanSpace ℝ (Fin n)),
        M₀ᵀ.toEuclideanLin (x : EuclideanSpace ℝ (Fin n))⟫_ℝ
    rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hA₀_sing : A₀.singularValues = M₀.toEuclideanLin.singularValues := by
    have hrange_sub : Jᗮ.subtypeL.range = Jᗮ := by ext x; simp
    have hstar : Jᗮ.subtypeL.range.starProjection = Jᗮ.starProjection := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have hAux : ∀ {K₁ K₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
          [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection],
          K₁ = K₂ →
            (K₁.starProjection x : EuclideanSpace ℝ (Fin n)) = K₂.starProjection x := by
        intro K₁ K₂ _ _ heq; subst heq; rfl
      exact hAux hrange_sub
    have hcomp_proj :
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M₀) ∘L Jᗮ.starProjection =
          Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M₀ := by
      ext x
      simp only [ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply,
        ← ContinuousLinearMap.coe_coe, ← toEuclideanLin_orthProj, orthProj_orthogonal,
        map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply]
      rw [← mul_toEuclideanLin_eq, hM₀_J.1]
      simp
    have h1 := ContinuousLinearMap.singularValues_comp_starProjection_range
      (X := Jᗮ.subtypeL) (T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M₀)
      Jᗮ.subtypeₗᵢ.isometry
    rw [hstar, hcomp_proj] at h1
    have h2 :
        (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M₀ ∘L Jᗮ.subtypeL :
            Jᗮ →L[ℝ] EuclideanSpace ℝ (Fin n)) :
          Jᗮ →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) =
          Jᗮ.subtypeₗᵢ.toLinearMap ∘ₗ A₀ := by
      ext x; rfl
    rw [h2, LinearMap.singularValues_linearIsometry_comp] at h1
    exact h1.symm
  have hdim_sum : rJ + Module.finrank ℝ Jᗮ = n := by
    simpa [rJ, finrank_euclideanSpace_fin] using
      Submodule.finrank_add_finrank_orthogonal (K := J)
  let bJ := stdOrthonormalBasis ℝ J
  let bP := A₀.rightSingularBasis
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
    if hi : (i : ℕ) < rJ then
      (bJ ⟨i, hi⟩ : EuclideanSpace ℝ (Fin n))
    else
      (bP ⟨(i : ℕ) - rJ, by omega⟩ : EuclideanSpace ℝ (Fin n))
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [v]
    rcases lt_or_ge (i : ℕ) rJ with hi | hi <;> rcases lt_or_ge (j : ℕ) rJ with hj | hj
    · rw [dite_eq_left hi, dite_eq_left hj]
      have := orthonormal_iff_ite.mp bJ.orthonormal ⟨i, hi⟩ ⟨j, hj⟩
      simpa [Fin.ext_iff] using this
    · rw [dite_eq_left hi, dite_eq_right (not_lt.mpr hj)]
      have hne : i ≠ j := fun h ↦ by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      exact Submodule.isOrtho_iff_inner_eq.mp (Submodule.isOrtho_orthogonal_right J) _
        (bJ ⟨i, hi⟩).2 _ (bP _).2
    · rw [dite_eq_right (not_lt.mpr hi), dite_eq_left hj]
      have hne : i ≠ j := fun h ↦ by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      exact Submodule.isOrtho_iff_inner_eq.mp (Submodule.isOrtho_orthogonal_left J) _
        (bP _).2 _ (bJ ⟨j, hj⟩).2
    · rw [dite_eq_right (not_lt.mpr hi), dite_eq_right (not_lt.mpr hj)]
      have := orthonormal_iff_ite.mp bP.orthonormal
        ⟨(i : ℕ) - rJ, by omega⟩ ⟨(j : ℕ) - rJ, by omega⟩
      have hiff : (⟨(i : ℕ) - rJ, by omega⟩ : Fin (Module.finrank ℝ Jᗮ)) =
          ⟨(j : ℕ) - rJ, by omega⟩ ↔ i = j := by
        simp only [Fin.ext_iff]; omega
      simpa [hiff] using this
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro x _
    rw [← J.starProjection_add_starProjection_orthogonal x]
    refine Submodule.add_mem _ ?_ ?_
    · have hmem : (⟨J.starProjection x, J.starProjection_apply_mem x⟩ : J) ∈
          (⊤ : Submodule ℝ J) := Submodule.mem_top
      rw [← bJ.toBasis.span_eq] at hmem
      have hmap := Submodule.apply_mem_span_image_of_mem_span J.subtype hmem
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨y, ⟨j, rfl⟩, rfl⟩
      refine ⟨⟨(j : ℕ), by omega⟩, ?_⟩
      dsimp only [v]
      rw [dite_eq_left j.2]
      rfl
    · have hmem : (⟨Jᗮ.starProjection x, Jᗮ.starProjection_apply_mem x⟩ : Jᗮ) ∈
          (⊤ : Submodule ℝ Jᗮ) := Submodule.mem_top
      rw [← bP.toBasis.span_eq] at hmem
      have hmap := Submodule.apply_mem_span_image_of_mem_span Jᗮ.subtype hmem
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨y, ⟨k, rfl⟩, rfl⟩
      refine ⟨⟨rJ + (k : ℕ), by omega⟩, ?_⟩
      dsimp only [v]
      have hge : ¬rJ + (k : ℕ) < rJ := by omega
      rw [dite_eq_right hge]
      congr 1; ext; simp
  let e := OrthonormalBasis.mk hv_ortho hv_span
  let μ : Fin n → ℝ := fun i ↦
    if (i : ℕ) < rJ then 1 else M₀.singularValue ((i : ℕ) - rJ) ^ 2
  have hμ_anti : Antitone μ := by
    intro i j hij
    dsimp only [μ]
    rcases lt_or_ge (i : ℕ) rJ with hi | hi <;> rcases lt_or_ge (j : ℕ) rJ with hj | hj
    · rw [ite_eq_left hi, ite_eq_left hj]
    · rw [ite_eq_left hi, ite_eq_right (not_lt.mpr hj)]
      have hle1 : M₀.singularValue ((j : ℕ) - rJ) ≤ 1 := by
        calc M₀.singularValue ((j : ℕ) - rJ)
            ≤ M₀.singularValue 0 := M₀.singularValue_antitone (Nat.zero_le _)
          _ = Matrix.spectralNorm M₀ := Matrix.singularValue_zero_eq_spectralNorm M₀
          _ ≤ 1 := (spectralNorm_orthProj_nonOrthIndiv_lt_one h).le
      have hnn := M₀.singularValue_nonneg ((j : ℕ) - rJ)
      nlinarith
    · have h1 : (i : ℕ) ≤ (j : ℕ) := hij
      omega
    · rw [ite_eq_right (not_lt.mpr hi), ite_eq_right (not_lt.mpr hj)]
      have hsub : (i : ℕ) - rJ ≤ (j : ℕ) - rJ := Nat.sub_le_sub_right hij rJ
      have hle := M₀.singularValue_antitone hsub
      have hnn := M₀.singularValue_nonneg ((j : ℕ) - rJ)
      have hnn' := M₀.singularValue_nonneg ((i : ℕ) - rJ)
      nlinarith
  have hMtM : Mᵀ * M = orthProj J + M₀ᵀ * M₀ := by
    have hJt : (orthProj J)ᵀ = orthProj J := orthProj_transpose J
    have hJM₀ : orthProj J * M₀ = 0 := hM₀_J.2
    have hM₀tJ : M₀ᵀ * orthProj J = 0 := by
      have := congrArg Matrix.transpose hJM₀
      simpa [Matrix.transpose_mul, hJt] using this
    calc Mᵀ * M
        = (orthProj J + M₀)ᵀ * (orthProj J + M₀) := by rw [hM_eq]
      _ = (orthProj J + M₀ᵀ) * (orthProj J + M₀) := by rw [Matrix.transpose_add, hJt]
      _ = orthProj J * orthProj J + orthProj J * M₀ + (M₀ᵀ * orthProj J + M₀ᵀ * M₀) := by
            rw [add_mul, mul_add, mul_add, add_assoc]
      _ = orthProj J + M₀ᵀ * M₀ := by
            rw [orthProj_mul_self, hJM₀, hM₀tJ, add_zero, zero_add]
  have he_eig : ∀ i : Fin n,
      (LinearMap.adjoint M.toEuclideanLin ∘ₗ M.toEuclideanLin) (e i) = μ i • e i := by
    intro i
    have hadj : LinearMap.adjoint M.toEuclideanLin ∘ₗ M.toEuclideanLin =
        (Mᵀ * M).toEuclideanLin := by
      ext x k
      have hconj : Mᵀ = Mᴴ := by ext a b; simp [Matrix.conjTranspose_apply]
      rw [LinearMap.comp_apply, mul_toEuclideanLin_eq, hconj,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rw [hadj, hMtM, map_add, LinearMap.add_apply, OrthonormalBasis.coe_mk]
    dsimp only [v, μ]
    split_ifs with hi
    · have hJmem : (bJ ⟨i, hi⟩ : EuclideanSpace ℝ (Fin n)) ∈ J := (bJ ⟨i, hi⟩).2
      have hP : (orthProj J).toEuclideanLin (bJ ⟨i, hi⟩ : EuclideanSpace ℝ (Fin n)) =
          (bJ ⟨i, hi⟩ : EuclideanSpace ℝ (Fin n)) := by
        rw [toEuclideanLin_orthProj, ContinuousLinearMap.coe_coe,
          Submodule.starProjection_eq_self_iff.mpr hJmem]
      have hM₀0 : (M₀ᵀ * M₀).toEuclideanLin (bJ ⟨i, hi⟩ : EuclideanSpace ℝ (Fin n)) = 0 := by
        rw [mul_toEuclideanLin_eq]
        have h0 : M₀.toEuclideanLin (bJ ⟨i, hi⟩ : EuclideanSpace ℝ (Fin n)) = 0 := by
          have := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.toEuclideanLin (bJ ⟨i, hi⟩ : _))
            hM₀_J.1
          rw [mul_toEuclideanLin_eq, hP, map_zero, LinearMap.zero_apply] at this
          exact this
        rw [h0, map_zero]
      rw [hP, hM₀0, add_zero, one_smul]
    · have hPmem : (bP ⟨(i : ℕ) - rJ, by omega⟩ : EuclideanSpace ℝ (Fin n)) ∈ Jᗮ :=
        (bP ⟨(i : ℕ) - rJ, by omega⟩).2
      have hP0 : (orthProj J).toEuclideanLin
          (bP ⟨(i : ℕ) - rJ, by omega⟩ : EuclideanSpace ℝ (Fin n)) = 0 := by
        rw [toEuclideanLin_orthProj, ContinuousLinearMap.coe_coe,
          (Submodule.starProjection_apply_eq_zero_iff J).mpr hPmem]
      have hGram := A₀.adjoint_comp_self_rightSingularBasis ⟨(i : ℕ) - rJ, by omega⟩
      have hGramE : (M₀ᵀ * M₀).toEuclideanLin
          (bP ⟨(i : ℕ) - rJ, by omega⟩ : EuclideanSpace ℝ (Fin n)) =
          (M₀.singularValue ((i : ℕ) - rJ) ^ 2) •
            (bP ⟨(i : ℕ) - rJ, by omega⟩ : EuclideanSpace ℝ (Fin n)) := by
        have hLHS : ((LinearMap.adjoint A₀ ∘ₗ A₀) (bP ⟨(i : ℕ) - rJ, by omega⟩) :
            EuclideanSpace ℝ (Fin n)) =
            (M₀ᵀ * M₀).toEuclideanLin
              (bP ⟨(i : ℕ) - rJ, by omega⟩ : EuclideanSpace ℝ (Fin n)) := by
          rw [LinearMap.comp_apply, hA₀_adj, mul_toEuclideanLin_eq]
          rfl
        have hRHS : ((A₀.singularValues ((i : ℕ) - rJ) ^ 2 •
            bP ⟨(i : ℕ) - rJ, by omega⟩ : Jᗮ) : EuclideanSpace ℝ (Fin n)) =
            (M₀.singularValue ((i : ℕ) - rJ) ^ 2) •
              (bP ⟨(i : ℕ) - rJ, by omega⟩ : EuclideanSpace ℝ (Fin n)) := by
          rw [SetLike.val_smul, hA₀_sing, ← Matrix.singularValue_def]
        have hGram' : (LinearMap.adjoint A₀ ∘ₗ A₀) (bP ⟨(i : ℕ) - rJ, by omega⟩) =
            A₀.singularValues ((i : ℕ) - rJ) ^ 2 • bP ⟨(i : ℕ) - rJ, by omega⟩ := hGram
        rw [← hLHS, ← hRHS, hGram']
      rw [hP0, zero_add, hGramE]
  have hsq : ∀ i : Fin n, M.singularValue i ^ 2 = μ i := fun i ↦ by
    rw [Matrix.singularValue_def]
    exact M.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti he_eig i
  have hpart1 : ∀ i < rJ, M.singularValue i = 1 := fun i hi ↦ by
    have hin : i < n := lt_of_lt_of_le hi (by omega)
    have h1 := hsq ⟨i, hin⟩
    dsimp only [μ] at h1
    rw [ite_eq_left hi] at h1
    nlinarith [M.singularValue_nonneg i]
  have hpart2 : ∀ i, rJ ≤ i → i < n → M.singularValue i = M₀.singularValue (i - rJ) :=
    fun i hi hin ↦ by
      have h1 := hsq ⟨i, hin⟩
      dsimp only [μ] at h1
      rw [ite_eq_right (not_lt.mpr hi)] at h1
      have hnn1 := M.singularValue_nonneg i
      have hnn2 := M₀.singularValue_nonneg (i - rJ)
      nlinarith
  have hpart3 : ∀ i, rJ + rN ≤ i → M.singularValue i = 0 := fun i hi ↦ by
    rcases lt_or_ge i n with hin | hin
    · rw [hpart2 i (by omega) hin]
      exact Matrix.singularValue_eq_zero_of_rank_le (by omega)
    · rw [Matrix.singularValue_def]
      exact M.toEuclideanLin.singularValues_of_finrank_le
        (by rw [finrank_euclideanSpace_fin]; exact hin)
  have hrank : M.rank = rJ + rN := by
    have hrN_le : rN ≤ Module.finrank ℝ Jᗮ := by
      rw [show rN = Module.finrank ℝ (LinearMap.range M₀.toEuclideanLin) from
        Matrix.rank_eq_finrank_range_toEuclideanLin M₀]
      exact Submodule.finrank_mono (by rintro _ ⟨x, rfl⟩; exact hM₀_mem x)
    have hsum_le : rJ + rN ≤ n := by omega
    have hle_rank : rJ + rN ≤ M.rank := by
      rcases Nat.eq_zero_or_pos (rJ + rN) with h0 | hpos
      · omega
      · have hprev : 0 < M.singularValue (rJ + rN - 1) := by
          rcases lt_or_ge (rJ + rN - 1) rJ with hlt | hge
          · rw [hpart1 _ hlt]; exact zero_lt_one
          · rw [hpart2 _ hge (by omega)]
            exact Matrix.singularValue_pos_of_lt_rank (by omega)
        have hlt := (Matrix.singularValue_pos_iff M (rJ + rN - 1)).mp hprev
        omega
    have hrank_le : M.rank ≤ rJ + rN := by
      rw [← not_lt]
      intro hlt
      have hpos := Matrix.singularValue_pos_of_lt_rank hlt
      have hzero := hpart3 (rJ + rN) le_rfl
      linarith
    exact le_antisymm hrank_le hle_rank
  exact ⟨hpart1, hpart2, hpart3, hrank⟩

/-- Exact noiseless recovery of the joint subspace from any top-`dim J` left singular basis of
`prodProj (orthProj C₁) (orthProj C₂)`. -/
theorem noiseless_joint_recovery
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (h : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂)
    {U : Matrix (Fin n) (Fin (Module.finrank ℝ J)) ℝ}
    (hU : Matrix.IsTopLeftSingularBasis (prodProj (orthProj C₁) (orthProj C₂))
      (Module.finrank ℝ J) U) :
    LinearMap.range U.toEuclideanLin = J := by
  let M := prodProj (orthProj C₁) (orthProj C₂)
  let M₀ := orthProj N₁ * orthProj N₂
  let rJ := Module.finrank ℝ J
  have hfin : Module.finrank ℝ (LinearMap.range U.toEuclideanLin) = rJ := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hU.1.rank_eq_card, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos rJ with hr0 | hrpos
  · have hU0 : LinearMap.range U.toEuclideanLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (hfin.trans hr0)
    have hJ0 : J = ⊥ := Submodule.finrank_eq_zero.mp hr0
    exact hU0.trans hJ0.symm
  · have hM_eq : M = orthProj J + M₀ := by
      dsimp only [M, M₀]
      rw [← prodProj_def (orthProj N₁) (orthProj N₂)]
      exact prodProj_noiseless_decomp h
    have hsing := (noiseless_prodProj_singularValues h).1 (rJ - 1) (by omega)
    have hlow : ∀ x ∈ LinearMap.range U.toEuclideanLin, ‖x‖ ≤ ‖Mᵀ.toEuclideanLin x‖ := by
      intro x hx
      have hle := hU.2.2.1 x hx
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Nat.ne_of_gt hrpos)), hsing, one_mul] at hle
      exact hle
    have hJ₁ : J ⟂ N₁ ⊔ O₁ :=
      ((isTwoViewDecomp_def C₁ C₂ J N₁ N₂ O₁ O₂).mp h).2.2.1
    have hN₂_le : N₂ ≤ Jᗮ :=
      ((isTwoViewDecomp_def C₁ C₂ J N₁ N₂ O₁ O₂).mp h).2.2.2.1.symm.mono_left le_sup_left
    have hnorm_lt := spectralNorm_orthProj_nonOrthIndiv_lt_one h
    have hle_J : LinearMap.range U.toEuclideanLin ≤ J := by
      intro x hx
      have hx_norm := hlow x hx
      have hdecomp := (J.starProjection_add_starProjection_orthogonal x).symm
      set xJ : EuclideanSpace ℝ (Fin n) := J.starProjection x
      set xP : EuclideanSpace ℝ (Fin n) := Jᗮ.starProjection x
      have hxJ_mem : xJ ∈ J := J.starProjection_apply_mem x
      have hxP_mem : xP ∈ Jᗮ := Jᗮ.starProjection_apply_mem x
      have hMt : Mᵀ = orthProj J + M₀ᵀ := by
        rw [hM_eq, Matrix.transpose_add, orthProj_transpose]
      have hM₀t : M₀ᵀ = orthProj N₂ * orthProj N₁ := by
        simp [M₀, Matrix.transpose_mul, orthProj_transpose]
      have hMtx : Mᵀ.toEuclideanLin x = xJ + M₀ᵀ.toEuclideanLin xP := by
        have hJxP : (orthProj J).toEuclideanLin xP = 0 := by
          rw [toEuclideanLin_orthProj, ContinuousLinearMap.coe_coe,
            (Submodule.starProjection_apply_eq_zero_iff J).mpr hxP_mem]
        have hJxJ : (orthProj J).toEuclideanLin xJ = xJ := by
          rw [toEuclideanLin_orthProj, ContinuousLinearMap.coe_coe,
            Submodule.starProjection_eq_self_iff.mpr hxJ_mem]
        have hM₀txJ : M₀ᵀ.toEuclideanLin xJ = 0 := by
          rw [hM₀t, mul_toEuclideanLin_eq, toEuclideanLin_orthProj, toEuclideanLin_orthProj,
            ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
            (Submodule.starProjection_apply_eq_zero_iff N₁).mpr
              (hJ₁.mono_right le_sup_left hxJ_mem), map_zero]
        conv_lhs => rw [hMt, map_add, LinearMap.add_apply, hdecomp, map_add, map_add]
        rw [hJxJ, hJxP, add_zero, hM₀txJ, zero_add]
      have hM₀txP_mem : M₀ᵀ.toEuclideanLin xP ∈ Jᗮ := by
        rw [hM₀t, mul_toEuclideanLin_eq, toEuclideanLin_orthProj]
        exact hN₂_le (N₂.starProjection_apply_mem _)
      have hpyth_x : ‖x‖ ^ 2 = ‖xJ‖ ^ 2 + ‖xP‖ ^ 2 :=
        Submodule.norm_sq_eq_add_norm_sq_starProjection x J
      have hpyth_Mt : ‖Mᵀ.toEuclideanLin x‖ ^ 2 = ‖xJ‖ ^ 2 + ‖M₀ᵀ.toEuclideanLin xP‖ ^ 2 := by
        rw [hMtx, sq, sq, sq]
        exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
          (Submodule.isOrtho_iff_inner_eq.mp (Submodule.isOrtho_orthogonal_right J) _
            hxJ_mem _ hM₀txP_mem)
      have hbound : ‖M₀ᵀ.toEuclideanLin xP‖ ≤ Matrix.spectralNorm M₀ * ‖xP‖ := by
        simpa [Matrix.spectralNorm_transpose] using
          Matrix.norm_toEuclideanLin_le_spectralNorm M₀ᵀ xP
      have hxP0 : xP = 0 := by
        by_contra hne
        have hxP_pos : 0 < ‖xP‖ := norm_pos_iff.mpr hne
        have hlt1 : ‖M₀ᵀ.toEuclideanLin xP‖ < ‖xP‖ := by
          calc ‖M₀ᵀ.toEuclideanLin xP‖
              ≤ Matrix.spectralNorm M₀ * ‖xP‖ := hbound
            _ < 1 * ‖xP‖ := mul_lt_mul_of_pos_right hnorm_lt hxP_pos
            _ = ‖xP‖ := one_mul _
        have hlt_sq : ‖M₀ᵀ.toEuclideanLin xP‖ ^ 2 < ‖xP‖ ^ 2 := by
          nlinarith [norm_nonneg (M₀ᵀ.toEuclideanLin xP)]
        have hsq_le : ‖x‖ ^ 2 ≤ ‖Mᵀ.toEuclideanLin x‖ ^ 2 := by
          nlinarith [norm_nonneg x]
        linarith
      rw [hdecomp, hxP0, add_zero]
      exact hxJ_mem
    exact Submodule.eq_of_le_of_finrank_eq hle_J hfin

/-- Exact noiseless recovery of the joint subspace from any top-`dim J` right singular basis
(equivalently, top-`dim J` left singular basis of `(prodProj (orthProj C₁) (orthProj C₂))ᵀ`). -/
theorem noiseless_joint_recovery_right
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (h : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂)
    {V : Matrix (Fin n) (Fin (Module.finrank ℝ J)) ℝ}
    (hV : Matrix.IsTopLeftSingularBasis (prodProj (orthProj C₁) (orthProj C₂))ᵀ
      (Module.finrank ℝ J) V) :
    LinearMap.range V.toEuclideanLin = J := by
  have ht : (prodProj (orthProj C₁) (orthProj C₂))ᵀ = prodProj (orthProj C₂) (orthProj C₁) := by
    rw [prodProj_def, prodProj_def, Matrix.transpose_mul, orthProj_transpose, orthProj_transpose]
  rw [ht] at hV
  exact noiseless_joint_recovery (isTwoViewDecomp_symm h) hV

/-- Residual projection identity `P_{C_k} (I - P_J) = P_{N_k ⊔ O_k}` in the noiseless setting. -/
theorem orthProj_mul_one_sub_joint
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (h : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂) :
    orthProj C₁ * (1 - orthProj J) = orthProj (N₁ ⊔ O₁) ∧
      orthProj C₂ * (1 - orthProj J) = orthProj (N₂ ⊔ O₂) := by
  obtain ⟨hP₁, hP₂⟩ := orthProj_eq_joint_add_indiv h
  rw [isTwoViewDecomp_def] at h
  rcases h with ⟨_, _, hJ₁, hJ₂, hN₁O₁, _, _, hN₂O₂, _, _, _⟩
  refine ⟨?_, ?_⟩
  · have hI₁J : orthProj (N₁ ⊔ O₁) * orthProj J = 0 :=
      (orthProj_mul_eq_zero_iff (N₁ ⊔ O₁) J).mpr hJ₁.symm
    rw [hP₁, ← orthProj_sup_of_isOrtho hN₁O₁, add_mul, mul_sub, mul_sub, mul_one, mul_one,
      orthProj_mul_self, sub_self, zero_add, hI₁J, sub_zero]
  · have hI₂J : orthProj (N₂ ⊔ O₂) * orthProj J = 0 :=
      (orthProj_mul_eq_zero_iff (N₂ ⊔ O₂) J).mpr hJ₂.symm
    rw [hP₂, ← orthProj_sup_of_isOrtho hN₂O₂, add_mul, mul_sub, mul_sub, mul_one, mul_one,
      orthProj_mul_self, sub_self, zero_add, hI₂J, sub_zero]

/-- Exact noiseless recovery of the first view's individual subspace `N₁ ⊔ O₁` from any top-rank
left singular basis of `orthProj C₁ * (1 - orthProj J)`. -/
theorem noiseless_indiv_recovery
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (h : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂)
    {U : Matrix (Fin n) (Fin (Module.finrank ℝ ↥(N₁ ⊔ O₁))) ℝ}
    (hU : Matrix.IsTopLeftSingularBasis (orthProj C₁ * (1 - orthProj J))
      (Module.finrank ℝ ↥(N₁ ⊔ O₁)) U) :
    LinearMap.range U.toEuclideanLin = N₁ ⊔ O₁ := by
  have heq := (orthProj_mul_one_sub_joint h).1
  rw [heq] at hU
  have hrank : (orthProj (N₁ ⊔ O₁)).rank = Module.finrank ℝ ↥(N₁ ⊔ O₁) :=
    rank_orthProj (N₁ ⊔ O₁)
  obtain ⟨hUorth, hUproj⟩ := (Matrix.isTopLeftSingularBasis_iff_of_rank_eq hrank U).mp hU
  have hle : N₁ ⊔ O₁ ≤ LinearMap.range U.toEuclideanLin := by
    intro x hx
    have hx1 : (orthProj (N₁ ⊔ O₁)).toEuclideanLin x = x := by
      rw [toEuclideanLin_orthProj, ContinuousLinearMap.coe_coe,
        Submodule.starProjection_eq_self_iff.mpr hx]
    have hx2 : (U * Uᵀ).toEuclideanLin x = x := by
      calc (U * Uᵀ).toEuclideanLin x
          = (U * Uᵀ).toEuclideanLin ((orthProj (N₁ ⊔ O₁)).toEuclideanLin x) := by rw [hx1]
        _ = (U * Uᵀ * orthProj (N₁ ⊔ O₁)).toEuclideanLin x := (mul_toEuclideanLin_eq _ _ x).symm
        _ = (orthProj (N₁ ⊔ O₁)).toEuclideanLin x := by rw [hUproj]
        _ = x := hx1
    rw [← hx2, mul_toEuclideanLin_eq]
    exact ⟨Uᵀ.toEuclideanLin x, rfl⟩
  have hfin : Module.finrank ℝ (LinearMap.range U.toEuclideanLin) =
      Module.finrank ℝ ↥(N₁ ⊔ O₁) := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hUorth.rank_eq_card, Fintype.card_fin]
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin.symm).symm

/-- Exact noiseless recovery of the second view's individual subspace `N₂ ⊔ O₂` from any top-rank
left singular basis of `orthProj C₂ * (1 - orthProj J)`. -/
theorem noiseless_indiv_recovery_right
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (h : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂)
    {U : Matrix (Fin n) (Fin (Module.finrank ℝ ↥(N₂ ⊔ O₂))) ℝ}
    (hU : Matrix.IsTopLeftSingularBasis (orthProj C₂ * (1 - orthProj J))
      (Module.finrank ℝ ↥(N₂ ⊔ O₂)) U) :
    LinearMap.range U.toEuclideanLin = N₂ ⊔ O₂ :=
  noiseless_indiv_recovery (isTwoViewDecomp_symm h) hU

/-- Dimension relation `dim C_k - dim J = dim (N_k ⊔ O_k)` linking the individual rank to
`rank(X_k) - r_J`. -/
theorem finrank_view_sub_joint
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (h : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂) :
    Module.finrank ℝ C₁ - Module.finrank ℝ J = Module.finrank ℝ ↥(N₁ ⊔ O₁) ∧
      Module.finrank ℝ C₂ - Module.finrank ℝ J = Module.finrank ℝ ↥(N₂ ⊔ O₂) := by
  rw [isTwoViewDecomp_def] at h
  rcases h with ⟨hC₁, hC₂, hJ₁, hJ₂, _⟩
  have hadd₁ : Module.finrank ℝ C₁ = Module.finrank ℝ J + Module.finrank ℝ ↥(N₁ ⊔ O₁) := by
    have hdisj : Disjoint J (N₁ ⊔ O₁) := hJ₁.disjoint
    have := Submodule.finrank_sup_add_finrank_inf_eq J (N₁ ⊔ O₁)
    rwa [← hC₁, hdisj.eq_bot, _root_.finrank_bot, add_zero] at this
  have hadd₂ : Module.finrank ℝ C₂ = Module.finrank ℝ J + Module.finrank ℝ ↥(N₂ ⊔ O₂) := by
    have hdisj : Disjoint J (N₂ ⊔ O₂) := hJ₂.disjoint
    have := Submodule.finrank_sup_add_finrank_inf_eq J (N₂ ⊔ O₂)
    rwa [← hC₂, hdisj.eq_bot, _root_.finrank_bot, add_zero] at this
  exact ⟨by omega, by omega⟩

end NoiselessPPD

section MultiViewIdentifiability

variable {n : ℕ}

/-- Existence of the multi-view identifiability decomposition for `K ≥ 1` views. -/
theorem multiview_identifiability_existence {K : ℕ} [NeZero K]
    (C : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    IsMultiViewDecomp C (⨅ k, C k) (fun k ↦ C k ⊓ (⨅ j, C j)ᗮ) := by
  rw [isMultiViewDecomp_def]
  refine ⟨fun k ↦ (sup_inf_orthogonal_eq_of_le (iInf_le C k)).symm,
    fun k ↦ (Submodule.isOrtho_orthogonal_right _).mono_right inf_le_right, ?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_iInf] at hx
  have hxJ : x ∈ ⨅ k, C k := (Submodule.mem_iInf C).mpr fun k ↦ (hx k).1
  have hxJp : x ∈ (⨅ k, C k)ᗮ := (hx 0).2
  exact Submodule.disjoint_def.mp
    (Submodule.isOrtho_orthogonal_right (⨅ k, C k)).disjoint x hxJ hxJp

/-- Uniqueness of the multi-view identifiability decomposition for `K` views. -/
theorem multiview_identifiability_uniqueness {K : ℕ}
    {C : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {J : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {I : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (h : IsMultiViewDecomp C J I) :
    J = (⨅ k, C k) ∧ ∀ k, I k = C k ⊓ Jᗮ := by
  rw [isMultiViewDecomp_def] at h
  rcases h with ⟨hsup, horth, hinf⟩
  have hI : ∀ k, I k = C k ⊓ Jᗮ := fun k ↦
    inf_orthogonal_eq_of_sup_of_isOrtho (hsup k) (horth k)
  have hJ : J = ⨅ k, C k := by
    refine le_antisymm (le_iInf fun k ↦ (hsup k) ▸ le_sup_left) fun x hx ↦ ?_
    rw [Submodule.mem_iInf] at hx
    have hx_perp : Jᗮ.starProjection x ∈ ⨅ k, I k := by
      rw [Submodule.mem_iInf]
      intro k
      rw [hI k]
      refine ⟨?_, Jᗮ.starProjection_apply_mem x⟩
      have hsub : (Jᗮ.starProjection x : EuclideanSpace ℝ (Fin n)) = x - J.starProjection x := by
        rw [eq_sub_iff_add_eq, add_comm, J.starProjection_add_starProjection_orthogonal x]
      rw [hsub]
      exact (C k).sub_mem (hx k) ((hsup k ▸ le_sup_left) (J.starProjection_apply_mem x))
    rw [hinf, Submodule.mem_bot] at hx_perp
    have hx_eq : x = J.starProjection x := by
      have := J.starProjection_add_starProjection_orthogonal x
      rw [hx_perp, add_zero] at this
      exact this.symm
    rw [hx_eq]
    exact J.starProjection_apply_mem x
  exact ⟨hJ, hI⟩

end MultiViewIdentifiability

section AJIVEComparison

variable {n : ℕ}

/-- Algebraic relation `2 S_sum^2 - S_sum = S` connecting AJIVE's averaged projection matrix to
the symmetrized product of projections for idempotent matrices `P₁, P₂`. -/
theorem two_mul_sumAvgProj_sq_sub_eq_symmProdProj
    {P₁ P₂ : Matrix (Fin n) (Fin n) ℝ} (hP₁ : P₁ * P₁ = P₁) (hP₂ : P₂ * P₂ = P₂) :
    (2 : ℝ) • (sumAvgProj P₁ P₂ ^ 2) - sumAvgProj P₁ P₂ = symmProdProj P₁ P₂ := by
  rw [sumAvgProj_def, symmProdProj_def, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_add, add_mul, add_mul, hP₁, hP₂]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- Three-part decomposition of AJIVE's averaged projection matrix `sumAvgProj`. -/
theorem sumAvgProj_threePart_decomp
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (h : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂) :
    sumAvgProj (orthProj C₁) (orthProj C₂) =
      orthProj J + (1 / 2 : ℝ) • orthProj O₁ + (1 / 2 : ℝ) • orthProj O₂ +
        (1 / 2 : ℝ) • (orthProj N₁ + orthProj N₂) := by
  obtain ⟨hP₁, hP₂⟩ := orthProj_eq_joint_add_indiv h
  rw [sumAvgProj_def, hP₁, hP₂]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- Action on the orthogonal individual subspaces: `sumAvgProj` has eigenvalue `1 / 2` on `O₁`
and `O₂`, whereas `symmProdProj` annihilates both `O₁` and `O₂`. -/
theorem sumAvgProj_mul_orthIndiv
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (h : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂) :
    sumAvgProj (orthProj C₁) (orthProj C₂) * orthProj O₁ = (1 / 2 : ℝ) • orthProj O₁ ∧
      sumAvgProj (orthProj C₁) (orthProj C₂) * orthProj O₂ = (1 / 2 : ℝ) • orthProj O₂ ∧
      symmProdProj (orthProj C₁) (orthProj C₂) * orthProj O₁ = 0 ∧
      symmProdProj (orthProj C₁) (orthProj C₂) * orthProj O₂ = 0 := by
  have hdec := sumAvgProj_threePart_decomp h
  rw [isTwoViewDecomp_def] at h
  rcases h with ⟨_, _, hJ₁, hJ₂, hN₁O₁, hN₁O₂, hN₂O₁, hN₂O₂, hO₁O₂, _, _⟩
  have hJO₁ : orthProj J * orthProj O₁ = 0 :=
    (orthProj_mul_eq_zero_iff J O₁).mpr (hJ₁.mono_right le_sup_right)
  have hJO₂ : orthProj J * orthProj O₂ = 0 :=
    (orthProj_mul_eq_zero_iff J O₂).mpr (hJ₂.mono_right le_sup_right)
  have hN₁O₁' : orthProj N₁ * orthProj O₁ = 0 := (orthProj_mul_eq_zero_iff N₁ O₁).mpr hN₁O₁
  have hN₂O₁' : orthProj N₂ * orthProj O₁ = 0 := (orthProj_mul_eq_zero_iff N₂ O₁).mpr hN₂O₁
  have hN₁O₂' : orthProj N₁ * orthProj O₂ = 0 := (orthProj_mul_eq_zero_iff N₁ O₂).mpr hN₁O₂
  have hN₂O₂' : orthProj N₂ * orthProj O₂ = 0 := (orthProj_mul_eq_zero_iff N₂ O₂).mpr hN₂O₂
  have hO₂O₁' : orthProj O₂ * orthProj O₁ = 0 := (orthProj_mul_eq_zero_iff O₂ O₁).mpr hO₁O₂.symm
  have hO₁O₂' : orthProj O₁ * orthProj O₂ = 0 := (orthProj_mul_eq_zero_iff O₁ O₂).mpr hO₁O₂
  have hSsum₁ :
      sumAvgProj (orthProj C₁) (orthProj C₂) * orthProj O₁ = (1 / 2 : ℝ) • orthProj O₁ := by
    rw [hdec, add_mul, add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      add_mul, hJO₁, hO₂O₁', hN₁O₁', hN₂O₁', orthProj_mul_self]
    simp
  have hSsum₂ :
      sumAvgProj (orthProj C₁) (orthProj C₂) * orthProj O₂ = (1 / 2 : ℝ) • orthProj O₂ := by
    rw [hdec, add_mul, add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      add_mul, hJO₂, hO₁O₂', hN₁O₂', hN₂O₂', orthProj_mul_self]
    simp
  have hrel := two_mul_sumAvgProj_sq_sub_eq_symmProdProj
    (orthProj_mul_self C₁) (orthProj_mul_self C₂)
  have hS₁ : symmProdProj (orthProj C₁) (orthProj C₂) * orthProj O₁ = 0 := by
    rw [← hrel, sub_mul, Matrix.smul_mul, sq, Matrix.mul_assoc, hSsum₁,
      Matrix.mul_smul, hSsum₁, smul_smul, smul_smul]
    norm_num
  have hS₂ : symmProdProj (orthProj C₁) (orthProj C₂) * orthProj O₂ = 0 := by
    rw [← hrel, sub_mul, Matrix.smul_mul, sq, Matrix.mul_assoc, hSsum₂,
      Matrix.mul_smul, hSsum₂, smul_smul, smul_smul]
    norm_num
  exact ⟨hSsum₁, hSsum₂, hS₁, hS₂⟩

/-- Eigengap comparison for AJIVE's `sumAvgProj`: on `J`, `sumAvgProj` acts as the identity;
on `(J ⊔ O₁ ⊔ O₂)ᗮ`, its Rayleigh quotient is at most `(1 + τ_max) / 2` where
`τ_max = spectralNorm (orthProj N₁ * orthProj N₂)`, so the separating eigengap is
`(1 - τ_max) / 2`, half that of the product of projections. -/
theorem sumAvgProj_eigengap_half
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (h : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂) :
    (∀ x ∈ J, (sumAvgProj (orthProj C₁) (orthProj C₂)).toEuclideanLin x = x) ∧
      (∀ x ∈ (J ⊔ O₁ ⊔ O₂)ᗮ,
        ⟪x, (sumAvgProj (orthProj C₁) (orthProj C₂)).toEuclideanLin x⟫_ℝ ≤
          ((1 + Matrix.spectralNorm (orthProj N₁ * orthProj N₂)) / 2) * ‖x‖ ^ 2) ∧
      1 - (1 + Matrix.spectralNorm (orthProj N₁ * orthProj N₂)) / 2 =
        (1 - Matrix.spectralNorm (orthProj N₁ * orthProj N₂)) / 2 := by
  have hdec := sumAvgProj_threePart_decomp h
  rw [isTwoViewDecomp_def] at h
  rcases h with ⟨_, _, hJ₁, hJ₂, _, _, _, _, _, _, _⟩
  refine ⟨?_, ?_, by ring⟩
  · intro x hx
    rw [hdec, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.add_apply, map_smul, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, map_add, LinearMap.add_apply,
      toEuclideanLin_orthProj, toEuclideanLin_orthProj, toEuclideanLin_orthProj,
      toEuclideanLin_orthProj, toEuclideanLin_orthProj, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
    have hxJ : J.starProjection x = x := Submodule.starProjection_eq_self_iff.mpr hx
    have hxO₁ : O₁.starProjection x = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff O₁).mpr (hJ₁.mono_right le_sup_right hx)
    have hxO₂ : O₂.starProjection x = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff O₂).mpr (hJ₂.mono_right le_sup_right hx)
    have hxN₁ : N₁.starProjection x = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff N₁).mpr (hJ₁.mono_right le_sup_left hx)
    have hxN₂ : N₂.starProjection x = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff N₂).mpr (hJ₂.mono_right le_sup_left hx)
    simp [hxJ, hxO₁, hxO₂, hxN₁, hxN₂]
  · intro x hx
    have hx_orth : x ∈ Jᗮ ∧ x ∈ O₁ᗮ ∧ x ∈ O₂ᗮ := by
      have hx' : x ∈ (J ⊔ O₁)ᗮ ⊓ O₂ᗮ := by rwa [Submodule.inf_orthogonal]
      have hx'' : x ∈ Jᗮ ⊓ O₁ᗮ := by
        have h1 := hx'.1
        rwa [Submodule.inf_orthogonal]
      exact ⟨hx''.1, hx''.2, hx'.2⟩
    have hxJ : J.starProjection x = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff J).mpr hx_orth.1
    have hxO₁ : O₁.starProjection x = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff O₁).mpr hx_orth.2.1
    have hxO₂ : O₂.starProjection x = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff O₂).mpr hx_orth.2.2
    set u : EuclideanSpace ℝ (Fin n) := N₁.starProjection x
    set w : EuclideanSpace ℝ (Fin n) := N₂.starProjection x
    have hSx : (sumAvgProj (orthProj C₁) (orthProj C₂)).toEuclideanLin x =
        (1 / 2 : ℝ) • (u + w) := by
      rw [hdec, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        LinearMap.add_apply, map_smul, map_smul, map_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, map_add, LinearMap.add_apply,
        toEuclideanLin_orthProj, toEuclideanLin_orthProj, toEuclideanLin_orthProj,
        toEuclideanLin_orthProj, toEuclideanLin_orthProj]
      simp [hxJ, hxO₁, hxO₂, u, w]
    have hxu : ⟪x, u⟫_ℝ = ‖u‖ ^ 2 := by
      have hsub : ⟪u, x - u⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (N₁.starProjection_apply_mem x)
          (Submodule.sub_starProjection_mem_orthogonal x)
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at hsub
      linarith
    have hxw : ⟪x, w⟫_ℝ = ‖w‖ ^ 2 := by
      have hsub : ⟪w, x - w⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (N₂.starProjection_apply_mem x)
          (Submodule.sub_starProjection_mem_orthogonal x)
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at hsub
      linarith
    have hxuw : ⟪x, u + w⟫_ℝ = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
      rw [inner_add_right, hxu, hxw]
    set τ := Matrix.spectralNorm (orthProj N₁ * orthProj N₂)
    have hτ_nn : 0 ≤ τ := Matrix.spectralNorm_nonneg _
    have huw_inner : ⟪u, w⟫_ℝ ≤ τ * (‖u‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
      have hu_eq : N₁.starProjection u = u :=
        Submodule.starProjection_eq_self_iff.mpr (N₁.starProjection_apply_mem x)
      have hw_eq : N₂.starProjection w = w :=
        Submodule.starProjection_eq_self_iff.mpr (N₂.starProjection_apply_mem x)
      have hin : ⟪u, w⟫_ℝ = ⟪u, (orthProj N₁ * orthProj N₂).toEuclideanLin w⟫_ℝ := by
        rw [mul_toEuclideanLin_eq, toEuclideanLin_orthProj, toEuclideanLin_orthProj]
        change ⟪u, w⟫_ℝ = ⟪u, N₁.starProjection (N₂.starProjection w)⟫_ℝ
        rw [hw_eq]
        simpa [hu_eq] using N₁.starProjection_isSymmetric u w
      have hcs : ⟪u, (orthProj N₁ * orthProj N₂).toEuclideanLin w⟫_ℝ ≤
          ‖u‖ * ‖(orthProj N₁ * orthProj N₂).toEuclideanLin w‖ :=
        real_inner_le_norm _ _
      have hnorm : ‖(orthProj N₁ * orthProj N₂).toEuclideanLin w‖ ≤ τ * ‖w‖ :=
        Matrix.norm_toEuclideanLin_le_spectralNorm _ w
      have ham : ‖u‖ * (τ * ‖w‖) ≤ τ * (‖u‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
        have hsq : 0 ≤ τ * (‖u‖ - ‖w‖) ^ 2 := mul_nonneg hτ_nn (sq_nonneg _)
        linarith
      calc ⟪u, w⟫_ℝ
          = ⟪u, (orthProj N₁ * orthProj N₂).toEuclideanLin w⟫_ℝ := hin
        _ ≤ ‖u‖ * ‖(orthProj N₁ * orthProj N₂).toEuclideanLin w‖ := hcs
        _ ≤ ‖u‖ * (τ * ‖w‖) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg u)
        _ ≤ τ * (‖u‖ ^ 2 + ‖w‖ ^ 2) / 2 := ham
    have huw_sq : ‖u + w‖ ^ 2 ≤ (1 + τ) * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
      rw [norm_add_sq_real]
      linarith
    have hsum_le : ‖u‖ ^ 2 + ‖w‖ ^ 2 ≤ (1 + τ) * ‖x‖ ^ 2 := by
      have hcs2 : (‖u‖ ^ 2 + ‖w‖ ^ 2) ^ 2 ≤ ‖x‖ ^ 2 * ‖u + w‖ ^ 2 := by
        rw [← hxuw]
        have habs := abs_real_inner_le_norm x (u + w)
        nlinarith [abs_nonneg ⟪x, u + w⟫_ℝ, sq_abs ⟪x, u + w⟫_ℝ,
          mul_nonneg (norm_nonneg x) (norm_nonneg (u + w))]
      rcases eq_or_lt_of_le (add_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖w‖)) with h0 | hpos
      · rw [← h0]; exact mul_nonneg (by linarith) (sq_nonneg _)
      · have hmul : (‖u‖ ^ 2 + ‖w‖ ^ 2) ^ 2 ≤
            ((1 + τ) * ‖x‖ ^ 2) * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
          calc (‖u‖ ^ 2 + ‖w‖ ^ 2) ^ 2
              ≤ ‖x‖ ^ 2 * ‖u + w‖ ^ 2 := hcs2
            _ ≤ ‖x‖ ^ 2 * ((1 + τ) * (‖u‖ ^ 2 + ‖w‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left huw_sq (sq_nonneg _)
            _ = ((1 + τ) * ‖x‖ ^ 2) * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by ring
        nlinarith
    rw [hSx, inner_smul_right, hxuw]
    linarith

end AJIVEComparison

section MetricsAndRMT

/-- Lower edge `λ_-` of the product Marchenko–Pastur bulk is nonnegative for `q₁, q₂ ∈ [0, 1]`. -/
theorem productMpLowerEdge_nonneg {q₁ q₂ : ℝ}
    (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1) (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ productMpLowerEdge q₁ q₂ := by
  rw [productMpLowerEdge_def]
  have h1 : 0 ≤ q₁ * (1 - q₂) := mul_nonneg hq₁.1 (sub_nonneg.mpr hq₂.2)
  have h2 : 0 ≤ q₂ * (1 - q₁) := mul_nonneg hq₂.1 (sub_nonneg.mpr hq₁.2)
  have hsqrt : Real.sqrt (q₁ * q₂ * (1 - q₁) * (1 - q₂)) =
      Real.sqrt (q₁ * (1 - q₂)) * Real.sqrt (q₂ * (1 - q₁)) := by
    rw [show q₁ * q₂ * (1 - q₁) * (1 - q₂) = (q₁ * (1 - q₂)) * (q₂ * (1 - q₁)) by ring]
    exact Real.sqrt_mul h1 _
  have hsq : (Real.sqrt (q₁ * (1 - q₂)) - Real.sqrt (q₂ * (1 - q₁))) ^ 2 =
      q₁ + q₂ - 2 * q₁ * q₂ - 2 * Real.sqrt (q₁ * q₂ * (1 - q₁) * (1 - q₂)) := by
    rw [sub_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, hsqrt]
    ring
  rw [← hsq]
  exact sq_nonneg _

/-- Lower edge `λ_-` does not exceed upper edge `λ_+` for `q₁, q₂ ∈ [0, 1]`. -/
theorem productMpLowerEdge_le_upperEdge {q₁ q₂ : ℝ}
    (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1) (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1) :
    productMpLowerEdge q₁ q₂ ≤ productMpUpperEdge q₁ q₂ := by
  rw [productMpLowerEdge_def, productMpUpperEdge_def]
  have h1 : 0 ≤ q₁ * (1 - q₂) := mul_nonneg hq₁.1 (sub_nonneg.mpr hq₂.2)
  have hsqrt : Real.sqrt (q₁ * q₂ * (1 - q₁) * (1 - q₂)) =
      Real.sqrt (q₁ * (1 - q₂)) * Real.sqrt (q₂ * (1 - q₁)) := by
    rw [show q₁ * q₂ * (1 - q₁) * (1 - q₂) = (q₁ * (1 - q₂)) * (q₂ * (1 - q₁)) by ring]
    exact Real.sqrt_mul h1 _
  rw [hsqrt]
  linarith [mul_nonneg (Real.sqrt_nonneg (q₁ * (1 - q₂))) (Real.sqrt_nonneg (q₂ * (1 - q₁)))]

/-- Upper edge `λ_+` is at most `1` for `q₁, q₂ ∈ [0, 1]`. -/
theorem productMpUpperEdge_le_one {q₁ q₂ : ℝ}
    (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1) (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1) :
    productMpUpperEdge q₁ q₂ ≤ 1 := by
  rw [productMpUpperEdge_def]
  have h1 : 0 ≤ (1 - q₁) * (1 - q₂) := mul_nonneg (sub_nonneg.mpr hq₁.2) (sub_nonneg.mpr hq₂.2)
  have h2 : 0 ≤ q₁ * q₂ := mul_nonneg hq₁.1 hq₂.1
  have hsqrt : Real.sqrt (q₁ * q₂ * (1 - q₁) * (1 - q₂)) =
      Real.sqrt ((1 - q₁) * (1 - q₂)) * Real.sqrt (q₁ * q₂) := by
    rw [show q₁ * q₂ * (1 - q₁) * (1 - q₂) = ((1 - q₁) * (1 - q₂)) * (q₁ * q₂) by ring]
    exact Real.sqrt_mul h1 _
  have hsq : 1 - (q₁ + q₂ - 2 * q₁ * q₂ + 2 * Real.sqrt (q₁ * q₂ * (1 - q₁) * (1 - q₂))) =
      (Real.sqrt ((1 - q₁) * (1 - q₂)) - Real.sqrt (q₁ * q₂)) ^ 2 := by
    rw [sub_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, hsqrt]
    ring
  linarith [sq_nonneg (Real.sqrt ((1 - q₁) * (1 - q₂)) - Real.sqrt (q₁ * q₂))]

/-- Upper edge `λ_+` is strictly less than `1` whenever `q₁, q₂ ∈ [0, 1]` and `q₁ + q₂ < 1`. -/
theorem productMpUpperEdge_lt_one_of_sum_lt_one {q₁ q₂ : ℝ}
    (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1) (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1) (hsum : q₁ + q₂ < 1) :
    productMpUpperEdge q₁ q₂ < 1 := by
  rw [productMpUpperEdge_def]
  have h1 : 0 ≤ (1 - q₁) * (1 - q₂) := mul_nonneg (sub_nonneg.mpr hq₁.2) (sub_nonneg.mpr hq₂.2)
  have h2 : 0 ≤ q₁ * q₂ := mul_nonneg hq₁.1 hq₂.1
  have hsqrt : Real.sqrt (q₁ * q₂ * (1 - q₁) * (1 - q₂)) =
      Real.sqrt ((1 - q₁) * (1 - q₂)) * Real.sqrt (q₁ * q₂) := by
    rw [show q₁ * q₂ * (1 - q₁) * (1 - q₂) = ((1 - q₁) * (1 - q₂)) * (q₁ * q₂) by ring]
    exact Real.sqrt_mul h1 _
  have hlt_sq : q₁ * q₂ < (1 - q₁) * (1 - q₂) := by linarith
  have hlt_sqrt : Real.sqrt (q₁ * q₂) < Real.sqrt ((1 - q₁) * (1 - q₂)) :=
    Real.sqrt_lt_sqrt h2 hlt_sq
  have hsq : 1 - (q₁ + q₂ - 2 * q₁ * q₂ + 2 * Real.sqrt (q₁ * q₂ * (1 - q₁) * (1 - q₂))) =
      (Real.sqrt ((1 - q₁) * (1 - q₂)) - Real.sqrt (q₁ * q₂)) ^ 2 := by
    rw [sub_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, hsqrt]
    ring
  have hpos : 0 < (Real.sqrt ((1 - q₁) * (1 - q₂)) - Real.sqrt (q₁ * q₂)) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr hlt_sqrt)
  linarith

/-- The continuous bulk density `productMpDensity q₁ q₂ t` is nonnegative for `t ∈ (λ_-, λ_+)`. -/
theorem productMpDensity_nonneg {q₁ q₂ t : ℝ}
    (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1) (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (productMpLowerEdge q₁ q₂) (productMpUpperEdge q₁ q₂)) :
    0 ≤ productMpDensity q₁ q₂ t := by
  rw [productMpDensity_def]
  have hlo : 0 ≤ productMpLowerEdge q₁ q₂ := productMpLowerEdge_nonneg hq₁ hq₂
  have hhi : productMpUpperEdge q₁ q₂ ≤ 1 := productMpUpperEdge_le_one hq₁ hq₂
  have ht_pos : 0 < t := lt_of_le_of_lt hlo ht.1
  have ht_lt : t < 1 := lt_of_lt_of_le ht.2 hhi
  refine div_nonneg (Real.sqrt_nonneg _) ?_
  have hden : 0 < 2 * Real.pi * t * (1 - t) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1t : 0 < 1 - t := sub_pos.mpr ht_lt
    positivity
  exact hden.le

/-- The trace of `orthProj S` equals `Module.finrank ℝ S`. -/
theorem trace_orthProj {n : ℕ} (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (orthProj S).trace = Module.finrank ℝ S := by
  set r := Module.finrank ℝ S
  let b := stdOrthonormalBasis ℝ S
  let U : Matrix (Fin n) (Fin r) ℝ :=
    Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ (Fin n)).ofLp i
  have hU : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ∑ i : Fin n, Uᵀ j i * U i k =
        ⟪(b j : EuclideanSpace ℝ (Fin n)), (b k : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
      simp only [U, Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hinner]
    change ⟪b j, b k⟫_ℝ = _
    rw [orthonormal_iff_ite.mp b.orthonormal j k]
  have hcol : ∀ j : Fin r,
      U.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) =
        (b j : EuclideanSpace ℝ (Fin n)) := fun j ↦ by
    ext i
    simp [U, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hrange : LinearMap.range U.toEuclideanLin = S := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      have hy : y = ∑ j : Fin r, y.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hy, map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [map_smul, hcol j]
      exact Submodule.smul_mem _ _ (b j).2
    · intro x hx
      have hx' : (⟨x, hx⟩ : S) ∈ (⊤ : Submodule ℝ S) := Submodule.mem_top
      rw [← b.toBasis.span_eq] at hx'
      have hmap := Submodule.apply_mem_span_image_of_mem_span S.subtype hx'
      refine Submodule.span_le.mpr ?_ hmap
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨EuclideanSpace.single j (1 : ℝ), hcol j⟩
  have hP : orthProj S = U * Uᵀ := orthProj_eq_mul_transpose_of_range hU hrange
  rw [hP, Matrix.trace_mul_comm, Matrix.isOrthonormalCols_iff.mp hU, Matrix.trace_one,
    Fintype.card_fin]

private theorem trace_transpose_mul_self_nonneg {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) :
    0 ≤ (Aᵀ * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

private theorem trace_orthProj_mul_nonneg {n : ℕ}
    (S T : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    0 ≤ (orthProj S * orthProj T).trace := by
  set A := orthProj S * orthProj T
  have hA : Aᵀ * A = orthProj T * (orthProj S * orthProj T) := by
    simp only [A, Matrix.transpose_mul, orthProj_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (orthProj S) (orthProj S), orthProj_mul_self]
  have htr : (Aᵀ * A).trace = (orthProj S * orthProj T).trace := by
    rw [hA, Matrix.trace_mul_comm, Matrix.mul_assoc, orthProj_mul_self]
  rw [← htr]
  exact trace_transpose_mul_self_nonneg A

private theorem trace_orthProj_mul_le {n : ℕ}
    (S T : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (orthProj S * orthProj T).trace ≤ Module.finrank ℝ T := by
  have hdiff : (orthProj T).trace - (orthProj S * orthProj T).trace =
      (orthProj Sᗮ * orthProj T).trace := by
    rw [orthProj_orthogonal, sub_mul, one_mul, Matrix.trace_sub]
  rw [trace_orthProj] at hdiff
  linarith [trace_orthProj_mul_nonneg Sᗮ T]

/-- Subspace true positive proportion `subspaceTPP` is nonnegative. -/
theorem subspaceTPP_nonneg {n : ℕ} (S Shat : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    0 ≤ subspaceTPP S Shat := by
  rw [subspaceTPP_def]
  exact div_nonneg (trace_orthProj_mul_nonneg Shat S) (Nat.cast_nonneg _)

/-- Subspace true positive proportion `subspaceTPP` is at most `1`. -/
theorem subspaceTPP_le_one {n : ℕ} (S Shat : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    subspaceTPP S Shat ≤ 1 := by
  rw [subspaceTPP_def]
  exact div_le_one_of_le₀ (trace_orthProj_mul_le Shat S) (Nat.cast_nonneg _)

/-- Subspace false discovery proportion `subspaceFDP` is nonnegative. -/
theorem subspaceFDP_nonneg {n : ℕ} (S Shat : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    0 ≤ subspaceFDP S Shat := by
  rw [subspaceFDP_def, ← orthProj_orthogonal]
  exact div_nonneg (trace_orthProj_mul_nonneg Sᗮ Shat) (Nat.cast_nonneg _)

/-- Subspace false discovery proportion `subspaceFDP` is at most `1`. -/
theorem subspaceFDP_le_one {n : ℕ} (S Shat : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    subspaceFDP S Shat ≤ 1 := by
  rw [subspaceFDP_def, ← orthProj_orthogonal]
  exact div_le_one_of_le₀ (trace_orthProj_mul_le Sᗮ Shat) (Nat.cast_nonneg _)

/-- Subspace F-score `subspaceFScore` is nonnegative. -/
theorem subspaceFScore_nonneg {n : ℕ} (S Shat : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    0 ≤ subspaceFScore S Shat := by
  rw [subspaceFScore_def]
  have htpp0 : 0 ≤ subspaceTPP S Shat := subspaceTPP_nonneg S Shat
  have hfdp1 : subspaceFDP S Shat ≤ 1 := subspaceFDP_le_one S Shat
  have ha : 0 ≤ 1 - subspaceFDP S Shat := sub_nonneg.mpr hfdp1
  positivity

/-- Subspace F-score `subspaceFScore` is at most `1`. -/
theorem subspaceFScore_le_one {n : ℕ} (S Shat : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    subspaceFScore S Shat ≤ 1 := by
  rw [subspaceFScore_def]
  have htpp0 : 0 ≤ subspaceTPP S Shat := subspaceTPP_nonneg S Shat
  have htpp1 : subspaceTPP S Shat ≤ 1 := subspaceTPP_le_one S Shat
  have hfdp1 : subspaceFDP S Shat ≤ 1 := subspaceFDP_le_one S Shat
  have ha0 : 0 ≤ 1 - subspaceFDP S Shat := sub_nonneg.mpr hfdp1
  have ha1 : 1 - subspaceFDP S Shat ≤ 1 := by linarith [subspaceFDP_nonneg S Shat]
  have hnum_le : 2 * ((1 - subspaceFDP S Shat) * subspaceTPP S Shat) ≤
      1 - subspaceFDP S Shat + subspaceTPP S Shat := by
    have h1 : (1 - subspaceFDP S Shat) * subspaceTPP S Shat ≤ 1 - subspaceFDP S Shat :=
      mul_le_of_le_one_right ha0 htpp1
    have h2 : (1 - subspaceFDP S Shat) * subspaceTPP S Shat ≤ subspaceTPP S Shat :=
      mul_le_of_le_one_left htpp0 ha1
    linarith
  exact div_le_one_of_le₀ hnum_le (by linarith)

end MetricsAndRMT

end Papers.arxiv_2410_19125
