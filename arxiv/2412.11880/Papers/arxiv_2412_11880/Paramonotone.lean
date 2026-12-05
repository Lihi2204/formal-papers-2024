module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heinz H. Bauschke, Walaa M. Moursi, and Shambhavi Singh,
"Eckstein-Ferris-Pennanen-Robinson duality revisited: paramonotonicity, total Fenchel-Rockafellar
duality, and the Chambolle-Pock operator", arXiv:2412.11880v2 (arxivFinal.tex, Oct 28, 2025;
Optimization, 1-23 (2025), DOI 10.1080/02331934.2025.2577413), https://arxiv.org/abs/2412.11880.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 and
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_11880.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

import Mathlib.Analysis.Normed.Module.Convex

/-!
# Paramonotonicity and Rectangularity of Saddle Points in EFPR Duality

Formalization of Section 5 of `arXiv:2412.11880v2` (`arxivFinal.tex`, October 28, 2025): when both
maximally monotone operators $A$ and $B$ are paramonotone, the traversal multifunctions collapse to
the constant sets $K$ and $Z$, the saddle-point set equals the closed convex rectangle $Z \times K$,
primal and dual differences are mutually orthogonal after transport by $L$ and $L^*$, spanning
conditions yield singleton and kernel-coset rigidity, and common-zero assumptions yield further
structural reductions.

## Main declarations

All declarations live in `Papers.arxiv_2412_11880`:

- **Collapse of traversal fibers**:
  `traverseK_eq_dualSol`, `traverseZ_eq_primalSol`, `primalSol_eq_preimage_inter_of_mem_dualSol`,
  `dualSol_eq_inter_of_mem_primalSol`.
- **Closedness, convexity, rectangularity, and orthogonality**:
  `isClosed_primalSol_of_isParamonotone`, `isClosed_dualSol_of_isParamonotone`,
  `graph_traverseK_eq_prod`, `saddleSet_eq_prod`, `graph_traverseZ_eq_prod`,
  `inner_span_diff_eq_zero_of_isParamonotone`.
- **Spanning rigidity consequences**:
  `subsingleton_primalSol_of_span_adjoint_eq_top`, `singleton_primalSol_of_span_adjoint_eq_top`,
  `subsingleton_dualSol_of_span_image_eq_top`, `singleton_dualSol_of_span_image_eq_top`,
  `primalSol_diff_subset_ker_of_span_eq_top`, `dualSol_diff_subset_ker_adjoint_of_span_eq_top`.
- **Sharpness counterexamples**:
  `primalSol_zero_id_eq_ker`, `dualSol_zero_id_eq_singleton_zero`,
  `counterexample_span_converse_inj`, `counterexample_span_converse_nonzero`.
- **Common-zero reductions under paramonotonicity**:
  `primalSol_eq_inter_zeroSet_of_mem_dualSol`, `zero_mem_dualSol_of_common_zeros`,
  `span_adjoint_dualSol_orthogonal_diff_of_common_zeros`,
  `dualSol_subset_ker_adjoint_of_isAtMostSingleValued`,
  `dualSol_eq_singleton_zero_of_isAtMostSingleValued`,
  `dualSol_subset_ker_adjoint_of_interior_nonempty`.

## Source correspondence

Formalizes Section 5 of `arXiv:2412.11880v2` (`arxivFinal.tex`,
October 28, 2025):
- `\label{thm:paraZK}` & `\label{r:pararecovery}`: `traverseK_eq_dualSol`, `traverseZ_eq_primalSol`,
  `primalSol_eq_preimage_inter_of_mem_dualSol`, `dualSol_eq_inter_of_mem_primalSol`.
- `\label{c:para1}`: `isClosed_primalSol_of_isParamonotone`, `isClosed_dualSol_of_isParamonotone`,
  `graph_traverseK_eq_prod`, `saddleSet_eq_prod`, `graph_traverseZ_eq_prod`,
  `inner_span_diff_eq_zero_of_isParamonotone`.
- `\label{p:para2}`: `subsingleton_primalSol_of_span_adjoint_eq_top`,
  `singleton_primalSol_of_span_adjoint_eq_top`, `subsingleton_dualSol_of_span_image_eq_top`,
  `singleton_dualSol_of_span_image_eq_top`, `primalSol_diff_subset_ker_of_span_eq_top`,
  `dualSol_diff_subset_ker_adjoint_of_span_eq_top`.
- `\label{ex:241207a}`: `primalSol_zero_id_eq_ker`, `dualSol_zero_id_eq_singleton_zero`,
  `counterexample_span_converse_inj`, `counterexample_span_converse_nonzero`.
- `\label{t:241120e}`: `primalSol_eq_inter_zeroSet_of_mem_dualSol`,
  `zero_mem_dualSol_of_common_zeros`, `span_adjoint_dualSol_orthogonal_diff_of_common_zeros`,
  `dualSol_subset_ker_adjoint_of_isAtMostSingleValued`,
  `dualSol_eq_singleton_zero_of_isAtMostSingleValued`,
  `dualSol_subset_ker_adjoint_of_interior_nonempty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11880

open MonotoneOperator Set Submodule
open scoped InnerProductSpace Pointwise

/-! ### Collapse of Traversal Multifunctions and Rectangularity -/

section ParamonotoneCore

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Fiber collapse for paramonotone operators**: if $A$ and $B$ are paramonotone, then
$K_z = K$ for every $z \in Z$. -/
theorem traverseK_eq_dualSol {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA : IsParamonotone A) (hB : IsParamonotone B) {z : X} (hz : z ∈ primalSol A L B) :
    traverseK A L B z = dualSol A L B := by
  refine Subset.antisymm (traverseK_subset_dualSol A L B z) fun k₁ hk₁ ↦ ?_
  obtain ⟨z₁, hz₁⟩ := nonempty_traverseZ_iff.mpr hk₁
  have hk₁' : k₁ ∈ traverseK A L B z₁ := mem_traverseK_iff_mem_traverseZ.mpr hz₁
  obtain ⟨k₀, hk₀⟩ := nonempty_traverseK_iff.mpr hz
  have hinner := inner_sub_traverseK_eq_zero hA.isSetMonotone hB.isSetMonotone hk₀ hk₁'
  obtain ⟨hAz₀, hBz₀⟩ := mem_traverseK_iff.mp hk₀
  obtain ⟨hAz₁, hBz₁⟩ := mem_traverseK_iff.mp hk₁'
  have h0A : ⟪z - z₁, -L.adjoint k₀ - -L.adjoint k₁⟫_ℝ = 0 := by
    rw [show -L.adjoint k₀ - -L.adjoint k₁ = -(L.adjoint k₀ - L.adjoint k₁) by abel,
      inner_neg_right, hinner.2, neg_zero]
  have h0B : ⟪L z - L z₁, k₀ - k₁⟫_ℝ = 0 := hinner.1.trans hinner.2
  exact mem_traverseK_iff.mpr ⟨(hA.2 hAz₀ hAz₁ h0A).1, (hB.2 hBz₀ hBz₁ h0B).1⟩

/-- **Dual fiber collapse for paramonotone operators**: if $A$ and $B$ are paramonotone, then
$Z_k = Z$ for every $k \in K$. -/
theorem traverseZ_eq_primalSol {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA : IsParamonotone A) (hB : IsParamonotone B) {k : Y} (hk : k ∈ dualSol A L B) :
    traverseZ A L B k = primalSol A L B := by
  rw [← traverseK_dual, ← dualSol_dual]
  exact traverseK_eq_dualSol (isParamonotone_opInv_iff.mpr hB)
    (isParamonotone_opInv_iff.mpr hA) (by rwa [primalSol_dual])

/-- Explicit recovery formula $Z = L^{-1}(B^{-1} k) \cap A^{-1}(-L^* k)$ from a single dual
solution $k \in K$ when $A$ and $B$ are paramonotone. -/
theorem primalSol_eq_preimage_inter_of_mem_dualSol {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA : IsParamonotone A) (hB : IsParamonotone B) {k : Y} (hk : k ∈ dualSol A L B) :
    primalSol A L B = L ⁻¹' opInv B k ∩ opInv A (-L.adjoint k) := by
  rw [← traverseZ_eq_primalSol hA hB hk, traverseZ_def]

/-- Explicit recovery formula $K = (-L^{-*} A z) \cap B(L z)$ from a single primal solution
$z \in Z$ when $A$ and $B$ are paramonotone. -/
theorem dualSol_eq_inter_of_mem_primalSol {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA : IsParamonotone A) (hB : IsParamonotone B) {z : X} (hz : z ∈ primalSol A L B) :
    dualSol A L B = -(L.adjoint ⁻¹' A z) ∩ B (L z) := by
  rw [← traverseK_eq_dualSol hA hB hz, traverseK_def]

/-- For maximally monotone paramonotone $A$ and $B$, the primal solution set $Z$ is closed. -/
theorem isClosed_primalSol_of_isParamonotone {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B) :
    IsClosed (primalSol A L B) := by
  rcases (dualSol A L B).eq_empty_or_nonempty with hK | ⟨k, hk⟩
  · have hZ : primalSol A L B = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨k, hk⟩ := nonempty_traverseK_iff.mpr hz
      have hmem := traverseK_subset_dualSol A L B z hk
      rw [hK] at hmem
      exact hmem
    rw [hZ]
    exact isClosed_empty
  · rw [← traverseZ_eq_primalSol hA_para hB_para hk]
    exact isClosed_traverseZ L hA_max hB_max k

/-- For maximally monotone paramonotone $A$ and $B$, the dual solution set $K$ is closed. -/
theorem isClosed_dualSol_of_isParamonotone {A : X → Set X} (L : X →L[ℝ] Y) {B : Y → Set Y}
    (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B) :
    IsClosed (dualSol A L B) := by
  rw [← primalSol_dual]
  exact isClosed_primalSol_of_isParamonotone (-L.adjoint) hB_max.opInv hA_max.opInv
    (isParamonotone_opInv_iff.mpr hB_para) (isParamonotone_opInv_iff.mpr hA_para)

/-- When $A$ and $B$ are paramonotone, $\mathrm{gra}\,\mathbf{K} = Z \times K$. -/
theorem graph_traverseK_eq_prod {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA : IsParamonotone A) (hB : IsParamonotone B) :
    graph (traverseK A L B) = primalSol A L B ×ˢ dualSol A L B := by
  ext ⟨z, k⟩
  simp only [mem_graph_iff, mem_prod]
  refine ⟨fun h ↦ ⟨nonempty_traverseK_iff.mp ⟨k, h⟩, traverseK_subset_dualSol A L B z h⟩, ?_⟩
  rintro ⟨hz, hk⟩
  rwa [traverseK_eq_dualSol hA hB hz]

/-- **Saddle-point rectangle theorem**: when $A$ and $B$ are paramonotone,
$\mathbf{S} = Z \times K$. -/
theorem saddleSet_eq_prod {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA : IsParamonotone A) (hB : IsParamonotone B) :
    saddleSet A L B = primalSol A L B ×ˢ dualSol A L B := by
  rw [saddleSet_eq_graph_traverseK, graph_traverseK_eq_prod hA hB]

/-- When $A$ and $B$ are paramonotone, $\mathrm{gra}\,\mathbf{Z} = K \times Z$. -/
theorem graph_traverseZ_eq_prod {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA : IsParamonotone A) (hB : IsParamonotone B) :
    graph (traverseZ A L B) = dualSol A L B ×ˢ primalSol A L B := by
  have h := graph_traverseK_eq_prod (A := opInv B) (L := -L.adjoint) (B := opInv A)
    (isParamonotone_opInv_iff.mpr hB) (isParamonotone_opInv_iff.mpr hA)
  simpa only [traverseK_dual, primalSol_dual, dualSol_dual] using h

/-- Pointwise orthogonality of solution-set differences under paramonotonicity: for all
$z_0, z_1 \in Z$ and $k_0, k_1 \in K$,
$\langle z_0 - z_1, L^* k_0 - L^* k_1 \rangle = 0$ and
$\langle L z_0 - L z_1, k_0 - k_1 \rangle = 0$. -/
theorem inner_diff_dualSol_eq_zero_of_isParamonotone {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA : IsParamonotone A) (hB : IsParamonotone B) {z₀ z₁ : X}
    (hz₀ : z₀ ∈ primalSol A L B) (hz₁ : z₁ ∈ primalSol A L B) {k₀ k₁ : Y}
    (hk₀ : k₀ ∈ dualSol A L B) (hk₁ : k₁ ∈ dualSol A L B) :
    ⟪z₀ - z₁, L.adjoint k₀ - L.adjoint k₁⟫_ℝ = 0 ∧
      ⟪L z₀ - L z₁, k₀ - k₁⟫_ℝ = 0 := by
  rw [← traverseK_eq_dualSol hA hB hz₀] at hk₀
  rw [← traverseK_eq_dualSol hA hB hz₁] at hk₁
  have h := inner_sub_traverseK_eq_zero hA.isSetMonotone hB.isSetMonotone hk₀ hk₁
  exact ⟨h.2, h.1.trans h.2⟩

private lemma inner_span_closure_eq_zero_of_forall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S T : Set E} (hST : ∀ s ∈ S, ∀ t ∈ T, ⟪s, t⟫_ℝ = 0)
    {u : E} (hu : u ∈ (span ℝ S).topologicalClosure)
    {v : E} (hv : v ∈ (span ℝ T).topologicalClosure) : ⟪u, v⟫_ℝ = 0 := by
  have hT : T ⊆ ((span ℝ S).topologicalClosureᗮ : Set E) := fun t ht ↦ by
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    intro w hw
    have hS_sub : S ⊆ ((ℝ ∙ t : Submodule ℝ E)ᗮ : Set E) := fun s hs ↦
      (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr (hST s hs t ht)
    have hcl : (span ℝ S).topologicalClosure ≤ (ℝ ∙ t : Submodule ℝ E)ᗮ :=
      (span ℝ S).topologicalClosure_minimal (span_le.mpr hS_sub)
        ((ℝ ∙ t : Submodule ℝ E).isClosed_orthogonal)
    have hw' : w ∈ (ℝ ∙ t : Submodule ℝ E)ᗮ := hcl hw
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hw'
  have hv_orth : v ∈ (span ℝ S).topologicalClosureᗮ :=
    (span ℝ T).topologicalClosure_minimal (span_le.mpr hT)
      ((span ℝ S).topologicalClosure.isClosed_orthogonal) hv
  exact (Submodule.mem_orthogonal _ v).mp hv_orth u hu

/-- Closed-linear-span orthogonality under paramonotonicity:
$\overline{\mathrm{span}}(Z - Z) \perp \overline{\mathrm{span}}(L^* K - L^* K)$ and
$\overline{\mathrm{span}}(L Z - L Z) \perp \overline{\mathrm{span}}(K - K)$. -/
theorem inner_span_diff_eq_zero_of_isParamonotone {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA : IsParamonotone A) (hB : IsParamonotone B) :
    (∀ u ∈ (span ℝ (primalSol A L B - primalSol A L B)).topologicalClosure,
      ∀ v ∈ (span ℝ ((L.adjoint '' dualSol A L B) -
        (L.adjoint '' dualSol A L B))).topologicalClosure,
        ⟪u, v⟫_ℝ = 0) ∧
    (∀ w ∈ (span ℝ ((L '' primalSol A L B) - (L '' primalSol A L B))).topologicalClosure,
      ∀ q ∈ (span ℝ (dualSol A L B - dualSol A L B)).topologicalClosure,
        ⟪w, q⟫_ℝ = 0) := by
  refine ⟨fun u hu v hv ↦ inner_span_closure_eq_zero_of_forall (fun s hs t ht ↦ ?_) hu hv,
    fun w hw q hq ↦ inner_span_closure_eq_zero_of_forall (fun w' hw' q' hq' ↦ ?_) hw hq⟩
  · obtain ⟨z₀, hz₀, z₁, hz₁, rfl⟩ := Set.mem_sub.mp hs
    obtain ⟨_, ⟨k₀, hk₀, rfl⟩, _, ⟨k₁, hk₁, rfl⟩, rfl⟩ := Set.mem_sub.mp ht
    exact (inner_diff_dualSol_eq_zero_of_isParamonotone hA hB hz₀ hz₁ hk₀ hk₁).1
  · obtain ⟨_, ⟨z₀, hz₀, rfl⟩, _, ⟨z₁, hz₁, rfl⟩, rfl⟩ := Set.mem_sub.mp hw'
    obtain ⟨k₀, hk₀, k₁, hk₁, rfl⟩ := Set.mem_sub.mp hq'
    exact (inner_diff_dualSol_eq_zero_of_isParamonotone hA hB hz₀ hz₁ hk₀ hk₁).2

end ParamonotoneCore

/-! ### Spanning Rigidity Consequences -/

section SpanningRigidity

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- If $A$ and $B$ are paramonotone and $\overline{\mathrm{span}}(L^* K - L^* K) = X$, then $Z$
is a subsingleton. -/
theorem subsingleton_primalSol_of_span_adjoint_eq_top {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA : IsParamonotone A) (hB : IsParamonotone B)
    (hspan : (span ℝ ((L.adjoint '' dualSol A L B) -
      (L.adjoint '' dualSol A L B))).topologicalClosure = ⊤) :
    (primalSol A L B).Subsingleton := by
  intro z₀ hz₀ z₁ hz₁
  have hmem : z₀ - z₁ ∈ (span ℝ (primalSol A L B - primalSol A L B)).topologicalClosure :=
    le_topologicalClosure _ (subset_span (Set.sub_mem_sub hz₀ hz₁))
  have hself : ⟪z₀ - z₁, z₀ - z₁⟫_ℝ = 0 :=
    (inner_span_diff_eq_zero_of_isParamonotone hA hB).1 (z₀ - z₁) hmem (z₀ - z₁)
      (hspan ▸ Submodule.mem_top)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- Under $\overline{\mathrm{span}}(L^* K - L^* K) = X$ with paramonotone $A$ and $B$, if $X$ is
nontrivial then $Z$ is strictly a singleton `∃ z, Z = {z}` (since spanning $X \neq \{0\}$ implies
$K$ is nonempty, hence $Z$ is nonempty). -/
theorem singleton_primalSol_of_span_adjoint_eq_top [Nontrivial X] {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA : IsParamonotone A) (hB : IsParamonotone B)
    (hspan : (span ℝ ((L.adjoint '' dualSol A L B) -
      (L.adjoint '' dualSol A L B))).topologicalClosure = ⊤) :
    ∃ z : X, primalSol A L B = {z} := by
  have hneK : (dualSol A L B).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hbot : (span ℝ ((L.adjoint '' dualSol A L B) -
        (L.adjoint '' dualSol A L B))).topologicalClosure = ⊥ := by
      simp [hemp]
    rw [hspan] at hbot
    exact top_ne_bot hbot
  obtain ⟨k, hk⟩ := hneK
  obtain ⟨z, hz⟩ := nonempty_traverseZ_iff.mpr hk
  exact ⟨z, (subsingleton_primalSol_of_span_adjoint_eq_top hA hB hspan).eq_singleton_of_mem
    (traverseZ_subset_primalSol A L B k hz)⟩

/-- If $A$ and $B$ are paramonotone and $\overline{\mathrm{span}}(L Z - L Z) = Y$, then $K$ is a
subsingleton. -/
theorem subsingleton_dualSol_of_span_image_eq_top {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA : IsParamonotone A) (hB : IsParamonotone B)
    (hspan : (span ℝ ((L '' primalSol A L B) - (L '' primalSol A L B))).topologicalClosure = ⊤) :
    (dualSol A L B).Subsingleton := by
  intro k₀ hk₀ k₁ hk₁
  have hmem : k₀ - k₁ ∈ (span ℝ (dualSol A L B - dualSol A L B)).topologicalClosure :=
    le_topologicalClosure _ (subset_span (Set.sub_mem_sub hk₀ hk₁))
  have hself : ⟪k₀ - k₁, k₀ - k₁⟫_ℝ = 0 :=
    (inner_span_diff_eq_zero_of_isParamonotone hA hB).2 (k₀ - k₁) (hspan ▸ Submodule.mem_top)
      (k₀ - k₁) hmem
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- Under $\overline{\mathrm{span}}(L Z - L Z) = Y$ with paramonotone $A$ and $B$, if $Y$ is
nontrivial then $K$ is strictly a singleton `∃ k, K = {k}`. -/
theorem singleton_dualSol_of_span_image_eq_top [Nontrivial Y] {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA : IsParamonotone A) (hB : IsParamonotone B)
    (hspan : (span ℝ ((L '' primalSol A L B) - (L '' primalSol A L B))).topologicalClosure = ⊤) :
    ∃ k : Y, dualSol A L B = {k} := by
  have hneZ : (primalSol A L B).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hbot : (span ℝ ((L '' primalSol A L B) -
        (L '' primalSol A L B))).topologicalClosure = ⊥ := by
      simp [hemp]
    rw [hspan] at hbot
    exact top_ne_bot hbot
  obtain ⟨z, hz⟩ := hneZ
  obtain ⟨k, hk⟩ := nonempty_traverseK_iff.mpr hz
  exact ⟨k, (subsingleton_dualSol_of_span_image_eq_top hA hB hspan).eq_singleton_of_mem
    (traverseK_subset_dualSol A L B z hk)⟩

/-- If $A$ and $B$ are paramonotone and $\overline{\mathrm{span}}(K - K) = Y$, then
$Z - Z \subseteq \ker L$. -/
theorem primalSol_diff_subset_ker_of_span_eq_top {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA : IsParamonotone A) (hB : IsParamonotone B)
    (hspan : (span ℝ (dualSol A L B - dualSol A L B)).topologicalClosure = ⊤) :
    primalSol A L B - primalSol A L B ⊆ (LinearMap.ker L.toLinearMap : Set X) := by
  rintro _ ⟨z₀, hz₀, z₁, hz₁, rfl⟩
  have hmem : L z₀ - L z₁ ∈ (span ℝ ((L '' primalSol A L B) -
      (L '' primalSol A L B))).topologicalClosure :=
    le_topologicalClosure _ (subset_span (Set.sub_mem_sub (mem_image_of_mem L hz₀)
      (mem_image_of_mem L hz₁)))
  have hself : ⟪L z₀ - L z₁, L z₀ - L z₁⟫_ℝ = 0 :=
    (inner_span_diff_eq_zero_of_isParamonotone hA hB).2 (L z₀ - L z₁) hmem (L z₀ - L z₁)
      (hspan ▸ Submodule.mem_top)
  change L (z₀ - z₁) = 0
  rw [map_sub]
  exact inner_self_eq_zero.mp hself

/-- If $A$ and $B$ are paramonotone and $\overline{\mathrm{span}}(Z - Z) = X$, then
$K - K \subseteq \ker L^*$. -/
theorem dualSol_diff_subset_ker_adjoint_of_span_eq_top {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA : IsParamonotone A) (hB : IsParamonotone B)
    (hspan : (span ℝ (primalSol A L B - primalSol A L B)).topologicalClosure = ⊤) :
    dualSol A L B - dualSol A L B ⊆ (LinearMap.ker L.adjoint.toLinearMap : Set Y) := by
  rintro _ ⟨k₀, hk₀, k₁, hk₁, rfl⟩
  have hmem : L.adjoint k₀ - L.adjoint k₁ ∈ (span ℝ ((L.adjoint '' dualSol A L B) -
      (L.adjoint '' dualSol A L B))).topologicalClosure :=
    le_topologicalClosure _ (subset_span (Set.sub_mem_sub (mem_image_of_mem L.adjoint hk₀)
      (mem_image_of_mem L.adjoint hk₁)))
  have hself : ⟪L.adjoint k₀ - L.adjoint k₁, L.adjoint k₀ - L.adjoint k₁⟫_ℝ = 0 :=
    (inner_span_diff_eq_zero_of_isParamonotone hA hB).1 (L.adjoint k₀ - L.adjoint k₁)
      (hspan ▸ Submodule.mem_top) (L.adjoint k₀ - L.adjoint k₁) hmem
  change L.adjoint (k₀ - k₁) = 0
  rw [map_sub]
  exact inner_self_eq_zero.mp hself

end SpanningRigidity

/-! ### Sharpness Counterexamples -/

section Counterexamples

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- For $A = 0$ and $B = \mathrm{Id}$ on $X$, the primal solution set equals $\ker L$ (and
$Z - Z = \ker L$). -/
theorem primalSol_zero_id_eq_ker (L : X →L[ℝ] X) :
    primalSol (ofFun (0 : X → X)) L (ofFun (id : X → X)) = (LinearMap.ker L.toLinearMap : Set X) ∧
      primalSol (ofFun (0 : X → X)) L (ofFun (id : X → X)) -
        primalSol (ofFun (0 : X → X)) L (ofFun (id : X → X)) =
          (LinearMap.ker L.toLinearMap : Set X) := by
  have hZ : primalSol (ofFun (0 : X → X)) L (ofFun (id : X → X)) =
      (LinearMap.ker L.toLinearMap : Set X) := by
    ext x
    simp only [mem_primalSol_iff, mem_ofFun_iff, id_eq, exists_eq_left, SetLike.mem_coe,
      LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    have hLadj : L.adjoint (L x) = 0 := by
      have h' := h
      change -L.adjoint (L x) = 0 at h'
      exact neg_eq_zero.mp h'
    have h0 : ⟪x, L.adjoint (L x)⟫_ℝ = 0 := by rw [hLadj, inner_zero_right]
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
      norm_eq_zero] at h0
    exact h0
  refine ⟨hZ, ?_⟩
  rw [hZ]
  ext x
  simp only [Set.mem_sub, SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ by rw [← hab, map_sub, ha, hb, sub_zero],
    fun hx ↦ ⟨x, hx, 0, map_zero L, sub_zero x⟩⟩

/-- For $A = 0$ and $B = \mathrm{Id}$ on $X$, the dual solution set equals $\{0\}$ (and
$K - K = \{0\}$). -/
theorem dualSol_zero_id_eq_singleton_zero (L : X →L[ℝ] X) :
    dualSol (ofFun (0 : X → X)) L (ofFun (id : X → X)) = {0} ∧
      dualSol (ofFun (0 : X → X)) L (ofFun (id : X → X)) -
        dualSol (ofFun (0 : X → X)) L (ofFun (id : X → X)) = {0} := by
  have hK : dualSol (ofFun (0 : X → X)) L (ofFun (id : X → X)) = {0} := by
    ext y
    simp only [mem_dualSol_iff, mem_ofFun_iff, mem_opInv_iff, id_eq, mem_singleton_iff]
    refine ⟨fun ⟨x, hLx, hLy⟩ ↦ ?_, fun hy ↦ ⟨0, by simp [hy], by simp [hy]⟩⟩
    have hLadj : L.adjoint y = 0 := by
      change -L.adjoint y = 0 at hLx
      exact neg_eq_zero.mp hLx
    have hinner : ⟪L x, y⟫_ℝ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hLadj, inner_zero_right]
    rw [← hLy, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hinner
    exact hLy ▸ hinner
  refine ⟨hK, ?_⟩
  rw [hK]
  ext w
  simp

omit [CompleteSpace X] in
private lemma isParamonotone_zero : IsParamonotone (ofFun (0 : X → X)) := by
  refine ⟨isMaximalMonotone_zero.isSetMonotone, fun x y u v h₁ h₂ _ ↦ ?_⟩
  rw [mem_ofFun_iff] at h₁ h₂ ⊢
  exact ⟨h₂, h₁⟩

/-- Counterexample showing the converses of parts (i), (ii), and (iii) fail when $X \neq \{0\}$
and $L$ is injective (take $Y = X$, $A = 0$, $B = \mathrm{Id}$, $L = \mathrm{Id}$): $A$ and $B$
are paramonotone, $Z = \{0\}$ and $K = \{0\}$ are singletons and $Z - Z \subseteq \ker L$, yet
$\overline{\mathrm{span}}(L^* K - L^* K) = \{0\} \neq X$,
$\overline{\mathrm{span}}(L Z - L Z) = \{0\} \neq X$, and
$\overline{\mathrm{span}}(K - K) = \{0\} \neq X$. -/
theorem counterexample_span_converse_inj [Nontrivial X] :
    ∃ (A : X → Set X) (L : X →L[ℝ] X) (B : X → Set X),
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧ IsParamonotone A ∧ IsParamonotone B ∧
      Function.Injective L ∧
      primalSol A L B = {0} ∧ dualSol A L B = {0} ∧
      (span ℝ ((L.adjoint '' dualSol A L B) -
        (L.adjoint '' dualSol A L B))).topologicalClosure ≠ ⊤ ∧
      (span ℝ ((L '' primalSol A L B) - (L '' primalSol A L B))).topologicalClosure ≠ ⊤ ∧
      (span ℝ (dualSol A L B - dualSol A L B)).topologicalClosure ≠ ⊤ := by
  let L : X →L[ℝ] X := .id ℝ X
  have hZ : primalSol (ofFun (0 : X → X)) L (ofFun (id : X → X)) = {0} := by
    rw [(primalSol_zero_id_eq_ker L).1]
    ext x
    simp [L]
  have hK : dualSol (ofFun (0 : X → X)) L (ofFun (id : X → X)) = {0} :=
    (dualSol_zero_id_eq_singleton_zero L).1
  refine ⟨ofFun 0, L, ofFun id, isMaximalMonotone_zero, isMaximalMonotone_ofFun_id,
    isParamonotone_zero, isParamonotone_ofFun_id, fun _ _ h ↦ h, hZ, hK, ?_, ?_, ?_⟩
  · rw [hK]; simp [top_ne_bot.symm]
  · rw [hZ]; simp [top_ne_bot.symm]
  · rw [hK]; simp [top_ne_bot.symm]

/-- Counterexample showing the converse of part (iv) fails whenever $X \neq \{0\}$ and $L \neq 0$:
for $Y = X$, $A = 0$, $B = \mathrm{Id}$, we have $K - K = \{0\} \subseteq \ker L^*$, yet
$\overline{\mathrm{span}}(Z - Z) = \ker L \neq X$. -/
theorem counterexample_span_converse_nonzero {L : X →L[ℝ] X} (hL : L ≠ 0) :
    IsParamonotone (ofFun (0 : X → X)) ∧ IsParamonotone (ofFun (id : X → X)) ∧
      dualSol (ofFun (0 : X → X)) L (ofFun (id : X → X)) -
        dualSol (ofFun (0 : X → X)) L (ofFun (id : X → X)) ⊆
          (LinearMap.ker L.adjoint.toLinearMap : Set X) ∧
      (span ℝ (primalSol (ofFun (0 : X → X)) L (ofFun (id : X → X)) -
        primalSol (ofFun (0 : X → X)) L (ofFun (id : X → X)))).topologicalClosure ≠ ⊤ := by
  refine ⟨isParamonotone_zero, isParamonotone_ofFun_id, ?_, ?_⟩
  · rw [(dualSol_zero_id_eq_singleton_zero L).2]
    simp
  · rw [(primalSol_zero_id_eq_ker L).2]
    intro htop
    have hx : ∃ x : X, L x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hL (ContinuousLinearMap.ext hall)
    obtain ⟨x, hx⟩ := hx
    have hmem : x ∈ ((LinearMap.ker L.toLinearMap : Set X) : Set X) := by
      have hxtop : x ∈ (⊤ : Submodule ℝ X) := Submodule.mem_top
      rw [← htop] at hxtop
      have hsub : (span ℝ (LinearMap.ker L.toLinearMap : Set X)).topologicalClosure =
          LinearMap.ker L.toLinearMap := by
        rw [Submodule.span_eq]
        exact (L.isClosed_ker).submodule_topologicalClosure_eq
      rw [hsub] at hxtop
      exact hxtop
    exact hx hmem

end Counterexamples

/-! ### Common-Zero Deductions Under Paramonotonicity -/

section CommonZeroParamonotone

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Equivalent form of the common-zero assumption $\mathrm{zer}(L^{-*} A) \cap \mathrm{zer}(B L)
\neq \varnothing$: $0 \in K$. -/
theorem zero_mem_dualSol_of_common_zeros {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hcz : (zeroSet (fun x ↦ L.adjoint ⁻¹' A x) ∩ zeroSet (fun x ↦ B (L x))).Nonempty) :
    (0 : Y) ∈ dualSol A L B :=
  nonempty_zeroSet_preimage_inter_iff_zero_mem_dualSol.mp hcz

/-- Under paramonotonicity of $A$ and $B$ and $\mathrm{zer}(L^{-*} A) \cap \mathrm{zer}(B L)
\neq \varnothing$, $Z = \mathrm{zer}\,A \cap L^{-1}(\mathrm{zer}\,B) =
\mathrm{zer}\,A \cap \mathrm{zer}(B L)$ and $0 \in K$. -/
theorem primalSol_eq_inter_zeroSet_of_mem_dualSol {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA : IsParamonotone A) (hB : IsParamonotone B)
    (hcz : (zeroSet (fun x ↦ L.adjoint ⁻¹' A x) ∩ zeroSet (fun x ↦ B (L x))).Nonempty) :
    primalSol A L B = zeroSet A ∩ L ⁻¹' zeroSet B ∧
      zeroSet A ∩ L ⁻¹' zeroSet B = zeroSet A ∩ zeroSet (fun x ↦ B (L x)) ∧
      (0 : Y) ∈ dualSol A L B := by
  have h0K : (0 : Y) ∈ dualSol A L B := zero_mem_dualSol_of_common_zeros hcz
  have hZ : primalSol A L B = zeroSet A ∩ L ⁻¹' zeroSet B := by
    rw [primalSol_eq_preimage_inter_of_mem_dualSol hA hB h0K]
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_opInv_iff, mem_zeroSet_iff, map_zero, neg_zero]
    exact and_comm
  exact ⟨hZ, rfl, h0K⟩

/-- Under paramonotonicity and the common-zero condition,
$\overline{\mathrm{span}}(L^* K) \perp \overline{\mathrm{span}}(Z - Z)$. -/
theorem span_adjoint_dualSol_orthogonal_diff_of_common_zeros {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA : IsParamonotone A) (hB : IsParamonotone B)
    (hcz : (zeroSet (fun x ↦ L.adjoint ⁻¹' A x) ∩ zeroSet (fun x ↦ B (L x))).Nonempty)
    {u : X} (hu : u ∈ (span ℝ (L.adjoint '' dualSol A L B)).topologicalClosure)
    {v : X} (hv : v ∈ (span ℝ (primalSol A L B - primalSol A L B)).topologicalClosure) :
    ⟪u, v⟫_ℝ = 0 := by
  have h0K : (0 : Y) ∈ dualSol A L B := zero_mem_dualSol_of_common_zeros hcz
  have hsub : L.adjoint '' dualSol A L B ⊆
      (L.adjoint '' dualSol A L B) - (L.adjoint '' dualSol A L B) := by
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨L.adjoint k, ⟨k, hk, rfl⟩, L.adjoint 0, ⟨0, h0K, rfl⟩, ?_⟩
    rw [map_zero]
    exact sub_zero (L.adjoint k)
  have hu' : u ∈ (span ℝ ((L.adjoint '' dualSol A L B) -
      (L.adjoint '' dualSol A L B))).topologicalClosure :=
    topologicalClosure_mono (span_mono hsub) hu
  rw [real_inner_comm]
  exact (inner_span_diff_eq_zero_of_isParamonotone hA hB).1 v hv u hu'

/-- Under paramonotonicity and the common-zero condition, if $A$ is single-valued (at most
single-valued), then $K \subseteq \ker L^*$. -/
theorem dualSol_subset_ker_adjoint_of_isAtMostSingleValued {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA : IsParamonotone A) (hB : IsParamonotone B)
    (hcz : (zeroSet (fun x ↦ L.adjoint ⁻¹' A x) ∩ zeroSet (fun x ↦ B (L x))).Nonempty)
    (hsingle : IsAtMostSingleValued A) :
    dualSol A L B ⊆ (LinearMap.ker L.adjoint.toLinearMap : Set Y) := by
  have ⟨hZ, _, h0K⟩ := primalSol_eq_inter_zeroSet_of_mem_dualSol hA hB hcz
  obtain ⟨z, hz⟩ := nonempty_traverseZ_iff.mpr h0K
  have hzZ : z ∈ primalSol A L B := traverseZ_subset_primalSol A L B 0 hz
  have hz0 : (0 : X) ∈ A z := (hZ ▸ hzZ).1
  intro k hk
  have hk_trav : k ∈ traverseK A L B z := by rwa [traverseK_eq_dualSol hA hB hzZ]
  have hkA : -L.adjoint k ∈ A z := (mem_traverseK_iff.mp hk_trav).1
  change L.adjoint k = 0
  have heq : -L.adjoint k = 0 := hsingle z hkA hz0
  exact neg_eq_zero.mp heq

/-- Under paramonotonicity and the common-zero condition, if $B$ is single-valued (at most
single-valued), then $K = \{0\}$. -/
theorem dualSol_eq_singleton_zero_of_isAtMostSingleValued {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA : IsParamonotone A) (hB : IsParamonotone B)
    (hcz : (zeroSet (fun x ↦ L.adjoint ⁻¹' A x) ∩ zeroSet (fun x ↦ B (L x))).Nonempty)
    (hsingle : IsAtMostSingleValued B) :
    dualSol A L B = {0} := by
  have ⟨hZ, _, h0K⟩ := primalSol_eq_inter_zeroSet_of_mem_dualSol hA hB hcz
  obtain ⟨z, hz⟩ := nonempty_traverseZ_iff.mpr h0K
  have hzZ : z ∈ primalSol A L B := traverseZ_subset_primalSol A L B 0 hz
  have hLz0 : (0 : Y) ∈ B (L z) := (hZ ▸ hzZ).2
  ext k
  simp only [mem_singleton_iff]
  refine ⟨fun hk ↦ ?_, fun hk ↦ hk ▸ h0K⟩
  have hk_trav : k ∈ traverseK A L B z := by rwa [traverseK_eq_dualSol hA hB hzZ]
  have hkB : k ∈ B (L z) := (mem_traverseK_iff.mp hk_trav).2
  exact hsingle (L z) hkB hLz0

/-- Under paramonotonicity and the common-zero condition, if $\mathrm{int}\,Z \neq \varnothing$,
then $K \subseteq \ker L^*$. -/
theorem dualSol_subset_ker_adjoint_of_interior_nonempty {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA : IsParamonotone A) (hB : IsParamonotone B)
    (hcz : (zeroSet (fun x ↦ L.adjoint ⁻¹' A x) ∩ zeroSet (fun x ↦ B (L x))).Nonempty)
    (hint : (interior (primalSol A L B)).Nonempty) :
    dualSol A L B ⊆ (LinearMap.ker L.adjoint.toLinearMap : Set Y) := by
  obtain ⟨x₀, hx₀⟩ := hint
  have hdiff_open : (0 : X) ∈ interior (primalSol A L B - primalSol A L B) := by
    obtain ⟨U, hUZ, hUopen, hx₀U⟩ := mem_interior.mp hx₀
    refine mem_interior.mpr ⟨(fun x ↦ x - x₀) '' U, fun w hw ↦ ?_, ?_,
      ⟨x₀, hx₀U, sub_self x₀⟩⟩
    · obtain ⟨u, hu, rfl⟩ := hw
      exact Set.sub_mem_sub (hUZ hu) (hUZ hx₀U)
    · have heq : (fun x : X ↦ x - x₀) '' U = (Homeomorph.subRight x₀) '' U := rfl
      rw [heq]
      exact (Homeomorph.subRight x₀).isOpen_image.mpr hUopen
  have hspan_Z : (span ℝ (primalSol A L B - primalSol A L B)).topologicalClosure = ⊤ := by
    have hsp : span ℝ (primalSol A L B - primalSol A L B) = ⊤ :=
      (span ℝ (primalSol A L B - primalSol A L B)).eq_top_of_nonempty_interior'
        ⟨0, (interior_mono subset_span) hdiff_open⟩
    rw [hsp]
    exact (isClosed_univ : IsClosed ((⊤ : Submodule ℝ X) : Set X)).submodule_topologicalClosure_eq
  have hdiff_ker := dualSol_diff_subset_ker_adjoint_of_span_eq_top hA hB hspan_Z
  have h0K : (0 : Y) ∈ dualSol A L B := zero_mem_dualSol_of_common_zeros hcz
  intro k hk
  have hk0 : k - 0 ∈ (LinearMap.ker L.adjoint.toLinearMap : Set Y) :=
    hdiff_ker (Set.sub_mem_sub hk h0K)
  simpa using hk0

end CommonZeroParamonotone

end Papers.arxiv_2412_11880
