module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Saravanakumar, M. Arun, "Towards a
   Unified Framework for Bioperations on $e^\star$-Open Sets in Topological Spaces",
   arXiv:2412.12554, https://arxiv.org/abs/2412.12554. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12554.Closures

/-!
# $(e^\star_{[\gamma,\gamma']}, e^\star_{[\beta,\beta']})$-Continuous and Closed Functions

This module formalizes Section 4 of Saravanakumar and Arun, *Towards a Unified Framework for
Bioperations on $e^\star$-Open Sets in Topological Spaces* (`arXiv:2412.12554`), introducing
$(e^\star_{[\gamma,\gamma']}, e^\star_{[\beta,\beta']})$-continuous functions and
$(e^\star_{[\gamma,\gamma']}, e^\star_{[\beta,\beta']})$-closed functions, establishing the
seven-property implication hierarchy, equivalence conditions,
induced topology continuity, composition stability, and closed-map
characterizations.

## Main declarations

- `Papers.arxiv_2412_12554.IsEStarBiContinuous`:
  $(e^\star_{[\gamma,\gamma']}, e^\star_{[\beta,\beta']})$-continuity of a map $f : X \to Y$.
- `Papers.arxiv_2412_12554.isEStarBiContinuous_implications`: Theorem 4.1
  establishing $(1) \Rightarrow (2) \Leftrightarrow (3) \Rightarrow (4) \Leftrightarrow (5)
  \Leftrightarrow (6) \Leftrightarrow (7)$.
- `Papers.arxiv_2412_12554.isEStarBiContinuous_tfae_of_isEStarOpenOp`,
  `isEStarBiContinuous_tfae_of_isEStarBiRegularSpace`: Corollary 4.1 giving full equivalence of
  all seven properties.
- `IsEStarBiContinuous.continuous_eStarBiopenTopology`: Remark 4.3 showing continuity with
  respect to the induced
  $e^\star_{[\gamma,\gamma']}$-open and $e^\star_{[\beta,\beta']}$-open topologies.
- `Papers.arxiv_2412_12554.IsEStarBiContinuous.comp`: composition of
  $(e^\star_{[\gamma,\gamma']}, e^\star_{[\beta,\beta']})$-continuous maps.
- `Papers.arxiv_2412_12554.IsEStarBiClosedMap`:
  $(e^\star_{[\gamma,\gamma']}, e^\star_{[\beta,\beta']})$-closed maps and their neighborhood and
  bijective-inverse characterizations.

## Source correspondence

- Source preprint: `main.tex` (`arXiv:2412.12554`, Section 4).
- Definition (Section 4): `IsEStarBiContinuous`.
- Theorem 4.1: `IsEStarBiContinuous.image_eStarBiPreClosure_subset`,
  `image_eStarBiPreClosure_subset_iff_preimage`, `isEStarBiclosed_preimage_of_eStarBiPreClosure`,
  `preimage_isEStarBiclosed_iff_image_eStarBiclosure`,
  `preimage_isEStarBiclosed_iff_preimage_isEStarBiopen`,
  `preimage_isEStarBiopen_iff_forall_exists`, `isEStarBiContinuous_implications`.
- Corollary 4.1: `isEStarBiContinuous_tfae_of_isEStarOpenOp`,
  `isEStarBiContinuous_tfae_of_isEStarBiRegularSpace`.
- Remark ($\beta, \beta' \in \{\mathrm{id}, X\}$): `isEStarBiContinuous_tfae_of_mem_idOp_univOp`.
- Remark 4.3: `IsEStarBiContinuous.continuous_eStarBiopenTopology`.
- Theorem (composition): `IsEStarBiContinuous.comp`.
- Definition and Propositions on $(e^\star_{[\gamma,\gamma']}, e^\star_{[\beta,\beta']})$-closed
  maps: `IsEStarBiClosedMap`, `IsEStarBiClosedMap.exists_isEStarBiopen_superset`,
  `IsEStarBiClosedMap.of_bijective_inv_isEStarBiContinuous`.

## Formalization Notes

- In Corollary 4.1, the first branch assumes $(Y, \sigma)$ is
  $e^\star_{[\beta,\beta']}$-regular and invokes Proposition 3.10 on $W \cap S$ for $e^\star$-open
  sets $W, S \subseteq Y$; as in Proposition 3.10, this holds whenever binary intersections of
  $e^\star$-open sets in $Y$ are $e^\star$-open
  (`isEStarBiContinuous_tfae_of_isEStarBiRegularSpace`), while the second branch
  (`isEStarBiContinuous_tfae_of_isEStarOpenOp`) holds unconditionally. See
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2412_12554

open Set TopologicalSpace

section BiContinuous

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A function $f : X \to Y$ is
**$(e^\star_{[\gamma,\gamma']}, e^\star_{[\beta,\beta']})$-continuous** if for every $x \in X$
and every pair of $e^\star$-open subsets $W, S \subseteq Y$ containing $f(x)$, there exist
$e^\star$-open subsets $U, V \subseteq X$ containing $x$ such that
$f(U^\gamma \cap V^{\gamma'}) \subseteq W^\beta \cap S^{\beta'}$. -/
def IsEStarBiContinuous (γ γ' : EStarOperation X) (β β' : EStarOperation Y)
    (f : X → Y) : Prop :=
  ∀ (x : X) (W S : Set Y), IsEStarOpen W → IsEStarOpen S → f x ∈ W → f x ∈ S →
    ∃ U V : Set X, IsEStarOpen U ∧ IsEStarOpen V ∧ x ∈ U ∧ x ∈ V ∧
      f '' (γ U ∩ γ' V) ⊆ β W ∩ β' S

/-- Explicit equational unfolding of `IsEStarBiContinuous`. -/
lemma isEStarBiContinuous_def (γ γ' : EStarOperation X) (β β' : EStarOperation Y)
    (f : X → Y) :
    IsEStarBiContinuous γ γ' β β' f =
      (∀ (x : X) (W S : Set Y), IsEStarOpen W → IsEStarOpen S → f x ∈ W → f x ∈ S →
        ∃ U V : Set X, IsEStarOpen U ∧ IsEStarOpen V ∧ x ∈ U ∧ x ∈ V ∧
          f '' (γ U ∩ γ' V) ⊆ β W ∩ β' S) :=
  rfl

/-- Unfolding characterization of `IsEStarBiContinuous`. -/
@[simp, grind =]
lemma isEStarBiContinuous_iff {γ γ' : EStarOperation X} {β β' : EStarOperation Y}
    {f : X → Y} :
    IsEStarBiContinuous γ γ' β β' f ↔
      ∀ (x : X) (W S : Set Y), IsEStarOpen W → IsEStarOpen S → f x ∈ W → f x ∈ S →
        ∃ U V : Set X, IsEStarOpen U ∧ IsEStarOpen V ∧ x ∈ U ∧ x ∈ V ∧
          f '' (γ U ∩ γ' V) ⊆ β W ∩ β' S :=
  Iff.rfl

/-- Theorem 4.1 (`\label{t4.1}`, $(1) \Rightarrow (2)$): If $f$ is
$(e^\star_{[\gamma,\gamma']}, e^\star_{[\beta,\beta']})$-continuous, then
$f(e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A)) \subseteq
e^\star\mathrm{Cl}_{[\beta,\beta']}(f(A))$ for every $A \subseteq X$. -/
theorem IsEStarBiContinuous.image_eStarBiPreClosure_subset {γ γ' : EStarOperation X}
    {β β' : EStarOperation Y} {f : X → Y} (hf : IsEStarBiContinuous γ γ' β β' f) (A : Set X) :
    f '' eStarBiPreClosure γ γ' A ⊆ eStarBiPreClosure β β' (f '' A) := by
  rintro _ ⟨x, hx, rfl⟩ W S hW hS hfxW hfxS
  obtain ⟨U, V, hU, hV, hxU, hxV, hsub⟩ := hf x W S hW hS hfxW hfxS
  obtain ⟨a, haUV, haA⟩ := hx U V hU hV hxU hxV
  exact ⟨f a, ⟨hsub (mem_image_of_mem f haUV), mem_image_of_mem f haA⟩⟩

/-- Theorem 4.1 (`\label{t4.1}`, $(2) \Leftrightarrow (3)$):
$f(e^\star\mathrm{Cl}_{[\gamma,\gamma']}(A)) \subseteq
e^\star\mathrm{Cl}_{[\beta,\beta']}(f(A))$ for all $A \subseteq X$ if and only if
$e^\star\mathrm{Cl}_{[\gamma,\gamma']}(f^{-1}(B)) \subseteq
f^{-1}(e^\star\mathrm{Cl}_{[\beta,\beta']}(B))$ for all $B \subseteq Y$. -/
theorem image_eStarBiPreClosure_subset_iff_preimage {γ γ' : EStarOperation X}
    {β β' : EStarOperation Y} (f : X → Y) :
    (∀ A : Set X, f '' eStarBiPreClosure γ γ' A ⊆ eStarBiPreClosure β β' (f '' A)) ↔
      (∀ B : Set Y, eStarBiPreClosure γ γ' (f ⁻¹' B) ⊆ f ⁻¹' eStarBiPreClosure β β' B) := by
  refine ⟨fun h B ↦ ?_, fun h A ↦ ?_⟩
  · exact image_subset_iff.mp
      ((h (f ⁻¹' B)).trans (eStarBiPreClosure_mono (image_preimage_subset f B)))
  · exact image_subset_iff.mpr
      ((eStarBiPreClosure_mono (subset_preimage_image f A)).trans (h (f '' A)))

/-- Theorem 4.1 (`\label{t4.1}`, $(3) \Rightarrow (4)$): If
$e^\star\mathrm{Cl}_{[\gamma,\gamma']}(f^{-1}(B)) \subseteq
f^{-1}(e^\star\mathrm{Cl}_{[\beta,\beta']}(B))$ for all $B \subseteq Y$, then the preimage of
every $e^\star_{[\beta,\beta']}$-closed set is $e^\star_{[\gamma,\gamma']}$-closed. -/
theorem isEStarBiclosed_preimage_of_eStarBiPreClosure {γ γ' : EStarOperation X}
    {β β' : EStarOperation Y} {f : X → Y}
    (h : ∀ B : Set Y, eStarBiPreClosure γ γ' (f ⁻¹' B) ⊆ f ⁻¹' eStarBiPreClosure β β' B)
    {B : Set Y} (hB : IsEStarBiclosed β β' B) :
    IsEStarBiclosed γ γ' (f ⁻¹' B) := by
  rw [← eStarBiPreClosure_eq_self_iff] at hB ⊢
  refine Subset.antisymm ?_ (subset_eStarBiPreClosure γ γ' (f ⁻¹' B))
  simpa only [hB] using h B

/-- Theorem 4.1 (`\label{t4.1}`, $(4) \Leftrightarrow (5)$): Preimages of
$e^\star_{[\beta,\beta']}$-closed sets are $e^\star_{[\gamma,\gamma']}$-closed if and only if
$f(e^\star_{[\gamma,\gamma']}\text{-}\mathrm{Cl}(A)) \subseteq
e^\star_{[\beta,\beta']}\text{-}\mathrm{Cl}(f(A))$ for all $A \subseteq X$. -/
theorem preimage_isEStarBiclosed_iff_image_eStarBiclosure {γ γ' : EStarOperation X}
    {β β' : EStarOperation Y} (f : X → Y) :
    (∀ B : Set Y, IsEStarBiclosed β β' B → IsEStarBiclosed γ γ' (f ⁻¹' B)) ↔
      (∀ A : Set X, f '' eStarBiclosure γ γ' A ⊆ eStarBiclosure β β' (f '' A)) := by
  refine ⟨fun h A ↦ image_subset_iff.mpr ?_, fun h B hB ↦ ?_⟩
  · refine eStarBiclosure_minimal ?_ (h _ isEStarBiclosed_eStarBiclosure)
    exact (subset_preimage_image f A).trans (preimage_mono subset_eStarBiclosure)
  · rw [← eStarBiclosure_eq_self_iff] at hB ⊢
    refine Subset.antisymm ?_ subset_eStarBiclosure
    have hsub : f '' eStarBiclosure γ γ' (f ⁻¹' B) ⊆ B :=
      (h (f ⁻¹' B)).trans ((eStarBiclosure_mono (image_preimage_subset f B)).trans hB.subset)
    exact image_subset_iff.mp hsub

/-- Theorem 4.1 (`\label{t4.1}`, $(4) \Leftrightarrow (6)$): Preimages of
$e^\star_{[\beta,\beta']}$-closed sets are $e^\star_{[\gamma,\gamma']}$-closed if and only if
preimages of $e^\star_{[\beta,\beta']}$-open sets are $e^\star_{[\gamma,\gamma']}$-open. -/
theorem preimage_isEStarBiclosed_iff_preimage_isEStarBiopen {γ γ' : EStarOperation X}
    {β β' : EStarOperation Y} (f : X → Y) :
    (∀ B : Set Y, IsEStarBiclosed β β' B → IsEStarBiclosed γ γ' (f ⁻¹' B)) ↔
      (∀ V : Set Y, IsEStarBiopen β β' V → IsEStarBiopen γ γ' (f ⁻¹' V)) := by
  refine ⟨fun h V hV ↦ ?_, fun h B hB ↦ ?_⟩
  · simpa only [isEStarBiclosed_iff, preimage_compl, compl_compl] using
      h Vᶜ (isEStarBiclosed_compl_iff.mpr hV)
  · simpa only [isEStarBiclosed_iff, preimage_compl, compl_compl] using h Bᶜ hB

/-- Theorem 4.1 (`\label{t4.1}`, $(6) \Leftrightarrow (7)$): Preimages of
$e^\star_{[\beta,\beta']}$-open sets are $e^\star_{[\gamma,\gamma']}$-open if and only if for
every $x \in X$ and $e^\star_{[\beta,\beta']}$-open $W \subseteq Y$ containing $f(x)$, there
exists an $e^\star_{[\gamma,\gamma']}$-open $U \subseteq X$ containing $x$ with
$f(U) \subseteq W$. -/
theorem preimage_isEStarBiopen_iff_forall_exists {γ γ' : EStarOperation X}
    {β β' : EStarOperation Y} (f : X → Y) :
    (∀ V : Set Y, IsEStarBiopen β β' V → IsEStarBiopen γ γ' (f ⁻¹' V)) ↔
      (∀ (x : X) (W : Set Y), IsEStarBiopen β β' W → f x ∈ W →
        ∃ U : Set X, IsEStarBiopen γ γ' U ∧ x ∈ U ∧ f '' U ⊆ W) := by
  refine ⟨fun h x W hW hfxW ↦ ⟨f ⁻¹' W, h W hW, hfxW, image_preimage_subset f W⟩, fun h V hV ↦ ?_⟩
  have hEq : f ⁻¹' V = ⋃₀ {U : Set X | IsEStarBiopen γ γ' U ∧ U ⊆ f ⁻¹' V} := by
    refine Subset.antisymm (fun x hx ↦ ?_) (sUnion_subset fun _ hU ↦ hU.2)
    obtain ⟨U, hU, hxU, hUV⟩ := h x V hV hx
    exact ⟨U, ⟨hU, image_subset_iff.mp hUV⟩, hxU⟩
  rw [hEq]
  exact IsEStarBiopen.sUnion fun _ hU ↦ hU.1

/-- Theorem 4.1: Full implication hierarchy
$(1) \Rightarrow (2) \Leftrightarrow (3) \Rightarrow (4) \Leftrightarrow (5) \Leftrightarrow (6)
\Leftrightarrow (7)$ for a function $f : X \to Y$. -/
theorem isEStarBiContinuous_implications (γ γ' : EStarOperation X) (β β' : EStarOperation Y)
    (f : X → Y) :
    (IsEStarBiContinuous γ γ' β β' f →
      ∀ A : Set X, f '' eStarBiPreClosure γ γ' A ⊆ eStarBiPreClosure β β' (f '' A)) ∧
    ((∀ A : Set X, f '' eStarBiPreClosure γ γ' A ⊆ eStarBiPreClosure β β' (f '' A)) ↔
      (∀ B : Set Y, eStarBiPreClosure γ γ' (f ⁻¹' B) ⊆ f ⁻¹' eStarBiPreClosure β β' B)) ∧
    ((∀ B : Set Y, eStarBiPreClosure γ γ' (f ⁻¹' B) ⊆ f ⁻¹' eStarBiPreClosure β β' B) →
      (∀ B : Set Y, IsEStarBiclosed β β' B → IsEStarBiclosed γ γ' (f ⁻¹' B))) ∧
    ((∀ B : Set Y, IsEStarBiclosed β β' B → IsEStarBiclosed γ γ' (f ⁻¹' B)) ↔
      (∀ A : Set X, f '' eStarBiclosure γ γ' A ⊆ eStarBiclosure β β' (f '' A))) ∧
    ((∀ B : Set Y, IsEStarBiclosed β β' B → IsEStarBiclosed γ γ' (f ⁻¹' B)) ↔
      (∀ V : Set Y, IsEStarBiopen β β' V → IsEStarBiopen γ γ' (f ⁻¹' V))) ∧
    ((∀ V : Set Y, IsEStarBiopen β β' V → IsEStarBiopen γ γ' (f ⁻¹' V)) ↔
      (∀ (x : X) (W : Set Y), IsEStarBiopen β β' W → f x ∈ W →
        ∃ U : Set X, IsEStarBiopen γ γ' U ∧ x ∈ U ∧ f '' U ⊆ W)) :=
  ⟨fun hf ↦ hf.image_eStarBiPreClosure_subset,
    image_eStarBiPreClosure_subset_iff_preimage f,
    fun h _ hB ↦ isEStarBiclosed_preimage_of_eStarBiPreClosure h hB,
    preimage_isEStarBiclosed_iff_image_eStarBiclosure f,
    preimage_isEStarBiclosed_iff_preimage_isEStarBiopen f,
    preimage_isEStarBiopen_iff_forall_exists f⟩

/-- Corollary 4.1 (`\label{c4.1}`, $e^\star$-open operations branch): If $\beta$ and $\beta'$ are
$e^\star$-open operations on $e^\star O(Y, \sigma)$, then all seven conditions of Theorem 4.1 are
equivalent. -/
theorem isEStarBiContinuous_tfae_of_isEStarOpenOp {γ γ' : EStarOperation X}
    {β β' : EStarOperation Y} (hβ : IsEStarOpenOp β) (hβ' : IsEStarOpenOp β') (f : X → Y) :
    [IsEStarBiContinuous γ γ' β β' f,
      ∀ A : Set X, f '' eStarBiPreClosure γ γ' A ⊆ eStarBiPreClosure β β' (f '' A),
      ∀ B : Set Y, eStarBiPreClosure γ γ' (f ⁻¹' B) ⊆ f ⁻¹' eStarBiPreClosure β β' B,
      ∀ B : Set Y, IsEStarBiclosed β β' B → IsEStarBiclosed γ γ' (f ⁻¹' B),
      ∀ A : Set X, f '' eStarBiclosure γ γ' A ⊆ eStarBiclosure β β' (f '' A),
      ∀ V : Set Y, IsEStarBiopen β β' V → IsEStarBiopen γ γ' (f ⁻¹' V),
      ∀ (x : X) (W : Set Y), IsEStarBiopen β β' W → f x ∈ W →
        ∃ U : Set X, IsEStarBiopen γ γ' U ∧ x ∈ U ∧ f '' U ⊆ W].TFAE := by
  tfae_have 1 → 2 := fun hf ↦ hf.image_eStarBiPreClosure_subset
  tfae_have 2 ↔ 3 := image_eStarBiPreClosure_subset_iff_preimage f
  tfae_have 3 → 4 := fun h _ hB ↦ isEStarBiclosed_preimage_of_eStarBiPreClosure h hB
  tfae_have 4 ↔ 5 := preimage_isEStarBiclosed_iff_image_eStarBiclosure f
  tfae_have 4 ↔ 6 := preimage_isEStarBiclosed_iff_preimage_isEStarBiopen f
  tfae_have 6 ↔ 7 := preimage_isEStarBiopen_iff_forall_exists f
  tfae_have 6 → 1 := by
    intro h6 x W S hW hS hfxW hfxS
    obtain ⟨A, hAopen, hfxA, hAsub⟩ := hβ (f x) W hW hfxW
    obtain ⟨B, hBopen, hfxB, hBsub⟩ := hβ' (f x) S hS hfxS
    have hAB : IsEStarBiopen β β' (A ∩ B) := hAopen.inter_isEStarBiopen hBopen
    obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := h6 (A ∩ B) hAB x ⟨hfxA, hfxB⟩
    refine ⟨U, V, hU, hV, hxU, hxV, ?_⟩
    exact (image_subset_iff.mpr hUV).trans (inter_subset_inter hAsub hBsub)
  tfae_finish

/-- Corollary 4.1 (`\label{c4.1}`, $e^\star_{[\beta,\beta']}$-regular target branch): When
$(Y, \sigma)$ is $e^\star_{[\beta,\beta']}$-regular and binary intersections of $e^\star$-open
subsets of $Y$ are $e^\star$-open, all seven conditions of Theorem 4.1 are equivalent. -/
theorem isEStarBiContinuous_tfae_of_isEStarBiRegularSpace {γ γ' : EStarOperation X}
    {β β' : EStarOperation Y} (hreg : IsEStarBiRegularSpace β β')
    (hinter : ∀ W S : Set Y, IsEStarOpen W → IsEStarOpen S → IsEStarOpen (W ∩ S))
    (f : X → Y) :
    [IsEStarBiContinuous γ γ' β β' f,
      ∀ A : Set X, f '' eStarBiPreClosure γ γ' A ⊆ eStarBiPreClosure β β' (f '' A),
      ∀ B : Set Y, eStarBiPreClosure γ γ' (f ⁻¹' B) ⊆ f ⁻¹' eStarBiPreClosure β β' B,
      ∀ B : Set Y, IsEStarBiclosed β β' B → IsEStarBiclosed γ γ' (f ⁻¹' B),
      ∀ A : Set X, f '' eStarBiclosure γ γ' A ⊆ eStarBiclosure β β' (f '' A),
      ∀ V : Set Y, IsEStarBiopen β β' V → IsEStarBiopen γ γ' (f ⁻¹' V),
      ∀ (x : X) (W : Set Y), IsEStarBiopen β β' W → f x ∈ W →
        ∃ U : Set X, IsEStarBiopen γ γ' U ∧ x ∈ U ∧ f '' U ⊆ W].TFAE := by
  tfae_have 1 → 2 := fun hf ↦ hf.image_eStarBiPreClosure_subset
  tfae_have 2 ↔ 3 := image_eStarBiPreClosure_subset_iff_preimage f
  tfae_have 3 → 4 := fun h _ hB ↦ isEStarBiclosed_preimage_of_eStarBiPreClosure h hB
  tfae_have 4 ↔ 5 := preimage_isEStarBiclosed_iff_image_eStarBiclosure f
  tfae_have 4 ↔ 6 := preimage_isEStarBiclosed_iff_preimage_isEStarBiopen f
  tfae_have 6 ↔ 7 := preimage_isEStarBiopen_iff_forall_exists f
  tfae_have 6 → 1 := by
    intro h6 x W S hW hS hfxW hfxS
    have hWS : IsEStarBiopen β β' (W ∩ S) :=
      isEStarBiRegularSpace_iff_subset.mp hreg (hinter W S hW hS)
    obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := h6 (W ∩ S) hWS x ⟨hfxW, hfxS⟩
    refine ⟨U, V, hU, hV, hxU, hxV, ?_⟩
    exact (image_subset_iff.mpr hUV).trans
      (inter_subset_inter (β.subset_apply hW) (β'.subset_apply hS))
  tfae_finish

/-- Remark following Corollary 4.1: When $\beta, \beta' \in \{\mathrm{id}, X\}$, both are
$e^\star$-open operations and hence all seven conditions of Theorem 4.1 are equivalent. -/
theorem isEStarBiContinuous_tfae_of_mem_idOp_univOp {γ γ' : EStarOperation X}
    {β β' : EStarOperation Y}
    (hβ : β = EStarOperation.idOp ∨ β = EStarOperation.univOp)
    (hβ' : β' = EStarOperation.idOp ∨ β' = EStarOperation.univOp) (f : X → Y) :
    [IsEStarBiContinuous γ γ' β β' f,
      ∀ A : Set X, f '' eStarBiPreClosure γ γ' A ⊆ eStarBiPreClosure β β' (f '' A),
      ∀ B : Set Y, eStarBiPreClosure γ γ' (f ⁻¹' B) ⊆ f ⁻¹' eStarBiPreClosure β β' B,
      ∀ B : Set Y, IsEStarBiclosed β β' B → IsEStarBiclosed γ γ' (f ⁻¹' B),
      ∀ A : Set X, f '' eStarBiclosure γ γ' A ⊆ eStarBiclosure β β' (f '' A),
      ∀ V : Set Y, IsEStarBiopen β β' V → IsEStarBiopen γ γ' (f ⁻¹' V),
      ∀ (x : X) (W : Set Y), IsEStarBiopen β β' W → f x ∈ W →
        ∃ U : Set X, IsEStarBiopen γ γ' U ∧ x ∈ U ∧ f '' U ⊆ W].TFAE := by
  have hβ_open : IsEStarOpenOp β := by
    rcases hβ with rfl | rfl
    · exact isEStarOpenOp_idOp
    · exact isEStarOpenOp_univOp
  have hβ'_open : IsEStarOpenOp β' := by
    rcases hβ' with rfl | rfl
    · exact isEStarOpenOp_idOp
    · exact isEStarOpenOp_univOp
  exact isEStarBiContinuous_tfae_of_isEStarOpenOp hβ_open hβ'_open f

/-- Remark 4.3: When $\gamma, \gamma'$ and $\beta, \beta'$ are $e^\star$-regular
operations, every $(e^\star_{[\gamma,\gamma']}, e^\star_{[\beta,\beta']})$-continuous map
$f : X \to Y$ is continuous as a map between the induced topologies
$(X, e^\star O(X, \tau)_{[\gamma,\gamma']}) \to (Y, e^\star O(Y, \sigma)_{[\beta,\beta']})$. -/
theorem IsEStarBiContinuous.continuous_eStarBiopenTopology {γ γ' : EStarOperation X}
    {β β' : EStarOperation Y} (hγ : IsEStarRegularOp γ) (hγ' : IsEStarRegularOp γ')
    (hβ : IsEStarRegularOp β) (hβ' : IsEStarRegularOp β') {f : X → Y}
    (hf : IsEStarBiContinuous γ γ' β β' f) :
    @Continuous X Y (eStarBiopenTopology hγ hγ') (eStarBiopenTopology hβ hβ') f := by
  rw [continuous_def]
  intro V hV
  rw [isOpen_eStarBiopenTopology_iff] at hV ⊢
  have h4 : ∀ B : Set Y, IsEStarBiclosed β β' B → IsEStarBiclosed γ γ' (f ⁻¹' B) :=
    fun _ hB ↦ isEStarBiclosed_preimage_of_eStarBiPreClosure
      ((image_eStarBiPreClosure_subset_iff_preimage f).mp hf.image_eStarBiPreClosure_subset) hB
  exact (preimage_isEStarBiclosed_iff_preimage_isEStarBiopen f).mp h4 V hV

end BiContinuous

section Composition

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Composition theorem (Section 4): If $f : X \to Y$ is
$(e^\star_{[\gamma,\gamma']}, e^\star_{[\beta,\beta']})$-continuous and $g : Y \to Z$ is
$(e^\star_{[\beta,\beta']}, e^\star_{[\delta,\delta']})$-continuous, then $g \circ f : X \to Z$ is
$(e^\star_{[\gamma,\gamma']}, e^\star_{[\delta,\delta']})$-continuous. -/
theorem IsEStarBiContinuous.comp {γ γ' : EStarOperation X} {β β' : EStarOperation Y}
    {δ δ' : EStarOperation Z} {g : Y → Z} {f : X → Y}
    (hg : IsEStarBiContinuous β β' δ δ' g) (hf : IsEStarBiContinuous γ γ' β β' f) :
    IsEStarBiContinuous γ γ' δ δ' (g ∘ f) := by
  intro x K L hK hL hgfxK hgfxL
  obtain ⟨W, S, hW, hS, hfxW, hfxS, hgsub⟩ := hg (f x) K L hK hL hgfxK hgfxL
  obtain ⟨U, V, hU, hV, hxU, hxV, hfsub⟩ := hf x W S hW hS hfxW hfxS
  refine ⟨U, V, hU, hV, hxU, hxV, ?_⟩
  rw [image_comp]
  exact (image_mono hfsub).trans hgsub

end Composition

section BiClosedMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A function $f : X \to Y$ is **$(e^\star_{[\gamma,\gamma']}, e^\star_{[\beta,\beta']})$-closed**
if $f(A)$ is $e^\star_{[\beta,\beta']}$-closed in $Y$ for every
$e^\star_{[\gamma,\gamma']}$-closed subset $A \subseteq X$. -/
def IsEStarBiClosedMap (γ γ' : EStarOperation X) (β β' : EStarOperation Y)
    (f : X → Y) : Prop :=
  ∀ A : Set X, IsEStarBiclosed γ γ' A → IsEStarBiclosed β β' (f '' A)

/-- Explicit equational unfolding of `IsEStarBiClosedMap`. -/
lemma isEStarBiClosedMap_def (γ γ' : EStarOperation X) (β β' : EStarOperation Y)
    (f : X → Y) :
    IsEStarBiClosedMap γ γ' β β' f =
      (∀ A : Set X, IsEStarBiclosed γ γ' A → IsEStarBiclosed β β' (f '' A)) :=
  rfl

/-- Unfolding characterization of `IsEStarBiClosedMap`. -/
@[simp, grind =]
lemma isEStarBiClosedMap_iff {γ γ' : EStarOperation X} {β β' : EStarOperation Y}
    {f : X → Y} :
    IsEStarBiClosedMap γ γ' β β' f ↔
      ∀ A : Set X, IsEStarBiclosed γ γ' A → IsEStarBiclosed β β' (f '' A) :=
  Iff.rfl

/-- Proposition (Section 4): If $f : X \to Y$ is
$(e^\star_{[\gamma,\gamma']}, e^\star_{[\beta,\beta']})$-closed, then for every subset
$B \subseteq Y$ and every $e^\star_{[\gamma,\gamma']}$-open subset $U \subseteq X$ containing
$f^{-1}(B)$, there exists an $e^\star_{[\beta,\beta']}$-open subset $V \subseteq Y$ such that
$B \subseteq V$ and $f^{-1}(V) \subseteq U$. -/
theorem IsEStarBiClosedMap.exists_isEStarBiopen_superset {γ γ' : EStarOperation X}
    {β β' : EStarOperation Y} {f : X → Y} (hf : IsEStarBiClosedMap γ γ' β β' f)
    {B : Set Y} {U : Set X} (hU : IsEStarBiopen γ γ' U) (hBU : f ⁻¹' B ⊆ U) :
    ∃ V : Set Y, IsEStarBiopen β β' V ∧ B ⊆ V ∧ f ⁻¹' V ⊆ U := by
  refine ⟨(f '' Uᶜ)ᶜ, hf Uᶜ (isEStarBiclosed_compl_iff.mpr hU), ?_, ?_⟩
  · rintro y hyB ⟨x, hxUc, rfl⟩
    exact hxUc (hBU hyB)
  · intro x hx
    by_contra hxUc
    exact hx (mem_image_of_mem f hxUc)

/-- Proposition (Section 4): If $f : X \to Y$ is bijective and its inverse $g : Y \to X$ is
$(e^\star_{[\beta,\beta']}, e^\star_{[\gamma,\gamma']})$-continuous, then $f$ is
$(e^\star_{[\gamma,\gamma']}, e^\star_{[\beta,\beta']})$-closed. -/
theorem IsEStarBiClosedMap.of_bijective_inv_isEStarBiContinuous {γ γ' : EStarOperation X}
    {β β' : EStarOperation Y} {f : X → Y} {g : Y → X}
    (hleft : Function.LeftInverse g f) (hright : Function.RightInverse g f)
    (hg : IsEStarBiContinuous β β' γ γ' g) :
    IsEStarBiClosedMap γ γ' β β' f := by
  intro A hA
  have himg : f '' A = g ⁻¹' A := by
    ext y
    simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨x, hxA, hxy⟩ ↦ by rw [← hxy, hleft x]; exact hxA,
      fun hgyA ↦ ⟨g y, hgyA, hright y⟩⟩
  rw [himg]
  exact isEStarBiclosed_preimage_of_eStarBiPreClosure
    ((image_eStarBiPreClosure_subset_iff_preimage g).mp hg.image_eStarBiPreClosure_subset) hA

end BiClosedMap

end Papers.arxiv_2412_12554
