module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AliReza Olfati and Eliza Wajch,
   "Characterizations of $\mathbb{N}$-compactness and realcompactness via ultrafilters in the
   absence of the axiom of choice", arXiv:2408.01461 (v1), https://arxiv.org/abs/2408.01461.
   Original paper copyright (c) 2024 AliReza Olfati and Eliza Wajch, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2408_01461.SetFamilies

/-!
# Extensions of Spaces, Hewitt $\mathbf{E}$-Compact Extensions, and Remainder Characterizations

This module formalizes Section 2 of Olfati and Wajch (`arXiv:2408.01461v1`), developing the theory
of topological extensions, evaluation embeddings $e_F : X \to E^F$, the Hewitt
$\mathbf{E}$-compact extension $v_{\mathbf{E}}\mathbf{X}$, closed-map criteria, stability of
$\mathbf{E}$-compactness under intersections and continuous preimages, and characterizations of
$\mathbb{N}$-compactness and realcompactness via $v_{\mathbb{N}(\infty)}\mathbf{X}$ and
$v_{\mathbb{R}(\infty)}\mathbf{X}$.

## Main declarations

- `SpaceExtension`, `SpaceExtension.Dominates`, `SpaceExtension.Equiv`,
  `SpaceExtension.equiv_iff_dominates_and_dominates`, `SpaceExtension.IsHewittECompactExtension`
- `evalMap`, `embeddingFamilies`, `genExtensionCarrier`, `genExtension`,
  `isECompletelyRegular_iff_univ_mem_embeddingFamilies`
- `continuousMap_eq_of_eqOn_dense`, `isECompact_tfae`, `hewittECompactExtension`,
  `hewittECompactExtension_isHewittECompactExtension`,
  `hewittECompactExtension_equiv_of_isHewittECompactExtension`,
  `IsHewittECompactExtension.existsUnique_continuousMap_of_isECompact`,
  `isECompact_iff_isClosedMap_evalMap`
- `IsECompact.iInter`, `IsECompact.preimage`,
  `isNCompactSpace_iff_forall_notMem_range_exists_eq_infty`,
  `isRealcompactSpace_iff_forall_notMem_range_exists_eq_infty`

## Source correspondence

- `main.tex` (`\label{s2:d2}`, `\label{s2:r3}`, `\label{s2:d4}`,
  `\label{s2:d5}`, `\label{s2:r6}`, `\label{s2:p7}`):
  `SpaceExtension`, `SpaceExtension.Dominates`, `SpaceExtension.Equiv`,
  `SpaceExtension.equiv_iff_dominates_and_dominates`, `SpaceExtension.IsHewittECompactExtension`,
  `evalMap`, `embeddingFamilies`, `genExtensionCarrier`, `genExtension`,
  `isECompletelyRegular_iff_univ_mem_embeddingFamilies`, `SpaceExtension.continuousMap_ext`,
  `continuousMap_eq_of_eqOn_dense`.
- `\label{s2:t8}`, `\label{s2:t9}`, `\label{s2:r10}`, `\label{s2:t12}`: `isECompact_tfae`,
  `hewittECompactExtension`, `hewittECompactExtension_isHewittECompactExtension`,
  `hewittECompactExtension_equiv_of_isHewittECompactExtension`,
  `IsHewittECompactExtension.existsUnique_continuousMap_of_isECompact`,
  `isECompact_iff_isClosedMap_evalMap`.
- `\label{s2:d13}`, `\label{s2:p14}`, `\label{s2:p15}`, `\label{s2:t16}`, `\label{s2:t17}`:
  `OnePoint` (Alexandroff compactification), `IsECompact.iInter`, `IsECompact.preimage`,
  `isNCompactSpace_onePoint_nat`, `isECompact_real_onePoint_real`,
  `isNCompactSpace_iff_forall_notMem_range_exists_eq_infty`,
  `isRealcompactSpace_iff_forall_notMem_range_exists_eq_infty`.
-/

@[expose] public section

namespace Papers.arxiv_2408_01461

open Filter Function Set Topology TopologicalSpace
open scoped OnePoint Papers.arxiv_2408_01461

universe u v w w₁ w₂ w₃

/-! ### 1. Topological extensions and Hewitt $\mathbf{E}$-compact extensions -/

/-- A bundled *extension* $\langle \mathbf{Y}, h \rangle$ of $X : \mathrm{Type}\ u$ with carrier
$Y : \mathrm{Type}\ w$, where $h : X \to Y$ is a dense topological embedding. -/
structure SpaceExtension.{w', u'} (X : Type u') [TopologicalSpace X] : Type (max u' (w' + 1)) where
  /-- The underlying topological space of the extension. -/
  carrier : Type w'
  /-- Topological space structure on `carrier`. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The dense homeomorphic embedding of `X` into `carrier`. -/
  emb : X → carrier
  /-- Proof that `emb` is a dense topological embedding. -/
  isDenseEmbedding_emb : IsDenseEmbedding emb

namespace SpaceExtension

section Basic

variable {X : Type u} [TopologicalSpace X]

/-- The topology on `ext.carrier` as a type class instance. -/
instance instTopologicalSpace (ext : SpaceExtension.{w} X) : TopologicalSpace ext.carrier :=
  ext.topologicalSpace

/-- The embedding of a `SpaceExtension` is a topological embedding. -/
protected theorem isEmbedding (ext : SpaceExtension.{w} X) : IsEmbedding ext.emb :=
  ext.isDenseEmbedding_emb.isEmbedding

/-- The embedding of a `SpaceExtension` is continuous. -/
@[continuity, fun_prop]
protected theorem continuous_emb (ext : SpaceExtension.{w} X) : Continuous ext.emb :=
  ext.isEmbedding.continuous

/-- The embedding of a `SpaceExtension` is injective. -/
protected theorem injective_emb (ext : SpaceExtension.{w} X) : Function.Injective ext.emb :=
  ext.isDenseEmbedding_emb.injective

/-- The embedding of a `SpaceExtension` has dense range. -/
protected theorem denseRange_emb (ext : SpaceExtension.{w} X) : DenseRange ext.emb :=
  ext.isDenseEmbedding_emb.dense

variable (X) in
/-- Trivial identity extension $\langle \mathbf{X}, \mathrm{id}_X \rangle$ of $X$. -/
def refl : SpaceExtension.{u} X where
  carrier := X
  emb := id
  isDenseEmbedding_emb := IsDenseEmbedding.id

/-- Two continuous maps from `ext.carrier` into a Hausdorff space `Z` agreeing along `ext.emb` are
equal. -/
theorem continuousMap_ext (ext : SpaceExtension.{w} X) {Z : Type v} [TopologicalSpace Z]
    [T2Space Z] {f g : C(ext.carrier, Z)}
    (h : ∀ x : X, f (ext.emb x) = g (ext.emb x)) : f = g := by
  refine ContinuousMap.ext
    (congrFun (Continuous.ext_on ext.denseRange_emb f.continuous g.continuous ?_))
  rintro _ ⟨x, rfl⟩; exact h x

end Basic

section DominanceAndEquiv

variable {X : Type u} [TopologicalSpace X]

/-- Extension dominance $\langle \mathbf{Y}_1, h_1 \rangle \le \langle \mathbf{Y}_2, h_2 \rangle$:
there exists a continuous surjection $f : Y_2 \to Y_1$ such that $f \circ h_2 = h_1$. -/
def Dominates (e₁ : SpaceExtension.{w₁} X) (e₂ : SpaceExtension.{w₂} X) : Prop :=
  ∃ f : e₂.carrier → e₁.carrier, Continuous f ∧ Function.Surjective f ∧ f ∘ e₂.emb = e₁.emb
theorem dominates_def (e₁ : SpaceExtension.{w₁} X) (e₂ : SpaceExtension.{w₂} X) :
    e₁.Dominates e₂ = ∃ f : e₂.carrier → e₁.carrier,
      Continuous f ∧ Function.Surjective f ∧ f ∘ e₂.emb = e₁.emb := rfl
@[simp, grind =] theorem dominates_iff {e₁ : SpaceExtension.{w₁} X} {e₂ : SpaceExtension.{w₂} X} :
    e₁.Dominates e₂ ↔ ∃ f : e₂.carrier → e₁.carrier,
      Continuous f ∧ Function.Surjective f ∧ f ∘ e₂.emb = e₁.emb := Iff.rfl

/-- Preorder `≤` on `SpaceExtension.{w} X` induced by `SpaceExtension.Dominates`. -/
scoped instance instPreorder : Preorder (SpaceExtension.{w} X) where
  le := Dominates
  le_refl _ := ⟨id, continuous_id, surjective_id, rfl⟩
  le_trans _ _ _ := fun ⟨f, hfc, hfs, hf⟩ ⟨g, hgc, hgs, hg⟩ ↦
    ⟨f ∘ g, hfc.comp hgc, hfs.comp hgs, by rw [Function.comp_assoc, hg, hf]⟩

/-- Equivalence of extensions $\langle \mathbf{Y}_1, h_1 \rangle \approx \langle \mathbf{Y}_2, h_2
\rangle$: there exists a homeomorphism $h : Y_1 \simeq_t Y_2$ such that $h \circ h_1 = h_2$. -/
def Equiv (e₁ : SpaceExtension.{w₁} X) (e₂ : SpaceExtension.{w₂} X) : Prop :=
  ∃ h : e₁.carrier ≃ₜ e₂.carrier, h ∘ e₁.emb = e₂.emb
theorem equiv_def (e₁ : SpaceExtension.{w₁} X) (e₂ : SpaceExtension.{w₂} X) :
    e₁.Equiv e₂ = ∃ h : e₁.carrier ≃ₜ e₂.carrier, h ∘ e₁.emb = e₂.emb := rfl
@[simp, grind =] theorem equiv_iff {e₁ : SpaceExtension.{w₁} X} {e₂ : SpaceExtension.{w₂} X} :
    e₁.Equiv e₂ ↔ ∃ h : e₁.carrier ≃ₜ e₂.carrier, h ∘ e₁.emb = e₂.emb := Iff.rfl

/-- Reflexivity of `SpaceExtension.Equiv`. -/
theorem Equiv.refl (e : SpaceExtension.{w} X) : e.Equiv e := ⟨Homeomorph.refl e.carrier, rfl⟩

/-- Symmetry of `SpaceExtension.Equiv`. -/
theorem Equiv.symm {e₁ : SpaceExtension.{w₁} X} {e₂ : SpaceExtension.{w₂} X}
    (h : e₁.Equiv e₂) : e₂.Equiv e₁ :=
  let ⟨φ, hφ⟩ := h; ⟨φ.symm, funext fun x ↦ φ.symm_apply_eq.mpr (congrFun hφ x).symm⟩

/-- Transitivity of `SpaceExtension.Equiv`. -/
theorem Equiv.trans {e₁ : SpaceExtension.{w₁} X} {e₂ : SpaceExtension.{w₂} X}
    {e₃ : SpaceExtension.{w₃} X} (h₁₂ : e₁.Equiv e₂) (h₂₃ : e₂.Equiv e₃) : e₁.Equiv e₃ := by
  rcases h₁₂ with ⟨φ, hφ⟩; rcases h₂₃ with ⟨ψ, hψ⟩
  exact ⟨φ.trans ψ, funext fun x ↦ by simp [← congrFun hφ x, ← congrFun hψ x]⟩

/-- For Hausdorff extensions $e_1, e_2$ of $X$, $e_1 \approx e_2$ iff $e_1 \le e_2$ and
$e_2 \le e_1$. -/
theorem equiv_iff_dominates_and_dominates {e₁ : SpaceExtension.{w₁} X}
    {e₂ : SpaceExtension.{w₂} X} [T2Space e₁.carrier] [T2Space e₂.carrier] :
    e₁.Equiv e₂ ↔ e₁.Dominates e₂ ∧ e₂.Dominates e₁ := by
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨⟨h.symm, h.symm.continuous, h.symm.surjective,
    funext fun x ↦ h.symm_apply_eq.mpr (congrFun hh x).symm⟩,
    ⟨h, h.continuous, h.surjective, hh⟩⟩, fun ⟨⟨f, hfc, _, hf⟩, ⟨g, hgc, _, hg⟩⟩ ↦ ?_⟩
  have hfg : f ∘ g = id := Continuous.ext_on e₁.denseRange_emb (hfc.comp hgc) continuous_id <| by
    rintro _ ⟨x, rfl⟩; change f (g (e₁.emb x)) = e₁.emb x
    rw [show g (e₁.emb x) = e₂.emb x from congrFun hg x,
      show f (e₂.emb x) = e₁.emb x from congrFun hf x]
  have hgf : g ∘ f = id := Continuous.ext_on e₂.denseRange_emb (hgc.comp hfc) continuous_id <| by
    rintro _ ⟨x, rfl⟩; change g (f (e₂.emb x)) = e₂.emb x
    rw [show f (e₂.emb x) = e₁.emb x from congrFun hf x,
      show g (e₁.emb x) = e₂.emb x from congrFun hg x]
  exact ⟨Homeomorph.mk ⟨g, f, congrFun hfg, congrFun hgf⟩ hgc hfc, hg⟩

/-- An extension `ext` of `X` is a *Hewitt $\mathbf{E}$-compact extension* of `X` if `ext.carrier`
is $\mathbf{E}$-compact and every $f \in C(X, E)$ extends continuously along `ext.emb`. -/
def IsHewittECompactExtension (E : Type v) [TopologicalSpace E]
    (ext : SpaceExtension.{w} X) : Prop :=
  IsECompact E ext.carrier ∧
    ∀ f : C(X, E), ∃ ftilde : C(ext.carrier, E), ∀ x : X, ftilde (ext.emb x) = f x
theorem isHewittECompactExtension_def (E : Type v) [TopologicalSpace E]
    (ext : SpaceExtension.{w} X) :
    ext.IsHewittECompactExtension E =
      (IsECompact E ext.carrier ∧
        ∀ f : C(X, E), ∃ ftilde : C(ext.carrier, E), ∀ x : X, ftilde (ext.emb x) = f x) := rfl
@[simp, grind =] theorem isHewittECompactExtension_iff {E : Type v} [TopologicalSpace E]
    {ext : SpaceExtension.{w} X} :
    ext.IsHewittECompactExtension E ↔
      IsECompact E ext.carrier ∧
        ∀ f : C(X, E), ∃ ftilde : C(ext.carrier, E), ∀ x : X, ftilde (ext.emb x) = f x := Iff.rfl

/-- When $E$ is Hausdorff, the continuous extension in a Hewitt $\mathbf{E}$-compact extension is
unique. -/
theorem IsHewittECompactExtension.existsUnique_extension {E : Type v} [TopologicalSpace E]
    [T2Space E] {ext : SpaceExtension.{w} X} (hext : ext.IsHewittECompactExtension E)
    (f : C(X, E)) : ∃! ftilde : C(ext.carrier, E), ∀ x : X, ftilde (ext.emb x) = f x := by
  obtain ⟨ftilde, hf⟩ := hext.2 f
  exact ⟨ftilde, hf, fun g hg ↦ ext.continuousMap_ext fun x ↦ (hg x).trans (hf x).symm⟩

end DominanceAndEquiv

end SpaceExtension

/-! ### 2. Evaluation embeddings, Hewitt $\mathbf{E}$-compactifications, and Theorems 2.8--2.12 -/

/-- Two continuous maps into a Hausdorff space $Y$ agreeing on a dense subset $D \subseteq X$ are
equal. -/
theorem continuousMap_eq_of_eqOn_dense {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {D : Set X} (hD : Dense D)
    {f g : C(X, Y)} (h : EqOn f g D) : f = g :=
  ContinuousMap.ext (congrFun (Continuous.ext_on hD f.continuous g.continuous h))

section EvaluationEmbeddings

/-- The *evaluation map* $e_F : X \to E^F$ sending $x \in X$ and $f \in F$ to $f(x)$. -/
def evalMap {X : Type u} {E : Type v} [TopologicalSpace X] [TopologicalSpace E]
    (F : Set C(X, E)) (x : X) (f : ↥F) : E := f.1 x
theorem evalMap_def {X : Type u} {E : Type v} [TopologicalSpace X] [TopologicalSpace E]
    (F : Set C(X, E)) : evalMap F = fun x (f : ↥F) ↦ f.1 x := rfl
@[simp, grind =] theorem evalMap_apply {X : Type u} {E : Type v}
    [TopologicalSpace X] [TopologicalSpace E] (F : Set C(X, E)) (x : X) (f : ↥F) :
    evalMap F x f = f.1 x := rfl

/-- The evaluation map `evalMap F : X → (↥F → E)` is continuous for every `F ⊆ C(X, E)`. -/
@[continuity, fun_prop]
theorem continuous_evalMap {X : Type u} {E : Type v} [TopologicalSpace X] [TopologicalSpace E]
    (F : Set C(X, E)) : Continuous (evalMap F) := continuous_pi fun f ↦ f.1.continuous

/-- The collection $\mathcal{E}(\mathbf{X}, \mathbf{E})$ of all families $F \subseteq C(X, E)$ for
which the evaluation map $e_F : X \to E^F$ is a homeomorphic embedding. -/
def embeddingFamilies (X : Type u) (E : Type v) [TopologicalSpace X] [TopologicalSpace E] :
    Set (Set C(X, E)) := {F : Set C(X, E) | IsEmbedding (evalMap F)}
theorem embeddingFamilies_def (X : Type u) (E : Type v) [TopologicalSpace X]
    [TopologicalSpace E] : embeddingFamilies X E = {F : Set C(X, E) | IsEmbedding (evalMap F)} :=
  rfl
@[simp, grind =] theorem mem_embeddingFamilies_iff {X : Type u} {E : Type v}
    [TopologicalSpace X] [TopologicalSpace E] {F : Set C(X, E)} :
    F ∈ embeddingFamilies X E ↔ IsEmbedding (evalMap F) := Iff.rfl

/-- Upward closure of `embeddingFamilies X E`: any superset $G \supseteq F$ of an embedding family
$F \in \mathcal{E}(\mathbf{X}, \mathbf{E})$ belongs to $\mathcal{E}(\mathbf{X}, \mathbf{E})$. -/
theorem mem_embeddingFamilies_of_subset {X : Type u} {E : Type v} [TopologicalSpace X]
    [TopologicalSpace E] {F G : Set C(X, E)} (hF : F ∈ embeddingFamilies X E) (hFG : F ⊆ G) :
    G ∈ embeddingFamilies X E := by
  let proj : (↥G → E) → (↥F → E) := fun p f ↦ p ⟨f.1, hFG f.2⟩
  have hproj : Continuous proj := continuous_pi fun f ↦ continuous_apply (⟨f.1, hFG f.2⟩ : ↥G)
  have hcomp : proj ∘ evalMap G = evalMap F := rfl
  exact ⟨IsInducing.of_comp (continuous_evalMap G) hproj (hcomp ▸ hF.isInducing),
    fun x y hxy ↦ hF.injective (by rw [← hcomp]; exact congrArg proj hxy)⟩

/-- The underlying subspace $\mathrm{cl}_{E^F}(e_F[X]) \subseteq E^F$ of the evaluation extension
generated by $F \subseteq C(X, E)$. -/
def genExtensionCarrier {X : Type u} {E : Type v} [TopologicalSpace X] [TopologicalSpace E]
    (F : Set C(X, E)) : Set (↥F → E) := closure (range (evalMap F))
theorem genExtensionCarrier_def {X : Type u} {E : Type v} [TopologicalSpace X]
    [TopologicalSpace E] (F : Set C(X, E)) :
    genExtensionCarrier F = closure (range (evalMap F)) := rfl
@[simp, grind =] theorem mem_genExtensionCarrier_iff {X : Type u} {E : Type v}
    [TopologicalSpace X] [TopologicalSpace E] {F : Set C(X, E)} {p : ↥F → E} :
    p ∈ genExtensionCarrier F ↔ p ∈ closure (range (evalMap F)) := Iff.rfl

/-- Every evaluation point `evalMap F x` lies in `genExtensionCarrier F`. -/
theorem evalMap_mem_genExtensionCarrier {X : Type u} {E : Type v} [TopologicalSpace X]
    [TopologicalSpace E] (F : Set C(X, E)) (x : X) : evalMap F x ∈ genExtensionCarrier F :=
  subset_closure (mem_range_self x)

/-- The evaluation extension $e_F\mathbf{X} := \mathrm{cl}_{E^F}(e_F[X])$ generated by an embedding
family $F \in \mathcal{E}(\mathbf{X}, \mathbf{E})$, bundled as a `SpaceExtension.{max u v} X`. -/
def genExtension {X : Type u} {E : Type v} [TopologicalSpace X] [TopologicalSpace E]
    {F : Set C(X, E)} (hF : F ∈ embeddingFamilies X E) : SpaceExtension.{max u v} X where
  carrier := ↥(genExtensionCarrier F)
  emb x := ⟨evalMap F x, evalMap_mem_genExtensionCarrier F x⟩
  isDenseEmbedding_emb := by
    refine ⟨⟨IsInducing.of_comp
      ((continuous_evalMap F).subtype_mk (evalMap_mem_genExtensionCarrier F))
      continuous_subtype_val hF.isInducing, ?_⟩, fun x y h ↦ hF.injective (congrArg Subtype.val h)⟩
    intro ⟨p, hp⟩; rw [mem_closure_iff]; intro U hUo hpU
    obtain ⟨W, hWo, rfl⟩ := IsInducing.subtypeVal.isOpen_iff.mp hUo
    obtain ⟨_, ⟨hqW, ⟨x, rfl⟩⟩⟩ := mem_closure_iff.mp hp W hWo hpU
    exact ⟨⟨evalMap F x, evalMap_mem_genExtensionCarrier F x⟩, hqW, ⟨x, rfl⟩⟩

@[simp, grind =] theorem coe_genExtension_emb {X : Type u} {E : Type v}
    [TopologicalSpace X] [TopologicalSpace E] {F : Set C(X, E)}
    (hF : F ∈ embeddingFamilies X E) (x : X) : ((genExtension hF).emb x).1 = evalMap F x := rfl

/-- When $E$ is Hausdorff, the generated extension `(genExtension hF).carrier` is Hausdorff. -/
instance instT2SpaceGenExtension {X : Type u} {E : Type v} [TopologicalSpace X]
    [TopologicalSpace E] [T2Space E] {F : Set C(X, E)} (hF : F ∈ embeddingFamilies X E) :
    T2Space (genExtension hF).carrier :=
  show T2Space ↥(genExtensionCarrier F) from inferInstance

/-- For any nonempty topological space $E$, $X$ is $\mathbf{E}$-completely regular if and only if
$C(X, E) \in \mathcal{E}(\mathbf{X}, \mathbf{E})$
(`(univ : Set C(X, E)) ∈ embeddingFamilies X E`). -/
theorem isECompletelyRegular_iff_univ_mem_embeddingFamilies {X : Type u} {E : Type v}
    [TopologicalSpace X] [TopologicalSpace E] [Nonempty E] :
    IsECompletelyRegular E X ↔ (univ : Set C(X, E)) ∈ embeddingFamilies X E := by
  rw [isECompletelyRegular_iff, mem_embeddingFamilies_iff]; refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨J, _, f, hf⟩
    let coord : J → ↥(univ : Set C(X, E)) := fun j ↦
      ⟨⟨fun x ↦ f x j, (continuous_apply j).comp hf.continuous⟩, mem_univ _⟩
    let proj : (↥(univ : Set C(X, E)) → E) → (J → E) := fun p j ↦ p (coord j)
    have hproj : Continuous proj := continuous_pi fun j ↦ continuous_apply (coord j)
    have hcomp : proj ∘ evalMap (univ : Set C(X, E)) = f := rfl
    exact ⟨IsInducing.of_comp (continuous_evalMap _) hproj (hcomp ▸ hf.isInducing),
      fun x y hxy ↦ hf.injective (by rw [← hcomp]; exact congrArg proj hxy)⟩
  · obtain ⟨e₀⟩ := ‹Nonempty E›
    exact ⟨↥(univ : Set C(X, E)), ⟨⟨ContinuousMap.const X e₀, mem_univ _⟩⟩, evalMap univ, h⟩

/-- Characterization of $\mathbf{E}$-compactness (Theorem 2.8): for nonempty Hausdorff $E$ and
$\mathbf{E}$-completely regular $X$, TFAE:
(i) $X$ is $\mathbf{E}$-compact;
(ii) every Hausdorff space $Y$ containing $X$ densely such that all $f \in C(X, E)$ extend
continuously to $Y$ satisfies $X = Y$;
(iii) $e_{C(X, E)}[X]$ is closed in $E^{C(X, E)}$. -/
theorem isECompact_tfae {E : Type v} [TopologicalSpace E] [Nonempty E] [T2Space E]
    {X : Type u} [TopologicalSpace X] (hX : IsECompletelyRegular E X) :
    List.TFAE [IsECompact E X,
      ∀ (Y : Type (max u v)) [TopologicalSpace Y] [T2Space Y] (h : X → Y),
        IsDenseEmbedding h →
          (∀ f : C(X, E), ∃ ftilde : C(Y, E), ∀ x : X, ftilde (h x) = f x) →
          Function.Surjective h,
      IsClosed (range (evalMap (univ : Set C(X, E))))] := by
  tfae_have 1 → 2 := by
    rintro ⟨J, _, f, hf⟩ Y
    intro _ _ h hh hext
    choose hj hhj using fun j : J ↦
      hext ⟨fun x ↦ f x j, (continuous_apply j).comp hf.continuous⟩
    let eH : Y → (J → E) := fun y j ↦ hj j y
    have heH_cont : Continuous eH := continuous_pi fun j ↦ (hj j).continuous
    have heH_comp : eH ∘ h = f := funext fun x ↦ funext fun j ↦ hhj j x
    have heH_range : ∀ y : Y, eH y ∈ range f := fun y ↦ by
      rw [← hf.isClosed_range.closure_eq, ← heH_comp, range_comp]
      exact image_closure_subset_closure_image heH_cont
        ⟨y, hh.dense.closure_range ▸ mem_univ y, rfl⟩
    let φ : X ≃ₜ range f := hf.isEmbedding.toHomeomorph
    let g : Y → X := fun y ↦ φ.symm ⟨eH y, heH_range y⟩
    have hg_cont : Continuous g := φ.symm.continuous.comp (heH_cont.subtype_mk heH_range)
    have hgh : ∀ x : X, g (h x) = x := fun x ↦ hf.injective <| by
      have h1 : f (g (h x)) = eH (h x) := congrArg Subtype.val (φ.apply_symm_apply _)
      exact h1.trans (congrFun heH_comp x)
    intro y
    refine ⟨g y, ?_⟩
    exact congrFun (Continuous.ext_on hh.dense (hh.continuous.comp hg_cont) continuous_id
      (by rintro _ ⟨x, rfl⟩; exact congrArg h (hgh x))) y
  tfae_have 2 → 3 := by
    intro h2
    let ext := genExtension (isECompletelyRegular_iff_univ_mem_embeddingFamilies.mp hX)
    have hsurj : Function.Surjective ext.emb := h2 ext.carrier ext.emb ext.isDenseEmbedding_emb
      fun f ↦ ⟨⟨fun p ↦ p.1 ⟨f, mem_univ f⟩, (continuous_apply _).comp continuous_subtype_val⟩,
        fun _ ↦ rfl⟩
    have heq : range (evalMap (univ : Set C(X, E))) = genExtensionCarrier (univ : Set C(X, E)) := by
      refine Subset.antisymm subset_closure fun p hp ↦ ?_
      obtain ⟨x, hx⟩ := hsurj ⟨p, hp⟩
      exact ⟨x, congrArg Subtype.val hx⟩
    rw [heq]; exact isClosed_closure
  tfae_have 3 → 1 := by
    intro hcl
    obtain ⟨e₀⟩ := ‹Nonempty E›
    have hemb : IsEmbedding (evalMap (univ : Set C(X, E))) :=
      isECompletelyRegular_iff_univ_mem_embeddingFamilies.mp hX
    exact ⟨↥(univ : Set C(X, E)), ⟨⟨ContinuousMap.const X e₀, mem_univ _⟩⟩,
      evalMap (univ : Set C(X, E)), ⟨hemb, hcl⟩⟩
  tfae_finish

/-- The *Hewitt $\mathbf{E}$-compact extension* $v_{\mathbf{E}}\mathbf{X} :=
e_{C(\mathbf{X}, \mathbf{E})}\mathbf{X}$ of an $\mathbf{E}$-completely regular space $X$. -/
def hewittECompactExtension (E : Type v) [TopologicalSpace E] [Nonempty E]
    (X : Type u) [TopologicalSpace X] (hX : IsECompletelyRegular E X) :
    SpaceExtension.{max u v} X :=
  genExtension (isECompletelyRegular_iff_univ_mem_embeddingFamilies.mp hX)

/-- For nonempty Hausdorff $E$ and $\mathbf{E}$-completely regular $X$,
`hewittECompactExtension E X hX` is a Hewitt $\mathbf{E}$-compact extension of $X$
(Theorem 2.9, part 1). -/
theorem hewittECompactExtension_isHewittECompactExtension {E : Type v} [TopologicalSpace E]
    [Nonempty E] [T2Space E] {X : Type u} [TopologicalSpace X] (hX : IsECompletelyRegular E X) :
    (hewittECompactExtension E X hX).IsHewittECompactExtension E := by
  let ext := hewittECompactExtension E X hX
  have hext_prop : ∀ f : C(X, E), ∃ ftilde : C(ext.carrier, E), ∀ x : X, ftilde (ext.emb x) = f x :=
    fun f ↦ ⟨⟨fun p ↦ p.1 ⟨f, mem_univ f⟩, (continuous_apply _).comp continuous_subtype_val⟩,
      fun _ ↦ rfl⟩
  have hcr : IsECompletelyRegular E ext.carrier := by
    obtain ⟨e₀⟩ := ‹Nonempty E›
    exact ⟨↥(univ : Set C(X, E)), ⟨⟨ContinuousMap.const X e₀, mem_univ _⟩⟩,
      Subtype.val, IsEmbedding.subtypeVal⟩
  have _ : T2Space ext.carrier := hcr.t2Space
  refine ⟨((isECompact_tfae hcr).out 1 2).mpr fun Y [TopologicalSpace Y] [T2Space Y]
    k hk hYext ↦ ?_, hext_prop⟩
  choose tilde htilde using fun f : ↥(univ : Set C(X, E)) ↦
    hYext ⟨fun p ↦ p.1 f, (continuous_apply f).comp continuous_subtype_val⟩
  let Φ : Y → (↥(univ : Set C(X, E)) → E) := fun y f ↦ tilde f y
  have hΦ_cont : Continuous Φ := continuous_pi fun f ↦ (tilde f).continuous
  have hΦ_comp : Φ ∘ (k ∘ ext.emb) = evalMap (univ : Set C(X, E)) :=
    funext fun x ↦ funext fun f ↦ htilde f (ext.emb x)
  have hΦ_range : ∀ y : Y, Φ y ∈ genExtensionCarrier (univ : Set C(X, E)) := fun y ↦ by
    rw [genExtensionCarrier_def, ← hΦ_comp, range_comp]
    exact image_closure_subset_closure_image hΦ_cont
      ⟨y, (hk.dense.comp ext.denseRange_emb hk.continuous).closure_range ▸ mem_univ y, rfl⟩
  let g : Y → ext.carrier := fun y ↦ ⟨Φ y, hΦ_range y⟩
  have hg_cont : Continuous g := hΦ_cont.subtype_mk hΦ_range
  have hgk_emb : ∀ x : X, g (k (ext.emb x)) = ext.emb x := fun x ↦
    Subtype.ext (congrFun hΦ_comp x)
  have hgk : ∀ p : ext.carrier, g (k p) = p := fun p ↦
    congrFun (Continuous.ext_on ext.denseRange_emb (hg_cont.comp hk.continuous) continuous_id
      (by rintro _ ⟨x, rfl⟩; exact hgk_emb x)) p
  intro y
  refine ⟨g y, ?_⟩
  exact congrFun (Continuous.ext_on hk.dense (hk.continuous.comp hg_cont) continuous_id
    (by rintro _ ⟨p, rfl⟩; exact congrArg k (hgk p))) y

/-- Uniqueness up to equivalence of Hewitt $\mathbf{E}$-compact extensions (Theorem 2.9, part 2):
every Hewitt $\mathbf{E}$-compact extension of $X$ is equivalent to
`hewittECompactExtension E X hX`. -/
theorem hewittECompactExtension_equiv_of_isHewittECompactExtension {E : Type v}
    [TopologicalSpace E] [Nonempty E] [T2Space E] {X : Type u} [TopologicalSpace X]
    (hX : IsECompletelyRegular E X) {ext : SpaceExtension.{w} X}
    (hext : ext.IsHewittECompactExtension E) :
    ext.Equiv (hewittECompactExtension E X hX) := by
  let vX := hewittECompactExtension E X hX
  have hvX := hewittECompactExtension_isHewittECompactExtension hX
  have _ : T2Space ext.carrier := hext.1.t2Space
  have _ : T2Space vX.carrier := hvX.1.t2Space
  have heY_closed : IsClosedEmbedding (evalMap (univ : Set C(ext.carrier, E))) :=
    ⟨isECompletelyRegular_iff_univ_mem_embeddingFamilies.mp hext.1.isECompletelyRegular,
      ((isECompact_tfae hext.1.isECompletelyRegular).out 1 3).mp hext.1⟩
  let ψ : (↥(univ : Set C(X, E)) → E) → (↥(univ : Set C(ext.carrier, E)) → E) :=
    fun t g ↦ t ⟨g.1.comp ⟨ext.emb, ext.continuous_emb⟩, mem_univ _⟩
  have hψ_cont : Continuous ψ := continuous_pi fun g ↦ continuous_apply _
  have hψ_comp : ψ ∘ evalMap (univ : Set C(X, E)) =
      evalMap (univ : Set C(ext.carrier, E)) ∘ ext.emb := rfl
  have hψ_range : ∀ p : vX.carrier, ψ p.1 ∈ range (evalMap (univ : Set C(ext.carrier, E))) := by
    intro ⟨t, ht⟩
    rw [← heY_closed.isClosed_range.closure_eq]
    have hcl_sub : ψ '' closure (range (evalMap (univ : Set C(X, E)))) ⊆
        closure (range (ψ ∘ evalMap (univ : Set C(X, E)))) := by
      rw [range_comp]; exact image_closure_subset_closure_image hψ_cont
    rw [hψ_comp] at hcl_sub
    exact closure_mono (range_comp_subset_range ext.emb (evalMap (univ : Set C(ext.carrier, E))))
      (hcl_sub ⟨t, ht, rfl⟩)
  let φY : ext.carrier ≃ₜ range (evalMap (univ : Set C(ext.carrier, E))) :=
    heY_closed.isEmbedding.toHomeomorph
  let g : vX.carrier → ext.carrier := fun p ↦ φY.symm ⟨ψ p.1, hψ_range p⟩
  have hg_cont : Continuous g := φY.symm.continuous.comp
    ((hψ_cont.comp continuous_subtype_val).subtype_mk hψ_range)
  have hgvX : g ∘ vX.emb = ext.emb := funext fun x ↦ heY_closed.injective <| by
    have h1 : evalMap (univ : Set C(ext.carrier, E)) (g (vX.emb x)) = ψ (vX.emb x).1 :=
      congrArg Subtype.val (φY.apply_symm_apply _)
    exact h1.trans (congrFun hψ_comp x)
  choose extF hextF using fun f : ↥(univ : Set C(X, E)) ↦ hext.2 f.1
  let χ : (↥(univ : Set C(ext.carrier, E)) → E) → (↥(univ : Set C(X, E)) → E) :=
    fun s f ↦ s ⟨extF f, mem_univ _⟩
  have hχ_cont : Continuous χ := continuous_pi fun f ↦ continuous_apply _
  have hχ_comp : (χ ∘ evalMap (univ : Set C(ext.carrier, E))) ∘ ext.emb =
      evalMap (univ : Set C(X, E)) :=
    funext fun x ↦ funext fun f ↦ hextF f x
  have hχ_range : ∀ y : ext.carrier,
      χ (evalMap (univ : Set C(ext.carrier, E)) y) ∈ genExtensionCarrier (univ : Set C(X, E)) := by
    intro y
    rw [genExtensionCarrier_def]
    have hcl_sub : (χ ∘ evalMap (univ : Set C(ext.carrier, E))) '' closure (range ext.emb) ⊆
        closure (range ((χ ∘ evalMap (univ : Set C(ext.carrier, E))) ∘ ext.emb)) := by
      rw [range_comp]
      exact image_closure_subset_closure_image (hχ_cont.comp (continuous_evalMap _))
    rw [hχ_comp] at hcl_sub
    exact hcl_sub ⟨y, ext.denseRange_emb.closure_range ▸ mem_univ y, rfl⟩
  let f : ext.carrier → vX.carrier :=
    fun y ↦ ⟨χ (evalMap (univ : Set C(ext.carrier, E)) y), hχ_range y⟩
  have hf_cont : Continuous f :=
    (hχ_cont.comp (continuous_evalMap _)).subtype_mk hχ_range
  have hfext : f ∘ ext.emb = vX.emb := funext fun x ↦ Subtype.ext (congrFun hχ_comp x)
  exact (SpaceExtension.equiv_iff_dominates_and_dominates).mpr
    ⟨⟨g, hg_cont, fun y ↦ ⟨f y, congrFun (Continuous.ext_on ext.denseRange_emb
      (hg_cont.comp hf_cont) continuous_id (by
        rintro _ ⟨x, rfl⟩
        exact (congrArg g (congrFun hfext x)).trans (congrFun hgvX x))) y⟩, hgvX⟩,
     ⟨f, hf_cont, fun p ↦ ⟨g p, congrFun (Continuous.ext_on vX.denseRange_emb
      (hf_cont.comp hg_cont) continuous_id (by
        rintro _ ⟨x, rfl⟩
        exact (congrArg f (congrFun hgvX x)).trans (congrFun hfext x))) p⟩, hfext⟩⟩

/-- Universal extension property into arbitrary $\mathbf{E}$-compact spaces (Theorem 2.9, part 3):
if `ext` is a Hewitt $\mathbf{E}$-compact extension of $X$ and $Z$ is $\mathbf{E}$-compact, then
every $f \in C(X, Z)$ extends uniquely to $\tilde{f} \in C(\mathrm{ext}, Z)$. -/
theorem SpaceExtension.IsHewittECompactExtension.existsUnique_continuousMap_of_isECompact
    {E : Type v} [TopologicalSpace E] [Nonempty E] [T2Space E]
    {X : Type u} [TopologicalSpace X] {ext : SpaceExtension.{w} X}
    (hext : ext.IsHewittECompactExtension E) {Z : Type w₂} [TopologicalSpace Z]
    (hZ : IsECompact E Z) (f : C(X, Z)) :
    ∃! ftilde : C(ext.carrier, Z), ∀ x : X, ftilde (ext.emb x) = f x := by
  have _ : T2Space Z := hZ.t2Space
  have heZ_closed : IsClosedEmbedding (evalMap (univ : Set C(Z, E))) :=
    ⟨isECompletelyRegular_iff_univ_mem_embeddingFamilies.mp hZ.isECompletelyRegular,
      ((isECompact_tfae hZ.isECompletelyRegular).out 1 3).mp hZ⟩
  choose fj hfj using fun j : ↥(univ : Set C(Z, E)) ↦ hext.2 (j.1.comp f)
  let Φ : ext.carrier → (↥(univ : Set C(Z, E)) → E) := fun y j ↦ fj j y
  have hΦ_cont : Continuous Φ := continuous_pi fun j ↦ (fj j).continuous
  have hΦ_comp : Φ ∘ ext.emb = evalMap (univ : Set C(Z, E)) ∘ f :=
    funext fun x ↦ funext fun j ↦ hfj j x
  have hΦ_range : ∀ y : ext.carrier, Φ y ∈ range (evalMap (univ : Set C(Z, E))) := fun y ↦ by
    rw [← heZ_closed.isClosed_range.closure_eq]
    have hcl_sub : Φ '' closure (range ext.emb) ⊆ closure (range (Φ ∘ ext.emb)) := by
      rw [range_comp]; exact image_closure_subset_closure_image hΦ_cont
    rw [hΦ_comp] at hcl_sub
    exact closure_mono (range_comp_subset_range f (evalMap (univ : Set C(Z, E))))
      (hcl_sub ⟨y, ext.denseRange_emb.closure_range ▸ mem_univ y, rfl⟩)
  let φZ : Z ≃ₜ range (evalMap (univ : Set C(Z, E))) := heZ_closed.isEmbedding.toHomeomorph
  let ftilde : C(ext.carrier, Z) :=
    ⟨fun y ↦ φZ.symm ⟨Φ y, hΦ_range y⟩, φZ.symm.continuous.comp (hΦ_cont.subtype_mk hΦ_range)⟩
  have hft_emb : ∀ x : X, ftilde (ext.emb x) = f x := fun x ↦ heZ_closed.injective <| by
    have h1 : evalMap (univ : Set C(Z, E)) (ftilde (ext.emb x)) = Φ (ext.emb x) :=
      congrArg Subtype.val (φZ.apply_symm_apply _)
    exact h1.trans (congrFun hΦ_comp x)
  exact ⟨ftilde, hft_emb, fun g hg ↦
    ext.continuousMap_ext fun x ↦ (hg x).trans (hft_emb x).symm⟩

/-- Closed-map characterization of $\mathbf{E}$-compactness (Theorem 2.12): for nonempty Hausdorff
$E$ and $\mathbf{E}$-completely regular $X$, $X$ is $\mathbf{E}$-compact iff
`evalMap (univ : Set C(X, E))` is a closed map. -/
theorem isECompact_iff_isClosedMap_evalMap {E : Type v} [TopologicalSpace E] [Nonempty E]
    [T2Space E] {X : Type u} [TopologicalSpace X] (hX : IsECompletelyRegular E X) :
    IsECompact E X ↔ IsClosedMap (evalMap (univ : Set C(X, E))) := by
  have hemb : IsEmbedding (evalMap (univ : Set C(X, E))) :=
    isECompletelyRegular_iff_univ_mem_embeddingFamilies.mp hX
  have hiff := (isECompact_tfae hX).out 1 3
  rw [hiff]
  exact ⟨fun hcl ↦ (IsClosedEmbedding.mk hemb hcl).isClosedMap,
    fun hcm ↦ by simpa using hcm univ isClosed_univ⟩

/-! ### 3. Intersections, preimages, and Alexandroff-compactification criteria (2.14--2.17) -/

/-- A closed embedding into a product $E^J$ (for arbitrary index universe `Type w`) witnesses
`IsECompact E Y`. -/
theorem IsECompact.of_isClosedEmbedding_pi {J : Type w} {E : Type v}
    [TopologicalSpace E] [Nonempty E] [T2Space E] {Y : Type u} [TopologicalSpace Y]
    {φ : Y → J → E} (hφ : IsClosedEmbedding φ) : IsECompact E Y := by
  let J' : Type (max u v) := ↥(univ : Set C(Y, E))
  obtain ⟨e₀⟩ := ‹Nonempty E›
  let coord : J → J' := fun j ↦
    ⟨⟨fun y ↦ φ y j, (continuous_apply j).comp hφ.continuous⟩, mem_univ _⟩
  let proj : (J' → E) → (J → E) := fun p j ↦ p (coord j)
  have hproj : Continuous proj := continuous_pi fun j ↦ continuous_apply (coord j)
  have hcomp : proj ∘ evalMap (univ : Set C(Y, E)) = φ := rfl
  have hemb_is : IsEmbedding (evalMap (univ : Set C(Y, E))) :=
    ⟨IsInducing.of_comp (continuous_evalMap _) hproj (hcomp ▸ hφ.isInducing),
      fun x y hxy ↦ hφ.injective (by rw [← hcomp]; exact congrArg proj hxy)⟩
  have hY_cr : IsECompletelyRegular E Y :=
    ⟨J', ⟨⟨ContinuousMap.const Y e₀, mem_univ _⟩⟩, evalMap univ, hemb_is⟩
  refine ((isECompact_tfae hY_cr).out 1 3).mpr ?_
  rw [← closure_subset_iff_isClosed]; intro p hp
  have hproj_p : proj p ∈ range φ := by
    rw [← hφ.isClosed_range.closure_eq, ← hcomp, range_comp]
    exact image_closure_subset_closure_image hproj ⟨p, hp, rfl⟩
  obtain ⟨y, hy⟩ := hproj_p
  refine ⟨y, funext fun f ↦ ?_⟩
  let f' : J' := ⟨f.1, mem_univ _⟩
  have heq_f : f = f' := Subtype.ext rfl
  rw [heq_f]
  by_contra hne
  obtain ⟨U₁, U₂, hU₁o, hU₂o, hyU₁, hpU₂, hUdisj⟩ := t2_separation hne
  obtain ⟨W, hWo, hWeq⟩ := hφ.isInducing.isOpen_iff.mp (hU₁o.preimage f.1.continuous)
  let O : Set (J' → E) := {q | q f' ∈ U₂ ∧ proj q ∈ W}
  have hOo : IsOpen O := (hU₂o.preimage (continuous_apply f')).inter (hWo.preimage hproj)
  have hpO : p ∈ O := ⟨hpU₂, by rw [← hy, ← mem_preimage, hWeq]; exact hyU₁⟩
  obtain ⟨_, ⟨hqO, ⟨z, rfl⟩⟩⟩ := mem_closure_iff.mp hp O hOo hpO
  have hzW : φ z ∈ W := hqO.2
  rw [← mem_preimage, hWeq] at hzW
  exact Set.disjoint_left.mp hUdisj hzW hqO.1

/-- Intersections of $\mathbf{E}$-compact subspaces in a Hausdorff space $X$ are
$\mathbf{E}$-compact (Proposition 2.14, with Hausdorffness on $X$). -/
theorem IsECompact.iInter {J : Type w} [Nonempty J] {E : Type v} [TopologicalSpace E]
    [Nonempty E] [T2Space E] {X : Type u} [TopologicalSpace X] [T2Space X]
    {A : J → Set X} (hA : ∀ j, IsECompact E (A j)) : IsECompact E ↥(⋂ j, A j) := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hS_cpt : ∀ S : ↥(range A), IsECompact E S.1 := by
    rintro ⟨_, j, rfl⟩; exact hA j
  let I : Type (max u v) := Σ S : ↥(range A), ↥(univ : Set C(S.1, E))
  let S₀ : ↥(range A) := ⟨A j₀, mem_range_self j₀⟩
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have hI_ne : Nonempty I := ⟨⟨S₀, ⟨ContinuousMap.const S₀.1 e₀, mem_univ _⟩⟩⟩
  let Φ : ↥(⋂ j, A j) → (I → E) := fun x i ↦
    i.2.1 ⟨x.1, by obtain ⟨j, hj⟩ := i.1.2; exact hj ▸ mem_iInter.mp x.2 j⟩
  have hΦ_cont : Continuous Φ := continuous_pi fun i ↦
    i.2.1.continuous.comp (IsEmbedding.subtypeVal.continuous_iff.mpr continuous_subtype_val)
  have hemb₀ : IsEmbedding (evalMap (univ : Set C(S₀.1, E))) :=
    isECompletelyRegular_iff_univ_mem_embeddingFamilies.mp (hA j₀).isECompletelyRegular
  let incl₀ : ↥(⋂ j, A j) → S₀.1 := fun x ↦ ⟨x.1, mem_iInter.mp x.2 j₀⟩
  have hincl₀ : IsEmbedding incl₀ := IsEmbedding.of_comp
    (IsEmbedding.subtypeVal.continuous_iff.mpr continuous_subtype_val)
    continuous_subtype_val IsEmbedding.subtypeVal
  let proj₀ : (I → E) → (↥(univ : Set C(S₀.1, E)) → E) := fun p f ↦ p ⟨S₀, f⟩
  have hproj₀ : Continuous proj₀ := continuous_pi fun f ↦ continuous_apply (⟨S₀, f⟩ : I)
  have hcomp₀ : proj₀ ∘ Φ = evalMap (univ : Set C(S₀.1, E)) ∘ incl₀ := rfl
  have hΦ_emb : IsEmbedding Φ :=
    ⟨IsInducing.of_comp hΦ_cont hproj₀ (hcomp₀ ▸ (hemb₀.comp hincl₀).isInducing),
      fun x y hxy ↦ (hemb₀.comp hincl₀).injective (by rw [← hcomp₀]; exact congrArg proj₀ hxy)⟩
  have hΦ_closed : IsClosed (range Φ) := by
    rw [← closure_subset_iff_isClosed]; intro p hp
    have hcoord : ∀ S : ↥(range A), ∃ y : S.1,
        evalMap (univ : Set C(S.1, E)) y = fun f ↦ p ⟨S, f⟩ := fun S ↦ by
      have hcl : IsClosed (range (evalMap (univ : Set C(S.1, E)))) :=
        ((isECompact_tfae (hS_cpt S).isECompletelyRegular).out 1 3).mp (hS_cpt S)
      change (fun f ↦ p ⟨S, f⟩) ∈ range (evalMap (univ : Set C(S.1, E)))
      rw [← hcl.closure_eq]
      let projS : (I → E) → (↥(univ : Set C(S.1, E)) → E) := fun q f ↦ q ⟨S, f⟩
      have hprojS : Continuous projS := continuous_pi fun f ↦ continuous_apply (⟨S, f⟩ : I)
      have hsub : projS '' range Φ ⊆ range (evalMap (univ : Set C(S.1, E))) := by
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨⟨x.1, by obtain ⟨j, hj⟩ := S.2; exact hj ▸ mem_iInter.mp x.2 j⟩, rfl⟩
      exact closure_mono hsub (image_closure_subset_closure_image hprojS ⟨p, hp, rfl⟩)
    choose y hy using hcoord
    have hy_eq : ∀ S₁ S₂ : ↥(range A), (y S₁ : X) = (y S₂ : X) := fun S₁ S₂ ↦ by
      by_contra hne
      obtain ⟨U₁, U₂, hU₁o, hU₂o, hy₁U, hy₂U, hUdisj⟩ := t2_separation hne
      have hemb₁ : IsEmbedding (evalMap (univ : Set C(S₁.1, E))) :=
        isECompletelyRegular_iff_univ_mem_embeddingFamilies.mp (hS_cpt S₁).isECompletelyRegular
      have hemb₂ : IsEmbedding (evalMap (univ : Set C(S₂.1, E))) :=
        isECompletelyRegular_iff_univ_mem_embeddingFamilies.mp (hS_cpt S₂).isECompletelyRegular
      obtain ⟨W₁, hW₁o, hW₁eq⟩ := hemb₁.isInducing.isOpen_iff.mp
        (hU₁o.preimage continuous_subtype_val)
      obtain ⟨W₂, hW₂o, hW₂eq⟩ := hemb₂.isInducing.isOpen_iff.mp
        (hU₂o.preimage continuous_subtype_val)
      let O : Set (I → E) := {q | (fun f ↦ q ⟨S₁, f⟩) ∈ W₁ ∧ (fun f ↦ q ⟨S₂, f⟩) ∈ W₂}
      have hOo : IsOpen O :=
        (hW₁o.preimage (continuous_pi fun f ↦ continuous_apply (⟨S₁, f⟩ : I))).inter
          (hW₂o.preimage (continuous_pi fun f ↦ continuous_apply (⟨S₂, f⟩ : I)))
      have hpO : p ∈ O := ⟨by rw [← hy S₁, ← mem_preimage, hW₁eq]; exact hy₁U,
        by rw [← hy S₂, ← mem_preimage, hW₂eq]; exact hy₂U⟩
      obtain ⟨_, ⟨hqO, ⟨x, rfl⟩⟩⟩ := mem_closure_iff.mp hp O hOo hpO
      have hx₁ : x.1 ∈ U₁ := by
        have hm : evalMap (univ : Set C(S₁.1, E))
            ⟨x.1, by obtain ⟨j, hj⟩ := S₁.2; exact hj ▸ mem_iInter.mp x.2 j⟩ ∈ W₁ := hqO.1
        rw [← mem_preimage, hW₁eq] at hm; exact hm
      have hx₂ : x.1 ∈ U₂ := by
        have hm : evalMap (univ : Set C(S₂.1, E))
            ⟨x.1, by obtain ⟨j, hj⟩ := S₂.2; exact hj ▸ mem_iInter.mp x.2 j⟩ ∈ W₂ := hqO.2
        rw [← mem_preimage, hW₂eq] at hm; exact hm
      exact Set.disjoint_left.mp hUdisj hx₁ hx₂
    have hy_mem : (y S₀ : X) ∈ ⋂ j, A j := mem_iInter.mpr fun j ↦ by
      rw [hy_eq S₀ ⟨A j, mem_range_self j⟩]; exact (y ⟨A j, mem_range_self j⟩).2
    let x₀ : ↥(⋂ j, A j) := ⟨(y S₀ : X), hy_mem⟩
    refine ⟨x₀, funext fun ⟨S, f⟩ ↦ ?_⟩
    have hval : (⟨(y S₀ : X), by obtain ⟨j, hj⟩ := S.2; exact hj ▸ mem_iInter.mp hy_mem j⟩ : S.1) =
        y S := Subtype.ext (hy_eq S₀ S)
    change f.1 ⟨(y S₀ : X), _⟩ = p ⟨S, f⟩
    rw [hval]
    exact congrFun (hy S) f
  exact ⟨I, hI_ne, Φ, ⟨hΦ_emb, hΦ_closed⟩⟩

/-- Continuous preimages of $\mathbf{E}$-compact subspaces into a Hausdorff space $Y$ are
$\mathbf{E}$-compact (Proposition 2.15). -/
theorem IsECompact.preimage {E : Type v} [TopologicalSpace E] [Nonempty E] [T2Space E]
    {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (hX : IsECompact E X) (f : C(X, Y)) {B : Set Y} (hB : IsECompact E B) :
    IsECompact E ↥(f ⁻¹' B) := by
  obtain ⟨J₁, hJ₁, φ₁, hφ₁⟩ := hX
  obtain ⟨J₂, hJ₂, φ₂, hφ₂⟩ := hB
  let sumProd : (J₁ ⊕ J₂ → E) ≃ₜ (J₁ → E) × (J₂ → E) :=
    { toEquiv := Equiv.sumArrowEquivProdArrow J₁ J₂ E
      continuous_toFun := (continuous_pi fun j ↦ continuous_apply (Sum.inl j)).prodMk
        (continuous_pi fun j ↦ continuous_apply (Sum.inr j))
      continuous_invFun := continuous_pi fun j ↦ Sum.casesOn j
        (fun j₁ ↦ (continuous_apply j₁).comp continuous_fst)
        (fun j₂ ↦ (continuous_apply j₂).comp continuous_snd) }
  let emb : ↥(f ⁻¹' B) → (J₁ ⊕ J₂ → E) := fun x ↦ Sum.elim (φ₁ x.1) (φ₂ ⟨f x.1, x.2⟩)
  have hprod_emb : IsClosedEmbedding (fun p : X × B ↦ Sum.elim (φ₁ p.1) (φ₂ p.2)) :=
    sumProd.symm.isClosedEmbedding.comp (hφ₁.prodMap hφ₂)
  let gr : ↥(f ⁻¹' B) → X × B := fun x ↦ (x.1, ⟨f x.1, x.2⟩)
  have hgr_closed : IsClosedEmbedding gr := by
    have hgr_cont : Continuous gr := continuous_subtype_val.prodMk
      (Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _)
    refine ⟨⟨IsInducing.of_comp hgr_cont continuous_fst IsEmbedding.subtypeVal.isInducing,
      fun x y hxy ↦ Subtype.ext (congrArg Prod.fst hxy)⟩, ?_⟩
    have hrange : range gr = {p : X × B | f p.1 = (p.2 : Y)} := by
      ext ⟨x, y⟩; simp only [mem_range, gr, Prod.mk.injEq, Subtype.exists, mem_preimage,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨a, ha, hax, hay⟩ ↦ hax ▸ congrArg Subtype.val hay,
        fun h ↦ ⟨x, h ▸ y.2, rfl, Subtype.ext h⟩⟩
    rw [hrange]; exact isClosed_eq (f.continuous.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)
  have : Nonempty (J₁ ⊕ J₂) := ⟨Sum.inl hJ₁.some⟩
  exact IsECompact.of_isClosedEmbedding_pi (hprod_emb.comp hgr_closed)

/-- Transitivity of `IsECompact` across universes. -/
theorem IsECompact.trans {E₁ : Type v} {E₂ : Type w} {X : Type u}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace X]
    [Nonempty E₁] [T2Space E₁]
    (hE : IsECompact E₁ E₂) (hX : IsECompact E₂ X) : IsECompact E₁ X := by
  obtain ⟨I, hI, φ, hφ⟩ := hE
  obtain ⟨J, hJ, ψ, hψ⟩ := hX
  let emb : X → (J × I → E₁) := fun x ji ↦ φ (ψ x ji.1) ji.2
  have hemb_is : IsEmbedding emb := by
    let uncurryH : (J × I → E₁) ≃ₜ (J → I → E₁) :=
      { toEquiv := Equiv.curry J I E₁
        continuous_toFun := continuous_pi fun j ↦ continuous_pi fun i ↦ continuous_apply (j, i)
        continuous_invFun := continuous_pi fun ji ↦
          (continuous_apply ji.2).comp (continuous_apply ji.1) }
    have hcomp : uncurryH ∘ emb = (fun p : J → E₂ ↦ fun j ↦ φ (p j)) ∘ ψ := rfl
    exact IsEmbedding.of_comp
      (continuous_pi fun ji ↦ (continuous_apply ji.2).comp (hφ.continuous.comp
        ((continuous_apply ji.1).comp hψ.continuous)))
      uncurryH.continuous (hcomp ▸ ((IsEmbedding.piMap fun _ ↦ hφ.isEmbedding).comp hψ.isEmbedding))
  have hcr : IsECompletelyRegular E₁ X := by
    let J' : Type (max u v) := ↥(univ : Set C(X, E₁))
    obtain ⟨e₀⟩ := ‹Nonempty E₁›
    let coord : J × I → J' := fun ji ↦
      ⟨⟨fun x ↦ emb x ji, (continuous_apply ji).comp hemb_is.continuous⟩, mem_univ _⟩
    let proj : (J' → E₁) → (J × I → E₁) := fun p ji ↦ p (coord ji)
    have hproj : Continuous proj := continuous_pi fun ji ↦ continuous_apply (coord ji)
    have hcomp : proj ∘ evalMap (univ : Set C(X, E₁)) = emb := rfl
    exact ⟨J', ⟨⟨ContinuousMap.const X e₀, mem_univ _⟩⟩, evalMap univ,
      ⟨IsInducing.of_comp (continuous_evalMap _) hproj (hcomp ▸ hemb_is.isInducing),
        fun x y hxy ↦ hemb_is.injective (by rw [← hcomp]; exact congrArg proj hxy)⟩⟩
  have hemb_closed : IsClosed (range emb) := by
    let uncurryH : (J × I → E₁) ≃ₜ (J → I → E₁) :=
      { toEquiv := Equiv.curry J I E₁
        continuous_toFun := continuous_pi fun j ↦ continuous_pi fun i ↦ continuous_apply (j, i)
        continuous_invFun := continuous_pi fun ji ↦
          (continuous_apply ji.2).comp (continuous_apply ji.1) }
    have hcomp : uncurryH ∘ emb = (fun p : J → E₂ ↦ fun j ↦ φ (p j)) ∘ ψ := rfl
    have hcl_pi : IsClosedEmbedding ((fun p : J → E₂ ↦ fun j ↦ φ (p j)) ∘ ψ) :=
      (IsClosedEmbedding.piMap fun _ ↦ hφ).comp hψ
    have hcl_u : IsClosedEmbedding (uncurryH ∘ emb) := hcomp ▸ hcl_pi
    exact uncurryH.isClosedEmbedding.isInducing.isClosed_iff.mpr
      ⟨range (uncurryH ∘ emb), hcl_u.isClosed_range, by
        rw [range_comp]; exact uncurryH.injective.preimage_image (range emb)⟩
  have hiff := (isECompact_tfae hcr).out 1 3
  rw [hiff]
  rw [← closure_subset_iff_isClosed]; intro p hp
  let J' : Type (max u v) := ↥(univ : Set C(X, E₁))
  let coord : J × I → J' := fun ji ↦
    ⟨⟨fun x ↦ emb x ji, (continuous_apply ji).comp hemb_is.continuous⟩, mem_univ _⟩
  let proj : (J' → E₁) → (J × I → E₁) := fun q ji ↦ q (coord ji)
  have hproj : Continuous proj := continuous_pi fun ji ↦ continuous_apply (coord ji)
  have hcomp : proj ∘ evalMap (univ : Set C(X, E₁)) = emb := rfl
  have hproj_p : proj p ∈ range emb := by
    rw [← hemb_closed.closure_eq, ← hcomp, range_comp]
    exact image_closure_subset_closure_image hproj ⟨p, hp, rfl⟩
  obtain ⟨x, hx⟩ := hproj_p
  refine ⟨x, funext fun f ↦ ?_⟩
  let f' : J' := ⟨f.1, mem_univ _⟩
  have heq_f : f = f' := Subtype.ext rfl
  rw [heq_f]
  by_contra hne
  obtain ⟨U₁, U₂, hU₁o, hU₂o, hxU₁, hpU₂, hUdisj⟩ := t2_separation hne
  obtain ⟨W, hWo, hWeq⟩ := hemb_is.isInducing.isOpen_iff.mp (hU₁o.preimage f.1.continuous)
  let O : Set (J' → E₁) := {q | q f' ∈ U₂ ∧ proj q ∈ W}
  have hOo : IsOpen O := (hU₂o.preimage (continuous_apply f')).inter (hWo.preimage hproj)
  have hpO : p ∈ O := ⟨hpU₂, by rw [← hx, ← mem_preimage, hWeq]; exact hxU₁⟩
  obtain ⟨_, ⟨hqO, ⟨y, rfl⟩⟩⟩ := mem_closure_iff.mp hp O hOo hpO
  have hyW : emb y ∈ W := hqO.2
  rw [← mem_preimage, hWeq] at hyW
  exact Set.disjoint_left.mp hUdisj hyW hqO.1

/-- The Alexandroff compactification `OnePoint ℕ` is $\mathbb{N}$-compact. -/
theorem isNCompactSpace_onePoint_nat : IsNCompactSpace (OnePoint ℕ) := by
  classical
  let ι : OnePoint ℕ → (ℕ → ℕ) := fun x ↦ Option.elim x 0 fun n ↦ Pi.single n 1
  have hι_inf : ι ∞ = 0 := rfl
  have hι_coe : ∀ n : ℕ, ι (n : OnePoint ℕ) = Pi.single n 1 := fun _ ↦ rfl
  have hcont : Continuous ι := by
    rw [continuous_pi_iff]; intro n
    rw [continuous_discrete_rng]; rintro (_ | _ | k)
    · have hpre :
          (fun x : OnePoint ℕ ↦ ι x n) ⁻¹' {0} = ({(n : OnePoint ℕ)} : Set (OnePoint ℕ))ᶜ := by
        ext x; cases x using OnePoint.rec with
        | infty => simp [hι_inf]
        | coe m => simp [hι_coe, Pi.single_apply, eq_comm]
      rw [hpre]; exact isClosed_singleton.isOpen_compl
    · have hpre : (fun x : OnePoint ℕ ↦ ι x n) ⁻¹' {1} = {(n : OnePoint ℕ)} := by
        ext x; cases x using OnePoint.rec with
        | infty => simp [hι_inf]
        | coe m => simp [hι_coe, Pi.single_apply, eq_comm]
      rw [hpre]; simpa using OnePoint.isOpen_image_coe.mpr (isOpen_discrete {n})
    · have hpre : (fun x : OnePoint ℕ ↦ ι x n) ⁻¹' {k + 2} = ∅ := by
        ext x; cases x using OnePoint.rec with
        | infty => simp [hι_inf]
        | coe m => by_cases hnm : n = m <;> simp [hι_coe, hnm]
      rw [hpre]; exact isOpen_empty
  have hinj : Function.Injective ι := fun x y hxy ↦ by
    cases x using OnePoint.rec <;> cases y using OnePoint.rec
    · rfl
    · next n =>
      have hc := congrFun hxy n; rw [hι_inf, hι_coe] at hc; simp at hc
    · next n =>
      have hc := congrFun hxy n; rw [hι_coe, hι_inf] at hc; simp at hc
    · next n m =>
      by_contra hnm
      have hc := congrFun hxy n; rw [hι_coe, hι_coe] at hc
      simp only [Pi.single_apply, ↓reduceIte] at hc
      split_ifs at hc with h
      exact hnm (congrArg OnePoint.some h)
  exact ⟨ℕ, ⟨0⟩, ι, hcont.isClosedEmbedding hinj⟩

/-- The Alexandroff compactification `OnePoint ℝ` is $\mathbb{R}$-compact. -/
theorem isECompact_real_onePoint_real : IsECompact ℝ (OnePoint ℝ) :=
  (isECompact_real_iff_isRealcompactSpace (OnePoint ℝ)).mpr IsRealcompactSpace.of_compactSpace

/-- Every zero-dimensional $T_1$ space is `(OnePoint ℕ)`-completely regular. -/
theorem isECompletelyRegular_onePoint_nat_of_zeroDimensional_t1 (X : Type u)
    [TopologicalSpace X] [ZeroDimensionalSpace X] [T1Space X] :
    IsECompletelyRegular (OnePoint ℕ) X := by
  obtain ⟨J, hJ, f, hf⟩ := (isECompletelyRegular_nat_iff_zeroDimensional_and_t1 X).mpr ⟨‹_›, ‹_›⟩
  exact ⟨J, hJ, (fun p j ↦ (p j : OnePoint ℕ)) ∘ f,
    (IsEmbedding.piMap fun _ : J ↦ OnePoint.isOpenEmbedding_coe.isEmbedding).comp hf⟩

/-- Every Tychonoff space is `(OnePoint ℝ)`-completely regular. -/
theorem isECompletelyRegular_onePoint_real_of_t35Space (X : Type u)
    [TopologicalSpace X] [T35Space X] :
    IsECompletelyRegular (OnePoint ℝ) X := by
  obtain ⟨J, hJ, f, hf⟩ := (isECompletelyRegular_real_iff_t35Space X).mpr ‹_›
  exact ⟨J, hJ, (fun p j ↦ (p j : OnePoint ℝ)) ∘ f,
    (IsEmbedding.piMap fun _ : J ↦ OnePoint.isOpenEmbedding_coe.isEmbedding).comp hf⟩

/-- Remainder separation characterization of $\mathbb{N}$-compactness (Theorem 2.16): a
zero-dimensional $T_1$ space $X$ is $\mathbb{N}$-compact iff for every point
$p \in v_{\mathbb{N}(\infty)}X \setminus X$, there exists $f \in C(v_{\mathbb{N}(\infty)}X,
\mathbb{N}(\infty))$ with $f(p) = \infty$ and $f[X] \subseteq \mathbb{N}$. -/
theorem isNCompactSpace_iff_forall_notMem_range_exists_eq_infty (X : Type u)
    [TopologicalSpace X] [ZeroDimensionalSpace X] [T1Space X] :
    IsNCompactSpace X ↔
      let ext := hewittECompactExtension (OnePoint ℕ) X
        (isECompletelyRegular_onePoint_nat_of_zeroDimensional_t1 X)
      ∀ p : ext.carrier, p ∉ range ext.emb →
        ∃ f : C(ext.carrier, OnePoint ℕ), f p = ∞ ∧ ∀ x : X, f (ext.emb x) ≠ ∞ := by
  dsimp only
  let ext := hewittECompactExtension (OnePoint ℕ) X
    (isECompletelyRegular_onePoint_nat_of_zeroDimensional_t1 X)
  have hext := hewittECompactExtension_isHewittECompactExtension
    (isECompletelyRegular_onePoint_nat_of_zeroDimensional_t1 X)
  have _ : T2Space ext.carrier := hext.1.t2Space
  refine ⟨fun hX p hp ↦ ?_, fun hsep ↦ ?_⟩
  · by_contra hno; push Not at hno
    let Y : Set ext.carrier := range ext.emb ∪ {p}
    let hY : X → Y := fun x ↦ ⟨ext.emb x, Or.inl (mem_range_self x)⟩
    have hhY : IsDenseEmbedding hY := by
      refine ⟨⟨IsInducing.of_comp (ext.continuous_emb.subtype_mk _) continuous_subtype_val
        ext.isEmbedding.isInducing, ?_⟩, fun x y hxy ↦ ext.injective_emb (congrArg Subtype.val hxy)⟩
      rintro ⟨q, hq | hqp⟩
      · obtain ⟨x, rfl⟩ := hq; exact subset_closure (mem_range_self x)
      · have hqp' : q = p := mem_singleton_iff.mp hqp
        subst hqp'
        rw [mem_closure_iff]; intro U hUo hpU
        obtain ⟨W, hWo, rfl⟩ := IsInducing.subtypeVal.isOpen_iff.mp hUo
        obtain ⟨_, ⟨hqW, ⟨x, rfl⟩⟩⟩ := mem_closure_iff.mp (ext.denseRange_emb q) W hWo hpU
        exact ⟨hY x, hqW, mem_range_self x⟩
    have hY_ext : ∀ g : C(X, ℕ), ∃ gtilde : C(Y, ℕ), ∀ x : X, gtilde (hY x) = g x := fun g ↦ by
      let g' : C(X, OnePoint ℕ) := ⟨fun x ↦ (g x : OnePoint ℕ),
        OnePoint.continuous_coe.comp g.continuous⟩
      obtain ⟨gt', hgt'⟩ := hext.2 g'
      have hne_inf : ∀ y : Y, gt' y.1 ≠ ∞ := by
        rintro ⟨q, ⟨x, rfl⟩ | hqp⟩
        · rw [hgt']; exact OnePoint.coe_ne_infty _
        · have hqp' : q = p := mem_singleton_iff.mp hqp
          subst hqp'
          intro hinf
          obtain ⟨x, hx⟩ := hno gt' hinf
          rw [hgt' x] at hx; exact OnePoint.coe_ne_infty _ hx
      let embN : ℕ ≃ₜ (range (OnePoint.some : ℕ → OnePoint ℕ)) :=
        OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph
      have hmem_range : ∀ y : Y, gt' y.1 ∈ range (OnePoint.some : ℕ → OnePoint ℕ) := fun y ↦ by
        cases hval : gt' y.1 using OnePoint.rec with
        | infty => exact absurd hval (hne_inf y)
        | coe n => exact ⟨n, rfl⟩
      let gtilde : C(Y, ℕ) :=
        ⟨fun y ↦ embN.symm ⟨gt' y.1, hmem_range y⟩,
          embN.symm.continuous.comp ((gt'.continuous.comp continuous_subtype_val).subtype_mk
            hmem_range)⟩
      refine ⟨gtilde, fun x ↦ embN.injective (Subtype.ext ?_)⟩
      have h1 : (embN (gtilde (hY x)) : OnePoint ℕ) = gt' (ext.emb x) :=
        congrArg Subtype.val (embN.apply_symm_apply _)
      exact h1.trans (hgt' x)
    have hcrX : IsECompletelyRegular ℕ X :=
      (isECompletelyRegular_nat_iff_zeroDimensional_and_t1 X).mpr ⟨‹_›, ‹_›⟩
    have h2 := ((isECompact_tfae hcrX).out 1 2).mp hX
    have hsurj : Function.Surjective hY := h2 Y hY hhY hY_ext
    obtain ⟨x, hx⟩ := hsurj ⟨p, Or.inr rfl⟩
    exact hp ⟨x, congrArg Subtype.val hx⟩
  · have hN_cpt : IsNCompactSpace (range (OnePoint.some : ℕ → OnePoint ℕ)) :=
      isNCompactSpace_nat.of_isClosedEmbedding
        (OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph).symm.isClosedEmbedding
    have hext_N : IsNCompactSpace ext.carrier :=
      isNCompactSpace_onePoint_nat.trans hext.1
    rcases isEmpty_or_nonempty {p : ext.carrier // p ∉ range ext.emb} with hemp | hne
    · have hsurj : Function.Surjective ext.emb := fun p ↦ by
        by_contra hp; exact hemp.false ⟨p, hp⟩
      exact hext_N.of_isClosedEmbedding
        (ext.isEmbedding.toHomeomorphOfSurjective hsurj).isClosedEmbedding
    · choose f hf_inf hf_fin using fun p : {p : ext.carrier // p ∉ range ext.emb} ↦ hsep p.1 p.2
      have hrange_eq : range ext.emb =
          ⋂ p : {p : ext.carrier // p ∉ range ext.emb},
            (f p) ⁻¹' (range (OnePoint.some : ℕ → OnePoint ℕ)) := by
        ext q; simp only [mem_iInter, mem_preimage, mem_range]
        refine ⟨?_, fun hq ↦ ?_⟩
        · rintro ⟨x, rfl⟩ p
          cases hval : f p (ext.emb x) using OnePoint.rec with
          | infty => exact absurd hval (hf_fin p x)
          | coe n => exact ⟨n, rfl⟩
        · by_contra hq_not
          obtain ⟨n, hn⟩ := hq ⟨q, hq_not⟩
          rw [hf_inf ⟨q, hq_not⟩] at hn
          exact OnePoint.coe_ne_infty n hn
      have hrange_cpt : IsNCompactSpace ↥(range ext.emb) := by
        rw [hrange_eq]
        exact IsECompact.iInter fun p ↦ hext_N.preimage (f p) hN_cpt
      exact hrange_cpt.of_isClosedEmbedding ext.isEmbedding.toHomeomorph.isClosedEmbedding

/-- Remainder separation characterization of realcompactness (Theorem 2.17): a Tychonoff space
$X$ is realcompact iff for every point $p \in v_{\mathbb{R}(\infty)}X \setminus X$, there exists
$f \in C(v_{\mathbb{R}(\infty)}X, \mathbb{R}(\infty))$ with $f(p) = \infty$ and
$f[X] \subseteq \mathbb{R}$. -/
theorem isRealcompactSpace_iff_forall_notMem_range_exists_eq_infty (X : Type u)
    [TopologicalSpace X] [T35Space X] :
    IsRealcompactSpace X ↔
      let ext := hewittECompactExtension (OnePoint ℝ) X
        (isECompletelyRegular_onePoint_real_of_t35Space X)
      ∀ p : ext.carrier, p ∉ range ext.emb →
        ∃ f : C(ext.carrier, OnePoint ℝ), f p = ∞ ∧ ∀ x : X, f (ext.emb x) ≠ ∞ := by
  rw [← isECompact_real_iff_isRealcompactSpace]
  dsimp only
  let ext := hewittECompactExtension (OnePoint ℝ) X
    (isECompletelyRegular_onePoint_real_of_t35Space X)
  have hext := hewittECompactExtension_isHewittECompactExtension
    (isECompletelyRegular_onePoint_real_of_t35Space X)
  have _ : T2Space ext.carrier := hext.1.t2Space
  refine ⟨fun hX p hp ↦ ?_, fun hsep ↦ ?_⟩
  · by_contra hno; push Not at hno
    let Y : Set ext.carrier := range ext.emb ∪ {p}
    let hY : X → Y := fun x ↦ ⟨ext.emb x, Or.inl (mem_range_self x)⟩
    have hhY : IsDenseEmbedding hY := by
      refine ⟨⟨IsInducing.of_comp (ext.continuous_emb.subtype_mk _) continuous_subtype_val
        ext.isEmbedding.isInducing, ?_⟩, fun x y hxy ↦ ext.injective_emb (congrArg Subtype.val hxy)⟩
      rintro ⟨q, hq | hqp⟩
      · obtain ⟨x, rfl⟩ := hq; exact subset_closure (mem_range_self x)
      · have hqp' : q = p := mem_singleton_iff.mp hqp
        subst hqp'
        rw [mem_closure_iff]; intro U hUo hpU
        obtain ⟨W, hWo, rfl⟩ := IsInducing.subtypeVal.isOpen_iff.mp hUo
        obtain ⟨_, ⟨hqW, ⟨x, rfl⟩⟩⟩ := mem_closure_iff.mp (ext.denseRange_emb q) W hWo hpU
        exact ⟨hY x, hqW, mem_range_self x⟩
    have hY_ext : ∀ g : C(X, ℝ), ∃ gtilde : C(Y, ℝ), ∀ x : X, gtilde (hY x) = g x := fun g ↦ by
      let g' : C(X, OnePoint ℝ) := ⟨fun x ↦ (g x : OnePoint ℝ),
        OnePoint.continuous_coe.comp g.continuous⟩
      obtain ⟨gt', hgt'⟩ := hext.2 g'
      have hne_inf : ∀ y : Y, gt' y.1 ≠ ∞ := by
        rintro ⟨q, ⟨x, rfl⟩ | hqp⟩
        · rw [hgt']; exact OnePoint.coe_ne_infty _
        · have hqp' : q = p := mem_singleton_iff.mp hqp
          subst hqp'
          intro hinf
          obtain ⟨x, hx⟩ := hno gt' hinf
          rw [hgt' x] at hx; exact OnePoint.coe_ne_infty _ hx
      let embR : ℝ ≃ₜ (range (OnePoint.some : ℝ → OnePoint ℝ)) :=
        OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph
      have hmem_range : ∀ y : Y, gt' y.1 ∈ range (OnePoint.some : ℝ → OnePoint ℝ) := fun y ↦ by
        cases hval : gt' y.1 using OnePoint.rec with
        | infty => exact absurd hval (hne_inf y)
        | coe r => exact ⟨r, rfl⟩
      let gtilde : C(Y, ℝ) :=
        ⟨fun y ↦ embR.symm ⟨gt' y.1, hmem_range y⟩,
          embR.symm.continuous.comp ((gt'.continuous.comp continuous_subtype_val).subtype_mk
            hmem_range)⟩
      refine ⟨gtilde, fun x ↦ embR.injective (Subtype.ext ?_)⟩
      have h1 : (embR (gtilde (hY x)) : OnePoint ℝ) = gt' (ext.emb x) :=
        congrArg Subtype.val (embR.apply_symm_apply _)
      exact h1.trans (hgt' x)
    have hcrX : IsECompletelyRegular ℝ X :=
      (isECompletelyRegular_real_iff_t35Space X).mpr ‹_›
    have h2 := ((isECompact_tfae hcrX).out 1 2).mp hX
    have hsurj : Function.Surjective hY := h2 Y hY hhY hY_ext
    obtain ⟨x, hx⟩ := hsurj ⟨p, Or.inr rfl⟩
    exact hp ⟨x, congrArg Subtype.val hx⟩
  · have hR_cpt : IsECompact ℝ (range (OnePoint.some : ℝ → OnePoint ℝ)) :=
      (isECompact_self ℝ).of_isClosedEmbedding
        (OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph).symm.isClosedEmbedding
    have hext_R : IsECompact ℝ ext.carrier :=
      isECompact_real_onePoint_real.trans hext.1
    rcases isEmpty_or_nonempty {p : ext.carrier // p ∉ range ext.emb} with hemp | hne
    · have hsurj : Function.Surjective ext.emb := fun p ↦ by
        by_contra hp; exact hemp.false ⟨p, hp⟩
      exact hext_R.of_isClosedEmbedding
        (ext.isEmbedding.toHomeomorphOfSurjective hsurj).isClosedEmbedding
    · choose f hf_inf hf_fin using fun p : {p : ext.carrier // p ∉ range ext.emb} ↦ hsep p.1 p.2
      have hrange_eq : range ext.emb =
          ⋂ p : {p : ext.carrier // p ∉ range ext.emb},
            (f p) ⁻¹' (range (OnePoint.some : ℝ → OnePoint ℝ)) := by
        ext q; simp only [mem_iInter, mem_preimage, mem_range]
        refine ⟨?_, fun hq ↦ ?_⟩
        · rintro ⟨x, rfl⟩ p
          cases hval : f p (ext.emb x) using OnePoint.rec with
          | infty => exact absurd hval (hf_fin p x)
          | coe r => exact ⟨r, rfl⟩
        · by_contra hq_not
          obtain ⟨r, hr⟩ := hq ⟨q, hq_not⟩
          rw [hf_inf ⟨q, hq_not⟩] at hr
          exact OnePoint.coe_ne_infty r hr
      have hrange_cpt : IsECompact ℝ ↥(range ext.emb) := by
        rw [hrange_eq]
        exact IsECompact.iInter fun p ↦ hext_R.preimage (f p) hR_cpt
      exact hrange_cpt.of_isClosedEmbedding ext.isEmbedding.toHomeomorph.isClosedEmbedding

end EvaluationEmbeddings

end Papers.arxiv_2408_01461
