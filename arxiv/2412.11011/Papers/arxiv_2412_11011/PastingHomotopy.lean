module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Santos Monteiro, "Algebraic
   Topology Without Open Sets: A Net Approach to Homotopy Theory in Limit Spaces",
   arXiv:2412.11011 (v2), https://arxiv.org/abs/2412.11011v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_11011.ContinuousConvergence

/-!
# Restriction, Pasting Lemma, Path Concatenation, Homotopy, and `HoLimCat`

Continuity of domain restrictions and codomain corestrictions, local continuity on subspaces and
open subsets, the Pasting Lemma for closed binary covers of limit spaces via net-collapsing
mixings, continuity of piecewise path concatenation `pathConcatFun`, exponential currying and
uncurrying of homotopies, the homotopy equivalence relation, composition preservation, and the
homotopy category `HoLimCat` for Sections 3.1--3.2 of `arXiv:2412.11011v2` (Rodrigo Santos
Monteiro).

## Main declarations

- `Papers.arxiv_2412_11011.Preconvergence.IsContinuous.restrict`,
  `Preconvergence.IsContinuous.codRestrict`,
  `Preconvergence.isContinuous_restrict_of_forall_isContinuousAt`,
  `Preconvergence.IsOpen.isContinuousAt_of_isContinuous_restrict`: restriction, corestriction, and
  pointwise continuity criteria on subspaces.
- `Papers.arxiv_2412_11011.Preconvergence.IsLimit.isContinuous_of_isClosed_cover`,
  `ConvergenceSpace.isContinuous_of_isClosed_cover`,
  `Preconvergence.IsLimit.isContinuous_pathConcatFun`, `Preconvergence.Path.trans`,
  `ConvergenceSpace.Path.trans`: the Pasting Lemma for limit spaces and path concatenation.
- `Papers.arxiv_2412_11011.ConvergenceSpace.Homotopy.uncurryEquiv`, `Homotopy.refl`,
  `Homotopy.symm`, `Homotopy.trans`, `Homotopy.hcomp`, `Homotopic.equivalence`, `Homotopic.setoid`,
  `Homotopic.compLeft`, `CategoryTheory.HoLimCat.instCategory`,
  `CategoryTheory.HoLimCat.quotientFunctor`: curried/uncurried homotopies, homotopy equivalence and
  composition congruences, and the homotopy category of limit spaces.

## Source correspondence

- Preprint: Rodrigo Santos Monteiro, `arXiv:2412.11011v2` (`TCC-Arxiv.tex`, Sections 3.1--3.2):
  `\label{sec3.1}`,
  `\label{comp}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11011

open _root_.Filter _root_.Set _root_.Topology Topology
open scoped Filter

/-! ### Section 3.1: Directed Tail Sets, Restriction, Pasting Lemma, and Path Concatenation -/

section RestrictionAndPasting

universe u v w

namespace Topology

section TailDomain

variable {D X : Type*} [Preorder D]

/-- For `a : D` in an upward-directed preorder, the upper tail `Set.Ici a` (`a^↑`) is nonempty. -/
scoped instance instNonemptyIci (a : D) : Nonempty ↥(Set.Ici a) := ⟨⟨a, le_rfl⟩⟩

/-- For `a : D` in an upward-directed preorder, the upper tail `Set.Ici a` (`a^↑`) is upward
directed. -/
scoped instance instIsDirectedIci [IsDirected D (· ≤ ·)] (a : D) :
    IsDirected ↥(Set.Ici a) (· ≤ ·) where
  directed x y :=
    let ⟨c, hxc, hyc⟩ := exists_ge_ge x.1 y.1
    ⟨⟨c, x.2.trans hxc⟩, hxc, hyc⟩

/-- Restricting a net `φ : D → X` to an upper tail `Set.Ici a` preserves `inducedNetFilter`. -/
@[simp, grind =] theorem inducedNetFilter_restrict_Ici [IsDirected D (· ≤ ·)] (φ : D → X) (a : D) :
    inducedNetFilter ((Set.Ici a).domRestrict φ) = inducedNetFilter φ := by
  have _ : Nonempty D := ⟨a⟩
  ext A; rw [mem_inducedNetFilter_iff, mem_inducedNetFilter_iff]
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨b.1, fun d hbd ↦ hb ⟨d, b.2.trans hbd⟩ hbd⟩, fun ⟨d', hd'⟩ ↦ ?_⟩
  obtain ⟨c, hac, hd'c⟩ := exists_ge_ge a d'
  exact ⟨⟨c, hac⟩, fun d hcd ↦ hd' d.1 (hd'c.trans hcd)⟩

/-- Restricting a net `φ : D → X` to `Set.Ici a` yields an Aarnes--Andenaes subnet of `φ`. -/
theorem isAASubnet_restrict_Ici [IsDirected D (· ≤ ·)] (φ : D → X) (a : D) :
    IsAASubnet φ ((Set.Ici a).domRestrict φ) := by
  rw [isAASubnet_iff_le, inducedNetFilter_restrict_Ici]

/-- Any net `φ : D → X` is also an Aarnes--Andenaes subnet of its tail restriction
`(Ici a).domRestrict φ`. -/
theorem isAASubnet_of_restrict_Ici [IsDirected D (· ≤ ·)] (φ : D → X) (a : D) :
    IsAASubnet ((Set.Ici a).domRestrict φ) φ := by
  rw [isAASubnet_iff_le, inducedNetFilter_restrict_Ici]

end TailDomain

end Topology

namespace Preconvergence

section RestrictionAndCorestriction

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- Domain restriction `S.domRestrict f` of a continuous map `f : (X, L) → (Y, L')` is continuous
on `L.subspace S`. -/
theorem IsContinuous.restrict {L : Preconvergence X} {L' : Preconvergence Y} {f : X → Y}
    (hf : IsContinuous L L' f) (S : Set X) :
    IsContinuous (L.subspace S) L' (S.domRestrict f) :=
  hf.comp (L.isContinuous_subspace_val S)

/-- Codomain corestriction `Set.codRestrict f B hB` of a continuous map `f : (X, L) → (Y, L')`
landing in `B : Set Y` is continuous into `L'.subspace B`. -/
theorem IsContinuous.codRestrict {L : Preconvergence X} {L' : Preconvergence Y} {f : X → Y}
    (hf : IsContinuous L L' f) (B : Set Y) (hB : ∀ x, f x ∈ B) :
    IsContinuous L (L'.subspace B) (Set.codRestrict f B hB) :=
  isContinuous_subspace_rng_iff.mpr hf

namespace ContinuousMap

/-- Domain restriction of a bundled `Preconvergence.ContinuousMap` to `S : Set X`. -/
def restrict {L : Preconvergence X} {L' : Preconvergence Y} (f : ContinuousMap L L')
    (S : Set X) : ContinuousMap (L.subspace S) L' :=
  ⟨S.domRestrict f, f.isContinuous.restrict S⟩
theorem restrict_def {L : Preconvergence X} {L' : Preconvergence Y} (f : ContinuousMap L L')
    (S : Set X) : f.restrict S = ⟨S.domRestrict f, f.isContinuous.restrict S⟩ := rfl
theorem coe_restrict {L : Preconvergence X} {L' : Preconvergence Y} (f : ContinuousMap L L')
    (S : Set X) : ⇑(f.restrict S) = S.domRestrict f := rfl
@[simp, grind =] theorem restrict_apply {L : Preconvergence X} {L' : Preconvergence Y}
    (f : ContinuousMap L L') (S : Set X) (x : ↥S) : f.restrict S x = f x.1 := rfl

/-- Codomain corestriction of a bundled `Preconvergence.ContinuousMap` to `B : Set Y`. -/
def codRestrict {L : Preconvergence X} {L' : Preconvergence Y} (f : ContinuousMap L L')
    (B : Set Y) (hB : ∀ x, f x ∈ B) : ContinuousMap L (L'.subspace B) :=
  ⟨Set.codRestrict f B hB, f.isContinuous.codRestrict B hB⟩
theorem codRestrict_def {L : Preconvergence X} {L' : Preconvergence Y} (f : ContinuousMap L L')
    (B : Set Y) (hB : ∀ x, f x ∈ B) :
    f.codRestrict B hB = ⟨Set.codRestrict f B hB, f.isContinuous.codRestrict B hB⟩ := rfl
theorem coe_codRestrict {L : Preconvergence X} {L' : Preconvergence Y} (f : ContinuousMap L L')
    (B : Set Y) (hB : ∀ x, f x ∈ B) : ⇑(f.codRestrict B hB) = Set.codRestrict f B hB := rfl
@[simp, grind =] theorem codRestrict_val_apply {L : Preconvergence X} {L' : Preconvergence Y}
    (f : ContinuousMap L L') (B : Set Y) (hB : ∀ x, f x ∈ B) (x : X) :
    (f.codRestrict B hB x).1 = f x := rfl

end ContinuousMap

/-- If `f : X → Y` is continuous at every point of `S : Set X`, then `S.domRestrict f` is
continuous from `L.subspace S` to `L'`. -/
theorem isContinuous_restrict_of_forall_isContinuousAt {L : Preconvergence X}
    {L' : Preconvergence Y} {f : X → Y} {S : Set X}
    (hf : ∀ x ∈ S, IsContinuousAt L L' f x) :
    IsContinuous (L.subspace S) L' (S.domRestrict f) := by
  rw [isContinuous_iff]; intro F _ x hFx
  rw [convergesFilter_subspace_iff] at hFx
  exact (L'.convergesFilter_congr Filter.map_map).mp (hf x.1 x.2 hFx)

/-- If `S : Set X` is `L`-open and `S.domRestrict f` is continuous from `L.subspace S` to `L'`,
then `f` is continuous at every point of `S`. -/
theorem IsOpen.isContinuousAt_of_isContinuous_restrict {L : Preconvergence X}
    {L' : Preconvergence Y} {f : X → Y} {S : Set X} (hS : L.IsOpen S)
    (hf : IsContinuous (L.subspace S) L' (S.domRestrict f)) :
    ∀ x ∈ S, IsContinuousAt L L' f x := by
  intro x hx F hF hFx
  have hSF : S ∈ F := hS hx F hFx
  have hmap : Filter.map (Subtype.val : ↥S → X) (Filter.comap Subtype.val F) = F := by
    rw [Filter.map_comap_of_mem]; simpa only [Subtype.range_coe_subtype, ofPred_mem_eq] using hSF
  have _ : (Filter.comap (Subtype.val : ↥S → X) F).NeBot :=
    Filter.neBot_iff.mpr fun hbot ↦ hF.ne (by rw [← hmap, hbot, Filter.map_bot])
  have hsub : (L.subspace S).ConvergesFilter (Filter.comap Subtype.val F) ⟨x, hx⟩ := by
    rw [convergesFilter_subspace_iff]; exact (L.convergesFilter_congr hmap.symm).mp hFx
  have heq : Filter.map (S.domRestrict f) (Filter.comap Subtype.val F) = Filter.map f F := by
    change Filter.map (f ∘ Subtype.val) (Filter.comap Subtype.val F) = Filter.map f F
    rw [← Filter.map_map, hmap]
  exact (L'.convergesFilter_congr heq).mp (hf hsub)

end RestrictionAndCorestriction

section PastingAndPaths

variable {X : Type u} {Y : Type v}

/-- Universe-polymorphic net-mixing stability for any limit preconvergence `L`. -/
theorem IsLimit.convergesNet_of_isNetMixing {L : Preconvergence X} (hL : L.IsLimit)
    {D : Type*} [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D] {φ ψ ρ : D → X} {x : X}
    (hφ : L.ConvergesNet φ x) (hψ : L.ConvergesNet ψ x) (hmix : IsNetMixing φ ψ ρ) :
    L.ConvergesNet ρ x := by
  rw [convergesNet_iff] at hφ hψ ⊢
  exact (isLimit_iff_filter.mp hL).2.1 hmix.inducedNetFilter_le_sup (hL.2.sup hφ hψ)

private lemma convergesNet_of_compl_mem {LX : Preconvergence X} {LY : Preconvergence Y}
    {A B : Set X} {f : X → Y} (hB : LX.IsClosed B) (hAB : A ∪ B = Set.univ)
    (hfA : IsContinuous (LX.subspace A) LY (A.domRestrict f))
    {φ : Net X} {x : X} (hφ : LX.ConvergesNet φ.toFun x) (hxBc : x ∈ Bᶜ) :
    LY.ConvergesNet (f ∘ φ.toFun) (f x) := by
  have hsub : Bᶜ ⊆ A := fun z hz ↦
    (Set.eq_univ_iff_forall.mp hAB z).resolve_right (show z ∉ B from hz)
  have hxA : x ∈ A := hsub hxBc
  obtain ⟨a, ha⟩ := (φ.mem_inducedFilter_iff).mp ((isOpen_iff_forall_net LX).mp hB x hxBc φ hφ)
  let ψA : ↥(Set.Ici a) → ↥A := fun d ↦ ⟨φ.toFun d.1, hsub (ha d.1 d.2)⟩
  have hψA_val : Subtype.val ∘ ψA = (Set.Ici a).domRestrict φ.toFun := rfl
  have hψA : (LX.subspace A).ConvergesNet ψA ⟨x, hxA⟩ := by
    rw [convergesNet_subspace_iff, hψA_val]
    exact (LX.convergesNet_congr_filter (inducedNetFilter_restrict_Ici φ.toFun a)).mpr hφ
  have hfψA : LY.ConvergesNet (A.domRestrict f ∘ ψA) (A.domRestrict f ⟨x, hxA⟩) :=
    hfA.convergesNet hψA
  have heq : A.domRestrict f ∘ ψA = (Set.Ici a).domRestrict (f ∘ φ.toFun) := rfl
  rw [heq] at hfψA
  exact (LY.convergesNet_congr_filter (inducedNetFilter_restrict_Ici (f ∘ φ.toFun) a)).mp hfψA

/-- Pasting lemma for limit preconvergence spaces: if `X = A ∪ B` for `LX`-closed subsets `A` and
`B` and both `A.domRestrict f` and `B.domRestrict f` are continuous into a limit space `(Y, LY)`,
then `f` is continuous, proved via Monteiro's net-collapsing mixing construction on `A ∩ B`. -/
theorem IsLimit.isContinuous_of_isClosed_cover {LX : Preconvergence X} {LY : Preconvergence Y}
    (hLX : LX.IsLimit) (hLY : LY.IsLimit) {A B : Set X} {f : X → Y}
    (hA : LX.IsClosed A) (hB : LX.IsClosed B) (hAB : A ∪ B = Set.univ)
    (hfA : IsContinuous (LX.subspace A) LY (A.domRestrict f))
    (hfB : IsContinuous (LX.subspace B) LY (B.domRestrict f)) :
    IsContinuous LX LY f := by
  classical
  refine isContinuous_iff_forall_net.mpr fun φ x hφ ↦ ?_
  by_cases hxB : x ∈ B
  · by_cases hxA : x ∈ A
    · let ψA : φ.Dom → ↥A := fun d ↦
        if hd : φ.toFun d ∈ A then ⟨φ.toFun d, hd⟩ else ⟨x, hxA⟩
      let ψB : φ.Dom → ↥B := fun d ↦
        if hd : φ.toFun d ∈ B then ⟨φ.toFun d, hd⟩ else ⟨x, hxB⟩
      have hmixA : IsNetMixing φ.toFun (fun _ : φ.Dom ↦ x) (Subtype.val ∘ ψA) := fun d ↦ by
        by_cases hd : φ.toFun d ∈ A <;> [exact Or.inl (by simp [ψA, hd]);
          exact Or.inr (by simp [ψA, hd])]
      have hmixB : IsNetMixing φ.toFun (fun _ : φ.Dom ↦ x) (Subtype.val ∘ ψB) := fun d ↦ by
        by_cases hd : φ.toFun d ∈ B <;> [exact Or.inl (by simp [ψB, hd]);
          exact Or.inr (by simp [ψB, hd])]
      have hψA : (LX.subspace A).ConvergesNet ψA ⟨x, hxA⟩ :=
        (convergesNet_subspace_iff LX A ψA ⟨x, hxA⟩).mpr
          (hLX.convergesNet_of_isNetMixing hφ (hLX.1.1.convergesNet x) hmixA)
      have hψB : (LX.subspace B).ConvergesNet ψB ⟨x, hxB⟩ :=
        (convergesNet_subspace_iff LX B ψB ⟨x, hxB⟩).mpr
          (hLX.convergesNet_of_isNetMixing hφ (hLX.1.1.convergesNet x) hmixB)
      have hfψA : LY.ConvergesNet (A.domRestrict f ∘ ψA) (f x) := hfA.convergesNet hψA
      have hfψB : LY.ConvergesNet (B.domRestrict f ∘ ψB) (f x) := hfB.convergesNet hψB
      have hmixY : IsNetMixing (A.domRestrict f ∘ ψA) (B.domRestrict f ∘ ψB) (f ∘ φ.toFun) :=
        fun d ↦ by
          by_cases hdA : φ.toFun d ∈ A
          · exact Or.inl (by simp [ψA, hdA])
          · have hdB : φ.toFun d ∈ B :=
              (Set.eq_univ_iff_forall.mp hAB (φ.toFun d)).resolve_left hdA
            exact Or.inr (by simp [ψB, hdB])
      exact hLY.convergesNet_of_isNetMixing hfψA hfψB hmixY
    · exact convergesNet_of_compl_mem hA (Set.union_comm A B ▸ hAB) hfB hφ hxA
  · exact convergesNet_of_compl_mem hB hAB hfA hφ hxB

/-- Closedness in `ofTopologicalSpace T` agrees with topological closedness. -/
@[simp] theorem isClosed_ofTopologicalSpace_iff [TopologicalSpace X] {S : Set X} :
    (ofTopologicalSpace X).IsClosed S ↔ _root_.IsClosed S := by
  rw [isClosed_iff, isOpen_ofTopologicalSpace_iff, isOpen_compl_iff]
/-- Subspace preconvergence of `ofTopologicalSpace T` is `ofTopologicalSpace ↥S`. -/
@[simp] theorem ofTopologicalSpace_subspace [TopologicalSpace X] (S : Set X) :
    (ofTopologicalSpace X).subspace S = ofTopologicalSpace ↥S :=
  ext_convergesFilter fun F _ x ↦ by
    rw [convergesFilter_subspace_iff, convergesFilter_ofTopologicalSpace_iff,
      convergesFilter_ofTopologicalSpace_iff, nhds_induced, Filter.map_le_iff_le_comap]
/-- Subspace preconvergence commutes with `ofConvergenceSpace`. -/
@[simp] theorem ofConvergenceSpace_subspace [ConvergenceSpace X] (S : Set X) :
    @ofConvergenceSpace ↥S (ConvergenceSpace.subspace S) = (ofConvergenceSpace X).subspace S :=
  ext_convergesFilter fun F _ x ↦ by
    let _ : ConvergenceSpace ↥S := ConvergenceSpace.subspace S
    rw [convergesFilter_ofConvergenceSpace_iff, ConvergenceSpace.converges_subspace_iff,
      convergesFilter_subspace_iff, convergesFilter_ofConvergenceSpace_iff]
/-- Product preconvergence of `ofTopologicalSpace` agrees with `ofTopologicalSpace` on the
product topology. -/
@[simp] theorem ofTopologicalSpace_prod (S : Type u) (T : Type v)
    [TopologicalSpace S] [TopologicalSpace T] :
    ofTopologicalSpace (S × T) = (ofTopologicalSpace S).prod (ofTopologicalSpace T) :=
  ext_convergesFilter fun F _ ⟨s, t⟩ ↦ by
    rw [convergesFilter_ofTopologicalSpace_iff, convergesFilter_prod_iff,
      convergesFilter_ofTopologicalSpace_iff, convergesFilter_ofTopologicalSpace_iff,
      nhds_prod_eq, Filter.le_prod]; rfl

/-- Continuity of piecewise path concatenation `pathConcatFun γ γ'` into a limit preconvergence
space `(X, L)` when `γ 1 = γ' 0`, proved via the Pasting Lemma on `[0, 1/2]` and `[1/2, 1]`. -/
theorem IsLimit.isContinuous_pathConcatFun {L : Preconvergence X} (hL : L.IsLimit)
    {γ γ' : unitInterval → X} (hγ : IsContinuous (ofTopologicalSpace unitInterval) L γ)
    (hγ' : IsContinuous (ofTopologicalSpace unitInterval) L γ') (hjoin : γ 1 = γ' 0) :
    IsContinuous (ofTopologicalSpace unitInterval) L (pathConcatFun γ γ') := by
  let A : Set unitInterval := {t : unitInterval | (t : ℝ) ≤ 1 / 2}
  let B : Set unitInterval := {t : unitInterval | 1 / 2 ≤ (t : ℝ)}
  have hA : (ofTopologicalSpace unitInterval).IsClosed A :=
    isClosed_ofTopologicalSpace_iff.mpr (isClosed_le continuous_subtype_val continuous_const)
  have hB : (ofTopologicalSpace unitInterval).IsClosed B :=
    isClosed_ofTopologicalSpace_iff.mpr (isClosed_le continuous_const continuous_subtype_val)
  have hAB : A ∪ B = Set.univ := eq_univ_of_forall fun t ↦ le_total (t : ℝ) (1 / 2)
  let dL : ↥A → unitInterval := fun t ↦
    ⟨2 * (t.1 : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.1.2.1, t.2⟩⟩
  let dR : ↥B → unitInterval := fun t ↦
    ⟨2 * (t.1 : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨t.2, t.1.2.2⟩⟩
  have hcL : Continuous dL := Continuous.subtype_mk
    (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)) _
  have hcR : Continuous dR := Continuous.subtype_mk
    ((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).sub
      continuous_const) _
  have hfA : IsContinuous ((ofTopologicalSpace unitInterval).subspace A) L
      (A.domRestrict (pathConcatFun γ γ')) := by
    rw [ofTopologicalSpace_subspace, show A.domRestrict (pathConcatFun γ γ') = γ ∘ dL by
      ext t; exact pathConcatFun_of_le_half γ γ' t.2]
    exact hγ.comp (isContinuous_ofTopologicalSpace_iff.mpr hcL)
  have hfB : IsContinuous ((ofTopologicalSpace unitInterval).subspace B) L
      (B.domRestrict (pathConcatFun γ γ')) := by
    rw [ofTopologicalSpace_subspace, show B.domRestrict (pathConcatFun γ γ') = γ' ∘ dR by
      ext t; exact pathConcatFun_of_half_le γ γ' hjoin t.2]
    exact hγ'.comp (isContinuous_ofTopologicalSpace_iff.mpr hcR)
  exact (isLimit_ofTopologicalSpace unitInterval).isContinuous_of_isClosed_cover
    hL hA hB hAB hfA hfB

namespace Path
/-- Concatenation `γ.trans hL γ'` (`γ * γ'`) of paths in a limit preconvergence space `(X, L)`. -/
noncomputable def trans {L : Preconvergence X} {x y z : X} (hL : L.IsLimit)
    (γ : Path L x y) (γ' : Path L y z) : Path L x z where
  toContinuousMap := ⟨pathConcatFun γ γ',
    hL.isContinuous_pathConcatFun γ.isContinuous γ'.isContinuous
      (γ.apply_one.trans γ'.apply_zero.symm)⟩
  source' := (pathConcatFun_zero γ γ').trans γ.apply_zero
  target' := (pathConcatFun_one γ γ').trans γ'.apply_one
theorem trans_def {L : Preconvergence X} {x y z : X} (hL : L.IsLimit)
    (γ : Path L x y) (γ' : Path L y z) :
    (γ.trans hL γ').toContinuousMap = ⟨pathConcatFun γ γ',
      hL.isContinuous_pathConcatFun γ.isContinuous γ'.isContinuous
        (γ.apply_one.trans γ'.apply_zero.symm)⟩ := rfl
theorem coe_trans {L : Preconvergence X} {x y z : X} (hL : L.IsLimit)
    (γ : Path L x y) (γ' : Path L y z) : ⇑(γ.trans hL γ') = pathConcatFun ⇑γ ⇑γ' := rfl
@[simp, grind =] theorem trans_apply {L : Preconvergence X} {x y z : X} (hL : L.IsLimit)
    (γ : Path L x y) (γ' : Path L y z) (t : unitInterval) :
    γ.trans hL γ' t = pathConcatFun ⇑γ ⇑γ' t := rfl
theorem trans_of_le_half {L : Preconvergence X} {x y z : X} (hL : L.IsLimit)
    (γ : Path L x y) (γ' : Path L y z) {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    γ.trans hL γ' t =
      γ ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩ :=
  pathConcatFun_of_le_half γ γ' ht
theorem trans_of_half_le {L : Preconvergence X} {x y z : X} (hL : L.IsLimit)
    (γ : Path L x y) (γ' : Path L y z) {t : unitInterval} (ht : 1 / 2 ≤ (t : ℝ)) :
    γ.trans hL γ' t =
      γ' ⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht, t.2.2⟩⟩ :=
  pathConcatFun_of_half_le γ γ' (γ.apply_one.trans γ'.apply_zero.symm) ht
end Path
end PastingAndPaths
end Preconvergence

/-! ### Section 3.1--3.2 on `ConvergenceSpace`: Pasting, Path Concatenation, Homotopy, `HoLimCat` -/

namespace ConvergenceSpace
open _root_.ConvergenceSpace
open _root_.ConvergenceSpace (ContinuousMap)
variable {X : Type u} {Y : Type v} {Z : Type w}

/-- Openness in `ofTopologicalSpace T` agrees with topological openness. -/
@[simp] theorem isOpen_ofTopologicalSpace_iff {T : Type u} [TopologicalSpace T] {S : Set T} :
    @ConvergenceSpace.IsOpen T (ofTopologicalSpace T) S ↔ _root_.IsOpen S := by
  let _ : ConvergenceSpace T := ofTopologicalSpace T
  rw [isOpen_def, Preconvergence.ofConvergenceSpace_ofTopologicalSpace,
    Preconvergence.isOpen_ofTopologicalSpace_iff]
/-- Closedness in `ofTopologicalSpace T` agrees with topological closedness. -/
@[simp] theorem isClosed_ofTopologicalSpace_iff {T : Type u} [TopologicalSpace T] {S : Set T} :
    @ConvergenceSpace.IsClosed T (ofTopologicalSpace T) S ↔ _root_.IsClosed S := by
  let _ : ConvergenceSpace T := ofTopologicalSpace T
  rw [isClosed_def, Preconvergence.ofConvergenceSpace_ofTopologicalSpace,
    Preconvergence.isClosed_ofTopologicalSpace_iff]
/-- Subspace convergence structure of `ofTopologicalSpace T` is `ofTopologicalSpace ↥S`. -/
@[simp] theorem subspace_ofTopologicalSpace {T : Type u} [TopologicalSpace T] (S : Set T) :
    @ConvergenceSpace.subspace T (ofTopologicalSpace T) S = ofTopologicalSpace ↥S := by
  let _ : ConvergenceSpace T := ofTopologicalSpace T
  refine ConvergenceSpace.ext fun F x ↦ ?_
  rw [converges_subspace_iff, converges_ofTopologicalSpace_iff,
    converges_ofTopologicalSpace_iff, nhds_induced, Filter.map_le_iff_le_comap]
/-- `ofTopologicalSpace` commutes with binary Cartesian products. -/
@[scoped simp] theorem ofTopologicalSpace_prod (S : Type u) (T : Type v)
    [TopologicalSpace S] [TopologicalSpace T] :
    @_root_.ConvergenceSpace.ofTopologicalSpace (S × T) _ =
      @_root_.ConvergenceSpace.instConvergenceSpaceProd S T
        (ofTopologicalSpace S) (ofTopologicalSpace T) :=
  ConvergenceSpace.ext fun F ⟨s, t⟩ ↦ by
    rw [converges_ofTopologicalSpace_iff,
      @converges_prod_iff S T (ofTopologicalSpace S) (ofTopologicalSpace T) F (s, t),
      converges_ofTopologicalSpace_iff, converges_ofTopologicalSpace_iff,
      nhds_prod_eq, Filter.le_prod]; rfl

/-- Domain restriction `S.domRestrict f` of a continuous map between `ConvergenceSpace`s is
continuous on `ConvergenceSpace.subspace S`. -/
theorem IsContinuous.restrict [ConvergenceSpace X] [ConvergenceSpace Y] {f : X → Y}
    (hf : _root_.ConvergenceSpace.IsContinuous f) (S : Set X) :
    @_root_.ConvergenceSpace.IsContinuous ↥S Y (ConvergenceSpace.subspace S) _
      (S.domRestrict f) := by
  let _ : ConvergenceSpace ↥S := ConvergenceSpace.subspace S
  exact hf.comp (isContinuous_subtype_val S)

/-- Pasting lemma for `ConvergenceSpace`s (`TCC-Arxiv.tex:1744`): if `X = A ∪ B` for closed subsets
`A` and `B` and `A.domRestrict f` and `B.domRestrict f` are continuous, then `f` is continuous. -/
theorem isContinuous_of_isClosed_cover [ConvergenceSpace X] [ConvergenceSpace Y]
    {A B : Set X} {f : X → Y}
    (hA : ConvergenceSpace.IsClosed A) (hB : ConvergenceSpace.IsClosed B) (hAB : A ∪ B = Set.univ)
    (hfA : @_root_.ConvergenceSpace.IsContinuous ↥A Y (ConvergenceSpace.subspace A) _
      (A.domRestrict f))
    (hfB : @_root_.ConvergenceSpace.IsContinuous ↥B Y (ConvergenceSpace.subspace B) _
      (B.domRestrict f)) : _root_.ConvergenceSpace.IsContinuous f := by
  rw [← Preconvergence.isContinuous_ofConvergenceSpace_iff]
  refine (Preconvergence.isLimit_ofConvergenceSpace X).isContinuous_of_isClosed_cover
    (Preconvergence.isLimit_ofConvergenceSpace Y) hA hB hAB ?_ ?_
  · let _ : ConvergenceSpace ↥A := ConvergenceSpace.subspace A
    rwa [← Preconvergence.ofConvergenceSpace_subspace A,
      Preconvergence.isContinuous_ofConvergenceSpace_iff]
  · let _ : ConvergenceSpace ↥B := ConvergenceSpace.subspace B
    rwa [← Preconvergence.ofConvergenceSpace_subspace B,
      Preconvergence.isContinuous_ofConvergenceSpace_iff]

/-- Continuity of `pathConcatFun γ γ'` into any `ConvergenceSpace X` when `γ 1 = γ' 0`. -/
theorem isContinuous_pathConcatFun [ConvergenceSpace X] {γ γ' : unitInterval → X}
    (hγ : @_root_.ConvergenceSpace.IsContinuous unitInterval X
      (ofTopologicalSpace unitInterval) _ γ)
    (hγ' : @_root_.ConvergenceSpace.IsContinuous unitInterval X
      (ofTopologicalSpace unitInterval) _ γ')
    (hjoin : γ 1 = γ' 0) :
    @_root_.ConvergenceSpace.IsContinuous unitInterval X
      (ofTopologicalSpace unitInterval) _ (pathConcatFun γ γ') := by
  let _ : ConvergenceSpace unitInterval := ofTopologicalSpace unitInterval
  rw [← Preconvergence.isContinuous_ofConvergenceSpace_iff,
    Preconvergence.ofConvergenceSpace_ofTopologicalSpace] at hγ hγ' ⊢
  exact (Preconvergence.isLimit_ofConvergenceSpace X).isContinuous_pathConcatFun hγ hγ' hjoin

namespace Path
variable [ConvergenceSpace X] [ConvergenceSpace Y]
/-- Concatenation `γ.trans γ'` (`γ * γ'`) of paths in a `ConvergenceSpace X`. -/
noncomputable def trans {x y z : X} (γ : Path x y) (γ' : Path y z) : Path x z where
  toContinuousMap :=
    let _ : ConvergenceSpace unitInterval := ofTopologicalSpace unitInterval
    ⟨pathConcatFun γ γ', isContinuous_pathConcatFun γ.isContinuous γ'.isContinuous
      (γ.apply_one.trans γ'.apply_zero.symm)⟩
  source' := (pathConcatFun_zero γ γ').trans γ.apply_zero
  target' := (pathConcatFun_one γ γ').trans γ'.apply_one
theorem trans_def {x y z : X} (γ : Path x y) (γ' : Path y z) :
    (γ.trans γ').toContinuousMap =
      @_root_.ConvergenceSpace.ContinuousMap.mk unitInterval X (ofTopologicalSpace unitInterval) _
        (pathConcatFun γ γ') (isContinuous_pathConcatFun γ.isContinuous γ'.isContinuous
          (γ.apply_one.trans γ'.apply_zero.symm)) := rfl
theorem coe_trans {x y z : X} (γ : Path x y) (γ' : Path y z) :
    ⇑(γ.trans γ') = pathConcatFun ⇑γ ⇑γ' := rfl
@[simp, grind =] theorem trans_apply {x y z : X} (γ : Path x y) (γ' : Path y z)
    (t : unitInterval) : (γ.trans γ') t = pathConcatFun ⇑γ ⇑γ' t := rfl
theorem trans_of_le_half {x y z : X} (γ : Path x y) (γ' : Path y z) {t : unitInterval}
    (ht : (t : ℝ) ≤ 1 / 2) :
    (γ.trans γ') t =
      γ ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩ :=
  pathConcatFun_of_le_half γ γ' ht
theorem trans_of_half_le {x y z : X} (γ : Path x y) (γ' : Path y z) {t : unitInterval}
    (ht : 1 / 2 ≤ (t : ℝ)) :
    (γ.trans γ') t =
      γ' ⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht, t.2.2⟩⟩ :=
  pathConcatFun_of_half_le γ γ' (γ.apply_one.trans γ'.apply_zero.symm) ht
@[simp, grind =] theorem map_trans {x y z : X} (f : ContinuousMap X Y)
    (γ : Path x y) (γ' : Path y z) :
    Path.map f (γ.trans γ') = (Path.map f γ).trans (Path.map f γ') := by
  apply DFunLike.ext; intro t; by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [map_apply, trans_apply, trans_apply, pathConcatFun_of_le_half _ _ ht,
      pathConcatFun_of_le_half _ _ ht, map_apply]
  · have ht' := not_le.mp ht
    rw [map_apply, trans_apply, trans_apply, pathConcatFun_of_half_lt _ _ ht',
      pathConcatFun_of_half_lt _ _ ht', map_apply]
end Path

namespace Homotopy
variable [ConvergenceSpace X] [ConvergenceSpace Y] [ConvergenceSpace Z]

/-- Exponential uncurrying equivalence between curried homotopies `H : [0, 1] → C(X, Y)` and
traditional homotopies `K : [0, 1] × X → Y` (`TCC-Arxiv.tex:1799-1803`). -/
def uncurryEquiv {f g : ContinuousMap X Y} :
    Homotopy f g ≃
      {K : @ContinuousMap (unitInterval × X) Y
          (@instConvergenceSpaceProd unitInterval X (ofTopologicalSpace unitInterval) _) _ //
        (∀ x : X, K (0, x) = f x) ∧ (∀ x : X, K (1, x) = g x)} := by
  let _ : ConvergenceSpace unitInterval := ofTopologicalSpace unitInterval
  exact
    { toFun := fun H ↦ ⟨⟨fun p ↦ H p.1 p.2,
          (isContinuous_uncurry H.isContinuous).comp (isContinuous_snd.prodMk isContinuous_fst)⟩,
        fun x ↦ by change H 0 x = f x; rw [H.apply_zero],
        fun x ↦ by change H 1 x = g x; rw [H.apply_one]⟩
      invFun := fun K ↦
        { toContinuousMap := ⟨_, isContinuous_curry
            (K.1.isContinuous.comp (isContinuous_snd.prodMk isContinuous_fst))⟩
          map_zero := by ext x; exact K.2.1 x
          map_one := by ext x; exact K.2.2 x }
      left_inv := fun _ ↦ by ext t x; rfl
      right_inv := fun _ ↦ by apply Subtype.ext; ext ⟨t, x⟩; rfl }
@[simp, grind =] theorem uncurryEquiv_apply {f g : ContinuousMap X Y} (H : Homotopy f g)
    (p : unitInterval × X) : (uncurryEquiv H).1 p = H p.1 p.2 := rfl
@[simp, grind =] theorem uncurryEquiv_symm_apply {f g : ContinuousMap X Y}
    (K : {K : @ContinuousMap (unitInterval × X) Y
        (@instConvergenceSpaceProd unitInterval X (ofTopologicalSpace unitInterval) _) _ //
      (∀ x : X, K (0, x) = f x) ∧ (∀ x : X, K (1, x) = g x)})
    (t : unitInterval) (x : X) : uncurryEquiv.symm K t x = K.1 (t, x) := rfl

/-- Constant homotopy from `f` to `f` (`TCC-Arxiv.tex:1813`). -/
def refl (f : ContinuousMap X Y) : Homotopy f f := ⟨(Path.refl f).toContinuousMap, rfl, rfl⟩
theorem refl_def (f : ContinuousMap X Y) :
    Homotopy.refl f = ⟨(Path.refl f).toContinuousMap, rfl, rfl⟩ := rfl
@[simp, grind =] theorem refl_apply (f : ContinuousMap X Y) (t : unitInterval) :
    Homotopy.refl f t = f := rfl

/-- Reversed homotopy from `g` to `f` (`TCC-Arxiv.tex:1815`). -/
def symm {f g : ContinuousMap X Y} (H : Homotopy f g) : Homotopy g f :=
  let P := (Path.mk H.toContinuousMap H.map_zero H.map_one).symm
  ⟨P.toContinuousMap, P.source', P.target'⟩
theorem symm_def {f g : ContinuousMap X Y} (H : Homotopy f g) :
    H.symm.toContinuousMap =
      (Path.mk H.toContinuousMap H.map_zero H.map_one).symm.toContinuousMap := rfl
@[simp, grind =] theorem symm_apply {f g : ContinuousMap X Y} (H : Homotopy f g)
    (t : unitInterval) : H.symm t = H (unitInterval.symm t) := rfl

/-- Concatenated homotopy `H.trans G` (`H * G`) in `C(X, Y)` (`TCC-Arxiv.tex:1817`). -/
noncomputable def trans {f g h : ContinuousMap X Y} (H : Homotopy f g) (G : Homotopy g h) :
    Homotopy f h :=
  let P := (Path.mk H.toContinuousMap H.map_zero H.map_one).trans
    (Path.mk G.toContinuousMap G.map_zero G.map_one)
  ⟨P.toContinuousMap, P.source', P.target'⟩
theorem trans_def {f g h : ContinuousMap X Y} (H : Homotopy f g) (G : Homotopy g h) :
    (H.trans G).toContinuousMap =
      ((Path.mk H.toContinuousMap H.map_zero H.map_one).trans
        (Path.mk G.toContinuousMap G.map_zero G.map_one)).toContinuousMap := rfl
@[simp, grind =] theorem trans_apply {f g h : ContinuousMap X Y}
    (H : Homotopy f g) (G : Homotopy g h) (t : unitInterval) :
    (H.trans G) t = pathConcatFun ⇑H ⇑G t := rfl
theorem trans_of_le_half {f g h : ContinuousMap X Y} (H : Homotopy f g) (G : Homotopy g h)
    {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    (H.trans G) t =
      H ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩ :=
  pathConcatFun_of_le_half H G ht
theorem trans_of_half_le {f g h : ContinuousMap X Y} (H : Homotopy f g) (G : Homotopy g h)
    {t : unitInterval} (ht : 1 / 2 ≤ (t : ℝ)) :
    (H.trans G) t =
      G ⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht, t.2.2⟩⟩ :=
  pathConcatFun_of_half_le H G (H.apply_one.trans G.apply_zero.symm) ht

/-- Horizontal composition `G.hcomp H` (`t ↦ (H t).comp (G t)`) of homotopies `G : Homotopy f f'`
and `H : Homotopy g g'` via `isContinuous_comp_continuousMap` (`TCC-Arxiv.tex:1857-1867`). -/
def hcomp {f f' : ContinuousMap X Y} {g g' : ContinuousMap Y Z}
    (G : Homotopy f f') (H : Homotopy g g') : Homotopy (g.comp f) (g'.comp f') where
  toContinuousMap :=
    let _ : ConvergenceSpace unitInterval := ofTopologicalSpace unitInterval
    ⟨fun t ↦ (H t).comp (G t),
      show IsContinuous
          ((fun p : ContinuousMap X Y × ContinuousMap Y Z ↦ p.2.comp p.1) ∘ fun t ↦ (G t, H t)) from
        isContinuous_comp_continuousMap.comp (G.isContinuous.prodMk H.isContinuous)⟩
  map_zero := by change (H 0).comp (G 0) = g.comp f; rw [H.apply_zero, G.apply_zero]
  map_one := by change (H 1).comp (G 1) = g'.comp f'; rw [H.apply_one, G.apply_one]
theorem hcomp_def {f f' : ContinuousMap X Y} {g g' : ContinuousMap Y Z}
    (G : Homotopy f f') (H : Homotopy g g') :
    ⇑(G.hcomp H) = fun t ↦ (H t).comp (G t) := rfl
@[simp, grind =] theorem hcomp_apply {f f' : ContinuousMap X Y} {g g' : ContinuousMap Y Z}
    (G : Homotopy f f') (H : Homotopy g g') (t : unitInterval) :
    (G.hcomp H) t = (H t).comp (G t) := rfl

/-- Postcomposition `H.compLeft h` (`t ↦ h.comp (H t)`) of `H : Homotopy f g` with a continuous
map `h : ContinuousMap Y Z` (`TCC-Arxiv.tex:1825-1846`). -/
def compLeft {f g : ContinuousMap X Y} (H : Homotopy f g) (h : ContinuousMap Y Z) :
    Homotopy (h.comp f) (h.comp g) := H.hcomp (Homotopy.refl h)
theorem compLeft_def {f g : ContinuousMap X Y} (H : Homotopy f g) (h : ContinuousMap Y Z) :
    H.compLeft h = H.hcomp (Homotopy.refl h) := rfl
@[simp, grind =] theorem compLeft_apply {f g : ContinuousMap X Y} (H : Homotopy f g)
    (h : ContinuousMap Y Z) (t : unitInterval) : (H.compLeft h) t = h.comp (H t) := rfl

/-- Precomposition `H.compRight f` (`t ↦ (H t).comp f`) of `H : Homotopy g₁ g₂` with a continuous
map `f : ContinuousMap X Y`. -/
def compRight {g₁ g₂ : ContinuousMap Y Z} (H : Homotopy g₁ g₂) (f : ContinuousMap X Y) :
    Homotopy (g₁.comp f) (g₂.comp f) := (Homotopy.refl f).hcomp H
theorem compRight_def {g₁ g₂ : ContinuousMap Y Z} (H : Homotopy g₁ g₂) (f : ContinuousMap X Y) :
    H.compRight f = (Homotopy.refl f).hcomp H := rfl
@[simp, grind =] theorem compRight_apply {g₁ g₂ : ContinuousMap Y Z} (H : Homotopy g₁ g₂)
    (f : ContinuousMap X Y) (t : unitInterval) : (H.compRight f) t = (H t).comp f := rfl
end Homotopy

namespace Homotopic
variable [ConvergenceSpace X] [ConvergenceSpace Y] [ConvergenceSpace Z]

/-- Reflexivity of `Homotopic`. -/
theorem refl (f : ContinuousMap X Y) : Homotopic f f := ⟨Homotopy.refl f⟩
/-- Symmetry of `Homotopic`. -/
theorem symm {f g : ContinuousMap X Y} : Homotopic f g → Homotopic g f | ⟨H⟩ => ⟨H.symm⟩
/-- Transitivity of `Homotopic` via path concatenation in `ContinuousMap X Y`. -/
theorem trans {f g h : ContinuousMap X Y} : Homotopic f g → Homotopic g h → Homotopic f h
  | ⟨H⟩, ⟨G⟩ => ⟨H.trans G⟩
/-- `Homotopic` is an equivalence relation on `ContinuousMap X Y` (`TCC-Arxiv.tex:1805`). -/
theorem equivalence : Equivalence (@Homotopic X Y _ _) :=
  ⟨Homotopic.refl, Homotopic.symm, Homotopic.trans⟩

variable (X Y) in
/-- Setoid on `ContinuousMap X Y` induced by `Homotopic`. -/
def setoid : Setoid (ContinuousMap X Y) where
  r := Homotopic
  iseqv := equivalence
@[simp, grind =] theorem setoid_rel_iff (f g : ContinuousMap X Y) :
    @HasEquiv.Equiv (ContinuousMap X Y) (@instHasEquivOfSetoid _ (setoid X Y)) f g ↔
      Homotopic f g := Iff.rfl

/-- Horizontal composition preserves `Homotopic` (`TCC-Arxiv.tex:1854-1867`). -/
theorem hcomp {f f' : ContinuousMap X Y} {g g' : ContinuousMap Y Z} :
    Homotopic f f' → Homotopic g g' → Homotopic (g.comp f) (g'.comp f') | ⟨G⟩, ⟨H⟩ => ⟨G.hcomp H⟩
/-- Postcomposition by a continuous map preserves `Homotopic` (`TCC-Arxiv.tex:1825`). -/
theorem compLeft {f g : ContinuousMap X Y} (hfg : Homotopic f g) (h : ContinuousMap Y Z) :
    Homotopic (h.comp f) (h.comp g) := hfg.hcomp (Homotopic.refl h)
/-- Precomposition by a continuous map preserves `Homotopic`. -/
theorem compRight {g₁ g₂ : ContinuousMap Y Z} (hg : Homotopic g₁ g₂) (f : ContinuousMap X Y) :
    Homotopic (g₁.comp f) (g₂.comp f) := (Homotopic.refl f).hcomp hg
end Homotopic
end ConvergenceSpace

namespace CategoryTheory
open _root_.CategoryTheory
namespace HoLimCat

/-- Underlying `ConvergenceSpace` structure on an object of `CategoryTheory.HoLimCat`. -/
instance instConvergenceSpace (X : HoLimCat.{u}) : _root_.ConvergenceSpace X := X.as.str

/-- Category structure on `CategoryTheory.HoLimCat` whose morphisms are homotopy classes of
continuous maps (`TCC-Arxiv.tex:1848-1869`). -/
instance instCategory : Category.{u} HoLimCat.{u} where
  Hom X Y := Quotient (ConvergenceSpace.Homotopic.setoid X Y)
  id X := ⟦⟨_root_.id, _root_.ConvergenceSpace.IsContinuous.id⟩⟧
  comp {X Y Z} := Quotient.map₂
    (fun (f : _root_.ConvergenceSpace.ContinuousMap X Y)
        (g : _root_.ConvergenceSpace.ContinuousMap Y Z) ↦ g.comp f)
    fun _ _ hf _ _ hg ↦ ConvergenceSpace.Homotopic.hcomp hf hg
  id_comp := by rintro X Y ⟨f⟩; exact Quotient.sound (ConvergenceSpace.Homotopic.refl f)
  comp_id := by rintro X Y ⟨f⟩; exact Quotient.sound (ConvergenceSpace.Homotopic.refl f)
  assoc := by rintro W X Y Z ⟨f⟩ ⟨g⟩ ⟨h⟩; exact Quotient.sound (ConvergenceSpace.Homotopic.refl _)

/-- Homotopy class of a continuous map `f : ContinuousMap X Y` as a morphism in `HoLimCat`. -/
def homMk {X Y : HoLimCat.{u}} (f : _root_.ConvergenceSpace.ContinuousMap X Y) : X ⟶ Y := ⟦f⟧
theorem homMk_def {X Y : HoLimCat.{u}} (f : _root_.ConvergenceSpace.ContinuousMap X Y) :
    homMk f = ⟦f⟧ := rfl
@[simp, grind =] theorem comp_homMk {X Y Z : HoLimCat.{u}}
    (f : _root_.ConvergenceSpace.ContinuousMap X Y)
    (g : _root_.ConvergenceSpace.ContinuousMap Y Z) :
    homMk f ≫ homMk g = homMk (g.comp f) := rfl

/-- Canonical quotient functor from `CategoryTheory.ConvCat` to `CategoryTheory.HoLimCat`. -/
def quotientFunctor : ConvCat.{u} ⥤ HoLimCat.{u} where
  obj X := HoLimCat.of X
  map f := ⟦f⟧
  map_id _ := rfl
  map_comp _ _ := rfl
theorem quotientFunctor_def :
    quotientFunctor.{u} =
      { obj := fun X ↦ HoLimCat.of X, map := fun f ↦ ⟦f⟧,
        map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl } := rfl
@[simp, grind =] theorem quotientFunctor_obj (X : ConvCat.{u}) :
    quotientFunctor.{u}.obj X = HoLimCat.of X := rfl
@[simp, grind =] theorem quotientFunctor_map {X Y : ConvCat.{u}} (f : X ⟶ Y) :
    quotientFunctor.{u}.map f = ⟦f⟧ := rfl
theorem quotientFunctor_map_eq_iff {X Y : ConvCat.{u}} (f g : X ⟶ Y) :
    quotientFunctor.{u}.map f = quotientFunctor.{u}.map g ↔ ConvergenceSpace.Homotopic f g :=
  Quotient.eq
end HoLimCat
end CategoryTheory
end RestrictionAndPasting
end Papers.arxiv_2412_11011
