module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Santos Monteiro, "Algebraic
   Topology Without Open Sets: A Net Approach to Homotopy Theory in Limit Spaces",
   arXiv:2412.11011 (v1), https://arxiv.org/abs/2412.11011v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_11011.ConstructionsDefs
public import Papers.arxiv_2412_11011.Nets

import Mathlib.Analysis.Real.Cardinality

/-!
# Net-Filter Bijection, Convergence Hierarchy, and Sequential Convergence on `ℝ`

Bijection between preconvergences and filter-invariant net operators, equivalence between limit
preconvergences and `ConvergenceSpace`, the convergence hierarchy (topological, pretopological,
pseudotopological, limit, Kent, convergence), topological fineness, and sequential convergence
`seqReal` / `SeqReal` on `ℝ` for Section 2.1 of `arXiv:2412.11011v1` (Rodrigo Santos Monteiro).

## Main declarations

- `Papers.arxiv_2412_11011.Preconvergence.toNetOperator`, `NetOperator.toPreconvergence`,
  `Preconvergence.netOperatorEquiv`, `Preconvergence.isLimit_iff_filter`,
  `Preconvergence.toConvergenceSpace`, `Preconvergence.limitEquivConvergenceSpace`: net-filter
  bijection and `ConvergenceSpace` equivalence.
- `Papers.arxiv_2412_11011.Preconvergence.IsTopological`, `IsTopological.isPretopological`,
  `IsPretopological.isPseudotopological`, `IsPseudotopological.isLimit`, `IsLimit.isKent`,
  `IsKent.isConvergence`, `ofTopologicalSpace_le_iff`: convergence hierarchy and topological order.
- `Papers.arxiv_2412_11011.Preconvergence.seqReal`, `ofTopologicalSpace_lt_seqReal`,
  `isLimit_seqReal`, `Topology.SeqReal`: sequential convergence on `ℝ`.

## Source correspondence

- Preprint: Rodrigo Santos Monteiro, `arXiv:2412.11011v1` (`TCC-Arxiv.tex`, Section 2.1):
  `\label{symbol:limTau}`, `\label{seq}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11011

open _root_.Filter _root_.Set _root_.Topology Topology
open scoped Filter

/-! ### Section 2.1: Net-Filter Bijection, Axioms, Hierarchy, and Sequential Reals -/

section NetOperatorBijection
universe u

namespace Preconvergence
variable {X : Type u}

lemma convergesNet_ofFilter_iff (L : Preconvergence X) (F : Filter X) [hF : F.NeBot]
    (x : X) : L.ConvergesNet (@Net.ofFilter X F hF).toFun x ↔ L.ConvergesFilter F x := by
  rw [convergesNet_iff]
  exact L.convergesFilter_congr
    (by rw [← Net.inducedFilter_def, @Net.inducedFilter_ofFilter X F hF])

/-- Filter-invariant net limit operator `L ∘ (•)^↑` associated to `L : Preconvergence X`. -/
def toNetOperator (L : Preconvergence X) : NetOperator X where
  lim φ := L.lim φ.inducedFilter inferInstance
  invariant {_ _} h := by ext x; rw [mem_lim_iff, mem_lim_iff]; exact L.convergesFilter_congr h
theorem toNetOperator_def (L : Preconvergence X) :
    L.toNetOperator = { lim := fun φ ↦ L.lim φ.inducedFilter inferInstance
                        invariant := L.toNetOperator.invariant } := rfl
@[simp, grind =] theorem toNetOperator_lim (L : Preconvergence X) (φ : Net X) :
    L.toNetOperator.lim φ = L.lim φ.inducedFilter inferInstance := rfl
/-- Membership in `L.toNetOperator.lim φ` is `L.ConvergesNet φ.toFun x`. -/
@[grind =] theorem mem_toNetOperator_lim_iff (L : Preconvergence X) (φ : Net X) (x : X) :
    x ∈ L.toNetOperator.lim φ ↔ L.ConvergesNet φ.toFun x := Iff.rfl
end Preconvergence

namespace NetOperator
variable {X : Type u}

/-- Preconvergence `N ∘ Net.ofFilter` associated to a filter-invariant `N : NetOperator X`. -/
def toPreconvergence (N : NetOperator X) : Preconvergence X where
  lim F hF := N.lim (@Net.ofFilter X F hF)
theorem toPreconvergence_def (N : NetOperator X) :
    N.toPreconvergence = { lim := fun F hF ↦ N.lim (@Net.ofFilter X F hF) } := rfl
@[simp, grind =] theorem toPreconvergence_lim (N : NetOperator X) (F : Filter X) (hF : F.NeBot) :
    N.toPreconvergence.lim F hF = N.lim (@Net.ofFilter X F hF) := rfl
@[simp, grind =] theorem convergesFilter_toPreconvergence_iff (N : NetOperator X)
    (F : Filter X) [hF : F.NeBot] (x : X) :
    N.toPreconvergence.ConvergesFilter F x ↔ x ∈ N.lim (@Net.ofFilter X F hF) :=
  N.toPreconvergence.convergesFilter_iff F x
@[simp, grind =] theorem toNetOperator_toPreconvergence (N : NetOperator X) :
    N.toPreconvergence.toNetOperator = N := by
  ext φ x
  have hinv := N.invariant (@Net.inducedFilter_ofFilter X φ.inducedFilter inferInstance)
  change x ∈ N.lim (@Net.ofFilter X φ.inducedFilter inferInstance) ↔ x ∈ N.lim φ; rw [hinv]
end NetOperator

namespace Preconvergence
variable {X : Type u}

@[simp, grind =] theorem toPreconvergence_toNetOperator (L : Preconvergence X) :
    L.toNetOperator.toPreconvergence = L :=
  ext_convergesFilter fun F _ x ↦ L.convergesNet_ofFilter_iff F x
/-- Canonical equivalence between filter preconvergences and filter-invariant net operators. -/
def netOperatorEquiv (X : Type u) : Preconvergence X ≃ NetOperator X where
  toFun := toNetOperator
  invFun := NetOperator.toPreconvergence
  left_inv := toPreconvergence_toNetOperator
  right_inv := NetOperator.toNetOperator_toPreconvergence
theorem netOperatorEquiv_def (X : Type u) :
    netOperatorEquiv X = { toFun := toNetOperator, invFun := NetOperator.toPreconvergence,
                           left_inv := toPreconvergence_toNetOperator,
                           right_inv := NetOperator.toNetOperator_toPreconvergence } := rfl
@[simp, grind =] theorem netOperatorEquiv_apply (L : Preconvergence X) :
    netOperatorEquiv X L = L.toNetOperator := rfl
@[simp, grind =] theorem netOperatorEquiv_symm_apply (N : NetOperator X) :
    (netOperatorEquiv X).symm N = N.toPreconvergence := rfl
end Preconvergence
end NetOperatorBijection

section FilterCharacterizationsAndConvergenceSpace
universe u v

namespace Preconvergence
variable {X : Type u}

/-- `L` is centered iff every principal ultrafilter `pure x` `L`-converges to `x`. -/
theorem isCentered_iff_forall_pure {L : Preconvergence X} :
    L.IsCentered ↔ ∀ x : X, L.ConvergesFilter (pure x) x := by
  rw [isCentered_iff]; refine ⟨fun h x ↦ ?_, fun h D _ _ _ x ↦ ?_⟩
  · have hc := h PUnit.{u + 1} x; rw [convergesNet_iff] at hc
    exact (L.convergesFilter_congr (inducedNetFilter_const (D := PUnit.{u + 1}) x)).mp hc
  · rw [convergesNet_iff]
    exact (L.convergesFilter_congr (inducedNetFilter_const (D := D) x)).mpr (h x)
/-- Universe-polymorphic constant-net convergence for a centered preconvergence. -/
theorem IsCentered.convergesNet {L : Preconvergence X} (hL : L.IsCentered)
    {D : Type*} [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D] (x : X) :
    L.ConvergesNet (fun _ : D ↦ x) x := by
  rw [convergesNet_iff]
  exact (L.convergesFilter_congr (inducedNetFilter_const (D := D) x)).mpr
    (isCentered_iff_forall_pure.mp hL x)

/-- `L` is isotone iff finer proper filters (`G ≤ F`) inherit `L`-convergence. -/
theorem isIsotone_iff_forall_le {L : Preconvergence X} :
    L.IsIsotone ↔ ∀ ⦃F G : Filter X⦄ [F.NeBot] [G.NeBot] ⦃x : X⦄,
      G ≤ F → L.ConvergesFilter F x → L.ConvergesFilter G x := by
  rw [isIsotone_iff]
  refine ⟨fun h F G hF hG x hGF hFx ↦ ?_, fun h _ _ _ _ _ _ _ _ _ _ _ hsub hφ ↦ ?_⟩
  · have hsub : IsAASubnet (@Net.ofFilter X F hF).toFun (@Net.ofFilter X G hG).toFun := by
      rw [isAASubnet_iff_le, ← Net.inducedFilter_def, ← Net.inducedFilter_def,
        Net.inducedFilter_ofFilter, Net.inducedFilter_ofFilter]; exact hGF
    exact (L.convergesNet_ofFilter_iff G x).mp (h hsub ((L.convergesNet_ofFilter_iff F x).mpr hFx))
  · rw [convergesNet_iff] at hφ ⊢; exact h (isAASubnet_iff_le.mp hsub) hφ
/-- Universe-polymorphic subnet preservation for an isotone preconvergence. -/
theorem IsIsotone.convergesNet {L : Preconvergence X} (hL : L.IsIsotone)
    {D₁ D₂ : Type*} [Preorder D₁] [IsDirected D₁ (· ≤ ·)] [Nonempty D₁]
    [Preorder D₂] [IsDirected D₂ (· ≤ ·)] [Nonempty D₂] {φ : D₁ → X} {ψ : D₂ → X} {x : X}
    (hsub : IsAASubnet φ ψ) (hφ : L.ConvergesNet φ x) : L.ConvergesNet ψ x := by
  rw [convergesNet_iff] at hφ ⊢; exact isIsotone_iff_forall_le.mp hL (isAASubnet_iff_le.mp hsub) hφ

/-- If `L` is stable, binary joins `F ⊔ G` (`F.sets ∩ G.sets`) preserve `L`-convergence. -/
theorem IsStable.sup {L : Preconvergence X} (hL : L.IsStable) :
    ∀ ⦃F G : Filter X⦄ [F.NeBot] [G.NeBot] ⦃x : X⦄,
      L.ConvergesFilter F x → L.ConvergesFilter G x → L.ConvergesFilter (F ⊔ G) x := by
  intro F G hF hG x hFx hGx
  obtain ⟨D, hpre, hdir, hne, φ', ψ', ρ', hφ', hψ', hmix, hρ'⟩ :=
    exists_isNetMixing_inducedNetFilter_eq_sup (@Net.ofFilter X F hF).toFun
      (@Net.ofFilter X G hG).toFun
  let _ := hpre; let _ := hdir; let _ := hne
  have hF' : inducedNetFilter φ' = F := by
    rw [hφ', ← Net.inducedFilter_def, Net.inducedFilter_ofFilter]
  have hG' : inducedNetFilter ψ' = G := by
    rw [hψ', ← Net.inducedFilter_def, Net.inducedFilter_ofFilter]
  have hFG' : inducedNetFilter ρ' = F ⊔ G := by
    rw [hρ', ← Net.inducedFilter_def, ← Net.inducedFilter_def,
      Net.inducedFilter_ofFilter, Net.inducedFilter_ofFilter]
  exact (L.convergesFilter_congr hFG').mp (isStable_iff.mp hL
    ((L.convergesFilter_congr hF'.symm).mp hFx) ((L.convergesFilter_congr hG'.symm).mp hGx) hmix)

/-- Filter characterization of limit preconvergences (`IsLimit`). -/
theorem isLimit_iff_filter {L : Preconvergence X} :
    L.IsLimit ↔ (∀ x : X, L.ConvergesFilter (pure x) x) ∧
      (∀ ⦃F G : Filter X⦄ [F.NeBot] [G.NeBot] ⦃x : X⦄,
        G ≤ F → L.ConvergesFilter F x → L.ConvergesFilter G x) ∧
      (∀ ⦃F G : Filter X⦄ [F.NeBot] [G.NeBot] ⦃x : X⦄,
        L.ConvergesFilter F x → L.ConvergesFilter G x → L.ConvergesFilter (F ⊔ G) x) := by
  rw [isLimit_iff, isConvergence_iff, isCentered_iff_forall_pure, isIsotone_iff_forall_le]
  refine ⟨fun ⟨⟨hc, hi⟩, hs⟩ ↦ ⟨hc, hi, hs.sup⟩, fun ⟨hc, hi, hsup⟩ ↦ ⟨⟨hc, hi⟩, ?_⟩⟩
  rw [isStable_iff]; intro _ _ _ _ _ _ _ _ hφ hψ hmix
  rw [convergesNet_iff] at hφ hψ ⊢; exact hi hmix.inducedNetFilter_le_sup (hsup hφ hψ)

/-- Canonical `ConvergenceSpace X` associated to a limit preconvergence `L : Preconvergence X`. -/
@[instance_reducible]
def toConvergenceSpace {L : Preconvergence X} (hL : L.IsLimit) : ConvergenceSpace X where
  converges := {p : Filter X × X | ∀ hF : p.1.NeBot, @ConvergesFilter X L p.1 hF p.2}
  pure_converges x := Set.mem_ofPred.mpr fun _ ↦ (isLimit_iff_filter.mp hL).1 x
  converges_of_le {𝔵 𝔶 _} h𝔵 hle := Set.mem_ofPred.mpr fun h𝔶 ↦
    let h𝔵_nb : 𝔵.NeBot := h𝔶.mono hle
    (isLimit_iff_filter.mp hL).2.1 hle (Set.mem_ofPred.mp h𝔵 h𝔵_nb)
  sup_converges {𝔵 𝔶 _} h𝔵 h𝔶 := Set.mem_ofPred.mpr fun hsup ↦ by
    rcases eq_or_neBot 𝔵 with rfl | h𝔵_nb
    · simpa only [bot_sup_eq] using Set.mem_ofPred.mp h𝔶 (by simpa only [bot_sup_eq] using hsup)
    · rcases eq_or_neBot 𝔶 with rfl | h𝔶_nb
      · simpa only [sup_bot_eq] using Set.mem_ofPred.mp h𝔵 (by simpa only [sup_bot_eq] using hsup)
      · exact (isLimit_iff_filter.mp hL).2.2
          (Set.mem_ofPred.mp h𝔵 h𝔵_nb) (Set.mem_ofPred.mp h𝔶 h𝔶_nb)
theorem toConvergenceSpace_def {L : Preconvergence X} (hL : L.IsLimit) :
    L.toConvergenceSpace hL =
      { converges := {p : Filter X × X | ∀ hF : p.1.NeBot, @ConvergesFilter X L p.1 hF p.2}
        pure_converges := (L.toConvergenceSpace hL).pure_converges
        converges_of_le := (L.toConvergenceSpace hL).converges_of_le
        sup_converges := (L.toConvergenceSpace hL).sup_converges } := rfl
@[grind norm] theorem converges_toConvergenceSpace_iff {L : Preconvergence X} (hL : L.IsLimit)
    (F : Filter X) (x : X) :
    @ConvergenceSpace.Converges X (L.toConvergenceSpace hL) F x ↔
      ∀ hF : F.NeBot, @ConvergesFilter X L F hF x := Iff.rfl
@[simp] theorem converges_toConvergenceSpace_of_neBot_iff {L : Preconvergence X} (hL : L.IsLimit)
    (F : Filter X) [hF : F.NeBot] (x : X) :
    @ConvergenceSpace.Converges X (L.toConvergenceSpace hL) F x ↔ L.ConvergesFilter F x :=
  ⟨fun h ↦ h hF, fun h hF' ↦ Subsingleton.elim hF hF' ▸ h⟩

/-- Every `ConvergenceSpace X` induces a limit preconvergence `ofConvergenceSpace X`. -/
theorem isLimit_ofConvergenceSpace (X : Type u) [ConvergenceSpace X] :
    (ofConvergenceSpace X).IsLimit := by
  rw [isLimit_iff_filter]
  refine ⟨fun x ↦ ?_, fun _ _ _ _ _ hGF hFx ↦ ?_, fun _ _ _ _ _ hFx hGx ↦ ?_⟩
  · rw [convergesFilter_ofConvergenceSpace_iff]; exact ConvergenceSpace.converges_pure x
  · rw [convergesFilter_ofConvergenceSpace_iff] at hFx ⊢; exact hFx.of_le hGF
  · rw [convergesFilter_ofConvergenceSpace_iff] at hFx hGx ⊢; exact hFx.sup hGx
@[simp] theorem ofConvergenceSpace_toConvergenceSpace {L : Preconvergence X} (hL : L.IsLimit) :
    @ofConvergenceSpace X (L.toConvergenceSpace hL) = L :=
  ext_convergesFilter fun F _ x ↦ converges_toConvergenceSpace_of_neBot_iff hL F x
@[simp] theorem toConvergenceSpace_ofConvergenceSpace [C : ConvergenceSpace X] :
    (ofConvergenceSpace X).toConvergenceSpace (isLimit_ofConvergenceSpace X) = C := by
  refine ConvergenceSpace.ext fun F x ↦ ?_; rw [converges_toConvergenceSpace_iff]
  rcases eq_or_neBot F with rfl | hF
  · exact ⟨fun _ ↦ ConvergenceSpace.converges_bot x, fun _ h ↦ False.elim (h.ne rfl)⟩
  · exact ⟨fun h ↦ h hF, fun h _ ↦ h⟩

/-- Equivalence between `{L : Preconvergence X // L.IsLimit}` and `ConvergenceSpace X`. -/
def limitEquivConvergenceSpace (X : Type u) :
    {L : Preconvergence X // L.IsLimit} ≃ ConvergenceSpace X where
  toFun L := L.1.toConvergenceSpace L.2
  invFun C := ⟨@ofConvergenceSpace X C, @isLimit_ofConvergenceSpace X C⟩
  left_inv L := Subtype.ext (ofConvergenceSpace_toConvergenceSpace L.2)
  right_inv _ := toConvergenceSpace_ofConvergenceSpace
theorem limitEquivConvergenceSpace_def (X : Type u) :
    limitEquivConvergenceSpace X =
      { toFun := fun L ↦ L.1.toConvergenceSpace L.2
        invFun := fun C ↦ ⟨@ofConvergenceSpace X C, @isLimit_ofConvergenceSpace X C⟩
        left_inv := fun L ↦ Subtype.ext (ofConvergenceSpace_toConvergenceSpace L.2)
        right_inv := fun _ ↦ toConvergenceSpace_ofConvergenceSpace } := rfl
@[simp, grind =] theorem limitEquivConvergenceSpace_apply
    (L : {L : Preconvergence X // L.IsLimit}) :
    limitEquivConvergenceSpace X L = L.1.toConvergenceSpace L.2 := rfl
@[simp, grind =] theorem limitEquivConvergenceSpace_symm_apply (C : ConvergenceSpace X) :
    (limitEquivConvergenceSpace X).symm C =
      ⟨@ofConvergenceSpace X C, @isLimit_ofConvergenceSpace X C⟩ := rfl

/-- Topological spaces induce limit preconvergences. -/
theorem isLimit_ofTopologicalSpace (X : Type u) [TopologicalSpace X] :
    (ofTopologicalSpace X).IsLimit := by
  rw [isLimit_iff_filter]
  refine ⟨fun x ↦ ?_, fun _ _ _ _ _ hGF hFx ↦ ?_, fun _ _ _ _ _ hFx hGx ↦ ?_⟩
  · rw [convergesFilter_ofTopologicalSpace_iff]; exact pure_le_nhds x
  · rw [convergesFilter_ofTopologicalSpace_iff] at hFx ⊢; exact hGF.trans hFx
  · rw [convergesFilter_ofTopologicalSpace_iff] at hFx hGx ⊢; exact sup_le hFx hGx
@[simp] theorem ofConvergenceSpace_ofTopologicalSpace (X : Type u) [TopologicalSpace X] :
    @ofConvergenceSpace X (ConvergenceSpace.ofTopologicalSpace X) = ofTopologicalSpace X :=
  ext_convergesFilter fun _ _ _ ↦ Iff.rfl
/-- The chaotic preconvergence on `X` is a limit convergence. -/
theorem isLimit_chaotic (X : Type u) : (chaotic X).IsLimit := by rw [isLimit_iff_filter]; simp
/-- On any nonempty type `X`, `empty X` fails to be centered. -/
theorem not_isCentered_empty (X : Type u) [Nonempty X] : ¬ (empty X).IsCentered := by
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [isCentered_iff_forall_pure]; intro h; exact (convergesFilter_empty_iff (pure x) x).mp (h x)

@[simp] theorem isContinuous_toConvergenceSpace_iff {Y : Type v}
    {L : Preconvergence X} {L' : Preconvergence Y} (hL : L.IsLimit) (hL' : L'.IsLimit)
    {f : X → Y} :
    @ConvergenceSpace.IsContinuous X Y (L.toConvergenceSpace hL) (L'.toConvergenceSpace hL') f ↔
      IsContinuous L L' f := by
  rw [@ConvergenceSpace.isContinuous_iff X Y (L.toConvergenceSpace hL) (L'.toConvergenceSpace hL'),
    isContinuous_iff]
  refine ⟨fun h F _ x hFx ↦ (converges_toConvergenceSpace_of_neBot_iff hL' (Filter.map f F)
    (f x)).mp (h F x ((converges_toConvergenceSpace_of_neBot_iff hL F x).mpr hFx)),
    fun h F x hFx ↦ ?_⟩
  rcases eq_or_neBot F with rfl | hF
  · rw [Filter.map_bot]; exact @ConvergenceSpace.converges_bot Y (L'.toConvergenceSpace hL') (f x)
  · exact (converges_toConvergenceSpace_of_neBot_iff hL' (Filter.map f F) (f x)).mpr
      (h ((converges_toConvergenceSpace_of_neBot_iff hL F x).mp hFx))
@[simp, grind =] theorem isContinuous_ofConvergenceSpace_iff {Y : Type v}
    [C₁ : ConvergenceSpace X] [C₂ : ConvergenceSpace Y] {f : X → Y} :
    IsContinuous (ofConvergenceSpace X) (ofConvergenceSpace Y) f ↔
      @ConvergenceSpace.IsContinuous X Y C₁ C₂ f := by
  rw [← isContinuous_toConvergenceSpace_iff (isLimit_ofConvergenceSpace X)
    (isLimit_ofConvergenceSpace Y), @toConvergenceSpace_ofConvergenceSpace X C₁,
    @toConvergenceSpace_ofConvergenceSpace Y C₂]
end Preconvergence
end FilterCharacterizationsAndConvergenceSpace

section ContinuityAndHierarchy
universe u v

namespace Preconvergence
variable {X : Type u} {Y : Type v}

/-- Net characterization of continuity between preconvergence spaces across arbitrary universes. -/
theorem isContinuous_iff_forall_net {L : Preconvergence X} {L' : Preconvergence Y} {f : X → Y} :
    IsContinuous L L' f ↔ ∀ (φ : Net X) (x : X),
      L.ConvergesNet φ.toFun x → L'.ConvergesNet (f ∘ φ.toFun) (f x) := by
  refine ⟨fun hf φ _ hφ ↦ hf.convergesNet hφ, fun h ↦ isContinuous_iff.mpr fun F hF x hFx ↦ ?_⟩
  have hfφ := h (@Net.ofFilter X F hF) x ((L.convergesNet_ofFilter_iff F x).mpr hFx)
  rw [convergesNet_iff] at hfφ
  exact (L'.convergesFilter_congr (by
    rw [inducedNetFilter_comp, ← Net.inducedFilter_def, @Net.inducedFilter_ofFilter X F hF])).mp hfφ
@[simp, grind =] theorem isContinuous_ofTopologicalSpace_iff [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} :
    IsContinuous (ofTopologicalSpace X) (ofTopologicalSpace Y) f ↔ Continuous f := by
  rw [Topology.continuous_iff_forall_filter_neBot_le_nhds, isContinuous_iff]
  simp only [convergesFilter_ofTopologicalSpace_iff]

/-- A preconvergence `L` on `X` is topological if `L = ofTopologicalSpace X` for some topology. -/
def IsTopological (L : Preconvergence X) : Prop :=
  ∃ τ : TopologicalSpace X, @ofTopologicalSpace X τ = L
@[grind =] theorem isTopological_iff {L : Preconvergence X} :
    L.IsTopological ↔ ∃ τ : TopologicalSpace X, @ofTopologicalSpace X τ = L := Iff.rfl
/-- Every `ofTopologicalSpace X` is topological. -/
theorem isTopological_ofTopologicalSpace (X : Type u) [TopologicalSpace X] :
    (ofTopologicalSpace X).IsTopological := ⟨inferInstance, rfl⟩
/-- Every topological preconvergence is pretopological. -/
theorem IsTopological.isPretopological {L : Preconvergence X} (hL : L.IsTopological) :
    L.IsPretopological := by
  obtain ⟨τ, rfl⟩ := isTopological_iff.mp hL; rw [isPretopological_iff]
  refine ⟨(@isLimit_ofTopologicalSpace X τ).1, fun x ↦ ⟨@nhds X τ x, @nhds_neBot X τ x, ?_, ?_⟩⟩
  · rw [@convergesFilter_ofTopologicalSpace_iff X τ (@nhds X τ x) (@nhds_neBot X τ x) x]
  · intro _ _ hFx; exact hFx
/-- Every pretopological preconvergence is pseudotopological. -/
theorem IsPretopological.isPseudotopological {L : Preconvergence X} (hL : L.IsPretopological) :
    L.IsPseudotopological := by
  obtain ⟨hconv, hpre⟩ := isPretopological_iff.mp hL; rw [isPseudotopological_iff]
  refine ⟨hconv, fun F _ x ↦ ⟨fun hFx _ hUF ↦ isIsotone_iff_forall_le.mp hconv.2 hUF hFx,
    fun hU ↦ ?_⟩⟩
  obtain ⟨V, hV, hVx, hmin⟩ := hpre x
  refine isIsotone_iff_forall_le.mp hconv.2 (fun s hs ↦ ?_) hVx; by_contra hsF
  have hnb : (F ⊓ 𝓟 sᶜ).NeBot := Filter.inf_principal_neBot_iff.mpr fun A hAF ↦ by
    by_contra hemp; exact hsF (Filter.mem_of_superset hAF fun y hyA ↦ by
      by_contra hys; exact hemp ⟨y, hyA, hys⟩)
  let U : Ultrafilter X := Ultrafilter.of (F ⊓ 𝓟 sᶜ)
  have hUV : (U : Filter X) ≤ V :=
    hmin (U : Filter X) (hU U ((Ultrafilter.of_le (F ⊓ 𝓟 sᶜ)).trans inf_le_left))
  have hsc : sᶜ ∈ (U : Filter X) :=
    (Ultrafilter.of_le (F ⊓ 𝓟 sᶜ)) (Filter.mem_inf_of_right (Filter.mem_principal_self sᶜ))
  exact (U : Filter X).neBot_iff.mp inferInstance
    (Filter.empty_mem_iff_bot.mp (by simpa using Filter.inter_mem (hUV hs) hsc))

/-- Ultranet characterization of pseudotopological spaces. -/
theorem isPseudotopological_iff_ultranet {L : Preconvergence X} :
    L.IsPseudotopological ↔ L.IsConvergence ∧ ∀ (φ : Net X) (x : X),
      (L.ConvergesNet φ.toFun x ↔ ∀ ψ : Net X,
        IsUltrafilterSets ψ.inducedFilter.sets → IsAASubnet φ.toFun ψ.toFun →
          L.ConvergesNet ψ.toFun x) := by
  rw [isPseudotopological_iff]
  refine ⟨fun ⟨hconv, hp⟩ ↦ ⟨hconv, fun φ x ↦ ⟨fun hφ _ _ hsub ↦ hconv.2.convergesNet hsub hφ,
    fun hψ ↦ ?_⟩⟩, fun ⟨hconv, hun⟩ ↦ ⟨hconv, fun F hF x ↦ ⟨fun hFx _ hUF ↦
      isIsotone_iff_forall_le.mp hconv.2 hUF hFx, fun hU ↦ ?_⟩⟩⟩
  · change L.ConvergesFilter φ.inducedFilter x; rw [hp φ.inducedFilter x]; intro U hUφ
    let ψ : Net X := Net.ofFilter (U : Filter X)
    have hUsets : IsUltrafilterSets ψ.inducedFilter.sets := by
      rw [Net.inducedFilter_ofFilter]; exact isUltrafilterSets_sets U
    have hsub : IsAASubnet φ.toFun ψ.toFun := by
      rw [isAASubnet_iff_le, ← Net.inducedFilter_def, ← Net.inducedFilter_def,
        Net.inducedFilter_ofFilter]; exact hUφ
    exact (L.convergesNet_ofFilter_iff (U : Filter X) x).mp (hψ ψ hUsets hsub)
  · refine (L.convergesNet_ofFilter_iff F x).mp ((hun (@Net.ofFilter X F hF) x).mpr
      fun ψ hUψ hsub ↦ ?_)
    obtain ⟨U, hUeq⟩ :=
      (Filter.isUltrafilterSets_sets_iff_exists_ultrafilter ψ.inducedFilter).mp hUψ
    have hUF : (U : Filter X) ≤ F := by
      rw [hUeq, Net.inducedFilter_def, ← (@Net.inducedFilter_ofFilter X F hF),
        Net.inducedFilter_def]; exact isAASubnet_iff_le.mp hsub
    exact (L.convergesFilter_congr hUeq).mp (hU U hUF)

/-- Every pseudotopological preconvergence is a limit convergence. -/
theorem IsPseudotopological.isLimit {L : Preconvergence X} (hL : L.IsPseudotopological) :
    L.IsLimit := by
  obtain ⟨hconv, hp⟩ := isPseudotopological_iff.mp hL; rw [isLimit_iff_filter]
  refine ⟨isCentered_iff_forall_pure.mp hconv.1, isIsotone_iff_forall_le.mp hconv.2,
    fun F G _ _ x hFx hGx ↦ (hp (F ⊔ G) x).mpr fun U hUFG ↦ ?_⟩
  by_cases hUF : (U : Filter X) ≤ F
  · exact isIsotone_iff_forall_le.mp hconv.2 hUF hFx
  · refine isIsotone_iff_forall_le.mp hconv.2 (fun B hBG ↦ ?_) hGx
    obtain ⟨A, hAF, hAU⟩ : ∃ A ∈ F, A ∉ U := by
      by_contra hall; push Not at hall; exact hUF fun A hA ↦ hall A hA
    have hAB : A ∪ B ∈ (U : Filter X) := hUFG ⟨Filter.mem_of_superset hAF subset_union_left,
      Filter.mem_of_superset hBG subset_union_right⟩
    exact ((Filter.isUltrafilterSets_sets_iff_union_mem (U : Filter X)).mp
      (isUltrafilterSets_sets U) A B hAB).resolve_left hAU
/-- Every limit preconvergence defines a Kent space. -/
theorem IsLimit.isKent {L : Preconvergence X} (hL : L.IsLimit) : L.IsKent :=
  isKent_iff.mpr ⟨hL.1, fun D _ _ _ _ _ x hφ hmix ↦
    isStable_iff.mp hL.2 hφ (isCentered_iff.mp hL.1.1 D x) hmix⟩
/-- Every Kent space is a convergence space (`IsConvergence`). -/
theorem IsKent.isConvergence {L : Preconvergence X} (hL : L.IsKent) : L.IsConvergence :=
  (isKent_iff.mp hL).1

@[simp] theorem ofTopologicalSpace_le_iff {τ τ' : TopologicalSpace X} :
    @ofTopologicalSpace X τ ≤ @ofTopologicalSpace X τ' ↔ τ' ≤ τ := by
  rw [le_iff_convergesFilter, TopologicalSpace.le_def]
  refine ⟨fun h U hU ↦ ?_, fun h _ _ x hFx ↦ hFx.trans (@nhds_mono X τ' τ x
    (TopologicalSpace.le_def.mpr h))⟩
  rw [@isOpen_iff_mem_nhds X τ']; intro x hxU
  have hc : (@ofTopologicalSpace X τ').ConvergesFilter (@nhds X τ' x) x :=
    (@convergesFilter_ofTopologicalSpace_iff X τ' (@nhds X τ' x) (@nhds_neBot X τ' x) x).mpr le_rfl
  have hle : @nhds X τ' x ≤ @nhds X τ x := @h (@nhds X τ' x) (@nhds_neBot X τ' x) x hc
  exact hle ((@isOpen_iff_mem_nhds X τ).mp hU x hxU)
/-- Open-set inclusion form of `ofTopologicalSpace_le_iff`. -/
theorem ofTopologicalSpace_le_iff_forall_isOpen {τ τ' : TopologicalSpace X} :
    @ofTopologicalSpace X τ ≤ @ofTopologicalSpace X τ' ↔ ∀ U : Set X, τ.IsOpen U → τ'.IsOpen U := by
  rw [ofTopologicalSpace_le_iff, TopologicalSpace.le_def]; rfl
/-- `ofTopologicalSpace` is injective on `TopologicalSpace X`. -/
theorem ofTopologicalSpace_injective (X : Type u) :
    Function.Injective (@ofTopologicalSpace X) :=
  fun _ _ h ↦ le_antisymm (ofTopologicalSpace_le_iff.mp h.ge) (ofTopologicalSpace_le_iff.mp h.le)

/-- Supremum of `∅` in `Preconvergence X` is `chaotic X`. -/
theorem sSup_empty_eq_chaotic : SupSet.sSup (∅ : Set (Preconvergence X)) = chaotic X := by simp
/-- Infimum of `∅` in `Preconvergence X` is `empty X`. -/
theorem sInf_empty_eq_empty : InfSet.sInf (∅ : Set (Preconvergence X)) = empty X := by simp
/-- Limit set of `sSup ∅` on `F` is `Set.univ`. -/
theorem lim_sSup_empty (F : Filter X) (hF : F.NeBot) :
    (SupSet.sSup (∅ : Set (Preconvergence X))).lim F hF = Set.univ := by
  rw [sSup_empty_eq_chaotic, chaotic_def]
/-- Limit set of `sInf ∅` on `F` is `∅`. -/
theorem lim_sInf_empty (F : Filter X) (hF : F.NeBot) :
    (InfSet.sInf (∅ : Set (Preconvergence X))).lim F hF = ∅ := by
  rw [sInf_empty_eq_empty, empty_def]
end Preconvergence
end ContinuityAndHierarchy

section SequentialReal
namespace Preconvergence
private lemma seqTailFilter_interleave {X : Type*} (p q : ℕ → X) :
    Filter.seqTailFilter (fun n : ℕ ↦ if n % 2 = 0 then p (n / 2) else q (n / 2)) =
      Filter.seqTailFilter p ⊔ Filter.seqTailFilter q := by
  ext A; rw [Filter.mem_sup, Filter.mem_seqTailFilter_iff, Filter.mem_seqTailFilter_iff,
    Filter.mem_seqTailFilter_iff]
  refine ⟨fun ⟨N, hN⟩ ↦ ⟨⟨N, fun k hk ↦ ?_⟩, ⟨N, fun k hk ↦ ?_⟩⟩,
    fun ⟨⟨N₁, hN₁⟩, ⟨N₂, hN₂⟩⟩ ↦ ⟨2 * max N₁ N₂ + 1, fun n hn ↦ ?_⟩⟩
  · simpa only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
      using hN (2 * k) (by omega)
  · have h := hN (2 * k + 1) (by omega)
    rwa [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega] at h
  · split_ifs; exacts [hN₁ (n / 2) (by omega), hN₂ (n / 2) (by omega)]

/-- Sequential preconvergence `Seq` on `ℝ`: `F → x` iff `F ≤ seqTailFilter s` for some `s → x`. -/
def seqReal : Preconvergence ℝ where
  lim F _ := {x : ℝ | ∃ s : ℕ → ℝ,
    Filter.Tendsto s Filter.atTop (𝓝 x) ∧ F ≤ Filter.seqTailFilter s}
theorem seqReal_def :
    seqReal = { lim := fun F _ ↦ {x : ℝ | ∃ s : ℕ → ℝ,
                  Filter.Tendsto s Filter.atTop (𝓝 x) ∧ F ≤ Filter.seqTailFilter s} } := rfl
@[simp, grind =] theorem convergesFilter_seqReal_iff (F : Filter ℝ) [F.NeBot] (x : ℝ) :
    seqReal.ConvergesFilter F x ↔
      ∃ s : ℕ → ℝ, Filter.Tendsto s Filter.atTop (𝓝 x) ∧ F ≤ Filter.seqTailFilter s := Iff.rfl
@[simp, grind =] theorem convergesNet_seqReal_iff {D : Type*}
    [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D] (φ : D → ℝ) (x : ℝ) :
    seqReal.ConvergesNet φ x ↔
      ∃ s : ℕ → ℝ, Filter.Tendsto s Filter.atTop (𝓝 x) ∧ IsAASubnet s φ := by
  rw [convergesNet_iff, convergesFilter_seqReal_iff]
  refine exists_congr fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [isAASubnet_iff_le, Topology.inducedNetFilter_eq_seqTailFilter]

/-- Sequential convergence on `ℝ` is finer than `ofTopologicalSpace ℝ`. -/
theorem ofTopologicalSpace_le_seqReal : ofTopologicalSpace ℝ ≤ seqReal :=
  le_iff_convergesFilter.mpr fun _ _ _ ⟨_, hs, hFs⟩ ↦ hFs.trans (by rwa [Filter.seqTailFilter_def])
/-- `𝓝 (0 : ℝ)` does not converge in `seqReal` because open intervals around `0` are uncountable. -/
theorem not_convergesFilter_seqReal_nhds_zero : ¬ seqReal.ConvergesFilter (𝓝 (0 : ℝ)) 0 := by
  rintro ⟨s, _, hns⟩
  obtain ⟨ε, _, hball⟩ := Metric.mem_nhds_iff.mp
    (hns (Filter.mem_seqTailFilter_iff.mpr ⟨0, fun n _ ↦ Set.mem_range_self n⟩))
  have hsub : Set.Ioo (-ε) ε ⊆ Set.range s := by rwa [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  linarith [Cardinal.Real.Ioo_countable_iff.mp ((Set.countable_range s).mono hsub)]
/-- `seqReal` is strictly finer than `ofTopologicalSpace ℝ`. -/
theorem ofTopologicalSpace_lt_seqReal : ofTopologicalSpace ℝ < seqReal := by
  refine lt_of_le_of_ne ofTopologicalSpace_le_seqReal fun heq ↦ ?_
  have h0 := (convergesFilter_ofTopologicalSpace_iff (𝓝 (0 : ℝ)) 0).mpr le_rfl
  rw [heq] at h0; exact not_convergesFilter_seqReal_nhds_zero h0
/-- `seqReal` is a limit convergence on `ℝ`. -/
theorem isLimit_seqReal : seqReal.IsLimit := by
  rw [isLimit_iff_filter]
  refine ⟨fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds, by rw [Filter.seqTailFilter_const]⟩,
    fun _ _ _ _ _ hGF ⟨s, hs, hFs⟩ ↦ ⟨s, hs, hGF.trans hFs⟩,
    fun _ _ _ _ x ⟨p, hp, hFp⟩ ⟨q, hq, hGq⟩ ↦
      ⟨fun n ↦ if n % 2 = 0 then p (n / 2) else q (n / 2), ?_, ?_⟩⟩
  · change Filter.seqTailFilter _ ≤ 𝓝 x; rw [seqTailFilter_interleave]; exact sup_le hp hq
  · rw [seqTailFilter_interleave]; exact sup_le_sup hFp hGq
end Preconvergence

namespace Topology
/-- Typeclass carrier wrapping `ℝ` with the sequential limit-space structure `seqReal`. -/
@[ext] structure SeqReal where
  /-- Underlying real number. -/
  val : ℝ

namespace SeqReal
/-- Canonical bijection between `Topology.SeqReal` and `ℝ`. -/
@[simps] def equiv : SeqReal ≃ ℝ where
  toFun x := x.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem equiv_def : equiv = { toFun := fun x ↦ x.val, invFun := fun x ↦ ⟨x⟩,
                              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } := rfl
/-- Sequential `ConvergenceSpace` structure on `Topology.SeqReal` induced from `seqReal`. -/
instance instConvergenceSpace : ConvergenceSpace SeqReal :=
  @ConvergenceSpace.induced SeqReal PUnit.{1} (fun _ ↦ ℝ)
    (fun _ ↦ Preconvergence.seqReal.toConvergenceSpace Preconvergence.isLimit_seqReal)
    (fun _ x ↦ x.val)

/-- Filter convergence in `SeqReal` via convergent sequences in `ℝ`. -/
theorem converges_iff (F : Filter SeqReal) (x : SeqReal) :
    ConvergenceSpace.Converges F x ↔ ∃ s : ℕ → ℝ,
      Filter.Tendsto s Filter.atTop (𝓝 x.val) ∧
        Filter.map SeqReal.val F ≤ Filter.seqTailFilter s := by
  have h1 : ConvergenceSpace.Converges F x ↔
      @ConvergenceSpace.Converges ℝ
        (Preconvergence.seqReal.toConvergenceSpace Preconvergence.isLimit_seqReal)
        (Filter.map SeqReal.val F) x.val := ⟨fun h ↦ h PUnit.unit, fun h _ ↦ h⟩
  rw [h1, Preconvergence.converges_toConvergenceSpace_iff]
  rcases eq_or_neBot F with rfl | hF
  · rw [Filter.map_bot]; exact ⟨fun _ ↦ ⟨fun _ ↦ x.val, tendsto_const_nhds, bot_le⟩,
      fun _ hnb ↦ False.elim (hnb.ne rfl)⟩
  · have hmap : (Filter.map SeqReal.val F).NeBot := Filter.map_neBot
    exact ⟨fun h ↦ h hmap, fun h _ ↦ h⟩
/-- Sequence characterization of convergence on `Topology.SeqReal`. -/
theorem converges_iff_exists_seq (F : Filter SeqReal) (x : SeqReal) :
    ConvergenceSpace.Converges F x ↔ ∃ s : ℕ → SeqReal,
      Filter.Tendsto (fun n ↦ (s n).val) Filter.atTop (𝓝 x.val) ∧ F ≤ Filter.seqTailFilter s := by
  rw [converges_iff]
  refine ⟨fun ⟨s, hs, hFs⟩ ↦ ⟨fun n ↦ ⟨s n⟩, hs, fun A hA ↦ ?_⟩,
    fun ⟨s, hs, hFs⟩ ↦ ⟨fun n ↦ (s n).val, hs, (Filter.map_mono hFs).trans_eq
      (by rw [Filter.seqTailFilter_def, Filter.seqTailFilter_def, Filter.map_map]; rfl)⟩⟩
  obtain ⟨N, hN⟩ := Filter.mem_seqTailFilter_iff.mp hA
  have himg : SeqReal.val '' A ∈ Filter.seqTailFilter s :=
    Filter.mem_seqTailFilter_iff.mpr ⟨N, fun n hn ↦ ⟨⟨s n⟩, hN n hn, rfl⟩⟩
  refine Filter.mem_of_superset (Filter.mem_map.mp (hFs himg)) fun y ⟨z, hzA, hyz⟩ ↦ ?_
  obtain rfl : z = y := SeqReal.ext hyz; exact hzA
/-- Forgetful projection `SeqReal.val : SeqReal → ℝ` to Euclidean `ℝ` is continuous. -/
theorem isContinuous_val :
    @ConvergenceSpace.IsContinuous SeqReal ℝ _ (ConvergenceSpace.ofTopologicalSpace ℝ)
      SeqReal.val :=
  fun F x hFx ↦ let ⟨_, hs, hFs⟩ := (converges_iff F x).mp hFx; hFs.trans hs
end SeqReal
end Topology
end SequentialReal

end Papers.arxiv_2412_11011
