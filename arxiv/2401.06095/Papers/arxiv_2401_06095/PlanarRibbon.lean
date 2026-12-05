module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Yi-Heng Liu, "On the Structure and
   Generators of the $n$th-order Chromatic Algebra", arXiv:2401.06095 (v1),
   https://arxiv.org/abs/2401.06095. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.Duality
public import PaperLib.Combinatorics.RibbonGraph.EdgeDeletion
public import PaperLib.GroupTheory.Perm.FirstReturn.Basic

import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Component-Planar Ribbon Graph Surgeries

This module formalizes component-wise planarity (`IsComponentPlanar`) and topological ribbon-graph
surgeries needed for chromatic diagrams in `arXiv:2401.06095v1`, proved using standard Lean axioms:

* `IsComponentPlanar`: every connected component of a ribbon graph has genus zero, characterized
  equivalently by `M.eulerChar = 2 * (M.componentCount : ℤ)` and by component-wise `IsPlanar`.
* `isComponentPlanar_restrict_iff` and `sumRibbonGraph`: invariance of component-planarity under
  splitting along monodromy-invariant dart predicates and taking disjoint unions.
* `deleteEdges`, `IsComponentPlanar.deleteEdge`, and `IsComponentPlanar.deleteEdges`: universal
  planar edge deletion for single edges and arbitrary edge-closed subsets of darts.
* `withRotSwap` and `withRotMulSwap`: vertex cycle splitting (`M.rot.SameCycle a b`) and
  cross-component vertex merging (`M.componentOf a ≠ M.componentOf b`) preserving
  `IsComponentPlanar`.
* `contractEdge` and `IsComponentPlanar.contractEdge`: ribbon edge contraction via first-return
  rotation after swapping `{d, M.edgeRev d}`, proved planar via Poincaré duality with `deleteEdge`,
  together with vertex, edge, face, and Euler-characteristic formulas for non-loop edges.
-/

public section

namespace Papers.arxiv_2401_06095

open Equiv TauCeti PaperLib

/-! ### 1. Component-Planarity Predicate -/

section ComponentPlanar

/-- Every connected component of a ribbon graph `M` is planar, expressed via the Euler
characteristic identity `M.eulerChar = 2 * (M.componentCount : ℤ)`. -/
@[expose] def IsComponentPlanar (M : RibbonGraph.{0}) : Prop :=
  M.eulerChar = 2 * (M.componentCount : ℤ)

/-- Characterization of `IsComponentPlanar` as `M.eulerChar = 2 * (M.componentCount : ℤ)`. -/
@[simp]
theorem isComponentPlanar_iff (M : RibbonGraph.{0}) :
    IsComponentPlanar M ↔ M.eulerChar = 2 * (M.componentCount : ℤ) :=
  Iff.rfl

private theorem componentCount_eq_card_quotient (M : RibbonGraph.{0}) :
    M.componentCount = Nat.card (MulAction.orbitRel.Quotient M.monodromyGroup M.D) := by
  rw [M.componentCount_def, ← Nat.card_eq_fintype_card]; rfl

/-- Orbit-count characterization of `IsComponentPlanar`, matching the equality case of the
two-permutation Euler bound for `M.rot` and `M.edgeRev`. -/
theorem isComponentPlanar_iff_orbitCount (M : RibbonGraph.{0}) :
    IsComponentPlanar M ↔
      orbitCount M.rot + orbitCount M.edgeRev + orbitCount (M.edgeRev * M.rot) =
        Nat.card M.D +
          2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {M.rot, M.edgeRev}) M.D) := by
  rw [isComponentPlanar_iff, M.eulerChar_def, M.vertexCount_eq_orbitCount,
    M.faceCount_eq_orbitCount_mul, componentCount_eq_card_quotient, M.monodromyGroup_def]
  have hE2 := M.two_mul_edgeCount
  have hEo := M.edgeCount_eq_orbitCount
  have hcard : Nat.card M.D = Fintype.card M.D := Nat.card_eq_fintype_card
  omega

/-- A ribbon graph satisfies `IsComponentPlanar` if and only if every connected component ribbon
graph `(M.componentRibbonGraph c)` is planar. -/
theorem isComponentPlanar_iff_forall_component (M : RibbonGraph.{0}) :
    IsComponentPlanar M ↔ ∀ c : M.ConnectedComponent, (M.componentRibbonGraph c).IsPlanar := by
  classical
  rw [isComponentPlanar_iff]
  refine ⟨fun h c ↦ ?_, fun h ↦ ?_⟩
  · rw [(M.componentRibbonGraph c).isPlanar_iff_eulerChar_eq_two]
    refine ⟨M.isConnected_componentRibbonGraph c, ?_⟩
    have hsum := M.eulerChar_eq_sum_componentRibbonGraph
    have hle : ∀ c', (M.componentRibbonGraph c').eulerChar ≤ 2 := fun c' ↦
      (M.isConnected_componentRibbonGraph c').eulerChar_le_two
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset M.ConnectedComponent)
      (fun c' ↦ (M.componentRibbonGraph c').eulerChar) (Finset.mem_univ c)
    have hrest : ∑ c' ∈ (Finset.univ : Finset M.ConnectedComponent).erase c,
        (M.componentRibbonGraph c').eulerChar ≤
        ∑ _c' ∈ (Finset.univ : Finset M.ConnectedComponent).erase c, (2 : ℤ) :=
      Finset.sum_le_sum fun c' _ ↦ hle c'
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
      ← M.componentCount_def, nsmul_eq_mul] at hrest
    have hc_le := hle c
    have hpos : 1 ≤ M.componentCount :=
      M.componentCount_def ▸ Finset.card_pos.mpr ⟨c, Finset.mem_univ c⟩
    have hcast : ((M.componentCount - 1 : ℕ) : ℤ) = (M.componentCount : ℤ) - 1 := by omega
    rw [hcast] at hrest; omega
  · rw [M.eulerChar_eq_sum_componentRibbonGraph, M.componentCount_def]
    have h2 : ∀ c, (M.componentRibbonGraph c).eulerChar = 2 := fun c ↦
      ((M.componentRibbonGraph c).isPlanar_iff_eulerChar_eq_two.mp (h c)).2
    simp [h2, mul_comm]

/-- Any connected planar ribbon graph satisfies `IsComponentPlanar`. -/
theorem isComponentPlanar_of_isPlanar {M : RibbonGraph.{0}} (hM : M.IsPlanar) :
    IsComponentPlanar M := by
  rw [isComponentPlanar_iff]
  have hcc1 := M.isConnected_iff_componentCount_eq_one.mp (M.isPlanar_iff.mp hM).1
  have he2 := (M.isPlanar_iff_eulerChar_eq_two.mp hM).2
  omega

/-- A connected component-planar ribbon graph is planar (`IsPlanar`). -/
theorem IsComponentPlanar.isPlanar_of_isConnected {M : RibbonGraph.{0}} (hM : IsComponentPlanar M)
    (hconn : M.IsConnected) : M.IsPlanar := by
  rw [isComponentPlanar_iff] at hM
  have hcc1 := M.isConnected_iff_componentCount_eq_one.mp hconn
  exact M.isPlanar_iff_eulerChar_eq_two.mpr ⟨hconn, by omega⟩

private theorem componentCount_eq_of_iso {M N : RibbonGraph.{0}} (e : M.Iso N) :
    M.componentCount = N.componentCount := by
  rw [M.componentCount_def, N.componentCount_def]
  refine Fintype.card_congr (Quotient.congr e.dart fun d₁ d₂ ↦ ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩)
  · refine ⟨e.monodromyGroupEquiv g, ?_⟩
    change (e.monodromyGroupEquiv g : Equiv.Perm N.D) (e.dart d₂) = e.dart d₁
    change (g : Equiv.Perm M.D) d₂ = d₁ at hg
    rw [e.coe_monodromyGroupEquiv_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply, hg]
  · refine ⟨e.monodromyGroupEquiv.symm g, e.dart.injective ?_⟩
    change e.dart ((e.monodromyGroupEquiv.symm g : Equiv.Perm M.D) d₂) = e.dart d₁
    change (g : Equiv.Perm N.D) (e.dart d₂) = e.dart d₁ at hg
    have he := e.coe_monodromyGroupEquiv_apply (e.monodromyGroupEquiv.symm g)
    rw [MulEquiv.apply_symm_apply] at he
    rw [he, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hg
    exact hg

/-- Component-planarity is transported along ribbon-graph isomorphisms. -/
theorem IsComponentPlanar.of_iso {M N : RibbonGraph.{0}} (e : M.Iso N)
    (hM : IsComponentPlanar M) : IsComponentPlanar N := by
  rw [isComponentPlanar_iff] at hM ⊢
  rw [← e.eulerChar_eq, ← componentCount_eq_of_iso e]; exact hM

/-- Ribbon-graph isomorphisms preserve `IsComponentPlanar`. -/
theorem isComponentPlanar_iff_of_iso {M N : RibbonGraph.{0}} (e : M.Iso N) :
    IsComponentPlanar M ↔ IsComponentPlanar N :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

private theorem componentCount_dual (M : RibbonGraph.{0}) :
    M.dual.componentCount = M.componentCount := by
  rw [M.dual.componentCount_def, M.componentCount_def]
  refine Fintype.card_congr (Quotient.congr (Equiv.refl M.D) fun x y ↦ ?_)
  have hm : M.dual.monodromyGroup = M.monodromyGroup := M.monodromyGroup_dual
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨⟨g.1, hm ▸ g.2⟩, hg⟩, fun ⟨g, hg⟩ ↦ ⟨⟨g.1, hm.symm ▸ g.2⟩, hg⟩⟩

/-- Poincaré duality preserves `IsComponentPlanar`. -/
theorem isComponentPlanar_dual_iff (M : RibbonGraph.{0}) :
    IsComponentPlanar M.dual ↔ IsComponentPlanar M := by
  rw [isComponentPlanar_iff, isComponentPlanar_iff, M.eulerChar_dual, componentCount_dual]

/-- The Poincaré dual of a component-planar ribbon graph is component-planar. -/
theorem IsComponentPlanar.dual {M : RibbonGraph.{0}} (hM : IsComponentPlanar M) :
    IsComponentPlanar M.dual :=
  (isComponentPlanar_dual_iff M).mpr hM

end ComponentPlanar

/-! ### 2. Restriction Split and Disjoint Union -/

section RestrictAndSum

private theorem perm_orbitCount_split {α : Type*} [Finite α] (σ : Equiv.Perm α) (P : α → Prop)
    (hP : ∀ x, P (σ x) ↔ P x) :
    orbitCount σ = orbitCount (σ.subtypePerm hP) +
      orbitCount (σ.subtypePerm (p := fun x ↦ ¬ P x) (fun x ↦ (hP x).not)) := by
  classical
  let σ₁ := σ.subtypePerm hP
  let σ₂ := σ.subtypePerm (p := fun x ↦ ¬ P x) (fun x ↦ (hP x).not)
  have hfr₁ : σ₁ = σ.firstReturn P := by
    ext x; exact congrArg Subtype.val (σ.firstReturn_apply_of_apply P ((hP x.1).mpr x.2)).symm
  have hfr₂ : σ₂ = σ.firstReturn (fun x ↦ ¬ P x) := by
    ext x; exact congrArg Subtype.val
      (σ.firstReturn_apply_of_apply (fun x ↦ ¬ P x) ((hP x.1).not.mpr x.2)).symm
  have hsc₁ (x y : {a // P a}) : σ₁.SameCycle x y ↔ σ.SameCycle x.1 y.1 := by
    rw [hfr₁, Equiv.Perm.sameCycle_firstReturn_iff]
  have hsc₂ (x y : {a // ¬ P a}) : σ₂.SameCycle x y ↔ σ.SameCycle x.1 y.1 := by
    rw [hfr₂, Equiv.Perm.sameCycle_firstReturn_iff]
  have hinvP : ∀ x y, σ.SameCycle x y → (P x ↔ P y) := fun x y hxy ↦ by
    have hb := hxy.apply_eq_of_apply_eq (f := fun z ↦ decide (P z))
      (fun z ↦ decide_eq_decide.mpr (hP z))
    exact decide_eq_decide.mp hb
  let φ : Quotient (Equiv.Perm.SameCycle.setoid σ₁) ⊕ Quotient (Equiv.Perm.SameCycle.setoid σ₂) →
      Quotient (Equiv.Perm.SameCycle.setoid σ) :=
    Sum.elim (Quotient.map Subtype.val fun x y h ↦ (hsc₁ x y).mp h)
      (Quotient.map Subtype.val fun x y h ↦ (hsc₂ x y).mp h)
  have hinj : Function.Injective φ := by
    rintro (q₁ | q₁) (q₂ | q₂) h
    · induction q₁ using Quotient.inductionOn with | _ x =>
      induction q₂ using Quotient.inductionOn with | _ y =>
      exact congrArg Sum.inl (Quotient.sound ((hsc₁ x y).mpr (Quotient.exact h)))
    · induction q₁ using Quotient.inductionOn with | _ x =>
      induction q₂ using Quotient.inductionOn with | _ y =>
      exact absurd ((hinvP x.1 y.1 (Quotient.exact h)).mp x.2) y.2
    · induction q₁ using Quotient.inductionOn with | _ x =>
      induction q₂ using Quotient.inductionOn with | _ y =>
      exact absurd ((hinvP x.1 y.1 (Quotient.exact h)).mpr y.2) x.2
    · induction q₁ using Quotient.inductionOn with | _ x =>
      induction q₂ using Quotient.inductionOn with | _ y =>
      exact congrArg Sum.inr (Quotient.sound ((hsc₂ x y).mpr (Quotient.exact h)))
  have hbij : Function.Bijective φ := ⟨hinj, fun q ↦ Quotient.inductionOn q fun a ↦
    if ha : P a then ⟨Sum.inl ⟦⟨a, ha⟩⟧, rfl⟩ else ⟨Sum.inr ⟦⟨a, ha⟩⟧, rfl⟩⟩
  have hcard := Nat.card_congr (Equiv.ofBijective φ hbij)
  rw [Nat.card_sum, ← orbitCount_def, ← orbitCount_def, ← orbitCount_def] at hcard
  exact hcard.symm

private theorem monodromy_invariant {M : RibbonGraph.{0}} (Q : M.D → Prop)
    (hrot : ∀ d, Q (M.rot d) ↔ Q d) (hedge : ∀ d, Q (M.edgeRev d) ↔ Q d)
    {τ : Equiv.Perm M.D} (hτ : τ ∈ M.monodromyGroup) (d : M.D) : Q (τ d) ↔ Q d := by
  rw [M.monodromyGroup_def] at hτ
  refine Subgroup.closure_induction (fun ρ hρ x ↦ ?_) (fun _ ↦ Iff.rfl)
    (fun _ _ _ _ ih₁ ih₂ x ↦ (ih₁ _).trans (ih₂ x))
    (fun ρ _ ih x ↦ by simpa using (ih (ρ⁻¹ x)).symm) hτ d
  rcases hρ with rfl | rfl
  · exact hrot x
  · exact hedge x

private theorem restrict_componentOf_iff {M : RibbonGraph.{0}} (Q : M.D → Prop) [DecidablePred Q]
    (hrot : ∀ d, Q (M.rot d) ↔ Q d) (hedge : ∀ d, Q (M.edgeRev d) ↔ Q d)
    {x y : (M.restrict Q hrot hedge).D} :
    (M.restrict Q hrot hedge).componentOf x = (M.restrict Q hrot hedge).componentOf y ↔
      M.componentOf x.1 = M.componentOf y.1 := by
  let R := M.restrict Q hrot hedge
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨g, hg⟩ := R.componentOf_eq_componentOf_iff.mp h
    have hstep : ∀ τ ∈ Subgroup.closure ({R.rot, R.edgeRev} : Set (Equiv.Perm R.D)),
        ∀ z : R.D, M.componentOf (τ z).1 = M.componentOf z.1 := fun τ hτ ↦
      Subgroup.closure_induction (fun ρ hρ z ↦ by
          rcases hρ with rfl | rfl
          · exact M.componentOf_rot z.1
          · exact M.componentOf_edgeRev z.1)
        (fun _ ↦ rfl) (fun _ _ _ _ ih₁ ih₂ z ↦ (ih₁ _).trans (ih₂ z))
        (fun ρ _ ih z ↦ by simpa using (ih (ρ⁻¹ z)).symm) hτ
    rw [← hg]; exact hstep g.1 (R.monodromyGroup_def ▸ g.2) y
  · obtain ⟨g, hg⟩ := M.componentOf_eq_componentOf_iff.mp h
    have hstep : ∀ τ ∈ Subgroup.closure ({M.rot, M.edgeRev} : Set (Equiv.Perm M.D)),
        ∀ z : R.D, ∃ hz : Q (τ z.1), R.componentOf ⟨τ z.1, hz⟩ = R.componentOf z := fun τ hτ ↦
      Subgroup.closure_induction
        (fun ρ hρ z ↦ by
          rcases hρ with rfl | rfl
          · exact ⟨(hrot z.1).mpr z.2, R.componentOf_rot z⟩
          · exact ⟨(hedge z.1).mpr z.2, R.componentOf_edgeRev z⟩)
        (fun z ↦ ⟨z.2, rfl⟩)
        (fun _ _ _ _ ih₁ ih₂ z ↦
          let ⟨_, h₂⟩ := ih₂ z; let ⟨h₁, h₁'⟩ := ih₁ _
          ⟨by simpa only [Equiv.Perm.mul_apply] using h₁, h₁'.trans h₂⟩)
        (fun ρ hρ ih z ↦ by
          have hw := (monodromy_invariant Q hrot hedge (M.monodromyGroup_def ▸ inv_mem hρ) z.1).mpr
            z.2
          obtain ⟨hb, hcb⟩ := ih ⟨ρ⁻¹ z.1, hw⟩
          have hsub : (⟨ρ (ρ⁻¹ z.1), hb⟩ : R.D) = z := Subtype.ext (by simp)
          exact ⟨hw, (hsub ▸ hcb).symm⟩) hτ
    obtain ⟨hz, hcz⟩ := hstep g.1 (M.monodromyGroup_def ▸ g.2) y
    have heq : (⟨(g : Equiv.Perm M.D) y.1, hz⟩ : R.D) = x := Subtype.ext hg
    rwa [heq] at hcz

/-- Additivity of `eulerChar` when splitting a ribbon graph along a monodromy-invariant dart
predicate `P`. -/
theorem eulerChar_restrict_add (M : RibbonGraph.{0}) (P : M.D → Prop) [DecidablePred P]
    (hrot : ∀ d, P (M.rot d) ↔ P d) (hedge : ∀ d, P (M.edgeRev d) ↔ P d) :
    M.eulerChar =
      (M.restrict P hrot hedge).eulerChar +
        (M.restrict (fun d ↦ ¬ P d) (fun d ↦ (hrot d).not) (fun d ↦ (hedge d).not)).eulerChar := by
  let R₁ := M.restrict P hrot hedge
  let R₂ := M.restrict (fun d ↦ ¬ P d) (fun d ↦ (hrot d).not) (fun d ↦ (hedge d).not)
  have hV : M.vertexCount = R₁.vertexCount + R₂.vertexCount := by
    rw [M.vertexCount_eq_orbitCount, R₁.vertexCount_eq_orbitCount, R₂.vertexCount_eq_orbitCount]
    exact perm_orbitCount_split M.rot P hrot
  have hE : M.edgeCount = R₁.edgeCount + R₂.edgeCount := by
    rw [M.edgeCount_eq_orbitCount, R₁.edgeCount_eq_orbitCount, R₂.edgeCount_eq_orbitCount]
    exact perm_orbitCount_split M.edgeRev P hedge
  have hface_P : ∀ d, P (M.facePerm d) ↔ P d := fun d ↦ by
    rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]
    exact Iff.trans (by simpa using (hrot (M.rot⁻¹ (M.edgeRev d))).symm) (hedge d)
  have hF : M.faceCount = R₁.faceCount + R₂.faceCount := by
    rw [M.faceCount_eq_orbitCount, R₁.faceCount_eq_orbitCount, R₂.faceCount_eq_orbitCount]
    have hf₁ : R₁.facePerm = M.facePerm.subtypePerm hface_P :=
      Equiv.ext fun d ↦ Subtype.ext (M.restrict_facePerm_apply P hrot hedge d)
    have hf₂ : R₂.facePerm = M.facePerm.subtypePerm (p := fun d ↦ ¬ P d)
        (fun d ↦ (hface_P d).not) :=
      Equiv.ext fun d ↦ Subtype.ext (M.restrict_facePerm_apply (fun d ↦ ¬ P d) _ _ d)
    rw [hf₁, hf₂]; exact perm_orbitCount_split M.facePerm P hface_P
  rw [M.eulerChar_def, R₁.eulerChar_def, R₂.eulerChar_def]; omega

/-- Additivity of `componentCount` when splitting a ribbon graph along a monodromy-invariant dart
predicate `P`. -/
theorem componentCount_restrict_add (M : RibbonGraph.{0}) (P : M.D → Prop) [DecidablePred P]
    (hrot : ∀ d, P (M.rot d) ↔ P d) (hedge : ∀ d, P (M.edgeRev d) ↔ P d) :
    M.componentCount =
      (M.restrict P hrot hedge).componentCount +
        (M.restrict (fun d ↦ ¬ P d) (fun d ↦ (hrot d).not)
          (fun d ↦ (hedge d).not)).componentCount := by
  let R₁ := M.restrict P hrot hedge
  let R₂ := M.restrict (fun d ↦ ¬ P d) (fun d ↦ (hrot d).not) (fun d ↦ (hedge d).not)
  rw [componentCount_eq_card_quotient M, componentCount_eq_card_quotient R₁,
    componentCount_eq_card_quotient R₂]
  let φ : R₁.ConnectedComponent ⊕ R₂.ConnectedComponent → M.ConnectedComponent :=
    Sum.elim
      (Quotient.map Subtype.val fun x y h ↦
        Quotient.exact ((restrict_componentOf_iff P hrot hedge).mp (Quotient.sound h)))
      (Quotient.map Subtype.val fun x y h ↦
        Quotient.exact ((restrict_componentOf_iff (fun d ↦ ¬ P d) _ _).mp (Quotient.sound h)))
  have hinj : Function.Injective φ := by
    rintro (q₁ | q₁) (q₂ | q₂) h
    · induction q₁ using Quotient.inductionOn with | _ x =>
      induction q₂ using Quotient.inductionOn with | _ y =>
      exact congrArg Sum.inl
        ((restrict_componentOf_iff P hrot hedge).mpr (Quotient.sound (Quotient.exact h)))
    · induction q₁ using Quotient.inductionOn with | _ x =>
      induction q₂ using Quotient.inductionOn with | _ y =>
      obtain ⟨g, hg⟩ := M.componentOf_eq_componentOf_iff.mp (Quotient.sound (Quotient.exact h))
      have hx : P ((g : Equiv.Perm M.D) y.1) := hg.symm ▸ x.2
      exact absurd ((monodromy_invariant P hrot hedge g.2 y.1).mp hx) y.2
    · induction q₁ using Quotient.inductionOn with | _ x =>
      induction q₂ using Quotient.inductionOn with | _ y =>
      obtain ⟨g, hg⟩ := M.componentOf_eq_componentOf_iff.mp (Quotient.sound (Quotient.exact h))
      have hx : ¬ P ((g : Equiv.Perm M.D) y.1) := hg.symm ▸ x.2
      exact False.elim (hx ((monodromy_invariant P hrot hedge g.2 y.1).mpr y.2))
    · induction q₁ using Quotient.inductionOn with | _ x =>
      induction q₂ using Quotient.inductionOn with | _ y =>
      exact congrArg Sum.inr
        ((restrict_componentOf_iff (fun d ↦ ¬ P d) _ _).mpr (Quotient.sound (Quotient.exact h)))
  have hbij : Function.Bijective φ := ⟨hinj, fun q ↦ Quotient.inductionOn q fun a ↦
    if ha : P a then ⟨Sum.inl (R₁.componentOf ⟨a, ha⟩), rfl⟩
    else ⟨Sum.inr (R₂.componentOf ⟨a, ha⟩), rfl⟩⟩
  have hcard := Nat.card_congr (Equiv.ofBijective φ hbij)
  rw [Nat.card_sum] at hcard; exact hcard.symm

/-- Splitting `M` along a monodromy-invariant predicate `P` preserves `IsComponentPlanar` in both
directions: `M` is component-planar if and only if both `M.restrict P` and `M.restrict (¬ P)` are
component-planar. -/
theorem isComponentPlanar_restrict_iff (M : RibbonGraph.{0}) (P : M.D → Prop) [DecidablePred P]
    (hrot : ∀ d, P (M.rot d) ↔ P d) (hedge : ∀ d, P (M.edgeRev d) ↔ P d) :
    IsComponentPlanar M ↔
      IsComponentPlanar (M.restrict P hrot hedge) ∧
        IsComponentPlanar
          (M.restrict (fun d ↦ ¬ P d) (fun d ↦ (hrot d).not) (fun d ↦ (hedge d).not)) := by
  let R₁ := M.restrict P hrot hedge
  let R₂ := M.restrict (fun d ↦ ¬ P d) (fun d ↦ (hrot d).not) (fun d ↦ (hedge d).not)
  have hE := eulerChar_restrict_add M P hrot hedge
  have hC := componentCount_restrict_add M P hrot hedge
  have hle₁ := R₁.eulerChar_le_two_mul_componentCount
  have hle₂ := R₂.eulerChar_le_two_mul_componentCount
  simp only [isComponentPlanar_iff]
  dsimp only [R₁, R₂] at hle₁ hle₂
  omega

/-- Disjoint union of two ribbon graphs `M₁` and `M₂` on `M₁.D ⊕ M₂.D`. -/
@[expose] def sumRibbonGraph (M₁ M₂ : RibbonGraph.{0}) : RibbonGraph.{0} where
  D := M₁.D ⊕ M₂.D
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := M₁.rot.sumCongr M₂.rot
  edgeRev := M₁.edgeRev.sumCongr M₂.edgeRev
  isPerfectMatching_edgeRev := by
    rw [isPerfectMatching_iff]
    refine ⟨?_, ?_⟩
    · rintro (x | y)
      · exact congrArg Sum.inl (M₁.edgeRev_apply_apply x)
      · exact congrArg Sum.inr (M₂.edgeRev_apply_apply y)
    · rintro (x | y) h
      · exact M₁.edgeRev_ne x (Sum.inl.inj h)
      · exact M₂.edgeRev_ne y (Sum.inr.inj h)

/-- Vertex rotation of `sumRibbonGraph M₁ M₂`. -/
@[simp]
theorem sumRibbonGraph_rot (M₁ M₂ : RibbonGraph.{0}) :
    (sumRibbonGraph M₁ M₂).rot = M₁.rot.sumCongr M₂.rot := rfl

/-- Edge-reversal involution of `sumRibbonGraph M₁ M₂`. -/
@[simp]
theorem sumRibbonGraph_edgeRev (M₁ M₂ : RibbonGraph.{0}) :
    (sumRibbonGraph M₁ M₂).edgeRev = M₁.edgeRev.sumCongr M₂.edgeRev := rfl

private theorem sumRibbonGraph_split (M₁ M₂ : RibbonGraph.{0}) :
    (sumRibbonGraph M₁ M₂).eulerChar = M₁.eulerChar + M₂.eulerChar ∧
      (sumRibbonGraph M₁ M₂).componentCount = M₁.componentCount + M₂.componentCount := by
  classical
  let S := sumRibbonGraph M₁ M₂
  let P : S.D → Prop := fun d ↦ d.isLeft = true
  have hrot : ∀ d, P (S.rot d) ↔ P d := by rintro (x | y) <;> rfl
  have hedge : ∀ d, P (S.edgeRev d) ↔ P d := by rintro (x | y) <;> rfl
  let e₁ : (S.restrict P hrot hedge).Iso M₁ :=
    { dart :=
        { toFun := fun z ↦ match z with
            | ⟨Sum.inl x, _⟩ => x
            | ⟨Sum.inr _, hz⟩ => Bool.noConfusion hz
          invFun := fun x ↦ ⟨Sum.inl x, rfl⟩
          left_inv := fun z ↦ match z with
            | ⟨Sum.inl _, _⟩ => rfl
            | ⟨Sum.inr _, hz⟩ => Bool.noConfusion hz
          right_inv := fun _ ↦ rfl }
      map_rot := fun z ↦ match z with
        | ⟨Sum.inl _, _⟩ => rfl
        | ⟨Sum.inr _, hz⟩ => Bool.noConfusion hz
      map_edgeRev := fun z ↦ match z with
        | ⟨Sum.inl _, _⟩ => rfl
        | ⟨Sum.inr _, hz⟩ => Bool.noConfusion hz }
  let e₂ : (S.restrict (fun d ↦ ¬ P d) (fun d ↦ (hrot d).not) (fun d ↦ (hedge d).not)).Iso M₂ :=
    { dart :=
        { toFun := fun z ↦ match z with
            | ⟨Sum.inr y, _⟩ => y
            | ⟨Sum.inl _, hz⟩ => (hz rfl).elim
          invFun := fun y ↦ ⟨Sum.inr y, fun h ↦ Bool.noConfusion h⟩
          left_inv := fun z ↦ match z with
            | ⟨Sum.inl _, hz⟩ => (hz rfl).elim
            | ⟨Sum.inr _, _⟩ => rfl
          right_inv := fun _ ↦ rfl }
      map_rot := fun z ↦ match z with
        | ⟨Sum.inl _, hz⟩ => (hz rfl).elim
        | ⟨Sum.inr _, _⟩ => rfl
      map_edgeRev := fun z ↦ match z with
        | ⟨Sum.inl _, hz⟩ => (hz rfl).elim
        | ⟨Sum.inr _, _⟩ => rfl }
  have hE := eulerChar_restrict_add S P hrot hedge
  have hC := componentCount_restrict_add S P hrot hedge
  rw [e₁.eulerChar_eq, e₂.eulerChar_eq] at hE
  rw [componentCount_eq_of_iso e₁, componentCount_eq_of_iso e₂] at hC
  exact ⟨hE, hC⟩

/-- Euler characteristic of `sumRibbonGraph M₁ M₂`. -/
@[simp]
theorem eulerChar_sumRibbonGraph (M₁ M₂ : RibbonGraph.{0}) :
    (sumRibbonGraph M₁ M₂).eulerChar = M₁.eulerChar + M₂.eulerChar :=
  (sumRibbonGraph_split M₁ M₂).1

/-- Connected-component count of `sumRibbonGraph M₁ M₂`. -/
@[simp]
theorem componentCount_sumRibbonGraph (M₁ M₂ : RibbonGraph.{0}) :
    (sumRibbonGraph M₁ M₂).componentCount = M₁.componentCount + M₂.componentCount :=
  (sumRibbonGraph_split M₁ M₂).2

/-- A disjoint union `sumRibbonGraph M₁ M₂` is component-planar if and only if both `M₁` and `M₂`
are component-planar. -/
theorem isComponentPlanar_sumRibbonGraph_iff (M₁ M₂ : RibbonGraph.{0}) :
    IsComponentPlanar (sumRibbonGraph M₁ M₂) ↔ IsComponentPlanar M₁ ∧ IsComponentPlanar M₂ := by
  have hle₁ := M₁.eulerChar_le_two_mul_componentCount
  have hle₂ := M₂.eulerChar_le_two_mul_componentCount
  simp only [isComponentPlanar_iff, eulerChar_sumRibbonGraph, componentCount_sumRibbonGraph,
    Nat.cast_add]
  omega

end RestrictAndSum

/-! ### 3. Universal Planar Edge Deletion -/

section PlanarEdgeDeletion

/-- Deleting a subset of edges (retaining darts satisfying `keep`) from a ribbon graph `M` via
first-return vertex rotation `M.rot.firstReturn keep` and restricted `edgeRev`. -/
@[expose] def deleteEdges (M : RibbonGraph.{0}) (keep : M.D → Prop) [DecidablePred keep]
    (hkeep : ∀ d, keep (M.edgeRev d) ↔ keep d) : RibbonGraph.{0} where
  D := {d : M.D // keep d}
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := M.rot.firstReturn keep
  edgeRev := M.edgeRev.subtypePerm hkeep
  isPerfectMatching_edgeRev := by
    rw [isPerfectMatching_iff]
    exact ⟨fun d ↦ Subtype.ext (M.edgeRev_apply_apply d.1),
      fun d h ↦ M.edgeRev_ne d.1 (congrArg Subtype.val h)⟩

/-- Vertex rotation of `deleteEdges M keep hkeep`. -/
@[simp]
theorem deleteEdges_rot (M : RibbonGraph.{0}) (keep : M.D → Prop) [DecidablePred keep]
    (hkeep : ∀ d, keep (M.edgeRev d) ↔ keep d) :
    (deleteEdges M keep hkeep).rot = M.rot.firstReturn keep := rfl

/-- Underlying dart value of `edgeRev` on `deleteEdges M keep hkeep`. -/
@[simp]
theorem deleteEdges_edgeRev_apply (M : RibbonGraph.{0}) (keep : M.D → Prop) [DecidablePred keep]
    (hkeep : ∀ d, keep (M.edgeRev d) ↔ keep d) (d : (deleteEdges M keep hkeep).D) :
    ((deleteEdges M keep hkeep).edgeRev d).1 = M.edgeRev d.1 := rfl

private theorem skipPerm_eq_firstReturn {α : Type*} (σ : Equiv.Perm α) [Finite α] [DecidableEq α]
    (a b : α) : skipPerm σ a b = σ.firstReturn (fun x ↦ x ≠ a ∧ x ≠ b) := by
  ext x
  rw [skipPerm_apply_val, Equiv.Perm.coe_firstReturn_apply, skipStep_def]
  have hr : σ.firstReturnTime (fun y ↦ y ≠ a ∧ y ≠ b) x =
      if σ x ≠ a ∧ σ x ≠ b then 1
      else if σ (σ x) ≠ a ∧ σ (σ x) ≠ b then 2 else 3 := by
    rw [Equiv.Perm.firstReturnTime_eq_iff]
    split_ifs with h1 h2
    · exact ⟨by omega, by simpa using h1, fun k hk0 hk ↦ by omega⟩
    · refine ⟨by omega, by simpa [pow_two] using h2, fun k hk0 hk ↦ ?_⟩
      obtain rfl : k = 1 := by omega
      simpa using h1
    · have h1' : σ x = a ∨ σ x = b := by tauto
      have h2' : σ (σ x) = a ∨ σ (σ x) = b := by tauto
      have h12 : σ (σ x) ≠ σ x := fun h ↦ h1'.elim
        (fun ha ↦ x.2.1 ((σ.injective h).symm.trans ha))
        (fun hb ↦ x.2.2 ((σ.injective h).symm.trans hb))
      have h32 : σ (σ (σ x)) ≠ σ (σ x) := fun h ↦ h12 (σ.injective h)
      have h31 : σ (σ (σ x)) ≠ σ x := fun h ↦ h2'.elim
        (fun ha ↦ x.2.1 ((σ.injective h).symm.trans ha))
        (fun hb ↦ x.2.2 ((σ.injective h).symm.trans hb))
      have hne3 : σ (σ (σ x)) ≠ a ∧ σ (σ (σ x)) ≠ b :=
        ⟨fun h3 ↦ h1'.elim (fun ha ↦ h31 (h3.trans ha.symm)) fun hb ↦
            h32 (h3.trans (h2'.resolve_right fun h ↦ h12 (h.trans hb.symm)).symm),
          fun h3 ↦ h1'.elim (fun ha ↦
            h32 (h3.trans (h2'.resolve_left fun h ↦ h12 (h.trans ha.symm)).symm))
            (fun hb ↦ h31 (h3.trans hb.symm))⟩
      refine ⟨by omega, by simpa [pow_succ] using hne3, fun k hk0 hk ↦ ?_⟩
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · simpa using h1
      · simpa [pow_two] using h2
  rw [hr]; split_ifs <;> simp [pow_succ]

private theorem isComponentPlanar_deleteEdge_of_isPlanar {M : RibbonGraph.{0}} (hM : M.IsPlanar)
    (d : M.D) : IsComponentPlanar (M.deleteEdge d) := by
  by_cases hE : M.edgeCount < 2
  · have hE2 := M.two_mul_edgeCount
    have hcard := M.card_deleteDart_add_two d
    have hpos : 0 < M.edgeCount := Fintype.card_pos_iff.mpr ⟨M.edgeOf d⟩
    have hempty : IsEmpty (M.deleteEdge d).D := by
      rw [← Fintype.card_eq_zero_iff]; change Fintype.card (M.DeleteDart d) = 0; omega
    exact (isComponentPlanar_iff_forall_component _).mpr fun c ↦ by
      obtain ⟨x, -⟩ := (M.deleteEdge d).componentOf_surjective c
      exact hempty.elim x
  · replace hE : 2 ≤ M.edgeCount := by omega
    by_cases hface : M.faceOf d ≠ M.faceOf (M.edgeRev d)
    · exact isComponentPlanar_of_isPlanar
        (((M.isPlanar_iff.mp hM).1.isPlanar_deleteEdge_iff_of_faceOf_ne hE hface).mpr hM)
    · push Not at hface
      by_cases hrot : M.rot d = d
      · exact isComponentPlanar_of_isPlanar (hM.isPlanar_deleteEdge_of_rot_eq hE hrot)
      · by_cases hrot' : M.rot (M.edgeRev d) = M.edgeRev d
        · let e : (M.deleteEdge d).Iso (M.deleteEdge (M.edgeRev d)) :=
            { dart := Equiv.subtypeEquivRight fun x ↦ by rw [M.edgeRev_apply_apply]; exact and_comm
              map_rot x := Subtype.ext <| by
                change skipStep M.rot d (M.edgeRev d) x.1 =
                  skipStep M.rot (M.edgeRev d) (M.edgeRev (M.edgeRev d)) x.1
                rw [M.edgeRev_apply_apply, skipStep_comm]
              map_edgeRev _ := rfl }
          exact isComponentPlanar_of_isPlanar
            (e.isPlanar_iff.mpr (hM.isPlanar_deleteEdge_of_rot_eq hE hrot'))
        · exact (isComponentPlanar_iff_forall_component _).mpr
            (hM.isPlanar_componentRibbonGraph_deleteEdge_of_bridge hE hface hrot hrot')

/-- Deleting any single edge `{d, M.edgeRev d}` from a component-planar ribbon graph preserves
`IsComponentPlanar`. -/
theorem IsComponentPlanar.deleteEdge {M : RibbonGraph.{0}} (hM : IsComponentPlanar M)
    (d : M.D) : IsComponentPlanar (M.deleteEdge d) := by
  classical
  let P : M.D → Prop := fun x ↦ M.componentOf x = M.componentOf d
  have hProt : ∀ x, P (M.rot x) ↔ P x := fun x ↦ by simp [P]
  have hPedge : ∀ x, P (M.edgeRev x) ↔ P x := fun x ↦ by simp [P]
  let R₁ := M.restrict P hProt hPedge
  let R₂ := M.restrict (fun x ↦ ¬ P x) (fun x ↦ (hProt x).not) (fun x ↦ (hPedge x).not)
  obtain ⟨hcp₁, hcp₂⟩ := (isComponentPlanar_restrict_iff M P hProt hPedge).mp hM
  have hconn₁ : R₁.IsConnected := by
    rw [R₁.isConnected_iff_componentCount_eq_one, R₁.componentCount_def, ← Nat.card_eq_fintype_card,
      Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun c₁ c₂ ↦ ?_⟩, ⟨R₁.componentOf ⟨d, rfl⟩⟩⟩
    obtain ⟨x₁, rfl⟩ := R₁.componentOf_surjective c₁
    obtain ⟨x₂, rfl⟩ := R₁.componentOf_surjective c₂
    exact (restrict_componentOf_iff P hProt hPedge).mpr (x₁.2.trans x₂.2.symm)
  have hdel₁ := isComponentPlanar_deleteEdge_of_isPlanar (hcp₁.isPlanar_of_isConnected hconn₁)
    ⟨d, rfl⟩
  let Q : (M.deleteEdge d).D → Prop := fun z ↦ M.componentOf z.1 = M.componentOf d
  have hQrot : ∀ z, Q ((M.deleteEdge d).rot z) ↔ Q z := fun z ↦ by
    have hrot_z : M.componentOf ((M.deleteEdge d).rot z).1 = M.componentOf z.1 :=
      M.componentOf_eq_componentOf_iff.mpr (by
        obtain ⟨k, hk⟩ := skipPerm_sameCycle M.rot d (M.edgeRev d) z
        exact ⟨⟨M.rot ^ k, zpow_mem M.rot_mem_monodromyGroup k⟩, hk⟩)
    exact ⟨fun h ↦ hrot_z.symm.trans h, fun h ↦ hrot_z.trans h⟩
  have hQedge : ∀ z, Q ((M.deleteEdge d).edgeRev z) ↔ Q z := fun z ↦ by
    simp [Q, M.componentOf_edgeRev]
  let d₀ : R₁.D := ⟨d, rfl⟩
  let e₁ : (R₁.deleteEdge d₀).Iso ((M.deleteEdge d).restrict Q hQrot hQedge) :=
    { dart :=
        { toFun z := ⟨⟨z.1.1, fun h ↦ z.2.1 (Subtype.ext h), fun h ↦ z.2.2 (Subtype.ext h)⟩, z.1.2⟩
          invFun z := ⟨⟨z.1.1, z.2⟩, fun h ↦ z.1.2.1 (congrArg Subtype.val h),
            fun h ↦ z.1.2.2 (congrArg Subtype.val h)⟩
          left_inv _ := rfl, right_inv _ := rfl }
      map_rot z := Subtype.ext <| Subtype.ext <| by
        change (skipStep R₁.rot d₀ (R₁.edgeRev d₀) z.1).1 = skipStep M.rot d (M.edgeRev d) z.1.1
        rw [skipStep_def, skipStep_def]
        have e1 : R₁.rot z.1 = d₀ ↔ M.rot z.1.1 = d := Subtype.ext_iff
        have e2 : R₁.rot z.1 = R₁.edgeRev d₀ ↔ M.rot z.1.1 = M.edgeRev d := Subtype.ext_iff
        have e3 : R₁.rot (R₁.rot z.1) = d₀ ↔ M.rot (M.rot z.1.1) = d := Subtype.ext_iff
        have e4 : R₁.rot (R₁.rot z.1) = R₁.edgeRev d₀ ↔
            M.rot (M.rot z.1.1) = M.edgeRev d := Subtype.ext_iff
        split_ifs <;> first | rfl | (exfalso; tauto)
      map_edgeRev _ := rfl }
  have hne_d : ∀ w : M.D, ¬ P w → w ≠ d ∧ w ≠ M.edgeRev d := fun w hw ↦
    ⟨fun h ↦ hw (h ▸ rfl), fun h ↦ hw (by
      change M.componentOf w = M.componentOf d; rw [h, M.componentOf_edgeRev])⟩
  let e₂ : R₂.Iso ((M.deleteEdge d).restrict (fun z ↦ ¬ Q z)
      (fun z ↦ (hQrot z).not) (fun z ↦ (hQedge z).not)) :=
    { dart := { toFun z := ⟨⟨z.1, hne_d z.1 z.2⟩, z.2⟩, invFun z := ⟨z.1.1, z.2⟩,
                left_inv _ := rfl, right_inv _ := rfl }
      map_rot z := Subtype.ext <| Subtype.ext <| by
        change M.rot z.1 = skipStep M.rot d (M.edgeRev d) z.1
        rw [skipStep_def]
        exact (ite_eq_left_iff.mpr fun h ↦
          (h (hne_d (M.rot z.1) ((hProt z.1).not.mpr z.2))).elim).symm
      map_edgeRev _ := rfl }
  exact (isComponentPlanar_restrict_iff (M.deleteEdge d) Q hQrot hQedge).mpr
    ⟨hdel₁.of_iso e₁, hcp₂.of_iso e₂⟩

private theorem isComponentPlanar_deleteEdges_aux :
    ∀ (k : ℕ) (M : RibbonGraph.{0}) (keep : M.D → Prop) [DecidablePred keep]
      (hkeep : ∀ d, keep (M.edgeRev d) ↔ keep d),
      IsComponentPlanar M → (Finset.univ.filter fun d : M.D ↦ ¬ keep d).card = k →
      IsComponentPlanar (deleteEdges M keep hkeep) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro M keep _ hkeep hM hk
    by_cases h0 : (Finset.univ.filter fun d : M.D ↦ ¬ keep d) = ∅
    · have hall : ∀ d : M.D, keep d := fun d ↦ by
        by_contra hd
        exact Finset.notMem_empty d (h0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩)
      let e : M.Iso (deleteEdges M keep hkeep) :=
        { dart := { toFun d := ⟨d, hall d⟩, invFun z := z.1,
                    left_inv _ := rfl, right_inv _ := rfl }
          map_rot d := Subtype.ext <| by
            change M.rot d = (M.rot.firstReturn keep ⟨d, hall d⟩).1
            rw [Equiv.Perm.firstReturn_apply_of_apply _ _ (hall (M.rot d))]
          map_edgeRev _ := rfl }
      exact hM.of_iso e
    · obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have hd_not : ¬ keep d := (Finset.mem_filter.mp hd).2
      have hdr_not : ¬ keep (M.edgeRev d) := fun h ↦ hd_not ((hkeep d).mp h)
      let keep' : M.D → Prop := fun x ↦ keep x ∨ x = d ∨ x = M.edgeRev d
      have hkeep' : ∀ x, keep' (M.edgeRev x) ↔ keep' x := fun x ↦ by
        simp only [keep', hkeep x]
        exact ⟨fun h ↦ h.elim Or.inl (fun h ↦ h.elim
            (fun hx ↦ Or.inr (Or.inr (by rw [← hx, M.edgeRev_apply_apply])))
            (fun hx ↦ Or.inr (Or.inl (M.edgeRev.injective hx)))),
          fun h ↦ h.elim Or.inl (fun h ↦ h.elim (fun hx ↦ Or.inr (Or.inr (by rw [hx])))
            (fun hx ↦ Or.inr (Or.inl (by rw [hx, M.edgeRev_apply_apply]))))⟩
      have hsub : (Finset.univ.filter fun x : M.D ↦ ¬ keep' x) ⊂
          (Finset.univ.filter fun x : M.D ↦ ¬ keep x) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd_not⟩, by simp [keep']⟩
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, fun h ↦ hx.2 (Or.inl h)⟩
      have ih' := ih _ (hk ▸ Finset.card_lt_card hsub) M keep' hkeep' hM rfl
      let M' := deleteEdges M keep' hkeep'
      let d' : M'.D := ⟨d, Or.inr (Or.inl rfl)⟩
      have hqp : ∀ {a}, keep a → keep' a := fun {_} hx ↦ Or.inl hx
      have hpred : ∀ y : M'.D, (y ≠ d' ∧ y ≠ M'.edgeRev d') ↔ keep y.1 := fun y ↦ by
        have h1 : y ≠ d' ↔ y.1 ≠ d := Subtype.ext_iff.not
        have h2 : y ≠ M'.edgeRev d' ↔ y.1 ≠ M.edgeRev d := Subtype.ext_iff.not
        rw [h1, h2]
        rcases y with ⟨w, hw | rfl | rfl⟩
        · exact ⟨fun _ ↦ hw, fun _ ↦ ⟨fun h ↦ hd_not (h ▸ hw), fun h ↦ hdr_not (h ▸ hw)⟩⟩
        · exact ⟨fun h ↦ (h.1 rfl).elim, fun h ↦ (hd_not h).elim⟩
        · exact ⟨fun h ↦ (h.2 rfl).elim, fun h ↦ (hdr_not h).elim⟩
      let φ := (Equiv.subtypeSubtypeEquivSubtype hqp).symm.trans
        (Equiv.subtypeEquivRight fun x : M'.D ↦ (hpred x).symm)
      let e_iso : (M'.deleteEdge d').Iso (deleteEdges M keep hkeep) :=
        { dart := φ.symm
          map_rot z := Subtype.ext <| by
            let z₀ : {y : M'.D // y ≠ d' ∧ y ≠ M'.edgeRev d'} := ⟨z.1, z.2⟩
            have hrot_eq := Equiv.Perm.permCongr_firstReturn_firstReturn_of_le M.rot
              (p := keep') (q := keep) (fun _ hx ↦ Or.inl hx)
            have h1 := congrArg (fun σ : Equiv.Perm {a // keep a} ↦ (σ (φ.symm z₀)).1) hrot_eq
            have hcongr := Equiv.Perm.permCongr_firstReturn (Equiv.refl M'.D) M'.rot
              (fun y ↦ keep y.1) (fun y ↦ y ≠ d' ∧ y ≠ M'.edgeRev d') (fun y ↦ (hpred y).symm)
            have hrefl_M : (Equiv.refl M'.D).permCongr M'.rot = M'.rot := rfl
            rw [hrefl_M] at hcongr
            have h2 := congrArg (fun σ : Equiv.Perm {y : M'.D // y ≠ d' ∧ y ≠ M'.edgeRev d'} ↦
              ((σ z₀).1).1) hcongr
            change (φ.symm ((skipPerm M'.rot d' (M'.edgeRev d')) z₀)).1 =
              (M.rot.firstReturn keep (φ.symm z₀)).1
            rw [skipPerm_eq_firstReturn M'.rot d' (M'.edgeRev d')]
            have h4 : (φ.symm ((M'.rot.firstReturn (fun y ↦ y ≠ d' ∧ y ≠ M'.edgeRev d')) z₀)).1 =
                ((M'.rot.firstReturn (fun y ↦ y ≠ d' ∧ y ≠ M'.edgeRev d')) z₀).1.1 := rfl
            exact (h4.trans h2.symm).trans h1
          map_edgeRev _ := rfl }
      exact (ih'.deleteEdge d').of_iso e_iso

/-- **Universal Planar Edge-Deletion Theorem**: deleting any edge-closed subset of darts from a
component-planar ribbon graph yields a component-planar ribbon graph. -/
theorem IsComponentPlanar.deleteEdges {M : RibbonGraph.{0}} (hM : IsComponentPlanar M)
    (keep : M.D → Prop) [DecidablePred keep] (hkeep : ∀ d, keep (M.edgeRev d) ↔ keep d) :
    IsComponentPlanar (deleteEdges M keep hkeep) :=
  isComponentPlanar_deleteEdges_aux _ M keep hkeep hM rfl

end PlanarEdgeDeletion

/-! ### 4. Vertex Splitting and Cross-Component Vertex Merging -/

section VertexSwap

/-- Modifying a ribbon graph `M` by left-multiplying its vertex rotation by `Equiv.swap a b`. -/
@[expose] def withRotSwap (M : RibbonGraph.{0}) (a b : M.D) : RibbonGraph.{0} where
  D := M.D
  fintypeD := M.fintypeD
  decidableEqD := M.decidableEqD
  rot := Equiv.swap a b * M.rot
  edgeRev := M.edgeRev
  isPerfectMatching_edgeRev := M.isPerfectMatching_edgeRev

/-- Vertex rotation of `withRotSwap M a b`. -/
@[simp]
theorem withRotSwap_rot (M : RibbonGraph.{0}) (a b : M.D) :
    (withRotSwap M a b).rot = Equiv.swap a b * M.rot := rfl

/-- Edge-reversal involution of `withRotSwap M a b`. -/
@[simp]
theorem withRotSwap_edgeRev (M : RibbonGraph.{0}) (a b : M.D) :
    (withRotSwap M a b).edgeRev = M.edgeRev := rfl

/-- Modifying a ribbon graph `M` by right-multiplying its vertex rotation by `Equiv.swap a b`. -/
@[expose] def withRotMulSwap (M : RibbonGraph.{0}) (a b : M.D) : RibbonGraph.{0} where
  D := M.D
  fintypeD := M.fintypeD
  decidableEqD := M.decidableEqD
  rot := M.rot * Equiv.swap a b
  edgeRev := M.edgeRev
  isPerfectMatching_edgeRev := M.isPerfectMatching_edgeRev

/-- Vertex rotation of `withRotMulSwap M a b`. -/
@[simp]
theorem withRotMulSwap_rot (M : RibbonGraph.{0}) (a b : M.D) :
    (withRotMulSwap M a b).rot = M.rot * Equiv.swap a b := rfl

/-- Edge-reversal involution of `withRotMulSwap M a b`. -/
@[simp]
theorem withRotMulSwap_edgeRev (M : RibbonGraph.{0}) (a b : M.D) :
    (withRotMulSwap M a b).edgeRev = M.edgeRev := rfl

/-- Right-multiplying `M.rot` by `Equiv.swap a b` equals left-multiplying `M.rot` by
`Equiv.swap (M.rot a) (M.rot b)`. -/
theorem withRotMulSwap_eq_withRotSwap (M : RibbonGraph.{0}) (a b : M.D) :
    withRotMulSwap M a b = withRotSwap M (M.rot a) (M.rot b) := by
  have hrot : M.rot * Equiv.swap a b = Equiv.swap (M.rot a) (M.rot b) * M.rot := by
    ext x; simp only [Equiv.Perm.mul_apply]
    rcases eq_or_ne x a with rfl | hxa; · simp
    rcases eq_or_ne x b with rfl | hxb; · simp
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb,
      Equiv.swap_apply_of_ne_of_ne (M.rot.injective.ne hxa) (M.rot.injective.ne hxb)]
  simp only [withRotMulSwap, withRotSwap, hrot]

/-- **Vertex cycle splitting** (`withRotSwap`): splitting a single vertex cycle
`M.rot.SameCycle a b` by `Equiv.swap a b * M.rot` preserves `IsComponentPlanar`. -/
theorem IsComponentPlanar.withRotSwap_of_sameCycle {M : RibbonGraph.{0}} (hM : IsComponentPlanar M)
    {a b : M.D} (hcyc : M.rot.SameCycle a b) : IsComponentPlanar (withRotSwap M a b) := by
  rw [isComponentPlanar_iff_orbitCount] at hM ⊢
  exact orbitCount_swap_mul_add_orbitCount_add_orbitCount_mul_swap_mul_eq hcyc hM

/-- **Vertex cycle splitting** (`withRotMulSwap`): splitting a single vertex cycle
`M.rot.SameCycle a b` by `M.rot * Equiv.swap a b` preserves `IsComponentPlanar`. -/
theorem IsComponentPlanar.withRotMulSwap_of_sameCycle {M : RibbonGraph.{0}}
    (hM : IsComponentPlanar M) {a b : M.D} (hcyc : M.rot.SameCycle a b) :
    IsComponentPlanar (withRotMulSwap M a b) := by
  rw [withRotMulSwap_eq_withRotSwap]
  exact hM.withRotSwap_of_sameCycle (M.rot.sameCycle_apply_left.mpr
    (M.rot.sameCycle_apply_right.mpr hcyc))

/-- Merging two vertices from distinct connected components of `M` via `withRotSwap M a b` reduces
`componentCount` by exactly `1`. -/
theorem componentCount_withRotSwap_of_componentOf_ne {M : RibbonGraph.{0}} {a b : M.D}
    (hne : M.componentOf a ≠ M.componentOf b) :
    (withRotSwap M a b).componentCount + 1 = M.componentCount := by
  classical
  have hnot_rot : ¬ M.rot.SameCycle a b := fun ⟨k, hk⟩ ↦
    hne.symm (M.componentOf_eq_componentOf_iff.mpr
      ⟨⟨M.rot ^ k, zpow_mem M.rot_mem_monodromyGroup k⟩, hk⟩)
  let s : Equiv.Perm M.D := Equiv.swap a b
  let G : Subgroup (Equiv.Perm M.D) := Subgroup.closure {M.rot, M.edgeRev}
  let K : Subgroup (Equiv.Perm M.D) := Subgroup.closure {s * M.rot, M.edgeRev}
  let G' : Subgroup (Equiv.Perm M.D) := Subgroup.closure (insert s (G : Set (Equiv.Perm M.D)))
  let K' : Subgroup (Equiv.Perm M.D) := Subgroup.closure (insert s (K : Set (Equiv.Perm M.D)))
  have hsG : G ≤ G' := fun _ hg ↦ Subgroup.subset_closure (Set.mem_insert_of_mem s hg)
  have hsK : K ≤ K' := fun _ hg ↦ Subgroup.subset_closure (Set.mem_insert_of_mem s hg)
  have hGK : G' = K' := by
    apply le_antisymm <;> rw [Subgroup.closure_le, Set.insert_subset_iff]
    · refine ⟨Subgroup.subset_closure (Set.mem_insert s _),
        (Subgroup.closure_le K').mpr (Set.pair_subset_iff.mpr ⟨?_,
          hsK (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩)⟩
      have hm : s * (s * M.rot) ∈ K' :=
        K'.mul_mem (Subgroup.subset_closure (Set.mem_insert s _))
          (hsK (Subgroup.subset_closure (Set.mem_insert _ _)))
      rwa [Equiv.swap_mul_self_mul] at hm
    · exact ⟨Subgroup.subset_closure (Set.mem_insert s _),
        (Subgroup.closure_le G').mpr (Set.pair_subset_iff.mpr
          ⟨G'.mul_mem (Subgroup.subset_closure (Set.mem_insert s _))
            (hsG (Subgroup.subset_closure (Set.mem_insert _ _))),
          hsG (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩)⟩
  obtain ⟨k, hk⟩ := sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
    (M.rot.injective.mem_periodicPts b) hnot_rot
  have hmemK : b ∈ MulAction.orbit K a :=
    ⟨⟨(s * M.rot) ^ k, K.zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) k⟩, hk⟩
  have hcardK := card_orbitRelQuotient_closure_insert_swap_of_mem_orbit hmemK
  have hle_drop := G.card_orbitRelQuotient_le_card_orbitRelQuotient_closure_insert_swap_add_one a b
  let π : MulAction.orbitRel.Quotient G M.D → MulAction.orbitRel.Quotient G' M.D :=
    Quotient.map id fun _ _ ⟨g, hg⟩ ↦ ⟨⟨g.1, hsG g.2⟩, hg⟩
  have hsurj : Function.Surjective π := fun q ↦ Quotient.inductionOn q fun x ↦ ⟨⟦x⟧, rfl⟩
  have hnotinj : ¬ Function.Injective π := fun hinj ↦ by
    have hqa_ne_qb : Quotient.mk (MulAction.orbitRel G M.D) a ≠
        Quotient.mk (MulAction.orbitRel G M.D) b := fun hq ↦ by
      obtain ⟨g, hg⟩ := Quotient.exact hq
      exact hne (M.componentOf_eq_componentOf_iff.mpr
        ⟨⟨g.1, M.monodromyGroup_def.symm ▸ g.2⟩, hg⟩)
    have hπeq : π (Quotient.mk _ a) = π (Quotient.mk _ b) :=
      Quotient.sound ⟨⟨s, Subgroup.subset_closure (Set.mem_insert _ _)⟩,
        Equiv.swap_apply_right a b⟩
    exact hqa_ne_qb (hinj hπeq)
  have hlt := Fintype.card_lt_of_surjective_not_injective π hsurj hnotinj
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hlt
  have hcard_eq : ∀ {H₁ H₂ : Subgroup (Equiv.Perm M.D)}, H₁ = H₂ →
      Nat.card (MulAction.orbitRel.Quotient H₁ M.D) =
        Nat.card (MulAction.orbitRel.Quotient H₂ M.D) := by
    intro _ _ h; subst h; rfl
  have hGK_card : Nat.card (MulAction.orbitRel.Quotient G' M.D) =
      Nat.card (MulAction.orbitRel.Quotient K M.D) :=
    (hcard_eq hGK).trans hcardK
  rw [componentCount_eq_card_quotient (withRotSwap M a b), componentCount_eq_card_quotient M,
    (withRotSwap M a b).monodromyGroup_def, M.monodromyGroup_def]
  change Nat.card (MulAction.orbitRel.Quotient K M.D) + 1 =
    Nat.card (MulAction.orbitRel.Quotient G M.D)
  change Nat.card (MulAction.orbitRel.Quotient G M.D) ≤
    Nat.card (MulAction.orbitRel.Quotient G' M.D) + 1 at hle_drop
  omega

/-- Merging two vertices from distinct connected components of `M` via `withRotSwap M a b` reduces
`eulerChar` by `2`. -/
theorem eulerChar_withRotSwap_of_componentOf_ne {M : RibbonGraph.{0}} {a b : M.D}
    (hne : M.componentOf a ≠ M.componentOf b) :
    (withRotSwap M a b).eulerChar + 2 = M.eulerChar := by
  have hnot_rot : ¬ M.rot.SameCycle a b := fun ⟨k, hk⟩ ↦
    hne.symm (M.componentOf_eq_componentOf_iff.mpr
      ⟨⟨M.rot ^ k, zpow_mem M.rot_mem_monodromyGroup k⟩, hk⟩)
  have hnot_face : ¬ (M.rot * M.edgeRev).SameCycle a b := fun ⟨k, hk⟩ ↦
    hne.symm (M.componentOf_eq_componentOf_iff.mpr
      ⟨⟨(M.rot * M.edgeRev) ^ k,
        zpow_mem (mul_mem M.rot_mem_monodromyGroup M.edgeRev_mem_monodromyGroup) k⟩, hk⟩)
  have hV : (withRotSwap M a b).vertexCount + 1 = M.vertexCount := by
    rw [(withRotSwap M a b).vertexCount_eq_orbitCount, M.vertexCount_eq_orbitCount]
    exact orbitCount_swap_mul_add_one_of_not_sameCycle hnot_rot
  have hE : (withRotSwap M a b).edgeCount = M.edgeCount := by
    rw [(withRotSwap M a b).edgeCount_eq_orbitCount, M.edgeCount_eq_orbitCount]; rfl
  have hF : (withRotSwap M a b).faceCount + 1 = M.faceCount := by
    rw [(withRotSwap M a b).faceCount_eq_orbitCount_mul, M.faceCount_eq_orbitCount_mul]
    change orbitCount (M.edgeRev * (Equiv.swap a b * M.rot)) + 1 = orbitCount (M.edgeRev * M.rot)
    rw [orbitCount_mul_comm M.edgeRev _, mul_assoc, orbitCount_mul_comm M.edgeRev M.rot]
    exact orbitCount_swap_mul_add_one_of_not_sameCycle hnot_face
  rw [(withRotSwap M a b).eulerChar_def, M.eulerChar_def]; omega

/-- **Cross-component vertex merging** (`withRotSwap`): merging vertices `a` and `b` from distinct
connected components (`M.componentOf a ≠ M.componentOf b`) preserves `IsComponentPlanar`. -/
theorem IsComponentPlanar.withRotSwap_of_componentOf_ne {M : RibbonGraph.{0}}
    (hM : IsComponentPlanar M) {a b : M.D} (hne : M.componentOf a ≠ M.componentOf b) :
    IsComponentPlanar (withRotSwap M a b) := by
  rw [isComponentPlanar_iff] at hM ⊢
  have hE := eulerChar_withRotSwap_of_componentOf_ne hne
  have hC := componentCount_withRotSwap_of_componentOf_ne hne
  omega

/-- **Cross-component vertex merging** (`withRotMulSwap`): merging vertices `a` and `b` from
distinct connected components (`M.componentOf a ≠ M.componentOf b`) via `M.rot * Equiv.swap a b`
preserves `IsComponentPlanar`. -/
theorem IsComponentPlanar.withRotMulSwap_of_componentOf_ne {M : RibbonGraph.{0}}
    (hM : IsComponentPlanar M) {a b : M.D} (hne : M.componentOf a ≠ M.componentOf b) :
    IsComponentPlanar (withRotMulSwap M a b) := by
  rw [withRotMulSwap_eq_withRotSwap]
  exact hM.withRotSwap_of_componentOf_ne (by rwa [M.componentOf_rot, M.componentOf_rot])

end VertexSwap

/-! ### 5. Edge Contraction via Poincaré Duality -/

section EdgeContraction

/-- Contracting the edge `{d, M.edgeRev d}` in a ribbon graph `M`: removes `{d, M.edgeRev d}` from
`M.D`, takes the first-return permutation of `Equiv.swap d (M.edgeRev d) * M.rot` on surviving
darts, and restricts `M.edgeRev`. -/
@[expose] def contractEdge (M : RibbonGraph.{0}) (d : M.D) : RibbonGraph.{0} where
  D := {x : M.D // x ≠ d ∧ x ≠ M.edgeRev d}
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := (Equiv.swap d (M.edgeRev d) * M.rot).firstReturn (fun x ↦ x ≠ d ∧ x ≠ M.edgeRev d)
  edgeRev := M.edgeRev.subtypePerm fun x ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 (by rw [h]), fun h ↦ h1 (by rw [h, M.edgeRev_apply_apply])⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 (by rw [← h, M.edgeRev_apply_apply]),
        fun h ↦ h1 (M.edgeRev.injective h)⟩⟩
  isPerfectMatching_edgeRev := by
    rw [isPerfectMatching_iff]
    exact ⟨fun x ↦ Subtype.ext (M.edgeRev_apply_apply x.1),
      fun x h ↦ M.edgeRev_ne x.1 (congrArg Subtype.val h)⟩

/-- Vertex rotation of `contractEdge M d`. -/
@[simp]
theorem contractEdge_rot (M : RibbonGraph.{0}) (d : M.D) :
    (contractEdge M d).rot =
      (Equiv.swap d (M.edgeRev d) * M.rot).firstReturn (fun x ↦ x ≠ d ∧ x ≠ M.edgeRev d) := rfl

/-- Underlying dart value of `edgeRev` on `contractEdge M d`. -/
@[simp]
theorem contractEdge_edgeRev_apply (M : RibbonGraph.{0}) (d : M.D) (x : (contractEdge M d).D) :
    ((contractEdge M d).edgeRev x).1 = M.edgeRev x.1 := rfl

/-- Canonical ribbon-graph isomorphism between `((M.dual.deleteEdge d).dual)` and
`contractEdge M d`, given on darts by `(M.dual.deleteEdge d).edgeRev`. -/
def dualDeleteEdgeDualIsoContractEdge (M : RibbonGraph.{0}) (d : M.D) :
    ((M.dual.deleteEdge d).dual).Iso (contractEdge M d) := by
  let keep : M.D → Prop := fun x ↦ x ≠ d ∧ x ≠ M.edgeRev d
  have hkeep_rev : ∀ a, keep a ↔ keep (M.edgeRev a) := fun a ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 (by rw [← h, M.edgeRev_apply_apply]),
        fun h ↦ h1 (M.edgeRev.injective h)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 (by rw [h]), fun h ↦ h1 (by rw [h, M.edgeRev_apply_apply])⟩⟩
  have hkeep_swap : ∀ a, keep a ↔ keep (Equiv.swap d (M.edgeRev d) a) := fun a ↦ by
    dsimp only [keep]
    rcases eq_or_ne a d with h | had
    · subst h; rw [Equiv.swap_apply_left]; exact ⟨fun h ↦ (h.1 rfl).elim, fun h ↦ (h.2 rfl).elim⟩
    rcases eq_or_ne a (M.edgeRev d) with h | had'
    · rw [h, Equiv.swap_apply_right]; exact ⟨fun h ↦ (h.2 rfl).elim, fun h ↦ (h.1 rfl).elim⟩
    · rw [Equiv.swap_apply_of_ne_of_ne had had']
  refine
    { dart := (M.dual.deleteEdge d).edgeRev, map_rot := fun z ↦ ?_, map_edgeRev := fun _ ↦ rfl }
  let τ : Equiv.Perm M.D := M.edgeRev * M.rot * M.edgeRev * Equiv.swap d (M.edgeRev d)
  have hcongr1 := Equiv.Perm.permCongr_firstReturn M.edgeRev τ keep keep hkeep_rev
  have hperm1 : M.edgeRev.permCongr τ = M.rot * Equiv.swap d (M.edgeRev d) := by
    ext x
    change M.edgeRev (τ (M.edgeRev.symm x)) = (M.rot * Equiv.swap d (M.edgeRev d)) x
    dsimp only [τ]
    rw [M.edgeRev_symm]
    simp only [Equiv.Perm.mul_apply, M.edgeRev_apply_apply]
    congr 1
    rcases eq_or_ne x d with h | hxd
    · subst h; simp
    rcases eq_or_ne x (M.edgeRev d) with h | hxd'
    · rw [h]; simp [M.edgeRev_apply_apply]
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxd' (by rw [← h, M.edgeRev_apply_apply]))
        (fun h ↦ hxd (M.edgeRev.injective h)), Equiv.swap_apply_of_ne_of_ne hxd hxd',
        M.edgeRev_apply_apply]
  have hcongr2 := Equiv.Perm.permCongr_firstReturn (Equiv.swap d (M.edgeRev d))
    (Equiv.swap d (M.edgeRev d) * M.rot) keep keep hkeep_swap
  have hsub2 : (Equiv.swap d (M.edgeRev d)).subtypeEquiv hkeep_swap = Equiv.refl _ :=
    Equiv.ext fun u ↦ Subtype.ext (Equiv.swap_apply_of_ne_of_ne u.2.1 u.2.2)
  have hperm2 : (Equiv.swap d (M.edgeRev d)).permCongr (Equiv.swap d (M.edgeRev d) * M.rot) =
      M.rot * Equiv.swap d (M.edgeRev d) := by
    ext x; simp
  have hrefl : (Equiv.refl {a // keep a}).permCongr
      ((Equiv.swap d (M.edgeRev d) * M.rot).firstReturn keep) =
      (Equiv.swap d (M.edgeRev d) * M.rot).firstReturn keep := rfl
  rw [hsub2, hrefl, hperm2] at hcongr2
  rw [hperm1, ← hcongr2] at hcongr1
  apply Subtype.ext
  have hz' : M.edgeRev.subtypeEquiv hkeep_rev ⟨z.1, z.2⟩ =
      ⟨((M.dual.deleteEdge d).edgeRev z).1, ((M.dual.deleteEdge d).edgeRev z).2⟩ := rfl
  have happ := congrArg
    (fun σ : Equiv.Perm {x // keep x} ↦ (σ (M.edgeRev.subtypeEquiv hkeep_rev ⟨z.1, z.2⟩)).1)
    hcongr1
  rw [Equiv.permCongr_apply, (M.edgeRev.subtypeEquiv hkeep_rev).symm_apply_apply, hz'] at happ
  change M.edgeRev (((M.dual.deleteEdge d).dual).rot z).1 =
    (((swap d (M.edgeRev d) * M.rot).firstReturn keep) ⟨((M.dual.deleteEdge d).edgeRev z).1,
      ((M.dual.deleteEdge d).edgeRev z).2⟩).1
  rw [← happ]
  congr 1
  have hd1 : (((M.dual.deleteEdge d).dual).rot z).1 =
      skipStep (M.dual.facePerm * @Equiv.swap M.dual.D _ d (M.dual.edgeRev d))
        d (M.dual.edgeRev d) z.1 :=
    (congrArg (fun σ : Equiv.Perm (M.dual.deleteEdge d).D ↦ (σ z).1)
      (((M.dual.deleteEdge d).rot_dual).trans (M.dual.facePerm_deleteEdge d))).trans
      (skipPerm_apply_val _ _ _ z)
  have hd2 : ((τ.firstReturn keep) ⟨z.1, z.2⟩).1 = skipStep τ d (M.edgeRev d) z.1 := by
    rw [← skipPerm_eq_firstReturn τ d (M.edgeRev d), skipPerm_apply_val]
  have hστ : (M.dual.facePerm * @Equiv.swap M.dual.D _ d (M.dual.edgeRev d) : Equiv.Perm M.D) =
      τ := Equiv.ext fun w ↦ by
    change M.dual.facePerm (Equiv.swap d (M.edgeRev d) w) = τ w
    rw [M.facePerm_dual]; rfl
  exact hd1.trans
    ((congrArg (fun σ : Equiv.Perm M.D ↦ skipStep σ d (M.edgeRev d) z.1) hστ).trans hd2.symm)

/-- Contracting any edge `d` in a component-planar ribbon graph preserves `IsComponentPlanar`. -/
theorem IsComponentPlanar.contractEdge {M : RibbonGraph.{0}} (hM : IsComponentPlanar M)
    (d : M.D) : IsComponentPlanar (contractEdge M d) :=
  ((hM.dual.deleteEdge d).dual).of_iso (dualDeleteEdgeDualIsoContractEdge M d)

/-- Contracting an edge reduces `edgeCount` by `1`. -/
theorem edgeCount_contractEdge_add_one (M : RibbonGraph.{0}) (d : M.D) :
    (contractEdge M d).edgeCount + 1 = M.edgeCount := by
  rw [← (dualDeleteEdgeDualIsoContractEdge M d).edgeCount_eq, (M.dual.deleteEdge d).edgeCount_dual,
    M.dual.edgeCount_deleteEdge_add_one d, M.edgeCount_dual]

private theorem dual_not_leaf_of_not_sameCycle {M : RibbonGraph.{0}} {d : M.D}
    (hnl : ¬ M.rot.SameCycle d (M.edgeRev d))
    (hdeg : M.rot d ≠ d ∨ M.rot (M.edgeRev d) ≠ M.edgeRev d) :
    M.dual.rot d ≠ d ∧ M.dual.rot (M.dual.edgeRev d) ≠ M.dual.edgeRev d ∧
      ¬ (M.dual.rot d = M.dual.edgeRev d ∧ M.dual.rot (M.dual.edgeRev d) = d) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · change M.facePerm d = d at h
    rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply] at h
    exact hnl ⟨1, by simpa using (congrArg M.rot h).symm⟩
  · change M.facePerm (M.edgeRev d) = M.edgeRev d at h
    rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply, M.edgeRev_apply_apply] at h
    have h1 : d = M.rot (M.edgeRev d) := by simpa using congrArg M.rot h
    exact hnl ⟨-1, by rw [zpow_neg_one]; exact Equiv.Perm.inv_eq_iff_eq.mpr h1⟩
  · change M.facePerm d = M.edgeRev d at h1
    change M.facePerm (M.edgeRev d) = d at h2
    rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply] at h1 h2
    rw [M.edgeRev_apply_apply] at h2
    have hr2 : M.rot (M.edgeRev d) = M.edgeRev d := by simpa using (congrArg M.rot h1).symm
    have hr1 : M.rot d = d := by simpa using (congrArg M.rot h2).symm
    exact hdeg.elim (fun h ↦ h hr1) (fun h ↦ h hr2)

/-- Contracting a non-loop edge `{d, M.edgeRev d}` with at least one endpoint of degree `≥ 2`
preserves `faceCount`. -/
theorem faceCount_contractEdge_of_not_sameCycle (M : RibbonGraph.{0}) {d : M.D}
    (hnl : ¬ M.rot.SameCycle d (M.edgeRev d))
    (hdeg : M.rot d ≠ d ∨ M.rot (M.edgeRev d) ≠ M.edgeRev d) :
    (contractEdge M d).faceCount = M.faceCount := by
  obtain ⟨hd, hd', h2⟩ := dual_not_leaf_of_not_sameCycle hnl hdeg
  rw [← (dualDeleteEdgeDualIsoContractEdge M d).faceCount_eq, (M.dual.deleteEdge d).faceCount_dual,
    M.dual.vertexCount_deleteEdge_of_not_leaf hd hd' h2, M.vertexCount_dual]

/-- Contracting a non-loop edge `{d, M.edgeRev d}` with at least one endpoint of degree `≥ 2`
preserves `eulerChar`. -/
theorem eulerChar_contractEdge_of_not_sameCycle (M : RibbonGraph.{0}) {d : M.D}
    (hnl : ¬ M.rot.SameCycle d (M.edgeRev d))
    (hdeg : M.rot d ≠ d ∨ M.rot (M.edgeRev d) ≠ M.edgeRev d) :
    (contractEdge M d).eulerChar = M.eulerChar := by
  have hface : M.dual.faceOf d ≠ M.dual.faceOf (M.dual.edgeRev d) := fun h ↦ hnl <| by
    rw [← M.vertexOf_eq_vertexOf_iff]
    have hv := congrArg M.dualFaceEquivVertex h
    change M.dualFaceEquivVertex (M.dual.faceOf d) =
      M.dualFaceEquivVertex (M.dual.faceOf (M.edgeRev d)) at hv
    rw [M.dualFaceEquivVertex_faceOf d, M.dualFaceEquivVertex_faceOf (M.edgeRev d),
      M.edgeRev_apply_apply] at hv
    exact hv.symm
  obtain ⟨hd, hd', h2⟩ := dual_not_leaf_of_not_sameCycle hnl hdeg
  have hdrop := M.dual.droppedCycles_eq_zero_of_not_leaf hd hd' h2
  have he := M.dual.eulerChar_deleteEdge_add_of_faceOf_ne hface
  rw [hdrop, Nat.cast_zero, mul_zero, add_zero, M.eulerChar_dual] at he
  rw [← (dualDeleteEdgeDualIsoContractEdge M d).eulerChar_eq, (M.dual.deleteEdge d).eulerChar_dual,
    he]

/-- Contracting a non-loop edge `{d, M.edgeRev d}` with at least one endpoint of degree `≥ 2`
reduces `vertexCount` by `1`. -/
theorem vertexCount_contractEdge_of_not_sameCycle (M : RibbonGraph.{0}) {d : M.D}
    (hnl : ¬ M.rot.SameCycle d (M.edgeRev d))
    (hdeg : M.rot d ≠ d ∨ M.rot (M.edgeRev d) ≠ M.edgeRev d) :
    (contractEdge M d).vertexCount + 1 = M.vertexCount := by
  have hF := faceCount_contractEdge_of_not_sameCycle M hnl hdeg
  have hE := edgeCount_contractEdge_add_one M d
  have hχ := eulerChar_contractEdge_of_not_sameCycle M hnl hdeg
  rw [(contractEdge M d).eulerChar_def, M.eulerChar_def] at hχ
  omega

/-- Contracting a non-loop edge `{d, M.edgeRev d}` with at least one endpoint of degree `≥ 2` in a
component-planar ribbon graph preserves `componentCount`. -/
theorem componentCount_contractEdge_of_not_sameCycle {M : RibbonGraph.{0}}
    (hM : IsComponentPlanar M) {d : M.D} (hnl : ¬ M.rot.SameCycle d (M.edgeRev d))
    (hdeg : M.rot d ≠ d ∨ M.rot (M.edgeRev d) ≠ M.edgeRev d) :
    (contractEdge M d).componentCount = M.componentCount := by
  have hcp := hM.contractEdge d
  have hχ := eulerChar_contractEdge_of_not_sameCycle M hnl hdeg
  rw [isComponentPlanar_iff] at hM hcp
  omega

end EdgeContraction

end Papers.arxiv_2401_06095
