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

public import Papers.arxiv_2401_06095.Diagram

import Papers.arxiv_2401_06095.PlanarRibbon

/-!
# Vertical Stacking of Chromatic Pre-Diagrams

This module formalizes the vertical stacking operation `PreDiagram.vcomp` of planar
pre-diagrams along their middle boundary points, together with the induced middle-seam circles
`MidCircle` and proof of disk planarity, for Ethan Yi-Heng Liu, *On the Structure and Generators
of the $n$th-order Chromatic Algebra* (`arXiv:2401.06095v1`), proved under standard Lean axioms.

## Main declarations

* `StackDart`, `IsExtOrInner`, `midSwap`, `extOrInnerEquiv`, `stackStep`, `vcompEdgeRev`,
  `midRibbonGraph`, `ReachesExtOrInner`, `MidCircle`, and `PreDiagram.vcomp`: concrete vertical
  stacking of planar pre-diagrams with middle-seam edge contraction and pure-middle closed loops.

## Source correspondence

* `arXiv:2401.06095v1`, Section 2.4 (`sec:background`, `fig:diagram-multiplication`): vertical
  stacking on $\mathcal{G}_n$.
-/

public section

namespace Papers.arxiv_2401_06095

open Equiv

/-! ### 1. First-Return Seam Elimination and Two-Valent Vertex Smoothing -/

private theorem prop_iff_of_eq_of_not {α : Type*} (s : Perm α) {p : α → Prop}
    (hs : ∀ a, ¬ p a → s a = a) (a : α) : p (s a) ↔ p a :=
  ⟨fun h ↦ by by_contra hnp; exact hnp (hs a hnp ▸ h),
    fun ha ↦ by by_contra hnp; exact hnp ((s.injective (hs (s a) hnp)).symm ▸ ha)⟩

private theorem prop_perm_iff_of_imp {α : Type*} [Finite α] (ρ : Perm α) (U : α → Prop)
    (h : ∀ z, U z → U (ρ z)) (z : α) : U (ρ z) ↔ U z := by
  classical
  have := Fintype.ofFinite α
  have hsub : (Finset.univ.filter U).map ρ.toEmbedding ⊆ Finset.univ.filter U := fun w hw ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h a (Finset.mem_filter.mp ha).2⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_map])
  refine ⟨fun hrz ↦ ?_, h z⟩
  have hzmem : ρ z ∈ (Finset.univ.filter U).map ρ.toEmbedding := by
    rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrz⟩
  obtain ⟨a, ha, ha_eq⟩ := Finset.mem_map.mp hzmem
  exact ρ.injective ha_eq ▸ (Finset.mem_filter.mp ha).2

private theorem coe_firstReturn_eq_of_pow {α : Type*} [Finite α] (σ : Perm α) (p : α → Prop)
    [DecidablePred p] (x : {a : α // p a}) {r : ℕ} (hr0 : 0 < r) (hrp : p ((σ ^ r) x.1))
    (hmin : ∀ k, 0 < k → k < r → ¬ p ((σ ^ k) x.1)) :
    (σ.firstReturn p x).1 = (σ ^ r) x.1 := by
  rw [Perm.coe_firstReturn_apply, (σ.firstReturnTime_eq_iff p x).mpr ⟨hr0, hrp, hmin⟩]

private theorem firstReturn_mul_of_eq_of_not {α : Type*} [Finite α] (σ s : Perm α)
    (p : α → Prop) [DecidablePred p] (hs : ∀ a, ¬ p a → s a = a) :
    (σ * s).firstReturn p =
      σ.firstReturn p * s.subtypePerm (prop_iff_of_eq_of_not s hs) := by
  refine Perm.ext fun x ↦ Subtype.ext ?_
  let y : {a : α // p a} := s.subtypePerm (prop_iff_of_eq_of_not s hs) x
  let r : ℕ := σ.firstReturnTime p y
  have hpow : ∀ k : ℕ, 1 ≤ k → k ≤ r → ((σ * s) ^ k) x.1 = (σ ^ k) y.1 := by
    intro k hk1 hkr
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    induction m with
    | zero => rfl
    | succ m ih =>
      have hnp := σ.not_prop_pow_apply_of_lt_firstReturnTime p y (by omega) (by omega : m + 1 < r)
      rw [pow_succ', Perm.mul_apply, ih (by omega) (by omega), Perm.mul_apply,
        hs _ hnp, pow_succ' σ (m + 1), Perm.mul_apply]
  rw [Perm.mul_apply, Perm.coe_firstReturn_apply σ p y]
  exact (coe_firstReturn_eq_of_pow (σ * s) p x (σ.firstReturnTime_pos p y)
    (hpow r (σ.one_le_firstReturnTime p y) le_rfl ▸ σ.pow_firstReturnTime_apply_prop p y)
    (fun k hk0 hkr ↦ hpow k hk0 (by omega) ▸
      σ.not_prop_pow_apply_of_lt_firstReturnTime p y hk0 hkr)).trans
    (hpow r (σ.one_le_firstReturnTime p y) le_rfl)

private theorem isPerfectMatching_firstReturn_mul_involution {α : Type*} [Finite α]
    (E S : Perm α) (p : α → Prop) [DecidablePred p]
    (hE : TauCeti.IsPerfectMatching E) (hS_inv : Function.Involutive S)
    (hS_fix : ∀ a, S a = a ↔ p a) :
    TauCeti.IsPerfectMatching ((E * S).firstReturn p) := by
  classical
  obtain ⟨hE_inv, hE_ne⟩ := TauCeti.isPerfectMatching_iff.mp hE
  let σ : Perm α := E * S
  have hpq : ∀ a, p a ↔ p (S a) := fun a ↦ by rw [← hS_fix, ← hS_fix, hS_inv, eq_comm]
  have hsub_refl : S.subtypeEquiv hpq = Equiv.refl _ :=
    Equiv.ext fun x ↦ Subtype.ext ((hS_fix x.1).mpr x.2)
  have hS_symm : S.symm = S := Equiv.ext fun a ↦ S.injective (by simp [hS_inv a])
  have hE_inv_eq : E⁻¹ = E := Perm.ext fun a ↦ E.injective (by simp [hE_inv a])
  have hS_inv_eq : S⁻¹ = S := Perm.ext fun a ↦ S.injective (by simp [hS_inv a])
  have hconj : S.permCongr σ = σ⁻¹ := Perm.ext fun a ↦ by
    change S (E (S (S.symm a))) = (E * S)⁻¹ a
    rw [hS_symm, hS_inv a, mul_inv_rev, hS_inv_eq, hE_inv_eq, Perm.mul_apply]
  have hfr := Perm.permCongr_firstReturn S σ p p hpq
  have hrefl : (Equiv.refl {a // p a}).permCongr (σ.firstReturn p) = σ.firstReturn p := rfl
  rw [hsub_refl, hrefl, hconj, ← Perm.inv_firstReturn] at hfr
  rw [TauCeti.isPerfectMatching_iff]
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have h2 : (σ.firstReturn p) ((σ.firstReturn p) x) =
        (σ.firstReturn p)⁻¹ ((σ.firstReturn p) x) :=
      congrArg (fun τ : Perm {a // p a} ↦ τ ((σ.firstReturn p) x)) hfr
    exact h2.trans (Equiv.symm_apply_apply _ x)
  · let r := σ.firstReturnTime p x
    have hr1 : 1 ≤ r := σ.one_le_firstReturnTime p x
    have hpow_r : (σ ^ r) x.1 = x.1 := Perm.coe_firstReturn_apply σ p x ▸ congrArg Subtype.val hx
    have hrev_pow : ∀ k : ℕ, (σ ^ k) (S ((σ ^ k) x.1)) = x.1 := fun k ↦ by
      induction k with
      | zero => exact (hS_fix x.1).mpr x.2
      | succ k ih =>
        have hstep : σ (S (σ ((σ ^ k) x.1))) = S ((σ ^ k) x.1) := by
          change E (S (S (E (S ((σ ^ k) x.1))))) = S ((σ ^ k) x.1); rw [hS_inv, hE_inv]
        have hsucc : (σ ^ (k + 1)) x.1 = σ ((σ ^ k) x.1) := by rw [pow_succ', Perm.mul_apply]
        have houter : (σ ^ (k + 1)) (S ((σ ^ (k + 1)) x.1)) =
            (σ ^ k) (σ (S ((σ ^ (k + 1)) x.1))) := by rw [pow_succ, Perm.mul_apply]
        rw [houter, hsucc, hstep, ih]
    have hS_pow : ∀ k ≤ r, S ((σ ^ k) x.1) = (σ ^ (r - k)) x.1 := fun k hkr ↦
      (σ ^ k).injective <| calc
        (σ ^ k) (S ((σ ^ k) x.1)) = x.1 := hrev_pow k
        _ = (σ ^ r) x.1 := hpow_r.symm
        _ = (σ ^ (k + (r - k))) x.1 := by rw [Nat.add_sub_of_le hkr]
        _ = (σ ^ k) ((σ ^ (r - k)) x.1) := by rw [pow_add, Perm.mul_apply]
    rcases Nat.even_or_odd' r with ⟨m, hr | hr⟩
    · have hSm : S ((σ ^ m) x.1) = (σ ^ m) x.1 := by
        have hs := hS_pow m (by omega); rwa [show r - m = m by omega] at hs
      exact σ.not_prop_pow_apply_of_lt_firstReturnTime p x (by omega) (by omega)
        ((hS_fix _).mp hSm)
    · have hSm : S ((σ ^ (m + 1)) x.1) = (σ ^ m) x.1 := by
        have hs := hS_pow (m + 1) (by omega); rwa [show r - (m + 1) = m by omega] at hs
      have h1 : S (S ((σ ^ (m + 1)) x.1)) = S ((σ ^ m) x.1) := congrArg S hSm
      rw [hS_inv, pow_succ', Perm.mul_apply] at h1
      exact hE_ne _ h1

private def uncontractedSeamGraph (X : Type) [Fintype X] [DecidableEq X]
    (R_P S₁ E : Perm X) (hE : TauCeti.IsPerfectMatching E) : PaperLib.RibbonGraph.{0} where
  D := X
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := S₁ * R_P
  edgeRev := E
  isPerfectMatching_edgeRev := hE

private def contractedSeamGraph (X : Type) [Fintype X] [DecidableEq X]
    (R_P S₁ E : Perm X) (P₁ : X → Prop) [DecidablePred P₁]
    (hRP : ∀ z, ¬ P₁ z → R_P z = z)
    (hE : TauCeti.IsPerfectMatching E) (hS₁_inv : Function.Involutive S₁)
    (hS₁_fix : ∀ z, S₁ z = z ↔ P₁ z) : PaperLib.RibbonGraph.{0} where
  D := {x : X // P₁ x}
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := R_P.subtypePerm (prop_iff_of_eq_of_not R_P hRP)
  edgeRev := (E * S₁).firstReturn P₁
  isPerfectMatching_edgeRev :=
    isPerfectMatching_firstReturn_mul_involution E S₁ P₁ hE hS₁_inv hS₁_fix

private theorem contractSeam_componentOf_iff (X : Type) [Fintype X] [DecidableEq X]
    (R_P S₁ E : Perm X) (P₁ : X → Prop) [DecidablePred P₁]
    (hRP : ∀ z, ¬ P₁ z → R_P z = z)
    (hE : TauCeti.IsPerfectMatching E) (hS₁_inv : Function.Involutive S₁)
    (hS₁_fix : ∀ z, S₁ z = z ↔ P₁ z) :
    let G := uncontractedSeamGraph X R_P S₁ E hE
    let G₁ := contractedSeamGraph X R_P S₁ E P₁ hRP hE hS₁_inv hS₁_fix
    (∀ x y : {z : X // P₁ z}, G.componentOf x.1 = G.componentOf y.1 ↔
      G₁.componentOf x = G₁.componentOf y) ∧
    (∀ z : X, (∃ x : {u : X // P₁ u}, G.componentOf z = G.componentOf x.1) ↔
      ∃ n : ℕ, P₁ (((E * S₁) ^ n) z)) := by
  classical
  intro G G₁
  obtain ⟨hE_inv, _⟩ := TauCeti.isPerfectMatching_iff.mp hE
  let σ : Perm X := E * S₁
  let U : X → Prop := fun z ↦ ∃ n : ℕ, P₁ ((σ ^ n) z)
  let hitTime : ∀ z, U z → ℕ := fun z hz ↦ Nat.find hz
  have hspec : ∀ z (hz : U z), P₁ ((σ ^ hitTime z hz) z) := fun _ hz ↦ Nat.find_spec hz
  have hmin : ∀ z (hz : U z) k, k < hitTime z hz → ¬ P₁ ((σ ^ k) z) :=
    fun _ hz _ hk ↦ Nat.find_min hz hk
  let proj : ∀ z, U z → G₁.D := fun z hz ↦ ⟨(σ ^ hitTime z hz) z, hspec z hz⟩
  let f : X → Option G₁.ConnectedComponent :=
    fun z ↦ if hz : U z then some (G₁.componentOf (proj z hz)) else none
  have hproj_P₁ : ∀ (z : X) (hp : P₁ z), proj z ⟨0, hp⟩ = ⟨z, hp⟩ := fun z hp ↦
    Subtype.ext (by
      have h0 : hitTime z ⟨0, hp⟩ = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' ⟨0, hp⟩ hp)
      change (σ ^ hitTime z ⟨0, hp⟩) z = z; rw [h0]; rfl)
  have hf_of_imp : ∀ (ρ : Perm X) (hU : ∀ z, U z → U (ρ z)),
      (∀ z (hz : U z), G₁.componentOf (proj (ρ z) (hU z hz)) = G₁.componentOf (proj z hz)) →
      ∀ z, f (ρ z) = f z := fun ρ hU hval z ↦ by
    dsimp only [f]
    split_ifs with h1 h2 h2
    · exact congrArg some (hval z h2)
    · exact absurd ((prop_perm_iff_of_imp ρ U hU z).mp h1) h2
    · exact absurd (hU z h2) h1
    · rfl
  have hRP_iff := prop_iff_of_eq_of_not R_P hRP
  have hU_RP : ∀ z, U z → U (R_P z) := fun z hz ↦
    if hp : P₁ z then ⟨0, (hRP_iff z).mpr hp⟩ else by rwa [hRP z hp]
  have hf_RP := hf_of_imp R_P hU_RP fun z hz ↦ by
    by_cases hp : P₁ z
    · rw [hproj_P₁ z hp, hproj_P₁ (R_P z) ((hRP_iff z).mpr hp)]; exact G₁.componentOf_rot ⟨z, hp⟩
    · congr 1; exact Subtype.ext (by simp [proj, hitTime, hRP z hp])
  have hU_σ : ∀ z, U z → U (σ z) := fun z hz ↦ by
    by_cases hp : P₁ z
    · have h1 := σ.one_le_firstReturnTime P₁ ⟨z, hp⟩
      have h2 := σ.pow_firstReturnTime_apply_prop P₁ ⟨z, hp⟩
      exact ⟨σ.firstReturnTime P₁ ⟨z, hp⟩ - 1,
        by rwa [← Nat.sub_add_cancel h1, pow_succ, Perm.mul_apply] at h2⟩
    · obtain ⟨n, hn⟩ := hz
      have hn0 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hp (by simpa [h0] using hn)
      exact ⟨n - 1, by rwa [← Nat.sub_add_cancel hn0, pow_succ, Perm.mul_apply] at hn⟩
  have hf_σ := hf_of_imp σ hU_σ fun z hz ↦ by
    let hz' := hU_σ z hz
    by_cases hp : P₁ z
    · have hrt : hitTime (σ z) hz' + 1 = σ.firstReturnTime P₁ ⟨z, hp⟩ := by
        rw [eq_comm, Perm.firstReturnTime_eq_iff]
        refine ⟨by omega, by rw [pow_succ, Perm.mul_apply]; exact hspec (σ z) hz',
          fun k hk0 hkl ↦ ?_⟩
        have hm := hmin (σ z) hz' (k - 1) (by omega)
        rwa [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hk0] at hm
      have hp_eq : proj (σ z) hz' = G₁.edgeRev ⟨z, hp⟩ := Subtype.ext <| by
        change (σ ^ hitTime (σ z) hz') (σ z) = (σ.firstReturn P₁ ⟨z, hp⟩).1
        rw [Perm.coe_firstReturn_apply, ← hrt, pow_succ]
        rfl
      rw [hproj_P₁ z hp, hp_eq]; exact G₁.componentOf_edgeRev ⟨z, hp⟩
    · have hht : hitTime z hz = hitTime (σ z) hz' + 1 := le_antisymm
        (Nat.find_min' hz (by rw [pow_succ, Perm.mul_apply]; exact hspec (σ z) hz'))
        (by
          have hpos : 1 ≤ hitTime z hz :=
            Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hp (by have hs := hspec z hz; simpa [h0] using hs)
          have hle : Nat.find hz' ≤ hitTime z hz - 1 := Nat.find_min' hz' (by
            have hs := hspec z hz
            rwa [← Nat.sub_add_cancel hpos, pow_succ, Perm.mul_apply] at hs)
          change hitTime (σ z) hz' ≤ hitTime z hz - 1 at hle
          omega)
      congr 1; exact Subtype.ext (by
        change (σ ^ hitTime (σ z) hz') (σ z) = (σ ^ hitTime z hz) z
        have he : (σ ^ (hitTime (σ z) hz' + 1)) z = (σ ^ hitTime (σ z) hz') (σ z) := by
          rw [pow_succ, Perm.mul_apply]
        rw [hht, he])
  have hS₁_pow : ∀ (r : ℕ) (z : X), P₁ ((σ ^ r) z) →
      ∀ j ≤ r, (σ ^ j) ((σ ^ r) z) = S₁ ((σ ^ (r - j)) z) := fun r z hpr j hjr ↦ by
    have h1 : ∀ k : ℕ, (σ ^ k) (S₁ ((σ ^ k) z)) = S₁ z := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hstep : σ (S₁ (σ ((σ ^ k) z))) = S₁ ((σ ^ k) z) := by
          change E (S₁ (S₁ (E (S₁ ((σ ^ k) z))))) = _; rw [hS₁_inv, hE_inv]
        have hsucc : (σ ^ (k + 1)) z = σ ((σ ^ k) z) := by rw [pow_succ', Perm.mul_apply]
        have houter : (σ ^ (k + 1)) (S₁ ((σ ^ (k + 1)) z)) =
            (σ ^ k) (σ (S₁ ((σ ^ (k + 1)) z))) := by rw [pow_succ, Perm.mul_apply]
        rw [houter, hsucc, hstep, ih]
    have h2 : (σ ^ r) ((σ ^ r) z) = S₁ z := by simpa [(hS₁_fix _).mpr hpr] using h1 r
    exact (σ ^ (r - j)).injective <| by
      rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hjr, h2, h1 (r - j)]
  have hmr_lt : ∀ (z : X) (hz : U z), ¬ P₁ z →
      hitTime z hz < σ.firstReturnTime P₁ (proj z hz) := fun z hz _ ↦ by
    by_contra hle; push Not at hle
    let r := hitTime z hz
    have hpr : P₁ ((σ ^ r) z) := hspec z hz
    let m := σ.firstReturnTime P₁ (proj z hz)
    have hm1 : 1 ≤ m := σ.one_le_firstReturnTime P₁ (proj z hz)
    have hpm := σ.pow_firstReturnTime_apply_prop P₁ (proj z hz)
    rw [hS₁_pow r z hpr m hle] at hpm
    have hp' : P₁ ((σ ^ (r - m)) z) :=
      (hS₁_fix _).mp ((hS₁_inv _).symm.trans ((hS₁_fix _).mpr hpm)).symm
    exact hmin z hz (r - m) (by omega) hp'
  have hU_S₁ : ∀ z, U z → U (S₁ z) := fun z hz ↦ by
    by_cases hp : P₁ z
    · rwa [(hS₁_fix z).mpr hp]
    · have hmr := hmr_lt z hz hp
      have hSr : (σ ^ hitTime z hz) (proj z hz).1 = S₁ z := by
        simpa using hS₁_pow (hitTime z hz) z (hspec z hz) _ le_rfl
      have hpm := σ.pow_firstReturnTime_apply_prop P₁ (proj z hz)
      exact ⟨σ.firstReturnTime P₁ (proj z hz) - hitTime z hz,
        by rwa [← Nat.sub_add_cancel (le_of_lt hmr), pow_add, Perm.mul_apply, hSr] at hpm⟩
  have hf_S₁ := hf_of_imp S₁ hU_S₁ fun z hz ↦ by
    let hz' := hU_S₁ z hz
    by_cases hp : P₁ z
    · congr 1; exact Subtype.ext (by simp [proj, hitTime, (hS₁_fix z).mpr hp])
    · let w : G₁.D := proj z hz
      have hmr : hitTime z hz < σ.firstReturnTime P₁ w := hmr_lt z hz hp
      have hSr : (σ ^ hitTime z hz) w.1 = S₁ z := by
        simpa using hS₁_pow (hitTime z hz) z (hspec z hz) (hitTime z hz) le_rfl
      have hht : hitTime (S₁ z) hz' = σ.firstReturnTime P₁ w - hitTime z hz := by
        refine le_antisymm (Nat.find_min' hz' (by
          have hpm := σ.pow_firstReturnTime_apply_prop P₁ w
          rwa [← Nat.sub_add_cancel (le_of_lt hmr), pow_add, Perm.mul_apply, hSr] at hpm)) ?_
        by_contra hlt; push Not at hlt
        have hlt_m : hitTime (S₁ z) hz' + hitTime z hz < σ.firstReturnTime P₁ w := by omega
        exact σ.not_prop_pow_apply_of_lt_firstReturnTime P₁ w
          (Nat.add_pos_left (Nat.pos_of_ne_zero fun h0 ↦ hp (by
            have hsp : P₁ (S₁ z) := by simpa [h0] using hspec (S₁ z) hz'
            exact (hS₁_fix z).mp ((hS₁_inv z).symm.trans ((hS₁_fix (S₁ z)).mpr hsp)).symm)) _)
          hlt_m (by rw [pow_add, Perm.mul_apply, hSr]; exact hspec (S₁ z) hz')
      have hp_eq : proj (S₁ z) hz' = G₁.edgeRev w := Subtype.ext <| by
        change (σ ^ hitTime (S₁ z) hz') (S₁ z) = (σ.firstReturn P₁ w).1
        rw [hht, Perm.coe_firstReturn_apply, ← hSr, ← Perm.mul_apply, ← pow_add,
          Nat.sub_add_cancel (le_of_lt hmr)]
      rw [hp_eq]; exact G₁.componentOf_edgeRev w
  have hf_comp : ∀ z₁ z₂ : X, G.componentOf z₁ = G.componentOf z₂ → f z₁ = f z₂ := by
    intro z₁ z₂ hcomp
    obtain ⟨g, rfl⟩ := G.componentOf_eq_componentOf_iff.mp hcomp
    have hτ : ∀ τ ∈ Subgroup.closure ({G.rot, G.edgeRev} : Set (Perm X)),
        ∀ z : X, f (τ z) = f z := fun τ hτ ↦ by
      refine Subgroup.closure_induction (p := fun τ _ ↦ ∀ z : X, f (τ z) = f z)
        (fun ρ hρ z ↦ ?_) (fun _ ↦ rfl)
        (fun _ _ _ _ ih₁ ih₂ z ↦ (ih₁ _).trans (ih₂ z))
        (fun ρ _ ih z ↦ by simpa using (ih (ρ⁻¹ z)).symm) hτ
      rcases hρ with hρ | hρ
      · rw [hρ]; change f (S₁ (R_P z)) = f z; rw [hf_S₁, hf_RP]
      · have hE_eq : E z = σ (S₁ z) := by change E z = E (S₁ (S₁ z)); rw [hS₁_inv]
        have hρ' : ρ = E := hρ
        rw [hρ']; change f (E z) = f z; rw [hE_eq, hf_σ, hf_S₁]
    exact hτ g.1 (G.monodromyGroup_def ▸ g.2) z₂
  have hwalk_σ : ∀ (z : X) (k : ℕ), (∀ j, 0 < j → j < k → ¬ P₁ ((σ ^ j) z)) →
      G.componentOf ((σ ^ k) z) = G.componentOf z := by
    intro z k hmid
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      have hstep : G.componentOf (σ ((σ ^ k) z)) = G.componentOf ((σ ^ k) z) := by
        by_cases hp : P₁ ((σ ^ k) z)
        · change G.componentOf (E (S₁ ((σ ^ k) z))) = _
          rw [(hS₁_fix _).mpr hp]; exact G.componentOf_edgeRev _
        · have hrot_k : G.rot ((σ ^ k) z) = S₁ ((σ ^ k) z) := by
            change S₁ (R_P ((σ ^ k) z)) = _; rw [hRP _ hp]
          change G.componentOf (E (S₁ ((σ ^ k) z))) = _
          rw [← hrot_k]; exact (G.componentOf_edgeRev _).trans (G.componentOf_rot _)
      exact hstep.trans (ih fun j hj0 hjk ↦ hmid j hj0 (by omega))
  have hf_P₁ : ∀ x : G₁.D, f x.1 = some (G₁.componentOf x) := fun x ↦ by
    dsimp only [f]
    split_ifs with hu
    · exact congrArg (some ∘ G₁.componentOf) (hproj_P₁ x.1 x.2)
    · exact (hu ⟨0, x.2⟩).elim
  refine ⟨fun x y ↦ ⟨fun hxy ↦ Option.some.inj
      ((hf_P₁ x).symm.trans ((hf_comp x.1 y.1 hxy).trans (hf_P₁ y))), fun hxy ↦ ?_⟩,
    fun z ↦ ⟨fun ⟨x, hx⟩ ↦ ?_, fun hz ↦
      ⟨proj z hz, (hwalk_σ z (hitTime z hz) fun j _ hjr ↦ hmin z hz j hjr).symm⟩⟩⟩
  · obtain ⟨g, rfl⟩ := G₁.componentOf_eq_componentOf_iff.mp hxy
    have hτ : ∀ τ ∈ Subgroup.closure ({G₁.rot, G₁.edgeRev} : Set (Perm G₁.D)),
        ∀ w : G₁.D, G.componentOf (τ w).1 = G.componentOf w.1 := fun τ hτ ↦ by
      refine Subgroup.closure_induction
        (p := fun τ _ ↦ ∀ w : G₁.D, G.componentOf (τ w).1 = G.componentOf w.1)
        (fun ρ hρ w ↦ ?_) (fun _ ↦ rfl)
        (fun _ _ _ _ ih₁ ih₂ w ↦ (ih₁ _).trans (ih₂ w))
        (fun ρ _ ih w ↦ by simpa using (ih (ρ⁻¹ w)).symm) hτ
      rcases hρ with rfl | rfl
      · have hrot_w : G.rot w.1 = R_P w.1 := (hS₁_fix _).mpr ((hRP_iff w.1).mpr w.2)
        change G.componentOf (R_P w.1) = G.componentOf w.1
        rw [← hrot_w]; exact G.componentOf_rot w.1
      · change G.componentOf ((σ.firstReturn P₁ w).1) = G.componentOf w.1
        rw [Perm.coe_firstReturn_apply σ P₁ w]
        exact hwalk_σ w.1 (σ.firstReturnTime P₁ w)
          fun j hj0 hjr ↦ σ.not_prop_pow_apply_of_lt_firstReturnTime P₁ w hj0 hjr
    exact hτ g.1 (G₁.monodromyGroup_def ▸ g.2) y
  · have hfz := (hf_comp z x.1 hx).trans (hf_P₁ x)
    by_contra hnu; dsimp only [f] at hfz; split_ifs at hfz with hu; exact hnu hu

private theorem iso_componentOf_iff {N₁ N₂ : PaperLib.RibbonGraph.{0}} (f : N₁.Iso N₂)
    (a b : N₁.D) :
    N₁.componentOf a = N₁.componentOf b ↔
      N₂.componentOf (f.dart a) = N₂.componentOf (f.dart b) := by
  rw [N₁.componentOf_eq_componentOf_iff, N₂.componentOf_eq_componentOf_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨f.monodromyGroupEquiv g, ?_⟩,
    fun ⟨g, hg⟩ ↦ ⟨f.monodromyGroupEquiv.symm g, f.dart.injective ?_⟩⟩
  · have hc := congrArg (fun σ : Perm N₂.D ↦ σ (f.dart b)) (f.coe_monodromyGroupEquiv_apply g)
    exact hc.trans (by simp [Equiv.permCongr_apply, hg])
  · have hc := congrArg (fun σ : Perm N₂.D ↦ σ (f.dart b))
      (f.coe_monodromyGroupEquiv_apply (f.monodromyGroupEquiv.symm g))
    rw [MulEquiv.apply_symm_apply] at hc
    simpa [Equiv.permCongr_apply] using hc.symm.trans hg

private noncomputable def isoConnectedComponentEquiv {N₁ N₂ : PaperLib.RibbonGraph.{0}}
    (f : N₁.Iso N₂) : N₁.ConnectedComponent ≃ N₂.ConnectedComponent :=
  Equiv.ofBijective
    (Quotient.map f.dart fun x y h ↦
      Quotient.exact ((iso_componentOf_iff f x y).mp (Quotient.sound h)))
    ⟨Quotient.ind₂ fun x y h ↦
      (iso_componentOf_iff f x y).mpr (Quotient.sound (Quotient.exact h)),
      Quotient.ind fun y ↦ ⟨N₁.componentOf (f.dart.symm y),
        by change N₂.componentOf (f.dart (f.dart.symm y)) = N₂.componentOf y; simp⟩⟩

private theorem restrict_componentOf_iff {M : PaperLib.RibbonGraph.{0}} (Q : M.D → Prop)
    [DecidablePred Q] (hrot : ∀ d, Q (M.rot d) ↔ Q d) (hedge : ∀ d, Q (M.edgeRev d) ↔ Q d)
    {x y : (M.restrict Q hrot hedge).D} :
    (M.restrict Q hrot hedge).componentOf x = (M.restrict Q hrot hedge).componentOf y ↔
      M.componentOf x.1 = M.componentOf y.1 := by
  let R := M.restrict Q hrot hedge
  have hinv : ∀ {τ : Perm M.D}, τ ∈ Subgroup.closure ({M.rot, M.edgeRev} : Set (Perm M.D)) →
      ∀ d, Q (τ d) ↔ Q d := fun {τ} hτ d ↦ by
    refine Subgroup.closure_induction (p := fun τ _ ↦ ∀ d, Q (τ d) ↔ Q d)
      (fun ρ hρ z ↦ ?_) (fun _ ↦ Iff.rfl)
      (fun _ _ _ _ i₁ i₂ z ↦ (i₁ _).trans (i₂ z))
      (fun ρ _ i z ↦ by simpa using (i (ρ⁻¹ z)).symm) hτ d
    rcases hρ with rfl | rfl; exacts [hrot z, hedge z]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨g, hg⟩ := R.componentOf_eq_componentOf_iff.mp h
    rw [← hg]
    have hτ : ∀ τ ∈ Subgroup.closure ({R.rot, R.edgeRev} : Set (Perm R.D)),
        ∀ z : R.D, M.componentOf (τ z).1 = M.componentOf z.1 := fun τ hτ ↦ by
      refine Subgroup.closure_induction
        (p := fun τ _ ↦ ∀ z : R.D, M.componentOf (τ z).1 = M.componentOf z.1)
        (fun ρ hρ z ↦ ?_) (fun _ ↦ rfl)
        (fun _ _ _ _ i₁ i₂ z ↦ (i₁ _).trans (i₂ z))
        (fun ρ _ i z ↦ by simpa using (i (ρ⁻¹ z)).symm) hτ
      rcases hρ with rfl | rfl; exacts [M.componentOf_rot z.1, M.componentOf_edgeRev z.1]
    exact hτ g.1 (R.monodromyGroup_def ▸ g.2) y
  · obtain ⟨g, hg⟩ := M.componentOf_eq_componentOf_iff.mp h
    have hstep : ∀ τ ∈ Subgroup.closure ({M.rot, M.edgeRev} : Set (Perm M.D)),
        ∀ z : R.D, ∃ hz : Q (τ z.1), R.componentOf ⟨τ z.1, hz⟩ = R.componentOf z := fun τ hτ ↦
      Subgroup.closure_induction
        (fun ρ hρ z ↦ by
          rcases hρ with rfl | rfl
          · exact ⟨(hrot z.1).mpr z.2, R.componentOf_rot z⟩
          · exact ⟨(hedge z.1).mpr z.2, R.componentOf_edgeRev z⟩)
        (fun z ↦ ⟨z.2, rfl⟩)
        (fun _ _ _ _ i₁ i₂ z ↦
          let ⟨_, h₂⟩ := i₂ z; let ⟨h₁, h₁'⟩ := i₁ _
          ⟨by simpa only [Perm.mul_apply] using h₁, h₁'.trans h₂⟩)
        (fun ρ hρ i z ↦ by
          have hw := (hinv (inv_mem hρ) z.1).mpr z.2
          obtain ⟨hb, hcb⟩ := i ⟨ρ⁻¹ z.1, hw⟩
          exact ⟨hw, ((Subtype.ext (by simp) : (⟨ρ (ρ⁻¹ z.1), hb⟩ : R.D) = z) ▸ hcb).symm⟩) hτ
    obtain ⟨hz, hcz⟩ := hstep g.1 (M.monodromyGroup_def ▸ g.2) y
    exact (Subtype.ext hg : (⟨(g : Perm M.D) y.1, hz⟩ : R.D) = x) ▸ hcz

private theorem orbitCount_firstReturn_of_forall_hits {α : Type*} [Finite α] (τ : Perm α)
    (p : α → Prop) [DecidablePred p] (hhit : ∀ a : α, ∃ k : ℕ, p ((τ ^ k) a)) :
    TauCeti.orbitCount (τ.firstReturn p) = TauCeti.orbitCount τ := by
  let φ : Quotient (Perm.SameCycle.setoid (τ.firstReturn p)) →
      Quotient (Perm.SameCycle.setoid τ) :=
    Quotient.map Subtype.val fun x y h ↦ (τ.sameCycle_firstReturn_iff p).mp h
  have hinj : Function.Injective φ := Quotient.ind₂ fun x y h ↦
    Quotient.sound ((τ.sameCycle_firstReturn_iff p).mpr (Quotient.exact h))
  have hsurj : Function.Surjective φ := Quotient.ind fun a ↦ by
    obtain ⟨k, hk⟩ := hhit a
    refine ⟨⟦⟨(τ ^ k) a, hk⟩⟧, Quotient.sound ⟨-(k : ℤ), ?_⟩⟩
    change (τ ^ (-(k : ℤ))) ((τ ^ k) a) = a
    rw [← zpow_natCast τ k, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
  rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def]
  exact Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)

private theorem orbitCount_split_of_prop {α : Type*} [Finite α] (σ : Perm α) (P : α → Prop)
    (hP : ∀ x, P (σ x) ↔ P x) :
    TauCeti.orbitCount σ = TauCeti.orbitCount (σ.subtypePerm hP) +
      TauCeti.orbitCount (σ.subtypePerm (p := fun x ↦ ¬ P x) (fun x ↦ (hP x).not)) := by
  classical
  let σ₁ := σ.subtypePerm hP
  let σ₂ := σ.subtypePerm (p := fun x ↦ ¬ P x) (fun x ↦ (hP x).not)
  have hfr₁ : σ₁ = σ.firstReturn P := Perm.ext fun x ↦ Subtype.ext <|
    congrArg Subtype.val (σ.firstReturn_apply_of_apply P ((hP x.1).mpr x.2)).symm
  have hfr₂ : σ₂ = σ.firstReturn (fun x ↦ ¬ P x) := Perm.ext fun x ↦ Subtype.ext <|
    congrArg Subtype.val (σ.firstReturn_apply_of_apply (fun x ↦ ¬ P x) ((hP x.1).not.mpr x.2)).symm
  have hsc₁ (x y : {a // P a}) : σ₁.SameCycle x y ↔ σ.SameCycle x.1 y.1 := by
    rw [hfr₁, Perm.sameCycle_firstReturn_iff]
  have hsc₂ (x y : {a // ¬ P a}) : σ₂.SameCycle x y ↔ σ.SameCycle x.1 y.1 := by
    rw [hfr₂, Perm.sameCycle_firstReturn_iff]
  have hinvP : ∀ x y, σ.SameCycle x y → (P x ↔ P y) := fun x y hxy ↦
    decide_eq_decide.mp <| hxy.apply_eq_of_apply_eq (f := fun z ↦ decide (P z))
      fun z ↦ decide_eq_decide.mpr (hP z)
  let φ : Quotient (Perm.SameCycle.setoid σ₁) ⊕ Quotient (Perm.SameCycle.setoid σ₂) →
      Quotient (Perm.SameCycle.setoid σ) :=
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
  have hbij : Function.Bijective φ := ⟨hinj, Quotient.ind fun a ↦
    if ha : P a then ⟨Sum.inl ⟦⟨a, ha⟩⟧, rfl⟩ else ⟨Sum.inr ⟦⟨a, ha⟩⟧, rfl⟩⟩
  have hcard := Nat.card_congr (Equiv.ofBijective φ hbij)
  rw [Nat.card_sum, ← TauCeti.orbitCount_def, ← TauCeti.orbitCount_def,
    ← TauCeti.orbitCount_def] at hcard
  exact hcard.symm

private theorem isComponentPlanar_contractedSeamGraph (X : Type) [Fintype X] [DecidableEq X]
    (R_P S₁ E : Perm X) (P₁ : X → Prop) [DecidablePred P₁]
    (hRP : ∀ z, ¬ P₁ z → R_P z = z)
    (hE : TauCeti.IsPerfectMatching E) (hS₁_inv : Function.Involutive S₁)
    (hS₁_fix : ∀ z, S₁ z = z ↔ P₁ z)
    (hG : IsComponentPlanar
      { D := X, fintypeD := inferInstance, decidableEqD := inferInstance,
        rot := S₁ * R_P, edgeRev := E, isPerfectMatching_edgeRev := hE })
    (hreach : ∀ z : X, ∃ n : ℕ, P₁ (((E * S₁) ^ n) z)) :
    IsComponentPlanar (contractedSeamGraph X R_P S₁ E P₁ hRP hE hS₁_inv hS₁_fix) := by
  let G : PaperLib.RibbonGraph.{0} :=
    { D := X, fintypeD := inferInstance, decidableEqD := inferInstance,
      rot := S₁ * R_P, edgeRev := E, isPerfectMatching_edgeRev := hE }
  let G₁ := contractedSeamGraph X R_P S₁ E P₁ hRP hE hS₁_inv hS₁_fix
  have hRP_iff := prop_iff_of_eq_of_not R_P hRP
  have hS₁_iff : ∀ z, P₁ (S₁ z) ↔ P₁ z := fun z ↦ by
    rw [← hS₁_fix, ← hS₁_fix, hS₁_inv, eq_comm]
  have hrot_iff : ∀ z, P₁ (G.rot z) ↔ P₁ z := fun z ↦ (hS₁_iff (R_P z)).trans (hRP_iff z)
  have hrot_pos : G.rot.subtypePerm hrot_iff = G₁.rot := Perm.ext fun x ↦ Subtype.ext <|
    (hS₁_fix (R_P x.1)).mpr ((hRP_iff x.1).mpr x.2)
  let σ_neg := G.rot.subtypePerm (p := fun z ↦ ¬ P₁ z) (fun z ↦ (hrot_iff z).not)
  have hpm_neg : TauCeti.IsPerfectMatching σ_neg := by
    rw [TauCeti.isPerfectMatching_iff]
    refine ⟨fun x ↦ Subtype.ext ?_, fun x hx ↦ x.2 ?_⟩
    · have hx' : ¬ P₁ (G.rot x.1) := (hrot_iff x.1).not.mpr x.2
      change S₁ (R_P (S₁ (R_P x.1))) = x.1
      have h1 : S₁ (R_P x.1) = G.rot x.1 := rfl
      rw [h1, hRP _ hx', ← h1, hRP x.1 x.2, hS₁_inv]
    · have h1 : S₁ (R_P x.1) = x.1 := congrArg Subtype.val hx
      rw [hRP x.1 x.2] at h1
      exact (hS₁_fix x.1).mp h1
  let N_neg : PaperLib.RibbonGraph.{0} :=
    { D := {x : X // ¬ P₁ x}, fintypeD := inferInstance, decidableEqD := inferInstance,
      rot := 1, edgeRev := σ_neg, isPerfectMatching_edgeRev := hpm_neg }
  have h2neg : 2 * TauCeti.orbitCount σ_neg = Fintype.card {x : X // ¬ P₁ x} := by
    rw [← N_neg.edgeCount_eq_orbitCount]; exact N_neg.two_mul_edgeCount
  have hV : G.vertexCount = G₁.vertexCount + TauCeti.orbitCount σ_neg := by
    rw [G.vertexCount_eq_orbitCount, G₁.vertexCount_eq_orbitCount,
      orbitCount_split_of_prop G.rot P₁ hrot_iff, hrot_pos]
    rfl
  have hcard_split : Fintype.card X = Fintype.card G₁.D +
      Fintype.card {x : X // ¬ P₁ x} := by
    change Fintype.card X = Fintype.card {x : X // P₁ x} + Fintype.card {x : X // ¬ P₁ x}
    rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl P₁).symm
  have hE_cnt : 2 * G.edgeCount = 2 * G₁.edgeCount + 2 * TauCeti.orbitCount σ_neg := by
    rw [G.two_mul_edgeCount, G₁.two_mul_edgeCount, h2neg, hcard_split]
  let τ : Perm X := (E * S₁) * R_P
  have hhit_τ : ∀ a : X, ∃ k : ℕ, P₁ ((τ ^ k) a) := fun a ↦ by
    by_contra hno; push Not at hno
    have hpow : ∀ k : ℕ, (τ ^ k) a = ((E * S₁) ^ k) a := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        have h1 : (τ ^ (k + 1)) a = τ ((τ ^ k) a) := by rw [pow_succ', Perm.mul_apply]
        have h2 : τ ((τ ^ k) a) = (E * S₁) ((τ ^ k) a) := by
          change (E * S₁) (R_P ((τ ^ k) a)) = _; rw [hRP _ (hno k)]
        rw [h1, h2, ih, ← Perm.mul_apply, ← pow_succ']
    obtain ⟨n, hn⟩ := hreach a
    exact hno n (hpow n ▸ hn)
  have hF : G.faceCount = G₁.faceCount := by
    rw [G.faceCount_eq_orbitCount_mul, G₁.faceCount_eq_orbitCount_mul]
    change TauCeti.orbitCount (E * (S₁ * R_P)) = TauCeti.orbitCount (G₁.edgeRev * G₁.rot)
    rw [← mul_assoc, ← orbitCount_firstReturn_of_forall_hits τ P₁ hhit_τ,
      firstReturn_mul_of_eq_of_not (E * S₁) R_P P₁ hRP]
    rfl
  obtain ⟨hcomp_iff, hcomp_reach⟩ :=
    contractSeam_componentOf_iff X R_P S₁ E P₁ hRP hE hS₁_inv hS₁_fix
  let ψ : G₁.ConnectedComponent → G.ConnectedComponent :=
    Quotient.map Subtype.val fun x y h ↦
      Quotient.exact ((hcomp_iff x y).mpr (Quotient.sound h))
  have hbij_ψ : Function.Bijective ψ :=
    ⟨Quotient.ind₂ fun x y h ↦ (hcomp_iff x y).mp (Quotient.sound (Quotient.exact h)),
      Quotient.ind fun z ↦
        let ⟨x, hx⟩ := (hcomp_reach z).mpr (hreach z)
        ⟨G₁.componentOf x, hx.symm⟩⟩
  have hC : G₁.componentCount = G.componentCount := by
    rw [G₁.componentCount_def, G.componentCount_def]
    exact Fintype.card_congr (Equiv.ofBijective ψ hbij_ψ)
  change IsComponentPlanar G at hG
  rw [isComponentPlanar_iff] at hG ⊢
  rw [G.eulerChar_def] at hG
  rw [G₁.eulerChar_def, hC]
  omega

/-! ### 2. Vertical Stacking of Pre-Diagrams (`PreDiagram.vcomp`) -/

/-- Combined dart carrier when stacking pre-diagram `A` (top) onto `B` (bottom). -/
abbrev StackDart (n : ℕ) (A B : PreDiagram n) : Type :=
  (Fin (2 * n) ⊕ A.D) ⊕ (Fin (2 * n) ⊕ B.D)

/-- Predicate selecting darts on the exterior boundary (`topPt` of `A` and `bottomPt` of `B`) or
at active interior vertices (`A.D` and `B.D`), excluding the `2 * n` middle-seam darts. -/
@[expose] def IsExtOrInner {n : ℕ} {A B : PreDiagram n} : StackDart n A B → Prop
  | Sum.inl (Sum.inl k) => n ≤ k.val
  | Sum.inl (Sum.inr _) => True
  | Sum.inr (Sum.inl k) => k.val < n
  | Sum.inr (Sum.inr _) => True

/-- Computable decidability of `IsExtOrInner`. -/
instance instDecidablePredIsExtOrInner {n : ℕ} {A B : PreDiagram n} :
    DecidablePred (@IsExtOrInner n A B)
  | Sum.inl (Sum.inl k) => inferInstanceAs (Decidable (n ≤ k.val))
  | Sum.inl (Sum.inr _) => isTrue trivial
  | Sum.inr (Sum.inl k) => inferInstanceAs (Decidable (k.val < n))
  | Sum.inr (Sum.inr _) => isTrue trivial

@[simp] theorem isExtOrInner_inl_inl_iff {n : ℕ} {A B : PreDiagram n} (k : Fin (2 * n)) :
    IsExtOrInner (A := A) (B := B) (Sum.inl (Sum.inl k)) ↔ n ≤ k.val := Iff.rfl
@[simp] theorem isExtOrInner_inl_inr {n : ℕ} {A B : PreDiagram n} (d : A.D) :
    IsExtOrInner (A := A) (B := B) (Sum.inl (Sum.inr d)) := trivial
@[simp] theorem isExtOrInner_inr_inl_iff {n : ℕ} {A B : PreDiagram n} (k : Fin (2 * n)) :
    IsExtOrInner (A := A) (B := B) (Sum.inr (Sum.inl k)) ↔ k.val < n := Iff.rfl
@[simp] theorem isExtOrInner_inr_inr {n : ℕ} {A B : PreDiagram n} (d : B.D) :
    IsExtOrInner (A := A) (B := B) (Sum.inr (Sum.inr d)) := trivial

private def midSwapFun {n : ℕ} {A B : PreDiagram n} : StackDart n A B → StackDart n A B
  | Sum.inl (Sum.inl k) =>
    if k.val < n then Sum.inr (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩) else Sum.inl (Sum.inl k)
  | Sum.inl (Sum.inr d) => Sum.inl (Sum.inr d)
  | Sum.inr (Sum.inl k) =>
    if n ≤ k.val then Sum.inl (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩) else Sum.inr (Sum.inl k)
  | Sum.inr (Sum.inr d) => Sum.inr (Sum.inr d)

private theorem midSwapFun_involutive {n : ℕ} {A B : PreDiagram n} :
    Function.Involutive (@midSwapFun n A B) := fun x ↦ by
  rcases x with (k | d) | (k | d)
  · by_cases hk : k.val < n
    · have hk' : n ≤ (2 * n - 1 - k.val) := by omega
      simp [midSwapFun, hk, hk', Fin.ext_iff]; omega
    · simp [midSwapFun, hk]
  · rfl
  · by_cases hk : n ≤ k.val
    · have hk' : (2 * n - 1 - k.val) < n := by omega
      simp [midSwapFun, hk, hk', Fin.ext_iff]; omega
    · simp [midSwapFun, hk]
  · rfl

/-- Involution on `StackDart n A B` pairing `bottomPt n i` of `A` with `topPt n i` of `B` across
the middle seam and fixing all `IsExtOrInner` darts. -/
def midSwap {n : ℕ} {A B : PreDiagram n} : Perm (StackDart n A B) :=
  midSwapFun_involutive.toPerm

theorem midSwap_involutive {n : ℕ} {A B : PreDiagram n} :
    Function.Involutive (@midSwap n A B) := midSwapFun_involutive

@[simp] theorem midSwap_inl_bottomPt {n : ℕ} {A B : PreDiagram n} (i : Fin n) :
    midSwap (A := A) (B := B) (Sum.inl (Sum.inl (bottomPt n i))) =
      Sum.inr (Sum.inl (topPt n i)) := by
  change midSwapFun (Sum.inl (Sum.inl (bottomPt n i))) = _
  dsimp only [midSwapFun]; rw [ite_eq_left_iff.mpr fun h ↦ (h (bottomPt_lt n i)).elim]
  congr 2; ext; simp

@[simp] theorem midSwap_inr_topPt {n : ℕ} {A B : PreDiagram n} (i : Fin n) :
    midSwap (A := A) (B := B) (Sum.inr (Sum.inl (topPt n i))) =
      Sum.inl (Sum.inl (bottomPt n i)) := by
  change midSwapFun (Sum.inr (Sum.inl (topPt n i))) = _
  dsimp only [midSwapFun]; rw [ite_eq_left_iff.mpr fun h ↦ (h (le_topPt n i)).elim]
  congr 2; ext; have := i.isLt; simp; omega

@[simp] theorem midSwap_eq_self_iff {n : ℕ} {A B : PreDiagram n} (x : StackDart n A B) :
    midSwap x = x ↔ IsExtOrInner x := by
  change midSwapFun x = x ↔ IsExtOrInner x
  rcases x with (k | d) | (k | d) <;> dsimp only [midSwapFun, IsExtOrInner]
  · split_ifs with hk <;> simp [hk, Nat.le_of_not_lt]
  · simp
  · split_ifs with hk <;> simp [hk, Nat.lt_of_not_le]
  · simp

theorem midSwap_inl_inl_of_lt {n : ℕ} {A B : PreDiagram n} {k : Fin (2 * n)} (hk : k.val < n) :
    midSwap (A := A) (B := B) (Sum.inl (Sum.inl k)) =
      Sum.inr (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩) := by
  change midSwapFun (Sum.inl (Sum.inl k)) = _
  dsimp only [midSwapFun]; exact ite_eq_left_iff.mpr fun h ↦ (h hk).elim

theorem midSwap_inr_inl_of_le {n : ℕ} {A B : PreDiagram n} {k : Fin (2 * n)} (hk : n ≤ k.val) :
    midSwap (A := A) (B := B) (Sum.inr (Sum.inl k)) =
      Sum.inl (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩) := by
  change midSwapFun (Sum.inr (Sum.inl k)) = _
  dsimp only [midSwapFun]; exact ite_eq_left_iff.mpr fun h ↦ (h hk).elim

/-- Canonical equivalence identifying exterior and interior darts of `StackDart n A B` with
`Fin (2 * n) ⊕ (A.D ⊕ B.D)`. -/
def extOrInnerEquiv {n : ℕ} {A B : PreDiagram n} :
    {x : StackDart n A B // IsExtOrInner x} ≃ Fin (2 * n) ⊕ (A.D ⊕ B.D) where
  toFun
    | ⟨Sum.inl (Sum.inl k), _⟩ => Sum.inl k
    | ⟨Sum.inl (Sum.inr d), _⟩ => Sum.inr (Sum.inl d)
    | ⟨Sum.inr (Sum.inl k), _⟩ => Sum.inl k
    | ⟨Sum.inr (Sum.inr d), _⟩ => Sum.inr (Sum.inr d)
  invFun
    | Sum.inl k =>
      if hk : k.val < n then ⟨Sum.inr (Sum.inl k), hk⟩
      else ⟨Sum.inl (Sum.inl k), Nat.le_of_not_lt hk⟩
    | Sum.inr (Sum.inl d) => ⟨Sum.inl (Sum.inr d), trivial⟩
    | Sum.inr (Sum.inr d) => ⟨Sum.inr (Sum.inr d), trivial⟩
  left_inv
    | ⟨Sum.inl (Sum.inl k), hk⟩ => by
      dsimp only
      split_ifs with h
      · exfalso; exact not_lt.mpr hk h
      · rfl
    | ⟨Sum.inl (Sum.inr _), _⟩ => rfl
    | ⟨Sum.inr (Sum.inl k), hk⟩ => by
      dsimp only
      split_ifs with h
      · rfl
      · exfalso; exact h hk
    | ⟨Sum.inr (Sum.inr _), _⟩ => rfl
  right_inv
    | Sum.inl k => by dsimp only; split_ifs <;> rfl
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr _) => rfl

theorem extOrInnerEquiv_inl_topPt {n : ℕ} {A B : PreDiagram n} (i : Fin n) :
    extOrInnerEquiv (A := A) (B := B) ⟨Sum.inl (Sum.inl (topPt n i)), le_topPt n i⟩ =
      Sum.inl (topPt n i) := by rfl

theorem extOrInnerEquiv_inr_bottomPt {n : ℕ} {A B : PreDiagram n} (i : Fin n) :
    extOrInnerEquiv (A := A) (B := B) ⟨Sum.inr (Sum.inl (bottomPt n i)), bottomPt_lt n i⟩ =
      Sum.inl (bottomPt n i) := by rfl

@[simp] theorem extOrInnerEquiv_inl_inl {n : ℕ} {A B : PreDiagram n} (k : Fin (2 * n))
    (hk : n ≤ k.val) :
    extOrInnerEquiv (A := A) (B := B) ⟨Sum.inl (Sum.inl k), hk⟩ = Sum.inl k := by rfl

@[simp] theorem extOrInnerEquiv_inr_inl {n : ℕ} {A B : PreDiagram n} (k : Fin (2 * n))
    (hk : k.val < n) :
    extOrInnerEquiv (A := A) (B := B) ⟨Sum.inr (Sum.inl k), hk⟩ = Sum.inl k := by rfl

@[simp] theorem extOrInnerEquiv_inl_inr {n : ℕ} {A B : PreDiagram n} (d : A.D) :
    extOrInnerEquiv (A := A) (B := B) ⟨Sum.inl (Sum.inr d), trivial⟩ = Sum.inr (Sum.inl d) := by
  rfl

@[simp] theorem extOrInnerEquiv_inr_inr {n : ℕ} {A B : PreDiagram n} (d : B.D) :
    extOrInnerEquiv (A := A) (B := B) ⟨Sum.inr (Sum.inr d), trivial⟩ = Sum.inr (Sum.inr d) := by
  rfl

theorem extOrInnerEquiv_symm_inl_of_lt {n : ℕ} {A B : PreDiagram n} {k : Fin (2 * n)}
    (hk : k.val < n) :
    (extOrInnerEquiv (A := A) (B := B)).symm (Sum.inl k) = ⟨Sum.inr (Sum.inl k), hk⟩ :=
  extOrInnerEquiv.symm_apply_eq.mpr (extOrInnerEquiv_inr_inl k hk).symm

theorem extOrInnerEquiv_symm_inl_of_le {n : ℕ} {A B : PreDiagram n} {k : Fin (2 * n)}
    (hk : n ≤ k.val) :
    (extOrInnerEquiv (A := A) (B := B)).symm (Sum.inl k) = ⟨Sum.inl (Sum.inl k), hk⟩ :=
  extOrInnerEquiv.symm_apply_eq.mpr (extOrInnerEquiv_inl_inl k hk).symm

@[simp] theorem extOrInnerEquiv_symm_inr_inl {n : ℕ} {A B : PreDiagram n} (d : A.D) :
    (extOrInnerEquiv (A := A) (B := B)).symm (Sum.inr (Sum.inl d)) =
      ⟨Sum.inl (Sum.inr d), trivial⟩ :=
  extOrInnerEquiv.symm_apply_eq.mpr (extOrInnerEquiv_inl_inr d).symm

@[simp] theorem extOrInnerEquiv_symm_inr_inr {n : ℕ} {A B : PreDiagram n} (d : B.D) :
    (extOrInnerEquiv (A := A) (B := B)).symm (Sum.inr (Sum.inr d)) =
      ⟨Sum.inr (Sum.inr d), trivial⟩ :=
  extOrInnerEquiv.symm_apply_eq.mpr (extOrInnerEquiv_inr_inr d).symm

/-- Alternating walk permutation across the middle seam when stacking `A` on `B`. -/
def stackStep {n : ℕ} (A B : PreDiagram n) : Perm (StackDart n A B) :=
  (A.edgeRev.sumCongr B.edgeRev) * midSwap

theorem stackStep_def {n : ℕ} (A B : PreDiagram n) :
    stackStep A B = (A.edgeRev.sumCongr B.edgeRev) * midSwap := by rfl

/-- Induced edge-reversal permutation on `Fin (2 * n) ⊕ (A.D ⊕ B.D)` obtained as the first return
of `stackStep A B` to `IsExtOrInner`. -/
def vcompEdgeRev {n : ℕ} (A B : PreDiagram n) : Perm (Fin (2 * n) ⊕ (A.D ⊕ B.D)) :=
  extOrInnerEquiv.permCongr ((stackStep A B).firstReturn IsExtOrInner)

theorem vcompEdgeRev_def {n : ℕ} (A B : PreDiagram n) :
    vcompEdgeRev A B = extOrInnerEquiv.permCongr ((stackStep A B).firstReturn IsExtOrInner) := by
  rfl

/-- Disjoint sum of two fixed-point-free involutions is a fixed-point-free involution. -/
theorem isPerfectMatching_sumCongr {α β : Type*} {σ : Perm α} {τ : Perm β}
    (hσ : TauCeti.IsPerfectMatching σ) (hτ : TauCeti.IsPerfectMatching τ) :
    TauCeti.IsPerfectMatching (σ.sumCongr τ) := by
  obtain ⟨hσ₁, hσ₂⟩ := TauCeti.isPerfectMatching_iff.mp hσ
  obtain ⟨hτ₁, hτ₂⟩ := TauCeti.isPerfectMatching_iff.mp hτ
  rw [TauCeti.isPerfectMatching_iff]
  exact ⟨fun | Sum.inl a => congrArg Sum.inl (hσ₁ a) | Sum.inr b => congrArg Sum.inr (hτ₁ b),
    fun | Sum.inl a, h => hσ₂ a (Sum.inl.inj h) | Sum.inr b, h => hτ₂ b (Sum.inr.inj h)⟩

theorem isPerfectMatching_vcompEdgeRev {n : ℕ} (A B : PreDiagram n) :
    TauCeti.IsPerfectMatching (vcompEdgeRev A B) := by
  have hsum := isPerfectMatching_sumCongr A.isPerfectMatching_edgeRev B.isPerfectMatching_edgeRev
  have hfr := isPerfectMatching_firstReturn_mul_involution
    (A.edgeRev.sumCongr B.edgeRev) midSwap IsExtOrInner hsum midSwap_involutive midSwap_eq_self_iff
  rw [← stackStep_def] at hfr
  obtain ⟨hinv, hne⟩ := TauCeti.isPerfectMatching_iff.mp hfr
  rw [TauCeti.isPerfectMatching_iff]
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [vcompEdgeRev_def]
    simp only [Equiv.permCongr_apply, extOrInnerEquiv.symm_apply_apply, hinv,
      extOrInnerEquiv.apply_symm_apply]
  · rw [vcompEdgeRev_def, Equiv.permCongr_apply] at hx
    exact hne (extOrInnerEquiv.symm x)
      (extOrInnerEquiv.injective (hx.trans (extOrInnerEquiv.apply_symm_apply x).symm))

/-- Intermediate planar ribbon graph on `StackDart n A B` having one exterior `2 * n`-cycle on the
external boundary darts, `A.rot` on `A.D`, `B.rot` on `B.D`, and `n` middle 2-cycles swapped by
`midSwap`. -/
@[expose] def midRibbonGraph {n : ℕ} (A B : PreDiagram n) : PaperLib.RibbonGraph.{0} where
  D := StackDart n A B
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := midSwap * Perm.ofSubtype (extOrInnerEquiv.symm.permCongr
    ((finRotate (2 * n))⁻¹.sumCongr (A.rot.sumCongr B.rot)))
  edgeRev := A.edgeRev.sumCongr B.edgeRev
  isPerfectMatching_edgeRev :=
    isPerfectMatching_sumCongr A.isPerfectMatching_edgeRev B.isPerfectMatching_edgeRev

@[simp] theorem midRibbonGraph_D {n : ℕ} (A B : PreDiagram n) :
    (midRibbonGraph A B).D = StackDart n A B := by rfl

@[simp] theorem midRibbonGraph_edgeRev {n : ℕ} (A B : PreDiagram n) :
    (midRibbonGraph A B).edgeRev = A.edgeRev.sumCongr B.edgeRev := by rfl

theorem midRibbonGraph_rot_of_not_isExtOrInner {n : ℕ} (A B : PreDiagram n)
    {x : StackDart n A B} (hx : ¬ IsExtOrInner x) :
    (midRibbonGraph A B).rot x = midSwap x := by
  change midSwap (Perm.ofSubtype _ x) = midSwap x
  rw [Perm.ofSubtype_apply_of_not_mem _ hx]

theorem midRibbonGraph_rot_of_isExtOrInner {n : ℕ} (A B : PreDiagram n)
    {x : StackDart n A B} (hx : IsExtOrInner x) :
    (midRibbonGraph A B).rot x =
      (extOrInnerEquiv.symm (((finRotate (2 * n))⁻¹.sumCongr (A.rot.sumCongr B.rot))
        (extOrInnerEquiv ⟨x, hx⟩))).1 := by
  change midSwap (Perm.ofSubtype _ x) = _
  rw [Perm.ofSubtype_apply_of_mem _ hx]
  exact (midSwap_eq_self_iff _).mpr (extOrInnerEquiv.symm _).2

private theorem finRotate_inv_val {m : ℕ} (hm : 0 < m) (k : Fin m) :
    ((finRotate m)⁻¹ k).val = if k.val = 0 then m - 1 else k.val - 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hcoe := congrArg Fin.val (show k = finRotate (r + 1) ((finRotate (r + 1))⁻¹ k) by simp)
  rw [coe_finRotate] at hcoe
  split_ifs at hcoe with hlast
  · have hl : ((finRotate (r + 1))⁻¹ k).val = r := congrArg Fin.val hlast
    rw [ite_eq_left_iff.mpr fun h ↦ (h hcoe).elim, hl]; omega
  · have hlt : ((finRotate (r + 1))⁻¹ k).val < r := by
      have := ((finRotate (r + 1))⁻¹ k).isLt
      have hne : ((finRotate (r + 1))⁻¹ k).val ≠ r := fun h ↦ hlast (Fin.ext h)
      omega
    rw [ite_eq_right_iff.mpr fun h0 ↦ by omega]; omega

private def midStageRot {n : ℕ} (A B : PreDiagram n) (hn : 1 ≤ n) : ℕ → Perm (StackDart n A B)
  | 0 =>
    Equiv.swap (Sum.inl (Sum.inl ⟨2 * n - 1, by omega⟩) : StackDart n A B)
      (Sum.inr (Sum.inl ⟨2 * n - 1, by omega⟩)) *
      (((finRotate (2 * n))⁻¹.sumCongr A.rot).sumCongr ((finRotate (2 * n))⁻¹.sumCongr B.rot))
  | k + 1 =>
    if _hk : k < n then
      Equiv.swap (Sum.inl (Sum.inl ⟨k, by omega⟩) : StackDart n A B)
        (Sum.inr (Sum.inl ⟨2 * n - 2 - k, by omega⟩)) * midStageRot A B hn k
    else midStageRot A B hn k

private abbrev midStageGraph {n : ℕ} (A B : PreDiagram n) (hn : 1 ≤ n) (k : ℕ) :
    PaperLib.RibbonGraph.{0} where
  D := StackDart n A B
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := midStageRot A B hn k
  edgeRev := A.edgeRev.sumCongr B.edgeRev
  isPerfectMatching_edgeRev :=
    isPerfectMatching_sumCongr A.isPerfectMatching_edgeRev B.isPerfectMatching_edgeRev

private def midStageRotFun {n : ℕ} (A B : PreDiagram n) (hn : 1 ≤ n) (k : ℕ) :
    StackDart n A B → StackDart n A B
  | Sum.inl (Sum.inr d) => Sum.inl (Sum.inr (A.rot d))
  | Sum.inr (Sum.inr d) => Sum.inr (Sum.inr (B.rot d))
  | Sum.inl (Sum.inl i) =>
    if i.val ≤ k then Sum.inr (Sum.inl ⟨2 * n - 1 - i.val, by omega⟩)
    else Sum.inl (Sum.inl ⟨i.val - 1, by omega⟩)
  | Sum.inr (Sum.inl j) =>
    if j.val = 0 then Sum.inl (Sum.inl ⟨2 * n - 1, by omega⟩)
    else if 2 * n - k ≤ j.val then Sum.inl (Sum.inl ⟨2 * n - 1 - j.val, by omega⟩)
    else Sum.inr (Sum.inl ⟨j.val - 1, by omega⟩)

private theorem isComponentPlanar_midRibbonGraph {n : ℕ} (A B : PreDiagram n) :
    IsComponentPlanar (midRibbonGraph A B) := by
  have hsum : IsComponentPlanar (sumRibbonGraph A.augRibbonGraph B.augRibbonGraph) :=
    (isComponentPlanar_sumRibbonGraph_iff _ _).mpr ⟨A.isPlanar, B.isPlanar⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let iso00 : (sumRibbonGraph A.augRibbonGraph B.augRibbonGraph).Iso (midRibbonGraph A B) :=
      { dart := Equiv.refl _
        map_rot := fun | Sum.inl (Sum.inl k) => Fin.elim0 k
                       | Sum.inl (Sum.inr d) =>
                         (midRibbonGraph_rot_of_isExtOrInner A B (x := Sum.inl (Sum.inr d))
                           trivial).symm
                       | Sum.inr (Sum.inl k) => Fin.elim0 k
                       | Sum.inr (Sum.inr d) =>
                         (midRibbonGraph_rot_of_isExtOrInner A B (x := Sum.inr (Sum.inr d))
                           trivial).symm
        map_edgeRev := fun _ ↦ rfl }
    exact hsum.of_iso iso00
  · have hm2 : 0 < 2 * n := by omega
    have hstage : ∀ k ≤ n, IsComponentPlanar (midStageGraph A B hn k) ∧
        ∀ x : StackDart n A B, midStageRot A B hn k x = midStageRotFun A B hn k x := by
      intro k hk
      induction k with
      | zero =>
        let S := sumRibbonGraph A.augRibbonGraph B.augRibbonGraph
        let a₀ : StackDart n A B := Sum.inl (Sum.inl ⟨2 * n - 1, by omega⟩)
        let b₀ : StackDart n A B := Sum.inr (Sum.inl ⟨2 * n - 1, by omega⟩)
        let a₀' : S.D := Sum.inl (Sum.inl ⟨2 * n - 1, by omega⟩)
        let b₀' : S.D := Sum.inr (Sum.inl ⟨2 * n - 1, by omega⟩)
        have hcomp_ne : S.componentOf a₀' ≠ S.componentOf b₀' := fun h ↦ by
          obtain ⟨g, hg⟩ := S.componentOf_eq_componentOf_iff.mp h
          have hleft : ∀ τ ∈ Subgroup.closure ({S.rot, S.edgeRev} : Set (Perm S.D)),
              ∀ z : S.D, (τ z).isLeft = z.isLeft := fun τ hτ ↦ by
            refine Subgroup.closure_induction (p := fun τ _ ↦ ∀ z : S.D, (τ z).isLeft = z.isLeft)
              (fun ρ hρ z ↦ ?_) (fun _ ↦ rfl)
              (fun _ _ _ _ ih₁ ih₂ z ↦ (ih₁ _).trans (ih₂ z))
              (fun ρ _ ih z ↦ by simpa using (ih (ρ⁻¹ z)).symm) hτ
            rcases hρ with rfl | rfl <;> (rcases z with _ | _ <;> rfl)
          have hl := hleft g.1 (S.monodromyGroup_def ▸ g.2) b₀'
          rw [hg] at hl; exact Bool.noConfusion hl
        let iso0 : (withRotSwap S a₀' b₀').Iso (midStageGraph A B hn 0) :=
          { dart := Equiv.refl _, map_rot := fun _ ↦ rfl, map_edgeRev := fun _ ↦ rfl }
        refine ⟨(hsum.withRotSwap_of_componentOf_ne hcomp_ne).of_iso iso0, fun x ↦ ?_⟩
        change Equiv.swap a₀ b₀
          ((((finRotate (2 * n))⁻¹.sumCongr A.rot).sumCongr
            ((finRotate (2 * n))⁻¹.sumCongr B.rot)) x) =
          midStageRotFun A B hn 0 x
        rcases x with (i | d) | (j | d)
        · have hv := finRotate_inv_val hm2 i
          dsimp only [midStageRotFun]
          by_cases hi0 : i.val = 0
          · have hrot_i :
                ((((finRotate (2 * n))⁻¹.sumCongr A.rot).sumCongr
                  ((finRotate (2 * n))⁻¹.sumCongr B.rot)) (Sum.inl (Sum.inl i))) = a₀ :=
              congrArg (fun k : Fin (2 * n) ↦ (Sum.inl (Sum.inl k) : StackDart n A B))
                (Fin.ext (hv.trans (by simp [hi0])))
            rw [hrot_i, Equiv.swap_apply_left]; simp [hi0, b₀]
          · have hrot_i :
                ((((finRotate (2 * n))⁻¹.sumCongr A.rot).sumCongr
                  ((finRotate (2 * n))⁻¹.sumCongr B.rot)) (Sum.inl (Sum.inl i))) =
                  Sum.inl (Sum.inl ⟨i.val - 1, by omega⟩) :=
              congrArg (fun k : Fin (2 * n) ↦ (Sum.inl (Sum.inl k) : StackDart n A B))
                (Fin.ext (hv.trans (by simp [hi0])))
            rw [hrot_i, Equiv.swap_apply_of_ne_of_ne]
            · simp [show ¬ i.val ≤ 0 by omega]
            · intro h; dsimp [a₀] at h
              have hv' : i.val - 1 = 2 * n - 1 := by
                have := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj h)); exact this
              omega
            · intro h; dsimp [b₀] at h; cases h
        · change Equiv.swap a₀ b₀ (Sum.inl (Sum.inr (A.rot d))) = Sum.inl (Sum.inr (A.rot d))
          exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ by dsimp [a₀] at h; cases h)
            (fun h ↦ by dsimp [b₀] at h; cases h)
        · have hv := finRotate_inv_val hm2 j
          dsimp only [midStageRotFun]
          by_cases hj0 : j.val = 0
          · have hrot_j :
                ((((finRotate (2 * n))⁻¹.sumCongr A.rot).sumCongr
                  ((finRotate (2 * n))⁻¹.sumCongr B.rot)) (Sum.inr (Sum.inl j))) = b₀ :=
              congrArg (fun k : Fin (2 * n) ↦ (Sum.inr (Sum.inl k) : StackDart n A B))
                (Fin.ext (hv.trans (by simp [hj0])))
            rw [hrot_j, Equiv.swap_apply_right]; simp [hj0, a₀]
          · have hrot_j :
                ((((finRotate (2 * n))⁻¹.sumCongr A.rot).sumCongr
                  ((finRotate (2 * n))⁻¹.sumCongr B.rot)) (Sum.inr (Sum.inl j))) =
                  Sum.inr (Sum.inl ⟨j.val - 1, by omega⟩) :=
              congrArg (fun k : Fin (2 * n) ↦ (Sum.inr (Sum.inl k) : StackDart n A B))
                (Fin.ext (hv.trans (by simp [hj0])))
            rw [hrot_j, Equiv.swap_apply_of_ne_of_ne (fun h ↦ by dsimp [a₀] at h; cases h)]
            · simp only [hj0, ↓reduceIte, show ¬ (2 * n - 0 ≤ j.val) by omega]
            · intro h; dsimp [b₀] at h
              have hv' : j.val - 1 = 2 * n - 1 := by
                have := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj h)); exact this
              omega
        · change Equiv.swap a₀ b₀ (Sum.inr (Sum.inr (B.rot d))) = Sum.inr (Sum.inr (B.rot d))
          exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ by dsimp [a₀] at h; cases h)
            (fun h ↦ by dsimp [b₀] at h; cases h)
      | succ k ih =>
        have hkn : k < n := by omega
        obtain ⟨hcp_k, hrot_k⟩ := ih (by omega)
        let M_k := midStageGraph A B hn k
        let u_k : StackDart n A B := Sum.inl (Sum.inl ⟨k, by omega⟩)
        let v_k : StackDart n A B := Sum.inr (Sum.inl ⟨2 * n - 2 - k, by omega⟩)
        have hstep1 : midStageRot A B hn k u_k = Sum.inr (Sum.inl ⟨2 * n - 1 - k, by omega⟩) := by
          rw [hrot_k]; dsimp only [midStageRotFun, u_k]; simp
        have hstep2 : midStageRot A B hn k (Sum.inr (Sum.inl ⟨2 * n - 1 - k, by omega⟩)) = v_k := by
          rw [hrot_k]; dsimp only [midStageRotFun, v_k]
          simp only [show 2 * n - 1 - k ≠ 0 by omega, ↓reduceIte,
            show ¬ (2 * n - k ≤ 2 * n - 1 - k) by omega]
          congr 2; ext; dsimp; omega
        have hcyc : M_k.rot.SameCycle u_k v_k :=
          ⟨2, by change midStageRot A B hn k (midStageRot A B hn k u_k) = v_k; rw [hstep1, hstep2]⟩
        have hdef_rot (x : StackDart n A B) : midStageRot A B hn (k + 1) x =
            Equiv.swap u_k v_k (midStageRot A B hn k x) := by
          change (if _hk : k < n then Equiv.swap u_k v_k * midStageRot A B hn k
            else midStageRot A B hn k) x = _
          rw [dite_eq_left_iff.mpr fun h ↦ absurd hkn h]; rfl
        let isok : (withRotSwap M_k u_k v_k).Iso (midStageGraph A B hn (k + 1)) :=
          { dart := Equiv.refl _, map_rot := fun x ↦ (hdef_rot x).symm, map_edgeRev := fun _ ↦ rfl }
        refine ⟨(hcp_k.withRotSwap_of_sameCycle hcyc).of_iso isok, fun x ↦ ?_⟩
        rw [hdef_rot, hrot_k x]
        rcases x with (i | d) | (j | d)
        · dsimp only [midStageRotFun]
          by_cases hik : i.val ≤ k
          · simp only [hik, show i.val ≤ k + 1 by omega, ↓reduceIte]
            exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ by dsimp [u_k] at h; cases h) fun h ↦ by
              dsimp [v_k] at h
              have hv' : 2 * n - 1 - i.val = 2 * n - 2 - k := by
                have := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj h)); exact this
              omega
          · by_cases hik1 : i.val = k + 1
            · simp only [hik, show i.val ≤ k + 1 by omega, ↓reduceIte]
              have hu_eq : (Sum.inl (Sum.inl ⟨i.val - 1, by omega⟩) : StackDart n A B) = u_k :=
                congrArg (fun m : Fin (2 * n) ↦ (Sum.inl (Sum.inl m) : StackDart n A B))
                  (Fin.ext (by dsimp [u_k]; omega))
              rw [hu_eq, Equiv.swap_apply_left]
              exact congrArg (fun m : Fin (2 * n) ↦ (Sum.inr (Sum.inl m) : StackDart n A B))
                (Fin.ext (by dsimp [v_k]; omega))
            · simp only [hik, show ¬ i.val ≤ k + 1 by omega, ↓reduceIte]
              exact Equiv.swap_apply_of_ne_of_ne
                (fun h ↦ by
                  dsimp [u_k] at h
                  have hv' : i.val - 1 = k := by
                    have := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj h)); exact this
                  omega)
                (fun h ↦ by dsimp [v_k] at h; cases h)
        · dsimp only [midStageRotFun]
          exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ by dsimp [u_k] at h; cases h)
            (fun h ↦ by dsimp [v_k] at h; cases h)
        · dsimp only [midStageRotFun]
          by_cases hj0 : j.val = 0
          · simp only [hj0, ↓reduceIte]
            exact Equiv.swap_apply_of_ne_of_ne
              (fun h ↦ by
                dsimp [u_k] at h
                have hv' : 2 * n - 1 = k := by
                  have := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj h)); exact this
                omega)
              (fun h ↦ by dsimp [v_k] at h; cases h)
          · simp only [hj0, ↓reduceIte]
            by_cases hjk : 2 * n - k ≤ j.val
            · simp only [hjk, show 2 * n - (k + 1) ≤ j.val by omega, ↓reduceIte]
              exact Equiv.swap_apply_of_ne_of_ne
                (fun h ↦ by
                  dsimp [u_k] at h
                  have hv' : 2 * n - 1 - j.val = k := by
                    have := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj h)); exact this
                  omega)
                (fun h ↦ by dsimp [v_k] at h; cases h)
            · by_cases hjk_eq : j.val = 2 * n - 1 - k
              · simp only [hjk, show 2 * n - (k + 1) ≤ j.val by omega, ↓reduceIte]
                have hv_eq :
                    (Sum.inr (Sum.inl ⟨j.val - 1, by omega⟩) : StackDart n A B) = v_k :=
                  congrArg (fun m : Fin (2 * n) ↦ (Sum.inr (Sum.inl m) : StackDart n A B))
                    (Fin.ext (by dsimp [v_k]; omega))
                rw [hv_eq, Equiv.swap_apply_right]
                exact congrArg (fun m : Fin (2 * n) ↦ (Sum.inl (Sum.inl m) : StackDart n A B))
                  (Fin.ext (by dsimp [u_k]; omega))
              · simp only [hjk, show ¬ (2 * n - (k + 1) ≤ j.val) by omega, ↓reduceIte]
                exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ by dsimp [u_k] at h; cases h) fun h ↦ by
                  dsimp [v_k] at h
                  have hv' : j.val - 1 = 2 * n - 2 - k := by
                    have := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj h)); exact this
                  omega
        · dsimp only [midStageRotFun]
          exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ by dsimp [u_k] at h; cases h)
            (fun h ↦ by dsimp [v_k] at h; cases h)
    obtain ⟨hcp_n, hrot_n⟩ := hstage n le_rfl
    let ison : (midStageGraph A B hn n).Iso (midRibbonGraph A B) :=
      { dart := Equiv.refl _
        map_rot := fun x ↦ by
          change midStageRot A B hn n x = (midRibbonGraph A B).rot x
          rw [hrot_n x]
          rcases x with (i | d) | (j | d)
          · by_cases hi : n ≤ i.val
            · rw [midRibbonGraph_rot_of_isExtOrInner A B (x := Sum.inl (Sum.inl i)) hi]
              have hv := finRotate_inv_val hm2 i
              have hi0 : i.val ≠ 0 := by omega
              have hv_eq : ((finRotate (2 * n))⁻¹ i).val = i.val - 1 := by
                rw [hv]; exact ite_eq_right_iff.mpr fun h ↦ (hi0 h).elim
              dsimp only [midStageRotFun]
              by_cases hin : i.val = n
              · have hlt_r : ((finRotate (2 * n))⁻¹ i).val < n := by rw [hv_eq]; omega
                rw [ite_eq_left_iff.mpr fun h ↦ (h (le_of_eq hin)).elim]
                change (Sum.inr (Sum.inl ⟨2 * n - 1 - i.val, _⟩) : StackDart n A B) =
                  (extOrInnerEquiv.symm (Sum.inl ((finRotate (2 * n))⁻¹ i))).1
                have hsymm : (extOrInnerEquiv (A := A) (B := B)).symm
                    (Sum.inl ((finRotate (2 * n))⁻¹ i)) =
                    ⟨Sum.inr (Sum.inl ((finRotate (2 * n))⁻¹ i)), hlt_r⟩ := by
                  change (if hk : ((finRotate (2 * n))⁻¹ i).val < n then _ else _) = _
                  exact dite_eq_left hlt_r
                rw [hsymm]
                have hval_eq : 2 * n - 1 - i.val = ((finRotate (2 * n))⁻¹ i).val := by omega
                exact congrArg (fun m : Fin (2 * n) ↦ (Sum.inr (Sum.inl m) : StackDart n A B))
                  (Fin.ext hval_eq)
              · have hnot_lt_r : ¬ ((finRotate (2 * n))⁻¹ i).val < n := by rw [hv_eq]; omega
                rw [ite_eq_right_iff.mpr fun h ↦ by omega]
                change (Sum.inl (Sum.inl ⟨i.val - 1, _⟩) : StackDart n A B) =
                  (extOrInnerEquiv.symm (Sum.inl ((finRotate (2 * n))⁻¹ i))).1
                have hsymm : (extOrInnerEquiv (A := A) (B := B)).symm
                    (Sum.inl ((finRotate (2 * n))⁻¹ i)) =
                    ⟨Sum.inl (Sum.inl ((finRotate (2 * n))⁻¹ i)), Nat.le_of_not_lt hnot_lt_r⟩ := by
                  change (if hk : ((finRotate (2 * n))⁻¹ i).val < n then _ else _) = _
                  exact dite_eq_right hnot_lt_r
                rw [hsymm]
                exact congrArg (fun m : Fin (2 * n) ↦ (Sum.inl (Sum.inl m) : StackDart n A B))
                  (Fin.ext hv_eq.symm)
            · rw [midRibbonGraph_rot_of_not_isExtOrInner A B (x := Sum.inl (Sum.inl i)) hi]
              change midStageRotFun A B hn n (Sum.inl (Sum.inl i)) =
                midSwapFun (Sum.inl (Sum.inl i))
              dsimp only [midStageRotFun, midSwapFun]
              simp [show i.val ≤ n by omega, Nat.lt_of_not_le hi]
          · exact (midRibbonGraph_rot_of_isExtOrInner A B (x := Sum.inl (Sum.inr d)) trivial).symm
          · by_cases hj : j.val < n
            · rw [midRibbonGraph_rot_of_isExtOrInner A B (x := Sum.inr (Sum.inl j)) hj]
              have hv := finRotate_inv_val hm2 j
              dsimp only [midStageRotFun]
              by_cases hj0 : j.val = 0
              · have hv_eq : ((finRotate (2 * n))⁻¹ j).val = 2 * n - 1 := by
                  rw [hv]; exact ite_eq_left_iff.mpr fun h ↦ (h hj0).elim
                have hnot_lt_r : ¬ ((finRotate (2 * n))⁻¹ j).val < n := by rw [hv_eq]; omega
                rw [ite_eq_left_iff.mpr fun h ↦ (h hj0).elim]
                change (Sum.inl (Sum.inl ⟨2 * n - 1, _⟩) : StackDart n A B) =
                  (extOrInnerEquiv.symm (Sum.inl ((finRotate (2 * n))⁻¹ j))).1
                have hsymm : (extOrInnerEquiv (A := A) (B := B)).symm
                    (Sum.inl ((finRotate (2 * n))⁻¹ j)) =
                    ⟨Sum.inl (Sum.inl ((finRotate (2 * n))⁻¹ j)), Nat.le_of_not_lt hnot_lt_r⟩ := by
                  change (if hk : ((finRotate (2 * n))⁻¹ j).val < n then _ else _) = _
                  exact dite_eq_right hnot_lt_r
                rw [hsymm]
                exact congrArg (fun m : Fin (2 * n) ↦ (Sum.inl (Sum.inl m) : StackDart n A B))
                  (Fin.ext hv_eq.symm)
              · have hv_eq : ((finRotate (2 * n))⁻¹ j).val = j.val - 1 := by
                  rw [hv]; exact ite_eq_right_iff.mpr fun h ↦ (hj0 h).elim
                have hlt_r : ((finRotate (2 * n))⁻¹ j).val < n := by rw [hv_eq]; omega
                rw [ite_eq_right_iff.mpr fun h ↦ (hj0 h).elim,
                  ite_eq_right_iff.mpr fun h ↦ by omega]
                change (Sum.inr (Sum.inl ⟨j.val - 1, _⟩) : StackDart n A B) =
                  (extOrInnerEquiv.symm (Sum.inl ((finRotate (2 * n))⁻¹ j))).1
                have hsymm : (extOrInnerEquiv (A := A) (B := B)).symm
                    (Sum.inl ((finRotate (2 * n))⁻¹ j)) =
                    ⟨Sum.inr (Sum.inl ((finRotate (2 * n))⁻¹ j)), hlt_r⟩ := by
                  change (if hk : ((finRotate (2 * n))⁻¹ j).val < n then _ else _) = _
                  exact dite_eq_left hlt_r
                rw [hsymm]
                exact congrArg (fun m : Fin (2 * n) ↦ (Sum.inr (Sum.inl m) : StackDart n A B))
                  (Fin.ext hv_eq.symm)
            · rw [midRibbonGraph_rot_of_not_isExtOrInner A B (x := Sum.inr (Sum.inl j)) hj]
              change midStageRotFun A B hn n (Sum.inr (Sum.inl j)) =
                midSwapFun (Sum.inr (Sum.inl j))
              dsimp only [midStageRotFun, midSwapFun]
              simp [show j.val ≠ 0 by omega, show 2 * n - n ≤ j.val by omega, Nat.le_of_not_lt hj]
          · exact (midRibbonGraph_rot_of_isExtOrInner A B (x := Sum.inr (Sum.inr d)) trivial).symm
        map_edgeRev := fun _ ↦ rfl }
    exact hcp_n.of_iso ison

/-- Monodromy-invariant predicate on `StackDart n A B` characterizing darts whose connected
component in `midRibbonGraph A B` meets at least one exterior or interior dart (`IsExtOrInner`). -/
def ReachesExtOrInner {n : ℕ} (A B : PreDiagram n) (x : StackDart n A B) : Prop :=
  ∃ y : StackDart n A B, IsExtOrInner y ∧
    (midRibbonGraph A B).componentOf x = (midRibbonGraph A B).componentOf y

theorem reachesExtOrInner_def {n : ℕ} (A B : PreDiagram n) (x : StackDart n A B) :
    ReachesExtOrInner A B x = (∃ y : StackDart n A B, IsExtOrInner y ∧
      (midRibbonGraph A B).componentOf x = (midRibbonGraph A B).componentOf y) := by rfl

theorem reachesExtOrInner_iff {n : ℕ} (A B : PreDiagram n) (x : StackDart n A B) :
    ReachesExtOrInner A B x ↔ ∃ y : StackDart n A B, IsExtOrInner y ∧
      (midRibbonGraph A B).componentOf x = (midRibbonGraph A B).componentOf y := by rfl

/-- Classical decidability of `ReachesExtOrInner A B`. -/
noncomputable instance instDecidablePredReachesExtOrInner {n : ℕ} (A B : PreDiagram n) :
    DecidablePred (ReachesExtOrInner A B) :=
  Classical.decPred _

theorem reachesExtOrInner_of_isExtOrInner {n : ℕ} {A B : PreDiagram n} {x : StackDart n A B}
    (hx : IsExtOrInner x) : ReachesExtOrInner A B x :=
  ⟨x, hx, rfl⟩

theorem reachesExtOrInner_rot_iff {n : ℕ} (A B : PreDiagram n) (x : StackDart n A B) :
    ReachesExtOrInner A B ((midRibbonGraph A B).rot x) ↔ ReachesExtOrInner A B x := by
  have hc := (midRibbonGraph A B).componentOf_rot x
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, hc.symm.trans h⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, hc.trans h⟩⟩

theorem reachesExtOrInner_edgeRev_iff {n : ℕ} (A B : PreDiagram n) (x : StackDart n A B) :
    ReachesExtOrInner A B ((midRibbonGraph A B).edgeRev x) ↔ ReachesExtOrInner A B x := by
  have hc := (midRibbonGraph A B).componentOf_edgeRev x
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, hc.symm.trans h⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, hc.trans h⟩⟩

/-- Closed vertexless circular components formed purely along the middle seam when stacking `A` on
top of `B`. -/
@[expose] def MidCircle {n : ℕ} (A B : PreDiagram n) : Type :=
  @PaperLib.RibbonGraph.ConnectedComponent
    (@PaperLib.RibbonGraph.restrict (midRibbonGraph A B) (fun x ↦ ¬ ReachesExtOrInner A B x)
      (fun x ↦ @instDecidableNot _ (instDecidablePredReachesExtOrInner A B x))
      (fun x ↦ (reachesExtOrInner_rot_iff A B x).not)
      (fun x ↦ (reachesExtOrInner_edgeRev_iff A B x).not))

/-- Finiteness of `MidCircle A B`. -/
noncomputable instance instFintypeMidCircle {n : ℕ} (A B : PreDiagram n) :
    Fintype (MidCircle A B) :=
  PaperLib.RibbonGraph.instFintypeConnectedComponent _

/-- Decidable equality on `MidCircle A B`. -/
noncomputable instance instDecidableEqMidCircle {n : ℕ} (A B : PreDiagram n) :
    DecidableEq (MidCircle A B) :=
  PaperLib.RibbonGraph.instDecidableEqConnectedComponent _

/-- Disk planarity of the vertical stacking of `A` on `B`. -/
theorem isPlanar_vcomp {n : ℕ} (A B : PreDiagram n) :
    (augRibbonGraphAux n (A.D ⊕ B.D) (A.rot.sumCongr B.rot) (vcompEdgeRev A B)
      (isPerfectMatching_vcompEdgeRev A B)).eulerChar =
      2 * ((augRibbonGraphAux n (A.D ⊕ B.D) (A.rot.sumCongr B.rot) (vcompEdgeRev A B)
        (isPerfectMatching_vcompEdgeRev A B)).componentCount : ℤ) := by
  classical
  let M := midRibbonGraph A B
  let dec : DecidablePred (ReachesExtOrInner A B) := instDecidablePredReachesExtOrInner A B
  let R := @PaperLib.RibbonGraph.restrict M (ReachesExtOrInner A B) dec
    (reachesExtOrInner_rot_iff A B) (reachesExtOrInner_edgeRev_iff A B)
  have hcp_R : IsComponentPlanar R :=
    (@isComponentPlanar_restrict_iff M (ReachesExtOrInner A B) dec
      (reachesExtOrInner_rot_iff A B) (reachesExtOrInner_edgeRev_iff A B)).mp
      (isComponentPlanar_midRibbonGraph A B) |>.1
  let P₀ : R.D → Prop := fun x ↦ IsExtOrInner (x.1 : StackDart n A B)
  have hP₀_rot : ∀ x : R.D, P₀ (R.rot x) ↔ P₀ x := fun x ↦ by
    dsimp only [P₀]
    by_cases hx : IsExtOrInner (x.1 : StackDart n A B)
    · have hm : (R.rot x).1 = (extOrInnerEquiv.symm
          (((finRotate (2 * n))⁻¹.sumCongr (A.rot.sumCongr B.rot))
            (extOrInnerEquiv ⟨x.1, hx⟩))).1 :=
        midRibbonGraph_rot_of_isExtOrInner A B hx
      change IsExtOrInner ((R.rot x).1 : StackDart n A B) ↔ IsExtOrInner (x.1 : StackDart n A B)
      rw [hm]
      exact ⟨fun _ ↦ hx, fun _ ↦ (extOrInnerEquiv.symm _).2⟩
    · have hinv : midSwap (A := A) (B := B) (midSwap (A := A) (B := B) x.1) = x.1 :=
        midSwap_involutive x.1
      have hm : ((R.rot x).1 : StackDart n A B) = midSwap (A := A) (B := B) x.1 :=
        midRibbonGraph_rot_of_not_isExtOrInner A B hx
      have h1 : (midSwap (A := A) (B := B) (midSwap (A := A) (B := B) x.1) =
          midSwap (A := A) (B := B) x.1) ↔
          IsExtOrInner (midSwap (A := A) (B := B) x.1) :=
        midSwap_eq_self_iff (A := A) (B := B) (midSwap (A := A) (B := B) x.1)
      have h2 : (midSwap (A := A) (B := B) x.1 = x.1) ↔
          IsExtOrInner (x.1 : StackDart n A B) :=
        midSwap_eq_self_iff (A := A) (B := B) x.1
      rw [hinv] at h1
      change IsExtOrInner ((R.rot x).1 : StackDart n A B) ↔ IsExtOrInner (x.1 : StackDart n A B)
      rw [hm, ← h1, ← h2]
      exact eq_comm
  let σ_P : Perm {x : R.D // P₀ x} := R.rot.subtypePerm hP₀_rot
  let σ_nP : Perm {x : R.D // ¬ P₀ x} :=
    R.rot.subtypePerm (p := fun x ↦ ¬ P₀ x) (fun x ↦ (hP₀_rot x).not)
  let R_P : Perm R.D := Perm.ofSubtype σ_P
  let S₁ : Perm R.D := Perm.ofSubtype σ_nP
  have hRP_not : ∀ z : R.D, ¬ P₀ z → R_P z = z :=
    fun z hz ↦ Perm.ofSubtype_apply_of_not_mem σ_P hz
  have hS₁_inv : Function.Involutive S₁ := fun z ↦ by
    by_cases hz : P₀ z
    · have hz' : ¬ (¬ P₀ z) := not_not.mpr hz
      change Perm.ofSubtype σ_nP (Perm.ofSubtype σ_nP z) = z
      rw [Perm.ofSubtype_apply_of_not_mem σ_nP hz', Perm.ofSubtype_apply_of_not_mem σ_nP hz']
    · have hz' : ¬ P₀ (R.rot z) := (hP₀_rot z).not.mpr hz
      change Perm.ofSubtype σ_nP (Perm.ofSubtype σ_nP z) = z
      rw [Perm.ofSubtype_apply_of_mem σ_nP hz, show (σ_nP ⟨z, hz⟩).1 = R.rot z from rfl,
        Perm.ofSubtype_apply_of_mem σ_nP hz']
      apply Subtype.ext
      have h1 : ((R.rot z).1 : StackDart n A B) = midSwap (A := A) (B := B) z.1 :=
        midRibbonGraph_rot_of_not_isExtOrInner A B hz
      have h2 : ((R.rot (R.rot z)).1 : StackDart n A B) =
          midSwap (A := A) (B := B) (R.rot z).1 :=
        midRibbonGraph_rot_of_not_isExtOrInner A B hz'
      change ((R.rot (R.rot z)).1 : StackDart n A B) = z.1
      have h3 : ((R.rot (R.rot z)).1 : StackDart n A B) =
          midSwap (A := A) (B := B) (midSwap (A := A) (B := B) z.1) :=
        h2.trans (congrArg (midSwap (A := A) (B := B)) h1)
      exact h3.trans (midSwap_involutive z.1)
  have hS₁_fix : ∀ z : R.D, S₁ z = z ↔ P₀ z := fun z ↦ by
    by_cases hz : P₀ z
    · have hz' : ¬ (¬ P₀ z) := not_not.mpr hz
      simp only [hz, iff_true]; exact Perm.ofSubtype_apply_of_not_mem σ_nP hz'
    · simp only [hz, iff_false]
      change Perm.ofSubtype σ_nP z ≠ z
      rw [Perm.ofSubtype_apply_of_mem σ_nP hz]
      intro h
      have h1 : ((R.rot z).1 : StackDart n A B) = z.1 := congrArg (fun u : R.D ↦ u.1) h
      have h2 : ((R.rot z).1 : StackDart n A B) = midSwap (A := A) (B := B) z.1 :=
        midRibbonGraph_rot_of_not_isExtOrInner A B hz
      have h3 : midSwap (A := A) (B := B) z.1 = z.1 := h2.symm.trans h1
      exact hz ((midSwap_eq_self_iff (A := A) (B := B) z.1).mp h3)
  let G := uncontractedSeamGraph R.D R_P S₁ R.edgeRev R.isPerfectMatching_edgeRev
  let isoRG : R.Iso G :=
    { dart := Equiv.refl R.D
      map_rot := fun z ↦ by
        change R.rot z = (S₁ * R_P) z
        rw [Perm.mul_apply]
        by_cases hz : P₀ z
        · have hR : R_P z = R.rot z := Perm.ofSubtype_apply_of_mem σ_P hz
          rw [hR, (hS₁_fix (R.rot z)).mpr ((hP₀_rot z).mpr hz)]
        · rw [hRP_not z hz]; exact (Perm.ofSubtype_apply_of_mem σ_nP hz).symm
      map_edgeRev := fun _ ↦ rfl }
  have hstep_val : ∀ w : R.D, ((R.edgeRev * S₁) w).1 = stackStep A B w.1 := fun w ↦ by
    change M.edgeRev (S₁ w).1 = M.edgeRev (midSwap w.1); congr 1
    by_cases hw : P₀ w
    · have hw' : ¬ (¬ P₀ w) := not_not.mpr hw
      change ((Perm.ofSubtype σ_nP w).1 : StackDart n A B) = midSwap w.1
      rw [Perm.ofSubtype_apply_of_not_mem σ_nP hw', (midSwap_eq_self_iff w.1).mpr hw]
    · change ((Perm.ofSubtype σ_nP w).1 : StackDart n A B) = midSwap w.1
      rw [Perm.ofSubtype_apply_of_mem σ_nP hw]
      exact midRibbonGraph_rot_of_not_isExtOrInner A B hw
  have hpow_val : ∀ (k : ℕ) (w : R.D), (((R.edgeRev * S₁) ^ k) w).1 =
      ((stackStep A B) ^ k) w.1 := fun k w ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hL : (((R.edgeRev * S₁) ^ (k + 1)) w).1 =
          ((R.edgeRev * S₁) (((R.edgeRev * S₁) ^ k) w)).1 := by
        rw [pow_succ', Perm.mul_apply]
      have hR : (stackStep A B) (((stackStep A B) ^ k) w.1) =
          ((stackStep A B) ^ (k + 1)) w.1 := by
        rw [← Perm.mul_apply (stackStep A B) ((stackStep A B) ^ k) w.1, ← pow_succ']
      exact (hL.trans (hstep_val _)).trans ((congrArg (stackStep A B) ih).trans hR)
  have hreach_R : ∀ z : R.D, ∃ k : ℕ, P₀ (((R.edgeRev * S₁) ^ k) z) := fun z ↦ by
    obtain ⟨y₀, hy₀, hcomp⟩ := z.2
    let y : R.D := ⟨y₀, reachesExtOrInner_of_isExtOrInner hy₀⟩
    have hRy : R.componentOf z = R.componentOf y :=
      (@restrict_componentOf_iff M (ReachesExtOrInner A B) dec
        (reachesExtOrInner_rot_iff A B) (reachesExtOrInner_edgeRev_iff A B) z y).mpr hcomp
    have hcomp_iff := (contractSeam_componentOf_iff R.D R_P S₁ R.edgeRev
      P₀ hRP_not R.isPerfectMatching_edgeRev hS₁_inv hS₁_fix).2 z
    have hG : G.componentOf z = G.componentOf y :=
      show G.componentOf (isoRG.dart z) = G.componentOf (isoRG.dart y) from
        (iso_componentOf_iff isoRG z y).mp hRy
    exact hcomp_iff.mp ⟨⟨y, hy₀⟩, hG⟩
  have hcp_G₁ := isComponentPlanar_contractedSeamGraph R.D
    R_P S₁ R.edgeRev P₀ hRP_not R.isPerfectMatching_edgeRev hS₁_inv hS₁_fix
    (hcp_R.of_iso isoRG) hreach_R
  let emb : {x : R.D // P₀ x} ≃ {x : StackDart n A B // IsExtOrInner x} :=
    { toFun z := ⟨z.1.1, z.2⟩
      invFun z := ⟨⟨z.1, reachesExtOrInner_of_isExtOrInner z.2⟩, z.2⟩
      left_inv _ := rfl, right_inv _ := rfl }
  refine hcp_G₁.of_iso
    { dart := emb.trans extOrInnerEquiv
      map_rot := fun z ↦ by
        have hRPz : (R_P z.1).1 = (R.rot z.1).1 := by
          change (Perm.ofSubtype σ_P z.1).1 = _; rw [Perm.ofSubtype_apply_of_mem σ_P z.2]; rfl
        have hsub : (⟨(R_P z.1).1, ((contractedSeamGraph R.D R_P S₁ R.edgeRev P₀ hRP_not
            R.isPerfectMatching_edgeRev hS₁_inv hS₁_fix).rot z).2⟩ :
            {x : StackDart n A B // IsExtOrInner x}) =
            extOrInnerEquiv.symm (((finRotate (2 * n))⁻¹.sumCongr (A.rot.sumCongr B.rot))
              (extOrInnerEquiv ⟨z.1.1, z.2⟩)) :=
          Subtype.ext (hRPz.trans (midRibbonGraph_rot_of_isExtOrInner A B z.2))
        have happ := congrArg extOrInnerEquiv hsub
        rw [extOrInnerEquiv.apply_symm_apply] at happ
        exact happ
      map_edgeRev := fun z ↦ by
        change extOrInnerEquiv (emb (((R.edgeRev * S₁).firstReturn P₀) z)) =
          vcompEdgeRev A B (extOrInnerEquiv (emb z))
        rw [vcompEdgeRev_def, Equiv.permCongr_apply, extOrInnerEquiv.symm_apply_apply]
        congr 1; apply Subtype.ext
        have hrt : (R.edgeRev * S₁).firstReturnTime P₀ z =
            (stackStep A B).firstReturnTime IsExtOrInner (emb z) :=
          (Perm.firstReturnTime_eq_iff (R.edgeRev * S₁) P₀ z).mpr
            ⟨(stackStep A B).firstReturnTime_pos IsExtOrInner (emb z),
              by dsimp only [P₀]; rw [hpow_val]
                 exact (stackStep A B).pow_firstReturnTime_apply_prop IsExtOrInner (emb z),
              fun k hk0 hkr ↦ by
                dsimp only [P₀]; rw [hpow_val]
                exact (stackStep A B).not_prop_pow_apply_of_lt_firstReturnTime IsExtOrInner (emb z)
                  hk0 hkr⟩
        change (((R.edgeRev * S₁) ^ (R.edgeRev * S₁).firstReturnTime P₀ z) z.1).1 =
          (((stackStep A B) ^ (stackStep A B).firstReturnTime IsExtOrInner (emb z)) (emb z).1)
        rw [hrt, hpow_val]; rfl }

/-- Vertical stacking of planar pre-diagram `A` (top) onto `B` (bottom), contracting the `n`
middle boundary pairs and retaining any closed middle-seam circles in `MidCircle A B`. -/
@[expose] noncomputable def PreDiagram.vcomp {n : ℕ} (A B : PreDiagram n) : PreDiagram n where
  D := A.D ⊕ B.D
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := A.rot.sumCongr B.rot
  edgeRev := vcompEdgeRev A B
  isPerfectMatching_edgeRev := isPerfectMatching_vcompEdgeRev A B
  isolatedVertices := A.isolatedVertices ⊕ B.isolatedVertices
  fintypeIsolated := inferInstance
  decidableEqIsolated := inferInstance
  circles := (A.circles ⊕ B.circles) ⊕ MidCircle A B
  fintypeCircles := inferInstance
  decidableEqCircles := inferInstance
  isPlanar := isPlanar_vcomp A B

@[simp] theorem PreDiagram.vcomp_D {n : ℕ} (A B : PreDiagram n) :
    (A.vcomp B).D = (A.D ⊕ B.D) := by rfl
@[simp] theorem PreDiagram.vcomp_rot {n : ℕ} (A B : PreDiagram n) :
    (A.vcomp B).rot = A.rot.sumCongr B.rot := by rfl
@[simp] theorem PreDiagram.vcomp_edgeRev {n : ℕ} (A B : PreDiagram n) :
    (A.vcomp B).edgeRev = vcompEdgeRev A B := by rfl
@[simp] theorem PreDiagram.vcomp_isolatedVertices {n : ℕ} (A B : PreDiagram n) :
    (A.vcomp B).isolatedVertices = (A.isolatedVertices ⊕ B.isolatedVertices) := by rfl
@[simp] theorem PreDiagram.vcomp_circles {n : ℕ} (A B : PreDiagram n) :
    (A.vcomp B).circles = ((A.circles ⊕ B.circles) ⊕ MidCircle A B) := by rfl

end Papers.arxiv_2401_06095
