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

public import Papers.arxiv_2401_06095.StackingIso

/-!
# Associativity and Monoid Structure of Vertical Stacking on Chromatic Diagrams

This module proves associativity of vertical stacking `PreDiagram.vcomp` and establishes the
`Monoid` instance on `ChromaticDiagram n` for Ethan Yi-Heng Liu, *On the Structure and Generators
of the $n$th-order Chromatic Algebra* (`arXiv:2401.06095v1`), under standard Lean axioms.

## Main declarations

* `PreDiagram.vcompAssocIso` and `PreDiagram.vcomp_assoc`: associativity of vertical stacking.
* `instMonoidChromaticDiagram`, `ChromaticDiagram.one_def`,
  `ChromaticDiagram.one_eq_verticalIdentity`, `ChromaticDiagram.mul_def`, and
  `ChromaticDiagram.mk_mul_mk`: the monoid structure on `ChromaticDiagram n`.

## Source correspondence

* `arXiv:2401.06095v1`, Section 2.4: associativity of vertical stacking on $\mathcal{G}_n$.
* `arXiv:2401.06095v1`, Section 5 (`\label{sec:generating-set}`, Remark after
  `\label{fig:generator}`): the vertical-strand identity element in $\mathcal{G}_n$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_06095

open Equiv

/-! ### 1. Shared Component and First-Return Seam Helpers -/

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

private theorem subgroup_closure_induction_finite {α : Type*} [Finite α] (S : Set (Perm α))
    (P : Perm α → Prop) (h1 : P 1) (hmem : ∀ a ∈ S, P a)
    (hmul : ∀ a b, P a → P b → P (a * b)) {τ : Perm α} (hτ : τ ∈ Subgroup.closure S) : P τ := by
  have := Fintype.ofFinite α
  have hpow : ∀ a, P a → ∀ k : ℕ, P (a ^ k) := fun a ha k ↦ by
    induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ]; exact hmul _ _ ih ha
  refine Subgroup.closure_induction (p := fun τ _ ↦ P τ) hmem h1
    (fun _ _ _ _ ha hb ↦ hmul _ _ ha hb) (fun a _ ha ↦ ?_) hτ
  have hinv : a⁻¹ = a ^ (orderOf a - 1) := inv_eq_iff_mul_eq_one.mpr
    (by rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one])
  rw [hinv]; exact hpow a ha (orderOf a - 1)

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
  have hpow : ∀ k : ℕ, 1 ≤ k → k ≤ r → ((σ * s) ^ k) x.1 = (σ ^ k) y.1 := fun k hk1 hkr ↦ by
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

private theorem permCongr_trans_eq {α β γ : Type*} (e₁ : α ≃ β) (e₂ : β ≃ γ) (σ : Perm α) :
    (e₁.trans e₂).permCongr σ = e₂.permCongr (e₁.permCongr σ) :=
  Perm.ext fun z ↦ by simp [Equiv.permCongr_apply]

private theorem permCongr_symm_eq {α β : Type*} (e : α ≃ β) (σ : Perm α) (τ : Perm β)
    (h : e.permCongr σ = τ) : e.symm.permCongr τ = σ := by
  subst h; exact Perm.ext fun x ↦ by simp [Equiv.permCongr_apply]

private theorem iso_componentOf_iff {N₁ N₂ : PaperLib.RibbonGraph.{0}} (f : N₁.Iso N₂)
    (a b : N₁.D) :
    N₁.componentOf a = N₁.componentOf b ↔
      N₂.componentOf (f.dart a) = N₂.componentOf (f.dart b) := by
  rw [N₁.componentOf_eq_componentOf_iff, N₂.componentOf_eq_componentOf_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨f.monodromyGroupEquiv g, ?_⟩,
    fun ⟨g, hg⟩ ↦ ⟨f.monodromyGroupEquiv.symm g, f.dart.injective ?_⟩⟩
  · exact (congrArg (fun σ : Perm N₂.D ↦ σ (f.dart b))
      (f.coe_monodromyGroupEquiv_apply g)).trans (by simp [Equiv.permCongr_apply, hg])
  · have hc := congrArg (fun σ : Perm N₂.D ↦ σ (f.dart b))
      (f.coe_monodromyGroupEquiv_apply (f.monodromyGroupEquiv.symm g))
    rw [MulEquiv.apply_symm_apply] at hc
    simpa [Equiv.permCongr_apply] using hc.symm.trans hg


private theorem restrict_componentOf_iff {M : PaperLib.RibbonGraph.{0}} (Q : M.D → Prop)
    [DecidablePred Q] (hrot : ∀ d, Q (M.rot d) ↔ Q d) (hedge : ∀ d, Q (M.edgeRev d) ↔ Q d)
    {x y : (M.restrict Q hrot hedge).D} :
    (M.restrict Q hrot hedge).componentOf x = (M.restrict Q hrot hedge).componentOf y ↔
      M.componentOf x.1 = M.componentOf y.1 := by
  let R := M.restrict Q hrot hedge
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨g, hg⟩ := R.componentOf_eq_componentOf_iff.mp h; rw [← hg]
    exact subgroup_closure_induction_finite ({R.rot, R.edgeRev} : Set (Perm R.D))
      (fun τ ↦ ∀ z : R.D, M.componentOf (τ z).1 = M.componentOf z.1) (fun _ ↦ rfl)
      (fun ρ hρ z ↦ by
        rcases hρ with hρ | hρ <;> rw [hρ]
        · exact M.componentOf_rot _
        · exact M.componentOf_edgeRev _)
      (fun _ _ i₁ i₂ z ↦ (i₁ _).trans (i₂ z)) (R.monodromyGroup_def ▸ g.2) y
  · obtain ⟨g, hg⟩ := M.componentOf_eq_componentOf_iff.mp h
    have hg_mem : g.1 ∈ Subgroup.closure ({M.rot, M.edgeRev} : Set (Perm M.D)) := by
      rw [← M.monodromyGroup_def]; exact g.2
    obtain ⟨hz, hcz⟩ := subgroup_closure_induction_finite ({M.rot, M.edgeRev} : Set (Perm M.D))
      (fun τ ↦ ∀ z : R.D, ∃ hz : Q (τ z.1), R.componentOf ⟨τ z.1, hz⟩ = R.componentOf z)
      (fun z ↦ ⟨z.2, rfl⟩)
      (fun ρ hρ z ↦ by
        rcases hρ with hρ | hρ <;> rw [hρ]
        · exact ⟨(hrot z.1).mpr z.2, R.componentOf_rot z⟩
        · exact ⟨(hedge z.1).mpr z.2, R.componentOf_edgeRev z⟩)
      (fun _ _ i₁ i₂ z ↦
        let ⟨_, h₂⟩ := i₂ z; let ⟨h₁, h₁'⟩ := i₁ _
        ⟨by simpa only [Perm.mul_apply] using h₁, h₁'.trans h₂⟩)
      hg_mem y
    have heq : (⟨(g : Perm M.D) y.1, hz⟩ : R.D) = x := Subtype.ext hg
    rwa [heq] at hcz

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
    (hRP : ∀ z, ¬ P₁ z → R_P z = z) (hE : TauCeti.IsPerfectMatching E)
    (hS₁_inv : Function.Involutive S₁) (hS₁_fix : ∀ z, S₁ z = z ↔ P₁ z) :
    PaperLib.RibbonGraph.{0} where
  D := {x : X // P₁ x}
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := R_P.subtypePerm (prop_iff_of_eq_of_not R_P hRP)
  edgeRev := (E * S₁).firstReturn P₁
  isPerfectMatching_edgeRev :=
    isPerfectMatching_firstReturn_mul_involution E S₁ P₁ hE hS₁_inv hS₁_fix

private theorem contractSeam_componentOf_iff (X : Type) [Fintype X] [DecidableEq X]
    (R_P S₁ E : Perm X) (P₁ : X → Prop) [DecidablePred P₁]
    (hRP : ∀ z, ¬ P₁ z → R_P z = z) (hE : TauCeti.IsPerfectMatching E)
    (hS₁_inv : Function.Involutive S₁) (hS₁_fix : ∀ z, S₁ z = z ↔ P₁ z) :
    let G := uncontractedSeamGraph X R_P S₁ E hE
    let G₁ := contractedSeamGraph X R_P S₁ E P₁ hRP hE hS₁_inv hS₁_fix
    ∀ x y : {z : X // P₁ z}, G.componentOf x.1 = G.componentOf y.1 ↔
      G₁.componentOf x = G₁.componentOf y := by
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
    dsimp only [f]; split_ifs with h1 h2 h2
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
          fun k hk0 _ ↦ ?_⟩
        have hm := hmin (σ z) hz' (k - 1) (by omega)
        rwa [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hk0] at hm
      have hp_eq : proj (σ z) hz' = G₁.edgeRev ⟨z, hp⟩ := Subtype.ext <| by
        change (σ ^ hitTime (σ z) hz') (σ z) = (σ.firstReturn P₁ ⟨z, hp⟩).1
        rw [Perm.coe_firstReturn_apply, ← hrt, pow_succ]; rfl
      rw [hproj_P₁ z hp, hp_eq]; exact G₁.componentOf_edgeRev ⟨z, hp⟩
    · have hht : hitTime z hz = hitTime (σ z) hz' + 1 := le_antisymm
        (Nat.find_min' hz (by rw [pow_succ, Perm.mul_apply]; exact hspec (σ z) hz'))
        (by
          have hpos : 1 ≤ hitTime z hz :=
            Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hp (by have hs := hspec z hz; simpa [h0] using hs)
          have hle : Nat.find hz' ≤ hitTime z hz - 1 := Nat.find_min' hz' (by
            have hs := hspec z hz; rwa [← Nat.sub_add_cancel hpos, pow_succ, Perm.mul_apply] at hs)
          change hitTime (σ z) hz' ≤ hitTime z hz - 1 at hle; omega)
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
    let r := hitTime z hz; let m := σ.firstReturnTime P₁ (proj z hz)
    have hm1 : 1 ≤ m := σ.one_le_firstReturnTime P₁ (proj z hz)
    have hpm := σ.pow_firstReturnTime_apply_prop P₁ (proj z hz)
    rw [hS₁_pow r z (hspec z hz) m hle] at hpm
    exact hmin z hz (r - m) (by omega)
      ((hS₁_fix _).mp ((hS₁_inv _).symm.trans ((hS₁_fix _).mpr hpm)).symm)
  have hU_S₁ : ∀ z, U z → U (S₁ z) := fun z hz ↦ by
    by_cases hp : P₁ z
    · rwa [(hS₁_fix z).mpr hp]
    · have hSr : (σ ^ hitTime z hz) (proj z hz).1 = S₁ z := by
        simpa using hS₁_pow (hitTime z hz) z (hspec z hz) _ le_rfl
      have hpm := σ.pow_firstReturnTime_apply_prop P₁ (proj z hz)
      exact ⟨σ.firstReturnTime P₁ (proj z hz) - hitTime z hz,
        by rwa [← Nat.sub_add_cancel (le_of_lt (hmr_lt z hz hp)), pow_add, Perm.mul_apply, hSr]
          at hpm⟩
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
        exact σ.not_prop_pow_apply_of_lt_firstReturnTime P₁ w
          (Nat.add_pos_left (Nat.pos_of_ne_zero fun h0 ↦ hp (by
            have hsp : P₁ (S₁ z) := by simpa [h0] using hspec (S₁ z) hz'
            exact (hS₁_fix z).mp ((hS₁_inv z).symm.trans ((hS₁_fix (S₁ z)).mpr hsp)).symm)) _)
          (by omega : hitTime (S₁ z) hz' + hitTime z hz < σ.firstReturnTime P₁ w)
          (by rw [pow_add, Perm.mul_apply, hSr]; exact hspec (S₁ z) hz')
      have hp_eq : proj (S₁ z) hz' = G₁.edgeRev w := Subtype.ext <| by
        change (σ ^ hitTime (S₁ z) hz') (S₁ z) = (σ.firstReturn P₁ w).1
        rw [hht, Perm.coe_firstReturn_apply, ← hSr, ← Perm.mul_apply, ← pow_add,
          Nat.sub_add_cancel (le_of_lt hmr)]
      rw [hp_eq]; exact G₁.componentOf_edgeRev w
  have hf_comp : ∀ z₁ z₂ : X, G.componentOf z₁ = G.componentOf z₂ → f z₁ = f z₂ := by
    intro z₁ z₂ hcomp; obtain ⟨g, rfl⟩ := G.componentOf_eq_componentOf_iff.mp hcomp
    exact subgroup_closure_induction_finite ({G.rot, G.edgeRev} : Set (Perm X))
      (fun τ ↦ ∀ z : X, f (τ z) = f z) (fun _ ↦ rfl)
      (fun ρ hρ z ↦ by
        rcases hρ with hρ | hρ
        · rw [hρ]; change f (S₁ (R_P z)) = f z; rw [hf_S₁, hf_RP]
        · have hE_eq : E z = σ (S₁ z) := by change E z = E (S₁ (S₁ z)); rw [hS₁_inv]
          have hρ' : ρ = E := hρ
          rw [hρ']; change f (E z) = f z; rw [hE_eq, hf_σ, hf_S₁])
      (fun _ _ ih₁ ih₂ z ↦ (ih₁ _).trans (ih₂ z)) (G.monodromyGroup_def ▸ g.2) z₂
  have hwalk_σ : ∀ (z : X) (k : ℕ), (∀ j, 0 < j → j < k → ¬ P₁ ((σ ^ j) z)) →
      G.componentOf ((σ ^ k) z) = G.componentOf z := fun z k hmid ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      have hstep : G.componentOf (σ ((σ ^ k) z)) = G.componentOf ((σ ^ k) z) := by
        by_cases hp : P₁ ((σ ^ k) z)
        · change G.componentOf (E (S₁ ((σ ^ k) z))) = _; rw [(hS₁_fix _).mpr hp]
          exact G.componentOf_edgeRev _
        · have hrot_k : G.rot ((σ ^ k) z) = S₁ ((σ ^ k) z) := by
            change S₁ (R_P ((σ ^ k) z)) = _; rw [hRP _ hp]
          change G.componentOf (E (S₁ ((σ ^ k) z))) = _; rw [← hrot_k]
          exact (G.componentOf_edgeRev _).trans (G.componentOf_rot _)
      exact hstep.trans (ih fun j hj0 hjk ↦ hmid j hj0 (by omega))
  have hf_P₁ : ∀ x : G₁.D, f x.1 = some (G₁.componentOf x) := fun x ↦ by
    dsimp only [f]; split_ifs with hu
    · exact congrArg (some ∘ G₁.componentOf) (hproj_P₁ x.1 x.2)
    · exact (hu ⟨0, x.2⟩).elim
  intro x y
  refine ⟨fun hxy ↦ Option.some.inj
      ((hf_P₁ x).symm.trans ((hf_comp x.1 y.1 hxy).trans (hf_P₁ y))), fun hxy ↦ ?_⟩
  obtain ⟨g, rfl⟩ := G₁.componentOf_eq_componentOf_iff.mp hxy
  exact subgroup_closure_induction_finite ({G₁.rot, G₁.edgeRev} : Set (Perm G₁.D))
    (fun τ ↦ ∀ w : G₁.D, G.componentOf (τ w).1 = G.componentOf w.1) (fun _ ↦ rfl)
    (fun ρ hρ w ↦ by
      rcases hρ with hρ | hρ <;> rw [hρ]
      · have hrot_w : G.rot w.1 = R_P w.1 := (hS₁_fix _).mpr ((hRP_iff w.1).mpr w.2)
        change G.componentOf (R_P w.1) = G.componentOf w.1
        rw [← hrot_w]; exact G.componentOf_rot w.1
      · change G.componentOf ((σ.firstReturn P₁ w).1) = G.componentOf w.1
        rw [Perm.coe_firstReturn_apply σ P₁ w]
        exact hwalk_σ w.1 (σ.firstReturnTime P₁ w)
          fun j hj0 hjr ↦ σ.not_prop_pow_apply_of_lt_firstReturnTime P₁ w hj0 hjr)
    (fun _ _ ih₁ ih₂ w ↦ (ih₁ _).trans (ih₂ w)) (G₁.monodromyGroup_def ▸ g.2) y


/-! ### 2. Associativity of Vertical Stacking (`PreDiagram.vcomp_assoc`) -/

private abbrev TripleStackDart (n : ℕ) (A B C : PreDiagram n) : Type :=
  (Fin (2 * n) ⊕ A.D) ⊕ ((Fin (2 * n) ⊕ B.D) ⊕ (Fin (2 * n) ⊕ C.D))

private def tripleAssoc {n : ℕ} (A B C : PreDiagram n) :
    StackDart n A B ⊕ (Fin (2 * n) ⊕ C.D) ≃ TripleStackDart n A B C :=
  Equiv.sumAssoc _ _ _

private def triplePAB {n : ℕ} {A B C : PreDiagram n} : TripleStackDart n A B C → Prop
  | Sum.inl (Sum.inl k) => n ≤ k.val
  | Sum.inr (Sum.inl (Sum.inl k)) => k.val < n
  | _ => True

private instance instDecidableTriplePAB {n : ℕ} {A B C : PreDiagram n} :
    DecidablePred (@triplePAB n A B C)
  | Sum.inl (Sum.inl k) => inferInstanceAs (Decidable (n ≤ k.val))
  | Sum.inl (Sum.inr _) => isTrue trivial
  | Sum.inr (Sum.inl (Sum.inl k)) => inferInstanceAs (Decidable (k.val < n))
  | Sum.inr (Sum.inl (Sum.inr _)) => isTrue trivial
  | Sum.inr (Sum.inr _) => isTrue trivial

private def triplePBC {n : ℕ} {A B C : PreDiagram n} : TripleStackDart n A B C → Prop
  | Sum.inr (Sum.inl (Sum.inl k)) => n ≤ k.val
  | Sum.inr (Sum.inr (Sum.inl k)) => k.val < n
  | _ => True

private instance instDecidableTriplePBC {n : ℕ} {A B C : PreDiagram n} :
    DecidablePred (@triplePBC n A B C)
  | Sum.inl _ => isTrue trivial
  | Sum.inr (Sum.inl (Sum.inl k)) => inferInstanceAs (Decidable (n ≤ k.val))
  | Sum.inr (Sum.inl (Sum.inr _)) => isTrue trivial
  | Sum.inr (Sum.inr (Sum.inl k)) => inferInstanceAs (Decidable (k.val < n))
  | Sum.inr (Sum.inr (Sum.inr _)) => isTrue trivial

private def triplePABC {n : ℕ} {A B C : PreDiagram n} (z : TripleStackDart n A B C) : Prop :=
  triplePAB z ∧ triplePBC z

private instance instDecidableTriplePABC {n : ℕ} {A B C : PreDiagram n} :
    DecidablePred (@triplePABC n A B C) := fun z ↦
  inferInstanceAs (Decidable (triplePAB z ∧ triplePBC z))

private def tripleSwapAB {n : ℕ} (A B C : PreDiagram n) : Perm (TripleStackDart n A B C) :=
  (tripleAssoc A B C).permCongr
    ((midSwap (A := A) (B := B)).sumCongr (1 : Perm (Fin (2 * n) ⊕ C.D)))

private def tripleSwapBC {n : ℕ} (A B C : PreDiagram n) : Perm (TripleStackDart n A B C) :=
  (1 : Perm (Fin (2 * n) ⊕ A.D)).sumCongr (midSwap (A := B) (B := C))

private theorem tripleSwapAB_involutive {n : ℕ} (A B C : PreDiagram n) :
    Function.Involutive (tripleSwapAB A B C) := fun z ↦ by
  dsimp only [tripleSwapAB, Equiv.permCongr_apply]; rw [Equiv.symm_apply_apply]
  conv_rhs => rw [← (tripleAssoc A B C).apply_symm_apply z]
  congr 1; rcases (tripleAssoc A B C).symm z with x | y
  · exact congrArg Sum.inl (midSwap_involutive x)
  · rfl

private theorem tripleSwapBC_involutive {n : ℕ} (A B C : PreDiagram n) :
    Function.Involutive (tripleSwapBC A B C) := fun z ↦ by
  rcases z with x | y
  · rfl
  · exact congrArg Sum.inr (midSwap_involutive y)

private theorem tripleSwapAB_eq_self_iff {n : ℕ} (A B C : PreDiagram n)
    (z : TripleStackDart n A B C) : tripleSwapAB A B C z = z ↔ triplePAB z := by
  dsimp only [tripleSwapAB, Equiv.permCongr_apply]
  rw [← (tripleAssoc A B C).eq_symm_apply]
  rcases z with (k | d) | ((k | d) | (k | d))
  · exact Sum.inl.inj_iff.trans (midSwap_eq_self_iff (Sum.inl (Sum.inl k)))
  · exact Sum.inl.inj_iff.trans (midSwap_eq_self_iff (Sum.inl (Sum.inr d)))
  · exact Sum.inl.inj_iff.trans (midSwap_eq_self_iff (Sum.inr (Sum.inl k)))
  · exact Sum.inl.inj_iff.trans (midSwap_eq_self_iff (Sum.inr (Sum.inr d)))
  · exact ⟨fun _ ↦ trivial, fun _ ↦ rfl⟩
  · exact ⟨fun _ ↦ trivial, fun _ ↦ rfl⟩

private theorem tripleSwapBC_eq_self_iff {n : ℕ} (A B C : PreDiagram n)
    (z : TripleStackDart n A B C) : tripleSwapBC A B C z = z ↔ triplePBC z := by
  rcases z with a | ((k | d) | (k | d)) <;> dsimp only [tripleSwapBC]
  · exact ⟨fun _ ↦ trivial, fun _ ↦ rfl⟩
  · exact Sum.inr.inj_iff.trans (midSwap_eq_self_iff (Sum.inl (Sum.inl k)))
  · exact Sum.inr.inj_iff.trans (midSwap_eq_self_iff (Sum.inl (Sum.inr d)))
  · exact Sum.inr.inj_iff.trans (midSwap_eq_self_iff (Sum.inr (Sum.inl k)))
  · exact Sum.inr.inj_iff.trans (midSwap_eq_self_iff (Sum.inr (Sum.inr d)))

private theorem tripleSwapBC_eq_of_not_PAB {n : ℕ} {A B C : PreDiagram n}
    {z : TripleStackDart n A B C} (hz : ¬ triplePAB z) : tripleSwapBC A B C z = z := by
  rw [tripleSwapBC_eq_self_iff]
  rcases z with (k | d) | ((k | d) | (k | d)) <;>
    dsimp only [triplePAB] at hz <;>
    first | exact trivial | exact (hz trivial).elim | (dsimp only [triplePBC]; omega)

private theorem tripleSwapAB_eq_of_not_PBC {n : ℕ} {A B C : PreDiagram n}
    {z : TripleStackDart n A B C} (hz : ¬ triplePBC z) : tripleSwapAB A B C z = z := by
  rw [tripleSwapAB_eq_self_iff]
  rcases z with (k | d) | ((k | d) | (k | d)) <;>
    dsimp only [triplePBC] at hz <;>
    first | exact trivial | exact (hz trivial).elim | (dsimp only [triplePAB]; omega)

private theorem triplePAB_tripleSwapAB_iff {n : ℕ} (A B C : PreDiagram n)
    (z : TripleStackDart n A B C) : triplePAB (tripleSwapAB A B C z) ↔ triplePAB z := by
  rw [← tripleSwapAB_eq_self_iff, ← tripleSwapAB_eq_self_iff, tripleSwapAB_involutive, eq_comm]

private theorem tripleSwapAB_mul_tripleSwapBC {n : ℕ} (A B C : PreDiagram n) :
    tripleSwapAB A B C * tripleSwapBC A B C = tripleSwapBC A B C * tripleSwapAB A B C := by
  refine Perm.ext fun z ↦ ?_
  by_cases hz : triplePAB z
  · have hz' : triplePAB (tripleSwapBC A B C z) :=
      (prop_iff_of_eq_of_not (tripleSwapBC A B C) (fun _ h ↦ tripleSwapBC_eq_of_not_PAB h) z).mpr
        hz
    rw [Perm.mul_apply, Perm.mul_apply, (tripleSwapAB_eq_self_iff A B C z).mpr hz,
      (tripleSwapAB_eq_self_iff A B C _).mpr hz']
  · have hz' : ¬ triplePAB (tripleSwapAB A B C z) := (triplePAB_tripleSwapAB_iff A B C z).not.mpr hz
    rw [Perm.mul_apply, Perm.mul_apply, tripleSwapBC_eq_of_not_PAB hz,
      tripleSwapBC_eq_of_not_PAB hz']

private theorem tripleSwap_mul_involutive {n : ℕ} (A B C : PreDiagram n) :
    Function.Involutive (tripleSwapAB A B C * tripleSwapBC A B C) := fun z ↦ by
  have hsq : (tripleSwapAB A B C * tripleSwapBC A B C) *
      (tripleSwapAB A B C * tripleSwapBC A B C) =
      (tripleSwapAB A B C * tripleSwapAB A B C) *
      (tripleSwapBC A B C * tripleSwapBC A B C) := by
    rw [mul_assoc (tripleSwapAB A B C), ← mul_assoc (tripleSwapBC A B C),
      ← tripleSwapAB_mul_tripleSwapBC, mul_assoc (tripleSwapAB A B C), ← mul_assoc]
  have h1 := congrArg (fun τ : Perm _ ↦ τ z) hsq
  change (tripleSwapAB A B C * tripleSwapBC A B C)
      ((tripleSwapAB A B C * tripleSwapBC A B C) z) =
      tripleSwapAB A B C (tripleSwapAB A B C (tripleSwapBC A B C (tripleSwapBC A B C z))) at h1
  rw [h1, tripleSwapBC_involutive, tripleSwapAB_involutive]

private theorem tripleSwap_mul_eq_self_iff {n : ℕ} (A B C : PreDiagram n)
    (z : TripleStackDart n A B C) :
    (tripleSwapAB A B C * tripleSwapBC A B C) z = z ↔ triplePABC z := by
  rw [triplePABC, Perm.mul_apply]
  by_cases hz : triplePAB z
  · have hz' : triplePAB (tripleSwapBC A B C z) :=
      (prop_iff_of_eq_of_not (tripleSwapBC A B C) (fun _ h ↦ tripleSwapBC_eq_of_not_PAB h) z).mpr
        hz
    rw [(tripleSwapAB_eq_self_iff A B C _).mpr hz', tripleSwapBC_eq_self_iff]; simp [hz]
  · rw [tripleSwapBC_eq_of_not_PAB hz, tripleSwapAB_eq_self_iff]; simp [hz]

private def sumSubtypeLeftEquiv {α β : Type*} {p : α → Prop} {q : α ⊕ β → Prop}
    (hqL : ∀ a, q (Sum.inl a) ↔ p a) (hqR : ∀ b, q (Sum.inr b)) :
    {z : α ⊕ β // q z} ≃ {a : α // p a} ⊕ β where
  toFun
    | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, (hqL a).mp ha⟩
    | ⟨Sum.inr b, _⟩ => Sum.inr b
  invFun
    | Sum.inl a => ⟨Sum.inl a.1, (hqL a.1).mpr a.2⟩
    | Sum.inr b => ⟨Sum.inr b, hqR b⟩
  left_inv | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, _⟩ => rfl
  right_inv | Sum.inl _ => rfl | Sum.inr _ => rfl

private theorem firstReturn_sumCongr_left {α β : Type*} [Finite α] [Finite β]
    (σ : Perm α) (τ : Perm β) (p : α → Prop) [DecidablePred p]
    (q : α ⊕ β → Prop) [DecidablePred q] (hqL : ∀ a, q (Sum.inl a) ↔ p a)
    (hqR : ∀ b, q (Sum.inr b)) :
    (sumSubtypeLeftEquiv hqL hqR).permCongr ((σ.sumCongr τ).firstReturn q) =
      (σ.firstReturn p).sumCongr τ := by
  let e := sumSubtypeLeftEquiv hqL hqR
  have hpow_inl : ∀ (k : ℕ) (a : α), ((σ.sumCongr τ) ^ k) (Sum.inl a) = Sum.inl ((σ ^ k) a) :=
    fun k a ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply, ih, Perm.sumCongr_apply, Sum.map_inl,
          ← Perm.mul_apply, ← pow_succ']
  ext x; rw [Equiv.permCongr_apply]
  rcases x with ⟨a, ha⟩ | b
  · change e (((σ.sumCongr τ).firstReturn q) (e.symm (Sum.inl ⟨a, ha⟩))) =
      Sum.inl (σ.firstReturn p ⟨a, ha⟩)
    have hfr : ((σ.sumCongr τ).firstReturn q ⟨Sum.inl a, (hqL a).mpr ha⟩).1 =
        Sum.inl (σ.firstReturn p ⟨a, ha⟩).1 := by
      rw [Perm.coe_firstReturn_apply]
      refine (coe_firstReturn_eq_of_pow (σ.sumCongr τ) q ⟨Sum.inl a, (hqL a).mpr ha⟩
        (σ.firstReturnTime_pos p ⟨a, ha⟩)
        (by rw [hpow_inl, hqL]; exact σ.pow_firstReturnTime_apply_prop p ⟨a, ha⟩)
        (fun k hk0 hkr ↦ by
          rw [hpow_inl, hqL]
          exact σ.not_prop_pow_apply_of_lt_firstReturnTime p ⟨a, ha⟩ hk0 hkr)).trans
        (by rw [hpow_inl, Perm.coe_firstReturn_apply])
    exact e.eq_symm_apply.mp (Subtype.ext hfr)
  · change e (((σ.sumCongr τ).firstReturn q) (e.symm (Sum.inr b))) = Sum.inr (τ b)
    have hstep : (σ.sumCongr τ) (Sum.inr b) = Sum.inr (τ b) := by simp
    have hfr := Perm.firstReturn_apply_of_apply (σ.sumCongr τ) q
      (x := ⟨Sum.inr b, hqR b⟩) (by rw [hstep]; exact hqR (τ b))
    exact e.eq_symm_apply.mp (Subtype.ext ((congrArg Subtype.val hfr).trans hstep))

private def sumSubtypeRightEquiv {α β : Type*} {p : β → Prop} {q : α ⊕ β → Prop}
    (hqL : ∀ a, q (Sum.inl a)) (hqR : ∀ b, q (Sum.inr b) ↔ p b) :
    {z : α ⊕ β // q z} ≃ α ⊕ {b : β // p b} where
  toFun
    | ⟨Sum.inl a, _⟩ => Sum.inl a
    | ⟨Sum.inr b, hb⟩ => Sum.inr ⟨b, (hqR b).mp hb⟩
  invFun
    | Sum.inl a => ⟨Sum.inl a, hqL a⟩
    | Sum.inr b => ⟨Sum.inr b.1, (hqR b.1).mpr b.2⟩
  left_inv | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, _⟩ => rfl
  right_inv | Sum.inl _ => rfl | Sum.inr _ => rfl

private theorem firstReturn_sumCongr_right {α β : Type*} [Finite α] [Finite β]
    (σ : Perm α) (τ : Perm β) (p : β → Prop) [DecidablePred p]
    (q : α ⊕ β → Prop) [DecidablePred q] (hqL : ∀ a, q (Sum.inl a))
    (hqR : ∀ b, q (Sum.inr b) ↔ p b) :
    (sumSubtypeRightEquiv hqL hqR).permCongr ((σ.sumCongr τ).firstReturn q) =
      σ.sumCongr (τ.firstReturn p) := by
  let c : α ⊕ β ≃ β ⊕ α := Equiv.sumComm α β
  let q' : β ⊕ α → Prop := fun z ↦ q (c.symm z)
  have hq'L : ∀ b, q' (Sum.inl b) ↔ p b := hqR
  have hq'R : ∀ a, q' (Sum.inr a) := hqL
  have h1 : c.permCongr (σ.sumCongr τ) = τ.sumCongr σ := by ext x; rcases x with b | a <;> rfl
  have hfr1 := Perm.permCongr_firstReturn c (σ.sumCongr τ) q q' fun z ↦ by simp [q']
  rw [h1] at hfr1
  have hfr2 := firstReturn_sumCongr_left τ σ p q' hq'L hq'R
  let c2 : {b // p b} ⊕ α ≃ α ⊕ {b // p b} := Equiv.sumComm _ _
  have hcomp : ((c.subtypeEquiv (fun z ↦ by simp [q'])).trans
      (sumSubtypeLeftEquiv hq'L hq'R)).trans c2 = sumSubtypeRightEquiv hqL hqR := by
    ext ⟨z, hz⟩; rcases z with a | b <;> rfl
  rw [← hcomp, permCongr_trans_eq, permCongr_trans_eq, hfr1, hfr2]
  ext x; rcases x with a | ⟨b, hb⟩ <;> rfl

private def dartEquivAB {n : ℕ} (A B C : PreDiagram n) :
    {z : TripleStackDart n A B C // triplePAB z} ≃ StackDart n (A.vcomp B) C where
  toFun
    | ⟨Sum.inl (Sum.inl k), _⟩ => Sum.inl (Sum.inl k)
    | ⟨Sum.inl (Sum.inr d), _⟩ => Sum.inl (Sum.inr (Sum.inl d))
    | ⟨Sum.inr (Sum.inl (Sum.inl k)), _⟩ => Sum.inl (Sum.inl k)
    | ⟨Sum.inr (Sum.inl (Sum.inr d)), _⟩ => Sum.inl (Sum.inr (Sum.inr d))
    | ⟨Sum.inr (Sum.inr c), _⟩ => Sum.inr c
  invFun
    | Sum.inl (Sum.inl k) =>
      if hk : k.val < n then ⟨Sum.inr (Sum.inl (Sum.inl k)), hk⟩
      else ⟨Sum.inl (Sum.inl k), Nat.le_of_not_lt hk⟩
    | Sum.inl (Sum.inr (Sum.inl d)) => ⟨Sum.inl (Sum.inr d), trivial⟩
    | Sum.inl (Sum.inr (Sum.inr d)) => ⟨Sum.inr (Sum.inl (Sum.inr d)), trivial⟩
    | Sum.inr c => ⟨Sum.inr (Sum.inr c), trivial⟩
  left_inv
    | ⟨Sum.inl (Sum.inl k), hk⟩ => by dsimp only [triplePAB] at hk; simp [not_lt.mpr hk]
    | ⟨Sum.inl (Sum.inr _), _⟩ | ⟨Sum.inr (Sum.inl (Sum.inr _)), _⟩ | ⟨Sum.inr (Sum.inr _), _⟩ =>
      rfl
    | ⟨Sum.inr (Sum.inl (Sum.inl k)), hk⟩ => by dsimp only [triplePAB] at hk; simp [hk]
  right_inv
    | Sum.inl (Sum.inl _) => by dsimp only; split_ifs <;> rfl
    | Sum.inl (Sum.inr (Sum.inl _)) | Sum.inl (Sum.inr (Sum.inr _)) | Sum.inr _ => rfl

private def dartEquivBC {n : ℕ} (A B C : PreDiagram n) :
    {z : TripleStackDart n A B C // triplePBC z} ≃ StackDart n A (B.vcomp C) where
  toFun
    | ⟨Sum.inl a, _⟩ => Sum.inl a
    | ⟨Sum.inr (Sum.inl (Sum.inl k)), _⟩ => Sum.inr (Sum.inl k)
    | ⟨Sum.inr (Sum.inl (Sum.inr d)), _⟩ => Sum.inr (Sum.inr (Sum.inl d))
    | ⟨Sum.inr (Sum.inr (Sum.inl k)), _⟩ => Sum.inr (Sum.inl k)
    | ⟨Sum.inr (Sum.inr (Sum.inr d)), _⟩ => Sum.inr (Sum.inr (Sum.inr d))
  invFun
    | Sum.inl a => ⟨Sum.inl a, trivial⟩
    | Sum.inr (Sum.inl k) =>
      if hk : k.val < n then ⟨Sum.inr (Sum.inr (Sum.inl k)), hk⟩
      else ⟨Sum.inr (Sum.inl (Sum.inl k)), Nat.le_of_not_lt hk⟩
    | Sum.inr (Sum.inr (Sum.inl d)) => ⟨Sum.inr (Sum.inl (Sum.inr d)), trivial⟩
    | Sum.inr (Sum.inr (Sum.inr d)) => ⟨Sum.inr (Sum.inr (Sum.inr d)), trivial⟩
  left_inv
    | ⟨Sum.inl _, _⟩ | ⟨Sum.inr (Sum.inl (Sum.inr _)), _⟩ | ⟨Sum.inr (Sum.inr (Sum.inr _)), _⟩ =>
      rfl
    | ⟨Sum.inr (Sum.inl (Sum.inl k)), hk⟩ => by dsimp only [triplePBC] at hk; simp [not_lt.mpr hk]
    | ⟨Sum.inr (Sum.inr (Sum.inl k)), hk⟩ => by dsimp only [triplePBC] at hk; simp [hk]
  right_inv
    | Sum.inr (Sum.inl _) => by dsimp only; split_ifs <;> rfl
    | Sum.inl _ | Sum.inr (Sum.inr (Sum.inl _)) | Sum.inr (Sum.inr (Sum.inr _)) => rfl

private theorem dartEquivAB_isExtOrInner_iff {n : ℕ} (A B C : PreDiagram n)
    (z : {z : TripleStackDart n A B C // triplePAB z}) :
    IsExtOrInner (A := A.vcomp B) (B := C) (dartEquivAB A B C z) ↔ triplePABC z.1 := by
  rcases z with ⟨(k | d) | ((k | d) | (k | d)), hz⟩
  · exact ⟨fun _ ↦ ⟨hz, trivial⟩, fun h ↦ h.1⟩
  · exact ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩
  · change IsExtOrInner (A := A.vcomp B) (B := C) (Sum.inl (Sum.inl k)) ↔ k.val < n ∧ n ≤ k.val
    rw [isExtOrInner_inl_inl_iff]; have : k.val < n := hz; constructor <;> intro h <;> omega
  · exact ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩
  · exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
  · exact ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩

private theorem dartEquivBC_isExtOrInner_iff {n : ℕ} (A B C : PreDiagram n)
    (z : {z : TripleStackDart n A B C // triplePBC z}) :
    IsExtOrInner (A := A) (B := B.vcomp C) (dartEquivBC A B C z) ↔ triplePABC z.1 := by
  rcases z with ⟨(k | d) | ((k | d) | (k | d)), hz⟩
  · exact ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩
  · exact ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩
  · change IsExtOrInner (A := A) (B := B.vcomp C) (Sum.inr (Sum.inl k)) ↔ k.val < n ∧ n ≤ k.val
    rw [isExtOrInner_inr_inl_iff]; have : n ≤ k.val := hz; constructor <;> intro h <;> omega
  · exact ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩
  · exact ⟨fun _ ↦ ⟨trivial, hz⟩, fun h ↦ h.2⟩
  · exact ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩

private noncomputable def extOrInnerEquiv₃ {n : ℕ} (A B C : PreDiagram n) :
    {z : TripleStackDart n A B C // triplePABC z} ≃
      Fin (2 * n) ⊕ ((A.vcomp B).D ⊕ C.D) :=
  (Equiv.subtypeSubtypeEquivSubtype (p := triplePAB) (q := triplePABC)
    (fun {_} h ↦ h.1)).symm.trans
    (((dartEquivAB A B C).subtypeEquiv (fun z ↦ (dartEquivAB_isExtOrInner_iff A B C z).symm)).trans
      (extOrInnerEquiv (A := A.vcomp B) (B := C)))

private noncomputable def extOrInnerEquiv₃BC {n : ℕ} (A B C : PreDiagram n) :
    {z : TripleStackDart n A B C // triplePABC z} ≃
      Fin (2 * n) ⊕ (A.D ⊕ (B.vcomp C).D) :=
  (Equiv.subtypeSubtypeEquivSubtype (p := triplePBC) (q := triplePABC)
    (fun {_} h ↦ h.2)).symm.trans
    (((dartEquivBC A B C).subtypeEquiv (fun z ↦ (dartEquivBC_isExtOrInner_iff A B C z).symm)).trans
      (extOrInnerEquiv (A := A) (B := B.vcomp C)))

private theorem extOrInnerEquiv₃_BC {n : ℕ} (A B C : PreDiagram n)
    (z : {z : TripleStackDart n A B C // triplePABC z}) :
    ((Equiv.refl (Fin (2 * n))).sumCongr (Equiv.sumAssoc A.D B.D C.D))
      (extOrInnerEquiv₃ A B C z) = extOrInnerEquiv₃BC A B C z := by
  let φ := (Equiv.refl (Fin (2 * n))).sumCongr (Equiv.sumAssoc A.D B.D C.D)
  rcases z with ⟨(k | d) | ((k | d) | (k | d)), hz⟩
  · have hk : n ≤ k.val := hz.1
    change φ (extOrInnerEquiv (A := A.vcomp B) (B := C) ⟨Sum.inl (Sum.inl k), hk⟩) =
      extOrInnerEquiv (A := A) (B := B.vcomp C) ⟨Sum.inl (Sum.inl k), hk⟩
    rw [extOrInnerEquiv_inl_inl k hk, extOrInnerEquiv_inl_inl k hk]; rfl
  · let dL : (A.vcomp B).D := Sum.inl d
    change φ (extOrInnerEquiv (A := A.vcomp B) (B := C) ⟨Sum.inl (Sum.inr dL), trivial⟩) =
      extOrInnerEquiv (A := A) (B := B.vcomp C) ⟨Sum.inl (Sum.inr d), trivial⟩
    rw [extOrInnerEquiv_inl_inr dL, extOrInnerEquiv_inl_inr d]; rfl
  · have h1 : k.val < n := hz.1; have h2 : n ≤ k.val := hz.2; omega
  · let dL : (A.vcomp B).D := Sum.inr d; let dR : (B.vcomp C).D := Sum.inl d
    change φ (extOrInnerEquiv (A := A.vcomp B) (B := C) ⟨Sum.inl (Sum.inr dL), trivial⟩) =
      extOrInnerEquiv (A := A) (B := B.vcomp C) ⟨Sum.inr (Sum.inr dR), trivial⟩
    rw [extOrInnerEquiv_inl_inr dL, extOrInnerEquiv_inr_inr dR]; rfl
  · have hk : k.val < n := hz.2
    change φ (extOrInnerEquiv (A := A.vcomp B) (B := C) ⟨Sum.inr (Sum.inl k), hk⟩) =
      extOrInnerEquiv (A := A) (B := B.vcomp C) ⟨Sum.inr (Sum.inl k), hk⟩
    rw [extOrInnerEquiv_inr_inl k hk, extOrInnerEquiv_inr_inl k hk]; rfl
  · let dR : (B.vcomp C).D := Sum.inr d
    change φ (extOrInnerEquiv (A := A.vcomp B) (B := C) ⟨Sum.inr (Sum.inr d), trivial⟩) =
      extOrInnerEquiv (A := A) (B := B.vcomp C) ⟨Sum.inr (Sum.inr dR), trivial⟩
    rw [extOrInnerEquiv_inr_inr d, extOrInnerEquiv_inr_inr dR]; rfl

private noncomputable def tripleE3 {n : ℕ} (A B C : PreDiagram n) :
    Perm (TripleStackDart n A B C) :=
  A.edgeRev.sumCongr (B.edgeRev.sumCongr C.edgeRev)

private theorem isPerfectMatching_tripleE3 {n : ℕ} (A B C : PreDiagram n) :
    TauCeti.IsPerfectMatching (tripleE3 A B C) :=
  isPerfectMatching_sumCongr A.isPerfectMatching_edgeRev
    (isPerfectMatching_sumCongr B.isPerfectMatching_edgeRev C.isPerfectMatching_edgeRev)

private theorem dartEquivAB_edgeRev_step {n : ℕ} (A B C : PreDiagram n) :
    (dartEquivAB A B C).permCongr ((tripleE3 A B C * tripleSwapAB A B C).firstReturn triplePAB) =
      (vcompEdgeRev A B).sumCongr C.edgeRev := by
  classical
  let q : StackDart n A B ⊕ (Fin (2 * n) ⊕ C.D) → Prop := Sum.elim IsExtOrInner (fun _ ↦ True)
  have hqp : ∀ z, triplePAB z ↔ q ((tripleAssoc A B C).symm z) := fun z ↦ by
    rcases z with (k | d) | ((k | d) | (k | d)) <;> rfl
  have hconj_step : (tripleAssoc A B C).symm.permCongr (tripleE3 A B C * tripleSwapAB A B C) =
      (stackStep A B).sumCongr C.edgeRev := by
    have h1 : (tripleAssoc A B C).symm.permCongr (tripleE3 A B C) =
        (A.edgeRev.sumCongr B.edgeRev).sumCongr C.edgeRev := by
      ext x; rcases x with (a | b) | c <;> rfl
    have h2 : (tripleAssoc A B C).symm.permCongr (tripleSwapAB A B C) =
        (midSwap (A := A) (B := B)).sumCongr (1 : Perm (Fin (2 * n) ⊕ C.D)) :=
      permCongr_symm_eq (tripleAssoc A B C) _ _ rfl
    rw [Equiv.permCongr_mul, h1, h2, stackStep_def]
    ext x; rcases x with a | c <;> simp
  have hfr1 := Perm.permCongr_firstReturn (tripleAssoc A B C).symm
    (tripleE3 A B C * tripleSwapAB A B C) triplePAB q hqp
  rw [hconj_step] at hfr1
  let e_all := (sumSubtypeLeftEquiv (p := IsExtOrInner) (q := q)
    (fun _ ↦ Iff.rfl) (fun _ ↦ trivial)).trans
    (extOrInnerEquiv.sumCongr (Equiv.refl (Fin (2 * n) ⊕ C.D)))
  have hfr3 : e_all.permCongr (((stackStep A B).sumCongr C.edgeRev).firstReturn q) =
      (vcompEdgeRev A B).sumCongr C.edgeRev := by
    have hfrL := firstReturn_sumCongr_left (stackStep A B) C.edgeRev IsExtOrInner q
      (fun _ ↦ Iff.rfl) (fun _ ↦ trivial)
    dsimp only [e_all]; rw [permCongr_trans_eq, hfrL, vcompEdgeRev_def]
    ext x; rcases x with x | x <;> simp [Equiv.permCongr_apply]
  let e_tot := ((tripleAssoc A B C).symm.subtypeEquiv hqp).trans e_all
  have hmap : ∀ z : {z : TripleStackDart n A B C // triplePAB z},
      (dartEquivAB A B C z : (Fin (2 * n) ⊕ (A.D ⊕ B.D)) ⊕ (Fin (2 * n) ⊕ C.D)) = e_tot z := by
    rintro ⟨(k | d) | ((k | d) | (k | d)), hz⟩
    · change Sum.inl (Sum.inl k) = Sum.inl (extOrInnerEquiv ⟨Sum.inl (Sum.inl k), hz⟩)
      rw [extOrInnerEquiv_inl_inl k hz]
    · change Sum.inl (Sum.inr (Sum.inl d)) =
        Sum.inl (extOrInnerEquiv ⟨Sum.inl (Sum.inr d), trivial⟩)
      rw [extOrInnerEquiv_inl_inr d]
    · change Sum.inl (Sum.inl k) = Sum.inl (extOrInnerEquiv ⟨Sum.inr (Sum.inl k), hz⟩)
      rw [extOrInnerEquiv_inr_inl k hz]
    · change Sum.inl (Sum.inr (Sum.inr d)) =
        Sum.inl (extOrInnerEquiv ⟨Sum.inr (Sum.inr d), trivial⟩)
      rw [extOrInnerEquiv_inr_inr d]
    · rfl
    · rfl
  ext x
  let y : (Fin (2 * n) ⊕ (A.D ⊕ B.D)) ⊕ (Fin (2 * n) ⊕ C.D) := x
  have hsymm : (dartEquivAB A B C).symm x = e_tot.symm y := (dartEquivAB A B C).injective <| by
    rw [Equiv.apply_symm_apply]
    exact ((hmap (e_tot.symm y)).trans (Equiv.apply_symm_apply e_tot y)).symm
  change (dartEquivAB A B C (((tripleE3 A B C * tripleSwapAB A B C).firstReturn triplePAB)
    ((dartEquivAB A B C).symm x)) : (Fin (2 * n) ⊕ (A.D ⊕ B.D)) ⊕ (Fin (2 * n) ⊕ C.D)) =
    ((vcompEdgeRev A B).sumCongr C.edgeRev) y
  rw [hsymm, hmap, ← hfr3, ← Equiv.permCongr_apply]
  dsimp only [e_tot]; rw [permCongr_trans_eq, hfr1]

private theorem dartEquivAB_swapBC {n : ℕ} (A B C : PreDiagram n) :
    (dartEquivAB A B C).permCongr ((tripleSwapBC A B C).subtypePerm
      (prop_iff_of_eq_of_not (tripleSwapBC A B C) (fun _ h ↦ tripleSwapBC_eq_of_not_PAB h))) =
      midSwap (A := A.vcomp B) (B := C) := by
  let pBC := prop_iff_of_eq_of_not (tripleSwapBC A B C) (fun _ h ↦ tripleSwapBC_eq_of_not_PAB h)
  ext x; rw [Equiv.permCongr_apply]
  rcases x with (k | (dA | dB)) | (k | d)
  · by_cases hk : k.val < n
    · have hsymm : (dartEquivAB A B C).symm (Sum.inl (Sum.inl k)) =
          ⟨Sum.inr (Sum.inl (Sum.inl k)), hk⟩ :=
        dite_eq_left_of_eq_true (eq_true hk)
      have hsw : (tripleSwapBC A B C).subtypePerm pBC ⟨Sum.inr (Sum.inl (Sum.inl k)), hk⟩ =
          ⟨Sum.inr (Sum.inr (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩)), trivial⟩ :=
        Subtype.ext (congrArg Sum.inr (midSwap_inl_inl_of_lt (A := B) (B := C) hk))
      rw [hsymm, hsw, midSwap_inl_inl_of_lt hk]; rfl
    · have hle : n ≤ k.val := Nat.le_of_not_lt hk
      have hsymm : (dartEquivAB A B C).symm (Sum.inl (Sum.inl k)) =
          ⟨Sum.inl (Sum.inl k), hle⟩ :=
        dite_eq_right_of_eq_false (eq_false hk)
      rw [hsymm, midSwap_inl_inl_of_le hle]; rfl
  · rw [midSwap_inl_inr (A := A.vcomp B) (B := C) (Sum.inl dA)]; rfl
  · have hsw : (tripleSwapBC A B C).subtypePerm pBC ⟨Sum.inr (Sum.inl (Sum.inr dB)), trivial⟩ =
        ⟨Sum.inr (Sum.inl (Sum.inr dB)), trivial⟩ :=
      Subtype.ext (congrArg Sum.inr (midSwap_inl_inr (A := B) (B := C) dB))
    change dartEquivAB A B C ((tripleSwapBC A B C).subtypePerm pBC
      ⟨Sum.inr (Sum.inl (Sum.inr dB)), trivial⟩) = _
    rw [hsw, midSwap_inl_inr (A := A.vcomp B) (B := C) (Sum.inr dB)]; rfl
  · by_cases hk : n ≤ k.val
    · rw [midSwap_inr_inl_of_le hk]
      have hsw : (tripleSwapBC A B C).subtypePerm pBC
          ((dartEquivAB A B C).symm (Sum.inr (Sum.inl k))) =
          ⟨Sum.inr (Sum.inl (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩)),
            by dsimp only [triplePAB]; omega⟩ :=
        Subtype.ext (congrArg Sum.inr (midSwap_inr_inl_of_le (A := B) (B := C) hk))
      rw [hsw]; rfl
    · have hlt : k.val < n := Nat.lt_of_not_le hk
      rw [midSwap_inr_inl_of_lt hlt]
      have hsw : (tripleSwapBC A B C).subtypePerm pBC
          ((dartEquivAB A B C).symm (Sum.inr (Sum.inl k))) =
          ⟨Sum.inr (Sum.inr (Sum.inl k)), trivial⟩ :=
        Subtype.ext (congrArg Sum.inr (midSwap_inr_inl_of_lt (A := B) (B := C) hlt))
      rw [hsw]; rfl
  · have hsw : (tripleSwapBC A B C).subtypePerm pBC ⟨Sum.inr (Sum.inr (Sum.inr d)), trivial⟩ =
        ⟨Sum.inr (Sum.inr (Sum.inr d)), trivial⟩ :=
      Subtype.ext (congrArg Sum.inr (midSwap_inr_inr (A := B) (B := C) d))
    change dartEquivAB A B C ((tripleSwapBC A B C).subtypePerm pBC
      ⟨Sum.inr (Sum.inr (Sum.inr d)), trivial⟩) = _
    rw [hsw, midSwap_inr_inr d]; rfl

private theorem dartEquivBC_edgeRev_step {n : ℕ} (A B C : PreDiagram n) :
    (dartEquivBC A B C).permCongr ((tripleE3 A B C * tripleSwapBC A B C).firstReturn triplePBC) =
      A.edgeRev.sumCongr (vcompEdgeRev B C) := by
  classical
  let toBC : TripleStackDart n A B C ≃ (Fin (2 * n) ⊕ A.D) ⊕ StackDart n B C :=
    { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let q : (Fin (2 * n) ⊕ A.D) ⊕ StackDart n B C → Prop := Sum.elim (fun _ ↦ True) IsExtOrInner
  have hqp : ∀ z, triplePBC z ↔ q (toBC z) := fun z ↦ by
    rcases z with (k | d) | ((k | d) | (k | d)) <;> rfl
  have hstep : toBC.permCongr (tripleE3 A B C * tripleSwapBC A B C) =
      A.edgeRev.sumCongr (stackStep B C) := by
    ext z; rcases z with a | b <;> simp [toBC, tripleE3, tripleSwapBC, stackStep_def]
  have hfr1 := Perm.permCongr_firstReturn toBC (tripleE3 A B C * tripleSwapBC A B C) triplePBC q hqp
  rw [hstep] at hfr1
  let e_all := (sumSubtypeRightEquiv (p := IsExtOrInner) (q := q)
    (fun _ ↦ trivial) (fun _ ↦ Iff.rfl)).trans
    ((Equiv.refl (Fin (2 * n) ⊕ A.D)).sumCongr (extOrInnerEquiv (A := B) (B := C)))
  have hfr3 : e_all.permCongr ((A.edgeRev.sumCongr (stackStep B C)).firstReturn q) =
      A.edgeRev.sumCongr (vcompEdgeRev B C) := by
    have hfrR := firstReturn_sumCongr_right A.edgeRev (stackStep B C) IsExtOrInner q
      (fun _ ↦ trivial) (fun _ ↦ Iff.rfl)
    dsimp only [e_all]; rw [permCongr_trans_eq, hfrR, vcompEdgeRev_def]
    ext x; rcases x with x | x <;> simp [Equiv.permCongr_apply]
  let e_tot := (toBC.subtypeEquiv hqp).trans e_all
  have hmap : ∀ z : {z : TripleStackDart n A B C // triplePBC z},
      (dartEquivBC A B C z : (Fin (2 * n) ⊕ A.D) ⊕ (Fin (2 * n) ⊕ (B.D ⊕ C.D))) = e_tot z := by
    rintro ⟨(k | d) | ((k | d) | (k | d)), hz⟩
    · rfl
    · rfl
    · change Sum.inr (Sum.inl k) = Sum.inr (extOrInnerEquiv ⟨Sum.inl (Sum.inl k), hz⟩)
      rw [extOrInnerEquiv_inl_inl k hz]
    · change Sum.inr (Sum.inr (Sum.inl d)) =
        Sum.inr (extOrInnerEquiv ⟨Sum.inl (Sum.inr d), trivial⟩)
      rw [extOrInnerEquiv_inl_inr d]
    · change Sum.inr (Sum.inl k) = Sum.inr (extOrInnerEquiv ⟨Sum.inr (Sum.inl k), hz⟩)
      rw [extOrInnerEquiv_inr_inl k hz]
    · change Sum.inr (Sum.inr (Sum.inr d)) =
        Sum.inr (extOrInnerEquiv ⟨Sum.inr (Sum.inr d), trivial⟩)
      rw [extOrInnerEquiv_inr_inr d]
  ext x
  let y : (Fin (2 * n) ⊕ A.D) ⊕ (Fin (2 * n) ⊕ (B.D ⊕ C.D)) := x
  have hsymm : (dartEquivBC A B C).symm x = e_tot.symm y := (dartEquivBC A B C).injective <| by
    rw [Equiv.apply_symm_apply]
    exact ((hmap (e_tot.symm y)).trans (Equiv.apply_symm_apply e_tot y)).symm
  change (dartEquivBC A B C (((tripleE3 A B C * tripleSwapBC A B C).firstReturn triplePBC)
    ((dartEquivBC A B C).symm x)) : (Fin (2 * n) ⊕ A.D) ⊕ (Fin (2 * n) ⊕ (B.D ⊕ C.D))) =
    (A.edgeRev.sumCongr (vcompEdgeRev B C)) y
  rw [hsymm, hmap, ← hfr3, ← Equiv.permCongr_apply]
  dsimp only [e_tot]; rw [permCongr_trans_eq, hfr1]

private theorem dartEquivBC_swapAB {n : ℕ} (A B C : PreDiagram n) :
    (dartEquivBC A B C).permCongr ((tripleSwapAB A B C).subtypePerm
      (prop_iff_of_eq_of_not (tripleSwapAB A B C) (fun _ h ↦ tripleSwapAB_eq_of_not_PBC h))) =
      midSwap (A := A) (B := B.vcomp C) := by
  let pAB := prop_iff_of_eq_of_not (tripleSwapAB A B C) (fun _ h ↦ tripleSwapAB_eq_of_not_PBC h)
  ext x; rw [Equiv.permCongr_apply]
  rcases x with (k | d) | (k | (dB | dC))
  · by_cases hk : k.val < n
    · rw [midSwap_inl_inl_of_lt hk]
      have hsw : (tripleSwapAB A B C).subtypePerm pAB ⟨Sum.inl (Sum.inl k), trivial⟩ =
          ⟨Sum.inr (Sum.inl (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩)),
            by dsimp only [triplePBC]; omega⟩ := Subtype.ext (by
        change tripleAssoc A B C (Sum.inl (midSwap (Sum.inl (Sum.inl k)))) = _
        rw [midSwap_inl_inl_of_lt hk]; rfl)
      change dartEquivBC A B C ((tripleSwapAB A B C).subtypePerm pAB
        ⟨Sum.inl (Sum.inl k), trivial⟩) = _; rw [hsw]; rfl
    · have hle : n ≤ k.val := Nat.le_of_not_lt hk
      rw [midSwap_inl_inl_of_le hle]
      have hsw : (tripleSwapAB A B C).subtypePerm pAB ⟨Sum.inl (Sum.inl k), trivial⟩ =
          ⟨Sum.inl (Sum.inl k), trivial⟩ :=
        Subtype.ext ((tripleSwapAB_eq_self_iff A B C (Sum.inl (Sum.inl k))).mpr hle)
      change dartEquivBC A B C ((tripleSwapAB A B C).subtypePerm pAB
        ⟨Sum.inl (Sum.inl k), trivial⟩) = _; rw [hsw]; rfl
  · rw [midSwap_inl_inr d]
    have hsw : (tripleSwapAB A B C).subtypePerm pAB ⟨Sum.inl (Sum.inr d), trivial⟩ =
        ⟨Sum.inl (Sum.inr d), trivial⟩ :=
      Subtype.ext ((tripleSwapAB_eq_self_iff A B C (Sum.inl (Sum.inr d))).mpr trivial)
    change dartEquivBC A B C ((tripleSwapAB A B C).subtypePerm pAB
      ⟨Sum.inl (Sum.inr d), trivial⟩) = _; rw [hsw]; rfl
  · by_cases hk : n ≤ k.val
    · have hsymm : (dartEquivBC A B C).symm (Sum.inr (Sum.inl k)) =
          ⟨Sum.inr (Sum.inl (Sum.inl k)), hk⟩ :=
        dite_eq_right_of_eq_false (eq_false (not_lt.mpr hk))
      have hsw : (tripleSwapAB A B C).subtypePerm pAB ⟨Sum.inr (Sum.inl (Sum.inl k)), hk⟩ =
          ⟨Sum.inl (Sum.inl ⟨2 * n - 1 - k.val, by omega⟩), trivial⟩ := Subtype.ext (by
        change tripleAssoc A B C (Sum.inl (midSwap (Sum.inr (Sum.inl k)))) = _
        rw [midSwap_inr_inl_of_le hk]; rfl)
      rw [hsymm, hsw, midSwap_inr_inl_of_le hk]; rfl
    · have hlt : k.val < n := Nat.lt_of_not_le hk
      have hsymm : (dartEquivBC A B C).symm (Sum.inr (Sum.inl k)) =
          ⟨Sum.inr (Sum.inr (Sum.inl k)), hlt⟩ :=
        dite_eq_left_of_eq_true (eq_true hlt)
      have hsw : (tripleSwapAB A B C).subtypePerm pAB ⟨Sum.inr (Sum.inr (Sum.inl k)), hlt⟩ =
          ⟨Sum.inr (Sum.inr (Sum.inl k)), hlt⟩ :=
        Subtype.ext ((tripleSwapAB_eq_self_iff A B C (Sum.inr (Sum.inr (Sum.inl k)))).mpr trivial)
      rw [hsymm, hsw, midSwap_inr_inl_of_lt hlt]; rfl
  · rw [midSwap_inr_inr (A := A) (B := B.vcomp C) (Sum.inl dB)]
    have hsw : (tripleSwapAB A B C).subtypePerm pAB ⟨Sum.inr (Sum.inl (Sum.inr dB)), trivial⟩ =
        ⟨Sum.inr (Sum.inl (Sum.inr dB)), trivial⟩ :=
      Subtype.ext ((tripleSwapAB_eq_self_iff A B C (Sum.inr (Sum.inl (Sum.inr dB)))).mpr trivial)
    change dartEquivBC A B C ((tripleSwapAB A B C).subtypePerm pAB
      ⟨Sum.inr (Sum.inl (Sum.inr dB)), trivial⟩) = Sum.inr (Sum.inr (Sum.inl dB)); rw [hsw]; rfl
  · rw [midSwap_inr_inr (A := A) (B := B.vcomp C) (Sum.inr dC)]; rfl

private noncomputable def tripleExtRot {n : ℕ} (A B C : PreDiagram n) :
    Perm (TripleStackDart n A B C) :=
  Perm.ofSubtype ((extOrInnerEquiv₃ A B C).symm.permCongr
    ((finRotate (2 * n))⁻¹.sumCongr ((A.vcomp B).rot.sumCongr C.rot)))

private noncomputable def tripleR_AB {n : ℕ} (A B C : PreDiagram n) :
    Perm (TripleStackDart n A B C) :=
  tripleSwapBC A B C * tripleExtRot A B C

private noncomputable def tripleR_BC {n : ℕ} (A B C : PreDiagram n) :
    Perm (TripleStackDart n A B C) :=
  tripleSwapAB A B C * tripleExtRot A B C

private noncomputable def midRibbonGraph3 {n : ℕ} (A B C : PreDiagram n) :
    PaperLib.RibbonGraph.{0} where
  D := TripleStackDart n A B C
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := (tripleSwapAB A B C * tripleSwapBC A B C) * tripleExtRot A B C
  edgeRev := tripleE3 A B C
  isPerfectMatching_edgeRev := isPerfectMatching_tripleE3 A B C

private theorem midRibbonGraph3_rot_of_not_PABC {n : ℕ} (A B C : PreDiagram n)
    {z : TripleStackDart n A B C} (hz : ¬ triplePABC z) :
    (midRibbonGraph3 A B C).rot z = (tripleSwapAB A B C * tripleSwapBC A B C) z := by
  change ((tripleSwapAB A B C * tripleSwapBC A B C) * tripleExtRot A B C) z = _
  rw [Perm.mul_apply, tripleExtRot, Perm.ofSubtype_apply_of_not_mem _ hz]

private theorem tripleR_AB_not_PAB {n : ℕ} (A B C : PreDiagram n)
    (z : TripleStackDart n A B C) (hz : ¬ triplePAB z) : tripleR_AB A B C z = z := by
  rw [tripleR_AB, Perm.mul_apply, tripleExtRot,
    Perm.ofSubtype_apply_of_not_mem _ (fun h ↦ hz h.1), tripleSwapBC_eq_of_not_PAB hz]

private theorem tripleR_BC_not_PBC {n : ℕ} (A B C : PreDiagram n)
    (z : TripleStackDart n A B C) (hz : ¬ triplePBC z) : tripleR_BC A B C z = z := by
  rw [tripleR_BC, Perm.mul_apply, tripleExtRot,
    Perm.ofSubtype_apply_of_not_mem _ (fun h ↦ hz h.2), tripleSwapAB_eq_of_not_PBC hz]

private noncomputable def contractedAB_iso_mid {n : ℕ} (A B C : PreDiagram n) :
    (contractedSeamGraph (TripleStackDart n A B C) (tripleR_AB A B C) (tripleSwapAB A B C)
      (tripleE3 A B C) triplePAB (tripleR_AB_not_PAB A B C) (isPerfectMatching_tripleE3 A B C)
      (tripleSwapAB_involutive A B C) (tripleSwapAB_eq_self_iff A B C)).Iso
      (midRibbonGraph (A.vcomp B) C) where
  dart := dartEquivAB A B C
  map_rot z := by
    let z' : {u // triplePAB u} := z
    change dartEquivAB A B C ⟨tripleR_AB A B C z'.1, _⟩ =
      (midRibbonGraph (A.vcomp B) C).rot (dartEquivAB A B C z')
    by_cases habc : triplePABC z'.1
    · have hex : IsExtOrInner (A := A.vcomp B) (B := C) (dartEquivAB A B C z') :=
        (dartEquivAB_isExtOrInner_iff A B C z').mpr habc
      rw [midRibbonGraph_rot_of_isExtOrInner (A.vcomp B) C hex]
      let w := ((finRotate (2 * n))⁻¹.sumCongr ((A.vcomp B).rot.sumCongr C.rot))
        (extOrInnerEquiv₃ A B C ⟨z'.1, habc⟩)
      let y := (extOrInnerEquiv₃ A B C).symm w
      have hR : tripleR_AB A B C z'.1 = y.1 := by
        rw [tripleR_AB, Perm.mul_apply, tripleExtRot, Perm.ofSubtype_apply_of_mem _ habc,
          Equiv.permCongr_apply, Equiv.symm_symm, (tripleSwapBC_eq_self_iff A B C _).mpr y.2.2]
      have hy_eq : dartEquivAB A B C ⟨y.1, y.2.1⟩ = (extOrInnerEquiv.symm w).1 := by
        have h := congrArg (extOrInnerEquiv (A := A.vcomp B) (B := C)).symm
          (show extOrInnerEquiv₃ A B C y = w from Equiv.apply_symm_apply _ w)
        dsimp only [extOrInnerEquiv₃, Equiv.trans_apply, Equiv.subtypeEquiv_apply] at h
        rw [Equiv.symm_apply_apply] at h; exact congrArg Subtype.val h
      refine (congrArg (fun u ↦ (dartEquivAB A B C u : StackDart n (A.vcomp B) C))
        (Subtype.ext hR : (⟨tripleR_AB A B C z'.1, _⟩ : {u // triplePAB u}) =
          ⟨y.1, y.2.1⟩)).trans ?_
      rw [hy_eq]; rfl
    · have hnot : ¬ IsExtOrInner (A := A.vcomp B) (B := C) (dartEquivAB A B C z') :=
        (dartEquivAB_isExtOrInner_iff A B C z').not.mpr habc
      rw [midRibbonGraph_rot_of_not_isExtOrInner (A.vcomp B) C hnot]
      have hR : tripleR_AB A B C z'.1 = tripleSwapBC A B C z'.1 := by
        rw [tripleR_AB, Perm.mul_apply, tripleExtRot, Perm.ofSubtype_apply_of_not_mem _ habc]
      have hsw := congrArg (fun τ : Perm (StackDart n (A.vcomp B) C) ↦ τ (dartEquivAB A B C z'))
        (dartEquivAB_swapBC A B C)
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hsw
      exact (congrArg (dartEquivAB A B C) (Subtype.ext hR)).trans hsw
  map_edgeRev z := by
    let z' : {u // triplePAB u} := z
    have h1 := congrArg (fun τ : Perm (StackDart n (A.vcomp B) C) ↦ τ (dartEquivAB A B C z'))
      (dartEquivAB_edgeRev_step A B C)
    rwa [Equiv.permCongr_apply, Equiv.symm_apply_apply] at h1

private noncomputable def contractedBC_iso_mid {n : ℕ} (A B C : PreDiagram n) :
    (contractedSeamGraph (TripleStackDart n A B C) (tripleR_BC A B C) (tripleSwapBC A B C)
      (tripleE3 A B C) triplePBC (tripleR_BC_not_PBC A B C) (isPerfectMatching_tripleE3 A B C)
      (tripleSwapBC_involutive A B C) (tripleSwapBC_eq_self_iff A B C)).Iso
      (midRibbonGraph A (B.vcomp C)) where
  dart := dartEquivBC A B C
  map_rot z := by
    let z' : {u // triplePBC u} := z
    change dartEquivBC A B C ⟨tripleR_BC A B C z'.1, _⟩ =
      (midRibbonGraph A (B.vcomp C)).rot (dartEquivBC A B C z')
    by_cases habc : triplePABC z'.1
    · have hex : IsExtOrInner (A := A) (B := B.vcomp C) (dartEquivBC A B C z') :=
        (dartEquivBC_isExtOrInner_iff A B C z').mpr habc
      rw [midRibbonGraph_rot_of_isExtOrInner A (B.vcomp C) hex]
      let w := ((finRotate (2 * n))⁻¹.sumCongr ((A.vcomp B).rot.sumCongr C.rot))
        (extOrInnerEquiv₃ A B C ⟨z'.1, habc⟩)
      let y := (extOrInnerEquiv₃ A B C).symm w
      have hR : tripleR_BC A B C z'.1 = y.1 := by
        rw [tripleR_BC, Perm.mul_apply, tripleExtRot, Perm.ofSubtype_apply_of_mem _ habc,
          Equiv.permCongr_apply, Equiv.symm_symm, (tripleSwapAB_eq_self_iff A B C _).mpr y.2.1]
      have hy_eq : dartEquivBC A B C ⟨y.1, y.2.2⟩ =
          (extOrInnerEquiv.symm (((Equiv.refl (Fin (2 * n))).sumCongr
            (Equiv.sumAssoc A.D B.D C.D)) w)).1 := by
        have h := extOrInnerEquiv₃_BC A B C y; rw [Equiv.apply_symm_apply] at h
        have h' := congrArg (extOrInnerEquiv (A := A) (B := B.vcomp C)).symm h
        dsimp only [extOrInnerEquiv₃BC, Equiv.trans_apply, Equiv.subtypeEquiv_apply] at h'
        rw [Equiv.symm_apply_apply] at h'; exact (congrArg Subtype.val h').symm
      have hw_eq : ((Equiv.refl (Fin (2 * n))).sumCongr (Equiv.sumAssoc A.D B.D C.D)) w =
          ((finRotate (2 * n))⁻¹.sumCongr (A.rot.sumCongr (B.vcomp C).rot))
            (extOrInnerEquiv ⟨dartEquivBC A B C z', hex⟩) := by
        change ((Equiv.refl (Fin (2 * n))).sumCongr (Equiv.sumAssoc A.D B.D C.D)) w =
          ((finRotate (2 * n))⁻¹.sumCongr (A.rot.sumCongr (B.vcomp C).rot))
            (extOrInnerEquiv₃BC A B C ⟨z'.1, habc⟩)
        rw [← extOrInnerEquiv₃_BC A B C ⟨z'.1, habc⟩]; dsimp only [w]
        rcases extOrInnerEquiv₃ A B C ⟨z'.1, habc⟩ with k | ((dA | dB) | dC) <;> rfl
      refine (congrArg (fun u ↦ (dartEquivBC A B C u : StackDart n A (B.vcomp C)))
        (Subtype.ext hR : (⟨tripleR_BC A B C z'.1, _⟩ : {u // triplePBC u}) =
          ⟨y.1, y.2.2⟩)).trans ?_
      rw [hy_eq, hw_eq]
    · have hnot : ¬ IsExtOrInner (A := A) (B := B.vcomp C) (dartEquivBC A B C z') :=
        (dartEquivBC_isExtOrInner_iff A B C z').not.mpr habc
      rw [midRibbonGraph_rot_of_not_isExtOrInner A (B.vcomp C) hnot]
      have hR : tripleR_BC A B C z'.1 = tripleSwapAB A B C z'.1 := by
        rw [tripleR_BC, Perm.mul_apply, tripleExtRot, Perm.ofSubtype_apply_of_not_mem _ habc]
      have hsw := congrArg (fun τ : Perm (StackDart n A (B.vcomp C)) ↦ τ (dartEquivBC A B C z'))
        (dartEquivBC_swapAB A B C)
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hsw
      exact (congrArg (dartEquivBC A B C) (Subtype.ext hR)).trans hsw
  map_edgeRev z := by
    let z' : {u // triplePBC u} := z
    have h1 := congrArg (fun τ : Perm (StackDart n A (B.vcomp C)) ↦ τ (dartEquivBC A B C z'))
      (dartEquivBC_edgeRev_step A B C)
    rwa [Equiv.permCongr_apply, Equiv.symm_apply_apply] at h1

private noncomputable def midCircleSubEquiv {M M3 : PaperLib.RibbonGraph.{0}}
    (IsExt : M.D → Prop) (ReachesM : M.D → Prop)
    (decNot : DecidablePred (fun w ↦ ¬ ReachesM w))
    (hReachesM : ∀ w, ReachesM w ↔ ∃ y, IsExt y ∧ M.componentOf w = M.componentOf y)
    (P : M3.D → Prop) (ι : M.D → M3.D) (hι : Function.Injective ι)
    (hP_ι : ∀ w, P (ι w) ↔ IsExt w) (hsurj : ∀ z, ¬ P z → ∃ w, ¬ IsExt w ∧ ι w = z)
    (hrot : ∀ w, ¬ IsExt w → M3.rot (ι w) = ι (M.rot w))
    (hedge : ∀ w, M3.edgeRev (ι w) = ι (M.edgeRev w))
    (hrm_rot : ∀ w, (¬ ReachesM w) ↔ (¬ ReachesM (M.rot w)))
    (hrm_edge : ∀ w, (¬ ReachesM w) ↔ (¬ ReachesM (M.edgeRev w))) :
    (@PaperLib.RibbonGraph.restrict M (fun w ↦ ¬ ReachesM w) decNot
      (fun w ↦ (hrm_rot w).symm) (fun w ↦ (hrm_edge w).symm)).ConnectedComponent ≃
      {c : M3.ConnectedComponent // ¬ ∃ z : M3.D, P z ∧ M3.componentOf z = c} := by
  classical
  let R := @PaperLib.RibbonGraph.restrict M (fun w ↦ ¬ ReachesM w) decNot
    (fun w ↦ (hrm_rot w).symm) (fun w ↦ (hrm_edge w).symm)
  let reachesP : M3.D → Prop := fun z ↦ ∃ u, P u ∧ M3.componentOf z = M3.componentOf u
  have hM_mono : ∀ τ ∈ M.monodromyGroup, ∀ w : M.D, ¬ reachesP (ι w) →
      ¬ reachesP (ι (τ w)) ∧ M3.componentOf (ι (τ w)) = M3.componentOf (ι w) := fun τ hτ ↦
    subgroup_closure_induction_finite ({M.rot, M.edgeRev} : Set (Perm M.D))
      (fun τ ↦ ∀ w : M.D, ¬ reachesP (ι w) →
        ¬ reachesP (ι (τ w)) ∧ M3.componentOf (ι (τ w)) = M3.componentOf (ι w))
      (fun _ hw ↦ ⟨hw, rfl⟩)
      (fun ρ hρ w hw ↦ by
        have hnot : ¬ IsExt w := fun h ↦ hw ⟨ι w, (hP_ι w).mpr h, rfl⟩
        rcases hρ with hρ | hρ <;> rw [hρ]
        · have hc : M3.componentOf (ι (M.rot w)) = M3.componentOf (ι w) := by
            rw [← hrot w hnot]; exact M3.componentOf_rot _
          exact ⟨fun ⟨u, hu, hcu⟩ ↦ hw ⟨u, hu, hc.symm.trans hcu⟩, hc⟩
        · have hc : M3.componentOf (ι (M.edgeRev w)) = M3.componentOf (ι w) := by
            rw [← hedge w]; exact M3.componentOf_edgeRev _
          exact ⟨fun ⟨u, hu, hcu⟩ ↦ hw ⟨u, hu, hc.symm.trans hcu⟩, hc⟩)
      (fun _ _ ih₁ ih₂ w hw ↦
        let ⟨h2, hc2⟩ := ih₂ w hw; let ⟨h1, hc1⟩ := ih₁ _ h2; ⟨h1, hc1.trans hc2⟩)
      (M.monodromyGroup_def ▸ hτ)
  have hM3_mono : ∀ τ ∈ M3.monodromyGroup, ∀ w : M.D, ¬ ReachesM w →
      ∃ w' : M.D, ¬ ReachesM w' ∧ M.componentOf w' = M.componentOf w ∧ τ (ι w) = ι w' := fun τ hτ ↦
    subgroup_closure_induction_finite ({M3.rot, M3.edgeRev} : Set (Perm M3.D))
      (fun τ ↦ ∀ w : M.D, ¬ ReachesM w →
        ∃ w' : M.D, ¬ ReachesM w' ∧ M.componentOf w' = M.componentOf w ∧ τ (ι w) = ι w')
      (fun w hw ↦ ⟨w, hw, rfl, rfl⟩)
      (fun ρ hρ w hw ↦ by
        have hnot : ¬ IsExt w := fun h ↦ hw ((hReachesM w).mpr ⟨w, h, rfl⟩)
        rcases hρ with hρ | hρ <;> rw [hρ]
        · exact ⟨M.rot w, (hrm_rot w).mp hw, M.componentOf_rot w, hrot w hnot⟩
        · exact ⟨M.edgeRev w, (hrm_edge w).mp hw, M.componentOf_edgeRev w, hedge w⟩)
      (fun _ _ ih₁ ih₂ w hw ↦ by
        obtain ⟨w₂, hw₂, hc₂, heq₂⟩ := ih₂ w hw; obtain ⟨w₁, hw₁, hc₁, heq₁⟩ := ih₁ w₂ hw₂
        exact ⟨w₁, hw₁, hc₁.trans hc₂, by rw [Perm.mul_apply, heq₂, heq₁]⟩)
      (M3.monodromyGroup_def ▸ hτ)
  have hnot_iff : ∀ w : M.D, ¬ ReachesM w ↔ ¬ reachesP (ι w) := fun w ↦ by
    refine ⟨fun hw ⟨u, hu, hcu⟩ ↦ ?_, fun hw hrm ↦ ?_⟩
    · obtain ⟨g, hg⟩ := M3.componentOf_eq_componentOf_iff.mp hcu.symm
      obtain ⟨w', hw', _, heq⟩ := hM3_mono g.1 g.2 w hw
      exact (fun h ↦ hw' ((hReachesM w').mpr ⟨w', h, rfl⟩))
        ((hP_ι w').mp (by rw [← heq, hg]; exact hu))
    · obtain ⟨y, hy, hcy⟩ := (hReachesM w).mp hrm
      obtain ⟨g, hg⟩ := M.componentOf_eq_componentOf_iff.mp hcy.symm
      have ⟨hnot_y, _⟩ := hM_mono g.1 g.2 w hw; rw [hg] at hnot_y
      exact hnot_y ⟨ι y, (hP_ι y).mpr hy, rfl⟩
  have hcomp_iff : ∀ w₁ w₂ : R.D,
      R.componentOf w₁ = R.componentOf w₂ ↔ M3.componentOf (ι w₁.1) = M3.componentOf (ι w₂.1) := by
    intro w₁ w₂
    let u₁ : {d : M.D // ¬ ReachesM d} := w₁; let u₂ : {d : M.D // ¬ ReachesM d} := w₂
    change R.componentOf u₁ = R.componentOf u₂ ↔ _
    rw [@restrict_componentOf_iff M (fun w ↦ ¬ ReachesM w) decNot
      (fun w ↦ (hrm_rot w).symm) (fun w ↦ (hrm_edge w).symm) u₁ u₂]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨g, hg⟩ := M.componentOf_eq_componentOf_iff.mp h.symm
      have ⟨_, hc⟩ := hM_mono g.1 g.2 u₁.1 ((hnot_iff u₁.1).mp u₁.2)
      rw [hg] at hc; exact hc.symm
    · obtain ⟨g, hg⟩ := M3.componentOf_eq_componentOf_iff.mp h.symm
      obtain ⟨w', _, hc, heq⟩ := hM3_mono g.1 g.2 u₁.1 u₁.2
      rw [hg] at heq; exact hc.symm.trans (congrArg M.componentOf (hι heq)).symm
  have hmem : ∀ w : R.D, ¬ ∃ z : M3.D, P z ∧ M3.componentOf z = M3.componentOf (ι w.1) := by
    intro w hex; rcases hex with ⟨u, hu, hcu⟩
    let u' : {d : M.D // ¬ ReachesM d} := w
    exact ((hnot_iff u'.1).mp u'.2) ⟨u, hu, hcu.symm⟩
  let φ : R.ConnectedComponent →
      {c : M3.ConnectedComponent // ¬ ∃ z : M3.D, P z ∧ M3.componentOf z = c} :=
    Quotient.lift (fun w : R.D ↦ ⟨M3.componentOf (ι w.1), hmem w⟩)
      (fun w₁ w₂ h ↦ Subtype.ext ((hcomp_iff w₁ w₂).mp (Quotient.sound h)))
  refine Equiv.ofBijective φ ⟨Quotient.ind₂ fun w₁ w₂ h ↦
      Quotient.sound (Quotient.exact ((hcomp_iff w₁ w₂).mpr (congrArg Subtype.val h))),
    fun ⟨c, hc⟩ ↦ ?_⟩
  obtain ⟨z, rfl⟩ := M3.componentOf_surjective c
  obtain ⟨w, _, rfl⟩ := hsurj z fun hp ↦ hc ⟨z, hp, rfl⟩
  exact ⟨R.componentOf ⟨w, (hnot_iff w).mpr fun ⟨u, hu, hcu⟩ ↦ hc ⟨u, hu, hcu.symm⟩⟩, rfl⟩

private noncomputable def midCircleContractedEquiv {n : ℕ} (A B C D₁ D₂ : PreDiagram n)
    (P₁ : TripleStackDart n A B C → Prop) [DecidablePred P₁]
    (hP₁ : ∀ z, triplePABC z → P₁ z) (R_P S₁ : Perm (TripleStackDart n A B C))
    (hRP : ∀ z, ¬ P₁ z → R_P z = z) (hS₁_inv : Function.Involutive S₁)
    (hS₁_fix : ∀ z, S₁ z = z ↔ P₁ z) (hrot_M3 : (midRibbonGraph3 A B C).rot = S₁ * R_P)
    (fIso : (contractedSeamGraph (TripleStackDart n A B C) R_P S₁ (tripleE3 A B C) P₁ hRP
      (isPerfectMatching_tripleE3 A B C) hS₁_inv hS₁_fix).Iso (midRibbonGraph D₁ D₂))
    (hf_ext : ∀ z : {z // P₁ z}, IsExtOrInner (fIso.dart z) ↔ triplePABC z.1) :
    MidCircle D₁ D₂ ≃ {c : (midRibbonGraph3 A B C).ConnectedComponent //
      (∃ u, P₁ u ∧ (midRibbonGraph3 A B C).componentOf u = c) ∧
        ¬ (∃ y, triplePABC y ∧ (midRibbonGraph3 A B C).componentOf y = c)} := by
  classical
  let M3 := midRibbonGraph3 A B C; let M := midRibbonGraph D₁ D₂
  let G := uncontractedSeamGraph (TripleStackDart n A B C) R_P S₁ (tripleE3 A B C)
    (isPerfectMatching_tripleE3 A B C)
  let G₁ := contractedSeamGraph (TripleStackDart n A B C) R_P S₁ (tripleE3 A B C) P₁ hRP
    (isPerfectMatching_tripleE3 A B C) hS₁_inv hS₁_fix
  let hM3_G : M3.Iso G :=
    { dart := Equiv.refl _, map_rot z := congrArg (fun τ : Perm _ ↦ τ z) hrot_M3,
      map_edgeRev _ := rfl }
  have hcomp_M3_G₁ : ∀ x y : {z // P₁ z},
      M3.componentOf x.1 = M3.componentOf y.1 ↔ G₁.componentOf x = G₁.componentOf y := fun x y ↦ by
    have h1 : M3.componentOf x.1 = M3.componentOf y.1 ↔ G.componentOf x.1 = G.componentOf y.1 :=
      iso_componentOf_iff hM3_G x.1 y.1
    exact h1.trans (contractSeam_componentOf_iff (TripleStackDart n A B C) R_P S₁ (tripleE3 A B C)
      P₁ hRP (isPerfectMatching_tripleE3 A B C) hS₁_inv hS₁_fix x y)
  have hreaches_iff : ∀ x : {z // P₁ z},
      ReachesExtOrInner D₁ D₂ (fIso.dart x) ↔
        ∃ y, triplePABC y ∧ M3.componentOf x.1 = M3.componentOf y := fun x ↦ by
    let x' : G₁.D := x; rw [reachesExtOrInner_iff D₁ D₂ (fIso.dart x')]
    refine ⟨fun ⟨w, hw, hc⟩ ↦ ?_, fun ⟨y, hy, hc⟩ ↦ ?_⟩
    · let w' : M.D := w
      have hw' : IsExtOrInner (fIso.dart (fIso.dart.symm w')) := by
        rw [Equiv.apply_symm_apply]; exact hw
      have hc' : M.componentOf (fIso.dart x') = M.componentOf (fIso.dart (fIso.dart.symm w')) := by
        rw [Equiv.apply_symm_apply]; exact hc
      exact ⟨(fIso.dart.symm w').1, (hf_ext _).mp hw',
        (hcomp_M3_G₁ x (fIso.dart.symm w')).mpr ((iso_componentOf_iff fIso x' _).mpr hc')⟩
    · let y' : G₁.D := ⟨y, hP₁ y hy⟩
      exact ⟨fIso.dart y', (hf_ext y').mpr hy,
        (iso_componentOf_iff fIso x' y').mp ((hcomp_M3_G₁ x' y').mp hc)⟩
  let R_M := @PaperLib.RibbonGraph.restrict M (fun w ↦ ¬ ReachesExtOrInner D₁ D₂ w)
    (fun w ↦ @instDecidableNot _ (instDecidablePredReachesExtOrInner D₁ D₂ w))
    (fun w ↦ (reachesExtOrInner_rot_iff D₁ D₂ w).not)
    (fun w ↦ (reachesExtOrInner_edgeRev_iff D₁ D₂ w).not)
  have hcomp_RM : ∀ w₁ w₂ : R_M.D,
      R_M.componentOf w₁ = R_M.componentOf w₂ ↔
        M3.componentOf (fIso.dart.symm w₁.1).1 = M3.componentOf (fIso.dart.symm w₂.1).1 := by
    intro w₁ w₂
    rw [@restrict_componentOf_iff M (fun w ↦ ¬ ReachesExtOrInner D₁ D₂ w)
      (fun w ↦ @instDecidableNot _ (instDecidablePredReachesExtOrInner D₁ D₂ w))
      (fun w ↦ (reachesExtOrInner_rot_iff D₁ D₂ w).not)
      (fun w ↦ (reachesExtOrInner_edgeRev_iff D₁ D₂ w).not) w₁ w₂]
    have h1 : M.componentOf w₁.1 = M.componentOf w₂.1 ↔
        M.componentOf (fIso.dart (fIso.dart.symm w₁.1)) =
        M.componentOf (fIso.dart (fIso.dart.symm w₂.1)) := by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h1.trans ((iso_componentOf_iff fIso _ _).symm.trans (hcomp_M3_G₁ _ _).symm)
  have hmem : ∀ w : R_M.D, (∃ u, P₁ u ∧ M3.componentOf u = M3.componentOf (fIso.dart.symm w.1).1) ∧
      ¬ (∃ y, triplePABC y ∧ M3.componentOf y = M3.componentOf (fIso.dart.symm w.1).1) :=
    fun w ↦ ⟨⟨_, (fIso.dart.symm w.1).2, rfl⟩, fun ⟨y, hy, hcy⟩ ↦
      w.2 (by have hr := (hreaches_iff (fIso.dart.symm w.1)).mpr ⟨y, hy, hcy.symm⟩
              rwa [Equiv.apply_symm_apply] at hr)⟩
  let φ : MidCircle D₁ D₂ → {c : M3.ConnectedComponent //
      (∃ u, P₁ u ∧ M3.componentOf u = c) ∧ ¬ (∃ y, triplePABC y ∧ M3.componentOf y = c)} :=
    Quotient.lift (fun w : R_M.D ↦ ⟨M3.componentOf (fIso.dart.symm w.1).1, hmem w⟩)
      (fun w₁ w₂ h ↦ Subtype.ext ((hcomp_RM w₁ w₂).mp (Quotient.sound h)))
  refine Equiv.ofBijective φ ⟨Quotient.ind₂ fun w₁ w₂ h ↦
      Quotient.sound (Quotient.exact ((hcomp_RM w₁ w₂).mpr (congrArg Subtype.val h))),
    fun ⟨c, ⟨u, hu, hcu⟩, hnot⟩ ↦ ?_⟩
  let x : {z // P₁ z} := ⟨u, hu⟩; let x' : G₁.D := x
  have hnw : ¬ ReachesExtOrInner D₁ D₂ (fIso.dart x') := fun h ↦
    let ⟨y, hy, hcy⟩ := (hreaches_iff x).mp h; hnot ⟨y, hy, hcy.symm.trans hcu⟩
  exact ⟨R_M.componentOf ⟨fIso.dart x', hnw⟩, Subtype.ext (by
    change M3.componentOf (fIso.dart.symm (fIso.dart x')).1 = c
    rw [Equiv.symm_apply_apply]; exact hcu)⟩

private noncomputable def midCircle_AB_equiv {n : ℕ} (A B C : PreDiagram n) :
    MidCircle A B ≃ {c : (midRibbonGraph3 A B C).ConnectedComponent //
      ¬ ∃ z : TripleStackDart n A B C, triplePAB z ∧ (midRibbonGraph3 A B C).componentOf z = c} :=
  let ι : StackDart n A B → TripleStackDart n A B C := fun w ↦ tripleAssoc A B C (Sum.inl w)
  midCircleSubEquiv (M := midRibbonGraph A B) (M3 := midRibbonGraph3 A B C)
    IsExtOrInner (ReachesExtOrInner A B)
    (fun x ↦ @instDecidableNot _ (instDecidablePredReachesExtOrInner A B x))
    (reachesExtOrInner_iff A B) triplePAB ι ((tripleAssoc A B C).injective.comp Sum.inl_injective)
    (fun w ↦ by rcases w with (k | d) | (k | d) <;> rfl)
    (fun z hz ↦ by
      rcases z with (k | d) | ((k | d) | (k | d)) <;> dsimp only [triplePAB] at hz <;>
        first | exact (hz trivial).elim | exact ⟨Sum.inl (Sum.inl k), hz, rfl⟩ |
          exact ⟨Sum.inr (Sum.inl k), hz, rfl⟩)
    (fun w hw ↦ by
      have hp : ¬ triplePAB (ι w) := fun h ↦ hw (by rcases w with (k | d) | (k | d) <;> exact h)
      rw [midRibbonGraph3_rot_of_not_PABC A B C (fun h ↦ hp h.1), Perm.mul_apply,
        tripleSwapBC_eq_of_not_PAB hp, midRibbonGraph_rot_of_not_isExtOrInner A B hw]
      dsimp only [tripleSwapAB, Equiv.permCongr_apply, ι]; rw [Equiv.symm_apply_apply]; rfl)
    (fun w ↦ by rcases w with (k | d) | (k | d) <;> rfl)
    (fun w ↦ (reachesExtOrInner_rot_iff A B w).not.symm)
    (fun w ↦ (reachesExtOrInner_edgeRev_iff A B w).not.symm)

private noncomputable def midCircle_BC_equiv {n : ℕ} (A B C : PreDiagram n) :
    MidCircle B C ≃ {c : (midRibbonGraph3 A B C).ConnectedComponent //
      ¬ ∃ z : TripleStackDart n A B C, triplePBC z ∧ (midRibbonGraph3 A B C).componentOf z = c} :=
  midCircleSubEquiv (M := midRibbonGraph B C) (M3 := midRibbonGraph3 A B C)
    IsExtOrInner (ReachesExtOrInner B C)
    (fun x ↦ @instDecidableNot _ (instDecidablePredReachesExtOrInner B C x))
    (reachesExtOrInner_iff B C) triplePBC Sum.inr Sum.inr_injective
    (fun w ↦ by rcases w with (k | d) | (k | d) <;> rfl)
    (fun z hz ↦ by
      rcases z with (k | d) | ((k | d) | (k | d)) <;> dsimp only [triplePBC] at hz <;>
        first | exact (hz trivial).elim | exact ⟨Sum.inl (Sum.inl k), hz, rfl⟩ |
          exact ⟨Sum.inr (Sum.inl k), hz, rfl⟩)
    (fun w hw ↦ by
      have hp : ¬ triplePBC (Sum.inr w : TripleStackDart n A B C) :=
        fun h ↦ hw (by rcases w with (k | d) | (k | d) <;> exact h)
      let z : TripleStackDart n A B C := Sum.inr w
      change (midRibbonGraph3 A B C).rot z = Sum.inr ((midRibbonGraph B C).rot w)
      rw [midRibbonGraph3_rot_of_not_PABC A B C (fun h ↦ hp h.2), tripleSwapAB_mul_tripleSwapBC,
        Perm.mul_apply, tripleSwapAB_eq_of_not_PBC hp,
        midRibbonGraph_rot_of_not_isExtOrInner B C hw]; rfl)
    (fun w ↦ by rcases w with (k | d) | (k | d) <;> rfl)
    (fun w ↦ (reachesExtOrInner_rot_iff B C w).not.symm)
    (fun w ↦ (reachesExtOrInner_edgeRev_iff B C w).not.symm)

private noncomputable def subtypeNotSumAndNotEquiv {α : Type*} (Q R : α → Prop)
    (hRQ : ∀ a, R a → Q a) :
    {a : α // ¬ Q a} ⊕ {a : α // Q a ∧ ¬ R a} ≃ {a : α // ¬ R a} := by
  classical
  exact
    { toFun := fun | Sum.inl ⟨a, ha⟩ => ⟨a, fun hr ↦ ha (hRQ a hr)⟩ | Sum.inr ⟨a, ha⟩ => ⟨a, ha.2⟩
      invFun := fun ⟨a, ha⟩ ↦ if hq : Q a then Sum.inr ⟨a, hq, ha⟩ else Sum.inl ⟨a, hq⟩
      left_inv := fun
        | Sum.inl ⟨a, ha⟩ => by dsimp only; exact dite_eq_right_of_eq_false (eq_false ha)
        | Sum.inr ⟨a, ha⟩ => by dsimp only; exact dite_eq_left_of_eq_true (eq_true ha.1)
      right_inv := fun ⟨_, _⟩ ↦ by dsimp only; split_ifs <;> rfl }

/-- Associativity isomorphism `((A.vcomp B).vcomp C).Iso (A.vcomp (B.vcomp C))`. -/
noncomputable def PreDiagram.vcompAssocIso {n : ℕ} (A B C : PreDiagram n) :
    ((A.vcomp B).vcomp C).Iso (A.vcomp (B.vcomp C)) :=
  let hAB_rot : (midRibbonGraph3 A B C).rot = tripleSwapAB A B C * tripleR_AB A B C := by
    change (tripleSwapAB A B C * tripleSwapBC A B C) * tripleExtRot A B C =
      tripleSwapAB A B C * (tripleSwapBC A B C * tripleExtRot A B C); rw [mul_assoc]
  let hBC_rot : (midRibbonGraph3 A B C).rot = tripleSwapBC A B C * tripleR_BC A B C := by
    change (tripleSwapAB A B C * tripleSwapBC A B C) * tripleExtRot A B C =
      tripleSwapBC A B C * (tripleSwapAB A B C * tripleExtRot A B C)
    rw [tripleSwapAB_mul_tripleSwapBC, mul_assoc]
  let eAB := midCircle_AB_equiv A B C
  let eBC := midCircle_BC_equiv A B C
  let eABC := midCircleContractedEquiv A B C (A.vcomp B) C triplePAB (fun _ h ↦ h.1)
    (tripleR_AB A B C) (tripleSwapAB A B C) (tripleR_AB_not_PAB A B C)
    (tripleSwapAB_involutive A B C) (tripleSwapAB_eq_self_iff A B C) hAB_rot
    (contractedAB_iso_mid A B C) (dartEquivAB_isExtOrInner_iff A B C)
  let eA_BC := midCircleContractedEquiv A B C A (B.vcomp C) triplePBC (fun _ h ↦ h.2)
    (tripleR_BC A B C) (tripleSwapBC A B C) (tripleR_BC_not_PBC A B C)
    (tripleSwapBC_involutive A B C) (tripleSwapBC_eq_self_iff A B C) hBC_rot
    (contractedBC_iso_mid A B C) (dartEquivBC_isExtOrInner_iff A B C)
  let eMid : MidCircle A B ⊕ MidCircle (A.vcomp B) C ≃
      MidCircle B C ⊕ MidCircle A (B.vcomp C) :=
    ((eAB.sumCongr eABC).trans (subtypeNotSumAndNotEquiv
      (fun c ↦ ∃ u, triplePAB u ∧ (midRibbonGraph3 A B C).componentOf u = c)
      (fun c ↦ ∃ y, triplePABC y ∧ (midRibbonGraph3 A B C).componentOf y = c)
      fun _ ⟨y, hy, hcy⟩ ↦ ⟨y, hy.1, hcy⟩)).trans
    ((eBC.sumCongr eA_BC).trans (subtypeNotSumAndNotEquiv
      (fun c ↦ ∃ u, triplePBC u ∧ (midRibbonGraph3 A B C).componentOf u = c)
      (fun c ↦ ∃ y, triplePABC y ∧ (midRibbonGraph3 A B C).componentOf y = c)
      fun _ ⟨y, hy, hcy⟩ ↦ ⟨y, hy.2, hcy⟩)).symm
  { dartEquiv := Equiv.sumAssoc A.D B.D C.D
    isolatedEquiv := Equiv.sumAssoc A.isolatedVertices B.isolatedVertices C.isolatedVertices
    circleEquiv :=
      { toFun := fun
          | Sum.inl (Sum.inl (Sum.inl (Sum.inl cA))) => Sum.inl (Sum.inl cA)
          | Sum.inl (Sum.inl (Sum.inl (Sum.inr cB))) => Sum.inl (Sum.inr (Sum.inl (Sum.inl cB)))
          | Sum.inl (Sum.inl (Sum.inr mAB)) => match eMid (Sum.inl mAB) with
            | Sum.inl mBC => Sum.inl (Sum.inr (Sum.inr mBC)) | Sum.inr mA_BC => Sum.inr mA_BC
          | Sum.inl (Sum.inr cC) => Sum.inl (Sum.inr (Sum.inl (Sum.inr cC)))
          | Sum.inr mABC => match eMid (Sum.inr mABC) with
            | Sum.inl mBC => Sum.inl (Sum.inr (Sum.inr mBC)) | Sum.inr mA_BC => Sum.inr mA_BC
        invFun := fun
          | Sum.inl (Sum.inl cA) => Sum.inl (Sum.inl (Sum.inl (Sum.inl cA)))
          | Sum.inl (Sum.inr (Sum.inl (Sum.inl cB))) => Sum.inl (Sum.inl (Sum.inl (Sum.inr cB)))
          | Sum.inl (Sum.inr (Sum.inl (Sum.inr cC))) => Sum.inl (Sum.inr cC)
          | Sum.inl (Sum.inr (Sum.inr mBC)) => match eMid.symm (Sum.inl mBC) with
            | Sum.inl mAB => Sum.inl (Sum.inl (Sum.inr mAB)) | Sum.inr mABC => Sum.inr mABC
          | Sum.inr mA_BC => match eMid.symm (Sum.inr mA_BC) with
            | Sum.inl mAB => Sum.inl (Sum.inl (Sum.inr mAB)) | Sum.inr mABC => Sum.inr mABC
        left_inv x := by
          rcases x with (((_ | _) | mAB) | _) | mABC <;>
            first | rfl | (dsimp only; cases h : eMid _ <;>
              (dsimp only; rw [← h, eMid.symm_apply_apply]))
        right_inv y := by
          rcases y with (_ | ((_ | _) | mBC)) | mA_BC <;>
            first | rfl | (dsimp only; cases h : eMid.symm _ <;>
              (dsimp only; rw [← h, eMid.apply_symm_apply])) }
    map_rot d := by rcases d with (d | d) | d <;> rfl
    map_edgeRev x := by
      let φ : Fin (2 * n) ⊕ ((A.vcomp B).D ⊕ C.D) ≃ Fin (2 * n) ⊕ (A.D ⊕ (B.vcomp C).D) :=
        (Equiv.refl (Fin (2 * n))).sumCongr (Equiv.sumAssoc A.D B.D C.D)
      let y : Fin (2 * n) ⊕ ((A.vcomp B).D ⊕ C.D) := x
      change φ (vcompEdgeRev (A.vcomp B) C y) = vcompEdgeRev A (B.vcomp C) (φ y)
      let σ₃ := tripleE3 A B C * (tripleSwapAB A B C * tripleSwapBC A B C)
      have hAB_step : (dartEquivAB A B C).permCongr (σ₃.firstReturn triplePAB) =
          stackStep (A.vcomp B) C := by
        rw [show σ₃ = (tripleE3 A B C * tripleSwapAB A B C) * tripleSwapBC A B C from
            (mul_assoc _ _ _).symm,
          firstReturn_mul_of_eq_of_not _ _ _ (fun _ h ↦ tripleSwapBC_eq_of_not_PAB h),
          Equiv.permCongr_mul, dartEquivAB_edgeRev_step, dartEquivAB_swapBC]
        exact (stackStep_def (A.vcomp B) C).symm
      have hBC_step : (dartEquivBC A B C).permCongr (σ₃.firstReturn triplePBC) =
          stackStep A (B.vcomp C) := by
        rw [show σ₃ = (tripleE3 A B C * tripleSwapBC A B C) * tripleSwapAB A B C by
            simp only [σ₃, tripleSwapAB_mul_tripleSwapBC, mul_assoc],
          firstReturn_mul_of_eq_of_not _ _ _ (fun _ h ↦ tripleSwapAB_eq_of_not_PBC h),
          Equiv.permCongr_mul, dartEquivBC_edgeRev_step, dartEquivBC_swapAB]
        exact (stackStep_def A (B.vcomp C)).symm
      have hL : (extOrInnerEquiv₃ A B C).permCongr (σ₃.firstReturn triplePABC) =
          vcompEdgeRev (A.vcomp B) C := by
        have hle := Perm.permCongr_firstReturn_firstReturn_of_le σ₃
          (p := triplePAB) (q := triplePABC) (fun _ h ↦ h.1)
        have hfr := Perm.permCongr_firstReturn (dartEquivAB A B C) (σ₃.firstReturn triplePAB)
          (fun z ↦ triplePABC z.1) IsExtOrInner fun z ↦ (dartEquivAB_isExtOrInner_iff A B C z).symm
        rw [hAB_step] at hfr; dsimp only [extOrInnerEquiv₃]
        rw [permCongr_trans_eq, permCongr_trans_eq, permCongr_symm_eq _ _ _ hle, hfr,
          ← vcompEdgeRev_def]
      have hR : (extOrInnerEquiv₃BC A B C).permCongr (σ₃.firstReturn triplePABC) =
          vcompEdgeRev A (B.vcomp C) := by
        have hle := Perm.permCongr_firstReturn_firstReturn_of_le σ₃
          (p := triplePBC) (q := triplePABC) (fun _ h ↦ h.2)
        have hfr := Perm.permCongr_firstReturn (dartEquivBC A B C) (σ₃.firstReturn triplePBC)
          (fun z ↦ triplePABC z.1) IsExtOrInner fun z ↦ (dartEquivBC_isExtOrInner_iff A B C z).symm
        rw [hBC_step] at hfr; dsimp only [extOrInnerEquiv₃BC]
        rw [permCongr_trans_eq, permCongr_trans_eq, permCongr_symm_eq _ _ _ hle, hfr,
          ← vcompEdgeRev_def]
      have hcomp : (extOrInnerEquiv₃ A B C).trans φ = extOrInnerEquiv₃BC A B C :=
        Equiv.ext fun z ↦ extOrInnerEquiv₃_BC A B C z
      have hperm : φ.permCongr (vcompEdgeRev (A.vcomp B) C) = vcompEdgeRev A (B.vcomp C) := by
        rw [← hL, ← permCongr_trans_eq, hcomp, hR]
      have h1 := congrArg (fun τ : Perm _ ↦ τ (φ y)) hperm
      rwa [Equiv.permCongr_apply, Equiv.symm_apply_apply] at h1 }

/-- Associativity of vertical stacking in `PreDiagram n`. -/
theorem PreDiagram.vcomp_assoc {n : ℕ} (A B C : PreDiagram n) :
    Nonempty (((A.vcomp B).vcomp C).Iso (A.vcomp (B.vcomp C))) :=
  ⟨PreDiagram.vcompAssocIso A B C⟩

/-! ### 3. Monoid Structure on `ChromaticDiagram n` -/

/-- Vertical stacking of chromatic diagrams descended to `ChromaticDiagram n`. -/
@[expose] noncomputable def chromaticVcomp {n : ℕ} :
    ChromaticDiagram n → ChromaticDiagram n → ChromaticDiagram n :=
  ChromaticDiagram.lift₂ (fun A B ↦ ChromaticDiagram.mk (A.vcomp B))
    fun _ _ _ _ eA eB ↦ ChromaticDiagram.sound (eA.vcomp eB)

/-- Vertical stacking gives `ChromaticDiagram n` the structure of a `Monoid`, with identity
`ChromaticDiagram.verticalIdentity n`. -/
noncomputable instance instMonoidChromaticDiagram (n : ℕ) : Monoid (ChromaticDiagram n) where
  one := ChromaticDiagram.verticalIdentity n
  mul := chromaticVcomp
  mul_assoc a b c := by
    induction a using ChromaticDiagram.ind with | h A =>
    induction b using ChromaticDiagram.ind with | h B =>
    induction c using ChromaticDiagram.ind with | h C =>
    change chromaticVcomp (chromaticVcomp (.mk A) (.mk B)) (.mk C) =
      chromaticVcomp (.mk A) (chromaticVcomp (.mk B) (.mk C))
    simp only [chromaticVcomp, ChromaticDiagram.lift₂_mk]
    exact ChromaticDiagram.mk_eq_mk_iff.mpr (PreDiagram.vcomp_assoc A B C)
  one_mul a := by
    induction a using ChromaticDiagram.ind with | h A =>
    change chromaticVcomp (.verticalIdentity n) (.mk A) = .mk A
    rw [ChromaticDiagram.verticalIdentity_def, chromaticVcomp, ChromaticDiagram.lift₂_mk]
    exact ChromaticDiagram.mk_eq_mk_iff.mpr (PreDiagram.verticalIdentity_vcomp A)
  mul_one a := by
    induction a using ChromaticDiagram.ind with | h A =>
    change chromaticVcomp (.mk A) (.verticalIdentity n) = .mk A
    rw [ChromaticDiagram.verticalIdentity_def, chromaticVcomp, ChromaticDiagram.lift₂_mk]
    exact ChromaticDiagram.mk_eq_mk_iff.mpr (PreDiagram.vcomp_verticalIdentity A)

theorem ChromaticDiagram.one_def (n : ℕ) :
    (1 : ChromaticDiagram n) = ChromaticDiagram.verticalIdentity n := by rfl
@[simp] theorem ChromaticDiagram.one_eq_verticalIdentity (n : ℕ) :
    (1 : ChromaticDiagram n) = ChromaticDiagram.verticalIdentity n := by rfl
theorem ChromaticDiagram.mul_def {n : ℕ} (a b : ChromaticDiagram n) :
    a * b = ChromaticDiagram.lift₂ (fun A B ↦ ChromaticDiagram.mk (A.vcomp B))
      (fun _ _ _ _ eA eB ↦ ChromaticDiagram.sound (eA.vcomp eB)) a b := by rfl
@[simp] theorem ChromaticDiagram.mk_mul_mk {n : ℕ} (A B : PreDiagram n) :
    ChromaticDiagram.mk A * ChromaticDiagram.mk B = ChromaticDiagram.mk (A.vcomp B) :=
  ChromaticDiagram.lift₂_mk _ _ A B

end Papers.arxiv_2401_06095
