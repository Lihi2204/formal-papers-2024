module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01651.RationalSlitGraph

/-!
# Slit-Edge Deletion and Real Connected-Component Extraction

Extracts the planar connected component `realComponentRG Φ d₀` of the real-dart ribbon graph
`realFullRG Φ` obtained by iteratively deleting all non-real slit edges from `Φ.slitSphereRG`, and
transports conjugation symmetry, upper-hemisphere face orientation, edge orientation, vertex
targets, and local multiplicity degrees onto `realComponentRG Φ d₀` (`arXiv:2409.01651v1`,
Section 3), under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2409_01651

open Equiv Equiv.Perm Finset Filter OnePoint Set Topology PaperLib TauCeti
open TauCeti.RiemannSurface

/-! ### 1. First-Return Characterization of `skipPerm` and `subRG` Functoriality -/

/-- `TauCeti.skipPerm σ a b` coincides with the first-return permutation `σ.firstReturn` onto the
complement of `{a, b}`. -/
theorem skipPerm_eq_firstReturn {α : Type*} [Finite α] [DecidableEq α] (σ : Perm α)
    (a b : α) [DecidablePred (fun x : α ↦ x ≠ a ∧ x ≠ b)] :
    skipPerm σ a b = σ.firstReturn (fun x : α ↦ x ≠ a ∧ x ≠ b) := by
  let p : α → Prop := fun x ↦ x ≠ a ∧ x ≠ b
  ext x
  change skipStep σ a b x.1 = ((σ.firstReturn p x : {x : α // p x}) : α)
  by_cases h1 : p (σ x.1)
  · rw [skipStep_def, ite_eq_left h1, Equiv.Perm.firstReturn_apply_of_apply σ p h1]
  · by_cases h2 : p (σ (σ x.1))
    · have ht : σ.firstReturnTime p x = 2 := by
        rw [Equiv.Perm.firstReturnTime_eq_iff]
        refine ⟨by norm_num, ?_, fun k hk0 hk ↦ ?_⟩
        · simpa [pow_two] using h2
        · obtain rfl : k = 1 := by omega
          simpa [pow_one] using h1
      rw [skipStep_def, ite_eq_right h1, ite_eq_left h2, Equiv.Perm.coe_firstReturn_apply, ht,
        pow_two, Perm.mul_apply]
    · have h3 : p (σ (σ (σ x.1))) := by
        have hs := skipStep_ne σ a b x.2
        rw [skipStep_def, ite_eq_right h1, ite_eq_right h2] at hs
        exact hs
      have ht : σ.firstReturnTime p x = 3 := by
        rw [Equiv.Perm.firstReturnTime_eq_iff]
        refine ⟨by norm_num, ?_, fun k hk0 hk ↦ ?_⟩
        · simpa [pow_succ', pow_two] using h3
        · rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
          · simpa [pow_one] using h1
          · simpa [pow_two] using h2
      rw [skipStep_def, ite_eq_right h1, ite_eq_right h2, Equiv.Perm.coe_firstReturn_apply, ht,
        pow_succ', pow_two, Perm.mul_apply, Perm.mul_apply]

namespace RealHolomorphicCover

variable (Φ : RealHolomorphicCover)

/-- Sub-ribbon graph obtained by restricting `Φ.slitSphereRG` to an `edgeRev`-closed dart
predicate `P`, using first-return vertex rotation `Φ.slitSphereRG.rot.firstReturn P`. -/
@[expose] def subRG (P : Φ.slitSphereRG.D → Prop) [DecidablePred P]
    (hP : ∀ d, P (Φ.slitSphereRG.edgeRev d) ↔ P d) : RibbonGraph.{0} where
  D := {d : Φ.slitSphereRG.D // P d}
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Φ.slitSphereRG.rot.firstReturn P
  edgeRev := Φ.slitSphereRG.edgeRev.subtypePerm hP
  isPerfectMatching_edgeRev := by
    rw [isPerfectMatching_iff]
    exact ⟨fun d ↦ Subtype.ext (Φ.slitSphereRG.edgeRev_apply_apply d.1),
      fun d h ↦ Φ.slitSphereRG.edgeRev_ne d.1 (congrArg Subtype.val h)⟩

private theorem firstReturn_congr_pred {α : Type*} [Finite α] (σ : Perm α)
    {p q : α → Prop} [DecidablePred p] [DecidablePred q] (hpq : ∀ x, p x ↔ q x)
    (x : {x : α // q x}) :
    (σ.firstReturn q x).1 = (σ.firstReturn p ⟨x.1, (hpq x.1).mpr x.2⟩).1 := by
  have heq := Equiv.Perm.permCongr_firstReturn (Equiv.refl α) σ p q hpq
  have h2 : (Equiv.refl α).permCongr σ = σ := Equiv.ext fun _ ↦ rfl
  rw [h2] at heq
  have h1 := congrFun (congrArg DFunLike.coe heq.symm) x
  rw [Equiv.permCongr_apply] at h1
  exact congrArg Subtype.val h1

private theorem firstReturn_subtypePerm_eq {α : Type*} [Finite α] (σ : Perm α)
    {P : α → Prop} (hP : ∀ x, P (σ x) ↔ P x) [DecidablePred P]
    (x : {x : α // P x}) :
    (σ.firstReturn P x).1 = σ x.1 := by
  have hx : P (σ x.1) := (hP x.1).mpr x.2
  exact congrArg Subtype.val (Equiv.Perm.firstReturn_apply_of_apply σ P hx)

private theorem isPlanar_subRG_true :
    (Φ.subRG (fun _ ↦ True) (fun _ ↦ Iff.rfl)).IsPlanar := by
  let e : (Φ.subRG (fun _ ↦ True) (fun _ ↦ Iff.rfl)).Iso Φ.slitSphereRG :=
    { dart := ⟨fun d ↦ d.1, fun d ↦ ⟨d, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      map_rot := fun x ↦ firstReturn_subtypePerm_eq Φ.slitSphereRG.rot (fun _ ↦ Iff.rfl) x
      map_edgeRev := fun _ ↦ rfl }
  exact e.isPlanar_iff.mpr Φ.slitSphereRG_isPlanar

private def subRGPredCongrIso {P Q : Φ.slitSphereRG.D → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : ∀ d, P (Φ.slitSphereRG.edgeRev d) ↔ P d)
    (hQ : ∀ d, Q (Φ.slitSphereRG.edgeRev d) ↔ Q d)
    (hPQ : ∀ d, P d ↔ Q d) :
    (Φ.subRG P hP).Iso (Φ.subRG Q hQ) where
  dart := Equiv.subtypeEquiv (Equiv.refl _) hPQ
  map_rot _ := Subtype.ext (firstReturn_congr_pred Φ.slitSphereRG.rot (fun d ↦ (hPQ d).symm) _)
  map_edgeRev _ := rfl

private theorem subRG_deleteEdge_hP {P : Φ.slitSphereRG.D → Prop}
    (hP : ∀ d, P (Φ.slitSphereRG.edgeRev d) ↔ P d) (e₀ : Φ.slitSphereRG.D) (d : Φ.slitSphereRG.D) :
    (P (Φ.slitSphereRG.edgeRev d) ∧
        Φ.slitSphereRG.edgeRev d ≠ e₀ ∧ Φ.slitSphereRG.edgeRev d ≠ Φ.slitSphereRG.edgeRev e₀) ↔
      (P d ∧ d ≠ e₀ ∧ d ≠ Φ.slitSphereRG.edgeRev e₀) := by
  rw [hP]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · intro heq; subst heq; exact h2 rfl
  · intro heq; apply h1; rw [heq, Φ.slitSphereRG.edgeRev_apply_apply]
  · intro heq; apply h2; rw [← heq, Φ.slitSphereRG.edgeRev_apply_apply]
  · intro heq; exact h1 (Φ.slitSphereRG.edgeRev.injective heq)

private def subRGDeleteEdgeIso {P : Φ.slitSphereRG.D → Prop} [DecidablePred P]
    (hP : ∀ d, P (Φ.slitSphereRG.edgeRev d) ↔ P d)
    (e : (Φ.subRG P hP).D) :
    ((Φ.subRG P hP).deleteEdge e).Iso
      (Φ.subRG (fun d ↦ P d ∧ d ≠ e.1 ∧ d ≠ Φ.slitSphereRG.edgeRev e.1)
        (subRG_deleteEdge_hP Φ hP e.1)) :=
  let M := Φ.subRG P hP
  let P' : Φ.slitSphereRG.D → Prop := fun d ↦ P d ∧ d ≠ e.1 ∧ d ≠ Φ.slitSphereRG.edgeRev e.1
  let hP' := subRG_deleteEdge_hP Φ hP e.1
  let q : M.D → Prop := fun x ↦ x ≠ e ∧ x ≠ M.edgeRev e
  let _ : DecidablePred P' := inferInstance
  have hle : P' ≤ P := fun _ h ↦ h.1
  have hq_iff (x : M.D) : q x ↔ P' x.1 := by
    change (x ≠ e ∧ x ≠ M.edgeRev e) ↔ P x.1 ∧ x.1 ≠ e.1 ∧ x.1 ≠ Φ.slitSphereRG.edgeRev e.1
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨x.2, fun h ↦ h1 (Subtype.ext h), fun h ↦ h2 (Subtype.ext h)⟩,
      fun ⟨_, h1, h2⟩ ↦ ⟨fun h ↦ h1 (congrArg Subtype.val h),
        fun h ↦ h2 (congrArg Subtype.val h)⟩⟩
  let φ : (M.deleteEdge e).D ≃ (Φ.subRG P' hP').D :=
    { toFun := fun x ↦ ⟨x.1.1, (hq_iff x.1).mp x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, (hq_iff ⟨x.1, x.2.1⟩).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  { dart := φ
    map_rot := fun x ↦ by
      classical
      apply Subtype.ext
      change (skipStep M.rot e (M.edgeRev e) x.1).1 =
        (Φ.slitSphereRG.rot.firstReturn P' ⟨x.1.1, (hq_iff x.1).mp x.2⟩).1
      have hskip : ((skipPerm M.rot e (M.edgeRev e) ⟨x.1, x.2⟩ : M.DeleteDart e).1).1 =
          ((M.rot.firstReturn q ⟨x.1, x.2⟩).1).1 :=
        congrArg (fun τ : Perm {y : M.D // q y} ↦ (τ ⟨x.1, x.2⟩).1.1)
          (skipPerm_eq_firstReturn M.rot e (M.edgeRev e))
      have hcong : ((M.rot.firstReturn q ⟨x.1, x.2⟩).1).1 =
          ((M.rot.firstReturn (fun y : M.D ↦ P' y.1)
            ⟨x.1, (hq_iff x.1).mp x.2⟩).1).1 :=
        congrArg Subtype.val (firstReturn_congr_pred M.rot
          (p := fun y : M.D ↦ P' y.1) (q := q) (fun y ↦ (hq_iff y).symm) ⟨x.1, x.2⟩)
      have hnest := Equiv.Perm.permCongr_firstReturn_firstReturn_of_le
        Φ.slitSphereRG.rot (p := P) (q := P') hle
      have hnest_x : ((Equiv.subtypeSubtypeEquivSubtype (p := P) (q := P')
            (fun {a} ha ↦ hle a ha)).permCongr
            ((Φ.slitSphereRG.rot.firstReturn P).firstReturn fun a ↦ P' a.1)
            ⟨x.1.1, (hq_iff x.1).mp x.2⟩).1 =
          (Φ.slitSphereRG.rot.firstReturn P' ⟨x.1.1, (hq_iff x.1).mp x.2⟩).1 :=
        congrArg (fun τ : Perm _ ↦ (τ ⟨x.1.1, (hq_iff x.1).mp x.2⟩).1) hnest
      have hsub_eq : ((Equiv.subtypeSubtypeEquivSubtype (p := P) (q := P')
            (fun {a} ha ↦ hle a ha)).permCongr
            ((Φ.slitSphereRG.rot.firstReturn P).firstReturn fun a ↦ P' a.1)
            ⟨x.1.1, (hq_iff x.1).mp x.2⟩).1 =
          ((M.rot.firstReturn (fun a : M.D ↦ P' a.1)
            ⟨x.1, (hq_iff x.1).mp x.2⟩).1).1 := rfl
      exact (show (skipStep M.rot e (M.edgeRev e) x.1).1 =
          ((skipPerm M.rot e (M.edgeRev e) ⟨x.1, x.2⟩ : M.DeleteDart e).1).1 from rfl).trans
        (hskip.trans (hcong.trans (hsub_eq.symm.trans hnest_x)))
    map_edgeRev := fun _ ↦ rfl }

private noncomputable def restrictComp (M : RibbonGraph.{0}) (c : M.ConnectedComponent) :
    RibbonGraph.{0} :=
  M.restrict (fun d ↦ M.componentOf d = c)
    (fun d ↦ by rw [M.componentOf_rot]) (fun d ↦ by rw [M.componentOf_edgeRev])

private theorem isConnected_restrictComp (M : RibbonGraph.{0}) (c : M.ConnectedComponent) :
    (restrictComp M c).IsConnected := by
  rw [(restrictComp M c).isConnected_iff]
  obtain ⟨d₀, hd₀⟩ := M.componentOf_surjective c
  refine ⟨⟨⟨d₀, hd₀⟩⟩, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨g, hg⟩ := M.componentOf_eq_componentOf_iff.mp (y.2.trans x.2.symm)
  have hgmem : (g : Perm M.D) ∈ Subgroup.closure ({M.rot, M.edgeRev} : Set (Perm M.D)) := by
    rw [← M.monodromyGroup_def]; exact g.2
  have hreach : ∀ τ ∈ Subgroup.closure ({M.rot, M.edgeRev} : Set (Perm M.D)),
      ∀ (a : (restrictComp M c).D) (ha : M.componentOf (τ a.1) = c),
      ∃ h : (restrictComp M c).monodromyGroup,
        (h : Perm (restrictComp M c).D) a = ⟨τ a.1, ha⟩ := by
    intro τ hτ
    refine Subgroup.closure_induction
      (fun ρ hρ a ha ↦ ?_) (fun a ha ↦ ⟨1, Subtype.ext rfl⟩)
      (fun ρ₁ ρ₂ _ _ ih₁ ih₂ a ha ↦ ?_)
      (fun ρ _ ih a ha ↦ ?_) hτ
    · rcases hρ with rfl | rfl
      · exact ⟨⟨(restrictComp M c).rot,
          (restrictComp M c).rot_mem_monodromyGroup⟩, Subtype.ext rfl⟩
      · exact ⟨⟨(restrictComp M c).edgeRev,
          (restrictComp M c).edgeRev_mem_monodromyGroup⟩, Subtype.ext rfl⟩
    · have ha₂ : M.componentOf (ρ₂ a.1) = c :=
        (M.componentOf_eq_componentOf_iff.mpr ⟨⟨ρ₂, by rwa [M.monodromyGroup_def]⟩, rfl⟩).trans a.2
      obtain ⟨h₂, hh₂⟩ := ih₂ a ha₂
      obtain ⟨h₁, hh₁⟩ := ih₁ ⟨ρ₂ a.1, ha₂⟩ ha
      refine ⟨h₁ * h₂, ?_⟩
      change (h₁ : Perm _) ((h₂ : Perm _) a) = ⟨ρ₁ (ρ₂ a.1), ha⟩; rw [hh₂, hh₁]
    · have ha' : M.componentOf (ρ (ρ⁻¹ a.1)) = c := by simp [a.2]
      obtain ⟨h, hh⟩ := ih ⟨ρ⁻¹ a.1, ha⟩ ha'
      refine ⟨h⁻¹, ?_⟩
      let b : (restrictComp M c).D := ⟨ρ⁻¹ a.1, ha⟩
      have hh' : (h : Perm _) b = a := hh.trans (Subtype.ext (by simp))
      have hinv : (h : Perm _)⁻¹ ((h : Perm _) b) = b := (h : Perm _).symm_apply_apply b
      exact (congrArg (⇑(h : Perm _)⁻¹) hh'.symm).trans hinv
  obtain ⟨h, hh⟩ := hreach g.1 hgmem x (by rw [hg]; exact y.2)
  exact ⟨h, hh.trans (Subtype.ext hg)⟩

private theorem subtypePerm_zpow_val {α : Type*} (σ : Perm α) {P : α → Prop}
    (hP : ∀ x, P (σ x) ↔ P x) (x : {a : α // P a}) (m : ℤ) :
    ((σ.subtypePerm hP ^ m) x).1 = (σ ^ m) x.1 := by
  induction m using Int.induction_on with
  | zero => rfl
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one, Perm.mul_apply, Perm.mul_apply]
    exact congrArg σ ih
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
      Perm.mul_apply, Perm.mul_apply]
    exact congrArg (⇑σ⁻¹) ih

private theorem orbitCount_eq_sum_fiber {α ι : Type*} [Finite α] [Fintype ι]
    (σ : Perm α) (p : α → ι) (hp : ∀ x, p (σ x) = p x) :
    orbitCount σ =
      ∑ i : ι, orbitCount (σ.subtypePerm (p := fun x ↦ p x = i) fun x ↦ by rw [hp x]) := by
  classical
  let τ (i : ι) : Perm {a : α // p a = i} :=
    σ.subtypePerm (p := fun a ↦ p a = i) fun a ↦ by rw [hp a]
  have hsc (i : ι) (x y : {a : α // p a = i}) : (τ i).SameCycle x y ↔ σ.SameCycle x.1 y.1 :=
    ⟨fun ⟨k, hk⟩ ↦ ⟨k, (subtypePerm_zpow_val σ _ x k).symm.trans (congrArg Subtype.val hk)⟩,
     fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext ((subtypePerm_zpow_val σ _ x k).trans hk)⟩⟩
  let _ : ∀ i : ι, Fintype (Quotient (SameCycle.setoid (τ i))) := fun _ ↦ Fintype.ofFinite _
  let _ : Fintype (Quotient (SameCycle.setoid σ)) := Fintype.ofFinite _
  let φ : (Σ i : ι, Quotient (SameCycle.setoid (τ i))) → Quotient (SameCycle.setoid σ) :=
    fun ⟨_, q⟩ ↦ Quotient.map Subtype.val (fun x y h ↦ (hsc _ x y).mp h) q
  have hinj : Function.Injective φ := by
    rintro ⟨i₁, q₁⟩ ⟨i₂, q₂⟩ h
    induction q₁ using Quotient.inductionOn with | _ x =>
    induction q₂ using Quotient.inductionOn with | _ y =>
    have hxy : σ.SameCycle x.1 y.1 := Quotient.exact h
    have hi : i₁ = i₂ := x.2.symm.trans ((hxy.apply_eq_of_apply_eq hp).trans y.2)
    subst hi; exact congrArg (Sigma.mk i₁) (Quotient.sound ((hsc i₁ x y).mpr hxy))
  have hsurj : Function.Surjective φ := fun q ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q; exact ⟨⟨p x, Quotient.mk _ ⟨x, rfl⟩⟩, rfl⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)
  rw [Fintype.card_sigma] at hcard
  simp only [orbitCount_def, Nat.card_eq_fintype_card]; exact hcard.symm

private theorem eulerChar_eq_sum_restrictComp (M : RibbonGraph.{0}) :
    M.eulerChar = ∑ c : M.ConnectedComponent, (restrictComp M c).eulerChar := by
  have hV : M.vertexCount = ∑ c : M.ConnectedComponent, (restrictComp M c).vertexCount := by
    simp_rw [RibbonGraph.vertexCount_eq_orbitCount]
    exact orbitCount_eq_sum_fiber M.rot M.componentOf M.componentOf_rot
  have hE : M.edgeCount = ∑ c : M.ConnectedComponent, (restrictComp M c).edgeCount := by
    simp_rw [RibbonGraph.edgeCount_eq_orbitCount]
    exact orbitCount_eq_sum_fiber M.edgeRev M.componentOf M.componentOf_edgeRev
  have hF : M.faceCount = ∑ c : M.ConnectedComponent, (restrictComp M c).faceCount := by
    have hface (c : M.ConnectedComponent) :
        (restrictComp M c).facePerm =
          M.facePerm.subtypePerm (p := fun d ↦ M.componentOf d = c)
            (fun d ↦ by rw [M.componentOf_facePerm]) := by
      ext d; exact Subtype.ext (M.restrict_facePerm_apply _ _ _ d)
    simp_rw [RibbonGraph.faceCount_eq_orbitCount, hface]
    exact orbitCount_eq_sum_fiber M.facePerm M.componentOf M.componentOf_facePerm
  simp_rw [RibbonGraph.eulerChar_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Nat.cast_sum]
  rw [← hV, ← hE, ← hF]

private theorem isPlanar_restrictComp_deleteEdge_of_bridge {M : RibbonGraph.{0}}
    (hM : M.IsPlanar) {d : M.D} (hE : 2 ≤ M.edgeCount)
    (hface : M.faceOf d = M.faceOf (M.edgeRev d))
    (hd : M.rot d ≠ d) (hd' : M.rot (M.edgeRev d) ≠ M.edgeRev d)
    (c : (M.deleteEdge d).ConnectedComponent) :
    (restrictComp (M.deleteEdge d) c).IsPlanar := by
  have hχ4 := hM.eulerChar_deleteEdge_of_bridge hE hface hd hd'
  have hcc2 := hM.componentCount_deleteEdge_of_bridge hE hface hd hd'
  have hsum := eulerChar_eq_sum_restrictComp (M.deleteEdge d)
  have hle_each (c' : (M.deleteEdge d).ConnectedComponent) :
      (restrictComp (M.deleteEdge d) c').eulerChar ≤ 2 :=
    (isConnected_restrictComp (M.deleteEdge d) c').eulerChar_le_two
  have hsum_le : ∑ c' ∈ (Finset.univ : Finset (M.deleteEdge d).ConnectedComponent).erase c,
      (restrictComp (M.deleteEdge d) c').eulerChar ≤
      ∑ _c' ∈ (Finset.univ : Finset (M.deleteEdge d).ConnectedComponent).erase c, (2 : ℤ) :=
    Finset.sum_le_sum fun c' _ ↦ hle_each c'
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (M.deleteEdge d).ConnectedComponent)
    (fun c' ↦ (restrictComp (M.deleteEdge d) c').eulerChar) (Finset.mem_univ c)
  have hcard_erase :
      ((Finset.univ : Finset (M.deleteEdge d).ConnectedComponent).erase c).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
      ← (M.deleteEdge d).componentCount_def, hcc2]
  rw [Finset.sum_const, hcard_erase, one_smul] at hsum_le
  have hc_le := hle_each c
  have hc_eq : (restrictComp (M.deleteEdge d) c).eulerChar = 2 := by omega
  exact (restrictComp (M.deleteEdge d) c).isPlanar_iff_eulerChar_eq_two.mpr
    ⟨isConnected_restrictComp (M.deleteEdge d) c, hc_eq⟩

private def subRGComponentIso {P : Φ.slitSphereRG.D → Prop} [DecidablePred P]
    (hP : ∀ d, P (Φ.slitSphereRG.edgeRev d) ↔ P d)
    (c : (Φ.subRG P hP).ConnectedComponent) :
    (restrictComp (Φ.subRG P hP) c).Iso
      (Φ.subRG (fun d ↦ ∃ h : P d, (Φ.subRG P hP).componentOf ⟨d, h⟩ = c) fun d ↦ by
        refine ⟨fun ⟨hd, hc⟩ ↦ ⟨(hP d).mp hd, ?_⟩, fun ⟨hd, hc⟩ ↦ ⟨(hP d).mpr hd, ?_⟩⟩
        · rw [← hc]; symm; exact (Φ.subRG P hP).componentOf_edgeRev ⟨d, (hP d).mp hd⟩
        · rw [← hc]; exact (Φ.subRG P hP).componentOf_edgeRev ⟨d, hd⟩) :=
  let P'' : Φ.slitSphereRG.D → Prop :=
    fun d ↦ ∃ h : P d, (Φ.subRG P hP).componentOf ⟨d, h⟩ = c
  let Q : (Φ.subRG P hP).D → Prop := fun x ↦ (Φ.subRG P hP).componentOf x = c
  { dart :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    map_rot := fun x ↦ by
      classical
      apply Subtype.ext
      change ((Φ.subRG P hP).rot x.1).1 = _
      have hrot_inv : ∀ y : (Φ.subRG P hP).D, Q ((Φ.subRG P hP).rot y) ↔ Q y := fun y ↦ by
        simp only [Q, RibbonGraph.componentOf_rot]
      have hfr1 : ((Φ.subRG P hP).rot x.1).1 =
          (((Φ.subRG P hP).rot.firstReturn Q x).1).1 :=
        congrArg Subtype.val (firstReturn_subtypePerm_eq (Φ.subRG P hP).rot hrot_inv x).symm
      have hnest := Equiv.Perm.permCongr_firstReturn_firstReturn Φ.slitSphereRG.rot P Q
      have hnest_x : ((Equiv.subtypeSubtypeEquivSubtypeExists P Q).permCongr
            ((Φ.slitSphereRG.rot.firstReturn P).firstReturn Q) ⟨x.1.1, x.1.2, x.2⟩).1 =
          (Φ.slitSphereRG.rot.firstReturn (fun d ↦ ∃ h : P d, Q ⟨d, h⟩)
            ⟨x.1.1, x.1.2, x.2⟩).1 :=
        congrArg (fun τ : Perm _ ↦ (τ ⟨x.1.1, x.1.2, x.2⟩).1) hnest
      have hsub_eq : ((Equiv.subtypeSubtypeEquivSubtypeExists P Q).permCongr
            ((Φ.slitSphereRG.rot.firstReturn P).firstReturn Q) ⟨x.1.1, x.1.2, x.2⟩).1 =
          (((Φ.subRG P hP).rot.firstReturn Q x).1).1 := rfl
      have hbridge : (Φ.slitSphereRG.rot.firstReturn (fun d ↦ ∃ h : P d, Q ⟨d, h⟩)
            ⟨x.1.1, x.1.2, x.2⟩).1 =
          (Φ.slitSphereRG.rot.firstReturn
            (fun d ↦ ∃ h : P d, (Φ.subRG P hP).componentOf ⟨d, h⟩ = c)
            ⟨x.1.1, x.1.2, x.2⟩).1 :=
        firstReturn_congr_pred Φ.slitSphereRG.rot (fun _ ↦ Iff.rfl) _
      exact hfr1.trans (hsub_eq.symm.trans (hnest_x.trans hbridge))
    map_edgeRev := fun _ ↦ rfl }

/-! ### 2. Real Full Graph, Nonempty Real East Dart, and Planarity of `realComponentRG` -/

/-- The real-dart ribbon graph obtained by skipping all non-real slit darts in `Φ.slitSphereRG`. -/
@[expose] def realFullRG : RibbonGraph.{0} :=
  Φ.subRG (fun d ↦ Φ.isRealDart d = true) (fun d ↦ by rw [Φ.isRealDart_edgeRev])

/-- Every `RealHolomorphicCover` admits at least one eastward real dart (`slitConjD d = d` and
`slitInUpper d = true`) in `Φ.slitSphereRG`. -/
theorem exists_realEastDart :
    ∃ d : Φ.slitSphereRG.D, Φ.isRealDart d = true ∧ Φ.slitConjD d = d ∧ Φ.slitInUpper d = true := by
  have hpre_fin : (Φ.map ⁻¹' Φ.allCritSet).Finite := by
    rw [show Φ.map ⁻¹' Φ.allCritSet = ⋃ y ∈ Φ.allCritSet, Φ.map ⁻¹' {y} by ext; simp]
    exact Φ.finite_allCritSet.biUnion fun y _ ↦ Φ.map.finite_fiber y
  have hreal_fin : ({x : ℝ | ((x : ℂ) : OnePoint ℂ) ∈ Φ.map ⁻¹' Φ.allCritSet}).Finite :=
    hpre_fin.preimage fun a _ b _ h ↦ Complex.ofReal_injective (OnePoint.coe_injective h)
  obtain ⟨x, hx_ioo, hx_nc⟩ := ((Set.Ioo_infinite zero_lt_one).sdiff hreal_fin).nonempty
  have hx_real : ((x : ℂ) : OnePoint ℂ) ∈ RealDessin.realProjLine :=
    (RealDessin.coe_mem_realProjLine_iff _).mpr (Complex.ofReal_im x)
  have hm_real : Φ.map ((x : ℂ) : OnePoint ℂ) ∈ RealDessin.realProjLine :=
    Φ.map_mem_realProjLine hx_real
  have hm_ne_inf : Φ.map ((x : ℂ) : OnePoint ℂ) ≠ ∞ := fun h ↦
    hx_nc (by
      change ((x : ℂ) : OnePoint ℂ) ∈ Φ.map ⁻¹' Φ.allCritSet
      rw [Set.mem_preimage, h]; exact Φ.infty_mem_allCritSet)
  obtain ⟨w, hw⟩ : ∃ w : ℂ, Φ.map ((x : ℂ) : OnePoint ℂ) = (w : OnePoint ℂ) := by
    lift Φ.map ((x : ℂ) : OnePoint ℂ) to ℂ using hm_ne_inf with w; exact ⟨w, rfl⟩
  have hw_im : w.im = 0 := (RealDessin.coe_mem_realProjLine_iff w).mp (hw ▸ hm_real)
  have hw_eq : Φ.map ((x : ℂ) : OnePoint ℂ) = ((w.re : ℂ) : OnePoint ℂ) := by
    rw [hw]; congr 1; exact Complex.ext rfl (by simp [hw_im])
  have hw_not_mem : w.re ∉ Φ.realValueFinset := fun hr ↦ hx_nc (by
    change ((x : ℂ) : OnePoint ℂ) ∈ Φ.map ⁻¹' Φ.allCritSet
    rw [Set.mem_preimage, hw_eq]; exact Φ.realCritSet_subset_allCritSet (Or.inr ⟨w.re, hr, rfl⟩))
  obtain ⟨j, hj⟩ := Φ.exists_realIntervalSet_of_notMem hw_not_mem
  obtain ⟨s, hs⟩ := (Φ.realStripEquiv j ⟨(w.re : ℂ), Φ.coe_mem_realStrip_of_mem hj⟩).surjective
    ⟨((x : ℂ) : OnePoint ℂ), hw_eq⟩
  have hs_eq : Φ.liftRealStrip j s ⟨(w.re : ℂ), Φ.coe_mem_realStrip_of_mem hj⟩ =
      ((x : ℂ) : OnePoint ℂ) := by
    rw [← Φ.realStripEquiv_apply_val]; exact congrArg Subtype.val hs
  have hglue : Φ.realGluePerm j s = s :=
    (Φ.realGluePerm_eq_self_iff j hj s).mpr (hs_eq.symm ▸ hx_real)
  refine ⟨((Φ.inUpperSheet s, s, .real j) : Φ.slitSphereRG.D), rfl,
    (Φ.slitConjD_eq_self_iff (Φ.inUpperSheet s) s (.real j)).mpr ⟨j, rfl, hglue⟩, ?_⟩
  cases h : Φ.inUpperSheet s <;> simp [h]

/-- Connected component of `realFullRG Φ` containing a chosen real dart `d₀`. -/
@[expose] def realComponentRG (d₀ : (realFullRG Φ).D) : RibbonGraph.{0} :=
  (realFullRG Φ).restrict (fun d ↦ (realFullRG Φ).componentOf d = (realFullRG Φ).componentOf d₀)
    (fun d ↦ by rw [RibbonGraph.componentOf_rot]) (fun d ↦ by rw [RibbonGraph.componentOf_edgeRev])

private theorem componentOf_subRG_of_componentOf_realFullRG {d₀ : (realFullRG Φ).D}
    {P : Φ.slitSphereRG.D → Prop} [DecidablePred P]
    (hP : ∀ d, P (Φ.slitSphereRG.edgeRev d) ↔ P d)
    (hsub : ∀ x : (realFullRG Φ).D,
      (realFullRG Φ).componentOf x = (realFullRG Φ).componentOf d₀ → P x.1) :
    ∀ (x : (realFullRG Φ).D) (hx : (realFullRG Φ).componentOf x = (realFullRG Φ).componentOf d₀),
      (Φ.subRG P hP).componentOf ⟨x.1, hsub x hx⟩ =
        (Φ.subRG P hP).componentOf ⟨d₀.1, hsub d₀ rfl⟩ := by
  let C₀ := realComponentRG Φ d₀
  let c₀ := (realFullRG Φ).componentOf d₀
  have hconn := isConnected_restrictComp (realFullRG Φ) c₀
  change C₀.IsConnected at hconn
  rw [C₀.isConnected_iff] at hconn
  have hconst : ∀ τ ∈ C₀.monodromyGroup, ∀ y : C₀.D,
      (Φ.subRG P hP).componentOf ⟨(τ y).1.1, hsub (τ y).1 (τ y).2⟩ =
      (Φ.subRG P hP).componentOf ⟨y.1.1, hsub y.1 y.2⟩ := by
    intro τ hτ
    rw [C₀.monodromyGroup_def] at hτ
    refine Subgroup.closure_induction (fun σ hσ y ↦ ?_) (fun _ ↦ rfl)
      (fun σ₁ σ₂ _ _ ih₁ ih₂ y ↦ (ih₁ (σ₂ y)).trans (ih₂ y))
      (fun σ _ ih y ↦ by simpa using (ih (σ⁻¹ y)).symm) hτ
    rcases hσ with rfl | rfl
    · have hrot : (Φ.subRG P hP).rot.SameCycle
          ⟨y.1.1, hsub y.1 y.2⟩
          ⟨(C₀.rot y).1.1, hsub (C₀.rot y).1 (C₀.rot y).2⟩ := by
        change (Φ.slitSphereRG.rot.firstReturn P).SameCycle _ _
        rw [Equiv.Perm.sameCycle_firstReturn_iff]
        have hcy : (realFullRG Φ).rot.SameCycle y.1 (C₀.rot y).1 := ⟨1, rfl⟩
        exact (Equiv.Perm.sameCycle_firstReturn_iff Φ.slitSphereRG.rot
          (fun d ↦ Φ.isRealDart d = true)).mp hcy
      obtain ⟨k, hk⟩ := hrot
      exact (Φ.subRG P hP).componentOf_eq_componentOf_iff.mpr
        ⟨⟨(Φ.subRG P hP).rot ^ k, zpow_mem (Φ.subRG P hP).rot_mem_monodromyGroup k⟩, hk⟩
    · change (Φ.subRG P hP).componentOf ((Φ.subRG P hP).edgeRev ⟨y.1.1, hsub y.1 y.2⟩) = _
      exact (Φ.subRG P hP).componentOf_edgeRev ⟨y.1.1, hsub y.1 y.2⟩
  intro x hx
  obtain ⟨g, hg⟩ := hconn.2.exists_smul_eq ⟨d₀, rfl⟩ ⟨x, hx⟩
  have hgx : (g : Perm C₀.D) ⟨d₀, rfl⟩ = ⟨x, hx⟩ := hg
  simpa [hgx] using hconst (g : Perm C₀.D) g.2 ⟨d₀, rfl⟩

/-- `realComponentRG Φ d₀` is planar (connected of genus zero) for every real dart `d₀`. -/
theorem isPlanar_realComponentRG (d₀ : (realFullRG Φ).D) :
    (Φ.realComponentRG d₀).IsPlanar := by
  classical
  have hind : ∀ (n : ℕ) (P : Φ.slitSphereRG.D → Prop) [DecidablePred P]
      (hP : ∀ d, P (Φ.slitSphereRG.edgeRev d) ↔ P d),
      Fintype.card {d : Φ.slitSphereRG.D // P d} = n →
      (∀ x : (realFullRG Φ).D,
        (realFullRG Φ).componentOf x = (realFullRG Φ).componentOf d₀ → P x.1) →
      (Φ.subRG P hP).IsPlanar →
      (Φ.realComponentRG d₀).IsPlanar := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro P _ hP hn hsub hPlanar
      have hconnP : (Φ.subRG P hP).IsConnected := ((Φ.subRG P hP).isPlanar_iff.mp hPlanar).1
      by_cases hreal : ∀ d, P d → Φ.isRealDart d = true
      · let P_C : Φ.slitSphereRG.D → Prop :=
          fun d ↦ ∃ h : Φ.isRealDart d = true,
            (realFullRG Φ).componentOf ⟨d, h⟩ = (realFullRG Φ).componentOf d₀
        have hP_C : ∀ d, P_C (Φ.slitSphereRG.edgeRev d) ↔ P_C d := fun d ↦ by
          refine ⟨fun ⟨hr, hc⟩ ↦ ⟨(Φ.isRealDart_edgeRev d) ▸ hr, ?_⟩,
            fun ⟨hr, hc⟩ ↦ ⟨(Φ.isRealDart_edgeRev d).symm ▸ hr, ?_⟩⟩
          · rw [← hc]; symm; exact (realFullRG Φ).componentOf_edgeRev ⟨d, _⟩
          · rw [← hc]; exact (realFullRG Φ).componentOf_edgeRev ⟨d, hr⟩
        have hC_inv_rot : ∀ x : (Φ.subRG P hP).D, P_C x.1 → P_C ((Φ.subRG P hP).rot x).1 := by
          intro x ⟨hr, hc⟩
          have hfr_eq : ((Φ.subRG P hP).rot x).1 = ((realFullRG Φ).rot ⟨x.1, hr⟩).1 := by
            let σ := Φ.slitSphereRG.rot
            let q : Φ.slitSphereRG.D → Prop := fun d ↦ Φ.isRealDart d = true
            let y : {d : Φ.slitSphereRG.D // q d} := ⟨x.1, hr⟩
            let m := σ.firstReturnTime q y
            have hm_pos : 0 < m := σ.firstReturnTime_pos q y
            have hm_prop : P ((σ ^ m) x.1) :=
              hsub ⟨(σ ^ m) x.1, σ.pow_firstReturnTime_apply_prop q y⟩
                ((hc.symm.trans ((realFullRG Φ).componentOf_rot y).symm).symm)
            have hm_lt : ∀ k, 0 < k → k < m → ¬ P ((σ ^ k) x.1) := fun k hk0 hkm hp ↦
              σ.not_prop_pow_apply_of_lt_firstReturnTime q y hk0 hkm (hreal _ hp)
            have ht : σ.firstReturnTime P x = m :=
              (σ.firstReturnTime_eq_iff P x).mpr ⟨hm_pos, hm_prop, hm_lt⟩
            change (σ ^ (σ.firstReturnTime P x)) x.1 = (σ ^ m) x.1
            rw [ht]
          rw [hfr_eq]
          exact ⟨((realFullRG Φ).rot ⟨x.1, hr⟩).2,
            ((realFullRG Φ).componentOf_rot ⟨x.1, hr⟩).trans hc⟩
        have hP_iff_PC : ∀ d, P d ↔ P_C d := fun d ↦ by
          refine ⟨fun hd ↦ ?_, fun ⟨hr, hc⟩ ↦ hsub ⟨d, hr⟩ hc⟩
          obtain ⟨g, hg⟩ := ((Φ.subRG P hP).isConnected_iff.mp hconnP).2.exists_smul_eq
            ⟨d₀.1, hsub d₀ rfl⟩ ⟨d, hd⟩
          have hmem : ∀ τ ∈ (Φ.subRG P hP).monodromyGroup,
              ∀ y : (Φ.subRG P hP).D, P_C y.1 → P_C ((τ y).1) := by
            intro τ hτ
            rw [(Φ.subRG P hP).monodromyGroup_def] at hτ
            refine Subgroup.closure_induction (fun σ hσ y hy ↦ ?_) (fun _ h ↦ h)
              (fun σ₁ σ₂ _ _ ih₁ ih₂ y hy ↦ ih₁ (σ₂ y) (ih₂ y hy))
              (fun σ _ ih y hy ↦ ?_) hτ
            · rcases hσ with rfl | rfl
              · exact hC_inv_rot y hy
              · exact (hP_C y.1).mpr hy
            · have hS_sub : ∀ y : (Φ.subRG P hP).D, P_C y.1 → P_C ((σ y).1) := ih
              let S := Finset.univ.filter fun y : (Φ.subRG P hP).D ↦ P_C y.1
              have him_sub : S.image σ ⊆ S := fun z hz ↦ by
                rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hS_sub y (Finset.mem_filter.mp hy).2⟩
              have him_eq : S.image σ = S := Finset.eq_of_subset_of_card_le him_sub
                (by rw [Finset.card_image_of_injective _ σ.injective])
              have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
              rw [← him_eq] at hyS
              rcases Finset.mem_image.mp hyS with ⟨w, hw, hw_eq⟩
              have hinv_eq : σ⁻¹ y = w := σ.inv_eq_iff_eq.mpr hw_eq.symm
              rw [hinv_eq]
              exact (Finset.mem_filter.mp hw).2
          have hres := hmem (g : Perm _) g.2 ⟨d₀.1, hsub d₀ rfl⟩ ⟨d₀.2, rfl⟩
          have hgx : (g : Perm (Φ.subRG P hP).D) ⟨d₀.1, hsub d₀ rfl⟩ = ⟨d, hd⟩ := hg
          simpa [hgx] using hres
        have hcomp_eq : (Φ.realComponentRG d₀).IsPlanar := by
          have e1 := subRGComponentIso Φ (fun d ↦ by rw [Φ.isRealDart_edgeRev])
            ((realFullRG Φ).componentOf d₀)
          exact (e1.trans (subRGPredCongrIso Φ _ hP (fun d ↦ (hP_iff_PC d).symm))).isPlanar_iff.mpr
            hPlanar
        exact hcomp_eq
      · push Not at hreal
        obtain ⟨e, heP, he_not_real⟩ := hreal
        let e₀ : (Φ.subRG P hP).D := ⟨e, heP⟩
        have hd₀_P : P d₀.1 := hsub d₀ rfl
        have hE : 2 ≤ (Φ.subRG P hP).edgeCount := by
          have hne_edge : (Φ.subRG P hP).edgeOf ⟨d₀.1, hd₀_P⟩ ≠ (Φ.subRG P hP).edgeOf e₀ := by
            intro heq
            rcases (Φ.subRG P hP).edgeOf_eq_edgeOf_iff.mp heq with h1 | h2
            · have : d₀.1 = e := congrArg Subtype.val h1
              exact he_not_real (this ▸ d₀.2)
            · have : d₀.1 = Φ.slitSphereRG.edgeRev e := congrArg Subtype.val h2
              have hr := Φ.isRealDart_edgeRev e
              rw [← this, d₀.2] at hr
              exact he_not_real hr.symm
          rw [(Φ.subRG P hP).edgeCount_def, ← Finset.card_univ]
          have hcard := Finset.one_lt_card.mpr
            ⟨_, Finset.mem_univ _, _, Finset.mem_univ _, hne_edge⟩
          omega
        let P' : Φ.slitSphereRG.D → Prop :=
          fun d ↦ P d ∧ d ≠ e ∧ d ≠ Φ.slitSphereRG.edgeRev e
        have hP' := subRG_deleteEdge_hP Φ hP e
        have hsub' : ∀ x : (realFullRG Φ).D,
            (realFullRG Φ).componentOf x = (realFullRG Φ).componentOf d₀ → P' x.1 := fun x hx ↦ by
          refine ⟨hsub x hx, fun hxe ↦ ?_, fun hxev ↦ ?_⟩
          · exact he_not_real (by rw [← hxe]; exact x.2)
          · have hr := Φ.isRealDart_edgeRev e
            rw [← hxev, x.2] at hr
            exact he_not_real hr.symm
        have hlt_n : Fintype.card {d : Φ.slitSphereRG.D // P' d} < n := by
          rw [← hn]
          have hcard := (subRGDeleteEdgeIso Φ hP e₀).card_D_eq
          have hdel := (Φ.subRG P hP).card_deleteDart_add_two e₀
          have hMD : Fintype.card (Φ.subRG P hP).D =
              Fintype.card {d : Φ.slitSphereRG.D // P d} := rfl
          have hdelD : Fintype.card ((Φ.subRG P hP).deleteEdge e₀).D =
              Fintype.card ((Φ.subRG P hP).DeleteDart e₀) := rfl
          have hsubD : Fintype.card (Φ.subRG P' hP').D =
              Fintype.card {d : Φ.slitSphereRG.D // P' d} := rfl
          rw [hdelD, hsubD] at hcard
          rw [hMD] at hdel
          omega
        by_cases hface :
            (Φ.subRG P hP).faceOf e₀ ≠ (Φ.subRG P hP).faceOf ((Φ.subRG P hP).edgeRev e₀)
        · have hdelP : ((Φ.subRG P hP).deleteEdge e₀).IsPlanar :=
            (hconnP.isPlanar_deleteEdge_iff_of_faceOf_ne hE hface).mpr hPlanar
          have hP'_planar : (Φ.subRG P' hP').IsPlanar :=
            (subRGDeleteEdgeIso Φ hP e₀).isPlanar_iff.mp hdelP
          exact ih _ hlt_n P' hP' rfl hsub' hP'_planar
        · push Not at hface
          by_cases hrot1 : (Φ.subRG P hP).rot e₀ = e₀
          · have hdelP : ((Φ.subRG P hP).deleteEdge e₀).IsPlanar :=
              hPlanar.isPlanar_deleteEdge_of_rot_eq hE hrot1
            have hP'_planar : (Φ.subRG P' hP').IsPlanar :=
              (subRGDeleteEdgeIso Φ hP e₀).isPlanar_iff.mp hdelP
            exact ih _ hlt_n P' hP' rfl hsub' hP'_planar
          · by_cases hrot2 : (Φ.subRG P hP).rot ((Φ.subRG P hP).edgeRev e₀) =
                (Φ.subRG P hP).edgeRev e₀
            · have hdelP : ((Φ.subRG P hP).deleteEdge ((Φ.subRG P hP).edgeRev e₀)).IsPlanar :=
                hPlanar.isPlanar_deleteEdge_of_rot_eq hE hrot2
              have hP_rev_eq : ∀ d, (P d ∧ d ≠ ((Φ.subRG P hP).edgeRev e₀).1 ∧
                  d ≠ Φ.slitSphereRG.edgeRev ((Φ.subRG P hP).edgeRev e₀).1) ↔ P' d := fun d ↦ by
                change (P d ∧ d ≠ Φ.slitSphereRG.edgeRev e ∧
                  d ≠ Φ.slitSphereRG.edgeRev (Φ.slitSphereRG.edgeRev e)) ↔ P' d
                rw [Φ.slitSphereRG.edgeRev_apply_apply]
                exact and_congr_right fun _ ↦ and_comm
              have hP'_planar : (Φ.subRG P' hP').IsPlanar :=
                ((subRGDeleteEdgeIso Φ hP ((Φ.subRG P hP).edgeRev e₀)).trans
                  (subRGPredCongrIso Φ _ hP' hP_rev_eq)).isPlanar_iff.mp hdelP
              exact ih _ hlt_n P' hP' rfl hsub' hP'_planar
            · let e_del : ((Φ.subRG P hP).deleteEdge e₀).Iso (Φ.subRG P' hP') :=
                (subRGDeleteEdgeIso Φ hP e₀).trans
                  (subRGPredCongrIso Φ _ hP' fun _ ↦ Iff.rfl)
              let d₀_del : ((Φ.subRG P hP).deleteEdge e₀).D := e_del.dart.symm ⟨d₀.1, hsub' d₀ rfl⟩
              let c_del := ((Φ.subRG P hP).deleteEdge e₀).componentOf d₀_del
              have hcompP : (restrictComp ((Φ.subRG P hP).deleteEdge e₀) c_del).IsPlanar :=
                isPlanar_restrictComp_deleteEdge_of_bridge hPlanar hE hface hrot1 hrot2 c_del
              let c' := (Φ.subRG P' hP').componentOf ⟨d₀.1, hsub' d₀ rfl⟩
              let P'' : Φ.slitSphereRG.D → Prop :=
                fun d ↦ ∃ h : P' d, (Φ.subRG P' hP').componentOf ⟨d, h⟩ = c'
              have hP'' : ∀ d, P'' (Φ.slitSphereRG.edgeRev d) ↔ P'' d := fun d ↦ by
                refine ⟨fun ⟨hd, hc⟩ ↦ ⟨(hP' d).mp hd, ?_⟩, fun ⟨hd, hc⟩ ↦ ⟨(hP' d).mpr hd, ?_⟩⟩
                · rw [← hc]; symm; exact (Φ.subRG P' hP').componentOf_edgeRev ⟨d, (hP' d).mp hd⟩
                · rw [← hc]; exact (Φ.subRG P' hP').componentOf_edgeRev ⟨d, hd⟩
              have hd₀_app : e_del.dart d₀_del = ⟨d₀.1, hsub' d₀ rfl⟩ :=
                e_del.dart.apply_symm_apply _
              have hcomp_iso : (restrictComp ((Φ.subRG P hP).deleteEdge e₀) c_del).Iso
                  (Φ.subRG P'' hP'') := by
                have hc_eq : e_del.dart '' {x : ((Φ.subRG P hP).deleteEdge e₀).D |
                    ((Φ.subRG P hP).deleteEdge e₀).componentOf x = c_del} =
                    {y : (Φ.subRG P' hP').D | (Φ.subRG P' hP').componentOf y = c'} := by
                  ext y
                  simp only [Set.mem_image]
                  constructor
                  · rintro ⟨x, hx, rfl⟩
                    change ((Φ.subRG P hP).deleteEdge e₀).componentOf x = c_del at hx
                    change (Φ.subRG P' hP').componentOf (e_del.dart x) = c'
                    have hc_map : ((Φ.subRG P hP).deleteEdge e₀).componentOf x =
                        ((Φ.subRG P hP).deleteEdge e₀).componentOf d₀_del ↔
                        (Φ.subRG P' hP').componentOf (e_del.dart x) = c' := by
                      have h1 := ((Φ.subRG P hP).deleteEdge e₀).componentOf_eq_componentOf_iff
                        (d := x) (d' := d₀_del)
                      have h2 := (Φ.subRG P' hP').componentOf_eq_componentOf_iff
                        (d := e_del.dart x) (d' := ⟨d₀.1, hsub' d₀ rfl⟩)
                      change _ ↔ (Φ.subRG P' hP').componentOf (e_del.dart x) =
                        (Φ.subRG P' hP').componentOf ⟨d₀.1, hsub' d₀ rfl⟩
                      rw [h1, h2]
                      constructor
                      · rintro ⟨g, hg⟩
                        refine ⟨e_del.monodromyGroupEquiv g, ?_⟩
                        have hact := congrFun (congrArg DFunLike.coe
                          (e_del.coe_monodromyGroupEquiv_apply g)) (e_del.dart d₀_del)
                        rw [Equiv.permCongr_apply, e_del.dart.symm_apply_apply, hg] at hact
                        rwa [← hd₀_app]
                      · rintro ⟨g, hg⟩
                        refine ⟨e_del.monodromyGroupEquiv.symm g, ?_⟩
                        apply e_del.dart.injective
                        have hact : e_del.dart ((e_del.monodromyGroupEquiv.symm g : Perm _)
                            d₀_del) = (g : Perm _) (e_del.dart d₀_del) := by
                          have h1 := e_del.coe_monodromyGroupEquiv_apply
                            (e_del.monodromyGroupEquiv.symm g)
                          rw [MulEquiv.apply_symm_apply] at h1
                          have h2 := congrFun (congrArg DFunLike.coe h1) (e_del.dart d₀_del)
                          simpa [Equiv.permCongr_apply] using h2.symm
                        rw [hact, hd₀_app, hg]
                    exact hc_map.mp hx
                  · intro hy
                    refine ⟨e_del.dart.symm y, ?_, e_del.dart.apply_symm_apply y⟩
                    have hmem := (Φ.subRG P' hP').componentOf_eq_componentOf_iff.mp hy
                    obtain ⟨g, hg⟩ := hmem
                    refine ((Φ.subRG P hP).deleteEdge e₀).componentOf_eq_componentOf_iff.mpr
                      ⟨e_del.monodromyGroupEquiv.symm g, ?_⟩
                    apply e_del.dart.injective
                    have hact : e_del.dart ((e_del.monodromyGroupEquiv.symm g : Perm _)
                        d₀_del) = (g : Perm _) (e_del.dart d₀_del) := by
                      have h1 := e_del.coe_monodromyGroupEquiv_apply
                        (e_del.monodromyGroupEquiv.symm g)
                      rw [MulEquiv.apply_symm_apply] at h1
                      have h2 := congrFun (congrArg DFunLike.coe h1) (e_del.dart d₀_del)
                      simpa [Equiv.permCongr_apply] using h2.symm
                    rw [hact, hd₀_app]
                    exact hg.trans (e_del.dart.apply_symm_apply y).symm
                let φ' : (restrictComp ((Φ.subRG P hP).deleteEdge e₀) c_del).D ≃
                    (restrictComp (Φ.subRG P' hP') c').D :=
                  { toFun := fun x ↦ ⟨e_del.dart x.1, by
                      have hmem : e_del.dart x.1 ∈ e_del.dart ''
                          {z | ((Φ.subRG P hP).deleteEdge e₀).componentOf z = c_del} :=
                        ⟨x.1, x.2, rfl⟩
                      rw [hc_eq] at hmem; exact hmem⟩
                    invFun := fun y ↦ ⟨e_del.dart.symm y.1, by
                      have hy_mem : y.1 ∈ e_del.dart ''
                          {z | ((Φ.subRG P hP).deleteEdge e₀).componentOf z = c_del} := by
                        rw [hc_eq]; exact y.2
                      rcases hy_mem with ⟨z, hz, hzeq⟩
                      rw [← hzeq, e_del.dart.symm_apply_apply]; exact hz⟩
                    left_inv := fun x ↦ Subtype.ext (e_del.dart.symm_apply_apply x.1)
                    right_inv := fun y ↦ Subtype.ext (e_del.dart.apply_symm_apply y.1) }
                let e_comp_del : (restrictComp ((Φ.subRG P hP).deleteEdge e₀) c_del).Iso
                    (restrictComp (Φ.subRG P' hP') c') :=
                  { dart := φ'
                    map_rot := fun x ↦ Subtype.ext (e_del.map_rot x.1)
                    map_edgeRev := fun x ↦ Subtype.ext (e_del.map_edgeRev x.1) }
                exact e_comp_del.trans (subRGComponentIso Φ hP' c')
              have hP''_planar : (Φ.subRG P'' hP'').IsPlanar :=
                hcomp_iso.isPlanar_iff.mp hcompP
              have hsub'' : ∀ x : (realFullRG Φ).D,
                  (realFullRG Φ).componentOf x = (realFullRG Φ).componentOf d₀ → P'' x.1 :=
                fun x hx ↦ ⟨hsub' x hx,
                  componentOf_subRG_of_componentOf_realFullRG Φ hP' hsub' x hx⟩
              have hlt'' : Fintype.card {d : Φ.slitSphereRG.D // P'' d} < n := by
                have hle : Fintype.card {d : Φ.slitSphereRG.D // P'' d} ≤
                    Fintype.card {d : Φ.slitSphereRG.D // P' d} :=
                  Fintype.card_le_of_injective (fun x ↦ ⟨x.1, x.2.1⟩) fun a b h ↦
                    Subtype.ext (congrArg (Subtype.val : {d : Φ.slitSphereRG.D // P' d} → _) h)
                exact lt_of_le_of_lt hle hlt_n
              exact ih _ hlt'' P'' hP'' rfl hsub'' hP''_planar
  exact hind _ (fun _ ↦ True) (fun _ ↦ Iff.rfl) rfl (fun _ _ ↦ trivial)
    (isPlanar_subRG_true Φ)

/-! ### 3. Conjugation, Upper Indicator, Orientation, Vertex Targets, and Degrees -/

private theorem slitConjD_firstReturn_isRealDart (x : (realFullRG Φ).D) :
    Φ.slitConjD ((realFullRG Φ).rot x).1 =
      ((realFullRG Φ).rot⁻¹
        ⟨Φ.slitConjD x.1, (Φ.isRealDart_conjD (x.1 : Φ.slitSphereRG.D)).trans x.2⟩).1 := by
  let q : Φ.slitSphereRG.D → Prop := fun d ↦ Φ.isRealDart d = true
  let x' : {d : Φ.slitSphereRG.D // q d} :=
    ⟨Φ.slitConjD x.1, (Φ.isRealDart_conjD (x.1 : Φ.slitSphereRG.D)).trans x.2⟩
  let σ := Φ.slitSphereRG.rot
  let m := σ.firstReturnTime q x
  have hpow (k : ℕ) : Φ.slitConjD ((σ ^ k) x.1) = (σ⁻¹ ^ k) (Φ.slitConjD x.1) := by
    simpa only [← zpow_natCast, inv_pow] using
      semiconj_zpow Φ.slitConjD_rot (k : ℤ) x.1
  have ht : σ⁻¹.firstReturnTime q x' = m := by
    rw [Equiv.Perm.firstReturnTime_eq_iff]
    refine ⟨σ.firstReturnTime_pos q x, ?_, fun k hk0 hkm ↦ ?_⟩
    · change q ((σ⁻¹ ^ m) (Φ.slitConjD x.1))
      rw [← hpow m]
      change Φ.isRealDart (Φ.slitConjD ((σ ^ m) x.1)) = true
      rw [Φ.isRealDart_conjD]
      exact σ.pow_firstReturnTime_apply_prop q x
    · change ¬ q ((σ⁻¹ ^ k) (Φ.slitConjD x.1))
      rw [← hpow k]
      change ¬ Φ.isRealDart (Φ.slitConjD ((σ ^ k) x.1)) = true
      rw [Φ.isRealDart_conjD]
      exact σ.not_prop_pow_apply_of_lt_firstReturnTime q x hk0 hkm
  have hinv_eq : (realFullRG Φ).rot⁻¹ x' = σ⁻¹.firstReturn q x' := by
    change (σ.firstReturn q)⁻¹ x' = σ⁻¹.firstReturn q x'
    rw [Equiv.Perm.inv_firstReturn]
  rw [hinv_eq]
  change Φ.slitConjD ((σ ^ m) x.1) = ((σ⁻¹ ^ (σ⁻¹.firstReturnTime q x')) x'.1)
  rw [ht, hpow m]

theorem componentOf_conj_realFullRG {d₀ : (realFullRG Φ).D} (hd₀ : Φ.slitConjD d₀.1 = d₀.1)
    {x : (realFullRG Φ).D}
    (hx : (realFullRG Φ).componentOf x = (realFullRG Φ).componentOf d₀) :
    (realFullRG Φ).componentOf
        ⟨Φ.slitConjD x.1, (Φ.isRealDart_conjD (x.1 : Φ.slitSphereRG.D)).trans x.2⟩ =
      (realFullRG Φ).componentOf d₀ := by
  let M := realFullRG Φ
  let conjFull : Perm M.D :=
    Function.Involutive.toPerm
      (fun y ↦ ⟨Φ.slitConjD y.1, (Φ.isRealDart_conjD (y.1 : Φ.slitSphereRG.D)).trans y.2⟩)
      fun y ↦ Subtype.ext (Φ.slitConjD_involutive y.1)
  have hconj_rot (y : M.D) : conjFull (M.rot y) = M.rot⁻¹ (conjFull y) :=
    Subtype.ext (slitConjD_firstReturn_isRealDart Φ y)
  have hconj_rev (y : M.D) : conjFull (M.edgeRev y) = M.edgeRev (conjFull y) :=
    Subtype.ext (Φ.slitConjD_edgeRev y.1)
  obtain ⟨g, hg⟩ := (M.componentOf_eq_componentOf_iff).mp hx
  have hg' : ∀ τ ∈ M.monodromyGroup,
      ∃ τ' ∈ M.monodromyGroup, ∀ y : M.D, conjFull (τ y) = τ' (conjFull y) := by
    intro τ hτ
    rw [M.monodromyGroup_def] at hτ
    refine Subgroup.closure_induction (fun σ hσ ↦ ?_) ⟨1, Subgroup.one_mem _, fun _ ↦ rfl⟩
      (fun σ₁ σ₂ _ _ ⟨τ₁, h₁, ih₁⟩ ⟨τ₂, h₂, ih₂⟩ ↦
        ⟨τ₁ * τ₂, Subgroup.mul_mem _ h₁ h₂, fun y ↦ by
          rw [Perm.mul_apply, Perm.mul_apply, ih₁ (σ₂ y), ih₂ y]⟩)
      (fun σ _ ⟨τ', hτ', ih⟩ ↦ ⟨τ'⁻¹, Subgroup.inv_mem _ hτ', fun y ↦ by
        have h1 := ih (σ⁻¹ y)
        rw [Perm.inv_def, σ.apply_symm_apply] at h1
        have h2 := congrArg (⇑τ'⁻¹) h1.symm
        rwa [Perm.inv_def, τ'.symm_apply_apply] at h2⟩) hτ
    rcases hσ with rfl | rfl
    · exact ⟨M.rot⁻¹, Subgroup.inv_mem _ M.rot_mem_monodromyGroup, hconj_rot⟩
    · exact ⟨M.edgeRev, M.edgeRev_mem_monodromyGroup, hconj_rev⟩
  obtain ⟨g', hg'mem, hg'eq⟩ := hg' g g.2
  have hd₀_fix : conjFull d₀ = d₀ := Subtype.ext hd₀
  have hgx : conjFull x = g' d₀ := by
    have h1 := congrArg conjFull hg
    rw [← h1, hg'eq d₀, hd₀_fix]
  exact M.componentOf_eq_componentOf_iff.mpr ⟨⟨g', hg'mem⟩, hgx.symm⟩

/-- Complex conjugation permutation on `(realComponentRG Φ d₀).D` for `Φ.slitConjD d₀.1 = d₀.1`. -/
@[expose] def realComponentConjD {d₀ : (realFullRG Φ).D} (hd₀ : Φ.slitConjD d₀.1 = d₀.1) :
    Perm (Φ.realComponentRG d₀).D :=
  Function.Involutive.toPerm
    (fun x ↦ ⟨⟨Φ.slitConjD x.1.1, (Φ.isRealDart_conjD (x.1.1 : Φ.slitSphereRG.D)).trans x.1.2⟩,
      componentOf_conj_realFullRG Φ hd₀ x.2⟩)
    fun x ↦ Subtype.ext (Subtype.ext (Φ.slitConjD_involutive x.1.1))

theorem realComponentConjD_apply {d₀ : (realFullRG Φ).D} (hd₀ : Φ.slitConjD d₀.1 = d₀.1)
    (x : (Φ.realComponentRG d₀).D) :
    ((Φ.realComponentConjD hd₀ x).1.1) = Φ.slitConjD x.1.1 := rfl

theorem realComponentConjD_involutive {d₀ : (realFullRG Φ).D} (hd₀ : Φ.slitConjD d₀.1 = d₀.1) :
    Function.Involutive (Φ.realComponentConjD hd₀) :=
  fun x ↦ Subtype.ext (Subtype.ext (Φ.slitConjD_involutive x.1.1))

theorem realComponentConjD_edgeRev {d₀ : (realFullRG Φ).D} (hd₀ : Φ.slitConjD d₀.1 = d₀.1)
    (x : (Φ.realComponentRG d₀).D) :
    Φ.realComponentConjD hd₀ ((Φ.realComponentRG d₀).edgeRev x) =
      (Φ.realComponentRG d₀).edgeRev (Φ.realComponentConjD hd₀ x) :=
  Subtype.ext (Subtype.ext (Φ.slitConjD_edgeRev x.1.1))

theorem realComponentConjD_rot {d₀ : (realFullRG Φ).D} (hd₀ : Φ.slitConjD d₀.1 = d₀.1)
    (x : (Φ.realComponentRG d₀).D) :
    Φ.realComponentConjD hd₀ ((Φ.realComponentRG d₀).rot x) =
      (Φ.realComponentRG d₀).rot⁻¹ (Φ.realComponentConjD hd₀ x) := by
  apply Subtype.ext; apply Subtype.ext
  exact slitConjD_firstReturn_isRealDart Φ x.1

private theorem facePerm_realFullRG_props (x : (realFullRG Φ).D) :
    (((realFullRG Φ).facePerm x).1).1 = x.1.1 ∧
      Φ.slitInUpper ((realFullRG Φ).facePerm x).1 = Φ.slitInUpper x.1 := by
  let q : Φ.slitSphereRG.D → Prop := fun d ↦ Φ.isRealDart d = true
  let σinv := Φ.slitSphereRG.rot⁻¹
  let y : (realFullRG Φ).D := (realFullRG Φ).edgeRev x
  have hfp_eq : (realFullRG Φ).facePerm x = σinv.firstReturn q y := by
    rw [(realFullRG Φ).facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply]
    change ((Φ.slitSphereRG.rot.firstReturn q)⁻¹ y) = σinv.firstReturn q y
    rw [Equiv.Perm.inv_firstReturn]
  have hrot_inv_step (z : Φ.slitSphereRG.D) :
      σinv z = Φ.slitSphereRG.facePerm (Φ.slitSphereRG.edgeRev z) := by
    have h1 : Φ.slitSphereRG.rot⁻¹ = Φ.slitSphereRG.facePerm * Φ.slitSphereRG.edgeRev := by
      rw [Φ.slitSphereRG.facePerm_eq_rot_inv_mul_edgeRev, mul_assoc,
        Φ.slitSphereRG.edgeRev_mul_self, mul_one]
    change (Φ.slitSphereRG.rot⁻¹) z = _
    rw [h1, Perm.mul_apply]
  have hstep1 : σinv y.1 = Φ.slitSphereRG.facePerm x.1 := by
    rw [hrot_inv_step y.1]
    change Φ.slitSphereRG.facePerm (Φ.slitSphereRG.edgeRev (Φ.slitSphereRG.edgeRev x.1)) = _
    rw [Φ.slitSphereRG.edgeRev_apply_apply]
  have hstep1_prop : (σinv y.1).1 = x.1.1 ∧ Φ.slitInUpper (σinv y.1) = Φ.slitInUpper x.1 := by
    refine ⟨?_, ?_⟩
    · rw [hstep1, Φ.slitSphereRG_facePerm_eq]; rcases x.1 with ⟨b, s, t⟩; cases b <;> rfl
    · rw [hstep1]; exact Φ.slitInUpper_facePerm x.1
  have h_slit_pres {z : Φ.slitSphereRG.D} (hz : Φ.isRealDart z = false) :
      (σinv z).1 = z.1 ∧ Φ.slitInUpper (σinv z) = Φ.slitInUpper z := by
    rw [hrot_inv_step z]
    have hev_b : (Φ.slitSphereRG.edgeRev z).1 = z.1 := by
      rcases z with ⟨b, s, t⟩
      cases t with
      | real j => cases hz
      | slitRight i => rfl
      | slitLeft i => rfl
    have hev_u : Φ.slitInUpper (Φ.slitSphereRG.edgeRev z) = Φ.slitInUpper z := by
      rcases z with ⟨b, s, t⟩
      cases t with
      | real j => cases hz
      | slitRight i =>
        have hiu := Φ.inUpperSheet_slitGluePerm i s
        change Φ.slitInUpper ((b, Φ.slitGluePerm i s, .slitLeft i) : Φ.slitSphereRG.D) =
          Φ.slitInUpper ((b, s, .slitRight i) : Φ.slitSphereRG.D)
        cases b
        · rw [slitInUpper_false, slitInUpper_false, hiu]
        · rw [slitInUpper_true, slitInUpper_true, hiu]
      | slitLeft i =>
        have hiu : Φ.inUpperSheet ((Φ.slitGluePerm i)⁻¹ s) = Φ.inUpperSheet s := by
          have h := (Φ.inUpperSheet_slitGluePerm i ((Φ.slitGluePerm i)⁻¹ s)).symm
          rwa [Perm.inv_def, Equiv.apply_symm_apply] at h
        change Φ.slitInUpper ((b, (Φ.slitGluePerm i)⁻¹ s, .slitRight i) : Φ.slitSphereRG.D) =
          Φ.slitInUpper ((b, s, .slitLeft i) : Φ.slitSphereRG.D)
        cases b
        · rw [slitInUpper_false, slitInUpper_false, hiu]
        · rw [slitInUpper_true, slitInUpper_true, hiu]
    refine ⟨?_, (Φ.slitInUpper_facePerm _).trans hev_u⟩
    rw [Φ.slitSphereRG_facePerm_eq, ← hev_b]
    rcases Φ.slitSphereRG.edgeRev z with ⟨b, s, t⟩; cases b <;> rfl
  have hind : ∀ k : ℕ, 1 ≤ k →
      (∀ m : ℕ, 1 ≤ m → m < k → Φ.isRealDart ((σinv ^ m) y.1) = false) →
      ((σinv ^ k) y.1).1 = x.1.1 ∧ Φ.slitInUpper ((σinv ^ k) y.1) = Φ.slitInUpper x.1 := by
    intro k hk hno
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa [pow_one] using hstep1_prop
      | succ k' =>
        have ih' := ih (by omega) fun m hm1 hm2 ↦ hno m hm1 (by omega)
        have hz : Φ.isRealDart ((σinv ^ (k' + 1)) y.1) = false :=
          hno (k' + 1) (by omega) (Nat.lt_succ_self _)
        have hs := h_slit_pres hz
        rw [pow_succ', Perm.mul_apply]
        exact ⟨hs.1.trans ih'.1, hs.2.trans ih'.2⟩
  let m := σinv.firstReturnTime q y
  have hm_no : ∀ k : ℕ, 1 ≤ k → k < m → Φ.isRealDart ((σinv ^ k) y.1) = false := fun k hk1 hkm ↦ by
    have hnot := σinv.not_prop_pow_apply_of_lt_firstReturnTime q y hk1 hkm
    change ¬ Φ.isRealDart ((σinv ^ k) y.1) = true at hnot
    cases h : Φ.isRealDart ((σinv ^ k) y.1) <;> simp_all
  have hres := hind m (σinv.firstReturnTime_pos q y) hm_no
  rw [hfp_eq]
  exact hres

theorem realComponentRG_inUpper_facePerm {d₀ : (realFullRG Φ).D} (x : (Φ.realComponentRG d₀).D) :
    Φ.slitInUpper (((Φ.realComponentRG d₀).facePerm x).1.1) = Φ.slitInUpper x.1.1 := by
  have hfp : ((Φ.realComponentRG d₀).facePerm x).1 = (realFullRG Φ).facePerm x.1 :=
    (realFullRG Φ).restrict_facePerm_apply
      (fun d ↦ (realFullRG Φ).componentOf d = (realFullRG Φ).componentOf d₀)
      (fun d ↦ by rw [RibbonGraph.componentOf_rot])
      (fun d ↦ by rw [RibbonGraph.componentOf_edgeRev]) x
  rw [hfp]
  exact (facePerm_realFullRG_props Φ x.1).2

theorem realComponentRG_isFwd_facePerm {d₀ : (realFullRG Φ).D} (x : (Φ.realComponentRG d₀).D) :
    (!(((Φ.realComponentRG d₀).facePerm x).1.1).1) = !(x.1.1).1 := by
  have hfp : ((Φ.realComponentRG d₀).facePerm x).1 = (realFullRG Φ).facePerm x.1 :=
    (realFullRG Φ).restrict_facePerm_apply
      (fun d ↦ (realFullRG Φ).componentOf d = (realFullRG Φ).componentOf d₀)
      (fun d ↦ by rw [RibbonGraph.componentOf_rot])
      (fun d ↦ by rw [RibbonGraph.componentOf_edgeRev]) x
  rw [hfp, (facePerm_realFullRG_props Φ x.1).1]

theorem realComponentRG_isFwd_edgeRev {d₀ : (realFullRG Φ).D} (x : (Φ.realComponentRG d₀).D) :
    (!(((Φ.realComponentRG d₀).edgeRev x).1.1).1) = !(!(x.1.1).1) := by
  have hx : Φ.isRealDart x.1.1 = true := x.1.2
  have hev : (((Φ.realComponentRG d₀).edgeRev x).1.1) = Φ.slitSphereRG.edgeRev x.1.1 := rfl
  rcases h : x.1.1 with ⟨b, s, t⟩
  rw [h] at hx
  cases t with
  | real j =>
    rw [hev, h]
    change (!((Φ.slitSphereRG.edgeRev ((b, s, .real j) : Φ.slitSphereRG.D)).1)) = !(!b)
    cases b <;> rfl
  | slitRight i => simp at hx
  | slitLeft i => simp at hx

theorem realComponentRG_isFwd_conjD {d₀ : (realFullRG Φ).D} (hd₀ : Φ.slitConjD d₀.1 = d₀.1)
    (x : (Φ.realComponentRG d₀).D) :
    (!(((Φ.realComponentConjD hd₀ x).1.1).1)) = !(x.1.1).1 := by
  have hx : Φ.isRealDart x.1.1 = true := x.1.2
  have hcd : (((Φ.realComponentConjD hd₀ x).1.1)) = Φ.slitConjD x.1.1 := rfl
  rcases h : x.1.1 with ⟨b, s, t⟩
  rw [h] at hx
  cases t with
  | real j =>
    rw [hcd, h]
    change (!((Φ.slitConjD ((b, s, .real j) : Φ.slitSphereRG.D)).1)) = !b
    cases b <;> rfl
  | slitRight i => simp at hx
  | slitLeft i => simp at hx

private theorem realComponentRG_rot_zpow_val {d₀ : (realFullRG Φ).D}
    (x : (Φ.realComponentRG d₀).D) (m : ℤ) :
    (((Φ.realComponentRG d₀).rot ^ m) x).1 = ((realFullRG Φ).rot ^ m) x.1 :=
  semiconj_zpow (fun z : (Φ.realComponentRG d₀).D ↦
    (realFullRG Φ).restrict_rot_apply _ _ _ z) m x

theorem realComponentRG_vertexOf_eq_iff {d₀ : (realFullRG Φ).D} (x y : (Φ.realComponentRG d₀).D) :
    (Φ.realComponentRG d₀).vertexOf x = (Φ.realComponentRG d₀).vertexOf y ↔
      Φ.slitSphereRG.vertexOf x.1.1 = Φ.slitSphereRG.vertexOf y.1.1 := by
  rw [RibbonGraph.vertexOf_eq_vertexOf_iff, Φ.slitSphereRG.vertexOf_eq_vertexOf_iff]
  have hsub : (Φ.realComponentRG d₀).rot.SameCycle x y ↔
      (realFullRG Φ).rot.SameCycle x.1 y.1 :=
    ⟨fun ⟨k, hk⟩ ↦ ⟨k, (realComponentRG_rot_zpow_val Φ x k).symm.trans (congrArg Subtype.val hk)⟩,
     fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext ((realComponentRG_rot_zpow_val Φ x k).trans hk)⟩⟩
  rw [hsub]
  exact Equiv.Perm.sameCycle_firstReturn_iff Φ.slitSphereRG.rot (fun d ↦ Φ.isRealDart d = true)

theorem realComponentRG_vertexDegree_eq {d₀ : (realFullRG Φ).D}
    (x : (Φ.realComponentRG d₀).D) :
    (Φ.realComponentRG d₀).vertexDegree ((Φ.realComponentRG d₀).vertexOf x) =
      2 * localMultiplicity Φ.map (Φ.vertexTarget (Φ.slitSphereRG.vertexOf x.1.1)) := by
  rw [(Φ.realComponentRG d₀).vertexDegree_vertexOf_eq_minimalPeriod,
    ← Φ.minimalPeriod_firstReturn_isRealDart x.1]
  change Function.minimalPeriod (Φ.realComponentRG d₀).rot x =
    Function.minimalPeriod (realFullRG Φ).rot x.1
  rw [← (Φ.realComponentRG d₀).rot.ncard_setOf_sameCycle x,
    ← (realFullRG Φ).rot.ncard_setOf_sameCycle x.1]
  have him : {y : (realFullRG Φ).D | (realFullRG Φ).rot.SameCycle x.1 y} =
      Subtype.val '' {y : (Φ.realComponentRG d₀).D |
        (Φ.realComponentRG d₀).rot.SameCycle x y} := by
    ext y
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨((Φ.realComponentRG d₀).rot ^ k) x, ⟨k, rfl⟩,
      (realComponentRG_rot_zpow_val Φ x k).trans hk⟩, ?_⟩
    rintro ⟨y', ⟨k, rfl⟩, rfl⟩
    exact ⟨k, (realComponentRG_rot_zpow_val Φ x k).symm⟩
  rw [him, Set.ncard_image_of_injective _ Subtype.val_injective]
  rfl

/-- `Φ.vertexTarget` commutes with `slitConjD` on every real dart of `Φ.slitSphereRG`. -/
theorem vertexTarget_slitConjD_of_isRealDart {d : Φ.slitSphereRG.D} (hd : Φ.isRealDart d = true) :
    Φ.vertexTarget (Φ.slitSphereRG.vertexOf (Φ.slitConjD d)) =
      RealDessin.conjProj (Φ.vertexTarget (Φ.slitSphereRG.vertexOf d)) := by
  classical
  have htrue : ∀ (j : Fin (Φ.numRealVals + 1)) (s : Φ.Sheet),
      Φ.vertexTarget (Φ.slitSphereRG.vertexOf
        (Φ.slitConjD ((true, s, .real j) : Φ.slitSphereRG.D))) =
      RealDessin.conjProj (Φ.vertexTarget (Φ.slitSphereRG.vertexOf
        ((true, s, .real j) : Φ.slitSphereRG.D))) := by
    intro j s
    have hcd : Φ.slitConjD ((true, s, .real j) : Φ.slitSphereRG.D) =
        ((true, Φ.realGluePerm j s, .real j) : Φ.slitSphereRG.D) := rfl
    rw [hcd]
    by_cases h0 : j.1 = 0
    · obtain rfl : j = 0 := Fin.ext h0
      have hmin : ∀ᶠ r in 𝓝[>] (0 : ℝ), -r⁻¹ ∈ Φ.realIntervalSet 0 := by
        let x₀ := (Φ.realVal ⟨0, by have := Φ.two_le_numRealVals; omega⟩).1
        have hpos : (0 : ℝ) < (|x₀| + 1)⁻¹ := inv_pos.mpr (by positivity)
        filter_upwards [Ioo_mem_nhdsGT hpos] with r hr
        rw [Φ.realIntervalSet_def, dite_eq_left (Fin.val_zero _), Set.mem_Iio]
        have hlt : |x₀| + 1 < r⁻¹ := (lt_inv_comm₀ hr.1 (by positivity)).mp hr.2
        have h1 : -|x₀| ≤ x₀ := neg_abs_le x₀
        linarith
      let g : ℝ → OnePoint ℂ := fun r ↦
        if hr : -r⁻¹ ∈ Φ.realIntervalSet 0 then
          Φ.liftRealStrip 0 s ⟨((-r⁻¹ : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem hr⟩
        else ∞
      have hg_tend := (Φ.vertexTarget_tendsto_of_realDart_true (s := s) (j := 0)).1 rfl g
        (hmin.mono fun r hr ↦ ⟨hr, by simp [g, hr]⟩)
      have hconj_tend : Tendsto (fun r ↦ RealDessin.conjProj (g r)) (𝓝[>] 0)
          (𝓝 (RealDessin.conjProj (Φ.vertexTarget
            (Φ.slitSphereRG.vertexOf ((true, s, .real 0) : Φ.slitSphereRG.D))))) := by
        have ht := RealDessin.conjProjHomeomorph.continuous.continuousAt.tendsto.comp hg_tend
        rw [RealDessin.conjProjHomeomorph_apply] at ht
        exact ht.congr (fun r ↦ RealDessin.conjProjHomeomorph_apply _)
      have hg'_tend := (Φ.vertexTarget_tendsto_of_realDart_true
          (s := Φ.realGluePerm 0 s) (j := 0)).1 rfl
          (fun r ↦ RealDessin.conjProj (g r)) (hmin.mono fun r hr ↦ ⟨hr, by
            simp only [g, hr, ↓reduceDIte]
            have hc := Φ.conjProj_liftRealStrip 0 (Φ.realGluePerm 0 s)
              ⟨((-r⁻¹ : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem hr⟩
            rw [Φ.realGluePerm_apply_apply] at hc
            simpa using hc⟩)
      exact tendsto_nhds_unique hg'_tend hconj_tend
    · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero h0
      let m : Fin Φ.numRealVals := ⟨j.1 - 1, by omega⟩
      have hm_eq : j.1 = m.1 + 1 := by dsimp [m]; omega
      let gap : ℝ := if hk : m.1 + 1 < Φ.numRealVals then
        (Φ.realVal ⟨m.1 + 1, hk⟩).1 - (Φ.realVal m).1 else 1
      have hgap : 0 < gap := by
        dsimp only [gap]; split_ifs with hk
        · exact sub_pos.mpr (Φ.realVal.strictMono (Fin.mk_lt_mk.mpr (by omega)))
        · norm_num
      have hmin : ∀ᶠ r in 𝓝[>] (0 : ℝ), (Φ.realVal m).1 + r ∈ Φ.realIntervalSet j := by
        filter_upwards [Ioo_mem_nhdsGT hgap] with r hr
        rw [Φ.realIntervalSet_def, dite_eq_right h0]
        by_cases hK : j.1 < Φ.numRealVals
        · rw [dite_eq_left hK]
          have hgap_eq : gap = (Φ.realVal ⟨j.1, hK⟩).1 - (Φ.realVal m).1 := by
            dsimp only [gap]
            rw [dite_eq_left (show m.1 + 1 < Φ.numRealVals by omega)]
            rw [show (⟨m.1 + 1, show m.1 + 1 < Φ.numRealVals by omega⟩ : Fin Φ.numRealVals) =
              ⟨j.1, hK⟩ from Fin.ext (by dsimp [m]; omega)]
          have hm_idx : (⟨j.1 - 1, by omega⟩ : Fin Φ.numRealVals) = m := rfl
          rw [hm_idx]
          exact ⟨by linarith [hr.1], by linarith [hr.2, hgap_eq]⟩
        · rw [dite_eq_right hK]
          have hm_last : (⟨Φ.numRealVals - 1, by have := Φ.two_le_numRealVals; omega⟩ :
              Fin Φ.numRealVals) = m := Fin.ext (by dsimp [m]; omega)
          rw [hm_last, Set.mem_Ioi]; linarith [hr.1]
      let g : ℝ → OnePoint ℂ := fun r ↦
        if hr : (Φ.realVal m).1 + r ∈ Φ.realIntervalSet j then
          Φ.liftRealStrip j s ⟨(((Φ.realVal m).1 + r : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem hr⟩
        else ∞
      have hg_tend := (Φ.vertexTarget_tendsto_of_realDart_true (s := s) (j := j)).2 m hm_eq g
        (hmin.mono fun r hr ↦ ⟨hr, by simp [g, hr]⟩)
      have hconj_tend : Tendsto (fun r ↦ RealDessin.conjProj (g r)) (𝓝[>] 0)
          (𝓝 (RealDessin.conjProj (Φ.vertexTarget
            (Φ.slitSphereRG.vertexOf ((true, s, .real j) : Φ.slitSphereRG.D))))) := by
        have ht := RealDessin.conjProjHomeomorph.continuous.continuousAt.tendsto.comp hg_tend
        rw [RealDessin.conjProjHomeomorph_apply] at ht
        exact ht.congr (fun r ↦ RealDessin.conjProjHomeomorph_apply _)
      have hg'_tend := (Φ.vertexTarget_tendsto_of_realDart_true
          (s := Φ.realGluePerm j s) (j := j)).2 m hm_eq
          (fun r ↦ RealDessin.conjProj (g r)) (hmin.mono fun r hr ↦ ⟨hr, by
            simp only [g, hr, ↓reduceDIte]
            have hc := Φ.conjProj_liftRealStrip j (Φ.realGluePerm j s)
              ⟨(((Φ.realVal m).1 + r : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem hr⟩
            rw [Φ.realGluePerm_apply_apply] at hc
            simpa using hc⟩)
      exact tendsto_nhds_unique hg'_tend hconj_tend
  rcases h : d with ⟨b, s, t⟩
  cases t with
  | slitRight i => simp [h] at hd
  | slitLeft i => simp [h] at hd
  | real j =>
    cases b with
    | true => exact htrue j s
    | false =>
      have hcd_eq : ∀ u v : Φ.slitSphereRG.D,
          Φ.slitSphereRG.vertexOf u = Φ.slitSphereRG.vertexOf v →
          Φ.slitSphereRG.vertexOf (Φ.slitConjD u) = Φ.slitSphereRG.vertexOf (Φ.slitConjD v) := by
        intro u v huv
        rw [Φ.slitSphereRG.vertexOf_eq_vertexOf_iff] at huv ⊢
        obtain ⟨k, rfl⟩ := huv
        refine ⟨-k, ?_⟩
        rw [zpow_neg, ← inv_zpow]
        exact (semiconj_zpow Φ.slitConjD_rot k u).symm
      by_cases hK : j.1 < Φ.numRealVals
      · let m : Fin Φ.numRealVals := ⟨j.1, hK⟩
        let s' := Φ.realGluePerm j s
        let u : Φ.slitSphereRG.D := (true, s', .real ⟨m.1 + 1, Nat.add_lt_add_right m.2 1⟩)
        have huv : Φ.slitSphereRG.vertexOf u =
            Φ.slitSphereRG.vertexOf ((false, s, .real j) : Φ.slitSphereRG.D) := by
          have hs := Φ.realDartOf_step m s' 0
          rw [dite_eq_left (by decide : (0 : Fin 2).1 + 1 < 2)] at hs
          have h0 : Φ.realDartOf m s' 0 = u := by
            simp only [realDartOf_def, Fin.val_zero, ↓reduceIte]
            exact congrArg (fun x ↦ ((true, s', .real x) : Φ.slitSphereRG.D)) (Fin.ext rfl)
          have h1 : Φ.realDartOf m s' ⟨(0 : Fin 2).1 + 1, by decide⟩ =
              ((false, s, .real j) : Φ.slitSphereRG.D) := by
            simp only [realDartOf_def, Fin.val_zero, zero_add, one_ne_zero, ↓reduceIte, s']
            rw [show (⟨m.1, Nat.lt_succ_of_lt m.2⟩ : Fin (Φ.numRealVals + 1)) = j from Fin.ext rfl,
              Φ.realGluePerm_apply_apply]
          rw [h0, h1] at hs
          rw [← hs, Φ.slitSphereRG.vertexOf_rot]
        rw [← huv, hcd_eq _ _ huv.symm]
        exact htrue ⟨m.1 + 1, Nat.add_lt_add_right m.2 1⟩ s'
      · obtain rfl : j = ⟨Φ.numRealVals, Nat.lt_add_one _⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.2) (not_lt.mp hK))
        let s' := Φ.realGluePerm 0 (Φ.slitProd s)
        let u : Φ.slitSphereRG.D := (true, s', .real 0)
        have hfr := Φ.firstReturn_isRealDart_false_last s
        have hsc : Φ.slitSphereRG.rot.SameCycle
            ((false, s, .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) : Φ.slitSphereRG.D) u := by
          have hcy : (Φ.slitSphereRG.rot.firstReturn (fun x ↦ Φ.isRealDart x = true)).SameCycle
              ⟨((false, s, .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) : Φ.slitSphereRG.D), rfl⟩
              ⟨u, rfl⟩ := ⟨1, by simpa [s', u] using hfr⟩
          exact (Equiv.Perm.sameCycle_firstReturn_iff _ _).mp hcy
        have huv : Φ.slitSphereRG.vertexOf u =
            Φ.slitSphereRG.vertexOf
              ((false, s, .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) : Φ.slitSphereRG.D) :=
          Φ.slitSphereRG.vertexOf_eq_vertexOf_iff.mpr hsc.symm
        rw [← huv, hcd_eq _ _ huv.symm]
        exact htrue 0 s'

end RealHolomorphicCover

end Papers.arxiv_2409_01651
