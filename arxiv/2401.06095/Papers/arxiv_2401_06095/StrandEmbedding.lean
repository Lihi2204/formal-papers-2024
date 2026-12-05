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

public import Papers.arxiv_2401_06095.ChromaticBasis
public import Papers.arxiv_2401_06095.PartitionBlocks

/-!
# Left Strand-Prepending Algebra Embeddings on the Chromatic Algebra

This module constructs the left strand-prepending algebra homomorphisms
`prependAlgHom c m : ChromaticAlgebra m →ₐ[ChromaticField] ChromaticAlgebra (c + m)` together with
order-congruence equivalences `congrAlgEquiv` and their action on `beta` basis elements, for Ethan
Yi-Heng Liu, *On the Structure and Generators of the $n$th-order Chromatic Algebra*
(`arXiv:2401.06095v1`), proved under standard Lean axioms.

## Main declarations

* `congrAlgEquiv` and `congrAlgEquiv_beta`: order-congruence algebra equivalence along `m₁ = m₂`.
* `reachesExtOrInner_iff_exists_pow_stackStep`: characterization of `ReachesExtOrInner A B` via
  iterates of `stackStep A B`.
* `prependOneAlgHom`, `prependAlgHom`, and `prependAlgHom_beta`: algebra homomorphisms prepending
  one or `c` vertical strands on the left of a chromatic diagram.

## Source correspondence

* `arXiv:2401.06095v1`, Section 5: embedding lower
  order chromatic algebras by prepending vertical strands on the left.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_06095

open Equiv

/-! ### 1. Order Congruence and `stackStep` Reachability -/

/-- Algebra equivalence between `ChromaticAlgebra m₁` and `ChromaticAlgebra m₂` along `m₁ = m₂`. -/
noncomputable def congrAlgEquiv {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    ChromaticAlgebra m₁ ≃ₐ[ChromaticField] ChromaticAlgebra m₂ :=
  h ▸ AlgEquiv.refl

theorem congrAlgEquiv_beta {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (π : SingletonFreeNoncrossingPartition (2 * m₁)) :
    congrAlgEquiv h (basisElem m₁ (beta m₁ π)) =
      basisElem m₂ (beta m₂ (π.congr (congrArg (2 * ·) h))) := by
  subst h
  have h1 : π.congr rfl = π := by
    apply SingletonFreeNoncrossingPartition.ext
    apply Finpartition.ext
    simp
  rw [h1]; rfl

/-- Equivalence of connected components induced by a ribbon-graph isomorphism. -/
noncomputable def isoConnCompEquiv {N₁ N₂ : PaperLib.RibbonGraph.{0}}
    (f : N₁.Iso N₂) : N₁.ConnectedComponent ≃ N₂.ConnectedComponent := by
  have hiff : ∀ a b : N₁.D,
      N₁.componentOf a = N₁.componentOf b ↔
        N₂.componentOf (f.dart a) = N₂.componentOf (f.dart b) := fun a b ↦ by
    rw [N₁.componentOf_eq_componentOf_iff, N₂.componentOf_eq_componentOf_iff]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨f.monodromyGroupEquiv g, ?_⟩,
      fun ⟨g, hg⟩ ↦ ⟨f.monodromyGroupEquiv.symm g, f.dart.injective ?_⟩⟩
    · exact (congrArg (fun σ : Perm N₂.D ↦ σ (f.dart b))
        (f.coe_monodromyGroupEquiv_apply g)).trans (by simp [Equiv.permCongr_apply, hg])
    · have hc := congrArg (fun σ : Perm N₂.D ↦ σ (f.dart b))
        (f.coe_monodromyGroupEquiv_apply (f.monodromyGroupEquiv.symm g))
      rw [MulEquiv.apply_symm_apply] at hc
      simpa [Equiv.permCongr_apply] using hc.symm.trans hg
  exact Equiv.ofBijective
    (Quotient.map f.dart fun x y h ↦ Quotient.exact ((hiff x y).mp (Quotient.sound h)))
    ⟨Quotient.ind₂ fun x y h ↦ (hiff x y).mpr (Quotient.sound (Quotient.exact h)),
      Quotient.ind fun y ↦ ⟨N₁.componentOf (f.dart.symm y),
        by change N₂.componentOf (f.dart (f.dart.symm y)) = N₂.componentOf y; simp⟩⟩

theorem finRotate_inv_val_aux {m : ℕ} (hm : 0 < m) (k : Fin m) :
    ((finRotate m)⁻¹ k).val = if k.val = 0 then m - 1 else k.val - 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hcoe := congrArg Fin.val (show k = finRotate (r + 1) ((finRotate (r + 1))⁻¹ k) by simp)
  rw [coe_finRotate] at hcoe
  split_ifs at hcoe with hlast
  · have hl : ((finRotate (r + 1))⁻¹ k).val = r := congrArg Fin.val hlast
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcoe), hl]; omega
  · have hlt : ((finRotate (r + 1))⁻¹ k).val < r := by
      have := ((finRotate (r + 1))⁻¹ k).isLt
      have hne : ((finRotate (r + 1))⁻¹ k).val ≠ r := fun h ↦ hlast (Fin.ext h)
      omega
    have hne0 : k.val ≠ 0 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne0)]; omega

/-- A dart `x : StackDart n A B` reaches an exterior or interior dart in `midRibbonGraph A B` if
and only if some nonnegative power of `stackStep A B` sends `x` into `IsExtOrInner`. -/
theorem reachesExtOrInner_iff_exists_pow_stackStep {n : ℕ} (A B : PreDiagram n)
    (x : StackDart n A B) :
    ReachesExtOrInner A B x ↔ ∃ k : ℕ, IsExtOrInner (((stackStep A B) ^ k) x) := by
  let P : StackDart n A B → Prop := fun w ↦ ∃ k : ℕ, IsExtOrInner (((stackStep A B) ^ k) w)
  have hbwd : ∀ (k : ℕ) (w : StackDart n A B),
      IsExtOrInner (((stackStep A B) ^ k) w) → ReachesExtOrInner A B w := by
    intro k
    induction k with
    | zero =>
      intro w hw; rw [pow_zero, Perm.one_apply] at hw
      exact reachesExtOrInner_of_isExtOrInner hw
    | succ k ih =>
      intro w hw
      by_cases hx : IsExtOrInner w
      · exact reachesExtOrInner_of_isExtOrInner hx
      · rw [pow_succ, Perm.mul_apply] at hw
        have h1 : ReachesExtOrInner A B (stackStep A B w) := ih (stackStep A B w) hw
        have h2 : stackStep A B w = (midRibbonGraph A B).edgeRev ((midRibbonGraph A B).rot w) := by
          rw [stackStep_def, Perm.mul_apply, midRibbonGraph_rot_of_not_isExtOrInner A B hx]
          rfl
        exact (reachesExtOrInner_rot_iff A B w).mp
          ((reachesExtOrInner_edgeRev_iff A B _).mp (h2 ▸ h1))
  refine ⟨fun hreach ↦ ?_, fun ⟨k, hk⟩ ↦ hbwd k x hk⟩
  let N := Fintype.card (Perm (StackDart n A B))
  have hN : 1 ≤ N := Fintype.card_pos
  let s : ℕ := N - 1
  have hs_inv : (stackStep A B) ^ s = (stackStep A B)⁻¹ := by
    apply mul_left_cancel (a := stackStep A B)
    have hpow : stackStep A B * (stackStep A B) ^ s = (stackStep A B) ^ N := by
      conv_rhs => rw [← Nat.sub_add_cancel hN, pow_succ']
    rw [hpow, pow_card_eq_one, mul_inv_cancel]
  have hstep_inv : ∀ w : StackDart n A B,
      midSwap (stackStep A B w) = ((stackStep A B) ^ s) (midSwap w) := fun w ↦ by
    rw [hs_inv, stackStep_def, mul_inv_rev, Perm.mul_apply, Perm.mul_apply]
    have he_inv : (A.edgeRev.sumCongr B.edgeRev)⁻¹ = A.edgeRev.sumCongr B.edgeRev :=
      Perm.ext fun z ↦ (A.edgeRev.sumCongr B.edgeRev).symm_apply_eq.mpr <| by
        rcases z with z | z
        · exact congrArg Sum.inl (A.edgeRev_edgeRev z).symm
        · exact congrArg Sum.inr (B.edgeRev_edgeRev z).symm
    have hm_inv : (midSwap (A := A) (B := B))⁻¹ = midSwap :=
      Perm.ext fun z ↦ midSwap.symm_apply_eq.mpr (midSwap_involutive z).symm
    rw [he_inv, hm_inv]
  have hconj : ∀ (k : ℕ) (w : StackDart n A B),
      midSwap (((stackStep A B) ^ k) w) = ((stackStep A B) ^ (s * k)) (midSwap w) := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [pow_succ, Perm.mul_apply, ih (stackStep A B w), hstep_inv w, ← Perm.mul_apply,
        ← pow_add, Nat.mul_succ]
  have hP_mid : ∀ w : StackDart n A B, P w → P (midSwap w) := fun w ⟨k, hk⟩ ↦ by
    refine ⟨s * k, ?_⟩
    rw [← hconj k w, (midSwap_eq_self_iff _).mpr hk]
    exact hk
  have hP_rot_imp : ∀ w : StackDart n A B, P w → P ((midRibbonGraph A B).rot w) := fun w hw ↦ by
    by_cases hx : IsExtOrInner w
    · refine ⟨0, ?_⟩
      change IsExtOrInner ((midRibbonGraph A B).rot w)
      rw [midRibbonGraph_rot_of_isExtOrInner A B hx]
      exact (extOrInnerEquiv.symm _).2
    · rw [midRibbonGraph_rot_of_not_isExtOrInner A B hx]
      exact hP_mid w hw
  have hP_rev_imp : ∀ w : StackDart n A B, P w → P ((midRibbonGraph A B).edgeRev w) :=
    fun w ⟨k, hk⟩ ↦ by
      let ew : StackDart n A B := (A.edgeRev.sumCongr B.edgeRev) w
      have h1 : stackStep A B (midSwap ew) = w := by
        rw [stackStep_def, Perm.mul_apply, midSwap_involutive]
        exact (TauCeti.isPerfectMatching_iff.mp
          (isPerfectMatching_sumCongr A.isPerfectMatching_edgeRev B.isPerfectMatching_edgeRev)).1 w
      have hpm : P (midSwap ew) := ⟨k + 1, by rw [pow_succ, Perm.mul_apply, h1]; exact hk⟩
      have hp2 := hP_mid (midSwap ew) hpm
      rwa [midSwap_involutive] at hp2
  have hperm_iff : ∀ (ρ : Perm (StackDart n A B)), (∀ w, P w → P (ρ w)) → ∀ w, P (ρ w) ↔ P w :=
    fun ρ hρ w ↦ by
      refine ⟨fun hrw ↦ ?_, hρ w⟩
      have hN' : 1 ≤ Fintype.card (Perm (StackDart n A B)) := Fintype.card_pos
      have hiter : ∀ (m : ℕ) (z : StackDart n A B), P z → P ((ρ ^ m) z) := fun m ↦ by
        induction m with
        | zero => intro z hz; simpa using hz
        | succ m ih => intro z hz; rw [pow_succ', Perm.mul_apply]; exact hρ _ (ih z hz)
      have hp := hiter (Fintype.card (Perm (StackDart n A B)) - 1) (ρ w) hrw
      have hpow : (ρ ^ (Fintype.card (Perm (StackDart n A B)) - 1)) (ρ w) = w := by
        rw [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hN', pow_card_eq_one, Perm.one_apply]
      rwa [hpow] at hp
  obtain ⟨y, hy, hcomp⟩ := (reachesExtOrInner_iff A B x).mp hreach
  obtain ⟨g, hg⟩ := (midRibbonGraph A B).componentOf_eq_componentOf_iff.mp hcomp
  have hg_mem : g.1 ∈ Subgroup.closure
      ({(midRibbonGraph A B).rot, (midRibbonGraph A B).edgeRev} : Set (Perm (StackDart n A B))) :=
    (midRibbonGraph A B).monodromyGroup_def ▸ g.2
  have hwalk : ∀ τ ∈ Subgroup.closure
      ({(midRibbonGraph A B).rot, (midRibbonGraph A B).edgeRev} : Set (Perm (StackDart n A B))),
      ∀ z : StackDart n A B, P (τ z) ↔ P z := fun τ hτ ↦
    Subgroup.closure_induction
      (fun ρ hρ z ↦ by
        rcases hρ with rfl | rfl
        · exact hperm_iff _ hP_rot_imp z
        · exact hperm_iff _ hP_rev_imp z)
      (fun _ ↦ Iff.rfl)
      (fun _ _ _ _ i₁ i₂ z ↦ (i₁ _).trans (i₂ z))
      (fun ρ _ ih z ↦ by simpa using (ih (ρ⁻¹ z)).symm) hτ
  have hyP : P (g.1 y) := (hwalk g.1 hg_mem y).mpr ⟨0, hy⟩
  rwa [hg] at hyP

/-! ### 2. Left Single-Strand Prepending Homomorphism `prependOneAlgHom` -/

private def strandRibbonGraph : PaperLib.RibbonGraph.{0} where
  D := Bool
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.swap false true
  edgeRev := Equiv.swap false true
  isPerfectMatching_edgeRev := TauCeti.isPerfectMatching_iff.mpr
    ⟨fun b ↦ by cases b <;> rfl, fun b ↦ by cases b <;> decide⟩

private theorem isComponentPlanar_strandRibbonGraph : IsComponentPlanar strandRibbonGraph := by
  let M := strandRibbonGraph
  have hsc : ∀ x : Bool, M.rot.SameCycle false x := fun
    | false => Perm.SameCycle.refl _ _
    | true => ⟨1, rfl⟩
  have hV : M.vertexCount = 1 := by
    rw [M.vertexCount_def, Fintype.card_eq_one_iff]
    exact ⟨M.vertexOf false, fun v ↦ by
      obtain ⟨x, rfl⟩ := M.vertexOf_surjective v
      exact (M.vertexOf_eq_vertexOf_iff.mpr (hsc x)).symm⟩
  have hE : M.edgeCount = 1 := by
    have h2 := M.two_mul_edgeCount
    change 2 * M.edgeCount = Fintype.card Bool at h2; simp at h2; omega
  have hfp : M.facePerm = 1 := by
    ext b; rw [M.facePerm_eq_rot_inv_mul_edgeRev]; cases b <;> rfl
  have hF : M.faceCount = 2 := by
    rw [M.faceCount_def]
    refine Fintype.card_eq.mpr ⟨Equiv.ofBijective M.faceOf ⟨fun x y h ↦ ?_, M.faceOf_surjective⟩⟩
    obtain ⟨m, hm⟩ := M.faceOf_eq_faceOf_iff.mp h
    rw [hfp, one_zpow] at hm; exact hm
  have hC : M.componentCount = 1 := by
    rw [← M.isConnected_iff_componentCount_eq_one, M.isConnected_iff]
    refine ⟨⟨false⟩, ⟨fun x y ↦ ?_⟩⟩
    obtain ⟨m, hm⟩ := (hsc x).symm.trans (hsc y)
    exact ⟨⟨M.rot ^ m, Subgroup.zpow_mem _ M.rot_mem_monodromyGroup m⟩, hm⟩
  rw [isComponentPlanar_iff, M.eulerChar_def, hV, hE, hF, hC]; rfl

/-- Auxiliary dart equivalence for prepending one vertical strand on the left. -/
@[expose] def prependOneAugEquiv (m : ℕ) (D : Type*) :
    Bool ⊕ (Fin (2 * m) ⊕ D) ≃ Fin (2 * (1 + m)) ⊕ D where
  toFun
    | Sum.inl false => Sum.inl (bottomPt (1 + m) ⟨0, by omega⟩)
    | Sum.inl true => Sum.inl (topPt (1 + m) ⟨0, by omega⟩)
    | Sum.inr (Sum.inl x) => Sum.inl (shiftMid 1 m x)
    | Sum.inr (Sum.inr d) => Sum.inr d
  invFun
    | Sum.inl k =>
      if hk0 : k.val = 0 then Sum.inl false
      else if hktop : k.val = 2 * m + 1 then Sum.inl true
      else Sum.inr (Sum.inl ⟨k.val - 1, by omega⟩)
    | Sum.inr d => Sum.inr (Sum.inr d)
  left_inv
    | Sum.inl false => by simp
    | Sum.inl true => by
      dsimp only
      have hne0 : (topPt (1 + m) ⟨0, by omega⟩).val ≠ 0 := by simp; omega
      have htop : (topPt (1 + m) ⟨0, by omega⟩).val = 2 * m + 1 := by simp; omega
      rw [dite_eq_right_of_eq_false (eq_false hne0), dite_eq_left_of_eq_true (eq_true htop)]
    | Sum.inr (Sum.inl x) => by
      dsimp only
      have hne0 : (shiftMid 1 m x).val ≠ 0 := by simp
      have hnetop : (shiftMid 1 m x).val ≠ 2 * m + 1 := by have := x.isLt; simp; omega
      rw [dite_eq_right_of_eq_false (eq_false hne0), dite_eq_right_of_eq_false (eq_false hnetop)]
      congr 2; ext; simp
    | Sum.inr (Sum.inr _) => rfl
  right_inv
    | Sum.inl k => by
      dsimp only
      by_cases hk0 : k.val = 0
      · rw [dite_eq_left_of_eq_true (eq_true hk0)]
        exact congrArg Sum.inl (Fin.ext (by simp [hk0]))
      · rw [dite_eq_right_of_eq_false (eq_false hk0)]
        by_cases hktop : k.val = 2 * m + 1
        · rw [dite_eq_left_of_eq_true (eq_true hktop)]
          exact congrArg Sum.inl (Fin.ext (by simp [hktop]; omega))
        · rw [dite_eq_right_of_eq_false (eq_false hktop)]
          exact congrArg Sum.inl (Fin.ext (by simp; omega))
    | Sum.inr _ => rfl

/-- Edge-reversal permutation after prepending one outer vertical strand on the left. -/
@[expose] def prependOneEdgeRev {m : ℕ} (G : PreDiagram m) : Perm (Fin (2 * (1 + m)) ⊕ G.D) :=
  (prependOneAugEquiv m G.D).permCongr ((Equiv.swap false true).sumCongr G.edgeRev)

private theorem prependOneEdgeRev_bottom0 {m : ℕ} (G : PreDiagram m) :
    prependOneEdgeRev G (Sum.inl (bottomPt (1 + m) ⟨0, by omega⟩)) =
      Sum.inl (topPt (1 + m) ⟨0, by omega⟩) := by
  change prependOneAugEquiv m G.D
    (((Equiv.swap false true).sumCongr G.edgeRev)
      ((prependOneAugEquiv m G.D).symm (prependOneAugEquiv m G.D (Sum.inl false)))) = _
  rw [Equiv.symm_apply_apply]; rfl

private theorem prependOneEdgeRev_top0 {m : ℕ} (G : PreDiagram m) :
    prependOneEdgeRev G (Sum.inl (topPt (1 + m) ⟨0, by omega⟩)) =
      Sum.inl (bottomPt (1 + m) ⟨0, by omega⟩) := by
  change prependOneAugEquiv m G.D
    (((Equiv.swap false true).sumCongr G.edgeRev)
      ((prependOneAugEquiv m G.D).symm (prependOneAugEquiv m G.D (Sum.inl true)))) = _
  rw [Equiv.symm_apply_apply]; rfl

private theorem prependOneEdgeRev_inr_shift {m : ℕ} (G : PreDiagram m) (z : Fin (2 * m) ⊕ G.D) :
    prependOneEdgeRev G (prependOneAugEquiv m G.D (Sum.inr z)) =
      prependOneAugEquiv m G.D (Sum.inr (G.edgeRev z)) := by
  dsimp only [prependOneEdgeRev]
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl

theorem isPerfectMatching_prependOneEdgeRev {m : ℕ} (G : PreDiagram m) :
    TauCeti.IsPerfectMatching (prependOneEdgeRev G) := by
  have hswap : TauCeti.IsPerfectMatching (Equiv.swap false true) :=
    TauCeti.isPerfectMatching_iff.mpr ⟨fun b ↦ by cases b <;> rfl, fun b ↦ by cases b <;> decide⟩
  obtain ⟨hinv, hne⟩ := TauCeti.isPerfectMatching_iff.mp
    (isPerfectMatching_sumCongr hswap G.isPerfectMatching_edgeRev)
  rw [TauCeti.isPerfectMatching_iff]
  refine ⟨fun y ↦ ?_, fun y hy ↦ ?_⟩
  · dsimp only [prependOneEdgeRev]
    rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply, hinv,
      Equiv.apply_symm_apply]
  · dsimp only [prependOneEdgeRev] at hy; rw [Equiv.permCongr_apply] at hy
    exact hne _ ((prependOneAugEquiv m G.D).injective (hy.trans (Equiv.apply_symm_apply _ y).symm))

theorem isPlanar_prependOne {m : ℕ} (G : PreDiagram m) :
    (augRibbonGraphAux (1 + m) G.D G.rot (prependOneEdgeRev G)
      (isPerfectMatching_prependOneEdgeRev G)).eulerChar =
      2 * ((augRibbonGraphAux (1 + m) G.D G.rot (prependOneEdgeRev G)
        (isPerfectMatching_prependOneEdgeRev G)).componentCount : ℤ) := by
  let S := sumRibbonGraph strandRibbonGraph G.augRibbonGraph
  have hcpS : IsComponentPlanar S :=
    (isComponentPlanar_sumRibbonGraph_iff _ _).mpr ⟨isComponentPlanar_strandRibbonGraph, G.isPlanar⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · let iso0 : S.Iso (augRibbonGraphAux (1 + 0) G.D G.rot (prependOneEdgeRev G)
        (isPerfectMatching_prependOneEdgeRev G)) :=
      { dart := prependOneAugEquiv 0 G.D
        map_rot := fun
          | Sum.inl false => by
            change Sum.inl (topPt 1 ⟨0, by omega⟩) =
              Sum.inl ((finRotate 2)⁻¹ (bottomPt 1 ⟨0, by omega⟩))
            congr 1; ext; rw [finRotate_inv_val_aux (by omega)]; simp
          | Sum.inl true => by
            change Sum.inl (bottomPt 1 ⟨0, by omega⟩) =
              Sum.inl ((finRotate 2)⁻¹ (topPt 1 ⟨0, by omega⟩))
            congr 1; ext; rw [finRotate_inv_val_aux (by omega)]; simp
          | Sum.inr (Sum.inl x) => Fin.elim0 x
          | Sum.inr (Sum.inr _) => rfl
        map_edgeRev := fun z ↦ by
          let z' : Bool ⊕ (Fin (2 * 0) ⊕ G.D) := z
          change prependOneAugEquiv 0 G.D (((Equiv.swap false true).sumCongr G.edgeRev) z') =
            prependOneEdgeRev G (prependOneAugEquiv 0 G.D z')
          dsimp only [prependOneEdgeRev]
          rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] }
    exact hcpS.of_iso iso0
  · let u : S.D := Sum.inl false
    let v : S.D := Sum.inr (Sum.inl ⟨2 * m - 1, by omega⟩)
    have hcomp_ne : S.componentOf u ≠ S.componentOf v := fun h ↦ by
      obtain ⟨g, hg⟩ := S.componentOf_eq_componentOf_iff.mp h
      have hleft : ∀ τ ∈ Subgroup.closure ({S.rot, S.edgeRev} : Set (Perm S.D)),
          ∀ z : S.D, z.isLeft = (τ z).isLeft := fun τ hτ ↦
        Subgroup.closure_induction (p := fun (τ : Perm S.D) _ ↦ ∀ z : S.D, z.isLeft = (τ z).isLeft)
          (fun ρ hρ z ↦ by rcases hρ with rfl | rfl <;> (rcases z with _ | _ <;> rfl))
          (fun _ ↦ rfl) (fun _ _ _ _ i₁ i₂ z ↦ (i₂ z).trans (i₁ _))
          (fun ρ _ ih z ↦ by simpa using (ih (ρ⁻¹ z)).symm) hτ
      have hl := hleft g.1 (S.monodromyGroup_def ▸ g.2) v
      rw [hg] at hl; exact Bool.noConfusion hl
    have hcpW := hcpS.withRotSwap_of_componentOf_ne hcomp_ne
    let iso : (withRotSwap S u v).Iso (augRibbonGraphAux (1 + m) G.D G.rot (prependOneEdgeRev G)
        (isPerfectMatching_prependOneEdgeRev G)) :=
      { dart := prependOneAugEquiv m G.D
        map_rot := fun z ↦ by
          have hm1 : 0 < 2 * (1 + m) := by omega
          have hm0 : 0 < 2 * m := by omega
          rcases z with b | (x | d)
          · cases b
            · have hsw : Equiv.swap u v (Sum.inl true : S.D) = (Sum.inl true : S.D) :=
                Equiv.swap_apply_of_ne_of_ne (fun h ↦ Bool.noConfusion (Sum.inl.inj h))
                  (fun h ↦ Bool.noConfusion (congrArg Sum.isLeft h))
              change prependOneAugEquiv m G.D (Equiv.swap u v (Sum.inl true : S.D)) =
                Sum.inl ((finRotate (2 * (1 + m)))⁻¹ (bottomPt (1 + m) ⟨0, by omega⟩))
              rw [hsw]
              refine congrArg Sum.inl (Fin.ext ?_)
              rw [finRotate_inv_val_aux hm1]; simp
            · change prependOneAugEquiv m G.D (Equiv.swap u v u) =
                Sum.inl ((finRotate (2 * (1 + m)))⁻¹ (topPt (1 + m) ⟨0, by omega⟩))
              rw [Equiv.swap_apply_left]
              refine congrArg Sum.inl (Fin.ext ?_)
              rw [finRotate_inv_val_aux hm1]
              have hne0 : (topPt (1 + m) ⟨0, by omega⟩).val ≠ 0 := by simp; omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false hne0)]; simp; omega
          · by_cases hx0 : x.val = 0
            · have hrx : (finRotate (2 * m))⁻¹ x = ⟨2 * m - 1, by omega⟩ := by
                ext; rw [finRotate_inv_val_aux hm0, ite_eq_left_of_eq_true _ _ (eq_true hx0)]
              have hsw : Equiv.swap u v (Sum.inr (Sum.inl ((finRotate (2 * m))⁻¹ x)) : S.D) = u :=
                (congrArg (Equiv.swap u v)
                  (show (Sum.inr (Sum.inl ((finRotate (2 * m))⁻¹ x)) : S.D) = v by
                    dsimp only [v]; rw [hrx])).trans (Equiv.swap_apply_right u v)
              change prependOneAugEquiv m G.D
                (Equiv.swap u v (Sum.inr (Sum.inl ((finRotate _)⁻¹ x)) : S.D))
                = Sum.inl ((finRotate (2 * (1 + m)))⁻¹ (shiftMid 1 m x))
              rw [hsw]
              refine congrArg Sum.inl (Fin.ext ?_)
              rw [finRotate_inv_val_aux hm1]
              have h1 : (shiftMid 1 m x).val = 1 := by simp [hx0]
              rw [h1]; simp
            · have hrx_val : ((finRotate (2 * m))⁻¹ x).val = x.val - 1 := by
                rw [finRotate_inv_val_aux hm0, ite_eq_right_of_eq_false _ _ (eq_false hx0)]
              have hne_v : (finRotate (2 * m))⁻¹ x ≠ ⟨2 * m - 1, by omega⟩ := fun h ↦ by
                have hv := congrArg Fin.val h; dsimp only at hv
                rw [hrx_val] at hv; have := x.isLt; omega
              have hsw : Equiv.swap u v (Sum.inr (Sum.inl ((finRotate (2 * m))⁻¹ x)) : S.D) =
                  (Sum.inr (Sum.inl ((finRotate (2 * m))⁻¹ x)) : S.D) :=
                Equiv.swap_apply_of_ne_of_ne
                  (fun h ↦ Bool.noConfusion (congrArg Sum.isLeft h))
                  (fun h ↦ hne_v (Sum.inl.inj (Sum.inr.inj h)))
              change prependOneAugEquiv m G.D
                (Equiv.swap u v (Sum.inr (Sum.inl ((finRotate _)⁻¹ x)) : S.D))
                = Sum.inl ((finRotate (2 * (1 + m)))⁻¹ (shiftMid 1 m x))
              rw [hsw]
              refine congrArg Sum.inl (Fin.ext ?_)
              rw [finRotate_inv_val_aux hm1]
              have hne0 : (shiftMid 1 m x).val ≠ 0 := by simp
              rw [ite_eq_right_of_eq_false _ _ (eq_false hne0)]
              change (shiftMid 1 m ((finRotate (2 * m))⁻¹ x)).val = (shiftMid 1 m x).val - 1
              rw [shiftMid_val, shiftMid_val, hrx_val]; omega
          · have hsw : Equiv.swap u v (Sum.inr (Sum.inr (G.rot d)) : S.D) =
                (Sum.inr (Sum.inr (G.rot d)) : S.D) :=
              Equiv.swap_apply_of_ne_of_ne
                (fun h ↦ Bool.noConfusion (congrArg Sum.isLeft h))
                (fun h ↦ Bool.noConfusion (congrArg Sum.isLeft (Sum.inr.inj h)))
            change prependOneAugEquiv m G.D (Equiv.swap u v (Sum.inr (Sum.inr (G.rot d)) : S.D)) =
              Sum.inr (G.rot d)
            rw [hsw]; rfl
        map_edgeRev := fun z ↦ by
          let z' : Bool ⊕ (Fin (2 * m) ⊕ G.D) := z
          change prependOneAugEquiv m G.D (((Equiv.swap false true).sumCongr G.edgeRev) z') =
            prependOneEdgeRev G (prependOneAugEquiv m G.D z')
          dsimp only [prependOneEdgeRev]
          rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] }
    exact hcpW.of_iso iso

/-- Prepend one outer vertical strand on the left of a planar pre-diagram `G : PreDiagram m`. -/
@[expose] def prependOnePreDiagram {m : ℕ} (G : PreDiagram m) : PreDiagram (1 + m) where
  D := G.D
  fintypeD := G.fintypeD
  decidableEqD := G.decidableEqD
  rot := G.rot
  edgeRev := prependOneEdgeRev G
  isPerfectMatching_edgeRev := isPerfectMatching_prependOneEdgeRev G
  isolatedVertices := G.isolatedVertices
  fintypeIsolated := G.fintypeIsolated
  decidableEqIsolated := G.decidableEqIsolated
  circles := G.circles
  fintypeCircles := G.fintypeCircles
  decidableEqCircles := G.decidableEqCircles
  isPlanar := isPlanar_prependOne G

private def prependOneIso {m : ℕ} {G₁ G₂ : PreDiagram m} (e : G₁.Iso G₂) :
    (prependOnePreDiagram G₁).Iso (prependOnePreDiagram G₂) where
  dartEquiv := e.dartEquiv
  isolatedEquiv := e.isolatedEquiv
  circleEquiv := e.circleEquiv
  map_rot := e.map_rot
  map_edgeRev z := by
    obtain ⟨w, rfl⟩ := (prependOneAugEquiv m G₁.D).surjective z
    have hcomm : ∀ u : Bool ⊕ (Fin (2 * m) ⊕ G₁.D),
        ((Equiv.refl (Fin (2 * (1 + m)))).sumCongr e.dartEquiv) (prependOneAugEquiv m G₁.D u) =
          prependOneAugEquiv m G₂.D
            (((Equiv.refl Bool).sumCongr ((Equiv.refl (Fin (2 * m))).sumCongr e.dartEquiv)) u) := by
      rintro ((_ | _) | (x | d)) <;> rfl
    rcases w with (_ | _) | w
    · exact (congrArg ((Equiv.refl (Fin (2 * (1 + m)))).sumCongr e.dartEquiv)
        (prependOneEdgeRev_bottom0 G₁)).trans (prependOneEdgeRev_bottom0 G₂).symm
    · exact (congrArg ((Equiv.refl (Fin (2 * (1 + m)))).sumCongr e.dartEquiv)
        (prependOneEdgeRev_top0 G₁)).trans (prependOneEdgeRev_top0 G₂).symm
    · let ψ := (Equiv.refl (Fin (2 * (1 + m)))).sumCongr e.dartEquiv
      exact (congrArg ψ (prependOneEdgeRev_inr_shift G₁ w)).trans
        ((hcomm (Sum.inr (G₁.edgeRev w))).trans
          ((congrArg (fun u ↦ prependOneAugEquiv m G₂.D (Sum.inr u)) (e.map_edgeRev w)).trans
            ((prependOneEdgeRev_inr_shift G₂ _).symm.trans
              (congrArg (prependOneEdgeRev G₂) (hcomm (Sum.inr w)).symm))))

private def shiftStackDart {m : ℕ} {A B : PreDiagram m} :
    StackDart m A B → StackDart (1 + m) (prependOnePreDiagram A) (prependOnePreDiagram B)
  | Sum.inl z => Sum.inl (prependOneAugEquiv m A.D (Sum.inr z))
  | Sum.inr z => Sum.inr (prependOneAugEquiv m B.D (Sum.inr z))

private theorem shiftStackDart_injective {m : ℕ} {A B : PreDiagram m} :
    Function.Injective (@shiftStackDart m A B) := by
  rintro (z₁ | z₁) (z₂ | z₂) h
  · exact congrArg Sum.inl (Sum.inr.inj ((prependOneAugEquiv m A.D).injective (Sum.inl.inj h)))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Sum.inr.inj ((prependOneAugEquiv m B.D).injective (Sum.inr.inj h)))

private theorem isExtOrInner_shiftStackDart {m : ℕ} {A B : PreDiagram m} (x : StackDart m A B) :
    IsExtOrInner (shiftStackDart x) ↔ IsExtOrInner x := by
  rcases x with (k | d) | (k | d)
  · change 1 + m ≤ (shiftMid 1 m k).val ↔ m ≤ k.val; rw [shiftMid_val]; omega
  · rfl
  · change (shiftMid 1 m k).val < 1 + m ↔ k.val < m; rw [shiftMid_val]; omega
  · rfl

private theorem midSwap_shiftStackDart {m : ℕ} {A B : PreDiagram m} (x : StackDart m A B) :
    midSwap (shiftStackDart x) = shiftStackDart (midSwap x) := by
  rcases x with (k | d) | (k | d)
  · by_cases hk : k.val < m
    · have hk' : (shiftMid 1 m k).val < 1 + m := by simp; omega
      change midSwap (Sum.inl (Sum.inl (shiftMid 1 m k))) =
        shiftStackDart (midSwap (Sum.inl (Sum.inl k)))
      rw [midSwap_inl_inl_of_lt hk', midSwap_inl_inl_of_lt hk]
      change Sum.inr (Sum.inl _) = Sum.inr (Sum.inl (shiftMid 1 m _))
      congr 2; ext; have := k.isLt; simp; omega
    · have hle : m ≤ k.val := Nat.le_of_not_lt hk
      have hle' : 1 + m ≤ (shiftMid 1 m k).val := by simp; omega
      change midSwap (Sum.inl (Sum.inl (shiftMid 1 m k))) =
        shiftStackDart (midSwap (Sum.inl (Sum.inl k)))
      rw [midSwap_inl_inl_of_le hle', midSwap_inl_inl_of_le hle]; rfl
  · exact ((midSwap_eq_self_iff (A := prependOnePreDiagram A) (B := prependOnePreDiagram B)
      (Sum.inl (Sum.inr d))).mpr trivial).trans
      (congrArg shiftStackDart
        ((midSwap_eq_self_iff (A := A) (B := B) (Sum.inl (Sum.inr d))).mpr trivial).symm)
  · by_cases hk : m ≤ k.val
    · have hk' : 1 + m ≤ (shiftMid 1 m k).val := by simp; omega
      change midSwap (Sum.inr (Sum.inl (shiftMid 1 m k))) =
        shiftStackDart (midSwap (Sum.inr (Sum.inl k)))
      rw [midSwap_inr_inl_of_le hk', midSwap_inr_inl_of_le hk]
      change Sum.inl (Sum.inl _) = Sum.inl (Sum.inl (shiftMid 1 m _))
      congr 2; ext; have := k.isLt; simp; omega
    · have hlt : k.val < m := Nat.lt_of_not_le hk
      have hlt' : (shiftMid 1 m k).val < 1 + m := by simp; omega
      change midSwap (Sum.inr (Sum.inl (shiftMid 1 m k))) =
        shiftStackDart (midSwap (Sum.inr (Sum.inl k)))
      rw [midSwap_inr_inl_of_lt hlt', midSwap_inr_inl_of_lt hlt]; rfl
  · exact ((midSwap_eq_self_iff (A := prependOnePreDiagram A) (B := prependOnePreDiagram B)
      (Sum.inr (Sum.inr d))).mpr trivial).trans
      (congrArg shiftStackDart
        ((midSwap_eq_self_iff (A := A) (B := B) (Sum.inr (Sum.inr d))).mpr trivial).symm)

private theorem edgeRev_shiftStackDart {m : ℕ} {A B : PreDiagram m} (x : StackDart m A B) :
    ((prependOneEdgeRev A).sumCongr (prependOneEdgeRev B)) (shiftStackDart x) =
      shiftStackDart ((A.edgeRev.sumCongr B.edgeRev) x) := by
  rcases x with z | z
  · exact congrArg Sum.inl (prependOneEdgeRev_inr_shift A z)
  · exact congrArg Sum.inr (prependOneEdgeRev_inr_shift B z)

private theorem stackStep_shiftStackDart {m : ℕ} {A B : PreDiagram m} (x : StackDart m A B) :
    stackStep (prependOnePreDiagram A) (prependOnePreDiagram B) (shiftStackDart x) =
      shiftStackDart (stackStep A B x) := by
  rw [stackStep_def, stackStep_def, Perm.mul_apply, Perm.mul_apply, midSwap_shiftStackDart]
  exact edgeRev_shiftStackDart (midSwap x)

private theorem stackStep_pow_shiftStackDart {m : ℕ} {A B : PreDiagram m} (r : ℕ)
    (x : StackDart m A B) :
    ((stackStep (prependOnePreDiagram A) (prependOnePreDiagram B)) ^ r) (shiftStackDart x) =
      shiftStackDart (((stackStep A B) ^ r) x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', Perm.mul_apply, ih, stackStep_shiftStackDart, ← Perm.mul_apply, ← pow_succ']

private noncomputable def prependOneVcompIso {m : ℕ} (A B : PreDiagram m) :
    (prependOnePreDiagram (A.vcomp B)).Iso
      ((prependOnePreDiagram A).vcomp (prependOnePreDiagram B)) := by
  let A' := prependOnePreDiagram A
  let B' := prependOnePreDiagram B
  have hreach_shift : ∀ x : StackDart m A B,
      ReachesExtOrInner A' B' (shiftStackDart x) ↔ ReachesExtOrInner A B x := fun x ↦ by
    rw [reachesExtOrInner_iff_exists_pow_stackStep, reachesExtOrInner_iff_exists_pow_stackStep]
    exact exists_congr fun r ↦ by
      rw [stackStep_pow_shiftStackDart, isExtOrInner_shiftStackDart]
  have hreach_col0 : ∀ z : StackDart (1 + m) A' B',
      ¬ ReachesExtOrInner A' B' z → ∃ x : StackDart m A B, shiftStackDart x = z := fun z hnr ↦ by
    rcases z with w | w
    · obtain ⟨b | w₀, rfl⟩ := (prependOneAugEquiv m A.D).surjective w
      · exfalso; apply hnr; cases b
        · rw [← reachesExtOrInner_edgeRev_iff A' B']
          change ReachesExtOrInner A' B'
            (Sum.inl (prependOneEdgeRev A (Sum.inl (bottomPt (1 + m) ⟨0, by omega⟩))))
          rw [prependOneEdgeRev_bottom0]
          exact reachesExtOrInner_of_isExtOrInner (le_topPt (1 + m) _)
        · exact reachesExtOrInner_of_isExtOrInner (le_topPt (1 + m) _)
      · exact ⟨Sum.inl w₀, rfl⟩
    · obtain ⟨b | w₀, rfl⟩ := (prependOneAugEquiv m B.D).surjective w
      · exfalso; apply hnr; cases b
        · exact reachesExtOrInner_of_isExtOrInner (bottomPt_lt (1 + m) _)
        · rw [← reachesExtOrInner_edgeRev_iff A' B']
          change ReachesExtOrInner A' B'
            (Sum.inr (prependOneEdgeRev B (Sum.inl (topPt (1 + m) ⟨0, by omega⟩))))
          rw [prependOneEdgeRev_top0]
          exact reachesExtOrInner_of_isExtOrInner (bottomPt_lt (1 + m) _)
      · exact ⟨Sum.inr w₀, rfl⟩
  let midDartEquiv : {x : StackDart m A B // ¬ ReachesExtOrInner A B x} ≃
      {z : StackDart (1 + m) A' B' // ¬ ReachesExtOrInner A' B' z} :=
    Equiv.ofBijective (fun x ↦ ⟨shiftStackDart x.1, (hreach_shift x.1).not.mpr x.2⟩)
      ⟨fun x y h ↦ Subtype.ext (shiftStackDart_injective (congrArg Subtype.val h)),
       fun z ↦ let ⟨x, hx⟩ := hreach_col0 z.1 z.2
         ⟨⟨x, (hreach_shift x).not.mp (hx.symm ▸ z.2)⟩, Subtype.ext hx⟩⟩
  let midIso : (@PaperLib.RibbonGraph.restrict (midRibbonGraph A B)
      (fun x ↦ ¬ ReachesExtOrInner A B x)
      (fun x ↦ @instDecidableNot _ (instDecidablePredReachesExtOrInner A B x))
      (fun x ↦ (reachesExtOrInner_rot_iff A B x).not)
      (fun x ↦ (reachesExtOrInner_edgeRev_iff A B x).not)).Iso
    (@PaperLib.RibbonGraph.restrict (midRibbonGraph A' B')
      (fun z ↦ ¬ ReachesExtOrInner A' B' z)
      (fun z ↦ @instDecidableNot _ (instDecidablePredReachesExtOrInner A' B' z))
      (fun z ↦ (reachesExtOrInner_rot_iff A' B' z).not)
      (fun z ↦ (reachesExtOrInner_edgeRev_iff A' B' z).not)) :=
    { dart := midDartEquiv
      map_rot := fun x ↦ Subtype.ext <| by
        let x' : StackDart m A B := x.1
        have hx : ¬ IsExtOrInner x' := fun h ↦ x.2 (reachesExtOrInner_of_isExtOrInner h)
        have hx' : ¬ IsExtOrInner (shiftStackDart x') :=
          (isExtOrInner_shiftStackDart x').not.mpr hx
        change shiftStackDart ((midRibbonGraph A B).rot x') =
          (midRibbonGraph A' B').rot (shiftStackDart x')
        rw [midRibbonGraph_rot_of_not_isExtOrInner A B hx,
          midRibbonGraph_rot_of_not_isExtOrInner A' B' hx', midSwap_shiftStackDart]
      map_edgeRev := fun x ↦ Subtype.ext <| by
        let x' : StackDart m A B := x.1
        exact (edgeRev_shiftStackDart x').symm }
  have hid : ∀ w : Fin (2 * (1 + m)) ⊕ (A.D ⊕ B.D),
      ((Equiv.refl (Fin (2 * (1 + m)))).sumCongr (Equiv.refl (A.D ⊕ B.D))) w = w := fun
    | Sum.inl _ | Sum.inr _ => rfl
  refine
    { dartEquiv := Equiv.refl (A.D ⊕ B.D)
      isolatedEquiv := Equiv.refl (A.isolatedVertices ⊕ B.isolatedVertices)
      circleEquiv := (Equiv.refl (A.circles ⊕ B.circles)).sumCongr (isoConnCompEquiv midIso)
      map_rot := fun _ ↦ rfl
      map_edgeRev := fun y ↦
        Eq.trans (hid _) (Eq.trans ?_ (congrArg (vcompEdgeRev A' B') (hid y).symm)) }
  change prependOneEdgeRev (A.vcomp B) y = vcompEdgeRev A' B' y
  obtain ⟨b | w, rfl⟩ := (prependOneAugEquiv m (A.D ⊕ B.D)).surjective y
  · cases b
    · change prependOneEdgeRev (A.vcomp B) (Sum.inl (bottomPt (1 + m) ⟨0, by omega⟩)) =
        vcompEdgeRev A' B' (Sum.inl (bottomPt (1 + m) ⟨0, by omega⟩))
      rw [prependOneEdgeRev_bottom0, vcompEdgeRev_def, Equiv.permCongr_apply,
        extOrInnerEquiv_symm_inl_of_lt (bottomPt_lt (1 + m) _)]
      let z₀ : {z : StackDart (1 + m) A' B' // IsExtOrInner z} :=
        ⟨Sum.inr (Sum.inl (bottomPt (1 + m) ⟨0, by omega⟩)), bottomPt_lt (1 + m) _⟩
      have hs1 : stackStep A' B' z₀.1 = Sum.inr (Sum.inl (topPt (1 + m) ⟨0, by omega⟩)) := by
        rw [stackStep_def, Perm.mul_apply, midSwap_inr_inl_of_lt (bottomPt_lt (1 + m) _)]
        exact congrArg Sum.inr (prependOneEdgeRev_bottom0 B)
      have hs2 : ((stackStep A' B') ^ 2) z₀.1 =
          Sum.inl (Sum.inl (topPt (1 + m) ⟨0, by omega⟩)) := by
        rw [pow_two, Perm.mul_apply, hs1, stackStep_def, Perm.mul_apply, midSwap_inr_topPt]
        exact congrArg Sum.inl (prependOneEdgeRev_bottom0 A)
      have hrt : (stackStep A' B').firstReturnTime IsExtOrInner z₀ = 2 :=
        ((stackStep A' B').firstReturnTime_eq_iff IsExtOrInner z₀).mpr
          ⟨by omega, by rw [hs2]; exact le_topPt (1 + m) _, fun r hr0 hr2 ↦ by
            obtain rfl : r = 1 := by omega
            rw [pow_one, hs1]
            change ¬ (topPt (1 + m) ⟨0, by omega⟩).val < 1 + m
            have := le_topPt (1 + m) ⟨0, by omega⟩; omega⟩
      have hsub : (stackStep A' B').firstReturn IsExtOrInner z₀ =
          ⟨Sum.inl (Sum.inl (topPt (1 + m) ⟨0, by omega⟩)), le_topPt (1 + m) _⟩ :=
        Subtype.ext (by rw [Perm.coe_firstReturn_apply, hrt, hs2])
      rw [hsub, extOrInnerEquiv_inl_topPt]; rfl
    · change prependOneEdgeRev (A.vcomp B) (Sum.inl (topPt (1 + m) ⟨0, by omega⟩)) =
        vcompEdgeRev A' B' (Sum.inl (topPt (1 + m) ⟨0, by omega⟩))
      rw [prependOneEdgeRev_top0, vcompEdgeRev_def, Equiv.permCongr_apply,
        extOrInnerEquiv_symm_inl_of_le (le_topPt (1 + m) _)]
      let z₀ : {z : StackDart (1 + m) A' B' // IsExtOrInner z} :=
        ⟨Sum.inl (Sum.inl (topPt (1 + m) ⟨0, by omega⟩)), le_topPt (1 + m) _⟩
      have hs1 : stackStep A' B' z₀.1 = Sum.inl (Sum.inl (bottomPt (1 + m) ⟨0, by omega⟩)) := by
        rw [stackStep_def, Perm.mul_apply, midSwap_inl_inl_of_le (le_topPt (1 + m) _)]
        exact congrArg Sum.inl (prependOneEdgeRev_top0 A)
      have hs2 : ((stackStep A' B') ^ 2) z₀.1 =
          Sum.inr (Sum.inl (bottomPt (1 + m) ⟨0, by omega⟩)) := by
        rw [pow_two, Perm.mul_apply, hs1, stackStep_def, Perm.mul_apply, midSwap_inl_bottomPt]
        exact congrArg Sum.inr (prependOneEdgeRev_top0 B)
      have hrt : (stackStep A' B').firstReturnTime IsExtOrInner z₀ = 2 :=
        ((stackStep A' B').firstReturnTime_eq_iff IsExtOrInner z₀).mpr
          ⟨by omega, by rw [hs2]; exact bottomPt_lt (1 + m) _, fun r hr0 hr2 ↦ by
            obtain rfl : r = 1 := by omega
            rw [pow_one, hs1]
            change ¬ 1 + m ≤ (bottomPt (1 + m) ⟨0, by omega⟩).val
            have := bottomPt_lt (1 + m) ⟨0, by omega⟩; omega⟩
      have hsub : (stackStep A' B').firstReturn IsExtOrInner z₀ =
          ⟨Sum.inr (Sum.inl (bottomPt (1 + m) ⟨0, by omega⟩)), bottomPt_lt (1 + m) _⟩ :=
        Subtype.ext (by rw [Perm.coe_firstReturn_apply, hrt, hs2])
      rw [hsub, extOrInnerEquiv_inr_bottomPt]; rfl
  · refine (prependOneEdgeRev_inr_shift (A.vcomp B) w).trans ?_
    change prependOneAugEquiv m (A.D ⊕ B.D) (Sum.inr (vcompEdgeRev A B w)) =
      vcompEdgeRev A' B' (prependOneAugEquiv m (A.D ⊕ B.D) (Sum.inr w))
    rw [vcompEdgeRev_def A B, Equiv.permCongr_apply]
    refine Eq.trans ?_
      ((congrArg (fun p : Perm _ ↦ p (prependOneAugEquiv m (A.D ⊕ B.D) (Sum.inr w)))
        (vcompEdgeRev_def A' B')).trans (Equiv.permCongr_apply _ _ _)).symm
    let x₀ := (extOrInnerEquiv (A := A) (B := B)).symm w
    have hsymm_eq : (extOrInnerEquiv (A := A') (B := B')).symm
        (prependOneAugEquiv m (A.D ⊕ B.D) (Sum.inr w)) =
        ⟨shiftStackDart x₀.1, (isExtOrInner_shiftStackDart x₀.1).mpr x₀.2⟩ := by
      apply Subtype.ext
      dsimp only [x₀]
      rcases w with k | (d | d)
      · by_cases hk : k.val < m
        · have hk' : (shiftMid 1 m k).val < 1 + m := by simp; omega
          rw [extOrInnerEquiv_symm_inl_of_lt hk]
          exact congrArg Subtype.val
            (extOrInnerEquiv_symm_inl_of_lt (A := A') (B := B') hk')
        · have hle : m ≤ k.val := Nat.le_of_not_lt hk
          have hle' : 1 + m ≤ (shiftMid 1 m k).val := by simp; omega
          rw [extOrInnerEquiv_symm_inl_of_le hle]
          exact congrArg Subtype.val
            (extOrInnerEquiv_symm_inl_of_le (A := A') (B := B') hle')
      · rw [extOrInnerEquiv_symm_inr_inl]
        exact congrArg Subtype.val (extOrInnerEquiv_symm_inr_inl (A := A') (B := B') d)
      · rw [extOrInnerEquiv_symm_inr_inr]
        exact congrArg Subtype.val (extOrInnerEquiv_symm_inr_inr (A := A') (B := B') d)
    have hext_shift : ∀ u : {z : StackDart m A B // IsExtOrInner z},
        extOrInnerEquiv (A := A') (B := B')
          ⟨shiftStackDart u.1, (isExtOrInner_shiftStackDart u.1).mpr u.2⟩ =
          prependOneAugEquiv m (A.D ⊕ B.D) (Sum.inr (extOrInnerEquiv u)) := by
      rintro ⟨(k | d) | (k | d), hu⟩
      · exact (extOrInnerEquiv_inl_inl (A := A') (B := B') (shiftMid 1 m k) _).trans
          (congrArg (fun z ↦ prependOneAugEquiv m (A.D ⊕ B.D) (Sum.inr z))
            (extOrInnerEquiv_inl_inl k hu)).symm
      · exact (extOrInnerEquiv_inl_inr (A := A') (B := B') d).trans
          (congrArg (fun z ↦ prependOneAugEquiv m (A.D ⊕ B.D) (Sum.inr z))
            (extOrInnerEquiv_inl_inr d)).symm
      · exact (extOrInnerEquiv_inr_inl (A := A') (B := B') (shiftMid 1 m k) _).trans
          (congrArg (fun z ↦ prependOneAugEquiv m (A.D ⊕ B.D) (Sum.inr z))
            (extOrInnerEquiv_inr_inl k hu)).symm
      · exact (extOrInnerEquiv_inr_inr (A := A') (B := B') d).trans
          (congrArg (fun z ↦ prependOneAugEquiv m (A.D ⊕ B.D) (Sum.inr z))
            (extOrInnerEquiv_inr_inr d)).symm
    let z₀ : {z : StackDart (1 + m) A' B' // IsExtOrInner z} :=
      ⟨shiftStackDart x₀.1, (isExtOrInner_shiftStackDart x₀.1).mpr x₀.2⟩
    have hrt : (stackStep A' B').firstReturnTime IsExtOrInner z₀ =
        (stackStep A B).firstReturnTime IsExtOrInner x₀ :=
      ((stackStep A' B').firstReturnTime_eq_iff IsExtOrInner z₀).mpr
        ⟨(stackStep A B).firstReturnTime_pos IsExtOrInner x₀,
         by dsimp only [z₀]; rw [stackStep_pow_shiftStackDart, isExtOrInner_shiftStackDart]
            exact (stackStep A B).pow_firstReturnTime_apply_prop IsExtOrInner x₀,
         fun r hr0 hlt ↦ by
           dsimp only [z₀]; rw [stackStep_pow_shiftStackDart, isExtOrInner_shiftStackDart]
           exact (stackStep A B).not_prop_pow_apply_of_lt_firstReturnTime IsExtOrInner x₀ hr0 hlt⟩
    have hfr : (stackStep A' B').firstReturn IsExtOrInner z₀ =
        ⟨shiftStackDart ((stackStep A B).firstReturn IsExtOrInner x₀).1,
          (isExtOrInner_shiftStackDart _).mpr ((stackStep A B).firstReturn IsExtOrInner x₀).2⟩ :=
      Subtype.ext ((Perm.coe_firstReturn_apply _ _ _).trans
        ((congrArg (fun t ↦ ((stackStep A' B') ^ t) z₀.1) hrt).trans
          ((stackStep_pow_shiftStackDart _ x₀.1).trans
            (congrArg shiftStackDart (Perm.coe_firstReturn_apply _ _ _).symm))))
    exact (hext_shift ((stackStep A B).firstReturn IsExtOrInner x₀)).symm.trans
      (congrArg (extOrInnerEquiv (A := A') (B := B'))
        (hfr.symm.trans (congrArg ((stackStep A' B').firstReturn IsExtOrInner) hsymm_eq.symm)))

private noncomputable def prependOneMonoidHom (m : ℕ) :
    ChromaticDiagram m →* ChromaticDiagram (1 + m) where
  toFun := ChromaticDiagram.lift (fun G ↦ ChromaticDiagram.mk (prependOnePreDiagram G))
    fun _ _ e ↦ ChromaticDiagram.sound (prependOneIso e)
  map_one' := by
    rw [ChromaticDiagram.one_eq_verticalIdentity, ChromaticDiagram.verticalIdentity_def,
      ChromaticDiagram.lift_mk, ChromaticDiagram.one_eq_verticalIdentity,
      ChromaticDiagram.verticalIdentity_def]
    have hVD : IsEmpty (PreDiagram.verticalIdentity m).D := ⟨fun d ↦ by
      have hVB := (PreDiagram.isBasisPreDiagram_iff _).mp
        (PreDiagram.isBasisPreDiagram_verticalIdentity m)
      obtain ⟨k, hk⟩ := (PreDiagram.not_isInnerDart_iff _ d).mp (hVB.1 d)
      obtain ⟨i | i, hi⟩ := (boundarySideEquiv m).surjective k
      · rw [boundarySideEquiv_inl] at hi
        have hrev := PreDiagram.verticalIdentity_edgeRev_bottomPt m i
        rw [hi, ← hk, PreDiagram.edgeRev_edgeRev] at hrev; cases hrev
      · rw [boundarySideEquiv_inr] at hi
        have hrev := PreDiagram.verticalIdentity_edgeRev_topPt m i
        rw [hi, ← hk, PreDiagram.edgeRev_edgeRev] at hrev; cases hrev⟩
    have hVI : IsEmpty (PreDiagram.verticalIdentity m).isolatedVertices :=
      ((PreDiagram.isBasisPreDiagram_iff _).mp
        (PreDiagram.isBasisPreDiagram_verticalIdentity m)).2.1
    have hVC : IsEmpty (PreDiagram.verticalIdentity m).circles :=
      ((PreDiagram.isBasisPreDiagram_iff _).mp
        (PreDiagram.isBasisPreDiagram_verticalIdentity m)).2.2.1
    have hVD1 : IsEmpty (PreDiagram.verticalIdentity (1 + m)).D := ⟨fun d ↦ by
      have hVB := (PreDiagram.isBasisPreDiagram_iff _).mp
        (PreDiagram.isBasisPreDiagram_verticalIdentity (1 + m))
      obtain ⟨k, hk⟩ := (PreDiagram.not_isInnerDart_iff _ d).mp (hVB.1 d)
      obtain ⟨i | i, hi⟩ := (boundarySideEquiv (1 + m)).surjective k
      · rw [boundarySideEquiv_inl] at hi
        have hrev := PreDiagram.verticalIdentity_edgeRev_bottomPt (1 + m) i
        rw [hi, ← hk, PreDiagram.edgeRev_edgeRev] at hrev; cases hrev
      · rw [boundarySideEquiv_inr] at hi
        have hrev := PreDiagram.verticalIdentity_edgeRev_topPt (1 + m) i
        rw [hi, ← hk, PreDiagram.edgeRev_edgeRev] at hrev; cases hrev⟩
    have hVI1 : IsEmpty (PreDiagram.verticalIdentity (1 + m)).isolatedVertices :=
      ((PreDiagram.isBasisPreDiagram_iff _).mp
        (PreDiagram.isBasisPreDiagram_verticalIdentity (1 + m))).2.1
    have hVC1 : IsEmpty (PreDiagram.verticalIdentity (1 + m)).circles :=
      ((PreDiagram.isBasisPreDiagram_iff _).mp
        (PreDiagram.isBasisPreDiagram_verticalIdentity (1 + m))).2.2.1
    refine ChromaticDiagram.sound
      { dartEquiv := @Equiv.equivOfIsEmpty _ _ hVD hVD1
        isolatedEquiv := @Equiv.equivOfIsEmpty _ _ hVI hVI1
        circleEquiv := @Equiv.equivOfIsEmpty _ _ hVC hVC1
        map_rot := fun d ↦ hVD.elim d
        map_edgeRev := fun z ↦ ?_ }
    obtain ⟨b | (k | d), rfl⟩ :=
      (prependOneAugEquiv m (PreDiagram.verticalIdentity m).D).surjective z
    · cases b
      · change ((Equiv.refl _).sumCongr _)
          (prependOneEdgeRev _ (Sum.inl (bottomPt (1 + m) ⟨0, by omega⟩))) =
          (PreDiagram.verticalIdentity (1 + m)).edgeRev (Sum.inl (bottomPt (1 + m) ⟨0, by omega⟩))
        rw [prependOneEdgeRev_bottom0, PreDiagram.verticalIdentity_edgeRev_bottomPt]; rfl
      · change ((Equiv.refl _).sumCongr _)
          (prependOneEdgeRev _ (Sum.inl (topPt (1 + m) ⟨0, by omega⟩))) =
          (PreDiagram.verticalIdentity (1 + m)).edgeRev (Sum.inl (topPt (1 + m) ⟨0, by omega⟩))
        rw [prependOneEdgeRev_top0, PreDiagram.verticalIdentity_edgeRev_topPt]; rfl
    · obtain ⟨i | i, rfl⟩ := (boundarySideEquiv m).surjective k
      · rw [boundarySideEquiv_inl]
        change ((Equiv.refl _).sumCongr _)
          (prependOneEdgeRev _ (prependOneAugEquiv m _ (Sum.inr (Sum.inl (bottomPt m i))))) =
          (PreDiagram.verticalIdentity (1 + m)).edgeRev (Sum.inl (shiftMid 1 m (bottomPt m i)))
        rw [prependOneEdgeRev_inr_shift, PreDiagram.verticalIdentity_edgeRev_bottomPt,
          shiftMid_bottomPt, PreDiagram.verticalIdentity_edgeRev_bottomPt]
        change Sum.inl (shiftMid 1 m (topPt m i)) = Sum.inl _
        rw [shiftMid_topPt]
      · rw [boundarySideEquiv_inr]
        change ((Equiv.refl _).sumCongr _)
          (prependOneEdgeRev _ (prependOneAugEquiv m _ (Sum.inr (Sum.inl (topPt m i))))) =
          (PreDiagram.verticalIdentity (1 + m)).edgeRev (Sum.inl (shiftMid 1 m (topPt m i)))
        rw [prependOneEdgeRev_inr_shift, PreDiagram.verticalIdentity_edgeRev_topPt,
          shiftMid_topPt, PreDiagram.verticalIdentity_edgeRev_topPt]
        change Sum.inl (shiftMid 1 m (bottomPt m i)) = Sum.inl _
        rw [shiftMid_bottomPt]
    · exact hVD.elim d
  map_mul' a b := by
    induction a using ChromaticDiagram.ind with | h A =>
    induction b using ChromaticDiagram.ind with | h B =>
    rw [ChromaticDiagram.mk_mul_mk, ChromaticDiagram.lift_mk, ChromaticDiagram.lift_mk,
      ChromaticDiagram.lift_mk, ChromaticDiagram.mk_mul_mk]
    exact ChromaticDiagram.sound (prependOneVcompIso A B)

private theorem prependOne_innerDeleteEdgeRev {m : ℕ} (G : PreDiagram m) (d d' : G.D)
    (hrev : G.edgeRev (Sum.inr d) = Sum.inr d')
    (hrev' : (prependOnePreDiagram G).edgeRev (Sum.inr d) = Sum.inr d')
    (y : Fin (2 * (1 + m)) ⊕ {x : G.D // x ≠ d ∧ x ≠ d'}) :
    prependOneEdgeRev (G.deleteNonLoopInnerEdge d d' hrev) y =
      (prependOnePreDiagram G).innerDeleteEdgeRev d d' hrev' y := by
  let Gdel := G.deleteNonLoopInnerEdge d d' hrev
  have hemb_comm : ∀ u : Bool ⊕ (Fin (2 * m) ⊕ Gdel.D),
      embedSurviving (d₁ := d) (d₂ := d') (prependOneAugEquiv m Gdel.D u) =
        prependOneAugEquiv m G.D (Sum.map id (embedSurviving (d₁ := d) (d₂ := d')) u) := by
    rintro ((_ | _) | (x | x)) <;> rfl
  apply embedSurviving_injective (d₁ := d) (d₂ := d')
  refine Eq.trans ?_ ((prependOnePreDiagram G).embedSurviving_innerDeleteEdgeRev d d' hrev' y).symm
  obtain ⟨b | w, rfl⟩ := (prependOneAugEquiv m Gdel.D).surjective y
  · cases b
    · exact (congrArg (embedSurviving (d₁ := d) (d₂ := d'))
        (prependOneEdgeRev_bottom0 Gdel)).trans (prependOneEdgeRev_bottom0 G).symm
    · exact (congrArg (embedSurviving (d₁ := d) (d₂ := d'))
        (prependOneEdgeRev_top0 Gdel)).trans (prependOneEdgeRev_top0 G).symm
  · refine (congrArg (embedSurviving (d₁ := d) (d₂ := d'))
      (prependOneEdgeRev_inr_shift Gdel w)).trans ?_
    refine (hemb_comm (Sum.inr _)).trans ?_
    refine Eq.trans ?_
      ((congrArg (prependOneEdgeRev G) (hemb_comm (Sum.inr w))).trans
        (prependOneEdgeRev_inr_shift G (embedSurviving (d₁ := d) (d₂ := d') w))).symm
    exact congrArg (fun z ↦ prependOneAugEquiv m G.D (Sum.inr z))
      (G.embedSurviving_innerDeleteEdgeRev d d' hrev w)

private theorem prependOne_smoothEdgeRev {m : ℕ} (G : PreDiagram m) (d₁ d₂ : G.D)
    (hne : d₁ ≠ d₂) (hr₁ : G.rot d₁ = d₂) (hr₂ : G.rot d₂ = d₁)
    (hnloop : G.edgeRev (Sum.inr d₁) ≠ Sum.inr d₂)
    (hnloop' : (prependOnePreDiagram G).edgeRev (Sum.inr d₁) ≠ Sum.inr d₂)
    (y : Fin (2 * (1 + m)) ⊕ {x : G.D // x ≠ d₁ ∧ x ≠ d₂}) :
    prependOneEdgeRev (G.smoothTwoValentEdge d₁ d₂ hne hr₁ hr₂ hnloop) y =
      (prependOnePreDiagram G).smoothEdgeRev d₁ d₂ hne hnloop' y := by
  let Gsm := G.smoothTwoValentEdge d₁ d₂ hne hr₁ hr₂ hnloop
  have hemb_comm : ∀ u : Bool ⊕ (Fin (2 * m) ⊕ Gsm.D),
      embedSurviving (d₁ := d₁) (d₂ := d₂) (prependOneAugEquiv m Gsm.D u) =
        prependOneAugEquiv m G.D (Sum.map id (embedSurviving (d₁ := d₁) (d₂ := d₂)) u) := by
    rintro ((_ | _) | (x | x)) <;> rfl
  have hrev_d1 : (prependOnePreDiagram G).edgeRev (Sum.inr d₁) =
      prependOneAugEquiv m G.D (Sum.inr (G.edgeRev (Sum.inr d₁))) :=
    prependOneEdgeRev_inr_shift G (Sum.inr d₁)
  have hrev_d2 : (prependOnePreDiagram G).edgeRev (Sum.inr d₂) =
      prependOneAugEquiv m G.D (Sum.inr (G.edgeRev (Sum.inr d₂))) :=
    prependOneEdgeRev_inr_shift G (Sum.inr d₂)
  apply embedSurviving_injective (d₁ := d₁) (d₂ := d₂)
  refine Eq.trans ?_
    ((prependOnePreDiagram G).embedSurviving_smoothEdgeRev d₁ d₂ hne hnloop' y).symm
  obtain ⟨b | w, rfl⟩ := (prependOneAugEquiv m Gsm.D).surjective y
  · have hne1 : embedSurviving (d₁ := d₁) (d₂ := d₂) (prependOneAugEquiv m Gsm.D (Sum.inl b)) ≠
        (prependOnePreDiagram G).edgeRev (Sum.inr d₁) := by
      rw [hemb_comm (Sum.inl b), hrev_d1]
      exact fun h ↦ Bool.noConfusion (congrArg Sum.isLeft ((prependOneAugEquiv m G.D).injective h))
    have hne2 : embedSurviving (d₁ := d₁) (d₂ := d₂) (prependOneAugEquiv m Gsm.D (Sum.inl b)) ≠
        (prependOnePreDiagram G).edgeRev (Sum.inr d₂) := by
      rw [hemb_comm (Sum.inl b), hrev_d2]
      exact fun h ↦ Bool.noConfusion (congrArg Sum.isLeft ((prependOneAugEquiv m G.D).injective h))
    refine Eq.trans ?_
      ((ite_eq_right_of_eq_false _ _ (eq_false hne1)).trans
        (ite_eq_right_of_eq_false _ _ (eq_false hne2))).symm
    cases b
    · exact (congrArg (embedSurviving (d₁ := d₁) (d₂ := d₂))
        (prependOneEdgeRev_bottom0 Gsm)).trans (prependOneEdgeRev_bottom0 G).symm
    · exact (congrArg (embedSurviving (d₁ := d₁) (d₂ := d₂))
        (prependOneEdgeRev_top0 Gsm)).trans (prependOneEdgeRev_top0 G).symm
  · refine (congrArg (embedSurviving (d₁ := d₁) (d₂ := d₂))
      (prependOneEdgeRev_inr_shift Gsm w)).trans ?_
    refine (hemb_comm (Sum.inr _)).trans ?_
    have hsm := congrArg (fun z ↦ prependOneAugEquiv m G.D (Sum.inr z))
      (G.embedSurviving_smoothEdgeRev d₁ d₂ hne hnloop w)
    refine hsm.trans ?_
    have hew : embedSurviving (d₁ := d₁) (d₂ := d₂) (prependOneAugEquiv m Gsm.D (Sum.inr w)) =
        prependOneAugEquiv m G.D (Sum.inr (embedSurviving (d₁ := d₁) (d₂ := d₂) w)) :=
      hemb_comm (Sum.inr w)
    by_cases h1 : embedSurviving w = G.edgeRev (Sum.inr d₁)
    · have h1' : embedSurviving (d₁ := d₁) (d₂ := d₂) (prependOneAugEquiv m Gsm.D (Sum.inr w)) =
          (prependOnePreDiagram G).edgeRev (Sum.inr d₁) := by
        rw [hew, hrev_d1, h1]
      exact (congrArg (fun z ↦ prependOneAugEquiv m G.D (Sum.inr z))
        (ite_eq_left_of_eq_true _ _ (eq_true h1))).trans
        (hrev_d2.symm.trans (ite_eq_left_of_eq_true _ _ (eq_true h1')).symm)
    · have h1' : embedSurviving (d₁ := d₁) (d₂ := d₂) (prependOneAugEquiv m Gsm.D (Sum.inr w)) ≠
          (prependOnePreDiagram G).edgeRev (Sum.inr d₁) := by
        rw [hew, hrev_d1]
        exact fun h ↦ h1 (Sum.inr.inj ((prependOneAugEquiv m G.D).injective h))
      refine (congrArg (fun z ↦ prependOneAugEquiv m G.D (Sum.inr z))
        (ite_eq_right_of_eq_false _ _ (eq_false h1))).trans ?_
      refine Eq.trans ?_ (ite_eq_right_of_eq_false _ _ (eq_false h1')).symm
      by_cases h2 : embedSurviving w = G.edgeRev (Sum.inr d₂)
      · have h2' : embedSurviving (d₁ := d₁) (d₂ := d₂) (prependOneAugEquiv m Gsm.D (Sum.inr w)) =
            (prependOnePreDiagram G).edgeRev (Sum.inr d₂) := by
          rw [hew, hrev_d2, h2]
        exact (congrArg (fun z ↦ prependOneAugEquiv m G.D (Sum.inr z))
          (ite_eq_left_of_eq_true _ _ (eq_true h2))).trans
          (hrev_d1.symm.trans (ite_eq_left_of_eq_true _ _ (eq_true h2')).symm)
      · have h2' : embedSurviving (d₁ := d₁) (d₂ := d₂) (prependOneAugEquiv m Gsm.D (Sum.inr w)) ≠
            (prependOnePreDiagram G).edgeRev (Sum.inr d₂) := by
          rw [hew, hrev_d2]
          exact fun h ↦ h2 (Sum.inr.inj ((prependOneAugEquiv m G.D).injective h))
        refine (congrArg (fun z ↦ prependOneAugEquiv m G.D (Sum.inr z))
          (ite_eq_right_of_eq_false _ _ (eq_false h2))).trans ?_
        refine Eq.trans ?_ (ite_eq_right_of_eq_false _ _ (eq_false h2')).symm
        exact (prependOneEdgeRev_inr_shift G (embedSurviving w)).symm.trans
          (congrArg (prependOneEdgeRev G) hew.symm)

/-- Algebra homomorphism `ChromaticAlgebra m →ₐ[ChromaticField] ChromaticAlgebra (1 + m)`
prepending one vertical strand on the left of every diagram. -/
noncomputable def prependOneAlgHom (m : ℕ) :
    ChromaticAlgebra m →ₐ[ChromaticField] ChromaticAlgebra (1 + m) := by
  let Φfree : FreeChromaticAlgebra m →ₐ[ChromaticField] ChromaticAlgebra (1 + m) :=
    MonoidAlgebra.lift ChromaticField (ChromaticAlgebra (1 + m)) (ChromaticDiagram m)
      ((diagramClass (1 + m)).comp (prependOneMonoidHom m))
  have hΦ_mk : ∀ G : PreDiagram m,
      Φfree (freeDiagramElem m (ChromaticDiagram.mk G)) =
        diagramClass (1 + m) (ChromaticDiagram.mk (prependOnePreDiagram G)) := fun G ↦ by
    rw [freeDiagramElem_apply]
    exact (MonoidAlgebra.lift_single _ _ 1).trans
      ((one_smul ChromaticField _).trans
        (congrArg (diagramClass (1 + m)) (ChromaticDiagram.lift_mk _ _ G)))
  have hid : ∀ (D : Type) (w : Fin (2 * (1 + m)) ⊕ D),
      ((Equiv.refl (Fin (2 * (1 + m)))).sumCongr (Equiv.refl D)) w = w := fun
    | _, Sum.inl _ | _, Sum.inr _ => rfl
  refine RingQuot.liftAlgHom ChromaticField ⟨Φfree, fun _ _ hr ↦ ?_⟩
  cases hr with
  | nonLoopEdge G d d' hrev hnl =>
    have hrev' : (prependOnePreDiagram G).edgeRev (Sum.inr d) = Sum.inr d' := by
      change prependOneEdgeRev G (prependOneAugEquiv m G.D (Sum.inr (Sum.inr d))) = _
      rw [prependOneEdgeRev_inr_shift, hrev]; rfl
    rw [map_sub, hΦ_mk, hΦ_mk, hΦ_mk,
      diagramClass_nonLoopInnerEdge (prependOnePreDiagram G) d d' hrev' hnl]
    have isoC : (prependOnePreDiagram (G.contractNonLoopInnerEdge d d' hrev)).Iso
        ((prependOnePreDiagram G).contractNonLoopInnerEdge d d' hrev') :=
      ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ ↦ rfl, fun y ↦
        (hid _ _).trans ((prependOne_innerDeleteEdgeRev G d d' hrev hrev' y).trans
          (congrArg _ (hid _ y).symm))⟩
    have isoD : (prependOnePreDiagram (G.deleteNonLoopInnerEdge d d' hrev)).Iso
        ((prependOnePreDiagram G).deleteNonLoopInnerEdge d d' hrev') :=
      ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ ↦ rfl, fun y ↦
        (hid _ _).trans ((prependOne_innerDeleteEdgeRev G d d' hrev hrev' y).trans
          (congrArg _ (hid _ y).symm))⟩
    rw [ChromaticDiagram.sound isoC, ChromaticDiagram.sound isoD]
  | loopEdge G d d' hrev hloop =>
    have hrev' : (prependOnePreDiagram G).edgeRev (Sum.inr d) = Sum.inr d' := by
      change prependOneEdgeRev G (prependOneAugEquiv m G.D (Sum.inr (Sum.inr d))) = _
      rw [prependOneEdgeRev_inr_shift, hrev]; rfl
    rw [map_smul, hΦ_mk, hΦ_mk,
      diagramClass_loopInnerEdge (prependOnePreDiagram G) d d' hrev' hloop]
    have isoL : (prependOnePreDiagram (G.deleteLoopInnerEdge d d' hrev)).Iso
        ((prependOnePreDiagram G).deleteLoopInnerEdge d d' hrev') :=
      ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ ↦ rfl, fun y ↦
        (hid _ _).trans ((prependOne_innerDeleteEdgeRev G d d' hrev hrev' y).trans
          (congrArg _ (hid _ y).symm))⟩
    rw [ChromaticDiagram.sound isoL]
  | twoValentLoop G d₁ d₂ hne hr₁ hr₂ hrev =>
    have hrev' : (prependOnePreDiagram G).edgeRev (Sum.inr d₁) = Sum.inr d₂ := by
      change prependOneEdgeRev G (prependOneAugEquiv m G.D (Sum.inr (Sum.inr d₁))) = _
      rw [prependOneEdgeRev_inr_shift, hrev]; rfl
    rw [hΦ_mk, hΦ_mk,
      diagramClass_smoothTwoValentLoop (prependOnePreDiagram G) d₁ d₂ hne hr₁ hr₂ hrev']
    have isoS : (prependOnePreDiagram (G.smoothTwoValentLoop d₁ d₂ hrev)).Iso
        ((prependOnePreDiagram G).smoothTwoValentLoop d₁ d₂ hrev') :=
      ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ ↦ rfl, fun y ↦
        (hid _ _).trans ((prependOne_innerDeleteEdgeRev G d₁ d₂ hrev hrev' y).trans
          (congrArg _ (hid _ y).symm))⟩
    rw [ChromaticDiagram.sound isoS]
  | twoValentEdge G d₁ d₂ hne hr₁ hr₂ hnloop =>
    have hnloop' : (prependOnePreDiagram G).edgeRev (Sum.inr d₁) ≠ Sum.inr d₂ := fun h ↦ by
      have h1 : prependOneEdgeRev G (prependOneAugEquiv m G.D (Sum.inr (Sum.inr d₁))) =
          prependOneAugEquiv m G.D (Sum.inr (Sum.inr d₂)) := h
      rw [prependOneEdgeRev_inr_shift] at h1
      exact hnloop (Sum.inr.inj ((prependOneAugEquiv m G.D).injective h1))
    rw [hΦ_mk, hΦ_mk,
      diagramClass_smoothTwoValentEdge (prependOnePreDiagram G) d₁ d₂ hne hr₁ hr₂ hnloop']
    have isoE : (prependOnePreDiagram (G.smoothTwoValentEdge d₁ d₂ hne hr₁ hr₂ hnloop)).Iso
        ((prependOnePreDiagram G).smoothTwoValentEdge d₁ d₂ hne hr₁ hr₂ hnloop') :=
      ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ ↦ rfl, fun y ↦
        (hid _ _).trans ((prependOne_smoothEdgeRev G d₁ d₂ hne hr₁ hr₂ hnloop hnloop' y).trans
          (congrArg _ (hid _ y).symm))⟩
    rw [ChromaticDiagram.sound isoE]

theorem prependOneAlgHom_diagramClass_mk {m : ℕ} (G : PreDiagram m) :
    prependOneAlgHom m (diagramClass m (ChromaticDiagram.mk G)) =
      diagramClass (1 + m) (ChromaticDiagram.mk (prependOnePreDiagram G)) := by
  rw [diagramClass_apply, chromaticQuotientAlgHom_def, prependOneAlgHom,
    RingQuot.liftAlgHom_mkAlgHom_apply ChromaticField, freeDiagramElem_apply]
  exact (MonoidAlgebra.lift_single _ _ 1).trans
    ((one_smul ChromaticField _).trans
      (congrArg (diagramClass (1 + m)) (ChromaticDiagram.lift_mk _ _ G)))

theorem prependOneAlgHom_beta (m : ℕ) (π : SingletonFreeNoncrossingPartition (2 * m)) :
    prependOneAlgHom m (basisElem m (beta m π)) =
      basisElem (1 + m) (beta (1 + m) (prependStrandsPartition 1 m π)) := by
  have hb : (beta m π).1 = ChromaticDiagram.mk (betaPreDiagram π) :=
    congrArg Subtype.val (beta_def m π)
  rw [basisElem_apply, hb, prependOneAlgHom_diagramClass_mk]
  let P := prependOnePreDiagram (betaPreDiagram π)
  have hP_basis : P.IsBasisPreDiagram := by
    rw [PreDiagram.isBasisPreDiagram_iff]
    refine ⟨fun d hd ↦ ?_, ⟨fun x ↦ PEmpty.elim x⟩, ⟨fun x ↦ PEmpty.elim x⟩,
      (PreDiagram.isBasisPreDiagram_iff _).mp (isBasisPreDiagram_betaPreDiagram π) |>.2.2.2⟩
    obtain ⟨d', hrev⟩ := (P.isInnerDart_iff d).mp hd
    have h1 : prependOneEdgeRev (betaPreDiagram π)
        (prependOneAugEquiv m (betaPreDiagram π).D (Sum.inr (Sum.inr d))) = Sum.inr d' := hrev
    rw [prependOneEdgeRev_inr_shift] at h1
    cases h1
  let bP : ChromaticBasisDiagram (1 + m) :=
    ⟨ChromaticDiagram.mk P, (ChromaticDiagram.isBasisDiagram_mk_iff P).mpr hP_basis⟩
  suffices hbeq : bP = beta (1 + m) (prependStrandsPartition 1 m π) by
    rw [basisElem_apply, ← hbeq]
  apply alpha_injective (1 + m)
  rw [alpha_beta]
  apply SingletonFreeNoncrossingPartition.ext
  rw [coe_alpha, show bP.1 = ChromaticDiagram.mk P from rfl, ChromaticDiagram.boundaryPartition_mk]
  apply Finpartition.ext_of_part; intro k _
  obtain ⟨b | (x | d), heq⟩ := (prependOneAugEquiv m P.D).surjective (Sum.inl k)
  · have hpair : P.boundaryPartition.part (bottomPt (1 + m) ⟨0, by omega⟩) =
        {bottomPt (1 + m) ⟨0, by omega⟩, topPt (1 + m) ⟨0, by omega⟩} :=
      (part_eq_pair_of_edgeRev_inl P (prependOneEdgeRev_bottom0 (betaPreDiagram π))).2.1
    have hmem_parts : ({bottomPt (1 + m) ⟨0, by omega⟩, topPt (1 + m) ⟨0, by omega⟩} :
        Finset (Fin (2 * (1 + m)))) ∈ (prependStrandsPartition 1 m π).1.1.parts := by
      rw [parts_prependStrandsPartition]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)
    cases b
    · obtain rfl : bottomPt (1 + m) ⟨0, by omega⟩ = k := Sum.inl.inj heq
      exact hpair.trans ((prependStrandsPartition 1 m π).1.1.part_eq_of_mem hmem_parts
        (by simp)).symm
    · obtain rfl : topPt (1 + m) ⟨0, by omega⟩ = k := Sum.inl.inj heq
      have hpair' : P.boundaryPartition.part (topPt (1 + m) ⟨0, by omega⟩) =
          {bottomPt (1 + m) ⟨0, by omega⟩, topPt (1 + m) ⟨0, by omega⟩} := by
        rw [(part_eq_pair_of_edgeRev_inl P (prependOneEdgeRev_top0 (betaPreDiagram π))).2.1,
          Finset.pair_comm]
      exact hpair'.trans ((prependStrandsPartition 1 m π).1.1.part_eq_of_mem hmem_parts
        (by simp)).symm
  · obtain rfl : shiftMid 1 m x = k := Sum.inl.inj heq
    rw [part_prependStrandsPartition_shiftMid]
    have hbd_P : ∀ d₀ : P.D, bdryOfDart hP_basis d₀ = shiftMid 1 m d₀.1 := fun d₀ ↦ by
      have he := edgeRev_inr_eq_inl_bdryOfDart hP_basis d₀
      have h1 : P.edgeRev (Sum.inr d₀) = Sum.inl (shiftMid 1 m d₀.1) :=
        prependOneEdgeRev_inr_shift (betaPreDiagram π) (Sum.inr d₀)
      exact Sum.inl.inj (he.symm.trans h1)
    by_cases hx3 : 3 ≤ (π.1.1.part x).card
    · let d₀ : P.D := ⟨x, hx3⟩
      have hd₀ : bdryOfDart hP_basis d₀ = shiftMid 1 m x := hbd_P d₀
      rw [← hd₀, part_bdryOfDart_eq_vertexBoundarySet hP_basis d₀, vertexBoundarySet_mk]
      calc (P.rot.permOrbit d₀).image (bdryOfDart hP_basis)
          = ((betaPreDiagram π).rot.permOrbit d₀).image (shiftMid 1 m ∘ Subtype.val) :=
            Finset.image_congr fun y _ ↦ hbd_P y
        _ = (((betaPreDiagram π).rot.permOrbit d₀).image Subtype.val).image (shiftMid 1 m) :=
            Finset.image_image.symm
        _ = (π.1.1.part x).image (shiftMid 1 m) :=
            congrArg (Finset.image (shiftMid 1 m)) (image_permOrbit_betaPreDiagram π d₀)
    · have hge2 := π.two_le_card (π.1.1.part_mem.mpr (Finset.mem_univ x))
      have hrev_b : (betaPreDiagram π).edgeRev (Sum.inl x) = Sum.inl (π.1.1.formPerm x) := by
        change betaEdgeRevFun π (Sum.inl x) = _; rw [betaEdgeRevFun_inl]
        exact dite_eq_right_of_eq_false (eq_false hx3)
      have hrev_P : P.edgeRev (Sum.inl (shiftMid 1 m x)) =
          Sum.inl (shiftMid 1 m (π.1.1.formPerm x)) := by
        have h1 := prependOneEdgeRev_inr_shift (betaPreDiagram π) (Sum.inl x)
        rwa [hrev_b] at h1
      have hp_b := (part_eq_pair_of_edgeRev_inl (betaPreDiagram π) hrev_b).2.1
      rw [boundaryPartition_betaPreDiagram] at hp_b
      rw [(part_eq_pair_of_edgeRev_inl P hrev_P).2.1, hp_b, Finset.image_insert,
        Finset.image_singleton]
  · cases heq

/-- Iterated algebra homomorphism `ChromaticAlgebra m →ₐ[ChromaticField] ChromaticAlgebra (c + m)`
prepending `c` outer vertical strands on the left. -/
noncomputable def prependAlgHom :
    (c m : ℕ) → ChromaticAlgebra m →ₐ[ChromaticField] ChromaticAlgebra (c + m)
  | 0, m => (congrAlgEquiv (Nat.zero_add m).symm).toAlgHom
  | c + 1, m =>
    (congrAlgEquiv (by omega : 1 + (c + m) = c + 1 + m)).toAlgHom.comp
      ((prependOneAlgHom (c + m)).comp (prependAlgHom c m))

theorem prependAlgHom_beta (c m : ℕ) (π : SingletonFreeNoncrossingPartition (2 * m)) :
    prependAlgHom c m (basisElem m (beta m π)) =
      basisElem (c + m) (beta (c + m) (prependStrandsPartition c m π)) := by
  induction c with
  | zero =>
    dsimp only [prependAlgHom]
    change congrAlgEquiv (Nat.zero_add m).symm (basisElem m (beta m π)) = _
    rw [congrAlgEquiv_beta]
    congr 2
    apply SingletonFreeNoncrossingPartition.ext; apply Finpartition.ext
    rw [SingletonFreeNoncrossingPartition.parts_congr, parts_prependStrandsPartition]
    have hempty : ((Finset.univ : Finset (Fin 0)).image fun r ↦
        ({bottomPt (0 + m) ⟨r.val, by omega⟩, topPt (0 + m) ⟨r.val, by omega⟩} :
          Finset (Fin (2 * (0 + m))))) = ∅ := by simp
    rw [hempty, Finset.union_empty]
    refine Finset.image_congr fun B _ ↦ Finset.image_congr fun x _ ↦ ?_
    ext; simp
  | succ c ih =>
    dsimp only [prependAlgHom, AlgHom.comp_apply]
    rw [ih, prependOneAlgHom_beta]
    change congrAlgEquiv (by omega : 1 + (c + m) = c + 1 + m) _ = _
    rw [congrAlgEquiv_beta]
    congr 2
    have heq2 : 2 * (1 + (c + m)) = 2 * (c + 1 + m) :=
      congrArg (2 * ·) (by omega : 1 + (c + m) = c + 1 + m)
    let Sleft :=
      (((prependStrandsPartition c m π).1.1.parts.image
        (fun B ↦ B.image (shiftMid 1 (c + m)))).image
          (fun B ↦ B.image (finCongr heq2)))
    have hSleft : Sleft = π.1.1.parts.image (fun B ↦ B.image (shiftMid (c + 1) m)) ∪
        (((Finset.univ : Finset (Fin c)).image fun r ↦
          ({bottomPt (c + m) ⟨r.val, by omega⟩, topPt (c + m) ⟨r.val, by omega⟩} :
            Finset (Fin (2 * (c + m))))).image (fun B ↦ B.image (shiftMid 1 (c + m)))).image
          (fun B ↦ B.image (finCongr heq2)) := by
      dsimp only [Sleft]
      rw [parts_prependStrandsPartition, Finset.image_union, Finset.image_union]
      congr 1
      rw [Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun B _ ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun x _ ↦ ?_
      ext; simp; omega
    have hparts : (((prependStrandsPartition 1 (c + m) (prependStrandsPartition c m π)).congr
        (congrArg (2 * ·) (by omega : 1 + (c + m) = c + 1 + m)))).1.1.parts =
        (prependStrandsPartition (c + 1) m π).1.1.parts := by
      rw [SingletonFreeNoncrossingPartition.parts_congr,
        parts_prependStrandsPartition 1 (c + m),
        parts_prependStrandsPartition (c + 1) m, Finset.image_union]
      change Sleft ∪ _ = _
      rw [hSleft, Finset.union_assoc]
      congr 1
      rw [Finset.image_image, Finset.image_image, Finset.image_image]
      ext X
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Function.comp_apply, Finset.image_insert, Finset.image_singleton]
      refine ⟨?_, fun ⟨r, hrX⟩ ↦ ?_⟩
      · rintro (⟨r, rfl⟩ | ⟨r0, rfl⟩)
        · refine ⟨⟨1 + r.val, by omega⟩, ?_⟩
          have hb : finCongr (congrArg (2 * ·) (by omega : 1 + (c + m) = c + 1 + m))
              (shiftMid 1 (c + m) (bottomPt (c + m) ⟨r.val, by omega⟩)) =
              bottomPt (c + 1 + m) ⟨1 + r.val, by omega⟩ := by ext; simp
          have ht : finCongr (congrArg (2 * ·) (by omega : 1 + (c + m) = c + 1 + m))
              (shiftMid 1 (c + m) (topPt (c + m) ⟨r.val, by omega⟩)) =
              topPt (c + 1 + m) ⟨1 + r.val, by omega⟩ := by ext; simp; omega
          rw [hb, ht]
        · refine ⟨⟨0, by omega⟩, ?_⟩
          have hb : finCongr (congrArg (2 * ·) (by omega : 1 + (c + m) = c + 1 + m))
              (bottomPt (1 + (c + m)) ⟨r0.val, by omega⟩) =
              bottomPt (c + 1 + m) ⟨0, by omega⟩ := by ext; simp
          have ht : finCongr (congrArg (2 * ·) (by omega : 1 + (c + m) = c + 1 + m))
              (topPt (1 + (c + m)) ⟨r0.val, by omega⟩) =
              topPt (c + 1 + m) ⟨0, by omega⟩ := by ext; simp; omega
          rw [hb, ht]
      · subst hrX
        by_cases hr0 : r.val = 0
        · refine Or.inr ⟨⟨0, by omega⟩, ?_⟩
          have hb : finCongr (congrArg (2 * ·) (by omega : 1 + (c + m) = c + 1 + m))
              (bottomPt (1 + (c + m)) ⟨0, by omega⟩) =
              bottomPt (c + 1 + m) ⟨r.val, by omega⟩ := by ext; simp [hr0]
          have ht : finCongr (congrArg (2 * ·) (by omega : 1 + (c + m) = c + 1 + m))
              (topPt (1 + (c + m)) ⟨0, by omega⟩) =
              topPt (c + 1 + m) ⟨r.val, by omega⟩ := by ext; simp [hr0]; omega
          rw [hb, ht]
        · refine Or.inl ⟨⟨r.val - 1, by omega⟩, ?_⟩
          have hb : finCongr (congrArg (2 * ·) (by omega : 1 + (c + m) = c + 1 + m))
              (shiftMid 1 (c + m) (bottomPt (c + m) ⟨r.val - 1, by omega⟩)) =
              bottomPt (c + 1 + m) ⟨r.val, by omega⟩ := by ext; simp; omega
          have ht : finCongr (congrArg (2 * ·) (by omega : 1 + (c + m) = c + 1 + m))
              (shiftMid 1 (c + m) (topPt (c + m) ⟨r.val - 1, by omega⟩)) =
              topPt (c + 1 + m) ⟨r.val, by omega⟩ := by ext; simp; omega
          rw [hb, ht]
    apply SingletonFreeNoncrossingPartition.ext; apply Finpartition.ext
    exact hparts

end Papers.arxiv_2401_06095
