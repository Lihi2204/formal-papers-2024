module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2407_09097.AffineLimits
public import Papers.arxiv_2407_09097.HomOrTractable
public import Papers.arxiv_2407_09097.CosetAIP
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Positive Power of Cohomological `k`-Consistency on `OR_T` (Theorem 5.8 and Theorem 1.3, Part 1)

This module proves:
- **Theorem 5.8 (`thm_cohomologySolvesCounterexample`)**: cohomological `k`-consistency solves
  `CSP(OR_T[Γ₁^[r₁], Γ₂^[r₂]])` for all finite Abelian `Γ₁, Γ₂` and `k ≥ max 2 (max r₁ r₂ + 1)`.
- **Theorem 1.3 (first sentence, `thm_mainPowerOfCohomology_part1`)**: cohomological
  `k`-consistency solves `CSP(OR_T[ℤ_2^[3], ℤ_3^[3]])` for every `k ≥ 4`.
-/

public section

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset

universe u v

/-! ### Theorem 5.8 and Theorem 1.3 (First Sentence): Cohomological `k`-Consistency on `OR_T` -/

/-- Helper: marginal equation of `IsZAffineSolution H z` holds for every `g` (also `g ∉ H Y`)
when `H` is `k`-consistent. -/
theorem zAffine_marginal_all {L : Language.{u, v}} {B A : Type*}
    [L.Structure B] [L.Structure A] [Fintype A] {k : ℕ}
    {H : KConsistencyFamily L B A k} (hkc : IsKConsistent H)
    {z : CSPVar L B A k → ℤ} (hz : IsZAffineSolution H z)
    (X Y : {Z : Finset B // Z.card ≤ k}) (hYX : Y.1 ⊆ X.1)
    (g : PartialHom L (B := B) (A := A) Y.1)
    [DecidablePred (fun f : PartialHom L (B := B) (A := A) X.1 ↦ f.restrict hYX = g)] :
    ∑ f ∈ (partialHomFinset (L := L) (B := B) (A := A) X.1).filter (fun f ↦ f.restrict hYX = g),
      z ⟨X, f⟩ = z ⟨Y, g⟩ := by
  obtain ⟨hz_supp, _, hz_sub⟩ := isZAffineSolution_iff.mp hz
  by_cases hg : g ∈ H Y
  · have hflt :
        (partialHomFinset (L := L) (B := B) (A := A) X.1).filter (fun f ↦ f.restrict hYX = g) =
        @Finset.filter _ (fun f ↦ f.restrict hYX = g) (Classical.decPred _)
          (partialHomFinset (L := L) (B := B) (A := A) X.1) := by
      ext f; simp
    rw [hflt]
    exact hz_sub X Y hYX g hg
  · rw [hz_supp Y g hg]
    refine Finset.sum_eq_zero fun f hf ↦ ?_
    have hfg : f.restrict hYX = g := (Finset.mem_filter.mp hf).2
    exact hz_supp X f fun hfH ↦ hg (hfg ▸ (isKConsistent_iff.mp hkc).2 X Y hYX f hfH)

private def cohomGoodElem {Γ₁ Γ₂ : Type} (e : OrElem Γ₁ Γ₂) : Prop :=
  (∃ a₁ : Γ₁, e = .inl a₁) ∨ e = .c2

private theorem cohom_left_branch_inCSP {Γ₁ Γ₂ : Type} [Fintype Γ₁] [Fintype Γ₂]
    [CommGroup Γ₁] [CommGroup Γ₂] {r₁ r₂ k : ℕ} (hk₁ : r₁ + 1 ≤ k) (hk2 : 2 ≤ k)
    {C : Type} [Finite C] [(orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure C]
    (v : C)
    (H :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) :=
        orTractableStruct
      KConsistencyFamily (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)) C (OrElem Γ₁ Γ₂) k)
    (hkc :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) :=
        orTractableStruct
      IsKConsistent H)
    (z :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) :=
        orTractableStruct
      CSPVar (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)) C (OrElem Γ₁ Γ₂) k → ℤ)
    (hz :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) :=
        orTractableStruct
      IsZAffineSolution H z)
    (hL_img :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) :=
        orTractableStruct
      ∀ (u : C) (p : PartialHom (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂))
          (B := C) (A := OrElem Γ₁ Γ₂) {u}),
        p ∈ H ⟨{u}, by simp; omega⟩ →
        IsLeftVert (L₁ := CosetLang Γ₁ r₁) (L₂ := CosetLang Γ₂ r₂) C u →
        (∃ a₁ : Γ₁, p ⟨u, Finset.mem_singleton_self u⟩ = .inl a₁) ∨
          p ⟨u, Finset.mem_singleton_self u⟩ = .c1)
    (hmass_one :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) :=
        orTractableStruct
      ∀ (u : C), orConn (L₁ := CosetLang Γ₁ r₁) (L₂ := CosetLang Γ₂ r₂) C v u →
        let _ : DecidablePred (fun p : PartialHom (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂))
            (B := C) (A := OrElem Γ₁ Γ₂) {u} ↦
            cohomGoodElem (p ⟨u, Finset.mem_singleton_self u⟩)) := Classical.decPred _
        ∑ p ∈ (partialHomFinset (L := orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂))
            (B := C) (A := OrElem Γ₁ Γ₂) {u}).filter
            (fun p ↦ cohomGoodElem (p ⟨u, Finset.mem_singleton_self u⟩)),
          z ⟨⟨{u}, by simp; omega⟩, p⟩ = 1) :
    let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
    let _ : (CosetLang Γ₁ r₁).Structure
        {u : C // orConn (L₁ := CosetLang Γ₁ r₁) (L₂ := CosetLang Γ₂ r₂) C v u ∧
          IsLeftVert (L₁ := CosetLang Γ₁ r₁) (L₂ := CosetLang Γ₂ r₂) C u} :=
      orLeftSubStruct (L₁ := CosetLang Γ₁ r₁) (L₂ := CosetLang Γ₂ r₂)
        {u : C | orConn (L₁ := CosetLang Γ₁ r₁) (L₂ := CosetLang Γ₂ r₂) C v u ∧
          IsLeftVert (L₁ := CosetLang Γ₁ r₁) (L₂ := CosetLang Γ₂ r₂) C u}
    InCSP (CosetLang Γ₁ r₁) Γ₁
      {u : C // orConn (L₁ := CosetLang Γ₁ r₁) (L₂ := CosetLang Γ₂ r₂) C v u ∧
        IsLeftVert (L₁ := CosetLang Γ₁ r₁) (L₂ := CosetLang Γ₂ r₂) C u} := by
  classical
  dsimp only
  let _ := cosetTemplate Γ₁ r₁; let _ := cosetTemplate Γ₂ r₂
  let L₁ := CosetLang Γ₁ r₁; let L₂ := CosetLang Γ₂ r₂; let L := orLang L₁ L₂
  let _ : L.Structure (OrElem Γ₁ Γ₂) := orTractableStruct
  obtain ⟨hz_supp, _, _⟩ := isZAffineSolution_iff.mp hz
  let D₁ := {u : C // orConn (L₁ := L₁) (L₂ := L₂) C v u ∧ IsLeftVert (L₁ := L₁) (L₂ := L₂) C u}
  let _ : L₁.Structure D₁ := orLeftSubStruct (L₁ := L₁) (L₂ := L₂)
    {u : C | orConn (L₁ := L₁) (L₂ := L₂) C v u ∧ IsLeftVert (L₁ := L₁) (L₂ := L₂) C u}
  let _ : Fintype D₁ := Fintype.ofFinite D₁
  apply ((aipSolves_iff.mp (thm_abelianSolvedByAIP Γ₁ r₁)) D₁).mp
  rw [aipAccepts_iff]
  let Φ : IPVar L₁ D₁ Γ₁ 1 → ℚ := fun
    | .lam X f =>
      if X.1 = ∅ then 1
      else if h1 : ∃ u : D₁, X.1 = {u} then
        let u := h1.choose
        let a₁ := f ⟨u, h1.choose_spec ▸ Finset.mem_singleton_self u⟩
        if hp : ∃ p : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {u.1},
            p ⟨u.1, Finset.mem_singleton_self u.1⟩ = .inl a₁ then
          (z ⟨⟨{u.1}, by simp; omega⟩, hp.choose⟩ : ℚ)
        else 0
      else 0
    | .mu R₁ b a =>
      let Xb : Finset C := Finset.univ.image (fun j ↦ (b.1 j).1)
      have hXb : Xb.card ≤ k :=
        Finset.card_image_le.trans (by simpa using R₁.2.2.1.trans (by omega))
      if hp : ∃ p : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) Xb,
          ∀ j, p ⟨(b.1 j).1, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ = .inl (a.1 j) then
        (z ⟨⟨Xb, hXb⟩, hp.choose⟩ : ℚ)
      else 0
  have hlam_sing : ∀ (X : {Z : Finset D₁ // Z.card ≤ 1}) (u : D₁) (hu : X.1 = {u})
      (f : X.1 → Γ₁),
      Φ (.lam X f) =
        if hp : ∃ p : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {u.1},
            p ⟨u.1, Finset.mem_singleton_self u.1⟩ =
              .inl (f ⟨u, hu ▸ Finset.mem_singleton_self u⟩) then
          (z ⟨⟨{u.1}, by simp; omega⟩, hp.choose⟩ : ℚ)
        else 0 := by
    intro X u hu f
    have hne_X : X.1 ≠ ∅ := by rw [hu]; simp
    have hex : ∃ u' : D₁, X.1 = {u'} := ⟨u, hu⟩
    simp only [Φ, hne_X, ↓reduceIte, dite_eq_left_of_eq_true (eq_true hex)]
    have hueq : hex.choose = u := Finset.singleton_injective (hex.choose_spec.symm.trans hu)
    cases hueq
    rfl
  have hB1_sing : ∀ (u : D₁),
      (∑ a₁ : Γ₁,
        if hp : ∃ p : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {u.1},
            p ⟨u.1, Finset.mem_singleton_self u.1⟩ = .inl a₁ then
          (z ⟨⟨{u.1}, by simp; omega⟩, hp.choose⟩ : ℚ)
        else 0) = 1 := by
    intro u
    have hmu1_int :
        ∑ p ∈ (partialHomFinset (L := L) (B := C) (A := OrElem Γ₁ Γ₂) {u.1}).filter
          (fun p ↦ cohomGoodElem (p ⟨u.1, Finset.mem_singleton_self u.1⟩)),
          z ⟨⟨{u.1}, by simp; omega⟩, p⟩ = 1 := by
      have hm := hmass_one u.1 u.2.1
      dsimp only at hm
      exact (Finset.sum_congr (by ext p; simp) (fun _ _ ↦ rfl)).trans hm
    have hmu1 :
        (∑ p ∈ (partialHomFinset (L := L) (B := C) (A := OrElem Γ₁ Γ₂) {u.1}).filter
          (fun p ↦ cohomGoodElem (p ⟨u.1, Finset.mem_singleton_self u.1⟩)),
          (z ⟨⟨{u.1}, by simp; omega⟩, p⟩ : ℚ)) = 1 := by
      exact_mod_cast hmu1_int
    rw [← hmu1]
    symm
    have hsum_some :
        ∑ p ∈ (partialHomFinset (L := L) (B := C) (A := OrElem Γ₁ Γ₂) {u.1}).filter
          (fun p ↦ cohomGoodElem (p ⟨u.1, Finset.mem_singleton_self u.1⟩)),
          (z ⟨⟨{u.1}, by simp; omega⟩, p⟩ : ℚ) =
        ∑ p ∈ (partialHomFinset (L := L) (B := C) (A := OrElem Γ₁ Γ₂) {u.1}).filter
          (fun p ↦ ∃ a₁ : Γ₁, p ⟨u.1, Finset.mem_singleton_self u.1⟩ = .inl a₁),
          (z ⟨⟨{u.1}, by simp; omega⟩, p⟩ : ℚ) := by
      symm
      refine Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)
      · simp only [Finset.mem_filter, mem_partialHomFinset, true_and] at hp ⊢
        exact Or.inl hp
      · simp only [Finset.mem_filter, mem_partialHomFinset, true_and] at hp hnot
        have hp_c2 : p ⟨u.1, Finset.mem_singleton_self u.1⟩ = .c2 := hp.resolve_left hnot
        have hpnotH : p ∉ H ⟨{u.1}, by simp; omega⟩ := by
          intro hpH
          rcases hL_img u.1 p hpH u.2.2 with ⟨a₁, ha₁⟩ | hc1
          · cases hp_c2.symm.trans ha₁
          · cases hp_c2.symm.trans hc1
        exact_mod_cast hz_supp ⟨{u.1}, by simp; omega⟩ p hpnotH
    rw [hsum_some]
    refine Finset.sum_of_injOn (fun p ↦ (match p ⟨u.1, Finset.mem_singleton_self u.1⟩ with
        | .inl a₁ => a₁ | _ => 1)) ?_ (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, mem_partialHomFinset, true_and] at hp₁ hp₂
      obtain ⟨a₁, ha₁⟩ := hp₁; obtain ⟨a₂, ha₂⟩ := hp₂
      simp only [ha₁, ha₂] at hEq
      ext ⟨x, hx⟩
      have hx' : x = u.1 := Finset.mem_singleton.mp hx
      subst hx'
      exact ha₁.trans (congrArg OrElem.inl hEq |>.trans ha₂.symm)
    · intro a₁ _ hnot
      split_ifs with hp
      · exfalso; apply hnot
        refine ⟨hp.choose, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, mem_partialHomFinset, true_and]
          exact ⟨a₁, hp.choose_spec⟩
        · simp [hp.choose_spec]
      · rfl
    · intro p hp
      simp only [Finset.mem_filter, mem_partialHomFinset, true_and] at hp
      obtain ⟨a₁, ha₁⟩ := hp
      simp only [ha₁]
      have hex : ∃ q : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {u.1},
          q ⟨u.1, Finset.mem_singleton_self u.1⟩ = .inl a₁ := ⟨p, ha₁⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      have huniq : hex.choose = p := by
        ext ⟨x, hx⟩; have hx' : x = u.1 := Finset.mem_singleton.mp hx; subst hx'
        exact hex.choose_spec.trans ha₁.symm
      rw [huniq]
  have hB1 : ∀ X : {Z : Finset D₁ // Z.card ≤ 1}, ∑ f ∈ mapFinset X.1, Φ (.lam X f) = 1 := by
    intro X
    by_cases h0 : X.1 = ∅
    · let f₀ : X.1 → Γ₁ := fun x ↦ False.elim (Finset.notMem_empty x.1 (by rw [← h0]; exact x.2))
      have hset : mapFinset (A := Γ₁) X.1 = {f₀} := by
        ext f; simp only [mem_mapFinset, Finset.mem_singleton, true_iff]
        funext x; exact False.elim (Finset.notMem_empty x.1 (by rw [← h0]; exact x.2))
      rw [hset, Finset.sum_singleton]; simp [Φ, h0]
    · obtain ⟨u, hu_mem⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have hu : X.1 = {u} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hu_mem, fun y hy ↦ Finset.card_le_one.mp X.2 y hy u hu_mem⟩
      let e : (X.1 → Γ₁) ≃ Γ₁ :=
        { toFun := fun f ↦ f ⟨u, hu ▸ Finset.mem_singleton_self u⟩
          invFun := fun a₁ _ ↦ a₁
          left_inv := fun f ↦ funext fun x ↦ congrArg f
            (Subtype.ext (Finset.mem_singleton.mp (by simpa [hu] using x.2)).symm)
          right_inv := fun _ ↦ rfl }
      rw [← hB1_sing u]
      refine Finset.sum_equiv e (fun _ ↦ by simp) (fun f _ ↦ ?_)
      exact hlam_sing X u hu f
  refine ⟨Φ, isAIPSolution_iff.mpr ⟨isIPSolution_iff.mpr ⟨hB1, ?_, ?_⟩, fun x ↦ ?_⟩⟩
  · intro X Y hYX g
    dsimp only
    by_cases hY0 : Y.1 = ∅
    · refine (Finset.sum_congr (s₂ := mapFinset X.1) (by
          ext f; simp only [Finset.mem_filter, mem_mapFinset, true_and, iff_true]
          funext y; exact False.elim (Finset.notMem_empty y.1 (by simpa [hY0] using y.2)))
        (fun _ _ ↦ rfl)).trans ?_
      rw [hB1 X]; simp [Φ, hY0]
    · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hY0
      have hYeq : Y.1 = {u} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hu, fun y hy ↦ Finset.card_le_one.mp Y.2 y hy u hu⟩
      have hXY : X = Y := Subtype.ext (Finset.eq_of_subset_of_card_le hYX
        (by rw [hYeq, Finset.card_singleton]; exact X.2)).symm
      subst hXY
      refine (Finset.sum_congr ?_ (fun _ _ ↦ rfl)).trans (Finset.sum_singleton _ g)
      ext f; simp
  · intro r R₁ b idx f
    dsimp only
    let u₀ : D₁ := b.1 (idx 0)
    have hu₀_eq : (tupleImage b.1 idx).1 = {u₀} := by
      ext x; rw [mem_tupleImage_iff, Finset.mem_singleton]
      exact ⟨fun ⟨j, hj⟩ ↦ by rw [Fin.eq_zero j] at hj; exact hj.symm, fun h ↦ ⟨0, h.symm⟩⟩
    let a₀ : Γ₁ := f ⟨u₀, hu₀_eq ▸ Finset.mem_singleton_self u₀⟩
    rw [hlam_sing (tupleImage b.1 idx) u₀ hu₀_eq f]
    let Xb : {Z : Finset C // Z.card ≤ k} :=
      ⟨Finset.univ.image (fun j ↦ (b.1 j).1),
        Finset.card_image_le.trans (by simpa using R₁.2.2.1.trans (by omega))⟩
    have hsu : ({u₀.1} : Finset C) ⊆ Xb.1 := Finset.singleton_subset_iff.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_univ (idx 0)))
    by_cases hp0 : ∃ p₀ : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {u₀.1},
        p₀ ⟨u₀.1, Finset.mem_singleton_self u₀.1⟩ = .inl a₀
    · rw [dite_eq_left_of_eq_true (eq_true hp0)]
      let Sp : Finset (PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) Xb.1) :=
        (partialHomFinset (L := L) (B := C) (A := OrElem Γ₁ Γ₂) Xb.1).filter
          (fun p ↦ p.restrict hsu = hp0.choose)
      have hmarg := zAffine_marginal_all hkc hz Xb ⟨{u₀.1}, by simp; omega⟩ hsu hp0.choose
      have hmarg_q : (z ⟨⟨{u₀.1}, by simp; omega⟩, hp0.choose⟩ : ℚ) =
          ∑ p ∈ Sp, (z ⟨Xb, p⟩ : ℚ) := by
        exact_mod_cast hmarg.symm
      rw [hmarg_q]
      symm
      have hmem_a : ∀ p ∈ Sp,
          ∃ a : {t : Fin r → Γ₁ // RelMap R₁ t},
            (∀ j, p ⟨(b.1 j).1, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ = .inl (a.1 j)) ∧
            (∀ j : Fin 1, a.1 (idx j) = f ⟨b.1 (idx j), mem_tupleImage_apply b.1 idx j⟩) := by
        intro p hp
        have hres := (Finset.mem_filter.mp hp).2
        have hpu0 : p ⟨u₀.1, hsu (Finset.mem_singleton_self u₀.1)⟩ = .inl a₀ := by
          have h1 := congrArg (fun q : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {u₀.1} ↦
            q ⟨u₀.1, Finset.mem_singleton_self u₀.1⟩) hres
          exact h1.trans hp0.choose_spec
        rcases p.map_rel (.left R₁)
            (fun j ↦ ⟨(b.1 j).1, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) b.2 with
          ⟨a, ha, hRa⟩ | hc | ⟨_, ⟨_, _, hE, _⟩, _⟩
        · refine ⟨⟨a, hRa⟩, fun j ↦ congrFun ha j, fun j ↦ ?_⟩
          rw [Fin.eq_zero j]
          have h1 := congrFun ha (idx 0)
          exact OrElem.inl.inj (h1.symm.trans hpu0)
        · have h1 := hc (idx 0)
          exact False.elim (by cases h1.symm.trans hpu0)
        · exact False.elim hE
      obtain ⟨Δ, δ, hΔδ⟩ := isRightCoset_iff.mp R₁.2.2.2
      let defA : {t : Fin r → Γ₁ // RelMap R₁ t} :=
        ⟨δ, by rw [cosetTemplate_relMap, hΔδ]; exact ⟨1, Δ.one_mem, one_mul δ⟩⟩
      let toA (p : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) Xb.1) :
          {t : Fin r → Γ₁ // RelMap R₁ t} :=
        if hp : p ∈ Sp then (hmem_a p hp).choose else defA
      refine Finset.sum_of_injOn toA ?_ ?_ ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ hEq
        have hp₁' : p₁ ∈ Sp := Finset.mem_coe.mp hp₁
        have hp₂' : p₂ ∈ Sp := Finset.mem_coe.mp hp₂
        have h1 := (hmem_a p₁ hp₁').choose_spec.1
        have h2 := (hmem_a p₂ hp₂').choose_spec.1
        have hto : (hmem_a p₁ hp₁').choose = (hmem_a p₂ hp₂').choose := by
          simpa [toA, dite_eq_left_of_eq_true (eq_true hp₁'),
            dite_eq_left_of_eq_true (eq_true hp₂')] using hEq
        ext ⟨x, hx⟩
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact (h1 j).trans (by rw [hto]; exact (h2 j).symm)
      · intro p hp
        have hp' : p ∈ Sp := Finset.mem_coe.mp hp
        simp only [Finset.mem_coe, Finset.mem_filter, mem_relTupleFinset, true_and, toA,
          dite_eq_left_of_eq_true (eq_true hp')]
        exact (hmem_a p hp').choose_spec.2
      · intro a ha hnot
        simp only [Finset.mem_filter, mem_relTupleFinset, true_and] at ha
        simp only [Φ]
        split_ifs with hp
        · exfalso; apply hnot
          have hp_in : hp.choose ∈ Sp := by
            refine Finset.mem_filter.mpr ⟨mem_partialHomFinset _, ?_⟩
            ext ⟨x, hx⟩
            have hx' : x = u₀.1 := Finset.mem_singleton.mp hx
            subst hx'
            have h1 := hp.choose_spec (idx 0)
            have h2 := ha 0
            change hp.choose ⟨(b.1 (idx 0)).1, _⟩ = hp0.choose ⟨u₀.1, _⟩
            rw [h1, hp0.choose_spec]
            exact congrArg OrElem.inl h2
          refine ⟨hp.choose, hp_in, ?_⟩
          simp only [toA, dite_eq_left_of_eq_true (eq_true hp_in)]
          apply Subtype.ext; funext j
          exact OrElem.inl.inj (((hmem_a hp.choose hp_in).choose_spec.1 j).symm.trans
            (hp.choose_spec j))
        · rfl
      · intro p hp
        have hspec := (hmem_a p hp).choose_spec.1
        simp only [toA, dite_eq_left_of_eq_true (eq_true hp), Φ]
        have hex : ∃ q : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) Xb.1,
            ∀ j, q ⟨(b.1 j).1, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ =
              .inl ((hmem_a p hp).choose.1 j) := ⟨p, hspec⟩
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        have huniq : hex.choose = p := by
          ext ⟨x, hx⟩
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
          exact (hex.choose_spec j).trans (hspec j).symm
        rw [huniq]
    · rw [dite_eq_right_of_eq_false (eq_false hp0)]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      simp only [Finset.mem_filter, mem_relTupleFinset, true_and] at ha
      simp only [Φ]
      split_ifs with hp
      · exfalso; apply hp0
        refine ⟨hp.choose.restrict hsu, ?_⟩
        change hp.choose ⟨(b.1 (idx 0)).1, _⟩ = .inl a₀
        rw [hp.choose_spec (idx 0)]
        exact congrArg OrElem.inl (ha 0)
      · rfl
  · cases x with
    | lam X f =>
      simp only [Φ]
      split_ifs with h0 h1 hp
      · exact ⟨1, by simp⟩
      · exact ⟨z _, rfl⟩
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
    | mu R₁ b a =>
      simp only [Φ]
      split_ifs
      · exact ⟨z _, rfl⟩
      · exact ⟨0, by simp⟩

private theorem cohom_right_branch_inCSP {Γ₁ Γ₂ : Type} [Fintype Γ₁] [Fintype Γ₂]
    [CommGroup Γ₁] [CommGroup Γ₂] {r₁ r₂ k : ℕ} (hk₂ : r₂ + 1 ≤ k) (hk2 : 2 ≤ k)
    {C : Type} [Finite C] [(orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure C]
    (v : C)
    (H :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) :=
        orTractableStruct
      KConsistencyFamily (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)) C (OrElem Γ₁ Γ₂) k)
    (hkc :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) :=
        orTractableStruct
      IsKConsistent H)
    (z :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) :=
        orTractableStruct
      CSPVar (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)) C (OrElem Γ₁ Γ₂) k → ℤ)
    (hz :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) :=
        orTractableStruct
      IsZAffineSolution H z)
    (hR_img :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) :=
        orTractableStruct
      ∀ (u : C) (p : PartialHom (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂))
          (B := C) (A := OrElem Γ₁ Γ₂) {u}),
        p ∈ H ⟨{u}, by simp; omega⟩ →
        IsRightVert (L₁ := CosetLang Γ₁ r₁) (L₂ := CosetLang Γ₂ r₂) C u →
        (∃ a₂ : Γ₂, p ⟨u, Finset.mem_singleton_self u⟩ = .inr a₂) ∨
          p ⟨u, Finset.mem_singleton_self u⟩ = .c2)
    (hmass_zero :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) :=
        orTractableStruct
      ∀ (u : C), orConn (L₁ := CosetLang Γ₁ r₁) (L₂ := CosetLang Γ₂ r₂) C v u →
        let _ : DecidablePred (fun p : PartialHom (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂))
            (B := C) (A := OrElem Γ₁ Γ₂) {u} ↦
            cohomGoodElem (p ⟨u, Finset.mem_singleton_self u⟩)) := Classical.decPred _
        ∑ p ∈ (partialHomFinset (L := orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂))
            (B := C) (A := OrElem Γ₁ Γ₂) {u}).filter
            (fun p ↦ cohomGoodElem (p ⟨u, Finset.mem_singleton_self u⟩)),
          z ⟨⟨{u}, by simp; omega⟩, p⟩ = 0) :
    let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
    let _ : (CosetLang Γ₂ r₂).Structure
        {u : C // orConn (L₁ := CosetLang Γ₁ r₁) (L₂ := CosetLang Γ₂ r₂) C v u ∧
          IsRightVert (L₁ := CosetLang Γ₁ r₁) (L₂ := CosetLang Γ₂ r₂) C u} :=
      orRightSubStruct (L₁ := CosetLang Γ₁ r₁) (L₂ := CosetLang Γ₂ r₂)
        {u : C | orConn (L₁ := CosetLang Γ₁ r₁) (L₂ := CosetLang Γ₂ r₂) C v u ∧
          IsRightVert (L₁ := CosetLang Γ₁ r₁) (L₂ := CosetLang Γ₂ r₂) C u}
    InCSP (CosetLang Γ₂ r₂) Γ₂
      {u : C // orConn (L₁ := CosetLang Γ₁ r₁) (L₂ := CosetLang Γ₂ r₂) C v u ∧
        IsRightVert (L₁ := CosetLang Γ₁ r₁) (L₂ := CosetLang Γ₂ r₂) C u} := by
  classical
  dsimp only
  let _ := cosetTemplate Γ₁ r₁; let _ := cosetTemplate Γ₂ r₂
  let L₁ := CosetLang Γ₁ r₁; let L₂ := CosetLang Γ₂ r₂; let L := orLang L₁ L₂
  let _ : L.Structure (OrElem Γ₁ Γ₂) := orTractableStruct
  obtain ⟨hz_supp, hz_sum, _⟩ := isZAffineSolution_iff.mp hz
  let D₂ := {u : C // orConn (L₁ := L₁) (L₂ := L₂) C v u ∧
    IsRightVert (L₁ := L₁) (L₂ := L₂) C u}
  let _ : L₂.Structure D₂ := orRightSubStruct (L₁ := L₁) (L₂ := L₂)
    {u : C | orConn (L₁ := L₁) (L₂ := L₂) C v u ∧ IsRightVert (L₁ := L₁) (L₂ := L₂) C u}
  let _ : Fintype D₂ := Fintype.ofFinite D₂
  apply ((aipSolves_iff.mp (thm_abelianSolvedByAIP Γ₂ r₂)) D₂).mp
  rw [aipAccepts_iff]
  let Φ : IPVar L₂ D₂ Γ₂ 1 → ℚ := fun
    | .lam X f =>
      if X.1 = ∅ then 1
      else if h1 : ∃ u : D₂, X.1 = {u} then
        let u := h1.choose
        let a₂ := f ⟨u, h1.choose_spec ▸ Finset.mem_singleton_self u⟩
        if hp : ∃ p : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {u.1},
            p ⟨u.1, Finset.mem_singleton_self u.1⟩ = .inr a₂ then
          (z ⟨⟨{u.1}, by simp; omega⟩, hp.choose⟩ : ℚ)
        else 0
      else 0
    | .mu R₂ b a =>
      let Xb : Finset C := Finset.univ.image (fun j ↦ (b.1 j).1)
      have hXb : Xb.card ≤ k :=
        Finset.card_image_le.trans (by simpa using R₂.2.2.1.trans (by omega))
      if hp : ∃ p : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) Xb,
          ∀ j, p ⟨(b.1 j).1, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ = .inr (a.1 j) then
        (z ⟨⟨Xb, hXb⟩, hp.choose⟩ : ℚ)
      else 0
  have hlam_sing : ∀ (X : {Z : Finset D₂ // Z.card ≤ 1}) (u : D₂) (hu : X.1 = {u})
      (f : X.1 → Γ₂),
      Φ (.lam X f) =
        if hp : ∃ p : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {u.1},
            p ⟨u.1, Finset.mem_singleton_self u.1⟩ =
              .inr (f ⟨u, hu ▸ Finset.mem_singleton_self u⟩) then
          (z ⟨⟨{u.1}, by simp; omega⟩, hp.choose⟩ : ℚ)
        else 0 := by
    intro X u hu f
    have hne_X : X.1 ≠ ∅ := by rw [hu]; simp
    have hex : ∃ u' : D₂, X.1 = {u'} := ⟨u, hu⟩
    simp only [Φ, hne_X, ↓reduceIte, dite_eq_left_of_eq_true (eq_true hex)]
    have hueq : hex.choose = u := Finset.singleton_injective (hex.choose_spec.symm.trans hu)
    cases hueq
    rfl
  have hB1_sing : ∀ (u : D₂),
      (∑ a₂ : Γ₂,
        if hp : ∃ p : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {u.1},
            p ⟨u.1, Finset.mem_singleton_self u.1⟩ = .inr a₂ then
          (z ⟨⟨{u.1}, by simp; omega⟩, hp.choose⟩ : ℚ)
        else 0) = 1 := by
    intro u
    have hmu0 :
        ∑ p ∈ (partialHomFinset (L := L) (B := C) (A := OrElem Γ₁ Γ₂) {u.1}).filter
          (fun p ↦ cohomGoodElem (p ⟨u.1, Finset.mem_singleton_self u.1⟩)),
          z ⟨⟨{u.1}, by simp; omega⟩, p⟩ = 0 := by
      have hm := hmass_zero u.1 u.2.1
      dsimp only at hm
      exact (Finset.sum_congr (by ext p; simp) (fun _ _ ↦ rfl)).trans hm
    have hbad_sum :
        ∑ p ∈ (partialHomFinset (L := L) (B := C) (A := OrElem Γ₁ Γ₂) {u.1}).filter
          (fun p ↦ ¬ cohomGoodElem (p ⟨u.1, Finset.mem_singleton_self u.1⟩)),
          z ⟨⟨{u.1}, by simp; omega⟩, p⟩ = 1 := by
      have htot := hz_sum ⟨{u.1}, by simp; omega⟩
      rw [← Finset.sum_filter_add_sum_filter_not
        (partialHomFinset (L := L) (B := C) (A := OrElem Γ₁ Γ₂) {u.1})
        (fun p ↦ cohomGoodElem (p ⟨u.1, Finset.mem_singleton_self u.1⟩))] at htot
      rw [hmu0, zero_add] at htot
      exact htot
    have hbad_q : (∑ p ∈ (partialHomFinset (L := L) (B := C) (A := OrElem Γ₁ Γ₂) {u.1}).filter
          (fun p ↦ ¬ cohomGoodElem (p ⟨u.1, Finset.mem_singleton_self u.1⟩)),
          (z ⟨⟨{u.1}, by simp; omega⟩, p⟩ : ℚ)) = 1 := by
      exact_mod_cast hbad_sum
    rw [← hbad_q]
    symm
    have hsum_inr :
        ∑ p ∈ (partialHomFinset (L := L) (B := C) (A := OrElem Γ₁ Γ₂) {u.1}).filter
          (fun p ↦ ¬ cohomGoodElem (p ⟨u.1, Finset.mem_singleton_self u.1⟩)),
          (z ⟨⟨{u.1}, by simp; omega⟩, p⟩ : ℚ) =
        ∑ p ∈ (partialHomFinset (L := L) (B := C) (A := OrElem Γ₁ Γ₂) {u.1}).filter
          (fun p ↦ ∃ a₂ : Γ₂, p ⟨u.1, Finset.mem_singleton_self u.1⟩ = .inr a₂),
          (z ⟨⟨{u.1}, by simp; omega⟩, p⟩ : ℚ) := by
      symm
      refine Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)
      · simp only [Finset.mem_filter, mem_partialHomFinset, true_and] at hp ⊢
        obtain ⟨a₂, ha₂⟩ := hp
        simp [cohomGoodElem, ha₂]
      · simp only [Finset.mem_filter, mem_partialHomFinset, true_and] at hp hnot
        have hpnotH : p ∉ H ⟨{u.1}, by simp; omega⟩ := by
          intro hpH
          rcases hR_img u.1 p hpH u.2.2 with ⟨a₂, ha₂⟩ | hc2
          · exact hnot ⟨a₂, ha₂⟩
          · exact hp (Or.inr hc2)
        exact_mod_cast hz_supp ⟨{u.1}, by simp; omega⟩ p hpnotH
    rw [hsum_inr]
    refine Finset.sum_of_injOn (fun p ↦ (match p ⟨u.1, Finset.mem_singleton_self u.1⟩ with
        | .inr a₂ => a₂ | _ => 1)) ?_ (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, mem_partialHomFinset, true_and] at hp₁ hp₂
      obtain ⟨a₁, ha₁⟩ := hp₁; obtain ⟨a₂, ha₂⟩ := hp₂
      simp only [ha₁, ha₂] at hEq
      ext ⟨x, hx⟩
      have hx' : x = u.1 := Finset.mem_singleton.mp hx
      subst hx'
      exact ha₁.trans (congrArg OrElem.inr hEq |>.trans ha₂.symm)
    · intro a₂ _ hnot
      split_ifs with hp
      · exfalso; apply hnot
        refine ⟨hp.choose, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, mem_partialHomFinset, true_and]
          exact ⟨a₂, hp.choose_spec⟩
        · simp [hp.choose_spec]
      · rfl
    · intro p hp
      simp only [Finset.mem_filter, mem_partialHomFinset, true_and] at hp
      obtain ⟨a₂, ha₂⟩ := hp
      simp only [ha₂]
      have hex : ∃ q : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {u.1},
          q ⟨u.1, Finset.mem_singleton_self u.1⟩ = .inr a₂ := ⟨p, ha₂⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      have huniq : hex.choose = p := by
        ext ⟨x, hx⟩; have hx' : x = u.1 := Finset.mem_singleton.mp hx; subst hx'
        exact hex.choose_spec.trans ha₂.symm
      rw [huniq]
  have hB1 : ∀ X : {Z : Finset D₂ // Z.card ≤ 1}, ∑ f ∈ mapFinset X.1, Φ (.lam X f) = 1 := by
    intro X
    by_cases h0 : X.1 = ∅
    · let f₀ : X.1 → Γ₂ := fun x ↦ False.elim (Finset.notMem_empty x.1 (by rw [← h0]; exact x.2))
      have hset : mapFinset (A := Γ₂) X.1 = {f₀} := by
        ext f; simp only [mem_mapFinset, Finset.mem_singleton, true_iff]
        funext x; exact False.elim (Finset.notMem_empty x.1 (by rw [← h0]; exact x.2))
      rw [hset, Finset.sum_singleton]; simp [Φ, h0]
    · obtain ⟨u, hu_mem⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have hu : X.1 = {u} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hu_mem, fun y hy ↦ Finset.card_le_one.mp X.2 y hy u hu_mem⟩
      let e : (X.1 → Γ₂) ≃ Γ₂ :=
        { toFun := fun f ↦ f ⟨u, hu ▸ Finset.mem_singleton_self u⟩
          invFun := fun a₂ _ ↦ a₂
          left_inv := fun f ↦ funext fun x ↦ congrArg f
            (Subtype.ext (Finset.mem_singleton.mp (by simpa [hu] using x.2)).symm)
          right_inv := fun _ ↦ rfl }
      rw [← hB1_sing u]
      refine Finset.sum_equiv e (fun _ ↦ by simp) (fun f _ ↦ ?_)
      exact hlam_sing X u hu f
  refine ⟨Φ, isAIPSolution_iff.mpr ⟨isIPSolution_iff.mpr ⟨hB1, ?_, ?_⟩, fun x ↦ ?_⟩⟩
  · intro X Y hYX g
    dsimp only
    by_cases hY0 : Y.1 = ∅
    · refine (Finset.sum_congr (s₂ := mapFinset X.1) (by
          ext f; simp only [Finset.mem_filter, mem_mapFinset, true_and, iff_true]
          funext y; exact False.elim (Finset.notMem_empty y.1 (by simpa [hY0] using y.2)))
        (fun _ _ ↦ rfl)).trans ?_
      rw [hB1 X]; simp [Φ, hY0]
    · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hY0
      have hYeq : Y.1 = {u} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hu, fun y hy ↦ Finset.card_le_one.mp Y.2 y hy u hu⟩
      have hXY : X = Y := Subtype.ext (Finset.eq_of_subset_of_card_le hYX
        (by rw [hYeq, Finset.card_singleton]; exact X.2)).symm
      subst hXY
      refine (Finset.sum_congr ?_ (fun _ _ ↦ rfl)).trans (Finset.sum_singleton _ g)
      ext f; simp
  · intro r R₂ b idx f
    dsimp only
    let u₀ : D₂ := b.1 (idx 0)
    have hu₀_eq : (tupleImage b.1 idx).1 = {u₀} := by
      ext x; rw [mem_tupleImage_iff, Finset.mem_singleton]
      exact ⟨fun ⟨j, hj⟩ ↦ by rw [Fin.eq_zero j] at hj; exact hj.symm, fun h ↦ ⟨0, h.symm⟩⟩
    let a₀ : Γ₂ := f ⟨u₀, hu₀_eq ▸ Finset.mem_singleton_self u₀⟩
    rw [hlam_sing (tupleImage b.1 idx) u₀ hu₀_eq f]
    let Xb : {Z : Finset C // Z.card ≤ k} :=
      ⟨Finset.univ.image (fun j ↦ (b.1 j).1),
        Finset.card_image_le.trans (by simpa using R₂.2.2.1.trans (by omega))⟩
    have hsu : ({u₀.1} : Finset C) ⊆ Xb.1 := Finset.singleton_subset_iff.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_univ (idx 0)))
    by_cases hp0 : ∃ p₀ : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {u₀.1},
        p₀ ⟨u₀.1, Finset.mem_singleton_self u₀.1⟩ = .inr a₀
    · rw [dite_eq_left_of_eq_true (eq_true hp0)]
      let Sp : Finset (PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) Xb.1) :=
        (partialHomFinset (L := L) (B := C) (A := OrElem Γ₁ Γ₂) Xb.1).filter
          (fun p ↦ p.restrict hsu = hp0.choose)
      have hmarg := zAffine_marginal_all hkc hz Xb ⟨{u₀.1}, by simp; omega⟩ hsu hp0.choose
      have hmarg_q : (z ⟨⟨{u₀.1}, by simp; omega⟩, hp0.choose⟩ : ℚ) =
          ∑ p ∈ Sp, (z ⟨Xb, p⟩ : ℚ) := by
        exact_mod_cast hmarg.symm
      rw [hmarg_q]
      symm
      have hmem_a : ∀ p ∈ Sp,
          ∃ a : {t : Fin r → Γ₂ // RelMap R₂ t},
            (∀ j, p ⟨(b.1 j).1, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ = .inr (a.1 j)) ∧
            (∀ j : Fin 1, a.1 (idx j) = f ⟨b.1 (idx j), mem_tupleImage_apply b.1 idx j⟩) := by
        intro p hp
        have hres := (Finset.mem_filter.mp hp).2
        have hpu0 : p ⟨u₀.1, hsu (Finset.mem_singleton_self u₀.1)⟩ = .inr a₀ := by
          have h1 := congrArg (fun q : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {u₀.1} ↦
            q ⟨u₀.1, Finset.mem_singleton_self u₀.1⟩) hres
          exact h1.trans hp0.choose_spec
        rcases p.map_rel (.right R₂)
            (fun j ↦ ⟨(b.1 j).1, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) b.2 with
          ⟨a, ha, hRa⟩ | hc | ⟨_, ⟨_, _, hE, _⟩, _⟩
        · refine ⟨⟨a, hRa⟩, fun j ↦ congrFun ha j, fun j ↦ ?_⟩
          rw [Fin.eq_zero j]
          have h1 := congrFun ha (idx 0)
          exact OrElem.inr.inj (h1.symm.trans hpu0)
        · have h1 := hc (idx 0)
          exact False.elim (by cases h1.symm.trans hpu0)
        · exact False.elim hE
      obtain ⟨Δ, δ, hΔδ⟩ := isRightCoset_iff.mp R₂.2.2.2
      let defA : {t : Fin r → Γ₂ // RelMap R₂ t} :=
        ⟨δ, by rw [cosetTemplate_relMap, hΔδ]; exact ⟨1, Δ.one_mem, one_mul δ⟩⟩
      let toA (p : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) Xb.1) :
          {t : Fin r → Γ₂ // RelMap R₂ t} :=
        if hp : p ∈ Sp then (hmem_a p hp).choose else defA
      refine Finset.sum_of_injOn toA ?_ ?_ ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ hEq
        have hp₁' : p₁ ∈ Sp := Finset.mem_coe.mp hp₁
        have hp₂' : p₂ ∈ Sp := Finset.mem_coe.mp hp₂
        have h1 := (hmem_a p₁ hp₁').choose_spec.1
        have h2 := (hmem_a p₂ hp₂').choose_spec.1
        have hto : (hmem_a p₁ hp₁').choose = (hmem_a p₂ hp₂').choose := by
          simpa [toA, dite_eq_left_of_eq_true (eq_true hp₁'),
            dite_eq_left_of_eq_true (eq_true hp₂')] using hEq
        ext ⟨x, hx⟩
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact (h1 j).trans (by rw [hto]; exact (h2 j).symm)
      · intro p hp
        have hp' : p ∈ Sp := Finset.mem_coe.mp hp
        simp only [Finset.mem_coe, Finset.mem_filter, mem_relTupleFinset, true_and, toA,
          dite_eq_left_of_eq_true (eq_true hp')]
        exact (hmem_a p hp').choose_spec.2
      · intro a ha hnot
        simp only [Finset.mem_filter, mem_relTupleFinset, true_and] at ha
        simp only [Φ]
        split_ifs with hp
        · exfalso; apply hnot
          have hp_in : hp.choose ∈ Sp := by
            refine Finset.mem_filter.mpr ⟨mem_partialHomFinset _, ?_⟩
            ext ⟨x, hx⟩
            have hx' : x = u₀.1 := Finset.mem_singleton.mp hx
            subst hx'
            have h1 := hp.choose_spec (idx 0)
            have h2 := ha 0
            change hp.choose ⟨(b.1 (idx 0)).1, _⟩ = hp0.choose ⟨u₀.1, _⟩
            rw [h1, hp0.choose_spec]
            exact congrArg OrElem.inr h2
          refine ⟨hp.choose, hp_in, ?_⟩
          simp only [toA, dite_eq_left_of_eq_true (eq_true hp_in)]
          apply Subtype.ext; funext j
          exact OrElem.inr.inj (((hmem_a hp.choose hp_in).choose_spec.1 j).symm.trans
            (hp.choose_spec j))
        · rfl
      · intro p hp
        have hspec := (hmem_a p hp).choose_spec.1
        simp only [toA, dite_eq_left_of_eq_true (eq_true hp), Φ]
        have hex : ∃ q : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) Xb.1,
            ∀ j, q ⟨(b.1 j).1, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ =
              .inr ((hmem_a p hp).choose.1 j) := ⟨p, hspec⟩
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        have huniq : hex.choose = p := by
          ext ⟨x, hx⟩
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
          exact (hex.choose_spec j).trans (hspec j).symm
        rw [huniq]
    · rw [dite_eq_right_of_eq_false (eq_false hp0)]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      simp only [Finset.mem_filter, mem_relTupleFinset, true_and] at ha
      simp only [Φ]
      split_ifs with hp
      · exfalso; apply hp0
        refine ⟨hp.choose.restrict hsu, ?_⟩
        change hp.choose ⟨(b.1 (idx 0)).1, _⟩ = .inr a₀
        rw [hp.choose_spec (idx 0)]
        exact congrArg OrElem.inr (ha 0)
      · rfl
  · cases x with
    | lam X f =>
      simp only [Φ]
      split_ifs with h0 h1 hp
      · exact ⟨1, by simp⟩
      · exact ⟨z _, rfl⟩
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
    | mu R₂ b a =>
      simp only [Φ]
      split_ifs
      · exact ⟨z _, rfl⟩
      · exact ⟨0, by simp⟩

/-- **Theorem 5.8 (`thm:cohomologySolvesCounterexample`)**: For any finite Abelian groups `Γ₁, Γ₂`,
arities `r₁, r₂ : ℕ`, and width `k` with `r₁ + 1 ≤ k`, `r₂ + 1 ≤ k`, and `2 ≤ k`, cohomological
`k`-consistency solves `CSP(OR_T[Γ₁^[r₁], Γ₂^[r₂]])`. -/
theorem thm_cohomologySolvesCounterexample (Γ₁ Γ₂ : Type) [Fintype Γ₁] [Fintype Γ₂]
    [CommGroup Γ₁] [CommGroup Γ₂] (r₁ r₂ k : ℕ)
    (hk₁ : r₁ + 1 ≤ k) (hk₂ : r₂ + 1 ≤ k) (hk2 : 2 ≤ k) :
    let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
    let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
    let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) :=
      orTractableStruct
    CohomSolves (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)) (OrElem Γ₁ Γ₂) (fun _ ↦ k) := by
  classical
  dsimp only
  let _ := cosetTemplate Γ₁ r₁; let _ := cosetTemplate Γ₂ r₂
  let L₁ := CosetLang Γ₁ r₁; let L₂ := CosetLang Γ₂ r₂; let L := orLang L₁ L₂
  let _ : L.Structure (OrElem Γ₁ Γ₂) := orTractableStruct
  rw [cohomSolves_iff]
  intro C _ _
  refine ⟨fun hacc ↦ ?_, cohomAccepts_of_inCSP k⟩
  let H := cohomKConsistency L C (OrElem Γ₁ Γ₂) k
  have hH := isCohomStable_iff.mp (isCohomStable_cohomKConsistency L C (OrElem Γ₁ Γ₂) k)
  have hkc := isKConsistent_iff.mp hH.1
  have hne : ∀ X : {Z : Finset C // Z.card ≤ k}, (H X).Nonempty := cohomAccepts_iff.mp hacc
  -- Step 1: Every `p ∈ H({v})` maps left vertices to `A₁ ∪ {c₁}` and right vertices to `A₂ ∪ {c₂}`.
  have hL_img : ∀ (v : C) (p : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {v}),
      p ∈ H ⟨{v}, by simp; omega⟩ → IsLeftVert (L₁ := L₁) (L₂ := L₂) C v →
      (∃ a₁ : Γ₁, p ⟨v, Finset.mem_singleton_self v⟩ = .inl a₁) ∨
        p ⟨v, Finset.mem_singleton_self v⟩ = .c1 := by
    intro v p hp hvL
    rcases (isLeftVert_iff (L₁ := L₁) (L₂ := L₂) C v).mp hvL with
      ⟨r, R₁, t, ht, j, rfl⟩ | ⟨w, hw⟩
    · let Xt : {Z : Finset C // Z.card ≤ k} :=
        ⟨Finset.univ.image t, Finset.card_image_le.trans (by simpa using R₁.2.2.1.trans (by omega))⟩
      have hsub : ({t j} : Finset C) ⊆ Xt.1 := Finset.singleton_subset_iff.mpr
        (Finset.mem_image_of_mem t (Finset.mem_univ j))
      obtain ⟨q, _, hq_res⟩ := hkc.1 Xt ⟨{t j}, by simp; omega⟩ hsub p hp
      have hqv : q ⟨t j, hsub (Finset.mem_singleton_self (t j))⟩ =
          p ⟨t j, Finset.mem_singleton_self (t j)⟩ :=
        congrArg (fun f : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {t j} ↦
          f ⟨t j, Finset.mem_singleton_self (t j)⟩) hq_res
      rcases q.map_rel (.left R₁)
          (fun i ↦ ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩) ht with
        ⟨u, hu, _⟩ | hc | ⟨_, ⟨_, _, ha, _⟩, _⟩
      · left; exact ⟨u j, hqv.symm.trans (congrFun hu j)⟩
      · right; exact hqv.symm.trans (hc j)
      · exact False.elim ha
    · let Xvw : {Z : Finset C // Z.card ≤ k} :=
        ⟨{v, w}, (Finset.card_le_two).trans hk2⟩
      have hsub : ({v} : Finset C) ⊆ Xvw.1 := Finset.singleton_subset_iff.mpr (by simp [Xvw])
      obtain ⟨q, _, hq_res⟩ := hkc.1 Xvw ⟨{v}, by simp; omega⟩ hsub p hp
      have hqv : q ⟨v, hsub (Finset.mem_singleton_self v)⟩ = p ⟨v, Finset.mem_singleton_self v⟩ :=
        congrArg (fun f : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {v} ↦
          f ⟨v, Finset.mem_singleton_self v⟩) hq_res
      let pair : Fin 2 → Xvw.1 := ![⟨v, by simp [Xvw]⟩, ⟨w, by simp [Xvw]⟩]
      have hpair : (fun i ↦ (pair i).1) = ![v, w] := by funext i; fin_cases i <;> rfl
      rcases q.map_rel .sep pair (hpair.symm ▸ hw) with
        ⟨⟨a₁, ha₁⟩, _⟩ | ⟨hc | ⟨_, ha, _⟩, _⟩
      · left; exact ⟨a₁, hqv.symm.trans ha₁⟩
      · right; exact hqv.symm.trans hc
      · exact False.elim ha
  have hR_img : ∀ (v : C) (p : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {v}),
      p ∈ H ⟨{v}, by simp; omega⟩ → IsRightVert (L₁ := L₁) (L₂ := L₂) C v →
      (∃ a₂ : Γ₂, p ⟨v, Finset.mem_singleton_self v⟩ = .inr a₂) ∨
        p ⟨v, Finset.mem_singleton_self v⟩ = .c2 := by
    intro v p hp hvR
    rcases (isRightVert_iff (L₁ := L₁) (L₂ := L₂) C v).mp hvR with
      ⟨r, R₂, t, ht, j, rfl⟩ | ⟨w, hw⟩
    · let Xt : {Z : Finset C // Z.card ≤ k} :=
        ⟨Finset.univ.image t, Finset.card_image_le.trans (by simpa using R₂.2.2.1.trans (by omega))⟩
      have hsub : ({t j} : Finset C) ⊆ Xt.1 := Finset.singleton_subset_iff.mpr
        (Finset.mem_image_of_mem t (Finset.mem_univ j))
      obtain ⟨q, _, hq_res⟩ := hkc.1 Xt ⟨{t j}, by simp; omega⟩ hsub p hp
      have hqv : q ⟨t j, hsub (Finset.mem_singleton_self (t j))⟩ =
          p ⟨t j, Finset.mem_singleton_self (t j)⟩ :=
        congrArg (fun f : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {t j} ↦
          f ⟨t j, Finset.mem_singleton_self (t j)⟩) hq_res
      rcases q.map_rel (.right R₂)
          (fun i ↦ ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩) ht with
        ⟨u, hu, _⟩ | hc | ⟨_, ⟨_, _, ha, _⟩, _⟩
      · left; exact ⟨u j, hqv.symm.trans (congrFun hu j)⟩
      · right; exact hqv.symm.trans (hc j)
      · exact False.elim ha
    · let Xwv : {Z : Finset C // Z.card ≤ k} :=
        ⟨{w, v}, (Finset.card_le_two).trans hk2⟩
      have hsub : ({v} : Finset C) ⊆ Xwv.1 := Finset.singleton_subset_iff.mpr (by simp [Xwv])
      obtain ⟨q, _, hq_res⟩ := hkc.1 Xwv ⟨{v}, by simp; omega⟩ hsub p hp
      have hqv : q ⟨v, hsub (Finset.mem_singleton_self v)⟩ = p ⟨v, Finset.mem_singleton_self v⟩ :=
        congrArg (fun f : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {v} ↦
          f ⟨v, Finset.mem_singleton_self v⟩) hq_res
      let pair : Fin 2 → Xwv.1 := ![⟨w, by simp [Xwv]⟩, ⟨v, by simp [Xwv]⟩]
      have hpair : (fun i ↦ (pair i).1) = ![w, v] := by funext i; fin_cases i <;> rfl
      rcases q.map_rel .sep pair (hpair.symm ▸ hw) with
        ⟨_, hc | ⟨_, ha, _⟩⟩ | ⟨_, ⟨a₂, ha₂⟩⟩
      · right; exact hqv.symm.trans hc
      · exact False.elim ha
      · left; exact ⟨a₂, hqv.symm.trans ha₂⟩
  -- Step 2: Apply the `S`-component characterization `orTractable_inCSP_iff_components`.
  have hcomp :=
    orTractable_inCSP_iff_components (L₁ := L₁) (L₂ := L₂) (A₁ := Γ₁) (A₂ := Γ₂) (C := C)
  dsimp only at hcomp
  rw [hcomp]
  refine ⟨fun v ⟨hvL, hvR⟩ ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hne ⟨{v}, by simp; omega⟩
    rcases hL_img v p hp hvL with ⟨a₁, h1⟩ | h1 <;>
      rcases hR_img v p hp hvR with ⟨a₂, h2⟩ | h2 <;>
      cases h1.symm.trans h2
  · -- Side predicate `cohomGoodElem`: `inl a₁` or `c2`.
    -- Every `h ∈ H({u, w})` across an `orAdj` edge preserves `cohomGoodElem`.
    have hgood_adj : ∀ (u w : C) (hadj : orAdj (L₁ := L₁) (L₂ := L₂) C u w)
        (h : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {u, w}),
        h ∈ H ⟨{u, w}, Finset.card_le_two.trans hk2⟩ →
        (cohomGoodElem (h ⟨u, by simp⟩) ↔ cohomGoodElem (h ⟨w, by simp⟩)) := by
      intro u w hadj h hh
      rcases (orAdj_iff (L₁ := L₁) (L₂ := L₂) C u w).mp hadj with
        ⟨r, R₁, t, ht, ⟨i, hi⟩, ⟨j, hj⟩⟩ | ⟨r, R₂, t, ht, ⟨i, hi⟩, ⟨j, hj⟩⟩ | hS | hS
      · let Xt : {Z : Finset C // Z.card ≤ k} :=
          ⟨Finset.univ.image t,
            Finset.card_image_le.trans (by simpa using R₁.2.2.1.trans (by omega))⟩
        have hsub : ({u, w} : Finset C) ⊆ Xt.1 := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
          · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
        obtain ⟨q, _, hq_res⟩ := hkc.1 Xt ⟨{u, w}, Finset.card_le_two.trans hk2⟩ hsub h hh
        have hqu : q ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩ = h ⟨u, by simp⟩ := by
          have := congrArg (fun f : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {u, w} ↦
            f ⟨u, by simp⟩) hq_res
          exact (congrArg q (Subtype.ext hi)).trans this
        have hqw : q ⟨t j, Finset.mem_image_of_mem t (Finset.mem_univ j)⟩ = h ⟨w, by simp⟩ := by
          have := congrArg (fun f : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {u, w} ↦
            f ⟨w, by simp⟩) hq_res
          exact (congrArg q (Subtype.ext hj)).trans this
        rcases q.map_rel (.left R₁)
            (fun m ↦ ⟨t m, Finset.mem_image_of_mem t (Finset.mem_univ m)⟩) ht with
          ⟨a, ha, _⟩ | hc | ⟨_, ⟨_, _, hE, _⟩, _⟩
        · have hu1 : h ⟨u, by simp⟩ = .inl (a i) := hqu.symm.trans (congrFun ha i)
          have hw1 : h ⟨w, by simp⟩ = .inl (a j) := hqw.symm.trans (congrFun ha j)
          simp [cohomGoodElem, hu1, hw1]
        · have hu1 : h ⟨u, by simp⟩ = .c1 := hqu.symm.trans (hc i)
          have hw1 : h ⟨w, by simp⟩ = .c1 := hqw.symm.trans (hc j)
          simp [cohomGoodElem, hu1, hw1]
        · exact False.elim hE
      · let Xt : {Z : Finset C // Z.card ≤ k} :=
          ⟨Finset.univ.image t,
            Finset.card_image_le.trans (by simpa using R₂.2.2.1.trans (by omega))⟩
        have hsub : ({u, w} : Finset C) ⊆ Xt.1 := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
          · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
        obtain ⟨q, _, hq_res⟩ := hkc.1 Xt ⟨{u, w}, Finset.card_le_two.trans hk2⟩ hsub h hh
        have hqu : q ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩ = h ⟨u, by simp⟩ := by
          have := congrArg (fun f : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {u, w} ↦
            f ⟨u, by simp⟩) hq_res
          exact (congrArg q (Subtype.ext hi)).trans this
        have hqw : q ⟨t j, Finset.mem_image_of_mem t (Finset.mem_univ j)⟩ = h ⟨w, by simp⟩ := by
          have := congrArg (fun f : PartialHom L (B := C) (A := OrElem Γ₁ Γ₂) {u, w} ↦
            f ⟨w, by simp⟩) hq_res
          exact (congrArg q (Subtype.ext hj)).trans this
        rcases q.map_rel (.right R₂)
            (fun m ↦ ⟨t m, Finset.mem_image_of_mem t (Finset.mem_univ m)⟩) ht with
          ⟨a, ha, _⟩ | hc | ⟨_, ⟨_, _, hE, _⟩, _⟩
        · have hu1 : h ⟨u, by simp⟩ = .inr (a i) := hqu.symm.trans (congrFun ha i)
          have hw1 : h ⟨w, by simp⟩ = .inr (a j) := hqw.symm.trans (congrFun ha j)
          simp [cohomGoodElem, hu1, hw1]
        · have hu1 : h ⟨u, by simp⟩ = .c2 := hqu.symm.trans (hc i)
          have hw1 : h ⟨w, by simp⟩ = .c2 := hqw.symm.trans (hc j)
          simp [cohomGoodElem, hu1, hw1]
        · exact False.elim hE
      · let pair : Fin 2 → ({u, w} : Finset C) := ![⟨u, by simp⟩, ⟨w, by simp⟩]
        have hpair : (fun i ↦ (pair i).1) = ![u, w] := by funext i; fin_cases i <;> rfl
        rcases h.map_rel .sep pair (hpair.symm ▸ hS) with
          ⟨⟨a₁, ha₁⟩, hc | ⟨_, hE, _⟩⟩ | ⟨hc | ⟨_, hE, _⟩, ⟨a₂, ha₂⟩⟩
        · have hu1 : h ⟨u, by simp⟩ = .inl a₁ := ha₁
          have hw1 : h ⟨w, by simp⟩ = .c2 := hc
          simp [cohomGoodElem, hu1, hw1]
        · exact False.elim hE
        · have hu1 : h ⟨u, by simp⟩ = .c1 := hc
          have hw1 : h ⟨w, by simp⟩ = .inr a₂ := ha₂
          simp [cohomGoodElem, hu1, hw1]
        · exact False.elim hE
      · let pair : Fin 2 → ({u, w} : Finset C) := ![⟨w, by simp⟩, ⟨u, by simp⟩]
        have hpair : (fun i ↦ (pair i).1) = ![w, u] := by funext i; fin_cases i <;> rfl
        rcases h.map_rel .sep pair (hpair.symm ▸ hS) with
          ⟨⟨a₁, ha₁⟩, hc | ⟨_, hE, _⟩⟩ | ⟨hc | ⟨_, hE, _⟩, ⟨a₂, ha₂⟩⟩
        · have hw1 : h ⟨w, by simp⟩ = .inl a₁ := ha₁
          have hu1 : h ⟨u, by simp⟩ = .c2 := hc
          simp [cohomGoodElem, hu1, hw1]
        · exact False.elim hE
        · have hw1 : h ⟨w, by simp⟩ = .c1 := hc
          have hu1 : h ⟨u, by simp⟩ = .inr a₂ := ha₂
          simp [cohomGoodElem, hu1, hw1]
        · exact False.elim hE
    -- Pick any `g₀ ∈ H({v})` and its fixed integral solution `z`.
    obtain ⟨g₀, hg₀⟩ := hne ⟨{v}, by simp; omega⟩
    obtain ⟨z, hz, hz1, hz0⟩ := hH.2 ⟨{v}, by simp; omega⟩ g₀ hg₀
    obtain ⟨hz_supp, _, _⟩ := isZAffineSolution_iff.mp hz
    let goodMass (u : C) : ℤ :=
      ∑ p ∈ (partialHomFinset (L := L) (B := C) (A := OrElem Γ₁ Γ₂) {u}).filter
        (fun p ↦ cohomGoodElem (p ⟨u, Finset.mem_singleton_self u⟩)),
        z ⟨⟨{u}, by simp; omega⟩, p⟩
    have hmass_adj : ∀ u w : C, orAdj (L₁ := L₁) (L₂ := L₂) C u w → goodMass u = goodMass w := by
      intro u w hadj
      let X : {Z : Finset C // Z.card ≤ k} := ⟨{u, w}, Finset.card_le_two.trans hk2⟩
      have hsu : ({u} : Finset C) ⊆ X.1 := Finset.singleton_subset_iff.mpr (by simp [X])
      have hsw : ({w} : Finset C) ⊆ X.1 := Finset.singleton_subset_iff.mpr (by simp [X])
      have hside : ∀ (x : C) (hsx : ({x} : Finset C) ⊆ X.1),
          goodMass x =
            ∑ h ∈ (partialHomFinset (L := L) (B := C) (A := OrElem Γ₁ Γ₂) X.1).filter
              (fun h ↦ cohomGoodElem (h ⟨x, hsx (Finset.mem_singleton_self x)⟩)), z ⟨X, h⟩ := by
        intro x hsx
        dsimp only [goodMass]
        have hstep : ∀ p ∈ (partialHomFinset (L := L) (B := C) (A := OrElem Γ₁ Γ₂) {x}).filter
              (fun p ↦ cohomGoodElem (p ⟨x, Finset.mem_singleton_self x⟩)),
            z ⟨⟨{x}, by simp; omega⟩, p⟩ =
              ∑ h ∈ (partialHomFinset (L := L) (B := C) (A := OrElem Γ₁ Γ₂) X.1).filter
                (fun h ↦ h.restrict hsx = p), z ⟨X, h⟩ :=
          fun p _ ↦ (zAffine_marginal_all hH.1 hz X ⟨{x}, by simp; omega⟩ hsx p).symm
        rw [Finset.sum_congr rfl hstep, ← Finset.sum_biUnion]
        · congr 1; ext h
          simp only [Finset.mem_biUnion, Finset.mem_filter, mem_partialHomFinset, true_and]
          constructor
          · rintro ⟨p, hp, rfl⟩; exact hp
          · intro hh; exact ⟨h.restrict hsx, hh, rfl⟩
        · intro p₁ _ p₂ _ hne_p
          rw [Function.onFun, Finset.disjoint_left]
          intro h h1 h2
          simp only [Finset.mem_filter, mem_partialHomFinset, true_and] at h1 h2
          exact hne_p (h1.symm.trans h2)
      rw [hside u hsu, hside w hsw]
      rw [← Finset.sum_filter_add_sum_filter_not
        ((partialHomFinset (L := L) (B := C) (A := OrElem Γ₁ Γ₂) X.1).filter
          (fun h ↦ cohomGoodElem (h ⟨u, hsu (Finset.mem_singleton_self u)⟩)))
        (fun h ↦ h ∈ H X)]
      rw [← Finset.sum_filter_add_sum_filter_not
        ((partialHomFinset (L := L) (B := C) (A := OrElem Γ₁ Γ₂) X.1).filter
          (fun h ↦ cohomGoodElem (h ⟨w, hsw (Finset.mem_singleton_self w)⟩)))
        (fun h ↦ h ∈ H X)]
      have h0u : ∑ h ∈ ((partialHomFinset (L := L) (B := C) (A := OrElem Γ₁ Γ₂) X.1).filter
            (fun h ↦ cohomGoodElem (h ⟨u, hsu (Finset.mem_singleton_self u)⟩))).filter
            (fun h ↦ h ∉ H X), z ⟨X, h⟩ = 0 :=
        Finset.sum_eq_zero fun h hh ↦ hz_supp X h (Finset.mem_filter.mp hh).2
      have h0w : ∑ h ∈ ((partialHomFinset (L := L) (B := C) (A := OrElem Γ₁ Γ₂) X.1).filter
            (fun h ↦ cohomGoodElem (h ⟨w, hsw (Finset.mem_singleton_self w)⟩))).filter
            (fun h ↦ h ∉ H X), z ⟨X, h⟩ = 0 :=
        Finset.sum_eq_zero fun h hh ↦ hz_supp X h (Finset.mem_filter.mp hh).2
      rw [h0u, h0w, add_zero, add_zero]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext h
      simp only [Finset.mem_filter, mem_partialHomFinset, true_and]
      constructor
      · rintro ⟨hu, hhH⟩; exact ⟨(hgood_adj u w hadj h hhH).mp hu, hhH⟩
      · rintro ⟨hw, hhH⟩; exact ⟨(hgood_adj u w hadj h hhH).mpr hw, hhH⟩
    have hmass_conn : ∀ u : C, orConn (L₁ := L₁) (L₂ := L₂) C v u → goodMass v = goodMass u := by
      intro u hconn
      have hrt := (orConn_iff (L₁ := L₁) (L₂ := L₂) C v u).mp hconn
      clear hconn
      induction hrt with
      | refl => rfl
      | tail _ hadj ih => exact ih.trans (hmass_adj _ _ hadj)
    by_cases hgood0 : cohomGoodElem (g₀ ⟨v, Finset.mem_singleton_self v⟩)
    · left
      have hmass_v : goodMass v = 1 := by
        dsimp only [goodMass]
        rw [Finset.sum_eq_single g₀]
        · exact hz1
        · intro p _ hne_p; exact hz0 p hne_p
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨mem_partialHomFinset g₀, hgood0⟩) hnot
      exact cohom_left_branch_inCSP hk₁ hk2 v H hH.1 z hz hL_img fun u hconn ↦ by
        dsimp only
        exact (Finset.sum_congr (by ext p; simp) (fun _ _ ↦ rfl)).trans
          ((hmass_conn u hconn).symm.trans hmass_v)
    · right
      have hmass_v : goodMass v = 0 := by
        dsimp only [goodMass]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hpg : cohomGoodElem (p ⟨v, Finset.mem_singleton_self v⟩) := (Finset.mem_filter.mp hp).2
        exact hz0 p (fun hEq ↦ hgood0 (hEq ▸ hpg))
      exact cohom_right_branch_inCSP hk₂ hk2 v H hH.1 z hz hR_img fun u hconn ↦ by
        dsimp only
        exact (Finset.sum_congr (by ext p; simp) (fun _ _ ↦ rfl)).trans
          ((hmass_conn u hconn).symm.trans hmass_v)

/-- **Theorem 1.3 (first sentence, `thm:mainPowerOfCohomology`)**: Cohomological `k`-consistency
solves `CSP(OR_T[ℤ_2^[3], ℤ_3^[3]])` for every `k ≥ 4`. -/
theorem thm_mainPowerOfCohomology_part1 (k : ℕ) (hk : 4 ≤ k) :
    let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
      cosetTemplate (Multiplicative (ZMod 2)) 3
    let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
      cosetTemplate (Multiplicative (ZMod 3)) 3
    let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orTractableStruct
    CohomSolves Z2Z3OrLang Z2Z3OrElem (fun _ ↦ k) :=
  thm_cohomologySolvesCounterexample (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) 3 3 k
    (by omega) (by omega) (by omega)

end Papers.arxiv_2407_09097
