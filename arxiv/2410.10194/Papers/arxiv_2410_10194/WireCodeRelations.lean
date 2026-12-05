module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouédyn Baspin, Dominic Williamson, "Wire
   Codes", arXiv:2410.10194, https://arxiv.org/abs/2410.10194, DOI:
   https://doi.org/10.22331/q-2026-04-24-2083. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10194.WireCodeDefs

/-!
# Stabilizer Check Relations Bijection for Wire Codes (Section 3)

This module proves the exact $\mathbb{F}_2$-linear bijection between stabilizer check relations
of the input code `C` and gauge check relations of any associated wire code.

## Main definitions

* `Papers.arxiv_2410_10194.WireCodeSpec.inputCheckRelations`: $\mathbb{F}_2$-subspace of input
  stabilizer check relations.
* `Papers.arxiv_2410_10194.WireCodeSpec.wireCheckRelations`: $\mathbb{F}_2$-subspace of wire
  gauge check relations.

## Main results

* `Papers.arxiv_2410_10194.WireCodeSpec.checkRelationEquiv`: $\mathbb{F}_2$-linear isomorphism
  between input stabilizer check relations and wire gauge check relations.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.10194`), Section 3
(lines 1009–1013: Stabilizer check relations).
-/

public section

noncomputable section

open Finset Submodule InformationTheory.Coding
open scoped BigOperators

namespace Papers.arxiv_2410_10194

private lemma zmod2_add_eq_zero_iff_r (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b; decide

namespace WireCodeSpec

section Relations

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {C : PresentedStabilizerCode ι κ}

omit [DecidableEq κ] in
/-- The $\mathbb{F}_2$-linear subspace of stabilizer check relations of `C`:
`{r : κ → ZMod 2 | ∑ s, r s • (C.check s).symplecticVec = 0}`. -/
def inputCheckRelations (C : PresentedStabilizerCode ι κ) :
    Submodule (ZMod 2) (κ → ZMod 2) :=
  LinearMap.ker
    ({ toFun := fun r ↦ ∑ s : κ, r s • (C.check s).symplecticVec
       map_add' := fun r₁ r₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
       map_smul' := fun c r ↦ by simp [Finset.smul_sum, mul_smul, smul_eq_mul] } :
      (κ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2 × ZMod 2))

omit [DecidableEq κ] in
theorem mem_inputCheckRelations_iff {C : PresentedStabilizerCode ι κ} {r : κ → ZMod 2} :
    r ∈ inputCheckRelations C ↔ ∑ s : κ, r s • (C.check s).symplecticVec = 0 := Iff.rfl

/-- The $\mathbb{F}_2$-linear subspace of gauge check relations of the wire code:
`{c : WireCheck spec → ZMod 2 | ∑ g, c g • (wireCheckOp g).symplecticVec = 0}`. -/
def wireCheckRelations (spec : WireCodeSpec C) :
    Submodule (ZMod 2) (WireCheck spec → ZMod 2) :=
  LinearMap.ker
    ({ toFun := fun c ↦ ∑ g : WireCheck spec, c g • (spec.wireCheckOp g).symplecticVec
       map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
       map_smul' := fun a c ↦ by simp [Finset.smul_sum, mul_smul, smul_eq_mul] } :
      (WireCheck spec → ZMod 2) →ₗ[ZMod 2] (WireQubit spec → ZMod 2 × ZMod 2))

theorem mem_wireCheckRelations_iff {spec : WireCodeSpec C} {c : WireCheck spec → ZMod 2} :
    c ∈ spec.wireCheckRelations ↔
      ∑ g : WireCheck spec, c g • (spec.wireCheckOp g).symplecticVec = 0 := Iff.rfl

/-- Lift an input check vector `r : κ → ZMod 2` to its canonical wire-check image. -/
def liftCheckRelVec (spec : WireCodeSpec C) :
    (κ → ZMod 2) →ₗ[ZMod 2] (WireCheck spec → ZMod 2) where
  toFun r g := match g with
    | .singleCopy _ _ _ => 0
    | .singleAnc _ _ => 0
    | .ancCheck s _ => r s
    | .copyCheck q p j =>
        ∑ s : κ,
          if h : C.pauliAt q s = some p then
            if j.val ≤ (spec.attachIdx s q p h).val then r s else 0
          else 0
  map_add' r₁ r₂ := by
    funext g
    cases g with
    | singleCopy _ _ _ => simp
    | singleAnc _ _ => simp
    | ancCheck _ _ => rfl
    | copyCheck q p j =>
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> simp
  map_smul' a r := by
    funext g
    cases g with
    | singleCopy _ _ _ => simp
    | singleAnc _ _ => simp
    | ancCheck _ _ => rfl
    | copyCheck q p j =>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> simp

private lemma singleCopy_snd_zero (spec : WireCodeSpec C) (c : WireCheck spec → ZMod 2)
    (r : WireQubit spec) :
    (∑ q' : ι, ∑ p' : NonTrivPauli, ∑ i' : Fin (spec.copyLen q' p'),
      c (.singleCopy q' p' i') •
        ((spec.wireCheckOp (.singleCopy q' p' i')).symplecticVec r).2) = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
    rw [wireCheckOp_singleCopy, NonTrivPauli.symplecticVec_singleOp]; split_ifs <;> simp

private lemma singleAnc_snd_zero (spec : WireCodeSpec C) (c : WireCheck spec → ZMod 2)
    (r : WireQubit spec) :
    (∑ s : κ, ∑ e : Fin (spec.tree s).numAnc,
      c (.singleAnc s e) • ((spec.wireCheckOp (.singleAnc s e)).symplecticVec r).2) = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
    rw [wireCheckOp_singleAnc, NonTrivPauli.symplecticVec_singleOp]; split_ifs <;> simp

private lemma copyCheck_snd_at_copy_other_q (spec : WireCodeSpec C) (c : WireCheck spec → ZMod 2)
    {q q' : ι} (hqne : q' ≠ q) (p : NonTrivPauli) (i : Fin (spec.copyLen q p)) :
    (∑ p' : NonTrivPauli, ∑ j' : Fin (spec.copyLen q' p'),
      c (.copyCheck q' p' j') •
        ((spec.wireCheckOp (.copyCheck q' p' j')).symplecticVec (.copy q p i)).2) = 0 :=
  Finset.sum_eq_zero fun p' _ ↦ Finset.sum_eq_zero fun j' _ ↦ by
    rw [wireCheckOp_copyCheck]
    by_cases hj0 : j'.val = 0
    · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj0]
      have : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q' p' j' :=
        fun h ↦ hqne (WireQubit.copy.inj h).1.symm
      simp [this]
    · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj0]
      have h1 : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q' p' ⟨j'.val - 1, by omega⟩ :=
        fun h ↦ hqne (WireQubit.copy.inj h).1.symm
      have h2 : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q' p' j' :=
        fun h ↦ hqne (WireQubit.copy.inj h).1.symm
      simp [h1, h2]

private lemma copyCheck_snd_at_copy_other_p (spec : WireCodeSpec C) (c : WireCheck spec → ZMod 2)
    (q : ι) {p p' : NonTrivPauli} (hpne : p' ≠ p) (i : Fin (spec.copyLen q p)) :
    (∑ j' : Fin (spec.copyLen q p'),
      c (.copyCheck q p' j') •
        ((spec.wireCheckOp (.copyCheck q p' j')).symplecticVec (.copy q p i)).2) = 0 :=
  Finset.sum_eq_zero fun j' _ ↦ by
    rw [wireCheckOp_copyCheck]
    by_cases hj0 : j'.val = 0
    · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj0]
      have : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q p' j' :=
        fun h ↦ hpne (WireQubit.copy.inj h).2.1.symm
      simp [this]
    · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj0]
      have h1 : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q p' ⟨j'.val - 1, by omega⟩ :=
        fun h ↦ hpne (WireQubit.copy.inj h).2.1.symm
      have h2 : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q p' j' :=
        fun h ↦ hpne (WireQubit.copy.inj h).2.1.symm
      simp [h1, h2]

private lemma ancCheck_snd_at_copy (spec : WireCodeSpec C) (c : WireCheck spec → ZMod 2)
    (hanc_const : ∀ s v, c (.ancCheck s v) = c (.ancCheck s 0))
    (q : ι) (p : NonTrivPauli) (j : Fin (spec.copyLen q p)) :
    (∑ s : κ, ∑ v : Fin ((spec.tree s).numAnc + 1),
      c (.ancCheck s v) • ((spec.wireCheckOp (.ancCheck s v)).symplecticVec (.copy q p j)).2) =
    ∑ s : κ, if h : C.pauliAt q s = some p then
      if spec.attachIdx s q p h = j then c (.ancCheck s 0) else 0 else 0 := by
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hp : C.pauliAt q s = some p
  · simp only [hp, ↓reduceDIte]
    by_cases ha : spec.attachIdx s q p hp = j
    · simp only [ha, ↓reduceIte]
      let v₀ := spec.portNode s q (C.pauliAt_isSome_iff.mp (by rw [hp]; rfl))
      rw [Finset.sum_eq_single v₀]
      · rw [hanc_const s v₀, wireCheckOp_ancCheck, symplecticVec_ancCheckOp_copy]
        have hpa : spec.isPortAt s v₀ q p j := (spec.isPortAt_iff ..).mpr ⟨hp, ha, rfl⟩
        simp [hpa]
      · intro v _ hne
        rw [wireCheckOp_ancCheck, symplecticVec_ancCheckOp_copy]
        have hnot : ¬ spec.isPortAt s v q p j := fun h ↦ by
          obtain ⟨_, _, hv⟩ := (spec.isPortAt_iff ..).mp h; exact hne hv.symm
        simp [hnot]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [wireCheckOp_ancCheck, symplecticVec_ancCheckOp_copy]
      have hnot : ¬ spec.isPortAt s v q p j := fun h ↦ by
        obtain ⟨_, hi, _⟩ := (spec.isPortAt_iff ..).mp h; exact ha hi
      simp [hnot]
  · simp only [hp, ↓reduceDIte]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [wireCheckOp_ancCheck, symplecticVec_ancCheckOp_copy]
    have hnot : ¬ spec.isPortAt s v q p j := fun h ↦ by
      obtain ⟨hp', _⟩ := (spec.isPortAt_iff ..).mp h; exact hp hp'
    simp [hnot]

/-- Every wire-code gauge check relation `c` is uniquely determined by its root values
`s ↦ c (.ancCheck s 0)` via `liftCheckRelVec`. -/
private lemma wireCheckRelation_eq_lift (spec : WireCodeSpec C) (c : WireCheck spec → ZMod 2)
    (hc0 : ∑ g : WireCheck spec, c g • (spec.wireCheckOp g).symplecticVec = 0) :
    c = spec.liftCheckRelVec (fun s ↦ c (.ancCheck s 0)) := by
  have hanc_const : ∀ s v, c (.ancCheck s v) = c (.ancCheck s 0) := by
    intro s
    refine (spec.tree s).const_of_eq_parent (fun v ↦ c (.ancCheck s v)) fun e ↦ ?_
    have hpt := congrArg Prod.snd (congrFun hc0 (.anc s e))
    simp only [Finset.sum_apply, Pi.smul_apply, Prod.snd_sum, Prod.smul_snd, Prod.snd_zero,
      Pi.zero_apply] at hpt
    have hne : WireCheck.ancCheck s e.succ ≠
        WireCheck.ancCheck s ((spec.tree s).parent e.succ) := fun h ↦
      (spec.tree s).parent_succ_ne_succ e (eq_of_heq (WireCheck.ancCheck.inj h).2).symm
    rw [← Finset.sum_subset (Finset.subset_univ
        ({WireCheck.ancCheck s e.succ,
          WireCheck.ancCheck s ((spec.tree s).parent e.succ)} : Finset _))] at hpt
    · rw [Finset.sum_pair hne, wireCheckOp_ancCheck, wireCheckOp_ancCheck,
        symplecticVec_ancCheckOp_anc, symplecticVec_ancCheckOp_anc] at hpt
      simp only [↓reduceDIte, (spec.tree s).incident_succ e, (spec.tree s).incident_parent e,
        ↓reduceIte, smul_eq_mul, mul_one] at hpt
      exact (zmod2_add_eq_zero_iff_r _ _).mp hpt
    · intro g _ hg
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
      cases g with
      | singleCopy q' p' i' =>
        rw [wireCheckOp_singleCopy, NonTrivPauli.symplecticVec_singleOp]; split_ifs <;> simp
      | singleAnc s' e' =>
        rw [wireCheckOp_singleAnc, NonTrivPauli.symplecticVec_singleOp]; split_ifs <;> simp
      | copyCheck q' p' j' =>
        rw [wireCheckOp_copyCheck]
        by_cases hj : j'.val = 0
        · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj]; simp
        · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj]; simp
      | ancCheck s' v' =>
        rw [wireCheckOp_ancCheck, symplecticVec_ancCheckOp_anc]
        by_cases hs : s = s'
        · subst hs
          have h1 : v' ≠ e.succ := fun heq ↦ hg.1 (by rw [heq])
          have h2 : v' ≠ (spec.tree s).parent e.succ := fun heq ↦ hg.2 (by rw [heq])
          simp [CheckTree.not_incident_of_ne h1 h2]
        · simp [hs]
  have hcopy_eq : ∀ q p j, c (.copyCheck q p j) =
      ∑ s : κ,
        if h : C.pauliAt q s = some p then
          if j.val ≤ (spec.attachIdx s q p h).val then c (.ancCheck s 0) else 0
        else 0 := by
    intro q p
    suffices ∀ k : ℕ, ∀ j : Fin (spec.copyLen q p), spec.copyLen q p - 1 - j.val = k →
        c (.copyCheck q p j) =
          ∑ s : κ,
            if h : C.pauliAt q s = some p then
              if j.val ≤ (spec.attachIdx s q p h).val then c (.ancCheck s 0) else 0
            else 0 from fun j ↦ this (spec.copyLen q p - 1 - j.val) j rfl
    intro k
    induction k with
    | zero =>
      intro j hj
      have hpt := congrArg Prod.snd (congrFun hc0 (.copy q p j))
      simp only [Finset.sum_apply, Pi.smul_apply, Prod.snd_sum, Prod.smul_snd, Prod.snd_zero,
        Pi.zero_apply] at hpt
      rw [sum_wireCheck, singleCopy_snd_zero, singleAnc_snd_zero, zero_add, zero_add,
        ancCheck_snd_at_copy spec c hanc_const q p j] at hpt
      have hcc_eq : (∑ q' : ι, ∑ p' : NonTrivPauli, ∑ j' : Fin (spec.copyLen q' p'),
          c (.copyCheck q' p' j') •
            ((spec.wireCheckOp (.copyCheck q' p' j')).symplecticVec (.copy q p j)).2) =
          c (.copyCheck q p j) := by
        rw [Finset.sum_eq_single q]
        · rw [Finset.sum_eq_single p]
          · rw [Finset.sum_eq_single j]
            · rw [wireCheckOp_copyCheck]
              by_cases hj0 : j.val = 0
              · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj0]; simp
              · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj0]; simp
            · intro j' _ hne
              rw [wireCheckOp_copyCheck]
              by_cases hj0 : j'.val = 0
              · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj0]
                have : (WireQubit.copy q p j : WireQubit spec) ≠ .copy q p j' :=
                  fun h ↦ hne (eq_of_heq (WireQubit.copy.inj h).2.2).symm
                simp [this]
              · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj0]
                have h1 : (WireQubit.copy q p j : WireQubit spec) ≠
                    .copy q p ⟨j'.val - 1, by omega⟩ := by
                  intro h
                  have hv := congrArg Fin.val (eq_of_heq (WireQubit.copy.inj h).2.2)
                  simp only at hv; omega
                have h2 : (WireQubit.copy q p j : WireQubit spec) ≠ .copy q p j' :=
                  fun h ↦ hne (eq_of_heq (WireQubit.copy.inj h).2.2).symm
                simp [h1, h2]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro p' _ hne; exact copyCheck_snd_at_copy_other_p spec c q hne j
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro q' _ hne; exact copyCheck_snd_at_copy_other_q spec c hne p j
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hcc_eq, zmod2_add_eq_zero_iff_r] at hpt
      rw [hpt]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hp : C.pauliAt q s = some p
      · simp only [hp, ↓reduceDIte]
        have hiff : spec.attachIdx s q p hp = j ↔ j.val ≤ (spec.attachIdx s q p hp).val :=
          ⟨fun h ↦ by rw [h], fun h ↦ Fin.ext (by omega)⟩
        simp [hiff]
      · simp [hp]
    | succ k ih =>
      intro j hj
      have hlt : j.val + 1 < spec.copyLen q p := by omega
      let jNext : Fin (spec.copyLen q p) := ⟨j.val + 1, hlt⟩
      have hih := ih jNext (by dsimp [jNext]; omega)
      have hpt := congrArg Prod.snd (congrFun hc0 (.copy q p j))
      simp only [Finset.sum_apply, Pi.smul_apply, Prod.snd_sum, Prod.smul_snd, Prod.snd_zero,
        Pi.zero_apply] at hpt
      rw [sum_wireCheck, singleCopy_snd_zero, singleAnc_snd_zero, zero_add, zero_add,
        ancCheck_snd_at_copy spec c hanc_const q p j] at hpt
      have hcc_eq : (∑ q' : ι, ∑ p' : NonTrivPauli, ∑ j' : Fin (spec.copyLen q' p'),
          c (.copyCheck q' p' j') •
            ((spec.wireCheckOp (.copyCheck q' p' j')).symplecticVec (.copy q p j)).2) =
          c (.copyCheck q p j) + c (.copyCheck q p jNext) := by
        rw [Finset.sum_eq_single q]
        · rw [Finset.sum_eq_single p]
          · have hne_pair : j ≠ jNext := fun h ↦ by
              have := congrArg Fin.val h; dsimp [jNext] at this; omega
            rw [← Finset.sum_subset (Finset.subset_univ ({j, jNext} : Finset _))]
            · rw [Finset.sum_pair hne_pair, wireCheckOp_copyCheck, wireCheckOp_copyCheck]
              have hv1 : ((spec.copyCheckOp q p j).symplecticVec (.copy q p j)).2 = 1 := by
                by_cases hj0 : j.val = 0
                · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj0]; simp
                · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj0]; simp
              have hv2 : ((spec.copyCheckOp q p jNext).symplecticVec (.copy q p j)).2 = 1 := by
                have hpos : jNext.val ≠ 0 := by dsimp [jNext]; omega
                rw [symplecticVec_copyCheckOp_pos _ _ _ _ hpos]
                have hprev : (⟨jNext.val - 1, by omega⟩ : Fin (spec.copyLen q p)) = j :=
                  Fin.ext (by simp [jNext])
                rw [hprev]; simp
              rw [hv1, hv2]; simp
            · intro j' _ hj'
              rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hj'
              rw [wireCheckOp_copyCheck]
              by_cases hj0 : j'.val = 0
              · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj0]
                have : (WireQubit.copy q p j : WireQubit spec) ≠ .copy q p j' :=
                  fun h ↦ hj'.1 (eq_of_heq (WireQubit.copy.inj h).2.2).symm
                simp [this]
              · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj0]
                have h1 : (WireQubit.copy q p j : WireQubit spec) ≠
                    .copy q p ⟨j'.val - 1, by omega⟩ := by
                  intro h
                  have hv := congrArg Fin.val (eq_of_heq (WireQubit.copy.inj h).2.2)
                  simp only at hv
                  exact hj'.2 (Fin.ext (by dsimp [jNext]; omega))
                have h2 : (WireQubit.copy q p j : WireQubit spec) ≠ .copy q p j' :=
                  fun h ↦ hj'.1 (eq_of_heq (WireQubit.copy.inj h).2.2).symm
                simp [h1, h2]
          · intro p' _ hne; exact copyCheck_snd_at_copy_other_p spec c q hne j
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro q' _ hne; exact copyCheck_snd_at_copy_other_q spec c hne p j
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hcc_eq, add_assoc, zmod2_add_eq_zero_iff_r] at hpt
      rw [hpt, hih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hp : C.pauliAt q s = some p
      · simp only [hp, ↓reduceDIte]
        by_cases ha : spec.attachIdx s q p hp = j
        · have hle1 : ¬ (jNext.val ≤ j.val) := by dsimp [jNext]; omega
          simp [ha, hle1]
        · have hne_val : (spec.attachIdx s q p hp).val ≠ j.val := fun hv ↦ ha (Fin.ext hv)
          have hiff : jNext.val ≤ (spec.attachIdx s q p hp).val ↔
              j.val ≤ (spec.attachIdx s q p hp).val := by dsimp [jNext]; omega
          simp [ha, hiff]
      · simp [hp]
  have hsc_zero : ∀ q p i, c (.singleCopy q p i) = 0 := by
    intro q p i
    have hpt := congrArg Prod.fst (congrFun hc0 (.copy q p i))
    simp only [Finset.sum_apply, Pi.smul_apply, Prod.fst_sum, Prod.smul_fst, Prod.fst_zero,
      Pi.zero_apply] at hpt
    rw [Finset.sum_eq_single (WireCheck.singleCopy q p i)] at hpt
    · rw [wireCheckOp_singleCopy, NonTrivPauli.symplecticVec_singleOp] at hpt
      simpa using hpt
    · intro g _ hne
      cases g with
      | singleCopy q' p' i' =>
        rw [wireCheckOp_singleCopy, NonTrivPauli.symplecticVec_singleOp]
        have : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q' p' i' := fun h ↦ by
          have hq := (WireQubit.copy.inj h).1
          have hp := (WireQubit.copy.inj h).2.1
          subst hq; subst hp
          exact hne (congrArg _ (eq_of_heq (WireQubit.copy.inj h).2.2).symm)
        simp [this]
      | singleAnc s' e' =>
        rw [wireCheckOp_singleAnc, NonTrivPauli.symplecticVec_singleOp]; simp
      | copyCheck q' p' j' =>
        rw [wireCheckOp_copyCheck]
        by_cases hj : j'.val = 0
        · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj]
          simp only [reduceCtorEq, ↓reduceIte]; split_ifs <;> simp
        · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj]; split_ifs <;> simp
      | ancCheck s' v' =>
        rw [wireCheckOp_ancCheck, symplecticVec_ancCheckOp_copy]; simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsa_zero : ∀ s e, c (.singleAnc s e) = 0 := by
    intro s e
    have hpt := congrArg Prod.fst (congrFun hc0 (.anc s e))
    simp only [Finset.sum_apply, Pi.smul_apply, Prod.fst_sum, Prod.smul_fst, Prod.fst_zero,
      Pi.zero_apply] at hpt
    rw [Finset.sum_eq_single (WireCheck.singleAnc s e)] at hpt
    · rw [wireCheckOp_singleAnc, NonTrivPauli.symplecticVec_singleOp] at hpt
      simpa using hpt
    · intro g _ hne
      cases g with
      | singleCopy q' p' i' =>
        rw [wireCheckOp_singleCopy, NonTrivPauli.symplecticVec_singleOp]; simp
      | singleAnc s' e' =>
        rw [wireCheckOp_singleAnc, NonTrivPauli.symplecticVec_singleOp]
        have : (WireQubit.anc s e : WireQubit spec) ≠ .anc s' e' := fun h ↦ by
          have hs := (WireQubit.anc.inj h).1
          subst hs
          exact hne (congrArg _ (eq_of_heq (WireQubit.anc.inj h).2).symm)
        simp [this]
      | copyCheck q' p' j' =>
        rw [wireCheckOp_copyCheck]
        by_cases hj : j'.val = 0
        · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj]; simp
        · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj]; simp
      | ancCheck s' v' =>
        rw [wireCheckOp_ancCheck, symplecticVec_ancCheckOp_anc]; simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  funext g
  cases g with
  | singleCopy q p i => exact hsc_zero q p i
  | singleAnc s e => exact hsa_zero s e
  | ancCheck s v => exact hanc_const s v
  | copyCheck q p j => exact hcopy_eq q p j

/-- **Stabilizer check relations** (`main.tex`:1009–1013): $\mathbb{F}_2$-linear isomorphism between
stabilizer check relations of `C` and gauge check relations of the associated wire code. -/
def checkRelationEquiv (spec : WireCodeSpec C) :
    inputCheckRelations C ≃ₗ[ZMod 2] spec.wireCheckRelations where
  toFun r := ⟨spec.liftCheckRelVec r.1, by
    have hr0 : ∑ s : κ, r.1 s • (C.check s).symplecticVec = 0 :=
      mem_inputCheckRelations_iff.mp r.2
    rw [mem_wireCheckRelations_iff]
    rw [sum_wireCheck]
    simp only [liftCheckRelVec, LinearMap.coe_mk, AddHom.coe_mk, wireCheckOp_copyCheck,
      wireCheckOp_ancCheck, zero_smul, Finset.sum_const_zero, zero_add]
    funext w
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    have hcopy_swap :
        (∑ q : ι, ∑ p : NonTrivPauli, ∑ j : Fin (spec.copyLen q p),
          (∑ s : κ, if h : C.pauliAt q s = some p then
            if j.val ≤ (spec.attachIdx s q p h).val then r.1 s else 0 else 0) •
              (spec.copyCheckOp q p j).symplecticVec w) =
        ∑ s : κ, r.1 s •
          (∑ q : ι, ∑ p : NonTrivPauli,
            if h : C.pauliAt q s = some p then
              ∑ j : Fin (spec.copyLen q p),
                if j.val ≤ (spec.attachIdx s q p h).val then
                  (spec.copyCheckOp q p j).symplecticVec w
                else 0
            else 0) := by
      calc _
        _ = ∑ q : ι, ∑ p : NonTrivPauli, ∑ j : Fin (spec.copyLen q p), ∑ s : κ,
              (if h : C.pauliAt q s = some p then
                if j.val ≤ (spec.attachIdx s q p h).val then r.1 s else 0 else 0) •
                (spec.copyCheckOp q p j).symplecticVec w := by
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul ..
        _ = ∑ q : ι, ∑ p : NonTrivPauli, ∑ s : κ, ∑ j : Fin (spec.copyLen q p),
              (if h : C.pauliAt q s = some p then
                if j.val ≤ (spec.attachIdx s q p h).val then r.1 s else 0 else 0) •
                (spec.copyCheckOp q p j).symplecticVec w := by
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ q : ι, ∑ s : κ, ∑ p : NonTrivPauli, ∑ j : Fin (spec.copyLen q p),
              (if h : C.pauliAt q s = some p then
                if j.val ≤ (spec.attachIdx s q p h).val then r.1 s else 0 else 0) •
                (spec.copyCheckOp q p j).symplecticVec w := by
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ s : κ, ∑ q : ι, ∑ p : NonTrivPauli, ∑ j : Fin (spec.copyLen q p),
              (if h : C.pauliAt q s = some p then
                if j.val ≤ (spec.attachIdx s q p h).val then r.1 s else 0 else 0) •
                (spec.copyCheckOp q p j).symplecticVec w := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            split_ifs with h
            · rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              split_ifs <;> simp
            · simp
    rw [hcopy_swap, add_comm, ← Finset.sum_add_distrib]
    clear hcopy_swap
    cases w with
    | data q =>
      have hcomb : ∀ s : κ,
          (∑ v : Fin ((spec.tree s).numAnc + 1),
            r.1 s • (spec.ancCheckOp s v).symplecticVec (.data q)) +
          r.1 s • (∑ q' : ι, ∑ p : NonTrivPauli,
            if h : C.pauliAt q' s = some p then
              ∑ j : Fin (spec.copyLen q' p),
                if j.val ≤ (spec.attachIdx s q' p h).val then
                  (spec.copyCheckOp q' p j).symplecticVec (.data q) else 0
            else 0) = r.1 s • (C.check s).symplecticVec q := fun s ↦ by
        rw [← Finset.smul_sum, ← smul_add, spec.ancSum_add_copyPrefix_eq s (.data q)]
      simp_rw [hcomb]
      have := congrFun hr0 q
      simpa [Finset.sum_apply] using this
    | copy q p i =>
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [← Finset.smul_sum, ← smul_add, spec.ancSum_add_copyPrefix_eq s (.copy q p i), smul_zero]
    | anc s' e =>
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [← Finset.smul_sum, ← smul_add, spec.ancSum_add_copyPrefix_eq s (.anc s' e), smul_zero]⟩
  invFun c := ⟨fun s ↦ c.1 (.ancCheck s 0), by
    have hc0 : ∑ g : WireCheck spec, c.1 g • (spec.wireCheckOp g).symplecticVec = 0 :=
      mem_wireCheckRelations_iff.mp c.2
    have hc_eq := spec.wireCheckRelation_eq_lift c.1 hc0
    rw [mem_inputCheckRelations_iff]
    funext q
    have hpt := congrFun hc0 (.data q)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hpt ⊢
    rw [sum_wireCheck] at hpt
    have hsc0 : (∑ q' : ι, ∑ p : NonTrivPauli, ∑ i : Fin (spec.copyLen q' p),
        c.1 (.singleCopy q' p i) •
          (spec.wireCheckOp (.singleCopy q' p i)).symplecticVec (.data q)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [wireCheckOp_singleCopy, NonTrivPauli.symplecticVec_singleOp]; simp
    have hsa0 : (∑ s : κ, ∑ e : Fin (spec.tree s).numAnc,
        c.1 (.singleAnc s e) •
          (spec.wireCheckOp (.singleAnc s e)).symplecticVec (.data q)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [wireCheckOp_singleAnc, NonTrivPauli.symplecticVec_singleOp]; simp
    have hac0 : (∑ s : κ, ∑ v : Fin ((spec.tree s).numAnc + 1),
        c.1 (.ancCheck s v) •
          (spec.wireCheckOp (.ancCheck s v)).symplecticVec (.data q)) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun v _ ↦ by
        rw [wireCheckOp_ancCheck, symplecticVec_ancCheckOp_data, smul_zero]
    rw [hsc0, hsa0, hac0, zero_add, zero_add, add_zero] at hpt
    rw [Finset.sum_eq_single q] at hpt
    · have hcopy_data :
          (∑ p : NonTrivPauli, ∑ j : Fin (spec.copyLen q p),
            c.1 (.copyCheck q p j) •
              (spec.wireCheckOp (.copyCheck q p j)).symplecticVec (.data q)) =
          ∑ s : κ, c.1 (.ancCheck s 0) • (C.check s).symplecticVec q := by
        have hinner : ∀ p : NonTrivPauli,
            (∑ j : Fin (spec.copyLen q p),
              c.1 (.copyCheck q p j) • (spec.copyCheckOp q p j).symplecticVec (.data q)) =
            ∑ s : κ, if C.pauliAt q s = some p then c.1 (.ancCheck s 0) • p.toSymp else 0 := by
          intro p
          by_cases hlen : 0 < spec.copyLen q p
          · let j₀ : Fin (spec.copyLen q p) := ⟨0, hlen⟩
            rw [Finset.sum_eq_single j₀]
            · rw [symplecticVec_copyCheckOp_zero _ _ _ _ rfl]
              simp only [↓reduceIte, congrFun hc_eq (.copyCheck q p j₀), liftCheckRelVec,
                LinearMap.coe_mk, AddHom.coe_mk, j₀, Nat.zero_le, Finset.sum_smul]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              split_ifs <;> simp
            · intro j _ hjne
              have hjpos : j.val ≠ 0 := fun h0 ↦ hjne (Fin.ext h0)
              rw [symplecticVec_copyCheckOp_pos _ _ _ _ hjpos]; simp
            · intro h; exact (h (Finset.mem_univ _)).elim
          · have hlen0 : spec.copyLen q p = 0 := by omega
            have h1 : (∑ j : Fin (spec.copyLen q p),
                c.1 (.copyCheck q p j) • (spec.copyCheckOp q p j).symplecticVec (.data q)) = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by have := j.isLt; omega
            have h2 : (∑ s : κ, if C.pauliAt q s = some p then
                c.1 (.ancCheck s 0) • p.toSymp else 0) = 0 :=
              Finset.sum_eq_zero fun s _ ↦ by
                split_ifs with hp
                · exfalso; have := (spec.attachIdx s q p hp).isLt; omega
                · rfl
            rw [h1, h2]
        simp_rw [wireCheckOp_copyCheck, hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hnone : C.pauliAt q s = none
        · rw [C.pauliAt_eq_none_iff_symplecticVec_eq_zero.mp hnone, smul_zero]
          exact Finset.sum_eq_zero fun p _ ↦ by simp [hnone]
        · let hex := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hnone)
          let p₀ := hex.choose
          have hp₀ : C.pauliAt q s = some p₀ := hex.choose_spec
          rw [Finset.sum_eq_single p₀]
          · simp only [hp₀, ↓reduceIte]
            rw [C.pauliAt_eq_some_iff.mp hp₀]
          · intro p _ hne
            have : C.pauliAt q s ≠ some p := by rw [hp₀]; simp [hne.symm]
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
      exact hcopy_data.symm.trans hpt
    · intro q' _ hqne
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [wireCheckOp_copyCheck]
      by_cases hj : j.val = 0
      · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj]
        have : (WireQubit.data q : WireQubit spec) ≠ .data q' :=
          fun h ↦ hqne (WireQubit.data.inj h).symm
        simp [this]
      · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj]; simp
    · intro h; exact (h (Finset.mem_univ _)).elim⟩
  map_add' _ _ := Subtype.ext (map_add spec.liftCheckRelVec _ _)
  map_smul' a _ := Subtype.ext (map_smul spec.liftCheckRelVec a _)
  left_inv r := by ext s; rfl
  right_inv c := by
    have hc0 : ∑ g : WireCheck spec, c.1 g • (spec.wireCheckOp g).symplecticVec = 0 :=
      mem_wireCheckRelations_iff.mp c.2
    exact Subtype.ext (spec.wireCheckRelation_eq_lift c.1 hc0).symm

end Relations

end WireCodeSpec

end Papers.arxiv_2410_10194
