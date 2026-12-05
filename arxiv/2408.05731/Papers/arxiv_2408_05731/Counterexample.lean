module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kishan Dayaram, Amartya Goswami, Zurab
   Janelidze, "Isbell's subfactor projections in a noetherian form", arXiv:2408.05731,
   https://arxiv.org/abs/2408.05731. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2408_05731.Refinement

/-!
# Counterexample to Isbell's Claim on Coarsest Refinements (`DGJ`, Section 4)

This module formalizes the Section 4 counterexample in `Multiplicative (ZMod 6)` (under
`grpFormFunctor`) disproving the two extra coarsest-refinement claims `(E1)` and `(E2)` from
Dayaram, Goswami, and Janelidze, *Isbell's subfactor projections in a noetherian form*
(`arXiv:2408.05731`, Section 4, `SecC`):

1. **Subgroup lattice and strict subnormal series in `ℤ_6` (`DGJ.tex:365–369`)**:
   - `z6Grp := GrpCat.of (Multiplicative (ZMod 6))` with subgroups `z6OrderTwo` (`{0, 3}`) and
     `z6OrderThree` (`{0, 2, 4}`), satisfying `z6OrderTwo ⊓ z6OrderThree = ⊥` and
     `z6OrderTwo ⊔ z6OrderThree = ⊤`.
   - `z6SeriesX` (`⊤ > ⊥`, length `1`), `z6SeriesY` (`⊤ > {0, 2, 4} > ⊥`, length `2`), and the
     middle subfactor `z6SubfactorX := [{0, 3}, ⊤] ⊆ z6SeriesX.subfactor 0`.
2. **Disproof of `(E1)` (`DGJ.tex:360, 369–376`)**:
   - `z6_proj_onto` establishes `ProjectsOnto (z6SeriesY.subfactor 1) z6SubfactorX`, yet
     `¬ (z6SubfactorX ⊆ projInterval (z6SeriesY.subfactor 1) (z6SeriesX.subfactor 0))`, proving
     `disproof_isbell_E1`.
3. **Disproof of `(E2)` (`DGJ.tex:362, 377–380`)**:
   - Both canonical refinements `refinementLeft` and `refinementRight` of `z6SeriesX` and
     `z6SeriesY` equal `z6SeriesY` (`refinementLeft_z6_eq`, `refinementRight_z6_eq`).
   - The alternative refinement `z6SeriesX'` (`⊤ > {0, 3} > ⊥`) refines `z6SeriesX` and is
     projectively isomorphic to `z6SeriesY`, yet neither `z6SeriesX'` nor `z6SeriesY` refines the
     other (`disproof_isbell_E2`).
4. **Monotonicity vs. missing bridge (`DGJ.tex:382–384`)**:
   - `projInterval_mono_left` proves `Y' ⊆ Y → projInterval Y' X ⊆ projInterval Y X` holds
     universally, while `disproof_isbell_E1_bridge_fails` verifies
     `projInterval (z6SeriesY.subfactor 1) (z6SeriesX.subfactor 0) ≠ z6SubfactorX`.
-/

public section

namespace Papers.arxiv_2408_05731

open CategoryTheory CategoryTheory.Functor CategoryTheory.NoetherianForm
open scoped CategoryTheory.NoetherianForm

universe v₁ u₁ v₂ u₂

/-! ### 1. Cyclic Group `ℤ_6`, Subgroups, and Subnormal Series -/

section Z6Setup

/-- The cyclic group `ℤ/6ℤ` written multiplicatively as an object of `GrpCat.{0}`. -/
abbrev z6Grp : GrpCat.{0} := GrpCat.of (Multiplicative (ZMod 6))

/-- The order-`2` subgroup `{0, 3}` of `Multiplicative (ZMod 6)`. -/
@[expose]
def z6OrderTwo : Subgroup (Multiplicative (ZMod 6)) :=
  Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6))

/-- The order-`3` subgroup `{0, 2, 4}` of `Multiplicative (ZMod 6)`. -/
@[expose]
def z6OrderThree : Subgroup (Multiplicative (ZMod 6)) :=
  Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6))

/-- Exact element characterization of `z6OrderTwo` (`{0, 3}`). -/
theorem mem_z6OrderTwo_iff (x : Multiplicative (ZMod 6)) :
    x ∈ z6OrderTwo ↔ x = Multiplicative.ofAdd 0 ∨ x = Multiplicative.ofAdd 3 := by
  let S : Subgroup (Multiplicative (ZMod 6)) :=
    { carrier := {y | y = Multiplicative.ofAdd 0 ∨ y = Multiplicative.ofAdd 3}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (by rw [← ofAdd_add]; decide)
      inv_mem' := by
        rintro a (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (by rw [← ofAdd_neg]; decide) }
  constructor
  · intro hx; exact (Subgroup.zpowers_le.mpr (Or.inr rfl) : z6OrderTwo ≤ S) hx
  · rintro (rfl | rfl)
    · exact z6OrderTwo.one_mem
    · exact Subgroup.mem_zpowers _

/-- Exact element characterization of `z6OrderThree` (`{0, 2, 4}`). -/
theorem mem_z6OrderThree_iff (x : Multiplicative (ZMod 6)) :
    x ∈ z6OrderThree ↔
      x = Multiplicative.ofAdd 0 ∨ x = Multiplicative.ofAdd 2 ∨ x = Multiplicative.ofAdd 4 := by
  let S : Subgroup (Multiplicative (ZMod 6)) :=
    { carrier := {y | y = Multiplicative.ofAdd 0 ∨ y = Multiplicative.ofAdd 2 ∨
        y = Multiplicative.ofAdd 4}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;>
          simp only [Set.mem_ofPred_eq, ← ofAdd_add]
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by decide))
        · exact Or.inl (by decide)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (by decide)
        · exact Or.inr (Or.inl (by decide))
      inv_mem' := by
        rintro a (rfl | rfl | rfl) <;> simp only [Set.mem_ofPred_eq, ← ofAdd_neg]
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (by decide))
        · exact Or.inr (Or.inl (by decide)) }
  constructor
  · intro hx; exact (Subgroup.zpowers_le.mpr (Or.inr (Or.inl rfl)) : z6OrderThree ≤ S) hx
  · rintro (rfl | rfl | rfl)
    · exact z6OrderThree.one_mem
    · exact Subgroup.mem_zpowers _
    · have h4 : Multiplicative.ofAdd (4 : ZMod 6) =
          Multiplicative.ofAdd (2 : ZMod 6) * Multiplicative.ofAdd (2 : ZMod 6) := by
        rw [← ofAdd_add]; decide
      rw [h4]; exact z6OrderThree.mul_mem (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)

/-- `z6OrderTwo` and `z6OrderThree` intersect trivially. -/
theorem z6OrderTwo_inf_z6OrderThree : z6OrderTwo ⊓ z6OrderThree = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  have h2 := (mem_z6OrderTwo_iff x).1 hx.1
  have h3 := (mem_z6OrderThree_iff x).1 hx.2
  rcases h2 with rfl | rfl <;> rcases h3 with h3 | h3 | h3
  · rfl
  · rfl
  · rfl
  · exact h3
  · exact absurd (congrArg Multiplicative.toAdd h3) (by decide)
  · exact absurd (congrArg Multiplicative.toAdd h3) (by decide)

/-- `z6OrderTwo` and `z6OrderThree` generate the whole group `Multiplicative (ZMod 6)`. -/
theorem z6OrderTwo_sup_z6OrderThree : z6OrderTwo ⊔ z6OrderThree = ⊤ := by
  rw [eq_top_iff]; intro x _
  have h1 : Multiplicative.ofAdd (1 : ZMod 6) ∈ z6OrderTwo ⊔ z6OrderThree := by
    have hmul : Multiplicative.ofAdd (3 : ZMod 6) * Multiplicative.ofAdd (4 : ZMod 6) =
        Multiplicative.ofAdd (1 : ZMod 6) := by rw [← ofAdd_add]; decide
    rw [← hmul]
    exact Subgroup.mul_mem _
      (Subgroup.mem_sup_left ((mem_z6OrderTwo_iff _).2 (Or.inr rfl)))
      (Subgroup.mem_sup_right ((mem_z6OrderThree_iff _).2 (Or.inr (Or.inr rfl))))
  have hpow : (Multiplicative.ofAdd (1 : ZMod 6)) ^ x.toAdd.val = x := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
  rw [← hpow]; exact Subgroup.pow_mem _ h1 _

private lemma z6OrderTwo_ne_bot : z6OrderTwo ≠ ⊥ := fun h ↦ by
  have hmem : Multiplicative.ofAdd (3 : ZMod 6) ∈ (⊥ : Subgroup (Multiplicative (ZMod 6))) :=
    h ▸ (mem_z6OrderTwo_iff _).2 (Or.inr rfl)
  rw [Subgroup.mem_bot] at hmem
  exact absurd (congrArg Multiplicative.toAdd hmem) (by decide)

private lemma z6OrderTwo_ne_top : z6OrderTwo ≠ ⊤ := fun h ↦ by
  have hmem := (mem_z6OrderTwo_iff (Multiplicative.ofAdd 1)).1 (h ▸ Subgroup.mem_top _)
  rcases hmem with h0 | h0 <;> exact absurd (congrArg Multiplicative.toAdd h0) (by decide)

private lemma z6OrderThree_ne_bot : z6OrderThree ≠ ⊥ := fun h ↦ by
  have hmem : Multiplicative.ofAdd (2 : ZMod 6) ∈ (⊥ : Subgroup (Multiplicative (ZMod 6))) :=
    h ▸ (mem_z6OrderThree_iff _).2 (Or.inr (Or.inl rfl))
  rw [Subgroup.mem_bot] at hmem
  exact absurd (congrArg Multiplicative.toAdd hmem) (by decide)

private lemma z6OrderThree_ne_top : z6OrderThree ≠ ⊤ := fun h ↦ by
  have hmem := (mem_z6OrderThree_iff (Multiplicative.ofAdd 1)).1 (h ▸ Subgroup.mem_top _)
  rcases hmem with h0 | h0 | h0 <;> exact absurd (congrArg Multiplicative.toAdd h0) (by decide)

private lemma z6OrderTwo_ne_z6OrderThree : z6OrderTwo ≠ z6OrderThree := fun h ↦ by
  have hmem := (mem_z6OrderThree_iff (Multiplicative.ofAdd 3)).1
    (h ▸ (mem_z6OrderTwo_iff _).2 (Or.inr rfl))
  rcases hmem with h0 | h0 | h0 <;> exact absurd (congrArg Multiplicative.toAdd h0) (by decide)

/-- Fiber object corresponding to `z6OrderTwo = {0, 3}` in `grpFormFunctor`. -/
@[expose]
noncomputable def z6OrderTwoFiber : Fiber grpFormFunctor.{0} z6Grp :=
  (fiberOrderIso z6Grp).symm z6OrderTwo

/-- Fiber object corresponding to `z6OrderThree = {0, 2, 4}` in `grpFormFunctor`. -/
@[expose]
noncomputable def z6OrderThreeFiber : Fiber grpFormFunctor.{0} z6Grp :=
  (fiberOrderIso z6Grp).symm z6OrderThree

@[simp] private lemma fiberOrderIso_z6OrderTwoFiber :
    fiberOrderIso z6Grp z6OrderTwoFiber = z6OrderTwo :=
  (fiberOrderIso z6Grp).apply_symm_apply z6OrderTwo

@[simp] private lemma fiberOrderIso_z6OrderThreeFiber :
    fiberOrderIso z6Grp z6OrderThreeFiber = z6OrderThree :=
  (fiberOrderIso z6Grp).apply_symm_apply z6OrderThree

private lemma z6OrderTwoFiber_inf_z6OrderThreeFiber :
    z6OrderTwoFiber ⊓ z6OrderThreeFiber = ⊥ :=
  (fiberOrderIso z6Grp).injective (by
    rw [fiberOrderIso_inf, fiberOrderIso_z6OrderTwoFiber, fiberOrderIso_z6OrderThreeFiber,
      fiberOrderIso_bot]
    exact z6OrderTwo_inf_z6OrderThree)

private lemma z6OrderTwoFiber_sup_z6OrderThreeFiber :
    z6OrderTwoFiber ⊔ z6OrderThreeFiber = ⊤ :=
  (fiberOrderIso z6Grp).injective (by
    rw [fiberOrderIso_sup, fiberOrderIso_z6OrderTwoFiber, fiberOrderIso_z6OrderThreeFiber,
      fiberOrderIso_top]
    exact z6OrderTwo_sup_z6OrderThree)

private lemma z6OrderTwoFiber_ne_bot : z6OrderTwoFiber ≠ ⊥ := fun h ↦
  z6OrderTwo_ne_bot ((fiberOrderIso_z6OrderTwoFiber).symm.trans
    ((congrArg (fiberOrderIso z6Grp) h).trans (fiberOrderIso_bot z6Grp)))

private lemma z6OrderTwoFiber_ne_top : z6OrderTwoFiber ≠ ⊤ := fun h ↦
  z6OrderTwo_ne_top ((fiberOrderIso_z6OrderTwoFiber).symm.trans
    ((congrArg (fiberOrderIso z6Grp) h).trans (fiberOrderIso_top z6Grp)))

private lemma z6OrderThreeFiber_ne_bot : z6OrderThreeFiber ≠ ⊥ := fun h ↦
  z6OrderThree_ne_bot ((fiberOrderIso_z6OrderThreeFiber).symm.trans
    ((congrArg (fiberOrderIso z6Grp) h).trans (fiberOrderIso_bot z6Grp)))

private lemma z6OrderThreeFiber_ne_top : z6OrderThreeFiber ≠ ⊤ := fun h ↦
  z6OrderThree_ne_top ((fiberOrderIso_z6OrderThreeFiber).symm.trans
    ((congrArg (fiberOrderIso z6Grp) h).trans (fiberOrderIso_top z6Grp)))

private lemma z6OrderTwoFiber_ne_z6OrderThreeFiber :
    z6OrderTwoFiber ≠ z6OrderThreeFiber := fun h ↦
  z6OrderTwo_ne_z6OrderThree ((fiberOrderIso_z6OrderTwoFiber).symm.trans
    ((congrArg (fiberOrderIso z6Grp) h).trans fiberOrderIso_z6OrderThreeFiber))

private lemma isRelNormal_z6Grp {X Y : Fiber grpFormFunctor.{0} z6Grp} (h : X ≤ Y) :
    grpFormFunctor.{0}.IsRelNormal X Y :=
  (isRelNormal_grpFormFunctor_iff X Y).2 ⟨(fiberOrderIso z6Grp).map_rel_iff.2 h, inferInstance⟩

/-- The trivial strict subnormal series `X₀ = ⊤ > X₁ = ⊥` of `z6Grp` (`DGJ.tex:368`). -/
@[expose]
noncomputable def z6SeriesX : StrictSubnormalSeries grpFormFunctor.{0} z6Grp where
  len := 1
  term := ![⊤, ⊥]
  head_eq_top := rfl
  last_eq_bot := rfl
  step_lt i := by
    fin_cases i; dsimp
    exact bot_lt_iff_ne_bot.2 fun hbot ↦
      z6OrderTwoFiber_ne_bot (le_bot_iff.1 (le_top.trans hbot.le))
  step_relNormal i := by fin_cases i; exact isRelNormal_z6Grp bot_le

/-- The length of `z6SeriesX` is `1`. -/
@[simp] lemma z6SeriesX_len : z6SeriesX.len = 1 := rfl

/-- The length-`2` strict subnormal series `Y₀ = ⊤ > Y₁ = {0, 2, 4} > Y₂ = ⊥` of `z6Grp`
(`DGJ.tex:368`). -/
@[expose]
noncomputable def z6SeriesY : StrictSubnormalSeries grpFormFunctor.{0} z6Grp where
  len := 2
  term := ![⊤, z6OrderThreeFiber, ⊥]
  head_eq_top := rfl
  last_eq_bot := rfl
  step_lt i := by
    fin_cases i <;> dsimp
    · exact lt_top_iff_ne_top.2 z6OrderThreeFiber_ne_top
    · exact bot_lt_iff_ne_bot.2 z6OrderThreeFiber_ne_bot
  step_relNormal i := by fin_cases i <;> dsimp <;> exact isRelNormal_z6Grp (by simp)

/-- The length of `z6SeriesY` is `2`. -/
@[simp] lemma z6SeriesY_len : z6SeriesY.len = 2 := rfl

/-- The intermediate subfactor `[X⁻, X⁺] = [{0, 3}, ⊤]` inside `z6SeriesX.subfactor 0`
(`DGJ.tex:369`). -/
@[expose]
noncomputable def z6SubfactorX : FiberInterval grpFormFunctor.{0} z6Grp where
  lower := z6OrderTwoFiber
  upper := ⊤
  le := le_top

/-- `z6SubfactorX = [{0, 3}, ⊤]` is a subfactor of `z6Grp`. -/
lemma z6SubfactorX_isSubfactor : z6SubfactorX.IsSubfactor := isRelNormal_z6Grp le_top

/-- `z6SubfactorX = [{0, 3}, ⊤]` is contained in `z6SeriesX.subfactor 0 = [⊥, ⊤]`. -/
lemma z6SubfactorX_subset : z6SubfactorX ⊆ z6SeriesX.subfactor ⟨0, Nat.zero_lt_one⟩ :=
  ⟨bot_le, le_top⟩

private lemma z6SeriesX_subfactor0_lower :
    (z6SeriesX.subfactor ⟨0, Nat.zero_lt_one⟩).lower = ⊥ := rfl

private lemma z6SeriesX_subfactor0_upper :
    (z6SeriesX.subfactor ⟨0, Nat.zero_lt_one⟩).upper = ⊤ := rfl

private lemma z6SeriesY_subfactor0_lower :
    (z6SeriesY.subfactor ⟨0, Nat.zero_lt_two⟩).lower = z6OrderThreeFiber := rfl

private lemma z6SeriesY_subfactor0_upper :
    (z6SeriesY.subfactor ⟨0, Nat.zero_lt_two⟩).upper = ⊤ := rfl

private lemma z6SeriesY_subfactor1_lower :
    (z6SeriesY.subfactor ⟨1, Nat.one_lt_two⟩).lower = ⊥ := rfl

private lemma z6SeriesY_subfactor1_upper :
    (z6SeriesY.subfactor ⟨1, Nat.one_lt_two⟩).upper = z6OrderThreeFiber := rfl

end Z6Setup

/-! ### 2. Disproof of Isbell's Claim `(E1)` (`DGJ.tex:360, 369–376`) -/

section DisproofE1

private lemma projInterval_z6_subfactor1_eq :
    projInterval (z6SeriesY.subfactor ⟨1, Nat.one_lt_two⟩)
      (z6SeriesX.subfactor ⟨0, Nat.zero_lt_one⟩) =
      z6SeriesY.subfactor ⟨1, Nat.one_lt_two⟩ := by
  refine FiberInterval.ext ?_ ?_
  · simp only [projInterval_lower, projSubgroup_def, z6SeriesX_subfactor0_lower,
      z6SeriesX_subfactor0_upper, z6SeriesY_subfactor1_lower, inf_top_eq, sup_bot_eq]
  · simp only [projInterval_upper, projSubgroup_def, z6SeriesX_subfactor0_lower,
      z6SeriesX_subfactor0_upper, z6SeriesY_subfactor1_upper, inf_top_eq, sup_bot_eq]

/-- In `z6Grp`, `z6SeriesY.subfactor 1` projects onto `z6SubfactorX` (`DGJ.tex:370–374`). -/
theorem z6_proj_onto :
    ProjectsOnto (z6SeriesY.subfactor ⟨1, Nat.one_lt_two⟩) z6SubfactorX := by
  rw [projectsOnto_iff]; constructor
  · simp only [projSubgroup_def, z6SeriesY_subfactor1_lower, z6SubfactorX, bot_inf_eq, bot_sup_eq]
  · rw [projSubgroup_def, z6SeriesY_subfactor1_upper]
    dsimp [z6SubfactorX]
    rw [inf_top_eq, sup_comm]
    exact z6OrderTwoFiber_sup_z6OrderThreeFiber

/-- Witness to the failure of `(E1)` in `z6Grp`: `[Y₂, Y₁]` projects onto
`[{0, 3}, ⊤] ⊆ [X₁, X₀]`, yet `[{0, 3}, ⊤]` is not contained in `[Y₂, Y₁][X₁, X₀] = [Y₂, Y₁]`. -/
theorem z6_disproof_E1_witness :
    z6SubfactorX.IsSubfactor ∧ z6SubfactorX ⊆ z6SeriesX.subfactor ⟨0, Nat.zero_lt_one⟩ ∧
      (z6SeriesY.subfactor ⟨1, Nat.one_lt_two⟩).IsSubfactor ∧
      z6SeriesY.subfactor ⟨1, Nat.one_lt_two⟩ ⊆ z6SeriesY.subfactor ⟨1, Nat.one_lt_two⟩ ∧
      ProjectsOnto (z6SeriesY.subfactor ⟨1, Nat.one_lt_two⟩) z6SubfactorX ∧
      ¬ (z6SubfactorX ⊆
        projInterval (z6SeriesY.subfactor ⟨1, Nat.one_lt_two⟩)
          (z6SeriesX.subfactor ⟨0, Nat.zero_lt_one⟩)) := by
  refine ⟨z6SubfactorX_isSubfactor, z6SubfactorX_subset,
    z6SeriesY.subfactor_isSubfactor ⟨1, Nat.one_lt_two⟩, FiberInterval.subset_refl _,
    z6_proj_onto, fun hsub ↦ ?_⟩
  rw [projInterval_z6_subfactor1_eq, FiberInterval.subset_iff, z6SeriesY_subfactor1_upper] at hsub
  exact z6OrderThreeFiber_ne_top (top_le_iff.1 hsub.2)

/-- **Disproof of Isbell's Claim `(E1)`**: the universal claim `(E1)` fails for `z6Grp`,
`z6SeriesX`, and `z6SeriesY` (and hence in general even for abelian groups). -/
theorem disproof_isbell_E1 :
    ¬ (∀ (i : Fin z6SeriesX.len) (j : Fin z6SeriesY.len)
        (X Y : FiberInterval grpFormFunctor.{0} z6Grp),
        X.IsSubfactor → X ⊆ z6SeriesX.subfactor i →
        Y.IsSubfactor → Y ⊆ z6SeriesY.subfactor j →
        ProjectsOnto Y X →
        X ⊆ projInterval (z6SeriesY.subfactor j) (z6SeriesX.subfactor i)) := by
  intro h
  have hwit := z6_disproof_E1_witness
  exact hwit.2.2.2.2.2 (h ⟨0, Nat.zero_lt_one⟩ ⟨1, Nat.one_lt_two⟩ z6SubfactorX
    (z6SeriesY.subfactor ⟨1, Nat.one_lt_two⟩)
    hwit.1 hwit.2.1 hwit.2.2.1 hwit.2.2.2.1 hwit.2.2.2.2.1)

/-- **Global disproof of `(E1)`**: claim `(E1)` fails for `grpFormFunctor` over `GrpCat.{0}`
(even for finite abelian groups). -/
theorem disproof_isbell_E1_general :
    ¬ (∀ (G : GrpCat.{0}) (S₁ S₂ : StrictSubnormalSeries grpFormFunctor.{0} G)
        (i : Fin S₁.len) (j : Fin S₂.len) (X Y : FiberInterval grpFormFunctor.{0} G),
        X.IsSubfactor → X ⊆ S₁.subfactor i → Y.IsSubfactor → Y ⊆ S₂.subfactor j →
        ProjectsOnto Y X → X ⊆ projInterval (S₂.subfactor j) (S₁.subfactor i)) :=
  fun h ↦ disproof_isbell_E1 (h z6Grp z6SeriesX z6SeriesY)

end DisproofE1

/-! ### 3. Disproof of Isbell's Claim `(E2)` (`DGJ.tex:362, 377–380`) -/

section DisproofE2

private lemma fiber_bot_ne_top : (⊥ : Fiber grpFormFunctor.{0} z6Grp) ≠ ⊤ := fun h ↦
  z6OrderTwoFiber_ne_bot (le_bot_iff.1 (le_top.trans h.symm.le))

private lemma series_eq_z6SeriesY {S : StrictSubnormalSeries grpFormFunctor.{0} z6Grp}
    (hlen : S.len = 2) (hmem : ∃ t : Fin (S.len + 1), S.term t = z6OrderThreeFiber) :
    S = z6SeriesY := by
  obtain ⟨t, ht⟩ := hmem
  have ht0 : t.val ≠ 0 := fun h0 ↦ z6OrderThreeFiber_ne_top
    (ht.symm.trans (by rw [show t = 0 from Fin.ext h0, S.head_eq_top]))
  have ht2 : t.val ≠ 2 := fun h2 ↦ z6OrderThreeFiber_ne_bot
    (ht.symm.trans (by
      rw [show t = Fin.last S.len from Fin.ext (by simp [Fin.val_last]; omega), S.last_eq_bot]))
  have ht1 : t.val = 1 := by omega
  have hlenY : S.len = z6SeriesY.len := hlen
  refine StrictSubnormalSeries.ext_of_len hlenY fun i ↦ ?_
  have hi : i.val < 3 := by omega
  rcases Nat.lt_trichotomy i.val 1 with hi0 | hi1 | hi2
  · have h0 : i = 0 := by rw [Fin.ext_iff, Fin.val_zero]; omega
    subst h0; exact S.head_eq_top
  · have hit : i = t := Fin.ext (by omega)
    have hc : i.cast (congrArg (· + 1) hlenY) = 1 := by
      rw [Fin.ext_iff, Fin.val_cast]; change i.val = (1 : Fin 3).val; omega
    rw [hc, hit, ht]; rfl
  · have hil : i = Fin.last S.len := by rw [Fin.ext_iff, Fin.val_last]; omega
    have hc : i.cast (congrArg (· + 1) hlenY) = 2 := by
      rw [Fin.ext_iff, Fin.val_cast]; change i.val = (2 : Fin 3).val; omega
    rw [hc, hil, S.last_eq_bot]; rfl

private lemma z6_hconL (i : Fin z6SeriesX.len) (j : Fin (z6SeriesY.len + 1))
    (_ : projSubgroup (z6SeriesY.term j) (z6SeriesX.subfactor i) ≠ ⊥) :
    grpFormFunctor.{0}.IsConormal (projSubgroup (z6SeriesY.term j) (z6SeriesX.subfactor i)) :=
  isConormal_grpFormFunctor _

private lemma z6_hconR (j : Fin z6SeriesY.len) (i : Fin (z6SeriesX.len + 1))
    (_ : projSubgroup (z6SeriesX.term i) (z6SeriesY.subfactor j) ≠ ⊥) :
    grpFormFunctor.{0}.IsConormal (projSubgroup (z6SeriesX.term i) (z6SeriesY.subfactor j)) :=
  isConormal_grpFormFunctor _

private lemma z6SeriesY_term0 : z6SeriesY.term 0 = ⊤ := rfl
private lemma z6SeriesY_term1 : z6SeriesY.term 1 = z6OrderThreeFiber := rfl
private lemma z6SeriesY_term2 : z6SeriesY.term 2 = ⊥ := rfl

/-- In `z6Grp`, `refinementLeft` of `z6SeriesX` and `z6SeriesY` equals `z6SeriesY`. -/
theorem refinementLeft_z6_eq :
    refinementLeft z6SeriesX z6SeriesY (fun _ _ _ ↦ isConormal_grpFormFunctor _) =
      z6SeriesY := by
  change refinementLeft z6SeriesX z6SeriesY z6_hconL = z6SeriesY
  have hmem : ∃ t, (refinementLeft z6SeriesX z6SeriesY z6_hconL).term t = z6OrderThreeFiber := by
    obtain ⟨t, ht⟩ := term_mem_refinementLeft z6SeriesX z6SeriesY z6_hconL ⟨0, Nat.zero_lt_one⟩ 1
    refine ⟨t, ht.trans ?_⟩
    simp only [projSubgroup_def, z6SeriesX_subfactor0_lower, z6SeriesX_subfactor0_upper,
      z6SeriesY_term1, inf_top_eq, sup_bot_eq]
  have hle : (refinementLeft z6SeriesX z6SeriesY z6_hconL).len ≤ 2 := by
    classical
    let R := refinementLeft z6SeriesX z6SeriesY z6_hconL
    let f : Fin (R.len + 1) → Fin 3 := fun t ↦
      if R.term t = ⊤ then 0 else if R.term t = z6OrderThreeFiber then 1 else 2
    have hval : ∀ t, (R.term t = ⊤ ∧ f t = 0) ∨
        (R.term t = z6OrderThreeFiber ∧ f t = 1) ∨ (R.term t = ⊥ ∧ f t = 2) := by
      intro t
      rcases refinementLeft_term_mem z6SeriesX z6SeriesY z6_hconL t with hb | ⟨i, j, hij⟩
      · have hbt : R.term t = ⊥ := hb
        refine Or.inr (Or.inr ⟨hbt, ?_⟩)
        dsimp [f]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hbt.symm.trans h) fiber_bot_ne_top),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hbt.symm.trans h).symm z6OrderThreeFiber_ne_bot)]
      · have hlt : i.val < 1 := z6SeriesX_len ▸ i.isLt
        have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
        rw [hi0, projSubgroup_def, z6SeriesX_subfactor0_lower, z6SeriesX_subfactor0_upper,
          inf_top_eq, sup_bot_eq] at hij
        change R.term t = z6SeriesY.term j at hij
        have hj : j.val < 3 := j.isLt.trans_eq (congrArg (· + 1) z6SeriesY_len)
        rcases Nat.lt_trichotomy j.val 1 with hj0 | hj1 | hj2
        · have hj_eq : j = 0 := by rw [Fin.ext_iff, Fin.val_zero]; omega
          rw [hj_eq, z6SeriesY_term0] at hij
          exact Or.inl ⟨hij, by dsimp [f]; exact ite_eq_left_iff.mpr (fun h ↦ absurd hij h)⟩
        · have hj_eq : j = 1 := by rw [Fin.ext_iff]; change j.val = (1 : Fin 3).val; omega
          rw [hj_eq, z6SeriesY_term1] at hij
          refine Or.inr (Or.inl ⟨hij, ?_⟩)
          dsimp [f]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hij.symm.trans h) z6OrderThreeFiber_ne_top),
            ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
        · have hj_eq : j = 2 := by rw [Fin.ext_iff]; change j.val = (2 : Fin 3).val; omega
          rw [hj_eq, z6SeriesY_term2] at hij
          refine Or.inr (Or.inr ⟨hij, ?_⟩)
          dsimp [f]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hij.symm.trans h) fiber_bot_ne_top),
            ite_eq_right_iff.mpr
              (fun h ↦ absurd (hij.symm.trans h).symm z6OrderThreeFiber_ne_bot)]
    have hinj : Function.Injective f := fun t₁ t₂ hEq ↦ R.term_injective <| by
      rcases hval t₁ with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
        rcases hval t₂ with ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
        simp [e1, e2] at hEq <;> rw [h1, h2]
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hcard
    change (refinementLeft z6SeriesX z6SeriesY z6_hconL).len + 1 ≤ 3 at hcard; omega
  have hge : 2 ≤ (refinementLeft z6SeriesX z6SeriesY z6_hconL).len := by
    obtain ⟨t, ht⟩ := hmem
    have ht0 : t.val ≠ 0 := fun h0 ↦ z6OrderThreeFiber_ne_top <| by
      rw [← ht, show t = 0 from Fin.ext h0,
        (refinementLeft z6SeriesX z6SeriesY z6_hconL).head_eq_top]
    have htl : t.val ≠ (refinementLeft z6SeriesX z6SeriesY z6_hconL).len := fun hl ↦
      z6OrderThreeFiber_ne_bot <| by
        rw [← ht, show t = Fin.last _ from Fin.ext hl,
          (refinementLeft z6SeriesX z6SeriesY z6_hconL).last_eq_bot]
    omega
  exact series_eq_z6SeriesY (le_antisymm hle hge) hmem

/-- In `z6Grp`, `refinementRight` of `z6SeriesX` and `z6SeriesY` also equals `z6SeriesY`. -/
theorem refinementRight_z6_eq :
    refinementRight z6SeriesX z6SeriesY (fun _ _ _ ↦ isConormal_grpFormFunctor _) =
      z6SeriesY := by
  change refinementRight z6SeriesX z6SeriesY z6_hconR = z6SeriesY
  have hlen : (refinementRight z6SeriesX z6SeriesY z6_hconR).len = 2 := by
    rw [← (isProjectivelyIsomorphic_refinement z6SeriesX z6SeriesY z6_hconL z6_hconR).len_eq,
      refinementLeft_z6_eq]
    rfl
  obtain ⟨t, ht⟩ := isRefinement_refinementRight z6SeriesX z6SeriesY z6_hconR 1
  exact series_eq_z6SeriesY hlen ⟨t, ht.symm⟩

/-- Alternative strict refinement `⊤ > {0, 3} > ⊥` of `z6SeriesX` (`DGJ.tex:378`). -/
@[expose]
noncomputable def z6SeriesX' : StrictSubnormalSeries grpFormFunctor.{0} z6Grp where
  len := 2
  term := ![⊤, z6OrderTwoFiber, ⊥]
  head_eq_top := rfl
  last_eq_bot := rfl
  step_lt i := by
    fin_cases i <;> dsimp
    · exact lt_top_iff_ne_top.2 z6OrderTwoFiber_ne_top
    · exact bot_lt_iff_ne_bot.2 z6OrderTwoFiber_ne_bot
  step_relNormal i := by fin_cases i <;> dsimp <;> exact isRelNormal_z6Grp (by simp)

/-- The length of `z6SeriesX'` is `2`. -/
@[simp] lemma z6SeriesX'_len : z6SeriesX'.len = 2 := rfl

private lemma z6SeriesX'_subfactor0_lower :
    (z6SeriesX'.subfactor ⟨0, Nat.zero_lt_two⟩).lower = z6OrderTwoFiber := rfl

private lemma z6SeriesX'_subfactor0_upper :
    (z6SeriesX'.subfactor ⟨0, Nat.zero_lt_two⟩).upper = ⊤ := rfl

private lemma z6SeriesX'_subfactor1_lower :
    (z6SeriesX'.subfactor ⟨1, Nat.one_lt_two⟩).lower = ⊥ := rfl

private lemma z6SeriesX'_subfactor1_upper :
    (z6SeriesX'.subfactor ⟨1, Nat.one_lt_two⟩).upper = z6OrderTwoFiber := rfl

/-- `z6SeriesX'` refines `z6SeriesX`. -/
theorem z6SeriesX'_isRefinement : IsRefinement z6SeriesX z6SeriesX' := fun i ↦ by
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

/-- `z6SeriesX'` (`⊤ > {0, 3} > ⊥`) and `z6SeriesY` (`⊤ > {0, 2, 4} > ⊥`) are projectively
isomorphic. -/
theorem z6SeriesX'_projIso : IsProjectivelyIsomorphic z6SeriesX' z6SeriesY := fun i ↦ by
  have hi : i.val < 2 := z6SeriesX'_len ▸ i.isLt
  rcases Nat.lt_or_ge i.val 1 with hi0 | hi1
  · have hi_eq : i = ⟨0, Nat.zero_lt_two⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq]
    refine ⟨⟨1, Nat.one_lt_two⟩, ?_, ?_⟩ <;> rw [projectsOnto_iff]
    · constructor
      · rw [projSubgroup_def, z6SeriesX'_subfactor0_lower, z6SeriesY_subfactor1_upper,
          z6SeriesY_subfactor1_lower, z6OrderTwoFiber_inf_z6OrderThreeFiber, sup_bot_eq]
      · rw [projSubgroup_def, z6SeriesX'_subfactor0_upper, z6SeriesY_subfactor1_upper,
          z6SeriesY_subfactor1_lower, top_inf_eq, sup_bot_eq]
    · constructor
      · rw [projSubgroup_def, z6SeriesY_subfactor1_lower, z6SeriesX'_subfactor0_upper,
          z6SeriesX'_subfactor0_lower, bot_inf_eq, bot_sup_eq]
      · rw [projSubgroup_def, z6SeriesY_subfactor1_upper, z6SeriesX'_subfactor0_upper,
          z6SeriesX'_subfactor0_lower, inf_top_eq, sup_comm,
          z6OrderTwoFiber_sup_z6OrderThreeFiber]
  · have hi_eq : i = ⟨1, Nat.one_lt_two⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq]
    refine ⟨⟨0, Nat.zero_lt_two⟩, ?_, ?_⟩ <;> rw [projectsOnto_iff]
    · constructor
      · rw [projSubgroup_def, z6SeriesX'_subfactor1_lower, z6SeriesY_subfactor0_upper,
          z6SeriesY_subfactor0_lower, bot_inf_eq, bot_sup_eq]
      · rw [projSubgroup_def, z6SeriesX'_subfactor1_upper, z6SeriesY_subfactor0_upper,
          z6SeriesY_subfactor0_lower, inf_top_eq, z6OrderTwoFiber_sup_z6OrderThreeFiber]
    · constructor
      · rw [projSubgroup_def, z6SeriesY_subfactor0_lower, z6SeriesX'_subfactor1_upper,
          z6SeriesX'_subfactor1_lower, inf_comm,
          z6OrderTwoFiber_inf_z6OrderThreeFiber, sup_bot_eq]
      · rw [projSubgroup_def, z6SeriesY_subfactor0_upper, z6SeriesX'_subfactor1_upper,
          z6SeriesX'_subfactor1_lower, top_inf_eq, sup_bot_eq]

/-- **Disproof of Isbell's Claim `(E2)`**: the canonical refinement pair `(z6SeriesY, z6SeriesY)`
is not the coarsest projectively isomorphic pair of refinements of `(z6SeriesX, z6SeriesY)`,
since `(z6SeriesX', z6SeriesY)` are projectively isomorphic refinements while neither
`z6SeriesX'` nor `z6SeriesY` refines the other. -/
theorem disproof_isbell_E2 :
    IsRefinement z6SeriesX z6SeriesX' ∧ IsRefinement z6SeriesY z6SeriesY ∧
      IsProjectivelyIsomorphic z6SeriesX' z6SeriesY ∧
      ¬ IsRefinement z6SeriesY z6SeriesX' ∧ ¬ IsRefinement z6SeriesX' z6SeriesY := by
  refine ⟨z6SeriesX'_isRefinement, IsRefinement.refl z6SeriesY, z6SeriesX'_projIso, ?_, ?_⟩
  · intro href
    obtain ⟨j, hj⟩ := href 1
    fin_cases j <;> dsimp [z6SeriesY, z6SeriesX'] at hj
    · exact z6OrderThreeFiber_ne_top hj
    · exact z6OrderTwoFiber_ne_z6OrderThreeFiber hj.symm
    · exact z6OrderThreeFiber_ne_bot hj
  · intro href
    obtain ⟨j, hj⟩ := href 1
    fin_cases j <;> dsimp [z6SeriesX', z6SeriesY] at hj
    · exact z6OrderTwoFiber_ne_top hj
    · exact z6OrderTwoFiber_ne_z6OrderThreeFiber hj
    · exact z6OrderTwoFiber_ne_bot hj

/-- **Negation of `(E2)`'s coarsest-refinement property**: the canonical refinement pair
`(refinementLeft z6SeriesX z6SeriesY ..., refinementRight z6SeriesX z6SeriesY ...)` is not
coarser than `(z6SeriesX', z6SeriesY)`. -/
theorem disproof_isbell_E2_not_coarsest :
    ¬ (∀ (R₁ R₂ : StrictSubnormalSeries grpFormFunctor.{0} z6Grp),
        IsRefinement z6SeriesX R₁ → IsRefinement z6SeriesY R₂ →
        IsProjectivelyIsomorphic R₁ R₂ →
        IsRefinement (refinementLeft z6SeriesX z6SeriesY
          (fun _ _ _ ↦ isConormal_grpFormFunctor _)) R₁ ∧
        IsRefinement (refinementRight z6SeriesX z6SeriesY
          (fun _ _ _ ↦ isConormal_grpFormFunctor _)) R₂) := by
  intro h
  have hpair := h z6SeriesX' z6SeriesY z6SeriesX'_isRefinement
    (IsRefinement.refl z6SeriesY) z6SeriesX'_projIso
  rw [refinementLeft_z6_eq] at hpair
  exact disproof_isbell_E2.2.2.2.1 hpair.1

end DisproofE2

/-! ### 4. Monotonicity of Projection and Failure of the Bridge (`DGJ.tex:382–384`) -/

section MonotonicityAndBridge

/-- **Universal monotonicity (`DGJ.tex:383`)**: if `Y' ⊆ Y`, then
`projInterval Y' X ⊆ projInterval Y X`. -/
theorem projInterval_mono_left {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]
    {F : 𝒳 ⥤ 𝒞} [F.Faithful] [F.IsAmnestic] [F.IsBoundedLatticeFibers] {G : 𝒞}
    {Y' Y X : FiberInterval F G} (h : Y' ⊆ Y) :
    projInterval Y' X ⊆ projInterval Y X :=
  ⟨projSubgroup_mono X h.1, projSubgroup_mono X h.2⟩

/-- **Failure of the implicit bridge (`DGJ.tex:384`)**: in `z6Grp`, the projection
`(z6SeriesY.subfactor 1)(z6SeriesX.subfactor 0)` equals `z6SeriesY.subfactor 1`, which is distinct
from `z6SubfactorX`. -/
theorem disproof_isbell_E1_bridge_fails :
    projInterval (z6SeriesY.subfactor ⟨1, Nat.one_lt_two⟩)
        (z6SeriesX.subfactor ⟨0, Nat.zero_lt_one⟩) =
      z6SeriesY.subfactor ⟨1, Nat.one_lt_two⟩ ∧
      projInterval (z6SeriesY.subfactor ⟨1, Nat.one_lt_two⟩)
        (z6SeriesX.subfactor ⟨0, Nat.zero_lt_one⟩) ≠ z6SubfactorX := by
  refine ⟨projInterval_z6_subfactor1_eq, fun hEq ↦ ?_⟩
  rw [projInterval_z6_subfactor1_eq] at hEq
  exact z6OrderThreeFiber_ne_top (congrArg FiberInterval.upper hEq)

end MonotonicityAndBridge

end Papers.arxiv_2408_05731
