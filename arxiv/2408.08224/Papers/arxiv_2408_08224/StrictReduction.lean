module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaike van Twiller, Agnieszka Sivertsen,
   Rune M. Jensen, Kent H. Andersen, "An Efficient Integer Programming Model for Solving the
   Master Planning Problem of Container Vessel Stowage", arXiv:2408.08224,
   https://arxiv.org/abs/2408.08224v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08224.Reduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict Reduction into Template and Irredundant Template Feasibility

Formalizes the 4-port hydrostatic- and reefer-guarded reduction `partitionToTemplateStrict` from
`Computability.posPartitionLanguage` into both `templateFeasibleLanguage`
(`\label{unique}`--`\label{bending}`) and `irredundantTemplateFeasibleLanguage`
(`arXiv:2408.08224v1`, Section 4.4), together with concrete yes- and no-instance witnesses.

## Main declarations

- `Papers.arxiv_2408_08224.strictValidDiscreteMPP`, `partitionToTemplateStrict`,
  `mem_posPartitionLanguage_iff_mem_templateFeasibleLanguage`,
  `mem_posPartitionLanguage_iff_mem_irredundantTemplateFeasibleLanguage`: exact equivalences
  between `Computability.posPartitionLanguage` and both template feasibility languages.
- `Papers.arxiv_2408_08224.partitionToTemplateStrict_witness_5522`,
  `partitionToTemplateStrict_witness_433`: concrete yes- and no-instance witnesses for
  `partitionToTemplateStrict`.

## Source correspondence

- `sections/04_model.tex`: NP-hardness reduction for template feasibility under unmodified
  constraints `\label{unique}`--`\label{bending}`.

## Formalization Notes

None.
-/
@[expose] public section
namespace Papers.arxiv_2408_08224
open Computability
/-! ### Strict 4-Port Reduction into `templateFeasibleLanguage` -/
/-- Valid 4-port, 2-bay discrete MPP image of `ds : List ℕ` into unmodified
`templateFeasibleLanguage`: bay `0` holds `ds.length` reefer-capable partition blocks with
`L_0 = 1`, while bay `1` holds a single non-reefer 1-TEU block with `L_1 = 0` carrying regular
transport `(2, 4)` so trim bounds at port `2` and reefer capacity at ports `1, 2` isolate the
partition blocks in bay `0`. -/
def strictValidDiscreteMPP (ds : List ℕ) : DiscreteMPPInstance where
  numLegs := 4; numBays := 2; hatchCovers := [ds.length + 1, 2]
  regDemand40 := []; reeferDemand40 := []
  regDemand20 :=
    [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]
  reeferDemand20 :=
    [[0, 0, 0, 0, 0], [0, 0, ds.sum / 2, ds.sum / 2, 0],
     [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]
  avgWeight :=
    [[0, ds.sum + 1, ds.sum + 1, ds.sum + 1, ds.sum + 1],
     [0, 0, 0, 1, ds.sum + 1], [0, 0, 0, ds.sum + 1, ds.sum + 1],
     [0, 0, 0, 0, ds.sum + 1], [0, 0, 0, 0, 0]]
  bayMidPos := [1, 0]; bayForePos := [0, 1]; longDist := [[0, 0], [0, 0]]
  buoyancy := [[0, 0], [0, 0], [0, 0], [0, 0], [0, 0]]
  volCap := [ds, [1]]; reeferCap := [ds, [0]]; weightCap := [ds, [ds.sum + 1]]
  maxLongCrane := [ds.sum + 1, ds.sum + 1, ds.sum + 1, ds.sum + 1, ds.sum + 1]
  lcgLowerPos := [0, 0, 0, 0, 0]; lcgLowerNeg := [0, 0, 0, 0, 0]
  lcgUpperPos := [0, ds.sum / 2, ds.sum / 2, 0, 0]; lcgUpperNeg := [0, 0, 0, 0, 0]
  bmLowerPos := [0, 0]; bmLowerNeg := [0, 0]; bmUpperPos := [0, 0]; bmUpperNeg := [0, 0]
  bigM := ds.sum + 1

/-- Definitional unfolding of `strictValidDiscreteMPP`. -/
lemma strictValidDiscreteMPP_def (ds : List ℕ) : strictValidDiscreteMPP ds =
    { numLegs := 4, numBays := 2, hatchCovers := [ds.length + 1, 2],
      regDemand40 := [], reeferDemand40 := [],
      regDemand20 := [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 1],
        [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]],
      reeferDemand20 := [[0, 0, 0, 0, 0], [0, 0, ds.sum / 2, ds.sum / 2, 0],
        [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]],
      avgWeight := [[0, ds.sum + 1, ds.sum + 1, ds.sum + 1, ds.sum + 1],
        [0, 0, 0, 1, ds.sum + 1], [0, 0, 0, ds.sum + 1, ds.sum + 1],
        [0, 0, 0, 0, ds.sum + 1], [0, 0, 0, 0, 0]],
      bayMidPos := [1, 0], bayForePos := [0, 1], longDist := [[0, 0], [0, 0]],
      buoyancy := [[0, 0], [0, 0], [0, 0], [0, 0], [0, 0]],
      volCap := [ds, [1]], reeferCap := [ds, [0]], weightCap := [ds, [ds.sum + 1]],
      maxLongCrane := [ds.sum + 1, ds.sum + 1, ds.sum + 1, ds.sum + 1, ds.sum + 1],
      lcgLowerPos := [0, 0, 0, 0, 0], lcgLowerNeg := [0, 0, 0, 0, 0],
      lcgUpperPos := [0, ds.sum / 2, ds.sum / 2, 0, 0], lcgUpperNeg := [0, 0, 0, 0, 0],
      bmLowerPos := [0, 0], bmLowerNeg := [0, 0], bmUpperPos := [0, 0], bmUpperNeg := [0, 0],
      bigM := ds.sum + 1 } := rfl

/-- Strict reduction from `Computability.posPartitionLanguage` into `templateFeasibleLanguage`. -/
def partitionToTemplateStrict (ds : List ℕ) : DiscreteMPPInstance :=
  if decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d) && decide (ds.sum % 2 = 0) then
    strictValidDiscreteMPP ds
  else infeasibleDiscreteMPP

/-- Definitional unfolding of `partitionToTemplateStrict`. -/
lemma partitionToTemplateStrict_def (ds : List ℕ) :
    partitionToTemplateStrict ds =
      if decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d) && decide (ds.sum % 2 = 0) then
        strictValidDiscreteMPP ds
      else infeasibleDiscreteMPP := rfl

/-! ### Auxiliary Lemmas for `partitionToTemplateStrict` -/

private lemma maskedSum_true_add_false' (ds : List ℕ) (mask : List Bool)
    (hlen : mask.length = ds.length) :
    maskedSum ds mask true + maskedSum ds mask false = ds.sum := by
  induction ds generalizing mask with
  | nil => cases mask <;> simp at hlen ⊢
  | cons d ds ih =>
    cases mask with
    | nil => simp at hlen
    | cons b bs =>
      rw [maskedSum_def, maskedSum_def, List.sum_cons]
      have htail := ih bs (by simpa using hlen)
      cases b <;> simp <;> omega

private lemma maskedSum_eq_sum_fin_side' (ds : List ℕ) (mask : List Bool)
    (hlen : mask.length = ds.length) (side : Bool) :
    maskedSum ds mask side =
      ∑ k : Fin ds.length, if mask.getD k.1 false = side then ds[k.1] else 0 := by
  induction ds generalizing mask with
  | nil => cases mask <;> simp_all [maskedSum_def]
  | cons d ds ih =>
    cases mask with
    | nil => simp at hlen
    | cons b bs =>
      rw [maskedSum_def]
      simp only [List.length_cons, Fin.sum_univ_succ, ih bs (by simpa using hlen),
        List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ]

private lemma exists_mask_of_disjoint_sets' (m : ℕ) (f1 : Fin m → Bool) :
    ∃ mask : List Bool, mask.length = m ∧
      (∀ k : Fin m, mask.getD k.1 false = true ↔ f1 k = true) := by
  refine ⟨(List.finRange m).map f1, by simp, fun k ↦ ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]; simp

private lemma sum_pos_of_pos_entries' {ds : List ℕ} (hlen : 2 ≤ ds.length)
    (hpos : ∀ d ∈ ds, 1 ≤ d) : 2 ≤ ds.sum := by
  rcases ds with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp at hlen
  have := hpos a (by simp); have := hpos b (by simp); simp; omega

private lemma sum_fin_getElem' (l : List ℕ) : (∑ k : Fin l.length, l[k.1]) = l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.getElem_cons_zero, Fin.val_zero,
      List.getElem_cons_succ, Fin.val_succ, List.sum_cons, ih]

private lemma mkTr_ne {n i1 j1 i2 j2 : ℕ} {hi1 : i1 < n + 1} {hj1 : j1 < n + 1} {hij1 : i1 < j1}
    {hi2 : i2 < n + 1} {hj2 : j2 < n + 1} {hij2 : i2 < j2} (hne : i1 ≠ i2 ∨ j1 ≠ j2) :
    (⟨(⟨i1, hi1⟩, ⟨j1, hj1⟩), hij1⟩ : Transport n) ≠ ⟨(⟨i2, hi2⟩, ⟨j2, hj2⟩), hij2⟩ := by
  intro h; rcases hne with hi | hj
  · exact hi (congrArg (fun x : Transport n ↦ x.1.1.1) h)
  · exact hj (congrArg (fun x : Transport n ↦ x.1.2.1) h)

private lemma sum_finset_three_distinct {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : α → β) :
    (∑ x ∈ ({a, b, c} : Finset α), f x) = f a + f b + f c := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]

private lemma sum_finset_four_distinct {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (f : α → β) :
    (∑ x ∈ ({a, b, c, d} : Finset α), f x) = f a + f b + f c + f d := by
  rw [Finset.sum_insert (by simp [hab, hac, had]), sum_finset_three_distinct hbc hbd hcd]; ac_rfl

private lemma sum_finset_six_distinct {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a b c d e g : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hag : a ≠ g)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbg : b ≠ g)
    (hcd : c ≠ d) (hce : c ≠ e) (hcg : c ≠ g)
    (hde : d ≠ e) (hdg : d ≠ g) (heg : e ≠ g) (f : α → β) :
    (∑ x ∈ ({a, b, c, d, e, g} : Finset α), f x) = f a + f b + f c + f d + f e + f g := by
  rw [Finset.sum_insert (by simp [hab, hac, had, hae, hag]),
    Finset.sum_insert (by simp [hbc, hbd, hbe, hbg]),
    sum_finset_four_distinct hcd hce hcg hde hdg heg]; ac_rfl

/-! ### Main Equivalence Theorems -/

private abbrev strictTr (ds : List ℕ) (i j : ℕ) (hi : i < 5) (hj : j < 5) (hij : i < j) :
    Transport (strictValidDiscreteMPP ds).numLegs :=
  ⟨(⟨i, by dsimp only [strictValidDiscreteMPP]; exact hi⟩,
    ⟨j, by dsimp only [strictValidDiscreteMPP]; exact hj⟩), hij⟩

private abbrev sTr (ds : List ℕ) (i j : ℕ)
    (hi : i < 5 := by decide) (hj : j < 5 := by decide) (hij : i < j := by decide) :
    Transport (strictValidDiscreteMPP ds).numLegs :=
  strictTr ds i j hi hj hij

private lemma strictOnboard_ext {ds : List ℕ} {p : Fin ((strictValidDiscreteMPP ds).numLegs + 1)}
    (S : Finset (Transport (strictValidDiscreteMPP ds).numLegs))
    (h : ∀ i j : ℕ, (hi : i < 5) → (hj : j < 5) → (hij : i < j) →
      (i ≤ p.1 ∧ p.1 < j ↔ strictTr ds i j hi hj hij ∈ S)) :
    onboardTransports (strictValidDiscreteMPP ds).numLegs p = S := by
  ext tr; rcases tr with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
  have htr : (⟨(⟨i, hi⟩, ⟨j, hj⟩), hij⟩ : Transport (strictValidDiscreteMPP ds).numLegs) =
      strictTr ds i j hi hj hij := rfl
  simp only [mem_onboardTransports_iff, htr]
  exact h i j hi hj hij

private lemma strictMove_ext {ds : List ℕ} {p : Fin ((strictValidDiscreteMPP ds).numLegs + 1)}
    (S : Finset (Transport (strictValidDiscreteMPP ds).numLegs))
    (h : ∀ i j : ℕ, (hi : i < 5) → (hj : j < 5) → (hij : i < j) →
      (i = p.1 ∨ j = p.1 ↔ strictTr ds i j hi hj hij ∈ S)) :
    moveTransports (strictValidDiscreteMPP ds).numLegs p = S := by
  ext tr; rcases tr with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
  have htr : (⟨(⟨i, hi⟩, ⟨j, hj⟩), hij⟩ : Transport (strictValidDiscreteMPP ds).numLegs) =
      strictTr ds i j hi hj hij := rfl
  simp only [mem_moveTransports_iff, htr, Fin.ext_iff]
  exact h i j hi hj hij

private lemma sTr_ne {ds : List ℕ} {i1 j1 i2 j2 : ℕ} {hi1 hj1 hij1 hi2 hj2 hij2}
    (h : i1 ≠ i2 ∨ j1 ≠ j2 := by omega) :
    strictTr ds i1 j1 hi1 hj1 hij1 ≠ strictTr ds i2 j2 hi2 hj2 hij2 := mkTr_ne h

private lemma strictValid_sum_o0 (ds : List ℕ)
    (f : Transport (strictValidDiscreteMPP ds).numLegs → ℝ) :
    (∑ tr ∈ onboardTransports (strictValidDiscreteMPP ds).numLegs
      ⟨0, by dsimp only [strictValidDiscreteMPP]; decide⟩, f tr) =
    f (sTr ds 0 1) + f (sTr ds 0 2) + f (sTr ds 0 3) + f (sTr ds 0 4) := by
  rw [strictOnboard_ext {sTr ds 0 1, sTr ds 0 2, sTr ds 0 3, sTr ds 0 4} fun i j hi hj hij ↦ by
    simp only [sTr, strictTr, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      Prod.mk.injEq, Fin.ext_iff]; omega]
  exact sum_finset_four_distinct sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne f

private lemma strictValid_sum_o1 (ds : List ℕ)
    (f : Transport (strictValidDiscreteMPP ds).numLegs → ℝ) :
    (∑ tr ∈ onboardTransports (strictValidDiscreteMPP ds).numLegs
      ⟨1, by dsimp only [strictValidDiscreteMPP]; decide⟩, f tr) =
    f (sTr ds 0 2) + f (sTr ds 0 3) + f (sTr ds 0 4) +
    f (sTr ds 1 2) + f (sTr ds 1 3) + f (sTr ds 1 4) := by
  rw [strictOnboard_ext
      {sTr ds 0 2, sTr ds 0 3, sTr ds 0 4, sTr ds 1 2, sTr ds 1 3, sTr ds 1 4}
      fun i j hi hj hij ↦ by
    simp only [sTr, strictTr, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      Prod.mk.injEq, Fin.ext_iff]; omega]
  exact sum_finset_six_distinct sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne
    sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne f

private lemma strictValid_sum_o2 (ds : List ℕ)
    (f : Transport (strictValidDiscreteMPP ds).numLegs → ℝ) :
    (∑ tr ∈ onboardTransports (strictValidDiscreteMPP ds).numLegs
      ⟨2, by dsimp only [strictValidDiscreteMPP]; decide⟩, f tr) =
    f (sTr ds 0 3) + f (sTr ds 0 4) + f (sTr ds 1 3) +
    f (sTr ds 1 4) + f (sTr ds 2 3) + f (sTr ds 2 4) := by
  rw [strictOnboard_ext
      {sTr ds 0 3, sTr ds 0 4, sTr ds 1 3, sTr ds 1 4, sTr ds 2 3, sTr ds 2 4}
      fun i j hi hj hij ↦ by
    simp only [sTr, strictTr, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      Prod.mk.injEq, Fin.ext_iff]; omega]
  exact sum_finset_six_distinct sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne
    sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne f

private lemma strictValid_sum_o3 (ds : List ℕ)
    (f : Transport (strictValidDiscreteMPP ds).numLegs → ℝ) :
    (∑ tr ∈ onboardTransports (strictValidDiscreteMPP ds).numLegs
      ⟨3, by dsimp only [strictValidDiscreteMPP]; decide⟩, f tr) =
    f (sTr ds 0 4) + f (sTr ds 1 4) + f (sTr ds 2 4) + f (sTr ds 3 4) := by
  rw [strictOnboard_ext {sTr ds 0 4, sTr ds 1 4, sTr ds 2 4, sTr ds 3 4} fun i j hi hj hij ↦ by
    simp only [sTr, strictTr, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      Prod.mk.injEq, Fin.ext_iff]; omega]
  exact sum_finset_four_distinct sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne f

private lemma strictValid_sum_m1 (ds : List ℕ)
    (f : Transport (strictValidDiscreteMPP ds).numLegs → ℝ) :
    (∑ tr ∈ moveTransports (strictValidDiscreteMPP ds).numLegs
      ⟨1, by dsimp only [strictValidDiscreteMPP]; decide⟩, f tr) =
    f (sTr ds 0 1) + f (sTr ds 1 2) + f (sTr ds 1 3) + f (sTr ds 1 4) := by
  rw [strictMove_ext {sTr ds 0 1, sTr ds 1 2, sTr ds 1 3, sTr ds 1 4} fun i j hi hj hij ↦ by
    simp only [sTr, strictTr, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      Prod.mk.injEq, Fin.ext_iff]; omega]
  exact sum_finset_four_distinct sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne f

private lemma strictValid_sum_m2 (ds : List ℕ)
    (f : Transport (strictValidDiscreteMPP ds).numLegs → ℝ) :
    (∑ tr ∈ moveTransports (strictValidDiscreteMPP ds).numLegs
      ⟨2, by dsimp only [strictValidDiscreteMPP]; decide⟩, f tr) =
    f (sTr ds 0 2) + f (sTr ds 1 2) + f (sTr ds 2 3) + f (sTr ds 2 4) := by
  rw [strictMove_ext {sTr ds 0 2, sTr ds 1 2, sTr ds 2 3, sTr ds 2 4} fun i j hi hj hij ↦ by
    simp only [sTr, strictTr, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      Prod.mk.injEq, Fin.ext_iff]; omega]
  exact sum_finset_four_distinct sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne f

private lemma strictValid_sum_m3 (ds : List ℕ)
    (f : Transport (strictValidDiscreteMPP ds).numLegs → ℝ) :
    (∑ tr ∈ moveTransports (strictValidDiscreteMPP ds).numLegs
      ⟨3, by dsimp only [strictValidDiscreteMPP]; decide⟩, f tr) =
    f (sTr ds 0 3) + f (sTr ds 1 3) + f (sTr ds 2 3) + f (sTr ds 3 4) := by
  rw [strictMove_ext {sTr ds 0 3, sTr ds 1 3, sTr ds 2 3, sTr ds 3 4} fun i j hi hj hij ↦ by
    simp only [sTr, strictTr, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      Prod.mk.injEq, Fin.ext_iff]; omega]
  exact sum_finset_four_distinct sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne f

private def strictWitnessPlan (ds : List ℕ) (mask : List Bool) :
    TemplatePlan (strictValidDiscreteMPP ds).numLegs (strictValidDiscreteMPP ds).numBays
      (strictValidDiscreteMPP ds).toMPPInstance.hatchCovers where
  useBlock := fun bk tr ↦
    if bk.1.1 = 0 then
      if tr = strictTr ds 1 2 (by decide) (by decide) (by decide) then mask.getD bk.2.1 false
      else if tr = strictTr ds 1 3 (by decide) (by decide) (by decide) then
        !(mask.getD bk.2.1 false)
      else false
    else decide (tr = strictTr ds 2 4 (by decide) (by decide) (by decide))

private abbrev strictBay0 (ds : List ℕ) : Fin (strictValidDiscreteMPP ds).numBays :=
  ⟨0, by dsimp only [strictValidDiscreteMPP]; decide⟩

private abbrev strictBay1 (ds : List ℕ) : Fin (strictValidDiscreteMPP ds).numBays :=
  ⟨1, by dsimp only [strictValidDiscreteMPP]; decide⟩

private lemma strictValid_hc0 (ds : List ℕ) :
    (strictValidDiscreteMPP ds).toMPPInstance.hatchCovers (strictBay0 ds) - 1 = ds.length := by
  simp [strictValidDiscreteMPP, strictBay0, List.getD_eq_getElem?_getD]

private lemma strictValid_hc1 (ds : List ℕ) :
    (strictValidDiscreteMPP ds).toMPPInstance.hatchCovers (strictBay1 ds) - 1 = 1 := by
  simp [strictValidDiscreteMPP, strictBay1, List.getD_eq_getElem?_getD]

private lemma strictValid_volCap0 (ds : List ℕ)
    (k : Fin ((strictValidDiscreteMPP ds).toMPPInstance.hatchCovers (strictBay0 ds) - 1)) :
    (strictValidDiscreteMPP ds).toMPPInstance.volCap ⟨strictBay0 ds, k⟩ =
      (ds[k.1]'(lt_of_lt_of_eq k.2 (strictValid_hc0 ds)) : ℝ) := by
  have hk : k.1 < ds.length := lt_of_lt_of_eq k.2 (strictValid_hc0 ds)
  change (ds[k.1]?.getD 0 : ℝ) = (ds[k.1]'hk : ℝ)
  simp only [List.getElem?_eq_getElem hk, Option.getD_some]

private lemma strictValid_volCap1 (ds : List ℕ)
    (k : Fin ((strictValidDiscreteMPP ds).toMPPInstance.hatchCovers (strictBay1 ds) - 1)) :
    (strictValidDiscreteMPP ds).toMPPInstance.volCap ⟨strictBay1 ds, k⟩ = 1 := by
  have hk0 : k.1 = 0 := by have h := lt_of_lt_of_eq k.2 (strictValid_hc1 ds); omega
  simp only [DiscreteMPPInstance.toMPPInstance_volCap, strictValidDiscreteMPP, strictBay1, hk0,
    List.getD_eq_getElem?_getD]; simp

private lemma strictValid_reeferCap0 (ds : List ℕ)
    (k : Fin ((strictValidDiscreteMPP ds).toMPPInstance.hatchCovers (strictBay0 ds) - 1)) :
    (strictValidDiscreteMPP ds).toMPPInstance.reeferCap ⟨strictBay0 ds, k⟩ =
      (ds[k.1]'(lt_of_lt_of_eq k.2 (strictValid_hc0 ds)) : ℝ) := by
  have hk : k.1 < ds.length := lt_of_lt_of_eq k.2 (strictValid_hc0 ds)
  change (ds[k.1]?.getD 0 : ℝ) = (ds[k.1]'hk : ℝ)
  simp only [List.getElem?_eq_getElem hk, Option.getD_some]

private lemma strictValid_reeferCap1 (ds : List ℕ)
    (k : Fin ((strictValidDiscreteMPP ds).toMPPInstance.hatchCovers (strictBay1 ds) - 1)) :
    (strictValidDiscreteMPP ds).toMPPInstance.reeferCap ⟨strictBay1 ds, k⟩ = 0 := by
  have hk0 : k.1 = 0 := by have h := lt_of_lt_of_eq k.2 (strictValid_hc1 ds); omega
  simp only [DiscreteMPPInstance.toMPPInstance_reeferCap, strictValidDiscreteMPP, strictBay1, hk0,
    List.getD_eq_getElem?_getD]; simp

private lemma strictValid_weightCap0 (ds : List ℕ)
    (k : Fin ((strictValidDiscreteMPP ds).toMPPInstance.hatchCovers (strictBay0 ds) - 1)) :
    (strictValidDiscreteMPP ds).toMPPInstance.weightCap ⟨strictBay0 ds, k⟩ =
      (ds[k.1]'(lt_of_lt_of_eq k.2 (strictValid_hc0 ds)) : ℝ) := by
  have hk : k.1 < ds.length := lt_of_lt_of_eq k.2 (strictValid_hc0 ds)
  change (ds[k.1]?.getD 0 : ℝ) = (ds[k.1]'hk : ℝ)
  simp only [List.getElem?_eq_getElem hk, Option.getD_some]

private lemma strictValid_weightCap1 (ds : List ℕ)
    (k : Fin ((strictValidDiscreteMPP ds).toMPPInstance.hatchCovers (strictBay1 ds) - 1)) :
    (strictValidDiscreteMPP ds).toMPPInstance.weightCap ⟨strictBay1 ds, k⟩ =
      ((ds.sum + 1 : ℕ) : ℝ) := by
  have hk0 : k.1 = 0 := by have h := lt_of_lt_of_eq k.2 (strictValid_hc1 ds); omega
  simp only [DiscreteMPPInstance.toMPPInstance_weightCap, strictValidDiscreteMPP, strictBay1, hk0,
    List.getD_eq_getElem?_getD]; simp

private lemma strictValid_univ_bays (ds : List ℕ) :
    (Finset.univ : Finset (Fin (strictValidDiscreteMPP ds).numBays)) =
      {strictBay0 ds, strictBay1 ds} := by
  ext b; rcases b with ⟨bi, hbi⟩; have hbi2 : bi < 2 := hbi
  obtain rfl | rfl : bi = 0 ∨ bi = 1 := by omega
  all_goals simp [strictBay0, strictBay1]

private lemma strictValid_b0_ne_b1 (ds : List ℕ) : strictBay0 ds ≠ strictBay1 ds := by
  intro h; have := congrArg Fin.val h; dsimp only [strictBay0, strictBay1] at this; omega

private lemma strictValid_bigM (ds : List ℕ) :
    (strictValidDiscreteMPP ds).toMPPInstance.bigM = ((ds.sum + 1 : ℕ) : ℝ) := by
  simp [strictValidDiscreteMPP]

private lemma strictValid_bayMidPos0 (ds : List ℕ) :
    (strictValidDiscreteMPP ds).toMPPInstance.bayMidPos (strictBay0 ds) = 1 := by
  simp [strictValidDiscreteMPP, strictBay0, List.getD_eq_getElem?_getD]

private lemma strictValid_bayMidPos1 (ds : List ℕ) :
    (strictValidDiscreteMPP ds).toMPPInstance.bayMidPos (strictBay1 ds) = 0 := by
  simp [strictValidDiscreteMPP, strictBay1, List.getD_eq_getElem?_getD]

private lemma strictValid_buoyancy (ds : List ℕ)
    (p : Fin ((strictValidDiscreteMPP ds).numLegs + 1))
    (b : Fin (strictValidDiscreteMPP ds).numBays) :
    (strictValidDiscreteMPP ds).toMPPInstance.buoyancy p b = 0 := by
  rcases p with ⟨pi, hpi⟩; have hpi5 : pi < 5 := hpi
  rcases b with ⟨bi, hbi⟩; have hbi2 : bi < 2 := hbi
  obtain rfl | rfl | rfl | rfl | rfl : pi = 0 ∨ pi = 1 ∨ pi = 2 ∨ pi = 3 ∨ pi = 4 := by omega
  all_goals
    (obtain rfl | rfl : bi = 0 ∨ bi = 1 := by omega) <;>
    simp [strictValidDiscreteMPP, List.getD_eq_getElem?_getD]

private lemma strictValid_maxLongCrane (ds : List ℕ)
    (p : Fin ((strictValidDiscreteMPP ds).numLegs + 1)) :
    (strictValidDiscreteMPP ds).toMPPInstance.maxLongCrane p = ((ds.sum + 1 : ℕ) : ℝ) := by
  rcases p with ⟨pi, hpi⟩; have hpi5 : pi < 5 := hpi
  obtain rfl | rfl | rfl | rfl | rfl : pi = 0 ∨ pi = 1 ∨ pi = 2 ∨ pi = 3 ∨ pi = 4 := by omega
  all_goals simp [strictValidDiscreteMPP, List.getD_eq_getElem?_getD]

private lemma strictValid_lcgLower (ds : List ℕ)
    (p : Fin ((strictValidDiscreteMPP ds).numLegs + 1)) :
    (strictValidDiscreteMPP ds).toMPPInstance.lcgLower p = 0 := by
  rcases p with ⟨pi, hpi⟩; have hpi5 : pi < 5 := hpi
  obtain rfl | rfl | rfl | rfl | rfl : pi = 0 ∨ pi = 1 ∨ pi = 2 ∨ pi = 3 ∨ pi = 4 := by omega
  all_goals simp [strictValidDiscreteMPP, List.getD_eq_getElem?_getD]

private lemma strictValid_lcgUpper (ds : List ℕ)
    (p : Fin ((strictValidDiscreteMPP ds).numLegs + 1)) :
    (strictValidDiscreteMPP ds).toMPPInstance.lcgUpper p =
      if p.1 = 1 ∨ p.1 = 2 then ((ds.sum / 2 : ℕ) : ℝ) else 0 := by
  rcases p with ⟨pi, hpi⟩; have hpi5 : pi < 5 := hpi
  obtain rfl | rfl | rfl | rfl | rfl : pi = 0 ∨ pi = 1 ∨ pi = 2 ∨ pi = 3 ∨ pi = 4 := by omega
  all_goals simp [strictValidDiscreteMPP, List.getD_eq_getElem?_getD]

private lemma strictValid_bmLower (ds : List ℕ) (b : Fin (strictValidDiscreteMPP ds).numBays) :
    (strictValidDiscreteMPP ds).toMPPInstance.bmLower b = 0 := by
  rcases b with ⟨bi, hbi⟩; have hbi2 : bi < 2 := hbi
  (obtain rfl | rfl : bi = 0 ∨ bi = 1 := by omega) <;>
    simp [strictValidDiscreteMPP, List.getD_eq_getElem?_getD]

private lemma strictValid_bmUpper (ds : List ℕ) (b : Fin (strictValidDiscreteMPP ds).numBays) :
    (strictValidDiscreteMPP ds).toMPPInstance.bmUpper b = 0 := by
  rcases b with ⟨bi, hbi⟩; have hbi2 : bi < 2 := hbi
  (obtain rfl | rfl : bi = 0 ∨ bi = 1 := by omega) <;>
    simp [strictValidDiscreteMPP, List.getD_eq_getElem?_getD]

private lemma strictValid_transport_cases (ds : List ℕ)
    (tr : Transport (strictValidDiscreteMPP ds).numLegs)
    (P : ∀ i j : ℕ, i < 5 → j < 5 → i < j → Prop)
    (h : ∀ i j (hi5 : i < 5) (hj5 : j < 5) (hij : i < j), P i j hi5 hj5 hij) :
    P tr.1.1.1 tr.1.2.1 tr.1.1.2 tr.1.2.2 tr.2 := by
  rcases tr with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩; exact h i j hi hj hij

private lemma strictValid_regDemand (ds : List ℕ)
    (tr : Transport (strictValidDiscreteMPP ds).numLegs) (l : CargoLength) :
    (strictValidDiscreteMPP ds).toMPPInstance.regDemand tr l =
      if tr.1.1.1 = 2 ∧ tr.1.2.1 = 4 ∧ l = .ft20 then 1 else 0 := by
  refine strictValid_transport_cases ds tr
    (fun i j hi5 hj5 hij ↦ (strictValidDiscreteMPP ds).toMPPInstance.regDemand
      ⟨(⟨i, hi5⟩, ⟨j, hj5⟩), hij⟩ l = if i = 2 ∧ j = 4 ∧ l = .ft20 then 1 else 0)
    fun i j hi5 hj5 hij ↦ ?_
  obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  all_goals
    (obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega) <;>
    (try omega)
  all_goals cases l <;> simp [strictValidDiscreteMPP, List.getD_eq_getElem?_getD]

private lemma strictValid_reeferDemand (ds : List ℕ)
    (tr : Transport (strictValidDiscreteMPP ds).numLegs) (l : CargoLength) :
    (strictValidDiscreteMPP ds).toMPPInstance.reeferDemand tr l =
      if tr.1.1.1 = 1 ∧ (tr.1.2.1 = 2 ∨ tr.1.2.1 = 3) ∧ l = .ft20 then ds.sum / 2 else 0 := by
  refine strictValid_transport_cases ds tr
    (fun i j hi5 hj5 hij ↦ (strictValidDiscreteMPP ds).toMPPInstance.reeferDemand
      ⟨(⟨i, hi5⟩, ⟨j, hj5⟩), hij⟩ l = if i = 1 ∧ (j = 2 ∨ j = 3) ∧ l = .ft20 then ds.sum / 2 else 0)
    fun i j hi5 hj5 hij ↦ ?_
  obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  all_goals
    (obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega) <;>
    (try omega)
  all_goals cases l <;> simp [strictValidDiscreteMPP, List.getD_eq_getElem?_getD]

private lemma strictValid_avgWeight (ds : List ℕ)
    (tr : Transport (strictValidDiscreteMPP ds).numLegs) :
    (strictValidDiscreteMPP ds).toMPPInstance.avgWeight tr =
      if tr.1.1.1 = 1 ∧ tr.1.2.1 = 3 then 1
      else if (tr.1.1.1 = 0 ∧ (tr.1.2.1 = 1 ∨ tr.1.2.1 = 2 ∨ tr.1.2.1 = 3 ∨ tr.1.2.1 = 4)) ∨
          (tr.1.1.1 = 1 ∧ tr.1.2.1 = 4) ∨ (tr.1.1.1 = 2 ∧ (tr.1.2.1 = 3 ∨ tr.1.2.1 = 4)) ∨
          (tr.1.1.1 = 3 ∧ tr.1.2.1 = 4) then ((ds.sum + 1 : ℕ) : ℝ) else 0 := by
  refine strictValid_transport_cases ds tr
    (fun i j hi5 hj5 hij ↦ (strictValidDiscreteMPP ds).toMPPInstance.avgWeight
      ⟨(⟨i, hi5⟩, ⟨j, hj5⟩), hij⟩ =
      if i = 1 ∧ j = 3 then 1
      else if (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4)) ∨
          (i = 1 ∧ j = 4) ∨ (i = 2 ∧ (j = 3 ∨ j = 4)) ∨
          (i = 3 ∧ j = 4) then ((ds.sum + 1 : ℕ) : ℝ) else 0) fun i j hi5 hj5 hij ↦ ?_
  obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  all_goals
    (obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega) <;>
    (try omega)
  all_goals simp [strictValidDiscreteMPP, List.getD_eq_getElem?_getD]

private lemma strictValid_half_cast (ds : List ℕ) (heven : ds.sum % 2 = 0) :
    ((ds.sum / 2 : ℕ) : ℝ) = (ds.sum : ℝ) / 2 := by
  have h2 : (2 : ℝ) * ((ds.sum / 2 : ℕ) : ℝ) = (ds.sum : ℝ) := by
    exact_mod_cast (by omega : 2 * (ds.sum / 2) = ds.sum)
  linarith

private lemma strictWitness_block_sums (ds : List ℕ) (mask : List Bool)
    (hml : mask.length = ds.length) (heven : ds.sum % 2 = 0)
    (hmeq : maskedSum ds mask true = maskedSum ds mask false) :
    let d := strictValidDiscreteMPP ds
    let b0 : Fin d.numBays := strictBay0 ds
    (∑ k : Fin (d.toMPPInstance.hatchCovers b0 - 1),
      d.toMPPInstance.volCap ⟨b0, k⟩ *
        boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ (sTr ds 1 2))) =
      (ds.sum : ℝ) / 2 ∧
    (∑ k : Fin (d.toMPPInstance.hatchCovers b0 - 1),
      d.toMPPInstance.volCap ⟨b0, k⟩ *
        boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ (sTr ds 1 3))) =
      (ds.sum : ℝ) / 2 := by
  intro d b0
  have hhc0 : d.toMPPInstance.hatchCovers b0 - 1 = ds.length := strictValid_hc0 ds
  have hcap0 := strictValid_volCap0 ds
  have htot := maskedSum_true_add_false' ds mask hml
  have hne13 : sTr ds 1 3 ≠ sTr ds 1 2 := mkTr_ne (by decide)
  have hbij : ∀ (side : Bool) (tr : Transport d.numLegs),
      (∀ k : Fin (d.toMPPInstance.hatchCovers b0 - 1),
        (strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr =
          (mask.getD k.1 false == side)) →
      (∑ k : Fin (d.toMPPInstance.hatchCovers b0 - 1),
        d.toMPPInstance.volCap ⟨b0, k⟩ *
          boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) =
        (ds.sum : ℝ) / 2 := by
    intro side tr htr
    have h1 :
        (∑ k : Fin (d.toMPPInstance.hatchCovers b0 - 1),
          d.toMPPInstance.volCap ⟨b0, k⟩ *
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) =
        ∑ k : Fin ds.length,
          ((if mask.getD k.1 false = side then ds[k.1] else 0 : ℕ) : ℝ) := by
      refine Finset.sum_bij (fun k _ ↦ ⟨k.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, rfl⟩) fun k _ ↦ ?_
      rw [hcap0 k, htr k]
      cases mask.getD k.1 false <;> cases side <;> simp [boolToReal_def]
    rw [h1, ← Nat.cast_sum, ← maskedSum_eq_sum_fin_side' ds mask hml side,
      show maskedSum ds mask side = ds.sum / 2 by cases side <;> omega,
      strictValid_half_cast ds heven]
  refine ⟨hbij true _ fun k ↦ ?_, hbij false _ fun k ↦ ?_⟩
  · simp only [strictWitnessPlan, sTr, strictTr, b0, strictBay0, ↓reduceIte]
    cases mask.getD k.1 false <;> rfl
  · simp only [strictWitnessPlan, sTr, strictTr, b0, strictBay0, hne13, ↓reduceIte]
    cases mask.getD k.1 false <;> rfl

private lemma strictWitness_unique_link_volume (ds : List ℕ) (mask : List Bool)
    (hvalid : 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0)
    (hml : mask.length = ds.length)
    (hmeq : maskedSum ds mask true = maskedSum ds mask false) :
    SatisfiesUniqueTemplate (strictValidDiscreteMPP ds).toMPPInstance
      (strictWitnessPlan ds mask) ∧
    SatisfiesLinkTemplate (strictValidDiscreteMPP ds).toMPPInstance
      (strictWitnessPlan ds mask) ∧
    SatisfiesVolumeTemplate (strictValidDiscreteMPP ds).toMPPInstance
      (strictWitnessPlan ds mask) := by
  let d := strictValidDiscreteMPP ds
  let inst := d.toMPPInstance
  have hs2 : 2 ≤ ds.sum := sum_pos_of_pos_entries' hvalid.1 hvalid.2.1
  have hhalf_sum : ds.sum / 2 + ds.sum / 2 = ds.sum := by omega
  have hhalf_cast := strictValid_half_cast ds hvalid.2.2
  let b0 : Fin d.numBays := strictBay0 ds
  let b1 : Fin d.numBays := strictBay1 ds
  let tr12 := sTr ds 1 2
  let tr13 := sTr ds 1 3
  let tr24 := sTr ds 2 4
  have hhc0 : inst.hatchCovers b0 - 1 = ds.length := strictValid_hc0 ds
  have hhc1 : inst.hatchCovers b1 - 1 = 1 := strictValid_hc1 ds
  have hcap0 := strictValid_volCap0 ds
  have hcap1 := strictValid_volCap1 ds
  have hb01 := strictValid_univ_bays ds
  have hne_b := strictValid_b0_ne_b1 ds
  obtain ⟨hsum_tr12, hsum_tr13⟩ := strictWitness_block_sums ds mask hml hvalid.2.2 hmeq
  have hteu_dem : ∀ t : Transport d.numLegs, (∑ l : CargoLength, CargoLength.teuVolume l *
      ((inst.regDemand t l + inst.reeferDemand t l : ℕ) : ℝ)) =
      if t.1.1.1 = 1 ∧ (t.1.2.1 = 2 ∨ t.1.2.1 = 3) then (ds.sum : ℝ) / 2
      else if t.1.1.1 = 2 ∧ t.1.2.1 = 4 then 1 else 0 := fun t ↦ by
    have huniv : (Finset.univ : Finset CargoLength) = {.ft20, .ft40} := rfl
    rw [huniv, Finset.sum_pair (show CargoLength.ft20 ≠ .ft40 by decide)]
    dsimp only [inst, d]; simp_rw [strictValid_regDemand, strictValid_reeferDemand]
    simp only [CargoLength.teuVolume_ft20, and_true, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, one_mul, CargoLength.teuVolume_ft40, reduceCtorEq, and_false, ↓reduceIte,
      add_zero, mul_zero]; rw [hhalf_cast]
    split_ifs with h1 h2
    · exfalso; omega
    · ring
    · ring
    · ring
  have hge1_of_sum : ∀ tr : Transport d.numLegs,
      (∑ k : Fin (inst.hatchCovers b0 - 1),
        inst.volCap ⟨b0, k⟩ * boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) =
        (ds.sum : ℝ) / 2 →
      1 ≤ ∑ k : Fin (inst.hatchCovers b0 - 1),
        boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr) := by
    intro tr hsum; by_contra hlt
    have hlt1 : ∑ k : Fin (inst.hatchCovers b0 - 1),
        boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr) < 1 := not_le.mp hlt
    have hz : ∀ k : Fin (inst.hatchCovers b0 - 1),
        (strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr = false := by
      intro k; by_contra hne
      have ht : (strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr = true :=
        Bool.eq_true_of_not_eq_false hne
      have hle1 : (1 : ℝ) ≤ ∑ j : Fin (inst.hatchCovers b0 - 1),
          boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, j⟩ tr) :=
        calc (1 : ℝ) = boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr) := by
              rw [ht]; simp
          _ ≤ _ := Finset.single_le_sum
              (f := fun j ↦ boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, j⟩ tr))
              (fun _ _ ↦ boolToReal_nonneg _) (Finset.mem_univ k)
      linarith
    have hsum0 : (∑ k : Fin (inst.hatchCovers b0 - 1),
        inst.volCap ⟨b0, k⟩ * boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hz k]; simp
    have hs_pos : (0 : ℝ) < (ds.sum : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- unique
    intro p hp b k
    rcases p with ⟨pi, hpi⟩
    have hpi4 : pi ≤ 3 := by dsimp only [d, strictValidDiscreteMPP] at hp; exact hp
    obtain rfl | rfl | rfl | rfl : pi = 0 ∨ pi = 1 ∨ pi = 2 ∨ pi = 3 := by omega
    · have hl0 : loadTransports d.numLegs ⟨0, hpi⟩ =
          {sTr ds 0 1, sTr ds 0 2, sTr ds 0 3, sTr ds 0 4} := by
        ext tr; rcases tr with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
        have hi5 : i < 5 := hi; have hj5 : j < 5 := hj; have hij' : i < j := hij
        simp only [mem_loadTransports_iff, sTr, strictTr, Finset.mem_insert, Finset.mem_singleton,
          Subtype.ext_iff, Prod.mk.injEq, Fin.ext_iff]; omega
      rw [hl0, sum_finset_four_distinct sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne sTr_ne]
      rcases b with ⟨bi, hbi⟩; have hbi2 : bi < 2 := hbi
      (obtain rfl | rfl : bi = 0 ∨ bi = 1 := by omega) <;> simp [strictWitnessPlan, strictTr]
    · have hl1 : loadTransports d.numLegs ⟨1, hpi⟩ =
          {sTr ds 1 2, sTr ds 1 3, sTr ds 1 4} := by
        ext tr; rcases tr with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
        have hi5 : i < 5 := hi; have hj5 : j < 5 := hj; have hij' : i < j := hij
        simp only [mem_loadTransports_iff, sTr, strictTr, Finset.mem_insert, Finset.mem_singleton,
          Subtype.ext_iff, Prod.mk.injEq, Fin.ext_iff]; omega
      rw [hl1, sum_finset_three_distinct (mkTr_ne (by decide))
        (mkTr_ne (by decide)) (mkTr_ne (by decide))]
      rcases b with ⟨bi, hbi⟩; have hbi2 : bi < 2 := hbi
      obtain rfl | rfl : bi = 0 ∨ bi = 1 := by omega
      · by_cases hm : mask[k.1]?.getD false <;> simp [strictWitnessPlan, strictTr, hm]
      · simp [strictWitnessPlan, strictTr]
    · have hl2 : loadTransports d.numLegs ⟨2, hpi⟩ = {sTr ds 2 3, sTr ds 2 4} := by
        ext tr; rcases tr with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
        have hi5 : i < 5 := hi; have hj5 : j < 5 := hj; have hij' : i < j := hij
        simp only [mem_loadTransports_iff, sTr, strictTr, Finset.mem_insert, Finset.mem_singleton,
          Subtype.ext_iff, Prod.mk.injEq, Fin.ext_iff]; omega
      rw [hl2, Finset.sum_pair (mkTr_ne (by decide))]
      rcases b with ⟨bi, hbi⟩; have hbi2 : bi < 2 := hbi
      (obtain rfl | rfl : bi = 0 ∨ bi = 1 := by omega) <;> simp [strictWitnessPlan, strictTr]
    · have hl3 : loadTransports d.numLegs ⟨3, hpi⟩ = {sTr ds 3 4} := by
        ext tr; rcases tr with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
        have hi5 : i < 5 := hi; have hj5 : j < 5 := hj; have hij' : i < j := hij
        simp only [mem_loadTransports_iff, sTr, strictTr, Finset.mem_singleton,
          Subtype.ext_iff, Prod.mk.injEq, Fin.ext_iff]; omega
      rw [hl3, Finset.sum_singleton]; rcases b with ⟨bi, hbi⟩; have hbi2 : bi < 2 := hbi
      (obtain rfl | rfl : bi = 0 ∨ bi = 1 := by omega) <;> simp [strictWitnessPlan, sTr, strictTr]
  · -- link
    intro tr; rw [strictValid_bigM, hteu_dem tr]
    rcases tr with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩; have hi5 : i < 5 := hi; have hj5 : j < 5 := hj
    obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    all_goals
      (obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega) <;>
      (try (simp only [Fin.lt_def] at hij; omega))
    all_goals
      try
        (simp only [↓reduceIte, false_and, true_and, or_self, false_or, and_false,
            and_true, show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide,
            show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
            show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide]
         exact mul_nonneg (Nat.cast_nonneg _)
           (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ boolToReal_nonneg _))
    · change (if (1 : ℕ) = 1 ∧ (2 = 2 ∨ 2 = 3) then (ds.sum : ℝ) / 2 else _) ≤ _
      simp only [true_and, true_or, ↓reduceIte, hb01, Finset.sum_pair hne_b]
      have hge1 := hge1_of_sum tr12 hsum_tr12
      have hnn1 : 0 ≤ ∑ k : Fin (inst.hatchCovers b1 - 1),
          boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, k⟩ tr12) :=
        Finset.sum_nonneg fun _ _ ↦ boolToReal_nonneg _
      have hle_s1 : (ds.sum : ℝ) / 2 ≤ ((ds.sum + 1 : ℕ) : ℝ) := by
        rw [← hhalf_cast]; exact Nat.cast_le.mpr (by omega)
      nlinarith [show (0 : ℝ) ≤ ((ds.sum + 1 : ℕ) : ℝ) by positivity]
    · change (if (1 : ℕ) = 1 ∧ (3 = 2 ∨ 3 = 3) then (ds.sum : ℝ) / 2 else _) ≤ _
      simp only [true_and, or_true, ↓reduceIte, hb01, Finset.sum_pair hne_b]
      have hge1 := hge1_of_sum tr13 hsum_tr13
      have hnn1 : 0 ≤ ∑ k : Fin (inst.hatchCovers b1 - 1),
          boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, k⟩ tr13) :=
        Finset.sum_nonneg fun _ _ ↦ boolToReal_nonneg _
      have hle_s1 : (ds.sum : ℝ) / 2 ≤ ((ds.sum + 1 : ℕ) : ℝ) := by
        rw [← hhalf_cast]; exact Nat.cast_le.mpr (by omega)
      nlinarith [show (0 : ℝ) ≤ ((ds.sum + 1 : ℕ) : ℝ) by positivity]
    · change (if (2 : ℕ) = 1 ∧ (4 = 2 ∨ 4 = 3) then _
        else if (2 : ℕ) = 2 ∧ (4 : ℕ) = 4 then 1 else 0) ≤ _
      simp only [false_and, true_and, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hb01,
        Finset.sum_pair hne_b]
      have hge1 : 1 ≤ ∑ k : Fin (inst.hatchCovers b1 - 1),
          boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, k⟩ tr24) := by
        have hk0 : 0 < inst.hatchCovers b1 - 1 := by omega
        calc (1 : ℝ) = boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, ⟨0, hk0⟩⟩ tr24) := by
              simp [strictWitnessPlan, b1, tr24, sTr, strictTr]
          _ ≤ _ := Finset.single_le_sum
              (f := fun k ↦ boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, k⟩ tr24))
              (fun _ _ ↦ boolToReal_nonneg _) (Finset.mem_univ _)
      have hnn0 : 0 ≤ ∑ k : Fin (inst.hatchCovers b0 - 1),
          boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr24) :=
        Finset.sum_nonneg fun _ _ ↦ boolToReal_nonneg _
      have hle_s1 : (1 : ℝ) ≤ ((ds.sum + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ ds.sum + 1)
      nlinarith [show (0 : ℝ) ≤ ((ds.sum + 1 : ℕ) : ℝ) by positivity]
  · -- volume
    intro p
    have hvol_lhs : (∑ tr ∈ onboardTransports (strictValidDiscreteMPP ds).numLegs p,
        ∑ l : CargoLength, CargoLength.teuVolume l *
          (((strictValidDiscreteMPP ds).toMPPInstance.regDemand tr l +
            (strictValidDiscreteMPP ds).toMPPInstance.reeferDemand tr l : ℕ) : ℝ)) =
        ∑ tr ∈ onboardTransports (strictValidDiscreteMPP ds).numLegs p,
          if tr.1.1.1 = 1 ∧ (tr.1.2.1 = 2 ∨ tr.1.2.1 = 3) then (ds.sum : ℝ) / 2
          else if tr.1.1.1 = 2 ∧ tr.1.2.1 = 4 then 1 else 0 :=
      Finset.sum_congr rfl fun tr _ ↦ hteu_dem tr
    rw [hvol_lhs]
    rcases p with ⟨pi, hpi⟩; have hpi5 : pi < 5 := hpi
    obtain rfl | rfl | rfl | rfl | rfl : pi = 0 ∨ pi = 1 ∨ pi = 2 ∨ pi = 3 ∨ pi = 4 := by omega
    · rw [strictValid_sum_o0]
      let vd := fun tr : Transport d.numLegs ↦
        if tr.1.1.1 = 1 ∧ (tr.1.2.1 = 2 ∨ tr.1.2.1 = 3) then (ds.sum : ℝ) / 2
        else if tr.1.1.1 = 2 ∧ tr.1.2.1 = 4 then 1 else 0
      have hl0 : vd (sTr ds 0 1) + vd (sTr ds 0 2) + vd (sTr ds 0 3) + vd (sTr ds 0 4) = 0 := by
        simp [vd, sTr, strictTr]
      rw [hl0]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ boolToReal_nonneg _)
    · rw [hb01, Finset.sum_pair hne_b]
      have hlhs : (∑ tr ∈ onboardTransports d.numLegs ⟨1, hpi⟩,
          if tr.1.1.1 = 1 ∧ (tr.1.2.1 = 2 ∨ tr.1.2.1 = 3) then (ds.sum : ℝ) / 2
          else if tr.1.1.1 = 2 ∧ tr.1.2.1 = 4 then 1 else 0) = (ds.sum : ℝ) := by
        rw [strictValid_sum_o1]; simp
      have hrhs0 : (∑ k : Fin (inst.hatchCovers b0 - 1), inst.volCap ⟨b0, k⟩ *
          ∑ tr ∈ onboardTransports d.numLegs ⟨1, hpi⟩,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) = (ds.sum : ℝ) := by
        have htr : ∀ k, (∑ tr ∈ onboardTransports d.numLegs ⟨1, hpi⟩,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) =
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr12) +
              boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr13) := fun k ↦ by
          rw [strictValid_sum_o1]; simp [strictWitnessPlan, b0, tr12, tr13, sTr, strictTr]
        simp_rw [htr, mul_add, Finset.sum_add_distrib]; rw [hsum_tr12, hsum_tr13]; linarith
      have hrhs1 : (∑ k : Fin (inst.hatchCovers b1 - 1), inst.volCap ⟨b1, k⟩ *
          ∑ tr ∈ onboardTransports d.numLegs ⟨1, hpi⟩,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, k⟩ tr)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [strictValid_sum_o1]; simp [strictWitnessPlan, b1, sTr, strictTr]
      rw [hlhs, hrhs0, hrhs1, add_zero]
    · rw [hb01, Finset.sum_pair hne_b]
      have hlhs : (∑ tr ∈ onboardTransports d.numLegs ⟨2, hpi⟩,
          if tr.1.1.1 = 1 ∧ (tr.1.2.1 = 2 ∨ tr.1.2.1 = 3) then (ds.sum : ℝ) / 2
          else if tr.1.1.1 = 2 ∧ tr.1.2.1 = 4 then 1 else 0) = (ds.sum : ℝ) / 2 + 1 := by
        rw [strictValid_sum_o2]; simp
      have hrhs0 : (∑ k : Fin (inst.hatchCovers b0 - 1), inst.volCap ⟨b0, k⟩ *
          ∑ tr ∈ onboardTransports d.numLegs ⟨2, hpi⟩,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) = (ds.sum : ℝ) / 2 := by
        have htr : ∀ k, (∑ tr ∈ onboardTransports d.numLegs ⟨2, hpi⟩,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) =
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr13) := fun k ↦ by
          rw [strictValid_sum_o2]; simp [strictWitnessPlan, b0, tr13, sTr, strictTr]
        simp_rw [htr]; exact hsum_tr13
      have hrhs1 : (∑ k : Fin (inst.hatchCovers b1 - 1), inst.volCap ⟨b1, k⟩ *
          ∑ tr ∈ onboardTransports d.numLegs ⟨2, hpi⟩,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, k⟩ tr)) = 1 := by
        have htr : ∀ k, (∑ tr ∈ onboardTransports d.numLegs ⟨2, hpi⟩,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, k⟩ tr)) = 1 := fun k ↦ by
          rw [strictValid_sum_o2]; simp [strictWitnessPlan, b1, sTr, strictTr]
        simp_rw [htr]; dsimp only [inst, d, b1]; simp_rw [hcap1]
        simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [hhc1, one_nsmul]
      rw [hlhs, hrhs0, hrhs1]
    · rw [hb01, Finset.sum_pair hne_b]
      have hlhs : (∑ tr ∈ onboardTransports d.numLegs ⟨3, hpi⟩,
          if tr.1.1.1 = 1 ∧ (tr.1.2.1 = 2 ∨ tr.1.2.1 = 3) then (ds.sum : ℝ) / 2
          else if tr.1.1.1 = 2 ∧ tr.1.2.1 = 4 then 1 else 0) = 1 := by
        rw [strictValid_sum_o3]; simp
      have hrhs0 : (∑ k : Fin (inst.hatchCovers b0 - 1), inst.volCap ⟨b0, k⟩ *
          ∑ tr ∈ onboardTransports d.numLegs ⟨3, hpi⟩,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [strictValid_sum_o3]; simp [strictWitnessPlan, b0, sTr, strictTr]
      have hrhs1 : (∑ k : Fin (inst.hatchCovers b1 - 1), inst.volCap ⟨b1, k⟩ *
          ∑ tr ∈ onboardTransports d.numLegs ⟨3, hpi⟩,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, k⟩ tr)) = 1 := by
        have htr : ∀ k, (∑ tr ∈ onboardTransports d.numLegs ⟨3, hpi⟩,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, k⟩ tr)) = 1 := fun k ↦ by
          rw [strictValid_sum_o3]; simp [strictWitnessPlan, b1, sTr, strictTr]
        simp_rw [htr]; dsimp only [inst, d, b1]; simp_rw [hcap1]
        simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [hhc1, one_nsmul]
      rw [hlhs, hrhs0, hrhs1, zero_add]
    · have ho4 : onboardTransports d.numLegs ⟨4, hpi⟩ = ∅ := by
        ext tr; rcases tr with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
        have hi5 : i < 5 := hi; have hj5 : j < 5 := hj
        simp only [mem_onboardTransports_iff, Finset.notMem_empty, iff_false, not_and,
          Fin.le_def, Fin.lt_def]
        omega
      rw [ho4]; simp only [Finset.sum_empty, mul_zero, Finset.sum_const_zero, le_refl]

private lemma strictWitness_reefer_weight (ds : List ℕ) (mask : List Bool)
    (heven : ds.sum % 2 = 0) (hml : mask.length = ds.length)
    (hmeq : maskedSum ds mask true = maskedSum ds mask false) :
    SatisfiesReeferTemplate (strictValidDiscreteMPP ds).toMPPInstance
      (strictWitnessPlan ds mask) ∧
    SatisfiesWeightTemplate (strictValidDiscreteMPP ds).toMPPInstance
      (strictWitnessPlan ds mask) := by
  let d := strictValidDiscreteMPP ds
  let inst := d.toMPPInstance
  have hhalf_sum : ds.sum / 2 + ds.sum / 2 = ds.sum := by omega
  have hhalf_cast := strictValid_half_cast ds heven
  let b0 : Fin d.numBays := strictBay0 ds
  let b1 : Fin d.numBays := strictBay1 ds
  have hcap0 := strictValid_volCap0 ds
  have hrcap0 := strictValid_reeferCap0 ds
  have hrcap1 := strictValid_reeferCap1 ds
  have hb01 := strictValid_univ_bays ds
  have hne_b := strictValid_b0_ne_b1 ds
  have huniv : (Finset.univ : Finset CargoLength) = {.ft20, .ft40} := rfl
  have hpair : CargoLength.ft20 ≠ .ft40 := by decide
  obtain ⟨hsum_tr12, hsum_tr13⟩ := strictWitness_block_sums ds mask hml heven hmeq
  refine ⟨?_, ?_⟩
  · -- reefer
    intro p
    have hrhs1 : (∑ k : Fin (inst.hatchCovers b1 - 1), inst.reeferCap ⟨b1, k⟩ *
        ∑ tr ∈ onboardTransports d.numLegs p,
          boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, k⟩ tr)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hrcap1 k, zero_mul]
    rw [hb01, Finset.sum_pair hne_b, hrhs1, add_zero]
    rcases p with ⟨pi, hpi⟩; have hpi5 : pi < 5 := hpi
    obtain rfl | rfl | rfl | rfl | rfl : pi = 0 ∨ pi = 1 ∨ pi = 2 ∨ pi = 3 ∨ pi = 4 := by omega
    · rw [strictValid_sum_o0]; simp only [huniv, Finset.sum_pair hpair]
      let rd := fun t ↦ (inst.reeferDemand t .ft20 : ℝ) + (inst.reeferDemand t .ft40 : ℝ)
      have hl0 : rd (sTr ds 0 1) + rd (sTr ds 0 2) + rd (sTr ds 0 3) + rd (sTr ds 0 4) = 0 := by
        dsimp only [rd, inst, d]; simp [sTr, strictTr, strictValidDiscreteMPP]
      rw [hl0]; exact Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ boolToReal_nonneg _)
    · have hlhs : (∑ tr ∈ onboardTransports d.numLegs ⟨1, hpi⟩,
          ∑ l : CargoLength, (inst.reeferDemand tr l : ℝ)) = (ds.sum : ℝ) := by
        rw [strictValid_sum_o1]; simp only [huniv, Finset.sum_pair hpair]; dsimp only [inst, d]
        simp only [strictValid_reeferDemand]
        have hcast : ((ds.sum / 2 + ds.sum / 2 : ℕ) : ℝ) = (ds.sum : ℝ) := by
          exact_mod_cast hhalf_sum
        simp [-Nat.cast_list_sum]; linarith
      have hrhs0 : (∑ k : Fin (inst.hatchCovers b0 - 1), inst.reeferCap ⟨b0, k⟩ *
          ∑ tr ∈ onboardTransports d.numLegs ⟨1, hpi⟩,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) = (ds.sum : ℝ) := by
        have htr : ∀ k, (∑ tr ∈ onboardTransports d.numLegs ⟨1, hpi⟩,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) =
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩
              (strictTr ds 1 2 (by decide) (by decide) (by decide))) +
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩
              (strictTr ds 1 3 (by decide) (by decide) (by decide))) := fun k ↦ by
          rw [strictValid_sum_o1]; simp [strictWitnessPlan, b0, strictTr]
        simp_rw [htr, mul_add, Finset.sum_add_distrib]
        simp only [inst, d, b0, hrcap0, ← hcap0]; linarith
      rw [hlhs, hrhs0]
    · have hlhs : (∑ tr ∈ onboardTransports d.numLegs ⟨2, hpi⟩,
          ∑ l : CargoLength, (inst.reeferDemand tr l : ℝ)) = (ds.sum : ℝ) / 2 := by
        rw [strictValid_sum_o2]; simp only [huniv, Finset.sum_pair hpair]; dsimp only [inst, d]
        simp [sTr, strictTr, strictValidDiscreteMPP, -Nat.cast_list_sum]; linarith [hhalf_cast]
      have hrhs0 : (∑ k : Fin (inst.hatchCovers b0 - 1), inst.reeferCap ⟨b0, k⟩ *
          ∑ tr ∈ onboardTransports d.numLegs ⟨2, hpi⟩,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) =
          (ds.sum : ℝ) / 2 := by
        have htr : ∀ k, (∑ tr ∈ onboardTransports d.numLegs ⟨2, hpi⟩,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) =
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩
              (strictTr ds 1 3 (by decide) (by decide) (by decide))) := fun k ↦ by
          rw [strictValid_sum_o2]; simp [strictWitnessPlan, b0, strictTr]
        simp_rw [htr]; rw [← hsum_tr13]; congr 1
      rw [hlhs, hrhs0]
    · rw [strictValid_sum_o3]; simp only [huniv, Finset.sum_pair hpair]
      let rd := fun t ↦ (inst.reeferDemand t .ft20 : ℝ) + (inst.reeferDemand t .ft40 : ℝ)
      have hl3 : rd (sTr ds 0 4) + rd (sTr ds 1 4) + rd (sTr ds 2 4) + rd (sTr ds 3 4) = 0 := by
        dsimp only [rd, inst, d]; simp [sTr, strictTr, strictValidDiscreteMPP]
      rw [hl3]; exact Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ boolToReal_nonneg _)
    · have ho4 : onboardTransports d.numLegs ⟨4, hpi⟩ = ∅ := by
        ext tr; rcases tr with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
        have hi5 : i < 5 := hi; have hj5 : j < 5 := hj
        simp only [mem_onboardTransports_iff, Finset.notMem_empty, iff_false, not_and,
          Fin.le_def, Fin.lt_def]
        omega
      rw [ho4]; simp only [Finset.sum_empty, mul_zero, Finset.sum_const_zero, le_refl]
  · -- weight
    intro p
    have hwcap0 := strictValid_weightCap0 ds
    have hwcap1 := strictValid_weightCap1 ds
    have hhc1 : inst.hatchCovers b1 - 1 = 1 := strictValid_hc1 ds
    have hnn_rhs : ∀ (b : Fin d.numBays), 0 ≤ ∑ k : Fin (inst.hatchCovers b - 1),
        inst.weightCap ⟨b, k⟩ * ∑ tr ∈ onboardTransports d.numLegs p,
          boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b, k⟩ tr) := fun b ↦
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ boolToReal_nonneg _)
    have hrhs_b0_ge13 : (∑ k : Fin (inst.hatchCovers b0 - 1),
        inst.weightCap ⟨b0, k⟩ * boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩
          (strictTr ds 1 3 (by decide) (by decide) (by decide)))) = (ds.sum : ℝ) / 2 := by
      rw [← hsum_tr13]; congr 1
    have hrhs_b1_24 : (∑ k : Fin (inst.hatchCovers b1 - 1),
        inst.weightCap ⟨b1, k⟩ * boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, k⟩
          (strictTr ds 2 4 (by decide) (by decide) (by decide)))) = ((ds.sum + 1 : ℕ) : ℝ) := by
      have h1 : ∀ k : Fin (inst.hatchCovers b1 - 1), inst.weightCap ⟨b1, k⟩ *
          boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, k⟩
            (strictTr ds 2 4 (by decide) (by decide) (by decide))) = ((ds.sum + 1 : ℕ) : ℝ) := by
        intro k; dsimp only [inst, b1]; rw [hwcap1 k]
        simp [strictWitnessPlan, strictBay1, strictTr]
      simp_rw [h1, Finset.sum_const, Finset.card_fin, hhc1, one_nsmul]
    rw [hb01, Finset.sum_pair hne_b]
    rcases p with ⟨pi, hpi⟩; have hpi5 : pi < 5 := hpi
    obtain rfl | rfl | rfl | rfl | rfl : pi = 0 ∨ pi = 1 ∨ pi = 2 ∨ pi = 3 ∨ pi = 4 := by omega
    · rw [strictValid_sum_o0]; simp only [huniv, Finset.sum_pair hpair]
      let wd := fun t ↦ inst.avgWeight t *
        (((inst.regDemand t .ft20 + inst.reeferDemand t .ft20 : ℕ) : ℝ) +
         ((inst.regDemand t .ft40 + inst.reeferDemand t .ft40 : ℕ) : ℝ))
      have hl0 : wd (sTr ds 0 1) + wd (sTr ds 0 2) + wd (sTr ds 0 3) + wd (sTr ds 0 4) = 0 := by
        dsimp only [wd, inst, d]; simp [sTr, strictTr, strictValidDiscreteMPP]
      rw [hl0]; exact add_nonneg
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ boolToReal_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ boolToReal_nonneg _))
    · have hlhs : (∑ tr ∈ onboardTransports d.numLegs ⟨1, hpi⟩, inst.avgWeight tr *
          ∑ l : CargoLength, ((inst.regDemand tr l + inst.reeferDemand tr l : ℕ) : ℝ)) =
          (ds.sum : ℝ) / 2 := by
        rw [strictValid_sum_o1]; simp only [huniv, Finset.sum_pair hpair]; dsimp only [inst, d]
        simp [sTr, strictTr, strictValidDiscreteMPP, -Nat.cast_list_sum]
        linarith [hhalf_cast]
      have hb0_ge : (ds.sum : ℝ) / 2 ≤ ∑ k : Fin (inst.hatchCovers b0 - 1),
          inst.weightCap ⟨b0, k⟩ * ∑ tr ∈ onboardTransports d.numLegs ⟨1, hpi⟩,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr) := by
        rw [← hrhs_b0_ge13]
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [strictValid_sum_o1]; simp [strictWitnessPlan, b0, strictTr, boolToReal_nonneg]
      linarith [hnn_rhs b1]
    · have hlhs : (∑ tr ∈ onboardTransports d.numLegs ⟨2, hpi⟩, inst.avgWeight tr *
          ∑ l : CargoLength, ((inst.regDemand tr l + inst.reeferDemand tr l : ℕ) : ℝ)) =
          (ds.sum : ℝ) / 2 + ((ds.sum + 1 : ℕ) : ℝ) := by
        rw [strictValid_sum_o2]; simp only [huniv, Finset.sum_pair hpair]; dsimp only [inst, d]
        simp [sTr, strictTr, strictValidDiscreteMPP, -Nat.cast_list_sum]
        linarith [hhalf_cast]
      have hb0_eq : (∑ k : Fin (inst.hatchCovers b0 - 1), inst.weightCap ⟨b0, k⟩ *
          ∑ tr ∈ onboardTransports d.numLegs ⟨2, hpi⟩,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) = (ds.sum : ℝ) / 2 := by
        have htr : ∀ k, (∑ tr ∈ onboardTransports d.numLegs ⟨2, hpi⟩,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) =
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩
              (strictTr ds 1 3 (by decide) (by decide) (by decide))) := fun k ↦ by
          rw [strictValid_sum_o2]; simp [strictWitnessPlan, b0, strictTr]
        simp_rw [htr]; exact hrhs_b0_ge13
      have hb1_eq : (∑ k : Fin (inst.hatchCovers b1 - 1), inst.weightCap ⟨b1, k⟩ *
          ∑ tr ∈ onboardTransports d.numLegs ⟨2, hpi⟩,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, k⟩ tr)) =
          ((ds.sum + 1 : ℕ) : ℝ) := by
        have htr : ∀ k, (∑ tr ∈ onboardTransports d.numLegs ⟨2, hpi⟩,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, k⟩ tr)) =
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, k⟩
              (strictTr ds 2 4 (by decide) (by decide) (by decide))) := fun k ↦ by
          rw [strictValid_sum_o2]; simp [strictWitnessPlan, b1, strictTr]
        simp_rw [htr]; exact hrhs_b1_24
      linarith
    · have hlhs : (∑ tr ∈ onboardTransports d.numLegs ⟨3, hpi⟩, inst.avgWeight tr *
          ∑ l : CargoLength, ((inst.regDemand tr l + inst.reeferDemand tr l : ℕ) : ℝ)) =
          ((ds.sum + 1 : ℕ) : ℝ) := by
        rw [strictValid_sum_o3]; simp only [huniv, Finset.sum_pair hpair]; dsimp only [inst, d]
        simp [sTr, strictTr, strictValidDiscreteMPP, -Nat.cast_list_sum]
      have hb1_eq : (∑ k : Fin (inst.hatchCovers b1 - 1), inst.weightCap ⟨b1, k⟩ *
          ∑ tr ∈ onboardTransports d.numLegs ⟨3, hpi⟩,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, k⟩ tr)) =
          ((ds.sum + 1 : ℕ) : ℝ) := by
        have htr : ∀ k, (∑ tr ∈ onboardTransports d.numLegs ⟨3, hpi⟩,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, k⟩ tr)) =
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, k⟩
              (strictTr ds 2 4 (by decide) (by decide) (by decide))) := fun k ↦ by
          rw [strictValid_sum_o3]; simp [strictWitnessPlan, b1, strictTr]
        simp_rw [htr]; exact hrhs_b1_24
      linarith [hnn_rhs b0]
    · have ho4 : onboardTransports d.numLegs ⟨4, hpi⟩ = ∅ := by
        ext tr; rcases tr with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
        have hi5 : i < 5 := hi; have hj5 : j < 5 := hj
        simp only [mem_onboardTransports_iff, Finset.notMem_empty, iff_false, not_and,
          Fin.le_def, Fin.lt_def]
        omega
      rw [ho4]; simp only [Finset.sum_empty, mul_zero, Finset.sum_const_zero]; norm_num

private lemma strictWitness_makespan_trim_bending_irred (ds : List ℕ) (mask : List Bool)
    (hvalid : 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0)
    (hml : mask.length = ds.length) (hmeq : maskedSum ds mask true = maskedSum ds mask false) :
    SatisfiesMakespanTemplate (strictValidDiscreteMPP ds).toMPPInstance
      (strictWitnessPlan ds mask) ∧
    SatisfiesTrimTemplate (strictValidDiscreteMPP ds).toMPPInstance
      (strictWitnessPlan ds mask) ∧
    SatisfiesBendingTemplate (strictValidDiscreteMPP ds).toMPPInstance
      (strictWitnessPlan ds mask) ∧
    ∀ tr : Transport (strictValidDiscreteMPP ds).numLegs,
      (∀ l : CargoLength,
        (strictValidDiscreteMPP ds).toMPPInstance.regDemand tr l +
        (strictValidDiscreteMPP ds).toMPPInstance.reeferDemand tr l = 0) →
      ∀ bk, (strictWitnessPlan ds mask).useBlock bk tr = false := by
  let d := strictValidDiscreteMPP ds
  let inst := d.toMPPInstance
  let b0 : Fin d.numBays := strictBay0 ds
  let b1 : Fin d.numBays := strictBay1 ds
  have hhc0 : inst.hatchCovers b0 - 1 = ds.length := strictValid_hc0 ds
  have hhc1 : inst.hatchCovers b1 - 1 = 1 := strictValid_hc1 ds
  have hcap0 := strictValid_volCap0 ds
  have hcap1 := strictValid_volCap1 ds
  have hb01 := strictValid_univ_bays ds
  have hne_b := strictValid_b0_ne_b1 ds
  obtain ⟨_, hsum_tr13⟩ := strictWitness_block_sums ds mask hml hvalid.2.2 hmeq
  have hhalf_cast := strictValid_half_cast ds hvalid.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- makespan
    intro p hp1 hp2 bp hbp
    have hbp_eq : bp = (b0, b1) := by
      rcases bp with ⟨⟨ui, hui⟩, ⟨vi, hvi⟩⟩
      have hui2 : ui < 2 := hui; have hvi2 : vi < 2 := hvi
      simp only [mem_adjacentBayPairs_iff] at hbp
      obtain rfl | rfl : ui = 0 ∨ ui = 1 := by omega
      all_goals (obtain rfl | rfl : vi = 0 ∨ vi = 1 := by omega)
      all_goals simp at hbp
      rfl
    subst hbp_eq
    have hp1' : 1 ≤ p.1 := hp1
    have hp2' : p.1 ≤ 3 := by dsimp only [d, strictValidDiscreteMPP] at hp2; exact hp2
    have hmax : ((ds.sum + 1 : ℕ) : ℝ) ≤ inst.maxCraneMakespan p := by
      rw [← strictValid_maxLongCrane ds p]; exact inst.maxLongCrane_le_maxCraneMakespan p
    have hb0_le :
        (∑ k : Fin (inst.hatchCovers b0 - 1), ∑ tr ∈ moveTransports d.numLegs p,
          inst.estCraneOps ⟨b0, k⟩ *
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) ≤ (ds.sum : ℝ) := by
      have hk_le : ∀ k : Fin (inst.hatchCovers b0 - 1),
          (∑ tr ∈ moveTransports d.numLegs p,
            inst.estCraneOps ⟨b0, k⟩ *
              boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) ≤
          (ds[k.1]'(by omega) : ℝ) := by
        intro k
        have hO_le : inst.estCraneOps ⟨b0, k⟩ ≤ (ds[k.1]'(by omega) : ℝ) := by
          rw [MPPInstance.estCraneOps_def, hcap0 k]
          have hnn : (0 : ℝ) ≤ (ds[k.1]'(by omega) : ℝ) := Nat.cast_nonneg _
          norm_num at *; linarith
        have hsum_le : ∑ tr ∈ moveTransports d.numLegs p,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr) ≤ 1 := by
          rcases p with ⟨pi, hpi⟩; dsimp only at hp1' hp2'
          obtain rfl | rfl | rfl : pi = 1 ∨ pi = 2 ∨ pi = 3 := by omega
          · rw [strictValid_sum_m1]; simp [strictWitnessPlan, b0, sTr, strictTr, boolToReal_def]
            split_ifs <;> simp_all
          · rw [strictValid_sum_m2]; simp [strictWitnessPlan, b0, sTr, strictTr, boolToReal_def]
            split_ifs <;> simp_all
          · rw [strictValid_sum_m3]; simp [strictWitnessPlan, b0, sTr, strictTr, boolToReal_def]
            split_ifs <;> simp_all
        rw [← Finset.mul_sum]
        have hO_nn : 0 ≤ inst.estCraneOps ⟨b0, k⟩ := by
          rw [MPPInstance.estCraneOps_def, hcap0 k]; positivity
        exact (mul_le_of_le_one_right hO_nn hsum_le).trans hO_le
      have hsum_ds :
          (∑ k : Fin (inst.hatchCovers b0 - 1), (ds[k.1]'(by omega) : ℝ)) = (ds.sum : ℝ) := by
        have h1 : (∑ k : Fin (inst.hatchCovers b0 - 1), (ds[k.1]'(by omega) : ℝ)) =
            ∑ k : Fin ds.length, (ds[k.1] : ℝ) :=
          Finset.sum_bij (fun k _ ↦ ⟨k.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
        rw [h1, ← Nat.cast_sum, sum_fin_getElem']
      exact (Finset.sum_le_sum fun k _ ↦ hk_le k).trans hsum_ds.le
    have hb1_le :
        (∑ k : Fin (inst.hatchCovers b1 - 1), ∑ tr ∈ moveTransports d.numLegs p,
          inst.estCraneOps ⟨b1, k⟩ *
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, k⟩ tr)) ≤ 1 := by
      have hk_le : ∀ k : Fin (inst.hatchCovers b1 - 1),
          (∑ tr ∈ moveTransports d.numLegs p,
            inst.estCraneOps ⟨b1, k⟩ *
              boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, k⟩ tr)) ≤ 1 := by
        intro k
        have hO_le : inst.estCraneOps ⟨b1, k⟩ ≤ 1 := by
          rw [MPPInstance.estCraneOps_def, hcap1 k]; norm_num
        have hO_nn : 0 ≤ inst.estCraneOps ⟨b1, k⟩ := by
          rw [MPPInstance.estCraneOps_def, hcap1 k]; norm_num
        have hsum_le : ∑ tr ∈ moveTransports d.numLegs p,
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b1, k⟩ tr) ≤ 1 := by
          rcases p with ⟨pi, hpi⟩; dsimp only at hp1' hp2'
          obtain rfl | rfl | rfl : pi = 1 ∨ pi = 2 ∨ pi = 3 := by omega
          · rw [strictValid_sum_m1]; simp [strictWitnessPlan, b1, sTr, strictTr]
          · rw [strictValid_sum_m2]; simp [strictWitnessPlan, b1, sTr, strictTr]
          · rw [strictValid_sum_m3]; simp [strictWitnessPlan, b1, sTr, strictTr]
        rw [← Finset.mul_sum]; exact (mul_le_of_le_one_right hO_nn hsum_le).trans hO_le
      calc _ ≤ ∑ _k : Fin (inst.hatchCovers b1 - 1), (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hk_le k
        _ = 1 := by simp [hhc1]
    have hs1_cast : ((ds.sum + 1 : ℕ) : ℝ) = (ds.sum : ℝ) + 1 := Nat.cast_succ ds.sum
    dsimp only; linarith
  · -- trim
    intro p _
    rw [hb01, Finset.sum_pair hne_b, strictValid_bayMidPos0, strictValid_bayMidPos1,
      one_mul, zero_mul, add_zero]
    rcases p with ⟨pi, hpi⟩; have hpi5 : pi < 5 := hpi
    obtain rfl | rfl | rfl | rfl | rfl : pi = 0 ∨ pi = 1 ∨ pi = 2 ∨ pi = 3 ∨ pi = 4 := by omega
    · have hz : (∑ k : Fin (inst.hatchCovers b0 - 1), ∑ tr ∈ onboardTransports d.numLegs ⟨0, hpi⟩,
          inst.avgWeight tr * inst.volCap ⟨b0, k⟩ *
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [strictValid_sum_o0]; simp [strictWitnessPlan, b0, strictTr]
      rw [hz]; simp_rw [strictValid_lcgLower, strictValid_lcgUpper]; norm_num
    · have hsum1 : (∑ k : Fin (inst.hatchCovers b0 - 1),
          ∑ tr ∈ onboardTransports d.numLegs ⟨1, hpi⟩,
            inst.avgWeight tr * inst.volCap ⟨b0, k⟩ *
              boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) =
          (ds.sum : ℝ) / 2 := by
        have ht : ∀ k, (∑ tr ∈ onboardTransports d.numLegs ⟨1, hpi⟩,
            inst.avgWeight tr * inst.volCap ⟨b0, k⟩ *
              boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) =
            inst.volCap ⟨b0, k⟩ * boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩
              (strictTr ds 1 3 (by decide) (by decide) (by decide))) := fun k ↦ by
          rw [strictValid_sum_o1]
          simp only [strictWitnessPlan, b0, strictBay0, strictTr, ↓reduceIte]
          dsimp only [inst, d]; simp_rw [strictValid_avgWeight]; simp
        simp_rw [ht]; exact hsum_tr13
      rw [hsum1]; simp_rw [strictValid_lcgLower, strictValid_lcgUpper]
      simp only [true_or, ↓reduceIte, hhalf_cast]; constructor <;> linarith
    · have hsum2 : (∑ k : Fin (inst.hatchCovers b0 - 1),
          ∑ tr ∈ onboardTransports d.numLegs ⟨2, hpi⟩,
            inst.avgWeight tr * inst.volCap ⟨b0, k⟩ *
              boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) =
          (ds.sum : ℝ) / 2 := by
        have ht : ∀ k, (∑ tr ∈ onboardTransports d.numLegs ⟨2, hpi⟩,
            inst.avgWeight tr * inst.volCap ⟨b0, k⟩ *
              boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) =
            inst.volCap ⟨b0, k⟩ * boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩
              (strictTr ds 1 3 (by decide) (by decide) (by decide))) := fun k ↦ by
          rw [strictValid_sum_o2]
          simp only [strictWitnessPlan, b0, strictBay0, strictTr, ↓reduceIte]
          dsimp only [inst, d]; simp_rw [strictValid_avgWeight]; simp
        simp_rw [ht]; exact hsum_tr13
      rw [hsum2]; simp_rw [strictValid_lcgLower, strictValid_lcgUpper]
      simp only [or_true, ↓reduceIte, hhalf_cast]; constructor <;> linarith
    · have hz : (∑ k : Fin (inst.hatchCovers b0 - 1), ∑ tr ∈ onboardTransports d.numLegs ⟨3, hpi⟩,
          inst.avgWeight tr * inst.volCap ⟨b0, k⟩ *
            boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b0, k⟩ tr)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [strictValid_sum_o3]; simp [strictWitnessPlan, b0, strictTr]
      rw [hz]; simp_rw [strictValid_lcgLower, strictValid_lcgUpper]; norm_num
    · have ho4 : onboardTransports d.numLegs ⟨4, hpi⟩ = ∅ := by
        ext tr; rcases tr with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
        have hi5 : i < 5 := hi; have hj5 : j < 5 := hj
        simp only [mem_onboardTransports_iff, Finset.notMem_empty, iff_false, not_and,
          Fin.le_def, Fin.lt_def]
        omega
      rw [ho4]; simp_rw [strictValid_lcgLower, strictValid_lcgUpper]; norm_num
  · -- bending
    intro p _ b
    have hsum_b : ∀ b' ∈ foreBays d.numBays b,
        (inst.longDist b' b *
          ((∑ k : Fin (inst.hatchCovers b' - 1), ∑ tr ∈ onboardTransports d.numLegs p,
            inst.avgWeight tr * inst.volCap ⟨b', k⟩ *
              boolToReal ((strictWitnessPlan ds mask).useBlock ⟨b', k⟩ tr)) -
            inst.buoyancy p b')) = 0 := by
      intro b' _
      have hld : inst.longDist b' b = 0 := by
        rcases b' with ⟨bi, hbi⟩; have hbi2 : bi < 2 := hbi
        rcases b with ⟨bj, hbj⟩; have hbj2 : bj < 2 := hbj
        obtain rfl | rfl : bi = 0 ∨ bi = 1 := by omega
        all_goals (obtain rfl | rfl : bj = 0 ∨ bj = 1 := by omega) <;>
          simp [inst, d, strictValidDiscreteMPP, List.getD_eq_getElem?_getD]
      rw [hld, zero_mul]
    rw [Finset.sum_eq_zero hsum_b]; simp_rw [strictValid_bmLower, strictValid_bmUpper]; norm_num
  · -- irredundant
    intro tr hz bk
    have h0 := hz .ft20
    have hs2 : 2 ≤ ds.sum := sum_pos_of_pos_entries' hvalid.1 hvalid.2.1
    by_cases h12 : tr.1.1.1 = 1 ∧ tr.1.2.1 = 2
    · simp_rw [strictValid_reeferDemand] at h0; simp [h12.1, h12.2] at h0; omega
    · by_cases h13 : tr.1.1.1 = 1 ∧ tr.1.2.1 = 3
      · simp_rw [strictValid_reeferDemand] at h0; simp [h13.1, h13.2] at h0; omega
      · by_cases h24 : tr.1.1.1 = 2 ∧ tr.1.2.1 = 4
        · simp_rw [strictValid_regDemand] at h0; simp [h24.1, h24.2] at h0
        · dsimp only [strictWitnessPlan]
          split_ifs with hb0 ht12 ht13
          · subst ht12; exact (h12 ⟨rfl, rfl⟩).elim
          · subst ht13; exact (h13 ⟨rfl, rfl⟩).elim
          · rfl
          · simp only [decide_eq_false_iff_not]; intro ht24; subst ht24; exact h24 ⟨rfl, rfl⟩

private lemma strictReduction_sound_valid (ds : List ℕ)
    (hvalid : 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0)
    (hmem : ds ∈ posPartitionLanguage) :
    strictValidDiscreteMPP ds ∈ irredundantTemplateFeasibleLanguage := by
  rw [mem_irredundantTemplateFeasibleLanguage_iff]
  rcases (mem_posPartitionLanguage_iff ds).mp hmem with ⟨_, _, hpart⟩
  rcases (mem_partitionLanguage_iff ds).mp hpart with ⟨mask, hml, hmeq⟩
  obtain ⟨huniq, hlink, hvol⟩ := strictWitness_unique_link_volume ds mask hvalid hml hmeq
  obtain ⟨hrf, hwt⟩ := strictWitness_reefer_weight ds mask hvalid.2.2 hml hmeq
  obtain ⟨hmk, htr, hbd, hirr⟩ := strictWitness_makespan_trim_bending_irred ds mask hvalid hml hmeq
  exact ⟨strictWitnessPlan ds mask, ⟨huniq, hlink, hvol, hrf, hwt, hmk, htr, hbd⟩, hirr⟩

private lemma strictReduction_complete_valid (ds : List ℕ)
    (hvalid : 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0)
    (hmem : strictValidDiscreteMPP ds ∈ templateFeasibleLanguage) :
    ds ∈ posPartitionLanguage := by
  set s := ds.sum; let d := strictValidDiscreteMPP ds; let inst := d.toMPPInstance
  have hs2 : 2 ≤ s := sum_pos_of_pos_entries' hvalid.1 hvalid.2.1
  have hhalf_sum : s / 2 + s / 2 = s := by omega
  have hhalf_cast := strictValid_half_cast ds hvalid.2.2
  let b0 : Fin d.numBays := strictBay0 ds; let b1 : Fin d.numBays := strictBay1 ds
  let p1 : Fin (d.numLegs + 1) := ⟨1, by dsimp only [d, strictValidDiscreteMPP]; decide⟩
  let p2 : Fin (d.numLegs + 1) := ⟨2, by dsimp only [d, strictValidDiscreteMPP]; decide⟩
  let tr02 := sTr ds 0 2; let tr03 := sTr ds 0 3; let tr04 := sTr ds 0 4
  let tr12 := sTr ds 1 2; let tr13 := sTr ds 1 3; let tr14 := sTr ds 1 4
  let tr23 := sTr ds 2 3; let tr24 := sTr ds 2 4
  have hhc0 : inst.hatchCovers b0 - 1 = ds.length := strictValid_hc0 ds
  have hcap0 := strictValid_volCap0 ds; have hrcap0 := strictValid_reeferCap0 ds
  have hrcap1 := strictValid_reeferCap1 ds
  have hb01 := strictValid_univ_bays ds; have hne_b := strictValid_b0_ne_b1 ds
  have huniv : (Finset.univ : Finset CargoLength) = {.ft20, .ft40} := rfl
  have hpair : CargoLength.ft20 ≠ .ft40 := by decide
  have hload1 : loadTransports d.numLegs p1 = {tr12, tr13, tr14} := by
    dsimp only [d]; ext tr; rcases tr with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
    have hi5 : i < 5 := hi; have hj5 : j < 5 := hj; have hij' : i < j := hij
    simp only [mem_loadTransports_iff, p1, tr12, tr13, tr14, sTr, strictTr, Finset.mem_insert,
      Finset.mem_singleton, Subtype.ext_iff, Prod.mk.injEq, Fin.ext_iff]
    change i = 1 ↔ i = 1 ∧ j = 2 ∨ i = 1 ∧ j = 3 ∨ i = 1 ∧ j = 4
    omega
  have hload2 : loadTransports d.numLegs p2 = {tr23, tr24} := by
    dsimp only [d]; ext tr; rcases tr with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
    have hi5 : i < 5 := hi; have hj5 : j < 5 := hj; have hij' : i < j := hij
    simp only [mem_loadTransports_iff, p2, tr23, tr24, sTr, strictTr, Finset.mem_insert,
      Finset.mem_singleton, Subtype.ext_iff, Prod.mk.injEq, Fin.ext_iff]
    change i = 2 ↔ i = 2 ∧ j = 3 ∨ i = 2 ∧ j = 4
    omega
  rw [mem_templateFeasibleLanguage_iff] at hmem
  rcases hmem with ⟨sol, ⟨huniq, _, _, hreefer, _, _, htrim, _⟩⟩
  have hnn_dem : ∀ tr, 0 ≤ ∑ l : CargoLength,
      (inst.regDemand tr l + inst.reeferDemand tr l) := fun _ ↦ Nat.zero_le _
  have hp1_lp : p1 ∈ inst.loadPorts := by
    rw [MPPInstance.mem_loadPorts_iff]
    refine ⟨by dsimp only [p1]; omega, by dsimp only [p1, d, strictValidDiscreteMPP]; omega, ?_⟩
    rw [hload1, sum_finset_three_distinct
      (mkTr_ne (show (1 : ℕ) ≠ 1 ∨ (2 : ℕ) ≠ 3 by omega))
      (mkTr_ne (show (1 : ℕ) ≠ 1 ∨ (2 : ℕ) ≠ 4 by omega))
      (mkTr_ne (show (1 : ℕ) ≠ 1 ∨ (3 : ℕ) ≠ 4 by omega))]
    have hr12 : (∑ l : CargoLength, (inst.regDemand tr12 l + inst.reeferDemand tr12 l)) =
        ds.sum / 2 := by
      rw [huniv, Finset.sum_pair hpair]; dsimp only [inst, d, tr12, sTr, strictTr]
      simp_rw [strictValid_regDemand, strictValid_reeferDemand]; simp
    dsimp only [tr12, sTr, strictTr] at hr12; have := hnn_dem tr13; have := hnn_dem tr14; omega
  have hdisj : ∀ k : Fin (inst.hatchCovers b0 - 1),
      (if sol.useBlock ⟨b0, k⟩ tr12 then (1 : ℝ) else 0) +
        (if sol.useBlock ⟨b0, k⟩ tr13 then (1 : ℝ) else 0) ≤ 1 := by
    intro k
    have hu := huniq p1 (by dsimp only [p1, d, strictValidDiscreteMPP]; decide) b0 k
    rw [hload1, sum_finset_three_distinct
      (mkTr_ne (show (1 : ℕ) ≠ 1 ∨ (2 : ℕ) ≠ 3 by omega))
      (mkTr_ne (show (1 : ℕ) ≠ 1 ∨ (2 : ℕ) ≠ 4 by omega))
      (mkTr_ne (show (1 : ℕ) ≠ 1 ∨ (3 : ℕ) ≠ 4 by omega))] at hu
    have hnn : 0 ≤ boolToReal (sol.useBlock ⟨b0, k⟩ tr14) := boolToReal_nonneg _
    simp only [boolToReal_def] at hu hnn ⊢; linarith
  let eFin : Fin ds.length ≃ Fin (inst.hatchCovers b0 - 1) := finCongr hhc0.symm
  obtain ⟨mask, hml, hmask1⟩ :=
    exists_mask_of_disjoint_sets' ds.length (fun k ↦ sol.useBlock ⟨b0, eFin k⟩ tr12)
  have hzero_of_trim : ∀ (p : Fin (d.numLegs + 1)) (hp : p ∈ inst.loadPorts)
      (k : Fin (inst.hatchCovers b0 - 1)) (tr : Transport d.numLegs),
      tr ∈ onboardTransports d.numLegs p → inst.avgWeight tr = ((ds.sum + 1 : ℕ) : ℝ) →
      sol.useBlock ⟨b0, k⟩ tr = false := by
    intro p hp k tr hmem_tr hwt_big
    have htr := (htrim p hp).2
    rw [hb01, Finset.sum_pair hne_b, strictValid_bayMidPos0, strictValid_bayMidPos1,
      strictValid_lcgUpper, one_mul, zero_mul, add_zero] at htr
    have hsum_le :
        (∑ tr' ∈ onboardTransports d.numLegs p,
          inst.avgWeight tr' * inst.volCap ⟨b0, k⟩ * boolToReal (sol.useBlock ⟨b0, k⟩ tr')) ≤
        (s / 2 : ℝ) := by
      refine (Finset.single_le_sum
        (f := fun j ↦ ∑ tr' ∈ onboardTransports d.numLegs p,
          inst.avgWeight tr' * inst.volCap ⟨b0, j⟩ * boolToReal (sol.useBlock ⟨b0, j⟩ tr'))
        (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (boolToReal_nonneg _))
        (Finset.mem_univ k)).trans (htr.trans ?_)
      split_ifs <;> [rw [hhalf_cast]; exact div_nonneg (Nat.cast_nonneg _) (by norm_num)]
    have hterm_le : inst.avgWeight tr * inst.volCap ⟨b0, k⟩ *
        boolToReal (sol.useBlock ⟨b0, k⟩ tr) ≤ (s / 2 : ℝ) :=
      (Finset.single_le_sum
        (f := fun tr' ↦ inst.avgWeight tr' * inst.volCap ⟨b0, k⟩ *
          boolToReal (sol.useBlock ⟨b0, k⟩ tr'))
        (fun _ _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (boolToReal_nonneg _)) hmem_tr).trans hsum_le
    rw [hwt_big] at hterm_le
    have hcap_ge1 : (1 : ℝ) ≤ inst.volCap ⟨b0, k⟩ := by
      rw [hcap0 k]; have hk_lt : k.1 < ds.length := by omega
      exact_mod_cast (hvalid.2.1 _ (List.getElem_mem hk_lt))
    have hs1_cast : ((ds.sum + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by
      have : ds.sum + 1 = s + 1 := rfl; exact_mod_cast this
    cases h : sol.useBlock ⟨b0, k⟩ tr
    · rfl
    · exfalso; rw [h, boolToReal_true, mul_one] at hterm_le; nlinarith
  have hb0_zero1 : ∀ k : Fin (inst.hatchCovers b0 - 1),
      sol.useBlock ⟨b0, k⟩ tr02 = false ∧ sol.useBlock ⟨b0, k⟩ tr03 = false ∧
      sol.useBlock ⟨b0, k⟩ tr04 = false ∧ sol.useBlock ⟨b0, k⟩ tr14 = false := fun k ↦
    ⟨hzero_of_trim p1 hp1_lp k tr02 (by simp [mem_onboardTransports_iff, p1, tr02, sTr, strictTr])
        (by dsimp only [inst, d, tr02, sTr, strictTr]; rw [strictValid_avgWeight]; simp),
     hzero_of_trim p1 hp1_lp k tr03 (by simp [mem_onboardTransports_iff, p1, tr03, sTr, strictTr])
        (by dsimp only [inst, d, tr03, sTr, strictTr]; rw [strictValid_avgWeight]; simp),
     hzero_of_trim p1 hp1_lp k tr04 (by simp [mem_onboardTransports_iff, p1, tr04, sTr, strictTr])
        (by dsimp only [inst, d, tr04, sTr, strictTr]; rw [strictValid_avgWeight]; simp),
     hzero_of_trim p1 hp1_lp k tr14 (by simp [mem_onboardTransports_iff, p1, tr14, sTr, strictTr])
        (by dsimp only [inst, d, tr14, sTr, strictTr]; rw [strictValid_avgWeight]; simp)⟩
  have hp2_lp : p2 ∈ inst.loadPorts := by
    rw [MPPInstance.mem_loadPorts_iff]
    refine ⟨by dsimp only [p2]; omega, by dsimp only [p2, d, strictValidDiscreteMPP]; omega, ?_⟩
    rw [hload2, Finset.sum_pair (mkTr_ne (show (2 : ℕ) ≠ 2 ∨ (3 : ℕ) ≠ 4 by omega))]
    have hr24 : (∑ l : CargoLength, (inst.regDemand tr24 l + inst.reeferDemand tr24 l)) = 1 := by
      rw [huniv, Finset.sum_pair hpair]; dsimp only [inst, d, tr24, sTr, strictTr]
      simp_rw [strictValid_regDemand, strictValid_reeferDemand]; simp
    dsimp only [tr24, sTr, strictTr] at hr24; have := hnn_dem tr23; omega
  have hb0_23_24 : ∀ k : Fin (inst.hatchCovers b0 - 1),
      sol.useBlock ⟨b0, k⟩ tr23 = false ∧ sol.useBlock ⟨b0, k⟩ tr24 = false := fun k ↦
    ⟨hzero_of_trim p2 hp2_lp k tr23 (by simp [mem_onboardTransports_iff, p2, tr23, sTr, strictTr])
        (by dsimp only [inst, d, tr23, sTr, strictTr]; rw [strictValid_avgWeight]; simp),
     hzero_of_trim p2 hp2_lp k tr24 (by simp [mem_onboardTransports_iff, p2, tr24, sTr, strictTr])
        (by dsimp only [inst, d, tr24, sTr, strictTr]; rw [strictValid_avgWeight]; simp)⟩
  have hp2_rf := hreefer p2
  have hrhs1_p2 : (∑ k : Fin (inst.hatchCovers b1 - 1), inst.reeferCap ⟨b1, k⟩ *
      ∑ tr ∈ onboardTransports d.numLegs p2, boolToReal (sol.useBlock ⟨b1, k⟩ tr)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hrcap1 k, zero_mul]
  rw [hb01, Finset.sum_pair hne_b, hrhs1_p2, add_zero] at hp2_rf
  have hlhs2 : (∑ tr ∈ onboardTransports d.numLegs p2,
      ∑ l : CargoLength, (inst.reeferDemand tr l : ℝ)) = (s / 2 : ℝ) := by
    rw [strictValid_sum_o2]; simp only [huniv, Finset.sum_pair hpair]
    dsimp only [inst, d]; simp_rw [strictValid_reeferDemand]
    simp only [zero_ne_one, Nat.succ_ne_self, or_true, and_self, and_true, ↓reduceIte,
      Nat.cast_zero, reduceCtorEq, and_false, add_zero, Nat.reduceEqDiff, or_self, zero_add,
      OfNat.ofNat_ne_one]
    exact hhalf_cast
  have hrhs2_le : (∑ k : Fin (inst.hatchCovers b0 - 1), inst.reeferCap ⟨b0, k⟩ *
      ∑ tr ∈ onboardTransports d.numLegs p2, boolToReal (sol.useBlock ⟨b0, k⟩ tr)) ≤
      (maskedSum ds mask false : ℝ) := by
    rw [maskedSum_eq_sum_fin_side' ds mask hml false, Nat.cast_sum, ← Equiv.sum_comp eFin.symm]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rcases hb0_zero1 k with ⟨_, h03, h04, h14⟩
    rw [strictValid_sum_o2, h03, h04, h14, (hb0_23_24 k).1, (hb0_23_24 k).2, hrcap0 k]
    simp only [boolToReal_false, zero_add, add_zero]
    have hk_eq : (eFin.symm k).1 = k.1 := rfl
    by_cases huse : sol.useBlock ⟨b0, k⟩ tr13 = true
    · have hmf : mask.getD (eFin.symm k).1 false = false := by
        cases hm : mask.getD (eFin.symm k).1 false
        · rfl
        · exfalso; have h12t := (hmask1 (eFin.symm k)).mp hm; have hk1 := hdisj k
          have h12' : sol.useBlock ⟨b0, k⟩ tr12 = true := by
            simpa only [Equiv.apply_symm_apply] using h12t
          rw [h12', huse] at hk1; norm_num at hk1
      rw [huse, hmf]; simp only [boolToReal_true, mul_one, ↓reduceIte, hk_eq]; exact le_rfl
    · have hf : sol.useBlock ⟨b0, k⟩ tr13 = false := Bool.eq_false_iff.mpr huse
      rw [hf]; simp only [boolToReal_false, mul_zero]; exact Nat.cast_nonneg _
  have hms_false_ge : s / 2 ≤ maskedSum ds mask false :=
    Nat.cast_le.mp (by rw [hhalf_cast]; linarith [hp2_rf, hlhs2, hrhs2_le])
  have htr13_le : (∑ k : Fin (inst.hatchCovers b0 - 1),
      inst.volCap ⟨b0, k⟩ * boolToReal (sol.useBlock ⟨b0, k⟩ tr13)) ≤ (s / 2 : ℝ) := by
    have htr := (htrim p2 hp2_lp).2
    rw [hb01, Finset.sum_pair hne_b, strictValid_bayMidPos0, strictValid_bayMidPos1,
      strictValid_lcgUpper, one_mul, zero_mul, add_zero] at htr
    simp only [p2, or_true, ↓reduceIte, hhalf_cast] at htr
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans htr
    have hmem13 : tr13 ∈ onboardTransports d.numLegs p2 := by
      simp [mem_onboardTransports_iff, p2, tr13, sTr, strictTr]
    have hwt13 : inst.avgWeight tr13 = 1 := by
      dsimp only [inst, d, tr13, sTr, strictTr]; rw [strictValid_avgWeight]; simp
    calc inst.volCap ⟨b0, k⟩ * boolToReal (sol.useBlock ⟨b0, k⟩ tr13)
        = inst.avgWeight tr13 * inst.volCap ⟨b0, k⟩ *
            boolToReal (sol.useBlock ⟨b0, k⟩ tr13) := by rw [hwt13, one_mul]
      _ ≤ _ := Finset.single_le_sum
          (f := fun tr ↦ inst.avgWeight tr * inst.volCap ⟨b0, k⟩ *
            boolToReal (sol.useBlock ⟨b0, k⟩ tr))
          (fun _ _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (boolToReal_nonneg _)) hmem13
  have hp1_rf := hreefer p1
  have hrhs1_p1 : (∑ k : Fin (inst.hatchCovers b1 - 1), inst.reeferCap ⟨b1, k⟩ *
      ∑ tr ∈ onboardTransports d.numLegs p1, boolToReal (sol.useBlock ⟨b1, k⟩ tr)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hrcap1 k, zero_mul]
  rw [hb01, Finset.sum_pair hne_b, hrhs1_p1, add_zero] at hp1_rf
  have hlhs1 : (∑ tr ∈ onboardTransports d.numLegs p1,
      ∑ l : CargoLength, (inst.reeferDemand tr l : ℝ)) = (s : ℝ) := by
    rw [strictValid_sum_o1]; simp only [huniv, Finset.sum_pair hpair]
    dsimp only [inst, d]; simp_rw [strictValid_reeferDemand]
    simp only [zero_ne_one, Nat.reduceEqDiff, or_false, and_self, and_true, ↓reduceIte,
      Nat.cast_zero, reduceCtorEq, and_false, add_zero, Nat.succ_ne_self, or_true, or_self,
      zero_add]
    exact_mod_cast (by omega : ds.sum / 2 + ds.sum / 2 = s)
  have htr12_le : (∑ k : Fin (inst.hatchCovers b0 - 1),
      inst.volCap ⟨b0, k⟩ * boolToReal (sol.useBlock ⟨b0, k⟩ tr12)) ≤
      (maskedSum ds mask true : ℝ) := by
    rw [maskedSum_eq_sum_fin_side' ds mask hml true, Nat.cast_sum, ← Equiv.sum_comp eFin.symm]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hcap0 k]; have hk_eq : (eFin.symm k).1 = k.1 := rfl
    cases hm : mask.getD (eFin.symm k).1 false
    · have h12f : sol.useBlock ⟨b0, k⟩ tr12 = false := by
        cases h12 : sol.useBlock ⟨b0, k⟩ tr12
        · rfl
        · exfalso
          have h12' : sol.useBlock ⟨b0, eFin (eFin.symm k)⟩ tr12 = true := by
            simpa only [Equiv.apply_symm_apply] using h12
          have hm' := (hmask1 (eFin.symm k)).mpr h12'
          rw [hm] at hm'; cases hm'
      rw [h12f]; simp [boolToReal_def]
    · simp only [↓reduceIte, hk_eq]
      cases h12 : sol.useBlock ⟨b0, k⟩ tr12 <;> simp [boolToReal_def]
  have hrhs1_le : (∑ k : Fin (inst.hatchCovers b0 - 1), inst.reeferCap ⟨b0, k⟩ *
      ∑ tr ∈ onboardTransports d.numLegs p1, boolToReal (sol.useBlock ⟨b0, k⟩ tr)) ≤
      (maskedSum ds mask true : ℝ) +
        ∑ k : Fin (inst.hatchCovers b0 - 1),
          inst.volCap ⟨b0, k⟩ * boolToReal (sol.useBlock ⟨b0, k⟩ tr13) := by
    have heq : (∑ k : Fin (inst.hatchCovers b0 - 1), inst.reeferCap ⟨b0, k⟩ *
        ∑ tr ∈ onboardTransports d.numLegs p1, boolToReal (sol.useBlock ⟨b0, k⟩ tr)) =
        (∑ k : Fin (inst.hatchCovers b0 - 1),
          inst.volCap ⟨b0, k⟩ * boolToReal (sol.useBlock ⟨b0, k⟩ tr12)) +
        (∑ k : Fin (inst.hatchCovers b0 - 1),
          inst.volCap ⟨b0, k⟩ * boolToReal (sol.useBlock ⟨b0, k⟩ tr13)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases hb0_zero1 k with ⟨h02, h03, h04, h14⟩
      rw [strictValid_sum_o1, h02, h03, h04, h14, hrcap0 k, hcap0 k]
      simp only [boolToReal_false, zero_add, add_zero]; ring
    linarith [heq, htr12_le]
  have hms_true_ge : s / 2 ≤ maskedSum ds mask true :=
    Nat.cast_le.mp (by rw [hhalf_cast]; linarith [hp1_rf, hlhs1, hrhs1_le, htr13_le])
  have htot := maskedSum_true_add_false' ds mask hml
  have heven : ds.sum % 2 = 0 := hvalid.2.2
  change s / 2 ≤ maskedSum ds mask false at hms_false_ge
  change s / 2 ≤ maskedSum ds mask true at hms_true_ge
  exact (mem_posPartitionLanguage_iff ds).mpr
    ⟨hvalid.1, hvalid.2.1, (mem_partitionLanguage_iff ds).mpr ⟨mask, hml, by omega⟩⟩

private lemma strictReduction_core (ds : List ℕ) :
    (ds ∈ posPartitionLanguage →
      partitionToTemplateStrict ds ∈ irredundantTemplateFeasibleLanguage) ∧
    (partitionToTemplateStrict ds ∈ templateFeasibleLanguage → ds ∈ posPartitionLanguage) := by
  set s := ds.sum
  by_cases hvalid : 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ s % 2 = 0
  · have hb : (decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d) &&
        decide (s % 2 = 0)) = true := by
      simp only [hvalid.1, hvalid.2.2, decide_true, Bool.true_and, Bool.and_true, decide_eq_true_eq]
      exact hvalid.2.1
    simp only [partitionToTemplateStrict, s, hb, ite_true]
    exact ⟨strictReduction_sound_valid ds hvalid, strictReduction_complete_valid ds hvalid⟩
  · have hb : (decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d) &&
        decide (s % 2 = 0)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
    simp only [partitionToTemplateStrict, s, hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hmem ↦ ?_,
      fun hmem ↦ (infeasibleDiscreteMPP_notMem_templateFeasibleLanguage hmem).elim⟩
    rcases (mem_posPartitionLanguage_iff ds).mp hmem with ⟨h1, h2, hpart⟩
    rcases (mem_partitionLanguage_iff ds).mp hpart with ⟨mask, hml, _⟩
    have htot := maskedSum_true_add_false' ds mask hml
    exact (hvalid ⟨h1, h2, by omega⟩).elim

/-- **Exact Equivalence into Unmodified Template Feasibility**: `ds : List ℕ` belongs to
`Computability.posPartitionLanguage` iff `partitionToTemplateStrict ds` belongs to
`templateFeasibleLanguage`. -/
theorem mem_posPartitionLanguage_iff_mem_templateFeasibleLanguage (ds : List ℕ) :
    ds ∈ posPartitionLanguage ↔ partitionToTemplateStrict ds ∈ templateFeasibleLanguage :=
  ⟨fun h ↦ irredundantTemplateFeasibleLanguage_subset ((strictReduction_core ds).1 h),
   (strictReduction_core ds).2⟩
/-- **Exact Equivalence into Irredundant Template Feasibility**: `ds : List ℕ` belongs to
`Computability.posPartitionLanguage` iff `partitionToTemplateStrict ds` belongs to
`irredundantTemplateFeasibleLanguage`. -/
theorem mem_posPartitionLanguage_iff_mem_irredundantTemplateFeasibleLanguage (ds : List ℕ) :
    ds ∈ posPartitionLanguage ↔
      partitionToTemplateStrict ds ∈ irredundantTemplateFeasibleLanguage :=
  ⟨(strictReduction_core ds).1,
   fun h ↦ (strictReduction_core ds).2 (irredundantTemplateFeasibleLanguage_subset h)⟩
/-- Yes-instance witness: `[5, 5, 2, 2]` maps into unmodified `templateFeasibleLanguage`. -/
theorem partitionToTemplateStrict_witness_5522 :
    partitionToTemplateStrict [5, 5, 2, 2] ∈ templateFeasibleLanguage :=
  (mem_posPartitionLanguage_iff_mem_templateFeasibleLanguage [5, 5, 2, 2]).mp
    ((mem_posPartitionLanguage_iff [5, 5, 2, 2]).mpr ⟨by decide, fun d hd ↦ by simp at hd; omega,
      (mem_partitionLanguage_iff [5, 5, 2, 2]).mpr
        ⟨[true, false, true, false], rfl, by simp [maskedSum_def]⟩⟩)
/-- No-instance witness: `[4, 3, 3]` maps outside unmodified `templateFeasibleLanguage`. -/
theorem partitionToTemplateStrict_witness_433 :
    partitionToTemplateStrict [4, 3, 3] ∉ templateFeasibleLanguage := by
  rw [← mem_posPartitionLanguage_iff_mem_templateFeasibleLanguage]; intro hmem
  rcases (mem_posPartitionLanguage_iff [4, 3, 3]).mp hmem with ⟨_, _, hpart⟩
  rcases (mem_partitionLanguage_iff [4, 3, 3]).mp hpart with ⟨mask, hml, hmeq⟩
  rcases mask with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩ <;> simp at hml
  cases b0 <;> cases b1 <;> cases b2 <;> simp [maskedSum_def] at hmeq
end Papers.arxiv_2408_08224
