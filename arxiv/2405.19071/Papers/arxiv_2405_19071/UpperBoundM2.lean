module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lhomme, Nicolas Catusse, Nadia
   Brauner, "Computational bounds on randomized algorithms for online bin stretching",
   arXiv:2405.19071 (v1), https://arxiv.org/abs/2405.19071. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19071.IntervalGame
public import Papers.arxiv_2405_19071.LowerBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certified `5 / 4`-Competitive Behavioral Mixture for Two-Bin Online Bin Stretching

This module completes under standard Lean axioms the Borel measurability proof, behavioral
realization `fiveFourthsRandAlg`, `5 / 4` randomized competitive upper bound, strict separation from
the optimal `4 / 3` deterministic value, and consolidated two-bin competitive-ratio summary from
Lhomme, Catusse, and Brauner (`arXiv:2405.19071v1`).

## Main declarations

* `Papers.arxiv_2405_19071.measurable_step_fiveFourthsDetAlg₁`,
  `Papers.arxiv_2405_19071.measurable_step_fiveFourthsDetAlg₂`,
  `Papers.arxiv_2405_19071.measurableSet_compat_fiveFourthsDetAlg₁`,
  `Papers.arxiv_2405_19071.measurableSet_compat_fiveFourthsDetAlg₂`:
  step and prefix-compatibility Borel measurability on `StepHistory ℝ (Fin 2) i`.
* `Papers.arxiv_2405_19071.fiveFourthsRandAlg`,
  `Papers.arxiv_2405_19071.fiveFourthsRandAlg_isInMixtureClass_two`,
  `Papers.arxiv_2405_19071.fiveFourthsRandAlg_competitive`,
  `Papers.arxiv_2405_19071.fiveFourthsRandAlg_randWorstCase_le`:
  explicit `5 / 4`-competitive behavioral randomized online algorithm in `IsInMixtureClass 2`
  ($\mathcal{M}_2$).
* `Papers.arxiv_2405_19071.fiveFourthsRandAlg_strictly_beats_detGameValue`,
  `Papers.arxiv_2405_19071.exists_isCompetitiveRand_five_fourths_and_lt_detGameValue`,
  `Papers.arxiv_2405_19071.onlineBinStretching_two_randGameValue_le_five_fourths`,
  `Papers.arxiv_2405_19071.onlineBinStretching_two_randGameValue_lt_detGameValue`,
  `Papers.arxiv_2405_19071.onlineBinStretching_two_bounds_summary`:
  strict separation `randWorstCase ≤ 5 / 4 < 4 / 3 = detGameValue` and consolidated two-bin summary
  brackets `[7 / 6, 5 / 4]` (general randomized) and `[29 / 24, 5 / 4]` ($\mathcal{M}_2$).

## Source correspondence

* Section 4.2, Theorem 4.3 (`source_2.tex`, lines 777–782): existence of a `5 / 4`-competitive
  randomized online algorithm in $\mathcal{M}_2$ for `2` bins strictly outperforming the optimal
  `4 / 3` deterministic algorithm.
* Section 4.3, Figure 6 (`\label{fig:bounds_found}`, `source_2.tex`, lines 874–924): consolidated
  summary of two-bin competitive bounds `7 / 6`, `29 / 24`, `5 / 4`, and `4 / 3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_19071

open MeasureTheory

/-! ### Borel Measurability and Behavioral Realization `fiveFourthsRandAlg` -/

private abbrev Trace (k : ℕ) : Type :=
  (Fin k → Bool × Fin 2 × Fin 2) × Fin 29 × Fin 16384

private def reconstructState {k : ℕ} (xs : Fin k → ℝ) (t : Trace k) : JointState where
  l10 := ∑ j : Fin k, if (t.1 j).1 = true ∧ (t.1 j).2.1 = 0 then xs j else 0
  l11 := ∑ j : Fin k, if (t.1 j).1 = true ∧ (t.1 j).2.1 = 1 then xs j else 0
  l20 := ∑ j : Fin k, if (t.1 j).1 = true ∧ (t.1 j).2.2 = 0 then xs j else 0
  l21 := ∑ j : Fin k, if (t.1 j).1 = true ∧ (t.1 j).2.2 = 1 then xs j else 0
  sumw := t.2.1.1
  mask := t.2.2.1

private noncomputable def simTraceAux (t4 t6 : CeilingBST) : (k : ℕ) → (Fin k → ℝ) → Trace k
  | 0, _ => (Fin.elim0, ⟨0, by decide⟩, ⟨1, by decide⟩)
  | k + 1, xs =>
    let prev : Fin k → ℝ := fun j ↦ xs j.castSucc
    let t := simTraceAux t4 t6 k prev
    let st := reconstructState prev t
    let x := xs (Fin.last k)
    if x ≤ 0 then
      (Fin.snoc t.1 (false, 0, 0), t.2.1, t.2.2)
    else
      let dc := jointChooseAux t4 t6 st x
      let c := min (max ⌈14 * max x 0⌉₊ 1) 14
      let w := c - 1
      (Fin.snoc t.1 (true, dc.1, dc.2),
       ⟨min (t.2.1.1 + w) 28, Nat.lt_succ_of_le (min_le_right _ _)⟩,
       ⟨nextMask t.2.1.1 t.2.2.1 w, nextMask_lt _ _ _⟩)

private theorem reconstructState_simTraceAux (t4 t6 : CeilingBST) :
    ∀ (k : ℕ) (xs : Fin k → ℝ),
      reconstructState xs (simTraceAux t4 t6 k xs) = jointSimAux t4 t6 (List.ofFn xs)
  | 0, _ => by
    simp [reconstructState, simTraceAux, initJointState_def]
  | k + 1, xs => by
    let prev : Fin k → ℝ := fun j ↦ xs j.castSucc
    let x := xs (Fin.last k)
    have hofFn : List.ofFn xs = List.ofFn prev ++ [x] := by
      apply List.ext_getElem
      · simp
      · intro j hj₁ _
        simp only [List.length_ofFn] at hj₁
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj₁) with hlt | rfl
        · rw [List.getElem_ofFn, List.getElem_append_left (by simpa [prev] using hlt),
            List.getElem_ofFn]
          rfl
        · rw [List.getElem_ofFn, List.getElem_append_right (by simp [prev])]
          simp [prev, x, Fin.last]
    rw [hofFn, jointSimAux_append_singleton]
    change reconstructState xs (simTraceAux t4 t6 (k + 1) xs) =
      jointAdvanceAux t4 t6 (jointSimAux t4 t6 (List.ofFn prev)) x
    rw [← reconstructState_simTraceAux t4 t6 k prev]
    set t := simTraceAux t4 t6 k prev
    set st := reconstructState prev t
    simp only [simTraceAux]
    change reconstructState xs
        (if x ≤ 0 then (Fin.snoc t.1 (false, 0, 0), t.2.1, t.2.2) else _) =
      jointAdvanceAux t4 t6 st x
    by_cases hx : x ≤ 0
    · rw [ite_eq_left hx, jointAdvanceAux_of_le_zero t4 t6 st hx]
      simp only [reconstructState, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      simp [st, reconstructState, prev]
    · rw [ite_eq_right hx, jointAdvanceAux_of_not_le_zero t4 t6 st hx]
      dsimp only
      generalize jointChooseAux t4 t6 st x = dc
      simp only [reconstructState, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        true_and]
      rfl

private local instance instMeasurableSingletonClassTrace (k : ℕ) :
    MeasurableSingletonClass (Trace k) := by
  refine ⟨fun c ↦ ?_⟩
  have h1 : MeasurableSet ({c.1} : Set (Fin k → Bool × Fin 2 × Fin 2)) := by
    have hEq : ({c.1} : Set _) =
        ⋂ j : Fin k, (fun f : Fin k → Bool × Fin 2 × Fin 2 ↦ f j) ⁻¹' {c.1 j} := by
      ext f
      simp [funext_iff]
    exact hEq ▸ MeasurableSet.iInter fun j ↦ (measurable_pi_apply j) (measurableSet_singleton _)
  have h2 : MeasurableSet ({c.2} : Set (Fin 29 × Fin 16384)) := measurableSet_singleton _
  have hprod : ({c} : Set (Trace k)) = ({c.1} : Set _) ×ˢ ({c.2} : Set _) := by
    ext ⟨x₁, x₂⟩
    simp
  exact hprod ▸ h1.prod h2

private abbrev StepCode : Type :=
  Fin 50 × Fin 50 × Fin 50 × Fin 50 × Bool × Fin 15

private local instance instMeasurableSingletonClassStepCode :
    MeasurableSingletonClass StepCode := ⟨fun c ↦ by
  rcases c with ⟨a0, a1, b0, b1, b, cc⟩
  have hEq : ({(a0, a1, b0, b1, b, cc)} : Set StepCode) =
      ({a0} : Set _) ×ˢ ({a1} : Set _) ×ˢ ({b0} : Set _) ×ˢ
        ({b1} : Set _) ×ˢ ({b} : Set _) ×ˢ ({cc} : Set _) := by
    ext ⟨x0, x1, y0, y1, z, w⟩
    simp
  rw [hEq]
  exact (measurableSet_singleton _).prod ((measurableSet_singleton _).prod
    ((measurableSet_singleton _).prod ((measurableSet_singleton _).prod
      ((measurableSet_singleton _).prod (measurableSet_singleton _)))))⟩

private theorem measurable_of_fintype_fiber {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] [MeasurableSpace γ]
    {p : α → β} (hp : Measurable p) {G : β → α → γ}
    (hG : ∀ b : β, Measurable (G b)) :
    Measurable (fun a ↦ G (p a) a) := by
  intro S hS
  have hEq : (fun a ↦ G (p a) a) ⁻¹' S = ⋃ b : β, (p ⁻¹' {b}) ∩ (G b ⁻¹' S) := by
    ext a
    simp
  rw [hEq]
  exact MeasurableSet.iUnion fun b ↦ (hp (measurableSet_singleton b)).inter (hG b hS)

private noncomputable def ceil14Clamp (M : ℕ) (u : ℝ) : Fin (M + 1) :=
  ⟨min ⌈14 * max u 0⌉₊ M, Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem measurable_ceil14Clamp (M : ℕ) : Measurable (ceil14Clamp M) := by
  have hle_set : ∀ m : ℕ, MeasurableSet {u : ℝ | (ceil14Clamp M u).1 ≤ m} := by
    intro m
    rcases le_or_gt M m with hMm | hmM
    · have huniv : {u : ℝ | (ceil14Clamp M u).1 ≤ m} = Set.univ := by
        ext u
        simp [ceil14Clamp, (min_le_right _ M).trans hMm]
      rw [huniv]
      exact MeasurableSet.univ
    · have hiff : {u : ℝ | (ceil14Clamp M u).1 ≤ m} = {u : ℝ | 14 * max u 0 ≤ (m : ℝ)} := by
        ext u
        simp only [Set.mem_ofPred_eq, ceil14Clamp]
        constructor
        · intro h
          have hc : ⌈14 * max u 0⌉₊ ≤ m := by omega
          exact Nat.ceil_le.mp hc
        · intro h
          exact (min_le_left _ _).trans (Nat.ceil_le.mpr h)
      rw [hiff]
      exact measurableSet_le (measurable_const.mul (measurable_id.max measurable_const))
        measurable_const
  have hsing : ∀ y : Fin (M + 1), MeasurableSet (ceil14Clamp M ⁻¹' {y}) := by
    intro y
    rcases Nat.eq_zero_or_pos y.1 with hy0 | hypos
    · have hEq : ceil14Clamp M ⁻¹' {y} = {u : ℝ | (ceil14Clamp M u).1 ≤ 0} := by
        ext u
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
          Fin.ext_iff, hy0, Nat.le_zero]
      rw [hEq]
      exact hle_set 0
    · have hEq : ceil14Clamp M ⁻¹' {y} =
          {u : ℝ | (ceil14Clamp M u).1 ≤ y.1} \ {u : ℝ | (ceil14Clamp M u).1 ≤ y.1 - 1} := by
        ext u
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
          Fin.ext_iff]
        omega
      rw [hEq]
      exact (hle_set y.1).diff (hle_set (y.1 - 1))
  intro S _
  classical
  have hEq : ceil14Clamp M ⁻¹' S =
      ⋃ y ∈ Finset.univ.filter (· ∈ S), ceil14Clamp M ⁻¹' {y} := by
    ext u
    simp
  rw [hEq]
  exact Finset.measurableSet_biUnion _ fun y _ ↦ hsing y

private theorem measurable_simTraceAux (t4 t6 : CeilingBST) :
    ∀ k : ℕ, Measurable (simTraceAux t4 t6 k)
  | 0 => measurable_const
  | k + 1 => by
    let stepF : Trace k → (Fin (k + 1) → ℝ) → Trace (k + 1) := fun t xs ↦
      let st := reconstructState (fun j ↦ xs j.castSucc) t
      let x := xs (Fin.last k)
      if x ≤ 0 then
        (Fin.snoc t.1 (false, 0, 0), t.2.1, t.2.2)
      else
        let dc := jointChooseAux t4 t6 st x
        let c := min (max ⌈14 * max x 0⌉₊ 1) 14
        let w := c - 1
        (Fin.snoc t.1 (true, dc.1, dc.2),
         ⟨min (t.2.1.1 + w) 28, Nat.lt_succ_of_le (min_le_right _ _)⟩,
         ⟨nextMask t.2.1.1 t.2.2.1 w, nextMask_lt _ _ _⟩)
    have hstep_eq : simTraceAux t4 t6 (k + 1) =
        fun xs ↦ stepF (simTraceAux t4 t6 k (fun j ↦ xs j.castSucc)) xs := by
      funext xs
      rfl
    rw [hstep_eq]
    have hprev : Measurable
        (fun xs : Fin (k + 1) → ℝ ↦ simTraceAux t4 t6 k (fun j ↦ xs j.castSucc)) :=
      (measurable_simTraceAux t4 t6 k).comp
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc)
    refine measurable_of_fintype_fiber (α := Fin (k + 1) → ℝ) (β := Trace k)
      (γ := Trace (k + 1)) (G := stepF) hprev fun t ↦ ?_
    let l10f : (Fin (k + 1) → ℝ) → ℝ := fun xs ↦
      ∑ j : Fin k, if (t.1 j).1 = true ∧ (t.1 j).2.1 = 0 then xs j.castSucc else 0
    let l11f : (Fin (k + 1) → ℝ) → ℝ := fun xs ↦
      ∑ j : Fin k, if (t.1 j).1 = true ∧ (t.1 j).2.1 = 1 then xs j.castSucc else 0
    let l20f : (Fin (k + 1) → ℝ) → ℝ := fun xs ↦
      ∑ j : Fin k, if (t.1 j).1 = true ∧ (t.1 j).2.2 = 0 then xs j.castSucc else 0
    let l21f : (Fin (k + 1) → ℝ) → ℝ := fun xs ↦
      ∑ j : Fin k, if (t.1 j).1 = true ∧ (t.1 j).2.2 = 1 then xs j.castSucc else 0
    have hl10 : Measurable l10f := Finset.measurable_sum _ fun j _ ↦ by
      by_cases h : (t.1 j).1 = true ∧ (t.1 j).2.1 = 0 <;>
        simp [h, measurable_pi_apply, measurable_const]
    have hl11 : Measurable l11f := Finset.measurable_sum _ fun j _ ↦ by
      by_cases h : (t.1 j).1 = true ∧ (t.1 j).2.1 = 1 <;>
        simp [h, measurable_pi_apply, measurable_const]
    have hl20 : Measurable l20f := Finset.measurable_sum _ fun j _ ↦ by
      by_cases h : (t.1 j).1 = true ∧ (t.1 j).2.2 = 0 <;>
        simp [h, measurable_pi_apply, measurable_const]
    have hl21 : Measurable l21f := Finset.measurable_sum _ fun j _ ↦ by
      by_cases h : (t.1 j).1 = true ∧ (t.1 j).2.2 = 1 <;>
        simp [h, measurable_pi_apply, measurable_const]
    let nonposf : (Fin (k + 1) → ℝ) → Bool := fun xs ↦
      if xs (Fin.last k) ≤ 0 then true else false
    have hnonpos : Measurable nonposf :=
      Measurable.ite (measurableSet_le (measurable_pi_apply (Fin.last k)) measurable_const)
        measurable_const measurable_const
    let encode : (Fin (k + 1) → ℝ) → StepCode := fun xs ↦
      ((ceil14Clamp 49 (l10f xs)),
       (ceil14Clamp 49 (l11f xs)),
       (ceil14Clamp 49 (l20f xs)),
       (ceil14Clamp 49 (l21f xs)),
       nonposf xs,
       ceil14Clamp 14 (xs (Fin.last k)))
    have henc : Measurable encode :=
      ((measurable_ceil14Clamp 49).comp hl10).prodMk
        (((measurable_ceil14Clamp 49).comp hl11).prodMk
          (((measurable_ceil14Clamp 49).comp hl20).prodMk
            (((measurable_ceil14Clamp 49).comp hl21).prodMk
              (hnonpos.prodMk ((measurable_ceil14Clamp 14).comp (measurable_pi_apply _))))))
    let decode : StepCode → Trace (k + 1) := fun cd ↦
      if cd.2.2.2.2.1 = true then
        (Fin.snoc t.1 (false, 0, 0), t.2.1, t.2.2)
      else
        let ra0 := cd.1.1
        let ra1 := cd.2.1.1
        let rb0 := cd.2.2.1.1
        let rb1 := cd.2.2.2.1.1
        let c := max cd.2.2.2.2.2.1 1
        let pa := sort2 ra0 ra1
        let pb := sort2 rb0 rb1
        let mvs := lookupMoves t4 t6 (canon4 ra0 ra1 rb0 rb1) t.2.1.1 t.2.2.1
        let mFirst := (getMoveAt mvs c).1
        let mSecond := (getMoveAt mvs c).2
        let mA := match lexLe pb pa with | true => mFirst | false => mSecond
        let mB := match lexLe pb pa with | true => mSecond | false => mFirst
        let d1 := chooseBin ra0 ra1 mA
        let d2 := chooseBin rb0 rb1 mB
        let w := c - 1
        (Fin.snoc t.1 (true, d1, d2),
         ⟨min (t.2.1.1 + w) 28, Nat.lt_succ_of_le (min_le_right _ _)⟩,
         ⟨nextMask t.2.1.1 t.2.2.1 w, nextMask_lt _ _ _⟩)
    have hdec : Measurable decode := measurable_of_countable decode
    have hfun : stepF t = decode ∘ encode := by
      funext xs
      dsimp only [Function.comp_apply, stepF, decode, encode, nonposf]
      by_cases hx : xs (Fin.last k) ≤ 0
      · simp [hx]
      · have hc_eq : max (ceil14Clamp 14 (xs (Fin.last k))).1 1 =
            min (max ⌈14 * max (xs (Fin.last k)) 0⌉₊ 1) 14 := by
          dsimp [ceil14Clamp]
          omega
        rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right Bool.false_ne_true,
          hc_eq, jointChooseAux_of_not_le_zero _ _ _ hx]
        dsimp only [reconstructState, ceil14Clamp]
        cases lexLe _ _ <;> rfl
    rw [hfun]
    exact hdec.comp henc

private theorem jointChooseAux_eq_of_simTraceAux (t4 t6 : CeilingBST) (i : ℕ)
    (f : Fin (i + 1) → ℝ) :
    jointChooseAux t4 t6 (jointSimAux t4 t6 (List.ofFn fun j : Fin i ↦ f j.castSucc))
        (f (Fin.last i)) =
      if f (Fin.last i) ≤ 0 then (0, 0)
      else ((simTraceAux t4 t6 (i + 1) f).1 (Fin.last i)).2 := by
  have hrec := reconstructState_simTraceAux t4 t6 i (fun j : Fin i ↦ f j.castSucc)
  rw [← hrec]
  simp only [simTraceAux]
  by_cases hx : f (Fin.last i) ≤ 0
  · simp [hx]
  · simp [hx, Fin.snoc_last]

private theorem measurable_step_detAlg₁Aux (t4 t6 : CeilingBST) (i : ℕ) :
    Measurable (fun h : StepHistory ℝ (Fin 2) i ↦
      (detAlg₁Aux t4 t6).step h.prevReqs h.prevDecs h.currReq) := by
  have hfun : (fun h : StepHistory ℝ (Fin 2) i ↦
      (detAlg₁Aux t4 t6).step h.prevReqs h.prevDecs h.currReq) =
      fun h ↦ if h.1 (Fin.last i) ≤ 0 then 0
        else (((simTraceAux t4 t6 (i + 1) h.1).1 (Fin.last i)).2).1 := by
    funext h
    simp only [detAlg₁Aux_step, StepHistory.prevReqs_def, StepHistory.currReq_def,
      jointChooseAux_eq_of_simTraceAux]
    split_ifs <;> rfl
  rw [hfun]
  have hcond : MeasurableSet {h : StepHistory ℝ (Fin 2) i | h.1 (Fin.last i) ≤ 0} :=
    measurableSet_le ((measurable_pi_apply (Fin.last i)).comp measurable_fst) measurable_const
  have htr : Measurable (fun h : StepHistory ℝ (Fin 2) i ↦
      (((simTraceAux t4 t6 (i + 1) h.1).1 (Fin.last i)).2).1) :=
    (measurable_of_countable (fun t : Trace (i + 1) ↦ ((t.1 (Fin.last i)).2).1)).comp
      ((measurable_simTraceAux t4 t6 (i + 1)).comp measurable_fst)
  exact Measurable.ite hcond measurable_const htr

private theorem measurable_step_detAlg₂Aux (t4 t6 : CeilingBST) (i : ℕ) :
    Measurable (fun h : StepHistory ℝ (Fin 2) i ↦
      (detAlg₂Aux t4 t6).step h.prevReqs h.prevDecs h.currReq) := by
  have hfun : (fun h : StepHistory ℝ (Fin 2) i ↦
      (detAlg₂Aux t4 t6).step h.prevReqs h.prevDecs h.currReq) =
      fun h ↦ if h.1 (Fin.last i) ≤ 0 then 0
        else (((simTraceAux t4 t6 (i + 1) h.1).1 (Fin.last i)).2).2 := by
    funext h
    simp only [detAlg₂Aux_step, StepHistory.prevReqs_def, StepHistory.currReq_def,
      jointChooseAux_eq_of_simTraceAux]
    split_ifs <;> rfl
  rw [hfun]
  have hcond : MeasurableSet {h : StepHistory ℝ (Fin 2) i | h.1 (Fin.last i) ≤ 0} :=
    measurableSet_le ((measurable_pi_apply (Fin.last i)).comp measurable_fst) measurable_const
  have htr : Measurable (fun h : StepHistory ℝ (Fin 2) i ↦
      (((simTraceAux t4 t6 (i + 1) h.1).1 (Fin.last i)).2).2) :=
    (measurable_of_countable (fun t : Trace (i + 1) ↦ ((t.1 (Fin.last i)).2).2)).comp
      ((measurable_simTraceAux t4 t6 (i + 1)).comp measurable_fst)
  exact Measurable.ite hcond measurable_const htr

/-- Step measurability of `fiveFourthsDetAlg₁` on `StepHistory ℝ (Fin 2) i`. -/
theorem measurable_step_fiveFourthsDetAlg₁ (i : ℕ) :
    Measurable (fun h : StepHistory ℝ (Fin 2) i ↦
      fiveFourthsDetAlg₁.step h.prevReqs h.prevDecs h.currReq) := by
  rw [fiveFourthsDetAlg₁_def]
  exact measurable_step_detAlg₁Aux ceilingTree4 ceilingTree6 i

/-- Step measurability of `fiveFourthsDetAlg₂` on `StepHistory ℝ (Fin 2) i`. -/
theorem measurable_step_fiveFourthsDetAlg₂ (i : ℕ) :
    Measurable (fun h : StepHistory ℝ (Fin 2) i ↦
      fiveFourthsDetAlg₂.step h.prevReqs h.prevDecs h.currReq) := by
  rw [fiveFourthsDetAlg₂_def]
  exact measurable_step_detAlg₂Aux ceilingTree4 ceilingTree6 i

private theorem measurableSet_compat_of_decisionOblivious
    (A : DetOnlineAlg ℝ (Fin 2))
    (hobliv : ∀ I D₁ D₂ r, A.step I D₁ r = A.step I D₂ r)
    (hmeas : ∀ k : ℕ, Measurable (fun h : StepHistory ℝ (Fin 2) k ↦
      A.step h.prevReqs h.prevDecs h.currReq))
    (i : ℕ) :
    MeasurableSet {h : StepHistory ℝ (Fin 2) i | h.prevDecs = A.run h.prevReqs} := by
  have htake_eq : ∀ (h : StepHistory ℝ (Fin 2) i) (k : ℕ) (hk : k < i),
      h.prevReqs.take k = List.ofFn fun m : Fin k ↦ h.1 ⟨m.1, by omega⟩ := by
    intro h k hk
    rw [StepHistory.prevReqs_def]
    apply List.ext_getElem
    · simp [Nat.le_of_lt hk]
    · intro m _ _
      simp [List.getElem_take]
  have hget_eq : ∀ (h : StepHistory ℝ (Fin 2) i) (k : ℕ) (hk : k < i),
      h.prevReqs[k]'(by rw [StepHistory.prevReqs_length]; exact hk) = h.1 ⟨k, by omega⟩ := by
    intro h k _
    simp [StepHistory.prevReqs_def]
  have hEq : {h : StepHistory ℝ (Fin 2) i | h.prevDecs = A.run h.prevReqs} =
      ⋂ j : Fin i, {h : StepHistory ℝ (Fin 2) i |
        h.2 j = A.step (List.ofFn fun m : Fin j.1 ↦ h.1 ⟨m.1, by omega⟩) [] (h.1 j.castSucc)} := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hrun j
      have hj := congrArg (fun l ↦ l[j.1]?) hrun
      rw [StepHistory.prevDecs_def, List.getElem?_ofFn, dite_eq_left j.2] at hj
      have hlen : j.1 < (A.run h.prevReqs).length := by
        rw [DetOnlineAlg.run_length, StepHistory.prevReqs_length]; exact j.2
      rw [List.getElem?_eq_getElem hlen, Option.some.injEq,
        DetOnlineAlg.getElem_run A h.prevReqs j.1
          (by rw [StepHistory.prevReqs_length]; exact j.2)] at hj
      rw [hj, hobliv _ _ [], htake_eq h j.1 j.2, hget_eq h j.1 j.2]
      rfl
    · intro hall
      apply List.ext_getElem
      · rw [StepHistory.prevDecs_length, DetOnlineAlg.run_length, StepHistory.prevReqs_length]
      · intro k hk₁ _
        have hk_lt : k < i := by simpa [StepHistory.prevDecs_length] using hk₁
        simp only [StepHistory.prevDecs_def, List.getElem_ofFn]
        rw [hall ⟨k, hk_lt⟩,
          DetOnlineAlg.getElem_run A h.prevReqs k
            (by rw [StepHistory.prevReqs_length]; exact hk_lt),
          htake_eq h k hk_lt, hget_eq h k hk_lt]
        exact hobliv _ [] _ _
  rw [hEq]
  refine MeasurableSet.iInter fun j ↦ ?_
  let proj : StepHistory ℝ (Fin 2) i → StepHistory ℝ (Fin 2) j.1 :=
    fun h ↦ (fun m : Fin (j.1 + 1) ↦ h.1 ⟨m.1, by omega⟩, fun _ ↦ 0)
  have hproj : Measurable proj :=
    (measurable_pi_iff.mpr fun m ↦
      (measurable_pi_apply (⟨m.1, by omega⟩ : Fin (i + 1))).comp
        measurable_fst).prodMk measurable_const
  have hrhs : Measurable (fun h : StepHistory ℝ (Fin 2) i ↦
      A.step (List.ofFn fun m : Fin j.1 ↦ h.1 ⟨m.1, by omega⟩) [] (h.1 j.castSucc)) := by
    have hfun : (fun h : StepHistory ℝ (Fin 2) i ↦
        A.step (List.ofFn fun m : Fin j.1 ↦ h.1 ⟨m.1, by omega⟩) [] (h.1 j.castSucc)) =
        (fun h : StepHistory ℝ (Fin 2) j.1 ↦ A.step h.prevReqs h.prevDecs h.currReq) ∘ proj := by
      funext h
      simp only [Function.comp_apply, StepHistory.prevReqs_def, StepHistory.currReq_def, proj]
      exact hobliv _ [] _ _
    rw [hfun]
    exact (hmeas j.1).comp hproj
  exact measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_snd) hrhs

/-- Prefix compatibility measurability for `fiveFourthsDetAlg₁`. -/
theorem measurableSet_compat_fiveFourthsDetAlg₁ (i : ℕ) :
    MeasurableSet {h : StepHistory ℝ (Fin 2) i |
      h.prevDecs = fiveFourthsDetAlg₁.run h.prevReqs} :=
  measurableSet_compat_of_decisionOblivious fiveFourthsDetAlg₁
    (fun _ _ _ _ ↦ by simp [fiveFourthsDetAlg₁_def]) measurable_step_fiveFourthsDetAlg₁ i

/-- Prefix compatibility measurability for `fiveFourthsDetAlg₂`. -/
theorem measurableSet_compat_fiveFourthsDetAlg₂ (i : ℕ) :
    MeasurableSet {h : StepHistory ℝ (Fin 2) i |
      h.prevDecs = fiveFourthsDetAlg₂.run h.prevReqs} :=
  measurableSet_compat_of_decisionOblivious fiveFourthsDetAlg₂
    (fun _ _ _ _ ↦ by simp [fiveFourthsDetAlg₂_def]) measurable_step_fiveFourthsDetAlg₂ i

/-- Explicit `5 / 4`-competitive behavioral randomized online algorithm in $\mathcal{M}_2$ for
two-bin online bin stretching, realized as the uniform (`p = 1 / 2`) Kuhn behavioral mixture of
`fiveFourthsDetAlg₁` and `fiveFourthsDetAlg₂`. -/
noncomputable def fiveFourthsRandAlg : BehavioralOnlineAlg ℝ (Fin 2) :=
  DetOnlineAlg.mixBehavioral fiveFourthsDetAlg₁ fiveFourthsDetAlg₂ (1 / 2)
    measurable_step_fiveFourthsDetAlg₁ measurable_step_fiveFourthsDetAlg₂
    measurableSet_compat_fiveFourthsDetAlg₁ measurableSet_compat_fiveFourthsDetAlg₂

theorem fiveFourthsRandAlg_def :
    fiveFourthsRandAlg =
      DetOnlineAlg.mixBehavioral fiveFourthsDetAlg₁ fiveFourthsDetAlg₂ (1 / 2)
        measurable_step_fiveFourthsDetAlg₁ measurable_step_fiveFourthsDetAlg₂
        measurableSet_compat_fiveFourthsDetAlg₁ measurableSet_compat_fiveFourthsDetAlg₂ := by
  rfl

/-! ### Main Competitiveness, Separation, and Summary Bounds for Two Bins -/

/-- `fiveFourthsRandAlg` belongs to the two-algorithm mixture class `IsInMixtureClass 2`
($\mathcal{M}_2$). -/
theorem fiveFourthsRandAlg_isInMixtureClass_two :
    fiveFourthsRandAlg.IsInMixtureClass 2 :=
  DetOnlineAlg.isInMixtureClass_mixBehavioral fiveFourthsDetAlg₁ fiveFourthsDetAlg₂
    (by norm_num) (by norm_num)
    measurable_step_fiveFourthsDetAlg₁ measurable_step_fiveFourthsDetAlg₂
    measurableSet_compat_fiveFourthsDetAlg₁ measurableSet_compat_fiveFourthsDetAlg₂

/-- Exact expected stretching payoff identity for `fiveFourthsRandAlg` on every item sequence `I`.
-/
@[simp, grind =]
theorem fiveFourthsRandAlg_expectedPayoff_eq (I : List ℝ) :
    (onlineBinStretchingGame 2).expectedPayoff fiveFourthsRandAlg I =
      twoMixturePayoff 2 (1 / 2) fiveFourthsDetAlg₁ fiveFourthsDetAlg₂ I :=
  expectedPayoff_mixBehavioral_eq_twoMixturePayoff fiveFourthsDetAlg₁ fiveFourthsDetAlg₂
    (by norm_num) (by norm_num)
    measurable_step_fiveFourthsDetAlg₁ measurable_step_fiveFourthsDetAlg₂
    measurableSet_compat_fiveFourthsDetAlg₁ measurableSet_compat_fiveFourthsDetAlg₂ I

/-- `fiveFourthsRandAlg` is `5 / 4`-competitive across all valid continuous real instances of
two-bin online bin stretching. -/
theorem fiveFourthsRandAlg_competitive :
    (onlineBinStretchingGame 2).IsCompetitiveRand fiveFourthsRandAlg (5 / 4) := by
  intro I hI
  rw [fiveFourthsRandAlg_expectedPayoff_eq]
  exact twoMixturePayoff_fiveFourthsDetAlg_le hI

/-- Worst-case expected stretching payoff of `fiveFourthsRandAlg` on `onlineBinStretchingGame 2` is
at most `5 / 4`. -/
theorem fiveFourthsRandAlg_randWorstCase_le :
    (onlineBinStretchingGame 2).randWorstCase fiveFourthsRandAlg ≤ 5 / 4 := by
  have hnil : ([] : List ℝ) ∈ (onlineBinStretchingGame 2).instances :=
    ⟨fun _ h ↦ absurd h List.not_mem_nil, ⟨Fin.elim0, fun _ ↦ by norm_num⟩⟩
  exact (onlineBinStretchingGame 2).randWorstCase_le fiveFourthsRandAlg ⟨[], hnil⟩
    fiveFourthsRandAlg_competitive

/-- Combining the `29 / 24` $\mathcal{M}_2$ impossibility bound with the `5 / 4` upper bound places
the worst-case expected stretching factor of `fiveFourthsRandAlg` in `[29 / 24, 5 / 4]`. -/
theorem fiveFourthsRandAlg_randWorstCase_mem_Icc :
    (onlineBinStretchingGame 2).randWorstCase fiveFourthsRandAlg ∈
      Set.Icc (29 / 24 : ℝ) (5 / 4) :=
  ⟨twenty_nine_div_twenty_four_le_randWorstCase_of_isInMixtureClass_two
      fiveFourthsRandAlg fiveFourthsRandAlg_isInMixtureClass_two,
    fiveFourthsRandAlg_randWorstCase_le⟩

/-- `fiveFourthsRandAlg` strictly outperforms the optimal deterministic competitive ratio `4 / 3`
for two-bin online bin stretching (`randWorstCase ≤ 5 / 4 < 4 / 3 = detGameValue`). -/
theorem fiveFourthsRandAlg_strictly_beats_detGameValue :
    (onlineBinStretchingGame 2).randWorstCase fiveFourthsRandAlg <
      (onlineBinStretchingGame 2).detGameValue := by
  rw [detGameValue_onlineBinStretching_two_eq_four_thirds]
  linarith [fiveFourthsRandAlg_randWorstCase_le]

/-- Constructive existence of a `5 / 4`-competitive randomized online algorithm in $\mathcal{M}_2$
for two-bin online bin stretching that strictly outperforms the deterministic minimax value. -/
theorem exists_isCompetitiveRand_five_fourths_and_lt_detGameValue :
    ∃ A : BehavioralOnlineAlg ℝ (Fin 2),
      A.IsInMixtureClass 2 ∧
        (onlineBinStretchingGame 2).IsCompetitiveRand A (5 / 4) ∧
        (onlineBinStretchingGame 2).randWorstCase A <
          (onlineBinStretchingGame 2).detGameValue :=
  ⟨fiveFourthsRandAlg, fiveFourthsRandAlg_isInMixtureClass_two,
    fiveFourthsRandAlg_competitive, fiveFourthsRandAlg_strictly_beats_detGameValue⟩

/-- Upper bound `5 / 4` on the randomized minimax competitive ratio of two-bin online bin
stretching. -/
theorem onlineBinStretching_two_randGameValue_le_five_fourths :
    (onlineBinStretchingGame 2).randGameValue ≤ 5 / 4 :=
  ((onlineBinStretchingGame 2).randGameValue_le_randWorstCase fiveFourthsRandAlg
    onlineBinStretchingGame_rand_bddBelow).trans fiveFourthsRandAlg_randWorstCase_le

/-- Strict gap between the randomized and deterministic minimax values of two-bin online bin
stretching (`randGameValue ≤ 5 / 4 < 4 / 3 = detGameValue`). -/
theorem onlineBinStretching_two_randGameValue_lt_detGameValue :
    (onlineBinStretchingGame 2).randGameValue < (onlineBinStretchingGame 2).detGameValue := by
  rw [detGameValue_onlineBinStretching_two_eq_four_thirds]
  linarith [onlineBinStretching_two_randGameValue_le_five_fourths]

/-- Complete summary of competitive ratio bounds established for two-bin online bin stretching:
1. The general randomized minimax value lies in `[7 / 6, 5 / 4]`.
2. The optimal worst-case expected payoff over two-algorithm mixtures `IsInMixtureClass 2`
   ($\mathcal{M}_2$) lies in `[29 / 24, 5 / 4]`.
3. The deterministic minimax value equals `4 / 3`. -/
theorem onlineBinStretching_two_bounds_summary :
    (onlineBinStretchingGame 2).randGameValue ∈ Set.Icc (7 / 6 : ℝ) (5 / 4) ∧
      sInf ((onlineBinStretchingGame 2).randWorstCase ''
          {A : BehavioralOnlineAlg ℝ (Fin 2) | A.IsInMixtureClass 2}) ∈
        Set.Icc (29 / 24 : ℝ) (5 / 4) ∧
      (onlineBinStretchingGame 2).detGameValue = 4 / 3 := by
  refine ⟨⟨onlineBinStretching_two_rand_lower_bound,
      onlineBinStretching_two_randGameValue_le_five_fourths⟩,
    ⟨?_, ?_⟩, detGameValue_onlineBinStretching_two_eq_four_thirds⟩
  · refine le_csInf ⟨(onlineBinStretchingGame 2).randWorstCase fiveFourthsRandAlg,
        ⟨fiveFourthsRandAlg, fiveFourthsRandAlg_isInMixtureClass_two, rfl⟩⟩ ?_
    rintro _ ⟨A, hA, rfl⟩
    exact twenty_nine_div_twenty_four_le_randWorstCase_of_isInMixtureClass_two A hA
  · have hbdd : BddBelow ((onlineBinStretchingGame 2).randWorstCase ''
        {A : BehavioralOnlineAlg ℝ (Fin 2) | A.IsInMixtureClass 2}) := by
      refine ⟨29 / 24, ?_⟩
      rintro _ ⟨A, hA, rfl⟩
      exact twenty_nine_div_twenty_four_le_randWorstCase_of_isInMixtureClass_two A hA
    exact (csInf_le hbdd ⟨fiveFourthsRandAlg, fiveFourthsRandAlg_isInMixtureClass_two, rfl⟩).trans
      fiveFourthsRandAlg_randWorstCase_le

end Papers.arxiv_2405_19071
