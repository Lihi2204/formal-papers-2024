module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Shivam Nadimpalli,
   Rocco A. Servedio, Erik Waingarten, "Lower Bounds for Convexity Testing", arXiv:2410.17958,
   https://arxiv.org/abs/2410.17958. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17958.OneSidedAdaptiveSim

import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Section 4 (Part 3): Lemma 16 (`lem:ev3`), Theorem 10 (`thm:one-sided2`),
and Theorem 1 (`thm:one-sided`)

This module completes the one-sided adaptive lower bound of Section 4 of `arXiv:2410.17958`:

* **Simulated first-hit execution (`SimState`, `simStepWith`, `simRunWith`)**: tracks the first
  control-bounded query hitting each flap $F_i$ (halting if $> q$ flaps are hit in one step) so
  that before $F_i$ is hit, coordinate $v^i$ is never inspected, and after $F_i$ is hit the path
  depends on $v^i$ only through the single bit $\beta \in \{\mathrm{false}, \mathrm{true}\}$.
* **Lemma 16 (`lem:ev3`, `one-sided-adaptive-2.tex:491-496, 752-797`)**: `oneSided_lem_ev3`.
* **Theorem 10 (`thm:one-sided2`, `one-sided-adaptive-2.tex:9-11`)**:
  `oneSided_adaptive_lower_bound_even` — any randomized one-sided $\varepsilon_0$-tester for
  convexity on $\mathbb{R}^{2n}$ requires $> n^{0.05}$ queries.
* **Theorem 1 (`thm:one-sided`, `intro.tex:56-60`)**:
  `oneSided_adaptive_lower_bound` — any randomized one-sided $\varepsilon_0$-tester for convexity
  on $\mathbb{R}^n$ requires $n^{\Omega(1)}$ ($\ge n^{1/25}$) queries.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Metric Finset
open scoped ENNReal NNReal RealInnerProductSpace Topology Nat

namespace Papers.arxiv_2410_17958

/-! ### Truncated simulated first-hit execution for Lemma 16 (`lem:ev3`) -/

/-- State of the truncated first-hit simulation of a decision tree on $\mathbb{R}^{2n}$. -/
structure SimState (n N : ℕ) where
  /-- Current remaining decision subtree. -/
  cur : DetAdaptiveAlg (2 * n)
  /-- Whether a control-bounded query has already hit $> q$ flaps. -/
  halted : Bool
  /-- Set of flaps hit so far by unhalted control-bounded queries. -/
  seen : Finset (Fin N)
  /-- First control-bounded query that hit each flap in `seen` (`0` outside `seen`). -/
  firstHit : Fin N → Euc (2 * n)

/-- Initial simulation state at the root of `T₀`. -/
@[expose]
def initSimState {n N : ℕ} (T₀ : DetAdaptiveAlg (2 * n)) : SimState n N where
  cur := T₀
  halted := false
  seen := ∅
  firstHit := fun _ ↦ 0

/-- Root query of a subtree (`0` at a leaf). -/
@[expose]
def nodeQuery {m : ℕ} : DetAdaptiveAlg m → Euc m
  | .leaf _ => 0
  | .node x _ _ => x

/-- One step of the truncated first-hit simulation parameterized by a flap bit-oracle `bit`. -/
@[expose]
noncomputable def simStepWith {n N : ℕ} (q : ℕ) (r : ℝ) (U : OrthogonalGroup (2 * n))
    (g : Fin N → Euc n) (bit : Fin N → Euc (2 * n) → Bool) (st : SimState n N) : SimState n N :=
  match st.cur with
  | .leaf _ => st
  | .node x tF tT =>
      if st.halted then { st with cur := .leaf false }
      else if ‖projControl U x‖ ≤ √(n : ℝ) then
        let Fx : Finset (Fin N) :=
          @Finset.filter _ (fun j ↦ projControl U x ∈ nazarovFlap r (g j))
            (Classical.decPred _) Finset.univ
        if q < Fx.card then { st with cur := .leaf false, halted := true }
        else
          let seen' : Finset (Fin N) := st.seen ∪ Fx
          let firstHit' : Fin N → Euc (2 * n) := fun j ↦
            if j ∈ st.seen then st.firstHit j else if j ∈ Fx then x else 0
          let ans : Bool :=
            @decide (‖x‖ ≤ √(2 * (n : ℝ)) ∧ ∀ j ∈ Fx, bit j (firstHit' j) = true)
              (Classical.propDecidable _)
          { cur := cond ans tT tF, halted := false, seen := seen', firstHit := firstHit' }
      else { st with cur := tF }

/-- `k`-step truncated first-hit simulation from root `T₀`. -/
@[expose]
noncomputable def simRunWith {n N : ℕ} (q : ℕ) (r : ℝ) (U : OrthogonalGroup (2 * n))
    (g : Fin N → Euc n) (T₀ : DetAdaptiveAlg (2 * n))
    (bit : Fin N → Euc (2 * n) → Bool) : ℕ → SimState n N
  | 0 => initSimState T₀
  | k + 1 => simStepWith q r U g bit (simRunWith q r U g T₀ bit k)

/-- True action-band oracle `bit j z = decide (√n / 2 < |⟪v j, z_A⟫|)`. -/
@[expose]
noncomputable def realBit {n N : ℕ} (U : OrthogonalGroup (2 * n)) (v : Fin N → Euc n) :
    Fin N → Euc (2 * n) → Bool :=
  fun j z ↦ @decide (√(n : ℝ) / 2 < |⟪v j, projAction U z⟫|) (Classical.propDecidable _)

/-- Oracle identical to `realBit U v` off coordinate `i` and hardcoded to `β` at `i`. -/
@[expose]
noncomputable def hardBit {n N : ℕ} (U : OrthogonalGroup (2 * n)) (i : Fin N) (β : Bool)
    (v : Fin N → Euc n) : Fin N → Euc (2 * n) → Bool :=
  fun j z ↦ if j = i then β else realBit U v j z

private theorem seen_simStepWith_subset {n N : ℕ} (q : ℕ) (r : ℝ) (U : OrthogonalGroup (2 * n))
    (g : Fin N → Euc n) (bit : Fin N → Euc (2 * n) → Bool) (st : SimState n N) :
    st.seen ⊆ (simStepWith q r U g bit st).seen := by
  cases h : st.cur with
  | leaf _ => simp only [simStepWith, h]; exact Finset.Subset.rfl
  | node x tF tT =>
      simp only [simStepWith, h]
      split_ifs
      · exact Finset.Subset.rfl
      · exact Finset.Subset.rfl
      · exact Finset.subset_union_left
      · exact Finset.Subset.rfl

private theorem firstHit_simStepWith_of_mem {n N : ℕ} (q : ℕ) (r : ℝ) (U : OrthogonalGroup (2 * n))
    (g : Fin N → Euc n) (bit : Fin N → Euc (2 * n) → Bool) (st : SimState n N)
    {j : Fin N} (hj : j ∈ st.seen) :
    (simStepWith q r U g bit st).firstHit j = st.firstHit j := by
  cases h : st.cur with
  | leaf _ => simp only [simStepWith, h]
  | node x tF tT =>
      simp only [simStepWith, h]
      split_ifs <;> simp [hj]

private theorem seen_simRunWith_mono {n N : ℕ} (q : ℕ) (r : ℝ) (U : OrthogonalGroup (2 * n))
    (g : Fin N → Euc n) (T₀ : DetAdaptiveAlg (2 * n)) (bit : Fin N → Euc (2 * n) → Bool)
    {s k : ℕ} (hsk : s ≤ k) :
    (simRunWith q r U g T₀ bit s).seen ⊆ (simRunWith q r U g T₀ bit k).seen := by
  induction hsk with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (seen_simStepWith_subset _ _ _ _ _ _)

private theorem firstHit_simRunWith_stable {n N : ℕ} (q : ℕ) (r : ℝ) (U : OrthogonalGroup (2 * n))
    (g : Fin N → Euc n) (T₀ : DetAdaptiveAlg (2 * n)) (bit : Fin N → Euc (2 * n) → Bool)
    {s k : ℕ} (hsk : s ≤ k) {j : Fin N} (hj : j ∈ (simRunWith q r U g T₀ bit s).seen) :
    (simRunWith q r U g T₀ bit k).firstHit j = (simRunWith q r U g T₀ bit s).firstHit j := by
  induction hsk with
  | refl => rfl
  | @step m hsm ih =>
      rw [simRunWith, firstHit_simStepWith_of_mem _ _ _ _ _ _
        (seen_simRunWith_mono q r U g T₀ bit hsm hj), ih]

private theorem card_seen_simRunWith_le {n N : ℕ} (q : ℕ) (r : ℝ) (U : OrthogonalGroup (2 * n))
    (g : Fin N → Euc n) (T₀ : DetAdaptiveAlg (2 * n)) (bit : Fin N → Euc (2 * n) → Bool) :
    ∀ k : ℕ, ((simRunWith q r U g T₀ bit k).seen).card ≤ k * q
  | 0 => by simp [simRunWith, initSimState]
  | k + 1 => by
      have ih := card_seen_simRunWith_le q r U g T₀ bit k
      cases h : (simRunWith q r U g T₀ bit k).cur with
      | leaf _ => simp only [simRunWith, simStepWith, h]; linarith
      | node x tF tT =>
          simp only [simRunWith, simStepWith, h]
          split_ifs with hhalt hxC hcard
          · linarith
          · linarith
          · have hle : ((simRunWith q r U g T₀ bit k).seen ∪ _).card ≤
                ((simRunWith q r U g T₀ bit k).seen).card + q :=
              (Finset.card_union_le _ _).trans (Nat.add_le_add_left (not_lt.1 hcard) _)
            linarith [show (k + 1) * q = k * q + q by ring]
          · linarith

/-- Key invariance: if `bit₁` and `bit₂` agree on all flaps `j ≠ i`, then whether `i` is ever hit
and the vector `firstHit i` are identical in both runs! -/
private theorem simRunWith_congr_off {n N : ℕ} (q : ℕ) (r : ℝ) (U : OrthogonalGroup (2 * n))
    (g : Fin N → Euc n) (T₀ : DetAdaptiveAlg (2 * n)) (i : Fin N)
    {bit₁ bit₂ : Fin N → Euc (2 * n) → Bool}
    (hagree : ∀ j ≠ i, ∀ z, bit₁ j z = bit₂ j z) (k : ℕ) :
    (i ∉ (simRunWith q r U g T₀ bit₁ k).seen ∧
        simRunWith q r U g T₀ bit₁ k = simRunWith q r U g T₀ bit₂ k) ∨
      (i ∈ (simRunWith q r U g T₀ bit₁ k).seen ∧
        i ∈ (simRunWith q r U g T₀ bit₂ k).seen ∧
        (simRunWith q r U g T₀ bit₁ k).firstHit i =
          (simRunWith q r U g T₀ bit₂ k).firstHit i) := by
  classical
  induction k with
  | zero =>
      left
      simp [simRunWith, initSimState]
  | succ k ih =>
      rcases ih with ⟨hni, heq⟩ | ⟨hi1, hi2, hfh⟩
      · dsimp [simRunWith]
        rw [heq] at hni ⊢
        set st := simRunWith q r U g T₀ bit₂ k
        cases hcur : st.cur with
        | leaf o => simp only [simStepWith, hcur]; exact Or.inl ⟨hni, trivial⟩
        | node x tF tT =>
            simp only [simStepWith, hcur]
            by_cases hhalt : st.halted
            · simp [hhalt, hni]
            · simp only [hhalt, Bool.false_eq_true, ↓reduceIte]
              by_cases hxC : ‖projControl U x‖ ≤ √(n : ℝ)
              · simp only [hxC, ↓reduceIte]
                let Fx : Finset (Fin N) :=
                  @Finset.filter _ (fun j ↦ projControl U x ∈ nazarovFlap r (g j))
                    (Classical.decPred _) Finset.univ
                by_cases hgt : q < Fx.card
                · simp only [Fx] at hgt
                  simp only [hgt, ↓reduceIte]
                  exact Or.inl ⟨hni, trivial⟩
                · simp only [Fx] at hgt
                  simp only [hgt, ↓reduceIte]
                  by_cases hiFx : i ∈ Fx
                  · right
                    simp [Fx, Finset.mem_union, hiFx, hni]
                  · left
                    have hans_eq : (∀ j ∈ Fx,
                        bit₁ j (if j ∈ st.seen then st.firstHit j else if j ∈ Fx then x else 0) =
                          true) ↔
                        (∀ j ∈ Fx,
                          bit₂ j (if j ∈ st.seen then st.firstHit j else if j ∈ Fx then x else 0) =
                            true) := by
                      refine forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_
                      have hji : j ≠ i := fun h ↦ hiFx (h ▸ hj)
                      rw [hagree j hji]
                    refine ⟨by simp [Fx, Finset.mem_union, hni, hiFx], ?_⟩
                    congr 2
                    exact decide_eq_decide.2 (and_congr_right fun _ ↦ hans_eq)
              · simp [hxC, hni]
      · right
        refine ⟨seen_simStepWith_subset _ _ _ _ _ _ hi1,
          seen_simStepWith_subset _ _ _ _ _ _ hi2, ?_⟩
        rw [simRunWith, simRunWith, firstHit_simStepWith_of_mem _ _ _ _ _ _ hi1,
          firstHit_simStepWith_of_mem _ _ _ _ _ _ hi2, hfh]

/-- Along `β = realBit U v i xStar`, `simRunWith` with `realBit U v` equals `simRunWith` with
`hardBit U i β v` at every step `k ≤ q`. -/
private theorem simRunWith_realBit_eq_hardBit {n N : ℕ} (q : ℕ) (r : ℝ)
    (U : OrthogonalGroup (2 * n)) (g : Fin N → Euc n) (T₀ : DetAdaptiveAlg (2 * n))
    (v : Fin N → Euc n) (i : Fin N) :
    let xStar := (simRunWith q r U g T₀ (realBit U v) q).firstHit i
    let β := realBit U v i xStar
    ∀ {k : ℕ}, k ≤ q →
      simRunWith q r U g T₀ (realBit U v) k = simRunWith q r U g T₀ (hardBit U i β v) k := by
  classical
  intro xStar β k hk
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk_le : k ≤ q := Nat.le_of_succ_le hk
      have heq_k := ih hk_le
      change simStepWith q r U g (realBit U v) (simRunWith q r U g T₀ (realBit U v) k) =
        simStepWith q r U g (hardBit U i β v) (simRunWith q r U g T₀ (hardBit U i β v) k)
      rw [← heq_k]
      set st := simRunWith q r U g T₀ (realBit U v) k
      have hstep_eq : simRunWith q r U g T₀ (realBit U v) (k + 1) =
          simStepWith q r U g (realBit U v) st := rfl
      cases hcur : st.cur with
      | leaf _ => simp only [simStepWith, hcur]
      | node x tF tT =>
          simp only [simStepWith, hcur]
          split_ifs with hhalt hxC hgt
          · rfl
          · rfl
          · congr 2
            apply decide_eq_decide.2
            refine and_congr_right fun _ ↦ forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_
            by_cases hji : j = i
            · subst j
              have hi_seen1 : i ∈ (simRunWith q r U g T₀ (realBit U v) (k + 1)).seen := by
                rw [hstep_eq]
                simp [simStepWith, hcur, hhalt, hxC, hgt, hj]
              have hfh_eq : (if i ∈ st.seen then st.firstHit i else
                  if i ∈ @Finset.filter _ (fun l ↦ projControl U x ∈ nazarovFlap r (g l))
                    (Classical.decPred _) Finset.univ
                  then x else 0) = xStar := by
                have h1 : (simRunWith q r U g T₀ (realBit U v) (k + 1)).firstHit i = xStar :=
                  (firstHit_simRunWith_stable q r U g T₀ (realBit U v) hk hi_seen1).symm
                rw [← h1, hstep_eq]
                simp [simStepWith, hcur, hhalt, hxC, hgt]
              rw [hfh_eq]
              simp [hardBit, β]
            · simp [hardBit, hji]
          · rfl

/-- Measurability of `v ↦ simRunWith q r U g T₀ (hardBit U i β v) k` (since `SimState` only
reaches finitely many values along depth-`k` paths!). -/
private theorem measurable_hardBit_query_and_seen {n N : ℕ} (q : ℕ) (r : ℝ)
    (U : OrthogonalGroup (2 * n)) (g : Fin N → Euc n) (T₀ : DetAdaptiveAlg (2 * n)) :
    (∀ (i : Fin N), MeasurableSet {v : Fin N → Euc n |
      i ∈ (simRunWith q r U g T₀ (realBit U v) q).seen}) ∧
    (∀ (i : Fin N), Measurable fun v : Fin N → Euc n ↦
      (simRunWith q r U g T₀ (realBit U v) q).firstHit i) ∧
    (∀ (i : Fin N) (β : Bool) (k : ℕ), Measurable fun v : Fin N → Euc n ↦
      nodeQuery (simRunWith q r U g T₀ (hardBit U i β v) k).cur) := by
  -- Prove by induction on `k` that for any measurable flap-oracle `v ↦ bit v j z`,
  -- `v ↦ simRunWith ... (bit v) k` takes values in a countable/finite range with measurable fibers!
  have hgen : ∀ (bit : (Fin N → Euc n) → Fin N → Euc (2 * n) → Bool),
      (∀ j z, Measurable fun v : Fin N → Euc n ↦ bit v j z) →
      ∀ k : ℕ, ∃ (S : Finset (SimState n N)),
        (∀ v, simRunWith q r U g T₀ (bit v) k ∈ S) ∧
        ∀ s : SimState n N, MeasurableSet {v | simRunWith q r U g T₀ (bit v) k = s} := by
    classical
    intro bit hbit k
    induction k with
    | zero =>
        refine ⟨{initSimState T₀}, fun _ ↦ Finset.mem_singleton_self _, fun s ↦ ?_⟩
        by_cases hs : initSimState T₀ = s <;> simp [simRunWith, hs]
    | succ k ih =>
        obtain ⟨Sk, hSk_mem, hSk_meas⟩ := ih
        -- For each `st ∈ Sk`, `simStepWith ... (bit v) st` takes at most 2 values (`ans = false` vs
        -- `ans = true`)!
        let stepVals : SimState n N → Finset (SimState n N) := fun st ↦
          match st.cur with
          | .leaf _ => {st}
          | .node x tF tT =>
              if st.halted then {{ st with cur := .leaf false }}
              else if ‖projControl U x‖ ≤ √(n : ℝ) then
                let Fx : Finset (Fin N) :=
                  @Finset.filter _ (fun j ↦ projControl U x ∈ nazarovFlap r (g j))
                    (Classical.decPred _) Finset.univ
                if q < Fx.card then {{ st with cur := .leaf false, halted := true }}
                else
                  let seen' := st.seen ∪ Fx
                  let firstHit' := fun j ↦
                    if j ∈ st.seen then st.firstHit j else if j ∈ Fx then x else 0
                  {{ cur := tF, halted := false, seen := seen', firstHit := firstHit' },
                    { cur := tT, halted := false, seen := seen', firstHit := firstHit' }}
              else {{ st with cur := tF }}
        have hstep_mem : ∀ v st, simStepWith q r U g (bit v) st ∈ stepVals st := fun v st ↦ by
          cases h : st.cur with
          | leaf _ => simp only [simStepWith, stepVals, h]; exact Finset.mem_singleton_self _
          | node x tF tT =>
              simp only [simStepWith, stepVals, h]
              split_ifs
              · exact Finset.mem_singleton_self _
              · exact Finset.mem_singleton_self _
              · cases @decide _ (Classical.propDecidable _) <;> simp
              · exact Finset.mem_singleton_self _
        have hstep_meas : ∀ st s, MeasurableSet {v | simStepWith q r U g (bit v) st = s} := by
          intro st s
          cases h : st.cur with
          | leaf _ => simp only [simStepWith, h]; by_cases hs : st = s <;> simp [hs]
          | node x tF tT =>
              simp only [simStepWith, h]
              split_ifs with hh hxC hgt
              · by_cases hs : ({ st with cur := .leaf false } : SimState n N) = s <;> simp [hs]
              · by_cases hs : ({ st with cur := .leaf false, halted :=
                true } : SimState n N) = s <;>
                  simp [hs]
              · let Fx : Finset (Fin N) :=
                  @Finset.filter _ (fun j ↦ projControl U x ∈ nazarovFlap r (g j))
                    (Classical.decPred _) Finset.univ
                let seen' := st.seen ∪ Fx
                let firstHit' := fun j ↦
                  if j ∈ st.seen then st.firstHit j else if j ∈ Fx then x else 0
                let hans : (Fin N → Euc n) → Bool := fun v ↦
                  @decide (‖x‖ ≤ √(2 * (n : ℝ)) ∧ ∀ j ∈ Fx, bit v j (firstHit' j) = true)
                    (Classical.propDecidable _)
                have hhans_m : Measurable hans := by
                  have hset : MeasurableSet {v : Fin N → Euc n |
                      ‖x‖ ≤ √(2 * (n : ℝ)) ∧ ∀ j ∈ Fx, bit v j (firstHit' j) = true} := by
                    have hset_eq : {v : Fin N → Euc n |
                        ‖x‖ ≤ √(2 * (n : ℝ)) ∧ ∀ j ∈ Fx, bit v j (firstHit' j) = true} =
                        {_v : Fin N → Euc n | ‖x‖ ≤ √(2 * (n : ℝ))} ∩
                          ⋂ j ∈ Fx, (fun v ↦ bit v j (firstHit' j)) ⁻¹' {true} := by
                      ext v; simp
                    rw [hset_eq]
                    exact (MeasurableSet.const _).inter
                      (Finset.measurableSet_biInter Fx fun j _ ↦
                        (hbit j (firstHit' j)) (measurableSet_singleton true))
                  have heq : hans = fun v ↦ if v ∈ {w : Fin N → Euc n |
                      ‖x‖ ≤ √(2 * (n : ℝ)) ∧ ∀ j ∈ Fx, bit w j (firstHit' j) = true}
                    then true else false := by
                    funext v; simp [hans]
                  rw [heq]
                  exact Measurable.ite hset measurable_const measurable_const
                let sF : SimState n N := SimState.mk tF false seen' firstHit'
                let sT : SimState n N := SimState.mk tT false seen' firstHit'
                have hdecomp : {v : Fin N → Euc n |
                    SimState.mk (cond (hans v) tT tF) false seen' firstHit' = s} =
                    ({v | hans v = false} ∩ {v | sF = s}) ∪
                      ({v | hans v = true} ∩ {v | sT = s}) := by
                  ext v
                  cases hh : hans v <;> simp [hh, sF, sT]
                change MeasurableSet {v : Fin N → Euc n |
                  SimState.mk (cond (hans v) tT tF) false seen' firstHit' = s}
                rw [hdecomp]
                exact ((hhans_m (measurableSet_singleton false)).inter
                  (MeasurableSet.const _)).union
                  ((hhans_m (measurableSet_singleton true)).inter (MeasurableSet.const _))
              · by_cases hs : ({ st with cur := tF } : SimState n N) = s <;> simp [hs]
        refine ⟨Sk.biUnion stepVals, fun v ↦ Finset.mem_biUnion.2 ⟨_, hSk_mem v, hstep_mem v _⟩,
          fun s ↦ ?_⟩
        have hun : {v | simRunWith q r U g T₀ (bit v) (k + 1) = s} =
            ⋃ st ∈ Sk, ({v | simRunWith q r U g T₀ (bit v) k = st} ∩
              {v | simStepWith q r U g (bit v) st = s}) := by
          ext v
          simp only [simRunWith, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
          exact ⟨fun h ↦ ⟨_, hSk_mem v, rfl, h⟩, fun ⟨_, _, heq, h⟩ ↦ heq.symm ▸ h⟩
        rw [hun]
        exact Finset.measurableSet_biUnion Sk fun st _ ↦ (hSk_meas st).inter (hstep_meas st s)
  have hreal_m : ∀ j z, Measurable fun v : Fin N → Euc n ↦ realBit U v j z := fun j z ↦ by
    classical
    have hset : MeasurableSet {v : Fin N → Euc n | √(n : ℝ) / 2 < |⟪v j, projAction U z⟫|} :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp
          ((continuous_id.inner continuous_const).measurable.comp (measurable_pi_apply j)))
    have heq : (fun v : Fin N → Euc n ↦ realBit U v j z) =
        fun v ↦ if v ∈ {w : Fin N → Euc n | √(n : ℝ) / 2 < |⟪w j, projAction U z⟫|}
          then true else false := by
      funext v; by_cases hv : √(n : ℝ) / 2 < |⟪v j, projAction U z⟫| <;> simp [realBit, hv]
    rw [heq]
    exact Measurable.ite hset measurable_const measurable_const
  have hhard_m : ∀ i β j z, Measurable fun v : Fin N → Euc n ↦ hardBit U i β v j z :=
    fun i β j z ↦ by
      by_cases hji : j = i
      · simp [hardBit, hji, measurable_const]
      · simpa [hardBit, hji] using hreal_m j z
  classical
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i β k ↦ ?_⟩
  · obtain ⟨S, hS_mem, hS_meas⟩ := hgen (realBit U) hreal_m q
    have heq : {v | i ∈ (simRunWith q r U g T₀ (realBit U v) q).seen} =
        ⋃ st ∈ S.filter (fun s ↦ i ∈ s.seen), {v | simRunWith q r U g T₀ (realBit U v) q = st} := by
      ext v; simp only [mem_ofPred_eq, Finset.mem_filter, mem_iUnion]
      exact ⟨fun hi ↦ ⟨_, ⟨hS_mem v, hi⟩, rfl⟩, fun ⟨_, ⟨_, hi⟩, heq⟩ ↦ heq.symm ▸ hi⟩
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun st _ ↦ hS_meas st
  · obtain ⟨S, hS_mem, hS_meas⟩ := hgen (realBit U) hreal_m q
    intro E hEm
    have heq : (fun v ↦ (simRunWith q r U g T₀ (realBit U v) q).firstHit i) ⁻¹' E =
        ⋃ st ∈ S.filter (fun s ↦ s.firstHit i ∈ E),
          {v | simRunWith q r U g T₀ (realBit U v) q = st} := by
      ext v; simp only [Set.mem_preimage, Finset.mem_filter, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun hE ↦ ⟨_, ⟨hS_mem v, hE⟩, rfl⟩, fun ⟨_, ⟨_, hE⟩, heq⟩ ↦ heq.symm ▸ hE⟩
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun st _ ↦ hS_meas st
  · obtain ⟨S, hS_mem, hS_meas⟩ := hgen (hardBit U i β) (hhard_m i β) k
    intro E hEm
    have heq : (fun v ↦ nodeQuery (simRunWith q r U g T₀ (hardBit U i β v) k).cur) ⁻¹' E =
        ⋃ st ∈ S.filter (fun s ↦ nodeQuery s.cur ∈ E),
          {v | simRunWith q r U g T₀ (hardBit U i β v) k = st} := by
      ext v; simp only [Set.mem_preimage, Finset.mem_filter, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun hE ↦ ⟨_, ⟨hS_mem v, hE⟩, rfl⟩, fun ⟨_, ⟨_, hE⟩, heq⟩ ↦ heq.symm ▸ hE⟩
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun st _ ↦ hS_meas st

/-- Lockstep comparison: on `eventE1 q r T₀ ω ∩ (eventE2 r T₀ ω)ᶜ` (with `T₀.depth ≤ q`), some
hit flap `i ∈ seen` and some step `k : Fin q` witness a first-hit action crossing within distance
`1000 √q n^{1/4}`. -/
private theorem eventE1_and_not_eventE2_imp_crossing {n N q : ℕ} {r : ℝ}
    {T₀ : DetAdaptiveAlg (2 * n)} (hT₀ : T₀.depth ≤ q) {ω : OneSidedSample n N}
    (hE1 : eventE1 q r T₀ ω) (hnE2 : ¬ eventE2 r T₀ ω) :
    let U := ω.1
    let g := ω.2.1
    let v := ω.2.2
    ∃ (i : Fin N) (β : Bool) (k : Fin q),
      i ∈ (simRunWith q r U g T₀ (realBit U v) q).seen ∧
      let xStar := (simRunWith q r U g T₀ (realBit U v) q).firstHit i
      let yk := nodeQuery (simRunWith q r U g T₀ (hardBit U i β v) k.1).cur
      ‖projAction U yk - projAction U xStar‖ ≤ 1000 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ∧
      realBit U v i yk ≠ realBit U v i xStar := by
  classical
  rcases ω with ⟨U, g, v⟩
  dsimp only
  have hwalk : ∀ (m : ℕ) (hm : m ≤ q),
      let k₀ := q - m
      let st := simRunWith q r U g T₀ (realBit U v) k₀
      st.cur.depth ≤ m →
      st.halted = false →
      (∀ z ∈ queriesSet st.cur (oneSidedSet r (U, g, v)),
        z ∈ queriesSet T₀ (oneSidedSet r (U, g, v))) →
      (∀ j ∈ st.seen, st.firstHit j ∈ tildeQueries T₀ r (U, g, v) ∧
        projControl U (st.firstHit j) ∈ nazarovFlap r (g j)) →
      (∀ z ∈ tildeQueries T₀ r (U, g, v),
        z ∉ queriesSet st.cur (oneSidedSet r (U, g, v)) →
        ∀ j : Fin N, projControl U z ∈ nazarovFlap r (g j) →
          j ∈ st.seen ∧ realBit U v j z = realBit U v j (st.firstHit j)) →
      ∃ (i : Fin N) (k : Fin q),
        i ∈ (simRunWith q r U g T₀ (realBit U v) q).seen ∧
        let xStar := (simRunWith q r U g T₀ (realBit U v) q).firstHit i
        let yk := nodeQuery (simRunWith q r U g T₀ (realBit U v) k.1).cur
        ‖projAction U yk - projAction U xStar‖ ≤ 1000 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ∧
        realBit U v i yk ≠ realBit U v i xStar := by
    intro m
    induction m with
    | zero =>
        intro hm k₀ st hdep hhalt hsubQ hseen hall
        exfalso
        have hemp : queriesSet st.cur (oneSidedSet r (U, g, v)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz
          have h1 := card_queriesSet_le_depth st.cur (oneSidedSet r (U, g, v))
          have hpos : 0 < (queriesSet st.cur (oneSidedSet r (U, g, v))).card :=
            Finset.card_pos.2 ⟨z, hz⟩
          omega
        apply hnE2
        intro i x hx y hy hxi hyi
        have hx' := hall x hx (by simp [hemp]) i hxi
        have hy' := hall y hy (by simp [hemp]) i hyi
        have hbit : realBit U v i x = realBit U v i y := hx'.2.trans hy'.2.symm
        simpa [realBit, decide_eq_decide] using hbit
    | succ m ih =>
        intro hm k₀ st hdep hhalt hsubQ hseen hall
        have hk₀_lt : k₀ < q := by omega
        have hk₀_succ : q - m = k₀ + 1 := by omega
        cases hcur : st.cur with
        | leaf o =>
            exfalso
            have hemp : queriesSet st.cur (oneSidedSet r (U, g, v)) = ∅ := by
              rw [hcur, queriesSet_leaf]
            apply hnE2
            intro i x hx y hy hxi hyi
            have hx' := hall x hx (by simp [hemp]) i hxi
            have hy' := hall y hy (by simp [hemp]) i hyi
            simpa [realBit, decide_eq_decide] using hx'.2.trans hy'.2.symm
        | node x tF tT =>
            have hx_in_cur : x ∈ queriesSet st.cur (oneSidedSet r (U, g, v)) := by
              rw [hcur]; exact mem_queriesSet_node.2 (Or.inl rfl)
            have hx_in_T₀ : x ∈ queriesSet T₀ (oneSidedSet r (U, g, v)) := hsubQ x hx_in_cur
            rw [hcur, Cslib.DecisionTree.depth_node, Nat.add_le_add_iff_right, max_le_iff] at hdep
            by_cases hxC : ‖projControl U x‖ ≤ √(n : ℝ)
            · have hx_tilde : x ∈ tildeQueries T₀ r (U, g, v) :=
                mem_tildeQueries_iff.2 ⟨hx_in_T₀, hxC⟩
              let Fx : Finset (Fin N) :=
                Finset.univ.filter fun j ↦ projControl U x ∈ nazarovFlap r (g j)
              have hFx_card : Fx.card ≤ q := hE1.1 x hx_tilde
              -- Check whether `x` disagrees with `st.firstHit j` on some `j ∈ Fx ∩ st.seen`!
              by_cases hdis : ∃ j ∈ Fx, j ∈ st.seen ∧
                  realBit U v j x ≠ realBit U v j (st.firstHit j)
              · obtain ⟨i, hiFx, hi_seen, hne_bit⟩ := hdis
                have hxi : projControl U x ∈ nazarovFlap r (g i) := (Finset.mem_filter.1 hiFx).2
                obtain ⟨hxStar_tilde, hxStar_flap⟩ := hseen i hi_seen
                have hk₀_le : k₀ ≤ q := hk₀_lt.le
                have hi_seen_q : i ∈ (simRunWith q r U g T₀ (realBit U v) q).seen :=
                  seen_simRunWith_mono q r U g T₀ (realBit U v) hk₀_le hi_seen
                have hfh_eq : (simRunWith q r U g T₀ (realBit U v) q).firstHit i = st.firstHit i :=
                  firstHit_simRunWith_stable q r U g T₀ (realBit U v) hk₀_le hi_seen
                have hyk_eq : nodeQuery st.cur = x := by simp [hcur, nodeQuery]
                have hdist_full := hE1.2 i x hx_tilde (st.firstHit i) hxStar_tilde hxi hxStar_flap
                have hdist_A : ‖projAction U x - projAction U (st.firstHit i)‖ ≤
                    1000 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
                  rw [← map_sub]
                  exact (norm_projAction_le U _).trans hdist_full
                refine ⟨i, ⟨k₀, hk₀_lt⟩, hi_seen_q, ?_, ?_⟩
                · simpa [st, hyk_eq, hfh_eq] using hdist_A
                · simpa [st, hyk_eq, hfh_eq] using hne_bit
              · -- Every `j ∈ Fx` agrees with `firstHit' j`,
                -- so `ans = decide (x ∈ oneSidedSet r (U, g, v))`!
                push Not at hdis
                have hstep : simRunWith q r U g T₀ (realBit U v) (q - m) =
                    simStepWith q r U g (realBit U v) st := by
                  rw [hk₀_succ]; rfl
                have hnot_gt : ¬ (q < Fx.card) := not_lt.2 hFx_card
                let seen' := st.seen ∪ Fx
                let firstHit' : Fin N → Euc (2 * n) := fun j ↦
                  if j ∈ st.seen then st.firstHit j else if j ∈ Fx then x else 0
                have hbit_agree : ∀ j ∈ Fx, realBit U v j (firstHit' j) = realBit U v j x := by
                  intro j hj
                  by_cases hjs : j ∈ st.seen
                  · simp [firstHit', hjs, (hdis j hj hjs).symm]
                  · simp [firstHit', hjs, hj]
                have hans_eq : decide (‖x‖ ≤ √(2 * (n : ℝ)) ∧
                    ∀ j ∈ Fx, realBit U v j (firstHit' j) = true) =
                    decide (x ∈ oneSidedSet r (U, g, v)) := by
                  apply decide_eq_decide.2
                  simp only [mem_oneSidedSet_iff, hxC, true_and]
                  refine and_congr_right fun _ ↦ ?_
                  constructor
                  · intro hall_j j hj_flap
                    have hjFx : j ∈ Fx := Finset.mem_filter.2 ⟨mem_univ j, hj_flap⟩
                    have hb := hall_j j hjFx
                    rw [hbit_agree j hjFx] at hb
                    simpa [realBit] using hb
                  · intro hall_j j hjFx
                    rw [hbit_agree j hjFx]
                    have hj_flap := (Finset.mem_filter.1 hjFx).2
                    simpa [realBit] using hall_j j hj_flap
                have hst_next : simRunWith q r U g T₀ (realBit U v) (q - m) =
                    { cur := cond (decide (x ∈ oneSidedSet r (U, g, v))) tT tF
                      halted := false
                      seen := seen'
                      firstHit := firstHit' } := by
                  rw [hstep]
                  dsimp [simStepWith]
                  simp only [hcur, hhalt, Bool.false_eq_true, ↓reduceIte, hxC]
                  change (if q < Fx.card then _ else _) = _
                  simp only [hnot_gt, ↓reduceIte]
                  congr 2
                  rw [← hans_eq]
                  exact decide_eq_decide.2 Iff.rfl
                refine ih (Nat.le_of_succ_le hm) ?_ ?_ ?_ ?_ ?_
                · rw [hst_next]
                  cases decide (x ∈ oneSidedSet r (U, g, v)) <;> [exact hdep.1; exact hdep.2]
                · rw [hst_next]
                · intro z hz
                  rw [hst_next] at hz
                  apply hsubQ z
                  rw [hcur, mem_queriesSet_node]
                  right
                  cases hdec : decide (x ∈ oneSidedSet r (U, g, v)) <;> simpa [hdec] using hz
                · intro j hj
                  rw [hst_next] at hj ⊢
                  dsimp only [seen', firstHit'] at hj ⊢
                  by_cases hjs : j ∈ st.seen
                  · simp [hjs, hseen j hjs]
                  · have hjFx : j ∈ Fx := (Finset.mem_union.1 hj).resolve_left hjs
                    simp [hjs, hjFx, hx_tilde, (Finset.mem_filter.1 hjFx).2]
                · intro z hz hzn j hj_flap
                  rw [hst_next] at hzn ⊢
                  dsimp only [seen', firstHit'] at hzn ⊢
                  by_cases hzx : z = x
                  · subst hzx
                    have hjFx : j ∈ Fx := Finset.mem_filter.2 ⟨mem_univ j, hj_flap⟩
                    refine ⟨Finset.mem_union_right _ hjFx, ?_⟩
                    exact (hbit_agree j hjFx).symm
                  · have hzn_st : z ∉ queriesSet st.cur (oneSidedSet r (U, g, v)) := by
                      intro hmem
                      rw [hcur, mem_queriesSet_node] at hmem
                      refine hmem.elim hzx fun hmem' ↦ hzn ?_
                      cases hdec : decide (x ∈ oneSidedSet r (U, g, v)) <;>
                        simpa [hdec] using hmem'
                    obtain ⟨hjs, hbit_z⟩ := hall z hz hzn_st j hj_flap
                    exact ⟨Finset.mem_union_left _ hjs, by simp [hjs, hbit_z]⟩
            · -- `¬ (‖projControl U x‖ ≤ √n)`: `x ∉ oneSidedSet`, steps to `tF`
              have hx_not_S : x ∉ oneSidedSet r (U, g, v) := fun hs ↦ hxC hs.2.1
              have hdec_false : decide (x ∈ oneSidedSet r (U, g, v)) = false :=
                decide_eq_false hx_not_S
              have hst_next : simRunWith q r U g T₀ (realBit U v) (q - m) =
                  { st with cur := tF } := by
                rw [hk₀_succ]
                dsimp [simRunWith, simStepWith]
                simp [st, hcur, hhalt, hxC]
              refine ih (Nat.le_of_succ_le hm) ?_ ?_ ?_ ?_ ?_
              · rw [hst_next]; exact hdep.1
              · rw [hst_next]; exact hhalt
              · intro z hz
                rw [hst_next] at hz
                apply hsubQ z
                rw [hcur, mem_queriesSet_node]
                simp only [hdec_false, Bool.cond_false]
                exact Or.inr hz
              · intro j hj
                rw [hst_next] at hj ⊢
                exact hseen j hj
              · intro z hz hzn j hj_flap
                rw [hst_next] at hzn ⊢
                have hzx : z ≠ x := fun h ↦ hxC (h ▸ (mem_tildeQueries_iff.1 hz).2)
                have hzn_st : z ∉ queriesSet st.cur (oneSidedSet r (U, g, v)) := by
                  intro hmem
                  rw [hcur, mem_queriesSet_node] at hmem
                  simp only [hdec_false, Bool.cond_false] at hmem
                  exact hmem.elim hzx hzn
                exact hall z hz hzn_st j hj_flap
  have hst0 : simRunWith q r U g T₀ (realBit U v) (q - q) = initSimState T₀ := by
    rw [Nat.sub_self]; rfl
  obtain ⟨i, k, hi_seen, hdist, hne⟩ := hwalk q le_rfl
    (by rw [hst0]; exact hT₀)
    (by rw [hst0]; rfl)
    (fun z hz ↦ by rw [hst0] at hz; exact hz)
    (fun j hj ↦ by rw [hst0] at hj; simp [initSimState] at hj)
    (fun z hz hzn ↦ by rw [hst0] at hzn; exact False.elim (hzn (mem_tildeQueries_iff.1 hz).1))
  let xStar := (simRunWith q r U g T₀ (realBit U v) q).firstHit i
  let β := realBit U v i xStar
  have heq_k := simRunWith_realBit_eq_hardBit q r U g T₀ v i k.2.le
  refine ⟨i, β, k, hi_seen, ?_, ?_⟩
  · simpa [heq_k] using hdist
  · simpa [heq_k] using hne

/-- **Lemma 16 (`lem:ev3`, `one-sided-adaptive-2.tex:491-496, 752-797`)**:
for any $n \ge 16$, $q \ge 1$, radius $r \in \mathbb{R}$, $N \in \mathbb{N}$, and any $q$-query
deterministic adaptive decision tree `T` on $\mathbb{R}^{2n}$,
$\Pr_{\omega \sim \mathcal{D}_{\mathrm{no}}}[\neg \mathcal{E}_2(\omega) \wedge
\mathcal{E}_1(\omega)]
\le 80000 \frac{q^{3.5} \ln n}{n^{1/4}}$ (in particular $o(1)$ whenever $q \le n^{0.05}$). -/
theorem oneSided_lem_ev3 {n N q : ℕ} (hn : 16 ≤ n) (hq : 1 ≤ q) (r : ℝ)
    {T : DetAdaptiveAlg (2 * n)} (hT : T.depth ≤ q) :
    (oneSidedMeasure n N).real {ω | ¬ eventE2 r T ω ∧ eventE1 q r T ω} ≤
      80000 * (q : ℝ) ^ (3 : ℕ) * √(q : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) := by
  classical
  set p_cross : ℝ := 40000 * √(q : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)
  have hp_cross_nonneg : 0 ≤ p_cross := by
    dsimp [p_cross]
    exact div_nonneg (mul_nonneg (by positivity)
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  -- Step 1: Bound `nazarovDraw n N` over `v` for EVERY fixed `(U, g)`!
  have hfixed_Ug : ∀ (U : OrthogonalGroup (2 * n)) (g : Fin N → Euc n),
      (nazarovDraw n N).real {v | ¬ eventE2 r T (U, g, v) ∧ eventE1 q r T (U, g, v)} ≤
        2 * (q : ℝ) ^ (3 : ℕ) * p_cross := by
    intro U g
    obtain ⟨hHit_m, hxStar_m, hyk_m⟩ := measurable_hardBit_query_and_seen q r U g T
    -- Define `B i` for `i : Fin N`
    let B : Fin N → Set (Fin N → Euc n) := fun i ↦
      {v | i ∈ (simRunWith q r U g T (realBit U v) q).seen ∧
        ∃ (β : Bool) (k : Fin q),
          let xStar := (simRunWith q r U g T (realBit U v) q).firstHit i
          let yk := nodeQuery (simRunWith q r U g T (hardBit U i β v) k.1).cur
          ‖projAction U yk - projAction U xStar‖ ≤ 1000 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ∧
          realBit U v i yk ≠ realBit U v i xStar}
    have hBm : ∀ i : Fin N, MeasurableSet (B i) := fun i ↦ by
      have heq : B i = {v | i ∈ (simRunWith q r U g T (realBit U v) q).seen} ∩
          ⋃ (β : Bool) (k : Fin q),
            ({v | ‖projAction U (nodeQuery (simRunWith q r U g T (hardBit U i β v) k.1).cur) -
                projAction U ((simRunWith q r U g T (realBit U v) q).firstHit i)‖ ≤
                1000 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)} ∩
              {v | realBit U v i
                  (nodeQuery (simRunWith q r U g T (hardBit U i β v) k.1).cur) ≠
                realBit U v i ((simRunWith q r U g T (realBit U v) q).firstHit i)}) := by
        ext v; simp [B]
      rw [heq]
      refine (hHit_m i).inter (MeasurableSet.iUnion fun β ↦ MeasurableSet.iUnion fun k ↦ ?_)
      have hmA := (projAction U).continuous_of_finiteDimensional.measurable
      have h1 : MeasurableSet {v : Fin N → Euc n |
          ‖projAction U (nodeQuery (simRunWith q r U g T (hardBit U i β v) k.1).cur) -
            projAction U ((simRunWith q r U g T (realBit U v) q).firstHit i)‖ ≤
            1000 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)} :=
        measurableSet_le
          (measurable_norm.comp ((hmA.comp (hyk_m i β k.1)).sub (hmA.comp (hxStar_m i))))
          measurable_const
      -- `realBit U v i y ≠ realBit U v i x` iff one `> √n/2` and the other `≤ √n/2`
      have hrb : ∀ f : (Fin N → Euc n) → Euc (2 * n), Measurable f →
          MeasurableSet {v : Fin N → Euc n | √(n : ℝ) / 2 < |⟪v i, projAction U (f v)⟫|} :=
        fun f hf ↦ measurableSet_lt measurable_const
          (continuous_abs.measurable.comp
            ((@continuous_inner ℝ (Euc n) _ _ _).measurable.comp
              ((measurable_pi_apply i).prodMk (hmA.comp hf))))
      have hset_y := hrb _ (hyk_m i β k.1)
      have hset_x := hrb _ (hxStar_m i)
      have h2 : MeasurableSet {v : Fin N → Euc n |
          realBit U v i (nodeQuery (simRunWith q r U g T (hardBit U i β v) k.1).cur) ≠
            realBit U v i ((simRunWith q r U g T (realBit U v) q).firstHit i)} := by
        have hiff : ∀ v : Fin N → Euc n,
            (realBit U v i (nodeQuery (simRunWith q r U g T (hardBit U i β v) k.1).cur) ≠
              realBit U v i ((simRunWith q r U g T (realBit U v) q).firstHit i)) ↔
            v ∈ ({w | √(n : ℝ) / 2 < |⟪w i,
                projAction U (nodeQuery (simRunWith q r U g T (hardBit U i β w) k.1).cur)⟫|} ∩
              {w | √(n : ℝ) / 2 < |⟪w i,
                projAction U ((simRunWith q r U g T (realBit U w) q).firstHit i)⟫|}ᶜ) ∪
              ({w | √(n : ℝ) / 2 < |⟪w i,
                projAction U (nodeQuery (simRunWith q r U g T (hardBit U i β w) k.1).cur)⟫|}ᶜ ∩
                {w | √(n : ℝ) / 2 < |⟪w i,
                  projAction U ((simRunWith q r U g T (realBit U w) q).firstHit i)⟫|}) := by
          intro v
          simp only [realBit, ne_eq, decide_eq_decide, Set.mem_union, mem_inter_iff, mem_compl_iff,
            mem_ofPred_eq]
          tauto
        rw [show {v : Fin N → Euc n | _} = _ from Set.ext hiff]
        exact (hset_y.inter hset_x.compl).union (hset_y.compl.inter hset_x)
      exact h1.inter h2
    -- For each `i : Fin N`, split coordinate `i` via
    -- `pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm`!
    have hBi_ub : ∀ i : Fin N, (nazarovDraw n N).real (B i) ≤
        2 * (q : ℝ) * p_cross *
          (nazarovDraw n N).real {v | i ∈ (simRunWith q r U g T (realBit U v) q).seen} := by
      intro i
      let Hit_i : Set (Fin N → Euc n) := {v | i ∈ (simRunWith q r U g T (realBit U v) q).seen}
      -- Check invariance of `Hit_i`, `firstHit i`, and `hardBit U i β` under `Function.update v i
      -- w`!
      have hinv_update : ∀ (v : Fin N → Euc n) (w : Euc n),
          ((Function.update v i w ∈ Hit_i) ↔ v ∈ Hit_i) ∧
          (simRunWith q r U g T (realBit U (Function.update v i w)) q).firstHit i =
            (simRunWith q r U g T (realBit U v) q).firstHit i ∧
          ∀ (β : Bool) (k : ℕ),
            simRunWith q r U g T (hardBit U i β (Function.update v i w)) k =
              simRunWith q r U g T (hardBit U i β v) k := by
        intro v w
        have hoff := simRunWith_congr_off q r U g T i (bit₁ := realBit U (Function.update v i w))
          (bit₂ := realBit U v) (fun j hji z ↦ by simp [realBit, Function.update_of_ne hji]) q
        have hhard_eq : ∀ β : Bool, hardBit U i β (Function.update v i w) = hardBit U i β v :=
          fun β ↦ funext fun j ↦ funext fun z ↦ by
            by_cases hji : j = i <;> simp [hardBit, realBit, hji, Function.update_of_ne]
        refine ⟨?_, ?_, fun β k ↦ by rw [hhard_eq β]⟩
        · rcases hoff with ⟨hn1, heq⟩ | ⟨h1, h2, _⟩
          · simp [Hit_i, hn1, heq ▸ hn1]
          · simp [Hit_i, h1, h2]
        · rcases hoff with ⟨hn1, heq⟩ | ⟨_, _, hfh⟩
          · rw [heq]
          · exact hfh
      -- Use `pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm` on `p := (· = i)`
      let μF : Fin N → Measure (Euc n) := fun _ ↦ gaussianMeasure n
      let splitE := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ Euc n) (· = i)
      have hB_pi := Measure.pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm μF (· = i) (hBm i)
      have hH_pi := Measure.pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm μF (· = i) (hHit_m i)
      -- For fixed `z : ∀ j : {j // j ≠ i}, Euc n`, let `v₀ z := splitE.symm (0, z)`
      let v₀ : (∀ j : {j : Fin N // ¬ j = i}, Euc n) → (Fin N → Euc n) :=
        fun z ↦ splitE.symm (0, z)
      have hsymm_eq : ∀ z (y : ∀ j : {j : Fin N // j = i}, Euc n),
          splitE.symm (y, z) = Function.update (v₀ z) i (y ⟨i, rfl⟩) := fun z y ↦ by
        ext j
        by_cases hji : j = i
        · subst hji
          simp [splitE, MeasurableEquiv.piEquivPiSubtypeProd]
        · simp [v₀, splitE, MeasurableEquiv.piEquivPiSubtypeProd, hji]
      -- Push `Measure.pi (fun _ : {j // j = i} ↦ gaussianMeasure n)` forward by evaluation at `⟨i,
      -- rfl⟩`
      have heval_mp : MeasurePreserving (fun y : (∀ _ : {j : Fin N // j = i}, Euc n) ↦ y ⟨i, rfl⟩)
          (Measure.pi fun _ : {j : Fin N // j = i} ↦ gaussianMeasure n) (gaussianMeasure n) :=
        measurePreserving_eval (fun _ : {j : Fin N // j = i} ↦ gaussianMeasure n) ⟨i, rfl⟩
      have hfiber_le : ∀ z : (∀ j : {j : Fin N // ¬ j = i}, Euc n),
          Measure.pi (fun _ : {j : Fin N // j = i} ↦ gaussianMeasure n)
            {y | splitE.symm (y, z) ∈ B i} ≤
          ENNReal.ofReal (2 * (q : ℝ) * p_cross) *
            Measure.pi (fun _ : {j : Fin N // j = i} ↦ gaussianMeasure n)
              {y | splitE.symm (y, z) ∈ Hit_i} := fun z ↦ by
        by_cases hz : v₀ z ∈ Hit_i
        · have hH_univ : {y : ∀ _ : {j : Fin N // j = i}, Euc n | splitE.symm (y, z) ∈ Hit_i} =
              univ := by
            ext y; simp [hsymm_eq, (hinv_update (v₀ z) (y ⟨i, rfl⟩)).1, hz]
          rw [hH_univ, measure_univ, mul_one]
          -- Bound fiber of `B i` by union over `(β : Bool)` and `(k : Fin q)` of two-point
          -- crossing!
          set xStar := (simRunWith q r U g T (realBit U (v₀ z)) q).firstHit i
          let ykOf : Bool → Fin q → Euc (2 * n) := fun β k ↦
            nodeQuery (simRunWith q r U g T (hardBit U i β (v₀ z)) k.1).cur
          let W_union : Set (Euc n) :=
            ⋃ (β : Bool) (k : Fin q),
              if ‖projAction U (ykOf β k) - projAction U xStar‖ ≤
                  1000 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) then
                {w : Euc n | decide (√(n : ℝ) / 2 < |⟪w, projAction U (ykOf β k)⟫|) ≠
                  decide (√(n : ℝ) / 2 < |⟪w, projAction U xStar⟫|)}
              else ∅
          have hWm : MeasurableSet W_union := by
            refine MeasurableSet.iUnion fun β ↦ MeasurableSet.iUnion fun k ↦ ?_
            split_ifs
            · have hm1 : MeasurableSet {w : Euc n | √(n : ℝ) / 2 < |⟪w,
              projAction U (ykOf β k)⟫|} :=
                measurableSet_lt measurable_const (continuous_abs.measurable.comp
                  (continuous_id.inner continuous_const).measurable)
              have hm2 : MeasurableSet {w : Euc n | √(n : ℝ) / 2 < |⟪w, projAction U xStar⟫|} :=
                measurableSet_lt measurable_const (continuous_abs.measurable.comp
                  (continuous_id.inner continuous_const).measurable)
              have heq_w : {w : Euc n | decide (√(n : ℝ) / 2 < |⟪w, projAction U (ykOf β k)⟫|) ≠
                  decide (√(n : ℝ) / 2 < |⟪w, projAction U xStar⟫|)} =
                  ({w | √(n : ℝ) / 2 < |⟪w, projAction U (ykOf β k)⟫|} ∩
                    {w | √(n : ℝ) / 2 < |⟪w, projAction U xStar⟫|}ᶜ) ∪
                  ({w | √(n : ℝ) / 2 < |⟪w, projAction U (ykOf β k)⟫|}ᶜ ∩
                    {w | √(n : ℝ) / 2 < |⟪w, projAction U xStar⟫|}) := by
                ext w; simp only [ne_eq, decide_eq_decide, Set.mem_union, mem_inter_iff,
                  mem_compl_iff, mem_ofPred_eq]; tauto
              rw [heq_w]
              exact (hm1.inter hm2.compl).union (hm1.compl.inter hm2)
            · exact MeasurableSet.empty
          have hsub_y : {y : ∀ _ : {j : Fin N // j = i}, Euc n | splitE.symm (y, z) ∈ B i} ⊆
              (fun y ↦ y ⟨i, rfl⟩) ⁻¹' W_union := by
            intro y hy
            change splitE.symm (y, z) ∈ B i at hy
            rw [hsymm_eq] at hy
            obtain ⟨_, β, k, hdist_y, hne_y⟩ := hy
            obtain ⟨_, hfh_y, hhard_y⟩ := hinv_update (v₀ z) (y ⟨i, rfl⟩)
            rw [hfh_y, hhard_y β k.1] at hdist_y hne_y
            refine mem_iUnion.2 ⟨β, mem_iUnion.2 ⟨k, ?_⟩⟩
            change ‖projAction U (ykOf β k) - projAction U xStar‖ ≤ _ at hdist_y
            rw [ite_eq_left_of_eq_true _ _ (eq_true hdist_y)]
            simpa [realBit, Function.update_self, ykOf, xStar] using hne_y
          refine (measure_mono hsub_y).trans ?_
          rw [heval_mp.measure_preimage hWm.nullMeasurableSet]
          -- Bound `(gaussianMeasure n).real W_union ≤ 2 * q * p_cross`
          rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity),
            ← measureReal_def]
          have hW_eq : W_union = ⋃ β ∈ (univ : Finset Bool), ⋃ k ∈ (univ : Finset (Fin q)),
              if ‖projAction U (ykOf β k) - projAction U xStar‖ ≤
                  1000 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) then
                {w : Euc n | decide (√(n : ℝ) / 2 < |⟪w, projAction U (ykOf β k)⟫|) ≠
                  decide (√(n : ℝ) / 2 < |⟪w, projAction U xStar⟫|)}
              else ∅ := by ext w; simp [W_union]
          rw [hW_eq]
          refine (measureReal_biUnion_finset_le _ _).trans ?_
          have hβ_ub : ∀ β ∈ (univ : Finset Bool), (gaussianMeasure n).real
              (⋃ k ∈ (univ : Finset (Fin q)),
                if ‖projAction U (ykOf β k) - projAction U xStar‖ ≤
                    1000 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) then
                  {w : Euc n | decide (√(n : ℝ) / 2 < |⟪w, projAction U (ykOf β k)⟫|) ≠
                    decide (√(n : ℝ) / 2 < |⟪w, projAction U xStar⟫|)}
                else ∅) ≤ (q : ℝ) * p_cross := fun β _ ↦ by
            refine (measureReal_biUnion_finset_le _ _).trans ?_
            have hk_ub : ∀ k ∈ (univ : Finset (Fin q)), (gaussianMeasure n).real
                (if ‖projAction U (ykOf β k) - projAction U xStar‖ ≤
                    1000 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) then
                  {w : Euc n | decide (√(n : ℝ) / 2 < |⟪w, projAction U (ykOf β k)⟫|) ≠
                    decide (√(n : ℝ) / 2 < |⟪w, projAction U xStar⟫|)}
                else ∅) ≤ p_cross := fun k _ ↦ by
              split_ifs with hd
              · exact final_lemma_sim_two_point hn hq hd
              · rw [measureReal_empty]; exact hp_cross_nonneg
            calc ∑ k ∈ (univ : Finset (Fin q)), _ ≤ ∑ _ ∈ (univ : Finset (Fin q)), p_cross :=
                  Finset.sum_le_sum hk_ub
              _ = (q : ℝ) * p_cross := by simp [nsmul_eq_mul]
          calc ∑ β ∈ (univ : Finset Bool), _ ≤ ∑ _ ∈ (univ : Finset Bool), (q : ℝ) * p_cross :=
                Finset.sum_le_sum hβ_ub
            _ = 2 * (q : ℝ) * p_cross := by simp [nsmul_eq_mul]; ring
        · have hB_emp : {y : ∀ _ : {j : Fin N // j = i}, Euc n | splitE.symm (y, z) ∈ B i} = ∅ := by
            ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro hy
            rw [hsymm_eq] at hy
            exact hz (((hinv_update (v₀ z) (y ⟨i, rfl⟩)).1).1 hy.1)
          rw [hB_emp, measure_empty]
          exact bot_le
      -- Integrate `hfiber_le` over `z`
      have hlint := (lintegral_mono (μ := Measure.pi fun _ : {j : Fin N // ¬ j = i} ↦
        gaussianMeasure n) hfiber_le).trans_eq
        (lintegral_const_mul _ (measurable_measure_prodMk_right
          ((MeasurableEquiv.piEquivPiSubtypeProd _ (· = i)).symm.measurable (hHit_m i))))
      have hpi_eq : @Measure.pi {j : Fin N // j = i} (fun _ ↦ Euc n)
          (Subtype.fintype fun x ↦ x = i) _ (fun _ ↦ gaussianMeasure n) =
          Measure.pi (fun _ : {j : Fin N // j = i} ↦ gaussianMeasure n) := by
        congr 1; exact Subsingleton.elim _ _
      dsimp only [μF] at hB_pi hH_pi
      simp_rw [hpi_eq] at hB_pi hH_pi
      have hlint' : (Measure.pi fun _ : Fin N ↦ gaussianMeasure n) (B i) ≤
          ENNReal.ofReal (2 * (q : ℝ) * p_cross) *
            (Measure.pi fun _ : Fin N ↦ gaussianMeasure n) Hit_i :=
        hB_pi.trans_le (hlint.trans_eq
          (congrArg (ENNReal.ofReal (2 * (q : ℝ) * p_cross) * ·) hH_pi.symm))
      have hfin : ENNReal.ofReal (2 * (q : ℝ) * p_cross) *
          (Measure.pi fun _ : Fin N ↦ gaussianMeasure n) Hit_i ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      have htr := ENNReal.toReal_mono hfin hlint'
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
      exact htr
    -- Sum `hBi_ub` over `i : Fin N` using `∑_i P(Hit_i) = E[seen.card] ≤ q^2`!
    have hcov_B : {v | ¬ eventE2 r T (U, g, v) ∧ eventE1 q r T (U, g, v)} ⊆
        ⋃ i ∈ (univ : Finset (Fin N)), B i := fun v ⟨hnE2, hE1⟩ ↦ by
      obtain ⟨i, β, k, hi, hd, hne⟩ := eventE1_and_not_eventE2_imp_crossing hT hE1 hnE2
      exact mem_biUnion (mem_univ i) ⟨hi, β, k, hd, hne⟩
    have hsum_Hit : ∑ i ∈ (univ : Finset (Fin N)),
        (nazarovDraw n N).real {v | i ∈ (simRunWith q r U g T (realBit U v) q).seen} ≤
        (q : ℝ) ^ 2 := by
      have hind : ∀ i : Fin N,
          (nazarovDraw n N).real {v | i ∈ (simRunWith q r U g T (realBit U v) q).seen} =
            ∫ v, ({w | i ∈ (simRunWith q r U g T (realBit U w) q).seen}.indicator
              (fun _ : Fin N → Euc n ↦ (1 : ℝ)) v)
              ∂nazarovDraw n N := fun i ↦ by
        rw [integral_indicator_const (1 : ℝ) (hHit_m i), smul_eq_mul, mul_one]
      simp_rw [hind]
      rw [← integral_finsetSum _ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hHit_m i)]
      have hpt : ∀ v : Fin N → Euc n,
          (∑ i ∈ (univ : Finset (Fin N)),
            {w | i ∈ (simRunWith q r U g T (realBit U w) q).seen}.indicator
              (fun _ : Fin N → Euc n ↦ (1 : ℝ)) v) ≤
          (q : ℝ) ^ 2 := fun v ↦ by
        have heq_card : (∑ i ∈ (univ : Finset (Fin N)),
            {w | i ∈ (simRunWith q r U g T (realBit U w) q).seen}.indicator
              (fun _ : Fin N → Euc n ↦ (1 : ℝ)) v) =
            (((simRunWith q r U g T (realBit U v) q).seen).card : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          have hsub := Finset.subset_univ (simRunWith q r U g T (realBit U v) q).seen
          rw [← Finset.sum_subset hsub (fun i _ hni ↦ by simp [hni])]
          exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
        rw [heq_card, sq, ← Nat.cast_mul]
        exact_mod_cast card_seen_simRunWith_le q r U g T (realBit U v) q
      calc ∫ v, _ ∂nazarovDraw n N
          ≤ ∫ _ : Fin N → Euc n, (q : ℝ) ^ 2 ∂nazarovDraw n N :=
            integral_mono
              (integrable_finsetSum _ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hHit_m i))
              (integrable_const _) hpt
        _ = (q : ℝ) ^ 2 := by simp
    calc (nazarovDraw n N).real {v | ¬ eventE2 r T (U, g, v) ∧ eventE1 q r T (U, g, v)}
        ≤ ∑ i ∈ (univ : Finset (Fin N)), (nazarovDraw n N).real (B i) :=
          (measureReal_mono hcov_B (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ i ∈ (univ : Finset (Fin N)),
            2 * (q : ℝ) * p_cross *
              (nazarovDraw n N).real {v | i ∈ (simRunWith q r U g T (realBit U v) q).seen} :=
          Finset.sum_le_sum fun i _ ↦ hBi_ub i
      _ = 2 * (q : ℝ) * p_cross *
            ∑ i ∈ (univ : Finset (Fin N)),
              (nazarovDraw n N).real {v | i ∈ (simRunWith q r U g T (realBit U v) q).seen} :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (q : ℝ) * p_cross * (q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_Hit (by positivity)
      _ = 2 * (q : ℝ) ^ (3 : ℕ) * p_cross := by ring
  -- Step 2: Integrate `hfixed_Ug` over `U ~ haarOrthogonal (2 * n)` and `g ~ nazarovDraw n N`
  have hEm : MeasurableSet {ω : OneSidedSample n N | ¬ eventE2 r T ω ∧ eventE1 q r T ω} :=
    (measurableSet_eventE2 r hT).compl.inter (measurableSet_eventE1 r hT)
  rw [measureReal_def, oneSidedMeasure_eq_prod, Measure.prod_apply hEm]
  have houter : ∀ U : OrthogonalGroup (2 * n),
      ((nazarovDraw n N).prod (nazarovDraw n N)) {gv | ¬ eventE2 r T (U, gv) ∧
        eventE1 q r T (U, gv)} ≤
        ENNReal.ofReal (2 * (q : ℝ) ^ (3 : ℕ) * p_cross) := fun U ↦ by
    have hUm : MeasurableSet {gv : (Fin N → Euc n) × (Fin N → Euc n) |
        ¬ eventE2 r T (U, gv) ∧ eventE1 q r T (U, gv)} :=
      hEm.preimage (measurable_const.prodMk measurable_id)
    rw [Measure.prod_apply hUm]
    have hinner : ∀ g : Fin N → Euc n,
        nazarovDraw n N {v | ¬ eventE2 r T (U, g, v) ∧ eventE1 q r T (U, g, v)} ≤
          ENNReal.ofReal (2 * (q : ℝ) ^ (3 : ℕ) * p_cross) := fun g ↦
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (hfixed_Ug U g)
    exact (lintegral_mono hinner).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  have hlint_outer : (∫⁻ U, ((nazarovDraw n N).prod (nazarovDraw n N))
      {gv | ¬ eventE2 r T (U, gv) ∧ eventE1 q r T (U, gv)} ∂haarOrthogonal (2 * n)) ≤
      ENNReal.ofReal (2 * (q : ℝ) ^ (3 : ℕ) * p_cross) :=
    (lintegral_mono houter).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  have htr := ENNReal.toReal_le_of_le_ofReal (by positivity) hlint_outer
  refine htr.trans_eq ?_
  dsimp [p_cross]; ring

/-! ### Theorem 10 (`thm:one-sided2`) & Theorem 1 (`thm:one-sided`, `intro.tex:56-60`) -/

/-- **Theorem 10 (`thm:one-sided2`, `one-sided-adaptive-2.tex:9-11`)**:
there exist an absolute constant $\varepsilon_0 > 0$ and $n_0 \in \mathbb{N}$ such that for every
$n \ge n_0$ and every $q \in \mathbb{N}$ with $q \le n^{0.05}$, no randomized $q$-query one-sided
$\varepsilon_0$-tester for convexity over $N(0, I_{2n})$ exists. -/
theorem oneSided_adaptive_lower_bound_even :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ q : ℕ, (q : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) →
      ∀ A : RandAdaptiveAlg (2 * n) q, ¬ IsOneSidedConvexityTester A ε₀ := by
  obtain ⟨c_prob, ε₀, hc_prob, hε₀, n_dist, hdist⟩ := oneSided_lem_distance
  refine ⟨ε₀, hε₀, ?_⟩
  -- Schedule `qMax n := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊` goes to `∞` and satisfies `qMax n ≤ n^{1/20}`
  let qMax : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
  have hqMax_top : Tendsto qMax atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp tendsto_natCast_atTop_atTop)
  have hqMax_ub : ∀ᶠ n : ℕ in atTop, (qMax n : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n _
    exact Nat.floor_le (by positivity)
  -- `80000 * (qMax n)^{3.5} * ln n / n^{1/4} → 0` since `(qMax n)^{3.5} ≤ n^{7/40}` and `7/40 - 1/4
  -- = -3/40 < 0`!
  have hev3_tend : Tendsto (fun n : ℕ ↦
      80000 * (qMax n : ℝ) ^ (3 : ℕ) * √(qMax n : ℝ) * Real.log (n : ℝ) /
        (n : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    -- Bound `log n ≤ 40 * n^{1/40}` for `n ≥ 1`, so expression `≤ 3200000 * n^{-1/20}`!
    have hpow_neg : Tendsto (fun n : ℕ ↦ 3200000 * ((n : ℝ) ^ (1 / 20 : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
          tendsto_natCast_atTop_atTop)).const_mul 3200000
    refine squeeze_zero' ?_ ?_ hpow_neg
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_nonneg (mul_nonneg (by positivity)
        (Real.log_nonneg (by exact_mod_cast hn))) (by positivity)
    · filter_upwards [eventually_ge_atTop 1, hqMax_ub] with n hn hqu
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hlog_40 : Real.log (n : ℝ) ≤ 40 * (n : ℝ) ^ (1 / 40 : ℝ) := by
        have h1 := Real.add_one_le_exp ((n : ℝ) ^ (1 / 40 : ℝ))
        have h40 := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.rpow_nonneg hn_pos.le (1 / 40 : ℝ)] :
            (n : ℝ) ^ (1 / 40 : ℝ) ≤ Real.exp ((n : ℝ) ^ (1 / 40 : ℝ))) 40
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
          show (1 / 40 : ℝ) * (40 : ℕ) = 1 by norm_num, Real.rpow_one, ← Real.exp_nat_mul] at h40
        have hlg := Real.log_le_log hn_pos h40
        rwa [Real.log_exp, Nat.cast_ofNat] at hlg
      have hq35 : (qMax n : ℝ) ^ (3 : ℕ) * √(qMax n : ℝ) ≤ (n : ℝ) ^ (7 / 40 : ℝ) := by
        have h1 : (qMax n : ℝ) ^ (3 : ℕ) ≤ ((n : ℝ) ^ (1 / 20 : ℝ)) ^ (3 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hqu 3
        have h2 : √(qMax n : ℝ) ≤ √((n : ℝ) ^ (1 / 20 : ℝ)) := Real.sqrt_le_sqrt hqu
        calc (qMax n : ℝ) ^ (3 : ℕ) * √(qMax n : ℝ)
            ≤ ((n : ℝ) ^ (1 / 20 : ℝ)) ^ (3 : ℕ) * √((n : ℝ) ^ (1 / 20 : ℝ)) :=
              mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
          _ = (n : ℝ) ^ (7 / 40 : ℝ) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 20 : ℝ)), Real.sqrt_eq_rpow,
                ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
              norm_num
      calc 80000 * (qMax n : ℝ) ^ (3 : ℕ) * √(qMax n : ℝ) * Real.log (n : ℝ) /
            (n : ℝ) ^ (1 / 4 : ℝ)
          = 80000 * ((qMax n : ℝ) ^ (3 : ℕ) * √(qMax n : ℝ)) * Real.log (n : ℝ) /
              (n : ℝ) ^ (1 / 4 : ℝ) := by ring
        _ ≤ 80000 * (n : ℝ) ^ (7 / 40 : ℝ) * (40 * (n : ℝ) ^ (1 / 40 : ℝ)) /
              (n : ℝ) ^ (1 / 4 : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hq35 (by norm_num)) hlog_40
                (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)) (by positivity)
        _ = 3200000 * ((n : ℝ) ^ (1 / 5 : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) := by
            have hadd : (n : ℝ) ^ (7 / 40 : ℝ) * (n : ℝ) ^ (1 / 40 : ℝ) =
              (n : ℝ) ^ (1 / 5 : ℝ) := by
              rw [← Real.rpow_add hn_pos]; norm_num
            rw [show 80000 * (n : ℝ) ^ (7 / 40 : ℝ) * (40 * (n : ℝ) ^ (1 / 40 : ℝ)) /
              (n : ℝ) ^ (1 / 4 : ℝ) =
              3200000 * (((n : ℝ) ^ (7 / 40 : ℝ) * (n : ℝ) ^ (1 / 40 : ℝ)) /
                (n : ℝ) ^ (1 / 4 : ℝ)) by ring, hadd]
        _ = 3200000 * ((n : ℝ) ^ (1 / 20 : ℝ))⁻¹ := by
            rw [← Real.rpow_sub hn_pos, show (1 / 5 : ℝ) - 1 / 4 = -(1 / 20 : ℝ) by norm_num,
              Real.rpow_neg hn_pos.le]
  -- Also uniform `o(1)` bound from `oneSided_lem_ev1` does not depend on `T`!
  -- Wait: `oneSided_lem_ev1` takes a sequence `T : ∀ n, DetAdaptiveAlg (2 * n)`.
  -- If for arbitrarily large `n` some tester `A` existed, we could pick a sequence — OR directly by
  -- contradiction!
  by_contra hcontra
  push Not at hcontra
  -- `hcontra : ∀ n₀, ∃ n ≥ n₀, ∃ q, q ≤ n^{1/20} ∧ ∃ A, IsOneSidedConvexityTester A ε₀`
  -- Extract for EVERY `n` either a counterexample tree `T n` of depth `≤ qMax n` (when one exists)
  -- or `.leaf true`!
  classical
  have hex_tree : ∀ n : ℕ,
      (∃ q : ℕ, (q : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) ∧
        ∃ A : RandAdaptiveAlg (2 * n) q, IsOneSidedConvexityTester A ε₀) →
      n_dist ≤ n →
      ∃ T : DetAdaptiveAlg (2 * n), T.depth ≤ qMax n ∧ IsDetOneSided T ∧
        2 / 3 * c_prob ≤ (oneSidedMeasure n (nazarovDefaultN n)).real
          {ω | evalSet T (oneSidedSet (oneSidedRadius n (nazarovDefaultN n)) ω) = false} := by
    rintro n ⟨q, hqu, A, hA⟩ hnd
    set N := nazarovDefaultN n
    set r := oneSidedRadius n N
    have hinst : Measurable fun p : OneSidedSample n N × Euc (2 * n) ↦
        decide (p.2 ∈ oneSidedSet r p.1) := by
      have hdec : (fun p : OneSidedSample n N × Euc (2 * n) ↦ decide (p.2 ∈ oneSidedSet r p.1)) =
          fun p ↦ if p ∈ {q : OneSidedSample n N × Euc (2 * n) | q.2 ∈ oneSidedSet r q.1}
            then true else false := by
        funext p; by_cases hp : p.2 ∈ oneSidedSet r p.1 <;> simp [hp]
      rw [hdec]
      exact Measurable.ite (measurableSet_uncurry_oneSidedSet n N r)
        measurable_const measurable_const
    -- Note `{ω | ε₀ ≤ distToConvex (oneSidedSet r ω)}` may not be visibly Borel-measurable;
    -- recall in `oneSided_lem_p_enough` (`oneSided_lem_distance`), wait: check if
    -- `oneSided_adaptive_distinguish` needs `MeasurableSet G`!
    -- Even simpler: by `ae_isDetOneSided_of_isOneSidedConvexityTester hA`, for each `ω` with `ε₀ ≤
    -- distToConvex`, `A.rejectProb ≥ 2/3`!
    -- Wait: let's check measurability of `ω ↦ A.rejectProb (oneSidedSet r ω)`: IT IS MEASURABLE by
    -- `A.measurable_evalSet_prod hinst`!!
    -- So set `G := {ω | 2 / 3 ≤ A.rejectProb (oneSidedSet r ω)}`!! `G` IS MEASURABLE AND CONTAINS
    -- `{ω | ε₀ ≤ distToConvex ...}`, SO `c_prob ≤ Pno.real G`!!
    let G : Set (OneSidedSample n N) := {ω | 2 / 3 ≤ A.rejectProb (oneSidedSet r ω)}
    have hGm : MeasurableSet G := by
      have hmr : Measurable fun ω : OneSidedSample n N ↦ A.rejectProb (oneSidedSet r ω) := by
        simp only [RandAdaptiveAlg.rejectProb_eq_measureReal, measureReal_def]
        exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right
          ((A.measurable_evalSet_prod hinst) (measurableSet_singleton false)))
      exact measurableSet_le measurable_const hmr
    have hpG : c_prob ≤ (oneSidedMeasure n N).real G :=
      (hdist n hnd).trans (measureReal_mono fun ω hω ↦ hA.2 _ hω)
    -- Fubini directly on `R := {(c, ω) | ω ∈ G ∧ evalSet (A.tree c) (oneSidedSet r ω) = false}`!
    have hae := ae_isDetOneSided_of_isOneSidedConvexityTester hA
    let R : Set (A.State × OneSidedSample n N) :=
      {p | p.2 ∈ G ∧ evalSet (A.tree p.1) (oneSidedSet r p.2) = false}
    have hRm : MeasurableSet R :=
      (hGm.preimage measurable_snd).inter
        ((A.measurable_evalSet_prod hinst) (measurableSet_singleton false))
    let fCoin : A.State → ℝ := fun c ↦ (oneSidedMeasure n N).real {ω | (c, ω) ∈ R}
    let fInst : OneSidedSample n N → ℝ :=
      fun ω ↦ if ω ∈ G then A.rejectProb (oneSidedSet r ω) else 0
    have hfCoin_m : Measurable fCoin :=
      ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hRm)
    have hfCoin_i : Integrable fCoin A.coin :=
      Integrable.of_bound hfCoin_m.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hfInst_m : Measurable fInst := by
      have heq : fInst = fun ω ↦ (A.coin {c | (c, ω) ∈ R}).toReal := funext fun ω ↦ by
        by_cases hω : ω ∈ G <;>
          simp [fInst, R, hω, RandAdaptiveAlg.rejectProb_eq_measureReal, measureReal_def]
      rw [heq]
      exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right hRm)
    have hfInst_i : Integrable fInst (oneSidedMeasure n N) :=
      Integrable.of_bound hfInst_m.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        by_cases hω : ω ∈ G
        · simp only [fInst, hω, ↓reduceIte, RandAdaptiveAlg.rejectProb_eq_measureReal,
            Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one
        · simp [fInst, hω])
    have hFub : ∫ c, fCoin c ∂A.coin = ∫ ω, fInst ω ∂oneSidedMeasure n N := by
      have hi1 : ∫ c, fCoin c ∂A.coin = ((A.coin.prod (oneSidedMeasure n N)) R).toReal := by
        unfold fCoin; simp only [measureReal_def]
        exact (integral_toReal (measurable_measure_prodMk_left hRm).aemeasurable
          (ae_of_all _ fun _ ↦ measure_lt_top _ _)).trans
          (congrArg ENNReal.toReal (Measure.prod_apply hRm).symm)
      have hi2 : ∫ ω, fInst ω ∂oneSidedMeasure n N =
          ((A.coin.prod (oneSidedMeasure n N)) R).toReal := by
        have heq : fInst = fun ω ↦ (A.coin {c | (c, ω) ∈ R}).toReal := funext fun ω ↦ by
          by_cases hω : ω ∈ G <;>
          simp [fInst, R, hω, RandAdaptiveAlg.rejectProb_eq_measureReal, measureReal_def]
        rw [heq]
        exact (integral_toReal (measurable_measure_prodMk_right hRm).aemeasurable
          (ae_of_all _ fun _ ↦ measure_lt_top _ _)).trans
          (congrArg ENNReal.toReal (Measure.prod_apply_symm hRm).symm)
      exact hi1.trans hi2.symm
    have hlb : 2 / 3 * c_prob ≤ ∫ ω, fInst ω ∂oneSidedMeasure n N := by
      have hpt : ∀ ω, 2 / 3 * G.indicator (1 : OneSidedSample n N → ℝ) ω ≤ fInst ω := fun ω ↦ by
        by_cases hω : ω ∈ G
        · simp only [hω, indicator_of_mem, Pi.one_apply, mul_one, fInst, ↓reduceIte]
          exact hω
        · simp [hω, fInst]
      calc 2 / 3 * c_prob ≤ 2 / 3 * (oneSidedMeasure n N).real G := by gcongr
        _ = ∫ ω, 2 / 3 * G.indicator (1 : OneSidedSample n N → ℝ) ω ∂oneSidedMeasure n N := by
            rw [integral_const_mul, integral_indicator_one hGm]
        _ ≤ _ := integral_mono (((integrable_const _).indicator hGm).const_mul _) hfInst_i hpt
    let S1 : Set A.State :=
      {c | ∀ P : RatPolyhedron (2 * n), evalSet (A.tree c) (evalRatPolyhedron P) = true}
    have hS1m : MeasurableSet S1 := by
      rw [show S1 = ⋂ P, {c | evalSet (A.tree c) (evalRatPolyhedron P) = true} by ext; simp [S1]]
      exact MeasurableSet.iInter fun P ↦
        (A.measurable_evalSet_of_measurableSet (measurableSet_evalRatPolyhedron P))
          (measurableSet_singleton true)
    have hint_ind : ∫ c, S1.indicator fCoin c ∂A.coin = ∫ c, fCoin c ∂A.coin :=
      integral_congr_ae (by
        filter_upwards [hae] with c hc
        have hc' : c ∈ S1 := (isDetOneSided_iff_forall_ratPolyhedron (A.tree c)).1 hc
        simp [hc'])
    obtain ⟨c₀, hc₀⟩ := exists_ge_integral_prob A.coin (hfCoin_i.indicator hS1m)
    have hq_le_qMax : q ≤ qMax n := Nat.le_floor hqu
    by_cases hmem : c₀ ∈ S1
    · refine ⟨A.tree c₀, (A.depth_le c₀).trans hq_le_qMax,
        (isDetOneSided_iff_forall_ratPolyhedron _).2 hmem, ?_⟩
      exact (hlb.trans_eq hFub.symm).trans ((hint_ind.symm.le.trans hc₀).trans <| by
        rw [indicator_of_mem hmem]; exact measureReal_mono fun ω hω ↦ hω.2)
    · exfalso
      have h0 : S1.indicator fCoin c₀ = 0 := indicator_of_notMem hmem fCoin
      linarith [hlb, hFub, hint_ind, hc₀, h0, show 0 < 2 / 3 * c_prob by positivity]
  let Tseq : ∀ n : ℕ, DetAdaptiveAlg (2 * n) := fun n ↦
    if h : (∃ q : ℕ, (q : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) ∧
        ∃ A : RandAdaptiveAlg (2 * n) q, IsOneSidedConvexityTester A ε₀) ∧ n_dist ≤ n then
      (hex_tree n h.1 h.2).choose
    else .leaf true
  have hTseq_depth : ∀ n : ℕ, (Tseq n).depth ≤ qMax n := fun n ↦ by
    dsimp [Tseq]
    split_ifs with h
    · exact (hex_tree n h.1 h.2).choose_spec.1
    · simp
  -- Apply `oneSided_lem_ev1` to `Tseq`!
  have hev1 := oneSided_lem_ev1 hqMax_top hqMax_ub Tseq hTseq_depth
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.1 (hev1.eventually (lt_mem_nhds (by linarith : 1 - c_prob / 3 < 1)))
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.1 (hev3_tend.eventually (gt_mem_nhds (by positivity : 0 < c_prob / 6)))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 (hqMax_top.eventually (eventually_ge_atTop 1))
  obtain ⟨n, hn_big, q, hqu, A, hA⟩ := hcontra (max (max n_dist 16) (max N₁ (max N₂ N₃)))
  have hnd : n_dist ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_big
  have hn16 : 16 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_big
  have hnN1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_big
  have hnN2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) hn_big)
  have hnN3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) hn_big)
  have hcond : (∃ q : ℕ, (q : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) ∧
      ∃ A : RandAdaptiveAlg (2 * n) q, IsOneSidedConvexityTester A ε₀) ∧ n_dist ≤ n :=
    ⟨⟨q, hqu, A, hA⟩, hnd⟩
  have hT_eq : Tseq n = (hex_tree n hcond.1 hcond.2).choose := by
    dsimp only [Tseq]; split_ifs; rfl
  obtain ⟨hTn_dep, hTn_1s, hTn_rej⟩ := (hex_tree n hcond.1 hcond.2).choose_spec
  rw [← hT_eq] at hTn_dep hTn_1s hTn_rej
  set N := nazarovDefaultN n
  set r := oneSidedRadius n N
  -- By Lemma 14, `{evalSet = false} ⊆ {¬ E1} ∪ {¬ E2 ∧ E1}`!
  have hsub_rej : {ω : OneSidedSample n N | evalSet (Tseq n) (oneSidedSet r ω) = false} ⊆
      {ω | eventE1 (qMax n) r (Tseq n) ω}ᶜ ∪
        {ω | ¬ eventE2 r (Tseq n) ω ∧ eventE1 (qMax n) r (Tseq n) ω} := fun ω hrej ↦ by
    have hnE2 := oneSided_lem_reject_and_E2 hTn_1s hrej
    by_cases hE1 : eventE1 (qMax n) r (Tseq n) ω
    · exact Or.inr ⟨hnE2, hE1⟩
    · exact Or.inl hE1
  have hp_notE1 : (oneSidedMeasure n N).real {ω | eventE1 (qMax n) r (Tseq n) ω}ᶜ < c_prob / 3 := by
    rw [probReal_compl_eq_one_sub (measurableSet_eventE1 r hTn_dep)]
    linarith [hN₁ n hnN1]
  have hp_ev3 := (oneSided_lem_ev3 (N := N) hn16 (hN₃ n hnN3) r hTn_dep).trans_lt (hN₂ n hnN2)
  have hrej_ub := (hTn_rej.trans (measureReal_mono hsub_rej)).trans (measureReal_union_le _ _)
  linarith

/-- **Theorem 1 (`thm:one-sided`, `intro.tex:56-60`)**:
there exist absolute constants $\varepsilon_0 > 0$, $c > 0$ ($c = 1/25$), and $n_0 \in \mathbb{N}$
such that for every $n \ge n_0$ and every $q \in \mathbb{N}$ with $q \le n^c$, no randomized
(potentially adaptive) $q$-query one-sided $\varepsilon_0$-tester for convexity over $N(0, I_n)$
exists. -/
theorem oneSided_adaptive_lower_bound :
    ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ q : ℕ, (q : ℝ) ≤ (n : ℝ) ^ c →
      ∀ A : RandAdaptiveAlg n q, ¬ IsOneSidedConvexityTester A ε₀ := by
  obtain ⟨ε₀, hε₀, m₀, hm₀⟩ := oneSided_adaptive_lower_bound_even
  -- For `m = n / 2` and `n ≥ max (2 * m₀ + 2) 1024`, `n^{1/25} ≤ (n / 2)^{1/20}` since `3^5 ≤
  -- 1024^{1/4}`!
  refine ⟨ε₀, 1 / 25, hε₀, by norm_num, max (2 * m₀ + 2) 20000, fun n hn q hq A hA ↦ ?_⟩
  set m := n / 2
  have hm_ge : m₀ ≤ m := by
    have : 2 * m₀ + 2 ≤ n := le_trans (le_max_left _ _) hn
    omega
  have hn_20000 : 20000 ≤ n := le_trans (le_max_right _ _) hn
  have h2m_le : 2 * m ≤ n := Nat.mul_div_le n 2
  have hn_le_3m : (n : ℝ) ≤ 3 * (m : ℝ) := by
    have : n ≤ 3 * m := by omega
    exact_mod_cast this
  have hq_m : (q : ℝ) ≤ (m : ℝ) ^ (1 / 20 : ℝ) := by
    -- `(n : ℝ)^{1/25} ≤ (3 m)^{1/25} ≤ m^{1/20}` iff `3^4 ≤ m^{1/5}`, i.e., `81^5 ≤ m`?
    -- Check: `(n / 3) ≤ m`, so `(n : ℝ)^{1/25} ≤ (m : ℝ)^{1/20}` iff `n^4 ≤ m^5`!
    -- For `n ≥ 20000`, `m ≥ n / 3`, `m^5 ≥ n^5 / 243 ≥ n^4 * (20000 / 243) ≥ n^4`!!
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn4_le_m5 : (n : ℝ) ^ (4 : ℕ) ≤ (m : ℝ) ^ (5 : ℕ) := by
      have hm_lb : (n : ℝ) / 3 ≤ (m : ℝ) := by linarith
      have hpow5 := pow_le_pow_left₀ (by positivity) hm_lb 5
      have hn20k : (243 : ℝ) ≤ (n : ℝ) := by
        have : (20000 : ℝ) ≤ n := by exact_mod_cast hn_20000
        linarith
      calc (n : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) ^ (4 : ℕ) * ((n : ℝ) / 243) :=
            le_mul_of_one_le_right (by positivity) (by rw [one_le_div (by norm_num)]; exact hn20k)
        _ = ((n : ℝ) / 3) ^ (5 : ℕ) := by ring
        _ ≤ (m : ℝ) ^ (5 : ℕ) := hpow5
    have hrpow : (n : ℝ) ^ (1 / 25 : ℝ) ≤ (m : ℝ) ^ (1 / 20 : ℝ) := by
      have h100 := Real.rpow_le_rpow (by positivity) hn4_le_m5 (by norm_num : (0 : ℝ) ≤ 1 / 100)
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_mul hm_pos.le] at h100
      norm_num at h100
      exact h100
    exact hq.trans hrpow
  exact hm₀ m hm_ge q hq_m (A.pullbackProjFirst h2m_le) (hA.pullback h2m_le)

end Papers.arxiv_2410_17958
