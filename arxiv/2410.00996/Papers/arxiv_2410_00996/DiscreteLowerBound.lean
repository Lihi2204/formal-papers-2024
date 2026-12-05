module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Kasper Green Larsen, André
   Nusser, Eva Rotenberg, Yanheng Wang, "Approximating Klee's Measure Problem and a Lower Bound
   for Union Volume Estimation", arXiv:2410.00996, https://arxiv.org/abs/2410.00996. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00996.OracleTree

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Union Volume Query Lower Bound (Section 5)

This module completes Section 5 of Bringmann, Larsen, Nusser, Rotenberg, and Wang
(*"Approximating Klee's Measure Problem and a Lower Bound for Union Volume Estimation"*,
`arXiv:2410.00996`, `main-arxiv.tex:727-779`): reducing per-block bit accesses of Algorithm 3
to Lemma 7 (`lem_mini_game`) and proving the discrete `Ω(n / ε²)` query lower bound
(`lem_discrete_lowerbound`) via Lemma 6 (`lem_gap_hamming`).

## Main definitions

* `Papers.arxiv_2410_00996.discreteLowerBoundConst`: explicit constant
  `δ / (720 · 2^{9/δ}) > 0`.

## Main results

* `Papers.arxiv_2410_00996.lem_discrete_lowerbound`: every randomized `q`-query algorithm
  `(1 + ε)`-approximating the union cardinality of any `2n` equiponderous subsets of `ℤ^2`
  with probability `≥ 2/3` requires `q ≥ discreteLowerBoundConst · (n / ε²)`.
-/

public section

namespace Papers.arxiv_2410_00996

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

/-! ## Per-block Reduction to Lemma 7 (`lem:mini-game`) and Discrete Lower Bound -/

/-- Replace block `(side₀, j₀)`'s permutation and first `m'` coins inside
`r₀ : OracleRand n ℓ q`. -/
private def patchOracleRand {n ℓ q m' : ℕ} (r₀ : OracleRand n ℓ q) (side₀ : Bool) (j₀ : Fin ℓ)
    (π_new : Equiv.Perm (Fin n)) (c_new : Fin m' → Fin (n + 1)) : OracleRand n ℓ q where
  perms sd j := if sd = side₀ ∧ j = j₀ then π_new else r₀.perms sd j
  bs := r₀.bs
  coins sd j t :=
    if h : sd = side₀ ∧ j = j₀ ∧ t.1 < m' then c_new ⟨t.1, h.2.2⟩ else r₀.coins sd j t

/-- Deterministic all-`"no"` simulation of `alg` on block `(side₀, j₀)`: whenever a query hits
`(side₀, j₀)`, Arthur records the corresponding `MerlinRequest` (`random` or `probe i s`) and
feeds the `"no"` response back to `alg` (`main-arxiv.tex:766`). -/
private def blockNoSim {Ω : Type*} [MeasurableSpace Ω] {n ℓ q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω (2 * n) (ℤ × ℤ) q)
    (ω : Ω) (r₀ : OracleRand n ℓ q) (x y : SignVec ℓ) (side₀ : Bool) (j₀ : Fin ℓ) :
    (k : ℕ) → k ≤ q → OracleState ℓ k × List (MerlinRequest n)
  | 0, _ => (⟨Fin.elim0, fun _ _ ↦ 0, fun _ _ ↦ false⟩, [])
  | k + 1, hk =>
      let prev := blockNoSim alg ω r₀ x y side₀ j₀ k (Nat.le_of_succ_le hk)
      let st := prev.1
      let reqs := prev.2
      let cmd := alg.step ⟨k, hk⟩ (ω, st.resps)
      let vec : Bool → SignVec ℓ := fun sd ↦ if sd then y else x
      match cmd with
      | .askVolume _ =>
          (⟨Fin.snoc st.resps (.volResp (((n + 1) * ℓ : ℕ) : ℝ)), st.hits, st.accessed⟩, reqs)
      | .askSample idx =>
          let (side, i) := splitSideIdx idx
          let (j, s) := r₀.bs ⟨k, hk⟩
          let hit := st.hits side j
          let hits' := fun sd j' ↦ if sd = side ∧ j' = j then hit + 1 else st.hits sd j'
          if side = side₀ ∧ j = j₀ then
            (⟨Fin.snoc st.resps (.sampleResp ((((j.1 + 1) * n + (s.1 + 1) : ℕ) : ℤ), (0 : ℤ))),
              hits', st.accessed⟩, reqs ++ [.random])
          else
            let c : Fin (n + 1) :=
              if hr : hit < q then r₀.coins side j ⟨hit, hr⟩ else ⟨0, Nat.succ_pos n⟩
            let pt := oracleSamplePt (r₀.perms side) (vec side) i j s c
            let acc' := fun sd j' ↦
              if sd = side ∧ j' = j ∧ c.1 = 0 then true else st.accessed sd j'
            (⟨Fin.snoc st.resps (.sampleResp pt), hits', acc'⟩, reqs)
      | .askContains p idx =>
          let (side, i) := splitSideIdx idx
          if p ∈ baseRow n ℓ then
            (⟨Fin.snoc st.resps (.containsResp true), st.hits, st.accessed⟩, reqs)
          else
            match decodeBlockShift n ℓ p.1 with
            | none => (⟨Fin.snoc st.resps (.containsResp false), st.hits, st.accessed⟩, reqs)
            | some (j, s) =>
                let hit := st.hits side j
                let hits' := fun sd j' ↦ if sd = side ∧ j' = j then hit + 1 else st.hits sd j'
                if side = side₀ ∧ j = j₀ then
                  (⟨Fin.snoc st.resps (.containsResp false), hits', st.accessed⟩,
                    reqs ++ [.probe i s])
                else if r₀.perms side j i = s then
                  let ans := decide ((vec side j : ℤ) = p.2)
                  let acc' := fun sd j' ↦ if sd = side ∧ j' = j then true else st.accessed sd j'
                  (⟨Fin.snoc st.resps (.containsResp ans), hits', acc'⟩, reqs)
                else
                  (⟨Fin.snoc st.resps (.containsResp false), hits', st.accessed⟩, reqs)

private theorem blockNoSim_length_eq_hits {Ω : Type*} [MeasurableSpace Ω] {n ℓ q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω (2 * n) (ℤ × ℤ) q)
    (ω : Ω) (r₀ : OracleRand n ℓ q) (x y : SignVec ℓ) (side₀ : Bool) (j₀ : Fin ℓ) :
    ∀ (k : ℕ) (hk : k ≤ q),
      (blockNoSim alg ω r₀ x y side₀ j₀ k hk).2.length =
        (blockNoSim alg ω r₀ x y side₀ j₀ k hk).1.hits side₀ j₀
  | 0, _ => rfl
  | k + 1, hk => by
      have ih := blockNoSim_length_eq_hits alg ω r₀ x y side₀ j₀ k (Nat.le_of_succ_le hk)
      simp only [blockNoSim]
      set prev := blockNoSim alg ω r₀ x y side₀ j₀ k (Nat.le_of_succ_le hk)
      cases alg.step ⟨k, hk⟩ (ω, prev.1.resps) with
      | askVolume _ => exact ih
      | askSample idx =>
          dsimp only
          by_cases h : (splitSideIdx idx).1 = side₀ ∧ (r₀.bs ⟨k, hk⟩).1 = j₀
          · simp [h, ih]
          · have h' : ¬ (side₀ = (splitSideIdx idx).1 ∧ j₀ = (r₀.bs ⟨k, hk⟩).1) := fun ⟨h1, h2⟩ ↦
              h ⟨h1.symm, h2.symm⟩
            simp [h, h', ih]
      | askContains p idx =>
          dsimp only
          by_cases hR : p ∈ baseRow n ℓ
          · simp [hR, ih]
          · simp only [hR, ↓reduceIte]
            cases decodeBlockShift n ℓ p.1 with
            | none => exact ih
            | some js =>
                dsimp only
                by_cases h : (splitSideIdx idx).1 = side₀ ∧ js.1 = j₀
                · simp [h, ih]
                · have h' : ¬ (side₀ = (splitSideIdx idx).1 ∧ j₀ = js.1) := fun ⟨h1, h2⟩ ↦
                    h ⟨h1.symm, h2.symm⟩
                  simp only [h, ↓reduceIte]
                  split_ifs <;> simp [h', ih]

/-- Non-adaptive `ArthurStrategy` extracting the `t`-th request from `blockNoSim` (padded with
`.random` if fewer than `t + 1` hits occur). -/
private def blockArthurStrategy {Ω : Type*} [MeasurableSpace Ω] {n ℓ q m' : ℕ}
    (alg : RandomizedUnionQueryAlg Ω (2 * n) (ℤ × ℤ) q)
    (x y : SignVec ℓ) (side₀ : Bool) (j₀ : Fin ℓ) :
    ArthurStrategy (Ω × OracleRand n ℓ q) n m' where
  chooseReq t p _ :=
    (blockNoSim alg p.1 p.2 x y side₀ j₀ q le_rfl).2.getD t.1 .random
  measurable_chooseReq t _ := by
    refine measurable_from_prod_countable_left fun r₀ ↦ ?_
    let _ : MeasurableSpace (List (MerlinRequest n)) := ⊤
    have : MeasurableSingletonClass (List (MerlinRequest n)) := ⟨fun _ ↦ trivial⟩
    have hcnt_req : Countable (MerlinRequest n) :=
      Function.Injective.countable
        (f := fun req : MerlinRequest n ↦
          match req with
          | .random => (Sum.inl () : Unit ⊕ Fin n × Fin n)
          | .probe i s => Sum.inr (i, s))
        (fun a b h ↦ by cases a <;> cases b <;> simp_all)
    have haux : ∀ (k : ℕ) (hk : k ≤ q),
        Measurable (fun ω : Ω ↦ (blockNoSim alg ω r₀ x y side₀ j₀ k hk).1.resps) ∧
        Measurable (fun ω : Ω ↦ (blockNoSim alg ω r₀ x y side₀ j₀ k hk).1.hits) ∧
        Measurable (fun ω : Ω ↦ (blockNoSim alg ω r₀ x y side₀ j₀ k hk).2) := by
      intro k hk
      induction k with
      | zero => exact ⟨measurable_const, measurable_const, measurable_const⟩
      | succ k' ih =>
          rcases ih (Nat.le_of_succ_le hk) with ⟨hresps, hhits, hreqs⟩
          have hcmd : Measurable fun ω : Ω ↦
              alg.step ⟨k', hk⟩ (ω, (blockNoSim alg ω r₀ x y side₀ j₀ k'
                (Nat.le_of_succ_le hk)).1.resps) :=
            (alg.measurable_step ⟨k', hk⟩).comp (measurable_id.prodMk hresps)
          have hdisc_cmd : DiscreteMeasurableSpace (UnionQueryCmd (2 * n) (ℤ × ℤ)) :=
            discreteMeasurableSpace_unionQueryCmd_int (2 * n)
          have hcnt_cmd : Countable (UnionQueryCmd (2 * n) (ℤ × ℤ)) :=
            (unionQueryCmdEquiv (2 * n) (ℤ × ℤ)).countable_iff.mpr inferInstance
          have hdisc_triple : DiscreteMeasurableSpace
              (UnionQueryCmd (2 * n) (ℤ × ℤ) × (Bool → Fin ℓ → ℕ) × List (MerlinRequest n)) :=
            ⟨fun s ↦ (Set.to_countable s).measurableSet⟩
          have hpair : Measurable fun ω : Ω ↦
              (alg.step ⟨k', hk⟩ (ω, (blockNoSim alg ω r₀ x y side₀ j₀ k'
                (Nat.le_of_succ_le hk)).1.resps),
               (blockNoSim alg ω r₀ x y side₀ j₀ k' (Nat.le_of_succ_le hk)).1.hits,
               (blockNoSim alg ω r₀ x y side₀ j₀ k' (Nat.le_of_succ_le hk)).2) :=
            hcmd.prodMk (hhits.prodMk hreqs)
          have hresp_step : Measurable fun ω : Ω ↦
              (blockNoSim alg ω r₀ x y side₀ j₀ (k' + 1) hk).1.resps (Fin.last k') := by
            let fResp : UnionQueryCmd (2 * n) (ℤ × ℤ) × (Bool → Fin ℓ → ℕ) ×
                List (MerlinRequest n) → UnionQueryResp (ℤ × ℤ) := fun z ↦
              let vec : Bool → SignVec ℓ := fun sd ↦ if sd then y else x
              match z.1 with
              | .askVolume _ => .volResp (((n + 1) * ℓ : ℕ) : ℝ)
              | .askSample idx =>
                  let (side, i) := splitSideIdx idx
                  let (j, s) := r₀.bs ⟨k', hk⟩
                  if side = side₀ ∧ j = j₀ then
                    .sampleResp ((((j.1 + 1) * n + (s.1 + 1) : ℕ) : ℤ), (0 : ℤ))
                  else
                    let hit := z.2.1 side j
                    let c : Fin (n + 1) :=
                      if hr : hit < q then r₀.coins side j ⟨hit, hr⟩ else ⟨0, Nat.succ_pos n⟩
                    .sampleResp (oracleSamplePt (r₀.perms side) (vec side) i j s c)
              | .askContains p idx =>
                  let (side, i) := splitSideIdx idx
                  if p ∈ baseRow n ℓ then .containsResp true
                  else match decodeBlockShift n ℓ p.1 with
                  | none => .containsResp false
                  | some (j, s) =>
                      if side = side₀ ∧ j = j₀ then .containsResp false
                      else if r₀.perms side j i = s then
                        .containsResp (decide ((vec side j : ℤ) = p.2))
                      else .containsResp false
            have heq : (fun ω : Ω ↦ (blockNoSim alg ω r₀ x y side₀ j₀ (k' + 1) hk).1.resps
                (Fin.last k')) =
                fResp ∘ fun ω ↦
                  (alg.step ⟨k', hk⟩ (ω, (blockNoSim alg ω r₀ x y side₀ j₀ k'
                    (Nat.le_of_succ_le hk)).1.resps),
                   (blockNoSim alg ω r₀ x y side₀ j₀ k' (Nat.le_of_succ_le hk)).1.hits,
                   (blockNoSim alg ω r₀ x y side₀ j₀ k' (Nat.le_of_succ_le hk)).2) := by
              funext ω; simp only [Function.comp_apply, blockNoSim, fResp]
              cases alg.step ⟨k', hk⟩ _ with
              | askVolume _ => simp
              | askSample idx =>
                  dsimp only
                  by_cases hEq : (splitSideIdx idx).1 = side₀ ∧ (r₀.bs ⟨k', hk⟩).1 = j₀ <;>
                    simp [hEq]
              | askContains p idx =>
                  dsimp only
                  by_cases hR : p ∈ baseRow n ℓ
                  · simp [hR]
                  · simp only [hR, ↓reduceIte]
                    cases decodeBlockShift n ℓ p.1 with
                    | none => simp
                    | some js =>
                        dsimp only
                        by_cases hEq : (splitSideIdx idx).1 = side₀ ∧ js.1 = j₀
                        · simp [hEq]
                        · simp only [hEq, ↓reduceIte]
                          by_cases hπ : r₀.perms (splitSideIdx idx).1 js.1 (splitSideIdx idx).2 =
                              js.2 <;> simp [hπ]
            rw [heq]
            exact (Measurable.of_discrete (f := fResp)).comp hpair
          refine ⟨?_, ?_, ?_⟩
          · refine Measurable.of_eval fun j ↦ ?_
            refine Fin.lastCases hresp_step (fun i ↦ ?_) j
            have heq : (fun ω : Ω ↦ (blockNoSim alg ω r₀ x y side₀ j₀ (k' + 1) hk).1.resps
                i.castSucc) =
                fun ω ↦ (blockNoSim alg ω r₀ x y side₀ j₀ k' (Nat.le_of_succ_le hk)).1.resps i := by
              funext ω; simp only [blockNoSim]
              cases alg.step ⟨k', hk⟩ _ with
              | askVolume _ => simp
              | askSample idx =>
                  dsimp only
                  by_cases hEq : (splitSideIdx idx).1 = side₀ ∧ (r₀.bs ⟨k', hk⟩).1 = j₀ <;>
                    simp [hEq]
              | askContains p idx =>
                  dsimp only
                  by_cases hR : p ∈ baseRow n ℓ
                  · simp [hR]
                  · simp only [hR, ↓reduceIte]
                    cases decodeBlockShift n ℓ p.1 with
                    | none => simp
                    | some js =>
                        dsimp only
                        by_cases hEq : (splitSideIdx idx).1 = side₀ ∧ js.1 = j₀
                        · simp [hEq]
                        · simp only [hEq, ↓reduceIte]
                          by_cases hπ : r₀.perms (splitSideIdx idx).1 js.1 (splitSideIdx idx).2 =
                              js.2 <;> simp [hπ]
            rw [heq]; exact (measurable_pi_apply i).comp hresps
          · let fHits : UnionQueryCmd (2 * n) (ℤ × ℤ) × (Bool → Fin ℓ → ℕ) ×
                List (MerlinRequest n) → (Bool → Fin ℓ → ℕ) := fun z ↦
              match z.1 with
              | .askVolume _ => z.2.1
              | .askSample idx =>
                  let (side, _) := splitSideIdx idx
                  let (j, _) := r₀.bs ⟨k', hk⟩
                  fun sd j' ↦ if sd = side ∧ j' = j then z.2.1 side j + 1 else z.2.1 sd j'
              | .askContains p idx =>
                  let (side, _) := splitSideIdx idx
                  if p ∈ baseRow n ℓ then z.2.1
                  else match decodeBlockShift n ℓ p.1 with
                  | none => z.2.1
                  | some (j, _) =>
                      fun sd j' ↦ if sd = side ∧ j' = j then z.2.1 side j + 1 else z.2.1 sd j'
            have heq : (fun ω : Ω ↦ (blockNoSim alg ω r₀ x y side₀ j₀ (k' + 1) hk).1.hits) =
                fHits ∘ fun ω ↦
                  (alg.step ⟨k', hk⟩ (ω, (blockNoSim alg ω r₀ x y side₀ j₀ k'
                    (Nat.le_of_succ_le hk)).1.resps),
                   (blockNoSim alg ω r₀ x y side₀ j₀ k' (Nat.le_of_succ_le hk)).1.hits,
                   (blockNoSim alg ω r₀ x y side₀ j₀ k' (Nat.le_of_succ_le hk)).2) := by
              funext ω; simp only [Function.comp_apply, blockNoSim, fHits]
              cases alg.step ⟨k', hk⟩ _ with
              | askVolume _ => rfl
              | askSample idx =>
                  dsimp only
                  by_cases hEq : (splitSideIdx idx).1 = side₀ ∧ (r₀.bs ⟨k', hk⟩).1 = j₀ <;>
                    simp [hEq]
              | askContains p idx =>
                  dsimp only
                  by_cases hR : p ∈ baseRow n ℓ
                  · simp [hR]
                  · simp only [hR, ↓reduceIte]
                    cases decodeBlockShift n ℓ p.1 with
                    | none => rfl
                    | some js =>
                        dsimp only
                        by_cases hEq : (splitSideIdx idx).1 = side₀ ∧ js.1 = j₀
                        · simp [hEq]
                        · simp only [hEq, ↓reduceIte]
                          by_cases hπ : r₀.perms (splitSideIdx idx).1 js.1 (splitSideIdx idx).2 =
                              js.2 <;> simp [hπ]
            rw [heq]; exact (Measurable.of_discrete (f := fHits)).comp hpair
          · let fReqs : UnionQueryCmd (2 * n) (ℤ × ℤ) × (Bool → Fin ℓ → ℕ) ×
                List (MerlinRequest n) → List (MerlinRequest n) := fun z ↦
              match z.1 with
              | .askVolume _ => z.2.2
              | .askSample idx =>
                  let (side, _) := splitSideIdx idx
                  let (j, _) := r₀.bs ⟨k', hk⟩
                  if side = side₀ ∧ j = j₀ then z.2.2 ++ [.random] else z.2.2
              | .askContains p idx =>
                  let (side, i) := splitSideIdx idx
                  if p ∈ baseRow n ℓ then z.2.2
                  else match decodeBlockShift n ℓ p.1 with
                  | none => z.2.2
                  | some (j, s) =>
                      if side = side₀ ∧ j = j₀ then z.2.2 ++ [.probe i s] else z.2.2
            have heq : (fun ω : Ω ↦ (blockNoSim alg ω r₀ x y side₀ j₀ (k' + 1) hk).2) =
                fReqs ∘ fun ω ↦
                  (alg.step ⟨k', hk⟩ (ω, (blockNoSim alg ω r₀ x y side₀ j₀ k'
                    (Nat.le_of_succ_le hk)).1.resps),
                   (blockNoSim alg ω r₀ x y side₀ j₀ k' (Nat.le_of_succ_le hk)).1.hits,
                   (blockNoSim alg ω r₀ x y side₀ j₀ k' (Nat.le_of_succ_le hk)).2) := by
              funext ω; simp only [Function.comp_apply, blockNoSim, fReqs]
              cases alg.step ⟨k', hk⟩ _ with
              | askVolume _ => rfl
              | askSample idx =>
                  dsimp only
                  by_cases hEq : (splitSideIdx idx).1 = side₀ ∧ (r₀.bs ⟨k', hk⟩).1 = j₀ <;>
                    simp [hEq]
              | askContains p idx =>
                  dsimp only
                  by_cases hR : p ∈ baseRow n ℓ
                  · simp [hR]
                  · simp only [hR, ↓reduceIte]
                    cases decodeBlockShift n ℓ p.1 with
                    | none => rfl
                    | some js =>
                        dsimp only
                        by_cases hEq : (splitSideIdx idx).1 = side₀ ∧ js.1 = j₀
                        · simp [hEq]
                        · simp only [hEq, ↓reduceIte]
                          by_cases hπ : r₀.perms (splitSideIdx idx).1 js.1 (splitSideIdx idx).2 =
                              js.2 <;> simp [hπ]
            rw [heq]; exact (Measurable.of_discrete (f := fReqs)).comp hpair
    exact (Measurable.of_discrete (f := fun l : List (MerlinRequest n) ↦ l.getD t.1 .random)).comp
      (haux q le_rfl).2.2

/-- Key coupling with Lemma 7 (`main-arxiv.tex:766-771`): if running `alg` on
`patchOracleRand r₀ side₀ j₀ π_new c_new` accesses `(side₀, j₀)` while hitting it `≤ m'` times,
then `merlinEverYes` triggers on `(blockArthurStrategy alg x y side₀ j₀, (ω, r₀), π_new, c_new)`. -/
private theorem merlinEverYes_of_accessed_and_hits_le {Ω : Type*} [MeasurableSpace Ω]
    {n ℓ q m' : ℕ} (hm' : m' ≤ q)
    (alg : RandomizedUnionQueryAlg Ω (2 * n) (ℤ × ℤ) q)
    (ω : Ω) (r₀ : OracleRand n ℓ q) (x y : SignVec ℓ) (side₀ : Bool) (j₀ : Fin ℓ)
    (π_new : Equiv.Perm (Fin n)) (c_new : Fin m' → Fin (n + 1))
    (hacc : (oracleExecState alg ω (patchOracleRand r₀ side₀ j₀ π_new c_new) x y q le_rfl).accessed
      side₀ j₀ = true)
    (hhits : (oracleExecState alg ω (patchOracleRand r₀ side₀ j₀ π_new c_new) x y q le_rfl).hits
      side₀ j₀ ≤ m') :
    merlinEverYes (blockArthurStrategy alg x y side₀ j₀) (ω, r₀) π_new c_new = true := by
  let r := patchOracleRand r₀ side₀ j₀ π_new c_new
  have hprefix_append : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ q),
      (blockNoSim alg ω r₀ x y side₀ j₀ k₁ (hk₁.trans hk₂)).2 <+:
        (blockNoSim alg ω r₀ x y side₀ j₀ k₂ hk₂).2 := by
    intro k₁ k₂ hk₁ hk₂
    suffices hgen : ∀ (d : ℕ) (hd : k₁ + d ≤ q),
        (blockNoSim alg ω r₀ x y side₀ j₀ k₁ (Nat.le_trans (Nat.le_add_right k₁ d) hd)).2 <+:
          (blockNoSim alg ω r₀ x y side₀ j₀ (k₁ + d) hd).2 by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk₁
      exact hgen d hk₂
    intro d
    induction d with
    | zero => intro _; exact List.prefix_refl _
    | succ d ih =>
        intro hd
        have h1 := ih (Nat.le_of_succ_le hd)
        have hstep : (blockNoSim alg ω r₀ x y side₀ j₀ (k₁ + d) (Nat.le_of_succ_le hd)).2 <+:
            (blockNoSim alg ω r₀ x y side₀ j₀ (k₁ + d + 1) hd).2 := by
          simp only [blockNoSim]
          cases alg.step ⟨k₁ + d, hd⟩ _ with
          | askVolume _ => exact List.prefix_refl _
          | askSample idx =>
              dsimp only
              by_cases hEq : (splitSideIdx idx).1 = side₀ ∧ (r₀.bs ⟨k₁ + d, hd⟩).1 = j₀
              · simp only [hEq]; exact List.prefix_append _ _
              · simp only [hEq, ↓reduceIte]; exact List.prefix_refl _
          | askContains p idx =>
              dsimp only
              by_cases hR : p ∈ baseRow n ℓ
              · simp only [hR, ↓reduceIte]; exact List.prefix_refl _
              · simp only [hR, ↓reduceIte]
                cases decodeBlockShift n ℓ p.1 with
                | none => exact List.prefix_refl _
                | some js =>
                    dsimp only
                    by_cases hEq : (splitSideIdx idx).1 = side₀ ∧ js.1 = j₀
                    · simp only [hEq]; exact List.prefix_append _ _
                    · simp only [hEq, ↓reduceIte]
                      by_cases hπ : r₀.perms (splitSideIdx idx).1 js.1 (splitSideIdx idx).2 =
                        js.2 <;>
                        simp only [hπ, ↓reduceIte] <;> exact List.prefix_refl _
        exact h1.trans hstep
  have hagree_until : ∀ (k : ℕ) (hk : k ≤ q),
      (oracleExecState alg ω r x y k hk).accessed side₀ j₀ = false →
      oracleExecState alg ω r x y k hk = (blockNoSim alg ω r₀ x y side₀ j₀ k hk).1 := by
    intro k hk
    induction k with
    | zero => intro _; rfl
    | succ k' ih =>
        intro hacc'
        have hacc_prev : (oracleExecState alg ω r x y k' (Nat.le_of_succ_le hk)).accessed
            side₀ j₀ = false := by
          by_contra hne
          have htrue : (oracleExecState alg ω r x y k' (Nat.le_of_succ_le hk)).accessed
              side₀ j₀ = true := by
            cases h : (oracleExecState alg ω r x y k' (Nat.le_of_succ_le hk)).accessed side₀ j₀
            · exact (hne h).elim
            · rfl
          have hstay : (oracleExecState alg ω r x y (k' + 1) hk).accessed side₀ j₀ = true := by
            rw [oracleExecState_succ]; dsimp only
            cases alg.step ⟨k', hk⟩ _ with
            | askVolume _ => rw [oracleStepState_askVolume]; exact htrue
            | askSample idx =>
                rw [oracleStepState_askSample]; dsimp only
                split_ifs <;> simp [htrue]
            | askContains p idx =>
                rw [oracleStepState_askContains]; dsimp only
                by_cases hR : p ∈ baseRow n ℓ
                · simp only [hR, ↓reduceIte]; exact htrue
                · simp only [hR, ↓reduceIte]
                  cases decodeBlockShift n ℓ p.1 with
                  | none => exact htrue
                  | some js =>
                      dsimp only
                      by_cases hπ : r.perms (splitSideIdx idx).1 js.1 (splitSideIdx idx).2 = js.2
                      · simp only [hπ, ↓reduceIte]; split_ifs <;> simp [htrue]
                      · simp only [hπ, ↓reduceIte]; exact htrue
          rw [hacc'] at hstay; exact Bool.false_ne_true hstay
        have hprev := ih (Nat.le_of_succ_le hk) hacc_prev
        simp only [oracleExecState_succ, blockNoSim, hprev] at hacc' ⊢
        set st := (blockNoSim alg ω r₀ x y side₀ j₀ k' (Nat.le_of_succ_le hk)).1
        cases hcmd : alg.step ⟨k', hk⟩ (ω, st.resps) with
        | askVolume _ => rfl
        | askSample idx =>
            simp only [hcmd, oracleStepState_askSample] at hacc' ⊢
            let side := (splitSideIdx idx).1
            let i := (splitSideIdx idx).2
            let j := (r₀.bs ⟨k', hk⟩).1
            let s := (r₀.bs ⟨k', hk⟩).2
            have hr1 : r.bs = r₀.bs := rfl
            by_cases hEq : side = side₀ ∧ j = j₀
            · rcases hEq with ⟨hsd, hj⟩
              have hc_ne0 : (if hr : st.hits side j < q then r.coins side j ⟨st.hits side j, hr⟩
                  else ⟨0, Nat.succ_pos n⟩).1 ≠ 0 := by
                intro hc0
                have htr : (if side₀ = side ∧ j₀ = j ∧
                    (if hr : st.hits side j < q then r.coins side j ⟨st.hits side j, hr⟩
                      else ⟨0, Nat.succ_pos n⟩).1 = 0
                    then true else st.accessed side₀ j₀) = true := by
                  simp only [hsd.symm, hj.symm, hc0, and_self, ↓reduceIte]
                have hacc'' : (if side₀ = side ∧ j₀ = j ∧
                    (if hr : st.hits side j < q then r.coins side j ⟨st.hits side j, hr⟩
                      else ⟨0, Nat.succ_pos n⟩).1 = 0
                    then true else st.accessed side₀ j₀) = false := hacc'
                rw [htr] at hacc''; exact Bool.noConfusion hacc''
              dsimp only [side, i, j, s] at hsd hj hc_ne0 ⊢
              simp only [hr1]
              rw [oracleSamplePt_of_ne_zero _ _ _ _ _ hc_ne0]
              simp only [hsd, hj, and_self, ↓reduceIte]
              simp only [hsd, hj] at hc_ne0
              congr 1; funext sd' j'
              have hnot : ¬ (sd' = side₀ ∧ j' = j₀ ∧
                  (if hr : st.hits side₀ j₀ < q then
                    r.coins side₀ j₀ ⟨st.hits side₀ j₀, hr⟩
                  else ⟨0, Nat.succ_pos n⟩).1 = 0) := fun h ↦ hc_ne0 h.2.2
              simp only [hnot, ↓reduceIte]
            · have hne' : ¬ (side = side₀ ∧ j = j₀) := hEq
              have hperm : r.perms side j = r₀.perms side j := by
                simp [r, patchOracleRand, hne']
              have hcoin : ∀ t : Fin q, r.coins side j t = r₀.coins side j t := fun t ↦ by
                have hne3 : ¬ (side = side₀ ∧ j = j₀ ∧ t.1 < m') := fun h ↦ hne' ⟨h.1, h.2.1⟩
                simp [r, patchOracleRand, hne3]
              have hc_eq : (if hr : st.hits side j < q then r.coins side j ⟨st.hits side j, hr⟩
                    else ⟨0, Nat.succ_pos n⟩) =
                  (if hr : st.hits side j < q then r₀.coins side j ⟨st.hits side j, hr⟩
                    else ⟨0, Nat.succ_pos n⟩) := by
                by_cases hr : st.hits side j < q
                · simp only [hr, ↓reduceDIte, hcoin]
                · simp only [hr, ↓reduceDIte]
              have hpt : oracleSamplePt (r.perms side) (if side then y else x) i j s
                    (if hr : st.hits side j < q then r.coins side j ⟨st.hits side j, hr⟩
                      else ⟨0, Nat.succ_pos n⟩) =
                  oracleSamplePt (r₀.perms side) (if side then y else x) i j s
                    (if hr : st.hits side j < q then r₀.coins side j ⟨st.hits side j, hr⟩
                      else ⟨0, Nat.succ_pos n⟩) := by
                rw [hc_eq]
                by_cases hc0 : (if hr : st.hits side j < q then
                    r₀.coins side j ⟨st.hits side j, hr⟩ else ⟨0, Nat.succ_pos n⟩).1 = 0
                · rw [oracleSamplePt_of_eq_zero _ _ _ _ _ hc0,
                    oracleSamplePt_of_eq_zero _ _ _ _ _ hc0, hperm]
                · rw [oracleSamplePt_of_ne_zero _ _ _ _ _ hc0,
                    oracleSamplePt_of_ne_zero _ _ _ _ _ hc0]
              dsimp only [side, j] at hne'
              simp only [hr1, hne', ↓reduceIte]
              change OracleState.mk (Fin.snoc st.resps (.sampleResp (oracleSamplePt (r.perms side)
                  (if side then y else x) i j s (if hr : st.hits side j < q then
                    r.coins side j ⟨st.hits side j, hr⟩ else ⟨0, Nat.succ_pos n⟩)))) _ _ = _
              rw [hpt, hc_eq]
        | askContains p idx =>
            simp only [hcmd, oracleStepState_askContains] at hacc' ⊢
            let side := (splitSideIdx idx).1
            let i := (splitSideIdx idx).2
            by_cases hR : p ∈ baseRow n ℓ
            · simp [hR]
            · simp only [hR, ↓reduceIte] at hacc' ⊢
              cases hd : decodeBlockShift n ℓ p.1 with
              | none => rfl
              | some js =>
                  rcases js with ⟨j, s⟩
                  simp only [hd] at hacc' ⊢
                  by_cases hEq : side = side₀ ∧ j = j₀
                  · rcases hEq with ⟨hsd, hj⟩
                    have hne_π : r.perms side j i ≠ s := by
                      intro hπ
                      dsimp only [side, i] at hπ
                      simp only [hπ, ↓reduceIte] at hacc'
                      have htr : (if side₀ = side ∧ j₀ = j then true else st.accessed side₀ j₀) =
                          true := by simp [hsd, hj]
                      rw [htr] at hacc'
                      exact Bool.noConfusion hacc'
                    dsimp only [side, i] at hsd hne_π ⊢
                    rw [hsd, hj] at hne_π
                    simp only [hne_π, hsd, hj, and_self, ↓reduceIte]
                  · have hperm : r.perms side j = r₀.perms side j := by
                      simp [r, patchOracleRand, hEq]
                    dsimp only [side, i] at hEq hperm ⊢
                    simp only [hEq, ↓reduceIte, hperm]
                    by_cases hπ : r₀.perms (splitSideIdx idx).1 j (splitSideIdx idx).2 = s <;>
                      simp only [hπ, ↓reduceIte]
  have hacc_congr : ∀ {k₁ k₂ : ℕ} (h1 : k₁ ≤ q) (h2 : k₂ ≤ q), k₁ = k₂ →
      (oracleExecState alg ω r x y k₁ h1).accessed =
        (oracleExecState alg ω r x y k₂ h2).accessed := by
    rintro k₁ k₂ h1 h2 rfl; rfl
  have hex : ∃ k : ℕ, ∃ hk : k ≤ q, (oracleExecState alg ω r x y k hk).accessed side₀ j₀ = true :=
    ⟨q, le_rfl, hacc⟩
  let k_first := Nat.find hex
  obtain ⟨hk_le, hacc_first⟩ := Nat.find_spec hex
  have hk_pos : 0 < k_first := by
    by_contra h0
    have hz : k_first = 0 := by omega
    have hacc0 : (oracleExecState alg ω r x y 0 (Nat.zero_le q)).accessed side₀ j₀ = true := by
      rw [← hacc_congr hk_le (Nat.zero_le q) hz]
      exact hacc_first
    simp [oracleExecState_zero] at hacc0
  let k₀ := k_first - 1
  have hk₀_lt : k₀ < q := by omega
  have hacc_prev : (oracleExecState alg ω r x y k₀ (Nat.le_of_succ_le hk₀_lt)).accessed side₀ j₀ =
      false := by
    cases h : (oracleExecState alg ω r x y k₀ (Nat.le_of_succ_le hk₀_lt)).accessed side₀ j₀
    · rfl
    · exact (Nat.find_min hex (show k₀ < k_first by omega) ⟨Nat.le_of_succ_le hk₀_lt, h⟩).elim
  have hst_eq := hagree_until k₀ (Nat.le_of_succ_le hk₀_lt) hacc_prev
  have hk_succ : k₀ + 1 = k_first := by omega
  have hhits_mono : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ q),
      (oracleExecState alg ω r x y a (hab.trans hb)).hits side₀ j₀ ≤
        (oracleExecState alg ω r x y b hb).hits side₀ j₀ := by
    intro a b hab hb
    suffices hgen : ∀ (d : ℕ) (hd : a + d ≤ q),
        (oracleExecState alg ω r x y a (Nat.le_trans (Nat.le_add_right a d) hd)).hits side₀ j₀ ≤
          (oracleExecState alg ω r x y (a + d) hd).hits side₀ j₀ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      exact hgen d hb
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
        intro hd
        have h1 := ih (Nat.le_of_succ_le hd)
        refine h1.trans ?_
        exact oracleStepState_hits_le hd r.perms r.bs r.coins x y _ _ side₀ j₀
  have hhits_k1 : (oracleExecState alg ω r x y (k₀ + 1) hk₀_lt).hits side₀ j₀ ≤ m' :=
    (hhits_mono (k₀ + 1) q hk₀_lt le_rfl).trans hhits
  have hacc_k1 : (oracleExecState alg ω r x y (k₀ + 1) hk₀_lt).accessed side₀ j₀ = true := by
    rw [hacc_congr hk₀_lt hk_le hk_succ]
    exact hacc_first
  have htranscript_nonadapt : ∀ (t : Fin m'),
      merlinTranscript (blockArthurStrategy (m' := m') alg x y side₀ j₀) (ω, r₀) π_new c_new t =
        merlinAnswer π_new (c_new t)
          ((blockNoSim alg ω r₀ x y side₀ j₀ q le_rfl).2.getD t.1 .random) := by
    intro t
    have hpre_eq : ∀ (a : ℕ) (ha : a ≤ m') (j : Fin a),
        merlinPrefix (blockArthurStrategy (m' := m') alg x y side₀ j₀) (ω, r₀) π_new c_new a ha j =
          merlinAnswer π_new (c_new ⟨j.1, j.2.trans_le ha⟩)
            ((blockNoSim alg ω r₀ x y side₀ j₀ q le_rfl).2.getD j.1 .random) := by
      intro a ha
      induction a with
      | zero => intro j; exact j.elim0
      | succ a ih =>
          intro j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · rw [merlinPrefix_last]; rfl
          · rw [merlinPrefix_apply_castAdd]; exact ih (Nat.le_of_succ_le ha) i
    rw [merlinTranscript_eq_prefix]
    exact hpre_eq m' le_rfl t
  have hgetD_append : ∀ {l₁ l₂ : List (MerlinRequest n)} {req : MerlinRequest n},
      l₁ ++ [req] <+: l₂ → l₂.getD l₁.length .random = req := by
    intro l₁ l₂ req ⟨rest, hrest⟩
    rw [← hrest, List.append_assoc]
    have hlt : l₁.length < (l₁ ++ ([req] ++ rest)).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_append_right le_rfl]
    simp
  set st := (blockNoSim alg ω r₀ x y side₀ j₀ k₀ (Nat.le_of_succ_le hk₀_lt)).1
  have hacc_st : st.accessed side₀ j₀ = false := by rwa [← hst_eq]
  have hlen_st : (blockNoSim alg ω r₀ x y side₀ j₀ k₀ (Nat.le_of_succ_le hk₀_lt)).2.length =
      st.hits side₀ j₀ := blockNoSim_length_eq_hits alg ω r₀ x y side₀ j₀ k₀ _
  simp only [oracleExecState_succ, hst_eq] at hacc_k1 hhits_k1
  rw [merlinEverYes_eq_true_iff]
  cases hcmd : alg.step ⟨k₀, hk₀_lt⟩ (ω, st.resps) with
  | askVolume _ =>
      simp [hcmd, oracleStepState_askVolume, hacc_st] at hacc_k1
  | askSample idx =>
      simp only [hcmd, oracleStepState_askSample] at hacc_k1 hhits_k1
      have hcond : side₀ = (splitSideIdx idx).1 ∧ j₀ = (r.bs ⟨k₀, hk₀_lt⟩).1 ∧
          (if hr : st.hits (splitSideIdx idx).1 (r.bs ⟨k₀, hk₀_lt⟩).1 < q then
            r.coins (splitSideIdx idx).1 (r.bs ⟨k₀, hk₀_lt⟩).1
              ⟨st.hits (splitSideIdx idx).1 (r.bs ⟨k₀, hk₀_lt⟩).1, hr⟩
          else ⟨0, Nat.succ_pos n⟩).1 = 0 := by
        by_contra hnot
        simp only [hnot, ↓reduceIte, hacc_st] at hacc_k1
        exact Bool.false_ne_true hacc_k1
      rcases hcond with ⟨hsd, hj, hc0⟩
      have ht₀_lt : st.hits side₀ j₀ < m' := by
        simp only [hsd.symm, hj.symm, and_self, ↓reduceIte] at hhits_k1
        omega
      have ht₀_q : st.hits side₀ j₀ < q := lt_of_lt_of_le ht₀_lt hm'
      have hc_new0 : (c_new ⟨st.hits side₀ j₀, ht₀_lt⟩).1 = 0 := by
        simp only [hsd.symm, hj.symm, ht₀_q, ↓reduceDIte] at hc0
        simpa only [r, patchOracleRand, ht₀_lt, and_self, ↓reduceDIte] using hc0
      have hpref :
          (blockNoSim alg ω r₀ x y side₀ j₀ k₀ (Nat.le_of_succ_le hk₀_lt)).2 ++ [.random] <+:
          (blockNoSim alg ω r₀ x y side₀ j₀ q le_rfl).2 := by
        have hstep_eq : (blockNoSim alg ω r₀ x y side₀ j₀ (k₀ + 1) hk₀_lt).2 =
            (blockNoSim alg ω r₀ x y side₀ j₀ k₀ (Nat.le_of_succ_le hk₀_lt)).2 ++ [.random] := by
          have hcmd' : alg.step ⟨k₀, hk₀_lt⟩
              (ω, (blockNoSim alg ω r₀ x y side₀ j₀ k₀ (Nat.le_of_succ_le hk₀_lt)).1.resps) =
              .askSample idx := hcmd
          have hr1 : r₀.bs = r.bs := rfl
          simp only [blockNoSim, hcmd', hr1, hsd.symm, hj.symm, and_self, ↓reduceIte]
        rw [← hstep_eq]
        exact hprefix_append (k₀ + 1) q hk₀_lt le_rfl
      have hget : (blockNoSim alg ω r₀ x y side₀ j₀ q le_rfl).2.getD (st.hits side₀ j₀) .random =
          .random := by
        rw [← hlen_st]; exact hgetD_append hpref
      refine ⟨⟨st.hits side₀ j₀, ht₀_lt⟩, ?_⟩
      rw [htranscript_nonadapt, hget]
      simp [merlinAnswer_random, hc_new0]
  | askContains p idx =>
      simp only [hcmd, oracleStepState_askContains] at hacc_k1 hhits_k1
      by_cases hR : p ∈ baseRow n ℓ
      · simp [hR, hacc_st] at hacc_k1
      · simp only [hR, ↓reduceIte] at hacc_k1 hhits_k1
        cases hd : decodeBlockShift n ℓ p.1 with
        | none => simp [hd, hacc_st] at hacc_k1
        | some js =>
            rcases js with ⟨j, s⟩
            simp only [hd] at hacc_k1 hhits_k1
            by_cases hπ : r.perms (splitSideIdx idx).1 j (splitSideIdx idx).2 = s
            · simp only [hπ, ↓reduceIte] at hacc_k1 hhits_k1
              have hEq : side₀ = (splitSideIdx idx).1 ∧ j₀ = j := by
                by_contra hnot
                simp only [hnot, ↓reduceIte, hacc_st] at hacc_k1
                exact Bool.false_ne_true hacc_k1
              rcases hEq with ⟨hsd, hj⟩
              have ht₀_lt : st.hits side₀ j₀ < m' := by
                simp only [hsd.symm, hj.symm, and_self, ↓reduceIte] at hhits_k1
                omega
              have hπ_new : π_new (splitSideIdx idx).2 = s := by
                simpa only [r, patchOracleRand, hsd.symm, hj.symm, and_self, ↓reduceIte] using hπ
              have hpref : (blockNoSim alg ω r₀ x y side₀ j₀ k₀ (Nat.le_of_succ_le hk₀_lt)).2 ++
                    [.probe (splitSideIdx idx).2 s] <+:
                  (blockNoSim alg ω r₀ x y side₀ j₀ q le_rfl).2 := by
                have hstep_eq : (blockNoSim alg ω r₀ x y side₀ j₀ (k₀ + 1) hk₀_lt).2 =
                    (blockNoSim alg ω r₀ x y side₀ j₀ k₀ (Nat.le_of_succ_le hk₀_lt)).2 ++
                      [.probe (splitSideIdx idx).2 s] := by
                  have hcmd' : alg.step ⟨k₀, hk₀_lt⟩
                      (ω, (blockNoSim alg ω r₀ x y side₀ j₀ k₀
                        (Nat.le_of_succ_le hk₀_lt)).1.resps) = .askContains p idx := hcmd
                  simp only [blockNoSim, hcmd', hR, hd, hsd.symm, hj.symm, and_self, ↓reduceIte]
                rw [← hstep_eq]
                exact hprefix_append (k₀ + 1) q hk₀_lt le_rfl
              have hget : (blockNoSim alg ω r₀ x y side₀ j₀ q le_rfl).2.getD
                    (st.hits side₀ j₀) .random = .probe (splitSideIdx idx).2 s := by
                rw [← hlen_st]; exact hgetD_append hpref
              refine ⟨⟨st.hits side₀ j₀, ht₀_lt⟩, ?_⟩
              rw [htranscript_nonadapt, hget]
              simp [merlinAnswer_probe, hπ_new]
            · simp [hπ, hacc_st] at hacc_k1

private theorem integral_uniformToMeasure {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (f : α → ℝ) :
    ∫ a, f a ∂(Cslib.Probability.PMF.uniformOfFintype α).toMeasure =
      (∑ a : α, f a) / (Fintype.card α : ℝ) := by
  rw [integral_fintype Integrable.of_finite]
  have hmeas : ∀ a : α,
      ((Cslib.Probability.PMF.uniformOfFintype α).toMeasure).real {a} =
        (1 : ℝ) / (Fintype.card α : ℝ) := fun a ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ a
        (DiscreteMeasurableSpace.forall_measurableSet _),
      Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      one_div]
  simp_rw [hmeas, smul_eq_mul, ← Finset.mul_sum, one_div_mul_eq_div]

/-- Explicit constant `c_disc := δ / (720 · 2^{9/δ})` for the discrete query lower bound. -/
noncomputable def discreteLowerBoundConst : ℝ :=
  gapHammingDelta / (720 * (2 : ℝ) ^ (9 / gapHammingDelta))

/-- Positivity of `discreteLowerBoundConst`. -/
theorem discreteLowerBoundConst_pos : 0 < discreteLowerBoundConst := by
  unfold discreteLowerBoundConst
  have := gapHammingDelta_mem_Ioo.1
  positivity

/-- **Section 5 Discrete Lower Bound (`main-arxiv.tex:681, 728-778`)**: For every `n ≥ 1`,
`ε ∈ (0, 1/6]`, and randomized `q`-query algorithm solving discrete equiponderous union volume
estimation on `2n` subsets of `ℤ^2` with probability `≥ 2/3`,
`discreteLowerBoundConst · (n / ε²) ≤ q`. -/
theorem lem_discrete_lowerbound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n q : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 6)
    (alg : RandomizedUnionQueryAlg Ω (2 * n) (ℤ × ℤ) q)
    (hsolve : SolvesDiscreteUnionVolume P alg ε) :
    discreteLowerBoundConst * ((n : ℝ) / ε ^ 2) ≤ (q : ℝ) := by
  classical
  by_contra hlt
  push Not at hlt
  let δ := gapHammingDelta
  have hδ0 : 0 < δ := gapHammingDelta_mem_Ioo.1
  have hδ1 : δ < 1 := gapHammingDelta_mem_Ioo.2
  let ℓ : ℕ := ⌊1 / (36 * ε ^ 2)⌋₊
  have h1_le_inv : (1 : ℝ) ≤ 1 / (36 * ε ^ 2) := by
    rw [one_le_div (by positivity)]; nlinarith
  have hℓ_ge1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hlt1 : 1 / (36 * ε ^ 2) < 1 := by
      have : 1 / (36 * ε ^ 2) < (ℓ : ℝ) + 1 := Nat.lt_floor_add_one (1 / (36 * ε ^ 2))
      rw [h0] at this; simpa using this
    linarith)
  have hℓ_ge_half : 1 / (72 * ε ^ 2) ≤ (ℓ : ℝ) := by
    have hlt1 : 1 / (36 * ε ^ 2) < (ℓ : ℝ) + 1 := Nat.lt_floor_add_one (1 / (36 * ε ^ 2))
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge1
    have : 1 / (36 * ε ^ 2) ≤ 2 * (ℓ : ℝ) := by linarith
    calc 1 / (72 * ε ^ 2) = (1 / (36 * ε ^ 2)) / 2 := by ring
      _ ≤ (2 * (ℓ : ℝ)) / 2 := by linarith
      _ = (ℓ : ℝ) := by ring
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin ℓ) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (OracleRand n ℓ q) :=
    ⟨(oracleRandEquiv n ℓ q).symm (Classical.arbitrary _)⟩
  let μR := oracleRandMeasure (q := q) hn hℓ_ge1
  let μJoint := P.prod μR
  -- Helper: exact probability `≥ 2/3` that Algorithm 3 produces a `(1 + ε)`-approximation to
  -- `|⋃ discreteFamily|` for ANY `(x, y)`.
  have happrox_prob : ∀ (x y : SignVec ℓ),
      let V : ℝ := (5 / 2 : ℝ) * (n : ℝ) * (ℓ : ℝ) - (1 / 2 : ℝ) * (n : ℝ) * signInnerProd x y
      ENNReal.ofReal (2 / 3) ≤
        μJoint {p | IsEpsApprox ε V (oracleExecFinish alg p.1 p.2 x y)} := by
    intro x y V
    have hV_eq (perms : Bool → Fin ℓ → Equiv.Perm (Fin n)) :
        (((Finset.univ : Finset (Fin (2 * n))).biUnion
          (discreteFamily n ℓ (perms false) (perms true) x y)).card : ℝ) = V :=
      card_union_discreteFamily hn (perms false) (perms true) x y
    let E : Set (Ω × OracleRand n ℓ q) :=
      {p | IsEpsApprox ε V (oracleExecFinish alg p.1 p.2 x y)}
    have hE_meas : MeasurableSet E := by
      have hfin_meas : Measurable fun p : Ω × OracleRand n ℓ q ↦
          oracleExecFinish alg p.1 p.2 x y := by
        refine measurable_from_prod_countable_left fun r ↦ ?_
        exact alg.measurable_finish.comp
          (measurable_id.prodMk (measurable_oracleExecState alg r x y q le_rfl).1)
      have hE_eq : E = {p | |oracleExecFinish alg p.1 p.2 x y - V| ≤ ε * V} := by
        ext p; exact isEpsApprox_iff
      rw [hE_eq]
      exact measurableSet_le (continuous_abs.measurable.comp (hfin_meas.sub_const V))
        measurable_const
    suffices hreal : (2 / 3 : ℝ) ≤ μJoint.real E by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μJoint E)]
      exact ENNReal.ofReal_le_ofReal hreal
    have hE_ind : μJoint.real E =
        ∫ ω, (∑ r : OracleRand n ℓ q, if (ω, r) ∈ E then (1 : ℝ) else 0) /
          (Fintype.card (OracleRand n ℓ q) : ℝ) ∂P := by
      have hind_eq : ∫ p, E.indicator (fun _ ↦ (1 : ℝ)) p ∂μJoint = μJoint.real E := by
        rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_one]
      rw [← hind_eq, MeasureTheory.integral_prod _
        ((integrable_const (1 : ℝ)).indicator hE_meas)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [μR]
      rw [oracleRandMeasure_eq, integral_uniformToMeasure]
      congr 1
    rw [hE_ind]
    let Perms := Bool → Fin ℓ → Equiv.Perm (Fin n)
    let BC := (Fin q → Fin ℓ × Fin n) × (Bool → Fin ℓ → Fin q → Fin (n + 1))
    have hrew_ω (ω : Ω) :
        (∑ r : OracleRand n ℓ q, if (ω, r) ∈ E then (1 : ℝ) else 0) /
          (Fintype.card (OracleRand n ℓ q) : ℝ) =
        (∑ perms : Perms,
          (∑ draws : DiscreteSampleDraw (discreteFamily n ℓ (perms false) (perms true) x y) q,
            if IsEpsApprox ε V
              (discreteExecFinish alg (discreteFamily n ℓ (perms false) (perms true) x y) ω draws)
            then (1 : ℝ) else 0) /
          (Fintype.card (DiscreteSampleDraw
            (discreteFamily n ℓ (perms false) (perms true) x y) q) : ℝ)) /
        (Fintype.card Perms : ℝ) := by
      have hcard_eq : Fintype.card (OracleRand n ℓ q) = Fintype.card Perms * Fintype.card BC := by
        rw [Fintype.card_congr (oracleRandEquiv n ℓ q), Fintype.card_prod]
      have hsum_eq : (∑ r : OracleRand n ℓ q, if (ω, r) ∈ E then (1 : ℝ) else 0) =
          ∑ perms : Perms, ∑ bc : BC,
            if (ω, (⟨perms, bc.1, bc.2⟩ : OracleRand n ℓ q)) ∈ E then (1 : ℝ) else 0 := by
        rw [← Fintype.sum_prod_type (f := fun p : Perms × BC ↦
          if (ω, (⟨p.1, p.2.1, p.2.2⟩ : OracleRand n ℓ q)) ∈ E then (1 : ℝ) else 0)]
        exact Fintype.sum_equiv (oracleRandEquiv n ℓ q) _ _ fun r ↦ by
          rcases r with ⟨p, b, c⟩; simp [oracleRandEquiv_apply]
      rw [hsum_eq, hcard_eq, Nat.cast_mul, mul_comm (Fintype.card Perms : ℝ), ← div_div,
        Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun perms _ ↦ ?_
      have hcoupled := sum_oracleExecState_eq_sum_discrete hn hℓ_ge1 alg ω perms x y q le_rfl
        (fun resps ↦ if IsEpsApprox ε V (alg.finish (ω, resps)) then 1 else 0)
      simp only [E, Set.mem_ofPred_eq, oracleExecFinish_eq, discreteExecFinish_eq]
      exact hcoupled
    simp_rw [hrew_ω]
    rw [integral_div]
    have hint_perm (perms : Perms) :
        Integrable (fun ω : Ω ↦
          (∑ draws : DiscreteSampleDraw (discreteFamily n ℓ (perms false) (perms true) x y) q,
            if IsEpsApprox ε V
              (discreteExecFinish alg (discreteFamily n ℓ (perms false) (perms true) x y) ω draws)
            then (1 : ℝ) else 0) /
          (Fintype.card (DiscreteSampleDraw
            (discreteFamily n ℓ (perms false) (perms true) x y) q) : ℝ)) P := by
      let O := discreteFamily n ℓ (perms false) (perms true) x y
      have hO_ne : ∀ idx, (O idx).Nonempty := discreteFamily_nonempty hℓ_ge1 _ _ _ _
      have : Nonempty (DiscreteSampleDraw O q) :=
        ⟨fun _ i ↦ ⟨(hO_ne i).choose, (hO_ne i).choose_spec⟩⟩
      refine Integrable.div_const (integrable_finsetSum Finset.univ fun draws _ ↦ ?_) _
      have hm : Measurable fun ω : Ω ↦ discreteExecFinish alg O ω draws :=
        (measurable_discreteExecFinish alg O).comp (measurable_id.prodMk measurable_const)
      have hms : MeasurableSet {ω : Ω | IsEpsApprox ε V (discreteExecFinish alg O ω draws)} := by
        have heq : {ω : Ω | IsEpsApprox ε V (discreteExecFinish alg O ω draws)} =
            {ω : Ω | |discreteExecFinish alg O ω draws - V| ≤ ε * V} := by
          ext ω; exact isEpsApprox_iff
        rw [heq]
        exact measurableSet_le (continuous_abs.measurable.comp (hm.sub_const V)) measurable_const
      exact (integrable_const (1 : ℝ)).mono'
        (measurable_const.ite hms measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by split_ifs <;> simp)
    rw [integral_finsetSum Finset.univ fun perms _ ↦ hint_perm perms]
    have hperm_ge (perms : Perms) :
        (2 / 3 : ℝ) ≤ ∫ ω : Ω,
          (∑ draws : DiscreteSampleDraw (discreteFamily n ℓ (perms false) (perms true) x y) q,
            if IsEpsApprox ε V
              (discreteExecFinish alg (discreteFamily n ℓ (perms false) (perms true) x y) ω draws)
            then (1 : ℝ) else 0) /
          (Fintype.card (DiscreteSampleDraw
            (discreteFamily n ℓ (perms false) (perms true) x y) q) : ℝ) ∂P := by
      let O := discreteFamily n ℓ (perms false) (perms true) x y
      have hO_ne : ∀ idx, (O idx).Nonempty := discreteFamily_nonempty hℓ_ge1 _ _ _ _
      have hO_eq : ∀ i j, (O i).card = (O j).card := fun i j ↦ by
        rw [card_discreteFamily, card_discreteFamily]
      have hsol := solvesDiscreteUnionVolume_apply hsolve O hO_ne hO_eq
      rw [hV_eq perms] at hsol
      let S : Set (Ω × DiscreteSampleDraw O q) :=
        {p | IsEpsApprox ε V (discreteExecFinish alg O p.1 p.2)}
      have hS_meas : MeasurableSet S := by
        have heq : S = {p | |discreteExecFinish alg O p.1 p.2 - V| ≤ ε * V} := by
          ext p; exact isEpsApprox_iff
        rw [heq]
        exact measurableSet_le (continuous_abs.measurable.comp
          ((measurable_discreteExecFinish alg O).sub_const V)) measurable_const
      have hsol_real : (2 / 3 : ℝ) ≤ (P.prod (discreteSampleMeasure O hO_ne q)).real S := by
        have h1 := ENNReal.toReal_mono (measure_ne_top _ _) hsol
        rwa [ENNReal.toReal_ofReal (by norm_num)] at h1
      have hS_eq : (P.prod (discreteSampleMeasure O hO_ne q)).real S =
          ∫ ω : Ω,
            (∑ draws : DiscreteSampleDraw O q,
              if IsEpsApprox ε V (discreteExecFinish alg O ω draws) then (1 : ℝ) else 0) /
            (Fintype.card (DiscreteSampleDraw O q) : ℝ) ∂P := by
        have hind : ∫ p, S.indicator (fun _ ↦ (1 : ℝ)) p
              ∂(P.prod (discreteSampleMeasure O hO_ne q)) =
            (P.prod (discreteSampleMeasure O hO_ne q)).real S := by
          rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_one]
        rw [← hind, MeasureTheory.integral_prod _ ((integrable_const (1 : ℝ)).indicator hS_meas)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        have : Nonempty (DiscreteSampleDraw O q) :=
          ⟨fun _ i ↦ ⟨(hO_ne i).choose, (hO_ne i).choose_spec⟩⟩
        dsimp only
        rw [discreteSampleMeasure_eq, integral_uniformToMeasure]
        congr 1
      linarith
    have hPcard_pos : (0 : ℝ) < (Fintype.card Perms : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [le_div_iff₀ hPcard_pos]
    calc (2 / 3 : ℝ) * (Fintype.card Perms : ℝ)
        = ∑ _perms : Perms, (2 / 3 : ℝ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun perms _ ↦ hperm_ge perms
  -- 1. Show `(μJoint, oracleToGapHammingTree alg)` solves `Query-Gap-Hamming` on length `ℓ`.
  have hGH : SolvesQueryGapHamming μJoint (fun p : Ω × OracleRand n ℓ q ↦
      oracleToGapHammingTree alg p.1 p.2) := by
    refine ⟨measurable_oracleToGapHammingTree alg, fun x y hyes ↦ ?_, fun x y hno ↦ ?_⟩
    · refine (happrox_prob x y).trans (measure_mono fun p hp ↦ ?_)
      have hspec := (oracleToGapHammingTreeAux_spec alg p.1 p.2 x y q 0 (zero_add q)
        (fun _ _ ↦ none) (fun _ _ _ h ↦ by cases h) (fun _ _ ↦ rfl)).1
      have hV := card_union_discreteFamily hn (p.2.perms false) (p.2.perms true) x y
      have hρ : IsEpsApprox ε
          (((Finset.univ : Finset (Fin (2 * n))).biUnion
            (discreteFamily n ℓ (p.2.perms false) (p.2.perms true) x y)).card : ℝ)
          (oracleExecFinish alg p.1 p.2 x y) := by rwa [hV]
      have hpos := (decide_gapHamming_of_isEpsApprox hn hε0 hε1
        (p.2.perms false) (p.2.perms true) x y hρ).1 hyes
      have h0st : (⟨Fin.elim0, fun _ _ ↦ 0, fun _ _ ↦ false⟩ : OracleState ℓ 0) =
          oracleExecState alg p.1 p.2 x y 0 (Nat.zero_le q) := rfl
      change (oracleToGapHammingTree alg p.1 p.2).eval x y = true
      rw [oracleToGapHammingTree_eq, h0st, hspec, decide_eq_true_eq]
      exact hpos
    · refine (happrox_prob x y).trans (measure_mono fun p hp ↦ ?_)
      have hspec := (oracleToGapHammingTreeAux_spec alg p.1 p.2 x y q 0 (zero_add q)
        (fun _ _ ↦ none) (fun _ _ _ h ↦ by cases h) (fun _ _ ↦ rfl)).1
      have hV := card_union_discreteFamily hn (p.2.perms false) (p.2.perms true) x y
      have hρ : IsEpsApprox ε
          (((Finset.univ : Finset (Fin (2 * n))).biUnion
            (discreteFamily n ℓ (p.2.perms false) (p.2.perms true) x y)).card : ℝ)
          (oracleExecFinish alg p.1 p.2 x y) := by rwa [hV]
      have hle0 := (decide_gapHamming_of_isEpsApprox hn hε0 hε1
        (p.2.perms false) (p.2.perms true) x y hρ).2 hno
      have h0st : (⟨Fin.elim0, fun _ _ ↦ 0, fun _ _ ↦ false⟩ : OracleState ℓ 0) =
          oracleExecState alg p.1 p.2 x y 0 (Nat.zero_le q) := rfl
      change (oracleToGapHammingTree alg p.1 p.2).eval x y = false
      rw [oracleToGapHammingTree_eq, h0st, hspec, decide_eq_false_iff_not]
      exact not_lt.mpr hle0
  -- 2. Apply Lemma 6 (`lem_gap_hamming`) to obtain a hard pair `(x, y)` needing `≥ δ ℓ` accesses.
  rcases lem_gap_hamming_delta ℓ μJoint (fun p ↦ oracleToGapHammingTree alg p.1 p.2) hGH with
    ⟨x, y, hlb⟩
  -- 3. Bound `E[(oracleToGapHammingTree alg).accesses x y] < δ ℓ` using Lemma 7 (`lem_mini_game`).
  let m : ℕ := ⌊(2 : ℝ) ^ (-9 / δ) * (n : ℝ)⌋₊
  let m' : ℕ := min m q
  have hm'_le_q : m' ≤ q := min_le_right m q
  have hm'_le_r : (m' : ℝ) ≤ (2 : ℝ) ^ (-9 / δ) * (n : ℝ) := by
    calc (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast min_le_left m q
      _ ≤ (2 : ℝ) ^ (-9 / δ) * (n : ℝ) := Nat.floor_le (by positivity)
  have hJ'_bound : ∀ p : Ω × OracleRand n ℓ q,
      ((Finset.univ.filter fun sj : Bool × Fin ℓ ↦
        m' < (oracleExecState alg p.1 p.2 x y q le_rfl).hits sj.1 sj.2).card : ℝ) ≤
      δ * (ℓ : ℝ) / 10 := by
    intro p
    let J' := Finset.univ.filter fun sj : Bool × Fin ℓ ↦
      m' < (oracleExecState alg p.1 p.2 x y q le_rfl).hits sj.1 sj.2
    by_cases hqm : q < m
    · have hm'_eq : m' = q := min_eq_right hqm.le
      have hJ0 : J'.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro sj _ hgt
        have hle := oracleExecState_hits_le alg p.1 p.2 x y le_rfl sj.1 sj.2
        omega
      rw [hJ0, Nat.cast_zero]; positivity
    · have hm'_eq : m' = m := min_eq_left (not_lt.mp hqm)
      have hsum_ge : (m' + 1) * J'.card ≤ q := by
        have h1 : (m' + 1) * J'.card = ∑ _sj ∈ J', (m' + 1) := by simp [mul_comm]
        have h2 : (∑ _sj ∈ J', (m' + 1)) ≤
            ∑ sj ∈ J', (oracleExecState alg p.1 p.2 x y q le_rfl).hits sj.1 sj.2 :=
          Finset.sum_le_sum fun sj hsj ↦ (Finset.mem_filter.mp hsj).2
        have h3 : (∑ sj ∈ J', (oracleExecState alg p.1 p.2 x y q le_rfl).hits sj.1 sj.2) ≤
            ∑ sj : Bool × Fin ℓ, (oracleExecState alg p.1 p.2 x y q le_rfl).hits sj.1 sj.2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        have h4 := oracleExecState_sum_hits_le alg p.1 p.2 x y q le_rfl
        rw [Fintype.sum_prod_type] at h3
        exact h1.le.trans (h2.trans (h3.trans h4))
      have hm1_gt : (2 : ℝ) ^ (-9 / δ) * (n : ℝ) < (m' : ℝ) + 1 := by
        rw [hm'_eq]; exact Nat.lt_floor_add_one _
      have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (9 / δ) := Real.rpow_pos_of_pos two_pos _
      have hinv : (2 : ℝ) ^ (-9 / δ) = ((2 : ℝ) ^ (9 / δ))⁻¹ := by
        rw [neg_div, Real.rpow_neg zero_le_two]
      have hJ_real : ((m' : ℝ) + 1) * (J'.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hsum_ge
      have hq_lt : (q : ℝ) < ((2 : ℝ) ^ (-9 / δ) * (n : ℝ)) * (δ * (ℓ : ℝ) / 10) := by
        have h1 : discreteLowerBoundConst * ((n : ℝ) / ε ^ 2) =
            ((2 : ℝ) ^ (-9 / δ) * (n : ℝ)) * ((δ / 10) * (1 / (72 * ε ^ 2))) := by
          unfold discreteLowerBoundConst; rw [hinv]; field_simp; ring
        have h2 : ((2 : ℝ) ^ (-9 / δ) * (n : ℝ)) * ((δ / 10) * (1 / (72 * ε ^ 2))) ≤
            ((2 : ℝ) ^ (-9 / δ) * (n : ℝ)) * (δ * (ℓ : ℝ) / 10) := by
          have : (δ / 10) * (1 / (72 * ε ^ 2)) ≤ δ * (ℓ : ℝ) / 10 := by
            have := mul_le_mul_of_nonneg_left hℓ_ge_half (show 0 ≤ δ / 10 by positivity)
            linarith
          exact mul_le_mul_of_nonneg_left this (by positivity)
        linarith
      have hmul_lt : ((2 : ℝ) ^ (-9 / δ) * (n : ℝ)) * (J'.card : ℝ) ≤
          ((2 : ℝ) ^ (-9 / δ) * (n : ℝ)) * (δ * (ℓ : ℝ) / 10) := by
        have : ((2 : ℝ) ^ (-9 / δ) * (n : ℝ)) * (J'.card : ℝ) ≤ ((m' : ℝ) + 1) * (J'.card : ℝ) :=
          mul_le_mul_of_nonneg_right hm1_gt.le (Nat.cast_nonneg _)
        linarith
      exact le_of_mul_le_mul_left hmul_lt (by positivity)
  have hterm_meas (side₀ : Bool) (j₀ : Fin ℓ) : Measurable (fun p : Ω × OracleRand n ℓ q ↦
      if (oracleExecState alg p.1 p.2 x y q le_rfl).accessed side₀ j₀ = true ∧
          (oracleExecState alg p.1 p.2 x y q le_rfl).hits side₀ j₀ ≤ m'
      then (1 : ℝ) else 0) := by
    refine measurable_from_prod_countable_left fun r ↦ ?_
    have hst := measurable_oracleExecState alg r x y q le_rfl
    exact (Measurable.of_discrete (f := fun ha : (Bool → Fin ℓ → ℕ) × (Bool → Fin ℓ → Bool) ↦
      if ha.2 side₀ j₀ = true ∧ ha.1 side₀ j₀ ≤ m' then (1 : ℝ) else 0)).comp
      (hst.2.1.prodMk hst.2.2)
  have hterm_int (sj : Bool × Fin ℓ) : Integrable (fun p : Ω × OracleRand n ℓ q ↦
      if (oracleExecState alg p.1 p.2 x y q le_rfl).accessed sj.1 sj.2 = true ∧
          (oracleExecState alg p.1 p.2 x y q le_rfl).hits sj.1 sj.2 ≤ m'
      then (1 : ℝ) else 0) μJoint :=
    (integrable_const (1 : ℝ)).mono' (hterm_meas sj.1 sj.2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by split_ifs <;> simp)
  -- Per-block expectation bound `≤ 2 δ / 5` via `patchOracleRand` + Lemma 7 (`lem_mini_game`).
  have hblock_le (side₀ : Bool) (j₀ : Fin ℓ) :
      ∫ p : Ω × OracleRand n ℓ q,
        (if (oracleExecState alg p.1 p.2 x y q le_rfl).accessed side₀ j₀ = true ∧
            (oracleExecState alg p.1 p.2 x y q le_rfl).hits side₀ j₀ ≤ m'
          then (1 : ℝ) else 0) ∂μJoint ≤ 2 * δ / 5 := by
    let ind : Ω × OracleRand n ℓ q → ℝ := fun p ↦
      if (oracleExecState alg p.1 p.2 x y q le_rfl).accessed side₀ j₀ = true ∧
          (oracleExecState alg p.1 p.2 x y q le_rfl).hits side₀ j₀ ≤ m'
      then 1 else 0
    have hind_meas : Measurable ind := hterm_meas side₀ j₀
    have hind_int : Integrable ind μJoint := hterm_int (side₀, j₀)
    let MR := Equiv.Perm (Fin n) × (Fin m' → Fin (n + 1))
    let getMR (r : OracleRand n ℓ q) : MR :=
      (r.perms side₀ j₀, fun t : Fin m' ↦ r.coins side₀ j₀ ⟨t.1, lt_of_lt_of_le t.2 hm'_le_q⟩)
    let setMR (r : OracleRand n ℓ q) (mr : MR) : OracleRand n ℓ q :=
      patchOracleRand r side₀ j₀ mr.1 mr.2
    have hgetMR (r : OracleRand n ℓ q) (mr : MR) : getMR (setMR r mr) = mr := by
      refine Prod.ext (by simp [getMR, setMR, patchOracleRand]) ?_
      funext t
      simp [getMR, setMR, patchOracleRand, t.2]
    have hsetMR (r : OracleRand n ℓ q) (mr : MR) : setMR (setMR r mr) (getMR r) = r := by
      refine OracleRand.ext (funext fun sd ↦ funext fun j ↦ ?_) rfl
        (funext fun sd ↦ funext fun j ↦ funext fun t ↦ ?_)
      · simp only [setMR, getMR, patchOracleRand]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; rfl
        · rfl
      · simp only [setMR, getMR, patchOracleRand]
        split_ifs with h
        · rcases h with ⟨rfl, rfl, ht⟩; rfl
        · rfl
    have havg_int : Integrable (fun p : Ω × OracleRand n ℓ q ↦
        (∑ mr : MR, ind (p.1, setMR p.2 mr)) / (Fintype.card MR : ℝ)) μJoint := by
      refine Integrable.div_const (integrable_finsetSum Finset.univ fun mr _ ↦ ?_) _
      have hcomp : Measurable fun p : Ω × OracleRand n ℓ q ↦ ind (p.1, setMR p.2 mr) :=
        hind_meas.comp (measurable_fst.prodMk
          ((Measurable.of_discrete (f := fun r ↦ setMR r mr)).comp measurable_snd))
      exact (integrable_const (1 : ℝ)).mono' hcomp.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by simp only [ind]; split_ifs <;> simp)
    have hreavg : ∫ p : Ω × OracleRand n ℓ q, ind p ∂μJoint =
        ∫ p : Ω × OracleRand n ℓ q,
          (∑ mr : MR, ind (p.1, setMR p.2 mr)) / (Fintype.card MR : ℝ) ∂μJoint := by
      rw [MeasureTheory.integral_prod _ hind_int, MeasureTheory.integral_prod _ havg_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [μR]
      rw [oracleRandMeasure_eq hn hℓ_ge1, integral_uniformToMeasure, integral_uniformToMeasure]
      congr 1
      have hMR_pos : (Fintype.card MR : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [← Finset.sum_div, sum_set_eq_card_mul getMR setMR hgetMR hsetMR (fun r ↦ ind (ω, r))]
      field_simp
    have hpt_le (p : Ω × OracleRand n ℓ q) :
        (∑ mr : MR, ind (p.1, setMR p.2 mr)) / (Fintype.card MR : ℝ) ≤
          ((Cslib.Probability.PMF.uniformOfFintype MR).toOuterMeasure
            {mr | merlinEverYes (blockArthurStrategy alg x y side₀ j₀) p mr.1 mr.2 =
              true}).toReal := by
      have hcard_eq : (∑ mr : MR, ind (p.1, setMR p.2 mr)) =
          ((Finset.univ.filter fun mr : MR ↦
            (oracleExecState alg p.1 (setMR p.2 mr) x y q le_rfl).accessed side₀ j₀ = true ∧
            (oracleExecState alg p.1 (setMR p.2 mr) x y q le_rfl).hits side₀ j₀ ≤
              m').card : ℝ) := by
        simp only [ind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub_mr :
          (Finset.univ.filter fun mr : MR ↦
            (oracleExecState alg p.1 (setMR p.2 mr) x y q le_rfl).accessed side₀ j₀ = true ∧
            (oracleExecState alg p.1 (setMR p.2 mr) x y q le_rfl).hits side₀ j₀ ≤ m') ⊆
          (Finset.univ.filter fun mr : MR ↦
            merlinEverYes (blockArthurStrategy alg x y side₀ j₀) p mr.1 mr.2 = true) := by
        intro mr hmr
        rcases (Finset.mem_filter.mp hmr).2 with ⟨hacc, hhit⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          merlinEverYes_of_accessed_and_hits_le hm'_le_q alg p.1 p.2 x y side₀ j₀
            mr.1 mr.2 hacc hhit⟩
      have houter :
          ((Cslib.Probability.PMF.uniformOfFintype MR).toOuterMeasure
            {mr | merlinEverYes (blockArthurStrategy alg x y side₀ j₀) p mr.1 mr.2 = true}).toReal =
          ((Finset.univ.filter fun mr : MR ↦
            merlinEverYes (blockArthurStrategy alg x y side₀ j₀) p mr.1 mr.2 = true).card : ℝ) /
            (Fintype.card MR : ℝ) := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.card_filter, Nat.cast_sum,
          div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun mr _ ↦ ?_
        rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
        by_cases h : merlinEverYes (blockArthurStrategy alg x y side₀ j₀) p mr.1 mr.2 = true <;>
          simp [h]
      rw [hcard_eq, houter]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_mr)
        (by positivity)
    have hmini := lem_mini_game hδ0 hδ1 hm'_le_r μJoint (blockArthurStrategy alg x y side₀ j₀)
    have hmerlin_int : Integrable (fun p : Ω × OracleRand n ℓ q ↦
        ((Cslib.Probability.PMF.uniformOfFintype MR).toOuterMeasure
          {mr | merlinEverYes (blockArthurStrategy alg x y side₀ j₀) p mr.1 mr.2 = true}).toReal)
        μJoint := by
      have hrew : (fun p : Ω × OracleRand n ℓ q ↦
          ((Cslib.Probability.PMF.uniformOfFintype MR).toOuterMeasure
            {mr | merlinEverYes (blockArthurStrategy alg x y side₀ j₀) p mr.1 mr.2 =
              true}).toReal) =
          fun p ↦ (∑ mr : MR,
            if merlinEverYes (blockArthurStrategy alg x y side₀ j₀) p mr.1 mr.2 = true
            then (1 : ℝ) else 0) / (Fintype.card MR : ℝ) := by
        funext p
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun mr _ ↦ ?_
        rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
        by_cases h : merlinEverYes (blockArthurStrategy alg x y side₀ j₀) p mr.1 mr.2 = true <;>
          simp [h]
      rw [hrew]
      refine Integrable.div_const (integrable_finsetSum Finset.univ fun mr _ ↦ ?_) _
      have hmeas_yes : MeasurableSet {p : Ω × OracleRand n ℓ q |
          merlinEverYes (blockArthurStrategy alg x y side₀ j₀) p mr.1 mr.2 = true} := by
        have hpre : ∀ (t : Fin m'), MeasurableSet {p : Ω × OracleRand n ℓ q |
            merlinTranscript (blockArthurStrategy (m' := m') alg x y side₀ j₀)
              p mr.1 mr.2 t = true} := by
          intro t
          have hchoose := (blockArthurStrategy (m' := m') alg x y side₀ j₀).measurable_chooseReq
            t (fun _ ↦ false)
          have heq : {p : Ω × OracleRand n ℓ q |
              merlinTranscript (blockArthurStrategy (m' := m') alg x y side₀ j₀)
                p mr.1 mr.2 t = true} =
              (fun p ↦ merlinAnswer mr.1 (mr.2 t)
                ((blockArthurStrategy (m' := m') alg x y side₀ j₀).chooseReq
                  t p (fun _ ↦ false))) ⁻¹' {true} := by
            ext p
            simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
            have htr : ∀ (a : ℕ) (ha : a ≤ m') (j : Fin a),
                merlinPrefix (blockArthurStrategy (m' := m') alg x y side₀ j₀)
                    p mr.1 mr.2 a ha j =
                  merlinAnswer mr.1 (mr.2 ⟨j.1, j.2.trans_le ha⟩)
                    ((blockArthurStrategy (m' := m') alg x y side₀ j₀).chooseReq
                      ⟨j.1, j.2.trans_le ha⟩ p (fun _ ↦ false)) := by
              intro a ha
              induction a with
              | zero => intro j; exact j.elim0
              | succ a ih =>
                  intro j
                  refine Fin.lastCases ?_ (fun i ↦ ?_) j
                  · rw [merlinPrefix_last]; rfl
                  · rw [merlinPrefix_apply_castAdd]; exact ih _ i
            rw [merlinTranscript_eq_prefix, htr m' le_rfl t]
          rw [heq]
          exact ((Measurable.of_discrete (f := merlinAnswer mr.1 (mr.2 t))).comp hchoose)
            (MeasurableSet.singleton true)
        have hun : {p : Ω × OracleRand n ℓ q |
            merlinEverYes (blockArthurStrategy alg x y side₀ j₀) p mr.1 mr.2 = true} =
            ⋃ t : Fin m', {p | merlinTranscript (blockArthurStrategy (m' := m') alg x y side₀ j₀)
              p mr.1 mr.2 t = true} := by
          ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, merlinEverYes_eq_true_iff]
        rw [hun]
        exact MeasurableSet.iUnion hpre
      exact (integrable_const (1 : ℝ)).mono'
        (measurable_const.ite hmeas_yes measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by split_ifs <;> simp)
    calc ∫ p : Ω × OracleRand n ℓ q, ind p ∂μJoint
        = ∫ p, (∑ mr : MR, ind (p.1, setMR p.2 mr)) / (Fintype.card MR : ℝ) ∂μJoint := hreavg
      _ ≤ ∫ p, ((Cslib.Probability.PMF.uniformOfFintype MR).toOuterMeasure
            {mr | merlinEverYes (blockArthurStrategy alg x y side₀ j₀) p mr.1 mr.2 = true}).toReal
            ∂μJoint := integral_mono havg_int hmerlin_int hpt_le
      _ ≤ 2 * δ / 5 := hmini
  -- 4. Combine per-block bounds + `hJ'_bound` to contradict `hlb : δ * ℓ ≤ E[accesses]`.
  have hacc_pt (p : Ω × OracleRand n ℓ q) :
      ((oracleToGapHammingTree alg p.1 p.2).accesses x y : ℝ) ≤
        (∑ sj : Bool × Fin ℓ,
          if (oracleExecState alg p.1 p.2 x y q le_rfl).accessed sj.1 sj.2 = true ∧
              (oracleExecState alg p.1 p.2 x y q le_rfl).hits sj.1 sj.2 ≤ m'
          then (1 : ℝ) else 0) + δ * (ℓ : ℝ) / 10 := by
    have hspec := (oracleToGapHammingTreeAux_spec alg p.1 p.2 x y q 0 (zero_add q)
      (fun _ _ ↦ none) (fun _ _ _ h ↦ by cases h) (fun _ _ ↦ rfl)).2
    have h0 : (Finset.univ.filter fun sj : Bool × Fin ℓ ↦
        (oracleExecState alg p.1 p.2 x y 0 (Nat.zero_le q)).accessed sj.1 sj.2 = true).card =
          0 := by
      simp [oracleExecState_zero]
    rw [h0, add_zero] at hspec
    have h0st : (⟨Fin.elim0, fun _ _ ↦ 0, fun _ _ ↦ false⟩ : OracleState ℓ 0) =
        oracleExecState alg p.1 p.2 x y 0 (Nat.zero_le q) := rfl
    rw [oracleToGapHammingTree_eq, h0st, hspec]
    have hsplit : ((Finset.univ.filter fun sj : Bool × Fin ℓ ↦
          (oracleExecState alg p.1 p.2 x y q le_rfl).accessed sj.1 sj.2 = true).card : ℝ) ≤
        (∑ sj : Bool × Fin ℓ,
          if (oracleExecState alg p.1 p.2 x y q le_rfl).accessed sj.1 sj.2 = true ∧
              (oracleExecState alg p.1 p.2 x y q le_rfl).hits sj.1 sj.2 ≤ m'
          then (1 : ℝ) else 0) +
        ((Finset.univ.filter fun sj : Bool × Fin ℓ ↦
          m' < (oracleExecState alg p.1 p.2 x y q le_rfl).hits sj.1 sj.2).card : ℝ) := by
      have hcard_as_sum (P_pred : Bool × Fin ℓ → Prop) [DecidablePred P_pred] :
          ((Finset.univ.filter P_pred).card : ℝ) =
            ∑ sj : Bool × Fin ℓ, if P_pred sj then (1 : ℝ) else 0 := by
        simp
      rw [hcard_as_sum, hcard_as_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun sj _ ↦ ?_
      by_cases ha : (oracleExecState alg p.1 p.2 x y q le_rfl).accessed sj.1 sj.2 = true <;>
        by_cases hh : (oracleExecState alg p.1 p.2 x y q le_rfl).hits sj.1 sj.2 ≤ m'
      · simp [ha, hh, not_lt.mpr hh]
      · simp [ha, hh, not_le.mp hh]
      · simp [ha, hh]; split_ifs <;> norm_num
      · simp [ha, hh]; split_ifs <;> norm_num
    linarith [hJ'_bound p]
  have hacc_int : Integrable (fun p : Ω × OracleRand n ℓ q ↦
      ((oracleToGapHammingTree alg p.1 p.2).accesses x y : ℝ)) μJoint := by
    have hm : Measurable fun p : Ω × OracleRand n ℓ q ↦
        ((oracleToGapHammingTree alg p.1 p.2).accesses x y : ℝ) :=
      (Measurable.of_discrete (f := fun t : GapHammingTree ℓ ↦ (t.accesses x y : ℝ))).comp
        (measurable_oracleToGapHammingTree alg)
    refine (integrable_const ((2 * ℓ : ℕ) : ℝ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hspec := (oracleToGapHammingTreeAux_spec alg p.1 p.2 x y q 0 (zero_add q)
      (fun _ _ ↦ none) (fun _ _ _ h ↦ by cases h) (fun _ _ ↦ rfl)).2
    have h0 : (Finset.univ.filter fun sj : Bool × Fin ℓ ↦
        (oracleExecState alg p.1 p.2 x y 0 (Nat.zero_le q)).accessed sj.1 sj.2 = true).card =
          0 := by
      simp [oracleExecState_zero]
    rw [h0, add_zero] at hspec
    have h0st : (⟨Fin.elim0, fun _ _ ↦ 0, fun _ _ ↦ false⟩ : OracleState ℓ 0) =
        oracleExecState alg p.1 p.2 x y 0 (Nat.zero_le q) := rfl
    rw [oracleToGapHammingTree_eq, h0st, hspec]
    have hle : (Finset.univ.filter fun sj : Bool × Fin ℓ ↦
        (oracleExecState alg p.1 p.2 x y q le_rfl).accessed sj.1 sj.2 = true).card ≤ 2 * ℓ :=
      (Finset.card_le_univ _).trans_eq (by simp)
    exact_mod_cast hle
  have hub : ∫ p, ((oracleToGapHammingTree alg p.1 p.2).accesses x y : ℝ) ∂μJoint ≤
      9 * δ * (ℓ : ℝ) / 10 := by
    have hsum_int := integrable_finsetSum Finset.univ fun sj (_ : sj ∈ Finset.univ) ↦ hterm_int sj
    calc ∫ p, ((oracleToGapHammingTree alg p.1 p.2).accesses x y : ℝ) ∂μJoint
        ≤ ∫ p, ((∑ sj : Bool × Fin ℓ,
            if (oracleExecState alg p.1 p.2 x y q le_rfl).accessed sj.1 sj.2 = true ∧
                (oracleExecState alg p.1 p.2 x y q le_rfl).hits sj.1 sj.2 ≤ m'
            then (1 : ℝ) else 0) + δ * (ℓ : ℝ) / 10) ∂μJoint :=
          integral_mono hacc_int (hsum_int.add (integrable_const _)) hacc_pt
      _ = (∑ sj : Bool × Fin ℓ, ∫ p,
            (if (oracleExecState alg p.1 p.2 x y q le_rfl).accessed sj.1 sj.2 = true ∧
                (oracleExecState alg p.1 p.2 x y q le_rfl).hits sj.1 sj.2 ≤ m'
            then (1 : ℝ) else 0) ∂μJoint) + δ * (ℓ : ℝ) / 10 := by
          rw [integral_add hsum_int (integrable_const _),
            integral_finsetSum Finset.univ fun sj _ ↦ hterm_int sj,
            integral_const, probReal_univ, one_smul]
      _ ≤ (∑ _sj : Bool × Fin ℓ, (2 * δ / 5 : ℝ)) + δ * (ℓ : ℝ) / 10 :=
          add_le_add (Finset.sum_le_sum fun (sj : Bool × Fin ℓ) _ ↦ hblock_le sj.1 sj.2) le_rfl
      _ = 9 * δ * (ℓ : ℝ) / 10 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
          ring
  have hlb_real : δ * (ℓ : ℝ) ≤
      ∫ p, ((oracleToGapHammingTree alg p.1 p.2).accesses x y : ℝ) ∂μJoint := by
    have hofReal := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hacc_int
      (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    have hle_enn : ENNReal.ofReal (δ * (ℓ : ℝ)) ≤
        ENNReal.ofReal (∫ p, ((oracleToGapHammingTree alg p.1 p.2).accesses x y : ℝ) ∂μJoint) := by
      rw [hofReal]
      simpa only [ENNReal.ofReal_natCast] using hlb
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ Nat.cast_nonneg _)).mp hle_enn
  have hℓ_pos_r : (0 : ℝ) < (ℓ : ℝ) := by positivity
  linarith [hlb_real, hub, show 9 * δ * (ℓ : ℝ) / 10 < δ * (ℓ : ℝ) by nlinarith]

end Papers.arxiv_2410_00996
