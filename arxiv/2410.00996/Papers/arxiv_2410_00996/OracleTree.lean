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

public import Papers.arxiv_2410_00996.DiscreteOracle

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Tactic.Linarith

/-!
# Compilation of Algorithm 3 into a `GapHammingTree` (Section 5)

This module compiles Algorithm 3 of Bringmann, Larsen, Nusser, Rotenberg, and Wang
(*"Approximating Klee's Measure Problem and a Lower Bound for Union Volume Estimation"*,
`arXiv:2410.00996`, `main-arxiv.tex:728-731`) into an adaptive caching `GapHammingTree ℓ`,
proving exact evaluation/access-count correspondence (`oracleToGapHammingTreeAux_spec`) and
joint measurability (`measurable_oracleExecState`, `measurable_oracleToGapHammingTree`).

## Main definitions

* `Papers.arxiv_2410_00996.oracleToGapHammingTreeAux`: recursive caching tree compiler.
* `Papers.arxiv_2410_00996.oracleToGapHammingTree`: top-level `GapHammingTree ℓ` compiler.

## Main results

* `Papers.arxiv_2410_00996.measurable_oracleExecState`: step-by-step measurability of
  `oracleExecState` in `ω`.
* `Papers.arxiv_2410_00996.oracleToGapHammingTreeAux_spec`: exact output and access-count
  correspondence with `oracleExecState`.
* `Papers.arxiv_2410_00996.measurable_oracleToGapHammingTree`: joint measurability of the
  compiled `GapHammingTree ℓ`.
-/

public section

namespace Papers.arxiv_2410_00996

open MeasureTheory Finset

/-! ## Measurability of `oracleExecState` -/

/-- Step-by-step measurability of `(resps, hits, accessed)` of `oracleExecState` in `ω` for
fixed oracle tape `r` and Gap-Hamming instance `(x, y)`. -/
theorem measurable_oracleExecState {Ω : Type*} [MeasurableSpace Ω] {n ℓ q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω (2 * n) (ℤ × ℤ) q)
    (r : OracleRand n ℓ q) (x y : SignVec ℓ) :
    ∀ (k : ℕ) (hk : k ≤ q),
      Measurable (fun ω : Ω ↦ (oracleExecState alg ω r x y k hk).resps) ∧
      Measurable (fun ω : Ω ↦ (oracleExecState alg ω r x y k hk).hits) ∧
      Measurable (fun ω : Ω ↦ (oracleExecState alg ω r x y k hk).accessed)
  | 0, _ => ⟨measurable_const, measurable_const, measurable_const⟩
  | k' + 1, hk => by
      rcases measurable_oracleExecState alg r x y k' (Nat.le_of_succ_le hk) with ⟨hr', hh', ha'⟩
      have hcmd : Measurable fun ω : Ω ↦
          alg.step ⟨k', hk⟩ (ω, (oracleExecState alg ω r x y k'
            (Nat.le_of_succ_le hk)).resps) :=
        (alg.measurable_step ⟨k', hk⟩).comp (measurable_id.prodMk hr')
      have hdisc_cmd : DiscreteMeasurableSpace (UnionQueryCmd (2 * n) (ℤ × ℤ)) :=
        discreteMeasurableSpace_unionQueryCmd_int (2 * n)
      have hcnt_cmd : Countable (UnionQueryCmd (2 * n) (ℤ × ℤ)) :=
        (unionQueryCmdEquiv (2 * n) (ℤ × ℤ)).countable_iff.mpr inferInstance
      have hdisc_triple : DiscreteMeasurableSpace
          (UnionQueryCmd (2 * n) (ℤ × ℤ) × (Bool → Fin ℓ → ℕ) × (Bool → Fin ℓ → Bool)) :=
        ⟨fun s ↦ (Set.to_countable s).measurableSet⟩
      have htriple := hcmd.prodMk (hh'.prodMk ha')
      refine ⟨Measurable.of_eval fun j ↦ ?_, ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · let fR : UnionQueryCmd (2 * n) (ℤ × ℤ) × (Bool → Fin ℓ → ℕ) ×
              (Bool → Fin ℓ → Bool) → UnionQueryResp (ℤ × ℤ) := fun z ↦
            let vec : Bool → SignVec ℓ := fun sd ↦ if sd then y else x
            match z.1 with
            | .askVolume _ => .volResp (((n + 1) * ℓ : ℕ) : ℝ)
            | .askSample idx =>
                let (side, i) := splitSideIdx idx
                let (j', s') := r.bs ⟨k', hk⟩
                let hit := z.2.1 side j'
                let c : Fin (n + 1) :=
                  if hr : hit < q then r.coins side j' ⟨hit, hr⟩ else ⟨0, Nat.succ_pos n⟩
                .sampleResp (oracleSamplePt (r.perms side) (vec side) i j' s' c)
            | .askContains p idx =>
                let (side, i) := splitSideIdx idx
                if p ∈ baseRow n ℓ then .containsResp true
                else match decodeBlockShift n ℓ p.1 with
                | none => .containsResp false
                | some (j', s') =>
                    if r.perms side j' i = s' then
                      .containsResp (decide ((vec side j' : ℤ) = p.2))
                    else .containsResp false
          have heq : (fun ω : Ω ↦ (oracleExecState alg ω r x y (k' + 1) hk).resps
              (Fin.last k')) = fR ∘ fun ω ↦
                (alg.step ⟨k', hk⟩ (ω, (oracleExecState alg ω r x y k'
                  (Nat.le_of_succ_le hk)).resps),
                 (oracleExecState alg ω r x y k' (Nat.le_of_succ_le hk)).hits,
                 (oracleExecState alg ω r x y k' (Nat.le_of_succ_le hk)).accessed) := by
            funext ω; rw [Function.comp_apply, oracleExecState_succ]; dsimp only [fR]
            cases alg.step ⟨k', hk⟩ _ with
            | askVolume _ => simp [oracleStepState_askVolume]
            | askSample _ => simp [oracleStepState_askSample]
            | askContains p idx =>
                rw [oracleStepState_askContains]; dsimp only
                by_cases hR : p ∈ baseRow n ℓ
                · simp [hR]
                · simp only [hR, ↓reduceIte]
                  cases decodeBlockShift n ℓ p.1 with
                  | none => simp
                  | some js =>
                      dsimp only
                      by_cases hπ : r.perms (splitSideIdx idx).1 js.1 (splitSideIdx idx).2 =
                        js.2 <;>
                        simp [hπ]
          rw [heq]; exact (Measurable.of_discrete (f := fR)).comp htriple
        · have heq : (fun ω : Ω ↦ (oracleExecState alg ω r x y (k' + 1) hk).resps
              i.castSucc) = fun ω ↦
                (oracleExecState alg ω r x y k' (Nat.le_of_succ_le hk)).resps i := by
            funext ω; rw [oracleExecState_succ]; dsimp only
            cases alg.step ⟨k', hk⟩ _ with
            | askVolume _ => simp [oracleStepState_askVolume]
            | askSample _ => simp [oracleStepState_askSample]
            | askContains p idx =>
                rw [oracleStepState_askContains]; dsimp only
                by_cases hR : p ∈ baseRow n ℓ
                · simp [hR]
                · simp only [hR, ↓reduceIte]
                  cases decodeBlockShift n ℓ p.1 with
                  | none => simp
                  | some js =>
                      dsimp only
                      by_cases hπ : r.perms (splitSideIdx idx).1 js.1 (splitSideIdx idx).2 =
                        js.2 <;>
                        simp [hπ]
          rw [heq]; exact (measurable_pi_apply i).comp hr'
      · let fH : UnionQueryCmd (2 * n) (ℤ × ℤ) × (Bool → Fin ℓ → ℕ) ×
            (Bool → Fin ℓ → Bool) → (Bool → Fin ℓ → ℕ) := fun z ↦
          match z.1 with
          | .askVolume _ => z.2.1
          | .askSample idx =>
              let (side, _) := splitSideIdx idx
              let (j', _) := r.bs ⟨k', hk⟩
              fun sd j'' ↦ if sd = side ∧ j'' = j' then z.2.1 side j' + 1 else z.2.1 sd j''
          | .askContains p idx =>
              let (side, _) := splitSideIdx idx
              if p ∈ baseRow n ℓ then z.2.1
              else match decodeBlockShift n ℓ p.1 with
              | none => z.2.1
              | some (j', _) =>
                  fun sd j'' ↦ if sd = side ∧ j'' = j' then z.2.1 side j' + 1 else z.2.1 sd j''
        have heq : (fun ω : Ω ↦ (oracleExecState alg ω r x y (k' + 1) hk).hits) =
            fH ∘ fun ω ↦
              (alg.step ⟨k', hk⟩ (ω, (oracleExecState alg ω r x y k'
                (Nat.le_of_succ_le hk)).resps),
               (oracleExecState alg ω r x y k' (Nat.le_of_succ_le hk)).hits,
               (oracleExecState alg ω r x y k' (Nat.le_of_succ_le hk)).accessed) := by
          funext ω; rw [Function.comp_apply, oracleExecState_succ]; dsimp only [fH]
          cases alg.step ⟨k', hk⟩ _ with
          | askVolume _ => rw [oracleStepState_askVolume]
          | askSample _ => rw [oracleStepState_askSample]
          | askContains p idx =>
              rw [oracleStepState_askContains]; dsimp only
              by_cases hR : p ∈ baseRow n ℓ
              · simp [hR]
              · simp only [hR, ↓reduceIte]
                cases decodeBlockShift n ℓ p.1 with
                | none => rfl
                | some js =>
                    dsimp only
                    by_cases hπ : r.perms (splitSideIdx idx).1 js.1 (splitSideIdx idx).2 = js.2 <;>
                      simp [hπ]
        rw [heq]; exact (Measurable.of_discrete (f := fH)).comp htriple
      · let fA : UnionQueryCmd (2 * n) (ℤ × ℤ) × (Bool → Fin ℓ → ℕ) ×
            (Bool → Fin ℓ → Bool) → (Bool → Fin ℓ → Bool) := fun z ↦
          match z.1 with
          | .askVolume _ => z.2.2
          | .askSample idx =>
              let (side, _) := splitSideIdx idx
              let (j', _) := r.bs ⟨k', hk⟩
              let hit := z.2.1 side j'
              let c : Fin (n + 1) :=
                if hr : hit < q then r.coins side j' ⟨hit, hr⟩ else ⟨0, Nat.succ_pos n⟩
              fun sd j'' ↦
                if sd = side ∧ j'' = j' ∧ c.1 = 0 then true else z.2.2 sd j''
          | .askContains p idx =>
              let (side, i) := splitSideIdx idx
              if p ∈ baseRow n ℓ then z.2.2
              else match decodeBlockShift n ℓ p.1 with
              | none => z.2.2
              | some (j', s') =>
                  if r.perms side j' i = s' then
                    fun sd j'' ↦ if sd = side ∧ j'' = j' then true else z.2.2 sd j''
                  else z.2.2
        have heq : (fun ω : Ω ↦ (oracleExecState alg ω r x y (k' + 1) hk).accessed) =
            fA ∘ fun ω ↦
              (alg.step ⟨k', hk⟩ (ω, (oracleExecState alg ω r x y k'
                (Nat.le_of_succ_le hk)).resps),
               (oracleExecState alg ω r x y k' (Nat.le_of_succ_le hk)).hits,
               (oracleExecState alg ω r x y k' (Nat.le_of_succ_le hk)).accessed) := by
          funext ω; rw [Function.comp_apply, oracleExecState_succ]; dsimp only [fA]
          cases alg.step ⟨k', hk⟩ _ with
          | askVolume _ => rw [oracleStepState_askVolume]
          | askSample _ => rw [oracleStepState_askSample]
          | askContains p idx =>
              rw [oracleStepState_askContains]; dsimp only
              by_cases hR : p ∈ baseRow n ℓ
              · simp [hR]
              · simp only [hR, ↓reduceIte]
                cases decodeBlockShift n ℓ p.1 with
                | none => rfl
                | some js =>
                    dsimp only
                    by_cases hπ : r.perms (splitSideIdx idx).1 js.1 (splitSideIdx idx).2 = js.2 <;>
                      simp [hπ]
        rw [heq]; exact (Measurable.of_discrete (f := fA)).comp htriple

/-! ## Compilation of Algorithm 3 into a `GapHammingTree ℓ` -/

/-- Compile Algorithm 3 for fixed `(ω, r)` into a deterministic adaptive `GapHammingTree ℓ`
that caches accessed bits so each `(side, j)` is queried at most once (`main-arxiv.tex:728-731`). -/
noncomputable def oracleToGapHammingTreeAux {Ω : Type*} [MeasurableSpace Ω] {n ℓ q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω (2 * n) (ℤ × ℤ) q)
    (ω : Ω) (r : OracleRand n ℓ q) :
    (rem k : ℕ) → k + rem = q → OracleState ℓ k → (Bool → Fin ℓ → Option SignElem) →
      GapHammingTree ℓ
  | 0, k, hk, st, _ =>
      let resps : Fin q → UnionQueryResp (ℤ × ℤ) := fun t ↦ st.resps ⟨t.1, by omega⟩
      let est : ℝ := ((5 / 2 : ℝ) * (n : ℝ) * (ℓ : ℝ) - alg.finish (ω, resps)) * (2 / (n : ℝ))
      .leaf (decide (0 < est))
  | rem + 1, k, hk, st, cache =>
      have hkq : k < q := by omega
      have hnext : (k + 1) + rem = q := by omega
      let cmd := alg.step ⟨k, hkq⟩ (ω, st.resps)
      let stepWith (resp : UnionQueryResp (ℤ × ℤ)) (hits' : Bool → Fin ℓ → ℕ)
          (acc' : Bool → Fin ℓ → Bool) (cache' : Bool → Fin ℓ → Option SignElem) :
          GapHammingTree ℓ :=
        oracleToGapHammingTreeAux alg ω r rem (k + 1) hnext
          ⟨Fin.snoc st.resps resp, hits', acc'⟩ cache'
      let queryBit (side : Bool) (j : Fin ℓ)
          (cont : SignElem → (Bool → Fin ℓ → Option SignElem) → GapHammingTree ℓ) :
          GapHammingTree ℓ :=
        match cache side j with
        | some v => cont v cache
        | none =>
            let cacheNeg : Bool → Fin ℓ → Option SignElem := fun sd j' ↦
              if sd = side ∧ j' = j then some negSign else cache sd j'
            let cachePos : Bool → Fin ℓ → Option SignElem := fun sd j' ↦
              if sd = side ∧ j' = j then some posSign else cache sd j'
            if side then .queryY j (cont negSign cacheNeg) (cont posSign cachePos)
            else .queryX j (cont negSign cacheNeg) (cont posSign cachePos)
      match cmd with
      | .askVolume _ =>
          stepWith (.volResp (((n + 1) * ℓ : ℕ) : ℝ)) st.hits st.accessed cache
      | .askSample idx =>
          let (side, i) := splitSideIdx idx
          let (j, s) := r.bs ⟨k, hkq⟩
          let hit := st.hits side j
          let c : Fin (n + 1) :=
            if hr : hit < q then r.coins side j ⟨hit, hr⟩ else ⟨0, Nat.succ_pos n⟩
          let hits' := fun sd j' ↦ if sd = side ∧ j' = j then hit + 1 else st.hits sd j'
          if c.1 = 0 then
            let acc' := fun sd j' ↦ if sd = side ∧ j' = j then true else st.accessed sd j'
            queryBit side j fun v cache' ↦
              stepWith (.sampleResp
                ((((j.1 + 1) * n + ((r.perms side j i).1 + 1) : ℕ) : ℤ), (v : ℤ)))
                hits' acc' cache'
          else
            stepWith (.sampleResp ((((j.1 + 1) * n + (s.1 + 1) : ℕ) : ℤ), (0 : ℤ)))
              hits' st.accessed cache
      | .askContains p idx =>
          let (side, i) := splitSideIdx idx
          if p ∈ baseRow n ℓ then
            stepWith (.containsResp true) st.hits st.accessed cache
          else
            match decodeBlockShift n ℓ p.1 with
            | none => stepWith (.containsResp false) st.hits st.accessed cache
            | some (j, s) =>
                let hit := st.hits side j
                let hits' := fun sd j' ↦ if sd = side ∧ j' = j then hit + 1 else st.hits sd j'
                if r.perms side j i = s then
                  let acc' := fun sd j' ↦ if sd = side ∧ j' = j then true else st.accessed sd j'
                  queryBit side j fun v cache' ↦
                    stepWith (.containsResp (decide ((v : ℤ) = p.2))) hits' acc' cache'
                else
                  stepWith (.containsResp false) hits' st.accessed cache

/-- Top-level `GapHammingTree ℓ` compiled from `alg` and Algorithm 3 randomness `(ω, r)`. -/
noncomputable def oracleToGapHammingTree {Ω : Type*} [MeasurableSpace Ω] {n ℓ q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω (2 * n) (ℤ × ℤ) q)
    (ω : Ω) (r : OracleRand n ℓ q) : GapHammingTree ℓ :=
  oracleToGapHammingTreeAux alg ω r q 0 (zero_add q)
    ⟨Fin.elim0, fun _ _ ↦ 0, fun _ _ ↦ false⟩ (fun _ _ ↦ none)

/-- Unfolding lemma for `oracleToGapHammingTree`. -/
theorem oracleToGapHammingTree_eq {Ω : Type*} [MeasurableSpace Ω] {n ℓ q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω (2 * n) (ℤ × ℤ) q)
    (ω : Ω) (r : OracleRand n ℓ q) :
    oracleToGapHammingTree alg ω r =
      oracleToGapHammingTreeAux alg ω r q 0 (zero_add q)
        ⟨Fin.elim0, fun _ _ ↦ 0, fun _ _ ↦ false⟩ (fun _ _ ↦ none) := by rfl

/-- Exact evaluation and coordinate-access specification of `oracleToGapHammingTreeAux`. -/
theorem oracleToGapHammingTreeAux_spec {Ω : Type*} [MeasurableSpace Ω] {n ℓ q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω (2 * n) (ℤ × ℤ) q)
    (ω : Ω) (r : OracleRand n ℓ q) (x y : SignVec ℓ) :
    ∀ (rem k : ℕ) (hk : k + rem = q) (cache : Bool → Fin ℓ → Option SignElem),
      (∀ sd j v, cache sd j = some v → v = (if sd then y j else x j)) →
      (∀ sd j, (cache sd j).isSome = (oracleExecState alg ω r x y k (by omega)).accessed sd j) →
      let t := oracleToGapHammingTreeAux alg ω r rem k hk
        (oracleExecState alg ω r x y k (by omega)) cache
      t.eval x y =
        decide (0 < ((5 / 2 : ℝ) * (n : ℝ) * (ℓ : ℝ) - oracleExecFinish alg ω r x y) *
          (2 / (n : ℝ))) ∧
      t.accesses x y +
        (Finset.univ.filter fun sj : Bool × Fin ℓ ↦
          (oracleExecState alg ω r x y k (by omega)).accessed sj.1 sj.2 = true).card =
        (Finset.univ.filter fun sj : Bool × Fin ℓ ↦
          (oracleExecState alg ω r x y q le_rfl).accessed sj.1 sj.2 = true).card := by
  intro rem
  induction rem with
  | zero =>
      intro k hk cache _ _
      have hkq : k = q := by omega
      subst hkq
      dsimp only [oracleToGapHammingTreeAux]
      rw [oracleExecFinish_eq]
      exact ⟨by simp only [GapHammingTree.eval_leaf, Fin.eta],
        by simp [GapHammingTree.accesses_leaf]⟩
  | succ rem ih =>
      intro k hk cache hagree hdom
      dsimp only
      set st := oracleExecState alg ω r x y k (by omega)
      have hst_next : oracleExecState alg ω r x y (k + 1) (by omega) =
          oracleStepState (by omega) r.perms r.bs r.coins x y
            (alg.step ⟨k, by omega⟩ (ω, st.resps)) st :=
        rfl
      have hquery_step : ∀ (side : Bool) (j : Fin ℓ)
          (resp : SignElem → UnionQueryResp (ℤ × ℤ)) (hits' : Bool → Fin ℓ → ℕ),
          let acc' : Bool → Fin ℓ → Bool := fun sd j' ↦
            if sd = side ∧ j' = j then true else st.accessed sd j'
          let vTrue : SignElem := if side then y j else x j
          oracleExecState alg ω r x y (k + 1) (by omega) =
            ⟨Fin.snoc st.resps (resp vTrue), hits', acc'⟩ →
          let cont : SignElem → (Bool → Fin ℓ → Option SignElem) → GapHammingTree ℓ :=
            fun v cache' ↦ oracleToGapHammingTreeAux alg ω r rem (k + 1) (by omega)
              ⟨Fin.snoc st.resps (resp v), hits', acc'⟩ cache'
          let tree : GapHammingTree ℓ :=
            match cache side j with
            | some v => cont v cache
            | none =>
                let cacheNeg : Bool → Fin ℓ → Option SignElem := fun sd j' ↦
                  if sd = side ∧ j' = j then some negSign else cache sd j'
                let cachePos : Bool → Fin ℓ → Option SignElem := fun sd j' ↦
                  if sd = side ∧ j' = j then some posSign else cache sd j'
                if side then .queryY j (cont negSign cacheNeg) (cont posSign cachePos)
                else .queryX j (cont negSign cacheNeg) (cont posSign cachePos)
          tree.eval x y =
            decide (0 < ((5 / 2 : ℝ) * (n : ℝ) * (ℓ : ℝ) - oracleExecFinish alg ω r x y) *
              (2 / (n : ℝ))) ∧
          tree.accesses x y +
            (Finset.univ.filter fun sj : Bool × Fin ℓ ↦ st.accessed sj.1 sj.2 = true).card =
            (Finset.univ.filter fun sj : Bool × Fin ℓ ↦
              (oracleExecState alg ω r x y q le_rfl).accessed sj.1 sj.2 = true).card := by
        intro side j resp hits' acc' vTrue hnext_eq cont tree
        cases hc : cache side j with
        | some v =>
            have hv : v = vTrue := hagree side j v hc
            have hwas : st.accessed side j = true := by
              have := hdom side j; rw [hc] at this; exact this.symm
            have hacc_eq : acc' = st.accessed := by
              funext sd j'; dsimp only [acc']; split_ifs with h
              · rcases h with ⟨rfl, rfl⟩; exact hwas.symm
              · rfl
            have hdom' : ∀ sd j', (cache sd j').isSome =
                (oracleExecState alg ω r x y (k + 1) (by omega)).accessed sd j' := fun sd j' ↦ by
              rw [hnext_eq]; dsimp only; rw [hacc_eq]; exact hdom sd j'
            have hres := ih (k + 1) (by omega) cache hagree hdom'
            have htree_eq : tree = oracleToGapHammingTreeAux alg ω r rem (k + 1) (by omega)
                (oracleExecState alg ω r x y (k + 1) (by omega)) cache := by
              simp only [tree, hc, cont, hnext_eq, hv]
            rw [htree_eq]
            dsimp only at hres
            refine ⟨hres.1, ?_⟩
            have hcard_eq : (Finset.univ.filter fun sj : Bool × Fin ℓ ↦
                (oracleExecState alg ω r x y (k + 1) (by omega)).accessed sj.1 sj.2 = true).card =
                (Finset.univ.filter fun sj : Bool × Fin ℓ ↦ st.accessed sj.1 sj.2 = true).card := by
              rw [hnext_eq]; dsimp only; rw [hacc_eq]
            rw [← hcard_eq]
            exact hres.2
        | none =>
            have hwas : st.accessed side j = false := by
              have := hdom side j; rw [hc] at this; exact this.symm
            let cacheNew : Bool → Fin ℓ → Option SignElem := fun sd j' ↦
              if sd = side ∧ j' = j then some vTrue else cache sd j'
            have hagree' : ∀ sd j' v, cacheNew sd j' = some v →
                v = (if sd then y j' else x j') := by
              intro sd j' v h
              dsimp only [cacheNew] at h
              split_ifs at h with hEq
              · rcases hEq with ⟨rfl, rfl⟩; injection h with h'; exact h'.symm
              · exact hagree sd j' v h
            have hdom' : ∀ sd j', (cacheNew sd j').isSome =
                (oracleExecState alg ω r x y (k + 1) (by omega)).accessed sd j' := by
              intro sd j'
              rw [hnext_eq]
              dsimp only [cacheNew, acc']
              split_ifs with hEq
              · rfl
              · exact hdom sd j'
            have hres := ih (k + 1) (by omega) cacheNew hagree' hdom'
            have hcard_inc :
                (Finset.univ.filter fun sj : Bool × Fin ℓ ↦ acc' sj.1 sj.2 = true).card =
                (Finset.univ.filter fun sj : Bool × Fin ℓ ↦ st.accessed sj.1 sj.2 =
                  true).card + 1 := by
              have hnotmem : (side, j) ∉
                  Finset.univ.filter fun sj : Bool × Fin ℓ ↦ st.accessed sj.1 sj.2 = true := by
                simp [hwas]
              have hins : (Finset.univ.filter fun sj : Bool × Fin ℓ ↦ acc' sj.1 sj.2 = true) =
                  insert (side, j)
                    (Finset.univ.filter fun sj : Bool × Fin ℓ ↦ st.accessed sj.1 sj.2 = true) := by
                ext ⟨sd, j'⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Prod.mk.injEq, acc']
                by_cases hEq : sd = side ∧ j' = j
                · simp [hEq]
                · simp [hEq]
              rw [hins, Finset.card_insert_of_notMem hnotmem]
            have hbranch : tree.eval x y = (cont vTrue cacheNew).eval x y ∧
                tree.accesses x y = 1 + (cont vTrue cacheNew).accesses x y := by
              dsimp only [tree]
              rw [hc]
              cases side with
              | false =>
                  rcases (x j).2 with hneg | hpos
                  · have hv : x j = negSign := Subtype.ext (hneg.trans val_negSign.symm)
                    have hne1 : (x j : ℤ) ≠ 1 := by rw [hneg]; decide
                    simp only [Bool.false_eq_true, ↓reduceIte, GapHammingTree.eval_queryX,
                      GapHammingTree.accesses_queryX, hne1]
                    dsimp only [cacheNew, vTrue]
                    simp only [Bool.false_eq_true, ↓reduceIte, hv, and_self]
                  · have hv : x j = posSign := Subtype.ext (hpos.trans val_posSign.symm)
                    simp only [Bool.false_eq_true, ↓reduceIte, GapHammingTree.eval_queryX,
                      GapHammingTree.accesses_queryX, hpos]
                    dsimp only [cacheNew, vTrue]
                    simp only [Bool.false_eq_true, ↓reduceIte, hv, and_self]
              | true =>
                  rcases (y j).2 with hneg | hpos
                  · have hv : y j = negSign := Subtype.ext (hneg.trans val_negSign.symm)
                    have hne1 : (y j : ℤ) ≠ 1 := by rw [hneg]; decide
                    simp only [↓reduceIte, GapHammingTree.eval_queryY,
                      GapHammingTree.accesses_queryY, hne1]
                    dsimp only [cacheNew, vTrue]
                    simp only [↓reduceIte, hv, and_self]
                  · have hv : y j = posSign := Subtype.ext (hpos.trans val_posSign.symm)
                    simp only [↓reduceIte, GapHammingTree.eval_queryY,
                      GapHammingTree.accesses_queryY, hpos]
                    dsimp only [cacheNew, vTrue]
                    simp only [↓reduceIte, hv, and_self]
            have hcont_eq : cont vTrue cacheNew =
                oracleToGapHammingTreeAux alg ω r rem (k + 1) (by omega)
                  (oracleExecState alg ω r x y (k + 1) (by omega)) cacheNew := by
              simp only [cont, hnext_eq]
            rw [hbranch.1, hbranch.2, hcont_eq]
            dsimp only at hres
            refine ⟨hres.1, ?_⟩
            have hcard_eq : (Finset.univ.filter fun sj : Bool × Fin ℓ ↦
                (oracleExecState alg ω r x y (k + 1) (by omega)).accessed sj.1 sj.2 = true).card =
                (Finset.univ.filter fun sj : Bool × Fin ℓ ↦
                  st.accessed sj.1 sj.2 = true).card + 1 := by
              rw [hnext_eq]; exact hcard_inc
            have h2 := hres.2
            omega
      unfold oracleToGapHammingTreeAux
      dsimp only
      cases hcmd : alg.step ⟨k, by omega⟩ (ω, st.resps) with
      | askVolume idx =>
          dsimp only
          have hnext : oracleExecState alg ω r x y (k + 1) (by omega) =
              ⟨Fin.snoc st.resps (.volResp (((n + 1) * ℓ : ℕ) : ℝ)), st.hits, st.accessed⟩ := by
            rw [hst_next, hcmd]; rfl
          have hdom' : ∀ sd j', (cache sd j').isSome =
              (oracleExecState alg ω r x y (k + 1) (by omega)).accessed sd j' := by
            rw [hnext]; exact hdom
          have hih := ih (k + 1) (by omega) cache hagree hdom'
          dsimp only at hih
          rw [hnext] at hih
          exact hih
      | askSample idx =>
          dsimp only
          let side := (splitSideIdx idx).1
          let i := (splitSideIdx idx).2
          let j := (r.bs ⟨k, by omega⟩).1
          let s := (r.bs ⟨k, by omega⟩).2
          let hit := st.hits side j
          let c : Fin (n + 1) :=
            if hr : hit < q then r.coins side j ⟨hit, hr⟩ else ⟨0, Nat.succ_pos n⟩
          let hits' := fun sd j' ↦ if sd = side ∧ j' = j then hit + 1 else st.hits sd j'
          by_cases hc0 : c.1 = 0
          · dsimp only [side, i, j, s, hit, c, hits'] at hc0 ⊢
            simp only [hc0, ↓reduceIte]
            refine hquery_step side j
              (fun v ↦ .sampleResp
                ((((j.1 + 1) * n + ((r.perms side j i).1 + 1) : ℕ) : ℤ), (v : ℤ)))
              hits' ?_
            rw [hst_next, hcmd, oracleStepState_askSample]
            dsimp only [side, i, j, s, hit, c, hits']
            rw [oracleSamplePt_of_eq_zero _ _ _ _ _ hc0]
            have hite : (if (splitSideIdx idx).1 = true then y else x) (r.bs ⟨k, by omega⟩).1 =
                (if (splitSideIdx idx).1 = true then y (r.bs ⟨k, by omega⟩).1
                 else x (r.bs ⟨k, by omega⟩).1) :=
              apply_ite (fun f : SignVec ℓ ↦ f (r.bs ⟨k, by omega⟩).1) _ y x
            simp only [hite]
            congr 1; funext sd j'
            by_cases h1 : sd = (splitSideIdx idx).1 ∧ j' = (r.bs ⟨k, by omega⟩).1
            · have h2 : sd = (splitSideIdx idx).1 ∧ j' = (r.bs ⟨k, by omega⟩).1 ∧
                  (if hr : st.hits (splitSideIdx idx).1 (r.bs ⟨k, by omega⟩).1 < q then
                    r.coins (splitSideIdx idx).1 (r.bs ⟨k, by omega⟩).1
                      ⟨st.hits (splitSideIdx idx).1 (r.bs ⟨k, by omega⟩).1, hr⟩
                  else ⟨0, Nat.succ_pos n⟩).1 = 0 := ⟨h1.1, h1.2, hc0⟩
              simp only [h1, h2, and_self, ↓reduceIte]
            · have h2 : ¬ (sd = (splitSideIdx idx).1 ∧ j' = (r.bs ⟨k, by omega⟩).1 ∧
                  (if hr : st.hits (splitSideIdx idx).1 (r.bs ⟨k, by omega⟩).1 < q then
                    r.coins (splitSideIdx idx).1 (r.bs ⟨k, by omega⟩).1
                      ⟨st.hits (splitSideIdx idx).1 (r.bs ⟨k, by omega⟩).1, hr⟩
                  else ⟨0, Nat.succ_pos n⟩).1 = 0) := fun h ↦ h1 ⟨h.1, h.2.1⟩
              simp only [h1, h2, ↓reduceIte]
          · dsimp only [side, i, j, s, hit, c, hits'] at hc0 ⊢
            simp only [hc0, ↓reduceIte]
            have hnext : oracleExecState alg ω r x y (k + 1) (by omega) =
                ⟨Fin.snoc st.resps
                  (.sampleResp ((((j.1 + 1) * n + (s.1 + 1) : ℕ) : ℤ), (0 : ℤ))),
                  hits', st.accessed⟩ := by
              rw [hst_next, hcmd, oracleStepState_askSample]
              dsimp only [side, i, j, s, hit, c, hits']
              rw [oracleSamplePt_of_ne_zero _ _ _ _ _ hc0]
              congr 1; funext sd j'
              have h2 : ¬ (sd = (splitSideIdx idx).1 ∧ j' = (r.bs ⟨k, by omega⟩).1 ∧
                  (if hr : st.hits (splitSideIdx idx).1 (r.bs ⟨k, by omega⟩).1 < q then
                    r.coins (splitSideIdx idx).1 (r.bs ⟨k, by omega⟩).1
                      ⟨st.hits (splitSideIdx idx).1 (r.bs ⟨k, by omega⟩).1, hr⟩
                  else ⟨0, Nat.succ_pos n⟩).1 = 0) := fun h ↦ hc0 h.2.2
              simp only [h2, ↓reduceIte]
            have hdom' : ∀ sd j', (cache sd j').isSome =
                (oracleExecState alg ω r x y (k + 1) (by omega)).accessed sd j' := by
              rw [hnext]; exact hdom
            have hih := ih (k + 1) (by omega) cache hagree hdom'
            dsimp only at hih
            rw [hnext] at hih
            exact hih
      | askContains p idx =>
          dsimp only
          let side := (splitSideIdx idx).1
          let i := (splitSideIdx idx).2
          by_cases hR : p ∈ baseRow n ℓ
          · simp only [hR, ↓reduceIte]
            have hnext : oracleExecState alg ω r x y (k + 1) (by omega) =
                ⟨Fin.snoc st.resps (.containsResp true), st.hits, st.accessed⟩ := by
              rw [hst_next, hcmd, oracleStepState_askContains]; simp [hR]
            have hdom' : ∀ sd j', (cache sd j').isSome =
                (oracleExecState alg ω r x y (k + 1) (by omega)).accessed sd j' := by
              rw [hnext]; exact hdom
            have hih := ih (k + 1) (by omega) cache hagree hdom'
            dsimp only at hih
            rw [hnext] at hih
            exact hih
          · simp only [hR, ↓reduceIte]
            cases hd : decodeBlockShift n ℓ p.1 with
            | none =>
                have hnext : oracleExecState alg ω r x y (k + 1) (by omega) =
                    ⟨Fin.snoc st.resps (.containsResp false), st.hits, st.accessed⟩ := by
                  rw [hst_next, hcmd, oracleStepState_askContains]; simp [hR, hd]
                have hdom' : ∀ sd j', (cache sd j').isSome =
                    (oracleExecState alg ω r x y (k + 1) (by omega)).accessed sd j' := by
                  rw [hnext]; exact hdom
                have hih := ih (k + 1) (by omega) cache hagree hdom'
                dsimp only at hih
                rw [hnext] at hih
                exact hih
            | some js =>
                rcases js with ⟨j, s⟩
                dsimp only
                let hit := st.hits side j
                let hits' := fun sd j' ↦ if sd = side ∧ j' = j then hit + 1 else st.hits sd j'
                by_cases hπ : r.perms side j i = s
                · dsimp only [side, i, hit, hits'] at hπ ⊢
                  simp only [hπ, ↓reduceIte]
                  refine hquery_step side j
                    (fun v ↦ .containsResp (decide ((v : ℤ) = p.2))) hits' ?_
                  rw [hst_next, hcmd, oracleStepState_askContains]
                  dsimp only [side, i, hit, hits']
                  simp only [hR, ↓reduceIte, hd, hπ]
                  have hite : (if (splitSideIdx idx).1 = true then y else x) j =
                      (if (splitSideIdx idx).1 = true then y j else x j) :=
                    apply_ite (fun f : SignVec ℓ ↦ f j) _ y x
                  simp only [hite]
                · dsimp only [side, i, hit, hits'] at hπ ⊢
                  simp only [hπ, ↓reduceIte]
                  have hnext : oracleExecState alg ω r x y (k + 1) (by omega) =
                      ⟨Fin.snoc st.resps (.containsResp false), hits', st.accessed⟩ := by
                    rw [hst_next, hcmd, oracleStepState_askContains]
                    dsimp only [side, i, hit, hits']
                    simp only [hR, ↓reduceIte, hd, hπ]
                  have hdom' : ∀ sd j', (cache sd j').isSome =
                      (oracleExecState alg ω r x y (k + 1) (by omega)).accessed sd j' := by
                    rw [hnext]; exact hdom
                  have hih := ih (k + 1) (by omega) cache hagree hdom'
                  dsimp only at hih
                  rw [hnext] at hih
                  exact hih

private def encodeGapHammingTree {ℓ : ℕ} : GapHammingTree ℓ → ℕ
  | .leaf b => 3 * (if b then 1 else 0)
  | .queryX j l r =>
      3 * Nat.pair j.1 (Nat.pair (encodeGapHammingTree l) (encodeGapHammingTree r)) + 1
  | .queryY j l r =>
      3 * Nat.pair j.1 (Nat.pair (encodeGapHammingTree l) (encodeGapHammingTree r)) + 2

private theorem encodeGapHammingTree_injective {ℓ : ℕ} :
    Function.Injective (encodeGapHammingTree (ℓ := ℓ)) := by
  intro t₁
  induction t₁ with
  | leaf b₁ =>
      intro t₂ h
      cases t₂ with
      | leaf b₂ =>
          dsimp only [encodeGapHammingTree] at h
          cases b₁ <;> cases b₂ <;> simp_all
      | queryX _ _ _ => dsimp only [encodeGapHammingTree] at h; omega
      | queryY _ _ _ => dsimp only [encodeGapHammingTree] at h; omega
  | queryX j₁ l₁ r₁ ihl ihr =>
      intro t₂ h
      cases t₂ with
      | leaf _ => dsimp only [encodeGapHammingTree] at h; omega
      | queryX j₂ l₂ r₂ =>
          dsimp only [encodeGapHammingTree] at h
          have hp : Nat.pair j₁.1 (Nat.pair (encodeGapHammingTree l₁) (encodeGapHammingTree r₁)) =
              Nat.pair j₂.1 (Nat.pair (encodeGapHammingTree l₂) (encodeGapHammingTree r₂)) := by
            omega
          have h1 := congrArg Nat.unpair hp
          simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
          have h2 := congrArg Nat.unpair h1.2
          simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
          rw [Fin.ext h1.1, ihl h2.1, ihr h2.2]
      | queryY _ _ _ => dsimp only [encodeGapHammingTree] at h; omega
  | queryY j₁ l₁ r₁ ihl ihr =>
      intro t₂ h
      cases t₂ with
      | leaf _ => dsimp only [encodeGapHammingTree] at h; omega
      | queryX _ _ _ => dsimp only [encodeGapHammingTree] at h; omega
      | queryY j₂ l₂ r₂ =>
          dsimp only [encodeGapHammingTree] at h
          have hp : Nat.pair j₁.1 (Nat.pair (encodeGapHammingTree l₁) (encodeGapHammingTree r₁)) =
              Nat.pair j₂.1 (Nat.pair (encodeGapHammingTree l₂) (encodeGapHammingTree r₂)) := by
            omega
          have h1 := congrArg Nat.unpair hp
          simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
          have h2 := congrArg Nat.unpair h1.2
          simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
          rw [Fin.ext h1.1, ihl h2.1, ihr h2.2]

/-- Joint measurability of `oracleToGapHammingTree` on `Ω × OracleRand n ℓ q`. -/
theorem measurable_oracleToGapHammingTree {Ω : Type*} [MeasurableSpace Ω] {n ℓ q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω (2 * n) (ℤ × ℤ) q) :
    Measurable fun p : Ω × OracleRand n ℓ q ↦ oracleToGapHammingTree alg p.1 p.2 := by
  have : Countable (GapHammingTree ℓ) :=
    Function.Injective.countable encodeGapHammingTree_injective
  have : DiscreteMeasurableSpace (GapHammingTree ℓ × GapHammingTree ℓ) :=
    ⟨fun s ↦ (Set.to_countable s).measurableSet⟩
  refine measurable_from_prod_countable_left fun r ↦ ?_
  have haux : ∀ (rem k : ℕ) (hk : k + rem = q)
      (stFn : Ω → OracleState ℓ k)
      (hresps : Measurable fun ω ↦ (stFn ω).resps)
      (hhits : Measurable fun ω ↦ (stFn ω).hits)
      (hacc : Measurable fun ω ↦ (stFn ω).accessed)
      (cache : Bool → Fin ℓ → Option SignElem),
      Measurable fun ω ↦ oracleToGapHammingTreeAux alg ω r rem k hk (stFn ω) cache := by
    intro rem
    induction rem with
    | zero =>
        intro k hk stFn hresps _ _ _
        have hresps_q : Measurable fun ω : Ω ↦
            (fun t : Fin q ↦ (stFn ω).resps ⟨t.1, by omega⟩) :=
          Measurable.of_eval fun t ↦ (measurable_pi_apply (⟨t.1, by omega⟩ : Fin k)).comp hresps
        have hest : Measurable fun ω : Ω ↦
            ((5 / 2 : ℝ) * (n : ℝ) * (ℓ : ℝ) -
              alg.finish (ω, fun t : Fin q ↦ (stFn ω).resps ⟨t.1, by omega⟩)) *
              (2 / (n : ℝ)) :=
          (measurable_const.sub
            (alg.measurable_finish.comp (measurable_id.prodMk hresps_q))).mul_const _
        have hpos : MeasurableSet {ω : Ω | 0 < ((5 / 2 : ℝ) * (n : ℝ) * (ℓ : ℝ) -
            alg.finish (ω, fun t : Fin q ↦ (stFn ω).resps ⟨t.1, by omega⟩)) *
              (2 / (n : ℝ))} := measurableSet_lt measurable_const hest
        have hbool : Measurable fun ω : Ω ↦ decide (0 < ((5 / 2 : ℝ) * (n : ℝ) * (ℓ : ℝ) -
            alg.finish (ω, fun t : Fin q ↦ (stFn ω).resps ⟨t.1, by omega⟩)) *
              (2 / (n : ℝ))) := by
          have heq : (fun ω : Ω ↦ decide (0 < ((5 / 2 : ℝ) * (n : ℝ) * (ℓ : ℝ) -
              alg.finish (ω, fun t : Fin q ↦ (stFn ω).resps ⟨t.1, by omega⟩)) *
                (2 / (n : ℝ)))) =
              fun ω ↦ if 0 < ((5 / 2 : ℝ) * (n : ℝ) * (ℓ : ℝ) -
                alg.finish (ω, fun t : Fin q ↦ (stFn ω).resps ⟨t.1, by omega⟩)) *
                  (2 / (n : ℝ)) then true else false := by
            funext ω
            by_cases h : 0 < ((5 / 2 : ℝ) * (n : ℝ) * (ℓ : ℝ) -
                alg.finish (ω, fun t : Fin q ↦ (stFn ω).resps ⟨t.1, by omega⟩)) *
                  (2 / (n : ℝ)) <;>
              simp [h]
          rw [heq]; exact measurable_const.ite hpos measurable_const
        exact (Measurable.of_discrete (f := GapHammingTree.leaf (ℓ := ℓ))).comp hbool
    | succ rem ih =>
        intro k hk stFn hresps hhits hacc cache
        have hcmd : Measurable fun ω : Ω ↦ alg.step ⟨k, by omega⟩ (ω, (stFn ω).resps) :=
          (alg.measurable_step ⟨k, by omega⟩).comp (measurable_id.prodMk hresps)
        have hdisc_cmd : DiscreteMeasurableSpace (UnionQueryCmd (2 * n) (ℤ × ℤ)) :=
          discreteMeasurableSpace_unionQueryCmd_int (2 * n)
        have : Countable (UnionQueryCmd (2 * n) (ℤ × ℤ)) :=
          (unionQueryCmdEquiv (2 * n) (ℤ × ℤ)).countable_iff.mpr inferInstance
        have hsnoc (resp : UnionQueryResp (ℤ × ℤ)) :
            Measurable fun ω : Ω ↦
              (Fin.snoc (stFn ω).resps resp : Fin (k + 1) → UnionQueryResp (ℤ × ℤ)) := by
          refine Measurable.of_eval fun j ↦ ?_
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp only [Fin.snoc_last]; exact measurable_const
          · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp hresps
        intro S _
        have hunion : (fun ω ↦ oracleToGapHammingTreeAux alg ω r (rem +
          1) k hk (stFn ω) cache) ⁻¹' S =
            ⋃ (cmd : UnionQueryCmd (2 * n) (ℤ × ℤ)) (ht : Bool → Fin ℓ → ℕ),
              ({ω | alg.step ⟨k, by omega⟩ (ω, (stFn ω).resps) = cmd} ∩
                {ω | (stFn ω).hits = ht}) ∩
              ((fun ω ↦ oracleToGapHammingTreeAux alg ω r (rem + 1) k hk
                ⟨(stFn ω).resps, ht, (stFn ω).accessed⟩ cache) ⁻¹' S) := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ ⟨_, _, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨_, h2⟩, h⟩ ↦ by
            have hst : (⟨(stFn ω).resps, (stFn ω).hits, (stFn ω).accessed⟩ : OracleState ℓ k) =
                stFn ω := rfl
            rwa [← h2, hst] at h⟩
        rw [hunion]
        refine MeasurableSet.iUnion fun cmd ↦ MeasurableSet.iUnion fun ht ↦ ?_
        have hfiber : MeasurableSet
            ({ω | alg.step ⟨k, by omega⟩ (ω, (stFn ω).resps) = cmd} ∩ {ω | (stFn ω).hits = ht}) :=
          (hcmd (MeasurableSet.singleton cmd)).inter (hhits (MeasurableSet.singleton ht))
        let nextOf (ω : Ω) (resp : UnionQueryResp (ℤ × ℤ)) (hits' : Bool → Fin ℓ → ℕ)
            (acc' : (Bool → Fin ℓ → Bool) → Bool → Fin ℓ → Bool)
            (cache' : Bool → Fin ℓ → Option SignElem) : GapHammingTree ℓ :=
          oracleToGapHammingTreeAux alg ω r rem (k + 1) (by omega)
            ⟨Fin.snoc (stFn ω).resps resp, hits', acc' (stFn ω).accessed⟩ cache'
        let rhsFn (ω : Ω) : GapHammingTree ℓ :=
          match cmd with
          | .askVolume _ => nextOf ω (.volResp (((n + 1) * ℓ : ℕ) : ℝ)) ht id cache
          | .askSample idx =>
              let (side, i) := splitSideIdx idx
              let (j, s) := r.bs ⟨k, by omega⟩
              let hit := ht side j
              let c : Fin (n + 1) :=
                if hr : hit < q then r.coins side j ⟨hit, hr⟩ else ⟨0, Nat.succ_pos n⟩
              let hits' := fun sd j' ↦ if sd = side ∧ j' = j then hit + 1 else ht sd j'
              if c.1 = 0 then
                let accFn := fun (a : Bool → Fin ℓ → Bool) sd j' ↦
                  if sd = side ∧ j' = j then true else a sd j'
                match cache side j with
                | some v =>
                    nextOf ω (.sampleResp
                      ((((j.1 + 1) * n + ((r.perms side j i).1 + 1) : ℕ) : ℤ), (v : ℤ)))
                      hits' accFn cache
                | none =>
                    let cNeg := fun sd j' ↦
                      if sd = side ∧ j' = j then some negSign else cache sd j'
                    let cPos := fun sd j' ↦
                      if sd = side ∧ j' = j then some posSign else cache sd j'
                    let tNeg := nextOf ω (.sampleResp
                      ((((j.1 + 1) * n + ((r.perms side j i).1 + 1) : ℕ) : ℤ), (negSign : ℤ)))
                      hits' accFn cNeg
                    let tPos := nextOf ω (.sampleResp
                      ((((j.1 + 1) * n + ((r.perms side j i).1 + 1) : ℕ) : ℤ), (posSign : ℤ)))
                      hits' accFn cPos
                    if side then .queryY j tNeg tPos else .queryX j tNeg tPos
              else
                nextOf ω (.sampleResp ((((j.1 + 1) * n + (s.1 + 1) : ℕ) : ℤ), (0 : ℤ)))
                  hits' id cache
          | .askContains p idx =>
              let (side, i) := splitSideIdx idx
              if p ∈ baseRow n ℓ then nextOf ω (.containsResp true) ht id cache
              else match decodeBlockShift n ℓ p.1 with
              | none => nextOf ω (.containsResp false) ht id cache
              | some (j, s) =>
                  let hit := ht side j
                  let hits' := fun sd j' ↦ if sd = side ∧ j' = j then hit + 1 else ht sd j'
                  if r.perms side j i = s then
                    let accFn := fun (a : Bool → Fin ℓ → Bool) sd j' ↦
                      if sd = side ∧ j' = j then true else a sd j'
                    match cache side j with
                    | some v =>
                        nextOf ω (.containsResp (decide ((v : ℤ) = p.2))) hits' accFn cache
                    | none =>
                        let cNeg := fun sd j' ↦
                          if sd = side ∧ j' = j then some negSign else cache sd j'
                        let cPos := fun sd j' ↦
                          if sd = side ∧ j' = j then some posSign else cache sd j'
                        let tNeg := nextOf ω (.containsResp (decide ((negSign : ℤ) = p.2)))
                          hits' accFn cNeg
                        let tPos := nextOf ω (.containsResp (decide ((posSign : ℤ) = p.2)))
                          hits' accFn cPos
                        if side then .queryY j tNeg tPos else .queryX j tNeg tPos
                  else nextOf ω (.containsResp false) hits' id cache
        have heq_on : ∀ ω ∈ ({ω | alg.step ⟨k, by omega⟩ (ω, (stFn ω).resps) = cmd} ∩
            {ω | (stFn ω).hits = ht}),
            oracleToGapHammingTreeAux alg ω r (rem + 1) k hk
              ⟨(stFn ω).resps, ht, (stFn ω).accessed⟩ cache = rhsFn ω := by
          intro ω ⟨hω_cmd, _⟩
          unfold oracleToGapHammingTreeAux
          dsimp only [rhsFn, nextOf]
          rw [hω_cmd]
          cases cmd with
          | askVolume _ => rfl
          | askSample idx =>
              dsimp only
              by_cases hc0 :
                  (if hr : ht (splitSideIdx idx).1 (r.bs ⟨k, by omega⟩).1 < q then
                    r.coins (splitSideIdx idx).1 (r.bs ⟨k, by omega⟩).1
                      ⟨ht (splitSideIdx idx).1 (r.bs ⟨k, by omega⟩).1, hr⟩
                  else ⟨0, Nat.succ_pos n⟩).1 = 0
              · simp only [hc0, ↓reduceIte]
              · simp only [hc0, ↓reduceIte]; rfl
          | askContains p idx =>
              dsimp only
              by_cases hR : p ∈ baseRow n ℓ
              · simp only [hR, ↓reduceIte]; rfl
              · simp only [hR, ↓reduceIte]
                cases decodeBlockShift n ℓ p.1 with
                | none => rfl
                | some js =>
                    dsimp only
                    by_cases hπ : r.perms (splitSideIdx idx).1 js.1 (splitSideIdx idx).2 = js.2
                    · simp only [hπ, ↓reduceIte]
                    · simp only [hπ, ↓reduceIte]; rfl
        have hstep_meas : ∀ (resp : UnionQueryResp (ℤ × ℤ)) (hits' : Bool → Fin ℓ → ℕ)
            (accFn : (Bool → Fin ℓ → Bool) → Bool → Fin ℓ → Bool)
            (cache' : Bool → Fin ℓ → Option SignElem),
            Measurable fun ω : Ω ↦ nextOf ω resp hits' accFn cache' :=
          fun resp hits' accFn cache' ↦
            ih (k + 1) (by omega)
              (fun ω ↦ ⟨Fin.snoc (stFn ω).resps resp, hits', accFn (stFn ω).accessed⟩)
              (hsnoc resp) measurable_const
              ((Measurable.of_discrete (f := accFn)).comp hacc) cache'
        have hrhs_meas : Measurable rhsFn := by
          dsimp only [rhsFn]
          cases cmd with
          | askVolume _ => exact hstep_meas _ _ _ _
          | askSample idx =>
              dsimp only
              by_cases hc0 :
                  (if hr : ht (splitSideIdx idx).1 (r.bs ⟨k, by omega⟩).1 < q then
                    r.coins (splitSideIdx idx).1 (r.bs ⟨k, by omega⟩).1
                      ⟨ht (splitSideIdx idx).1 (r.bs ⟨k, by omega⟩).1, hr⟩
                  else ⟨0, Nat.succ_pos n⟩).1 = 0
              · simp only [hc0, ↓reduceIte]
                let accFnS : (Bool → Fin ℓ → Bool) → Bool → Fin ℓ → Bool := fun a sd j' ↦
                  if sd = (splitSideIdx idx).1 ∧ j' = (r.bs ⟨k, by omega⟩).1 then true else a sd j'
                cases cache (splitSideIdx idx).1 (r.bs ⟨k, by omega⟩).1 with
                | some _ => dsimp only; exact hstep_meas _ _ accFnS _
                | none =>
                    dsimp only
                    cases (splitSideIdx idx).1 with
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        let accFnF : (Bool → Fin ℓ → Bool) → Bool → Fin ℓ → Bool := fun a sd j' ↦
                          if sd = false ∧ j' = (r.bs ⟨k, by omega⟩).1 then true else a sd j'
                        exact (Measurable.of_discrete
                          (f := fun p : GapHammingTree ℓ × GapHammingTree ℓ ↦
                            GapHammingTree.queryX (r.bs ⟨k, by omega⟩).1 p.1 p.2)).comp
                          ((hstep_meas _ _ accFnF _).prodMk (hstep_meas _ _ accFnF _))
                    | true =>
                        simp only [↓reduceIte]
                        let accFnT : (Bool → Fin ℓ → Bool) → Bool → Fin ℓ → Bool := fun a sd j' ↦
                          if sd = true ∧ j' = (r.bs ⟨k, by omega⟩).1 then true else a sd j'
                        exact (Measurable.of_discrete
                          (f := fun p : GapHammingTree ℓ × GapHammingTree ℓ ↦
                            GapHammingTree.queryY (r.bs ⟨k, by omega⟩).1 p.1 p.2)).comp
                          ((hstep_meas _ _ accFnT _).prodMk (hstep_meas _ _ accFnT _))
              · simp only [hc0, ↓reduceIte]; exact hstep_meas _ _ _ _
          | askContains p idx =>
              dsimp only
              by_cases hR : p ∈ baseRow n ℓ
              · simp only [hR, ↓reduceIte]; exact hstep_meas _ _ _ _
              · simp only [hR, ↓reduceIte]
                cases decodeBlockShift n ℓ p.1 with
                | none => exact hstep_meas _ _ _ _
                | some js =>
                    dsimp only
                    by_cases hπ : r.perms (splitSideIdx idx).1 js.1 (splitSideIdx idx).2 = js.2
                    · simp only [hπ, ↓reduceIte]
                      let accFnC : (Bool → Fin ℓ → Bool) → Bool → Fin ℓ → Bool := fun a sd j' ↦
                        if sd = (splitSideIdx idx).1 ∧ j' = js.1 then true else a sd j'
                      cases cache (splitSideIdx idx).1 js.1 with
                      | some _ => dsimp only; exact hstep_meas _ _ accFnC _
                      | none =>
                          dsimp only
                          cases (splitSideIdx idx).1 with
                          | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte]
                              let accFnF : (Bool → Fin ℓ → Bool) → Bool → Fin ℓ → Bool :=
                                fun a sd j' ↦ if sd = false ∧ j' = js.1 then true else a sd j'
                              exact (Measurable.of_discrete
                                (f := fun p : GapHammingTree ℓ × GapHammingTree ℓ ↦
                                  GapHammingTree.queryX js.1 p.1 p.2)).comp
                                ((hstep_meas _ _ accFnF _).prodMk (hstep_meas _ _ accFnF _))
                          | true =>
                              simp only [↓reduceIte]
                              let accFnT : (Bool → Fin ℓ → Bool) → Bool → Fin ℓ → Bool :=
                                fun a sd j' ↦ if sd = true ∧ j' = js.1 then true else a sd j'
                              exact (Measurable.of_discrete
                                (f := fun p : GapHammingTree ℓ × GapHammingTree ℓ ↦
                                  GapHammingTree.queryY js.1 p.1 p.2)).comp
                                ((hstep_meas _ _ accFnT _).prodMk (hstep_meas _ _ accFnT _))
                    · simp only [hπ, ↓reduceIte]; exact hstep_meas _ _ _ _
        have hinter_eq :
            ({ω | alg.step ⟨k, by omega⟩ (ω, (stFn ω).resps) = cmd} ∩ {ω | (stFn ω).hits = ht}) ∩
              ((fun ω ↦ oracleToGapHammingTreeAux alg ω r (rem + 1) k hk
                ⟨(stFn ω).resps, ht, (stFn ω).accessed⟩ cache) ⁻¹' S) =
            ({ω | alg.step ⟨k, by omega⟩ (ω, (stFn ω).resps) = cmd} ∩ {ω | (stFn ω).hits = ht}) ∩
              (rhsFn ⁻¹' S) := by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by rwa [← heq_on ω h1]⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, by rwa [heq_on ω h1]⟩⟩
        rw [hinter_eq]
        exact hfiber.inter (hrhs_meas trivial)
  exact haux q 0 (zero_add q) (fun _ ↦ ⟨Fin.elim0, fun _ _ ↦ 0, fun _ _ ↦ false⟩)
    measurable_const measurable_const measurable_const (fun _ _ ↦ none)

end Papers.arxiv_2410_00996
