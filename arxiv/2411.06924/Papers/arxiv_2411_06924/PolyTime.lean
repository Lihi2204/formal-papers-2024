module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Mehlhorn, "Maximizing Nash Social
   Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case", arXiv:2411.06924,
   https://arxiv.org/abs/2411.06924. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06924.Phase2bParity
public import Papers.arxiv_2411_06924.LargeBundles
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.GetD

/-!
# End-to-End Polynomial-Time NSW Algorithm (`main.tex:996–997`) and Joint Non-Vacuity Witnesses

This module combines Phase 1 (`computeLexMinHeavy`), Phase 2a (`computeGreedyLight`), and Phase 2b
(`phase2bLightStep` and `phase2bParityStep`) into the complete polynomial-time Nash Social Welfare
algorithm for half-integer 2-value instances from Kurt Mehlhorn, *"Maximizing Nash Social Welfare
in 2-Value Instances: A Simpler Proof for the Half-Integer Case"* (`arXiv:2411.06924`).

It also provides concrete, non-degenerate joint-hypothesis non-vacuity witnesses (`n = 4`, `q = 1`,
both `largeAgents` and `smallAgents` nonempty) for the main structural and algorithmic theorems.

## Main definitions

* `Papers.arxiv_2411_06924.phase2bStep`: single iteration of the Phase 2b small-bundle optimizer.
* `Papers.arxiv_2411_06924.computeOptimalSmallBundles`: polynomial-time optimizer for `N_s`.
* `Papers.arxiv_2411_06924.computeNSWAllocation`: full polynomial-time NSW algorithm.

## Main results

* `Papers.arxiv_2411_06924.computeOptimalSmallBundles_spec` and
  `computableInPolyTime_computeOptimalSmallBundles`: correctness and polynomial-time complexity
  for optimizing `N_s`.
* `Papers.arxiv_2411_06924.computeNSWAllocation_isNSWOptimal`: global NSW optimality of
  `computeNSWAllocation`.
* `Papers.arxiv_2411_06924.lemma_running_time`: **Lemma `running time`** (`main.tex:996–997`).
* Non-degenerate joint-hypothesis witnesses `witness_phase2b_parity_improvement` and
  `witness_phase2b_heavy_only_improvement`.
-/

namespace Papers.arxiv_2411_06924

public section

open Turing.MultiTapeTM Cslib.GameTheory.FairDivision.Indivisible

/-! ### 1. Combined Phase 2b iteration (`phase2bStep`) -/

/-- One iteration of the Phase 2b small-bundle optimizer (`main.tex:998–1012`):
- If either `A_0 ∩ N_s` or `A_1 ∩ N_s` is empty, `A` is already optimal (Lemma `easy case`).
- If `A_1 ∩ N_s` has a bundle containing a light good (`k1`), invoke `phase2bParityStep`.
- Otherwise all bundles in `A_1 ∩ N_s` are heavy-only; invoke `phase2bLightStep`. -/
def phase2bStep (raw : RawHalfIntInstance) (smallMask : List Bool) (twoX : ℕ)
    (assign : List ℕ) : List ℕ :=
  let n := raw.numAgents
  let k0Opt := (List.range n).find? fun v =>
    smallMask.getD v false && (raw.doubledValAt assign v == twoX)
  let a1Opt := (List.range n).find? fun v =>
    smallMask.getD v false && (raw.doubledValAt assign v == twoX + 2)
  let k1Opt := (List.range n).find? fun v =>
    smallMask.getD v false && (raw.doubledValAt assign v == twoX + 2) &&
      decide (0 < raw.ldegAt assign v)
  match k0Opt, a1Opt with
  | some k0, some _ =>
    match k1Opt with
    | some k1 => phase2bParityStep raw assign smallMask twoX k0 k1
    | none => phase2bLightStep raw assign smallMask twoX
  | _, _ => assign

/-- Size invariant for `phase2bStep`. -/
theorem phase2bStep_entries_le (raw : RawHalfIntInstance) (smallMask : List Bool)
    (twoX B : ℕ) (assign : List ℕ)
    (hnB : raw.numAgents ≤ B) (hlen : assign.length = raw.heavyTable.length)
    (hmem : ∀ x ∈ assign, x ≤ B) :
    (phase2bStep raw smallMask twoX assign).length = raw.heavyTable.length ∧
    ∀ x ∈ phase2bStep raw smallMask twoX assign, x ≤ B := by
  dsimp only [phase2bStep]
  cases List.find? (fun v => smallMask.getD v false && (raw.doubledValAt assign v == twoX))
      (List.range raw.numAgents) with
  | none => exact ⟨hlen, hmem⟩
  | some k0 =>
    cases List.find? (fun v => smallMask.getD v false && (raw.doubledValAt assign v == twoX + 2))
        (List.range raw.numAgents) with
    | none => exact ⟨hlen, hmem⟩
    | some _ =>
      cases List.find? (fun v =>
          smallMask.getD v false && (raw.doubledValAt assign v == twoX + 2) &&
            decide (0 < raw.ldegAt assign v)) (List.range raw.numAgents) with
      | none => exact phase2bLightStep_entries_le raw assign smallMask twoX B hnB hlen hmem
      | some k1 =>
        exact phase2bParityStep_entries_le raw assign smallMask twoX k0 k1 B hnB hlen hmem

/-- Potential function for Phase 2b termination: `halfCount A` plus `1` when `A_1 ∩ N_s` contains
at least one bundle with a light good. Every non-optimal call to `phase2bStep` strictly increases
this potential while remaining bounded by `n + 1`. -/
def phase2bPotential {n m : ℕ} (I : HalfIntInstance n m)
    (B : BundleAllocation n m) (hn : 0 < n) (A : BundleAllocation n m) : ℕ :=
  I.halfCount B hn A +
    if ∃ k₁ ∈ I.smallAgents B hn,
        I.doubledVal A k₁ = I.minDoubledVal B hn + 2 ∧ 0 < I.ldeg A k₁ then 1 else 0

private theorem phase2bPotential_le {n m : ℕ} (I : HalfIntInstance n m)
    (B : BundleAllocation n m) (hn : 0 < n) (A : BundleAllocation n m) :
    phase2bPotential I B hn A ≤ n + 1 := by
  classical
  simp only [phase2bPotential, HalfIntInstance.halfCount_eq_card]
  have hcard : (I.smallAgents B hn |>.filter fun v =>
      I.doubledVal A v = I.minDoubledVal B hn + 1).card ≤ n := by
    calc (I.smallAgents B hn |>.filter _).card
        ≤ (I.smallAgents B hn).card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  split_ifs <;> omega

/-- If `A` is already NSW-optimal and `A'` is a small-bundle candidate with
`halfCount A ≤ halfCount A'`, then `A'` is also NSW-optimal. -/
private theorem isNSWOptimal_of_candidate_halfCount_ge {n m : ℕ} {I : HalfIntInstance n m}
    {H : HeavyAlloc I} {B A A' : BundleAllocation n m} {hn : 0 < n}
    (hH : H.IsLexMin) (hB : I.IsGreedyLightExt H B hn)
    (hA : I.IsSmallBundleCandidate B hn A) (hA' : I.IsSmallBundleCandidate B hn A')
    (htwoX : 0 < I.minDoubledVal B hn) (hopt : I.IsNSWOptimal A)
    (hge : I.halfCount B hn A ≤ I.halfCount B hn A') :
    I.IsNSWOptimal A' := by
  by_contra hnot
  obtain ⟨O, hO, hlt⟩ :=
    (not_isNSWOptimal_iff_exists_candidate_halfCount_lt hH hB hA' htwoX).1 hnot
  exact ((not_isNSWOptimal_iff_exists_candidate_halfCount_lt hH hB hA htwoX).2
    ⟨O, hO, lt_of_le_of_lt hge hlt⟩) hopt

/-- **Progress specification of `phase2bStep`**: preserves validity and small-bundle candidacy,
preserves optimality once reached, and strictly increases `phase2bPotential` whenever the output
is not yet NSW-optimal. -/
theorem phase2bStep_spec {raw : RawHalfIntInstance} (hq : 1 ≤ raw.q) (hn : 0 < raw.numAgents)
    {H : HeavyAlloc (raw.toHalfIntInstance hq)}
    {B : BundleAllocation raw.numAgents raw.heavyTable.length}
    (hH : H.IsLexMin) (hB : (raw.toHalfIntInstance hq).IsGreedyLightExt H B hn)
    {assign : List ℕ} (hv : raw.IsValidAssign assign)
    (hA : (raw.toHalfIntInstance hq).IsSmallBundleCandidate B hn (raw.toBundleAllocation hn assign))
    (htwoX : 0 < (raw.toHalfIntInstance hq).minDoubledVal B hn)
    {smallMask : List Bool}
    (hmask : ∀ v : Fin raw.numAgents,
      v ∈ (raw.toHalfIntInstance hq).smallAgents B hn ↔ smallMask.getD v.1 false = true) :
    let I := raw.toHalfIntInstance hq
    let A := raw.toBundleAllocation hn assign
    let twoX := I.minDoubledVal B hn
    let assign' := phase2bStep raw smallMask twoX assign
    let A' := raw.toBundleAllocation hn assign'
    raw.IsValidAssign assign' ∧
    I.IsSmallBundleCandidate B hn A' ∧
    (I.IsNSWOptimal A → I.IsNSWOptimal A') ∧
    (I.IsNSWOptimal A' ∨ phase2bPotential I B hn A + 1 ≤ phase2bPotential I B hn A') := by
  classical
  let I := raw.toHalfIntInstance hq
  let A := raw.toBundleAllocation hn assign
  let twoX := I.minDoubledVal B hn
  let S := I.smallAgents B hn
  let n := raw.numAgents
  have hdv_eq (v : Fin n) : I.doubledVal A v = raw.doubledValAt assign v.1 :=
    raw.toBundleAllocation_doubledVal hq (hn := hn) hv v
  have hld_eq (v : Fin n) : I.ldeg A v = raw.ldegAt assign v.1 :=
    raw.toBundleAllocation_ldeg hq (hn := hn) hv v
  dsimp only [phase2bStep]
  cases hk0 : (List.range n).find? fun v =>
      smallMask.getD v false && (raw.doubledValAt assign v == twoX) with
  | none =>
    have hopt : I.IsNSWOptimal A := by
      refine lemma_easy_case_candidate hH hB hA (Or.inl fun v hvS hdv => ?_)
      have hno := List.find?_eq_none.1 hk0 v.1 (List.mem_range.2 v.2)
      simp only [Bool.and_eq_true, beq_iff_eq] at hno
      exact hno ⟨(hmask v).1 hvS, (hdv_eq v).symm.trans hdv⟩
    exact ⟨hv, hA, fun _ => hopt, Or.inl hopt⟩
  | some k0 =>
    have hk0_lt : k0 < n := List.mem_range.1 (List.mem_of_find?_eq_some hk0)
    have hk0_p : (smallMask.getD k0 false && (raw.doubledValAt assign k0 == twoX)) = true := by
      simpa using List.find?_some hk0
    simp only [Bool.and_eq_true, beq_iff_eq] at hk0_p
    cases ha1 : (List.range n).find? fun v =>
        smallMask.getD v false && (raw.doubledValAt assign v == twoX + 2) with
    | none =>
      have hopt : I.IsNSWOptimal A := by
        refine lemma_easy_case_candidate hH hB hA (Or.inr fun v hvS hdv => ?_)
        have hno := List.find?_eq_none.1 ha1 v.1 (List.mem_range.2 v.2)
        simp only [Bool.and_eq_true, beq_iff_eq] at hno
        exact hno ⟨(hmask v).1 hvS, (hdv_eq v).symm.trans hdv⟩
      exact ⟨hv, hA, fun _ => hopt, Or.inl hopt⟩
    | some _ =>
      cases hk1 : (List.range n).find? fun v =>
          smallMask.getD v false && (raw.doubledValAt assign v == twoX + 2) &&
            decide (0 < raw.ldegAt assign v) with
      | some k1 =>
        dsimp only
        have hk1_lt : k1 < n := List.mem_range.1 (List.mem_of_find?_eq_some hk1)
        have hk1_p : (smallMask.getD k1 false && (raw.doubledValAt assign k1 == twoX + 2) &&
            decide (0 < raw.ldegAt assign k1)) = true := by simpa using List.find?_some hk1
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk1_p
        obtain ⟨hv', hA', hres⟩ :=
          phase2bParityStep_spec hq hn hH hB hv hA htwoX hmask hk0_lt hk1_lt
            hk0_p.1 hk1_p.1.1 hk0_p.2 hk1_p.1.2 hk1_p.2
        refine ⟨hv', hA', ?_, ?_⟩
        · intro hopt
          rcases hres with ⟨_, heq⟩ | hinc
          · rwa [heq]
          · exact isNSWOptimal_of_candidate_halfCount_ge hH hB hA hA' htwoX hopt (by omega)
        · rcases hres with ⟨hopt, heq⟩ | hinc
          · left; rwa [heq]
          · right
            dsimp only [phase2bPotential]
            split_ifs <;> omega
      | none =>
        dsimp only
        have hho : ∀ v ∈ S, I.doubledVal A v = twoX + 2 → I.ldeg A v = 0 := by
          intro v hvS hdv
          have hno := List.find?_eq_none.1 hk1 v.1 (List.mem_range.2 v.2)
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hno
          have hle : ¬ 0 < raw.ldegAt assign v.1 := fun hpos =>
            hno ⟨⟨(hmask v).1 hvS, (hdv_eq v).symm.trans hdv⟩, hpos⟩
          rw [hld_eq v]; omega
        obtain ⟨hv', hA', hres⟩ :=
          phase2bLightStep_spec hq hn hH hB hv hA htwoX hmask hho
        refine ⟨hv', hA', ?_, ?_⟩
        · intro hopt
          rcases hres with ⟨_, heq⟩ | hinc | ⟨heqH, _⟩
          · rwa [heq]
          · exact isNSWOptimal_of_candidate_halfCount_ge hH hB hA hA' htwoX hopt (by omega)
          · exact isNSWOptimal_of_candidate_halfCount_ge hH hB hA hA' htwoX hopt (by omega)
        · rcases hres with ⟨hopt, heq⟩ | hinc | ⟨heqH, hex⟩
          · left; rwa [heq]
          · right
            dsimp only [phase2bPotential]
            split_ifs <;> omega
          · right
            have hno_ex : ¬ ∃ k₁ ∈ (raw.toHalfIntInstance hq).smallAgents B hn,
                (raw.toHalfIntInstance hq).doubledVal (raw.toBundleAllocation hn assign) k₁ =
                  (raw.toHalfIntInstance hq).minDoubledVal B hn + 2 ∧
                0 < (raw.toHalfIntInstance hq).ldeg (raw.toBundleAllocation hn assign) k₁ := by
              rintro ⟨k₁, hk₁S, hdv, hpos⟩
              have h0 : (raw.toHalfIntInstance hq).ldeg (raw.toBundleAllocation hn assign) k₁ = 0 :=
                hho k₁ hk₁S hdv
              omega
            dsimp only [phase2bPotential]
            simp only [hno_ex, hex, ↓reduceIte]
            omega

/-- **Native multitape Turing machine polynomial-time certificate** for `phase2bStep`. -/
theorem computableInPolyTime_phase2bStep :
    ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List Bool) × ℕ) × List ℕ =>
        phase2bStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encRawHalfIntInstance (encList encBool)) encNat)
        (encList encUnary))
      (encList encUnary) := by
  unfold phase2bStep
  let encA := encPair encRawHalfIntInstance (encList encBool)
  let encQ := encPair encA encNat
  let encP := encPair encQ (encList encUnary)
  have hQ := ComputableInPolyTime.fst encQ (encList encUnary)
  have hass := ComputableInPolyTime.snd encQ (encList encUnary)
  have hA := (ComputableInPolyTime.fst encA encNat).comp hQ
  have htwoX := (ComputableInPolyTime.snd encA encNat).comp hQ
  have hraw := (ComputableInPolyTime.fst encRawHalfIntInstance (encList encBool)).comp hA
  have hmask := (ComputableInPolyTime.snd encRawHalfIntInstance (encList encBool)).comp hA
  have hn := computableInPolyTime_rawNumAgents.comp hraw
  have htwoX2 := ComputableInPolyTime.binary_add' htwoX (ComputableInPolyTime.const 2)
  have hand := ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
    (encOut := encBool) fun b : Bool × Bool => b.1 && b.2
  have hk0Opt : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List Bool) × ℕ) × List ℕ =>
        (List.range p.1.1.1.numAgents).find? fun v =>
          p.1.1.2.getD v false && (p.1.1.1.doubledValAt p.2 v == p.1.2))
      encP (encOption encUnary) := by
    apply ComputableInPolyTime.findWithInput (ComputableInPolyTime.range.comp hn)
    have hp := ComputableInPolyTime.fst encP encUnary
    have hv := ComputableInPolyTime.snd encP encUnary
    have hb1 := (ComputableInPolyTime.listGetD (encA := encBool) false).comp
      ((hmask.comp hp).prod hv)
    have hdv := computableInPolyTime_rawDoubledValAt.comp
      (((hraw.comp hp).prod (hass.comp hp)).prod hv)
    exact hand.comp (hb1.prod (hdv.beq (htwoX.comp hp)))
  have ha1Opt : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List Bool) × ℕ) × List ℕ =>
        (List.range p.1.1.1.numAgents).find? fun v =>
          p.1.1.2.getD v false && (p.1.1.1.doubledValAt p.2 v == p.1.2 + 2))
      encP (encOption encUnary) := by
    apply ComputableInPolyTime.findWithInput (ComputableInPolyTime.range.comp hn)
    have hp := ComputableInPolyTime.fst encP encUnary
    have hv := ComputableInPolyTime.snd encP encUnary
    have hb1 := (ComputableInPolyTime.listGetD (encA := encBool) false).comp
      ((hmask.comp hp).prod hv)
    have hdv := computableInPolyTime_rawDoubledValAt.comp
      (((hraw.comp hp).prod (hass.comp hp)).prod hv)
    exact hand.comp (hb1.prod (hdv.beq (htwoX2.comp hp)))
  have hk1Opt : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List Bool) × ℕ) × List ℕ =>
        (List.range p.1.1.1.numAgents).find? fun v =>
          p.1.1.2.getD v false && (p.1.1.1.doubledValAt p.2 v == p.1.2 + 2) &&
            decide (0 < p.1.1.1.ldegAt p.2 v))
      encP (encOption encUnary) := by
    apply ComputableInPolyTime.findWithInput (ComputableInPolyTime.range.comp hn)
    have hp := ComputableInPolyTime.fst encP encUnary
    have hv := ComputableInPolyTime.snd encP encUnary
    have hb1 := (ComputableInPolyTime.listGetD (encA := encBool) false).comp
      ((hmask.comp hp).prod hv)
    have hdv := computableInPolyTime_rawDoubledValAt.comp
      (((hraw.comp hp).prod (hass.comp hp)).prod hv)
    have hld := computableInPolyTime_rawLdegAt.comp
      (((hraw.comp hp).prod (hass.comp hp)).prod hv)
    have hpos := ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hld
    exact hand.comp ((hand.comp (hb1.prod (hdv.beq (htwoX2.comp hp)))).prod hpos)
  have hlight : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List Bool) × ℕ) × List ℕ =>
        phase2bLightStep p.1.1.1 p.2 p.1.1.2 p.1.2)
      encP (encList encUnary) :=
    computableInPolyTime_phase2bLightStep.comp (((hraw.prod hass).prod hmask).prod htwoX)
  have hparity : ComputableInPolyTime
      (fun q : ((((RawHalfIntInstance × List Bool) × ℕ) × List ℕ) × ℕ) × ℕ =>
        phase2bParityStep q.1.1.1.1.1 q.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.2 q.2)
      (encPair (encPair encP encUnary) encUnary) (encList encUnary) := by
    have hq1 := ComputableInPolyTime.fst (encPair encP encUnary) encUnary
    have hk1 := ComputableInPolyTime.snd (encPair encP encUnary) encUnary
    have hp := (ComputableInPolyTime.fst encP encUnary).comp hq1
    have hk0 := (ComputableInPolyTime.snd encP encUnary).comp hq1
    exact computableInPolyTime_phase2bParityStep.comp
      ((((((hraw.comp hp).prod (hass.comp hp)).prod (hmask.comp hp)).prod
        (htwoX.comp hp)).prod hk0).prod hk1)
  have hinner : ComputableInPolyTime
      (fun q : (((RawHalfIntInstance × List Bool) × ℕ) × List ℕ) × ℕ =>
        match (List.range q.1.1.1.1.numAgents).find? fun v =>
            q.1.1.1.2.getD v false && (q.1.1.1.1.doubledValAt q.1.2 v == q.1.1.2 + 2) &&
              decide (0 < q.1.1.1.1.ldegAt q.1.2 v) with
        | some k1 => phase2bParityStep q.1.1.1.1 q.1.2 q.1.1.1.2 q.1.1.2 q.2 k1
        | none => phase2bLightStep q.1.1.1.1 q.1.2 q.1.1.1.2 q.1.1.2)
      (encPair encP encUnary) (encList encUnary) := by
    have hp := ComputableInPolyTime.fst encP encUnary
    have helim := ComputableInPolyTime.optionElimWithInput
      (body := fun (q : (((RawHalfIntInstance × List Bool) × ℕ) × List ℕ) × ℕ) (k1 : ℕ) =>
        phase2bParityStep q.1.1.1.1 q.1.2 q.1.1.1.2 q.1.1.2 q.2 k1)
      (hk1Opt.comp hp) (hlight.comp hp) hparity
    convert helim using 1
    funext q; dsimp only [Function.comp_def]; cases List.find? _ _ <;> rfl
  have hstep1 : ComputableInPolyTime
      (fun q : (((RawHalfIntInstance × List Bool) × ℕ) × List ℕ) × ℕ =>
        match (List.range q.1.1.1.1.numAgents).find? fun v =>
            q.1.1.1.2.getD v false && (q.1.1.1.1.doubledValAt q.1.2 v == q.1.1.2 + 2) with
        | some _ =>
          match (List.range q.1.1.1.1.numAgents).find? fun v =>
              q.1.1.1.2.getD v false && (q.1.1.1.1.doubledValAt q.1.2 v == q.1.1.2 + 2) &&
                decide (0 < q.1.1.1.1.ldegAt q.1.2 v) with
          | some k1 => phase2bParityStep q.1.1.1.1 q.1.2 q.1.1.1.2 q.1.1.2 q.2 k1
          | none => phase2bLightStep q.1.1.1.1 q.1.2 q.1.1.1.2 q.1.1.2
        | none => q.1.2)
      (encPair encP encUnary) (encList encUnary) := by
    have hp := ComputableInPolyTime.fst encP encUnary
    have hfst := ComputableInPolyTime.fst (encPair encP encUnary) encUnary
    have helim := ComputableInPolyTime.optionElimWithInput
      (body := fun (q : (((RawHalfIntInstance × List Bool) × ℕ) × List ℕ) × ℕ) (_ : ℕ) =>
        match (List.range q.1.1.1.1.numAgents).find? fun v =>
            q.1.1.1.2.getD v false && (q.1.1.1.1.doubledValAt q.1.2 v == q.1.1.2 + 2) &&
              decide (0 < q.1.1.1.1.ldegAt q.1.2 v) with
        | some k1 => phase2bParityStep q.1.1.1.1 q.1.2 q.1.1.1.2 q.1.1.2 q.2 k1
        | none => phase2bLightStep q.1.1.1.1 q.1.2 q.1.1.1.2 q.1.1.2)
      (ha1Opt.comp hp) (hass.comp hp) (hinner.comp hfst)
    convert helim using 1
    funext q; dsimp only [Function.comp_def]; cases List.find? _ _ <;> rfl
  have hfull := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : ((RawHalfIntInstance × List Bool) × ℕ) × List ℕ) (k0 : ℕ) =>
      match (List.range p.1.1.1.numAgents).find? fun v =>
          p.1.1.2.getD v false && (p.1.1.1.doubledValAt p.2 v == p.1.2 + 2) with
      | some _ =>
        match (List.range p.1.1.1.numAgents).find? fun v =>
            p.1.1.2.getD v false && (p.1.1.1.doubledValAt p.2 v == p.1.2 + 2) &&
              decide (0 < p.1.1.1.ldegAt p.2 v) with
        | some k1 => phase2bParityStep p.1.1.1 p.2 p.1.1.2 p.1.2 k0 k1
        | none => phase2bLightStep p.1.1.1 p.2 p.1.1.2 p.1.2
      | none => p.2)
    hk0Opt hass hstep1
  convert hfull using 1
  funext p
  dsimp only [Function.comp_def]
  cases (List.range p.1.1.1.numAgents).find? fun v =>
      p.1.1.2.getD v false && (p.1.1.1.doubledValAt p.2 v == p.1.2) with
  | none => rfl
  | some k0 =>
    cases (List.range p.1.1.1.numAgents).find? fun v =>
        p.1.1.2.getD v false && (p.1.1.1.doubledValAt p.2 v == p.1.2 + 2) with
    | none => rfl
    | some _ => rfl

/-! ### 2. End-to-end Phase 2b (`computeOptimalSmallBundles`) and full algorithm -/

/-- **Executable Phase 2b small-bundle optimizer (`main.tex:996`)**: given a raw half-integer
instance `raw` and the Phase 2a allocation `assignB`, optimizes the bundles of `N_s` in polynomial
time (`n + 2` iterations of `phase2bStep`) while leaving all large bundles unchanged. -/
def computeOptimalSmallBundles (raw : RawHalfIntInstance) (assignB : List ℕ) : List ℕ :=
  let twoX := raw.doubledValAt assignB (minValAgentRaw raw assignB)
  if twoX == 0 then assignB
  else
    let smallMask := (List.range raw.numAgents).map fun v =>
      decide (raw.doubledValAt assignB v ≤ twoX + 2)
    let initA := (List.range raw.heavyTable.length).map fun g => assignB.getD g 0
    (phase2bStep raw smallMask twoX)^[raw.numAgents + 2] initA

/-- **Full polynomial-time NSW algorithm (`main.tex:996–997`)**: computes a lexicographically
minimal heavy allocation (Phase 1), extends it greedily with all light goods (Phase 2a), and
optimizes the small-bundle agents `N_s` (Phase 2b). -/
def computeNSWAllocation (raw : RawHalfIntInstance) : List ℕ :=
  computeOptimalSmallBundles raw (computeGreedyLight raw (computeLexMinHeavy raw))

/-- Helper: `doubledValAt assignB (minValAgentRaw raw assignB) = I.minDoubledVal B hn`. -/
private theorem doubledValAt_minValAgentRaw {raw : RawHalfIntInstance} (hq : 1 ≤ raw.q)
    (hn : 0 < raw.numAgents) {assignB : List ℕ} (hvB : raw.IsValidAssign assignB) :
    raw.doubledValAt assignB (minValAgentRaw raw assignB) =
      (raw.toHalfIntInstance hq).minDoubledVal (raw.toBundleAllocation hn assignB) hn := by
  let I := raw.toHalfIntInstance hq
  let B := raw.toBundleAllocation hn assignB
  obtain ⟨hmin_lt, hmin_le⟩ := minValAgentRaw_spec raw assignB hn
  obtain ⟨u, hu⟩ := I.exists_eq_minDoubledVal B hn
  have h1 : I.minDoubledVal B hn ≤ raw.doubledValAt assignB (minValAgentRaw raw assignB) := by
    rw [← raw.toBundleAllocation_doubledVal hq (hn := hn) hvB ⟨minValAgentRaw raw assignB, hmin_lt⟩]
    exact I.minDoubledVal_le B hn _
  have h2 : raw.doubledValAt assignB (minValAgentRaw raw assignB) ≤ I.minDoubledVal B hn := by
    rw [← hu, raw.toBundleAllocation_doubledVal hq (hn := hn) hvB u]
    exact hmin_le u.1 u.2
  exact le_antisymm h2 h1

/-- **Correctness of Phase 2b (`computeOptimalSmallBundles`)**: given a Phase 2a greedy light
extension `assignB` of a lexicographically minimal heavy allocation `H`,
`computeOptimalSmallBundles` produces a valid, globally NSW-optimal allocation agreeing with `B`
on all large bundles. -/
theorem computeOptimalSmallBundles_spec {raw : RawHalfIntInstance} (hq : 1 ≤ raw.q)
    (hn : 0 < raw.numAgents) {H : HeavyAlloc (raw.toHalfIntInstance hq)}
    {assignB : List ℕ} (hvB : raw.IsValidAssign assignB)
    (hH : H.IsLexMin)
    (hB : (raw.toHalfIntInstance hq).IsGreedyLightExt H (raw.toBundleAllocation hn assignB) hn) :
    raw.IsValidAssign (computeOptimalSmallBundles raw assignB) ∧
    (raw.toHalfIntInstance hq).IsNSWOptimal
      (raw.toBundleAllocation hn (computeOptimalSmallBundles raw assignB)) := by
  let I := raw.toHalfIntInstance hq
  let B := raw.toBundleAllocation hn assignB
  have htwoX_eq : raw.doubledValAt assignB (minValAgentRaw raw assignB) =
      I.minDoubledVal B hn := doubledValAt_minValAgentRaw hq hn hvB
  dsimp only [computeOptimalSmallBundles]
  rw [htwoX_eq]
  by_cases hzero : I.minDoubledVal B hn = 0
  · simp only [hzero, beq_self_eq_true, ↓reduceIte]
    exact ⟨hvB, isNSWOptimal_of_minDoubledVal_eq_zero hH hB
      (raw.toBundleAllocation_isHeavyRespecting hq hvB) hzero⟩
  · have hbeq : (I.minDoubledVal B hn == 0) = false := beq_false_of_ne hzero
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have htwoX_pos : 0 < I.minDoubledVal B hn := Nat.pos_of_ne_zero hzero
    have hinit : ((List.range raw.heavyTable.length).map fun g => assignB.getD g 0) = assignB := by
      refine List.ext_getElem (by simp [hvB.1]) fun g hg _ => ?_
      rw [List.getElem_map, List.getElem_range]
      have hg' : g < assignB.length := hvB.1.symm ▸ (by simpa using hg)
      exact List.getD_eq_getElem assignB 0 hg'
    rw [hinit]
    set smallMask := (List.range raw.numAgents).map fun v =>
      decide (raw.doubledValAt assignB v ≤ I.minDoubledVal B hn + 2)
    have hmask : ∀ v : Fin raw.numAgents,
        v ∈ I.smallAgents B hn ↔ smallMask.getD v.1 false = true := by
      intro v
      dsimp only [smallMask]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact v.2),
        List.getElem_map, List.getElem_range, decide_eq_true_eq,
        ← raw.toBundleAllocation_doubledVal hq (hn := hn) hvB v, I.mem_smallAgents]
    have hB_cand : I.IsSmallBundleCandidate B hn B :=
      ⟨raw.toBundleAllocation_isHeavyRespecting hq hvB, fun _ _ => rfl,
        fun v hvS => ⟨I.minDoubledVal_le B hn v, I.mem_smallAgents.1 hvS⟩⟩
    have hiter : ∀ k,
        let cur := (phase2bStep raw smallMask (I.minDoubledVal B hn))^[k] assignB
        let A := raw.toBundleAllocation hn cur
        raw.IsValidAssign cur ∧ I.IsSmallBundleCandidate B hn A ∧
          (I.IsNSWOptimal A ∨ k ≤ phase2bPotential I B hn A) := by
      intro k
      induction k with
      | zero => exact ⟨hvB, hB_cand, Or.inr (Nat.zero_le _)⟩
      | succ k ih =>
        obtain ⟨hvk, hAk, hprog⟩ := ih
        rw [Function.iterate_succ_apply']
        obtain ⟨hvk', hAk', hpres, hstep⟩ :=
          phase2bStep_spec hq hn hH hB hvk hAk htwoX_pos hmask
        refine ⟨hvk', hAk', ?_⟩
        rcases hprog with hopt | hpot
        · exact Or.inl (hpres hopt)
        · rcases hstep with hopt' | hinc
          · exact Or.inl hopt'
          · change phase2bPotential I B hn
                (raw.toBundleAllocation hn
                  ((phase2bStep raw smallMask (I.minDoubledVal B hn))^[k] assignB)) + 1 ≤
              phase2bPotential I B hn
                (raw.toBundleAllocation hn
                  (phase2bStep raw smallMask (I.minDoubledVal B hn)
                    ((phase2bStep raw smallMask (I.minDoubledVal B hn))^[k] assignB))) at hinc
            exact Or.inr (by omega)
    obtain ⟨hvF, _, hfin⟩ := hiter (raw.numAgents + 2)
    refine ⟨hvF, ?_⟩
    rcases hfin with hopt | hpot
    · exact hopt
    · have hle := phase2bPotential_le I B hn
        (raw.toBundleAllocation hn
          ((phase2bStep raw smallMask (I.minDoubledVal B hn))^[raw.numAgents + 2] assignB))
      omega

/-- **Global NSW optimality of `computeNSWAllocation`**: for every half-integer 2-value instance
with `1 ≤ raw.q` and `0 < raw.numAgents`, `computeNSWAllocation raw` is a valid heavy-respecting
assignment achieving the maximum Nash Social Welfare over all allocations. -/
theorem computeNSWAllocation_isNSWOptimal {raw : RawHalfIntInstance}
    (hq : 1 ≤ raw.q) (hn : 0 < raw.numAgents) :
    raw.IsValidAssign (computeNSWAllocation raw) ∧
    (raw.toHalfIntInstance hq).IsNSWOptimal
      (raw.toBundleAllocation hn (computeNSWAllocation raw)) := by
  obtain ⟨hvH, hH⟩ := computeLexMinHeavy_spec hq hn
  obtain ⟨hvB, hB⟩ := computeGreedyLight_spec hq hn hvH
  exact computeOptimalSmallBundles_spec hq hn hvB hH hB

/-- Helper: every entry of a unary-encoded list `l` is bounded by `(encList encUnary l).length`. -/
private theorem mem_le_length_encList_unary {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ≤ (encList encUnary l).length := by
  have h1 : (encUnary x).length ≤ (l.map fun a => (encUnary a).length).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩)
  have h2 := sum_length_le_length_encList encUnary l
  have h3 : (encUnary x).length = x := by simp [encUnary_apply]
  omega

/-- **Native multitape Turing machine polynomial-time certificate** for Phase 2b
(`computeOptimalSmallBundles`). -/
theorem computableInPolyTime_computeOptimalSmallBundles :
    ComputableInPolyTime (fun p : RawHalfIntInstance × List ℕ =>
        computeOptimalSmallBundles p.1 p.2)
      (encPair encRawHalfIntInstance (encList encUnary))
      (encList encUnary) := by
  unfold computeOptimalSmallBundles
  let encP := encPair encRawHalfIntInstance (encList encUnary)
  have hraw := ComputableInPolyTime.fst encRawHalfIntInstance (encList encUnary)
  have hB := ComputableInPolyTime.snd encRawHalfIntInstance (encList encUnary)
  have hn := computableInPolyTime_rawNumAgents.comp hraw
  have hm := computableInPolyTime_rawNumGoods.comp hraw
  have hminA := computableInPolyTime_minValAgentRaw
  have htwoX : ComputableInPolyTime
      (fun p : RawHalfIntInstance × List ℕ =>
        p.1.doubledValAt p.2 (minValAgentRaw p.1 p.2)) encP encNat :=
    computableInPolyTime_rawDoubledValAt.comp (ComputableInPolyTime.id'.prod hminA)
  have hzero := htwoX.beq (ComputableInPolyTime.const 0)
  have htwoX2 := ComputableInPolyTime.binary_add' htwoX (ComputableInPolyTime.const 2)
  have hmask : ComputableInPolyTime
      (fun p : RawHalfIntInstance × List ℕ =>
        (List.range p.1.numAgents).map fun v =>
          decide (p.1.doubledValAt p.2 v ≤ p.1.doubledValAt p.2 (minValAgentRaw p.1 p.2) + 2))
      encP (encList encBool) := by
    apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn)
    have hp := ComputableInPolyTime.fst encP encUnary
    have hv := ComputableInPolyTime.snd encP encUnary
    have hdv := computableInPolyTime_rawDoubledValAt.comp (hp.prod hv)
    exact ComputableInPolyTime.binary_le' hdv (htwoX2.comp hp)
  have hinit : ComputableInPolyTime
      (fun p : RawHalfIntInstance × List ℕ =>
        (List.range p.1.heavyTable.length).map fun g => p.2.getD g 0)
      encP (encList encUnary) := by
    apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hm)
    have hp := ComputableInPolyTime.fst encP encUnary
    have hg := ComputableInPolyTime.snd encP encUnary
    exact (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp ((hB.comp hp).prod hg)
  have hparam := (hraw.prod hmask).prod htwoX
  have hcount : ComputableInPolyTime
      (fun p : RawHalfIntInstance × List ℕ => p.1.numAgents + 2) encP encUnary :=
    ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 2)
  have hbound : PolyBounded (fun p => (encP p).length)
      (fun p => p.1.heavyTable.length *
        (2 * (p.1.numAgents + (encList encUnary p.2).length) + 1)) := by
    have h1 : PolyBounded (fun p => (encP p).length) (fun p => p.1.heavyTable.length) :=
      hm.polyBounded
    have h2 : PolyBounded (fun p => (encP p).length) (fun p => p.1.numAgents) :=
      hn.polyBounded
    have h3 : PolyBounded (fun p => (encP p).length) (fun p => (encList encUnary p.2).length) :=
      PolyBounded.self.mono fun p => by
        simp only [encP, encPair_apply, List.length_append]
        omega
    exact h1.mul (((PolyBounded.const 2).mul (h2.add h3)).add (.const 1))
  have hstep_inv : ∀ (p : RawHalfIntInstance × List ℕ) (i : ℕ), i ≤ p.1.numAgents + 2 →
      (encList encUnary
        ((phase2bStep p.1
          ((List.range p.1.numAgents).map fun v =>
            decide (p.1.doubledValAt p.2 v ≤
              p.1.doubledValAt p.2 (minValAgentRaw p.1 p.2) + 2))
          (p.1.doubledValAt p.2 (minValAgentRaw p.1 p.2)))^[i]
          ((List.range p.1.heavyTable.length).map fun g => p.2.getD g 0))).length ≤
        p.1.heavyTable.length *
          (2 * (p.1.numAgents + (encList encUnary p.2).length) + 1) := by
    intro p i _
    set sm := (List.range p.1.numAgents).map fun v =>
      decide (p.1.doubledValAt p.2 v ≤ p.1.doubledValAt p.2 (minValAgentRaw p.1 p.2) + 2)
    set tX := p.1.doubledValAt p.2 (minValAgentRaw p.1 p.2)
    set Bcap := p.1.numAgents + (encList encUnary p.2).length
    have hinv : ∀ k,
        ((phase2bStep p.1 sm tX)^[k]
          ((List.range p.1.heavyTable.length).map fun g => p.2.getD g 0)).length =
          p.1.heavyTable.length ∧
        ∀ x ∈ (phase2bStep p.1 sm tX)^[k]
          ((List.range p.1.heavyTable.length).map fun g => p.2.getD g 0), x ≤ Bcap := by
      intro k
      induction k with
      | zero =>
        refine ⟨by simp, fun x hx => ?_⟩
        rcases List.mem_map.1 hx with ⟨g, _, rfl⟩
        by_cases hlt : g < p.2.length
        · rw [List.getD_eq_getElem _ _ hlt]
          exact le_trans (mem_le_length_encList_unary (List.getElem_mem hlt))
            (Nat.le_add_left _ _)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
          exact Nat.zero_le _
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact phase2bStep_entries_le p.1 sm tX Bcap _ (Nat.le_add_right _ _) ih.1 ih.2
    obtain ⟨hlen, hmem⟩ := hinv i
    refine (length_encList_le encUnary _ (b := Bcap) ?_).trans (by rw [hlen])
    intro x hx; simp only [encUnary_apply, List.length_replicate]; exact hmem x hx
  have hiter := ComputableInPolyTime.iterateWith
    (step := fun (q : (RawHalfIntInstance × List Bool) × ℕ) => phase2bStep q.1.1 q.1.2 q.2)
    hparam hcount hinit computableInPolyTime_phase2bStep hbound hstep_inv
  have hres := hzero.ite hB hiter
  convert hres using 1

/-- **Native multitape Turing machine polynomial-time certificate** for `computeNSWAllocation`. -/
theorem computableInPolyTime_computeNSWAllocation :
    ComputableInPolyTime computeNSWAllocation encRawHalfIntInstance (encList encUnary) := by
  unfold computeNSWAllocation
  have h1 := computableInPolyTime_computeLexMinHeavy
  have h2 := computableInPolyTime_computeGreedyLight.comp (ComputableInPolyTime.id'.prod h1)
  exact computableInPolyTime_computeOptimalSmallBundles.comp (ComputableInPolyTime.id'.prod h2)

/-- **Lemma `running time` (`main.tex:996–997`)**:
1. An optimal allocation for the small-bundle agents `N_s` (`computeOptimalSmallBundles`) can be
   computed in polynomial time on a multitape Turing machine.
2. The globally NSW-optimal allocation for half-integer 2-value instances (`computeNSWAllocation`)
   can be computed in polynomial time on a multitape Turing machine and is always NSW-optimal. -/
theorem lemma_running_time :
    ComputableInPolyTime
      (fun p : RawHalfIntInstance × List ℕ => computeOptimalSmallBundles p.1 p.2)
      (encPair encRawHalfIntInstance (encList encUnary)) (encList encUnary) ∧
    ComputableInPolyTime computeNSWAllocation encRawHalfIntInstance (encList encUnary) ∧
    (∀ (raw : RawHalfIntInstance) (hq : 1 ≤ raw.q) (hn : 0 < raw.numAgents),
      raw.IsValidAssign (computeNSWAllocation raw) ∧
      (raw.toHalfIntInstance hq).IsNSWOptimal
        (raw.toBundleAllocation hn (computeNSWAllocation raw))) :=
  ⟨computableInPolyTime_computeOptimalSmallBundles,
   computableInPolyTime_computeNSWAllocation,
   fun _ hq hn => computeNSWAllocation_isNSWOptimal hq hn⟩

/-! ### 3. Concrete non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Non-degenerate 4-agent, 11-good half-integer instance (`q = 1`, `s = 3/2`) where:
- Agent `0` owns 4 private heavy goods (doubled value `12`, forming nonempty `largeAgents = {0}`).
- Agent `1` owns 2 private heavy goods (`6 = twoX + 1`), agent `2` owns 1 heavy good and 2 light
  goods (`7 = twoX + 2`, light-containing `k₁`), and agent `3` owns 1 heavy good shared with
  agent `2` plus 1 light good (`5 = twoX`, `k₀`), forming nonempty `smallAgents = {1, 2, 3}`.
- Phase 2a's greedy allocation `B` is strictly suboptimal (`doubledProd = 2520`, `halfCount = 1`),
  while Phase 2b's parity-matching step moves the shared heavy good from agent `3` to agent `2`
  and reallocates all 3 light goods to agent `3`, reaching global optimality (`doubledProd = 2592`,
  `halfCount = 3`). -/
private def witnessParityInst : HalfIntInstance 4 11 where
  q := 1
  hq := le_rfl
  isHeavy a g :=
    match g.1 with
    | 0 | 1 | 2 | 3 => a.1 == 0
    | 4 | 5 => a.1 == 1
    | 6 => a.1 == 2
    | 7 => a.1 == 2 || a.1 == 3
    | _ => false

private def witnessParityH : HeavyAlloc witnessParityInst where
  owner g :=
    match g.1.1 with
    | 0 | 1 | 2 | 3 => 0
    | 4 | 5 => 1
    | 6 => 2
    | _ => 3
  heavy_mem g := by
    rcases g with ⟨⟨k, hk⟩, hhg⟩
    rcases hhg with ⟨a, ha⟩
    fin_cases a <;>
      (interval_cases k <;> simp [witnessParityInst] at ha ⊢)

private def witnessParityB : BundleAllocation 4 11 :=
  BundleAllocation.ofAssignment fun g =>
    match g.1 with
    | 0 | 1 | 2 | 3 => 0
    | 4 | 5 => 1
    | 6 | 8 | 9 => 2
    | _ => 3

private def witnessParityO : BundleAllocation 4 11 :=
  BundleAllocation.ofAssignment fun g =>
    match g.1 with
    | 0 | 1 | 2 | 3 => 0
    | 4 | 5 => 1
    | 6 | 7 => 2
    | _ => 3

private theorem witnessParity_B_vals :
    witnessParityInst.hdeg witnessParityB 0 = 4 ∧
    witnessParityInst.hdeg witnessParityB 1 = 2 ∧
    witnessParityInst.hdeg witnessParityB 2 = 1 ∧
    witnessParityInst.hdeg witnessParityB 3 = 1 ∧
    witnessParityInst.ldeg witnessParityB 0 = 0 ∧
    witnessParityInst.ldeg witnessParityB 1 = 0 ∧
    witnessParityInst.ldeg witnessParityB 2 = 2 ∧
    witnessParityInst.ldeg witnessParityB 3 = 1 ∧
    witnessParityInst.doubledVal witnessParityB 0 = 12 ∧
    witnessParityInst.doubledVal witnessParityB 1 = 6 ∧
    witnessParityInst.doubledVal witnessParityB 2 = 7 ∧
    witnessParityInst.doubledVal witnessParityB 3 = 5 := by
  decide

private theorem witnessParity_O_vals :
    witnessParityInst.doubledVal witnessParityO 0 = 12 ∧
    witnessParityInst.doubledVal witnessParityO 1 = 6 ∧
    witnessParityInst.doubledVal witnessParityO 2 = 6 ∧
    witnessParityInst.doubledVal witnessParityO 3 = 6 := by
  decide

private theorem witnessParity_B_hr : witnessParityInst.IsHeavyRespecting witnessParityB := by
  refine ⟨BundleAllocation.isComplete_ofAssignment _, fun i g hgi hhg => ?_⟩
  have hown := BundleAllocation.mem_ofAssignment.1 hgi
  rcases hhg with ⟨a, ha⟩
  rcases g with ⟨k, hk⟩
  subst hown
  fin_cases a <;> (interval_cases k <;> simp [witnessParityInst] at ha ⊢)

private theorem witnessParity_O_hr : witnessParityInst.IsHeavyRespecting witnessParityO := by
  refine ⟨BundleAllocation.isComplete_ofAssignment _, fun i g hgi hhg => ?_⟩
  have hown := BundleAllocation.mem_ofAssignment.1 hgi
  rcases hhg with ⟨a, ha⟩
  rcases g with ⟨k, hk⟩
  subst hown
  fin_cases a <;> (interval_cases k <;> simp [witnessParityInst] at ha ⊢)

private theorem witnessParity_H_lexMin : witnessParityH.IsLexMin := by
  rw [HeavyAlloc.isLexMin_iff_hasNoAugmentingPath]
  intro u v hle hreach
  have hdeg0 : witnessParityH.hdeg 0 = 4 := by decide
  have hdeg1 : witnessParityH.hdeg 1 = 2 := by decide
  have hdeg2 : witnessParityH.hdeg 2 = 1 := by decide
  have hdeg3 : witnessParityH.hdeg 3 = 1 := by decide
  have hstep_stay : ∀ {x y : Fin 4}, witnessParityH.TransferEdge x y →
      (x = 0 → y = 0) ∧ (x = 1 → y = 1) := by
    intro x y ⟨⟨⟨k, hk⟩, hhg⟩, hown, hhv⟩
    have hx : x = witnessParityH.owner ⟨⟨k, hk⟩, hhg⟩ := hown.symm
    subst hx
    interval_cases k <;> dsimp only [witnessParityH, witnessParityInst] at hhv ⊢
    · exact ⟨fun _ => by fin_cases y <;> simp at hhv ⊢, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by fin_cases y <;> simp at hhv ⊢, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by fin_cases y <;> simp at hhv ⊢, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by fin_cases y <;> simp at hhv ⊢, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun _ => by fin_cases y <;> simp at hhv ⊢⟩
    · exact ⟨fun h => absurd h (by decide), fun _ => by fin_cases y <;> simp at hhv ⊢⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  have hreach_stay : ∀ {x y : Fin 4}, witnessParityH.Reachable x y →
      (x = 0 → y = 0) ∧ (x = 1 → y = 1) := by
    intro x y hr'
    induction hr' with
    | refl => exact ⟨id, id⟩
    | tail _ hst ih =>
      exact ⟨fun h0 => (hstep_stay hst).1 (ih.1 h0), fun h1 => (hstep_stay hst).2 (ih.2 h1)⟩
  have hs := hreach_stay hreach
  fin_cases u <;> fin_cases v <;> simp_all

private theorem witnessParity_B_greedy :
    witnessParityInst.IsGreedyLightExt witnessParityH witnessParityB (by omega) := by
  have hv := witnessParity_B_vals
  have hminB : witnessParityInst.minDoubledVal witnessParityB (by omega) = 5 := by
    apply le_antisymm
    · rw [← hv.2.2.2.2.2.2.2.2.2.2.2]
      exact witnessParityInst.minDoubledVal_le witnessParityB (by omega) 3
    · obtain ⟨u, hu⟩ := witnessParityInst.exists_eq_minDoubledVal witnessParityB (by omega)
      rw [← hu]; fin_cases u <;> simp_all <;> omega
  refine ⟨witnessParity_B_hr, ?_, ?_⟩
  · intro g
    rcases g with ⟨⟨k, hk⟩, hhg⟩
    rw [witnessParityB, BundleAllocation.mem_ofAssignment]
    rcases hhg with ⟨a, ha⟩
    fin_cases a <;> (interval_cases k <;> simp [witnessParityInst, witnessParityH] at ha ⊢)
  · intro i hld
    rw [hminB]
    fin_cases i <;> simp_all

/-- **Joint non-degenerate non-vacuity witness** for `theorem_algorithm_optimal`,
`lemma_parity_matching`, `lemma_parity_matching_fixed_k`, and `lemma_running_time`:
there exists a 4-agent, 11-good half-integer instance (`q = 1`) with nonempty `largeAgents`,
nonempty `smallAgents`, `0 < minDoubledVal B`, a suboptimal greedy allocation `B`
(`¬ IsNSWOptimal B`, having both `k₀ ∈ A_0` and light-containing `k₁ ∈ A_1`), and a strictly
better Phase 2b output `O` achieving global NSW optimality (`IsNSWOptimal O`). -/
theorem witness_phase2b_parity_improvement :
    ∃ (I : HalfIntInstance 4 11) (H : HeavyAlloc I)
      (B O : BundleAllocation 4 11) (hn : 0 < 4),
      H.IsLexMin ∧
      I.IsGreedyLightExt H B hn ∧
      0 < I.minDoubledVal B hn ∧
      (I.largeAgents B hn).Nonempty ∧
      (I.smallAgents B hn).Nonempty ∧
      I.IsSmallBundleCandidate B hn B ∧
      ¬ I.IsNSWOptimal B ∧
      (∃ k₀ ∈ I.smallAgents B hn, I.doubledVal B k₀ = I.minDoubledVal B hn) ∧
      (∃ k₁ ∈ I.smallAgents B hn,
        I.doubledVal B k₁ = I.minDoubledVal B hn + 2 ∧ 0 < I.ldeg B k₁) ∧
      I.IsPhase2Output H B hn O ∧
      I.IsNSWOptimal O := by
  have hvB := witnessParity_B_vals
  have hvO := witnessParity_O_vals
  have hminB : witnessParityInst.minDoubledVal witnessParityB (by omega) = 5 := by
    apply le_antisymm
    · rw [← hvB.2.2.2.2.2.2.2.2.2.2.2]
      exact witnessParityInst.minDoubledVal_le witnessParityB (by omega) 3
    · obtain ⟨u, hu⟩ := witnessParityInst.exists_eq_minDoubledVal witnessParityB (by omega)
      rw [← hu]; fin_cases u <;> simp_all <;> omega
  have h0L : (0 : Fin 4) ∈ witnessParityInst.largeAgents witnessParityB (by omega) := by
    rw [witnessParityInst.mem_largeAgents, hminB]; omega
  have h1S : (1 : Fin 4) ∈ witnessParityInst.smallAgents witnessParityB (by omega) := by
    rw [witnessParityInst.mem_smallAgents, hminB]; omega
  have h2S : (2 : Fin 4) ∈ witnessParityInst.smallAgents witnessParityB (by omega) := by
    rw [witnessParityInst.mem_smallAgents, hminB]; omega
  have h3S : (3 : Fin 4) ∈ witnessParityInst.smallAgents witnessParityB (by omega) := by
    rw [witnessParityInst.mem_smallAgents, hminB]; omega
  have hB_cand : witnessParityInst.IsSmallBundleCandidate witnessParityB (by omega)
      witnessParityB :=
    ⟨witnessParity_B_hr, fun _ _ => rfl, fun v hvS =>
      ⟨witnessParityInst.minDoubledVal_le witnessParityB (by omega) v,
        witnessParityInst.mem_smallAgents.1 hvS⟩⟩
  have hO_cand : witnessParityInst.IsSmallBundleCandidate witnessParityB (by omega)
      witnessParityO := by
    refine ⟨witnessParity_O_hr, fun v hvL => ?_, fun v hvS => ?_⟩
    · have hv0 : v = 0 := by
        rw [witnessParityInst.mem_largeAgents, hminB] at hvL
        fin_cases v <;> simp_all
      subst hv0
      ext g; rcases g with ⟨k, hk⟩
      simp only [witnessParityO, witnessParityB, BundleAllocation.mem_ofAssignment]
      interval_cases k <;> decide
    · rw [hminB]; fin_cases v <;> simp_all
  have hnotB : ¬ witnessParityInst.IsNSWOptimal witnessParityB := by
    intro hopt
    have hle := (witnessParityInst.nsw_le_nsw_iff_doubledProd_le (by omega) witnessParity_O_hr
      witnessParity_B_hr).1 (hopt.2 witnessParityO witnessParity_O_hr)
    have hpO : witnessParityInst.doubledProd witnessParityO = 2592 := by
      simp only [HalfIntInstance.doubledProd_eq_prod]
      rw [Fin.prod_univ_four, hvO.1, hvO.2.1, hvO.2.2.1, hvO.2.2.2]; rfl
    have hpB : witnessParityInst.doubledProd witnessParityB = 2520 := by
      simp only [HalfIntInstance.doubledProd_eq_prod]
      rw [Fin.prod_univ_four, hvB.2.2.2.2.2.2.2.2.1, hvB.2.2.2.2.2.2.2.2.2.1,
        hvB.2.2.2.2.2.2.2.2.2.2.1, hvB.2.2.2.2.2.2.2.2.2.2.2]; rfl
    omega
  have hO_p2 : witnessParityInst.IsPhase2Output witnessParityH witnessParityB (by omega)
      witnessParityO := by
    have hS : witnessParityInst.smallAgents witnessParityB (by omega) = {1, 2, 3} := by
      ext v; rw [witnessParityInst.mem_smallAgents, hminB]
      fin_cases v <;> simp_all
    have hcardS : (witnessParityInst.smallAgents witnessParityB (by omega)).card = 3 := by
      rw [hS]; decide
    have hhcO : witnessParityInst.halfCount witnessParityB (by omega) witnessParityO = 3 := by
      simp only [HalfIntInstance.halfCount_eq_card]
      rw [hS, hminB]
      have hfilt : ({1, 2, 3} : Finset (Fin 4)).filter
          (fun v => witnessParityInst.doubledVal witnessParityO v = 6) = {1, 2, 3} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        fin_cases v <;> simp_all
      rw [hfilt]; decide
    refine ⟨witnessParity_H_lexMin, witnessParity_B_greedy, hO_cand, fun A' _ => ?_,
      fun A' _ hhc => ?_⟩
    · rw [hhcO]
      exact (Finset.card_filter_le _ _).trans (le_of_eq hcardS)
    · rw [hhcO] at hhc
      have hsub := Finset.eq_of_subset_of_card_le
        (Finset.filter_subset (fun v => witnessParityInst.doubledVal A' v =
          witnessParityInst.minDoubledVal witnessParityB (by omega) + 1)
          (witnessParityInst.smallAgents witnessParityB (by omega)))
        (by rw [hcardS]; exact le_of_eq hhc.symm)
      have hlt0 : witnessParityInst.lightTopCount witnessParityB (by omega) A' = 0 := by
        simp only [HalfIntInstance.lightTopCount_eq_card]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v hvS hcond
        have hv_half : v ∈ (witnessParityInst.smallAgents witnessParityB (by omega)).filter
            (fun v => witnessParityInst.doubledVal A' v =
              witnessParityInst.minDoubledVal witnessParityB (by omega) + 1) := by
          rw [hsub]; exact hvS
        have h1 := (Finset.mem_filter.1 hv_half).2
        omega
      rw [hlt0]; exact Nat.zero_le _
  have hO_opt : witnessParityInst.IsNSWOptimal witnessParityO :=
    theorem_algorithm_optimal hO_p2
  exact ⟨witnessParityInst, witnessParityH, witnessParityB, witnessParityO, by omega,
    witnessParity_H_lexMin, witnessParity_B_greedy, by omega, ⟨0, h0L⟩, ⟨1, h1S⟩, hB_cand, hnotB,
    ⟨3, h3S, by omega⟩, ⟨2, h2S, by omega, by omega⟩, hO_p2, hO_opt⟩

/-- Second non-degenerate 4-agent, 9-good half-integer instance (`q = 1`, `s = 3/2`) witnessing the
heavy-only `A_1` regime of `lemma_create_x_plus_one_light`,
`lemma_create_x_plus_one_light_candidate`, `lemma_lights_in_hinges`, and
`lemma_walk_is_simple_path`:
- `largeAgents = {0}` (`3` private heavy goods, value `9 > 6`), `smallAgents = {1, 2, 3}`
  (`twoX = 4`).
- `B` has values `(9, 5, 5, 4)` (`halfCount B = 2`, NSW-optimal).
- Small-bundle candidate `A` has values `(9, 6, 4, 4)` (`halfCount A = 0`), with `A_1 = {1}`
  entirely heavy-only (`hdeg = 2, ldeg = 0`) and an alternating path `1 → 2` to `A_0`. -/
private def witnessLightInst : HalfIntInstance 4 9 where
  q := 1
  hq := le_rfl
  isHeavy a g :=
    match g.1 with
    | 0 | 1 | 2 => a.1 == 0
    | 3 | 4 => a.1 == 1 || a.1 == 2
    | _ => false

private def witnessLightH : HeavyAlloc witnessLightInst where
  owner g :=
    match g.1.1 with
    | 0 | 1 | 2 => 0
    | 3 => 1
    | _ => 2
  heavy_mem g := by
    rcases g with ⟨⟨k, hk⟩, hhg⟩
    rcases hhg with ⟨a, ha⟩
    fin_cases a <;> (interval_cases k <;> simp [witnessLightInst] at ha ⊢)

private def witnessLightB : BundleAllocation 4 9 :=
  BundleAllocation.ofAssignment fun g =>
    match g.1 with
    | 0 | 1 | 2 => 0
    | 3 | 5 => 1
    | 4 | 6 => 2
    | _ => 3

private def witnessLightA : BundleAllocation 4 9 :=
  BundleAllocation.ofAssignment fun g =>
    match g.1 with
    | 0 | 1 | 2 => 0
    | 3 | 4 => 1
    | 5 | 6 => 2
    | _ => 3

private theorem witnessLight_B_vals :
    witnessLightInst.doubledVal witnessLightB 0 = 9 ∧
    witnessLightInst.doubledVal witnessLightB 1 = 5 ∧
    witnessLightInst.doubledVal witnessLightB 2 = 5 ∧
    witnessLightInst.doubledVal witnessLightB 3 = 4 ∧
    witnessLightInst.ldeg witnessLightB 0 = 0 ∧
    witnessLightInst.ldeg witnessLightB 1 = 1 ∧
    witnessLightInst.ldeg witnessLightB 2 = 1 ∧
    witnessLightInst.ldeg witnessLightB 3 = 2 := by
  decide

private theorem witnessLight_A_vals :
    witnessLightInst.doubledVal witnessLightA 0 = 9 ∧
    witnessLightInst.doubledVal witnessLightA 1 = 6 ∧
    witnessLightInst.doubledVal witnessLightA 2 = 4 ∧
    witnessLightInst.doubledVal witnessLightA 3 = 4 ∧
    witnessLightInst.ldeg witnessLightA 1 = 0 := by
  decide

private theorem witnessLight_B_hr : witnessLightInst.IsHeavyRespecting witnessLightB := by
  refine ⟨BundleAllocation.isComplete_ofAssignment _, fun i g hgi hhg => ?_⟩
  have hown := BundleAllocation.mem_ofAssignment.1 hgi
  rcases hhg with ⟨a, ha⟩; rcases g with ⟨k, hk⟩; subst hown
  fin_cases a <;> (interval_cases k <;> simp [witnessLightInst] at ha ⊢)

private theorem witnessLight_A_hr : witnessLightInst.IsHeavyRespecting witnessLightA := by
  refine ⟨BundleAllocation.isComplete_ofAssignment _, fun i g hgi hhg => ?_⟩
  have hown := BundleAllocation.mem_ofAssignment.1 hgi
  rcases hhg with ⟨a, ha⟩; rcases g with ⟨k, hk⟩; subst hown
  fin_cases a <;> (interval_cases k <;> simp [witnessLightInst] at ha ⊢)

private theorem witnessLight_H_lexMin : witnessLightH.IsLexMin := by
  rw [HeavyAlloc.isLexMin_iff_hasNoAugmentingPath]
  intro u v hle hreach
  have hdeg0 : witnessLightH.hdeg 0 = 3 := by decide
  have hdeg1 : witnessLightH.hdeg 1 = 1 := by decide
  have hdeg2 : witnessLightH.hdeg 2 = 1 := by decide
  have hdeg3 : witnessLightH.hdeg 3 = 0 := by decide
  have hstep_stay : ∀ {x y : Fin 4}, witnessLightH.TransferEdge x y →
      (x = 0 → y = 0) ∧ (x = 1 ∨ x = 2 → y = 1 ∨ y = 2) := by
    intro x y ⟨⟨⟨k, hk⟩, hhg⟩, hown, hhv⟩
    have hx : x = witnessLightH.owner ⟨⟨k, hk⟩, hhg⟩ := hown.symm
    subst hx
    interval_cases k <;> dsimp only [witnessLightH, witnessLightInst] at hhv ⊢
    · exact ⟨fun _ => by fin_cases y <;> simp at hhv ⊢,
        fun h => by rcases h with h | h <;> exact absurd h (by decide)⟩
    · exact ⟨fun _ => by fin_cases y <;> simp at hhv ⊢,
        fun h => by rcases h with h | h <;> exact absurd h (by decide)⟩
    · exact ⟨fun _ => by fin_cases y <;> simp at hhv ⊢,
        fun h => by rcases h with h | h <;> exact absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun _ => by fin_cases y <;> simp at hhv ⊢⟩
    · exact ⟨fun h => absurd h (by decide), fun _ => by fin_cases y <;> simp at hhv ⊢⟩
    · exact ⟨fun h => absurd h (by decide), fun _ => by fin_cases y <;> simp at hhv ⊢⟩
    · exact ⟨fun h => absurd h (by decide), fun _ => by fin_cases y <;> simp at hhv ⊢⟩
    · exact ⟨fun h => absurd h (by decide), fun _ => by fin_cases y <;> simp at hhv ⊢⟩
    · exact ⟨fun h => absurd h (by decide), fun _ => by fin_cases y <;> simp at hhv ⊢⟩
  have hreach_stay : ∀ {x y : Fin 4}, witnessLightH.Reachable x y →
      (x = 0 → y = 0) ∧ (x = 1 ∨ x = 2 → y = 1 ∨ y = 2) := by
    intro x y hr
    induction hr with
    | refl => exact ⟨id, id⟩
    | tail _ hst ih =>
      exact ⟨fun h0 => (hstep_stay hst).1 (ih.1 h0), fun h12 => (hstep_stay hst).2 (ih.2 h12)⟩
  have hs := hreach_stay hreach
  fin_cases u <;> fin_cases v <;> simp_all

private theorem witnessLight_B_greedy :
    witnessLightInst.IsGreedyLightExt witnessLightH witnessLightB (by omega) := by
  have hv := witnessLight_B_vals
  have hminB : witnessLightInst.minDoubledVal witnessLightB (by omega) = 4 := by
    apply le_antisymm
    · exact (witnessLightInst.minDoubledVal_le witnessLightB (by omega) 3).trans
        (le_of_eq hv.2.2.2.1)
    · obtain ⟨u, hu⟩ := witnessLightInst.exists_eq_minDoubledVal witnessLightB (by omega)
      rw [← hu]; fin_cases u <;> simp_all <;> omega
  refine ⟨witnessLight_B_hr, ?_, ?_⟩
  · intro g
    rcases g with ⟨⟨k, hk⟩, hhg⟩
    rw [witnessLightB, BundleAllocation.mem_ofAssignment]
    rcases hhg with ⟨a, ha⟩
    fin_cases a <;> (interval_cases k <;> simp [witnessLightInst, witnessLightH] at ha ⊢)
  · intro i hld
    rw [hminB]
    fin_cases i <;> simp_all

/-- **Joint non-degenerate non-vacuity witness** for `lemma_create_x_plus_one_light`,
`lemma_create_x_plus_one_light_candidate`, `lemma_lights_in_hinges`, and
`lemma_walk_is_simple_path`: there exists a 4-agent, 9-good half-integer instance (`q = 1`) with
nonempty `largeAgents`, nonempty `smallAgents`, `0 < minDoubledVal B`, and a suboptimal
small-bundle candidate `A` whose `A_1` bundles are all heavy-only. -/
theorem witness_phase2b_heavy_only_improvement :
    ∃ (I : HalfIntInstance 4 9) (H : HeavyAlloc I)
      (B A : BundleAllocation 4 9) (hn : 0 < 4),
      H.IsLexMin ∧
      I.IsGreedyLightExt H B hn ∧
      0 < I.minDoubledVal B hn ∧
      (I.largeAgents B hn).Nonempty ∧
      (I.smallAgents B hn).Nonempty ∧
      I.IsSmallBundleCandidate B hn A ∧
      ¬ I.IsNSWOptimal A ∧
      (∀ v ∈ I.smallAgents B hn,
        I.doubledVal A v = I.minDoubledVal B hn + 2 → I.ldeg A v = 0) := by
  have hvB := witnessLight_B_vals
  have hvA := witnessLight_A_vals
  have hminB : witnessLightInst.minDoubledVal witnessLightB (by omega) = 4 := by
    apply le_antisymm
    · exact (witnessLightInst.minDoubledVal_le witnessLightB (by omega) 3).trans
        (le_of_eq hvB.2.2.2.1)
    · obtain ⟨u, hu⟩ := witnessLightInst.exists_eq_minDoubledVal witnessLightB (by omega)
      rw [← hu]; fin_cases u <;> simp_all <;> omega
  have h0L : (0 : Fin 4) ∈ witnessLightInst.largeAgents witnessLightB (by omega) := by
    rw [witnessLightInst.mem_largeAgents, hminB]; omega
  have h1S : (1 : Fin 4) ∈ witnessLightInst.smallAgents witnessLightB (by omega) := by
    rw [witnessLightInst.mem_smallAgents, hminB]; omega
  have hA_cand : witnessLightInst.IsSmallBundleCandidate witnessLightB (by omega)
      witnessLightA := by
    refine ⟨witnessLight_A_hr, fun v hvL => ?_, fun v hvS => ?_⟩
    · have hv0 : v = 0 := by
        rw [witnessLightInst.mem_largeAgents, hminB] at hvL
        fin_cases v <;> simp_all
      subst hv0
      ext g; rcases g with ⟨k, hk⟩
      simp only [witnessLightA, witnessLightB, BundleAllocation.mem_ofAssignment]
      interval_cases k <;> decide
    · rw [hminB]; fin_cases v <;> simp_all
  have hnotA : ¬ witnessLightInst.IsNSWOptimal witnessLightA := by
    intro hopt
    have hle := (witnessLightInst.nsw_le_nsw_iff_doubledProd_le (by omega) witnessLight_B_hr
      witnessLight_A_hr).1 (hopt.2 witnessLightB witnessLight_B_hr)
    have hpB : witnessLightInst.doubledProd witnessLightB = 900 := by
      simp only [HalfIntInstance.doubledProd_eq_prod]
      rw [Fin.prod_univ_four, hvB.1, hvB.2.1, hvB.2.2.1, hvB.2.2.2.1]; rfl
    have hpA : witnessLightInst.doubledProd witnessLightA = 864 := by
      simp only [HalfIntInstance.doubledProd_eq_prod]
      rw [Fin.prod_univ_four, hvA.1, hvA.2.1, hvA.2.2.1, hvA.2.2.2.1]; rfl
    omega
  have hho : ∀ v ∈ witnessLightInst.smallAgents witnessLightB (by omega),
      witnessLightInst.doubledVal witnessLightA v =
        witnessLightInst.minDoubledVal witnessLightB (by omega) + 2 →
      witnessLightInst.ldeg witnessLightA v = 0 := by
    intro v _ hdv
    rw [hminB] at hdv
    fin_cases v <;> simp_all
  exact ⟨witnessLightInst, witnessLightH, witnessLightB, witnessLightA, by omega,
    witnessLight_H_lexMin, witnessLight_B_greedy, by omega, ⟨0, h0L⟩, ⟨1, h1S⟩, hA_cand, hnotA,
    hho⟩

end

end Papers.arxiv_2411_06924
