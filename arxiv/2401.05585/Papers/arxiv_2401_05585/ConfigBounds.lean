module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tajana Ban Kirigin, Jesse Comer, Max
   Kanovich, Andre Scedrov, Carolyn Talcott, "Technical Report: Time-Bounded Resilience",
   arXiv:2401.05585, https://arxiv.org/abs/2401.05585. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05585.StepVerifier

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Polynomial Encoding-Size Bounds for Reachable Configurations and Witnesses

Establishes the bit-length invariant `ConfigBitBound` along bounded canonical executions of
progressing planning scenarios, showing that every configuration reachable within a bounded
number of steps and clock ticks—together with all step, specification, trace, update, and
criticality witnesses—has binary encoding length bounded by an explicit polynomial in the
encoding length of the input `PlanningScenario`.

## Main definitions

* `Papers.arxiv_2401_05585.ConfigBitBound`: polynomial bit-length invariant on configurations
  reachable after `steps` canonical transitions and `ticks` clock ticks from `A.initConfig`.

## Main results

* `Papers.arxiv_2401_05585.configBitBound_init`: the initial configuration satisfies
  `ConfigBitBound A K 0 0 A.initConfig`.
* `Papers.arxiv_2401_05585.configBitBound_execTickList`,
  `Papers.arxiv_2401_05585.configBitBound_execInstCanon`: preservation of `ConfigBitBound`
  under executable canonical tick and instantaneous steps.
* `Papers.arxiv_2401_05585.length_encConfig_of_configBitBound`: uniform polynomial bound on
  `(encList encTimestampedFact S).length` for any configuration satisfying `ConfigBitBound`.
-/

public section

namespace Papers.arxiv_2401_05585

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Elementary Binary Bit-Length Lemmas -/

private theorem length_encList_elem_le {α : Type} (enc : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) : (enc a).length ≤ (encList enc l).length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp ha with rfl | h'
    · omega
    · have := ih h'; omega

private theorem length_encNat_eq_size (n : ℕ) : (encNat n).length = n.size := by
  simp only [encNat_apply]
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b m hm ih =>
    rw [Nat.bits_append_bit m b hm, List.length_cons, ih]
    have hne : Nat.bit b m ≠ 0 := by
      intro h0
      have hm0 : m = 0 ∧ b = false := by
        cases b
        · simp only [Nat.bit_false] at h0; exact ⟨by omega, rfl⟩
        · simp only [Nat.bit_true] at h0; omega
      exact absurd (hm hm0.1) (by simp [hm0.2])
    rw [Nat.size_bit hne]

/-- Binary bit-length of `x + y` is at most `max |encNat x| |encNat y| + 1`. -/
theorem length_encNat_add_le (x y : ℕ) :
    (encNat (x + y)).length ≤ max (encNat x).length (encNat y).length + 1 := by
  rw [length_encNat_eq_size, length_encNat_eq_size, length_encNat_eq_size]
  refine Nat.size_le.mpr ?_
  have hx := Nat.lt_size_self x
  have hy := Nat.lt_size_self y
  have h1 : 2 ^ x.size ≤ 2 ^ max x.size y.size :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : 2 ^ y.size ≤ 2 ^ max x.size y.size :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  rw [pow_succ]
  omega

/-- Binary bit-length of `n` is at most `n`. -/
theorem length_encNat_le_self (n : ℕ) : (encNat n).length ≤ n := by
  induction n with
  | zero => simp [encNat_apply]
  | succ m ih => exact (length_encNat_succ_le m).trans (by omega)

/-- Binary bit-length is monotone in `n`. -/
theorem length_encNat_mono {a b : ℕ} (h : a ≤ b) : (encNat a).length ≤ (encNat b).length := by
  rw [length_encNat_eq_size, length_encNat_eq_size]
  exact Nat.size_le_size h

private theorem encGroundTermToken_apply (tok : GroundTermToken) :
    encGroundTermToken tok = encGroundTermTokenTuple (groundTermTokenToTuple tok) := rfl

private theorem encTermToken_apply (tok : TermToken) :
    encTermToken tok = encTermTokenTuple (termTokenToTuple tok) := rfl

/-- Bit-length bound on a `GroundTermToken` when all embedded numbers have bit-length `≤ B`. -/
theorem length_encGroundTermToken_le {B : ℕ} {tok : GroundTermToken}
    (h : match tok with
      | .gconst g => (encNat g.baseType).length ≤ B ∧ (encNat g.idx).length ≤ B
      | .const c => (encNat c).length ≤ B
      | .app f k => (encNat f).length ≤ B ∧ (encNat k).length ≤ B) :
    (encGroundTermToken tok).length ≤ 16 * B + 32 := by
  rw [encGroundTermToken_apply]
  cases tok with
  | gconst g =>
    rcases h with ⟨hbt, hidx⟩
    simp only [encGroundTermTokenTuple_eq, groundTermTokenToTuple_gconst, length_encPair,
      encBool_apply,
      List.length_singleton, encGConst_apply, encGConstFields, encNat_apply, Nat.zero_bits,
      List.length_nil] at hbt hidx ⊢
    omega
  | const c =>
    simp only [encGroundTermTokenTuple_eq, groundTermTokenToTuple_const, length_encPair,
      encBool_apply,
      List.length_singleton, encGConst_apply, encGConstFields, encNat_apply, Nat.zero_bits,
      List.length_nil] at h ⊢
    omega
  | app f k =>
    rcases h with ⟨hf, hk⟩
    simp only [encGroundTermTokenTuple_eq, groundTermTokenToTuple_app, length_encPair,
      encBool_apply,
      List.length_singleton, encGConst_apply, encGConstFields, encNat_apply, Nat.zero_bits,
      List.length_nil] at hf hk ⊢
    omega

/-- Bit-length bound on a `TimestampedFact` of size `≤ K` whose numbers all have bit-length `≤ B`.
-/
theorem length_encTimestampedFact_le {K B : ℕ} {f : TimestampedFact}
    (hsize : f.size ≤ K)
    (hpred : (encNat f.atom.pred).length ≤ B)
    (hts : (encNat f.timestamp).length ≤ B)
    (htoks : ∀ a ∈ f.atom.args, ∀ tok ∈ a.tokens, (encGroundTermToken tok).length ≤ 16 * B + 32) :
    (encTimestampedFact f).length ≤ (K + 1) * (128 * B + 280) := by
  have hargs_len : (encList encGroundTerm f.atom.args).length ≤
      (f.atom.args.map GroundTerm.size).sum * (64 * B + 132) := by
    have hgo : ∀ (args : List GroundTerm),
        (∀ a ∈ args, ∀ tok ∈ a.tokens, (encGroundTermToken tok).length ≤ 16 * B + 32) →
        (encList encGroundTerm args).length ≤
          (args.map GroundTerm.size).sum * (64 * B + 132) := by
      intro args hargs
      induction args with
      | nil => simp
      | cons a as ih =>
        have ha_toks : (encGroundTerm a).length ≤ a.tokens.length * (32 * B + 65) := by
          change (encList encGroundTermToken a.tokens).length ≤ _
          rw [length_encList]
          have h1 : ∀ l : List GroundTermToken,
              (∀ tok ∈ l, (encGroundTermToken tok).length ≤ 16 * B + 32) →
              (l.map fun tok => 2 * (encGroundTermToken tok).length + 1).sum ≤
                l.length * (32 * B + 65) := by
            intro l hl
            induction l with
            | nil => simp
            | cons t ts iht =>
              have ht := hl t List.mem_cons_self
              have hts' := iht fun u hu => hl u (List.mem_cons_of_mem _ hu)
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              nlinarith
          exact h1 a.tokens (hargs a List.mem_cons_self)
        have ha_pos : 1 ≤ a.size := by
          cases a <;> simp [GroundTerm.size_eq_length_tokens, GroundTerm.tokens_app]
        have hih := ih fun b hb => hargs b (List.mem_cons_of_mem _ hb)
        simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
        change 2 * (encGroundTerm a).length + 1 + (encList encGroundTerm as).length ≤ _
        have ha_sz : a.tokens.length = a.size := rfl
        rw [ha_sz] at ha_toks
        nlinarith
    exact hgo f.atom.args htoks
  have hsum_le : (f.atom.args.map GroundTerm.size).sum ≤ K := by
    simp only [TimestampedFact.size_eq_atom_size, AtomicFact.size_eq_succ_sum] at hsize
    omega
  simp only [encTimestampedFact_apply, encTimestampedFactFields, encAtomicFact_apply,
    encAtomicFactFields, length_encPair]
  nlinarith

/-! ### Polynomial Encoding-Size Invariant for Reachable Configurations -/

/-- Bit-length invariant on a configuration list `S` reachable after `steps` canonical steps and
`ticks` clock ticks from `A.initConfig` under fact-size bound `K`: every symbol, constant, and
timestamp in `S` has bit-length bounded by a polynomial in `(encPlanningScenario A).length`. -/
@[expose] def ConfigBitBound (A : PlanningScenario) (K steps ticks : ℕ)
    (S : List TimestampedFact) : Prop :=
  let M := (encPlanningScenario A).length
  let maxTs0 := (A.initConfig.map TimestampedFact.timestamp).foldl max 0
  let maxOff :=
    ((A.systemRules.flatMap fun
      | .tick => []
      | .inst r => r.created.map TimestampedFormula.offset) ++
     (A.updateRules.flatMap fun r => r.created.map TimestampedFormula.offset)).foldl max 0
  S.length = A.initConfig.length ∧
  (∀ f ∈ S, f.size ≤ K) ∧
  (∀ f ∈ S, (encNat f.atom.pred).length ≤ M) ∧
  (∀ f ∈ S, f.timestamp ≤ maxTs0 + ticks + maxOff) ∧
  (∀ f ∈ S, ∀ a ∈ f.atom.args, ∀ tok ∈ a.tokens,
    match tok with
    | .gconst g => (encNat g.baseType).length ≤ M ∧ g.idx < nextFreshIdx A.initConfig + steps * M
    | .const c => (encNat c).length ≤ M
    | .app fn ar => (encNat fn).length ≤ M ∧ (encNat ar).length ≤ M)

private theorem le_foldl_max {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | h'
    · have hle : ∀ (u : List ℕ) (m : ℕ), m ≤ u.foldl max m := by
        intro u; induction u with
        | nil => intro _; exact le_rfl
        | cons b bs ihu => intro m; exact (le_max_left m b).trans (ihu _)
      exact (le_max_right init x).trans (hle as _)
    · exact ih h'

private theorem length_encNat_le_of_mem_termTokens {M : ℕ} {t : Term}
    (ht : (encTerm t).length ≤ M) {tok : TermToken} (htok : tok ∈ t.tokens) :
    match tok with
    | .var v => (encNat v.baseType).length ≤ M
    | .const c => (encNat c).length ≤ M
    | .app fn ar => (encNat fn).length ≤ M ∧ (encNat ar).length ≤ M := by
  have h1 : (encTermToken tok).length ≤ M :=
    (length_encList_elem_le encTermToken htok).trans ht
  rw [encTermToken_apply] at h1
  cases tok with
  | var v =>
    simp only [encTermTokenTuple_eq, termTokenToTuple_var, length_encPair, encFoVar_apply,
      encFoVarFields] at h1
    omega
  | const c =>
    simp only [encTermTokenTuple_eq, termTokenToTuple_const, length_encPair] at h1
    omega
  | app fn ar =>
    simp only [encTermTokenTuple_eq, termTokenToTuple_app, length_encPair] at h1
    omega

private theorem length_encNat_le_of_mem_groundTokens {M : ℕ} {a : GroundTerm}
    (ha : (encGroundTerm a).length ≤ M) {tok : GroundTermToken} (htok : tok ∈ a.tokens) :
    match tok with
    | .gconst g => (encNat g.baseType).length ≤ M ∧ (encNat g.idx).length ≤ M
    | .const c => (encNat c).length ≤ M
    | .app fn ar => (encNat fn).length ≤ M ∧ (encNat ar).length ≤ M := by
  have h1 : (encGroundTermToken tok).length ≤ M :=
    (length_encList_elem_le encGroundTermToken htok).trans ha
  rw [encGroundTermToken_apply] at h1
  cases tok with
  | gconst g =>
    simp only [encGroundTermTokenTuple_eq, groundTermTokenToTuple_gconst, length_encPair,
      encGConst_apply,
      encGConstFields] at h1
    omega
  | const c =>
    simp only [encGroundTermTokenTuple_eq, groundTermTokenToTuple_const, length_encPair] at h1
    omega
  | app fn ar =>
    simp only [encGroundTermTokenTuple_eq, groundTermTokenToTuple_app, length_encPair] at h1
    omega

/-- Initial configuration satisfies `ConfigBitBound A K 0 0 A.initConfig` when `A.IsInitBounded K`.
-/
theorem configBitBound_init {A : PlanningScenario} {K : ℕ} (hK : A.IsInitBounded K) :
    ConfigBitBound A K 0 0 A.initConfig := by
  refine ⟨rfl, hK, fun f hf => ?_, fun f hf => ?_, fun f hf a ha tok htok => ?_⟩
  · have hf_le : (encTimestampedFact f).length ≤ (encPlanningScenario A).length :=
      (length_encList_elem_le encTimestampedFact hf).trans
        (encPlanningScenario_initConfig_length_le A)
    exact (encAtomicFact_pred_length_le f.atom).trans
      ((encTimestampedFact_atom_length_le f).trans hf_le)
  · have h1 : f.timestamp ≤ (A.initConfig.map TimestampedFact.timestamp).foldl max 0 :=
      le_foldl_max (List.mem_map_of_mem hf)
    omega
  · have hf_le : (encTimestampedFact f).length ≤ (encPlanningScenario A).length :=
      (length_encList_elem_le encTimestampedFact hf).trans
        (encPlanningScenario_initConfig_length_le A)
    have ha_le : (encGroundTerm a).length ≤ (encPlanningScenario A).length :=
      (length_encList_elem_le encGroundTerm ha).trans
        ((encAtomicFact_args_length_le f.atom).trans
          ((encTimestampedFact_atom_length_le f).trans hf_le))
    have htok_bd := length_encNat_le_of_mem_groundTokens ha_le htok
    cases tok with
    | gconst g =>
      refine ⟨htok_bd.1, ?_⟩
      simp only [Nat.zero_mul, Nat.add_zero]
      exact idx_lt_nextFreshIdx ⟨f, Multiset.mem_coe.mpr hf,
        List.mem_flatMap.mpr ⟨a, ha, List.mem_filterMap.mpr ⟨.gconst g, htok, rfl⟩⟩⟩
    | const c => exact htok_bd
    | app fn ar => exact htok_bd

/-- Every configuration satisfying `ConfigBitBound A K steps ticks S` has encoded length bounded
by a fixed explicit polynomial in `(encPlanningScenario A).length`, `steps`, and `ticks`. -/
theorem length_encConfig_of_configBitBound {A : PlanningScenario} {K steps ticks : ℕ}
    {S : List TimestampedFact} (h : ConfigBitBound A K steps ticks S) :
    let M := (encPlanningScenario A).length
    let B := M + steps * M + ticks + 3
    (encList encTimestampedFact S).length ≤ M * (2 * ((K + 1) * (128 * B + 280)) + 1) := by
  intro M B
  rcases h with ⟨hlen, hsz, hpred, hts, htoks⟩
  have hmaxTs_len :
      (encNat ((A.initConfig.map TimestampedFact.timestamp).foldl max 0)).length ≤ M := by
    have hbd : ∀ (u : List ℕ) (init : ℕ),
        (encNat init).length ≤ M → (∀ x ∈ u, (encNat x).length ≤ M) →
        (encNat (u.foldl max init)).length ≤ M := by
      intro u
      induction u with
      | nil => intro init hi _; exact hi
      | cons x xs ih =>
        intro init hi hxs
        simp only [List.foldl_cons]
        apply ih
        · rcases le_total init x with hle | hle
          · rw [max_eq_right hle]; exact hxs x List.mem_cons_self
          · rw [max_eq_left hle]; exact hi
        · exact fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    exact hbd _ 0 (by simp [encNat_apply]) fun x hx => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
      exact (encTimestampedFact_timestamp_length_le f).trans
        ((length_encList_elem_le encTimestampedFact hf).trans
          (encPlanningScenario_initConfig_length_le A))
  have hmaxOff_len :
      (encNat (((A.systemRules.flatMap fun
          | .tick => []
          | .inst r => r.created.map TimestampedFormula.offset) ++
        (A.updateRules.flatMap fun r => r.created.map TimestampedFormula.offset)).foldl max
          0)).length ≤ M := by
    have hbd : ∀ (u : List ℕ) (init : ℕ),
        (encNat init).length ≤ M → (∀ x ∈ u, (encNat x).length ≤ M) →
        (encNat (u.foldl max init)).length ≤ M := by
      intro u
      induction u with
      | nil => intro init hi _; exact hi
      | cons x xs ih =>
        intro init hi hxs
        simp only [List.foldl_cons]
        apply ih
        · rcases le_total init x with hle | hle
          · rw [max_eq_right hle]; exact hxs x List.mem_cons_self
          · rw [max_eq_left hle]; exact hi
        · exact fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    refine hbd _ 0 (by simp [encNat_apply]) fun x hx => ?_
    rcases List.mem_append.mp hx with hsys | hupd
    · obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.mp hsys
      cases r with
      | tick => cases hxr
      | inst ir =>
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hxr
        have hir_le : (encInstantaneousRule ir).length ≤ (encRule (.inst ir)).length := by
          change (encInstantaneousRule ir).length ≤
            (encOption encInstantaneousRule (ruleToOption (.inst ir))).length
          simp [ruleToOption_inst, encOption]
        exact (encTimestampedFormula_offset_length_le q).trans
          ((length_encList_elem_le encTimestampedFormula hq).trans
            ((encInstantaneousRule_created_length_le ir).trans
              (hir_le.trans
                ((length_encList_elem_le encRule hr).trans
                  (encPlanningScenario_systemRules_length_le A)))))
    · obtain ⟨ir, hir, hxr⟩ := List.mem_flatMap.mp hupd
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hxr
      exact (encTimestampedFormula_offset_length_le q).trans
        ((length_encList_elem_le encTimestampedFormula hq).trans
          ((encInstantaneousRule_created_length_le ir).trans
            ((length_encList_elem_le encInstantaneousRule hir).trans
              (encPlanningScenario_updateRules_length_le A))))
  have hnext0_len : (encNat (nextFreshIdx A.initConfig)).length ≤ M + 1 := by
    have hgc : ∀ g ∈ A.initConfig.flatMap TimestampedFact.gconsts,
        (encNat (g.idx + 1)).length ≤ M + 1 := by
      intro g hg
      obtain ⟨f, hf, hgf⟩ := List.mem_flatMap.mp hg
      obtain ⟨a, ha, hga⟩ := List.mem_flatMap.mp hgf
      obtain ⟨tok, htok, hteq⟩ := List.mem_filterMap.mp hga
      cases tok with
      | gconst g' =>
        injection hteq with hgg
        subst hgg
        have hf_le := (length_encList_elem_le encTimestampedFact hf).trans
          (encPlanningScenario_initConfig_length_le A)
        have ha_le := (length_encList_elem_le encGroundTerm ha).trans
          ((encAtomicFact_args_length_le f.atom).trans
            ((encTimestampedFact_atom_length_le f).trans hf_le))
        exact (length_encNat_succ_le g'.idx).trans
          (Nat.add_le_add_right (length_encNat_le_of_mem_groundTokens ha_le htok).2 1)
      | const _ => cases hteq
      | app _ _ => cases hteq
    have hbd : ∀ (u : List GConst) (init : ℕ),
        (encNat init).length ≤ M + 1 → (∀ g ∈ u, (encNat (g.idx + 1)).length ≤ M + 1) →
        (encNat (u.foldl (fun acc g => max acc (g.idx + 1)) init)).length ≤ M + 1 := by
      intro u
      induction u with
      | nil => intro init hi _; exact hi
      | cons g gs ih =>
        intro init hi hgs
        simp only [List.foldl_cons]
        apply ih
        · rcases le_total init (g.idx + 1) with hle | hle
          · rw [max_eq_right hle]; exact hgs g List.mem_cons_self
          · rw [max_eq_left hle]; exact hi
        · exact fun x hx => hgs x (List.mem_cons_of_mem _ hx)
    exact hbd _ 0 (by simp [encNat_apply]) hgc
  have hfact_le : ∀ f ∈ S, (encTimestampedFact f).length ≤ (K + 1) * (128 * B + 280) := by
    intro f hf
    apply length_encTimestampedFact_le (hsz f hf) ((hpred f hf).trans (by omega))
    · have h1 := length_encNat_mono (hts f hf)
      have h2 := length_encNat_add_le
        ((A.initConfig.map TimestampedFact.timestamp).foldl max 0 + ticks)
        (((A.systemRules.flatMap fun
            | .tick => []
            | .inst r => r.created.map TimestampedFormula.offset) ++
          (A.updateRules.flatMap fun r => r.created.map TimestampedFormula.offset)).foldl max 0)
      have h3 := length_encNat_add_le
        ((A.initConfig.map TimestampedFact.timestamp).foldl max 0) ticks
      have h4 := length_encNat_le_self ticks
      omega
    · intro a ha tok htok
      apply length_encGroundTermToken_le
      have htb := htoks f hf a ha tok htok
      cases tok with
      | gconst g =>
        refine ⟨htb.1.trans (by omega), ?_⟩
        have h1 := length_encNat_mono htb.2.le
        have h2 := length_encNat_add_le (nextFreshIdx A.initConfig)
          (steps * (encPlanningScenario A).length)
        have h3 := length_encNat_le_self (steps * (encPlanningScenario A).length)
        dsimp only [B, M] at hnext0_len ⊢
        omega
      | const c => exact htb.trans (by omega)
      | app fn ar => exact ⟨htb.1.trans (by omega), htb.2.trans (by omega)⟩
  have hS_len : S.length ≤ M := by
    rw [hlen]
    exact (length_le_length_encList encTimestampedFact A.initConfig).trans
      (encPlanningScenario_initConfig_length_le A)
  rw [length_encList]
  have hsum : (S.map fun f => 2 * (encTimestampedFact f).length + 1).sum ≤
      S.length * (2 * ((K + 1) * (128 * B + 280)) + 1) := by
    clear hlen hsz hpred hts htoks hS_len
    induction S with
    | nil => simp
    | cons x xs ih =>
      have hx := hfact_le x List.mem_cons_self
      have hxs := ih fun y hy => hfact_le y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith
  exact hsum.trans (Nat.mul_le_mul_right _ hS_len)

/-- `ConfigBitBound` is preserved by `execTickList`. -/
theorem configBitBound_execTickList {A : PlanningScenario} {K steps ticks : ℕ}
    {S S' : List TimestampedFact}
    (hbd : ConfigBitBound A K steps ticks S) (htick : execTickList A.alphabet S = some S') :
    ConfigBitBound A K (steps + 1) (ticks + 1) S' := by
  rcases hbd with ⟨hlen, hsz, hpred, hts, htoks⟩
  obtain ⟨_, _, hlen', hfacts', _, _⟩ := execTickList_sound htick
  refine ⟨hlen'.trans hlen, fun f hf => ?_, fun f hf => ?_, fun f hf => ?_,
    fun f hf a ha tok htok => ?_⟩
  · obtain ⟨g, hg, hat, _⟩ := hfacts' f hf
    simpa [TimestampedFact.size_eq_atom_size, hat] using hsz g hg
  · obtain ⟨g, hg, hat, _⟩ := hfacts' f hf
    simpa [hat] using hpred g hg
  · obtain ⟨g, hg, _, htf⟩ := hfacts' f hf
    have htg := hts g hg
    rcases htf with h1 | h1 <;> omega
  · obtain ⟨g, hg, hat, _⟩ := hfacts' f hf
    have htg := htoks g hg a (hat ▸ ha) tok htok
    cases tok with
    | gconst gc =>
      refine ⟨htg.1, ?_⟩
      have hM : 0 ≤ (encPlanningScenario A).length := Nat.zero_le _
      rw [Nat.add_mul, Nat.one_mul]
      omega
    | const c => exact htg
    | app fn ar => exact htg

private theorem groundTerm_subterms_tokens_subset :
    ∀ (y : GroundTerm) {x : GroundTerm}, x ∈ y.subterms → ∀ tk ∈ x.tokens, tk ∈ y.tokens
  | .gconst g, x, hxy, tk, htk => by
    simp only [GroundTerm.subterms, List.mem_singleton] at hxy
    subst hxy; exact htk
  | .const c, x, hxy, tk, htk => by
    simp only [GroundTerm.subterms, List.mem_singleton] at hxy
    subst hxy; exact htk
  | .app fn args, x, hxy, tk, htk => by
    simp only [GroundTerm.subterms, GroundTerm.subtermsList_eq_flatMap, List.mem_cons,
      List.mem_flatMap] at hxy
    rcases hxy with rfl | ⟨d, hd, hxd⟩
    · exact htk
    · simp only [GroundTerm.tokens_app, List.mem_cons, List.mem_flatMap]
      have _hlt : d.size < (GroundTerm.app fn args).size := by
        simp only [GroundTerm.size_eq_length_tokens, GroundTerm.tokens_app, List.length_cons,
          List.length_flatMap]
        have hle : d.tokens.length ≤ (args.map fun u => u.tokens.length).sum := by
          clear hxd htk
          induction args with
          | nil => cases hd
          | cons e es ihe =>
            rcases List.mem_cons.mp hd with rfl | h'
            · simp
            · have := ihe h'; simp; omega
        omega
      exact Or.inr ⟨d, hd, groundTerm_subterms_tokens_subset d hxd tk htk⟩

/-- `ConfigBitBound` is preserved by `execInstCanon` for any rule `r` belonging to `A.systemRules`
or `A.updateRules` when `S` has global time `t ≤ t0 + ticks`. -/
theorem configBitBound_execInstCanon {A : PlanningScenario} {K steps ticks t0 t : ℕ}
    {r : InstantaneousRule} {S S' : List TimestampedFact} {foIdxs timeVals : List ℕ}
    (hr_mem : Rule.inst r ∈ A.systemRules ∨ r ∈ A.updateRules)
    (hr_bal : r.IsBalanced)
    (hr_wf : r.WellFormed A.alphabet)
    (hhas0 : Config.HasGlobalTime A.alphabet (A.initConfig : Config) t0)
    (hhas : Config.HasGlobalTime A.alphabet (S : Config) t)
    (hgt : t ≤ t0 + ticks)
    (hbd : ConfigBitBound A K steps ticks S)
    (hstep : execInstCanon K A.alphabet r S foIdxs timeVals = some S') :
    ConfigBitBound A K (steps + 1) ticks S' := by
  set M := (encPlanningScenario A).length
  rcases hbd with ⟨hlen, _, hpred, hts, htoks⟩
  have hr_len : (encInstantaneousRule r).length ≤ M := by
    rcases hr_mem with hsys | hupd
    · have hir : (encInstantaneousRule r).length ≤ (encRule (.inst r)).length := by
        change (encInstantaneousRule r).length ≤
          (encOption encInstantaneousRule (ruleToOption (.inst r))).length
        simp [ruleToOption_inst, encOption]
      exact hir.trans ((length_encList_elem_le encRule hsys).trans
        (encPlanningScenario_systemRules_length_le A))
    · exact (length_encList_elem_le encInstantaneousRule hupd).trans
        (encPlanningScenario_updateRules_length_le A)
  obtain ⟨hstep_c, hK'⟩ := execInstCanon_sound hstep
  have hstep_g : StepInst A.alphabet r (S : Config) (S' : Config) := stepInst_of_canon hstep_c
  have hlen' : S'.length = A.initConfig.length := by
    have hcard := step_card_eq_of_balanced (r := .inst r) hr_bal hstep_g
    simpa [Multiset.coe_card, hlen] using hcard
  have hnext_le : nextFreshIdx S ≤ nextFreshIdx A.initConfig + steps * M := by
    simp only [nextFreshIdx_eq_foldl]
    have hgc : ∀ g ∈ S.flatMap TimestampedFact.gconsts,
        g.idx + 1 ≤ nextFreshIdx A.initConfig + steps * M := by
      intro g hg
      obtain ⟨f, hf, hgf⟩ := List.mem_flatMap.mp hg
      obtain ⟨a, ha, hga⟩ := List.mem_flatMap.mp hgf
      obtain ⟨tok, htok, hteq⟩ := List.mem_filterMap.mp hga
      cases tok with
      | gconst g' =>
        injection hteq with hgg; subst hgg
        have hlt := (htoks f hf a ha (.gconst g') htok).2
        dsimp only [M]
        omega
      | const _ => cases hteq
      | app _ _ => cases hteq
    have hfold : ∀ (l : List GConst) (init : ℕ),
        init ≤ nextFreshIdx A.initConfig + steps * M →
        (∀ g ∈ l, g.idx + 1 ≤ nextFreshIdx A.initConfig + steps * M) →
        l.foldl (fun acc g => max acc (g.idx + 1)) init ≤
          nextFreshIdx A.initConfig + steps * M := by
      intro l
      induction l with
      | nil => intro init hi _; exact hi
      | cons g gs ih =>
        intro init hi hgs
        simp only [List.foldl_cons]
        exact ih _ (max_le hi (hgs g List.mem_cons_self))
          (fun x hx => hgs x (List.mem_cons_of_mem _ hx))
    exact hfold _ 0 (Nat.zero_le _) hgc
  rcases hstep_c with ⟨σ, ⟨hfo_m, _, _, _, hpre_le, _⟩, hS'_ms⟩
  have hmem_S' : ∀ f ∈ S', f ∈ S ∨
      f ∈ (r.postcondition A.alphabet).map (TimestampedFormula.subst (canonFreshSubst S r σ)) := by
    intro f hf
    have hf_ms : f ∈ (S' : Config) := Multiset.mem_coe.mpr hf
    rw [hS'_ms, Multiset.mem_add] at hf_ms
    rcases hf_ms with hl | hr_p
    · left; exact Multiset.mem_coe.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hl)
    · right; exact Multiset.mem_coe.mp hr_p
  have hgt_init_le : t0 ≤ (A.initConfig.map TimestampedFact.timestamp).foldl max 0 := by
    have hmem : Config.timeFact A.alphabet t0 ∈ A.initConfig := Multiset.mem_coe.mp hhas0.2
    exact le_foldl_max (List.mem_map_of_mem (f := TimestampedFact.timestamp) hmem)
  have hT_eq : σ.time r.globalTimeVar = t := by
    have htf_mem : (r.timeFormula A.alphabet).subst (canonFreshSubst S r σ) ∈ (S : Config) :=
      Multiset.mem_of_le hpre_le (Multiset.mem_coe.mpr (List.mem_map_of_mem List.mem_cons_self))
    have htf_eq := Config.eq_timeFact_of_hasGlobalTime hhas htf_mem rfl
    simpa [InstantaneousRule.timeFormula_eq_mk, TimestampedFormula.subst_eq_mk,
      canonFreshSubst_time,
      Config.timeFact_eq_mk] using congrArg TimestampedFact.timestamp htf_eq
  refine ⟨hlen', fun f hf => hK' f (Multiset.mem_coe.mpr hf), fun f hf => ?_, fun f hf => ?_,
    fun f hf a ha tok htok => ?_⟩
  · rcases hmem_S' f hf with hS_f | hpost_f
    · exact hpred f hS_f
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpost_f
      simp only [InstantaneousRule.postcondition_eq_cons_append, List.cons_append, List.mem_cons,
        List.mem_append] at hq
      rcases hq with rfl | hsc | hcr
      · exact (encPlanningAlphabet_timePred_length_le A.alphabet).trans
          (encPlanningScenario_alphabet_length_le A)
      · have hq_le := (length_encList_elem_le encTimestampedFormula hsc).trans
          ((encInstantaneousRule_sideCond_length_le r).trans hr_len)
        exact (encAtomicFormula_pred_length_le q.atom).trans
          ((encTimestampedFormula_atom_length_le q).trans hq_le)
      · have hq_le := (length_encList_elem_le encTimestampedFormula hcr).trans
          ((encInstantaneousRule_created_length_le r).trans hr_len)
        exact (encAtomicFormula_pred_length_le q.atom).trans
          ((encTimestampedFormula_atom_length_le q).trans hq_le)
  · rcases hmem_S' f hf with hS_f | hpost_f
    · exact hts f hS_f
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpost_f
      simp only [InstantaneousRule.postcondition_eq_cons_append, List.cons_append, List.mem_cons,
        List.mem_append] at hq
      rcases hq with rfl | hsc | hcr
      · simp only [InstantaneousRule.timeFormula_eq_mk, TimestampedFormula.subst_eq_mk,
        canonFreshSubst_time,
          Nat.add_zero, hT_eq]
        omega
      · have hq_pre : q ∈ r.precondition A.alphabet := by
          simp [InstantaneousRule.precondition_eq_cons_append, hsc]
        have hq_S : q.subst (canonFreshSubst S r σ) ∈ S :=
          Multiset.mem_coe.mp (Multiset.mem_of_le hpre_le
            (Multiset.mem_coe.mpr (List.mem_map_of_mem hq_pre)))
        exact hts _ hq_S
      · have hwf := hr_wf
        simp only [InstantaneousRule.wellFormed_iff_isWellFormedBool,
          InstantaneousRule.isWellFormedBool_eq_and,
          Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
        have htv := (hwf.1.1.2 q hcr).2
        simp only [TimestampedFormula.subst_eq_mk, canonFreshSubst_time, htv, hT_eq]
        have hoff_le : q.offset ≤
            ((A.systemRules.flatMap fun
                | .tick => []
                | .inst r => r.created.map TimestampedFormula.offset) ++
              (A.updateRules.flatMap fun r => r.created.map TimestampedFormula.offset)).foldl max
                0 := by
          apply le_foldl_max
          rcases hr_mem with hsys | hupd
          · exact List.mem_append_left _
              (List.mem_flatMap.mpr ⟨.inst r, hsys, List.mem_map_of_mem hcr⟩)
          · exact List.mem_append_right _
              (List.mem_flatMap.mpr ⟨r, hupd, List.mem_map_of_mem hcr⟩)
        omega
  · rcases hmem_S' f hf with hS_f | hpost_f
    · have htb := htoks f hS_f a ha tok htok
      cases tok with
      | gconst g =>
        refine ⟨htb.1, ?_⟩
        rw [Nat.add_mul, Nat.one_mul]; omega
      | const c => exact htb
      | app fn ar => exact htb
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpost_f
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      rw [GroundTerm.tokens_subst] at htok
      obtain ⟨ttok, httok, hmem_tok⟩ := List.mem_flatMap.mp htok
      have hq_le : (encTimestampedFormula q).length ≤ M := by
        simp only [InstantaneousRule.postcondition_eq_cons_append, List.cons_append, List.mem_cons,
          List.mem_append] at hq
        rcases hq with rfl | hsc | hcr
        · simp [InstantaneousRule.timeFormula_eq_mk] at ht
        · exact (length_encList_elem_le encTimestampedFormula hsc).trans
            ((encInstantaneousRule_sideCond_length_le r).trans hr_len)
        · exact (length_encList_elem_le encTimestampedFormula hcr).trans
            ((encInstantaneousRule_created_length_le r).trans hr_len)
      have ht_le : (encTerm t).length ≤ M :=
        (length_encList_elem_le encTerm ht).trans
          ((encAtomicFormula_args_length_le q.atom).trans
            ((encTimestampedFormula_atom_length_le q).trans hq_le))
      have httok_bd := length_encNat_le_of_mem_termTokens ht_le httok
      cases ttok with
      | var v =>
        simp only [canonFreshSubst_fo] at hmem_tok
        split_ifs at hmem_tok with hfr
        · simp only [GroundTerm.tokens_gconst, List.mem_singleton] at hmem_tok
          subst hmem_tok
          refine ⟨httok_bd, ?_⟩
          have hfr_mem : v ∈ r.freshFoVars := List.contains_iff_mem.mp hfr
          have hidx_lt : r.freshFoVars.idxOf v < r.freshFoVars.length :=
            List.idxOf_lt_length_iff.mpr hfr_mem
          have hfr_len_le : r.freshFoVars.length ≤ M := by
            have h1 : r.freshFoVars.length ≤ r.postFoVars.length := List.length_filter_le ..
            have h2 : r.postFoVars.length ≤
                ((r.sideCond ++ r.created).flatMap fun f => f.atom.foVars).length :=
              List.Sublist.length_le (List.pwFilter_sublist _)
            have h3 : ∀ l : List TimestampedFormula,
                (l.flatMap fun f => f.atom.foVars).length ≤
                  (encList encTimestampedFormula l).length := by
              intro l
              induction l with
              | nil => simp
              | cons u us ihu =>
                have hu : u.atom.foVars.length ≤ (encTimestampedFormula u).length := by
                  have hargs_v : ∀ ts : List Term,
                      (ts.flatMap Term.foVars).length ≤ (encList encTerm ts).length := by
                    intro ts
                    induction ts with
                    | nil => simp
                    | cons t0 ts0 iht0 =>
                      have ht0 : t0.foVars.length ≤ (encTerm t0).length := by
                        have hfm : t0.foVars.length ≤ t0.tokens.length :=
                          List.length_filterMap_le ..
                        exact hfm.trans (length_le_length_encList encTermToken t0.tokens)
                      simp only [List.flatMap_cons, List.length_append, encList_cons, length_frame]
                      omega
                  exact (hargs_v u.atom.args).trans
                    ((encAtomicFormula_args_length_le u.atom).trans
                      (encTimestampedFormula_atom_length_le u))
                simp only [List.flatMap_cons, List.length_append, encList_cons, length_frame]
                omega
            have hsc_cr :
                ((r.sideCond ++ r.created).flatMap fun f => f.atom.foVars).length ≤
                (encInstantaneousRule r).length := by
              have h4 := h3 r.sideCond
              have h5 := h3 r.created
              simp only [List.flatMap_append, List.length_append]
              have hlen_ir :
                  (encList encTimestampedFormula r.sideCond).length +
                  (encList encTimestampedFormula r.created).length ≤
                  (encInstantaneousRule r).length := by
                simp only [encInstantaneousRule_apply, encInstantaneousRuleFields, length_encPair]
                omega
              omega
            exact h1.trans (h2.trans (hsc_cr.trans hr_len))
          dsimp only [M] at hnext_le ⊢
          rw [Nat.add_mul, Nat.one_mul]
          omega
        · have hv_post : v ∈ r.postFoVars := by
            simp only [InstantaneousRule.postcondition_eq_cons_append, List.cons_append,
              List.mem_cons,
              List.mem_append] at hq
            have hv_t : v ∈ t.foVars := List.mem_filterMap.mpr ⟨.var v, httok, rfl⟩
            have hv_q : v ∈ q.atom.foVars := List.mem_flatMap.mpr ⟨t, ht, hv_t⟩
            rcases hq with rfl | hsc | hcr
            · simp [InstantaneousRule.timeFormula_eq_mk] at ht
            · exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨q, List.mem_append_left _ hsc, hv_q⟩)
            · exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨q, List.mem_append_right _ hcr, hv_q⟩)
          have hv_pre : v ∈ r.preFoVars := by
            by_contra hnot
            exact hfr (List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hv_post, by simp [hnot]⟩))
          have hsub_S : σ.fo v ∈ configSubterms S := by
            obtain ⟨f0, hf0_S, hsub_f0⟩ := (hfo_m v hv_pre).1
            have hnot_mem : v ∉ r.freshFoVars := fun hm => hfr (List.contains_iff_mem.mpr hm)
            have hfeq : (canonFreshSubst S r σ).fo v = σ.fo v := by
              simp [canonFreshSubst_fo, hnot_mem]
            rw [hfeq] at hsub_f0
            exact List.mem_flatMap.mpr ⟨f0, Multiset.mem_coe.mp hf0_S, hsub_f0⟩
          obtain ⟨f0, hf0_S, hf0_sub⟩ := List.mem_flatMap.mp hsub_S
          obtain ⟨a0, ha0, hsub_a0⟩ := List.mem_flatMap.mp hf0_sub
          have htok_a0 : tok ∈ a0.tokens :=
            groundTerm_subterms_tokens_subset a0 hsub_a0 tok hmem_tok
          have htb := htoks f0 hf0_S a0 ha0 tok htok_a0
          cases tok with
          | gconst g =>
            refine ⟨htb.1, ?_⟩
            rw [Nat.add_mul, Nat.one_mul]; omega
          | const c => exact htb
          | app fn ar => exact htb
      | const c =>
        simp only [List.mem_singleton] at hmem_tok
        subst hmem_tok
        exact httok_bd
      | app fn ar =>
        simp only [List.mem_singleton] at hmem_tok
        subst hmem_tok
        exact httok_bd

end Papers.arxiv_2401_05585
