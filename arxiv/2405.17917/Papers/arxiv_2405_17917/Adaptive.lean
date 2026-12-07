module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waqar Mirza, Nikhil Karamchandani, Niranjan
   Balachandran, "Cascaded Group Testing", arXiv:2405.17917 (v2),
   https://arxiv.org/abs/2405.17917. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17917.Basic

/-!
# Cascaded Group Testing: Adaptive Setting

Formalization of the adaptive cascaded group testing regime from Section 3 (`Sec:Ad`) of
Mirza, Karamchandani, and Balachandran, *Cascaded Group Testing* (`arXiv:2405.17917v2`).

## Main declarations

- `AdaptiveStrategy`: deterministic adaptive testing strategy with budget `T` tests, choosing each
  test from the outcomes of prior tests (`nextTest`) and producing an estimated defective subset
  (`estimate`).
- `AdaptiveStrategy.transcript` and `AdaptiveStrategy.run`: sequential execution of an adaptive
  strategy on a defective set `S` and the resulting estimated defective set.
- `AdaptiveStrategy.IsFeasible`: `(V, K)`-feasibility of an adaptive strategy.
- `adaptiveRecoverStrategy`: greedy adaptive recovery strategy on `[Fintype V] [DecidableEq V]`
  that tests `V \ \hat{K}` at each step and adds any detected defective item to `\hat{K}`.
- `adaptive_upper_bound`: recovery guarantee showing `(adaptiveRecoverStrategy V K).run S = S`
  for every `S : Finset V` with `S.card ≤ K`.
- `adaptive_lower_bound`: optimality lower bound showing that whenever `T < K` and
  `K ≤ Fintype.card V`, no `strat : AdaptiveStrategy V T` can recover every subset of size at most
  `K`.

## Source correspondence

- `Sec:Ad` (Section 3): `AdaptiveStrategy`, `AdaptiveStrategy.transcript`, `AdaptiveStrategy.run`,
  `adaptiveRecoverStrategy`, `adaptive_upper_bound`, `adaptive_lower_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2405_17917

/-- A deterministic adaptive cascaded testing strategy on universe `V` with budget `T` tests:
at step `k`, `nextTest k` selects a cascaded test from the outcomes of the preceding `k` tests,
and `estimate` maps the `T`-tuple of test outcomes to an estimated defective set. -/
structure AdaptiveStrategy (V : Type*) (T : ℕ) where
  /-- Choice of the `k`-th cascaded test given the outcomes of the preceding `k` tests. -/
  nextTest : ∀ k : Fin T, (Fin k → Option V) → CascadedTest V
  /-- Final estimator mapping the `T`-tuple of test outcomes to a candidate defective set. -/
  estimate : (Fin T → Option V) → Finset V

namespace AdaptiveStrategy

variable {V : Type*} {T : ℕ}

/-- Prefix of length `m ≤ T` of the sequential test transcript produced by `strat` on defective
subset `S`. -/
def prefixTranscript [DecidableEq V] (strat : AdaptiveStrategy V T) (S : Finset V) :
    ∀ m : ℕ, m ≤ T → (Fin m → Option V)
  | 0, _ => Fin.elim0
  | m + 1, hm =>
    let prev := strat.prefixTranscript S m (Nat.le_of_succ_le hm)
    Fin.lastCases ((strat.nextTest ⟨m, hm⟩ prev).outcome S) prev

@[simp]
theorem prefixTranscript_zero [DecidableEq V] (strat : AdaptiveStrategy V T) (S : Finset V)
    (h0 : 0 ≤ T) : strat.prefixTranscript S 0 h0 = Fin.elim0 :=
  rfl

@[simp]
theorem prefixTranscript_succ_last [DecidableEq V] (strat : AdaptiveStrategy V T) (S : Finset V)
    {m : ℕ} (hm : m + 1 ≤ T) :
    strat.prefixTranscript S (m + 1) hm (Fin.last m) =
      (strat.nextTest ⟨m, hm⟩ (strat.prefixTranscript S m (Nat.le_of_succ_le hm))).outcome S := by
  simp [prefixTranscript]

@[simp]
theorem prefixTranscript_succ_castSucc [DecidableEq V] (strat : AdaptiveStrategy V T)
    (S : Finset V) {m : ℕ} (hm : m + 1 ≤ T) (j : Fin m) :
    strat.prefixTranscript S (m + 1) hm j.castSucc =
      strat.prefixTranscript S m (Nat.le_of_succ_le hm) j := by
  simp [prefixTranscript]

/-- Full `T`-test transcript of outcomes produced when executing `strat` on defective set `S`. -/
def transcript [DecidableEq V] (strat : AdaptiveStrategy V T) (S : Finset V) :
    Fin T → Option V :=
  strat.prefixTranscript S T le_rfl

theorem transcript_def [DecidableEq V] (strat : AdaptiveStrategy V T) (S : Finset V) :
    strat.transcript S = strat.prefixTranscript S T le_rfl :=
  rfl

private lemma prefixTranscript_congr [DecidableEq V] (strat : AdaptiveStrategy V T)
    (S : Finset V) :
    ∀ {m n : ℕ} (hm : m ≤ T) (hn : n ≤ T) (hmn : m ≤ n) (j : Fin m),
      strat.prefixTranscript S n hn ⟨j, Nat.lt_of_lt_of_le j.isLt hmn⟩ =
        strat.prefixTranscript S m hm j
  | m, 0, hm, _, hmn, j => by
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm0
    exact Fin.elim0 j
  | m, n + 1, hm, hn, hmn, j => by
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hcast : (⟨j, Nat.lt_of_lt_of_le j.isLt hmn⟩ : Fin (n + 1)) =
          (⟨j, Nat.lt_of_lt_of_le j.isLt hmn'⟩ : Fin n).castSucc := rfl
      rw [hcast, prefixTranscript_succ_castSucc]
      exact prefixTranscript_congr strat S hm (Nat.le_of_succ_le hn) hmn' j

theorem prefixTranscript_eq_transcript [DecidableEq V] (strat : AdaptiveStrategy V T)
    (S : Finset V) {m : ℕ} (hm : m ≤ T) (j : Fin m) :
    strat.prefixTranscript S m hm j =
      strat.transcript S ⟨j, Nat.lt_of_lt_of_le j.isLt hm⟩ :=
  (prefixTranscript_congr strat S hm le_rfl hm j).symm

theorem transcript_apply [DecidableEq V] (strat : AdaptiveStrategy V T) (S : Finset V)
    (k : Fin T) :
    strat.transcript S k =
      (strat.nextTest k
        (fun j : Fin k ↦ strat.transcript S ⟨j, Nat.lt_trans j.isLt k.isLt⟩)).outcome S := by
  have h1 : strat.transcript S k =
      strat.prefixTranscript S (k.1 + 1) (Nat.succ_le_of_lt k.isLt) (Fin.last k.1) := by
    rw [transcript_def, ← prefixTranscript_congr strat S (Nat.succ_le_of_lt k.isLt) le_rfl
      (Nat.succ_le_of_lt k.isLt) (Fin.last k.1)]
    rfl
  rw [h1, prefixTranscript_succ_last]
  congr 2
  funext j
  exact prefixTranscript_eq_transcript strat S (Nat.le_of_lt k.isLt) j

theorem transcript_eq_of_outcome_eq [DecidableEq V] (strat : AdaptiveStrategy V T)
    {S₁ S₂ : Finset V}
    (hstep : ∀ k : Fin T,
      (∀ j : Fin k, strat.transcript S₁ ⟨j, Nat.lt_trans j.isLt k.isLt⟩ =
        strat.transcript S₂ ⟨j, Nat.lt_trans j.isLt k.isLt⟩) →
      (strat.nextTest k
        (fun j : Fin k ↦ strat.transcript S₁ ⟨j, Nat.lt_trans j.isLt k.isLt⟩)).outcome S₁ =
      (strat.nextTest k
        (fun j : Fin k ↦ strat.transcript S₁ ⟨j, Nat.lt_trans j.isLt k.isLt⟩)).outcome S₂) :
    strat.transcript S₁ = strat.transcript S₂ := by
  funext k
  induction hk : k.1 using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    have hprev : ∀ j : Fin k, strat.transcript S₁ ⟨j, Nat.lt_trans j.isLt k.isLt⟩ =
        strat.transcript S₂ ⟨j, Nat.lt_trans j.isLt k.isLt⟩ := by
      intro j
      exact ih j.1 (hk ▸ j.isLt) ⟨j, Nat.lt_trans j.isLt k.isLt⟩ rfl
    rw [transcript_apply, transcript_apply, hstep k hprev]
    congr 2
    funext j
    exact hprev j

/-- Estimated defective set output by `strat` when run on defective set `S`. -/
def run [DecidableEq V] (strat : AdaptiveStrategy V T) (S : Finset V) : Finset V :=
  strat.estimate (strat.transcript S)

theorem run_def [DecidableEq V] (strat : AdaptiveStrategy V T) (S : Finset V) :
    strat.run S = strat.estimate (strat.transcript S) :=
  rfl

/-- An adaptive strategy `strat` is `(V, K)`-feasible if it recovers every subset `S ⊆ V` of
cardinality at most `K`. -/
def IsFeasible [DecidableEq V] (K : ℕ) (strat : AdaptiveStrategy V T) : Prop :=
  ∀ S : Finset V, S.card ≤ K → strat.run S = S

theorem isFeasible_def [DecidableEq V] (K : ℕ) (strat : AdaptiveStrategy V T) :
    strat.IsFeasible K ↔ ∀ S : Finset V, S.card ≤ K → strat.run S = S :=
  Iff.rfl

end AdaptiveStrategy

/-- Cascaded test containing all items in `V \ Khat` ordered according to `Finset.univ.toList`. -/
noncomputable def complementTest (V : Type*) [Fintype V] [DecidableEq V] (Khat : Finset V) :
    CascadedTest V where
  items := Finset.univ.toList.filter (· ∉ Khat)
  nodup := (Finset.nodup_toList Finset.univ).filter _

@[simp]
theorem mem_complementTest (V : Type*) [Fintype V] [DecidableEq V] (Khat : Finset V) (x : V) :
    x ∈ complementTest V Khat ↔ x ∉ Khat := by
  simp [complementTest, CascadedTest.mem_iff_mem_items]

theorem outcome_complementTest_eq_none_imp_subset {V : Type*} [Fintype V] [DecidableEq V]
    {Khat S : Finset V} (h : (complementTest V Khat).outcome S = none) : S ⊆ Khat := by
  intro x hxS
  by_contra hxK
  have hxt : x ∈ complementTest V Khat := (mem_complementTest V Khat x).mpr hxK
  exact (CascadedTest.outcome_eq_none_iff _ _).mp h x hxt hxS

theorem outcome_complementTest_eq_some_imp {V : Type*} [Fintype V] [DecidableEq V]
    {Khat S : Finset V} {v : V} (h : (complementTest V Khat).outcome S = some v) :
    v ∈ S ∧ v ∉ Khat := by
  obtain ⟨hvt, hvS⟩ := CascadedTest.mem_of_outcome_eq_some h
  exact ⟨hvS, (mem_complementTest V Khat v).mp hvt⟩

/-- Defective items `\hat{K}` accumulated from a partial transcript `hist : Fin k → Option V`. -/
def recoveredOfHistory {V : Type*} [DecidableEq V] : ∀ {k : ℕ}, (Fin k → Option V) → Finset V
  | 0, _ => ∅
  | k + 1, hist =>
    let prev := recoveredOfHistory (fun j : Fin k ↦ hist j.castSucc)
    match hist (Fin.last k) with
    | none => prev
    | some v => insert v prev

@[simp]
theorem recoveredOfHistory_zero {V : Type*} [DecidableEq V] (hist : Fin 0 → Option V) :
    recoveredOfHistory hist = ∅ :=
  rfl

@[simp]
theorem recoveredOfHistory_succ {V : Type*} [DecidableEq V] {k : ℕ}
    (hist : Fin (k + 1) → Option V) :
    recoveredOfHistory hist =
      match hist (Fin.last k) with
      | none => recoveredOfHistory (fun j : Fin k ↦ hist j.castSucc)
      | some v => insert v (recoveredOfHistory (fun j : Fin k ↦ hist j.castSucc)) :=
  rfl

/-- The greedy adaptive recovery strategy from Section 3 (`Sec:Ad`): at step `k`, if a previous
test already returned `none` (`0`), run the empty test; otherwise test `V \ \hat{K}` ordered via
`Finset.univ.toList` and add any returned defective item to `\hat{K}`. After `K` tests, return
`\hat{K}`. -/
noncomputable def adaptiveRecoverStrategy (V : Type*) [Fintype V] [DecidableEq V] (K : ℕ) :
    AdaptiveStrategy V K where
  nextTest _ hist :=
    if ∃ j, hist j = none then
      ⟨[], List.nodup_nil⟩
    else
      complementTest V (recoveredOfHistory hist)
  estimate hist := recoveredOfHistory hist

private lemma recoveredOfHistory_prefix_spec {V : Type*} [Fintype V] [DecidableEq V]
    (K : ℕ) (S : Finset V) :
    ∀ (m : ℕ) (hm : m ≤ K),
      let hist := (adaptiveRecoverStrategy V K).prefixTranscript S m hm
      let Khat := recoveredOfHistory hist
      Khat ⊆ S ∧ (Khat = S ∨ (Khat.card = m ∧ ∀ j : Fin m, hist j ≠ none))
  | 0, _ => by
    simp only [AdaptiveStrategy.prefixTranscript_zero, recoveredOfHistory_zero,
      Finset.empty_subset, Finset.card_empty, true_and]
    exact Or.inr fun (j : Fin 0) ↦ False.elim (Nat.not_lt_zero j.1 j.2)
  | m + 1, hm => by
    have hm' : m ≤ K := Nat.le_of_succ_le hm
    obtain ⟨hsub, hcase⟩ := recoveredOfHistory_prefix_spec K S m hm'
    set prevHist := (adaptiveRecoverStrategy V K).prefixTranscript S m hm'
    set prevK := recoveredOfHistory prevHist
    have hrestrict : (fun j : Fin m ↦
        (adaptiveRecoverStrategy V K).prefixTranscript S (m + 1) hm j.castSucc) = prevHist := by
      funext j
      exact AdaptiveStrategy.prefixTranscript_succ_castSucc _ S hm j
    have hlast : (adaptiveRecoverStrategy V K).prefixTranscript S (m + 1) hm (Fin.last m) =
        ((adaptiveRecoverStrategy V K).nextTest ⟨m, hm⟩ prevHist).outcome S :=
      AdaptiveStrategy.prefixTranscript_succ_last _ S hm
    rcases hcase with heq | ⟨hcard, hnone⟩
    · have hout : ((adaptiveRecoverStrategy V K).nextTest ⟨m, hm⟩ prevHist).outcome S = none := by
        dsimp only [adaptiveRecoverStrategy]
        split_ifs with hex
        · simp [CascadedTest.outcome_def]
        · rw [CascadedTest.outcome_eq_none_iff]
          intro x hxt hxS
          exact ((mem_complementTest V prevK x).mp hxt) (heq ▸ hxS)
      simp only [recoveredOfHistory_succ, hrestrict, hlast, hout]
      exact ⟨hsub, Or.inl heq⟩
    · have htest : (adaptiveRecoverStrategy V K).nextTest ⟨m, hm⟩ prevHist =
          complementTest V prevK := by
        dsimp only [adaptiveRecoverStrategy]
        split_ifs with hex
        · rcases hex with ⟨j, hj⟩
          exact absurd hj (hnone j)
        · rfl
      rw [htest] at hlast
      cases hout : (complementTest V prevK).outcome S with
      | none =>
        have hSsub : S ⊆ prevK := outcome_complementTest_eq_none_imp_subset hout
        have heq : prevK = S := Finset.Subset.antisymm hsub hSsub
        simp only [recoveredOfHistory_succ, hrestrict, hlast, hout]
        exact ⟨hsub, Or.inl heq⟩
      | some v =>
        obtain ⟨hvS, hvK⟩ := outcome_complementTest_eq_some_imp hout
        simp only [recoveredOfHistory_succ, hrestrict, hlast, hout]
        refine ⟨Finset.insert_subset hvS hsub, Or.inr ⟨?_, ?_⟩⟩
        · rw [Finset.card_insert_of_notMem hvK, hcard]
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · simp [hlast, hout]
          · intro i
            rw [AdaptiveStrategy.prefixTranscript_succ_castSucc]
            exact hnone i

/-- Adaptive achievability bound (Section 3, `Sec:Ad`): the greedy adaptive strategy recovers
every defective set `S ⊆ V` of cardinality at most `K` in `K` cascaded tests. -/
theorem adaptive_upper_bound (V : Type*) [Fintype V] [DecidableEq V] (K : ℕ) (S : Finset V)
    (hSK : S.card ≤ K) : (adaptiveRecoverStrategy V K).run S = S := by
  obtain ⟨hsub, hcase⟩ := recoveredOfHistory_prefix_spec K S K le_rfl
  change recoveredOfHistory ((adaptiveRecoverStrategy V K).transcript S) = S
  rcases hcase with heq | ⟨hcard, _⟩
  · rw [AdaptiveStrategy.transcript_def]
    exact heq
  · have hcard' :
        S.card ≤ (recoveredOfHistory ((adaptiveRecoverStrategy V K).transcript S)).card := by
      rw [AdaptiveStrategy.transcript_def, hcard]
      exact hSK
    exact Finset.eq_of_subset_of_card_le hsub hcard'

/-- Corollary of `adaptive_upper_bound`: `adaptiveRecoverStrategy V K` is `(V, K)`-feasible. -/
theorem adaptiveRecoverStrategy_isFeasible (V : Type*) [Fintype V] [DecidableEq V] (K : ℕ) :
    (adaptiveRecoverStrategy V K).IsFeasible K :=
  fun S hSK ↦ adaptive_upper_bound V K S hSK

private lemma exists_adversary_core {V : Type*} [DecidableEq V] {T : ℕ}
    (strat : AdaptiveStrategy V T) :
    ∀ (m : ℕ) (hm : m ≤ T), ∃ D : Finset V, D.card ≤ m ∧
      ∀ S : Finset V, D ⊆ S →
        strat.prefixTranscript S m hm = strat.prefixTranscript D m hm
  | 0, _ => ⟨∅, by simp, fun _ _ ↦ rfl⟩
  | m + 1, hm => by
    have hm' : m ≤ T := Nat.le_of_succ_le hm
    obtain ⟨D, hDcard, hDpref⟩ := exists_adversary_core strat m hm'
    let t := strat.nextTest ⟨m, hm⟩ (strat.prefixTranscript D m hm')
    cases hhead : t.head? with
    | none =>
      refine ⟨D, Nat.le_succ_of_le hDcard, fun S hDS ↦ ?_⟩
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp only [AdaptiveStrategy.prefixTranscript_succ_last, hDpref S hDS]
        change t.outcome S = t.outcome D
        have hnil : t.items = [] := CascadedTest.head?_eq_none_iff.mp hhead
        simp [CascadedTest.outcome_def, hnil]
      · intro i
        simp only [AdaptiveStrategy.prefixTranscript_succ_castSucc]
        exact congrFun (hDpref S hDS) i
    | some v =>
      refine ⟨insert v D, ?_, fun S hDS ↦ ?_⟩
      · exact le_trans (Finset.card_insert_le v D) (Nat.succ_le_succ hDcard)
      · have hvD : v ∈ insert v D := Finset.mem_insert_self v D
        have hvS : v ∈ S := hDS hvD
        have hsubD : D ⊆ insert v D := Finset.subset_insert v D
        have hsubS : D ⊆ S := Finset.Subset.trans hsubD hDS
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp only [AdaptiveStrategy.prefixTranscript_succ_last, hDpref S hsubS,
            hDpref (insert v D) hsubD]
          rw [CascadedTest.outcome_of_head?_eq_some hhead hvS,
            CascadedTest.outcome_of_head?_eq_some hhead hvD]
        · intro i
          simp only [AdaptiveStrategy.prefixTranscript_succ_castSucc]
          rw [congrFun (hDpref S hsubS) i, congrFun (hDpref (insert v D) hsubD) i]

/-- Information-theoretic adaptive lower bound (Section 3, `Sec:Ad`): if `T < K ≤ |V|`, no
adaptive testing strategy with `T` tests can recover every subset of `V` of size at most `K`. -/
theorem adaptive_lower_bound (V : Type*) [Fintype V] [DecidableEq V] (K T : ℕ)
    (hTK : T < K) (hKV : K ≤ Fintype.card V) (strat : AdaptiveStrategy V T) :
    ¬ ∀ S : Finset V, S.card ≤ K → strat.run S = S := by
  intro hrec
  obtain ⟨D, hDcard, hDtrans⟩ := exists_adversary_core strat T le_rfl
  have hDlt : D.card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt hDcard (lt_of_lt_of_le hTK hKV)
  have hnonempty : (Finset.univ \ D).Nonempty := Finset.sdiff_nonempty.mpr (by
    intro huniv
    exact Nat.not_lt_of_le (Finset.card_le_card huniv) hDlt)
  obtain ⟨w, hw⟩ := hnonempty
  have hwD : w ∉ D := (Finset.mem_sdiff.mp hw).2
  let S₁ : Finset V := D
  let S₂ : Finset V := insert w D
  have hS₁K : S₁.card ≤ K := le_trans hDcard (Nat.le_of_lt hTK)
  have hS₂K : S₂.card ≤ K := by
    rw [Finset.card_insert_of_notMem hwD]
    exact le_trans (Nat.succ_le_succ hDcard) hTK
  have htr : strat.transcript S₁ = strat.transcript S₂ := by
    rw [AdaptiveStrategy.transcript_def, AdaptiveStrategy.transcript_def,
      hDtrans S₁ subset_rfl, hDtrans S₂ (Finset.subset_insert w D)]
  have heq : S₁ = S₂ := by
    rw [← hrec S₁ hS₁K, ← hrec S₂ hS₂K, AdaptiveStrategy.run_def, AdaptiveStrategy.run_def, htr]
  have hwS₁ : w ∈ S₁ := heq ▸ Finset.mem_insert_self w D
  exact hwD hwS₁

/-- Corollary of `adaptive_lower_bound`: no `(V, K)`-feasible adaptive strategy exists with fewer
than `K` tests when `K ≤ |V|`. -/
theorem not_isFeasible_of_lt (V : Type*) [Fintype V] [DecidableEq V] (K T : ℕ)
    (hTK : T < K) (hKV : K ≤ Fintype.card V) (strat : AdaptiveStrategy V T) :
    ¬ strat.IsFeasible K :=
  adaptive_lower_bound V K T hTK hKV strat

end Papers.arxiv_2405_17917
