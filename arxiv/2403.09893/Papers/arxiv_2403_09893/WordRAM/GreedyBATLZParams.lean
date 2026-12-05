module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Lipták, Francesco Masillo,
   Gonzalo Navarro, "BAT-LZ Out of Hell", arXiv:2403.09893, https://arxiv.org/abs/2403.09893.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09893.Observation
public import Papers.arxiv_2403_09893.WordRAM.SuffixArray
public import Papers.arxiv_2403_09893.WordRAM.SARefine
public import Papers.arxiv_2403_09893.WordRAM.GeomFastBuild
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb

import CslibFrontier.Tactic.Realize

/-!
# Polymorphic Word-RAM Greedy BAT-LZ Parsing Engine (`arXiv:2403.09893`, §4)

This module defines the shared Word-RAM input/output list encodings, Wavelet Matrix parameter
computation (`computeWMParamsProg`), partial `D`-array invariant helpers (`partialD`), and a flat
single-loop Greedy BAT-LZ state machine (`greedyLoopProg`) polymorphic over any dynamic 5-sided
geometric oracle `(queryP, updateP)` (instantiated by both the `O(n)`-space `Geom1` structure and
the `O(n log n)`-space `Geom2` structure in `GreedyBATLZ.lean`).

## Main definitions

* `encodeBATLZInput`, `encodePhrases`: Word-RAM list encodings of `(c, T)` and phrase sequences.
* `WMParams`, `computeWMParamsProg`, `ComputeWMParamsSafe`: `O(log n)`-step computation of
  `(wmLevels n, 2 ^ wmLevels n, wmHalfBits L, 2 ^ h, n / L + 1)`.
* `partialD`: partially updated `D`-array function during an incremental `mode = 2` sweep.
* `GreedyEnv`, `GreedyState`, `greedyMode0Prep`, `greedyEmitStep`, `greedyMode1Step`,
  `greedyMode0Step`, `greedyMode2Step`, `greedyStepProg`, `greedyLoopProg`: flat single-loop
  Greedy BAT-LZ parser (`≤ 4 * n` iterations).

## Main results

* `computeWMParamsProg_realizes`, `computeWMParamsProg_spec`: Word-RAM realization and exactness
  of Wavelet Matrix parameter computation.
* `greedyMode0Prep_realizes`, `greedyEmitStep_realizes`, `greedyMode1Step_realizes`: shared
  realization certificates for the geometry-independent sub-steps.
* `greedyLoopProg_spec`: unified correctness and `O(n * (L + max qCost uCost))` memory-operation
  bound producing `ps` with `IsGreedyBATLZParse c T ps` and `outputList` equal to
  `encodePhrases ps`.
-/

public section

namespace Papers.arxiv_2403_09893

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ## Word-RAM Input and Output Encodings -/

/-- Word-RAM input tape encoding of `(c, T)`: `[c, T.length] ++ T`. Under `Memory.State.init`,
`mem 0 = T.length + 2`, `mem 1 = c`, `mem 2 = T.length`, and `mem (3 + i) = T[i]`. -/
@[expose] def encodeBATLZInput (c : ℕ) (T : List ℕ) : List ℕ :=
  [c, T.length] ++ T

/-- Length of `encodeBATLZInput c T` equals `T.length + 2`. -/
theorem length_encodeBATLZInput (c : ℕ) (T : List ℕ) :
    (encodeBATLZInput c T).length = T.length + 2 := by
  simp [encodeBATLZInput]

/-- `c` is the first word of `encodeBATLZInput c T`. -/
theorem mem_encodeBATLZInput_c (c : ℕ) (T : List ℕ) : c ∈ encodeBATLZInput c T := by
  simp [encodeBATLZInput]

/-- Every element of `T` belongs to `encodeBATLZInput c T`. -/
theorem mem_encodeBATLZInput_of_mem {c : ℕ} {T : List ℕ} {x : ℕ} (hx : x ∈ T) :
    x ∈ encodeBATLZInput c T := by
  simp [encodeBATLZInput, hx]

/-- Flat Word-RAM output list encoding of a BAT-LZ parse: each phrase `(source, copyLen, char)`
occupies 3 consecutive words. -/
@[expose] def encodePhrases (ps : List (Phrase ℕ)) : List ℕ :=
  ps.flatMap fun p => [p.source, p.copyLen, p.char]

/-- Encoding the empty phrase list yields `[]`. -/
theorem encodePhrases_nil : encodePhrases ([] : List (Phrase ℕ)) = [] := rfl

/-- Length of `encodePhrases ps` equals `3 * ps.length`. -/
@[simp] theorem length_encodePhrases (ps : List (Phrase ℕ)) :
    (encodePhrases ps).length = 3 * ps.length := by
  induction ps with
  | nil => simp [encodePhrases]
  | cons p ps ih =>
    simp only [encodePhrases, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- `encodePhrases` distributes over list append. -/
theorem encodePhrases_append (ps₁ ps₂ : List (Phrase ℕ)) :
    encodePhrases (ps₁ ++ ps₂) = encodePhrases ps₁ ++ encodePhrases ps₂ := by
  simp [encodePhrases]

/-- Elementwise characterization of `encodePhrases ps`. -/
theorem getElem_encodePhrases (ps : List (Phrase ℕ)) {k : ℕ} (hk : k < ps.length) :
    (encodePhrases ps)[3 * k]'(by simp; omega) = ps[k].source ∧
    (encodePhrases ps)[3 * k + 1]'(by simp; omega) = ps[k].copyLen ∧
    (encodePhrases ps)[3 * k + 2]'(by simp; omega) = ps[k].char := by
  induction ps generalizing k with
  | nil => cases hk
  | cons p ps ih =>
    cases k with
    | zero => simp [encodePhrases]
    | succ k =>
      have hk' : k < ps.length := by simp at hk; omega
      obtain ⟨h0, h1, h2⟩ := ih hk'
      simp only [encodePhrases, List.flatMap_cons] at h0 h1 h2 ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [List.getElem_append_right (by simp)]; simpa [Nat.mul_succ] using h0
      · rw [List.getElem_append_right (by simp; omega)]; simpa [Nat.mul_succ] using h1
      · rw [List.getElem_append_right (by simp; omega)]; simpa [Nat.mul_succ] using h2

/-- Initial memory layout of `Memory.State.init (encodeBATLZInput c T)`. -/
theorem mem_init_encodeBATLZInput (c : ℕ) (T : List ℕ) :
    let s₀ := Memory.State.init (encodeBATLZInput c T)
    s₀.frontier = T.length + 3 ∧
    s₀.mem 1 = c ∧
    s₀.mem 2 = T.length ∧
    memSlice s₀.mem 3 T.length = T := by
  refine ⟨by simp [Memory.State.init, encodeBATLZInput], rfl, rfl, ?_⟩
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [getElem_memSlice]
  simp only [Memory.State.init, encodeBATLZInput]
  have h1 : 3 + i = (i + 2) + 1 := by omega
  rw [h1]
  have hlt : i < T.length := by simpa using hi
  simp [List.getD_eq_getElem?_getD, hlt]

/-- If `mem bOut = 3 * ps.length` and each phrase `ps[k]` is stored at `bOut + 1 + 3 * k .. +2`,
then `outputList mem bOut = encodePhrases ps`. -/
theorem outputList_eq_encodePhrases {mem : ℕ → ℕ} {bOut : ℕ} {ps : List (Phrase ℕ)}
    (hlen : mem bOut = 3 * ps.length)
    (hentries : ∀ k (hk : k < ps.length),
      mem (bOut + 1 + 3 * k) = ps[k].source ∧
      mem (bOut + 1 + 3 * k + 1) = ps[k].copyLen ∧
      mem (bOut + 1 + 3 * k + 2) = ps[k].char) :
    outputList mem bOut = encodePhrases ps := by
  refine List.ext_getElem (by simp [hlen]) fun idx hidx _ => ?_
  rw [getElem_outputList]
  have hidx_lt : idx < 3 * ps.length := by simpa [hlen] using hidx
  set k := idx / 3
  set r := idx % 3
  have hk : k < ps.length := by omega
  have hr : r < 3 := Nat.mod_lt idx (by decide)
  have hdiv : 3 * k + r = idx := by omega
  obtain ⟨e0, e1, e2⟩ := hentries k hk
  obtain ⟨g0, g1, g2⟩ := getElem_encodePhrases ps hk
  rcases r with _ | _ | _ | r
  · have hidx_eq : idx = 3 * k := by omega
    simp only [hidx_eq]; rw [e0, g0]
  · have hidx_eq : idx = 3 * k + 1 := by omega
    simp only [hidx_eq]
    have : bOut + 1 + (3 * k + 1) = bOut + 1 + 3 * k + 1 := by omega
    rw [this, e1, g1]
  · have hidx_eq : idx = 3 * k + 2 := by omega
    simp only [hidx_eq]
    have : bOut + 1 + (3 * k + 2) = bOut + 1 + 3 * k + 2 := by omega
    rw [this, e2, g2]
  · omega

/-! ## Wavelet Matrix Parameter Computation (`computeWMParamsProg`) -/

/-- Word-encoded Wavelet Matrix dimension parameters derived from `n > 0`. -/
@[ext]
structure WMParams where
  /-- Number of levels `L = wmLevels n`. -/
  L : ℕ
  /-- Power of two `powL = 2 ^ L`. -/
  powL : ℕ
  /-- Four-Russians chunk width `h = wmHalfBits L`. -/
  h : ℕ
  /-- Popcount table size `powH = 2 ^ h`. -/
  powH : ℕ
  /-- Packed words per level `wordsB = n / L + 1`. -/
  wordsB : ℕ
  deriving DecidableEq, Repr

/-- Faithful 5-word encoding of `WMParams`. -/
word_enc_structure encWMParams : WMParams where
  L : wordWords,
  powL : wordWords,
  h : wordWords,
  powH : wordWords,
  wordsB : wordWords

/-- Registered `WordEncoding` for `WMParams`. -/
instance instWordEncodingWMParams : WordEncoding WMParams := ⟨5, encWMParams⟩

private def wmPowStep (x : ℕ × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  pure (x.2.1 + 1, x.2.2 + x.2.2)

private abbrev WMPowStepSafe (w : ℕ) (x : ℕ × (ℕ × ℕ)) (_ : Memory.State) : Prop :=
  Fits w (x.2.1 + 1) ∧ Fits w (x.2.2 + x.2.2)

private theorem wmPowStep_realizes :
    Realizes .exact wmPowStep (appendWords wordWords (appendWords wordWords wordWords))
      (appendWords wordWords wordWords) WMPowStepSafe (fun _ _ => 0) := by
  unfold wmPowStep
  realize
  all_goals first | exact h.1 | exact h.2

/-- Compute `WMParams` for `n > 0` without memory accesses (`memoryCost = 0`, `work ≤ n`). -/
def computeWMParamsProg (n : ℕ) : Memory.Prog WMParams := do
  let r ← boundedWhile (fun (n : ℕ) (st : ℕ × ℕ) => st.2 < n) wmPowStep n n (1, 2)
  let L := r.1
  let powL := r.2
  let h0 := L / 2
  let h := if h0 < 1 then 1 else h0
  let powH := 1 <<< h
  let wordsB := n / L + 1
  pure ⟨L, powL, h, powH, wordsB⟩

/-- Domain predicate for `computeWMParamsProg`. -/
def ComputeWMParamsSafe (w : ℕ) (n : ℕ) (s₀ : Memory.State) : Prop :=
  let r := (Memory.spec 0).clientResult s₀
    (boundedWhile (fun (n : ℕ) (st : ℕ × ℕ) => st.2 < n) wmPowStep n n (1, 2))
  let h := if r.1 / 2 < 1 then 1 else r.1 / 2
  Fits w 1 ∧ Fits w 2 ∧
  whileSafe (fun (n : ℕ) (st : ℕ × ℕ) => st.2 < n) wmPowStep WMPowStepSafe w n n (1, 2) s₀ ∧
  r.1 ≠ 0 ∧ Fits w (1 <<< h) ∧ Fits w (n / r.1 + 1)

private theorem whileSafe_eq_env_p {δ σ : Type} (guard : δ → σ → Prop)
    [∀ d a, Decidable (guard d a)] (body : δ × σ → Memory.Prog σ)
    (safe : ℕ → δ × σ → Memory.State → Prop) (w : ℕ) (d : δ) (n : ℕ) (a : σ)
    (s : Memory.State) (h : whileSafe guard body safe w d n a s) :
    whileSafe guard body (fun w x s => safe w (d, x.2) s) w d n a s := by
  induction n generalizing a s with
  | zero => exact h
  | succ n ih =>
    unfold whileSafe at h ⊢
    by_cases hg : guard d a
    · rw [ite_eq_left hg] at h ⊢
      exact ⟨h.1, ih _ _ h.2⟩
    · rw [ite_eq_right hg]; trivial

/-- Word-RAM realization certificate for `computeWMParamsProg` (`work = n`). -/
theorem computeWMParamsProg_realizes :
    Realizes .exact computeWMParamsProg wordWords encWMParams
      ComputeWMParamsSafe (fun n _ => n) := by
  unfold computeWMParamsProg
  realize [wmPowStep_realizes]
  all_goals
    rcases h with ⟨h1, h2, hW, hL0, hsh, hwb⟩
    first
    | exact h1
    | exact h2
    | exact hL0
    | (rw [ite_eq_right ‹_›] at hsh; exact hsh)
    | exact hwb
    | exact Nat.succ_ne_zero 1
    | (have hw : whileWork (fun (n : ℕ) (st : ℕ × ℕ) => st.2 < n) wmPowStep
          (fun _ _ => 0) d d (1, 2) s ≤ d * (0 + 1) :=
        whileWork_le _ _ (fun _ _ => le_rfl) d d (1, 2) s
       omega)
    | exact fun _ => whileSafe_eq_env_p _ wmPowStep WMPowStepSafe w d d (1, 2) s hW

/-- Correctness of `computeWMParamsProg` for any `n > 0`: zero memory operations, unchanged state,
and exact match with `wmLevels n` and `wmHalfBits (wmLevels n)`. -/
theorem computeWMParamsProg_spec {w : ℕ} {n : ℕ} (hn : 0 < n) (s₀ : Memory.State)
    (hfit_2n : Fits w (2 * n)) (hfit_n1 : Fits w (n + 1)) :
    let p := computeWMParamsProg n
    let res := (Memory.spec 0).clientResult s₀ p
    ComputeWMParamsSafe w n s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ = 0 ∧
      (Memory.spec 0).clientState s₀ p = s₀ ∧
      res.L = wmLevels n ∧
      res.powL = 2 ^ res.L ∧
      res.h = wmHalfBits res.L ∧
      res.powH = 2 ^ res.h ∧
      res.wordsB = n / res.L + 1 := by
  have hfit2 : Fits w 2 := hfit_2n.of_le (by omega)
  have hfit1 : Fits w 1 := hfit2.of_le (by decide)
  let guard : ℕ → ℕ × ℕ → Prop := fun n st => st.2 < n
  let Inv : ℕ → ℕ × ℕ → Memory.State → Prop := fun fuel st s =>
    s = s₀ ∧ 1 ≤ st.1 ∧ st.2 = 2 ^ st.1 ∧ (1 < st.1 → 2 ^ (st.1 - 1) < n) ∧
    st.1 ≤ wmLevels n ∧ wmLevels n - st.1 ≤ fuel
  have hloop : ∀ fuel st s, Inv fuel st s →
      whileSafe guard wmPowStep WMPowStepSafe w n fuel st s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (boundedWhile guard wmPowStep n fuel st)) ∧
      memoryCost (boundedWhile guard wmPowStep n fuel st) s = 0 ∧
      (Memory.spec 0).clientState s (boundedWhile guard wmPowStep n fuel st) = s₀ ∧
      let r := (Memory.spec 0).clientResult s (boundedWhile guard wmPowStep n fuel st)
      r.1 = wmLevels n ∧ r.2 = 2 ^ wmLevels n := by
    intro fuel
    induction fuel with
    | zero =>
      intro st s ⟨hs, _, hpow, _, hle, hrem⟩
      have heq : st.1 = wmLevels n := by omega
      have hge : ¬(st.2 < n) := by rw [hpow, heq]; exact not_lt_of_ge (le_two_pow_wmLevels n)
      refine ⟨hge, validHistory_pure w _ _, memoryCost_pure _ _, hs, heq,
        by rw [boundedWhile, clientResult_pure, hpow, heq]⟩
    | succ fuel ih =>
      intro st s ⟨hs, h1, hpow, hprev, hle, hrem⟩
      unfold boundedWhile whileSafe
      by_cases hg : st.2 < n
      · rw [ite_eq_left hg, ite_eq_left hg]
        have hlt_L : st.1 < wmLevels n := by
          by_contra hge
          have hpow_le : 2 ^ wmLevels n ≤ 2 ^ st.1 := Nat.pow_le_pow_right (by decide) (by omega)
          have := le_two_pow_wmLevels n
          omega
        have hpow' : st.2 + st.2 = 2 ^ (st.1 + 1) := by
          rw [hpow, Nat.pow_succ]; omega
        have hpow_le : 2 ^ (st.1 + 1) ≤ 2 * n :=
          (Nat.pow_le_pow_right (by decide) hlt_L).trans (two_pow_wmLevels_le hn)
        have hstep_safe : WMPowStepSafe w (n, st) s := by
          dsimp only [WMPowStepSafe]
          exact ⟨hfit_n1.of_le (by have := wmLevels_le_self hn; omega),
            hfit_2n.of_le (by rw [hpow']; exact hpow_le)⟩
        have hI' : Inv fuel (st.1 + 1, st.2 + st.2) s :=
          ⟨hs, by omega, hpow', fun _ => by simp [← hpow, hg], hlt_L, by omega⟩
        obtain ⟨hs', hv', hmc', hst', hr1, hr2⟩ := ih _ s hI'
        refine ⟨⟨hstep_safe, hs'⟩, ?_, ?_, ?_, ?_, ?_⟩
        · unfold wmPowStep; exact validHistory_bind_step (validHistory_pure w _ _) hv'
        · unfold wmPowStep
          rw [memoryCost_bind', memoryCost_pure, clientState_pure, clientResult_pure, Nat.zero_add]
          exact hmc'
        · unfold wmPowStep; rw [clientState_bind, clientState_pure, clientResult_pure]; exact hst'
        · unfold wmPowStep; rw [clientResult_bind, clientState_pure, clientResult_pure]; exact hr1
        · unfold wmPowStep; rw [clientResult_bind, clientState_pure, clientResult_pure]; exact hr2
      · rw [ite_eq_right hg, ite_eq_right hg]
        have heq : st.1 = wmLevels n := by
          rcases Nat.eq_or_lt_of_le h1 with hst1 | hgt1
          · have hn2 : n ≤ 2 := by rw [hpow, ← hst1] at hg; omega
            have hL1 : wmLevels n = 1 := by
              rcases n with _ | _ | _ | n <;> simp [wmLevels_eq_max] at hn hn2 ⊢
            omega
          · have hlo : 2 ^ (st.1 - 1) ≤ n - 1 := by have := hprev hgt1; omega
            have hhi : n - 1 < 2 ^ st.1 := by omega
            have hn1_ne : n - 1 ≠ 0 := by
              have := hprev hgt1; have := Nat.one_le_two_pow (n := st.1 - 1); omega
            have hlog : Nat.log 2 (n - 1) = st.1 - 1 := by
              apply le_antisymm
              · have hlt : Nat.log 2 (n - 1) < st.1 := Nat.log_lt_of_lt_pow hn1_ne hhi
                omega
              · exact Nat.le_log_of_pow_le (by decide) hlo
            rw [wmLevels_eq_max, hlog]; omega
        refine ⟨trivial, validHistory_pure w _ _, memoryCost_pure _ _, hs, heq,
          by rw [clientResult_pure, hpow, heq]⟩
  have hinit : Inv n (1, 2) s₀ :=
    ⟨rfl, le_rfl, rfl, fun h => by omega, wmLevels_pos n,
      by have := wmLevels_le_self hn; omega⟩
  obtain ⟨hsW, hvW, hmcW, hstW, hr1, hr2⟩ := hloop n (1, 2) s₀ hinit
  set r := (Memory.spec 0).clientResult s₀ (boundedWhile guard wmPowStep n n (1, 2))
  have hh_eq : (if r.1 / 2 < 1 then 1 else r.1 / 2) = wmHalfBits (wmLevels n) := by
    rw [hr1, wmHalfBits_eq_max]; split_ifs <;> omega
  have hsh_eq : 1 <<< wmHalfBits (wmLevels n) = 2 ^ wmHalfBits (wmLevels n) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hfit_powH : Fits w (1 <<< (if r.1 / 2 < 1 then 1 else r.1 / 2)) := by
    rw [hh_eq, hsh_eq]; exact hfit_2n.of_le (two_pow_wmHalfBits_le hn)
  have hfit_wb : Fits w (n / r.1 + 1) :=
    hfit_n1.of_le (by have := Nat.div_le_self n r.1; omega)
  have hres_eq : (Memory.spec 0).clientResult s₀ (computeWMParamsProg n) =
      ⟨wmLevels n, 2 ^ wmLevels n, wmHalfBits (wmLevels n), 2 ^ wmHalfBits (wmLevels n),
        n / wmLevels n + 1⟩ := by
    unfold computeWMParamsProg
    rw [clientResult_bind, clientResult_pure]
    rw [hr1, hr2]
    have hh2 : (if wmLevels n / 2 < 1 then 1 else wmLevels n / 2) = wmHalfBits (wmLevels n) := by
      rw [wmHalfBits_eq_max]; split_ifs <;> omega
    rw [hh2, hsh_eq]
  refine ⟨⟨hfit1, hfit2, hsW, by rw [hr1]; exact Nat.ne_of_gt (wmLevels_pos n),
      hfit_powH, hfit_wb⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold computeWMParamsProg
    exact validHistory_bind_step hvW (validHistory_pure w _ _)
  · unfold computeWMParamsProg
    rw [memoryCost_bind', hmcW, memoryCost_pure]
  · unfold computeWMParamsProg
    rw [clientState_bind, hstW, clientState_pure]
  · rw [hres_eq]
  · rw [hres_eq]
  · rw [hres_eq]
  · rw [hres_eq]
  · rw [hres_eq]

/-! ## Partial `D`-Array Invariant Helpers (`partialD`) -/

/-- Partially updated `D`-array value for text position `s` when positions `< k'` already reflect
`C` and positions `≥ k'` still hold sentinel `n` (`∞`). -/
@[expose] def partialD (c n : ℕ) (C : List ℕ) (k' s : ℕ) : ℕ :=
  if s < k' then distToCBounded c n C s else n

/-- Initially (`C = []`, `k' = 0`), `partialD` equals `n` everywhere. -/
theorem partialD_init (c n s : ℕ) : partialD c n [] 0 s = n := by
  simp [partialD]

/-- Whenever `DArrayInv c n C D k'` holds, `partialD c n C k' s` equals `distToCBounded c n C s`
for every `s < n`. -/
theorem partialD_eq_distToCBounded {c n : ℕ} {C D : List ℕ} {k' : ℕ}
    (hinv : DArrayInv c n C D k') {s : ℕ} (hs : s < n) :
    partialD c n C k' s = distToCBounded c n C s := by
  unfold partialD
  by_cases hsk : s < k'
  · rw [ite_eq_left hsk]
  · rw [ite_eq_right hsk, ← hinv.entries_eq s hs, hinv.eq_n_of_ge s (by omega) hs]

/-- Appending a non-saturated chain length `ct ≠ c` preserves `partialD`. -/
theorem partialD_append_ne {c n : ℕ} {C : List ℕ} {k' ct s : ℕ} (hne : ct ≠ c) :
    partialD c n (C ++ [ct]) k' s = partialD c n C k' s := by
  unfold partialD
  split_ifs with hsk
  · rw [distToCBounded_eq_findIdx, distToCBounded_eq_findIdx]
    by_cases hs : s ≤ C.length
    · rw [List.drop_append_of_le_length hs]
      have hfi : ∀ (l : List ℕ) (a : ℕ), a ≠ c →
          ((l ++ [a]).findIdx (· == c) < (l ++ [a]).length) ∧
            (if (l ++ [a]).findIdx (· == c) < (l ++ [a]).length then (l ++ [a]).findIdx (· == c)
             else n) =
            (if l.findIdx (· == c) < l.length then l.findIdx (· == c) else n) ∨
          (¬((l ++ [a]).findIdx (· == c) < (l ++ [a]).length) ∧
            ¬(l.findIdx (· == c) < l.length)) := by
        intro l a ha
        induction l with
        | nil =>
          right; simp [beq_eq_false_iff_ne.mpr ha]
        | cons x xs ih =>
          simp only [List.cons_append, List.findIdx_cons, List.length_cons]
          cases hx : (x == c)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left
              have hlt1 : (xs ++ [a]).findIdx (· == c) + 1 < (xs ++ [a]).length + 1 := by omega
              refine ⟨hlt1, ?_⟩
              by_cases hxs : xs.findIdx (· == c) < xs.length
              · rw [ite_eq_left hlt1, ite_eq_left (by omega)]
                rw [ite_eq_left h1, ite_eq_left hxs] at h2; omega
              · rw [ite_eq_left h1, ite_eq_right hxs] at h2
                exfalso
                have hnone : (xs ++ [a]).findIdx (· == c) = (xs ++ [a]).length := by
                  rw [List.findIdx_eq_length]
                  intro y hy; simp only [List.mem_append, List.mem_singleton] at hy
                  rcases hy with hy | rfl
                  · have hxs' : xs.findIdx (· == c) = xs.length :=
                      le_antisymm List.findIdx_le_length (by omega)
                    exact List.findIdx_eq_length.mp hxs' y hy
                  · exact beq_eq_false_iff_ne.mpr ha
                omega
            · right; omega
          · left; simp
      rcases hfi (C.drop s) ct hne with ⟨_, heq⟩ | ⟨h1, h2⟩
      · exact heq
      · rw [ite_eq_right h1, ite_eq_right h2]
    · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by omega)]
  · rfl

private theorem distToCBounded_append_c {c n : ℕ} {C : List ℕ} {s : ℕ}
    (hC : C.length < n) :
    distToCBounded c n (C ++ [c]) s =
      if distToCBounded c n C s < n then distToCBounded c n C s
      else if s ≤ C.length then C.length - s else n := by
  have hfi : ∀ (l : List ℕ),
      (l ++ [c]).findIdx (· == c) =
        if l.findIdx (· == c) < l.length then l.findIdx (· == c) else l.length := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.cons_append, List.findIdx_cons, List.length_cons]
      cases hx : (x == c)
      · simp only [Bool.false_eq_true, ↓reduceIte, ih]; split_ifs <;> omega
      · simp
  rw [distToCBounded_eq_findIdx, distToCBounded_eq_findIdx]
  by_cases hs : s ≤ C.length
  · rw [List.drop_append_of_le_length hs, hfi]
    have hlen : (C.drop s).length = C.length - s := List.length_drop
    simp only [List.length_append, List.length_singleton, ↓reduceIte, hs, hlen]
    split_ifs <;> omega
  · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by omega)]
    simp [hs]

/-- Before any `mode = 2` step runs, appending `c` to `C` leaves `partialD c n · k'` unchanged
when `DArrayInv c n C D k'` held. -/
theorem partialD_append_eq_same {c n : ℕ} {C D : List ℕ} {k' : ℕ}
    (hinv : DArrayInv c n C D k') (hC : C.length < n) (s : ℕ) :
    partialD c n (C ++ [c]) k' s = partialD c n C k' s := by
  unfold partialD
  by_cases hsk : s < k'
  · rw [ite_eq_left hsk, ite_eq_left hsk, distToCBounded_append_c hC]
    have hs_lt : s < n := by have := hinv.k'_le; omega
    have hlt : distToCBounded c n C s < n := by
      rw [← hinv.entries_eq s hs_lt]; exact hinv.lt_n_of_lt s hsk
    rw [ite_eq_left hlt]
  · rw [ite_eq_right hsk, ite_eq_right hsk]

/-- Advancing `k'` by one during a `mode = 2` sweep updates `partialD` only at `s = k'` to
`C.length - k'`. -/
theorem partialD_step_k' {c n : ℕ} {C D : List ℕ} {k0 k' : ℕ}
    (hinv : DArrayInv c n C D k0) (hC : C.length < n)
    (hk1 : k0 ≤ k') (hk2 : k' ≤ C.length) (s : ℕ) :
    partialD c n (C ++ [c]) (k' + 1) s =
      if s = k' then C.length - k' else partialD c n (C ++ [c]) k' s := by
  unfold partialD
  by_cases hsk : s = k'
  · subst hsk
    rw [ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self _), distToCBounded_append_c hC]
    have hsn : s < n := by omega
    have heq : distToCBounded c n C s = n := by
      rw [← hinv.entries_eq s hsn]; exact hinv.eq_n_of_ge s hk1 hsn
    rw [heq, ite_eq_right (Nat.lt_irrefl n), ite_eq_left hk2]
  · rw [ite_eq_right hsk]
    have hiff : s < k' + 1 ↔ s < k' := by omega
    by_cases hlt : s < k'
    · rw [ite_eq_left (hiff.mpr hlt), ite_eq_left hlt]
    · rw [ite_eq_right (mt hiff.mp hlt), ite_eq_right hlt]

/-! ## Flat Single-Loop Greedy BAT-LZ State Machine -/

/-- Constant workspace pointers and dimensions for the Greedy BAT-LZ loop. -/
@[ext]
structure GreedyEnv where
  /-- Chain-length bound `c ≥ 1`. -/
  c : ℕ
  /-- Text length `n = T.length > 0`. -/
  n : ℕ
  /-- Wavelet Matrix level count `L = wmLevels n`. -/
  L : ℕ
  /-- Base address of text `T[0..n)`. -/
  bT : ℕ
  /-- Base address of suffix array `SA[0..n)`. -/
  bSA : ℕ
  /-- Base address of inverse suffix array `ISA[0..n)`. -/
  bISA : ℕ
  /-- Base address of chain-length array `C[0..n)`. -/
  bC : ℕ
  /-- Base address of length-prefixed output buffer `bOut[0..3*n]`. -/
  bOut : ℕ
  deriving DecidableEq, Repr

/-- Faithful 8-word encoding of `GreedyEnv`. -/
word_enc_structure encGreedyEnv : GreedyEnv where
  c : wordWords,
  n : wordWords,
  L : wordWords,
  bT : wordWords,
  bSA : wordWords,
  bISA : wordWords,
  bC : wordWords,
  bOut : wordWords

/-- Registered `WordEncoding` for `GreedyEnv`. -/
instance instWordEncodingGreedyEnv : WordEncoding GreedyEnv := ⟨8, encGreedyEnv⟩

/-- Flat 10-word state of the single-loop Greedy BAT-LZ parser.
Modes: `0` = extend phrase, `1` = fill `C`, `2` = sweep `D`, `3` = done. -/
@[ext]
structure GreedyState where
  /-- Active phase (`0`, `1`, `2`, or `3`). -/
  mode : ℕ
  /-- Starting text position `i` of the current phrase. -/
  i : ℕ
  /-- Validated copy length `ℓ` of the current phrase. -/
  ell : ℕ
  /-- Source position `s < i` witnessing `ℓ` (or `0` when `ℓ = 0`). -/
  src : ℕ
  /-- Inclusive lower endpoint of SA interval for `T[i..i+ℓ)`. -/
  lo : ℕ
  /-- Exclusive upper endpoint of SA interval for `T[i..i+ℓ)`. -/
  hi : ℕ
  /-- Current copy index `0 ≤ lIdx ≤ ℓ` in `mode = 1`. -/
  lIdx : ℕ
  /-- Next text position `k'` whose `D`-value is still `n` (`∞`). -/
  kPrime : ℕ
  /-- Position `t` with `C[t] = c` currently sweeping `D` in `mode = 2`. -/
  tCur : ℕ
  /-- Number of phrases written to `bOut` so far. -/
  outCnt : ℕ
  deriving DecidableEq, Repr

/-- Faithful 10-word encoding of `GreedyState`. -/
word_enc_structure encGreedyState : GreedyState where
  mode : wordWords,
  i : wordWords,
  ell : wordWords,
  src : wordWords,
  lo : wordWords,
  hi : wordWords,
  lIdx : wordWords,
  kPrime : wordWords,
  tCur : wordWords,
  outCnt : wordWords

/-- Registered `WordEncoding` for `GreedyState`. -/
instance instWordEncodingGreedyState : WordEncoding GreedyState := ⟨10, encGreedyState⟩

/-- Potential function strictly increasing by `≥ 1` on every non-terminal Greedy BAT-LZ step. -/
@[expose] def greedyProgress (st : GreedyState) : ℕ :=
  2 * st.i + st.ell + st.lIdx + st.kPrime + st.outCnt

/-- Shared `mode = 0` preparation: read `T[i + ell]` and refine `[lo, hi)` via `refineSARangeProg`.
-/
@[expose] def greedyMode0Prep (x : GreedyEnv × GreedyState) : Memory.Prog (ℕ × Interval) := do
  let env := x.1
  let st := x.2
  let ch ← Memory.read (env.bT + (st.i + st.ell))
  let iv' ← refineSARangeProg ((⟨env.n, env.bT, env.bSA, st.ell, ch⟩, ⟨st.lo, st.hi⟩), env.L)
  pure (ch, iv')

/-- Domain predicate for `greedyMode0Prep`. -/
@[expose] def GreedyMode0PrepSafe (w : ℕ) (x : GreedyEnv × GreedyState) (s : Memory.State) :
    Prop :=
  let env := x.1
  let st := x.2
  let ch := s.mem (env.bT + (st.i + st.ell))
  Fits w (env.bT + (st.i + st.ell)) ∧
  RefineSafe w ((⟨env.n, env.bT, env.bSA, st.ell, ch⟩, ⟨st.lo, st.hi⟩), env.L) s

/-- Word-RAM realization certificate for `greedyMode0Prep` (`work = 0`). -/
theorem greedyMode0Prep_realizes :
    Realizes .exact greedyMode0Prep (appendWords encGreedyEnv encGreedyState)
      (appendWords wordWords encInterval) GreedyMode0PrepSafe (fun _ _ => 0) := by
  unfold greedyMode0Prep
  realize [refineSARangeProg_realizes]
  all_goals
    rcases h with ⟨hT, hR⟩
    first | exact hT | exact hR

/-- Shared phrase-emission sub-step: writes `(st.src, st.ell, ch)` into `bOut` and enters
`mode = 1` (`WRITE_C`). -/
@[expose] def greedyEmitStep (x : (GreedyEnv × GreedyState) × ℕ) : Memory.Prog GreedyState := do
  let env := x.1.1
  let st := x.1.2
  let ch := x.2
  let oBase := env.bOut + 1 + 3 * st.outCnt
  Memory.write oBase st.src
  Memory.write (oBase + 1) st.ell
  Memory.write (oBase + 2) ch
  pure ⟨1, st.i, st.ell, st.src, st.lo, st.hi, 0, st.kPrime, st.tCur, st.outCnt + 1⟩

/-- Domain predicate for `greedyEmitStep`. -/
@[expose] def GreedyEmitSafe (w : ℕ) (x : (GreedyEnv × GreedyState) × ℕ) (_ : Memory.State) :
    Prop :=
  let env := x.1.1
  let st := x.1.2
  Fits w 0 ∧ Fits w 1 ∧ Fits w 3 ∧
  Fits w (env.bOut + 1 + 3 * st.outCnt + 2) ∧
  Fits w (st.outCnt + 1)

/-- Word-RAM realization certificate for `greedyEmitStep` (`work = 0`). -/
theorem greedyEmitStep_realizes :
    Realizes .exact greedyEmitStep
      (appendWords (appendWords encGreedyEnv encGreedyState) wordWords)
      encGreedyState GreedyEmitSafe (fun _ _ => 0) := by
  unfold greedyEmitStep
  realize
  all_goals
    rcases h with ⟨_h0, h1, h3, hB, hCnt⟩
    first | exact h1 | exact h3 | exact hB | exact hCnt | exact hB.of_le (by omega)

/-- Shared `mode = 1` step: writes one entry of `C`, switching to `mode = 2` if `ct = c`, or
finishing the phrase and advancing to `mode = 0` / `mode = 3` when `lIdx = ell`. -/
@[expose] def greedyMode1Step (x : GreedyEnv × GreedyState) : Memory.Prog GreedyState := do
  let env := x.1
  let st := x.2
  if st.lIdx < st.ell then
    let per := st.i - st.src
    let rem := st.lIdx % per
    let cv ← Memory.read (env.bC + (st.src + rem))
    let ct := cv + 1
    let t := st.i + st.lIdx
    Memory.write (env.bC + t) ct
    if ct = env.c then
      pure ⟨2, st.i, st.ell, st.src, st.lo, st.hi, st.lIdx + 1, st.kPrime, t, st.outCnt⟩
    else
      pure ⟨1, st.i, st.ell, st.src, st.lo, st.hi, st.lIdx + 1, st.kPrime, st.tCur, st.outCnt⟩
  else
    let t := st.i + st.ell
    Memory.write (env.bC + t) 0
    let i' := t + 1
    if i' < env.n then
      pure ⟨0, i', 0, 0, 0, env.n, 0, st.kPrime, st.tCur, st.outCnt⟩
    else
      pure ⟨3, i', 0, 0, 0, env.n, 0, st.kPrime, st.tCur, st.outCnt⟩

/-- Domain predicate for `greedyMode1Step`. -/
@[expose] def GreedyMode1Safe (w : ℕ) (x : GreedyEnv × GreedyState) (s : Memory.State) : Prop :=
  let env := x.1
  let st := x.2
  if st.lIdx < st.ell then
    st.src ≤ st.i ∧ st.i - st.src ≠ 0 ∧ Fits w 1 ∧ Fits w 2 ∧
    Fits w (env.bC + (st.src + st.lIdx % (st.i - st.src))) ∧
    Fits w (s.mem (env.bC + (st.src + st.lIdx % (st.i - st.src))) + 1) ∧
    Fits w (env.bC + (st.i + st.lIdx)) ∧
    Fits w (st.lIdx + 1)
  else
    Fits w 0 ∧ Fits w 3 ∧ Fits w (env.bC + (st.i + st.ell)) ∧ Fits w (st.i + st.ell + 1)

/-- Word-RAM realization certificate for `greedyMode1Step` (`work = 0`). -/
theorem greedyMode1Step_realizes :
    Realizes .exact greedyMode1Step (appendWords encGreedyEnv encGreedyState)
      encGreedyState GreedyMode1Safe (fun _ _ => 0) := by
  unfold greedyMode1Step
  realize
  all_goals
    dsimp only [GreedyMode1Safe] at h
    first
    | (rw [ite_eq_left ‹_›] at h; rcases h with ⟨hsle, hper, h1, h2, hR, hct, hW, hl1⟩
       first | exact hsle | exact hper | exact h1 | exact h2 | exact hR | exact hct |
         exact hW | exact hl1 | exact hW.of_le (by omega))
    | (rw [ite_eq_right ‹_›] at h; rcases h with ⟨_h0, h3, hW, hi1⟩
       first | exact h3 | exact hW | exact hi1)

/-- Polymorphic `mode = 0` step parameterized by a 5-sided geometric query routine `queryP`. -/
@[expose] def greedyMode0Step {G : Type} (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (x : (GreedyEnv × G) × GreedyState) : Memory.Prog GreedyState := do
  let env := x.1.1
  let g := x.1.2
  let st := x.2
  if st.i + st.ell + 1 < env.n then
    let pr ← greedyMode0Prep (env, st)
    let res ← queryP (g, ⟨pr.2.lo, pr.2.hi, 0, st.i, st.ell + 1⟩)
    if res.1 = 1 then
      pure ⟨0, st.i, st.ell + 1, res.2, pr.2.lo, pr.2.hi, 0, st.kPrime, st.tCur, st.outCnt⟩
    else
      greedyEmitStep ((env, st), pr.1)
  else
    let ch ← Memory.read (env.bT + (st.i + st.ell))
    greedyEmitStep ((env, st), ch)

/-- Polymorphic domain predicate for `greedyMode0Step`. -/
@[expose] def GreedyMode0Safe {G : Type} (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (QSafe : ℕ → G × GeomQuery → Memory.State → Prop)
    (w : ℕ) (x : (GreedyEnv × G) × GreedyState) (s : Memory.State) : Prop :=
  let env := x.1.1
  let g := x.1.2
  let st := x.2
  Fits w 0 ∧ Fits w 1 ∧ Fits w (st.i + st.ell + 1) ∧
  if st.i + st.ell + 1 < env.n then
    let pr := (Memory.spec 0).clientResult s (greedyMode0Prep (env, st))
    let s0 := (Memory.spec 0).clientState s (greedyMode0Prep (env, st))
    let q : GeomQuery := ⟨pr.2.lo, pr.2.hi, 0, st.i, st.ell + 1⟩
    let res := (Memory.spec 0).clientResult s0 (queryP (g, q))
    let s1 := (Memory.spec 0).clientState s0 (queryP (g, q))
    GreedyMode0PrepSafe w (env, st) s ∧
    QSafe w (g, q) s0 ∧
    (res.1 ≠ 1 → GreedyEmitSafe w ((env, st), pr.1) s1)
  else
    Fits w (env.bT + (st.i + st.ell)) ∧
    GreedyEmitSafe w ((env, st), s.mem (env.bT + (st.i + st.ell))) s

/-- Polymorphic `mode = 2` step parameterized by a dynamic `D`-update routine `updateP`. -/
@[expose] def greedyMode2Step {G : Type} (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (x : (GreedyEnv × G) × GreedyState) : Memory.Prog GreedyState := do
  let env := x.1.1
  let g := x.1.2
  let st := x.2
  let j ← Memory.read (env.bISA + st.kPrime)
  let _ ← updateP (g, (j, st.tCur - st.kPrime))
  let nextMode := if st.kPrime < st.tCur then 2 else 1
  pure ⟨nextMode, st.i, st.ell, st.src, st.lo, st.hi, st.lIdx, st.kPrime + 1, st.tCur, st.outCnt⟩

/-- Polymorphic domain predicate for `greedyMode2Step`. -/
@[expose] def GreedyMode2Safe {G : Type}
    (USafe : ℕ → G × (ℕ × ℕ) → Memory.State → Prop)
    (w : ℕ) (x : (GreedyEnv × G) × GreedyState) (s : Memory.State) : Prop :=
  let env := x.1.1
  let g := x.1.2
  let st := x.2
  let j := s.mem (env.bISA + st.kPrime)
  st.kPrime ≤ st.tCur ∧ Fits w 1 ∧ Fits w 2 ∧
  Fits w (env.bISA + st.kPrime) ∧ Fits w (st.kPrime + 1) ∧
  USafe w (g, (j, st.tCur - st.kPrime)) s

/-- Polymorphic single step of the Greedy BAT-LZ state machine. -/
@[expose] def greedyStepProg {G : Type} (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (x : (GreedyEnv × G) × GreedyState) : Memory.Prog GreedyState :=
  if x.2.mode = 0 then
    greedyMode0Step queryP x
  else if x.2.mode = 1 then
    greedyMode1Step (x.1.1, x.2)
  else
    greedyMode2Step updateP x

/-- Polymorphic domain predicate for `greedyStepProg`. -/
@[expose] def GreedyStepSafe {G : Type} (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (QSafe : ℕ → G × GeomQuery → Memory.State → Prop)
    (USafe : ℕ → G × (ℕ × ℕ) → Memory.State → Prop)
    (w : ℕ) (x : (GreedyEnv × G) × GreedyState) (s : Memory.State) : Prop :=
  Fits w 0 ∧ Fits w 1 ∧
  if x.2.mode = 0 then GreedyMode0Safe queryP QSafe w x s
  else if x.2.mode = 1 then GreedyMode1Safe w (x.1.1, x.2) s
  else GreedyMode2Safe USafe w x s

/-- Full Greedy BAT-LZ main loop (`≤ 4 * n` iterations). -/
@[expose] def greedyLoopProg {G : Type} (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (env : GreedyEnv) (g : G) : Memory.Prog GreedyState :=
  boundedWhile (fun (_ : GreedyEnv × G) (st : GreedyState) => st.mode < 3)
    (greedyStepProg queryP updateP) (env, g) (4 * env.n)
    ⟨0, 0, 0, 0, 0, env.n, 0, 0, 0, 0⟩

/-! ## Semantic Characterization Lemmas for `GreedyBATLZCore` & `GreedyBATLZRealize` -/

/-- Explicit linear formula for `greedyProgress`. -/
theorem greedyProgress_eq_sum (st : GreedyState) :
    greedyProgress st = 2 * st.i + st.ell + st.lIdx + st.kPrime + st.outCnt := rfl

/-- Bind-form characterization of `greedyMode0Prep`. -/
theorem greedyMode0Prep_eq_bind (x : GreedyEnv × GreedyState) :
    greedyMode0Prep x =
      (Memory.read (x.1.bT + (x.2.i + x.2.ell)) >>= fun ch =>
        refineSARangeProg ((⟨x.1.n, x.1.bT, x.1.bSA, x.2.ell, ch⟩, ⟨x.2.lo, x.2.hi⟩), x.1.L) >>=
          fun iv' => pure (ch, iv')) := rfl

/-- Safety characterization of `GreedyMode0PrepSafe`. -/
theorem greedyMode0PrepSafe_iff (w : ℕ) (x : GreedyEnv × GreedyState) (s : Memory.State) :
    GreedyMode0PrepSafe w x s ↔
      Fits w (x.1.bT + (x.2.i + x.2.ell)) ∧
      RefineSafe w ((⟨x.1.n, x.1.bT, x.1.bSA, x.2.ell,
        s.mem (x.1.bT + (x.2.i + x.2.ell))⟩, ⟨x.2.lo, x.2.hi⟩), x.1.L) s := Iff.rfl

/-- Bind-form characterization of `greedyEmitStep`. -/
theorem greedyEmitStep_eq_bind (x : (GreedyEnv × GreedyState) × ℕ) :
    greedyEmitStep x =
      (Memory.write (x.1.1.bOut + 1 + 3 * x.1.2.outCnt) x.1.2.src >>= fun _ =>
        Memory.write (x.1.1.bOut + 1 + 3 * x.1.2.outCnt + 1) x.1.2.ell >>= fun _ =>
        Memory.write (x.1.1.bOut + 1 + 3 * x.1.2.outCnt + 2) x.2 >>= fun _ =>
        pure ⟨1, x.1.2.i, x.1.2.ell, x.1.2.src, x.1.2.lo, x.1.2.hi, 0,
          x.1.2.kPrime, x.1.2.tCur, x.1.2.outCnt + 1⟩) := rfl

/-- Safety characterization of `GreedyEmitSafe`. -/
theorem greedyEmitSafe_iff (w : ℕ) (x : (GreedyEnv × GreedyState) × ℕ) (s : Memory.State) :
    GreedyEmitSafe w x s ↔
      Fits w 0 ∧ Fits w 1 ∧ Fits w 3 ∧
      Fits w (x.1.1.bOut + 1 + 3 * x.1.2.outCnt + 2) ∧
      Fits w (x.1.2.outCnt + 1) := Iff.rfl

/-- `greedyMode1Step` on the copy branch (`st.lIdx < st.ell`). -/
theorem greedyMode1Step_of_lt {x : GreedyEnv × GreedyState} (h : x.2.lIdx < x.2.ell) :
    greedyMode1Step x =
      (Memory.read (x.1.bC + (x.2.src + x.2.lIdx % (x.2.i - x.2.src))) >>= fun cv =>
        Memory.write (x.1.bC + (x.2.i + x.2.lIdx)) (cv + 1) >>= fun _ =>
        if cv + 1 = x.1.c then
          pure ⟨2, x.2.i, x.2.ell, x.2.src, x.2.lo, x.2.hi, x.2.lIdx + 1,
            x.2.kPrime, x.2.i + x.2.lIdx, x.2.outCnt⟩
        else
          pure ⟨1, x.2.i, x.2.ell, x.2.src, x.2.lo, x.2.hi, x.2.lIdx + 1,
            x.2.kPrime, x.2.tCur, x.2.outCnt⟩) := by
  unfold greedyMode1Step; simp only [h, ↓reduceIte]

/-- `greedyMode1Step` on the explicit-character branch (`¬ st.lIdx < st.ell`). -/
theorem greedyMode1Step_of_ge {x : GreedyEnv × GreedyState} (h : ¬x.2.lIdx < x.2.ell) :
    greedyMode1Step x =
      (Memory.write (x.1.bC + (x.2.i + x.2.ell)) 0 >>= fun _ =>
        if x.2.i + x.2.ell + 1 < x.1.n then
          pure ⟨0, x.2.i + x.2.ell + 1, 0, 0, 0, x.1.n, 0, x.2.kPrime, x.2.tCur, x.2.outCnt⟩
        else
          pure ⟨3, x.2.i + x.2.ell + 1, 0, 0, 0, x.1.n, 0, x.2.kPrime, x.2.tCur, x.2.outCnt⟩) := by
  unfold greedyMode1Step; simp only [h, ↓reduceIte]

/-- `GreedyMode1Safe` on the copy branch (`st.lIdx < st.ell`). -/
theorem greedyMode1Safe_of_lt {w : ℕ} {x : GreedyEnv × GreedyState} {s : Memory.State}
    (h : x.2.lIdx < x.2.ell) :
    GreedyMode1Safe w x s ↔
      x.2.src ≤ x.2.i ∧ x.2.i - x.2.src ≠ 0 ∧ Fits w 1 ∧ Fits w 2 ∧
      Fits w (x.1.bC + (x.2.src + x.2.lIdx % (x.2.i - x.2.src))) ∧
      Fits w (s.mem (x.1.bC + (x.2.src + x.2.lIdx % (x.2.i - x.2.src))) + 1) ∧
      Fits w (x.1.bC + (x.2.i + x.2.lIdx)) ∧
      Fits w (x.2.lIdx + 1) := by
  unfold GreedyMode1Safe; simp only [h, ↓reduceIte]

/-- `GreedyMode1Safe` on the explicit-character branch (`¬ st.lIdx < st.ell`). -/
theorem greedyMode1Safe_of_ge {w : ℕ} {x : GreedyEnv × GreedyState} {s : Memory.State}
    (h : ¬x.2.lIdx < x.2.ell) :
    GreedyMode1Safe w x s ↔
      Fits w 0 ∧ Fits w 3 ∧ Fits w (x.1.bC + (x.2.i + x.2.ell)) ∧
      Fits w (x.2.i + x.2.ell + 1) := by
  unfold GreedyMode1Safe; simp only [h, ↓reduceIte]

/-- `greedyMode0Step` conditional expansion. -/
theorem greedyMode0Step_eq_ite {G : Type} (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (x : (GreedyEnv × G) × GreedyState) :
    greedyMode0Step queryP x =
      if x.2.i + x.2.ell + 1 < x.1.1.n then
        greedyMode0Prep (x.1.1, x.2) >>= fun pr =>
          queryP (x.1.2, ⟨pr.2.lo, pr.2.hi, 0, x.2.i, x.2.ell + 1⟩) >>= fun res =>
          if res.1 = 1 then
            pure ⟨0, x.2.i, x.2.ell + 1, res.2, pr.2.lo, pr.2.hi, 0,
              x.2.kPrime, x.2.tCur, x.2.outCnt⟩
          else
            greedyEmitStep ((x.1.1, x.2), pr.1)
      else
        Memory.read (x.1.1.bT + (x.2.i + x.2.ell)) >>= fun ch =>
          greedyEmitStep ((x.1.1, x.2), ch) := rfl

/-- `greedyMode0Step` when `i + ell + 1 < n` (phrase extension query branch). -/
theorem greedyMode0Step_of_lt {G : Type} (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    {x : (GreedyEnv × G) × GreedyState} (h : x.2.i + x.2.ell + 1 < x.1.1.n) :
    greedyMode0Step queryP x =
      (greedyMode0Prep (x.1.1, x.2) >>= fun pr =>
        queryP (x.1.2, ⟨pr.2.lo, pr.2.hi, 0, x.2.i, x.2.ell + 1⟩) >>= fun res =>
        if res.1 = 1 then
          pure ⟨0, x.2.i, x.2.ell + 1, res.2, pr.2.lo, pr.2.hi, 0,
            x.2.kPrime, x.2.tCur, x.2.outCnt⟩
        else
          greedyEmitStep ((x.1.1, x.2), pr.1)) := by
  unfold greedyMode0Step; simp only [h, ↓reduceIte]

/-- `greedyMode0Step` when `¬(i + ell + 1 < n)` (end-of-text emit branch). -/
theorem greedyMode0Step_of_ge {G : Type} (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    {x : (GreedyEnv × G) × GreedyState} (h : ¬x.2.i + x.2.ell + 1 < x.1.1.n) :
    greedyMode0Step queryP x =
      (Memory.read (x.1.1.bT + (x.2.i + x.2.ell)) >>= fun ch =>
        greedyEmitStep ((x.1.1, x.2), ch)) := by
  unfold greedyMode0Step; simp only [h, ↓reduceIte]

/-- `GreedyMode0Safe` on the phrase extension query branch. -/
theorem greedyMode0Safe_of_lt {G : Type} (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (QSafe : ℕ → G × GeomQuery → Memory.State → Prop)
    {w : ℕ} {x : (GreedyEnv × G) × GreedyState} {s : Memory.State}
    (h : x.2.i + x.2.ell + 1 < x.1.1.n) :
    GreedyMode0Safe queryP QSafe w x s ↔
      let pr := (Memory.spec 0).clientResult s (greedyMode0Prep (x.1.1, x.2))
      let s0 := (Memory.spec 0).clientState s (greedyMode0Prep (x.1.1, x.2))
      let q : GeomQuery := ⟨pr.2.lo, pr.2.hi, 0, x.2.i, x.2.ell + 1⟩
      let res := (Memory.spec 0).clientResult s0 (queryP (x.1.2, q))
      let s1 := (Memory.spec 0).clientState s0 (queryP (x.1.2, q))
      Fits w 0 ∧ Fits w 1 ∧ Fits w (x.2.i + x.2.ell + 1) ∧
      GreedyMode0PrepSafe w (x.1.1, x.2) s ∧
      QSafe w (x.1.2, q) s0 ∧
      (res.1 ≠ 1 → GreedyEmitSafe w ((x.1.1, x.2), pr.1) s1) := by
  unfold GreedyMode0Safe; simp only [h, ↓reduceIte]

/-- `GreedyMode0Safe` on the end-of-text emit branch. -/
theorem greedyMode0Safe_of_ge {G : Type} (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (QSafe : ℕ → G × GeomQuery → Memory.State → Prop)
    {w : ℕ} {x : (GreedyEnv × G) × GreedyState} {s : Memory.State}
    (h : ¬x.2.i + x.2.ell + 1 < x.1.1.n) :
    GreedyMode0Safe queryP QSafe w x s ↔
      Fits w 0 ∧ Fits w 1 ∧ Fits w (x.2.i + x.2.ell + 1) ∧
      Fits w (x.1.1.bT + (x.2.i + x.2.ell)) ∧
      GreedyEmitSafe w ((x.1.1, x.2), s.mem (x.1.1.bT + (x.2.i + x.2.ell))) s := by
  unfold GreedyMode0Safe; simp only [h, ↓reduceIte]

/-- Bind-form characterization of `greedyMode2Step`. -/
theorem greedyMode2Step_eq_bind {G : Type} (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (x : (GreedyEnv × G) × GreedyState) :
    greedyMode2Step updateP x =
      (Memory.read (x.1.1.bISA + x.2.kPrime) >>= fun j =>
        updateP (x.1.2, (j, x.2.tCur - x.2.kPrime)) >>= fun _ =>
        pure ⟨if x.2.kPrime < x.2.tCur then 2 else 1, x.2.i, x.2.ell, x.2.src,
          x.2.lo, x.2.hi, x.2.lIdx, x.2.kPrime + 1, x.2.tCur, x.2.outCnt⟩) := rfl

/-- Safety characterization of `GreedyMode2Safe`. -/
theorem greedyMode2Safe_iff {G : Type} (USafe : ℕ → G × (ℕ × ℕ) → Memory.State → Prop)
    (w : ℕ) (x : (GreedyEnv × G) × GreedyState) (s : Memory.State) :
    GreedyMode2Safe USafe w x s ↔
      x.2.kPrime ≤ x.2.tCur ∧ Fits w 1 ∧ Fits w 2 ∧
      Fits w (x.1.1.bISA + x.2.kPrime) ∧ Fits w (x.2.kPrime + 1) ∧
      USafe w (x.1.2, (s.mem (x.1.1.bISA + x.2.kPrime), x.2.tCur - x.2.kPrime)) s := Iff.rfl

/-- Conditional dispatch characterization of `greedyStepProg`. -/
theorem greedyStepProg_eq_ite {G : Type} (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ) (x : (GreedyEnv × G) × GreedyState) :
    greedyStepProg queryP updateP x =
      if x.2.mode = 0 then greedyMode0Step queryP x
      else if x.2.mode = 1 then greedyMode1Step (x.1.1, x.2)
      else greedyMode2Step updateP x := rfl

/-- `greedyStepProg` in `mode = 0`. -/
theorem greedyStepProg_of_mode0 {G : Type} (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ) {x : (GreedyEnv × G) × GreedyState}
    (h : x.2.mode = 0) :
    greedyStepProg queryP updateP x = greedyMode0Step queryP x := by
  unfold greedyStepProg; simp only [h, ↓reduceIte]

/-- `greedyStepProg` in `mode = 1`. -/
theorem greedyStepProg_of_mode1 {G : Type} (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ) {x : (GreedyEnv × G) × GreedyState}
    (h : x.2.mode = 1) :
    greedyStepProg queryP updateP x = greedyMode1Step (x.1.1, x.2) := by
  unfold greedyStepProg; rw [h]; rfl

/-- `greedyStepProg` in `mode ≥ 2` (`mode ≠ 0`, `mode ≠ 1`). -/
theorem greedyStepProg_of_mode2 {G : Type} (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ) {x : (GreedyEnv × G) × GreedyState}
    (h0 : x.2.mode ≠ 0) (h1 : x.2.mode ≠ 1) :
    greedyStepProg queryP updateP x = greedyMode2Step updateP x := by
  unfold greedyStepProg; simp only [h0, h1, ↓reduceIte]

/-- `GreedyStepSafe` in `mode = 0`. -/
theorem greedyStepSafe_of_mode0 {G : Type} (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (QSafe : ℕ → G × GeomQuery → Memory.State → Prop)
    (USafe : ℕ → G × (ℕ × ℕ) → Memory.State → Prop)
    {w : ℕ} {x : (GreedyEnv × G) × GreedyState} {s : Memory.State} (h : x.2.mode = 0) :
    GreedyStepSafe queryP QSafe USafe w x s ↔
      Fits w 0 ∧ Fits w 1 ∧ GreedyMode0Safe queryP QSafe w x s := by
  unfold GreedyStepSafe; simp only [h, ↓reduceIte]

/-- `GreedyStepSafe` in `mode = 1`. -/
theorem greedyStepSafe_of_mode1 {G : Type} (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (QSafe : ℕ → G × GeomQuery → Memory.State → Prop)
    (USafe : ℕ → G × (ℕ × ℕ) → Memory.State → Prop)
    {w : ℕ} {x : (GreedyEnv × G) × GreedyState} {s : Memory.State} (h : x.2.mode = 1) :
    GreedyStepSafe queryP QSafe USafe w x s ↔
      Fits w 0 ∧ Fits w 1 ∧ GreedyMode1Safe w (x.1.1, x.2) s := by
  unfold GreedyStepSafe; rw [h]; simp only [Nat.one_ne_zero, ↓reduceIte]

/-- `GreedyStepSafe` in `mode ≥ 2`. -/
theorem greedyStepSafe_of_mode2 {G : Type} (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (QSafe : ℕ → G × GeomQuery → Memory.State → Prop)
    (USafe : ℕ → G × (ℕ × ℕ) → Memory.State → Prop)
    {w : ℕ} {x : (GreedyEnv × G) × GreedyState} {s : Memory.State}
    (h0 : x.2.mode ≠ 0) (h1 : x.2.mode ≠ 1) :
    GreedyStepSafe queryP QSafe USafe w x s ↔
      Fits w 0 ∧ Fits w 1 ∧ GreedyMode2Safe USafe w x s := by
  unfold GreedyStepSafe; simp only [h0, h1, ↓reduceIte]

/-- Bounded-while characterization of `greedyLoopProg`. -/
theorem greedyLoopProg_eq_while {G : Type} (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ) (env : GreedyEnv) (g : G) :
    greedyLoopProg queryP updateP env g =
      boundedWhile (fun (_ : GreedyEnv × G) (st : GreedyState) => st.mode < 3)
        (greedyStepProg queryP updateP) (env, g) (4 * env.n)
        ⟨0, 0, 0, 0, 0, env.n, 0, 0, 0, 0⟩ := rfl

end Papers.arxiv_2403_09893
