module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijie Chen, Binghui Peng, Hongxun Wu,
   "Theoretical limitations of multi-layer Transformer", arXiv:2412.02975,
   https://arxiv.org/abs/2412.02975. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2412_02975.Defs
public import Papers.arxiv_2412_02975.Reduction
public import Papers.arxiv_2412_02975.LowerBound
public import Papers.arxiv_2412_02975.Retrieval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Encoder–Decoder Separation Upper Bound (`arXiv:2412.02975`, Corollary 1.3 & Appendix A)

This module formalizes the `O(log L)`-depth encoder-only Transformer upper bound via pointer
doubling (`log_depth_encoder_solves`) and combines it with Theorem 1.1 to establish
**Corollary 1.3** (`cor_encoder`, unconditional separation between encoder and decoder
Transformers).
-/

public section

namespace Papers.arxiv_2412_02975

/-! ## Application 2: Separation Between Encoder and Decoder (`cor:encoder`) -/

/-- One-hop graph transition for pointer doubling on `L-FuncComp`:
maps node `(tag, idx)` (`tag ∈ {1, ..., L + 1}`) to its 1-hop successor, and fixes terminal nodes
`(L + 2, v)`. -/
private def pdStep {L : ℕ} (P : SeqCompParams L) (x : P.FullInput) : ℕ × ℕ → ℕ × ℕ
  | (tag, idx) =>
    if tag = 1 then (2, (P.getZ0 x).val)
    else if h : 2 ≤ tag ∧ tag ≤ L + 1 then
      let k := tag - 2
      have hk : k < L := by omega
      if hu : idx < P.N k then
        let v := P.getFn x k hk ⟨idx, hu⟩
        if hk1 : k + 1 < L then
          (tag + 1, (P.pairIdx k (by omega) (v, P.getQuery x ⟨k, by omega⟩)).val)
        else
          (L + 2, v.val)
      else (L + 2, 0)
    else (L + 2, idx)

private theorem pdStep_iterate_partialComp {L : ℕ} (hL : 1 ≤ L) (P : SeqCompParams L)
    (x : P.FullInput) :
    ∀ s : ℕ, s ≤ L →
      (pdStep P x)^[s + 1] (1, 0) =
        if hs : s < L then
          if hs0 : s = 0 then (2, (P.getZ0 x).val)
          else (s + 2, (P.pairIdx (s - 1) (by omega)
            (P.partialComp x s (by omega), P.getQuery x ⟨s - 1, by omega⟩)).val)
        else (L + 2, (P.partialComp x L le_rfl).val) := by
  intro s hs
  induction s with
  | zero =>
    have h0L : 0 < L := by omega
    simp [pdStep, h0L]
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hsL : s < L := by omega
    simp only [hsL, ↓reduceDIte]
    by_cases hs0 : s = 0
    · subst hs0
      simp only [↓reduceDIte]
      unfold pdStep; dsimp only
      have hne1 : (2 : ℕ) ≠ 1 := by omega
      have h2 : 2 ≤ 2 ∧ 2 ≤ L + 1 := ⟨le_rfl, by omega⟩
      have hu : (P.getZ0 x).val < P.N (2 - 2) := (P.getZ0 x).isLt
      simp only [hne1, ↓reduceIte, h2, and_self, hu, ↓reduceDIte]
      have hfn : P.getFn x (2 - 2) (by omega) ⟨(P.getZ0 x).val, hu⟩ = P.partialComp x 1 hL := by
        rw [SeqCompParams.partialComp_one]; rfl
      by_cases h1L : 1 < L
      · have h1L' : 2 - 2 + 1 < L := by omega
        simp only [h1L', Nat.zero_add, Nat.one_ne_zero, ↓reduceDIte]
        refine Prod.ext (by omega) ?_
        rw [hfn]
      · have h1L' : ¬ (2 - 2 + 1 < L) := by omega
        simp only [h1L', Nat.zero_add, ↓reduceDIte]
        have hL1 : L = 1 := by omega
        subst hL1
        rw [hfn]
    · cases s with
      | zero => omega
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceDIte]
        unfold pdStep; dsimp only
        have hne1 : k + 1 + 2 ≠ 1 := by omega
        have h2 : 2 ≤ k + 1 + 2 ∧ k + 1 + 2 ≤ L + 1 := ⟨by omega, by omega⟩
        have hu : (P.pairIdx (k + 1 - 1) (by omega)
            (P.partialComp x (k + 1) (by omega),
              P.getQuery x ⟨k + 1 - 1, by omega⟩)).val < P.N (k + 1 + 2 - 2) :=
          (P.pairIdx k (by omega) _).isLt
        simp only [hne1, ↓reduceIte, h2, and_self, hu, ↓reduceDIte]
        have hfn : P.getFn x (k + 1 + 2 - 2) (by omega)
            ⟨(P.pairIdx (k + 1 - 1) (by omega)
              (P.partialComp x (k + 1) (by omega),
                P.getQuery x ⟨k + 1 - 1, by omega⟩)).val, hu⟩ =
            P.partialComp x (k + 2) hs :=
          (congrArg (P.getFn x (k + 1) (by omega)) (Fin.ext rfl)).trans
            (P.partialComp_succ_succ x k hs).symm
        by_cases hk2L : k + 1 + 1 < L
        · have hk2L' : k + 1 + 2 - 2 + 1 < L := by omega
          simp only [hk2L', hk2L, ↓reduceDIte]
          refine Prod.ext (by omega) ?_
          rw [hfn]; rfl
        · have hk2L' : ¬ (k + 1 + 2 - 2 + 1 < L) := by omega
          simp only [hk2L', hk2L, ↓reduceDIte]
          have hL_eq : L = k + 2 := by omega
          subst hL_eq
          rw [hfn]

private theorem pdStep_fixed {L : ℕ} (P : SeqCompParams L) (x : P.FullInput) (v : ℕ) :
    pdStep P x (L + 2, v) = (L + 2, v) := by
  simp [pdStep]

private theorem pdStep_iterate_ge {L : ℕ} (hL : 1 ≤ L) (P : SeqCompParams L) (x : P.FullInput)
    {m : ℕ} (hm : L + 1 ≤ m) :
    (pdStep P x)^[m] (1, 0) = (L + 2, (P.seqComp x).val) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  rw [Nat.add_comm (L + 1) d, Function.iterate_add_apply,
    pdStep_iterate_partialComp hL P x L le_rfl]
  simp only [lt_irrefl, ↓reduceDIte]
  rw [SeqCompParams.seqComp_eq_partialComp]
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih]
    exact pdStep_fixed P x _

private theorem pdStep_bounds {L n : ℕ} (hL : 1 ≤ L) (P : SeqCompParams L) (hn : P.promptLen ≤ n)
    (x : P.FullInput) (p : ℕ × ℕ) (hp2 : p.2 < n) :
    (pdStep P x p).1 ≤ L + 2 ∧ (pdStep P x p).2 < n ∧
      (∀ (k : ℕ), k < L → (pdStep P x p).1 = k + 2 → (pdStep P x p).2 < P.N k) ∧
      ((pdStep P x p).1 = 1 → (pdStep P x p).2 = 0) := by
  rcases p with ⟨tag, idx⟩
  dsimp only [pdStep]
  split_ifs with h1 h2 hu hk1
  · refine ⟨by omega,
      lt_of_lt_of_le (lt_trans (P.getZ0 x).isLt (N_lt_promptLen P (k := 0) (by omega))) hn,
      ?_, fun h ↦ by omega⟩
    intro k hk hk0
    have : k = 0 := by omega
    subst this; exact (P.getZ0 x).isLt
  · have hlt : (P.pairIdx (tag - 2) (by omega)
        (P.getFn x (tag - 2) (by omega) ⟨idx, hu⟩, P.getQuery x ⟨tag - 2, by omega⟩)).val <
        P.N (tag - 2 + 1) := (P.pairIdx (tag - 2) (by omega) _).isLt
    refine ⟨by omega,
      lt_of_lt_of_le (lt_trans hlt (N_lt_promptLen P hk1)) hn,
      fun k hk hk_eq ↦ ?_, fun h ↦ by omega⟩
    have : k = tag - 2 + 1 := by omega
    subst this; exact hlt
  · have hlt : (P.getFn x (tag - 2) (by omega) ⟨idx, hu⟩).val < P.N (tag - 2) :=
      (P.getFn x (tag - 2) (by omega) ⟨idx, hu⟩).isLt
    exact ⟨le_rfl, lt_of_lt_of_le (lt_trans hlt (N_lt_promptLen P (by omega))) hn,
      fun k hk h ↦ by omega, fun h ↦ by omega⟩
  · exact ⟨le_rfl, lt_of_lt_of_le (by have := add_two_le_promptLen P; omega) hn,
      fun k hk h ↦ by omega, fun h ↦ by omega⟩
  · exact ⟨le_rfl, hp2, fun k hk h ↦ by omega, fun h ↦ by omega⟩

/-- Layer-0 MLP next-pointer transition for the encoder pointer-doubling construction. -/
private noncomputable def encLayer0Next {L : ℕ} (P : SeqCompParams L)
    (wid oTag oVal : ℕ) : ℕ × ℕ :=
  if oTag = 1 then (2, oVal)
  else if h : 2 ≤ oTag ∧ oTag ≤ L + 1 then
    let k := oTag - 2
    if hk1 : k + 1 < L then
      if hw : wid < Fintype.card P.Query then
        if hv : oVal < P.N k then
          let w := (Fintype.equivFin P.Query).symm ⟨wid, hw⟩
          (oTag + 1, (P.pairIdx k (by omega) (⟨oVal, hv⟩, w ⟨k, by omega⟩)).val)
        else (L + 2, 0)
      else (L + 2, 0)
    else (L + 2, oVal)
  else (L + 2, 0)

/-- **Appendix A (Upper Bound for Corollary 1.3)**:
For every `L ≥ 1` and every `P : SeqCompParams L` fitting in `n` tokens (`P.promptLen ≤ n`),
there exists a uniform `(Nat.clog 2 (L + 1) + 2)`-layer (`O(log L)`-depth) encoder-only
Transformer with `H = 1`, `d = 4 * Nat.clog 2 (n + 1) + 6` (`O(log n)`), and
`p = Nat.clog 2 (n + 1) + 2` (`O(log n)`) that solves `P` exactly via pointer doubling. -/
theorem log_depth_encoder_solves {L n : ℕ} (hL : 1 ≤ L) (P : SeqCompParams L)
    (hn : P.promptLen ≤ n) :
    let B := Nat.clog 2 (n + 1)
    let L_enc := Nat.clog 2 (L + 1) + 2
    let d := 4 * B + 6
    let p := B + 2
    ∃ (T : Transformer L_enc 1 d p 0) (E : SeqCompEncoding P n 1 d),
      EncoderSolves P T E (lt_of_lt_of_le (by have := add_two_le_promptLen P; omega) hn) := by
  classical
  dsimp only
  let B := Nat.clog 2 (n + 1)
  let D := 2 * B
  let R := Nat.clog 2 (L + 1)
  let L_enc := R + 2
  let d := 2 * D + 1 + 5
  let p := B + 2
  have hd_eq : 4 * B + 6 = d := by omega
  have hR_pos : 1 ≤ R := by
    have h : L + 1 ≤ 2 ^ R := Nat.le_pow_clog (by norm_num) (L + 1)
    by_contra h0; push Not at h0
    have hR0 : R = 0 := by omega
    rw [hR0] at h; omega
  have hn0 : 0 < n := lt_of_lt_of_le (by have := add_two_le_promptLen P; omega) hn
  have hL2_le_n : L + 2 ≤ n := le_trans (add_two_le_promptLen P) hn
  have hn_lt : n < 2 ^ B := by
    have h : n + 1 ≤ 2 ^ B := Nat.le_pow_clog (by norm_num) (n + 1)
    omega
  have h2n_lt : 2 * n < 2 ^ p := by
    have hp2 : 2 ^ p = 4 * 2 ^ B := by simp only [p, pow_add]; ring
    omega
  have h2_lt : 2 < 2 ^ p := by
    have : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by norm_num)
    have hp2 : 2 ^ p = 4 * 2 ^ B := by simp only [p, pow_add]; ring
    omega
  let τ : ℝ := ((Nat.clog 2 (n + 1) + 2 : ℕ) : ℝ) * Real.log 2
  have hτ_nonneg : 0 ≤ τ :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  -- Head reads 2 value coordinates: `ptrTag` (payload 0) and `ptrIdx` (payload 1)
  let head0 : AttentionHead 1 d := mkRetrievalHead D 2 3 τ
  -- Payload slots (`Fin 5`): `0 = ptrTag`, `1 = ptrIdx`, `2 = origTag`, `3 = origIdx`, `4 = val`
  let layer0Mlp : (Fin (1 * d) → ℝ) → (Fin (1 * d) → ℝ) → (Fin (1 * d) → ℝ) :=
    fun prev attn ↦
      let wid := ⌊attn ⟨1, by omega⟩⌋₊
      let oTag := ⌊prev ⟨2 * D + 1 + 2, by omega⟩⌋₊
      let oVal := ⌊prev ⟨2 * D + 1 + 4, by omega⟩⌋₊
      let nextPtr : ℕ × ℕ := encLayer0Next P wid oTag oVal
      updateQueryPayload B 5 prev nextPtr.1 nextPtr.2 fun c ↦
        if c.val = 0 then (nextPtr.1 : ℝ)
        else if c.val = 1 then (nextPtr.2 : ℝ)
        else prev ⟨2 * D + 1 + c.val, by omega⟩
  let pdLayerMlp (isLastPD : Bool) : (Fin (1 * d) → ℝ) → (Fin (1 * d) → ℝ) → (Fin (1 * d) → ℝ) :=
    fun prev attn ↦
      let curTag := ⌊prev ⟨2 * D + 1, by omega⟩⌋₊
      let newPtr : ℝ × ℝ :=
        if curTag ≤ L + 1 then (attn ⟨0, by omega⟩, attn ⟨1, by omega⟩)
        else (prev ⟨2 * D + 1, by omega⟩, prev ⟨2 * D + 1 + 1, by omega⟩)
      let nextQ : ℕ × ℕ :=
        if isLastPD then (1, 0) else (⌊newPtr.1⌋₊, ⌊newPtr.2⌋₊)
      updateQueryPayload B 5 prev nextQ.1 nextQ.2 fun c ↦
        if c.val = 0 then newPtr.1
        else if c.val = 1 then newPtr.2
        else prev ⟨2 * D + 1 + c.val, by omega⟩
  let finalMlp : (Fin (1 * d) → ℝ) → (Fin (1 * d) → ℝ) → (Fin (1 * d) → ℝ) :=
    fun prev attn ↦
      updateQueryPayload B 5 prev 0 0 fun c ↦
        if c.val = 1 then attn ⟨1, by omega⟩ else prev ⟨2 * D + 1 + c.val, by omega⟩
  let T : Transformer L_enc 1 d p 0 :=
    { layers := fun ℓ ↦
        { heads := fun _ ↦ head0
          mlp :=
            if ℓ.val = 0 then layer0Mlp
            else if ℓ.val ≤ R then pdLayerMlp (decide (ℓ.val = R))
            else finalMlp } }
  -- Encoding `E`: padding has key `(0, 1)`, player `0` has `(0, 0)` with `ptrIdx = encode(w)`
  let E : SeqCompEncoding P n 1 d :=
    { pad := fun _ ↦ mkTokenVec B 5 0 1 0 0 fun c ↦ if c.val = 0 then (L + 2 : ℝ) else 0
      emb := fun i xi u ↦
        match hi : i.val with
        | 0 =>
          have hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi
          let w : P.Query := cast (congrArg P.PlayerInput hi0) xi
          mkTokenVec B 5 0 0 0 0 fun c ↦
            if c.val = 1 then ((Fintype.equivFin P.Query w).val : ℝ) else 0
        | 1 =>
          have hi1 : i = ⟨1, by clear * - hL; omega⟩ := Fin.ext hi
          let z₀ : Fin P.m := cast (congrArg P.PlayerInput hi1) xi
          mkTokenVec B 5 1 0 0 0 fun c ↦
            if c.val = 2 then 1 else if c.val = 4 then (z₀.val : ℝ) else 0
        | k + 2 =>
          have hk : k < L := by omega
          have hik : i = ⟨k + 2, by omega⟩ := Fin.ext hi
          let fk : Fin (P.N k) → Fin (P.N k) := cast (congrArg P.PlayerInput hik) xi
          let uk : Fin (P.N k) := Fin.cast (P.tokenCount_of_val_add_two hi) u
          mkTokenVec B 5 (k + 2) u.val 0 0 fun c ↦
            if c.val = 2 then ((k + 2 : ℕ) : ℝ)
            else if c.val = 3 then (u.val : ℝ)
            else if c.val = 4 then ((fk uk).val : ℝ)
            else 0
      readout := fun v ↦
        let ans := ⌊v ⟨2 * D + 1 + 1, by omega⟩⌋₊
        if h : ans < P.N (L - 1) then ⟨ans, h⟩ else ⟨0, P.N_pos _⟩ }
  rw [hd_eq]
  refine ⟨T, E, (encoderSolves_iff P T E hn0).mpr ?_⟩
  intro x
  let x₀ := E.buildPrompt x
  let lastTok : Fin n := ⟨n - 1, by omega⟩
  -- Helper: key of any prompt token `t` in the encoder layout
  let tokKey (t : Fin n) : ℕ × ℕ :=
    if hpad : t.val < n - P.promptLen then (0, 1)
    else
      let hex := (eq_pad_or_tokenPos P hn t).resolve_left hpad
      (hex.choose.val, hex.choose_spec.choose.val)
  have htokKey_pad : ∀ t : Fin n, t.val < n - P.promptLen → tokKey t = (0, 1) := by
    intro t hpad; simp [tokKey, hpad]
  have htokKey_pos : ∀ (i : Fin (L + 2)) (u : Fin (P.tokenCount i)),
      tokKey (tokenPos P hn i u) = (i.val, u.val) := by
    intro i u
    have hnot : ¬ (tokenPos P hn i u).val < n - P.promptLen := by
      have := blockStart_ge_pad P n i; rw [tokenPos_val]; omega
    simp only [tokKey, hnot, ↓reduceDIte]
    have hspec :=
      ((eq_pad_or_tokenPos P hn (tokenPos P hn i u)).resolve_left hnot).choose_spec.choose_spec
    obtain ⟨hi, hu⟩ := tokenPos_injective P hn hspec
    exact Prod.ext (congrArg Fin.val hi).symm hu.symm
  have htokKey_bounds : ∀ t : Fin n, (tokKey t).1 < 2 ^ B ∧ (tokKey t).2 < 2 ^ B := by
    intro t
    rcases eq_pad_or_tokenPos P hn t with hpad | ⟨i, u, rfl⟩
    · rw [htokKey_pad t hpad]; exact ⟨by positivity, lt_of_le_of_lt (by omega) hn_lt⟩
    · rw [htokKey_pos i u]
      have h1 : i.val < 2 ^ B := lt_trans (lt_of_lt_of_le i.isLt hL2_le_n) hn_lt
      have h2 : u.val < 2 ^ B := by
        have hut : u.val < P.tokenCount i := u.isLt
        have htc : P.tokenCount i < n := by
          cases hi : i.val with
          | zero => rw [P.tokenCount_of_val_zero hi]; omega
          | succ j => cases j with
            | zero => rw [P.tokenCount_of_val_one hi]; omega
            | succ k =>
              rw [P.tokenCount_of_val_add_two hi]
              exact lt_of_lt_of_le (N_lt_promptLen P (by omega)) hn
        exact lt_trans (lt_trans hut htc) hn_lt
      exact ⟨h1, h2⟩
  have htokKey_unique : ∀ (i : Fin (L + 2)) (u : Fin (P.tokenCount i)) (t : Fin n),
      tokKey t = (i.val, u.val) ↔ t = tokenPos P hn i u := by
    intro i u t
    constructor
    · intro h
      rcases eq_pad_or_tokenPos P hn t with hpad | ⟨i', u', rfl⟩
      · rw [htokKey_pad t hpad] at h
        have hi0 : i.val = 0 := (Prod.mk.inj h).1.symm
        have hu1 : u.val = 1 := (Prod.mk.inj h).2.symm
        have hlt : u.val < 1 := lt_of_lt_of_eq u.isLt (P.tokenCount_of_val_zero hi0)
        omega
      · rw [htokKey_pos i' u'] at h
        have hi_eq : i' = i := Fin.ext (Prod.mk.inj h).1
        subst hi_eq
        congr 1; exact Fin.ext (Prod.mk.inj h).2
    · rintro rfl; exact htokKey_pos i u
  -- Initial prompt properties
  have hx₀_bias : ∀ t : Fin n, x₀ t ⟨0, by omega⟩ = 1 := by
    intro t
    rcases eq_pad_or_tokenPos P hn t with hpad | ⟨i, u, rfl⟩
    · dsimp only [x₀]; rw [buildPrompt_apply]; simp only [hpad, ↓reduceDIte, E]
      exact mkTokenVec_zero B 5 0 1 0 0 _
    · rcases i with ⟨iv, hiv⟩
      dsimp only [x₀]; rw [buildPrompt_tokenPos]; dsimp only [E]
      cases iv with
      | zero => exact mkTokenVec_zero B 5 _ _ _ _ _
      | succ j => cases j with
        | zero => exact mkTokenVec_zero B 5 _ _ _ _ _
        | succ k => exact mkTokenVec_zero B 5 _ _ _ _ _
  have hx₀_key : ∀ (t : Fin n) (b : Fin D),
      x₀ t ⟨1 + b.val, by omega⟩ = if pairBits B (tokKey t).1 (tokKey t).2 b then 1 else 0 := by
    intro t b
    rcases eq_pad_or_tokenPos P hn t with hpad | ⟨i, u, rfl⟩
    · rw [htokKey_pad t hpad]; dsimp only [x₀]; rw [buildPrompt_apply]
      simp only [hpad, ↓reduceDIte, E]; exact mkTokenVec_key B 5 0 1 0 0 _ b
    · rcases i with ⟨iv, hiv⟩
      rw [htokKey_pos ⟨iv, hiv⟩ u]; dsimp only [x₀]; rw [buildPrompt_tokenPos]; dsimp only [E]
      cases iv with
      | zero =>
        have hu0 : u.val = 0 := by
          have := lt_of_lt_of_eq u.isLt P.tokenCount_zero; omega
        rw [hu0]; exact mkTokenVec_key B 5 0 0 0 0 _ b
      | succ j => cases j with
        | zero =>
          have hu0 : u.val = 0 := by
            have := lt_of_lt_of_eq u.isLt P.tokenCount_one; omega
          rw [hu0]; exact mkTokenVec_key B 5 1 0 0 0 _ b
        | succ k =>
          exact mkTokenVec_key B 5 (k + 2) u.val 0 0 _ b
  have hx₀_qry0 : ∀ (t : Fin n) (b : Fin D),
      x₀ t ⟨D + 1 + b.val, by omega⟩ = if pairBits B 0 0 b then 1 else 0 := by
    intro t b
    rcases eq_pad_or_tokenPos P hn t with hpad | ⟨i, u, rfl⟩
    · dsimp only [x₀]; rw [buildPrompt_apply]; simp only [hpad, ↓reduceDIte, E]
      exact mkTokenVec_qry B 5 0 1 0 0 _ b
    · rcases i with ⟨iv, hiv⟩
      dsimp only [x₀]; rw [buildPrompt_tokenPos]; dsimp only [E]
      cases iv with
      | zero => exact mkTokenVec_qry B 5 0 0 0 0 _ b
      | succ j => cases j with
        | zero => exact mkTokenVec_qry B 5 1 0 0 0 _ b
        | succ k => exact mkTokenVec_qry B 5 (k + 2) u.val 0 0 _ b
  have hx₀_ptrIdx_last : x₀ lastTok ⟨2 * D + 1 + 1, by omega⟩ =
      ((Fintype.equivFin P.Query (P.getQuery x)).val : ℝ) := by
    have hlast : lastTok = tokenPos P hn ⟨0, Nat.zero_lt_succ _⟩
        ⟨0, P.tokenCount_pos _⟩ := (tokenPos_zero_eq_last P hn hn0).symm
    dsimp only [x₀]; rw [hlast, buildPrompt_tokenPos]; dsimp only [E]
    exact (mkTokenVec_payload B 5 0 0 0 0 _ ⟨1, by omega⟩).trans (by
      dsimp only; simp only [↓reduceIte, SeqCompParams.getQuery_eq]; rfl)
  have hx₀_ptrIdx_bounds : ∀ t : Fin n, 0 ≤ x₀ t ⟨2 * D + 1 + 1, by omega⟩ ∧
      x₀ t ⟨2 * D + 1 + 1, by omega⟩ ≤ (n : ℝ) := by
    intro t
    rcases eq_pad_or_tokenPos P hn t with hpad | ⟨i, u, rfl⟩
    · dsimp only [x₀]; rw [buildPrompt_apply]; simp only [hpad, ↓reduceDIte, E]
      have hp := mkTokenVec_payload B 5 0 1 0 0
        (fun c : Fin 5 ↦ if c.val = 0 then (L + 2 : ℝ) else 0) ⟨1, by omega⟩
      simp only [Nat.one_ne_zero, ↓reduceIte] at hp; rw [hp]; exact ⟨le_rfl, Nat.cast_nonneg _⟩
    · rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero =>
        have hu0 : u = ⟨0, P.tokenCount_pos _⟩ :=
          Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq u.isLt P.tokenCount_zero))
        subst hu0
        rw [tokenPos_zero_eq_last P hn hn0, hx₀_ptrIdx_last]
        refine ⟨Nat.cast_nonneg _, ?_⟩
        have hlt : (Fintype.equivFin P.Query (P.getQuery x)).val < n :=
          lt_of_lt_of_le (lt_trans (Fintype.equivFin P.Query _).isLt
            (card_query_lt_promptLen hL P)) hn
        exact_mod_cast le_of_lt hlt
      | succ j =>
        cases j with
        | zero =>
          have h0 : x₀ (tokenPos P hn ⟨1, hiv⟩ u) ⟨2 * D + 1 + 1, by omega⟩ = 0 := by
            dsimp only [x₀]; rw [buildPrompt_tokenPos]; dsimp only [E]
            exact (mkTokenVec_payload B 5 1 0 0 0 _ ⟨1, by omega⟩).trans (by simp)
          rw [h0]; exact ⟨le_rfl, Nat.cast_nonneg _⟩
        | succ k =>
          have h0 : x₀ (tokenPos P hn ⟨k + 2, hiv⟩ u) ⟨2 * D + 1 + 1, by omega⟩ = 0 := by
            dsimp only [x₀]; rw [buildPrompt_tokenPos]; dsimp only [E]
            exact (mkTokenVec_payload B 5 (k + 2) u.val 0 0 _ ⟨1, by omega⟩).trans (by simp)
          rw [h0]; exact ⟨le_rfl, Nat.cast_nonneg _⟩
  let X (s : ℕ) (hs : s ≤ L_enc) := evalLayers false (T.toNonUniform n) x₀ s hs
  -- Layer 0: every token retrieves `encode(w)` and computes its 1-hop pointer `pdStep`!
  have hlayer1 :
      (∀ (t : Fin n) (j : Fin (1 * d)), j.val < 1 + 2 * B → X 1 (by omega) t j = x₀ t j) ∧
      (∀ t : Fin n,
        let ptr := if 1 ≤ (tokKey t).1 ∧ (tokKey t).1 ≤ L + 1
          then pdStep P x (tokKey t) else (L + 2, 0)
        X 1 (by omega) t ⟨2 * D + 1, by omega⟩ = (ptr.1 : ℝ) ∧
        X 1 (by omega) t ⟨2 * D + 1 + 1, by omega⟩ = (ptr.2 : ℝ) ∧
        ∀ b : Fin D, X 1 (by omega) t ⟨D + 1 + b.val, by omega⟩ =
          if pairBits B ptr.1 ptr.2 b then 1 else 0) := by
    have hX1 : ∀ t : Fin n, X 1 (by omega) t =
        layer0Mlp (x₀ t) (evalAttn p 0 false ((T.layers ⟨0, by omega⟩).toNonUniform n) x₀ t) := by
      intro t
      dsimp only [X]
      rw [evalLayers_succ, evalLayers_zero, evalLayer_apply, Transformer.toNonUniform_layers,
          TransformerLayer.toNonUniform_mlp]
      simp [T]
    have hret_w : ∀ t : Fin n,
        evalAttn p 0 false ((T.layers ⟨0, by omega⟩).toNonUniform n) x₀ t ⟨1, by omega⟩ =
          ((Fintype.equivFin P.Query (P.getQuery x)).val : ℝ) := by
      intro t
      rw [evalAttn_one_apply _ _ _ ⟨1, by omega⟩, TransformerLayer.toNonUniform_heads]
      have hlt_q : (Fintype.equivFin P.Query (P.getQuery x)).val < n :=
        lt_of_lt_of_le (lt_trans (Fintype.equivFin P.Query _).isLt
          (card_query_lt_promptLen hL P)) hn
      have hlast_eq : lastTok = tokenPos P hn ⟨0, Nat.zero_lt_succ _⟩
          ⟨0, P.tokenCount_pos _⟩ := (tokenPos_zero_eq_last P hn hn0).symm
      refine evalHead_retrieval_unique (head0.toNonUniform n) x₀ t lastTok ⟨1, by omega⟩
        (by rw [attnMask_false_eq]; exact Finset.mem_univ _)
        (Fintype.equivFin P.Query (P.getQuery x)).val n ⟨?_, ?_⟩ ?_
        (by simpa using h2_lt) (by omega)
      · have hsc := attnScore_mkRetrievalHead (Vw := 2) (extra := 3) τ x₀ t lastTok
          (pairBits B 0 0) (pairBits B 0 0) (hx₀_bias t) (hx₀_bias lastTok) (hx₀_qry0 t)
          (fun b ↦ by rw [hx₀_key lastTok b, hlast_eq, htokKey_pos])
        rw [show head0 = mkRetrievalHead D 2 3 τ from rfl, hsc]
        exact binaryKey_inner_eq_zero τ _
      · rw [show head0 = mkRetrievalHead D 2 3 τ from rfl, AttentionHead.toNonUniform_V,
            mulVec_V_mkRetrievalHead D 2 3 τ _ ⟨1, by omega⟩ (by dsimp only; omega)]
        exact hx₀_ptrIdx_last
      · intro s _ hsne
        have hne_key : pairBits B 0 0 ≠ pairBits B (tokKey s).1 (tokKey s).2 := by
          intro heq
          have h1 := (pairBits_eq_iff (by positivity) (by positivity)
            (htokKey_bounds s).1 (htokKey_bounds s).2).mp heq
          have htok : tokKey s = (0, 0) := Prod.ext h1.1.symm h1.2.symm
          have hs_eq := (htokKey_unique ⟨0, Nat.zero_lt_succ _⟩
            ⟨0, P.tokenCount_pos _⟩ s).mp htok
          exact hsne (hs_eq.trans hlast_eq.symm)
        refine ⟨?_, ?_, ?_⟩
        · have hsc := attnScore_mkRetrievalHead (Vw := 2) (extra := 3) τ x₀ t s
            (pairBits B 0 0) (pairBits B (tokKey s).1 (tokKey s).2)
            (hx₀_bias t) (hx₀_bias s) (hx₀_qry0 t) (hx₀_key s)
          rw [show head0 = mkRetrievalHead D 2 3 τ from rfl, hsc]
          exact (binaryKey_inner_le_neg hτ_nonneg hne_key).trans_eq (by simp [τ])
        · rw [show head0 = mkRetrievalHead D 2 3 τ from rfl, AttentionHead.toNonUniform_V,
              mulVec_V_mkRetrievalHead D 2 3 τ _ ⟨1, by omega⟩ (by dsimp only; omega)]
          exact (hx₀_ptrIdx_bounds s).1
        · rw [show head0 = mkRetrievalHead D 2 3 τ from rfl, AttentionHead.toNonUniform_V,
              mulVec_V_mkRetrievalHead D 2 3 τ _ ⟨1, by omega⟩ (by dsimp only; omega)]
          exact (hx₀_ptrIdx_bounds s).2
    refine ⟨fun t j hj ↦ by rw [hX1 t]; exact updateQueryPayload_low B 5 _ _ _ _ hj, fun t ↦ ?_⟩
    rw [hX1 t]
    dsimp only [layer0Mlp]
    rw [hret_w t]
    -- Show `nextPtr` in `layer0Mlp` equals the `pdStep` target
    have hnext_eq :
        encLayer0Next P ⌊((Fintype.equivFin P.Query (P.getQuery x)).val : ℝ)⌋₊
          ⌊x₀ t ⟨2 * D + 1 + 2, by omega⟩⌋₊ ⌊x₀ t ⟨2 * D + 1 + 4, by omega⟩⌋₊ =
        (if 1 ≤ (tokKey t).1 ∧ (tokKey t).1 ≤ L + 1
         then pdStep P x (tokKey t) else (L + 2, 0)) := by
      rw [Nat.floor_natCast]
      rcases eq_pad_or_tokenPos P hn t with hpad | ⟨i, u, rfl⟩
      · rw [htokKey_pad t hpad]
        have hoTag : x₀ t ⟨2 * D + 1 + 2, by omega⟩ = 0 := by
          dsimp only [x₀]; rw [buildPrompt_apply]; simp only [hpad, ↓reduceDIte, E]
          exact (mkTokenVec_payload B 5 0 1 0 0 _ ⟨2, by omega⟩).trans (by simp)
        rw [hoTag]; simp [encLayer0Next]
      · rw [htokKey_pos i u]
        cases hi : i.val with
        | zero =>
          have hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi; subst hi0
          have hu0 : u = ⟨0, P.tokenCount_pos _⟩ :=
            Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq u.isLt P.tokenCount_zero))
          subst hu0
          have hoTag : x₀ (tokenPos P hn ⟨0, Nat.zero_lt_succ _⟩
              ⟨0, P.tokenCount_pos _⟩) ⟨2 * D + 1 + 2, by omega⟩ = 0 := by
            dsimp only [x₀]; rw [buildPrompt_tokenPos]; dsimp only [E]
            exact (mkTokenVec_payload B 5 0 0 0 0 _ ⟨2, by omega⟩).trans (by simp)
          rw [hoTag]; simp [encLayer0Next]
        | succ j =>
          cases j with
          | zero =>
            have hi1 : i = ⟨1, by clear * - hL; omega⟩ := Fin.ext hi; subst hi1
            have hu0 : u = ⟨0, P.tokenCount_pos _⟩ :=
              Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq u.isLt P.tokenCount_one))
            subst hu0
            have hoTag : x₀ (tokenPos P hn ⟨1, by omega⟩
                ⟨0, P.tokenCount_pos _⟩) ⟨2 * D + 1 + 2, by omega⟩ = 1 := by
              dsimp only [x₀]; rw [buildPrompt_tokenPos]; dsimp only [E]
              exact (mkTokenVec_payload B 5 1 0 0 0 _ ⟨2, by omega⟩).trans (by simp)
            have hoVal : x₀ (tokenPos P hn ⟨1, by omega⟩
                ⟨0, P.tokenCount_pos _⟩) ⟨2 * D + 1 + 4, by omega⟩ =
                ((P.getZ0 x).val : ℝ) := by
              dsimp only [x₀]; rw [buildPrompt_tokenPos]; dsimp only [E]
              exact (mkTokenVec_payload B 5 1 0 0 0 _ ⟨4, by omega⟩).trans (by
                have h42 : (4 : ℕ) ≠ 2 := by omega
                dsimp only; simp only [h42, ↓reduceIte, SeqCompParams.getZ0_eq]; rfl)
            rw [hoTag, hoVal, Nat.floor_one, Nat.floor_natCast]
            simp [encLayer0Next, pdStep]
          | succ k =>
            have hk : k < L := by have := i.isLt; omega
            have hik : i = ⟨k + 2, by clear * - hk; omega⟩ := Fin.ext hi; subst hik
            let u' : Fin (P.N k) := Fin.cast (P.tokenCount_add_two k (by omega)) u
            have hoTag : x₀ (tokenPos P hn ⟨k + 2, by omega⟩ u) ⟨2 * D + 1 + 2, by omega⟩ =
                ((k + 2 : ℕ) : ℝ) := by
              dsimp only [x₀]; rw [buildPrompt_tokenPos]; dsimp only [E]
              exact (mkTokenVec_payload B 5 (k + 2) u.val 0 0 _ ⟨2, by omega⟩).trans (by simp)
            have hoVal : x₀ (tokenPos P hn ⟨k + 2, by omega⟩ u) ⟨2 * D + 1 + 4, by omega⟩ =
                ((P.getFn x k hk u').val : ℝ) := by
              dsimp only [x₀]; rw [buildPrompt_tokenPos]; dsimp only [E]
              exact (mkTokenVec_payload B 5 (k + 2) u.val 0 0 _ ⟨4, by omega⟩).trans (by
                have h42 : (4 : ℕ) ≠ 2 := by omega
                have h43 : (4 : ℕ) ≠ 3 := by omega
                dsimp only; simp only [h42, h43, ↓reduceIte, SeqCompParams.getFn_eq]; rfl)
            rw [hoTag, hoVal, Nat.floor_natCast, Nat.floor_natCast]
            have hne1 : k + 2 ≠ 1 := by omega
            have h1b : 1 ≤ k + 2 ∧ k + 2 ≤ L + 1 := ⟨by omega, by omega⟩
            have h2b : 2 ≤ k + 2 ∧ k + 2 ≤ L + 1 := ⟨by omega, by omega⟩
            have hwf : (Fintype.equivFin P.Query (P.getQuery x)).val < Fintype.card P.Query :=
              (Fintype.equivFin P.Query _).isLt
            have hvf : (P.getFn x k hk u').val < P.N (k + 2 - 2) := (P.getFn x k hk u').isLt
            have hu_lt : u.val < P.N (k + 2 - 2) :=
              lt_of_lt_of_eq u.isLt (P.tokenCount_add_two k (by omega))
            unfold encLayer0Next pdStep; dsimp only
            simp only [hne1, ↓reduceIte, h1b, h2b, and_self, ↓reduceDIte, hwf, hvf, hu_lt]
            by_cases hk1 : k + 1 < L
            · have hk1' : k + 2 - 2 + 1 < L := by omega
              simp only [hk1', ↓reduceDIte, Equiv.symm_apply_apply, Fin.eta]
              rfl
            · have hk1' : ¬ (k + 2 - 2 + 1 < L) := by omega
              simp only [hk1', ↓reduceDIte]
              rfl
    refine ⟨?_, ?_, ?_⟩
    · exact (updateQueryPayload_payload B 5 (x₀ t) _ _ _ ⟨0, by omega⟩).trans
        (by dsimp only; simp only [↓reduceIte]; rw [hnext_eq])
    · exact (updateQueryPayload_payload B 5 (x₀ t) _ _ _ ⟨1, by omega⟩).trans
        (by
          have h10 : (1 : ℕ) ≠ 0 := by omega
          dsimp only; simp only [h10, ↓reduceIte]; rw [hnext_eq])
    · intro b
      exact (updateQueryPayload_qry B 5 (x₀ t) _ _ _ b).trans (by rw [hnext_eq])
  -- Pointer-doubling invariant across `r ∈ {0, ..., R}` (layers `1 .. R`):
  -- After `r + 1` layers, every active token `t` holds `(pdStep P x)^[2^r] (tokKey t)`!
  have hpd : ∀ (r : ℕ) (hr : r ≤ R),
      (∀ (t : Fin n) (j : Fin (1 * d)), j.val < 1 + 2 * B → X (r + 1) (by omega) t j = x₀ t j) ∧
      (∀ t : Fin n,
        let ptr := if 1 ≤ (tokKey t).1 ∧ (tokKey t).1 ≤ L + 1
          then (pdStep P x)^[2 ^ r] (tokKey t) else (L + 2, 0)
        X (r + 1) (by omega) t ⟨2 * D + 1, by omega⟩ = (ptr.1 : ℝ) ∧
        X (r + 1) (by omega) t ⟨2 * D + 1 + 1, by omega⟩ = (ptr.2 : ℝ) ∧
        (∀ b : Fin D, X (r + 1) (by omega) t ⟨D + 1 + b.val, by omega⟩ =
          if pairBits B (if r = R then 1 else ptr.1) (if r = R then 0 else ptr.2) b
          then 1 else 0)) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨hlayer1.1, fun t ↦ ?_⟩
      have hR0 : (0 : ℕ) ≠ R := by omega
      simpa [hR0] using hlayer1.2 t
    | succ r ih =>
      obtain ⟨hlow, hptr⟩ := ih (by omega)
      have hr_lt_R : r < R := by omega
      have hXstep : ∀ t : Fin n, X (r + 2) (by omega) t =
          pdLayerMlp (decide (r + 1 = R)) (X (r + 1) (by omega) t)
            (evalAttn p 0 false ((T.layers ⟨r + 1, by omega⟩).toNonUniform n)
              (X (r + 1) (by omega)) t) := by
        intro t
        dsimp only [X]
        rw [evalLayers_succ, evalLayer_apply, Transformer.toNonUniform_layers,
            TransformerLayer.toNonUniform_mlp]
        have hleR : r + 1 ≤ R := hr
        simp [T, hleR]
      -- Bounds on `(ptr.1, ptr.2)` at layer `r + 1` for every `t : Fin n`
      have hiter_bounds : ∀ (m : ℕ) (p0 : ℕ × ℕ), 1 ≤ m → p0.2 < n →
          ((pdStep P x)^[m] p0).1 ≤ L + 2 ∧ ((pdStep P x)^[m] p0).2 < n ∧
          (∀ (k : ℕ) (hk : k < L), ((pdStep P x)^[m] p0).1 = k + 2 →
            ((pdStep P x)^[m] p0).2 < P.N k) ∧
          (((pdStep P x)^[m] p0).1 = 1 → ((pdStep P x)^[m] p0).2 = 0) := by
        intro m p0 hm hp0
        cases m with
        | zero => omega
        | succ m' =>
          clear hm
          induction m' with
          | zero => exact pdStep_bounds hL P hn x p0 hp0
          | succ m'' ihm =>
            rw [Function.iterate_succ_apply']
            exact pdStep_bounds hL P hn x _ ihm.2.1
      have hptr_bounds : ∀ t : Fin n,
          (X (r + 1) (by omega) t ⟨2 * D + 1, by omega⟩ ≤ (n : ℝ) ∧
            0 ≤ X (r + 1) (by omega) t ⟨2 * D + 1, by omega⟩) ∧
          (X (r + 1) (by omega) t ⟨2 * D + 1 + 1, by omega⟩ ≤ (n : ℝ) ∧
            0 ≤ X (r + 1) (by omega) t ⟨2 * D + 1 + 1, by omega⟩) := by
        intro t
        obtain ⟨h0, h1, _⟩ := hptr t
        rw [h0, h1]
        by_cases hact : 1 ≤ (tokKey t).1 ∧ (tokKey t).1 ≤ L + 1
        · simp only [hact]
          have ht2 : (tokKey t).2 < n := by
            rcases eq_pad_or_tokenPos P hn t with hpad | ⟨i, u, rfl⟩
            · rw [htokKey_pad t hpad]; omega
            · rw [htokKey_pos i u]
              cases hi : i.val with
              | zero => have := lt_of_lt_of_eq u.isLt (P.tokenCount_of_val_zero hi); omega
              | succ j => cases j with
                | zero => have := lt_of_lt_of_eq u.isLt (P.tokenCount_of_val_one hi); omega
                | succ k =>
                  have : u.val < P.N k :=
                    lt_of_lt_of_eq u.isLt (P.tokenCount_of_val_add_two hi)
                  exact lt_of_lt_of_le (lt_trans this (N_lt_promptLen P (by omega))) hn
          have hb := hiter_bounds (2 ^ r) (tokKey t) (Nat.one_le_pow _ _ (by norm_num)) ht2
          exact ⟨⟨by exact_mod_cast le_trans hb.1 hL2_le_n, Nat.cast_nonneg _⟩,
            ⟨by exact_mod_cast le_of_lt hb.2.1, Nat.cast_nonneg _⟩⟩
        · simp only [hact, ↓reduceIte, Nat.cast_zero]
          exact ⟨⟨by exact_mod_cast hL2_le_n, Nat.cast_nonneg _⟩, ⟨Nat.cast_nonneg n, le_rfl⟩⟩
      refine ⟨fun t j hj ↦ by
        rw [hXstep t]; dsimp only [pdLayerMlp]
        rw [updateQueryPayload_low B 5 _ _ _ _ hj, hlow t j hj],
        fun t ↦ ?_⟩
      rw [hXstep t]
      obtain ⟨h0, h1, hq⟩ := hptr t
      have hr_ne_R : r ≠ R := by omega
      simp only [hr_ne_R, ↓reduceIte] at hq
      -- Case split on whether `t` is active and whether its current pointer is active (`≤ L + 1`)
      by_cases hact : 1 ≤ (tokKey t).1 ∧ (tokKey t).1 ≤ L + 1
      · simp only [hact] at h0 h1 hq ⊢
        set cur := (pdStep P x)^[2 ^ r] (tokKey t)
        have hcur_pow : (pdStep P x)^[2 ^ (r + 1)] (tokKey t) = (pdStep P x)^[2 ^ r] cur := by
          rw [pow_succ, mul_two, Function.iterate_add_apply]
        have ht2 : (tokKey t).2 < n := by
          rcases eq_pad_or_tokenPos P hn t with hpad | ⟨i, u, rfl⟩
          · rw [htokKey_pad t hpad] at hact; omega
          · rw [htokKey_pos i u]
            cases hi : i.val with
            | zero => rw [htokKey_pos i u] at hact; dsimp only at hact; omega
            | succ j => cases j with
              | zero => have := lt_of_lt_of_eq u.isLt (P.tokenCount_of_val_one hi); omega
              | succ k =>
                have : u.val < P.N k :=
                  lt_of_lt_of_eq u.isLt (P.tokenCount_of_val_add_two hi)
                exact lt_of_lt_of_le (lt_trans this (N_lt_promptLen P (by omega))) hn
        have hcur_b := hiter_bounds (2 ^ r) (tokKey t) (Nat.one_le_pow _ _ (by norm_num)) ht2
        by_cases hcur_act : cur.1 ≤ L + 1
        · -- `cur.1` is in `{1, ..., L + 1}`, wait: can `cur.1 = 0`? Let's show `1 ≤ cur.1`!
          have hcur_ge1 : 1 ≤ cur.1 := by
            have hge1 : ∀ (m : ℕ) (p0 : ℕ × ℕ), 1 ≤ m → 1 ≤ ((pdStep P x)^[m] p0).1 := by
              intro m p0 hm
              cases m with
              | zero => omega
              | succ m' =>
                rw [Function.iterate_succ_apply']
                dsimp only [pdStep]
                split_ifs <;> dsimp only <;> omega
            exact hge1 (2 ^ r) (tokKey t) (Nat.one_le_pow _ _ (by norm_num))
          -- Find the unique token `jMatch` with `tokKey jMatch = cur`!
          have hcur_tc : cur.2 < P.tokenCount ⟨cur.1, by omega⟩ := by
            have htc1 : ∀ (a : ℕ) (ha : a < L + 2), a = 1 → P.tokenCount ⟨a, ha⟩ = 1 := by
              rintro a ha rfl; rfl
            have htc2 : ∀ (a : ℕ) (ha : a < L + 2), 2 ≤ a → P.tokenCount ⟨a, ha⟩ = P.N (a - 2) := by
              rintro (_ | _ | m) ha h2
              · omega
              · omega
              · rfl
            by_cases hc1 : cur.1 = 1
            · rw [htc1 cur.1 (by omega) hc1]
              have h0 : cur.2 = 0 := hcur_b.2.2.2 hc1
              omega
            · have hc2 : 2 ≤ cur.1 := by omega
              rw [htc2 cur.1 (by omega) hc2]
              have hceq : ((pdStep P x)^[2 ^ r] (tokKey t)).1 = cur.1 - 2 + 2 := by
                change cur.1 = cur.1 - 2 + 2; omega
              have hlt : cur.2 < P.N (cur.1 - 2) := hcur_b.2.2.1 (cur.1 - 2) (by omega) hceq
              exact hlt
          let jMatch := tokenPos P hn ⟨cur.1, by omega⟩ ⟨cur.2, hcur_tc⟩
          have hj_key : tokKey jMatch = cur := htokKey_pos ⟨cur.1, by omega⟩ ⟨cur.2, hcur_tc⟩
          have hj_act : 1 ≤ (tokKey jMatch).1 ∧ (tokKey jMatch).1 ≤ L + 1 := by
            rw [hj_key]; exact ⟨hcur_ge1, hcur_act⟩
          -- Retrieval of BOTH coordinates `0` and `1` from `jMatch`!
          have hret_c : ∀ (c : Fin 2),
              evalAttn p 0 false ((T.layers ⟨r + 1, by omega⟩).toNonUniform n)
                (X (r + 1) (by omega)) t ⟨c.val, by omega⟩ =
              if c.val = 0 then (((pdStep P x)^[2 ^ r] cur).1 : ℝ)
              else (((pdStep P x)^[2 ^ r] cur).2 : ℝ) := by
            rintro ⟨cv, hcv⟩
            rw [evalAttn_one_apply _ _ _ ⟨cv, by omega⟩, TransformerLayer.toNonUniform_heads]
            have hT_h : (T.layers ⟨r + 1, by omega⟩).heads 0 = head0 := rfl
            rw [hT_h]
            have hdest_b := hiter_bounds (2 ^ r) cur (Nat.one_le_pow _ _ (by norm_num)) hcur_b.2.1
            let tgt : ℕ := if cv = 0 then ((pdStep P x)^[2 ^ r] cur).1
              else ((pdStep P x)^[2 ^ r] cur).2
            have htgt_cast : (tgt : ℝ) =
                if cv = 0 then (((pdStep P x)^[2 ^ r] cur).1 : ℝ)
                else (((pdStep P x)^[2 ^ r] cur).2 : ℝ) := by
              dsimp only [tgt]; split_ifs <;> rfl
            dsimp only
            rw [← htgt_cast]
            have htgt_lt : 2 * (tgt * 2 ^ 0) < 2 ^ p := by
              have : tgt ≤ n := by
                dsimp only [tgt]; split_ifs
                · exact le_trans hdest_b.1 hL2_le_n
                · exact le_of_lt hdest_b.2.1
              omega
            refine evalHead_retrieval_unique (head0.toNonUniform n) (X (r + 1) (by omega))
              t jMatch ⟨cv, by omega⟩ (by rw [attnMask_false_eq]; exact Finset.mem_univ _)
              tgt n ⟨?_, ?_⟩ ?_ (by simpa using h2_lt) htgt_lt
            · have hsc := attnScore_mkRetrievalHead (D := D) (Vw := 2) (extra := 3) τ
                (X (r + 1) (by omega)) t jMatch
                (pairBits B cur.1 cur.2) (pairBits B cur.1 cur.2)
                (by rw [hlow t ⟨0, by omega⟩ (by dsimp only; omega)]; exact hx₀_bias t)
                (by rw [hlow jMatch ⟨0, by omega⟩ (by dsimp only; omega)]; exact hx₀_bias jMatch)
                hq (fun b ↦ by
                  rw [hlow jMatch ⟨1 + b.val, by omega⟩
                    (by have := b.isLt; dsimp only [D] at this; dsimp only; omega),
                    hx₀_key jMatch b, hj_key])
              rw [show head0 = mkRetrievalHead D 2 3 τ from rfl, hsc]
              exact binaryKey_inner_eq_zero τ _
            · rw [AttentionHead.toNonUniform_V,
                  mulVec_V_mkRetrievalHead D 2 3 τ _ ⟨cv, by omega⟩ (by dsimp only; omega)]
              obtain ⟨hj0, hj1, _⟩ := hptr jMatch
              simp only [hj_key, hcur_ge1, hcur_act, and_self, ↓reduceIte] at hj0 hj1
              cases cv with
              | zero => simpa [tgt] using hj0
              | succ m =>
                have hm : m = 0 := by omega
                subst hm; simpa [tgt] using hj1
            · intro s _ hsne
              have hne_key : pairBits B cur.1 cur.2 ≠ pairBits B (tokKey s).1 (tokKey s).2 := by
                intro heq
                have h1 := (pairBits_eq_iff (lt_of_le_of_lt (le_trans hcur_b.1 hL2_le_n) hn_lt)
                  (lt_trans hcur_b.2.1 hn_lt) (htokKey_bounds s).1 (htokKey_bounds s).2).mp heq
                have htok : tokKey s = (cur.1, cur.2) := Prod.ext h1.1.symm h1.2.symm
                exact hsne ((htokKey_unique ⟨cur.1, by omega⟩ ⟨cur.2, hcur_tc⟩ s).mp htok)
              refine ⟨?_, ?_, ?_⟩
              · have hsc := attnScore_mkRetrievalHead (D := D) (Vw := 2) (extra := 3) τ
                  (X (r + 1) (by omega)) t s
                  (pairBits B cur.1 cur.2) (pairBits B (tokKey s).1 (tokKey s).2)
                  (by rw [hlow t ⟨0, by omega⟩ (by dsimp only; omega)]; exact hx₀_bias t)
                  (by rw [hlow s ⟨0, by omega⟩ (by dsimp only; omega)]; exact hx₀_bias s)
                  hq (fun b ↦ by
                    rw [hlow s ⟨1 + b.val, by omega⟩
                      (by have := b.isLt; dsimp only [D] at this; dsimp only; omega)]
                    exact hx₀_key s b)
                rw [show head0 = mkRetrievalHead D 2 3 τ from rfl, hsc]
                exact (binaryKey_inner_le_neg hτ_nonneg hne_key).trans_eq (by simp [τ])
              · rw [AttentionHead.toNonUniform_V,
                    mulVec_V_mkRetrievalHead D 2 3 τ _ ⟨cv, by omega⟩ (by dsimp only; omega)]
                cases cv with
                | zero => simpa using (hptr_bounds s).1.2
                | succ m =>
                  have hm : m = 0 := by omega
                  subst hm; simpa using (hptr_bounds s).2.2
              · rw [AttentionHead.toNonUniform_V,
                    mulVec_V_mkRetrievalHead D 2 3 τ _ ⟨cv, by omega⟩ (by dsimp only; omega)]
                cases cv with
                | zero => simpa using (hptr_bounds s).1.1
                | succ m =>
                  have hm : m = 0 := by omega
                  subst hm; simpa using (hptr_bounds s).2.1
          have hret0 := hret_c ⟨0, by omega⟩
          have hret1 := hret_c ⟨1, by omega⟩
          dsimp only [pdLayerMlp]
          rw [h0, Nat.floor_natCast]
          simp only [↓reduceIte, hret0, hret1, hcur_pow]
          refine ⟨?_, ?_, ?_⟩
          · have hidx0 : (⟨2 * D + 1, by omega⟩ : Fin (1 * d)) =
                ⟨2 * (2 * B) + 1 + (⟨0, by omega⟩ : Fin 5).val, by omega⟩ := rfl
            rw [hidx0, updateQueryPayload_payload B 5]; simp [hcur_act]
          · have hidx1 : (⟨2 * D + 1 + 1, by omega⟩ : Fin (1 * d)) =
                ⟨2 * (2 * B) + 1 + (⟨1, by omega⟩ : Fin 5).val, by omega⟩ := rfl
            rw [hidx1, updateQueryPayload_payload B 5]; simp [hcur_act]
          · intro b
            dsimp only [D]
            rw [updateQueryPayload_qry B 5]
            by_cases hR' : r + 1 = R <;>
              simp [hcur_act, hR', Nat.floor_natCast]
        · -- `cur.1 = L + 2`: already terminal, fixed point!
          have hcur_le : cur.1 ≤ L + 2 := hcur_b.1
          have hcur_term : cur.1 = L + 2 := by omega
          have hfix : (pdStep P x)^[2 ^ r] cur = cur := by
            have hgen : ∀ m : ℕ, (pdStep P x)^[m] (L + 2, cur.2) = (L + 2, cur.2) := by
              intro m; induction m with
              | zero => rfl
              | succ m ihm => rw [Function.iterate_succ_apply', ihm, pdStep_fixed]
            have hpair : cur = (L + 2, cur.2) := Prod.ext hcur_term rfl
            conv_lhs => rw [hpair]
            rw [hgen, ← hpair]
          dsimp only [pdLayerMlp]
          rw [h0, h1, Nat.floor_natCast]
          simp only [hcur_pow, hfix]
          refine ⟨?_, ?_, ?_⟩
          · have hidx0 : (⟨2 * D + 1, by omega⟩ : Fin (1 * d)) =
                ⟨2 * (2 * B) + 1 + (⟨0, by omega⟩ : Fin 5).val, by omega⟩ := rfl
            rw [hidx0, updateQueryPayload_payload B 5]; simp [hcur_act]
          · have hidx1 : (⟨2 * D + 1 + 1, by omega⟩ : Fin (1 * d)) =
                ⟨2 * (2 * B) + 1 + (⟨1, by omega⟩ : Fin 5).val, by omega⟩ := rfl
            rw [hidx1, updateQueryPayload_payload B 5]; simp [hcur_act]
          · intro b
            dsimp only [D]
            rw [updateQueryPayload_qry B 5]
            by_cases hR' : r + 1 = R <;>
              simp [hcur_act, hR', Nat.floor_natCast]
      · -- Inactive token (`t` is padding or player `0`): `ptr = (L + 2, 0)` stays fixed!
        simp only [hact, ↓reduceIte] at h0 h1 ⊢
        have hnot_le : ¬ L + 2 ≤ L + 1 := by omega
        dsimp only [pdLayerMlp]
        rw [h0, h1, Nat.floor_natCast]
        simp only [hnot_le, ↓reduceIte, Nat.floor_natCast]
        refine ⟨?_, ?_, ?_⟩
        · have hidx0 : (⟨2 * D + 1, by omega⟩ : Fin (1 * d)) =
              ⟨2 * (2 * B) + 1 + (⟨0, by omega⟩ : Fin 5).val, by omega⟩ := rfl
          rw [hidx0, updateQueryPayload_payload B 5]; simp
        · have hidx1 : (⟨2 * D + 1 + 1, by omega⟩ : Fin (1 * d)) =
              ⟨2 * (2 * B) + 1 + (⟨1, by omega⟩ : Fin 5).val, by omega⟩ := rfl
          rw [hidx1, updateQueryPayload_payload B 5]; simp
        · intro b
          dsimp only [D]
          rw [updateQueryPayload_qry B 5]
          by_cases hR' : r + 1 = R <;> simp [hR']
  -- Final Layer `R + 1`: `lastTok` queries `(1, 0)` and retrieves `P.seqComp x` from player `1`!
  obtain ⟨hlowR, hptrR⟩ := hpd R le_rfl
  let j1 := tokenPos P hn ⟨1, by omega⟩ ⟨0, P.tokenCount_pos _⟩
  have hj1_key : tokKey j1 = (1, 0) :=
    htokKey_pos ⟨1, by omega⟩ ⟨0, P.tokenCount_pos _⟩
  have hj1_act : 1 ≤ (tokKey j1).1 ∧ (tokKey j1).1 ≤ L + 1 := by rw [hj1_key]; omega
  have h2R : L + 1 ≤ 2 ^ R := Nat.le_pow_clog (by norm_num) (L + 1)
  have hj1_val : X (R + 1) (by omega) j1 ⟨2 * D + 1 + 1, by omega⟩ = ((P.seqComp x).val : ℝ) := by
    have h1 := (hptrR j1).2.1
    simp only [hj1_key, pdStep_iterate_ge hL P x h2R] at h1
    simpa [hj1_act] using h1
  have hptrR_bounds : ∀ t : Fin n, 0 ≤ X (R + 1) (by omega) t ⟨2 * D + 1 + 1, by omega⟩ ∧
      X (R + 1) (by omega) t ⟨2 * D + 1 + 1, by omega⟩ ≤ (n : ℝ) := by
    intro t
    have h1 := (hptrR t).2.1
    rw [h1]
    by_cases hact : 1 ≤ (tokKey t).1 ∧ (tokKey t).1 ≤ L + 1
    · simp only [hact]
      have ht2 : (tokKey t).2 < n := by
        rcases eq_pad_or_tokenPos P hn t with hpad | ⟨i, u, rfl⟩
        · rw [htokKey_pad t hpad] at hact; omega
        · rw [htokKey_pos i u]
          cases hi : i.val with
          | zero => rw [htokKey_pos i u] at hact; dsimp only at hact; omega
          | succ j => cases j with
            | zero => have := lt_of_lt_of_eq u.isLt (P.tokenCount_of_val_one hi); omega
            | succ k =>
              have : u.val < P.N k :=
                lt_of_lt_of_eq u.isLt (P.tokenCount_of_val_add_two hi)
              exact lt_of_lt_of_le (lt_trans this (N_lt_promptLen P (by omega))) hn
      have hiter_lt : ∀ m : ℕ, 1 ≤ m → ((pdStep P x)^[m] (tokKey t)).2 < n := by
        intro m hm
        cases m with
        | zero => omega
        | succ m' =>
          clear hm
          induction m' with
          | zero => exact (pdStep_bounds hL P hn x _ ht2).2.1
          | succ m'' ihm =>
            rw [Function.iterate_succ_apply']
            exact (pdStep_bounds hL P hn x _ ihm).2.1
      exact ⟨Nat.cast_nonneg _,
        by exact_mod_cast le_of_lt (hiter_lt (2 ^ R) (Nat.one_le_pow _ _ (by norm_num)))⟩
    · simp only [hact, ↓reduceIte, Nat.cast_zero]; exact ⟨le_rfl, Nat.cast_nonneg n⟩
  have hfinal_ret : evalAttn p 0 false ((T.layers ⟨R + 1, by omega⟩).toNonUniform n)
      (X (R + 1) (by omega)) lastTok ⟨1, by omega⟩ = ((P.seqComp x).val : ℝ) := by
    rw [evalAttn_one_apply _ _ _ ⟨1, by omega⟩, TransformerLayer.toNonUniform_heads]
    have hT_h : (T.layers ⟨R + 1, by omega⟩).heads 0 = head0 := rfl
    rw [hT_h]
    have hans_lt : (P.seqComp x).val < n :=
      lt_of_lt_of_le (lt_trans (P.seqComp x).isLt (N_lt_promptLen P (by omega))) hn
    have hq_last : ∀ b : Fin D, X (R + 1) (by omega) lastTok ⟨D + 1 + b.val, by omega⟩ =
        if pairBits B 1 0 b then 1 else 0 := by simpa using (hptrR lastTok).2.2
    refine evalHead_retrieval_unique (head0.toNonUniform n) (X (R + 1) (by omega))
      lastTok j1 ⟨1, by omega⟩ (by rw [attnMask_false_eq]; exact Finset.mem_univ _)
      (P.seqComp x).val n ⟨?_, ?_⟩ ?_ (by simpa using h2_lt) (by omega)
    · have hsc := attnScore_mkRetrievalHead (D := D) (Vw := 2) (extra := 3) τ
        (X (R + 1) (by omega)) lastTok j1 (pairBits B 1 0) (pairBits B 1 0)
        (by rw [hlowR lastTok ⟨0, by omega⟩ (by dsimp only; omega)]; exact hx₀_bias lastTok)
        (by rw [hlowR j1 ⟨0, by omega⟩ (by dsimp only; omega)]; exact hx₀_bias j1)
        hq_last (fun b ↦ by
          rw [hlowR j1 ⟨1 + b.val, by omega⟩
            (by have := b.isLt; dsimp only [D] at this; dsimp only; omega),
            hx₀_key j1 b, hj1_key])
      rw [show head0 = mkRetrievalHead D 2 3 τ from rfl, hsc]
      exact binaryKey_inner_eq_zero τ _
    · rw [AttentionHead.toNonUniform_V,
          mulVec_V_mkRetrievalHead D 2 3 τ _ ⟨1, by omega⟩ (by dsimp only; omega)]
      exact hj1_val
    · intro s _ hsne
      have hne_key : pairBits B 1 0 ≠ pairBits B (tokKey s).1 (tokKey s).2 := by
        intro heq
        have h1 := (pairBits_eq_iff (lt_of_le_of_lt (by omega) hn_lt) (by positivity)
          (htokKey_bounds s).1 (htokKey_bounds s).2).mp heq
        have htok : tokKey s = (1, 0) := Prod.ext h1.1.symm h1.2.symm
        exact hsne
          ((htokKey_unique ⟨1, by omega⟩ ⟨0, P.tokenCount_pos _⟩ s).mp htok)
      refine ⟨?_, ?_, ?_⟩
      · have hsc := attnScore_mkRetrievalHead (D := D) (Vw := 2) (extra := 3) τ
          (X (R + 1) (by omega)) lastTok s (pairBits B 1 0) (pairBits B (tokKey s).1 (tokKey s).2)
          (by rw [hlowR lastTok ⟨0, by omega⟩ (by dsimp only; omega)]; exact hx₀_bias lastTok)
          (by rw [hlowR s ⟨0, by omega⟩ (by dsimp only; omega)]; exact hx₀_bias s)
          hq_last (fun b ↦ by
            rw [hlowR s ⟨1 + b.val, by omega⟩
              (by have := b.isLt; dsimp only [D] at this; dsimp only; omega)]
            exact hx₀_key s b)
        rw [show head0 = mkRetrievalHead D 2 3 τ from rfl, hsc]
        exact (binaryKey_inner_le_neg hτ_nonneg hne_key).trans_eq (by simp [τ])
      · rw [AttentionHead.toNonUniform_V,
            mulVec_V_mkRetrievalHead D 2 3 τ _ ⟨1, by omega⟩ (by dsimp only; omega)]
        exact (hptrR_bounds s).1
      · rw [AttentionHead.toNonUniform_V,
            mulVec_V_mkRetrievalHead D 2 3 τ _ ⟨1, by omega⟩ (by dsimp only; omega)]
        exact (hptrR_bounds s).2
  rw [Transformer.evalEncoder_eq, evalEncoder_eq]
  change E.readout (X (R + 2) le_rfl lastTok) = P.seqComp x
  have hXfinal : X (R + 2) le_rfl lastTok ⟨2 * D + 1 + 1, by omega⟩ = ((P.seqComp x).val : ℝ) := by
    dsimp only [X]
    rw [evalLayers_succ, evalLayer_apply, Transformer.toNonUniform_layers,
        TransformerLayer.toNonUniform_mlp]
    have hnotR : ¬ R + 1 ≤ R := by omega
    have hmlp : (T.layers ⟨R + 1, by omega⟩).mlp = finalMlp := by
      dsimp only [T]; simp [hnotR]
    rw [hmlp]
    dsimp only [finalMlp]
    have hidx1 : (⟨2 * D + 1 + 1, by omega⟩ : Fin (1 * d)) =
        ⟨2 * (2 * B) + 1 + (⟨1, by omega⟩ : Fin 5).val, by omega⟩ := rfl
    rw [hidx1, updateQueryPayload_payload B 5]
    simp only [↓reduceIte]
    exact hfinal_ret
  dsimp only [E]
  rw [hXfinal, Nat.floor_natCast]
  simp [(P.seqComp x).isLt]

/-- **Corollary 1.3** (`cor:encoder`, Separation between encoder and decoder):
For any `L ≥ 1` and prompt length `n ≥ 2^(32 * L^2 * 8^L)`, there exists a single `L`-sequential
function composition task `P` (fitting in `n` tokens) such that:
1. a uniform `(Nat.clog 2 (L + 1) + 2)`-layer (`O(log L)`-depth) encoder-only Transformer with
   `H = 1`, `d = 4 * Nat.clog 2 (n + 1) + 6` (`O(log n)`), and `p = Nat.clog 2 (n + 1) + 2`
   (`O(log n)`) solves `P`, while
2. no `L`-layer (even position-dependent) decoder-only Transformer with `1 ≤ H, d, p` and
   `(H * d * p)^(2^(4 * L)) ≤ n` solves `P`. -/
theorem cor_encoder {L n : ℕ} (hL : 1 ≤ L) (hnL : 2 ^ (32 * L ^ 2 * 8 ^ L) ≤ n) :
    ∃ (P : SeqCompParams L), P.promptLen ≤ n ∧
      (∃ (T : Transformer (Nat.clog 2 (L + 1) + 2) 1
           (4 * Nat.clog 2 (n + 1) + 6) (Nat.clog 2 (n + 1) + 2) 0)
         (E : SeqCompEncoding P n 1 (4 * Nat.clog 2 (n + 1) + 6)),
         EncoderSolves P T E
           (lt_of_lt_of_le (by have := Nat.one_le_pow (32 * L ^ 2 * 8 ^ L) 2 (by norm_num); omega)
             hnL)) ∧
      (∀ (H d p f : ℕ), 1 ≤ H → 1 ≤ d → 1 ≤ p → (H * d * p) ^ (2 ^ (4 * L)) ≤ n →
        ∀ (T : NonUniformTransformer n L H d p f) (E : SeqCompEncoding P n H d) (hn0 : 0 < n),
          ¬ NonUniformDecoderSolves P T E hn0) := by
  obtain ⟨P, hplen, hlb⟩ := thm_main_uniform_task hL hnL
  obtain ⟨T, E, hsol⟩ := log_depth_encoder_solves hL P hplen
  exact ⟨P, hplen, ⟨T, E, hsol⟩, hlb⟩

end Papers.arxiv_2412_02975
end
