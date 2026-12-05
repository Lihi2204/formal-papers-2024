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
# Decoder Depth-Size Tradeoff & Chain-of-Thought Upper Bounds (`arXiv:2412.02975`, §1.2 & App. A)

This module formalizes Applications 1 and 3 from Section 1.2 and Appendix A of Chen–Peng–Wu
(`arXiv:2412.02975`) (Application 2, Corollary 1.3, is in `EncoderUpperBound.lean`):

- **Corollary 1.2** (`depth_plus_one_decoder_solves`, `cor_depth_size`): exponential depth-size
  tradeoff — a single `L-FuncComp` task solved by a uniform `(L + 1)`-layer decoder with `H = 1`,
  `d = O(log n)`, `p = O(log n)` yet unsolvable by any `L`-layer decoder with
  `Hdp ≤ n^(2^(-4L))`.
- **Corollary 1.4** (`one_layer_cot_solves`, `cor_cot`): provable benefits of Chain-of-Thought —
  solved by a uniform `1`-layer decoder with `L` CoT steps and `H = 1`, `d = O(log n)`,
  `p = O(log n)`.
-/

public section

namespace Papers.arxiv_2412_02975

/-! ## Application 1: Depth-Size Tradeoff (`cor:depth-size`) -/

/-- Compute the next `(qTag, qIdx)` for step `s + 1` given retrieved `v = i_s` and query `w`. -/
private noncomputable def decNextQuery {L : ℕ} (P : SeqCompParams L) (s v wid : ℕ) : ℕ × ℕ :=
  if hs0 : s = 0 then (2, v)
  else if hs : s < L then
    if hw : wid < Fintype.card P.Query then
      if hv : v < P.N (s - 1) then
        let w := (Fintype.equivFin P.Query).symm ⟨wid, hw⟩
        (s + 2, (P.pairIdx (s - 1) (by omega) (⟨v, hv⟩, w ⟨s - 1, by omega⟩)).val)
      else (0, 0)
    else (0, 0)
  else (0, 0)

/-- **Appendix A (Upper Bound for Corollary 1.2)**:
For every `L ≥ 1` and every `P : SeqCompParams L` fitting in `n` tokens (`P.promptLen ≤ n`),
there exists a uniform `(L + 1)`-layer decoder-only Transformer with `H = 1`,
`d = 4 * Nat.clog 2 (n + 1) + 4` (`O(log n)`), and `p = Nat.clog 2 (n + 1) + 2` (`O(log n)`)
that solves `P` exactly. -/
theorem depth_plus_one_decoder_solves {L n : ℕ} (hL : 1 ≤ L) (P : SeqCompParams L)
    (hn : P.promptLen ≤ n) :
    let B := Nat.clog 2 (n + 1)
    let d := 4 * B + 4
    let p := B + 2
    ∃ (T : Transformer (L + 1) 1 d p 0) (E : SeqCompEncoding P n 1 d),
      DecoderSolves P T E (lt_of_lt_of_le (by have := add_two_le_promptLen P; omega) hn) := by
  classical
  dsimp only
  let B := Nat.clog 2 (n + 1)
  let D := 2 * B
  let d := 2 * D + 1 + 3
  let p := B + 2
  have hd_eq : 4 * B + 4 = d := by omega
  have hn0 : 0 < n := lt_of_lt_of_le (by have := add_two_le_promptLen P; omega) hn
  have hn_lt : n < 2 ^ B := by
    have h : n + 1 ≤ 2 ^ B := Nat.le_pow_clog (by norm_num) (n + 1)
    omega
  have h2n_lt : 2 * n < 2 ^ p := by
    have : 2 * n < 2 * 2 ^ B := by omega
    have hp2 : 2 ^ p = 4 * 2 ^ B := by simp only [p, pow_add]; ring
    omega
  have h2_lt : 2 < 2 ^ p := by
    have : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by norm_num)
    have hp2 : 2 ^ p = 4 * 2 ^ B := by simp only [p, pow_add]; ring
    omega
  let τ : ℝ := ((Nat.clog 2 (n + 1) + 2 : ℕ) : ℝ) * Real.log 2
  have hτ_nonneg : 0 ≤ τ := by
    dsimp only [τ]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  -- Uniform retrieval head: V reads slot `0` of payload (`2 * D + 1`, i.e., `val`)
  let head0 : AttentionHead 1 d := mkRetrievalHead D 1 2 τ
  -- Uniform `(L + 1)`-layer Transformer: layer `ℓ` retrieves `i_ℓ` and prepares query for `ℓ + 1`
  let T : Transformer (L + 1) 1 d p 0 :=
    { layers := fun ℓ ↦
        { heads := fun _ ↦ head0
          mlp := fun prev attn ↦
            let v := ⌊attn ⟨0, by omega⟩⌋₊
            let wid := ⌊prev ⟨2 * D + 1 + 1, by omega⟩⌋₊
            let nq := decNextQuery P ℓ.val v wid
            updateQueryPayload B 3 prev nq.1 nq.2 fun c ↦
              if c.val = 0 then prev ⟨2 * D + 1, by omega⟩
              else if c.val = 1 then prev ⟨2 * D + 1 + 1, by omega⟩
              else attn ⟨0, by omega⟩ } }
  -- Block-wise encoding `E` (payload slots: `0 = val`, `1 = wId`, `2 = cur`)
  let E : SeqCompEncoding P n 1 d :=
    { pad := fun _ ↦ mkTokenVec B 3 0 0 0 0 (fun _ ↦ 0)
      emb := fun i xi u ↦
        match hi : i.val with
        | 0 =>
          have hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi
          let w : P.Query := cast (congrArg P.PlayerInput hi0) xi
          mkTokenVec B 3 0 0 1 0 fun c ↦
            if c.val = 1 then ((Fintype.equivFin P.Query w).val : ℝ) else 0
        | 1 =>
          have hi1 : i = ⟨1, by clear * - hL; omega⟩ := Fin.ext hi
          let z₀ : Fin P.m := cast (congrArg P.PlayerInput hi1) xi
          mkTokenVec B 3 1 0 0 0 fun c ↦
            if c.val = 0 then (z₀.val : ℝ) else 0
        | k + 2 =>
          have hk : k < L := by omega
          have hik : i = ⟨k + 2, by omega⟩ := Fin.ext hi
          let fk : Fin (P.N k) → Fin (P.N k) := cast (congrArg P.PlayerInput hik) xi
          let uk : Fin (P.N k) := Fin.cast (P.tokenCount_of_val_add_two hi) u
          mkTokenVec B 3 (k + 2) u.val 0 0 fun c ↦
            if c.val = 0 then ((fk uk).val : ℝ) else 0
      readout := fun v ↦
        let ans := ⌊v ⟨2 * D + 1 + 2, by omega⟩⌋₊
        if h : ans < P.N (L - 1) then ⟨ans, h⟩ else ⟨0, P.N_pos _⟩ }
  rw [hd_eq]
  refine ⟨T, E, (decoderSolves_iff P T E hn0).mpr ((nonUniformDecoderSolves_iff P _ E hn0).mpr ?_)⟩
  intro x
  -- Establish key/val/bias properties of initial prompt `x₀ = E.buildPrompt x`
  let x₀ := E.buildPrompt x
  let lastTok : Fin n := ⟨n - 1, by omega⟩
  have hx₀_bias : ∀ t : Fin n, x₀ t ⟨0, by omega⟩ = 1 := by
    intro t
    rcases eq_pad_or_tokenPos P hn t with hpad | ⟨i, u, rfl⟩
    · dsimp only [x₀]; rw [buildPrompt_apply]; simp only [hpad, ↓reduceDIte, E]
      exact mkTokenVec_zero B 3 0 0 0 0 _
    · rcases i with ⟨iv, hiv⟩
      dsimp only [x₀]; rw [buildPrompt_tokenPos]; dsimp only [E]
      cases iv with
      | zero => exact mkTokenVec_zero B 3 _ _ _ _ _
      | succ j => cases j with
        | zero => exact mkTokenVec_zero B 3 _ _ _ _ _
        | succ k => exact mkTokenVec_zero B 3 _ _ _ _ _
  -- Initial key bits & val at every token
  have hx₀_pad : ∀ t : Fin n, t.val < n - P.promptLen →
      (∀ k : Fin D, x₀ t ⟨1 + k.val, by omega⟩ = if pairBits B 0 0 k then 1 else 0) ∧
      x₀ t ⟨2 * D + 1, by omega⟩ = 0 := by
    intro t hpad
    dsimp only [x₀]; rw [buildPrompt_apply]; simp only [hpad, ↓reduceDIte, E]
    exact ⟨fun k ↦ mkTokenVec_key B 3 0 0 0 0 _ k, mkTokenVec_payload B 3 0 0 0 0 _ ⟨0, by omega⟩⟩
  have hx₀_tok0 :
      (∀ k : Fin D, x₀ lastTok ⟨1 + k.val, by omega⟩ = if pairBits B 0 0 k then 1 else 0) ∧
      (∀ k : Fin D, x₀ lastTok ⟨D + 1 + k.val, by omega⟩ = if pairBits B 1 0 k then 1 else 0) ∧
      x₀ lastTok ⟨2 * D + 1, by omega⟩ = 0 ∧
      x₀ lastTok ⟨2 * D + 1 + 1, by omega⟩ =
        ((Fintype.equivFin P.Query (P.getQuery x)).val : ℝ) := by
    have hlast : lastTok = tokenPos P hn ⟨0, Nat.zero_lt_succ _⟩
        ⟨0, P.tokenCount_pos _⟩ := (tokenPos_zero_eq_last P hn hn0).symm
    dsimp only [x₀]
    rw [hlast, buildPrompt_tokenPos]
    dsimp only [E]
    refine ⟨fun k ↦ mkTokenVec_key B 3 0 0 1 0 _ k,
      fun k ↦ mkTokenVec_qry B 3 0 0 1 0 _ k, ?_, ?_⟩
    · exact (mkTokenVec_payload B 3 0 0 1 0 _ ⟨0, by omega⟩).trans (by simp)
    · exact (mkTokenVec_payload B 3 0 0 1 0 _ ⟨1, by omega⟩).trans (by
        dsimp only; simp only [↓reduceIte, SeqCompParams.getQuery_eq]; rfl)
  have hx₀_tok1 :
      let t1 := tokenPos P hn ⟨1, by omega⟩ ⟨0, P.tokenCount_pos _⟩
      (∀ k : Fin D, x₀ t1 ⟨1 + k.val, by omega⟩ = if pairBits B 1 0 k then 1 else 0) ∧
      x₀ t1 ⟨2 * D + 1, by omega⟩ = ((P.getZ0 x).val : ℝ) := by
    dsimp only [x₀]
    rw [buildPrompt_tokenPos]
    dsimp only [E]
    refine ⟨fun k ↦ mkTokenVec_key B 3 1 0 0 0 _ k, ?_⟩
    exact (mkTokenVec_payload B 3 1 0 0 0 _ ⟨0, by omega⟩).trans (by
      dsimp only; simp only [↓reduceIte, SeqCompParams.getZ0_eq]; rfl)
  have hx₀_tokFn : ∀ (k : ℕ) (hk : k < L) (u : Fin (P.N k)),
      let tk := tokenPos P hn ⟨k + 2, by omega⟩
        (Fin.cast (P.tokenCount_add_two k (by omega)).symm u)
      (∀ b : Fin D, x₀ tk ⟨1 + b.val, by omega⟩ = if pairBits B (k + 2) u.val b then 1 else 0) ∧
      x₀ tk ⟨2 * D + 1, by omega⟩ = ((P.getFn x k hk u).val : ℝ) := by
    intro k hk u
    dsimp only [x₀]
    rw [buildPrompt_tokenPos]
    dsimp only [E]
    refine ⟨fun b ↦ mkTokenVec_key B 3 (k + 2) u.val 0 0 _ b, ?_⟩
    exact (mkTokenVec_payload B 3 (k + 2) u.val 0 0 _ ⟨0, by omega⟩).trans (by
      dsimp only; simp only [↓reduceIte, SeqCompParams.getFn_eq]; rfl)
  -- Every token `t` has value coordinate in `[0, n]`
  have hx₀_val_bounds : ∀ t : Fin n, 0 ≤ x₀ t ⟨2 * D + 1, by omega⟩ ∧
      x₀ t ⟨2 * D + 1, by omega⟩ ≤ (n : ℝ) := by
    intro t
    rcases eq_pad_or_tokenPos P hn t with hpad | ⟨i, u, rfl⟩
    · rw [(hx₀_pad t hpad).2]; exact ⟨le_rfl, Nat.cast_nonneg _⟩
    · cases hi : i.val with
      | zero =>
        have hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi
        subst hi0
        have hu0 : u = ⟨0, P.tokenCount_pos _⟩ :=
          Fin.ext (by have := lt_of_lt_of_eq u.isLt P.tokenCount_zero; omega)
        subst hu0
        rw [tokenPos_zero_eq_last P hn hn0, hx₀_tok0.2.2.1]
        exact ⟨le_rfl, Nat.cast_nonneg _⟩
      | succ j =>
        cases j with
        | zero =>
          have hi1 : i = ⟨1, by clear * - hL; omega⟩ := Fin.ext hi
          subst hi1
          have hu0 : u = ⟨0, P.tokenCount_pos _⟩ :=
            Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq u.isLt P.tokenCount_one))
          subst hu0
          rw [hx₀_tok1.2]
          refine ⟨Nat.cast_nonneg _, ?_⟩
          have hlt : (P.getZ0 x).val < n := lt_of_lt_of_le ((P.getZ0 x).isLt.trans_le
            (le_of_lt (N_lt_promptLen P (k := 0) (by omega)))) hn
          exact_mod_cast le_of_lt hlt
        | succ k =>
          have hk : k < L := by have := i.isLt; omega
          have hik : i = ⟨k + 2, by clear * - hk; omega⟩ := Fin.ext hi
          subst hik
          let u' : Fin (P.N k) := Fin.cast (P.tokenCount_add_two k (by omega)) u
          have hu_eq : u = Fin.cast (P.tokenCount_add_two k (by omega)).symm u' := by ext; rfl
          rw [hu_eq, (hx₀_tokFn k hk u').2]
          refine ⟨Nat.cast_nonneg _, ?_⟩
          have hlt : (P.getFn x k hk u').val < n :=
            lt_of_lt_of_le (lt_trans (P.getFn x k hk u').isLt (N_lt_promptLen P hk)) hn
          exact_mod_cast le_of_lt hlt
  -- Every token `t` has some binary key `(tag, idx)` with `tag, idx < 2^B` and `key = (tag, idx)`
  have hx₀_has_key : ∀ t : Fin n, ∃ tag idx : ℕ, tag < 2 ^ B ∧ idx < 2 ^ B ∧
      (∀ b : Fin D, x₀ t ⟨1 + b.val, by omega⟩ = if pairBits B tag idx b then 1 else 0) ∧
      (tag = 1 ∧ idx = 0 ↔
        t = tokenPos P hn ⟨1, by omega⟩ ⟨0, P.tokenCount_pos _⟩) ∧
      (∀ (k : ℕ) (hk : k < L) (u : Fin (P.N k)),
        (tag = k + 2 ∧ idx = u.val ↔
          t = tokenPos P hn ⟨k + 2, by omega⟩
            (Fin.cast (P.tokenCount_add_two k (by omega)).symm u))) := by
    intro t
    rcases eq_pad_or_tokenPos P hn t with hpad | ⟨i, u, rfl⟩
    · refine ⟨0, 0, by positivity, by positivity, (hx₀_pad t hpad).1, ?_, ?_⟩
      · constructor
        · intro h; omega
        · intro ht; have := blockStart_ge_pad P n ⟨1, by omega⟩
          rw [ht, tokenPos_val] at hpad; omega
      · intro k hk u; constructor
        · intro h; omega
        · intro ht; have := blockStart_ge_pad P n ⟨k + 2, by omega⟩
          rw [ht, tokenPos_val] at hpad; omega
    · cases hi : i.val with
      | zero =>
        have hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi; subst hi0
        have hu0 : u = ⟨0, P.tokenCount_pos _⟩ :=
          Fin.ext (by have := lt_of_lt_of_eq u.isLt P.tokenCount_zero; omega)
        subst hu0
        rw [tokenPos_zero_eq_last P hn hn0]
        refine ⟨0, 0, by positivity, by positivity, hx₀_tok0.1, ?_, ?_⟩
        · constructor
          · intro h; omega
          · intro ht; rw [← tokenPos_zero_eq_last P hn hn0] at ht
            have := (tokenPos_injective P hn ht).1; exact absurd (congrArg Fin.val this) (by simp)
        · intro k hk u'; constructor
          · intro h; omega
          · intro ht; rw [← tokenPos_zero_eq_last P hn hn0] at ht
            have := (tokenPos_injective P hn ht).1; exact absurd (congrArg Fin.val this) (by simp)
      | succ j =>
        cases j with
        | zero =>
          have hi1 : i = ⟨1, by clear * - hL; omega⟩ := Fin.ext hi; subst hi1
          have hu0 : u = ⟨0, P.tokenCount_pos _⟩ :=
            Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq u.isLt P.tokenCount_one))
          subst hu0
          refine ⟨1, 0,
            lt_of_le_of_lt (by have := add_two_le_promptLen P; omega) hn_lt, by positivity,
            hx₀_tok1.1, ⟨fun _ ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩⟩, ?_⟩
          intro k hk u'; constructor
          · intro h; omega
          · intro ht; have := (tokenPos_injective P hn ht).1
            exact absurd (congrArg Fin.val this) (by simp)
        | succ k =>
          have hk : k < L := by have := i.isLt; omega
          have hik : i = ⟨k + 2, by clear * - hk; omega⟩ := Fin.ext hi; subst hik
          let u' : Fin (P.N k) := Fin.cast (P.tokenCount_add_two k (by omega)) u
          have hu_eq : u = Fin.cast (P.tokenCount_add_two k (by omega)).symm u' := by ext; rfl
          rw [hu_eq]
          have hk2_lt : k + 2 < 2 ^ B :=
            lt_of_le_of_lt (by have := add_two_le_promptLen P; omega) hn_lt
          have hu_lt : u'.val < 2 ^ B :=
            lt_trans (lt_of_lt_of_le (lt_trans u'.isLt (N_lt_promptLen P hk)) hn) hn_lt
          refine ⟨k + 2, u'.val, hk2_lt, hu_lt, (hx₀_tokFn k hk u').1, ?_, ?_⟩
          · constructor
            · intro h; omega
            · intro ht; have := (tokenPos_injective P hn ht).1
              exact absurd (congrArg Fin.val this) (by simp)
          · intro k' hk' u''; constructor
            · rintro ⟨hk_eq, hu_v⟩
              have : k = k' := by omega
              subst this
              congr 1; ext; exact hu_v
            · intro ht
              obtain ⟨hi_eq, hu_v⟩ := tokenPos_injective P hn ht
              have hkv := congrArg Fin.val hi_eq
              dsimp only at hkv hu_v
              exact ⟨hkv, hu_v⟩
  -- Prove the inductive invariant across layers `s ≤ L + 1`
  let X (s : ℕ) (hs : s ≤ L + 1) := evalLayers true (T.toNonUniform n) x₀ s hs
  have hinv : ∀ (s : ℕ) (hs : s ≤ L + 1),
      (∀ (t : Fin n) (j : Fin (1 * d)), j.val < 1 + 2 * B → X s hs t j = x₀ t j) ∧
      (∀ t : Fin n, X s hs t ⟨2 * D + 1, by omega⟩ = x₀ t ⟨2 * D + 1, by omega⟩) ∧
      X s hs lastTok ⟨2 * D + 1 + 1, by omega⟩ =
        ((Fintype.equivFin P.Query (P.getQuery x)).val : ℝ) ∧
      (∀ hsL : s ≤ L,
        let qPair : ℕ × ℕ :=
          if hs0 : s = 0 then (1, 0)
          else if hs1 : s = 1 then (2, (P.getZ0 x).val)
          else (s + 1, (P.pairIdx (s - 2) (by omega)
            (P.partialComp x (s - 1) (by omega), P.getQuery x ⟨s - 2, by omega⟩)).val)
        ∀ b : Fin D, X s hs lastTok ⟨D + 1 + b.val, by omega⟩ =
          if pairBits B qPair.1 qPair.2 b then 1 else 0) ∧
      (∀ hs1 : 1 ≤ s,
        X s hs lastTok ⟨2 * D + 1 + 2, by omega⟩ =
          ((P.partialComp x (s - 1) (by omega)).val : ℝ)) := by
    intro s hs
    induction s with
    | zero =>
      dsimp only [X]
      rw [evalLayers_zero]
      refine ⟨fun _ _ _ ↦ rfl, fun _ ↦ rfl, hx₀_tok0.2.2.2,
        fun _ b ↦ by simpa using hx₀_tok0.2.1 b, fun h ↦ by omega⟩
    | succ s ih =>
      obtain ⟨hlow, hval, hwid, hqry, _⟩ := ih (by omega)
      have hXsucc : ∀ t : Fin n, X (s + 1) hs t =
          (T.layers ⟨s, hs⟩).mlp (X s (by omega) t)
            (evalAttn p 0 true ((T.layers ⟨s, hs⟩).toNonUniform n) (X s (by omega)) t) := by
        intro t
        dsimp only [X]
        rw [evalLayers_succ, evalLayer_apply, Transformer.toNonUniform_layers,
            TransformerLayer.toNonUniform_mlp]
      have hidx0 : (⟨2 * D + 1 + (⟨0, by omega⟩ : Fin d).val, by dsimp only; omega⟩ : Fin (1 * d)) =
          ⟨2 * D + 1, by omega⟩ := Fin.ext (by simp)
      -- Compute the retrieved value `attn 0` at `lastTok` in layer `s` (`0 ≤ s ≤ L`)!
      have hret : evalAttn p 0 true ((T.layers ⟨s, hs⟩).toNonUniform n) (X s (by omega))
          lastTok ⟨0, by omega⟩ = ((P.partialComp x s (by omega)).val : ℝ) := by
        rw [evalAttn_one_apply _ _ _ ⟨0, by omega⟩, TransformerLayer.toNonUniform_heads]
        -- Identify the unique matching position `jMatch` and target `(qTag, qIdx)`
        by_cases hs0 : s = 0
        · subst hs0
          let jMatch := tokenPos P hn ⟨1, by omega⟩ ⟨0, P.tokenCount_pos _⟩
          have hj_mask : jMatch ∈ attnMask true lastTok := by
            rw [attnMask_true_eq, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, le_of_lt (tokenPos_lt_last P hn hn0 (by dsimp only; omega) _)⟩
          have hq_last : ∀ b : Fin D, X 0 (by omega) lastTok ⟨D + 1 + b.val, by omega⟩ =
              if pairBits B 1 0 b then 1 else 0 := by simpa using hqry (by omega)
          have hscore_j : attnScore (head0.toNonUniform n) (X 0 (by omega)) lastTok jMatch = 0 := by
            have hsc := attnScore_mkRetrievalHead (D := D) (Vw := 1) (extra := 2) τ
              (X 0 (by omega)) lastTok jMatch (pairBits B 1 0) (pairBits B 1 0)
              (by rw [hlow lastTok ⟨0, by omega⟩ (by dsimp only; omega)]; exact hx₀_bias lastTok)
              (by rw [hlow jMatch ⟨0, by omega⟩ (by dsimp only; omega)]; exact hx₀_bias jMatch)
              hq_last (fun b ↦ by
                rw [hlow jMatch ⟨1 + b.val, by omega⟩
                  (by have := b.isLt; dsimp only [D] at this; dsimp only; omega)]
                exact hx₀_tok1.1 b)
            rw [show head0 = mkRetrievalHead D 1 2 τ from rfl, hsc]
            exact binaryKey_inner_eq_zero τ _
          have hV_j :
              ((head0.toNonUniform n).V jMatch).mulVec (X 0 (by omega) jMatch) ⟨0, by omega⟩ =
              ((P.partialComp x 0 (by omega)).val : ℝ) := by
            rw [AttentionHead.toNonUniform_V,
                mulVec_V_mkRetrievalHead D 1 2 τ _ ⟨0, by omega⟩ (by dsimp only; omega),
                hidx0, hval jMatch, hx₀_tok1.2, SeqCompParams.partialComp_zero]
          have hval_lt : 2 * ((P.partialComp x 0 (by omega)).val * 2 ^ 0) < 2 ^ p := by
            have h1 : (P.partialComp x 0 (by omega)).val < n :=
              lt_of_lt_of_le (lt_trans (P.partialComp x 0 (by omega)).isLt
                (N_lt_promptLen P (by omega))) hn
            omega
          refine evalHead_retrieval_unique (head0.toNonUniform n) (X 0 (by omega)) lastTok jMatch
            ⟨0, by omega⟩ hj_mask (P.partialComp x 0 (by omega)).val n ⟨hscore_j, hV_j⟩ ?_
            (by simpa using h2_lt) hval_lt
          intro t _ htne
          obtain ⟨tag, idx, htag, hidx, hkey, hiff1, _⟩ := hx₀_has_key t
          have hne_key : pairBits B 1 0 ≠ pairBits B tag idx := by
            intro heq
            have h1 := (pairBits_eq_iff
              (lt_of_le_of_lt (by have := add_two_le_promptLen P; omega) hn_lt)
              (by positivity) htag hidx).mp heq
            exact htne (hiff1.mp ⟨h1.1.symm, h1.2.symm⟩)
          refine ⟨?_, ?_, ?_⟩
          · have hsc := attnScore_mkRetrievalHead (D := D) (Vw := 1) (extra := 2) τ
              (X 0 (by omega)) lastTok t (pairBits B 1 0) (pairBits B tag idx)
              (by rw [hlow lastTok ⟨0, by omega⟩ (by dsimp only; omega)]; exact hx₀_bias lastTok)
              (by rw [hlow t ⟨0, by omega⟩ (by dsimp only; omega)]; exact hx₀_bias t)
              hq_last (fun b ↦ by
                rw [hlow t ⟨1 + b.val, by omega⟩
                  (by have := b.isLt; dsimp only [D] at this; dsimp only; omega)]
                exact hkey b)
            rw [show head0 = mkRetrievalHead D 1 2 τ from rfl, hsc]
            exact (binaryKey_inner_le_neg hτ_nonneg hne_key).trans_eq (by simp [τ])
          · rw [AttentionHead.toNonUniform_V,
                mulVec_V_mkRetrievalHead D 1 2 τ _ ⟨0, by omega⟩ (by dsimp only; omega),
                hidx0, hval t]
            exact (hx₀_val_bounds t).1
          · rw [AttentionHead.toNonUniform_V,
                mulVec_V_mkRetrievalHead D 1 2 τ _ ⟨0, by omega⟩ (by dsimp only; omega),
                hidx0, hval t]
            exact (hx₀_val_bounds t).2
        · -- `1 ≤ s ≤ L`: retrieve from player `s + 1 = (s - 1) + 2`
          have hs1 : 1 ≤ s := by omega
          have hsm1 : s - 1 < L := by omega
          let uMatch : Fin (P.N (s - 1)) :=
            if hs1' : s = 1 then
              Fin.cast (show P.m = P.N (s - 1) by
                rw [← SeqCompParams.N_zero P]; exact congrArg P.N (by omega))
                (P.getZ0 x)
            else
              Fin.cast (congrArg P.N (by omega))
                (P.pairIdx (s - 2) (by omega)
                  (P.partialComp x (s - 1) (by omega), P.getQuery x ⟨s - 2, by omega⟩))
          have hret_eq : P.getFn x (s - 1) hsm1 uMatch = P.partialComp x s (by omega) := by
            by_cases hs1' : s = 1
            · subst hs1'
              simp only [uMatch, ↓reduceDIte]
              exact (P.partialComp_one x (by omega)).symm
            · simp only [uMatch, hs1', ↓reduceDIte]
              cases s with
              | zero => omega
              | succ s' =>
                cases s' with
                | zero => omega
                | succ k =>
                  exact (congrArg (P.getFn x (k + 1) _) (Fin.ext rfl)).trans
                    (P.partialComp_succ_succ x k (by omega)).symm
          let jMatch := tokenPos P hn ⟨(s - 1) + 2, by omega⟩
            (Fin.cast (P.tokenCount_add_two (s - 1) (by omega)).symm uMatch)
          have hj_mask : jMatch ∈ attnMask true lastTok := by
            rw [attnMask_true_eq, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, le_of_lt (tokenPos_lt_last P hn hn0 (by dsimp only; omega) _)⟩
          have hq_last : ∀ b : Fin D, X s (by omega) lastTok ⟨D + 1 + b.val, by omega⟩ =
              if pairBits B ((s - 1) + 2) uMatch.val b then 1 else 0 := by
            intro b
            have hq := hqry (by omega) b
            by_cases hs1' : s = 1
            · subst hs1'; simpa [uMatch] using hq
            · have hs_eq : s + 1 = (s - 1) + 2 := by omega
              simpa [hs0, hs1', uMatch, hs_eq] using hq
          have hscore_j : attnScore (head0.toNonUniform n) (X s (by omega)) lastTok jMatch = 0 := by
            have hsc := attnScore_mkRetrievalHead (D := D) (Vw := 1) (extra := 2) τ
              (X s (by omega)) lastTok jMatch
              (pairBits B ((s - 1) + 2) uMatch.val) (pairBits B ((s - 1) + 2) uMatch.val)
              (by rw [hlow lastTok ⟨0, by omega⟩ (by dsimp only; omega)]; exact hx₀_bias lastTok)
              (by rw [hlow jMatch ⟨0, by omega⟩ (by dsimp only; omega)]; exact hx₀_bias jMatch)
              hq_last (fun b ↦ by
                rw [hlow jMatch ⟨1 + b.val, by omega⟩
                  (by have := b.isLt; dsimp only [D] at this; dsimp only; omega)]
                exact (hx₀_tokFn (s - 1) hsm1 uMatch).1 b)
            rw [show head0 = mkRetrievalHead D 1 2 τ from rfl, hsc]
            exact binaryKey_inner_eq_zero τ _
          have hV_j :
              ((head0.toNonUniform n).V jMatch).mulVec (X s (by omega) jMatch) ⟨0, by omega⟩ =
              ((P.partialComp x s (by omega)).val : ℝ) := by
            rw [AttentionHead.toNonUniform_V,
                mulVec_V_mkRetrievalHead D 1 2 τ _ ⟨0, by omega⟩ (by dsimp only; omega),
                hidx0, hval jMatch, (hx₀_tokFn (s - 1) hsm1 uMatch).2, hret_eq]
          have hval_lt : 2 * ((P.partialComp x s (by omega)).val * 2 ^ 0) < 2 ^ p := by
            have h1 : (P.partialComp x s (by omega)).val < n :=
              lt_of_lt_of_le (lt_trans (P.partialComp x s (by omega)).isLt
                (N_lt_promptLen P hsm1)) hn
            omega
          refine evalHead_retrieval_unique (head0.toNonUniform n) (X s (by omega)) lastTok jMatch
            ⟨0, by omega⟩ hj_mask (P.partialComp x s (by omega)).val n ⟨hscore_j, hV_j⟩ ?_
            (by simpa using h2_lt) hval_lt
          intro t _ htne
          obtain ⟨tag, idx, htag, hidx, hkey, _, hiffFn⟩ := hx₀_has_key t
          have hs2_lt : (s - 1) + 2 < 2 ^ B :=
            lt_of_le_of_lt (by have := add_two_le_promptLen P; omega) hn_lt
          have hu_lt : uMatch.val < 2 ^ B :=
            lt_trans (lt_of_lt_of_le (lt_trans uMatch.isLt (N_lt_promptLen P hsm1)) hn) hn_lt
          have hne_key : pairBits B ((s - 1) + 2) uMatch.val ≠ pairBits B tag idx := by
            intro heq
            have h1 := (pairBits_eq_iff hs2_lt hu_lt htag hidx).mp heq
            exact htne ((hiffFn (s - 1) hsm1 uMatch).mp ⟨h1.1.symm, h1.2.symm⟩)
          refine ⟨?_, ?_, ?_⟩
          · have hsc := attnScore_mkRetrievalHead (D := D) (Vw := 1) (extra := 2) τ
              (X s (by omega)) lastTok t
              (pairBits B ((s - 1) + 2) uMatch.val) (pairBits B tag idx)
              (by rw [hlow lastTok ⟨0, by omega⟩ (by dsimp only; omega)]; exact hx₀_bias lastTok)
              (by rw [hlow t ⟨0, by omega⟩ (by dsimp only; omega)]; exact hx₀_bias t)
              hq_last (fun b ↦ by
                rw [hlow t ⟨1 + b.val, by omega⟩
                  (by have := b.isLt; dsimp only [D] at this; dsimp only; omega)]
                exact hkey b)
            rw [show head0 = mkRetrievalHead D 1 2 τ from rfl, hsc]
            exact (binaryKey_inner_le_neg hτ_nonneg hne_key).trans_eq (by simp [τ])
          · rw [AttentionHead.toNonUniform_V,
                mulVec_V_mkRetrievalHead D 1 2 τ _ ⟨0, by omega⟩ (by dsimp only; omega),
                hidx0, hval t]
            exact (hx₀_val_bounds t).1
          · rw [AttentionHead.toNonUniform_V,
                mulVec_V_mkRetrievalHead D 1 2 τ _ ⟨0, by omega⟩ (by dsimp only; omega),
                hidx0, hval t]
            exact (hx₀_val_bounds t).2
      -- Now verify all 5 invariant clauses at `s + 1`!
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro t j hj
        rw [hXsucc t]; dsimp only [T]
        rw [updateQueryPayload_low B 3 _ _ _ _ hj, hlow t j hj]
      · intro t
        rw [hXsucc t]; dsimp only [T]
        exact (updateQueryPayload_payload B 3 (X s (by omega) t) _ _ _ ⟨0, by omega⟩).trans
          (by simp [hval t])
      · rw [hXsucc lastTok]; dsimp only [T]
        exact (updateQueryPayload_payload B 3 (X s (by omega) lastTok) _ _ _ ⟨1, by omega⟩).trans
          (by simp [hwid])
      · intro hsL
        dsimp only
        intro b
        rw [hXsucc lastTok]; dsimp only [T]
        rw [updateQueryPayload_qry B 3, hret, hwid, Nat.floor_natCast, Nat.floor_natCast]
        have hnq : decNextQuery P s (P.partialComp x s (by omega)).val
            (Fintype.equivFin P.Query (P.getQuery x)).val =
            (if hs0' : s + 1 = 0 then (1, 0)
             else if hs1' : s + 1 = 1 then (2, (P.getZ0 x).val)
             else (s + 1 + 1, (P.pairIdx (s + 1 - 2) (by omega)
               (P.partialComp x (s + 1 - 1) (by omega),
                P.getQuery x ⟨s + 1 - 2, by omega⟩)).val)) := by
          unfold decNextQuery
          by_cases hs0 : s = 0
          · subst hs0; simp [SeqCompParams.partialComp_zero]
          · have hs1 : s + 1 ≠ 0 := by omega
            have hs1' : s + 1 ≠ 1 := by omega
            have hsL' : s < L := by omega
            have hwf : (Fintype.equivFin P.Query (P.getQuery x)).val < Fintype.card P.Query :=
              (Fintype.equivFin P.Query (P.getQuery x)).isLt
            have hvf : (P.partialComp x s (by omega)).val < P.N (s - 1) :=
              (P.partialComp x s (by omega)).isLt
            simp only [hs0, hs1, hs1', hsL', hwf, hvf, ↓reduceDIte]
            refine Prod.ext (by omega) ?_
            have hw_dec : (Fintype.equivFin P.Query).symm
                ⟨(Fintype.equivFin P.Query (P.getQuery x)).val, hwf⟩ = P.getQuery x := by
              simp
            simp only [hw_dec, Fin.eta]
            rfl
        rw [hnq]
      · intro _
        rw [hXsucc lastTok]; dsimp only [T]
        exact (updateQueryPayload_payload B 3 (X s (by omega) lastTok) _ _ _ ⟨2, by omega⟩).trans
          (by
            have h20 : (2 : ℕ) ≠ 0 := by omega
            have h21 : (2 : ℕ) ≠ 1 := by omega
            dsimp only; simp only [h20, h21, ↓reduceIte]; exact hret)
  -- Apply `hinv` at `s = L + 1` to finish `E.readout`!
  have hfinal := (hinv (L + 1) le_rfl).2.2.2.2 (by omega)
  rw [evalDecoder_eq]
  change E.readout (X (L + 1) le_rfl lastTok) = P.seqComp x
  dsimp only [E]
  rw [hfinal, Nat.floor_natCast]
  have hlt : (P.partialComp x L le_rfl).val < P.N (L - 1) := (P.partialComp x L le_rfl).isLt
  change (if h : (P.partialComp x L le_rfl).val < P.N (L - 1) then
    ⟨(P.partialComp x L le_rfl).val, h⟩ else ⟨0, P.N_pos _⟩) = P.seqComp x
  simp only [hlt, ↓reduceDIte]
  rw [SeqCompParams.seqComp_eq_partialComp]

/-- **Corollary 1.2** (`cor:depth-size`, Depth-size tradeoff):
For any `L ≥ 1` and prompt length `n ≥ 2^(32 * L^2 * 8^L)`, there exists a single `L`-sequential
function composition task `P` (fitting in `n` tokens) such that:
1. a uniform `(L + 1)`-layer decoder-only Transformer with `H = 1`,
   `d = 4 * Nat.clog 2 (n + 1) + 4` (`O(log n)`), and `p = Nat.clog 2 (n + 1) + 2` (`O(log n)`)
   solves `P`, while
2. no `L`-layer (even position-dependent) decoder-only Transformer with `1 ≤ H, d, p` and
   `(H * d * p)^(2^(4 * L)) ≤ n` solves `P`. -/
theorem cor_depth_size {L n : ℕ} (hL : 1 ≤ L) (hnL : 2 ^ (32 * L ^ 2 * 8 ^ L) ≤ n) :
    ∃ (P : SeqCompParams L), P.promptLen ≤ n ∧
      (∃ (T : Transformer (L + 1) 1 (4 * Nat.clog 2 (n + 1) + 4) (Nat.clog 2 (n + 1) + 2) 0)
         (E : SeqCompEncoding P n 1 (4 * Nat.clog 2 (n + 1) + 4)),
         DecoderSolves P T E
           (lt_of_lt_of_le (by have := Nat.one_le_pow (32 * L ^ 2 * 8 ^ L) 2 (by norm_num); omega)
             hnL)) ∧
      (∀ (H d p f : ℕ), 1 ≤ H → 1 ≤ d → 1 ≤ p → (H * d * p) ^ (2 ^ (4 * L)) ≤ n →
        ∀ (T : NonUniformTransformer n L H d p f) (E : SeqCompEncoding P n H d) (hn0 : 0 < n),
          ¬ NonUniformDecoderSolves P T E hn0) := by
  obtain ⟨P, hplen, hlb⟩ := thm_main_uniform_task hL hnL
  obtain ⟨T, E, hsol⟩ := depth_plus_one_decoder_solves hL P hplen
  exact ⟨P, hplen, ⟨T, E, hsol⟩, hlb⟩


/-! ## Application 3: Provable Benefits of Chain of Thought (`cor:cot`) -/

/-- **Appendix A (Upper Bound for Corollary 1.4)**:
For every `L ≥ 1` and every `P : SeqCompParams L` fitting in `n + 1` tokens (`P.promptLen ≤ n + 1`),
there exists a uniform `1`-layer decoder-only Transformer with `H = 1`,
`d = 4 * Nat.clog 2 (n + 2) + 5` (`O(log n)`), and `p = Nat.clog 2 (n + 2) + 2` (`O(log n)`)
that solves `P` exactly using `L` Chain-of-Thought steps. -/
theorem one_layer_cot_solves {L n : ℕ} (hL : 1 ≤ L) (P : SeqCompParams L)
    (hn : P.promptLen ≤ n + 1) :
    let B := Nat.clog 2 (n + 2)
    let d := 4 * B + 5
    let p := B + 2
    ∃ (T : Transformer 1 1 d p 0) (E : SeqCompEncoding P (n + 1) 1 d),
      CoTSolves P T L E := by
  classical
  dsimp only
  let B := Nat.clog 2 (n + 2)
  let D := 2 * B
  let d := 2 * D + 1 + 4
  let p := B + 2
  have hd_eq : 4 * B + 5 = d := by omega
  have hn0 : 0 < n + 1 := Nat.succ_pos n
  have hn1_lt : n + 1 < 2 ^ B := by
    have h : n + 2 ≤ 2 ^ B := Nat.le_pow_clog (by norm_num) (n + 2)
    omega
  have h2n_lt : 2 * (n + 1) < 2 ^ p := by
    have hp2 : 2 ^ p = 4 * 2 ^ B := by simp only [p, pow_add]; ring
    omega
  have h2_lt : 2 < 2 ^ p := by
    have : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by norm_num)
    have hp2 : 2 ^ p = 4 * 2 ^ B := by simp only [p, pow_add]; ring
    omega
  let τ : ℝ := ((Nat.clog 2 (n + 2) + 2 : ℕ) : ℝ) * Real.log 2
  have hτ_nonneg : 0 ≤ τ :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  -- Single uniform head (`H = 1`) reading payload slot 0 (`val`)
  let head0 : AttentionHead 1 d := mkRetrievalHead D 1 3 τ
  -- Payload slots (`Fin 4`): `0 = val`, `1 = wId`, `2 = cur`, `3 = step`
  -- Each generated CoT token writes dummy key `(0, 0)` and `val = 0` so future steps never match.
  let T : Transformer 1 1 d p 0 :=
    { layers := fun _ ↦
        { heads := fun _ ↦ head0
          mlp := fun prev attn ↦
            let s := ⌊prev ⟨2 * D + 1 + 3, by omega⟩⌋₊
            let v := ⌊attn ⟨0, by omega⟩⌋₊
            let wid := ⌊prev ⟨2 * D + 1 + 1, by omega⟩⌋₊
            let nq := decNextQuery P s v wid
            mkTokenVec B 4 0 0 nq.1 nq.2 fun c ↦
              if c.val = 0 then 0
              else if c.val = 1 then prev ⟨2 * D + 1 + 1, by omega⟩
              else if c.val = 2 then attn ⟨0, by omega⟩
              else ((s + 1 : ℕ) : ℝ) } }
  let E : SeqCompEncoding P (n + 1) 1 d :=
    { pad := fun _ ↦ mkTokenVec B 4 0 0 0 0 (fun _ ↦ 0)
      emb := fun i xi u ↦
        match hi : i.val with
        | 0 =>
          have hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi
          let w : P.Query := cast (congrArg P.PlayerInput hi0) xi
          mkTokenVec B 4 0 0 1 0 fun c ↦
            if c.val = 1 then ((Fintype.equivFin P.Query w).val : ℝ) else 0
        | 1 =>
          have hi1 : i = ⟨1, by clear * - hL; omega⟩ := Fin.ext hi
          let z₀ : Fin P.m := cast (congrArg P.PlayerInput hi1) xi
          mkTokenVec B 4 1 0 0 0 fun c ↦
            if c.val = 0 then (z₀.val : ℝ) else 0
        | k + 2 =>
          have hk : k < L := by omega
          have hik : i = ⟨k + 2, by omega⟩ := Fin.ext hi
          let fk : Fin (P.N k) → Fin (P.N k) := cast (congrArg P.PlayerInput hik) xi
          let uk : Fin (P.N k) := Fin.cast (P.tokenCount_of_val_add_two hi) u
          mkTokenVec B 4 (k + 2) u.val 0 0 fun c ↦
            if c.val = 0 then ((fk uk).val : ℝ) else 0
      readout := fun v ↦
        let ans := ⌊v ⟨2 * D + 1 + 2, by omega⟩⌋₊
        if h : ans < P.N (L - 1) then ⟨ans, h⟩ else ⟨0, P.N_pos _⟩ }
  rw [hd_eq]
  refine ⟨T, E, (cotSolves_iff P T L E).mpr ?_⟩
  intro x
  let x₀ := E.buildPrompt x
  -- Establish initial prompt properties on `Fin (n + 1)`
  have hx₀_bias : ∀ t : Fin (n + 1), x₀ t ⟨0, by omega⟩ = 1 := by
    intro t
    rcases eq_pad_or_tokenPos P hn t with hpad | ⟨i, u, rfl⟩
    · dsimp only [x₀]; rw [buildPrompt_apply]; simp only [hpad, ↓reduceDIte, E]
      exact mkTokenVec_zero B 4 0 0 0 0 _
    · rcases i with ⟨iv, hiv⟩
      dsimp only [x₀]; rw [buildPrompt_tokenPos]; dsimp only [E]
      cases iv with
      | zero => exact mkTokenVec_zero B 4 _ _ _ _ _
      | succ j => cases j with
        | zero => exact mkTokenVec_zero B 4 _ _ _ _ _
        | succ k => exact mkTokenVec_zero B 4 _ _ _ _ _
  have hx₀_tok0 :
      (∀ k : Fin D, x₀ (Fin.last n) ⟨1 + k.val, by omega⟩ = if pairBits B 0 0 k then 1 else 0) ∧
      (∀ k : Fin D, x₀ (Fin.last n) ⟨D + 1 + k.val, by omega⟩ = if pairBits B 1 0 k then 1 else 0) ∧
      x₀ (Fin.last n) ⟨2 * D + 1, by omega⟩ = 0 ∧
      x₀ (Fin.last n) ⟨2 * D + 1 + 1, by omega⟩ =
        ((Fintype.equivFin P.Query (P.getQuery x)).val : ℝ) ∧
      x₀ (Fin.last n) ⟨2 * D + 1 + 3, by omega⟩ = 0 := by
    have hlast : Fin.last n = tokenPos P hn ⟨0, Nat.zero_lt_succ _⟩
        ⟨0, P.tokenCount_pos _⟩ := by
      rw [tokenPos_zero_eq_last P hn hn0]; ext; simp [Fin.last]
    dsimp only [x₀]; rw [hlast, buildPrompt_tokenPos]; dsimp only [E]
    refine ⟨fun k ↦ mkTokenVec_key B 4 0 0 1 0 _ k,
      fun k ↦ mkTokenVec_qry B 4 0 0 1 0 _ k, ?_, ?_, ?_⟩
    · exact (mkTokenVec_payload B 4 0 0 1 0 _ ⟨0, by omega⟩).trans (by simp)
    · exact (mkTokenVec_payload B 4 0 0 1 0 _ ⟨1, by omega⟩).trans (by
        dsimp only; simp only [↓reduceIte, SeqCompParams.getQuery_eq]; rfl)
    · exact (mkTokenVec_payload B 4 0 0 1 0 _ ⟨3, by omega⟩).trans (by simp)
  have hx₀_tok1 :
      let t1 := tokenPos P hn ⟨1, by omega⟩ ⟨0, P.tokenCount_pos _⟩
      (∀ k : Fin D, x₀ t1 ⟨1 + k.val, by omega⟩ = if pairBits B 1 0 k then 1 else 0) ∧
      x₀ t1 ⟨2 * D + 1, by omega⟩ = ((P.getZ0 x).val : ℝ) := by
    dsimp only [x₀]; rw [buildPrompt_tokenPos]; dsimp only [E]
    refine ⟨fun k ↦ mkTokenVec_key B 4 1 0 0 0 _ k, ?_⟩
    exact (mkTokenVec_payload B 4 1 0 0 0 _ ⟨0, by omega⟩).trans (by
      dsimp only; simp only [↓reduceIte, SeqCompParams.getZ0_eq]; rfl)
  have hx₀_tokFn : ∀ (k : ℕ) (hk : k < L) (u : Fin (P.N k)),
      let tk := tokenPos P hn ⟨k + 2, by omega⟩
        (Fin.cast (P.tokenCount_add_two k (by omega)).symm u)
      (∀ b : Fin D, x₀ tk ⟨1 + b.val, by omega⟩ = if pairBits B (k + 2) u.val b then 1 else 0) ∧
      x₀ tk ⟨2 * D + 1, by omega⟩ = ((P.getFn x k hk u).val : ℝ) := by
    intro k hk u
    dsimp only [x₀]; rw [buildPrompt_tokenPos]; dsimp only [E]
    refine ⟨fun b ↦ mkTokenVec_key B 4 (k + 2) u.val 0 0 _ b, ?_⟩
    exact (mkTokenVec_payload B 4 (k + 2) u.val 0 0 _ ⟨0, by omega⟩).trans (by
      dsimp only; simp only [↓reduceIte, SeqCompParams.getFn_eq]; rfl)
  have hx₀_pad : ∀ t : Fin (n + 1), t.val < n + 1 - P.promptLen →
      (∀ k : Fin D, x₀ t ⟨1 + k.val, by omega⟩ = if pairBits B 0 0 k then 1 else 0) ∧
      x₀ t ⟨2 * D + 1, by omega⟩ = 0 := by
    intro t hpad
    dsimp only [x₀]; rw [buildPrompt_apply]; simp only [hpad, ↓reduceDIte, E]
    exact ⟨fun k ↦ mkTokenVec_key B 4 0 0 0 0 _ k, mkTokenVec_payload B 4 0 0 0 0 _ ⟨0, by omega⟩⟩
  have hx₀_val_bounds : ∀ t : Fin (n + 1), 0 ≤ x₀ t ⟨2 * D + 1, by omega⟩ ∧
      x₀ t ⟨2 * D + 1, by omega⟩ ≤ ((n + 1 : ℕ) : ℝ) := by
    intro t
    rcases eq_pad_or_tokenPos P hn t with hpad | ⟨i, u, rfl⟩
    · rw [(hx₀_pad t hpad).2]; exact ⟨le_rfl, Nat.cast_nonneg _⟩
    · cases hi : i.val with
      | zero =>
        have hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi; subst hi0
        have hu0 : u = ⟨0, P.tokenCount_pos _⟩ :=
          Fin.ext (by have := lt_of_lt_of_eq u.isLt P.tokenCount_zero; omega)
        subst hu0
        have hlast : tokenPos P hn ⟨0, Nat.zero_lt_succ _⟩
            ⟨0, P.tokenCount_pos _⟩ = Fin.last n := by
          rw [tokenPos_zero_eq_last P hn hn0]; ext; simp [Fin.last]
        rw [hlast, hx₀_tok0.2.2.1]; exact ⟨le_rfl, Nat.cast_nonneg _⟩
      | succ j => cases j with
        | zero =>
          have hi1 : i = ⟨1, by clear * - hL; omega⟩ := Fin.ext hi; subst hi1
          have hu0 : u = ⟨0, P.tokenCount_pos _⟩ :=
            Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq u.isLt P.tokenCount_one))
          subst hu0
          rw [hx₀_tok1.2]
          refine ⟨Nat.cast_nonneg _, ?_⟩
          have hlt : (P.getZ0 x).val < n + 1 :=
            lt_of_lt_of_le (lt_trans (P.getZ0 x).isLt (N_lt_promptLen P (k := 0) (by omega))) hn
          exact_mod_cast le_of_lt hlt
        | succ k =>
          have hk : k < L := by have := i.isLt; omega
          have hik : i = ⟨k + 2, by clear * - hk; omega⟩ := Fin.ext hi; subst hik
          let u' : Fin (P.N k) := Fin.cast (P.tokenCount_add_two k (by omega)) u
          have hu_eq : u = Fin.cast (P.tokenCount_add_two k (by omega)).symm u' := by ext; rfl
          rw [hu_eq, (hx₀_tokFn k hk u').2]
          refine ⟨Nat.cast_nonneg _, ?_⟩
          have hlt : (P.getFn x k hk u').val < n + 1 :=
            lt_of_lt_of_le (lt_trans (P.getFn x k hk u').isLt (N_lt_promptLen P hk)) hn
          exact_mod_cast le_of_lt hlt
  have hx₀_has_key : ∀ t : Fin (n + 1), ∃ tag idx : ℕ, tag < 2 ^ B ∧ idx < 2 ^ B ∧
      (∀ b : Fin D, x₀ t ⟨1 + b.val, by omega⟩ = if pairBits B tag idx b then 1 else 0) ∧
      (tag = 1 ∧ idx = 0 ↔
        t = tokenPos P hn ⟨1, by omega⟩ ⟨0, P.tokenCount_pos _⟩) ∧
      (∀ (k : ℕ) (hk : k < L) (u : Fin (P.N k)),
        (tag = k + 2 ∧ idx = u.val ↔
          t = tokenPos P hn ⟨k + 2, by omega⟩
            (Fin.cast (P.tokenCount_add_two k (by omega)).symm u))) := by
    intro t
    rcases eq_pad_or_tokenPos P hn t with hpad | ⟨i, u, rfl⟩
    · refine ⟨0, 0, by positivity, by positivity, (hx₀_pad t hpad).1, ?_, ?_⟩
      · constructor
        · intro h; omega
        · intro ht; have := blockStart_ge_pad P (n + 1) ⟨1, by omega⟩
          rw [ht, tokenPos_val] at hpad; omega
      · intro k hk u; constructor
        · intro h; omega
        · intro ht; have := blockStart_ge_pad P (n + 1) ⟨k + 2, by omega⟩
          rw [ht, tokenPos_val] at hpad; omega
    · cases hi : i.val with
      | zero =>
        have hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi; subst hi0
        have hu0 : u = ⟨0, P.tokenCount_pos _⟩ :=
          Fin.ext (by have := lt_of_lt_of_eq u.isLt P.tokenCount_zero; omega)
        subst hu0
        have hlast : tokenPos P hn ⟨0, Nat.zero_lt_succ _⟩
            ⟨0, P.tokenCount_pos _⟩ = Fin.last n := by
          rw [tokenPos_zero_eq_last P hn hn0]; ext; simp [Fin.last]
        rw [hlast]
        refine ⟨0, 0, by positivity, by positivity, hx₀_tok0.1, ?_, ?_⟩
        · constructor
          · intro h; omega
          · intro ht; rw [← hlast] at ht
            have := (tokenPos_injective P hn ht).1; exact absurd (congrArg Fin.val this) (by simp)
        · intro k hk u'; constructor
          · intro h; omega
          · intro ht; rw [← hlast] at ht
            have := (tokenPos_injective P hn ht).1; exact absurd (congrArg Fin.val this) (by simp)
      | succ j => cases j with
        | zero =>
          have hi1 : i = ⟨1, by clear * - hL; omega⟩ := Fin.ext hi; subst hi1
          have hu0 : u = ⟨0, P.tokenCount_pos _⟩ :=
            Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq u.isLt P.tokenCount_one))
          subst hu0
          refine ⟨1, 0,
            lt_of_le_of_lt (by have := add_two_le_promptLen P; omega) hn1_lt, by positivity,
            hx₀_tok1.1, ⟨fun _ ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩⟩, ?_⟩
          intro k hk u'; constructor
          · intro h; omega
          · intro ht; have := (tokenPos_injective P hn ht).1
            exact absurd (congrArg Fin.val this) (by simp)
        | succ k =>
          have hk : k < L := by have := i.isLt; omega
          have hik : i = ⟨k + 2, by clear * - hk; omega⟩ := Fin.ext hi; subst hik
          let u' : Fin (P.N k) := Fin.cast (P.tokenCount_add_two k (by omega)) u
          have hu_eq : u = Fin.cast (P.tokenCount_add_two k (by omega)).symm u' := by ext; rfl
          rw [hu_eq]
          have hk2_lt : k + 2 < 2 ^ B :=
            lt_of_le_of_lt (by have := add_two_le_promptLen P; omega) hn1_lt
          have hu_lt : u'.val < 2 ^ B :=
            lt_trans (lt_of_lt_of_le (lt_trans u'.isLt (N_lt_promptLen P hk)) hn) hn1_lt
          refine ⟨k + 2, u'.val, hk2_lt, hu_lt, (hx₀_tokFn k hk u').1, ?_, ?_⟩
          · constructor
            · intro h; omega
            · intro ht; have := (tokenPos_injective P hn ht).1
              exact absurd (congrArg Fin.val this) (by simp)
          · intro k' hk' u''; constructor
            · rintro ⟨hk_eq, hu_v⟩
              have : k = k' := by omega
              subst this; congr 1; ext; exact hu_v
            · intro ht
              obtain ⟨hi_eq, hu_v⟩ := tokenPos_injective P hn ht
              have hkv := congrArg Fin.val hi_eq
              dsimp only at hkv hu_v
              exact ⟨hkv, hu_v⟩
  -- Key helper: evaluating `T.evalDecoder` at the last token of a valid CoT sequence at step `s`
  have hstep_eval : ∀ (s : ℕ) (hs : s ≤ L) (seq : Fin (n + s + 1) → Fin (1 * d) → ℝ),
      (∀ (t : Fin (n + s + 1)) (ht : t.val < n + 1), seq t = x₀ ⟨t.val, ht⟩) →
      (∀ (t : Fin (n + s + 1)), n + 1 ≤ t.val →
        seq t ⟨0, by omega⟩ = 1 ∧
        (∀ b : Fin D, seq t ⟨1 + b.val, by omega⟩ = if pairBits B 0 0 b then 1 else 0) ∧
        seq t ⟨2 * D + 1, by omega⟩ = 0) →
      seq (Fin.last (n + s)) ⟨2 * D + 1 + 1, by omega⟩ =
        ((Fintype.equivFin P.Query (P.getQuery x)).val : ℝ) →
      seq (Fin.last (n + s)) ⟨2 * D + 1 + 3, by omega⟩ = (s : ℝ) →
      (let qPair : ℕ × ℕ :=
        if hs0 : s = 0 then (1, 0)
        else if hs1 : s = 1 then (2, (P.getZ0 x).val)
        else (s + 1, (P.pairIdx (s - 2) (by omega)
          (P.partialComp x (s - 1) (by omega), P.getQuery x ⟨s - 2, by omega⟩)).val)
       ∀ b : Fin D, seq (Fin.last (n + s)) ⟨D + 1 + b.val, by omega⟩ =
         if pairBits B qPair.1 qPair.2 b then 1 else 0) →
      let out := T.evalDecoder seq (Fin.last (n + s))
      out ⟨0, by omega⟩ = 1 ∧
      (∀ b : Fin D, out ⟨1 + b.val, by omega⟩ = if pairBits B 0 0 b then 1 else 0) ∧
      out ⟨2 * D + 1, by omega⟩ = 0 ∧
      out ⟨2 * D + 1 + 1, by omega⟩ = ((Fintype.equivFin P.Query (P.getQuery x)).val : ℝ) ∧
      out ⟨2 * D + 1 + 2, by omega⟩ = ((P.partialComp x s hs).val : ℝ) ∧
      out ⟨2 * D + 1 + 3, by omega⟩ = ((s + 1 : ℕ) : ℝ) ∧
      (∀ hs1 : s + 1 ≤ L,
        let nqPair : ℕ × ℕ :=
          if hs1' : s + 1 = 1 then (2, (P.getZ0 x).val)
          else (s + 2, (P.pairIdx (s - 1) (by omega)
            (P.partialComp x s hs, P.getQuery x ⟨s - 1, by omega⟩)).val)
        ∀ b : Fin D, out ⟨D + 1 + b.val, by omega⟩ =
          if pairBits B nqPair.1 nqPair.2 b then 1 else 0) := by
    intro s hs seq hpref hsuf hwid hst hqry
    have hseq_bias : ∀ t : Fin (n + s + 1), seq t ⟨0, by omega⟩ = 1 := by
      intro t
      by_cases ht : t.val < n + 1
      · rw [hpref t ht]; exact hx₀_bias _
      · exact (hsuf t (by omega)).1
    have hidx0 : (⟨2 * D + 1 + (⟨0, by omega⟩ : Fin d).val, by dsimp only; omega⟩ : Fin (1 * d)) =
        ⟨2 * D + 1, by omega⟩ := Fin.ext (by simp)
    have hret : evalAttn p 0 true ((T.layers 0).toNonUniform (n + s + 1)) seq
        (Fin.last (n + s)) ⟨0, by omega⟩ = ((P.partialComp x s hs).val : ℝ) := by
      rw [evalAttn_one_apply _ _ _ ⟨0, by omega⟩, TransformerLayer.toNonUniform_heads]
      by_cases hs0 : s = 0
      · subst hs0
        let j0 := tokenPos P hn ⟨1, by omega⟩ ⟨0, P.tokenCount_pos _⟩
        let jMatch : Fin (n + 0 + 1) := ⟨j0.val, by omega⟩
        have hj_mask : jMatch ∈ attnMask true (Fin.last (n + 0)) := by
          rw [attnMask_true_eq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, Fin.le_last _⟩
        have hq_last : ∀ b : Fin D, seq (Fin.last (n + 0)) ⟨D + 1 + b.val, by omega⟩ =
            if pairBits B 1 0 b then 1 else 0 := by simpa using hqry
        have hval_lt : 2 * ((P.partialComp x 0 hs).val * 2 ^ 0) < 2 ^ p := by
          have h1 : (P.partialComp x 0 hs).val < n + 1 :=
            lt_of_lt_of_le (lt_trans (P.partialComp x 0 hs).isLt (N_lt_promptLen P (by omega))) hn
          omega
        refine evalHead_retrieval_unique (head0.toNonUniform (n + 0 + 1)) seq
          (Fin.last (n + 0)) jMatch ⟨0, by omega⟩ hj_mask (P.partialComp x 0 hs).val (n + 1)
          ⟨?_, ?_⟩ ?_ (by simpa using h2_lt) hval_lt
        · have hsc := attnScore_mkRetrievalHead (D := D) (Vw := 1) (extra := 3) τ
            seq (Fin.last (n + 0)) jMatch (pairBits B 1 0) (pairBits B 1 0)
            (hseq_bias _) (hseq_bias _) hq_last
            (fun b ↦ by rw [hpref jMatch j0.isLt]; exact hx₀_tok1.1 b)
          rw [show head0 = mkRetrievalHead D 1 3 τ from rfl, hsc]
          exact binaryKey_inner_eq_zero τ _
        · rw [AttentionHead.toNonUniform_V,
              mulVec_V_mkRetrievalHead D 1 3 τ _ ⟨0, by omega⟩ (by dsimp only; omega),
              hpref jMatch j0.isLt, hidx0]
          have hj_eq : (⟨jMatch.val, j0.isLt⟩ : Fin (n + 1)) = j0 := Fin.ext rfl
          rw [hj_eq, hx₀_tok1.2, SeqCompParams.partialComp_zero]
        · intro t _ htne
          by_cases ht : t.val < n + 1
          · obtain ⟨tag, idx, htag, hidx, hkey, hiff1, _⟩ := hx₀_has_key ⟨t.val, ht⟩
            have hne_key : pairBits B 1 0 ≠ pairBits B tag idx := by
              intro heq
              have h1 := (pairBits_eq_iff
                (lt_of_le_of_lt (by have := add_two_le_promptLen P; omega) hn1_lt)
                (by positivity) htag hidx).mp heq
              have hteq : (⟨t.val, ht⟩ : Fin (n + 1)) = j0 := hiff1.mp ⟨h1.1.symm, h1.2.symm⟩
              exact htne (Fin.ext (congrArg Fin.val hteq))
            refine ⟨?_, ?_, ?_⟩
            · have hsc := attnScore_mkRetrievalHead (D := D) (Vw := 1) (extra := 3) τ
                seq (Fin.last (n + 0)) t (pairBits B 1 0) (pairBits B tag idx)
                (hseq_bias _) (hseq_bias _) hq_last
                (fun b ↦ by rw [hpref t ht]; exact hkey b)
              rw [show head0 = mkRetrievalHead D 1 3 τ from rfl, hsc]
              exact (binaryKey_inner_le_neg hτ_nonneg hne_key).trans_eq (by simp [τ])
            · rw [AttentionHead.toNonUniform_V,
                  mulVec_V_mkRetrievalHead D 1 3 τ _ ⟨0, by omega⟩ (by dsimp only; omega),
                  hpref t ht, hidx0]
              exact (hx₀_val_bounds _).1
            · rw [AttentionHead.toNonUniform_V,
                  mulVec_V_mkRetrievalHead D 1 3 τ _ ⟨0, by omega⟩ (by dsimp only; omega),
                  hpref t ht, hidx0]
              exact (hx₀_val_bounds _).2
          · have := t.isLt; omega
      · -- `1 ≤ s ≤ L`
        have hsm1 : s - 1 < L := by omega
        let uMatch : Fin (P.N (s - 1)) :=
          if hs1' : s = 1 then
            Fin.cast (show P.m = P.N (s - 1) by
              rw [← SeqCompParams.N_zero P]; exact congrArg P.N (by omega))
              (P.getZ0 x)
          else
            Fin.cast (congrArg P.N (by omega))
              (P.pairIdx (s - 2) (by omega)
                (P.partialComp x (s - 1) (by omega), P.getQuery x ⟨s - 2, by omega⟩))
        have hret_eq : P.getFn x (s - 1) hsm1 uMatch = P.partialComp x s hs := by
          by_cases hs1' : s = 1
          · subst hs1'; simp only [uMatch, ↓reduceDIte]
            exact (P.partialComp_one x (by omega)).symm
          · simp only [uMatch, hs1', ↓reduceDIte]
            cases s with
            | zero => omega
            | succ s' => cases s' with
              | zero => omega
              | succ k =>
                exact (congrArg (P.getFn x (k + 1) _) (Fin.ext rfl)).trans
                  (P.partialComp_succ_succ x k hs).symm
        let j0 := tokenPos P hn ⟨(s - 1) + 2, by omega⟩
          (Fin.cast (P.tokenCount_add_two (s - 1) (by omega)).symm uMatch)
        let jMatch : Fin (n + s + 1) := ⟨j0.val, by omega⟩
        have hj_mask : jMatch ∈ attnMask true (Fin.last (n + s)) := by
          rw [attnMask_true_eq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, Fin.le_last _⟩
        have hq_last : ∀ b : Fin D, seq (Fin.last (n + s)) ⟨D + 1 + b.val, by omega⟩ =
            if pairBits B ((s - 1) + 2) uMatch.val b then 1 else 0 := by
          intro b
          by_cases hs1' : s = 1
          · subst hs1'; simpa [uMatch] using hqry b
          · have hs_eq : s + 1 = (s - 1) + 2 := by omega
            simpa [hs0, hs1', uMatch, hs_eq] using hqry b
        have hs2_lt : (s - 1) + 2 < 2 ^ B :=
          lt_of_le_of_lt (by have := add_two_le_promptLen P; omega) hn1_lt
        have hu_lt : uMatch.val < 2 ^ B :=
          lt_trans (lt_of_lt_of_le (lt_trans uMatch.isLt (N_lt_promptLen P hsm1)) hn) hn1_lt
        have hval_lt : 2 * ((P.partialComp x s hs).val * 2 ^ 0) < 2 ^ p := by
          have h1 : (P.partialComp x s hs).val < n + 1 :=
            lt_of_lt_of_le (lt_trans (P.partialComp x s hs).isLt (N_lt_promptLen P hsm1)) hn
          omega
        refine evalHead_retrieval_unique (head0.toNonUniform (n + s + 1)) seq
          (Fin.last (n + s)) jMatch ⟨0, by omega⟩ hj_mask (P.partialComp x s hs).val (n + 1)
          ⟨?_, ?_⟩ ?_ (by simpa using h2_lt) hval_lt
        · have hsc := attnScore_mkRetrievalHead (D := D) (Vw := 1) (extra := 3) τ
            seq (Fin.last (n + s)) jMatch
            (pairBits B ((s - 1) + 2) uMatch.val) (pairBits B ((s - 1) + 2) uMatch.val)
            (hseq_bias _) (hseq_bias _) hq_last
            (fun b ↦ by rw [hpref jMatch j0.isLt]; exact (hx₀_tokFn (s - 1) hsm1 uMatch).1 b)
          rw [show head0 = mkRetrievalHead D 1 3 τ from rfl, hsc]
          exact binaryKey_inner_eq_zero τ _
        · rw [AttentionHead.toNonUniform_V,
              mulVec_V_mkRetrievalHead D 1 3 τ _ ⟨0, by omega⟩ (by dsimp only; omega),
              hpref jMatch j0.isLt, hidx0]
          have hj_eq : (⟨jMatch.val, j0.isLt⟩ : Fin (n + 1)) = j0 := Fin.ext rfl
          rw [hj_eq, (hx₀_tokFn (s - 1) hsm1 uMatch).2, hret_eq]
        · intro t _ htne
          by_cases ht : t.val < n + 1
          · obtain ⟨tag, idx, htag, hidx, hkey, _, hiffFn⟩ := hx₀_has_key ⟨t.val, ht⟩
            have hne_key : pairBits B ((s - 1) + 2) uMatch.val ≠ pairBits B tag idx := by
              intro heq
              have h1 := (pairBits_eq_iff hs2_lt hu_lt htag hidx).mp heq
              have hteq : (⟨t.val, ht⟩ : Fin (n + 1)) = j0 :=
                (hiffFn (s - 1) hsm1 uMatch).mp ⟨h1.1.symm, h1.2.symm⟩
              exact htne (Fin.ext (by simpa [jMatch] using congrArg Fin.val hteq))
            refine ⟨?_, ?_, ?_⟩
            · have hsc := attnScore_mkRetrievalHead (D := D) (Vw := 1) (extra := 3) τ
                seq (Fin.last (n + s)) t
                (pairBits B ((s - 1) + 2) uMatch.val) (pairBits B tag idx)
                (hseq_bias _) (hseq_bias _) hq_last
                (fun b ↦ by rw [hpref t ht]; exact hkey b)
              rw [show head0 = mkRetrievalHead D 1 3 τ from rfl, hsc]
              exact (binaryKey_inner_le_neg hτ_nonneg hne_key).trans_eq (by simp [τ])
            · rw [AttentionHead.toNonUniform_V,
                  mulVec_V_mkRetrievalHead D 1 3 τ _ ⟨0, by omega⟩ (by dsimp only; omega),
                  hpref t ht, hidx0]
              exact (hx₀_val_bounds _).1
            · rw [AttentionHead.toNonUniform_V,
                  mulVec_V_mkRetrievalHead D 1 3 τ _ ⟨0, by omega⟩ (by dsimp only; omega),
                  hpref t ht, hidx0]
              exact (hx₀_val_bounds _).2
          · -- Generated CoT token (`t.val ≥ n + 1`): key is `(0, 0) ≠ (s + 1, uMatch)`, `val = 0`
            have hne_key : pairBits B ((s - 1) + 2) uMatch.val ≠ pairBits B 0 0 := by
              intro heq
              have h1 := (pairBits_eq_iff hs2_lt hu_lt (by positivity) (by positivity)).mp heq
              omega
            refine ⟨?_, ?_, ?_⟩
            · have hsc := attnScore_mkRetrievalHead (D := D) (Vw := 1) (extra := 3) τ
                seq (Fin.last (n + s)) t
                (pairBits B ((s - 1) + 2) uMatch.val) (pairBits B 0 0)
                (hseq_bias _) (hseq_bias _) hq_last (hsuf t (by omega)).2.1
              rw [show head0 = mkRetrievalHead D 1 3 τ from rfl, hsc]
              exact (binaryKey_inner_le_neg hτ_nonneg hne_key).trans_eq (by simp [τ])
            · rw [AttentionHead.toNonUniform_V,
                  mulVec_V_mkRetrievalHead D 1 3 τ _ ⟨0, by omega⟩ (by dsimp only; omega),
                  hidx0, (hsuf t (by omega)).2.2]
            · rw [AttentionHead.toNonUniform_V,
                  mulVec_V_mkRetrievalHead D 1 3 τ _ ⟨0, by omega⟩ (by dsimp only; omega),
                  hidx0, (hsuf t (by omega)).2.2]
              exact Nat.cast_nonneg _
    -- Unfold `T.evalDecoder seq (Fin.last (n + s))` (1 layer!)
    have hout : T.evalDecoder seq (Fin.last (n + s)) =
        (T.layers 0).mlp (seq (Fin.last (n + s)))
          (evalAttn p 0 true ((T.layers 0).toNonUniform (n + s + 1)) seq (Fin.last (n + s))) := by
      rw [Transformer.evalDecoder_eq, evalDecoder_eq, evalLayers_succ, evalLayers_zero,
          evalLayer_apply, Transformer.toNonUniform_layers, TransformerLayer.toNonUniform_mlp]
    dsimp only
    rw [hout]; dsimp only [T]
    rw [hst, hret, hwid, Nat.floor_natCast, Nat.floor_natCast, Nat.floor_natCast]
    refine ⟨mkTokenVec_zero _ _ _ _ _ _ _,
      fun b ↦ mkTokenVec_key B 4 0 0 _ _ _ b,
      (mkTokenVec_payload B 4 0 0 _ _ _ ⟨0, by omega⟩).trans (by simp),
      (mkTokenVec_payload B 4 0 0 _ _ _ ⟨1, by omega⟩).trans (by simp),
      (mkTokenVec_payload B 4 0 0 _ _ _ ⟨2, by omega⟩).trans (by simp),
      (mkTokenVec_payload B 4 0 0 _ _ _ ⟨3, by omega⟩).trans (by simp),
      ?_⟩
    intro hs1 b
    have hnq : decNextQuery P s (P.partialComp x s hs).val
        (Fintype.equivFin P.Query (P.getQuery x)).val =
        (if hs1' : s + 1 = 1 then (2, (P.getZ0 x).val)
         else (s + 2, (P.pairIdx (s - 1) (by omega)
           (P.partialComp x s hs, P.getQuery x ⟨s - 1, by omega⟩)).val)) := by
      unfold decNextQuery
      by_cases hs0 : s = 0
      · subst hs0; simp [SeqCompParams.partialComp_zero]
      · have hs1' : s + 1 ≠ 1 := by omega
        have hsL : s < L := by omega
        have hwf : (Fintype.equivFin P.Query (P.getQuery x)).val < Fintype.card P.Query :=
          (Fintype.equivFin P.Query _).isLt
        have hvf : (P.partialComp x s hs).val < P.N (s - 1) := (P.partialComp x s hs).isLt
        simp only [hs0, hs1', hsL, hwf, hvf, ↓reduceDIte, Equiv.symm_apply_apply,
          Fin.eta]
    exact (mkTokenVec_qry B 4 0 0 _ _ _ b).trans (by rw [hnq])
  -- Inductively prove the CoT sequence invariant for all `s ≤ L`
  have hcot_inv : ∀ (s : ℕ) (hs : s ≤ L),
      let seq := T.evalCoTSeq s x₀
      (∀ (t : Fin (n + s + 1)) (ht : t.val < n + 1), seq t = x₀ ⟨t.val, ht⟩) ∧
      (∀ (t : Fin (n + s + 1)), n + 1 ≤ t.val →
        seq t ⟨0, by omega⟩ = 1 ∧
        (∀ b : Fin D, seq t ⟨1 + b.val, by omega⟩ = if pairBits B 0 0 b then 1 else 0) ∧
        seq t ⟨2 * D + 1, by omega⟩ = 0) ∧
      seq (Fin.last (n + s)) ⟨2 * D + 1 + 1, by omega⟩ =
        ((Fintype.equivFin P.Query (P.getQuery x)).val : ℝ) ∧
      seq (Fin.last (n + s)) ⟨2 * D + 1 + 3, by omega⟩ = (s : ℝ) ∧
      (let qPair : ℕ × ℕ :=
        if hs0 : s = 0 then (1, 0)
        else if hs1 : s = 1 then (2, (P.getZ0 x).val)
        else (s + 1, (P.pairIdx (s - 2) (by omega)
          (P.partialComp x (s - 1) (by omega), P.getQuery x ⟨s - 2, by omega⟩)).val)
       ∀ b : Fin D, seq (Fin.last (n + s)) ⟨D + 1 + b.val, by omega⟩ =
         if pairBits B qPair.1 qPair.2 b then 1 else 0) := by
    intro s hs
    induction s with
    | zero =>
      dsimp only
      rw [Transformer.evalCoTSeq_zero]
      exact ⟨fun _ _ ↦ rfl, fun t ht ↦ by have := t.isLt; omega, hx₀_tok0.2.2.2.1,
        by simpa using hx₀_tok0.2.2.2.2, fun b ↦ by simpa using hx₀_tok0.2.1 b⟩
    | succ s ih =>
      obtain ⟨hpref, hsuf, hwid, hst, hqry⟩ := ih (by omega)
      have hev := hstep_eval s (by omega) (T.evalCoTSeq s x₀) hpref hsuf hwid hst hqry
      dsimp only
      rw [Transformer.evalCoTSeq_succ]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro t ht
        have hlt : t.val < n + s + 1 := by omega
        have hteq : t = (⟨t.val, hlt⟩ : Fin (n + s + 1)).castSucc := Fin.ext rfl
        conv_lhs => rw [hteq]
        rw [Fin.snoc_castSucc]
        exact hpref ⟨t.val, hlt⟩ ht
      · intro t ht
        by_cases hlast : t = Fin.last (n + (s + 1))
        · rw [hlast, Fin.snoc_last]
          exact ⟨hev.1, hev.2.1, hev.2.2.1⟩
        · have hlt : t.val < n + s + 1 := by
            have := t.isLt
            have hne : t.val ≠ n + (s + 1) := fun h ↦ hlast (Fin.ext h)
            omega
          have hteq : t = (⟨t.val, hlt⟩ : Fin (n + s + 1)).castSucc := Fin.ext rfl
          rw [hteq, Fin.snoc_castSucc]
          exact hsuf ⟨t.val, hlt⟩ ht
      · rw [Fin.snoc_last]; exact hev.2.2.2.1
      · rw [Fin.snoc_last]; exact hev.2.2.2.2.2.1
      · intro b
        rw [Fin.snoc_last]
        have hne0 : s + 1 ≠ 0 := by omega
        have hq' := hev.2.2.2.2.2.2 hs b
        simp only [hne0, ↓reduceDIte]
        exact hq'
  -- Final forward pass at step `L` computes `P.seqComp x`!
  obtain ⟨hpref, hsuf, hwid, hst, hqry⟩ := hcot_inv L le_rfl
  have hfinal := hstep_eval L le_rfl (T.evalCoTSeq L x₀) hpref hsuf hwid hst hqry
  rw [Transformer.evalCoT_eq]
  dsimp only [E]
  rw [hfinal.2.2.2.2.1, Nat.floor_natCast]
  have hlt : (P.partialComp x L le_rfl).val < P.N (L - 1) := (P.partialComp x L le_rfl).isLt
  simp only [hlt, ↓reduceDIte]
  rw [SeqCompParams.seqComp_eq_partialComp]

/-- **Corollary 1.4** (`cor:cot`, Provable benefits of Chain of Thought):
For any `L ≥ 1` and prompt length `n + 1 ≥ 2^(32 * L^2 * 8^L)`, there exists a single
`L`-sequential function composition task `P` (fitting in `n + 1` tokens) such that:
1. a uniform `1`-layer decoder-only Transformer with `H = 1`,
   `d = 4 * Nat.clog 2 (n + 2) + 5` (`O(log n)`), `p = Nat.clog 2 (n + 2) + 2` (`O(log n)`),
   and `L` Chain-of-Thought steps solves `P`, while
2. no `L`-layer (even position-dependent) decoder-only Transformer without CoT with `1 ≤ H, d, p`
   and `(H * d * p)^(2^(4 * L)) ≤ n + 1` solves `P`. -/
theorem cor_cot {L n : ℕ} (hL : 1 ≤ L) (hnL : 2 ^ (32 * L ^ 2 * 8 ^ L) ≤ n + 1) :
    ∃ (P : SeqCompParams L), P.promptLen ≤ n + 1 ∧
      (∃ (T : Transformer 1 1 (4 * Nat.clog 2 (n + 2) + 5) (Nat.clog 2 (n + 2) + 2) 0)
         (E : SeqCompEncoding P (n + 1) 1 (4 * Nat.clog 2 (n + 2) + 5)),
         CoTSolves P T L E) ∧
      (∀ (H d p f : ℕ), 1 ≤ H → 1 ≤ d → 1 ≤ p → (H * d * p) ^ (2 ^ (4 * L)) ≤ n + 1 →
        ∀ (T : NonUniformTransformer (n + 1) L H d p f) (E : SeqCompEncoding P (n + 1) H d),
          ¬ NonUniformDecoderSolves P T E (Nat.succ_pos n)) := by
  obtain ⟨P, hplen, hlb⟩ := thm_main_uniform_task hL hnL
  obtain ⟨T, E, hsol⟩ := one_layer_cot_solves hL P hplen
  exact ⟨P, hplen, ⟨T, E, hsol⟩, fun H d p f hH hd hp hBn T' E' ↦
    hlb H d p f hH hd hp hBn T' E' (Nat.succ_pos n)⟩

end Papers.arxiv_2412_02975
end
