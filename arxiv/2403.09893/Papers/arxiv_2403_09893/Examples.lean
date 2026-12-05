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

public import Papers.arxiv_2403_09893.Defs

import Papers.arxiv_2403_09893.Observation

/-!
# Worked Examples and the BAT-LZ1 Baseline (`arXiv:2403.09893`, §§3, 6, 8)

This module formalizes:
1. The worked examples on `T = "alabaralalabarda$"` from Section 3 (`main.tex:295–335`, LZ parse
   and `c = 1` BAT-LZ parse) and Section 6 (`main.tex:565–588`, non-optimality and non-uniqueness
   of Greedy BAT-LZ at `c = 2`).
2. The BAT-LZ1 postprocessing baseline from Section 8 (`main.tex:651–654`): cutting a leftward
   parse at every copied position with `0 < C[j]` and `(c + 1) ∣ C[j]` adds exactly
   `|{ j < n | 0 < C[j] ∧ (c + 1) ∣ C[j] }|` phrases and yields a valid `c`-BAT-LZ parse on any
   non-overlapping leftward parse.

## Main definitions

* `exAlabarText`, `exAlabarLZ`, `exAlabarBATLZ1`, `exAlabarGreedyC2Bad`: concrete benchmark parses
  on `"alabaralalabarda$"`.
* `batlz1Cut`: the BAT-LZ1 postprocessing cut transform (§8, `main.tex:651–654`).

## Main results

* `example_alabaralalabarda_lz`, `example_alabaralalabarda_batlz_c1`,
  `example_greedy_batlz_nonoptimal`: verification of all §§3, 6 examples.
* `length_batlz1Cut`, `batlz1Cut_isBATLZParse`, `batlz1_zero_chain_witness`: phrase-count formula,
  BAT-LZ soundness, and positive-chain-length witness for BAT-LZ1 (§8, `main.tex:651–654`).
-/

public section

namespace Papers.arxiv_2403_09893

variable {α : Type*}

/-! ## Section 8: BAT-LZ1 Postprocessing Baseline (`main.tex:651–654`) -/

/-- Cut a phrase segment starting at text position `pos` with source `src`, `rem` remaining
copied symbols, and final explicit character `lastChar` at every copied position `j` where
`0 < C[j]` and `C[j] % (c + 1) = 0` (§8, `main.tex:651–654`). -/
def cutSeg (c : ℕ) (T : List α) (C : List ℕ) (lastChar : α) (src pos : ℕ) :
    ℕ → List (Phrase α)
  | 0 => [⟨src, 0, lastChar⟩]
  | rem + 1 =>
    if 0 < C.getD pos 0 ∧ C.getD pos 0 % (c + 1) = 0 then
      ⟨src, 0, T.getD pos lastChar⟩ :: cutSeg c T C lastChar (src + 1) (pos + 1) rem
    else
      match cutSeg c T C lastChar (src + 1) (pos + 1) rem with
      | [] => [⟨src, 1, lastChar⟩]
      | q :: qs => ⟨src, q.copyLen + 1, q.char⟩ :: qs

/-- Cut a single phrase `p` starting at `i` according to BAT-LZ1. -/
@[expose] def cutPhrase (c : ℕ) (T : List α) (C : List ℕ) (i : ℕ) (p : Phrase α) :
    List (Phrase α) :=
  cutSeg c T C p.char p.source i p.copyLen

/-- Helper applying `cutPhrase` across a phrase list with a fixed chain-length table `C`. -/
def batlz1CutAux (c : ℕ) (T : List α) (C : List ℕ) (i : ℕ) : List (Phrase α) → List (Phrase α)
  | [] => []
  | p :: rest => cutPhrase c T C i p ++ batlz1CutAux c T C (i + p.len) rest

/-- The BAT-LZ1 postprocessing baseline (§8, `main.tex:651–654`): cuts every phrase of `ps` at
all copied positions where `0 < C[j]` and `(c + 1) ∣ C[j]`. -/
@[expose] def batlz1Cut (c : ℕ) (T : List α) (ps : List (Phrase α)) : List (Phrase α) :=
  batlz1CutAux c T (chainLengths ps) 0 ps

private theorem cutSeg_totalLen (c : ℕ) (T : List α) (C : List ℕ) (a : α) (src pos rem : ℕ) :
    totalLen (cutSeg c T C a src pos rem) = rem + 1 := by
  induction rem generalizing src pos with
  | zero => simp [cutSeg, totalLen_cons, totalLen_nil, Phrase.len_eq_copyLen_add_one]
  | succ rem ih =>
    have hcut_eq : cutSeg c T C a src pos (rem + 1) =
        if 0 < C.getD pos 0 ∧ C.getD pos 0 % (c + 1) = 0 then
          ⟨src, 0, T.getD pos a⟩ :: cutSeg c T C a (src + 1) (pos + 1) rem
        else
          match cutSeg c T C a (src + 1) (pos + 1) rem with
          | [] => [⟨src, 1, a⟩]
          | q :: qs => ⟨src, q.copyLen + 1, q.char⟩ :: qs := rfl
    simp only [hcut_eq]
    split_ifs
    · simp only [totalLen_cons, Phrase.len_eq_copyLen_add_one, ih]; omega
    · cases h : cutSeg c T C a (src + 1) (pos + 1) rem with
      | nil =>
        have hlen := ih (src + 1) (pos + 1)
        rw [h, totalLen_nil] at hlen; omega
      | cons q qs =>
        have hlen := ih (src + 1) (pos + 1)
        rw [h, totalLen_cons] at hlen
        simp only [totalLen_cons, Phrase.len_eq_copyLen_add_one] at hlen ⊢; omega

private theorem cutSeg_head_source (c : ℕ) (T : List α) (C : List ℕ) (a : α)
    (src pos rem : ℕ) (q : Phrase α) (qs : List (Phrase α))
    (h : cutSeg c T C a src pos rem = q :: qs) : q.source = src := by
  cases rem with
  | zero =>
    simp only [cutSeg, List.cons.injEq] at h; rw [← h.1]
  | succ rem' =>
    simp only [cutSeg] at h
    split_ifs at h
    · rw [List.cons.injEq] at h; rw [← h.1]
    · cases h' : cutSeg c T C a (src + 1) (pos + 1) rem' with
      | nil => rw [h'] at h; simp only [List.cons.injEq] at h; rw [← h.1]
      | cons q' qs' => rw [h'] at h; simp only [List.cons.injEq] at h; rw [← h.1]

private theorem cutSeg_length (c : ℕ) (T : List α) (C : List ℕ) (a : α) (src pos rem : ℕ) :
    (cutSeg c T C a src pos rem).length =
      1 + ((List.range rem).filter (fun l =>
        decide (0 < C.getD (pos + l) 0 ∧ C.getD (pos + l) 0 % (c + 1) = 0))).length := by
  induction rem generalizing src pos with
  | zero => simp [cutSeg]
  | succ rem ih =>
    rw [List.range_succ_eq_map, List.filter_cons, cutSeg]
    simp only [Nat.add_zero]
    have hmap : ((List.map Nat.succ (List.range rem)).filter (fun l =>
        decide (0 < C.getD (pos + l) 0 ∧ C.getD (pos + l) 0 % (c + 1) = 0))).length =
        ((List.range rem).filter (fun l =>
          decide (0 < C.getD (pos + 1 + l) 0 ∧
            C.getD (pos + 1 + l) 0 % (c + 1) = 0))).length := by
      rw [List.filter_map, List.length_map]
      congr 1
      apply List.filter_congr
      intro x _
      simp only [Function.comp_apply, show pos + Nat.succ x = pos + 1 + x by omega]
    by_cases hcond : 0 < C.getD pos 0 ∧ C.getD pos 0 % (c + 1) = 0
    · have hdec : decide (0 < C.getD pos 0 ∧ C.getD pos 0 % (c + 1) = 0) = true :=
        decide_eq_true hcond
      rw [ite_eq_left hcond]
      simp only [hdec, ↓reduceIte, List.length_cons, ih (src + 1) (pos + 1), hmap]
      omega
    · have hdec : decide (0 < C.getD pos 0 ∧ C.getD pos 0 % (c + 1) = 0) = false :=
        decide_eq_false hcond
      rw [ite_eq_right hcond]
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, hmap]
      cases h : cutSeg c T C a (src + 1) (pos + 1) rem with
      | nil =>
        have hlen := ih (src + 1) (pos + 1)
        rw [h, List.length_nil] at hlen; omega
      | cons q qs =>
        have hlen := ih (src + 1) (pos + 1)
        rw [h, List.length_cons] at hlen
        rw [List.length_cons, hlen]

private theorem batlz1CutAux_append (c : ℕ) (T : List α) (C : List ℕ) (i : ℕ)
    (xs ys : List (Phrase α)) :
    batlz1CutAux c T C i (xs ++ ys) =
      batlz1CutAux c T C i xs ++ batlz1CutAux c T C (i + totalLen xs) ys := by
  induction xs generalizing i with
  | nil => simp [batlz1CutAux, totalLen_nil]
  | cons x xs' ih =>
    simp only [List.cons_append, batlz1CutAux, totalLen_cons, List.append_assoc]
    rw [ih (i + x.len), Nat.add_assoc]

private theorem length_batlz1CutAux (c : ℕ) (T : List α) (C : List ℕ) (i : ℕ)
    (ps : List (Phrase α))
    (hCzero : ∀ (k : ℕ) (hk : k < ps.length),
      C.getD (i + phraseStart ps k + ps[k].copyLen) 0 = 0) :
    (batlz1CutAux c T C i ps).length =
      ps.length + ((List.range (totalLen ps)).filter (fun j =>
        decide (0 < C.getD (i + j) 0 ∧ C.getD (i + j) 0 % (c + 1) = 0))).length := by
  induction ps generalizing i with
  | nil => simp [batlz1CutAux, totalLen_nil]
  | cons p rest ih =>
    simp only [batlz1CutAux, List.length_append, cutPhrase, cutSeg_length, totalLen_cons]
    have hrest := ih (i + p.len) fun k hk => by
      have := hCzero (k + 1) (Nat.succ_lt_succ hk)
      simp only [phraseStart_eq_totalLen_take, List.take_succ_cons, totalLen_cons,
        List.getElem_cons_succ, Nat.add_assoc] at this ⊢
      exact this
    rw [hrest, List.length_cons, List.range_add, List.filter_append, List.length_append,
      List.filter_map, List.length_map]
    have hlast : C.getD (i + p.copyLen) 0 = 0 := by
      simpa [phraseStart_zero] using hCzero 0 (Nat.succ_pos _)
    have hfilt_last :
        ([p.copyLen].filter (fun j =>
          decide (0 < C.getD (i + j) 0 ∧ C.getD (i + j) 0 % (c + 1) = 0))).length = 0 := by
      have hdec : decide (0 < C.getD (i + p.copyLen) 0 ∧
          C.getD (i + p.copyLen) 0 % (c + 1) = 0) = false :=
        decide_eq_false (by rw [hlast]; omega)
      rw [List.filter_cons, hdec]
      rfl
    have hp_range : List.range p.len = List.range p.copyLen ++ [p.copyLen] := List.range_succ
    rw [hp_range, List.filter_append, List.length_append, hfilt_last, Nat.add_zero]
    have hmap : ((List.range (totalLen rest)).filter
        ((fun j => decide (0 < C.getD (i + j) 0 ∧ C.getD (i + j) 0 % (c + 1) = 0)) ∘
          (p.len + ·))).length =
        ((List.range (totalLen rest)).filter (fun j =>
          decide (0 < C.getD (i + p.len + j) 0 ∧
            C.getD (i + p.len + j) 0 % (c + 1) = 0))).length := by
      congr 1
      apply List.filter_congr
      intro x _
      simp only [Function.comp_apply, Nat.add_assoc]
    rw [hmap]
    omega

/-- **BAT-LZ1 phrase-count formula (`main.tex:652–654`):** cutting a leftward parse `ps` at every
copied position where `0 < C[j]` and `C[j] % (c + 1) = 0` adds exactly
`|{ j < n | 0 < C[j] ∧ C[j] % (c + 1) = 0 }|` phrases to `ps.length`. -/
theorem length_batlz1Cut (c : ℕ) {T : List α} {ps : List (Phrase α)}
    (hps : IsLeftwardParse T ps) :
    (batlz1Cut c T ps).length =
      ps.length + ((List.range T.length).filter (fun j =>
        decide (0 < (chainLengths ps).getD j 0 ∧
          (chainLengths ps).getD j 0 % (c + 1) = 0))).length := by
  have hzero : ∀ (k : ℕ) (hk : k < ps.length),
      (chainLengths ps).getD (0 + phraseStart ps k + ps[k].copyLen) 0 = 0 := by
    intro k hk
    rw [Nat.zero_add]
    have hlt : phraseStart ps k + ps[k].copyLen < (chainLengths ps).length := by
      have := phraseStart_add_len_le_totalLen ps hk
      simp only [length_chainLengths, Phrase.len_eq_copyLen_add_one] at this ⊢; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact getElem_chainLengths_explicit hk hlt
  have h := length_batlz1CutAux c T (chainLengths ps) 0 ps hzero
  rw [hps.totalLen_eq] at h
  simpa only [batlz1Cut, Nat.zero_add] using h

private theorem getD_append_singleton_left {xs : List ℕ} {a j : ℕ} (hj : j < xs.length) :
    (xs ++ [a]).getD j 0 = xs.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD]

private theorem getD_append_singleton_self {xs : List ℕ} {a : ℕ} :
    (xs ++ [a]).getD xs.length 0 = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private theorem cutSeg_step {c : ℕ} {T : List α} {C : List ℕ} {a : α} {src pos rem : ℕ}
    (hT : pos + rem < T.length)
    (hchar : T[pos + rem]? = some a)
    (hsrc_lt : 0 < rem → src < pos)
    (hmatch : ∀ l < rem, T[pos + l]? = T[src + l]?)
    (hno : 0 < rem → src + rem ≤ pos)
    (hC_eq : ∀ l < rem, C.getD (pos + l) 0 = C.getD (src + l) 0 + 1)
    (hC_end : C.getD (pos + rem) 0 = 0)
    (C' : List ℕ) (hC'len : C'.length = pos)
    (hC'mod : ∀ j < pos, C'.getD j 0 = C.getD j 0 % (c + 1)) :
    (∀ (k : ℕ) (hk : k < (cutSeg c T C a src pos rem).length),
      IsLeftwardPhraseAt T (pos + phraseStart (cutSeg c T C a src pos rem) k)
        (cutSeg c T C a src pos rem)[k]) ∧
    ((cutSeg c T C a src pos rem).foldl extendChain C').length = pos + rem + 1 ∧
    (∀ j < pos + rem + 1,
      ((cutSeg c T C a src pos rem).foldl extendChain C').getD j 0 = C.getD j 0 % (c + 1)) := by
  induction rem generalizing src pos C' with
  | zero =>
    simp only [cutSeg]
    have hext : extendChain C' (⟨src, 0, a⟩ : Phrase α) = C' ++ [0] :=
      extendChain_of_copyLen_zero C' rfl
    refine ⟨fun k hk => ?_, ?_, fun j hj => ?_⟩
    · have hk0 : k = 0 := by simpa using hk
      subst hk0
      exact ⟨by simp [Phrase.len_eq_copyLen_add_one]; omega, by simpa using hchar,
        fun h => by simp at h, fun l hl => by simp at hl⟩
    · simp [hext, hC'len]
    · simp only [List.foldl_cons, List.foldl_nil, hext]
      by_cases hlt : j < pos
      · rw [getD_append_singleton_left (by omega)]
        exact hC'mod j hlt
      · have hj_eq : j = pos := by omega
        rw [hj_eq, show pos = C'.length from hC'len.symm, getD_append_singleton_self, hC'len]
        simpa [Nat.add_zero] using congrArg (· % (c + 1)) hC_end.symm
  | succ rem ih =>
    have hcut_eq : cutSeg c T C a src pos (rem + 1) =
        if 0 < C.getD pos 0 ∧ C.getD pos 0 % (c + 1) = 0 then
          ⟨src, 0, T.getD pos a⟩ :: cutSeg c T C a (src + 1) (pos + 1) rem
        else
          match cutSeg c T C a (src + 1) (pos + 1) rem with
          | [] => [⟨src, 1, a⟩]
          | q :: qs => ⟨src, q.copyLen + 1, q.char⟩ :: qs := rfl
    simp only [hcut_eq]
    have hsrc0 : src < pos := hsrc_lt (Nat.succ_pos rem)
    have hno0 : src + (rem + 1) ≤ pos := hno (Nat.succ_pos rem)
    by_cases hcut : 0 < C.getD pos 0 ∧ C.getD pos 0 % (c + 1) = 0
    · simp only [hcut, and_self, ↓reduceIte]
      set p₀ : Phrase α := ⟨src, 0, T.getD pos a⟩
      set C₁ := extendChain C' p₀
      have hC₁eq : C₁ = C' ++ [0] := extendChain_of_copyLen_zero C' rfl
      have hC₁len : C₁.length = pos + 1 := by rw [hC₁eq, List.length_append, hC'len]; simp
      have hC₁mod : ∀ j < pos + 1, C₁.getD j 0 = C.getD j 0 % (c + 1) := by
        intro j hj
        rw [hC₁eq]
        by_cases hlt : j < pos
        · rw [getD_append_singleton_left (by omega)]
          exact hC'mod j hlt
        · have hj_eq : j = pos := by omega
          rw [hj_eq, show pos = C'.length from hC'len.symm, getD_append_singleton_self, hC'len]
          exact hcut.2.symm
      obtain ⟨ih_lp, ih_len, ih_mod⟩ := ih (src := src + 1) (pos := pos + 1)
        (by omega) (by convert hchar using 2; omega)
        (fun _ => by omega)
        (fun l hl => by
          rw [show pos + 1 + l = pos + (l + 1) by omega, show src + 1 + l = src + (l + 1) by omega]
          exact hmatch (l + 1) (by omega))
        (fun _ => by omega)
        (fun l hl => by
          rw [show pos + 1 + l = pos + (l + 1) by omega, show src + 1 + l = src + (l + 1) by omega]
          exact hC_eq (l + 1) (by omega))
        (by convert hC_end using 2; omega)
        C₁ hC₁len hC₁mod
      refine ⟨fun k hk => ?_, ?_, fun j hj => ?_⟩
      · cases k with
        | zero =>
          simp only [phraseStart_zero, Nat.add_zero, List.getElem_cons_zero]
          refine ⟨by simp [Phrase.len_eq_copyLen_add_one]; omega, ?_, fun h => by simp at h,
            fun l hl => by simp at hl⟩
          have hposT : pos < T.length := by omega
          simp only [Nat.add_zero]
          rw [List.getElem?_eq_getElem hposT]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hposT]
        | succ k =>
          have hk' : k < (cutSeg c T C a (src + 1) (pos + 1) rem).length := by simpa using hk
          have h := ih_lp k hk'
          simp only [phraseStart_eq_totalLen_take, List.take_succ_cons, totalLen_cons,
            Phrase.len_eq_copyLen_add_one, List.getElem_cons_succ] at h ⊢
          rw [show pos + (0 + 1 + totalLen (List.take k (cutSeg c T C a (src + 1) (pos + 1) rem))) =
            pos + 1 + totalLen (List.take k (cutSeg c T C a (src + 1) (pos + 1) rem)) by omega]
          exact h
      · simp only [List.foldl_cons]
        change ((cutSeg c T C a (src + 1) (pos + 1) rem).foldl extendChain C₁).length = _
        omega
      · simp only [List.foldl_cons]
        exact ih_mod j (by omega)
    · simp only [hcut, ↓reduceIte]
      have hC0 : C.getD pos 0 = C.getD src 0 + 1 := by simpa using hC_eq 0 (Nat.succ_pos rem)
      have hC'_src : C'.getD src 0 = C.getD src 0 % (c + 1) := hC'mod src hsrc0
      have hmod_step : C.getD src 0 % (c + 1) + 1 = C.getD pos 0 % (c + 1) := by
        have hne : (C.getD src 0 + 1) % (c + 1) ≠ 0 := fun h0 =>
          hcut ⟨by rw [hC0]; omega, by rw [hC0]; exact h0⟩
        rw [hC0]
        have hlt_mod : C.getD src 0 % (c + 1) < c + 1 := Nat.mod_lt _ (Nat.succ_pos c)
        have h1 : (C.getD src 0 + 1) % (c + 1) = (C.getD src 0 % (c + 1) + 1) % (c + 1) := by
          rw [Nat.add_mod]
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
        rw [h1] at hne ⊢
        by_cases htop : C.getD src 0 % (c + 1) + 1 = c + 1
        · rw [htop, Nat.mod_self] at hne; exact absurd rfl hne
        · exact (Nat.mod_eq_of_lt (by omega)).symm
      set C₁ := C' ++ [C'.getD src 0 + 1]
      have hC₁len : C₁.length = pos + 1 := by simp [C₁, hC'len]
      have hC₁mod : ∀ j < pos + 1, C₁.getD j 0 = C.getD j 0 % (c + 1) := by
        intro j hj
        by_cases hlt : j < pos
        · rw [getD_append_singleton_left (by omega)]
          exact hC'mod j hlt
        · have hj_eq : j = pos := by omega
          rw [hj_eq, show pos = C'.length from hC'len.symm, getD_append_singleton_self, hC'len,
            hC'_src]
          exact hmod_step
      obtain ⟨ih_lp, ih_len, ih_mod⟩ := ih (src := src + 1) (pos := pos + 1)
        (by omega) (by convert hchar using 2; omega)
        (fun _ => by omega)
        (fun l hl => by
          rw [show pos + 1 + l = pos + (l + 1) by omega, show src + 1 + l = src + (l + 1) by omega]
          exact hmatch (l + 1) (by omega))
        (fun _ => by omega)
        (fun l hl => by
          rw [show pos + 1 + l = pos + (l + 1) by omega, show src + 1 + l = src + (l + 1) by omega]
          exact hC_eq (l + 1) (by omega))
        (by convert hC_end using 2; omega)
        C₁ hC₁len hC₁mod
      obtain ⟨q, qs, hrec⟩ : ∃ q qs, cutSeg c T C a (src + 1) (pos + 1) rem = q :: qs := by
        cases h : cutSeg c T C a (src + 1) (pos + 1) rem with
        | nil =>
          have hlen := cutSeg_totalLen c T C a (src + 1) (pos + 1) rem
          rw [h, totalLen_nil] at hlen; omega
        | cons q qs => exact ⟨q, qs, rfl⟩
      simp only [hrec] at ih_lp ih_len ih_mod ⊢
      have hq0 := ih_lp 0 (Nat.succ_pos _)
      simp only [phraseStart_zero, Nat.add_zero, List.getElem_cons_zero] at hq0
      have hq_src : q.source = src + 1 := cutSeg_head_source c T C a _ _ _ q qs hrec
      have hq_le : q.copyLen ≤ rem := by
        have htot := cutSeg_totalLen c T C a (src + 1) (pos + 1) rem
        rw [hrec, totalLen_cons, Phrase.len_eq_copyLen_add_one] at htot; omega
      have hext_eq : extendChain C' ⟨src, q.copyLen + 1, q.char⟩ = extendChain C₁ q := by
        simp only [extendChain_eq_append, C₁, hC'len, hC₁len, hq_src]
        have hp1 : pos - src ≠ 0 := by omega
        have hp2 : pos + 1 - (src + 1) = pos - src := by omega
        simp only [hp2, hp1, ↓reduceIte, List.range_succ_eq_map, List.map_cons,
          Nat.zero_mod, Nat.add_zero, List.map_map]
        congr 1
        rw [List.append_cons]
        congr 1
        apply List.map_congr_left
        intro l hl
        rw [List.mem_range] at hl
        simp only [Function.comp_apply, Nat.succ_eq_add_one]
        have hm1 : (l + 1) % (pos - src) = l + 1 := Nat.mod_eq_of_lt (by omega)
        have hm2 : l % (pos - src) = l := Nat.mod_eq_of_lt (by omega)
        rw [hm1, hm2, getD_append_singleton_left (by omega : src + 1 + l < C'.length)]
        congr 2; omega
      refine ⟨fun k hk => ?_, ?_, fun j hj => ?_⟩
      · cases k with
        | zero =>
          simp only [phraseStart_zero, Nat.add_zero, List.getElem_cons_zero]
          refine ⟨by have := hq0.end_le; simp only [Phrase.len_eq_copyLen_add_one] at this ⊢; omega,
            ?_, fun _ => hsrc0, fun l hl => ?_⟩
          · rw [show pos + (q.copyLen + 1) = pos + 1 + q.copyLen by omega]
            exact hq0.char_eq
          · cases l with
            | zero => simpa using hmatch 0 (Nat.succ_pos rem)
            | succ l =>
              have hq_m := hq0.match_copy l (by simp at hl; omega)
              rw [hq_src] at hq_m
              rw [show pos + (l + 1) = pos + 1 + l by omega,
                show src + (l + 1) = src + 1 + l by omega]
              exact hq_m
        | succ k =>
          have hk' : k + 1 < (q :: qs).length := by simpa using hk
          have h := ih_lp (k + 1) hk'
          simp only [phraseStart_eq_totalLen_take, List.take_succ_cons, totalLen_cons,
            Phrase.len_eq_copyLen_add_one, List.getElem_cons_succ] at h ⊢
          rw [show pos + (q.copyLen + 1 + 1 + totalLen (List.take k qs)) =
            pos + 1 + (q.copyLen + 1 + totalLen (List.take k qs)) by omega]
          exact h
      · simp only [List.foldl_cons, hext_eq]
        simp only [List.foldl_cons] at ih_len
        omega
      · simp only [List.foldl_cons, hext_eq]
        simp only [List.foldl_cons] at ih_mod
        exact ih_mod j (by omega)

/-- **BAT-LZ1 soundness (`main.tex:651–654`):** for any non-overlapping leftward parse `ps` of `T`,
`batlz1Cut c T ps` is a valid BAT-LZ parse of `T` with maximum chain length at most `c` (every
position `j` obtains chain length `C[j] % (c + 1) ≤ c`). -/
theorem batlz1Cut_isBATLZParse (c : ℕ) {T : List α} {ps : List (Phrase α)}
    (hps : IsLeftwardParse T ps) (hno : IsNonOverlapping ps) :
    IsBATLZParse c T (batlz1Cut c T ps) := by
  have hno' : ∀ (k : ℕ) (hk : k < ps.length),
      0 < ps[k].copyLen → ps[k].source + ps[k].copyLen ≤ phraseStart ps k := by
    exact hno
  set C := chainLengths ps
  have hprefix : ∀ k ≤ ps.length,
      let cut := batlz1CutAux c T C 0 (ps.take k)
      totalLen cut = phraseStart ps k ∧
      (∀ (m : ℕ) (hm : m < cut.length), IsLeftwardPhraseAt T (phraseStart cut m) cut[m]) ∧
      ∀ j < phraseStart ps k, (chainLengths cut).getD j 0 = C.getD j 0 % (c + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [batlz1CutAux, phraseStart_zero, totalLen_nil]
    | succ k ih =>
      intro hk
      have hklt : k < ps.length := by omega
      obtain ⟨htot_k, hlp_k, hmod_k⟩ := ih (by omega)
      have htake : ps.take (k + 1) = ps.take k ++ [ps[k]] := List.take_succ_eq_append_getElem hklt
      set cut_k := batlz1CutAux c T C 0 (ps.take k)
      set i := phraseStart ps k
      set p := ps[k]
      have hcut_succ : batlz1CutAux c T C 0 (ps.take (k + 1)) =
          cut_k ++ cutPhrase c T C i p := by
        rw [htake, batlz1CutAux_append, Nat.zero_add]
        simp only [batlz1CutAux, List.append_nil, i, phraseStart_eq_totalLen_take, p, cut_k]
      have hp : IsLeftwardPhraseAt T i p := hps.phrase_valid k hklt
      have hC_eq : ∀ l < p.copyLen, C.getD (i + l) 0 = C.getD (p.source + l) 0 + 1 := by
        intro l hl
        have hno_k : p.copyLen ≤ i - p.source := by
          have hpos : 0 < p.copyLen := Nat.zero_lt_of_lt hl
          have h1 : p.source + p.copyLen ≤ i := hno' k hklt hpos
          omega
        have hi_lt : i + l < C.length := by
          have h1 : i + p.len ≤ totalLen ps := phraseStart_add_len_le_totalLen ps hklt
          simp only [C, length_chainLengths, Phrase.len_eq_copyLen_add_one] at h1 ⊢; omega
        have hs_lt : p.source + l < C.length := by
          have hsi := hp.source_lt (by omega)
          have h1 : i ≤ totalLen ps := phraseStart_le_totalLen ps k
          simp only [C, length_chainLengths] at h1 ⊢; omega
        have h1 := getElem_chainLengths_nonoverlap hps hklt hno_k hl hi_lt hs_lt
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi_lt, List.getElem?_eq_getElem hs_lt,
          Option.getD_some, Option.getD_some]
        exact h1
      have hC_end : C.getD (i + p.copyLen) 0 = 0 := by
        have hi_lt : i + p.copyLen < C.length := by
          have h1 : i + p.len ≤ totalLen ps := phraseStart_add_len_le_totalLen ps hklt
          simp only [C, length_chainLengths, Phrase.len_eq_copyLen_add_one] at h1 ⊢; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
        exact getElem_chainLengths_explicit hklt hi_lt
      have hstep := cutSeg_step (c := c) (T := T) (C := C) (a := p.char) (src := p.source)
        (pos := i) (rem := p.copyLen)
        (by have := hp.end_le; simp only [Phrase.len_eq_copyLen_add_one] at this; omega)
        hp.char_eq
        hp.source_lt
        hp.match_copy
        (fun hpos => hno' k hklt hpos)
        hC_eq hC_end (chainLengths cut_k) (by rw [length_chainLengths, htot_k]) hmod_k
      obtain ⟨hstep_lp, _, hstep_mod⟩ := hstep
      have htot_succ : totalLen (cut_k ++ cutPhrase c T C i p) = phraseStart ps (k + 1) := by
        rw [totalLen_append, htot_k, cutPhrase, cutSeg_totalLen, phraseStart_succ ps hklt,
          Phrase.len_eq_copyLen_add_one]
      rw [hcut_succ]
      refine ⟨htot_succ, fun m hm => ?_, fun j hj => ?_⟩
      · by_cases hm_k : m < cut_k.length
        · have hstart : phraseStart (cut_k ++ cutPhrase c T C i p) m = phraseStart cut_k m := by
            simp [phraseStart_eq_totalLen_take, List.take_append_of_le_length (le_of_lt hm_k)]
          rw [hstart, List.getElem_append_left hm_k]
          exact hlp_k m hm_k
        · have hm' : m - cut_k.length < (cutPhrase c T C i p).length := by
            simp only [List.length_append] at hm; omega
          have hstart : phraseStart (cut_k ++ cutPhrase c T C i p) m =
              i + phraseStart (cutPhrase c T C i p) (m - cut_k.length) := by
            simp only [phraseStart_eq_totalLen_take, List.take_append, totalLen_append,
              List.take_of_length_le (by omega : cut_k.length ≤ m), htot_k]
          rw [hstart, List.getElem_append_right (by omega)]
          exact hstep_lp (m - cut_k.length) hm'
      · rw [chainLengths_append]
        rw [phraseStart_succ ps hklt, Phrase.len_eq_copyLen_add_one] at hj
        exact hstep_mod j hj
  obtain ⟨htot, hlp, hmod⟩ := hprefix ps.length le_rfl
  rw [List.take_length] at htot hlp
  simp only [phraseStart_eq_totalLen_take, List.take_length, hps.totalLen_eq] at htot hmod
  refine ⟨⟨htot, hlp⟩, fun x hx => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hjT : j < T.length := by
    rw [length_chainLengths] at hj
    exact lt_of_lt_of_eq hj htot
  have hm := hmod j hjT
  change (chainLengths (batlz1Cut c T ps)).getD j 0 = C.getD j 0 % (c + 1) at hm
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hm
  rw [hm]
  exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos c))

/-! ## Worked Examples from Sections 3 and 6 (`main.tex:295–335, 565–588`) -/

/-- The benchmark text `T = "alabaralalabarda$"` from §§3, 6 (`main.tex:296, 566, 627`), encoded
over `Char`. -/
@[expose] def exAlabarText : List Char := "alabaralalabarda$".toList

/-- The 7-phrase LZ parse `a | l | ab | ar | alal | abard | a$` of `alabaralalabarda$`
(`main.tex:303–306`). -/
@[expose] def exAlabarLZ : List (Phrase Char) :=
  [ ⟨0, 0, 'a'⟩,
    ⟨0, 0, 'l'⟩,
    ⟨0, 1, 'b'⟩,
    ⟨0, 1, 'r'⟩,
    ⟨0, 3, 'l'⟩,
    ⟨2, 4, 'd'⟩,
    ⟨0, 1, '$'⟩ ]

/-- The 9-phrase `c = 1` BAT-LZ parse `a | l | ab | ar | ala | la | ba | rd | a$` of
`alabaralalabarda$` (`main.tex:331–334`). -/
@[expose] def exAlabarBATLZ1 : List (Phrase Char) :=
  [ ⟨0, 0, 'a'⟩,
    ⟨0, 0, 'l'⟩,
    ⟨0, 1, 'b'⟩,
    ⟨0, 1, 'r'⟩,
    ⟨0, 2, 'a'⟩,
    ⟨1, 1, 'a'⟩,
    ⟨3, 1, 'a'⟩,
    ⟨5, 1, 'd'⟩,
    ⟨0, 1, '$'⟩ ]

/-- The 8-phrase `c = 2` greedy BAT-LZ parse `a | l | ab | ar | alal | aba | rd | a$` of
`alabaralalabarda$` choosing suboptimal source `T[3]` (0-indexed `2`) for phrase 4 (`ar`)
(`main.tex:578–588`). -/
@[expose] def exAlabarGreedyC2Bad : List (Phrase Char) :=
  [ ⟨0, 0, 'a'⟩,
    ⟨0, 0, 'l'⟩,
    ⟨0, 1, 'b'⟩,
    ⟨2, 1, 'r'⟩,
    ⟨0, 3, 'l'⟩,
    ⟨2, 2, 'a'⟩,
    ⟨5, 1, 'd'⟩,
    ⟨0, 1, '$'⟩ ]

private def checkLeftwardPhrase (T : List Char) (i : ℕ) (p : Phrase Char) : Bool :=
  decide (i + p.len ≤ T.length) &&
  decide (T[i + p.copyLen]? = some p.char) &&
  (decide (p.copyLen = 0) ||
    (decide (p.source < i) &&
      (List.range p.copyLen).all (fun l => decide (T[i + l]? = T[p.source + l]?))))

private theorem isLeftwardPhraseAt_of_check {T : List Char} {i : ℕ} {p : Phrase Char}
    (h : checkLeftwardPhrase T i p = true) : IsLeftwardPhraseAt T i p := by
  simp only [checkLeftwardPhrase, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun hpos => ?_, fun l hl => ?_⟩
  · rcases h3 with h0 | ⟨hs, _⟩
    · omega
    · exact hs
  · rcases h3 with h0 | ⟨_, hm⟩
    · omega
    · exact hm l hl

private theorem isLeftwardParse_of_check {T : List Char} {ps : List (Phrase Char)}
    (htot : totalLen ps = T.length)
    (hcheck : (List.range ps.length).all (fun k =>
      checkLeftwardPhrase T (phraseStart ps k) (ps.getD k ⟨0, 0, ' '⟩)) = true) :
    IsLeftwardParse T ps := by
  simp only [List.all_eq_true, List.mem_range] at hcheck
  refine ⟨htot, fun k hk => ?_⟩
  have h1 := hcheck k hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at h1
  exact isLeftwardPhraseAt_of_check h1

private theorem not_valid_of_check {c : ℕ} {T : List Char} {C : List ℕ} {ℓ : ℕ}
    (h : (List.range C.length).all (fun s =>
      !((List.range ℓ).all (fun l => decide (T[C.length + l]? = T[s + l]?)) &&
        (List.range ℓ).all (fun l => decide (C.getD (s + l % (C.length - s)) 0 + 1 ≤ c)))) = true)
    (hℓ : 0 < ℓ) :
    ¬IsValidPrefix c T C ℓ := by
  rintro ⟨_, h0 | ⟨s, hsi, hm, hc⟩⟩
  · omega
  · have hs := (List.all_eq_true.mp h) s (List.mem_range.mpr hsi)
    have h1 : (List.range ℓ).all (fun l => decide (T[C.length + l]? = T[s + l]?)) = true :=
      List.all_eq_true.mpr fun l hl => decide_eq_true (hm l (List.mem_range.mp hl))
    have h2 : (List.range ℓ).all (fun l =>
        decide (C.getD (s + l % (C.length - s)) 0 + 1 ≤ c)) = true :=
      List.all_eq_true.mpr fun l hl => decide_eq_true (hc l (List.mem_range.mp hl))
    simp only [h1, h2, Bool.and_self, Bool.not_true] at hs
    exact Bool.false_ne_true hs

private theorem isGreedyBATLZParse_of_check {c : ℕ} {T : List Char} {ps : List (Phrase Char)}
    (hbat : IsBATLZParse c T ps)
    (hmax : (List.range ps.length).all (fun k =>
      let p := ps.getD k ⟨0, 0, ' '⟩
      let C := chainLengths (ps.take k)
      let ℓ := p.copyLen + 1
      decide (T.length ≤ phraseStart ps k + ℓ) ||
      (List.range C.length).all (fun s =>
        !((List.range ℓ).all (fun l => decide (T[C.length + l]? = T[s + l]?)) &&
          (List.range ℓ).all (fun l => decide (C.getD (s + l % (C.length - s)) 0 + 1 ≤ c))))) =
      true) :
    IsGreedyBATLZParse c T ps := by
  refine ⟨hbat, fun k hk ℓ' hlt hval => ?_⟩
  by_contra hgt
  have h1 := List.all_eq_true.mp hmax k (List.mem_range.mpr hk)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at h1
  rcases Bool.or_eq_true_iff.mp h1 with hbound | hno
  · have := of_decide_eq_true hbound; omega
  · have hv1 := isValidPrefix_mono (by omega : ps[k].copyLen + 1 ≤ ℓ') hval
    exact not_valid_of_check hno (Nat.succ_pos _) hv1

/-- Verification of the §3 LZ parse example (`main.tex:303–306`): `exAlabarLZ` is a leftward
parse (and a `c = 2` BAT-LZ parse) of `alabaralalabarda$` with exact chain lengths
`[0, 0, 1, 0, 1, 0, 1, 1, 2, 0, 2, 1, 2, 1, 0, 1, 0]`. -/
theorem example_alabaralalabarda_lz :
    IsLeftwardParse exAlabarText exAlabarLZ ∧
    chainLengths exAlabarLZ = [0, 0, 1, 0, 1, 0, 1, 1, 2, 0, 2, 1, 2, 1, 0, 1, 0] ∧
    IsBATLZParse 2 exAlabarText exAlabarLZ := by
  have hlp : IsLeftwardParse exAlabarText exAlabarLZ :=
    isLeftwardParse_of_check (by decide) (by decide)
  exact ⟨hlp, by decide, ⟨hlp, by decide⟩⟩

/-- Verification of the §3 `c = 1` BAT-LZ parse example (`main.tex:331–334`): `exAlabarBATLZ1`
is a `c = 1` BAT-LZ parse of `alabaralalabarda$` with exact chain lengths
`[0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]`. -/
theorem example_alabaralalabarda_batlz_c1 :
    IsBATLZParse 1 exAlabarText exAlabarBATLZ1 ∧
    chainLengths exAlabarBATLZ1 = [0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] := by
  have hlp : IsLeftwardParse exAlabarText exAlabarBATLZ1 :=
    isLeftwardParse_of_check (by decide) (by decide)
  exact ⟨⟨hlp, by decide⟩, by decide⟩

/-- **Non-optimality of Greedy BAT-LZ (§6, `main.tex:565–588`):** on `T = "alabaralalabarda$"`
with `c = 2`, both `exAlabarGreedyC2Bad` (8 phrases) and `exAlabarLZ` (7 phrases) are greedy
BAT-LZ parses, demonstrating that a greedy BAT-LZ parse need not achieve the minimum number of
phrases. -/
theorem example_greedy_batlz_nonoptimal :
    IsGreedyBATLZParse 2 exAlabarText exAlabarGreedyC2Bad ∧
    IsGreedyBATLZParse 2 exAlabarText exAlabarLZ ∧
    exAlabarLZ.length < exAlabarGreedyC2Bad.length ∧
    chainLengths exAlabarGreedyC2Bad = [0, 0, 1, 0, 2, 0, 1, 1, 2, 0, 2, 1, 0, 1, 0, 1, 0] := by
  have hbad_lp : IsLeftwardParse exAlabarText exAlabarGreedyC2Bad :=
    isLeftwardParse_of_check (by decide) (by decide)
  have hbad_bat : IsBATLZParse 2 exAlabarText exAlabarGreedyC2Bad := ⟨hbad_lp, by decide⟩
  exact ⟨isGreedyBATLZParse_of_check hbad_bat (by decide),
    isGreedyBATLZParse_of_check example_alabaralalabarda_lz.2.2 (by decide),
    by decide, by decide⟩

/-- **BAT-LZ1 positive-chain-length witness (§8, `main.tex:654`):** on `T = "alabaralalabarda$"`
with its 7-phrase LZ parse `exAlabarLZ` and `c = 1`, `batlz1Cut 1 exAlabarText exAlabarLZ` is a
valid `c = 1` BAT-LZ parse of length `7 + 3 = 10` (cutting at the 3 copied positions where
`0 < C[j]` and `C[j] % 2 = 0`), whereas counting all positions with `C[j] % 2 = 0` including the
7 explicit phrase-ending characters (`C[j] = 0`) gives `7 + 10 = 17 ≠ 10`. -/
theorem batlz1_zero_chain_witness :
    let C := chainLengths exAlabarLZ
    IsBATLZParse 1 exAlabarText (batlz1Cut 1 exAlabarText exAlabarLZ) ∧
    (batlz1Cut 1 exAlabarText exAlabarLZ).length =
      exAlabarLZ.length + ((List.range exAlabarText.length).filter (fun j =>
        decide (0 < C.getD j 0 ∧ C.getD j 0 % 2 = 0))).length ∧
    (batlz1Cut 1 exAlabarText exAlabarLZ).length ≠
      exAlabarLZ.length + ((List.range exAlabarText.length).filter (fun j =>
        decide (C.getD j 0 % 2 = 0))).length := by
  have hno : IsNonOverlapping exAlabarLZ := by
    intro k hk _
    have hchk : (List.range exAlabarLZ.length).all (fun j =>
      let p := exAlabarLZ.getD j ⟨0, 0, 'a'⟩
      decide (p.source + p.copyLen ≤ phraseStart exAlabarLZ j)) = true := by decide
    have h1 := List.all_eq_true.mp hchk k (List.mem_range.mpr hk)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at h1
    exact of_decide_eq_true h1
  exact ⟨batlz1Cut_isBATLZParse 1 example_alabaralalabarda_lz.1 hno,
    length_batlz1Cut 1 example_alabaralalabarda_lz.1, by decide⟩

end Papers.arxiv_2403_09893
