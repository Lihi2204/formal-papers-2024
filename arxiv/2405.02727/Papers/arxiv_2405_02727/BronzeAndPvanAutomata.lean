module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Barnoff, Curtis Bright, Jeffrey
   Shallit, "Using finite automata to compute the base-$b$ representation of the golden ratio
   and other quadratic irrationals", arXiv:2405.02727 (v1), https://arxiv.org/abs/2405.02727,
   DOI: https://doi.org/10.1007/978-3-031-71112-1_3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02727.OstrowskiBeatty
public import Papers.arxiv_2405_02727.ZeckendorfDigits
import all Papers.arxiv_2405_02727.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Synchronized `⌊n(√3 + 1)⌋` DFA and Bronze-Ratio Base-2 and Base-3 Automata

Formalizes Figure 5 (Section 4.2) and Figures 6–7 (Section 4.4.1) of Aaron Barnoff, Curtis Bright,
and Jeffrey Shallit, *"Using finite automata to compute the base-`b` representation of the golden
ratio and other quadratic irrationals"* (`arXiv:2405.02727v1`), under standard Lean axioms.

## Main declarations

* **Figure 5 (`pvanDFA`)**: `pvanStep`, `pvanIsAccept`, `pvanDFA`, `pvanInput5_13`,
  `pvanDFA_trace_5_13`, `pvanDFA_accepts_sound`, `exists_pvanDFA_accepts`,
  `pvanDFA_accepts_complete`, `pvanDFA_accepts_iff`, `pvanDFA_minimal`,
  `liveStateCount_pvanDFA_accepts`, `pvanDFA_card_le_of_accepts_eq`.
* **Figures 6–7 (`brb2DFAO`, `brb3DFAO`)**: `bronzeLen`, `bronzeWord`, `bronze_btbn_identity`,
  `bronze_btan_identity`, `bronzeBinetError`, `brb2DFAO`, `brb2DFAO_compute_replicate_zero_append`,
  `brb2DFAO_computes_bronze_base2`, `brb2DFAO_pow_two_digits`, `brb2DFAO_isMinimal`,
  `brb2DFAO_card_le`, `brb3DFAO`, `brb3DFAO_compute_replicate_zero_append`,
  `brb3DFAO_computes_bronze_base3`, `brb3DFAO_pow_three_digits`, `brb3DFAO_isMinimal`,
  `brb3DFAO_card_le`.

## Source correspondence & errata

* Section 4.2, Figure 5: `pvanStep` through `pvanDFA_card_le_of_accepts_eq`.
* Section 4.4.1, Figures 6–7: `brb2DFAO`, `brb3DFAO`.
* Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2405_02727

/-! ### Part 1: Figure 5 — 20-State Synchronized DFA `pvanDFA` for `⌊n(√3 + 1)⌋` -/

/-- Transition table of the 20-state synchronized DFA `pvanDFA` (Figure 5). -/
@[expose] def pvanStep (q : Fin 20) (ab : Fin 3 × Fin 3) : Option (Fin 20) :=
  match q.val, ab.1.val, ab.2.val with
  | 0, 0, 0 => some 0 | 0, 0, 1 => some 1 | 0, 0, 2 => some 2 | 2, 1, 0 => some 7
  | 1, 0, 0 => some 3 | 1, 1, 0 => some 4 | 1, 0, 1 => some 5 | 1, 1, 1 => some 6
  | 3, 1, 1 => some 2 | 3, 1, 0 => some 8 | 3, 2, 1 => some 9 | 3, 2, 2 => some 10
  | 4, 0, 0 => some 11 | 4, 0, 1 => some 12 | 5, 2, 0 => some 13 | 6, 0, 0 => some 14
  | 7, 0, 2 => some 2 | 7, 0, 1 => some 8 | 7, 0, 0 => some 15 | 9, 0, 1 => some 16
  | 8, 0, 0 => some 3 | 8, 0, 1 => some 5 | 8, 1, 1 => some 6 | 10, 0, 0 => some 17
  | 11, 0, 2 => some 2 | 11, 0, 0 => some 4 | 11, 0, 1 => some 8 | 12, 1, 0 => some 4
  | 13, 0, 1 => some 5 | 13, 0, 0 => some 18 | 14, 0, 1 => some 6 | 16, 0, 0 => some 4
  | 15, 0, 0 => some 7 | 15, 0, 1 => some 12
  | 17, 0, 1 => some 2 | 17, 0, 0 => some 8 | 17, 1, 1 => some 9 | 17, 1, 2 => some 10
  | 18, 1, 1 => some 2 | 18, 2, 1 => some 9 | 18, 2, 2 => some 10 | 18, 1, 0 => some 19
  | 19, 0, 1 => some 5 | 19, 1, 1 => some 6 | 19, 0, 0 => some 18 | _, _, _ => none

/-- Boolean acceptance predicate for `pvanDFA`: states `0, 4, 14, 19`. -/
@[expose] def pvanIsAccept (q : Fin 20) : Bool := q == 0 || q == 4 || q == 14 || q == 19

/-- 20-state synchronized partial DFA (Figure 5) for `⌊n(√3 + 1)⌋` on `[0, \overline{2, 1}]`. -/
@[expose] def pvanDFA : PartialDFA (Fin 3 × Fin 3) (Fin 20) where
  step := pvanStep; start := 0; accept := {0, 4, 14, 19}

/-- Explicit start state of `pvanDFA`. -/
@[simp, grind =] theorem pvanDFA_start : pvanDFA.start = 0 := rfl
/-- Explicit step function of `pvanDFA`. -/
@[simp, grind =] theorem pvanDFA_step : pvanDFA.step = pvanStep := rfl
private def pvanEvalFrom (s : Option (Fin 20)) (w : List (Fin 3 × Fin 3)) : Option (Fin 20) :=
  w.foldl (fun q a ↦ q.bind fun r ↦ pvanStep r a) s
private theorem pvanDFA_evalFrom_eq (s : Option (Fin 20)) (w : List (Fin 3 × Fin 3)) :
    pvanDFA.evalFrom s w = pvanEvalFrom s w := pvanDFA.evalFrom_def s w
private theorem pvanDFA_eval_eq (w : List (Fin 3 × Fin 3)) :
    pvanDFA.eval w = pvanEvalFrom (some 0) w := by
  rw [pvanDFA.eval_def, pvanDFA_start, pvanDFA_evalFrom_eq]
private theorem pvanDFA_eval_append_singleton (w : List (Fin 3 × Fin 3)) (a : Fin 3 × Fin 3) :
    pvanDFA.eval (w ++ [a]) = (pvanDFA.eval w).bind (fun r ↦ pvanStep r a) := by
  rw [pvanDFA.eval_def, pvanDFA.evalFrom_append, ← pvanDFA.eval_def, pvanDFA.evalFrom_cons,
    pvanDFA.evalFrom_nil]; rfl

/-- Acceptance predicate characterization for `pvanDFA`. -/
theorem mem_pvanDFA_accept_iff (q : Fin 20) : q ∈ pvanDFA.accept ↔ pvanIsAccept q = true := by
  fin_cases q <;> simp [pvanDFA, pvanIsAccept]

/-- Worked input `[0,1][0,0][1,0][1,1][0,0]` (Section 4.2) pairing `(5)_β` with `(13)_β`. -/
@[expose] def pvanInput5_13 : List (Fin 3 × Fin 3) := [(0, 1), (0, 0), (1, 0), (1, 1), (0, 0)]

/-- Exact trace of `pvanDFA` on `pvanInput5_13` (Section 4.2): visits `1, 3, 8, 6, 14`, accepts. -/
theorem pvanDFA_trace_5_13 :
    pvanDFA.eval [(0, 1)] = some 1 ∧ pvanDFA.eval [(0, 1), (0, 0)] = some 3 ∧
      pvanDFA.eval [(0, 1), (0, 0), (1, 0)] = some 8 ∧
      pvanDFA.eval [(0, 1), (0, 0), (1, 0), (1, 1)] = some 6 ∧
      pvanDFA.eval pvanInput5_13 = some 14 ∧ pvanInput5_13 ∈ pvanDFA.accepts ∧
      ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients (pvanInput5_13.map Prod.fst) = 5 ∧
      ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients (pvanInput5_13.map Prod.snd) =
        13 := by
  simp only [pvanDFA_eval_eq, pvanDFA.mem_accepts_iff]
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    ⟨14, by simp [pvanDFA], by decide⟩, by decide, by decide⟩

/-- Leading-zero invariance of `pvanDFA.eval` under prepending copies of `(0, 0)`. -/
theorem pvanDFA_eval_replicate_zero_append (k : ℕ) (w : List (Fin 3 × Fin 3)) :
    pvanDFA.eval (List.replicate k (0, 0) ++ w) = pvanDFA.eval w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, pvanDFA_eval_eq, ← ih, pvanDFA_eval_eq]; rfl

/-- Leading-zero invariance of `pvanDFA.accepts`. -/
theorem pvanDFA_accepts_replicate_zero_append (k : ℕ) (w : List (Fin 3 × Fin 3)) :
    List.replicate k (0, 0) ++ w ∈ pvanDFA.accepts ↔ w ∈ pvanDFA.accepts := by
  simp only [pvanDFA.mem_accepts_iff, pvanDFA_eval_replicate_zero_append]

/-! #### Internal 6-State Ostrowski `[0, \overline{2, 1}]` Validity DFA -/

private def pvanOstBaseStep (b : Fin 6) (a : Fin 3) : Option (Fin 6) := match b.val, a.val with
  | 0, 0 => some 0 | 0, 1 => some 1 | 0, 2 => some 2 | 1, 0 => some 0 | 1, 1 => some 3
  | 2, 0 => some 4 | 3, 0 => some 5 | 4, 0 => some 5 | 4, 1 => some 5 | 4, 2 => some 2
  | 5, 0 => some 4 | 5, 1 => some 3 | _, _ => none
private def pvanOstBaseEval : List (Fin 3) → Option (Fin 6) :=
  List.foldl (fun s a ↦ s.bind (fun b ↦ pvanOstBaseStep b a)) (some 0)
private def pvanOstBaseAcc (b : Fin 6) : Bool := b == 0 || b == 1 || b == 5
private theorem pvanOstBaseEval_append (w : List (Fin 3)) (a : Fin 3) :
    pvanOstBaseEval (w ++ [a]) = (pvanOstBaseEval w).bind (fun b ↦ pvanOstBaseStep b a) := by
  simp [pvanOstBaseEval, List.foldl_append]
private def pvanD0 : ℕ → ℕ := sqrtThreeSubOneDivTwoPartialQuotients
private def pvanD1 : ℕ → ℕ | 0 => 0 | n + 1 => if n % 2 = 0 then 1 else 2
private theorem pvanD0_succ (n : ℕ) :
    sqrtThreeSubOneDivTwoPartialQuotients (n + 1) = if n % 2 = 0 then 2 else 1 := rfl
private theorem ostWordDigit_eq (w : List ℕ) (i : ℕ) :
    ostrowskiWordDigit w i = w.reverse.getD i 0 := rfl
private theorem pvanD0_shift (i : ℕ) : pvanD0 (i + 2) = pvanD1 (i + 1) := by
  rw [pvanD0, pvanD0_succ]; simp only [pvanD1]; split_ifs <;> omega
private theorem pvanD1_shift (i : ℕ) : pvanD1 (i + 2) = pvanD0 (i + 1) := by
  rw [pvanD0, pvanD0_succ]; simp only [pvanD1]; split_ifs <;> omega
private theorem ostDigit_concat_zero (w : List ℕ) (a : ℕ) :
    ostrowskiWordDigit (w ++ [a]) 0 = a := by simp [ostWordDigit_eq, List.getD_eq_getElem?_getD]
private theorem ostDigit_concat_succ (w : List ℕ) (a i : ℕ) :
    ostrowskiWordDigit (w ++ [a]) (i + 1) = ostrowskiWordDigit w i := by
  simp [ostWordDigit_eq, List.getD_eq_getElem?_getD]
private theorem ostWordDigit_getElem {u : List ℕ} {idx : ℕ} (h : idx < u.length) :
    ostrowskiWordDigit u (u.length - 1 - idx) = u[idx] := by
  simp only [ostWordDigit_eq, List.getD_eq_getElem?_getD, List.getElem?_reverse,
    show u.length - 1 - idx < u.length by omega,
    show u.length - 1 - (u.length - 1 - idx) = idx by omega,
    List.getElem?_eq_getElem h, Option.getD_some]
private theorem exists_append_singleton_of_ne_nil {α : Type*} {w : List α} (hw : w ≠ []) :
    ∃ u x, w = u ++ [x] := ⟨w.dropLast, w.getLast hw, (List.dropLast_append_getLast hw).symm⟩
private theorem getLast?_eq_some_iff_digit0 {c : ℕ} {w : List (Fin (c + 1))} (hw : w ≠ [])
    (x : Fin (c + 1)) : w.getLast? = some x ↔ ostrowskiWordDigit (w.map Fin.val) 0 = x.val := by
  rcases exists_append_singleton_of_ne_nil hw with ⟨u, y, rfl⟩
  simp only [List.getLast?_concat, Option.some.injEq, List.map_append, List.map_singleton,
    ostDigit_concat_zero]
  exact ⟨fun h ↦ by rw [h], fun h ↦ Fin.ext h⟩
private def pvanOstRules (d : ℕ → ℕ) (w : List (Fin 3)) : Prop :=
  let f := ostrowskiWordDigit (w.map Fin.val)
  (∀ i < w.length, f i ≤ d (i + 1)) ∧ (∀ i < w.length, 1 ≤ i → f i = d (i + 1) → f (i - 1) = 0)
private theorem pvanOstRules_append {d d' : ℕ → ℕ} (hsh : ∀ i, d (i + 2) = d' (i + 1))
    (w : List (Fin 3)) (a : Fin 3) :
    pvanOstRules d (w ++ [a]) ↔ pvanOstRules d' w ∧ a.val ≤ d 1 ∧
      (w ≠ [] → ostrowskiWordDigit (w.map Fin.val) 0 = d 2 → a = 0) := by
  simp only [pvanOstRules, List.length_append, List.length_singleton, List.map_append,
    List.map_singleton]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun i hi ↦ by have := h1 (i + 1) (by omega); rwa [ostDigit_concat_succ,
        hsh] at this,
      fun i hi hi1 heq ↦ by
        have := h2 (i + 1) (by omega) (by omega) (by rwa [ostDigit_concat_succ, hsh])
        rwa [Nat.add_sub_cancel, show i = (i - 1) + 1 by omega, ostDigit_concat_succ] at this⟩,
      by simpa [ostDigit_concat_zero] using h1 0 (by omega), fun hw h0 ↦ by
        have := h2 1 (Nat.succ_lt_succ (List.length_pos_iff.mpr hw)) le_rfl
          (by rwa [ostDigit_concat_succ])
        rw [ostDigit_concat_zero] at this; exact Fin.ext this⟩,
    fun ⟨⟨h1, h2⟩, ha, hlast⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi hi1 heq ↦ ?_⟩⟩
  · rcases i with _ | j; · rwa [ostDigit_concat_zero]
    · rw [ostDigit_concat_succ, hsh]; exact h1 j (by omega)
  · rcases i with _ | _ | k; · omega
    · rw [ostDigit_concat_succ] at heq
      rw [Nat.sub_self, ostDigit_concat_zero, hlast (fun h ↦ by simp [h] at hi) heq]; rfl
    · rw [ostDigit_concat_succ, hsh] at heq
      simpa [ostDigit_concat_succ] using h2 (k + 1) (by omega) (by omega) heq
private def pvanE_lt2 (w : List (Fin 3)) : Prop := pvanOstRules pvanD0 w ∧ w.getLast? ≠ some 2
private def pvanE_eq2 (w : List (Fin 3)) : Prop := pvanOstRules pvanD0 w ∧ w.getLast? = some 2
private def pvanO_eq0 (w : List (Fin 3)) : Prop :=
  pvanOstRules pvanD1 w ∧ (w = [] ∨ w.getLast? = some 0)
private def pvanO_eq1 (w : List (Fin 3)) : Prop := pvanOstRules pvanD1 w ∧ w.getLast? = some 1
private theorem pvanE_lt2_iff_isValid (w : List (Fin 3)) :
    pvanE_lt2 w ↔ IsValidOstrowskiFinWord sqrtThreeSubOneDivTwoPartialQuotients w := by
  rw [isValidOstrowskiFinWord_iff, isValidOstrowskiWord_iff, isValidOstrowski_iff]
  simp only [List.length_map, pvanE_lt2, pvanOstRules, pvanD0]
  refine ⟨fun ⟨⟨h1, h2⟩, hlast⟩ ↦ ⟨fun hpos ↦ ?_, fun i hi _ ↦ h1 i hi, h2⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨⟨fun i hi ↦ ?_, h2⟩, fun hlast ↦ ?_⟩⟩
  · have hle := h1 0 hpos
    have hne2 : ostrowskiWordDigit (w.map Fin.val) 0 ≠ 2 := fun h ↦
      hlast ((getLast?_eq_some_iff_digit0 (List.ne_nil_of_length_pos hpos) 2).mpr h)
    change ostrowskiWordDigit (w.map Fin.val) 0 < 2; change _ ≤ 2 at hle; omega
  · rcases i with _ | j; · have := h0 hi; change _ < 2 at this; change _ ≤ 2; omega
    · exact h1 (j + 1) hi (Nat.succ_pos j)
  · have hw : w ≠ [] := fun h ↦ by simp [h] at hlast
    have h2eq := (getLast?_eq_some_iff_digit0 hw 2).mp hlast; change _ = 2 at h2eq
    have hlt := h0 (List.length_pos_iff.mpr hw); change _ < 2 at hlt; omega
private def pvanBaseFlags : Option (Fin 6) → Bool × Bool × Bool × Bool
  | some ⟨0, _⟩ => (true, false, true, false) | some ⟨1, _⟩ => (true, false, false, true)
  | some ⟨2, _⟩ => (false, true, false, false) | some ⟨3, _⟩ => (false, false, false, true)
  | some ⟨4, _⟩ => (false, false, true, false) | some ⟨5, _⟩ => (true, false, false, false)
  | _ => (false, false, false, false)
private theorem map_ofNat_val_eq {c : ℕ} {d : ℕ → ℕ} {u : List ℕ}
    (hu : IsValidOstrowskiWord d u) (hbd : ∀ i, d (i + 1) ≤ c) :
    (u.map (Fin.ofNat (c + 1))).map Fin.val = u := by
  rw [show (u.map (Fin.ofNat (c + 1))).map Fin.val = u.map (· % (c + 1)) by
    simp [List.map_map, Function.comp_def]]
  conv_rhs => rw [← List.map_id u]
  refine List.map_congr_left fun x hx ↦ Nat.mod_eq_of_lt ?_
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
  rw [← ostWordDigit_getElem hidx]; rw [isValidOstrowskiWord_iff, isValidOstrowski_iff] at hu
  rcases hr : u.length - 1 - idx with _ | j
  · have := hu.1 (by omega); have : d 1 ≤ c := hbd 0; omega
  · have := hu.2.1 (j + 1) (by omega) (Nat.succ_pos j); have := hbd (j + 1); omega
private theorem pvanOstBaseEval_spec (w : List (Fin 3)) :
    let fl := pvanBaseFlags (pvanOstBaseEval w)
    (pvanE_lt2 w ↔ fl.1 = true) ∧ (pvanE_eq2 w ↔ fl.2.1 = true) ∧
      (pvanO_eq0 w ↔ fl.2.2.1 = true) ∧ (pvanO_eq1 w ↔ fl.2.2.2 = true) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [pvanOstBaseEval, List.foldl_nil, pvanBaseFlags, pvanE_lt2, pvanE_eq2, pvanO_eq0,
      pvanO_eq1, pvanOstRules]
    have hnil : ∀ d : ℕ → ℕ, (∀ i < 0, ostrowskiWordDigit [] i ≤ d (i + 1)) ∧
        ∀ i < 0, 1 ≤ i → ostrowskiWordDigit [] i = d (i + 1) →
          ostrowskiWordDigit [] (i - 1) = 0 := fun _ ↦ ⟨fun _ h ↦ by simp at h, fun _ h _ _ ↦ by
            simp at h⟩
    exact ⟨⟨fun _ ↦ rfl, fun _ ↦ ⟨hnil _, by simp⟩⟩, by simp,
      ⟨fun _ ↦ rfl, fun _ ↦ ⟨hnil _, Or.inl trivial⟩⟩, by simp⟩
  | append_singleton u a ih =>
    rcases ih with ⟨hE0, hE2, hO0, hO1⟩; rw [pvanOstBaseEval_append]
    have hstep : ∀ (s : Option (Fin 6)) (x : Fin 3), let f := pvanBaseFlags s
        let f' := pvanBaseFlags (s.bind (fun b ↦ pvanOstBaseStep b x))
        (f'.1 = ((x == 0 && (f.2.2.1 || f.2.2.2)) || (x == 1 && f.2.2.1))) ∧
        (f'.2.1 = (x == 2 && f.2.2.1)) ∧ (f'.2.2.1 = (x == 0 && (f.1 || f.2.1))) ∧
        (f'.2.2.2 = (x == 1 && f.1)) := by
      rintro (_ | b) x; · fin_cases x <;> decide
      · fin_cases b <;> fin_cases x <;> decide
    rcases hstep (pvanOstBaseEval u) a with ⟨s1, s2, s3, s4⟩
    have hD0 := pvanOstRules_append pvanD0_shift u a
    have hD1 := pvanOstRules_append pvanD1_shift u a
    have hO_split : pvanOstRules pvanD1 u → pvanO_eq0 u ∨ pvanO_eq1 u := fun hr ↦ by
      by_cases hu : u = []; · exact Or.inl ⟨hr, Or.inl hu⟩
      · rcases exists_append_singleton_of_ne_nil hu with ⟨v, y, rfl⟩
        have hy : y.val ≤ 1 := by
          simpa [List.map_append, ostDigit_concat_zero, pvanD1] using hr.1 0 (by simp)
        fin_cases y; exacts [Or.inl ⟨hr, Or.inr (by simp)⟩, Or.inr ⟨hr, by simp⟩, by simp at hy]
    have hNotO1 : pvanO_eq0 u → ¬ (u ≠ [] ∧ ostrowskiWordDigit (u.map Fin.val) 0 = 1) := by
      rintro ⟨_, rfl | hl⟩ ⟨hne, h0⟩; · exact hne rfl
      · have := (getLast?_eq_some_iff_digit0 hne 0).mp hl; simp at this; omega
    have hNoLast1 : pvanOstRules pvanD1 u →
        (u ≠ [] → ostrowskiWordDigit (u.map Fin.val) 0 = 1 → False) → pvanO_eq0 u := fun hr1 h10 ↦
      (hO_split hr1).elim id fun ⟨_, hl1⟩ ↦
        have hu : u ≠ [] := fun h ↦ by simp [h] at hl1
        absurd ((getLast?_eq_some_iff_digit0 hu 1).mp hl1) (h10 hu)
    have hE_lt2' : pvanE_lt2 (u ++ [a]) ↔
        (a = 0 ∧ (pvanO_eq0 u ∨ pvanO_eq1 u)) ∨ (a = 1 ∧ pvanO_eq0 u) := by
      simp only [pvanE_lt2, hD0, List.getLast?_concat]
      refine ⟨fun ⟨⟨hr1, _, h10⟩, ha2⟩ ↦ ?_, ?_⟩
      · fin_cases a
        exacts [Or.inl ⟨rfl, hO_split hr1⟩,
          Or.inr ⟨rfl, hNoLast1 hr1 fun hu h1 ↦ absurd (h10 hu h1) (by decide)⟩, absurd rfl ha2]
      · rintro (⟨rfl, ⟨hr1, _⟩ | ⟨hr1, _⟩⟩ | ⟨rfl, h0⟩)
        exacts [⟨⟨hr1, by decide, fun _ _ ↦ rfl⟩, by decide⟩,
          ⟨⟨hr1, by decide, fun _ _ ↦ rfl⟩, by decide⟩,
          ⟨⟨h0.1, by decide, fun hu h1 ↦ absurd ⟨hu, h1⟩ (hNotO1 h0)⟩, by decide⟩]
    have hE_eq2' : pvanE_eq2 (u ++ [a]) ↔ a = 2 ∧ pvanO_eq0 u := by
      simp only [pvanE_eq2, hD0, List.getLast?_concat, Option.some.injEq]
      exact ⟨by rintro ⟨⟨hr1, _, h10⟩, rfl⟩
                exact ⟨rfl, hNoLast1 hr1 fun hu h1 ↦ absurd (h10 hu h1) (by decide)⟩,
        by rintro ⟨rfl, h0⟩
           exact ⟨⟨h0.1, by decide, fun hu h1 ↦ absurd ⟨hu, h1⟩ (hNotO1 h0)⟩, rfl⟩⟩
    have hO_eq0' : pvanO_eq0 (u ++ [a]) ↔ a = 0 ∧ (pvanE_lt2 u ∨ pvanE_eq2 u) := by
      simp only [pvanO_eq0, hD1, List.getLast?_concat, Option.some.injEq]
      refine ⟨by rintro ⟨⟨hr0, _, _⟩, hnil | rfl⟩; · simp at hnil
                 exact ⟨rfl, if h2 : u.getLast? = some 2 then Or.inr ⟨hr0, h2⟩
                   else Or.inl ⟨hr0, h2⟩⟩,
        by rintro ⟨rfl, ⟨hr0, _⟩ | ⟨hr0, _⟩⟩ <;>
          exact ⟨⟨hr0, by decide, fun _ _ ↦ rfl⟩, Or.inr rfl⟩⟩
    have hO_eq1' : pvanO_eq1 (u ++ [a]) ↔ a = 1 ∧ pvanE_lt2 u := by
      simp only [pvanO_eq1, hD1, List.getLast?_concat, Option.some.injEq]
      exact ⟨by rintro ⟨⟨hr0, _, h20⟩, rfl⟩; refine ⟨rfl, hr0, fun hl2 ↦ ?_⟩
                have hu : u ≠ [] := fun h ↦ by simp [h] at hl2
                exact absurd (h20 hu ((getLast?_eq_some_iff_digit0 hu 2).mp hl2)) (by decide),
        by rintro ⟨rfl, hr0, hne2⟩
           exact ⟨⟨hr0, by decide, fun hu h2 ↦
             absurd ((getLast?_eq_some_iff_digit0 hu 2).mpr h2) hne2⟩, rfl⟩⟩
    exact ⟨by rw [hE_lt2', hO0, hO1, s1]; simp, by rw [hE_eq2', hO0, s2]; simp,
      by rw [hO_eq0', hE0, hE2, s3]; simp, by rw [hO_eq1', hE0, s4]; simp⟩
private theorem pvanOstBaseEval_accepts_iff (w : List (Fin 3)) :
    (∃ b : Fin 6, pvanOstBaseEval w = some b ∧ pvanOstBaseAcc b = true) ↔
      IsValidOstrowskiFinWord sqrtThreeSubOneDivTwoPartialQuotients w := by
  rw [← pvanE_lt2_iff_isValid, (pvanOstBaseEval_spec w).1]
  cases pvanOstBaseEval w with | none => simp [pvanBaseFlags] | some b => fin_cases b <;> decide

/-! #### Coupled Recurrences and Exact `ℤ[√3]/2` Invariant for `pvanDFA` -/

private theorem cfDen_cfNum_pvan_succ (k : ℕ) :
    GenContFract.cfDen (fun j ↦ pvanD0 (j + 1)) (k + 1) =
      2 * GenContFract.cfDen (fun j ↦ pvanD1 (j + 1)) k +
        GenContFract.cfNum (fun j ↦ pvanD1 (j + 1)) k ∧
    GenContFract.cfNum (fun j ↦ pvanD0 (j + 1)) (k + 1) =
      GenContFract.cfDen (fun j ↦ pvanD1 (j + 1)) k ∧
    GenContFract.cfDen (fun j ↦ pvanD1 (j + 1)) (k + 1) =
      GenContFract.cfDen (fun j ↦ pvanD0 (j + 1)) k +
        GenContFract.cfNum (fun j ↦ pvanD0 (j + 1)) k ∧
    GenContFract.cfNum (fun j ↦ pvanD1 (j + 1)) (k + 1) =
      GenContFract.cfDen (fun j ↦ pvanD0 (j + 1)) k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | n; · decide
    · decide
    · rcases ih n (by omega) with ⟨h0d, h0n, h1d, h1n⟩
      rcases ih (n + 1) (by omega) with ⟨h0d', h0n', h1d', h1n'⟩
      have heq : n + 2 + 1 = (n + 1) + 2 := by omega
      exact ⟨by rw [heq, GenContFract.cfDen_add_two, pvanD0_shift, h0d', h0d,
          GenContFract.cfDen_add_two, GenContFract.cfNum_add_two]; ring,
        by rw [heq, GenContFract.cfNum_add_two, pvanD0_shift, h0n', h0n,
          GenContFract.cfDen_add_two],
        by rw [heq, GenContFract.cfDen_add_two, pvanD1_shift, h1d', h1d,
          GenContFract.cfDen_add_two, GenContFract.cfNum_add_two]; ring,
        by rw [heq, GenContFract.cfNum_add_two, pvanD1_shift, h1n', h1n,
          GenContFract.cfDen_add_two]⟩
private def pvanS0 (w : List (Fin 3)) : ℕ := ostrowskiFinWordEval pvanD0 w
private def pvanT0 (w : List (Fin 3)) : ℕ :=
  ostrowskiNumEval pvanD0 (ostrowskiWordDigit (w.map Fin.val)) w.length
private def pvanS1 (w : List (Fin 3)) : ℕ := ostrowskiFinWordEval pvanD1 w
private def pvanT1 (w : List (Fin 3)) : ℕ :=
  ostrowskiNumEval pvanD1 (ostrowskiWordDigit (w.map Fin.val)) w.length
private theorem ostEval_append_gen {c : ℕ} {d d' : ℕ → ℕ} (m : ℕ)
    (hden : ∀ k, GenContFract.cfDen (fun j ↦ d (j + 1)) (k + 1) =
      m * GenContFract.cfDen (fun j ↦ d' (j + 1)) k + GenContFract.cfNum (fun j ↦ d' (j + 1)) k)
    (hnum : ∀ k, GenContFract.cfNum (fun j ↦ d (j + 1)) (k + 1) =
      GenContFract.cfDen (fun j ↦ d' (j + 1)) k)
    (w : List (Fin (c + 1))) (a : Fin (c + 1)) :
    ostrowskiFinWordEval d (w ++ [a]) = m * ostrowskiFinWordEval d' w +
      ostrowskiNumEval d' (ostrowskiWordDigit (w.map Fin.val)) w.length + a.val ∧
    ostrowskiNumEval d (ostrowskiWordDigit ((w ++ [a]).map Fin.val)) (w ++ [a]).length =
      ostrowskiFinWordEval d' w := by
  constructor
  · rw [ostrowskiFinWordEval_eq, ostrowskiWordEval_def, show ((w ++ [a]).map Fin.val).length =
        w.length + 1 by simp, ostrowskiEval_def, Fin.sum_univ_succ]
    simp only [List.map_append, List.map_singleton, Fin.val_zero, ostDigit_concat_zero,
      GenContFract.cfDen_zero, mul_one, ostrowskiFinWordEval_eq, ostrowskiWordEval_def,
      List.length_map, ostrowskiEval_def, ostrowskiNumEval_def]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, add_comm a.val]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.val_succ, ostDigit_concat_succ, hden]; ring
  · rw [List.length_append, List.length_singleton, ostrowskiNumEval_def, Fin.sum_univ_succ]
    simp only [List.map_append, List.map_singleton, Fin.val_zero, GenContFract.cfNum_zero,
      mul_zero, zero_add, ostrowskiFinWordEval_eq, ostrowskiWordEval_def, List.length_map,
      ostrowskiEval_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.val_succ, ostDigit_concat_succ, hnum]
private theorem pvanST0_append (w : List (Fin 3)) (a : Fin 3) :
    pvanS0 (w ++ [a]) = 2 * pvanS1 w + pvanT1 w + a.val ∧ pvanT0 (w ++ [a]) = pvanS1 w :=
  ostEval_append_gen 2 (fun k ↦ (cfDen_cfNum_pvan_succ k).1)
    (fun k ↦ (cfDen_cfNum_pvan_succ k).2.1) w a
private theorem pvanST1_append (w : List (Fin 3)) (a : Fin 3) :
    pvanS1 (w ++ [a]) = pvanS0 w + pvanT0 w + a.val ∧ pvanT1 (w ++ [a]) = pvanS0 w := by
  have h := ostEval_append_gen 1
    (fun k ↦ by simpa [one_mul] using (cfDen_cfNum_pvan_succ k).2.2.1)
    (fun k ↦ (cfDen_cfNum_pvan_succ k).2.2.2) w a
  exact ⟨by simpa [one_mul, pvanS1, pvanS0, pvanT0] using h.1, h.2⟩
private noncomputable def pvanE0 (w : List (Fin 3)) : ℝ :=
  (pvanS0 w : ℝ) * ((Real.sqrt 3 - 1) / 2) - (pvanT0 w : ℝ)
private noncomputable def pvanE1 (w : List (Fin 3)) : ℝ :=
  (pvanS1 w : ℝ) * (Real.sqrt 3 - 1) - (pvanT1 w : ℝ)
private theorem pvanE0_append (w : List (Fin 3)) (a : Fin 3) : pvanE0 (w ++ [a]) =
    -((Real.sqrt 3 - 1) / 2) * pvanE1 w + (a.val : ℝ) * ((Real.sqrt 3 - 1) / 2) := by
  simp only [pvanE0, pvanE1, (pvanST0_append w a).1, (pvanST0_append w a).2, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
private theorem pvanE1_append (w : List (Fin 3)) (a : Fin 3) :
    pvanE1 (w ++ [a]) = -(Real.sqrt 3 - 1) * pvanE0 w + (a.val : ℝ) * (Real.sqrt 3 - 1) := by
  simp only [pvanE0, pvanE1, (pvanST1_append w a).1, (pvanST1_append w a).2, Nat.cast_add]
  ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
private def pvanX0 (w : List (Fin 3 × Fin 3)) : ℤ := (pvanS0 (w.map Prod.snd) : ℤ) -
  2 * (pvanS0 (w.map Prod.fst) : ℤ) - 2 * (pvanT0 (w.map Prod.fst) : ℤ)
private def pvanY0 (w : List (Fin 3 × Fin 3)) : ℤ :=
  (pvanT0 (w.map Prod.snd) : ℤ) - (pvanS0 (w.map Prod.fst) : ℤ)
private def pvanX1 (w : List (Fin 3 × Fin 3)) : ℤ :=
  (pvanS1 (w.map Prod.snd) : ℤ) - 2 * (pvanS1 (w.map Prod.fst) : ℤ) - (pvanT1 (w.map Prod.fst) : ℤ)
private def pvanY1 (w : List (Fin 3 × Fin 3)) : ℤ :=
  (pvanT1 (w.map Prod.snd) : ℤ) - 2 * (pvanS1 (w.map Prod.fst) : ℤ)
private theorem pvanXY_append (w : List (Fin 3 × Fin 3)) (ab : Fin 3 × Fin 3) :
    pvanX0 (w ++ [ab]) = 2 * pvanX1 w + pvanY1 w + (ab.2.val : ℤ) - 2 * (ab.1.val : ℤ) ∧
    pvanY0 (w ++ [ab]) = pvanX1 w - (ab.1.val : ℤ) ∧
    pvanX1 (w ++ [ab]) = pvanX0 w + pvanY0 w + (ab.2.val : ℤ) - 2 * (ab.1.val : ℤ) ∧
    pvanY1 (w ++ [ab]) = pvanX0 w - 2 * (ab.1.val : ℤ) := by
  simp only [pvanX0, pvanY0, pvanX1, pvanY1, List.map_append, List.map_singleton,
    (pvanST0_append _ _).1, (pvanST0_append _ _).2, (pvanST1_append _ _).1, (pvanST1_append _ _).2]
  push_cast; exact ⟨by ring, by ring, by ring, by ring⟩
private def pvanPhase (q : Fin 20) : Bool :=
  q == 3 || q == 5 || q == 6 || q == 7 || q == 11 || q == 12 || q == 16 || q == 17 || q == 18
private def pvanCanZero (q : Fin 20) : Bool := q == 0 || q == 1 || q == 2 || q == 3 || q == 5
private def pvanXY (q : Fin 20) : ℤ × ℤ := match q.val with
  | 0 | 4 | 7 | 11 | 15 | 16 => (0, 0) | 1 | 8 | 12 | 13 | 19 => (1, 0) | 2 => (2, 0)
  | 3 | 18 => (1, 1) | 5 => (2, 1) | 6 | 9 => (0, -1) | 10 => (1, -1) | 14 => (-1, 0)
  | _ => (0, 1)
private def pvanLo (q : Fin 20) : ℤ × ℤ := match q.val with
  | 0 | 1 | 4 | 6 | 7 => (0, 0) | 2 | 3 | 8 | 11 | 12 | 14 | 15 => (1, -1)
  | 5 | 16 | 17 | 18 => (2, -2) | 9 | 10 | 19 => (1, 0) | _ => (3, -1)
private def pvanHi (q : Fin 20) : ℤ × ℤ := match q.val with
  | 0 | 1 | 11 | 14 | 15 => (0, 0) | 2 | 19 => (3, -1) | 3 | 5 | 12 => (4, -2)
  | 4 | 8 => (1, 0) | 6 | 7 | 9 | 10 | 13 => (2, 0) | _ => (1, -1)
private def pvanBase1 (q : Fin 20) : List (Fin 6) := match q.val with
  | 0 | 1 => [0] | 2 | 4 | 8 => [0, 1, 5] | 3 | 5 | 11 | 12 => [0, 4] | 6 | 7 => [0, 1, 3, 4]
  | 9 | 10 => [2, 5] | 13 => [2] | 14 | 15 => [0, 5] | 16 | 17 | 18 => [4] | _ => [5]
private def pvanBase2 (q : Fin 20) : List (Fin 6) := match q.val with
  | 0 => [0] | 1 => [1] | 2 => [1, 2, 5] | 3 | 7 | 11 | 18 => [0, 4]
  | 4 | 13 | 14 | 15 | 19 => [0, 5] | 5 | 6 | 12 => [1, 3] | 8 => [0, 1, 5]
  | 9 => [1, 5] | 10 => [2] | 16 => [3] | _ => [4]
private noncomputable def quadVal3 (M : ℕ) (p : ℤ × ℤ) : ℝ :=
  ((p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 3) / (M : ℝ)
private def pvanAff (p : ℤ × ℤ) (a : Fin 3) : ℤ × ℤ :=
  (p.1 - 3 * p.2 - 2 * (a.val : ℤ), p.2 - p.1 + 2 * (a.val : ℤ))
private theorem quadVal3_pvanAff0 (p : ℤ × ℤ) (a : Fin 3) :
    quadVal3 4 (pvanAff p a) =
      -((Real.sqrt 3 - 1) / 2) * quadVal3 2 p + (a.val : ℝ) * ((Real.sqrt 3 - 1) / 2) := by
  simp only [quadVal3, pvanAff, Nat.cast_ofNat, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
private theorem quadVal3_pvanAff1 (p : ℤ × ℤ) (a : Fin 3) :
    quadVal3 2 (pvanAff p a) =
      -(Real.sqrt 3 - 1) * quadVal3 2 p + (a.val : ℝ) * (Real.sqrt 3 - 1) := by
  simp only [quadVal3, pvanAff, Nat.cast_ofNat, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
private theorem quadVal3_le {M : ℕ} (hM : 0 < M) {a₁ b₁ a₂ b₂ : ℤ}
    (h : quadLeZ 3 a₁ b₁ a₂ b₂ = true) : quadVal3 M (a₁, b₁) ≤ quadVal3 M (a₂, b₂) :=
  div_le_div_of_nonneg_right (quadLeZ_sound h) (Nat.cast_pos.mpr hM).le
private def pvanTransCheck : Bool :=
  (List.finRange 20).all fun q ↦ (List.finRange 3).all fun a ↦ (List.finRange 3).all fun b ↦
    match pvanStep q (a, b) with
    | none => true
    | some q' =>
      let okB1 := (pvanBase1 q).all fun b1 ↦
        match pvanOstBaseStep b1 a with | none => false | some b1' => (pvanBase1 q').contains b1'
      let okB2 := (pvanBase2 q).all fun b2 ↦
        match pvanOstBaseStep b2 b with | none => false | some b2' => (pvanBase2 q').contains b2'
      let okZ := !(pvanCanZero q && a == 0) || pvanCanZero q'
      let ok01 := (if q' == 0 then q == 0 && a == 0 && b == 0 else true) &&
        (if q' == 1 then q == 0 && a == 0 && b == 1 else true)
      let okPh := (q == 0 || q == 1) || (pvanPhase q' != pvanPhase q)
      let xy := pvanXY q; let xy' := pvanXY q'
      let okXY := if q' == 0 || q' == 1 then true else if !pvanPhase q' then
          xy'.1 == 2 * xy.1 + xy.2 + (b.val : ℤ) - 2 * (a.val : ℤ) && xy'.2 == xy.1 - (a.val : ℤ)
        else
          xy'.1 == xy.1 + xy.2 + (b.val : ℤ) - 2 * (a.val : ℤ) && xy'.2 == xy.1 - 2 * (a.val : ℤ)
      let nlo := pvanAff (pvanHi q) a; let nhi := pvanAff (pvanLo q) a
      let okIv := if q' == 0 || q' == 1 then true else if !pvanPhase q' then
          quadLeZ 3 (2 * (pvanLo q').1) (2 * (pvanLo q').2) nlo.1 nlo.2 &&
          quadLeZ 3 nhi.1 nhi.2 (2 * (pvanHi q').1) (2 * (pvanHi q').2)
        else quadLeZ 3 (pvanLo q').1 (pvanLo q').2 nlo.1 nlo.2 &&
          quadLeZ 3 nhi.1 nhi.2 (pvanHi q').1 (pvanHi q').2
      okB1 && okB2 && okZ && ok01 && okPh && okXY && okIv
private theorem pvanTransCheck_eq_true : pvanTransCheck = true := by decide
private theorem pvanAccCheck : ∀ q : Fin 20, pvanIsAccept q = true →
    (pvanBase1 q).all pvanOstBaseAcc = true ∧ (pvanBase2 q).all pvanOstBaseAcc = true := by decide
private theorem pvanST_replicate_zero (k : ℕ) :
    pvanS0 (List.replicate k 0) = 0 ∧ pvanT0 (List.replicate k 0) = 0 ∧
    pvanS1 (List.replicate k 0) = 0 ∧ pvanT1 (List.replicate k 0) = 0 := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih => rw [List.replicate_succ']; simp [pvanST0_append, pvanST1_append, ih]
private theorem pvan_rep0_vals (k : ℕ) :
    pvanX0 (List.replicate k (0, 0)) = 0 ∧ pvanY0 (List.replicate k (0, 0)) = 0 ∧
    pvanE0 (List.replicate k 0) = 0 ∧ pvanX1 (List.replicate k (0, 0)) = 0 ∧
    pvanY1 (List.replicate k (0, 0)) = 0 ∧ pvanE1 (List.replicate k 0) = 0 := by
  rcases pvanST_replicate_zero k with ⟨h1, h2, h3, h4⟩
  simp [pvanX0, pvanY0, pvanE0, pvanX1, pvanY1, pvanE1,
    show (List.replicate k ((0 : Fin 3), (0 : Fin 3))).map Prod.fst = List.replicate k 0 by simp,
    show (List.replicate k ((0 : Fin 3), (0 : Fin 3))).map Prod.snd = List.replicate k 0 by simp,
    h1, h2, h3, h4]
private theorem pvanBase_step {s : List (Fin 6)} {b : Fin 6} {a : Fin 3} {u : List (Fin 3)}
    (hb : pvanOstBaseEval u = some b)
    (h : (match pvanOstBaseStep b a with | none => false | some b' => s.contains b') = true) :
    ∃ b' ∈ s, pvanOstBaseEval (u ++ [a]) = some b' := by
  rw [pvanOstBaseEval_append, hb, Option.bind_some]
  cases hs : pvanOstBaseStep b a with
  | none => rw [hs] at h; simp at h
  | some b' => rw [hs] at h; exact ⟨b', List.contains_iff_mem.mp h, rfl⟩
private theorem pvan_invariant (w : List (Fin 3 × Fin 3)) (q : Fin 20)
    (heval : pvanDFA.eval w = some q) :
    (∃ b₁ ∈ pvanBase1 q, pvanOstBaseEval (w.map Prod.fst) = some b₁) ∧
    (∃ b₂ ∈ pvanBase2 q, pvanOstBaseEval (w.map Prod.snd) = some b₂) ∧
    ((w.map Prod.fst).all (· == 0) = true → pvanCanZero q = true) ∧
    (q = 0 → w = List.replicate w.length (0, 0)) ∧
    (q = 1 → w = List.replicate (w.length - 1) (0, 0) ++ [(0, 1)]) ∧
    (pvanPhase q = false → pvanX0 w = (pvanXY q).1 ∧ pvanY0 w = (pvanXY q).2 ∧
      quadVal3 2 (pvanLo q) ≤ pvanE0 (w.map Prod.fst) ∧
      pvanE0 (w.map Prod.fst) ≤ quadVal3 2 (pvanHi q)) ∧
    (pvanPhase q = true → pvanX1 w = (pvanXY q).1 ∧ pvanY1 w = (pvanXY q).2 ∧
      quadVal3 2 (pvanLo q) ≤ pvanE1 (w.map Prod.fst) ∧
      pvanE1 (w.map Prod.fst) ≤ quadVal3 2 (pvanHi q)) := by
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    obtain rfl : q = 0 := Option.some.inj heval.symm
    exact ⟨⟨0, by decide, rfl⟩, ⟨0, by decide, rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl,
      fun h ↦ absurd h (by decide), fun _ ↦ ⟨rfl, rfl,
        by simp [quadVal3, pvanLo, pvanE0, pvanS0, pvanT0],
        by simp [quadVal3, pvanHi, pvanE0, pvanS0, pvanT0]⟩, fun h ↦ by simp [pvanPhase] at h⟩
  | append_singleton u ab ih =>
    rcases ab with ⟨a, b⟩; rw [pvanDFA_eval_append_singleton] at heval
    cases hu : pvanDFA.eval u with
    | none => rw [hu] at heval; simp at heval
    | some q0 =>
      rw [hu, Option.bind_some] at heval
      rcases ih q0 hu with ⟨⟨b1, hb1_m, hb1_e⟩, ⟨b2, hb2_m, hb2_e⟩, hzero, hq0_0, hq0_1, hph0, hph1⟩
      have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
        pvanTransCheck_eq_true q0 (List.mem_finRange _)) a (List.mem_finRange _)) b
        (List.mem_finRange _)
      rw [heval] at hchk; simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨hokB1, hokB2⟩, hokZ⟩, hok01⟩, hokPh⟩, hokXY⟩, hokIv⟩
      have hβ1_neg : -(Real.sqrt 3 - 1) ≤ 0 := by
        have := Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ 3 by norm_num); linarith
      have hβ0_neg : -((Real.sqrt 3 - 1) / 2) ≤ 0 := by linarith
      have hxy := pvanXY_append u (a, b)
      have h_q0 : q = 0 → q0 = 0 ∧ a = 0 ∧ b = 0 := fun h ↦ by
        subst h; simp only [Bool.and_eq_true, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hok01
        exact ⟨hok01.1.1.1, hok01.1.1.2, hok01.1.2⟩
      have h_q1 : q = 1 → q0 = 0 ∧ a = 0 ∧ b = 1 := fun h ↦ by
        subst h; simp only [Bool.and_eq_true, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hok01
        exact ⟨hok01.2.1.1, hok01.2.1.2, hok01.2.2⟩
      refine ⟨by simpa using pvanBase_step hb1_e (List.all_eq_true.mp hokB1 b1 hb1_m),
        by simpa using pvanBase_step hb2_e (List.all_eq_true.mp hokB2 b2 hb2_m), fun hall ↦ by
          simp only [List.map_append, List.map_singleton, List.all_append, List.all_cons,
            List.all_nil, Bool.and_true, Bool.and_eq_true] at hall
          simpa [hzero hall.1, hall.2] using hokZ,
        fun hq ↦ by rcases h_q0 hq with ⟨rfl, rfl, rfl⟩; simp [List.replicate_succ', ← hq0_0 rfl],
        fun hq ↦ by rcases h_q1 hq with ⟨rfl, rfl, rfl⟩; simp [← hq0_0 rfl], fun hqph ↦ ?_,
        fun hqph ↦ ?_⟩
      · by_cases h01 : q = 0 ∨ q = 1
        · rcases pvan_rep0_vals u.length with ⟨_, _, _, hx1, hy1, he1⟩
          rcases h01 with rfl | rfl <;>
            [rcases h_q0 rfl with ⟨rfl, rfl, rfl⟩; rcases h_q1 rfl with ⟨rfl, rfl, rfl⟩] <;>
          · rw [hq0_0 rfl] at hxy ⊢
            exact ⟨by rw [hxy.1, hx1, hy1]; rfl, by rw [hxy.2.1, hx1]; rfl,
              by simp [pvanE0_append, he1, quadVal3, pvanLo],
              by simp [pvanE0_append, he1, quadVal3, pvanHi]⟩
        · simp only [beq_false_of_ne fun h ↦ h01 (Or.inl h),
            beq_false_of_ne fun h ↦ h01 (Or.inr h), Bool.false_or, Bool.false_eq_true, ↓reduceIte,
            hqph, Bool.not_false, Bool.and_eq_true, beq_iff_eq] at hokXY hokIv
          have hprev : pvanX1 u = (pvanXY q0).1 ∧ pvanY1 u = (pvanXY q0).2 ∧
              quadVal3 2 (pvanLo q0) ≤ pvanE1 (u.map Prod.fst) ∧
              pvanE1 (u.map Prod.fst) ≤ quadVal3 2 (pvanHi q0) := by
            by_cases hq00 : q0 = 0
            · subst hq00; rw [hq0_0 rfl]
              rcases pvan_rep0_vals u.length with ⟨_, _, _, hx1, hy1, he1⟩
              exact ⟨hx1, hy1, by simp [quadVal3, pvanLo, he1], by simp [quadVal3, pvanHi, he1]⟩
            · by_cases hq01 : q0 = 1
              · subst hq01; rw [hq0_1 rfl]
                rcases pvan_rep0_vals (u.length - 1) with ⟨hx0, hy0, he0, _, _, _⟩
                have h1 := pvanXY_append (List.replicate (u.length - 1) (0, 0)) (0, 1)
                exact ⟨by rw [h1.2.2.1, hx0, hy0]; rfl, by rw [h1.2.2.2, hx0]; rfl,
                  by simp [pvanE1_append, he0, quadVal3, pvanLo],
                  by simp [pvanE1_append, he0, quadVal3, pvanHi]⟩
              · refine hph1 ?_
                simp only [Bool.or_eq_true, beq_iff_eq, hq00, hq01, false_or, hqph,
                  bne_iff_ne] at hokPh
                cases hp : pvanPhase q0 <;> [exact absurd hp.symm hokPh; rfl]
          rcases hprev with ⟨hx1, hy1, hlo1, hhi1⟩
          have hsc : ∀ p : ℤ × ℤ, quadVal3 4 (2 * p.1, 2 * p.2) = quadVal3 2 p := fun p ↦ by
            simp only [quadVal3]; push_cast; ring
          have hlo_le := quadVal3_le (M := 4) (by decide) hokIv.1
          have hhi_le := quadVal3_le (M := 4) (by decide) hokIv.2
          rw [hsc, quadVal3_pvanAff0] at hlo_le hhi_le
          refine ⟨by rw [hxy.1, hx1, hy1, hokXY.1], by rw [hxy.2.1, hx1, hokXY.2], ?_, ?_⟩ <;>
          · rw [List.map_append, List.map_singleton, pvanE0_append]
            nlinarith [mul_le_mul_of_nonpos_left hhi1 hβ0_neg,
              mul_le_mul_of_nonpos_left hlo1 hβ0_neg]
      · have hne0 : (q == 0) = false := beq_false_of_ne fun h ↦ by subst h; simp [pvanPhase] at hqph
        have hne1 : (q == 1) = false := beq_false_of_ne fun h ↦ by subst h; simp [pvanPhase] at hqph
        simp only [hne0, hne1, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hqph,
          Bool.not_true, Bool.and_eq_true, beq_iff_eq] at hokXY hokIv
        have hph_q0 : pvanPhase q0 = false := by
          by_cases h01 : q0 = 0 ∨ q0 = 1; · rcases h01 with rfl | rfl <;> rfl
          · simp only [Bool.or_eq_true, beq_iff_eq, hqph, bne_iff_ne] at hokPh
            rcases hokPh with (rfl | rfl) | hne
            exacts [absurd (Or.inl rfl) h01, absurd (Or.inr rfl) h01,
              by cases hp : pvanPhase q0 <;> [rfl; exact absurd hp.symm hne]]
        rcases hph0 hph_q0 with ⟨hx0, hy0, hlo0, hhi0⟩
        have hlo_le := quadVal3_le (M := 2) (by decide) hokIv.1
        have hhi_le := quadVal3_le (M := 2) (by decide) hokIv.2
        rw [quadVal3_pvanAff1] at hlo_le hhi_le
        refine ⟨by rw [hxy.2.2.1, hx0, hy0, hokXY.1], by rw [hxy.2.2.2, hx0, hokXY.2], ?_, ?_⟩ <;>
        · rw [List.map_append, List.map_singleton, pvanE1_append]
          nlinarith [mul_le_mul_of_nonpos_left hhi0 hβ1_neg, mul_le_mul_of_nonpos_left hlo0 hβ1_neg]
private theorem all_zero_of_pvanS0_eq_zero (w : List (Fin 3)) (h : pvanS0 w = 0) :
    w.all (· == 0) = true := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    simp only [pvanS0, ostrowskiFinWordEval_eq, List.map_cons, ostrowskiWordEval_cons,
      List.length_map] at h
    have hq := GenContFract.one_le_cfDen (b := fun j ↦ pvanD0 (j + 1))
      (fun j ↦ by rw [pvanD0, pvanD0_succ]; split_ifs <;> omega) u.length
    have ha : a = 0 := Fin.ext (by change a.val = 0; nlinarith)
    simp [ha, ih (by simp only [pvanS0, ostrowskiFinWordEval_eq]; omega)]

/-- Universal soundness of `pvanDFA` (Figure 5) on valid `[0, \overline{2, 1}]` pairs. -/
theorem pvanDFA_accepts_sound {w : List (Fin 3 × Fin 3)} (hw : w ∈ pvanDFA.accepts) :
    IsValidOstrowskiFinWord sqrtThreeSubOneDivTwoPartialQuotients (w.map Prod.fst) ∧
      IsValidOstrowskiFinWord sqrtThreeSubOneDivTwoPartialQuotients (w.map Prod.snd) ∧
      ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients (w.map Prod.snd) =
        ⌊(ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients (w.map Prod.fst) : ℝ) *
          (Real.sqrt 3 + 1)⌋₊ := by
  rw [pvanDFA.mem_accepts_iff] at hw; rcases hw with ⟨q, hacc, heval⟩
  have haccB : pvanIsAccept q = true := (mem_pvanDFA_accept_iff q).mp hacc
  rcases pvan_invariant w q heval with
    ⟨⟨b1, hb1_m, hb1_e⟩, ⟨b2, hb2_m, hb2_e⟩, hzero, hq0, _, hph0, _⟩
  refine ⟨(pvanOstBaseEval_accepts_iff _).mp
      ⟨b1, hb1_e, List.all_eq_true.mp (pvanAccCheck q haccB).1 b1 hb1_m⟩,
    (pvanOstBaseEval_accepts_iff _).mp
      ⟨b2, hb2_e, List.all_eq_true.mp (pvanAccCheck q haccB).2 b2 hb2_m⟩, ?_⟩
  change pvanS0 (w.map Prod.snd) = ⌊(pvanS0 (w.map Prod.fst) : ℝ) * (Real.sqrt 3 + 1)⌋₊
  rcases (show q = 0 ∨ q = 4 ∨ q = 14 ∨ q = 19 by fin_cases q <;> simp [pvanIsAccept] at haccB ⊢)
    with rfl | hqnz
  · rw [hq0 rfl]; simp [pvanST_replicate_zero]
  · have hpos : pvanS0 (w.map Prod.fst) ≠ 0 := fun h0 ↦ by
      have := hzero (all_zero_of_pvanS0_eq_zero _ h0)
      rcases hqnz with rfl | rfl | rfl <;> simp [pvanCanZero] at this
    rcases hph0 (by rcases hqnz with rfl | rfl | rfl <;> rfl) with ⟨hx0, _, hlo, hhi⟩
    have hE_irr : Irrational (pvanE0 (w.map Prod.fst)) := by
      simpa [pvanE0, Rat.cast_natCast] using (irrational_sqrtThreeSubOneDivTwo.ratCast_mul
        (show (pvanS0 (w.map Prod.fst) : ℚ) ≠ 0 by exact_mod_cast hpos)).sub_natCast
        (pvanT0 (w.map Prod.fst))
    have hdiff : (pvanS0 (w.map Prod.fst) : ℝ) * (Real.sqrt 3 + 1) -
        (pvanS0 (w.map Prod.snd) : ℝ) = 2 * pvanE0 (w.map Prod.fst) - ((pvanXY q).1 : ℝ) := by
      have hxz : (pvanS0 (w.map Prod.snd) : ℝ) = 2 * (pvanS0 (w.map Prod.fst) : ℝ) +
          2 * (pvanT0 (w.map Prod.fst) : ℝ) + ((pvanXY q).1 : ℝ) := by
        exact_mod_cast show (pvanS0 (w.map Prod.snd) : ℤ) =
          2 * (pvanS0 (w.map Prod.fst) : ℤ) + 2 * (pvanT0 (w.map Prod.fst) : ℤ) + (pvanXY q).1 by
            simp only [pvanX0] at hx0; omega
      simp only [pvanE0]; linarith
    have hsqrt3_lo : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt3_hi : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hneh : pvanE0 (w.map Prod.fst) ≠ 1 / 2 := by simpa using hE_irr.ne_rat (1 / 2)
    have hne0 : pvanE0 (w.map Prod.fst) ≠ 0 := by simpa using hE_irr.ne_rat 0
    have hbounds : ((pvanXY q).1 : ℝ) ≤ 2 * pvanE0 (w.map Prod.fst) ∧
        2 * pvanE0 (w.map Prod.fst) < ((pvanXY q).1 : ℝ) + 1 := by
      rcases hqnz with rfl | rfl | rfl <;>
      · dsimp only [pvanXY, pvanLo, pvanHi, quadVal3, Fin.val_ofNat] at hlo hhi ⊢
        norm_num at hlo hhi ⊢
        exact ⟨by linarith, by first | linarith | (have := lt_of_le_of_ne hhi hneh; linarith) |
          (have := lt_of_le_of_ne hhi hne0; linarith)⟩
    symm; rw [Nat.floor_eq_iff (by positivity)]; exact ⟨by linarith, by linarith⟩

/-! #### Existence & Universal Completeness of `pvanDFA` via 12-State Projection -/

private def pvanProjBase (k : Fin 12) : Fin 6 := match k.val with
  | 0 | 3 | 6 => 0 | 1 => 1 | 2 => 2 | 4 => 3 | 5 | 10 | 11 => 4 | _ => 5
private def pvanProjSet (k : Fin 12) : List (Fin 20) := match k.val with
  | 0 => [0, 1, 2, 3, 5] | 1 => [2, 4, 6, 7, 8] | 2 => [9, 10, 13]
  | 3 => [2, 3, 5, 8, 11, 12, 14, 15] | 4 => [6, 7] | 5 => [5, 16, 17, 18]
  | 6 => [2, 3, 4, 5, 6, 7, 8, 12] | 7 => [2, 8, 14, 15] | 8 => [2, 4, 8]
  | 9 => [2, 9, 10, 19] | 10 => [3, 5, 6, 7, 12] | _ => [3, 5, 11, 12]
private def pvanProjStep (k : Fin 12) (a : Fin 3) : Option (Fin 12) := match k.val, a.val with
  | 0, 0 => some 0 | 0, 1 => some 1 | 0, 2 => some 2 | 1, 0 => some 3 | 1, 1 => some 4
  | 2, 0 => some 5 | 3, 0 => some 6 | 3, 1 => some 1 | 3, 2 => some 2 | 4, 0 => some 7
  | 5, 0 => some 8 | 5, 1 => some 9 | 5, 2 => some 2 | 6, 0 => some 3 | 6, 1 => some 1
  | 6, 2 => some 2 | 7, 0 => some 10 | 7, 1 => some 4 | 8, 0 => some 11 | 8, 1 => some 4
  | 9, 0 => some 5 | 9, 1 => some 4 | 10, 0 => some 7 | 10, 1 => some 8 | 10, 2 => some 2
  | 11, 0 => some 8 | 11, 1 => some 8 | 11, 2 => some 2 | _, _ => none
private def pvanProjCheck : Bool :=
  ((List.finRange 12).all fun k ↦ (List.finRange 3).all fun a ↦
    match pvanOstBaseStep (pvanProjBase k) a with
    | none => true
    | some b' => match pvanProjStep k a with
      | none => false
      | some k' => (pvanProjBase k' == b') && (pvanProjSet k').all fun q' ↦
        (pvanProjSet k).any fun q ↦ (List.finRange 3).any fun d ↦ pvanStep q (a, d) == some q') &&
  ((List.finRange 12).all fun k ↦
    !pvanOstBaseAcc (pvanProjBase k) || (pvanProjSet k).any pvanIsAccept)
private theorem pvanProjCheck_eq_true : pvanProjCheck = true := by decide
private theorem exists_pvan_of_base (w₁ : List (Fin 3)) (b : Fin 6)
    (hb : pvanOstBaseEval w₁ = some b) :
    ∃ k : Fin 12, pvanProjBase k = b ∧ ∀ q ∈ pvanProjSet k, ∃ w₂ : List (Fin 3),
      w₂.length = w₁.length + 2 ∧ pvanDFA.eval (List.zip (0 :: 0 :: w₁) w₂) = some q := by
  induction w₁ using List.reverseRecOn generalizing b with
  | nil =>
    obtain rfl : b = 0 := Option.some.inj hb.symm
    have h0 : ∀ q ∈ pvanProjSet 0, ∃ w₂ ∈ ([[0, 0], [0, 1], [0, 2], [1, 0], [1, 1]] :
        List (List (Fin 3))), w₂.length = 2 ∧ pvanEvalFrom (some 0) (List.zip [0, 0] w₂) = some q :=
      by decide
    exact ⟨0, rfl, fun q hq ↦ let ⟨w₂, _, hl, he⟩ := h0 q hq; ⟨w₂, hl, by rwa [pvanDFA_eval_eq]⟩⟩
  | append_singleton u a ih =>
    rw [pvanOstBaseEval_append] at hb
    cases hu : pvanOstBaseEval u with
    | none => rw [hu] at hb; simp at hb
    | some b0 =>
      rw [hu, Option.bind_some] at hb; rcases ih b0 hu with ⟨k0, hk0_b, hk0_r⟩; rw [← hk0_b] at hb
      have hchk := List.all_eq_true.mp (List.all_eq_true.mp
        ((Bool.and_eq_true _ _).mp pvanProjCheck_eq_true).1 k0 (List.mem_finRange _)) a
        (List.mem_finRange _)
      rw [hb] at hchk
      cases hk' : pvanProjStep k0 a with
      | none => rw [hk'] at hchk; simp at hchk
      | some k' =>
        rw [hk'] at hchk; simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        refine ⟨k', hchk.1, fun q' hq' ↦ ?_⟩
        rcases List.any_eq_true.mp (List.all_eq_true.mp hchk.2 q' hq') with ⟨q0, hq0_m, h2⟩
        rcases List.any_eq_true.mp h2 with ⟨d, _, hstep⟩
        rcases hk0_r q0 hq0_m with ⟨w₂, hw₂_len, hw₂_ev⟩
        refine ⟨w₂ ++ [d], by simp [hw₂_len], ?_⟩
        have hzip : List.zip (0 :: 0 :: (u ++ [a])) (w₂ ++ [d]) =
            List.zip (0 :: 0 :: u) w₂ ++ [(a, d)] := by
          simpa [List.cons_append] using List.zip_append
            (show (0 :: 0 :: u).length = w₂.length by simp [hw₂_len]) (r₁ := [a]) (r₂ := [d])
        rw [hzip, pvanDFA_eval_append_singleton, hw₂_ev]; exact beq_iff_eq.mp hstep
private theorem pvanD0_pos : ∀ i ≥ 1, 1 ≤ sqrtThreeSubOneDivTwoPartialQuotients i := by
  rintro (_ | n) hi; · omega
  · rw [pvanD0_succ]; split_ifs <;> omega
private theorem lt_cfDen_pvanD0 (n : ℕ) :
    n < GenContFract.cfDen (fun j ↦ sqrtThreeSubOneDivTwoPartialQuotients (j + 1)) (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k; · decide
    · decide
    · have := ih (k + 1) (by omega)
      rw [show k + 2 + 1 = (k + 1) + 2 by omega, GenContFract.cfDen_add_two]
      have := Nat.le_mul_of_pos_left
        (GenContFract.cfDen (fun j ↦ sqrtThreeSubOneDivTwoPartialQuotients (j + 1)) (k + 1 + 1))
        (pvanD0_pos (k + 1 + 1 + 1) (by omega))
      have := GenContFract.one_le_cfDen (b := fun j ↦ sqrtThreeSubOneDivTwoPartialQuotients (j + 1))
        (fun j ↦ pvanD0_pos (j + 1) (by omega)) (k + 1); omega

/-- Existence of an accepted synchronized word in `pvanDFA` for every natural number `n`. -/
theorem exists_pvanDFA_accepts (n : ℕ) :
    ∃ w : List (Fin 3 × Fin 3), w ∈ pvanDFA.accepts ∧
      ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients (w.map Prod.fst) = n ∧
      ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients (w.map Prod.snd) =
        ⌊(n : ℝ) * (Real.sqrt 3 + 1)⌋₊ := by
  rcases existsUnique_ostrowskiWord pvanD0_pos (n + 1) (lt_cfDen_pvanD0 n) with
    ⟨u, ⟨_, hu_val, hu_ev⟩, _⟩
  let w₁ : List (Fin 3) := u.map (Fin.ofNat 3)
  have hmap : w₁.map Fin.val = u :=
    map_ofNat_val_eq hu_val fun i ↦ by rw [pvanD0_succ]; split_ifs <;> omega
  rcases (pvanOstBaseEval_accepts_iff w₁).mpr
      ((isValidOstrowskiFinWord_iff _ _).mpr (hmap ▸ hu_val)) with ⟨b, hb_ev, hb_acc⟩
  rcases exists_pvan_of_base w₁ b hb_ev with ⟨k, hk_b, hk_r⟩; rw [← hk_b] at hb_acc
  have hacc_chk := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp pvanProjCheck_eq_true).2 k
    (List.mem_finRange _)
  rw [hb_acc, Bool.not_true, Bool.false_or] at hacc_chk
  rcases List.any_eq_true.mp hacc_chk with ⟨q, hq_m, hq_acc⟩
  rcases hk_r q hq_m with ⟨w₂, hw₂_len, hw₂_ev⟩
  let w := List.zip (0 :: 0 :: w₁) w₂
  have hw_acc : w ∈ pvanDFA.accepts :=
    (pvanDFA.mem_accepts_iff w).mpr ⟨q, (mem_pvanDFA_accept_iff q).mpr hq_acc, hw₂_ev⟩
  have hev1 : ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients (w.map Prod.fst) = n := by
    rw [List.map_fst_zip (by simp [hw₂_len]), ostrowskiFinWordEval_eq]
    simp only [List.map_cons, Fin.val_zero, ostrowskiWordEval_zero_cons, hmap, hu_ev]
  exact ⟨w, hw_acc, hev1, by rw [(pvanDFA_accepts_sound hw_acc).2.2, hev1]⟩
private theorem pvan_pad_coord_eq {w v : List (Fin 3)} {k₁ k₂ : ℕ}
    (hw : IsValidOstrowskiFinWord sqrtThreeSubOneDivTwoPartialQuotients w)
    (hv : IsValidOstrowskiFinWord sqrtThreeSubOneDivTwoPartialQuotients v)
    (hlen : k₁ + w.length = k₂ + v.length)
    (hev : ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients w =
      ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients v) :
    List.replicate k₁ 0 ++ w.map Fin.val = List.replicate k₂ 0 ++ v.map Fin.val := by
  have hrep : ∀ k (u : List ℕ), IsValidOstrowskiWord sqrtThreeSubOneDivTwoPartialQuotients u →
      IsValidOstrowskiWord sqrtThreeSubOneDivTwoPartialQuotients (List.replicate k 0 ++ u) := by
    intro k u hu; induction k with
    | zero => simpa
    | succ k ih => rw [List.replicate_succ, List.cons_append]
                   exact (isValidOstrowskiWord_zero_cons pvanD0_pos _).mpr ih
  rw [eq_ostrowskiWordAux_of_isValidOstrowskiWord pvanD0_pos
      (hrep k₁ _ ((isValidOstrowskiFinWord_iff _ _).mp hw)),
    eq_ostrowskiWordAux_of_isValidOstrowskiWord pvanD0_pos
      (hrep k₂ _ ((isValidOstrowskiFinWord_iff _ _).mp hv))]
  congr 1; · simp [hlen]
  · rw [ostrowskiWordEval_replicate_zero_append, ostrowskiWordEval_replicate_zero_append]; exact hev

/-- Universal completeness of `pvanDFA` (Figure 5) on valid `[0, \overline{2, 1}]` pairs. -/
theorem pvanDFA_accepts_complete {w : List (Fin 3 × Fin 3)}
    (hw₁ : IsValidOstrowskiFinWord sqrtThreeSubOneDivTwoPartialQuotients (w.map Prod.fst))
    (hw₂ : IsValidOstrowskiFinWord sqrtThreeSubOneDivTwoPartialQuotients (w.map Prod.snd))
    (heq : ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients (w.map Prod.snd) =
      ⌊(ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients (w.map Prod.fst) : ℝ) *
        (Real.sqrt 3 + 1)⌋₊) :
    w ∈ pvanDFA.accepts := by
  set n := ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients (w.map Prod.fst)
  rcases exists_pvanDFA_accepts n with ⟨v, hv_acc, hv₁_ev, hv₂_ev⟩
  rcases pvanDFA_accepts_sound hv_acc with ⟨hv₁_val, hv₂_val, _⟩
  set M := max w.length v.length
  let w' := List.replicate (M - w.length) (0, 0) ++ w
  let v' := List.replicate (M - v.length) (0, 0) ++ v
  have hfst : w'.map (fun p ↦ p.1.val) = v'.map (fun p ↦ p.1.val) := by
    simpa [w', v', List.map_map, Function.comp_def] using
      pvan_pad_coord_eq hw₁ hv₁_val (by simp; omega) hv₁_ev.symm
  have hsnd : w'.map (fun p ↦ p.2.val) = v'.map (fun p ↦ p.2.val) := by
    simpa [w', v', List.map_map, Function.comp_def] using
      pvan_pad_coord_eq hw₂ hv₂_val (by simp; omega) (heq.trans hv₂_ev.symm)
  have hwv : w' = v' := List.ext_getElem (by simp [w', v']; omega) fun i hi₁ hi₂ ↦ by
    have h1 := congrArg (fun l ↦ l[i]?) hfst; have h2 := congrArg (fun l ↦ l[i]?) hsnd
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
      Option.map_some, Option.some.injEq] at h1 h2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  rw [← pvanDFA_accepts_replicate_zero_append (M - w.length)]; change w' ∈ pvanDFA.accepts
  rw [hwv]; exact (pvanDFA_accepts_replicate_zero_append (M - v.length) v).mpr hv_acc

/-- Exact language characterization of `pvanDFA` (Figure 5) on `[0, \overline{2, 1}]`. -/
theorem pvanDFA_accepts_iff (w : List (Fin 3 × Fin 3)) :
    w ∈ pvanDFA.accepts ↔
      IsValidOstrowskiFinWord sqrtThreeSubOneDivTwoPartialQuotients (w.map Prod.fst) ∧
        IsValidOstrowskiFinWord sqrtThreeSubOneDivTwoPartialQuotients (w.map Prod.snd) ∧
        ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients (w.map Prod.snd) =
          ⌊(ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients (w.map Prod.fst) : ℝ) *
            (Real.sqrt 3 + 1)⌋₊ :=
  ⟨pvanDFA_accepts_sound, fun ⟨h1, h2, h3⟩ ↦ pvanDFA_accepts_complete h1 h2 h3⟩

/-! #### Myhill–Nerode State Minimality of `pvanDFA` (20 States) -/

private def pvanReachWord (q : Fin 20) : List (Fin 3 × Fin 3) := match q.val with
  | 0 => [] | 1 => [(0, 1)] | 2 => [(0, 2)] | 3 => [(0, 1), (0, 0)]
  | 4 => [(0, 1), (1, 0)] | 5 => [(0, 1), (0, 1)] | 6 => [(0, 1), (1, 1)]
  | 7 => [(0, 2), (1, 0)] | 8 => [(0, 1), (0, 0), (1, 0)] | 9 => [(0, 1), (0, 0), (2, 1)]
  | 10 => [(0, 1), (0, 0), (2, 2)] | 11 => [(0, 1), (1, 0), (0, 0)]
  | 12 => [(0, 1), (1, 0), (0, 1)] | 13 => [(0, 1), (0, 1), (2, 0)]
  | 14 => [(0, 1), (1, 1), (0, 0)] | 15 => [(0, 2), (1, 0), (0, 0)]
  | 16 => [(0, 1), (0, 0), (2, 1), (0, 1)] | 17 => [(0, 1), (0, 0), (2, 2), (0, 0)]
  | 18 => [(0, 1), (0, 1), (2, 0), (0, 0)] | _ => [(0, 1), (0, 1), (2, 0), (0, 0), (1, 0)]
private def pvanLiveWord (q : Fin 20) : List (Fin 3 × Fin 3) := match q.val with
  | 0 | 4 | 14 | 19 => [] | 1 | 12 | 18 => [(1, 0)] | 2 => [(1, 0), (0, 0), (0, 1), (1, 0)]
  | 3 => [(1, 0), (1, 1), (0, 0)] | 5 => [(2, 0), (0, 0), (1, 0)] | 6 | 11 | 16 => [(0, 0)]
  | 7 => [(0, 0), (0, 1), (1, 0)] | 8 => [(1, 1), (0, 0)] | 9 => [(0, 1), (0, 0)]
  | 10 => [(0, 0), (0, 0), (1, 1), (0, 0)] | 13 => [(0, 0), (1, 0)] | 15 => [(0, 1), (1, 0)]
  | _ => [(0, 0), (1, 1), (0, 0)]
private def pvanDistSuffixes : List (List (Fin 3 × Fin 3)) :=
  [[], [(0, 0)], [(0, 0), (1, 0), (1, 1), (0, 0)], [(1, 0)], [(0, 0), (0, 1), (1, 0)],
   [(0, 1), (0, 0)], [(1, 0), (1, 1), (0, 0)], [(0, 1), (1, 0)], [(0, 0), (1, 1), (0, 0)],
   [(2, 0), (0, 0), (1, 0)], [(0, 0), (1, 0)], [(0, 1), (1, 1), (0, 0)],
   [(0, 0), (0, 0), (1, 1), (0, 0)]]
private def pvanEvalFromAcc (q : Fin 20) (u : List (Fin 3 × Fin 3)) : Bool :=
  match pvanEvalFrom (some q) u with | none => false | some q' => pvanIsAccept q'
private theorem pvanMinCheck :
    (∀ q : Fin 20, pvanEvalFrom (some 0) (pvanReachWord q) = some q) ∧
    (∀ q : Fin 20, pvanEvalFromAcc q (pvanLiveWord q) = true) ∧
    (∀ q₁ q₂ : Fin 20, q₁ ≠ q₂ →
      ∃ u ∈ pvanDistSuffixes, pvanEvalFromAcc q₁ u ≠ pvanEvalFromAcc q₂ u) := by decide
private theorem pvanEvalFromAcc_eq_true_iff (q : Fin 20) (u : List (Fin 3 × Fin 3)) :
    pvanEvalFromAcc q u = true ↔ pvanDFA.toDFA.evalFrom (some q) u ∈ pvanDFA.toDFA.accept := by
  rw [← pvanDFA.evalFrom_eq_toDFA, pvanDFA_evalFrom_eq]; unfold pvanEvalFromAcc
  cases pvanEvalFrom (some q) u with
  | none => simp
  | some q' => simp only [pvanDFA.toDFA_accept, Set.mem_image, Option.some.injEq, exists_eq_right]
               exact (mem_pvanDFA_accept_iff q').symm

/-- Myhill–Nerode minimality of `pvanDFA`: all 20 states are reachable, live, distinguishable. -/
theorem pvanDFA_minimal :
    (∀ q : Fin 20, ∃ w : List (Fin 3 × Fin 3), pvanDFA.toDFA.eval w = some q) ∧
    (∀ q : Fin 20, ∃ u : List (Fin 3 × Fin 3),
      pvanDFA.toDFA.evalFrom (some q) u ∈ pvanDFA.toDFA.accept) ∧
    (∀ q₁ q₂ : Fin 20, q₁ ≠ q₂ →
      ∃ u : List (Fin 3 × Fin 3),
        (pvanDFA.toDFA.evalFrom (some q₁) u ∈ pvanDFA.toDFA.accept) ≠
          (pvanDFA.toDFA.evalFrom (some q₂) u ∈ pvanDFA.toDFA.accept)) :=
  ⟨fun q ↦ ⟨pvanReachWord q,
      by rw [← pvanDFA.eval_eq_toDFA, pvanDFA_eval_eq]; exact pvanMinCheck.1 q⟩,
    fun q ↦ ⟨pvanLiveWord q, (pvanEvalFromAcc_eq_true_iff q _).mp (pvanMinCheck.2.1 q)⟩,
    fun q₁ q₂ hne ↦ let ⟨u, _, hdist⟩ := pvanMinCheck.2.2 q₁ q₂ hne
      ⟨u, fun hEq ↦ hdist <| by
        rw [← pvanEvalFromAcc_eq_true_iff, ← pvanEvalFromAcc_eq_true_iff] at hEq
        exact Bool.eq_iff_iff.mpr (iff_of_eq hEq)⟩⟩

/-- The live Myhill–Nerode state count of `pvanDFA.accepts` is exactly `20`. -/
theorem liveStateCount_pvanDFA_accepts : liveStateCount pvanDFA.accepts = 20 := by
  have hacc : pvanDFA.toDFA.accepts = pvanDFA.accepts := pvanDFA.accepts_eq_toDFA_accepts.symm
  have : Finite (LiveNerodeQuotient pvanDFA.accepts) := finite_liveNerodeQuotient_of_isRegular
    (Language.isRegular_iff.mpr ⟨Option (Fin 20), inferInstance, pvanDFA.toDFA, hacc⟩)
  refine Nat.le_antisymm (by simpa using liveStateCount_le_of_partialDFA_accepts_eq hacc)
    (le_liveStateCount_of_distinguishable pvanDFA.accepts pvanReachWord
      (fun q₁ q₂ hne hcong ↦ by
        rcases pvanDFA_minimal.2.2 q₁ q₂ hne with ⟨u, hdist⟩
        have hiff := pvanDFA.accepts.nerodeCongruence_iff_forall.mp hcong u
        rw [← hacc, DFA.mem_accepts, DFA.mem_accepts, DFA.eval_append, DFA.eval_append,
          ← pvanDFA.eval_eq_toDFA, ← pvanDFA.eval_eq_toDFA, pvanDFA_eval_eq, pvanDFA_eval_eq,
          pvanMinCheck.1 q₁, pvanMinCheck.1 q₂] at hiff
        exact hdist (propext hiff))
      fun q ↦ ⟨pvanLiveWord q, by
        rw [← hacc, DFA.mem_accepts, DFA.eval_append, ← pvanDFA.eval_eq_toDFA, pvanDFA_eval_eq,
          pvanMinCheck.1 q]
        exact (pvanEvalFromAcc_eq_true_iff q _).mp (pvanMinCheck.2.1 q)⟩)

/-- Every finite partial DFA recognizing `pvanDFA.accepts` has at least `20` states. -/
theorem pvanDFA_card_le_of_accepts_eq {τ : Type*} [Finite τ]
    (N : PartialDFA (Fin 3 × Fin 3) τ)
    (hN : N.accepts = pvanDFA.accepts) : 20 ≤ Nat.card τ := by
  have h := liveStateCount_le_of_partialDFA_accepts_eq
    (N.accepts_eq_toDFA_accepts.symm.trans hN)
  rwa [liveStateCount_pvanDFA_accepts] at h

/-! ### Part 2: Bronze Ratio `(√13 + 3)/2` — Canonical Words, Binet Recurrence, and Figures 6–7 -/

private theorem bronzePQ_succ (n : ℕ) : bronzePartialQuotients (n + 1) = 3 := rfl
private theorem bronzePartialQuotients_pos : ∀ i ≥ 1, 1 ≤ bronzePartialQuotients i := by
  rintro (_ | n) hi; · omega
  · rw [bronzePQ_succ]; omega
private theorem cfDen_cfNum_bronze_succ (k : ℕ) :
    GenContFract.cfDen (fun j ↦ bronzePartialQuotients (j + 1)) (k + 1) =
      3 * GenContFract.cfDen (fun j ↦ bronzePartialQuotients (j + 1)) k +
        GenContFract.cfNum (fun j ↦ bronzePartialQuotients (j + 1)) k ∧
    GenContFract.cfNum (fun j ↦ bronzePartialQuotients (j + 1)) (k + 1) =
      GenContFract.cfDen (fun j ↦ bronzePartialQuotients (j + 1)) k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | n; · decide
    · decide
    · rcases ih n (by omega) with ⟨hd0, hn0⟩; rcases ih (n + 1) (by omega) with ⟨hd1, hn1⟩
      have heq : n + 2 + 1 = (n + 1) + 2 := by omega
      exact ⟨by conv_lhs => rw [heq, GenContFract.cfDen_add_two, hd1, hd0, bronzePQ_succ]
                conv_rhs => rw [GenContFract.cfDen_add_two, GenContFract.cfNum_add_two,
                  bronzePQ_succ]
                rw [hd0]; ring,
        by conv_lhs => rw [heq, GenContFract.cfNum_add_two, hn1, hn0, bronzePQ_succ]
           conv_rhs => rw [GenContFract.cfDen_add_two, bronzePQ_succ]⟩
private theorem lt_bronze_cfDen (n : ℕ) :
    n < GenContFract.cfDen (fun j ↦ bronzePartialQuotients (j + 1)) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k; · decide
    · decide
    · have := ih (k + 1) (by omega); rw [GenContFract.cfDen_add_two, bronzePQ_succ]; omega

/-- Tail-recursive helper computing minimal canonical bronze Ostrowski representation length. -/
@[expose] def bronzeLenAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, k, _, _ => k
  | fuel + 1, k, qPrev, qCurr =>
    if n < qCurr then k else bronzeLenAux n fuel (k + 1) qCurr (3 * qCurr + qPrev)

/-- Minimal canonical length of the bronze Ostrowski `[0, \overline{3}]` representation of `n`. -/
@[expose] def bronzeLen (n : ℕ) : ℕ := bronzeLenAux n (n + 1) 0 0 1

/-- Canonical MSB-first Ostrowski `[0, \overline{3}]` representation of `n : ℕ` over `Fin 4`. -/
@[expose] def bronzeWord (n : ℕ) : List (Fin 4) :=
  (ostrowskiWordAux bronzePartialQuotients (bronzeLen n) n).map (Fin.ofNat 4)

/-- Explicit formula for `bronzeWord`. -/
theorem bronzeWord_def (n : ℕ) :
    bronzeWord n = (ostrowskiWordAux bronzePartialQuotients (bronzeLen n) n).map (Fin.ofNat 4) :=
  rfl
private theorem bronzeLenAux_spec (n fuel k : ℕ)
    (hb : n < GenContFract.cfDen (fun j ↦ bronzePartialQuotients (j + 1)) (k + fuel)) :
    n < GenContFract.cfDen (fun j ↦ bronzePartialQuotients (j + 1)) (bronzeLenAux n (fuel + 1) k
      (GenContFract.cfNum (fun j ↦ bronzePartialQuotients (j + 1)) k)
      (GenContFract.cfDen (fun j ↦ bronzePartialQuotients (j + 1)) k)) := by
  induction fuel generalizing k with
  | zero => rw [Nat.add_zero] at hb; simp [bronzeLenAux, hb]
  | succ f ih =>
    rw [bronzeLenAux]
    by_cases hlt : n < GenContFract.cfDen (fun j ↦ bronzePartialQuotients (j + 1)) k
    · rwa [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, ← (cfDen_cfNum_bronze_succ k).1,
        ← (cfDen_cfNum_bronze_succ k).2]
      exact ih (k + 1) (by rwa [show k + 1 + f = k + (f + 1) by omega])
private theorem bronzeWord_aux_spec (n : ℕ) :
    (bronzeWord n).map Fin.val = ostrowskiWordAux bronzePartialQuotients (bronzeLen n) n ∧
    IsValidOstrowskiWord bronzePartialQuotients
      (ostrowskiWordAux bronzePartialQuotients (bronzeLen n) n) ∧
    ostrowskiWordEval bronzePartialQuotients
      (ostrowskiWordAux bronzePartialQuotients (bronzeLen n) n) = n := by
  have hlt : n < GenContFract.cfDen (fun j ↦ bronzePartialQuotients (j + 1)) (bronzeLen n) := by
    simpa [bronzeLen, GenContFract.cfDen_zero, GenContFract.cfNum_zero] using
      bronzeLenAux_spec n n 0 (by simpa using lt_bronze_cfDen n)
  rcases existsUnique_ostrowskiWord bronzePartialQuotients_pos (bronzeLen n) hlt with
    ⟨u, ⟨hlen, hval, hev⟩, _⟩
  have hu : ostrowskiWordAux bronzePartialQuotients (bronzeLen n) n = u := by
    have h' := eq_ostrowskiWordAux_of_isValidOstrowskiWord bronzePartialQuotients_pos hval
    rw [hlen, hev] at h'; exact h'.symm
  exact ⟨by rw [bronzeWord_def, hu]; exact map_ofNat_val_eq hval fun _ ↦ by rw [bronzePQ_succ],
    hu ▸ hval, hu ▸ hev⟩

/-- `bronzeWord n` is a valid Ostrowski `[0, \overline{3}]` word for every `n : ℕ`. -/
theorem isValidOstrowskiFinWord_bronzeWord (n : ℕ) :
    IsValidOstrowskiFinWord bronzePartialQuotients (bronzeWord n) := by
  rw [isValidOstrowskiFinWord_iff, (bronzeWord_aux_spec n).1]; exact (bronzeWord_aux_spec n).2.1

/-- `bronzeWord n` evaluates to `n` under Ostrowski `[0, \overline{3}]` evaluation. -/
theorem ostrowskiFinWordEval_bronzeWord (n : ℕ) :
    ostrowskiFinWordEval bronzePartialQuotients (bronzeWord n) = n := by
  rw [ostrowskiFinWordEval_eq, (bronzeWord_aux_spec n).1]; exact (bronzeWord_aux_spec n).2.2

/-- Walnut Beatty-shift identity `btbn` (Section 4.4.1): for `1 ≤ n`, appending `0` to
`bronzeWord (n - 1)` evaluates to `⌊n (√13 - 3)/2⌋₊ + 3 (n - 1)`. -/
theorem bronze_btbn_identity {n : ℕ} (hn : 1 ≤ n) :
    ostrowskiFinWordEval bronzePartialQuotients (bronzeWord (n - 1) ++ [0]) =
      ⌊(n : ℝ) * ((Real.sqrt 13 - 3) / 2)⌋₊ + 3 * (n - 1) := by
  have hper : ∀ k ≥ 1, bronzePartialQuotients (k + 1) = bronzePartialQuotients k := by
    rintro (_ | j) hk; · omega
    · rfl
  have h := ostrowskiWordEval_beatty_shift (m := 1) (by omega) (by decide) hper
    isOstrowskiConvergentFor_bronzeFrac
    ((isValidOstrowskiFinWord_iff _ _).mp (isValidOstrowskiFinWord_bronzeWord (n - 1))) hn
    (ostrowskiFinWordEval_bronzeWord (n - 1))
  rw [ostrowskiFinWordEval_eq, List.map_append, List.map_singleton, Fin.val_zero]
  simpa only [List.replicate_one,
    show GenContFract.cfDen (fun j ↦ bronzePartialQuotients (j + 1)) 1 = 3 by decide,
    show GenContFract.cfDen (fun j ↦ bronzePartialQuotients (j + 1)) 0 = 1 by decide,
    one_mul, add_comm] using h

/-- Walnut linear-Beatty identity `btan` (Section 4.4.1):
`⌊n (√13 + 3)/2⌋₊ = ⌊n (√13 - 3)/2⌋₊ + 3 n`. -/
theorem bronze_btan_identity (n : ℕ) :
    ⌊(n : ℝ) * ((Real.sqrt 13 + 3) / 2)⌋₊ =
      ⌊(n : ℝ) * ((Real.sqrt 13 - 3) / 2)⌋₊ + 3 * n := by
  have hβ0 : 0 ≤ (Real.sqrt 13 - 3) / 2 := by
    have : (3 : ℝ) < Real.sqrt 13 := Real.lt_sqrt_of_sq_lt (by norm_num); linarith
  have h := natFloor_mul_ratLinear_eq_div hβ0 3 1 (c := 1) (by omega) n
  have hrat : (((3 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * ((Real.sqrt 13 - 3) / 2)) / ((1 : ℕ) : ℝ) =
      (Real.sqrt 13 + 3) / 2 := by push_cast; ring
  rw [hrat] at h
  simpa using h
private theorem isValidBronze_to_last_and_chain {w : List (Fin 4)}
    (hw : IsValidOstrowskiFinWord bronzePartialQuotients w) :
    w.getLast? ≠ some 3 ∧ w.IsChain (fun a b ↦ a = 3 → b = 0) := by
  rw [isValidOstrowskiFinWord_iff, isValidOstrowskiWord_iff, isValidOstrowski_iff] at hw
  simp only [List.length_map] at hw; rcases hw with ⟨h0, _, h3⟩
  refine ⟨fun hlast ↦ ?_, List.isChain_iff_getElem.mpr fun i hi h3eq ↦ ?_⟩
  · have hne : w ≠ [] := fun h ↦ by simp [h] at hlast
    have hlt := h0 (List.length_pos_iff.mpr hne)
    rw [(getLast?_eq_some_iff_digit0 hne 3).mp hlast, bronzePQ_succ] at hlt; change 3 < 3 at hlt
    omega
  · set r := w.length - 1 - i
    have hd_i : ostrowskiWordDigit (w.map Fin.val) r = (w[i]).val := by
      rw [show r = (w.map Fin.val).length - 1 - i by simp [r],
        ostWordDigit_getElem (by simp; omega)]; simp
    have hd_p : ostrowskiWordDigit (w.map Fin.val) (r - 1) = (w[i + 1]).val := by
      rw [show r - 1 = (w.map Fin.val).length - 1 - (i + 1) by simp [r]; omega,
        ostWordDigit_getElem (by simp; omega)]; simp
    have hz := h3 r (by omega) (by omega) (by rw [hd_i, h3eq, bronzePQ_succ]; rfl)
    rw [hd_p] at hz; exact Fin.ext hz

/-! #### Exact 1-Step Binet Residual Recurrence and `ℚ(√13)` Interval Verifier -/

/-- Signed Binet residual `[w]_β · β - p(w)` for `β = (√13 - 3)/2` on `w : List (Fin 4)`. -/
noncomputable def bronzeBinetError (w : List (Fin 4)) : ℝ :=
  (ostrowskiFinWordEval bronzePartialQuotients w : ℝ) * ((Real.sqrt 13 - 3) / 2) -
    (ostrowskiNumEval bronzePartialQuotients (ostrowskiWordDigit (w.map Fin.val)) w.length : ℝ)

/-- Explicit formula for `bronzeBinetError`. -/
theorem bronzeBinetError_def (w : List (Fin 4)) :
    bronzeBinetError w =
      (ostrowskiFinWordEval bronzePartialQuotients w : ℝ) * ((Real.sqrt 13 - 3) / 2) -
        (ostrowskiNumEval bronzePartialQuotients
          (ostrowskiWordDigit (w.map Fin.val)) w.length : ℝ) := by rfl

/-- `bronzeBinetError [] = 0`. -/
@[simp, grind =] theorem bronzeBinetError_nil : bronzeBinetError [] = 0 := by
  simp [bronzeBinetError]

/-- Exact 1-step recurrence for `bronzeBinetError` with `β = (√13 - 3)/2`. -/
theorem bronzeBinetError_append_singleton (w : List (Fin 4)) (a : Fin 4) :
    bronzeBinetError (w ++ [a]) =
      -((Real.sqrt 13 - 3) / 2) * bronzeBinetError w +
        (a.val : ℝ) * ((Real.sqrt 13 - 3) / 2) := by
  have hrec := ostEval_append_gen 3 (fun k ↦ (cfDen_cfNum_bronze_succ k).1)
    (fun k ↦ (cfDen_cfNum_bronze_succ k).2) w a
  simp only [bronzeBinetError, hrec.1, hrec.2]; push_cast
  ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
private noncomputable def quadVal13 (M : ℕ) (p : ℤ × ℤ) : ℝ :=
  ((p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 13) / (M : ℝ)
private def bronzeAff13 (M : ℕ) (p : ℤ × ℤ) (a : Fin 4) : ℤ × ℤ :=
  (3 * p.1 - 13 * p.2 - 3 * (M : ℤ) * (a.val : ℤ), 3 * p.2 - p.1 + (M : ℤ) * (a.val : ℤ))
private theorem quadVal13_bronzeAff13 {M : ℕ} (hM : 0 < M) (p : ℤ × ℤ) (a : Fin 4) :
    quadVal13 (2 * M) (bronzeAff13 M p a) =
      -((Real.sqrt 13 - 3) / 2) * quadVal13 M p + (a.val : ℝ) * ((Real.sqrt 13 - 3) / 2) := by
  have hMp : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp only [quadVal13, bronzeAff13, Nat.cast_mul, Nat.cast_ofNat, Int.cast_sub, Int.cast_add,
    Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  field_simp [hMp]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
private theorem quadVal13_le {M : ℕ} (hM : 0 < M) {a₁ b₁ a₂ b₂ : ℤ}
    (h : quadLeZ 13 a₁ b₁ a₂ b₂ = true) : quadVal13 M (a₁, b₁) ≤ quadVal13 M (a₂, b₂) :=
  div_le_div_of_nonneg_right (quadLeZ_sound h) (Nat.cast_pos.mpr hM).le
private def bronzeIntervalCheck {N b : ℕ} (M : PartialDFAO (Fin 4) (Fin N) (Fin b))
    (qStart qThree : Fin N) (lo hi : Fin N → ℤ × ℤ) : Bool :=
  (M.start == qStart) && (lo qStart == (0, 0)) && (hi qStart == (0, 0)) &&
  (M.step qStart 0 == some qStart) &&
  (match M.output qStart with | some d => d.val == 0 | none => false) &&
  (List.finRange N).all fun q ↦
    ((List.finRange 4).all fun a ↦ if q == qThree && a != 0 then true
      else match M.step q a with
        | none => false
        | some q' => (q' == qThree) == (a == 3) &&
          let nlo := bronzeAff13 (2 * b) (hi q) a; let nhi := bronzeAff13 (2 * b) (lo q) a
          quadLeZ 13 (2 * (lo q').1) (2 * (lo q').2) nlo.1 nlo.2 &&
          quadLeZ 13 nhi.1 nhi.2 (2 * (hi q').1) (2 * (hi q').2)) &&
    (if q == qThree then true else match M.output q with
       | none => false
       | some d => let dZ : ℤ := (d.val : ℤ); let bZ : ℤ := (b : ℤ)
         (quadLeZ 13 (2 * dZ) 0 (lo q).1 (lo q).2 && quadLeZ 13 (hi q).1 (hi q).2 (2 * dZ + 2) 0) ||
         (quadLeZ 13 (2 * dZ - 2 * bZ) 0 (lo q).1 (lo q).2 &&
           quadLeZ 13 (hi q).1 (hi q).2 (2 * dZ + 2 - 2 * bZ) 0))
private theorem all_zero_of_bronzeEval_eq_zero {w : List (Fin 4)}
    (h : ostrowskiFinWordEval bronzePartialQuotients w = 0) : w = List.replicate w.length 0 := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    simp only [ostrowskiFinWordEval_eq, List.map_cons, ostrowskiWordEval_cons, List.length_map] at h
    have hq := GenContFract.one_le_cfDen (b := fun j ↦ bronzePartialQuotients (j + 1))
      (fun _ ↦ by rw [bronzePQ_succ]; omega) u.length
    have ha : a = 0 := Fin.ext (by change a.val = 0; nlinarith)
    rw [ha, List.length_cons, List.replicate_succ]
    exact congrArg (0 :: ·) (ih (by simp only [ostrowskiFinWordEval_eq]; omega))
private theorem bronzeIntervalCheck_sound {N b : ℕ} (hb : 1 ≤ b)
    (M : PartialDFAO (Fin 4) (Fin N) (Fin b)) (qStart qThree : Fin N) (lo hi : Fin N → ℤ × ℤ)
    (hchk : bronzeIntervalCheck M qStart qThree lo hi = true) :
    ∀ {w : List (Fin 4)}, IsValidOstrowskiFinWord bronzePartialQuotients w →
      Option.map Fin.val (M.compute w) =
        some (⌊(b : ℝ) * (ostrowskiFinWordEval bronzePartialQuotients w : ℝ) *
            ((Real.sqrt 13 + 3) / 2)⌋₊ -
          b * ⌊(ostrowskiFinWordEval bronzePartialQuotients w : ℝ) *
            ((Real.sqrt 13 + 3) / 2)⌋₊) := by
  simp only [bronzeIntervalCheck, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hstart, hlo0⟩, hhi0⟩, hloop⟩, hout0⟩, hall⟩
  rw [beq_iff_eq] at hstart hlo0 hhi0 hloop
  have hden_pos : 0 < 2 * b := by omega
  have hβ_neg : -((Real.sqrt 13 - 3) / 2) ≤ 0 := by
    have := Real.sqrt_le_sqrt (show (9 : ℝ) ≤ 13 by norm_num)
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this; linarith
  have hinv : ∀ {w : List (Fin 4)}, w.IsChain (fun a b ↦ a = 3 → b = 0) →
      ∃ q : Fin N, M.eval w = some q ∧ (q = qThree ↔ w.getLast? = some 3) ∧
        quadVal13 (2 * b) (lo q) ≤ bronzeBinetError w ∧
        bronzeBinetError w ≤ quadVal13 (2 * b) (hi q) := by
    intro w hchain; induction w using List.reverseRecOn with
    | nil =>
      refine ⟨qStart, by simp [hstart], ?_, by simp [quadVal13, hlo0], by simp [quadVal13, hhi0]⟩
      have hq0 := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp
        (List.all_eq_true.mp hall qStart (List.mem_finRange _))).1 0 (List.mem_finRange _)
      simp only [bne_self_eq_false, Bool.false_eq_true, and_false, ↓reduceIte, hloop,
        Bool.and_eq_true] at hq0
      simpa using show qStart ≠ qThree from fun h ↦ by have := hq0.1; rw [h] at this; simp at this
    | append_singleton u a ih =>
      rcases ih (List.isChain_append.mp hchain).1 with ⟨q, hq_ev, hq3, hlo, hhi⟩
      have hvalid : q = qThree → a = 0 := fun h ↦
        (List.isChain_append.mp hchain).2.2 3 (by simp [hq3.mp h]) a (by simp) rfl
      have hstep_chk := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp
        (List.all_eq_true.mp hall q (List.mem_finRange _))).1 a (List.mem_finRange _)
      rw [ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ by rw [hvalid (beq_iff_eq.mp h1)] at h2; simp at h2]
        at hstep_chk
      cases hs : M.step q a with
      | none => rw [hs] at hstep_chk; simp at hstep_chk
      | some q' =>
        rw [hs] at hstep_chk; simp only [Bool.and_eq_true, beq_iff_eq] at hstep_chk
        rcases hstep_chk with ⟨hq'3, hlo_c, hhi_c⟩
        have hsc : ∀ p : ℤ × ℤ, quadVal13 (2 * (2 * b)) (2 * p.1, 2 * p.2) =
            quadVal13 (2 * b) p := fun p ↦ by
          simp only [quadVal13]; push_cast; field_simp [show (b : ℝ) ≠ 0 by positivity]
        have hlo_le := quadVal13_le (M := 2 * (2 * b)) (by omega) hlo_c
        have hhi_le := quadVal13_le (M := 2 * (2 * b)) (by omega) hhi_c
        rw [hsc, quadVal13_bronzeAff13 hden_pos] at hlo_le hhi_le
        refine ⟨q', by rw [PartialDFAO.eval_append_singleton, hq_ev]; exact hs,
          by simp only [List.getLast?_concat, Option.some.injEq]
             exact ⟨fun h ↦ by simpa [h] using hq'3.symm, fun h ↦ by simpa [h] using hq'3⟩,
          ?_, ?_⟩ <;>
        · rw [bronzeBinetError_append_singleton]
          nlinarith [mul_le_mul_of_nonpos_left hhi hβ_neg, mul_le_mul_of_nonpos_left hlo hβ_neg]
  intro w hw; by_cases hm0 : ostrowskiFinWordEval bronzePartialQuotients w = 0
  · have hev : M.eval w = some qStart := by
      rw [all_zero_of_bronzeEval_eq_zero hm0]
      simpa [hstart] using M.eval_replicate_zero_append (by rw [hstart]; exact hloop) w.length []
    rw [hm0]; simp only [Nat.cast_zero, mul_zero, zero_mul, Nat.floor_zero, Nat.sub_self]
    change Option.map Fin.val ((M.eval w).bind M.output) = some 0; rw [hev, Option.bind_some]
    cases ho : M.output qStart with
    | none => rw [ho] at hout0; simp at hout0
    | some d => rw [ho] at hout0; simp only [beq_iff_eq] at hout0; simp [hout0]
  · rcases isValidBronze_to_last_and_chain hw with ⟨hlast, hchain⟩
    rcases hinv hchain with ⟨q, hq_ev, hq3, hlo, hhi⟩
    have hout_chk := ((Bool.and_eq_true _ _).mp
      (List.all_eq_true.mp hall q (List.mem_finRange _))).2
    rw [beq_false_of_ne fun h ↦ hlast (hq3.mp h)] at hout_chk
    simp only [Bool.false_eq_true, ↓reduceIte] at hout_chk
    cases ho : M.output q with
    | none => rw [ho] at hout_chk; simp at hout_chk
    | some d =>
      rw [ho] at hout_chk; change Option.map Fin.val ((M.eval w).bind M.output) = _
      rw [hq_ev, Option.bind_some, ho, Option.map_some]; congr 1
      set m := ostrowskiFinWordEval bronzePartialQuotients w
      set p := ostrowskiNumEval bronzePartialQuotients (ostrowskiWordDigit (w.map Fin.val)) w.length
      have hirr : Irrational ((m : ℝ) * ((Real.sqrt 13 - 3) / 2)) := by
        simpa [Rat.cast_natCast] using
          irrational_bronzeFrac.ratCast_mul (show (m : ℚ) ≠ 0 by exact_mod_cast hm0)
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hout_chk
      have hbd : ∀ z : ℤ, quadLeZ 13 (2 * z) 0 (lo q).1 (lo q).2 = true →
          quadLeZ 13 (hi q).1 (hi q).2 (2 * z + 2) 0 = true →
          (z : ℝ) / b ≤ (m : ℝ) * ((Real.sqrt 13 - 3) / 2) - ((p : ℤ) : ℝ) ∧
          (m : ℝ) * ((Real.sqrt 13 - 3) / 2) - ((p : ℤ) : ℝ) ≤ ((z + 1 : ℤ) : ℝ) / b := by
        intro z h1 h2; rw [bronzeBinetError_def] at hlo hhi
        have hqv : ∀ u : ℤ, quadVal13 (2 * b) (2 * u, 0) = (u : ℝ) / (b : ℝ) := fun u ↦ by
          simp only [quadVal13]; push_cast; field_simp [hb_pos.ne']; ring
        have h1' := quadVal13_le hden_pos h1; have h2' := quadVal13_le hden_pos h2
        rw [hqv] at h1'; rw [show 2 * z + 2 = 2 * (z + 1) by ring, hqv] at h2'
        push_cast at h1' h2' ⊢; exact ⟨by linarith, by linarith⟩
      have hZ := intFloor_mul_sub_mul_floor_eq_of_irrational (n := (p : ℤ)) hirr hb d.isLt (by
        rcases hout_chk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h := hbd d.val h1 h2; push_cast at h ⊢; exact Or.inl h
        · have h := hbd ((d.val : ℤ) - b) (by simpa [mul_sub] using h1)
            (by simpa [show 2 * ((d.val : ℤ) - b) + 2 = 2 * d.val + 2 - 2 * b by ring] using h2)
          push_cast at h ⊢
          exact Or.inr ⟨by rw [show ((d.val : ℝ) - b) / b = d.val / b - 1 by
              field_simp [hb_pos.ne']] at h; exact h.1,
            by rw [show ((d.val : ℝ) - b + 1) / b = (d.val + 1) / b - 1 by
              field_simp [hb_pos.ne']; ring] at h; exact h.2⟩)
      have hZ' : ⌊(b : ℝ) * (m : ℝ) * ((Real.sqrt 13 + 3) / 2)⌋ -
          (b : ℤ) * ⌊(m : ℝ) * ((Real.sqrt 13 + 3) / 2)⌋ = (d.val : ℤ) := by
        rw [show (b : ℝ) * (m : ℝ) * ((Real.sqrt 13 + 3) / 2) =
            (b : ℝ) * ((m : ℝ) * ((Real.sqrt 13 - 3) / 2)) + ((3 * b * m : ℕ) : ℝ) by
              push_cast; ring,
          show (m : ℝ) * ((Real.sqrt 13 + 3) / 2) =
            (m : ℝ) * ((Real.sqrt 13 - 3) / 2) + ((3 * m : ℕ) : ℝ) by push_cast; ring,
          Int.floor_add_natCast, Int.floor_add_natCast]; push_cast; linarith
      rw [← Int.natCast_floor_eq_floor (by positivity),
        ← Int.natCast_floor_eq_floor (by positivity), ← Int.natCast_mul] at hZ'; omega
private theorem bronze_baseBDigit_eq (b n : ℕ) :
    ⌊(b : ℝ) * ((b ^ n : ℕ) : ℝ) * ((Real.sqrt 13 + 3) / 2)⌋₊ -
      b * ⌊((b ^ n : ℕ) : ℝ) * ((Real.sqrt 13 + 3) / 2)⌋₊ =
    baseBDigit b ((Real.sqrt 13 + 3) / 2) n := by
  have hnn1 : 0 ≤ (b : ℝ) * ((b ^ n : ℕ) : ℝ) * ((Real.sqrt 13 + 3) / 2) := by positivity
  have hnn2 : 0 ≤ ((b ^ n : ℕ) : ℝ) * ((Real.sqrt 13 + 3) / 2) := by positivity
  rw [baseBDigit_def, baseBDigitInt_def,
    show (b : ℝ) ^ (n + 1) * ((Real.sqrt 13 + 3) / 2) =
      (b : ℝ) * ((b ^ n : ℕ) : ℝ) * ((Real.sqrt 13 + 3) / 2) by push_cast; ring,
    show (b : ℝ) ^ n * ((Real.sqrt 13 + 3) / 2) =
      ((b ^ n : ℕ) : ℝ) * ((Real.sqrt 13 + 3) / 2) by push_cast; rfl,
    ← Int.natCast_floor_eq_floor hnn1, ← Int.natCast_floor_eq_floor hnn2]
  have hle : b * ⌊((b ^ n : ℕ) : ℝ) * ((Real.sqrt 13 + 3) / 2)⌋₊ ≤
      ⌊(b : ℝ) * ((b ^ n : ℕ) : ℝ) * ((Real.sqrt 13 + 3) / 2)⌋₊ := by
    rw [Nat.le_floor_iff hnn1, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left (Nat.floor_le hnn2) (Nat.cast_nonneg b)]
  omega
private theorem bronzeDFAO_isMinimal {N b : ℕ} (M : PartialDFAO (Fin 4) (Fin N) (Fin b))
    (reach : Fin N → List (Fin 4)) (dist : List (List (Fin 4)))
    (hR : ∀ q, M.eval (reach q) = some q) (hO : ∀ q, (M.evalFrom (some q) []).bind M.output ≠ none)
    (hD : ∀ q₁ q₂, q₁ ≠ q₂ → ∃ u ∈ dist,
      (M.evalFrom (some q₁) u).bind M.output ≠ (M.evalFrom (some q₂) u).bind M.output) :
    M.IsMinimal :=
  ⟨fun q ↦ ⟨reach q, hR q⟩, fun q ↦ ⟨[], hO q⟩,
    fun q₁ q₂ hne ↦ let ⟨u, _, hu⟩ := hD q₁ q₂ hne; ⟨u, hu⟩⟩

/-! #### Figure 6: 7-State Base-2 Bronze-Ratio DFAO `brb2DFAO` -/

/-- Transition table of the 7-state base-2 bronze-ratio DFAO `brb2DFAO` (Figure 6). -/
@[expose] def brb2Step (q : Fin 7) (a : Fin 4) : Option (Fin 7) := match q.val, a.val with
  | 0, 0 => some 0 | 0, 1 => some 1 | 0, 2 => some 2 | 0, 3 => some 3
  | 1, 0 => some 4 | 1, 1 => some 1 | 1, 2 => some 2 | 1, 3 => some 3
  | 2, 0 => some 5 | 2, 1 => some 1 | 2, 2 => some 6 | 2, 3 => some 3
  | 3, 0 => some 5 | 3, _ => none
  | 4, 0 => some 1 | 4, 1 => some 1 | 4, 2 => some 2 | 4, 3 => some 3
  | 5, 0 => some 1 | 5, 1 => some 6 | 5, 2 => some 2 | 5, 3 => some 3
  | _, 0 => some 4 | _, 1 => some 1 | _, 2 => some 6 | _, _ => some 3

/-- Output function of `brb2DFAO` (Figure 6): `0/0, 1/0, 2/1, 3/0, 4/1, 5/1, 6/0`. -/
@[expose] def brb2Output (q : Fin 7) : Option (Fin 2) := match q.val with
  | 0 | 1 | 3 | 6 => some 0 | _ => some 1

/-- 7-state partial DFAO (Figure 6) for base-2 digits of `(√13 + 3)/2` on `[0, \overline{3}]`. -/
@[expose] def brb2DFAO : PartialDFAO (Fin 4) (Fin 7) (Fin 2) where
  step := brb2Step; start := 0; output := brb2Output

/-- `brb2DFAO` has a leading-zero self-loop on digit `0` at start state `0`. -/
theorem brb2DFAO_hasLeadingZeroLoop : brb2DFAO.HasLeadingZeroLoop 0 := rfl

/-- Leading-zero invariance of `brb2DFAO.compute`. -/
theorem brb2DFAO_compute_replicate_zero_append (k : ℕ) (w : List (Fin 4)) :
    brb2DFAO.compute (List.replicate k 0 ++ w) = brb2DFAO.compute w :=
  brb2DFAO.compute_replicate_zero_append brb2DFAO_hasLeadingZeroLoop k w
private def brb2Lo (q : Fin 7) : ℤ × ℤ := match q.val with
  | 0 | 1 => (0, 0) | 2 => (2, 0) | 3 => (10, -2) | 4 => (3, -1) | 5 => (6, -2) | _ => (5, -1)
private def brb2Hi (q : Fin 7) : ℤ × ℤ := match q.val with
  | 0 | 4 => (0, 0) | 1 => (5, -1) | 2 => (10, -2) | 3 => (4, 0) | 5 => (3, -1) | _ => (2, 0)
private theorem brb2IntervalCheck_eq_true :
    bronzeIntervalCheck brb2DFAO 0 3 brb2Lo brb2Hi = true := by decide

/-- Universal correctness of `brb2DFAO` on every valid bronze Ostrowski word `w`. -/
theorem brb2DFAO_compute_of_isValidOstrowskiFinWord {w : List (Fin 4)}
    (hw : IsValidOstrowskiFinWord bronzePartialQuotients w) :
    Option.map Fin.val (brb2DFAO.compute w) =
      some (⌊2 * (ostrowskiFinWordEval bronzePartialQuotients w : ℝ) * ((Real.sqrt 13 + 3) / 2)⌋₊ -
        2 * ⌊(ostrowskiFinWordEval bronzePartialQuotients w : ℝ) * ((Real.sqrt 13 + 3) / 2)⌋₊) := by
  simpa using bronzeIntervalCheck_sound (by decide) brb2DFAO 0 3 brb2Lo brb2Hi
    brb2IntervalCheck_eq_true hw

/-- Universal correctness of `brb2DFAO` on `bronzeWord (2 ^ n)` for every `n : ℕ`. -/
theorem brb2DFAO_computes_bronze_base2 (n : ℕ) :
    Option.map Fin.val (brb2DFAO.compute (bronzeWord (2 ^ n))) =
      some (baseBDigit 2 ((Real.sqrt 13 + 3) / 2) n) := by
  rw [brb2DFAO_compute_of_isValidOstrowskiFinWord (isValidOstrowskiFinWord_bronzeWord (2 ^ n)),
    ostrowskiFinWordEval_bronzeWord]; exact congrArg some (bronze_baseBDigit_eq 2 n)

/-- Benchmark check: first 16 binary fractional digits of `(√13 + 3)/2` via `brb2DFAO`. -/
theorem brb2DFAO_pow_two_digits :
    (List.range 16).map (fun n ↦ Option.map Fin.val (brb2DFAO.compute (bronzeWord (2 ^ n)))) =
      [0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0].map some := by decide
private def brb2ReachWord (q : Fin 7) : List (Fin 4) := match q.val with
  | 0 => [] | 1 => [1] | 2 => [2] | 3 => [3] | 4 => [1, 0] | 5 => [2, 0] | _ => [2, 2]

/-- `brb2DFAO` is Myhill–Nerode minimal with 7 states. -/
theorem brb2DFAO_isMinimal : brb2DFAO.IsMinimal :=
  bronzeDFAO_isMinimal brb2DFAO brb2ReachWord [[], [0], [2], [1, 2]]
    (by decide) (by decide) (by decide)

/-- Any partial DFAO computing the same partial function as `brb2DFAO` has at least `7` states. -/
theorem brb2DFAO_card_le {τ : Type*} [Fintype τ] (N : PartialDFAO (Fin 4) τ (Fin 2))
    (heq : ∀ w, N.compute w = brb2DFAO.compute w) : 7 ≤ Fintype.card τ := by
  simpa using PartialDFAO.card_le_of_isMinimal brb2DFAO brb2DFAO_isMinimal N heq

/-! #### Figure 7: 8-State Base-3 Bronze-Ratio DFAO `brb3DFAO` -/

/-- Transition table of the 8-state base-3 bronze-ratio DFAO `brb3DFAO` (Figure 7). -/
@[expose] def brb3Step (q : Fin 8) (a : Fin 4) : Option (Fin 8) := match q.val, a.val with
  | 0, 0 => some 0 | 0, 1 => some 1 | 0, 2 => some 2 | 0, 3 => some 3
  | 1, 0 => some 4 | 1, 1 => some 1 | 1, 2 => some 2 | 1, 3 => some 3
  | 2, 0 => some 5 | 2, 1 => some 1 | 2, 2 => some 2 | 2, 3 => some 3
  | 3, 0 => some 6 | 3, _ => none
  | 4, 0 => some 1 | 4, 1 => some 1 | 4, 2 => some 2 | 4, 3 => some 3
  | 5, 0 => some 1 | 5, 1 => some 2 | 5, 2 => some 2 | 5, 3 => some 3
  | 6, 0 => some 1 | 6, 1 => some 2 | 6, 2 => some 7 | 6, 3 => some 3
  | _, 0 => some 6 | _, 1 => some 1 | _, 2 => some 2 | _, _ => some 3

/-- Output function of `brb3DFAO` (Figure 7): `0/0, 1/0, 2/1, 3/0, 4/2, 5/2, 6/2, 7/2`. -/
@[expose] def brb3Output (q : Fin 8) : Option (Fin 3) := match q.val with
  | 0 | 1 | 3 => some 0 | 2 => some 1 | _ => some 2

/-- 8-state partial DFAO (Figure 7) for base-3 digits of `(√13 + 3)/2` on `[0, \overline{3}]`. -/
@[expose] def brb3DFAO : PartialDFAO (Fin 4) (Fin 8) (Fin 3) where
  step := brb3Step; start := 0; output := brb3Output

/-- `brb3DFAO` has a leading-zero self-loop on digit `0` at start state `0`. -/
theorem brb3DFAO_hasLeadingZeroLoop : brb3DFAO.HasLeadingZeroLoop 0 := rfl

/-- Leading-zero invariance of `brb3DFAO.compute`. -/
theorem brb3DFAO_compute_replicate_zero_append (k : ℕ) (w : List (Fin 4)) :
    brb3DFAO.compute (List.replicate k 0 ++ w) = brb3DFAO.compute w :=
  brb3DFAO.compute_replicate_zero_append brb3DFAO_hasLeadingZeroLoop k w
private def brb3Lo (q : Fin 8) : ℤ × ℤ := match q.val with
  | 0 | 1 => (0, 0) | 2 => (2, 0) | 3 => (15, -3) | 4 => (3, -1) | 5 => (6, -2)
  | 6 => (9, -3) | _ => (4, 0)
private def brb3Hi (q : Fin 8) : ℤ × ℤ := match q.val with
  | 0 | 4 => (0, 0) | 1 => (2, 0) | 2 => (4, 0) | 3 => (6, 0) | 5 => (3, -1)
  | 6 => (6, -2) | _ => (15, -3)
private theorem brb3IntervalCheck_eq_true :
    bronzeIntervalCheck brb3DFAO 0 3 brb3Lo brb3Hi = true := by decide

/-- Universal correctness of `brb3DFAO` on every valid bronze Ostrowski word `w`. -/
theorem brb3DFAO_compute_of_isValidOstrowskiFinWord {w : List (Fin 4)}
    (hw : IsValidOstrowskiFinWord bronzePartialQuotients w) :
    Option.map Fin.val (brb3DFAO.compute w) =
      some (⌊3 * (ostrowskiFinWordEval bronzePartialQuotients w : ℝ) * ((Real.sqrt 13 + 3) / 2)⌋₊ -
        3 * ⌊(ostrowskiFinWordEval bronzePartialQuotients w : ℝ) * ((Real.sqrt 13 + 3) / 2)⌋₊) := by
  simpa using bronzeIntervalCheck_sound (by decide) brb3DFAO 0 3 brb3Lo brb3Hi
    brb3IntervalCheck_eq_true hw

/-- Universal correctness of `brb3DFAO` on `bronzeWord (3 ^ n)` for every `n : ℕ`. -/
theorem brb3DFAO_computes_bronze_base3 (n : ℕ) :
    Option.map Fin.val (brb3DFAO.compute (bronzeWord (3 ^ n))) =
      some (baseBDigit 3 ((Real.sqrt 13 + 3) / 2) n) := by
  rw [brb3DFAO_compute_of_isValidOstrowskiFinWord (isValidOstrowskiFinWord_bronzeWord (3 ^ n)),
    ostrowskiFinWordEval_bronzeWord]; exact congrArg some (bronze_baseBDigit_eq 3 n)

/-- Benchmark check: first 12 base-3 fractional digits of `(√13 + 3)/2` via `brb3DFAO`. -/
theorem brb3DFAO_pow_three_digits :
    (List.range 12).map (fun n ↦ Option.map Fin.val (brb3DFAO.compute (bronzeWord (3 ^ n)))) =
      [0, 2, 2, 0, 1, 1, 2, 0, 1, 1, 1, 2].map some := by decide
private def brb3ReachWord (q : Fin 8) : List (Fin 4) := match q.val with
  | 0 => [] | 1 => [1] | 2 => [2] | 3 => [3] | 4 => [1, 0] | 5 => [2, 0]
  | 6 => [3, 0] | _ => [3, 0, 2]

/-- `brb3DFAO` is Myhill–Nerode minimal with 8 states. -/
theorem brb3DFAO_isMinimal : brb3DFAO.IsMinimal :=
  bronzeDFAO_isMinimal brb3DFAO brb3ReachWord [[], [0], [1], [2]]
    (by decide) (by decide) (by decide)

/-- Any partial DFAO computing the same partial function as `brb3DFAO` has at least `8` states. -/
theorem brb3DFAO_card_le {τ : Type*} [Fintype τ] (N : PartialDFAO (Fin 4) τ (Fin 3))
    (heq : ∀ w, N.compute w = brb3DFAO.compute w) : 8 ≤ Fintype.card τ := by
  simpa using PartialDFAO.card_le_of_isMinimal brb3DFAO brb3DFAO_isMinimal N heq

end Papers.arxiv_2405_02727
