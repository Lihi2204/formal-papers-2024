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


public import Papers.arxiv_2405_02727.OstrowskiEncoding
public import Papers.arxiv_2405_02727.BronzeAndPvanAutomata
import all Papers.arxiv_2405_02727.Defs

/-!
# Section 5: Automaton Minimality and Table 4 Summary

Formalizes the bronze-ratio SAT encoding verification (`brb2DFAO`, `brb3DFAO`), Table 4 dictionary
verification (`table4_dictionaries_verified`), exact-size compliance (`table4_compliant_exact_sizes`
for `54, 197, 29, 64, 64, 27, 57`), dictionary consistency (`table4_canonPowerDict_eq_initial`),
and full-function Myhill–Nerode minimality summary (`table4_automata_isMinimal`) of Aaron Barnoff,
Curtis Bright, and Jeffrey Shallit, *"Using finite automata to compute the base-`b` representation
of the golden ratio and other quadratic irrationals"* (`arXiv:2405.02727v1`), under standard Lean
axioms. Re-exports `EncodingSoundness` and `OstrowskiEncoding`.
-/

public section

namespace Papers.arxiv_2405_02727

private def checkMetallicEncoding {d₁ N : ℕ} {Δ : Type*}
    (M : PartialDFAO (Fin (d₁ + 1)) (Fin N) Δ) : Bool :=
  (List.finRange N).all fun i ↦
    (M.step i (Fin.last d₁) != some i) &&
    match M.step i (Fin.last d₁) with
    | none => true
    | some j => (List.finRange (d₁ + 1)).all fun l ↦ l.val == 0 || (M.step j l).isNone

private theorem checkMetallicEncoding_sound {d₁ N : ℕ} {Δ : Type*}
    {M : PartialDFAO (Fin (d₁ + 1)) (Fin N) Δ}
    (hchk : checkMetallicEncoding M = true) :
    SatisfiesMetallicEncoding M := by
  have hall := List.all_eq_true.mp hchk
  refine ⟨fun i hi ↦ ?_, fun i j k _ l hl hij hjk ↦ ?_⟩
  · have hi_chk := ((Bool.and_eq_true _ _).mp (hall i (List.mem_finRange i))).1
    rw [PartialDFAO.hasTrans_iff] at hi
    simp [hi] at hi_chk
  · have hj_chk := ((Bool.and_eq_true _ _).mp (hall i (List.mem_finRange i))).2
    rw [PartialDFAO.hasTrans_iff] at hij hjk
    rw [hij] at hj_chk
    have hl_chk := List.all_eq_true.mp hj_chk l (List.mem_finRange l)
    simp only [Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hl_chk
    rcases hl_chk with hl0 | hnone
    · omega
    · rw [hjk] at hnone; cases hnone


/-- The 7-state bronze-ratio base-2 DFAO `brb2DFAO` (`d₁ = 3`) satisfies
`SatisfiesMetallicEncoding` and start-state leading-zero invariance. -/
theorem satisfiesMetallicEncoding_brb2DFAO :
    SatisfiesMetallicEncoding brb2DFAO ∧ brb2DFAO.HasLeadingZeroLoop 0 :=
  ⟨checkMetallicEncoding_sound (by decide +kernel), brb2DFAO_hasLeadingZeroLoop⟩

/-- The 8-state bronze-ratio base-3 DFAO `brb3DFAO` (`d₁ = 3`) satisfies
`SatisfiesMetallicEncoding` and start-state leading-zero invariance. -/
theorem satisfiesMetallicEncoding_brb3DFAO :
    SatisfiesMetallicEncoding brb3DFAO ∧ brb3DFAO.HasLeadingZeroLoop 0 :=
  ⟨checkMetallicEncoding_sound (by decide +kernel), brb3DFAO_hasLeadingZeroLoop⟩



/-! ### Part 3: Section 5.3 Table 4 Dictionaries, Compliance, Minimality, and Non-Vacuity -/


/-- Initial power-of-`2` digit dictionary for `(√13 + 3)/2` in base `2` (Figure 6), including
`([0], 0)`. -/
def brb2Dict : List (List (Fin 4) × Fin 2) :=
  [([0], 0), ([1], 0), ([2], 1), ([1, 1], 0), ([2, 2], 0), ([1, 2, 0], 1)]

/-- Explicit formula for `brb2Dict`. -/
theorem brb2Dict_def : brb2Dict =
    [([0], 0), ([1], 0), ([2], 1), ([1, 1], 0), ([2, 2], 0), ([1, 2, 0], 1)] := by rfl

/-- Initial power-of-`3` digit dictionary for `(√13 + 3)/2` in base `3` (Figure 7), including
`([0], 0)`. -/
def brb3Dict : List (List (Fin 4) × Fin 3) :=
  [([0], 0), ([1], 0), ([1, 0], 2), ([3, 0], 2), ([2, 2, 1], 0)]

/-- Explicit formula for `brb3Dict`. -/
theorem brb3Dict_def : brb3Dict =
    [([0], 0), ([1], 0), ([1, 0], 2), ([3, 0], 2), ([2, 2, 1], 0)] := by rfl


/-- `brb2DFAO` matches `brb2Dict` and is a compliant 7-state metallic-mean DFAO. -/
theorem brb2DFAO_matchesDictionary :
    MatchesDictionary brb2DFAO brb2Dict ∧ IsCompliantMetallicDFAO brb2DFAO brb2Dict := by
  have hdict : MatchesDictionary brb2DFAO brb2Dict := by decide +kernel
  exact ⟨hdict, satisfiesMetallicEncoding_brb2DFAO.2, satisfiesMetallicEncoding_brb2DFAO.1, hdict⟩

/-- `brb3DFAO` matches `brb3Dict` and is a compliant 8-state metallic-mean DFAO. -/
theorem brb3DFAO_matchesDictionary :
    MatchesDictionary brb3DFAO brb3Dict ∧ IsCompliantMetallicDFAO brb3DFAO brb3Dict := by
  have hdict : MatchesDictionary brb3DFAO brb3Dict := by decide +kernel
  exact ⟨hdict, satisfiesMetallicEncoding_brb3DFAO.2, satisfiesMetallicEncoding_brb3DFAO.1, hdict⟩


private theorem baseBDigit_two_eq_ostrowski_formula {β : ℝ} (hβ : 0 ≤ β) {c k : ℕ}
    {d : ℕ → ℕ} {M : PartialDFAO (Fin (c + 1)) (Fin k) (Fin 2)}
    {w : List (Fin (c + 1))} {n : ℕ} (hev : ostrowskiFinWordEval d w = 2 ^ n)
    (hcomp : Option.map Fin.val (M.compute w) =
      some (⌊2 * (ostrowskiFinWordEval d w : ℝ) * β⌋₊ -
        2 * ⌊(ostrowskiFinWordEval d w : ℝ) * β⌋₊))
    {dig : Fin 2} (hm : M.compute w = some dig) :
    dig.val = baseBDigit 2 β n := by
  rw [hm, Option.map_some, Option.some.injEq] at hcomp
  rw [hcomp, hev, baseBDigit_eq_natSub hβ n]
  push_cast; ring_nf

/-- Every non-zero entry in each of the seven Table 4 dictionaries `(w, d)` represents the
canonical power `b^i` in the corresponding numeration system and agrees with `baseBDigit`. -/
theorem table4_dictionaries_verified :
    (fd2Dict.tail.map Prod.fst = [0, 1, 2, 3, 4, 5].map (fun i ↦ zeckWord (2 ^ i)) ∧
      fd2Dict.tail.map (fun e ↦ e.2.val) = [0, 1, 2, 3, 4, 5].map (phiBaseBDigit 2)) ∧
    (fd3Dict.tail.map Prod.fst = [0, 1, 2, 3, 4, 5].map (fun i ↦ zeckWord (3 ^ i)) ∧
      fd3Dict.tail.map (fun e ↦ e.2.val) = [0, 1, 2, 3, 4, 5].map (phiBaseBDigit 3)) ∧
    (sd2Dict.tail.map Prod.fst = [0, 1, 2, 3, 4, 5].map (fun i ↦ pellWord (2 ^ i)) ∧
      sd2Dict.tail.map (fun e ↦ e.2.val) =
        [0, 1, 2, 3, 4, 5].map (baseBDigit 2 (Real.sqrt 2))) ∧
    (brb2Dict.tail.map Prod.fst = [0, 1, 2, 3, 4].map (fun i ↦ bronzeWord (2 ^ i)) ∧
      brb2Dict.tail.map (fun e ↦ e.2.val) =
        [0, 1, 2, 3, 4].map (baseBDigit 2 ((Real.sqrt 13 + 3) / 2))) ∧
    (brb3Dict.tail.map Prod.fst = [0, 1, 2, 3].map (fun i ↦ bronzeWord (3 ^ i)) ∧
      brb3Dict.tail.map (fun e ↦ e.2.val) =
        [0, 1, 2, 3].map (baseBDigit 3 ((Real.sqrt 13 + 3) / 2))) ∧
    (wal21Dict.tail.map (fun e ↦ ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients e.1) =
        [0, 1, 2, 3, 4].map (2 ^ ·) ∧
      (∀ e ∈ wal21Dict.tail,
        IsValidOstrowskiFinWord sqrtThreeSubOneDivTwoPartialQuotients e.1) ∧
      wal21Dict.tail.map (fun e ↦ e.2.val) =
        [0, 1, 2, 3, 4].map (baseBDigit 2 ((Real.sqrt 3 - 1) / 2))) ∧
    (cf0311Dict.tail.map (fun e ↦ ostrowskiFinWordEval cf0311PartialQuotients e.1) =
        [0, 1, 2, 3, 4, 5].map (2 ^ ·) ∧
      (∀ e ∈ cf0311Dict.tail, IsValidOstrowskiFinWord cf0311PartialQuotients e.1) ∧
      cf0311Dict.tail.map (fun e ↦ e.2.val) =
        [0, 1, 2, 3, 4, 5].map (baseBDigit 2 ((Real.sqrt 17 - 3) / 4))) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [fd2Dict_def]
    simp only [List.tail_cons, List.map_cons, List.map_nil, zeckWord_two_pow_zero,
      zeckWord_two_pow_one, zeckWord_two_pow_two, zeckWord_two_pow_three, zeckWord_two_pow_four,
      zeckWord_two_pow_five]
  · have h := congrArg (List.map Fin.val) fd2DFAO_eval_powers
    have hcongr : ([0, 1, 2, 3, 4, 5].map fun i ↦
        (fd2DFAO.output (fd2DFAO.eval (zeckWord (2 ^ i)))).val) =
        [0, 1, 2, 3, 4, 5].map (phiBaseBDigit 2) :=
      List.map_congr_left fun i _ ↦ fd2DFAO_computes_phiBaseBDigit i
    rw [List.map_map, Function.comp_def] at h
    rw [← hcongr, h, fd2Dict_def]; decide +kernel
  · rw [fd3Dict_def]
    simp only [List.tail_cons, List.map_cons, List.map_nil, zeckWord_three_pow_zero,
      zeckWord_three_pow_one, zeckWord_three_pow_two, zeckWord_three_pow_three,
      zeckWord_three_pow_four, zeckWord_three_pow_five]
  · have h := congrArg (List.map Fin.val) fd3DFAO_eval_powers
    have hcongr : ([0, 1, 2, 3, 4, 5].map fun i ↦
        (fd3DFAO.output (fd3DFAO.eval (zeckWord (3 ^ i)))).val) =
        [0, 1, 2, 3, 4, 5].map (phiBaseBDigit 3) :=
      List.map_congr_left fun i _ ↦ fd3DFAO_computes_phiBaseBDigit i
    rw [List.map_map, Function.comp_def] at h
    rw [← hcongr, h, fd3Dict_def]; decide +kernel
  · rcases table2_pow_two with ⟨h0, h1, h2, h3, h4, h5⟩
    rw [sd2Dict_def]
    simp only [List.tail_cons, List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5]
  · have h := sd2DFAO_table2_pow_two
    have hmap : [0, 1, 2, 3, 4, 5].map (fun i ↦ Option.map Fin.val (sd2DFAO.compute
        (pellWord (2 ^ i)))) =
        [0, 1, 2, 3, 4, 5].map (fun i ↦ some (baseBDigit 2 (Real.sqrt 2) i)) :=
      List.map_congr_left fun i _ ↦ sd2DFAO_compute_pellWord_two_pow_map_val i
    have htab : [0, 1, 2, 3, 4, 5].map (fun i ↦ Option.map Fin.val (sd2DFAO.compute
        (pellWord (2 ^ i)))) = [some 0, some 1, some 1, some 0, some 1, some 0] := by
      have h' := congrArg (List.map (Option.map Fin.val)) h
      simpa [List.range_succ, List.map_map] using h'
    rw [htab] at hmap
    have hvals : [0, 1, 2, 3, 4, 5].map (baseBDigit 2 (Real.sqrt 2)) = [0, 1, 1, 0, 1, 0] := by
      simpa [List.map_map] using congrArg (List.map (Option.getD · 0)) hmap.symm
    rw [hvals, sd2Dict_def]; decide +kernel
  · rw [brb2Dict_def]; decide +kernel
  · have h := congrArg (List.take 5) brb2DFAO_pow_two_digits
    have hmap : [0, 1, 2, 3, 4].map (fun i ↦ Option.map Fin.val (brb2DFAO.compute
        (bronzeWord (2 ^ i)))) =
        [0, 1, 2, 3, 4].map (fun i ↦ some (baseBDigit 2 ((Real.sqrt 13 + 3) / 2) i)) :=
      List.map_congr_left fun i _ ↦ brb2DFAO_computes_bronze_base2 i
    have htab : [0, 1, 2, 3, 4].map (fun i ↦ Option.map Fin.val (brb2DFAO.compute
        (bronzeWord (2 ^ i)))) = [some 0, some 1, some 0, some 0, some 1] := by
      simpa [List.range_succ, List.take_succ_cons] using h
    rw [htab] at hmap
    have hvals : [0, 1, 2, 3, 4].map (baseBDigit 2 ((Real.sqrt 13 + 3) / 2)) =
        [0, 1, 0, 0, 1] := by
      simpa [List.map_map] using congrArg (List.map (Option.getD · 0)) hmap.symm
    rw [hvals, brb2Dict_def]; decide +kernel
  · rw [brb3Dict_def]; decide +kernel
  · have h := congrArg (List.take 4) brb3DFAO_pow_three_digits
    have hmap : [0, 1, 2, 3].map (fun i ↦ Option.map Fin.val (brb3DFAO.compute
        (bronzeWord (3 ^ i)))) =
        [0, 1, 2, 3].map (fun i ↦ some (baseBDigit 3 ((Real.sqrt 13 + 3) / 2) i)) :=
      List.map_congr_left fun i _ ↦ brb3DFAO_computes_bronze_base3 i
    have htab : [0, 1, 2, 3].map (fun i ↦ Option.map Fin.val (brb3DFAO.compute
        (bronzeWord (3 ^ i)))) = [some 0, some 2, some 2, some 0] := by
      simpa [List.range_succ, List.take_succ_cons] using h
    rw [htab] at hmap
    have hvals : [0, 1, 2, 3].map (baseBDigit 3 ((Real.sqrt 13 + 3) / 2)) =
        [0, 2, 2, 0] := by
      simpa [List.map_map] using congrArg (List.map (Option.getD · 0)) hmap.symm
    rw [hvals, brb3Dict_def]; decide +kernel
  · rw [wal21Dict_def]; decide +kernel
  · rw [wal21Dict_def]
    intro e he
    rw [← wal21OstBaseDFA_accepts_iff]
    simp only [List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by simp [mem_accept_wal21OstBaseDFA], by decide⟩
    · exact ⟨0, by simp [mem_accept_wal21OstBaseDFA], by decide⟩
    · exact ⟨1, by simp [mem_accept_wal21OstBaseDFA], by decide⟩
    · exact ⟨0, by simp [mem_accept_wal21OstBaseDFA], by decide⟩
    · exact ⟨5, by simp [mem_accept_wal21OstBaseDFA], by decide⟩
  · have hval : ∀ e ∈ wal21Dict.tail,
        IsValidOstrowskiFinWord sqrtThreeSubOneDivTwoPartialQuotients e.1 := by
      rw [wal21Dict_def]
      intro e he
      rw [← wal21OstBaseDFA_accepts_iff]
      simp only [List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, by simp [mem_accept_wal21OstBaseDFA], by decide⟩
      · exact ⟨0, by simp [mem_accept_wal21OstBaseDFA], by decide⟩
      · exact ⟨1, by simp [mem_accept_wal21OstBaseDFA], by decide⟩
      · exact ⟨0, by simp [mem_accept_wal21OstBaseDFA], by decide⟩
      · exact ⟨5, by simp [mem_accept_wal21OstBaseDFA], by decide⟩
    have hβ0 : 0 ≤ (Real.sqrt 3 - 1) / 2 := by
      have : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num); linarith
    have hd : ∀ (w : List (Fin 3)) (n : ℕ) (d : Fin 2),
        w ∈ wal21Dict.tail.map Prod.fst →
        ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients w = 2 ^ n →
        wal21DFAO.compute w = some d →
        d.val = baseBDigit 2 ((Real.sqrt 3 - 1) / 2) n := by
      intro w n d hw hev hcomp
      rcases List.mem_map.mp hw with ⟨e, he_mem, rfl⟩
      exact baseBDigit_two_eq_ostrowski_formula hβ0 hev
        (wal21DFAO_compute_of_isValidOstrowskiFinWord (hval e he_mem)) hcomp
    have hm0 : ([1] : List (Fin 3)) ∈ wal21Dict.tail.map Prod.fst := by
      rw [wal21Dict_def]; decide +kernel
    have hm1 : ([1, 0] : List (Fin 3)) ∈ wal21Dict.tail.map Prod.fst := by
      rw [wal21Dict_def]; decide +kernel
    have hm2 : ([1, 0, 1] : List (Fin 3)) ∈ wal21Dict.tail.map Prod.fst := by
      rw [wal21Dict_def]; decide +kernel
    have hm3 : ([1, 0, 0, 0] : List (Fin 3)) ∈ wal21Dict.tail.map Prod.fst := by
      rw [wal21Dict_def]; decide +kernel
    have hm4 : ([1, 0, 1, 1, 0] : List (Fin 3)) ∈ wal21Dict.tail.map Prod.fst := by
      rw [wal21Dict_def]; decide +kernel
    rw [wal21Dict_def]
    simp only [List.tail_cons, List.map_cons, List.map_nil, Fin.val_zero, Fin.val_one]
    refine congrArg₂ List.cons (hd [1] 0 0 hm0 (by decide +kernel) (by decide +kernel))
      (congrArg₂ List.cons (hd [1, 0] 1 1 hm1 (by decide +kernel) (by decide +kernel))
      (congrArg₂ List.cons (hd [1, 0, 1] 2 0 hm2 (by decide +kernel) (by decide +kernel))
      (congrArg₂ List.cons (hd [1, 0, 0, 0] 3 1 hm3 (by decide +kernel) (by decide +kernel))
      (congrArg (· :: []) (hd [1, 0, 1, 1, 0] 4 1 hm4 (by decide +kernel) (by decide +kernel))))))
  · rw [cf0311Dict_def]; decide +kernel
  · rw [cf0311Dict_def]
    intro e he
    rw [← cf0311OstBaseDFA_accepts_iff]
    simp only [List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by simp [mem_accept_cf0311OstBaseDFA], by decide⟩
    · exact ⟨2, by simp [mem_accept_cf0311OstBaseDFA], by decide⟩
    · exact ⟨0, by simp [mem_accept_cf0311OstBaseDFA], by decide⟩
    · exact ⟨1, by simp [mem_accept_cf0311OstBaseDFA], by decide⟩
    · exact ⟨2, by simp [mem_accept_cf0311OstBaseDFA], by decide⟩
    · exact ⟨0, by simp [mem_accept_cf0311OstBaseDFA], by decide⟩
  · have hval : ∀ e ∈ cf0311Dict.tail,
        IsValidOstrowskiFinWord cf0311PartialQuotients e.1 := by
      rw [cf0311Dict_def]
      intro e he
      rw [← cf0311OstBaseDFA_accepts_iff]
      simp only [List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, by simp [mem_accept_cf0311OstBaseDFA], by decide⟩
      · exact ⟨2, by simp [mem_accept_cf0311OstBaseDFA], by decide⟩
      · exact ⟨0, by simp [mem_accept_cf0311OstBaseDFA], by decide⟩
      · exact ⟨1, by simp [mem_accept_cf0311OstBaseDFA], by decide⟩
      · exact ⟨2, by simp [mem_accept_cf0311OstBaseDFA], by decide⟩
      · exact ⟨0, by simp [mem_accept_cf0311OstBaseDFA], by decide⟩
    have hβ0 : 0 ≤ (Real.sqrt 17 - 3) / 4 := by
      have : (4 : ℝ) < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num); linarith
    have hd : ∀ (w : List (Fin 4)) (n : ℕ) (d : Fin 2),
        w ∈ cf0311Dict.tail.map Prod.fst →
        ostrowskiFinWordEval cf0311PartialQuotients w = 2 ^ n →
        cf0311DFAO.compute w = some d →
        d.val = baseBDigit 2 ((Real.sqrt 17 - 3) / 4) n := by
      intro w n d hw hev hcomp
      rcases List.mem_map.mp hw with ⟨e, he_mem, rfl⟩
      exact baseBDigit_two_eq_ostrowski_formula hβ0 hev
        (cf0311DFAO_compute_of_isValidOstrowskiFinWord (hval e he_mem)) hcomp
    have hm0 : ([1] : List (Fin 4)) ∈ cf0311Dict.tail.map Prod.fst := by
      rw [cf0311Dict_def]; decide +kernel
    have hm1 : ([2] : List (Fin 4)) ∈ cf0311Dict.tail.map Prod.fst := by
      rw [cf0311Dict_def]; decide +kernel
    have hm2 : ([1, 0, 0] : List (Fin 4)) ∈ cf0311Dict.tail.map Prod.fst := by
      rw [cf0311Dict_def]; decide +kernel
    have hm3 : ([1, 0, 0, 1] : List (Fin 4)) ∈ cf0311Dict.tail.map Prod.fst := by
      rw [cf0311Dict_def]; decide +kernel
    have hm4 : ([2, 0, 0, 2] : List (Fin 4)) ∈ cf0311Dict.tail.map Prod.fst := by
      rw [cf0311Dict_def]; decide +kernel
    have hm5 : ([1, 0, 0, 0, 0, 0] : List (Fin 4)) ∈ cf0311Dict.tail.map Prod.fst := by
      rw [cf0311Dict_def]; decide +kernel
    rw [cf0311Dict_def]
    simp only [List.tail_cons, List.map_cons, List.map_nil, Fin.val_zero, Fin.val_one]
    refine congrArg₂ List.cons (hd [1] 0 0 hm0 (by decide +kernel) (by decide +kernel))
      (congrArg₂ List.cons (hd [2] 1 1 hm1 (by decide +kernel) (by decide +kernel))
      (congrArg₂ List.cons (hd [1, 0, 0] 2 0 hm2 (by decide +kernel) (by decide +kernel))
      (congrArg₂ List.cons (hd [1, 0, 0, 1] 3 0 hm3 (by decide +kernel) (by decide +kernel))
      (congrArg₂ List.cons (hd [2, 0, 0, 2] 4 0 hm4 (by decide +kernel) (by decide +kernel))
      (congrArg (· :: []) (hd [1, 0, 0, 0, 0,
        0] 5 1 hm5 (by decide +kernel) (by decide +kernel)))))))


private theorem option_eq_some_fin_of_map_val {b : ℕ} {o : Option (Fin b)} {d : ℕ} (hd : d < b)
    (h : Option.map Fin.val o = some d) :
    o = some ⟨d, hd⟩ := by
  cases o with
  | none => cases h
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at h
    exact congrArg some (Fin.ext h)



/-- Canonical `N`-digit power-of-`2` dictionary for `(√13 + 3)/2` in base `2` (including
`([0], 0)`). -/
noncomputable def brb2CanonPowerDict (N : ℕ) : List (List (Fin 4) × Fin 2) :=
  canonPowerDict (fun i ↦ bronzeWord (2 ^ i)) (by decide +kernel)
    (baseBDigit 2 ((Real.sqrt 13 + 3) / 2))
    (baseBDigit_lt (by decide +kernel) ((Real.sqrt 13 + 3) / 2)) 0 N

/-- Definitional unfolding of `brb2CanonPowerDict`. -/
theorem brb2CanonPowerDict_def (N : ℕ) :
    brb2CanonPowerDict N =
      canonPowerDict (fun i ↦ bronzeWord (2 ^ i)) (by decide +kernel)
        (baseBDigit 2 ((Real.sqrt 13 + 3) / 2))
        (baseBDigit_lt (by decide +kernel) ((Real.sqrt 13 + 3) / 2)) 0 N := by
  rfl

/-- Canonical `N`-digit power-of-`3` dictionary for `(√13 + 3)/2` in base `3` (including
`([0], 0)`). -/
noncomputable def brb3CanonPowerDict (N : ℕ) : List (List (Fin 4) × Fin 3) :=
  canonPowerDict (fun i ↦ bronzeWord (3 ^ i)) (by decide +kernel)
    (baseBDigit 3 ((Real.sqrt 13 + 3) / 2))
    (baseBDigit_lt (by decide +kernel) ((Real.sqrt 13 + 3) / 2)) 0 N

/-- Definitional unfolding of `brb3CanonPowerDict`. -/
theorem brb3CanonPowerDict_def (N : ℕ) :
    brb3CanonPowerDict N =
      canonPowerDict (fun i ↦ bronzeWord (3 ^ i)) (by decide +kernel)
        (baseBDigit 3 ((Real.sqrt 13 + 3) / 2))
        (baseBDigit_lt (by decide +kernel) ((Real.sqrt 13 + 3) / 2)) 0 N := by
  rfl


/-- `brb2DFAO` is a compliant metallic-mean DFAO for the canonical power-of-`2` dictionary of
arbitrary size `N`. -/
theorem brb2DFAO_compliant_canonPowerDict (N : ℕ) :
    IsCompliantMetallicDFAO brb2DFAO (brb2CanonPowerDict N) := by
  refine ⟨satisfiesMetallicEncoding_brb2DFAO.2, satisfiesMetallicEncoding_brb2DFAO.1, ?_⟩
  rw [brb2CanonPowerDict_def]
  refine matchesDictionary_canonPowerDict (by decide +kernel) brb2DFAO _ _ _ 0 N
    (by decide +kernel) ?_
  intro i _
  exact option_eq_some_fin_of_map_val (baseBDigit_lt (by decide +kernel) _ i)
    (brb2DFAO_computes_bronze_base2 i)

/-- `brb3DFAO` is a compliant metallic-mean DFAO for the canonical power-of-`3` dictionary of
arbitrary size `N`. -/
theorem brb3DFAO_compliant_canonPowerDict (N : ℕ) :
    IsCompliantMetallicDFAO brb3DFAO (brb3CanonPowerDict N) := by
  refine ⟨satisfiesMetallicEncoding_brb3DFAO.2, satisfiesMetallicEncoding_brb3DFAO.1, ?_⟩
  rw [brb3CanonPowerDict_def]
  refine matchesDictionary_canonPowerDict (by decide +kernel) brb3DFAO _ _ _ 0 N
    (by decide +kernel) ?_
  intro i _
  exact option_eq_some_fin_of_map_val (baseBDigit_lt (by decide +kernel) _ i)
    (brb3DFAO_computes_bronze_base3 i)


/-- Compliance of all seven Table 4 automata instantiated at the exact Table 4 digit set sizes
`54, 197, 29, 64, 64, 27, 57`. -/
theorem table4_compliant_exact_sizes :
    IsCompliantMetallicDFAO fd2PartialDFAO (fd2CanonPowerDict 54) ∧
      IsCompliantMetallicDFAO fd3PartialDFAO (fd3CanonPowerDict 197) ∧
      IsCompliantMetallicDFAO sd2DFAO (sd2CanonPowerDict 29) ∧
      IsCompliantMetallicDFAO brb2DFAO (brb2CanonPowerDict 64) ∧
      IsCompliantMetallicDFAO brb3DFAO (brb3CanonPowerDict 64) ∧
      IsCompliantOstrowskiBaseDFAO wal21DFAO wal21OstBaseDFA (wal21CanonPowerDict 27) ∧
      IsCompliantOstrowskiBaseDFAO cf0311DFAO cf0311OstBaseDFA (cf0311CanonPowerDict 57) :=
  ⟨fd2PartialDFAO_compliant_canonPowerDict 54, fd3PartialDFAO_compliant_canonPowerDict 197,
    sd2DFAO_compliant_canonPowerDict 29, brb2DFAO_compliant_canonPowerDict 64,
    brb3DFAO_compliant_canonPowerDict 64, wal21DFAO_compliant_canonPowerDict 27,
    cf0311DFAO_compliant_canonPowerDict 57⟩

private theorem list_prod_fin_eq_of_map_eq {α : Type*} {b : ℕ}
    {l₁ l₂ : List (α × Fin b)}
    (h1 : l₁.map Prod.fst = l₂.map Prod.fst)
    (h2 : l₁.map (fun e ↦ e.2.val) = l₂.map (fun e ↦ e.2.val)) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at h1
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp at h1
    | cons c t₂ =>
      simp only [List.map_cons, List.cons.injEq] at h1 h2
      exact congrArg₂ List.cons (Prod.ext h1.1 (Fin.ext h2.1)) (ih h1.2 h2.2)

private theorem canonPowerDict_eq_of_tail_eq {α : Type*} {b : ℕ} (hb : 1 ≤ b)
    (word : ℕ → List α) (digit : ℕ → ℕ) (hdig : ∀ n, digit n < b) (zero : α) (N : ℕ)
    {dict : List (List α × Fin b)}
    (hdict : dict = ([zero], ⟨0, hb⟩) :: dict.tail)
    (hfst : dict.tail.map Prod.fst = (List.range N).map word)
    (hsnd : dict.tail.map (fun e ↦ e.2.val) = (List.range N).map digit) :
    canonPowerDict word hb digit hdig zero N = dict := by
  rw [hdict, canonPowerDict_def]
  refine congrArg (([zero], ⟨0, hb⟩) :: ·) (list_prod_fin_eq_of_map_eq ?_ ?_)
  · rw [List.map_map, Function.comp_def]; exact hfst.symm
  · rw [List.map_map, Function.comp_def]; exact hsnd.symm

/-- Consistency of the arbitrary-size canonical power dictionaries with the seven explicit
initial dictionaries `fd2Dict`–`cf0311Dict`. -/
theorem table4_canonPowerDict_eq_initial :
    fd2CanonPowerDict 6 = fd2Dict ∧
      fd3CanonPowerDict 6 = fd3Dict ∧
      sd2CanonPowerDict 6 = sd2Dict ∧
      brb2CanonPowerDict 5 = brb2Dict ∧
      brb3CanonPowerDict 4 = brb3Dict ∧
      wal21CanonPowerDict 5 = wal21Dict ∧
      cf0311CanonPowerDict 6 = cf0311Dict := by
  rcases table4_dictionaries_verified with
    ⟨⟨hfd2w, hfd2d⟩, ⟨hfd3w, hfd3d⟩, ⟨hsd2w, hsd2d⟩, ⟨hbrb2w, hbrb2d⟩, ⟨hbrb3w, hbrb3d⟩,
      ⟨_, _, hwal21d⟩, ⟨_, _, hcf0311d⟩⟩
  have hr4 : List.range 4 = [0, 1, 2, 3] := by decide +kernel
  have hr5 : List.range 5 = [0, 1, 2, 3, 4] := by decide +kernel
  have hr6 : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fd2CanonPowerDict_def]
    refine canonPowerDict_eq_of_tail_eq (by decide +kernel) _ _ _ 0 6 (by rw [fd2Dict_def]; rfl)
      (by rw [hr6]; exact hfd2w) ?_
    rw [hr6, hfd2d]
    exact List.map_congr_left fun i _ ↦ phiBaseBDigit_def 2 i
  · rw [fd3CanonPowerDict_def]
    refine canonPowerDict_eq_of_tail_eq (by decide +kernel) _ _ _ 0 6 (by rw [fd3Dict_def]; rfl)
      (by rw [hr6]; exact hfd3w) ?_
    rw [hr6, hfd3d]
    exact List.map_congr_left fun i _ ↦ phiBaseBDigit_def 3 i
  · rw [sd2CanonPowerDict_def]
    exact canonPowerDict_eq_of_tail_eq (by decide +kernel) _ _ _ 0 6 (by rw [sd2Dict_def]; rfl)
      (by rw [hr6]; exact hsd2w) (by rw [hr6]; exact hsd2d)
  · rw [brb2CanonPowerDict_def]
    exact canonPowerDict_eq_of_tail_eq (by decide +kernel) _ _ _ 0 5 (by rw [brb2Dict_def]; rfl)
      (by rw [hr5]; exact hbrb2w) (by rw [hr5]; exact hbrb2d)
  · rw [brb3CanonPowerDict_def]
    exact canonPowerDict_eq_of_tail_eq (by decide +kernel) _ _ _ 0 4 (by rw [brb3Dict_def]; rfl)
      (by rw [hr4]; exact hbrb3w) (by rw [hr4]; exact hbrb3d)
  · rw [wal21CanonPowerDict_def]
    exact canonPowerDict_eq_of_tail_eq (by decide +kernel) _ _ _ 0 5 (by rw [wal21Dict_def]; rfl)
      (by rw [wal21Dict_def]; decide) (by rw [hr5]; exact hwal21d)
  · rw [cf0311CanonPowerDict_def]
    exact canonPowerDict_eq_of_tail_eq (by decide +kernel) _ _ _ 0 6 (by rw [cf0311Dict_def]; rfl)
      (by rw [cf0311Dict_def]; decide) (by rw [hr6]; exact hcf0311d)

/-- Summary theorem recalling full-function Myhill–Nerode minimality (`PartialDFAO.IsMinimal`,
Section 5 lines 681–683) of all seven Table 4 Walnut automata (`fd2PartialDFAO`, `fd3PartialDFAO`,
`sd2DFAO`, `brb2DFAO`, `brb3DFAO`, `wal21DFAO`, `cf0311DFAO`). Incomplete-dictionary SAT-encoding
minimality (`IsMinimalMetallicDFAO` / `IsMinimalOstrowskiBaseDFAO`) is proved separately in
`Papers.arxiv_2405_02727.Table4Minimality`. -/
theorem table4_automata_isMinimal :
    fd2PartialDFAO.IsMinimal ∧ fd3PartialDFAO.IsMinimal ∧ sd2DFAO.IsMinimal ∧
      brb2DFAO.IsMinimal ∧ brb3DFAO.IsMinimal ∧ wal21DFAO.IsMinimal ∧
      cf0311DFAO.IsMinimal :=
  ⟨fd2PartialDFAO_isMinimal, fd3PartialDFAO_isMinimal, sd2DFAO_isMinimal,
    brb2DFAO_isMinimal, brb3DFAO_isMinimal, wal21DFAO_isMinimal, cf0311DFAO_isMinimal⟩


end Papers.arxiv_2405_02727
