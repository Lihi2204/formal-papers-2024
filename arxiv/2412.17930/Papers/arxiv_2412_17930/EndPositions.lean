module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Runs in Paperfolding
   Sequences", arXiv:2412.17930, https://arxiv.org/abs/2412.17930, DOI:
   https://doi.org/10.1017/S0004972725100440. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.InfiniteRun
public import PaperLib.Combinatorics.Words.Smirnov
public import Papers.arxiv_2412_17930.Runs

/-!
# Run Ending Positions and Run-Length Bounds for Paperfolding Sequences

Establishes the dyadic recurrence laws for finite and infinite paperfolding sequences, the exact
formula relating run ending positions `E_{\bf f}[n]` to the associated paperfolding sequence
`P_{\bf g}[n]`, the run-length difference formula over the `0`-augmented sequence `augPf`, the
prefix-preserving extension `extendUnfolding` from finite unfolding lists to infinite unfolding
sequences, the `{1, 2, 3}` bound on all paperfolding run lengths, and canonical carrier bridges
to `List.runLengths` and `InfiniteWord` runs (`arXiv:2412.17930`,
`arxiv2.tex`, Sections 2–3):

1. **Dyadic recurrences**: odd-index alternation (`pfAt_two_mul_add_one`,
   `infPfWord_two_mul_add_one`), even-index shift (`pfAt_two_mul`, `infPfWord_two_mul`),
   reflection (`infPfWord_two_pow_add`), and `2`-adic periodicity (`infPfWord_two_pow_mul_add`,
   `infPfWord_add_two_pow_succ`, `infPfWord_add_three_mul_two_pow_succ`,
   `infPfWord_three_mul_two_pow`).
2. **Run ending position formula**: error terms `pfEndEps` and `infPfEndEps`, the finite formula
   `pfRunEndAt_add_eps_eq_two_mul` for `2 ≤ |{\bf f}|` and `1 ≤ n < 2 ^ (|{\bf f}| - 1)`, the
   literal-bound counterexamples `not_pfRunEndAt_add_eps_literal_bound` and
   `not_one_lt_two_pow_zero`, and the infinite formula `infPfRunEnd_add_eps_eq_two_mul` for all
   `n ≥ 1`.
3. **Augmented paperfolding sequence and finite-to-infinite extension**: `augPf`, explicit formulas
   for `infPfRunStart` (`IsUnfoldingSeq.infPfRunStart_eq`) and `2 * infPfRunLen`
   (`IsUnfoldingSeq.two_mul_infPfRunLen`), characterizations of run lengths `1, 2, 3`, and
   `extendUnfolding` proving that all `2 ^ (|{\bf f}| - 1)` finite runs, starts, and ends agree
   with `extendUnfolding f` when `2 ≤ |{\bf f}|`.
4. **Run-length set `{1, 2, 3}`**: every run length in any finite or infinite paperfolding
   sequence lies in `{1, 2, 3}` (`IsUnfoldingList.mem_pfRuns_one_two_three`,
   `IsUnfoldingList.pfRunLenAt_mem_one_two_three`,
   `IsUnfoldingSeq.infPfRunLen_mem_one_two_three`).
5. **Canonical run-carrier bridges**: identifies `runLengths` and `pfRuns` with
   `List.runLengths` (`runLengths_eq_list_runLengths`, `pfRuns_eq_runLengths`), proves
   `InfiniteWord.HasFiniteRuns (infPfWord f)` (`IsUnfoldingSeq.hasFiniteRuns_infPfWord`), and
   identifies `infPfRunEnd`, `infPfRunStart`, and `infPfRunLen` with `InfiniteWord.runEnd`,
   `InfiniteWord.runStart`, and `InfiniteWord.runLength` (`IsUnfoldingSeq.infPfRunEnd_eq_runEnd`,
   `IsUnfoldingSeq.infPfRunStart_eq_runStart`, `IsUnfoldingSeq.infPfRunLen_eq_runLength`).

## Main declarations

- `pfAt_two_mul_add_one`, `pfAt_two_mul`, `infPfWord_two_mul_add_one`, `infPfWord_two_mul`,
  `infPfWord_two_pow_mul_add`, `infPfWord_three_mul_two_pow`.
- `pfEndEps`, `infPfEndEps`, `pfRunEndAt_add_eps_eq_two_mul`,
  `not_pfRunEndAt_add_eps_literal_bound`, `not_one_lt_two_pow_zero`,
  `infPfRunEnd_add_eps_eq_two_mul`.
- `augPf`, `IsUnfoldingSeq.infPfRunStart_eq`, `IsUnfoldingSeq.two_mul_infPfRunLen`,
  `IsUnfoldingSeq.infPfRunLen_eq_one_iff`, `IsUnfoldingSeq.infPfRunLen_eq_two_iff`,
  `IsUnfoldingSeq.infPfRunLen_eq_three_iff`.
- `extendUnfolding`, `IsUnfoldingList.pfRunLenAt_eq_infPfRunLen_extendUnfolding`,
  `IsUnfoldingList.pfRunStartAt_eq_infPfRunStart_extendUnfolding`,
  `IsUnfoldingList.pfRunEndAt_eq_infPfRunEnd_extendUnfolding`,
  `IsUnfoldingList.pfRuns_eq_ofFn_infPfRunLen`.
- `IsUnfoldingList.mem_pfRuns_one_two_three`, `IsUnfoldingList.pfRunLenAt_mem_one_two_three`,
  `IsUnfoldingSeq.infPfRunLen_mem_one_two_three`.
- `runLengths_eq_list_runLengths`, `pfRuns_eq_runLengths`,
  `IsUnfoldingSeq.hasFiniteRuns_infPfWord`, `IsUnfoldingSeq.infPfRunEnd_eq_runEnd`,
  `IsUnfoldingSeq.infPfRunStart_eq_runStart`, `IsUnfoldingSeq.infPfRunLen_eq_runLength`.

## Source correspondence

Corresponds to `arxiv2.tex` (`arXiv:2412.17930v2`):
- Section 2 (`\label{2n}`, `arxiv2.tex:394-422`): `pfEndEps`, `infPfEndEps`,
  `pfRunEndAt_add_eps_eq_two_mul`, `infPfRunEnd_add_eps_eq_two_mul`.
- Section 3 (`\label{prop4}`, `arxiv2.tex:454-467`):
  `IsUnfoldingList.mem_pfRuns_one_two_three`,
  `IsUnfoldingList.pfRunLenAt_mem_one_two_three`,
  `IsUnfoldingSeq.infPfRunLen_mem_one_two_three`.

## Formalization Notes

- At `arxiv2.tex:412`, the finite statement prints the index range
  `1 ≤ n < 2 ^ (n - 1)` in place of `1 ≤ n < 2 ^ (|{\bf f}| - 1)` (the bound checked by the
  accompanying Walnut query `$lnk(g,y) & n<=y` with
  `y = 2 ^ |{\bf g}| - 1 = 2 ^ (|{\bf f}| - 1) - 1`
  at `arxiv2.tex:432-433`). Literally, `1 < 2 ^ (1 - 1)` is false at `n = 1`
  (`not_one_lt_two_pow_zero`), while for `{\bf f} = [1, 1, 1]` at `n = 4` (or `{\bf f} = [1, 1]`
  at `n = 3`), `1 ≤ n < 2 ^ (n - 1)` holds even though `|P_{\bf g}| = 2 ^ (|{\bf f}| - 1) - 1 < n`
  (`not_pfRunEndAt_add_eps_literal_bound`). The intended bound `1 ≤ n < 2 ^ (f.length - 1)` is
  established in `pfRunEndAt_add_eps_eq_two_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2412_17930

section PrivateHelpers

private lemma list_reverse_induction {α : Type*} {P : List α → Prop} (h0 : P [])
    (hsnoc : ∀ g a, P g → P (g ++ [a])) (f : List α) : P f := by
  have hrev : ∀ r : List α, P r.reverse := fun r ↦ by
    induction r with
    | nil => simpa using h0
    | cons a g ih =>
      rw [List.reverse_cons]
      exact hsnoc g.reverse a ih
  simpa using hrev f.reverse

private lemma list_getElem_congr {α : Type*} {l₁ l₂ : List α} {i j : ℕ}
    (hl : l₁ = l₂) (hij : i = j) (h1 : i < l₁.length) (h2 : j < l₂.length) :
    l₁[i]'h1 = l₂[j]'h2 := by
  subst hl hij; rfl

private lemma neg_one_pow_mul_eq_ite (k : ℕ) (x : ℤ) :
    (-1 : ℤ) ^ k * x = if k % 2 = 0 then x else -x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, Int.mul_neg_one, Int.neg_mul, ih]
    split_ifs <;> omega

end PrivateHelpers

section DyadicRecurrences

/-- At odd `1`-indexed positions `2 * k + 1 < 2 ^ |f|`, `pfAt f (2 * k + 1)` alternates between
`f[0]` (`k` even) and `-f[0]` (`k` odd). -/
theorem pfAt_two_mul_add_one_mod {f : List ℤ} (hf : f ≠ []) {k : ℕ}
    (hk : 2 * k + 1 < 2 ^ f.length) :
    pfAt f (2 * k + 1) =
      if k % 2 = 0 then f[0]'(List.length_pos_of_ne_nil hf)
      else -(f[0]'(List.length_pos_of_ne_nil hf)) := by
  refine list_reverse_induction
    (P := fun l ↦ ∀ (hl : l ≠ []) {m : ℕ}, 2 * m + 1 < 2 ^ l.length →
      pfAt l (2 * m + 1) =
        if m % 2 = 0 then l[0]'(List.length_pos_of_ne_nil hl)
        else -(l[0]'(List.length_pos_of_ne_nil hl)))
    ?_ ?_ f hf hk
  · intro hl
    exact (hl rfl).elim
  · intro g a ih hga_ne m hm
    by_cases hg : g = []
    · subst hg
      have hm0 : m = 0 := by
        simp only [List.nil_append, List.length_singleton, Nat.pow_one] at hm
        omega
      subst hm0
      simpa using pfAt_one (List.cons_ne_nil a [])
    · have hg_pos : 0 < g.length := List.length_pos_of_ne_nil hg
      have hpow_g : 2 ^ g.length = 2 * 2 ^ (g.length - 1) := by
        conv_lhs => rw [show g.length = (g.length - 1) + 1 by omega, Nat.pow_succ']
      have hpow_ga : 2 ^ (g ++ [a]).length = 2 * 2 ^ g.length := by
        rw [List.length_append, List.length_singleton, Nat.pow_succ']
      have hhead : (g ++ [a])[0]'(by simp) = g[0]'hg_pos :=
        List.getElem_append_left hg_pos
      rw [hhead]
      by_cases hlt : 2 * m + 1 < 2 ^ g.length
      · rw [pfAt_append_singleton_lt a (by omega) hlt]
        exact ih hg hlt
      · have hgt : 2 ^ g.length < 2 * m + 1 := by omega
        set j := 2 * m + 1 - 2 ^ g.length
        have hj1 : 1 ≤ j := by omega
        have hj2 : j < 2 ^ g.length := by omega
        have heq_idx : 2 * m + 1 = 2 ^ g.length + j := by omega
        set m' := 2 ^ g.length - 1 - m
        have hrefl : 2 ^ g.length - j = 2 * m' + 1 := by omega
        have hm'_lt : 2 * m' + 1 < 2 ^ g.length := by omega
        rw [heq_idx, pfAt_append_singleton_gt a hj1 hj2, hrefl, ih hg hm'_lt]
        split_ifs <;> omega

/-- At odd `1`-indexed positions `2 * k + 1 < 2 ^ |f|`, `pfAt f (2 * k + 1)` equals
`(-1) ^ k * f[0]`. -/
theorem pfAt_two_mul_add_one {f : List ℤ} (hf : f ≠ []) {k : ℕ}
    (hk : 2 * k + 1 < 2 ^ f.length) :
    pfAt f (2 * k + 1) = (-1 : ℤ) ^ k * f[0]'(List.length_pos_of_ne_nil hf) := by
  rw [pfAt_two_mul_add_one_mod hf hk, neg_one_pow_mul_eq_ite]

/-- Doubling the index in `pfAt (a :: g)` drops the leading instruction `a`: for `1 ≤ k` and
`2 * k < 2 ^ |(a :: g)|`, `pfAt (a :: g) (2 * k) = pfAt g k`. -/
theorem pfAt_two_mul {a : ℤ} {g : List ℤ} {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : 2 * k < 2 ^ (a :: g).length) :
    pfAt (a :: g) (2 * k) = pfAt g k := by
  refine list_reverse_induction
    (P := fun l ↦ ∀ {m : ℕ}, 1 ≤ m → 2 * m < 2 ^ (a :: l).length →
      pfAt (a :: l) (2 * m) = pfAt l m)
    ?_ ?_ g hk1 hk2
  · intro m hm1 hm2
    simp only [List.length_singleton, Nat.pow_one] at hm2
    omega
  · intro h b ih m hm1 hm2
    have hcons_app : a :: (h ++ [b]) = (a :: h) ++ [b] := rfl
    have hpow_ah : 2 ^ (a :: h).length = 2 * 2 ^ h.length := by
      rw [List.length_cons, Nat.pow_succ']
    have hm_bound : m < 2 * 2 ^ h.length := by
      rw [hcons_app, List.length_append, List.length_singleton, Nat.pow_succ', hpow_ah] at hm2
      omega
    rcases lt_trichotomy m (2 ^ h.length) with hlt | rfl | hgt
    · rw [hcons_app, pfAt_append_singleton_lt b (by omega) (by omega),
        pfAt_append_singleton_lt b hm1 hlt]
      exact ih hm1 (by omega)
    · rw [hcons_app, ← hpow_ah, pfAt_append_singleton_mid (a :: h) b,
        pfAt_append_singleton_mid h b]
    · set j := m - 2 ^ h.length
      have hj1 : 1 ≤ j := by omega
      have hj2 : j < 2 ^ h.length := by omega
      have hm_eq : m = 2 ^ h.length + j := by omega
      have h2m_eq : 2 * m = 2 ^ (a :: h).length + 2 * j := by omega
      have hsub_eq : 2 ^ (a :: h).length - 2 * j = 2 * (2 ^ h.length - j) := by omega
      rw [hcons_app, h2m_eq, pfAt_append_singleton_gt b (by omega) (by omega),
        hm_eq, pfAt_append_singleton_gt b hj1 hj2, hsub_eq,
        ih (by omega) (by omega)]

/-- Odd-indexed entries of `infPfWord f` satisfy `infPfWord f (2 * k + 1) = (-1) ^ k * f 0`. -/
theorem infPfWord_two_mul_add_one (f : ℕ → ℤ) (k : ℕ) :
    infPfWord f (2 * k + 1) = (-1 : ℤ) ^ k * f 0 := by
  have hlt : 2 * k + 1 < 2 ^ (2 * k + 1) := Nat.lt_two_pow_self
  have hne : seqPrefix f (2 * k + 1) ≠ [] :=
    List.ne_nil_of_length_pos (by rw [length_seqPrefix]; omega)
  rw [infPfWord_eq_pfAt f (by omega) hlt,
    pfAt_two_mul_add_one hne (by rw [length_seqPrefix]; exact hlt), getElem_seqPrefix]

/-- Parity-conditional form of `infPfWord_two_mul_add_one`: `infPfWord f (2 * k + 1)` equals
`f 0` for even `k` and `-f 0` for odd `k`. -/
theorem infPfWord_two_mul_add_one_mod (f : ℕ → ℤ) (k : ℕ) :
    infPfWord f (2 * k + 1) = if k % 2 = 0 then f 0 else -f 0 := by
  rw [infPfWord_two_mul_add_one, neg_one_pow_mul_eq_ite]

/-- Even-indexed entries of `infPfWord f` satisfy the shift recurrence
`infPfWord f (2 * k) = infPfWord (fun i ↦ f (i + 1)) k` for `1 ≤ k`. -/
theorem infPfWord_two_mul (f : ℕ → ℤ) {k : ℕ} (hk : 1 ≤ k) :
    infPfWord f (2 * k) = infPfWord (fun i ↦ f (i + 1)) k := by
  have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
  have h2k_lt : 2 * k < 2 ^ (k + 1) := by rw [Nat.pow_succ']; omega
  rw [infPfWord_eq_pfAt f (by omega) h2k_lt, seqPrefix_cons,
    pfAt_two_mul hk (by simpa using h2k_lt),
    ← infPfWord_eq_pfAt (fun i ↦ f (i + 1)) hk hk_lt]

/-- Consecutive odd positions in `infPfWord f` have opposite signs:
`infPfWord f (2 * k + 3) = -infPfWord f (2 * k + 1)`. -/
theorem infPfWord_odd_step_two (f : ℕ → ℤ) (k : ℕ) :
    infPfWord f (2 * k + 3) = -infPfWord f (2 * k + 1) := by
  rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega, infPfWord_two_mul_add_one_mod,
    infPfWord_two_mul_add_one_mod]
  split_ifs <;> omega

/-- Reflection symmetry of `infPfWord f` across `2 ^ k`: for `1 ≤ j < 2 ^ k`,
`infPfWord f (2 ^ k + j) = -infPfWord f (2 ^ k - j)`. -/
theorem infPfWord_two_pow_add (f : ℕ → ℤ) {k j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < 2 ^ k) :
    infPfWord f (2 ^ k + j) = -infPfWord f (2 ^ k - j) := by
  have hlt : 2 ^ k + j < 2 ^ (k + 1) := by rw [Nat.pow_succ']; omega
  have hgt := pfAt_append_singleton_gt (g := seqPrefix f k) (f k) hj1 (by simpa using hj2)
  rw [length_seqPrefix] at hgt
  rw [infPfWord_eq_pfAt f (by omega) hlt, seqPrefix_succ, hgt,
    ← infPfWord_eq_pfAt f (by omega) (by omega)]

/-- `2`-adic periodicity of `infPfWord f`: for `1 ≤ j < 2 ^ m` and every `q : ℕ`,
`infPfWord f (q * 2 ^ (m + 1) + j) = infPfWord f j`. -/
theorem infPfWord_two_pow_mul_add (f : ℕ → ℤ) (q : ℕ) {m j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j < 2 ^ m) :
    infPfWord f (q * 2 ^ (m + 1) + j) = infPfWord f j := by
  induction m generalizing f j with
  | zero => simp only [Nat.pow_zero] at hj2; omega
  | succ m ih =>
    rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod
    · set r := j / 2
      have hj_eq : j = 2 * r := by omega
      have hr1 : 1 ≤ r := by omega
      have hr2 : r < 2 ^ m := by rw [Nat.pow_succ'] at hj2; omega
      have hmul : q * 2 ^ (m + 2) + 2 * r = 2 * (q * 2 ^ (m + 1) + r) := by
        rw [show m + 2 = (m + 1) + 1 by omega, Nat.pow_succ', ← Nat.mul_assoc,
          Nat.mul_comm q 2, Nat.mul_assoc, ← Nat.mul_add]
      rw [hj_eq, hmul, infPfWord_two_mul f (by omega), infPfWord_two_mul f hr1,
        ih (fun i ↦ f (i + 1)) hr1 hr2]
    · set r := j / 2
      have hj_eq : j = 2 * r + 1 := by omega
      have hmul : q * 2 ^ (m + 2) + (2 * r + 1) = 2 * (2 * (q * 2 ^ m) + r) + 1 := by
        have h1 : q * 2 ^ (m + 2) = 4 * (q * 2 ^ m) := by
          rw [Nat.pow_add, show 2 ^ 2 = 4 from rfl, ← Nat.mul_assoc,
            Nat.mul_comm (q * 2 ^ m) 4]
        omega
      rw [hj_eq, hmul, infPfWord_two_mul_add_one_mod, infPfWord_two_mul_add_one_mod]
      split_ifs <;> omega

/-- Translation of `infPfWord f` by `2 ^ (m + 1)` preserves values at `1 ≤ j < 2 ^ m`. -/
theorem infPfWord_add_two_pow_succ (f : ℕ → ℤ) {m j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j < 2 ^ m) :
    infPfWord f (2 ^ (m + 1) + j) = infPfWord f j := by
  simpa using infPfWord_two_pow_mul_add f 1 hj1 hj2

/-- Translation of `infPfWord f` by `3 * 2 ^ (m + 1)` preserves values at `1 ≤ j < 2 ^ m`. -/
theorem infPfWord_add_three_mul_two_pow_succ (f : ℕ → ℤ) {m j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j < 2 ^ m) :
    infPfWord f (3 * 2 ^ (m + 1) + j) = infPfWord f j := by
  simpa using infPfWord_two_pow_mul_add f 3 hj1 hj2

/-- At indices `3 * 2 ^ k`, `infPfWord f (3 * 2 ^ k) = -infPfWord f (2 ^ k)` for all `k : ℕ`. -/
theorem infPfWord_three_mul_two_pow (f : ℕ → ℤ) (k : ℕ) :
    infPfWord f (3 * 2 ^ k) = -infPfWord f (2 ^ k) := by
  induction k generalizing f with
  | zero => simpa using infPfWord_odd_step_two f 0
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [Nat.pow_succ', show 3 * (2 * 2 ^ k) = 2 * (3 * 2 ^ k) by omega,
      infPfWord_two_mul f (by omega), infPfWord_two_mul f h1, ih]

end DyadicRecurrences

section EndingPositionFormula

/-- Binary offset `\epsilon_n \in \{0, 1\}` for finite run ending positions, equal to `0` when
`pfAt g n = 1` and `1` otherwise. -/
def pfEndEps (g : List ℤ) (n : ℕ) : ℕ :=
  if pfAt g n = 1 then 0 else 1

lemma pfEndEps_def (g : List ℤ) (n : ℕ) :
    pfEndEps g n = if pfAt g n = 1 then 0 else 1 := rfl

@[simp, grind =] lemma pfEndEps_eq_zero_of_eq_one {g : List ℤ} {n : ℕ} (h : pfAt g n = 1) :
    pfEndEps g n = 0 := by
  simp [pfEndEps_def, h]

@[simp, grind =] lemma pfEndEps_eq_one_of_eq_neg_one {g : List ℤ} {n : ℕ} (h : pfAt g n = -1) :
    pfEndEps g n = 1 := by
  simp [pfEndEps_def, h]

@[simp] lemma pfEndEps_le_one (g : List ℤ) (n : ℕ) : pfEndEps g n ≤ 1 := by
  rw [pfEndEps_def]
  split_ifs <;> omega

/-- Binary offset `\epsilon_n \in \{0, 1\}` for infinite run ending positions, equal to `0` when
`infPfWord g n = 1` and `1` otherwise. -/
def infPfEndEps (g : ℕ → ℤ) (n : ℕ) : ℕ :=
  if infPfWord g n = 1 then 0 else 1

lemma infPfEndEps_def (g : ℕ → ℤ) (n : ℕ) :
    infPfEndEps g n = if infPfWord g n = 1 then 0 else 1 := rfl

@[simp, grind =] lemma infPfEndEps_eq_zero_of_eq_one {g : ℕ → ℤ} {n : ℕ}
    (h : infPfWord g n = 1) :
    infPfEndEps g n = 0 := by
  simp [infPfEndEps_def, h]

@[simp, grind =] lemma infPfEndEps_eq_one_of_eq_neg_one {g : ℕ → ℤ} {n : ℕ}
    (h : infPfWord g n = -1) :
    infPfEndEps g n = 1 := by
  simp [infPfEndEps_def, h]

@[simp] lemma infPfEndEps_le_one (g : ℕ → ℤ) (n : ℕ) : infPfEndEps g n ≤ 1 := by
  rw [infPfEndEps_def]
  split_ifs <;> omega

lemma infPfEndEps_eq_pfEndEps (g : ℕ → ℤ) {m n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < 2 ^ m) :
    infPfEndEps g n = pfEndEps (seqPrefix g m) n := by
  rw [infPfEndEps_def, pfEndEps_def, infPfWord_eq_pfAt g hn1 hn2]

/-- Appending an unfolding symbol `a` to a list `h` of length `≥ 2` appends `-h[0] * a` to
`assocList h`. -/
lemma assocList_append_singleton {h : List ℤ} (hh : 2 ≤ h.length) (a : ℤ) :
    assocList (h ++ [a]) = assocList h ++ [-(h[0]'(by omega)) * a] := by
  rcases h with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp at hh
  · simp at hh
  · simp [assocList_def]

/-- For every finite unfolding instruction list `f` of length `≥ 2` and every run index
`1 ≤ n < 2 ^ (|f| - 1)`, the `n`-th run ending position satisfies
`pfRunEndAt f n + pfEndEps (assocList f) n = 2 * n`. -/
theorem pfRunEndAt_add_eps_eq_two_mul {f : List ℤ} (hf : IsUnfoldingList f)
    (hf2 : 2 ≤ f.length) {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < 2 ^ (f.length - 1)) :
    pfRunEndAt f n + pfEndEps (assocList f) n = 2 * n := by
  refine list_reverse_induction
    (P := fun l ↦ IsUnfoldingList l → 2 ≤ l.length → ∀ {m : ℕ},
      1 ≤ m → m < 2 ^ (l.length - 1) →
      pfRunEndAt l m + pfEndEps (assocList l) m = 2 * m)
    ?_ ?_ f hf hf2 hn1 hn2
  · intro _ hl2
    simp at hl2
  · intro h a ih hha hha2 m hm1 hm2
    rw [isUnfoldingList_append, isUnfoldingList_cons] at hha
    rcases hha with ⟨hh, ⟨ha, _⟩⟩
    by_cases hh2 : 2 ≤ h.length
    · have hh_ne : h ≠ [] := List.ne_nil_of_length_pos (by omega)
      set M := 2 ^ (h.length - 1)
      have hM_pos : 1 ≤ M := Nat.one_le_two_pow
      have hlen_runs_h : (pfRuns h).length = M := length_pfRuns hh hh_ne
      have hlen_runs_ha : (pfRuns (h ++ [a])).length = 2 * M := by
        rw [length_pfRuns (isUnfoldingList_append.mpr ⟨hh, isUnfoldingList_cons.mpr ⟨ha,
          isUnfoldingList_nil⟩⟩) (by simp), List.length_append, List.length_singleton,
          show h.length + 1 - 1 = (h.length - 1) + 1 by omega, Nat.pow_succ']
      have hm_lt_2M : m < 2 * M := by
        simpa [List.length_append, List.length_singleton,
          show h.length + 1 - 1 = (h.length - 1) + 1 by omega, Nat.pow_succ', M] using hm2
      set u := (pfRuns h).dropLast
      set k := (pfRuns h).getLast (pfRuns_ne_nil hh_ne)
      have hu_len : u.length = M - 1 := by rw [List.length_dropLast, hlen_runs_h]
      have hruns_h_eq : pfRuns h = u ++ [k] := (List.dropLast_append_getLast _).symm
      have hsum_h : u.sum + k = 2 * M - 1 := by
        have hs := sum_pfRuns h
        rw [hruns_h_eq, List.sum_append, List.sum_singleton,
          show h.length = (h.length - 1) + 1 by omega, Nat.pow_succ'] at hs
        exact hs
      have hruns_ha : pfRuns (h ++ [a]) =
          if a = h[0]'(by omega) then u ++ [k, k + 1] ++ u.reverse
          else u ++ [k + 1, k] ++ u.reverse :=
        pfRuns_append_singleton_of_ge_two hh hh2 ha
      have hassoc_eq : assocList (h ++ [a]) = assocList h ++ [-(h[0]'(by omega)) * a] :=
        assocList_append_singleton hh2 a
      have hpow_assoc : 2 ^ (assocList h).length = M := by rw [length_assocList]
      have hEnd_ha : ∀ {idx : ℕ}, 1 ≤ idx → idx ≤ 2 * M →
          pfRunEndAt (h ++ [a]) idx = ((pfRuns (h ++ [a])).take idx).sum := by
        intro idx h1 h2
        rw [pfRunEndAt_eq_getElem h1 (by rw [hlen_runs_ha]; exact h2), getElem_pfRunEnds,
          show idx - 1 + 1 = idx by omega]
      have hEnd_h : ∀ {idx : ℕ}, 1 ≤ idx → idx ≤ M →
          pfRunEndAt h idx = ((pfRuns h).take idx).sum := by
        intro idx h1 h2
        rw [pfRunEndAt_eq_getElem h1 (by rw [hlen_runs_h]; exact h2), getElem_pfRunEnds,
          show idx - 1 + 1 = idx by omega]
      rcases lt_trichotomy m M with hlt | rfl | hgt
      · have hm_le_u : m ≤ u.length := by omega
        have htake_ha : (pfRuns (h ++ [a])).take m = u.take m := by
          rw [hruns_ha]
          split_ifs <;> rw [List.append_assoc, List.take_append_of_le_length hm_le_u]
        have htake_h : (pfRuns h).take m = u.take m := by
          rw [hruns_h_eq, List.take_append_of_le_length hm_le_u]
        have heps_eq : pfEndEps (assocList (h ++ [a])) m = pfEndEps (assocList h) m := by
          rw [pfEndEps_def, pfEndEps_def, hassoc_eq,
            pfAt_append_singleton_lt _ hm1 (by rw [hpow_assoc]; exact hlt)]
        rw [hEnd_ha hm1 (by omega), htake_ha, ← htake_h, ← hEnd_h hm1 (by omega), heps_eq]
        exact ih hh hh2 hm1 hlt
      · have hh0 : h[0]'(by omega) = 1 ∨ h[0]'(by omega) = -1 := hh.getElem (by omega)
        have hM_eq_u : M = u.length + 1 := by omega
        have hmid : pfAt (assocList (h ++ [a])) M = -(h[0]'(by omega)) * a := by
          rw [hassoc_eq, ← hpow_assoc, pfAt_append_singleton_mid]
        rw [hEnd_ha hM_pos (by omega), pfEndEps_def, hmid, hruns_ha]
        by_cases hah0 : a = h[0]'(by omega)
        · have hmul_neg : -(h[0]'(by omega)) * a = -1 := by
            rw [hah0]; rcases hh0 with h0 | h0 <;> simp [h0]
          have htk : (u ++ [k, k + 1] ++ u.reverse).take M = u ++ [k] := by
            rw [hM_eq_u, List.append_assoc, show [k, k + 1] ++ u.reverse =
              [k] ++ ([k + 1] ++ u.reverse) from rfl, ← List.append_assoc,
              List.take_left' (by simp)]
          rw [hmul_neg]
          simp only [hah0, ↓reduceIte, htk, List.sum_append, List.sum_singleton]
          have hite_neg : (if (-1 : ℤ) = 1 then 0 else 1) = 1 := rfl
          rw [hite_neg]
          omega
        · have hmul_pos : -(h[0]'(by omega)) * a = 1 := by
            rcases ha with rfl | rfl <;> rcases hh0 with h0 | h0 <;> omega
          have htk : (u ++ [k + 1, k] ++ u.reverse).take M = u ++ [k + 1] := by
            rw [hM_eq_u, List.append_assoc, show [k + 1, k] ++ u.reverse =
              [k + 1] ++ ([k] ++ u.reverse) from rfl, ← List.append_assoc,
              List.take_left' (by simp)]
          rw [hmul_pos]
          simp only [hah0, ↓reduceIte, htk, List.sum_append, List.sum_singleton]
          omega
      · set j := m - M
        have hj1 : 1 ≤ j := by omega
        have hj2 : j < M := by omega
        have hm_eq : m = M + j := by omega
        have htot : ((pfRuns (h ++ [a])).take (M + j)).sum +
            ((pfRuns (h ++ [a])).drop (M + j)).sum = 4 * M - 1 := by
          rw [← List.sum_append, List.take_append_drop, sum_pfRuns,
            List.length_append, List.length_singleton,
            show h.length + 1 = (h.length - 1) + 2 by omega, Nat.pow_add,
            show (2 : ℕ) ^ 2 = 4 from rfl]
          omega
        have hdrop_sum : ((pfRuns (h ++ [a])).drop (M + j)).sum = pfRunEndAt h (M - j) := by
          have hdrop_pair : ∀ x y : ℕ,
              (u ++ [x, y] ++ u.reverse).drop (M + j) = u.reverse.drop (j - 1) := fun x y ↦ by
            have hlen_uxy : (u ++ [x, y]).length = M + 1 := by
              rw [List.length_append, List.length_cons, List.length_singleton, hu_len]
              omega
            rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hlen_uxy,
              show M + j - (M + 1) = j - 1 by omega]
          have hdrop_eq : (pfRuns (h ++ [a])).drop (M + j) = u.reverse.drop (j - 1) := by
            rw [hruns_ha]
            split_ifs <;> exact hdrop_pair _ _
          have hrev_drop : u.reverse.drop (j - 1) = (u.take (M - j)).reverse := by
            rw [List.drop_reverse, show u.length - (j - 1) = M - j by omega]
          have htake_h : (pfRuns h).take (M - j) = u.take (M - j) := by
            rw [hruns_h_eq, List.take_append_of_le_length (by omega)]
          rw [hdrop_eq, hrev_drop, List.sum_reverse, ← htake_h,
            ← hEnd_h (by omega) (by omega)]
        have hEnd_symm : pfRunEndAt (h ++ [a]) (M + j) + pfRunEndAt h (M - j) = 4 * M - 1 := by
          rw [hEnd_ha (by omega) (by omega), ← hdrop_sum]
          exact htot
        have heps_symm :
            pfEndEps (assocList (h ++ [a])) (M + j) + pfEndEps (assocList h) (M - j) = 1 := by
          have hgt_at : pfAt (assocList (h ++ [a])) (M + j) = -pfAt (assocList h) (M - j) := by
            rw [hassoc_eq, ← hpow_assoc]
            exact pfAt_append_singleton_gt _ hj1 (by rw [hpow_assoc]; exact hj2)
          have hmem_at :
              pfAt (assocList h) (M - j) = 1 ∨ pfAt (assocList h) (M - j) = -1 :=
            hh.assocList.pfAt_mem (by omega) (by rw [hpow_assoc]; omega)
          rw [pfEndEps_def, pfEndEps_def, hgt_at]
          rcases hmem_at with hv | hv <;> simp [hv]
        have hih := ih hh hh2 (m := M - j) (by omega) (by omega)
        rw [hm_eq]
        omega
    · rcases h with _ | ⟨b, _ | _⟩
      · simp at hha2
      · simp only [List.singleton_append] at hha2 hm2 ⊢
        have hm_eq : m = 1 := by
          simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel] at hm2
          omega
        subst hm_eq
        have hb : b = 1 ∨ b = -1 := by simpa using hh
        rcases hb with rfl | rfl <;> rcases ha with rfl | rfl <;> decide
      · simp at hh2

/-- The literal bound `1 < 2 ^ (1 - 1)` is false at `n = 1`. -/
theorem not_one_lt_two_pow_zero : ¬ (1 < 2 ^ (1 - 1)) := by
  decide

/-- For `f = [1, 1]` and `n = 3`, `IsUnfoldingList f`, `2 ≤ f.length`, `1 ≤ n`, and the literal
bound `n < 2 ^ (n - 1)` all hold while `pfRunEndAt f n + pfEndEps (assocList f) n ≠ 2 * n`. -/
theorem not_pfRunEndAt_add_eps_literal_bound :
    IsUnfoldingList [1, 1] ∧ 2 ≤ ([1, 1] : List ℤ).length ∧
      1 ≤ 3 ∧ 3 < 2 ^ (3 - 1) ∧
      pfRunEndAt [1, 1] 3 + pfEndEps (assocList [1, 1]) 3 ≠ 2 * 3 := by
  decide

/-- For every infinite unfolding sequence `f` and every `n ≥ 1`, the `n`-th run ending position
satisfies `infPfRunEnd f n + infPfEndEps (assocSeq f) n = 2 * n`. -/
theorem infPfRunEnd_add_eps_eq_two_mul {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) {n : ℕ}
    (hn : 1 ≤ n) :
    infPfRunEnd f n + infPfEndEps (assocSeq f) n = 2 * n := by
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  have hE : infPfRunEnd f n = pfRunEndAt (seqPrefix f (n + 1)) n :=
    hf.infPfRunEnd_eq_pfRunEndAt (m := n + 1) hn (by simpa using hlt)
  have heps : infPfEndEps (assocSeq f) n = pfEndEps (assocList (seqPrefix f (n + 1))) n := by
    rw [infPfEndEps_eq_pfEndEps (assocSeq f) hn hlt, seqPrefix_assocSeq]
  rw [hE, heps]
  exact pfRunEndAt_add_eps_eq_two_mul (hf.isUnfoldingList_seqPrefix (n + 1))
    (by rw [length_seqPrefix]; omega) hn (by simpa using hlt)

end EndingPositionFormula

section AugmentedSequenceAndExtension

/-- The `0`-augmented paperfolding sequence equal to `1` at `n = 0` and `infPfWord g n` for
`n ≥ 1`. -/
def augPf (g : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 1 else infPfWord g n

lemma augPf_def (g : ℕ → ℤ) (n : ℕ) :
    augPf g n = if n = 0 then 1 else infPfWord g n := rfl

@[simp, grind =] lemma augPf_zero (g : ℕ → ℤ) : augPf g 0 = 1 := rfl

@[simp, grind =] lemma augPf_succ (g : ℕ → ℤ) (n : ℕ) :
    augPf g (n + 1) = infPfWord g (n + 1) := rfl

lemma augPf_of_one_le (g : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    augPf g n = infPfWord g n := by
  simp [augPf_def, show n ≠ 0 by omega]

lemma IsUnfoldingSeq.augPf_mem {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) (n : ℕ) :
    augPf g n = 1 ∨ augPf g n = -1 := by
  cases n with
  | zero => left; rfl
  | succ k =>
    rw [augPf_succ]
    exact hg.infPfWord_mem (Nat.le_add_left 1 k)

lemma IsUnfoldingSeq.augPf_ne_zero {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) (n : ℕ) :
    augPf g n ≠ 0 := by
  rcases hg.augPf_mem n with h | h <;> simp [h]

/-- Odd-indexed entries of `augPf g` satisfy `augPf g (2 * k + 1) = (-1) ^ k * g 0`. -/
theorem augPf_two_mul_add_one (g : ℕ → ℤ) (k : ℕ) :
    augPf g (2 * k + 1) = (-1 : ℤ) ^ k * g 0 :=
  infPfWord_two_mul_add_one g k

lemma augPf_two_mul_add_one_mod (g : ℕ → ℤ) (k : ℕ) :
    augPf g (2 * k + 1) = if k % 2 = 0 then g 0 else -g 0 :=
  infPfWord_two_mul_add_one_mod g k

/-- Positive even-indexed entries of `augPf g` satisfy
`augPf g (2 * k) = augPf (fun i ↦ g (i + 1)) k` for `1 ≤ k`. -/
theorem augPf_two_mul (g : ℕ → ℤ) {k : ℕ} (hk : 1 ≤ k) :
    augPf g (2 * k) = augPf (fun i ↦ g (i + 1)) k := by
  rw [augPf_of_one_le g (by omega), augPf_of_one_le _ hk, infPfWord_two_mul g hk]

/-- Consecutive odd positions in `augPf g` have opposite signs:
`augPf g (2 * k + 3) = -augPf g (2 * k + 1)`. -/
theorem augPf_odd_step_two (g : ℕ → ℤ) (k : ℕ) :
    augPf g (2 * k + 3) = -augPf g (2 * k + 1) :=
  infPfWord_odd_step_two g k

@[simp, grind =] lemma augPf_two_pow (g : ℕ → ℤ) (k : ℕ) :
    augPf g (2 ^ k) = g k := by
  rw [augPf_of_one_le g Nat.one_le_two_pow, infPfWord_two_pow]

lemma augPf_three_mul_two_pow (g : ℕ → ℤ) (k : ℕ) :
    augPf g (3 * 2 ^ k) = -augPf g (2 ^ k) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [augPf_of_one_le g (by omega), augPf_of_one_le g h1, infPfWord_three_mul_two_pow]

lemma augPf_two_pow_mul_add (g : ℕ → ℤ) (q : ℕ) {m j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < 2 ^ m) :
    augPf g (q * 2 ^ (m + 1) + j) = augPf g j := by
  rw [augPf_of_one_le g (by omega), augPf_of_one_le g hj1, infPfWord_two_pow_mul_add g q hj1 hj2]

/-- Explicit formula for `infPfRunStart f n` (`n ≥ 1`) in terms of
`augPf (assocSeq f) (n - 1)`. -/
theorem IsUnfoldingSeq.infPfRunStart_eq {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) {n : ℕ}
    (hn : 1 ≤ n) :
    infPfRunStart f n =
      2 * (n - 1) + if augPf (Papers.arxiv_2412_17930.assocSeq f) (n - 1) = 1 then 1 else 0 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp [hf.infPfRunStart_one]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hE := infPfRunEnd_add_eps_eq_two_mul hf (n := k + 1) (by omega)
    have hS : infPfRunStart f (k + 2) = infPfRunEnd f (k + 1) + 1 :=
      (hf.infPfRunEnd_add_one (n := k + 1) (by omega)).symm
    rw [hS, show k + 2 - 1 = k + 1 from rfl, augPf_succ]
    rw [infPfEndEps_def] at hE
    split_ifs at hE ⊢ <;> omega

/-- Exact linear relation `2 * R_{\bf f}[n] = 4 + augPf g n - augPf g (n - 1)` for `n ≥ 1`,
where `g = assocSeq f`. -/
theorem IsUnfoldingSeq.two_mul_infPfRunLen {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) {n : ℕ}
    (hn : 1 ≤ n) :
    2 * (infPfRunLen f n : ℤ) =
      4 + augPf (Papers.arxiv_2412_17930.assocSeq f) n -
        augPf (Papers.arxiv_2412_17930.assocSeq f) (n - 1) := by
  have hSR := hf.infPfRunStart_add_infPfRunLen hn
  have hE := infPfRunEnd_add_eps_eq_two_mul hf hn
  have hS := hf.infPfRunStart_eq hn
  have hu := hf.assocSeq.augPf_mem (n - 1)
  have hv := hf.assocSeq.augPf_mem n
  rw [infPfEndEps_def, ← augPf_of_one_le (Papers.arxiv_2412_17930.assocSeq f) hn] at hE
  split_ifs at hE hS <;> omega

/-- Run length `infPfRunLen f n` (`n ≥ 1`) equals `1` if and only if
`augPf (assocSeq f) (n - 1) = 1` and `augPf (assocSeq f) n = -1`. -/
theorem IsUnfoldingSeq.infPfRunLen_eq_one_iff {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) {n : ℕ}
    (hn : 1 ≤ n) :
    infPfRunLen f n = 1 ↔
      augPf (Papers.arxiv_2412_17930.assocSeq f) (n - 1) = 1 ∧
        augPf (Papers.arxiv_2412_17930.assocSeq f) n = -1 := by
  have h2 := hf.two_mul_infPfRunLen hn
  have hu := hf.assocSeq.augPf_mem (n - 1)
  have hv := hf.assocSeq.augPf_mem n
  omega

/-- Run length `infPfRunLen f n` (`n ≥ 1`) equals `2` if and only if
`augPf (assocSeq f) (n - 1) = augPf (assocSeq f) n`. -/
theorem IsUnfoldingSeq.infPfRunLen_eq_two_iff {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) {n : ℕ}
    (hn : 1 ≤ n) :
    infPfRunLen f n = 2 ↔
      augPf (Papers.arxiv_2412_17930.assocSeq f) (n - 1) =
        augPf (Papers.arxiv_2412_17930.assocSeq f) n := by
  have h2 := hf.two_mul_infPfRunLen hn
  have hu := hf.assocSeq.augPf_mem (n - 1)
  have hv := hf.assocSeq.augPf_mem n
  omega

/-- Run length `infPfRunLen f n` (`n ≥ 1`) equals `3` if and only if
`augPf (assocSeq f) (n - 1) = -1` and `augPf (assocSeq f) n = 1`. -/
theorem IsUnfoldingSeq.infPfRunLen_eq_three_iff {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) {n : ℕ}
    (hn : 1 ≤ n) :
    infPfRunLen f n = 3 ↔
      augPf (Papers.arxiv_2412_17930.assocSeq f) (n - 1) = -1 ∧
        augPf (Papers.arxiv_2412_17930.assocSeq f) n = 1 := by
  have h2 := hf.two_mul_infPfRunLen hn
  have hu := hf.assocSeq.augPf_mem (n - 1)
  have hv := hf.assocSeq.augPf_mem n
  omega

/-- Extends a finite unfolding list `f : List ℤ` to `ℕ → ℤ` by repeating `f[0]` (defaulting to
`1` when `f = []`) at all indices `i ≥ f.length`. -/
def extendUnfolding (f : List ℤ) (i : ℕ) : ℤ :=
  if hi : i < f.length then f[i] else f.getD 0 1

lemma extendUnfolding_def (f : List ℤ) (i : ℕ) :
    extendUnfolding f i = if hi : i < f.length then f[i] else f.getD 0 1 := rfl

lemma extendUnfolding_lt {f : List ℤ} {i : ℕ} (hi : i < f.length) :
    extendUnfolding f i = f[i] := by
  simp [extendUnfolding_def, hi]

lemma extendUnfolding_ge {f : List ℤ} {i : ℕ} (hi : f.length ≤ i) :
    extendUnfolding f i = f.getD 0 1 := by
  simp [extendUnfolding_def, show ¬ i < f.length by omega]

lemma extendUnfolding_ge_of_ne_nil {f : List ℤ} (hf : f ≠ []) {i : ℕ} (hi : f.length ≤ i) :
    extendUnfolding f i = f[0]'(List.length_pos_of_ne_nil hf) := by
  rw [extendUnfolding_ge hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (List.length_pos_of_ne_nil hf), Option.getD_some]

lemma IsUnfoldingList.isUnfoldingSeq_extendUnfolding {f : List ℤ} (hf : IsUnfoldingList f) :
    IsUnfoldingSeq (extendUnfolding f) := by
  rw [isUnfoldingSeq_iff]
  intro i
  by_cases hi : i < f.length
  · rw [extendUnfolding_lt hi]
    exact hf.getElem hi
  · by_cases hf_ne : f = []
    · subst hf_ne
      simp [extendUnfolding_def]
    · rw [extendUnfolding_ge_of_ne_nil hf_ne (by omega)]
      exact hf.getElem (List.length_pos_of_ne_nil hf_ne)

@[simp, grind =] lemma seqPrefix_extendUnfolding (f : List ℤ) :
    seqPrefix (extendUnfolding f) f.length = f := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  rw [getElem_seqPrefix, extendUnfolding_lt hi2]

lemma seqPrefix_extendUnfolding_succ {f : List ℤ} (hf : f ≠ []) :
    seqPrefix (extendUnfolding f) (f.length + 1) =
      f ++ [f[0]'(List.length_pos_of_ne_nil hf)] := by
  rw [seqPrefix_succ, seqPrefix_extendUnfolding, extendUnfolding_ge_of_ne_nil hf le_rfl]

private lemma IsUnfoldingList.pfRuns_append_head_take {f : List ℤ} (hf : IsUnfoldingList f)
    (hf2 : 2 ≤ f.length) :
    (pfRuns (f ++ [f[0]'(by omega)])).take (2 ^ (f.length - 1)) = pfRuns f := by
  have hf_ne : f ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hf0 : f[0]'(by omega) = 1 ∨ f[0]'(by omega) = -1 := hf.getElem (by omega)
  have hstep := pfRuns_append_singleton_of_ge_two hf hf2 hf0
  dsimp only at hstep
  set r := pfRuns f
  set u := r.dropLast
  set k := r.getLast (pfRuns_ne_nil hf_ne)
  have hr : u ++ [k] = r := List.dropLast_append_getLast (pfRuns_ne_nil hf_ne)
  have hlen : r.length = 2 ^ (f.length - 1) := length_pfRuns hf hf_ne
  have hcat : u ++ [k, k + 1] ++ u.reverse = r ++ ((k + 1) :: u.reverse) := by
    rw [← hr]
    simp [List.append_assoc]
  rw [hstep]
  simp only [↓reduceIte]
  rw [hcat, ← hlen, List.take_left]

private lemma IsUnfoldingList.extendUnfolding_prefix_setup {f : List ℤ} (hf : IsUnfoldingList f)
    (hf2 : 2 ≤ f.length) {n : ℕ} (hn2 : n ≤ 2 ^ (f.length - 1)) :
    n < 2 ^ f.length ∧
      2 ^ (f.length - 1) ≤ 2 ^ f.length ∧
      (pfRuns f).length = 2 ^ (f.length - 1) ∧
      (pfRuns (seqPrefix (extendUnfolding f) (f.length + 1))).length = 2 ^ f.length ∧
      (pfRuns (seqPrefix (extendUnfolding f) (f.length + 1))).take (2 ^ (f.length - 1)) =
        pfRuns f := by
  have hf_ne : f ≠ [] := List.ne_nil_of_length_pos (by omega)
  have h1pow : 1 ≤ 2 ^ (f.length - 1) := Nat.one_le_two_pow
  have hpow : 2 ^ f.length = 2 * 2 ^ (f.length - 1) := by
    conv_lhs => rw [show f.length = (f.length - 1) + 1 by omega, Nat.pow_succ']
  have huf_ext := hf.isUnfoldingSeq_extendUnfolding
  have hlen_ext : (pfRuns (seqPrefix (extendUnfolding f) (f.length + 1))).length =
      2 ^ f.length := by
    simpa using length_pfRuns (huf_ext.isUnfoldingList_seqPrefix (f.length + 1))
      (List.ne_nil_of_length_pos (by rw [length_seqPrefix]; omega))
  refine ⟨by omega, by omega, length_pfRuns hf hf_ne, hlen_ext, ?_⟩
  rw [seqPrefix_extendUnfolding_succ hf_ne]
  exact hf.pfRuns_append_head_take hf2

/-- Every run length `pfRunLenAt f n` (`1 ≤ n ≤ 2 ^ (|f| - 1)`) of a finite unfolding list `f`
with `2 ≤ |f|` agrees with `infPfRunLen (extendUnfolding f) n`. -/
theorem IsUnfoldingList.pfRunLenAt_eq_infPfRunLen_extendUnfolding {f : List ℤ}
    (hf : IsUnfoldingList f) (hf2 : 2 ≤ f.length) {n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n ≤ 2 ^ (f.length - 1)) :
    pfRunLenAt f n = infPfRunLen (extendUnfolding f) n := by
  obtain ⟨hlt, hle_pow, hlen_f, hlen_ext, htake⟩ := hf.extendUnfolding_prefix_setup hf2 hn2
  rw [hf.isUnfoldingSeq_extendUnfolding.infPfRunLen_eq_pfRunLenAt (m := f.length + 1) hn1
      (by simpa using hlt),
    pfRunLenAt_eq_getElem hn1 (by rw [hlen_f]; exact hn2),
    pfRunLenAt_eq_getElem hn1 (by rw [hlen_ext]; exact hlt.le)]
  have hget : (pfRuns (seqPrefix (extendUnfolding f) (f.length + 1)))[n - 1]'(by
      rw [hlen_ext]; omega) =
      ((pfRuns (seqPrefix (extendUnfolding f) (f.length + 1))).take
        (2 ^ (f.length - 1)))[n - 1]'(by
          rw [List.length_take, hlen_ext, Nat.min_eq_left hle_pow]; omega) := by
    rw [List.getElem_take]
  rw [hget]
  exact (list_getElem_congr htake rfl _ _).symm

/-- Every run starting position `pfRunStartAt f n` (`1 ≤ n ≤ 2 ^ (|f| - 1)`) of a finite
unfolding list `f` with `2 ≤ |f|` agrees with `infPfRunStart (extendUnfolding f) n`. -/
theorem IsUnfoldingList.pfRunStartAt_eq_infPfRunStart_extendUnfolding {f : List ℤ}
    (hf : IsUnfoldingList f) (hf2 : 2 ≤ f.length) {n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n ≤ 2 ^ (f.length - 1)) :
    pfRunStartAt f n = infPfRunStart (extendUnfolding f) n := by
  obtain ⟨hlt, _, hlen_f, hlen_ext, htake⟩ := hf.extendUnfolding_prefix_setup hf2 hn2
  have hsub : (pfRuns (seqPrefix (extendUnfolding f) (f.length + 1))).take (n - 1) =
      (pfRuns f).take (n - 1) := by
    have hle : n - 1 ≤ 2 ^ (f.length - 1) := by omega
    rw [← htake, List.take_take, Nat.min_eq_left hle]
  rw [hf.isUnfoldingSeq_extendUnfolding.infPfRunStart_eq_pfRunStartAt (m := f.length + 1) hn1
      (by simpa using hlt),
    pfRunStartAt_eq_getElem hn1 (by rw [hlen_f]; exact hn2),
    pfRunStartAt_eq_getElem hn1 (by rw [hlen_ext]; exact hlt.le),
    getElem_pfRunStarts, getElem_pfRunStarts, hsub]

/-- Every run ending position `pfRunEndAt f n` (`1 ≤ n ≤ 2 ^ (|f| - 1)`) of a finite unfolding
list `f` with `2 ≤ |f|` agrees with `infPfRunEnd (extendUnfolding f) n`. -/
theorem IsUnfoldingList.pfRunEndAt_eq_infPfRunEnd_extendUnfolding {f : List ℤ}
    (hf : IsUnfoldingList f) (hf2 : 2 ≤ f.length) {n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n ≤ 2 ^ (f.length - 1)) :
    pfRunEndAt f n = infPfRunEnd (extendUnfolding f) n := by
  obtain ⟨hlt, _, hlen_f, hlen_ext, htake⟩ := hf.extendUnfolding_prefix_setup hf2 hn2
  have hsub : (pfRuns (seqPrefix (extendUnfolding f) (f.length + 1))).take (n - 1 + 1) =
      (pfRuns f).take (n - 1 + 1) := by
    rw [show n - 1 + 1 = n by omega, ← htake, List.take_take, Nat.min_eq_left hn2]
  rw [hf.isUnfoldingSeq_extendUnfolding.infPfRunEnd_eq_pfRunEndAt (m := f.length + 1) hn1
      (by simpa using hlt),
    pfRunEndAt_eq_getElem hn1 (by rw [hlen_f]; exact hn2),
    pfRunEndAt_eq_getElem hn1 (by rw [hlen_ext]; exact hlt.le),
    getElem_pfRunEnds, getElem_pfRunEnds, hsub]

/-- For a finite unfolding list `f` of length `≥ 2`, `pfRuns f` equals the first
`2 ^ (|f| - 1)` run lengths of `extendUnfolding f`. -/
theorem IsUnfoldingList.pfRuns_eq_ofFn_infPfRunLen {f : List ℤ} (hf : IsUnfoldingList f)
    (hf2 : 2 ≤ f.length) :
    pfRuns f =
      List.ofFn (fun i : Fin (2 ^ (f.length - 1)) ↦
        infPfRunLen (extendUnfolding f) ((i : ℕ) + 1)) := by
  have hlen : (pfRuns f).length = 2 ^ (f.length - 1) :=
    length_pfRuns hf (List.ne_nil_of_length_pos (by omega))
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
  rw [List.getElem_ofFn, ← hf.pfRunLenAt_eq_infPfRunLen_extendUnfolding hf2 (by omega)
    (by rw [List.length_ofFn] at hi2; omega), pfRunLenAt_eq_getElem (by omega) (by omega)]
  simp

end AugmentedSequenceAndExtension

section RunLengthBounds

/-- Every run length `infPfRunLen f n` (`n ≥ 1`) of an infinite paperfolding sequence lies in
`{1, 2, 3}`. -/
theorem IsUnfoldingSeq.infPfRunLen_mem_one_two_three {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {n : ℕ} (hn : 1 ≤ n) :
    infPfRunLen f n = 1 ∨ infPfRunLen f n = 2 ∨ infPfRunLen f n = 3 := by
  have h2 := hf.two_mul_infPfRunLen hn
  have hu := hf.assocSeq.augPf_mem (n - 1)
  have hv := hf.assocSeq.augPf_mem n
  omega

/-- Every run length in `pfRuns f` for a finite unfolding list `f` lies in `{1, 2, 3}`. -/
theorem IsUnfoldingList.mem_pfRuns_one_two_three {f : List ℤ} (hf : IsUnfoldingList f)
    {r : ℕ} (hr : r ∈ pfRuns f) :
    r = 1 ∨ r = 2 ∨ r = 3 := by
  rcases f with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at hr
  · simp only [pfRuns_singleton, List.mem_singleton] at hr
    left; exact hr
  · rw [hf.pfRuns_eq_ofFn_infPfRunLen (by simp), List.mem_ofFn] at hr
    rcases hr with ⟨i, rfl⟩
    exact hf.isUnfoldingSeq_extendUnfolding.infPfRunLen_mem_one_two_three (by omega)

/-- Every in-range run length `pfRunLenAt f n` (`1 ≤ n ≤ |pfRuns f|`) of a finite unfolding list
`f` lies in `{1, 2, 3}`. -/
theorem IsUnfoldingList.pfRunLenAt_mem_one_two_three {f : List ℤ} (hf : IsUnfoldingList f)
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ (pfRuns f).length) :
    pfRunLenAt f n = 1 ∨ pfRunLenAt f n = 2 ∨ pfRunLenAt f n = 3 := by
  rw [pfRunLenAt_eq_getElem hn1 hn2]
  exact hf.mem_pfRuns_one_two_three (List.getElem_mem _)

end RunLengthBounds

section CanonicalCarrierBridges

/-- Canonical carrier bridge identifying `Papers.arxiv_2412_17930.runLengths` with
`PaperLib`'s `List.runLengths`. -/
theorem runLengths_eq_list_runLengths {α : Type*} [DecidableEq α] (w : List α) :
    runLengths w = w.runLengths := by
  induction w using List.twoStepInduction with
  | nil => rw [runLengths_nil, List.runLengths_nil]
  | singleton a => rw [runLengths_singleton a, List.runLengths_singleton a]
  | cons_cons a b t _ ih =>
    have hbt : runLengths (b :: t) = (b :: t).runLengths := ih b
    obtain ⟨⟨c, k⟩, rest, hbr⟩ :=
      List.exists_cons_of_ne_nil (blockRuns_ne_nil (List.cons_ne_nil b t))
    have hc : c = b := by
      have hopt : (blockRuns (b :: t)).head? = some (c, k) := by rw [hbr]; rfl
      rw [List.head?_eq_some_head (blockRuns_ne_nil (List.cons_ne_nil b t)),
        Option.some.injEq] at hopt
      have hhd := head_blockRuns (List.cons_ne_nil b t)
      rw [hopt] at hhd
      exact hhd
    rw [hc] at hbr
    have hbt_val : (b :: t).runLengths = k :: rest.map Prod.snd := by
      rw [← hbt, runLengths_def, hbr, List.map_cons]
    rw [runLengths_def, blockRuns_cons, hbr, List.runLengths_cons_cons]
    dsimp only
    rw [hbt_val]
    split_ifs <;> rfl

/-- Canonical carrier bridge identifying `pfRuns f` with `(pfWord f).runLengths`. -/
theorem pfRuns_eq_runLengths (f : List ℤ) : pfRuns f = (pfWord f).runLengths := by
  rw [pfRuns_def, runLengths_eq_list_runLengths]

/-- Every infinite paperfolding sequence `infPfWord f` arising from an unfolding sequence `f`
satisfies `InfiniteWord.HasFiniteRuns`. -/
theorem IsUnfoldingSeq.hasFiniteRuns_infPfWord {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) :
    InfiniteWord.HasFiniteRuns (infPfWord f) := by
  rw [InfiniteWord.hasFiniteRuns_iff]
  intro m hm
  refine ⟨infPfRunEnd f m, ?_, hf.infPfWord_infPfRunEnd_add_one_ne hm⟩
  induction m, hm using Nat.le_induction with
  | base => exact hf.one_le_infPfRunEnd le_rfl
  | succ j hj ih =>
    exact Nat.lt_of_le_of_lt ih (hf.infPfRunEnd_lt_of_lt hj (Nat.lt_succ_self j))

/-- Canonical carrier bridge identifying `infPfRunEnd f` with `InfiniteWord.runEnd (infPfWord f)`
for every unfolding sequence `f`. -/
theorem IsUnfoldingSeq.infPfRunEnd_eq_runEnd {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) (n : ℕ) :
    infPfRunEnd f n = InfiniteWord.runEnd (infPfWord f) n := by
  have hS : ∀ {k : ℕ}, 1 ≤ k → infPfRunEnd f (k - 1) + 1 = infPfRunStart f k := by
    intro k hk
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        change infPfRunEnd f 0 + 1 = infPfRunStart f 1
        rw [infPfRunEnd_zero, hf.infPfRunStart_one]
      | succ j => exact hf.infPfRunEnd_add_one (by omega : 1 ≤ j + 1)
  refine (InfiniteWord.runEnd_eq_of_spec' (x := infPfWord f) (f := infPfRunEnd f)
    (infPfRunEnd_zero f) ?_ ?_ ?_ n).symm
  · intro k
    cases k with
    | zero =>
      rw [infPfRunEnd_zero]
      exact hf.one_le_infPfRunEnd le_rfl
    | succ m => exact hf.infPfRunEnd_lt_of_lt (by omega) (Nat.lt_succ_self (m + 1))
  · intro k hk
    rw [hS hk, ← hf.infPfWord_eq_of_mem_run hk (hf.infPfRunStart_le_infPfRunEnd hk) le_rfl]
    exact hf.infPfWord_infPfRunEnd_add_one_ne hk
  · intro k j hk hj1 hj2
    have hst := hS hk
    rw [hst]
    exact hf.infPfWord_eq_of_mem_run hk (by omega) hj2

/-- Canonical carrier bridge identifying `infPfRunStart f` with
`InfiniteWord.runStart (infPfWord f)` for every unfolding sequence `f`. -/
theorem IsUnfoldingSeq.infPfRunStart_eq_runStart {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) (n : ℕ) :
    infPfRunStart f n = InfiniteWord.runStart (infPfWord f) n := by
  cases n with
  | zero => rw [infPfRunStart_zero, InfiniteWord.runStart_zero]
  | succ m =>
    cases m with
    | zero =>
      change infPfRunStart f 1 = InfiniteWord.runStart (infPfWord f) 1
      rw [hf.infPfRunStart_one, InfiniteWord.runStart_succ, InfiniteWord.runEnd_zero]
    | succ k =>
      rw [← hf.infPfRunEnd_add_one (by omega : 1 ≤ k + 1),
        hf.infPfRunEnd_eq_runEnd (k + 1), ← InfiniteWord.runStart_succ]

/-- Canonical carrier bridge identifying `infPfRunLen f` with
`InfiniteWord.runLength (infPfWord f)` for every unfolding sequence `f`. -/
theorem IsUnfoldingSeq.infPfRunLen_eq_runLength {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) (n : ℕ) :
    infPfRunLen f n = InfiniteWord.runLength (infPfWord f) n := by
  cases n with
  | zero => rw [infPfRunLen_zero, InfiniteWord.runLength_zero]
  | succ m =>
    rw [← hf.infPfRunEnd_sub_infPfRunStart (by omega : 1 ≤ m + 1),
      InfiniteWord.runLength_eq_sub_add_one (infPfWord f) (by omega : 1 ≤ m + 1),
      hf.infPfRunEnd_eq_runEnd (m + 1), hf.infPfRunStart_eq_runStart (m + 1)]

end CanonicalCarrierBridges

end Papers.arxiv_2412_17930
