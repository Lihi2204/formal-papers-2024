module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie Simpson, "Palindromic Periodicities",
   arXiv:2402.05381, https://arxiv.org/abs/2402.05381. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05381.GWords

/-!
# Palindromic Periodicities: Double Palindromic Periodicities and Periodicity Lemma

This module formalizes the second half of Section 3 of Jamie Simpson's *Palindromic Periodicities*
(`arXiv:2402.05381`): the 60-letter embedded $g$-word and non-$g$-word examples, the palindromic
border criterion (Lemma 3.6), the periodicity lemma for double palindromic periodicities
(Theorem 3.7), its Fine–Wilf specialization, and the Table 1 and
Table 2 witnesses.

## Main declarations

- `example_lines_379_390`: concrete length-`60` words illustrating a length-`60` palindromic
  periodicity, an embedded `12`-word of length `48` whose period `12` extends to the whole word,
  and a central length-`46` palindrome whose period `24` does not extend to the whole word.
- `lemma_3_6_empty_counterexample`, `isPalindromicPeriodicity_of_palindrome_border`:
  if a nonempty word `w` has a palindromic border `x` with `w.length ≤ 2 * x.length`, then `w` is
  a palindromic periodicity (and counterexample when `w = []`).
- `hasPeriod_gcd_of_isDoublePalindromicPeriodicity_sharp`,
  `hasPeriod_gcd_of_isDoublePalindromicPeriodicity`,
  `isPalindromicPeriodicityAt_gcd_of_isDoublePalindromicPeriodicity`,
  `isPalindromicPeriodicityOfPeriod_gcd_of_isDoublePalindromicPeriodicity`,
  `hasPeriod_gcd_of_isDoublePalindromicPeriodicityAt`,
  `isPalindromicPeriodicityOfPeriod_gcd_of_isDoublePalindromicPeriodicityAt`:
  a double palindromic periodicity with parameters `(twoR₁, twoH₁)` and `(twoR₂, twoH₂)` of
  length at least `twoH₁ + twoH₂ - Nat.gcd (Int.natAbs ((twoR₂ : ℤ) - (twoR₁ : ℤ)))
  (Nat.gcd twoH₁ twoH₂)` (and in fact already `twoH₁ + twoH₂ - Nat.gcd twoH₁ twoH₂`) has period
  `g = Nat.gcd (Int.natAbs ((twoR₂ : ℤ) - (twoR₁ : ℤ))) (Nat.gcd twoH₁ twoH₂)` and is a
  palindromic periodicity of period `g`.
- `theorem_3_7_proof_gap_witness`: witness exposing the gap in the printed proof of Theorem 3.7
  where the largest essential center `r₁ + i * h₁ ≤ c` yields an empty `g'`-word (`2h₂ - g' = 0`).
- `fine_wilf_specialization_reversed_dvd_counterexample`,
  `doublePalindromicPeriodicity_fineWilf_specialization`:
  counterexample to the reversed divisibility `2(r₂ - r₁) ∣ h₁, h₂` and repaired Fine–Wilf
  specialization under `Nat.gcd twoH₁ twoH₂ ∣ Int.natAbs ((twoR₂ : ℤ) - (twoR₁ : ℤ))`.
- `table1ExpectedPeriod`, `table1ExpectedPeriod_def`, `table_1_hasPeriod`,
  `table_1_all_witnesses`, `table_1_witnesses`, `table_1_nonsharp_zero_zero_twelve`,
  `table_2_hasPeriod_two`, `table_2_hasPeriod_two_of_thirteen_le`, `table_2_all_witnesses`,
  `table_2_witnesses`, `table_2_nonsharp_zero_one_twelve`,
  `table_short_lengths_not_full_doublePalindromicPeriodicity`:
  complete universal `HasBoundedPeriod` bounds and `List.minimalPeriod` tightness witnesses across
  all same-parity (`12 ≤ L ≤ 16`) and opposite-parity (`12 ≤ L ≤ 18`, including `13 ≤ w.length`)
  parameter cells, plus short-length (`L < 12`) truncation verification.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.05381`, Section 3,
compiled lines 379–474):
- Lines 379–390 (Example) — `example_lines_379_390`.
- Lines 392–399 (Lemma 3.6) — `lemma_3_6_empty_counterexample`,
  `isPalindromicPeriodicity_of_palindrome_border`.
- Lines 405–424 (Theorem 3.7) —
  `hasPeriod_gcd_of_isDoublePalindromicPeriodicity_sharp`,
  `hasPeriod_gcd_of_isDoublePalindromicPeriodicity`,
  `isPalindromicPeriodicityAt_gcd_of_isDoublePalindromicPeriodicity`,
  `isPalindromicPeriodicityOfPeriod_gcd_of_isDoublePalindromicPeriodicity`,
  `theorem_3_7_proof_gap_witness`.
- Line 425 (Fine–Wilf specialization) — `fine_wilf_specialization_reversed_dvd_counterexample`,
  `doublePalindromicPeriodicity_fineWilf_specialization`.
- Lines 426–473 (Tables 1 and 2) — `table1ExpectedPeriod`, `table_1_hasPeriod`,
  `table_1_all_witnesses`, `table_1_witnesses`, `table_1_nonsharp_zero_zero_twelve`,
  `table_2_hasPeriod_two`, `table_2_hasPeriod_two_of_thirteen_le`, `table_2_all_witnesses`,
  `table_2_witnesses`, `table_2_nonsharp_zero_one_twelve`,
  `table_short_lengths_not_full_doublePalindromicPeriodicity`.

## Formalization Notes

- **Lemma 3.6 (lines 392–399)**:
  (1) Omits the hypothesis `w ≠ []`: on `w = []` with border `x = []`, `0 ≥ 0 / 2` holds yet `[]`
  is not a palindromic periodicity (`lemma_3_6_empty_counterexample`).
  (2) The proof has two typographical errors: `u = ststs` in line 395 refers to `w = ststs`, and
  line 397 cites `Theorem \ref{overlapping periodicities}` (Lemma 1.5 on word overlaps) instead of
  `Theorem \ref{intersecting palindromes}` (Theorem 2.3).
- **Theorem 3.7 proof (lines 410–422)**: the intermediate proof step claims `w[1..2(r₁ + i h₁) - 1]`
  is a prefix containing a nonempty `g'`-word for `(r₂, h₂)` with `r₁ + i h₁ < c` and applies
  Theorem 3.5. As witnessed by `theorem_3_7_proof_gap_witness`,
  `twoR₁ = 1, twoH₁ = 8, twoR₂ = 5, twoH₂ = 12` at `|w| = 17` gives `L = 16 < |w|` and
  `g' = 12 = twoH₂`, leaving `2h₂ - g' = 0`. The theorem statement holds unconditionally (in fact
  already for `|w| ≥ 2h₁ + 2h₂ - gcd(2h₁, 2h₂)`) via cyclic reflection-shift.
- **Fine–Wilf specialization (line 425)**: prints the reversed divisibility "if `2(r₂ - r₁)`
  divides `h₁` and `h₂`"; repaired to `gcd(2h₁, 2h₂) ∣ 2(r₂ - r₁)`
  (`fine_wilf_specialization_reversed_dvd_counterexample`,
  `doublePalindromicPeriodicity_fineWilf_specialization`).
- **Tables 1–2 short lengths (lines 436–472)**: columns with length `< 12` (`< 2h₂`) — and
  columns `6–7` (`< 2h₁ = 8`) in Table 1 — are shorter than full period `2h₂ = 12` and therefore
  represent factor truncations rather than full `IsDoublePalindromicPeriodicityAt` words
  (`table_short_lengths_not_full_doublePalindromicPeriodicity`).
-/

@[expose] public section

namespace Papers.arxiv_2402_05381

section ExamplesAndBorderLemma

variable {α : Type*}

/-- Concrete length-`60` words illustrating embedded `g`-word periodicity extension vs failure:
1. `w₁` is a palindromic periodicity with `twoR = 25`, `twoH = 60` (`r = 25/2, h = 30`).
2. `w₂` has period `12` and embeds a `12`-word of length `48` (`i = 0`, `c = 49/2`, as well as
   centrally at `i = 6`, `c = 61/2`).
3. `w₃` is a palindromic periodicity with `twoR = 25, twoH = 60` whose central `46`-letter
   palindrome `(w₃.drop 7).take 46` has period `24`, does not have period `12`, and whose period
   `24` does not extend to `w₃`. -/
lemma example_lines_379_390 :
    let w₁ : List (Fin 30) :=
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0,
       12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
       29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12]
    let blk : List (Fin 6) := [0, 1, 2, 3, 4, 5, 5, 4, 3, 2, 1, 0]
    let w₂ : List (Fin 6) := (List.replicate 5 blk).flatten
    let cb : List (Fin 7) := [2, 3, 4, 5, 6, 1, 1, 6, 5, 4, 3, 2]
    let ca : List (Fin 7) := [2, 3, 4, 5, 6, 0, 0, 6, 5, 4, 3, 2]
    let w₃ : List (Fin 7) := cb ++ cb ++ ca ++ cb ++ ca
    (w₁.length = 60 ∧ IsPalindromicPeriodicityWith w₁ 25 60) ∧
      (w₂.length = 60 ∧ IsGWord w₂ 25 60 0 48 ∧ IsGWord w₂ 25 60 6 48 ∧
        List.HasBoundedPeriod w₂ 12) ∧
      (w₃.length = 60 ∧ IsPalindromicPeriodicityWith w₃ 25 60 ∧
        ((w₃.drop 7).take 46).length = 46 ∧ ((w₃.drop 7).take 46).Palindrome ∧
        List.HasBoundedPeriod ((w₃.drop 7).take 46) 24 ∧
        ¬ List.HasBoundedPeriod ((w₃.drop 7).take 46) 12 ∧
        ¬ List.HasBoundedPeriod w₃ 24) := by
  decide

/-- Empty-word counterexample for the palindromic-border criterion: `[]` has the palindromic
border `[]` of length `0 ≥ |[]| / 2`, yet is not a palindromic periodicity. -/
lemma lemma_3_6_empty_counterexample :
    let w : List (Fin 2) := []
    let x : List (Fin 2) := []
    x <+: w ∧ x <:+ w ∧ x.Palindrome ∧ w.length ≤ 2 * x.length ∧
      ¬ IsPalindromicPeriodicity w := by
  refine ⟨⟨[], rfl⟩, ⟨[], rfl⟩, List.Palindrome.nil, by simp, ?_⟩
  rintro ⟨per, p, s, _, hne, hle, _⟩
  have hpos := List.length_pos_of_ne_nil hne
  simp only [List.length_nil] at hle
  omega

private lemma prefix_suffix_palindrome_of_palindrome {x u : List α} (hx : x.Palindrome)
    (hpref : u <+: x) (hsuff : u <:+ x) : u.Palindrome := by
  refine List.Palindrome.of_reverse_eq ?_
  have hrev_suf : u.reverse <:+ x := by
    have hr := hpref.reverse
    rwa [hx.reverse_eq] at hr
  rcases hrev_suf with ⟨l₁, hl₁⟩
  rcases hsuff with ⟨l₂, hl₂⟩
  have hlen₁ : l₁.length = x.length - u.length := by
    have := congrArg List.length hl₁
    simp only [List.length_append, List.length_reverse] at this
    omega
  have hlen₂ : l₂.length = x.length - u.length := by
    have := congrArg List.length hl₂
    simp only [List.length_append] at this
    omega
  have h1 := congrArg (List.drop l₁.length) hl₁
  have h2 := congrArg (List.drop l₂.length) hl₂
  rw [List.drop_left, hlen₁] at h1
  rw [List.drop_left, hlen₂] at h2
  exact h1.trans h2.symm

private lemma palindrome_drop_take_symm {x : List α} (hx : x.Palindrome) {a b : ℕ}
    (hab : a + b = x.length) : ((x.drop a).take (b - a)).Palindrome := by
  rw [List.palindrome_iff_forall_getElem]
  have hlen : ((x.drop a).take (b - a)).length = b - a := by
    simp only [List.length_take, List.length_drop]; omega
  intro i hi
  rw [hlen] at hi
  simp only [hlen, List.getElem_take, List.getElem_drop]
  exact (hx.getElem_eq_sub (i := a + i) (by omega)).trans (by congr 1; omega)

/-- Palindromic-border criterion (repaired with `w ≠ []`): if a nonempty word `w` has a
palindromic border `x` with `w.length ≤ 2 * x.length` (`|x| ≥ |w|/2`), then `w` is a
palindromic periodicity. -/
theorem isPalindromicPeriodicity_of_palindrome_border {w x : List α}
    (hw : w ≠ []) (hx_pref : x <+: w) (hx_suff : x <:+ w)
    (hx_pal : x.Palindrome) (hx_len : w.length ≤ 2 * x.length) :
    IsPalindromicPeriodicity w := by
  have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw
  have hx_pos : 0 < x.length := by omega
  have hx_le : x.length ≤ w.length := hx_pref.length_le
  by_cases heq : x.length = w.length
  · have hxw : x = w := hx_pref.eq_of_length heq
    have hw_pal : w.Palindrome := hxw ▸ hx_pal
    exact ⟨w.length, isPalindromicPeriodicityOfPeriod_of_palindrome_hasPeriod hw_pal
      (List.hasBoundedPeriod_length hw_pos)⟩
  · have hlt : x.length < w.length := lt_of_le_of_ne hx_le heq
    set n := w.length
    set m := x.length
    have htake_x : w.take m = x := by
      rcases hx_pref with ⟨t, rfl⟩
      exact List.take_left
    have hdrop_x : w.drop (n - m) = x := by
      rcases hx_suff with ⟨l, hl⟩
      have hl_len : l.length = n - m := by
        have := congrArg List.length hl
        simp only [List.length_append] at this
        omega
      rw [← hl, ← hl_len, List.drop_left]
    by_cases hcase : 3 * m ≤ 2 * n
    · have hper : List.HasBoundedPeriod w (n - m) := border_hasPeriod hx_pref hx_suff hlt
      let s := x.take (2 * m - n)
      let t := (x.drop (2 * m - n)).take (2 * n - 3 * m)
      have hsum_st : (2 * m - n) + (2 * n - 3 * m) = n - m := by omega
      have hst_take : s ++ t = x.take (n - m) := by
        dsimp only [s, t]
        rw [← hsum_st, List.take_add]
      have hst_w : s ++ t = w.take (n - m) := by
        rw [hst_take, ← htake_x, List.take_take, Nat.min_eq_left (by omega)]
      have hst_len : (s ++ t).length = n - m := by
        rw [hst_w, List.length_take_of_le (by omega)]
      have hst_ne : s ++ t ≠ [] := by
        intro h0
        rw [h0, List.length_nil] at hst_len
        omega
      have hs_eq_drop : s = x.drop (n - m) := by
        have hx_split : x = (w.take m).take m := by rw [htake_x, List.take_length]
        have hs1 : s = (w.drop (n - m)).take (2 * m - n) := by rw [hdrop_x]
        have hs2 : x.drop (n - m) = (w.take m).drop (n - m) := by rw [htake_x]
        rw [hs1, hs2, List.drop_take]
        congr 1
        omega
      have hs_pal : s.Palindrome :=
        prefix_suffix_palindrome_of_palindrome hx_pal (List.take_prefix _ _)
          (hs_eq_drop ▸ List.drop_suffix _ _)
      have ht_pal : t.Palindrome := by
        have h2 : 2 * n - 3 * m = (n - m) - (2 * m - n) := by omega
        dsimp only [t]
        rw [h2]
        exact palindrome_drop_take_symm hx_pal (by omega)
      refine ⟨n - m, isPalindromicPeriodicityOfPeriod_iff_prefix.mpr
        ⟨s, t, hst_len, hst_ne, by omega, hs_pal, ht_pal, ?_⟩⟩
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      rw [List.getElem_infPrefix, List.periodicWord_def]
      have hper_eq := hper.getElem_eq_mod i hi
      have hmod_lt : i % (n - m) < (n - m) := Nat.mod_lt i (by omega)
      have htake_nm : (w.take (n - m)).length = n - m := List.length_take_of_le (by omega)
      have hget_st : (s ++ t)[i % (s ++ t).length]'(Nat.mod_lt i (by omega)) =
          w[i % (n - m)]'(by omega) := by
        have h1 : (s ++ t)[i % (s ++ t).length]'(Nat.mod_lt i (by omega)) =
            (w.take (n - m))[i % (n - m)]'(by rw [htake_nm]; exact hmod_lt) := by
          simp only [hst_w, htake_nm]
        exact h1.trans List.getElem_take
      exact hper_eq.trans hget_st.symm
    · have hlt2 : 2 * n < 3 * m := by omega
      have hP₁ : ((w.drop 0).take (m - 0)).Palindrome := by
        simpa only [List.drop_zero, Nat.sub_zero, htake_x] using hx_pal
      have hP₂ : ((w.drop (n - m)).take (n - (n - m))).Palindrome := by
        have heq_sub : n - (n - m) = m := by omega
        rw [heq_sub, hdrop_x]
        simpa only [show m = x.length from rfl, List.take_length] using hx_pal
      have hunion := isPalindromicPeriodicityOfPeriod_union_containing_centers
        (w := w) (a₁ := 0) (b₁ := m) (a₂ := n - m) (b₂ := n)
        hx_pos (by omega) le_rfl (Nat.zero_le _) hlt.le hP₁ hP₂ (by omega)
        (factorContainsCenter_iff.mpr ⟨by omega, by omega⟩)
        (factorContainsCenter_iff.mpr ⟨by omega, by omega⟩)
      rw [show (w.drop 0).take (n - 0) = w by dsimp only [n]; simp] at hunion
      exact ⟨_, hunion⟩

end ExamplesAndBorderLemma

section PeriodicityLemma

variable {α : Type*}

private lemma gcd_natAbs_congr' {a b : ℤ} {m : ℕ}
    (hmod : a % (m : ℤ) = b % (m : ℤ)) :
    Nat.gcd a.natAbs m = Nat.gcd b.natAbs m := by
  have hsub : (m : ℤ) ∣ a - b := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
  rcases hsub with ⟨q, hq⟩
  have hdiv : ∀ (q' : ℤ) (x y : ℤ), x = y + (m : ℤ) * q' →
      Nat.gcd y.natAbs m ∣ Nat.gcd x.natAbs m := fun q' x y hxy ↦ by
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h1 : (Nat.gcd y.natAbs m : ℤ) ∣ y := Int.natCast_dvd.mpr (Nat.gcd_dvd_left y.natAbs m)
    have h2 : (Nat.gcd y.natAbs m : ℤ) ∣ (m : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right y.natAbs m)
    have h3 : (Nat.gcd y.natAbs m : ℤ) ∣ x := hxy ▸ dvd_add h1 (dvd_mul_of_dvd_left h2 q')
    exact Int.natCast_dvd.mp h3
  exact Nat.dvd_antisymm (hdiv (-q) b a (by linarith)) (hdiv q a b (by linarith))

/-- Sharp periodicity lemma for double palindromic periodicities: if `w` is a double palindromic
periodicity with `(twoR₁, twoH₁)` and `(twoR₂, twoH₂)` and already satisfies the Fine–Wilf length
bound `twoH₁ + twoH₂ - Nat.gcd twoH₁ twoH₂ ≤ w.length`, then `w` has period
`Nat.gcd (Int.natAbs ((twoR₂ : ℤ) - (twoR₁ : ℤ))) (Nat.gcd twoH₁ twoH₂)`. -/
theorem hasPeriod_gcd_of_isDoublePalindromicPeriodicity_sharp {w : List α}
    {twoR₁ twoH₁ twoR₂ twoH₂ : ℕ}
    (h : IsDoublePalindromicPeriodicity w twoR₁ twoH₁ twoR₂ twoH₂)
    (hlen : twoH₁ + twoH₂ - Nat.gcd twoH₁ twoH₂ ≤ w.length) :
    List.HasBoundedPeriod w
      (Nat.gcd (Int.natAbs ((twoR₂ : ℤ) - (twoR₁ : ℤ))) (Nat.gcd twoH₁ twoH₂)) := by
  rcases h with ⟨hw₁, hw₂⟩
  set D := Nat.gcd twoH₁ twoH₂
  set Δ : ℤ := (twoR₂ : ℤ) - (twoR₁ : ℤ)
  set g := Nat.gcd Δ.natAbs D
  have hD : List.HasBoundedPeriod w D := fineWilf_hasPeriod hw₁.hasPeriod hw₂.hasPeriod hlen
  have hD_pos : 0 < D := hD.pos
  have hD_le : D ≤ w.length := hD.le_length
  have hD_dvd₁ : D ∣ twoH₁ := Nat.gcd_dvd_left twoH₁ twoH₂
  have hD_dvd₂ : D ∣ twoH₂ := Nat.gcd_dvd_right twoH₁ twoH₂
  have htwoH₁_pos : 0 < twoH₁ := hw₁.hasPeriod.pos
  have htwoH₂_pos : 0 < twoH₂ := hw₂.hasPeriod.pos
  have htwoH₁_le : twoH₁ ≤ w.length := hw₁.twoH_le_length
  have htwoH₂_le : twoH₂ ≤ w.length := hw₂.twoH_le_length
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hD_pos
  have hg_le_D : g ≤ D := Nat.gcd_le_right _ hD_pos
  have hg_le_w : g ≤ w.length := hg_le_D.trans hD_le
  let step : ℕ → ℕ := fun x ↦ Int.toNat (((x : ℤ) + Δ) % (D : ℤ))
  have hstep_spec : ∀ x : ℕ, (hx : x < D) →
      step x < D ∧
      (step x : ℤ) % (D : ℤ) = ((x : ℤ) + Δ) % (D : ℤ) ∧
      w[x]'(hx.trans_le hD_le) = w[step x]'(by
        have hlt := Int.emod_lt_of_pos ((x : ℤ) + Δ) (Int.natCast_pos.mpr hD_pos)
        have hnn := Int.emod_nonneg ((x : ℤ) + Δ) (Int.natCast_ne_zero.mpr hD_pos.ne')
        change Int.toNat (((x : ℤ) + Δ) % (D : ℤ)) < w.length
        omega) := by
    intro x hx
    have hnn_sx := Int.emod_nonneg ((x : ℤ) + Δ) (Int.natCast_ne_zero.mpr hD_pos.ne')
    have hlt_sx := Int.emod_lt_of_pos ((x : ℤ) + Δ) (Int.natCast_pos.mpr hD_pos)
    have hsx_lt : step x < D := by dsimp only [step]; omega
    have hsx_cast : (step x : ℤ) = ((x : ℤ) + Δ) % (D : ℤ) := by
      dsimp only [step]; exact Int.toNat_of_nonneg hnn_sx
    have hsx_mod : (step x : ℤ) % (D : ℤ) = ((x : ℤ) + Δ) % (D : ℤ) := by
      rw [hsx_cast, Int.emod_emod]
    let k := Int.toNat (((twoR₁ : ℤ) - 2 - (x : ℤ)) % (twoH₁ : ℤ))
    have hnn_k := Int.emod_nonneg ((twoR₁ : ℤ) - 2 - (x : ℤ))
      (Int.natCast_ne_zero.mpr htwoH₁_pos.ne')
    have hlt_k := Int.emod_lt_of_pos ((twoR₁ : ℤ) - 2 - (x : ℤ))
      (Int.natCast_pos.mpr htwoH₁_pos)
    have hk_lt : k < twoH₁ := by dsimp only [k]; omega
    have hk_w : k < w.length := hk_lt.trans_le htwoH₁_le
    have hk_cast : (k : ℤ) = ((twoR₁ : ℤ) - 2 - (x : ℤ)) % (twoH₁ : ℤ) := by
      dsimp only [k]; exact Int.toNat_of_nonneg hnn_k
    have hsum₁ : ((x : ℤ) + (k : ℤ)) % (twoH₁ : ℤ) = ((twoR₁ : ℤ) - 2) % (twoH₁ : ℤ) := by
      rw [Int.add_emod, hk_cast, Int.emod_emod, ← Int.add_emod]
      congr 1; omega
    have hwx_k : w[x]'(hx.trans_le hD_le) = w[k]'hk_w :=
      getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hw₁ (hx.trans_le hD_le) hk_w hsum₁
    let j := Int.toNat (((twoR₂ : ℤ) - 2 - (k : ℤ)) % (twoH₂ : ℤ))
    have hnn_j := Int.emod_nonneg ((twoR₂ : ℤ) - 2 - (k : ℤ))
      (Int.natCast_ne_zero.mpr htwoH₂_pos.ne')
    have hlt_j := Int.emod_lt_of_pos ((twoR₂ : ℤ) - 2 - (k : ℤ))
      (Int.natCast_pos.mpr htwoH₂_pos)
    have hj_lt : j < twoH₂ := by dsimp only [j]; omega
    have hj_w : j < w.length := hj_lt.trans_le htwoH₂_le
    have hj_cast : (j : ℤ) = ((twoR₂ : ℤ) - 2 - (k : ℤ)) % (twoH₂ : ℤ) := by
      dsimp only [j]; exact Int.toNat_of_nonneg hnn_j
    have hsum₂ : ((k : ℤ) + (j : ℤ)) % (twoH₂ : ℤ) = ((twoR₂ : ℤ) - 2) % (twoH₂ : ℤ) := by
      rw [Int.add_emod, hj_cast, Int.emod_emod, ← Int.add_emod]
      congr 1; omega
    have hwk_j : w[k]'hk_w = w[j]'hj_w :=
      getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hw₂ hk_w hj_w hsum₂
    have hj_mod_sx : j % D = step x := by
      have hdvd₁_z : (D : ℤ) ∣ (twoH₁ : ℤ) := Int.natCast_dvd_natCast.mpr hD_dvd₁
      have hdvd₂_z : (D : ℤ) ∣ (twoH₂ : ℤ) := Int.natCast_dvd_natCast.mpr hD_dvd₂
      have hk_mod_D : (k : ℤ) % (D : ℤ) = ((twoR₁ : ℤ) - 2 - (x : ℤ)) % (D : ℤ) := by
        rw [hk_cast, Int.emod_emod_of_dvd _ hdvd₁_z]
      have hj_mod_D : (j : ℤ) % (D : ℤ) = (step x : ℤ) % (D : ℤ) := by
        rw [hj_cast, Int.emod_emod_of_dvd _ hdvd₂_z, Int.sub_emod, hk_mod_D, ← Int.sub_emod,
          hsx_mod]
        congr 1; dsimp only [Δ]; omega
      have hj_nat : j % D = step x % D := by exact_mod_cast hj_mod_D
      rwa [Nat.mod_eq_of_lt hsx_lt] at hj_nat
    have hwj_sx : w[j]'hj_w = w[step x]'(hsx_lt.trans_le hD_le) :=
      hD.getElem_eq_of_mod_eq hj_w (hsx_lt.trans_le hD_le)
        (by rw [hj_mod_sx, Nat.mod_eq_of_lt hsx_lt])
    exact ⟨hsx_lt, hsx_mod, hwx_k.trans (hwk_j.trans hwj_sx)⟩
  have hiter : ∀ (n x : ℕ) (hx : x < D), ∃ (y : ℕ) (hy : y < D),
      (y : ℤ) % (D : ℤ) = ((x : ℤ) + (n : ℤ) * Δ) % (D : ℤ) ∧
      w[x]'(hx.trans_le hD_le) = w[y]'(hy.trans_le hD_le) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      refine ⟨x, hx, ?_, rfl⟩
      simp only [Nat.cast_zero, zero_mul, add_zero]
    | succ n ih =>
      intro x hx
      obtain ⟨y, hy, hy_mod, hwx_y⟩ := ih x hx
      obtain ⟨hsy_lt, hsy_mod, hwy_sy⟩ := hstep_spec y hy
      refine ⟨step y, hsy_lt, ?_, hwx_y.trans hwy_sy⟩
      rw [hsy_mod, Int.add_emod, hy_mod, ← Int.add_emod]
      congr 1
      rw [Nat.cast_add, Nat.cast_one]
      ring
  have hbez : (g : ℤ) = Δ * Int.gcdA Δ (D : ℤ) + (D : ℤ) * Int.gcdB Δ (D : ℤ) := by
    have hg_int : (g : ℤ) = (Int.gcd Δ (D : ℤ) : ℤ) := by
      dsimp only [g]
      rw [Int.gcd_def, Int.natAbs_natCast]
    rw [hg_int, Int.gcd_eq_gcd_ab Δ (D : ℤ)]
  let m : ℕ := Int.toNat (Int.gcdA Δ (D : ℤ) % (D : ℤ))
  have hm_cast : (m : ℤ) = Int.gcdA Δ (D : ℤ) % (D : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hD_pos.ne'))
  have hm_mul_mod : ((m : ℤ) * Δ) % (D : ℤ) = (g : ℤ) % (D : ℤ) := by
    rw [Int.mul_emod, hm_cast, Int.emod_emod, ← Int.mul_emod,
      show Int.gcdA Δ (D : ℤ) * Δ = (g : ℤ) - Int.gcdB Δ (D : ℤ) * (D : ℤ) by linarith,
      Int.sub_mul_emod_self_right]
  refine List.hasBoundedPeriod_iff_getElem.mpr ⟨hg_pos, hg_le_w, fun i hi ↦ ?_⟩
  let x := i % D
  have hx_lt : x < D := Nat.mod_lt i hD_pos
  obtain ⟨y, hy_lt, hy_mod, hwx_y⟩ := hiter m x hx_lt
  have hmod_nat : y % D = (i + g) % D := by
    have hz : (y : ℤ) % (D : ℤ) = ((i + g : ℕ) : ℤ) % (D : ℤ) := by
      rw [hy_mod, Int.add_emod, hm_mul_mod, ← Int.add_emod]
      have hx_cast : (x : ℤ) % (D : ℤ) = (i : ℤ) % (D : ℤ) := by
        dsimp only [x]; rw [Int.natCast_mod, Int.emod_emod]
      rw [Int.add_emod, hx_cast, ← Int.add_emod, Nat.cast_add]
    exact_mod_cast hz
  have h1 : w[i]'(by omega) = w[x]'(hx_lt.trans_le hD_le) := hD.getElem_eq_mod i (by omega)
  have h2 : w[y]'(hy_lt.trans_le hD_le) = w[i + g]'hi :=
    hD.getElem_eq_of_mod_eq (hy_lt.trans_le hD_le) hi hmod_nat
  exact h1.trans (hwx_y.trans h2)

/-- Periodicity lemma for double palindromic periodicities: if `w` is a double palindromic
periodicity with parameters `(twoR₁, twoH₁)` and `(twoR₂, twoH₂)` and
`twoH₁ + twoH₂ - Nat.gcd (Int.natAbs ((twoR₂ : ℤ) - (twoR₁ : ℤ))) (Nat.gcd twoH₁ twoH₂) ≤ w.length`,
then `w` has period `Nat.gcd (Int.natAbs ((twoR₂ : ℤ) - (twoR₁ : ℤ))) (Nat.gcd twoH₁ twoH₂)`. -/
theorem hasPeriod_gcd_of_isDoublePalindromicPeriodicity {w : List α}
    {twoR₁ twoH₁ twoR₂ twoH₂ : ℕ}
    (h : IsDoublePalindromicPeriodicity w twoR₁ twoH₁ twoR₂ twoH₂)
    (hlen : twoH₁ + twoH₂ -
      Nat.gcd (Int.natAbs ((twoR₂ : ℤ) - (twoR₁ : ℤ))) (Nat.gcd twoH₁ twoH₂) ≤ w.length) :
    List.HasBoundedPeriod w
      (Nat.gcd (Int.natAbs ((twoR₂ : ℤ) - (twoR₁ : ℤ))) (Nat.gcd twoH₁ twoH₂)) := by
  have hD_pos : 0 < Nat.gcd twoH₁ twoH₂ :=
    Nat.gcd_pos_of_pos_left twoH₂ h.1.hasPeriod.pos
  have hg_le : Nat.gcd (Int.natAbs ((twoR₂ : ℤ) - (twoR₁ : ℤ))) (Nat.gcd twoH₁ twoH₂) ≤
      Nat.gcd twoH₁ twoH₂ :=
    Nat.gcd_le_right _ hD_pos
  exact hasPeriod_gcd_of_isDoublePalindromicPeriodicity_sharp h (by omega)

/-- Offset-preserving strengthening of the double palindromic periodicity lemma: `w` is a
palindromic periodicity of period `g` centered at `twoR₁` and at `twoR₂`. -/
theorem isPalindromicPeriodicityAt_gcd_of_isDoublePalindromicPeriodicity {w : List α}
    {twoR₁ twoH₁ twoR₂ twoH₂ : ℕ}
    (h : IsDoublePalindromicPeriodicity w twoR₁ twoH₁ twoR₂ twoH₂)
    (hlen : twoH₁ + twoH₂ - Nat.gcd twoH₁ twoH₂ ≤ w.length) :
    let g := Nat.gcd (Int.natAbs ((twoR₂ : ℤ) - (twoR₁ : ℤ))) (Nat.gcd twoH₁ twoH₂)
    IsPalindromicPeriodicityAt w (twoR₁ : ℤ) g ∧
      IsPalindromicPeriodicityAt w (twoR₂ : ℤ) g := by
  intro g
  have hg := hasPeriod_gcd_of_isDoublePalindromicPeriodicity_sharp h hlen
  have hdvd₁ : g ∣ twoH₁ := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hdvd₂ : g ∣ twoH₂ := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  exact ⟨isPalindromicPeriodicityAt_of_dvd_hasPeriod h.1 hg hdvd₁,
    isPalindromicPeriodicityAt_of_dvd_hasPeriod h.2 hg hdvd₂⟩

/-- Palindromic-periodicity consequence for a double palindromic periodicity: `w` is a palindromic
periodicity of period `g = Nat.gcd (Int.natAbs ((twoR₂ : ℤ) - (twoR₁ : ℤ))) (Nat.gcd twoH₁ twoH₂)`.
-/
theorem isPalindromicPeriodicityOfPeriod_gcd_of_isDoublePalindromicPeriodicity {w : List α}
    {twoR₁ twoH₁ twoR₂ twoH₂ : ℕ}
    (h : IsDoublePalindromicPeriodicity w twoR₁ twoH₁ twoR₂ twoH₂)
    (hlen : twoH₁ + twoH₂ -
      Nat.gcd (Int.natAbs ((twoR₂ : ℤ) - (twoR₁ : ℤ))) (Nat.gcd twoH₁ twoH₂) ≤ w.length) :
    IsPalindromicPeriodicityOfPeriod w
      (Nat.gcd (Int.natAbs ((twoR₂ : ℤ) - (twoR₁ : ℤ))) (Nat.gcd twoH₁ twoH₂)) := by
  have hD_pos : 0 < Nat.gcd twoH₁ twoH₂ := Nat.gcd_pos_of_pos_left twoH₂ h.1.hasPeriod.pos
  have hg_le := Nat.gcd_le_right (Int.natAbs ((twoR₂ : ℤ) - (twoR₁ : ℤ))) hD_pos
  have hat := (isPalindromicPeriodicityAt_gcd_of_isDoublePalindromicPeriodicity h
    (by omega)).1
  exact isPalindromicPeriodicityOfPeriod_iff_exists_isPalindromicPeriodicityWith.mpr
    ⟨_, isPalindromicPeriodicityAt_iff.mp hat⟩

private lemma gcd_diff_normalizeOffset_eq {twoR₁ twoR₂ : ℤ} {twoH₁ twoH₂ : ℕ}
    (h1 : 0 < twoH₁) (h2 : 0 < twoH₂) :
    Nat.gcd (Int.natAbs ((normalizeOffset twoR₂ twoH₂ : ℤ) -
        (normalizeOffset twoR₁ twoH₁ : ℤ))) (Nat.gcd twoH₁ twoH₂) =
      Nat.gcd (Int.natAbs (twoR₂ - twoR₁)) (Nat.gcd twoH₁ twoH₂) := by
  set D := Nat.gcd twoH₁ twoH₂
  refine gcd_natAbs_congr' ?_
  have hdvd₁ : (D : ℤ) ∣ (twoH₁ : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hdvd₂ : (D : ℤ) ∣ (twoH₂ : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hm₁ : (normalizeOffset twoR₁ twoH₁ : ℤ) % (D : ℤ) = twoR₁ % (D : ℤ) := by
    have h := congrArg (· % (D : ℤ)) (normalizeOffset_mod (twoR := twoR₁) h1)
    rwa [Int.emod_emod_of_dvd _ hdvd₁, Int.emod_emod_of_dvd _ hdvd₁] at h
  have hm₂ : (normalizeOffset twoR₂ twoH₂ : ℤ) % (D : ℤ) = twoR₂ % (D : ℤ) := by
    have h := congrArg (· % (D : ℤ)) (normalizeOffset_mod (twoR := twoR₂) h2)
    rwa [Int.emod_emod_of_dvd _ hdvd₂, Int.emod_emod_of_dvd _ hdvd₂] at h
  rw [Int.sub_emod, hm₁, hm₂, ← Int.sub_emod]

/-- Periodicity lemma for double palindromic periodicities with arbitrary integer doubled offsets
(`IsDoublePalindromicPeriodicityAt`). -/
theorem hasPeriod_gcd_of_isDoublePalindromicPeriodicityAt {w : List α}
    {twoR₁ : ℤ} {twoH₁ : ℕ} {twoR₂ : ℤ} {twoH₂ : ℕ}
    (h : IsDoublePalindromicPeriodicityAt w twoR₁ twoH₁ twoR₂ twoH₂)
    (hlen : twoH₁ + twoH₂ - Nat.gcd twoH₁ twoH₂ ≤ w.length) :
    List.HasBoundedPeriod w (Nat.gcd (Int.natAbs (twoR₂ - twoR₁)) (Nat.gcd twoH₁ twoH₂)) := by
  have h1 := h.1.hasPeriod.pos
  have h2 := h.2.hasPeriod.pos
  have hnorm : IsDoublePalindromicPeriodicity w
      (normalizeOffset twoR₁ twoH₁) twoH₁ (normalizeOffset twoR₂ twoH₂) twoH₂ :=
    ⟨h.1, h.2⟩
  rw [← gcd_diff_normalizeOffset_eq h1 h2]
  exact hasPeriod_gcd_of_isDoublePalindromicPeriodicity_sharp hnorm hlen

/-- Palindromic-periodicity version of the periodicity lemma for arbitrary integer doubled offsets.
-/
theorem isPalindromicPeriodicityOfPeriod_gcd_of_isDoublePalindromicPeriodicityAt {w : List α}
    {twoR₁ : ℤ} {twoH₁ : ℕ} {twoR₂ : ℤ} {twoH₂ : ℕ}
    (h : IsDoublePalindromicPeriodicityAt w twoR₁ twoH₁ twoR₂ twoH₂)
    (hlen : twoH₁ + twoH₂ -
      Nat.gcd (Int.natAbs (twoR₂ - twoR₁)) (Nat.gcd twoH₁ twoH₂) ≤ w.length) :
    IsPalindromicPeriodicityOfPeriod w
      (Nat.gcd (Int.natAbs (twoR₂ - twoR₁)) (Nat.gcd twoH₁ twoH₂)) := by
  have h1 := h.1.hasPeriod.pos
  have h2 := h.2.hasPeriod.pos
  have hnorm : IsDoublePalindromicPeriodicity w
      (normalizeOffset twoR₁ twoH₁) twoH₁ (normalizeOffset twoR₂ twoH₂) twoH₂ :=
    ⟨h.1, h.2⟩
  rw [← gcd_diff_normalizeOffset_eq h1 h2] at hlen ⊢
  exact isPalindromicPeriodicityOfPeriod_gcd_of_isDoublePalindromicPeriodicity hnorm hlen

/-- Witness showing that the largest-essential-center reduction can produce an empty purported
`g'`-word: on the length-`17` word `w` with `twoR₁ = 1, twoH₁ = 8, twoR₂ = 5, twoH₂ = 12`
(`g = 4`), `i = (17 + 1 - 1) / 8 = 2` gives prefix length `L = 1 + 2 * 8 - 1 = 16`, for which
`gcd(1 + 2 * 8 - 5, 12) = 12 = twoH₂`, leaving `twoH₂ - 12 = 0` (`¬ IsGWord w 5 12 0 0`). -/
lemma theorem_3_7_proof_gap_witness :
    let w : List (Fin 2) := [0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0]
    let i := (w.length + 1 - 1) / 8
    let L := 1 + i * 8 - 1
    let g' := Nat.gcd (Int.natAbs ((1 : ℤ) + (i : ℤ) * 8 - 5)) 12
    w.length = 17 ∧
      IsDoublePalindromicPeriodicity w 1 8 5 12 ∧
      L = 16 ∧ L < w.length ∧
      g' = 12 ∧ 12 - g' = 0 ∧
      ¬ IsGWord w 5 12 0 (12 - g') := by
  decide

end PeriodicityLemma

section FineWilfAndTables

variable {α : Type*}

/-- Counterexample to the reversed divisibility condition `(twoR₂ - twoR₁) ∣ twoH₁ / 2` and
`(twoR₂ - twoR₁) ∣ twoH₂ / 2`: on `w` of length `18` (`twoR₁ = 2, twoH₁ = 8, twoR₂ = 4,
twoH₂ = 12`), `twoR₂ - twoR₁ = 2` divides both `h₁ = 4` and `h₂ = 6`, yet
`Nat.gcd (Int.natAbs (4 - 2)) (Nat.gcd 8 12) = 2 ≠ 4 = Nat.gcd 8 12`. -/
lemma fine_wilf_specialization_reversed_dvd_counterexample :
    let w : List (Fin 2) := [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]
    IsDoublePalindromicPeriodicity w 2 8 4 12 ∧
      (4 - 2) ∣ (8 / 2) ∧ (4 - 2) ∣ (12 / 2) ∧
      Nat.gcd (Int.natAbs ((4 : ℤ) - 2)) (Nat.gcd 8 12) ≠ Nat.gcd 8 12 := by
  decide

/-- Repaired Fine–Wilf specialization: if `Nat.gcd twoH₁ twoH₂` divides
`Int.natAbs ((twoR₂ : ℤ) - (twoR₁ : ℤ))`, then the double palindromic periodicity lemma
specializes directly to period `Nat.gcd twoH₁ twoH₂` at threshold
`twoH₁ + twoH₂ - Nat.gcd twoH₁ twoH₂ ≤ w.length`. -/
theorem doublePalindromicPeriodicity_fineWilf_specialization {w : List α}
    {twoR₁ twoH₁ twoR₂ twoH₂ : ℕ}
    (h : IsDoublePalindromicPeriodicity w twoR₁ twoH₁ twoR₂ twoH₂)
    (hdvd : Nat.gcd twoH₁ twoH₂ ∣ Int.natAbs ((twoR₂ : ℤ) - (twoR₁ : ℤ)))
    (hlen : twoH₁ + twoH₂ - Nat.gcd twoH₁ twoH₂ ≤ w.length) :
    Nat.gcd (Int.natAbs ((twoR₂ : ℤ) - (twoR₁ : ℤ))) (Nat.gcd twoH₁ twoH₂) =
        Nat.gcd twoH₁ twoH₂ ∧
      List.HasBoundedPeriod w (Nat.gcd twoH₁ twoH₂) ∧
      IsPalindromicPeriodicityOfPeriod w (Nat.gcd twoH₁ twoH₂) := by
  have hgcd : Nat.gcd (Int.natAbs ((twoR₂ : ℤ) - (twoR₁ : ℤ))) (Nat.gcd twoH₁ twoH₂) =
      Nat.gcd twoH₁ twoH₂ :=
    Nat.gcd_eq_right hdvd
  have hper := hasPeriod_gcd_of_isDoublePalindromicPeriodicity_sharp h hlen
  have hpp := isPalindromicPeriodicityOfPeriod_gcd_of_isDoublePalindromicPeriodicity h
    (by rwa [hgcd])
  rw [hgcd] at hper hpp
  exact ⟨hgcd, hper, hpp⟩

private lemma minimalPeriod_eq_of_Ico {w : List α} {p : ℕ}
    (hp : List.HasBoundedPeriod w p)
    (hnone : ∀ q ∈ Finset.Ico 1 p, ¬ List.HasBoundedPeriod w q) :
    List.minimalPeriod w = p := by
  refine le_antisymm (List.minimalPeriod_le hp) ?_
  have hmp := List.hasBoundedPeriod_minimalPeriod ⟨p, hp⟩
  by_contra hlt
  exact hnone (List.minimalPeriod w) (Finset.mem_Ico.mpr ⟨hmp.pos, by omega⟩) hmp

/-- Same-parity witnesses (`twoH₁ = 8`, `twoH₂ = 12`, `gcd = 4`): verifies sharpness of the
bound `16` at `(twoR₁, twoR₂) = (0, 4)` (`L = 16` gives period `4`, `L = 15` achieves minimal
period `8`) and minimal-period witnesses at `(0, 0), L = 12` (`4`), `(4, 0), L = 13` (`8`),
`(6, 2), L = 14` (`8`), and `(2, 10), L = 12` (`8`). -/
lemma table_1_witnesses :
    let w02_16 : List (Fin 3) := [0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2]
    let w02_15 : List (Fin 4) := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0]
    let w00_12 : List (Fin 3) := [0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2]
    let w20_13 : List (Fin 4) := [0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 2, 0]
    let w31_14 : List (Fin 4) := [0, 1, 2, 1, 0, 1, 3, 1, 0, 1, 2, 1, 0, 1]
    let w15_12 : List (Fin 4) := [0, 1, 2, 1, 3, 1, 2, 1, 0, 1, 2, 1]
    (w02_16.length = 16 ∧ IsDoublePalindromicPeriodicityAt w02_16 0 8 4 12 ∧
        List.minimalPeriod w02_16 = 4) ∧
      (w02_15.length = 15 ∧ IsDoublePalindromicPeriodicityAt w02_15 0 8 4 12 ∧
        List.minimalPeriod w02_15 = 8) ∧
      (w00_12.length = 12 ∧ IsDoublePalindromicPeriodicityAt w00_12 0 8 0 12 ∧
        List.minimalPeriod w00_12 = 4) ∧
      (w20_13.length = 13 ∧ IsDoublePalindromicPeriodicityAt w20_13 4 8 0 12 ∧
        List.minimalPeriod w20_13 = 8) ∧
      (w31_14.length = 14 ∧ IsDoublePalindromicPeriodicityAt w31_14 6 8 2 12 ∧
        List.minimalPeriod w31_14 = 8) ∧
      (w15_12.length = 12 ∧ IsDoublePalindromicPeriodicityAt w15_12 2 8 10 12 ∧
        List.minimalPeriod w15_12 = 8) := by
  refine ⟨⟨rfl, by decide, minimalPeriod_eq_of_Ico (by decide) (by decide)⟩,
    ⟨rfl, by decide, minimalPeriod_eq_of_Ico (by decide) (by decide)⟩,
    ⟨rfl, by decide, minimalPeriod_eq_of_Ico (by decide) (by decide)⟩,
    ⟨rfl, by decide, minimalPeriod_eq_of_Ico (by decide) (by decide)⟩,
    ⟨rfl, by decide, minimalPeriod_eq_of_Ico (by decide) (by decide)⟩,
    ⟨rfl, by decide, minimalPeriod_eq_of_Ico (by decide) (by decide)⟩⟩

/-- Universal non-sharpness at `(twoR₁, twoR₂) = (0, 0)` and length `12`: every length-`12` word
satisfying `IsDoublePalindromicPeriodicityAt w 0 8 0 12` already has period `4`. -/
theorem table_1_nonsharp_zero_zero_twelve {w : List α} (hlen : w.length = 12)
    (h : IsDoublePalindromicPeriodicityAt w 0 8 0 12) :
    List.HasBoundedPeriod w 4 := by
  have hw₁ : IsPalindromicPeriodicityWith w 8 8 := by
    have h1 := h.1
    rw [isPalindromicPeriodicityAt_iff, show normalizeOffset 0 8 = 8 by decide] at h1
    exact h1
  have hw₂ : IsPalindromicPeriodicityWith w 12 12 := by
    have h2 := h.2
    rw [isPalindromicPeriodicityAt_iff, show normalizeOffset 0 12 = 12 by decide] at h2
    exact h2
  have h04 : w[0]'(by omega) = w[4]'(by omega) :=
    (getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hw₁ (i := 0) (j := 6)
      (by omega) (by omega) (by decide)).trans
      (getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hw₂ (i := 6) (j := 4)
        (by omega) (by omega) (by decide))
  have h15 : w[1]'(by omega) = w[5]'(by omega) :=
    getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hw₁ (i := 1) (j := 5)
      (by omega) (by omega) (by decide)
  have h26 : w[2]'(by omega) = w[6]'(by omega) :=
    (getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hw₁ (i := 2) (j := 4)
      (by omega) (by omega) (by decide)).trans
      (getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hw₂ (i := 4) (j := 6)
        (by omega) (by omega) (by decide))
  have h37 : w[3]'(by omega) = w[7]'(by omega) :=
    getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hw₂ (i := 3) (j := 7)
      (by omega) (by omega) (by decide)
  have h48 : w[4]'(by omega) = w[8]'(by omega) :=
    h04.symm.trans (hw₁.hasPeriod.getElem_eq_add (i := 0) (by omega))
  have h59 : w[5]'(by omega) = w[9]'(by omega) :=
    h15.symm.trans (hw₁.hasPeriod.getElem_eq_add (i := 1) (by omega))
  have h610 : w[6]'(by omega) = w[10]'(by omega) :=
    h26.symm.trans (hw₁.hasPeriod.getElem_eq_add (i := 2) (by omega))
  have h711 : w[7]'(by omega) = w[11]'(by omega) :=
    h37.symm.trans (hw₁.hasPeriod.getElem_eq_add (i := 3) (by omega))
  refine List.hasBoundedPeriod_iff_getElem.mpr ⟨by omega, by omega, fun i hi ↦ ?_⟩
  have hmod : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hmod with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h04
  · exact h15
  · exact h26
  · exact h37
  · exact h48
  · exact h59
  · exact h610
  · exact h711

/-- Alternating-parity witnesses (`twoH₁ = 8`, `twoH₂ = 12`, `gcd = 2`): words at
`(twoR₁, twoR₂) = (0, 2)` of lengths `13` and `12` achieve minimal period `2`. -/
lemma table_2_witnesses :
    let w01_13 : List (Fin 2) := [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]
    let w01_12 : List (Fin 2) := [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]
    (w01_13.length = 13 ∧ IsDoublePalindromicPeriodicityAt w01_13 0 8 2 12 ∧
        List.minimalPeriod w01_13 = 2) ∧
      (w01_12.length = 12 ∧ IsDoublePalindromicPeriodicityAt w01_12 0 8 2 12 ∧
        List.minimalPeriod w01_12 = 2) :=
  ⟨⟨rfl, by decide, minimalPeriod_eq_of_Ico (by decide) (by decide)⟩,
    ⟨rfl, by decide, minimalPeriod_eq_of_Ico (by decide) (by decide)⟩⟩

/-- Universal non-sharpness at `(twoR₁, twoR₂) = (0, 2)` and length `12`: every length-`12` word
satisfying `IsDoublePalindromicPeriodicityAt w 0 8 2 12` already has period `2`. -/
theorem table_2_nonsharp_zero_one_twelve {w : List α} (hlen : w.length = 12)
    (h : IsDoublePalindromicPeriodicityAt w 0 8 2 12) :
    List.HasBoundedPeriod w 2 := by
  have hw₁ : IsPalindromicPeriodicityWith w 8 8 := by
    have h1 := h.1
    rw [isPalindromicPeriodicityAt_iff, show normalizeOffset 0 8 = 8 by decide] at h1
    exact h1
  have hw₂ : IsPalindromicPeriodicityWith w 2 12 := by
    have h2 := h.2
    rw [isPalindromicPeriodicityAt_iff, show normalizeOffset 2 12 = 2 by decide] at h2
    exact h2
  have he02 : w[0]'(by omega) = w[2]'(by omega) :=
    (hw₁.hasPeriod.getElem_eq_add (i := 0) (by omega)).trans
      ((getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hw₂ (i := 8) (j := 4)
        (by omega) (by omega) (by decide)).trans
        (getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hw₁ (i := 4) (j := 2)
          (by omega) (by omega) (by decide)))
  have he24 : w[2]'(by omega) = w[4]'(by omega) :=
    getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hw₁ (i := 2) (j := 4)
      (by omega) (by omega) (by decide)
  have he46 : w[4]'(by omega) = w[6]'(by omega) :=
    he24.symm.trans (he02.symm.trans
      (getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hw₁ (i := 0) (j := 6)
        (by omega) (by omega) (by decide)))
  have he68 : w[6]'(by omega) = w[8]'(by omega) :=
    (getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hw₁ (i := 6) (j := 0)
      (by omega) (by omega) (by decide)).trans
      (hw₁.hasPeriod.getElem_eq_add (i := 0) (by omega))
  have he810 : w[8]'(by omega) = w[10]'(by omega) :=
    (getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hw₂ (i := 8) (j := 4)
      (by omega) (by omega) (by decide)).trans
      (he24.symm.trans (hw₁.hasPeriod.getElem_eq_add (i := 2) (by omega)))
  have ho13 : w[1]'(by omega) = w[3]'(by omega) :=
    (getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hw₂ (i := 1) (j := 11)
      (by omega) (by omega) (by decide)).trans
      (hw₁.hasPeriod.getElem_eq_add (i := 3) (by omega)).symm
  have ho35 : w[3]'(by omega) = w[5]'(by omega) :=
    (ho13.symm).trans
      (getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hw₁ (i := 1) (j := 5)
        (by omega) (by omega) (by decide))
  have ho57 : w[5]'(by omega) = w[7]'(by omega) :=
    getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hw₂ (i := 5) (j := 7)
      (by omega) (by omega) (by decide)
  have ho79 : w[7]'(by omega) = w[9]'(by omega) :=
    ho57.symm.trans (ho35.symm.trans (ho13.symm.trans
      (hw₁.hasPeriod.getElem_eq_add (i := 1) (by omega))))
  have ho911 : w[9]'(by omega) = w[11]'(by omega) :=
    (hw₁.hasPeriod.getElem_eq_add (i := 1) (by omega)).symm.trans
      (getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hw₂ (i := 1) (j := 11)
        (by omega) (by omega) (by decide))
  refine List.hasBoundedPeriod_iff_getElem.mpr ⟨by omega, by omega, fun i hi ↦ ?_⟩
  have hmod : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases hmod with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact he02
  · exact ho13
  · exact he24
  · exact ho35
  · exact he46
  · exact ho57
  · exact he68
  · exact ho79
  · exact he810
  · exact ho911

/-- Any word shorter than `12` (`twoH₂`) cannot satisfy `IsDoublePalindromicPeriodicityAt` with
`twoH₁ = 8` and `twoH₂ = 12`, so shorter parameter combinations represent truncated factors
rather than full double palindromic periodicities. -/
lemma table_short_lengths_not_full_doublePalindromicPeriodicity {w : List α}
    {twoR₁ twoR₂ : ℤ} (hlt : w.length < 12) :
    ¬ IsDoublePalindromicPeriodicityAt w twoR₁ 8 twoR₂ 12 := by
  intro h
  have := h.2.twoH_le_length
  omega

private def dppSymEdge (twoR₁ twoH₁ twoR₂ twoH₂ i j : ℕ) : Bool :=
  (decide (i + twoH₁ = j ∨ j + twoH₁ = i)) ||
  (decide (i + twoH₂ = j ∨ j + twoH₂ = i)) ||
  (decide (((i : ℤ) + (j : ℤ)) % (twoH₁ : ℤ) = ((twoR₁ : ℤ) - 2) % (twoH₁ : ℤ))) ||
  (decide (((i : ℤ) + (j : ℤ)) % (twoH₂ : ℤ) = ((twoR₂ : ℤ) - 2) % (twoH₂ : ℤ)))

private def dppPath3 (L twoR₁ twoH₁ twoR₂ twoH₂ a b : ℕ) : Bool :=
  dppSymEdge twoR₁ twoH₁ twoR₂ twoH₂ a b ||
  (List.range L).any (fun k ↦
    dppSymEdge twoR₁ twoH₁ twoR₂ twoH₂ a k && dppSymEdge twoR₁ twoH₁ twoR₂ twoH₂ k b) ||
  (List.range L).any (fun k₁ ↦
    (List.range L).any (fun k₂ ↦
      dppSymEdge twoR₁ twoH₁ twoR₂ twoH₂ a k₁ &&
      dppSymEdge twoR₁ twoH₁ twoR₂ twoH₂ k₁ k₂ &&
      dppSymEdge twoR₁ twoH₁ twoR₂ twoH₂ k₂ b))

private def dppCheckPeriod (L twoR₁ twoH₁ twoR₂ twoH₂ p : ℕ) : Bool :=
  decide (0 < p ∧ p ≤ L) &&
  (List.range (L - p)).all (fun i ↦ dppPath3 L twoR₁ twoH₁ twoR₂ twoH₂ i (i + p))

private lemma getElem_eq_of_dppSymEdge {w : List α}
    {twoR₁ twoH₁ twoR₂ twoH₂ i j : ℕ}
    (hw₁ : IsPalindromicPeriodicityWith w twoR₁ twoH₁)
    (hw₂ : IsPalindromicPeriodicityWith w twoR₂ twoH₂)
    (hi : i < w.length) (hj : j < w.length)
    (he : dppSymEdge twoR₁ twoH₁ twoR₂ twoH₂ i j = true) :
    w[i] = w[j] := by
  simp only [dppSymEdge, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with ((h1 | h2) | h3) | h4
  · rcases h1 with rfl | rfl
    · exact hw₁.hasPeriod.getElem_eq_add hj
    · exact (hw₁.hasPeriod.getElem_eq_add hi).symm
  · rcases h2 with rfl | rfl
    · exact hw₂.hasPeriod.getElem_eq_add hj
    · exact (hw₂.hasPeriod.getElem_eq_add hi).symm
  · exact getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hw₁ hi hj h3
  · exact getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hw₂ hi hj h4

private lemma getElem_eq_of_dppPath3 {w : List α}
    {L twoR₁ twoH₁ twoR₂ twoH₂ a b : ℕ}
    (hlen : w.length = L)
    (hw₁ : IsPalindromicPeriodicityWith w twoR₁ twoH₁)
    (hw₂ : IsPalindromicPeriodicityWith w twoR₂ twoH₂)
    (ha : a < L) (hb : b < L)
    (hp : dppPath3 L twoR₁ twoH₁ twoR₂ twoH₂ a b = true) :
    w[a]'(hlen ▸ ha) = w[b]'(hlen ▸ hb) := by
  simp only [dppPath3, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range] at hp
  rcases hp with (h1 | ⟨k, hk, e1, e2⟩) | ⟨k₁, hk₁, k₂, hk₂, ⟨e1, e2⟩, e3⟩
  · exact getElem_eq_of_dppSymEdge hw₁ hw₂ (hlen ▸ ha) (hlen ▸ hb) h1
  · exact (getElem_eq_of_dppSymEdge hw₁ hw₂ (hlen ▸ ha) (hlen ▸ hk) e1).trans
      (getElem_eq_of_dppSymEdge hw₁ hw₂ (hlen ▸ hk) (hlen ▸ hb) e2)
  · exact (getElem_eq_of_dppSymEdge hw₁ hw₂ (hlen ▸ ha) (hlen ▸ hk₁) e1).trans
      ((getElem_eq_of_dppSymEdge hw₁ hw₂ (hlen ▸ hk₁) (hlen ▸ hk₂) e2).trans
        (getElem_eq_of_dppSymEdge hw₁ hw₂ (hlen ▸ hk₂) (hlen ▸ hb) e3))

private lemma hasPeriod_of_dppCheckPeriod {w : List α}
    {L twoR₁ twoH₁ twoR₂ twoH₂ p : ℕ}
    (hlen : w.length = L)
    (hw₁ : IsPalindromicPeriodicityWith w twoR₁ twoH₁)
    (hw₂ : IsPalindromicPeriodicityWith w twoR₂ twoH₂)
    (hc : dppCheckPeriod L twoR₁ twoH₁ twoR₂ twoH₂ p = true) :
    List.HasBoundedPeriod w p := by
  simp only [dppCheckPeriod, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hc
  rcases hc with ⟨⟨hp_pos, hp_le⟩, hall⟩
  refine List.hasBoundedPeriod_iff_getElem.mpr ⟨hp_pos, hlen ▸ hp_le, fun i hi ↦ ?_⟩
  have hi_lt : i < L - p := by omega
  exact getElem_eq_of_dppPath3 hlen hw₁ hw₂ (by omega) (by omega) (hall i hi_lt)

private lemma isPalindromicPeriodicityWith_take {w : List α} {twoR twoH L : ℕ}
    (h : IsPalindromicPeriodicityWith w twoR twoH) (hL1 : twoH ≤ L) (hL2 : L ≤ w.length) :
    IsPalindromicPeriodicityWith (w.take L) twoR twoH := by
  have h1 := h.one_le_twoR
  have h2 := h.twoR_le_twoH
  refine ⟨h1, h2, by rw [List.length_take_of_le hL2]; exact hL1, ?_, ?_, h.hasPeriod.take hL1⟩
  · rw [List.take_take, Nat.min_eq_left (by omega)]
    exact h.palindrome_prefix
  · rw [← List.drop_take, List.take_take, Nat.min_eq_left hL1, List.drop_take]
    exact h.palindrome_infix

private lemma hasPeriod_of_dpp_prefix_dvd {w : List α}
    {L twoR₁ twoH₁ twoR₂ twoH₂ p : ℕ}
    (hL : L ≤ w.length) (hH₁ : twoH₁ ≤ L) (hH₂ : twoH₂ ≤ L)
    (hdvd : p ∣ twoH₂)
    (hw₁ : IsPalindromicPeriodicityWith w twoR₁ twoH₁)
    (hw₂ : IsPalindromicPeriodicityWith w twoR₂ twoH₂)
    (hc : dppCheckPeriod L twoR₁ twoH₁ twoR₂ twoH₂ p = true) :
    List.HasBoundedPeriod w p := by
  have hp_take : List.HasBoundedPeriod (w.take L) p :=
    hasPeriod_of_dppCheckPeriod (List.length_take_of_le hL)
      (isPalindromicPeriodicityWith_take hw₁ hH₁ hL)
      (isPalindromicPeriodicityWith_take hw₂ hH₂ hL) hc
  exact hasPeriod_of_infix_dvd hw₂.hasPeriod (List.take_prefix L w).isInfix
    (by rw [List.length_take_of_le hL]; exact hH₂) hp_take hdvd

private lemma minimalPeriod_witness_spec {w : List α}
    {twoR₁ twoR₂ : ℤ} {L p : ℕ}
    (hlen : w.length = L)
    (hdpp : IsDoublePalindromicPeriodicityAt w twoR₁ 8 twoR₂ 12)
    (hp : List.HasBoundedPeriod w p)
    (hnone : ∀ q ∈ Finset.Ico 1 p, ¬ List.HasBoundedPeriod w q) :
    w.length = L ∧ IsDoublePalindromicPeriodicityAt w twoR₁ 8 twoR₂ 12 ∧
      List.minimalPeriod w = p :=
  ⟨hlen, hdpp, minimalPeriod_eq_of_Ico hp hnone⟩

/-- Least period formula across all same-parity offset pairs `r₁ < 4`, `r₂ < 6` (`Even (r₁ + r₂)`)
for half-periods `h₁ = 4, h₂ = 6` (`twoH₁ = 8, twoH₂ = 12`) and word lengths `12 ≤ L ≤ 16`:
period `8` on `(0, 2)` for `L ≤ 15`, `(1, 5)` for `L = 12`, `(2, 0)` for `L ≤ 13`, and `(3, 1)`
for `L ≤ 14`, and period `4` everywhere else. -/
def table1ExpectedPeriod (r₁ r₂ L : ℕ) : ℕ :=
  if (r₁ = 0 ∧ r₂ = 2 ∧ L ≤ 15) ∨
     (r₁ = 1 ∧ r₂ = 5 ∧ L = 12) ∨
     (r₁ = 2 ∧ r₂ = 0 ∧ L ≤ 13) ∨
     (r₁ = 3 ∧ r₂ = 1 ∧ L ≤ 14) then 8 else 4

lemma table1ExpectedPeriod_def (r₁ r₂ L : ℕ) :
    table1ExpectedPeriod r₁ r₂ L =
      if (r₁ = 0 ∧ r₂ = 2 ∧ L ≤ 15) ∨
         (r₁ = 1 ∧ r₂ = 5 ∧ L = 12) ∨
         (r₁ = 2 ∧ r₂ = 0 ∧ L ≤ 13) ∨
         (r₁ = 3 ∧ r₂ = 1 ∧ L ≤ 14) then 8 else 4 :=
  rfl

/-- Universal period bound across all `60` same-parity cells (`r₁ < 4`, `r₂ < 6`, `Even (r₁ + r₂)`,
`12 ≤ w.length ≤ 16`) for `twoH₁ = 8`, `twoH₂ = 12`: every word satisfying
`IsDoublePalindromicPeriodicityAt w (2 * r₁) 8 (2 * r₂) 12` has period
`table1ExpectedPeriod r₁ r₂ w.length`. -/
theorem table_1_hasPeriod {w : List α} {r₁ r₂ : ℕ}
    (hr₁ : r₁ < 4) (hr₂ : r₂ < 6) (heven : Even (r₁ + r₂))
    (hlen_lo : 12 ≤ w.length) (hlen_hi : w.length ≤ 16)
    (h : IsDoublePalindromicPeriodicityAt w (2 * (r₁ : ℤ)) 8 (2 * (r₂ : ℤ)) 12) :
    List.HasBoundedPeriod w (table1ExpectedPeriod r₁ r₂ w.length) := by
  rcases h with ⟨h1, h2⟩
  have h1' := isPalindromicPeriodicityAt_iff.mp h1
  have h2' := isPalindromicPeriodicityAt_iff.mp h2
  by_cases hL16 : w.length = 16
  · have hper4 : List.HasBoundedPeriod w 4 := by
      have hg := hasPeriod_gcd_of_isDoublePalindromicPeriodicityAt ⟨h1, h2⟩
        (by rw [hL16]; decide)
      have hgcd : Nat.gcd (Int.natAbs (2 * (r₂ : ℤ) - 2 * (r₁ : ℤ))) (Nat.gcd 8 12) = 4 := by
        have hc1 : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 ∨ r₁ = 3 := by omega
        have hc2 : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 ∨ r₂ = 3 ∨ r₂ = 4 ∨ r₂ = 5 := by omega
        rcases hc1 with rfl | rfl | rfl | rfl <;>
          rcases hc2 with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          try (exfalso; revert heven; decide)
        all_goals decide
      rwa [hgcd] at hg
    have hexp : table1ExpectedPeriod r₁ r₂ w.length = 4 := by
      simp only [table1ExpectedPeriod, hL16]
      split_ifs with hbad
      · exfalso; omega
      · rfl
    rwa [hexp]
  · have hL : w.length = 12 ∨ w.length = 13 ∨ w.length = 14 ∨ w.length = 15 := by omega
    have hc1 : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 ∨ r₁ = 3 := by omega
    have hc2 : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 ∨ r₂ = 3 ∨ r₂ = 4 ∨ r₂ = 5 := by omega
    rcases hc1 with rfl | rfl | rfl | rfl <;>
      rcases hc2 with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      try (exfalso; revert heven; decide)
    all_goals
      rcases hL with hlen_eq | hlen_eq | hlen_eq | hlen_eq <;>
      · rw [hlen_eq]
        exact hasPeriod_of_dppCheckPeriod hlen_eq h1' h2' (by decide)

private def table1BaseWord (r₁ r₂ L : ℕ) : List (Fin 4) :=
  if r₁ = 0 ∧ r₂ = 2 ∧ L ≤ 15 then
    ([0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0] : List (Fin 4)).take L
  else if r₁ = 1 ∧ r₂ = 5 ∧ L = 12 then
    [0, 1, 2, 1, 3, 1, 2, 1, 0, 1, 2, 1]
  else if r₁ = 2 ∧ r₂ = 0 ∧ L ≤ 13 then
    ([0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 2, 0] : List (Fin 4)).take L
  else if r₁ = 3 ∧ r₂ = 1 ∧ L ≤ 14 then
    ([0, 1, 2, 1, 0, 1, 3, 1, 0, 1, 2, 1, 0, 1] : List (Fin 4)).take L
  else if r₁ % 2 = 0 then
    ([0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2] : List (Fin 4)).take L
  else
    ([0, 1, 2, 1, 0, 1, 2, 1, 0, 1, 2, 1, 0, 1, 2, 1] : List (Fin 4)).take L

/-- Tightness witnesses across all `60` same-parity cells (`r₁ < 4`, `r₂ < 6`, `Even (r₁ + r₂)`,
`12 ≤ L ≤ 16`) for `twoH₁ = 8`, `twoH₂ = 12`: for every cell there exists a word over `Fin 4` of
length `L` satisfying `IsDoublePalindromicPeriodicityAt w (2 * r₁) 8 (2 * r₂) 12` whose exact
minimal period is `table1ExpectedPeriod r₁ r₂ L`. -/
theorem table_1_all_witnesses :
    ∀ r₁ ∈ Finset.range 4, ∀ r₂ ∈ Finset.range 6, Even (r₁ + r₂) →
      ∀ L ∈ Finset.Icc 12 16,
        ∃ w : List (Fin 4), w.length = L ∧
          IsDoublePalindromicPeriodicityAt w (2 * (r₁ : ℤ)) 8 (2 * (r₂ : ℤ)) 12 ∧
          List.minimalPeriod w = table1ExpectedPeriod r₁ r₂ L := by
  intro r₁ hr₁ r₂ hr₂ heven L hL
  refine ⟨table1BaseWord r₁ r₂ L, ?_⟩
  rw [Finset.mem_range] at hr₁ hr₂
  rw [Finset.mem_Icc] at hL
  have hc1 : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 ∨ r₁ = 3 := by omega
  have hc2 : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 ∨ r₂ = 3 ∨ r₂ = 4 ∨ r₂ = 5 := by omega
  have hcL : L = 12 ∨ L = 13 ∨ L = 14 ∨ L = 15 ∨ L = 16 := by omega
  rcases hc1 with rfl | rfl | rfl | rfl <;>
    rcases hc2 with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exfalso; revert heven; decide)
  all_goals
    rcases hcL with rfl | rfl | rfl | rfl | rfl <;>
      exact minimalPeriod_witness_spec (by decide) (by decide) (by decide) (by decide)

/-- Universal period-`2` theorem across all `12` opposite-parity offset pairs (`r₁ < 4`, `r₂ < 6`,
`Odd (r₁ + r₂)`) for `twoH₁ = 8`, `twoH₂ = 12`: every word of length `12 ≤ w.length` satisfying
`IsDoublePalindromicPeriodicityAt w (2 * r₁) 8 (2 * r₂) 12` has period `2`. -/
theorem table_2_hasPeriod_two {w : List α} {r₁ r₂ : ℕ}
    (hr₁ : r₁ < 4) (hr₂ : r₂ < 6) (hodd : Odd (r₁ + r₂))
    (hlen : 12 ≤ w.length)
    (h : IsDoublePalindromicPeriodicityAt w (2 * (r₁ : ℤ)) 8 (2 * (r₂ : ℤ)) 12) :
    List.HasBoundedPeriod w 2 := by
  rcases h with ⟨h1, h2⟩
  rw [isPalindromicPeriodicityAt_iff] at h1 h2
  have hc1 : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 ∨ r₁ = 3 := by omega
  have hc2 : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 ∨ r₂ = 3 ∨ r₂ = 4 ∨ r₂ = 5 := by omega
  rcases hc1 with rfl | rfl | rfl | rfl <;>
    rcases hc2 with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exfalso; revert hodd; decide)
  all_goals
    exact hasPeriod_of_dpp_prefix_dvd hlen (by decide) (by decide) (by decide)
      h1 h2 (by decide)

/-- Direct specialization of `table_2_hasPeriod_two` to `13 ≤ w.length`: every opposite-parity
double palindromic periodicity with `twoH₁ = 8`, `twoH₂ = 12` of length at least `13` has period
`2`. -/
theorem table_2_hasPeriod_two_of_thirteen_le {w : List α} {r₁ r₂ : ℕ}
    (hr₁ : r₁ < 4) (hr₂ : r₂ < 6) (hodd : Odd (r₁ + r₂))
    (hlen : 13 ≤ w.length)
    (h : IsDoublePalindromicPeriodicityAt w (2 * (r₁ : ℤ)) 8 (2 * (r₂ : ℤ)) 12) :
    List.HasBoundedPeriod w 2 :=
  table_2_hasPeriod_two hr₁ hr₂ hodd (by omega) h

/-- Tightness witnesses across all `84` opposite-parity cells (`r₁ < 4`, `r₂ < 6`, `Odd (r₁ + r₂)`,
`12 ≤ L ≤ 18`) for `twoH₁ = 8`, `twoH₂ = 12`: for every cell there exists a binary word over
`Fin 2` of length `L` satisfying `IsDoublePalindromicPeriodicityAt w (2 * r₁) 8 (2 * r₂) 12` whose
exact minimal period is `2`. -/
theorem table_2_all_witnesses :
    ∀ r₁ ∈ Finset.range 4, ∀ r₂ ∈ Finset.range 6, Odd (r₁ + r₂) →
      ∀ L ∈ Finset.Icc 12 18,
        ∃ w : List (Fin 2), w.length = L ∧
          IsDoublePalindromicPeriodicityAt w (2 * (r₁ : ℤ)) 8 (2 * (r₂ : ℤ)) 12 ∧
          List.minimalPeriod w = 2 := by
  intro r₁ hr₁ r₂ hr₂ hodd L hL
  refine ⟨([0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2)).take L, ?_⟩
  rw [Finset.mem_range] at hr₁ hr₂
  rw [Finset.mem_Icc] at hL
  have hc1 : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 ∨ r₁ = 3 := by omega
  have hc2 : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 ∨ r₂ = 3 ∨ r₂ = 4 ∨ r₂ = 5 := by omega
  have hcL : L = 12 ∨ L = 13 ∨ L = 14 ∨ L = 15 ∨ L = 16 ∨ L = 17 ∨ L = 18 := by omega
  rcases hc1 with rfl | rfl | rfl | rfl <;>
    rcases hc2 with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exfalso; revert hodd; decide)
  all_goals
    rcases hcL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact minimalPeriod_witness_spec (by decide) (by decide) (by decide) (by decide)

end FineWilfAndTables

end Papers.arxiv_2402_05381
