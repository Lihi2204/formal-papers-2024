module

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2410_02032.ComplexityTech
public import Papers.arxiv_2410_02032.Defs
public import Papers.arxiv_2410_02032.EquivalenceClasses

import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Infix
import Mathlib.Tactic.FinCases

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrity, Otto Vaughn Osterman, "On
   the Factor Complexity Associated with a Family of Multidimensional Continued Fraction
   Algorithms", arXiv:2410.02032, https://arxiv.org/abs/2410.02032. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# High-Complexity TRIP Classes, Conjecture `conj:e-23-e`, and `13` vs. `31`

Formalization of Section 8 (Part 2: Theorems `th:large-complexity`, `th:13-vs-31`, and Conjecture
`conj:e-23-e`) of Garrity–Osterman (`arXiv:2410.02032`), proved under standard Lean axioms.

## Main declarations
* `th_large_complexity_sharp`: sharp 7-excluded complexity lower-bound theorem (`p_L(n) > 3n` for
  all 14 remaining TRIP equivalence classes, including `(e, e, 123)`).
* `th_large_complexity`: paper-verbatim 8-excluded corollary of `th_large_complexity_sharp`.
* `counterexample_large_complexity_e_e_123`: witness refuting excluding `T(e, e, 123)`.
* `ConjE23E`, `conjE23E_def`, `conjE23E_iff`: formal statement of Conjecture `conj:e-23-e`.
* `tripSubst1AltEEE`, `tripSubst1Alt`, `tripSubstAlt`: modified TRIP substitutions swapping
  `3 ↦ 13` to `3 ↦ 31` in `S₁(e, e, e)`.
* `revSubst_tripSubstAlt`, `counterexample_13_vs_31_twinning_fails`, `th_13_vs_31`: exact
  reversal/twinning law for `tripSubstAlt` (mapping to `tripSubstAltTwin`), counterexample to
  the paper's claim that twinning preserves `(S₀, S₁')`, and proof over all 32 non-degenerate
  conjugacy classes that all 18 non-degenerate TRIP classes attain `p_L(n) > 3n`.

## Formalization notes
* `th:large-complexity` (`L2104`) lists `T(e, e, 123)` among excluded maps, whereas Row 12
  (`L2126`) of its own proof table exhibits a witness for `(e, e, 123)` with `p_L(2) ≥ 7 > 6`.
* Proof of `th:13-vs-31` (`L2173`) claims twinning reduces the problem to 18 representatives,
  whereas reversal sends `(S₀, S₁')` to `(S₀', S₁)` (`counterexample_13_vs_31_twinning_fails`).
  The theorem statement itself holds and is proved across all 32 non-excluded conjugacy classes.
-/

public section

namespace Papers.arxiv_2410_02032

/-! ### 1. Finite Factor-Counting Infrastructure -/

private def fastSubstWord (σ : Fin 3 → List (Fin 3)) (w : List (Fin 3)) : List (Fin 3) :=
  w.flatMap σ

private def fastCodingWord (s0 s1 : Fin 3 → List (Fin 3)) : List (Fin 2) → List (Fin 3)
  | [] => [0]
  | b :: bs => fastSubstWord (if b = 0 then s0 else s1) (fastCodingWord s0 s1 bs)

private def factorSlices (w : List (Fin 3)) (n : ℕ) : List (List (Fin 3)) :=
  ((List.range (w.length + 1 - n)).map fun i ↦ (w.drop i).take n).dedup

private lemma fastCodingWord_eq_codingSubst (s0 s1 : Fin 3 → List (Fin 3))
    (sub : Fin 2 → Substitution (Fin 3)) (h0 : sub 0 = s0) (h1 : sub 1 = s1)
    (bits : List (Fin 2)) :
    let seq : ℕ → Fin 2 := fun k ↦ if h : k < bits.length then bits[k] else 0
    fastCodingWord s0 s1 bits = codingSubst (fun k ↦ sub (seq k)) bits.length 0 := by
  intro seq
  have hcs : ∀ (m : ℕ) (σ : ℕ → Substitution (Fin 3)),
      codingSubst σ (m + 1) = compSubst (σ 0) (codingSubst (fun r ↦ σ (r + 1)) m) := by
    intro m; induction m with
    | zero =>
      intro σ; rw [codingSubst_succ, codingSubst_zero]; funext c
      simp only [compSubst_apply, codingSubst_zero, substWord_apply]
      have hid : ∀ l : List (Fin 3), List.flatMap List.singleton l = l := fun l ↦ by
        induction l with | nil => rfl | cons _ _ ih => simp only [List.flatMap_cons, ih]; rfl
      rw [hid, show List.singleton c = [c] from rfl, List.flatMap_singleton]
    | succ m ihm =>
      intro σ; rw [codingSubst_succ, ihm, codingSubst_succ]; funext c
      simp only [compSubst_apply, substWord_compSubst]
  induction bits with
  | nil => simp [fastCodingWord, codingSubst_zero]; rfl
  | cons b bs ih =>
    have hsub_ih : fastCodingWord s0 s1 bs =
        codingSubst (fun k ↦ sub (if h : k < bs.length then bs[k] else 0)) bs.length 0 := ih
    rw [fastCodingWord, List.length_cons, hcs bs.length]
    simp only [compSubst_apply, seq, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte,
      List.getElem_cons_zero, Nat.add_lt_add_iff_right, List.getElem_cons_succ]
    rw [← hsub_ih]
    fin_cases b
    · simp [h0, fastSubstWord, substWord_apply]
    · simp [h1, fastSubstWord, substWord_apply]

private lemma mem_factorSlices_spec {w v : List (Fin 3)} {n : ℕ} (hn : n ≤ w.length)
    (hv : v ∈ factorSlices w n) : v.length = n ∧ v <:+: w := by
  rw [factorSlices, List.mem_dedup, List.mem_map] at hv
  rcases hv with ⟨i, hi, rfl⟩
  rw [List.mem_range] at hi
  refine ⟨by rw [List.length_take, List.length_drop]; omega, ?_⟩
  exact ((List.take_prefix n (w.drop i)).isInfix).trans ((List.drop_suffix i w).isInfix)

private lemma factorComplexity_gt_of_factorSlices {L : Language (Fin 3)} {w : List (Fin 3)}
    (hw : w ∈ L) {n : ℕ} (hn : n ≤ w.length) (hcard : 3 * n < (factorSlices w n).length) :
    factorComplexity L n > 3 * n := by
  let s : Finset (List (Fin 3)) := ⟨↑(factorSlices w n), List.nodup_dedup _⟩
  have hs_sub : s ⊆ languageFinset L n := by
    intro v hv
    have ⟨hlen, hinf⟩ := mem_factorSlices_spec hn ((Finset.mem_def).mp hv)
    exact (mem_languageFinset_iff).2 ⟨L.isFactor_mem hinf hw, hlen⟩
  rw [factorComplexity_eq_card_languageFinset]
  exact lt_of_lt_of_le hcard (Finset.card_le_card hs_sub)

private lemma mk_codingLanguage_witness (sub : Fin 2 → Substitution (Fin 3))
    (s0 s1 : Fin 3 → List (Fin 3)) (h0 : sub 0 = s0) (h1 : sub 1 = s1)
    (bits : List (Fin 2)) (n : ℕ)
    (hle : n ≤ (fastCodingWord s0 s1 bits).length)
    (hgt : 3 * n < (factorSlices (fastCodingWord s0 s1 bits) n).length) :
    ∃ seq : ℕ → Fin 2,
      factorComplexity (codingLanguage (fun k ↦ sub (seq k))) n > 3 * n := by
  let seq : ℕ → Fin 2 := fun k ↦ if h : k < bits.length then bits[k] else 0
  refine ⟨seq, factorComplexity_gt_of_factorSlices ((mem_codingLanguage_iff _ _).2 ?_) hle hgt⟩
  refine ⟨bits.length, 0, ?_⟩
  exact (fastCodingWord_eq_codingSubst s0 s1 sub h0 h1 bits) ▸ List.infix_refl _

/-! ### 2. `th:large-complexity`: Sharp 7-Class Theorem and Counterexample -/

private def perm6Tab : Fin 6 → Fin 3 → Fin 3
  | 0 => ![0, 1, 2] | 1 => ![1, 0, 2] | 2 => ![2, 1, 0]
  | 3 => ![0, 2, 1] | 4 => ![1, 2, 0] | 5 => ![2, 0, 1]

private def s0Tab (j : Fin 6) (a : Fin 3) : List (Fin 3) :=
  match perm6Tab j a with | 0 => [1] | 1 => [2] | _ => [0, 2]

private def s1Tab (j : Fin 6) (a : Fin 3) : List (Fin 3) :=
  match perm6Tab j a with | 2 => [0, 2] | x => [x]

private lemma fin3_cases' (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> decide

private lemma tripSubst0_one_eq (τ₀ τ₁ : Equiv.Perm (Fin 3)) (j : Fin 6)
    (hj : ∀ a : Fin 3, τ₀ a = perm6Tab j a) : tripSubst0 1 τ₀ τ₁ = s0Tab j := by
  funext a; simp only [tripSubst0_apply, compSubst_apply, permSubst_apply, substWord_singleton,
    hj a, s0Tab, tripSubst0EEE_apply]
  rcases fin3_cases' (perm6Tab j a) with h | h | h <;> rw [h] <;> rfl

private lemma tripSubst1_one_eq (τ₀ τ₁ : Equiv.Perm (Fin 3)) (j : Fin 6)
    (hj : ∀ a : Fin 3, τ₁ a = perm6Tab j a) : tripSubst1 1 τ₀ τ₁ = s1Tab j := by
  funext a; simp only [tripSubst1_apply, compSubst_apply, permSubst_apply, substWord_singleton,
    hj a, s1Tab, tripSubst1EEE_apply]
  rcases fin3_cases' (perm6Tab j a) with h | h | h <;> rw [h] <;> rfl

private lemma largeComplexity_witness14 :
    ∀ k : Fin 14,
      let row : Fin 14 → Fin 6 × Fin 6 × List (Fin 2) × ℕ := ![
        (4, 0, [0, 0, 0, 0, 0, 1, 0, 1, 0], 2),
        (0, 1, [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0], 4),
        (1, 1, [1, 1, 1, 0, 1, 1, 0, 1, 0, 0], 3),
        (2, 1, [0, 0, 1, 0, 1, 0, 1, 0, 1, 0], 7),
        (3, 1, [0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0], 3),
        (4, 1, [0, 0, 0, 0, 0, 0, 1, 0, 1], 2),
        (0, 2, [0, 1, 0, 1, 1, 0, 1, 1, 1], 3),
        (3, 2, [1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1], 4),
        (4, 2, [0, 0, 0, 0, 0, 0, 1, 1], 2),
        (0, 3, [1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0], 3),
        (4, 3, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 2),
        (0, 4, [1, 1, 1, 1, 0, 0, 1, 0], 2),
        (4, 4, [0, 0, 0, 0, 0, 1, 1, 0, 1], 2),
        (0, 5, [0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1], 6)]
      let r := row k
      r.2.2.2 ≥ 1 ∧
        r.2.2.2 ≤ (fastCodingWord (s0Tab r.1) (s1Tab r.2.1) r.2.2.1).length ∧
        3 * r.2.2.2 < (factorSlices (fastCodingWord (s0Tab r.1) (s1Tab r.2.1) r.2.2.1)
          r.2.2.2).length := by decide

private lemma perm6Tab_perm (j : Fin 6) (a : Fin 3) :
    (![(1 : Equiv.Perm (Fin 3)), perm12, perm13, perm23, perm123, perm132] j) a =
      perm6Tab j a := by
  fin_cases j <;> fin_cases a <;>
    simp [perm6Tab, perm12_def, perm13_def, perm23_def, perm123_def, perm132_def,
      Equiv.swap_apply_def]

private lemma largeComplexity_rep_witness :
    ∀ i : Fin 21, i ∉ ({0, 1, 2, 3, 5, 12, 16} : Finset (Fin 21)) →
      ∃ seq : ℕ → Fin 2, ∃ n ≥ 1,
        factorComplexity (codingLanguage (fun m ↦
          tripSubst (tripRep21 i).1 (tripRep21 i).2.1 (tripRep21 i).2.2 (seq m))) n > 3 * n := by
  intro i hi
  have cases14 :
      i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨
      i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by
    revert i hi; decide
  have run : ∀ (_k : Fin 14) (j₀ j₁ : Fin 6) (τ₀ τ₁ : Equiv.Perm (Fin 3)),
      (∀ a, τ₀ a = perm6Tab j₀ a) → (∀ a, τ₁ a = perm6Tab j₁ a) →
      ∀ (bits : List (Fin 2)) (n : ℕ), n ≥ 1 →
        n ≤ (fastCodingWord (s0Tab j₀) (s1Tab j₁) bits).length →
        3 * n < (factorSlices (fastCodingWord (s0Tab j₀) (s1Tab j₁) bits) n).length →
        ∃ seq : ℕ → Fin 2, ∃ m ≥ 1,
          factorComplexity (codingLanguage (fun r ↦ tripSubst 1 τ₀ τ₁ (seq r))) m > 3 * m := by
    intro _ j₀ j₁ τ₀ τ₁ h0 h1 bits n hn hle hgt
    obtain ⟨seq, hseq⟩ := mk_codingLanguage_witness (tripSubst 1 τ₀ τ₁) (s0Tab j₀) (s1Tab j₁)
      (by funext a; rw [tripSubst_zero]; exact congrFun (tripSubst0_one_eq τ₀ τ₁ j₀ h0) a)
      (by funext a; rw [tripSubst_one]; exact congrFun (tripSubst1_one_eq τ₀ τ₁ j₁ h1) a)
      bits n hle hgt
    exact ⟨seq, n, hn, hseq⟩
  rcases cases14 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := largeComplexity_witness14 0
    exact run 0 4 0 _ _ (perm6Tab_perm 4) (perm6Tab_perm 0) _ _ h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := largeComplexity_witness14 1
    exact run 1 0 1 _ _ (perm6Tab_perm 0) (perm6Tab_perm 1) _ _ h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := largeComplexity_witness14 2
    exact run 2 1 1 _ _ (perm6Tab_perm 1) (perm6Tab_perm 1) _ _ h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := largeComplexity_witness14 3
    exact run 3 2 1 _ _ (perm6Tab_perm 2) (perm6Tab_perm 1) _ _ h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := largeComplexity_witness14 4
    exact run 4 3 1 _ _ (perm6Tab_perm 3) (perm6Tab_perm 1) _ _ h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := largeComplexity_witness14 5
    exact run 5 4 1 _ _ (perm6Tab_perm 4) (perm6Tab_perm 1) _ _ h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := largeComplexity_witness14 6
    exact run 6 0 2 _ _ (perm6Tab_perm 0) (perm6Tab_perm 2) _ _ h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := largeComplexity_witness14 7
    exact run 7 3 2 _ _ (perm6Tab_perm 3) (perm6Tab_perm 2) _ _ h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := largeComplexity_witness14 8
    exact run 8 4 2 _ _ (perm6Tab_perm 4) (perm6Tab_perm 2) _ _ h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := largeComplexity_witness14 9
    exact run 9 0 3 _ _ (perm6Tab_perm 0) (perm6Tab_perm 3) _ _ h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := largeComplexity_witness14 10
    exact run 10 4 3 _ _ (perm6Tab_perm 4) (perm6Tab_perm 3) _ _ h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := largeComplexity_witness14 11
    exact run 11 0 4 _ _ (perm6Tab_perm 0) (perm6Tab_perm 4) _ _ h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := largeComplexity_witness14 12
    exact run 12 4 4 _ _ (perm6Tab_perm 4) (perm6Tab_perm 4) _ _ h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := largeComplexity_witness14 13
    exact run 13 0 5 _ _ (perm6Tab_perm 0) (perm6Tab_perm 5) _ _ h1 h2 h3

/-- Sharp version of Theorem `th:large-complexity`: every TRIP class other than the 7 classes
`{(e,e,e), (e,12,e), (e,13,e), (e,23,e), (e,132,e), (e,12,13), (e,23,23)}` admits an
`S(σ, τ₀, τ₁)`-adic coding language with `p_L(n) > 3n` for some `n ≥ 1`. -/
theorem th_large_complexity_sharp (σ τ₀ τ₁ : Equiv.Perm (Fin 3))
    (h : ∀ i ∈ ({0, 1, 2, 3, 5, 12, 16} : Finset (Fin 21)),
      ¬ TripEquiv (tripRep21 i) (σ, τ₀, τ₁)) :
    ∃ seq : ℕ → Fin 2, ∃ n ≥ 1,
      factorComplexity (codingLanguage (fun m ↦ tripSubst σ τ₀ τ₁ (seq m))) n > 3 * n := by
  obtain ⟨i, hi, _⟩ := existsUnique_tripRep21 (σ, τ₀, τ₁)
  have hnotin : i ∉ ({0, 1, 2, 3, 5, 12, 16} : Finset (Fin 21)) := fun hmem ↦ h i hmem hi
  obtain ⟨seq₁, n, hn, hgt⟩ := largeComplexity_rep_witness i hnotin
  obtain ⟨seq₂, hfc⟩ := exists_eq_factorComplexity_of_tripEquiv hi seq₁
  exact ⟨seq₂, n, hn, by simpa only [hfc n] using hgt⟩

/-- Paper-verbatim corollary of `th:large-complexity` (`L2104`), excluding the 8 listed classes
`{0, 1, 2, 3, 5, 12, 16, 18}`. -/
theorem th_large_complexity (σ τ₀ τ₁ : Equiv.Perm (Fin 3))
    (h : ∀ i ∈ ({0, 1, 2, 3, 5, 12, 16, 18} : Finset (Fin 21)),
      ¬ TripEquiv (tripRep21 i) (σ, τ₀, τ₁)) :
    ∃ seq : ℕ → Fin 2, ∃ n ≥ 1,
      factorComplexity (codingLanguage (fun m ↦ tripSubst σ τ₀ τ₁ (seq m))) n > 3 * n :=
  th_large_complexity_sharp σ τ₀ τ₁ fun i hi ↦ h i (by revert i hi; decide)

/-- Counterexample refuting the exclusion of `T(e, e, 123)` in the statement of
`th:large-complexity` (`L2104`), realizing Row 12 (`L2126`) with `p_L(2) ≥ 7 > 3 * 2`. -/
theorem counterexample_large_complexity_e_e_123 :
    ∃ seq : ℕ → Fin 2,
      factorComplexity (codingLanguage (fun m ↦ tripSubst 1 1 perm123 (seq m))) 2 ≥ 7 ∧
        7 > 3 * 2 := by
  obtain ⟨h1, h2, h3⟩ := largeComplexity_witness14 11
  obtain ⟨seq, hgt⟩ := mk_codingLanguage_witness (tripSubst 1 1 perm123) (s0Tab 0) (s1Tab 4)
    (by funext a; rw [tripSubst_zero]; exact congrFun (tripSubst0_one_eq 1 perm123 0
      (perm6Tab_perm 0)) a)
    (by funext a; rw [tripSubst_one]; exact congrFun (tripSubst1_one_eq 1 perm123 4
      (perm6Tab_perm 4)) a)
    [1, 1, 1, 1, 0, 0, 1, 0] 2 h2 h3
  exact ⟨seq, hgt, by omega⟩

/-! ### 3. Conjecture `conj:e-23-e` -/

/-- Open conjecture `conj:e-23-e` (`L2149`): every `S(σ, τ₀, τ₁)`-adic coding language equivalent
to `(e, 23, e)` satisfies `p_L(n) ≤ 3n` for all `n ≥ 1`. -/
def ConjE23E : Prop :=
  ∀ (t : TripTriple) (seq : ℕ → Fin 2), TripEquiv (1, perm23, 1) t →
    ∀ n ≥ 1, factorComplexity (codingLanguage (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (seq m))) n ≤ 3 * n

theorem conjE23E_def : ConjE23E = (∀ (t : TripTriple) (seq : ℕ → Fin 2),
    TripEquiv (1, perm23, 1) t → ∀ n ≥ 1,
      factorComplexity (codingLanguage (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (seq m))) n ≤ 3 * n) := by
  rfl

@[simp, grind =] theorem conjE23E_iff : ConjE23E ↔
    ∀ (t : TripTriple) (seq : ℕ → Fin 2), TripEquiv (1, perm23, 1) t → ∀ n ≥ 1,
      factorComplexity (codingLanguage (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (seq m))) n ≤ 3 * n := by
  exact Iff.rfl

/-! ### 4. `th:13-vs-31`: Asymmetry of `3 ↦ 13` vs. `3 ↦ 31` -/

/-- Modified base substitution `S₁'(e, e, e) : 1 ↦ 1, 2 ↦ 2, 3 ↦ 31` (0-indexed). -/
def tripSubst1AltEEE (a : Fin 3) : List (Fin 3) := if a = 2 then [2, 0] else [a]
theorem tripSubst1AltEEE_def (a : Fin 3) :
    tripSubst1AltEEE a = if a = 2 then [2, 0] else [a] := by rfl
@[simp, grind =] theorem tripSubst1AltEEE_apply (a : Fin 3) :
    tripSubst1AltEEE a = if a = 2 then [2, 0] else [a] := by rfl

/-- Modified second TRIP substitution `S₁'(σ, τ₀, τ₁) = σ ∘ S₁'(e, e, e) ∘ τ₁`. -/
def tripSubst1Alt (σ _τ₀ τ₁ : Equiv.Perm (Fin 3)) : Substitution (Fin 3) :=
  compSubst (permSubst σ) (compSubst tripSubst1AltEEE (permSubst τ₁))
theorem tripSubst1Alt_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    tripSubst1Alt σ τ₀ τ₁ =
      compSubst (permSubst σ) (compSubst tripSubst1AltEEE (permSubst τ₁)) := by rfl
@[simp, grind =] theorem tripSubst1Alt_apply (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (a : Fin 3) :
    tripSubst1Alt σ τ₀ τ₁ a =
      compSubst (permSubst σ) (compSubst tripSubst1AltEEE (permSubst τ₁)) a := by rfl

/-- Modified indexed TRIP substitution family `S_i'(σ, τ₀, τ₁)` for Theorem `th:13-vs-31`. -/
def tripSubstAlt (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (i : Fin 2) : Substitution (Fin 3) :=
  if i = 0 then tripSubst0 σ τ₀ τ₁ else tripSubst1Alt σ τ₀ τ₁
theorem tripSubstAlt_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (i : Fin 2) :
    tripSubstAlt σ τ₀ τ₁ i =
      if i = 0 then tripSubst0 σ τ₀ τ₁ else tripSubst1Alt σ τ₀ τ₁ := by rfl
@[simp, grind =] theorem tripSubstAlt_zero (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    tripSubstAlt σ τ₀ τ₁ 0 = tripSubst0 σ τ₀ τ₁ := by rfl
@[simp, grind =] theorem tripSubstAlt_one (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    tripSubstAlt σ τ₀ τ₁ 1 = tripSubst1Alt σ τ₀ τ₁ := by rfl

theorem tripSubstAlt_nonErasing (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (i : Fin 2) :
    NonErasing (tripSubstAlt σ τ₀ τ₁ i) := fun a ↦ by
  simp only [tripSubstAlt_def, tripSubst0_def, tripSubst1Alt_def]; repeat' split_ifs <;> simp

private lemma compSubst_assoc' {A : Type*} (σ₁ σ₂ σ₃ : Substitution A) :
    compSubst (compSubst σ₁ σ₂) σ₃ = compSubst σ₁ (compSubst σ₂ σ₃) :=
  funext fun a ↦ by simp only [compSubst_apply, substWord_compSubst]

private lemma compSubst_permSubst' (σ τ : Equiv.Perm (Fin 3)) :
    compSubst (permSubst σ) (permSubst τ) = permSubst (σ * τ) :=
  funext fun a ↦ by simp [compSubst_apply, permSubst_apply]

theorem compSubst_permSubst_tripSubstAlt (ρ σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (i : Fin 2) :
    compSubst (permSubst ρ) (compSubst (tripSubstAlt σ τ₀ τ₁ i) (permSubst (ρ⁻¹))) =
      tripSubstAlt (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) i := by
  fin_cases i
  · exact compSubst_permSubst_tripSubst0 ρ σ τ₀ τ₁
  · change compSubst (permSubst ρ) (compSubst (tripSubst1Alt σ τ₀ τ₁) (permSubst (ρ⁻¹))) =
      tripSubst1Alt (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹)
    simp only [tripSubst1Alt_def, ← compSubst_assoc', compSubst_permSubst']
    simp only [compSubst_assoc', compSubst_permSubst']

theorem permLanguage_codingLanguage_tripAlt (ρ σ τ₀ τ₁ : Equiv.Perm (Fin 3))
    (seq : ℕ → Fin 2) :
    permLanguage ρ (codingLanguage (fun m ↦ tripSubstAlt σ τ₀ τ₁ (seq m))) =
      codingLanguage (fun m ↦ tripSubstAlt (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) (seq m)) := by
  have hsing : ∀ (f : Substitution (Fin 3)), compSubst List.singleton f = f :=
    fun f ↦ funext fun a ↦ by
      change substWord List.singleton (f a) = f a
      induction f a with | nil => rfl | cons _ _ ih => rw [substWord_cons, ih]; rfl
  have h1 : permSubst (1 : Equiv.Perm (Fin 3)) = List.singleton := funext fun _ ↦ rfl
  have hsw : ∀ (τ : Equiv.Perm (Fin 3)) (w : List (Fin 3)), substWord (permSubst τ) w = w.map ⇑τ :=
    fun τ w ↦ by induction w with | nil => rfl | cons _ _ ih =>
      rw [substWord_cons, permSubst_apply, ih]; rfl
  have hcs : ∀ n, compSubst (permSubst ρ) (compSubst (codingSubst (fun m ↦
      tripSubstAlt σ τ₀ τ₁ (seq m)) n) (permSubst (ρ⁻¹))) =
      codingSubst (fun m ↦ tripSubstAlt (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) (seq m)) n := by
    intro n; induction n with
    | zero =>
      rw [codingSubst_zero, codingSubst_zero, hsing, compSubst_permSubst', mul_inv_cancel, h1]
    | succ n ih =>
      rw [codingSubst_succ, codingSubst_succ, ← ih, compSubst_assoc', compSubst_assoc']; congr 1
      rw [← compSubst_permSubst_tripSubstAlt ρ σ τ₀ τ₁ (seq n), compSubst_assoc']; congr 1
      rw [← compSubst_assoc' (permSubst (ρ⁻¹)) (permSubst ρ), compSubst_permSubst',
        inv_mul_cancel, h1, hsing]
  have hmap : ∀ n c, (codingSubst (fun m ↦ tripSubstAlt σ τ₀ τ₁ (seq m)) n c).map ⇑ρ =
      codingSubst (fun m ↦ tripSubstAlt (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) (seq m)) n (ρ c) := by
    intro n c; have hsub := congrFun (hcs n) (ρ c)
    rw [compSubst_apply, compSubst_apply, permSubst_apply, substWord_singleton,
      show ρ⁻¹ (ρ c) = c by simp, hsw] at hsub; exact hsub
  ext w; rw [mem_permLanguage_iff, mem_codingLanguage_iff, mem_codingLanguage_iff]
  constructor <;> rintro ⟨n, c, hc⟩
  · exact ⟨n, ρ c, by rw [← hmap n c]; simpa [List.map_map] using hc.map ⇑ρ⟩
  · refine ⟨n, ρ⁻¹ c, ?_⟩
    have hm := congrArg (List.map ⇑(ρ⁻¹)) (hmap n (ρ⁻¹ c))
    rw [List.map_map, show (⇑(ρ⁻¹) ∘ ⇑ρ) = id from funext fun x ↦ by simp, List.map_id,
      show ρ (ρ⁻¹ c) = c by simp] at hm; exact hm ▸ hc.map ⇑(ρ⁻¹)

/-- Modified base substitution `S₀'(e, e, e) : 1 ↦ 2, 2 ↦ 3, 3 ↦ 31` (0-indexed), arising under
reversal of `S₁'`. -/
def tripSubst0AltEEE (a : Fin 3) : List (Fin 3) :=
  if a = 0 then [1] else if a = 1 then [2] else [2, 0]
theorem tripSubst0AltEEE_def (a : Fin 3) :
    tripSubst0AltEEE a = if a = 0 then [1] else if a = 1 then [2] else [2, 0] := by rfl
@[simp, grind =] theorem tripSubst0AltEEE_apply (a : Fin 3) :
    tripSubst0AltEEE a = if a = 0 then [1] else if a = 1 then [2] else [2, 0] := by rfl

/-- Modified twin first TRIP substitution `S₀'(σ, τ₀, τ₁) = σ ∘ S₀'(e, e, e) ∘ τ₀`. -/
def tripSubst0Alt (σ τ₀ _τ₁ : Equiv.Perm (Fin 3)) : Substitution (Fin 3) :=
  compSubst (permSubst σ) (compSubst tripSubst0AltEEE (permSubst τ₀))
theorem tripSubst0Alt_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    tripSubst0Alt σ τ₀ τ₁ =
      compSubst (permSubst σ) (compSubst tripSubst0AltEEE (permSubst τ₀)) := by rfl
@[simp, grind =] theorem tripSubst0Alt_apply (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (a : Fin 3) :
    tripSubst0Alt σ τ₀ τ₁ a =
      compSubst (permSubst σ) (compSubst tripSubst0AltEEE (permSubst τ₀)) a := by rfl

/-- Twin substitution family `(S₀', S₁)` obtained by reversing `(S₀, S₁')`. -/
def tripSubstAltTwin (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (i : Fin 2) : Substitution (Fin 3) :=
  if i = 0 then tripSubst0Alt σ τ₀ τ₁ else tripSubst1 σ τ₀ τ₁
theorem tripSubstAltTwin_def (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (i : Fin 2) :
    tripSubstAltTwin σ τ₀ τ₁ i =
      if i = 0 then tripSubst0Alt σ τ₀ τ₁ else tripSubst1 σ τ₀ τ₁ := by rfl
@[simp, grind =] theorem tripSubstAltTwin_zero (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    tripSubstAltTwin σ τ₀ τ₁ 0 = tripSubst0Alt σ τ₀ τ₁ := by rfl
@[simp, grind =] theorem tripSubstAltTwin_one (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    tripSubstAltTwin σ τ₀ τ₁ 1 = tripSubst1 σ τ₀ τ₁ := by rfl

theorem revSubst_tripSubstAlt (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (i : Fin 2) :
    revSubst (tripSubstAlt σ τ₀ τ₁ i) =
      tripSubstAltTwin (σ * perm13) (perm12 * τ₁) (perm12 * τ₀) (1 - i) := by
  fin_cases i
  · change revSubst (tripSubstAlt σ τ₀ τ₁ 0) =
      tripSubstAltTwin (σ * perm13) (perm12 * τ₁) (perm12 * τ₀) (1 - 0)
    funext a; simp only [sub_zero, tripSubstAlt_zero, tripSubstAltTwin_one, revSubst_apply,
      tripSubst0_apply, tripSubst1_apply, compSubst_apply, permSubst_apply, substWord_singleton,
      Equiv.Perm.mul_apply, tripSubst0EEE_apply, tripSubst1EEE_apply]
    rcases fin3_cases' (τ₀ a) with h | h | h <;>
      simp [h, perm12_def, perm13_def, Equiv.swap_apply_def]
  · change revSubst (tripSubstAlt σ τ₀ τ₁ 1) =
      tripSubstAltTwin (σ * perm13) (perm12 * τ₁) (perm12 * τ₀) (1 - 1)
    funext a; simp only [sub_self, tripSubstAlt_one, tripSubstAltTwin_zero, revSubst_apply,
      tripSubst1Alt_apply, tripSubst0Alt_apply, compSubst_apply, permSubst_apply,
      substWord_singleton, Equiv.Perm.mul_apply, tripSubst1AltEEE_apply, tripSubst0AltEEE_apply]
    rcases fin3_cases' (τ₁ a) with h | h | h <;>
      simp [h, perm12_def, perm13_def, Equiv.swap_apply_def]

theorem revLanguage_codingLanguage_tripAlt (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (seq : ℕ → Fin 2) :
    revLanguage (codingLanguage (fun m ↦ tripSubstAlt σ τ₀ τ₁ (seq m))) =
      codingLanguage (fun m ↦
        tripSubstAltTwin (σ * perm13) (perm12 * τ₁) (perm12 * τ₀) (1 - seq m)) := by
  rw [revLanguage_codingLanguage]; congr 1; funext m; exact revSubst_tripSubstAlt σ τ₀ τ₁ (seq m)

/-- Counterexample refuting the claim in the proof of `th:13-vs-31` (`L2173`) that twinning
preserves the `(S₀, S₁')` substitution family: `R(S₀(e,e,e))(3) = 31 ≠ 13 = S₁'((13),(12),(12))(3)`.
-/
theorem counterexample_13_vs_31_twinning_fails :
    revSubst (tripSubstAlt 1 1 1 0) ≠
      tripSubstAlt (1 * perm13) (perm12 * 1) (perm12 * 1) 1 := by
  intro h
  have h2 := congrFun h 2
  revert h2
  simp [revSubst_apply, tripSubstAlt_zero, tripSubstAlt_one, tripSubst0_apply,
    tripSubst1Alt_apply, compSubst_apply, permSubst_apply, tripSubst0EEE_apply,
    tripSubst1AltEEE_apply, perm12_def, perm13_def, Equiv.swap_apply_def]

private def s1AltTab (j : Fin 6) (a : Fin 3) : List (Fin 3) :=
  match perm6Tab j a with | 2 => [2, 0] | x => [x]

private lemma tripSubst1Alt_one_eq (τ₀ τ₁ : Equiv.Perm (Fin 3)) (j : Fin 6)
    (hj : ∀ a : Fin 3, τ₁ a = perm6Tab j a) : tripSubst1Alt 1 τ₀ τ₁ = s1AltTab j := by
  funext a; simp only [tripSubst1Alt_apply, compSubst_apply, permSubst_apply, substWord_singleton,
    hj a, s1AltTab, tripSubst1AltEEE_apply]
  rcases fin3_cases' (perm6Tab j a) with h | h | h <;> rw [h] <;> rfl

private def perm6Of : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1 | 1 => perm12 | 2 => perm13 | 3 => perm23 | 4 => perm123 | 5 => perm132

private lemma perm6Of_apply (j : Fin 6) (a : Fin 3) : perm6Of j a = perm6Tab j a := by
  fin_cases j <;> fin_cases a <;>
    simp [perm6Of, perm6Tab, perm12_def, perm13_def, perm23_def, perm123_def, perm132_def,
      Equiv.swap_apply_def]

private lemma perm6Of_inj : Function.Injective perm6Of := fun j₁ j₂ h ↦ by
  have hvec : perm6Tab j₁ = perm6Tab j₂ := funext fun a ↦ by
    rw [← perm6Of_apply, ← perm6Of_apply, h]
  revert j₁ j₂ hvec; decide

private lemma exists_perm6Of (τ : Equiv.Perm (Fin 3)) : ∃ j : Fin 6, perm6Of j = τ := by
  have himg : (Finset.univ : Finset (Fin 6)).image perm6Of = Finset.univ :=
    Finset.eq_univ_of_card _ (by
      rw [Finset.card_image_of_injective _ perm6Of_inj, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]; decide)
  exact (Finset.mem_image.1 (himg ▸ Finset.mem_univ τ)).imp fun _ h ↦ h.2

private def altRow32 : Fin 32 → Fin 6 × Fin 6 × List (Fin 2) × ℕ := ![
  (0, 0, [1, 1, 0, 1, 1, 0, 1, 0, 0], 2),
  (0, 1, [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0], 3),
  (0, 2, [1, 0, 1, 0, 0, 0, 1], 2),
  (0, 3, [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], 3),
  (0, 4, [0, 1, 1, 1, 1, 1, 0, 0, 0, 0], 2),
  (0, 5, [1, 0, 1, 1, 0, 0, 0, 1, 1], 3),
  (1, 1, [0, 1, 1, 0, 1, 0, 0, 0], 2),
  (1, 3, [1, 0, 0, 0, 0, 1, 0, 0, 0, 0], 2),
  (1, 4, [1, 1, 1, 1, 1, 1, 0, 0, 0], 2),
  (1, 5, [0, 1, 0, 1, 1, 1, 0, 0], 2),
  (2, 0, [1, 0, 0, 1, 1, 0, 0], 2),
  (2, 1, [1, 1, 1, 0, 0, 1, 0, 1, 0], 3),
  (2, 2, [1, 0, 0, 1, 0, 0, 1], 2),
  (2, 3, [0, 0, 0, 0, 1, 0, 1, 0, 0], 3),
  (2, 4, [1, 1, 1, 1, 1, 1, 1, 0], 2),
  (2, 5, [0, 0, 0, 1, 0, 1, 1, 0, 1], 3),
  (3, 0, [1, 1, 0, 1, 1, 0, 1, 0, 0, 0], 2),
  (3, 1, [0, 1, 1, 1, 0, 1, 0, 1, 0, 0], 3),
  (3, 2, [0, 1, 1, 1, 1, 0, 1, 1, 1], 2),
  (3, 3, [0, 1, 0, 1, 0, 1, 0, 0, 0], 2),
  (3, 4, [0, 1, 1, 1, 1, 1, 1, 0, 0], 2),
  (3, 5, [0, 1, 0, 1, 1, 0, 1, 1, 1], 3),
  (4, 0, [0, 0, 0, 0, 0, 0, 0, 1, 0], 2),
  (4, 1, [0, 0, 0, 0, 0, 0, 0, 1, 0], 2),
  (4, 2, [0, 0, 0, 0, 0, 0, 0, 1], 2),
  (4, 3, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], 2),
  (4, 4, [1, 1, 1, 1, 1, 1, 1, 0, 1], 2),
  (4, 5, [0, 0, 0, 0, 0, 0, 0, 1], 2),
  (5, 1, [0, 1, 1, 0, 1, 1, 0], 2),
  (5, 3, [1, 0, 0, 1, 0, 0, 1, 0, 0], 3),
  (5, 4, [1, 1, 1, 1, 1, 1, 1, 0], 2),
  (5, 5, [0, 0, 1, 0, 0, 1, 0], 2)]

private lemma altRow32_cover (p : Fin 6 × Fin 6)
    (hp : p ∉ ({(1, 0), (1, 2), (5, 0), (5, 2)} : Finset (Fin 6 × Fin 6))) :
    ∃ k : Fin 32, (altRow32 k).1 = p.1 ∧ (altRow32 k).2.1 = p.2 := by
  revert p hp; decide

private lemma alt_witness32 :
    ∀ k : Fin 32,
      let r := altRow32 k
      r.2.2.2 ≥ 1 ∧
        r.2.2.2 ≤ (fastCodingWord (s0Tab r.1) (s1AltTab r.2.1) r.2.2.1).length ∧
        3 * r.2.2.2 < (factorSlices (fastCodingWord (s0Tab r.1) (s1AltTab r.2.1) r.2.2.1)
          r.2.2.2).length := by decide

private lemma tripEquiv_of_excl4 {σ τ₀ τ₁ : Equiv.Perm (Fin 3)} {j₀ j₁ : Fin 6}
    (hj₀ : perm6Of j₀ = τ₀ * σ) (hj₁ : perm6Of j₁ = τ₁ * σ)
    (hmem : (j₀, j₁) ∈ ({(1, 0), (1, 2), (5, 0), (5, 2)} : Finset (Fin 6 × Fin 6))) :
    TripEquiv (tripRep21 1) (σ, τ₀, τ₁) ∨ TripEquiv (tripRep21 5) (σ, τ₀, τ₁) ∨
      TripEquiv (tripRep21 12) (σ, τ₀, τ₁) := by
  have h1 : ∀ a b : Equiv.Perm (Fin 3), a * σ = b → a = b * σ⁻¹ := fun a b hab ↦ by
    rw [← hab, mul_assoc, mul_inv_cancel, mul_one]
  have hr1 : tripRep21 1 = (1, perm12, 1) := rfl
  have hr5 : tripRep21 5 = (1, perm132, 1) := rfl
  have hr12 : tripRep21 12 = (1, perm12, perm13) := rfl
  have hcases : (j₀ = 1 ∧ j₁ = 0) ∨ (j₀ = 1 ∧ j₁ = 2) ∨ (j₀ = 5 ∧ j₁ = 0) ∨
      (j₀ = 5 ∧ j₁ = 2) := by
    clear hj₀ hj₁; revert j₀ j₁ hmem; decide
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine Or.inl ⟨σ, Or.inl ?_⟩
    rw [hr1]; simp only [tripConjugate_apply, mul_one]
    exact Prod.ext rfl (Prod.ext (h1 τ₀ perm12 hj₀.symm) (h1 τ₁ 1 hj₁.symm))
  · refine Or.inr (Or.inr ⟨σ, Or.inl ?_⟩)
    rw [hr12]; simp only [tripConjugate_apply, mul_one]
    exact Prod.ext rfl (Prod.ext (h1 τ₀ perm12 hj₀.symm) (h1 τ₁ perm13 hj₁.symm))
  · refine Or.inr (Or.inl ⟨σ, Or.inl ?_⟩)
    rw [hr5]; simp only [tripConjugate_apply, mul_one]
    exact Prod.ext rfl (Prod.ext (h1 τ₀ perm132 hj₀.symm) (h1 τ₁ 1 hj₁.symm))
  · refine Or.inl ⟨σ * perm13, Or.inr ?_⟩
    have hp1 : perm12 * perm13⁻¹ = perm132 := by decide
    have hp2 : perm12 * perm12 * perm13⁻¹ = perm13 := by decide
    have hp3 : perm13 * (1 * perm13) = 1 := by decide
    rw [hr1]; simp only [tripConjugate_apply, tripTwin_apply, mul_inv_rev, mul_assoc]
    refine Prod.ext (by rw [hp3, mul_one]) (Prod.ext ?_ ?_)
    · dsimp only; rw [h1 τ₀ perm132 hj₀.symm, ← hp1, one_mul, mul_assoc]
    · dsimp only; rw [h1 τ₁ perm13 hj₁.symm]; conv_rhs => rw [← mul_assoc, ← mul_assoc, hp2]

/-- Theorem `th:13-vs-31`: under the asymmetric substitutions `S₀(e,e,e)` and `S₁'(e,e,e)`
(`3 ↦ 31`), every TRIP class other than the three degenerate classes
`{(e,12,e), (e,132,e), (e,12,13)}` admits a coding language with `p_L(n) > 3n` for some `n ≥ 1`.
-/
theorem th_13_vs_31 (σ τ₀ τ₁ : Equiv.Perm (Fin 3))
    (h : ∀ i ∈ ({1, 5, 12} : Finset (Fin 21)), ¬ TripEquiv (tripRep21 i) (σ, τ₀, τ₁)) :
    ∃ seq : ℕ → Fin 2, ∃ n ≥ 1,
      factorComplexity (codingLanguage (fun m ↦ tripSubstAlt σ τ₀ τ₁ (seq m))) n > 3 * n := by
  obtain ⟨j₀, hj₀⟩ := exists_perm6Of (τ₀ * σ)
  obtain ⟨j₁, hj₁⟩ := exists_perm6Of (τ₁ * σ)
  have hnotin : (j₀, j₁) ∉ ({(1, 0), (1, 2), (5, 0), (5, 2)} : Finset (Fin 6 × Fin 6)) := by
    intro hmem
    rcases tripEquiv_of_excl4 hj₀ hj₁ hmem with he | he | he
    · exact h 1 (by decide) he
    · exact h 5 (by decide) he
    · exact h 12 (by decide) he
  obtain ⟨k, hk1, hk2⟩ := altRow32_cover (j₀, j₁) hnotin
  obtain ⟨hn, hle, hgt⟩ := alt_witness32 k
  rw [hk1, hk2] at hle hgt
  have h0a : ∀ a, (τ₀ * σ) a = perm6Tab j₀ a := fun a ↦ by rw [← hj₀, perm6Of_apply]
  have h1a : ∀ a, (τ₁ * σ) a = perm6Tab j₁ a := fun a ↦ by rw [← hj₁, perm6Of_apply]
  obtain ⟨seq, hseq⟩ := mk_codingLanguage_witness (tripSubstAlt 1 (τ₀ * σ) (τ₁ * σ))
    (s0Tab j₀) (s1AltTab j₁)
    (by funext a; rw [tripSubstAlt_zero]; exact congrFun (tripSubst0_one_eq _ _ j₀ h0a) a)
    (by funext a; rw [tripSubstAlt_one]; exact congrFun (tripSubst1Alt_one_eq _ _ j₁ h1a) a)
    (altRow32 k).2.2.1 (altRow32 k).2.2.2 hle hgt
  refine ⟨seq, (altRow32 k).2.2.2, hn, ?_⟩
  have hconj := permLanguage_codingLanguage_tripAlt σ 1 (τ₀ * σ) (τ₁ * σ) seq
  rw [mul_one, mul_assoc, mul_inv_cancel, mul_one, mul_assoc, mul_inv_cancel, mul_one] at hconj
  rw [← hconj, factorComplexity_permLanguage]
  exact hseq

end Papers.arxiv_2410_02032
