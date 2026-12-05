module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Kontorovich, Xin Zhang, "On the
   Local–Global Conjecture for Combinatorial Period Lengths of Closed Billiards on the Regular
   Pentagon", arXiv:2409.10682, https://arxiv.org/abs/2409.10682, DOI:
   https://doi.org/10.1093/imrn/rnaf227. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2409_10682.BilinearSieve
public import Papers.arxiv_2409_10682.PentagonPeriods

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density-One Theorem for Asymmetric Combinatorial Periods (`thm:main1`)

Unconditional formalization of Theorem `thm:main1` and Remark `rmk:missed` from Kontorovich and
Zhang, *On the Local–Global Conjecture for Combinatorial Period Lengths of Closed Billiards on the
Regular Pentagon* (`arXiv:2409.10682`, `Submit.tex:81–86, 351–378, 409–417`):

* Combining the five asymmetric trilinear residue-class families (`trilinear_case1_repaired` through
  `trilinear_case5`) with `combPeriod_mem_asymmetricPeriodSet` (`thm:0606`) and the bilinear form
  sieve (`bilinearMissedCount_le`) proves that the number of positive even integers `≤ X` omitted
  from `AsymmetricPeriodSet c r θ₀` is `O(X / (log X)^{1/40})`, so asymmetric combinatorial
  periods have natural density `1` among positive even integers.
* `FiveFamiliesPeriodSet` misses at least `≫ X / log X` positive even integers `≤ X`
  (`fiveFamiliesMissedCount_ge`, Remark `rmk:missed`).

## Main declarations

* `asymmetricPeriodSet_contains_case1`–`asymmetricPeriodSet_contains_case5`,
  `forty_mem_asymmetricPeriodSet`: bilinear residue-class realizations in `AsymmetricPeriodSet`.
* `missedEvenAsymmetric_le`, `tendsto_asymmetricPeriodSet_even_density`,
  `missedEvenCombPeriod_le`: density-one theorem (`thm:main1`).
* `FiveFamiliesPeriodSet`, `mem_fiveFamiliesPeriodSet_iff`,
  `instDecidableMemFiveFamiliesPeriodSet`, `fiveFamiliesPeriodSet_subset_asymmetricPeriodSet`,
  `fiveFamiliesMissedCount_ge`: lower bound $\gg X / \log X$ on even integers missed by the five
  Section-4 bilinear families (`rmk:missed`).

## Source correspondence

Corresponds to `arXiv:2409.10682` (`Submit.tex`):
* Theorem `thm:main1` (`Submit.tex:81–86`, proof `:409–412`): `missedEvenAsymmetric_le`,
  `tendsto_asymmetricPeriodSet_even_density`, `missedEvenCombPeriod_le`.
* Section `sec:pfMain` five families (`Submit.tex:351–378`):
  `asymmetricPeriodSet_contains_case1`–`asymmetricPeriodSet_contains_case5`,
  `forty_mem_asymmetricPeriodSet`.
* Remark `rmk:missed` (`Submit.tex:414–417`): `FiveFamiliesPeriodSet`,
  `fiveFamiliesMissedCount_ge`.

## Formalization Notes

Uses the repaired coefficient `15 n'` from `trilinear_case1_repaired` (Section `sec:pfMain`, Case 1)
for the `0 mod 5` residue class (`erratum1_case1_discrepancy`), and `bilinearNatMissedCount_ge`
for the sharp prime-exclusion mechanism (`erratum5_prime_mod_BC_discrepancy`).
-/

@[expose] public section

namespace Papers.arxiv_2409_10682

private lemma combPeriod_contains_of_case {m n k A B C d₀ x y : ℕ}
    (h : IsAsymmetricElement (trilinearMat m n k) ∧
      combEll (trilinearMat m n k) = 5 * (bilinearForm A B C x y : ℤ) + d₀) :
    ∃ γ ∈ heckeSemigroup, IsAsymmetricElement γ ∧
      combPeriod γ = ((10 * bilinearForm A B C x y + 2 * d₀ : ℕ) : ℤ) := by
  refine ⟨trilinearMat m n k, trilinearMat_mem_heckeSemigroup m n k, h.1, ?_⟩
  rw [combPeriod_of_isAsymmetric h.1, h.2]
  push_cast; ring

private lemma asymmetricPeriodSet_contains_of_case (c : E2) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    {m n k A B C d₀ x y : ℕ} (h : IsAsymmetricElement (trilinearMat m n k) ∧
      combEll (trilinearMat m n k) = 5 * (bilinearForm A B C x y : ℤ) + d₀) :
    10 * bilinearForm A B C x y + 2 * d₀ ∈ AsymmetricPeriodSet c r θ₀ := by
  obtain ⟨γ, hγ, hasym, hper⟩ := combPeriod_contains_of_case h
  have hmem := combPeriod_mem_asymmetricPeriodSet c hr θ₀ hγ hasym
  rwa [hper, Int.toNat_natCast] at hmem

/-- Case 1 residue-class realization (`n ≡ 0 mod 10`): `10(25 x y + 6 x + 15 y) + 40` lies in
`AsymmetricPeriodSet c r θ₀` for all `x, y : ℕ`. -/
theorem asymmetricPeriodSet_contains_case1 (c : E2) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) (x y : ℕ) :
    10 * bilinearForm 25 6 15 x y + 40 ∈ AsymmetricPeriodSet c r θ₀ := by
  have h := trilinear_case1_repaired x y
  refine asymmetricPeriodSet_contains_of_case c hr θ₀ (d₀ := 20) ⟨h.1, ?_⟩
  rw [h.2, bilinearForm_def]; push_cast; ring

/-- Case 2 residue-class realization (`n ≡ 2 mod 10`): `10(25 x y + 16 x + 20 y) + 132` lies in
`AsymmetricPeriodSet c r θ₀` for all `x, y : ℕ`. -/
theorem asymmetricPeriodSet_contains_case2 (c : E2) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) (x y : ℕ) :
    10 * bilinearForm 25 16 20 x y + 132 ∈ AsymmetricPeriodSet c r θ₀ := by
  have h := trilinear_case2 x y
  refine asymmetricPeriodSet_contains_of_case c hr θ₀ (d₀ := 66) ⟨h.1, ?_⟩
  rw [h.2, bilinearForm_def]; push_cast; ring

/-- Case 3 residue-class realization (`n ≡ 4 mod 10`): `10(55 x y + 23 x + 11 y) + 54` lies in
`AsymmetricPeriodSet c r θ₀` for all `x, y : ℕ`. -/
theorem asymmetricPeriodSet_contains_case3 (c : E2) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) (x y : ℕ) :
    10 * bilinearForm 55 23 11 x y + 54 ∈ AsymmetricPeriodSet c r θ₀ := by
  have h := trilinear_case3 x y
  refine asymmetricPeriodSet_contains_of_case c hr θ₀ (d₀ := 27) ⟨h.1, ?_⟩
  rw [h.2, bilinearForm_def]; push_cast; ring

/-- Case 4 residue-class realization (`n ≡ 6 mod 10`): `10(10 x y + 7 x + 2 y) + 16` lies in
`AsymmetricPeriodSet c r θ₀` for all `x, y : ℕ`. -/
theorem asymmetricPeriodSet_contains_case4 (c : E2) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) (x y : ℕ) :
    10 * bilinearForm 10 7 2 x y + 16 ∈ AsymmetricPeriodSet c r θ₀ := by
  have h := trilinear_case4 x y
  refine asymmetricPeriodSet_contains_of_case c hr θ₀ (d₀ := 8) ⟨h.1, ?_⟩
  rw [h.2, bilinearForm_def]; push_cast; ring

/-- Case 5 residue-class realization (`n ≡ 8 mod 10`): `10(25 x y + 11 x + 10 y) + 48` lies in
`AsymmetricPeriodSet c r θ₀` for all `x, y : ℕ`. -/
theorem asymmetricPeriodSet_contains_case5 (c : E2) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) (x y : ℕ) :
    10 * bilinearForm 25 11 10 x y + 48 ∈ AsymmetricPeriodSet c r θ₀ := by
  have h := trilinear_case5 x y
  refine asymmetricPeriodSet_contains_of_case c hr θ₀ (d₀ := 24) ⟨h.1, ?_⟩
  rw [h.2, bilinearForm_def]; push_cast; ring

/-- Explicit realization `40 ∈ AsymmetricPeriodSet c r θ₀` (`x = y = 0` in Case 1). -/
theorem forty_mem_asymmetricPeriodSet (c : E2) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    40 ∈ AsymmetricPeriodSet c r θ₀ := by
  simpa [bilinearForm_def] using asymmetricPeriodSet_contains_case1 c hr θ₀ 0 0

private lemma card_missed_mod_ten_le_of_bilinear_subset {S : Set ℕ} [DecidablePred (· ∈ S)]
    {A B C d₀ : ℕ} (hA : 1 ≤ A) (htot : A.totient ≤ 40) (hAB : Nat.Coprime A B)
    (hsub : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → 10 * bilinearForm A B C x y + d₀ ∈ S) :
    ∃ K > 0, ∀ X : ℝ, 3 ≤ X →
      (((Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ n % 10 = d₀ % 10 ∧ n ∉ S)).card : ℝ) ≤
        K * X / (Real.log X) ^ (1 / (40 : ℝ)) := by
  obtain ⟨K₀, hK₀, hmiss⟩ := bilinearMissedCount_le hA C hAB
  refine ⟨K₀ + (d₀ : ℝ), by positivity, fun X hX ↦ ?_⟩
  have hXpos : 0 < X := by linarith
  have hlog_ge1 : 1 ≤ Real.log X := by
    simpa [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans hX)
  have hlog_pos : 0 < Real.log X := by linarith
  have hrpow40_pos : 0 < (Real.log X) ^ (1 / (40 : ℝ)) := Real.rpow_pos_of_pos hlog_pos _
  have htot_ge1 : (1 : ℝ) ≤ (A.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hA
  have htot_le40 : (A.totient : ℝ) ≤ 40 := by exact_mod_cast htot
  have hexp_le : (1 : ℝ) / 40 ≤ 1 / (A.totient : ℝ) :=
    one_div_le_one_div_of_le (by linarith : (0 : ℝ) < (A.totient : ℝ)) htot_le40
  have hrpow_le : (Real.log X) ^ (1 / (40 : ℝ)) ≤ (Real.log X) ^ (1 / (A.totient : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hlog_ge1 hexp_le
  have hrpow40_le_log : (Real.log X) ^ (1 / (40 : ℝ)) ≤ Real.log X := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num : (1 : ℝ) / 40 ≤ 1)
  have hlog_le_X : Real.log X ≤ X := by linarith [Real.log_le_sub_one_of_pos hXpos]
  let F := (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ n % 10 = d₀ % 10 ∧ n ∉ S)
  let F₁ := F.filter (fun n ↦ n ≤ d₀)
  let F₂ := F.filter (fun n ↦ d₀ < n)
  have hF_card : F.card = F₁.card + F₂.card := by
    have h := Finset.card_filter_add_card_filter_not (s := F) (p := fun n ↦ n ≤ d₀)
    simpa [F₁, F₂, not_le] using h.symm
  have hF₁_le : F₁.card ≤ d₀ := by
    have hsub1 : F₁ ⊆ Finset.Icc 1 d₀ := fun n hn ↦
      Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1,
          (Finset.mem_filter.mp hn).2⟩
    exact (Finset.card_le_card hsub1).trans (by simp)
  let g : ℕ → ℕ := fun n ↦ (n - d₀) / 10
  have hg_inj : Set.InjOn g (F₂ : Set ℕ) := fun n₁ hn₁ n₂ hn₂ heq ↦ by
    rcases Finset.mem_filter.mp hn₁ with ⟨hn₁F, hn₁gt⟩
    rcases Finset.mem_filter.mp hn₂ with ⟨hn₂F, hn₂gt⟩
    have hm₁ := (Finset.mem_filter.mp hn₁F).2.1
    have hm₂ := (Finset.mem_filter.mp hn₂F).2.1
    dsimp only [g] at heq
    omega
  have hg_sub : F₂.image g ⊆ (Finset.Icc 1 ⌊X⌋₊).filter (fun m ↦ ¬ IsBilinearPosRep A B C m) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
    rcases Finset.mem_filter.mp hn with ⟨hnF, hngt⟩
    rcases Finset.mem_filter.mp hnF with ⟨hnI, hnmod, hnnot⟩
    rcases Finset.mem_Icc.mp hnI with ⟨_, hnX⟩
    have h10 : 10 * g n + d₀ = n := by dsimp only [g]; omega
    have hm1 : 1 ≤ g n := by dsimp only [g]; omega
    have hmX : g n ≤ ⌊X⌋₊ := by dsimp only [g]; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmX⟩, ?_⟩
    rintro ⟨x, y, hx, hy, hxy⟩
    exact hnnot (by rw [← h10, ← hxy]; exact hsub x y hx hy)
  have hF₂_le : F₂.card ≤ bilinearMissedCount A B C X := by
    rw [bilinearMissedCount_def, ← Finset.card_image_of_injOn hg_inj]
    exact Finset.card_le_card hg_sub
  have hF_leR : (F.card : ℝ) ≤ (d₀ : ℝ) + (bilinearMissedCount A B C X : ℝ) := by
    exact_mod_cast hF_card ▸ Nat.add_le_add hF₁_le hF₂_le
  have hd₀_le : (d₀ : ℝ) ≤ (d₀ : ℝ) * X / (Real.log X) ^ (1 / (40 : ℝ)) := by
    have h1 : (1 : ℝ) ≤ X / (Real.log X) ^ (1 / (40 : ℝ)) :=
      (one_le_div hrpow40_pos).mpr (hrpow40_le_log.trans hlog_le_X)
    calc (d₀ : ℝ) = (d₀ : ℝ) * 1 := (mul_one _).symm
      _ ≤ (d₀ : ℝ) * (X / (Real.log X) ^ (1 / (40 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = (d₀ : ℝ) * X / (Real.log X) ^ (1 / (40 : ℝ)) := by ring
  have hmiss40 : (bilinearMissedCount A B C X : ℝ) ≤ K₀ * X / (Real.log X) ^ (1 / (40 : ℝ)) :=
    (hmiss X hX).trans (div_le_div_of_nonneg_left (by positivity) hrpow40_pos hrpow_le)
  calc (F.card : ℝ) ≤ (d₀ : ℝ) + (bilinearMissedCount A B C X : ℝ) := hF_leR
    _ ≤ (d₀ : ℝ) * X / (Real.log X) ^ (1 / (40 : ℝ)) +
          K₀ * X / (Real.log X) ^ (1 / (40 : ℝ)) := add_le_add hd₀_le hmiss40
    _ = (K₀ + (d₀ : ℝ)) * X / (Real.log X) ^ (1 / (40 : ℝ)) := by ring

private lemma missed_even_le_of_five_cases {S : Set ℕ} [DecidablePred (· ∈ S)]
    (h1 : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → 10 * bilinearForm 25 6 15 x y + 40 ∈ S)
    (h2 : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → 10 * bilinearForm 25 16 20 x y + 132 ∈ S)
    (h3 : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → 10 * bilinearForm 55 23 11 x y + 54 ∈ S)
    (h4 : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → 10 * bilinearForm 10 7 2 x y + 16 ∈ S)
    (h5 : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → 10 * bilinearForm 25 11 10 x y + 48 ∈ S) :
    ∃ K > 0, ∀ X : ℝ, 3 ≤ X →
      (((Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ Even n ∧ n ∉ S)).card : ℝ) ≤
        K * X / (Real.log X) ^ (1 / (40 : ℝ)) := by
  obtain ⟨K₁, hK₁, hb₁⟩ := card_missed_mod_ten_le_of_bilinear_subset
    (S := S) (A := 25) (B := 6) (C := 15) (d₀ := 40) (by decide) (by decide) (by decide) h1
  obtain ⟨K₂, hK₂, hb₂⟩ := card_missed_mod_ten_le_of_bilinear_subset
    (S := S) (A := 25) (B := 16) (C := 20) (d₀ := 132) (by decide) (by decide) (by decide) h2
  obtain ⟨K₃, hK₃, hb₃⟩ := card_missed_mod_ten_le_of_bilinear_subset
    (S := S) (A := 55) (B := 23) (C := 11) (d₀ := 54) (by decide) (by decide) (by decide) h3
  obtain ⟨K₄, hK₄, hb₄⟩ := card_missed_mod_ten_le_of_bilinear_subset
    (S := S) (A := 10) (B := 7) (C := 2) (d₀ := 16) (by decide) (by decide) (by decide) h4
  obtain ⟨K₅, hK₅, hb₅⟩ := card_missed_mod_ten_le_of_bilinear_subset
    (S := S) (A := 25) (B := 11) (C := 10) (d₀ := 48) (by decide) (by decide) (by decide) h5
  refine ⟨K₁ + K₂ + K₃ + K₄ + K₅, by positivity, fun X hX ↦ ?_⟩
  let F := (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ Even n ∧ n ∉ S)
  let R (t : ℕ) := (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ n % 10 = t ∧ n ∉ S)
  have hsub : F ⊆ R 0 ∪ R 2 ∪ R 4 ∪ R 6 ∪ R 8 := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, heven, hnS⟩
    rcases heven with ⟨k, rfl⟩
    have hm : (k + k) % 10 = 0 ∨ (k + k) % 10 = 2 ∨ (k + k) % 10 = 4 ∨
        (k + k) % 10 = 6 ∨ (k + k) % 10 = 8 := by omega
    rcases hm with h | h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, h, hnS⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, h, hnS⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, h, hnS⟩)))
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, h, hnS⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, h, hnS⟩)
  have hcard_le : F.card ≤ (R 0).card + (R 2).card + (R 4).card + (R 6).card + (R 8).card := by
    refine (Finset.card_le_card hsub).trans ?_
    have u1 := Finset.card_union_le (R 0 ∪ R 2 ∪ R 4 ∪ R 6) (R 8)
    have u2 := Finset.card_union_le (R 0 ∪ R 2 ∪ R 4) (R 6)
    have u3 := Finset.card_union_le (R 0 ∪ R 2) (R 4)
    have u4 := Finset.card_union_le (R 0) (R 2)
    omega
  have hcard_leR : (F.card : ℝ) ≤
      ((R 0).card : ℝ) + ((R 2).card : ℝ) + ((R 4).card : ℝ) + ((R 6).card : ℝ) +
        ((R 8).card : ℝ) := by
    exact_mod_cast hcard_le
  have hb₁' := hb₁ X hX; have hb₂' := hb₂ X hX; have hb₃' := hb₃ X hX
  have hb₄' := hb₄ X hX; have hb₅' := hb₅ X hX
  change ((R (40 % 10)).card : ℝ) ≤ _ at hb₁'
  change ((R (132 % 10)).card : ℝ) ≤ _ at hb₂'
  change ((R (54 % 10)).card : ℝ) ≤ _ at hb₃'
  change ((R (16 % 10)).card : ℝ) ≤ _ at hb₄'
  change ((R (48 % 10)).card : ℝ) ≤ _ at hb₅'
  norm_num only at hb₁' hb₂' hb₃' hb₄' hb₅'
  have hsum_eq : (K₁ + K₂ + K₃ + K₄ + K₅) * X / (Real.log X) ^ (1 / (40 : ℝ)) =
      K₁ * X / (Real.log X) ^ (1 / (40 : ℝ)) + K₂ * X / (Real.log X) ^ (1 / (40 : ℝ)) +
      K₃ * X / (Real.log X) ^ (1 / (40 : ℝ)) + K₄ * X / (Real.log X) ^ (1 / (40 : ℝ)) +
      K₅ * X / (Real.log X) ^ (1 / (40 : ℝ)) := by ring
  rw [hsum_eq]
  exact hcard_leR.trans (add_le_add (add_le_add (add_le_add (add_le_add hb₁' hb₂') hb₃') hb₄')
    hb₅')

/-- Quantitative density-one bound (`thm:main1`): for any nondegenerate regular pentagon
`Polygon.regular 5 c r θ₀` (`0 < r`), there exists `K > 0` such that the number of positive even
integers `n ≤ X` not in `AsymmetricPeriodSet c r θ₀` is at most `K * X / (log X)^{1/40}` for all
`X ≥ 3`. -/
theorem missedEvenAsymmetric_le (c : E2) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    ∃ K > 0, ∀ X : ℝ, 3 ≤ X →
      ((Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ Even n ∧
          n ∉ AsymmetricPeriodSet c r θ₀} : ℕ) : ℝ) ≤
        K * X / (Real.log X) ^ (1 / (40 : ℝ)) := by
  classical
  obtain ⟨K, hK, hle⟩ := missed_even_le_of_five_cases
    (fun x y _ _ ↦ asymmetricPeriodSet_contains_case1 c hr θ₀ x y)
    (fun x y _ _ ↦ asymmetricPeriodSet_contains_case2 c hr θ₀ x y)
    (fun x y _ _ ↦ asymmetricPeriodSet_contains_case3 c hr θ₀ x y)
    (fun x y _ _ ↦ asymmetricPeriodSet_contains_case4 c hr θ₀ x y)
    (fun x y _ _ ↦ asymmetricPeriodSet_contains_case5 c hr θ₀ x y)
  refine ⟨K, hK, fun X hX ↦ ?_⟩
  have hX0 : 0 ≤ X := by linarith
  have heq : {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ Even n ∧ n ∉ AsymmetricPeriodSet c r θ₀} =
      (((Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ Even n ∧ n ∉ AsymmetricPeriodSet c r θ₀) :
        Finset ℕ) : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
      Nat.le_floor_iff hX0]
    tauto
  rw [heq, Set.ncard_coe_finset]
  exact hle X hX

/-- Density-one limit (`thm:main1`): as `X → ∞`, the proportion of positive even integers `≤ X`
that occur as asymmetric combinatorial period lengths on `Polygon.regular 5 c r θ₀` tends to
`1`. -/
theorem tendsto_asymmetricPeriodSet_even_density (c : E2) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    Filter.Tendsto
      (fun X : ℝ ↦
        ((Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ Even n ∧
            n ∈ AsymmetricPeriodSet c r θ₀} : ℕ) : ℝ) /
          ((Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ Even n} : ℕ) : ℝ))
      Filter.atTop (nhds 1) := by
  classical
  obtain ⟨K, _, hmiss⟩ := missedEvenAsymmetric_le c hr θ₀
  have hlim : Filter.Tendsto (fun X : ℝ ↦ (4 * K) / (Real.log X) ^ (1 / (40 : ℝ)))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp Real.tendsto_log_atTop)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  refine Filter.eventually_atTop.mpr ⟨4, fun X hX ↦ ?_⟩
  have hX3 : 3 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log X :=
    lt_of_lt_of_le zero_lt_one (by
      simpa [Real.log_exp] using
        Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans hX3))
  have hrpow_pos : 0 < (Real.log X) ^ (1 / (40 : ℝ)) := Real.rpow_pos_of_pos hlog_pos _
  let E := (Finset.Icc 1 ⌊X⌋₊).filter Even
  let R := (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ Even n ∧ n ∈ AsymmetricPeriodSet c r θ₀)
  let M := (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ Even n ∧ n ∉ AsymmetricPeriodSet c r θ₀)
  have hE_eq : {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ Even n} = (E : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
      Nat.le_floor_iff hXpos.le, E]
    tauto
  have hR_eq : {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ Even n ∧ n ∈ AsymmetricPeriodSet c r θ₀} =
      (R : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
      Nat.le_floor_iff hXpos.le, R]
    tauto
  have hM_eq : {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ Even n ∧ n ∉ AsymmetricPeriodSet c r θ₀} =
      (M : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
      Nat.le_floor_iff hXpos.le, M]
    tauto
  rw [hR_eq, hE_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hmissM : (M.card : ℝ) ≤ K * X / (Real.log X) ^ (1 / (40 : ℝ)) := by
    have hm := hmiss X hX3
    rwa [hM_eq, Set.ncard_coe_finset] at hm
  have hsplit : R.card + M.card = E.card := by
    have h := Finset.card_filter_add_card_filter_not (s := E)
      (p := fun n ↦ n ∈ AsymmetricPeriodSet c r θ₀)
    have hR : E.filter (fun n ↦ n ∈ AsymmetricPeriodSet c r θ₀) = R := by
      ext n; simp only [E, R, Finset.mem_filter, and_assoc]
    have hM : E.filter (fun n ↦ n ∉ AsymmetricPeriodSet c r θ₀) = M := by
      ext n; simp only [E, M, Finset.mem_filter, and_assoc]
    rwa [hR, hM] at h
  have hE_ge : X / 4 ≤ (E.card : ℝ) := by
    have hsubE : (Finset.Icc 1 (⌊X⌋₊ / 2)).image (fun k ↦ 2 * k) ⊆ E := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨k, by ring⟩⟩
    have hcard_ge : ⌊X⌋₊ / 2 ≤ E.card := by
      have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by
        dsimp only at h
        omega
      have hc := Finset.card_le_card hsubE
      rw [Finset.card_image_of_injOn hinj.injOn, Nat.card_Icc] at hc
      simpa using hc
    have hfl : X - 1 < (⌊X⌋₊ : ℝ) := Nat.sub_one_lt_floor X
    have hcast : ((⌊X⌋₊ / 2 : ℕ) : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hcard_ge
    have hdiv : (⌊X⌋₊ : ℝ) - 1 ≤ 2 * ((⌊X⌋₊ / 2 : ℕ) : ℝ) := by
      have hnat : ⌊X⌋₊ - 1 ≤ 2 * (⌊X⌋₊ / 2) := by omega
      have h1fl : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
      have hnatR : ((⌊X⌋₊ - 1 : ℕ) : ℝ) ≤ ((2 * (⌊X⌋₊ / 2) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rwa [Nat.cast_sub h1fl, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hnatR
    linarith
  have hE_pos : 0 < (E.card : ℝ) := by linarith
  have hsplitR : (R.card : ℝ) + (M.card : ℝ) = (E.card : ℝ) := by exact_mod_cast hsplit
  have hdiv_sub : (R.card : ℝ) / (E.card : ℝ) - 1 = -((M.card : ℝ) / (E.card : ℝ)) := by
    field_simp [hE_pos.ne']
    linarith
  rw [Real.norm_eq_abs, hdiv_sub, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _)
    hE_pos.le)]
  calc (M.card : ℝ) / (E.card : ℝ)
      ≤ (K * X / (Real.log X) ^ (1 / (40 : ℝ))) / (E.card : ℝ) :=
        div_le_div_of_nonneg_right hmissM hE_pos.le
    _ ≤ (K * X / (Real.log X) ^ (1 / (40 : ℝ))) / (X / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hE_ge
    _ = 4 * K / (Real.log X) ^ (1 / (40 : ℝ)) := by
        field_simp [hXpos.ne', hrpow_pos.ne']

/-- Semigroup-image version of Theorem `thm:main1`: the number of positive even integers `≤ X`
not realized by `combPeriod` on asymmetric elements of `Γ⁺` is `O(X / (log X)^{1/40})`. -/
theorem missedEvenCombPeriod_le :
    ∃ K > 0, ∀ X : ℝ, 3 ≤ X →
      ((Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ Even n ∧
          ¬ ∃ γ ∈ heckeSemigroup, IsAsymmetricElement γ ∧ combPeriod γ = (n : ℤ)} : ℕ) : ℝ) ≤
        K * X / (Real.log X) ^ (1 / (40 : ℝ)) := by
  classical
  let S : Set ℕ :=
    {n : ℕ | ∃ γ ∈ heckeSemigroup, IsAsymmetricElement γ ∧ combPeriod γ = (n : ℤ)}
  obtain ⟨K, hK, hle⟩ := missed_even_le_of_five_cases (S := S)
    (fun x y _ _ ↦ by
      have h := trilinear_case1_repaired x y
      refine combPeriod_contains_of_case (d₀ := 20) ⟨h.1, ?_⟩
      rw [h.2, bilinearForm_def]; push_cast; ring)
    (fun x y _ _ ↦ by
      have h := trilinear_case2 x y
      refine combPeriod_contains_of_case (d₀ := 66) ⟨h.1, ?_⟩
      rw [h.2, bilinearForm_def]; push_cast; ring)
    (fun x y _ _ ↦ by
      have h := trilinear_case3 x y
      refine combPeriod_contains_of_case (d₀ := 27) ⟨h.1, ?_⟩
      rw [h.2, bilinearForm_def]; push_cast; ring)
    (fun x y _ _ ↦ by
      have h := trilinear_case4 x y
      refine combPeriod_contains_of_case (d₀ := 8) ⟨h.1, ?_⟩
      rw [h.2, bilinearForm_def]; push_cast; ring)
    (fun x y _ _ ↦ by
      have h := trilinear_case5 x y
      refine combPeriod_contains_of_case (d₀ := 24) ⟨h.1, ?_⟩
      rw [h.2, bilinearForm_def]; push_cast; ring)
  refine ⟨K, hK, fun X hX ↦ ?_⟩
  have hX0 : 0 ≤ X := by linarith
  have heq : {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ Even n ∧
      ¬ ∃ γ ∈ heckeSemigroup, IsAsymmetricElement γ ∧ combPeriod γ = (n : ℤ)} =
      (((Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ Even n ∧ n ∉ S) : Finset ℕ) : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
      Nat.le_floor_iff hX0, S]
    tauto
  rw [heq, Set.ncard_coe_finset]
  exact hle X hX

/-- Union of the five nonnegative-input bilinear residue-class period families from Section 4
(`thm:main1`, Cases 1–5). -/
def FiveFamiliesPeriodSet : Set ℕ :=
  {n : ℕ |
    (∃ x y : ℕ, n = 10 * bilinearForm 25 6 15 x y + 40) ∨
    (∃ x y : ℕ, n = 10 * bilinearForm 25 16 20 x y + 132) ∨
    (∃ x y : ℕ, n = 10 * bilinearForm 55 23 11 x y + 54) ∨
    (∃ x y : ℕ, n = 10 * bilinearForm 10 7 2 x y + 16) ∨
    (∃ x y : ℕ, n = 10 * bilinearForm 25 11 10 x y + 48)}

/-- Congruence-based decidable characterization of `FiveFamiliesPeriodSet`. -/
theorem mem_fiveFamiliesPeriodSet_iff (n : ℕ) :
    n ∈ FiveFamiliesPeriodSet ↔
      (40 ≤ n ∧ n % 10 = 0 ∧ IsBilinearNatRep 25 6 15 ((n - 40) / 10)) ∨
      (132 ≤ n ∧ n % 10 = 2 ∧ IsBilinearNatRep 25 16 20 ((n - 132) / 10)) ∨
      (54 ≤ n ∧ n % 10 = 4 ∧ IsBilinearNatRep 55 23 11 ((n - 54) / 10)) ∨
      (16 ≤ n ∧ n % 10 = 6 ∧ IsBilinearNatRep 10 7 2 ((n - 16) / 10)) ∨
      (48 ≤ n ∧ n % 10 = 8 ∧ IsBilinearNatRep 25 11 10 ((n - 48) / 10)) := by
  constructor
  · rintro (⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩)
    · exact Or.inl ⟨by omega, by omega, x, y, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, x, y, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, x, y, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, x, y, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, x, y, by omega⟩)))
  · rintro (⟨h1, h2, x, y, hxy⟩ | ⟨h1, h2, x, y, hxy⟩ | ⟨h1, h2, x, y, hxy⟩ |
        ⟨h1, h2, x, y, hxy⟩ | ⟨h1, h2, x, y, hxy⟩)
    · exact Or.inl ⟨x, y, by omega⟩
    · exact Or.inr (Or.inl ⟨x, y, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x, y, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, y, by omega⟩)))

/-- Constructive decidability of membership in `FiveFamiliesPeriodSet`. -/
instance instDecidableMemFiveFamiliesPeriodSet : DecidablePred (· ∈ FiveFamiliesPeriodSet) :=
  fun n ↦ decidable_of_iff' _ (mem_fiveFamiliesPeriodSet_iff n)

/-- Every period in `FiveFamiliesPeriodSet` occurs in `AsymmetricPeriodSet c r θ₀`. -/
theorem fiveFamiliesPeriodSet_subset_asymmetricPeriodSet (c : E2) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    FiveFamiliesPeriodSet ⊆ AsymmetricPeriodSet c r θ₀ := by
  rintro n (⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩)
  · exact asymmetricPeriodSet_contains_case1 c hr θ₀ x y
  · exact asymmetricPeriodSet_contains_case2 c hr θ₀ x y
  · exact asymmetricPeriodSet_contains_case3 c hr θ₀ x y
  · exact asymmetricPeriodSet_contains_case4 c hr θ₀ x y
  · exact asymmetricPeriodSet_contains_case5 c hr θ₀ x y

/-- Remark `rmk:missed` lower bound: the five bilinear families of Section 4 miss at least
`c * X / log X` positive even integers `≤ X` for all sufficiently large `X`. -/
theorem fiveFamiliesMissedCount_ge :
    ∃ c > 0, ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      c * X / Real.log X ≤
        (((Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ Even n ∧ n ∉ FiveFamiliesPeriodSet)).card : ℝ) := by
  obtain ⟨c₁, hc₁, Y₀, hY₀, hge⟩ :=
    bilinearNatMissedCount_ge (A := 25) (B := 6) (C := 15)
      (by decide) (by decide) (by decide) (by decide)
  refine ⟨c₁ / 20, by positivity, max 80 (10 * Y₀ + 40),
    le_trans (by norm_num : (3 : ℝ) ≤ 80) (le_max_left _ _), fun X hX ↦ ?_⟩
  have hX80 : 80 ≤ X := (le_max_left _ _).trans hX
  have hXY₀ : 10 * Y₀ + 40 ≤ X := (le_max_right _ _).trans hX
  let Y : ℝ := (X - 40) / 10
  have hY_ge : Y₀ ≤ Y := by dsimp [Y]; linarith
  have hY3 : 3 ≤ Y := hY₀.trans hY_ge
  have hY_le_X : Y ≤ X := by dsimp [Y]; linarith
  have hX_div : X / 20 ≤ Y := by dsimp [Y]; linarith
  have hlogX_pos : 0 < Real.log X :=
    lt_of_lt_of_le zero_lt_one (by
      simpa [Real.log_exp] using
        Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans (by linarith)))
  have hlogY_pos : 0 < Real.log Y :=
    lt_of_lt_of_le zero_lt_one (by
      simpa [Real.log_exp] using
        Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans hY3))
  have hlog_mono : Real.log Y ≤ Real.log X := Real.log_le_log (by linarith) hY_le_X
  let S := (Finset.Icc 1 ⌊Y⌋₊).filter (fun k ↦ ¬ IsBilinearNatRep 25 6 15 k)
  let T := (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ Even n ∧ n ∉ FiveFamiliesPeriodSet)
  let f : ℕ → ℕ := fun k ↦ 10 * k + 40
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by dsimp [f] at h; omega
  have hsub : S.image f ⊆ T := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
    rcases Finset.mem_filter.mp hk with ⟨hkI, hnot⟩
    rcases Finset.mem_Icc.mp hkI with ⟨hk1, hkY⟩
    have hfk_le : f k ≤ ⌊X⌋₊ := by
      refine Nat.le_floor ?_
      have hk_real : (k : ℝ) ≤ Y :=
        (by exact_mod_cast hkY : (k : ℝ) ≤ (⌊Y⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
      dsimp [f, Y] at hk_real ⊢
      push_cast; linarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [f]; omega, hfk_le⟩,
      ⟨5 * k + 20, by dsimp [f]; ring⟩, ?_⟩
    rintro (⟨x, y, h⟩ | ⟨x, y, h⟩ | ⟨x, y, h⟩ | ⟨x, y, h⟩ | ⟨x, y, h⟩)
    · exact hnot ⟨x, y, by dsimp [f] at h; omega⟩
    all_goals dsimp [f] at h; omega
  have hcard_le : (bilinearNatMissedCount 25 6 15 Y : ℝ) ≤ (T.card : ℝ) := by
    rw [bilinearNatMissedCount_def]
    exact_mod_cast
      (Finset.card_image_of_injective S hf_inj).symm.trans_le (Finset.card_le_card hsub)
  calc (c₁ / 20) * X / Real.log X
      = c₁ * (X / 20) / Real.log X := by ring
    _ ≤ c₁ * Y / Real.log X :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX_div hc₁.le) hlogX_pos.le
    _ ≤ c₁ * Y / Real.log Y :=
        div_le_div_of_nonneg_left (by positivity) hlogY_pos hlog_mono
    _ ≤ (bilinearNatMissedCount 25 6 15 Y : ℝ) := hge Y hY_ge
    _ ≤ (T.card : ℝ) := hcard_le

end Papers.arxiv_2409_10682
