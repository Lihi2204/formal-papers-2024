module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Borodulin-Nadzieja, Barnabás Farkas,
   Sebastian Jachimek, Anna Pelczar-Barwacz, "The zoo of combinatorial Banach spaces",
   arXiv:2404.01733, https://arxiv.org/abs/2404.01733, DOI:
   https://doi.org/10.4064/sm240407-14-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01733.IntervalFarah
import Mathlib.Analysis.PSeries

/-!
# Example 4.10 ("$\mathcal{S}_1$ in $\mathcal{S}_2$")

This module formalizes Example 4.10 (`\label{exa-S1S2}`, `ZOO-fin.tex:552–576`) of *The zoo of
combinatorial Banach spaces* (`arXiv:2404.01733`) under standard Lean axioms:

- Maximal consecutive $\mathcal{S}_1$-intervals $J_r = \{k \in \mathbb{N} : 2^r \le k + 1 <
  2^{r+1}\}$ (`s1MaxInterval`) and maximal consecutive $\mathcal{S}_2$-intervals
  $I_n = \bigcup_{r = R_n}^{R_{n+1} - 1} J_r$ (`s2MaxInterval`) where $R_0 = 0$,
  $R_{n+1} = R_n + 2^{R_n}$ (`s2Tower`).
- Block families $\mathcal{Q}_n = \{E \subseteq I_n : E \text{ covered by } \le s_n \text{ sets in }
  \mathcal{S}_1\}$ with $s_n = \lfloor 2 \cdot 2^{R_n} / (n + 1)^2 \rfloor \ge 1$
  (`s1CoverBlockFamily`) and $s_n \to \infty$, defining `s1InS2IntervalFarah`.
- Greedy consecutive $\mathcal{S}_1$-decomposition tail bound $2^{s - 1} |E \setminus A'| < |E|$
  (`exists_s1Cover_subset_compl_card_lt`, `ZOO-fin.tex:559–560`) and proof that
  `s1InS2IntervalFarah` satisfies $(U_S)$ (`hasUniformSchur_s1InS2IntervalFarah`).
- Explicit normalized block sequence $\lambda^2_n$ on $I_n$ proving that
  $X_{\mathrm{iFh}(\mathcal{Q})}$ contains an isomorphic copy of $c_0$
  (`containsCopy_zeroAtInfty_s1InS2IntervalFarah`).

## Main declarations

- `Papers.arxiv_2404_01733.s2Tower`, `Papers.arxiv_2404_01733.s2MaxInterval`,
  `Papers.arxiv_2404_01733.s1InS2IntervalFarah`
- `Papers.arxiv_2404_01733.exists_s1Cover_subset_compl_card_lt`,
  `Papers.arxiv_2404_01733.hasUniformSchur_s1InS2IntervalFarah`,
  `Papers.arxiv_2404_01733.containsCopy_zeroAtInfty_s1InS2IntervalFarah`

## Source correspondence

- `ZOO-fin.tex`, lines 552–576 (Example 4.10 `\label{exa-S1S2}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01733

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

/-! ### 1. Maximal $\mathcal{S}_1$- and $\mathcal{S}_2$-intervals and quotas -/

section S1InS2Defs

/-- Tower sequence $R_0 = 0$, $R_{n+1} = R_n + 2^{R_n}$ indexing the endpoints of maximal
consecutive $\mathcal{S}_2$-intervals (`ZOO-fin.tex:553`). -/
def s2Tower : ℕ → ℕ
  | 0 => 0
  | n + 1 => s2Tower n + 2 ^ s2Tower n

theorem s2Tower_strictMono : StrictMono s2Tower :=
  strictMono_nat_of_lt_succ fun n ↦ by
    change s2Tower n < s2Tower n + 2 ^ s2Tower n
    have hp : 0 < 2 ^ s2Tower n := by positivity
    omega

theorem two_mul_le_s2Tower_add_one (n : ℕ) : 2 * n ≤ s2Tower n + 1 := by
  induction n with
  | zero => simp [s2Tower]
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [s2Tower]
    · have hpos : 1 ≤ s2Tower n :=
        Nat.succ_le_of_lt (by simpa [s2Tower] using s2Tower_strictMono (Nat.pos_of_ne_zero hn0))
      have h2 : 2 ≤ 2 ^ s2Tower n := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ s2Tower n := Nat.pow_le_pow_right (by omega) hpos
      change 2 * (n + 1) ≤ s2Tower n + 2 ^ s2Tower n + 1
      omega

/-- Unique index $n$ such that $R_n \le r < R_{n+1}$. -/
private theorem exists_unique_s2Tower_interval (r : ℕ) :
    ∃ n : ℕ, s2Tower n ≤ r ∧ r < s2Tower (n + 1) := by
  have hex : ∃ m : ℕ, r < s2Tower m := ⟨r + 1, lt_of_lt_of_le (Nat.lt_succ_self r)
    (s2Tower_strictMono.id_le (r + 1))⟩
  let m₀ := Nat.find hex
  have hm₀ : r < s2Tower m₀ := Nat.find_spec hex
  have hm₀_pos : 0 < m₀ := by
    by_contra h0
    have hm0 : m₀ = 0 := by omega
    rw [hm0] at hm₀
    simp [s2Tower] at hm₀
  refine ⟨m₀ - 1, ?_, ?_⟩
  · exact not_lt.mp (Nat.find_min hex (Nat.sub_lt hm₀_pos zero_lt_one))
  · rwa [Nat.sub_add_cancel hm₀_pos]

/-- Maximal consecutive $\mathcal{S}_1$-interval $J_r = \{k \in \mathbb{N} : 2^r \le k + 1 <
2^{r+1}\}$. -/
def s1MaxInterval (r : ℕ) : Set ℕ :=
  {k : ℕ | 2 ^ r ≤ k + 1 ∧ k + 1 < 2 ^ (r + 1)}

theorem s1MaxInterval_def (r : ℕ) :
    s1MaxInterval r = {k : ℕ | 2 ^ r ≤ k + 1 ∧ k + 1 < 2 ^ (r + 1)} := by rfl

/-- Maximal consecutive $\mathcal{S}_1$-interval $J_r = [2^r - 1, 2^{r+1} - 1)$ as a `Finset ℕ`. -/
def s1MaxIntervalFinset (r : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ r - 1) (2 ^ (r + 1) - 1)

@[simp]
theorem coe_s1MaxIntervalFinset (r : ℕ) :
    (s1MaxIntervalFinset r : Set ℕ) = s1MaxInterval r := by
  ext k
  simp only [s1MaxIntervalFinset, Finset.mem_coe, Finset.mem_Ico, s1MaxInterval_def]
  change (2 ^ r - 1 ≤ k ∧ k < 2 ^ (r + 1) - 1) ↔ 2 ^ r ≤ k + 1 ∧ k + 1 < 2 ^ (r + 1)
  have hp1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
  have hp2 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
  omega

@[simp]
theorem card_s1MaxIntervalFinset (r : ℕ) : (s1MaxIntervalFinset r).card = 2 ^ r := by
  rw [s1MaxIntervalFinset, Nat.card_Ico]
  have hp1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
  have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
  omega

theorem mem_s1MaxInterval_iff_log {r k : ℕ} :
    k ∈ s1MaxInterval r ↔ Nat.log 2 (k + 1) = r := by
  rw [s1MaxInterval_def]
  change (2 ^ r ≤ k + 1 ∧ k + 1 < 2 ^ (r + 1)) ↔ Nat.log 2 (k + 1) = r
  refine ⟨fun ⟨hle, hlt⟩ ↦ le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt))
    ((Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hle),
    fun h ↦ by
      subst h
      exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by omega) (k + 1)⟩⟩

/-- Maximal consecutive $\mathcal{S}_2$-interval
$I_n = \{k \in \mathbb{N} : 2^{R_n} \le k + 1 < 2^{R_{n+1}}\} = \bigcup_{r = R_n}^{R_{n+1}-1} J_r$
(`ZOO-fin.tex:553`). -/
def s2MaxInterval (n : ℕ) : Set ℕ :=
  {k : ℕ | 2 ^ s2Tower n ≤ k + 1 ∧ k + 1 < 2 ^ s2Tower (n + 1)}

theorem s2MaxInterval_def (n : ℕ) :
    s2MaxInterval n = {k : ℕ | 2 ^ s2Tower n ≤ k + 1 ∧ k + 1 < 2 ^ s2Tower (n + 1)} := by rfl

/-- Maximal consecutive $\mathcal{S}_2$-interval $I_n = [2^{R_n} - 1, 2^{R_{n+1}} - 1)$ as a
`Finset ℕ`. -/
def s2MaxIntervalFinset (n : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ s2Tower n - 1) (2 ^ s2Tower (n + 1) - 1)

@[simp]
theorem coe_s2MaxIntervalFinset (n : ℕ) :
    (s2MaxIntervalFinset n : Set ℕ) = s2MaxInterval n := by
  ext k
  simp only [s2MaxIntervalFinset, Finset.mem_coe, Finset.mem_Ico, s2MaxInterval_def]
  change (2 ^ s2Tower n - 1 ≤ k ∧ k < 2 ^ s2Tower (n + 1) - 1) ↔
    2 ^ s2Tower n ≤ k + 1 ∧ k + 1 < 2 ^ s2Tower (n + 1)
  have hp1 : 1 ≤ 2 ^ s2Tower n := Nat.one_le_pow _ _ (by omega)
  have hp2 : 1 ≤ 2 ^ s2Tower (n + 1) := Nat.one_le_pow _ _ (by omega)
  omega

theorem mem_s2MaxInterval_iff_log {n k : ℕ} :
    k ∈ s2MaxInterval n ↔ s2Tower n ≤ Nat.log 2 (k + 1) ∧ Nat.log 2 (k + 1) < s2Tower (n + 1) := by
  rw [s2MaxInterval_def]
  change (2 ^ s2Tower n ≤ k + 1 ∧ k + 1 < 2 ^ s2Tower (n + 1)) ↔ _
  rw [Nat.le_log_iff_pow_le (by omega) (by omega),
    Nat.log_lt_iff_lt_pow (by omega) (by omega)]

theorem s2MaxInterval_pairwiseDisjoint : Pairwise (Disjoint on s2MaxInterval) := by
  intro m n hmn
  rw [Function.onFun, disjoint_left]
  intro k hkm hkn
  rw [mem_s2MaxInterval_iff_log] at hkm hkn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hle := s2Tower_strictMono.monotone (by omega : m + 1 ≤ n)
    omega
  · have hle := s2Tower_strictMono.monotone (by omega : n + 1 ≤ m)
    omega

theorem iUnion_s2MaxInterval : (⋃ n : ℕ, s2MaxInterval n) = univ :=
  eq_univ_iff_forall.mpr fun k ↦ by
    obtain ⟨n, hn⟩ := exists_unique_s2Tower_interval (Nat.log 2 (k + 1))
    exact mem_iUnion.mpr ⟨n, mem_s2MaxInterval_iff_log.mpr hn⟩

theorem s2MaxIntervalFinset_eq_biUnion (n : ℕ) :
    s2MaxIntervalFinset n =
      (Finset.Ico (s2Tower n) (s2Tower (n + 1))).biUnion s1MaxIntervalFinset := by
  ext k
  rw [← Finset.mem_coe, coe_s2MaxIntervalFinset, mem_s2MaxInterval_iff_log,
    Finset.mem_biUnion]
  refine ⟨fun hk ↦ ⟨Nat.log 2 (k + 1), Finset.mem_Ico.mpr hk, ?_⟩,
    fun ⟨r, hr, hkr⟩ ↦ ?_⟩
  · rw [← Finset.mem_coe, coe_s1MaxIntervalFinset, mem_s1MaxInterval_iff_log]
  · rw [← Finset.mem_coe, coe_s1MaxIntervalFinset, mem_s1MaxInterval_iff_log] at hkr
    rwa [hkr, ← Finset.mem_Ico]

/-- Quota $s_n = \lfloor 2 \min_1(I_n) / (n + 1)^2 \rfloor = (2 \cdot 2^{R_n}) / (n + 1)^2$
(`ZOO-fin.tex:556`). -/
def s1InS2Quota (n : ℕ) : ℕ :=
  (2 * 2 ^ s2Tower n) / (n + 1) ^ 2

theorem one_le_s1InS2Quota (n : ℕ) : 1 ≤ s1InS2Quota n := by
  dsimp [s1InS2Quota]
  have hle : (n + 1) ^ 2 ≤ 2 * 2 ^ s2Tower n := by
    have h4 : (n + 1) ^ 2 ≤ 4 ^ n := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rcases eq_or_ne n 0 with rfl | hn0
        · norm_num
        · have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
          calc (n + 2) ^ 2 = (n + 1) ^ 2 + (2 * n + 3) := by ring
            _ ≤ (n + 1) ^ 2 + 3 * (n + 1) ^ 2 := by nlinarith
            _ = 4 * (n + 1) ^ 2 := by ring
            _ ≤ 4 * 4 ^ n := Nat.mul_le_mul_left 4 ih
            _ = 4 ^ (n + 1) := by ring
    have hpow : 4 ^ n ≤ 2 * 2 ^ s2Tower n := by
      have hexp := two_mul_le_s2Tower_add_one n
      calc 4 ^ n = 2 ^ (2 * n) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 2 ^ (s2Tower n + 1) := Nat.pow_le_pow_right (by omega) hexp
        _ = 2 * 2 ^ s2Tower n := by ring
    exact h4.trans hpow
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hle)

theorem tendsto_s1InS2Quota_atTop : Tendsto s1InS2Quota atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have hcube (n : ℕ) (hn : 3 ≤ n) : (n + 1) ^ 3 ≤ 2 * 2 ^ s2Tower n := by
    induction n, hn using Nat.le_induction with
    | base =>
      have hr3 : s2Tower 3 = 11 := by decide
      rw [hr3]; norm_num
    | succ n hn ih =>
      have hr_ge : 3 ≤ s2Tower n := by
        have := two_mul_le_s2Tower_add_one n; omega
      have h8 : 8 ≤ 2 ^ s2Tower n := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ s2Tower n := Nat.pow_le_pow_right (by omega) hr_ge
      have hstep : (n + 2) ^ 3 ≤ 8 * (n + 1) ^ 3 := by
        have h2 : n + 2 ≤ 2 * (n + 1) := by omega
        calc (n + 2) ^ 3 ≤ (2 * (n + 1)) ^ 3 := Nat.pow_le_pow_left h2 3
          _ = 8 * (n + 1) ^ 3 := by ring
      calc (n + 2) ^ 3 ≤ 8 * (n + 1) ^ 3 := hstep
        _ ≤ 8 * (2 * 2 ^ s2Tower n) := Nat.mul_le_mul_left 8 ih
        _ ≤ 2 ^ (2 ^ s2Tower n) * (2 * 2 ^ s2Tower n) := by
            refine Nat.mul_le_mul_right _ ?_
            calc 8 = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ (2 ^ s2Tower n) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = 2 * 2 ^ s2Tower (n + 1) := by
            change _ = 2 * 2 ^ (s2Tower n + 2 ^ s2Tower n)
            rw [pow_add]
            ring
  refine Filter.eventually_atTop.mpr ⟨max M 3, fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := (le_max_right M 3).trans hn
  have hM : M ≤ n + 1 := by have := (le_max_left M 3).trans hn; omega
  refine hM.trans ((Nat.le_div_iff_mul_le (by positivity)).mpr ?_)
  calc (n + 1) * (n + 1) ^ 2 = (n + 1) ^ 3 := by ring
    _ ≤ 2 * 2 ^ s2Tower n := hcube n hn3

/-- Predicate `IsCoveredByS1 S s`: the set $S \subseteq \mathbb{N}$ can be covered by at most $s$
sets from $\mathcal{S}_1$ (`ZOO-fin.tex:554`). -/
def IsCoveredByS1 (S : Set ℕ) (s : ℕ) : Prop :=
  ∃ G : Fin s → Set ℕ, (∀ i, G i ∈ schreierOne) ∧ S ⊆ ⋃ i, G i

theorem isCoveredByS1_mono_set {S₁ S₂ : Set ℕ} {s : ℕ} (h : S₁ ⊆ S₂) (hcov : IsCoveredByS1 S₂ s) :
    IsCoveredByS1 S₁ s := by
  rcases hcov with ⟨G, hG, hsub⟩
  exact ⟨G, hG, h.trans hsub⟩

theorem isCoveredByS1_empty (s : ℕ) : IsCoveredByS1 ∅ s :=
  ⟨fun _ ↦ ∅, fun _ ↦ IsFHC.empty_mem, empty_subset _⟩

theorem isCoveredByS1_singleton {s : ℕ} (hs : 1 ≤ s) (k : ℕ) : IsCoveredByS1 {k} s := by
  refine ⟨fun _ ↦ {k}, fun _ ↦ singleton_mem_fhc schreierOne k, ?_⟩
  intro x hx
  exact mem_iUnion.mpr ⟨⟨0, hs⟩, hx⟩

/-- Block family $\mathcal{Q}_n = \{E \subseteq I_n : E \text{ can be covered by } \le s_n \text{
sets from } \mathcal{S}_1\}$ (`ZOO-fin.tex:554`). -/
def s1CoverBlockFamily (n : ℕ) : Set (Set (s2MaxInterval n)) :=
  {E : Set (s2MaxInterval n) | IsCoveredByS1 (Subtype.val '' E) (s1InS2Quota n)}

theorem s1CoverBlockFamily_def (n : ℕ) :
    s1CoverBlockFamily n =
      {E : Set (s2MaxInterval n) | IsCoveredByS1 (Subtype.val '' E) (s1InS2Quota n)} := by rfl

instance instIsFHCS1CoverBlockFamily (n : ℕ) : IsFHC (s1CoverBlockFamily n) where
  subset_mem A B hAB hB := isCoveredByS1_mono_set (image_mono hAB) hB
  empty_mem := by simpa [s1CoverBlockFamily_def] using isCoveredByS1_empty (s1InS2Quota n)
  covers z := ⟨{z}, by simpa [s1CoverBlockFamily_def] using
    isCoveredByS1_singleton (one_le_s1InS2Quota n) z.1, mem_singleton z⟩
  finite _ _ := by
    have _ : Finite (s2MaxInterval n) :=
      (coe_s2MaxIntervalFinset n ▸ (s2MaxIntervalFinset n).finite_toSet).to_subtype
    exact Set.toFinite _

/-- **Example 4.10 — "$\mathcal{S}_1$ in $\mathcal{S}_2$" (`\label{exa-S1S2}`,
`ZOO-fin.tex:553–555`)**: $\mathrm{iFh}(\mathcal{Q})$ for the $\mathcal{S}_1$-covering block
families $\mathcal{Q}_n$ on maximal $\mathcal{S}_2$-intervals $I_n$. -/
def s1InS2IntervalFarah : Set (Set ℕ) :=
  intervalFarahFamilyGen s2MaxInterval s1CoverBlockFamily

theorem s1InS2IntervalFarah_def :
    s1InS2IntervalFarah = intervalFarahFamilyGen s2MaxInterval s1CoverBlockFamily := by rfl

instance instIsFHCS1InS2IntervalFarah : IsFHC s1InS2IntervalFarah := by
  rw [s1InS2IntervalFarah_def]
  exact isFHC_intervalFarahFamilyGen s2MaxInterval_pairwiseDisjoint iUnion_s2MaxInterval
    s1CoverBlockFamily

theorem isEverywherePerfect_s1InS2IntervalFarah :
    IsEverywherePerfect s1InS2IntervalFarah := by
  rw [s1InS2IntervalFarah_def]
  exact isEverywherePerfect_intervalFarahFamilyGen s2MaxInterval_pairwiseDisjoint
    iUnion_s2MaxInterval
    (fun n ↦ coe_s2MaxIntervalFinset n ▸ (s2MaxIntervalFinset n).finite_toSet)
    s1CoverBlockFamily

end S1InS2Defs

/-! ### 2. Greedy $\mathcal{S}_1$-decomposition and property $(U_S)$ (`ZOO-fin.tex:559–568`) -/

section S1GreedyAndUniformSchur

/-- Greedy initial maximal $\mathcal{S}_1$-piece of a finite set $S \subseteq \mathbb{N}$. -/
private def greedyS1Head (S : Finset ℕ) : Finset ℕ :=
  if h : S.Nonempty then
    let a := S.min' h
    if hle : S.card ≤ a + 1 then S
    else
      let cand := S.filter fun t ↦ a + 1 ≤ (S.filter (· ≤ t)).card
      have hcand : cand.Nonempty := ⟨S.max' h, Finset.mem_filter.mpr
        ⟨Finset.max'_mem S h, by
          have heq : S.filter (· ≤ S.max' h) = S :=
            Finset.filter_eq_self.mpr fun x hx ↦ Finset.le_max' S x hx
          rw [heq]; exact (not_le.mp hle).le⟩⟩
      S.filter (· ≤ cand.min' hcand)
  else ∅

private def greedyS1Tail (S : Finset ℕ) : Finset ℕ :=
  S \ greedyS1Head S

private theorem greedyS1Head_subset (S : Finset ℕ) : greedyS1Head S ⊆ S := by
  dsimp [greedyS1Head]
  split_ifs
  · exact Subset.rfl
  · exact Finset.filter_subset _ S
  · exact Finset.empty_subset S

private theorem greedyS1Head_nonempty_of_nonempty {S : Finset ℕ} (h : S.Nonempty) :
    (greedyS1Head S).Nonempty := by
  dsimp [greedyS1Head]
  simp only [h, ↓reduceDIte]
  split_ifs with hle
  · exact h
  · exact ⟨S.min' h, Finset.mem_filter.mpr ⟨Finset.min'_mem S h,
      Finset.min'_le S _ (Finset.mem_of_mem_filter _ (Finset.min'_mem _ _))⟩⟩

private theorem greedyS1Head_card_of_gt {S : Finset ℕ} (h : S.Nonempty)
    (hgt : S.min' h + 1 < S.card) :
    (greedyS1Head S).card = S.min' h + 1 := by
  let a := S.min' h
  let cand := S.filter fun t ↦ a + 1 ≤ (S.filter (· ≤ t)).card
  have hcand : cand.Nonempty := ⟨S.max' h, Finset.mem_filter.mpr
    ⟨Finset.max'_mem S h, by
      have heq : S.filter (· ≤ S.max' h) = S :=
        Finset.filter_eq_self.mpr fun x hx ↦ Finset.le_max' S x hx
      rw [heq]; exact hgt.le⟩⟩
  let t₀ := cand.min' hcand
  have ht₀_mem : t₀ ∈ cand := Finset.min'_mem cand hcand
  have hnot_le : ¬ S.card ≤ a + 1 := not_le.mpr hgt
  have hhead_eq : greedyS1Head S = S.filter (· ≤ t₀) := by
    simp [greedyS1Head, h, a, hnot_le, cand, t₀]
  rw [hhead_eq]
  have hge : a + 1 ≤ (S.filter (· ≤ t₀)).card := (Finset.mem_filter.mp ht₀_mem).2
  refine le_antisymm ?_ hge
  by_contra hlt_c
  push Not at hlt_c
  let F := (S.filter (· ≤ t₀)).erase t₀
  have ht₀_F : t₀ ∈ S.filter (· ≤ t₀) :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht₀_mem).1, le_rfl⟩
  have hF_card : a + 1 ≤ F.card := by
    rw [Finset.card_erase_of_mem ht₀_F]; omega
  have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
  let t' := F.max' hF_ne
  have ht'_F : t' ∈ F := Finset.max'_mem F hF_ne
  have ht'_S : t' ∈ S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ht'_F)).1
  have ht'_lt : t' < t₀ := lt_of_le_of_ne
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase ht'_F)).2 (Finset.mem_erase.mp ht'_F).1
  have hF_sub : F ⊆ S.filter (· ≤ t') := fun x hx ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1,
      Finset.le_max' F x hx⟩
  have ht'_cand : t' ∈ cand := Finset.mem_filter.mpr
    ⟨ht'_S, hF_card.trans (Finset.card_le_card hF_sub)⟩
  have hmin_le : t₀ ≤ t' := Finset.min'_le cand t' ht'_cand
  omega

private theorem greedyS1Head_mem_schreierOne (S : Finset ℕ) :
    (greedyS1Head S : Set ℕ) ∈ schreierOne := by
  rw [schreierOne_def]
  refine ⟨mem_finiteSubsets_iff.mpr (Finset.finite_toSet _), fun k hk ↦ ?_⟩
  rw [Set.ncard_coe_finset]
  have hne : S.Nonempty := ⟨k, greedyS1Head_subset S (Finset.mem_coe.mp hk)⟩
  have hak : S.min' hne ≤ k := Finset.min'_le S k (greedyS1Head_subset S (Finset.mem_coe.mp hk))
  by_cases hle : S.card ≤ S.min' hne + 1
  · have hEq : greedyS1Head S = S := by simp [greedyS1Head, hne, hle]
    rw [hEq]; omega
  · rw [greedyS1Head_card_of_gt hne (not_le.mp hle)]; omega

private theorem greedyS1Head_lt_tail {S : Finset ℕ} {x y : ℕ}
    (hx : x ∈ greedyS1Head S) (hy : y ∈ greedyS1Tail S) : x < y := by
  have hyS : y ∈ S := (Finset.mem_sdiff.mp hy).1
  have hy_not : y ∉ greedyS1Head S := (Finset.mem_sdiff.mp hy).2
  have hne : S.Nonempty := ⟨y, hyS⟩
  by_cases hle : S.card ≤ S.min' hne + 1
  · have hEq : greedyS1Head S = S := by simp [greedyS1Head, hne, hle]
    rw [hEq] at hy_not
    exact absurd hyS hy_not
  · have hgt := not_le.mp hle
    let cand := S.filter fun t ↦ S.min' hne + 1 ≤ (S.filter (· ≤ t)).card
    have hcand : cand.Nonempty := ⟨S.max' hne, Finset.mem_filter.mpr
      ⟨Finset.max'_mem S hne, by
        have heq : S.filter (· ≤ S.max' hne) = S :=
          Finset.filter_eq_self.mpr fun z hz ↦ Finset.le_max' S z hz
        rw [heq]; exact hgt.le⟩⟩
    have hEq : greedyS1Head S = S.filter (· ≤ cand.min' hcand) := by
      simp [greedyS1Head, hne, hle, cand]
    rw [hEq] at hx hy_not
    have hxt : x ≤ cand.min' hcand := (Finset.mem_filter.mp hx).2
    have hyt : ¬ y ≤ cand.min' hcand := fun h ↦ hy_not (Finset.mem_filter.mpr ⟨hyS, h⟩)
    omega

private theorem greedyS1Tail_eq_empty_of_le {S : Finset ℕ} (h : S.Nonempty)
    (hle : S.card ≤ S.min' h + 1) : greedyS1Tail S = ∅ := by
  have hEq : greedyS1Head S = S := by simp [greedyS1Head, h, hle]
  simp [greedyS1Tail, hEq]

private theorem greedyS1Tail_subset (S : Finset ℕ) : greedyS1Tail S ⊆ S :=
  Finset.sdiff_subset

private theorem greedyS1Tail_iterate_subset (E : Finset ℕ) :
    ∀ k : ℕ, (greedyS1Tail^[k] E) ⊆ E
  | 0 => Subset.rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (greedyS1Tail_subset _).trans (greedyS1Tail_iterate_subset E k)

private theorem greedyS1Tail_iterate_antitone (E : Finset ℕ) :
    Antitone (fun k : ℕ ↦ greedyS1Tail^[k] E) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact greedyS1Tail_subset _

private theorem greedyS1_sdiff_lt_rem {E : Finset ℕ} :
    ∀ k : ℕ, ∀ x ∈ E \ (greedyS1Tail^[k] E), ∀ y ∈ greedyS1Tail^[k] E, x < y
  | 0, _, hx, _, _ => absurd hx (by simp)
  | k + 1, x, hx, y, hy => by
    rw [Function.iterate_succ_apply'] at hx hy
    let R := greedyS1Tail^[k] E
    have hyR : y ∈ R := greedyS1Tail_subset R hy
    by_cases hxR : x ∈ R
    · have hxH : x ∈ greedyS1Head R := by
        by_contra hnot
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mpr ⟨hxR, hnot⟩)
      exact greedyS1Head_lt_tail hxH hy
    · exact greedyS1_sdiff_lt_rem k x
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hxR⟩) y hyR

private theorem isCoveredByS1_iterate_diff (E : Finset ℕ) :
    ∀ {a b : ℕ} (_ : a ≤ b),
      IsCoveredByS1 (((greedyS1Tail^[a] E) \ (greedyS1Tail^[b] E) : Finset ℕ) : Set ℕ) (b - a)
  | a, b, hab => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero =>
      simpa using isCoveredByS1_empty 0
    | succ d ih =>
      let R := greedyS1Tail^[a + d] E
      obtain ⟨G, hG, hsub⟩ := ih (Nat.le_add_right a d)
      refine ⟨Fin.snoc G (greedyS1Head R : Set ℕ), fun i ↦ ?_, fun x hx ↦ ?_⟩
      · refine Fin.lastCases (by simpa using greedyS1Head_mem_schreierOne R) (fun r ↦ ?_) i
        simpa using hG r
      · have hx_fs := Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)
        by_cases hxR : x ∈ R
        · have hxH : x ∈ greedyS1Head R := by
            by_contra hnot
            apply hx_fs.2
            rw [← Nat.add_assoc, Function.iterate_succ_apply']
            exact Finset.mem_sdiff.mpr ⟨hxR, hnot⟩
          exact mem_iUnion.mpr ⟨Fin.last d, by simpa using hxH⟩
        · have hx_prev : x ∈ (((greedyS1Tail^[a] E) \ R : Finset ℕ) : Set ℕ) :=
            Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hx_fs.1, hxR⟩)
          rcases mem_iUnion.mp (hsub hx_prev) with ⟨j, hj⟩
          exact mem_iUnion.mpr ⟨j.castSucc, by simpa using hj⟩

/-- **Greedy $\mathcal{S}_1$-decomposition tail bound (`ZOO-fin.tex:559–566`)**: if a finite set
$E \subseteq \mathbb{N}$ cannot be covered by $\le s$ sets from $\mathcal{S}_1$ ($s \ge 1$), then
there is a subset $A' \subseteq E$ covered by $\le s$ sets from $\mathcal{S}_1$ with
$2^{s - 1} |E \setminus A'| < |E|$. -/
theorem exists_s1Cover_subset_compl_card_lt {E : Finset ℕ} {s : ℕ} (hs : 1 ≤ s)
    (hnot : ¬ IsCoveredByS1 (E : Set ℕ) s) :
    ∃ A' ⊆ E, IsCoveredByS1 (A' : Set ℕ) s ∧ 2 ^ (s - 1) * (E \ A').card < E.card := by
  let rem (k : ℕ) : Finset ℕ := greedyS1Tail^[k] E
  have hrem_succ (k : ℕ) : rem (k + 1) = greedyS1Tail (rem k) :=
    Function.iterate_succ_apply' greedyS1Tail k E
  have hcard_le (k : ℕ) : (rem k).card ≤ E.card - k := by
    induction k with
    | zero => simp [rem]
    | succ k ih =>
      rw [hrem_succ k]
      rcases (rem k).eq_empty_or_nonempty with hemp | hne
      · simp [hemp, greedyS1Tail]
      · have hpos : 0 < (greedyS1Head (rem k)).card :=
          Finset.card_pos.mpr (greedyS1Head_nonempty_of_nonempty hne)
        have hsdiff := Finset.card_sdiff_of_subset (greedyS1Head_subset (rem k))
        change ((rem k) \ greedyS1Head (rem k)).card ≤ E.card - (k + 1)
        omega
  have hex_emp : ∃ m : ℕ, rem m = ∅ :=
    ⟨E.card, Finset.card_eq_zero.mp (by have := hcard_le E.card; omega)⟩
  let m := Nat.find hex_emp
  have hm_emp : rem m = ∅ := Nat.find_spec hex_emp
  have hcov_m : IsCoveredByS1 (E : Set ℕ) m := by
    have h := isCoveredByS1_iterate_diff E (Nat.zero_le m)
    simpa [rem, hm_emp] using h
  have hsm : s < m := lt_of_not_ge fun hle ↦ hnot <| by
    rcases hcov_m with ⟨G, hG, hsub⟩
    refine ⟨fun i ↦ if h : (i : ℕ) < m then G ⟨i, h⟩ else ∅, fun i ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp only
      split_ifs with h
      · exact hG ⟨i, h⟩
      · exact IsFHC.empty_mem
    · rcases mem_iUnion.mp (hsub hx) with ⟨j, hj⟩
      exact mem_iUnion.mpr ⟨⟨j.1, lt_of_lt_of_le j.2 hle⟩, by simp [j.2, hj]⟩
  let A' : Finset ℕ := rem (m - s)
  have hA'_sub : A' ⊆ E := greedyS1Tail_iterate_subset E (m - s)
  have hA'_cov : IsCoveredByS1 (A' : Set ℕ) s := by
    have h := isCoveredByS1_iterate_diff E (Nat.sub_le m s)
    have hsub_eq : m - (m - s) = s := by omega
    simpa [A', rem, hm_emp, hsub_eq] using h
  have hpref_double {j : ℕ} (hj : j + 1 < m) :
      2 * (E \ rem j).card < (E \ rem (j + 1)).card := by
    have hne_j1 : (rem (j + 1)).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (Nat.find_min hex_emp hj)
    have hne_j : (rem j).Nonempty := hne_j1.mono (greedyS1Tail_iterate_antitone E (Nat.le_succ j))
    have hgt_j : (rem j).min' hne_j + 1 < (rem j).card := by
      by_contra hle
      have hemp1 : rem (j + 1) = ∅ := by
        rw [hrem_succ j]
        exact greedyS1Tail_eq_empty_of_le hne_j (not_lt.mp hle)
      exact Finset.nonempty_iff_ne_empty.mp hne_j1 hemp1
    have hhead_card : (greedyS1Head (rem j)).card = (rem j).min' hne_j + 1 :=
      greedyS1Head_card_of_gt hne_j hgt_j
    have hpref_sub_range : E \ rem j ⊆ Finset.range ((rem j).min' hne_j) := fun x hx ↦
      Finset.mem_range.mpr (greedyS1_sdiff_lt_rem j x hx _ (Finset.min'_mem (rem j) hne_j))
    have hpref_le : (E \ rem j).card ≤ (rem j).min' hne_j :=
      (Finset.card_le_card hpref_sub_range).trans_eq (Finset.card_range _)
    have hrem_j : (E \ rem j).card + (rem j).card = E.card :=
      Finset.card_sdiff_add_card_eq_card (greedyS1Tail_iterate_subset E j)
    have hrem_j1 : (E \ rem (j + 1)).card + (rem (j + 1)).card = E.card :=
      Finset.card_sdiff_add_card_eq_card (greedyS1Tail_iterate_subset E (j + 1))
    have hstep_card : (rem (j + 1)).card + (greedyS1Head (rem j)).card = (rem j).card := by
      rw [hrem_succ j]
      exact Finset.card_sdiff_add_card_eq_card (greedyS1Head_subset _)
    omega
  have hiter : ∀ d : ℕ, d ≤ s - 1 →
      2 ^ d * (E \ rem (m - 1 - d)).card ≤ (E \ rem (m - 1)).card := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have hd_lt : d < s - 1 := Nat.lt_of_succ_le hd
      have hj_lt : (m - 1 - (d + 1)) + 1 < m := by omega
      have hidx : (m - 1 - (d + 1)) + 1 = m - 1 - d := by omega
      have hstep := hpref_double hj_lt
      rw [hidx] at hstep
      calc 2 ^ (d + 1) * (E \ rem (m - 1 - (d + 1))).card
          = 2 ^ d * (2 * (E \ rem (m - 1 - (d + 1))).card) := by ring
        _ ≤ 2 ^ d * (E \ rem (m - 1 - d)).card :=
            Nat.mul_le_mul_left _ hstep.le
        _ ≤ (E \ rem (m - 1)).card := ih hd_lt.le
  have hne_last : (rem (m - 1)).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (Nat.find_min hex_emp (by omega))
  have hlast_pos : 0 < (rem (m - 1)).card := Finset.card_pos.mpr hne_last
  have hlast_sum : (E \ rem (m - 1)).card + (rem (m - 1)).card = E.card :=
    Finset.card_sdiff_add_card_eq_card (greedyS1Tail_iterate_subset E (m - 1))
  have hidx_eq : m - 1 - (s - 1) = m - s := by omega
  have hle_final := hiter (s - 1) le_rfl
  rw [hidx_eq] at hle_final
  refine ⟨A', hA'_sub, hA'_cov, ?_⟩
  change 2 ^ (s - 1) * (E \ rem (m - s)).card < E.card
  omega

/-- **Example 4.10 (`\label{exa-S1S2}`, `ZOO-fin.tex:559–568`)**: `s1InS2IntervalFarah` satisfies
the uniform Schur property $(U_S)$. -/
theorem hasUniformSchur_s1InS2IntervalFarah :
    HasUniformSchur s1InS2IntervalFarah := by
  classical
  rw [hasUniformSchur_iff_frequently]
  intro F hFdisj hFmem
  let hfin (n : ℕ) : (s2MaxInterval n).Finite :=
    coe_s2MaxIntervalFinset n ▸ (s2MaxIntervalFinset n).finite_toSet
  have hex_blk (x : ℕ) : ∃ n : ℕ, x ∈ s2MaxInterval n :=
    mem_iUnion.mp (iUnion_s2MaxInterval.symm ▸ mem_univ x)
  choose blkOf hblkOf using hex_blk
  let suppBlk (k : ℕ) : Finset ℕ :=
    ((mem_intervalFarahFamilyGen_iff.mp (s1InS2IntervalFarah_def ▸ (hFmem k).1)).1).toFinset.image
      blkOf
  have hstep (K N : ℕ) :
      ∃ k ≥ K, ∀ n ∈ suppBlk k, N ≤ n := by
    let U : Finset ℕ := (Finset.range N).biUnion s2MaxIntervalFinset
    by_contra hnone
    push Not at hnone
    have hex_hit (r : Fin (U.card + 1)) : ∃ x ∈ U, x ∈ F (K + r.1) := by
      obtain ⟨_, hn_supp, hn_lt⟩ := hnone (K + r.1) (by omega)
      obtain ⟨x, hxF, hxb⟩ := Finset.mem_image.mp hn_supp
      refine ⟨x, Finset.mem_biUnion.mpr ⟨blkOf x, Finset.mem_range.mpr (hxb ▸ hn_lt), ?_⟩,
        (Finite.mem_toFinset _).mp hxF⟩
      rw [← Finset.mem_coe, coe_s2MaxIntervalFinset]
      exact hblkOf x
    choose xOf hxOfU hxOfF using hex_hit
    let hitPt : Fin (U.card + 1) → U := fun r ↦ ⟨xOf r, hxOfU r⟩
    have hinj : Injective hitPt := by
      intro r₁ r₂ hEq
      have hval : xOf r₁ = xOf r₂ := congrArg Subtype.val hEq
      ext
      by_contra hne
      exact disjoint_left.mp (hFdisj (by omega : K + r₁.1 ≠ K + r₂.1))
        (hval ▸ hxOfF r₁) (hxOfF r₂)
    have hcard := Fintype.card_le_of_injective hitPt hinj
    simp at hcard
  let state : ℕ → ℕ × ℕ := fun j ↦
    Nat.rec (0, 3)
      (fun _ prev ↦
        let k := (hstep (prev.1 + 1) (prev.2 + 1)).choose
        (k, max (prev.2 + 1) ((suppBlk k).sup id + 1)))
      j
  let seq (j : ℕ) : ℕ := (state (j + 1)).1
  have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun j ↦
    Nat.lt_of_succ_le (hstep ((state (j + 1)).1 + 1) ((state (j + 1)).2 + 1)).choose_spec.1
  have hstate2_mono : StrictMono (fun j ↦ (state j).2) := strictMono_nat_of_lt_succ fun j ↦ by
    dsimp [state]
    exact Nat.lt_of_succ_le (le_max_left _ _)
  have hblk_lower (j : ℕ) {n : ℕ} (hn : n ∈ suppBlk (seq j)) :
      (state j).2 + 1 ≤ n :=
    (hstep ((state j).1 + 1) ((state j).2 + 1)).choose_spec.2 n hn
  have hblk_upper (j : ℕ) {n : ℕ} (hn : n ∈ suppBlk (seq j)) :
      n < (state (j + 1)).2 := by
    have hle : n ≤ (suppBlk (seq j)).sup id := Finset.le_sup (f := id) hn
    have hmax : (suppBlk (seq j)).sup id + 1 ≤ (state (j + 1)).2 := le_max_right _ _
    omega
  have hsupp_disj : Pairwise (fun a b : ℕ ↦ Disjoint (suppBlk (seq a)) (suppBlk (seq b))) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro n hna hnb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have h1 := hblk_upper a hna
      have h2 := hblk_lower b hnb
      have h3 := hstate2_mono.monotone (by omega : a + 1 ≤ b)
      omega
    · have h1 := hblk_upper b hnb
      have h2 := hblk_lower a hna
      have h3 := hstate2_mono.monotone (by omega : b + 1 ≤ a)
      omega
  have hstate2_ge3 (j : ℕ) : 3 ≤ (state j).2 := by
    have h0 : (state 0).2 = 3 := rfl
    exact h0 ▸ hstate2_mono.monotone (Nat.zero_le j)
  have hquota_ge2 {n : ℕ} (hn : 4 ≤ n) : 2 ≤ s1InS2Quota n := by
    dsimp [s1InS2Quota]
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    have h4n : 2 * (n + 1) ^ 2 ≤ 4 ^ n := by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        calc 2 * (k + 2) ^ 2 ≤ 4 * (2 * (k + 1) ^ 2) := by nlinarith
          _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_left 4 ih
          _ = 4 ^ (k + 1) := by ring
    have hexp : 2 * n ≤ s2Tower n + 1 := two_mul_le_s2Tower_add_one n
    calc 2 * (n + 1) ^ 2 ≤ 4 ^ n := h4n
      _ = 2 ^ (2 * n) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ 2 ^ (s2Tower n + 1) := Nat.pow_le_pow_right (by omega) hexp
      _ = 2 * 2 ^ s2Tower n := by ring
  have hex_Aj (j : ℕ) :
      ∃ Aj : Set ℕ, Aj ⊆ F (seq j) ∧ Aj ∈ genFarahFamily s2MaxInterval s1CoverBlockFamily ∧
        (1 / 2 : ℝ) ≤ ((Aj.ncard : ℝ) / ((F (seq j)).ncard : ℝ)) := by
    have hFj_mem : F (seq j) ∈ intervalFarahFamilyGen s2MaxInterval s1CoverBlockFamily := by
      rw [← s1InS2IntervalFarah_def]; exact (hFmem (seq j)).1
    rcases mem_intervalFarahFamilyGen_iff.mp hFj_mem with ⟨hFj_fin, n₀, hn₀⟩
    have hFj_pos : 0 < (F (seq j)).ncard :=
      (ncard_pos hFj_fin).mpr (nonempty_iff_ne_empty.mpr (hFmem (seq j)).2)
    by_cases hgood : (Subtype.val ⁻¹' F (seq j) : Set (s2MaxInterval n₀)) ∈ s1CoverBlockFamily n₀
    · refine ⟨F (seq j), Subset.rfl, mem_genFarahFamily_iff.mpr ⟨hFj_fin, fun n ↦ ?_⟩, ?_⟩
      · by_cases hnn : n = n₀
        · exact hnn ▸ hgood
        · exact hn₀ n hnn
      · rw [div_self (Nat.cast_ne_zero.mpr hFj_pos.ne')]
        norm_num
    · have hne_inter : (F (seq j) ∩ s2MaxInterval n₀).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        have h0 : (Subtype.val ⁻¹' F (seq j) : Set (s2MaxInterval n₀)) = ∅ := by
          ext z; simp only [mem_preimage, mem_empty_iff_false, iff_false]
          exact fun hz ↦ (hemp ▸ mem_inter hz z.2 : z.1 ∈ (∅ : Set ℕ))
        rw [h0] at hgood
        exact hgood IsFHC.empty_mem
      obtain ⟨x₀, hx₀F, hx₀I⟩ := hne_inter
      have hn₀_supp : n₀ ∈ suppBlk (seq j) := by
        have hbn : blkOf x₀ = n₀ := by
          by_contra hne
          exact disjoint_left.mp (s2MaxInterval_pairwiseDisjoint hne) (hblkOf x₀) hx₀I
        exact hbn ▸ Finset.mem_image_of_mem blkOf (hFj_fin.mem_toFinset.mpr hx₀F)
      have hn₀_ge4 : 4 ≤ n₀ := by
        have h1 := hblk_lower j hn₀_supp
        have h2 := hstate2_ge3 j
        omega
      let E : Finset ℕ := (hFj_fin.subset inter_subset_left :
        (F (seq j) ∩ s2MaxInterval n₀).Finite).toFinset
      have hE_coe : (E : Set ℕ) = F (seq j) ∩ s2MaxInterval n₀ := by ext x; simp [E]
      have hE_not : ¬ IsCoveredByS1 (E : Set ℕ) (s1InS2Quota n₀) := by
        intro hcovE
        apply hgood
        rw [s1CoverBlockFamily_def]
        have himg : Subtype.val '' (Subtype.val ⁻¹' F (seq j) : Set (s2MaxInterval n₀)) =
            (E : Set ℕ) := by
          rw [hE_coe]; ext x; simp [and_comm]
        change IsCoveredByS1 (Subtype.val '' _) _
        rwa [himg]
      obtain ⟨A', hA'E, hA'cov, hcompl_lt⟩ :=
        exists_s1Cover_subset_compl_card_lt (one_le_s1InS2Quota n₀) hE_not
      let Aj : Set ℕ := (A' : Set ℕ) ∪ (F (seq j) \ s2MaxInterval n₀)
      have hAj_sub : Aj ⊆ F (seq j) := union_subset
        (fun x hx ↦ ((hE_coe ▸ Finset.mem_coe.mpr (hA'E hx)).1)) sdiff_subset
      have hAj_gen : Aj ∈ genFarahFamily s2MaxInterval s1CoverBlockFamily := by
        refine mem_genFarahFamily_iff.mpr ⟨hFj_fin.subset hAj_sub, fun n ↦ ?_⟩
        by_cases hnn : n = n₀
        · subst hnn
          rw [s1CoverBlockFamily_def]
          change IsCoveredByS1 (Subtype.val '' (Subtype.val ⁻¹' Aj : Set (s2MaxInterval n))) _
          refine isCoveredByS1_mono_set ?_ hA'cov
          intro x ⟨z, hzAj, hzx⟩
          subst hzx
          rcases hzAj with hzA' | hzDiff
          · exact hzA'
          · exact (hzDiff.2 z.2).elim
        · have heq : (Subtype.val ⁻¹' Aj : Set (s2MaxInterval n)) =
              Subtype.val ⁻¹' F (seq j) := by
            ext z
            simp only [Aj, mem_preimage, mem_union, Set.mem_sdiff]
            refine ⟨fun h ↦ hAj_sub (h.elim (fun h1 ↦ Or.inl h1) (fun h2 ↦ Or.inr h2)),
              fun hF ↦ Or.inr ⟨hF, fun hI0 ↦ disjoint_left.mp
                (s2MaxInterval_pairwiseDisjoint hnn) z.2 hI0⟩⟩
          rw [heq]
          exact hn₀ n hnn
      refine ⟨Aj, hAj_sub, hAj_gen, ?_⟩
      have hdiff_eq : F (seq j) \ Aj = ((E \ A' : Finset ℕ) : Set ℕ) := by
        ext x
        rw [Finset.coe_sdiff, hE_coe]
        simp only [Aj, Set.mem_sdiff, mem_union, mem_inter_iff, not_or, not_and]
        exact ⟨fun ⟨hxF, hxnotA', hxnotD⟩ ↦ ⟨⟨hxF, not_not.mp (hxnotD hxF)⟩, hxnotA'⟩,
          fun ⟨⟨hxF, hxI⟩, hxnotA'⟩ ↦ ⟨hxF, hxnotA', fun _ hnotI ↦ hnotI hxI⟩⟩
      have hAj_card : (E \ A').card + Aj.ncard = (F (seq j)).ncard := by
        have hunion : F (seq j) = (F (seq j) \ Aj) ∪ Aj := (sdiff_union_of_subset hAj_sub).symm
        conv_rhs => rw [hunion]
        rw [ncard_union_eq disjoint_sdiff_left hFj_fin.sdiff (hFj_fin.subset hAj_sub),
          hdiff_eq, Set.ncard_coe_finset]
      have hE_le_F : E.card ≤ (F (seq j)).ncard := by
        rw [← Set.ncard_coe_finset, hE_coe]
        exact ncard_le_ncard inter_subset_left hFj_fin
      have hq2 : 2 ≤ 2 ^ (s1InS2Quota n₀ - 1) := by
        have h2 := hquota_ge2 hn₀_ge4
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (s1InS2Quota n₀ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2compl : 2 * (E \ A').card < (F (seq j)).ncard := by
        have h1 : 2 * (E \ A').card ≤ 2 ^ (s1InS2Quota n₀ - 1) * (E \ A').card :=
          Nat.mul_le_mul_right _ hq2
        omega
      have h2Aj : (F (seq j)).ncard ≤ 2 * Aj.ncard := by omega
      have hF_pos_real : (0 : ℝ) < ((F (seq j)).ncard : ℝ) := Nat.cast_pos.mpr hFj_pos
      rw [div_le_div_iff₀ (by norm_num) hF_pos_real]
      have hcast : ((F (seq j)).ncard : ℝ) ≤ 2 * (Aj.ncard : ℝ) := by exact_mod_cast h2Aj
      linarith
  choose Aj hAj_sub hAj_gen hAj_ratio using hex_Aj
  let A : Set ℕ := ⋃ j : ℕ, Aj j
  have hA_cl : A ∈ cantorClosure s1InS2IntervalFarah := by
    have hsub_cl : cantorClosure (genFarahFamily s2MaxInterval s1CoverBlockFamily) ⊆
        cantorClosure s1InS2IntervalFarah := by
      rw [s1InS2IntervalFarah_def]
      exact cantorClosure_mono
        (genFarahFamily_subset_intervalFarahFamilyGen s2MaxInterval s1CoverBlockFamily)
    refine hsub_cl ?_
    rw [cantorClosure_genFarahFamily s2MaxInterval_pairwiseDisjoint iUnion_s2MaxInterval hfin]
    intro n
    by_cases hex : ∃ j : ℕ, n ∈ suppBlk (seq j)
    · obtain ⟨j₀, hj₀⟩ := hex
      have heq : (Subtype.val ⁻¹' A : Set (s2MaxInterval n)) = Subtype.val ⁻¹' Aj j₀ := by
        ext z
        simp only [A, mem_preimage, mem_iUnion]
        refine ⟨fun ⟨j, hzj⟩ ↦ ?_, fun h ↦ ⟨j₀, h⟩⟩
        have hnj : n ∈ suppBlk (seq j) := by
          have hbn : blkOf z.1 = n := by
            by_contra hne
            exact disjoint_left.mp (s2MaxInterval_pairwiseDisjoint hne) (hblkOf z.1) z.2
          have hfF := (mem_intervalFarahFamilyGen_iff.mp
            (s1InS2IntervalFarah_def ▸ (hFmem (seq j)).1)).1
          exact hbn ▸ Finset.mem_image_of_mem blkOf (hfF.mem_toFinset.mpr (hAj_sub j hzj))
        have hjj₀ : j = j₀ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hsupp_disj hne) hnj hj₀
        exact hjj₀ ▸ hzj
      rw [heq]
      exact (mem_genFarahFamily_iff.mp (hAj_gen j₀)).2 n
    · push Not at hex
      have h0 : (Subtype.val ⁻¹' A : Set (s2MaxInterval n)) = ∅ := by
        ext z
        simp only [A, mem_preimage, mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
        intro j hzj
        have hbn : blkOf z.1 = n := by
          by_contra hne
          exact disjoint_left.mp (s2MaxInterval_pairwiseDisjoint hne) (hblkOf z.1) z.2
        have hfF := (mem_intervalFarahFamilyGen_iff.mp
          (s1InS2IntervalFarah_def ▸ (hFmem (seq j)).1)).1
        exact hex j (hbn ▸ Finset.mem_image_of_mem blkOf (hfF.mem_toFinset.mpr (hAj_sub j hzj)))
      rw [h0]
      exact IsFHC.empty_mem
  refine ⟨A, hA_cl, 1 / 2, by positivity, Filter.frequently_atTop.mpr fun N ↦ ?_⟩
  refine ⟨seq N, hseq_mono.id_le N, (hAj_ratio N).trans ?_⟩
  have hfF := (mem_intervalFarahFamilyGen_iff.mp (s1InS2IntervalFarah_def ▸ (hFmem (seq N)).1)).1
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast ncard_le_ncard (subset_inter (subset_iUnion Aj N) (hAj_sub N))
    (hfF.subset inter_subset_right)

end S1GreedyAndUniformSchur

/-! ### 3. Copy of $c_0$ in $X_{\mathrm{iFh}(\mathcal{Q})}$ (`ZOO-fin.tex:570–574`) -/

section S1InS2CopyOfC0

/-- Closed-form normalized block vector $\lambda^2_n$ supported on $I_n$: on each sub-interval
$J_r \subseteq I_n$ ($R_n \le r < R_{n+1}$), $\lambda^2_n(k) = 2^{-R_n} \cdot 2^{-r}$
(`ZOO-fin.tex:570–571`). -/
private def s1InS2BlockRaw (n : ℕ) (k : ℕ) : ℝ :=
  if k ∈ s2MaxIntervalFinset n then
    ((2 : ℝ) ^ s2Tower n)⁻¹ * ((2 : ℝ) ^ Nat.log 2 (k + 1))⁻¹
  else 0

private theorem sum_s1InS2BlockRaw_eq_one (n : ℕ) :
    ∑ k ∈ s2MaxIntervalFinset n, |s1InS2BlockRaw n k| = 1 := by
  have hnonneg (k : ℕ) : |s1InS2BlockRaw n k| = s1InS2BlockRaw n k :=
    abs_of_nonneg (by dsimp [s1InS2BlockRaw]; split_ifs <;> positivity)
  simp_rw [hnonneg]
  have hp_disj :
      (Finset.Ico (s2Tower n) (s2Tower (n + 1)) : Set ℕ).PairwiseDisjoint s1MaxIntervalFinset := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [← Finset.mem_coe, coe_s1MaxIntervalFinset, mem_s1MaxInterval_iff_log] at hk₁ hk₂
    exact hne (hk₁.symm.trans hk₂)
  conv_lhs => arg 1; rw [s2MaxIntervalFinset_eq_biUnion n]
  rw [Finset.sum_biUnion hp_disj]
  have hsub_sum (r : ℕ) (hr : r ∈ Finset.Ico (s2Tower n) (s2Tower (n + 1))) :
      ∑ k ∈ s1MaxIntervalFinset r, s1InS2BlockRaw n k = ((2 : ℝ) ^ s2Tower n)⁻¹ := by
    have hconst (k : ℕ) (hk : k ∈ s1MaxIntervalFinset r) :
        s1InS2BlockRaw n k = ((2 : ℝ) ^ s2Tower n)⁻¹ * ((2 : ℝ) ^ r)⁻¹ := by
      have hk_in : k ∈ s2MaxIntervalFinset n := by
        rw [s2MaxIntervalFinset_eq_biUnion n]
        exact Finset.mem_biUnion.mpr ⟨r, hr, hk⟩
      have hlog : Nat.log 2 (k + 1) = r := by
        rwa [← Finset.mem_coe, coe_s1MaxIntervalFinset, mem_s1MaxInterval_iff_log] at hk
      simp [s1InS2BlockRaw, hk_in, hlog]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_s1MaxIntervalFinset, nsmul_eq_mul]
    have hp : (2 : ℝ) ^ r ≠ 0 := by positivity
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hsub_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hlen : s2Tower (n + 1) - s2Tower n = 2 ^ s2Tower n :=
    Nat.add_sub_cancel_left (s2Tower n) (2 ^ s2Tower n)
  rw [hlen, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ (by positivity)

private theorem sum_s1InS2BlockRaw_s1_le (n : ℕ) {G : Set ℕ} [DecidablePred (· ∈ G)]
    (hG : G ∈ schreierOne) :
    ∑ k ∈ (s2MaxIntervalFinset n).filter (· ∈ G), s1InS2BlockRaw n k ≤
      2 * ((2 : ℝ) ^ s2Tower n)⁻¹ := by
  let S := (s2MaxIntervalFinset n).filter (· ∈ G)
  rcases S.eq_empty_or_nonempty with hemp | hSne
  · simp [S, hemp]
  · let k₀ := S.min' hSne
    have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hSne
    have hk₀_G : k₀ ∈ G := (Finset.mem_filter.mp hk₀_mem).2
    let r₀ := Nat.log 2 (k₀ + 1)
    have hk₀_lt : k₀ + 1 < 2 ^ (r₀ + 1) := Nat.lt_pow_succ_log_self (by omega) (k₀ + 1)
    rw [schreierOne_def] at hG
    have hG_card : G.ncard ≤ 2 ^ (r₀ + 1) := (hG.2 k₀ hk₀_G).trans hk₀_lt.le
    have hS_card : S.card ≤ 2 ^ (r₀ + 1) := by
      rw [← Set.ncard_coe_finset]
      refine (ncard_le_ncard (fun x hx ↦ ?_) (mem_finiteSubsets_iff.mp hG.1)).trans hG_card
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hpt_le (k : ℕ) (hk : k ∈ S) :
        s1InS2BlockRaw n k ≤ ((2 : ℝ) ^ s2Tower n)⁻¹ * ((2 : ℝ) ^ r₀)⁻¹ := by
      have hk_in : k ∈ s2MaxIntervalFinset n := (Finset.mem_filter.mp hk).1
      have hk₀_le : k₀ ≤ k := Finset.min'_le S k hk
      have hr₀_le : r₀ ≤ Nat.log 2 (k + 1) := Nat.log_mono_right (by omega)
      have hpow_le : (2 : ℝ) ^ r₀ ≤ (2 : ℝ) ^ Nat.log 2 (k + 1) :=
        pow_le_pow_right₀ (by norm_num) hr₀_le
      have hinv_le : ((2 : ℝ) ^ Nat.log 2 (k + 1))⁻¹ ≤ ((2 : ℝ) ^ r₀)⁻¹ :=
        inv_anti₀ (by positivity) hpow_le
      simp only [s1InS2BlockRaw, hk_in, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
    calc ∑ k ∈ S, s1InS2BlockRaw n k
        ≤ ∑ _k ∈ S, ((2 : ℝ) ^ s2Tower n)⁻¹ * ((2 : ℝ) ^ r₀)⁻¹ := Finset.sum_le_sum hpt_le
      _ = (S.card : ℝ) * (((2 : ℝ) ^ s2Tower n)⁻¹ * ((2 : ℝ) ^ r₀)⁻¹) := by simp
      _ ≤ ((2 ^ (r₀ + 1) : ℕ) : ℝ) * (((2 : ℝ) ^ s2Tower n)⁻¹ * ((2 : ℝ) ^ r₀)⁻¹) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS_card) (by positivity)
      _ = 2 * ((2 : ℝ) ^ s2Tower n)⁻¹ := by
          have hp : (2 : ℝ) ^ r₀ ≠ 0 := by positivity
          push_cast [pow_succ]
          field_simp

/-- **Example 4.10 (`\label{exa-S1S2}`, `ZOO-fin.tex:570–574`)**: $X_{\mathrm{iFh}(\mathcal{Q})}$
contains an isomorphic copy of $c_0$. -/
theorem containsCopy_zeroAtInfty_s1InS2IntervalFarah :
    NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace s1InS2IntervalFarah) := by
  classical
  let m (n : ℕ) : ℕ := 2 ^ s2Tower n - 1
  have hm_lt (n : ℕ) : m n < m (n + 1) := by
    have hpow : 2 ^ s2Tower n < 2 ^ s2Tower (n + 1) :=
      Nat.pow_lt_pow_right (by omega) (s2Tower_strictMono (Nat.lt_succ_self n))
    have hp1 : 1 ≤ 2 ^ s2Tower n := Nat.one_le_pow _ _ (by omega)
    dsimp [m]
    omega
  have hexh (n : ℕ) : IsExhMem s1InS2IntervalFarah (s1InS2BlockRaw n) :=
    isExhMem_of_finSupp s1InS2IntervalFarah (s2MaxIntervalFinset n) (s1InS2BlockRaw n)
      fun k hk ↦ by simp [s1InS2BlockRaw, hk]
  let x (n : ℕ) : CombSpace s1InS2IntervalFarah := ⟨s1InS2BlockRaw n, hexh n⟩
  have hfin (n : ℕ) : (s2MaxInterval n).Finite :=
    coe_s2MaxIntervalFinset n ▸ (s2MaxIntervalFinset n).finite_toSet
  have hIn_mem (n : ℕ) : (s2MaxIntervalFinset n : Set ℕ) ∈ s1InS2IntervalFarah := by
    rw [coe_s2MaxIntervalFinset, s1InS2IntervalFarah_def]
    exact block_subset_mem_intervalFarahFamilyGen s2MaxInterval_pairwiseDisjoint hfin
      s1CoverBlockFamily n Subset.rfl
  have hx_norm (n : ℕ) : ‖x n‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [CombSpace.norm_le_iff zero_le_one,
        combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF)]
      refine iSup₂_le fun F _ ↦ ENNReal.ofReal_le_ofReal ?_
      have hFS : F = (F \ s2MaxIntervalFinset n) ∪ (F ∩ s2MaxIntervalFinset n) :=
        (Finset.sdiff_union_inter F _).symm
      have hle_sum : ∑ k ∈ F, |s1InS2BlockRaw n k| ≤
          ∑ k ∈ s2MaxIntervalFinset n, |s1InS2BlockRaw n k| := by
        conv_lhs => rw [hFS]
        rw [Finset.sum_union (Finset.disjoint_sdiff_inter _ _)]
        have h0 : ∑ k ∈ F \ s2MaxIntervalFinset n, |s1InS2BlockRaw n k| = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by simp [s1InS2BlockRaw, (Finset.mem_sdiff.mp hk).2]
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (s := F ∩ s2MaxIntervalFinset n)
          Finset.inter_subset_right fun k _ _ ↦ abs_nonneg (s1InS2BlockRaw n k)
        linarith
      linarith [sum_s1InS2BlockRaw_eq_one n]
    · simpa [x, sum_s1InS2BlockRaw_eq_one n] using
        CombSpace.sum_abs_le_norm s1InS2IntervalFarah (x n) (hIn_mem n)
  have hx_blk : IsNormBlockSeq s1InS2IntervalFarah x m := by
    rw [isNormBlockSeq_def]
    refine ⟨hm_lt, hx_norm, fun n ↦ ?_⟩
    ext k
    rw [CombSpace.coe_projCLM]
    by_cases hk : k ∈ (Finset.Ico (m n) (m (n + 1)) : Set ℕ)
    · exact coordProj_apply_of_mem hk
    · rw [coordProj_apply_of_notMem hk]
      have hk' : k ∉ s2MaxIntervalFinset n := by simpa [s2MaxIntervalFinset, m] using hk
      simp [x, s1InS2BlockRaw, hk']
  refine containsCopy_zeroAtInfty_of_isFinMem_formalBlockSum hx_blk ?_
  rw [isFinMem_iff]
  have hsum_inv_sq : Summable (fun n : ℕ ↦ 4 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have hs : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    simpa [div_eq_mul_inv] using ((summable_nat_add_iff 1).mpr hs).mul_left 4
  let B : ℝ := (∑' n : ℕ, 4 / ((n + 1 : ℕ) : ℝ) ^ 2) + 1
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := B))
  let fbs : ℕ → ℝ := formalBlockSum x
  change combENorm s1InS2IntervalFarah fbs ≤ ENNReal.ofReal B
  rw [s1InS2IntervalFarah_def]
  refine (combENorm_intervalFarahFamilyGen_le s2MaxInterval_pairwiseDisjoint
    iUnion_s2MaxInterval hfin s1CoverBlockFamily fbs).trans ?_
  have hfbs_on (n : ℕ) {k : ℕ} (hk : k ∈ s2MaxIntervalFinset n) :
      |fbs k| = s1InS2BlockRaw n k := by
    have hk' : k ∈ Finset.Ico (m n) (m (n + 1)) := hk
    dsimp [fbs]
    rw [hx_blk.formalBlockSum_apply_of_mem hk']
    exact abs_of_nonneg (by dsimp [x, s1InS2BlockRaw]; simp only [hk, ↓reduceIte]; positivity)
  have hiSup_le :
      (⨆ n : ℕ, ENNReal.ofReal (∑ k ∈ (hfin n).toFinset, |fbs k|)) ≤ ENNReal.ofReal 1 := by
    refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_
    have htf : (hfin n).toFinset = s2MaxIntervalFinset n := by
      ext k; rw [Finite.mem_toFinset, ← coe_s2MaxIntervalFinset, Finset.mem_coe]
    rw [htf]
    refine (?_ : ∑ k ∈ s2MaxIntervalFinset n, |fbs k| = 1).le
    calc ∑ k ∈ s2MaxIntervalFinset n, |fbs k|
        = ∑ k ∈ s2MaxIntervalFinset n, |s1InS2BlockRaw n k| :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [hfbs_on n hk,
              abs_of_nonneg (by dsimp [s1InS2BlockRaw]; simp only [hk, ↓reduceIte]; positivity)]
      _ = 1 := sum_s1InS2BlockRaw_eq_one n
  have hgen_le : combENorm (genFarahFamily s2MaxInterval s1CoverBlockFamily) fbs ≤
      ENNReal.ofReal (∑' n : ℕ, 4 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    rw [combENorm_genFarahFamily s2MaxInterval_pairwiseDisjoint iUnion_s2MaxInterval hfin
      s1CoverBlockFamily]
    have hslice_le (n : ℕ) :
        combENorm (s1CoverBlockFamily n) (fun z : s2MaxInterval n ↦ fbs z.1) ≤
          ENNReal.ofReal (4 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [combENorm_eq_iSup_of_forall_finite (fun _ hE ↦ IsFHC.finite hE)]
      refine iSup₂_le fun E hE ↦ ENNReal.ofReal_le_ofReal ?_
      rcases hE with ⟨G, hGS, hEsub⟩
      let imgE : Finset ℕ := E.map ⟨Subtype.val, Subtype.val_injective⟩
      have hz_in_fs (z : s2MaxInterval n) : z.1 ∈ s2MaxIntervalFinset n := by
        rw [← Finset.mem_coe, coe_s2MaxIntervalFinset]; exact z.2
      have hsum_img : ∑ z ∈ E, |fbs z.1| = ∑ k ∈ imgE, s1InS2BlockRaw n k := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun z _ ↦ hfbs_on n (hz_in_fs z)
      rw [hsum_img]
      have himg_sub : imgE ⊆ Finset.univ.biUnion
          (fun i : Fin (s1InS2Quota n) ↦ (s2MaxIntervalFinset n).filter (· ∈ G i)) := by
        intro k hk
        rcases Finset.mem_map.mp hk with ⟨z, hzE, rfl⟩
        have hz_cov : z.1 ∈ ⋃ i, G i := hEsub ⟨z, hzE, rfl⟩
        rcases mem_iUnion.mp hz_cov with ⟨i, hiG⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr
          ⟨hz_in_fs z, hiG⟩⟩
      have hnonneg_raw (k : ℕ) : 0 ≤ s1InS2BlockRaw n k := by
        dsimp [s1InS2BlockRaw]; split_ifs <;> positivity
      have hbiUnion_le : ∀ S : Finset (Fin (s1InS2Quota n)),
          ∑ k ∈ S.biUnion (fun i ↦ (s2MaxIntervalFinset n).filter (· ∈ G i)),
            s1InS2BlockRaw n k ≤
            ∑ i ∈ S, ∑ k ∈ (s2MaxIntervalFinset n).filter (· ∈ G i), s1InS2BlockRaw n k := by
        intro S
        induction S using Finset.induction with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have h1 := Finset.sum_union_inter
            (s₁ := (s2MaxIntervalFinset n).filter (· ∈ G a))
            (s₂ := S.biUnion (fun i ↦ (s2MaxIntervalFinset n).filter (· ∈ G i)))
            (f := s1InS2BlockRaw n)
          have h2 : 0 ≤ ∑ k ∈ ((s2MaxIntervalFinset n).filter (· ∈ G a)) ∩
              S.biUnion (fun i ↦ (s2MaxIntervalFinset n).filter (· ∈ G i)),
              s1InS2BlockRaw n k := Finset.sum_nonneg fun k _ ↦ hnonneg_raw k
          linarith
      calc ∑ k ∈ imgE, s1InS2BlockRaw n k
          ≤ ∑ k ∈ Finset.univ.biUnion
              (fun i : Fin (s1InS2Quota n) ↦ (s2MaxIntervalFinset n).filter (· ∈ G i)),
              s1InS2BlockRaw n k :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun k _ _ ↦ hnonneg_raw k
        _ ≤ ∑ i : Fin (s1InS2Quota n),
              ∑ k ∈ (s2MaxIntervalFinset n).filter (· ∈ G i), s1InS2BlockRaw n k :=
            hbiUnion_le Finset.univ
        _ ≤ ∑ _i : Fin (s1InS2Quota n), 2 * ((2 : ℝ) ^ s2Tower n)⁻¹ :=
            Finset.sum_le_sum fun i _ ↦ sum_s1InS2BlockRaw_s1_le n (hGS i)
        _ = (s1InS2Quota n : ℝ) * (2 * ((2 : ℝ) ^ s2Tower n)⁻¹) := by simp
        _ ≤ 4 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
            have hq_mul : s1InS2Quota n * (n + 1) ^ 2 ≤ 2 * 2 ^ s2Tower n :=
              Nat.div_mul_le_self _ _
            have hcast : (s1InS2Quota n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 ≤
                2 * (2 : ℝ) ^ s2Tower n := by exact_mod_cast hq_mul
            have hsq_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
            have hp_pos : (0 : ℝ) < (2 : ℝ) ^ s2Tower n := by positivity
            rw [le_div_iff₀ hsq_pos]
            calc (s1InS2Quota n : ℝ) * (2 * ((2 : ℝ) ^ s2Tower n)⁻¹) * ((n + 1 : ℕ) : ℝ) ^ 2
                = ((s1InS2Quota n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) *
                    (2 * ((2 : ℝ) ^ s2Tower n)⁻¹) := by ring
              _ ≤ (2 * (2 : ℝ) ^ s2Tower n) * (2 * ((2 : ℝ) ^ s2Tower n)⁻¹) :=
                  mul_le_mul_of_nonneg_right hcast (by positivity)
              _ = 4 := by field_simp; ring
    calc ∑' n : ℕ, combENorm (s1CoverBlockFamily n) (fun z : s2MaxInterval n ↦ fbs z.1)
        ≤ ∑' n : ℕ, ENNReal.ofReal (4 / ((n + 1 : ℕ) : ℝ) ^ 2) := tsum_le_tsum hslice_le
      _ = ENNReal.ofReal (∑' n : ℕ, 4 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_inv_sq).symm
  calc combENorm (genFarahFamily s2MaxInterval s1CoverBlockFamily) fbs +
        ⨆ n : ℕ, ENNReal.ofReal (∑ k ∈ (hfin n).toFinset, |fbs k|)
      ≤ ENNReal.ofReal (∑' n : ℕ, 4 / ((n + 1 : ℕ) : ℝ) ^ 2) + ENNReal.ofReal 1 :=
        add_le_add hgen_le hiSup_le
    _ = ENNReal.ofReal B :=
        (ENNReal.ofReal_add (tsum_nonneg fun _ ↦ by positivity) zero_le_one).symm

end S1InS2CopyOfC0

end Papers.arxiv_2404_01733
