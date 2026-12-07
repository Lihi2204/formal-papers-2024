module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Shin Huang, Peter Just, Hanyun Yin,
   Krishna Narayanan, Ruihong Huang, Chao Tian, "OD-Stega: LLM-Based Relatively Secure
   Steganography via Optimized Distributions", arXiv:2410.04328 (v2),
   https://arxiv.org/abs/2410.04328v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04328.TVOptimization

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Sorted-Index Closed Form and KKT Dual Certificate for TV-Constrained OD-Stega

Sorted-support closed-form water-filling thresholds, repaired Karush–Kuhn–Tucker dual certificates,
and explicit finite-vocabulary counterexamples for the Appendix E boundary overshoot and dual
multiplier mismatch in *OD-Stega: LLM-Based Relatively Secure Steganography via Optimized
Distributions* (`arXiv:2410.04328v2`).

## Main declarations

- **Sorted support and probability-level sets**: `IsSortedSupport`, `isSortedSupport_def`,
  `isSortedSupport_iff`, `highProbSet`, `highProbSet_def`, `lowProbSet`, `lowProbSet_def`,
  `supportCard_eq_of_isSortedSupport`.
- **Closed-form water-filling solution**: `tvOptimalDist_eq_sorted_closed_form`.
- **Repaired KKT dual certificate**: `tvOptimalDist_kkt_certificate`.
- **Appendix E errata counterexamples, TV vs. temperature-scaling strict gap, and witness**:
  `erratum_tv_boundary_branch_overshoot`, `erratum_tv_dual_multiplier_mismatch`,
  `exists_tvOptimalDist_fin_three_witness`, `exists_tempScale_suboptimal_for_tv`.

## Source correspondence

In `ARR2025May_July.tex` (`arXiv:2410.04328v2`): Appendix E (`\label{pf:TV_solution}`, lines
639–848),
establishing the sorted-index piecewise closed form and KKT dual optimality, and Appendix P
(`More Graphs`, line 1059), showing strict suboptimality of
temperature scaling under a fixed total-variation constraint.

## Formalization Notes

1. **Appendix E boundary branch overshoot** (`ARR2025May_July.tex`, `arXiv:2410.04328v2`,
   Appendix E `\label{pf:TV_solution}`, sorted case brackets at lines 669, 678, 749, and 800, and
   low-tail `Dual variables` display at lines 764–783): the piecewise interval for $K_L$ (and
   symmetrically $K_H$) omits the upper cap $\delta / 2 < \mathrm{halfTvMaxBudget}(P^i)$ at the
   uniform saturation boundary. On sorted $P = (7/10, 2/10, 1/10)$ with $\delta = 4/5$
   ($\delta / 2 = 2/5 > 11/30$), $K_L = 1$ satisfies the un-capped bracket and produces suboptimal
   $(3/10, 7/20, 7/20)$ with negative low-tail dual multiplier at lines 764–783
   (`erratum_tv_boundary_branch_overshoot`).
2. **Appendix E dual multiplier mismatch and slack formula** (`ARR2025May_July.tex`,
   `arXiv:2410.04328v2`, Appendix E `\label{eq:lagrangianTV}` at lines 692–697, $S_L$
   `Dual variables` at lines 764–783, $S_H$ `Primal Variables` at lines 806–811, and $S_H$
   `Dual Variables` at lines 815–834): the single global $\ell^1$ budget constraint
   $\sum_j b_j \le \delta$ requires a single shared multiplier
   $u = (\log h - \log \ell) / 2 \ge 0$ (`tvOptimalDist_kkt_certificate`), whereas lines 764–783
   and lines 815–834 assign incompatible expressions
   $u_L = -\log \bar{P}_{\mathrm{Low}}^i - \log N_i$ and
   $u_H = \log \bar{P}_{\mathrm{High}}^i + \log N_i$, and lines 806–811 write the low-end average
   in $b_j$ on $S_H$ (`erratum_tv_dual_multiplier_mismatch`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory Set

namespace Papers.arxiv_2410_04328

section SortedClosedFormAndKKT

/-- Predicate stating that `P : PMF (Fin N)` is supported on the initial index segment
`{j : Fin N | j.1 < N_i}` and has non-increasing probabilities on its support. -/
def IsSortedSupport {N : ℕ} (P : PMF (Fin N)) (N_i : ℕ) : Prop :=
  N_i ≤ N ∧ (∀ j : Fin N, j.1 < N_i ↔ P j ≠ 0) ∧
    (∀ j k : Fin N, j < k → k.1 < N_i → (P k).toReal ≤ (P j).toReal)

/-- Definitional unfolding of `IsSortedSupport`. -/
lemma isSortedSupport_def {N : ℕ} (P : PMF (Fin N)) (N_i : ℕ) :
    IsSortedSupport P N_i =
      (N_i ≤ N ∧ (∀ j : Fin N, j.1 < N_i ↔ P j ≠ 0) ∧
        (∀ j k : Fin N, j < k → k.1 < N_i → (P k).toReal ≤ (P j).toReal)) := by rfl

/-- Characterization of `IsSortedSupport`. -/
@[simp, grind =]
lemma isSortedSupport_iff {N : ℕ} (P : PMF (Fin N)) (N_i : ℕ) :
    IsSortedSupport P N_i ↔
      N_i ≤ N ∧ (∀ j : Fin N, j.1 < N_i ↔ P j ≠ 0) ∧
        (∀ j k : Fin N, j < k → k.1 < N_i → (P k).toReal ≤ (P j).toReal) := by exact Iff.rfl

/-- High-probability support indices `S_H = {j < N_i | P(j) ≥ 1 / N_i}`. -/
def highProbSet {N : ℕ} (P : PMF (Fin N)) (N_i : ℕ) : Set (Fin N) :=
  {j : Fin N | j.1 < N_i ∧ (N_i : ℝ)⁻¹ ≤ (P j).toReal}

/-- Definitional unfolding of `highProbSet`. -/
lemma highProbSet_def {N : ℕ} (P : PMF (Fin N)) (N_i : ℕ) :
    highProbSet P N_i = {j : Fin N | j.1 < N_i ∧ (N_i : ℝ)⁻¹ ≤ (P j).toReal} := by rfl

/-- Low-probability support indices `S_L = {j < N_i | P(j) < 1 / N_i}`. -/
def lowProbSet {N : ℕ} (P : PMF (Fin N)) (N_i : ℕ) : Set (Fin N) :=
  {j : Fin N | j.1 < N_i ∧ (P j).toReal < (N_i : ℝ)⁻¹}

/-- Definitional unfolding of `lowProbSet`. -/
lemma lowProbSet_def {N : ℕ} (P : PMF (Fin N)) (N_i : ℕ) :
    lowProbSet P N_i = {j : Fin N | j.1 < N_i ∧ (P j).toReal < (N_i : ℝ)⁻¹} := by rfl

private lemma filter_range_card {N a b : ℕ} (hab : a ≤ b) (hb : b ≤ N)
    [DecidablePred (fun k : Fin N ↦ a ≤ k.1 ∧ k.1 < b)] :
    (Finset.univ.filter (fun k : Fin N ↦ a ≤ k.1 ∧ k.1 < b)).card = b - a := by
  let f : Fin (b - a) ↪ Fin N :=
    ⟨fun i ↦ ⟨a + i.1, by omega⟩, fun _ _ hEq ↦ Fin.ext (by have := Fin.mk.inj hEq; omega)⟩
  have hmap : Finset.univ.map f = Finset.univ.filter (fun k : Fin N ↦ a ≤ k.1 ∧ k.1 < b) := by
    ext k; rw [Finset.mem_map, Finset.mem_filter]
    refine ⟨?_, fun ⟨_, h1, h2⟩ ↦
      ⟨⟨k.1 - a, by omega⟩, Finset.mem_univ _, Fin.ext (by change a + (k.1 - a) = k.1; omega)⟩⟩
    rintro ⟨⟨i, hi⟩, _, hEq⟩; have hval : a + i = k.1 := congrArg Fin.val hEq
    exact ⟨Finset.mem_univ _, by omega, by omega⟩
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Under `IsSortedSupport P N_i`, the support cardinality `supportCard P` equals `N_i`. -/
theorem supportCard_eq_of_isSortedSupport {N N_i : ℕ} {P : PMF (Fin N)}
    (hsort : IsSortedSupport P N_i) : supportCard P = N_i := by
  classical
  have hcoe : (↑(Finset.univ.filter (fun k : Fin N ↦ 0 ≤ k.1 ∧ k.1 < N_i)) : Set (Fin N)) =
      P.support := by ext j; simp [PMF.mem_support_iff, ← hsort.2.1 j]
  rw [supportCard_def, ← hcoe, Set.ncard_coe_finset,
    filter_range_card (Nat.zero_le N_i) hsort.1, Nat.sub_zero]

private lemma sorted_le_of_val_le {N N_i : ℕ} {P : PMF (Fin N)} (hsort : IsSortedSupport P N_i)
    {j k : Fin N} (hjk : j.1 ≤ k.1) (hk : k.1 < N_i) : (P k).toReal ≤ (P j).toReal := by
  rcases eq_or_lt_of_le hjk with heq | hlt
  · rw [Fin.ext heq]
  · exact hsort.2.2 j k hlt hk

private lemma minSupportProb_eq_last_of_sorted {N N_i : ℕ} {P : PMF (Fin N)}
    (hsort : IsSortedSupport P N_i) (hNi : 0 < N_i) :
    minSupportProb P = (P ⟨N_i - 1, by have := hsort.1; omega⟩).toReal :=
  le_antisymm (minSupportProb_le ((hsort.2.1 _).1 (by dsimp only; omega)))
    (le_minSupportProb_iff.mpr fun j hj ↦ sorted_le_of_val_le hsort
      (by have := (hsort.2.1 j).2 hj; dsimp only; omega) (by dsimp only; omega))

private lemma maxSupportProb_eq_zero_of_sorted {N N_i : ℕ} {P : PMF (Fin N)}
    (hsort : IsSortedSupport P N_i) (hNi : 0 < N_i) :
    maxSupportProb P = (P ⟨0, lt_of_lt_of_le hNi hsort.1⟩).toReal :=
  le_antisymm (maxSupportProb_le_iff.mpr fun j hj ↦
    sorted_le_of_val_le hsort (Nat.zero_le j.1) ((hsort.2.1 j).2 hj))
    (le_maxSupportProb ((hsort.2.1 _).1 hNi))

private lemma sum_ite_max_zero_eq {N : ℕ} (P : PMF (Fin N)) (S : Finset (Fin N)) (f : Fin N → ℝ)
    (hin : ∀ k ∈ S, P k ≠ 0 ∧ 0 ≤ f k) (hout : ∀ k ∉ S, P k ≠ 0 → f k ≤ 0) :
    (∑ k : Fin N, if P k = 0 then (0 : ℝ) else max 0 (f k)) = ∑ k ∈ S, f k := by
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · exact Finset.sum_congr rfl fun k hk ↦ by
      rw [ite_eq_right (hin k hk).1, max_eq_right (hin k hk).2]
  · intro k _ hk_not; by_cases hPk0 : P k = 0 <;> simp [hPk0, hout k hk_not]

private lemma filter_le_insert_lt {N K : ℕ} (hK : K < N)
    [DecidablePred (fun k : Fin N ↦ k.1 ≤ K)] [DecidablePred (fun k : Fin N ↦ k.1 < K)] :
    Finset.univ.filter (fun k : Fin N ↦ k.1 ≤ K) =
      insert ⟨K, hK⟩ (Finset.univ.filter (fun k : Fin N ↦ k.1 < K)) := by
  ext ⟨k, hk⟩
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.mk.injEq]; omega

private lemma exists_sorted_low_bracket {N N_i : ℕ} {P : PMF (Fin N)}
    (hsort : IsSortedSupport P N_i) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < tvMaxBudget P) :
    ∃ (K_L : ℕ) (hKL : N_i - 1 - K_L < N) (hKL_prev : N_i - 2 - K_L < N),
      K_L + 1 < N_i ∧ (⟨N_i - 1 - K_L, hKL⟩ : Fin N) ∈ lowProbSet P N_i ∧
      (let tailStrict := Finset.univ.filter (fun k : Fin N ↦ N_i - K_L ≤ k.1 ∧ k.1 < N_i)
       let tail := Finset.univ.filter (fun k : Fin N ↦ N_i - 1 - K_L ≤ k.1 ∧ k.1 < N_i)
       K_L * (P ⟨N_i - 1 - K_L, hKL⟩).toReal - ∑ k ∈ tailStrict, (P k).toReal ≤ δ / 2 ∧
       δ / 2 < min (halfTvMaxBudget P)
         ((K_L + 1) * (P ⟨N_i - 2 - K_L, hKL_prev⟩).toReal - ∑ k ∈ tail, (P k).toReal)) ∧
      (∀ j : Fin N, N_i - 1 - K_L ≤ j.1 → j.1 < N_i →
        lowWaterFillLevel P δ = (δ / 2 + ∑ k ∈ Finset.univ.filter
          (fun k : Fin N ↦ N_i - 1 - K_L ≤ k.1 ∧ k.1 < N_i), (P k).toReal) / (K_L + 1) ∧
        (P j).toReal ≤ lowWaterFillLevel P δ) ∧
      (∀ j : Fin N, j.1 < N_i - 1 - K_L → lowWaterFillLevel P δ ≤ (P j).toReal) := by
  classical
  have hNiN := hsort.1; have hsc := supportCard_eq_of_isSortedSupport hsort
  have hNi : 0 < N_i := hsc ▸ supportCard_pos P
  let ℓ := lowWaterFillLevel P δ; have hℓ_spec := lowWaterFillLevel_spec_of_lt P hδ0 hδ
  rw [hsc] at hℓ_spec
  have hex_L : ∃ r : ℕ, ∃ hr : r < N_i, (P ⟨r, lt_of_lt_of_le hr hNiN⟩).toReal ≤ ℓ :=
    ⟨N_i - 1, by omega, (minSupportProb_eq_last_of_sorted hsort hNi) ▸ hℓ_spec.1⟩
  let r_L := Nat.find hex_L; obtain ⟨hr_L, hPrL_le⟩ := Nat.find_spec hex_L
  have hr_L_pos : 0 < r_L := by
    by_contra h0; have hr0 : r_L = 0 := by omega
    rw [show (⟨Nat.find hex_L, lt_of_lt_of_le hr_L hNiN⟩ : Fin N) =
      ⟨0, lt_of_lt_of_le hNi hNiN⟩ from Fin.ext hr0] at hPrL_le
    have hP0 : (N_i : ℝ)⁻¹ ≤ (P ⟨0, lt_of_lt_of_le hNi hNiN⟩).toReal := by
      rw [← maxSupportProb_eq_zero_of_sorted hsort hNi, ← hsc]
      exact inv_supportCard_le_maxSupportProb P
    linarith [hP0, hPrL_le, hℓ_spec.2.1]
  have hPrL_prev : ℓ < (P ⟨r_L - 1, by omega⟩).toReal :=
    lt_of_not_ge fun hle ↦ Nat.find_min hex_L (by omega : r_L - 1 < r_L) ⟨by omega, hle⟩
  let K_L := N_i - 1 - r_L; have hKL : N_i - 1 - K_L < N := by omega
  have hKL_prev : N_i - 2 - K_L < N := by omega
  have hPrL_le' : (P ⟨N_i - 1 - K_L, hKL⟩).toReal ≤ ℓ := by
    rwa [show (⟨N_i - 1 - K_L, hKL⟩ : Fin N) = ⟨r_L, lt_of_lt_of_le hr_L hNiN⟩ from
      Fin.ext (by dsimp [K_L]; omega)]
  have hPrL_prev' : ℓ < (P ⟨N_i - 2 - K_L, hKL_prev⟩).toReal := by
    rwa [show (⟨N_i - 2 - K_L, hKL_prev⟩ : Fin N) = ⟨r_L - 1, by omega⟩ from
      Fin.ext (by dsimp [K_L]; omega)]
  let tail := Finset.univ.filter (fun k : Fin N ↦ N_i - 1 - K_L ≤ k.1 ∧ k.1 < N_i)
  let tailStrict := Finset.univ.filter (fun k : Fin N ↦ N_i - K_L ≤ k.1 ∧ k.1 < N_i)
  have htail_sum : ∑ k ∈ tail, (P k).toReal =
      (P ⟨N_i - 1 - K_L, hKL⟩).toReal + ∑ k ∈ tailStrict, (P k).toReal := by
    have hins : tail = insert ⟨N_i - 1 - K_L, hKL⟩ tailStrict := by
      ext ⟨k, hk⟩; simp only [tail, tailStrict, Finset.mem_insert, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.mk.injEq]; dsimp only [K_L]; omega
    rw [hins, Finset.sum_insert (by simp [tailStrict]; omega)]
  have hlow_eq : δ / 2 = ((K_L : ℝ) + 1) * ℓ - ∑ k ∈ tail, (P k).toReal := by
    rw [← hℓ_spec.2.2, lowWaterFillExcess_def, sum_ite_max_zero_eq P tail (fun k ↦ ℓ - (P k).toReal)
      (fun k hk ↦ let hk' := (Finset.mem_filter.mp hk).2
        ⟨(hsort.2.1 k).1 hk'.2, sub_nonneg.mpr ((sorted_le_of_val_le hsort
          (by dsimp only; omega) hk'.2).trans hPrL_le')⟩)
      (fun k hk_not hPk0 ↦ sub_nonpos.mpr <| by
        have hk_lt := (hsort.2.1 k).2 hPk0
        have : k.1 < N_i - 1 - K_L := by
          simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and] at hk_not; omega
        exact hPrL_prev'.le.trans
          (sorted_le_of_val_le hsort (by dsimp only; omega) (by dsimp only; omega))),
      Finset.sum_sub_distrib, Finset.sum_const,
      show tail.card = K_L + 1 by dsimp only [tail]; rw [filter_range_card (by omega) hNiN]; omega,
      nsmul_eq_mul]
    push_cast; ring
  have hpos : (0 : ℝ) < (K_L : ℝ) + 1 := by positivity
  exact ⟨K_L, hKL, hKL_prev, by omega, ⟨by dsimp only; omega, hPrL_le'.trans_lt hℓ_spec.2.1⟩,
    ⟨by rw [htail_sum] at hlow_eq; nlinarith,
     lt_min (by rw [halfTvMaxBudget_def]; linarith) (by nlinarith)⟩,
    fun j hj1 hj2 ↦ ⟨by have := hpos.ne'; field_simp; linarith,
      (sorted_le_of_val_le hsort (by dsimp only; exact hj1) hj2).trans hPrL_le'⟩,
    fun j hj1 ↦ hPrL_prev'.le.trans
      (sorted_le_of_val_le hsort (by dsimp only; omega) (by dsimp only; omega))⟩

private lemma exists_sorted_high_bracket {N N_i : ℕ} {P : PMF (Fin N)}
    (hsort : IsSortedSupport P N_i) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < tvMaxBudget P) :
    ∃ (K_H : ℕ) (hKH : K_H < N) (hKH_next : K_H + 1 < N),
      K_H + 1 < N_i ∧ (⟨K_H, hKH⟩ : Fin N) ∈ highProbSet P N_i ∧
      (let headStrict := Finset.univ.filter (fun k : Fin N ↦ k.1 < K_H)
       let head := Finset.univ.filter (fun k : Fin N ↦ k.1 ≤ K_H)
       (∑ k ∈ headStrict, (P k).toReal) - K_H * (P ⟨K_H, hKH⟩).toReal ≤ δ / 2 ∧
       δ / 2 < min (halfTvMaxBudget P)
         ((∑ k ∈ head, (P k).toReal) - (K_H + 1) * (P ⟨K_H + 1, hKH_next⟩).toReal)) ∧
      (∀ j : Fin N, j.1 ≤ K_H →
        highWaterFillLevel P δ = ((∑ k ∈ Finset.univ.filter
          (fun k : Fin N ↦ k.1 ≤ K_H), (P k).toReal) - δ / 2) / (K_H + 1) ∧
        highWaterFillLevel P δ ≤ (P j).toReal) ∧
      (∀ j : Fin N, K_H < j.1 → j.1 < N_i → (P j).toReal ≤ highWaterFillLevel P δ) := by
  classical
  have hNiN := hsort.1; have hsc := supportCard_eq_of_isSortedSupport hsort
  have hNi : 0 < N_i := hsc ▸ supportCard_pos P
  let h := highWaterFillLevel P δ; have hh_spec := highWaterFillLevel_spec_of_lt P hδ0 hδ
  rw [hsc] at hh_spec
  have hPlast_lt : (P ⟨N_i - 1, by omega⟩).toReal < (N_i : ℝ)⁻¹ := by
    rw [← minSupportProb_eq_last_of_sorted hsort hNi, ← hsc]
    exact minSupportProb_lt_inv_supportCard_of_ne
      (mt (tvMaxBudget_eq_zero_iff P).2 (lt_of_le_of_lt hδ0 hδ).ne')
  have hex_H : ∃ s : ℕ, ∃ hs : s < N_i, (P ⟨s, lt_of_lt_of_le hs hNiN⟩).toReal < h :=
    ⟨N_i - 1, by omega, hPlast_lt.trans hh_spec.1⟩
  let s_H := Nat.find hex_H; obtain ⟨hs_H, hPsH_lt⟩ := Nat.find_spec hex_H
  have hs_H_pos : 0 < s_H := by
    by_contra h0; have hs0 : s_H = 0 := by omega
    rw [show (⟨Nat.find hex_H, lt_of_lt_of_le hs_H hNiN⟩ : Fin N) =
      ⟨0, lt_of_lt_of_le hNi hNiN⟩ from Fin.ext hs0] at hPsH_lt
    linarith [hh_spec.2.1, maxSupportProb_eq_zero_of_sorted hsort hNi, hPsH_lt]
  let K_H := s_H - 1; have hKH : K_H < N := by omega
  have hKH_next : K_H + 1 < N := by omega
  have hPKH_ge : h ≤ (P ⟨K_H, hKH⟩).toReal :=
    le_of_not_gt fun hlt ↦ Nat.find_min hex_H (by omega : K_H < s_H) ⟨by omega, hlt⟩
  have hPKH_next_lt : (P ⟨K_H + 1, hKH_next⟩).toReal < h := by
    rwa [show (⟨K_H + 1, hKH_next⟩ : Fin N) = ⟨s_H, lt_of_lt_of_le hs_H hNiN⟩ from
      Fin.ext (by dsimp [K_H]; omega)]
  let head := Finset.univ.filter (fun k : Fin N ↦ k.1 ≤ K_H)
  let headStrict := Finset.univ.filter (fun k : Fin N ↦ k.1 < K_H)
  have hhead_card : head.card = K_H + 1 := by
    dsimp only [head]; rw [filter_le_insert_lt hKH, Finset.card_insert_of_notMem (by simp)]
    have heq : Finset.univ.filter (fun k : Fin N ↦ k.1 < K_H) =
        Finset.univ.filter (fun k : Fin N ↦ 0 ≤ k.1 ∧ k.1 < K_H) := by ext k; simp
    rw [heq, filter_range_card (Nat.zero_le _) hKH.le, Nat.sub_zero]
  have hhead_sum : ∑ k ∈ head, (P k).toReal =
      (P ⟨K_H, hKH⟩).toReal + ∑ k ∈ headStrict, (P k).toReal := by
    rw [show head = insert ⟨K_H, hKH⟩ headStrict from filter_le_insert_lt hKH,
      Finset.sum_insert (by simp [headStrict])]
  have hhigh_eq : δ / 2 = (∑ k ∈ head, (P k).toReal) - ((K_H : ℝ) + 1) * h := by
    rw [← hh_spec.2.2, highWaterFillDeficit_def,
      sum_ite_max_zero_eq P head (fun k ↦ (P k).toReal - h)
      (fun k hk ↦ let hk' := (Finset.mem_filter.mp hk).2
        ⟨(hsort.2.1 k).1 (by omega), sub_nonneg.mpr (hPKH_ge.trans (sorted_le_of_val_le hsort
          (by dsimp only; exact hk') (by dsimp only; omega)))⟩)
      (fun k hk_not hPk0 ↦ sub_nonpos.mpr <| by
        have hk_lt := (hsort.2.1 k).2 hPk0
        have : K_H < k.1 := by
          simp only [head, Finset.mem_filter, Finset.mem_univ, true_and] at hk_not; omega
        exact (sorted_le_of_val_le hsort (by dsimp only; omega) hk_lt).trans hPKH_next_lt.le),
      Finset.sum_sub_distrib, Finset.sum_const, hhead_card, nsmul_eq_mul]
    push_cast; ring
  have hpos : (0 : ℝ) < (K_H : ℝ) + 1 := by positivity
  exact ⟨K_H, hKH, hKH_next, by omega, ⟨by dsimp only; omega, hh_spec.1.le.trans hPKH_ge⟩,
    ⟨by rw [hhead_sum] at hhigh_eq; nlinarith,
     lt_min (by rw [halfTvMaxBudget_def]; linarith) (by nlinarith)⟩,
    fun j hj ↦ ⟨by have := hpos.ne'; field_simp; linarith,
      hPKH_ge.trans (sorted_le_of_val_le hsort (by dsimp only; exact hj) (by dsimp only; omega))⟩,
    fun j hj1 hj2 ↦ (sorted_le_of_val_le hsort (by dsimp only; omega) hj2).trans hPKH_next_lt.le⟩

/-- **Sorted-index closed-form water-filling solution**: under `IsSortedSupport P N_i` and
`0 ≤ δ < tvMaxBudget P`, there exist threshold indices `K_L` and `K_H` satisfying the repaired
bracket inequalities (with upper endpoints capped at `halfTvMaxBudget P`) such that
`tvOptimalDist P δ` equalizes the bottom `K_L + 1` masses, equalizes the top `K_H + 1` masses,
and leaves the middle support masses unchanged. -/
theorem tvOptimalDist_eq_sorted_closed_form {N N_i : ℕ} {P : PMF (Fin N)}
    (hsort : IsSortedSupport P N_i) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < tvMaxBudget P) :
    ∃ (K_L K_H : ℕ) (hKL : N_i - 1 - K_L < N) (hKL_prev : N_i - 2 - K_L < N)
      (hKH : K_H < N) (hKH_next : K_H + 1 < N),
      K_L + 1 < N_i ∧ (⟨N_i - 1 - K_L, hKL⟩ : Fin N) ∈ lowProbSet P N_i ∧
      K_H + 1 < N_i ∧ (⟨K_H, hKH⟩ : Fin N) ∈ highProbSet P N_i ∧
      (let tailStrict := Finset.univ.filter (fun k : Fin N ↦ N_i - K_L ≤ k.1 ∧ k.1 < N_i)
       let tail := Finset.univ.filter (fun k : Fin N ↦ N_i - 1 - K_L ≤ k.1 ∧ k.1 < N_i)
       K_L * (P ⟨N_i - 1 - K_L, hKL⟩).toReal - ∑ k ∈ tailStrict, (P k).toReal ≤ δ / 2 ∧
       δ / 2 < min (halfTvMaxBudget P)
         ((K_L + 1) * (P ⟨N_i - 2 - K_L, hKL_prev⟩).toReal - ∑ k ∈ tail, (P k).toReal)) ∧
      (let headStrict := Finset.univ.filter (fun k : Fin N ↦ k.1 < K_H)
       let head := Finset.univ.filter (fun k : Fin N ↦ k.1 ≤ K_H)
       (∑ k ∈ headStrict, (P k).toReal) - K_H * (P ⟨K_H, hKH⟩).toReal ≤ δ / 2 ∧
       δ / 2 < min (halfTvMaxBudget P)
         ((∑ k ∈ head, (P k).toReal) - (K_H + 1) * (P ⟨K_H + 1, hKH_next⟩).toReal)) ∧
      ∀ j : Fin N, j.1 < N_i →
        (tvOptimalDist P δ j).toReal =
          if j.1 ≤ K_H then
            ((∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 ≤ K_H), (P k).toReal) -
              δ / 2) / (K_H + 1)
          else if N_i - 1 - K_L ≤ j.1 then
            (δ / 2 + ∑ k ∈ Finset.univ.filter
              (fun k : Fin N ↦ N_i - 1 - K_L ≤ k.1 ∧ k.1 < N_i), (P k).toReal) / (K_L + 1)
          else (P j).toReal := by
  classical
  obtain ⟨K_L, hKL, hKL_prev, hKL1_lt, hKL_mem, hL_br, hL_in, hL_out⟩ :=
    exists_sorted_low_bracket hsort hδ0 hδ
  obtain ⟨K_H, hKH, hKH_next, hKH1_lt, hKH_mem, hH_br, hH_in, hH_out⟩ :=
    exists_sorted_high_bracket hsort hδ0 hδ
  refine ⟨K_L, K_H, hKL, hKL_prev, hKH, hKH_next, hKL1_lt, hKL_mem, hKH1_lt, hKH_mem,
    hL_br, hH_br, fun j hj ↦ ?_⟩
  rw [tvOptimalDist_apply_toReal, ite_eq_right ((hsort.2.1 j).1 hj)]
  have hℓh := lowWaterFillLevel_le_highWaterFillLevel P δ
  by_cases hjH : j.1 ≤ K_H
  · obtain ⟨hh_eq, hge⟩ := hH_in j hjH
    rw [ite_eq_left hjH, ← hh_eq, max_eq_right (hℓh.trans hge), min_eq_left hge]
  · rw [ite_eq_right hjH]; by_cases hjL : N_i - 1 - K_L ≤ j.1
    · obtain ⟨hℓ_eq, hle⟩ := hL_in j hjL hj
      rw [ite_eq_left hjL, ← hℓ_eq, max_eq_left hle, min_eq_right hℓh]
    · rw [ite_eq_right hjL, max_eq_right (hL_out j (not_le.mp hjL)),
        min_eq_right (hH_out j (not_le.mp hjH) hj)]

private lemma kkt_pointwise_slack {ℓ h p : ℝ} (hℓ0 : 0 < ℓ) (hℓh : ℓ ≤ h) :
    let q := min h (max ℓ p); let b := |q - p|
    let u := (Real.log h - Real.log ℓ) / 2; let ω := -1 - (Real.log h + Real.log ℓ) / 2
    let s := Real.log q + 1 + ω; let α := max 0 s; let β := max 0 (-s); let η := u - |s|
    Real.log q + 1 - α + β + ω = 0 ∧ u - α - β - η = 0 ∧
      0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ η ∧ α * (-b - q + p) = 0 ∧ β * (-b + q - p) = 0 ∧ η * b = 0 := by
  intro q b u ω s α β η
  have hq_pos : 0 < q := lt_min (hℓ0.trans_le hℓh) (lt_max_of_lt_left hℓ0)
  have hlog_h := Real.log_le_log hq_pos (min_le_left h (max ℓ p))
  have hlog_ℓ := Real.log_le_log hℓ0 (le_min hℓh (le_max_left ℓ p))
  have hs_le : |s| ≤ u := by rw [abs_le]; dsimp only [s, ω, u]; constructor <;> linarith
  have hle_of : 0 < s → q ≤ p := fun hs ↦ by
    have hgt : ℓ < q := (Real.log_lt_log_iff hℓ0 hq_pos).mp (by dsimp only [s, ω] at hs; linarith)
    have hp : ℓ < p := lt_of_not_ge fun hge ↦ by
      have hmax : ℓ < max ℓ p := lt_of_lt_of_le hgt (min_le_right h (max ℓ p))
      rw [max_eq_left hge] at hmax; exact lt_irrefl _ hmax
    dsimp only [q]; rw [max_eq_right hp.le]; exact min_le_right h p
  have hge_of : s < 0 → p ≤ q := fun hs ↦ by
    have hlt : q < h := (Real.log_lt_log_iff hq_pos (hℓ0.trans_le hℓh)).mp
      (by dsimp only [s, ω] at hs; linarith)
    have hmax : max ℓ p < h := lt_of_not_ge fun hge ↦ by
      have hmin : q = h := min_eq_left hge; linarith
    dsimp only [q]; rw [min_eq_right hmax.le]; exact le_max_right ℓ p
  refine ⟨?_, ?_, le_max_left 0 s, le_max_left 0 (-s), by linarith, ?_, ?_, ?_⟩
  · dsimp only [α, β]; rcases le_total 0 s with hs0 | hs0
    · rw [max_eq_right hs0, max_eq_left (neg_nonpos.mpr hs0)]; dsimp only [s]; ring
    · rw [max_eq_left hs0, max_eq_right (neg_nonneg.mpr hs0)]; dsimp only [s]; ring
  · dsimp only [α, β, η]; rcases le_total 0 s with hs0 | hs0
    · rw [max_eq_right hs0, max_eq_left (neg_nonpos.mpr hs0), abs_of_nonneg hs0]; ring
    · rw [max_eq_left hs0, max_eq_right (neg_nonneg.mpr hs0), abs_of_nonpos hs0]; ring
  · dsimp only [α]; rcases le_or_gt s 0 with hs0 | hs0
    · rw [max_eq_left hs0, zero_mul]
    · have hb : b = p - q := by
        dsimp only [b]; rw [abs_of_nonpos (sub_nonpos.mpr (hle_of hs0))]; ring
      rw [hb]; ring
  · dsimp only [β]; rcases le_or_gt 0 s with hs0 | hs0
    · rw [max_eq_left (neg_nonpos.mpr hs0), zero_mul]
    · have hb : b = q - p := by dsimp only [b]; rw [abs_of_nonneg (sub_nonneg.mpr (hge_of hs0))]
      rw [hb]; ring
  · dsimp only [η]; rcases eq_or_lt_of_le hs_le with heq | hlt
    · rw [heq, sub_self, zero_mul]
    · rcases le_total p ℓ with hpℓ | hℓp
      · have hq : q = ℓ := by dsimp only [q]; rw [max_eq_left hpℓ, min_eq_right hℓh]
        have hs_eq : s = -u := by dsimp only [s, ω, u]; rw [hq]; ring
        rw [hs_eq, abs_neg, abs_of_nonneg (by linarith [hs_le, abs_nonneg s])] at hlt
        exact absurd hlt (lt_irrefl u)
      · rcases le_total h p with hhp | hph
        · have hq : q = h := by
            dsimp only [q]; rw [max_eq_right (hℓh.trans hhp), min_eq_left hhp]
          have hs_eq : s = u := by dsimp only [s, ω, u]; rw [hq]; ring
          rw [hs_eq, abs_of_nonneg (by linarith [hs_le, abs_nonneg s])] at hlt
          exact absurd hlt (lt_irrefl u)
        · have hq : q = p := by dsimp only [q]; rw [max_eq_right hℓp, min_eq_right hph]
          dsimp only [b]; rw [hq, sub_self, abs_zero, mul_zero]

/-- **Repaired Karush–Kuhn–Tucker dual certificate**: for every `P : PMF V` and `0 ≤ δ`, the
optimal distribution `Q = tvOptimalDist P δ` together with `b j = |(Q j).toReal - (P j).toReal|`
and the shared multipliers `u = (Real.log h - Real.log ℓ) / 2`,
`ω = -1 - (Real.log h + Real.log ℓ) / 2` satisfies all KKT stationarity, primal feasibility,
dual feasibility, and complementary slackness conditions. -/
theorem tvOptimalDist_kkt_certificate {V : Type*} [Fintype V] (P : PMF V) {δ : ℝ} (hδ : 0 ≤ δ) :
    let Q := tvOptimalDist P δ; let ℓ := lowWaterFillLevel P δ; let h := highWaterFillLevel P δ
    let b : V → ℝ := fun j ↦ |(Q j).toReal - (P j).toReal|
    ∃ (u : ℝ) (α β η lam : V → ℝ) (ω : ℝ),
      u = (Real.log h - Real.log ℓ) / 2 ∧ ω = -1 - (Real.log h + Real.log ℓ) / 2 ∧
      (∀ j : V, P j ≠ 0 → Real.log (Q j).toReal + 1 - α j + β j + ω - lam j = 0) ∧
      (∀ j : V, u - α j - β j - η j = 0) ∧ (∑ j : V, b j ≤ δ) ∧
      (∀ j : V, -b j - (Q j).toReal + (P j).toReal ≤ 0) ∧
      (∀ j : V, -b j + (Q j).toReal - (P j).toReal ≤ 0) ∧
      (∀ j : V, 0 ≤ (Q j).toReal) ∧ (∀ j : V, 0 ≤ b j) ∧ (∑ j : V, (Q j).toReal = 1) ∧ 0 ≤ u ∧
      (∀ j : V, 0 ≤ α j) ∧ (∀ j : V, 0 ≤ β j) ∧ (∀ j : V, 0 ≤ η j) ∧ (∀ j : V, lam j = 0) ∧
      u * (∑ j : V, b j - δ) = 0 ∧ (∀ j : V, α j * (-b j - (Q j).toReal + (P j).toReal) = 0) ∧
      (∀ j : V, β j * (-b j + (Q j).toReal - (P j).toReal) = 0) ∧
      (∀ j : V, lam j * (Q j).toReal = 0) ∧ (∀ j : V, η j * b j = 0) ∧
      ω * (∑ j : V, (Q j).toReal - 1) = 0 := by
  intro Q ℓ h b
  let u : ℝ := (Real.log h - Real.log ℓ) / 2; let ω : ℝ := -1 - (Real.log h + Real.log ℓ) / 2
  let s : V → ℝ := fun j ↦ Real.log (Q j).toReal + 1 + ω
  let α : V → ℝ := fun j ↦ if P j = 0 then 0 else max 0 (s j)
  let β : V → ℝ := fun j ↦ if P j = 0 then 0 else max 0 (-s j)
  let η : V → ℝ := fun j ↦ if P j = 0 then u else u - |s j|
  let lam : V → ℝ := fun _ ↦ 0
  have hℓ0 := lowWaterFillLevel_pos P δ; have hℓh := lowWaterFillLevel_le_highWaterFillLevel P δ
  have hu_nn : 0 ≤ u := by dsimp only [u]; linarith [Real.log_le_log hℓ0 hℓh]
  have hzero : ∀ j : V, P j = 0 → α j = 0 ∧ β j = 0 ∧ η j = u ∧ b j = 0 := fun j hj ↦ by
    have hj_not : j ∉ P.support := (P.apply_eq_zero_iff j).1 hj
    have hQj0 : Q j = 0 := (Q.apply_eq_zero_iff j).2 fun hm ↦
      hj_not ((support_tvOptimalDist P δ) ▸ hm)
    exact ⟨ite_eq_left hj, ite_eq_left hj, ite_eq_left hj, by simp [b, hj, hQj0]⟩
  have hpt : ∀ j : V, P j ≠ 0 → Real.log (Q j).toReal + 1 - α j + β j + ω = 0 ∧
      u - α j - β j - η j = 0 ∧ 0 ≤ α j ∧ 0 ≤ β j ∧ 0 ≤ η j ∧
      α j * (-b j - (Q j).toReal + (P j).toReal) = 0 ∧
      β j * (-b j + (Q j).toReal - (P j).toReal) = 0 ∧ η j * b j = 0 := fun j hj ↦ by
    have h0 := kkt_pointwise_slack hℓ0 hℓh (p := (P j).toReal)
    have hQj : (Q j).toReal = min h (max ℓ (P j).toReal) := by
      dsimp only [Q]; rw [tvOptimalDist_apply_toReal, ite_eq_right hj]
    dsimp only [α, β, η, b, s]
    rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right hj, hQj]; exact h0
  have hb_sum : ∑ j : V, b j = min δ (tvMaxBudget P) := by
    dsimp only [b, Q]; rw [← tvDistL1_def, tvDistL1_tvOptimalDist P hδ]
  refine ⟨u, α, β, η, lam, ω, rfl, rfl, fun j hj ↦ by dsimp only [lam]; linarith [(hpt j hj).1],
    fun j ↦ if hj : P j = 0 then by simp [(hzero j hj).1, (hzero j hj).2.1, (hzero j hj).2.2.1]
      else (hpt j hj).2.1, hb_sum ▸ min_le_left _ _,
    fun j ↦ by dsimp only [b]; linarith [neg_le_abs ((Q j).toReal - (P j).toReal)],
    fun j ↦ by dsimp only [b]; linarith [le_abs_self ((Q j).toReal - (P j).toReal)],
    fun _ ↦ ENNReal.toReal_nonneg, fun _ ↦ abs_nonneg _, PMF.sum_toReal_eq_one Q, hu_nn,
    fun j ↦ if hj : P j = 0 then (hzero j hj).1.ge else (hpt j hj).2.2.1,
    fun j ↦ if hj : P j = 0 then (hzero j hj).2.1.ge else (hpt j hj).2.2.2.1,
    fun j ↦ if hj : P j = 0 then (hzero j hj).2.2.1 ▸ hu_nn else (hpt j hj).2.2.2.2.1,
    fun _ ↦ rfl, ?_,
    fun j ↦ if hj : P j = 0 then by simp [(hzero j hj).1] else (hpt j hj).2.2.2.2.2.1,
    fun j ↦ if hj : P j = 0 then by simp [(hzero j hj).2.1] else (hpt j hj).2.2.2.2.2.2.1,
    fun j ↦ by simp [lam],
    fun j ↦ if hj : P j = 0 then by simp [(hzero j hj).2.2.2] else (hpt j hj).2.2.2.2.2.2.2,
    by rw [PMF.sum_toReal_eq_one Q, sub_self, mul_zero]⟩
  by_cases hδmax : δ < tvMaxBudget P
  · rw [hb_sum, min_eq_left hδmax.le, sub_self, mul_zero]
  · have hge := not_lt.mp hδmax; have hu0 : u = 0 := by
      change (Real.log (highWaterFillLevel P δ) - Real.log (lowWaterFillLevel P δ)) / 2 = 0
      rw [lowWaterFillLevel_eq_of_ge P hge, highWaterFillLevel_eq_of_ge P hge, sub_self, zero_div]
    rw [hu0, zero_mul]

end SortedClosedFormAndKKT

section ErratumCounterexamples

private noncomputable def fin3PMF (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) : PMF (Fin 3) :=
  PMF.ofFintype (fun j : Fin 3 ↦ ENNReal.ofReal (![a, b, c] j)) (by
    rw [Fin.sum_univ_three]; change ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c = 1
    rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) hc, hsum,
      ENNReal.ofReal_one])

private noncomputable def erratumTVBasePMF : PMF (Fin 3) :=
  fin3PMF (7 / 10) (2 / 10) (1 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma erratumTVBasePMF_props :
    (erratumTVBasePMF 0).toReal = 7 / 10 ∧ (erratumTVBasePMF 1).toReal = 2 / 10 ∧
      (erratumTVBasePMF 2).toReal = 1 / 10 ∧ erratumTVBasePMF.support = Set.univ ∧
      IsSortedSupport erratumTVBasePMF 3 ∧ halfTvMaxBudget erratumTVBasePMF = 11 / 30 ∧
      tvMaxBudget erratumTVBasePMF = 11 / 15 := by
  have hval : ∀ j : Fin 3, (erratumTVBasePMF j).toReal = ![(7 / 10 : ℝ), 2 / 10, 1 / 10] j :=
    fun j ↦ ENNReal.toReal_ofReal (by fin_cases j <;> norm_num)
  have hsupp : erratumTVBasePMF.support = Set.univ := by
    ext j; simp only [PMF.mem_support_iff, Set.mem_univ, iff_true]
    change ENNReal.ofReal (![(7 / 10 : ℝ), 2 / 10, 1 / 10] j) ≠ 0
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; fin_cases j <;> norm_num
  have hsort : IsSortedSupport erratumTVBasePMF 3 := by
    refine ⟨le_rfl, fun j ↦ ⟨fun _ ↦ (erratumTVBasePMF.mem_support_iff j).1
      (hsupp ▸ Set.mem_univ j), fun _ ↦ j.2⟩, fun j k hjk _ ↦ ?_⟩
    fin_cases j <;> fin_cases k <;>
      first | exact absurd hjk (by decide) | (rw [hval, hval]; norm_num)
  have hhalf : halfTvMaxBudget erratumTVBasePMF = 11 / 30 := by
    rw [halfTvMaxBudget_def, tvMaxBudget_def, tvDistL1_def, Fin.sum_univ_three]
    have hu : ∀ j : Fin 3, (uniformOnSupport erratumTVBasePMF j).toReal = 1 / 3 := fun j ↦ by
      rw [uniformOnSupport_apply_toReal, ite_eq_right
        ((erratumTVBasePMF.mem_support_iff j).1 (hsupp ▸ Set.mem_univ j)),
        supportCard_eq_of_isSortedSupport hsort]; norm_num
    rw [hu 0, hu 1, hu 2, hval 0, hval 1, hval 2]; norm_num
  exact ⟨hval 0, hval 1, hval 2, hsupp, hsort, hhalf,
    by have := hhalf; rw [halfTvMaxBudget_def] at this; linarith⟩

/-- **Sorted-tail boundary overshoot counterexample**: on `Fin 3` with sorted probabilities
`(7/10, 2/10, 1/10)` and budget `δ = 4/5` (`δ / 2 = 2/5 > halfTvMaxBudget P = 11/30`),
`K_L = 1` satisfies the un-capped bracket condition
`(K_L + 1) * P 0 - (P 1 + P 2) = 11/10 > 2/5 ≥ 1 * P 1 - P 2 = 1/10`, yielding `Q_bad` with
masses `(3/10, 7/20, 7/20)` whose Shannon entropy is strictly below `tvOptimalDist P (4/5)` and
whose un-capped low-tail dual multiplier `-Real.log (7/20) - Real.log 3` is strictly negative. -/
theorem erratum_tv_boundary_branch_overshoot :
    ∃ P Q_bad : PMF (Fin 3),
      (P 0).toReal = 7 / 10 ∧ (P 1).toReal = 2 / 10 ∧ (P 2).toReal = 1 / 10 ∧
      IsSortedSupport P 3 ∧ halfTvMaxBudget P = 11 / 30 ∧
      (4 / 5 : ℝ) / 2 > halfTvMaxBudget P ∧
      (1 + 1 : ℝ) * (P 0).toReal - ((P 1).toReal + (P 2).toReal) = 11 / 10 ∧
      (11 / 10 : ℝ) > (4 / 5) / 2 ∧ (4 / 5 : ℝ) / 2 ≥ 1 * (P 1).toReal - (P 2).toReal ∧
      1 * (P 1).toReal - (P 2).toReal = 1 / 10 ∧ (Q_bad 0).toReal = 3 / 10 ∧
      (Q_bad 1).toReal = 7 / 20 ∧ (Q_bad 2).toReal = 7 / 20 ∧ tvDistL1 Q_bad P ≤ 4 / 5 ∧
      InformationTheory.pmfShannonEntropyReal Q_bad <
        InformationTheory.pmfShannonEntropyReal (tvOptimalDist P (4 / 5)) ∧
      -Real.log (7 / 20) - Real.log 3 < 0 := by
  let P := erratumTVBasePMF; let Q_bad := fin3PMF (3 / 10) (7 / 20) (7 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hp0, hp1, hp2, hsupp, hsort, hhalf, hmax⟩ := erratumTVBasePMF_props
  have hq : ∀ j : Fin 3, (Q_bad j).toReal = ![(3 / 10 : ℝ), 7 / 20, 7 / 20] j := fun j ↦
    ENNReal.toReal_ofReal (by fin_cases j <;> norm_num)
  have hsub : Q_bad.support ⊆ P.support := fun j _ ↦ hsupp ▸ Set.mem_univ j
  have hne : Q_bad ≠ uniformOnSupport P := fun heq ↦ by
    have h0 := congrArg (fun R : PMF (Fin 3) ↦ (R 0).toReal) heq
    rw [hq 0, uniformOnSupport_apply_toReal, ite_eq_right
      ((P.mem_support_iff 0).1 (hsupp ▸ Set.mem_univ 0)),
      supportCard_eq_of_isSortedSupport hsort] at h0; norm_num at h0
  exact ⟨P, Q_bad, hp0, hp1, hp2, hsort, hhalf, by linarith, by linarith, by norm_num,
    by linarith, by linarith, hq 0, hq 1, hq 2,
    by rw [tvDistL1_def, Fin.sum_univ_three, hp0, hp1, hp2, hq 0, hq 1, hq 2]; norm_num,
    by rw [tvOptimalDist_eq_uniformOnSupport_of_ge P (by linarith),
        pmfShannonEntropyReal_uniformOnSupport]
       exact lt_of_le_of_ne (pmfShannonEntropyReal_le_log_supportCard hsub)
        (mt (pmfShannonEntropyReal_eq_log_supportCard_iff hsub).1 hne),
    by have hlog := Real.log_pos (by norm_num : (1 : ℝ) < (7 / 20) * 3)
       rw [Real.log_mul (by norm_num) (by norm_num)] at hlog; linarith⟩

/-- **Dual-multiplier and high-tail slack mismatch counterexample**: on `Fin 3` with sorted
probabilities `(7/10, 2/10, 1/10)` and interior budget `δ = 1/5`
(`0 < δ / 2 = 1/10 < halfTvMaxBudget P = 11/30`), the low-tail candidate multiplier
`-Real.log (P 2 + δ / 2) - Real.log 3` differs from the high-tail candidate multiplier
`Real.log (P 0 - δ / 2) + Real.log 3`, and `P 0 - (δ / 2 + P 2)` differs from the actual top-token
adjustment `|(tvOptimalDist P (1/5) 0).toReal - (P 0).toReal|`. -/
theorem erratum_tv_dual_multiplier_mismatch :
    ∃ P : PMF (Fin 3),
      (P 0).toReal = 7 / 10 ∧ (P 1).toReal = 2 / 10 ∧ (P 2).toReal = 1 / 10 ∧
      IsSortedSupport P 3 ∧ halfTvMaxBudget P = 11 / 30 ∧
      0 < (1 / 5 : ℝ) / 2 ∧ (1 / 5 : ℝ) / 2 < halfTvMaxBudget P ∧
      -Real.log ((P 2).toReal + (1 / 5) / 2) - Real.log 3 ≠
        Real.log ((P 0).toReal - (1 / 5) / 2) + Real.log 3 ∧
      (P 0).toReal - ((1 / 5) / 2 + (P 2).toReal) ≠
        |(tvOptimalDist P (1 / 5) 0).toReal - (P 0).toReal| := by
  let P := erratumTVBasePMF
  obtain ⟨hp0, hp1, hp2, hsupp, hsort, hhalf, hmax⟩ := erratumTVBasePMF_props
  have hsc := supportCard_eq_of_isSortedSupport hsort
  have hne : ∀ j : Fin 3, P j ≠ 0 := fun j ↦ (P.mem_support_iff j).1 (hsupp ▸ Set.mem_univ j)
  have hℓ : lowWaterFillLevel P (1 / 5) = 1 / 5 := lowWaterFillLevel_eq_of_spec P (by norm_num)
    (by linarith) (by rw [minSupportProb_eq_last_of_sorted hsort (by norm_num)]
                      change (P 2).toReal ≤ 1 / 5; linarith) (by rw [hsc]; norm_num)
    (by rw [lowWaterFillExcess_def, Fin.sum_univ_three, ite_eq_right (hne 0),
          ite_eq_right (hne 1), ite_eq_right (hne 2), hp0, hp1, hp2]; norm_num)
  have hh : highWaterFillLevel P (1 / 5) = 3 / 5 := highWaterFillLevel_eq_of_spec P (by norm_num)
    (by linarith) (by rw [hsc]; norm_num)
    (by rw [maxSupportProb_eq_zero_of_sorted hsort (by norm_num)]
        change 3 / 5 ≤ (P 0).toReal; linarith)
    (by rw [highWaterFillDeficit_def, Fin.sum_univ_three, ite_eq_right (hne 0),
          ite_eq_right (hne 1), ite_eq_right (hne 2), hp0, hp1, hp2]; norm_num)
  have hQ0 : (tvOptimalDist P (1 / 5) 0).toReal = 3 / 5 := by
    rw [tvOptimalDist_apply_toReal, ite_eq_right (hne 0), hℓ, hh, hp0]; norm_num
  refine ⟨P, hp0, hp1, hp2, hsort, hhalf, by norm_num, by linarith, ?_,
    by rw [hp0, hp2, hQ0]; norm_num⟩
  rw [hp0, hp2, show (1 / 10 : ℝ) + (1 / 5) / 2 = 1 / 5 by norm_num,
    show (7 / 10 : ℝ) - (1 / 5) / 2 = 3 / 5 by norm_num]; intro heq
  have hsum : Real.log (1 / 5) + Real.log 3 + (Real.log (3 / 5) + Real.log 3) = 0 := by linarith
  rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
    ← Real.log_mul (by norm_num) (by norm_num),
    show ((1 / 5 : ℝ) * 3) * ((3 / 5) * 3) = 27 / 25 by norm_num] at hsum
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 27 / 25)]

/-- Non-vacuity witness on `Fin 3`: for `P` with masses `(7/10, 2/10, 1/10)` and `δ = 1/5`,
`tvOptimalDist P (1/5)` is TV-feasible and strictly increases Shannon entropy over `P`. -/
theorem exists_tvOptimalDist_fin_three_witness :
    ∃ P : PMF (Fin 3), IsTVFeasible P (1 / 5) (tvOptimalDist P (1 / 5)) ∧
      tvDistL1 (tvOptimalDist P (1 / 5)) P = 1 / 5 ∧
      InformationTheory.pmfShannonEntropyReal P <
        InformationTheory.pmfShannonEntropyReal (tvOptimalDist P (1 / 5)) := by
  let P := erratumTVBasePMF
  have hmax : (1 / 5 : ℝ) ≤ tvMaxBudget P := by linarith [erratumTVBasePMF_props.2.2.2.2.2.2]
  have hne : P ≠ tvOptimalDist P (1 / 5) := fun heq ↦ by
    have htv0 : tvDistL1 (tvOptimalDist P (1 / 5)) P = 0 := by rw [← heq, tvDistL1_self]
    rw [tvDistL1_tvOptimalDist P (by norm_num), min_eq_left hmax] at htv0; linarith
  exact ⟨P, isTVFeasible_tvOptimalDist P (by norm_num),
    by rw [tvDistL1_tvOptimalDist P (by norm_num), min_eq_left hmax],
    lt_of_le_of_ne (pmfShannonEntropyReal_le_tvOptimalDist (by norm_num)
      (isTVFeasible_self P (by norm_num)))
      (mt (pmfShannonEntropyReal_eq_tvOptimalDist_iff (by norm_num)
        (isTVFeasible_self P (by norm_num))).1 hne)⟩

/-- **Strict suboptimality of temperature scaling under a total-variation constraint**: on `Fin 3`
with sorted full-support distribution `P = (9/14, 4/14, 1/14)`, temperature scaling at `T = 2`
produces `(1/2, 1/3, 1/6)` with $\ell^1$ total-variation distance `tvDistL1 (tempScale P 2) P =
2/7`, whereas `tvOptimalDist P (2/7)` equals `(1/2, 2/7, 3/14)` and achieves strictly higher
Shannon entropy under the same total-variation budget `2/7`. -/
theorem exists_tempScale_suboptimal_for_tv :
    ∃ P : PMF (Fin 3),
      (P 0).toReal = 9 / 14 ∧ (P 1).toReal = 4 / 14 ∧ (P 2).toReal = 1 / 14 ∧
      IsSortedSupport P 3 ∧
      tvDistL1 (tempScale P 2) P = 2 / 7 ∧
      tvDistL1 (tvOptimalDist P (2 / 7)) P = 2 / 7 ∧
      InformationTheory.pmfShannonEntropyReal (tempScale P 2) <
        InformationTheory.pmfShannonEntropyReal (tvOptimalDist P (2 / 7)) := by
  let P := fin3PMF (9 / 14) (4 / 14) (1 / 14) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hval : ∀ j : Fin 3, (P j).toReal = ![(9 / 14 : ℝ), 4 / 14, 1 / 14] j :=
    fun j ↦ ENNReal.toReal_ofReal (by fin_cases j <;> norm_num)
  have hp0 : (P 0).toReal = 9 / 14 := hval 0
  have hp1 : (P 1).toReal = 4 / 14 := hval 1
  have hp2 : (P 2).toReal = 1 / 14 := hval 2
  have hsupp : P.support = Set.univ := by
    ext j; simp only [PMF.mem_support_iff, Set.mem_univ, iff_true]
    change ENNReal.ofReal (![(9 / 14 : ℝ), 4 / 14, 1 / 14] j) ≠ 0
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; fin_cases j <;> norm_num
  have hne : ∀ j : Fin 3, P j ≠ 0 := fun j ↦ (P.mem_support_iff j).1 (hsupp ▸ Set.mem_univ j)
  have hsort : IsSortedSupport P 3 := by
    refine ⟨le_rfl, fun j ↦ ⟨fun _ ↦ hne j, fun _ ↦ j.2⟩, fun j k hjk _ ↦ ?_⟩
    fin_cases j <;> fin_cases k <;>
      first | exact absurd hjk (by decide) | (rw [hval, hval]; norm_num)
  set r := (1 / 14 : ℝ) ^ (1 / 2 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hpow0 : (9 / 14 : ℝ) ^ (1 / 2 : ℝ) = 3 * r := by
    have h9 : (9 / 14 : ℝ) = (3 : ℝ) ^ (2 : ℝ) * (1 / 14) := by norm_num
    rw [h9, Real.mul_rpow (by positivity) (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num [r]
  have hpow1 : (4 / 14 : ℝ) ^ (1 / 2 : ℝ) = 2 * r := by
    have h4 : (4 / 14 : ℝ) = (2 : ℝ) ^ (2 : ℝ) * (1 / 14) := by norm_num
    rw [h4, Real.mul_rpow (by positivity) (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num [r]
  have hZ : tiltedPartition P (1 / 2) = 6 * r := by
    rw [tiltedPartition_def, Fin.sum_univ_three, ite_eq_right (hne 0), ite_eq_right (hne 1),
      ite_eq_right (hne 2), hp0, hp1, hp2, hpow0, hpow1]
    change 3 * r + 2 * r + r = 6 * r; ring
  have hts0 : (tempScale P 2 0).toReal = 1 / 2 := by
    rw [tempScale_apply_toReal, ite_eq_right (hne 0), hp0, hpow0, hZ]
    field_simp [hr_pos.ne']; norm_num
  have hts1 : (tempScale P 2 1).toReal = 1 / 3 := by
    rw [tempScale_apply_toReal, ite_eq_right (hne 1), hp1, hpow1, hZ]
    field_simp [hr_pos.ne']; norm_num
  have hts2 : (tempScale P 2 2).toReal = 1 / 6 := by
    rw [tempScale_apply_toReal, ite_eq_right (hne 2), hp2, hZ]
    change r / (6 * r) = 1 / 6
    field_simp [hr_pos.ne']
  have htv_ts : tvDistL1 (tempScale P 2) P = 2 / 7 := by
    rw [tvDistL1_def, Fin.sum_univ_three, hts0, hts1, hts2, hp0, hp1, hp2]; norm_num
  have hsc := supportCard_eq_of_isSortedSupport hsort
  have hmax : tvMaxBudget P = 13 / 21 := by
    rw [tvMaxBudget_def, tvDistL1_def, Fin.sum_univ_three]
    have hu : ∀ j : Fin 3, (uniformOnSupport P j).toReal = 1 / 3 := fun j ↦ by
      rw [uniformOnSupport_apply_toReal, ite_eq_right (hne j), hsc]; norm_num
    rw [hu 0, hu 1, hu 2, hp0, hp1, hp2]; norm_num
  have hℓ : lowWaterFillLevel P (2 / 7) = 3 / 14 := lowWaterFillLevel_eq_of_spec P (by norm_num)
    (by linarith) (by rw [minSupportProb_eq_last_of_sorted hsort (by norm_num)]
                      change (P 2).toReal ≤ 3 / 14; linarith) (by rw [hsc]; norm_num)
    (by rw [lowWaterFillExcess_def, Fin.sum_univ_three, ite_eq_right (hne 0),
          ite_eq_right (hne 1), ite_eq_right (hne 2), hp0, hp1, hp2]; norm_num)
  have hh : highWaterFillLevel P (2 / 7) = 1 / 2 := highWaterFillLevel_eq_of_spec P (by norm_num)
    (by linarith) (by rw [hsc]; norm_num)
    (by rw [maxSupportProb_eq_zero_of_sorted hsort (by norm_num)]
        change 1 / 2 ≤ (P 0).toReal; linarith)
    (by rw [highWaterFillDeficit_def, Fin.sum_univ_three, ite_eq_right (hne 0),
          ite_eq_right (hne 1), ite_eq_right (hne 2), hp0, hp1, hp2]; norm_num)
  have hne_opt : tempScale P 2 ≠ tvOptimalDist P (2 / 7) := fun heq ↦ by
    have h1 := congrArg (fun R : PMF (Fin 3) ↦ (R 1).toReal) heq
    rw [hts1, tvOptimalDist_apply_toReal, ite_eq_right (hne 1), hℓ, hh, hp1] at h1
    norm_num at h1
  have hfeas : IsTVFeasible P (2 / 7) (tempScale P 2) :=
    (isTVFeasible_iff P (2 / 7) (tempScale P 2)).2 ⟨(support_tempScale P 2).subset, htv_ts.le⟩
  refine ⟨P, hp0, hp1, hp2, hsort, htv_ts, ?_, ?_⟩
  · rw [tvDistL1_tvOptimalDist P (by norm_num), min_eq_left (by linarith)]
  · exact lt_of_le_of_ne (pmfShannonEntropyReal_le_tvOptimalDist (by norm_num) hfeas)
      (mt (pmfShannonEntropyReal_eq_tvOptimalDist_iff (by norm_num) hfeas).1 hne_opt)

end ErratumCounterexamples

end Papers.arxiv_2410_04328

end
