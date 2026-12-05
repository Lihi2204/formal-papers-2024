module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Tsuri Farhana, Matthew J.
   Katz, Indu Ramesh, "Discrete Fréchet Distance Oracles", arXiv:2404.04065v1,
   https://arxiv.org/abs/2404.04065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04065.CurvesSmall
public import Papers.arxiv_2404_04065.MatousekSearch
public import Papers.arxiv_2404_04065.RangeSearching
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curve Discrete Fréchet Distance Oracle for `k = 4` (Section 4.3)

Formalizes all structural lemmas, Algorithm `alg:dec-4`, and Theorem `thm:oracle-4` of
Section 4.3 of Aronov–Farhana–Katz–Ramesh (arXiv:2404.04065) unconditionally under standard
Lean axioms:

* `discreteFrechet_two_two`: `d_dF((x, y), (b, c)) = max(‖x - b‖, ‖y - c‖)`.
* `lemma_caseI`: Lemma `CaseI` (line 854, non-overlapping prefix/suffix `j > i` in 1-indexed,
  i.e. `prefixLen ≤ suffixStart` in 0-indexed).
* `lemma_caseII`: Lemma `caseII` (line 972, overlapping prefix/suffix `j ≤ i` in 1-indexed,
  i.e. `suffixStart < prefixLen` in 0-indexed).
* `CurveOracle4`, `CurveOracle4.decide4` (Algorithm `alg:dec-4`, `O*(√n)` worst-case decision),
  `CurveOracle4.queryFrechet4` (Matoušek randomized interpolating search), and
  **Theorem `thm:oracle-4`** (`thm_oracle_4`): `O*(n)` space (`≤ O(n log² n)`), exact
  deterministic output for every sample `σ` on both full `P` and arbitrary subcurves `P[ql, qr]`,
  and `O*(√n)` expected query comparisons over uniform `σ : Fin (√n + 1) → Fin (4 * n)`.
-/

public section

namespace Papers.arxiv_2404_04065

/-! ### Section 1: Structural Lemmas for `k = 4` (Lemmas `CaseI` and `caseII`) -/

/-- Exact discrete Fréchet distance between two 2-vertex curves:
`d_dF((x, y), (b, c)) = max(dist x b, dist y c)`. -/
theorem discreteFrechet_two_two {X : Type*} [PseudoMetricSpace X] (x y b c : X) :
    discreteFrechet ![x, y] ![b, c] (by omega) (by omega) = max (dist x b) (dist y c) := by
  apply le_antisymm
  · rw [discreteFrechet_succ_le_iff ![x, y] ![b, c] (by omega) Nat.zero_lt_one _]
    refine ⟨0, by omega, ?_, Or.inr ⟨by omega, fun t ht ↦ ?_⟩⟩
    · rw [discreteFrechet_one_le_iff]; intro t
      have ht0 : t.val = 0 := by omega
      simp [takeCurve_apply]
    · have ht1 : t = 1 := Fin.ext (by dsimp; omega)
      simp [ht1]
  · have h := max_endpoints_le_discreteFrechet ![x, y] ![b, c] (by omega) (by omega)
    simpa using h

/-- Explicit 3-split characterization of `d_dF(P, (a, b, c, d)) ≤ R`. -/
private lemma discreteFrechet_four_iff {X : Type*} [PseudoMetricSpace X] {n : ℕ} (hn : 1 ≤ n)
    (P : Curve X n) (a b c d : X) (R : ℝ) :
    discreteFrechet P ![a, b, c, d] (by omega) (by omega) ≤ R ↔
      ∃ s₁ s₂ s₃ : ℕ, s₁ ≤ s₂ ∧ s₂ ≤ s₃ ∧ s₃ < n ∧
        (∀ t : Fin n, t.val ≤ s₁ → dist (P t) a ≤ R) ∧
        ((∀ t : Fin n, s₁ ≤ t.val → t.val ≤ s₂ → dist (P t) b ≤ R) ∨
          (s₁ < s₂ ∧ ∀ t : Fin n, s₁ + 1 ≤ t.val → t.val ≤ s₂ → dist (P t) b ≤ R)) ∧
        ((∀ t : Fin n, s₂ ≤ t.val → t.val ≤ s₃ → dist (P t) c ≤ R) ∨
          (s₂ < s₃ ∧ ∀ t : Fin n, s₂ + 1 ≤ t.val → t.val ≤ s₃ → dist (P t) c ≤ R)) ∧
        ((∀ t : Fin n, s₃ ≤ t.val → dist (P t) d ≤ R) ∨
          (s₃ + 1 < n ∧ ∀ t : Fin n, s₃ + 1 ≤ t.val → dist (P t) d ≤ R)) := by
  rw [discreteFrechet_succ_le_iff P ![a, b, c, d] (by omega) (by omega) R]
  constructor
  · rintro ⟨s₃, hs₃, h3, hd⟩
    rw [discreteFrechet_succ_le_iff _ _ (by omega) (by omega) R] at h3
    obtain ⟨s₂, hs₂, h2, hc⟩ := h3
    rw [discreteFrechet_succ_le_iff _ _ (by omega) Nat.zero_lt_one R] at h2
    obtain ⟨s₁, hs₁, h1, hb⟩ := h2
    rw [discreteFrechet_one_le_iff] at h1
    refine ⟨s₁, s₂, s₃, by omega, by omega, hs₃, ?_, ?_, ?_, hd⟩
    · intro t ht; simpa [takeCurve_apply] using h1 ⟨t.val, by omega⟩
    · rcases hb with hb1 | ⟨hlt, hb2⟩
      · exact Or.inl fun t h1t h2t ↦ by simpa [takeCurve_apply] using hb1 ⟨t.val, by omega⟩ h1t
      · exact Or.inr ⟨by omega, fun t h1t h2t ↦ by
          simpa [takeCurve_apply] using hb2 ⟨t.val, by omega⟩ h1t⟩
    · rcases hc with hc1 | ⟨hlt, hc2⟩
      · exact Or.inl fun t h1t h2t ↦ by simpa [takeCurve_apply] using hc1 ⟨t.val, by omega⟩ h1t
      · exact Or.inr ⟨by omega, fun t h1t h2t ↦ by
          simpa [takeCurve_apply] using hc2 ⟨t.val, by omega⟩ h1t⟩
  · rintro ⟨s₁, s₂, s₃, h12, h23, hs₃, ha, hb, hc, hd⟩
    refine ⟨s₃, hs₃, ?_, hd⟩
    rw [discreteFrechet_succ_le_iff _ _ (by omega) (by omega) R]
    refine ⟨s₂, by omega, ?_, ?_⟩
    · rw [discreteFrechet_succ_le_iff _ _ (by omega) Nat.zero_lt_one R]
      refine ⟨s₁, by omega, ?_, ?_⟩
      · rw [discreteFrechet_one_le_iff]; intro t
        simpa [takeCurve_apply] using ha ⟨t.val, by omega⟩ (by dsimp; omega)
      · rcases hb with hb1 | ⟨hlt, hb2⟩
        · exact Or.inl fun t ht ↦ by
            have := t.isLt; simpa [takeCurve_apply] using hb1 ⟨t.val, by omega⟩ ht (by dsimp; omega)
        · exact Or.inr ⟨by omega, fun t ht ↦ by
            have := t.isLt
            simpa [takeCurve_apply] using hb2 ⟨t.val, by omega⟩ ht (by dsimp; omega)⟩
    · rcases hc with hc1 | ⟨hlt, hc2⟩
      · exact Or.inl fun t ht ↦ by
          have := t.isLt; simpa [takeCurve_apply] using hc1 ⟨t.val, by omega⟩ ht (by dsimp; omega)
      · exact Or.inr ⟨by omega, fun t ht ↦ by
          have := t.isLt; simpa [takeCurve_apply] using hc2 ⟨t.val, by omega⟩ ht (by dsimp; omega)⟩

/-- Explicit 2-split characterization of `d_dF(P, (x, y, z)) ≤ R`. -/
private lemma discreteFrechet_three_iff {X : Type*} [PseudoMetricSpace X] {n : ℕ} (hn : 1 ≤ n)
    (P : Curve X n) (x y z : X) (R : ℝ) :
    discreteFrechet P ![x, y, z] (by omega) (by omega) ≤ R ↔
      ∃ s₁ s₂ : ℕ, s₁ ≤ s₂ ∧ s₂ < n ∧
        (∀ t : Fin n, t.val ≤ s₁ → dist (P t) x ≤ R) ∧
        ((∀ t : Fin n, s₁ ≤ t.val → t.val ≤ s₂ → dist (P t) y ≤ R) ∨
          (s₁ < s₂ ∧ ∀ t : Fin n, s₁ + 1 ≤ t.val → t.val ≤ s₂ → dist (P t) y ≤ R)) ∧
        ((∀ t : Fin n, s₂ ≤ t.val → dist (P t) z ≤ R) ∨
          (s₂ + 1 < n ∧ ∀ t : Fin n, s₂ + 1 ≤ t.val → dist (P t) z ≤ R)) := by
  rw [discreteFrechet_succ_le_iff P ![x, y, z] (by omega) (by omega) R]
  constructor
  · rintro ⟨s₂, hs₂, h2, hz⟩
    rw [discreteFrechet_succ_le_iff _ _ (by omega) Nat.zero_lt_one R] at h2
    obtain ⟨s₁, hs₁, h1, hy⟩ := h2
    rw [discreteFrechet_one_le_iff] at h1
    refine ⟨s₁, s₂, by omega, hs₂, ?_, ?_, hz⟩
    · intro t ht; simpa [takeCurve_apply] using h1 ⟨t.val, by omega⟩
    · rcases hy with hy1 | ⟨hlt, hy2⟩
      · exact Or.inl fun t h1t h2t ↦ by simpa [takeCurve_apply] using hy1 ⟨t.val, by omega⟩ h1t
      · exact Or.inr ⟨by omega, fun t h1t h2t ↦ by
          simpa [takeCurve_apply] using hy2 ⟨t.val, by omega⟩ h1t⟩
  · rintro ⟨s₁, s₂, h12, hs₂, hx, hy, hz⟩
    refine ⟨s₂, hs₂, ?_, hz⟩
    rw [discreteFrechet_succ_le_iff _ _ (by omega) Nat.zero_lt_one R]
    refine ⟨s₁, by omega, ?_, ?_⟩
    · rw [discreteFrechet_one_le_iff]; intro t
      simpa [takeCurve_apply] using hx ⟨t.val, by omega⟩ (by dsimp; omega)
    · rcases hy with hy1 | ⟨hlt, hy2⟩
      · exact Or.inl fun t ht ↦ by
          have := t.isLt; simpa [takeCurve_apply] using hy1 ⟨t.val, by omega⟩ ht (by dsimp; omega)
      · exact Or.inr ⟨by omega, fun t ht ↦ by
          have := t.isLt; simpa [takeCurve_apply] using hy2 ⟨t.val, by omega⟩ ht (by dsimp; omega)⟩

/-- Glue `(a, P[0..p-1])` before a feasible `3`-walk `(P[p..n-1], (b, c, d))`. -/
private lemma four_of_suffix_three {X : Type*} [PseudoMetricSpace X] {n : ℕ} (hn : 1 ≤ n)
    (P : Curve X n) (a b c d : X) (R : ℝ)
    (hΔ : max (dist (P ⟨0, by omega⟩) a) (dist (P ⟨n - 1, by omega⟩) d) ≤ R)
    (hp : prefixLen P a R < n)
    (hsuf : discreteFrechet (subcurve P (prefixLen P a R) (n - 1) (by omega) (by omega))
      ![b, c, d] (by omega) (by omega) ≤ R) :
    discreteFrechet P ![a, b, c, d] (by omega) (by omega) ≤ R := by
  set p := prefixLen P a R
  have hp_pos : 0 < p := prefixLen_pos P (by omega) a (le_trans (le_max_left _ _) hΔ)
  rw [discreteFrechet_three_iff (by omega)] at hsuf
  obtain ⟨u₁, u₂, hu12, hu2, hb, hc, hd⟩ := hsuf
  rw [discreteFrechet_four_iff hn]
  refine ⟨p - 1, p + u₁, p + u₂, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro t ht; exact dist_le_of_lt_prefixLen P a R (by omega)
  · right; refine ⟨by omega, fun t h1t h2t ↦ ?_⟩
    have h := hb ⟨t.val - p, by omega⟩ (by dsimp; omega)
    have hpt : P t = subcurve P p (n - 1) (by omega) (by omega) ⟨t.val - p, by omega⟩ := by
      simp only [subcurve_apply]; congr 1; exact Fin.ext (by dsimp; omega)
    rw [hpt]; exact h
  · rcases hc with hc1 | ⟨hlt, hc2⟩
    · left; intro t h1t h2t
      have h := hc1 ⟨t.val - p, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hpt : P t = subcurve P p (n - 1) (by omega) (by omega) ⟨t.val - p, by omega⟩ := by
        simp only [subcurve_apply]; congr 1; exact Fin.ext (by dsimp; omega)
      rw [hpt]; exact h
    · right; refine ⟨by omega, fun t h1t h2t ↦ ?_⟩
      have h := hc2 ⟨t.val - p, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hpt : P t = subcurve P p (n - 1) (by omega) (by omega) ⟨t.val - p, by omega⟩ := by
        simp only [subcurve_apply]; congr 1; exact Fin.ext (by dsimp; omega)
      rw [hpt]; exact h
  · rcases hd with hd1 | ⟨hlt, hd2⟩
    · left; intro t ht
      have h := hd1 ⟨t.val - p, by omega⟩ (by dsimp; omega)
      have hpt : P t = subcurve P p (n - 1) (by omega) (by omega) ⟨t.val - p, by omega⟩ := by
        simp only [subcurve_apply]; congr 1; exact Fin.ext (by dsimp; omega)
      rw [hpt]; exact h
    · right; refine ⟨by omega, fun t ht ↦ ?_⟩
      have h := hd2 ⟨t.val - p, by omega⟩ (by dsimp; omega)
      have hpt : P t = subcurve P p (n - 1) (by omega) (by omega) ⟨t.val - p, by omega⟩ := by
        simp only [subcurve_apply]; congr 1; exact Fin.ext (by dsimp; omega)
      rw [hpt]; exact h

/-- Glue `(d, P[j..n-1])` after a feasible `3`-walk `(P[0..j-1], (a, b, c))`. -/
private lemma four_of_prefix_three {X : Type*} [PseudoMetricSpace X] {n : ℕ} (hn : 1 ≤ n)
    (P : Curve X n) (a b c d : X) (R : ℝ)
    (hΔ : max (dist (P ⟨0, by omega⟩) a) (dist (P ⟨n - 1, by omega⟩) d) ≤ R)
    (hj : 0 < suffixStart P d R)
    (hpre : discreteFrechet (subcurve P 0 (suffixStart P d R - 1) (Nat.zero_le _)
      (by have := suffixStart_lt P (by omega) d (le_trans (le_max_right _ _) hΔ); omega))
      ![a, b, c] (by omega) (by omega) ≤ R) :
    discreteFrechet P ![a, b, c, d] (by omega) (by omega) ≤ R := by
  set j := suffixStart P d R
  have hj_lt : j < n := suffixStart_lt P (by omega) d (le_trans (le_max_right _ _) hΔ)
  rw [discreteFrechet_three_iff (by omega)] at hpre
  obtain ⟨u₁, u₂, hu12, hu2, ha, hb, hc⟩ := hpre
  rw [discreteFrechet_four_iff hn]
  refine ⟨u₁, u₂, j - 1, hu12, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro t ht; simpa [subcurve_apply] using ha ⟨t.val, by omega⟩ ht
  · rcases hb with hb1 | ⟨hlt, hb2⟩
    · left; intro t h1t h2t; simpa [subcurve_apply] using hb1 ⟨t.val, by omega⟩ h1t h2t
    · right; refine ⟨hlt, fun t h1t h2t ↦ ?_⟩
      simpa [subcurve_apply] using hb2 ⟨t.val, by omega⟩ h1t h2t
  · rcases hc with hc1 | ⟨hlt, hc2⟩
    · left; intro t h1t h2t; simpa [subcurve_apply] using hc1 ⟨t.val, by omega⟩ h1t
    · right; refine ⟨by omega, fun t h1t h2t ↦ ?_⟩
      simpa [subcurve_apply] using hc2 ⟨t.val, by omega⟩ h1t
  · right; refine ⟨by omega, fun t ht ↦ ?_⟩
    exact dist_le_of_suffixStart_le P d R (by omega)

/-- **Lemma `CaseI`** (Section 4.3, line 854): When `P_⊢(R)` and `P_⊣(R)` do not overlap
(1-indexed `j > i`, i.e. 0-indexed `p = prefixLen P a R ≤ j = suffixStart P d R`),
`d_dF(P, (a, b, c, d)) ≤ R` holds if and only if:
(a) `d_dF(P[p, n - 1], (b, c, d)) ≤ R`, OR
(b) `d_dF(P[0, j - 1], (a, b, c)) ≤ R`, OR
(c) `j = p` (1-indexed `j = i + 1`) and `d_dF((P_{p-1}, P_p), (b, c)) ≤ R`. -/
theorem lemma_caseI {X : Type*} [PseudoMetricSpace X] {n : ℕ} (hn : 1 ≤ n)
    (P : Curve X n) (a b c d : X) (R : ℝ)
    (hΔ : max (dist (P ⟨0, by omega⟩) a) (dist (P ⟨n - 1, by omega⟩) d) ≤ R)
    (hpj : prefixLen P a R ≤ suffixStart P d R) :
    let p := prefixLen P a R
    let j := suffixStart P d R
    have hp_pos : 0 < p := prefixLen_pos P (by omega) a (le_trans (le_max_left _ _) hΔ)
    have hj_lt : j < n := suffixStart_lt P (by omega) d (le_trans (le_max_right _ _) hΔ)
    discreteFrechet P ![a, b, c, d] (by omega) (by omega) ≤ R ↔
      discreteFrechet (subcurve P p (n - 1) (by omega) (by omega))
        ![b, c, d] (by omega) (by omega) ≤ R ∨
      discreteFrechet (subcurve P 0 (j - 1) (Nat.zero_le _) (by omega))
        ![a, b, c] (by omega) (by omega) ≤ R ∨
      (j = p ∧ discreteFrechet ![P ⟨p - 1, by omega⟩, P ⟨p, by omega⟩]
        ![b, c] (by omega) (by omega) ≤ R) := by
  dsimp only
  set p := prefixLen P a R
  set j := suffixStart P d R
  have hp_pos : 0 < p := prefixLen_pos P (by omega) a (le_trans (le_max_left _ _) hΔ)
  have hj_lt : j < n := suffixStart_lt P (by omega) d (le_trans (le_max_right _ _) hΔ)
  constructor
  · intro hle
    rw [discreteFrechet_four_iff hn] at hle
    obtain ⟨s₁, s₂, s₃, h12, h23, hs₃, ha, hb, hc, hd⟩ := hle
    have hs₁_lt_p : s₁ < p := by
      have : s₁ + 1 ≤ p := (le_prefixLen_iff P a R (by omega)).mpr fun t ht ↦ ha t (by omega)
      omega
    have hj_le_s₃1 : j ≤ s₃ + 1 := by
      rcases hd with hd1 | ⟨_, hd2⟩
      · have : j ≤ s₃ := (suffixStart_le_iff P d R (by omega)).mpr fun t ht ↦ hd1 t ht
        omega
      · exact (suffixStart_le_iff P d R (by omega)).mpr fun t ht ↦ hd2 t ht
    by_cases hp_le_s₂ : p ≤ s₂
    · left
      rw [discreteFrechet_three_iff (by omega)]
      refine ⟨s₂ - p, s₃ - p, by omega, by omega, ?_, ?_, ?_⟩
      · intro t ht
        rcases hb with hb1 | ⟨_, hb2⟩
        · simpa [subcurve_apply] using hb1 ⟨p + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        · simpa [subcurve_apply] using hb2 ⟨p + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      · rcases hc with hc1 | ⟨hlt, hc2⟩
        · left; intro t h1t h2t
          simpa [subcurve_apply] using hc1 ⟨p + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        · right; refine ⟨by omega, fun t h1t h2t ↦ ?_⟩
          simpa [subcurve_apply] using hc2 ⟨p + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      · rcases hd with hd1 | ⟨hlt, hd2⟩
        · left; intro t ht; simpa [subcurve_apply] using hd1 ⟨p + t.val, by omega⟩ (by dsimp; omega)
        · right; refine ⟨by omega, fun t ht ↦ ?_⟩
          simpa [subcurve_apply] using hd2 ⟨p + t.val, by omega⟩ (by dsimp; omega)
    · have hs₂_lt_p : s₂ < p := by omega
      rcases hc with hc1 | ⟨hltc, hc2⟩
      · right; left
        rw [discreteFrechet_three_iff (by omega)]
        refine ⟨s₁, s₂, h12, by omega, ?_, ?_, ?_⟩
        · intro t ht; simpa [subcurve_apply] using ha ⟨t.val, by omega⟩ ht
        · rcases hb with hb1 | ⟨hlt, hb2⟩
          · left; intro t h1t h2t; simpa [subcurve_apply] using hb1 ⟨t.val, by omega⟩ h1t h2t
          · right; refine ⟨hlt, fun t h1t h2t ↦ ?_⟩
            simpa [subcurve_apply] using hb2 ⟨t.val, by omega⟩ h1t h2t
        · left; intro t ht
          simpa [subcurve_apply] using hc1 ⟨t.val, by omega⟩ ht (by dsimp; omega)
      · by_cases hs₂_j : s₂ + 1 < j
        · right; left
          rw [discreteFrechet_three_iff (by omega)]
          refine ⟨s₁, s₂, h12, by omega, ?_, ?_, ?_⟩
          · intro t ht; simpa [subcurve_apply] using ha ⟨t.val, by omega⟩ ht
          · rcases hb with hb1 | ⟨hlt, hb2⟩
            · left; intro t h1t h2t; simpa [subcurve_apply] using hb1 ⟨t.val, by omega⟩ h1t h2t
            · right; refine ⟨hlt, fun t h1t h2t ↦ ?_⟩
              simpa [subcurve_apply] using hb2 ⟨t.val, by omega⟩ h1t h2t
          · right; refine ⟨by omega, fun t ht ↦ ?_⟩
            simpa [subcurve_apply] using hc2 ⟨t.val, by omega⟩ ht (by dsimp; omega)
        · right; right
          have hjp : j = p := by omega
          have hs₂_eq : s₂ = p - 1 := by omega
          refine ⟨hjp, ?_⟩
          rw [discreteFrechet_two_two, max_le_iff]
          constructor
          · rcases hb with hb1 | ⟨_, hb2⟩
            · exact hb1 ⟨p - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            · exact hb2 ⟨p - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          · exact hc2 ⟨p, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  · rintro (ha | hb | ⟨hjp, hbc⟩)
    · exact four_of_suffix_three hn P a b c d R hΔ (by omega) ha
    · exact four_of_prefix_three hn P a b c d R hΔ (by omega) hb
    · rw [discreteFrechet_two_two, max_le_iff] at hbc
      rw [discreteFrechet_four_iff hn]
      refine ⟨p - 1, p - 1, p, le_rfl, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · intro t ht; exact dist_le_of_lt_prefixLen P a R (by omega)
      · left; intro t h1t h2t
        have : t = ⟨p - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this]; exact hbc.1
      · right; refine ⟨by omega, fun t h1t h2t ↦ ?_⟩
        have : t = ⟨p, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this]; exact hbc.2
      · left; intro t ht; exact dist_le_of_suffixStart_le P d R (by omega)

/-- **Lemma `caseII`** (Section 4.3, line 972): When `P_⊢(R)` and `P_⊣(R)` overlap (1-indexed
`j ≤ i`, i.e. 0-indexed `j = suffixStart P d R < p = prefixLen P a R`),
`d_dF(P, (a, b, c, d)) ≤ R` holds if and only if at least one of the following holds:
(a) `p < n` and `d_dF(P[p, n - 1], (b, c, d)) ≤ R`,
(b) `0 < j` and `d_dF(P[0, j - 1], (a, b, c)) ≤ R`,
(c1) there is an edge `(P_k, P_{k+1})` with `j - 1 ≤ k ≤ p - 1` (`k + 1 < n`) satisfying
     `d_dF((P_k, P_{k+1}), (b, c)) ≤ R`, OR
(c2) there is a vertex `P_k` with `j ≤ k ≤ p - 1` satisfying `dist (P_k) b ≤ R ∧ dist (P_k) c ≤ R`.
-/
theorem lemma_caseII {X : Type*} [PseudoMetricSpace X] {n : ℕ} (hn : 1 ≤ n)
    (P : Curve X n) (a b c d : X) (R : ℝ)
    (hΔ : max (dist (P ⟨0, by omega⟩) a) (dist (P ⟨n - 1, by omega⟩) d) ≤ R)
    (hjp : suffixStart P d R < prefixLen P a R) :
    let p := prefixLen P a R
    let j := suffixStart P d R
    have hj_lt : j < n := suffixStart_lt P (by omega) d (le_trans (le_max_right _ _) hΔ)
    discreteFrechet P ![a, b, c, d] (by omega) (by omega) ≤ R ↔
      (∃ hp : p < n,
        discreteFrechet (subcurve P p (n - 1) (by omega) (by omega))
          ![b, c, d] (by omega) (by omega) ≤ R) ∨
      (∃ hj : 0 < j,
        discreteFrechet (subcurve P 0 (j - 1) (Nat.zero_le _) (by omega))
          ![a, b, c] (by omega) (by omega) ≤ R) ∨
      (∃ k : ℕ, ∃ hk : k + 1 < n, j - 1 ≤ k ∧ k ≤ p - 1 ∧
        dist (P ⟨k, by omega⟩) b ≤ R ∧ dist (P ⟨k + 1, hk⟩) c ≤ R) ∨
      (∃ k : ℕ, ∃ hk : k < n, j ≤ k ∧ k ≤ p - 1 ∧
        dist (P ⟨k, hk⟩) b ≤ R ∧ dist (P ⟨k, hk⟩) c ≤ R) := by
  dsimp only
  set p := prefixLen P a R
  set j := suffixStart P d R
  have hp_pos : 0 < p := prefixLen_pos P (by omega) a (le_trans (le_max_left _ _) hΔ)
  have hp_le : p ≤ n := prefixLen_le P a R
  have hj_lt : j < n := suffixStart_lt P (by omega) d (le_trans (le_max_right _ _) hΔ)
  constructor
  · intro hle
    rw [discreteFrechet_four_iff hn] at hle
    obtain ⟨s₁, s₂, s₃, h12, h23, hs₃, ha, hb, hc, hd⟩ := hle
    have hs₁_lt_p : s₁ < p := by
      have : s₁ + 1 ≤ p := (le_prefixLen_iff P a R (by omega)).mpr fun t ht ↦ ha t (by omega)
      omega
    have hj_le_s₃1 : j ≤ s₃ + 1 := by
      rcases hd with hd1 | ⟨_, hd2⟩
      · have : j ≤ s₃ := (suffixStart_le_iff P d R (by omega)).mpr fun t ht ↦ hd1 t ht
        omega
      · exact (suffixStart_le_iff P d R (by omega)).mpr fun t ht ↦ hd2 t ht
    by_cases hp_le_s₂ : p ≤ s₂
    · left; refine ⟨by omega, ?_⟩
      rw [discreteFrechet_three_iff (by omega)]
      refine ⟨s₂ - p, s₃ - p, by omega, by omega, ?_, ?_, ?_⟩
      · intro t ht
        rcases hb with hb1 | ⟨_, hb2⟩
        · simpa [subcurve_apply] using hb1 ⟨p + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        · simpa [subcurve_apply] using hb2 ⟨p + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      · rcases hc with hc1 | ⟨hlt, hc2⟩
        · left; intro t h1t h2t
          simpa [subcurve_apply] using hc1 ⟨p + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        · right; refine ⟨by omega, fun t h1t h2t ↦ ?_⟩
          simpa [subcurve_apply] using hc2 ⟨p + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      · rcases hd with hd1 | ⟨hlt, hd2⟩
        · left; intro t ht; simpa [subcurve_apply] using hd1 ⟨p + t.val, by omega⟩ (by dsimp; omega)
        · right; refine ⟨by omega, fun t ht ↦ ?_⟩
          simpa [subcurve_apply] using hd2 ⟨p + t.val, by omega⟩ (by dsimp; omega)
    · have hs₂_lt_p : s₂ < p := by omega
      have hs₂_b : dist (P ⟨s₂, by omega⟩) b ≤ R := by
        rcases hb with hb1 | ⟨_, hb2⟩
        · exact hb1 ⟨s₂, by omega⟩ (by dsimp; omega) le_rfl
        · exact hb2 ⟨s₂, by omega⟩ (by dsimp; omega) le_rfl
      by_cases hs₂_ge_j : j ≤ s₂
      · rcases hc with hc1 | ⟨hltc, hc2⟩
        · right; right; right
          exact ⟨s₂, by omega, hs₂_ge_j, by omega, hs₂_b,
            hc1 ⟨s₂, by omega⟩ le_rfl (by dsimp; omega)⟩
        · right; right; left
          exact ⟨s₂, by omega, by omega, by omega, hs₂_b,
            hc2 ⟨s₂ + 1, by omega⟩ le_rfl (by dsimp; omega)⟩
      · have hj_pos : 0 < j := by omega
        rcases hc with hc1 | ⟨hltc, hc2⟩
        · right; left; refine ⟨hj_pos, ?_⟩
          rw [discreteFrechet_three_iff (by omega)]
          refine ⟨s₁, s₂, h12, by omega, ?_, ?_, ?_⟩
          · intro t ht; simpa [subcurve_apply] using ha ⟨t.val, by omega⟩ ht
          · rcases hb with hb1 | ⟨hlt, hb2⟩
            · left; intro t h1t h2t; simpa [subcurve_apply] using hb1 ⟨t.val, by omega⟩ h1t h2t
            · right; refine ⟨hlt, fun t h1t h2t ↦ ?_⟩
              simpa [subcurve_apply] using hb2 ⟨t.val, by omega⟩ h1t h2t
          · left; intro t ht
            simpa [subcurve_apply] using hc1 ⟨t.val, by omega⟩ ht (by dsimp; omega)
        · by_cases hs₂_j1 : s₂ + 1 < j
          · right; left; refine ⟨hj_pos, ?_⟩
            rw [discreteFrechet_three_iff (by omega)]
            refine ⟨s₁, s₂, h12, by omega, ?_, ?_, ?_⟩
            · intro t ht; simpa [subcurve_apply] using ha ⟨t.val, by omega⟩ ht
            · rcases hb with hb1 | ⟨hlt, hb2⟩
              · left; intro t h1t h2t; simpa [subcurve_apply] using hb1 ⟨t.val, by omega⟩ h1t h2t
              · right; refine ⟨hlt, fun t h1t h2t ↦ ?_⟩
                simpa [subcurve_apply] using hb2 ⟨t.val, by omega⟩ h1t h2t
            · right; refine ⟨by omega, fun t ht ↦ ?_⟩
              simpa [subcurve_apply] using hc2 ⟨t.val, by omega⟩ ht (by dsimp; omega)
          · right; right; left
            exact ⟨s₂, by omega, by omega, by omega, hs₂_b,
              hc2 ⟨s₂ + 1, by omega⟩ le_rfl (by dsimp; omega)⟩
  · rintro (⟨hp, ha⟩ | ⟨hj, hb⟩ | ⟨k, hk1, hjk, hkp, hkb, hkc⟩ | ⟨k, hk, hjk, hkp, hkb, hkc⟩)
    · exact four_of_suffix_three hn P a b c d R hΔ hp ha
    · exact four_of_prefix_three hn P a b c d R hΔ hj hb
    · rw [discreteFrechet_four_iff hn]
      refine ⟨k, k, k + 1, le_rfl, by omega, hk1, ?_, ?_, ?_, ?_⟩
      · intro t ht; exact dist_le_of_lt_prefixLen P a R (by omega)
      · left; intro t h1t h2t
        have : t = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this]; exact hkb
      · right; refine ⟨by omega, fun t h1t h2t ↦ ?_⟩
        have : t = ⟨k + 1, hk1⟩ := Fin.ext (by dsimp; omega)
        rw [this]; exact hkc
      · left; intro t ht; exact dist_le_of_suffixStart_le P d R (by omega)
    · rw [discreteFrechet_four_iff hn]
      refine ⟨k, k, k, le_rfl, le_rfl, hk, ?_, ?_, ?_, ?_⟩
      · intro t ht; exact dist_le_of_lt_prefixLen P a R (by omega)
      · left; intro t h1t h2t
        have : t = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        rw [this]; exact hkb
      · left; intro t h1t h2t
        have : t = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        rw [this]; exact hkc
      · left; intro t ht; exact dist_le_of_suffixStart_le P d R (by omega)

/-! ### Section 2: Concrete `k = 4` Data Structure, Algorithm `alg:dec-4`, and `thm:oracle-4` -/

/-- Complete `k = 4` curve discrete Fréchet distance oracle combining `CurveOracle3` (`\Tfvd`,
`\Tvd`), `SubcurveEdgeOracle` (`\Tds`, present when `n ≥ 2`), and `AnnulusOracle` (`\Tannu`). -/
structure CurveOracle4 {n : ℕ} (P : Curve Point2 n) where
  /-- Embedded `k = 3` oracle (`\Tfvd` and `\Tvd`) for prefix/suffix and 3-vertex subqueries. -/
  oracle3 : CurveOracle3 P
  /-- Subcurve edge/vertex range oracle `\Tds` (present whenever `n ≥ 2`). -/
  subEdge : Option (SubcurveEdgeOracle P)
  /-- Planar annulus reporting oracle `\Tannu` over the vertices of `P`. -/
  annulus : AnnulusOracle P

/-- Total DAG node count of a `CurveOracle4`. -/
def CurveOracle4.space {n : ℕ} {P : Curve Point2 n} (O : CurveOracle4 P) : ℕ :=
  O.oracle3.space + (match O.subEdge with | some T => T.space | none => 0) + O.annulus.space

private noncomputable def decide4Body {n : ℕ} {P : Curve Point2 n} (O : CurveOracle4 P)
    (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a b c d : Point2) (R : ℝ)
    (p j s1 s2 : ℕ) : Bool × ℕ :=
  let m := qr - ql + 1
  let (okA, sA) :=
    if hp : p < m then O.oracle3.decide3 (ql + p) qr (by omega) hqr b c d R
    else (false, 1)
  let (okB, sB) :=
    if hj : 0 < j ∧ j ≤ m then O.oracle3.decide3 ql (ql + j - 1) (by omega) (by omega) a b c R
    else (false, 1)
  if okA || okB then
    (true, s1 + s2 + sA + sB + 4)
  else if p ≤ j then
    let okC := decide (j = p ∧
      dist (P ⟨ql + min (p - 1) (m - 1), by omega⟩) b ≤ R ∧
      dist (P ⟨ql + min p (m - 1), by omega⟩) c ≤ R)
    (okC, s1 + s2 + sA + sB + 6)
  else
    let (okT, sT) := match O.subEdge with
      | some T => T.query (ql + j) (ql + (p - 1)) b c R
      | none => (false, 1)
    let ok1 := decide (0 < j ∧
      dist (P ⟨ql + min (j - 1) (m - 1), by omega⟩) b ≤ R ∧
      dist (P ⟨ql + min j (m - 1), by omega⟩) c ≤ R)
    let ok2 := decide (p < m ∧
      dist (P ⟨ql + min (p - 1) (m - 1), by omega⟩) b ≤ R ∧
      dist (P ⟨ql + min p (m - 1), by omega⟩) c ≤ R)
    let ok3 := decide (
      dist (P ⟨ql + min (p - 1) (m - 1), by omega⟩) b ≤ R ∧
      dist (P ⟨ql + min (p - 1) (m - 1), by omega⟩) c ≤ R)
    (okT || ok1 || ok2 || ok3, s1 + s2 + sA + sB + sT + 10)

/-- **Algorithm `alg:dec-4`** (Section 4.3, lines 990–1019): `O*(√n)` subcurve feasibility
decision algorithm for `k = 4` queries `Q = (a, b, c, d)` on any query subcurve `P[ql, qr]`. -/
noncomputable def CurveOracle4.decide4 {n : ℕ} {P : Curve Point2 n} (O : CurveOracle4 P)
    (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a b c d : Point2) (R : ℝ) : Bool × ℕ :=
  if max (dist (P ⟨ql, by omega⟩) a) (dist (P ⟨qr, hqr⟩) d) ≤ R then
    let r1 := O.oracle3.fvd.queryPrefixLen ql qr a R
    let r2 := O.oracle3.fvd.querySuffixStart ql qr d R
    decide4Body O ql qr hqlr hqr a b c d R r1.1 r2.1 r1.2 r2.2
  else
    (false, 2)

/-- The `4 * n` critical distance universe `{(P_i, Q_t) | i : Fin n, t : Fin 4}` for `k = 4`. -/
@[expose] noncomputable def candDist4 {n : ℕ} (P : Curve Point2 n) (a b c d : Point2)
    (idx : Fin (4 * n)) : ℝ :=
  dist (P ⟨idx.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩)
    ((![a, b, c, d] : Curve Point2 4) ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩)

/-- **Randomized Interpolating Search Query for `k = 4`** (Section 4.3, lines 1021–1035):
Given a random sample `σ : Fin s → Fin (4 * n)` (with `s = Nat.sqrt n + 1`), brackets `d*` via
`Cslib.Query.lowerBoundQ` + `decide4`, extracts all open-bracket candidates using 4 annulus queries
on `O.annulus`, and binary-searches them to return exact `d_dF(P[ql, qr], (a, b, c, d))`
deterministically for EVERY `σ`, together with the exact total comparison count. -/
noncomputable def CurveOracle4.queryFrechet4 {n s : ℕ} {P : Curve Point2 n} (O : CurveOracle4 P)
    (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a b c d : Point2)
    (σ : Fin s → Fin (4 * n)) : ℝ × ℕ :=
  let dec (R : ℝ) : Bool := (O.decide4 ql qr hqlr hqr a b c d R).1
  let decCost (R : ℝ) : ℕ := (O.decide4 ql qr hqlr hqr a b c d R).2 + 1
  let sampleVals : List ℝ := (List.finRange s).map fun i ↦ candDist4 P a b c d (σ i)
  let s1 := sortReals sampleVals
  let t1 (m : ℕ) : Bool := if h : m < s1.length then !(dec (s1[m]'h)) else false
  let q1 := Cslib.Query.lowerBoundQ 0 s1.length
  let o1 : {ι : Type} → Cslib.Query.ProbeQuery ι → ι := Cslib.Query.ProbeQuery.oracleOf t1
  let w1 : {ι : Type} → Cslib.Query.ProbeQuery ι → ℕ := fun {_} op ↦ match op with
    | .probe m => if h : m < s1.length then decCost (s1[m]'h) else 1
  let (R₁, R₂, _) := bracketFromSample dec sampleVals
  let qa := O.annulus.queryOpen a R₁ R₂
  let qb := O.annulus.queryOpen b R₁ R₂
  let qc := O.annulus.queryOpen c R₁ R₂
  let qd := O.annulus.queryOpen d R₁ R₂
  let openVals : List ℝ :=
    qa.1.map (fun i ↦ dist (P i) a) ++ qb.1.map (fun i ↦ dist (P i) b) ++
    qc.1.map (fun i ↦ dist (P i) c) ++ qd.1.map (fun i ↦ dist (P i) d)
  let candVals : List ℝ := match R₂ with | some r₂ => r₂ :: openVals | none => openVals
  let s2 := sortReals candVals
  let t2 (m : ℕ) : Bool := if h : m < s2.length then !(dec (s2[m]'h)) else false
  let q2 := Cslib.Query.lowerBoundQ 0 s2.length
  let o2 : {ι : Type} → Cslib.Query.ProbeQuery ι → ι := Cslib.Query.ProbeQuery.oracleOf t2
  let w2 : {ι : Type} → Cslib.Query.ProbeQuery ι → ℕ := fun {_} op ↦ match op with
    | .probe m => if h : m < s2.length then decCost (s2[m]'h) else 1
  let res := matousekSearch dec sampleVals fun r1 r2 ↦
    (O.annulus.queryOpen a r1 r2).1.map (fun i ↦ dist (P i) a) ++
    (O.annulus.queryOpen b r1 r2).1.map (fun i ↦ dist (P i) b) ++
    (O.annulus.queryOpen c r1 r2).1.map (fun i ↦ dist (P i) c) ++
    (O.annulus.queryOpen d r1 r2).1.map (fun i ↦ dist (P i) d)
  (res.1, q1.cost o1 w1 + qa.2 + qb.2 + qc.2 + qd.2 + q2.cost o2 w2 + openVals.length)

private lemma nat_log_le_real_log4 (m : ℕ) : (Nat.log 2 m : ℝ) ≤ 2 * Real.log ((m : ℝ) + 2) := by
  by_cases hm : m = 0
  · subst hm; simp only [Nat.log_zero_right, Nat.cast_zero, zero_add]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  · have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) + 2 := by
      have : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hm
      linarith
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 m) hpow
    rw [Real.log_pow] at hlog
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    nlinarith

private lemma real_log_ge_one4 {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
  have h3 : Real.exp 1 ≤ (n : ℝ) + 2 := by
    have := Real.exp_one_lt_d9
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have := Real.log_le_log (Real.exp_pos 1) h3
  rwa [Real.log_exp] at this

private lemma real_log_four_n_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (4 * (n : ℝ) + 4) ≤ 4 * Real.log ((n : ℝ) + 2) := by
  have hL : (1 : ℝ) ≤ Real.log ((n : ℝ) + 2) := real_log_ge_one4 hn
  have hle : 4 * (n : ℝ) + 4 ≤ 4 * ((n : ℝ) + 2) := by linarith
  have h1 := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by norm_num) (by positivity)] at h1
  have hlog4 : Real.log 4 ≤ 3 := by
    have he : (4 : ℝ) ≤ Real.exp 3 := by
      have h1e : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have h2e : (7 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
      have h3e : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h3e]; nlinarith
    have := Real.log_le_log (by norm_num) he
    rwa [Real.log_exp] at this
  linarith

private lemma nat_log_3n4_le {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 (3 * n + 4) : ℝ) ≤ 8 * Real.log ((n : ℝ) + 2) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hlog7 : Nat.log 2 7 = 2 := by decide
    have hL := real_log_ge_one4 hn
    norm_num [hlog7] at hL ⊢; linarith
  · have h1 := nat_log_le_real_log4 (3 * n + 4)
    have h2 : Real.log (((3 * n + 4 : ℕ) : ℝ) + 2) ≤ Real.log (4 * (n : ℝ) + 4) := by
      apply Real.log_le_log (by positivity)
      push_cast
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      linarith
    have h3 := real_log_four_n_le hn
    linarith

private lemma discreteFrechet_congr_left {m₁ m₂ k : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hk : 0 < k) (P₁ : Curve Point2 m₁) (P₂ : Curve Point2 m₂) (Q : Curve Point2 k)
    (heq : m₁ = m₂)
    (hpt : ∀ (i : ℕ) (h₁ : i < m₁) (h₂ : i < m₂), P₁ ⟨i, h₁⟩ = P₂ ⟨i, h₂⟩) :
    discreteFrechet P₁ Q hm₁ hk = discreteFrechet P₂ Q hm₂ hk := by
  subst heq
  have hP : P₁ = P₂ := funext fun ⟨i, hi⟩ ↦ hpt i hi hi
  subst hP; rfl

private lemma avg_le_of_pointwise_four {α : Type*} [Fintype α] [Nonempty α]
    (f g : α → ℝ) (A B : ℝ) (h : ∀ x, f x ≤ A + B * g x) :
    (∑ x : α, f x) / ((Fintype.card α : ℕ) : ℝ) ≤
      A + B * ((∑ x : α, g x) / ((Fintype.card α : ℕ) : ℝ)) := by
  have hc : (0 : ℝ) < ((Fintype.card α : ℕ) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := α)
  rw [div_le_iff₀ hc]
  have hsum : ∑ x : α, f x ≤ ∑ x : α, (A + B * g x) :=
    Finset.sum_le_sum (s := Finset.univ) fun x _ ↦ h x
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum
  have hmul : (A + B * ((∑ x : α, g x) / ((Fintype.card α : ℕ) : ℝ))) *
      ((Fintype.card α : ℕ) : ℝ) =
      ((Fintype.card α : ℕ) : ℝ) * A + B * ∑ x : α, g x := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hc.ne', mul_comm A]
  linarith only [hsum, hmul]

private lemma decide4_spec {n : ℕ} (hn : 1 ≤ n) (P : Curve Point2 n)
    (Tf : FvdTree P) (Tv : VdTree P) (optSub : Option (SubcurveEdgeOracle P))
    (Tann : AnnulusOracle P)
    (hopt_q : ∀ (a' b' : ℕ), a' ≤ b' → b' < n → ∀ (b c : Point2) (R : ℝ),
      ((match optSub with | some T => T.query a' b' b c R | none => (false, 1)).1 = true ↔
        ∃ k : ℕ, a' ≤ k ∧ k < b' ∧ ∃ hk1 : k + 1 < n,
          dist (P ⟨k, by omega⟩) b ≤ R ∧
            (dist (P ⟨k, by omega⟩) c ≤ R ∨ dist (P ⟨k + 1, hk1⟩) c ≤ R)) ∧
      ((match optSub with | some T => T.query a' b' b c R | none => (false, 1)).2 : ℝ) ≤
        9000000 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 4 + 10)
    (hpref : ∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a : Point2) (r : ℝ),
      have sub := subcurve P ql qr hqlr hqr
      (Tf.queryPrefixLen ql qr a r).1 = prefixLen sub a r ∧
      (Tf.queryPrefixLen ql qr a r).2 ≤ 90 * (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2))
    (hsuff : ∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (b : Point2) (r : ℝ),
      have sub := subcurve P ql qr hqlr hqr
      (Tf.querySuffixStart ql qr b r).1 = suffixStart sub b r ∧
      (Tf.querySuffixStart ql qr b r).2 ≤ 90 * (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2))
    (hdec3 : ∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a b c : Point2) (d : ℝ),
      ((({ fvd := Tf, vd := Tv } : CurveOracle3 P).decide3 ql qr hqlr hqr a b c d).1 = true ↔
        discreteFrechet (subcurve P ql qr hqlr hqr) ![a, b, c] (by omega) (by omega) ≤ d) ∧
      (({ fvd := Tf, vd := Tv } : CurveOracle3 P).decide3 ql qr hqlr hqr a b c d).2 ≤
        250 * (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2))
    (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a b c d : Point2) (R : ℝ) :
    let O : CurveOracle4 P := ⟨⟨Tf, Tv⟩, optSub, Tann⟩
    ((O.decide4 ql qr hqlr hqr a b c d R).1 = true ↔
      discreteFrechet (subcurve P ql qr hqlr hqr) ![a, b, c, d] (by omega) (by omega) ≤ R) ∧
    ((O.decide4 ql qr hqlr hqr a b c d R).2 : ℝ) ≤
      10000000 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 4 + 2000 := by
  classical
  let O3 : CurveOracle3 P := ⟨Tf, Tv⟩
  let O : CurveOracle4 P := ⟨O3, optSub, Tann⟩
  set L := Real.log ((n : ℝ) + 2)
  have hL_ge : (1 : ℝ) ≤ L := real_log_ge_one4 hn
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hn
  have hlog23 : Nat.log 2 (2 * n + 4) ≤ Nat.log 2 (3 * n + 4) := Nat.log_mono_right (by omega)
  have hlogn_le : ((Nat.log 2 n + 2 : ℕ) : ℝ) ≤ 4 * L := by
    push_cast; linarith [nat_log_le_real_log4 n]
  have hlog3n_le : ((Nat.log 2 (3 * n + 4) + 2 : ℕ) : ℝ) ≤ 10 * L := by
    push_cast; linarith [nat_log_3n4_le hn]
  let m := qr - ql + 1
  let sub := subcurve P ql qr hqlr hqr
  have hΔ_sub : max (dist (P ⟨ql, by omega⟩) a) (dist (P ⟨qr, hqr⟩) d) =
      max (dist (sub ⟨0, by omega⟩) a) (dist (sub ⟨qr - ql, by omega⟩) d) := by
    simp only [sub, subcurve_apply]
    simp only [Nat.add_zero]
    congr 2; congr 1; exact Fin.ext (show qr = ql + (qr - ql) by omega)
  have hlog_prod : ((Nat.log 2 n + 2 : ℕ) : ℝ) * ((Nat.log 2 (3 * n + 4) + 2 : ℕ) : ℝ) ≤
      40 * L ^ 2 := by
    have hnn : (0 : ℝ) ≤ ((Nat.log 2 n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hnn2 : (0 : ℝ) ≤ ((Nat.log 2 (3 * n + 4) + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hlogn_le, hlog3n_le, hnn, hnn2, hL_ge]
  have hL2_le_sqL4 : L ^ 2 ≤ Real.sqrt (n : ℝ) * L ^ 4 := by
    have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL_ge
    have hL4 : L ^ 2 ≤ L ^ 4 := by nlinarith only [hL2, show L ^ 4 = (L ^ 2) ^ 2 by ring]
    nlinarith only [hL2, hL4, hsqrt_ge]
  have hpos_sq : 0 ≤ Real.sqrt (n : ℝ) * L ^ 4 := by positivity
  dsimp only [CurveOracle4.decide4, O]
  by_cases hΔ : max (dist (P ⟨ql, by omega⟩) a) (dist (P ⟨qr, hqr⟩) d) ≤ R
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hΔ h]
    have hp_spec := hpref ql qr hqlr hqr a R
    have hs_spec := hsuff ql qr hqlr hqr d R
    set p := prefixLen sub a R
    set j := suffixStart sub d R
    have hΔ' : max (dist (sub ⟨0, by omega⟩) a) (dist (sub ⟨qr - ql, by omega⟩) d) ≤ R := by
      rw [← hΔ_sub]; exact hΔ
    have hp_pos : 0 < p := prefixLen_pos sub (by omega) a (le_trans (le_max_left _ _) hΔ')
    have hp_le : p ≤ m := prefixLen_le sub a R
    have hj_lt : j < m := suffixStart_lt sub (by omega) d (le_trans (le_max_right _ _) hΔ')
    have heq_suf : ∀ (hp : p < m),
        discreteFrechet (subcurve sub p (m - 1) (by omega) (by omega))
          ![b, c, d] (by omega) (by omega) =
        discreteFrechet (subcurve P (ql + p) qr (by omega) hqr)
          ![b, c, d] (by omega) (by omega) := fun hp ↦
      discreteFrechet_congr_left (by omega) (by omega) (by omega) _ _ _ (by omega)
        (fun i _ _ ↦ by simp only [sub, subcurve_apply]; congr 1; exact Fin.ext (by dsimp; omega))
    have heq_pre : ∀ (hj : 0 < j),
        discreteFrechet (subcurve sub 0 (j - 1) (Nat.zero_le _) (by omega))
          ![a, b, c] (by omega) (by omega) =
        discreteFrechet (subcurve P ql (ql + j - 1) (by omega) (by omega))
          ![a, b, c] (by omega) (by omega) := fun hj ↦
      discreteFrechet_congr_left (by omega) (by omega) (by omega) _ _ _ (by omega)
        (fun i _ _ ↦ by simp only [sub, subcurve_apply]; congr 1; exact Fin.ext (by dsimp; omega))
    rw [show (O3.fvd.queryPrefixLen ql qr a R).1 = p from hp_spec.1,
        show (O3.fvd.querySuffixStart ql qr d R).1 = j from hs_spec.1]
    dsimp only [decide4Body]
    set resA := if hp : p < m then O3.decide3 (ql + p) qr (by omega) hqr b c d R else (false, 1)
    set resB := if hj : 0 < j ∧
      j ≤ m then O3.decide3 ql (ql + j - 1) (by omega) (by omega) a b c R
      else (false, 1)
    have hresA_iff : resA.1 = true ↔ ∃ hp : p < m,
        discreteFrechet (subcurve sub p (m - 1) (by omega) (by omega))
          ![b, c, d] (by omega) (by omega) ≤ R := by
      dsimp only [resA]
      split_ifs with hp
      · have h3 := (hdec3 (ql + p) qr (by omega) hqr b c d R).1
        exact ⟨fun h ↦ ⟨hp, (heq_suf hp).symm ▸ h3.mp h⟩,
          fun ⟨_, h⟩ ↦ h3.mpr ((heq_suf hp) ▸ h)⟩
      · simp [hp]
    have hresB_iff : resB.1 = true ↔ ∃ hj : 0 < j,
        discreteFrechet (subcurve sub 0 (j - 1) (Nat.zero_le _) (by omega))
          ![a, b, c] (by omega) (by omega) ≤ R := by
      dsimp only [resB]
      split_ifs with hj
      · have h3 := (hdec3 ql (ql + j - 1) (by omega) (by omega) a b c R).1
        exact ⟨fun h ↦ ⟨hj.1, (heq_pre hj.1).symm ▸ h3.mp h⟩,
          fun ⟨_, h⟩ ↦ h3.mpr ((heq_pre hj.1) ▸ h)⟩
      · simp only [false_iff]; rintro ⟨hj0, _⟩; exact hj ⟨hj0, by omega⟩
    have h1_le_prod : 1 ≤ (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2) :=
      Nat.mul_pos (by omega) (by omega)
    have h1_le_250 : 1 ≤ 250 * (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2) := by
      rw [Nat.mul_assoc]; exact le_trans (by decide : 1 ≤
        250 * 1) (Nat.mul_le_mul_left 250 h1_le_prod)
    have hstepA : resA.2 ≤ 250 * (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2) := by
      dsimp only [resA]; split_ifs with hp
      · exact (hdec3 (ql + p) qr (by omega) hqr b c d R).2
      · exact h1_le_250
    have hstepB : resB.2 ≤ 250 * (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2) := by
      dsimp only [resB]; split_ifs with hj
      · exact (hdec3 ql (ql + j - 1) (by omega) (by omega) a b c R).2
      · exact h1_le_250
    have hbase_steps : (((Tf.queryPrefixLen ql qr a R).2 + (Tf.querySuffixStart ql qr d R).2 +
        resA.2 + resB.2 + 10 : ℕ) : ℝ) ≤ 30000 * L ^ 2 + 10 := by
      have h1 : (Tf.queryPrefixLen ql qr a R).2 ≤
          90 * (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2) :=
        hp_spec.2.trans (Nat.mul_le_mul_left _ (by omega))
      have h2 : (Tf.querySuffixStart ql qr d R).2 ≤
          90 * (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2) :=
        hs_spec.2.trans (Nat.mul_le_mul_left _ (by omega))
      have hsum : (Tf.queryPrefixLen ql qr a R).2 + (Tf.querySuffixStart ql qr d R).2 +
          resA.2 + resB.2 ≤ 680 * ((Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2)) := by
        rw [Nat.mul_assoc] at h1 h2 hstepA hstepB; omega
      have hsumR : (((Tf.queryPrefixLen ql qr a R).2 + (Tf.querySuffixStart ql qr d R).2 +
          resA.2 + resB.2 : ℕ) : ℝ) ≤
          680 * (((Nat.log 2 n + 2 : ℕ) : ℝ) * ((Nat.log 2 (3 * n + 4) + 2 : ℕ) : ℝ)) := by
        exact_mod_cast hsum
      have h680 : 680 * (((Nat.log 2 n + 2 : ℕ) : ℝ) * ((Nat.log 2 (3 * n + 4) + 2 : ℕ) : ℝ)) ≤
          27200 * L ^ 2 := by linarith only [hlog_prod]
      have hL2_nn : 0 ≤ L ^ 2 := by positivity
      have hsplit : (((Tf.queryPrefixLen ql qr a R).2 + (Tf.querySuffixStart ql qr d R).2 +
          resA.2 + resB.2 + 10 : ℕ) : ℝ) =
          (((Tf.queryPrefixLen ql qr a R).2 + (Tf.querySuffixStart ql qr d R).2 +
          resA.2 + resB.2 : ℕ) : ℝ) + 10 := by
        rw [Nat.cast_add]; norm_num
      linarith only [hsplit, hsumR, h680, hL2_nn]
    by_cases hAB : (resA.1 || resB.1) = true
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hAB h]
      constructor
      · simp only [true_iff]
        rcases Bool.or_eq_true_iff.mp hAB with hA | hB
        · obtain ⟨hp, ha⟩ := hresA_iff.mp hA
          exact four_of_suffix_three (by omega) sub a b c d R (hΔ_sub ▸ hΔ) hp ha
        · obtain ⟨hj, hb⟩ := hresB_iff.mp hB
          exact four_of_prefix_three (by omega) sub a b c d R (hΔ_sub ▸ hΔ) hj hb
      · push_cast at hbase_steps ⊢; linarith only [hbase_steps, hL2_le_sqL4, hpos_sq]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hAB]
      have hnotA : ¬ ∃ hp : p < m,
          discreteFrechet (subcurve sub p (m - 1) (by omega) (by omega))
            ![b, c, d] (by omega) (by omega) ≤ R := fun h ↦
        hAB (Bool.or_eq_true_iff.mpr (Or.inl (hresA_iff.mpr h)))
      have hnotB : ¬ ∃ hj : 0 < j,
          discreteFrechet (subcurve sub 0 (j - 1) (Nat.zero_le _) (by omega))
            ![a, b, c] (by omega) (by omega) ≤ R := fun h ↦
        hAB (Bool.or_eq_true_iff.mpr (Or.inr (hresB_iff.mpr h)))
      split_ifs with hpj
      · constructor
        · have hCI := lemma_caseI (by omega) sub a b c d R (hΔ_sub ▸ hΔ) hpj
          dsimp only at hCI; rw [hCI]
          simp only [decide_eq_true_eq]
          have hnotA' : ¬ discreteFrechet (subcurve sub p (m - 1) (by omega) (by omega))
              ![b, c, d] (by omega) (by omega) ≤ R := fun h ↦ hnotA ⟨by omega, h⟩
          have hnotB' : ¬ discreteFrechet (subcurve sub 0 (j - 1) (Nat.zero_le _) (by omega))
              ![a, b, c] (by omega) (by omega) ≤ R := fun h ↦ hnotB ⟨by omega, h⟩
          have hp_lt : p < m := by omega
          have hmin_eq : min p (m - 1) = p := by omega
          have hmin_p1 : min (p - 1) (m - 1) = p - 1 := by omega
          dsimp only [p, j, m] at hnotA' hnotB' hmin_eq hmin_p1 ⊢
          simp only [hnotA', hnotB', false_or, discreteFrechet_two_two, max_le_iff,
            hmin_eq, hmin_p1, sub, subcurve_apply]
        · push_cast at hbase_steps ⊢; linarith only [hbase_steps, hL2_le_sqL4, hpos_sq]
      · have hjp : j < p := by omega
        have hT := hopt_q (ql + j) (ql + (p - 1)) (by omega) (by omega) b c R
        set resT := match optSub with
          | some T => T.query (ql + j) (ql + (p - 1)) b c R | none => (false, 1)
        have hmin_p1 : min (p - 1) (qr - ql + 1 - 1) = p - 1 := by omega
        have hmin_j1 : min (j - 1) (qr - ql + 1 - 1) = j - 1 := by omega
        constructor
        · have hCII := lemma_caseII (by omega) sub a b c d R (hΔ_sub ▸ hΔ) hjp
          dsimp only at hCII; rw [hCII]
          dsimp only [p, j, m] at hnotA hnotB
          simp only [hnotA, hnotB, false_or, Bool.or_eq_true, decide_eq_true_eq,
            hmin_p1, hmin_j1]
          rw [hT.1]
          constructor
          · rintro (((⟨k, hk1, hk2, hk1n, hkb, hkc⟩ | ⟨hj0, h1b, h1c⟩) | ⟨hpm, h2b, h2c⟩) |
              ⟨h3b, h3c⟩)
            · rcases hkc with hc0 | hc1
              · right; refine ⟨k - ql, by omega, by omega, by omega, ?_, ?_⟩
                · have heq : ql + (k - ql) = k := by omega
                  simpa [sub, subcurve_apply, heq] using hkb
                · have heq : ql + (k - ql) = k := by omega
                  simpa [sub, subcurve_apply, heq] using hc0
              · left; refine ⟨k - ql, by omega, by omega, by omega, ?_, ?_⟩
                · have heq : ql + (k - ql) = k := by omega
                  simpa [sub, subcurve_apply, heq] using hkb
                · have heq : ql + (k - ql + 1) = k + 1 := by omega
                  simpa [sub, subcurve_apply, heq] using hc1
            · left; refine ⟨j - 1, by omega, le_rfl, by omega, ?_, ?_⟩
              · simpa [sub, subcurve_apply] using h1b
              · have hminj : min j (qr - ql + 1 - 1) = j := by omega
                convert h1c using 2
                simp only [sub, subcurve_apply]
                exact congrArg P (Fin.ext (by dsimp; omega))
            · left; refine ⟨p - 1, by omega, by omega, le_rfl, ?_, ?_⟩
              · simpa [sub, subcurve_apply] using h2b
              · have hminp : min p (qr - ql + 1 - 1) = p := by omega
                convert h2c using 2
                simp only [sub, subcurve_apply]
                exact congrArg P (Fin.ext (by dsimp; omega))
            · right; refine ⟨p - 1, by omega, by omega, le_rfl, ?_, ?_⟩
              · simpa [sub, subcurve_apply] using h3b
              · simpa [sub, subcurve_apply] using h3c
          · rintro (⟨k, hk1, hjk, hkp, hkb, hkc⟩ | ⟨k, hk, hjk, hkp, hkb, hkc⟩)
            · change j - 1 ≤ k at hjk; change k ≤ p - 1 at hkp
              by_cases hkj : k < j
              · left; left; right
                have hj0 : 0 < j := by omega
                have hkeq : k = j - 1 := by omega
                subst hkeq
                have hminj : min j (qr - ql + 1 - 1) = j := by omega
                refine ⟨hj0, by simpa [sub, subcurve_apply] using hkb, ?_⟩
                convert hkc using 2
                simp only [sub, subcurve_apply]
                exact congrArg P (Fin.ext (by dsimp; omega))
              · by_cases hkp' : k = p - 1
                · left; right
                  subst hkp'
                  have hpm : p < m := by omega
                  have hminp : min p (qr - ql + 1 - 1) = p := by omega
                  refine ⟨hpm, by simpa [sub, subcurve_apply] using hkb, ?_⟩
                  convert hkc using 2
                  simp only [sub, subcurve_apply]
                  exact congrArg P (Fin.ext (by dsimp; omega))
                · left; left; left
                  have hklp : k < p - 1 := Nat.lt_of_le_of_ne hkp hkp'
                  have hqlk1 : ql + k + 1 < n := by
                    have h1 : k + 1 ≤ qr - ql := Nat.lt_succ_iff.mp hk1
                    have h2 : ql + (k + 1) ≤ qr := by
                      rw [← Nat.add_sub_of_le hqlr]; exact Nat.add_le_add_left h1 ql
                    exact Nat.lt_of_le_of_lt h2 hqr
                  refine ⟨ql + k, Nat.add_le_add_left (Nat.le_of_not_lt hkj) ql,
                    Nat.add_lt_add_left hklp ql, hqlk1, ?_, Or.inr ?_⟩
                  · simpa [sub, subcurve_apply] using hkb
                  · have heq : ql + (k + 1) = ql + k + 1 := by omega
                    simpa [sub, subcurve_apply, heq] using hkc
            · change j ≤ k at hjk; change k ≤ p - 1 at hkp
              by_cases hkp' : k = p - 1
              · right; subst hkp'
                exact ⟨by simpa [sub, subcurve_apply] using hkb,
                  by simpa [sub, subcurve_apply] using hkc⟩
              · left; left; left
                have hklp : k < p - 1 := Nat.lt_of_le_of_ne hkp hkp'
                have hqlk1 : ql + k + 1 < n := by
                  have h1 : k + 1 ≤ qr - ql :=
                    le_trans hklp (Nat.sub_le_sub_right hp_le 1)
                  have h2 : ql + (k + 1) ≤ qr := by
                    rw [← Nat.add_sub_of_le hqlr]; exact Nat.add_le_add_left h1 ql
                  exact Nat.lt_of_le_of_lt h2 hqr
                refine ⟨ql + k, Nat.add_le_add_left hjk ql,
                  Nat.add_lt_add_left hklp ql, hqlk1, ?_, Or.inl ?_⟩
                · simpa [sub, subcurve_apply] using hkb
                · simpa [sub, subcurve_apply] using hkc
        · have hTs : (resT.2 : ℝ) ≤ 9000000 * Real.sqrt (n : ℝ) * L ^ 4 + 10 := hT.2
          push_cast at hbase_steps ⊢; linarith only [hbase_steps, hTs, hL2_le_sqL4, hpos_sq]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hΔ]
    constructor
    · simp only [Bool.false_eq_true, false_iff, not_le]
      have h1 := max_endpoints_le_discreteFrechet sub ![a, b, c, d] (by omega) (by omega)
      have h2 : max (dist (sub ⟨0, by omega⟩) a) (dist (sub ⟨qr - ql, by omega⟩) d) ≤
          discreteFrechet sub ![a, b, c, d] (by omega) (by omega) := by
        simpa [Nat.add_sub_cancel] using h1
      rw [← hΔ_sub] at h2
      exact lt_of_lt_of_le (lt_of_not_ge hΔ) h2
    · push_cast; linarith only [hpos_sq]

/-- **Theorem `thm:oracle-4`** (Section 4.3, line 1038): Given any planar curve `P` of length
`n ≥ 1`, there exists a concrete `CurveOracle4` of size `O*(n)` (`≤ O(n log² n)`) supporting:
1. `O*(√n)` worst-case subcurve `k = 4` feasibility testing (`decide4`, Algorithm `alg:dec-4`),
2. Exact deterministic `d_dF(P[ql, qr], (a, b, c, d))` computation for EVERY random sample
   `σ : Fin (√n + 1) → Fin (4 * n)` and EVERY query subcurve `P[ql, qr]` (including full `P`),
3. `O*(√n)` expected query comparisons (`≤ C * √n * log⁵(n + 2)`) averaged over uniform `σ`. -/
theorem thm_oracle_4 {n : ℕ} (hn : 1 ≤ n) (P : Curve Point2 n) :
    ∃ O : CurveOracle4 P,
      O.space ≤ 5400 * (Nat.log 2 n + 2) ^ 2 * n + 4000 ∧
      (∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a b c d : Point2) (R : ℝ),
        ((O.decide4 ql qr hqlr hqr a b c d R).1 = true ↔
          discreteFrechet (subcurve P ql qr hqlr hqr) ![a, b, c, d] (by omega) (by omega) ≤ R) ∧
        ((O.decide4 ql qr hqlr hqr a b c d R).2 : ℝ) ≤
          10000000 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 4 + 2000) ∧
      (∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a b c d : Point2),
        let s := Nat.sqrt n + 1
        (∀ σ : Fin s → Fin (4 * n),
          (O.queryFrechet4 ql qr hqlr hqr a b c d σ).1 =
            discreteFrechet (subcurve P ql qr hqlr hqr) ![a, b, c, d] (by omega) (by omega)) ∧
        (∑ σ : Fin s → Fin (4 * n),
            ((O.queryFrechet4 ql qr hqlr hqr a b c d σ).2 : ℝ)) /
            ((Fintype.card (Fin s → Fin (4 * n)) : ℕ) : ℝ) ≤
          300000000 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 5 + 3000000) := by
  classical
  obtain ⟨Tf, hspf, hmax, hpref, hsuff, _⟩ := exists_fvdTree hn P
  obtain ⟨Tv, hspv, hmin⟩ := exists_vdTree hn P
  obtain ⟨Tann, hsp_ann, hann⟩ := exists_annulusOracle hn P
  let O3 : CurveOracle3 P := ⟨Tf, Tv⟩
  have hlog23 : Nat.log 2 (2 * n + 4) ≤ Nat.log 2 (3 * n + 4) := Nat.log_mono_right (by omega)
  have hdec3 : ∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a b c : Point2) (d : ℝ),
      ((O3.decide3 ql qr hqlr hqr a b c d).1 = true ↔
        discreteFrechet (subcurve P ql qr hqlr hqr) ![a, b, c] (by omega) (by omega) ≤ d) ∧
      (O3.decide3 ql qr hqlr hqr a b c d).2 ≤
        250 * (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2) :=
    CurveOracle3.decide3_spec Tf Tv hmax hpref hsuff hmin
  let optSub : Option (SubcurveEdgeOracle P) :=
    if h2 : 2 ≤ n then some (Classical.choose (exists_subcurveEdgeOracle h2 P)) else none
  have hopt_sp : (match optSub with | some T => T.space | none => 0) ≤
      4000 * (Nat.log 2 n + 2) ^ 2 * n := by
    dsimp only [optSub]
    split_ifs with h2
    · exact (Classical.choose_spec (exists_subcurveEdgeOracle h2 P)).1
    · exact Nat.zero_le _
  have hopt_q : ∀ (a' b' : ℕ), a' ≤ b' → b' < n → ∀ (b c : Point2) (R : ℝ),
      ((match optSub with | some T => T.query a' b' b c R | none => (false, 1)).1 = true ↔
        ∃ k : ℕ, a' ≤ k ∧ k < b' ∧ ∃ hk1 : k + 1 < n,
          dist (P ⟨k, by omega⟩) b ≤ R ∧
            (dist (P ⟨k, by omega⟩) c ≤ R ∨ dist (P ⟨k + 1, hk1⟩) c ≤ R)) ∧
      ((match optSub with | some T => T.query a' b' b c R | none => (false, 1)).2 : ℝ) ≤
        9000000 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 4 + 10 := by
    intro a' b' hab hbn b c R
    dsimp only [optSub]
    split_ifs with h2
    · exact (Classical.choose_spec (exists_subcurveEdgeOracle h2 P)).2 a' b' hab hbn b c R
    · constructor
      · simp only [false_iff]; rintro ⟨k, h1, h2', _⟩; omega
      · have hL : (1 : ℝ) ≤ Real.log ((n : ℝ) + 2) := real_log_ge_one4 hn
        have : (0 : ℝ) ≤ 9000000 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 4 := by
          positivity
        push_cast; linarith
  let O : CurveOracle4 P := ⟨O3, optSub, Tann⟩
  have hO_sp : O.space ≤ 5400 * (Nat.log 2 n + 2) ^ 2 * n + 4000 := by
    dsimp only [CurveOracle4.space, O]
    rw [CurveOracle3.space_eq]
    dsimp only [O3]
    have h1 : 1 ≤ Nat.log 2 n + 2 := by omega
    have h2 : (Nat.log 2 n + 2) * n ≤ (Nat.log 2 n + 2) ^ 2 * n := by nlinarith
    have h3 : 20 * n ≤ 20 * (Nat.log 2 n + 2) ^ 2 * n := by nlinarith
    nlinarith
  set L := Real.log ((n : ℝ) + 2)
  have hL_ge : (1 : ℝ) ≤ L := real_log_ge_one4 hn
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hn
  have hlogn_le : ((Nat.log 2 n + 2 : ℕ) : ℝ) ≤ 4 * L := by
    push_cast; linarith [nat_log_le_real_log4 n]
  have hlog3n_le : ((Nat.log 2 (3 * n + 4) + 2 : ℕ) : ℝ) ≤ 10 * L := by
    push_cast; linarith [nat_log_3n4_le hn]
  have hdec4 : ∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a b c d : Point2) (R : ℝ),
      ((O.decide4 ql qr hqlr hqr a b c d R).1 = true ↔
        discreteFrechet (subcurve P ql qr hqlr hqr) ![a, b, c, d] (by omega) (by omega) ≤ R) ∧
      ((O.decide4 ql qr hqlr hqr a b c d R).2 : ℝ) ≤
        10000000 * Real.sqrt (n : ℝ) * L ^ 4 + 2000 :=
    decide4_spec hn P Tf Tv optSub Tann hopt_q hpref hsuff hdec3
  refine ⟨O, hO_sp, hdec4, ?_⟩
  intro ql qr hqlr hqr a b c d
  dsimp only
  set s := Nat.sqrt n + 1
  set sub := subcurve P ql qr hqlr hqr
  set dStar := discreteFrechet sub ![a, b, c, d] (by omega) (by omega)
  set cand := candDist4 P a b c d
  let dec (R : ℝ) : Bool := (O.decide4 ql qr hqlr hqr a b c d R).1
  have hdec_iff : ∀ R : ℝ, dec R = true ↔ dStar ≤ R := fun R ↦ (hdec4 ql qr hqlr hqr a b c d R).1
  have hmem_dStar : ∃ idx : Fin (4 * n), cand idx = dStar := by
    obtain ⟨i, t, hit⟩ :=
      exists_pair_dist_eq_discreteFrechet sub ![a, b, c, d] (by omega) (by omega)
    refine ⟨⟨4 * (ql + i.val) + t.val, by omega⟩, ?_⟩
    have hdiv : (4 * (ql + i.val) + t.val) / 4 = ql + i.val := by omega
    have hmod : (4 * (ql + i.val) + t.val) % 4 = t.val := by omega
    dsimp only [cand, candDist4, dStar]
    rw [← hit]
    congr 1
    · simp only [sub, subcurve_apply]; exact congrArg P (Fin.ext hdiv)
    · exact congrArg (![a, b, c, d] : Curve Point2 4) (Fin.ext hmod)
  let extractOpen (R₁ R₂ : Option ℝ) : List ℝ :=
    (Tann.queryOpen a R₁ R₂).1.map (fun i ↦ dist (P i) a) ++
    (Tann.queryOpen b R₁ R₂).1.map (fun i ↦ dist (P i) b) ++
    (Tann.queryOpen c R₁ R₂).1.map (fun i ↦ dist (P i) c) ++
    (Tann.queryOpen d R₁ R₂).1.map (fun i ↦ dist (P i) d)
  have hextract : ∀ R₁ R₂ x, x ∈ extractOpen R₁ R₂ ↔
      (∃ idx : Fin (4 * n), cand idx = x) ∧ (∀ r₁ ∈ R₁, r₁ < x) ∧ (∀ r₂ ∈ R₂, x < r₂) := by
    intro R₁ R₂ x
    have ha := (hann a R₁ R₂).1
    have hb := (hann b R₁ R₂).1
    have hc := (hann c R₁ R₂).1
    have hd := (hann d R₁ R₂).1
    simp only [extractOpen, List.mem_append, List.mem_map]
    constructor
    · rintro (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
      · obtain ⟨h1, h2⟩ := (ha i).mp hi
        refine ⟨⟨⟨4 * i.val + 0, by omega⟩, ?_⟩, h1, h2⟩
        simp [cand, candDist4]
      · obtain ⟨h1, h2⟩ := (hb i).mp hi
        refine ⟨⟨⟨4 * i.val + 1, by omega⟩, ?_⟩, h1, h2⟩
        simp [cand, candDist4, show (4 * i.val + 1) / 4 = i.val by omega]
      · obtain ⟨h1, h2⟩ := (hc i).mp hi
        refine ⟨⟨⟨4 * i.val + 2, by omega⟩, ?_⟩, h1, h2⟩
        simp [cand, candDist4, show (4 * i.val + 2) / 4 = i.val by omega]
      · obtain ⟨h1, h2⟩ := (hd i).mp hi
        refine ⟨⟨⟨4 * i.val + 3, by omega⟩, ?_⟩, h1, h2⟩
        simp [cand, candDist4, show (4 * i.val + 3) / 4 = i.val by omega]
    · rintro ⟨⟨idx, rfl⟩, h1, h2⟩
      set i : Fin n := ⟨idx.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩
      have hmod : idx.val % 4 = 0 ∨ idx.val % 4 = 1 ∨ idx.val % 4 = 2 ∨ idx.val % 4 = 3 := by omega
      rcases hmod with h0 | h1m | h2m | h3m
      · left; left; left; refine ⟨i, (ha i).mpr ⟨?_, ?_⟩, ?_⟩
        · intro r₁ hr₁; have := h1 r₁ hr₁; simpa [cand, candDist4, i, h0] using this
        · intro r₂ hr₂; have := h2 r₂ hr₂; simpa [cand, candDist4, i, h0] using this
        · simp [cand, candDist4, i, h0]
      · left; left; right; refine ⟨i, (hb i).mpr ⟨?_, ?_⟩, ?_⟩
        · intro r₁ hr₁; have := h1 r₁ hr₁; simpa [cand, candDist4, i, h1m] using this
        · intro r₂ hr₂; have := h2 r₂ hr₂; simpa [cand, candDist4, i, h1m] using this
        · simp [cand, candDist4, i, h1m]
      · left; right; refine ⟨i, (hc i).mpr ⟨?_, ?_⟩, ?_⟩
        · intro r₁ hr₁; have := h1 r₁ hr₁; simpa [cand, candDist4, i, h2m] using this
        · intro r₂ hr₂; have := h2 r₂ hr₂; simpa [cand, candDist4, i, h2m] using this
        · simp [cand, candDist4, i, h2m]
      · right; refine ⟨i, (hd i).mpr ⟨?_, ?_⟩, ?_⟩
        · intro r₁ hr₁; have := h1 r₁ hr₁; simpa [cand, candDist4, i, h3m] using this
        · intro r₂ hr₂; have := h2 r₂ hr₂; simpa [cand, candDist4, i, h3m] using this
        · simp [cand, candDist4, i, h3m]
  constructor
  · intro σ
    exact (matousekSearch_spec cand dStar hmem_dStar dec hdec_iff
      ((List.finRange s).map fun i ↦ cand (σ i)) extractOpen hextract).1
  · -- Per-sample comparison bound in terms of `(matousekOpenSet cand dStar σ).card`.
    set B_real : ℝ := 10000000 * Real.sqrt (n : ℝ) * L ^ 4 + 2001
    have hB_pos : 0 ≤ B_real := by positivity
    set B_nat : ℕ := Nat.floor B_real
    have hdec_le_nat : ∀ R : ℝ, ((O.decide4 ql qr hqlr hqr a b c d R).2 + 1 : ℕ) ≤ B_nat := by
      intro R
      refine Nat.le_floor ?_
      have h := (hdec4 ql qr hqlr hqr a b c d R).2
      push_cast; dsimp only [B_real]; linarith
    have hB_nat_le : (B_nat : ℝ) ≤ B_real := Nat.floor_le hB_pos
    have hsample_bound : ∀ σ : Fin s → Fin (4 * n),
        ((O.queryFrechet4 ql qr hqlr hqr a b c d σ).2 : ℝ) ≤
          250000000 * Real.sqrt (n : ℝ) * L ^ 5 + 2500000 +
            2 * ((matousekOpenSet cand dStar σ).card : ℝ) := by
      intro σ
      dsimp only [CurveOracle4.queryFrechet4, O]
      set sampleVals := (List.finRange s).map fun i ↦ cand (σ i)
      have hbr_mem := mem_matousekOpenSet_of_bracket cand dStar dec hdec_iff σ
      rcases hbr : bracketFromSample dec sampleVals with ⟨R₁, R₂, c₁⟩
      rw [hbr] at hbr_mem
      dsimp only at hbr_mem ⊢
      set qa := Tann.queryOpen a R₁ R₂
      set qb := Tann.queryOpen b R₁ R₂
      set qc := Tann.queryOpen c R₁ R₂
      set qd := Tann.queryOpen d R₁ R₂
      set openVals := qa.1.map (fun i ↦ dist (P i) a) ++ qb.1.map (fun i ↦ dist (P i) b) ++
        qc.1.map (fun i ↦ dist (P i) c) ++ qd.1.map (fun i ↦ dist (P i) d)
      set candVals := match R₂ with | some r₂ => r₂ :: openVals | none => openVals
      -- Bound `openVals.length ≤ (matousekOpenSet cand dStar σ).card` via `Nodup` injection.
      have hlen_le_open : openVals.length ≤ (matousekOpenSet cand dStar σ).card := by
        let S0 : Finset (Fin (4 * n)) :=
          qa.1.toFinset.image (fun i ↦ ⟨4 * i.val + 0, by omega⟩) ∪
          qb.1.toFinset.image (fun i ↦ ⟨4 * i.val + 1, by omega⟩) ∪
          qc.1.toFinset.image (fun i ↦ ⟨4 * i.val + 2, by omega⟩) ∪
          qd.1.toFinset.image (fun i ↦ ⟨4 * i.val + 3, by omega⟩)
        have hsub_open : S0 ⊆ matousekOpenSet cand dStar σ := by
          intro idx hidx
          simp only [S0, Finset.mem_union, Finset.mem_image, List.mem_toFinset] at hidx
          rcases hidx with (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
          · apply hbr_mem
            have h := (hann a R₁ R₂).1 i |>.mp hi
            simpa [cand, candDist4, show (4 * i.val + 0) / 4 = i.val by omega] using h
          · apply hbr_mem
            have h := (hann b R₁ R₂).1 i |>.mp hi
            simpa [cand, candDist4, show (4 * i.val + 1) / 4 = i.val by omega] using h
          · apply hbr_mem
            have h := (hann c R₁ R₂).1 i |>.mp hi
            simpa [cand, candDist4, show (4 * i.val + 2) / 4 = i.val by omega] using h
          · apply hbr_mem
            have h := (hann d R₁ R₂).1 i |>.mp hi
            simpa [cand, candDist4, show (4 * i.val + 3) / 4 = i.val by omega] using h
        have hdisj : ∀ (t₁ t₂ : ℕ) (ht1 : t₁ < 4) (ht2 : t₂ < 4), t₁ ≠ t₂ →
            ∀ (S₁ S₂ : Finset (Fin n)),
              Disjoint (S₁.image fun i : Fin n ↦ (⟨4 * i.val + t₁, by omega⟩ : Fin (4 * n)))
                (S₂.image fun i : Fin n ↦ (⟨4 * i.val + t₂, by omega⟩ : Fin (4 * n))) := by
          intro t₁ t₂ ht1 ht2 hne S₁ S₂
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hx2
          have hv := congrArg Fin.val heq; dsimp at hv; omega
        have hinj : ∀ (t : ℕ) (ht : t < 4),
            Function.Injective (fun i : Fin n ↦ (⟨4 * i.val + t, by omega⟩ : Fin (4 * n))) := by
          intro t ht i₁ i₂ heq; have hv :=
            congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
        have hS0_card : S0.card = qa.1.length + qb.1.length + qc.1.length + qd.1.length := by
          dsimp only [S0]
          rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
              Finset.card_union_of_disjoint]
          · rw [Finset.card_image_of_injective _ (hinj 0 (by omega)),
                Finset.card_image_of_injective _ (hinj 1 (by omega)),
                Finset.card_image_of_injective _ (hinj 2 (by omega)),
                Finset.card_image_of_injective _ (hinj 3 (by omega)),
                List.toFinset_card_of_nodup (hann a R₁ R₂).2.1,
                List.toFinset_card_of_nodup (hann b R₁ R₂).2.1,
                List.toFinset_card_of_nodup (hann c R₁ R₂).2.1,
                List.toFinset_card_of_nodup (hann d R₁ R₂).2.1]
          · exact hdisj 0 1 (by omega) (by omega) (by omega) _ _
          · exact Finset.disjoint_union_left.mpr
              ⟨hdisj 0 2 (by omega) (by omega) (by omega) _ _,
               hdisj 1 2 (by omega) (by omega) (by omega) _ _⟩
          · exact Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_union_left.mpr
                ⟨hdisj 0 3 (by omega) (by omega) (by omega) _ _,
                 hdisj 1 3 (by omega) (by omega) (by omega) _ _⟩,
               hdisj 2 3 (by omega) (by omega) (by omega) _ _⟩
        have hopen_len : openVals.length =
          qa.1.length + qb.1.length + qc.1.length + qd.1.length := by
          simp [openVals, List.length_append, List.length_map]; omega
        rw [hopen_len, ← hS0_card]
        exact Finset.card_le_card hsub_open
      have hopen_le_4n : openVals.length ≤ 4 * n :=
        hlen_le_open.trans ((Finset.card_le_univ _).trans (by simp))
      have hcand_le : candVals.length ≤ 4 * n + 1 := by
        cases R₂ <;> simp [candVals] <;> omega
      let o1 : {ι : Type} → Cslib.Query.ProbeQuery ι → ι := Cslib.Query.ProbeQuery.oracleOf fun m ↦
        if h : m < (sortReals sampleVals).length then !(dec ((sortReals sampleVals)[m]'h))
        else false
      let w1 : {ι : Type} → Cslib.Query.ProbeQuery ι → ℕ := fun {_} op ↦ match op with
        | .probe m => if h : m < (sortReals sampleVals).length then
            (O.decide4 ql qr hqlr hqr a b c d ((sortReals sampleVals)[m]'h)).2 + 1 else 1
      let o2 : {ι : Type} → Cslib.Query.ProbeQuery ι → ι := Cslib.Query.ProbeQuery.oracleOf fun m ↦
        if h : m < (sortReals candVals).length then !(dec ((sortReals candVals)[m]'h))
        else false
      let w2 : {ι : Type} → Cslib.Query.ProbeQuery ι → ℕ := fun {_} op ↦ match op with
        | .probe m => if h : m < (sortReals candVals).length then
            (O.decide4 ql qr hqlr hqr a b c d ((sortReals candVals)[m]'h)).2 + 1 else 1
      have hq1_le : (Cslib.Query.lowerBoundQ 0 (sortReals sampleVals).length).cost o1 w1 ≤
          B_nat * (Nat.log 2 s + 1) := by
        have hc := Cslib.Query.cost_lowerBoundQ_le o1 w1
          (c := B_nat) (lo := 0) (hi := (sortReals sampleVals).length)
          (fun k _ hk ↦ by dsimp only [w1]; simp only [hk, ↓reduceDIte]; exact hdec_le_nat _)
        have hlen1 : (sortReals sampleVals).length - 0 = s := by
          rw [Nat.sub_zero, sortReals_length]; simp [sampleVals]
        rwa [hlen1] at hc
      have hq2_le : (Cslib.Query.lowerBoundQ 0 (sortReals candVals).length).cost o2 w2 ≤
          B_nat * (Nat.log 2 (4 * n + 1) + 1) := by
        have hc := Cslib.Query.cost_lowerBoundQ_le o2 w2
          (c := B_nat) (lo := 0) (hi := (sortReals candVals).length)
          (fun k _ hk ↦ by dsimp only [w2]; simp only [hk, ↓reduceDIte]; exact hdec_le_nat _)
        have hlog2 : Nat.log 2 ((sortReals candVals).length - 0) ≤ Nat.log 2 (4 * n + 1) := by
          rw [Nat.sub_zero, sortReals_length]; exact Nat.log_mono_right hcand_le
        exact hc.trans (Nat.mul_le_mul_left _ (by omega))
      have hs_le_4n : s ≤ 4 * n + 1 := by
        have hsq : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
        omega
      have hlog4n : ((Nat.log 2 (4 * n + 1) + 1 : ℕ) : ℝ) ≤ 9 * L := by
        have h1 := nat_log_le_real_log4 (4 * n + 1)
        have h2 : Real.log (((4 * n + 1 : ℕ) : ℝ) + 2) ≤ Real.log (4 * (n : ℝ) + 4) := by
          apply Real.log_le_log (by positivity); push_cast; linarith
        have h3 := real_log_four_n_le hn
        push_cast; linarith
      have hlogs : ((Nat.log 2 s + 1 : ℕ) : ℝ) ≤ 9 * L := by
        have hm : Nat.log 2 s ≤ Nat.log 2 (4 * n + 1) := Nat.log_mono_right hs_le_4n
        have hmR : ((Nat.log 2 s + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 (4 * n + 1) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show Nat.log 2 s + 1 ≤ Nat.log 2 (4 * n + 1) + 1 by omega)
        exact hmR.trans hlog4n
      have hq12R : (((Cslib.Query.lowerBoundQ 0 (sortReals sampleVals).length).cost o1 w1 +
          (Cslib.Query.lowerBoundQ 0 (sortReals candVals).length).cost o2 w2 : ℕ) : ℝ) ≤
          B_real * (18 * L) := by
        have h1R : (((Cslib.Query.lowerBoundQ 0 (sortReals sampleVals).length).cost o1 w1 : ℕ)
          : ℝ) ≤
            (B_nat : ℝ) * ((Nat.log 2 s + 1 : ℕ) : ℝ) := by exact_mod_cast hq1_le
        have h2R : (((Cslib.Query.lowerBoundQ 0 (sortReals candVals).length).cost o2 w2 : ℕ) : ℝ) ≤
            (B_nat : ℝ) * ((Nat.log 2 (4 * n + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hq2_le
        have hprod1 : (B_nat : ℝ) * ((Nat.log 2 s + 1 : ℕ) : ℝ) ≤ B_real * (9 * L) :=
          mul_le_mul hB_nat_le hlogs (by positivity) hB_pos
        have hprod2 : (B_nat : ℝ) * ((Nat.log 2 (4 * n + 1) + 1 : ℕ) : ℝ) ≤ B_real * (9 * L) :=
          mul_le_mul hB_nat_le hlog4n (by positivity) hB_pos
        push_cast; linarith
      have hqa := (hann a R₁ R₂).2.2
      have hqb := (hann b R₁ R₂).2.2
      have hqc := (hann c R₁ R₂).2.2
      have hqd := (hann d R₁ R₂).2.2
      have hopenR : (openVals.length : ℝ) ≤ ((matousekOpenSet cand dStar σ).card : ℝ) := by
        exact_mod_cast hlen_le_open
      have hopen_sum : (qa.1.length : ℝ) + (qb.1.length : ℝ) + (qc.1.length : ℝ) +
          (qd.1.length : ℝ) = (openVals.length : ℝ) := by
        have : openVals.length = qa.1.length + qb.1.length + qc.1.length + qd.1.length := by
          simp [openVals, List.length_append, List.length_map]; omega
        exact_mod_cast this.symm
      have hL3_le : Real.sqrt (n : ℝ) * L ^ 3 ≤ Real.sqrt (n : ℝ) * L ^ 5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL_ge (by omega : 3 ≤ 5)) (Real.sqrt_nonneg _)
      have hsqL_le : L ≤ Real.sqrt (n : ℝ) * L ^ 5 := by
        calc L = 1 * L ^ 1 := by ring
          _ ≤ Real.sqrt (n : ℝ) * L ^ 5 :=
              mul_le_mul hsqrt_ge (pow_le_pow_right₀ hL_ge (by omega : 1 ≤ 5))
                (by positivity) (by positivity)
      have hq12R' :
          (((Cslib.Query.lowerBoundQ 0 (sortReals sampleVals).length).cost o1 w1 : ℕ) : ℝ) +
          (((Cslib.Query.lowerBoundQ 0 (sortReals candVals).length).cost o2 w2 : ℕ) : ℝ) ≤
          180000000 * Real.sqrt (n : ℝ) * L ^ 5 + 36018 * L := by
        have h1 : B_real * (18 * L) = 180000000 * Real.sqrt (n : ℝ) * L ^ 5 + 36018 * L := by
          dsimp only [B_real]; ring
        push_cast at hq12R; linarith only [hq12R, h1]
      have hpos_term : 0 ≤ Real.sqrt (n : ℝ) * L ^ 5 := by positivity
      push_cast
      linarith only [hq12R', hqa, hqb, hqc, hqd, hopenR, hopen_sum, hL3_le, hsqL_le, hpos_term]
    -- Average `hsample_bound` over all `σ : Fin s → Fin (4 * n)` and apply Matoušek's expectation!
    have : Nonempty (Fin s → Fin (4 * n)) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
    have havg_le : (∑ σ : Fin s → Fin (4 * n),
        ((O.queryFrechet4 ql qr hqlr hqr a b c d σ).2 : ℝ)) /
        ((Fintype.card (Fin s → Fin (4 * n)) : ℕ) : ℝ) ≤
        250000000 * Real.sqrt (n : ℝ) * L ^ 5 + 2500000 +
          2 * ((∑ σ : Fin s → Fin (4 * n), ((matousekOpenSet cand dStar σ).card : ℝ)) /
            ((Fintype.card (Fin s → Fin (4 * n)) : ℕ) : ℝ)) :=
      avg_le_of_pointwise_four
        (fun σ ↦ ((O.queryFrechet4 ql qr hqlr hqr a b c d σ).2 : ℝ))
        (fun σ ↦ ((matousekOpenSet cand dStar σ).card : ℝ))
        (250000000 * Real.sqrt (n : ℝ) * L ^ 5 + 2500000) 2 hsample_bound
    have hmat := matousek_expected_candidates_le (M := 4 * n) (s := s) (by omega) cand dStar
    have hdiv_sqrt : 2 * ((4 * n : ℕ) : ℝ) / ((s : ℝ) + 1) ≤ 8 * Real.sqrt (n : ℝ) := by
      have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hs1_pos]
      have hsq_lt : (n : ℝ) < ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast Nat.lt_succ_sqrt n
      have hrt_le : Real.sqrt (n : ℝ) ≤ (s : ℝ) + 1 := by
        have h1 : Real.sqrt (n : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) := by
          rw [Real.sqrt_le_left (by positivity)]; exact hsq_lt.le
        push_cast at h1 ⊢; dsimp only [s]; push_cast; linarith
      have hn_eq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        (Real.mul_self_sqrt (by positivity)).symm
      push_cast
      nlinarith
    have hL5 : (1 : ℝ) ≤ L ^ 5 := one_le_pow₀ hL_ge
    have hsqL5 : Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * L ^ 5 :=
      le_mul_of_one_le_right (Real.sqrt_nonneg _) hL5
    have hpos_term : 0 ≤ Real.sqrt (n : ℝ) * L ^ 5 := by positivity
    linarith only [havg_le, hmat, hdiv_sqrt, hsqL5, hpos_term]

end Papers.arxiv_2404_04065
