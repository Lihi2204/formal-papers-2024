module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Célia Biane, Greg Hampikian, Sergey
   Kirgizov, Khaydar Nurligareev, "Endhered patterns in matchings and RNA", arXiv:2404.18802,
   https://arxiv.org/abs/2404.18802, DOI: https://doi.org/10.1089/cmb.2024.0658. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18802.Size3ClusterBijection
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cluster enumeration and generating function for patterns `132`, `213`, `231`, `312`

This module formalizes Theorem 2.21 and Table 3
from Section 2.5 of Biane, Hampikian, Kirgizov, and Nurligareev (`arXiv:2404.18802`).

From the binomial moment identity `pattern132_cluster_binomial_sum`, inclusion-exclusion yields
the alternating sum formula for `d_{n, k} = a_{n, k}(132) = a_{n, k}(213) = a_{n, k}(231) =
a_{n, k}(312)` and the bivariate generating function identity `D(z, u) = F(z + (u - 1) * z^3)`.

## Main declarations

* `Papers.arxiv_2404_18802.patternDist_pattern132_eq_alternating_sum`:
  exact inclusion-exclusion formula for `d_{n, k}`.
* `Papers.arxiv_2404_18802.patternDist_class2_eq_alternating_sum`:
  inclusion-exclusion formulas for `pattern213`, `pattern231`, and `pattern312`.
* `Papers.arxiv_2404_18802.clusterGF132`,
  `Papers.arxiv_2404_18802.doubleFactorialGF`,
  `Papers.arxiv_2404_18802.clusterGF132_eq_subst`:
  Theorem 2.21.
* `Papers.arxiv_2404_18802.table3_values`:
  exact verification of Table 3 (`\label{table:132}`, `1 ≤ n ≤ 9`, `0 ≤ k ≤ 3`).

## Source correspondence

* Section 2.5

## Formalization Notes

None.
-/

public section

open scoped Nat

namespace Papers.arxiv_2404_18802

section InclusionExclusionAndGF

private lemma choose_mul_choose_eq (j r k : ℕ) (hk : k ≤ r) (_hr : r ≤ j) :
    Nat.choose r k * Nat.choose j r = Nat.choose j k * Nat.choose (j - k) (r - k) := by
  have h1 := Nat.choose_mul (n := j) hk
  rw [mul_comm (Nat.choose r k) (Nat.choose j r)]
  exact h1

/-- Exact inclusion-exclusion formula for `d_{n, k} = patternDist pattern132 n k`:
`d_{n, k} = ∑_{r = k}^{⌊n / 3⌋} (-1)^{r - k} C(r, k) C(n - 2r, r) (2(n - 2r) - 1)‼`. -/
theorem patternDist_pattern132_eq_alternating_sum (n k : ℕ) :
    (patternDist pattern132 n k : ℤ) =
      ∑ r ∈ Finset.Icc k (n / 3),
        (-1 : ℤ) ^ (r - k) * (Nat.choose r k : ℤ) *
          (Nat.choose (n - 2 * r) r : ℤ) * ((2 * (n - 2 * r) - 1)‼ : ℤ) := by
  by_cases hkn : k ≤ n
  · have hsum_ext : ∑ r ∈ Finset.Icc k (n / 3),
        (-1 : ℤ) ^ (r - k) * (Nat.choose r k : ℤ) *
          (Nat.choose (n - 2 * r) r : ℤ) * ((2 * (n - 2 * r) - 1)‼ : ℤ) =
        ∑ r ∈ Finset.Icc k n,
          (-1 : ℤ) ^ (r - k) * (Nat.choose r k : ℤ) *
            ((if 3 * r ≤ n then Nat.choose (n - 2 * r) r * (2 * (n - 2 * r) - 1)‼ else 0 : ℕ) :
              ℤ) := by
      have hsub : Finset.Icc k (n / 3) ⊆ Finset.Icc k n := by
        intro r hr; rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        have h3r : 3 * r ≤ n := by have := (Finset.mem_Icc.mp hr).2; omega
        simp only [h3r, ↓reduceIte, Nat.cast_mul]
        ring
      · intro r hr hni
        rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩
        have hgt : ¬ (3 * r ≤ n) := by
          intro hle
          exact hni (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
        simp [hgt]
    rw [hsum_ext]
    have hbin : ∀ r : ℕ, ((if 3 * r ≤ n then Nat.choose (n - 2 * r) r * (2 * (n - 2 * r) - 1)‼
          else 0 : ℕ) : ℤ) =
        ∑ j ∈ Finset.range (n + 1), (Nat.choose j r : ℤ) * (patternDist pattern132 n j : ℤ) := by
      intro r
      exact_mod_cast (pattern132_cluster_binomial_sum n r).symm
    simp_rw [hbin, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        (∑ r ∈ Finset.Icc k n,
          (-1 : ℤ) ^ (r - k) * (Nat.choose r k : ℤ) *
            ((Nat.choose j r : ℤ) * (patternDist pattern132 n j : ℤ))) =
        if j = k then (patternDist pattern132 n k : ℤ) else 0 := by
      intro j hj
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hjk : k ≤ j
      · have hsub_j : Finset.Icc k j ⊆ Finset.Icc k n := by
          intro r hr; rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩
          exact Finset.mem_Icc.mpr ⟨h1, le_trans h2 hj_le⟩
        have hcollapse : (∑ r ∈ Finset.Icc k n,
            (-1 : ℤ) ^ (r - k) * (Nat.choose r k : ℤ) *
              ((Nat.choose j r : ℤ) * (patternDist pattern132 n j : ℤ))) =
            ∑ r ∈ Finset.Icc k j,
              (-1 : ℤ) ^ (r - k) * (Nat.choose r k : ℤ) *
                ((Nat.choose j r : ℤ) * (patternDist pattern132 n j : ℤ)) := by
          rw [← Finset.sum_subset hsub_j]
          intro r hr hni
          rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩
          have hlt : j < r := by
            by_contra hle
            exact hni (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
          simp [Nat.choose_eq_zero_of_lt hlt]
        rw [hcollapse]
        have hfactor : ∑ r ∈ Finset.Icc k j,
            (-1 : ℤ) ^ (r - k) * (Nat.choose r k : ℤ) *
              ((Nat.choose j r : ℤ) * (patternDist pattern132 n j : ℤ)) =
            (Nat.choose j k : ℤ) * (patternDist pattern132 n j : ℤ) *
              ∑ t ∈ Finset.range (j - k + 1), (-1 : ℤ) ^ t * (Nat.choose (j - k) t : ℤ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun r _ ↦ r - k) ?_ ?_ ?_ ?_
          · intro r hr; rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩
            exact Finset.mem_range.mpr (by omega)
          · intro r₁ hr₁ r₂ hr₂ heq
            have := (Finset.mem_Icc.mp hr₁).1; have := (Finset.mem_Icc.mp hr₂).1; omega
          · intro t ht; have := Finset.mem_range.mp ht
            exact ⟨k + t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro r hr
            rcases Finset.mem_Icc.mp hr with ⟨hkr, hrj⟩
            have hch : (Nat.choose r k : ℤ) * (Nat.choose j r : ℤ) =
                (Nat.choose j k : ℤ) * (Nat.choose (j - k) (r - k) : ℤ) := by
              exact_mod_cast choose_mul_choose_eq j r k hkr hrj
            calc (-1 : ℤ) ^ (r - k) * (Nat.choose r k : ℤ) *
                  ((Nat.choose j r : ℤ) * (patternDist pattern132 n j : ℤ))
                = (-1 : ℤ) ^ (r - k) * ((Nat.choose r k : ℤ) * (Nat.choose j r : ℤ)) *
                    (patternDist pattern132 n j : ℤ) := by ring
              _ = (-1 : ℤ) ^ (r - k) *
                    ((Nat.choose j k : ℤ) * (Nat.choose (j - k) (r - k) : ℤ)) *
                    (patternDist pattern132 n j : ℤ) := by rw [hch]
              _ = (Nat.choose j k : ℤ) * (patternDist pattern132 n j : ℤ) *
                    ((-1 : ℤ) ^ (r - k) * (Nat.choose (j - k) (r - k) : ℤ)) := by ring
        rw [hfactor, Int.alternating_sum_range_choose]
        split_ifs with hdiff hjk_eq
        · have heq : j = k := by omega
          subst heq; simp
        · omega
        · omega
        · ring
      · have hzero : ∑ r ∈ Finset.Icc k n,
            (-1 : ℤ) ^ (r - k) * (Nat.choose r k : ℤ) *
              ((Nat.choose j r : ℤ) * (patternDist pattern132 n j : ℤ)) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hkr := (Finset.mem_Icc.mp hr).1
          simp [Nat.choose_eq_zero_of_lt (by omega : j < r)]
        have hne : j ≠ k := by omega
        simp [hzero, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    simp [hk_mem]
  · have h_empty : Finset.Icc k (n / 3) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h_empty, Finset.sum_empty]
    have hd0 : patternDist pattern132 n k = 0 := by
      rw [patternDist_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro μ hμ
      have heq := (Finset.mem_filter.mp hμ).2
      have hle := occurrenceCount_le (p := 3) (by omega) μ pattern132
      omega
    simp [hd0]

/-- Exact inclusion-exclusion formulas for the remaining size-3 patterns in the `132`
equidistribution class (`pattern213`, `pattern231`, `pattern312`). -/
theorem patternDist_class2_eq_alternating_sum (n k : ℕ) :
    (patternDist pattern213 n k : ℤ) =
      ∑ r ∈ Finset.Icc k (n / 3),
        (-1 : ℤ) ^ (r - k) * (Nat.choose r k : ℤ) *
          (Nat.choose (n - 2 * r) r : ℤ) * ((2 * (n - 2 * r) - 1)‼ : ℤ) ∧
    (patternDist pattern231 n k : ℤ) =
      ∑ r ∈ Finset.Icc k (n / 3),
        (-1 : ℤ) ^ (r - k) * (Nat.choose r k : ℤ) *
          (Nat.choose (n - 2 * r) r : ℤ) * ((2 * (n - 2 * r) - 1)‼ : ℤ) ∧
    (patternDist pattern312 n k : ℤ) =
      ∑ r ∈ Finset.Icc k (n / 3),
        (-1 : ℤ) ^ (r - k) * (Nat.choose r k : ℤ) *
          (Nat.choose (n - 2 * r) r : ℤ) * ((2 * (n - 2 * r) - 1)‼ : ℤ) := by
  obtain ⟨h213, h231, h312⟩ := patternDist_size3_class2 n k
  have h := patternDist_pattern132_eq_alternating_sum n k
  exact ⟨by rw [← h213]; exact h, by rw [← h231]; exact h, by rw [← h312]; exact h⟩

/-- Bivariate ordinary generating function `D(z, u) = ∑_{n ≥ 0} (∑_{k=0}^n d_{n,k} u^k) z^n`
for `pattern132` (and `213`, `231`, `312`), represented in `(Polynomial ℤ)⟦X⟧`. -/
noncomputable def clusterGF132 : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n + 1), (patternDist pattern132 n k : Polynomial ℤ) * Polynomial.X ^ k

/-- Coefficient extraction lemma for `clusterGF132`. -/
theorem coeff_clusterGF132 (n : ℕ) :
    PowerSeries.coeff n clusterGF132 =
      ∑ k ∈ Finset.range (n + 1), (patternDist pattern132 n k : Polynomial ℤ) * Polynomial.X ^ k :=
  PowerSeries.coeff_mk n _

/-- Ordinary generating function `F(z) = ∑_{n ≥ 0} (2n - 1)‼ z^n` of all perfect matchings. -/
noncomputable def doubleFactorialGF : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ ((2 * n - 1)‼ : ℤ)

/-- Coefficient extraction lemma for `doubleFactorialGF`. -/
theorem coeff_doubleFactorialGF (n : ℕ) :
    PowerSeries.coeff n doubleFactorialGF = ((2 * n - 1)‼ : ℤ) :=
  PowerSeries.coeff_mk n _

/-- The bivariate ordinary generating function `clusterGF132` (`D(z, u)`) of occurrences of
`pattern132` satisfies `D(z, u) = F(z + (u - 1) * z^3)`, where
`F(z) = doubleFactorialGF = ∑_{n=0}^∞ (2n - 1)‼ z^n`. -/
theorem clusterGF132_eq_subst :
    clusterGF132 =
      PowerSeries.subst
        (PowerSeries.X + PowerSeries.C (Polynomial.X - 1) * PowerSeries.X ^ 3)
        doubleFactorialGF := by
  let b : PowerSeries (Polynomial ℤ) :=
    PowerSeries.X + PowerSeries.C (Polynomial.X - 1) * PowerSeries.X ^ 3
  have hb_const : PowerSeries.constantCoeff b = 0 := by simp [b]
  have hb_subst : PowerSeries.HasSubst b := PowerSeries.HasSubst.of_constantCoeff_zero' hb_const
  apply PowerSeries.ext
  intro n
  rw [coeff_clusterGF132, PowerSeries.coeff_subst' hb_subst]
  have hb_factor :
      b = PowerSeries.X * (1 + PowerSeries.C (Polynomial.X - 1) * PowerSeries.X ^ 2) := by
    dsimp [b]; ring
  have hb_pow : ∀ d : ℕ, b ^ d =
      ∑ r ∈ Finset.range (d + 1),
        PowerSeries.C ((Nat.choose d r : Polynomial ℤ) * (Polynomial.X - 1) ^ r) *
          PowerSeries.X ^ (d + 2 * r) := fun d ↦ by
    rw [hb_factor, mul_pow, add_comm 1, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [one_pow, mul_one, mul_pow, ← map_pow PowerSeries.C, ← pow_mul,
      ← map_natCast PowerSeries.C]
    calc PowerSeries.X ^ d *
          (PowerSeries.C ((Polynomial.X - 1) ^ r) * PowerSeries.X ^ (2 * r) *
            PowerSeries.C (Nat.choose d r : Polynomial ℤ))
        = PowerSeries.C ((Polynomial.X - 1) ^ r) *
            PowerSeries.C (Nat.choose d r : Polynomial ℤ) *
            (PowerSeries.X ^ d * PowerSeries.X ^ (2 * r)) := by ring
      _ = PowerSeries.C ((Nat.choose d r : Polynomial ℤ) * (Polynomial.X - 1) ^ r) *
            PowerSeries.X ^ (d + 2 * r) := by
          rw [← map_mul PowerSeries.C, ← pow_add, mul_comm ((Polynomial.X - 1) ^ r)]
  have hcoeff_bd : ∀ d : ℕ, PowerSeries.coeff n (b ^ d) =
      if d ≤ n ∧ 2 ∣ (n - d) ∧ (n - d) / 2 ≤ d then
        (Nat.choose d ((n - d) / 2) : Polynomial ℤ) * (Polynomial.X - 1) ^ ((n - d) / 2)
      else 0 := fun d ↦ by
    rw [hb_pow d, map_sum]
    simp_rw [PowerSeries.coeff_C_mul_X_pow]
    split_ifs with hcond
    · have hsing : (∑ r ∈ Finset.range (d + 1),
          if n = d + 2 * r then (Nat.choose d r : Polynomial ℤ) * (Polynomial.X - 1) ^ r else 0) =
          if n = d + 2 * ((n - d) / 2) then
            (Nat.choose d ((n - d) / 2) : Polynomial ℤ) * (Polynomial.X - 1) ^ ((n - d) / 2)
          else 0 := by
        refine Finset.sum_eq_single ((n - d) / 2) ?_ ?_
        · intro r _ hr
          split_ifs with heq
          · omega
          · rfl
        · intro hnot
          exfalso
          apply hnot
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hcond.2.2)
      have heq_nd : n = d + 2 * ((n - d) / 2) := by omega
      rw [hsing, ← heq_nd]
      simp only [↓reduceIte]
    · refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_le : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      split_ifs with heq
      · exfalso
        apply hcond
        refine ⟨by omega, ⟨r, by omega⟩, by omega⟩
      · rfl
  have hfin_supp :
      (Function.support fun d ↦
        PowerSeries.coeff d doubleFactorialGF • PowerSeries.coeff n (b ^ d)) ⊆
        Finset.range (n + 1) := by
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hge
    have hgt : n < d := by omega
    have h0 : PowerSeries.coeff n (b ^ d) = 0 := by
      rw [hcoeff_bd d]
      split_ifs with hc
      · omega
      · rfl
    apply hd
    rw [h0, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hfin_supp]
  have hRHS_sum : (∑ d ∈ Finset.range (n + 1),
        PowerSeries.coeff d doubleFactorialGF • PowerSeries.coeff n (b ^ d)) =
      ∑ r ∈ Finset.range (n / 3 + 1),
        ((Nat.choose (n - 2 * r) r * (2 * (n - 2 * r) - 1)‼ : ℕ) : Polynomial ℤ) *
          (Polynomial.X - 1) ^ r := by
    refine (Finset.sum_bij_ne_zero (fun r _ _ ↦ n - 2 * r) ?_ ?_ ?_ ?_).symm
    · intro r hr _
      have hr_le : r ≤ n / 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact Finset.mem_range.mpr (by omega)
    · intro r₁ hr₁ _ r₂ hr₂ _ heq
      have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
      have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂)
      omega
    · intro d hd hnz
      have hd_le : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hc : d ≤ n ∧ 2 ∣ (n - d) ∧ (n - d) / 2 ≤ d := by
        by_contra hnot
        apply hnz
        have hnot' : ¬ (d ≤ n ∧ 2 ∣ (n - d) ∧ (n - d) / 2 ≤ d) := hnot
        simp only [hcoeff_bd d, hnot', ↓reduceIte, smul_zero]
      refine ⟨(n - d) / 2, Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · intro hz
        apply hnz
        have hr_eq : n - 2 * ((n - d) / 2) = d := by omega
        rw [hr_eq, Nat.cast_mul] at hz
        simp only [hcoeff_bd d, hc, and_self, ↓reduceIte, coeff_doubleFactorialGF, zsmul_eq_mul]
        calc ((2 * d - 1)‼ : Polynomial ℤ) *
              ((Nat.choose d ((n - d) / 2) : Polynomial ℤ) *
                (Polynomial.X - 1) ^ ((n - d) / 2))
            = (Nat.choose d ((n - d) / 2) : Polynomial ℤ) * ((2 * d - 1)‼ : Polynomial ℤ) *
                (Polynomial.X - 1) ^ ((n - d) / 2) := by ring
          _ = 0 := hz
      · omega
    · intro r hr _
      have hr_le : r ≤ n / 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hc : n - 2 * r ≤ n ∧ 2 ∣ (n - (n - 2 * r)) ∧ (n - (n - 2 * r)) / 2 ≤ n - 2 * r :=
        ⟨by omega, ⟨r, by omega⟩, by omega⟩
      have hsub_r : (n - (n - 2 * r)) / 2 = r := by omega
      rw [hcoeff_bd (n - 2 * r)]
      simp only [hc, and_self, ↓reduceIte]
      rw [hsub_r, coeff_doubleFactorialGF, zsmul_eq_mul, Nat.cast_mul]
      push_cast
      ring
  rw [hRHS_sum]
  have hLHS_expand : (∑ k ∈ Finset.range (n + 1),
        (patternDist pattern132 n k : Polynomial ℤ) * Polynomial.X ^ k) =
      ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
        ((Nat.choose k r * patternDist pattern132 n k : ℕ) : Polynomial ℤ) *
          (Polynomial.X - 1) ^ r := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hX : (Polynomial.X : Polynomial ℤ) = (Polynomial.X - 1) + 1 := by ring
    rw [hX, add_pow, Finset.mul_sum]
    have hsub_k : Finset.range (k + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (Nat.succ_le_succ hk_le)
    rw [← Finset.sum_subset hsub_k]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [one_pow, mul_one, Nat.cast_mul]
      ring
    · intro r _ hni
      have hkr : k < r := by
        by_contra hle
        exact hni (Finset.mem_range.mpr (by omega))
      simp [Nat.choose_eq_zero_of_lt hkr]
  rw [hLHS_expand, Finset.sum_comm]
  have hLHS_simp : (∑ r ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        ((Nat.choose k r * patternDist pattern132 n k : ℕ) : Polynomial ℤ) *
          (Polynomial.X - 1) ^ r) =
      ∑ r ∈ Finset.range (n + 1),
        ((if 3 * r ≤ n then Nat.choose (n - 2 * r) r * (2 * (n - 2 * r) - 1)‼ else 0 : ℕ) :
          Polynomial ℤ) * (Polynomial.X - 1) ^ r := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast pattern132_cluster_binomial_sum n r
  rw [hLHS_simp]
  have hsub_3 : Finset.range (n / 3 + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (Nat.succ_le_succ (Nat.div_le_self n 3))
  have hsplit3 : (∑ r ∈ Finset.range (n / 3 + 1),
        ((Nat.choose (n - 2 * r) r * (2 * (n - 2 * r) - 1)‼ : ℕ) : Polynomial ℤ) *
          (Polynomial.X - 1) ^ r) =
      ∑ r ∈ Finset.range (n / 3 + 1),
        ((if 3 * r ≤ n then Nat.choose (n - 2 * r) r * (2 * (n - 2 * r) - 1)‼ else 0 : ℕ) :
          Polynomial ℤ) * (Polynomial.X - 1) ^ r := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : 3 * r ≤ n := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); omega
    simp [hr_le]
  rw [hsplit3]
  refine (Finset.sum_subset hsub_3 fun r _ hni ↦ ?_).symm
  have hgt : ¬ (3 * r ≤ n) := by
    intro hle
    exact hni (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_div_iff_mul_le (by omega) |>.mpr
      (by omega))))
  simp [hgt]

private lemma Icc_sub_range_eq (k m : ℕ) :
    Finset.Icc k m = (Finset.range (m + 1 - k)).map (addLeftEmbedding k) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨x - k, by omega, by omega⟩
  · rintro ⟨t, ht, rfl⟩; omega

/-- Exact values of `patternDist pattern132 n k` for `1 ≤ n ≤ 9` and `0 ≤ k ≤ 3`. -/
theorem table3_values :
    (patternDist pattern132 1 0 = 1 ∧ patternDist pattern132 2 0 = 3 ∧
     patternDist pattern132 3 0 = 14 ∧ patternDist pattern132 4 0 = 99 ∧
     patternDist pattern132 5 0 = 900 ∧ patternDist pattern132 6 0 = 9978 ∧
     patternDist pattern132 7 0 = 130455 ∧ patternDist pattern132 8 0 = 1965285 ∧
     patternDist pattern132 9 0 = 33522915) ∧
    (patternDist pattern132 1 1 = 0 ∧ patternDist pattern132 2 1 = 0 ∧
     patternDist pattern132 3 1 = 1 ∧ patternDist pattern132 4 1 = 6 ∧
     patternDist pattern132 5 1 = 45 ∧ patternDist pattern132 6 1 = 414 ∧
     patternDist pattern132 7 1 = 4635 ∧ patternDist pattern132 8 1 = 61110 ∧
     patternDist pattern132 9 1 = 927090) ∧
    (patternDist pattern132 1 2 = 0 ∧ patternDist pattern132 2 2 = 0 ∧
     patternDist pattern132 3 2 = 0 ∧ patternDist pattern132 4 2 = 0 ∧
     patternDist pattern132 5 2 = 0 ∧ patternDist pattern132 6 2 = 3 ∧
     patternDist pattern132 7 2 = 45 ∧ patternDist pattern132 8 2 = 630 ∧
     patternDist pattern132 9 2 = 9405) ∧
    (patternDist pattern132 1 3 = 0 ∧ patternDist pattern132 2 3 = 0 ∧
     patternDist pattern132 3 3 = 0 ∧ patternDist pattern132 4 3 = 0 ∧
     patternDist pattern132 5 3 = 0 ∧ patternDist pattern132 6 3 = 0 ∧
     patternDist pattern132 7 3 = 0 ∧ patternDist pattern132 8 3 = 0 ∧
     patternDist pattern132 9 3 = 15) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    apply Nat.cast_injective (R := ℤ)
    rw [patternDist_pattern132_eq_alternating_sum, Icc_sub_range_eq, Finset.sum_map]
    decide

end InclusionExclusionAndGF

end Papers.arxiv_2404_18802
