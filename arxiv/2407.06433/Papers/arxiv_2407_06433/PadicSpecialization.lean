module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. D. Sinclair, "Electrostatics on
   branching processes", arXiv:2407.06433, https://arxiv.org/abs/2407.06433, DOI:
   https://doi.org/10.1063/5.0315074. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06433.CanonicalEnsemble
public import Papers.arxiv_2407_06433.DeterministicQuadratic
public import Papers.arxiv_2407_06433.PadicHaar

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Two-Point Branching Specialization and Regular $q$-ary Gluing Symmetry

Formalizes the two main examples from Sections 4 and 5 of C. D. Sinclair, "Electrostatics on
branching processes" (`arXiv:2407.06433`, `randomtree.tex:264–285, 350–360`) under standard Lean
axioms:

1. **Two-point branching law (`randomtree.tex:264–285`)**: for $2 \le q$ and $0 < p \le 1$, the
   two-point offspring law $p_q = p$, $p_1 = 1 - p$ yields a $p$-independent recursion for
   $\overline{Z}_N(\beta)$ matching `regCanonicalPartition` $Z_q(N, \beta)$ for all $N \ge 0$ and
   $\beta \ge 0$, and hence matching the $p$-adic Haar integral over $\mathbb{Z}_q^N$ when $q$ is
   prime.
2. **Regular $q$-ary gluing symmetry (`randomtree.tex:350–360`)**: gluing two copies of the
   regular $q$-ary tree ($1 \le q$) exhibits $(q+1)$-fold sector symmetry
   `Option (Fin q) × DescendantChain ≃ DescendantChain (gluedGraph)` preserving both the uniform
   product inheritance measure and the modified ultrametric `gluedDelta`, yielding
   $\mathbb{E}[N_{\mathcal{P}}] = N / (q + 1)$ and an independent gluing proof of the regular
   $q$-ary and $p$-adic quadratic recurrences.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph Topology
open scoped ENNReal Nat

namespace Papers.arxiv_2407_06433

/-! ### 1. Two-point branching law matching regular $q$-ary and $\mathbb{Z}_q$ -/

section TwoPointExample

/-- Two-point offspring distribution giving mass `1 - p` to `1` and mass `p` to `q`. -/
def twoPointMeasure (q : ℕ) (p : ℝ) : Measure ℕ :=
  ENNReal.ofReal (1 - p) • Measure.dirac 1 + ENNReal.ofReal p • Measure.dirac q

theorem twoPointMeasure_def (q : ℕ) (p : ℝ) :
    twoPointMeasure q p =
      ENNReal.ofReal (1 - p) • Measure.dirac 1 +
        ENNReal.ofReal p • Measure.dirac q := by rfl

theorem isProbabilityMeasure_twoPointMeasure (q : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (twoPointMeasure q p) := ⟨by
  rw [twoPointMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]⟩

theorem twoPointMeasure_singleton_zero (q : ℕ) (hq : 1 ≤ q) (p : ℝ) :
    twoPointMeasure q p {0} = 0 := by
  have h10 : (1 : ℕ) ≠ 0 := one_ne_zero
  have hq0 : q ≠ 0 := Nat.ne_of_gt hq
  rw [twoPointMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton 0),
    Measure.dirac_apply' _ (measurableSet_singleton 0)]
  simp [Set.mem_singleton_iff, h10, hq0]

theorem twoPointMeasure_real_singleton_one (q : ℕ) (hq : 2 ≤ q) {p : ℝ} (hp1 : p ≤ 1) :
    (twoPointMeasure q p).real {1} = 1 - p := by
  have hq1 : q ≠ 1 := by omega
  rw [Measure.real, twoPointMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton 1),
    Measure.dirac_apply' _ (measurableSet_singleton 1)]
  simp [Set.mem_singleton_iff, hq1, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

theorem twoPointMeasure_singleton_one_ne_one (q : ℕ) (hq : 2 ≤ q) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) : twoPointMeasure q p {1} ≠ 1 := fun h ↦ by
  have hr : (twoPointMeasure q p).real {1} = 1 := by simp [Measure.real, h]
  rw [twoPointMeasure_real_singleton_one q hq hp1] at hr; linarith

theorem twoPointMeasure_real_singleton_q (q : ℕ) (hq : 2 ≤ q) {p : ℝ} (hp0 : 0 ≤ p) :
    (twoPointMeasure q p).real {q} = p := by
  have h1q : (1 : ℕ) ≠ q := by omega
  rw [Measure.real, twoPointMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton q),
    Measure.dirac_apply' _ (measurableSet_singleton q)]
  simp [Set.mem_singleton_iff, h1q, ENNReal.toReal_ofReal hp0]

private lemma twoPointMeasure_real_singleton_of_ne {q k : ℕ} (hk1 : k ≠ 1) (hkq : k ≠ q)
    (p : ℝ) : (twoPointMeasure q p).real {k} = 0 := by
  rw [Measure.real, twoPointMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton k),
    Measure.dirac_apply' _ (measurableSet_singleton k)]
  simp [Set.mem_singleton_iff, hk1.symm, hkq.symm]

/-- Expected branching power $\mathbb{E}[Q^{1 - N - \beta \binom{N}{2}}]$ under the two-point
offspring measure. -/
theorem twoPointMeasure_expected_pow (q : ℕ) (hq : 2 ≤ q) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (N : ℕ) (β : ℝ) :
    ∑' k : ℕ, (twoPointMeasure q p).real {k} * (k : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ)) =
      (1 - p) + p * (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ)) := by
  have hsupp : ∀ k ∉ ({1, q} : Finset ℕ), (twoPointMeasure q p).real {k} *
      (k : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ)) = 0 := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [twoPointMeasure_real_singleton_of_ne hk.1 hk.2 p, zero_mul]
  rw [tsum_eq_sum hsupp, Finset.sum_pair (by omega : (1 : ℕ) ≠ q),
    twoPointMeasure_real_singleton_one q hq hp1, twoPointMeasure_real_singleton_q q hq hp0,
    Nat.cast_one, Real.one_rpow, mul_one]

/-- Specialized recursion for `meanCanonicalPartition (twoPointMeasure q p)`, showing that the
`p` dependence cancels for `N ≥ 2` and `β ≥ 0`. -/
theorem meanCanonicalPartition_twoPoint_rec (q : ℕ) (hq : 2 ≤ q) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    meanCanonicalPartition (twoPointMeasure q p) N β =
      (1 - (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ)))⁻¹ *
        ∑ ν ∈ (compositions (Fin q) N).filter (fun ν ↦ ∀ k : Fin q, ν k ≠ N),
          ∏ k : Fin q, (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) *
            meanCanonicalPartition (twoPointMeasure q p) (ν k) β := by
  have : IsProbabilityMeasure (twoPointMeasure q p) :=
    isProbabilityMeasure_twoPointMeasure q hp0.le hp1
  have h0 : twoPointMeasure q p {0} = 0 := twoPointMeasure_singleton_zero q (by omega) p
  have hp1_ne : twoPointMeasure q p {1} ≠ 1 := twoPointMeasure_singleton_one_ne_one q hq hp0 hp1
  rw [meanCanonicalPartition_rec (twoPointMeasure q p) h0 hp1_ne hN hβ,
    twoPointMeasure_expected_pow q hq hp0.le hp1 N β]
  let S : ℕ → ℝ := fun k ↦
    ∑ ν ∈ (compositions (Fin k) N).filter (fun ν ↦ ∀ j : Fin k, ν j ≠ N),
      ∏ j : Fin k, (k : ℝ) ^ (-(ν j : ℝ) - β * ((ν j).choose 2 : ℝ)) *
        meanCanonicalPartition (twoPointMeasure q p) (ν j) β
  have hS1 : S 1 = 0 := Finset.sum_eq_zero fun ν hν ↦ by
    have hmem := Finset.mem_filter.mp hν
    have hsum : ∑ j : Fin 1, ν j = N := mem_compositions.mp hmem.1
    rw [Finset.univ_unique, Finset.sum_singleton] at hsum; exact (hmem.2 0 hsum).elim
  have hsupp : ∀ k ∉ ({1, q} : Finset ℕ), (twoPointMeasure q p).real {k} * S k = 0 := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [twoPointMeasure_real_singleton_of_ne hk.1 hk.2 p, zero_mul]
  have hnum : (∑' k : ℕ, (twoPointMeasure q p).real {k} * S k) = p * S q := by
    rw [tsum_eq_sum hsupp, Finset.sum_pair (by omega : (1 : ℕ) ≠ q), hS1, mul_zero, zero_add,
      twoPointMeasure_real_singleton_q q hq hp0.le]
  change (1 - ((1 - p) + p * (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ))))⁻¹ *
      (∑' k : ℕ, (twoPointMeasure q p).real {k} * S k) =
    (1 - (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ)))⁻¹ * S q
  rw [hnum, show 1 - ((1 - p) + p * (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ))) =
      p * (1 - (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ))) by ring, mul_inv]
  calc p⁻¹ * (1 - (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ)))⁻¹ * (p * S q)
      = (p⁻¹ * p) * ((1 - (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ)))⁻¹ * S q) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hp0.ne', one_mul]

/-- Sub-`N` recursion for `regCanonicalPartition`, obtained by isolating the `ν k = N` terms in
`regCanonicalPartition_rec`. -/
theorem regCanonicalPartition_rec_sub_N (q : ℕ) (hq : 2 ≤ q) {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 ≤ β) :
    regCanonicalPartition q (by omega) N β =
      (1 - (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ)))⁻¹ *
        ∑ ν ∈ (compositions (Fin q) N).filter (fun ν ↦ ∀ k : Fin q, ν k ≠ N),
          ∏ k : Fin q, (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) *
            regCanonicalPartition q (by omega) (ν k) β := by
  classical
  have hrec := regCanonicalPartition_rec q (by omega) N hβ
  have hexp : ∀ ν : Fin q → ℕ, (∏ k : Fin q, (q : ℝ) ^ (-β * ((ν k).choose 2 : ℝ) - (ν k : ℝ)) *
      regCanonicalPartition q (by omega) (ν k) β) =
      ∏ k : Fin q, (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) *
        regCanonicalPartition q (by omega) (ν k) β :=
    fun ν ↦ Finset.prod_congr rfl fun k _ ↦ by congr 2; ring
  simp_rw [hexp] at hrec
  rw [← Finset.sum_filter_add_sum_filter_not (compositions (Fin q) N)
    (fun ν ↦ ∃ k : Fin q, ν k = N)] at hrec
  let sC : Fin q → (Fin q → ℕ) := fun k₀ k ↦ if k = k₀ then N else 0
  have hbij : (∑ ν ∈ (compositions (Fin q) N).filter (fun ν ↦ ∃ k : Fin q, ν k = N),
        ∏ k : Fin q, (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) *
          regCanonicalPartition q (by omega) (ν k) β) =
      ∑ _ : Fin q, (q : ℝ) ^ (-(N : ℝ) - β * (N.choose 2 : ℝ)) *
        regCanonicalPartition q (by omega) N β := by
    symm; refine Finset.sum_bij (fun k₀ _ ↦ sC k₀) (fun k₀ _ ↦ by
      rw [Finset.mem_filter, mem_compositions]; exact ⟨by simp [sC], ⟨k₀, by simp [sC]⟩⟩)
      (fun k₁ _ k₂ _ h ↦ by
        have hev := congrFun h k₁; simp only [sC, ↓reduceIte] at hev
        by_contra hne; simp [hne] at hev; omega) (fun ν hν ↦ ?_) (fun k₀ _ ↦ ?_)
    · obtain ⟨hsum, k₀, hk₀⟩ := by simpa [mem_compositions] using hν
      refine ⟨k₀, Finset.mem_univ k₀, funext fun k ↦ ?_⟩
      dsimp only [sC]; split_ifs with hkk₀
      · exact (hkk₀ ▸ hk₀).symm
      · have hle := Finset.add_sum_erase Finset.univ ν (Finset.mem_univ k₀)
        have hz : ∑ j ∈ Finset.univ.erase k₀, ν j = 0 := by omega
        exact (Finset.sum_eq_zero_iff.mp hz k
          (Finset.mem_erase.mpr ⟨hkk₀, Finset.mem_univ _⟩)).symm
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
        Finset.prod_eq_one fun k hk ↦ by
          simp [sC, (Finset.mem_erase.mp hk).1, regCanonicalPartition_zero], mul_one]; simp [sC]
  have hqp : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hdiag : (∑ ν ∈ (compositions (Fin q) N).filter (fun ν ↦ ∃ k : Fin q, ν k = N),
        ∏ k : Fin q, (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) *
          regCanonicalPartition q (by omega) (ν k) β) =
      (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ)) *
        regCanonicalPartition q (by omega) N β := by
    rw [hbij, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
    congr 1; conv_lhs => lhs; rw [← Real.rpow_one (q : ℝ)]
    rw [← Real.rpow_add hqp]; congr 1; ring
  have hnot : (compositions (Fin q) N).filter (fun ν ↦ ¬ ∃ k : Fin q, ν k = N) =
      (compositions (Fin q) N).filter (fun ν ↦ ∀ k : Fin q, ν k ≠ N) := by ext ν; simp
  rw [hdiag, hnot] at hrec
  have hdiff : (1 - (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ))) *
      regCanonicalPartition q (by omega) N β =
      ∑ ν ∈ (compositions (Fin q) N).filter (fun ν ↦ ∀ k : Fin q, ν k ≠ N),
        ∏ k : Fin q, (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) *
          regCanonicalPartition q (by omega) (ν k) β := by linarith
  have hden_pos : 0 < 1 - (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ)) := by
    have he_le : 1 - (N : ℝ) - β * (N.choose 2 : ℝ) ≤ -1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have : 0 ≤ β * (N.choose 2 : ℝ) := mul_nonneg hβ (Nat.cast_nonneg _); linarith
    have hq_ge2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hpow_le : (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ)) ≤ 1 / 2 := calc
      (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ))
          ≤ (2 : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hq_ge2 (by linarith)
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he_le
      _ = 1 / 2 := by norm_num [Real.rpow_neg_one]
    linarith
  rw [← hdiff, ← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul]

/-- Equality between the mean canonical partition function for the two-point branching law
(`p_q = p`, `p_1 = 1 - p`) and the deterministic regular $q$-ary canonical partition function
for all `N : ℕ` and `0 ≤ β`. -/
theorem meanCanonicalPartition_twoPoint_eq_reg (q : ℕ) (hq : 2 ≤ q) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    meanCanonicalPartition (twoPointMeasure q p) N β = regCanonicalPartition q (by omega) N β := by
  have : IsProbabilityMeasure (twoPointMeasure q p) :=
    isProbabilityMeasure_twoPointMeasure q hp0.le hp1
  have h0 : twoPointMeasure q p {0} = 0 := twoPointMeasure_singleton_zero q (by omega) p
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases N with _ | _ | N
    · rw [meanCanonicalPartition_zero _ h0, regCanonicalPartition_zero]
    · rw [meanCanonicalPartition_one _ h0, regCanonicalPartition_one]
    · rw [meanCanonicalPartition_twoPoint_rec q hq hp0 hp1 (by omega) hβ,
        regCanonicalPartition_rec_sub_N q hq (by omega) hβ]
      congr 1; refine Finset.sum_congr rfl fun ν hν ↦ Finset.prod_congr rfl fun k _ ↦ ?_
      have hmem := Finset.mem_filter.mp hν
      have hle : ν k ≤ N + 2 := (mem_compositions.mp hmem.1) ▸
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
      rw [ih (ν k) (lt_of_le_of_ne hle (hmem.2 k))]

/-- Identification of the mean canonical partition function for the two-point branching law with
the $p$-adic Haar integral over $\mathbb{Z}_q^N$ when `q` is prime. -/
theorem meanCanonicalPartition_twoPoint_eq_padic_integral (q : ℕ) [Fact q.Prime] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    meanCanonicalPartition (twoPointMeasure q p) N β =
      (N ! : ℝ)⁻¹ * ∫ x : Fin N → ℤ_[q],
        ∏ r ∈ finPairs N, ‖x r.2 - x r.1‖ ^ β ∂(Measure.pi fun _ ↦ padicHaarMeasure q) := by
  rw [meanCanonicalPartition_twoPoint_eq_reg q (Fact.out : Nat.Prime q).two_le hp0 hp1 N hβ,
    regCanonicalPartition_eq_padic_integral q N β]

end TwoPointExample

/-! ### 2. Regular $q$-ary gluing symmetry and quadratic recurrence -/

section RegularGluingSymmetry

/-- Discrete measurable space on `Option (Fin q)`. -/
scoped instance instMeasurableSpaceOptionFin (q : ℕ) : MeasurableSpace (Option (Fin q)) := ⊤

/-- Discrete measurability on `Option (Fin q)`. -/
scoped instance instDiscreteMeasurableSpaceOptionFin (q : ℕ) :
    DiscreteMeasurableSpace (Option (Fin q)) := ⟨fun _ ↦ trivial⟩

/-- Uniform probability measure on `Option (Fin q)`, assigning mass `(q + 1)⁻¹` to each element.
-/
def optionFinUniform (q : ℕ) : Measure (Option (Fin q)) :=
  ((q : ℝ≥0∞) + 1)⁻¹ • Measure.count

theorem optionFinUniform_def (q : ℕ) :
    optionFinUniform q = ((q : ℝ≥0∞) + 1)⁻¹ • Measure.count := by rfl

theorem isProbabilityMeasure_optionFinUniform (q : ℕ) :
    IsProbabilityMeasure (optionFinUniform q) := ⟨by
  rw [optionFinUniform_def, smul_apply, smul_eq_mul, Measure.count_apply MeasurableSet.univ,
    Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_option, Fintype.card_fin]
  push_cast; exact ENNReal.inv_mul_cancel (by positivity) (by simp)⟩

@[simp]
theorem optionFinUniform_singleton (q : ℕ) (i : Option (Fin q)) :
    optionFinUniform q {i} = ((q : ℝ≥0∞) + 1)⁻¹ := by
  rw [optionFinUniform_def, smul_apply, smul_eq_mul,
    Measure.count_apply (measurableSet_singleton i), Set.encard_singleton,
    ENat.toENNReal_one, mul_one]

private abbrev regG (q : ℕ) := isTree_aliveTreeGraph (regularTreeConfig q)
private abbrev regO (q : ℕ) := aliveRoot (regularTreeConfig q)
private abbrev regHne (q : ℕ) (hq : 1 ≤ q) := regularChildren_nonempty q hq
private abbrev regChain (q : ℕ) := DescendantChain (regG q) (regO q)
private abbrev regU (q : ℕ) := isTree_gluedGraph (regG q) (regG q) (regO q) (regO q)
private abbrev regUO (q : ℕ) :=
  gluedRoot (VP := ulamHarrisAliveSet (regularTreeConfig q)) (regO q)
private abbrev regUHne (q : ℕ) (hq : 1 ≤ q) :=
  gluedChildren_nonempty (regO q) (regO q) (regG q) (regG q) (regHne q hq) (regHne q hq)
private abbrev regUChain (q : ℕ) := DescendantChain (regU q) (regUO q)
private abbrev regInl (q : ℕ) := gluedInlEmb (regO q) (regO q) (regG q) (regG q)
private abbrev regInr (q : ℕ) := gluedInrEmb (regO q) (regO q) (regG q) (regG q)
private abbrev regMu (q : ℕ) (hq : 1 ≤ q) := inheritanceMeasure (regG q) (regO q) (regHne q hq)
private abbrev regUMu (q : ℕ) (hq : 1 ≤ q) :=
  inheritanceMeasure (regU q) (regUO q) (regUHne q hq)
private abbrev regDelta (q : ℕ) (hq : 1 ≤ q) :=
  gluedDelta (regG q) (regG q) (regO q) (regO q) (regHne q hq) (regHne q hq)
private abbrev regPart (q : ℕ) (hq : 1 ≤ q) :=
  gluedCanonicalPartition (regG q) (regG q) (regO q) (regO q) (regHne q hq) (regHne q hq)
private abbrev regNumInP (q N : ℕ) := numInP (regG q) (regG q) (regO q) (regO q) (N := N)
private abbrev regExpP (q : ℕ) (hq : 1 ≤ q) :=
  expectedNumInP (regG q) (regG q) (regO q) (regO q) (regHne q hq) (regHne q hq)

private lemma ulamHarrisAlive_regular_cons (q k : ℕ) (hk : k < q) (u : List ℕ)
    (hu : u ∈ ulamHarrisAliveSet (regularTreeConfig q)) :
    k :: u ∈ ulamHarrisAliveSet (regularTreeConfig q) := by
  rw [mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_cons]
  have hshift : ulamHarrisShift [k] (regularTreeConfig q) = regularTreeConfig q := rfl
  have hreg0 : regularTreeConfig q [] = q := rfl
  rw [hshift, hreg0, Bool.and_eq_true]
  exact ⟨decide_eq_true hk, hu⟩

private lemma ulamHarrisAlive_regular_tail (q : ℕ) {l : List ℕ}
    (hl : l ∈ ulamHarrisAliveSet (regularTreeConfig q)) :
    l.tail ∈ ulamHarrisAliveSet (regularTreeConfig q) := by
  cases l with
  | nil => exact nil_mem_ulamHarrisAliveSet _
  | cons a u =>
    rw [mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_cons, Bool.and_eq_true] at hl; exact hl.2

private def regChildVert (q : ℕ) (k : Fin q) : ulamHarrisAliveSet (regularTreeConfig q) :=
  ⟨[k.1], mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨nil_mem_ulamHarrisAliveSet _, k.2⟩⟩

private def regChildChainEmb (q : ℕ) (k : Fin q) (c : regChain q) : regChain q where
  vert
    | 0 => regO q
    | n + 1 => ⟨k.1 :: (c.vert n).1, ulamHarrisAlive_regular_cons q k.1 k.2 _ (c.vert n).2⟩
  vert_zero := rfl
  isChild_succ
    | 0 => (ulamHarris_isChild_iff (regularTreeConfig q) _ _).mpr ⟨k.1, k.2, by
      change k.1 :: (c.vert 0).1 = (regO q).1 ++ [k.1]; rw [c.vert_zero, aliveRoot_coe]; rfl⟩
    | n + 1 => by
      obtain ⟨i, hi, heq⟩ := (ulamHarris_isChild_iff (regularTreeConfig q) _ _).mp
        (c.isChild_succ n)
      refine (ulamHarris_isChild_iff (regularTreeConfig q) _ _).mpr ⟨i, hi, ?_⟩
      change k.1 :: (c.vert (n + 1)).1 = (k.1 :: (c.vert n).1) ++ [i]; rw [heq]; rfl

private lemma regChildChainEmb_vert_zero (q : ℕ) (k : Fin q) (c : regChain q) :
    (regChildChainEmb q k c).vert 0 = regO q := rfl

private lemma regChildChainEmb_vert_succ (q : ℕ) (k : Fin q) (c : regChain q) (n : ℕ) :
    ((regChildChainEmb q k c).vert (n + 1)).1 = k.1 :: (c.vert n).1 := rfl

private lemma regChildChainEmb_injective (q : ℕ) (k : Fin q) :
    Function.Injective (regChildChainEmb q k) := fun _ _ h ↦ by
  ext1; funext n; exact Subtype.ext (List.cons.inj (congrArg (fun d ↦ (d.vert (n + 1)).1) h)).2

private def regRootSectorEquiv (q : ℕ) : Fin q × regChain q ≃ regChain q where
  toFun p := regChildChainEmb q p.1 p.2
  invFun c :=
    have hk : (c.vert 1).1.headD 0 < q ∧ (c.vert 1).1 = [(c.vert 1).1.headD 0] := by
      obtain ⟨i, hi, heq⟩ := (ulamHarris_isChild_iff (regularTreeConfig q) _ _).mp
        (c.isChild_succ 0)
      have heq' : (c.vert 1).1 = [i] := by simpa [c.vert_zero] using heq
      rw [heq']; exact ⟨hi, rfl⟩
    (⟨(c.vert 1).1.headD 0, hk.1⟩,
      { vert := fun n ↦ ⟨(c.vert (n + 1)).1.tail,
          ulamHarrisAlive_regular_tail q (c.vert (n + 1)).2⟩
        vert_zero := Subtype.ext (by change (c.vert 1).1.tail = []; rw [hk.2]; rfl)
        isChild_succ := fun n ↦ by
          obtain ⟨i, hi, heq⟩ := (ulamHarris_isChild_iff (regularTreeConfig q) _ _).mp
            (c.isChild_succ (n + 1))
          refine (ulamHarris_isChild_iff (regularTreeConfig q) _ _).mpr ⟨i, hi, ?_⟩
          have hne_nil : (c.vert (n + 1)).1 ≠ [] := fun hnil ↦ by
            have hlen : (c.vert (n + 1)).1.length = n + 1 := by
              rw [← dist_aliveRoot, ← vertexLength_def, c.vertexLength_vert]
            simp [hnil] at hlen
          change (c.vert (n + 2)).1.tail = (c.vert (n + 1)).1.tail ++ [i]
          rw [heq, List.tail_append_of_ne_nil hne_nil] })
  left_inv p := by
    rcases p with ⟨⟨k, hk⟩, c⟩
    refine Prod.ext (Fin.ext rfl) ?_
    ext1; funext n; exact Subtype.ext rfl
  right_inv c := by
    ext1; funext n
    rcases n with _ | n
    · exact c.vert_zero.symm
    · apply Subtype.ext
      have hhead : ∀ m : ℕ, (c.vert (m + 1)).1 =
          (c.vert 1).1.headD 0 :: (c.vert (m + 1)).1.tail := fun m ↦ by
        induction m with
        | zero =>
          obtain ⟨i, _, heq⟩ := (ulamHarris_isChild_iff (regularTreeConfig q) _ _).mp
            (c.isChild_succ 0)
          have heq' : (c.vert 1).1 = [i] := by simpa [c.vert_zero] using heq
          simp [heq']
        | succ m ih =>
          obtain ⟨i, _, heq⟩ := (ulamHarris_isChild_iff (regularTreeConfig q) _ _).mp
            (c.isChild_succ (m + 1))
          have hne_nil : (c.vert (m + 1)).1 ≠ [] := fun hnil ↦ by
            have hlen : (c.vert (m + 1)).1.length = m + 1 := by
              rw [← dist_aliveRoot, ← vertexLength_def, c.vertexLength_vert]
            simp [hnil] at hlen
          rw [heq, List.tail_append_of_ne_nil hne_nil, ← List.cons_append, ← ih]
      exact (hhead n).symm

/-- Canonical $(q + 1)$-sector symmetry equivalence `Option (Fin q) × DescendantChain hG o ≃
DescendantChain (isTree_gluedGraph hG hG o o) (gluedRoot o)` sending `none` to `gluedInrEmb` and
`some k` to `gluedInlEmb ∘ regChildChainEmb q k`. -/
def regGluedEquiv (q : ℕ) :
    Option (Fin q) × DescendantChain (isTree_aliveTreeGraph (regularTreeConfig q))
        (aliveRoot (regularTreeConfig q)) ≃
      DescendantChain
        (isTree_gluedGraph (isTree_aliveTreeGraph (regularTreeConfig q))
          (isTree_aliveTreeGraph (regularTreeConfig q))
          (aliveRoot (regularTreeConfig q)) (aliveRoot (regularTreeConfig q)))
        (gluedRoot (aliveRoot (regularTreeConfig q))) where
  toFun
    | (none, c) => regInr q c
    | (some k, c) => regInl q (regChildChainEmb q k c)
  invFun d :=
    match (gluedSumEquiv (regO q) (regO q) (regG q) (regG q)).symm d with
    | .inr c => (none, c)
    | .inl c => let kc := (regRootSectorEquiv q).symm c; (some kc.1, kc.2)
  left_inv
    | (none, c) => by simp
    | (some k, c) => by
      simp only [gluedSumEquiv_symm_inl]
      change (some ((regRootSectorEquiv q).symm (regRootSectorEquiv q (k, c))).1,
        ((regRootSectorEquiv q).symm (regRootSectorEquiv q (k, c))).2) = (some k, c)
      rw [(regRootSectorEquiv q).symm_apply_apply]
  right_inv d := by
    let g := gluedSumEquiv (regO q) (regO q) (regG q) (regG q)
    cases h : g.symm d with
    | inr c =>
      have hd : d = regInr q c := by simpa [g] using g.symm_apply_eq.mp h
      simpa [h, g] using hd.symm
    | inl c =>
      have hd : d = regInl q c := by simpa [g] using g.symm_apply_eq.mp h
      simpa [h, g] using hd ▸ congrArg (regInl q) ((regRootSectorEquiv q).apply_symm_apply c)

@[simp]
theorem regGluedEquiv_none (q : ℕ)
    (c : DescendantChain (isTree_aliveTreeGraph (regularTreeConfig q))
      (aliveRoot (regularTreeConfig q))) :
    regGluedEquiv q (none, c) =
      gluedInrEmb (aliveRoot (regularTreeConfig q)) (aliveRoot (regularTreeConfig q))
        (isTree_aliveTreeGraph (regularTreeConfig q))
        (isTree_aliveTreeGraph (regularTreeConfig q)) c := by rfl

private lemma regGluedEquiv_some (q : ℕ) (k : Fin q) (c : regChain q) :
    regGluedEquiv q (some k, c) = regInl q (regChildChainEmb q k c) := by rfl

private lemma regChildChainEmb_preimage_sectorCylinder (q : ℕ) (k : Fin q)
    (v : ulamHarrisAliveSet (regularTreeConfig q)) :
    regChildChainEmb q k ⁻¹' sectorCylinder (regG q) (regO q) v =
      if v.1 = [] then Set.univ
      else if v.1.headD 0 = k.1 then
        sectorCylinder (regG q) (regO q) ⟨v.1.tail, ulamHarrisAlive_regular_tail q v.2⟩
      else ∅ := by
  ext c
  rcases v with ⟨vl, hv⟩
  cases vl with
  | nil =>
    have hvo : (⟨[], hv⟩ : ulamHarrisAliveSet (regularTreeConfig q)) = regO q :=
      Subtype.ext (by rw [aliveRoot_coe])
    simp [hvo]
  | cons j u =>
    simp only [Set.mem_preimage, mem_sectorCylinder_iff, DescendantChain.appearsIn_def,
      List.cons_ne_nil, ↓reduceIte]
    split_ifs with hj
    · rw [mem_sectorCylinder_iff, DescendantChain.appearsIn_def]
      have hj' : j = k.1 := by simpa using hj
      refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ⟨m + 1, Subtype.ext ?_⟩⟩
      · cases n with
        | zero =>
          have h0 := congrArg (fun x ↦ x.1) hn
          rw [regChildChainEmb_vert_zero, aliveRoot_coe] at h0; exact absurd h0 (by simp)
        | succ m =>
          have hm := congrArg (fun x ↦ x.1) hn; rw [regChildChainEmb_vert_succ] at hm
          exact ⟨m, Subtype.ext (List.cons.inj hm).2⟩
      · rw [regChildChainEmb_vert_succ, congrArg Subtype.val hm]
        exact congrArg₂ (· :: ·) hj'.symm rfl
    · simp only [Set.mem_empty_iff_false, iff_false]
      have hj' : j ≠ k.1 := by simpa using hj
      rintro ⟨n, hn⟩
      cases n with
      | zero =>
        have h0 := congrArg (fun x ↦ x.1) hn
        rw [regChildChainEmb_vert_zero, aliveRoot_coe] at h0; exact absurd h0 (by simp)
      | succ m =>
        have hm := congrArg (fun x ↦ x.1) hn; rw [regChildChainEmb_vert_succ] at hm
        exact hj' (List.cons.inj hm).1.symm

private lemma measurable_regChildChainEmb (q : ℕ) (k : Fin q) :
    Measurable (regChildChainEmb q k) := by
  refine Continuous.measurable (continuous_generateFrom_iff.mpr ?_)
  rintro s ⟨v, rfl⟩
  rw [regChildChainEmb_preimage_sectorCylinder q k v]
  split_ifs <;> first | exact isOpen_univ | exact isOpen_sectorCylinder _ _ _ | exact isOpen_empty

theorem measurable_regGluedEquiv (q : ℕ) : Measurable (regGluedEquiv q) := by
  intro s hs
  have hpre : regGluedEquiv q ⁻¹' s = ({none} ×ˢ (regInr q ⁻¹' s)) ∪
      ⋃ k : Fin q, {some k} ×ˢ ((fun c ↦ regInl q (regChildChainEmb q k c)) ⁻¹' s) := by
    ext ⟨i, c⟩; cases i <;> simp [regGluedEquiv_some]
  rw [hpre]
  exact MeasurableSet.union
    ((measurableSet_singleton none).prod (hs.preimage (measurable_gluedInrEmb _ _ _ _)))
    (MeasurableSet.iUnion fun k ↦ (measurableSet_singleton (some k)).prod
      (hs.preimage ((measurable_gluedInlEmb _ _ _ _).comp (measurable_regChildChainEmb q k))))

private lemma regGluedEquiv_symm_fst_preimage (q : ℕ) (i : Option (Fin q)) :
    (fun d ↦ ((regGluedEquiv q).symm d).1) ⁻¹' {i} =
      match i with
      | none => sectorCylinder (regU q) (regUO q) (.inr (regO q))
      | some k => sectorCylinder (regU q) (regUO q) (.inl (regChildVert q k)) := by
  ext d; obtain ⟨⟨j, c⟩, rfl⟩ := (regGluedEquiv q).surjective d
  rw [Set.mem_preimage, Set.mem_singleton_iff, (regGluedEquiv q).symm_apply_apply]
  cases i with
  | none =>
    rw [← range_gluedInrEmb_eq_sectorCylinder (regO q) (regO q) (regG q) (regG q)]
    cases j with
    | none => simp
    | some k =>
      simp only [regGluedEquiv_some, reduceCtorEq, false_iff]
      exact Set.disjoint_left.mp (disjoint_range_gluedInlEmb_gluedInrEmb _ _ _ _) ⟨_, rfl⟩
  | some k =>
    cases j with
    | none =>
      simp only [regGluedEquiv_none, reduceCtorEq, false_iff, mem_sectorCylinder_iff,
        DescendantChain.appearsIn_def]
      rintro ⟨n, hn⟩; cases n with
      | zero =>
        rw [gluedInrEmb_vert_zero] at hn
        have h0 := congrArg (fun x ↦ x.1) (Sum.inl.inj hn)
        rw [aliveRoot_coe] at h0; simp [regChildVert] at h0
      | succ m => rw [gluedInrEmb_vert_succ] at hn; exact Sum.inr_ne_inl hn
    | some j =>
      simp only [regGluedEquiv_some, Option.some.injEq, mem_sectorCylinder_iff,
        DescendantChain.appearsIn_def]
      refine ⟨?_, fun ⟨n, hn⟩ ↦ ?_⟩
      · rintro rfl; refine ⟨1, ?_⟩
        rw [gluedInlEmb_vert]; exact congrArg Sum.inl (Subtype.ext (by
          rw [regChildChainEmb_vert_succ, regChildVert, c.vert_zero, aliveRoot_coe]))
      · rw [gluedInlEmb_vert] at hn; have hn' := Sum.inl.inj hn
        cases n with
        | zero =>
          rw [regChildChainEmb_vert_zero] at hn'
          have h0 := congrArg (fun x ↦ x.1) hn'
          rw [aliveRoot_coe] at h0; simp [regChildVert] at h0
        | succ m =>
          have hm := congrArg (fun x ↦ x.1) hn'; rw [regChildChainEmb_vert_succ] at hm
          exact Fin.ext (List.cons.inj hm).1

private lemma regGluedEquiv_symm_snd_preimage (q : ℕ)
    (v : ulamHarrisAliveSet (regularTreeConfig q)) :
    (fun d ↦ ((regGluedEquiv q).symm d).2) ⁻¹' sectorCylinder (regG q) (regO q) v =
      sectorCylinder (regU q) (regUO q) (.inr v) ∪
        ⋃ k : Fin q, sectorCylinder (regU q) (regUO q)
          (.inl ⟨k.1 :: v.1, ulamHarrisAlive_regular_cons q k.1 k.2 v.1 v.2⟩) := by
  ext d; obtain ⟨⟨j, c⟩, rfl⟩ := (regGluedEquiv q).surjective d
  rw [Set.mem_preimage, (regGluedEquiv q).symm_apply_apply]
  cases j with
  | none =>
    simp only [regGluedEquiv_none, Set.mem_union, Set.mem_iUnion, mem_sectorCylinder_iff,
      DescendantChain.appearsIn_def]
    refine ⟨fun ⟨n, hn⟩ ↦ Or.inl ⟨n + 1, by rw [gluedInrEmb_vert_succ, hn]⟩, ?_⟩
    rintro (⟨n, hn⟩ | ⟨k, n, hn⟩)
    · cases n with
      | zero => rw [gluedInrEmb_vert_zero] at hn; exact absurd hn Sum.inl_ne_inr
      | succ m => rw [gluedInrEmb_vert_succ] at hn; exact ⟨m, Sum.inr.inj hn⟩
    · cases n with
      | zero =>
        rw [gluedInrEmb_vert_zero] at hn
        have h0 := congrArg (fun x ↦ x.1) (Sum.inl.inj hn)
        rw [aliveRoot_coe] at h0; exact absurd h0 (by simp)
      | succ m => rw [gluedInrEmb_vert_succ] at hn; exact absurd hn Sum.inr_ne_inl
  | some j =>
    simp only [regGluedEquiv_some, Set.mem_union, Set.mem_iUnion, mem_sectorCylinder_iff,
      DescendantChain.appearsIn_def]
    refine ⟨fun ⟨n, hn⟩ ↦ Or.inr ⟨j, n + 1, ?_⟩, ?_⟩
    · rw [gluedInlEmb_vert]
      exact congrArg Sum.inl (Subtype.ext (by
        rw [regChildChainEmb_vert_succ, congrArg Subtype.val hn]))
    · rintro (⟨n, hn⟩ | ⟨k, n, hn⟩)
      · rw [gluedInlEmb_vert] at hn; exact absurd hn Sum.inl_ne_inr
      · rw [gluedInlEmb_vert] at hn; have hn' := Sum.inl.inj hn
        cases n with
        | zero =>
          rw [regChildChainEmb_vert_zero] at hn'
          have h0 := congrArg (fun x ↦ x.1) hn'
          rw [aliveRoot_coe] at h0; exact absurd h0 (by simp)
        | succ m =>
          have hm := congrArg (fun x ↦ x.1) hn'; rw [regChildChainEmb_vert_succ] at hm
          exact ⟨m, Subtype.ext (List.cons.inj hm).2⟩

theorem measurable_regGluedEquiv_symm (q : ℕ) : Measurable (regGluedEquiv q).symm := by
  have h1 : Measurable fun d ↦ ((regGluedEquiv q).symm d).1 := fun s _ ↦ by
    rw [show (fun d ↦ ((regGluedEquiv q).symm d).1) ⁻¹' s =
        ⋃ i ∈ s, (fun d ↦ ((regGluedEquiv q).symm d).1) ⁻¹' {i} by ext; simp]
    refine MeasurableSet.biUnion s.to_countable fun i _ ↦ ?_
    rw [regGluedEquiv_symm_fst_preimage q i]
    cases i <;> exact measurableSet_sectorCylinder _ _ _
  have h2 : Measurable fun d ↦ ((regGluedEquiv q).symm d).2 := by
    refine measurable_generateFrom ?_
    rintro _ ⟨v, rfl⟩; rw [regGluedEquiv_symm_snd_preimage q v]
    exact (measurableSet_sectorCylinder _ _ _).union
      (MeasurableSet.iUnion fun _ ↦ measurableSet_sectorCylinder _ _ _)
  exact h1.prodMk h2

/-- The symmetry equivalence `regGluedEquiv q` pushes `(optionFinUniform q).prod μ_reg` forward
to `inheritanceMeasure` on the glued regular $q$-ary tree. -/
theorem inheritanceMeasure_glued_eq_map_regGluedEquiv (q : ℕ) (hq : 1 ≤ q) :
    ((optionFinUniform q).prod
        (inheritanceMeasure (isTree_aliveTreeGraph (regularTreeConfig q))
          (aliveRoot (regularTreeConfig q)) (regularChildren_nonempty q hq))).map
      (regGluedEquiv q) =
      inheritanceMeasure
        (isTree_gluedGraph (isTree_aliveTreeGraph (regularTreeConfig q))
          (isTree_aliveTreeGraph (regularTreeConfig q))
          (aliveRoot (regularTreeConfig q)) (aliveRoot (regularTreeConfig q)))
        (gluedRoot (aliveRoot (regularTreeConfig q)))
        (gluedChildren_nonempty (aliveRoot (regularTreeConfig q))
          (aliveRoot (regularTreeConfig q)) (isTree_aliveTreeGraph (regularTreeConfig q))
          (isTree_aliveTreeGraph (regularTreeConfig q))
          (regularChildren_nonempty q hq) (regularChildren_nonempty q hq)) := by
  have : IsProbabilityMeasure (optionFinUniform q) := isProbabilityMeasure_optionFinUniform q
  have : IsProbabilityMeasure ((optionFinUniform q).prod (regMu q hq)) := inferInstance
  have : IsProbabilityMeasure (((optionFinUniform q).prod (regMu q hq)).map (regGluedEquiv q)) :=
    ⟨by rw [Measure.map_apply (measurable_regGluedEquiv q) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  refine inheritanceMeasure_eq_of_cylinder (regU q) (regUO q) (regUHne q hq) _ fun w ↦ ?_
  rw [Measure.map_apply (measurable_regGluedEquiv q) (measurableSet_sectorCylinder (regU q) _ w)]
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_top : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  rcases w with v | w'
  · by_cases hv : v = regO q
    · rw [hv, ← gluedRoot_eq (VP := _) (regO q), sectorCylinder_root, Set.preimage_univ,
        measure_univ, measure_univ]
    · obtain ⟨k, u, hvu⟩ := List.exists_cons_of_ne_nil (fun hnil ↦
        hv (Subtype.ext (hnil.trans (by rw [aliveRoot_coe]))))
      have hk : k < q := by
        have hv2 := v.2
        rw [hvu, mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_cons, Bool.and_eq_true,
          decide_eq_true_eq] at hv2; exact hv2.1
      let k' : Fin q := ⟨k, hk⟩
      let u' : ulamHarrisAliveSet (regularTreeConfig q) := ⟨u, by
        have htail := ulamHarrisAlive_regular_tail q v.2; rwa [hvu, List.tail_cons] at htail⟩
      have hpre : regGluedEquiv q ⁻¹' sectorCylinder (regU q) (regUO q) (.inl v) =
          {some k'} ×ˢ sectorCylinder (regG q) (regO q) u' := by
        ext ⟨i, c⟩; cases i with
        | none =>
          simp only [Set.mem_preimage, regGluedEquiv_none, Set.mem_prod, Set.mem_singleton_iff,
            reduceCtorEq, false_and, iff_false, mem_sectorCylinder_iff,
            DescendantChain.appearsIn_def]
          rintro ⟨n, hn⟩; cases n with
          | zero => rw [gluedInrEmb_vert_zero] at hn; exact hv (Sum.inl.inj hn).symm
          | succ m => rw [gluedInrEmb_vert_succ] at hn; exact Sum.inr_ne_inl hn
        | some j =>
          simp only [Set.mem_preimage, regGluedEquiv_some, Set.mem_prod, Set.mem_singleton_iff,
            Option.some.injEq, mem_sectorCylinder_iff, DescendantChain.appearsIn_def]
          refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨hj, m, hm⟩ ↦ ⟨m + 1, ?_⟩⟩
          · rw [gluedInlEmb_vert] at hn; have hn' := Sum.inl.inj hn
            cases n with
            | zero => rw [regChildChainEmb_vert_zero] at hn'; exact absurd hn'.symm hv
            | succ m =>
              have hm := congrArg (fun x ↦ x.1) hn'; rw [regChildChainEmb_vert_succ, hvu] at hm
              exact ⟨Fin.ext (List.cons.inj hm).1, ⟨m, Subtype.ext (List.cons.inj hm).2⟩⟩
          · subst hj; rw [gluedInlEmb_vert]
            exact congrArg Sum.inl (Subtype.ext (by
              rw [regChildChainEmb_vert_succ, hvu, congrArg Subtype.val hm]))
      have hsub : sectorCylinder (regU q) (regUO q) (.inl v) ⊆ Set.range (regInl q) := by
        intro d hd
        rcases Set.eq_univ_iff_forall.mp
            (range_gluedInlEmb_union_range_gluedInrEmb (regO q) (regO q) (regG q) (regG q)) d
          with hl | ⟨c, rfl⟩
        · exact hl
        · obtain ⟨n, hn⟩ := hd; cases n with
          | zero => rw [gluedInrEmb_vert_zero] at hn; exact absurd (Sum.inl.inj hn).symm hv
          | succ m => rw [gluedInrEmb_vert_succ] at hn; exact absurd hn Sum.inr_ne_inl
      have hpre_inl : regInl q ⁻¹' sectorCylinder (regU q) (regUO q) (.inl v) =
          sectorCylinder (regG q) (regO q) v := by
        ext c; simp [mem_sectorCylinder_iff, DescendantChain.appearsIn_def]
      have hlen : v.1.length = u'.1.length + 1 := by simp [u', hvu]
      rw [hpre, Measure.prod_prod, optionFinUniform_singleton,
        regular_inheritanceMeasure_sectorCylinder q hq u', ← Set.inter_eq_left.mpr hsub,
        ← Measure.restrict_apply (measurableSet_sectorCylinder (regU q) _ _),
        inheritanceMeasure_glued_restrict_inl (regO q) (regO q) (regG q) (regG q)
          (regHne q hq) (regHne q hq), regularChildrenFinset_card q (regO q),
        smul_apply, smul_eq_mul, Measure.map_apply (measurable_gluedInlEmb _ _ _ _)
          (measurableSet_sectorCylinder (regU q) _ _), hpre_inl,
        regular_inheritanceMeasure_sectorCylinder q hq v, hlen, pow_succ', div_eq_mul_inv,
        mul_assoc, mul_left_comm ((q : ℝ≥0∞) + 1)⁻¹, ← mul_assoc (q : ℝ≥0∞),
        ENNReal.mul_inv_cancel hq0 hq_top, one_mul, mul_comm ((q : ℝ≥0∞) + 1)⁻¹]
  · have hpre : regGluedEquiv q ⁻¹' sectorCylinder (regU q) (regUO q) (.inr w') =
        {none} ×ˢ sectorCylinder (regG q) (regO q) w' := by
      ext ⟨i, c⟩; cases i with
      | none =>
        simp only [Set.mem_preimage, regGluedEquiv_none, Set.mem_prod, Set.mem_singleton_iff,
          true_and, mem_sectorCylinder_iff, DescendantChain.appearsIn_def]
        refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ⟨m + 1, by rw [gluedInrEmb_vert_succ, hm]⟩⟩
        cases n with
        | zero => rw [gluedInrEmb_vert_zero] at hn; exact absurd hn Sum.inl_ne_inr
        | succ m => rw [gluedInrEmb_vert_succ] at hn; exact ⟨m, Sum.inr.inj hn⟩
      | some j =>
        simp only [Set.mem_preimage, regGluedEquiv_some, Set.mem_prod, Set.mem_singleton_iff,
          reduceCtorEq, false_and, iff_false, mem_sectorCylinder_iff,
          DescendantChain.appearsIn_def]
        rintro ⟨n, hn⟩; rw [gluedInlEmb_vert] at hn; exact Sum.inl_ne_inr hn
    have hsub : sectorCylinder (regU q) (regUO q) (.inr w') ⊆ Set.range (regInr q) := by
      intro d hd
      rcases Set.eq_univ_iff_forall.mp
          (range_gluedInlEmb_union_range_gluedInrEmb (regO q) (regO q) (regG q) (regG q)) d
        with ⟨c, rfl⟩ | hr
      · obtain ⟨n, hn⟩ := hd; rw [gluedInlEmb_vert] at hn; exact absurd hn Sum.inl_ne_inr
      · exact hr
    have hpre_inr : regInr q ⁻¹' sectorCylinder (regU q) (regUO q) (.inr w') =
        sectorCylinder (regG q) (regO q) w' := by
      ext c; simp only [Set.mem_preimage, mem_sectorCylinder_iff, DescendantChain.appearsIn_def]
      refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ⟨m + 1, by rw [gluedInrEmb_vert_succ, hm]⟩⟩
      cases n with
      | zero => rw [gluedInrEmb_vert_zero] at hn; exact absurd hn Sum.inl_ne_inr
      | succ m => rw [gluedInrEmb_vert_succ] at hn; exact ⟨m, Sum.inr.inj hn⟩
    rw [hpre, Measure.prod_prod, optionFinUniform_singleton,
      regular_inheritanceMeasure_sectorCylinder q hq w', ← Set.inter_eq_left.mpr hsub,
      ← Measure.restrict_apply (measurableSet_sectorCylinder (regU q) _ _),
      inheritanceMeasure_glued_restrict_inr (regO q) (regO q) (regG q) (regG q)
        (regHne q hq) (regHne q hq), regularChildrenFinset_card q (regO q), smul_apply,
      smul_eq_mul, Measure.map_apply (measurable_gluedInrEmb _ _ _ _)
        (measurableSet_sectorCylinder (regU q) _ _), hpre_inr,
      regular_inheritanceMeasure_sectorCylinder q hq w']

private lemma treeDist_regular_one (c₁ c₂ : regChain 1) :
    treeDist (regG 1) (regO 1) (regHne 1 le_rfl) c₁ c₂ = 1 := by
  rw [treeDist_def]
  have hset : {r : ℝ | ∃ v, c₁ ∈ sectorCylinder _ _ v ∧ c₂ ∈ sectorCylinder _ _ v ∧
      r = (regMu 1 le_rfl).real (sectorCylinder _ _ v)} = {1} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨v, _, _, hrv⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [hrv, regular_inheritanceMeasure_real_sectorCylinder 1 le_rfl]; simp
    · refine ⟨regO 1, by simp, by simp, ?_⟩
      rw [h, regular_inheritanceMeasure_real_sectorCylinder 1 le_rfl]; simp
  rw [hset, csInf_singleton]

private lemma lcaDepth_regChildChainEmb (q : ℕ) (k : Fin q) {c₁ c₂ : regChain q}
    (hne : c₁ ≠ c₂) :
    lcaDepth (regG q) (regO q) ((regChildChainEmb_injective q k).ne hne) =
      lcaDepth (regG q) (regO q) hne + 1 := by
  let hne' : regChildChainEmb q k c₁ ≠ regChildChainEmb q k c₂ :=
    (regChildChainEmb_injective q k).ne hne
  let d := lcaDepth (regG q) (regO q) hne
  have heq_m : ∀ m ≤ d + 1,
      (regChildChainEmb q k c₁).vert m = (regChildChainEmb q k c₂).vert m := by
    intro m hm
    cases m with
    | zero =>
      exact (regChildChainEmb_vert_zero q k c₁).trans (regChildChainEmb_vert_zero q k c₂).symm
    | succ j =>
      apply Subtype.ext; rw [regChildChainEmb_vert_succ, regChildChainEmb_vert_succ,
        vert_eq_of_le_lcaDepth (regG q) (regO q) hne (by omega : j ≤ d)]
  have hge : d + 1 ≤ lcaDepth (regG q) (regO q) hne' := by
    by_contra hlt; push Not at hlt
    exact lcaVert_succ_ne (regG q) (regO q) hne' (heq_m (lcaDepth (regG q) (regO q) hne' + 1) hlt)
  have hlt : lcaDepth (regG q) (regO q) hne' < d + 2 := by
    by_contra hge2; push Not at hge2
    have hm := congrArg (fun x ↦ x.1) (vert_eq_of_le_lcaDepth (regG q) (regO q) hne' hge2)
    rw [regChildChainEmb_vert_succ, regChildChainEmb_vert_succ] at hm
    exact lcaVert_succ_ne (regG q) (regO q) hne (Subtype.ext (List.cons.inj hm).2)
  change lcaDepth (regG q) (regO q) hne' = d + 1; omega

private lemma treeDist_regChildChainEmb (q : ℕ) (hq : 1 ≤ q) (k : Fin q) (c₁ c₂ : regChain q) :
    treeDist (regG q) (regO q) (regHne q hq)
        (regChildChainEmb q k c₁) (regChildChainEmb q k c₂) =
      (q : ℝ)⁻¹ * treeDist (regG q) (regO q) (regHne q hq) c₁ c₂ := by
  by_cases hc : c₁ = c₂
  · subst hc; rcases Nat.eq_or_lt_of_le hq with rfl | hq2
    · rw [treeDist_regular_one, treeDist_regular_one]; norm_num
    · have : NullSingletonClass (regMu q hq) := noAtoms_regularInheritanceMeasure q hq2
      rw [treeDist_self_of_noAtoms, treeDist_self_of_noAtoms, mul_zero]
  · have hne' : regChildChainEmb q k c₁ ≠ regChildChainEmb q k c₂ :=
      (regChildChainEmb_injective q k).ne hc
    rw [regular_treeDist_eq_of_ne q hq hne', regular_treeDist_eq_of_ne q hq hc,
      lcaDepth_regChildChainEmb q k hc, pow_succ', mul_comm]

/-- `regGluedEquiv` pulls `gluedDelta` back to the symmetric $(q+1)$-sector ultrametric kernel
`if p₁.1 = p₂.1 then (q : ℝ)⁻¹ * treeDist p₁.2 p₂.2 else 1`. -/
theorem gluedDelta_regGluedEquiv (q : ℕ) (hq : 1 ≤ q)
    (p₁ p₂ : Option (Fin q) ×
      DescendantChain (isTree_aliveTreeGraph (regularTreeConfig q))
        (aliveRoot (regularTreeConfig q))) :
    gluedDelta (isTree_aliveTreeGraph (regularTreeConfig q))
        (isTree_aliveTreeGraph (regularTreeConfig q))
        (aliveRoot (regularTreeConfig q)) (aliveRoot (regularTreeConfig q))
        (regularChildren_nonempty q hq) (regularChildren_nonempty q hq)
        (regGluedEquiv q p₁) (regGluedEquiv q p₂) =
      if p₁.1 = p₂.1 then
        (q : ℝ)⁻¹ * treeDist (isTree_aliveTreeGraph (regularTreeConfig q))
          (aliveRoot (regularTreeConfig q)) (regularChildren_nonempty q hq) p₁.2 p₂.2
      else 1 := by
  rcases p₁ with ⟨none | k₁, c₁⟩ <;> rcases p₂ with ⟨none | k₂, c₂⟩
  · simp [regularChildrenFinset_card]
  · simp [regGluedEquiv_some]
  · simp [regGluedEquiv_some]
  · simp only [regGluedEquiv_some, gluedDelta_inl_inl, Option.some.injEq]
    split_ifs with hk
    · subst hk; exact treeDist_regChildChainEmb q hq k₁ c₁ c₂
    · have hw1 : (regG q).IsChild (regO q) (regO q) (regChildVert q k₁) :=
        (ulamHarris_isChild_iff _ _ _).mpr ⟨k₁.1, k₁.2, rfl⟩
      have hw2 : (regG q).IsChild (regO q) (regO q) (regChildVert q k₂) :=
        (ulamHarris_isChild_iff _ _ _).mpr ⟨k₂.1, k₂.2, rfl⟩
      have hne_w : regChildVert q k₁ ≠ regChildVert q k₂ := fun h ↦ hk <| Fin.ext <| by
        simpa [regChildVert] using congrArg (fun x ↦ x.1) h
      have hc1 : regChildChainEmb q k₁ c₁ ∈ sectorCylinder _ _ (regChildVert q k₁) :=
        ⟨1, Subtype.ext (by rw [regChildChainEmb_vert_succ, c₁.vert_zero, aliveRoot_coe]; rfl)⟩
      have hc2 : regChildChainEmb q k₂ c₂ ∈ sectorCylinder _ _ (regChildVert q k₂) :=
        ⟨1, Subtype.ext (by rw [regChildChainEmb_vert_succ, c₂.vert_zero, aliveRoot_coe]; rfl)⟩
      exact treeDist_eq_one_of_child_ne _ _ _ hw1 hw2 hne_w hc1 hc2

private def regDeltaPullback (q : ℕ) (hq : 1 ≤ q) :
    (Option (Fin q) × regChain q) → (Option (Fin q) × regChain q) → ℝ := fun p₁ p₂ ↦
  if p₁.1 = p₂.1 then (q : ℝ)⁻¹ * treeDist (regG q) (regO q) (regHne q hq) p₁.2 p₂.2 else 1

private def numInSector {q N : ℕ} (s : Option (Fin q))
    (f : Fin N → Option (Fin q) × regChain q) : ℕ :=
  ∑ j : Fin N, if (f j).1 = s then 1 else 0

private lemma measurePreserving_optionFinUniform_swap (q : ℕ) (s : Option (Fin q)) :
    MeasurePreserving (Equiv.swap (none : Option (Fin q)) s)
      (optionFinUniform q) (optionFinUniform q) := by
  refine ⟨Measurable.of_discrete, ?_⟩; ext A _
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, optionFinUniform_def,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.count_apply MeasurableSet.of_discrete, Measure.count_apply MeasurableSet.of_discrete]
  have hpre : Equiv.swap (none : Option (Fin q)) s ⁻¹' A =
      Equiv.swap (none : Option (Fin q)) s '' A := by
    ext x; exact ⟨fun hx ↦ ⟨Equiv.swap none s x, hx, by simp⟩,
      by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
  rw [hpre, (Equiv.swap (none : Option (Fin q)) s).injective.encard_image A]

/-- **Section 5 Example (`randomtree.tex:351`)**: when gluing two identical copies of the
regular $q$-ary tree (`1 ≤ q`), $(q + 1)$-fold symmetry forces the Boltzmann expectation of the
particle count in $\mathcal{P}$ to equal $\mathbb{E}[N_{\mathcal{P}}] = N / (q + 1)$. -/
theorem expectedNumInP_regular_glued (q : ℕ) (hq : 1 ≤ q) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    expectedNumInP (isTree_aliveTreeGraph (regularTreeConfig q))
        (isTree_aliveTreeGraph (regularTreeConfig q))
        (aliveRoot (regularTreeConfig q)) (aliveRoot (regularTreeConfig q))
        (regularChildren_nonempty q hq) (regularChildren_nonempty q hq) N β =
      (N : ℝ) / ((q : ℝ) + 1) := by
  let μProd := (optionFinUniform q).prod (regMu q hq)
  let Z := regPart q hq N β
  have : IsProbabilityMeasure (optionFinUniform q) := isProbabilityMeasure_optionFinUniform q
  have : IsProbabilityMeasure μProd := inferInstance
  have hZpos : 0 < Z := gluedCanonicalPartition_pos (regG q) (regG q) (regO q) (regO q)
    (regHne q hq) (regHne q hq) N hβ
  have hZ_mul_E : Z * regExpP q hq N β = (N ! : ℝ)⁻¹ * ∫ v : Fin N → regUChain q,
      (regNumInP q N v : ℝ) *
        boltzmannKernel (regDelta q hq) β v ∂(Measure.pi fun _ ↦ regUMu q hq) := by
    dsimp only [regExpP, regNumInP, regDelta, regUMu, regU, regUO, regUHne, regG, regO, regHne]
    rw [expectedNumInP_def, gluedBoltzmannMeasure_def, integral_smul_measure,
      integral_withDensity_eq_integral_toReal_smul ((measurable_boltzmannKernel
        (measurable_gluedDelta (regG q) (regG q) (regO q) (regO q) (regHne q hq) (regHne q hq))
        β).ennreal_ofReal) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (boltzmannKernel_nonneg (gluedDelta_nonneg _ _ _ _ _ _) β _),
      smul_eq_mul, mul_comm _ (numInP .. : ℝ)]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hZpos.le, ← mul_assoc, ← mul_assoc, mul_comm Z (N ! : ℝ)⁻¹,
      mul_assoc (N ! : ℝ)⁻¹ Z Z⁻¹, mul_inv_cancel₀ hZpos.ne', mul_one]
  let Φ : (Fin N → Option (Fin q) × regChain q) → (Fin N → regUChain q) :=
    fun f j ↦ regGluedEquiv q (f j)
  have hΦ_meas : Measurable Φ :=
    Measurable.of_eval fun j ↦ (measurable_regGluedEquiv q).comp (measurable_pi_apply j)
  have hΦ_pi : (Measure.pi fun _ : Fin N ↦ μProd).map Φ =
      Measure.pi fun _ : Fin N ↦ regUMu q hq := by
    rw [Measure.pi_map_pi fun _ ↦ (measurable_regGluedEquiv q).aemeasurable,
      inheritanceMeasure_glued_eq_map_regGluedEquiv q hq]
  have hnum_eq : ∀ f, regNumInP q N (Φ f) = numInSector none f := fun f ↦ by
    dsimp only [regNumInP, regG, regO]
    rw [numInP_def, numInSector]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Φ]; rcases f j with ⟨none | k, c⟩
    · simp
    · have hnot : regGluedEquiv q (some k, c) ∉ Set.range (regInr q) :=
        Set.disjoint_left.mp (disjoint_range_gluedInlEmb_gluedInrEmb _ _ _ _)
          ⟨regChildChainEmb q k c, rfl⟩
      simp [Set.indicator_of_notMem hnot]
  have hkern_eq : ∀ f, boltzmannKernel (regDelta q hq) β (Φ f) =
      boltzmannKernel (regDeltaPullback q hq) β f := fun f ↦
    Finset.prod_congr rfl fun r _ ↦ by
      dsimp only [Φ, regDeltaPullback, regDelta, regG, regO, regHne]
      rw [gluedDelta_regGluedEquiv q hq]
  have hm_num : ∀ s : Option (Fin q),
      Measurable (fun f : Fin N → Option (Fin q) × regChain q ↦ (numInSector s f : ℝ)) :=
    fun s ↦ measurable_from_top.comp <| Finset.measurable_sum _ fun j _ ↦
      Measurable.ite ((measurableSet_singleton s).preimage
        (measurable_fst.comp (measurable_pi_apply j))) measurable_const measurable_const
  have hm_numP : Measurable (fun v : Fin N → regUChain q ↦ (regNumInP q N v : ℝ)) :=
    measurable_from_top.comp <| by
      dsimp only [regNumInP, regG, regO]
      rw [funext (numInP_def (regG q) (regG q) (regO q) (regO q) (N := N))]
      exact Finset.measurable_sum _ fun j _ ↦ (measurable_const.indicator
        (measurableSet_range_gluedInrEmb (regO q) (regO q) (regG q) (regG q))).comp
        (measurable_pi_apply j)
  have hm_kernU : Measurable (boltzmannKernel (regDelta q hq) (N := N) β) :=
    measurable_boltzmannKernel (measurable_gluedDelta _ _ _ _ _ _) β
  have hm_regKern : Measurable (boltzmannKernel (regDeltaPullback q hq) (N := N) β) := by
    rw [show boltzmannKernel (regDeltaPullback q hq) (N := N) β =
        fun f ↦ boltzmannKernel (regDelta q hq) β (Φ f) from funext fun f ↦ (hkern_eq f).symm]
    exact hm_kernU.comp hΦ_meas
  have hZ_pull : Z = (N ! : ℝ)⁻¹ * ∫ f : Fin N → Option (Fin q) × regChain q,
      boltzmannKernel (regDeltaPullback q hq) β f ∂(Measure.pi fun _ ↦ μProd) := by
    dsimp only [Z, regPart, regG, regO, regHne]
    rw [gluedCanonicalPartition_def, ← hΦ_pi,
      integral_map hΦ_meas.aemeasurable hm_kernU.aestronglyMeasurable]
    exact congrArg _ (integral_congr_ae (ae_of_all _ hkern_eq))
  have hm_mulU : Measurable fun v : Fin N → regUChain q ↦
      (regNumInP q N v : ℝ) * boltzmannKernel (regDelta q hq) β v := hm_numP.mul hm_kernU
  have hZE_pull : Z * regExpP q hq N β = (N ! : ℝ)⁻¹ *
      ∫ f : Fin N → Option (Fin q) × regChain q,
        (numInSector none f : ℝ) * boltzmannKernel (regDeltaPullback q hq) β f
        ∂(Measure.pi fun _ ↦ μProd) := by
    rw [hZ_mul_E, ← hΦ_pi, integral_map hΦ_meas.aemeasurable hm_mulU.aestronglyMeasurable]
    exact congrArg _ (integral_congr_ae (ae_of_all _ fun f ↦ by
      dsimp only; rw [hnum_eq f, hkern_eq f]))
  have hm_s0 : Measurable fun f : Fin N → Option (Fin q) × regChain q ↦
      (numInSector none f : ℝ) * boltzmannKernel (regDeltaPullback q hq) β f :=
    (hm_num none).mul hm_regKern
  have hswap : ∀ s : Option (Fin q),
      ∫ f : Fin N → Option (Fin q) × regChain q,
        (numInSector s f : ℝ) * boltzmannKernel (regDeltaPullback q hq) β f
        ∂(Measure.pi fun _ ↦ μProd) =
      ∫ f : Fin N → Option (Fin q) × regChain q,
        (numInSector none f : ℝ) * boltzmannKernel (regDeltaPullback q hq) β f
        ∂(Measure.pi fun _ ↦ μProd) := fun s ↦ by
    let σ := Equiv.swap (none : Option (Fin q)) s
    have hσ_mp : MeasurePreserving (Prod.map σ id) μProd μProd :=
      (measurePreserving_optionFinUniform_swap q s).prod (MeasurePreserving.id _)
    let Ψ : (Fin N → Option (Fin q) × regChain q) →
        (Fin N → Option (Fin q) × regChain q) := fun f j ↦ Prod.map σ id (f j)
    have hΨ_meas : Measurable Ψ :=
      Measurable.of_eval fun j ↦ hσ_mp.measurable.comp (measurable_pi_apply j)
    have hΨ_map : (Measure.pi fun _ : Fin N ↦ μProd).map Ψ = Measure.pi fun _ : Fin N ↦ μProd := by
      rw [Measure.pi_map_pi fun _ ↦ hσ_mp.measurable.aemeasurable]; simp_rw [hσ_mp.map_eq]
    conv_rhs => rw [← hΨ_map]
    rw [integral_map hΨ_meas.aemeasurable hm_s0.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun f ↦ ?_)
    have hns : numInSector s f = numInSector none (Ψ f) := Finset.sum_congr rfl fun j _ ↦ by
      have hiff : σ (f j).1 = none ↔ (f j).1 = s := by
        rw [← Equiv.swap_apply_right (none : Option (Fin q)) s]; exact σ.injective.eq_iff
      simp [Ψ, hiff]
    have hks : boltzmannKernel (regDeltaPullback q hq) β f =
        boltzmannKernel (regDeltaPullback q hq) β (Ψ f) := Finset.prod_congr rfl fun r _ ↦ by
      dsimp only [regDeltaPullback, Ψ, Prod.map]; simp [σ.injective.eq_iff]
    dsimp only; rw [hns, hks]
  have hint : ∀ s : Option (Fin q),
      Integrable (fun f : Fin N → Option (Fin q) × regChain q ↦
        (numInSector s f : ℝ) * boltzmannKernel (regDeltaPullback q hq) β f)
        (Measure.pi fun _ ↦ μProd) := fun s ↦ by
    refine Integrable.of_bound ((hm_num s).mul hm_regKern).aestronglyMeasurable (N : ℝ)
      (ae_of_all _ fun f ↦ ?_)
    have hnn : 0 ≤ boltzmannKernel (regDeltaPullback q hq) β f := by
      rw [← hkern_eq f]; exact boltzmannKernel_nonneg (gluedDelta_nonneg _ _ _ _ _ _) β (Φ f)
    have hle1 : boltzmannKernel (regDeltaPullback q hq) β f ≤ 1 := by
      rw [← hkern_eq f]; exact boltzmannKernel_le_one (gluedDelta_nonneg _ _ _ _ _ _)
        (gluedDelta_le_one _ _ _ _ _ _) hβ (Φ f)
    have hns_le : (numInSector s f : ℝ) ≤ N := by exact_mod_cast (by simpa [numInSector] using
      (Finset.sum_le_sum (fun _ _ ↦ by split_ifs <;> omega) :
        ∑ j : Fin N, (if (f j).1 = s then 1 else 0) ≤ ∑ _ : Fin N, 1))
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hnn)]
    exact (mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg _)).trans (by simpa using hns_le)
  have hsum_sector : ∀ f : Fin N → Option (Fin q) × regChain q,
      (∑ s : Option (Fin q), (numInSector s f : ℝ)) = N := fun f ↦ by
    simp_rw [numInSector, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]; simp
  have hmul_sum : ((q : ℝ) + 1) * (Z * regExpP q hq N β) = (N : ℝ) * Z := by
    have hcard : ((q : ℝ) + 1) = (Fintype.card (Option (Fin q)) : ℝ) := by
      rw [Fintype.card_option, Fintype.card_fin]; push_cast; ring
    calc ((q : ℝ) + 1) * (Z * regExpP q hq N β)
        = (N ! : ℝ)⁻¹ * (∑ _ : Option (Fin q),
            ∫ f, (numInSector none f : ℝ) * boltzmannKernel (regDeltaPullback q hq) β f
              ∂(Measure.pi fun _ ↦ μProd)) := by
          rw [hZE_pull, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hcard]; ring
      _ = (N ! : ℝ)⁻¹ * (∑ s : Option (Fin q),
            ∫ f, (numInSector s f : ℝ) * boltzmannKernel (regDeltaPullback q hq) β f
              ∂(Measure.pi fun _ ↦ μProd)) := by
          congr 1; exact Finset.sum_congr rfl fun s _ ↦ (hswap s).symm
      _ = (N ! : ℝ)⁻¹ * ∫ f, (∑ s : Option (Fin q),
            (numInSector s f : ℝ) * boltzmannKernel (regDeltaPullback q hq) β f)
            ∂(Measure.pi fun _ ↦ μProd) := by
          rw [← integral_finsetSum Finset.univ fun s _ ↦ hint s]
      _ = (N ! : ℝ)⁻¹ * ∫ f, (N : ℝ) * boltzmannKernel (regDeltaPullback q hq) β f
            ∂(Measure.pi fun _ ↦ μProd) := by
          congr 1; refine integral_congr_ae (ae_of_all _ fun f ↦ ?_)
          dsimp only; rw [← Finset.sum_mul, hsum_sector f]
      _ = (N : ℝ) * Z := by rw [integral_const_mul, hZ_pull]; ring
  exact (eq_div_iff (by positivity : (q : ℝ) + 1 ≠ 0)).mpr
    (mul_right_cancel₀ hZpos.ne' (by linear_combination hmul_sum))

/-- **Section 5 Example (`randomtree.tex:357`)**: independent gluing proof of the regular $q$-ary
quadratic recurrence for `1 ≤ q`, `N : ℕ`, `0 ≤ β`. -/
theorem regCanonicalPartition_quadratic_rec_of_gluing (q : ℕ) (hq : 1 ≤ q) (N : ℕ)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∑ n ∈ Finset.range (N + 1),
      ((N : ℝ) / ((q : ℝ) + 1) - (n : ℝ)) * (q : ℝ) ^ (-β * (n.choose 2 : ℝ) - (n : ℝ)) *
        regCanonicalPartition q hq n β * regCanonicalPartition q hq (N - n) β = 0 := by
  have hrec := quadratic_recursion (regG q) (regG q) (regO q) (regO q)
    (regHne q hq) (regHne q hq) N hβ
  rw [expectedNumInP_regular_glued q hq N hβ, regularChildrenFinset_card q (regO q)] at hrec
  simpa only [regCanonicalPartition_def] using hrec

/-- **$p$-adic quadratic recurrence (`randomtree.tex:353–358`)**: for every prime `q`, `N : ℕ`,
and `0 ≤ β`, the $p$-adic Vandermonde-Haar integrals
$Z_q(n, \beta) = \frac{1}{n!} \int_{\mathbb{Z}_q^n} \prod_{i<j} |x_j - x_i|_q^\beta \, d\mathbf{x}$
satisfy the quadratic recursion. -/
theorem padic_integral_quadratic_rec (q : ℕ) [Fact q.Prime] (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ∑ n ∈ Finset.range (N + 1),
      ((N : ℝ) / ((q : ℝ) + 1) - (n : ℝ)) * (q : ℝ) ^ (-β * (n.choose 2 : ℝ) - (n : ℝ)) *
        ((n ! : ℝ)⁻¹ * ∫ x : Fin n → ℤ_[q], ∏ r ∈ finPairs n, ‖x r.2 - x r.1‖ ^ β
          ∂(Measure.pi fun _ ↦ padicHaarMeasure q)) *
        (((N - n)! : ℝ)⁻¹ * ∫ x : Fin (N - n) → ℤ_[q], ∏ r ∈ finPairs (N - n),
          ‖x r.2 - x r.1‖ ^ β ∂(Measure.pi fun _ ↦ padicHaarMeasure q)) = 0 := by
  have hrec := regCanonicalPartition_quadratic_rec_of_gluing q
    (Fact.out : Nat.Prime q).one_le N hβ
  refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans hrec
  rw [← regCanonicalPartition_eq_padic_integral q n β,
    ← regCanonicalPartition_eq_padic_integral q (N - n) β]

end RegularGluingSymmetry

end Papers.arxiv_2407_06433
