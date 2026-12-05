module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejata Kishor Bhattacharya,
   "Aaronson-Ambainis Conjecture Is True For Random Restrictions", arXiv:2402.13952,
   https://arxiv.org/abs/2402.13952. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13952.Hypercontractivity
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Foundations.BooleanAnalysis.Anticoncentration
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeMoments
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Tools: Reverse Markov, Partition, Anticoncentration, Interpolation & Noise Lemma

Proves Lemmas 5.1, 5.2, 5.8, 5.9, and 5.10 (`main.tex:259-277, 380-448`) unconditionally under
standard Lean axioms, together with compiling counterexamples documenting the exact statement
discrepancies in Lemmas 5.2, 5.8, and 5.9.

## Main results

* `Papers.arxiv_2402_13952.reverse_markov_weighted`,
  `Papers.arxiv_2402_13952.reverse_markov_randomRestriction`: Lemma 5.1 (`main.tex:259-268`).
* `Papers.arxiv_2402_13952.balanced_partition`,
  `Papers.arxiv_2402_13952.balanced_partition_fin`: Lemma 5.10 (`main.tex:422-448`).
* `Papers.arxiv_2402_13952.rademacher_anticoncentration_ge_half`,
  `Papers.arxiv_2402_13952.rademacher_anticoncentration_pos`,
  `Papers.arxiv_2402_13952.not_anticoncentration_literal`: Lemma 5.2 (`main.tex:270-277`).
* `Papers.arxiv_2402_13952.chebyshev_interpolation_deriv_bound`,
  `Papers.arxiv_2402_13952.not_interpolation_literal`,
  `Papers.arxiv_2402_13952.not_interpolation_literal_zero_const`: Lemma 5.8
  (`main.tex:380-386`).
* `Papers.arxiv_2402_13952.noise_lemma_full_domain`,
  `Papers.arxiv_2402_13952.noise_lemma_averaged`,
  `Papers.arxiv_2402_13952.not_noise_lemma_literal_one_sided`,
  `Papers.arxiv_2402_13952.not_noise_lemma_literal_fixed_subset`: Lemma 5.9
  (`main.tex:390-417`).
-/

public section

namespace Papers.arxiv_2402_13952

open Finset Cslib Cslib.BitString Polynomial
open scoped BigOperators

/-! ### Lemma 5.1: Reverse Markov inequality -/

section ReverseMarkov

/-- **Lemma 5.1** (`lemma:reverse-markov`, `main.tex:259-268`), finite weighted form:
if `X a ≤ M` on a finite probability space `(α, w)` and `μ = ∑ a, w a * X a > 0`, then
`Pr[X ≥ μ / 2] ≥ μ / (2 M)`. -/
theorem reverse_markov_weighted {α : Type*} [Fintype α] {w X : α → ℝ} {M : ℝ}
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) (hM : ∀ a, X a ≤ M)
    (hμ : 0 < ∑ a, w a * X a) :
    (∑ a, w a * X a) / (2 * M) ≤
      ∑ a, w a * indicatorReal ((∑ b, w b * X b) / 2 ≤ X a) := by
  set μ := ∑ a, w a * X a
  have hμleM : μ ≤ M := by
    calc μ = ∑ a, w a * X a := rfl
      _ ≤ ∑ a, w a * M := sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hM a) (hw0 a)
      _ = (∑ a, w a) * M := (sum_mul _ _ _).symm
      _ = M := by rw [hw1, one_mul]
  have hMpos : 0 < M := hμ.trans_le hμleM
  set p := ∑ a, w a * indicatorReal (μ / 2 ≤ X a)
  have hpt (a : α) : w a * X a ≤ w a * indicatorReal (μ / 2 ≤ X a) * M + w a * (μ / 2) := by
    by_cases h : μ / 2 ≤ X a
    · rw [indicatorReal_of_true h, mul_one]
      have h1 : w a * X a ≤ w a * M := mul_le_mul_of_nonneg_left (hM a) (hw0 a)
      have h2 : 0 ≤ w a * (μ / 2) := mul_nonneg (hw0 a) (by linarith)
      linarith
    · rw [indicatorReal_of_false h, mul_zero, zero_mul, zero_add]
      exact mul_le_mul_of_nonneg_left (not_le.1 h).le (hw0 a)
  have hsum : μ ≤ p * M + μ / 2 := by
    calc μ = ∑ a, w a * X a := rfl
      _ ≤ ∑ a, (w a * indicatorReal (μ / 2 ≤ X a) * M + w a * (μ / 2)) :=
          sum_le_sum fun a _ ↦ hpt a
      _ = (∑ a, w a * indicatorReal (μ / 2 ≤ X a)) * M + (∑ a, w a) * (μ / 2) := by
          rw [sum_add_distrib, sum_mul, sum_mul]
      _ = p * M + μ / 2 := by rw [hw1, one_mul]
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Lemma 5.1** for uniform expectations on a finite nonempty type. -/
theorem reverse_markov_uniform {α : Type*} [Fintype α] [Nonempty α] {X : α → ℝ} {M : ℝ}
    (hM : ∀ a, X a ≤ M) (hμ : 0 < 𝔼 a, X a) :
    (𝔼 a, X a) / (2 * M) ≤ 𝔼 a, indicatorReal ((𝔼 b, X b) / 2 ≤ X a) := by
  have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hw0 : ∀ _ : α, (0 : ℝ) ≤ (Fintype.card α : ℝ)⁻¹ := fun _ ↦ by positivity
  have hw1 : ∑ _ : α, (Fintype.card α : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  have hE (g : α → ℝ) : 𝔼 a, g a = ∑ a, (Fintype.card α : ℝ)⁻¹ * g a := by
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum]
  have h1 := reverse_markov_weighted hw0 hw1 hM (by rwa [← hE X])
  rw [← hE X] at h1
  rwa [← hE (fun a ↦ indicatorReal ((𝔼 b, X b) / 2 ≤ X a))] at h1

/-- **Lemma 5.1** for random restrictions with survival probability `p ∈ [0, 1]`. -/
theorem reverse_markov_randomRestriction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p M : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {F : Finset ι → (ι → Bool) → ℝ}
    (hM : ∀ S y, F S y ≤ M) (hμ : 0 < randomRestrictionExpect p F) :
    randomRestrictionExpect p F / (2 * M) ≤
      randomRestrictionProb p (fun S y ↦ randomRestrictionExpect p F / 2 ≤ F S y) := by
  set w : (ι → Bool) × (ι → Bool) → ℝ :=
    fun q ↦ bernoulliWeight p q.1 * (Fintype.card (ι → Bool) : ℝ)⁻¹
  have hw0 : ∀ q, 0 ≤ w q := fun q ↦ by
    refine mul_nonneg ?_ (by positivity)
    exact prod_nonneg fun i _ ↦ by split_ifs <;> linarith
  have hw1 : ∑ q : (ι → Bool) × (ι → Bool), w q = 1 := by
    rw [Fintype.sum_prod_type]
    have hc : (Fintype.card (ι → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hinner (s : ι → Bool) :
        ∑ _ : ι → Bool, bernoulliWeight p s * (Fintype.card (ι → Bool) : ℝ)⁻¹ =
          bernoulliWeight p s := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_left_comm, mul_inv_cancel₀ hc, mul_one]
    simp_rw [w, hinner]
    simpa [bernoulliAverage] using bernoulliAverage_const (ι := ι) p 1
  have hE (G : Finset ι → (ι → Bool) → ℝ) :
      randomRestrictionExpect p G =
        ∑ q : (ι → Bool) × (ι → Bool), w q * G (aliveSet q.1) q.2 :=
    randomRestrictionExpect_eq_sum_prod p G
  have h1 := reverse_markov_weighted (X := fun q ↦ F (aliveSet q.1) q.2)
    hw0 hw1 (fun q ↦ hM (aliveSet q.1) q.2) (by rwa [← hE F])
  rw [← hE F] at h1
  rw [randomRestrictionProb_eq_expect_indicator]
  rwa [← hE (fun S y ↦ indicatorReal (randomRestrictionExpect p F / 2 ≤ F S y))] at h1

end ReverseMarkov

/-! ### Lemma 5.10: Balanced partitioning of weights -/

section BalancedPartition

/-- Every subset of `s` with total weight `≥ T` and all weights `≤ T` contains a subset whose
total weight lies in `[T, 2 T)`. -/
private theorem exists_subset_sum_mem {ι : Type*} (s : Finset ι)
    {a : ι → ℝ} (ha0 : ∀ i ∈ s, 0 ≤ a i) {T : ℝ} (hT : 0 < T)
    (hmax : ∀ i ∈ s, a i ≤ T) (htot : T ≤ ∑ i ∈ s, a i) :
    ∃ B ⊆ s, T ≤ ∑ i ∈ B, a i ∧ ∑ i ∈ B, a i < 2 * T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at htot; linarith
  | @insert x s hx ih =>
    by_cases hs : T ≤ ∑ i ∈ s, a i
    · obtain ⟨B, hBs, hB1, hB2⟩ := ih (fun i hi ↦ ha0 i (mem_insert_of_mem hi))
        (fun i hi ↦ hmax i (mem_insert_of_mem hi)) hs
      exact ⟨B, hBs.trans (subset_insert x s), hB1, hB2⟩
    · refine ⟨insert x s, subset_rfl, htot, ?_⟩
      rw [sum_insert hx]
      have h1 : ∑ i ∈ s, a i < T := not_le.1 hs
      have h2 : a x ≤ T := hmax x (mem_insert_self x s)
      linarith

/-- **Lemma 5.10** (`lemma:balanced_partition`, `main.tex:422-448`), `Finset` form:
given nonnegative weights `a` on `s` with each `a i ≤ (∑ j ∈ s, a j) / (2 L)` (`L ≥ 1`),
there is a partition `B : Fin L → Finset ι` of `s` with `∑ i ∈ B j, a i ≥ (∑ i ∈ s, a i) / (2 L)`
for every `j : Fin L`. -/
theorem balanced_partition {ι : Type*} [DecidableEq ι] :
    ∀ {L : ℕ} (_hL : 1 ≤ L) (s : Finset ι) {a : ι → ℝ},
      (∀ i ∈ s, 0 ≤ a i) →
      (∀ i ∈ s, a i ≤ (∑ j ∈ s, a j) / (2 * (L : ℝ))) →
      ∃ B : Fin L → Finset ι,
        (Pairwise fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂)) ∧
        (univ.biUnion B = s) ∧
        (∀ j : Fin L, (∑ i ∈ s, a i) / (2 * (L : ℝ)) ≤ ∑ i ∈ B j, a i) := by
  intro L
  induction L with
  | zero => intro hL; omega
  | succ L ih =>
    intro _ s a ha0 hmax
    set S := ∑ i ∈ s, a i with hS
    have hS_nn : 0 ≤ S := sum_nonneg ha0
    rcases Nat.eq_zero_or_pos L with rfl | hLpos
    · refine ⟨fun _ ↦ s, fun j₁ j₂ hne ↦ absurd (Fin.ext (by omega)) hne, by simp, fun j ↦ ?_⟩
      simp only [← hS]
      linarith
    rcases hS_nn.eq_or_lt with hS0 | hSpos
    · -- All weights sum to `0`; put everything in bucket `0` and leave other buckets empty.
      refine ⟨fun j ↦ if j = 0 then s else ∅, ?_, ?_, fun j ↦ ?_⟩
      · intro j₁ j₂ hne
        by_cases h1 : j₁ = 0 <;> by_cases h2 : j₂ = 0
        · exact absurd (h1.trans h2.symm) hne
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      · ext x
        simp only [mem_biUnion, mem_univ, true_and]
        exact ⟨fun ⟨j, hj⟩ ↦ by split_ifs at hj <;> simp_all, fun hx ↦ ⟨0, by simp [hx]⟩⟩
      · rw [← hS0, zero_div]
        dsimp only
        split_ifs
        · exact sum_nonneg ha0
        · simp
    · set T := S / (2 * ((L + 1 : ℕ) : ℝ))
      have hL1_pos : (0 : ℝ) < (L + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos L)
      have hT_pos : 0 < T := div_pos hSpos (by positivity)
      have hT_le_S : T ≤ S := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (L + 1 : ℕ) := by exact_mod_cast Nat.succ_pos L
        nlinarith
      obtain ⟨B₀, hB₀s, hB₀_lo, hB₀_hi⟩ := exists_subset_sum_mem s ha0 hT_pos hmax hT_le_S
      set s' := s \ B₀
      have hsum_split : ∑ i ∈ B₀, a i + ∑ i ∈ s', a i = S := by
        rw [add_comm, sum_sdiff hB₀s, hS]
      set S' := ∑ i ∈ s', a i
      have hT_le_T' : T ≤ S' / (2 * (L : ℝ)) := by
        have hL_pos : (0 : ℝ) < L := Nat.cast_pos.2 hLpos
        have h2T : 2 * T = S / ((L + 1 : ℕ) : ℝ) := by
          simp only [T]; field_simp
        have hS'_gt : S - S / ((L + 1 : ℕ) : ℝ) < S' := by linarith
        rw [le_div_iff₀ (by positivity)]
        have hcalc : T * (2 * (L : ℝ)) = S * ((L : ℝ) / ((L + 1 : ℕ) : ℝ)) := by
          simp only [T]; field_simp
        have hcalc2 : S - S / ((L + 1 : ℕ) : ℝ) = S * ((L : ℝ) / ((L + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      obtain ⟨B', hB'disj, hB'union, hB'sum⟩ :=
        ih hLpos s' (fun i hi ↦ ha0 i (sdiff_subset hi))
          (fun i hi ↦ (hmax i (sdiff_subset hi)).trans hT_le_T')
      refine ⟨Fin.cons B₀ B', ?_, ?_, ?_⟩
      · intro j₁ j₂
        refine Fin.cases ?_ (fun k₁ ↦ ?_) j₁ <;> refine Fin.cases ?_ (fun k₂ ↦ ?_) j₂
        · intro hne; exact absurd rfl hne
        · intro _
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hsub : B' k₂ ⊆ s' := hB'union ▸ subset_biUnion_of_mem B' (mem_univ k₂)
          exact disjoint_sdiff_self_right.mono_right hsub
        · intro _
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hsub : B' k₁ ⊆ s' := hB'union ▸ subset_biUnion_of_mem B' (mem_univ k₁)
          exact disjoint_sdiff_self_left.mono_left hsub
        · intro hne
          simp only [Fin.cons_succ]
          exact hB'disj (fun h ↦ hne (congrArg Fin.succ h))
      · ext x
        simp only [mem_biUnion, mem_univ, true_and]
        constructor
        · rintro ⟨j, hj⟩
          refine Fin.cases (fun h0 ↦ hB₀s h0) (fun k hk ↦ ?_) j hj
          have hx : x ∈ s' := hB'union ▸ mem_biUnion.2 ⟨k, mem_univ k, hk⟩
          exact sdiff_subset hx
        · intro hx
          by_cases hx0 : x ∈ B₀
          · exact ⟨0, by simpa using hx0⟩
          · have hx' : x ∈ s' := mem_sdiff.2 ⟨hx, hx0⟩
            rw [← hB'union, mem_biUnion] at hx'
            obtain ⟨k, -, hxk⟩ := hx'
            exact ⟨k.succ, by simpa using hxk⟩
      · intro j
        refine Fin.cases ?_ (fun k ↦ ?_) j
        · simpa using hB₀_lo
        · exact hT_le_T'.trans (by simpa [S'] using hB'sum k)

/-- **Lemma 5.10** (`lemma:balanced_partition`, `main.tex:422-448`), `Fin n` form matching the
paper statement. -/
theorem balanced_partition_fin {n L : ℕ} (hL1 : 1 ≤ L) {a : Fin n → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (hmax : ∀ i, a i ≤ (∑ j, a j) / (2 * (L : ℝ))) :
    ∃ B : Fin L → Finset (Fin n),
      (Pairwise fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂)) ∧
      (univ.biUnion B = univ) ∧
      (∀ j : Fin L, (∑ i, a i) / (2 * (L : ℝ)) ≤ ∑ i ∈ B j, a i) :=
  balanced_partition hL1 univ (fun i _ ↦ ha0 i) (fun i _ ↦ hmax i)

end BalancedPartition

/-! ### Lemma 5.2: Rademacher linear-form anticoncentration -/

section Anticoncentration

/-- Symmetry + Paley–Zygmund lower bound for a Rademacher linear form at threshold `1 / 2`:
`Pr[∑ i, a i * signVal (x i) > (1 / 2) √(∑ i, a i²)] ≥ 1 / 32`. -/
private theorem rademacher_gt_half_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : 0 < ∑ i, a i ^ 2) :
    (1 / 32 : ℝ) ≤ uniformProb fun x : ι → Bool ↦
      (1 / 2 : ℝ) * √(∑ i, a i ^ 2) < ∑ i, a i * signVal (x i) := by
  classical
  set ℓ : (ι → Bool) → ℝ := fun x ↦ ∑ i, a i * signVal (x i)
  have hdeg : ℓ ∈ lowDegree ℝ ι 1 := sum_mul_signVal_mem_lowDegree_one a
  have hmean : 𝔼 y, ℓ y = 0 := by
    simp only [ℓ, expect_sum_comm, ← mul_expect]
    refine sum_eq_zero fun i _ ↦ ?_
    have hchi : 𝔼 x : ι → Bool, signVal (x i) = 0 := by
      simpa [chi_singleton] using expect_chi (ι := ι) ({i} : Finset ι)
    rw [hchi, mul_zero]
  have hsq : 𝔼 x, ℓ x ^ 2 = ∑ i, a i ^ 2 := by
    have h := lpNorm_two_sum_mul_signVal a
    have h2 := congrArg (· ^ 2) h
    rw [lpNorm_two_sq, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] at h2
    exact h2
  have hvar : 0 < 𝔼 x, (ℓ x - 𝔼 y, ℓ y) ^ 2 := by simpa [hmean, hsq] using ha
  have hpz := sq_one_sub_sq_div_nine_pow_le_dens_lt_abs_sub hdeg hvar (t := 1 / 2)
    (by norm_num) (by norm_num)
  simp only [hmean, sub_zero, hsq, pow_one] at hpz
  -- By odd symmetry `ℓ (fun i ↦ !x i) = -ℓ x`, `Pr[ℓ > t] = (1 / 2) Pr[|ℓ| > t]`.
  set t := (1 / 2 : ℝ) * √(∑ i, a i ^ 2)
  have ht_pos : 0 < t := mul_pos (by norm_num) (Real.sqrt_pos.2 ha)
  have hodd (x : ι → Bool) : ℓ (fun i ↦ !x i) = -ℓ x := by
    simp only [ℓ, signVal_not, mul_neg, sum_neg_distrib]
  have hsym : uniformProb (fun x ↦ t < -ℓ x) = uniformProb (fun x ↦ t < ℓ x) := by
    have hbij : Function.Bijective (fun x : ι → Bool ↦ fun i ↦ !x i) :=
      Function.Involutive.bijective fun x ↦ by funext i; simp
    simpa only [hodd] using uniformProb_comp_bijective (P := fun x ↦ t < ℓ x) hbij
  have habs_eq : uniformProb (fun x ↦ t < |ℓ x|) =
      uniformProb (fun x ↦ t < ℓ x) + uniformProb (fun x ↦ t < -ℓ x) := by
    rw [← uniformProb_or_of_disjoint (fun x ⟨h1, h2⟩ ↦ by linarith)]
    exact uniformProb_congr fun x ↦ lt_abs
  have hdens : uniformProb (fun x ↦ t < |ℓ x|) =
      (Finset.dens ({x : ι → Bool | t < |ℓ x|} : Finset (ι → Bool)) : ℝ) :=
    uniformProb_eq_dens _
  rw [habs_eq, hsym] at hdens
  norm_num at hpz
  linarith

/-- Factorization of uniform expectation of a product over a partition `B : Fin m → Finset ι`. -/
private theorem expect_prod_of_partition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {B : Fin m → Finset ι} (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂))
    (hunion : univ.biUnion B = univ)
    (g : ∀ j : Fin m, ({i // i ∈ B j} → Bool) → ℝ) :
    𝔼 x : ι → Bool, ∏ j : Fin m, g j (fun i ↦ x i.1) =
      ∏ j : Fin m, 𝔼 y : {i // i ∈ B j} → Bool, g j y := by
  -- Bijection `e : (Σ j, {i // i ∈ B j}) ≃ ι`.
  have hex (i : ι) : ∃! j : Fin m, i ∈ B j := by
    have hi : i ∈ univ.biUnion B := hunion ▸ mem_univ i
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 hi
    exact ⟨j, hj, fun j' hj' ↦ by
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj hne) hj' hj⟩
  let e : (Σ j : Fin m, {i // i ∈ B j}) ≃ ι :=
    { toFun := fun p ↦ p.2.1
      invFun := fun i ↦ ⟨(hex i).choose, ⟨i, (hex i).choose_spec.1⟩⟩
      left_inv := fun ⟨j, ⟨i, hi⟩⟩ ↦ by
        have hj : (hex i).choose = j := ((hex i).choose_spec.2 j hi).symm
        cases hj
        rfl
      right_inv := fun _ ↦ rfl }
  let E : (∀ j : Fin m, {i // i ∈ B j} → Bool) ≃ (ι → Bool) :=
    { toFun := fun f i ↦ f (e.symm i).1 (e.symm i).2
      invFun := fun x j i ↦ x i.1
      left_inv := fun f ↦ funext fun j ↦ funext fun i ↦ by
        have hinv : e.symm i.1 = ⟨j, i⟩ := e.symm_apply_eq.2 rfl
        change f (e.symm i.1).1 (e.symm i.1).2 = f j i
        generalize e.symm i.1 = p at hinv ⊢
        subst hinv
        rfl
      right_inv := fun x ↦ funext fun i ↦ by
        change x (e (e.symm i)) = x i
        simp }
  have hrew : (𝔼 x : ι → Bool, ∏ j : Fin m, g j (fun i ↦ x i.1)) =
      𝔼 f : (∀ j : Fin m, {i // i ∈ B j} → Bool), ∏ j : Fin m, g j (f j) :=
    Fintype.expect_equiv E.symm _ _ fun _ ↦ rfl
  rw [hrew]
  rw [Fintype.expect_eq_sum_div_card, ← Fintype.prod_sum]
  have hcard : (Fintype.card (∀ j : Fin m, {i // i ∈ B j} → Bool) : ℝ) =
      ∏ j : Fin m, (Fintype.card ({i // i ∈ B j} → Bool) : ℝ) := by
    rw [Fintype.card_pi, Nat.cast_prod]
  rw [hcard, ← prod_div_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.expect_eq_sum_div_card]

/-- **Lemma 5.2 (repaired for `t ≥ 1 / 2`)** (`lemma:anticoncentration`, `main.tex:270-277`):
with universal constant `K = 42`, for any `t ≥ 1 / 2` and weights `a : ι → ℝ` with
`σ = √(∑ i, a i²) > 0` and `|a i| ≤ σ / (K t)`,
`Pr[∑ i, a i * signVal (x i) ≥ t σ] ≥ exp (-K t²)`. -/
theorem rademacher_anticoncentration_ge_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} {t : ℝ} (ht : (1 / 2 : ℝ) ≤ t) (hσ : 0 < √(∑ i, a i ^ 2))
    (ha : ∀ i, |a i| ≤ √(∑ j, a j ^ 2) / (42 * t)) :
    Real.exp (-42 * t ^ 2) ≤
      uniformProb fun x : ι → Bool ↦ t * √(∑ j, a j ^ 2) ≤ ∑ i, a i * signVal (x i) := by
  set σ := √(∑ i, a i ^ 2) with hσ_def
  set σ2 := ∑ i, a i ^ 2 with hσ2_def
  have hσ2_pos : 0 < σ2 := Real.sqrt_pos.1 hσ
  have hσ_sq : σ ^ 2 = σ2 := Real.sq_sqrt hσ2_pos.le
  set m : ℕ := ⌈8 * t ^ 2⌉₊
  have hm_ge : 8 * t ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos : 1 ≤ m := by
    have h1 : (2 : ℝ) ≤ 8 * t ^ 2 := by nlinarith
    have h2 : (2 : ℝ) ≤ (m : ℝ) := h1.trans hm_ge
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (m : ℝ))
  have hm_le : (m : ℝ) ≤ 12 * t ^ 2 := by
    have h1 : (m : ℝ) < 8 * t ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hmax_sq (i : ι) : a i ^ 2 ≤ σ2 / (2 * (m : ℝ)) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
    rw [sq_abs, div_pow, hσ_sq] at h1
    refine h1.trans ?_
    refine div_le_div_of_nonneg_left hσ2_pos.le (by positivity) ?_
    nlinarith
  obtain ⟨B, hdisj, hunion, hsum⟩ :=
    balanced_partition hm_pos (univ : Finset ι) (a := fun i ↦ a i ^ 2)
      (fun _ _ ↦ sq_nonneg _) (fun i _ ↦ hmax_sq i)
  have hblock_pos (j : Fin m) : 0 < ∑ i ∈ B j, a i ^ 2 :=
    lt_of_lt_of_le (div_pos hσ2_pos (by positivity)) (hsum j)
  -- If every block sum exceeds `(1 / 2) √(∑_{i ∈ B j} a i²)`, the total sum is `≥ t σ`.
  have hpt (x : ι → Bool) :
      (∏ j : Fin m, indicatorReal
        ((1 / 2 : ℝ) * √(∑ i : {i // i ∈ B j}, a i.1 ^ 2) <
          ∑ i : {i // i ∈ B j}, a i.1 * signVal (x i.1))) ≤
        indicatorReal (t * σ ≤ ∑ i, a i * signVal (x i)) := by
    by_cases hall : ∀ j : Fin m,
        (1 / 2 : ℝ) * √(∑ i : {i // i ∈ B j}, a i.1 ^ 2) <
          ∑ i : {i // i ∈ B j}, a i.1 * signVal (x i.1)
    · have hprod1 : (∏ j : Fin m, indicatorReal
          ((1 / 2 : ℝ) * √(∑ i : {i // i ∈ B j}, a i.1 ^ 2) <
            ∑ i : {i // i ∈ B j}, a i.1 * signVal (x i.1))) = 1 :=
        prod_eq_one fun j _ ↦ indicatorReal_of_true (hall j)
      rw [hprod1, indicatorReal_of_true]
      have htot : ∑ i, a i * signVal (x i) =
          ∑ j : Fin m, ∑ i : {i // i ∈ B j}, a i.1 * signVal (x i.1) := by
        rw [← hunion, sum_biUnion (fun j₁ _ j₂ _ hne ↦ hdisj hne)]
        refine sum_congr rfl fun j _ ↦ (sum_coe_sort (B j) (fun i ↦ a i * signVal (x i))).symm
      rw [htot]
      have hlower : ∑ j : Fin m, (1 / 2 : ℝ) * √(σ2 / (2 * (m : ℝ))) ≤
          ∑ j : Fin m, ∑ i : {i // i ∈ B j}, a i.1 * signVal (x i.1) := by
        refine sum_le_sum fun j _ ↦ ?_
        have hsub : ∑ i : {i // i ∈ B j}, a i.1 ^ 2 = ∑ i ∈ B j, a i ^ 2 :=
          sum_coe_sort (B j) (fun i ↦ a i ^ 2)
        have h1 : √(σ2 / (2 * (m : ℝ))) ≤ √(∑ i : {i // i ∈ B j}, a i.1 ^ 2) := by
          rw [hsub]; exact Real.sqrt_le_sqrt (hsum j)
        linarith [hall j]
      refine le_trans ?_ hlower
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.2 hm_pos
      have hsq_cmp : (t * σ) ^ 2 ≤ ((m : ℝ) * ((1 / 2 : ℝ) * √(σ2 / (2 * (m : ℝ))))) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, hσ_sq, Real.sq_sqrt (by positivity)]
        have hrhs : (m : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ 2 * (σ2 / (2 * (m : ℝ)))) =
            (m : ℝ) / 8 * σ2 := by field_simp; ring
        rw [hrhs]
        nlinarith
      exact le_of_sq_le_sq hsq_cmp (by positivity)
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      rw [prod_eq_zero (mem_univ j₀) (indicatorReal_of_false (not_lt.2 hj₀))]
      exact indicatorReal_nonneg _
  -- Apply independence across the partition blocks.
  have hfactor :
      𝔼 x : ι → Bool, ∏ j : Fin m, indicatorReal
        ((1 / 2 : ℝ) * √(∑ i : {i // i ∈ B j}, a i.1 ^ 2) <
          ∑ i : {i // i ∈ B j}, a i.1 * signVal (x i.1)) =
      ∏ j : Fin m, uniformProb (fun y : {i // i ∈ B j} → Bool ↦
        (1 / 2 : ℝ) * √(∑ i : {i // i ∈ B j}, a i.1 ^ 2) <
          ∑ i : {i // i ∈ B j}, a i.1 * signVal (y i)) := by
    have h1 := expect_prod_of_partition hdisj hunion
      (fun j (y : {i // i ∈ B j} → Bool) ↦ indicatorReal
        ((1 / 2 : ℝ) * √(∑ i : {i // i ∈ B j}, a i.1 ^ 2) <
          ∑ i : {i // i ∈ B j}, a i.1 * signVal (y i)))
    rw [h1]
    refine prod_congr rfl fun j _ ↦ expect_indicatorReal_eq_uniformProb _
  have hprod_ge : ((1 / 32 : ℝ)) ^ m ≤
      ∏ j : Fin m, uniformProb (fun y : {i // i ∈ B j} → Bool ↦
        (1 / 2 : ℝ) * √(∑ i : {i // i ∈ B j}, a i.1 ^ 2) <
          ∑ i : {i // i ∈ B j}, a i.1 * signVal (y i)) := by
    calc (1 / 32 : ℝ) ^ m = ∏ _ : Fin m, (1 / 32 : ℝ) := by simp
      _ ≤ _ := by
          gcongr with j _
          refine rademacher_gt_half_ge (fun i : {i // i ∈ B j} ↦ a i.1) ?_
          rw [sum_coe_sort (B j) (fun i ↦ a i ^ 2)]
          exact hblock_pos j
  -- Finally `(1 / 32) ^ m ≥ exp (-42 * t ^ 2)` since `32 < e ^ (7 / 2)` and `m ≤ 12 t ^ 2`.
  have hexp_le : Real.exp (-42 * t ^ 2) ≤ (1 / 32 : ℝ) ^ m := by
    have h32 : (32 : ℝ) ≤ Real.exp (7 / 2 : ℝ) := by
      have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have h7 : (32 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 7 := by
        calc (32 : ℝ) ^ 2 = 1024 := by norm_num
          _ ≤ (2.7182818283 : ℝ) ^ 7 := by norm_num
          _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he.le 7
      have hsq : (Real.exp (7 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 7 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      exact le_of_sq_le_sq (hsq ▸ h7) (Real.exp_pos _).le
    calc Real.exp (-42 * t ^ 2)
        ≤ Real.exp (-(7 / 2 : ℝ) * (m : ℝ)) := Real.exp_le_exp.2 (by nlinarith)
      _ = (Real.exp (-(7 / 2 : ℝ))) ^ m := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (1 / 32 : ℝ) ^ m := by
          refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ m
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) h32
  have hle_exp : ∏ j : Fin m, uniformProb (fun y : {i // i ∈ B j} → Bool ↦
        (1 / 2 : ℝ) * √(∑ i : {i // i ∈ B j}, a i.1 ^ 2) <
          ∑ i : {i // i ∈ B j}, a i.1 * signVal (y i)) ≤
      uniformProb (fun x : ι → Bool ↦ t * σ ≤ ∑ i, a i * signVal (x i)) := by
    rw [← hfactor, ← expect_indicatorReal_eq_uniformProb]
    exact expect_le_expect fun x _ ↦ hpt x
  exact hexp_le.trans (hprod_ge.trans hle_exp)

/-- **Lemma 5.2 (repaired for all `t > 0` with prefactor `1 / 32`)**: for every `t > 0`,
`Pr[∑ i, a i * signVal (x i) ≥ t σ] ≥ (1 / 32) * exp (-42 t²)`. -/
theorem rademacher_anticoncentration_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} {t : ℝ} (ht : 0 < t) (hσ : 0 < √(∑ i, a i ^ 2))
    (ha : ∀ i, |a i| ≤ √(∑ j, a j ^ 2) / (42 * t)) :
    (1 / 32 : ℝ) * Real.exp (-42 * t ^ 2) ≤
      uniformProb fun x : ι → Bool ↦ t * √(∑ j, a j ^ 2) ≤ ∑ i, a i * signVal (x i) := by
  rcases le_or_gt (1 / 2 : ℝ) t with hge | hlt
  · calc (1 / 32 : ℝ) * Real.exp (-42 * t ^ 2)
        ≤ 1 * Real.exp (-42 * t ^ 2) := by gcongr; norm_num
      _ = Real.exp (-42 * t ^ 2) := one_mul _
      _ ≤ _ := rademacher_anticoncentration_ge_half hge hσ ha
  · have hσ2 : 0 < ∑ i, a i ^ 2 := by
      by_contra h; push Not at h
      have h0 : ∑ i, a i ^ 2 = 0 := le_antisymm h (sum_nonneg fun _ _ ↦ sq_nonneg _)
      simp [h0] at hσ
    have hhalf := rademacher_gt_half_ge a hσ2
    have hmono : uniformProb (fun x : ι → Bool ↦ (1 / 2 : ℝ) * √(∑ i, a i ^ 2) <
          ∑ i, a i * signVal (x i)) ≤
        uniformProb (fun x : ι → Bool ↦ t * √(∑ i, a i ^ 2) ≤ ∑ i, a i * signVal (x i)) :=
      uniformProb_mono fun x hx ↦ by nlinarith
    have hexp1 : Real.exp (-42 * t ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [mul_pos ht ht])
    calc (1 / 32 : ℝ) * Real.exp (-42 * t ^ 2)
        ≤ (1 / 32 : ℝ) * 1 := by gcongr
      _ = 1 / 32 := mul_one _
      _ ≤ _ := hhalf.trans hmono

/-- **Counterexample to the literal statement of Lemma 5.2** (`main.tex:270-274`):
for every constant `K > 0`, choosing sufficiently small `t > 0` and large odd `n` with all
`a i = 1` satisfies `|a i| ≤ σ / (K t)`, yet `Pr[∑ a i x i ≥ t σ] ≤ 1 / 2 < exp (-K t²)`. -/
theorem not_anticoncentration_literal (K : ℝ) (hK : 0 < K) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (t : ℝ), 0 < t ∧ 0 < √(∑ i, a i ^ 2) ∧
      (∀ i, |a i| ≤ √(∑ j, a j ^ 2) / (K * t)) ∧
      uniformProb (fun x : Fin n → Bool ↦ t * √(∑ j, a j ^ 2) ≤ ∑ i, a i * signVal (x i)) <
        Real.exp (-K * t ^ 2) := by
  set t : ℝ := 1 / (2 * √K)
  have ht_pos : 0 < t := by positivity
  set m : ℕ := ⌈(K * t) ^ 2⌉₊
  set n : ℕ := 2 * m + 1
  set a : Fin n → ℝ := fun _ ↦ 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hsum_sq : ∑ i : Fin n, a i ^ 2 = (n : ℝ) := by simp [a]
  have hσ_pos : 0 < √(∑ i : Fin n, a i ^ 2) := by rw [hsum_sq]; exact Real.sqrt_pos.2 hn_pos
  refine ⟨n, a, t, ht_pos, hσ_pos, ?_, ?_⟩
  · intro i
    rw [hsum_sq]
    simp only [a, abs_one]
    rw [le_div_iff₀ (by positivity), one_mul]
    have h1 : (K * t) ^ 2 ≤ (n : ℝ) := by
      have hm : (K * t) ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
      have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m ≤ n)
      exact hm.trans hmn
    exact Real.le_sqrt_of_sq_le h1
  · -- For odd `n`, `∑ i, signVal (x i)` is never `0`, so by symmetry `Pr[sum > 0] = 1 / 2`.
    have hne0 (x : Fin n → Bool) : ∑ i : Fin n, signVal (x i) ≠ 0 := by
      have hint : ∑ i : Fin n, signVal (x i) = (n : ℝ) - 2 * (BitString.weight x : ℝ) := by
        have hpt (i : Fin n) : signVal (x i) = 1 - 2 * (if x i = true then (1 : ℝ) else 0) := by
          cases x i <;> norm_num
        simp_rw [hpt, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, ← mul_sum, sum_boole]
        simp [BitString.weight]
      intro h0
      rw [hint, sub_eq_zero] at h0
      have hnat : n = 2 * BitString.weight x := by exact_mod_cast h0
      omega
    have hsym : uniformProb (fun x : Fin n → Bool ↦ 0 < ∑ i, signVal (x i)) = 1 / 2 := by
      have hodd (x : Fin n → Bool) :
          (∑ i : Fin n, signVal (!x i)) = -(∑ i : Fin n, signVal (x i)) := by
        simp only [signVal_not, sum_neg_distrib]
      have hflip : uniformProb (fun x : Fin n → Bool ↦ ∑ i, signVal (x i) < 0) =
          uniformProb (fun x : Fin n → Bool ↦ 0 < ∑ i, signVal (x i)) := by
        have hbij : Function.Bijective (fun x : Fin n → Bool ↦ fun i ↦ !x i) :=
          Function.Involutive.bijective fun x ↦ by funext i; simp
        have h1 := uniformProb_comp_bijective (P := fun x : Fin n → Bool ↦ 0 < ∑ i, signVal (x i))
          hbij
        simpa only [hodd, Left.neg_pos_iff] using h1
      have hadd : uniformProb (fun x : Fin n → Bool ↦ 0 < ∑ i, signVal (x i)) +
          uniformProb (fun x : Fin n → Bool ↦ ∑ i, signVal (x i) < 0) = 1 := by
        have hnot : uniformProb (fun x : Fin n → Bool ↦ ∑ i, signVal (x i) < 0) =
            uniformProb (fun x : Fin n → Bool ↦ ¬ 0 < ∑ i, signVal (x i)) :=
          uniformProb_congr fun x ↦ ⟨fun h ↦ not_lt.2 h.le, fun h ↦
            lt_of_le_of_ne (not_lt.1 h) (hne0 x)⟩
        rw [hnot, uniformProb_add_not]
      linarith
    have hle_half : uniformProb (fun x : Fin n → Bool ↦
          t * √(∑ j, a j ^ 2) ≤ ∑ i, a i * signVal (x i)) ≤ 1 / 2 := by
      rw [← hsym]
      refine uniformProb_mono fun x hx ↦ ?_
      simp only [a, one_mul] at hx
      exact (mul_pos ht_pos hσ_pos).trans_le hx
    have hexp : (1 / 2 : ℝ) < Real.exp (-K * t ^ 2) := by
      have hKt2 : -K * t ^ 2 = -(1 / 4 : ℝ) := by
        simp only [t, div_pow, one_pow, mul_pow, Real.sq_sqrt hK.le]
        field_simp
        norm_num
      rw [hKt2]
      have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      linarith
    exact hle_half.trans_lt hexp

end Anticoncentration

/-! ### Lemma 5.8: Chebyshev discrete derivative bound at 0 -/

section Interpolation

/-- For odd `m ≥ 1`, the Chebyshev polynomial `T_m` is odd: `T_m(-X) = -T_m(X)`. -/
private theorem chebyshevT_comp_neg_of_odd {m : ℕ} (hm : Odd m) :
    (Chebyshev.T ℝ m).comp (-X) = -Chebyshev.T ℝ m := by
  refine Polynomial.funext fun x ↦ ?_
  -- First prove for `x ∈ [-1, 1]`, then deduce polynomial equality on an infinite set.
  have hinf : (Set.Icc (-1 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
  have hpoly : (Chebyshev.T ℝ m).comp (-X) = -Chebyshev.T ℝ m := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (hinf.mono ?_)
    intro y hy
    change ((Chebyshev.T ℝ m).comp (-X)).eval y = (-Chebyshev.T ℝ m).eval y
    obtain ⟨θ, _, rfl⟩ : ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, Real.cos θ = y :=
      ⟨Real.arccos y, ⟨Real.arccos_nonneg y, Real.arccos_le_pi y⟩, Real.cos_arccos hy.1 hy.2⟩
    rw [eval_comp, eval_neg, eval_X, eval_neg, ← Real.cos_pi_sub, Chebyshev.T_real_cos,
      Chebyshev.T_real_cos, Int.cast_natCast]
    have hmul : (m : ℝ) * (Real.pi - θ) = (m : ℝ) * Real.pi - (m : ℝ) * θ := by ring
    rw [hmul, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, hm.neg_one_pow]
    ring
  exact congrArg (fun P ↦ P.eval x) hpoly

/-- For odd `m ≥ 1`, the Chebyshev extrema `v j = cos (j * π / m)` (`j : Fin (m + 1)`) satisfy
`|q'(0)| ≤ m * max_j |q(v j)|` for every polynomial `q` of degree `≤ m`. -/
private theorem abs_eval_derivative_zero_le_chebyshev_extrema {m : ℕ} (hm : Odd m)
    {q : ℝ[X]} (hq : q.natDegree ≤ m) :
    ∃ j : Fin (m + 1), |(Polynomial.derivative q).eval 0| ≤
      (m : ℝ) * |q.eval (Real.cos ((j.val : ℝ) * Real.pi / m))| := by
  have hm_pos : 0 < m := by obtain ⟨r, rfl⟩ := hm; omega
  have hmR_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm_pos
  set v : Fin (m + 1) → ℝ := fun j ↦ Real.cos ((j.val : ℝ) * Real.pi / m) with hv
  have hv_inj : Function.Injective v := by
    intro j₁ j₂ h
    have h1 : (j₁.val : ℝ) * Real.pi / m ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by positivity, (div_le_iff₀ hmR_pos).2 (by
        have : (j₁.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j₁.2
        nlinarith [Real.pi_pos])⟩
    have h2 : (j₂.val : ℝ) * Real.pi / m ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by positivity, (div_le_iff₀ hmR_pos).2 (by
        have : (j₂.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j₂.2
        nlinarith [Real.pi_pos])⟩
    have heq := Real.injOn_cos h1 h2 h
    have hval : (j₁.val : ℝ) = j₂.val := by
      have := (div_left_inj₀ hmR_pos.ne').1 heq
      exact mul_right_cancel₀ Real.pi_ne_zero this
    exact Fin.ext (by exact_mod_cast hval)
  have hv_ne0 (j : Fin (m + 1)) : v j ≠ 0 := by
    intro h0
    have hmem : (j.val : ℝ) * Real.pi / m ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by positivity, (div_le_iff₀ hmR_pos).2 (by
        have : (j.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.2
        nlinarith [Real.pi_pos])⟩
    have hpi2 : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hcos : Real.cos ((j.val : ℝ) * Real.pi / m) = Real.cos (Real.pi / 2) := by
      rw [Real.cos_pi_div_two]
      exact h0
    have heq := Real.injOn_cos hmem hpi2 hcos
    have h2j : (2 : ℝ) * j.val = m := by
      have := congrArg (· * (2 * (m : ℝ))) heq
      field_simp at this
      linarith
    have hnat : 2 * j.val = m := by exact_mod_cast h2j
    obtain ⟨r, hr⟩ := hm
    omega
  -- Define `W = (X ^ 2 - 1) * derivative (T ℝ m)`.
  set T := Chebyshev.T ℝ m
  set W : ℝ[X] := (X ^ 2 - 1) * Polynomial.derivative T
  -- `W (cos θ) = -m * sin θ * sin (m θ)` for all `θ`.
  have hW_cos (θ : ℝ) : W.eval (Real.cos θ) = -(m : ℝ) * Real.sin θ * Real.sin ((m : ℝ) * θ) := by
    have h1 : (Polynomial.derivative T).eval (Real.cos θ) * Real.sin θ =
        (m : ℝ) * Real.sin ((m : ℝ) * θ) := by
      rw [Chebyshev.T_derivative_eq_U, eval_mul, eval_intCast, Int.cast_natCast, mul_assoc]
      have hu := Chebyshev.U_real_cos (n := (m : ℤ) - 1) (θ := θ)
      have hcast : ((((m : ℤ) - 1 : ℤ) : ℝ) + 1) = (m : ℝ) := by push_cast; ring
      rw [hcast] at hu
      rw [hu]
    simp only [W, eval_mul, eval_sub, eval_pow, eval_X, eval_one]
    have hsc : Real.cos θ ^ 2 - 1 = -(Real.sin θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [hsc]
    calc -(Real.sin θ) ^ 2 * (Polynomial.derivative T).eval (Real.cos θ)
        = -Real.sin θ * ((Polynomial.derivative T).eval (Real.cos θ) * Real.sin θ) := by ring
      _ = -(m : ℝ) * Real.sin θ * Real.sin ((m : ℝ) * θ) := by rw [h1]; ring
  -- `W` vanishes at all `m + 1` nodes `v j`.
  have hW_root (j : Fin (m + 1)) : W.eval (v j) = 0 := by
    rw [hv, hW_cos]
    have hmul : (m : ℝ) * ((j.val : ℝ) * Real.pi / m) = (j.val : ℝ) * Real.pi := by
      field_simp
    rw [hmul, Real.sin_nat_mul_pi, mul_zero]
  -- `T` is odd, so `derivative T` and `W` are even, hence `W'(0) = 0`.
  have hT_odd : T.comp (-X) = -T := chebyshevT_comp_neg_of_odd hm
  have hT'_even : (Polynomial.derivative T).comp (-X) = Polynomial.derivative T := by
    have h := congrArg Polynomial.derivative hT_odd
    rw [derivative_comp, derivative_neg, derivative_neg, derivative_X, neg_one_mul] at h
    exact neg_injective h
  have hW_even : W.comp (-X) = W := by
    simp only [W, mul_comp, sub_comp, pow_comp, X_comp, one_comp, neg_sq, hT'_even]
  have hW'_zero : (Polynomial.derivative W).eval 0 = 0 := by
    have h := congrArg (fun P ↦ (Polynomial.derivative P).eval 0) hW_even
    rw [derivative_comp, eval_mul, eval_comp, eval_neg, eval_X, neg_zero, derivative_neg,
      derivative_X, eval_neg, eval_one, neg_one_mul] at h
    linarith
  -- Compute `W(0) = -T'(0)` and `|T'(0)| = m`.
  have hT'_zero_abs : |(Polynomial.derivative T).eval 0| = (m : ℝ) := by
    have h := hW_cos (Real.pi / 2)
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one] at h
    have hW0 : W.eval 0 = -(Polynomial.derivative T).eval 0 := by simp [W]
    rw [hW0] at h
    have hTeq : (Polynomial.derivative T).eval 0 =
        (m : ℝ) * Real.sin ((m : ℝ) * (Real.pi / 2)) := by
      linarith
    rw [hTeq, abs_mul, abs_of_pos hmR_pos]
    obtain ⟨r, rfl⟩ := hm
    have hsin : Real.sin (((2 * r + 1 : ℕ) : ℝ) * (Real.pi / 2)) = (-1 : ℝ) ^ r := by
      have : (((2 * r + 1 : ℕ) : ℝ) * (Real.pi / 2)) = (r : ℝ) * Real.pi + Real.pi / 2 := by
        push_cast; ring
      rw [this, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    rw [hsin, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  -- Compute `W'(v j)` and check its sign matches `(-1)^j = T(v j)`.
  have hW'_deriv : Polynomial.derivative W =
      (2 * X) * Polynomial.derivative T +
        (X ^ 2 - 1) * Polynomial.derivative (Polynomial.derivative T) := by
    simp only [W, derivative_mul, derivative_sub, derivative_pow, derivative_X, derivative_one,
      Nat.cast_ofNat, map_ofNat]
    ring
  have hW'_node (j : Fin (m + 1)) :
      ∃ α : ℝ, 0 < α ∧ (Polynomial.derivative W).eval (v j) = α * (-1 : ℝ) ^ j.val := by
    by_cases hj0 : j.val = 0
    · refine ⟨2 * (m : ℝ) ^ 2, by positivity, ?_⟩
      have hv0 : v j = 1 := by simp [v, hj0]
      rw [hv0, hj0, pow_zero, mul_one, hW'_deriv]
      have hT1 : (Polynomial.derivative T).eval 1 = (m : ℝ) ^ 2 := by
        dsimp only [T]
        rw [Chebyshev.derivative_T_eval_one]
        norm_cast
      simp [hT1]
    · by_cases hjm : j.val = m
      · refine ⟨2 * (m : ℝ) ^ 2, by positivity, ?_⟩
        have hvm : v j = -1 := by
          simp only [v, hjm]
          rw [mul_div_cancel_left₀ _ hmR_pos.ne', Real.cos_pi]
        rw [hvm, hjm, hm.neg_one_pow, hW'_deriv]
        have hT'_neg1 : (Polynomial.derivative T).eval (-1) = (m : ℝ) ^ 2 := by
          have h := congrArg (fun P ↦ P.eval 1) hT'_even
          simp only [eval_comp, eval_neg, eval_X] at h
          rw [h, Chebyshev.derivative_T_eval_one]
          norm_cast
        simp [hT'_neg1]
      · refine ⟨(m : ℝ) ^ 2, by positivity, ?_⟩
        set θ := (j.val : ℝ) * Real.pi / m
        have hθ0 : 0 < θ := by
          have : 0 < j.val := Nat.pos_of_ne_zero hj0
          positivity
        have hθpi : θ < Real.pi := by
          have hjlt : j.val < m := by omega
          rw [show θ = (j.val : ℝ) * Real.pi / m from rfl, div_lt_iff₀ hmR_pos]
          have : (j.val : ℝ) < m := by exact_mod_cast hjlt
          nlinarith [Real.pi_pos]
        have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
        have hdL : HasDerivAt (fun t ↦ W.eval (Real.cos t))
            ((Polynomial.derivative W).eval (Real.cos θ) * (-Real.sin θ)) θ :=
          (W.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
        have hdR : HasDerivAt (fun t ↦ -(m : ℝ) * Real.sin t * Real.sin ((m : ℝ) * t))
            ((-(m : ℝ) * Real.cos θ) * Real.sin ((m : ℝ) * θ) +
              (-(m : ℝ) * Real.sin θ) * (Real.cos ((m : ℝ) * θ) * m)) θ := by
          have h1 : HasDerivAt (fun t ↦ -(m : ℝ) * Real.sin t) (-(m : ℝ) * Real.cos θ) θ :=
            (Real.hasDerivAt_sin θ).const_mul (-(m : ℝ))
          have h2 : HasDerivAt (fun t ↦ Real.sin ((m : ℝ) * t))
              (Real.cos ((m : ℝ) * θ) * m) θ := by
            have hlin : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * t) ((m : ℝ) * 1) θ :=
              (hasDerivAt_id θ).const_mul (m : ℝ)
            rw [mul_one] at hlin
            exact (Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ hlin
          exact h1.mul h2
        have hfun : (fun t ↦ W.eval (Real.cos t)) =
            fun t ↦ -(m : ℝ) * Real.sin t * Real.sin ((m : ℝ) * t) := funext hW_cos
        rw [hfun] at hdL
        have hdeq := hdL.unique hdR
        have hmθ : (m : ℝ) * θ = (j.val : ℝ) * Real.pi := by simp only [θ]; field_simp
        rw [hmθ, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, mul_zero, zero_add] at hdeq
        have hvj : v j = Real.cos θ := rfl
        rw [hvj]
        have hcancel : (Polynomial.derivative W).eval (Real.cos θ) * (-Real.sin θ) =
            ((m : ℝ) ^ 2 * (-1 : ℝ) ^ j.val) * (-Real.sin θ) := by
          linarith [hdeq]
        exact mul_right_cancel₀ (neg_ne_zero.2 hsin_pos.ne') hcancel
  -- Relate `W` to `Lagrange.nodal univ v`: both have degree `m + 1` and vanish at all `v j`.
  set N := Lagrange.nodal (univ : Finset (Fin (m + 1))) v
  have hN_deg : N.natDegree = m + 1 := by
    rw [Lagrange.natDegree_nodal, card_univ, Fintype.card_fin]
  have hW_deg : W.natDegree = m + 1 := by
    have hT'ne : Polynomial.derivative T ≠ 0 := by
      intro h0
      have := hT'_zero_abs
      rw [h0, eval_zero, abs_zero] at this
      linarith
    have hT'deg : (Polynomial.derivative T).natDegree = m - 1 := by
      rw [Chebyshev.T_derivative_eq_U, show ((m : ℤ) : ℝ[X]) = C (m : ℝ) by simp,
        natDegree_C_mul hmR_pos.ne', Chebyshev.natDegree_U]
      omega
    have hX2 : (X ^ 2 - 1 : ℝ[X]).natDegree = 2 := by
      compute_degree!
    have hX2ne : (X ^ 2 - 1 : ℝ[X]) ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hX2; norm_num at hX2
    rw [show W = (X ^ 2 - 1) * Polynomial.derivative T from rfl,
      natDegree_mul hX2ne hT'ne, hX2, hT'deg]
    omega
  have hWne : W ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hW_deg; omega
  have hWlc_ne : W.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hWne
  have hN_monic : N.Monic := Lagrange.nodal_monic
  have hW_eq_cN : W = C W.leadingCoeff * N := by
    have hlcN : N.leadingCoeff = 1 := hN_monic.leadingCoeff
    have hdeg_eq : W.degree = (C W.leadingCoeff * N).degree := by
      rw [degree_eq_natDegree hWne, hW_deg, degree_C_mul hWlc_ne,
        degree_eq_natDegree hN_monic.ne_zero, hN_deg]
    refine Polynomial.eq_of_degree_le_of_eval_index_eq (s := univ) (v := v)
      (hv_inj.injOn) ?_ hdeg_eq ?_ ?_
    · rw [degree_eq_natDegree hWne, hW_deg, card_univ, Fintype.card_fin]
    · conv_rhs => rw [leadingCoeff_mul, leadingCoeff_C, hlcN, mul_one]
    · intro j _
      rw [hW_root j, eval_mul, eval_C, Lagrange.eval_nodal_at_node (mem_univ j), mul_zero]
  -- Compute `(derivative (Lagrange.basis univ v j)).eval 0` in terms of `W(0)` and `W'(v j)`.
  have hbasis_deriv (j : Fin (m + 1)) :
      (Polynomial.derivative (Lagrange.basis univ v j)).eval 0 =
        -W.eval 0 / (v j ^ 2 * (Polynomial.derivative W).eval (v j)) := by
    set L := Lagrange.basis (univ : Finset (Fin (m + 1))) v j
    have hmul_eq : (X - C (v j)) * L = C (Lagrange.nodalWeight univ v j) * N := by
      have hdiv : (X - C (v j)) ∣ N := by
        rw [dvd_iff_isRoot, IsRoot, Lagrange.eval_nodal_at_node (mem_univ j)]
      rw [show L = C (Lagrange.nodalWeight univ v j) * (N / (X - C (v j))) from
        Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (mem_univ j),
        mul_left_comm, EuclideanDomain.mul_div_cancel' (X_sub_C_ne_zero _) hdiv]
    have hNW : (Polynomial.derivative W).eval (v j) =
        W.leadingCoeff * (Polynomial.derivative N).eval (v j) := by
      conv_lhs => rw [hW_eq_cN]
      rw [derivative_C_mul, eval_mul, eval_C]
    have hL0 : -v j * L.eval 0 = Lagrange.nodalWeight univ v j * N.eval 0 := by
      have h := congrArg (fun P ↦ P.eval 0) hmul_eq
      simpa using h
    have hL'0 : L.eval 0 - v j * (Polynomial.derivative L).eval 0 =
        Lagrange.nodalWeight univ v j * (Polynomial.derivative N).eval 0 := by
      have h := congrArg (fun P ↦ (Polynomial.derivative P).eval 0) hmul_eq
      simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
        eval_add, eval_mul, eval_sub, eval_X, eval_C, zero_sub, zero_mul, zero_add,
        neg_mul] at h
      linarith
    have hN'0 : (Polynomial.derivative N).eval 0 = 0 := by
      have h := congrArg (fun P ↦ (Polynomial.derivative P).eval 0) hW_eq_cN
      rw [derivative_C_mul, eval_mul, eval_C, hW'_zero] at h
      exact (mul_eq_zero.1 h.symm).resolve_left hWlc_ne
    have hW0 : W.eval 0 = W.leadingCoeff * N.eval 0 := by
      conv_lhs => rw [hW_eq_cN]
      rw [eval_mul, eval_C]
    have hnw : Lagrange.nodalWeight univ v j = ((Polynomial.derivative N).eval (v j))⁻¹ :=
      Lagrange.nodalWeight_eq_eval_derivative_nodal (mem_univ j)
    have hN'_ne : (Polynomial.derivative N).eval (v j) ≠ 0 := by
      have hne := Lagrange.nodalWeight_ne_zero hv_inj.injOn (mem_univ j)
      rw [hnw] at hne
      exact fun h0 ↦ hne (by rw [h0, inv_zero])
    have hW'_ne : (Polynomial.derivative W).eval (v j) ≠ 0 := by
      rw [hNW]; exact mul_ne_zero hWlc_ne hN'_ne
    have hvj_ne := hv_ne0 j
    rw [hN'0, mul_zero] at hL'0
    rw [hnw] at hL0
    have hL0_eq : L.eval 0 = v j * (Polynomial.derivative L).eval 0 := by linarith
    rw [hW0, hNW]
    rw [hL0_eq] at hL0
    field_simp at hL0 ⊢
    nlinarith [hL0]
  -- All terms `T(v j) * L_j'(0)` have the same sign as `-W(0) = T'(0)`, so `∑ |L_j'(0)| = m`.
  have hsum_abs : ∑ j : Fin (m + 1), |(Polynomial.derivative (Lagrange.basis univ v j)).eval 0| =
      (m : ℝ) := by
    have hT_interp : T = Lagrange.interpolate univ v (fun j ↦ T.eval (v j)) := by
      refine Lagrange.eq_interpolate hv_inj.injOn ?_
      rw [card_univ, Fintype.card_fin, degree_eq_natDegree (by
        intro h0; have := hT'_zero_abs; rw [h0, derivative_zero, eval_zero, abs_zero] at this
        linarith), Chebyshev.natDegree_T, Int.natAbs_natCast]
      exact_mod_cast Nat.lt_succ_self m
    have hT_deriv : (Polynomial.derivative T).eval 0 =
        ∑ j : Fin (m + 1), T.eval (v j) *
          (Polynomial.derivative (Lagrange.basis univ v j)).eval 0 := by
      conv_lhs => rw [hT_interp]
      rw [Lagrange.interpolate_apply, derivative_sum, eval_finsetSum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [derivative_C_mul, eval_mul, eval_C]
    have hTv (j : Fin (m + 1)) : T.eval (v j) = (-1 : ℝ) ^ j.val := by
      rw [hv, Chebyshev.T_real_cos, Int.cast_natCast]
      have hmul : (m : ℝ) * ((j.val : ℝ) * Real.pi / m) = (j.val : ℝ) * Real.pi := by field_simp
      rw [hmul, Real.cos_nat_mul_pi]
    have hterm_eq (j : Fin (m + 1)) :
        |(Polynomial.derivative (Lagrange.basis univ v j)).eval 0| =
          (if 0 ≤ -W.eval 0 then 1 else -1) *
            (T.eval (v j) * (Polynomial.derivative (Lagrange.basis univ v j)).eval 0) := by
      obtain ⟨α, hα, hW'⟩ := hW'_node j
      rw [hbasis_deriv j, hTv j, hW']
      have hpow_ne : (-1 : ℝ) ^ j.val ≠ 0 := pow_ne_zero _ (by norm_num)
      have hprod : (-1 : ℝ) ^ j.val * (-W.eval 0 / (v j ^ 2 * (α * (-1 : ℝ) ^ j.val))) =
          -W.eval 0 / (v j ^ 2 * α) := by
        field_simp
      rw [hprod]
      have hnum : |-W.eval 0 / (v j ^ 2 * (α * (-1 : ℝ) ^ j.val))| =
          |-W.eval 0| / (v j ^ 2 * α) := by
        have h1 : |(-1 : ℝ) ^ j.val| = 1 := by simp
        rw [abs_div, abs_mul, abs_mul, abs_of_pos hα, h1, mul_one, abs_pow, sq_abs]
      rw [hnum]
      split_ifs with hs
      · rw [one_mul, abs_of_nonneg hs]
      · rw [abs_of_neg (not_le.1 hs)]; ring
    rw [sum_congr rfl fun j _ ↦ hterm_eq j, ← mul_sum, ← hT_deriv]
    have hW0 : -W.eval 0 = (Polynomial.derivative T).eval 0 := by simp [W]
    rw [hW0]
    split_ifs with hs
    · rw [one_mul, ← abs_of_nonneg hs, hT'_zero_abs]
    · rw [show (-1 : ℝ) * (Polynomial.derivative T).eval 0 =
        |(Polynomial.derivative T).eval 0| by rw [abs_of_neg (not_le.1 hs)]; ring, hT'_zero_abs]
  -- Interpolate `q` at `v` and differentiate at `0`.
  have hq_interp : q = Lagrange.interpolate univ v (fun j ↦ q.eval (v j)) := by
    refine Lagrange.eq_interpolate hv_inj.injOn ?_
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hq)
  have hq_deriv : (Polynomial.derivative q).eval 0 =
      ∑ j : Fin (m + 1), q.eval (v j) *
        (Polynomial.derivative (Lagrange.basis univ v j)).eval 0 := by
    conv_lhs => rw [hq_interp]
    rw [Lagrange.interpolate_apply, derivative_sum, eval_finsetSum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [derivative_C_mul, eval_mul, eval_C]
  obtain ⟨j₀, -, hj₀_max⟩ :=
    exists_max_image (univ : Finset (Fin (m + 1))) (fun j ↦ |q.eval (v j)|) univ_nonempty
  refine ⟨j₀, ?_⟩
  calc |(Polynomial.derivative q).eval 0|
      = |∑ j : Fin (m + 1), q.eval (v j) *
          (Polynomial.derivative (Lagrange.basis univ v j)).eval 0| := by rw [hq_deriv]
    _ ≤ ∑ j : Fin (m + 1), |q.eval (v j) *
          (Polynomial.derivative (Lagrange.basis univ v j)).eval 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (m + 1), |q.eval (v j₀)| *
          |(Polynomial.derivative (Lagrange.basis univ v j)).eval 0| := by
        refine sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hj₀_max j (mem_univ j)) (abs_nonneg _)
    _ = |q.eval (v j₀)| * ∑ j : Fin (m + 1),
          |(Polynomial.derivative (Lagrange.basis univ v j)).eval 0| := (mul_sum _ _ _).symm
    _ = (m : ℝ) * |q.eval (v j₀)| := by rw [hsum_abs, mul_comm]

/-- **Lemma 5.8 (repaired with absolute value)** (`lemma:interpolation`, `main.tex:380-386`,
Rivlin p. 112): for any `k`, there exist `k + 1` nodes `ρ : Fin (k + 1) → [-1/2, 1/2]` such that
every degree-`≤ k` polynomial `p` satisfies `|p(ρ j)| ≥ |p.coeff 1| / (2 (k + 1))` at some `j`. -/
theorem chebyshev_interpolation_deriv_bound (k : ℕ) :
    ∃ ρ : Fin (k + 1) → ℝ, (∀ j, ρ j ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) ∧
      ∀ p : ℝ[X], p.natDegree ≤ k →
        ∃ j : Fin (k + 1), |p.coeff 1| / (2 * ((k + 1 : ℕ) : ℝ)) ≤ |p.eval (ρ j)| := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨fun _ ↦ 0, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun p hp ↦ ⟨0, ?_⟩⟩
    have h1 : p.coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [h1]
  set m : ℕ := if Odd k then k else k - 1
  have hm_odd : Odd m := by
    by_cases ho : Odd k
    · simp [m, ho]
    · have he : Even k := Nat.not_odd_iff_even.1 ho
      obtain ⟨r, hr⟩ := he
      refine ⟨r - 1, ?_⟩
      simp only [m, ho, ↓reduceIte]
      omega
  have hm_le_k : m ≤ k := by dsimp [m]; split_ifs <;> omega
  have hm_pos : 0 < m := by obtain ⟨r, hr⟩ := hm_odd; omega
  have hmR_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm_pos
  set ρ : Fin (k + 1) → ℝ := fun j ↦
    if j.val ≤ m then Real.cos ((j.val : ℝ) * Real.pi / m) / 2 else 0
  refine ⟨ρ, fun j ↦ ?_, fun p hp ↦ ?_⟩
  · dsimp [ρ]
    split_ifs
    · exact ⟨by linarith [Real.neg_one_le_cos ((j.val : ℝ) * Real.pi / m)],
        by linarith [Real.cos_le_one ((j.val : ℝ) * Real.pi / m)]⟩
    · exact ⟨by norm_num, by norm_num⟩
  · -- Take the odd part `q(t) = (p(t / 2) - p(-t / 2)) / 2`, which has degree `≤ m`.
    set q : ℝ[X] := C (1 / 2 : ℝ) * (p.comp (C (1 / 2 : ℝ) * X) - p.comp (C (-(1 / 2 : ℝ)) * X))
    have hq_eval (t : ℝ) : q.eval t = (p.eval (t / 2) - p.eval (-(t / 2))) / 2 := by
      simp only [q, eval_mul, eval_C, eval_sub, eval_comp, eval_X]
      ring_nf
    have hq_deg : q.natDegree ≤ m := by
      have hq_le_k : q.natDegree ≤ k := by
        have hd1 : (p.comp (C (1 / 2 : ℝ) * X)).natDegree ≤ k :=
          (natDegree_comp_le.trans (Nat.mul_le_mul_left _
            ((natDegree_C_mul_le _ _).trans natDegree_X_le))).trans (by omega)
        have hd2 : (p.comp (C (-(1 / 2 : ℝ)) * X)).natDegree ≤ k :=
          (natDegree_comp_le.trans (Nat.mul_le_mul_left _
            ((natDegree_C_mul_le _ _).trans natDegree_X_le))).trans (by omega)
        exact (natDegree_C_mul_le _ _).trans
          ((natDegree_sub_le_of_le hd1 hd2).trans (by simp))
      by_cases ho : Odd k
      · simpa [m, ho] using hq_le_k
      · -- `k` is even and `q` is odd, so `q.coeff k = 0`, hence `q.natDegree ≤ k - 1 = m`.
        have he : Even k := Nat.not_odd_iff_even.1 ho
        have hq_odd : q.comp (-X) = -q := by
          refine Polynomial.funext fun t ↦ ?_
          rw [eval_comp, eval_neg, eval_X, eval_neg, hq_eval, hq_eval, neg_div, neg_neg]
          ring
        have hcoeff_neg (P : ℝ[X]) (n : ℕ) : (P.comp (-X)).coeff n = (-1 : ℝ) ^ n * P.coeff n := by
          induction P using Polynomial.induction_on' with
          | add P₁ P₂ ih₁ ih₂ =>
            rw [add_comp, coeff_add, coeff_add, ih₁, ih₂, mul_add]
          | monomial j c =>
            rw [monomial_comp, coeff_C_mul, neg_eq_neg_one_mul, mul_pow,
              show (-1 : ℝ[X]) = C (-1 : ℝ) by simp, ← map_pow, coeff_C_mul, coeff_X_pow,
              coeff_monomial]
            split_ifs with hjn
            · subst hjn; simp [mul_comm]
            · simp [Ne.symm hjn]
        have hcoeff_k : q.coeff k = 0 := by
          have h := congrArg (fun P ↦ P.coeff k) hq_odd
          rw [hcoeff_neg, coeff_neg, he.neg_one_pow, one_mul] at h
          linarith
        have hlt : q.natDegree < k := by
          rcases hq_le_k.lt_or_eq with hlt | heq
          · exact hlt
          · exfalso
            have hqne : q ≠ 0 := by intro h0; rw [h0, natDegree_zero] at heq; omega
            exact leadingCoeff_ne_zero.2 hqne (by rwa [leadingCoeff, heq])
        simp only [m, ho, ↓reduceIte]
        omega
    have hq_deriv0 : (Polynomial.derivative q).eval 0 = p.coeff 1 / 2 := by
      have hdq : HasDerivAt (fun t ↦ q.eval t) ((Polynomial.derivative q).eval 0) 0 :=
        q.hasDerivAt 0
      have hdR : HasDerivAt (fun t ↦ (p.eval (t / 2) - p.eval (-(t / 2))) / 2)
          (((Polynomial.derivative p).eval 0 * (1 / 2) -
            (Polynomial.derivative p).eval 0 * (-(1 / 2))) / 2) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ p.eval (t / 2))
            ((Polynomial.derivative p).eval 0 * (1 / 2)) 0 := by
          have h := (p.hasDerivAt (0 / 2)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).div_const 2)
          rw [zero_div] at h
          exact h
        have h2 : HasDerivAt (fun t : ℝ ↦ p.eval (-(t / 2)))
            ((Polynomial.derivative p).eval 0 * (-(1 / 2))) 0 := by
          have h := (p.hasDerivAt (-(0 / 2))).comp (0 : ℝ)
            (((hasDerivAt_id (0 : ℝ)).div_const 2).neg)
          rw [zero_div, neg_zero] at h
          exact h
        exact (h1.sub h2).div_const 2
      rw [funext hq_eval] at hdq
      have heq := hdq.unique hdR
      have hp1 : (Polynomial.derivative p).eval 0 = p.coeff 1 := by
        rw [← coeff_zero_eq_eval_zero, coeff_derivative]
        simp
      rw [hp1] at heq
      linarith
    obtain ⟨j₀, hj₀⟩ := abs_eval_derivative_zero_le_chebyshev_extrema hm_odd hq_deg
    rw [hq_deriv0, hq_eval] at hj₀
    -- Either `|p(v j₀ / 2)|` or `|p(-v j₀ / 2)|` achieves `≥ |q(v j₀)|`, and `-v j₀ = v (m - j₀)`.
    set j₁ : Fin (k + 1) := ⟨j₀.val, by omega⟩
    set j₂ : Fin (k + 1) := ⟨m - j₀.val, by omega⟩
    have hρ1 : ρ j₁ = Real.cos ((j₀.val : ℝ) * Real.pi / m) / 2 := by
      simp [ρ, j₁, Nat.le_of_lt_succ j₀.2]
    have hρ2 : ρ j₂ = -(Real.cos ((j₀.val : ℝ) * Real.pi / m) / 2) := by
      have hle : m - j₀.val ≤ m := Nat.sub_le _ _
      simp only [ρ, j₂, hle, ↓reduceIte]
      have hangle : ((m - j₀.val : ℕ) : ℝ) * Real.pi / m =
          Real.pi - (j₀.val : ℝ) * Real.pi / m := by
        rw [Nat.cast_sub (Nat.le_of_lt_succ j₀.2)]
        field_simp
      rw [hangle, Real.cos_pi_sub, neg_div]
    have hmax_pair : |(p.eval (ρ j₁) - p.eval (ρ j₂)) / 2| ≤
        max |p.eval (ρ j₁)| |p.eval (ρ j₂)| := by
      have h2abs : |(2 : ℝ)| = 2 := by norm_num
      rw [abs_div, h2abs]
      have htri : |p.eval (ρ j₁) - p.eval (ρ j₂)| ≤ |p.eval (ρ j₁)| + |p.eval (ρ j₂)| :=
        abs_sub _ _
      have h1 : |p.eval (ρ j₁)| ≤ max |p.eval (ρ j₁)| |p.eval (ρ j₂)| := le_max_left _ _
      have h2 : |p.eval (ρ j₂)| ≤ max |p.eval (ρ j₁)| |p.eval (ρ j₂)| := le_max_right _ _
      linarith
    have hρ2' : -ρ j₁ = ρ j₂ := by rw [hρ1, hρ2]
    rw [← hρ1, hρ2'] at hj₀
    have hcomb : |p.coeff 1| / (2 * ((k + 1 : ℕ) : ℝ)) ≤
        max |p.eval (ρ j₁)| |p.eval (ρ j₂)| := by
      have hbound : |p.coeff 1| / 2 ≤ (m : ℝ) * max |p.eval (ρ j₁)| |p.eval (ρ j₂)| := by
        have h2abs : |(2 : ℝ)| = 2 := by norm_num
        rw [abs_div, h2abs] at hj₀
        exact hj₀.trans (mul_le_mul_of_nonneg_left hmax_pair hmR_pos.le)
      have hmk : (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ k + 1)
      have hmax_nn : 0 ≤ max |p.eval (ρ j₁)| |p.eval (ρ j₂)| :=
        (abs_nonneg _).trans (le_max_left _ _)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rcases le_total |p.eval (ρ j₁)| |p.eval (ρ j₂)| with h | h
    · exact ⟨j₂, by rwa [max_eq_right h] at hcomb⟩
    · exact ⟨j₁, by rwa [max_eq_left h] at hcomb⟩

/-- **Counterexample 1 to the literal statement of Lemma 5.8** (`main.tex:380-383`):
without absolute values, `p(x) = -1 + x` has `a₁ = 1` yet `p(ρ) ≤ -1/2 < 1 / (2(k+1))` on
`[-1/2, 1/2]`. -/
theorem not_interpolation_literal {k : ℕ} (hk : 1 ≤ k) (ρ : Fin (k + 1) → ℝ)
    (hρ : ∀ j, ρ j ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    ∃ p : ℝ[X], p.natDegree ≤ k ∧
      ∀ j : Fin (k + 1), p.eval (ρ j) < p.coeff 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
  refine ⟨X - 1, ?_, fun j ↦ ?_⟩
  · have : (X - 1 : ℝ[X]).natDegree ≤ 1 := by compute_degree!
    omega
  · simp only [eval_sub, eval_X, eval_one, coeff_sub, coeff_X_one, coeff_one,
      show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, sub_zero]
    have hpos : (0 : ℝ) < 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by positivity
    linarith [(hρ j).2]

/-- **Counterexample 2 to Lemma 5.8 (even restricting to `p(0) = 0`)**:
for any `k ≥ 2`, `p(x) = x - 10 k x²` has `p(0) = 0`, `a₁ = 1`, and `p(x) ≤ 1 / (40 k) <
1 / (2 (k + 1))` for all `x ∈ ℝ`. -/
theorem not_interpolation_literal_zero_const {k : ℕ} (hk : 2 ≤ k) (ρ : Fin (k + 1) → ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ k ∧ p.eval 0 = 0 ∧
      ∀ j : Fin (k + 1), p.eval (ρ j) < p.coeff 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
  set p : ℝ[X] := X - C (10 * (k : ℝ)) * X ^ 2
  refine ⟨p, ?_, by simp [p], fun j ↦ ?_⟩
  · have hdeg : p.natDegree ≤ 2 := by
      have h1 : (X : ℝ[X]).natDegree ≤ 2 := natDegree_X_le.trans (by omega)
      have h2 : (C (10 * (k : ℝ)) * X ^ 2).natDegree ≤ 2 :=
        (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)
      exact natDegree_sub_le_of_le h1 h2
    omega
  · have hc1 : p.coeff 1 = 1 := by
      rw [show p = X - C (10 * (k : ℝ)) * X ^ 2 from rfl, coeff_sub, coeff_X_one, coeff_C_mul,
        coeff_X_pow]
      norm_num
    rw [hc1]
    simp only [p, eval_sub, eval_X, eval_mul, eval_C, eval_pow]
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hsq : 0 ≤ 10 * (k : ℝ) * (ρ j - 1 / (20 * (k : ℝ))) ^ 2 := by positivity
    have hval : ρ j - 10 * (k : ℝ) * ρ j ^ 2 =
        1 / (40 * (k : ℝ)) - 10 * (k : ℝ) * (ρ j - 1 / (20 * (k : ℝ))) ^ 2 := by
      field_simp; ring
    have hcmp : 1 / (40 * (k : ℝ)) < 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith
    linarith

end Interpolation

/-! ### Lemma 5.9: The Noise Lemma -/

section NoiseLemma

/-- Express `noiseOp ρ f x₀ - f x₀` as evaluation at `ρ` of a degree-`≤ k` polynomial whose
linear coefficient is `∑ i, f̂({i}) signVal (x₀ i)`. -/
private theorem noiseOp_sub_eq_poly_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι k) (x₀ : ι → Bool) :
    ∃ p : ℝ[X], p.natDegree ≤ k ∧
      p.coeff 1 = ∑ i : ι, fourierCoeff f {i} * signVal (x₀ i) ∧
      ∀ ρ : ℝ, p.eval ρ = noiseOp ρ (fun w ↦ f w - f x₀) x₀ := by
  set p : ℝ[X] :=
    (∑ S with #S ≤ k, C (fourierCoeff f S * chi ℝ S x₀) * X ^ #S) - C (f x₀)
  refine ⟨p, ?_, ?_, fun ρ ↦ ?_⟩
  · refine (natDegree_sub_le_of_le (m := k) (n := k) ?_
      (by rw [natDegree_C]; exact Nat.zero_le k)).trans (by simp)
    refine natDegree_sum_le_of_forall_le _ _ fun S hS ↦ ?_
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le #S).trans (mem_filter.1 hS).2)
  · simp only [p, coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_C,
      show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, sub_zero, mul_ite, mul_one, mul_zero]
    rw [← sum_filter, filter_filter]
    have hfilt : (univ.filter fun S : Finset ι ↦ #S ≤ k ∧ 1 = #S) =
        if 1 ≤ k then univ.image (fun i : ι ↦ ({i} : Finset ι)) else ∅ := by
      ext S
      split_ifs with hk
      · simp only [mem_filter, mem_univ, true_and, mem_image]
        constructor
        · rintro ⟨_, h1⟩
          obtain ⟨i, rfl⟩ := card_eq_one.1 h1.symm
          exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨by simp [hk], by simp⟩
      · simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        omega
    rw [hfilt]
    split_ifs with hk
    · rw [sum_image (fun i _ j _ h ↦ singleton_injective h)]
      exact sum_congr rfl fun i _ ↦ by rw [chi_singleton]
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [sum_empty]
      symm
      refine sum_eq_zero fun i _ ↦ ?_
      have h0 := mem_lowDegree_iff_fourierCoeff_eq_zero.1 hf {i} (by simp)
      simp [h0]
  · rw [noiseOp_sub, noiseOp_const, noiseOp_eq_sum]
    simp only [p, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    congr 1
    rw [sum_filter]
    refine sum_congr rfl fun S _ ↦ ?_
    by_cases hS : #S ≤ k
    · simp only [hS, ↓reduceIte]; ring
    · have h0 := mem_lowDegree_iff_fourierCoeff_eq_zero.1 hf S (not_le.1 hS)
      simp [hS, h0]

/-- **Lemma 5.9 (repaired full-domain / restricted two-sided version)** (`lemma:noise_lemma`,
`main.tex:390-417`): given the Chebyshev nodes `ρ : Fin (k + 1) → [-1/2, 1/2]`, for any
degree-`≤ k` function `f`, subset `S`, and input `x₀` whose *restricted* linear part
`ℓ_S(x₀) = ∑ i ∈ S, (f_{x₀})̂({i}) signVal (x₀ i)` has `|ℓ_S(x₀)| ≥ γ`, sampling `j` uniformly
from `Fin (k + 1)` and `z ← N_{ρ j, S}(x₀)` gives
`Pr[|f z - f x₀| ≥ γ / (2 (k + 1))] ≥ 1 / ((k + 1) · 324^k)`. -/
theorem noise_lemma_full_domain {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    ∃ ρ : Fin (k + 1) → ℝ, (∀ j, ρ j ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) ∧
      ∀ {f : (ι → Bool) → ℝ} (_hf : f ∈ lowDegree ℝ ι k) (S : Finset ι) (x₀ : ι → Bool)
        {γ : ℝ},
        γ ≤ |∑ i ∈ S, fourierCoeff (restrict S x₀ f) {i} * signVal (x₀ i)| →
        1 / (((k + 1 : ℕ) : ℝ) * (324 : ℝ) ^ k) ≤
          𝔼 j : Fin (k + 1), subcubeNoiseProb (ρ j) S
            (fun z ↦ γ / (2 * ((k + 1 : ℕ) : ℝ)) ≤ |f z - f x₀|) x₀ := by
  obtain ⟨ρ, hρ_mem, hρ_interp⟩ := chebyshev_interpolation_deriv_bound k
  refine ⟨ρ, hρ_mem, fun {f} hf S x₀ {γ} hlin ↦ ?_⟩
  set g : (ι → Bool) → ℝ := restrict S x₀ f
  have hg_deg : g ∈ lowDegree ℝ ι k := restrict_mem_lowDegree hf S x₀
  obtain ⟨p, hp_deg, hp_c1, hp_eval⟩ := noiseOp_sub_eq_poly_eval hg_deg x₀
  have hc1_eq : p.coeff 1 = ∑ i ∈ S, fourierCoeff g {i} * signVal (x₀ i) := by
    rw [hp_c1]
    symm
    refine sum_subset (subset_univ S) fun i _ hi ↦ ?_
    have hnot : ¬ ({i} : Finset ι) ⊆ S := by simpa using hi
    rw [fourierCoeff_restrict_eq_zero_of_not_subset f S x₀ hnot, zero_mul]
  obtain ⟨j₀, hj₀⟩ := hρ_interp p hp_deg
  rw [hc1_eq] at hj₀
  have hge_thresh : γ / (2 * ((k + 1 : ℕ) : ℝ)) ≤ |noiseOp (ρ j₀) (fun w ↦ g w - g x₀) x₀| := by
    rw [← hp_eval]
    exact (div_le_div_of_nonneg_right hlin (by positivity)).trans hj₀
  have hpw_self : S.piecewise x₀ x₀ = x₀ := funext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]
  have hgx0 : g x₀ = f x₀ := by
    simp only [g, restrict_apply, hpw_self]
  have hsub_prob (j : Fin (k + 1)) :
      subcubeNoiseProb (ρ j) S (fun z ↦ γ / (2 * ((k + 1 : ℕ) : ℝ)) ≤ |f z - f x₀|) x₀ =
        subcubeNoiseProb (ρ j) univ (fun z ↦ γ / (2 * ((k + 1 : ℕ) : ℝ)) ≤ |g z - g x₀|) x₀ := by
    rw [subcubeNoiseProb_eq_univ_piecewise]
    simp only [g, restrict_apply, hpw_self]
  have hj₀_bound : (1 : ℝ) / (324 : ℝ) ^ k ≤
      subcubeNoiseProb (ρ j₀) univ (fun z ↦ γ / (2 * ((k + 1 : ℕ) : ℝ)) ≤ |g z - g x₀|) x₀ := by
    set μ := noiseOp (ρ j₀) (fun w ↦ g w - g x₀) x₀
    rcases le_or_gt 0 μ with hμ | hμ
    · have h1 := noiseProb_ge_mean_ge_inv_pow hg_deg (hρ_mem j₀).1 (hρ_mem j₀).2 x₀
      refine h1.trans (subcubeNoiseProb_mono (by linarith [(hρ_mem j₀).1])
        (by linarith [(hρ_mem j₀).2]) univ x₀ fun z hz ↦ ?_)
      have hμ_ge : γ / (2 * ((k + 1 : ℕ) : ℝ)) ≤ μ := by rwa [abs_of_nonneg hμ] at hge_thresh
      exact (hμ_ge.trans hz).trans (le_abs_self _)
    · have hneg_deg : (-g) ∈ lowDegree ℝ ι k := Submodule.neg_mem _ hg_deg
      have h1 := noiseProb_ge_mean_ge_inv_pow hneg_deg (hρ_mem j₀).1 (hρ_mem j₀).2 x₀
      refine h1.trans (subcubeNoiseProb_mono (by linarith [(hρ_mem j₀).1])
        (by linarith [(hρ_mem j₀).2]) univ x₀ fun z hz ↦ ?_)
      have hμ_eq : noiseOp (ρ j₀) (fun w ↦ (-g) w - (-g) x₀) x₀ = -μ := by
        have : (fun w ↦ (-g) w - (-g) x₀) = fun w ↦ (-1 : ℝ) * (g w - g x₀) :=
          funext fun w ↦ by simp; ring
        rw [this, noiseOp_const_mul]; ring
      rw [hμ_eq] at hz
      have hμ_ge : γ / (2 * ((k + 1 : ℕ) : ℝ)) ≤ -μ := by rwa [abs_of_neg hμ] at hge_thresh
      have hneg_val : (-g) z - (-g) x₀ = -(g z - g x₀) := by simp; ring
      rw [hneg_val] at hz
      exact (hμ_ge.trans hz).trans (neg_le_abs _)
  have hnonneg (j : Fin (k + 1)) :
      0 ≤ subcubeNoiseProb (ρ j) S (fun z ↦ γ / (2 * ((k + 1 : ℕ) : ℝ)) ≤ |f z - f x₀|) x₀ :=
    subcubeNoiseProb_nonneg (by linarith [(hρ_mem j).1]) (by linarith [(hρ_mem j).2]) S _ x₀
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  have hsum_ge : subcubeNoiseProb (ρ j₀) S
      (fun z ↦ γ / (2 * ((k + 1 : ℕ) : ℝ)) ≤ |f z - f x₀|) x₀ ≤
      ∑ j : Fin (k + 1), subcubeNoiseProb (ρ j) S
        (fun z ↦ γ / (2 * ((k + 1 : ℕ) : ℝ)) ≤ |f z - f x₀|) x₀ :=
    single_le_sum (fun j _ ↦ hnonneg j) (mem_univ j₀)
  calc 1 / (((k + 1 : ℕ) : ℝ) * (324 : ℝ) ^ k)
      = (1 / (324 : ℝ) ^ k) / ((k + 1 : ℕ) : ℝ) := by ring
    _ ≤ subcubeNoiseProb (ρ j₀) S
          (fun z ↦ γ / (2 * ((k + 1 : ℕ) : ℝ)) ≤ |f z - f x₀|) x₀ / ((k + 1 : ℕ) : ℝ) := by
        gcongr; rw [hsub_prob]; exact hj₀_bound
    _ ≤ (∑ j : Fin (k + 1), subcubeNoiseProb (ρ j) S
          (fun z ↦ γ / (2 * ((k + 1 : ℕ) : ℝ)) ≤ |f z - f x₀|) x₀) / ((k + 1 : ℕ) : ℝ) := by
        gcongr

/-- **Lemma 5.9 (repaired averaged version over outside coordinates)**:
for any degree-`≤ k` function `f`, subset `S`, and fixed coordinates `xS` on `S` satisfying
`∑ i ∈ S, f̂({i}) signVal (xS i) ≥ γ`, averaging `x₀` uniformly over coordinates outside `S`
yields `E_{y, j}[Pr_{z ← N_{ρ j, S}(S.piecewise xS y)}[|f z - f (S.piecewise xS y)| ≥ γ/(2(k+1))]]
≥ exp (-2 k) / (4 (k + 1) · 324^k)`. -/
theorem noise_lemma_averaged {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    ∃ ρ : Fin (k + 1) → ℝ, (∀ j, ρ j ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) ∧
      ∀ {f : (ι → Bool) → ℝ} (_hf : f ∈ lowDegree ℝ ι k) (S : Finset ι) (xS : ι → Bool)
        {γ : ℝ},
        γ ≤ ∑ i ∈ S, fourierCoeff f {i} * signVal (xS i) →
        Real.exp (-(2 * (k : ℝ))) / (4 * ((k + 1 : ℕ) : ℝ) * (324 : ℝ) ^ k) ≤
          𝔼 y : ι → Bool, 𝔼 j : Fin (k + 1),
            subcubeNoiseProb (ρ j) S
              (fun z ↦ γ / (2 * ((k + 1 : ℕ) : ℝ)) ≤ |f z - f (S.piecewise xS y)|)
              (S.piecewise xS y) := by
  obtain ⟨ρ, hρ_mem, hfull⟩ := noise_lemma_full_domain (ι := ι) k
  refine ⟨ρ, hρ_mem, fun {f} hf S xS {γ} hlin ↦ ?_⟩
  -- `R y := ∑ i ∈ S, (restrict S y f)̂({i}) signVal (xS i) - L0`.
  set L0 : ℝ := ∑ i ∈ S, fourierCoeff f {i} * signVal (xS i)
  set R : (ι → Bool) → ℝ := fun y ↦
    (∑ i ∈ S, fourierCoeff (restrict S y f) {i} * signVal (xS i)) - L0
  have hR_deg : R ∈ lowDegree ℝ ι k := by
    refine Submodule.sub_mem _ ?_ (const_mem_lowDegree k L0)
    have hfun : (fun y : ι → Bool ↦ ∑ i ∈ S, fourierCoeff (restrict S y f) {i} * signVal (xS i)) =
        ∑ i ∈ S, fun y : ι → Bool ↦ fourierCoeff (restrict S y f) {i} * signVal (xS i) := by
      funext y; simp only [Finset.sum_apply]
    rw [hfun]
    refine Submodule.sum_mem (lowDegree ℝ ι k) fun i _ ↦ ?_
    have hterm : (fun y : ι → Bool ↦ fourierCoeff (restrict S y f) {i} * signVal (xS i)) =
        ∑ U with U ∩ S = {i}, (fourierCoeff f U * signVal (xS i)) • chi ℝ (U \ S) := by
      funext y
      simp only [fourierCoeff_restrict, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
      refine sum_congr rfl fun U _ ↦ by ring
    rw [hterm]
    refine Submodule.sum_mem (lowDegree ℝ ι k) fun U _ ↦ ?_
    by_cases hUk : #U ≤ k
    · exact Submodule.smul_mem _ _ (lowDegree_mono ((card_le_card sdiff_subset).trans hUk)
        (chi_mem_lowDegree (U \ S)))
    · have hf0 := mem_lowDegree_iff_fourierCoeff_eq_zero.1 hf U (not_le.1 hUk)
      simp [hf0]
  have hR_mean : 𝔼 y, R y = 0 := by
    have hE_lin : 𝔼 y, ∑ i ∈ S, fourierCoeff (restrict S y f) {i} * signVal (xS i) = L0 := by
      rw [expect_sum_comm]
      refine sum_congr rfl fun i hi ↦ ?_
      simp_rw [fourierCoeff_restrict, sum_mul, expect_sum_comm]
      rw [sum_eq_single ({i} : Finset ι)]
      · have hsd : ({i} : Finset ι) \ S = ∅ :=
          sdiff_eq_empty_iff_subset.2 (singleton_subset_iff.2 hi)
        simp [hsd]
      · intro U hU hUi
        have hUS : U ∩ S = {i} := (mem_filter.1 hU).2
        have hne : U \ S ≠ ∅ := by
          intro hem
          have hsub : U ⊆ S := sdiff_eq_empty_iff_subset.1 hem
          exact hUi ((inter_eq_left.2 hsub).symm.trans hUS)
        have hmul : (fun y : ι → Bool ↦ fourierCoeff f U * chi ℝ (U \ S) y * signVal (xS i)) =
            fun y ↦ (fourierCoeff f U * signVal (xS i)) * chi ℝ (U \ S) y :=
          funext fun _ ↦ by ring
        rw [hmul, ← mul_expect, expect_chi, ite_eq_right hne, mul_zero]
      · intro h; exfalso; exact h (mem_filter.2 ⟨mem_univ _, by simp [hi]⟩)
    simp only [R, expect_sub_distrib, Fintype.expect_const, hE_lin, sub_self]
  -- By O'Donnell Theorem 9.24 (`exp_neg_two_mul_div_four_le_dens_lt`), `Pr[R ≥ 0] ≥ exp (-2k)/4`.
  have hR_prob : Real.exp (-(2 * (k : ℝ))) / 4 ≤ uniformProb (fun y ↦ 0 ≤ R y) := by
    have hV_nn : 0 ≤ variance R := variance_nonneg R
    rcases hV_nn.eq_or_lt with hV0 | hVpos
    · have hR0 (y : ι → Bool) : R y = 0 := by
        have h := (variance_eq_zero_iff R).1 hV0.symm y
        rwa [hR_mean] at h
      rw [uniformProb_of_forall fun y ↦ by rw [hR0 y]]
      have hexp1 : Real.exp (-(2 * (k : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    · classical
      rw [variance_eq_expect_sub_sq] at hVpos
      have h924 := exp_neg_two_mul_div_four_le_dens_lt hR_deg hVpos
      rw [hR_mean, ← uniformProb_eq_dens] at h924
      exact h924.trans (uniformProb_mono fun _ h ↦ le_of_lt h)
  -- For every `y` with `0 ≤ R y`, apply `hfull` at `x₀ = S.piecewise xS y`.
  have hF_nn (y : ι → Bool) :
      0 ≤ 𝔼 j : Fin (k + 1), subcubeNoiseProb (ρ j) S
        (fun z ↦ γ / (2 * ((k + 1 : ℕ) : ℝ)) ≤ |f z - f (S.piecewise xS y)|)
        (S.piecewise xS y) :=
    expect_nonneg fun j _ ↦
      subcubeNoiseProb_nonneg (by linarith [(hρ_mem j).1]) (by linarith [(hρ_mem j).2]) S _ _
  have hF_ge (y : ι → Bool) (hy : 0 ≤ R y) :
      1 / (((k + 1 : ℕ) : ℝ) * (324 : ℝ) ^ k) ≤
        𝔼 j : Fin (k + 1), subcubeNoiseProb (ρ j) S
          (fun z ↦ γ / (2 * ((k + 1 : ℕ) : ℝ)) ≤ |f z - f (S.piecewise xS y)|)
          (S.piecewise xS y) := by
    refine hfull hf S (S.piecewise xS y) ?_
    have heq_res : restrict S (S.piecewise xS y) f = restrict S y f := by
      funext x
      simp only [restrict_apply]
      congr 1; funext i; by_cases hi : i ∈ S <;> simp [hi]
    have hsum_eq : ∑ i ∈ S, fourierCoeff (restrict S (S.piecewise xS y) f) {i} *
          signVal (S.piecewise xS y i) =
        ∑ i ∈ S, fourierCoeff (restrict S y f) {i} * signVal (xS i) := by
      rw [heq_res]
      exact sum_congr rfl fun i hi ↦ by simp [hi]
    rw [hsum_eq]
    have hge : γ ≤ ∑ i ∈ S, fourierCoeff (restrict S y f) {i} * signVal (xS i) := by
      dsimp [R, L0] at hy; linarith
    exact hge.trans (le_abs_self _)
  calc Real.exp (-(2 * (k : ℝ))) / (4 * ((k + 1 : ℕ) : ℝ) * (324 : ℝ) ^ k)
      = (Real.exp (-(2 * (k : ℝ))) / 4) * (1 / (((k + 1 : ℕ) : ℝ) * (324 : ℝ) ^ k)) := by ring
    _ ≤ uniformProb (fun y ↦ 0 ≤ R y) * (1 / (((k + 1 : ℕ) : ℝ) * (324 : ℝ) ^ k)) := by gcongr
    _ ≤ _ := uniformProb_mul_le_expect hF_nn hF_ge

/-- **Counterexample 1 to the literal statement of Lemma 5.9** (`main.tex:390-402`):
without absolute values, even on the full cube `S = univ`, `f(x₀, x₁) = x₀ + 2 x₀ x₁` at
`x₀ = (false, false)` has `ℓ(x₀) = 1` yet `f(z) - f(x₀) ≤ 0` for every `z`. -/
theorem not_noise_lemma_literal_one_sided {k : ℕ} (hk : 2 ≤ k) {B : ℝ} (hB : 0 < B)
    (ρ : Fin (k + 1) → ℝ) :
    ∃ (f : (Fin 2 → Bool) → ℝ) (x₀ : Fin 2 → Bool),
      f ∈ lowDegree ℝ (Fin 2) k ∧
      (1 : ℝ) ≤ ∑ i : Fin 2, fourierCoeff f {i} * signVal (x₀ i) ∧
      𝔼 j : Fin (k + 1), subcubeNoiseProb (ρ j) univ
        (fun z ↦ 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤ f z - f x₀) x₀ <
        1 / (((k + 1 : ℕ) : ℝ) * B ^ k) := by
  set f : (Fin 2 → Bool) → ℝ := fun x ↦ chi ℝ ({0} : Finset (Fin 2)) x + 2 * chi ℝ univ x
  set x₀ : Fin 2 → Bool := fun _ ↦ false
  have hf_deg : f ∈ lowDegree ℝ (Fin 2) k := by
    refine Submodule.add_mem _
      (lowDegree_mono (by simp; omega) (chi_mem_lowDegree ({0} : Finset (Fin 2))))
      (Submodule.smul_mem _ _ (lowDegree_mono (by simp [hk]) (chi_mem_lowDegree univ)))
  have hfc (T : Finset (Fin 2)) :
      fourierCoeff f T = (if ({0} : Finset (Fin 2)) = T then 1 else 0) +
        2 * (if (univ : Finset (Fin 2)) = T then 1 else 0) := by
    simp only [f, fourierCoeff_add, fourierCoeff_const_mul, fourierCoeff_chi]
  have hlin : (1 : ℝ) ≤ ∑ i : Fin 2, fourierCoeff f {i} * signVal (x₀ i) := by
    rw [Fin.sum_univ_two]
    have h0 : ({0} : Finset (Fin 2)) ≠ ({1} : Finset (Fin 2)) := by decide
    have hu0 : (univ : Finset (Fin 2)) ≠ ({0} : Finset (Fin 2)) := by decide
    have hu1 : (univ : Finset (Fin 2)) ≠ ({1} : Finset (Fin 2)) := by decide
    simp [hfc, h0, hu0, hu1, x₀]
  have hmax (z : Fin 2 → Bool) : f z ≤ f x₀ := by
    have hx : f x₀ = 3 := by simp [f, x₀, chi_eq_prod_signVal]; norm_num
    rw [hx]
    have h1 : chi ℝ ({0} : Finset (Fin 2)) z ≤ 1 := (le_abs_self _).trans_eq (abs_chi _ _)
    have h2 : chi ℝ (univ : Finset (Fin 2)) z ≤ 1 := (le_abs_self _).trans_eq (abs_chi _ _)
    dsimp [f]; linarith
  have hzero : 𝔼 j : Fin (k + 1), subcubeNoiseProb (ρ j) univ
      (fun z ↦ 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤ f z - f x₀) x₀ = 0 := by
    have hpt (j : Fin (k + 1)) : subcubeNoiseProb (ρ j) univ
        (fun z ↦ 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤ f z - f x₀) x₀ = 0 :=
      subcubeNoiseProb_eq_zero_of_forall_not (ρ j) univ x₀ fun P h ↦ by
        have h1 : f (univ.piecewise (x₀ + P) x₀) - f x₀ ≤ 0 := sub_nonpos.2 (hmax _)
        have hpos : (0 : ℝ) < 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by positivity
        linarith
    rw [expect_congr rfl fun j _ ↦ hpt j, expect_const univ_nonempty]
  refine ⟨f, x₀, hf_deg, hlin, ?_⟩
  rw [hzero]
  positivity

/-- **Counterexample 2 to Lemma 5.9 (proper subset `S ⊂ univ` at fixed `x₀`, even with `|·|`)**:
for `f(x₀, x₁) = x₀ - x₀ x₁`, `S = {0}`, `x₀ = (false, false)`, we have `ℓ_S(x₀) = 1` yet
`f(z) - f(x₀) = 0` for every `z` agreeing with `x₀` outside `S`. -/
theorem not_noise_lemma_literal_fixed_subset {k : ℕ} (hk : 2 ≤ k) {B : ℝ} (hB : 0 < B)
    (ρ : Fin (k + 1) → ℝ) :
    ∃ (f : (Fin 2 → Bool) → ℝ) (S : Finset (Fin 2)) (x₀ : Fin 2 → Bool),
      f ∈ lowDegree ℝ (Fin 2) k ∧
      (1 : ℝ) ≤ ∑ i ∈ S, fourierCoeff f {i} * signVal (x₀ i) ∧
      𝔼 j : Fin (k + 1), subcubeNoiseProb (ρ j) S
        (fun z ↦ 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤ |f z - f x₀|) x₀ <
        1 / (((k + 1 : ℕ) : ℝ) * B ^ k) := by
  set f : (Fin 2 → Bool) → ℝ := fun x ↦ chi ℝ ({0} : Finset (Fin 2)) x - chi ℝ univ x
  set S : Finset (Fin 2) := {0}
  set x₀ : Fin 2 → Bool := fun _ ↦ false
  have hf_deg : f ∈ lowDegree ℝ (Fin 2) k :=
    Submodule.sub_mem _
      (lowDegree_mono (by simp; omega) (chi_mem_lowDegree ({0} : Finset (Fin 2))))
      (lowDegree_mono (by simp [hk]) (chi_mem_lowDegree univ))
  have hlin : (1 : ℝ) ≤ ∑ i ∈ S, fourierCoeff f {i} * signVal (x₀ i) := by
    have hu0 : (univ : Finset (Fin 2)) ≠ ({0} : Finset (Fin 2)) := by decide
    simp [S, f, x₀, fourierCoeff_sub, fourierCoeff_chi, hu0]
  have hconst (P : Fin 2 → Bool) : f (S.piecewise (x₀ + P) x₀) = 0 := by
    have h1 : S.piecewise (x₀ + P) x₀ 1 = false := by
      have : (1 : Fin 2) ∉ S := by decide
      simp [S, this, x₀]
    simp only [f, chi_eq_prod_signVal, prod_singleton, Fin.prod_univ_two, h1, signVal_false,
      mul_one, sub_self]
  have hx0_val : f x₀ = 0 := by
    set zeroP : Fin 2 → Bool := fun _ ↦ false
    have h0 : S.piecewise (x₀ + zeroP) x₀ = x₀ := by
      funext i
      have hadd : (x₀ + zeroP) i = x₀ i := by
        change Bool.xor (x₀ i) false = x₀ i
        simp
      by_cases hi : i ∈ S <;> simp [hi, hadd]
    simpa [h0] using hconst zeroP
  have hzero : 𝔼 j : Fin (k + 1), subcubeNoiseProb (ρ j) S
      (fun z ↦ 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤ |f z - f x₀|) x₀ = 0 := by
    have hpt (j : Fin (k + 1)) : subcubeNoiseProb (ρ j) S
        (fun z ↦ 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤ |f z - f x₀|) x₀ = 0 :=
      subcubeNoiseProb_eq_zero_of_forall_not (ρ j) S x₀ fun P h ↦ by
        rw [hconst P, hx0_val, sub_self, abs_zero] at h
        have : (0 : ℝ) < 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by positivity
        linarith
    rw [expect_congr rfl fun j _ ↦ hpt j, expect_const univ_nonempty]
  refine ⟨f, S, x₀, hf_deg, hlin, ?_⟩
  rw [hzero]
  positivity

end NoiseLemma

end Papers.arxiv_2402_13952
