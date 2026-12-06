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

public import Papers.arxiv_2402_13952.BlockSensitivity
public import Papers.arxiv_2402_13952.Hypercontractivity
public import Papers.arxiv_2402_13952.RandomRestrictions
import CslibFrontier.Foundations.BooleanAnalysis.FriedgutJunta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Improved Tail Bound for Bounded Low-Degree Functions

Proves Remark 6.1, Theorem 6.1, Theorem 6.2 (repaired + counterexample to the literal `Var[f]²`
threshold), and Theorem 4.2 (`main.tex:211-216, 455-582`) unconditionally under standard Lean
axioms.

## Main definitions

* `Papers.arxiv_2402_13952.juntaProjection`: orthogonal `L²` projection onto `J`-juntas.
* `Papers.arxiv_2402_13952.lowDegreePart`: Fourier truncation `f^{≤ k}` at degree `k`.

## Main results

* `Papers.arxiv_2402_13952.exists_junta_approx_iff`: Remark 6.1 (`main.tex:458-461`).
* `Papers.arxiv_2402_13952.distance_from_bounded_low_degree`: Theorem 6.1 (`main.tex:463-469`).
* `Papers.arxiv_2402_13952.improved_tail_bound_final`: Theorem 6.2 (repaired, `main.tex:565-569`).
* `Papers.arxiv_2402_13952.not_improved_tail_bound_final_literal`: counterexample to the literal
  `Var[f]²` threshold printed in Theorem 6.2.
* `Papers.arxiv_2402_13952.improved_tail_junta`: Theorem 4.2 (`main.tex:211-216`).
-/

public section

namespace Papers.arxiv_2402_13952

open Finset Cslib Cslib.BitString
open scoped BigOperators

/-! ### Remark 6.1: Best `L²` approximation by a `J`-junta -/

section JuntaApproximation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The orthogonal `L²` projection of `f` onto functions depending only on `J`
(`main.tex:455-456`). -/
@[nolint defsWithUnderscore]
noncomputable def juntaProjection (J : Finset ι) (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ :=
  fun x ↦ ∑ S ∈ J.powerset, fourierCoeff f S * chi ℝ S x

/-- `juntaProjection J f` depends only on the coordinates in `J`. -/
theorem dependsOn_juntaProjection (J : Finset ι) (f : (ι → Bool) → ℝ) :
    DependsOn (juntaProjection J f) (J : Set ι) := by
  intro x y hxy
  simp only [juntaProjection]
  refine sum_congr rfl fun S hS ↦ ?_
  congr 1
  simp only [chi_eq_prod_signVal]
  refine prod_congr rfl fun i hi ↦ ?_
  have hiJ : i ∈ (J : Set ι) := mem_coe.2 ((mem_powerset.1 hS) hi)
  rw [hxy i hiJ]

/-- Fourier coefficients of `juntaProjection J f`. -/
theorem fourierCoeff_juntaProjection (J : Finset ι) (f : (ι → Bool) → ℝ) (T : Finset ι) :
    fourierCoeff (juntaProjection J f) T = if T ⊆ J then fourierCoeff f T else 0 := by
  have hfun : juntaProjection J f =
      fun x ↦ ∑ S : Finset ι, (if S ⊆ J then fourierCoeff f S else 0) * chi ℝ S x := by
    funext x
    simp only [juntaProjection, ite_mul, zero_mul, ← sum_filter]
    have hfilt : (univ.filter fun S : Finset ι ↦ S ⊆ J) = J.powerset := by
      ext S; simp
    rw [hfilt]
  rw [hfun, fourierCoeff_sum_mul_chi]

/-- Squared `L²` error of `juntaProjection J f` equals the Fourier weight outside `J`
(`main.tex:456`). -/
theorem expect_sub_juntaProjection_sq (J : Finset ι) (f : (ι → Bool) → ℝ) :
    𝔼 x, (f x - juntaProjection J f x) ^ 2 = ∑ S with ¬ S ⊆ J, fourierCoeff f S ^ 2 := by
  rw [expect_sq_eq_sum_fourierCoeff_sq (fun x ↦ f x - juntaProjection J f x), sum_filter]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeff_sub, fourierCoeff_juntaProjection]
  by_cases hS : S ⊆ J <;> simp [hS]

/-- If `u` depends only on `J`, then `fourierCoeff u T = 0` whenever `¬ T ⊆ J`. -/
theorem fourierCoeff_eq_zero_of_dependsOn {J : Finset ι} {u : (ι → Bool) → ℝ}
    (hu : DependsOn u (J : Set ι)) {T : Finset ι} (hT : ¬ T ⊆ J) :
    fourierCoeff u T = 0 := by
  obtain ⟨i, hiT, hiJ⟩ := Finset.not_subset.1 hT
  have hflip_u (x : ι → Bool) : u (flipOn {i} x) = u x := by
    refine hu fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hiJ (h ▸ mem_coe.1 hj)
    exact flipOn_apply_of_notMem (by simpa using hji)
  have hflip_chi (x : ι → Bool) : chi ℝ T (flipOn {i} x) = -chi ℝ T x := by
    rw [chi_eq_prod_signVal, chi_eq_prod_signVal, ← mul_prod_erase T _ hiT,
      ← mul_prod_erase T _ hiT]
    have hi_val : signVal (flipOn {i} x i) = -signVal (x i) := by
      rw [flipOn_apply_of_mem (mem_singleton_self i), signVal_not]
    have hrest : ∏ j ∈ T.erase i, signVal (flipOn {i} x j) =
        ∏ j ∈ T.erase i, signVal (x j) := by
      refine prod_congr rfl fun j hj ↦ ?_
      rw [flipOn_apply_of_notMem (by simpa using (mem_erase.1 hj).1)]
    rw [hi_val, hrest, neg_mul]
  have hinv : Function.Involutive (flipOn ({i} : Finset ι)) := fun x ↦ by
    funext j; by_cases hj : j = i <;> simp [flipOn, hj]
  have hneg : fourierCoeff u T = -fourierCoeff u T := by
    change 𝔼 x, u x * chi ℝ T x = -(𝔼 x, u x * chi ℝ T x)
    conv_lhs =>
      rw [← Fintype.expect_bijective (flipOn ({i} : Finset ι)) hinv.bijective
        (fun x ↦ u (flipOn {i} x) * chi ℝ T (flipOn {i} x))
        (fun x ↦ u x * chi ℝ T x) fun _ ↦ rfl]
    have hpt : (fun x : ι → Bool ↦ u (flipOn {i} x) * chi ℝ T (flipOn {i} x)) =
        fun x ↦ -(u x * chi ℝ T x) := by
      funext x; rw [hflip_u, hflip_chi, mul_neg]
    rw [hpt, expect_neg_distrib]
  linarith

/-- Any `J`-junta `u` has `L²` distance from `f` at least `∑_{S ⊈ J} f̂(S)²`. -/
theorem sum_not_subset_fourierCoeff_sq_le_expect_sub_sq {J : Finset ι} {f u : (ι → Bool) → ℝ}
    (hu : DependsOn u (J : Set ι)) :
    ∑ S with ¬ S ⊆ J, fourierCoeff f S ^ 2 ≤ 𝔼 x, (f x - u x) ^ 2 := by
  rw [expect_sq_eq_sum_fourierCoeff_sq (fun x ↦ f x - u x), sum_filter]
  refine sum_le_sum fun S _ ↦ ?_
  by_cases hS : S ⊆ J
  · simp [hS, sq_nonneg]
  · rw [ite_eq_left hS, fourierCoeff_sub, fourierCoeff_eq_zero_of_dependsOn hu hS, sub_zero]

/-- **Remark 6.1** (`remark:junta_approximation`, `main.tex:458-461`):
there exists a `J`-junta `u` with `𝔼[(f - u)²] ≤ ε` iff `∑_{S ⊈ J} f̂(S)² ≤ ε`. -/
theorem exists_junta_approx_iff (J : Finset ι) (f : (ι → Bool) → ℝ) (ε : ℝ) :
    (∃ u : (ι → Bool) → ℝ, DependsOn u (J : Set ι) ∧ 𝔼 x, (f x - u x) ^ 2 ≤ ε) ↔
      ∑ S with ¬ S ⊆ J, fourierCoeff f S ^ 2 ≤ ε := by
  constructor
  · rintro ⟨u, hu, hdist⟩
    exact (sum_not_subset_fourierCoeff_sq_le_expect_sub_sq hu).trans hdist
  · intro hle
    exact ⟨juntaProjection J f, dependsOn_juntaProjection J f,
      (expect_sub_juntaProjection_sq J f).le.trans hle⟩

/-- Fourier characterization of `IsApproxJunta`. -/
theorem isApproxJunta_iff_exists_subset (ε l : ℝ) (f : (ι → Bool) → ℝ) :
    IsApproxJunta ε l f ↔
      ∃ J : Finset ι, (#J : ℝ) ≤ l ∧ ∑ S with ¬ S ⊆ J, fourierCoeff f S ^ 2 ≤ ε := by
  rw [isApproxJunta_iff]
  simp only [exists_junta_approx_iff]

end JuntaApproximation

/-! ### Theorem 6.1: Distance from bounded low-degree functions -/

section Theorem61

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Existence of a survival mask achieving at least the `bernoulliAverage` expectation. -/
private theorem exists_ge_bernoulliAverage {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : (ι → Bool) → ℝ) :
    ∃ s : ι → Bool, bernoulliAverage p F ≤ F s := by
  by_contra hall
  push Not at hall
  obtain ⟨s₀, -, hs₀⟩ := exists_max_image (univ : Finset (ι → Bool)) F univ_nonempty
  have hlt : F s₀ < bernoulliAverage p F := hall s₀
  have hle : bernoulliAverage p F ≤ F s₀ := by
    calc bernoulliAverage p F
        ≤ bernoulliAverage p (fun _ ↦ F s₀) :=
          bernoulliAverage_mono hp0 hp1 fun s ↦ hs₀ s (mem_univ s)
      _ = F s₀ := bernoulliAverage_const p (F s₀)
  linarith

/-- For fixed alive set `U` and coordinate `i ∈ U`, `y ↦ (restrict U y f)̂({i})` has degree `≤ k`
whenever `f` has degree `≤ k`. -/
private theorem fourierCoeff_restrict_singleton_mem_lowDegree {k : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι k) (U : Finset ι) (i : ι) :
    (fun y : ι → Bool ↦ fourierCoeff (restrict U y f) {i}) ∈ lowDegree ℝ ι k := by
  have hfun : (fun y : ι → Bool ↦ fourierCoeff (restrict U y f) {i}) =
      ∑ S with S ∩ U = {i}, fourierCoeff f S • chi ℝ (S \ U) := by
    funext y
    simp only [fourierCoeff_restrict, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  refine Submodule.sum_mem (lowDegree ℝ ι k) fun S _ ↦ ?_
  by_cases hSk : #S ≤ k
  · exact Submodule.smul_mem _ _ (lowDegree_mono ((card_le_card sdiff_subset).trans hSk)
      (chi_mem_lowDegree (S \ U)))
  · have h0 := mem_lowDegree_iff_fourierCoeff_eq_zero.1 hf S (not_le.1 hSk)
    simp [h0]

/-- **Theorem 6.1** (explicit constant `C = 8000000`, `theorem:main_result`, `main.tex:463-469`):
if `f` has degree `≤ k`, `J = {j | Inf_j[f] ≥ θ}` with `θ = μ² / (8000000^k d^4)`, and
`∑_{S ⊈ J} f̂(S)² ≥ μ`, then every degree-`≤ d` (`1 ≤ d`) `[0, 1]`-valued function `g` satisfies
`𝔼[(f - g)²] ≥ μ / (8000000^k d^4)`. -/
theorem distance_from_bounded_low_degree_explicit {k d : ℕ} (hd : 1 ≤ d)
    {f g : (ι → Bool) → ℝ} {μ : ℝ} (hf : f ∈ lowDegree ℝ ι k)
    (hg : g ∈ lowDegree ℝ ι d) (hgI : ∀ x, g x ∈ Set.Icc 0 1)
    (hμ : μ ≤ ∑ S with ¬ S ⊆ ({j : ι | μ ^ 2 / ((8000000 : ℝ) ^ k * (d : ℝ) ^ 4) ≤
      influence j f} : Finset ι), fourierCoeff f S ^ 2) :
    μ / ((8000000 : ℝ) ^ k * (d : ℝ) ^ 4) ≤ 𝔼 x, (f x - g x) ^ 2 := by
  set C : ℝ := 8000000
  set θ : ℝ := μ ^ 2 / (C ^ k * (d : ℝ) ^ 4)
  set J : Finset ι := univ.filter fun j ↦ θ ≤ influence j f
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hden_pos : 0 < C ^ k * (d : ℝ) ^ 4 := by positivity
  rcases le_or_gt μ 0 with hμ0 | hμ_pos
  · exact (div_nonpos_of_nonpos_of_nonneg hμ0 hden_pos.le).trans
      (expect_nonneg fun _ _ ↦ sq_nonneg _)
  -- Step 1: `k ≥ 1` and dyadic pigeonhole on `1 ≤ #(S \ J) ≤ k`.
  have hdeg := mem_lowDegree_iff_fourierCoeff_eq_zero.1 hf
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have hsum0 : ∑ S with ¬ S ⊆ J, fourierCoeff f S ^ 2 = 0 := by
      refine sum_eq_zero fun S hS ↦ ?_
      have hne : S ≠ ∅ := fun h ↦ (mem_filter.1 hS).2 (h ▸ empty_subset J)
      have hpos : 0 < #S := card_pos.2 (nonempty_iff_ne_empty.2 hne)
      simp [hdeg S hpos]
    linarith
  set m : ℕ := Nat.log 2 k + 1
  have hm_le_k : m ≤ k := by
    have hlt : Nat.log 2 k < k := Nat.log_lt_of_lt_pow (by omega) Nat.lt_two_pow_self
    omega
  have hdyadic_sum : ∑ S with ¬ S ⊆ J, fourierCoeff f S ^ 2 ≤
      ∑ t ∈ range m, ∑ S with 2 ^ t ≤ #(S \ J) ∧ #(S \ J) < 2 ^ (t + 1),
        fourierCoeff f S ^ 2 := by
    have h1 : ∑ S with ¬ S ⊆ J, fourierCoeff f S ^ 2 =
        ∑ S with ¬ S ⊆ J ∧ #S ≤ k, fourierCoeff f S ^ 2 := by
      rw [sum_filter, sum_filter]
      refine sum_congr rfl fun S _ ↦ ?_
      by_cases hS : ¬ S ⊆ J
      · by_cases hSk : #S ≤ k
        · simp [hS, hSk]
        · simp [hS, hSk, hdeg S (not_le.1 hSk)]
      · simp [hS]
    rw [h1, sum_filter]
    have h2 : ∑ t ∈ range m, ∑ S with 2 ^ t ≤ #(S \ J) ∧ #(S \ J) < 2 ^ (t + 1),
          fourierCoeff f S ^ 2 =
        ∑ S : Finset ι, ∑ t ∈ range m,
          if 2 ^ t ≤ #(S \ J) ∧ #(S \ J) < 2 ^ (t + 1) then fourierCoeff f S ^ 2 else 0 := by
      simp_rw [sum_filter]
      exact sum_comm
    rw [h2]
    refine sum_le_sum fun S _ ↦ ?_
    by_cases hcond : ¬ S ⊆ J ∧ #S ≤ k
    · rw [ite_eq_left hcond]
      have hpos : 0 < #(S \ J) := card_pos.2 (sdiff_nonempty.2 hcond.1)
      have hle : #(S \ J) ≤ k := (card_le_card sdiff_subset).trans hcond.2
      set tS := Nat.log 2 #(S \ J)
      have htS_mem : tS ∈ range m := by
        rw [mem_range]
        have hlog_le : Nat.log 2 #(S \ J) ≤ Nat.log 2 k := Nat.log_mono_right hle
        omega
      have htS_band : 2 ^ tS ≤ #(S \ J) ∧ #(S \ J) < 2 ^ (tS + 1) :=
        ⟨Nat.pow_log_le_self 2 hpos.ne', Nat.lt_pow_succ_log_self (by norm_num) _⟩
      have hsingle := single_le_sum
        (f := fun t ↦ if 2 ^ t ≤ #(S \ J) ∧ #(S \ J) < 2 ^ (t + 1) then
          fourierCoeff f S ^ 2 else 0)
        (fun t _ ↦ by split_ifs <;> positivity) htS_mem
      simpa [htS_band] using hsingle
    · rw [ite_eq_right hcond]
      exact sum_nonneg fun t _ ↦ by split_ifs <;> positivity
  obtain ⟨t₀, -, ht₀⟩ : ∃ t ∈ range m, μ / (k : ℝ) ≤
      ∑ S with 2 ^ t ≤ #(S \ J) ∧ #(S \ J) < 2 ^ (t + 1), fourierCoeff f S ^ 2 := by
    obtain ⟨t₀, ht₀m, ht₀max⟩ := exists_max_image (range m)
      (fun t ↦ ∑ S with 2 ^ t ≤ #(S \ J) ∧ #(S \ J) < 2 ^ (t + 1), fourierCoeff f S ^ 2)
      (nonempty_range_iff.2 (by omega))
    refine ⟨t₀, ht₀m, ?_⟩
    have hsum_le : ∑ t ∈ range m, ∑ S with 2 ^ t ≤ #(S \ J) ∧ #(S \ J) < 2 ^ (t + 1),
          fourierCoeff f S ^ 2 ≤
        (m : ℝ) * ∑ S with 2 ^ t₀ ≤ #(S \ J) ∧ #(S \ J) < 2 ^ (t₀ + 1),
          fourierCoeff f S ^ 2 := by
      calc _ ≤ ∑ _ ∈ range m, ∑ S with 2 ^ t₀ ≤ #(S \ J) ∧ #(S \ J) < 2 ^ (t₀ + 1),
              fourierCoeff f S ^ 2 := sum_le_sum fun t ht ↦ ht₀max t ht
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
    have hmk : (m : ℝ) ≤ k := by exact_mod_cast hm_le_k
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk_pos
    have hval_nn : 0 ≤ ∑ S with 2 ^ t₀ ≤ #(S \ J) ∧ #(S \ J) < 2 ^ (t₀ + 1),
        fourierCoeff f S ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [div_le_iff₀ hkR]
    nlinarith [hμ.trans hdyadic_sum, hsum_le]
  -- Step 2: Lemma 5.5 gives an alive set `U` disjoint from `J` with high expected level-1 weight.
  have hlev1 := level_one_of_random_restriction f J t₀ ht₀
  obtain ⟨s₀, hs₀⟩ := exists_ge_bernoulliAverage (p := (2 : ℝ)⁻¹ ^ t₀) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))
    (fun s ↦ 𝔼 y, ∑ i ∈ aliveSet s \ J, fourierCoeff (restrict (aliveSet s \ J) y f) {i} ^ 2)
  set U : Finset ι := aliveSet s₀ \ J
  have hU_mass : μ / (20 * (k : ℝ)) ≤ 𝔼 y, ∑ i ∈ U, fourierCoeff (restrict U y f) {i} ^ 2 := by
    have h1 : μ / (20 * (k : ℝ)) = (μ / (k : ℝ)) / 20 := by ring
    rw [h1]
    exact hlev1.trans hs₀
  -- Step 3: Lemma 5.6 truncates each level-1 coefficient at `18^k * θ`.
  have htrunc_i (i : ι) (hiU : i ∈ U) :
      (1 / 2 : ℝ) * 𝔼 y, fourierCoeff (restrict U y f) {i} ^ 2 ≤
        𝔼 y, fourierCoeff (restrict U y f) {i} ^ 2 *
          indicatorReal (fourierCoeff (restrict U y f) {i} ^ 2 ≤ (18 : ℝ) ^ k * θ) := by
    have hdeg_i := fourierCoeff_restrict_singleton_mem_lowDegree hf U i
    have hbgb := expect_sq_mul_indicator_le_ge_half hdeg_i
    have hinf_lt : 𝔼 y, fourierCoeff (restrict U y f) {i} ^ 2 ≤ θ := by
      rw [expect_fourierCoeff_restrict_sq]
      have hle_inf : ∑ S with S ∩ U = {i}, fourierCoeff f S ^ 2 ≤ influence i f := by
        rw [influence_eq_sum_fourierCoeff_sq]
        refine sum_le_sum_of_subset_of_nonneg (fun S hS ↦ ?_) fun _ _ _ ↦ sq_nonneg _
        have hSU : S ∩ U = {i} := (mem_filter.1 hS).2
        have hiS : i ∈ S := (mem_inter.1 (hSU ▸ mem_singleton_self i)).1
        exact mem_filter.2 ⟨mem_univ _, hiS⟩
      have hnotJ : i ∉ J := (mem_sdiff.1 hiU).2
      have hlt : influence i f < θ := by
        simp only [J, mem_filter, mem_univ, true_and, not_le] at hnotJ
        exact hnotJ
      exact hle_inf.trans hlt.le
    refine hbgb.trans (expect_le_expect fun y _ ↦ ?_)
    refine mul_le_mul_of_nonneg_left (indicatorReal_mono fun hle ↦ ?_) (sq_nonneg _)
    exact hle.trans (mul_le_mul_of_nonneg_left hinf_lt (by positivity))
  have htrunc : μ / (40 * (k : ℝ)) ≤
      𝔼 y, ∑ i ∈ U, fourierCoeff (restrict U y f) {i} ^ 2 *
        indicatorReal (fourierCoeff (restrict U y f) {i} ^ 2 ≤ (18 : ℝ) ^ k * θ) := by
    rw [expect_sum_comm]
    calc μ / (40 * (k : ℝ))
        = (1 / 2 : ℝ) * (μ / (20 * (k : ℝ))) := by ring
      _ ≤ (1 / 2 : ℝ) * 𝔼 y, ∑ i ∈ U, fourierCoeff (restrict U y f) {i} ^ 2 := by gcongr
      _ = ∑ i ∈ U, (1 / 2 : ℝ) * 𝔼 y, fourierCoeff (restrict U y f) {i} ^ 2 := by
          rw [expect_sum_comm, mul_sum]
      _ ≤ ∑ i ∈ U, 𝔼 y, fourierCoeff (restrict U y f) {i} ^ 2 *
            indicatorReal (fourierCoeff (restrict U y f) {i} ^ 2 ≤ (18 : ℝ) ^ k * θ) :=
          sum_le_sum fun i hi ↦ htrunc_i i hi
  -- Step 4: Parseval + Beals level-1 `ℓ¹` bound on `g_y` for every fixed `y`.
  have hpt_y (y : ι → Bool) :
      (∑ i ∈ U, fourierCoeff (restrict U y f) {i} ^ 2 *
          indicatorReal (fourierCoeff (restrict U y f) {i} ^ 2 ≤ (18 : ℝ) ^ k * θ)) -
        4 * (d : ℝ) ^ 2 * √((18 : ℝ) ^ k * θ) ≤
      𝔼 x, (restrict U y f x - restrict U y g x) ^ 2 := by
    set fy := restrict U y f
    set gy := restrict U y g
    set SMALL : Finset ι := U.filter fun i ↦ fourierCoeff fy {i} ^ 2 ≤ (18 : ℝ) ^ k * θ
    have hsmall_sum : ∑ i ∈ U, fourierCoeff fy {i} ^ 2 *
          indicatorReal (fourierCoeff fy {i} ^ 2 ≤ (18 : ℝ) ^ k * θ) =
        ∑ i ∈ SMALL, fourierCoeff fy {i} ^ 2 := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases h : fourierCoeff fy {i} ^ 2 ≤ (18 : ℝ) ^ k * θ <;> simp [h]
    have hparseval : ∑ i ∈ SMALL, (fourierCoeff fy {i} - fourierCoeff gy {i}) ^ 2 ≤
        𝔼 x, (fy x - gy x) ^ 2 := by
      rw [expect_sq_eq_sum_fourierCoeff_sq (fun x ↦ fy x - gy x)]
      have himg : ∑ i ∈ SMALL, (fourierCoeff fy {i} - fourierCoeff gy {i}) ^ 2 =
          ∑ T ∈ SMALL.image (fun i : ι ↦ ({i} : Finset ι)),
            fourierCoeff (fun x ↦ fy x - gy x) T ^ 2 := by
        rw [sum_image (fun i _ j _ h ↦ singleton_injective h)]
        exact sum_congr rfl fun i _ ↦ by rw [fourierCoeff_sub]
      rw [himg]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hterm_ge (i : ι) (hi : i ∈ SMALL) :
        fourierCoeff fy {i} ^ 2 - 2 * √((18 : ℝ) ^ k * θ) * |fourierCoeff gy {i}| ≤
          (fourierCoeff fy {i} - fourierCoeff gy {i}) ^ 2 := by
      have habs : |fourierCoeff fy {i}| ≤ √((18 : ℝ) ^ k * θ) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (mem_filter.1 hi).2
      have hcross : fourierCoeff fy {i} * fourierCoeff gy {i} ≤
          √((18 : ℝ) ^ k * θ) * |fourierCoeff gy {i}| := by
        calc fourierCoeff fy {i} * fourierCoeff gy {i}
            ≤ |fourierCoeff fy {i} * fourierCoeff gy {i}| := le_abs_self _
          _ = |fourierCoeff fy {i}| * |fourierCoeff gy {i}| := abs_mul _ _
          _ ≤ √((18 : ℝ) ^ k * θ) * |fourierCoeff gy {i}| :=
              mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      nlinarith [sq_nonneg (fourierCoeff gy {i})]
    have hl1_g : ∑ i ∈ SMALL, |fourierCoeff gy {i}| ≤ 2 * (d : ℝ) ^ 2 := by
      calc ∑ i ∈ SMALL, |fourierCoeff gy {i}|
          ≤ ∑ i : ι, |fourierCoeff gy {i}| :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ abs_nonneg _
        _ ≤ 2 * (d : ℝ) ^ 2 := sum_abs_fourierCoeff_singleton_le_two_mul_sq
            (restrict_mem_lowDegree hg U y) (restrict_mem_Icc hgI U y)
    have hsum_ge : (∑ i ∈ SMALL, fourierCoeff fy {i} ^ 2) -
          2 * √((18 : ℝ) ^ k * θ) * ∑ i ∈ SMALL, |fourierCoeff gy {i}| ≤
        ∑ i ∈ SMALL, (fourierCoeff fy {i} - fourierCoeff gy {i}) ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_le_sum fun i hi ↦ hterm_ge i hi
    rw [hsmall_sum]
    have hsqrt_nn : 0 ≤ √((18 : ℝ) ^ k * θ) := Real.sqrt_nonneg _
    nlinarith [hsum_ge.trans hparseval, hl1_g]
  -- Step 5: Average over `y` and verify the explicit constant `C = 8000000`.
  have havg : μ / (40 * (k : ℝ)) - 4 * (d : ℝ) ^ 2 * √((18 : ℝ) ^ k * θ) ≤
      𝔼 x, (f x - g x) ^ 2 := by
    rw [← expect_expect_restrict_sub_sq f g U]
    have h1 := expect_le_expect (s := univ) fun y _ ↦ hpt_y y
    rw [expect_sub_distrib, expect_const univ_nonempty] at h1
    linarith [htrunc, h1]
  have herror_le : 4 * (d : ℝ) ^ 2 * √((18 : ℝ) ^ k * θ) ≤ μ / (80 * (k : ℝ)) := by
    have hk_le_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      exact_mod_cast this.le
    have hsq : (4 * (d : ℝ) ^ 2 * √((18 : ℝ) ^ k * θ)) ^ 2 ≤ (μ / (80 * (k : ℝ))) ^ 2 := by
      have hθ_nn : 0 ≤ (18 : ℝ) ^ k * θ := by positivity
      rw [mul_pow, mul_pow, Real.sq_sqrt hθ_nn, div_pow]
      simp only [θ]
      have hd4 : (d : ℝ) ^ 4 ≠ 0 := by positivity
      have hCk : C ^ k ≠ 0 := by positivity
      have hkR : (0 : ℝ) < k := by exact_mod_cast hk_pos
      have hL : 4 ^ 2 * ((d : ℝ) ^ 2) ^ 2 * ((18 : ℝ) ^ k * (μ ^ 2 / (C ^ k * (d : ℝ) ^ 4))) =
          μ ^ 2 * (16 * (18 : ℝ) ^ k / C ^ k) := by
        field_simp; ring
      rw [hL]
      have hR : μ ^ 2 / (80 * (k : ℝ)) ^ 2 = μ ^ 2 * (1 / (6400 * (k : ℝ) ^ 2)) := by ring
      rw [hR]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg μ)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow_cmp : 16 * (18 : ℝ) ^ k * (6400 * (k : ℝ) ^ 2) ≤ C ^ k := by
        have hk2 : (k : ℝ) ^ 2 ≤ (4 : ℝ) ^ k := by
          calc (k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le_pow 2
            _ = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        calc 16 * (18 : ℝ) ^ k * (6400 * (k : ℝ) ^ 2)
            = 102400 * (18 : ℝ) ^ k * (k : ℝ) ^ 2 := by ring
          _ ≤ 102400 * (18 : ℝ) ^ k * (4 : ℝ) ^ k := by gcongr
          _ = 102400 * (72 : ℝ) ^ k := by rw [mul_assoc, ← mul_pow]; norm_num
          _ ≤ (102400 : ℝ) ^ k * (72 : ℝ) ^ k := by
              gcongr
              exact le_self_pow₀ (by norm_num) (by omega)
          _ = (7372800 : ℝ) ^ k := by rw [← mul_pow]; norm_num
          _ ≤ C ^ k := by gcongr; norm_num [C]
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hmain_ge : μ / (C ^ k * (d : ℝ) ^ 4) ≤ μ / (80 * (k : ℝ)) := by
    refine div_le_div_of_nonneg_left hμ_pos.le (by positivity) ?_
    have hk_le_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      exact_mod_cast this.le
    have h80k : 80 * (k : ℝ) ≤ C ^ k := by
      calc 80 * (k : ℝ) ≤ 80 * (2 : ℝ) ^ k := by linarith
        _ ≤ (80 : ℝ) ^ k * (2 : ℝ) ^ k := by
            gcongr; exact le_self_pow₀ (by norm_num) (by omega)
        _ = (160 : ℝ) ^ k := by rw [← mul_pow]; norm_num
        _ ≤ C ^ k := by gcongr; norm_num [C]
    have hd4 : (1 : ℝ) ≤ (d : ℝ) ^ 4 := one_le_pow₀ hd_ge1
    nlinarith
  have hsub : μ / (40 * (k : ℝ)) - μ / (80 * (k : ℝ)) = μ / (80 * (k : ℝ)) := by ring
  linarith

/-- **Theorem 6.1** (`theorem:main_result`, `main.tex:463-469`): existential statement matching the
paper verbatim (holding without requiring `𝔼[f²] ≤ 1`). -/
theorem distance_from_bounded_low_degree :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k d : ℕ}, 1 ≤ d → ∀ {f g : (Fin n → Bool) → ℝ} {μ : ℝ},
      f ∈ lowDegree ℝ (Fin n) k → g ∈ lowDegree ℝ (Fin n) d → (∀ x, g x ∈ Set.Icc 0 1) →
      μ ≤ ∑ S with ¬ S ⊆ ({j : Fin n | μ ^ 2 / (C ^ k * (d : ℝ) ^ C) ≤ influence j f} :
        Finset (Fin n)), fourierCoeff f S ^ 2 →
      μ / (C ^ k * (d : ℝ) ^ C) ≤ 𝔼 x, (f x - g x) ^ 2 := by
  refine ⟨8000000, by norm_num, fun {n k d} hd {f g μ} hf hg hgI hμ ↦ ?_⟩
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pow : (d : ℝ) ^ (4 : ℕ) ≤ (d : ℝ) ^ (8000000 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hd_ge1 (by norm_num)
  have hden_le : (8000000 : ℝ) ^ k * (d : ℝ) ^ 4 ≤ (8000000 : ℝ) ^ k * (d : ℝ) ^ (8000000 : ℝ) :=
    mul_le_mul_of_nonneg_left hd_pow (by positivity)
  rcases le_or_gt μ 0 with hμ0 | hμ_pos
  · exact (div_nonpos_of_nonpos_of_nonneg hμ0 (by positivity)).trans
      (expect_nonneg fun _ _ ↦ sq_nonneg _)
  have hJ_sub : ({j : Fin n | μ ^ 2 / ((8000000 : ℝ) ^ k * (d : ℝ) ^ 4) ≤ influence j f} :
      Finset (Fin n)) ⊆
      ({j : Fin n | μ ^ 2 / ((8000000 : ℝ) ^ k * (d : ℝ) ^ (8000000 : ℝ)) ≤ influence j f} :
        Finset (Fin n)) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact (div_le_div_of_nonneg_left (sq_nonneg μ) (by positivity) hden_le).trans hj
  have hμ' : μ ≤ ∑ S with ¬ S ⊆
      ({j : Fin n | μ ^ 2 / ((8000000 : ℝ) ^ k * (d : ℝ) ^ 4) ≤ influence j f} : Finset (Fin n)),
      fourierCoeff f S ^ 2 :=
    hμ.trans (sum_le_sum_of_subset_of_nonneg (fun S hS ↦ by
      simp only [mem_filter, mem_univ, true_and] at hS ⊢
      exact fun h ↦ hS (h.trans hJ_sub)) fun _ _ _ ↦ sq_nonneg _)
  have hdist := distance_from_bounded_low_degree_explicit hd hf hg hgI hμ'
  exact (div_le_div_of_nonneg_left hμ_pos.le (by positivity) hden_le).trans hdist

end Theorem61

/-! ### Theorem 6.2 and Theorem 4.2: Improved tail bound for bounded low-degree functions -/

section Theorem62

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Truncation of `f` to Fourier levels `≤ k`. -/
@[nolint defsWithUnderscore]
noncomputable def lowDegreePart (k : ℕ) (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ :=
  fun x ↦ ∑ S with #S ≤ k, fourierCoeff f S * chi ℝ S x

/-- `lowDegreePart k f` has degree at most `k`. -/
private theorem lowDegreePart_mem_lowDegree (k : ℕ) (f : (ι → Bool) → ℝ) :
    lowDegreePart k f ∈ lowDegree ℝ ι k := by
  have hfun : lowDegreePart k f = ∑ S with #S ≤ k, fourierCoeff f S • chi ℝ S := by
    funext x; simp [lowDegreePart]
  rw [hfun]
  exact Submodule.sum_mem (lowDegree ℝ ι k) fun S hS ↦
    Submodule.smul_mem _ _ (lowDegree_mono (mem_filter.1 hS).2 (chi_mem_lowDegree S))

/-- Fourier coefficients of `lowDegreePart k f`. -/
private theorem fourierCoeff_lowDegreePart (k : ℕ) (f : (ι → Bool) → ℝ) (T : Finset ι) :
    fourierCoeff (lowDegreePart k f) T = if #T ≤ k then fourierCoeff f T else 0 := by
  have hfun : lowDegreePart k f =
      fun x ↦ ∑ S : Finset ι, (if #S ≤ k then fourierCoeff f S else 0) * chi ℝ S x := by
    funext x
    simp only [lowDegreePart, ite_mul, zero_mul, ← sum_filter]
  rw [hfun, fourierCoeff_sum_mul_chi]

/-- Influence of `lowDegreePart k f` is at most that of `f`. -/
private theorem influence_lowDegreePart_le (k : ℕ) (f : (ι → Bool) → ℝ) (j : ι) :
    influence j (lowDegreePart k f) ≤ influence j f := by
  rw [influence_eq_sum_fourierCoeff_sq, influence_eq_sum_fourierCoeff_sq]
  refine sum_le_sum fun S _ ↦ ?_
  rw [fourierCoeff_lowDegreePart]
  split_ifs
  · exact le_rfl
  · simp [sq_nonneg]

/-- Squared `L²` distance between `f` and `lowDegreePart k f` equals the Fourier tail above `k`. -/
private theorem expect_lowDegreePart_sub_sq (k : ℕ) (f : (ι → Bool) → ℝ) :
    𝔼 x, (lowDegreePart k f x - f x) ^ 2 = ∑ S with k < #S, fourierCoeff f S ^ 2 := by
  rw [expect_sq_eq_sum_fourierCoeff_sq (fun x ↦ lowDegreePart k f x - f x), sum_filter]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeff_sub, fourierCoeff_lowDegreePart]
  by_cases hS : k < #S
  · have hnot : ¬ #S ≤ k := not_le.2 hS
    simp [hS, hnot]
  · have hle : #S ≤ k := not_lt.1 hS
    simp [hS, hle]

/-- **Theorem 6.2 (repaired, explicit constant `C = 32000000`)**
(`theorem:improved_tail_bound_final`, `main.tex:565-569`):
if `f` has degree `≤ d` (`1 ≤ d`) and values in `[0, 1]`, `θ = μ² / (d^4 · 32000000^k)`, and
`∑_{S ⊈ J} f̂(S)² ≥ μ` for `J = {j | Inf_j[f] ≥ θ}`, then
`∑_{|S| > k} f̂(S)² ≥ μ / (d^4 · 32000000^k)`. -/
theorem improved_tail_bound_final_explicit {d k : ℕ} (hd : 1 ≤ d)
    {f : (ι → Bool) → ℝ} {μ : ℝ} (hf : f ∈ lowDegree ℝ ι d) (hfI : ∀ x, f x ∈ Set.Icc 0 1)
    (hμ : μ ≤ ∑ S with ¬ S ⊆ ({j : ι | μ ^ 2 / ((d : ℝ) ^ 4 * (32000000 : ℝ) ^ k) ≤
      influence j f} : Finset ι), fourierCoeff f S ^ 2) :
    μ / ((d : ℝ) ^ 4 * (32000000 : ℝ) ^ k) ≤ ∑ S with k < #S, fourierCoeff f S ^ 2 := by
  set C : ℝ := 32000000
  set C₀ : ℝ := 8000000
  set θ : ℝ := μ ^ 2 / ((d : ℝ) ^ 4 * C ^ k)
  set J : Finset ι := univ.filter fun j ↦ θ ≤ influence j f
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hden_pos : 0 < (d : ℝ) ^ 4 * C ^ k := by positivity
  rcases le_or_gt μ 0 with hμ0 | hμ_pos
  · exact (div_nonpos_of_nonpos_of_nonneg hμ0 hden_pos.le).trans (sum_nonneg fun _ _ ↦ sq_nonneg _)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- When `k = 0`, every `S ⊈ J` is nonempty, so `∑_{S ⊈ J} f̂(S)² ≤ ∑_{|S| > 0} f̂(S)²`.
    have hle_tail : ∑ S with ¬ S ⊆ J, fourierCoeff f S ^ 2 ≤
        ∑ S with 0 < #S, fourierCoeff f S ^ 2 := by
      refine sum_le_sum_of_subset_of_nonneg (fun S hS ↦ ?_) fun _ _ _ ↦ sq_nonneg _
      have hne : S ≠ ∅ := fun h ↦ (mem_filter.1 hS).2 (h ▸ empty_subset J)
      exact mem_filter.2 ⟨mem_univ _, card_pos.2 (nonempty_iff_ne_empty.2 hne)⟩
    have hd4 : (1 : ℝ) ≤ (d : ℝ) ^ 4 * C ^ 0 := by rw [pow_zero, mul_one]; exact one_le_pow₀ hd_ge1
    exact (div_le_self hμ_pos.le hd4).trans (hμ.trans hle_tail)
  -- For `k ≥ 1`, either the tail is already `≥ μ / 2`, or apply Theorem 6.1 to `lowDegreePart k f`.
  by_cases htail : μ / 2 ≤ ∑ S with k < #S, fourierCoeff f S ^ 2
  · refine le_trans ?_ htail
    refine div_le_div_of_nonneg_left hμ_pos.le two_pos ?_
    have hCk : (2 : ℝ) ≤ C ^ k := by
      calc (2 : ℝ) ≤ C := by norm_num [C]
        _ ≤ C ^ k := le_self_pow₀ (by norm_num [C]) hk.ne'
    have hd4 : (1 : ℝ) ≤ (d : ℝ) ^ 4 := one_le_pow₀ hd_ge1
    nlinarith
  · push Not at htail
    set h := lowDegreePart k f
    set μ' := μ / 2 with hμ'_def
    set θ' := μ' ^ 2 / (C₀ ^ k * (d : ℝ) ^ 4)
    set H : Finset ι := univ.filter fun j ↦ θ' ≤ influence j h
    have hθ_le : θ ≤ θ' := by
      simp only [θ, θ', μ']
      have h4 : 4 * C₀ ^ k ≤ C ^ k := by
        calc (4 : ℝ) * C₀ ^ k ≤ 4 ^ k * C₀ ^ k := by
              gcongr; exact le_self_pow₀ (by norm_num) hk.ne'
          _ = C ^ k := by rw [← mul_pow]; norm_num [C, C₀]
      have hdiv : (μ / 2) ^ 2 / (C₀ ^ k * (d : ℝ) ^ 4) =
          μ ^ 2 / ((d : ℝ) ^ 4 * (4 * C₀ ^ k)) := by ring
      rw [hdiv]
      exact div_le_div_of_nonneg_left (sq_nonneg μ) (by positivity)
        (mul_le_mul_of_nonneg_left h4 (by positivity))
    have hHJ : H ⊆ J := fun j hj ↦ by
      simp only [H, J, mem_filter, mem_univ, true_and] at hj ⊢
      exact hθ_le.trans (hj.trans (influence_lowDegreePart_le k f j))
    have hμ'_le : μ' ≤ ∑ S with ¬ S ⊆ H, fourierCoeff h S ^ 2 := by
      have hsub : ∑ S with ¬ S ⊆ J, fourierCoeff h S ^ 2 ≤
          ∑ S with ¬ S ⊆ H, fourierCoeff h S ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (fun S hS ↦ by
          simp only [mem_filter, mem_univ, true_and] at hS ⊢
          exact fun hsub' ↦ hS (hsub'.trans hHJ)) fun _ _ _ ↦ sq_nonneg _
      have hdiff : ∑ S with ¬ S ⊆ J, fourierCoeff f S ^ 2 ≤
          (∑ S with ¬ S ⊆ J, fourierCoeff h S ^ 2) + ∑ S with k < #S, fourierCoeff f S ^ 2 := by
        rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
        refine sum_le_sum fun S _ ↦ ?_
        rw [fourierCoeff_lowDegreePart]
        by_cases hSJ : ¬ S ⊆ J
        · by_cases hSk : #S ≤ k
          · have hnot : ¬ k < #S := not_lt.2 hSk
            simp [hSJ, hSk, hnot]
          · have hgt : k < #S := not_le.1 hSk
            simp [hSJ, hSk, hgt]
        · simp only [hSJ, ↓reduceIte, zero_add]
          split_ifs <;> positivity
      linarith [hμ'_def]
    have hdist := distance_from_bounded_low_degree_explicit hd (lowDegreePart_mem_lowDegree k f)
      hf hfI hμ'_le
    rw [expect_lowDegreePart_sub_sq k f] at hdist
    refine le_trans ?_ hdist
    simp only [μ']
    rw [div_div]
    refine div_le_div_of_nonneg_left hμ_pos.le (by positivity) ?_
    have h2 : 2 * C₀ ^ k ≤ C ^ k := by
      calc (2 : ℝ) * C₀ ^ k ≤ 4 ^ k * C₀ ^ k := by
            have : (2 : ℝ) ≤ 4 ^ k := (by norm_num : (2 : ℝ) ≤ 4).trans
              (le_self_pow₀ (by norm_num) hk.ne')
            gcongr
        _ = C ^ k := by rw [← mul_pow]; norm_num [C, C₀]
    nlinarith [pow_pos (show (0 : ℝ) < d by linarith) 4]

/-- **Theorem 6.2 (repaired)** (`theorem:improved_tail_bound_final`, `main.tex:565-569`):
existential statement with the corrected influence threshold `θ = μ² / (d^C C^k)`. -/
theorem improved_tail_bound_final :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d k : ℕ}, 1 ≤ d → ∀ {f : (Fin n → Bool) → ℝ} {μ : ℝ},
      f ∈ lowDegree ℝ (Fin n) d → (∀ x, f x ∈ Set.Icc 0 1) →
      μ ≤ ∑ S with ¬ S ⊆ ({j : Fin n | μ ^ 2 / ((d : ℝ) ^ C * C ^ k) ≤ influence j f} :
        Finset (Fin n)), fourierCoeff f S ^ 2 →
      μ / ((d : ℝ) ^ C * C ^ k) ≤ ∑ S with k < #S, fourierCoeff f S ^ 2 := by
  refine ⟨32000000, by norm_num, fun {n d k} hd {f μ} hf hfI hμ ↦ ?_⟩
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pow : (d : ℝ) ^ (4 : ℕ) ≤ (d : ℝ) ^ (32000000 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hd_ge1 (by norm_num)
  have hden_le : (d : ℝ) ^ 4 * (32000000 : ℝ) ^ k ≤
      (d : ℝ) ^ (32000000 : ℝ) * (32000000 : ℝ) ^ k :=
    mul_le_mul_of_nonneg_right hd_pow (by positivity)
  rcases le_or_gt μ 0 with hμ0 | hμ_pos
  · exact (div_nonpos_of_nonpos_of_nonneg hμ0 (by positivity)).trans
      (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hJ_sub : ({j : Fin n | μ ^ 2 / ((d : ℝ) ^ 4 * (32000000 : ℝ) ^ k) ≤ influence j f} :
      Finset (Fin n)) ⊆
      ({j : Fin n | μ ^ 2 / ((d : ℝ) ^ (32000000 : ℝ) * (32000000 : ℝ) ^ k) ≤ influence j f} :
        Finset (Fin n)) := fun j hj ↦ by
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact (div_le_div_of_nonneg_left (sq_nonneg μ) (by positivity) hden_le).trans hj
  have hμ' : μ ≤ ∑ S with ¬ S ⊆
      ({j : Fin n | μ ^ 2 / ((d : ℝ) ^ 4 * (32000000 : ℝ) ^ k) ≤ influence j f} : Finset (Fin n)),
      fourierCoeff f S ^ 2 :=
    hμ.trans (sum_le_sum_of_subset_of_nonneg (fun S hS ↦ by
      simp only [mem_filter, mem_univ, true_and] at hS ⊢
      exact fun h ↦ hS (h.trans hJ_sub)) fun _ _ _ ↦ sq_nonneg _)
  exact (div_le_div_of_nonneg_left hμ_pos.le (by positivity) hden_le).trans
    (improved_tail_bound_final_explicit hd hf hfI hμ')

omit [DecidableEq ι] in
/-- Linear combination of `signVal (x i)` has degree at most `1`. -/
private theorem linear_signVal_mem_lowDegree_one (a : ι → ℝ) :
    (fun x : ι → Bool ↦ ∑ i : ι, a i * signVal (x i)) ∈ lowDegree ℝ ι 1 := by
  classical
  have hfun : (fun x : ι → Bool ↦ ∑ i : ι, a i * signVal (x i)) =
      ∑ i : ι, a i • chi ℝ ({i} : Finset ι) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, chi_singleton]
  rw [hfun]
  exact Submodule.sum_mem (lowDegree ℝ ι 1) fun i _ ↦
    Submodule.smul_mem _ _ (by simpa using chi_mem_lowDegree (F := ℝ) ({i} : Finset ι))

/-- **Counterexample to the literal `Var[f]²` threshold in Theorem 6.2** (`main.tex:568`):
for any `C > 0` and any `1 ≤ d ≤ k`, taking `f(x) = 1/2 + x₀/4 + ∑_{j=1}^m x_j / (4 m)` for
large `m` satisfies `∑_{S ⊈ J} f̂(S)² ≥ μ > 0` for `J = {j | Inf_j[f] ≥ Var[f]² / (d^C C^k)}`,
yet `∑_{|S| > k} f̂(S)² = 0 < μ / (d^C C^k)`. -/
theorem not_improved_tail_bound_final_literal {C : ℝ} (hC : 0 < C) {d k : ℕ}
    (hd : 1 ≤ d) (hdk : d ≤ k) :
    ∃ (n : ℕ) (f : (Fin n → Bool) → ℝ) (μ : ℝ),
      f ∈ lowDegree ℝ (Fin n) d ∧ (∀ x, f x ∈ Set.Icc 0 1) ∧ 0 < μ ∧
      μ ≤ ∑ S with ¬ S ⊆ ({j : Fin n | variance f ^ 2 / ((d : ℝ) ^ C * C ^ k) ≤
        influence j f} : Finset (Fin n)), fourierCoeff f S ^ 2 ∧
      ∑ S with k < #S, fourierCoeff f S ^ 2 < μ / ((d : ℝ) ^ C * C ^ k) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set D : ℝ := (d : ℝ) ^ C * C ^ k
  have hD_pos : 0 < D := by positivity
  set m : ℕ := ⌈16 * D⌉₊ + 1
  have hm_pos : 1 ≤ m := Nat.succ_pos _
  have hmR_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm_pos
  have hm_gt : 16 * D < (m : ℝ) := by
    have h1 : 16 * D ≤ (⌈16 * D⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) = (⌈16 * D⌉₊ : ℝ) + 1 := by simp [m]
    linarith
  set n : ℕ := m + 1
  set a : Fin n → ℝ := fun i ↦ if i = 0 then 1 / 4 else 1 / (4 * (m : ℝ))
  set f : (Fin n → Bool) → ℝ := fun x ↦ (1 / 2 : ℝ) + ∑ i : Fin n, a i * signVal (x i)
  have hf_deg1 : f ∈ lowDegree ℝ (Fin n) 1 :=
    Submodule.add_mem _ (const_mem_lowDegree 1 _) (linear_signVal_mem_lowDegree_one a)
  have hf_deg : f ∈ lowDegree ℝ (Fin n) d := lowDegree_mono hd hf_deg1
  have hfI (x : Fin n → Bool) : f x ∈ Set.Icc (0 : ℝ) 1 := by
    have hsum_abs : |∑ i : Fin n, a i * signVal (x i)| ≤ 1 / 2 := by
      calc |∑ i : Fin n, a i * signVal (x i)|
          ≤ ∑ i : Fin n, |a i * signVal (x i)| := abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin n, a i := by
            refine sum_congr rfl fun i _ ↦ ?_
            have hai : 0 ≤ a i := by dsimp [a]; split_ifs <;> positivity
            rw [abs_mul, abs_signVal, mul_one, abs_of_nonneg hai]
        _ = (1 / 4 : ℝ) + ∑ i ∈ univ.erase (0 : Fin n), (1 / (4 * (m : ℝ))) := by
            rw [← add_sum_erase univ a (mem_univ (0 : Fin n))]
            refine congrArg₂ (· + ·) (by simp [a]) (sum_congr rfl fun i hi ↦ ?_)
            have hne : i ≠ 0 := (mem_erase.1 hi).1
            simp [a, hne]
        _ = 1 / 2 := by
            rw [sum_const, card_erase_of_mem (mem_univ (0 : Fin n)), card_univ, Fintype.card_fin,
              show n - 1 = m by omega, nsmul_eq_mul]
            field_simp; ring
    have h1 := abs_le.1 hsum_abs
    exact ⟨by dsimp [f]; linarith [h1.1], by dsimp [f]; linarith [h1.2]⟩
  have hfc (S : Finset (Fin n)) :
      fourierCoeff f S =
        (if S = ∅ then (1 / 2 : ℝ) else 0) +
          ∑ i : Fin n, if ({i} : Finset (Fin n)) = S then a i else 0 := by
    have hfun : f = fun x ↦ (1 / 2 : ℝ) + ∑ i : Fin n, a i * chi ℝ {i} x := by
      funext x
      simp only [f, chi_singleton]
    rw [hfun, fourierCoeff_add, fourierCoeff_const, fourierCoeff_sum_mul]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [fourierCoeff_chi]
    split_ifs <;> ring
  have hfc_single (j : Fin n) : fourierCoeff f {j} = a j := by
    rw [hfc]
    have hne : ({j} : Finset (Fin n)) ≠ ∅ := singleton_ne_empty j
    rw [ite_eq_right hne, zero_add, sum_eq_single j]
    · simp
    · intro i _ hij; rw [ite_eq_right (fun h ↦ hij (singleton_injective h))]
    · simp
  have hfc_gt1 (S : Finset (Fin n)) (hS : 1 < #S) : fourierCoeff f S = 0 :=
    mem_lowDegree_iff_fourierCoeff_eq_zero.1 hf_deg1 S hS
  have hinf_eq (j : Fin n) : influence j f = a j ^ 2 := by
    rw [influence_eq_sum_fourierCoeff_sq, sum_eq_single ({j} : Finset (Fin n))]
    · rw [hfc_single]
    · intro S hS hSj
      have hjS : j ∈ S := (mem_filter.1 hS).2
      have hgt : 1 < #S := by
        have hpos : 0 < #S := card_pos.2 ⟨j, hjS⟩
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt
        · exfalso
          obtain ⟨i, rfl⟩ := card_eq_one.1 h1.symm
          exact hSj (by simp [mem_singleton.1 hjS])
        · exact hgt
      simp [hfc_gt1 S hgt]
    · intro h
      exact absurd (mem_filter.2 ⟨mem_univ ({j} : Finset (Fin n)), mem_singleton_self j⟩) h
  have hvar_ge : (1 / 16 : ℝ) ≤ variance f := by
    rw [variance_eq_sum_fourierCoeff_sq]
    have hmem0 : ({0} : Finset (Fin n)) ∈ (univ.filter fun S : Finset (Fin n) ↦ S ≠ ∅) :=
      mem_filter.2 ⟨mem_univ _, singleton_ne_empty (0 : Fin n)⟩
    have hsingle := single_le_sum (f := fun S : Finset (Fin n) ↦ fourierCoeff f S ^ 2)
      (fun _ _ ↦ sq_nonneg _) hmem0
    rw [hfc_single] at hsingle
    have ha0 : a 0 = 1 / 4 := by simp [a]
    rw [ha0] at hsingle
    linarith
  set J : Finset (Fin n) := univ.filter fun j ↦ variance f ^ 2 / D ≤ influence j f
  have hJ_sub : J ⊆ {0} := by
    intro j hj
    simp only [J, mem_filter, mem_univ, true_and, hinf_eq] at hj
    by_contra hne0
    have hne : j ≠ 0 := fun h ↦ hne0 (mem_singleton.2 h)
    have haj : a j = 1 / (4 * (m : ℝ)) := by simp [a, hne]
    rw [haj] at hj
    have hlo : (1 / 256 : ℝ) / D ≤ variance f ^ 2 / D := by
      gcongr; nlinarith
    have hlt : (1 / (4 * (m : ℝ))) ^ 2 < (1 / 256 : ℝ) / D := by
      rw [div_pow, one_pow, mul_pow, div_lt_div_iff₀ (by positivity) hD_pos]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
      have hm2 : 16 * D < (m : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith
  set μ : ℝ := 1 / (16 * (m : ℝ))
  refine ⟨n, f, μ, hf_deg, hfI, by positivity, ?_, ?_⟩
  · have hsum_ge : ∑ j ∈ univ.erase (0 : Fin n), fourierCoeff f {j} ^ 2 ≤
        ∑ S with ¬ S ⊆ J, fourierCoeff f S ^ 2 := by
      rw [← sum_image (f := fun S ↦ fourierCoeff f S ^ 2)
        (g := fun j : Fin n ↦ ({j} : Finset (Fin n))) (fun i _ j _ h ↦ singleton_injective h)]
      refine sum_le_sum_of_subset_of_nonneg (fun S hS ↦ ?_) fun _ _ _ ↦ sq_nonneg _
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hS
      refine mem_filter.2 ⟨mem_univ _, fun hsub ↦ ?_⟩
      have hj0 : j ∈ ({0} : Finset (Fin n)) := hJ_sub (hsub (mem_singleton_self j))
      exact (mem_erase.1 hj).1 (mem_singleton.1 hj0)
    have hcalc : ∑ j ∈ univ.erase (0 : Fin n), fourierCoeff f {j} ^ 2 = μ := by
      have hterm (j : Fin n) (hj : j ∈ univ.erase (0 : Fin n)) :
          fourierCoeff f {j} ^ 2 = 1 / (16 * (m : ℝ) ^ 2) := by
        rw [hfc_single]
        have hne : j ≠ 0 := (mem_erase.1 hj).1
        simp only [a, hne, ↓reduceIte, div_pow, one_pow, mul_pow]
        norm_num
      rw [sum_congr rfl hterm, sum_const, card_erase_of_mem (mem_univ (0 : Fin n)), card_univ,
        Fintype.card_fin, show n - 1 = m by omega, nsmul_eq_mul]
      simp only [μ]
      field_simp
    exact hcalc ▸ hsum_ge
  · have htail0 : ∑ S with k < #S, fourierCoeff f S ^ 2 = 0 := by
      refine sum_eq_zero fun S hS ↦ ?_
      have hgt : 1 < #S := by have := (mem_filter.1 hS).2; omega
      simp [hfc_gt1 S hgt]
    rw [htail0]
    positivity

/-- **Theorem 4.2** (`thm:improved_tail`, `main.tex:211-216`):
there exists a universal constant `C > 0` such that every degree-`≤ d` (`1 ≤ d`) function
`f : {-1, 1}^n → [0, 1]` with Fourier tail `≤ ε / (C^k d^C)` above level `k` is an
`(ε, ε⁻² d^C C^k)`-junta. -/
theorem improved_tail_junta :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d k : ℕ}, 1 ≤ d → ∀ {f : (Fin n → Bool) → ℝ} {ε : ℝ},
      f ∈ lowDegree ℝ (Fin n) d → (∀ x, f x ∈ Set.Icc 0 1) → 0 < ε →
      ∑ S with k < #S, fourierCoeff f S ^ 2 ≤ ε / (C ^ k * (d : ℝ) ^ C) →
      IsApproxJunta ε (ε⁻¹ ^ 2 * (d : ℝ) ^ C * C ^ k) f := by
  set C₀ : ℝ := 32000000
  set C : ℝ := 2 * C₀
  refine ⟨C, by positivity, fun {n d k} hd {f ε} hf hfI hε htail ↦ ?_⟩
  rw [isApproxJunta_iff_exists_subset]
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨∅, by rw [card_empty, Nat.cast_zero]; positivity, ?_⟩
    have hle : ∑ S with ¬ S ⊆ (∅ : Finset (Fin n)), fourierCoeff f S ^ 2 ≤
        ∑ S with 0 < #S, fourierCoeff f S ^ 2 := by
      refine sum_le_sum_of_subset_of_nonneg (fun S hS ↦ ?_) fun _ _ _ ↦ sq_nonneg _
      have hne : S ≠ ∅ := fun h ↦ (mem_filter.1 hS).2 (h ▸ subset_rfl)
      exact mem_filter.2 ⟨mem_univ _, card_pos.2 (nonempty_iff_ne_empty.2 hne)⟩
    have hden : (1 : ℝ) ≤ C ^ 0 * (d : ℝ) ^ C := by
      rw [pow_zero, one_mul]; exact Real.one_le_rpow hd_ge1 (by positivity)
    exact hle.trans (htail.trans (div_le_self hε.le hden))
  · set θ : ℝ := ε ^ 2 / ((d : ℝ) ^ 4 * C₀ ^ k)
    set J : Finset (Fin n) := univ.filter fun j ↦ θ ≤ influence j f
    have hJ_card : (#J : ℝ) ≤ ε⁻¹ ^ 2 * (d : ℝ) ^ C * C ^ k := by
      have htot : totalInfluence f ≤ (d : ℝ) := by
        calc totalInfluence f ≤ (d : ℝ) * variance f := totalInfluence_le_mul_variance_of_degree hf
          _ ≤ (d : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (variance_le_one_of_mem_Icc hfI) (by positivity)
          _ = d := mul_one _
      have hcard := card_filter_le_influence_le_div_of_totalInfluence_le f
        (by positivity : 0 < θ) htot
      refine hcard.trans ?_
      have heq : (d : ℝ) / θ = ε⁻¹ ^ 2 * (d : ℝ) ^ 5 * C₀ ^ k := by
        simp only [θ]; field_simp
      rw [heq]
      have hd5 : (d : ℝ) ^ (5 : ℕ) ≤ (d : ℝ) ^ C := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hd_ge1 (by norm_num [C, C₀])
      have hCk : C₀ ^ k ≤ C ^ k := by gcongr; norm_num [C, C₀]
      gcongr
    refine ⟨J, hJ_card, ?_⟩
    by_contra hgt
    push Not at hgt
    have hlb := improved_tail_bound_final_explicit hd hf hfI hgt.le
    have hstrict : ε / (C ^ k * (d : ℝ) ^ C) < ε / ((d : ℝ) ^ 4 * C₀ ^ k) := by
      refine div_lt_div_of_pos_left hε (by positivity) ?_
      have hd4 : (d : ℝ) ^ (4 : ℕ) ≤ (d : ℝ) ^ C := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hd_ge1 (by norm_num [C, C₀])
      have hCk : C₀ ^ k < C ^ k := by
        have h1 : C₀ < C := by norm_num [C, C₀]
        exact pow_lt_pow_left₀ h1 (by positivity) hk.ne'
      calc (d : ℝ) ^ 4 * C₀ ^ k < (d : ℝ) ^ 4 * C ^ k :=
            mul_lt_mul_of_pos_left hCk (by positivity)
        _ ≤ (d : ℝ) ^ C * C ^ k := mul_le_mul_of_nonneg_right hd4 (by positivity)
        _ = C ^ k * (d : ℝ) ^ C := mul_comm _ _
    linarith

end Theorem62

end Papers.arxiv_2402_13952
