module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravi Dwivedi, Vivek Sahai, "On the discrete analogues of Appell function $F_2$",
arXiv:2401.06501 (arXiv:2401.06501v1), https://arxiv.org/abs/2401.06501.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Papers.arxiv_2401_06501.Operators

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Euler Beta and Laplace-Gamma Integral Representations for Discrete Appell Functions

Euler Beta double-integral and Laplace-Gamma single-integral representations in terms of Kampé de
Fériet hypergeometric functions for the discrete Appell functions $\mathcal{F}_2^{(1)}$ and
$\mathcal{F}_2^{(2)}$ of Ravi Dwivedi and Vivek Sahai (`arXiv:2401.06501v1`), together with
counterexamples witnessing the necessity of the real-part and termination hypotheses omitted in the
source text, formalized under standard Lean axioms.

## Main declarations

- **Euler Beta ratio identity**: `ascPochhammer_div_eq_beta_integral` (reusing
  `Complex.Gamma_add_nat_eq_Gamma_mul_ascPochhammer`,
  `Complex.integrableOn_exp_neg_mul_cpow_mul_pow`, and
  `Complex.integral_exp_neg_mul_cpow_mul_pow_eq` from `DiscreteEuler`).
- **Section 2.2 integral representations for `discreteAppellF2₁`**:
  `discreteAppellF2₁_beta_integral`, `discreteAppellF2₁_gamma_integral_a`,
  `discreteAppellF2₁_gamma_integral_b₁`, `discreteAppellF2₁_gamma_integral_b₂`,
  `discreteAppellF2₁_gamma_integral_t₁`, `discreteAppellF2₁_gamma_integral_t₂`.
- **Section 6.1 integral representations for `discreteAppellF2₂`**:
  `discreteAppellF2₂_beta_integral`, `discreteAppellF2₂_gamma_integral_a`,
  `discreteAppellF2₂_gamma_integral_b₁`, `discreteAppellF2₂_gamma_integral_b₂`,
  `discreteAppellF2₂_gamma_integral_t`.
- **Counterexamples for omitted convergence hypotheses**:
  `not_intervalIntegrable_beta_kernel_neg_half`,
  `not_summable_kampeDeFeriet_gamma_t₁_integrand`.

## Source correspondence

- Section 2.2, `main.tex` lines 190–251 (Theorem 2.1 `\label{t7}`, equations `\label{1.18}` and
  `\label{58}`): `ascPochhammer_div_eq_beta_integral`, `discreteAppellF2₁_beta_integral`.
- Section 2.2, `main.tex` lines 252–284 (equation `\label{3.9}` and companion Gamma integrals):
  `discreteAppellF2₁_gamma_integral_a`,
  `discreteAppellF2₁_gamma_integral_b₁`, `discreteAppellF2₁_gamma_integral_b₂`,
  `discreteAppellF2₁_gamma_integral_t₁`, `discreteAppellF2₁_gamma_integral_t₂`.
- Section 6.1, `main.tex` lines 660–693 (Theorem 6.1):
  `discreteAppellF2₂_beta_integral`, `discreteAppellF2₂_gamma_integral_a`,
  `discreteAppellF2₂_gamma_integral_b₁`, `discreteAppellF2₂_gamma_integral_b₂`,
  `discreteAppellF2₂_gamma_integral_t`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators
open MeasureTheory Polynomial

/-! ### Section 1: Pochhammer-Gamma and Euler Beta Ratio Identities -/

private lemma intervalIntegrable_beta_pochhammer {b c : ℂ} (hb : 0 < b.re) (hbc : b.re < c.re)
    (m : ℕ) :
    IntervalIntegrable
      (fun u : ℝ ↦ (u : ℂ) ^ (b + m - 1) * (1 - (u : ℂ)) ^ (c - b - 1))
      volume 0 1 := by
  have hbm : 0 < (b + (m : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hcb : 0 < (c - b).re := by
    simp only [Complex.sub_re]
    linarith
  exact Complex.betaIntegral_convergent hbm hcb

/-- Euler Beta integral formula for a ratio of ascending Pochhammer symbols
(`main.tex` eq. `\label{58}`): for `0 < b.re < c.re`,
`(b)_m / (c)_m = (Γ(c) / (Γ(b) Γ(c - b))) ∫_0^1 u^{b + m - 1} (1 - u)^{c - b - 1} du`. -/
theorem ascPochhammer_div_eq_beta_integral {b c : ℂ} (hb : 0 < b.re) (hbc : b.re < c.re)
    (m : ℕ) :
    (ascPochhammer ℂ m).eval b / (ascPochhammer ℂ m).eval c =
      (Complex.Gamma c / (Complex.Gamma b * Complex.Gamma (c - b))) *
        ∫ u : ℝ in (0 : ℝ)..1, (u : ℂ) ^ (b + m - 1) * (1 - (u : ℂ)) ^ (c - b - 1) := by
  have hbm : 0 < (b + (m : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hcb : 0 < (c - b).re := by
    simp only [Complex.sub_re]
    linarith
  have hc : 0 < c.re := lt_trans hb hbc
  have hcm : 0 < (c + (m : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hβ : (∫ u : ℝ in (0 : ℝ)..1, (u : ℂ) ^ (b + m - 1) * (1 - (u : ℂ)) ^ (c - b - 1)) =
      Complex.Gamma (b + m) * Complex.Gamma (c - b) / Complex.Gamma (c + m) := by
    have h1 : (∫ u : ℝ in (0 : ℝ)..1, (u : ℂ) ^ (b + m - 1) * (1 - (u : ℂ)) ^ (c - b - 1)) =
        Complex.betaIntegral (b + m) (c - b) := rfl
    rw [h1, Complex.betaIntegral_eq_Gamma_mul_div (b + m) (c - b) hbm hcb]
    congr 2
    ring
  have hba : ∀ n : ℕ, b + (n : ℂ) ≠ 0 := fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hca : ∀ n : ℕ, c + (n : ℂ) ≠ 0 := fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hGb : Complex.Gamma b ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hb
  have hGc : Complex.Gamma c ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hc
  have hGcb : Complex.Gamma (c - b) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hcb
  have hGcm : Complex.Gamma (c + m) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hcm
  have hGb_m : (ascPochhammer ℂ m).eval b = Complex.Gamma (b + m) / Complex.Gamma b :=
    eq_div_of_mul_eq hGb
      (by rw [mul_comm, ← Complex.Gamma_add_nat_eq_Gamma_mul_ascPochhammer hba m])
  have hGc_m : (ascPochhammer ℂ m).eval c = Complex.Gamma (c + m) / Complex.Gamma c :=
    eq_div_of_mul_eq hGc
      (by rw [mul_comm, ← Complex.Gamma_add_nat_eq_Gamma_mul_ascPochhammer hca m])
  rw [hβ, hGb_m, hGc_m]
  field_simp [hGb, hGc, hGcb, hGcm]

/-! ### Section 2: Finite-Sum Quotient Reductions and Integral Interchange Helpers -/

private theorem discreteAppellF2₁_eq_sum_div (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y =
      ∑ m ∈ Finset.range (t₁ / k₁ + 1), ∑ n ∈ Finset.range (t₂ / k₂ + 1),
        discreteAppellF2₁Term a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y (m, n) := by
  rw [discreteAppellF2₁_eq_sum_box a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ t₁ t₂ hk₁ hk₂ le_rfl le_rfl x y]
  have hsub₁ : Finset.range (t₁ / k₁ + 1) ⊆ Finset.range (t₁ + 1) :=
    Finset.range_mono (Nat.add_le_add_right (Nat.div_le_self t₁ k₁) 1)
  have hsub₂ : Finset.range (t₂ / k₂ + 1) ⊆ Finset.range (t₂ + 1) :=
    Finset.range_mono (Nat.add_le_add_right (Nat.div_le_self t₂ k₂) 1)
  rw [← Finset.sum_subset hsub₁]
  · refine Finset.sum_congr rfl fun m _ ↦ (Finset.sum_subset hsub₂ fun n _ hn ↦ ?_).symm
    have hlt : t₂ < n * k₂ :=
      (Nat.div_lt_iff_lt_mul hk₂).mp (by simp only [Finset.mem_range] at hn; omega)
    rw [discreteAppellF2₁Term_def, ascPochhammer_neg_natCast_mul_eq_zero hk₂ hlt]
    simp
  · intro m _ hm
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hlt : t₁ < m * k₁ :=
      (Nat.div_lt_iff_lt_mul hk₁).mp (by simp only [Finset.mem_range] at hm; omega)
    rw [discreteAppellF2₁Term_def, ascPochhammer_neg_natCast_mul_eq_zero hk₁ hlt]
    simp

private theorem discreteAppellF2₂_eq_sum_div (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y =
      ∑ m ∈ Finset.range (t / k + 1), ∑ n ∈ Finset.range (t / k + 1),
        discreteAppellF2₂Term a b₁ b₂ c₁ c₂ (t : ℂ) k x y (m, n) := by
  rw [discreteAppellF2₂_eq_sum_box a b₁ b₂ c₁ c₂ t k t t hk le_rfl le_rfl x y]
  have hsub : Finset.range (t / k + 1) ⊆ Finset.range (t + 1) :=
    Finset.range_mono (Nat.add_le_add_right (Nat.div_le_self t k) 1)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m _ ↦ (Finset.sum_subset hsub fun n _ hn ↦ ?_).symm
    have hlt : t < (m + n) * k :=
      (Nat.div_lt_iff_lt_mul hk).mp (by simp only [Finset.mem_range] at hn; omega)
    rw [discreteAppellF2₂Term_def, ascPochhammer_neg_natCast_mul_eq_zero hk hlt]
    simp
  · intro m _ hm
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hlt : t < (m + n) * k :=
      (Nat.div_lt_iff_lt_mul hk).mp (by simp only [Finset.mem_range] at hm; omega)
    rw [discreteAppellF2₂Term_def, ascPochhammer_neg_natCast_mul_eq_zero hk hlt]
    simp

private lemma integrable_finset_sum_fun {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun u ↦ ∑ i ∈ s, f i u) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma bochner_integral_finset_sum {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ u, (∑ i ∈ s, f i u) ∂μ) = ∑ i ∈ s, ∫ u, f i u ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa (integrable_finset_sum_fun s hfs), ih hfs]

private lemma intervalIntegrable_finset_sum_fun {ι : Type*} (s : Finset ι) {a b : ℝ}
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u ↦ ∑ i ∈ s, f i u) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {a b : ℝ}
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ u in a..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hfj : IntervalIntegrable (f j) volume a b := hf j (Finset.mem_insert_self j s)
    have hfs : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add hfj (intervalIntegrable_finset_sum_fun s hfs), ih hfs]

private theorem intervalIntegrable_beta_mul_pow {b c : ℂ} (hb : 0 < b.re) (hbc : b.re < c.re)
    (m : ℕ) :
    IntervalIntegrable
      (fun u : ℝ ↦ (u : ℂ) ^ (b - 1) * (1 - (u : ℂ)) ^ (c - b - 1) * (u : ℂ) ^ m)
      volume 0 1 := by
  rw [intervalIntegrable_iff]
  have hbase := (intervalIntegrable_iff.mp (intervalIntegrable_beta_pochhammer hb hbc m))
  refine hbase.congr_fun (fun u hu ↦ ?_) measurableSet_uIoc
  rw [Set.uIoc_of_le zero_le_one] at hu
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
  dsimp only
  rw [mul_right_comm, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hu0]
  congr 2
  ring

private theorem beta_integral_mul_pow_eq {b c : ℂ} (hb : 0 < b.re) (hbc : b.re < c.re)
    (m : ℕ) :
    (Complex.Gamma c / (Complex.Gamma b * Complex.Gamma (c - b))) *
        (∫ u : ℝ in (0 : ℝ)..1,
          (u : ℂ) ^ (b - 1) * (1 - (u : ℂ)) ^ (c - b - 1) * (u : ℂ) ^ m) =
      (ascPochhammer ℂ m).eval b / (ascPochhammer ℂ m).eval c := by
  rw [ascPochhammer_div_eq_beta_integral hb hbc m]
  congr 1
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ ?_)
  rw [Set.uIoc_of_le zero_le_one] at hu
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
  rw [mul_right_comm, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hu0]
  congr 2
  ring

private theorem beta_double_integral_sum_eq {b₁ b₂ c₁ c₂ : ℂ} (hb₁ : 0 < b₁.re)
    (hcb₁ : b₁.re < c₁.re) (hb₂ : 0 < b₂.re) (hcb₂ : b₂.re < c₂.re)
    (M N : ℕ) (coeff : ℕ → ℕ → ℂ) (Phi : ℂ → ℂ → ℂ)
    (hPhi : ∀ u v : ℝ, Phi (u : ℂ) (v : ℂ) =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        coeff m n * (u : ℂ) ^ m * (v : ℂ) ^ n) :
    (Complex.Gamma c₁ * Complex.Gamma c₂ /
        (Complex.Gamma b₁ * Complex.Gamma b₂ *
          Complex.Gamma (c₁ - b₁) * Complex.Gamma (c₂ - b₂))) *
      (∫ v : ℝ in (0 : ℝ)..1, ∫ u : ℝ in (0 : ℝ)..1,
        (u : ℂ) ^ (b₁ - 1) * (v : ℂ) ^ (b₂ - 1) *
          (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1) *
          Phi (u : ℂ) (v : ℂ)) =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        coeff m n * ((ascPochhammer ℂ m).eval b₁ / (ascPochhammer ℂ m).eval c₁) *
          ((ascPochhammer ℂ n).eval b₂ / (ascPochhammer ℂ n).eval c₂) := by
  have hinner : ∀ v : ℝ,
      (∫ u : ℝ in (0 : ℝ)..1,
        (u : ℂ) ^ (b₁ - 1) * (v : ℂ) ^ (b₂ - 1) *
          (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1) *
          Phi (u : ℂ) (v : ℂ)) =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        (coeff m n *
          (∫ u : ℝ in (0 : ℝ)..1,
            (u : ℂ) ^ (b₁ - 1) * (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (u : ℂ) ^ m)) *
          ((v : ℂ) ^ (b₂ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1) * (v : ℂ) ^ n) := by
    intro v
    have hrew : (fun u : ℝ ↦
        (u : ℂ) ^ (b₁ - 1) * (v : ℂ) ^ (b₂ - 1) *
          (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1) *
          Phi (u : ℂ) (v : ℂ)) =
      fun u : ℝ ↦ ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        (coeff m n * ((v : ℂ) ^ (b₂ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1) * (v : ℂ) ^ n)) *
          ((u : ℂ) ^ (b₁ - 1) * (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (u : ℂ) ^ m) := by
      ext u
      rw [hPhi u v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hrew, intervalIntegral_finset_sum]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [intervalIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]
        ring
      · intro n _
        exact (intervalIntegrable_beta_mul_pow hb₁ hcb₁ m).const_mul _
    · intro m _
      refine intervalIntegrable_finset_sum_fun _ fun n _ ↦ ?_
      exact (intervalIntegrable_beta_mul_pow hb₁ hcb₁ m).const_mul _
  simp_rw [hinner]
  rw [intervalIntegral_finset_sum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral_finset_sum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, ← beta_integral_mul_pow_eq hb₁ hcb₁ m,
        ← beta_integral_mul_pow_eq hb₂ hcb₂ n]
      ring
    · intro n _
      exact (intervalIntegrable_beta_mul_pow hb₂ hcb₂ n).const_mul _
  · intro m _
    refine intervalIntegrable_finset_sum_fun _ fun n _ ↦ ?_
    exact (intervalIntegrable_beta_mul_pow hb₂ hcb₂ n).const_mul _

private theorem gamma_integral_sum_eq {w : ℂ} (hw : 0 < w.re) (M N : ℕ)
    (deg : ℕ → ℕ → ℕ) (coeff : ℕ → ℕ → ℂ) (Psi : ℂ → ℂ)
    (hPsi : ∀ u : ℝ, Psi (u : ℂ) =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        coeff m n * (u : ℂ) ^ deg m n) :
    (1 / Complex.Gamma w) *
        (∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (w - 1) * Psi (u : ℂ)) =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        coeff m n * (ascPochhammer ℂ (deg m n)).eval w := by
  have hrew : (fun u : ℝ ↦ Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (w - 1) * Psi (u : ℂ)) =
      fun u : ℝ ↦ ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        coeff m n *
          (((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (w - 1) * (u : ℂ) ^ deg m n) := by
    ext u
    rw [hPsi u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.ofReal_exp, Complex.ofReal_neg]
    ring
  rw [hrew, bochner_integral_finset_sum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [bochner_integral_finset_sum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hw_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw
      rw [integral_const_mul, Complex.integral_exp_neg_mul_cpow_mul_pow_eq hw (deg m n)]
      field_simp [hw_ne]
    · intro n _
      exact (Complex.integrableOn_exp_neg_mul_cpow_mul_pow hw (deg m n)).const_mul _
  · intro m _
    refine integrable_finset_sum_fun _ fun n _ ↦ ?_
    exact (Complex.integrableOn_exp_neg_mul_cpow_mul_pow hw (deg m n)).const_mul _

private lemma kampeDeFerietTerm_split_BC (A B₀ C₀ E F : List ℂ) (t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (w₁ w₂ : ℂ) (m n : ℕ) :
    kampeDeFerietTerm A (B₀ ++ pochhammerSplitParams t₁ k₁)
      (C₀ ++ pochhammerSplitParams t₂ k₂) [] E F
      ((-(k₁ : ℂ)) ^ k₁ * w₁) ((-(k₂ : ℂ)) ^ k₂ * w₂) (m, n) =
      ((A.map fun α ↦ (ascPochhammer ℂ (m + n)).eval α).prod *
        (B₀.map fun β ↦ (ascPochhammer ℂ m).eval β).prod *
        (C₀.map fun γ ↦ (ascPochhammer ℂ n).eval γ).prod *
        ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
      ((E.map fun ε ↦ (ascPochhammer ℂ m).eval ε).prod *
        (F.map fun ζ ↦ (ascPochhammer ℂ n).eval ζ).prod *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * w₁ ^ m * w₂ ^ n := by
  rw [kampeDeFerietTerm_def, List.map_append, List.prod_append, List.map_append,
    List.prod_append, List.map_nil, List.prod_nil, one_mul, mul_pow, mul_pow]
  have h₁ := neg_one_pow_mul_ascPochhammer_eq_pochhammerSplitParams t₁ m k₁
  have h₂ := neg_one_pow_mul_ascPochhammer_eq_pochhammerSplitParams t₂ n k₂
  linear_combination
    -((A.map fun α ↦ (ascPochhammer ℂ (m + n)).eval α).prod *
      (B₀.map fun β ↦ (ascPochhammer ℂ m).eval β).prod *
      (C₀.map fun γ ↦ (ascPochhammer ℂ n).eval γ).prod *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) *
      w₁ ^ m * w₂ ^ n /
      ((E.map fun ε ↦ (ascPochhammer ℂ m).eval ε).prod *
        (F.map fun ζ ↦ (ascPochhammer ℂ n).eval ζ).prod *
        (m.factorial : ℂ) * (n.factorial : ℂ))) * h₁ -
    ((A.map fun α ↦ (ascPochhammer ℂ (m + n)).eval α).prod *
      (B₀.map fun β ↦ (ascPochhammer ℂ m).eval β).prod *
      (C₀.map fun γ ↦ (ascPochhammer ℂ n).eval γ).prod *
      (((-(k₁ : ℂ)) ^ k₁) ^ m *
        ((pochhammerSplitParams t₁ k₁).map fun β ↦ (ascPochhammer ℂ m).eval β).prod) *
      w₁ ^ m * w₂ ^ n /
      ((E.map fun ε ↦ (ascPochhammer ℂ m).eval ε).prod *
        (F.map fun ζ ↦ (ascPochhammer ℂ n).eval ζ).prod *
        (m.factorial : ℂ) * (n.factorial : ℂ))) * h₂

private lemma kampeDeFerietTerm_split_A (A₀ B C E F : List ℂ) (t : ℂ) (k : ℕ)
    (w₁ w₂ : ℂ) (m n : ℕ) :
    kampeDeFerietTerm (A₀ ++ pochhammerSplitParams t k) B C [] E F
      ((-(k : ℂ)) ^ k * w₁) ((-(k : ℂ)) ^ k * w₂) (m, n) =
      ((A₀.map fun α ↦ (ascPochhammer ℂ (m + n)).eval α).prod *
        (B.map fun β ↦ (ascPochhammer ℂ m).eval β).prod *
        (C.map fun γ ↦ (ascPochhammer ℂ n).eval γ).prod *
        ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-t))) /
      ((E.map fun ε ↦ (ascPochhammer ℂ m).eval ε).prod *
        (F.map fun ζ ↦ (ascPochhammer ℂ n).eval ζ).prod *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * w₁ ^ m * w₂ ^ n := by
  rw [kampeDeFerietTerm_def, List.map_append, List.prod_append, List.map_nil, List.prod_nil,
    one_mul, mul_pow, mul_pow]
  have h := neg_one_pow_mul_ascPochhammer_eq_pochhammerSplitParams t (m + n) k
  rw [pow_add] at h
  linear_combination
    -((A₀.map fun α ↦ (ascPochhammer ℂ (m + n)).eval α).prod *
      (B.map fun β ↦ (ascPochhammer ℂ m).eval β).prod *
      (C.map fun γ ↦ (ascPochhammer ℂ n).eval γ).prod *
      w₁ ^ m * w₂ ^ n /
      ((E.map fun ε ↦ (ascPochhammer ℂ m).eval ε).prod *
        (F.map fun ζ ↦ (ascPochhammer ℂ n).eval ζ).prod *
        (m.factorial : ℂ) * (n.factorial : ℂ))) * h

/-! ### Section 3: Integral Representations for `discreteAppellF2₁` (`main.tex` Section 2.2) -/

/-- Euler Beta double-integral representation for `ℱ₂⁽¹⁾` in terms of a Kampé de Fériet
hypergeometric function. -/
theorem discreteAppellF2₁_beta_integral (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hb₁ : 0 < b₁.re) (hcb₁ : b₁.re < c₁.re)
    (hb₂ : 0 < b₂.re) (hcb₂ : b₂.re < c₂.re) (x y : ℂ) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y =
      (Complex.Gamma c₁ * Complex.Gamma c₂ /
          (Complex.Gamma b₁ * Complex.Gamma b₂ *
            Complex.Gamma (c₁ - b₁) * Complex.Gamma (c₂ - b₂))) *
        ∫ v : ℝ in (0 : ℝ)..1, ∫ u : ℝ in (0 : ℝ)..1,
          (u : ℂ) ^ (b₁ - 1) * (v : ℂ) ^ (b₂ - 1) *
            (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1) *
            kampeDeFeriet [a] (pochhammerSplitParams (t₁ : ℂ) k₁)
              (pochhammerSplitParams (t₂ : ℂ) k₂) [] [] []
              ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) * x) ((-(k₂ : ℂ)) ^ k₂ * (v : ℂ) * y) := by
  rw [discreteAppellF2₁_eq_sum_div a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ hk₁ hk₂ x y]
  symm
  refine (beta_double_integral_sum_eq hb₁ hcb₁ hb₂ hcb₂ (t₁ / k₁) (t₂ / k₂)
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval a *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-(t₁ : ℂ))) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ)))) /
      ((m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun U V ↦ kampeDeFeriet [a] (pochhammerSplitParams (t₁ : ℂ) k₁)
      (pochhammerSplitParams (t₂ : ℂ) k₂) [] [] []
      ((-(k₁ : ℂ)) ^ k₁ * U * x) ((-(k₂ : ℂ)) ^ k₂ * V * y))
    (fun u v ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_range_of_mem_BC
      (neg_natCast_div_mem_pochhammerSplitParams hk₁)
      (neg_natCast_div_mem_pochhammerSplitParams hk₂)]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc ((-(k₁ : ℂ)) ^ k₁), mul_assoc ((-(k₂ : ℂ)) ^ k₂)]
    exact (kampeDeFerietTerm_split_BC [a] [] [] [] [] (t₁ : ℂ) (t₂ : ℂ) k₁ k₂
      ((u : ℂ) * x) ((v : ℂ) * y) m n).trans (by simp [mul_pow]; ring)
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₁Term_def]; ring

/-- First Laplace-Gamma integral representation for `ℱ₂⁽¹⁾` in parameter `a`
(`main.tex` eq. `\label{3.9}`, lines 259–263). -/
theorem discreteAppellF2₁_gamma_integral_a (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (ha : 0 < a.re) (x y : ℂ) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y =
      (1 / Complex.Gamma a) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (a - 1) *
            kampeDeFeriet [] (b₁ :: pochhammerSplitParams (t₁ : ℂ) k₁)
              (b₂ :: pochhammerSplitParams (t₂ : ℂ) k₂) [] [c₁] [c₂]
              ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) * x) ((-(k₂ : ℂ)) ^ k₂ * (u : ℂ) * y) := by
  rw [discreteAppellF2₁_eq_sum_div a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ hk₁ hk₂ x y]
  symm
  refine (gamma_integral_sum_eq ha (t₁ / k₁) (t₂ / k₂) (fun m n ↦ m + n)
    (fun m n ↦ ((ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-(t₁ : ℂ))) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ)))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun U ↦ kampeDeFeriet [] (b₁ :: pochhammerSplitParams (t₁ : ℂ) k₁)
      (b₂ :: pochhammerSplitParams (t₂ : ℂ) k₂) [] [c₁] [c₂]
      ((-(k₁ : ℂ)) ^ k₁ * U * x) ((-(k₂ : ℂ)) ^ k₂ * U * y))
    (fun u ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_range_of_mem_BC
      (List.mem_cons_of_mem b₁ (neg_natCast_div_mem_pochhammerSplitParams hk₁))
      (List.mem_cons_of_mem b₂ (neg_natCast_div_mem_pochhammerSplitParams hk₂))]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc ((-(k₁ : ℂ)) ^ k₁), mul_assoc ((-(k₂ : ℂ)) ^ k₂)]
    exact (kampeDeFerietTerm_split_BC [] [b₁] [b₂] [c₁] [c₂] (t₁ : ℂ) (t₂ : ℂ) k₁ k₂
      ((u : ℂ) * x) ((u : ℂ) * y) m n).trans (by simp [mul_pow, pow_add]; ring)
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₁Term_def]; ring

/-- Second Laplace-Gamma integral representation for `ℱ₂⁽¹⁾` in parameter `b₁`
(`main.tex` lines 264–268). -/
theorem discreteAppellF2₁_gamma_integral_b₁ (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hb₁ : 0 < b₁.re) (x y : ℂ) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y =
      (1 / Complex.Gamma b₁) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (b₁ - 1) *
            kampeDeFeriet [a] (pochhammerSplitParams (t₁ : ℂ) k₁)
              (b₂ :: pochhammerSplitParams (t₂ : ℂ) k₂) [] [c₁] [c₂]
              ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) * x) ((-(k₂ : ℂ)) ^ k₂ * y) := by
  rw [discreteAppellF2₁_eq_sum_div a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ hk₁ hk₂ x y]
  symm
  refine (gamma_integral_sum_eq hb₁ (t₁ / k₁) (t₂ / k₂) (fun m _ ↦ m)
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-(t₁ : ℂ))) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ)))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun U ↦ kampeDeFeriet [a] (pochhammerSplitParams (t₁ : ℂ) k₁)
      (b₂ :: pochhammerSplitParams (t₂ : ℂ) k₂) [] [c₁] [c₂]
      ((-(k₁ : ℂ)) ^ k₁ * U * x) ((-(k₂ : ℂ)) ^ k₂ * y))
    (fun u ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_range_of_mem_BC
      (neg_natCast_div_mem_pochhammerSplitParams hk₁)
      (List.mem_cons_of_mem b₂ (neg_natCast_div_mem_pochhammerSplitParams hk₂))]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc ((-(k₁ : ℂ)) ^ k₁)]
    exact (kampeDeFerietTerm_split_BC [a] [] [b₂] [c₁] [c₂] (t₁ : ℂ) (t₂ : ℂ) k₁ k₂
      ((u : ℂ) * x) y m n).trans (by simp [mul_pow]; ring)
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₁Term_def]; ring

/-- Third Laplace-Gamma integral representation for `ℱ₂⁽¹⁾` in parameter `b₂`
(`main.tex` lines 269–273). -/
theorem discreteAppellF2₁_gamma_integral_b₂ (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hb₂ : 0 < b₂.re) (x y : ℂ) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y =
      (1 / Complex.Gamma b₂) *
        ∫ v in Set.Ioi (0 : ℝ),
          Complex.exp (-(v : ℂ)) * (v : ℂ) ^ (b₂ - 1) *
            kampeDeFeriet [a] (b₁ :: pochhammerSplitParams (t₁ : ℂ) k₁)
              (pochhammerSplitParams (t₂ : ℂ) k₂) [] [c₁] [c₂]
              ((-(k₁ : ℂ)) ^ k₁ * x) ((-(k₂ : ℂ)) ^ k₂ * (v : ℂ) * y) := by
  rw [discreteAppellF2₁_eq_sum_div a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ hk₁ hk₂ x y]
  symm
  refine (gamma_integral_sum_eq hb₂ (t₁ / k₁) (t₂ / k₂) (fun _ n ↦ n)
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-(t₁ : ℂ))) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ)))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun V ↦ kampeDeFeriet [a] (b₁ :: pochhammerSplitParams (t₁ : ℂ) k₁)
      (pochhammerSplitParams (t₂ : ℂ) k₂) [] [c₁] [c₂]
      ((-(k₁ : ℂ)) ^ k₁ * x) ((-(k₂ : ℂ)) ^ k₂ * V * y))
    (fun v ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_range_of_mem_BC
      (List.mem_cons_of_mem b₁ (neg_natCast_div_mem_pochhammerSplitParams hk₁))
      (neg_natCast_div_mem_pochhammerSplitParams hk₂)]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc ((-(k₂ : ℂ)) ^ k₂)]
    exact (kampeDeFerietTerm_split_BC [a] [b₁] [] [c₁] [c₂] (t₁ : ℂ) (t₂ : ℂ) k₁ k₂
      x ((v : ℂ) * y) m n).trans (by simp [mul_pow]; ring)
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₁Term_def]; ring

/-- Fourth Laplace-Gamma integral representation for `ℱ₂⁽¹⁾` in `-t₁` on the terminating
hypergeometric domain `a = -N` (`main.tex` lines 274–278). -/
theorem discreteAppellF2₁_gamma_integral_t₁ (N : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : 0 < (-t₁).re) (x y : ℂ) :
    discreteAppellF2₁ (-(N : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      (1 / Complex.Gamma (-t₁)) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (-t₁ - 1) *
            kampeDeFeriet [-(N : ℂ)] [b₁] (b₂ :: pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
              ((-(u : ℂ)) ^ k₁ * x) ((-(k₂ : ℂ)) ^ k₂ * y) := by
  rw [discreteAppellF2₁_eq_sum_of_neg_nat_a N b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y]
  symm
  refine (gamma_integral_sum_eq ht₁ N N (fun m _ ↦ m * k₁)
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval (-(N : ℂ)) * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ * (-1 : ℂ) ^ (m * k₁) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun U ↦ kampeDeFeriet [-(N : ℂ)] [b₁] (b₂ :: pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
      ((-U) ^ k₁ * x) ((-(k₂ : ℂ)) ^ k₂ * y))
    (fun u ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_range_of_mem_A (List.mem_singleton.mpr rfl)]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    have hpow : ((-(u : ℂ)) ^ k₁ * x) ^ m = (-1 : ℂ) ^ (m * k₁) * (u : ℂ) ^ (m * k₁) * x ^ m := by
      rw [mul_pow, ← pow_mul, mul_comm k₁ m, show -(u : ℂ) = (-1 : ℂ) * (u : ℂ) by ring, mul_pow]
    rw [kampeDeFerietTerm_def, hpow,
      neg_one_pow_mul_ascPochhammer_eq_pochhammerSplitParams t₂ n k₂]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul]
    ring
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₁Term_def]; ring

/-- Fifth Laplace-Gamma integral representation for `ℱ₂⁽¹⁾` in `-t₂` on the terminating
hypergeometric domain `a = -N` (`main.tex` lines 279–283). -/
theorem discreteAppellF2₁_gamma_integral_t₂ (N : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₂ : 0 < (-t₂).re) (x y : ℂ) :
    discreteAppellF2₁ (-(N : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      (1 / Complex.Gamma (-t₂)) *
        ∫ v in Set.Ioi (0 : ℝ),
          Complex.exp (-(v : ℂ)) * (v : ℂ) ^ (-t₂ - 1) *
            kampeDeFeriet [-(N : ℂ)] (b₁ :: pochhammerSplitParams t₁ k₁) [b₂] [] [c₁] [c₂]
              ((-(k₁ : ℂ)) ^ k₁ * x) ((-(v : ℂ)) ^ k₂ * y) := by
  rw [discreteAppellF2₁_eq_sum_of_neg_nat_a N b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y]
  symm
  refine (gamma_integral_sum_eq ht₂ N N (fun _ n ↦ n * k₂)
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval (-(N : ℂ)) * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      (-1 : ℂ) ^ (n * k₂)) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun V ↦ kampeDeFeriet [-(N : ℂ)] (b₁ :: pochhammerSplitParams t₁ k₁) [b₂] [] [c₁] [c₂]
      ((-(k₁ : ℂ)) ^ k₁ * x) ((-V) ^ k₂ * y))
    (fun v ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_range_of_mem_A (List.mem_singleton.mpr rfl)]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    have hpow : ((-(v : ℂ)) ^ k₂ * y) ^ n = (-1 : ℂ) ^ (n * k₂) * (v : ℂ) ^ (n * k₂) * y ^ n := by
      rw [mul_pow, ← pow_mul, mul_comm k₂ n, show -(v : ℂ) = (-1 : ℂ) * (v : ℂ) by ring, mul_pow]
    rw [kampeDeFerietTerm_def, hpow,
      neg_one_pow_mul_ascPochhammer_eq_pochhammerSplitParams t₁ m k₁]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul]
    ring
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₁Term_def]; ring

/-! ### Section 4: Integral Representations for `discreteAppellF2₂` (`main.tex` Section 6.1) -/

/-- Euler Beta double-integral representation for `ℱ₂⁽²⁾` in terms of a Kampé de Fériet
hypergeometric function. -/
theorem discreteAppellF2₂_beta_integral (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hb₁ : 0 < b₁.re) (hcb₁ : b₁.re < c₁.re) (hb₂ : 0 < b₂.re) (hcb₂ : b₂.re < c₂.re)
    (x y : ℂ) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y =
      (Complex.Gamma c₁ * Complex.Gamma c₂ /
          (Complex.Gamma b₁ * Complex.Gamma b₂ *
            Complex.Gamma (c₁ - b₁) * Complex.Gamma (c₂ - b₂))) *
        ∫ v : ℝ in (0 : ℝ)..1, ∫ u : ℝ in (0 : ℝ)..1,
          (u : ℂ) ^ (b₁ - 1) * (v : ℂ) ^ (b₂ - 1) *
            (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1) *
            kampeDeFeriet (a :: pochhammerSplitParams (t : ℂ) k) [] [] [] [] []
              ((-(k : ℂ)) ^ k * (u : ℂ) * x) ((-(k : ℂ)) ^ k * (v : ℂ) * y) := by
  rw [discreteAppellF2₂_eq_sum_div a b₁ b₂ c₁ c₂ t k hk x y]
  symm
  refine (beta_double_integral_sum_eq hb₁ hcb₁ hb₂ hcb₂ (t / k) (t / k)
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval a *
      ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-(t : ℂ)))) /
      ((m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun U V ↦ kampeDeFeriet (a :: pochhammerSplitParams (t : ℂ) k) [] [] [] [] []
      ((-(k : ℂ)) ^ k * U * x) ((-(k : ℂ)) ^ k * V * y))
    (fun u v ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_range_of_mem_A
      (List.mem_cons_of_mem a (neg_natCast_div_mem_pochhammerSplitParams hk))]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc ((-(k : ℂ)) ^ k), mul_assoc ((-(k : ℂ)) ^ k)]
    exact (kampeDeFerietTerm_split_A [a] [] [] [] [] (t : ℂ) k
      ((u : ℂ) * x) ((v : ℂ) * y) m n).trans (by simp [mul_pow]; ring)
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₂Term_def]; ring

/-- First Laplace-Gamma integral representation for `ℱ₂⁽²⁾` in parameter `a`. -/
theorem discreteAppellF2₂_gamma_integral_a (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (ha : 0 < a.re) (x y : ℂ) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y =
      (1 / Complex.Gamma a) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (a - 1) *
            kampeDeFeriet (pochhammerSplitParams (t : ℂ) k) [b₁] [b₂] [] [c₁] [c₂]
              ((-(k : ℂ)) ^ k * (u : ℂ) * x) ((-(k : ℂ)) ^ k * (u : ℂ) * y) := by
  rw [discreteAppellF2₂_eq_sum_div a b₁ b₂ c₁ c₂ t k hk x y]
  symm
  refine (gamma_integral_sum_eq ha (t / k) (t / k) (fun m n ↦ m + n)
    (fun m n ↦ ((ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-(t : ℂ)))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun U ↦ kampeDeFeriet (pochhammerSplitParams (t : ℂ) k) [b₁] [b₂] [] [c₁] [c₂]
      ((-(k : ℂ)) ^ k * U * x) ((-(k : ℂ)) ^ k * U * y))
    (fun u ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_range_of_mem_A (neg_natCast_div_mem_pochhammerSplitParams hk)]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc ((-(k : ℂ)) ^ k), mul_assoc ((-(k : ℂ)) ^ k)]
    exact (kampeDeFerietTerm_split_A [] [b₁] [b₂] [c₁] [c₂] (t : ℂ) k
      ((u : ℂ) * x) ((u : ℂ) * y) m n).trans (by simp [mul_pow, pow_add]; ring)
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₂Term_def]; ring

/-- Second Laplace-Gamma integral representation for `ℱ₂⁽²⁾` in parameter `b₁`. -/
theorem discreteAppellF2₂_gamma_integral_b₁ (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hb₁ : 0 < b₁.re) (x y : ℂ) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y =
      (1 / Complex.Gamma b₁) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (b₁ - 1) *
            kampeDeFeriet (a :: pochhammerSplitParams (t : ℂ) k) [] [b₂] [] [c₁] [c₂]
              ((-(k : ℂ)) ^ k * (u : ℂ) * x) ((-(k : ℂ)) ^ k * y) := by
  rw [discreteAppellF2₂_eq_sum_div a b₁ b₂ c₁ c₂ t k hk x y]
  symm
  refine (gamma_integral_sum_eq hb₁ (t / k) (t / k) (fun m _ ↦ m)
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-(t : ℂ)))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun U ↦ kampeDeFeriet (a :: pochhammerSplitParams (t : ℂ) k) [] [b₂] [] [c₁] [c₂]
      ((-(k : ℂ)) ^ k * U * x) ((-(k : ℂ)) ^ k * y))
    (fun u ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_range_of_mem_A
      (List.mem_cons_of_mem a (neg_natCast_div_mem_pochhammerSplitParams hk))]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc ((-(k : ℂ)) ^ k)]
    exact (kampeDeFerietTerm_split_A [a] [] [b₂] [c₁] [c₂] (t : ℂ) k
      ((u : ℂ) * x) y m n).trans (by simp [mul_pow]; ring)
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₂Term_def]; ring

/-- Third Laplace-Gamma integral representation for `ℱ₂⁽²⁾` in parameter `b₂`. -/
theorem discreteAppellF2₂_gamma_integral_b₂ (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hb₂ : 0 < b₂.re) (x y : ℂ) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y =
      (1 / Complex.Gamma b₂) *
        ∫ v in Set.Ioi (0 : ℝ),
          Complex.exp (-(v : ℂ)) * (v : ℂ) ^ (b₂ - 1) *
            kampeDeFeriet (a :: pochhammerSplitParams (t : ℂ) k) [b₁] [] [] [c₁] [c₂]
              ((-(k : ℂ)) ^ k * x) ((-(k : ℂ)) ^ k * (v : ℂ) * y) := by
  rw [discreteAppellF2₂_eq_sum_div a b₁ b₂ c₁ c₂ t k hk x y]
  symm
  refine (gamma_integral_sum_eq hb₂ (t / k) (t / k) (fun _ n ↦ n)
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-(t : ℂ)))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun V ↦ kampeDeFeriet (a :: pochhammerSplitParams (t : ℂ) k) [b₁] [] [] [c₁] [c₂]
      ((-(k : ℂ)) ^ k * x) ((-(k : ℂ)) ^ k * V * y))
    (fun v ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_range_of_mem_A
      (List.mem_cons_of_mem a (neg_natCast_div_mem_pochhammerSplitParams hk))]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc ((-(k : ℂ)) ^ k)]
    exact (kampeDeFerietTerm_split_A [a] [b₁] [] [c₁] [c₂] (t : ℂ) k
      x ((v : ℂ) * y) m n).trans (by simp [mul_pow]; ring)
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₂Term_def]; ring

/-- Fourth Laplace-Gamma integral representation for `ℱ₂⁽²⁾` in `-t` on the terminating
hypergeometric domain `a = -N`. -/
theorem discreteAppellF2₂_gamma_integral_t (N : ℕ) (b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (ht : 0 < (-t).re) (x y : ℂ) :
    discreteAppellF2₂ (-(N : ℂ)) b₁ b₂ c₁ c₂ t k x y =
      (1 / Complex.Gamma (-t)) *
        ∫ v in Set.Ioi (0 : ℝ),
          Complex.exp (-(v : ℂ)) * (v : ℂ) ^ (-t - 1) *
            kampeDeFeriet [-(N : ℂ)] [b₁] [b₂] [] [c₁] [c₂]
              ((-(v : ℂ)) ^ k * x) ((-(v : ℂ)) ^ k * y) := by
  rw [discreteAppellF2₂_eq_sum_of_neg_nat_a N b₁ b₂ c₁ c₂ t k x y]
  symm
  refine (gamma_integral_sum_eq ht N N (fun m n ↦ (m + n) * k)
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval (-(N : ℂ)) * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ * (-1 : ℂ) ^ ((m + n) * k)) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun V ↦ kampeDeFeriet [-(N : ℂ)] [b₁] [b₂] [] [c₁] [c₂]
      ((-V) ^ k * x) ((-V) ^ k * y))
    (fun v ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_range_of_mem_A (List.mem_singleton.mpr rfl)]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    have hpow : ((-(v : ℂ)) ^ k * x) ^ m * ((-(v : ℂ)) ^ k * y) ^ n =
        (-1 : ℂ) ^ ((m + n) * k) * (v : ℂ) ^ ((m + n) * k) * x ^ m * y ^ n := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        show -(v : ℂ) = (-1 : ℂ) * (v : ℂ) by ring, mul_pow, mul_pow]
      have h1 : (-1 : ℂ) ^ (k * m) * (-1 : ℂ) ^ (k * n) = (-1 : ℂ) ^ ((m + n) * k) := by
        rw [← pow_add, show k * m + k * n = (m + n) * k by ring]
      have h2 : (v : ℂ) ^ (k * m) * (v : ℂ) ^ (k * n) = (v : ℂ) ^ ((m + n) * k) := by
        rw [← pow_add, show k * m + k * n = (m + n) * k by ring]
      calc
        ((-1 : ℂ) ^ (k * m) * (v : ℂ) ^ (k * m) * x ^ m) *
            ((-1 : ℂ) ^ (k * n) * (v : ℂ) ^ (k * n) * y ^ n)
          = ((-1 : ℂ) ^ (k * m) * (-1 : ℂ) ^ (k * n)) *
              ((v : ℂ) ^ (k * m) * (v : ℂ) ^ (k * n)) * x ^ m * y ^ n := by ring
        _ = (-1 : ℂ) ^ ((m + n) * k) * (v : ℂ) ^ ((m + n) * k) * x ^ m * y ^ n := by rw [h1, h2]
    rw [kampeDeFerietTerm_def]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul]
    calc
      (ascPochhammer ℂ (m + n)).eval (-(N : ℂ)) * (ascPochhammer ℂ m).eval b₁ *
          (ascPochhammer ℂ n).eval b₂ /
          ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
            (m.factorial : ℂ) * (n.factorial : ℂ)) *
          ((-(v : ℂ)) ^ k * x) ^ m * ((-(v : ℂ)) ^ k * y) ^ n
        = (ascPochhammer ℂ (m + n)).eval (-(N : ℂ)) * (ascPochhammer ℂ m).eval b₁ *
            (ascPochhammer ℂ n).eval b₂ /
            ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
              (m.factorial : ℂ) * (n.factorial : ℂ)) *
            (((-(v : ℂ)) ^ k * x) ^ m * ((-(v : ℂ)) ^ k * y) ^ n) := by ring
      _ = _ := by rw [hpow]; ring
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₂Term_def]; ring

/-! ### Section 5: Counterexamples for Omitted Convergence Hypotheses -/

/-- At `b₁ = -1/2` and `c₁ = 1`, the Euler Beta kernel `u^{b₁ - 1} (1 - u)^{c₁ - b₁ - 1}` is not
interval-integrable on `0..1`, witnessing that `0 < b₁.re < c₁.re` cannot be omitted in the
Euler Beta double-integral representations. -/
theorem not_intervalIntegrable_beta_kernel_neg_half :
    ¬ IntervalIntegrable
      (fun u : ℝ ↦
        (u : ℂ) ^ ((-1 / 2 : ℂ) - 1) * (1 - (u : ℂ)) ^ ((1 : ℂ) - (-1 / 2 : ℂ) - 1))
      volume 0 1 := by
  intro h
  have hIoo : IntegrableOn
      (fun u : ℝ ↦
        (u : ℂ) ^ ((-1 / 2 : ℂ) - 1) * (1 - (u : ℂ)) ^ ((1 : ℂ) - (-1 / 2 : ℂ) - 1))
      (Set.Ioo (0 : ℝ) (1 / 2)) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h).mono_set
      (Set.Ioo_subset_Ioo_right (by norm_num))
  have hdom : Integrable
      (fun u : ℝ ↦
        ((1 / 2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ *
          ‖(u : ℂ) ^ ((-1 / 2 : ℂ) - 1) * (1 - (u : ℂ)) ^ ((1 : ℂ) - (-1 / 2 : ℂ) - 1)‖)
      (volume.restrict (Set.Ioo (0 : ℝ) (1 / 2))) :=
    hIoo.norm.const_mul _
  have hrpow : IntegrableOn (fun u : ℝ ↦ u ^ (-3 / 2 : ℝ)) (Set.Ioo (0 : ℝ) (1 / 2)) volume := by
    have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (-3 / 2 : ℝ)) (Set.Ioo (0 : ℝ) (1 / 2)) :=
      continuousOn_id.rpow_const fun x hx ↦ Or.inl hx.1.ne'
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu_pos : 0 < u := hu.1
    have h1u_pos : 0 < 1 - u := by linarith [hu.2]
    have h1u_ge : (1 / 2 : ℝ) ≤ 1 - u := by linarith [hu.2]
    have h1 : (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, h1, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos h1u_pos]
    have hre₁ : ((-1 / 2 : ℂ) - 1).re = -3 / 2 := by norm_num
    have hre₂ : ((1 : ℂ) - (-1 / 2 : ℂ) - 1).re = 1 / 2 := by norm_num
    rw [hre₁, hre₂, Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
    have hc_pos : 0 < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hcmp : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ (1 - u) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) h1u_ge (by norm_num)
    have hmul : u ^ (-3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤
        u ^ (-3 / 2 : ℝ) * (1 - u) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hcmp (Real.rpow_nonneg hu_pos.le _)
    calc
      u ^ (-3 / 2 : ℝ)
        = ((1 / 2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (u ^ (-3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) := by
            field_simp [hc_pos.ne']
      _ ≤ ((1 / 2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (u ^ (-3 / 2 : ℝ) * (1 - u) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc_pos.le)
  have hlt : (-1 : ℝ) < -3 / 2 :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp hrpow
  norm_num at hlt

private lemma ascPochhammer_eval_one_eq_factorial (m : ℕ) :
    (ascPochhammer ℂ m).eval (1 : ℂ) = (m.factorial : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

/-- For `u > 4`, the Kampé de Fériet series appearing in the fourth Laplace-Gamma integral of
`main.tex` line 274–278 fails to be summable at non-terminating parameters
`a = b₁ = b₂ = c₁ = c₂ = 1`, `t₁ = -1` (`0 < (-t₁).re`), `t₂ = 0`, `k₁ = k₂ = 1`, `x = 1/4`,
`y = 0` (despite `‖x‖ + ‖y‖ = 1/4 < 1`). -/
theorem not_summable_kampeDeFeriet_gamma_t₁_integrand {u : ℝ} (hu : 4 < u) :
    ¬ Summable (kampeDeFerietTerm [1] [1] [1, 0] [] [1] [1]
      ((-(u : ℂ)) ^ 1 * (1 / 4 : ℂ)) ((-(1 : ℂ)) ^ 1 * 0)) := by
  intro hs
  have hslice : Summable (fun m : ℕ ↦
      kampeDeFerietTerm [1] [1] [1, 0] [] [1] [1]
        ((-(u : ℂ)) ^ 1 * (1 / 4 : ℂ)) ((-(1 : ℂ)) ^ 1 * 0) (m, 0)) :=
    hs.comp_injective fun m₁ m₂ h ↦ (Prod.mk.inj h).1
  have hterm : (fun m : ℕ ↦
      kampeDeFerietTerm [1] [1] [1, 0] [] [1] [1]
        ((-(u : ℂ)) ^ 1 * (1 / 4 : ℂ)) ((-(1 : ℂ)) ^ 1 * 0) (m, 0)) =
      fun m : ℕ ↦ (-(u : ℂ) / 4) ^ m := by
    ext m
    rw [kampeDeFerietTerm_def]
    simp only [Nat.add_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, pow_zero,
      pow_one, mul_one, one_mul]
    rw [ascPochhammer_eval_one_eq_factorial m]
    have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hfac]
  rw [hterm, summable_geometric_iff_norm_lt_one] at hslice
  have hnorm : ‖-(u : ℂ) / 4‖ = u / 4 := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ u)]
    norm_num
  rw [hnorm] at hslice
  linarith

end Papers.arxiv_2401_06501
