module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravi Dwivedi, Vivek Sahai, "On the discrete analogues of Appell function $F_2$",
arXiv:2401.06501 (arXiv:2401.06501v1), https://arxiv.org/abs/2401.06501.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_06501.IntegralRepresentations

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Shared Integral-Series Interchange and Splitting Helpers

Private-workspace helper lemmas shared by the terminating and analytic integral-representation
branch theorems in `IntegralRepresentationsBranches.lean` (`arXiv:2401.06501v1`), proved under
standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators
open MeasureTheory Polynomial

private lemma intervalIntegrable_beta_mul_pow {b c : ℂ} (hb : 0 < b.re) (hbc : b.re < c.re)
    (m : ℕ) :
    IntervalIntegrable
      (fun u : ℝ ↦ (u : ℂ) ^ (b - 1) * (1 - (u : ℂ)) ^ (c - b - 1) * (u : ℂ) ^ m)
      volume 0 1 := by
  have hbm : 0 < (b + (m : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hcb : 0 < (c - b).re := by simp only [Complex.sub_re]; linarith
  rw [intervalIntegrable_iff]
  have hbase := (intervalIntegrable_iff.mp (Complex.betaIntegral_convergent hbm hcb))
  refine hbase.congr_fun (fun u hu ↦ ?_) measurableSet_uIoc
  rw [Set.uIoc_of_le zero_le_one] at hu
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
  dsimp only
  rw [mul_right_comm, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hu0]
  congr 2
  ring

private lemma beta_integral_mul_pow_eq {b c : ℂ} (hb : 0 < b.re) (hbc : b.re < c.re) (m : ℕ) :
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

/-- Finite double Beta-integral interchange over a polynomial box
`range (M + 1) × range (N + 1)`. -/
theorem beta_double_integral_sum_eq {b₁ b₂ c₁ c₂ : ℂ} (hb₁ : 0 < b₁.re)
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

/-- Finite Laplace-Gamma integral interchange over a polynomial box. -/
theorem gamma_integral_sum_eq {w : ℂ} (hw : 0 < w.re) (M N : ℕ)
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

/-- Infinite double Beta-integral interchange for a bivariate power series with summable norm
coefficients. -/
theorem beta_double_integral_tsum_eq {b₁ b₂ c₁ c₂ : ℂ} (hb₁ : 0 < b₁.re)
    (hcb₁ : b₁.re < c₁.re) (hb₂ : 0 < b₂.re) (hcb₂ : b₂.re < c₂.re)
    (coeff : ℕ → ℕ → ℂ) (hcoeff : Summable (fun p : ℕ × ℕ ↦ ‖coeff p.1 p.2‖))
    (Phi : ℂ → ℂ → ℂ)
    (hPhi : ∀ u v : ℝ, u ∈ Set.Ioc 0 1 → v ∈ Set.Ioc 0 1 →
      Phi (u : ℂ) (v : ℂ) = ∑' p : ℕ × ℕ, coeff p.1 p.2 * (u : ℂ) ^ p.1 * (v : ℂ) ^ p.2) :
    (Complex.Gamma c₁ * Complex.Gamma c₂ /
        (Complex.Gamma b₁ * Complex.Gamma b₂ *
          Complex.Gamma (c₁ - b₁) * Complex.Gamma (c₂ - b₂))) *
      (∫ v : ℝ in (0 : ℝ)..1, ∫ u : ℝ in (0 : ℝ)..1,
        (u : ℂ) ^ (b₁ - 1) * (v : ℂ) ^ (b₂ - 1) *
          (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1) *
          Phi (u : ℂ) (v : ℂ)) =
      ∑' p : ℕ × ℕ,
        coeff p.1 p.2 * ((ascPochhammer ℂ p.1).eval b₁ / (ascPochhammer ℂ p.1).eval c₁) *
          ((ascPochhammer ℂ p.2).eval b₂ / (ascPochhammer ℂ p.2).eval c₂) := by
  let K₁ : ℝ → ℝ := fun u ↦ ‖(u : ℂ) ^ (b₁ - 1) * (1 - (u : ℂ)) ^ (c₁ - b₁ - 1)‖
  let K₂ : ℝ → ℝ := fun v ↦ ‖(v : ℂ) ^ (b₂ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1)‖
  have hK₁_int : Integrable K₁ (volume.restrict (Set.Ioc 0 1)) := by
    change Integrable (fun u : ℝ ↦ ‖(u : ℂ) ^ (b₁ - 1) * (1 - (u : ℂ)) ^ (c₁ - b₁ - 1)‖)
      (volume.restrict (Set.Ioc 0 1))
    simpa only [pow_zero, mul_one, IntegrableOn] using
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegrable_beta_mul_pow hb₁ hcb₁ 0).norm
  have hK₂_int : Integrable K₂ (volume.restrict (Set.Ioc 0 1)) := by
    change Integrable (fun v : ℝ ↦ ‖(v : ℂ) ^ (b₂ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1)‖)
      (volume.restrict (Set.Ioc 0 1))
    simpa only [pow_zero, mul_one, IntegrableOn] using
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegrable_beta_mul_pow hb₂ hcb₂ 0).norm
  let C₁ : ℝ := ∫ u in Set.Ioc (0 : ℝ) 1, K₁ u
  let C₂ : ℝ := ∫ v in Set.Ioc (0 : ℝ) 1, K₂ v
  have h_inner_term_int : ∀ (v : ℝ) (p : ℕ × ℕ),
      Integrable (fun u : ℝ ↦
        (coeff p.1 p.2 * (v : ℂ) ^ p.2 *
          ((v : ℂ) ^ (b₂ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1))) *
          ((u : ℂ) ^ (b₁ - 1) * (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (u : ℂ) ^ p.1))
        (volume.restrict (Set.Ioc 0 1)) := fun v p ↦
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_beta_mul_pow hb₁ hcb₁ p.1)).const_mul _
  have hI₁_le : ∀ m : ℕ,
      ‖∫ u : ℝ in (0 : ℝ)..1,
        (u : ℂ) ^ (b₁ - 1) * (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (u : ℂ) ^ m‖ ≤ C₁ := by
    intro m
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegrable_beta_mul_pow hb₁ hcb₁ m)).norm hK₁_int ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
    dsimp only
    have hu_le : ‖(u : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hu.1.le]; exact hu.2
    rw [norm_mul ((u : ℂ) ^ (b₁ - 1) * _), norm_pow]
    calc
      K₁ u * ‖(u : ℂ)‖ ^ m ≤ K₁ u * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hu_le) (norm_nonneg _)
      _ = K₁ u := mul_one _
  have hinner : ∀ v ∈ Set.Ioc (0 : ℝ) 1,
      (∫ u : ℝ in (0 : ℝ)..1,
        (u : ℂ) ^ (b₁ - 1) * (v : ℂ) ^ (b₂ - 1) *
          (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1) *
          Phi (u : ℂ) (v : ℂ)) =
      ∑' p : ℕ × ℕ,
        coeff p.1 p.2 *
          (∫ u : ℝ in (0 : ℝ)..1,
            (u : ℂ) ^ (b₁ - 1) * (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (u : ℂ) ^ p.1) *
          ((v : ℂ) ^ (b₂ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1) * (v : ℂ) ^ p.2) := by
    intro v hv
    have hv_le : ‖(v : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hv.1.le]; exact hv.2
    have hnorm_sum : Summable (fun p : ℕ × ℕ ↦
        ∫ u in Set.Ioc (0 : ℝ) 1,
          ‖(coeff p.1 p.2 * (v : ℂ) ^ p.2 *
            ((v : ℂ) ^ (b₂ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1))) *
            ((u : ℂ) ^ (b₁ - 1) * (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (u : ℂ) ^ p.1)‖) := by
      have hbd : Summable (fun p : ℕ × ℕ ↦ ‖coeff p.1 p.2‖ * K₂ v * C₁) :=
        (hcoeff.mul_right (K₂ v)).mul_right C₁
      refine hbd.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      have hmono : (∫ u in Set.Ioc (0 : ℝ) 1,
          ‖(coeff p.1 p.2 * (v : ℂ) ^ p.2 *
            ((v : ℂ) ^ (b₂ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1))) *
            ((u : ℂ) ^ (b₁ - 1) * (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (u : ℂ) ^ p.1)‖) ≤
          ∫ u in Set.Ioc (0 : ℝ) 1, (‖coeff p.1 p.2‖ * K₂ v) * K₁ u := by
        refine integral_mono_ae ((h_inner_term_int v p).norm) (hK₁_int.const_mul _) ?_
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
        dsimp only
        have hu_le : ‖(u : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg hu.1.le]; exact hu.2
        rw [norm_mul, norm_mul (coeff p.1 p.2 * _), norm_mul, norm_pow,
          norm_mul ((u : ℂ) ^ (b₁ - 1) * _), norm_pow]
        have h1 : ‖(v : ℂ)‖ ^ p.2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hv_le
        have h2 : ‖(u : ℂ)‖ ^ p.1 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu_le
        calc
          ‖coeff p.1 p.2‖ * ‖(v : ℂ)‖ ^ p.2 * K₂ v * (K₁ u * ‖(u : ℂ)‖ ^ p.1) ≤
              ‖coeff p.1 p.2‖ * 1 * K₂ v * (K₁ u * 1) := by gcongr
          _ = ‖coeff p.1 p.2‖ * K₂ v * K₁ u := by ring
      refine hmono.trans_eq ?_
      rw [integral_const_mul]
    have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm
      (h_inner_term_int v) hnorm_sum
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hcongr : ∫ u in Set.Ioc (0 : ℝ) 1,
        (u : ℂ) ^ (b₁ - 1) * (v : ℂ) ^ (b₂ - 1) *
          (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1) * Phi (u : ℂ) (v : ℂ) =
      ∫ u in Set.Ioc (0 : ℝ) 1, ∑' p : ℕ × ℕ,
        (coeff p.1 p.2 * (v : ℂ) ^ p.2 *
          ((v : ℂ) ^ (b₂ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1))) *
          ((u : ℂ) ^ (b₁ - 1) * (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (u : ℂ) ^ p.1) := by
      refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun u hu ↦ ?_))
      dsimp only
      rw [hPhi u v hu hv]
      have hu_le : ‖(u : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hu.1.le]; exact hu.2
      have hsum_u : Summable (fun p : ℕ × ℕ ↦ coeff p.1 p.2 * (u : ℂ) ^ p.1 * (v : ℂ) ^ p.2) := by
        refine (hcoeff.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_).of_norm
        simp only [norm_mul, norm_pow]
        calc
          ‖coeff p.1 p.2‖ * ‖(u : ℂ)‖ ^ p.1 * ‖(v : ℂ)‖ ^ p.2 ≤ ‖coeff p.1 p.2‖ * 1 * 1 := by
            gcongr
            · exact pow_le_one₀ (norm_nonneg _) hu_le
            · exact pow_le_one₀ (norm_nonneg _) hv_le
          _ = ‖coeff p.1 p.2‖ := by ring
      rw [← hsum_u.tsum_mul_left]
      exact tsum_congr fun p ↦ by ring
    rw [hcongr, ← hswap]
    refine tsum_congr fun p ↦ ?_
    rw [integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
    ring
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hcongr_out : ∫ v in Set.Ioc (0 : ℝ) 1, ∫ u in (0 : ℝ)..1,
      (u : ℂ) ^ (b₁ - 1) * (v : ℂ) ^ (b₂ - 1) *
        (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1) * Phi (u : ℂ) (v : ℂ) =
    ∫ v in Set.Ioc (0 : ℝ) 1, ∑' p : ℕ × ℕ,
      (coeff p.1 p.2 * (∫ u : ℝ in (0 : ℝ)..1,
          (u : ℂ) ^ (b₁ - 1) * (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (u : ℂ) ^ p.1)) *
        ((v : ℂ) ^ (b₂ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1) * (v : ℂ) ^ p.2) :=
    integral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall hinner))
  have h_out_term_int : ∀ p : ℕ × ℕ,
      Integrable (fun v : ℝ ↦
        (coeff p.1 p.2 * (∫ u : ℝ in (0 : ℝ)..1,
            (u : ℂ) ^ (b₁ - 1) * (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (u : ℂ) ^ p.1)) *
          ((v : ℂ) ^ (b₂ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1) * (v : ℂ) ^ p.2))
        (volume.restrict (Set.Ioc 0 1)) := fun p ↦
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_beta_mul_pow hb₂ hcb₂ p.2)).const_mul _
  have hnorm_out : Summable (fun p : ℕ × ℕ ↦
      ∫ v in Set.Ioc (0 : ℝ) 1,
        ‖(coeff p.1 p.2 * (∫ u : ℝ in (0 : ℝ)..1,
            (u : ℂ) ^ (b₁ - 1) * (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (u : ℂ) ^ p.1)) *
          ((v : ℂ) ^ (b₂ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1) * (v : ℂ) ^ p.2)‖) := by
    refine (hcoeff.mul_right (C₁ * C₂)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    have hmono : (∫ v in Set.Ioc (0 : ℝ) 1,
        ‖(coeff p.1 p.2 * (∫ u : ℝ in (0 : ℝ)..1,
            (u : ℂ) ^ (b₁ - 1) * (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (u : ℂ) ^ p.1)) *
          ((v : ℂ) ^ (b₂ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1) * (v : ℂ) ^ p.2)‖) ≤
        ∫ v in Set.Ioc (0 : ℝ) 1, (‖coeff p.1 p.2‖ * C₁) * K₂ v := by
      refine integral_mono_ae ((h_out_term_int p).norm) (hK₂_int.const_mul _) ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun v hv ↦ ?_)
      dsimp only
      have hv_le : ‖(v : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hv.1.le]; exact hv.2
      rw [norm_mul, norm_mul (coeff p.1 p.2), norm_mul ((v : ℂ) ^ (b₂ - 1) * _), norm_pow]
      have hI := hI₁_le p.1
      have hv1 : ‖(v : ℂ)‖ ^ p.2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hv_le
      calc
        ‖coeff p.1 p.2‖ * ‖∫ u in (0 : ℝ)..1, _‖ * (K₂ v * ‖(v : ℂ)‖ ^ p.2) ≤
            ‖coeff p.1 p.2‖ * C₁ * (K₂ v * 1) := by gcongr
        _ = ‖coeff p.1 p.2‖ * C₁ * K₂ v := by ring
    refine hmono.trans_eq ?_
    rw [integral_const_mul]
    dsimp [C₂]; ring
  have hswap_out := MeasureTheory.integral_tsum_of_summable_integral_norm h_out_term_int hnorm_out
  rw [hcongr_out, ← hswap_out]
  have hsum_out : Summable (fun p : ℕ × ℕ ↦
      ∫ v in Set.Ioc (0 : ℝ) 1,
        (coeff p.1 p.2 * (∫ u : ℝ in (0 : ℝ)..1,
            (u : ℂ) ^ (b₁ - 1) * (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (u : ℂ) ^ p.1)) *
          ((v : ℂ) ^ (b₂ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1) * (v : ℂ) ^ p.2)) :=
    Summable.of_norm_bounded hnorm_out fun p ↦ norm_integral_le_integral_norm _
  rw [← hsum_out.tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
    ← beta_integral_mul_pow_eq hb₁ hcb₁ p.1, ← beta_integral_mul_pow_eq hb₂ hcb₂ p.2]
  ring

private lemma pow_le_const_mul_ascPochhammer {r : ℝ} (hr : 0 < r) {u : ℝ} (hu : 0 ≤ u) :
    ∃ C > 0, ∀ d : ℕ, u ^ d ≤ C * (ascPochhammer ℝ d).eval r := by
  let K : ℕ := Nat.ceil u
  have hpos : ∀ d : ℕ, 0 < (ascPochhammer ℝ d).eval r := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih => rw [ascPochhammer_succ_eval]; positivity
  have hdec : ∀ j : ℕ, K ≤ j →
      u ^ (j + 1) / (ascPochhammer ℝ (j + 1)).eval r ≤ u ^ j / (ascPochhammer ℝ j).eval r := by
    intro j hj
    have hKj : u ≤ (j : ℝ) := le_trans (Nat.le_ceil u) (Nat.cast_le.mpr hj)
    have hrj : u < r + (j : ℝ) := by linarith
    have hrj_pos : 0 < r + (j : ℝ) := by linarith
    rw [ascPochhammer_succ_eval, pow_succ]
    calc
      u ^ j * u / ((ascPochhammer ℝ j).eval r * (r + (j : ℝ))) =
          (u ^ j / (ascPochhammer ℝ j).eval r) * (u / (r + (j : ℝ))) := by
        rw [div_mul_div_comm]
      _ ≤ (u ^ j / (ascPochhammer ℝ j).eval r) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hrj_pos).mpr hrj.le)
            (div_nonneg (pow_nonneg hu j) (hpos j).le)
      _ = u ^ j / (ascPochhammer ℝ j).eval r := mul_one _
  have htail : ∀ d : ℕ, K ≤ d →
      u ^ d / (ascPochhammer ℝ d).eval r ≤ u ^ K / (ascPochhammer ℝ K).eval r := by
    intro d hd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
    induction m with
    | zero => simp
    | succ m ih =>
      exact (hdec (K + m) (Nat.le_add_right K m)).trans (ih (Nat.le_add_right K m))
  let C : ℝ := 1 + ∑ j ∈ Finset.range (K + 1), u ^ j / (ascPochhammer ℝ j).eval r
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (K + 1), u ^ j / (ascPochhammer ℝ j).eval r :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (pow_nonneg hu j) (hpos j).le
  refine ⟨C, by dsimp [C]; linarith, fun d ↦ ?_⟩
  have hdiv : u ^ d / (ascPochhammer ℝ d).eval r ≤ C := by
    rcases le_total d K with hle | hge
    · have hmem : d ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
      have h1 : u ^ d / (ascPochhammer ℝ d).eval r ≤
          ∑ j ∈ Finset.range (K + 1), u ^ j / (ascPochhammer ℝ j).eval r :=
        Finset.single_le_sum (fun j _ ↦ div_nonneg (pow_nonneg hu j) (hpos j).le) hmem
      dsimp [C]; linarith
    · have h1 := htail d hge
      have hKmem : K ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_self K)
      have h2 : u ^ K / (ascPochhammer ℝ K).eval r ≤
          ∑ j ∈ Finset.range (K + 1), u ^ j / (ascPochhammer ℝ j).eval r :=
        Finset.single_le_sum (fun j _ ↦ div_nonneg (pow_nonneg hu j) (hpos j).le) hKmem
      dsimp [C]; linarith
  exact (div_le_iff₀ (hpos d)).mp hdiv

/-- Infinite Laplace-Gamma integral interchange for a bivariate power series satisfying the
Pochhammer growth bound `Summable (fun p ↦ ‖coeff p‖ * (w.re)_{deg p})`. -/
theorem gamma_integral_tsum_eq {w : ℂ} (hw : 0 < w.re)
    (deg : ℕ × ℕ → ℕ) (coeff : ℕ × ℕ → ℂ)
    (hcoeff : Summable (fun p : ℕ × ℕ ↦ ‖coeff p‖ * (ascPochhammer ℝ (deg p)).eval w.re))
    (Psi : ℂ → ℂ)
    (hPsi : ∀ u : ℝ, 0 < u → Psi (u : ℂ) = ∑' p : ℕ × ℕ, coeff p * (u : ℂ) ^ deg p) :
    (1 / Complex.Gamma w) *
        (∫ u in Set.Ioi (0 : ℝ), Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (w - 1) * Psi (u : ℂ)) =
      ∑' p : ℕ × ℕ, coeff p * (ascPochhammer ℂ (deg p)).eval w := by
  have h_term_int : ∀ p : ℕ × ℕ,
      Integrable (fun u : ℝ ↦
        coeff p * (((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (w - 1) * (u : ℂ) ^ deg p))
        (volume.restrict (Set.Ioi 0)) := fun p ↦
    (Complex.integrableOn_exp_neg_mul_cpow_mul_pow hw (deg p)).const_mul _
  have hw_re : 0 < ((w.re : ℂ)).re := by simpa using hw
  have hnorm_sum : Summable (fun p : ℕ × ℕ ↦
      ∫ u in Set.Ioi (0 : ℝ),
        ‖coeff p * (((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (w - 1) * (u : ℂ) ^ deg p)‖) := by
    have hre_eq : ∀ p : ℕ × ℕ,
        ∫ u in Set.Ioi (0 : ℝ),
          ‖coeff p * (((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (w - 1) * (u : ℂ) ^ deg p)‖ =
        ‖coeff p‖ * (Complex.Gamma (w.re : ℂ)).re * (ascPochhammer ℝ (deg p)).eval w.re := by
      intro p
      have hcon : ∫ u in Set.Ioi (0 : ℝ),
            ‖coeff p * (((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (w - 1) * (u : ℂ) ^ deg p)‖ =
          ‖coeff p‖ * (∫ u in Set.Ioi (0 : ℝ),
            ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ ((w.re : ℂ) - 1) * (u : ℂ) ^ deg p).re := by
        have h_ae :
            (fun u : ℝ ↦
              ‖coeff p * (((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (w - 1) * (u : ℂ) ^ deg p)‖) =ᵐ[
                volume.restrict (Set.Ioi 0)]
              fun u : ℝ ↦ ‖coeff p‖ *
                (((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ ((w.re : ℂ) - 1) * (u : ℂ) ^ deg p).re := by
          refine (ae_restrict_iff' measurableSet_Ioi).mpr
            (Filter.Eventually.of_forall fun u hu ↦ ?_)
          dsimp only
          have hu0 : 0 < u := hu
          have hnorm_cpow : ‖(u : ℂ) ^ (w - 1)‖ = u ^ (w.re - 1) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]; simp
          have hreal_cast :
              (((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ ((w.re : ℂ) - 1) * (u : ℂ) ^ deg p) =
                ((Real.exp (-u) * u ^ (w.re - 1) * u ^ deg p : ℝ) : ℂ) := by
            rw [show (w.re : ℂ) - 1 = ((w.re - 1 : ℝ) : ℂ) by push_cast; ring,
              ← Complex.ofReal_cpow hu0.le (w.re - 1)]
            push_cast; simp
          rw [hreal_cast, Complex.ofReal_re, norm_mul, norm_mul, norm_mul, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            Complex.norm_real, Real.norm_of_nonneg hu0.le, hnorm_cpow]
        rw [integral_congr_ae h_ae, integral_const_mul]
        congr 1
        have hint : Integrable
            (fun u : ℝ ↦
              ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ ((w.re : ℂ) - 1) * (u : ℂ) ^ deg p)
            (volume.restrict (Set.Ioi 0)) :=
          Complex.integrableOn_exp_neg_mul_cpow_mul_pow hw_re (deg p)
        exact Complex.reCLM.integral_comp_comm hint
      rw [hcon, Complex.integral_exp_neg_mul_cpow_mul_pow_eq hw_re (deg p)]
      have hpoch_real : (ascPochhammer ℂ (deg p)).eval (w.re : ℂ) =
          (((ascPochhammer ℝ (deg p)).eval w.re : ℝ) : ℂ) := by
        induction deg p with
        | zero => simp
        | succ d ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; ring
      rw [hpoch_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    simp_rw [hre_eq]
    exact (hcoeff.mul_right (Complex.Gamma (w.re : ℂ)).re).congr fun p ↦ by ring
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm h_term_int hnorm_sum
  have hcongr : (∫ u in Set.Ioi (0 : ℝ),
      Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (w - 1) * Psi (u : ℂ)) =
    ∫ u in Set.Ioi (0 : ℝ), ∑' p : ℕ × ℕ,
      coeff p * (((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (w - 1) * (u : ℂ) ^ deg p) := by
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun u hu ↦ ?_))
    dsimp only
    have hu0 : 0 < u := hu
    obtain ⟨C, _, hC⟩ := pow_le_const_mul_ascPochhammer hw hu0.le
    have hsum_u : Summable (fun p : ℕ × ℕ ↦ coeff p * (u : ℂ) ^ deg p) := by
      refine (hcoeff.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) |>.of_norm
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0.le]
      calc
        ‖coeff p‖ * u ^ deg p ≤ ‖coeff p‖ * (C * (ascPochhammer ℝ (deg p)).eval w.re) :=
          mul_le_mul_of_nonneg_left (hC (deg p)) (norm_nonneg _)
        _ = C * (‖coeff p‖ * (ascPochhammer ℝ (deg p)).eval w.re) := by ring
    rw [hPsi u hu0, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← hsum_u.tsum_mul_left]
    exact tsum_congr fun p ↦ by ring
  have hsum_term : Summable (fun p : ℕ × ℕ ↦
      ∫ u in Set.Ioi (0 : ℝ),
        coeff p * (((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (w - 1) * (u : ℂ) ^ deg p)) :=
    Summable.of_norm_bounded hnorm_sum fun p ↦ norm_integral_le_integral_norm _
  rw [hcongr, ← hswap, ← hsum_term.tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  have hw_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw
  rw [integral_const_mul, Complex.integral_exp_neg_mul_cpow_mul_pow_eq hw (deg p)]
  field_simp [hw_ne]

/-- Term-splitting identity for Kampé de Fériet `B` and `C` parameter lists. -/
theorem kampeDeFerietTerm_split_BC (A B₀ C₀ E F : List ℂ) (t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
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

/-- Term-splitting identity for Kampé de Fériet `A` parameter list. -/
theorem kampeDeFerietTerm_split_A (A₀ B C E F : List ℂ) (t : ℂ) (k : ℕ)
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

/-- Real-positive evaluation norm of `ascPochhammer`. -/
theorem norm_ascPochhammer_ofReal_pos {r : ℝ} (hr : 0 < r) (d : ℕ) :
    ‖(ascPochhammer ℂ d).eval (r : ℂ)‖ = (ascPochhammer ℝ d).eval r := by
  have hcast : (ascPochhammer ℂ d).eval (r : ℂ) = (((ascPochhammer ℝ d).eval r : ℝ) : ℂ) := by
    induction d with
    | zero => simp
    | succ d ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; ring
  have hpos : 0 ≤ (ascPochhammer ℝ d).eval r := by
    clear hcast
    induction d with
    | zero => simp
    | succ d ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by linarith)
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg hpos]

private lemma ascPochhammer_neg_nat_eq_zero_of_lt {N k : ℕ} (hlt : N < k) :
    (ascPochhammer ℂ k).eval (-(N : ℂ)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  change (ascPochhammer ℂ ((N + 1) + m)).eval (-(N : ℂ)) = 0
  rw [ascPochhammer_eval_add_nat]
  have h0 : (ascPochhammer ℂ (N + 1)).eval (-(N : ℂ)) = 0 := by
    rw [ascPochhammer_succ_eval]; simp
  simp [h0]

/-- Finite-box truncation for `kampeDeFeriet`. -/
theorem kampeDeFeriet_eq_sum_box {A B C D E F : List ℂ} {x y : ℂ} (M N : ℕ)
    (hsupp : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 → kampeDeFerietTerm A B C D E F x y p = 0) :
    kampeDeFeriet A B C D E F x y =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        kampeDeFerietTerm A B C D E F x y (m, n) := by
  rw [kampeDeFeriet_def]
  have htsum : (∑' p : ℕ × ℕ, kampeDeFerietTerm A B C D E F x y p) =
      ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (N + 1),
        kampeDeFerietTerm A B C D E F x y p := by
    refine tsum_eq_sum fun p hp ↦ ?_
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
    exact hsupp p (hp.imp Nat.lt_of_succ_le Nat.lt_of_succ_le)
  rw [htsum, Finset.sum_product]

/-- Vanishing of `kampeDeFerietTerm` when `-(N : ℂ) ∈ A`. -/
theorem kampeDeFerietTerm_eq_zero_of_mem_A_neg_nat {A B C D E F : List ℂ} {x y : ℂ}
    {N : ℕ} (hN : (-(N : ℂ)) ∈ A) {p : ℕ × ℕ} (hp : N < p.1 + p.2) :
    kampeDeFerietTerm A B C D E F x y p = 0 := by
  rw [kampeDeFerietTerm_def]
  have h0 : (A.map fun α ↦ (ascPochhammer ℂ (p.1 + p.2)).eval α).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨-(N : ℂ), hN, ascPochhammer_neg_nat_eq_zero_of_lt hp⟩)
  simp [h0]

/-- Vanishing of `kampeDeFerietTerm` when `-(M : ℂ) ∈ B`. -/
theorem kampeDeFerietTerm_eq_zero_of_mem_B_neg_nat {A B C D E F : List ℂ} {x y : ℂ}
    {M : ℕ} (hM : (-(M : ℂ)) ∈ B) {p : ℕ × ℕ} (hp : M < p.1) :
    kampeDeFerietTerm A B C D E F x y p = 0 := by
  rw [kampeDeFerietTerm_def]
  have h0 : (B.map fun β ↦ (ascPochhammer ℂ p.1).eval β).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨-(M : ℂ), hM, ascPochhammer_neg_nat_eq_zero_of_lt hp⟩)
  simp [h0]

/-- Vanishing of `kampeDeFerietTerm` when `-(N : ℂ) ∈ C`. -/
theorem kampeDeFerietTerm_eq_zero_of_mem_C_neg_nat {A B C D E F : List ℂ} {x y : ℂ}
    {N : ℕ} (hN : (-(N : ℂ)) ∈ C) {p : ℕ × ℕ} (hp : N < p.2) :
    kampeDeFerietTerm A B C D E F x y p = 0 := by
  rw [kampeDeFerietTerm_def]
  have h0 : (C.map fun γ ↦ (ascPochhammer ℂ p.2).eval γ).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨-(N : ℂ), hN, ascPochhammer_neg_nat_eq_zero_of_lt hp⟩)
  simp [h0]

private lemma prod_pochhammerSplitParams_nat_eq_zero {t k n : ℕ} (hk : 1 ≤ k) (hn : t < n) :
    ((pochhammerSplitParams (t : ℂ) k).map fun β ↦ (ascPochhammer ℂ n).eval β).prod = 0 := by
  have h := (neg_one_pow_mul_ascPochhammer_eq_pochhammerSplitParams (t : ℂ) n k).symm
  have hnk : t < n * k := lt_of_lt_of_le hn (Nat.le_mul_of_pos_right n hk)
  rw [ascPochhammer_neg_natCast_mul_eq_zero hk hnk, mul_zero] at h
  have hkne : ((-(k : ℂ)) ^ k) ^ n ≠ 0 := by
    refine pow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.mpr ?_))
    exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
  exact (mul_eq_zero.mp h).resolve_left hkne

/-- Vanishing of `kampeDeFerietTerm` when `pochhammerSplitParams (t : ℂ) k` appears in `B`. -/
theorem kampeDeFerietTerm_eq_zero_of_nat_B {A B₀ C D E F : List ℂ} {x y : ℂ}
    {t k : ℕ} (hk : 1 ≤ k) {p : ℕ × ℕ} (hp : t < p.1) :
    kampeDeFerietTerm A (B₀ ++ pochhammerSplitParams (t : ℂ) k) C D E F x y p = 0 := by
  rw [kampeDeFerietTerm_def, List.map_append, List.prod_append,
    prod_pochhammerSplitParams_nat_eq_zero hk hp]
  simp

/-- Vanishing of `kampeDeFerietTerm` when `pochhammerSplitParams (t : ℂ) k` appears in `C`. -/
theorem kampeDeFerietTerm_eq_zero_of_nat_C {A B C₀ D E F : List ℂ} {x y : ℂ}
    {t k : ℕ} (hk : 1 ≤ k) {p : ℕ × ℕ} (hp : t < p.2) :
    kampeDeFerietTerm A B (C₀ ++ pochhammerSplitParams (t : ℂ) k) D E F x y p = 0 := by
  rw [kampeDeFerietTerm_def, List.map_append, List.prod_append,
    prod_pochhammerSplitParams_nat_eq_zero hk hp]
  simp

end Papers.arxiv_2401_06501

end
