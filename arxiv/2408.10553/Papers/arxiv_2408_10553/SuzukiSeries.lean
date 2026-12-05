module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chen, Guanzhong Li, Lvzhou Li,
   "Implementation of Continuous-Time Quantum Walk on Sparse Graph", arXiv:2408.10553,
   https://arxiv.org/abs/2408.10553, DOI: https://doi.org/10.1103/PhysRevA.110.052215. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10553.Defs

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Cauchy-Product Series for Exponential Products (`arXiv:2408.10553`)

Formal power-series coefficients (`prodCoeff`), multinomial norm bounds, time-reversibility,
and even-order parity cancellation for palindromic products of matrix exponentials, supporting
Suzuki–Trotter error analysis in `ProductFormula.lean`.
-/

public section

namespace Papers.arxiv_2408_10553

open Matrix Complex
open scoped Matrix.Norms.L2Operator

/-! ### Exponential product evaluation and formal Cauchy-product coefficients -/

section ExpProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluates a sequence of matrix exponentials `∏_{(j, c) ∈ L} exp (z • (c • H j))`. -/
noncomputable def evalExpProductScaled {m : ℕ} (H : Fin m → Matrix ι ι ℂ)
    (L : List (Fin m × ℝ)) (z : ℂ) : Matrix ι ι ℂ :=
  (L.map fun p ↦ NormedSpace.exp ((z * (p.2 : ℂ)) • H p.1)).prod

/-- Evaluates a sequence of real-time Hamiltonian exponentials `∏_{(j, s) ∈ L} exp (-i s H_j)`. -/
noncomputable def evalExpProduct {m : ℕ} (H : Fin m → Matrix ι ι ℂ)
    (L : List (Fin m × ℝ)) : Matrix ι ι ℂ :=
  evalExpProductScaled H L (-Complex.I)

/-- Scaling all time coefficients in a factor list by a real constant `a`. -/
def scaleFactors {m : ℕ} (a : ℝ) (L : List (Fin m × ℝ)) : List (Fin m × ℝ) :=
  L.map fun p ↦ (p.1, a * p.2)

@[simp]
theorem scaleFactors_length {m : ℕ} (a : ℝ) (L : List (Fin m × ℝ)) :
    (scaleFactors a L).length = L.length :=
  List.length_map _

theorem scaleFactors_reverse {m : ℕ} (a : ℝ) (L : List (Fin m × ℝ)) :
    (scaleFactors a L).reverse = scaleFactors a L.reverse :=
  List.map_reverse.symm

theorem evalExpProductScaled_nil {m : ℕ} (H : Fin m → Matrix ι ι ℂ) (z : ℂ) :
    evalExpProductScaled H [] z = 1 := by
  unfold evalExpProductScaled
  rfl

theorem evalExpProductScaled_cons {m : ℕ} (H : Fin m → Matrix ι ι ℂ) (p : Fin m × ℝ)
    (L : List (Fin m × ℝ)) (z : ℂ) :
    evalExpProductScaled H (p :: L) z =
      NormedSpace.exp ((z * (p.2 : ℂ)) • H p.1) * evalExpProductScaled H L z := by
  unfold evalExpProductScaled
  rfl

theorem evalExpProductScaled_append {m : ℕ} (H : Fin m → Matrix ι ι ℂ)
    (L₁ L₂ : List (Fin m × ℝ)) (z : ℂ) :
    evalExpProductScaled H (L₁ ++ L₂) z =
      evalExpProductScaled H L₁ z * evalExpProductScaled H L₂ z := by
  simp [evalExpProductScaled, List.map_append, List.prod_append]

theorem evalExpProductScaled_scaleFactors {m : ℕ} (H : Fin m → Matrix ι ι ℂ)
    (a : ℝ) (L : List (Fin m × ℝ)) (z : ℂ) :
    evalExpProductScaled H (scaleFactors a L) z = evalExpProductScaled H L (z * (a : ℂ)) := by
  simp only [evalExpProductScaled, scaleFactors, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  simp only [Function.comp_apply, Complex.ofReal_mul]
  congr 2
  ring

theorem evalExpProductScaled_mem_unitaryGroup {m : ℕ} {H : Fin m → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) (L : List (Fin m × ℝ)) (τ : ℝ) :
    evalExpProductScaled H L (-Complex.I * (τ : ℂ)) ∈ Matrix.unitaryGroup ι ℂ := by
  induction L with
  | nil => exact one_mem _
  | cons p L ih =>
    simp only [evalExpProductScaled, List.map_cons, List.prod_cons]
    refine mul_mem ?_ ih
    have heq : (-Complex.I * (τ : ℂ) * (p.2 : ℂ)) • H p.1 =
        (-Complex.I * ((τ * p.2 : ℝ) : ℂ)) • H p.1 := by
      push_cast; ring_nf
    rw [heq]
    exact exp_neg_I_smul_mem_unitaryGroup (hH p.1) (τ * p.2)

/-- Formal Taylor coefficients `c_n(L)` such that `evalExpProductScaled H L z = ∑' n, z^n • c_n`. -/
noncomputable def prodCoeff {m : ℕ} (H : Fin m → Matrix ι ι ℂ) :
    List (Fin m × ℝ) → ℕ → Matrix ι ι ℂ
  | [], n => if n = 0 then 1 else 0
  | (j, c) :: L, n =>
      ∑ p ∈ Finset.antidiagonal n,
        (((p.1.factorial : ℂ)⁻¹) • ((c : ℂ) • H j) ^ p.1) * prodCoeff H L p.2

/-- Total L1 weight of a factor list: `∑ (j, c) ∈ L, |c|`. -/
def weightSum {m : ℕ} (L : List (Fin m × ℝ)) : ℝ :=
  (L.map fun p ↦ |p.2|).sum

theorem weightSum_nonneg {m : ℕ} (L : List (Fin m × ℝ)) : 0 ≤ weightSum L := by
  induction L with
  | nil => simp [weightSum]
  | cons p L ih =>
    simp only [weightSum, List.map_cons, List.sum_cons] at ih ⊢
    linarith [abs_nonneg p.2]

theorem weightSum_append {m : ℕ} (L₁ L₂ : List (Fin m × ℝ)) :
    weightSum (L₁ ++ L₂) = weightSum L₁ + weightSum L₂ := by
  simp [weightSum, List.map_append, List.sum_append]

/-- Evaluation of `weightSum` on a constant-weight mapped list. -/
theorem weightSum_map_const {m : ℕ} {α : Type*} (l : List α) (f : α → Fin m) (c : ℝ) :
    weightSum (l.map fun a ↦ (f a, c)) = (l.length : ℝ) * |c| := by
  induction l with
  | nil => simp [weightSum]
  | cons a l ih =>
    simp only [weightSum, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at ih ⊢
    linarith

theorem weightSum_scaleFactors {m : ℕ} (a : ℝ) (L : List (Fin m × ℝ)) :
    weightSum (scaleFactors a L) = |a| * weightSum L := by
  induction L with
  | nil => simp [weightSum, scaleFactors]
  | cons p L ih =>
    simp only [weightSum, scaleFactors, List.map_cons, List.sum_cons, abs_mul] at ih ⊢
    linarith

theorem prodCoeff_zero {m : ℕ} (H : Fin m → Matrix ι ι ℂ) (L : List (Fin m × ℝ)) :
    prodCoeff H L 0 = 1 := by
  induction L with
  | nil => simp [prodCoeff]
  | cons p L ih =>
    simp [prodCoeff, ih]

theorem prodCoeff_one {m : ℕ} (H : Fin m → Matrix ι ι ℂ) (L : List (Fin m × ℝ)) :
    prodCoeff H L 1 = (L.map fun p ↦ (p.2 : ℂ) • H p.1).sum := by
  induction L with
  | nil => simp [prodCoeff]
  | cons p L ih =>
    have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    simp only [prodCoeff, hanti, Finset.sum_pair (by decide : (0, 1) ≠ (1, 0)),
      Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, one_mul,
      Nat.factorial_one, pow_one, prodCoeff_zero, mul_one, ih, List.map_cons, List.sum_cons]
    abel

theorem prodCoeff_append {m : ℕ} (H : Fin m → Matrix ι ι ℂ)
    (L₁ L₂ : List (Fin m × ℝ)) (n : ℕ) :
    prodCoeff H (L₁ ++ L₂) n =
      ∑ p ∈ Finset.antidiagonal n, prodCoeff H L₁ p.1 * prodCoeff H L₂ p.2 := by
  induction L₁ generalizing n with
  | nil =>
    simp only [List.nil_append, prodCoeff]
    rw [Finset.sum_eq_single (0, n)]
    · simp
    · intro p hp hpne
      have hp1 : p.1 ≠ 0 := by
        intro h0
        have hp2 : p.2 = n := by
          have := Finset.mem_antidiagonal.mp hp
          omega
        exact hpne (Prod.ext h0 hp2)
      simp [hp1]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) h
  | cons a L₁ ih =>
    simp only [List.cons_append, prodCoeff, ih]
    -- Reassociate triple Cauchy product via `Finset.sum_sigma'`!
    have h1 : (∑ p ∈ Finset.antidiagonal n,
        (((p.1.factorial : ℂ)⁻¹) • ((a.2 : ℂ) • H a.1) ^ p.1) *
          ∑ q ∈ Finset.antidiagonal p.2, prodCoeff H L₁ q.1 * prodCoeff H L₂ q.2) =
        ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2,
          (((p.1.factorial : ℂ)⁻¹) • ((a.2 : ℂ) • H a.1) ^ p.1) * prodCoeff H L₁ q.1 *
            prodCoeff H L₂ q.2 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by rw [Matrix.mul_assoc]
    have h2 : (∑ r ∈ Finset.antidiagonal n,
        (∑ s ∈ Finset.antidiagonal r.1,
          (((s.1.factorial : ℂ)⁻¹) • ((a.2 : ℂ) • H a.1) ^ s.1) * prodCoeff H L₁ s.2) *
          prodCoeff H L₂ r.2) =
        ∑ r ∈ Finset.antidiagonal n, ∑ s ∈ Finset.antidiagonal r.1,
          (((s.1.factorial : ℂ)⁻¹) • ((a.2 : ℂ) • H a.1) ^ s.1) * prodCoeff H L₁ s.2 *
            prodCoeff H L₂ r.2 := by
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_mul _ _ _
    rw [h1, h2,
      Finset.sum_sigma' (Finset.antidiagonal n) (fun p ↦ Finset.antidiagonal p.2)
        (fun p q ↦ (((p.1.factorial : ℂ)⁻¹) • ((a.2 : ℂ) • H a.1) ^ p.1) * prodCoeff H L₁ q.1 *
          prodCoeff H L₂ q.2),
      Finset.sum_sigma' (Finset.antidiagonal n) (fun r ↦ Finset.antidiagonal r.1)
        (fun r s ↦ (((s.1.factorial : ℂ)⁻¹) • ((a.2 : ℂ) • H a.1) ^ s.1) * prodCoeff H L₁ s.2 *
          prodCoeff H L₂ r.2)]
    refine Finset.sum_bij (fun x _ ↦ ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩) ?_ ?_ ?_ ?_
    · intro ⟨⟨i, jk⟩, ⟨j, k⟩⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at hx ⊢
      omega
    · intro ⟨⟨i₁, jk₁⟩, ⟨j₁, k₁⟩⟩ _ ⟨⟨i₂, jk₂⟩, ⟨j₂, k₂⟩⟩ _ h
      simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at h
      rcases h with ⟨⟨_, rfl⟩, ⟨rfl, rfl⟩⟩
      congr 1; ext <;> simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at *
      omega
    · intro ⟨⟨ij, k⟩, ⟨i, j⟩⟩ hy
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
      refine ⟨⟨(i, j + k), (j, k)⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true]; omega
      · simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq, and_true]; omega
    · intro ⟨⟨i, jk⟩, ⟨j, k⟩⟩ _; rfl

theorem prodCoeff_scaleFactors {m : ℕ} (H : Fin m → Matrix ι ι ℂ) (a : ℝ)
    (L : List (Fin m × ℝ)) (n : ℕ) :
    prodCoeff H (scaleFactors a L) n = ((a : ℂ) ^ n) • prodCoeff H L n := by
  induction L generalizing n with
  | nil =>
    simp only [scaleFactors, List.map_nil, prodCoeff]
    split_ifs with h0
    · subst h0; simp
    · simp
  | cons p L ih =>
    simp only [scaleFactors, List.map_cons, prodCoeff, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hsum : q.1 + q.2 = n := Finset.mem_antidiagonal.mp hq
    change (((q.1.factorial : ℂ)⁻¹) • (((a * p.2 : ℝ) : ℂ) • H p.1) ^ q.1) *
        prodCoeff H (scaleFactors a L) q.2 = _
    rw [ih, Complex.ofReal_mul, mul_smul, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_mul_assoc, smul_smul, smul_mul_assoc, smul_smul]
    congr 1
    rw [← hsum, pow_add]
    ring

/-- Multinomial norm bound on the formal Taylor coefficients `prodCoeff H L n`:
if `∀ j, ‖H j‖ ≤ Λ`, then `‖prodCoeff H L n‖ ≤ (weightSum L * Λ)^n / n!`. -/
theorem spectralOpNorm_prodCoeff_le {m : ℕ} {H : Fin m → Matrix ι ι ℂ} {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hH : ∀ j, spectralOpNorm (H j) ≤ Λ) (L : List (Fin m × ℝ)) (n : ℕ) :
    spectralOpNorm (prodCoeff H L n) ≤ (weightSum L * Λ) ^ n / (n.factorial : ℝ) := by
  induction L generalizing n with
  | nil =>
    simp only [prodCoeff, weightSum, List.map_nil, List.sum_nil, zero_mul]
    split_ifs with h0
    · subst h0; simpa using spectralOpNorm_one_le (ι := ι)
    · rw [spectralOpNorm_zero, zero_pow h0, zero_div]
  | cons p L ih =>
    have hws : weightSum (p :: L) = |p.2| + weightSum L := rfl
    rw [hws]
    simp only [prodCoeff]
    have hW0 : 0 ≤ weightSum L := weightSum_nonneg L
    have hpow_le : ∀ k : ℕ, spectralOpNorm (((p.2 : ℂ) • H p.1) ^ k) ≤ (|p.2| * Λ) ^ k := by
      intro k
      induction k with
      | zero => simpa using spectralOpNorm_one_le (ι := ι)
      | succ k ihk =>
        rw [pow_succ, pow_succ]
        calc spectralOpNorm (((p.2 : ℂ) • H p.1) ^ k * ((p.2 : ℂ) • H p.1))
            ≤ spectralOpNorm (((p.2 : ℂ) • H p.1) ^ k) * spectralOpNorm ((p.2 : ℂ) • H p.1) :=
              spectralOpNorm_mul_le _ _
          _ ≤ (|p.2| * Λ) ^ k * (|p.2| * Λ) := by
              have h1 : spectralOpNorm ((p.2 : ℂ) • H p.1) ≤ |p.2| * Λ := by
                rw [spectralOpNorm_smul, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left (hH p.1) (abs_nonneg _)
              exact mul_le_mul ihk h1 (spectralOpNorm_nonneg _) (by positivity)
    have hsum_le : spectralOpNorm (∑ q ∈ Finset.antidiagonal n,
        (((q.1.factorial : ℂ)⁻¹) • ((p.2 : ℂ) • H p.1) ^ q.1) * prodCoeff H L q.2) ≤
        ∑ q ∈ Finset.antidiagonal n,
          ((|p.2| * Λ) ^ q.1 / (q.1.factorial : ℝ)) *
            ((weightSum L * Λ) ^ q.2 / (q.2.factorial : ℝ)) := by
      calc spectralOpNorm (∑ q ∈ Finset.antidiagonal n, _)
          ≤ ∑ q ∈ Finset.antidiagonal n,
              spectralOpNorm ((((q.1.factorial : ℂ)⁻¹) • ((p.2 : ℂ) • H p.1) ^ q.1) *
                prodCoeff H L q.2) := by
            simp only [spectralOpNorm_eq_toEuclideanCLM]
            rw [map_sum]
            exact norm_sum_le _ _
        _ ≤ ∑ q ∈ Finset.antidiagonal n,
              ((|p.2| * Λ) ^ q.1 / (q.1.factorial : ℝ)) *
                ((weightSum L * Λ) ^ q.2 / (q.2.factorial : ℝ)) := by
            refine Finset.sum_le_sum fun q _ ↦ ?_
            have hfac_pos : 0 < (q.1.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
            calc spectralOpNorm ((((q.1.factorial : ℂ)⁻¹) • ((p.2 : ℂ) • H p.1) ^ q.1) *
                    prodCoeff H L q.2)
                ≤ spectralOpNorm (((q.1.factorial : ℂ)⁻¹) • ((p.2 : ℂ) • H p.1) ^ q.1) *
                    spectralOpNorm (prodCoeff H L q.2) := spectralOpNorm_mul_le _ _
              _ ≤ ((|p.2| * Λ) ^ q.1 / (q.1.factorial : ℝ)) *
                    ((weightSum L * Λ) ^ q.2 / (q.2.factorial : ℝ)) := by
                  have h1 : spectralOpNorm (((q.1.factorial : ℂ)⁻¹) • ((p.2 : ℂ) • H p.1) ^ q.1) ≤
                      (|p.2| * Λ) ^ q.1 / (q.1.factorial : ℝ) := by
                    rw [spectralOpNorm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
                    exact mul_le_mul_of_nonneg_left (hpow_le q.1) (by positivity)
                  exact mul_le_mul h1 (ih q.2) (spectralOpNorm_nonneg _) (by positivity)
    refine hsum_le.trans (le_of_eq ?_)
    -- Binomial theorem: `∑_{a+b=n} (x^a / a!) * (y^b / b!) = (x + y)^n / n!`.
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [show (|p.2| + weightSum L) * Λ = |p.2| * Λ + weightSum L * Λ by ring,
      add_pow, Finset.sum_div, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦
          ((|p.2| * Λ) ^ a / (a.factorial : ℝ)) * ((weightSum L * Λ) ^ b / (b.factorial : ℝ)))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hchoose : (n.choose k : ℝ) =
        (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hk_le
      have hcast : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
          (n.factorial : ℝ) := by exact_mod_cast hnat
      have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnk_ne : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hk_ne, hnk_ne]
      linarith
    rw [hchoose]
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnk_ne : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac_ne, hk_ne, hnk_ne]

/-- Exact Taylor series representation
`evalExpProductScaled H L z = ∑' n, z^n • prodCoeff H L n`. -/
theorem evalExpProductScaled_eq_tsum {m : ℕ} (H : Fin m → Matrix ι ι ℂ)
    (L : List (Fin m × ℝ)) (z : ℂ) :
    evalExpProductScaled H L z = ∑' n : ℕ, (z ^ n) • prodCoeff H L n := by
  let Λ : ℝ := ∑ j : Fin m, spectralOpNorm (H j)
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg fun j _ ↦ spectralOpNorm_nonneg (H j)
  have hH : ∀ j, spectralOpNorm (H j) ≤ Λ := fun j ↦
    Finset.single_le_sum (fun i _ ↦ spectralOpNorm_nonneg (H i)) (Finset.mem_univ j)
  induction L with
  | nil =>
    rw [evalExpProductScaled_nil, tsum_eq_single 0]
    · simp [prodCoeff]
    · intro n hn; simp [prodCoeff, hn]
  | cons p L ih =>
    simp only [evalExpProductScaled, List.map_cons, List.prod_cons]
    change NormedSpace.exp ((z * (p.2 : ℂ)) • H p.1) * evalExpProductScaled H L z = _
    rw [ih]
    have hexp : NormedSpace.exp ((z * (p.2 : ℂ)) • H p.1) =
        ∑' k : ℕ, (z ^ k) • (((k.factorial : ℂ)⁻¹) • ((p.2 : ℂ) • H p.1) ^ k) := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      dsimp only
      refine tsum_congr fun k ↦ ?_
      rw [mul_smul, smul_pow, smul_comm (z ^ k), ← smul_assoc]
    rw [hexp]
    have hsum1 : Summable (fun k : ℕ ↦
        ‖(z ^ k) • (((k.factorial : ℂ)⁻¹) • ((p.2 : ℂ) • H p.1) ^ k)‖) := by
      have hdom : Summable (fun k : ℕ ↦ (‖z‖ * (|p.2| * Λ)) ^ k / (k.factorial : ℝ)) :=
        Real.summable_pow_div_factorial _
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
      rw [← spectralOpNorm_eq_l2Norm, spectralOpNorm_smul, spectralOpNorm_smul, norm_pow,
        norm_inv, Complex.norm_natCast]
      have hpow_le : spectralOpNorm (((p.2 : ℂ) • H p.1) ^ k) ≤ (|p.2| * Λ) ^ k := by
        induction k with
        | zero => simpa using spectralOpNorm_one_le (ι := ι)
        | succ k ihk =>
          rw [pow_succ, pow_succ]
          refine (spectralOpNorm_mul_le _ _).trans ?_
          have h1 : spectralOpNorm ((p.2 : ℂ) • H p.1) ≤ |p.2| * Λ := by
            rw [spectralOpNorm_smul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hH p.1) (abs_nonneg _)
          exact mul_le_mul ihk h1 (spectralOpNorm_nonneg _) (by positivity)
      rw [mul_pow, div_eq_mul_inv]
      calc ‖z‖ ^ k * ((k.factorial : ℝ)⁻¹ * spectralOpNorm (((p.2 : ℂ) • H p.1) ^ k))
          = ‖z‖ ^ k * spectralOpNorm (((p.2 : ℂ) • H p.1) ^ k) * (k.factorial : ℝ)⁻¹ := by ring
        _ ≤ ‖z‖ ^ k * (|p.2| * Λ) ^ k * (k.factorial : ℝ)⁻¹ := by gcongr
    have hsum2 : Summable (fun k : ℕ ↦ ‖(z ^ k) • prodCoeff H L k‖) := by
      have hdom : Summable (fun k : ℕ ↦ (‖z‖ * (weightSum L * Λ)) ^ k / (k.factorial : ℝ)) :=
        Real.summable_pow_div_factorial _
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
      rw [← spectralOpNorm_eq_l2Norm, spectralOpNorm_smul, norm_pow, mul_pow, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (spectralOpNorm_prodCoeff_le hΛ hH L k) (by positivity)
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum1 hsum2]
    refine tsum_congr fun n ↦ ?_
    simp only [prodCoeff, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hadd : q.1 + q.2 = n := Finset.mem_antidiagonal.mp hq
    rw [smul_mul_smul_comm, ← pow_add, hadd]

/-- Time-reversibility of a palindromic factor list: `eval(L, -z) * eval(L, z) = 1`. -/
theorem evalExpProductScaled_neg_mul_of_palindrome {m : ℕ} (H : Fin m → Matrix ι ι ℂ)
    {L : List (Fin m × ℝ)} (hpal : L.reverse = L) (z : ℂ) :
    evalExpProductScaled H L (-z) * evalExpProductScaled H L z = 1 := by
  have hrev : ∀ K : List (Fin m × ℝ),
      evalExpProductScaled H K.reverse (-z) * evalExpProductScaled H K z = 1 := by
    intro K
    induction K with
    | nil => simp [evalExpProductScaled_nil]
    | cons p K ih =>
      rw [List.reverse_cons, evalExpProductScaled_append, evalExpProductScaled_cons,
        evalExpProductScaled_cons, evalExpProductScaled_nil, mul_one]
      have hcomm : Commute ((-z * (p.2 : ℂ)) • H p.1) ((z * (p.2 : ℂ)) • H p.1) :=
        ((Commute.refl (H p.1)).smul_left _).smul_right _
      calc evalExpProductScaled H K.reverse (-z) *
              NormedSpace.exp ((-z * (p.2 : ℂ)) • H p.1) *
              (NormedSpace.exp ((z * (p.2 : ℂ)) • H p.1) * evalExpProductScaled H K z)
          = evalExpProductScaled H K.reverse (-z) *
              (NormedSpace.exp ((-z * (p.2 : ℂ)) • H p.1) *
                NormedSpace.exp ((z * (p.2 : ℂ)) • H p.1)) *
              evalExpProductScaled H K z := by simp only [Matrix.mul_assoc]
        _ = evalExpProductScaled H K.reverse (-z) * 1 * evalExpProductScaled H K z := by
            rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul,
              show (-z * (p.2 : ℂ)) + z * (p.2 : ℂ) = 0 by ring, zero_smul, NormedSpace.exp_zero]
        _ = 1 := by rw [mul_one, ih]
  conv_lhs => arg 1; rw [← hpal]
  exact hrev L

/-- Purely algebraic parity cancellation: if `L.reverse = L`, then for every `n ≥ 1`,
`∑_{a+b=n} (-1)^a prodCoeff(L, a) * prodCoeff(L, b) = 0`. -/
theorem prodCoeff_palindrome_sum_zero {m : ℕ} (H : Fin m → Matrix ι ι ℂ)
    {L : List (Fin m × ℝ)} (hpal : L.reverse = L) {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ Finset.antidiagonal n, ((-1 : ℂ) ^ p.1 • prodCoeff H L p.1) * prodCoeff H L p.2 = 0 := by
  -- Use `evalExpProductScaled H (scaleFactors (-1) L ++ L) z = 1` for all `z : ℂ`, so the
  -- Taylor series `∑' k, z^k • c_k = 1` forces `c_n = 0` for `n ≥ 1`!
  let M : List (Fin m × ℝ) := scaleFactors (-1) L ++ L
  have hconst : ∀ z : ℂ, evalExpProductScaled H M z = 1 := by
    intro z
    rw [evalExpProductScaled_append, evalExpProductScaled_scaleFactors]
    have hz : z * ((-1 : ℝ) : ℂ) = -z := by push_cast; ring
    rw [hz]
    exact evalExpProductScaled_neg_mul_of_palindrome H hpal z
  have hcoeff_eq : prodCoeff H M n =
      ∑ p ∈ Finset.antidiagonal n, ((-1 : ℂ) ^ p.1 • prodCoeff H L p.1) * prodCoeff H L p.2 := by
    rw [prodCoeff_append]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [prodCoeff_scaleFactors]
    simp
  rw [← hcoeff_eq]
  -- Extract the `n`-th Taylor coefficient of the constant function `1` via induction on `n`
  -- using limits `z → 0`!
  have hzero_all : ∀ k : ℕ, 1 ≤ k → prodCoeff H M k = 0 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      by_contra hne
      have hpos : 0 < spectralOpNorm (prodCoeff H M k) :=
        lt_of_le_of_ne (spectralOpNorm_nonneg _) (fun h0 ↦ hne (by
          rw [spectralOpNorm_eq_toEuclideanCLM] at h0
          have : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (prodCoeff H M k) = 0 :=
            norm_eq_zero.mp h0.symm
          exact Matrix.toEuclideanCLM.injective (this.trans (map_zero _).symm)))
      let Λ : ℝ := ∑ j : Fin m, spectralOpNorm (H j)
      have hΛ : 0 ≤ Λ := Finset.sum_nonneg fun j _ ↦ spectralOpNorm_nonneg (H j)
      have hH : ∀ j, spectralOpNorm (H j) ≤ Λ := fun j ↦
        Finset.single_le_sum (fun i _ ↦ spectralOpNorm_nonneg (H i)) (Finset.mem_univ j)
      let W : ℝ := weightSum M * Λ
      have hW0 : 0 ≤ W := mul_nonneg (weightSum_nonneg M) hΛ
      -- Pick a small positive real `r ∈ (0, 1]` so the tail `∑_{j ≥ k+1} r^j W^j / j!` is `< r^k *
      -- ‖c_k‖`!
      set δ := spectralOpNorm (prodCoeff H M k)
      let r : ℝ := min 1 (δ / (2 * (W ^ (k + 1) * Real.exp W + 1)))
      have hr_pos : 0 < r := lt_min zero_lt_one (div_pos hpos (by positivity))
      have hr_le1 : r ≤ 1 := min_le_left _ _
      have hseries : ∑' j : ℕ, ((r : ℂ) ^ j) • prodCoeff H M j = 1 := by
        rw [← evalExpProductScaled_eq_tsum, hconst]
      -- Split off `0` (gives `1`), `1..k-1` (all `0` by IH), and `k` (gives `r^k • c_k`)!
      have hsum_norm : Summable (fun j : ℕ ↦ ‖((r : ℂ) ^ j) • prodCoeff H M j‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
          (Real.summable_pow_div_factorial (r * W))
        rw [← spectralOpNorm_eq_l2Norm, spectralOpNorm_smul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le, mul_pow, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (spectralOpNorm_prodCoeff_le hΛ hH M j) (by positivity)
      have hsum : Summable (fun j : ℕ ↦ ((r : ℂ) ^ j) • prodCoeff H M j) :=
        hsum_norm.of_norm
      have hsplit := hsum.sum_add_tsum_nat_add (k + 1)
      rw [hseries] at hsplit
      have hfin : ∑ j ∈ Finset.range (k + 1), ((r : ℂ) ^ j) • prodCoeff H M j =
          1 + ((r : ℂ) ^ k) • prodCoeff H M k := by
        rw [Finset.sum_range_succ]
        have hhead : ∑ j ∈ Finset.range k, ((r : ℂ) ^ j) • prodCoeff H M j = 1 := by
          cases k with
          | zero => omega
          | succ k' =>
            rw [Finset.sum_range_succ']
            have hmid : ∑ j ∈ Finset.range k',
                ((r : ℂ) ^ (j + 1)) • prodCoeff H M (j + 1) = 0 := by
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              have hjk : j + 1 < k' + 1 := by
                have := Finset.mem_range.mp hj
                omega
              rw [ih (j + 1) hjk (by omega), smul_zero]
            rw [hmid, zero_add, pow_zero, prodCoeff_zero, one_smul]
        rw [hhead]
      rw [hfin] at hsplit
      have hck_eq : ((r : ℂ) ^ k) • prodCoeff H M k =
          -(∑' j : ℕ, ((r : ℂ) ^ (j + (k + 1))) • prodCoeff H M (j + (k + 1))) := by
        have h0 : ((r : ℂ) ^ k) • prodCoeff H M k +
            ∑' j : ℕ, ((r : ℂ) ^ (j + (k + 1))) • prodCoeff H M (j + (k + 1)) = 0 := by
          have := congrArg (fun X ↦ X - 1) hsplit
          simpa [add_assoc] using this
        exact eq_neg_of_add_eq_zero_left h0
      have hnorm_lhs : spectralOpNorm (((r : ℂ) ^ k) • prodCoeff H M k) = r ^ k * δ := by
        rw [spectralOpNorm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have hnorm_rhs : spectralOpNorm (-(∑' j : ℕ, ((r : ℂ) ^ (j + (k + 1))) •
          prodCoeff H M (j + (k + 1)))) ≤ r ^ (k + 1) * W ^ (k + 1) * Real.exp W := by
        rw [spectralOpNorm_neg]
        have htail_norm : Summable (fun j : ℕ ↦ ‖((r : ℂ) ^ (j + (k + 1))) •
            prodCoeff H M (j + (k + 1))‖) :=
          hsum_norm.comp_injective (add_left_injective (k + 1))
        have hdom_tail : Summable (fun j : ℕ ↦
            (r ^ (k + 1) * W ^ (k + 1)) * (W ^ j / (j.factorial : ℝ))) :=
          (Real.summable_pow_div_factorial W).mul_left _
        have h1 : spectralOpNorm (∑' j : ℕ, ((r : ℂ) ^ (j + (k + 1))) •
            prodCoeff H M (j + (k + 1))) ≤
            ∑' j : ℕ, ‖((r : ℂ) ^ (j + (k + 1))) • prodCoeff H M (j + (k + 1))‖ := by
          rw [spectralOpNorm_eq_l2Norm]
          exact norm_tsum_le_tsum_norm htail_norm
        refine h1.trans ?_
        have h2 : ∑' j : ℕ, ‖((r : ℂ) ^ (j + (k + 1))) • prodCoeff H M (j + (k + 1))‖ ≤
            ∑' j : ℕ, (r ^ (k + 1) * W ^ (k + 1)) * (W ^ j / (j.factorial : ℝ)) := by
          refine Summable.tsum_le_tsum (fun j ↦ ?_) htail_norm hdom_tail
          rw [← spectralOpNorm_eq_l2Norm, spectralOpNorm_smul, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hr_pos.le]
          have hrj : r ^ (j + (k + 1)) ≤ r ^ (k + 1) := by
            rw [pow_add]
            exact mul_le_of_le_one_left (pow_nonneg hr_pos.le _) (pow_le_one₀ hr_pos.le hr_le1)
          have hfac_le : (j.factorial : ℝ) ≤ ((j + (k + 1)).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (by omega)
          have hcoeff := spectralOpNorm_prodCoeff_le hΛ hH M (j + (k + 1))
          have hdiv : W ^ (j + (k + 1)) / ((j + (k + 1)).factorial : ℝ) ≤
              W ^ (k + 1) * (W ^ j / (j.factorial : ℝ)) := by
            rw [pow_add, mul_comm (W ^ j), mul_div_assoc]
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _))
                hfac_le) (by positivity)
          calc r ^ (j + (k + 1)) * spectralOpNorm (prodCoeff H M (j + (k + 1)))
              ≤ r ^ (k + 1) * (W ^ (j + (k + 1)) / ((j + (k + 1)).factorial : ℝ)) :=
                mul_le_mul hrj hcoeff (spectralOpNorm_nonneg _) (by positivity)
            _ ≤ r ^ (k + 1) * (W ^ (k + 1) * (W ^ j / (j.factorial : ℝ))) :=
                mul_le_mul_of_nonneg_left hdiv (by positivity)
            _ = (r ^ (k + 1) * W ^ (k + 1)) * (W ^ j / (j.factorial : ℝ)) := by ring
        refine h2.trans (le_of_eq ?_)
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      have hineq : r ^ k * δ ≤ r ^ (k + 1) * W ^ (k + 1) * Real.exp W := by
        rw [← hnorm_lhs, hck_eq]; exact hnorm_rhs
      have hr_bound : r ≤ δ / (2 * (W ^ (k + 1) * Real.exp W + 1)) := min_le_right _ _
      have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
      have hmul_bound : r * (W ^ (k + 1) * Real.exp W) < δ := by
        have hden : 0 < 2 * (W ^ (k + 1) * Real.exp W + 1) := by positivity
        have h1 : r * (2 * (W ^ (k + 1) * Real.exp W + 1)) ≤ δ :=
          (le_div_iff₀ hden).mp hr_bound
        nlinarith [Real.exp_pos W]
      have hcontra : r ^ (k + 1) * W ^ (k + 1) * Real.exp W < r ^ k * δ := by
        rw [pow_succ, mul_assoc (r ^ k)]
        calc r ^ k * (r * W ^ (k + 1)) * Real.exp W
            = r ^ k * (r * (W ^ (k + 1) * Real.exp W)) := by ring
          _ < r ^ k * δ := mul_lt_mul_of_pos_left hmul_bound hrk_pos
      linarith
  exact hzero_all n hn

/-- Parity bump: for a palindromic list `L`, if `prodCoeff H L j = (j!⁻¹) • S^j` for all
`j < 2 * k` (`k ≥ 1`), then it also holds at `j = 2 * k`. -/
theorem prodCoeff_even_bump {m : ℕ} (H : Fin m → Matrix ι ι ℂ) (S : Matrix ι ι ℂ)
    {L : List (Fin m × ℝ)} (hpal : L.reverse = L) {k : ℕ} (hk : 1 ≤ k)
    (hprev : ∀ j < 2 * k, prodCoeff H L j = ((j.factorial : ℂ)⁻¹) • S ^ j) :
    prodCoeff H L (2 * k) = (((2 * k).factorial : ℂ)⁻¹) • S ^ (2 * k) := by
  have hsumL := prodCoeff_palindrome_sum_zero H hpal (n := 2 * k) (by omega)
  -- Compare with the binomial identity `∑_{a+b=2k} (-1)^a / (a! b!) = (1 - 1)^(2k) / (2k)! = 0`!
  have hsumS : ∑ p ∈ Finset.antidiagonal (2 * k),
      ((-1 : ℂ) ^ p.1 • (((p.1.factorial : ℂ)⁻¹) • S ^ p.1)) *
        (((p.2.factorial : ℂ)⁻¹) • S ^ p.2) = 0 := by
    have hbinom : ∑ p ∈ Finset.antidiagonal (2 * k),
        (-1 : ℂ) ^ p.1 * (p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹ = 0 := by
      have hfac_ne : ((2 * k).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h0 : ((-1 : ℂ) + 1) ^ (2 * k) / ((2 * k).factorial : ℂ) = 0 := by
        rw [neg_add_cancel, zero_pow (by omega), zero_div]
      rw [← h0, add_pow, Finset.sum_div, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (-1 : ℂ) ^ a * (a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hchoose : ((2 * k).choose j : ℂ) =
          ((2 * k).factorial : ℂ) / ((j.factorial : ℂ) * ((2 * k - j).factorial : ℂ)) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial hj_le
        have hcast : ((2 * k).choose j : ℂ) * (j.factorial : ℂ) * ((2 * k - j).factorial : ℂ) =
            ((2 * k).factorial : ℂ) := by exact_mod_cast hnat
        have hj_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hnj_ne : ((2 * k - j).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hj_ne, hnj_ne]
        linear_combination hcast
      rw [one_pow, mul_one, hchoose]
      have hj_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnj_ne : ((2 * k - j).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfac_ne, hj_ne, hnj_ne]
    calc ∑ p ∈ Finset.antidiagonal (2 * k),
            ((-1 : ℂ) ^ p.1 • (((p.1.factorial : ℂ)⁻¹) • S ^ p.1)) *
              (((p.2.factorial : ℂ)⁻¹) • S ^ p.2)
        = (∑ p ∈ Finset.antidiagonal (2 * k),
            (-1 : ℂ) ^ p.1 * (p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) • S ^ (2 * k) := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hadd : p.1 + p.2 = 2 * k := Finset.mem_antidiagonal.mp hp
          rw [smul_smul, smul_mul_smul_comm, ← pow_add, hadd, mul_assoc]
      _ = 0 := by rw [hbinom, zero_smul]
  -- Subtract `hsumS` from `hsumL`: all interior terms `0 < p.1 < 2k` cancel!
  have hdiff : ∑ p ∈ Finset.antidiagonal (2 * k),
      (((-1 : ℂ) ^ p.1 • prodCoeff H L p.1) * prodCoeff H L p.2 -
        ((-1 : ℂ) ^ p.1 • (((p.1.factorial : ℂ)⁻¹) • S ^ p.1)) *
          (((p.2.factorial : ℂ)⁻¹) • S ^ p.2)) = 0 := by
    rw [Finset.sum_sub_distrib, hsumL, hsumS, sub_self]
  have hmem0 : (0, 2 * k) ∈ Finset.antidiagonal (2 * k) :=
    Finset.mem_antidiagonal.mpr (zero_add _)
  have hmem1 : (2 * k, 0) ∈ (Finset.antidiagonal (2 * k)).erase (0, 2 * k) :=
    Finset.mem_erase.mpr ⟨by intro h; have := congrArg Prod.fst h; omega,
      Finset.mem_antidiagonal.mpr (add_zero _)⟩
  rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmem1] at hdiff
  have hinter : ∑ p ∈ ((Finset.antidiagonal (2 * k)).erase (0, 2 * k)).erase (2 * k, 0),
      (((-1 : ℂ) ^ p.1 • prodCoeff H L p.1) * prodCoeff H L p.2 -
        ((-1 : ℂ) ^ p.1 • (((p.1.factorial : ℂ)⁻¹) • S ^ p.1)) *
          (((p.2.factorial : ℂ)⁻¹) • S ^ p.2)) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hne1 : p ≠ (2 * k, 0) := (Finset.mem_erase.mp hp).1
    have hp' := (Finset.mem_erase.mp hp).2
    have hne0 : p ≠ (0, 2 * k) := (Finset.mem_erase.mp hp').1
    have hadd : p.1 + p.2 = 2 * k := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp').2
    have hp1_lt : p.1 < 2 * k := by
      by_contra hge
      exact hne1 (Prod.ext (by omega) (by omega))
    have hp2_lt : p.2 < 2 * k := by
      by_contra hge
      exact hne0 (Prod.ext (by omega) (by omega))
    rw [hprev p.1 hp1_lt, hprev p.2 hp2_lt, sub_self]
  rw [hinter, add_zero] at hdiff
  have heven : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  simp only [pow_zero, one_smul, prodCoeff_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_mul, mul_one, heven] at hdiff
  have h2 : (2 : ℂ) • (prodCoeff H L (2 * k) - (((2 * k).factorial : ℂ)⁻¹) • S ^ (2 * k)) = 0 := by
    rw [two_smul]
    exact hdiff
  have hsub0 : prodCoeff H L (2 * k) - (((2 * k).factorial : ℂ)⁻¹) • S ^ (2 * k) = 0 :=
    (smul_eq_zero.mp h2).resolve_left (by norm_num)
  exact sub_eq_zero.mp hsub0


/-- Characterization of `evalExpProduct` via `evalExpProductScaled`. -/
theorem evalExpProduct_eq_scaled {m : ℕ} (H : Fin m → Matrix ι ι ℂ) (L : List (Fin m × ℝ)) :
    evalExpProduct H L = evalExpProductScaled H L (-Complex.I) := by
  unfold evalExpProduct
  rfl

/-- Empty exponential product equals `1`. -/
@[simp]
theorem evalExpProduct_nil {m : ℕ} (H : Fin m → Matrix ι ι ℂ) :
    evalExpProduct H ([] : List (Fin m × ℝ)) = 1 := by
  unfold evalExpProduct evalExpProductScaled
  rfl

/-- Cons step for `evalExpProduct`. -/
@[simp]
theorem evalExpProduct_cons {m : ℕ} (H : Fin m → Matrix ι ι ℂ) (p : Fin m × ℝ)
    (L : List (Fin m × ℝ)) :
    evalExpProduct H (p :: L) =
      NormedSpace.exp ((-Complex.I * (p.2 : ℂ)) • H p.1) * evalExpProduct H L := by
  unfold evalExpProduct evalExpProductScaled
  rfl

/-- Every exponential product of Hermitian Hamiltonians is unitary. -/
theorem evalExpProduct_mem_unitaryGroup {m : ℕ} {H : Fin m → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) (L : List (Fin m × ℝ)) :
    evalExpProduct H L ∈ Matrix.unitaryGroup ι ℂ := by
  simpa [evalExpProduct] using evalExpProductScaled_mem_unitaryGroup hH L 1

end ExpProduct

end Papers.arxiv_2408_10553
