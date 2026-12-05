module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Lanoiselée, Gianni Pagnini, Agnieszka
   Wyłomańska, "Super-resolved anomalous diffusion: deciphering the joint distribution of
   anomalous exponent and diffusion coefficient", arXiv:2410.18133 (v1),
   https://arxiv.org/abs/2410.18133, DOI: https://doi.org/10.1103/y5pn-5ynd. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2410_18133.Basic

import PaperLib.Order.Partition.Pairing
import PaperLib.Probability.Moments.Isserlis
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Grebenkov Quadratic Form and Gaussian TAMSD Moments

Matrix representation `M_N(τ) = Y_Nᵀ R_τ Y_N` of the discrete time-averaged mean-squared
displacement (TAMSD), exact expectation and covariance of centered multivariate Gaussian quadratic
forms via Isserlis' theorem, and the fractional Brownian motion EAMSD identity
`⟨M_N(τ)⟩ = 2 D (τ Δt)^α`.

## Main declarations

- `grebenkovMult` and `grebenkovMult_eq_indicator`: diagonal multiplicity `m_k` of the Grebenkov
  matrix `R_τ` and its unified indicator representation.
- `grebenkovMatrix` and `grebenkovMatrix_isSymm`: the symmetric Grebenkov matrix `R_τ`.
- `tamsd_eq_quadraticForm` and `tamsd_eq_dotProduct_mulVec`: quadratic-form representation
  `M_N(τ) = ∑_{i, j} X_i R_τ(i, j) X_j = Xᵀ R_τ X`.
- `integral_quadForm_multivariateGaussian_zero` and `covariance_quadForm_multivariateGaussian_zero`:
  expectation `Tr(A S)` and covariance `2 Tr(S A S B)` of quadratic forms in a centered
  multivariate Gaussian vector `N(0, S)`.
- `mean_tamsd_multivariateGaussian` and `cov_tamsd_multivariateGaussian`: exact expectation
  `Tr(R_τ Σ)` and covariance `2 Tr(Σ R_i Σ R_j)` of the TAMSD for a centered Gaussian trajectory
  with covariance matrix `Σ`.
- `integral_tamsd_fractionalBrownian`: exact EAMSD identity `⟨M_N(τ)⟩ = 2 D (τ Δt)^α` for
  fractional Brownian motion with Hurst parameter `H = α / 2`.

## Source correspondence

- `grebenkovMult`, `grebenkovMatrix`, `tamsd_eq_quadraticForm`: `eq:Rmatrix` and lines 688–712 of
  `main_arXiv_Final_2col.tex`.
- `mean_tamsd_multivariateGaussian`, `cov_tamsd_multivariateGaussian`:
  `eq:mean_TAMSD_with_noise_supp` and `eq:covar_TAMSD_fBm_noise_supp` (lines 718–725).
- `integral_tamsd_fractionalBrownian`: ergodic EAMSD identity at line 203.

## Formalization Notes

None (all results in this module are formalized under standard Lean axioms).
-/

namespace Papers.arxiv_2410_18133

open Finset MeasureTheory Matrix ProbabilityTheory WithLp
open scoped BigOperators NNReal

public section

/-! ### 1. Grebenkov Matrix Representation of TAMSD -/

/-- Diagonal multiplicity `m_{k+1}` in the Grebenkov matrix `R_τ` for an `N`-step trajectory at lag
`τ` (`0`-indexed `k : ℕ`, corresponding to 1-based index `k + 1`). -/
def grebenkovMult (N τ k : ℕ) : ℝ :=
  if τ ≤ N / 2 then
    if k + 1 ≤ τ ∨ N - τ < k + 1 then 1 else 2
  else
    if k + 1 ≤ N - τ ∨ τ < k + 1 then 1 else 0

/-- Unfolding lemma for `grebenkovMult`. -/
theorem grebenkovMult_def (N τ k : ℕ) :
    grebenkovMult N τ k =
      if τ ≤ N / 2 then
        if k + 1 ≤ τ ∨ N - τ < k + 1 then 1 else 2
      else
        if k + 1 ≤ N - τ ∨ τ < k + 1 then 1 else 0 := by
  unfold grebenkovMult; rfl

/-- Unified indicator decomposition of `grebenkovMult` valid across both `τ ≤ N / 2` and
`N / 2 < τ` whenever `0 < τ < N` and `k : Fin N`. -/
theorem grebenkovMult_eq_indicator {N τ : ℕ} (hτN : τ < N) (k : Fin N) :
    grebenkovMult N τ k.1 =
      (if k.1 < N - τ then 1 else 0) + (if τ ≤ k.1 then 1 else 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + τ := ⟨N - τ, (Nat.sub_add_cancel hτN.le).symm⟩
  have hk : k.1 < m + τ := k.2
  rw [grebenkovMult_def]
  simp only [Nat.add_sub_cancel]
  by_cases hhalf : τ ≤ (m + τ) / 2
  · have h2 : 2 * τ ≤ m + τ := by omega
    simp only [hhalf, ↓reduceIte]
    split_ifs <;> first | omega | norm_num
  · have h2 : m + τ < 2 * τ := by omega
    simp only [hhalf, ↓reduceIte]
    split_ifs <;> first | omega | norm_num

/-- The Grebenkov matrix `R_τ` of size `N × N` at integer lag `τ` (`0 < τ < N`), defined by
`R_τ(i, j) = (N - τ)⁻¹ (m_i δ_{i,j} - δ_{|i - j|, τ})`, and `0` outside `0 < τ < N`. -/
noncomputable def grebenkovMatrix (N τ : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  if 0 < τ ∧ τ < N then
    Matrix.of fun i j : Fin N ↦
      ((N - τ : ℕ) : ℝ)⁻¹ *
        ((if i = j then grebenkovMult N τ i.1 else 0) -
          (if i.1 + τ = j.1 ∨ j.1 + τ = i.1 then 1 else 0))
  else
    0

/-- Unfolding lemma for `grebenkovMatrix`. -/
theorem grebenkovMatrix_def (N τ : ℕ) :
    grebenkovMatrix N τ =
      if 0 < τ ∧ τ < N then
        Matrix.of fun i j : Fin N ↦
          ((N - τ : ℕ) : ℝ)⁻¹ *
            ((if i = j then grebenkovMult N τ i.1 else 0) -
              (if i.1 + τ = j.1 ∨ j.1 + τ = i.1 then 1 else 0))
      else
        0 := by
  unfold grebenkovMatrix; rfl

/-- Entry formula for `grebenkovMatrix` in the valid lag range `0 < τ ∧ τ < N`. -/
theorem grebenkovMatrix_of_lt {N τ : ℕ} (hτ0 : 0 < τ) (hτN : τ < N) (i j : Fin N) :
    grebenkovMatrix N τ i j =
      ((N - τ : ℕ) : ℝ)⁻¹ *
        ((if i = j then grebenkovMult N τ i.1 else 0) -
          (if i.1 + τ = j.1 ∨ j.1 + τ = i.1 then 1 else 0)) := by
  rw [grebenkovMatrix_def]
  simp [hτ0, hτN]

/-- `grebenkovMatrix` vanishes outside `0 < τ ∧ τ < N`. -/
theorem grebenkovMatrix_of_not_lt {N τ : ℕ} (h : ¬ (0 < τ ∧ τ < N)) :
    grebenkovMatrix N τ = 0 := by
  rw [grebenkovMatrix_def]
  simp [h]

/-- The Grebenkov matrix `R_τ` is symmetric for every `N` and `τ`. -/
theorem grebenkovMatrix_isSymm (N τ : ℕ) : (grebenkovMatrix N τ).IsSymm := by
  ext i j
  by_cases h : 0 < τ ∧ τ < N
  · simp only [Matrix.transpose_apply, grebenkovMatrix_of_lt h.1 h.2]
    congr 1
    have hdiag : (if j = i then grebenkovMult N τ j.1 else 0) =
        (if i = j then grebenkovMult N τ i.1 else 0) := by
      split_ifs with h1 h2 h2
      · subst h1; rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rfl
    have hoff : (if j.1 + τ = i.1 ∨ i.1 + τ = j.1 then (1 : ℝ) else 0) =
        if i.1 + τ = j.1 ∨ j.1 + τ = i.1 then 1 else 0 := by
      split_ifs <;> first | omega | rfl
    rw [hdiag, hoff]
  · simp [grebenkovMatrix_of_not_lt h]

private lemma sum_indicator_lt_mul {N τ : ℕ} (hτN : τ < N) (f : Fin N → ℝ) :
    (∑ i : Fin N, (if i.1 < N - τ then (1 : ℝ) else 0) * f i) =
      ∑ n : Fin (N - τ), f ⟨n.1, by omega⟩ := by
  let emb : Fin (N - τ) ↪ Fin N :=
    ⟨fun n ↦ ⟨n.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (Fin (N - τ))).map emb))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change (if n.1 < N - τ then (1 : ℝ) else 0) * f ⟨n.1, by omega⟩ = f ⟨n.1, by omega⟩
    simp [n.2]
  · intro i _ hi
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists] at hi
    have hge : ¬ (i : ℕ) < N - τ := fun hlt ↦ hi ⟨i.1, hlt⟩ (Fin.ext rfl)
    simp [hge]

private lemma sum_indicator_ge_mul {N τ : ℕ} (hτN : τ < N) (f : Fin N → ℝ) :
    (∑ i : Fin N, (if τ ≤ i.1 then (1 : ℝ) else 0) * f i) =
      ∑ n : Fin (N - τ), f ⟨n.1 + τ, by omega⟩ := by
  let emb : Fin (N - τ) ↪ Fin N :=
    ⟨fun n ↦ ⟨n.1 + τ, by omega⟩, fun a b h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
  rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (Fin (N - τ))).map emb))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change (if τ ≤ n.1 + τ then (1 : ℝ) else 0) * f ⟨n.1 + τ, by omega⟩ =
      f ⟨n.1 + τ, by omega⟩
    have hle : τ ≤ n.1 + τ := Nat.le_add_left τ n.1
    simp [hle]
  · intro i _ hi
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists] at hi
    have hlt : ¬ τ ≤ i.1 := by
      intro hge
      refine hi ⟨i.1 - τ, by omega⟩ ?_
      change (⟨i.1 - τ + τ, by omega⟩ : Fin N) = i
      ext
      dsimp
      exact Nat.sub_add_cancel hge
    simp [hlt]

/-- Exact quadratic-form representation `M_N(τ) = ∑_{i, j} X_i R_τ(i, j) X_j` of the discrete
TAMSD for `0 < τ < N`. -/
theorem tamsd_eq_quadraticForm {N τ : ℕ} (hτ0 : 0 < τ) (hτN : τ < N) (X : Fin N → ℝ) :
    tamsd X τ = ∑ i : Fin N, ∑ j : Fin N, X i * grebenkovMatrix N τ i j * X j := by
  rw [tamsd_of_lt X hτ0 hτN]
  have hquad :
      (∑ i : Fin N, ∑ j : Fin N, X i * grebenkovMatrix N τ i j * X j) =
        ((N - τ : ℕ) : ℝ)⁻¹ *
          ((∑ i : Fin N, grebenkovMult N τ i.1 * X i ^ 2) -
            ∑ i : Fin N, ∑ j : Fin N,
              X i * (if i.1 + τ = j.1 ∨ j.1 + τ = i.1 then 1 else 0) * X j) := by
    simp_rw [grebenkovMatrix_of_lt hτ0 hτN]
    have hterm : ∀ i j : Fin N,
        X i * (((N - τ : ℕ) : ℝ)⁻¹ *
          ((if i = j then grebenkovMult N τ i.1 else 0) -
            (if i.1 + τ = j.1 ∨ j.1 + τ = i.1 then 1 else 0))) * X j =
          ((N - τ : ℕ) : ℝ)⁻¹ *
            ((if i = j then grebenkovMult N τ i.1 * X i ^ 2 else 0) -
              X i * (if i.1 + τ = j.1 ∨ j.1 + τ = i.1 then 1 else 0) * X j) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, add_eq_left, Nat.ne_of_gt hτ0, or_self, sub_zero]
        ring
      · simp [hij]; split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hdiag :
      (∑ i : Fin N, grebenkovMult N τ i.1 * X i ^ 2) =
        (∑ n : Fin (N - τ), X ⟨n.1, by omega⟩ ^ 2) +
          ∑ n : Fin (N - τ), X ⟨n.1 + τ, by omega⟩ ^ 2 := by
    simp_rw [grebenkovMult_eq_indicator hτN, add_mul, Finset.sum_add_distrib]
    rw [sum_indicator_lt_mul hτN (fun i ↦ X i ^ 2),
      sum_indicator_ge_mul hτN (fun i ↦ X i ^ 2)]
  have hoff_one :
      (∑ i : Fin N, ∑ j : Fin N, X i * (if i.1 + τ = j.1 then 1 else 0) * X j) =
        ∑ n : Fin (N - τ), X ⟨n.1, by omega⟩ * X ⟨n.1 + τ, by omega⟩ := by
    have hinner : ∀ i : Fin N,
        (∑ j : Fin N, X i * (if i.1 + τ = j.1 then 1 else 0) * X j) =
          if hlt : i.1 < N - τ then X i * X ⟨i.1 + τ, Nat.lt_sub_iff_add_lt.mp hlt⟩ else 0 := by
      intro i
      by_cases hlt : i.1 < N - τ
      · have hlt' : i.1 + τ < N := Nat.lt_sub_iff_add_lt.mp hlt
        have huniq : ∀ j : Fin N, i.1 + τ = j.1 ↔ j = ⟨i.1 + τ, hlt'⟩ := by
          intro j; constructor
          · intro h; exact Fin.ext h.symm
          · intro h; exact (Fin.mk.inj h).symm
        simp_rw [huniq]
        simp [hlt]
      · have hge : N ≤ i.1 + τ := Nat.not_lt.mp (mt Nat.lt_sub_iff_add_lt.mpr hlt)
        have hnone : ∀ j : Fin N, ¬ i.1 + τ = j.1 := by
          intro j h; have hj : j.1 < N := j.2; omega
        simp [hlt, hnone]
    simp_rw [hinner]
    let emb : Fin (N - τ) ↪ Fin N :=
      ⟨fun n ↦ ⟨n.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (Fin (N - τ))).map emb))]
    · simp only [Finset.sum_map]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      change (if hlt : n.1 < N - τ then
          X ⟨n.1, by omega⟩ * X ⟨n.1 + τ, Nat.lt_sub_iff_add_lt.mp hlt⟩ else 0) =
        X ⟨n.1, by omega⟩ * X ⟨n.1 + τ, by omega⟩
      simp [n.2]
    · intro i _ hi
      simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists] at hi
      have hge : ¬ i.1 < N - τ := fun hlt ↦ hi ⟨i.1, hlt⟩ (Fin.ext rfl)
      simp [hge]
  have hoff :
      (∑ i : Fin N, ∑ j : Fin N,
          X i * (if i.1 + τ = j.1 ∨ j.1 + τ = i.1 then 1 else 0) * X j) =
        2 * ∑ n : Fin (N - τ), X ⟨n.1, by omega⟩ * X ⟨n.1 + τ, by omega⟩ := by
    have hsplit : ∀ i j : Fin N,
        X i * (if i.1 + τ = j.1 ∨ j.1 + τ = i.1 then (1 : ℝ) else 0) * X j =
          X i * (if i.1 + τ = j.1 then 1 else 0) * X j +
            X j * (if j.1 + τ = i.1 then 1 else 0) * X i := by
      intro i j
      split_ifs <;> first | omega | ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap :
        (∑ i : Fin N, ∑ j : Fin N, X j * (if j.1 + τ = i.1 then 1 else 0) * X i) =
          ∑ j : Fin N, ∑ i : Fin N, X j * (if j.1 + τ = i.1 then 1 else 0) * X i :=
      Finset.sum_comm
    rw [hswap, hoff_one, two_mul]
  rw [hquad, hdiag, hoff]
  congr 1
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Matrix-vector form `M_N(τ) = Xᵀ R_τ X` of the quadratic-form TAMSD identity. -/
theorem tamsd_eq_dotProduct_mulVec {N τ : ℕ} (hτ0 : 0 < τ) (hτN : τ < N) (X : Fin N → ℝ) :
    tamsd X τ = star X ⬝ᵥ (grebenkovMatrix N τ *ᵥ X) := by
  rw [tamsd_eq_quadraticForm hτ0 hτN X]
  simp only [dotProduct, star_trivial, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### 2. Centered Gaussian Quadratic-Form Moments via Isserlis' Theorem -/

private lemma integrable_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_two_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasLaw_id_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) :
    HasLaw (fun x : EuclideanSpace ℝ ι ↦ toLp 2 (fun i ↦ x i))
      (multivariateGaussian 0 S) (multivariateGaussian 0 S) := by
  have hid : (fun x : EuclideanSpace ℝ ι ↦ toLp 2 (fun i ↦ x i)) = id := by
    ext x i; rfl
  rw [hid]
  exact ⟨aemeasurable_id, Measure.map_id⟩

/-- Integrability of any quadratic form `x ↦ ∑_{i, j} x_i A_{i, j} x_j` under
`multivariateGaussian 0 S`. -/
theorem integrable_quadForm_multivariateGaussian_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S A : Matrix ι ι ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, ∑ j : ι, x i * A i j * x j)
      (multivariateGaussian 0 S) := by
  refine integrable_sum_fun _ fun i _ ↦ integrable_sum_fun _ fun j _ ↦ ?_
  have hprod : Integrable (fun x : EuclideanSpace ℝ ι ↦ x i * x j) (multivariateGaussian 0 S) := by
    simpa [Fin.prod_univ_two] using
      integrable_prod_eval_multivariateGaussian_zero S (Finset.univ : Finset (Fin 2)) ![i, j]
  simpa [mul_assoc, mul_left_comm, mul_comm] using hprod.const_mul (A i j)

/-- `L²`-integrability (`MemLp _ 2`) of any quadratic form under `multivariateGaussian 0 S`. -/
theorem memLp_quadForm_multivariateGaussian_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S A : Matrix ι ι ℝ) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, ∑ j : ι, x i * A i j * x j) 2
      (multivariateGaussian 0 S) := by
  refine memLp_two_sum_fun _ fun i _ ↦ memLp_two_sum_fun _ fun j _ ↦ ?_
  have hsq : Integrable (fun x : EuclideanSpace ℝ ι ↦ (x i * x j) ^ 2)
      (multivariateGaussian 0 S) := by
    have h4 := integrable_prod_eval_multivariateGaussian_zero S
      (Finset.univ : Finset (Fin 4)) ![i, j, i, j]
    refine h4.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hmem : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i * x j) 2 (multivariateGaussian 0 S) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr hsq
  have hrew : (fun x : EuclideanSpace ℝ ι ↦ x i * A i j * x j) =
      fun x : EuclideanSpace ℝ ι ↦ A i j * (x i * x j) := by
    ext x; ring
  rw [hrew]
  exact hmem.const_mul (A i j)

/-- Expectation of a quadratic form in a centered multivariate Gaussian vector `N(0, S)`:
`𝔼[xᵀ A x] = Tr(A S)`. -/
theorem integral_quadForm_multivariateGaussian_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (A : Matrix ι ι ℝ) :
    ∫ x : EuclideanSpace ℝ ι, (∑ i : ι, ∑ j : ι, x i * A i j * x j)
      ∂(multivariateGaussian 0 S) = Matrix.trace (A * S) := by
  have hSsymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.1
  have hpair : ∀ i j : ι,
      ∫ x : EuclideanSpace ℝ ι, x i * x j ∂(multivariateGaussian 0 S) = S i j :=
    integral_mul_of_hasLaw_multivariateGaussian_zero (hasLaw_id_multivariateGaussian S) hS
  have hint : ∀ i j : ι,
      Integrable (fun x : EuclideanSpace ℝ ι ↦ x i * A i j * x j) (multivariateGaussian 0 S) := by
    intro i j
    have hp : Integrable (fun x : EuclideanSpace ℝ ι ↦ x i * x j) (multivariateGaussian 0 S) := by
      simpa [Fin.prod_univ_two] using
        integrable_prod_eval_multivariateGaussian_zero S (Finset.univ : Finset (Fin 2)) ![i, j]
    simpa [mul_assoc, mul_left_comm, mul_comm] using hp.const_mul (A i j)
  rw [integral_sum_fun _ fun i _ ↦ integrable_sum_fun _ fun j _ ↦ hint i j]
  simp_rw [integral_sum_fun _ fun j _ ↦ hint _ j]
  have hterm : ∀ i j : ι,
      (∫ x : EuclideanSpace ℝ ι, x i * A i j * x j ∂(multivariateGaussian 0 S)) =
        A i j * S j i := by
    intro i j
    have hrew : (fun x : EuclideanSpace ℝ ι ↦ x i * A i j * x j) =
        fun x : EuclideanSpace ℝ ι ↦ A i j * (x i * x j) := by
      ext x; ring
    rw [hrew, integral_const_mul, hpair i j, hSsymm.apply j i]
  simp_rw [hterm, Matrix.trace, Matrix.diag, Matrix.mul_apply]

private lemma sum_isPairing_pair_fin_four {u v : Fin 4} (huv : u ≠ v)
    {K : Fin 4 → Fin 4 → ℝ} (hsym : ∀ x y, K x y = K y x) :
    (∑ P ∈ Finset.univ.filter (fun P : Finpartition ({u, v} : Finset (Fin 4)) ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight K B) = K u v := by
  rw [Finpartition.sum_filter_isPairing_eq_sum_erase (Finset.mem_insert_self u {v})
    (pairBlockWeight K)]
  have herase1 : ({u, v} : Finset (Fin 4)).erase u = {v} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    grind
  rw [herase1, Finset.sum_singleton, pairBlockWeight_pair huv (hsym u v), Finset.erase_singleton]
  have hemp :
      (Finset.univ.filter fun Q : Finpartition (∅ : Finset (Fin 4)) ↦ Q.IsPairing) =
        {Finpartition.empty (Finset (Fin 4))} := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    obtain rfl : Q = Finpartition.empty (Finset (Fin 4)) := by
      ext B
      simp [Finpartition.parts_eq_empty_iff.mpr rfl]
    simp [Finpartition.isPairing_iff]
  have hemp_sum :
      (∑ Q ∈ Finset.univ.filter (fun Q : Finpartition (∅ : Finset (Fin 4)) ↦ Q.IsPairing),
        ∏ B ∈ Q.parts, pairBlockWeight K B) = 1 := by
    rw [hemp, Finset.sum_singleton]
    simp
  rw [hemp_sum, mul_one]

/-- Four-point Isserlis identity for centered multivariate Gaussians:
`𝔼[x_a x_b x_c x_d] = S_{ab} S_{cd} + S_{ac} S_{bd} + S_{ad} S_{bc}`. -/
theorem integral_prod_four_eval_multivariateGaussian_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (a b c d : ι) :
    ∫ x : EuclideanSpace ℝ ι, x a * x b * x c * x d ∂(multivariateGaussian 0 S) =
      S a b * S c d + S a c * S b d + S a d * S b c := by
  have hSsymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.1
  set K : Fin 4 → Fin 4 → ℝ := fun u v ↦ S (![a, b, c, d] u) (![a, b, c, d] v)
  have hKsym : ∀ u v, K u v = K v u := fun u v ↦ hSsymm.apply _ _
  have h4 :
      ∫ x : EuclideanSpace ℝ ι,
          (∏ u ∈ (Finset.univ : Finset (Fin 4)), x (![a, b, c, d] u))
            ∂(multivariateGaussian 0 S) =
        ∑ P ∈ Finset.univ.filter
            (fun P : Finpartition (Finset.univ : Finset (Fin 4)) ↦ P.IsPairing),
          ∏ B ∈ P.parts, pairBlockWeight K B :=
    integral_prod_eval_multivariateGaussian_zero hS (Finset.univ : Finset (Fin 4)) ![a, b, c, d]
  have hlhs :
      (fun x : EuclideanSpace ℝ ι ↦ ∏ u ∈ (Finset.univ : Finset (Fin 4)), x (![a, b, c, d] u)) =
        fun x : EuclideanSpace ℝ ι ↦ x a * x b * x c * x d := by
    ext x
    simp [Fin.prod_univ_four]
  rw [hlhs] at h4
  rw [h4, Finpartition.sum_filter_isPairing_eq_sum_erase (Finset.mem_univ (0 : Fin 4))
    (pairBlockWeight K)]
  have herase0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  rw [herase0, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have h01 : ({1, 2, 3} : Finset (Fin 4)).erase 1 = {2, 3} := by decide
  have h02 : ({1, 2, 3} : Finset (Fin 4)).erase 2 = {1, 3} := by decide
  have h03 : ({1, 2, 3} : Finset (Fin 4)).erase 3 = {1, 2} := by decide
  have hterm1 :
      pairBlockWeight K {0, 1} *
        (∑ Q ∈ Finset.univ.filter
            (fun Q : Finpartition (({1, 2, 3} : Finset (Fin 4)).erase 1) ↦ Q.IsPairing),
          ∏ B ∈ Q.parts, pairBlockWeight K B) = K 0 1 * K 2 3 := by
    rw [h01, pairBlockWeight_pair (by decide : (0 : Fin 4) ≠ 1) (hKsym 0 1),
      sum_isPairing_pair_fin_four (by decide : (2 : Fin 4) ≠ 3) hKsym]
  have hterm2 :
      pairBlockWeight K {0, 2} *
        (∑ Q ∈ Finset.univ.filter
            (fun Q : Finpartition (({1, 2, 3} : Finset (Fin 4)).erase 2) ↦ Q.IsPairing),
          ∏ B ∈ Q.parts, pairBlockWeight K B) = K 0 2 * K 1 3 := by
    rw [h02, pairBlockWeight_pair (by decide : (0 : Fin 4) ≠ 2) (hKsym 0 2),
      sum_isPairing_pair_fin_four (by decide : (1 : Fin 4) ≠ 3) hKsym]
  have hterm3 :
      pairBlockWeight K {0, 3} *
        (∑ Q ∈ Finset.univ.filter
            (fun Q : Finpartition (({1, 2, 3} : Finset (Fin 4)).erase 3) ↦ Q.IsPairing),
          ∏ B ∈ Q.parts, pairBlockWeight K B) = K 0 3 * K 1 2 := by
    rw [h03, pairBlockWeight_pair (by decide : (0 : Fin 4) ≠ 3) (hKsym 0 3),
      sum_isPairing_pair_fin_four (by decide : (1 : Fin 4) ≠ 2) hKsym]
  rw [hterm1, hterm2, hterm3]
  simp only [K, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Covariance of two symmetric quadratic forms in a centered multivariate Gaussian vector
`N(0, S)`: `Cov(xᵀ A x, xᵀ B x) = 2 Tr(S A S B)`. -/
theorem covariance_quadForm_multivariateGaussian_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    cov[fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, ∑ j : ι, x i * A i j * x j,
        fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, ∑ j : ι, x i * B i j * x j;
        multivariateGaussian 0 S] =
      2 * Matrix.trace (S * A * S * B) := by
  have hSsymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.1
  let μ := multivariateGaussian 0 S
  let fA : EuclideanSpace ℝ ι → ℝ := fun x ↦ ∑ i : ι, ∑ j : ι, x i * A i j * x j
  let fB : EuclideanSpace ℝ ι → ℝ := fun x ↦ ∑ k : ι, ∑ l : ι, x k * B k l * x l
  rw [covariance_eq_sub (memLp_quadForm_multivariateGaussian_zero S A)
    (memLp_quadForm_multivariateGaussian_zero S B)]
  have hint4 : ∀ i j k l : ι,
      Integrable (fun x : EuclideanSpace ℝ ι ↦ A i j * B k l * (x i * x j * x k * x l)) μ := by
    intro i j k l
    have h4 : Integrable (fun x : EuclideanSpace ℝ ι ↦ x i * x j * x k * x l) μ := by
      simpa [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        integrable_prod_eval_multivariateGaussian_zero S
          (Finset.univ : Finset (Fin 4)) ![i, j, k, l]
    exact h4.const_mul (A i j * B k l)
  have hprod : (∫ x, (fA * fB) x ∂μ) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        A i j * B k l * (S i j * S k l + S i k * S j l + S i l * S j k) := by
    have hrew : (fA * fB) = fun x : EuclideanSpace ℝ ι ↦
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, A i j * B k l * (x i * x j * x k * x l) := by
      ext x
      simp only [Pi.mul_apply, fA, fB, Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hrew,
      integral_sum_fun _ fun i _ ↦ integrable_sum_fun _ fun j _ ↦
        integrable_sum_fun _ fun k _ ↦ integrable_sum_fun _ fun l _ ↦ hint4 i j k l]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sum_fun _ fun j _ ↦ integrable_sum_fun _ fun k _ ↦
      integrable_sum_fun _ fun l _ ↦ hint4 i j k l]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_sum_fun _ fun k _ ↦ integrable_sum_fun _ fun l _ ↦ hint4 i j k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_sum_fun _ fun l _ ↦ hint4 i j k l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul, integral_prod_four_eval_multivariateGaussian_zero hS i j k l]
  have hmeanA : (∫ x, fA x ∂μ) = Matrix.trace (A * S) :=
    integral_quadForm_multivariateGaussian_zero hS A
  have hmeanB : (∫ x, fB x ∂μ) = Matrix.trace (B * S) :=
    integral_quadForm_multivariateGaussian_zero hS B
  have hterm1 :
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, A i j * B k l * (S i j * S k l)) =
        Matrix.trace (A * S) * Matrix.trace (B * S) := by
    have hA_tr : Matrix.trace (A * S) = ∑ i : ι, ∑ j : ι, A i j * S i j := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hSsymm.apply j i]
    have hB_tr : Matrix.trace (B * S) = ∑ k : ι, ∑ l : ι, B k l * S k l := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hSsymm.apply l k]
    rw [hA_tr, hB_tr, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hterm2 :
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, A i j * B k l * (S i k * S j l)) =
        Matrix.trace (S * A * S * B) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul,
      ← Fintype.sum_prod_type']
    let e : (ι × ι × ι × ι) ≃ (ι × ι × ι × ι) :=
      { toFun p := ⟨p.2.2.2, p.2.2.1, p.1, p.2.1⟩
        invFun q := ⟨q.2.2.1, q.2.2.2, q.2.1, q.1⟩
        left_inv p := by rcases p with ⟨i, j, k, l⟩; rfl
        right_inv q := by rcases q with ⟨l, k, i, j⟩; rfl }
    refine Fintype.sum_equiv e _ _ fun p ↦ ?_
    rcases p with ⟨i, j, k, l⟩
    dsimp [e]
    rw [hSsymm.apply l j, hA.apply j i]
    ring
  have hterm3 :
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, A i j * B k l * (S i l * S j k)) =
        Matrix.trace (S * A * S * B) := by
    have hkl :
        (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, A i j * B k l * (S i l * S j k)) =
          ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, A i j * B k l * (S i k * S j l) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hB.apply l k]
    rw [hkl, hterm2]
  have hsplit :
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
          A i j * B k l * (S i j * S k l + S i k * S j l + S i l * S j k)) =
        (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, A i j * B k l * (S i j * S k l)) +
          (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, A i j * B k l * (S i k * S j l)) +
          (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, A i j * B k l * (S i l * S j k)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hprod, hmeanA, hmeanB, hsplit, hterm1, hterm2, hterm3]
  ring

/-- Exact expectation `⟨M_N(τ)⟩ = Tr(R_τ S)` of the discrete TAMSD for a centered multivariate
Gaussian trajectory `N(0, S)` (`0 < τ < N`). -/
theorem mean_tamsd_multivariateGaussian {N τ : ℕ} (hτ0 : 0 < τ) (hτN : τ < N)
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef) :
    ∫ x : EuclideanSpace ℝ (Fin N), tamsd (fun n : Fin N ↦ x n) τ
      ∂(multivariateGaussian 0 S) = Matrix.trace (grebenkovMatrix N τ * S) := by
  simp_rw [tamsd_eq_quadraticForm hτ0 hτN]
  exact integral_quadForm_multivariateGaussian_zero hS (grebenkovMatrix N τ)

/-- Exact covariance `Λ_{i, j} = Cov(M_N(i), M_N(j)) = 2 Tr(S R_i S R_j)` of the discrete TAMSD
at lags `0 < i, j < N` for a centered multivariate Gaussian trajectory `N(0, S)`. -/
theorem cov_tamsd_multivariateGaussian {N i j : ℕ} (hi0 : 0 < i) (hiN : i < N)
    (hj0 : 0 < j) (hjN : j < N) {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef) :
    cov[fun x : EuclideanSpace ℝ (Fin N) ↦ tamsd (fun n : Fin N ↦ x n) i,
        fun x : EuclideanSpace ℝ (Fin N) ↦ tamsd (fun n : Fin N ↦ x n) j;
        multivariateGaussian 0 S] =
      2 * Matrix.trace (S * grebenkovMatrix N i * S * grebenkovMatrix N j) := by
  simp_rw [tamsd_eq_quadraticForm hi0 hiN, tamsd_eq_quadraticForm hj0 hjN]
  exact covariance_quadForm_multivariateGaussian_zero hS
    (grebenkovMatrix_isSymm N i) (grebenkovMatrix_isSymm N j)

/-! ### 3. Fractional Brownian Motion EAMSD Identity -/

/-- Exact EAMSD identity `⟨M_N(τ)⟩ = 2 D (τ Δt)^α` for a discrete trajectory
`X_n(ω) = √(2 D) B_{n Δt}(ω)` sampled from fractional Brownian motion `B` with Hurst exponent
`H = α / 2` (`0 < α`, `0 ≤ D`, `0 < Δt`, `0 < τ < N`). -/
theorem integral_tamsd_fractionalBrownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} {α D dt : ℝ}
    (hB : IsFractionalBrownianMotion (α / 2) B P)
    (hα0 : 0 < α) (hD : 0 ≤ D) (hdt : 0 < dt)
    {N τ : ℕ} (hτ0 : 0 < τ) (hτN : τ < N) :
    ∫ ω, tamsd (fun n : Fin N ↦ Real.sqrt (2 * D) * B ((n.1 : ℝ≥0) * ⟨dt, hdt.le⟩) ω) τ ∂P =
      eamsd D α ((τ : ℝ) * dt) := by
  let step : ℝ≥0 := ⟨dt, hdt.le⟩
  have hH_ne : α / 2 ≠ 0 := by linarith
  have h2D : 0 ≤ 2 * D := by linarith
  have hint_term : ∀ n : Fin (N - τ),
      Integrable
        (fun ω ↦ (Real.sqrt (2 * D) * B (((n.1 + τ : ℕ) : ℝ≥0) * step) ω -
          Real.sqrt (2 * D) * B ((n.1 : ℝ≥0) * step) ω) ^ 2) P := by
    intro n
    have hsq : Integrable
        (fun ω ↦ (B (((n.1 + τ : ℕ) : ℝ≥0) * step) ω - B ((n.1 : ℝ≥0) * step) ω) ^ 2) P :=
      (hB.isGaussianProcess.hasGaussianLaw_sub
        (s := ((n.1 + τ : ℕ) : ℝ≥0) * step) (t := (n.1 : ℝ≥0) * step)).memLp_two.integrable_sq
    have hrew :
        (fun ω ↦ (Real.sqrt (2 * D) * B (((n.1 + τ : ℕ) : ℝ≥0) * step) ω -
          Real.sqrt (2 * D) * B ((n.1 : ℝ≥0) * step) ω) ^ 2) =
          fun ω ↦ (2 * D) *
            (B (((n.1 + τ : ℕ) : ℝ≥0) * step) ω - B ((n.1 : ℝ≥0) * step) ω) ^ 2 := by
      ext ω
      have hfactor :
          Real.sqrt (2 * D) * B (((n.1 + τ : ℕ) : ℝ≥0) * step) ω -
            Real.sqrt (2 * D) * B ((n.1 : ℝ≥0) * step) ω =
            Real.sqrt (2 * D) *
              (B (((n.1 + τ : ℕ) : ℝ≥0) * step) ω - B ((n.1 : ℝ≥0) * step) ω) := by ring
      rw [hfactor, mul_pow, Real.sq_sqrt h2D]
    rw [hrew]
    exact hsq.const_mul (2 * D)
  have hrew_tamsd :
      (fun ω ↦ tamsd (fun n : Fin N ↦ Real.sqrt (2 * D) * B ((n.1 : ℝ≥0) * step) ω) τ) =
        fun ω ↦ ((N - τ : ℕ) : ℝ)⁻¹ *
          ∑ n : Fin (N - τ),
            (Real.sqrt (2 * D) * B (((n.1 + τ : ℕ) : ℝ≥0) * step) ω -
              Real.sqrt (2 * D) * B ((n.1 : ℝ≥0) * step) ω) ^ 2 := by
    ext ω
    exact tamsd_of_lt _ hτ0 hτN
  change ∫ ω, tamsd (fun n : Fin N ↦ Real.sqrt (2 * D) * B ((n.1 : ℝ≥0) * step) ω) τ ∂P = _
  rw [hrew_tamsd, integral_const_mul, integral_sum_fun _ fun n _ ↦ hint_term n]
  have heach : ∀ n : Fin (N - τ),
      (∫ ω, (Real.sqrt (2 * D) * B (((n.1 + τ : ℕ) : ℝ≥0) * step) ω -
        Real.sqrt (2 * D) * B ((n.1 : ℝ≥0) * step) ω) ^ 2 ∂P) =
        eamsd D α ((τ : ℝ) * dt) := by
    intro n
    have hrew :
        (fun ω ↦ (Real.sqrt (2 * D) * B (((n.1 + τ : ℕ) : ℝ≥0) * step) ω -
          Real.sqrt (2 * D) * B ((n.1 : ℝ≥0) * step) ω) ^ 2) =
          fun ω ↦ (2 * D) *
            (B (((n.1 + τ : ℕ) : ℝ≥0) * step) ω - B ((n.1 : ℝ≥0) * step) ω) ^ 2 := by
      ext ω
      have hfactor :
          Real.sqrt (2 * D) * B (((n.1 + τ : ℕ) : ℝ≥0) * step) ω -
            Real.sqrt (2 * D) * B ((n.1 : ℝ≥0) * step) ω =
            Real.sqrt (2 * D) *
              (B (((n.1 + τ : ℕ) : ℝ≥0) * step) ω - B ((n.1 : ℝ≥0) * step) ω) := by ring
      rw [hfactor, mul_pow, Real.sq_sqrt h2D]
    rw [hrew, integral_const_mul,
      hB.integral_sub_sq hH_ne ((n.1 : ℝ≥0) * step) (((n.1 + τ : ℕ) : ℝ≥0) * step)]
    have hdiff :
        ((((n.1 + τ : ℕ) : ℝ≥0) * step : ℝ≥0) : ℝ) - (((n.1 : ℝ≥0) * step : ℝ≥0) : ℝ) =
          (τ : ℝ) * dt := by
      change (((n.1 + τ : ℕ) : ℝ) * dt) - ((n.1 : ℝ) * dt) = (τ : ℝ) * dt
      push_cast
      ring
    have hexp : 2 * (α / 2) = α := by ring
    rw [hdiff, hexp, abs_of_nonneg (by positivity : 0 ≤ (τ : ℝ) * dt), eamsd_def]
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsub_ne : ((N - τ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hsub_ne]

end

end Papers.arxiv_2410_18133
