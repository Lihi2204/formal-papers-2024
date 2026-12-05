module

/- Source paper attribution (adapted work):
   Title: "Arbitrarily Finely Divisible Matrices"
   Authors: Priyanka Joshi, Helena Šmigoc (2024)
   Source: arXiv:2409.11125 (https://arxiv.org/abs/2409.11125)
   Copyright © 2024 Priyanka Joshi, Helena Šmigoc.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (CC BY 4.0, Section 5).
   Adaptation: Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import Papers.arxiv_2409_11125.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Example 7.2: Rank-Two Matrix with Infinitely Many Stochastic Root Limits (`arXiv:2409.11125`)

Formalization of Example 7.2 (`\label{ex:rank2}`, `AFDmatrices.tex`, lines 1276–1350) of
Priyanka Joshi and Helena Šmigoc, *Arbitrarily Finely Divisible Matrices* (`arXiv:2409.11125`),
inside `namespace Papers.arxiv_2409_11125` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Rank-2 parametric matrix `ex72A lam`** (`w^T = (3/8, 5/8)`, `v^T = (1/2, 1/2)`, `α = 1`):
   - Row-stochasticity for `lam ∈ [-1, 1]`, multiplicative semigroup law
     `ex72A lam₁ * ex72A lam₂ = ex72A (lam₁ * lam₂)`, and powers
     `(ex72A lam) ^ c = ex72A (lam ^ c)`.
2. **Two-parameter bipartite limit family `ex72LI beta gamma`**:
   - Row-stochasticity for `beta ∈ [0, 1]` and `gamma ∈ [0, 3/4]`, stationary distribution
     `(3/8, 5/8, 1/2, 1/2)`, and block-product determinant identity
     `det (L_{12}(beta) * L_{21}(gamma)) = (2 * beta - 1) * (8 * gamma - 3) / 5`.
   - Jordan normal form `T(gamma)⁻¹ * ex72LI (1/2) gamma * T(gamma) = diag(1, -1) ⊕ J₂(0)` for
     `gamma ≠ 3/8`.
3. **Explicit `2c`-th root family `ex72B lam gamma c` and infinitude of `L_+(A(lam))`**:
   - For `0 < lam < 1` and every `gamma ∈ [0, 3/4]`, `ex72B lam gamma c ∈ rowStochastic ℝ (Fin 4)`
     for `1 ≤ c`, `(ex72B lam gamma c) ^ (2 * c) = ex72A lam`, and
     `Tendsto (fun n ↦ ex72B lam gamma (n + 1)) atTop (𝓝 (ex72LI (1/2) gamma))`, proving
     `ex72LI (1/2) gamma ∈ stochasticRootLimits (ex72A lam)` for all `gamma ∈ [0, 3/4]` and
     `(stochasticRootLimits (ex72A lam)).Infinite`.

## Main declarations

* `ex72A`, `ex72A_mem_rowStochastic`, `ex72A_mul`, `ex72A_pow`
* `ex72L12`, `ex72L21`, `ex72LI`, `ex72LI_mem_rowStochastic`,
  `det_ex72L12_mul_ex72L21`, `ex72T`, `ex72T_conj_ex72LI`
* `ex72B`, `ex72B_mem_rowStochastic`, `ex72B_sq`, `ex72B_pow_two_mul`,
  `tendsto_ex72B`, `ex72LI_mem_stochasticRootLimits`, `infinite_stochasticRootLimits_ex72A`

## Source correspondence

Corresponds to `AFDmatrices.tex` (`arXiv:2409.11125`), Example 7.2
(`\label{ex:rank2}`, lines 1276–1350).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix
open scoped Matrix Topology

namespace Papers.arxiv_2409_11125

/-! ### 1. Rank-two matrix family `A(λ)` of Example 7.2 -/

section RankTwoMatrixA

/-- `4 × 4` rank-two stochastic matrix `A(λ)` of Example 7.2 with
`w^T = (3/8, 5/8)`, `v^T = (1/2, 1/2)`, and `α = 1`. -/
noncomputable def ex72A (lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (16 : ℝ)⁻¹ • Matrix.of
    ![![3 * (1 + lam), 5 * (1 + lam), 4 * (1 - lam), 4 * (1 - lam)],
      ![3 * (1 + lam), 5 * (1 + lam), 4 * (1 - lam), 4 * (1 - lam)],
      ![3 * (1 - lam), 5 * (1 - lam), 4 * (1 + lam), 4 * (1 + lam)],
      ![3 * (1 - lam), 5 * (1 - lam), 4 * (1 + lam), 4 * (1 + lam)]]

/-- `ex72A lam ∈ rowStochastic ℝ (Fin 4)` for `lam ∈ [-1, 1]`. -/
theorem ex72A_mem_rowStochastic {lam : ℝ} (hlo : -1 ≤ lam) (hhi : lam ≤ 1) :
    ex72A lam ∈ rowStochastic ℝ (Fin 4) := by
  rw [mem_rowStochastic]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [ex72A] <;> nlinarith
  · ext i; fin_cases i <;>
      simp [ex72A, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Multiplicative semigroup law `ex72A lam₁ * ex72A lam₂ = ex72A (lam₁ * lam₂)`. -/
theorem ex72A_mul (lam₁ lam₂ : ℝ) :
    ex72A lam₁ * ex72A lam₂ = ex72A (lam₁ * lam₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex72A, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Power law `(ex72A lam) ^ c = ex72A (lam ^ c)` for `1 ≤ c`. -/
theorem ex72A_pow (lam : ℝ) {c : ℕ} (hc : 1 ≤ c) :
    (ex72A lam) ^ c = ex72A (lam ^ c) := by
  induction c, hc using Nat.le_induction with
  | base => simp
  | succ c hc ih => rw [pow_succ, ih, ex72A_mul, pow_succ]

end RankTwoMatrixA

/-! ### 2. Two-parameter limit family `L_I(β, γ)` and Jordan form -/

section TwoParameterLimitFamily

/-- Top-right `2 × 2` block `L_{12}(β)` of `L_I(β, γ)` in Example 7.2. -/
noncomputable def ex72L12 (beta : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![beta, 1 - beta],
      ![4 / 5 - 3 * beta / 5, 3 * beta / 5 + 1 / 5]]

/-- Bottom-left `2 × 2` block `L_{21}(γ)` of `L_I(β, γ)` in Example 7.2. -/
noncomputable def ex72L21 (gamma : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![gamma, 1 - gamma],
      ![3 / 4 - gamma, gamma + 1 / 4]]

/-- Two-parameter bipartite limit family `L_I(β, γ)` in Example 7.2
(`AFDmatrices.tex`, line 1299). -/
noncomputable def ex72LI (beta gamma : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, 0, beta, 1 - beta],
      ![0, 0, 4 / 5 - 3 * beta / 5, 3 * beta / 5 + 1 / 5],
      ![gamma, 1 - gamma, 0, 0],
      ![3 / 4 - gamma, gamma + 1 / 4, 0, 0]]

/-- `ex72LI beta gamma ∈ rowStochastic ℝ (Fin 4)` for `beta ∈ [0, 1]` and `gamma ∈ [0, 3/4]`. -/
theorem ex72LI_mem_rowStochastic {beta gamma : ℝ}
    (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 3 / 4) :
    ex72LI beta gamma ∈ rowStochastic ℝ (Fin 4) := by
  rw [mem_rowStochastic]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [ex72LI] <;> linarith
  · ext i; fin_cases i <;>
      simp [ex72LI, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Determinant identity `det (L_{12}(β) * L_{21}(γ)) = (2β - 1)(8γ - 3) / 5`
(`AFDmatrices.tex`, line 1298). -/
theorem det_ex72L12_mul_ex72L21 (beta gamma : ℝ) :
    (ex72L12 beta * ex72L21 gamma).det = (2 * beta - 1) * (8 * gamma - 3) / 5 := by
  rw [Matrix.det_mul, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [ex72L12, ex72L21, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Similarity matrix `T(γ)` reducing `L_I(1/2, γ)` to `diag(1, -1) ⊕ J₂(0)` for `γ ≠ 3/8`
(`AFDmatrices.tex`, line 1302). -/
noncomputable def ex72T (gamma : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![1, 1, 0, -5 / (8 * gamma - 3)],
      ![1, 1, 0, 3 / (8 * gamma - 3)],
      ![1, -1, -1, 0],
      ![1, -1, 1, 0]]

/-- Jordan normal form `diag(1, -1) ⊕ J₂(0)` of `L_I(1/2, γ)` for `γ ≠ 3/8`
(`AFDmatrices.tex`, lines 1310–1317). -/
def ex72Jordan : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![1, 0, 0, 0],
      ![0, -1, 0, 0],
      ![0, 0, 0, 1],
      ![0, 0, 0, 0]]

/-- Explicit inverse `T(γ)⁻¹` of `ex72T gamma` for `8 * γ - 3 ≠ 0`. -/
noncomputable def ex72TInv (gamma : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (16 : ℝ)⁻¹ • Matrix.of
    ![![3, 5, 4, 4],
      ![3, 5, -4, -4],
      ![0, 0, -8, 8],
      ![-2 * (8 * gamma - 3), 2 * (8 * gamma - 3), 0, 0]]

/-- For `8 * γ - 3 ≠ 0`, `T(γ)` is invertible and
`T(γ)⁻¹ * L_I(1/2, γ) * T(γ) = diag(1, -1) ⊕ J₂(0)` (`AFDmatrices.tex`, lines 1310–1317). -/
theorem ex72T_conj_ex72LI {gamma : ℝ} (hgamma : 8 * gamma - 3 ≠ 0) :
    IsUnit (ex72T gamma) ∧
      (ex72T gamma)⁻¹ * ex72LI (1 / 2) gamma * ex72T gamma = ex72Jordan := by
  have hmul_inv : ex72T gamma * ex72TInv gamma = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex72T, ex72TInv, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hgamma] <;> ring
  have hinv_mul : ex72TInv gamma * ex72T gamma = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex72T, ex72TInv, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hgamma] <;> ring
  have hinv_eq : (ex72T gamma)⁻¹ = ex72TInv gamma := Matrix.inv_eq_right_inv hmul_inv
  refine ⟨⟨⟨ex72T gamma, ex72TInv gamma, hmul_inv, hinv_mul⟩, rfl⟩, ?_⟩
  rw [hinv_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex72LI, ex72T, ex72TInv, ex72Jordan, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [hgamma] <;> ring

end TwoParameterLimitFamily

/-! ### 3. Explicit `2c`-th root family `B_c(γ)` and infinitude of `L_+(A(λ))` -/

section ExplicitRootsAndInfinitude

/-- Explicit `2c`-th stochastic root `B_c(γ)` of `A(λ)` (`AFDmatrices.tex`, line 1339). -/
noncomputable def ex72B (lam gamma : ℝ) (c : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let eta := lam ^ ((1 : ℝ) / (2 * (c : ℝ)))
  (16 : ℝ)⁻¹ • Matrix.of
    ![![3 * (1 - eta), 5 * (1 - eta), 4 * (1 + eta), 4 * (1 + eta)],
      ![3 * (1 - eta), 5 * (1 - eta), 4 * (1 + eta), 4 * (1 + eta)],
      ![8 * (1 + eta) * gamma, 8 * (1 + eta) * (1 - gamma), 4 * (1 - eta), 4 * (1 - eta)],
      ![8 * (1 + eta) * (3 / 4 - gamma), 8 * (1 + eta) * (gamma + 1 / 4),
        4 * (1 - eta), 4 * (1 - eta)]]

/-- `ex72B lam gamma c ∈ rowStochastic ℝ (Fin 4)` for `0 < lam < 1`, `gamma ∈ [0, 3/4]`, and
`1 ≤ c`. -/
theorem ex72B_mem_rowStochastic {lam gamma : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 3 / 4) {c : ℕ} (hc : 1 ≤ c) :
    ex72B lam gamma c ∈ rowStochastic ℝ (Fin 4) := by
  have heta_pos : 0 < lam ^ ((c : ℝ)⁻¹ * 2⁻¹) := Real.rpow_pos_of_pos hlam0 _
  have heta_le : lam ^ ((c : ℝ)⁻¹ * 2⁻¹) ≤ 1 :=
    Real.rpow_le_one hlam0.le hlam1.le (by positivity)
  rw [mem_rowStochastic]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [ex72B] <;> nlinarith
  · ext i; fin_cases i <;>
      simp [ex72B, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- `(ex72B lam gamma c) ^ 2 = ex72A (lam ^ ((1 : ℝ) / c))` for `0 < lam` and `1 ≤ c`. -/
theorem ex72B_sq {lam : ℝ} (hlam : 0 < lam) (gamma : ℝ) {c : ℕ} (hc : 1 ≤ c) :
    (ex72B lam gamma c) ^ 2 = ex72A (lam ^ ((1 : ℝ) / (c : ℝ))) := by
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heta_sq : (lam ^ ((1 : ℝ) / (2 * (c : ℝ)))) ^ 2 = lam ^ ((1 : ℝ) / (c : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
    congr 1; push_cast; field_simp [hc_ne]
  have hsq_poly : ∀ eta : ℝ,
      ((16 : ℝ)⁻¹ • Matrix.of
        ![![3 * (1 - eta), 5 * (1 - eta), 4 * (1 + eta), 4 * (1 + eta)],
          ![3 * (1 - eta), 5 * (1 - eta), 4 * (1 + eta), 4 * (1 + eta)],
          ![8 * (1 + eta) * gamma, 8 * (1 + eta) * (1 - gamma), 4 * (1 - eta), 4 * (1 - eta)],
          ![8 * (1 + eta) * (3 / 4 - gamma), 8 * (1 + eta) * (gamma + 1 / 4),
            4 * (1 - eta), 4 * (1 - eta)]]) ^ 2 = ex72A (eta ^ 2) := by
    intro eta
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ex72A, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  rw [ex72B, hsq_poly, heta_sq]

/-- `(ex72B lam gamma c) ^ (2 * c) = ex72A lam` for `0 < lam` and `1 ≤ c`
(`AFDmatrices.tex`, line 1331). -/
theorem ex72B_pow_two_mul {lam : ℝ} (hlam : 0 < lam) (gamma : ℝ) {c : ℕ} (hc : 1 ≤ c) :
    (ex72B lam gamma c) ^ (2 * c) = ex72A lam := by
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [pow_mul, ex72B_sq hlam gamma hc, ex72A_pow _ hc, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
  have hexp : (1 : ℝ) / (c : ℝ) * (c : ℝ) = 1 := one_div_mul_cancel hc_ne
  rw [hexp, Real.rpow_one]

/-- `lim_{c → ∞} B_c(γ) = L_I(1/2, γ)` for `0 < lam` and every `gamma : ℝ`
(`AFDmatrices.tex`, line 1331). -/
theorem tendsto_ex72B {lam : ℝ} (hlam : 0 < lam) (gamma : ℝ) :
    Tendsto (fun n : ℕ ↦ ex72B lam gamma (n + 1)) atTop (𝓝 (ex72LI (1 / 2) gamma)) := by
  have hc_top : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hzero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hc_top.const_mul_atTop zero_lt_two)
  have heta : Tendsto (fun n : ℕ ↦ lam ^ ((1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 1) := by
    have hr := (Real.continuousAt_const_rpow hlam.ne').tendsto.comp hzero
    simpa [Function.comp_def, Real.rpow_zero] using hr
  let f : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun eta ↦
    (16 : ℝ)⁻¹ • Matrix.of
      ![![3 * (1 - eta), 5 * (1 - eta), 4 * (1 + eta), 4 * (1 + eta)],
        ![3 * (1 - eta), 5 * (1 - eta), 4 * (1 + eta), 4 * (1 + eta)],
        ![8 * (1 + eta) * gamma, 8 * (1 + eta) * (1 - gamma), 4 * (1 - eta), 4 * (1 - eta)],
        ![8 * (1 + eta) * (3 / 4 - gamma), 8 * (1 + eta) * (gamma + 1 / 4),
          4 * (1 - eta), 4 * (1 - eta)]]
  have hf_cont : Continuous f := by
    refine (continuous_const : Continuous fun _ : ℝ ↦ (16 : ℝ)⁻¹).smul
      (continuous_matrix fun i j ↦ ?_)
    fin_cases i <;> fin_cases j <;> dsimp <;> continuity
  have hf_one : f 1 = ex72LI (1 / 2) gamma := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f, ex72LI] <;> ring
  have hlim :
      Tendsto (fun n : ℕ ↦ f (lam ^ ((1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))))) atTop (𝓝 (f 1)) :=
    (hf_cont.tendsto (1 : ℝ)).comp heta
  rw [hf_one] at hlim
  simpa [f, ex72B] using hlim

/-- Every `L_I(1/2, γ)` with `γ ∈ [0, 3/4]` belongs to `L_+(A(λ))` for `0 < λ < 1`
(`AFDmatrices.tex`, line 1301). -/
theorem ex72LI_mem_stochasticRootLimits {lam gamma : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 3 / 4) :
    ex72LI (1 / 2) gamma ∈ stochasticRootLimits (ex72A lam) :=
  mem_rootLimits_of_tendsto_atTop
    (c := fun n : ℕ ↦ 2 * (n + 1)) (B := fun n : ℕ ↦ ex72B lam gamma (n + 1))
    (Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by omega⟩)
    (fun n ↦ by omega)
    (fun n ↦ ex72B_mem_rowStochastic hlam0 hlam1 hg0 hg1 (by omega))
    (fun n ↦ ex72B_pow_two_mul hlam0 gamma (by omega))
    (tendsto_ex72B hlam0 gamma)

/-- Consequently, `L_+(A(λ))` is infinite for `0 < λ < 1` (`AFDmatrices.tex`, line 1233 &
Example 7.2). -/
theorem infinite_stochasticRootLimits_ex72A {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (stochasticRootLimits (ex72A lam)).Infinite := by
  have hinj : Set.InjOn (fun gamma : ℝ ↦ ex72LI (1 / 2) gamma) (Set.Icc 0 (3 / 4)) := by
    intro g₁ _ g₂ _ h
    have h20 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 2 0) h
    simpa [ex72LI] using h20
  have himg_sub : (fun gamma : ℝ ↦ ex72LI (1 / 2) gamma) '' Set.Icc 0 (3 / 4) ⊆
      stochasticRootLimits (ex72A lam) := by
    rintro _ ⟨gamma, ⟨hg0, hg1⟩, rfl⟩
    exact ex72LI_mem_stochasticRootLimits hlam0 hlam1 hg0 hg1
  exact ((Set.Icc_infinite (by norm_num : (0 : ℝ) < 3 / 4)).image hinj).mono himg_sub

end ExplicitRootsAndInfinitude

end Papers.arxiv_2409_11125
