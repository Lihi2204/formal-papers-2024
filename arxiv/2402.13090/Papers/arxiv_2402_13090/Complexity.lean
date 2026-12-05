module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Schmitz, Manuel Schaller, Matthias
   Voigt, Karl Worthmann, "Fast and memory-efficient optimization for large-scale data-driven
   predictive control", arXiv:2402.13090 (v1), https://arxiv.org/abs/2402.13090. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2402_13090.MemoryScaling

import Mathlib.Analysis.Asymptotics.Theta

/-!
# DFT Stage Costs and Asymptotic Arithmetic Complexity of Matrix-Free DeePC

This module formalizes the circulant-DFT stage costs and single-parameter Table 2 asymptotic
complexity bounds from Section 3.2 (`\label{sec:dft}` and `\label{tab:2}`, `main.tex`, lines
252–290) of Philipp Schmitz, Manuel Schaller, Matthias Voigt, and Karl Worthmann, *"Fast and
memory-efficient optimization for large-scale data-driven predictive control"*
(`arXiv:2402.13090v1`):

1. **Circulant-DFT stage costs and DeePC matrix-vector cost models**: three-stage circulant
   evaluation costs (`invDftStageCost`, `symbolDiagStageCost`, `dftSignalCost`), asymptotic
   dominance of the Kronecker DFT stage (`circulantFactorStages_isTheta_dftSignalCost`), and the
   parameterized DeePC $\mathcal{S} z$ cost models (`dftMatVecCost`, `naiveFactoredCost`,
   `precomputedMatVecCost`).
2. **Table 2 single-parameter asymptotic complexity and horizon speedup**: all nine
   `Asymptotics.IsBigO` and sharp `Asymptotics.IsTheta` complexity entries across $n \to \infty$,
   $m \to \infty$, and $L \to \infty$, together with strict `=o[Filter.atTop]` horizon speedups
   (`dftMatVecCost_isLittleO_naiveFactoredCost_horizon`,
   `dftMatVecCost_isLittleO_precomputedMatVecCost_horizon`).

## Main declarations

- `Papers.«arxiv-2402.13090».invDftStageCost`, `Papers.«arxiv-2402.13090».symbolDiagStageCost`,
  `Papers.«arxiv-2402.13090».dftSignalCost`,
  `Papers.«arxiv-2402.13090».circulantFactorStages_isTheta_dftSignalCost`,
  `Papers.«arxiv-2402.13090».dftMatVecCost`, `Papers.«arxiv-2402.13090».naiveFactoredCost`,
  `Papers.«arxiv-2402.13090».precomputedMatVecCost`.
- `Papers.«arxiv-2402.13090».dftMatVecCost_isBigO_state`,
  `Papers.«arxiv-2402.13090».dftMatVecCost_isBigO_input`,
  `Papers.«arxiv-2402.13090».dftMatVecCost_isBigO_horizon`,
  `Papers.«arxiv-2402.13090».naiveFactoredCost_isBigO_state`,
  `Papers.«arxiv-2402.13090».naiveFactoredCost_isBigO_input`,
  `Papers.«arxiv-2402.13090».naiveFactoredCost_isBigO_horizon`,
  `Papers.«arxiv-2402.13090».precomputedMatVecCost_isBigO_state`,
  `Papers.«arxiv-2402.13090».precomputedMatVecCost_isBigO_input`,
  `Papers.«arxiv-2402.13090».precomputedMatVecCost_isBigO_horizon`,
  `Papers.«arxiv-2402.13090».dftMatVecCost_isLittleO_naiveFactoredCost_horizon`,
  `Papers.«arxiv-2402.13090».dftMatVecCost_isLittleO_precomputedMatVecCost_horizon`.

## Source correspondence

In `main.tex` (`arXiv:2402.13090v1`), Section 3.2:
- Circulant-DFT stage costs and DeePC cost formulas (`main.tex:252–273`): `invDftStageCost`,
  `symbolDiagStageCost`, `dftSignalCost`, `circulantFactorStages_isBigO_dftSignalCost`,
  `dftMatVecCost`, `naiveFactoredCost`, `precomputedMatVecCost`.
- Table 2 asymptotic comparison (`\label{tab:2}`, `main.tex:274–290`): `dftMatVecCost_isBigO_*`,
  `naiveFactoredCost_isBigO_*`, `precomputedMatVecCost_isBigO_*`, and `IsTheta` / `IsLittleO`
  counterparts.
-/

@[expose] public section

namespace Papers.arxiv_2402_13090

/-! ### 1. Asymptotic comparison helpers -/

private lemma mul_mul_le_of_nonneg {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (hc₁ : 0 ≤ c₁)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    a₁ * b₁ * c₁ ≤ a₂ * b₂ * c₂ :=
  mul_le_mul (mul_le_mul ha hb hb₁ (ha₁.trans ha)) hc hc₁
    (mul_nonneg (ha₁.trans ha) (hb₁.trans hb))

private lemma isBigO_of_eventually_nonneg_le {f g : ℕ → ℝ} (c : ℝ) (N₀ : ℕ)
    (hf : ∀ k ≥ N₀, 0 ≤ f k) (hg : ∀ k ≥ N₀, 0 ≤ g k) (hle : ∀ k ≥ N₀, f k ≤ c * g k) :
    f =O[Filter.atTop] g := by
  refine Asymptotics.IsBigO.of_bound c (Filter.eventually_atTop.mpr ⟨N₀, fun k hk ↦ ?_⟩)
  rw [Real.norm_of_nonneg (hf k hk), Real.norm_of_nonneg (hg k hk)]
  exact hle k hk

private lemma isTheta_of_eventually_sandwich {f g : ℕ → ℝ} (c₁ c₂ : ℝ) (N₀ : ℕ)
    (hc₁ : 0 < c₁) (hg : ∀ k ≥ N₀, 0 ≤ g k)
    (hlo : ∀ k ≥ N₀, c₁ * g k ≤ f k) (hhi : ∀ k ≥ N₀, f k ≤ c₂ * g k) :
    f =Θ[Filter.atTop] g := by
  have hf : ∀ k ≥ N₀, 0 ≤ f k := fun k hk ↦
    (mul_nonneg hc₁.le (hg k hk)).trans (hlo k hk)
  refine ⟨isBigO_of_eventually_nonneg_le c₂ N₀ hf hg hhi,
    isBigO_of_eventually_nonneg_le c₁⁻¹ N₀ hg hf fun k hk ↦ ?_⟩
  calc
    g k = c₁⁻¹ * (c₁ * g k) := (inv_mul_cancel_left₀ hc₁.ne' (g k)).symm
    _ ≤ c₁⁻¹ * f k := mul_le_mul_of_nonneg_left (hlo k hk) (inv_nonneg.mpr hc₁.le)

private lemma log_sandwich_of_le_mul {a k D : ℕ} (hk2 : 2 ≤ k) (hak : a ≤ k)
    (hlo : k ≤ D) (hhi : D ≤ a * k) :
    0 < Real.log (k : ℝ) ∧
      Real.log (k : ℝ) ≤ Real.log (D : ℝ) ∧
      Real.log (D : ℝ) ≤ 2 * Real.log (k : ℝ) := by
  have hk_one : (1 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two hk2
  have hk_pos : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans hk_one
  have hD_pos : (0 : ℝ) < (D : ℝ) := hk_pos.trans_le (by exact_mod_cast hlo)
  have hD_sq : (D : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hnat : D ≤ k ^ 2 := by
      calc
        D ≤ a * k := hhi
        _ ≤ k * k := Nat.mul_le_mul_right k hak
        _ = k ^ 2 := (sq k).symm
    exact_mod_cast hnat
  refine ⟨Real.log_pos hk_one, Real.log_le_log hk_pos (by exact_mod_cast hlo), ?_⟩
  calc
    Real.log (D : ℝ) ≤ Real.log ((k : ℝ) ^ 2) := Real.log_le_log hD_pos hD_sq
    _ = 2 * Real.log (k : ℝ) := by rw [Real.log_pow]; norm_num

private lemma natCast_mul_log_isLittleO_sq :
    (fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ)) =o[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ 2) := by
  have hlog : (fun k : ℕ ↦ Real.log (k : ℝ)) =o[Filter.atTop] (fun k : ℕ ↦ (k : ℝ)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  simpa [sq] using (Asymptotics.isBigO_refl (fun k : ℕ ↦ (k : ℝ)) Filter.atTop).mul_isLittleO hlog

/-! ### 2. Signal-level circulant-DFT stage costs -/

/-- Arithmetic cost proxy `N * log N` of evaluating the length-`N` inverse discrete Fourier
transform `F⁻¹ *ᵥ v` in the circulant factorization `C = F̃ Λ F⁻¹`. -/
noncomputable def invDftStageCost (N : ℕ) : ℝ :=
  (N : ℝ) * Real.log (N : ℝ)

/-- Arithmetic cost proxy `N * d` of evaluating the `N`-block `d × 1` symbol multiplication
`Λ *ᵥ u` in `C = F̃ Λ F⁻¹`. -/
def symbolDiagStageCost (N d : ℕ) : ℝ :=
  (N : ℝ) * (d : ℝ)

/-- Arithmetic cost proxy `N * d * log N` of evaluating the Kronecker-expanded forward DFT
`(F ⊗ I_d) *ᵥ w` (and overall DFT-based Hankel multiplication) for signal length `N` and channel
dimension `d`. -/
noncomputable def dftSignalCost (N d : ℕ) : ℝ :=
  (N : ℝ) * (d : ℝ) * Real.log (N : ℝ)

/-- Definitional unfolding of `invDftStageCost`. -/
theorem invDftStageCost_def (N : ℕ) :
    invDftStageCost N = (N : ℝ) * Real.log (N : ℝ) :=
  rfl

/-- Definitional unfolding of `symbolDiagStageCost`. -/
theorem symbolDiagStageCost_def (N d : ℕ) :
    symbolDiagStageCost N d = (N : ℝ) * (d : ℝ) :=
  rfl

/-- Definitional unfolding of `dftSignalCost`. -/
theorem dftSignalCost_def (N d : ℕ) :
    dftSignalCost N d = (N : ℝ) * (d : ℝ) * Real.log (N : ℝ) :=
  rfl

@[simp, grind =]
theorem invDftStageCost_zero : invDftStageCost 0 = 0 := by
  simp [invDftStageCost]

@[simp, grind =]
theorem invDftStageCost_one : invDftStageCost 1 = 0 := by
  simp [invDftStageCost]

@[simp, grind =]
theorem symbolDiagStageCost_zero_left (d : ℕ) : symbolDiagStageCost 0 d = 0 := by
  simp [symbolDiagStageCost]

@[simp, grind =]
theorem symbolDiagStageCost_zero_right (N : ℕ) : symbolDiagStageCost N 0 = 0 := by
  simp [symbolDiagStageCost]

@[simp, grind =]
theorem symbolDiagStageCost_one_right (N : ℕ) : symbolDiagStageCost N 1 = N := by
  simp [symbolDiagStageCost]

@[simp, grind =]
theorem dftSignalCost_zero_left (d : ℕ) : dftSignalCost 0 d = 0 := by
  simp [dftSignalCost]

@[simp, grind =]
theorem dftSignalCost_one_left (d : ℕ) : dftSignalCost 1 d = 0 := by
  simp [dftSignalCost]

@[simp, grind =]
theorem dftSignalCost_zero_right (N : ℕ) : dftSignalCost N 0 = 0 := by
  simp [dftSignalCost]

@[simp, grind =]
theorem dftSignalCost_one_right (N : ℕ) : dftSignalCost N 1 = invDftStageCost N := by
  simp [dftSignalCost, invDftStageCost]

/-- For `2 ≤ N`, the inverse-DFT stage cost `N * log N` is strictly positive (with `Real.log`
evaluated strictly inside `(1, ∞)`). -/
theorem invDftStageCost_pos {N : ℕ} (hN : 2 ≤ N) : 0 < invDftStageCost N := by
  rw [invDftStageCost_def]
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two hN
  exact mul_pos (zero_lt_one.trans hN1) (Real.log_pos hN1)

/-- For `2 ≤ N` and `1 ≤ d`, `dftSignalCost N d = N * d * log N` is strictly positive. -/
theorem dftSignalCost_pos {N d : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) : 0 < dftSignalCost N d := by
  rw [dftSignalCost_def]
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two hN
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  exact mul_pos (mul_pos (zero_lt_one.trans hN1) hd0) (Real.log_pos hN1)

/-- For fixed channel dimension `1 ≤ d`, the total three-stage evaluation cost of
`C *ᵥ v = F̃ *ᵥ (Λ *ᵥ (F⁻¹ *ᵥ v))` is asymptotically equivalent (`=Θ[Filter.atTop]`) to the
Kronecker DFT stage cost `dftSignalCost N d = N * d * log N`. -/
theorem circulantFactorStages_isTheta_dftSignalCost {d : ℕ} (hd : 1 ≤ d) :
    (fun N : ℕ ↦ invDftStageCost N + symbolDiagStageCost N d + dftSignalCost N d) =Θ[Filter.atTop]
      (fun N : ℕ ↦ dftSignalCost N d) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine isTheta_of_eventually_sandwich 1 (2 + (Real.log 2)⁻¹) 2 zero_lt_one
    (fun N hN ↦ (dftSignalCost_pos hN hd).le)
    (fun N hN ↦ ?_)
    (fun N hN ↦ ?_)
  · rw [one_mul]
    have hinv_pos : 0 ≤ invDftStageCost N := (invDftStageCost_pos hN).le
    have hsym_nonneg : 0 ≤ symbolDiagStageCost N d := by
      rw [symbolDiagStageCost_def]
      positivity
    linarith
  · have hd_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlogN : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hN)
    have hlog_pos : 0 ≤ Real.log (N : ℝ) := hlog2.le.trans hlogN
    have hinv_le : invDftStageCost N ≤ dftSignalCost N d := by
      rw [invDftStageCost_def, dftSignalCost_def]
      calc
        (N : ℝ) * Real.log (N : ℝ) = (N : ℝ) * 1 * Real.log (N : ℝ) := by ring
        _ ≤ (N : ℝ) * (d : ℝ) * Real.log (N : ℝ) :=
          mul_mul_le_of_nonneg (Nat.cast_nonneg N) zero_le_one hlog_pos le_rfl hd_one le_rfl
    have hsym_le : symbolDiagStageCost N d ≤ (Real.log 2)⁻¹ * dftSignalCost N d := by
      rw [symbolDiagStageCost_def, dftSignalCost_def]
      have hprod_nonneg : 0 ≤ (N : ℝ) * (d : ℝ) := by positivity
      calc
        (N : ℝ) * (d : ℝ) = (Real.log 2)⁻¹ * ((N : ℝ) * (d : ℝ) * Real.log 2) := by
          rw [← mul_assoc, mul_comm (Real.log 2)⁻¹, mul_assoc, inv_mul_cancel₀ hlog2.ne', mul_one]
        _ ≤ (Real.log 2)⁻¹ * ((N : ℝ) * (d : ℝ) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogN hprod_nonneg)
            (inv_nonneg.mpr hlog2.le)
    linarith

/-- For fixed `1 ≤ d`, the combined three-stage circulant evaluation cost is `O(dftSignalCost N d)`
as `N → ∞`. -/
theorem circulantFactorStages_isBigO_dftSignalCost {d : ℕ} (hd : 1 ≤ d) :
    (fun N : ℕ ↦ invDftStageCost N + symbolDiagStageCost N d + dftSignalCost N d) =O[Filter.atTop]
      (fun N : ℕ ↦ dftSignalCost N d) :=
  (circulantFactorStages_isTheta_dftSignalCost hd).isBigO

/-! ### 3. Parameterized DeePC matrix-vector multiplication cost models -/

/-- Parameterized DFT-based matrix-vector multiplication cost
`((L + n) * m + n) * (n + m) * log ((L + n) * m + n)` for `S *ᵥ z` in DeePC. -/
noncomputable def dftMatVecCost (n m L : ℕ) : ℝ :=
  (minPEDecisionDim n m L : ℝ) * ((n + m : ℕ) : ℝ) * Real.log (minPEDecisionDim n m L : ℝ)

/-- Naive factored matrix-vector multiplication cost `L * (n + m) * ((L + n) * m + n)` for
evaluating `S *ᵥ z` sequentially through the Hankel factors. -/
def naiveFactoredCost (n m L : ℕ) : ℝ :=
  (L : ℝ) * ((n + m : ℕ) : ℝ) * (minPEDecisionDim n m L : ℝ)

/-- Dense precomputed matrix-vector multiplication cost `((L + n) * m + n) ^ 2` for evaluating
`S *ᵥ z` from an explicitly assembled matrix `S`. -/
def precomputedMatVecCost (n m L : ℕ) : ℝ :=
  (minPEDecisionDim n m L : ℝ) ^ 2

/-- Definitional unfolding of `dftMatVecCost`. -/
theorem dftMatVecCost_def (n m L : ℕ) :
    dftMatVecCost n m L =
      (minPEDecisionDim n m L : ℝ) * ((n + m : ℕ) : ℝ) * Real.log (minPEDecisionDim n m L : ℝ) :=
  rfl

/-- Definitional unfolding of `naiveFactoredCost`. -/
theorem naiveFactoredCost_def (n m L : ℕ) :
    naiveFactoredCost n m L = (L : ℝ) * ((n + m : ℕ) : ℝ) * (minPEDecisionDim n m L : ℝ) :=
  rfl

/-- Definitional unfolding of `precomputedMatVecCost`. -/
theorem precomputedMatVecCost_def (n m L : ℕ) :
    precomputedMatVecCost n m L = (minPEDecisionDim n m L : ℝ) ^ 2 :=
  rfl

@[simp, grind =]
theorem dftMatVecCost_zero_zero (L : ℕ) : dftMatVecCost 0 0 L = 0 := by
  simp [dftMatVecCost]

@[simp, grind =]
theorem naiveFactoredCost_zero_horizon (n m : ℕ) : naiveFactoredCost n m 0 = 0 := by
  simp [naiveFactoredCost]

@[simp, grind =]
theorem naiveFactoredCost_zero_zero (L : ℕ) : naiveFactoredCost 0 0 L = 0 := by
  simp [naiveFactoredCost]

@[simp, grind =]
theorem precomputedMatVecCost_zero_input (n L : ℕ) :
    precomputedMatVecCost n 0 L = (n : ℝ) ^ 2 := by
  simp [precomputedMatVecCost]

/-- At zero state and input dimensions, `precomputedMatVecCost` vanishes. -/
@[grind =]
theorem precomputedMatVecCost_zero_zero (L : ℕ) : precomputedMatVecCost 0 0 L = 0 := by
  simp [precomputedMatVecCost]

/-- `dftMatVecCost n m L` is `dftSignalCost` evaluated at signal length `minPEDecisionDim n m L`
and combined state-input channel dimension `n + m`. -/
theorem dftMatVecCost_eq_dftSignalCost (n m L : ℕ) :
    dftMatVecCost n m L = dftSignalCost (minPEDecisionDim n m L) (n + m) :=
  rfl

/-- At `N = minPESignalLength n m L`, `precomputedMatVecCost n m L` equals the dense entry count
`(denseMatrixEntryCount N L : ℝ)` whenever `1 ≤ n + m` and `1 ≤ L`. -/
theorem precomputedMatVecCost_eq_denseMatrixEntryCount {n m L : ℕ}
    (hnm : 1 ≤ n + m) (hL : 1 ≤ L) :
    precomputedMatVecCost n m L = (denseMatrixEntryCount (minPESignalLength n m L) L : ℝ) := by
  rw [precomputedMatVecCost_def, denseMatrixEntryCount_minPESignalLength hnm hL, Nat.cast_pow]

/-- Strict positivity of `dftMatVecCost n m L` for `1 ≤ n`, `1 ≤ m`, and `1 ≤ L` (where
`3 ≤ minPEDecisionDim n m L`, keeping `Real.log` strictly inside `(1, ∞)`). -/
theorem dftMatVecCost_pos {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L) :
    0 < dftMatVecCost n m L := by
  rw [dftMatVecCost_eq_dftSignalCost]
  have hD : 2 ≤ minPEDecisionDim n m L :=
    Nat.le_trans (by decide : 2 ≤ 3) (three_le_minPEDecisionDim hn hm hL)
  exact dftSignalCost_pos hD (Nat.le_add_right_of_le hn)

/-- Strict positivity of `naiveFactoredCost n m L` for `1 ≤ n`, `1 ≤ m`, and `1 ≤ L`. -/
theorem naiveFactoredCost_pos {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L) :
    0 < naiveFactoredCost n m L := by
  rw [naiveFactoredCost_def]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hnm_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left hn m
  have hD_pos : (0 : ℝ) < (minPEDecisionDim n m L : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3) (three_le_minPEDecisionDim hn hm hL)
  exact mul_pos (mul_pos hL_pos hnm_pos) hD_pos

/-- Strict positivity of `precomputedMatVecCost n m L` for `1 ≤ n`, `1 ≤ m`, and `1 ≤ L`. -/
theorem precomputedMatVecCost_pos {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L) :
    0 < precomputedMatVecCost n m L := by
  rw [precomputedMatVecCost_def]
  have hD_pos : (0 : ℝ) < (minPEDecisionDim n m L : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3) (three_le_minPEDecisionDim hn hm hL)
  exact pow_pos hD_pos 2

/-- Whenever `1 ≤ m`, `1 ≤ L`, and `2 ≤ minPEDecisionDim n m L`, both `minPEDecisionDim n m L` and
`minPESignalLength n m L` lie in `[2, ∞)` and satisfy
`dftMatVecCost n m L ≤ dftSignalCost (minPESignalLength n m L) (n + m)`. -/
theorem dftMatVecCost_le_dftSignalCost_minPESignalLength {n m L : ℕ}
    (hm : 1 ≤ m) (hL : 1 ≤ L) (hD : 2 ≤ minPEDecisionDim n m L) :
    dftMatVecCost n m L ≤ dftSignalCost (minPESignalLength n m L) (n + m) := by
  rw [dftMatVecCost_def, dftSignalCost_def]
  have hDN : minPEDecisionDim n m L ≤ minPESignalLength n m L :=
    minPEDecisionDim_le_minPESignalLength hm hL
  have hlog :=
    log_sandwich_of_le_mul hD hD hDN (minPESignalLength_le_two_mul_minPEDecisionDim hm hL)
  exact mul_mul_le_of_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) hlog.1.le
    (by exact_mod_cast hDN) le_rfl hlog.2.1

/-- Whenever `1 ≤ m`, `1 ≤ L`, and `2 ≤ minPEDecisionDim n m L`, both `minPEDecisionDim n m L` and
`minPESignalLength n m L` lie in `[2, ∞)` and satisfy
`dftSignalCost (minPESignalLength n m L) (n + m) ≤ 4 * dftMatVecCost n m L`. -/
theorem dftSignalCost_minPESignalLength_le_four_mul_dftMatVecCost {n m L : ℕ}
    (hm : 1 ≤ m) (hL : 1 ≤ L) (hD : 2 ≤ minPEDecisionDim n m L) :
    dftSignalCost (minPESignalLength n m L) (n + m) ≤ 4 * dftMatVecCost n m L := by
  rw [dftSignalCost_def, dftMatVecCost_def]
  have hDN : minPEDecisionDim n m L ≤ minPESignalLength n m L :=
    minPEDecisionDim_le_minPESignalLength hm hL
  have hN2D : minPESignalLength n m L ≤ 2 * minPEDecisionDim n m L :=
    minPESignalLength_le_two_mul_minPEDecisionDim hm hL
  have hlog := log_sandwich_of_le_mul hD hD hDN hN2D
  calc
    (minPESignalLength n m L : ℝ) * ((n + m : ℕ) : ℝ) *
        Real.log (minPESignalLength n m L : ℝ)
      ≤ (2 * (minPEDecisionDim n m L : ℝ)) * ((n + m : ℕ) : ℝ) *
          (2 * Real.log (minPEDecisionDim n m L : ℝ)) :=
        mul_mul_le_of_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hlog.1.le.trans hlog.2.1)
          (by exact_mod_cast hN2D) le_rfl hlog.2.2
    _ = 4 * ((minPEDecisionDim n m L : ℝ) * ((n + m : ℕ) : ℝ) *
          Real.log (minPEDecisionDim n m L : ℝ)) := by
        ring

/-- For fixed `1 ≤ m` and `1 ≤ L`, the signal-level DFT cost at `minPESignalLength n m L` and
`dftMatVecCost n m L` are asymptotically equivalent (`=Θ[Filter.atTop]`) as `n → ∞`. -/
theorem dftSignalCost_minPESignalLength_isTheta_dftMatVecCost_state {m L : ℕ}
    (hm : 1 ≤ m) (hL : 1 ≤ L) :
    (fun n : ℕ ↦ dftSignalCost (minPESignalLength n m L) (n + m)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ dftMatVecCost n m L) := by
  refine isTheta_of_eventually_sandwich 1 4 1 zero_lt_one
    (fun n hn ↦ (dftMatVecCost_pos hn hm hL).le)
    (fun n hn ↦ ?_)
    (fun n hn ↦ ?_)
  · rw [one_mul]
    exact dftMatVecCost_le_dftSignalCost_minPESignalLength hm hL
      (Nat.le_trans (by decide : 2 ≤ 3) (three_le_minPEDecisionDim hn hm hL))
  · exact dftSignalCost_minPESignalLength_le_four_mul_dftMatVecCost hm hL
      (Nat.le_trans (by decide : 2 ≤ 3) (three_le_minPEDecisionDim hn hm hL))

/-- For fixed `1 ≤ m` and `1 ≤ L`, `dftSignalCost (minPESignalLength n m L) (n + m)` is
`O(dftMatVecCost n m L)` as `n → ∞`. -/
theorem dftSignalCost_minPESignalLength_isBigO_dftMatVecCost_state {m L : ℕ}
    (hm : 1 ≤ m) (hL : 1 ≤ L) :
    (fun n : ℕ ↦ dftSignalCost (minPESignalLength n m L) (n + m)) =O[Filter.atTop]
      (fun n : ℕ ↦ dftMatVecCost n m L) :=
  (dftSignalCost_minPESignalLength_isTheta_dftMatVecCost_state hm hL).isBigO

/-- For fixed `1 ≤ L` and any `n : ℕ`, the signal-level DFT cost at `minPESignalLength n m L` and
`dftMatVecCost n m L` are asymptotically equivalent (`=Θ[Filter.atTop]`) as `m → ∞`. -/
theorem dftSignalCost_minPESignalLength_isTheta_dftMatVecCost_input {n L : ℕ} (hL : 1 ≤ L) :
    (fun m : ℕ ↦ dftSignalCost (minPESignalLength n m L) (n + m)) =Θ[Filter.atTop]
      (fun m : ℕ ↦ dftMatVecCost n m L) := by
  refine isTheta_of_eventually_sandwich 1 4 2 zero_lt_one
    (fun m hm ↦ (dftSignalCost_pos (hm.trans (input_le_minPEDecisionDim hL)) (by omega)).le)
    (fun m hm ↦ by
      rw [one_mul]
      exact dftMatVecCost_le_dftSignalCost_minPESignalLength (by omega) hL
        (hm.trans (input_le_minPEDecisionDim hL)))
    (fun m hm ↦
      dftSignalCost_minPESignalLength_le_four_mul_dftMatVecCost (by omega) hL
        (hm.trans (input_le_minPEDecisionDim hL)))

/-- For fixed `1 ≤ L` and any `n : ℕ`, `dftSignalCost (minPESignalLength n m L) (n + m)` is
`O(dftMatVecCost n m L)` as `m → ∞`. -/
theorem dftSignalCost_minPESignalLength_isBigO_dftMatVecCost_input {n L : ℕ} (hL : 1 ≤ L) :
    (fun m : ℕ ↦ dftSignalCost (minPESignalLength n m L) (n + m)) =O[Filter.atTop]
      (fun m : ℕ ↦ dftMatVecCost n m L) :=
  (dftSignalCost_minPESignalLength_isTheta_dftMatVecCost_input hL).isBigO

/-- For fixed `1 ≤ m` and any `n : ℕ`, the signal-level DFT cost at `minPESignalLength n m L` and
`dftMatVecCost n m L` are asymptotically equivalent (`=Θ[Filter.atTop]`) as `L → ∞`. -/
theorem dftSignalCost_minPESignalLength_isTheta_dftMatVecCost_horizon {n m : ℕ} (hm : 1 ≤ m) :
    (fun L : ℕ ↦ dftSignalCost (minPESignalLength n m L) (n + m)) =Θ[Filter.atTop]
      (fun L : ℕ ↦ dftMatVecCost n m L) := by
  refine isTheta_of_eventually_sandwich 1 4 2 zero_lt_one
    (fun L hL ↦ (dftSignalCost_pos (hL.trans (horizon_le_minPEDecisionDim hm)) (by omega)).le)
    (fun L hL ↦ by
      rw [one_mul]
      exact dftMatVecCost_le_dftSignalCost_minPESignalLength hm (by omega)
        (hL.trans (horizon_le_minPEDecisionDim hm)))
    (fun L hL ↦
      dftSignalCost_minPESignalLength_le_four_mul_dftMatVecCost hm (by omega)
        (hL.trans (horizon_le_minPEDecisionDim hm)))

/-- For fixed `1 ≤ m` and any `n : ℕ`, `dftSignalCost (minPESignalLength n m L) (n + m)` is
`O(dftMatVecCost n m L)` as `L → ∞`. -/
theorem dftSignalCost_minPESignalLength_isBigO_dftMatVecCost_horizon {n m : ℕ} (hm : 1 ≤ m) :
    (fun L : ℕ ↦ dftSignalCost (minPESignalLength n m L) (n + m)) =O[Filter.atTop]
      (fun L : ℕ ↦ dftMatVecCost n m L) :=
  (dftSignalCost_minPESignalLength_isTheta_dftMatVecCost_horizon hm).isBigO

/-! ### 4. Table 2 single-parameter complexity bounds and horizon speedup -/

/-- For fixed `1 ≤ m` and `1 ≤ L`, `dftMatVecCost n m L = Θ(n^2 log n)` as `n → ∞`. -/
theorem dftMatVecCost_isTheta_state {m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) :
    (fun n : ℕ ↦ dftMatVecCost n m L) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
  have hsig :
      (fun n : ℕ ↦ dftSignalCost (minPESignalLength n m L) (n + m)) =Θ[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
    let a : ℕ := (m + 1) * (L + 1)
    refine isTheta_of_eventually_sandwich 1 (4 * a) (max a (max 2 m)) zero_lt_one
      (fun n hn ↦ ?_) (fun n hn ↦ ?_) (fun n hn ↦ ?_)
    · have hn2 : 2 ≤ n := (le_max_left 2 m).trans ((le_max_right a _).trans hn)
      have hlog : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two hn2)
      positivity
    · rw [one_mul, dftSignalCost_def]
      have hn2 : 2 ≤ n := (le_max_left 2 m).trans ((le_max_right a _).trans hn)
      have hnN : n ≤ minPESignalLength n m L :=
        (Nat.le_add_left n ((L + n) * m)).trans (minPEDecisionDim_le_minPESignalLength hm hL)
      have hN_hi : minPESignalLength n m L ≤ a * n :=
        minPESignalLength_le_mul_state (by omega)
      have hlog := log_sandwich_of_le_mul hn2 (le_of_max_le_left hn) hnN hN_hi
      calc
        (n : ℝ) ^ 2 * Real.log (n : ℝ) = (n : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by ring
        _ ≤ (minPESignalLength n m L : ℝ) * ((n + m : ℕ) : ℝ) *
              Real.log (minPESignalLength n m L : ℝ) :=
          mul_mul_le_of_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg n) hlog.1.le
            (by exact_mod_cast hnN) (by exact_mod_cast Nat.le_add_right n m) hlog.2.1
    · rw [dftSignalCost_def]
      have hn2 : 2 ≤ n := (le_max_left 2 m).trans ((le_max_right a _).trans hn)
      have hmn : m ≤ n := (le_max_right 2 m).trans ((le_max_right a _).trans hn)
      have hnN : n ≤ minPESignalLength n m L :=
        (Nat.le_add_left n ((L + n) * m)).trans (minPEDecisionDim_le_minPESignalLength hm hL)
      have hN_hi : minPESignalLength n m L ≤ a * n :=
        minPESignalLength_le_mul_state (by omega)
      have hlog := log_sandwich_of_le_mul hn2 (le_of_max_le_left hn) hnN hN_hi
      have hnm_r : ((n + m : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have hnat : n + m ≤ 2 * n := by omega
        exact_mod_cast hnat
      calc
        (minPESignalLength n m L : ℝ) * ((n + m : ℕ) : ℝ) *
            Real.log (minPESignalLength n m L : ℝ)
          ≤ ((a : ℝ) * (n : ℝ)) * (2 * (n : ℝ)) * (2 * Real.log (n : ℝ)) :=
            mul_mul_le_of_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              (hlog.1.le.trans hlog.2.1) (by exact_mod_cast hN_hi) hnm_r hlog.2.2
        _ = (4 * (a : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by ring
  exact (dftSignalCost_minPESignalLength_isTheta_dftMatVecCost_state hm hL).symm.trans hsig

/-- For fixed `1 ≤ m` and `1 ≤ L`, `dftMatVecCost n m L = O(n^2 log n)` as `n → ∞`. -/
theorem dftMatVecCost_isBigO_state {m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) :
    (fun n : ℕ ↦ dftMatVecCost n m L) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.log (n : ℝ)) :=
  (dftMatVecCost_isTheta_state hm hL).isBigO

/-- For fixed `1 ≤ L` and any `n : ℕ`, `dftMatVecCost n m L = Θ(m^2 log m)` as `m → ∞`. -/
theorem dftMatVecCost_isTheta_input {n L : ℕ} (hL : 1 ≤ L) :
    (fun m : ℕ ↦ dftMatVecCost n m L) =Θ[Filter.atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ 2 * Real.log (m : ℝ)) := by
  let a : ℕ := L + n + 1
  refine isTheta_of_eventually_sandwich 1 (4 * a) (max a 2) zero_lt_one
    (fun m hm ↦ ?_) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · have hm2 : 2 ≤ m := (le_max_right a 2).trans hm
    have hlog : 0 < Real.log (m : ℝ) :=
      Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two hm2)
    positivity
  · rw [one_mul, dftMatVecCost_def]
    have hm2 : 2 ≤ m := (le_max_right a 2).trans hm
    have ha_le : L + n + 1 ≤ m := (le_max_left a 2).trans hm
    have hmD : m ≤ minPEDecisionDim n m L := input_le_minPEDecisionDim hL
    have hD_hi : minPEDecisionDim n m L ≤ a * m := minPEDecisionDim_le_mul_input (by omega)
    have hlog := log_sandwich_of_le_mul hm2 ha_le hmD hD_hi
    calc
      (m : ℝ) ^ 2 * Real.log (m : ℝ) = (m : ℝ) * (m : ℝ) * Real.log (m : ℝ) := by ring
      _ ≤ (minPEDecisionDim n m L : ℝ) * ((n + m : ℕ) : ℝ) *
            Real.log (minPEDecisionDim n m L : ℝ) :=
        mul_mul_le_of_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg m) hlog.1.le
          (by exact_mod_cast hmD) (by exact_mod_cast Nat.le_add_left m n) hlog.2.1
  · rw [dftMatVecCost_def]
    have hm2 : 2 ≤ m := (le_max_right a 2).trans hm
    have ha_le : L + n + 1 ≤ m := (le_max_left a 2).trans hm
    have hmD : m ≤ minPEDecisionDim n m L := input_le_minPEDecisionDim hL
    have hD_hi : minPEDecisionDim n m L ≤ a * m := minPEDecisionDim_le_mul_input (by omega)
    have hlog := log_sandwich_of_le_mul hm2 ha_le hmD hD_hi
    have hnm_r : ((n + m : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      have hnat : n + m ≤ 2 * m := by omega
      exact_mod_cast hnat
    calc
      (minPEDecisionDim n m L : ℝ) * ((n + m : ℕ) : ℝ) *
          Real.log (minPEDecisionDim n m L : ℝ)
        ≤ ((a : ℝ) * (m : ℝ)) * (2 * (m : ℝ)) * (2 * Real.log (m : ℝ)) :=
          mul_mul_le_of_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hlog.1.le.trans hlog.2.1)
            (by exact_mod_cast hD_hi) hnm_r hlog.2.2
      _ = (4 * (a : ℝ)) * ((m : ℝ) ^ 2 * Real.log (m : ℝ)) := by ring

/-- For fixed `1 ≤ L` and any `n : ℕ`, `dftMatVecCost n m L = O(m^2 log m)` as `m → ∞`. -/
theorem dftMatVecCost_isBigO_input {n L : ℕ} (hL : 1 ≤ L) :
    (fun m : ℕ ↦ dftMatVecCost n m L) =O[Filter.atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ 2 * Real.log (m : ℝ)) :=
  (dftMatVecCost_isTheta_input hL).isBigO

/-- For fixed `1 ≤ m` and any `n : ℕ`, `dftMatVecCost n m L = Θ(L log L)` as `L → ∞`. -/
theorem dftMatVecCost_isTheta_horizon {n m : ℕ} (hm : 1 ≤ m) :
    (fun L : ℕ ↦ dftMatVecCost n m L) =Θ[Filter.atTop]
      (fun L : ℕ ↦ (L : ℝ) * Real.log (L : ℝ)) := by
  let a : ℕ := m + n * m + n
  refine isTheta_of_eventually_sandwich 1 (2 * a * (n + m : ℕ)) (max a 2) zero_lt_one
    (fun L hL ↦ ?_) (fun L hL ↦ ?_) (fun L hL ↦ ?_)
  · have hL2 : 2 ≤ L := (le_max_right a 2).trans hL
    have hlog : 0 < Real.log (L : ℝ) :=
      Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two hL2)
    positivity
  · rw [one_mul, dftMatVecCost_def]
    have hL2 : 2 ≤ L := (le_max_right a 2).trans hL
    have hLD : L ≤ minPEDecisionDim n m L := horizon_le_minPEDecisionDim hm
    have hD_hi : minPEDecisionDim n m L ≤ a * L := minPEDecisionDim_le_mul_horizon (by omega)
    have hlog := log_sandwich_of_le_mul hL2 ((le_max_left a 2).trans hL) hLD hD_hi
    calc
      (L : ℝ) * Real.log (L : ℝ) = (L : ℝ) * 1 * Real.log (L : ℝ) := by ring
      _ ≤ (minPEDecisionDim n m L : ℝ) * ((n + m : ℕ) : ℝ) *
            Real.log (minPEDecisionDim n m L : ℝ) :=
        mul_mul_le_of_nonneg (Nat.cast_nonneg L) zero_le_one hlog.1.le
          (by exact_mod_cast hLD) (by exact_mod_cast (by omega : 1 ≤ n + m)) hlog.2.1
  · rw [dftMatVecCost_def]
    have hL2 : 2 ≤ L := (le_max_right a 2).trans hL
    have hLD : L ≤ minPEDecisionDim n m L := horizon_le_minPEDecisionDim hm
    have hD_hi : minPEDecisionDim n m L ≤ a * L := minPEDecisionDim_le_mul_horizon (by omega)
    have hlog := log_sandwich_of_le_mul hL2 ((le_max_left a 2).trans hL) hLD hD_hi
    calc
      (minPEDecisionDim n m L : ℝ) * ((n + m : ℕ) : ℝ) *
          Real.log (minPEDecisionDim n m L : ℝ)
        ≤ ((a : ℝ) * (L : ℝ)) * ((n + m : ℕ) : ℝ) * (2 * Real.log (L : ℝ)) :=
          mul_mul_le_of_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hlog.1.le.trans hlog.2.1)
            (by exact_mod_cast hD_hi) le_rfl hlog.2.2
      _ = (2 * (a : ℝ) * ((n + m : ℕ) : ℝ)) * ((L : ℝ) * Real.log (L : ℝ)) := by ring

/-- For fixed `1 ≤ m` and any `n : ℕ`, `dftMatVecCost n m L = O(L log L)` as `L → ∞`. -/
theorem dftMatVecCost_isBigO_horizon {n m : ℕ} (hm : 1 ≤ m) :
    (fun L : ℕ ↦ dftMatVecCost n m L) =O[Filter.atTop]
      (fun L : ℕ ↦ (L : ℝ) * Real.log (L : ℝ)) :=
  (dftMatVecCost_isTheta_horizon hm).isBigO

/-- For fixed `1 ≤ L` and any `m : ℕ`, `naiveFactoredCost n m L = Θ(n^2)` as `n → ∞`. -/
theorem naiveFactoredCost_isTheta_state {m L : ℕ} (hL : 1 ≤ L) :
    (fun n : ℕ ↦ naiveFactoredCost n m L) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine isTheta_of_eventually_sandwich 1 (2 * L * (2 * m + 1)) (max L (max 1 m))
    zero_lt_one (fun n _ ↦ sq_nonneg (n : ℝ)) (fun n _ ↦ ?_) (fun n hn ↦ ?_)
  · rw [one_mul, naiveFactoredCost_def]
    have hnat : n ^ 2 ≤ L * (n + m) * minPEDecisionDim n m L := by
      rw [minPEDecisionDim_def]
      calc
        n ^ 2 = 1 * n * n := by ring
        _ ≤ L * (n + m) * ((L + n) * m + n) :=
          Nat.mul_le_mul (Nat.mul_le_mul hL (Nat.le_add_right n m)) (Nat.le_add_left n _)
    exact_mod_cast hnat
  · rw [naiveFactoredCost_def]
    have hLn : L ≤ n := (le_max_left L _).trans hn
    have hmn : m ≤ n := (le_max_right 1 m).trans ((le_max_right L _).trans hn)
    have hD : minPEDecisionDim n m L ≤ (2 * m + 1) * n := minPEDecisionDim_le_mul_state hLn
    have hnat : L * (n + m) * minPEDecisionDim n m L ≤ (2 * L * (2 * m + 1)) * n ^ 2 := by
      have hnm : n + m ≤ 2 * n := by omega
      calc
        L * (n + m) * minPEDecisionDim n m L ≤ L * (2 * n) * ((2 * m + 1) * n) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left L hnm) hD
        _ = (2 * L * (2 * m + 1)) * n ^ 2 := by ring
    exact_mod_cast hnat

/-- For fixed `1 ≤ L` and any `m : ℕ`, `naiveFactoredCost n m L = O(n^2)` as `n → ∞`. -/
theorem naiveFactoredCost_isBigO_state {m L : ℕ} (hL : 1 ≤ L) :
    (fun n : ℕ ↦ naiveFactoredCost n m L) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  (naiveFactoredCost_isTheta_state hL).isBigO

/-- For fixed `1 ≤ L` and any `n : ℕ`, `naiveFactoredCost n m L = Θ(m^2)` as `m → ∞`. -/
theorem naiveFactoredCost_isTheta_input {n L : ℕ} (hL : 1 ≤ L) :
    (fun m : ℕ ↦ naiveFactoredCost n m L) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 2) := by
  refine isTheta_of_eventually_sandwich 1 (2 * L * (L + n + 1)) (max 1 n)
    zero_lt_one (fun m _ ↦ sq_nonneg (m : ℝ)) (fun m _ ↦ ?_) (fun m hm ↦ ?_)
  · rw [one_mul, naiveFactoredCost_def]
    have hnat : m ^ 2 ≤ L * (n + m) * minPEDecisionDim n m L := by
      calc
        m ^ 2 = 1 * m * m := by ring
        _ ≤ L * (n + m) * minPEDecisionDim n m L :=
          Nat.mul_le_mul (Nat.mul_le_mul hL (Nat.le_add_left m n)) (input_le_minPEDecisionDim hL)
    exact_mod_cast hnat
  · rw [naiveFactoredCost_def]
    have hnm : n ≤ m := (le_max_right 1 n).trans hm
    have hD : minPEDecisionDim n m L ≤ (L + n + 1) * m := minPEDecisionDim_le_mul_input hnm
    have hnat : L * (n + m) * minPEDecisionDim n m L ≤ (2 * L * (L + n + 1)) * m ^ 2 := by
      have hadd : n + m ≤ 2 * m := by omega
      calc
        L * (n + m) * minPEDecisionDim n m L ≤ L * (2 * m) * ((L + n + 1) * m) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left L hadd) hD
        _ = (2 * L * (L + n + 1)) * m ^ 2 := by ring
    exact_mod_cast hnat

/-- For fixed `1 ≤ L` and any `n : ℕ`, `naiveFactoredCost n m L = O(m^2)` as `m → ∞`. -/
theorem naiveFactoredCost_isBigO_input {n L : ℕ} (hL : 1 ≤ L) :
    (fun m : ℕ ↦ naiveFactoredCost n m L) =O[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 2) :=
  (naiveFactoredCost_isTheta_input hL).isBigO

/-- For any `n m : ℕ`, `naiveFactoredCost n m L = O(L^2)` as `L → ∞`. -/
theorem naiveFactoredCost_isBigO_horizon {n m : ℕ} :
    (fun L : ℕ ↦ naiveFactoredCost n m L) =O[Filter.atTop] (fun L : ℕ ↦ (L : ℝ) ^ 2) := by
  refine isBigO_of_eventually_nonneg_le ((n + m) * (m + n * m + n) : ℕ) 1
    (fun L _ ↦ by rw [naiveFactoredCost_def]; positivity)
    (fun L _ ↦ sq_nonneg (L : ℝ))
    (fun L hL ↦ ?_)
  rw [naiveFactoredCost_def]
  have hnat : L * (n + m) * minPEDecisionDim n m L ≤ ((n + m) * (m + n * m + n)) * L ^ 2 := by
    calc
      L * (n + m) * minPEDecisionDim n m L ≤ L * (n + m) * ((m + n * m + n) * L) :=
        Nat.mul_le_mul_left _ (minPEDecisionDim_le_mul_horizon hL)
      _ = ((n + m) * (m + n * m + n)) * L ^ 2 := by ring
  exact_mod_cast hnat

/-- For fixed `1 ≤ m` and any `n : ℕ`, `naiveFactoredCost n m L = Θ(L^2)` as `L → ∞`. -/
theorem naiveFactoredCost_isTheta_horizon {n m : ℕ} (hm : 1 ≤ m) :
    (fun L : ℕ ↦ naiveFactoredCost n m L) =Θ[Filter.atTop] (fun L : ℕ ↦ (L : ℝ) ^ 2) := by
  refine ⟨naiveFactoredCost_isBigO_horizon,
    isBigO_of_eventually_nonneg_le 1 1
      (fun L _ ↦ sq_nonneg (L : ℝ))
      (fun L _ ↦ by rw [naiveFactoredCost_def]; positivity)
      (fun L _ ↦ ?_)⟩
  rw [one_mul, naiveFactoredCost_def]
  have hnat : L ^ 2 ≤ L * (n + m) * minPEDecisionDim n m L := by
    calc
      L ^ 2 = L * 1 * L := by ring
      _ ≤ L * (n + m) * minPEDecisionDim n m L :=
        Nat.mul_le_mul (Nat.mul_le_mul_left L (by omega)) (horizon_le_minPEDecisionDim hm)
  exact_mod_cast hnat

/-- For any `m L : ℕ`, `precomputedMatVecCost n m L = Θ(n^2)` as `n → ∞`. -/
theorem precomputedMatVecCost_isTheta_state {m L : ℕ} :
    (fun n : ℕ ↦ precomputedMatVecCost n m L) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine isTheta_of_eventually_sandwich 1 ((2 * m + 1) ^ 2 : ℕ) (max 1 L)
    zero_lt_one (fun n _ ↦ sq_nonneg (n : ℝ)) (fun n _ ↦ ?_) (fun n hn ↦ ?_)
  · rw [one_mul, precomputedMatVecCost_def]
    have hnat : n ^ 2 ≤ minPEDecisionDim n m L ^ 2 :=
      Nat.pow_le_pow_left (Nat.le_add_left n ((L + n) * m)) 2
    exact_mod_cast hnat
  · rw [precomputedMatVecCost_def]
    have hD : minPEDecisionDim n m L ≤ (2 * m + 1) * n :=
      minPEDecisionDim_le_mul_state ((le_max_right 1 L).trans hn)
    have hnat : minPEDecisionDim n m L ^ 2 ≤ (2 * m + 1) ^ 2 * n ^ 2 := by
      calc
        minPEDecisionDim n m L ^ 2 ≤ ((2 * m + 1) * n) ^ 2 := Nat.pow_le_pow_left hD 2
        _ = (2 * m + 1) ^ 2 * n ^ 2 := by ring
    exact_mod_cast hnat

/-- For any `m L : ℕ`, `precomputedMatVecCost n m L = O(n^2)` as `n → ∞`. -/
theorem precomputedMatVecCost_isBigO_state {m L : ℕ} :
    (fun n : ℕ ↦ precomputedMatVecCost n m L) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  precomputedMatVecCost_isTheta_state.isBigO

/-- For any `n L : ℕ`, `precomputedMatVecCost n m L = O(m^2)` as `m → ∞`. -/
theorem precomputedMatVecCost_isBigO_input {n L : ℕ} :
    (fun m : ℕ ↦ precomputedMatVecCost n m L) =O[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 2) := by
  refine isBigO_of_eventually_nonneg_le ((L + n + 1) ^ 2 : ℕ) (max 1 n)
    (fun m _ ↦ sq_nonneg _) (fun m _ ↦ sq_nonneg (m : ℝ)) (fun m hm ↦ ?_)
  rw [precomputedMatVecCost_def]
  have hD : minPEDecisionDim n m L ≤ (L + n + 1) * m :=
    minPEDecisionDim_le_mul_input ((le_max_right 1 n).trans hm)
  have hnat : minPEDecisionDim n m L ^ 2 ≤ (L + n + 1) ^ 2 * m ^ 2 := by
    calc
      minPEDecisionDim n m L ^ 2 ≤ ((L + n + 1) * m) ^ 2 := Nat.pow_le_pow_left hD 2
      _ = (L + n + 1) ^ 2 * m ^ 2 := by ring
  exact_mod_cast hnat

/-- For fixed `1 ≤ L` and any `n : ℕ`, `precomputedMatVecCost n m L = Θ(m^2)` as `m → ∞`. -/
theorem precomputedMatVecCost_isTheta_input {n L : ℕ} (hL : 1 ≤ L) :
    (fun m : ℕ ↦ precomputedMatVecCost n m L) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 2) := by
  refine ⟨precomputedMatVecCost_isBigO_input,
    isBigO_of_eventually_nonneg_le 1 1
      (fun m _ ↦ sq_nonneg (m : ℝ)) (fun m _ ↦ sq_nonneg _) (fun m _ ↦ ?_)⟩
  rw [one_mul, precomputedMatVecCost_def]
  have hnat : m ^ 2 ≤ minPEDecisionDim n m L ^ 2 :=
    Nat.pow_le_pow_left (input_le_minPEDecisionDim hL) 2
  exact_mod_cast hnat

/-- For any `n m : ℕ`, `precomputedMatVecCost n m L = O(L^2)` as `L → ∞`. -/
theorem precomputedMatVecCost_isBigO_horizon {n m : ℕ} :
    (fun L : ℕ ↦ precomputedMatVecCost n m L) =O[Filter.atTop] (fun L : ℕ ↦ (L : ℝ) ^ 2) := by
  refine isBigO_of_eventually_nonneg_le ((m + n * m + n) ^ 2 : ℕ) 1
    (fun L _ ↦ sq_nonneg _) (fun L _ ↦ sq_nonneg (L : ℝ)) (fun L hL ↦ ?_)
  rw [precomputedMatVecCost_def]
  have hD : minPEDecisionDim n m L ≤ (m + n * m + n) * L := minPEDecisionDim_le_mul_horizon hL
  have hnat : minPEDecisionDim n m L ^ 2 ≤ (m + n * m + n) ^ 2 * L ^ 2 := by
    calc
      minPEDecisionDim n m L ^ 2 ≤ ((m + n * m + n) * L) ^ 2 := Nat.pow_le_pow_left hD 2
      _ = (m + n * m + n) ^ 2 * L ^ 2 := by ring
  exact_mod_cast hnat

/-- For fixed `1 ≤ m` and any `n : ℕ`, `precomputedMatVecCost n m L = Θ(L^2)` as `L → ∞`. -/
theorem precomputedMatVecCost_isTheta_horizon {n m : ℕ} (hm : 1 ≤ m) :
    (fun L : ℕ ↦ precomputedMatVecCost n m L) =Θ[Filter.atTop] (fun L : ℕ ↦ (L : ℝ) ^ 2) := by
  refine ⟨precomputedMatVecCost_isBigO_horizon,
    isBigO_of_eventually_nonneg_le 1 1
      (fun L _ ↦ sq_nonneg (L : ℝ)) (fun L _ ↦ sq_nonneg _) (fun L _ ↦ ?_)⟩
  rw [one_mul, precomputedMatVecCost_def]
  have hnat : L ^ 2 ≤ minPEDecisionDim n m L ^ 2 :=
    Nat.pow_le_pow_left (horizon_le_minPEDecisionDim hm) 2
  exact_mod_cast hnat

/-- Strict asymptotic horizon speedup over naive factored multiplication: for `1 ≤ m`,
`dftMatVecCost n m L = o(naiveFactoredCost n m L)` as `L → ∞`. -/
theorem dftMatVecCost_isLittleO_naiveFactoredCost_horizon {n m : ℕ} (hm : 1 ≤ m) :
    (fun L : ℕ ↦ dftMatVecCost n m L) =o[Filter.atTop]
      (fun L : ℕ ↦ naiveFactoredCost n m L) :=
  ((dftMatVecCost_isBigO_horizon hm).trans_isLittleO natCast_mul_log_isLittleO_sq).trans_isTheta
    (naiveFactoredCost_isTheta_horizon hm).symm

/-- Strict asymptotic horizon speedup over precomputed dense multiplication: for `1 ≤ m`,
`dftMatVecCost n m L = o(precomputedMatVecCost n m L)` as `L → ∞`. -/
theorem dftMatVecCost_isLittleO_precomputedMatVecCost_horizon {n m : ℕ} (hm : 1 ≤ m) :
    (fun L : ℕ ↦ dftMatVecCost n m L) =o[Filter.atTop]
      (fun L : ℕ ↦ precomputedMatVecCost n m L) :=
  ((dftMatVecCost_isBigO_horizon hm).trans_isLittleO natCast_mul_log_isLittleO_sq).trans_isTheta
    (precomputedMatVecCost_isTheta_horizon hm).symm

end Papers.arxiv_2402_13090
