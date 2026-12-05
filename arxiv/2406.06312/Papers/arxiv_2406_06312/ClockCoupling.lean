module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing

import Mathlib.Algebra.BigOperators.Fin

/-!
# Clock Marginal Chain and Clock-Alignment Potential (`alg:ent_est`, `lem:sample_comp`)

Defines the marginal transition matrix `clkTransMatrix M` of the `M`-state Morris clock inside
`entEstMachine` (`alg:ent_est`) and the clock-alignment gap potential `clkGapPotential M`, proving
strict negative expected drift `≤ -1` off the diagonal under independent clock transitions
(`clkTransMatrix_gapPotential_drift`).

## Main declarations

- `clkTransMatrix`, `clkTransMatrix_apply`, `clkTransMatrix_nonneg`,
  `clkTransMatrix_isStochasticMatrix`.
- `clkGapPotential`, `clkGapPotential_def`, `clkGapPotential_self`, `clkGapPotential_swap`,
  `clkGapPotential_nonneg`, `clkGapPotential_le`, `clkTransMatrix_gapPotential_drift`.

## Source correspondence

Source file: `EntropyPaper.tex`:
- Section 3.2 (`\label{alg:ent_est}`, L288–360) and Section 3.4 (`\label{lem:sample_comp}`,
  L655–664).
-/

public section

noncomputable section

open scoped BigOperators Matrix

open Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2406_06312

/-- Marginal transition matrix of the `M`-state Morris clock inside `entEstMachine` on `Fin M`.
At `c = 0`, moves to `1` w.p. `1 / 2` and to `2` (or `0` when `M = 2`) w.p. `1 / 2`;
at `1 ≤ c`, stays at `c` w.p. `1 - 2^{-c}` and advances to `c + 1` (or `0` when `c + 1 = M`)
w.p. `2^{-c}`. -/
def clkTransMatrix (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun c c' ↦
    if c.val = 0 then
      (if c'.val = 1 then (1 / 2 : ℝ) else 0) +
        if 2 < M then if c'.val = 2 then (1 / 2 : ℝ) else 0
        else if c'.val = 0 then (1 / 2 : ℝ) else 0
    else
      (if c' = c then 1 - (2 : ℝ) ^ (-(c.val : ℤ)) else 0) +
        if h : c.val + 1 < M then
          if c' = ⟨c.val + 1, h⟩ then (2 : ℝ) ^ (-(c.val : ℤ)) else 0
        else if c'.val = 0 then (2 : ℝ) ^ (-(c.val : ℤ)) else 0

lemma clkTransMatrix_apply (M : ℕ) (c c' : Fin M) :
    clkTransMatrix M c c' =
      if c.val = 0 then
        (if c'.val = 1 then (1 / 2 : ℝ) else 0) +
          if 2 < M then if c'.val = 2 then (1 / 2 : ℝ) else 0
          else if c'.val = 0 then (1 / 2 : ℝ) else 0
      else
        (if c' = c then 1 - (2 : ℝ) ^ (-(c.val : ℤ)) else 0) +
          if h : c.val + 1 < M then
            if c' = ⟨c.val + 1, h⟩ then (2 : ℝ) ^ (-(c.val : ℤ)) else 0
          else if c'.val = 0 then (2 : ℝ) ^ (-(c.val : ℤ)) else 0 := by
  rfl

lemma clkTransMatrix_nonneg (M : ℕ) (c c' : Fin M) : 0 ≤ clkTransMatrix M c c' := by
  rw [clkTransMatrix_apply]
  by_cases hc0 : c.val = 0
  · simp only [hc0, ↓reduceIte]
    have h1 : 0 ≤ if c'.val = 1 then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
    have h2 : 0 ≤ if 2 < M then if c'.val = 2 then (1 / 2 : ℝ) else 0
        else if c'.val = 0 then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
    linarith
  · simp only [hc0, ↓reduceIte]
    have h2le : (2 : ℝ) ^ (-(c.val : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have h1 : 0 ≤ if c' = c then 1 - (2 : ℝ) ^ (-(c.val : ℤ)) else 0 := by
      split_ifs <;> linarith
    have h2 : 0 ≤ if h : c.val + 1 < M then
        if c' = ⟨c.val + 1, h⟩ then (2 : ℝ) ^ (-(c.val : ℤ)) else 0
        else if c'.val = 0 then (2 : ℝ) ^ (-(c.val : ℤ)) else 0 := by
      split_ifs <;> positivity
    linarith

lemma clkTransMatrix_isStochasticMatrix {M : ℕ} (hM : 2 ≤ M) :
    IsStochasticMatrix (clkTransMatrix M) := by
  rw [isStochasticMatrix_iff]
  refine ⟨clkTransMatrix_nonneg M, fun c ↦ ?_⟩
  simp_rw [clkTransMatrix_apply]
  by_cases hc0 : c.val = 0
  · simp only [hc0, ↓reduceIte, Finset.sum_add_distrib]
    have hs1 : (∑ c' : Fin M, if c'.val = 1 then (1 / 2 : ℝ) else 0) = 1 / 2 := by
      rw [Fintype.sum_eq_single ⟨1, by omega⟩]
      · simp
      · intro x hx
        have hne : x.val ≠ 1 := fun h ↦ hx (Fin.ext h)
        simp [hne]
    have hs2 : (∑ c' : Fin M, if 2 < M then if c'.val = 2 then (1 / 2 : ℝ) else 0
        else if c'.val = 0 then (1 / 2 : ℝ) else 0) = 1 / 2 := by
      by_cases h2M : 2 < M
      · simp only [h2M, ↓reduceIte]
        rw [Fintype.sum_eq_single ⟨2, h2M⟩]
        · simp
        · intro x hx
          have hne : x.val ≠ 2 := fun h ↦ hx (Fin.ext h)
          simp [hne]
      · simp only [h2M, ↓reduceIte]
        rw [Fintype.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro x hx
          have hne : x.val ≠ 0 := fun h ↦ hx (Fin.ext h)
          simp [hne]
    rw [hs1, hs2]
    norm_num
  · simp only [hc0, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    by_cases hnext : c.val + 1 < M
    · simp only [hnext, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    · simp only [hnext, ↓reduceDIte]
      have hs2 : (∑ c' : Fin M, if c'.val = 0 then (2 : ℝ) ^ (-(c.val : ℤ)) else 0) =
          (2 : ℝ) ^ (-(c.val : ℤ)) := by
        rw [Fintype.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro x hx
          have hne : x.val ≠ 0 := fun h ↦ hx (Fin.ext h)
          simp [hne]
      rw [hs2]
      ring

private lemma clkTransMatrix_zero_sum {M : ℕ} (hM : 2 ≤ M) (f : Fin M → ℝ) :
    ∑ c' : Fin M, clkTransMatrix M ⟨0, by omega⟩ c' * f c' =
      (1 / 2 : ℝ) * f ⟨1, by omega⟩ +
        (1 / 2 : ℝ) * if h : 2 < M then f ⟨2, h⟩ else f ⟨0, by omega⟩ := by
  have h1eq : ∀ c' : Fin M, (c'.val = 1) ↔ c' = ⟨1, by omega⟩ :=
    fun c' ↦ by simp [Fin.ext_iff]
  have h0eq : ∀ c' : Fin M, (c'.val = 0) ↔ c' = ⟨0, by omega⟩ :=
    fun c' ↦ by simp [Fin.ext_iff]
  have hterm : ∀ c' : Fin M, clkTransMatrix M ⟨0, by omega⟩ c' * f c' =
      (if c' = ⟨1, by omega⟩ then (1 / 2 : ℝ) * f ⟨1, by omega⟩ else 0) +
      (if h : 2 < M then if c' = ⟨2, h⟩ then (1 / 2 : ℝ) * f ⟨2, h⟩ else 0
       else if c' = ⟨0, by omega⟩ then (1 / 2 : ℝ) * f ⟨0, by omega⟩ else 0) := fun c' ↦ by
    rw [clkTransMatrix_apply]
    dsimp only
    simp only [↓reduceIte, h1eq c', h0eq c']
    by_cases h2M : 2 < M
    · have h2eq : (c'.val = 2) ↔ c' = ⟨2, h2M⟩ := by simp [Fin.ext_iff]
      simp only [h2M, ↓reduceDIte, ↓reduceIte, h2eq]
      by_cases hc1 : c' = ⟨1, by omega⟩ <;> by_cases hc2 : c' = ⟨2, h2M⟩
      · subst hc1; have hv := congrArg Fin.val hc2; simp at hv
      · subst hc1; simp [hc2]
      · subst hc2; simp [hc1]
      · simp [hc1, hc2]
    · simp only [h2M, ↓reduceDIte, ↓reduceIte]
      by_cases hc1 : c' = ⟨1, by omega⟩ <;> by_cases hc0 : c' = ⟨0, by omega⟩
      · subst hc1; have hv := congrArg Fin.val hc0; simp at hv
      · subst hc1; simp [hc0]
      · subst hc0; simp [hc1]
      · simp [hc1, hc0]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  congr 1
  by_cases h2M : 2 < M <;>
    simp only [h2M, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma clkTransMatrix_pos_sum {M : ℕ} (hM : 2 ≤ M) {c : Fin M} (hc : 1 ≤ c.val)
    (f : Fin M → ℝ) :
    ∑ c' : Fin M, clkTransMatrix M c c' * f c' =
      (1 - (2 : ℝ) ^ (-(c.val : ℤ))) * f c +
        (2 : ℝ) ^ (-(c.val : ℤ)) *
          if h : c.val + 1 < M then f ⟨c.val + 1, h⟩ else f ⟨0, by omega⟩ := by
  have hc0 : c.val ≠ 0 := by omega
  have h0eq : ∀ c' : Fin M, (c'.val = 0) ↔ c' = ⟨0, by omega⟩ :=
    fun c' ↦ by simp [Fin.ext_iff]
  have hterm : ∀ c' : Fin M, clkTransMatrix M c c' * f c' =
      (if c' = c then (1 - (2 : ℝ) ^ (-(c.val : ℤ))) * f c else 0) +
      (if h : c.val + 1 < M then
        if c' = ⟨c.val + 1, h⟩ then (2 : ℝ) ^ (-(c.val : ℤ)) * f ⟨c.val + 1, h⟩ else 0
       else if c' = ⟨0, by omega⟩ then (2 : ℝ) ^ (-(c.val : ℤ)) * f ⟨0, by omega⟩ else 0) :=
    fun c' ↦ by
      rw [clkTransMatrix_apply]
      simp only [hc0, ↓reduceIte, h0eq c']
      by_cases hnext : c.val + 1 < M
      · simp only [hnext, ↓reduceDIte]
        by_cases ha : c' = c <;> by_cases hb : c' = ⟨c.val + 1, hnext⟩
        · subst ha; have hv := congrArg Fin.val hb; simp at hv
        · subst ha; simp [hb]
        · subst hb; simp [ha]
        · simp [ha, hb]
      · simp only [hnext, ↓reduceDIte]
        by_cases ha : c' = c <;> by_cases hb : c' = ⟨0, by omega⟩
        · subst ha; have hv := congrArg Fin.val hb; simp [hc0] at hv
        · subst ha; simp [hb]
        · subst hb; simp [ha]
        · simp [ha, hb]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  congr 1
  by_cases hnext : c.val + 1 < M <;>
    simp only [hnext, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Clock-alignment potential on `Fin M × Fin M`:
`0` on the diagonal `c₁ = c₂`, and `2^M + 2^{max(c₁,c₂)} - 2 · 2^{min(c₁,c₂)}` off-diagonal. -/
def clkGapPotential (M : ℕ) (c₁ c₂ : Fin M) : ℝ :=
  if c₁ = c₂ then 0
  else (2 : ℝ) ^ M + (2 : ℝ) ^ (max c₁.val c₂.val) - 2 * (2 : ℝ) ^ (min c₁.val c₂.val)

lemma clkGapPotential_def (M : ℕ) (c₁ c₂ : Fin M) :
    clkGapPotential M c₁ c₂ =
      if c₁ = c₂ then 0
      else (2 : ℝ) ^ M + (2 : ℝ) ^ (max c₁.val c₂.val) - 2 * (2 : ℝ) ^ (min c₁.val c₂.val) := by
  rfl

@[simp]
lemma clkGapPotential_self (M : ℕ) (c : Fin M) : clkGapPotential M c c = 0 := by
  simp [clkGapPotential_def]

lemma clkGapPotential_swap (M : ℕ) (c₁ c₂ : Fin M) :
    clkGapPotential M c₁ c₂ = clkGapPotential M c₂ c₁ := by
  by_cases h : c₁ = c₂
  · subst h; rfl
  · simp [clkGapPotential_def, h, Ne.symm h, max_comm, min_comm]

lemma clkGapPotential_nonneg {M : ℕ} (_hM : 2 ≤ M) (c₁ c₂ : Fin M) :
    0 ≤ clkGapPotential M c₁ c₂ := by
  rw [clkGapPotential_def]
  split_ifs with h
  · exact le_rfl
  · have hlt : min c₁.val c₂.val < max c₁.val c₂.val := by
      have hne : c₁.val ≠ c₂.val := Fin.val_ne_of_ne h
      omega
    have h1 : 2 * (2 : ℝ) ^ (min c₁.val c₂.val) ≤ (2 : ℝ) ^ (max c₁.val c₂.val) := by
      have hp : (2 : ℝ) ^ (min c₁.val c₂.val + 1) ≤ (2 : ℝ) ^ (max c₁.val c₂.val) :=
        pow_le_pow_right₀ one_le_two hlt
      rw [pow_succ'] at hp
      exact hp
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ M := by positivity
    linarith

lemma clkGapPotential_le {M : ℕ} (hM : 2 ≤ M) (c₁ c₂ : Fin M) :
    clkGapPotential M c₁ c₂ ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ M := by
  rw [clkGapPotential_def]
  split_ifs with h
  · positivity
  · have hmax : max c₁.val c₂.val ≤ M - 1 := by omega
    have hpow : (2 : ℝ) ^ (max c₁.val c₂.val) ≤ (2 : ℝ) ^ (M - 1) :=
      pow_le_pow_right₀ one_le_two hmax
    have hhalf : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ (M - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ M)]
    have hmin_nn : 0 ≤ (2 : ℝ) ^ (min c₁.val c₂.val) := by positivity
    linarith

private lemma clkGapPotential_le_of_val_le {M : ℕ} (c₁ c₂ : Fin M) (h : c₁.val ≤ c₂.val) :
    clkGapPotential M c₁ c₂ ≤
      (2 : ℝ) ^ M + (2 : ℝ) ^ c₂.val - 2 * (2 : ℝ) ^ c₁.val := by
  rw [clkGapPotential_def]
  split_ifs with heq
  · subst heq
    have hc : (2 : ℝ) ^ c₁.val ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ one_le_two c₁.isLt.le
    linarith
  · rw [max_eq_right h, min_eq_left h]

private lemma clkGapPotential_of_lt {M : ℕ} {c₁ c₂ : Fin M} (h : c₁.val < c₂.val) :
    clkGapPotential M c₁ c₂ =
      (2 : ℝ) ^ M + (2 : ℝ) ^ c₂.val - 2 * (2 : ℝ) ^ c₁.val := by
  have hne : c₁ ≠ c₂ := Fin.ne_of_val_ne h.ne
  rw [clkGapPotential_def, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne),
    max_eq_right h.le, min_eq_left h.le]

private lemma clkTransMatrix_pos_linear_sum {M : ℕ} (hM : 2 ≤ M) {a : Fin M}
    (ha1 : 1 ≤ a.val) (haM : a.val + 1 < M) (α β : ℝ) :
    ∑ c' : Fin M, clkTransMatrix M a c' * (α + β * (2 : ℝ) ^ c'.val) =
      α + β * ((2 : ℝ) ^ a.val + 1) := by
  rw [clkTransMatrix_pos_sum hM ha1]
  simp only [haM, ↓reduceDIte]
  have hpow_nz : (2 : ℝ) ^ a.val ≠ 0 := pow_ne_zero _ (by norm_num)
  have hzpow : (2 : ℝ) ^ (-(a.val : ℤ)) = ((2 : ℝ) ^ a.val)⁻¹ := by
    rw [_root_.zpow_neg, zpow_natCast]
  rw [hzpow, pow_succ]
  field_simp [hpow_nz]
  ring

private lemma clkTransMatrix_gapPotential_drift_lt {M : ℕ} (hM : 2 ≤ M) {a b : Fin M}
    (hab : a.val < b.val) :
    ∑ c'₁ : Fin M, ∑ c'₂ : Fin M,
        clkTransMatrix M a c'₁ * clkTransMatrix M b c'₂ * clkGapPotential M c'₁ c'₂ ≤
      clkGapPotential M a b - 1 := by
  have hb1 : 1 ≤ b.val := by omega
  have haM : a.val + 1 < M := by omega
  rcases Nat.eq_zero_or_pos a.val with ha0 | ha1
  · have haeq : a = ⟨0, by omega⟩ := Fin.ext ha0
    rw [haeq] at hab ⊢
    by_cases h2M : 2 < M
    · have hpull :
          (∑ c'₁ : Fin M, ∑ c'₂ : Fin M,
            clkTransMatrix M ⟨0, by omega⟩ c'₁ * clkTransMatrix M b c'₂ *
              clkGapPotential M c'₁ c'₂) =
          (1 / 2 : ℝ) * (∑ c'₂ : Fin M, clkTransMatrix M b c'₂ *
              clkGapPotential M ⟨1, by omega⟩ c'₂) +
          (1 / 2 : ℝ) * (∑ c'₂ : Fin M, clkTransMatrix M b c'₂ *
              clkGapPotential M ⟨2, h2M⟩ c'₂) := by
        have hinner : ∀ c'₁ : Fin M,
            (∑ c'₂ : Fin M, clkTransMatrix M ⟨0, by omega⟩ c'₁ * clkTransMatrix M b c'₂ *
              clkGapPotential M c'₁ c'₂) =
            clkTransMatrix M ⟨0, by omega⟩ c'₁ *
              ∑ c'₂ : Fin M, clkTransMatrix M b c'₂ * clkGapPotential M c'₁ c'₂ := fun c'₁ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c'₂ _ ↦ by ring
        simp_rw [hinner]
        rw [clkTransMatrix_zero_sum hM]
        simp only [h2M, ↓reduceDIte]
      rw [hpull, clkTransMatrix_pos_sum hM hb1, clkTransMatrix_pos_sum hM hb1]
      dsimp only at hab
      rcases (by omega : b.val = 1 ∨ b.val = 2 ∨ 3 ≤ b.val) with hb1' | hb2 | hb3
      · have hbeq : b = ⟨1, by omega⟩ := Fin.ext hb1'
        rw [hbeq]
        dsimp only
        simp only [show (1 : ℕ) + 1 < M from h2M, ↓reduceDIte]
        have h11 : clkGapPotential M ⟨1, by omega⟩ ⟨1, by omega⟩ = 0 := clkGapPotential_self _ _
        have h12 : clkGapPotential M ⟨1, by omega⟩ ⟨2, h2M⟩ = (2 : ℝ) ^ M := by
          rw [clkGapPotential_of_lt (by decide : (1 : ℕ) < 2)]
          norm_num
        have h21 : clkGapPotential M ⟨2, h2M⟩ ⟨1, by omega⟩ = (2 : ℝ) ^ M := by
          rw [clkGapPotential_swap, h12]
        have h22 : clkGapPotential M ⟨2, h2M⟩ ⟨2, h2M⟩ = 0 := clkGapPotential_self _ _
        have hg01 : clkGapPotential M ⟨0, by omega⟩ ⟨1, by omega⟩ = (2 : ℝ) ^ M := by
          rw [clkGapPotential_of_lt (by decide : (0 : ℕ) < 1)]
          norm_num
        rw [h11, h12, h21, h22, hg01]
        have hpow8 : (8 : ℝ) ≤ (2 : ℝ) ^ M := by
          calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
            _ ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ one_le_two h2M
        norm_num
        linarith
      · have hbeq : b = ⟨2, h2M⟩ := Fin.ext hb2
        subst hbeq
        have hg02 : clkGapPotential M ⟨0, by omega⟩ ⟨2, h2M⟩ = (2 : ℝ) ^ M + 2 := by
          rw [clkGapPotential_of_lt (by decide : (0 : ℕ) < 2)]
          norm_num; ring
        have h12 : clkGapPotential M ⟨1, by omega⟩ ⟨2, h2M⟩ = (2 : ℝ) ^ M := by
          rw [clkGapPotential_of_lt (by decide : (1 : ℕ) < 2)]
          norm_num
        have h22 : clkGapPotential M ⟨2, h2M⟩ ⟨2, h2M⟩ = 0 := clkGapPotential_self _ _
        rw [hg02, h12, h22]
        by_cases h3M : 2 + 1 < M
        · simp only [h3M, ↓reduceDIte]
          have h13 : clkGapPotential M ⟨1, by omega⟩ ⟨3, h3M⟩ = (2 : ℝ) ^ M + 4 := by
            rw [clkGapPotential_of_lt (by decide : (1 : ℕ) < 3)]
            norm_num; ring
          have h23 : clkGapPotential M ⟨2, h2M⟩ ⟨3, h3M⟩ = (2 : ℝ) ^ M := by
            rw [clkGapPotential_of_lt (by decide : (2 : ℕ) < 3)]
            norm_num
          rw [h13, h23]
          have hpow16 : (16 : ℝ) ≤ (2 : ℝ) ^ M := by
            calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
              _ ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ one_le_two h3M
          norm_num
          linarith
        · have hMeq : M = 3 := by omega
          subst hMeq
          simp only [lt_self_iff_false, ↓reduceDIte]
          have h10 : clkGapPotential 3 ⟨1, by omega⟩ ⟨0, by omega⟩ = 8 := by
            rw [clkGapPotential_swap, clkGapPotential_of_lt (by decide : (0 : ℕ) < 1)]
            norm_num
          have h20 : clkGapPotential 3 ⟨2, h2M⟩ ⟨0, by omega⟩ = 10 := by
            rw [clkGapPotential_swap, clkGapPotential_of_lt (by decide : (0 : ℕ) < 2)]
            norm_num
          rw [h10, h20]
          norm_num
      · have hg0b : clkGapPotential M ⟨0, by omega⟩ b = (2 : ℝ) ^ M + (2 : ℝ) ^ b.val - 2 := by
          rw [clkGapPotential_of_lt hab]
          dsimp only
          norm_num
        have h1b : clkGapPotential M ⟨1, by omega⟩ b = (2 : ℝ) ^ M + (2 : ℝ) ^ b.val - 4 := by
          rw [clkGapPotential_of_lt (by dsimp; omega)]
          dsimp only
          norm_num
        have h2b : clkGapPotential M ⟨2, h2M⟩ b = (2 : ℝ) ^ M + (2 : ℝ) ^ b.val - 8 := by
          rw [clkGapPotential_of_lt (by dsimp; omega)]
          dsimp only
          norm_num
        rw [hg0b, h1b, h2b]
        have hpow_b : (8 : ℝ) ≤ (2 : ℝ) ^ b.val := by
          calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
            _ ≤ (2 : ℝ) ^ b.val := pow_le_pow_right₀ one_le_two hb3
        have hzpow : (2 : ℝ) ^ (-(b.val : ℤ)) * (2 : ℝ) ^ b.val = 1 := by
          rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
        have hzpow0 : 0 ≤ (2 : ℝ) ^ (-(b.val : ℤ)) := by positivity
        have hzpow1 : (2 : ℝ) ^ (-(b.val : ℤ)) ≤ 1 :=
          zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        by_cases hnext : b.val + 1 < M
        · simp only [hnext, ↓reduceDIte]
          have h1n : clkGapPotential M ⟨1, by omega⟩ ⟨b.val + 1, hnext⟩ =
              (2 : ℝ) ^ M + 2 * (2 : ℝ) ^ b.val - 4 := by
            rw [clkGapPotential_of_lt (by dsimp; omega), pow_succ']
            dsimp only
            norm_num
          have h2n : clkGapPotential M ⟨2, h2M⟩ ⟨b.val + 1, hnext⟩ =
              (2 : ℝ) ^ M + 2 * (2 : ℝ) ^ b.val - 8 := by
            rw [clkGapPotential_of_lt (by dsimp; omega), pow_succ']
            dsimp only
            norm_num
          rw [h1n, h2n]
          nlinarith
        · simp only [hnext, ↓reduceDIte]
          have h10 : clkGapPotential M ⟨1, by omega⟩ ⟨0, by omega⟩ = (2 : ℝ) ^ M := by
            rw [clkGapPotential_swap, clkGapPotential_of_lt (by decide : (0 : ℕ) < 1)]
            norm_num
          have h20 : clkGapPotential M ⟨2, h2M⟩ ⟨0, by omega⟩ = (2 : ℝ) ^ M + 2 := by
            rw [clkGapPotential_swap, clkGapPotential_of_lt (by decide : (0 : ℕ) < 2)]
            norm_num; ring
          rw [h10, h20]
          nlinarith
    · have hMeq : M = 2 := by omega
      subst hMeq
      have hblt : b.val < 2 := b.isLt
      have hb0 : 0 < b.val := by simpa using hab
      have hbeq : b = 1 := Fin.ext (by dsimp; omega)
      rw [hbeq]
      have ha0eq : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
      rw [ha0eq]
      have hg01 : clkGapPotential 2 0 1 = 4 := by
        rw [clkGapPotential_of_lt (by decide : (0 : Fin 2).val < (1 : Fin 2).val)]
        norm_num
      have hg10 : clkGapPotential 2 1 0 = 4 := by
        rw [clkGapPotential_swap, hg01]
      have hg00 : clkGapPotential 2 0 0 = 0 := clkGapPotential_self _ _
      have hg11 : clkGapPotential 2 1 1 = 0 := clkGapPotential_self _ _
      have hsum :
          (∑ c'₁ : Fin 2, ∑ c'₂ : Fin 2,
            clkTransMatrix 2 0 c'₁ * clkTransMatrix 2 1 c'₂ *
              clkGapPotential 2 c'₁ c'₂) = 2 := by
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [clkTransMatrix_apply, hg00, hg01, hg10, hg11]
        norm_num
      rw [hsum, hg01]
      norm_num
  · have hg_ab : clkGapPotential M a b = (2 : ℝ) ^ M + (2 : ℝ) ^ b.val - 2 * (2 : ℝ) ^ a.val :=
      clkGapPotential_of_lt hab
    rw [hg_ab]
    by_cases hbM : b.val + 1 < M
    · have hstep_le : ∀ c'₁ c'₂ : Fin M,
          clkTransMatrix M a c'₁ * clkTransMatrix M b c'₂ * clkGapPotential M c'₁ c'₂ ≤
            clkTransMatrix M a c'₁ * clkTransMatrix M b c'₂ *
              ((2 : ℝ) ^ M + (2 : ℝ) ^ c'₂.val - 2 * (2 : ℝ) ^ c'₁.val) := by
        intro c'₁ c'₂
        rcases eq_or_lt_of_le (clkTransMatrix_nonneg M a c'₁) with ha0' | hapos
        · rw [← ha0']; simp
        · rcases eq_or_lt_of_le (clkTransMatrix_nonneg M b c'₂) with hb0' | hbpos
          · rw [← hb0']; simp
          · refine mul_le_mul_of_nonneg_left (clkGapPotential_le_of_val_le c'₁ c'₂ ?_)
              (mul_pos hapos hbpos).le
            have ha_le : c'₁.val ≤ a.val + 1 := by
              rw [clkTransMatrix_apply] at hapos
              have hna0 : a.val ≠ 0 := by omega
              simp only [hna0, ↓reduceIte, haM, ↓reduceDIte] at hapos
              by_cases h1 : c'₁ = a
              · subst h1; omega
              · by_cases h2 : c'₁ = ⟨a.val + 1, haM⟩
                · subst h2; dsimp; omega
                · simp [h1, h2] at hapos
            have hb_ge : b.val ≤ c'₂.val := by
              rw [clkTransMatrix_apply] at hbpos
              have hnb0 : b.val ≠ 0 := by omega
              simp only [hnb0, ↓reduceIte, hbM, ↓reduceDIte] at hbpos
              by_cases h1 : c'₂ = b
              · subst h1; omega
              · by_cases h2 : c'₂ = ⟨b.val + 1, hbM⟩
                · subst h2; dsimp; omega
                · simp [h1, h2] at hbpos
            omega
      have hstoch := clkTransMatrix_isStochasticMatrix hM
      calc ∑ c'₁ : Fin M, ∑ c'₂ : Fin M,
            clkTransMatrix M a c'₁ * clkTransMatrix M b c'₂ * clkGapPotential M c'₁ c'₂
          ≤ ∑ c'₁ : Fin M, ∑ c'₂ : Fin M,
              clkTransMatrix M a c'₁ * clkTransMatrix M b c'₂ *
                ((2 : ℝ) ^ M + (2 : ℝ) ^ c'₂.val - 2 * (2 : ℝ) ^ c'₁.val) :=
            Finset.sum_le_sum fun c'₁ _ ↦ Finset.sum_le_sum fun c'₂ _ ↦ hstep_le c'₁ c'₂
        _ = (∑ c'₁ : Fin M, clkTransMatrix M a c'₁ * ((2 : ℝ) ^ M - 2 * (2 : ℝ) ^ c'₁.val)) +
              (∑ c'₂ : Fin M, clkTransMatrix M b c'₂ * (2 : ℝ) ^ c'₂.val) := by
            have hsep : ∀ c'₁ c'₂ : Fin M,
                clkTransMatrix M a c'₁ * clkTransMatrix M b c'₂ *
                  ((2 : ℝ) ^ M + (2 : ℝ) ^ c'₂.val - 2 * (2 : ℝ) ^ c'₁.val) =
                clkTransMatrix M b c'₂ * (clkTransMatrix M a c'₁ *
                  ((2 : ℝ) ^ M - 2 * (2 : ℝ) ^ c'₁.val)) +
                clkTransMatrix M a c'₁ * (clkTransMatrix M b c'₂ * (2 : ℝ) ^ c'₂.val) :=
              fun _ _ ↦ by ring
            simp_rw [hsep, Finset.sum_add_distrib]
            congr 1
            · have hs1 : (∑ c'₁ : Fin M, ∑ c'₂ : Fin M,
                  clkTransMatrix M b c'₂ * (clkTransMatrix M a c'₁ *
                    ((2 : ℝ) ^ M - 2 * (2 : ℝ) ^ c'₁.val))) =
                  (∑ c'₂ : Fin M, clkTransMatrix M b c'₂) *
                    ∑ c'₁ : Fin M, clkTransMatrix M a c'₁ *
                      ((2 : ℝ) ^ M - 2 * (2 : ℝ) ^ c'₁.val) := by
                rw [Finset.sum_comm, Finset.sum_mul]
                refine Finset.sum_congr rfl fun c'₂ _ ↦ ?_
                rw [Finset.mul_sum]
              rw [hs1, hstoch.row_sum b, one_mul]
            · have hs2 : (∑ c'₁ : Fin M, ∑ c'₂ : Fin M,
                  clkTransMatrix M a c'₁ * (clkTransMatrix M b c'₂ * (2 : ℝ) ^ c'₂.val)) =
                  (∑ c'₁ : Fin M, clkTransMatrix M a c'₁) *
                    ∑ c'₂ : Fin M, clkTransMatrix M b c'₂ * (2 : ℝ) ^ c'₂.val := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun c'₁ _ ↦ ?_
                rw [Finset.mul_sum]
              rw [hs2, hstoch.row_sum a, one_mul]
        _ = ((2 : ℝ) ^ M + (-2 : ℝ) * ((2 : ℝ) ^ a.val + 1)) +
              ((0 : ℝ) + 1 * ((2 : ℝ) ^ b.val + 1)) := by
            have h1 := clkTransMatrix_pos_linear_sum hM ha1 haM ((2 : ℝ) ^ M) (-2)
            have h2 := clkTransMatrix_pos_linear_sum hM hb1 hbM 0 1
            have hrew1 : (∑ c'₁ : Fin M, clkTransMatrix M a c'₁ *
                ((2 : ℝ) ^ M - 2 * (2 : ℝ) ^ c'₁.val)) =
                ∑ c'₁ : Fin M, clkTransMatrix M a c'₁ *
                  ((2 : ℝ) ^ M + (-2 : ℝ) * (2 : ℝ) ^ c'₁.val) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
            have hrew2 : (∑ c'₂ : Fin M, clkTransMatrix M b c'₂ * (2 : ℝ) ^ c'₂.val) =
                ∑ c'₂ : Fin M, clkTransMatrix M b c'₂ * ((0 : ℝ) + 1 * (2 : ℝ) ^ c'₂.val) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hrew1, hrew2, h1, h2]
        _ = (2 : ℝ) ^ M + (2 : ℝ) ^ b.val - 2 * (2 : ℝ) ^ a.val - 1 := by ring
    · have hb_top : b.val + 1 = M := by have := b.isLt; omega
      have hM3 : 3 ≤ M := by omega
      have hrow_b : ∀ c'₂ : Fin M,
          (∑ c'₁ : Fin M, clkTransMatrix M a c'₁ * clkTransMatrix M b c'₂ *
            clkGapPotential M c'₁ c'₂) =
          clkTransMatrix M b c'₂ *
            ∑ c'₁ : Fin M, clkTransMatrix M a c'₁ * clkGapPotential M c'₁ c'₂ := fun c'₂ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [Finset.sum_comm]
      simp_rw [hrow_b]
      rw [clkTransMatrix_pos_sum hM hb1]
      simp only [hbM, ↓reduceDIte]
      have hstay_b : ∑ c'₁ : Fin M, clkTransMatrix M a c'₁ * clkGapPotential M c'₁ b ≤
          (2 : ℝ) ^ M + (2 : ℝ) ^ b.val - 2 * ((2 : ℝ) ^ a.val + 1) := by
        have hpt : ∀ c'₁ : Fin M,
            clkTransMatrix M a c'₁ * clkGapPotential M c'₁ b ≤
              clkTransMatrix M a c'₁ * ((2 : ℝ) ^ M + (2 : ℝ) ^ b.val - 2 * (2 : ℝ) ^ c'₁.val) :=
          fun c'₁ ↦ by
            rcases eq_or_lt_of_le (clkTransMatrix_nonneg M a c'₁) with ha0' | hapos
            · rw [← ha0']; simp
            · refine mul_le_mul_of_nonneg_left (clkGapPotential_le_of_val_le c'₁ b ?_) hapos.le
              rw [clkTransMatrix_apply] at hapos
              have hna0 : a.val ≠ 0 := by omega
              simp only [hna0, ↓reduceIte, haM, ↓reduceDIte] at hapos
              by_cases h1 : c'₁ = a
              · subst h1; omega
              · by_cases h2 : c'₁ = ⟨a.val + 1, haM⟩
                · subst h2; dsimp; omega
                · simp [h1, h2] at hapos
        have hlin := clkTransMatrix_pos_linear_sum hM ha1 haM ((2 : ℝ) ^ M + (2 : ℝ) ^ b.val) (-2)
        refine (Finset.sum_le_sum fun c'₁ _ ↦ hpt c'₁).trans_eq ?_
        calc ∑ c'₁ : Fin M,
              clkTransMatrix M a c'₁ * ((2 : ℝ) ^ M + (2 : ℝ) ^ b.val - 2 * (2 : ℝ) ^ c'₁.val)
            = ∑ c'₁ : Fin M, clkTransMatrix M a c'₁ *
                (((2 : ℝ) ^ M + (2 : ℝ) ^ b.val) + (-2 : ℝ) * (2 : ℝ) ^ c'₁.val) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = ((2 : ℝ) ^ M + (2 : ℝ) ^ b.val) + (-2 : ℝ) * ((2 : ℝ) ^ a.val + 1) := hlin
          _ = (2 : ℝ) ^ M + (2 : ℝ) ^ b.val - 2 * ((2 : ℝ) ^ a.val + 1) := by ring
      have hexit_b :
          ∑ c'₁ : Fin M, clkTransMatrix M a c'₁ * clkGapPotential M c'₁ ⟨0, by omega⟩ ≤
            (2 : ℝ) ^ M + ((2 : ℝ) ^ a.val + 1) - 2 := by
        have hpt : ∀ c'₁ : Fin M,
            clkTransMatrix M a c'₁ * clkGapPotential M c'₁ ⟨0, by omega⟩ ≤
              clkTransMatrix M a c'₁ * ((2 : ℝ) ^ M + (2 : ℝ) ^ c'₁.val - 2) := fun c'₁ ↦ by
          rcases eq_or_lt_of_le (clkTransMatrix_nonneg M a c'₁) with ha0' | hapos
          · rw [← ha0']; simp
          · have hc1 : 1 ≤ c'₁.val := by
              rw [clkTransMatrix_apply] at hapos
              have hna0 : a.val ≠ 0 := by omega
              simp only [hna0, ↓reduceIte, haM, ↓reduceDIte] at hapos
              by_cases h1 : c'₁ = a
              · subst h1; exact ha1
              · by_cases h2 : c'₁ = ⟨a.val + 1, haM⟩
                · subst h2; dsimp; omega
                · simp [h1, h2] at hapos
            rw [clkGapPotential_swap, clkGapPotential_of_lt (by dsimp; omega)]
            exact le_of_eq (by dsimp; norm_num)
        have hlin := clkTransMatrix_pos_linear_sum hM ha1 haM ((2 : ℝ) ^ M - 2) 1
        refine (Finset.sum_le_sum fun c'₁ _ ↦ hpt c'₁).trans_eq ?_
        calc ∑ c'₁ : Fin M, clkTransMatrix M a c'₁ * ((2 : ℝ) ^ M + (2 : ℝ) ^ c'₁.val - 2)
            = ∑ c'₁ : Fin M, clkTransMatrix M a c'₁ * (((2 : ℝ) ^ M - 2) + 1 * (2 : ℝ) ^ c'₁.val) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (2 : ℝ) ^ M - 2 + 1 * ((2 : ℝ) ^ a.val + 1) := hlin
          _ = (2 : ℝ) ^ M + ((2 : ℝ) ^ a.val + 1) - 2 := by ring
      have hzpow0 : 0 ≤ (2 : ℝ) ^ (-(b.val : ℤ)) := by positivity
      have hzpow1 : (2 : ℝ) ^ (-(b.val : ℤ)) ≤ 1 :=
        zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have h1sub : 0 ≤ 1 - (2 : ℝ) ^ (-(b.val : ℤ)) := by linarith
      have hcomb := add_le_add (mul_le_mul_of_nonneg_left hstay_b h1sub)
        (mul_le_mul_of_nonneg_left hexit_b hzpow0)
      have h2M_eq : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ b.val := by
        conv_lhs => rw [← hb_top, pow_succ']
      have hzb_M : (2 : ℝ) ^ (-(b.val : ℤ)) * (2 : ℝ) ^ M = 2 := by
        rw [h2M_eq, _root_.zpow_neg, zpow_natCast]
        field_simp [pow_ne_zero b.val (by norm_num : (2 : ℝ) ≠ 0)]
      have hzb_b : (2 : ℝ) ^ (-(b.val : ℤ)) * (2 : ℝ) ^ b.val = 1 := by
        rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero b.val (by norm_num))]
      have h3a : 3 * (2 : ℝ) ^ a.val + 1 ≤ 7 / 4 * (2 : ℝ) ^ b.val := by
        have ha_le : a.val + 1 ≤ b.val := by omega
        have hpa : 2 * (2 : ℝ) ^ a.val ≤ (2 : ℝ) ^ b.val := by
          have hp : (2 : ℝ) ^ (a.val + 1) ≤ (2 : ℝ) ^ b.val := pow_le_pow_right₀ one_le_two ha_le
          rwa [pow_succ'] at hp
        have hpb4 : (4 : ℝ) ≤ (2 : ℝ) ^ b.val := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 2 ≤ b.val)
        linarith
      have hmul_ab : (2 : ℝ) ^ (-(b.val : ℤ)) * (3 * (2 : ℝ) ^ a.val + 1) ≤ 7 / 4 := by
        have hle := mul_le_mul_of_nonneg_left h3a hzpow0
        calc (2 : ℝ) ^ (-(b.val : ℤ)) * (3 * (2 : ℝ) ^ a.val + 1)
            ≤ (2 : ℝ) ^ (-(b.val : ℤ)) * (7 / 4 * (2 : ℝ) ^ b.val) := hle
          _ = 7 / 4 * ((2 : ℝ) ^ (-(b.val : ℤ)) * (2 : ℝ) ^ b.val) := by ring
          _ = 7 / 4 := by rw [hzb_b, mul_one]
      have hid :
          (1 - (2 : ℝ) ^ (-(b.val : ℤ))) *
              ((2 : ℝ) ^ M + (2 : ℝ) ^ b.val - 2 * ((2 : ℝ) ^ a.val + 1)) +
            (2 : ℝ) ^ (-(b.val : ℤ)) * ((2 : ℝ) ^ M + ((2 : ℝ) ^ a.val + 1) - 2) =
          ((2 : ℝ) ^ M + (2 : ℝ) ^ b.val - 2 * (2 : ℝ) ^ a.val) -
            (2 : ℝ) ^ (-(b.val : ℤ)) * (2 : ℝ) ^ M -
            (2 : ℝ) ^ (-(b.val : ℤ)) * (2 : ℝ) ^ b.val - 2 +
            (2 : ℝ) ^ (-(b.val : ℤ)) * (2 : ℝ) ^ M +
            (2 : ℝ) ^ (-(b.val : ℤ)) * (3 * (2 : ℝ) ^ a.val + 1) := by
        ring
      rw [hid, hzb_M, hzb_b] at hcomb
      linarith

theorem clkTransMatrix_gapPotential_drift {M : ℕ} (hM : 2 ≤ M) {c₁ c₂ : Fin M}
    (hne : c₁ ≠ c₂) :
    ∑ c'₁ : Fin M, ∑ c'₂ : Fin M,
        clkTransMatrix M c₁ c'₁ * clkTransMatrix M c₂ c'₂ * clkGapPotential M c'₁ c'₂ ≤
      clkGapPotential M c₁ c₂ - 1 := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact clkTransMatrix_gapPotential_drift_lt hM hlt
  · rw [clkGapPotential_swap M c₁ c₂, Finset.sum_comm]
    refine (Finset.sum_congr rfl fun c'₂ _ ↦ Finset.sum_congr rfl fun c'₁ _ ↦ ?_).trans_le
      (clkTransMatrix_gapPotential_drift_lt hM hgt)
    rw [clkGapPotential_swap M c'₁ c'₂]
    ring

end Papers.arxiv_2406_06312

end
