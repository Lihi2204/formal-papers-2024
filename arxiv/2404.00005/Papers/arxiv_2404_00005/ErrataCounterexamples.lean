/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janina Tikko, "Introduction: Swarm-based
   gradient descent for non convex optimization", arXiv:2404.00005,
   https://arxiv.org/abs/2404.00005. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00005.StepSizeAndDescent

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Compiled-Source Mathematical Discrepancies

Compiling genuine-carrier counterexamples documenting the mathematical discrepancies in
`Thesis.tex` (`arXiv:2404.00005`):

1. **Proposition 5.2 (`Thesis.tex:831`) — omitted `- F(x^*)` and strict `<` at stationary
   initialization:**
   * Counterexample 1a (`errata_prop52_neg_min_counterexample`): on `ℝ` with `2`-smooth objective
     `F(x) = x² - 1` (`g(x) = 2 x`) and a `Fin 1` swarm initialized at `x₀ ≡ 0`, `F(0) = -1 < 0`,
     every SBGD iterate stays at `0` with zero gradient, so the LHS series in (5.2.2) is `0` while
     `C * min_i F(x_i^0) = -C < 0` for every `C > 0`.
   * Counterexample 1b (`errata_prop52_strict_lt_counterexample`): on `ℝ` with `2`-smooth
     objective `F(x) = x²` (`g(x) = 2 x`) and `x₀ ≡ 0`, `F(0) = 0`, so `0 < C * F(0)` fails for
     every `C : ℝ`.
2. **Proof of Proposition 5.2 (`Thesis.tex:854–866`) — overtaking in Scenario 2:**
   * Counterexample 2 (`errata_prop52_scenario2_overtaking_counterexample`): on `ℝ` with `F(x) = x`
     and `Fin 4` agents at `x = ![1/3, 1/100, 0, 1]` with probability-simplex masses
     `m = ![49/100, 48/100, 2/100, 1/100]` (`p = 1`, active minimizer `i_n = 2`, previous heaviest
     agent `j_n = 0`), Scenario 2 holds under both `m' 2 < m' 0` and `m' 2 < maxMass m'` because
     intermediate agent `k = 1` overtakes `j_n = 0`, falsifying both
     `maxMass m' = (1 - η_{j_n}) * maxMass m` and `relMass m' 2 > η_{j_n} / (1 - η_{j_n})`.
3. **Theorem 5.4 (`Thesis.tex:982–984`) — omitted `(2 - β) / β` scaling factor in `C`:**
   * Counterexample 3 (`errata_thm54_riccati_constant_counterexample`): for `β = 3 / 2 ∈ (1, 2)`
     (`2 / β = 4 / 3`, `β / (2 - β) = 3`), `c = 1`, and exact Riccati sequence
     `E_{k+1} = E_k - c * E_k ^ (2 / β)` initialized at `E₀ = 1 / 8`, the sequence satisfies every
     stepwise Łojasiewicz-Riccati inequality `E_{k+1} ≤ E_k - c * E_k ^ (2 / β)` with `E_k > 0`,
     yet at `k = 4` we have `E₄ ≥ 1 / 58 > 1 / 64 = C_unscaled * (1 / 4) ^ (β / (2 - β))` and at
     `k = 5` we have `E₅ ≥ 1 / 80 > 1 / 125 = C_unscaled * (1 / 5) ^ (β / (2 - β))` where
     `C_unscaled = (1 / c) ^ (β / (2 - β)) = 1`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical context and sharp repairs.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_00005

section Counterexample1

/-- Smooth shifted quadratic `F(x) = x² - 1` on `ℝ` achieving negative minimum `F(0) = -1`. -/
def shiftedSqObj (x : ℝ) : ℝ :=
  x ^ 2 - 1

/-- Evaluation lemma for `shiftedSqObj`. -/
@[simp]
theorem shiftedSqObj_apply (x : ℝ) : shiftedSqObj x = x ^ 2 - 1 := by
  unfold shiftedSqObj
  rfl

/-- Unshifted smooth quadratic `F(x) = x²` on `ℝ` with `F(0) = 0`. -/
def sqObj (x : ℝ) : ℝ :=
  x ^ 2

/-- Evaluation lemma for `sqObj`. -/
@[simp]
theorem sqObj_apply (x : ℝ) : sqObj x = x ^ 2 := by
  unfold sqObj
  rfl

/-- Exact gradient `g(x) = 2 x` shared by `shiftedSqObj` and `sqObj` on `ℝ`. -/
def twoMulGrad (x : ℝ) : ℝ :=
  2 * x

/-- Evaluation lemma for `twoMulGrad`. -/
@[simp]
theorem twoMulGrad_apply (x : ℝ) : twoMulGrad x = 2 * x := by
  unfold twoMulGrad
  rfl

/-- `sqObj` has `2`-Lipschitz gradient `twoMulGrad` on `ℝ`. -/
theorem hasLipschitzGrad_sqObj : TauCeti.HasLipschitzGrad 2 sqObj twoMulGrad := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, ?_, ?_⟩
  · intro x
    have hd : HasDerivAt sqObj (2 * x) x := by
      have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
      have heq : 2 * x ^ (2 - 1) = 2 * x := by ring
      exact heq ▸ hp
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp [twoMulGrad, mul_comm]
  · intro x y
    simp only [twoMulGrad_apply, Real.norm_eq_abs]
    have hsub : 2 * x - 2 * y = 2 * (x - y) := by ring
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- `shiftedSqObj` has `2`-Lipschitz gradient `twoMulGrad` on `ℝ`. -/
theorem hasLipschitzGrad_shiftedSqObj : TauCeti.HasLipschitzGrad 2 shiftedSqObj twoMulGrad := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, ?_, ?_⟩
  · intro x
    have hd : HasDerivAt shiftedSqObj (2 * x) x := by
      have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
      have hs := hp.sub_const (1 : ℝ)
      have heq : 2 * x ^ (2 - 1) = 2 * x := by ring
      exact heq ▸ hs
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp [twoMulGrad, mul_comm]
  · exact hasLipschitzGrad_sqObj.lipschitz

/-- When initialized at `x₀ ≡ 0` with `g(0) = 0`, every iterate of `sbgdRun` stays at position `0`.
-/
private theorem sbgdRun_pos_eq_zero_of_grad_zero {F : ℝ → ℝ} {g : ℝ → ℝ} (hg0 : g 0 = 0)
    {L γ lam p q : ℝ} (hp : 0 < p) (n : ℕ) (i : Fin 1) :
    (sbgdRun F g L γ lam p q hp (fun _ : Fin 1 ↦ (0 : ℝ)) n).pos i = 0 := by
  induction n with
  | zero =>
    rw [sbgdRun_zero, Swarm.init_pos]
  | succ k ih =>
    rw [sbgdRun_succ, sbgdStep_pos]
    set s := sbgdRun F g L γ lam p q hp (fun _ : Fin 1 ↦ (0 : ℝ)) k
    set m' := (sbgdStep F g L γ lam p q s (isSimplexMass_sbgdRun F g L γ lam p q hp _ k)).mass
    by_cases hpos : 0 < m' i
    · rw [positionUpdate_of_pos F g L γ lam q s.pos m' hpos, ih, hg0, smul_zero, sub_zero]
    · rw [positionUpdate_of_nonpos F g L γ lam q s.pos m' (not_lt.1 hpos), ih]

/-- **Counterexample 1a (`Proposition 5.2`, `Thesis.tex:831` — omitted `- F(x^*)`):**
for `F(x) = x² - 1` on `ℝ` (`2`-Lipschitz gradient `g(x) = 2 x`), `Fin 1` agent initialized at
`0` has SBGD trajectory identically at `0`, zero gradient norm series `∑' n, 0 = 0`, and negative
initial objective `F(0) = -1`, so `∑' n, ... < C * F(0)` is false for every `C > 0`. -/
theorem errata_prop52_neg_min_counterexample :
    TauCeti.HasLipschitzGrad 2 shiftedSqObj twoMulGrad ∧
    (∀ n : ℕ, ∀ i : Fin 1,
      (sbgdRun shiftedSqObj twoMulGrad 2 (1 / 2) (1 / 2) 1 1 zero_lt_one
        (fun _ ↦ (0 : ℝ)) n).pos i = 0) ∧
    (∑' n : ℕ,
      let s := sbgdRun shiftedSqObj twoMulGrad 2 (1 / 2) (1 / 2) 1 1 zero_lt_one
        (fun _ : Fin 1 ↦ (0 : ℝ)) n
      let hm := isSimplexMass_sbgdRun shiftedSqObj twoMulGrad 2 (1 / 2) (1 / 2) 1 1 zero_lt_one
        (fun _ : Fin 1 ↦ (0 : ℝ)) n
      let gPlus := ‖twoMulGrad (s.pos (chosenMaxMassIdx s.mass))‖
      let gMinus := ‖twoMulGrad (s.pos (chosenMinIdx shiftedSqObj s hm))‖
      min gPlus (min gMinus (gPlus * gMinus)) ^ 2) = 0 ∧
    ∀ C : ℝ, 0 < C → ¬ ((0 : ℝ) < C * shiftedSqObj 0) := by
  have hg0 : twoMulGrad 0 = 0 := by simp
  have hpos : ∀ n : ℕ, ∀ i : Fin 1,
      (sbgdRun shiftedSqObj twoMulGrad 2 (1 / 2) (1 / 2) 1 1 zero_lt_one
        (fun _ ↦ (0 : ℝ)) n).pos i = 0 :=
    sbgdRun_pos_eq_zero_of_grad_zero hg0 zero_lt_one
  refine ⟨hasLipschitzGrad_shiftedSqObj, hpos, ?_, ?_⟩
  · have hterm : (fun n : ℕ ↦
        let s := sbgdRun shiftedSqObj twoMulGrad 2 (1 / 2) (1 / 2) 1 1 zero_lt_one
          (fun _ : Fin 1 ↦ (0 : ℝ)) n
        let hm := isSimplexMass_sbgdRun shiftedSqObj twoMulGrad 2 (1 / 2) (1 / 2) 1 1 zero_lt_one
          (fun _ : Fin 1 ↦ (0 : ℝ)) n
        let gPlus := ‖twoMulGrad (s.pos (chosenMaxMassIdx s.mass))‖
        let gMinus := ‖twoMulGrad (s.pos (chosenMinIdx shiftedSqObj s hm))‖
        min gPlus (min gMinus (gPlus * gMinus)) ^ 2) = fun _ : ℕ ↦ (0 : ℝ) := by
      ext n
      dsimp only
      rw [hpos n _, hpos n _, hg0]
      norm_num
    rw [hterm, tsum_zero]
  · intro C hC
    simp only [shiftedSqObj_apply]
    linarith

/-- **Counterexample 1b (`Proposition 5.2`, `Thesis.tex:831` — strict `<` at stationary
initialization):** for `F(x) = x² ≥ 0` on `ℝ` (`2`-Lipschitz gradient `g(x) = 2 x`) initialized at
the global minimizer `x₀ ≡ 0`, `F(0) = 0` and the strict inequality `0 < C * F(0)` fails for every
`C : ℝ`. -/
theorem errata_prop52_strict_lt_counterexample :
    TauCeti.HasLipschitzGrad 2 sqObj twoMulGrad ∧
    sqObj 0 = 0 ∧
    ∀ C : ℝ, ¬ ((0 : ℝ) < C * sqObj 0) := by
  refine ⟨hasLipschitzGrad_sqObj, by simp, ?_⟩
  intro C
  simp

end Counterexample1

section Counterexample2

/-- Four-agent positions `![1/3, 1/100, 0, 1]` on `ℝ` for the Scenario 2 overtaking
counterexample. -/
def overtakingPos : Fin 4 → ℝ :=
  ![1 / 3, 1 / 100, 0, 1]

/-- Four-agent probability-simplex masses `![49/100, 48/100, 2/100, 1/100]` for the Scenario 2
overtaking counterexample (`j_n = 0` has initial maximum mass `49 / 100`, intermediate agent
`k = 1` has mass `48 / 100`, `i_n = 2` is the active minimizer with mass `2 / 100`, and `3` is the
active maximizer with mass `1 / 100`). -/
def overtakingMass : Fin 4 → ℝ :=
  ![49 / 100, 48 / 100, 2 / 100, 1 / 100]

/-- `overtakingMass` is a valid probability-simplex mass vector on `Fin 4`. -/
theorem isSimplexMass_overtakingMass : IsSimplexMass overtakingMass := by
  rw [isSimplexMass_iff]
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [overtakingMass]
  · simp [Fin.sum_univ_four, overtakingMass]
    norm_num

/-- Minimum active objective value `fMin id overtakingPos overtakingMass = 0` attained at `i_n = 2`.
-/
private theorem fMin_overtaking :
    fMin id overtakingPos overtakingMass
      (activeAgents_nonempty_of_isSimplexMass isSimplexMass_overtakingMass) = 0 := by
  set hne := activeAgents_nonempty_of_isSimplexMass isSimplexMass_overtakingMass
  apply le_antisymm
  · have h2 : (0 : ℝ) < overtakingMass 2 := by norm_num [overtakingMass]
    simpa [overtakingPos] using fMin_le_apply id overtakingPos overtakingMass hne h2
  · obtain ⟨i, _, hval⟩ := exists_active_eq_fMin id overtakingPos overtakingMass hne
    rw [← hval]
    fin_cases i <;> norm_num [overtakingPos]

/-- Maximum active objective value `fMax id overtakingPos overtakingMass = 1` attained at `3`. -/
private theorem fMax_overtaking :
    fMax id overtakingPos overtakingMass
      (activeAgents_nonempty_of_isSimplexMass isSimplexMass_overtakingMass) = 1 := by
  set hne := activeAgents_nonempty_of_isSimplexMass isSimplexMass_overtakingMass
  apply le_antisymm
  · obtain ⟨i, _, hval⟩ := exists_active_eq_fMax id overtakingPos overtakingMass hne
    rw [← hval]
    fin_cases i <;> norm_num [overtakingPos]
  · have h3 : (0 : ℝ) < overtakingMass 3 := by norm_num [overtakingMass]
    simpa [overtakingPos] using apply_le_fMax id overtakingPos overtakingMass hne h3

/-- Initial maximum mass `maxMass overtakingMass = 49 / 100`, attained at `j_n = 0`. -/
private theorem maxMass_overtakingMass : maxMass overtakingMass = 49 / 100 := by
  apply le_antisymm
  · obtain ⟨j, hj⟩ := exists_eq_maxMass overtakingMass
    rw [← hj]
    fin_cases j <;> norm_num [overtakingMass]
  · simpa [overtakingMass] using le_maxMass overtakingMass 0

/-- **Counterexample 2 (`Proof of Proposition 5.2`, `Thesis.tex:854–866` — overtaking in Scenario
2):** with `F = id` on `ℝ`, positions `overtakingPos = ![1/3, 1/100, 0, 1]`, valid all-positive
masses `overtakingMass = ![49/100, 48/100, 2/100, 1/100]`, `p = 1`, active minimizer `i_n = 2`,
and previous heaviest agent `j_n = 0`:
1. `j_n = 0` attains `maxMass overtakingMass = 49 / 100`, and `i_n = 2` attains `fMin = 0`.
2. After `m' = massUpdate id overtakingPos overtakingMass hne 1 2`, Scenario 2 holds under both
   readings (`m' 2 < m' 0` and `m' 2 < maxMass m'`), because `m' 2 = 5944 / 30000`,
   `m' 0 = 49 / 150 = 9800 / 30000`, and `m' 1 = 4752 / 10000 = 14256 / 30000 = maxMass m'`.
3. Intermediate agent `1` overtakes `0`, falsifying both
   `maxMass m' = (1 - η_0) * maxMass m` (`4752 / 10000 ≠ 49 / 150`) and
   `relMass m' 2 > η_0 / (1 - η_0)` (`5944 / 14256 < 1 / 2`). -/
theorem errata_prop52_scenario2_overtaking_counterexample :
    let hne := activeAgents_nonempty_of_isSimplexMass isSimplexMass_overtakingMass
    let m' := massUpdate id overtakingPos overtakingMass hne 1 2
    IsSimplexMass overtakingMass ∧
    (∀ i : Fin 4, 0 < overtakingMass i) ∧
    overtakingMass 0 = maxMass overtakingMass ∧
    id (overtakingPos 2) = fMin id overtakingPos overtakingMass hne ∧
    m' 2 < m' 0 ∧
    m' 2 < maxMass m' ∧
    maxMass m' ≠ (1 - relHeight id overtakingPos overtakingMass hne 0) * maxMass overtakingMass ∧
    ¬ (relMass m' 2 >
        relHeight id overtakingPos overtakingMass hne 0 /
          (1 - relHeight id overtakingPos overtakingMass hne 0)) := by
  intro hne m'
  have hrel0 : relHeight id overtakingPos overtakingMass hne 0 = 1 / 3 := by
    rw [relHeight_def, fMin_overtaking, fMax_overtaking]
    norm_num [overtakingPos]
  have hrel1 : relHeight id overtakingPos overtakingMass hne 1 = 1 / 100 := by
    rw [relHeight_def, fMin_overtaking, fMax_overtaking]
    norm_num [overtakingPos]
  have hrel3 : relHeight id overtakingPos overtakingMass hne 3 = 1 := by
    rw [relHeight_def, fMin_overtaking, fMax_overtaking]
    norm_num [overtakingPos]
  have hm'0 : m' 0 = 49 / 150 := by
    dsimp only [m']
    rw [massUpdate_ne_of_pos id overtakingPos overtakingMass hne 1 (by decide)
      (by norm_num [overtakingMass])]
    rw [commKernel_one, hrel0]
    norm_num [overtakingMass]
  have hm'1 : m' 1 = 4752 / 10000 := by
    dsimp only [m']
    rw [massUpdate_ne_of_pos id overtakingPos overtakingMass hne 1 (by decide)
      (by norm_num [overtakingMass])]
    rw [commKernel_one, hrel1]
    norm_num [overtakingMass]
  have hm'3 : m' 3 = 0 := by
    dsimp only [m']
    rw [massUpdate_ne_of_pos id overtakingPos overtakingMass hne 1 (by decide)
      (by norm_num [overtakingMass])]
    rw [commKernel_one, hrel3]
    norm_num [overtakingMass]
  have hm'2 : m' 2 = 5944 / 30000 := by
    have hsum := (isSimplexMass_iff.1 (isSimplexMass_massUpdate id overtakingPos
      isSimplexMass_overtakingMass hne zero_lt_one 2)).2
    change ∑ i : Fin 4, m' i = 1 at hsum
    rw [Fin.sum_univ_four, hm'0, hm'1, hm'3] at hsum
    linarith
  have hmax_m' : maxMass m' = 4752 / 10000 := by
    apply le_antisymm
    · obtain ⟨j, hj⟩ := exists_eq_maxMass m'
      rw [← hj]
      fin_cases j
      · change m' 0 ≤ 4752 / 10000; linarith [hm'0]
      · change m' 1 ≤ 4752 / 10000; linarith [hm'1]
      · change m' 2 ≤ 4752 / 10000; linarith [hm'2]
      · change m' 3 ≤ 4752 / 10000; linarith [hm'3]
    · have hle := le_maxMass m' 1
      linarith [hm'1]
  refine ⟨isSimplexMass_overtakingMass, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [overtakingMass]
  · rw [maxMass_overtakingMass]
    norm_num [overtakingMass]
  · rw [fMin_overtaking]
    norm_num [overtakingPos]
  · linarith [hm'2, hm'0]
  · linarith [hm'2, hmax_m']
  · rw [hmax_m', hrel0, maxMass_overtakingMass]
    norm_num
  · rw [relMass_def, hm'2, hmax_m', hrel0]
    norm_num

end Counterexample2

section Counterexample3

/-- Exact Riccati test sequence `E_{k+1} = E_k - E_k ^ (4 / 3)` initialized at `E₀ = 1 / 8`,
corresponding to `β = 3 / 2 ∈ (1, 2)` (`2 / β = 4 / 3`) and `c = λ h_- μ ^ (2 / β) = 1`. -/
def riccatiCounterexampleSeq : ℕ → ℝ
  | 0 => 1 / 8
  | k + 1 => riccatiCounterexampleSeq k - riccatiCounterexampleSeq k ^ (4 / 3 : ℝ)

/-- Initial value `riccatiCounterexampleSeq 0 = 1 / 8`. -/
@[simp]
theorem riccatiCounterexampleSeq_zero : riccatiCounterexampleSeq 0 = 1 / 8 := by
  unfold riccatiCounterexampleSeq
  rfl

/-- Recurrence relation for `riccatiCounterexampleSeq`. -/
@[simp]
theorem riccatiCounterexampleSeq_succ (k : ℕ) :
    riccatiCounterexampleSeq (k + 1) =
      riccatiCounterexampleSeq k - riccatiCounterexampleSeq k ^ (4 / 3 : ℝ) := by
  rw [riccatiCounterexampleSeq]

/-- Helper identity `(a ^ 3) ^ (4 / 3 : ℝ) = a ^ 4` for `0 ≤ a`. -/
private theorem cube_rpow_four_thirds {a : ℝ} (ha : 0 ≤ a) :
    (a ^ 3) ^ (4 / 3 : ℝ) = a ^ 4 := by
  rw [← Real.rpow_natCast a 3, ← Real.rpow_mul ha]
  norm_num

/-- Monotonicity of the Riccati map `x ↦ x - x ^ (4 / 3)` on `[0, 1 / 8]`. -/
private theorem riccati_step_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 8) :
    a - a ^ (4 / 3 : ℝ) ≤ b - b ^ (4 / 3 : ℝ) := by
  by_cases h0 : a = 0
  · subst h0
    rw [Real.zero_rpow (by norm_num), sub_zero]
    by_cases hb0 : b = 0
    · subst hb0
      rw [Real.zero_rpow (by norm_num), sub_zero]
    · have hb_pos : 0 < b := lt_of_le_of_ne hab (Ne.symm hb0)
      have hsplit : b ^ (4 / 3 : ℝ) = b * b ^ (1 / 3 : ℝ) := by
        rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hb_pos, Real.rpow_one]
      have hb3 : b ^ (1 / 3 : ℝ) ≤ 1 / 2 := by
        have hm := Real.rpow_le_rpow hb_pos.le hb (by norm_num : (0 : ℝ) ≤ 1 / 3)
        have he : (1 / 8 : ℝ) ^ (1 / 3 : ℝ) = 1 / 2 := by
          rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num,
            ← Real.rpow_natCast (1 / 2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact hm.trans_eq he
      rw [hsplit]
      nlinarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
    have hb_pos : 0 < b := ha_pos.trans_le hab
    set u := a ^ (1 / 3 : ℝ)
    set v := b ^ (1 / 3 : ℝ)
    have hu0 : 0 ≤ u := Real.rpow_nonneg ha _
    have huv : u ≤ v := Real.rpow_le_rpow ha hab (by norm_num)
    have hv : v ≤ 1 / 2 := by
      have hm := Real.rpow_le_rpow hb_pos.le hb (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have he : (1 / 8 : ℝ) ^ (1 / 3 : ℝ) = 1 / 2 := by
        rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num,
          ← Real.rpow_natCast (1 / 2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact hm.trans_eq he
    have hau : a = u ^ 3 := by
      dsimp only [u]
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul ha]
      norm_num
    have hbv : b = v ^ 3 := by
      dsimp only [v]
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hb_pos.le]
      norm_num
    have hau4 : a ^ (4 / 3 : ℝ) = u ^ 4 := by
      rw [hau, cube_rpow_four_thirds hu0]
    have hbv4 : b ^ (4 / 3 : ℝ) = v ^ 4 := by
      rw [hbv, cube_rpow_four_thirds (hu0.trans huv)]
    rw [hau4, hbv4, hau, hbv]
    have hfac :
        (v ^ 3 - v ^ 4) - (u ^ 3 - u ^ 4) =
          (v - u) * (v ^ 2 * (1 - v) + v * u * (1 - v - u) + u ^ 2 * (1 - u)) := by
      ring
    have hnonneg : 0 ≤ (v - u) * (v ^ 2 * (1 - v) + v * u * (1 - v - u) + u ^ 2 * (1 - u)) := by
      refine mul_nonneg (sub_nonneg.2 huv) ?_
      have h1v : 0 ≤ 1 - v := by linarith
      have h1vu : 0 ≤ 1 - v - u := by linarith
      have h1u : 0 ≤ 1 - u := by linarith
      positivity
    linarith

/-- Every iterate of `riccatiCounterexampleSeq` stays strictly in `(0, 1 / 8]`. -/
theorem riccatiCounterexampleSeq_bounds (k : ℕ) :
    0 < riccatiCounterexampleSeq k ∧ riccatiCounterexampleSeq k ≤ 1 / 8 := by
  induction k with
  | zero =>
    rw [riccatiCounterexampleSeq_zero]
    constructor <;> norm_num
  | succ n ih =>
    rw [riccatiCounterexampleSeq_succ]
    have hpos : 0 < riccatiCounterexampleSeq n := ih.1
    have hle : riccatiCounterexampleSeq n ≤ 1 / 8 := ih.2
    have hrpow_pos : 0 < riccatiCounterexampleSeq n ^ (4 / 3 : ℝ) :=
      Real.rpow_pos_of_pos hpos _
    have hsplit :
        riccatiCounterexampleSeq n ^ (4 / 3 : ℝ) =
          riccatiCounterexampleSeq n * riccatiCounterexampleSeq n ^ (1 / 3 : ℝ) := by
      conv_lhs =>
        rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hpos, Real.rpow_one]
    have hthird_le : riccatiCounterexampleSeq n ^ (1 / 3 : ℝ) ≤ 1 / 2 := by
      have hmono : riccatiCounterexampleSeq n ^ (1 / 3 : ℝ) ≤ (1 / 8 : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow hpos.le hle (by norm_num)
      have height : (1 / 8 : ℝ) ^ (1 / 3 : ℝ) = 1 / 2 := by
        have hcube : (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
        rw [hcube, ← Real.rpow_natCast (1 / 2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact hmono.trans_eq height
    constructor
    · rw [hsplit]
      nlinarith
    · linarith

/-- Helper bound `a ^ (4 / 3 : ℝ) ≤ b` for `0 ≤ a`, `0 ≤ b` whenever `a ^ 4 ≤ b ^ 3`. -/
private theorem rpow_four_thirds_le_of_pow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpow : a ^ 4 ≤ b ^ 3) : a ^ (4 / 3 : ℝ) ≤ b := by
  have hm : (a ^ 4) ^ (1 / 3 : ℝ) ≤ (b ^ 3) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hl : (a ^ 4) ^ (1 / 3 : ℝ) = a ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast a 4, ← Real.rpow_mul ha]
    norm_num
  have hr : (b ^ 3) ^ (1 / 3 : ℝ) = b := by
    rw [← Real.rpow_natCast b 3, ← Real.rpow_mul hb]
    norm_num
  linarith

/-- Lower bounds `1 / 58 ≤ riccatiCounterexampleSeq 4` and
`1 / 80 ≤ riccatiCounterexampleSeq 5` proved by exact rational bounds and step monotonicity. -/
private theorem riccatiCounterexampleSeq_four_five_ge :
    1 / 58 ≤ riccatiCounterexampleSeq 4 ∧ 1 / 80 ≤ riccatiCounterexampleSeq 5 := by
  have h1_rpow : (1 / 8 : ℝ) ^ (4 / 3 : ℝ) = 1 / 16 := by
    have hcube : (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
    rw [hcube, cube_rpow_four_thirds (by norm_num)]
    norm_num
  have hE1 : riccatiCounterexampleSeq 1 = 1 / 16 := by
    rw [riccatiCounterexampleSeq_succ, riccatiCounterexampleSeq_zero, h1_rpow]
    norm_num
  have h16_rpow : (1 / 16 : ℝ) ^ (4 / 3 : ℝ) ≤ 1 / 40 :=
    rpow_four_thirds_le_of_pow_le (by norm_num) (by norm_num) (by norm_num)
  have hE2_ge : 3 / 80 ≤ riccatiCounterexampleSeq 2 := by
    rw [riccatiCounterexampleSeq_succ, hE1]
    linarith
  have h3_80_rpow : (3 / 80 : ℝ) ^ (4 / 3 : ℝ) ≤ 1 / 79 :=
    rpow_four_thirds_le_of_pow_le (by norm_num) (by norm_num) (by norm_num)
  have hE3_ge : 1 / 41 ≤ riccatiCounterexampleSeq 3 := by
    rw [riccatiCounterexampleSeq_succ]
    have hm := riccati_step_mono (by norm_num) hE2_ge (riccatiCounterexampleSeq_bounds 2).2
    linarith
  have h1_41_rpow : (1 / 41 : ℝ) ^ (4 / 3 : ℝ) ≤ 1 / 140 :=
    rpow_four_thirds_le_of_pow_le (by norm_num) (by norm_num) (by norm_num)
  have hE4_ge : 1 / 58 ≤ riccatiCounterexampleSeq 4 := by
    rw [riccatiCounterexampleSeq_succ]
    have hm := riccati_step_mono (by norm_num) hE3_ge (riccatiCounterexampleSeq_bounds 3).2
    linarith
  have h1_58_rpow : (1 / 58 : ℝ) ^ (4 / 3 : ℝ) ≤ 1 / 224 :=
    rpow_four_thirds_le_of_pow_le (by norm_num) (by norm_num) (by norm_num)
  have hE5_ge : 1 / 80 ≤ riccatiCounterexampleSeq 5 := by
    rw [riccatiCounterexampleSeq_succ]
    have hm := riccati_step_mono (by norm_num) hE4_ge (riccatiCounterexampleSeq_bounds 4).2
    linarith
  exact ⟨hE4_ge, hE5_ge⟩

/-- **Counterexample 3 (`Theorem 5.4`, `Thesis.tex:982–984` — omitted `(2 - β) / β` scaling factor
in `C`):** for `β = 3 / 2 ∈ (1, 2)` and `c = 1`, `riccatiCounterexampleSeq` satisfies `0 < E_k`
and the Riccati decay inequality `E_{k+1} ≤ E_k - c * E_k ^ (2 / β)` for every `k : ℕ`, yet it
strictly exceeds the unscaled bound `C_unscaled * (1 / k) ^ (β / (2 - β))` with
`C_unscaled = (1 / c) ^ (β / (2 - β)) = 1` at both `k = 4` (`E₄ ≥ 1 / 58 > 1 / 64`) and `k = 5`
(`E₅ ≥ 1 / 80 > 1 / 125`). -/
theorem errata_thm54_riccati_constant_counterexample :
    let β : ℝ := 3 / 2
    let c : ℝ := 1
    let cUnscaled : ℝ := (1 / c) ^ (β / (2 - β))
    1 < β ∧ β < 2 ∧ 0 < c ∧
    (∀ k : ℕ, 0 < riccatiCounterexampleSeq k) ∧
    (∀ k : ℕ,
      riccatiCounterexampleSeq (k + 1) ≤
        riccatiCounterexampleSeq k - c * riccatiCounterexampleSeq k ^ (2 / β)) ∧
    cUnscaled * (1 / (4 : ℝ)) ^ (β / (2 - β)) < riccatiCounterexampleSeq 4 ∧
    cUnscaled * (1 / (5 : ℝ)) ^ (β / (2 - β)) < riccatiCounterexampleSeq 5 := by
  dsimp only
  have hexp : (2 : ℝ) / (3 / 2 : ℝ) = 4 / 3 := by norm_num
  have hbeta' : (3 / 2 : ℝ) / (2 - 3 / 2 : ℝ) = 3 := by norm_num
  obtain ⟨hE4, hE5⟩ := riccatiCounterexampleSeq_four_five_ge
  refine ⟨by norm_num, by norm_num, by norm_num, fun k ↦ (riccatiCounterexampleSeq_bounds k).1,
    ?_, ?_, ?_⟩
  · intro k
    rw [hexp, one_mul, riccatiCounterexampleSeq_succ]
  · rw [hbeta']
    have hlhs : ((1 : ℝ) / 1) ^ (3 : ℝ) * (1 / 4 : ℝ) ^ (3 : ℝ) = 1 / 64 := by
      rw [Real.rpow_ofNat, Real.rpow_ofNat]
      norm_num
    linarith
  · rw [hbeta']
    have hlhs : ((1 : ℝ) / 1) ^ (3 : ℝ) * (1 / 5 : ℝ) ^ (3 : ℝ) = 1 / 125 := by
      rw [Real.rpow_ofNat, Real.rpow_ofNat]
      norm_num
    linarith

end Counterexample3

end Papers.arxiv_2404_00005
