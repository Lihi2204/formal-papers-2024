module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Suk, Ji Zeng, "3-uniform monotone
   paths and multicolor Ramsey numbers", arXiv:2411.15649, https://arxiv.org/abs/2411.15649.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15649.LowerBound
public import Papers.arxiv_2411_15649.UpperBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Order.LiminfLimsup

/-!
# Main Theorems and Asymptotic Equivalence for Monotone Paths with Jumps

This module assembles the headline results of Suk and Zeng (*"3-uniform monotone paths and
multicolor Ramsey numbers"*, `arXiv:2411.15649`):

1. **Main two-sided bound**: for every positive integer `n ≥ 1`,
   `r(3; n) ≤ R(P_{n+2}, \mathcal{J}_n) ≤ 4^n · r(3; n)`.
2. **Power-path corollaries and general `m, n ≥ 3` theorem**:
   - `r(3; n) ≤ R(P_{n+2}, P_{3n}^4)` for every `n ≥ 1` (proved unconditionally via a direct
     constant color-`1` witness at `n = 1` where `P_3^4` is edgeless, and via the jump-family bound
     for `n ≥ 2`).
   - `r(m; n) ≤ R(P_{n+2}, P_{mn}^{m+1})` for all integers `m, n ≥ 3`.
3. **Exponential-growth equivalence (`Problem \ref{prob}`)**: `n`-th root inequalities
   `r(3; n)^(1/n) ≤ R(P_{n+2}, \mathcal{J}_n)^(1/n) ≤ 4 · r(3; n)^(1/n)` for `n ≥ 1`, yielding
   equivalences between exponential upper bounds (`∃ C, ... ≤ C ^ n`), eventual boundedness of
   `n`-th roots, and `Tendsto ... atTop atTop` divergence.
4. **Concrete non-vacuity and separation witnesses at `n = 1, 2`**: exact evaluation `r(3; 1) = 3`,
   `r(3; 2) = 6`, bounds `3 ≤ R(P_3, \mathcal{J}_1) ≤ 12` and `6 ≤ R(P_4, \mathcal{J}_2) ≤ 96`,
   and explicit containment/non-containment checks on canonical objects.

## Main declarations

* `Papers.arxiv_2411_15649.multicolorCliqueRamsey_three_le_orderedRamseyFamily_le`: main
  two-sided inequality `r(3; n) ≤ R(P_{n+2}, \mathcal{J}_n) ≤ 4 ^ n * r(3; n)` for `1 ≤ n`.
* `Papers.arxiv_2411_15649.multicolorCliqueRamsey_three_le_orderedHypergraphRamsey_powerPath_4`:
  corollary `r(3; n) ≤ R(P_{n+2}, P_{3n}^4)` for every `1 ≤ n`.
* `Papers.arxiv_2411_15649.multicolorCliqueRamsey_le_orderedHypergraphRamsey_powerPath_main`:
  generalized lower bound `r(m; n) ≤ R(P_{n+2}, P_{mn}^{m+1})` for `3 ≤ m`, `3 ≤ n`.
* `Papers.arxiv_2411_15649.rpow_inv_multicolorCliqueRamsey_three_le`,
  `Papers.arxiv_2411_15649.rpow_inv_orderedRamseyFamily_le_four_mul`: `n`-th root comparison
  inequalities for `1 ≤ n`.
* `Papers.arxiv_2411_15649.exists_pow_ge_multicolorCliqueRamsey_iff_orderedRamseyFamily`,
  `Papers.arxiv_2411_15649.isBoundedUnder_rpow_inv_multicolorCliqueRamsey_iff`,
  `Papers.arxiv_2411_15649.tendsto_atTop_rpow_inv_multicolorCliqueRamsey_iff`: exact
  equivalences showing `r(3; n)^(1/n)` is bounded/exponential iff `R(P_{n+2}, \mathcal{J}_n)^(1/n)`
  is bounded/exponential.
* `Papers.arxiv_2411_15649.concrete_witnesses_one_and_two`: concrete intended-domain numerical
  and separation checks at `n = 1` and `n = 2`.
-/

@[expose] public section

namespace Papers.arxiv_2411_15649

/-! ### 1. Main Two-Sided Inequality and Power-Path Theorems -/

section MainTheorems

/-- **Main theorem**: for every positive integer `n ≥ 1`,
`r(3; n) ≤ R(P_{n+2}, \mathcal{J}_n) ≤ 4 ^ n * r(3; n)`. -/
theorem multicolorCliqueRamsey_three_le_orderedRamseyFamily_le (n : ℕ) (hn : 1 ≤ n) :
    SimpleGraph.multicolorCliqueRamsey (fun _ : Fin n ↦ 3) ≤
        orderedRamseyFamily 3 (monotonePath (n + 2)) (IsMonotonePathWithJumps n) ∧
      orderedRamseyFamily 3 (monotonePath (n + 2)) (IsMonotonePathWithJumps n) ≤
        4 ^ n * SimpleGraph.multicolorCliqueRamsey (fun _ : Fin n ↦ 3) :=
  ⟨multicolorCliqueRamsey_three_le_orderedRamseyFamily n hn,
    orderedRamseyFamily_le_four_pow_mul n hn⟩

/-- **Power-path corollary**: for every positive integer `n ≥ 1`,
`r(3; n) ≤ R(P_{n+2}, P_{3n}^4)`. -/
theorem multicolorCliqueRamsey_three_le_orderedHypergraphRamsey_powerPath_4
    (n : ℕ) (hn : 1 ≤ n) :
    SimpleGraph.multicolorCliqueRamsey (fun _ : Fin n ↦ 3) ≤
      orderedHypergraphRamsey 3 (monotonePath (n + 2)) (powerPath 4 (3 * n)) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hR1 : SimpleGraph.multicolorCliqueRamsey (fun _ : Fin 1 ↦ 3) = 3 :=
      SimpleGraph.multicolorCliqueRamsey_unique (fun _ : Fin 1 ↦ 3)
    rw [hR1, show (1 + 2 : ℕ) = 3 by decide, show 3 * 1 = 3 by decide]
    by_contra! hlt
    have hle2 : orderedHypergraphRamsey 3 (monotonePath 3) (powerPath 4 3) ≤ 2 := by omega
    rw [orderedHypergraphRamsey_le_iff, isOrderedHypergraphRamsey_iff] at hle2
    let c : {e : Finset (Fin 2) // e.card = 3} → Fin 2 := fun _ ↦ 1
    rcases hle2 c with h0 | h1
    · rw [isOrderedContained_iff] at h0
      rcases h0 with ⟨f⟩
      have hcard := Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_fin] at hcard
      omega
    · rw [isOrderedContained_iff] at h1
      rcases h1 with ⟨g⟩
      have hcard := Fintype.card_le_of_injective g g.injective
      simp only [Fintype.card_fin] at hcard
      omega
  · have hn2 : 2 ≤ n := by omega
    exact (multicolorCliqueRamsey_three_le_orderedRamseyFamily n hn).trans
      (orderedRamseyFamily_le_orderedHypergraphRamsey (powerPath_four_mem_jumps n hn2))

/-- **Generalized power-path lower bound**: for all integers `m, n ≥ 3`,
`r(m; n) ≤ R(P_{n+2}, P_{mn}^{m+1})`. -/
theorem multicolorCliqueRamsey_le_orderedHypergraphRamsey_powerPath_main
    {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    SimpleGraph.multicolorCliqueRamsey (fun _ : Fin n ↦ m) ≤
      orderedHypergraphRamsey 3 (monotonePath (n + 2)) (powerPath (m + 1) (m * n)) :=
  multicolorCliqueRamsey_le_orderedHypergraphRamsey_powerPath hm hn

end MainTheorems

/-! ### 2. `n`-th Root Bounds and Exponential-Growth Equivalence -/

section AsymptoticEquivalence

/-- Real-valued `n`-th root of `r(3; n)` as a function of `n : ℕ`. -/
noncomputable def rThreeRoot (n : ℕ) : ℝ :=
  (SimpleGraph.multicolorCliqueRamsey (fun _ : Fin n ↦ 3) : ℝ) ^ ((n : ℝ)⁻¹)

/-- Definitional unfolding of `rThreeRoot`. -/
lemma rThreeRoot_def (n : ℕ) :
    rThreeRoot n =
      (SimpleGraph.multicolorCliqueRamsey (fun _ : Fin n ↦ 3) : ℝ) ^ ((n : ℝ)⁻¹) := by rfl

/-- Real-valued `n`-th root of `R(P_{n+2}, \mathcal{J}_n)` as a function of `n : ℕ`. -/
noncomputable def jumpRamseyRoot (n : ℕ) : ℝ :=
  (orderedRamseyFamily 3 (monotonePath (n + 2)) (IsMonotonePathWithJumps n) : ℝ) ^ ((n : ℝ)⁻¹)

/-- Definitional unfolding of `jumpRamseyRoot`. -/
lemma jumpRamseyRoot_def (n : ℕ) :
    jumpRamseyRoot n =
      (orderedRamseyFamily 3 (monotonePath (n + 2))
        (IsMonotonePathWithJumps n) : ℝ) ^ ((n : ℝ)⁻¹) := by rfl

/-- Lower `n`-th root comparison: `r(3; n) ^ (1 / n) ≤ R(P_{n+2}, \mathcal{J}_n) ^ (1 / n)` for
`n ≥ 1`. -/
theorem rpow_inv_multicolorCliqueRamsey_three_le (n : ℕ) (hn : 1 ≤ n) :
    rThreeRoot n ≤ jumpRamseyRoot n := by
  rw [rThreeRoot_def, jumpRamseyRoot_def]
  have hle : (SimpleGraph.multicolorCliqueRamsey (fun _ : Fin n ↦ 3) : ℝ) ≤
      (orderedRamseyFamily 3 (monotonePath (n + 2)) (IsMonotonePathWithJumps n) : ℝ) := by
    exact_mod_cast (multicolorCliqueRamsey_three_le_orderedRamseyFamily n hn)
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)

/-- Upper `n`-th root comparison: `R(P_{n+2}, \mathcal{J}_n) ^ (1 / n) ≤ 4 · r(3; n) ^ (1 / n)`
for `n ≥ 1`. -/
theorem rpow_inv_orderedRamseyFamily_le_four_mul (n : ℕ) (hn : 1 ≤ n) :
    jumpRamseyRoot n ≤ 4 * rThreeRoot n := by
  rw [jumpRamseyRoot_def, rThreeRoot_def]
  have hn0 : n ≠ 0 := by omega
  have hle : (orderedRamseyFamily 3 (monotonePath (n + 2))
      (IsMonotonePathWithJumps n) : ℝ) ≤
      ((4 : ℝ) ^ n * (SimpleGraph.multicolorCliqueRamsey (fun _ : Fin n ↦ 3) : ℝ)) := by
    exact_mod_cast (orderedRamseyFamily_le_four_pow_mul n hn)
  have hrpow :
      (orderedRamseyFamily 3 (monotonePath (n + 2))
        (IsMonotonePathWithJumps n) : ℝ) ^ ((n : ℝ)⁻¹) ≤
        ((4 : ℝ) ^ n *
          (SimpleGraph.multicolorCliqueRamsey (fun _ : Fin n ↦ 3) : ℝ)) ^ ((n : ℝ)⁻¹) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
  rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
    Real.pow_rpow_inv_natCast (by positivity) hn0] at hrpow
  exact hrpow

/-- For `n ≥ 1`, `rThreeRoot n` is bounded above by `4 * rThreeRoot n` on the right and
sandwiches `jumpRamseyRoot n` between `1` and `4` times itself. -/
theorem rThreeRoot_le_jumpRamseyRoot_le_four_mul (n : ℕ) (hn : 1 ≤ n) :
    rThreeRoot n ≤ jumpRamseyRoot n ∧ jumpRamseyRoot n ≤ 4 * rThreeRoot n :=
  ⟨rpow_inv_multicolorCliqueRamsey_three_le n hn,
    rpow_inv_orderedRamseyFamily_le_four_mul n hn⟩

/-- Equivalence of exponential upper bounds: `r(3; n)` is bounded above by `C ^ n` for all
`n ≥ 1` (for some `C > 0`) if and only if `R(P_{n+2}, \mathcal{J}_n)` is bounded above by
`(C') ^ n` for all `n ≥ 1` (for some `C' > 0`). -/
theorem exists_pow_ge_multicolorCliqueRamsey_iff_orderedRamseyFamily :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        (SimpleGraph.multicolorCliqueRamsey (fun _ : Fin n ↦ 3) : ℝ) ≤ C ^ n) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        (orderedRamseyFamily 3 (monotonePath (n + 2))
          (IsMonotonePathWithJumps n) : ℝ) ≤ C ^ n) := by
  constructor
  · rintro ⟨C, hC, hbd⟩
    refine ⟨4 * C, by positivity, fun n hn ↦ ?_⟩
    have hupper : (orderedRamseyFamily 3 (monotonePath (n + 2))
        (IsMonotonePathWithJumps n) : ℝ) ≤
        (4 : ℝ) ^ n * (SimpleGraph.multicolorCliqueRamsey (fun _ : Fin n ↦ 3) : ℝ) := by
      exact_mod_cast (orderedRamseyFamily_le_four_pow_mul n hn)
    calc (orderedRamseyFamily 3 (monotonePath (n + 2)) (IsMonotonePathWithJumps n) : ℝ)
        ≤ (4 : ℝ) ^ n * (SimpleGraph.multicolorCliqueRamsey (fun _ : Fin n ↦ 3) : ℝ) := hupper
      _ ≤ (4 : ℝ) ^ n * C ^ n := by gcongr; exact hbd n hn
      _ = (4 * C) ^ n := (mul_pow 4 C n).symm
  · rintro ⟨C, hC, hbd⟩
    refine ⟨C, hC, fun n hn ↦ ?_⟩
    have hlower : (SimpleGraph.multicolorCliqueRamsey (fun _ : Fin n ↦ 3) : ℝ) ≤
        (orderedRamseyFamily 3 (monotonePath (n + 2)) (IsMonotonePathWithJumps n) : ℝ) := by
      exact_mod_cast (multicolorCliqueRamsey_three_le_orderedRamseyFamily n hn)
    exact hlower.trans (hbd n hn)

/-- Equivalence of eventual upper boundedness (hence finiteness of the upper limit) of the
`n`-th roots `r(3; n)^(1/n)` and `R(P_{n+2}, \mathcal{J}_n)^(1/n)`. -/
theorem isBoundedUnder_rpow_inv_multicolorCliqueRamsey_iff :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop rThreeRoot ↔
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop jumpRamseyRoot := by
  change (∃ M : ℝ, ∀ᶠ n in Filter.atTop, rThreeRoot n ≤ M) ↔
    (∃ M : ℝ, ∀ᶠ n in Filter.atTop, jumpRamseyRoot n ≤ M)
  simp only [Filter.eventually_atTop]
  constructor
  · rintro ⟨M, N, hbd⟩
    refine ⟨max (4 * M) 1, max N 1, fun n hn ↦ ?_⟩
    have h1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hN : N ≤ n := le_trans (le_max_left N 1) hn
    calc jumpRamseyRoot n ≤ 4 * rThreeRoot n := rpow_inv_orderedRamseyFamily_le_four_mul n h1
      _ ≤ 4 * M := by gcongr; exact hbd n hN
      _ ≤ max (4 * M) 1 := le_max_left _ _
  · rintro ⟨M, N, hbd⟩
    refine ⟨max M 1, max N 1, fun n hn ↦ ?_⟩
    have h1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hN : N ≤ n := le_trans (le_max_left N 1) hn
    calc rThreeRoot n ≤ jumpRamseyRoot n := rpow_inv_multicolorCliqueRamsey_three_le n h1
      _ ≤ M := hbd n hN
      _ ≤ max M 1 := le_max_left _ _

/-- Equivalence of super-exponential growth: `r(3; n)^(1/n) → ∞` as `n → ∞` if and only if
`R(P_{n+2}, \mathcal{J}_n)^(1/n) → ∞` as `n → ∞`. -/
theorem tendsto_atTop_rpow_inv_multicolorCliqueRamsey_iff :
    Filter.Tendsto rThreeRoot Filter.atTop Filter.atTop ↔
      Filter.Tendsto jumpRamseyRoot Filter.atTop Filter.atTop := by
  simp only [Filter.tendsto_atTop_atTop]
  constructor
  · intro h b
    obtain ⟨N, hN⟩ := h b
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    exact (hN n (le_trans (le_max_left N 1) hn)).trans
      (rpow_inv_multicolorCliqueRamsey_three_le n (le_trans (le_max_right N 1) hn))
  · intro h b
    obtain ⟨N, hN⟩ := h (4 * b)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have h1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have h4 : 4 * b ≤ 4 * rThreeRoot n :=
      (hN n (le_trans (le_max_left N 1) hn)).trans
        (rpow_inv_orderedRamseyFamily_le_four_mul n h1)
    linarith

end AsymptoticEquivalence

/-! ### 3. Concrete Non-Vacuity and Intended-Domain Witnesses -/

section ConcreteWitnesses

/-- Concrete intended-domain witnesses and numerical checks at `n = 1` and `n = 2`:
`r(3; 1) = 3`, `r(3; 2) = 6`, `canonicalJumpPath 1 = monotonePath 3`,
`canonicalJumpPath 2 ∈ IsMonotonePathWithJumps 2`, and
`monotonePath 5 ∉ IsMonotonePathWithJumps 2`, together with the explicit numerical sandwiches
`3 ≤ R(P_3, \mathcal{J}_1) ≤ 12`, `6 ≤ R(P_4, \mathcal{J}_2) ≤ 96`, `3 ≤ R(P_3, P_3^4)`, and
`6 ≤ R(P_4, P_6^4)`. -/
theorem concrete_witnesses_one_and_two :
    SimpleGraph.multicolorCliqueRamsey (fun _ : Fin 1 ↦ 3) = 3 ∧
    SimpleGraph.multicolorCliqueRamsey (fun _ : Fin 2 ↦ 3) = 6 ∧
    IsMonotonePathWithJumps 1 (canonicalJumpPath 1) ∧
    IsMonotonePathWithJumps 2 (canonicalJumpPath 2) ∧
    ¬ IsMonotonePathWithJumps 2 (monotonePath 5) ∧
    (3 ≤ orderedRamseyFamily 3 (monotonePath 3) (IsMonotonePathWithJumps 1) ∧
      orderedRamseyFamily 3 (monotonePath 3) (IsMonotonePathWithJumps 1) ≤ 12) ∧
    (6 ≤ orderedRamseyFamily 3 (monotonePath 4) (IsMonotonePathWithJumps 2) ∧
      orderedRamseyFamily 3 (monotonePath 4) (IsMonotonePathWithJumps 2) ≤ 96) ∧
    3 ≤ orderedHypergraphRamsey 3 (monotonePath 3) (powerPath 4 3) ∧
    6 ≤ orderedHypergraphRamsey 3 (monotonePath 4) (powerPath 4 6) := by
  have hR1 : SimpleGraph.multicolorCliqueRamsey (fun _ : Fin 1 ↦ 3) = 3 :=
    SimpleGraph.multicolorCliqueRamsey_unique (fun _ : Fin 1 ↦ 3)
  have hR2 : SimpleGraph.multicolorCliqueRamsey (fun _ : Fin 2 ↦ 3) = 6 := by
    rw [SimpleGraph.multicolorCliqueRamsey_fin_two, SimpleGraph.cliqueRamsey_three_three]
  have h1 := multicolorCliqueRamsey_three_le_orderedRamseyFamily_le 1 (by decide)
  have h2 := multicolorCliqueRamsey_three_le_orderedRamseyFamily_le 2 (by decide)
  rw [hR1] at h1
  rw [hR2] at h2
  have hp1 := multicolorCliqueRamsey_three_le_orderedHypergraphRamsey_powerPath_4 1 (by decide)
  have hp2 := multicolorCliqueRamsey_three_le_orderedHypergraphRamsey_powerPath_4 2 (by decide)
  rw [hR1] at hp1
  rw [hR2] at hp2
  exact ⟨hR1, hR2, canonicalJumpPath_mem_jumps 1,
    canonicalJumpPath_mem_jumps 2,
    not_isMonotonePathWithJumps_two_monotonePath_five,
    ⟨h1.1, by simpa using h1.2⟩,
    ⟨h2.1, by simpa using h2.2⟩,
    by simpa using hp1, by simpa using hp2⟩

end ConcreteWitnesses

end Papers.arxiv_2411_15649
