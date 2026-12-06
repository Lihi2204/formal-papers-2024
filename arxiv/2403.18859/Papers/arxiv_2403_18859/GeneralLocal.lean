module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maddalena Donà, Pieter Trapman, "Possible
   counter-intuitive impact of local vaccine mandates for vaccine-preventable infectious
   diseases", arXiv:2403.18859 (v1), https://arxiv.org/abs/2403.18859v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2403_18859.Branching
public import Papers.arxiv_2403_18859.SIRFinalSize

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# General Local Infection Probabilities `p_L < 1` (`Appendix B`)

Formalizes the general-`p_L` Galton–Watson branching-process extinction and escape probability
analysis from Appendix B of Maddalena Donà and Pieter Trapman, *Possible counter-intuitive impact
of local vaccine mandates for vaccine-preventable infectious diseases* (`arXiv:2403.18859v1`):

1. **General-`p_L` Galton–Watson fixed point (`Paper.tex:361–368`)**:
   local Poisson rate conversion `localProbOfPoissonRate`, Poisson PGF identity `tsum_poisson_pgf`,
   general-`p_L` PGF `gwPGFGeneralLocal` (`Barq with pL=1/2`), consistency
   `gwPGFGeneralLocal_eq_gwPGF_of_one` at `p_L = 1`, strict convexity and monotonicity, least fixed
   point `barQGeneralLocal`, and criticality threshold
   `barQGeneralLocal = 1 ↔ householdR0GeneralLocal ≤ 1`.
2. **Escape probabilities and `λ_G`-monotonicity (`Paper.tex:374, 412`)**:
   medically-exempt escape probability `pMeGeneralLocal` and no-mandate escape `pWmGeneralLocal`,
   together with the linked strict decrease `pMeGeneralLocal_strictAnti_lamG` as `λ_G` increases
   at fixed `p_L ∈ [0, 1]` in the supercritical regime. (See `GeneralLocalBenchmarks.lean` for
   `R_0 = 15, n_c = 25, \pi = 1/2` comparisons across `p_L = 1, 1/2, 1/5`.)

## Source correspondence

* `Paper.tex` (`arXiv:2403.18859v1`), Appendix B (`Non trivial local infection probabilities`,
  lines 361–429, Equation (9)).
-/

public section

namespace Papers.arxiv_2403_18859

open Filter Set
open scoped BigOperators Topology

/-! ### 3. General-`p_L` PGF, least fixed point `\bar{q}_{p_L}`, and `p_{me}` -/

/-- Local infection probability `p_L = 1 - exp(-λ_L / n)` from a `Poisson(λ_L / n)` contact
process (`Paper.tex:361`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def localProbOfPoissonRate (lamL : ℝ) (n : ℕ) : ℝ :=
  1 - Real.exp (-lamL / (n : ℝ))

theorem localProbOfPoissonRate_def (lamL : ℝ) (n : ℕ) :
    localProbOfPoissonRate lamL n = 1 - Real.exp (-lamL / (n : ℝ)) := rfl

theorem one_sub_localProbOfPoissonRate (lamL : ℝ) (n : ℕ) :
    1 - localProbOfPoissonRate lamL n = Real.exp (-lamL / (n : ℝ)) := by
  simp [localProbOfPoissonRate]

/-- Poisson offspring generating function identity (`Paper.tex:367–368`):
`∑' l : ℕ, (α^l / l!) exp(-α) q^l = exp(-α (1 - q))`. -/
theorem tsum_poisson_pgf (α q : ℝ) :
    ∑' l : ℕ, (α ^ l / (l.factorial : ℝ)) * Real.exp (-α) * q ^ l =
      Real.exp (-α * (1 - q)) := by
  have hterm : (fun l : ℕ ↦ (α ^ l / (l.factorial : ℝ)) * Real.exp (-α) * q ^ l) =
      fun l : ℕ ↦ Real.exp (-α) * ((α * q) ^ l / (l.factorial : ℝ)) := by
    funext l
    rw [mul_pow]
    ring
  have hsplit : -α * (1 - q) = -α + α * q := by ring
  rw [hterm, tsum_mul_left, hsplit, Real.exp_add]
  congr 1
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- General-`p_L` Galton–Watson extinction fixed-point function (`Paper.tex:368`,
`Barq with pL=1/2`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def gwPGFGeneralLocal (n_c : ℕ) (p_L lamG v pi q : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n_c,
    ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
      (1 - unvaccClassProb v pi) ^ (n_c - k) *
      ∑ j ∈ Finset.range k,
        sirFinalSizeProb p_L (k - 1) j * Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q))

theorem gwPGFGeneralLocal_def (n_c : ℕ) (p_L lamG v pi q : ℝ) :
    gwPGFGeneralLocal n_c p_L lamG v pi q =
      ∑ k ∈ Finset.Icc 1 n_c,
        ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
          (1 - unvaccClassProb v pi) ^ (n_c - k) *
          ∑ j ∈ Finset.range k,
            sirFinalSizeProb p_L (k - 1) j *
              Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) := rfl

theorem sum_binom_Icc_eq_one {n_c : ℕ} (hn : 1 ≤ n_c) (u : ℝ) :
    ∑ k ∈ Finset.Icc 1 n_c,
      ((n_c - 1).choose (k - 1) : ℝ) * u ^ (k - 1) * (1 - u) ^ (n_c - k) = 1 := by
  have hshift : ∑ m ∈ Finset.range n_c,
      ((n_c - 1).choose m : ℝ) * u ^ m * (1 - u) ^ (n_c - 1 - m) =
      ∑ k ∈ Finset.Icc 1 n_c,
        ((n_c - 1).choose (k - 1) : ℝ) * u ^ (k - 1) * (1 - u) ^ (n_c - k) := by
    refine Finset.sum_nbij' (fun m ↦ m + 1) (fun k ↦ k - 1) ?_ ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro m _; simp
    · intro k hk; rw [Finset.mem_Icc] at hk; omega
    · intro m _
      have hsub : n_c - (m + 1) = n_c - 1 - m := by omega
      simp [hsub]
  rw [← hshift, ← Nat.sub_add_cancel hn]
  have hbin := add_pow u (1 - u) (n_c - 1)
  rw [add_sub_cancel, one_pow] at hbin
  calc
    ∑ m ∈ Finset.range (n_c - 1 + 1),
        ((n_c - 1 + 1 - 1).choose m : ℝ) * u ^ m * (1 - u) ^ (n_c - 1 + 1 - 1 - m)
      = ∑ m ∈ Finset.range (n_c - 1 + 1),
          u ^ m * (1 - u) ^ (n_c - 1 - m) * ((n_c - 1).choose m : ℝ) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [Nat.add_sub_cancel]; ring
    _ = 1 := hbin.symm

/-- Normalization at `q = 1`: `gwPGFGeneralLocal n_c p_L lamG v pi 1 = 1` for `n_c ≥ 1` and
`p_L ≠ 1` (`Paper.tex:368`). -/
theorem gwPGFGeneralLocal_one {n_c : ℕ} (hn : 1 ≤ n_c) {p_L : ℝ} (_hp : p_L ≠ 1)
    (lamG v pi : ℝ) :
    gwPGFGeneralLocal n_c p_L lamG v pi 1 = 1 := by
  rw [gwPGFGeneralLocal]
  have hinner : ∀ k ∈ Finset.Icc 1 n_c,
      ∑ j ∈ Finset.range k,
        sirFinalSizeProb p_L (k - 1) j * Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - 1)) =
      1 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkrange : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    rw [hkrange]
    exact sum_sirFinalSizeProb_eq_one_all p_L (k - 1)
  calc
    ∑ k ∈ Finset.Icc 1 n_c,
        ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
          (1 - unvaccClassProb v pi) ^ (n_c - k) *
          ∑ j ∈ Finset.range k,
            sirFinalSizeProb p_L (k - 1) j * Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - 1))
      = ∑ k ∈ Finset.Icc 1 n_c,
          ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
            (1 - unvaccClassProb v pi) ^ (n_c - k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hinner k hk, mul_one]
    _ = 1 := sum_binom_Icc_eq_one hn (unvaccClassProb v pi)

theorem gwPGFGeneralLocal_one_all {n_c : ℕ} (hn : 1 ≤ n_c) (p_L lamG v pi : ℝ) :
    gwPGFGeneralLocal n_c p_L lamG v pi 1 = 1 := by
  by_cases hp : p_L = 1
  · subst hp
    rw [gwPGFGeneralLocal]
    have hinner : ∀ k ∈ Finset.Icc 1 n_c,
        ∑ j ∈ Finset.range k,
          sirFinalSizeProb 1 (k - 1) j * Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - 1)) =
        1 := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      rw [show k = (k - 1) + 1 from (Nat.sub_add_cancel hk1).symm]
      exact sum_sirFinalSizeProb_eq_one_all 1 (k - 1)
    calc
      ∑ k ∈ Finset.Icc 1 n_c,
          ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
            (1 - unvaccClassProb v pi) ^ (n_c - k) *
            ∑ j ∈ Finset.range k,
              sirFinalSizeProb 1 (k - 1) j *
                Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - 1))
        = ∑ k ∈ Finset.Icc 1 n_c,
            ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
              (1 - unvaccClassProb v pi) ^ (n_c - k) := by
          refine Finset.sum_congr rfl fun k hk ↦ by rw [hinner k hk, mul_one]
      _ = 1 := sum_binom_Icc_eq_one hn (unvaccClassProb v pi)
  · exact gwPGFGeneralLocal_one hn hp lamG v pi

/-- At `p_L = 1`, `gwPGFGeneralLocal` agrees with the `p_L = 1` Galton–Watson PGF `gwPGF`
(`Paper.tex:242, 368`). -/
theorem gwPGFGeneralLocal_eq_gwPGF_of_one {n_c : ℕ} (hn : 1 ≤ n_c) (lamG v pi q : ℝ) :
    gwPGFGeneralLocal n_c 1 lamG v pi q = gwPGF n_c lamG v pi q := by
  rw [gwPGFGeneralLocal_def, gwPGF_def]
  have hinner : ∀ k ∈ Finset.Icc 1 n_c,
      ∑ j ∈ Finset.range k,
        sirFinalSizeProb 1 (k - 1) j * Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) =
      Real.exp (-lamG * (1 - v) * (1 - q)) ^ k := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (k - 1)]
    · rw [sirFinalSizeProb_one_eq_ite, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul]
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        rw [Nat.cast_sub hk1, Nat.cast_one]; ring
      rw [hcast, ← Real.exp_nat_mul]
      congr 1; ring
    · intro j _ hjne
      rw [sirFinalSizeProb_one_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hjne, zero_mul]
    · intro habs; exact absurd hmem habs
  have hpow : ∀ k ∈ Finset.Icc 1 n_c,
      ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
        (1 - unvaccClassProb v pi) ^ (n_c - k) *
        Real.exp (-lamG * (1 - v) * (1 - q)) ^ k =
      ((n_c - 1).choose (k - 1) : ℝ) *
        (unvaccClassProb v pi * Real.exp (-lamG * (1 - v) * (1 - q))) ^ (k - 1) *
        (1 - unvaccClassProb v pi) ^ (n_c - k) * Real.exp (-lamG * (1 - v) * (1 - q)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [show k = (k - 1) + 1 from (Nat.sub_add_cancel hk1).symm, pow_succ, mul_pow]
    simp only [Nat.add_sub_cancel]
    ring
  calc
    ∑ k ∈ Finset.Icc 1 n_c,
        ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
          (1 - unvaccClassProb v pi) ^ (n_c - k) *
          ∑ j ∈ Finset.range k,
            sirFinalSizeProb 1 (k - 1) j *
              Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q))
      = ∑ k ∈ Finset.Icc 1 n_c,
          ((n_c - 1).choose (k - 1) : ℝ) *
            (unvaccClassProb v pi * Real.exp (-lamG * (1 - v) * (1 - q))) ^ (k - 1) *
            (1 - unvaccClassProb v pi) ^ (n_c - k) * Real.exp (-lamG * (1 - v) * (1 - q)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hinner k hk, hpow k hk]
    _ = (∑ k ∈ Finset.Icc 1 n_c,
          ((n_c - 1).choose (k - 1) : ℝ) *
            (unvaccClassProb v pi * Real.exp (-lamG * (1 - v) * (1 - q))) ^ (k - 1) *
            (1 - unvaccClassProb v pi) ^ (n_c - k)) *
          Real.exp (-lamG * (1 - v) * (1 - q)) := (Finset.sum_mul _ _ _).symm
    _ = (1 - unvaccClassProb v pi + unvaccClassProb v pi * Real.exp (-lamG * (1 - v) * (1 - q))) ^
          (n_c - 1) * Real.exp (-lamG * (1 - v) * (1 - q)) := by
        congr 1
        have hshift : ∑ m ∈ Finset.range n_c,
            ((n_c - 1).choose m : ℝ) *
              (unvaccClassProb v pi * Real.exp (-lamG * (1 - v) * (1 - q))) ^ m *
              (1 - unvaccClassProb v pi) ^ (n_c - 1 - m) =
            ∑ k ∈ Finset.Icc 1 n_c,
              ((n_c - 1).choose (k - 1) : ℝ) *
                (unvaccClassProb v pi * Real.exp (-lamG * (1 - v) * (1 - q))) ^ (k - 1) *
                (1 - unvaccClassProb v pi) ^ (n_c - k) := by
          refine Finset.sum_nbij' (fun m ↦ m + 1) (fun k ↦ k - 1) ?_ ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
          · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
          · intro m _; simp
          · intro k hk; rw [Finset.mem_Icc] at hk; omega
          · intro m _
            have hsub : n_c - (m + 1) = n_c - 1 - m := by omega
            simp [hsub]
        rw [← hshift, ← Nat.sub_add_cancel hn]
        simp only [Nat.add_sub_cancel]
        have hbin := add_pow (unvaccClassProb v pi * Real.exp (-lamG * (1 - v) * (1 - q)))
          (1 - unvaccClassProb v pi) (n_c - 1)
        have hsum_eq : unvaccClassProb v pi * Real.exp (-lamG * (1 - v) * (1 - q)) +
            (1 - unvaccClassProb v pi) =
            1 - unvaccClassProb v pi +
              unvaccClassProb v pi * Real.exp (-lamG * (1 - v) * (1 - q)) := by
          ring
        rw [hsum_eq] at hbin
        rw [hbin]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring

private lemma exists_pos_weight_generalLocal {n_c : ℕ} (hn : 1 ≤ n_c) {p_L : ℝ}
    (hp0 : 0 ≤ p_L) (hp1 : p_L ≤ 1) {v pi : ℝ} (hv : v ≤ 1) (hpi : pi < 1) (hpiv : pi ≤ v) :
    ∃ k ∈ Finset.Icc 1 n_c, ∃ j ∈ Finset.range k,
      0 < ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
        (1 - unvaccClassProb v pi) ^ (n_c - k) * sirFinalSizeProb p_L (k - 1) j := by
  have hu0 : 0 ≤ unvaccClassProb v pi := div_nonneg (sub_nonneg.mpr hv) (sub_pos.mpr hpi).le
  have hu1 : unvaccClassProb v pi ≤ 1 := unvaccClassProb_le_one hpi hpiv
  have h1u : 0 ≤ 1 - unvaccClassProb v pi := sub_nonneg.mpr hu1
  have htotal : ∑ k ∈ Finset.Icc 1 n_c, ∑ j ∈ Finset.range k,
      ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
        (1 - unvaccClassProb v pi) ^ (n_c - k) * sirFinalSizeProb p_L (k - 1) j = 1 := by
    calc
      ∑ k ∈ Finset.Icc 1 n_c, ∑ j ∈ Finset.range k,
          ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
            (1 - unvaccClassProb v pi) ^ (n_c - k) * sirFinalSizeProb p_L (k - 1) j
        = ∑ k ∈ Finset.Icc 1 n_c,
            ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
              (1 - unvaccClassProb v pi) ^ (n_c - k) *
              ∑ j ∈ Finset.range k, sirFinalSizeProb p_L (k - 1) j := by
          refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ k ∈ Finset.Icc 1 n_c,
            ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
              (1 - unvaccClassProb v pi) ^ (n_c - k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hsum1 : ∑ j ∈ Finset.range k, sirFinalSizeProb p_L (k - 1) j = 1 := by
            nth_rw 1 [← Nat.sub_add_cancel hk1]
            exact sum_sirFinalSizeProb_eq_one_all p_L (k - 1)
          rw [hsum1, mul_one]
      _ = 1 := sum_binom_Icc_eq_one hn (unvaccClassProb v pi)
  by_contra hno
  push Not at hno
  have hzero : ∑ k ∈ Finset.Icc 1 n_c, ∑ j ∈ Finset.range k,
      ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
        (1 - unvaccClassProb v pi) ^ (n_c - k) * sirFinalSizeProb p_L (k - 1) j = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    refine le_antisymm (hno k hk j hj) ?_
    have hP := sirFinalSizeProb_nonneg hp0 hp1 (k - 1) j
    positivity
  linarith

theorem gwPGFGeneralLocal_pos {n_c : ℕ} (hn : 1 ≤ n_c) {p_L : ℝ} (hp0 : 0 ≤ p_L) (hp1 : p_L ≤ 1)
    {lamG v pi : ℝ} (hv : v ≤ 1) (hpi : pi < 1) (hpiv : pi ≤ v) (q : ℝ) :
    0 < gwPGFGeneralLocal n_c p_L lamG v pi q := by
  have hu0 : 0 ≤ unvaccClassProb v pi := div_nonneg (sub_nonneg.mpr hv) (sub_pos.mpr hpi).le
  have hu1 : unvaccClassProb v pi ≤ 1 := unvaccClassProb_le_one hpi hpiv
  have hterm_nonneg : ∀ k ∈ Finset.Icc 1 n_c, ∀ j ∈ Finset.range k,
      0 ≤ ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
        (1 - unvaccClassProb v pi) ^ (n_c - k) *
        (sirFinalSizeProb p_L (k - 1) j *
          Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q))) := by
    intro k _ j _
    have h1u : 0 ≤ 1 - unvaccClassProb v pi := sub_nonneg.mpr hu1
    have hP := sirFinalSizeProb_nonneg hp0 hp1 (k - 1) j
    positivity
  rcases exists_pos_weight_generalLocal hn hp0 hp1 hv hpi hpiv with
    ⟨k₀, hk₀, j₀, hj₀, hpos₀⟩
  rw [gwPGFGeneralLocal]
  have hsum_eq : ∑ k ∈ Finset.Icc 1 n_c,
        ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
          (1 - unvaccClassProb v pi) ^ (n_c - k) *
          ∑ j ∈ Finset.range k,
            sirFinalSizeProb p_L (k - 1) j * Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) =
      ∑ k ∈ Finset.Icc 1 n_c, ∑ j ∈ Finset.range k,
        ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
          (1 - unvaccClassProb v pi) ^ (n_c - k) *
          (sirFinalSizeProb p_L (k - 1) j *
            Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q))) := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
  rw [hsum_eq]
  have hsingle : 0 < ((n_c - 1).choose (k₀ - 1) : ℝ) * unvaccClassProb v pi ^ (k₀ - 1) *
      (1 - unvaccClassProb v pi) ^ (n_c - k₀) *
      (sirFinalSizeProb p_L (k₀ - 1) j₀ *
        Real.exp (-lamG * (1 - v) * ((j₀ : ℝ) + 1) * (1 - q))) := by
    rw [← mul_assoc]
    exact mul_pos hpos₀ (Real.exp_pos _)
  refine lt_of_lt_of_le hsingle ?_
  have hinner_le : ((n_c - 1).choose (k₀ - 1) : ℝ) * unvaccClassProb v pi ^ (k₀ - 1) *
      (1 - unvaccClassProb v pi) ^ (n_c - k₀) *
      (sirFinalSizeProb p_L (k₀ - 1) j₀ *
        Real.exp (-lamG * (1 - v) * ((j₀ : ℝ) + 1) * (1 - q))) ≤
      ∑ j ∈ Finset.range k₀,
        ((n_c - 1).choose (k₀ - 1) : ℝ) * unvaccClassProb v pi ^ (k₀ - 1) *
          (1 - unvaccClassProb v pi) ^ (n_c - k₀) *
          (sirFinalSizeProb p_L (k₀ - 1) j *
            Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q))) :=
    Finset.single_le_sum (fun j hj ↦ hterm_nonneg k₀ hk₀ j hj) hj₀
  exact hinner_le.trans (Finset.single_le_sum (fun k hk ↦
    Finset.sum_nonneg fun j hj ↦ hterm_nonneg k hk j hj) hk₀)

theorem continuous_gwPGFGeneralLocal (n_c : ℕ) (p_L lamG v pi : ℝ) :
    Continuous (gwPGFGeneralLocal n_c p_L lamG v pi) := by
  unfold gwPGFGeneralLocal
  fun_prop

theorem gwPGFGeneralLocal_mono_q {n_c : ℕ} {p_L : ℝ} (hp0 : 0 ≤ p_L) (hp1 : p_L ≤ 1)
    {lamG v pi : ℝ} (hlam : 0 ≤ lamG) (hv : v ≤ 1) (hpi : pi < 1) (hpiv : pi ≤ v) :
    Monotone (gwPGFGeneralLocal n_c p_L lamG v pi) := by
  intro q₁ q₂ hq
  have hu0 : 0 ≤ unvaccClassProb v pi := div_nonneg (sub_nonneg.mpr hv) (sub_pos.mpr hpi).le
  have hu1 : unvaccClassProb v pi ≤ 1 := unvaccClassProb_le_one hpi hpiv
  have h1u : 0 ≤ 1 - unvaccClassProb v pi := sub_nonneg.mpr hu1
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
    (sirFinalSizeProb_nonneg hp0 hp1 (k - 1) j)
  apply Real.exp_le_exp.mpr
  have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv
  have hj0 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  have hcoef : 0 ≤ lamG * (1 - v) * ((j : ℝ) + 1) := by positivity
  nlinarith

theorem gwPGFGeneralLocal_strictConvexOn_Icc {n_c : ℕ} (hn : 1 ≤ n_c) {p_L : ℝ} (hp0 : 0 ≤ p_L)
    (hp1 : p_L ≤ 1) {lamG v pi : ℝ} (hlam : 0 < lamG) (hv : v < 1) (hpi : pi < 1)
    (hpiv : pi ≤ v) :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (gwPGFGeneralLocal n_c p_L lamG v pi) := by
  have hu0 : 0 ≤ unvaccClassProb v pi := div_nonneg (sub_pos.mpr hv).le (sub_pos.mpr hpi).le
  have hu1 : unvaccClassProb v pi ≤ 1 := unvaccClassProb_le_one hpi hpiv
  have h1u : 0 ≤ 1 - unvaccClassProb v pi := sub_nonneg.mpr hu1
  have h1v : 0 < 1 - v := sub_pos.mpr hv
  have hexp_conv : ∀ c : ℝ, 0 < c →
      StrictConvexOn ℝ Set.univ (fun q ↦ Real.exp (-c * (1 - q))) := by
    intro c hc
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hlin : -c * (1 - (a * x + b * y)) = a * (-c * (1 - x)) + b * (-c * (1 - y)) := by
      linear_combination c * hab
    have hne : -c * (1 - x) ≠ -c * (1 - y) := fun h ↦ hxy (by nlinarith)
    have hexp := strictConvexOn_exp.2 (Set.mem_univ (-c * (1 - x)))
      (Set.mem_univ (-c * (1 - y))) hne ha hb hab
    simp only [smul_eq_mul] at hexp ⊢
    rwa [hlin]
  rcases exists_pos_weight_generalLocal hn hp0 hp1 hv.le hpi hpiv with
    ⟨k₀, hk₀, j₀, hj₀, hpos₀⟩
  refine ⟨convex_Icc 0 1, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  rw [gwPGFGeneralLocal, gwPGFGeneralLocal, gwPGFGeneralLocal]
  have hsum_eq : ∀ q : ℝ, ∑ k ∈ Finset.Icc 1 n_c,
        ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
          (1 - unvaccClassProb v pi) ^ (n_c - k) *
          ∑ j ∈ Finset.range k,
            sirFinalSizeProb p_L (k - 1) j *
              Real.exp (-lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q)) =
      ∑ k ∈ Finset.Icc 1 n_c, ∑ j ∈ Finset.range k,
        (((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
          (1 - unvaccClassProb v pi) ^ (n_c - k) * sirFinalSizeProb p_L (k - 1) j) *
          Real.exp (-(lamG * (1 - v) * ((j : ℝ) + 1)) * (1 - q)) := by
    intro q
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : -lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q) =
        -(lamG * (1 - v) * ((j : ℝ) + 1)) * (1 - q) := by ring
    rw [hexp]
    ring
  rw [hsum_eq (a • x + b • y), hsum_eq x, hsum_eq y]
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum ?_ ⟨k₀, hk₀, Finset.sum_lt_sum ?_ ⟨j₀, hj₀, ?_⟩⟩
  · intro k _
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hP := sirFinalSizeProb_nonneg hp0 hp1 (k - 1) j
    have hc : 0 < lamG * (1 - v) * ((j : ℝ) + 1) := by positivity
    have hconv := (hexp_conv _ hc).convexOn.2 (Set.mem_univ x) (Set.mem_univ y)
      (le_of_lt ha) (le_of_lt hb) hab
    simp only [smul_eq_mul] at hconv
    have hw : 0 ≤ ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
        (1 - unvaccClassProb v pi) ^ (n_c - k) * sirFinalSizeProb p_L (k - 1) j := by positivity
    nlinarith
  · intro j _
    have hP := sirFinalSizeProb_nonneg hp0 hp1 (k₀ - 1) j
    have hc : 0 < lamG * (1 - v) * ((j : ℝ) + 1) := by positivity
    have hconv := (hexp_conv _ hc).convexOn.2 (Set.mem_univ x) (Set.mem_univ y)
      (le_of_lt ha) (le_of_lt hb) hab
    simp only [smul_eq_mul] at hconv
    have hw : 0 ≤ ((n_c - 1).choose (k₀ - 1) : ℝ) * unvaccClassProb v pi ^ (k₀ - 1) *
        (1 - unvaccClassProb v pi) ^ (n_c - k₀) * sirFinalSizeProb p_L (k₀ - 1) j := by positivity
    nlinarith
  · have hc0 : 0 < lamG * (1 - v) * ((j₀ : ℝ) + 1) := by positivity
    have hsconv := (hexp_conv _ hc0).2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab
    simp only [smul_eq_mul] at hsconv
    nlinarith

/-- Household reproduction number `R_{*,e}^{(p_L)}(v, \pi)` for general local infection probability
`p_L` (`Paper.tex:368`), equal to the derivative of `gwPGFGeneralLocal` at `q = 1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def householdR0GeneralLocal (n_c : ℕ) (p_L lamG v pi : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n_c,
    ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
      (1 - unvaccClassProb v pi) ^ (n_c - k) *
      ∑ j ∈ Finset.range k,
        sirFinalSizeProb p_L (k - 1) j * (lamG * (1 - v) * ((j : ℝ) + 1))

theorem householdR0GeneralLocal_def (n_c : ℕ) (p_L lamG v pi : ℝ) :
    householdR0GeneralLocal n_c p_L lamG v pi =
      ∑ k ∈ Finset.Icc 1 n_c,
        ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
          (1 - unvaccClassProb v pi) ^ (n_c - k) *
          ∑ j ∈ Finset.range k,
            sirFinalSizeProb p_L (k - 1) j * (lamG * (1 - v) * ((j : ℝ) + 1)) := rfl

theorem hasDerivAt_gwPGFGeneralLocal_one (n_c : ℕ) (p_L lamG v pi : ℝ) :
    HasDerivAt (gwPGFGeneralLocal n_c p_L lamG v pi)
      (householdR0GeneralLocal n_c p_L lamG v pi) 1 := by
  unfold gwPGFGeneralLocal householdR0GeneralLocal
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  refine (HasDerivAt.fun_sum fun j _ ↦ ?_).const_mul _
  have hlin : HasDerivAt (fun q : ℝ ↦ -lamG * (1 - v) * ((j : ℝ) + 1) * (1 - q))
      (lamG * (1 - v) * ((j : ℝ) + 1)) 1 := by
    have := ((hasDerivAt_id (1 : ℝ)).const_sub 1).const_mul (-lamG * (1 - v) * ((j : ℝ) + 1))
    simpa [mul_comm] using this
  have hexp := hlin.exp
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at hexp
  exact hexp.const_mul (sirFinalSizeProb p_L (k - 1) j)

/-- Least fixed point `\bar{q}_{p_L}(v, \pi)` of `gwPGFGeneralLocal` on `[0, 1]`
(`Paper.tex:368`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def barQGeneralLocal (n_c : ℕ) (p_L lamG v pi : ℝ) : ℝ :=
  sInf {q ∈ Set.Icc (0 : ℝ) 1 | gwPGFGeneralLocal n_c p_L lamG v pi q = q}

theorem barQGeneralLocal_def (n_c : ℕ) (p_L lamG v pi : ℝ) :
    barQGeneralLocal n_c p_L lamG v pi =
      sInf {q ∈ Set.Icc (0 : ℝ) 1 | gwPGFGeneralLocal n_c p_L lamG v pi q = q} := rfl

/-- Characterization of `barQGeneralLocal`: it is the **least** solution in `[0, 1]` of
`gwPGFGeneralLocal n_c p_L lamG v pi q = q` (`Paper.tex:368`). -/
theorem isLeast_barQGeneralLocal {n_c : ℕ} (hn : 1 ≤ n_c) (p_L lamG v pi : ℝ) :
    IsLeast {q ∈ Set.Icc (0 : ℝ) 1 | gwPGFGeneralLocal n_c p_L lamG v pi q = q}
      (barQGeneralLocal n_c p_L lamG v pi) := by
  let S : Set ℝ := {q ∈ Set.Icc (0 : ℝ) 1 | gwPGFGeneralLocal n_c p_L lamG v pi q = q}
  have hne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, gwPGFGeneralLocal_one_all hn p_L lamG v pi⟩
  have hclosed : IsClosed S := by
    have hcont : Continuous (fun q ↦ gwPGFGeneralLocal n_c p_L lamG v pi q - q) :=
      (continuous_gwPGFGeneralLocal n_c p_L lamG v pi).sub continuous_id
    have heq : S = Set.Icc 0 1 ∩ (fun q ↦ gwPGFGeneralLocal n_c p_L lamG v pi q - q) ⁻¹' {0} := by
      ext q; simp [S, sub_eq_zero]
    rw [heq]
    exact isClosed_Icc.inter (isClosed_singleton.preimage hcont)
  have hmem : sInf S ∈ S := hclosed.csInf_mem hne ⟨0, fun _ h ↦ h.1.1⟩
  exact ⟨hmem, fun _ h ↦ csInf_le ⟨0, fun _ h' ↦ h'.1.1⟩ h⟩

theorem barQGeneralLocal_mem_Icc {n_c : ℕ} (hn : 1 ≤ n_c) (p_L lamG v pi : ℝ) :
    barQGeneralLocal n_c p_L lamG v pi ∈ Set.Icc (0 : ℝ) 1 :=
  (isLeast_barQGeneralLocal hn p_L lamG v pi).1.1

theorem gwPGFGeneralLocal_barQGeneralLocal {n_c : ℕ} (hn : 1 ≤ n_c) (p_L lamG v pi : ℝ) :
    gwPGFGeneralLocal n_c p_L lamG v pi (barQGeneralLocal n_c p_L lamG v pi) =
      barQGeneralLocal n_c p_L lamG v pi :=
  (isLeast_barQGeneralLocal hn p_L lamG v pi).1.2

/-- Consistency with `p_L = 1`: `barQGeneralLocal n_c 1 lamG v pi = barQ n_c lamG v pi`
(`Paper.tex:247, 368`). -/
theorem barQGeneralLocal_one_eq_barQ {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v pi : ℝ}
    (hlam : 0 ≤ lamG) (hv : v < 1) (hpi : pi < 1) (hpiv : pi ≤ v) :
    barQGeneralLocal n_c 1 lamG v pi = barQ n_c lamG v pi := by
  have h1 := isLeast_barQGeneralLocal hn 1 lamG v pi
  have h2 := isLeast_barQ hn hlam hv hpi hpiv
  have hset : {q ∈ Set.Icc (0 : ℝ) 1 | gwPGFGeneralLocal n_c 1 lamG v pi q = q} =
      {q ∈ Set.Icc (0 : ℝ) 1 | gwPGF n_c lamG v pi q = q} := by
    ext q
    simp [gwPGFGeneralLocal_eq_gwPGF_of_one hn]
  rw [hset] at h1
  exact h1.unique h2

/-- Criticality threshold for general `p_L` (`Paper.tex:368`): `\bar{q}_{p_L}(v, \pi) = 1`
if and only if `R_{*,e}^{(p_L)}(v, \pi) ≤ 1`. -/
theorem barQGeneralLocal_eq_one_iff {n_c : ℕ} (hn : 1 ≤ n_c) {p_L : ℝ} (hp0 : 0 ≤ p_L)
    (hp1 : p_L ≤ 1) {lamG v pi : ℝ} (hlam : 0 < lamG) (hv : v < 1) (hpi : pi < 1)
    (hpiv : pi ≤ v) :
    barQGeneralLocal n_c p_L lamG v pi = 1 ↔
      householdR0GeneralLocal n_c p_L lamG v pi ≤ 1 := by
  let G := gwPGFGeneralLocal n_c p_L lamG v pi
  have hG1 : G 1 = 1 := gwPGFGeneralLocal_one_all hn p_L lamG v pi
  have hG0 : 0 < G 0 := gwPGFGeneralLocal_pos hn hp0 hp1 hv.le hpi hpiv 0
  have hderiv : HasDerivAt G (householdR0GeneralLocal n_c p_L lamG v pi) 1 :=
    hasDerivAt_gwPGFGeneralLocal_one n_c p_L lamG v pi
  have hsconv : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) G :=
    gwPGFGeneralLocal_strictConvexOn_Icc hn hp0 hp1 hlam hv hpi hpiv
  have hle_iff : ∀ q ∈ Set.Ico (0 : ℝ) 1,
      (G q ≤ q → 1 < householdR0GeneralLocal n_c p_L lamG v pi) := by
    intro q hq hGq
    have hq0 : 0 ≤ q := hq.1
    have hq1 : q < 1 := hq.2
    let x : ℝ := (q + 1) / 2
    have hx_eq : x = (q + 1) / 2 := rfl
    have hx_lt : x < 1 := by linarith
    have hx_gt : q < x := by linarith
    have hconv_x : G x < (1 / 2 : ℝ) * G q + (1 / 2 : ℝ) * G 1 := by
      have h := hsconv.2 ⟨hq0, le_of_lt hq1⟩ ⟨zero_le_one, le_rfl⟩ (ne_of_lt hq1)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      rw [show ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (1 : ℝ)) = x by rw [hx_eq]; ring,
        smul_eq_mul, smul_eq_mul] at h
      exact h
    have hGx_lt : G x < x := by linarith
    have hslope_gt : 1 < (1 - G x) / (1 - x) := by
      rw [lt_div_iff₀ (sub_pos.mpr hx_lt)]
      linarith
    have hslope_ge : ∀ y ∈ Set.Ioo x 1, (1 - G x) / (1 - x) ≤ (1 - G y) / (1 - y) := by
      intro y hy
      have hyx : x < y := hy.1
      have hy1 : y < 1 := hy.2
      have h1x : 0 < 1 - x := sub_pos.mpr hx_lt
      let a : ℝ := (1 - y) / (1 - x)
      let b : ℝ := (y - x) / (1 - x)
      have ha : 0 ≤ a := div_nonneg (sub_pos.mpr hy1).le h1x.le
      have hb : 0 ≤ b := div_nonneg (sub_pos.mpr hyx).le h1x.le
      have hab : a + b = 1 := by simp only [a, b]; field_simp [h1x.ne']; ring
      have hy_eq : a * x + b * 1 = y := by simp only [a, b]; field_simp [h1x.ne']; ring
      have hconv_y := hsconv.convexOn.2 ⟨by linarith, le_of_lt hx_lt⟩ ⟨zero_le_one, le_rfl⟩
        ha hb hab
      simp only [smul_eq_mul, hy_eq, hG1] at hconv_y
      have hGy : 1 - G y ≥ a * (1 - G x) := by linarith
      rw [le_div_iff₀ (sub_pos.mpr hy1)]
      have heq : (1 - G x) / (1 - x) * (1 - y) = a * (1 - G x) := by
        simp only [a]; ring
      linarith
    have hlim : Tendsto (fun y : ℝ ↦ (1 - G y) / (1 - y)) (𝓝[<] 1)
        (𝓝 (householdR0GeneralLocal n_c p_L lamG v pi)) := by
      have hsl : Tendsto (slope G 1) (𝓝[<] 1)
          (𝓝 (householdR0GeneralLocal n_c p_L lamG v pi)) :=
        hderiv.tendsto_slope.mono_left (nhdsWithin_mono (1 : ℝ) fun _ hy ↦ ne_of_lt hy)
      refine hsl.congr fun y ↦ ?_
      rw [slope_def_field, hG1]
      by_cases hy1 : y = 1
      · subst hy1; simp
      · have hne1 : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
        have hne2 : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
        field_simp [hne1, hne2]
        ring
    have hevent : ∀ᶠ y in 𝓝[<] (1 : ℝ), (1 - G x) / (1 - x) ≤ (1 - G y) / (1 - y) :=
      Filter.Eventually.mono (Ioo_mem_nhdsLT hx_lt) fun y hy ↦ hslope_ge y hy
    have hle_lim : (1 - G x) / (1 - x) ≤ householdR0GeneralLocal n_c p_L lamG v pi :=
      ge_of_tendsto hlim hevent
    linarith
  constructor
  · intro hbar1
    by_contra hlt
    push Not at hlt
    have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * (G (1 + t) - G 1)) (𝓝[<] 0)
        (𝓝 (householdR0GeneralLocal n_c p_L lamG v pi)) := hderiv.tendsto_slope_zero_left
    have hmem_nhds : Set.Ioo (-1 : ℝ) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    have hev'' : ∃ t ∈ Set.Ioo (-1 : ℝ) 0, 1 < t⁻¹ * (G (1 + t) - G 1) := by
      have h1 : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Set.Ioo (-1 : ℝ) 0 := hmem_nhds
      have h2 : ∀ᶠ t in 𝓝[<] (0 : ℝ), 1 < t⁻¹ * (G (1 + t) - G 1) :=
        hsl.eventually (eventually_gt_nhds hlt)
      exact (h1.and h2).exists
    rcases hev'' with ⟨t, ⟨ht1, ht0⟩, hgt⟩
    set q := 1 + t
    have hq0 : 0 < q := by linarith
    have hq1 : q < 1 := by linarith
    have hGq_lt : G q < q := by
      have hdiv : 1 < (G q - 1) / t := by
        simpa [q, hG1, div_eq_inv_mul] using hgt
      rw [lt_div_iff_of_neg ht0] at hdiv
      linarith
    have hcont : ContinuousOn (fun s ↦ G s - s) (Set.Icc 0 q) :=
      ((continuous_gwPGFGeneralLocal n_c p_L lamG v pi).sub continuous_id).continuousOn
    have h0_mem : (0 : ℝ) ∈ Set.Icc (G q - q) (G 0 - 0) := by
      constructor <;> linarith
    have hivt := intermediate_value_Icc' hq0.le hcont h0_mem
    rcases hivt with ⟨s, hsIcc, hsEq⟩
    have hsFix : G s = s := by linarith
    have hs_mem : s ∈ {r ∈ Set.Icc (0 : ℝ) 1 | G r = r} :=
      ⟨⟨hsIcc.1, hsIcc.2.trans hq1.le⟩, hsFix⟩
    have hle := (isLeast_barQGeneralLocal hn p_L lamG v pi).2 hs_mem
    linarith [hsIcc.2]
  · intro hR
    by_contra hne
    have hmem := barQGeneralLocal_mem_Icc hn p_L lamG v pi
    have hlt : barQGeneralLocal n_c p_L lamG v pi < 1 := lt_of_le_of_ne hmem.2 hne
    have hfix := gwPGFGeneralLocal_barQGeneralLocal hn p_L lamG v pi
    have hgt := hle_iff _ ⟨hmem.1, hlt⟩ hfix.le
    linarith

theorem barQGeneralLocal_lt_one_iff {n_c : ℕ} (hn : 1 ≤ n_c) {p_L : ℝ} (hp0 : 0 ≤ p_L)
    (hp1 : p_L ≤ 1) {lamG v pi : ℝ} (hlam : 0 < lamG) (hv : v < 1) (hpi : pi < 1)
    (hpiv : pi ≤ v) :
    barQGeneralLocal n_c p_L lamG v pi < 1 ↔
      1 < householdR0GeneralLocal n_c p_L lamG v pi := by
  have hle := (barQGeneralLocal_mem_Icc hn p_L lamG v pi).2
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq,
    barQGeneralLocal_eq_one_iff hn hp0 hp1 hlam hv hpi hpiv, not_le]

/-- Upper-bound criterion for `barQGeneralLocal`: any `q ∈ [0, 1]` satisfying
`gwPGFGeneralLocal n_c p_L lamG v pi q ≤ q` dominates the least fixed point
`barQGeneralLocal n_c p_L lamG v pi` (`Paper.tex:368`). -/
theorem barQGeneralLocal_le_of_gwPGFGeneralLocal_le {n_c : ℕ} (hn : 1 ≤ n_c) {p_L : ℝ}
    (hp0 : 0 ≤ p_L) (hp1 : p_L ≤ 1) {lamG v pi q : ℝ} (hv : v ≤ 1) (hpi : pi < 1)
    (hpiv : pi ≤ v) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hle : gwPGFGeneralLocal n_c p_L lamG v pi q ≤ q) :
    barQGeneralLocal n_c p_L lamG v pi ≤ q := by
  have hG0 : 0 ≤ gwPGFGeneralLocal n_c p_L lamG v pi 0 :=
    (gwPGFGeneralLocal_pos hn hp0 hp1 hv hpi hpiv 0).le
  have hcont : ContinuousOn (fun s ↦ gwPGFGeneralLocal n_c p_L lamG v pi s - s) (Set.Icc 0 q) :=
    ((continuous_gwPGFGeneralLocal n_c p_L lamG v pi).sub continuous_id).continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (gwPGFGeneralLocal n_c p_L lamG v pi q - q)
      (gwPGFGeneralLocal n_c p_L lamG v pi 0 - 0) :=
    ⟨by linarith, by linarith⟩
  rcases intermediate_value_Icc' hq0 hcont h0_mem with ⟨s, hsIcc, hsEq⟩
  have hsFix : gwPGFGeneralLocal n_c p_L lamG v pi s = s := by linarith
  have hs_mem : s ∈ {r ∈ Set.Icc (0 : ℝ) 1 | gwPGFGeneralLocal n_c p_L lamG v pi r = r} :=
    ⟨⟨hsIcc.1, hsIcc.2.trans hq1⟩, hsFix⟩
  exact ((isLeast_barQGeneralLocal hn p_L lamG v pi).2 hs_mem).trans hsIcc.2

/-- Lower-bound monotonicity step for `barQGeneralLocal`: if `q ≤ barQGeneralLocal`, then
`gwPGFGeneralLocal ... q ≤ barQGeneralLocal`. -/
theorem gwPGFGeneralLocal_le_barQGeneralLocal {n_c : ℕ} (hn : 1 ≤ n_c) {p_L : ℝ}
    (hp0 : 0 ≤ p_L) (hp1 : p_L ≤ 1) {lamG v pi q : ℝ} (hlam : 0 ≤ lamG) (hv : v ≤ 1)
    (hpi : pi < 1) (hpiv : pi ≤ v) (hq : q ≤ barQGeneralLocal n_c p_L lamG v pi) :
    gwPGFGeneralLocal n_c p_L lamG v pi q ≤ barQGeneralLocal n_c p_L lamG v pi := by
  calc
    gwPGFGeneralLocal n_c p_L lamG v pi q
      ≤ gwPGFGeneralLocal n_c p_L lamG v pi (barQGeneralLocal n_c p_L lamG v pi) :=
        gwPGFGeneralLocal_mono_q hp0 hp1 hlam hv hpi hpiv hq
    _ = barQGeneralLocal n_c p_L lamG v pi := gwPGFGeneralLocal_barQGeneralLocal hn p_L lamG v pi

/-- One-step positivity lower bound `gwPGFGeneralLocal n_c p_L lamG v pi 0 ≤ barQGeneralLocal`
(`Paper.tex:368`). -/
theorem gwPGFGeneralLocal_zero_le_barQGeneralLocal {n_c : ℕ} (hn : 1 ≤ n_c) {p_L : ℝ}
    (hp0 : 0 ≤ p_L) (hp1 : p_L ≤ 1) {lamG v pi : ℝ} (hlam : 0 ≤ lamG) (hv : v ≤ 1)
    (hpi : pi < 1) (hpiv : pi ≤ v) :
    gwPGFGeneralLocal n_c p_L lamG v pi 0 ≤ barQGeneralLocal n_c p_L lamG v pi :=
  gwPGFGeneralLocal_le_barQGeneralLocal hn hp0 hp1 hlam hv hpi hpiv
    (barQGeneralLocal_mem_Icc hn p_L lamG v pi).1

/-- For fixed `p_L ∈ [0, 1]` and `q < 1`, `gwPGFGeneralLocal` is strictly decreasing in `λ_G`
(`Paper.tex:368`). -/
theorem gwPGFGeneralLocal_strictAnti_lamG {n_c : ℕ} (hn : 1 ≤ n_c) {p_L : ℝ} (hp0 : 0 ≤ p_L)
    (hp1 : p_L ≤ 1) {lamG₁ lamG₂ v pi q : ℝ} (hlam : lamG₁ < lamG₂) (hv : v < 1) (hpi : pi < 1)
    (hpiv : pi ≤ v) (hq1 : q < 1) :
    gwPGFGeneralLocal n_c p_L lamG₂ v pi q < gwPGFGeneralLocal n_c p_L lamG₁ v pi q := by
  have hu0 : 0 ≤ unvaccClassProb v pi := div_nonneg (sub_pos.mpr hv).le (sub_pos.mpr hpi).le
  have hu1 : unvaccClassProb v pi ≤ 1 := unvaccClassProb_le_one hpi hpiv
  have h1u : 0 ≤ 1 - unvaccClassProb v pi := sub_nonneg.mpr hu1
  have h1v : 0 < 1 - v := sub_pos.mpr hv
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rcases exists_pos_weight_generalLocal hn hp0 hp1 hv.le hpi hpiv with
    ⟨k₀, hk₀, j₀, hj₀, hpos₀⟩
  rw [gwPGFGeneralLocal, gwPGFGeneralLocal]
  have hsum_eq : ∀ lam : ℝ, ∑ k ∈ Finset.Icc 1 n_c,
        ((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
          (1 - unvaccClassProb v pi) ^ (n_c - k) *
          ∑ j ∈ Finset.range k,
            sirFinalSizeProb p_L (k - 1) j *
              Real.exp (-lam * (1 - v) * ((j : ℝ) + 1) * (1 - q)) =
      ∑ k ∈ Finset.Icc 1 n_c, ∑ j ∈ Finset.range k,
        (((n_c - 1).choose (k - 1) : ℝ) * unvaccClassProb v pi ^ (k - 1) *
          (1 - unvaccClassProb v pi) ^ (n_c - k) * sirFinalSizeProb p_L (k - 1) j) *
          Real.exp (-lam * (1 - v) * ((j : ℝ) + 1) * (1 - q)) := by
    intro lam
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq lamG₂, hsum_eq lamG₁]
  refine Finset.sum_lt_sum ?_ ⟨k₀, hk₀, Finset.sum_lt_sum ?_ ⟨j₀, hj₀, ?_⟩⟩
  · intro k _
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hP := sirFinalSizeProb_nonneg hp0 hp1 (k - 1) j
    have hexp : Real.exp (-lamG₂ * (1 - v) * ((j : ℝ) + 1) * (1 - q)) ≤
        Real.exp (-lamG₁ * (1 - v) * ((j : ℝ) + 1) * (1 - q)) := by
      apply Real.exp_le_exp.mpr
      have hj0 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
      have hpos : 0 ≤ (1 - v) * ((j : ℝ) + 1) * (1 - q) := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  · intro j _
    have hP := sirFinalSizeProb_nonneg hp0 hp1 (k₀ - 1) j
    have hexp : Real.exp (-lamG₂ * (1 - v) * ((j : ℝ) + 1) * (1 - q)) ≤
        Real.exp (-lamG₁ * (1 - v) * ((j : ℝ) + 1) * (1 - q)) := by
      apply Real.exp_le_exp.mpr
      have hj0 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
      have hpos : 0 ≤ (1 - v) * ((j : ℝ) + 1) * (1 - q) := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  · refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hpos₀
    have hj0 : (0 : ℝ) < (j₀ : ℝ) + 1 := by positivity
    have hpos : 0 < (1 - v) * ((j₀ : ℝ) + 1) * (1 - q) := by positivity
    nlinarith

/-- For fixed `p_L ∈ [0, 1]`, the extinction probability `barQGeneralLocal` is non-increasing in
`λ_G` (`Paper.tex:368, 374`). -/
theorem barQGeneralLocal_anti_lamG {n_c : ℕ} (hn : 1 ≤ n_c) {p_L : ℝ} (hp0 : 0 ≤ p_L)
    (hp1 : p_L ≤ 1) {lamG₁ lamG₂ v pi : ℝ} (hlam : lamG₁ ≤ lamG₂) (hv : v < 1) (hpi : pi < 1)
    (hpiv : pi ≤ v) :
    barQGeneralLocal n_c p_L lamG₂ v pi ≤ barQGeneralLocal n_c p_L lamG₁ v pi := by
  rcases eq_or_lt_of_le hlam with rfl | hlt
  · exact le_rfl
  · set q₁ := barQGeneralLocal n_c p_L lamG₁ v pi
    have hq1_mem := barQGeneralLocal_mem_Icc hn p_L lamG₁ v pi
    rcases eq_or_lt_of_le hq1_mem.2 with hq1_eq | hq1_lt
    · rw [show q₁ = 1 from hq1_eq]
      exact (barQGeneralLocal_mem_Icc hn p_L lamG₂ v pi).2
    · have hG_lt := gwPGFGeneralLocal_strictAnti_lamG hn hp0 hp1 hlt hv hpi hpiv hq1_lt
      rw [gwPGFGeneralLocal_barQGeneralLocal hn p_L lamG₁ v pi] at hG_lt
      exact barQGeneralLocal_le_of_gwPGFGeneralLocal_le hn hp0 hp1 hv.le hpi hpiv
        hq1_mem.1 hq1_mem.2 hG_lt.le

/-- Medically-exempt escape probability
`p_{me}^{(p_L)}(v, \pi) = exp(-\lambda_G (1 - v)(1 - \bar{q}_{p_L}))`
for general local infection probability `p_L` (`Paper.tex:255, 368, 374`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def pMeGeneralLocal (n_c : ℕ) (p_L lamG v pi : ℝ) : ℝ :=
  Real.exp (-lamG * (1 - v) * (1 - barQGeneralLocal n_c p_L lamG v pi))

theorem pMeGeneralLocal_def (n_c : ℕ) (p_L lamG v pi : ℝ) :
    pMeGeneralLocal n_c p_L lamG v pi =
      Real.exp (-lamG * (1 - v) * (1 - barQGeneralLocal n_c p_L lamG v pi)) := rfl

theorem pMeGeneralLocal_one_eq_pMe {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v pi : ℝ}
    (hlam : 0 ≤ lamG) (hv : v < 1) (hpi : pi < 1) (hpiv : pi ≤ v) :
    pMeGeneralLocal n_c 1 lamG v pi = pMe n_c lamG v pi := by
  rw [pMeGeneralLocal_def, pMe_def, barQGeneralLocal_one_eq_barQ hn hlam hv hpi hpiv]

/-- Escape probability without mandates `p_{wm}^{(p_L)}(v) = \bar{q}_{p_L}(v, 0)` for general
`p_L` (`Paper.tex:257, 374`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def pWmGeneralLocal (n_c : ℕ) (p_L lamG v : ℝ) : ℝ :=
  barQGeneralLocal n_c p_L lamG v 0

theorem pWmGeneralLocal_def (n_c : ℕ) (p_L lamG v : ℝ) :
    pWmGeneralLocal n_c p_L lamG v = barQGeneralLocal n_c p_L lamG v 0 := rfl

/-- Auxiliary elementary exponential monotonicity lemma: if `0 ≤ λ_{G,1} < λ_{G,2}`, `v < 1`,
and `q_2 ≤ q_1 < 1`, then `exp(-λ_{G,2} (1 - v)(1 - q_2)) < exp(-λ_{G,1} (1 - v)(1 - q_1))`.
Applied by `pMeGeneralLocal_strictAnti_lamG` when `p_L` is held fixed (where `barQGeneralLocal`
is non-increasing in `λ_G`); note that when `p_L` itself varies at fixed `R_0`, `barQGeneralLocal`
need not satisfy `q_2 ≤ q_1` (see `pL_comparison_at_eightyFive` and
`README.md ## Formalization Notes`). -/
theorem medicallyExemptEscape_strictAnti_lamG {lamG₁ lamG₂ v q₁ q₂ : ℝ}
    (hlam₁ : 0 ≤ lamG₁) (hlam : lamG₁ < lamG₂) (hv : v < 1) (hq : q₂ ≤ q₁) (hq₁ : q₁ < 1) :
    Real.exp (-lamG₂ * (1 - v) * (1 - q₂)) < Real.exp (-lamG₁ * (1 - v) * (1 - q₁)) := by
  have hvpos : 0 < 1 - v := sub_pos.mpr hv
  have hq1pos : 0 < 1 - q₁ := sub_pos.mpr hq₁
  have hq2ge : 1 - q₁ ≤ 1 - q₂ := by linarith
  have hq2pos : 0 < 1 - q₂ := lt_of_lt_of_le hq1pos hq2ge
  have hstep1 : lamG₁ * (1 - v) * (1 - q₁) ≤ lamG₁ * (1 - v) * (1 - q₂) :=
    mul_le_mul_of_nonneg_left hq2ge (mul_nonneg hlam₁ (le_of_lt hvpos))
  have hstep2 : lamG₁ * (1 - v) * (1 - q₂) < lamG₂ * (1 - v) * (1 - q₂) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlam hvpos) hq2pos
  exact Real.exp_lt_exp.mpr (by linarith)

/-- Linked strict decrease of `pMeGeneralLocal` as `λ_G` increases at fixed `p_L ∈ [0, 1]`
in the supercritical regime (`barQGeneralLocal < 1`, i.e., `1 < householdR0GeneralLocal`)
(`Paper.tex:374`). -/
theorem pMeGeneralLocal_strictAnti_lamG {n_c : ℕ} (hn : 1 ≤ n_c) {p_L : ℝ} (hp0 : 0 ≤ p_L)
    (hp1 : p_L ≤ 1) {lamG₁ lamG₂ v pi : ℝ} (hlam₁ : 0 ≤ lamG₁) (hlam : lamG₁ < lamG₂)
    (hv : v < 1) (hpi : pi < 1) (hpiv : pi ≤ v)
    (hsub : barQGeneralLocal n_c p_L lamG₁ v pi < 1) :
    pMeGeneralLocal n_c p_L lamG₂ v pi < pMeGeneralLocal n_c p_L lamG₁ v pi := by
  have hq : barQGeneralLocal n_c p_L lamG₂ v pi ≤ barQGeneralLocal n_c p_L lamG₁ v pi :=
    barQGeneralLocal_anti_lamG hn hp0 hp1 hlam.le hv hpi hpiv
  exact medicallyExemptEscape_strictAnti_lamG hlam₁ hlam hv hq hsub


end Papers.arxiv_2403_18859
