module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Nicholas Day, J. Robert Johnson,
   "Equilibria in a Hypercube Spatial Voting Model", arXiv:2406.18466,
   https://arxiv.org/abs/2406.18466. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18466.BalancedCase
public import Papers.arxiv_2406_18466.EquilibriumBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Hamming

/-!
# Sharpness Constructions, Low-Dimensional Equilibria, Benchmarks, and Counterexamples

This module formalizes the sharpness results of Section 3, the three-issue
benchmark distributions of Sections 1 and 3, and explicit counterexamples witnessing the boundary
and normalization discrepancies in Sections 3 and 4 of A. Nicholas Day and J. Robert Johnson,
*Equilibria in a Hypercube Spatial Voting Model* (`arXiv:2406.18466v1`):

- **Sharpness & low-dimensional regimes**: `oddNonEquilibDist`,
  `evenNonEquilibDist`, `exists_not_isCubeEquilibrium_odd`, `exists_not_isCubeEquilibrium_even`,
  `exists_not_isCubeEquilibrium_odd_low`, `exists_not_isCubeEquilibrium_even_low`,
  `exists_isCubeEquilibrium_of_le_quarter_add_odd`,
  `exists_isCubeEquilibrium_of_le_quarter_add_even`, `exists_isCubeEquilibrium_dim_le_two`,
  `exists_isCubeEquilibrium_dim_three_balanced`.
- **Three-issue benchmark distributions**: `fiveVoterDist`, `isProbDist_fiveVoterDist`,
  `marginalZeroWeight_fiveVoterDist`, `cubePayoff₁_fiveVoterDist_cubeOne_zero`,
  `cubePayoff₁_fiveVoterDist_gt_zero_cubeOne`, `not_exists_isCubeEquilibrium_fiveVoterDist`,
  `isLocalCubeEquilibrium_fiveVoterDist_two`, `subcubeBenchmarkDist`,
  `isProbDist_subcubeBenchmarkDist`, `marginalZeroWeight_subcubeBenchmarkDist`,
  `subcubeWeight_subcubeBenchmarkDist`, `isCubeEquilibrium_subcubeBenchmarkDist_zero`.
- **Counterexamples for recorded source discrepancies**: `counterexample_even_two_mul_dim_bound`,
  `evenSubcubeCounterexampleDist`, `counterexample_subcubeWeight_boundary_even`,
  `literalEvenNonEquilibDist`, `counterexample_literal_evenNonEquilib_marginals`,
  `sum_literalParityEvenWeight_eq_one_fourth`, `counterexample_parityEvenDist_dim_five`.

## Source correspondence

- **Section 1 (5-voter $Q_3$ example, lines 56, 66)**: `fiveVoterDist` through
  `isLocalCubeEquilibrium_fiveVoterDist_two`.
- **Section 3 ($Q_3$ subcube example, lines 235–238)**: `subcubeBenchmarkDist` through
  `isCubeEquilibrium_subcubeBenchmarkDist_zero`.
- **Section 3, Theorem 5 (`\label{non-equilib}`, lines 276–312)**: `oddNonEquilibDist` through
  `exists_isCubeEquilibrium_dim_three_balanced`.

## Formalization Notes

- **Proof of Theorem 2 (`main.tex` line 201)**: `counterexample_even_two_mul_dim_bound` shows on
  $Q_4$ that $w_i^0 \ge \frac{3}{4} - \frac{1}{2d} = \frac{5}{8}$ does not imply an equilibrium.
- **Theorem 4 boundary $m = t / 2$ (`main.tex` lines 226–232)**:
  `counterexample_subcubeWeight_boundary_even` exhibits a probability distribution on $Q_4$ with
  $w_i^0 = \frac{41}{80} > \frac{1}{2}$ for all $i$ and $w_I^1 = \frac{4}{5} \ge \frac{3}{4}$
  for all $2$-subsets $I$, yet $P_1(\mathbf{1}, \mathbf{0}) = \frac{21}{40} > \frac{1}{2}$.
- **Theorem 5 lower bound & even-$d$ subcube construction (`main.tex` lines 278–280, 303–309)**:
  `exists_isCubeEquilibrium_dim_le_two`, `exists_isCubeEquilibrium_of_le_quarter_add_odd`,
  `exists_isCubeEquilibrium_of_le_quarter_add_even`, and
  `exists_isCubeEquilibrium_dim_three_balanced` witness equilibrium existence outside the strict
  interval $(1/2, 3/4 - \dots)$ (and its symmetric twin);
  `counterexample_literal_evenNonEquilib_marginals` shows that the literal $X_d = 0$ formula on
  lines 303–309 forces $w_d^0 = 1 \ne w_1^0$.
- **Section 4, Example 2 (`main.tex` lines 332, 336)**: `sum_literalParityEvenWeight_eq_one_fourth`
  and `counterexample_parityEvenDist_dim_five`.
-/

@[expose] public section

namespace Papers.arxiv_2406_18466

open scoped BigOperators

section SharpnessAndComplementaryBounds

private lemma fin_two_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private lemma fin_two_ne_zero_iff (a : Fin 2) : a ≠ 0 ↔ a = 1 := by fin_cases a <;> decide

private lemma fin_two_ne_one_iff (a : Fin 2) : a ≠ 1 ↔ a = 0 := by fin_cases a <;> decide

/-- Sharp non-equilibrium distribution on `Q_d` for odd `d` with constant marginal zero weight `c`
in `(1 / 2, 3 / 4 - 1 / (4 * d))`, placing mass `(2 * d * c - d + 1) / (d + 1)` at `0` and
distributing the remaining mass uniformly across layer `(d + 1) / 2`. -/
noncomputable def oddNonEquilibDist (d : ℕ) (c : ℝ) (X : Fin d → Fin 2) : ℝ :=
  if X = 0 then (2 * (d : ℝ) * c - (d : ℝ) + 1) / ((d : ℝ) + 1)
  else if hammingNorm X = (d + 1) / 2 then
    (2 * (d : ℝ) * (1 - c)) / (((d : ℝ) + 1) * (d.choose ((d + 1) / 2) : ℝ))
  else 0

/-- Definitional expansion of `oddNonEquilibDist`. -/
theorem oddNonEquilibDist_def (d : ℕ) (c : ℝ) (X : Fin d → Fin 2) :
    oddNonEquilibDist d c X =
      if X = 0 then (2 * (d : ℝ) * c - (d : ℝ) + 1) / ((d : ℝ) + 1)
      else if hammingNorm X = (d + 1) / 2 then
        (2 * (d : ℝ) * (1 - c)) / (((d : ℝ) + 1) * (d.choose ((d + 1) / 2) : ℝ))
      else 0 := rfl

private lemma three_le_of_odd_interval {d : ℕ} {c : ℝ} (hodd : Odd d)
    (hc0 : 1 / 2 < c) (hc1 : c < 3 / 4 - 1 / (4 * (d : ℝ))) : 3 ≤ d := by
  by_contra hlt; have hd_cases : d = 1 := by rcases hodd with ⟨r, hr⟩; omega
  subst hd_cases; norm_num at hc1; linarith

private lemma oddNonEquilibDist_eq_add {d : ℕ} {c : ℝ} (hd : 3 ≤ d) (X : Fin d → Fin 2) :
    oddNonEquilibDist d c X =
      (if X = 0 then (2 * (d : ℝ) * c - (d : ℝ) + 1) / ((d : ℝ) + 1) else 0) +
        (if hammingNorm X = (d + 1) / 2 then
          (2 * (d : ℝ) * (1 - c)) / (((d : ℝ) + 1) * (d.choose ((d + 1) / 2) : ℝ)) else 0) := by
  have hr_pos : 0 < (d + 1) / 2 := by omega
  by_cases h0 : X = 0
  · subst h0; simp [oddNonEquilibDist_def, (hr_pos.ne').symm]
  · by_cases hr : hammingNorm X = (d + 1) / 2 <;> simp [oddNonEquilibDist_def, h0, hr]

private lemma card_hammingSphere_zero_fin_two (d r : ℕ) :
    (Finset.univ.filter fun X : Fin d → Fin 2 ↦ hammingNorm X = r).card = d.choose r := by
  have hflt : (Finset.univ.filter fun X : Fin d → Fin 2 ↦ hammingNorm X = r) =
      TauCeti.hammingSphere (0 : Fin d → Fin 2) r := by
    ext X; simp only [TauCeti.mem_hammingSphere, hammingDist_zero_left, Finset.mem_filter,
      Finset.mem_univ, true_and]
  rw [hflt, TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def, Fintype.card_fin,
    Fintype.card_fin]; simp

private lemma card_filter_coord_zero_hammingNorm_eq (d r : ℕ) (i : Fin d) :
    (Finset.univ.filter fun X : Fin d → Fin 2 ↦ X i = 0 ∧ hammingNorm X = r).card =
      (d - 1).choose r := by
  have hcard_ne : Fintype.card {j : Fin d // j ≠ i} = d - 1 := by
    have h := Fintype.card_subtype_compl (fun j : Fin d ↦ j = i)
    rw [Fintype.card_fin, Fintype.card_subtype_eq] at h; exact h
  have hsphere : (TauCeti.hammingSphere (0 : {j : Fin d // j ≠ i} → Fin 2) r).card =
      (d - 1).choose r := by
    rw [TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def, Fintype.card_fin, hcard_ne]
    simp
  rw [← hsphere]
  refine Finset.card_bij (fun X _ j ↦ X j.1) (fun X hX ↦ ?_) (fun X₁ hX₁ X₂ hX₂ heq ↦ ?_)
    (fun Y hY ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
    have hcb : (Finset.univ.filter fun j : {j : Fin d // j ≠ i} ↦ X j.1 ≠ 0).card =
        (Finset.univ.filter fun j : Fin d ↦ X j ≠ 0).card :=
      Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ heq ↦ Subtype.ext heq)
        (fun j hj ↦
          have hji : j ≠ i := fun h ↦ (Finset.mem_filter.mp hj).2 (h ▸ hX.1)
          ⟨⟨j, hji⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
    rw [TauCeti.mem_hammingSphere, hammingDist_zero_left, hammingNorm, hcb]
    exact hX.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX₁ hX₂; ext j
    by_cases hji : j = i
    · subst hji; rw [hX₁.1, hX₂.1]
    · exact congrArg Fin.val (congrFun heq ⟨j, hji⟩)
  · rw [TauCeti.mem_hammingSphere, hammingDist_zero_left] at hY
    let X : Fin d → Fin 2 := fun j ↦ if h : j = i then 0 else Y ⟨j, h⟩
    refine ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [X], ?_⟩,
      funext fun j ↦ by simp [X, j.2]⟩
    rw [hammingNorm, show (Finset.univ.filter fun j : Fin d ↦ X j ≠ 0).card =
        (Finset.univ.filter fun j : {j : Fin d // j ≠ i} ↦ Y j ≠ 0).card from
      Finset.card_bij (fun j hj ↦ ⟨j, fun h ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; subst h; simp [X] at hj⟩)
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have hji : j ≠ i := fun h ↦ by subst h; simp [X] at hj
          simpa [X, hji] using hj)
        (fun _ _ _ _ heq ↦ congrArg Subtype.val heq)
        (fun j hj ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [X, j.2, (Finset.mem_filter.mp hj).2]⟩, Subtype.ext rfl⟩)]
    exact hY

/-- For odd `d` and `1 / 2 < c < 3 / 4 - 1 / (4 * d)`, `oddNonEquilibDist d c` is a probability
distribution on `Q_d`. -/
theorem isProbDist_oddNonEquilibDist {d : ℕ} {c : ℝ} (hodd : Odd d) (hc0 : 1 / 2 < c)
    (hc1 : c < 3 / 4 - 1 / (4 * (d : ℝ))) :
    ProbabilityTheory.IsProbDist (oddNonEquilibDist d c) := by
  have hd3 : 3 ≤ d := three_le_of_odd_interval hodd hc0 hc1
  have hc_lt1 : c < 1 := by linarith [show (0 : ℝ) < 1 / (4 * (d : ℝ)) by positivity]
  have hnum0 : 0 ≤ 2 * (d : ℝ) * c - (d : ℝ) + 1 := by nlinarith
  have hnum1 : 0 ≤ 2 * (d : ℝ) * (1 - c) := mul_nonneg (by positivity) (by linarith)
  have hden : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hch : (0 : ℝ) < (d.choose ((d + 1) / 2) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [ProbabilityTheory.isProbDist_iff]; refine ⟨fun X ↦ ?_, ?_⟩
  · rw [oddNonEquilibDist_def]; split_ifs
    · exact div_nonneg hnum0 hden.le
    · exact div_nonneg hnum1 (mul_nonneg hden.le hch.le)
    · exact le_rfl
  · simp_rw [oddNonEquilibDist_eq_add hd3, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ (0 : Fin d → Fin 2)) h,
      ← Finset.sum_filter, Finset.sum_const, card_hammingSphere_zero_fin_two, nsmul_eq_mul]
    have h1 : (d.choose ((d + 1) / 2) : ℝ) ≠ 0 := hch.ne'; have h2 : (d : ℝ) + 1 ≠ 0 := hden.ne'
    field_simp; ring

/-- Every coordinate marginal zero weight of `oddNonEquilibDist d c` equals `c`. -/
theorem marginalZeroWeight_oddNonEquilibDist {d : ℕ} {c : ℝ} (hodd : Odd d) (hc0 : 1 / 2 < c)
    (hc1 : c < 3 / 4 - 1 / (4 * (d : ℝ))) (i : Fin d) :
    marginalZeroWeight (oddNonEquilibDist d c) i = c := by
  have hd3 : 3 ≤ d := three_le_of_odd_interval hodd hc0 hc1; let r : ℕ := (d + 1) / 2
  rw [marginalZeroWeight_def]; simp_rw [oddNonEquilibDist_eq_add hd3, Finset.sum_add_distrib]
  have h0_mem : (0 : Fin d → Fin 2) ∈ Finset.univ.filter fun X : Fin d → Fin 2 ↦ X i = 0 := by simp
  have hsum0 : ∑ X ∈ Finset.univ.filter (fun X : Fin d → Fin 2 ↦ X i = 0),
      (if X = 0 then (2 * (d : ℝ) * c - (d : ℝ) + 1) / ((d : ℝ) + 1) else 0) =
      (2 * (d : ℝ) * c - (d : ℝ) + 1) / ((d : ℝ) + 1) := by
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd h0_mem h]
  have hsum1 : ∑ X ∈ Finset.univ.filter (fun X : Fin d → Fin 2 ↦ X i = 0),
      (if hammingNorm X = r then
        (2 * (d : ℝ) * (1 - c)) / (((d : ℝ) + 1) * (d.choose r : ℝ)) else 0) =
      ((d - 1).choose r : ℝ) *
        ((2 * (d : ℝ) * (1 - c)) / (((d : ℝ) + 1) * (d.choose r : ℝ))) := by
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const,
      card_filter_coord_zero_hammingNorm_eq d r i, nsmul_eq_mul]
  have hchoose_rel : ((d - 1).choose r : ℝ) = (d.choose r : ℝ) * ((d : ℝ) - 1) / (2 * (d : ℝ)) := by
    rcases hodd with ⟨m, hm⟩; have hm_eq := Nat.choose_mul_succ_eq (d - 1) r
    have hd1 : (d - 1) + 1 = d := by omega
    have hdr : 2 * (d - r) = d - 1 := by dsimp only [r]; omega
    rw [hd1] at hm_eq
    have hm' : 2 * ((d - 1).choose r * d) = d.choose r * (d - 1) := by
      calc 2 * ((d - 1).choose r * d) = d.choose r * (2 * (d - r)) := by rw [hm_eq]; ring
        _ = d.choose r * (d - 1) := by rw [hdr]
    have hnat := congrArg (Nat.cast (R := ℝ)) hm'
    push_cast [Nat.cast_sub (by omega : 1 ≤ d)] at hnat
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    field_simp; linarith
  have hden_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  have hch_ne : (d.choose r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  rw [hsum0, hsum1, hchoose_rel]; field_simp; ring

private lemma cubePayoff₁_oddNonEquilibDist_cubeOne_zero {d : ℕ} {c : ℝ} (hodd : Odd d)
    (hc0 : 1 / 2 < c) (hc1 : c < 3 / 4 - 1 / (4 * (d : ℝ))) :
    1 / 2 < cubePayoff₁ (oddNonEquilibDist d c) (cubeOne d) 0 := by
  have hd3 : 3 ≤ d := three_le_of_odd_interval hodd hc0 hc1; let r : ℕ := (d + 1) / 2
  have hr_eq : d = 2 * r - 1 := by rcases hodd with ⟨m, hm⟩; omega
  have hsub : Finset.univ.filter (fun X : Fin d → Fin 2 ↦ hammingNorm X = r) ⊆
      cubeVoronoiCell (cubeOne d) 0 := fun X hX ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cubeVoronoiCell] at hX ⊢
    rw [← cubeCompl_zero d, hammingDist_cubeCompl_right, hammingDist_zero_right, hX]; omega
  have hnonneg := (isProbDist_oddNonEquilibDist hodd hc0 hc1).nonneg
  have hcell_ge : (2 * (d : ℝ) * (1 - c)) / ((d : ℝ) + 1) ≤
      ∑ X ∈ cubeVoronoiCell (cubeOne d) 0, oddNonEquilibDist d c X := by
    calc (2 * (d : ℝ) * (1 - c)) / ((d : ℝ) + 1)
        = ∑ X ∈ Finset.univ.filter (fun X : Fin d → Fin 2 ↦ hammingNorm X = r),
            (2 * (d : ℝ) * (1 - c)) / (((d : ℝ) + 1) * (d.choose r : ℝ)) := by
          have hch_ne : (d.choose r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
          rw [Finset.sum_const, card_hammingSphere_zero_fin_two, nsmul_eq_mul]; field_simp
      _ ≤ ∑ X ∈ Finset.univ.filter (fun X : Fin d → Fin 2 ↦ hammingNorm X = r),
            oddNonEquilibDist d c X :=
          Finset.sum_le_sum fun X hX ↦ by
            have hXr : hammingNorm X = (d + 1) / 2 := (Finset.mem_filter.mp hX).2
            have hX0 : X ≠ 0 := fun h0 ↦ by subst h0; simp at hXr; omega
            dsimp only [r]; rw [oddNonEquilibDist_def, ite_eq_right_iff.mpr fun h ↦ absurd h hX0,
              ite_eq_left_iff.mpr fun h ↦ absurd hXr h]
      _ ≤ ∑ X ∈ cubeVoronoiCell (cubeOne d) 0, oddNonEquilibDist d c X :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun X _ _ ↦ hnonneg X
  have htie_nn : 0 ≤ (1 / 2 : ℝ) * ∑ X ∈ cubeVoronoiTie (cubeOne d) 0, oddNonEquilibDist d c X :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun X _ ↦ hnonneg X)
  have hlt_half : 1 / 2 < (2 * (d : ℝ) * (1 - c)) / ((d : ℝ) + 1) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hden_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    rw [lt_div_iff₀ hden_pos]
    have h4d_pos : (0 : ℝ) < 4 * (d : ℝ) := by positivity
    have := mul_lt_mul_of_pos_left hc1 h4d_pos; field_simp at this; linarith
  rw [cubePayoff₁_def]; linarith

/-- Sharpness (odd `d`): for any odd `d` and `1 / 2 < c < 3 / 4 - 1 / (4 * d)`, there exists a
probability distribution on `Q_d` with `w_i^0 = c` for all `i` that admits no equilibrium. -/
theorem exists_not_isCubeEquilibrium_odd {d : ℕ} {c : ℝ} (hodd : Odd d)
    (hc0 : 1 / 2 < c) (hc1 : c < 3 / 4 - 1 / (4 * (d : ℝ))) :
    ∃ μ : (Fin d → Fin 2) → ℝ, ProbabilityTheory.IsProbDist μ ∧
      (∀ i : Fin d, marginalZeroWeight μ i = c) ∧ ¬ ∃ A B, IsCubeEquilibrium μ A B := by
  have hμ := isProbDist_oddNonEquilibDist hodd hc0 hc1
  have hm := marginalZeroWeight_oddNonEquilibDist hodd hc0 hc1
  refine ⟨oddNonEquilibDist d c, hμ, hm, ?_⟩
  rw [exists_isCubeEquilibrium_iff_zero hμ (fun i ↦ by rw [hm i]; exact hc0),
    isCubeEquilibrium_zero_iff_forall_le hμ]
  push Not; exact ⟨cubeOne d, cubePayoff₁_oddNonEquilibDist_cubeOne_zero hodd hc0 hc1⟩

/-- Repaired sharp non-equilibrium distribution on `Q_d` for even `d > 0` with constant marginal
zero weight `c` in `(1 / 2, 3 / 4 - 1 / (4 * (d - 1)))`, defined as the product of
`oddNonEquilibDist (d - 1) c` on the first `d - 1` coordinates and a Bernoulli distribution of
parameter `1 - c` on the final coordinate. -/
noncomputable def evenNonEquilibDist (d : ℕ) (c : ℝ) (X : Fin d → Fin 2) : ℝ :=
  if hd : 0 < d then
    oddNonEquilibDist (d - 1) c
        (fun j : Fin (d - 1) ↦ X ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le d 1)⟩) *
      (if X ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ = 0 then c else 1 - c)
  else 0

/-- Definitional expansion of `evenNonEquilibDist` at `d = n + 1`. -/
theorem evenNonEquilibDist_succ (n : ℕ) (c : ℝ) (X : Fin (n + 1) → Fin 2) :
    evenNonEquilibDist (n + 1) c X =
      oddNonEquilibDist n c (fun j : Fin n ↦ X j.castSucc) *
        (if X (Fin.last n) = 0 then c else 1 - c) :=
  dite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_pos n) h

private def snocTwo {n : ℕ} (Y : Fin n → Fin 2) (b : Fin 2) : Fin (n + 1) → Fin 2 :=
  Fin.snoc (α := fun _ ↦ Fin 2) Y b

@[simp] private lemma snocTwo_castSucc {n : ℕ} (Y : Fin n → Fin 2) (b : Fin 2) (j : Fin n) :
    snocTwo Y b j.castSucc = Y j := by simp [snocTwo]

@[simp] private lemma snocTwo_last {n : ℕ} (Y : Fin n → Fin 2) (b : Fin 2) :
    snocTwo Y b (Fin.last n) = b := by simp [snocTwo]

private def splitLastEquiv (n : ℕ) : (Fin (n + 1) → Fin 2) ≃ (Fin n → Fin 2) × Fin 2 where
  toFun X := (fun j ↦ X j.castSucc, X (Fin.last n))
  invFun p := snocTwo p.1 p.2
  left_inv X := Fin.snoc_init_self X
  right_inv p := by ext <;> simp

@[simp] private lemma splitLastEquiv_symm_apply (n : ℕ) (p : (Fin n → Fin 2) × Fin 2) :
    (splitLastEquiv n).symm p = snocTwo p.1 p.2 := rfl

private lemma odd_pred_of_even_interval {d : ℕ} {c : ℝ} (heven : Even d) (hd0 : 0 < d)
    (hc0 : 1 / 2 < c) (hc1 : c < 3 / 4 - 1 / (4 * ((d : ℝ) - 1))) :
    Odd (d - 1) ∧ c < 3 / 4 - 1 / (4 * ((d - 1 : ℕ) : ℝ)) := by
  have hd4 : 4 ≤ d := by
    by_contra hlt; have hd2 : d = 2 := by rcases heven with ⟨r, hr⟩; omega
    subst hd2; norm_num at hc1; linarith
  have hodd : Odd (d - 1) := by rcases heven with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd0, Nat.cast_one]
  exact ⟨hodd, hcast ▸ hc1⟩

/-- For even `d > 0` and `1 / 2 < c < 3 / 4 - 1 / (4 * (d - 1))`, `evenNonEquilibDist d c` is a
probability distribution on `Q_d`. -/
theorem isProbDist_evenNonEquilibDist {d : ℕ} {c : ℝ} (heven : Even d) (hd0 : 0 < d)
    (hc0 : 1 / 2 < c) (hc1 : c < 3 / 4 - 1 / (4 * ((d : ℝ) - 1))) :
    ProbabilityTheory.IsProbDist (evenNonEquilibDist d c) := by
  obtain ⟨hodd, hc1'⟩ := odd_pred_of_even_interval heven hd0 hc0 hc1
  have hc_le1 : c ≤ 1 := by
    have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (three_le_of_odd_interval hodd hc0 hc1'))
    have h4 : (0 : ℝ) < 1 / (4 * ((d - 1 : ℕ) : ℝ)) := by positivity
    linarith
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0.ne'
  have hν := isProbDist_oddNonEquilibDist hodd hc0 hc1'; have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [ProbabilityTheory.isProbDist_iff]; refine ⟨fun X ↦ ?_, ?_⟩
  · rw [evenNonEquilibDist_succ]; refine mul_nonneg (hν.nonneg _) ?_; split_ifs <;> linarith
  · rw [← Equiv.sum_comp (splitLastEquiv n).symm]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, splitLastEquiv_symm_apply,
      evenNonEquilibDist_succ, snocTwo_castSucc, snocTwo_last, ↓reduceIte, h10]
    simp_rw [show ∀ Y : Fin n → Fin 2, oddNonEquilibDist n c Y * c +
        oddNonEquilibDist n c Y * (1 - c) = oddNonEquilibDist n c Y from fun Y ↦ by ring]
    exact hν.sum_eq_one

/-- Every coordinate marginal zero weight of `evenNonEquilibDist d c` equals `c`. -/
theorem marginalZeroWeight_evenNonEquilibDist {d : ℕ} {c : ℝ} (heven : Even d) (hd0 : 0 < d)
    (hc0 : 1 / 2 < c) (hc1 : c < 3 / 4 - 1 / (4 * ((d : ℝ) - 1))) (i : Fin d) :
    marginalZeroWeight (evenNonEquilibDist d c) i = c := by
  obtain ⟨hodd, hc1'⟩ := odd_pred_of_even_interval heven hd0 hc0 hc1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0.ne'
  have hν := isProbDist_oddNonEquilibDist hodd hc0 hc1'
  have hsum_nu : ∑ Y : Fin n → Fin 2, oddNonEquilibDist n c Y = 1 := hν.sum_eq_one
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [marginalZeroWeight_def, Finset.sum_filter, ← Equiv.sum_comp (splitLastEquiv n).symm]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, splitLastEquiv_symm_apply,
    evenNonEquilibDist_succ, snocTwo_castSucc, snocTwo_last]
  induction i using Fin.lastCases with
  | last =>
    simp only [snocTwo_last, ↓reduceIte, h10, add_zero]; rw [← Finset.sum_mul]
    change (∑ Y : Fin n → Fin 2, oddNonEquilibDist n c Y) * c = c; rw [hsum_nu, one_mul]
  | cast j =>
    simp only [snocTwo_castSucc, ↓reduceIte, h10]
    simp_rw [show ∀ Y : Fin n → Fin 2, (if Y j = 0 then oddNonEquilibDist n c Y * c else 0) +
        (if Y j = 0 then oddNonEquilibDist n c Y * (1 - c) else 0) =
        if Y j = 0 then oddNonEquilibDist n c Y else 0 from fun Y ↦ by split_ifs <;> ring,
      ← Finset.sum_filter, ← marginalZeroWeight_def]
    exact marginalZeroWeight_oddNonEquilibDist hodd hc0 hc1' j

/-- Sharpness (even `d > 0`): for any even `d > 0` and `1 / 2 < c < 3 / 4 - 1 / (4 * (d - 1))`,
there exists a probability distribution on `Q_d` with `w_i^0 = c` for all `i` that admits no
equilibrium. -/
theorem exists_not_isCubeEquilibrium_even {d : ℕ} {c : ℝ} (heven : Even d) (hd0 : 0 < d)
    (hc0 : 1 / 2 < c) (hc1 : c < 3 / 4 - 1 / (4 * ((d : ℝ) - 1))) :
    ∃ μ : (Fin d → Fin 2) → ℝ, ProbabilityTheory.IsProbDist μ ∧
      (∀ i : Fin d, marginalZeroWeight μ i = c) ∧ ¬ ∃ A B, IsCubeEquilibrium μ A B := by
  have hμ := isProbDist_evenNonEquilibDist heven hd0 hc0 hc1
  have hm := marginalZeroWeight_evenNonEquilibDist heven hd0 hc0 hc1
  obtain ⟨hodd, hc1'⟩ := odd_pred_of_even_interval heven hd0 hc0 hc1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0.ne'
  refine ⟨evenNonEquilibDist (n + 1) c, hμ, hm, ?_⟩
  rw [exists_isCubeEquilibrium_iff_zero hμ (fun i ↦ by rw [hm i]; exact hc0),
    isCubeEquilibrium_zero_iff_forall_le hμ]; push Not
  let Astar : Fin (n + 1) → Fin 2 := snocTwo (cubeOne n) 0; refine ⟨Astar, ?_⟩
  have hdist_cmp : ∀ (Y : Fin n → Fin 2) (b : Fin 2),
      (hammingDist (snocTwo Y b) Astar < hammingDist (snocTwo Y b) 0 ↔
        hammingDist Y (cubeOne n) < hammingDist Y 0) ∧
      (hammingDist (snocTwo Y b) Astar = hammingDist (snocTwo Y b) 0 ↔
        hammingDist Y (cubeOne n) = hammingDist Y 0) := fun Y b ↦ by
    have hA : hammingDist (snocTwo Y b) Astar =
        hammingDist Y (cubeOne n) + if b ≠ 0 then 1 else 0 := by
      rw [hammingDist, Finset.card_filter, Fin.sum_univ_castSucc, hammingDist, Finset.card_filter]
      simp only [Astar, snocTwo_castSucc, snocTwo_last, cubeOne_apply, ne_eq]
      exact congrArg (· + _) (Finset.sum_congr rfl fun x _ ↦ by by_cases hx : Y x = 1 <;> simp [hx])
    have h0 : hammingDist (snocTwo Y b) 0 = hammingDist Y 0 + if b ≠ 0 then 1 else 0 := by
      rw [hammingDist, Finset.card_filter, Fin.sum_univ_castSucc, hammingDist, Finset.card_filter]
      simp [snocTwo_castSucc, snocTwo_last]
    rw [hA, h0]; exact ⟨by omega, by omega⟩
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hpay_eq : cubePayoff₁ (evenNonEquilibDist (n + 1) c) Astar 0 =
      cubePayoff₁ (oddNonEquilibDist n c) (cubeOne n) 0 := by
    rw [cubePayoff₁_def, cubePayoff₁_def, cubeVoronoiCell_def, cubeVoronoiTie_def,
      cubeVoronoiCell_def, cubeVoronoiTie_def, Finset.sum_filter, Finset.sum_filter,
      Finset.sum_filter, Finset.sum_filter,
      ← Equiv.sum_comp (splitLastEquiv n).symm, ← Equiv.sum_comp (splitLastEquiv n).symm]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, splitLastEquiv_symm_apply,
      evenNonEquilibDist_succ, snocTwo_castSucc, snocTwo_last, ↓reduceIte, h10]
    have hcell : ∀ Y : Fin n → Fin 2,
        (if hammingDist (snocTwo Y 0) Astar < hammingDist (snocTwo Y 0) 0 then
            oddNonEquilibDist n c Y * c else 0) +
          (if hammingDist (snocTwo Y 1) Astar < hammingDist (snocTwo Y 1) 0 then
            oddNonEquilibDist n c Y * (1 - c) else 0) =
          if hammingDist Y (cubeOne n) < hammingDist Y 0 then
            oddNonEquilibDist n c Y else 0 := fun Y ↦ by simp only [hdist_cmp]; split_ifs <;> ring
    have htie : ∀ Y : Fin n → Fin 2,
        (if hammingDist (snocTwo Y 0) Astar = hammingDist (snocTwo Y 0) 0 then
            oddNonEquilibDist n c Y * c else 0) +
          (if hammingDist (snocTwo Y 1) Astar = hammingDist (snocTwo Y 1) 0 then
            oddNonEquilibDist n c Y * (1 - c) else 0) =
          if hammingDist Y (cubeOne n) = hammingDist Y 0 then
            oddNonEquilibDist n c Y else 0 := fun Y ↦ by simp only [hdist_cmp]; split_ifs <;> ring
    change (∑ Y, _) + 1 / 2 * (∑ Y, _) = (∑ Y, _) + 1 / 2 * (∑ Y, _)
    simp_rw [hcell, htie]
  rw [hpay_eq]; exact cubePayoff₁_oddNonEquilibDist_cubeOne_zero hodd hc0 hc1'

private lemma cubeFlip_univ_not_exists_eq {d : ℕ} {c : ℝ}
    (h : ∃ μ : (Fin d → Fin 2) → ℝ, ProbabilityTheory.IsProbDist μ ∧
      (∀ i : Fin d, marginalZeroWeight μ i = 1 - c) ∧ ¬ ∃ A B, IsCubeEquilibrium μ A B) :
    ∃ μ : (Fin d → Fin 2) → ℝ, ProbabilityTheory.IsProbDist μ ∧
      (∀ i : Fin d, marginalZeroWeight μ i = c) ∧ ¬ ∃ A B, IsCubeEquilibrium μ A B := by
  obtain ⟨ν, hν, hm, hno⟩ := h
  refine ⟨ν ∘ cubeFlip Finset.univ, isProbDist_comp_cubeFlip hν Finset.univ, fun i ↦ ?_, ?_⟩
  · rw [marginalZeroWeight_comp_cubeFlip hν Finset.univ i,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h, hm i]; ring
  · rintro ⟨A, B, heq⟩; rw [isCubeEquilibrium_comp_cubeFlip_iff] at heq; exact hno ⟨_, _, heq⟩

/-- Symmetric lower-tail sharpness (odd `d`): for `1 / 4 + 1 / (4 * d) < c < 1 / 2`, there exists
a distribution on `Q_d` with `w_i^0 = c` for all `i` having no equilibrium. -/
theorem exists_not_isCubeEquilibrium_odd_low {d : ℕ} {c : ℝ} (hodd : Odd d)
    (hc0 : 1 / 4 + 1 / (4 * (d : ℝ)) < c) (hc1 : c < 1 / 2) :
    ∃ μ : (Fin d → Fin 2) → ℝ, ProbabilityTheory.IsProbDist μ ∧
      (∀ i : Fin d, marginalZeroWeight μ i = c) ∧ ¬ ∃ A B, IsCubeEquilibrium μ A B :=
  cubeFlip_univ_not_exists_eq (exists_not_isCubeEquilibrium_odd hodd (c := 1 - c) (by linarith)
    (by linarith))

/-- Symmetric lower-tail sharpness (even `d > 0`): for `1 / 4 + 1 / (4 * (d - 1)) < c < 1 / 2`,
there exists a distribution on `Q_d` with `w_i^0 = c` for all `i` having no equilibrium. -/
theorem exists_not_isCubeEquilibrium_even_low {d : ℕ} {c : ℝ} (heven : Even d) (hd0 : 0 < d)
    (hc0 : 1 / 4 + 1 / (4 * ((d : ℝ) - 1)) < c) (hc1 : c < 1 / 2) :
    ∃ μ : (Fin d → Fin 2) → ℝ, ProbabilityTheory.IsProbDist μ ∧
      (∀ i : Fin d, marginalZeroWeight μ i = c) ∧ ¬ ∃ A B, IsCubeEquilibrium μ A B :=
  cubeFlip_univ_not_exists_eq (exists_not_isCubeEquilibrium_even heven hd0 (c := 1 - c)
    (by linarith) (by linarith))

/-- Complementary lower-tail equilibrium existence (odd `d`): if
`w_i^0 ≤ 1 / 4 + 1 / (4 * d)` for all `i`, then `(cubeOne d, cubeOne d)` is an equilibrium. -/
theorem exists_isCubeEquilibrium_of_le_quarter_add_odd {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (hodd : Odd d)
    (hle : ∀ i : Fin d, marginalZeroWeight μ i ≤ 1 / 4 + 1 / (4 * (d : ℝ))) :
    ∃ A B, IsCubeEquilibrium μ A B := by
  have heq0 : IsCubeEquilibrium (μ ∘ cubeFlip Finset.univ) 0 0 :=
    isCubeEquilibrium_zero_of_ge_bound (isProbDist_comp_cubeFlip hμ Finset.univ)
      (fun _ i ↦ by rw [marginalZeroWeight_comp_cubeFlip hμ Finset.univ i,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]; linarith [hle i])
      (fun heven _ ↦ False.elim ((Nat.not_odd_iff_even.mpr heven) hodd))
  rw [isCubeEquilibrium_comp_cubeFlip_iff] at heq0; exact ⟨_, _, heq0⟩

/-- Complementary lower-tail equilibrium existence (even `d`): if
`w_i^0 ≤ 1 / 4 + 1 / (4 * (d - 1))` for all `i`, then `(cubeOne d, cubeOne d)` is an
equilibrium. -/
theorem exists_isCubeEquilibrium_of_le_quarter_add_even {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (heven : Even d)
    (hle : ∀ i : Fin d, marginalZeroWeight μ i ≤ 1 / 4 + 1 / (4 * ((d : ℝ) - 1))) :
    ∃ A B, IsCubeEquilibrium μ A B := by
  have heq0 : IsCubeEquilibrium (μ ∘ cubeFlip Finset.univ) 0 0 :=
    isCubeEquilibrium_zero_of_ge_bound (isProbDist_comp_cubeFlip hμ Finset.univ)
      (fun hodd _ ↦ False.elim ((Nat.not_odd_iff_even.mpr heven) hodd))
      (fun _ i ↦ by rw [marginalZeroWeight_comp_cubeFlip hμ Finset.univ i,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]; linarith [hle i])
  rw [isCubeEquilibrium_comp_cubeFlip_iff] at heq0; exact ⟨_, _, heq0⟩

/-- In dimensions `d ≤ 2`, every probability distribution on `Q_d` has an equilibrium
(witnessed by `(majorityPoint μ, majorityPoint μ)`). -/
theorem exists_isCubeEquilibrium_dim_le_two {d : ℕ} (hd : d ≤ 2) {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) : ∃ A B, IsCubeEquilibrium μ A B := by
  have hhalf : ∀ i : Fin d,
      (1 / 2 : ℝ) ≤ max (marginalZeroWeight μ i) (1 - marginalZeroWeight μ i) := fun i ↦
    (le_total (marginalZeroWeight μ i) (1 / 2)).elim
      (fun h ↦ le_max_of_le_right (by linarith)) (fun h ↦ le_max_of_le_left h)
  refine ⟨majorityPoint μ, majorityPoint μ,
    isCubeEquilibrium_majorityPoint_of_ge_bound hμ (fun hodd i ↦ ?_) (fun heven i ↦ ?_)⟩
  · have hd1 : d = 1 := by rcases hodd with ⟨r, hr⟩; omega
    subst hd1; rw [show (3 / 4 - 1 / (4 * ((1 : ℕ) : ℝ)) : ℝ) = 1 / 2 by norm_num]; exact hhalf i
  · rcases show d = 0 ∨ d = 2 by rcases heven with ⟨r, hr⟩; omega with rfl | rfl
    · exact i.elim0
    · rw [show (3 / 4 - 1 / (4 * (((2 : ℕ) : ℝ) - 1)) : ℝ) = 1 / 2 by norm_num]; exact hhalf i

private lemma cubePayoff₁_eq_half_of_hammingDist_le_two_balanced {μ : (Fin 3 → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (hbal : ∀ i : Fin 3, marginalZeroWeight μ i = 1 / 2)
    {A B : Fin 3 → Fin 2} (hdist : hammingDist A B ≤ 2) :
    cubePayoff₁ μ A B = 1 / 2 := by
  have hweight_eq : ∀ (i : Fin 3) (a : Fin 2),
      ∑ V ∈ Finset.univ.filter (fun V : Fin 3 → Fin 2 ↦ V i = a), μ V = 1 / 2 := fun i a ↦ by
    rcases fin_two_eq_zero_or_one a with rfl | rfl
    · exact (marginalZeroWeight_def μ i).symm.trans (hbal i)
    · rw [sum_filter_eq_one_eq_one_sub_marginalZeroWeight hμ i, hbal i]; norm_num
  have hdiff_le : (Finset.univ.filter fun i : Fin 3 ↦ A i ≠ B i).card ≤ 2 := hdist
  rcases Nat.eq_zero_or_pos (Finset.univ.filter fun i : Fin 3 ↦ A i ≠ B i).card with h0 | hpos
  · have hAB : A = B := eq_of_hammingDist_eq_zero h0; subst hAB; exact cubePayoff₁_self hμ A
  · rcases show (Finset.univ.filter fun i : Fin 3 ↦ A i ≠ B i).card = 1 ∨
        (Finset.univ.filter fun i : Fin 3 ↦ A i ≠ B i).card = 2 by omega with h1 | h2
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      have hdiff_i : A i ≠ B i :=
        (Finset.mem_filter.mp (hi ▸ Finset.mem_singleton_self i : i ∈ _)).2
      have hrest : ∀ j : Fin 3, j ≠ i → A j = B j := fun j hj ↦ by_contra fun hne ↦ hj
        (Finset.mem_singleton.mp (hi ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
      rw [show A = Function.update B i (A i) from funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, hrest j hj]]
      rcases fin_two_eq_zero_or_one (A i) with hAi | hAi
      · rw [hAi, cubePayoff₁_update_zero_of_eq_one μ
          ((fin_two_ne_zero_iff (B i)).mp (hAi ▸ hdiff_i.symm)), hbal i]
      · rw [hAi, cubePayoff₁_update_one_of_eq_zero hμ
          ((fin_two_ne_one_iff (B i)).mp (hAi ▸ hdiff_i.symm)), hbal i]; norm_num
    · have hcompl_card : (Finset.univ.filter fun i : Fin 3 ↦ A i = B i).card = 1 := by
        have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3)))
          (fun i : Fin 3 ↦ A i = B i)
        rw [Finset.card_univ, Fintype.card_fin] at hs
        change _ + (Finset.univ.filter fun i : Fin 3 ↦ A i ≠ B i).card = 3 at hs; omega
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcompl_card
      have hk_eq : A k = B k := (Finset.mem_filter.mp (hk ▸ Finset.mem_singleton_self k : k ∈ _)).2
      let i : Fin 3 := ⟨(k.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
      let j : Fin 3 := ⟨(k.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩
      have hk_diff : ∀ m : Fin 3, m ≠ k → A m ≠ B m := fun m hm heq ↦ hm
        (Finset.mem_singleton.mp (hk ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ m, heq⟩))
      have hAi_ne : A i ≠ B i := hk_diff i (by fin_cases k <;> decide)
      have hAj_ne : A j ≠ B j := hk_diff j (by fin_cases k <;> decide)
      have hid : ∀ V : Fin 3 → Fin 2,
          (if hammingDist V A < hammingDist V B then μ V else 0) +
            (1 / 2 : ℝ) * (if hammingDist V A = hammingDist V B then μ V else 0) =
            (1 / 2 : ℝ) * ((if V i = A i then μ V else 0) + (if V j = A j then μ V else 0)) := by
        intro V
        have hDA : hammingDist V A = (if V i ≠ A i then 1 else 0) +
            (if V j ≠ A j then 1 else 0) + (if V k ≠ A k then 1 else 0) := by
          rw [hammingDist, Finset.card_filter]
          fin_cases k <;> simp [Fin.sum_univ_three, i, j] <;> omega
        have hDB : hammingDist V B = (if V i ≠ B i then 1 else 0) +
            (if V j ≠ B j then 1 else 0) + (if V k ≠ B k then 1 else 0) := by
          rw [hammingDist, Finset.card_filter]
          fin_cases k <;> simp [Fin.sum_univ_three, i, j] <;> omega
        rw [hDA, hDB, hk_eq]
        rcases fin_two_eq_zero_or_one (A i) with hAi | hAi <;>
          rcases fin_two_eq_zero_or_one (B i) with hBi | hBi <;>
          rcases fin_two_eq_zero_or_one (A j) with hAj | hAj <;>
          rcases fin_two_eq_zero_or_one (B j) with hBj | hBj <;>
          rcases fin_two_eq_zero_or_one (V i) with hVi | hVi <;>
          rcases fin_two_eq_zero_or_one (V j) with hVj | hVj <;> simp_all <;> ring
      rw [cubePayoff₁_def, cubeVoronoiCell_def, cubeVoronoiTie_def, Finset.sum_filter,
        Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
      simp_rw [hid, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter,
        hweight_eq i (A i), hweight_eq j (A j)]
      norm_num

private lemma hammingDist_finThree_le_two_of_ne_compl {X Y : Fin 3 → Fin 2}
    (h : X ≠ cubeCompl Y) : hammingDist X Y ≤ 2 := by
  by_contra hgt
  have hle3 : hammingDist X Y ≤ 3 := by
    simpa [Fintype.card_fin] using hammingDist_le_card_fintype (x := X) (y := Y)
  have h0 : Finset.univ.filter (fun i : Fin 3 ↦ X i ≠ Y i) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [hammingDist] using (show hammingDist X Y = 3 by omega))
  apply h; ext i
  have hne := (Finset.mem_filter.mp (h0 ▸ Finset.mem_univ i : i ∈ _)).2
  rcases fin_two_eq_zero_or_one (X i) with h1 | h1 <;>
    rcases fin_two_eq_zero_or_one (Y i) with h2 | h2 <;> simp_all [cubeCompl_apply]

/-- Every balanced (`w_i^0 = 1 / 2`) probability distribution on `Q_3` admits an equilibrium
(either `(0, 0)` or `(cubeOne 3, cubeOne 3)`). -/
theorem exists_isCubeEquilibrium_dim_three_balanced {μ : (Fin 3 → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (hbal : ∀ i : Fin 3, marginalZeroWeight μ i = 1 / 2) :
    ∃ A B, IsCubeEquilibrium μ A B := by
  by_cases hle : cubePayoff₁ μ (cubeOne 3) 0 ≤ 1 / 2
  · refine ⟨0, 0, (isCubeEquilibrium_zero_iff_forall_le hμ).mpr fun X ↦ ?_⟩
    by_cases hX : X = cubeOne 3
    · exact hX ▸ hle
    · exact (cubePayoff₁_eq_half_of_hammingDist_le_two_balanced hμ hbal
        (hammingDist_finThree_le_two_of_ne_compl (by rwa [cubeCompl_zero]))).le
  · push Not at hle
    have hsum := cubePayoff₁_add_cubePayoff₂ hμ (cubeOne 3) 0
    rw [cubePayoff₂_eq_swap] at hsum
    refine ⟨cubeOne 3, cubeOne 3, ?_⟩
    rw [isCubeEquilibrium_iff_forall_le]
    have hstep : ∀ X : Fin 3 → Fin 2,
        cubePayoff₁ μ X (cubeOne 3) ≤ cubePayoff₁ μ (cubeOne 3) (cubeOne 3) := by
      intro X; rw [cubePayoff₁_self hμ]
      by_cases hX : X = 0
      · subst hX; linarith
      · exact (cubePayoff₁_eq_half_of_hammingDist_le_two_balanced hμ hbal
          (hammingDist_finThree_le_two_of_ne_compl (by rwa [cubeCompl_cubeOne]))).le
    exact ⟨hstep, hstep⟩

end SharpnessAndComplementaryBounds

section BenchmarkExamples

private def finThreeTupleEquiv : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 where
  toFun X := (X 0, X 1, X 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv X := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private lemma sum_finThree_finTwo (f : (Fin 3 → Fin 2) → ℝ) :
    ∑ X : Fin 3 → Fin 2, f X = f ![0, 0, 0] + f ![0, 0, 1] + (f ![0, 1, 0] + f ![0, 1, 1]) +
      (f ![1, 0, 0] + f ![1, 0, 1] + (f ![1, 1, 0] + f ![1, 1, 1])) := by
  rw [← Equiv.sum_comp finThreeTupleEquiv.symm]
  simp only [finThreeTupleEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma hammingNorm_finThree_vals :
    hammingNorm (![0, 0, 0] : Fin 3 → Fin 2) = 0 ∧
    hammingNorm (![0, 0, 1] : Fin 3 → Fin 2) = 1 ∧
    hammingNorm (![0, 1, 0] : Fin 3 → Fin 2) = 1 ∧
    hammingNorm (![0, 1, 1] : Fin 3 → Fin 2) = 2 ∧
    hammingNorm (![1, 0, 0] : Fin 3 → Fin 2) = 1 ∧
    hammingNorm (![1, 0, 1] : Fin 3 → Fin 2) = 2 ∧
    hammingNorm (![1, 1, 0] : Fin 3 → Fin 2) = 2 ∧
    hammingNorm (![1, 1, 1] : Fin 3 → Fin 2) = 3 := by decide

private lemma hammingDist_finThree (u v : Fin 3 → Fin 2) :
    hammingDist u v = (if u 0 ≠ v 0 then 1 else 0) + (if u 1 ≠ v 1 then 1 else 0) +
      (if u 2 ≠ v 2 then 1 else 0) := by
  rw [hammingDist, Finset.card_filter, Fin.sum_univ_three]

private lemma finThree_zero_eq : (0 : Fin 3 → Fin 2) = ![0, 0, 0] := by decide

private lemma finThree_cubeOne_eq : cubeOne 3 = ![1, 1, 1] := by ext i; fin_cases i <;> rfl

/-- Five-voter probability distribution on `Q_3`, assigning weight `2 / 5` to `(0, 0, 0)` and
`1 / 5` to each of `(0, 1, 1)`, `(1, 0, 1)`, and `(1, 1, 0)`. -/
noncomputable def fiveVoterDist (X : Fin 3 → Fin 2) : ℝ :=
  if X = 0 then 2 / 5 else if hammingNorm X = 2 then 1 / 5 else 0

/-- Definitional expansion of `fiveVoterDist`. -/
theorem fiveVoterDist_def (X : Fin 3 → Fin 2) :
    fiveVoterDist X = if X = 0 then 2 / 5 else if hammingNorm X = 2 then 1 / 5 else 0 := rfl

private lemma fiveVoterDist_vals :
    fiveVoterDist ![0, 0, 0] = 2 / 5 ∧ fiveVoterDist ![0, 0, 1] = 0 ∧
    fiveVoterDist ![0, 1, 0] = 0 ∧ fiveVoterDist ![0, 1, 1] = 1 / 5 ∧
    fiveVoterDist ![1, 0, 0] = 0 ∧ fiveVoterDist ![1, 0, 1] = 1 / 5 ∧
    fiveVoterDist ![1, 1, 0] = 1 / 5 ∧ fiveVoterDist ![1, 1, 1] = 0 := by
  rcases hammingNorm_finThree_vals with ⟨_, hn1, hn2, hn3, hn4, hn5, hn6, hn7⟩
  have hne : (![0, 0, 1] : Fin 3 → Fin 2) ≠ 0 ∧ (![0, 1, 0] : Fin 3 → Fin 2) ≠ 0 ∧
      (![0, 1, 1] : Fin 3 → Fin 2) ≠ 0 ∧ (![1, 0, 0] : Fin 3 → Fin 2) ≠ 0 ∧
      (![1, 0, 1] : Fin 3 → Fin 2) ≠ 0 ∧ (![1, 1, 0] : Fin 3 → Fin 2) ≠ 0 ∧
      (![1, 1, 1] : Fin 3 → Fin 2) ≠ 0 := by decide
  simp only [fiveVoterDist_def, finThree_zero_eq.symm, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1,
    hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2, hn1, hn2, hn3, hn4, hn5, hn6, hn7, ↓reduceIte]
  norm_num

/-- `fiveVoterDist` is a probability distribution on `Q_3`. -/
theorem isProbDist_fiveVoterDist : ProbabilityTheory.IsProbDist fiveVoterDist := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun X ↦ by rw [fiveVoterDist_def]; split_ifs <;> norm_num, ?_⟩
  rw [sum_finThree_finTwo]
  rcases fiveVoterDist_vals with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  rw [h0, h1, h2, h3, h4, h5, h6, h7]; norm_num

/-- Every coordinate marginal zero weight of `fiveVoterDist` is `3 / 5`. -/
theorem marginalZeroWeight_fiveVoterDist (i : Fin 3) :
    marginalZeroWeight fiveVoterDist i = 3 / 5 := by
  rw [marginalZeroWeight_def, Finset.sum_filter, sum_finThree_finTwo]
  rcases fiveVoterDist_vals with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, h6] <;> norm_num

/-- Under `fiveVoterDist`, `cubeOne 3` defeats `0` with payoff `3 / 5`. -/
theorem cubePayoff₁_fiveVoterDist_cubeOne_zero :
    cubePayoff₁ fiveVoterDist (cubeOne 3) 0 = 3 / 5 := by
  rw [cubePayoff₁_def, cubeVoronoiCell_def, cubeVoronoiTie_def, Finset.sum_filter,
    Finset.sum_filter, sum_finThree_finTwo, sum_finThree_finTwo, finThree_cubeOne_eq]
  rcases fiveVoterDist_vals with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have hn : hammingDist (![0, 0, 0] : Fin 3 → Fin 2) ![1, 1, 1] = 3 ∧
      hammingDist (![0, 0, 0] : Fin 3 → Fin 2) 0 = 0 ∧
      hammingDist (![0, 1, 1] : Fin 3 → Fin 2) ![1, 1, 1] = 1 ∧
      hammingDist (![0, 1, 1] : Fin 3 → Fin 2) 0 = 2 ∧
      hammingDist (![1, 0, 1] : Fin 3 → Fin 2) ![1, 1, 1] = 1 ∧
      hammingDist (![1, 0, 1] : Fin 3 → Fin 2) 0 = 2 ∧
      hammingDist (![1, 1, 0] : Fin 3 → Fin 2) ![1, 1, 1] = 1 ∧
      hammingDist (![1, 1, 0] : Fin 3 → Fin 2) 0 = 2 := by decide
  simp [h1, h2, h3, h4, h5, h6, h7, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1,
    hn.2.2.2.2.2.1, hn.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2]; norm_num

/-- Against an opponent at `cubeOne 3` under `fiveVoterDist`, moving from `0` to any position
`X` other than `0` and `cubeOne 3` strictly increases Player 1's payoff (from `2 / 5` to `3 / 5`
at weight `1` and `1 / 2` at weight `2`). -/
theorem cubePayoff₁_fiveVoterDist_gt_zero_cubeOne {X : Fin 3 → Fin 2}
    (hX0 : X ≠ 0) (hX1 : X ≠ cubeOne 3) :
    cubePayoff₁ fiveVoterDist 0 (cubeOne 3) < cubePayoff₁ fiveVoterDist X (cubeOne 3) := by
  have hp0 : cubePayoff₁ fiveVoterDist 0 (cubeOne 3) = 2 / 5 := by
    have hs := cubePayoff₁_add_cubePayoff₂ isProbDist_fiveVoterDist (cubeOne 3) 0
    rw [cubePayoff₂_eq_swap, cubePayoff₁_fiveVoterDist_cubeOne_zero] at hs; linarith
  rw [hp0]
  rw [← finThreeTupleEquiv.symm_apply_apply X] at hX0 hX1 ⊢
  change (![X 0, X 1, X 2] : Fin 3 → Fin 2) ≠ 0 at hX0
  change (![X 0, X 1, X 2] : Fin 3 → Fin 2) ≠ cubeOne 3 at hX1
  change (2 / 5 : ℝ) < cubePayoff₁ fiveVoterDist ![X 0, X 1, X 2] (cubeOne 3)
  rw [finThree_zero_eq] at hX0; rw [finThree_cubeOne_eq] at hX1 ⊢
  generalize X 0 = a at hX0 hX1 ⊢; generalize X 1 = b at hX0 hX1 ⊢; generalize X 2 = c at hX0 hX1 ⊢
  rcases fiveVoterDist_vals with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  rw [cubePayoff₁_def, cubeVoronoiCell_def, cubeVoronoiTie_def, Finset.sum_filter,
    Finset.sum_filter, sum_finThree_finTwo, sum_finThree_finTwo]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | (exfalso; revert hX0 hX1; decide) |
      (simp only [h0, h1, h2, h3, h4, h5, h6, h7, ite_self, add_zero, zero_add,
        hammingDist_finThree]; norm_num)

/-- `fiveVoterDist` admits no global equilibrium (since `(1, 1, 1)` beats `(0, 0, 0)` with
payoff `3 / 5 > 1 / 2`). -/
theorem not_exists_isCubeEquilibrium_fiveVoterDist :
    ¬ ∃ A B, IsCubeEquilibrium fiveVoterDist A B := by
  rw [exists_isCubeEquilibrium_iff_zero isProbDist_fiveVoterDist
      (fun i ↦ by rw [marginalZeroWeight_fiveVoterDist]; norm_num),
    isCubeEquilibrium_zero_iff_forall_le isProbDist_fiveVoterDist]; push Not
  exact ⟨cubeOne 3, by rw [cubePayoff₁_fiveVoterDist_cubeOne_zero]; norm_num⟩

/-- In `fiveVoterDist`, `(0, 0)` is a `2`-local equilibrium. -/
theorem isLocalCubeEquilibrium_fiveVoterDist_two :
    IsLocalCubeEquilibrium fiveVoterDist 2 0 0 := by
  have hstep : ∀ X : Fin 3 → Fin 2, hammingDist 0 X ≤ 2 →
      cubePayoff₁ fiveVoterDist X 0 ≤ 1 / 2 := by
    intro X hdist
    rw [← finThreeTupleEquiv.symm_apply_apply X] at hdist ⊢
    change hammingDist 0 ![X 0, X 1, X 2] ≤ 2 at hdist
    change cubePayoff₁ fiveVoterDist ![X 0, X 1, X 2] 0 ≤ 1 / 2
    generalize X 0 = a at hdist ⊢; generalize X 1 = b at hdist ⊢; generalize X 2 = c at hdist ⊢
    rcases fiveVoterDist_vals with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    rw [cubePayoff₁_def, cubeVoronoiCell_def, cubeVoronoiTie_def, Finset.sum_filter,
      Finset.sum_filter, sum_finThree_finTwo, sum_finThree_finTwo]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | (exfalso; revert hdist; decide) |
        (simp only [h0, h1, h2, h3, h4, h5, h6, h7, ite_self, add_zero, zero_add,
          hammingDist_finThree]; norm_num [finThree_zero_eq])
  rw [isLocalCubeEquilibrium_iff_forall_le]
  simp only [cubePayoff₁_self isProbDist_fiveVoterDist]; exact ⟨hstep, hstep⟩

/-- Benchmark distribution on `Q_3` assigning weight `3 / 10` to `(0, 0, 1)`, `(0, 1, 0)`,
and `(1, 0, 0)`, and `1 / 10` to `(1, 1, 1)`. -/
noncomputable def subcubeBenchmarkDist (X : Fin 3 → Fin 2) : ℝ :=
  if hammingNorm X = 1 then 3 / 10 else if hammingNorm X = 3 then 1 / 10 else 0

/-- Definitional expansion of `subcubeBenchmarkDist`. -/
theorem subcubeBenchmarkDist_def (X : Fin 3 → Fin 2) :
    subcubeBenchmarkDist X =
      if hammingNorm X = 1 then 3 / 10 else if hammingNorm X = 3 then 1 / 10 else 0 := rfl

private lemma subcubeBenchmarkDist_vals :
    subcubeBenchmarkDist ![0, 0, 0] = 0 ∧ subcubeBenchmarkDist ![0, 0, 1] = 3 / 10 ∧
    subcubeBenchmarkDist ![0, 1, 0] = 3 / 10 ∧ subcubeBenchmarkDist ![0, 1, 1] = 0 ∧
    subcubeBenchmarkDist ![1, 0, 0] = 3 / 10 ∧ subcubeBenchmarkDist ![1, 0, 1] = 0 ∧
    subcubeBenchmarkDist ![1, 1, 0] = 0 ∧ subcubeBenchmarkDist ![1, 1, 1] = 1 / 10 := by
  rcases hammingNorm_finThree_vals with ⟨hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7⟩
  simp only [subcubeBenchmarkDist_def, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7]; norm_num

/-- `subcubeBenchmarkDist` is a probability distribution on `Q_3`. -/
theorem isProbDist_subcubeBenchmarkDist : ProbabilityTheory.IsProbDist subcubeBenchmarkDist := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun X ↦ by rw [subcubeBenchmarkDist_def]; split_ifs <;> norm_num, ?_⟩
  rw [sum_finThree_finTwo]
  rcases subcubeBenchmarkDist_vals with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  rw [h0, h1, h2, h3, h4, h5, h6, h7]; norm_num

/-- Every coordinate marginal zero weight of `subcubeBenchmarkDist` is `3 / 5` (below `2 / 3`). -/
theorem marginalZeroWeight_subcubeBenchmarkDist (i : Fin 3) :
    marginalZeroWeight subcubeBenchmarkDist i = 3 / 5 := by
  rw [marginalZeroWeight_def, Finset.sum_filter, sum_finThree_finTwo]
  rcases subcubeBenchmarkDist_vals with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, h6] <;> norm_num

/-- Every `2`-element coordinate subset `I` satisfies
`subcubeWeight subcubeBenchmarkDist I 1 = 9 / 10`. -/
theorem subcubeWeight_subcubeBenchmarkDist {I : Finset (Fin 3)} (hI : I.card = 2) :
    subcubeWeight subcubeBenchmarkDist I 1 = 9 / 10 := by
  have hcompl : (Finset.univ \ I).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin, hI]
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcompl
  have hIeq : I = Finset.univ.erase k := by
    ext j; have : j ∈ Finset.univ \ I ↔ j = k := by rw [hk, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq] at this ⊢
    tauto
  rw [hIeq, subcubeWeight_def, Finset.sum_filter, sum_finThree_finTwo]
  rcases subcubeBenchmarkDist_vals with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have he : ∀ (x : Fin 3) (V : Fin 3 → Fin 2),
      ((Finset.univ.erase x).filter fun i ↦ V i = 1).card =
        (if x ≠ 0 ∧ V 0 = 1 then 1 else 0) + (if x ≠ 1 ∧ V 1 = 1 then 1 else 0) +
          (if x ≠ 2 ∧ V 2 = 1 then 1 else 0) := fun x V ↦ by
    have hs := Finset.add_sum_erase Finset.univ (fun i : Fin 3 ↦ if V i = 1 then 1 else 0)
      (Finset.mem_univ x)
    rw [Fin.sum_univ_three] at hs
    rw [Finset.card_filter]; fin_cases x <;> simp at hs ⊢ <;> omega
  fin_cases k <;> simp [h0, h1, h2, h3, h4, h5, h6, he] <;> norm_num

/-- `(0, 0)` is an equilibrium of `subcubeBenchmarkDist`, verified using the `t = 2, m = 1` odd-`k`
subcube condition at distance `3`. -/
theorem isCubeEquilibrium_subcubeBenchmarkDist_zero :
    IsCubeEquilibrium subcubeBenchmarkDist 0 0 := by
  rw [isCubeEquilibrium_zero_iff_forall_le isProbDist_subcubeBenchmarkDist]
  intro X
  have hle3 : hammingNorm X ≤ 3 := by
    simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := X)
  rcases Nat.lt_or_ge (hammingNorm X) 3 with hlt | hge
  · rcases show hammingNorm X = 0 ∨ hammingNorm X = 1 ∨ hammingNorm X = 2 by omega with
      h0 | h1 | h2
    · have hX0 : X = 0 := hammingNorm_eq_zero.mp h0
      subst hX0; rw [cubePayoff₁_self isProbDist_subcubeBenchmarkDist]
    · by_contra hgt; push Not at hgt
      obtain ⟨i, _, hi⟩ := exists_marginalZeroWeight_lt_odd isProbDist_subcubeBenchmarkDist
        (by omega) (by rw [h1]; exact odd_one) hgt
      rw [marginalZeroWeight_subcubeBenchmarkDist i, h1] at hi; norm_num at hi
    · rw [← finThreeTupleEquiv.symm_apply_apply X] at h2 ⊢
      change hammingNorm ![X 0, X 1, X 2] = 2 at h2
      change cubePayoff₁ subcubeBenchmarkDist ![X 0, X 1, X 2] 0 ≤ 1 / 2
      generalize X 0 = a at h2 ⊢; generalize X 1 = b at h2 ⊢; generalize X 2 = c at h2 ⊢
      rcases subcubeBenchmarkDist_vals with ⟨h0, h1', h2', h3, h4, h5, h6, h7⟩
      rcases hammingNorm_finThree_vals with ⟨hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7⟩
      rw [cubePayoff₁_def, cubeVoronoiCell_def, cubeVoronoiTie_def, Finset.sum_filter,
        Finset.sum_filter, sum_finThree_finTwo, sum_finThree_finTwo]
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first | (exfalso; revert h2; decide) |
          (simp [h0, h1', h2', h3, h4, h5, h6, h7, hn1, hn2, hn4, hn7, hammingDist_finThree];
            norm_num)
  · have h3 : hammingNorm X = 3 := by omega
    by_contra hgt; push Not at hgt
    have hbound : ∀ I : Finset (Fin 3), I.card = 2 →
        subcubeWeight subcubeBenchmarkDist I 1 ≥ subcubeThreshold 3 2 1 := fun I hI ↦ by
      rw [subcubeWeight_subcubeBenchmarkDist hI, subcubeThreshold_three_two_one]; norm_num
    exact not_cubePayoff₁_gt_half_of_subcubeWeight_ge_odd isProbDist_subcubeBenchmarkDist
      ⟨1, rfl⟩ (by decide) (by decide) (by decide) hbound ⟨X, h3, hgt⟩

end BenchmarkExamples

section SourceErrataCounterexamples

/-- Counterexample to the weaker even-dimension bound $w_i^0 \ge \frac{3}{4} - \frac{1}{2d}$:
on $Q_4$ ($d = 4$, even), there exists a probability distribution with
$w_i^0 = \frac{5}{8} = \frac{3}{4} - \frac{1}{2 \cdot 4}$ for every coordinate $i$ that admits
no pure equilibrium. -/
theorem counterexample_even_two_mul_dim_bound :
    ∃ μ : (Fin 4 → Fin 2) → ℝ, ProbabilityTheory.IsProbDist μ ∧
      (∀ i : Fin 4, marginalZeroWeight μ i = 3 / 4 - 1 / (2 * (4 : ℝ))) ∧
      ¬ ∃ A B, IsCubeEquilibrium μ A B := by
  rw [show (3 / 4 - 1 / (2 * (4 : ℝ)) : ℝ) = 5 / 8 by norm_num]
  exact exists_not_isCubeEquilibrium_even (d := 4) (c := 5 / 8) ⟨2, rfl⟩ (by decide)
    (by norm_num) (by norm_num)

private def finFourTupleEquiv : (Fin 4 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 where
  toFun X := (X 0, X 1, X 2, X 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv X := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private lemma sum_finFour_finTwo (f : (Fin 4 → Fin 2) → ℝ) :
    ∑ X : Fin 4 → Fin 2, f X =
      ((f ![0, 0, 0, 0] + f ![0, 0, 0, 1]) + (f ![0, 0, 1, 0] + f ![0, 0, 1, 1])) +
      ((f ![0, 1, 0, 0] + f ![0, 1, 0, 1]) + (f ![0, 1, 1, 0] + f ![0, 1, 1, 1])) +
      (((f ![1, 0, 0, 0] + f ![1, 0, 0, 1]) + (f ![1, 0, 1, 0] + f ![1, 0, 1, 1])) +
      ((f ![1, 1, 0, 0] + f ![1, 1, 0, 1]) + (f ![1, 1, 1, 0] + f ![1, 1, 1, 1]))) := by
  rw [← Equiv.sum_comp finFourTupleEquiv.symm]
  simp only [finFourTupleEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Symmetric probability distribution on $Q_4$ placing weight `1 / 10` at `0`, `1 / 8` at each
of the six weight-`2` vertices, and `3 / 80` at each of the four weight-`3` vertices. -/
noncomputable def evenSubcubeCounterexampleDist (X : Fin 4 → Fin 2) : ℝ :=
  if hammingNorm X = 0 then 1 / 10
  else if hammingNorm X = 2 then 1 / 8
  else if hammingNorm X = 3 then 3 / 80
  else 0

/-- Definitional expansion of `evenSubcubeCounterexampleDist`. -/
theorem evenSubcubeCounterexampleDist_def (X : Fin 4 → Fin 2) :
    evenSubcubeCounterexampleDist X =
      if hammingNorm X = 0 then 1 / 10
      else if hammingNorm X = 2 then 1 / 8
      else if hammingNorm X = 3 then 3 / 80
      else 0 := rfl

private lemma hammingNorm_finFour_eq (X : Fin 4 → Fin 2) :
    hammingNorm X = (if X 0 ≠ 0 then 1 else 0) + (if X 1 ≠ 0 then 1 else 0) +
      (if X 2 ≠ 0 then 1 else 0) + (if X 3 ≠ 0 then 1 else 0) := by
  rw [hammingNorm, Finset.card_filter, Fin.sum_univ_four]

/-- Counterexample at the even-`k`, `2 * m = t` boundary ($d = 4, k = 4, t = 2, m = 1$):
`evenSubcubeCounterexampleDist` is a probability distribution on $Q_4$ with strict majority zero
weights $w_i^0 = \frac{41}{80} > \frac{1}{2}$ for all $i$ and
$w_I^1 = \frac{4}{5} \ge \frac{3}{4} = \mathrm{subcubeThreshold}\ 4\ 2\ 1$ for every $2$-element
subset $I$, yet $|\mathbf{1}| = 4$ and $P_1(\mathbf{1}, \mathbf{0}) = \frac{21}{40} > \frac{1}{2}$
(so no equilibrium exists). -/
theorem counterexample_subcubeWeight_boundary_even :
    ProbabilityTheory.IsProbDist evenSubcubeCounterexampleDist ∧
      (∀ i : Fin 4, marginalZeroWeight evenSubcubeCounterexampleDist i = 41 / 80) ∧
      (∀ I : Finset (Fin 4), I.card = 2 →
        subcubeWeight evenSubcubeCounterexampleDist I 1 = 4 / 5 ∧
          subcubeWeight evenSubcubeCounterexampleDist I 1 ≥ subcubeThreshold 4 2 1) ∧
      hammingNorm (cubeOne 4) = 4 ∧
      cubePayoff₁ evenSubcubeCounterexampleDist (cubeOne 4) 0 = 21 / 40 ∧
      1 / 2 < cubePayoff₁ evenSubcubeCounterexampleDist (cubeOne 4) 0 ∧
      ¬ ∃ A B, IsCubeEquilibrium evenSubcubeCounterexampleDist A B := by
  have hprob : ProbabilityTheory.IsProbDist evenSubcubeCounterexampleDist := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun X ↦ by rw [evenSubcubeCounterexampleDist_def]; split_ifs <;> norm_num, ?_⟩
    rw [sum_finFour_finTwo]
    simp only [evenSubcubeCounterexampleDist_def, hammingNorm_finFour_eq]; norm_num
  have hmarg : ∀ i : Fin 4, marginalZeroWeight evenSubcubeCounterexampleDist i = 41 / 80 := by
    intro i; rw [marginalZeroWeight_def, Finset.sum_filter, sum_finFour_finTwo]
    fin_cases i <;>
      (simp only [evenSubcubeCounterexampleDist_def, hammingNorm_finFour_eq]; norm_num)
  have hthresh : subcubeThreshold 4 2 1 = 3 / 4 := by
    rw [subcubeThreshold_def]; norm_num [Finset.sum_range_succ, Nat.choose]
  have hsub : ∀ I : Finset (Fin 4), I.card = 2 →
      subcubeWeight evenSubcubeCounterexampleDist I 1 = 4 / 5 ∧
        subcubeWeight evenSubcubeCounterexampleDist I 1 ≥ subcubeThreshold 4 2 1 := by
    have eval_pair : ∀ (a b : Fin 4), a ≠ b →
        subcubeWeight evenSubcubeCounterexampleDist {a, b} 1 = 4 / 5 := fun a b hab ↦ by
      have hcard_pair : ∀ X : Fin 4 → Fin 2,
          (({a, b} : Finset (Fin 4)).filter fun i ↦ X i = 1).card =
            (if X a = 1 then 1 else 0) + (if X b = 1 then 1 else 0) := fun X ↦ by
        rw [Finset.card_filter, Finset.sum_pair hab]
      rw [subcubeWeight_def, Finset.sum_filter, sum_finFour_finTwo]
      simp only [hcard_pair, evenSubcubeCounterexampleDist_def, hammingNorm_finFour_eq]
      fin_cases a <;> fin_cases b <;> first | contradiction | norm_num
    have hpow : ∀ I ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
        subcubeWeight evenSubcubeCounterexampleDist I 1 = 4 / 5 := by
      have hp : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
          {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
      rw [hp]; intro I hI
      simp only [Finset.mem_insert, Finset.mem_singleton] at hI
      rcases hI with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [eval_pair 0 1 (by decide), eval_pair 0 2 (by decide), eval_pair 0 3 (by decide),
        eval_pair 1 2 (by decide), eval_pair 1 3 (by decide), eval_pair 2 3 (by decide)]
    intro I hI
    have hw := hpow I (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩)
    exact ⟨hw, by rw [hw, hthresh]; norm_num⟩
  have hpay : cubePayoff₁ evenSubcubeCounterexampleDist (cubeOne 4) 0 = 21 / 40 := by
    have hd1 : ∀ X : Fin 4 → Fin 2,
        hammingDist X (cubeOne 4) = 4 - hammingNorm X := fun X ↦ by
      rw [← cubeCompl_zero 4, hammingDist_cubeCompl_right, hammingDist_zero_right]
    rw [cubePayoff₁_def, cubeVoronoiCell_def, cubeVoronoiTie_def, Finset.sum_filter,
      Finset.sum_filter, sum_finFour_finTwo, sum_finFour_finTwo]
    simp only [hd1, hammingDist_zero_right, evenSubcubeCounterexampleDist_def,
      hammingNorm_finFour_eq]
    norm_num
  have hno : ¬ ∃ A B, IsCubeEquilibrium evenSubcubeCounterexampleDist A B := by
    rw [exists_isCubeEquilibrium_iff_zero hprob (fun i ↦ by rw [hmarg i]; norm_num),
      isCubeEquilibrium_zero_iff_forall_le hprob]; push Not
    exact ⟨cubeOne 4, by rw [hpay]; norm_num⟩
  exact ⟨hprob, hmarg, hsub, hammingNorm_cubeOne 4, hpay, by rw [hpay]; norm_num, hno⟩

/-- Literal $X_4 = 0$ subcube distribution on $Q_4$ from the even-dimension construction,
placing mass `1 / 2 - ε` at `0` and `(1 / 2 + ε) / 3` at the three weight-`2` vertices with
`X 3 = 0`. -/
noncomputable def literalEvenNonEquilibDist (ε : ℝ) (X : Fin 4 → Fin 2) : ℝ :=
  if X = 0 then 1 / 2 - ε
  else if X 3 = 0 ∧ hammingNorm X = 2 then (1 / 2 + ε) / 3
  else 0

/-- For `0 < ε < 1 / 2`, `literalEvenNonEquilibDist ε` is a probability distribution on $Q_4$,
but its final marginal zero weight equals `1` whereas its first marginal zero weight equals
`2 / 3 - (2 / 3) * ε < 2 / 3`, so its coordinate marginals are not all equal. -/
theorem counterexample_literal_evenNonEquilib_marginals {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ProbabilityTheory.IsProbDist (literalEvenNonEquilibDist ε) ∧
      marginalZeroWeight (literalEvenNonEquilibDist ε) 3 = 1 ∧
      marginalZeroWeight (literalEvenNonEquilibDist ε) 0 = 2 / 3 - (2 / 3) * ε ∧
      marginalZeroWeight (literalEvenNonEquilibDist ε) 0 ≠
        marginalZeroWeight (literalEvenNonEquilibDist ε) 3 := by
  have h0_eq : (0 : Fin 4 → Fin 2) = ![0, 0, 0, 0] := by decide
  have hprob : ProbabilityTheory.IsProbDist (literalEvenNonEquilibDist ε) := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun X ↦ by dsimp [literalEvenNonEquilibDist]; split_ifs <;> linarith, ?_⟩
    rw [sum_finFour_finTwo]
    simp only [literalEvenNonEquilibDist, h0_eq.symm, hammingNorm_finFour_eq]
    have hne :
        (![0, 0, 0, 1] : Fin 4 → Fin 2) ≠ 0 ∧ (![0, 0, 1, 0] : Fin 4 → Fin 2) ≠ 0 ∧
        (![0, 0, 1, 1] : Fin 4 → Fin 2) ≠ 0 ∧ (![0, 1, 0, 0] : Fin 4 → Fin 2) ≠ 0 ∧
        (![0, 1, 0, 1] : Fin 4 → Fin 2) ≠ 0 ∧ (![0, 1, 1, 0] : Fin 4 → Fin 2) ≠ 0 ∧
        (![0, 1, 1, 1] : Fin 4 → Fin 2) ≠ 0 ∧ (![1, 0, 0, 0] : Fin 4 → Fin 2) ≠ 0 ∧
        (![1, 0, 0, 1] : Fin 4 → Fin 2) ≠ 0 ∧ (![1, 0, 1, 0] : Fin 4 → Fin 2) ≠ 0 ∧
        (![1, 0, 1, 1] : Fin 4 → Fin 2) ≠ 0 ∧ (![1, 1, 0, 0] : Fin 4 → Fin 2) ≠ 0 ∧
        (![1, 1, 0, 1] : Fin 4 → Fin 2) ≠ 0 ∧ (![1, 1, 1, 0] : Fin 4 → Fin 2) ≠ 0 ∧
        (![1, 1, 1, 1] : Fin 4 → Fin 2) ≠ 0 := by decide
    rcases hne with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]; ring
  have hm3 : marginalZeroWeight (literalEvenNonEquilibDist ε) 3 = 1 := by
    have hsub : ∀ X : Fin 4 → Fin 2, X 3 ≠ 0 → literalEvenNonEquilibDist ε X = 0 := fun X hX3 ↦ by
      have hX0 : X ≠ 0 := fun h0 ↦ hX3 (by rw [h0]; rfl)
      simp [literalEvenNonEquilibDist, hX0, hX3]
    have htot := marginalZeroWeight_add_filter_eq_one (literalEvenNonEquilibDist ε) 3
    have hzero_one : ∑ X ∈ Finset.univ.filter (fun X : Fin 4 → Fin 2 ↦ X 3 = 1),
        literalEvenNonEquilibDist ε X = 0 :=
      Finset.sum_eq_zero fun X hX ↦ hsub X (by rw [(Finset.mem_filter.mp hX).2]; decide)
    rw [hzero_one, add_zero, hprob.sum_eq_one] at htot; exact htot
  have hm0 : marginalZeroWeight (literalEvenNonEquilibDist ε) 0 = 2 / 3 - (2 / 3) * ε := by
    rw [marginalZeroWeight_def, Finset.sum_filter, sum_finFour_finTwo]
    have hne :
        (![0, 0, 0, 1] : Fin 4 → Fin 2) ≠ 0 ∧ (![0, 0, 1, 0] : Fin 4 → Fin 2) ≠ 0 ∧
        (![0, 0, 1, 1] : Fin 4 → Fin 2) ≠ 0 ∧ (![0, 1, 0, 0] : Fin 4 → Fin 2) ≠ 0 ∧
        (![0, 1, 0, 1] : Fin 4 → Fin 2) ≠ 0 ∧ (![0, 1, 1, 0] : Fin 4 → Fin 2) ≠ 0 ∧
        (![0, 1, 1, 1] : Fin 4 → Fin 2) ≠ 0 := by decide
    rcases hne with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    simp [literalEvenNonEquilibDist, show (![0, 0, 0, 0] : Fin 4 → Fin 2) = 0 from h0_eq.symm,
      h1, h2, h3, h4, h5, h6, h7, hammingNorm_finFour_eq]; ring
  exact ⟨hprob, hm3, hm0, by rw [hm0, hm3]; linarith⟩

/-- For `1 ≤ d`, the unnormalized even-parity weight assigning `2⁻¹ ^ (d + 1)` to vertices of even
Hamming weight and `0` to vertices of odd Hamming weight sums to `1 / 4` rather than `1`. -/
theorem sum_literalParityEvenWeight_eq_one_fourth {d : ℕ} (hd : 1 ≤ d) :
    (∑ X : Fin d → Fin 2, if Even (hammingNorm X) then (2 : ℝ)⁻¹ ^ (d + 1) else 0) = 1 / 4 := by
  have hterm : ∀ X : Fin d → Fin 2,
      (if Even (hammingNorm X) then (2 : ℝ)⁻¹ ^ (d + 1) else 0) =
        (1 / 4 : ℝ) * parityEvenDist d X := fun X ↦ by
    rw [parityEvenDist_apply]; split_ifs with hX
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
      simp only [Nat.add_sub_cancel]; rw [pow_add]; ring
    · ring
  simp_rw [hterm, ← Finset.mul_sum, (isProbDist_parityEvenDist d).sum_eq_one, mul_one]

/-- On $Q_5$ ($d = 5$, odd), `parityEvenDist 5` is a balanced probability distribution
(`w_i^0 = 1 / 2` for all `i`), `(0, 0)` (even parity) is an equilibrium, and
`(![1, 0, 0, 0, 0], ![1, 0, 0, 0, 0])` (odd parity) is not an equilibrium. -/
theorem counterexample_parityEvenDist_dim_five :
    ProbabilityTheory.IsProbDist (parityEvenDist 5) ∧
      (∀ i : Fin 5, marginalZeroWeight (parityEvenDist 5) i = 1 / 2) ∧
      Even (hammingNorm (0 : Fin 5 → Fin 2)) ∧
      IsCubeEquilibrium (parityEvenDist 5) 0 0 ∧
      Odd (hammingNorm (![1, 0, 0, 0, 0] : Fin 5 → Fin 2)) ∧
      ¬ IsCubeEquilibrium (parityEvenDist 5) ![1, 0, 0, 0, 0] ![1, 0, 0, 0, 0] := by
  refine ⟨isProbDist_parityEvenDist 5, fun i ↦ marginalZeroWeight_parityEvenDist (by decide) i,
    by simp, ?_, by decide, ?_⟩
  · rw [isCubeEquilibrium_parityEvenDist_iff_mod_four_eq_one (d := 5) rfl]; simp
  · rw [isCubeEquilibrium_parityEvenDist_iff_mod_four_eq_one (d := 5) rfl]; decide

end SourceErrataCounterexamples

end Papers.arxiv_2406_18466
