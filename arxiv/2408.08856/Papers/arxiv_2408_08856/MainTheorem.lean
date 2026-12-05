module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, Joseph Cooper, Kareem Jaber,
   Raul Marquez, Steven J. Miller, "Variants of Conway Checkers and k-nacci Jumping",
   arXiv:2408.08856, https://arxiv.org/abs/2408.08856. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08856.Defs
public import Papers.arxiv_2408_08856.DensityAndEriksson
public import Papers.arxiv_2408_08856.Knacci
public import Papers.arxiv_2408_08856.OneDim
public import Papers.arxiv_2408_08856.Pagoda
public import Papers.arxiv_2408_08856.Projection

/-!
# Main Theorems: Asymptotic Density, Eriksson–Lindström Bound, and Theorem 1.1

This module completes the formalization of Bruda, Cooper, Jaber, Marquez, and Miller,
*Variants of Conway Checkers and $k$-nacci Jumping* (`arXiv:2408.08856`), assembling the final
theorems under standard Lean axioms:

* `upperRowBound`: the theoretical row upper bound
  $\left\lfloor \log_{\phi_k} m + \log_{\phi_k} \frac{(\phi_k + 1)^{d-1}}{(\phi_k - 1)^d}
  \right\rfloor + 1$ for the Conway $(m, k, d)$-game.
* `hasAsymptoticDensity_zero_exceptions` and `lowerAsymptoticDensity_zero_exceptions`:
  Theorem 4.6, proving that the set of $m > 1$ for which the upper bound is not attained has
  asymptotic density $0$ (and hence lower asymptotic density $0$), and that the upper bound is
  attained for a set of asymptotic density $1$ (`hasAsymptoticDensity_one_upperBound_attained`).
* `rowAttainable_one_two_lower`, `maxRowAttainable_one_two_eq`, and `conway_maxRowAttainable`:
  the Eriksson–Lindström $(1, 2, d)$ exact row theorem $n_M = 3 d - 2$ for all $d \ge 1$
  (including Conway's classical $n_M = 4$ in $\mathbb{Z}^2$).
* `main_theorem_general`, `main_theorem_two`, and `main_theorem`: Theorem 1.1, Equations (1.1)
  and (1.2),
  together with their almost-all attainability assertions.
-/

public section

namespace Papers.arxiv_2408_08856

open Filter Topology
open scoped symmDiff

/-! ### 1. Theorem 4.6: Almost-All Attainability of the Upper Bound -/

/-- The theoretical row upper bound in the Conway $(m, k, d)$-game:
$\left\lfloor \log_{\phi_k} m + \log_{\phi_k}\frac{(\phi_k + 1)^{d-1}}{(\phi_k - 1)^d}
\right\rfloor + 1$. -/
noncomputable def upperRowBound (m k d : ℕ) : ℤ :=
  ⌊Real.logb (knacciConstant k) (m : ℝ) +
    Real.logb (knacciConstant k)
      ((knacciConstant k + 1) ^ (d - 1) / (knacciConstant k - 1) ^ d)⌋ + 1

theorem upperRowBound_def (m k d : ℕ) :
    upperRowBound m k d =
      ⌊Real.logb (knacciConstant k) (m : ℝ) +
        Real.logb (knacciConstant k)
          ((knacciConstant k + 1) ^ (d - 1) / (knacciConstant k - 1) ^ d)⌋ + 1 := by
  rfl

/-- For $k = 2$, the theoretical upper bound simplifies to
$\lfloor \log_\varphi m \rfloor + 3 d - 1$. -/
theorem upperRowBound_two {m d : ℕ} (hd : 0 < d) :
    upperRowBound m 2 d = ⌊Real.logb Real.goldenRatio (m : ℝ)⌋ + 3 * (d : ℤ) - 1 := by
  rw [upperRowBound_def, knacciConstant_two, logb_goldenRatio_dimFactor hd]
  have hcast : ((3 * (d : ℤ) - 2 : ℤ) : ℝ) = (3 * (d : ℤ) - 2 : ℝ) := by push_cast; ring
  rw [← hcast, Int.floor_add_intCast]
  omega

private lemma hasAsymptoticDensity_zero_of_subset {S T : Set ℕ} (hsub : S ⊆ T)
    (hT : ProbabilityTheory.HasAsymptoticDensity T 0) :
    ProbabilityTheory.HasAsymptoticDensity S 0 := by
  rw [ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_Iic_div] at hT ⊢
  refine squeeze_zero (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun N => ?_) hT
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  have hfin : (Set.Iic N ∩ T).Finite := (Set.finite_Iic N).subset Set.inter_subset_left
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_right (Set.Iic N) hsub) hfin

private lemma tendsto_projLogError_bound (k : ℕ) :
    Tendsto
      (fun m : ℕ => if 2 ≤ m then -Real.logb (knacciConstant k) (1 - (knacciConstant k - 1) / m)
        else 1)
      atTop (𝓝 0) := by
  set φ := knacciConstant k
  have hdiv : Tendsto (fun m : ℕ => (φ - 1) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun m : ℕ => 1 - (φ - 1) / (m : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hdiv
  rw [sub_zero] at hsub
  have hlog : ContinuousAt (fun x : ℝ => -Real.logb φ x) 1 := by
    refine ContinuousAt.neg ?_
    change ContinuousAt (fun x : ℝ => Real.log x / Real.log φ) 1
    exact (Real.continuousAt_log one_ne_zero).div_const _
  have hlim : Tendsto (fun m : ℕ => -Real.logb φ (1 - (φ - 1) / (m : ℝ))) atTop (𝓝 0) := by
    have h := hlog.tendsto.comp hsub
    simpa [Function.comp_def, Real.logb_one] using h
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  simp [hm]

/-- **Theorem 4.6 (asymptotic density 0)**: For any $k \ge 2$ and $d \ge 1$, the set of $m > 1$ for
which the theoretical upper bound `upperRowBound m k d` is not attained in the Conway
$(m, k, d)$-game has asymptotic density $0$. -/
theorem hasAsymptoticDensity_zero_exceptions {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    ProbabilityTheory.HasAsymptoticDensity
      {m : ℕ | 1 < m ∧ maxRowAttainable m k d ≠ upperRowBound m k d} 0 := by
  set φ := knacciConstant k
  set A : ℝ := (φ + 1) ^ (d - 1) / (φ - 1) ^ d
  set E : ℕ → ℝ := fun m => if 2 ≤ m then -Real.logb φ (1 - (φ - 1) / (m : ℝ)) else 1
  have hφ_gt1 : 1 < φ := one_lt_knacciConstant hk
  have hφ_pos : 0 < φ := knacciConstant_pos hk
  have hA_pos : 0 < A := by
    have hsub : 0 < φ - 1 := sub_pos.mpr hφ_gt1
    exact div_pos (pow_pos (by linarith) _) (pow_pos hsub _)
  have hT : ProbabilityTheory.HasAsymptoticDensity
      {m : ℕ | 0 < m ∧ Int.fract (Real.logb φ (A * (m : ℝ))) < E m} 0 :=
    hasAsymptoticDensity_zero_fract_logb_lt hφ_gt1 hA_pos (tendsto_projLogError_bound k)
  refine hasAsymptoticDensity_zero_of_subset ?_ hT
  rintro m ⟨hm, hne⟩
  refine ⟨by omega, ?_⟩
  set X : ℝ := Real.logb φ (m : ℝ) + Real.logb φ A
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_eq : Real.logb φ (A * (m : ℝ)) = X := by
    rw [Real.logb_mul (ne_of_gt hA_pos) (ne_of_gt hm_pos), add_comm]
  rw [hX_eq]
  by_contra hnot
  push Not at hnot
  set ε : ℕ → ℝ := fun i => projStepEps m k (d - 2 - i)
  have hε : ∀ i < d - 1, 0 < ε i ∧ ε i < 2 := fun i _ => projStepEps_mem_Ioo (by omega) hk
  have he_nonneg : 0 ≤ projLogError k d m ε := projLogError_nonneg hd hm hk hε
  have he_le : projLogError k d m ε ≤ E m := by
    dsimp only [E]
    have hm2 : 2 ≤ m := by omega
    rw [ite_eq_left_iff.mpr (fun h => False.elim (h hm2))]
    exact projLogError_le_bound hd hm hk hε
  have hfl_eq : ⌊X - projLogError k d m ε⌋ = ⌊X⌋ := by
    rw [Int.floor_eq_iff]
    have hfr : Int.fract X = X - (⌊X⌋ : ℝ) := rfl
    have hlt : X < (⌊X⌋ : ℝ) + 1 := Int.lt_floor_add_one X
    constructor <;> linarith
  have hlo : ⌊X - projLogError k d m ε⌋ + 1 ≤ maxRowAttainable m k d :=
    maxRowAttainable_ge_sub_projLogError hd hm hk
  have hhi : maxRowAttainable m k d ≤ ⌊X⌋ + 1 :=
    maxRowAttainable_le_upperBound (by omega) hk hd
  rw [hfl_eq] at hlo
  have heq : maxRowAttainable m k d = upperRowBound m k d := by
    rw [upperRowBound_def]
    exact le_antisymm hhi hlo
  exact hne heq

/-- **Theorem 4.6 (lower asymptotic density 0)**: The set of exceptions $m > 1$ where the
theoretical upper bound is unreachable has lower asymptotic density $0$. -/
theorem lowerAsymptoticDensity_zero_exceptions {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    ProbabilityTheory.lowerAsymptoticDensity
      {m : ℕ | 1 < m ∧ maxRowAttainable m k d ≠ upperRowBound m k d} = 0 :=
  (hasAsymptoticDensity_zero_exceptions hk hd).lowerAsymptoticDensity_eq

/-- **Theorem 4.6 (almost-all attainability)**: The set of $m > 1$ for which the Conway
$(m, k, d)$-game attains the theoretical upper bound `upperRowBound m k d` has asymptotic
density $1$. -/
theorem hasAsymptoticDensity_one_upperBound_attained {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    ProbabilityTheory.HasAsymptoticDensity
      {m : ℕ | 1 < m ∧ maxRowAttainable m k d = upperRowBound m k d} 1 := by
  set S : Set ℕ := {m : ℕ | 1 < m ∧ maxRowAttainable m k d ≠ upperRowBound m k d}
  set G : Set ℕ := {m : ℕ | 1 < m ∧ maxRowAttainable m k d = upperRowBound m k d}
  have hS0 : ProbabilityTheory.HasAsymptoticDensity S 0 :=
    hasAsymptoticDensity_zero_exceptions hk hd
  have hSc : ProbabilityTheory.HasAsymptoticDensity Sᶜ 1 := by
    rw [ProbabilityTheory.hasAsymptoticDensity_one_iff_lower_eq_one,
      ProbabilityTheory.lowerAsymptoticDensity_compl_eq_one_sub_upperNaturalDensity,
      hS0.upperNaturalDensity_eq, sub_zero]
  have hfin : (Sᶜ ∆ G).Finite := by
    refine (Set.finite_Iic 1).subset ?_
    intro m hm
    rw [Set.mem_symmDiff] at hm
    simp only [Set.mem_Iic]
    by_contra hgt
    have hm1 : 1 < m := by omega
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S, G] at h1 h2
      exact h2 ⟨hm1, Classical.byContradiction fun hne => h1 ⟨hm1, hne⟩⟩
    · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S, G, not_not] at h1 h2
      exact h2.2 h1.2
  exact hSc.congr_symmDiff hfin

/-! ### 2. Eriksson–Lindström $(1, 2, d)$ Exact Row Theorem -/

private lemma goldenRatio_cube_eq_div :
    (Real.goldenRatio + 1) / (Real.goldenRatio - 1) = Real.goldenRatio ^ 3 := by
  set φ := Real.goldenRatio
  have hsub_ne : φ - 1 ≠ 0 := ne_of_gt (sub_pos.mpr Real.one_lt_goldenRatio)
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  rw [div_eq_iff hsub_ne]
  calc φ + 1 = φ ^ 2 := hsq.symm
    _ = φ ^ 2 * (φ ^ 2 - φ) := by rw [hsq]; ring
    _ = φ ^ 3 * (φ - 1) := by ring

private lemma projectedCheckers_one_two_one :
    projectedCheckers 1 2 1 = 3 := by
  rw [projectedCheckers_succ, projectedCheckers_zero, knacciConstant_two]
  have hinv : (1 : ℝ) / (Real.goldenRatio - 1) = Real.goldenRatio := by
    have hsub_ne : Real.goldenRatio - 1 ≠ 0 := ne_of_gt (sub_pos.mpr Real.one_lt_goldenRatio)
    rw [div_eq_iff hsub_ne]
    linear_combination -Real.goldenRatio_sq
  have hfl : ⌊(1 : ℝ) / (Real.goldenRatio - 1)⌋₊ = 1 := by
    rw [hinv]
    refine Nat.floor_eq_iff (le_of_lt Real.goldenRatio_pos) |>.mpr ⟨?_, ?_⟩
    · norm_num; exact le_of_lt Real.one_lt_goldenRatio
    · norm_num
      rw [Real.goldenRatio]
      have hsq : Real.sqrt 5 < 3 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      linarith
  simpa using congrArg (fun t => 1 + 2 * t) hfl

private lemma goldenRatio_pow_five_lt :
    Real.goldenRatio ^ 5 < 14 - Real.goldenRatio := by
  set φ := Real.goldenRatio
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have h3 : φ ^ 3 = 2 * φ + 1 := by
    calc φ ^ 3 = φ * φ ^ 2 := by ring
      _ = φ * (φ + 1) := by rw [hsq]
      _ = φ ^ 2 + φ := by ring
      _ = 2 * φ + 1 := by rw [hsq]; ring
  have h4 : φ ^ 4 = 3 * φ + 2 := by
    calc φ ^ 4 = φ * φ ^ 3 := by ring
      _ = φ * (2 * φ + 1) := by rw [h3]
      _ = 2 * φ ^ 2 + φ := by ring
      _ = 3 * φ + 2 := by rw [hsq]; ring
  have h5 : φ ^ 5 = 5 * φ + 3 := by
    calc φ ^ 5 = φ * φ ^ 4 := by ring
      _ = φ * (3 * φ + 2) := by rw [h4]
      _ = 3 * φ ^ 2 + 2 * φ := by ring
      _ = 5 * φ + 3 := by rw [hsq]; ring
  rw [h5]
  have hsqrt : Real.sqrt 5 < 8 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hφ_lt : φ < 11 / 6 := by
    rw [show φ = (1 + Real.sqrt 5) / 2 from rfl]
    linarith
  linarith

private lemma goldenRatio_pow_lt_projected_thirteen {d : ℕ} (hd3 : 3 ≤ d) :
    knacciConstant 2 ^ (3 * d - 2 - 1) <
      (projectedCheckers 13 2 (d - 3) : ℝ) / (knacciConstant 2 - 1) := by
  rw [knacciConstant_two]
  set φ := Real.goldenRatio
  have hφ_gt1 : 1 < φ := Real.one_lt_goldenRatio
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hsub_pos : 0 < φ - 1 := sub_pos.mpr hφ_gt1
  have hφ_inv : φ - 1 = φ⁻¹ :=
    eq_inv_of_mul_eq_one_right (by linear_combination Real.goldenRatio_sq)
  have hdiv_eq : (projectedCheckers 13 2 (d - 3) : ℝ) / (φ - 1) =
      (projectedCheckers 13 2 (d - 3) : ℝ) * φ := by
    rw [hφ_inv, div_inv_eq_mul]
  rw [hdiv_eq]
  have hexp : φ ^ (3 * d - 2 - 1) = φ ^ (3 * (d - 3)) * φ ^ 5 * φ := by
    rw [← pow_add, ← pow_succ]
    congr 1
    omega
  rw [hexp]
  refine mul_lt_mul_of_pos_right ?_ hφ_pos
  have hproj := projectedCheckers_eq_sub_projErrorSum (m := 13) (by decide : 2 ≤ 2) (d - 3)
  rw [knacciConstant_two, goldenRatio_cube_eq_div, ← pow_mul] at hproj
  set ε : ℕ → ℝ := fun i => projStepEps 13 2 (d - 3 - 1 - i)
  have hε : ∀ i < d - 3, ε i ≤ 2 := fun i _ =>
    le_of_lt (projStepEps_mem_Ioo (by decide : 1 ≤ 13) (by decide : 2 ≤ 2)).2
  have herr_le := projErrorSum_le (n := d - 3) (by decide : 2 ≤ 2) hε
  rw [knacciConstant_two, goldenRatio_cube_eq_div, ← pow_mul] at herr_le
  have hpow_pos : 0 < φ ^ (3 * (d - 3)) := pow_pos hφ_pos _
  have h5_lt : φ ^ 5 < 14 - φ := goldenRatio_pow_five_lt
  have hm_gt : φ ^ (3 * (d - 3)) * (14 - φ) < (projectedCheckers 13 2 (d - 3) : ℝ) := by
    rw [hproj]
    have hmul : φ ^ (3 * (d - 3)) * (14 - φ) =
        φ ^ (3 * (d - 3)) * 13 - (φ - 1) * φ ^ (3 * (d - 3)) := by ring
    have h1 : (φ - 1) * (φ ^ (3 * (d - 3)) - 1) < (φ - 1) * φ ^ (3 * (d - 3)) := by nlinarith
    have hcast13 : ((13 : ℕ) : ℝ) = 13 := by norm_num
    rw [hcast13]
    linarith
  exact lt_trans (mul_lt_mul_of_pos_left h5_lt hpow_pos) hm_gt

private lemma rowAttainable_from_axis_pow_lt {d m k n : ℕ} (hd : 0 < d) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hlt : knacciConstant k ^ (n - 1) < (m : ℝ) / (knacciConstant k - 1))
    (haxis : ∀ L : ℕ, ∃ B : Board d, Reachable k (initialBoard 1 d) B ∧
      ∀ z : ℤ, -(L : ℤ) ≤ z → z ≤ 0 → m ≤ B (Pi.single ⟨0, hd⟩ z)) :
    RowAttainable 1 k d (n : ℤ) := by
  obtain ⟨L, hL⟩ := exists_segment_reach_row_of_pow_lt hk hn hlt
  obtain ⟨B₁, hreach1, hB₁⟩ := haxis L
  have hax : ∀ z : ℤ, axialPoint (0 : Fin d → ℤ) ⟨0, hd⟩ 1 z = Pi.single ⟨0, hd⟩ z := by
    intro z
    ext i
    by_cases hi : i = ⟨0, hd⟩
    · subst hi; simp
    · simp [axialPoint_apply_of_ne _ hi, Pi.single_eq_of_ne hi]
  obtain ⟨B1_seg, hreach_seg, hgoal_seg⟩ :=
    hL (fun u => B₁ (axialPoint (0 : Fin d → ℤ) ⟨0, hd⟩ 1 (u 0))) fun z hlo hhi => by
      rw [hax z]
      exact hB₁ z hlo hhi
  obtain ⟨B₂, hreach2, hline2, _⟩ :=
    lift_reachableOnSegment (0 : Fin d → ℤ) ⟨0, hd⟩ (Or.inl rfl) hreach_seg
  rw [rowAttainable_iff]
  refine ⟨B₂, hreach1.trans hreach2, axialPoint (0 : Fin d → ℤ) ⟨0, hd⟩ 1 (n : ℤ), ?_, ?_⟩
  · intro h
    have hEq : (⟨0, h⟩ : Fin d) = ⟨0, hd⟩ := rfl
    rw [hEq, axialPoint_apply_same]
    simp
  · rw [hline2 (n : ℤ)]
    exact hgoal_seg

/-- **Eriksson–Lindström (1995) lower bound**: In the Conway $(1, 2, d)$-game ($d \ge 1$), row
$3 d - 2$ is always attainable in finitely many moves. -/
theorem rowAttainable_one_two_lower {d : ℕ} (hd : 0 < d) :
    RowAttainable 1 2 d (3 * (d : ℤ) - 2) := by
  by_cases hd1 : d = 1
  · subst hd1
    simpa using rowAttainable_one_one_dim (by decide : 2 ≤ 2)
  · by_cases hd2 : d = 2
    · subst hd2
      have hcast : (3 * ((2 : ℕ) : ℤ) - 2 : ℤ) = ((4 : ℕ) : ℤ) := by decide
      rw [hcast]
      have hlt : knacciConstant 2 ^ (4 - 1) < ((3 : ℕ) : ℝ) / (knacciConstant 2 - 1) := by
        rw [knacciConstant_two]
        have hsub : 0 < Real.goldenRatio - 1 := sub_pos.mpr Real.one_lt_goldenRatio
        rw [lt_div_iff₀ hsub]
        have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
        have hlt2 : Real.goldenRatio < 2 := by
          rw [← knacciConstant_two]
          exact knacciConstant_lt_two (by decide)
        have hmul : Real.goldenRatio ^ (4 - 1) * (Real.goldenRatio - 1) =
            Real.goldenRatio ^ 2 := by
          have h1 : Real.goldenRatio ^ 3 * (Real.goldenRatio - 1) =
              Real.goldenRatio ^ 2 * (Real.goldenRatio ^ 2 - Real.goldenRatio) := by ring
          rw [show (4 - 1 : ℕ) = 3 by rfl, h1, hsq]
          ring
        rw [hmul, hsq]
        norm_num
        linarith
      refine rowAttainable_from_axis_pow_lt (by decide) (by decide) (by decide) hlt fun L => ?_
      obtain ⟨B, hreach, haxis⟩ := exists_reachable_axis_projected (d := 2) (m := 1) (k := 2)
        (by decide) (by decide) (by decide) L
      rw [show (2 - 1 : ℕ) = 1 by rfl, projectedCheckers_one_two_one] at haxis
      exact ⟨B, hreach, haxis⟩
    · have hd3 : 3 ≤ d := by omega
      have hcast : (3 * (d : ℤ) - 2 : ℤ) = ((3 * d - 2 : ℕ) : ℤ) := by omega
      rw [hcast]
      refine rowAttainable_from_axis_pow_lt hd (by decide) (by omega)
        (goldenRatio_pow_lt_projected_thirteen hd3) fun L => ?_
      obtain ⟨R₀, _, hproj⟩ := exists_reachable_subspace_projected_from hd (m₀ := 13) (k := 2)
        (by decide) (by decide) (d - 2) (by omega) (by omega) L
      obtain ⟨B₁, hreach1, hB₁⟩ := exists_reachable_last_two_pile_thirteen hd3 R₀
      have hB₁_box : ∀ x : Fin d → ℤ,
          -(R₀ : ℤ) ≤ x ⟨0, hd⟩ → x ⟨0, hd⟩ ≤ 0 →
          (∀ i : Fin d, 0 < i.1 → i.1 < d - 2 → |x i| ≤ (R₀ : ℤ)) →
          (∀ i : Fin d, d - 2 ≤ i.1 → x i = 0) → 13 ≤ B₁ x := by
        intro x h0l h0u hmid hhi
        exact hB₁ x h0l h0u hmid (hhi ⟨d - 2, by omega⟩ le_rfl)
          (hhi ⟨d - 1, by omega⟩ (by dsimp; omega))
      obtain ⟨B₂, hreach2, haxis⟩ := hproj B₁ hB₁_box
      have hsub_eq : d - 2 - 1 = d - 3 := by omega
      rw [hsub_eq] at haxis
      exact ⟨B₂, hreach1.trans hreach2, haxis⟩

/-- **Eriksson–Lindström (1995) exact maximum row**: In the Conway $(1, 2, d)$-game ($d \ge 1$),
$n_M = 3 d - 2$. -/
theorem maxRowAttainable_one_two_eq {d : ℕ} (hd : 0 < d) :
    maxRowAttainable 1 2 d = 3 * (d : ℤ) - 2 := by
  apply le_antisymm
  · exact maxRowAttainable_one_two_le hd
  · exact le_maxRowAttainable (rowAttainable_one_two_lower hd) fun n hn => by
      have hle := le_maxRowAttainable hn fun _ hk =>
        rowAttainable_le_upperBound (by decide) (by decide) hd hk
      exact le_trans hle (maxRowAttainable_one_two_le hd)

/-- **Conway's classical theorem**: In the original $(1, 2, 2)$-game on $\mathbb{Z}^2$, the
maximum attainable row is $n_M = 4$. -/
theorem conway_maxRowAttainable : maxRowAttainable 1 2 2 = 4 := by
  simpa using maxRowAttainable_one_two_eq (d := 2) (by decide)

/-! ### 3. Theorem 1.1: Main Results -/

/-- **Theorem 1.1, Equation (1.1)**: In the Conway $(m, k, d)$-game with
$m > 1$, $k \ge 2$, and $d \ge 1$, the maximum attainable row $n_M$ satisfies
$$\left\lfloor \log_{\phi_k} m + \log_{\phi_k}\frac{(\phi_k + 1)^{d-1}}{(\phi_k - 1)^d}
\right\rfloor \le n_M \le \left\lfloor \log_{\phi_k} m +
\log_{\phi_k}\frac{(\phi_k + 1)^{d-1}}{(\phi_k - 1)^d} \right\rfloor + 1.$$ -/
theorem main_theorem_general {m k d : ℕ} (hm : 1 < m) (hk : 2 ≤ k) (hd : 0 < d) :
    ⌊Real.logb (knacciConstant k) (m : ℝ) +
      Real.logb (knacciConstant k)
        ((knacciConstant k + 1) ^ (d - 1) / (knacciConstant k - 1) ^ d)⌋ ≤
      maxRowAttainable m k d ∧
    maxRowAttainable m k d ≤
      ⌊Real.logb (knacciConstant k) (m : ℝ) +
        Real.logb (knacciConstant k)
          ((knacciConstant k + 1) ^ (d - 1) / (knacciConstant k - 1) ^ d)⌋ + 1 :=
  ⟨maxRowAttainable_ge_lowerBound hd hm hk, maxRowAttainable_le_upperBound (by omega) hk hd⟩

/-- **Theorem 1.1, Equation (1.2)**: When $k = 2$, for all positive
$m \in \mathbb{N}$ ($m \ge 1$) and $d \ge 1$, the maximum attainable row $n_M$ satisfies
$$\lfloor \log_\varphi m \rfloor + 3 d - 2 \le n_M \le \lfloor \log_\varphi m \rfloor + 3 d - 1.$$
-/
theorem main_theorem_two {m d : ℕ} (hm : 1 ≤ m) (hd : 0 < d) :
    ⌊Real.logb Real.goldenRatio (m : ℝ)⌋ + 3 * (d : ℤ) - 2 ≤ maxRowAttainable m 2 d ∧
    maxRowAttainable m 2 d ≤ ⌊Real.logb Real.goldenRatio (m : ℝ)⌋ + 3 * (d : ℤ) - 1 := by
  by_cases hm1 : m = 1
  · subst hm1
    have hlog1 : ⌊Real.logb Real.goldenRatio ((1 : ℕ) : ℝ)⌋ = 0 := by simp
    rw [hlog1, maxRowAttainable_one_two_eq hd]
    omega
  · have hgen := main_theorem_general (by omega : 1 < m) (by decide : 2 ≤ 2) hd
    have hfl :
        ⌊Real.logb (knacciConstant 2) (m : ℝ) +
          Real.logb (knacciConstant 2)
            ((knacciConstant 2 + 1) ^ (d - 1) / (knacciConstant 2 - 1) ^ d)⌋ =
          ⌊Real.logb Real.goldenRatio (m : ℝ)⌋ + 3 * (d : ℤ) - 2 := by
      have h := upperRowBound_two (m := m) hd
      rw [upperRowBound_def] at h
      omega
    rw [hfl] at hgen
    omega

/-- **Theorem 1.1 ($k = 2$ almost-all attainability)**: For $k = 2$ and any $d \ge 1$, the set of
positive $m$ for which the upper bound $\lfloor \log_\varphi m \rfloor + 3 d - 1$ is not attained
has asymptotic density $0$. -/
theorem hasAsymptoticDensity_zero_exceptions_two {d : ℕ} (hd : 0 < d) :
    ProbabilityTheory.HasAsymptoticDensity
      {m : ℕ | 1 ≤ m ∧
        maxRowAttainable m 2 d ≠ ⌊Real.logb Real.goldenRatio (m : ℝ)⌋ + 3 * (d : ℤ) - 1} 0 := by
  have hgen := hasAsymptoticDensity_zero_exceptions (k := 2) (by decide) hd
  have hfin : ({m : ℕ | 1 < m ∧ maxRowAttainable m 2 d ≠ upperRowBound m 2 d} ∆
      {m : ℕ | 1 ≤ m ∧
        maxRowAttainable m 2 d ≠ ⌊Real.logb Real.goldenRatio (m : ℝ)⌋ + 3 * (d : ℤ) - 1}).Finite :=
    by
    refine (Set.finite_singleton 1).subset ?_
    intro m hm
    rw [Set.mem_symmDiff] at hm
    simp only [Set.mem_singleton_iff]
    by_contra hne1
    have hup := upperRowBound_two (m := m) hd
    rcases hm with ⟨⟨hmgt, hne⟩, hnot⟩ | ⟨⟨hmge, hne⟩, hnot⟩
    · exact hnot ⟨by omega, by rwa [← hup]⟩
    · exact hnot ⟨by omega, by rwa [hup]⟩
  exact hgen.congr_symmDiff hfin

/-- **Theorem 1.1 (`\label{mainresult}`, full combined statement)**:
1. For all $k \ge 2$, $d \ge 1$, and $m > 1$, Equation (1.1) holds and the upper bound is attained
   for almost all $m$ (exception set has asymptotic density $0$).
2. For $k = 2$, all $d \ge 1$, and all $m \ge 1$, Equation (1.2) holds and the upper bound is
   attained for almost all $m$ (exception set has asymptotic density $0$). -/
theorem main_theorem {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    (∀ m : ℕ, 1 < m →
      ⌊Real.logb (knacciConstant k) (m : ℝ) +
        Real.logb (knacciConstant k)
          ((knacciConstant k + 1) ^ (d - 1) / (knacciConstant k - 1) ^ d)⌋ ≤
        maxRowAttainable m k d ∧
      maxRowAttainable m k d ≤
        ⌊Real.logb (knacciConstant k) (m : ℝ) +
          Real.logb (knacciConstant k)
            ((knacciConstant k + 1) ^ (d - 1) / (knacciConstant k - 1) ^ d)⌋ + 1) ∧
    ProbabilityTheory.HasAsymptoticDensity
      {m : ℕ | 1 < m ∧ maxRowAttainable m k d ≠ upperRowBound m k d} 0 ∧
    (∀ m : ℕ, 1 ≤ m →
      ⌊Real.logb Real.goldenRatio (m : ℝ)⌋ + 3 * (d : ℤ) - 2 ≤ maxRowAttainable m 2 d ∧
      maxRowAttainable m 2 d ≤ ⌊Real.logb Real.goldenRatio (m : ℝ)⌋ + 3 * (d : ℤ) - 1) ∧
    ProbabilityTheory.HasAsymptoticDensity
      {m : ℕ | 1 ≤ m ∧
        maxRowAttainable m 2 d ≠ ⌊Real.logb Real.goldenRatio (m : ℝ)⌋ + 3 * (d : ℤ) - 1} 0 :=
  ⟨fun _ hm => main_theorem_general hm hk hd,
   hasAsymptoticDensity_zero_exceptions hk hd,
   fun _ hm => main_theorem_two hm hd,
   hasAsymptoticDensity_zero_exceptions_two hd⟩

end Papers.arxiv_2408_08856
