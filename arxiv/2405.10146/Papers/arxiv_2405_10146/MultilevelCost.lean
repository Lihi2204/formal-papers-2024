module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Toon Ingelaere, Giovanni
   Samaey, "Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman methods",
   arXiv:2405.10146 (2024), https://arxiv.org/abs/2405.10146. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2405_10146.MultilevelRates

import Papers.arxiv_2405_10146.EstimatorVerification

/-!
# Multilevel Computational Cost Regimes, Theorem 1 Combined Statement, and $\beta = \gamma$ Erratum

Formalization of the three computational-cost regimes in Equation (18) (`ms.tex:282–288`), the
combined Theorem 1 statement, and the $\beta = \gamma$ erratum in
Equation (18) of Arne Bouillon, Toon Ingelaere, and Giovanni Samaey, *Single-ensemble multilevel
Monte Carlo for discrete ensemble Kalman methods* (`arXiv:2405.10146v2`,
`ms.tex`), proved under standard Lean axioms.

## Main declarations & source correspondence

Anchored to `ms.tex`, Section 4.2:
* **Theorem 1 Cost Regimes**:
  `mlAlgorithmCost_asymptoticLe_rpow_neg_two`, `mlAlgorithmCost_asymptoticEquiv_rpow_neg_two`,
  `mlAlgorithmCost_asymptoticLe_rpow_neg_two_gamma_div_beta`,
  `mlAlgorithmCost_asymptoticEquiv_rpow_neg_two_gamma_div_beta`,
  `mlAlgorithmCost_asymptoticLe_rpow_neg_two_mul_logb_cube`,
  `mlAlgorithmCost_asymptoticEquiv_rpow_neg_two_mul_logb_cube`,
  `mlAlgorithmCost_asymptoticLe_rpow_neg_two_add`.
* **Combined Theorem 1**: `multilevel_convergence_and_cost`,
  `multilevel_convergence_and_cost_mlSampleCount`, `multilevel_convergence_and_cost_step`,
  `multilevel_convergence_and_cost_mlSampleCount_step`.
* **Erratum 1 (`ms.tex:285`, Eq. (18))**: `mlAlgorithmCost_beta_eq_gamma_not_asymptoticEquiv` and
  `exists_ml_beta_eq_gamma_eq_one_erratum_witness`.

## Formalization Notes

* Equation (18) (`ms.tex:285`) asserts
  $\mathrm{Cost} \eqsim \varepsilon^{-(2 + \delta)}$ for any $\delta > 0$ when $\beta = \gamma$.
  While $\mathrm{Cost} \lesssim \varepsilon^{-(2 + \delta)}$ holds, the sharp rate is
  $\mathrm{Cost} \eqsim \varepsilon^{-2} (\log_2(\varepsilon^{-1}))^3$ and the lower bound fails
  for every $\delta > 0$ (`mlAlgorithmCost_beta_eq_gamma_not_asymptoticEquiv`, witnessed in
  `exists_ml_beta_eq_gamma_eq_one_erratum_witness`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2405_10146

open ProbabilityTheory

universe u

/-! ### 1. Multilevel Computational Cost Regimes and Combined Theorems -/

section MultilevelCostAndCombined

variable {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
  {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
  {cost : ℕ → ℝ} {β γ : ℝ}

private lemma cost_upper_of_isModelHierarchy (hG : IsModelHierarchy P G G_approx cost β γ) :
    ∃ c₄ > (0 : ℝ), ∀ ℓ : ℕ, cost ℓ ≤ c₄ * (2 : ℝ) ^ (γ * (ℓ : ℝ)) := by
  obtain ⟨_, _, hmod⟩ := isModelHierarchy_iff.mp hG
  have hz : MemLpGeTwo P (0 : Ω → EuclideanSpace ℝ (Fin du)) := MemLpGeTwo.zero (P := P)
  obtain ⟨d, hd, _, _, _, _, _, _, c₄, hc₄, r, hr, hbd⟩ := hmod 2 le_rfl hz
  have hb : rvLpNorm P r
      ((0 : Ω → EuclideanSpace ℝ (Fin du)) - (0 : Ω → EuclideanSpace ℝ (Fin du)) ∘ id) ≤ d := by
    rw [show (0 : Ω → EuclideanSpace ℝ (Fin du)) - (0 : Ω → EuclideanSpace ℝ (Fin du)) ∘ id = 0
      from funext fun _ ↦ sub_zero _, rvLpNorm_zero (by linarith)]; exact hd.le
  exact ⟨c₄, hc₄, fun ℓ ↦ (hbd Ω P id (MeasurePreserving.id P) hz hz hb hb ℓ).2.2.2.2.2⟩

private lemma mlAlgorithmCost_le_base_sum {J : ℝ → ℕ → ℕ}
    (hG : IsModelHierarchy P G G_approx cost β γ) (hJ : IsMlSampleAllocation β γ J) (N : ℕ) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε
      mlAlgorithmCost cost N L (J ε) ≤
        C * (∑ m : Fin (L + 1), ((2 : ℝ) ^ ((γ - β) / 3)) ^ m.1) *
          (if γ < β then (2 : ℝ) ^ (β * (L : ℝ))
           else if β = γ then (L : ℝ) ^ 2 * (2 : ℝ) ^ (β * (L : ℝ))
           else (2 : ℝ) ^ (((β + 2 * γ) / 3) * (L : ℝ))) := by
  obtain ⟨_, hcost_nn, _⟩ := isModelHierarchy_iff.mp hG
  obtain ⟨ε_J, hε_J, _, _, c_hi, hc_hi, hJ_bds⟩ := isMlSampleAllocation_iff.mp hJ
  obtain ⟨c₄, hc₄, hcost_up⟩ := cost_upper_of_isModelHierarchy hG
  let C_cost : ℝ := c₄ * (1 + (2 : ℝ) ^ (-γ)); let C : ℝ := ((max N 1 : ℕ) : ℝ) * c_hi * C_cost
  refine ⟨ε_J, hε_J, C, by positivity, fun ε hε0 hε ↦ ?_⟩
  let L := mlNumLevels β ε
  have hc0 : cost 0 ≤ C_cost * (2 : ℝ) ^ (γ * ((0 : ℕ) : ℝ)) := by
    have h0 := hcost_up 0
    simp only [C_cost, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one] at h0 ⊢
    exact h0.trans (le_mul_of_one_le_right hc₄.le (le_add_of_nonneg_right
      (Real.rpow_nonneg zero_le_two _)))
  have hc_pair : ∀ ℓ : Fin L,
      cost (ℓ.1 + 1) + cost ℓ.1 ≤ C_cost * (2 : ℝ) ^ (γ * ((ℓ.1 + 1 : ℕ) : ℝ)) := fun ℓ ↦
    (add_le_add (hcost_up _) (hcost_up _)).trans_eq (by
      rw [← show (2 : ℝ) ^ (-γ) * (2 : ℝ) ^ (γ * ((ℓ.1 + 1 : ℕ) : ℝ)) =
          (2 : ℝ) ^ (γ * (ℓ.1 : ℝ)) from by
        rw [← Real.rpow_add zero_lt_two, Nat.cast_add, Nat.cast_one,
          show -γ + γ * ((ℓ.1 : ℝ) + 1) = γ * (ℓ.1 : ℝ) by ring]]
      dsimp only [C_cost]; ring)
  have hid_m : ∀ m : Fin (L + 1),
      mlSampleCountIdeal β γ ε m.1 * (2 : ℝ) ^ (γ * (m.1 : ℝ)) =
        ((2 : ℝ) ^ ((γ - β) / 3)) ^ m.1 *
          (if γ < β then (2 : ℝ) ^ (β * (L : ℝ))
           else if β = γ then (L : ℝ) ^ 2 * (2 : ℝ) ^ (β * (L : ℝ))
           else (2 : ℝ) ^ (((β + 2 * γ) / 3) * (L : ℝ))) := fun m ↦ by
    rw [mlSampleCountIdeal_def, mul_right_comm, ← Real.rpow_add zero_lt_two,
      ← Real.rpow_natCast _ m.1, ← Real.rpow_mul zero_le_two]; congr 1; congr 1; ring
  have hsum : (J ε 0 : ℝ) * cost 0 +
      ∑ ℓ : Fin L, (J ε (ℓ.1 + 1) : ℝ) * (cost (ℓ.1 + 1) + cost ℓ.1) ≤
      (c_hi * C_cost) * (∑ m : Fin (L + 1), ((2 : ℝ) ^ ((γ - β) / 3)) ^ m.1) *
        (if γ < β then (2 : ℝ) ^ (β * (L : ℝ))
         else if β = γ then (L : ℝ) ^ 2 * (2 : ℝ) ^ (β * (L : ℝ))
         else (2 : ℝ) ^ (((β + 2 * γ) / 3) * (L : ℝ))) :=
    calc _ ≤ (c_hi * C_cost) * (mlSampleCountIdeal β γ ε 0 * (2 : ℝ) ^ (γ * ((0 : ℕ) : ℝ))) +
            ∑ ℓ : Fin L, (c_hi * C_cost) * (mlSampleCountIdeal β γ ε (ℓ.1 + 1) *
              (2 : ℝ) ^ (γ * ((ℓ.1 + 1 : ℕ) : ℝ))) := add_le_add
          ((mul_le_mul (hJ_bds ε hε0 hε 0 (Nat.zero_le L)).2.2 hc0 (hcost_nn 0)
            (mul_nonneg hc_hi.le (mlSampleCountIdeal_nonneg β γ ε 0))).trans_eq (by ring))
          (Finset.sum_le_sum fun ℓ _ ↦ (mul_le_mul (hJ_bds ε hε0 hε (ℓ.1 + 1) (by omega)).2.2
            (hc_pair ℓ) (add_nonneg (hcost_nn _) (hcost_nn _))
            (mul_nonneg hc_hi.le (mlSampleCountIdeal_nonneg β γ ε _))).trans_eq (by ring))
      _ = (c_hi * C_cost) * ∑ m : Fin (L + 1),
            mlSampleCountIdeal β γ ε m.1 * (2 : ℝ) ^ (γ * (m.1 : ℝ)) := by
          rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]; rfl
      _ = _ := by simp_rw [hid_m, ← Finset.sum_mul, mul_assoc]
  dsimp only; rw [mlAlgorithmCost_def]
  exact (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg N)).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left N 1)) (mul_nonneg (mul_nonneg
      (by positivity) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (Real.rpow_nonneg zero_le_two _) _))
      (by split_ifs <;> positivity))).trans_eq (by dsimp only [C]; ring))

section CostRegimes

variable {N : ℕ} {J : ℝ → ℕ → ℕ}

/-- **Theorem 1 Cost Bound ($\gamma < \beta$)**:
`mlAlgorithmCost ≲ ε ^ (-2)`. -/
theorem mlAlgorithmCost_asymptoticLe_rpow_neg_two
    (hG : IsModelHierarchy P G G_approx cost β γ) (hJ : IsMlSampleAllocation β γ J)
    (hγβ : γ < β) :
    AsymptoticLe (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε) (J ε))
      (fun ε ↦ ε ^ (-2 : ℝ)) := by
  have hβ : 0 < β := (isModelHierarchy_iff.mp hG).1
  obtain ⟨ε₁, hε₁, C, hC, hbase⟩ := mlAlgorithmCost_le_base_sum hG hJ N
  obtain ⟨ε₂, hε₂, cL, hcL, hL_up⟩ := asymptoticLe_iff.mp
    (asymptoticEquiv_iff.mp (rpow_gamma_mlNumLevels_asymptoticEquiv (γ := β) hβ)).1
  let r : ℝ := (2 : ℝ) ^ ((γ - β) / 3)
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  refine asymptoticLe_iff.mpr ⟨min ε₁ ε₂, lt_min hε₁ hε₂, C * (1 - r)⁻¹ * cL,
    mul_pos (mul_pos hC (inv_pos.mpr (sub_pos.mpr hr_lt))) hcL, fun ε hε0 hε ↦ ?_⟩
  have hb := hbase ε hε0 (hε.trans (min_le_left _ _))
  have hl := hL_up ε hε0 (hε.trans (min_le_right _ _))
  rw [mul_div_cancel_right₀ _ hβ.ne'] at hl; simp only [hγβ, ↓reduceIte] at hb
  exact hb.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (sum_pow_fin_le_of_lt_one
    (Real.rpow_nonneg zero_le_two _) hr_lt (mlNumLevels β ε + 1)) hC.le) hl
    (Real.rpow_nonneg zero_le_two _) (mul_nonneg hC.le (inv_nonneg.mpr
      (sub_pos.mpr hr_lt).le))).trans_eq (by ring))

/-- **Theorem 1 Sharp Cost Equivalence ($\gamma < \beta$)**:
for `0 < N` and two-sided model costs, `mlAlgorithmCost ≂ ε ^ (-2)`. -/
theorem mlAlgorithmCost_asymptoticEquiv_rpow_neg_two
    (hG : IsModelHierarchy P G G_approx cost β γ) (hcost_lo : IsModelHierarchyCostLower cost γ)
    (hJ : IsMlSampleAllocation β γ J) (hN : 0 < N) (hγβ : γ < β) :
    AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε) (J ε))
      (fun ε ↦ ε ^ (-2 : ℝ)) := by
  refine ⟨mlAlgorithmCost_asymptoticLe_rpow_neg_two hG hJ hγβ, ?_⟩
  have ⟨hβ, hcost_nn, _⟩ := isModelHierarchy_iff.mp hG
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨c_cost, hc_cost, hcost_bd⟩ := isModelHierarchyCostLower_iff.mp hcost_lo
  obtain ⟨ε₁, hε₁, c_lo, hc_lo, _, _, hJ_bds⟩ := isMlSampleAllocation_iff.mp hJ
  obtain ⟨ε₂, hε₂, cL, hcL, hL_lo⟩ := asymptoticLe_iff.mp
    (asymptoticEquiv_iff.mp (rpow_gamma_mlNumLevels_asymptoticEquiv (γ := β) hβ)).2
  refine asymptoticLe_iff.mpr ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
    cL * c_lo⁻¹ * c_cost⁻¹ * (N : ℝ)⁻¹, by positivity, fun ε hε0 hε ↦ ?_⟩
  let L := mlNumLevels β ε
  have hJ0 : c_lo * (2 : ℝ) ^ (β * (L : ℝ)) ≤ (J ε 0 : ℝ) := by
    have h := (hJ_bds ε hε0 (hε.trans (min_le_left _ _)) 0 (Nat.zero_le L)).2.1
    rw [mlSampleCountIdeal_def, Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul] at h
    simpa only [hγβ, ↓reduceIte] using h
  have hl := hL_lo ε hε0 (hε.trans (min_le_right _ _)); rw [mul_div_cancel_right₀ _ hβ.ne'] at hl
  have hcost_ge : (N : ℝ) * (c_lo * (2 : ℝ) ^ (β * (L : ℝ)) * c_cost) ≤
      mlAlgorithmCost cost N L (J ε) := by
    rw [mlAlgorithmCost_def]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul hJ0 (by simpa using hcost_bd 0) hc_cost.le
      (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun ℓ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hcost_nn _) (hcost_nn _))))) hN_pos.le
  calc ε ^ (-2 : ℝ) ≤ cL * (2 : ℝ) ^ (β * (L : ℝ)) := hl
    _ = _ := by field_simp [hc_lo.ne', hc_cost.ne', hN_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hcost_ge (by positivity)

/-- **Theorem 1 Cost Bound ($\beta < \gamma$)**:
`mlAlgorithmCost ≲ ε ^ (-2 * γ / β)`. -/
theorem mlAlgorithmCost_asymptoticLe_rpow_neg_two_gamma_div_beta
    (hG : IsModelHierarchy P G G_approx cost β γ) (hJ : IsMlSampleAllocation β γ J)
    (hβγ : β < γ) :
    AsymptoticLe (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε) (J ε))
      (fun ε ↦ ε ^ (-2 * γ / β)) := by
  have hβ : 0 < β := (isModelHierarchy_iff.mp hG).1
  obtain ⟨ε₁, hε₁, C, hC, hbase⟩ := mlAlgorithmCost_le_base_sum hG hJ N
  obtain ⟨ε₂, hε₂, cL, hcL, hL_up⟩ := asymptoticLe_iff.mp
    (asymptoticEquiv_iff.mp (rpow_gamma_mlNumLevels_asymptoticEquiv (γ := γ) hβ)).1
  let r : ℝ := (2 : ℝ) ^ ((γ - β) / 3)
  have hr_gt : 1 < r := Real.one_lt_rpow one_lt_two (by linarith)
  have hrat_pos : 0 < r / (r - 1) :=
    div_pos (Real.rpow_pos_of_pos zero_lt_two _) (sub_pos.mpr hr_gt)
  refine asymptoticLe_iff.mpr ⟨min ε₁ ε₂, lt_min hε₁ hε₂, C * (r / (r - 1)) * cL,
    mul_pos (mul_pos hC hrat_pos) hcL, fun ε hε0 hε ↦ ?_⟩
  let L := mlNumLevels β ε
  have hb := hbase ε hε0 (hε.trans (min_le_left _ _))
  have hl := hL_up ε hε0 (hε.trans (min_le_right _ _))
  simp only [not_lt.mpr hβγ.le, hβγ.ne, ↓reduceIte] at hb
  have hprod : r ^ L * (2 : ℝ) ^ (((β + 2 * γ) / 3) * (L : ℝ)) = (2 : ℝ) ^ (γ * (L : ℝ)) := by
    dsimp only [r]; rw [← Real.rpow_natCast _ L, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_add zero_lt_two]; congr 1; ring
  calc mlAlgorithmCost cost N L (J ε)
      ≤ C * ((r / (r - 1)) * r ^ L) * (2 : ℝ) ^ (((β + 2 * γ) / 3) * (L : ℝ)) :=
        hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (sum_pow_fin_succ_le_of_one_lt hr_gt L) hC.le) (Real.rpow_nonneg zero_le_two _))
    _ = C * (r / (r - 1)) * (2 : ℝ) ^ (γ * (L : ℝ)) := by rw [← hprod]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hl (mul_nonneg hC.le hrat_pos.le)).trans_eq (by ring)

/-- **Theorem 1 Sharp Cost Equivalence ($\beta < \gamma$)**:
for `0 < N` and two-sided model costs, `mlAlgorithmCost ≂ ε ^ (-2 * γ / β)`. -/
theorem mlAlgorithmCost_asymptoticEquiv_rpow_neg_two_gamma_div_beta
    (hG : IsModelHierarchy P G G_approx cost β γ) (hcost_lo : IsModelHierarchyCostLower cost γ)
    (hJ : IsMlSampleAllocation β γ J) (hN : 0 < N) (hβγ : β < γ) :
    AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε) (J ε))
      (fun ε ↦ ε ^ (-2 * γ / β)) := by
  refine ⟨mlAlgorithmCost_asymptoticLe_rpow_neg_two_gamma_div_beta hG hJ hβγ, ?_⟩
  have ⟨hβ, hcost_nn, _⟩ := isModelHierarchy_iff.mp hG
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨c_cost, hc_cost, hcost_bd⟩ := isModelHierarchyCostLower_iff.mp hcost_lo
  obtain ⟨ε₁, hε₁, _, _, _, _, hJ_bds⟩ := isMlSampleAllocation_iff.mp hJ
  obtain ⟨ε₂, hε₂, cL, hcL, hL_lo⟩ := asymptoticLe_iff.mp
    (asymptoticEquiv_iff.mp (rpow_gamma_mlNumLevels_asymptoticEquiv (γ := γ) hβ)).2
  refine asymptoticLe_iff.mpr ⟨min ε₁ (min ε₂ ((2 : ℝ) ^ (-β / 2))),
    lt_min hε₁ (lt_min hε₂ (Real.rpow_pos_of_pos zero_lt_two _)),
    cL * c_cost⁻¹ * (N : ℝ)⁻¹, by positivity, fun ε hε0 hε ↦ ?_⟩
  let L := mlNumLevels β ε
  have hL_pos : 0 < L := (Nat.cast_pos (α := ℝ)).mp (lt_of_lt_of_le zero_lt_one
    (one_le_mlNumLevels_cast hβ hε0 (hε.trans ((min_le_right _ _).trans (min_le_right _ _)))))
  let ℓ_last : Fin L := ⟨L - 1, Nat.sub_lt hL_pos zero_lt_one⟩
  have hJL : (1 : ℝ) ≤ (J ε L : ℝ) := by
    exact_mod_cast (hJ_bds ε hε0 (hε.trans (min_le_left _ _)) L (le_refl L)).1
  have hsingle : (J ε L : ℝ) * cost L ≤
      ∑ ℓ : Fin L, (J ε (ℓ.1 + 1) : ℝ) * (cost (ℓ.1 + 1) + cost ℓ.1) :=
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hcost_nn ℓ_last.1))
      (Nat.cast_nonneg _)).trans_eq (by rw [show ℓ_last.1 + 1 = L from
        Nat.sub_add_cancel hL_pos])).trans (Finset.single_le_sum (f := fun ℓ : Fin L ↦
      (J ε (ℓ.1 + 1) : ℝ) * (cost (ℓ.1 + 1) + cost ℓ.1)) (fun ℓ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hcost_nn _) (hcost_nn _)))
      (Finset.mem_univ ℓ_last))
  have hcost_ge : (N : ℝ) * (c_cost * (2 : ℝ) ^ (γ * (L : ℝ))) ≤
      mlAlgorithmCost cost N L (J ε) := by
    rw [mlAlgorithmCost_def]
    exact mul_le_mul_of_nonneg_left ((hcost_bd L).trans ((le_mul_of_one_le_left (hcost_nn L)
      hJL).trans (le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) (hcost_nn 0))
      hsingle))) hN_pos.le
  calc ε ^ (-2 * γ / β) ≤ cL * (2 : ℝ) ^ (γ * (L : ℝ)) :=
        hL_lo ε hε0 (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))
    _ = _ := by field_simp [hc_cost.ne', hN_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hcost_ge (by positivity)

/-- **Theorem 1 Sharp Cost Upper Bound ($\beta = \gamma$)**:
`mlAlgorithmCost ≲ ε ^ (-2) * (log₂ ε⁻¹) ^ 3`. -/
theorem mlAlgorithmCost_asymptoticLe_rpow_neg_two_mul_logb_cube
    (hG : IsModelHierarchy P G G_approx cost β γ) (hJ : IsMlSampleAllocation β γ J)
    (hβγ : β = γ) :
    AsymptoticLe (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε) (J ε))
      (fun ε ↦ ε ^ (-2 : ℝ) * (Real.logb 2 ε⁻¹) ^ 3) := by
  subst hβγ; have hβ : 0 < β := (isModelHierarchy_iff.mp hG).1
  obtain ⟨ε₁, hε₁, C, hC, hbase⟩ := mlAlgorithmCost_le_base_sum hG hJ N
  obtain ⟨ε₂, hε₂, cL, hcL, hL_up⟩ := asymptoticLe_iff.mp
    (asymptoticEquiv_iff.mp (rpow_gamma_mlNumLevels_asymptoticEquiv (γ := β) hβ)).1
  refine asymptoticLe_iff.mpr ⟨min ε₁ (min ε₂ (min 1 ((2 : ℝ) ^ (-β / 2)))),
    lt_min hε₁ (lt_min hε₂ (lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _))),
    C * (2 * (2 / β) ^ 3 * cL), by positivity, fun ε hε0 hε ↦ ?_⟩
  let L := mlNumLevels β ε
  have hε1 : ε ≤ 1 :=
    hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hL_one : (1 : ℝ) ≤ L := one_le_mlNumLevels_cast hβ hε0
    (hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hL_cast : (L : ℝ) ≤ (2 / β) * Real.logb 2 ε⁻¹ := by
    simpa only [div_eq_mul_inv, mul_comm, mul_assoc] using
      (mlNumLevels_cast_le hβ hε0 hε1).trans_eq (by ring)
  have hb := hbase ε hε0 (hε.trans (min_le_left _ _))
  have hl := hL_up ε hε0 (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))
  rw [mul_div_cancel_right₀ _ hβ.ne'] at hl; simp only [lt_irrefl, ↓reduceIte] at hb
  rw [show ∑ _m : Fin (L + 1), ((2 : ℝ) ^ ((β - β) / 3)) ^ _m.1 = (L : ℝ) + 1 by
    simp [Nat.cast_add, Nat.cast_one]] at hb
  have hlog_nn : 0 ≤ Real.logb 2 ε⁻¹ := Real.logb_nonneg one_lt_two ((one_le_inv₀ hε0).mpr hε1)
  have hcube : ((L : ℝ) + 1) * (L : ℝ) ^ 2 ≤ 2 * (2 / β) ^ 3 * (Real.logb 2 ε⁻¹) ^ 3 :=
    calc ((L : ℝ) + 1) * (L : ℝ) ^ 2 ≤ (2 * (L : ℝ)) * (L : ℝ) ^ 2 := by gcongr; linarith
      _ = 2 * (L : ℝ) ^ 3 := by ring
      _ ≤ 2 * ((2 / β) * Real.logb 2 ε⁻¹) ^ 3 := by gcongr
      _ = _ := by ring
  calc mlAlgorithmCost cost N L (J ε)
      ≤ C * (((L : ℝ) + 1) * (L : ℝ) ^ 2) * (2 : ℝ) ^ (β * (L : ℝ)) := by
        simpa only [mul_assoc] using hb
    _ ≤ C * (2 * (2 / β) ^ 3 * (Real.logb 2 ε⁻¹) ^ 3) * (cL * ε ^ (-2 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcube hC.le) hl (Real.rpow_nonneg zero_le_two _)
          (mul_nonneg hC.le (by positivity))
    _ = _ := by ring

/-- **Theorem 1 Sharp Cost Equivalence ($\beta = \gamma$)**:
for `0 < N` and two-sided model costs, `mlAlgorithmCost ≂ ε ^ (-2) * (log₂ ε⁻¹) ^ 3`. -/
theorem mlAlgorithmCost_asymptoticEquiv_rpow_neg_two_mul_logb_cube
    (hG : IsModelHierarchy P G G_approx cost β γ) (hcost_lo : IsModelHierarchyCostLower cost γ)
    (hJ : IsMlSampleAllocation β γ J) (hN : 0 < N) (hβγ : β = γ) :
    AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε) (J ε))
      (fun ε ↦ ε ^ (-2 : ℝ) * (Real.logb 2 ε⁻¹) ^ 3) := by
  refine ⟨mlAlgorithmCost_asymptoticLe_rpow_neg_two_mul_logb_cube hG hJ hβγ, ?_⟩
  subst hβγ; have ⟨hβ, hcost_nn, _⟩ := isModelHierarchy_iff.mp hG
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨c_cost, hc_cost, hcost_bd⟩ := isModelHierarchyCostLower_iff.mp hcost_lo
  obtain ⟨ε₁, hε₁, c_lo, hc_lo, _, _, hJ_bds⟩ := isMlSampleAllocation_iff.mp hJ
  obtain ⟨ε₂, hε₂, cL, hcL, hL_lo⟩ := asymptoticLe_iff.mp
    (asymptoticEquiv_iff.mp (rpow_gamma_mlNumLevels_asymptoticEquiv (γ := β) hβ)).2
  refine asymptoticLe_iff.mpr ⟨min ε₁ (min ε₂ (min 1 ((2 : ℝ) ^ (-β / 2)))),
    lt_min hε₁ (lt_min hε₂ (lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _))),
    cL * β ^ 3 * c_lo⁻¹ * c_cost⁻¹ * (N : ℝ)⁻¹, by positivity, fun ε hε0 hε ↦ ?_⟩
  let L := mlNumLevels β ε
  have hε1 : ε ≤ 1 :=
    hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hL_one : (1 : ℝ) ≤ L := one_le_mlNumLevels_cast hβ hε0
    (hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hterm : ∀ ℓ : Fin L, c_lo * c_cost * ((L : ℝ) ^ 2 * (2 : ℝ) ^ (β * (L : ℝ))) ≤
      (J ε (ℓ.1 + 1) : ℝ) * (cost (ℓ.1 + 1) + cost ℓ.1) := fun ℓ ↦ by
    have hJ_ℓ := (hJ_bds ε hε0 (hε.trans (min_le_left _ _)) (ℓ.1 + 1) (by omega)).2.1
    rw [mlSampleCountIdeal_def] at hJ_ℓ; simp only [lt_irrefl, ↓reduceIte] at hJ_ℓ
    rw [show (β + 2 * β) / 3 = β by ring] at hJ_ℓ
    have hpow : (2 : ℝ) ^ (-β * ((ℓ.1 + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (β * ((ℓ.1 + 1 : ℕ) : ℝ)) = 1 :=
      by rw [← Real.rpow_add zero_lt_two,
        show -β * ((ℓ.1 + 1 : ℕ) : ℝ) + β * ((ℓ.1 + 1 : ℕ) : ℝ) = 0 by ring, Real.rpow_zero]
    exact (le_of_eq (by
      calc c_lo * c_cost * ((L : ℝ) ^ 2 * (2 : ℝ) ^ (β * (L : ℝ)))
          = c_lo * c_cost * (((2 : ℝ) ^ (-β * ((ℓ.1 + 1 : ℕ) : ℝ)) *
              (2 : ℝ) ^ (β * ((ℓ.1 + 1 : ℕ) : ℝ))) * ((L : ℝ) ^ 2 * (2 : ℝ) ^ (β * (L : ℝ)))) :=
            by rw [hpow, one_mul]
        _ = _ := by ring)).trans (mul_le_mul hJ_ℓ
      ((hcost_bd (ℓ.1 + 1)).trans (le_add_of_nonneg_right (hcost_nn ℓ.1)))
      (mul_nonneg hc_cost.le (Real.rpow_nonneg zero_le_two _)) (Nat.cast_nonneg _))
  have hcost_ge : (N : ℝ) * (c_lo * c_cost * (L : ℝ) ^ 3 * (2 : ℝ) ^ (β * (L : ℝ))) ≤
      mlAlgorithmCost cost N L (J ε) := by
    rw [mlAlgorithmCost_def]
    refine mul_le_mul_of_nonneg_left ((le_of_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)).trans
      ((Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ).trans
        (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hcost_nn 0))))) hN_pos.le
  have hlog_nn : 0 ≤ Real.logb 2 ε⁻¹ := Real.logb_nonneg one_lt_two ((one_le_inv₀ hε0).mpr hε1)
  have hlog_le : Real.logb 2 ε⁻¹ / β ≤ L := by
    have hlt := lt_mlNumLevels_cast_add_one β ε
    change 2 * Real.logb 2 ε⁻¹ / β < (L : ℝ) + 1 at hlt; rw [mul_div_assoc] at hlt; linarith
  have hcube_lo : (Real.logb 2 ε⁻¹) ^ 3 ≤ β ^ 3 * (L : ℝ) ^ 3 := by
    have h1 := pow_le_pow_left₀ (div_nonneg hlog_nn hβ.le) hlog_le 3
    rw [div_pow, div_le_iff₀ (pow_pos hβ 3)] at h1; linarith
  have hl := hL_lo ε hε0 (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))
  rw [mul_div_cancel_right₀ _ hβ.ne'] at hl
  calc ε ^ (-2 : ℝ) * (Real.logb 2 ε⁻¹) ^ 3
      ≤ (cL * (2 : ℝ) ^ (β * (L : ℝ))) * (β ^ 3 * (L : ℝ) ^ 3) :=
        mul_le_mul hl hcube_lo (pow_nonneg hlog_nn 3)
          (mul_nonneg hcL.le (Real.rpow_nonneg zero_le_two _))
    _ = _ := by field_simp [hc_lo.ne', hc_cost.ne', hN_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hcost_ge (by positivity)

/-- **Theorem 1 Cost Upper Bound ($\beta = \gamma$, polynomial relaxation)**: for every `δ > 0`,
`mlAlgorithmCost ≲ ε ^ (-(2 + δ))`. -/
theorem mlAlgorithmCost_asymptoticLe_rpow_neg_two_add
    (hG : IsModelHierarchy P G G_approx cost β γ) (hJ : IsMlSampleAllocation β γ J)
    (hβγ : β = γ) {δ : ℝ} (hδ : 0 < δ) :
    AsymptoticLe (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε) (J ε))
      (fun ε ↦ ε ^ (-(2 + δ))) :=
  asymptoticLe_trans (asymptoticLe_trans
    (mlAlgorithmCost_asymptoticLe_rpow_neg_two_mul_logb_cube (N := N) hG hJ hβγ)
    (asymptoticLe_mul (asymptoticLe_refl (fun ε ↦ ε ^ (-2 : ℝ)))
      (asymptoticLe_logb_pow_rpow 3 hδ) ⟨1, zero_lt_one, fun _ h0 _ ↦ Real.rpow_nonneg h0.le _⟩
      ⟨1, zero_lt_one, fun _ h0 _ ↦ Real.rpow_nonneg h0.le _⟩))
    (asymptoticLe_of_forall_le fun ε hε0 ↦ le_of_eq (by rw [← Real.rpow_add hε0]; congr 1; ring))

end CostRegimes

section CombinedTheorems

variable {dξ : ℕ} {Eθ Edag : Type*} [NormedAddCommGroup Eθ] [NormedAddCommGroup Edag]
  {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
  {Sθ : ℕ → Eθ → Prop}
  {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
  {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
    (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
    (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
  {Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag}
  {thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
    (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
    (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag}
  {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
    EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
  {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}

/-- Step-indexed version of `multilevel_convergence_and_cost` allowing step-varying models
`G n` and `G_approx n` with uniform model-hierarchy constants. -/
theorem multilevel_convergence_and_cost_step
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {J : ℝ → ℕ → ℕ}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hcost_lo : IsModelHierarchyCostLower cost γ)
    (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ n)
      (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n))))
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    (hΘdag : IsEstimatorRegular P IsAdmissible Θdag thetaHatDag) (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hN : 0 < N) (hJ : IsMlSampleAllocation β γ J) :
    (∀ p : ℝ, 2 ≤ p →
      AsymptoticLe
        (fun ε ↦ rvLpNorm (mlEnsembleMeasure P (mlNumLevels β ε) (J ε)) p
          (fun ωs ↦ mlEnsembleQoIStep G_approx thetaHat thetaHatDag Ψ u₀ ξ
            (mlNumLevels β ε) (J ε) N ωs - meanFieldQoIStep G Θ Θdag Ψ u₀ ξ N))
        (fun ε ↦ ε * (Real.logb 2 ε⁻¹) ^ N)) ∧
    (γ < β → AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε) (J ε))
      (fun ε ↦ ε ^ (-2 : ℝ))) ∧
    (β < γ → AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε) (J ε))
      (fun ε ↦ ε ^ (-2 * γ / β))) ∧
    (β = γ → AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε) (J ε))
        (fun ε ↦ ε ^ (-2 : ℝ) * (Real.logb 2 ε⁻¹) ^ 3) ∧
      ∀ δ > (0 : ℝ), AsymptoticLe (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε) (J ε))
        (fun ε ↦ ε ^ (-(2 + δ)))) :=
  ⟨fun _ hp ↦
      mlEnsembleQoIStep_error_asymptoticLe hG hG_adm hGapprox_adm hΨ hSθ hΘ hΘdag hu₀ hξ hJ hp,
    fun hγβ ↦
      mlAlgorithmCost_asymptoticEquiv_rpow_neg_two (hG 0 (Nat.zero_le N)) hcost_lo hJ hN hγβ,
    fun hβγ ↦
      mlAlgorithmCost_asymptoticEquiv_rpow_neg_two_gamma_div_beta
        (hG 0 (Nat.zero_le N)) hcost_lo hJ hN hβγ,
    fun hβγ ↦
      ⟨mlAlgorithmCost_asymptoticEquiv_rpow_neg_two_mul_logb_cube
          (hG 0 (Nat.zero_le N)) hcost_lo hJ hN hβγ,
        fun _ hδ ↦
          mlAlgorithmCost_asymptoticLe_rpow_neg_two_add (hG 0 (Nat.zero_le N)) hJ hβγ hδ⟩⟩

/-- Specialization of `multilevel_convergence_and_cost_step` to `mlSampleCount cJ β γ`. -/
theorem multilevel_convergence_and_cost_mlSampleCount_step
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cJ : ℝ}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hcost_lo : IsModelHierarchyCostLower cost γ)
    (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ n)
      (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n))))
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    (hΘdag : IsEstimatorRegular P IsAdmissible Θdag thetaHatDag) (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hN : 0 < N) (hcJ : 0 < cJ) :
    (∀ p : ℝ, 2 ≤ p →
      AsymptoticLe
        (fun ε ↦ rvLpNorm (mlEnsembleMeasure P (mlNumLevels β ε) (mlSampleCount cJ β γ ε)) p
          (fun ωs ↦ mlEnsembleQoIStep G_approx thetaHat thetaHatDag Ψ u₀ ξ
            (mlNumLevels β ε) (mlSampleCount cJ β γ ε) N ωs -
            meanFieldQoIStep G Θ Θdag Ψ u₀ ξ N))
        (fun ε ↦ ε * (Real.logb 2 ε⁻¹) ^ N)) ∧
    (γ < β → AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε)
      (mlSampleCount cJ β γ ε)) (fun ε ↦ ε ^ (-2 : ℝ))) ∧
    (β < γ → AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε)
      (mlSampleCount cJ β γ ε)) (fun ε ↦ ε ^ (-2 * γ / β))) ∧
    (β = γ → AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε)
        (mlSampleCount cJ β γ ε)) (fun ε ↦ ε ^ (-2 : ℝ) * (Real.logb 2 ε⁻¹) ^ 3) ∧
      ∀ δ > (0 : ℝ), AsymptoticLe (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε)
        (mlSampleCount cJ β γ ε)) (fun ε ↦ ε ^ (-(2 + δ)))) :=
  multilevel_convergence_and_cost_step hG hcost_lo hG_adm hGapprox_adm hΨ hSθ hΘ hΘdag hu₀ hξ hN
    (isMlSampleAllocation_mlSampleCount hcJ (isModelHierarchy_iff.mp (hG 0 (Nat.zero_le N))).1)

/-- **Theorem 1**: for any multilevel sample allocation
`hJ : IsMlSampleAllocation β γ J`, the terminal multilevel QoI estimator converges in `L^p`
(`p ≥ 2`) at rate `ε * (log₂ ε⁻¹) ^ N` and incurs sharp two-sided computational cost in all three
regimes (`γ < β`, `β < γ`, and `β = γ`). -/
theorem multilevel_convergence_and_cost {J : ℝ → ℕ → ℕ}
    (hG : IsModelHierarchy P G G_approx cost β γ) (hcost_lo : IsModelHierarchyCostLower cost γ)
    (hG_adm : IsAdmissible G) (hGapprox_adm : ∀ ℓ, IsAdmissible (G_approx ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticle G Θ Ψ u₀ ξ n)
      (evalModel G id (meanFieldParticle G Θ Ψ u₀ ξ n))))
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    (hΘdag : IsEstimatorRegular P IsAdmissible Θdag thetaHatDag) (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hN : 0 < N) (hJ : IsMlSampleAllocation β γ J) :
    (∀ p : ℝ, 2 ≤ p →
      AsymptoticLe
        (fun ε ↦ rvLpNorm (mlEnsembleMeasure P (mlNumLevels β ε) (J ε)) p
          (fun ωs ↦ mlEnsembleQoI G_approx thetaHat thetaHatDag Ψ u₀ ξ
            (mlNumLevels β ε) (J ε) N ωs - meanFieldQoI G Θ Θdag Ψ u₀ ξ N))
        (fun ε ↦ ε * (Real.logb 2 ε⁻¹) ^ N)) ∧
    (γ < β → AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε) (J ε))
      (fun ε ↦ ε ^ (-2 : ℝ))) ∧
    (β < γ → AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε) (J ε))
      (fun ε ↦ ε ^ (-2 * γ / β))) ∧
    (β = γ → AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε) (J ε))
        (fun ε ↦ ε ^ (-2 : ℝ) * (Real.logb 2 ε⁻¹) ^ 3) ∧
      ∀ δ > (0 : ℝ), AsymptoticLe (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε) (J ε))
        (fun ε ↦ ε ^ (-(2 + δ)))) :=
  multilevel_convergence_and_cost_step (fun _ _ ↦ hG) hcost_lo (fun _ _ ↦ hG_adm)
    (fun _ _ ↦ hGapprox_adm) hΨ hSθ hΘ hΘdag hu₀ hξ hN hJ

/-- Specialization of `multilevel_convergence_and_cost` to the canonical integer sample
allocation `mlSampleCount cJ β γ` (`0 < cJ`). -/
theorem multilevel_convergence_and_cost_mlSampleCount {cJ : ℝ}
    (hG : IsModelHierarchy P G G_approx cost β γ) (hcost_lo : IsModelHierarchyCostLower cost γ)
    (hG_adm : IsAdmissible G) (hGapprox_adm : ∀ ℓ, IsAdmissible (G_approx ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticle G Θ Ψ u₀ ξ n)
      (evalModel G id (meanFieldParticle G Θ Ψ u₀ ξ n))))
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    (hΘdag : IsEstimatorRegular P IsAdmissible Θdag thetaHatDag) (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hN : 0 < N) (hcJ : 0 < cJ) :
    (∀ p : ℝ, 2 ≤ p →
      AsymptoticLe
        (fun ε ↦ rvLpNorm (mlEnsembleMeasure P (mlNumLevels β ε) (mlSampleCount cJ β γ ε)) p
          (fun ωs ↦ mlEnsembleQoI G_approx thetaHat thetaHatDag Ψ u₀ ξ
            (mlNumLevels β ε) (mlSampleCount cJ β γ ε) N ωs - meanFieldQoI G Θ Θdag Ψ u₀ ξ N))
        (fun ε ↦ ε * (Real.logb 2 ε⁻¹) ^ N)) ∧
    (γ < β → AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε)
      (mlSampleCount cJ β γ ε)) (fun ε ↦ ε ^ (-2 : ℝ))) ∧
    (β < γ → AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε)
      (mlSampleCount cJ β γ ε)) (fun ε ↦ ε ^ (-2 * γ / β))) ∧
    (β = γ → AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε)
        (mlSampleCount cJ β γ ε)) (fun ε ↦ ε ^ (-2 : ℝ) * (Real.logb 2 ε⁻¹) ^ 3) ∧
      ∀ δ > (0 : ℝ), AsymptoticLe (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε)
        (mlSampleCount cJ β γ ε)) (fun ε ↦ ε ^ (-(2 + δ)))) :=
  multilevel_convergence_and_cost hG hcost_lo hG_adm hGapprox_adm hΨ hSθ hΘ hΘdag hu₀ hξ hN
    (isMlSampleAllocation_mlSampleCount hcJ (isModelHierarchy_iff.mp hG).1)

end CombinedTheorems

end MultilevelCostAndCombined

/-! ### 2. Erratum 1: Equation (18) Failure of Two-Sided Cost Equivalence When $\beta = \gamma$ -/

section BetaEqGammaErratum

/-- **Erratum 1 (`ms.tex:285`, Eq. (18))**: when `β = γ`, for every `δ > 0`, the two-sided
asymptotic equivalence `mlAlgorithmCost ≂ ε ^ (-(2 + δ))` is false (since the sharp rate
`ε ^ (-2) * (log₂ ε⁻¹) ^ 3` grows strictly slower than `ε ^ (-(2 + δ))` as `ε → 0⁺`). -/
theorem mlAlgorithmCost_beta_eq_gamma_not_asymptoticEquiv {Ω : Type u} [MeasurableSpace Ω]
    {du dg : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ} {N : ℕ} {J : ℝ → ℕ → ℕ}
    (hG : IsModelHierarchy P G G_approx cost β γ) (hJ : IsMlSampleAllocation β γ J)
    (hβγ : β = γ) {δ : ℝ} (hδ : 0 < δ) :
    ¬ AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε) (J ε))
      (fun ε ↦ ε ^ (-(2 + δ))) := by
  intro heq
  obtain ⟨ε₀, hε₀, C, hC, H⟩ := asymptoticLe_iff.mp (asymptoticLe_trans heq.2
    (mlAlgorithmCost_asymptoticLe_rpow_neg_two_add hG hJ hβγ (half_pos hδ)))
  let ε : ℝ := min (min ε₀ (1 / 2)) ((C + 1) ^ (-(2 / δ)))
  have hε_pos : 0 < ε := lt_min (lt_min hε₀ (by norm_num)) (Real.rpow_pos_of_pos (by linarith) _)
  have hbd := H ε hε_pos ((min_le_left _ _).trans (min_le_left _ _))
  have hpow_ge : C + 1 ≤ ε ^ (-(δ / 2)) :=
    (show C + 1 = ((C + 1) ^ (-(2 / δ))) ^ (-(δ / 2)) by
      rw [← Real.rpow_mul (by linarith), show -(2 / δ) * -(δ / 2) = 1 by field_simp [hδ.ne'],
        Real.rpow_one]).trans_le
      (Real.rpow_le_rpow_of_nonpos hε_pos (min_le_right _ _) (by linarith))
  rw [show ε ^ (-(2 + δ)) = ε ^ (-(δ / 2)) * ε ^ (-(2 + δ / 2)) by
    rw [← Real.rpow_add hε_pos]; congr 1; ring] at hbd
  linarith [le_of_mul_le_mul_right hbd (Real.rpow_pos_of_pos hε_pos (-(2 + δ / 2)))]

/-- Concrete non-degenerate 1D Gaussian witness on `EuclideanSpace ℝ (Fin 1)` satisfying all
assumptions of Theorem 1 with `β = γ = 1` (`N = 1`, `G u _ = u`,
`G_approx ℓ u _ = (1 + 2^(-ℓ/2)) • u`, `cost ℓ = 2 ^ ℓ`, `Θ = meanVec`,
`Ψ _ u g θ ξ = u + g + θ + ξ`), proving the sharp rate `≂ ε ^ (-2) * (log₂ ε⁻¹) ^ 3` and the
failure of `≂ ε ^ (-(2 + δ))` for every `δ > 0`. -/
theorem exists_ml_beta_eq_gamma_eq_one_erratum_witness :
    ∃ (G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (G_approx : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1))
      (cost : ℕ → ℝ)
      (IsAdmissible : (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1)) → Prop)
      (Θ : (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) →
        (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1))
      (thetaHat : ∀ {Ω' : Type} [MeasurableSpace Ω'] {J : ℕ},
        (Fin J → Ω' → EuclideanSpace ℝ (Fin 1)) →
        (Fin J → Ω' → EuclideanSpace ℝ (Fin 1)) → Ω' → EuclideanSpace ℝ (Fin 1))
      (Ψ : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (u₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (ξ : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      let P : Measure (EuclideanSpace ℝ (Fin 1)) := stdGaussian (EuclideanSpace ℝ (Fin 1))
      IsModelHierarchy P G G_approx cost 1 1 ∧ IsModelHierarchyCostLower cost 1 ∧
      IsAdmissible G ∧ (∀ ℓ, IsAdmissible (G_approx ℓ)) ∧
      IsUpdateLipschitz P IsAdmissible Ψ 1 ∧ IsEstimatorRegular P IsAdmissible Θ thetaHat ∧
      MemLpGeTwo P u₀ ∧
      (∀ n < 1, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin 1))) P) ∧
      IsMlSampleAllocation 1 1 (mlSampleCount 1 1 1) ∧
      (∀ p : ℝ, 2 ≤ p →
        AsymptoticLe (fun ε ↦ rvLpNorm (mlEnsembleMeasure P (mlNumLevels 1 ε)
            (mlSampleCount 1 1 1 ε)) p (fun ωs ↦ mlEnsembleQoI G_approx thetaHat thetaHat Ψ u₀
            ξ (mlNumLevels 1 ε) (mlSampleCount 1 1 1 ε) 1 ωs - meanFieldQoI G Θ Θ Ψ u₀ ξ 1))
          (fun ε ↦ ε * (Real.logb 2 ε⁻¹) ^ 1)) ∧
      AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost 1 (mlNumLevels 1 ε) (mlSampleCount 1 1 1 ε))
        (fun ε ↦ ε ^ (-2 : ℝ) * (Real.logb 2 ε⁻¹) ^ 3) ∧
      (∀ δ > (0 : ℝ), ¬ AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost 1 (mlNumLevels 1 ε)
        (mlSampleCount 1 1 1 ε)) (fun ε ↦ ε ^ (-(2 + δ)))) := by
  let E1 := EuclideanSpace ℝ (Fin 1); let P : Measure E1 := stdGaussian E1
  let G : E1 → E1 → E1 := fun u _ ↦ u
  let G_approx : ℕ → E1 → E1 → E1 := fun ℓ u _ ↦ (1 + (2 : ℝ) ^ (-(ℓ : ℝ) / 2)) • u
  let cost : ℕ → ℝ := fun ℓ ↦ (2 : ℝ) ^ ℓ; let IsAdmissible := IsHierarchyMember G G_approx
  let Θ : (E1 → E1) → (E1 → E1) → E1 := fun u _ ↦ meanVec P u
  let thetaHat : ∀ {Ω' : Type} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → E1) → (Fin J → Ω' → E1) → Ω' → E1 := fun u _ ↦ sampleMeanVec u
  let Ψ : ℕ → E1 → E1 → E1 → E1 → E1 := fun _ u g θ ξ ↦ u + g + θ + ξ
  let u₀ : E1 → E1 := id; let ξ : ℕ → E1 → E1 := fun _ ↦ id
  have hG : IsModelHierarchy P G G_approx cost 1 1 := by
    rw [isModelHierarchy_iff]
    refine ⟨zero_lt_one, fun ℓ ↦ pow_nonneg zero_le_two ℓ, fun p hp u₀' hu₀' ↦ ?_⟩
    have hp0 : 0 < p := (by linarith); have hp1 : 1 ≤ p := by linarith
    let M : ℝ := rvLpNorm P p u₀' + 1
    have hM : 0 < M := add_pos_of_nonneg_of_pos (rvLpNorm_nonneg P p u₀') zero_lt_one
    refine ⟨1, zero_lt_one, 2, by norm_num, 2 * M, mul_pos zero_lt_two hM, M, hM,
      1, zero_lt_one, p, hp, fun Ω' _ P' _ π hπ u₁ u₂ hu₁ hu₂ hb₁ _ ℓ ↦ ?_⟩
    let a : ℝ := (2 : ℝ) ^ (-(ℓ : ℝ) / 2); have ha_nn : 0 ≤ a := Real.rpow_nonneg zero_le_two _
    have ha_le : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg ℓ)) zero_le_two)
    have hu₁_le : rvLpNorm P' p u₁ ≤ M := by
      have htri := rvLpNorm_add_le hp1 ((hu₁.sub (hu₀'.comp_measurePreserving hπ)).memLp p hp)
        ((hu₀'.comp_measurePreserving hπ).memLp p hp)
      have h1 : rvLpNorm P' p (fun ω ↦ u₁ ω - (u₀' ∘ π) ω) ≤ 1 := hb₁
      rw [show (fun ω ↦ u₁ ω - (u₀' ∘ π) ω + (u₀' ∘ π) ω) = u₁ from
        funext fun _ ↦ sub_add_cancel _ _,
        rvLpNorm_comp_measurePreserving hu₀'.aestronglyMeasurable hπ] at htri; linarith
    refine ⟨hu₁.smul (1 + a), hu₁, ?_, ?_, ?_, by simp [cost]⟩
    · rw [show evalModel (G_approx ℓ) π u₁ - evalModel (G_approx ℓ) π u₂ =
          fun ω' ↦ (1 + a) • (u₁ - u₂) ω' from funext fun _ ↦ (smul_sub _ _ _).symm,
        rvLpNorm_smul hp0, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_right (by linarith) (rvLpNorm_nonneg _ _ _)
    · rw [show evalModel (G_approx ℓ) π u₁ = fun ω' ↦ (1 + a) • u₁ ω' from rfl,
        rvLpNorm_smul hp0, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul (by linarith) hu₁_le (rvLpNorm_nonneg _ _ _) (by norm_num)
    · rw [show evalModel (G_approx ℓ) π u₁ - evalModel G π u₁ = fun ω' ↦ a • u₁ ω' from
        funext fun _ ↦ by simp [G_approx, G, a, add_smul], rvLpNorm_smul hp0,
        Real.norm_of_nonneg ha_nn]
      exact (mul_le_mul_of_nonneg_left hu₁_le ha_nn).trans_eq (by dsimp only [a]; ring_nf)
  have hcost_lo : IsModelHierarchyCostLower cost 1 := ⟨1, zero_lt_one, fun ℓ ↦ by simp [cost]⟩
  have hΨ : IsUpdateLipschitz P IsAdmissible Ψ 1 := by
    rw [isUpdateLipschitz_iff, isUpdateLipschitzOn_iff]
    refine ⟨fun {_} _ _ _ _ _ _ _ {_} _ {_} hu hgu {_} hθ {_} hξ ↦
        ((hu.add hgu).add hθ).add (HasLaw.memLpGeTwo_stdGaussian hξ),
      fun {_} _ {_} _ p hp ↦ ⟨1, zero_lt_one, 1, zero_lt_one, p, hp,
        fun Ω' _ P' _ π _ {n} _ {g₁ g₂} _ _ {u₁ u₂} hu₁ hu₂ hgu₁ hgu₂
          {θ₁ θ₂} _ hθ₂ {ξ'} _ _ _ _ _ ↦ ?_⟩⟩
    have hp1 : 1 ≤ p := by linarith
    rw [show (fun ω' ↦ Ψ n (u₁ ω') (evalModel g₁ π u₁ ω') θ₁ (ξ' ω') -
          Ψ n (u₂ ω') (evalModel g₂ π u₂ ω') (θ₂ ω') (ξ' ω')) = fun ω' ↦
        (u₁ ω' - u₂ ω') + ((θ₁ - θ₂ ω') + (evalModel g₁ π u₁ ω' - evalModel g₂ π u₂ ω')) from
      funext fun ω' ↦ by simp only [Ψ]; abel, one_mul, add_assoc]
    exact (rvLpNorm_add_le hp1 ((hu₁.sub hu₂).memLp p hp)
      ((((MemLpGeTwo.const θ₁).sub hθ₂).add (hgu₁.sub hgu₂)).memLp p hp)).trans
      (add_le_add le_rfl (rvLpNorm_add_le hp1
        (((MemLpGeTwo.const θ₁).sub hθ₂).memLp p hp) ((hgu₁.sub hgu₂).memLp p hp)))
  have hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat := isEstimatorRegular_meanVec_state
  have hu₀ : MemLpGeTwo P u₀ := HasLaw.memLpGeTwo_stdGaussian HasLaw.id
  have hξ : ∀ n < 1, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin 1))) P := fun _ _ ↦ HasLaw.id
  have hJ : IsMlSampleAllocation 1 1 (mlSampleCount 1 1 1) :=
    isMlSampleAllocation_mlSampleCount zero_lt_one zero_lt_one
  have hcomb := multilevel_convergence_and_cost_mlSampleCount (Θ := Θ) (Θdag := Θ)
    (thetaHat := thetaHat) (thetaHatDag := thetaHat) hG hcost_lo
    (isHierarchyMember_exact G G_approx) (isHierarchyMember_approx G G_approx) hΨ
    (fun _ _ ↦ trivial) hΘ hΘ hu₀ hξ zero_lt_one zero_lt_one
  refine ⟨G, G_approx, cost, IsAdmissible, Θ, thetaHat, Ψ, u₀, ξ, hG, hcost_lo,
    isHierarchyMember_exact G G_approx, isHierarchyMember_approx G G_approx, hΨ, hΘ, hu₀, hξ, hJ,
    hcomb.1, (hcomb.2.2.2 rfl).1, fun δ hδ ↦
      mlAlgorithmCost_beta_eq_gamma_not_asymptoticEquiv hG hJ rfl hδ⟩

end BetaEqGammaErratum

end Papers.arxiv_2405_10146
