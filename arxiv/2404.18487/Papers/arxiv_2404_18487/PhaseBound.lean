module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingting Zhu, Xiongtao Zhang,
   "Exponential synchronization of the Kuramoto model with inertia and frustration under
   locally coupled network", arXiv:2404.18487 (v1), https://arxiv.org/abs/2404.18487.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2404_18487.Preliminaries

import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Inertial Frustrated Kuramoto Model: Uniform Phase-Diameter Boundedness

A priori relative-phase and relative-frequency estimates, the Gronwall-type differential inequality
for the phase energy functional $\mathcal{E}_1(t)$ on $[0, \infty)$ via a continuity bootstrap, and
finite-time contraction of the oscillator phase diameter $D(\theta(t))$ into a quarter-circle
bound $D^\infty < \pi / 2$, formalized from Section 3 of Tingting Zhu and Xiongtao Zhang,
*Exponential synchronization of the Kuramoto model with inertia and frustration under locally
coupled network* (`arXiv:2404.18487v1`).

## Main declarations

- **A priori phase-coupling estimates**: `Papers.arxiv_2404_18487.phase_natFreq_coupling_le`,
  `Papers.arxiv_2404_18487.phase_sin_frustration_le`,
  `Papers.arxiv_2404_18487.phase_cos_coupling_le`.
- **A priori frequency-coupling estimates**: `Papers.arxiv_2404_18487.freq_natFreq_coupling_le`,
  `Papers.arxiv_2404_18487.freq_sin_frustration_le`,
  `Papers.arxiv_2404_18487.freq_cos_coupling_le`.
- **Phase energy derivative and global differential inequality**:
  `Papers.arxiv_2404_18487.hasDerivWithinAt_phaseEnergy`,
  `Papers.arxiv_2404_18487.phaseEnergy_derivWithin_le`,
  `Papers.arxiv_2404_18487.phaseEnergy_deriv_le_of_pos`.
- **Finite-time entry into the quarter-circle phase regime**:
  `Papers.arxiv_2404_18487.pairDiam_le_of_phaseEntryTime`,
  `Papers.arxiv_2404_18487.exists_time_pairDiam_le`.

## Source correspondence

- Section 3.1, Lemma 3.1: proved upstream in `Papers/arxiv_2404_18487/Preliminaries.lean`
  (`Papers.arxiv_2404_18487.phaseEnergy_ge`,
  `Papers.arxiv_2404_18487.pairDiam_le_sqrt_eight_phaseEnergy`).
- Section 3.2, Lemma 3.2 (Eqs. (3.4)–(3.6)):
  `Papers.arxiv_2404_18487.phase_natFreq_coupling_le`,
  `Papers.arxiv_2404_18487.phase_sin_frustration_le`,
  `Papers.arxiv_2404_18487.phase_cos_coupling_le`.
- Section 3.2, Lemma 3.3 (Eqs. (3.9)–(3.11)):
  `Papers.arxiv_2404_18487.freq_natFreq_coupling_le`,
  `Papers.arxiv_2404_18487.freq_sin_frustration_le`,
  `Papers.arxiv_2404_18487.freq_cos_coupling_le`.
- Section 3.2, Lemma 3.4 (Eqs. (3.16)–(3.24)):
  `Papers.arxiv_2404_18487.hasDerivWithinAt_phaseEnergy`,
  `Papers.arxiv_2404_18487.phaseEnergy_derivWithin_le`,
  `Papers.arxiv_2404_18487.phaseEnergy_deriv_le_of_pos`.
- Section 3.3, Lemma 3.5 (Eqs. (3.25)–(3.26)):
  `Papers.arxiv_2404_18487.pairDiam_le_of_phaseEntryTime`,
  `Papers.arxiv_2404_18487.exists_time_pairDiam_le`.
-/

@[expose] public section

namespace Papers.arxiv_2404_18487

/-! ### Auxiliary Algebraic and Cosine-Pairing Estimates -/

private lemma two_mul_le_div_add_mul_sq {c : ℝ} (hc : 0 < c) (x y : ℝ) :
    2 * x * y ≤ x ^ 2 / c + c * y ^ 2 := by
  have h : 2 * x * y * c ≤ x ^ 2 + c ^ 2 * y ^ 2 := by
    nlinarith [sq_nonneg (x - c * y)]
  have heq : x ^ 2 / c + c * y ^ 2 = (x ^ 2 + c ^ 2 * y ^ 2) / c := by
    field_simp [hc.ne']
  rw [heq, le_div_iff₀ hc]
  exact h

private lemma cos_pos_of_pos_of_lt_pi_div_two {α : ℝ} (hα_pos : 0 < α)
    (hα_lt : α < Real.pi / 2) : 0 < Real.cos α :=
  Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_neg_of_pos (half_pos Real.pi_pos)) hα_pos, hα_lt⟩

private lemma sin_pos_of_pos_of_lt_pi_div_two {α : ℝ} (hα_pos : 0 < α)
    (hα_lt : α < Real.pi / 2) : 0 < Real.sin α :=
  Real.sin_pos_of_pos_of_lt_pi hα_pos (lt_trans hα_lt (half_lt_self Real.pi_pos))

private lemma sum_cos_diff_mul_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A) (θ v : Fin N → ℝ) (i j : Fin N) :
    ∑ l : Fin N,
      (A i l * Real.cos (θ l - θ i) - A j l * Real.cos (θ l - θ j)) * (2 * (v i - v j)) ≤
      (N : ℝ) * (4 * maxWeight A * |v i - v j|) := by
  calc ∑ l : Fin N,
        (A i l * Real.cos (θ l - θ i) - A j l * Real.cos (θ l - θ j)) * (2 * (v i - v j))
      ≤ ∑ _l : Fin N, (4 * maxWeight A * |v i - v j|) := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have ha1 : |A i l * Real.cos (θ l - θ i)| ≤ maxWeight A := by
          rw [abs_mul, abs_of_nonneg (hA.nonneg i l)]
          exact (mul_le_of_le_one_right (hA.nonneg i l) (Real.abs_cos_le_one _)).trans
            (weight_le_maxWeight hA i l)
        have ha2 : |A j l * Real.cos (θ l - θ j)| ≤ maxWeight A := by
          rw [abs_mul, abs_of_nonneg (hA.nonneg j l)]
          exact (mul_le_of_le_one_right (hA.nonneg j l) (Real.abs_cos_le_one _)).trans
            (weight_le_maxWeight hA j l)
        have hdiff : |A i l * Real.cos (θ l - θ i) - A j l * Real.cos (θ l - θ j)| ≤
            2 * maxWeight A := by
          calc |A i l * Real.cos (θ l - θ i) - A j l * Real.cos (θ l - θ j)|
              ≤ |A i l * Real.cos (θ l - θ i)| + |A j l * Real.cos (θ l - θ j)| := abs_sub _ _
            _ ≤ maxWeight A + maxWeight A := add_le_add ha1 ha2
            _ = 2 * maxWeight A := by ring
        calc (A i l * Real.cos (θ l - θ i) - A j l * Real.cos (θ l - θ j)) * (2 * (v i - v j))
            ≤ |(A i l * Real.cos (θ l - θ i) - A j l * Real.cos (θ l - θ j)) *
                (2 * (v i - v j))| := le_abs_self _
          _ = |A i l * Real.cos (θ l - θ i) - A j l * Real.cos (θ l - θ j)| *
                (2 * |v i - v j|) := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ (2 * maxWeight A) * (2 * |v i - v j|) :=
              mul_le_mul_of_nonneg_right hdiff (by positivity)
          _ = 4 * maxWeight A * |v i - v j| := by ring
    _ = (N : ℝ) * (4 * maxWeight A * |v i - v j|) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma double_sum_cos_diff_mul_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A) (θ v : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
      (A i l * Real.cos (θ l - θ i) - A j l * Real.cos (θ l - θ j)) * (2 * (v i - v j)) ≤
      (N : ℝ) * (4 * maxWeight A * ∑ i : Fin N, ∑ j : Fin N, |v i - v j|) := by
  calc ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        (A i l * Real.cos (θ l - θ i) - A j l * Real.cos (θ l - θ j)) * (2 * (v i - v j))
      ≤ ∑ i : Fin N, ∑ j : Fin N, (N : ℝ) * (4 * maxWeight A * |v i - v j|) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ sum_cos_diff_mul_le hA θ v i j
    _ = (N : ℝ) * (4 * maxWeight A * ∑ i : Fin N, ∑ j : Fin N, |v i - v j|) := by
        simp_rw [← Finset.mul_sum]

/-! ### A Priori Relative-Phase Coupling Estimates -/

/-- Weighted Young's inequality bound on the natural-frequency phase pairing
$\sum_{i,j} (\Omega_i - \Omega_j) \cdot 2(\theta_i - \theta_j)$ on a connected symmetric
weighted network. -/
theorem phase_natFreq_coupling_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    (hconn : (WeightedGraph.loopFreeSupportGraph A hA).Connected)
    {K α D₀ : ℝ} (hK : 0 < K) (hα_pos : 0 < α) (hα_lt : α < Real.pi / 2)
    (hD0_pos : 0 < D₀) (hD0_lt : D₀ < Real.pi) (Ω θ : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, (Ω i - Ω j) * (2 * (θ i - θ j)) ≤
      (3 * (1 + (complEdgeCard A : ℝ) * (graphDiam A hA : ℝ)) * D₀ /
        (K * minWeight A * Real.cos α * Real.sin D₀)) * natFreqSpread Ω +
      (1 / 3 : ℝ) * K * minWeight A * Real.cos α * (Real.sin D₀ / D₀) *
        (1 / (1 + (complEdgeCard A : ℝ) * (graphDiam A hA : ℝ))) *
        ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) ^ 2 := by
  by_cases hN2 : 2 ≤ N
  · have hal : 0 < minWeight A :=
      minWeight_pos_of_nonempty (edgeFinset_nonempty_of_connected hA hconn hN2)
    have hcos : 0 < Real.cos α := cos_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt
    have hsin : 0 < Real.sin D₀ := Real.sin_pos_of_pos_of_lt_pi hD0_pos hD0_lt
    have hden : 0 < 1 + (complEdgeCard A : ℝ) * (graphDiam A hA : ℝ) := by positivity
    set c : ℝ := (1 / 3 : ℝ) * K * minWeight A * Real.cos α * (Real.sin D₀ / D₀) *
      (1 / (1 + (complEdgeCard A : ℝ) * (graphDiam A hA : ℝ)))
    have hc_pos : 0 < c := by positivity
    have hcinv : c⁻¹ = 3 * (1 + (complEdgeCard A : ℝ) * (graphDiam A hA : ℝ)) * D₀ /
        (K * minWeight A * Real.cos α * Real.sin D₀) := by
      simp only [c]
      field_simp [hK.ne', hal.ne', hcos.ne', hsin.ne', hD0_pos.ne', hden.ne']
    rw [natFreqSpread_def, ← hcinv]
    have hterm : ∀ i j : Fin N,
        (Ω i - Ω j) * (2 * (θ i - θ j)) ≤ c⁻¹ * (Ω i - Ω j) ^ 2 + c * (θ i - θ j) ^ 2 := by
      intro i j
      have hy := two_mul_le_div_add_mul_sq hc_pos (Ω i - Ω j) (θ i - θ j)
      simpa only [div_eq_inv_mul] using (show (Ω i - Ω j) * (2 * (θ i - θ j)) =
          2 * (Ω i - Ω j) * (θ i - θ j) by ring).trans_le hy
    calc ∑ i : Fin N, ∑ j : Fin N, (Ω i - Ω j) * (2 * (θ i - θ j))
        ≤ ∑ i : Fin N, ∑ j : Fin N, (c⁻¹ * (Ω i - Ω j) ^ 2 + c * (θ i - θ j) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = c⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (Ω i - Ω j) ^ 2 +
          c * ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
  · have hsub : Subsingleton (Fin N) := Fin.subsingleton_iff_le_one.mpr (by omega)
    rw [natFreqSpread_def]
    have hΩ : ∀ i j : Fin N, Ω i - Ω j = 0 := fun i j ↦ by rw [Subsingleton.elim i j, sub_self]
    have hθ : ∀ i j : Fin N, θ i - θ j = 0 := fun i j ↦ by rw [Subsingleton.elim i j, sub_self]
    simp only [hΩ, hθ, mul_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
      add_zero, le_rfl]

/-- Upper bound on the frustration-induced cosine coupling sum paired with $2(\theta_i - \theta_j)$
on a connected symmetric weighted network. -/
theorem phase_sin_frustration_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    (hconn : (WeightedGraph.loopFreeSupportGraph A hA).Connected)
    {K α D₀ : ℝ} (hK : 0 < K) (hα_pos : 0 < α) (hα_lt : α < Real.pi / 2)
    (hD0_pos : 0 < D₀) (hD0_lt : D₀ < Real.pi) (θ : Fin N → ℝ) :
    (K / (N : ℝ)) * Real.sin α *
      ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        (A i l * Real.cos (θ l - θ i) - A j l * Real.cos (θ l - θ j)) *
          (2 * (θ i - θ j)) ≤
      (12 * (N : ℝ) ^ 2 * K * maxWeight A ^ 2 * Real.sin α ^ 2 *
        (1 + (complEdgeCard A : ℝ) * (graphDiam A hA : ℝ)) * D₀) /
        (minWeight A * Real.cos α * Real.sin D₀) +
      (1 / 3 : ℝ) * K * minWeight A * Real.cos α * (Real.sin D₀ / D₀) *
        (1 / (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ))) *
        ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) ^ 2 := by
  have hcos : 0 < Real.cos α := cos_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt
  have hsinα : 0 < Real.sin α := sin_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt
  have hsinD0 : 0 < Real.sin D₀ := Real.sin_pos_of_pos_of_lt_pi hD0_pos hD0_lt
  by_cases hN2 : 2 ≤ N
  · have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hal : 0 < minWeight A :=
      minWeight_pos_of_nonempty (edgeFinset_nonempty_of_connected hA hconn hN2)
    have hden : 0 < 1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ) :=
      one_add_graphDiam_mul_complEdgeCard_pos A hA
    have hstep1 :
        (K / (N : ℝ)) * Real.sin α *
          ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
            (A i l * Real.cos (θ l - θ i) - A j l * Real.cos (θ l - θ j)) *
              (2 * (θ i - θ j)) ≤
        4 * K * maxWeight A * Real.sin α * ∑ i : Fin N, ∑ j : Fin N, |θ i - θ j| := by
      have hmul := mul_le_mul_of_nonneg_left (double_sum_cos_diff_mul_le hA θ θ)
        (by positivity : 0 ≤ (K / (N : ℝ)) * Real.sin α)
      refine hmul.trans ?_
      have hsimp : (K / (N : ℝ)) * Real.sin α *
          ((N : ℝ) * (4 * maxWeight A * ∑ i : Fin N, ∑ j : Fin N, |θ i - θ j|)) =
          4 * K * maxWeight A * Real.sin α * ∑ i : Fin N, ∑ j : Fin N, |θ i - θ j| := by
        field_simp [hN_real.ne']
      exact hsimp.le
    set c : ℝ := (1 / 3 : ℝ) * K * minWeight A * Real.cos α * (Real.sin D₀ / D₀) *
      (1 / (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ)))
    have hc_pos : 0 < c := by positivity
    set B : ℝ := 2 * K * maxWeight A * Real.sin α
    have hyoung : ∀ i j : Fin N,
        2 * B * |θ i - θ j| ≤ B ^ 2 / c + c * (θ i - θ j) ^ 2 := fun i j ↦ by
      simpa only [sq_abs] using two_mul_le_div_add_mul_sq hc_pos B |θ i - θ j|
    have hstep2 : 4 * K * maxWeight A * Real.sin α * ∑ i : Fin N, ∑ j : Fin N, |θ i - θ j| ≤
        (N : ℝ) ^ 2 * (B ^ 2 / c) + c * ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) ^ 2 := by
      calc 4 * K * maxWeight A * Real.sin α * ∑ i : Fin N, ∑ j : Fin N, |θ i - θ j|
          = ∑ i : Fin N, ∑ j : Fin N, 2 * B * |θ i - θ j| := by
            simp only [Finset.mul_sum, B]
            congr 1; ext i; congr 1; ext j; ring
        _ ≤ ∑ i : Fin N, ∑ j : Fin N, (B ^ 2 / c + c * (θ i - θ j) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hyoung i j
        _ = (N : ℝ) ^ 2 * (B ^ 2 / c) + c * ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
            ring
    have hconst_eq : (N : ℝ) ^ 2 * (B ^ 2 / c) =
        (12 * (N : ℝ) ^ 2 * K * maxWeight A ^ 2 * Real.sin α ^ 2 *
          (1 + (complEdgeCard A : ℝ) * (graphDiam A hA : ℝ)) * D₀) /
          (minWeight A * Real.cos α * Real.sin D₀) := by
      simp only [B, c]
      field_simp [hK.ne', hal.ne', hcos.ne', hsinD0.ne', hD0_pos.ne', hden.ne']
      ring
    rw [← hconst_eq]
    exact hstep1.trans hstep2
  · have hsub : Subsingleton (Fin N) := Fin.subsingleton_iff_le_one.mpr (by omega)
    have hθ : ∀ i j : Fin N, θ i - θ j = 0 := fun i j ↦ by rw [Subsingleton.elim i j, sub_self]
    simp only [hθ, mul_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero]
    have hal_nn : 0 ≤ minWeight A := minWeight_nonneg A
    positivity

/-- Coercive negative upper bound on the sine-coupling sum paired with $2(\theta_i - \theta_j)$
when the phase diameter satisfies $D(\theta) < D_0 < \pi$ on a connected symmetric network. -/
theorem phase_cos_coupling_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    (hconn : (WeightedGraph.loopFreeSupportGraph A hA).Connected)
    {K α D₀ : ℝ} (hK : 0 < K) (hα_pos : 0 < α) (hα_lt : α < Real.pi / 2)
    (hD0_pos : 0 < D₀) (hD0_lt : D₀ < Real.pi)
    {θ : Fin N → ℝ} (hD : pairDiam θ < D₀) :
    (K / (N : ℝ)) * Real.cos α *
      ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        (A i l * Real.sin (θ l - θ i) - A j l * Real.sin (θ l - θ j)) *
          (2 * (θ i - θ j)) ≤
      -2 * K * minWeight A * Real.cos α * (Real.sin D₀ / D₀) * graphLambda A hA *
        ∑ i : Fin N, ∑ j : Fin N, |θ i - θ j| ^ 2 := by
  have hN_pos : 0 < N := Fin.pos_iff_nonempty.mpr hconn.nonempty
  have hcos : 0 < Real.cos α := cos_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt
  have hsin : 0 < Real.sin D₀ := Real.sin_pos_of_pos_of_lt_pi hD0_pos hD0_lt
  have hal_nn : 0 ≤ minWeight A := minWeight_nonneg A
  have hred := triple_sum_antisymm_eq hA hN_pos (fun l i ↦ Real.sin (θ l - θ i))
    (fun i j ↦ by rw [← Real.sin_neg]; ring_nf) θ
  have hlhs_eq :
      (K / (N : ℝ)) * Real.cos α *
        ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.sin (θ l - θ i) - A j l * Real.sin (θ l - θ j)) *
            (2 * (θ i - θ j)) =
      -2 * K * Real.cos α *
        ∑ i : Fin N, ∑ j : Fin N, A j i * Real.sin (θ i - θ j) * (θ i - θ j) := by
    have h1 : (K / (N : ℝ)) * Real.cos α *
        ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.sin (θ l - θ i) - A j l * Real.sin (θ l - θ j)) *
            (2 * (θ i - θ j)) =
        K * Real.cos α * ((1 / (N : ℝ)) *
          ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
            (A i l * Real.sin (θ l - θ i) - A j l * Real.sin (θ l - θ j)) *
              (2 * (θ i - θ j))) := by ring
    rw [h1, hred]
    ring
  rw [hlhs_eq]
  have hedge_eq :
      ∑ i : Fin N, ∑ j : Fin N, A j i * Real.sin (θ i - θ j) * (θ i - θ j) =
      ∑ p ∈ edgeFinset A, A p.1 p.2 * ((θ p.1 - θ p.2) * Real.sin (θ p.1 - θ p.2)) := by
    have hsymm :
        ∑ i : Fin N, ∑ j : Fin N, A j i * Real.sin (θ i - θ j) * (θ i - θ j) =
        ∑ i : Fin N, ∑ j : Fin N, A i j * ((θ i - θ j) * Real.sin (θ i - θ j)) := by
      congr 1; ext i; congr 1; ext j; rw [hA.symm j i]; ring
    rw [hsymm, ← Fintype.sum_prod_type', ← union_edgeFinset_complEdgeFinset A,
      Finset.sum_union (disjoint_edgeFinset_complEdgeFinset A)]
    have hcompl_zero :
        ∑ p ∈ complEdgeFinset A, A p.1 p.2 * ((θ p.1 - θ p.2) * Real.sin (θ p.1 - θ p.2)) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hw0 : A p.1 p.2 = 0 := le_antisymm (not_lt.mp (mem_complEdgeFinset.mp hp))
        (hA.nonneg p.1 p.2)
      simp only [hw0, zero_mul]
    rw [hcompl_zero, add_zero]
  rw [hedge_eq]
  have hlower_edge :
      minWeight A * (Real.sin D₀ / D₀) * ∑ p ∈ edgeFinset A, (θ p.1 - θ p.2) ^ 2 ≤
      ∑ p ∈ edgeFinset A, A p.1 p.2 * ((θ p.1 - θ p.2) * Real.sin (θ p.1 - θ p.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_pos : 0 < A p.1 p.2 := mem_edgeFinset.mp hp
    have habs : |θ p.1 - θ p.2| ≤ D₀ := ((abs_sub_le_pairDiam θ p.1 p.2).trans_lt hD).le
    have hsinc := sin_mul_ge_of_abs_le hD0_pos hD0_lt habs
    have hmin : minWeight A ≤ A p.1 p.2 := minWeight_le_weight hp_pos
    calc minWeight A * (Real.sin D₀ / D₀) * (θ p.1 - θ p.2) ^ 2
        = minWeight A * ((Real.sin D₀ / D₀) * (θ p.1 - θ p.2) ^ 2) := by ring
      _ ≤ A p.1 p.2 * ((Real.sin D₀ / D₀) * (θ p.1 - θ p.2) ^ 2) :=
          mul_le_mul_of_nonneg_right hmin (by positivity)
      _ ≤ A p.1 p.2 * ((θ p.1 - θ p.2) * Real.sin (θ p.1 - θ p.2)) :=
          mul_le_mul_of_nonneg_left hsinc hp_pos.le
  have hpd := sum_sq_le_of_connected hA hconn θ
  have hcomb :
      minWeight A * (Real.sin D₀ / D₀) * graphLambda A hA *
        ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) ^ 2 ≤
      ∑ p ∈ edgeFinset A, A p.1 p.2 * ((θ p.1 - θ p.2) * Real.sin (θ p.1 - θ p.2)) := by
    calc minWeight A * (Real.sin D₀ / D₀) * graphLambda A hA *
          ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) ^ 2
        = minWeight A * (Real.sin D₀ / D₀) *
            (graphLambda A hA * ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) ^ 2) := by ring
      _ ≤ minWeight A * (Real.sin D₀ / D₀) * ∑ p ∈ edgeFinset A, (θ p.1 - θ p.2) ^ 2 :=
          mul_le_mul_of_nonneg_left hpd (by positivity)
      _ ≤ ∑ p ∈ edgeFinset A, A p.1 p.2 * ((θ p.1 - θ p.2) * Real.sin (θ p.1 - θ p.2)) :=
          hlower_edge
  simp only [sq_abs]
  have hmul := mul_le_mul_of_nonpos_left hcomb (by nlinarith : -2 * K * Real.cos α ≤ 0)
  linarith

/-! ### A Priori Relative-Frequency Coupling Estimates -/

/-- Young's inequality bound on the natural-frequency relative-velocity pairing
$\sum_{i,j} 4m (\Omega_i - \Omega_j)(\omega_i - \omega_j)$ for $m > 0$. -/
theorem freq_natFreq_coupling_le {N : ℕ} {m : ℝ} (hm : 0 < m) (Ω ω : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, 4 * m * (Ω i - Ω j) * (ω i - ω j) ≤
      12 * m * natFreqSpread Ω +
      (m / 3) * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 := by
  rw [natFreqSpread_def]
  have hterm : ∀ i j : Fin N,
      4 * m * (Ω i - Ω j) * (ω i - ω j) ≤
        12 * m * (Ω i - Ω j) ^ 2 + (m / 3) * (ω i - ω j) ^ 2 := fun i j ↦ by
    have hsq : 0 ≤ m * (6 * (Ω i - Ω j) - (ω i - ω j)) ^ 2 :=
      mul_nonneg hm.le (sq_nonneg _)
    linarith
  calc ∑ i : Fin N, ∑ j : Fin N, 4 * m * (Ω i - Ω j) * (ω i - ω j)
      ≤ ∑ i : Fin N, ∑ j : Fin N, (12 * m * (Ω i - Ω j) ^ 2 + (m / 3) * (ω i - ω j) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = 12 * m * ∑ i : Fin N, ∑ j : Fin N, (Ω i - Ω j) ^ 2 +
        (m / 3) * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- Upper bound on the frustration-induced cosine coupling sum paired with $2(\omega_i - \omega_j)$
on a symmetric nonnegative weighted network. -/
theorem freq_sin_frustration_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A) {m K α : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα_pos : 0 < α) (hα_lt : α < Real.pi / 2)
    (θ ω : Fin N → ℝ) :
    (2 * m * K / (N : ℝ)) * Real.sin α *
      ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        (A i l * Real.cos (θ l - θ i) - A j l * Real.cos (θ l - θ j)) *
          (2 * (ω i - ω j)) ≤
      48 * (N : ℝ) ^ 2 * m * K ^ 2 * maxWeight A ^ 2 * Real.sin α ^ 2 +
      (m / 3) * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 := by
  have hsinα : 0 < Real.sin α := sin_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hstep1 :
        (2 * m * K / (N : ℝ)) * Real.sin α *
          ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
            (A i l * Real.cos (θ l - θ i) - A j l * Real.cos (θ l - θ j)) *
              (2 * (ω i - ω j)) ≤
        8 * m * K * maxWeight A * Real.sin α * ∑ i : Fin N, ∑ j : Fin N, |ω i - ω j| := by
      have hmul := mul_le_mul_of_nonneg_left (double_sum_cos_diff_mul_le hA θ ω)
        (by positivity : 0 ≤ (2 * m * K / (N : ℝ)) * Real.sin α)
      refine hmul.trans ?_
      have hsimp : (2 * m * K / (N : ℝ)) * Real.sin α *
          ((N : ℝ) * (4 * maxWeight A * ∑ i : Fin N, ∑ j : Fin N, |ω i - ω j|)) =
          8 * m * K * maxWeight A * Real.sin α * ∑ i : Fin N, ∑ j : Fin N, |ω i - ω j| := by
        field_simp [hN_real.ne']
        ring
      exact hsimp.le
    have hterm : ∀ i j : Fin N,
        8 * m * K * maxWeight A * Real.sin α * |ω i - ω j| ≤
          48 * m * K ^ 2 * maxWeight A ^ 2 * Real.sin α ^ 2 + (m / 3) * (ω i - ω j) ^ 2 := by
      intro i j
      have hsq0 : 24 * K * maxWeight A * Real.sin α * |ω i - ω j| ≤
          144 * K ^ 2 * maxWeight A ^ 2 * Real.sin α ^ 2 + (ω i - ω j) ^ 2 := by
        have hsq := sq_nonneg (12 * K * maxWeight A * Real.sin α - |ω i - ω j|)
        have habs : |ω i - ω j| ^ 2 = (ω i - ω j) ^ 2 := sq_abs _
        nlinarith
      have hmul_m := mul_le_mul_of_nonneg_left hsq0 (div_nonneg hm.le (by norm_num : (0 : ℝ) ≤ 3))
      linarith
    have hstep2 :
        8 * m * K * maxWeight A * Real.sin α * ∑ i : Fin N, ∑ j : Fin N, |ω i - ω j| ≤
        48 * (N : ℝ) ^ 2 * m * K ^ 2 * maxWeight A ^ 2 * Real.sin α ^ 2 +
        (m / 3) * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 := by
      calc 8 * m * K * maxWeight A * Real.sin α * ∑ i : Fin N, ∑ j : Fin N, |ω i - ω j|
          = ∑ i : Fin N, ∑ j : Fin N, 8 * m * K * maxWeight A * Real.sin α * |ω i - ω j| := by
            simp only [Finset.mul_sum]
        _ ≤ ∑ i : Fin N, ∑ j : Fin N,
              (48 * m * K ^ 2 * maxWeight A ^ 2 * Real.sin α ^ 2 + (m / 3) * (ω i - ω j) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
        _ = 48 * (N : ℝ) ^ 2 * m * K ^ 2 * maxWeight A ^ 2 * Real.sin α ^ 2 +
            (m / 3) * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
            ring
    exact hstep1.trans hstep2

/-- Symmetric index-exchange and Young's inequality bound on the sine-coupling sum paired with
$2(\omega_i - \omega_j)$ on a symmetric nonnegative weighted network. -/
theorem freq_cos_coupling_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A) {m K α : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα_pos : 0 < α) (hα_lt : α < Real.pi / 2)
    (θ ω : Fin N → ℝ) :
    (2 * m * K / (N : ℝ)) * Real.cos α *
      ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        (A i l * Real.sin (θ l - θ i) - A j l * Real.sin (θ l - θ j)) *
          (2 * (ω i - ω j)) ≤
      12 * m * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2 *
        ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) ^ 2 +
      (m / 3) * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 := by
  have hcos : 0 < Real.cos α := cos_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hred := triple_sum_antisymm_eq hA hN (fun l i ↦ Real.sin (θ l - θ i))
      (fun i j ↦ by rw [← Real.sin_neg]; ring_nf) ω
    have hlhs_eq :
        (2 * m * K / (N : ℝ)) * Real.cos α *
          ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
            (A i l * Real.sin (θ l - θ i) - A j l * Real.sin (θ l - θ j)) *
              (2 * (ω i - ω j)) =
        -4 * m * K * Real.cos α *
          ∑ i : Fin N, ∑ j : Fin N, A j i * Real.sin (θ i - θ j) * (ω i - ω j) := by
      have h1 : (2 * m * K / (N : ℝ)) * Real.cos α *
          ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
            (A i l * Real.sin (θ l - θ i) - A j l * Real.sin (θ l - θ j)) *
              (2 * (ω i - ω j)) =
          2 * m * K * Real.cos α * ((1 / (N : ℝ)) *
            ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
              (A i l * Real.sin (θ l - θ i) - A j l * Real.sin (θ l - θ j)) *
                (2 * (ω i - ω j))) := by ring
      rw [h1, hred]
      ring
    rw [hlhs_eq]
    have hterm : ∀ i j : Fin N,
        -4 * m * K * Real.cos α * (A j i * Real.sin (θ i - θ j) * (ω i - ω j)) ≤
          12 * m * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2 * (θ i - θ j) ^ 2 +
            (m / 3) * (ω i - ω j) ^ 2 := by
      intro i j
      have habs : |A j i * Real.sin (θ i - θ j) * (ω i - ω j)| ≤
          maxWeight A * (|θ i - θ j| * |ω i - ω j|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hA.nonneg j i)]
        have hsin_le : |Real.sin (θ i - θ j)| ≤ |θ i - θ j| := Real.abs_sin_le_abs
        calc A j i * |Real.sin (θ i - θ j)| * |ω i - ω j|
            ≤ maxWeight A * |θ i - θ j| * |ω i - ω j| := by
              gcongr
              · exact maxWeight_nonneg A
              · exact weight_le_maxWeight hA j i
          _ = maxWeight A * (|θ i - θ j| * |ω i - ω j|) := by ring
      have hcoef : 0 ≤ 4 * m * K * Real.cos α := by positivity
      have h1 : -4 * m * K * Real.cos α * (A j i * Real.sin (θ i - θ j) * (ω i - ω j)) ≤
          4 * m * K * maxWeight A * Real.cos α * (|θ i - θ j| * |ω i - ω j|) := by
        calc -4 * m * K * Real.cos α * (A j i * Real.sin (θ i - θ j) * (ω i - ω j))
            = (4 * m * K * Real.cos α) * (-(A j i * Real.sin (θ i - θ j) * (ω i - ω j))) := by
              ring
          _ ≤ (4 * m * K * Real.cos α) * |A j i * Real.sin (θ i - θ j) * (ω i - ω j)| :=
              mul_le_mul_of_nonneg_left (neg_le_abs _) hcoef
          _ ≤ (4 * m * K * Real.cos α) * (maxWeight A * (|θ i - θ j| * |ω i - ω j|)) :=
              mul_le_mul_of_nonneg_left habs hcoef
          _ = 4 * m * K * maxWeight A * Real.cos α * (|θ i - θ j| * |ω i - ω j|) := by ring
      have hsq0 : 12 * K * maxWeight A * Real.cos α * (|θ i - θ j| * |ω i - ω j|) ≤
          36 * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2 * (θ i - θ j) ^ 2 + (ω i - ω j) ^ 2 := by
        have hsq := sq_nonneg (6 * K * maxWeight A * Real.cos α * |θ i - θ j| - |ω i - ω j|)
        have hexp : (6 * K * maxWeight A * Real.cos α * |θ i - θ j| - |ω i - ω j|) ^ 2 =
            36 * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2 * |θ i - θ j| ^ 2 -
            12 * K * maxWeight A * Real.cos α * (|θ i - θ j| * |ω i - ω j|) +
            |ω i - ω j| ^ 2 := by ring
        rw [hexp, sq_abs, sq_abs] at hsq
        linarith
      have hmul_m := mul_le_mul_of_nonneg_left hsq0 (div_nonneg hm.le (by norm_num : (0 : ℝ) ≤ 3))
      linarith
    calc -4 * m * K * Real.cos α *
          ∑ i : Fin N, ∑ j : Fin N, A j i * Real.sin (θ i - θ j) * (ω i - ω j)
        = ∑ i : Fin N, ∑ j : Fin N,
            -4 * m * K * Real.cos α * (A j i * Real.sin (θ i - θ j) * (ω i - ω j)) := by
          simp only [Finset.mul_sum]
      _ ≤ ∑ i : Fin N, ∑ j : Fin N,
            (12 * m * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2 * (θ i - θ j) ^ 2 +
              (m / 3) * (ω i - ω j) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = 12 * m * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2 *
            ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) ^ 2 +
          (m / 3) * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-! ### Right-Derivative of Phase Energy and Global Differential Inequality -/

private lemma phaseEnergy_deriv_algebra_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {m K α : ℝ} (hm : m ≠ 0) (Ω θ ω : Fin N → ℝ) :
    let a : Fin N → ℝ := fun i ↦
      (Ω i + (K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.sin (θ l - θ i + α) - ω i) / m
    2 * m * ∑ i : Fin N, ∑ j : Fin N, ((ω i - ω j) * (ω i - ω j) + (θ i - θ j) * (a i - a j)) +
      (1 - m * Real.sqrt K) * ∑ i : Fin N, ∑ j : Fin N, (2 * (θ i - θ j) * (ω i - ω j)) +
      2 * m ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (2 * (ω i - ω j) * (a i - a j)) =
      ∑ i : Fin N, ∑ j : Fin N, (Ω i - Ω j) * (2 * (θ i - θ j)) +
      (K / (N : ℝ)) * Real.sin α *
        ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.cos (θ l - θ i) - A j l * Real.cos (θ l - θ j)) * (2 * (θ i - θ j)) +
      (K / (N : ℝ)) * Real.cos α *
        ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.sin (θ l - θ i) - A j l * Real.sin (θ l - θ j)) * (2 * (θ i - θ j)) +
      ∑ i : Fin N, ∑ j : Fin N, 4 * m * (Ω i - Ω j) * (ω i - ω j) +
      (2 * m * K / (N : ℝ)) * Real.sin α *
        ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.cos (θ l - θ i) - A j l * Real.cos (θ l - θ j)) * (2 * (ω i - ω j)) +
      (2 * m * K / (N : ℝ)) * Real.cos α *
        ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.sin (θ l - θ i) - A j l * Real.sin (θ l - θ j)) * (2 * (ω i - ω j)) -
      2 * m * Real.sqrt K * ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) * (ω i - ω j) -
      2 * m * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 := by
  intro a
  have hma : ∀ i j : Fin N,
      m * (a i - a j) =
        (Ω i - Ω j) - (ω i - ω j) +
        (K / (N : ℝ)) * Real.sin α *
          ∑ l : Fin N, (A i l * Real.cos (θ l - θ i) - A j l * Real.cos (θ l - θ j)) +
        (K / (N : ℝ)) * Real.cos α *
          ∑ l : Fin N, (A i l * Real.sin (θ l - θ i) - A j l * Real.sin (θ l - θ j)) := by
    intro i j
    have hsin_exp : ∀ p l : Fin N,
        A p l * Real.sin (θ l - θ p + α) =
          Real.sin α * (A p l * Real.cos (θ l - θ p)) +
          Real.cos α * (A p l * Real.sin (θ l - θ p)) := fun p l ↦ by
      rw [Real.sin_add]
      ring
    have hsum_diff :
        ∑ l : Fin N, A i l * Real.sin (θ l - θ i + α) -
        ∑ l : Fin N, A j l * Real.sin (θ l - θ j + α) =
        Real.sin α * ∑ l : Fin N, (A i l * Real.cos (θ l - θ i) - A j l * Real.cos (θ l - θ j)) +
        Real.cos α * ∑ l : Fin N,
          (A i l * Real.sin (θ l - θ i) - A j l * Real.sin (θ l - θ j)) := by
      simp_rw [hsin_exp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      ring
    have hm1 : m * (a i - a j) =
        (Ω i - Ω j) - (ω i - ω j) +
        (K / (N : ℝ)) * (∑ l : Fin N, A i l * Real.sin (θ l - θ i + α) -
          ∑ l : Fin N, A j l * Real.sin (θ l - θ j + α)) := by
      simp only [a]
      field_simp [hm]
      ring
    rw [hm1, hsum_diff]
    ring
  have hpart : ∀ v : Fin N → ℝ,
      ∑ i : Fin N, ∑ j : Fin N, m * (a i - a j) * (2 * (v i - v j)) =
      ∑ i : Fin N, ∑ j : Fin N, (Ω i - Ω j) * (2 * (v i - v j)) -
      2 * ∑ i : Fin N, ∑ j : Fin N, (v i - v j) * (ω i - ω j) +
      (K / (N : ℝ)) * Real.sin α *
        ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.cos (θ l - θ i) - A j l * Real.cos (θ l - θ j)) * (2 * (v i - v j)) +
      (K / (N : ℝ)) * Real.cos α *
        ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.sin (θ l - θ i) - A j l * Real.sin (θ l - θ j)) * (2 * (v i - v j)) := by
    intro v
    have hpt : ∀ i j : Fin N,
        m * (a i - a j) * (2 * (v i - v j)) =
          (Ω i - Ω j) * (2 * (v i - v j)) - 2 * ((v i - v j) * (ω i - ω j)) +
          (K / (N : ℝ)) * Real.sin α *
            ∑ l : Fin N,
              (A i l * Real.cos (θ l - θ i) - A j l * Real.cos (θ l - θ j)) * (2 * (v i - v j)) +
          (K / (N : ℝ)) * Real.cos α *
            ∑ l : Fin N,
              (A i l * Real.sin (θ l - θ i) - A j l * Real.sin (θ l - θ j)) *
                (2 * (v i - v j)) := fun i j ↦ by
      rw [hma i j]; simp_rw [← Finset.sum_mul]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hω_sq : ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) * (ω i - ω j) =
      ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 := by
    congr 1; ext i; congr 1; ext j; ring
  have hω_nat : 2 * m * ∑ i : Fin N, ∑ j : Fin N, (Ω i - Ω j) * (2 * (ω i - ω j)) =
      ∑ i : Fin N, ∑ j : Fin N, 4 * m * (Ω i - Ω j) * (ω i - ω j) := by
    simp only [Finset.mul_sum]; congr 1; ext i; congr 1; ext j; ring
  have hcombine :
      2 * m * ∑ i : Fin N, ∑ j : Fin N, ((ω i - ω j) * (ω i - ω j) + (θ i - θ j) * (a i - a j)) +
      (1 - m * Real.sqrt K) * ∑ i : Fin N, ∑ j : Fin N, (2 * (θ i - θ j) * (ω i - ω j)) +
      2 * m ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (2 * (ω i - ω j) * (a i - a j)) =
      2 * m * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 +
      ∑ i : Fin N, ∑ j : Fin N, m * (a i - a j) * (2 * (θ i - θ j)) +
      (2 - 2 * m * Real.sqrt K) * ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) * (ω i - ω j) +
      2 * m * ∑ i : Fin N, ∑ j : Fin N, m * (a i - a j) * (2 * (ω i - ω j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1; ext i; congr 1; ext j; ring
  rw [hcombine, hpart θ, hpart ω, hω_sq]
  linear_combination hω_nat

/-- Exact right-hand derivative of the phase energy functional
$s \mapsto \mathcal{E}_1(\theta(s), \omega(s))$ on $[0, \infty)$ along a solution of the
second-order inertial frustrated Kuramoto system with $m \ne 0$. -/
theorem hasDerivWithinAt_phaseEnergy {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {m K α : ℝ} (hm : m ≠ 0) {Ω : Fin N → ℝ} {θ ω : ℝ → Fin N → ℝ}
    (hsol : IsInertialKuramotoSol A m K α Ω θ ω) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ phaseEnergy m K (θ s) (ω s))
      (∑ i : Fin N, ∑ j : Fin N,
          (Ω i - Ω j) * (2 * (θ t i - θ t j)) +
        (K / (N : ℝ)) * Real.sin α *
          ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
            (A i l * Real.cos (θ t l - θ t i) - A j l * Real.cos (θ t l - θ t j)) *
              (2 * (θ t i - θ t j)) +
        (K / (N : ℝ)) * Real.cos α *
          ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
            (A i l * Real.sin (θ t l - θ t i) - A j l * Real.sin (θ t l - θ t j)) *
              (2 * (θ t i - θ t j)) +
        ∑ i : Fin N, ∑ j : Fin N, 4 * m * (Ω i - Ω j) * (ω t i - ω t j) +
        (2 * m * K / (N : ℝ)) * Real.sin α *
          ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
            (A i l * Real.cos (θ t l - θ t i) - A j l * Real.cos (θ t l - θ t j)) *
              (2 * (ω t i - ω t j)) +
        (2 * m * K / (N : ℝ)) * Real.cos α *
          ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
            (A i l * Real.sin (θ t l - θ t i) - A j l * Real.sin (θ t l - θ t j)) *
              (2 * (ω t i - ω t j)) -
        2 * m * Real.sqrt K * ∑ i : Fin N, ∑ j : Fin N, (θ t i - θ t j) * (ω t i - ω t j) -
        2 * m * ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) ^ 2)
      (Set.Ici 0) t := by
  rw [isInertialKuramotoSol_iff] at hsol
  let a : Fin N → ℝ := fun i ↦
    (Ω i + (K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.sin (θ t l - θ t i + α) - ω t i) / m
  have hE_deriv : HasDerivWithinAt (fun s ↦ phaseEnergy m K (θ s) (ω s))
      (2 * m * ∑ i : Fin N, ∑ j : Fin N,
          ((ω t i - ω t j) * (ω t i - ω t j) + (θ t i - θ t j) * (a i - a j)) +
        (1 - m * Real.sqrt K) * ∑ i : Fin N, ∑ j : Fin N, (2 * (θ t i - θ t j) * (ω t i - ω t j)) +
        2 * m ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (2 * (ω t i - ω t j) * (a i - a j)))
      (Set.Ici 0) t := by
    simp only [phaseEnergy_def]
    have h1 : HasDerivWithinAt (fun s ↦ ∑ i : Fin N, ∑ j : Fin N, (θ s i - θ s j) * (ω s i - ω s j))
        (∑ i : Fin N, ∑ j : Fin N,
          ((ω t i - ω t j) * (ω t i - ω t j) + (θ t i - θ t j) * (a i - a j))) (Set.Ici 0) t := by
      refine HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦ ?_
      exact ((hsol t ht i).1.fun_sub (hsol t ht j).1).mul ((hsol t ht i).2.fun_sub (hsol t ht j).2)
    have h2 : HasDerivWithinAt (fun s ↦ ∑ i : Fin N, ∑ j : Fin N, (θ s i - θ s j) ^ 2)
        (∑ i : Fin N, ∑ j : Fin N, (2 * (θ t i - θ t j) * (ω t i - ω t j))) (Set.Ici 0) t := by
      refine HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦ ?_
      exact (((hsol t ht i).1.fun_sub (hsol t ht j).1).pow 2).congr_deriv (by ring)
    have h3 : HasDerivWithinAt (fun s ↦ ∑ i : Fin N, ∑ j : Fin N, (ω s i - ω s j) ^ 2)
        (∑ i : Fin N, ∑ j : Fin N, (2 * (ω t i - ω t j) * (a i - a j))) (Set.Ici 0) t := by
      refine HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦ ?_
      exact (((hsol t ht i).2.fun_sub (hsol t ht j).2).pow 2).congr_deriv (by ring)
    exact ((h1.const_mul (2 * m)).add (h2.const_mul (1 - m * Real.sqrt K))).add
      (h3.const_mul (2 * m ^ 2))
  exact hE_deriv.congr_deriv (phaseEnergy_deriv_algebra_eq A hm Ω (θ t) (ω t))

private lemma phaseEnergy_derivWithin_le_of_pairDiam_lt {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    (hconn : (WeightedGraph.loopFreeSupportGraph A hA).Connected)
    {m K α D₀ D_inf : ℝ} {Ω θ₀ ω₀ : Fin N → ℝ}
    (hP : PhaseBoundAssumption A hA m K α D₀ D_inf Ω θ₀ ω₀)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol A m K α Ω θ ω)
    {t : ℝ} (ht : 0 ≤ t) (hDt : pairDiam (θ t) < D₀) :
    derivWithin (fun s ↦ phaseEnergy m K (θ s) (ω s)) (Set.Ici 0) t ≤
      Real.sqrt K * phaseBoundConst A hA m K α D₀ Ω -
        Real.sqrt K * phaseEnergy m K (θ t) (ω t) := by
  have hderiv := (hasDerivWithinAt_phaseEnergy hP.hm_pos.ne' hsol ht).derivWithin
    (uniqueDiffOn_Ici 0 t ht)
  rw [hderiv]
  have hE1 := phase_natFreq_coupling_le hA hconn hP.hK_pos hP.hα_pos hP.hα_lt
    hP.hD0_pos hP.hD0_lt Ω (θ t)
  have hE2 := phase_sin_frustration_le hA hconn hP.hK_pos hP.hα_pos hP.hα_lt
    hP.hD0_pos hP.hD0_lt (θ t)
  have hE3 := phase_cos_coupling_le hA hconn hP.hK_pos hP.hα_pos hP.hα_lt
    hP.hD0_pos hP.hD0_lt hDt
  simp only [sq_abs] at hE3
  have hF1 := freq_natFreq_coupling_le hP.hm_pos Ω (ω t)
  have hF2 := freq_sin_frustration_le hA hP.hm_pos hP.hK_pos hP.hα_pos hP.hα_lt (θ t) (ω t)
  have hF3 := freq_cos_coupling_le hA hP.hm_pos hP.hK_pos hP.hα_pos hP.hα_lt (θ t) (ω t)
  have hK : 0 < K := hP.hK_pos
  have hD0 : 0 < D₀ := hP.hD0_pos
  have hal : 0 < minWeight A := hP.minWeight_pos
  have hau : 0 < maxWeight A := hP.maxWeight_pos
  have hcos : 0 < Real.cos α := cos_pos_of_pos_of_lt_pi_div_two hP.hα_pos hP.hα_lt
  have hsin : 0 < Real.sin D₀ := Real.sin_pos_of_pos_of_lt_pi hD0 hP.hD0_lt
  have hden : 0 < 1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ) :=
    one_add_graphDiam_mul_complEdgeCard_pos A hA
  have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hcoef1 : 12 * m * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2 ≤
      (1 / 3 : ℝ) * K * minWeight A * Real.cos α * (Real.sin D₀ / D₀) * graphLambda A hA := by
    have hfac1 : 0 ≤ minWeight A /
        (maxWeight A ^ 2 * (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ)) * Real.cos α) :=
      div_nonneg hal.le (mul_nonneg (mul_nonneg (sq_nonneg _) hden.le) hcos.le)
    have hmK1 : m * K < (minWeight A /
        (maxWeight A ^ 2 * (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ)) * Real.cos α)) *
        (Real.sin D₀ / (36 * D₀)) :=
      hP.hmK.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hfac1)
    have hmul := mul_le_mul_of_nonneg_left hmK1.le
      (by positivity : 0 ≤ 12 * K * maxWeight A ^ 2 * Real.cos α ^ 2)
    rw [graphLambda_def]
    have heq : 12 * K * maxWeight A ^ 2 * Real.cos α ^ 2 *
        ((minWeight A /
          (maxWeight A ^ 2 * (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ)) * Real.cos α)) *
          (Real.sin D₀ / (36 * D₀))) =
        (1 / 3 : ℝ) * K * minWeight A * Real.cos α * (Real.sin D₀ / D₀) *
          (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ))⁻¹ := by
      field_simp [hau.ne', hden.ne', hcos.ne', hP.hD0_pos.ne']
      ring
    linarith
  have hcoef2 : Real.sqrt K * (1 - m * Real.sqrt K) ≤
      K * minWeight A * Real.cos α * (Real.sin D₀ / D₀) * graphLambda A hA := by
    have hfac2 : 0 ≤
        (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ)) / (minWeight A * Real.cos α) :=
      div_nonneg hden.le (mul_nonneg hal.le hcos.le)
    have hK1 : ((1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ)) / (minWeight A * Real.cos α)) *
        (D₀ / Real.sin D₀) < Real.sqrt K :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hfac2).trans_lt hP.hK_large
    have h1 : 1 < Real.sqrt K * minWeight A * Real.cos α * (Real.sin D₀ / D₀) *
        graphLambda A hA := by
      rw [graphLambda_def]
      have hpos : 0 < minWeight A * Real.cos α * (Real.sin D₀ / D₀) *
          (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ))⁻¹ := by positivity
      have hmul := mul_lt_mul_of_pos_right hK1 hpos
      have hlhs :
          ((1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ)) / (minWeight A * Real.cos α)) *
            (D₀ / Real.sin D₀) *
            (minWeight A * Real.cos α * (Real.sin D₀ / D₀) *
              (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ))⁻¹) = 1 := by
        field_simp [hal.ne', hcos.ne', hsin.ne', hP.hD0_pos.ne', hden.ne']
      linarith
    have h1' : 1 - m * Real.sqrt K ≤
        Real.sqrt K * minWeight A * Real.cos α * (Real.sin D₀ / D₀) * graphLambda A hA := by
      have hm_sqrtK_pos : 0 < m * Real.sqrt K := mul_pos hP.hm_pos hsqrtK_pos
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1' hsqrtK_pos.le
    have hrhs : Real.sqrt K *
        (Real.sqrt K * minWeight A * Real.cos α * (Real.sin D₀ / D₀) * graphLambda A hA) =
        K * minWeight A * Real.cos α * (Real.sin D₀ / D₀) * graphLambda A hA := by
      calc Real.sqrt K *
            (Real.sqrt K * minWeight A * Real.cos α * (Real.sin D₀ / D₀) * graphLambda A hA)
          = (Real.sqrt K * Real.sqrt K) *
              (minWeight A * Real.cos α * (Real.sin D₀ / D₀) * graphLambda A hA) := by ring
        _ = K * minWeight A * Real.cos α * (Real.sin D₀ / D₀) * graphLambda A hA := by
            rw [Real.mul_self_sqrt hP.hK_pos.le]; ring
    rwa [hrhs] at hmul
  have hcoef3 : 2 * m ^ 2 * Real.sqrt K ≤ m := by
    nlinarith [hP.hm_sqrtK, hP.hm_pos]
  have hC1_eq : Real.sqrt K * phaseBoundConst A hA m K α D₀ Ω =
      (3 * (1 + (complEdgeCard A : ℝ) * (graphDiam A hA : ℝ)) * D₀ /
          (K * minWeight A * Real.cos α * Real.sin D₀) + 12 * m) * natFreqSpread Ω +
      (12 * (N : ℝ) ^ 2 * K * maxWeight A ^ 2 * Real.sin α ^ 2 *
          (1 + (complEdgeCard A : ℝ) * (graphDiam A hA : ℝ)) * D₀) /
          (minWeight A * Real.cos α * Real.sin D₀) +
      48 * (N : ℝ) ^ 2 * m * K ^ 2 * maxWeight A ^ 2 * Real.sin α ^ 2 := by
    rw [phaseBoundConst_eq_sqrt A hA m hP.hK_pos.le α D₀ Ω]
    field_simp [hsqrtK_pos.ne', hP.hK_pos.ne', hal.ne', hcos.ne', hsin.ne']
    rw [Real.sq_sqrt hP.hK_pos.le]
    ring
  have hsumθ_nonneg : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (θ t i - θ t j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsumω_nonneg : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden_comm :
      (1 : ℝ) / (1 + (complEdgeCard A : ℝ) * (graphDiam A hA : ℝ)) = graphLambda A hA := by
    rw [graphLambda_def, one_div, mul_comm]
  have hden_comm' :
      (1 : ℝ) / (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ)) = graphLambda A hA := by
    rw [graphLambda_def, one_div]
  rw [hden_comm] at hE1
  rw [hden_comm'] at hE2
  rw [phaseEnergy_def, hC1_eq]
  have hb1 := mul_le_mul_of_nonneg_right hcoef1 hsumθ_nonneg
  have hb2 := mul_le_mul_of_nonneg_right hcoef2 hsumθ_nonneg
  have hb3 := mul_le_mul_of_nonneg_right hcoef3 hsumω_nonneg
  linarith [hE1, hE2, hE3, hF1, hF2, hF3, hb1, hb2, hb3]

private lemma pairDiam_lt_of_phaseEnergy_lt {N : ℕ} {m K D₀ : ℝ}
    (hm_sqrtK : m * Real.sqrt K < 1 / 8) (hD0_pos : 0 < D₀) (θ ω : Fin N → ℝ)
    (hV : phaseEnergy m K θ ω < (1 / 8) * D₀ ^ 2) :
    pairDiam θ < D₀ := by
  have hge := phaseEnergy_ge hm_sqrtK θ ω
  have h1 : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hV_nonneg : 0 ≤ 8 * phaseEnergy m K θ ω := by nlinarith [sq_nonneg m]
  calc pairDiam θ
      ≤ Real.sqrt (8 * phaseEnergy m K θ ω) := pairDiam_le_sqrt_eight_phaseEnergy hm_sqrtK θ ω
    _ < Real.sqrt (D₀ ^ 2) := Real.sqrt_lt_sqrt hV_nonneg (by linarith)
    _ = D₀ := Real.sqrt_sq hD0_pos.le

/-- Under `PhaseBoundAssumption` on a connected symmetric weighted network, any solution
$(\theta, \omega)$ starting at $(\theta_0, \omega_0)$ satisfies $\mathcal{E}_1(t) < \frac{1}{8}
D_0^2$, $D(\theta(t)) < D_0$, and the right-hand Gronwall differential inequality
$$D^+ \mathcal{E}_1(t) \le \sqrt{K} C_1 - \sqrt{K} \mathcal{E}_1(t)$$
for all $t \ge 0$. -/
theorem phaseEnergy_derivWithin_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    (hconn : (WeightedGraph.loopFreeSupportGraph A hA).Connected)
    {m K α D₀ D_inf : ℝ} {Ω θ₀ ω₀ : Fin N → ℝ}
    (hP : PhaseBoundAssumption A hA m K α D₀ D_inf Ω θ₀ ω₀)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol A m K α Ω θ ω)
    (hinit : IsInertialKuramotoInit θ ω θ₀ ω₀) :
    ∀ t ≥ 0,
      phaseEnergy m K (θ t) (ω t) < (1 / 8) * D₀ ^ 2 ∧
      pairDiam (θ t) < D₀ ∧
      derivWithin (fun s ↦ phaseEnergy m K (θ s) (ω s)) (Set.Ici 0) t ≤
        Real.sqrt K * phaseBoundConst A hA m K α D₀ Ω -
          Real.sqrt K * phaseEnergy m K (θ t) (ω t) := by
  rw [isInertialKuramotoInit_iff] at hinit
  let V : ℝ → ℝ := fun s ↦ phaseEnergy m K (θ s) (ω s)
  let B : ℝ := (1 / 8 : ℝ) * D₀ ^ 2
  have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hP.hK_pos
  have hV0 : V 0 < B := by
    simp only [V, B, hinit.1, hinit.2]
    exact hP.hE1_init
  have hVd0 : ∀ s ≥ 0, HasDerivWithinAt V (derivWithin V (Set.Ici 0) s) (Set.Ici 0) s := by
    intro s hs
    have hd := hasDerivWithinAt_phaseEnergy hP.hm_pos.ne' hsol hs
    exact hd.congr_deriv (hd.derivWithin (uniqueDiffOn_Ici 0 s hs)).symm
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    fun s hs ↦ (hVd0 s hs).continuousWithinAt
  have hC1_lt : phaseBoundConst A hA m K α D₀ Ω < B := by
    have hsq : D_inf ^ 2 < D₀ ^ 2 := by nlinarith [hP.hDinf_pos, hP.hDinf_lt_D0]
    simp only [B]
    linarith [hP.hC1, sq_nonneg D_inf]
  have hV_lt_B : ∀ t ≥ 0, V t < B := by
    intro t ht
    by_contra hnot
    let S : Set ℝ := {s ∈ Set.Icc 0 t | B ≤ V s}
    have hS_closed : IsClosed S :=
      (hV_cont.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, not_lt.mp hnot⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let tstar := sInf S
    have hmem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have htstar_pos : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦ by linarith [h ▸ hmem.2, hV0]
    have hlt_before : ∀ s ∈ Set.Ico 0 tstar, V s < B := fun s hs ↦ by
      by_contra hs_ge
      exact (not_le_of_gt hs.2)
        (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hs_ge⟩)
    have hderiv_Ico : ∀ s ∈ Set.Ico 0 tstar,
        derivWithin V (Set.Ici 0) s ≤
          -Real.sqrt K * V s + Real.sqrt K * phaseBoundConst A hA m K α D₀ Ω := by
      intro s hs
      have hDs : pairDiam (θ s) < D₀ :=
        pairDiam_lt_of_phaseEnergy_lt hP.hm_sqrtK hP.hD0_pos (θ s) (ω s) (hlt_before s hs)
      linarith [phaseEnergy_derivWithin_le_of_pairDiam_lt hA hconn hP hsol hs.1 hDs]
    have hbound_Ico : ∀ s ∈ Set.Ico 0 tstar,
        V s ≤ max (V 0) (phaseBoundConst A hA m K α D₀ Ω) := by
      intro s hs
      have h := ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico_zero
        (V := V) (V' := derivWithin V (Set.Ici 0)) (T := tstar) (μ := Real.sqrt K)
        (c := Real.sqrt K * phaseBoundConst A hA m K α D₀ Ω)
        hsqrtK_pos
        (hV_cont.mono fun _ hu ↦ hu.1)
        (fun u hu ↦ (hVd0 u hu.1).mono (Set.Ici_subset_Ici.mpr hu.1))
        hderiv_Ico hs
      rw [mul_div_cancel_left₀ _ hsqrtK_pos.ne'] at h
      have hexp_pos : 0 < Real.exp (-Real.sqrt K * s) := Real.exp_pos _
      have hexp_le : Real.exp (-Real.sqrt K * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hsqrtK_pos])
      nlinarith [le_max_left (V 0) (phaseBoundConst A hA m K α D₀ Ω),
        le_max_right (V 0) (phaseBoundConst A hA m K α D₀ Ω)]
    have hcont_at : ContinuousWithinAt V (Set.Ico 0 tstar) tstar :=
      (hV_cont tstar hmem.1.1).mono fun _ hs ↦ hs.1
    have _ : (nhdsWithin tstar (Set.Ico 0 tstar)).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]
      infer_instance
    have hVtstar_le : V tstar ≤ max (V 0) (phaseBoundConst A hA m K α D₀ Ω) :=
      le_of_tendsto hcont_at (eventually_nhdsWithin_of_forall hbound_Ico)
    linarith [hmem.2, max_lt hV0 hC1_lt]
  intro t ht
  have hVt : V t < B := hV_lt_B t ht
  have hDt : pairDiam (θ t) < D₀ :=
    pairDiam_lt_of_phaseEnergy_lt hP.hm_sqrtK hP.hD0_pos (θ t) (ω t) hVt
  exact ⟨hVt, hDt, phaseEnergy_derivWithin_le_of_pairDiam_lt hA hconn hP hsol ht hDt⟩

/-- At every strictly positive time $t > 0$, the two-sided derivative of the phase energy
functional satisfies $\dot{\mathcal{E}}_1(t) \le \sqrt{K} C_1 - \sqrt{K} \mathcal{E}_1(t)$. -/
theorem phaseEnergy_deriv_le_of_pos {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    (hconn : (WeightedGraph.loopFreeSupportGraph A hA).Connected)
    {m K α D₀ D_inf : ℝ} {Ω θ₀ ω₀ : Fin N → ℝ}
    (hP : PhaseBoundAssumption A hA m K α D₀ D_inf Ω θ₀ ω₀)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol A m K α Ω θ ω)
    (hinit : IsInertialKuramotoInit θ ω θ₀ ω₀) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ phaseEnergy m K (θ s) (ω s)) t ≤
      Real.sqrt K * phaseBoundConst A hA m K α D₀ Ω -
        Real.sqrt K * phaseEnergy m K (θ t) (ω t) := by
  have hd := hasDerivWithinAt_phaseEnergy hP.hm_pos.ne' hsol ht.le
  have heq : deriv (fun s ↦ phaseEnergy m K (θ s) (ω s)) t =
      derivWithin (fun s ↦ phaseEnergy m K (θ s) (ω s)) (Set.Ici 0) t :=
    (hd.hasDerivAt (Ici_mem_nhds ht)).deriv.trans
      (hd.derivWithin (uniqueDiffOn_Ici 0 t ht.le)).symm
  rw [heq]
  exact (phaseEnergy_derivWithin_le hA hconn hP hsol hinit t ht.le).2.2

/-! ### Finite-Time Contraction into a Quarter-Circle Phase Regime -/

/-- For every time $t$ at or past the explicit threshold `phaseEntryTime`, the phase energy
satisfies $\mathcal{E}_1(\theta(t), \omega(t)) \le \frac{1}{8}(D^\infty)^2$ and the phase diameter
is confined within $D(\theta(t)) \le D^\infty$. -/
theorem pairDiam_le_of_phaseEntryTime {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    (hconn : (WeightedGraph.loopFreeSupportGraph A hA).Connected)
    {m K α D₀ D_inf : ℝ} {Ω θ₀ ω₀ : Fin N → ℝ}
    (hP : PhaseBoundAssumption A hA m K α D₀ D_inf Ω θ₀ ω₀)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol A m K α Ω θ ω)
    (hinit : IsInertialKuramotoInit θ ω θ₀ ω₀) :
    ∀ t ≥ phaseEntryTime m K D_inf θ₀ ω₀,
      phaseEnergy m K (θ t) (ω t) ≤ (1 / 8) * D_inf ^ 2 ∧
      pairDiam (θ t) ≤ D_inf := by
  rw [isInertialKuramotoInit_iff] at hinit
  let V : ℝ → ℝ := fun s ↦ phaseEnergy m K (θ s) (ω s)
  have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hP.hK_pos
  have hdyn := phaseEnergy_derivWithin_le hA hconn hP hsol
    ((isInertialKuramotoInit_iff θ ω θ₀ ω₀).mpr hinit)
  have hVd0 : ∀ s ≥ 0, HasDerivWithinAt V (derivWithin V (Set.Ici 0) s) (Set.Ici 0) s := by
    intro s hs
    have hd := hasDerivWithinAt_phaseEnergy hP.hm_pos.ne' hsol hs
    exact hd.congr_deriv (hd.derivWithin (uniqueDiffOn_Ici 0 s hs)).symm
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    fun s hs ↦ (hVd0 s hs).continuousWithinAt
  have hV0_eq : V 0 = phaseEnergy m K θ₀ ω₀ := by simp only [V, hinit.1, hinit.2]
  intro t ht_entry
  have ht0 : 0 ≤ t := (phaseEntryTime_nonneg m K D_inf θ₀ ω₀).trans ht_entry
  have hgron := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg
    (V := V) (V' := derivWithin V (Set.Ici 0)) (μ := Real.sqrt K)
    (c := Real.sqrt K * phaseBoundConst A hA m K α D₀ Ω)
    hsqrtK_pos hV_cont
    (fun s hs ↦ (hVd0 s hs).mono (Set.Ici_subset_Ici.mpr hs))
    (fun s hs ↦ by linarith [(hdyn s hs).2.2]) ht0
  rw [mul_div_cancel_left₀ _ hsqrtK_pos.ne'] at hgron
  have hexp_pos : 0 < Real.exp (-Real.sqrt K * t) := Real.exp_pos _
  have hexp_le : Real.exp (-Real.sqrt K * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  let δ : ℝ := (1 / 16 : ℝ) * D_inf ^ 2
  have hδ_pos : 0 < δ := by simp only [δ]; exact mul_pos (by norm_num) (sq_pos_of_pos hP.hDinf_pos)
  have hVt_aff : V t ≤ δ + (V 0 - δ) * Real.exp (-Real.sqrt K * t) := by
    have hC1 : phaseBoundConst A hA m K α D₀ Ω < δ := hP.hC1
    nlinarith
  have hVt_le : V t ≤ (1 / 8) * D_inf ^ 2 := by
    by_cases hsmall : V 0 ≤ (1 / 8) * D_inf ^ 2
    · simp only [δ] at hVt_aff
      nlinarith
    · push Not at hsmall
      rw [phaseEntryTime_def] at ht_entry
      have hdiv_le : (V 0 - 2 * δ) / (Real.sqrt K * δ) ≤ t := by
        have hmax := (max_le_iff.mp ht_entry).2
        rw [← hV0_eq] at hmax
        convert hmax using 2 <;> simp only [δ] <;> ring
      have hmul_le : V 0 - 2 * δ ≤ Real.sqrt K * t * δ := by
        have hpos : 0 < Real.sqrt K * δ := mul_pos hsqrtK_pos hδ_pos
        have h := (div_le_iff₀ hpos).mp hdiv_le
        linarith
      have hexp_ge : V 0 - δ ≤ Real.exp (Real.sqrt K * t) * δ := by
        have h1 : Real.sqrt K * t + 1 ≤ Real.exp (Real.sqrt K * t) :=
          Real.add_one_le_exp (Real.sqrt K * t)
        nlinarith
      have hprod_le : (V 0 - δ) * Real.exp (-Real.sqrt K * t) ≤ δ := by
        have hm := mul_le_mul_of_nonneg_right hexp_ge hexp_pos.le
        have hexp_cancel :
            Real.exp (Real.sqrt K * t) * δ * Real.exp (-Real.sqrt K * t) = δ := by
          calc Real.exp (Real.sqrt K * t) * δ * Real.exp (-Real.sqrt K * t)
              = δ * (Real.exp (Real.sqrt K * t) * Real.exp (-Real.sqrt K * t)) := by ring
            _ = δ * Real.exp (Real.sqrt K * t + -Real.sqrt K * t) := by rw [← Real.exp_add]
            _ = δ := by simp
        linarith
      have h2δ : (1 / 8 : ℝ) * D_inf ^ 2 = 2 * δ := by simp only [δ]; ring
      linarith
  refine ⟨hVt_le, ?_⟩
  calc pairDiam (θ t)
      ≤ Real.sqrt (8 * V t) := pairDiam_le_sqrt_eight_phaseEnergy hP.hm_sqrtK (θ t) (ω t)
    _ ≤ Real.sqrt (D_inf ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = D_inf := Real.sqrt_sq hP.hDinf_pos.le

/-- Under `PhaseBoundAssumption` on a connected symmetric weighted network, there exists a finite
time $t_* \ge 0$ after which the oscillator phase diameter satisfies $D(\theta(t)) \le D^\infty$
for all $t \ge t_*$. -/
theorem exists_time_pairDiam_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    (hconn : (WeightedGraph.loopFreeSupportGraph A hA).Connected)
    {m K α D₀ D_inf : ℝ} {Ω θ₀ ω₀ : Fin N → ℝ}
    (hP : PhaseBoundAssumption A hA m K α D₀ D_inf Ω θ₀ ω₀)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol A m K α Ω θ ω)
    (hinit : IsInertialKuramotoInit θ ω θ₀ ω₀) :
    ∃ t_star ≥ 0, ∀ t ≥ t_star, pairDiam (θ t) ≤ D_inf :=
  ⟨phaseEntryTime m K D_inf θ₀ ω₀, phaseEntryTime_nonneg m K D_inf θ₀ ω₀,
    fun t ht ↦ (pairDiam_le_of_phaseEntryTime hA hconn hP hsol hinit t ht).2⟩

end Papers.arxiv_2404_18487
