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
# Inertial Frustrated Kuramoto Model: Frequency Coupling Estimates and Energy Dissipation

Frequency-level and acceleration-level coupling bounds on quarter-circle phase configurations,
exact right-hand differentiation of the frequency energy functional $\mathcal{E}_2$, and
exponential decay of $\mathcal{E}_2(t)$ and the frequency diameter $D(\omega(t))$ along
trajectories of the differentiated frequency-acceleration dynamics, formalized from Tingting Zhu
and Xiongtao Zhang, *Exponential synchronization of the Kuramoto model with inertia and
frustration under locally coupled network* (`arXiv:2404.18487v1`).

## Main declarations

- **Frequency-level coupling estimates**: `Papers.arxiv_2404_18487.freq_sin_coupling_le`,
  `Papers.arxiv_2404_18487.freq_cos_coupling_le_of_pairDiam_le`.
- **Acceleration-level coupling estimates**: `Papers.arxiv_2404_18487.accel_sin_coupling_le`,
  `Papers.arxiv_2404_18487.accel_cos_coupling_le`.
- **Frequency energy derivative and exponential dissipation**:
  `Papers.arxiv_2404_18487.hasDerivWithinAt_freqEnergy`,
  `Papers.arxiv_2404_18487.freqEnergy_derivWithin_le_of_pairDiam_le`,
  `Papers.arxiv_2404_18487.freqEnergy_exp_decay_of_pairDiam_le`.

## Source correspondence

- Section 4.1, Lemma 4.2 (Eqs. (4.4)–(4.6)):
  `Papers.arxiv_2404_18487.freq_sin_coupling_le`,
  `Papers.arxiv_2404_18487.freq_cos_coupling_le_of_pairDiam_le`.
- Section 4.1, Lemma 4.3 (acceleration-level coupling estimates):
  `Papers.arxiv_2404_18487.accel_sin_coupling_le`,
  `Papers.arxiv_2404_18487.accel_cos_coupling_le`.
- Section 4.2, Lemma 4.4 (frequency energy dissipation along `IsFreqDynamicsSol`):
  `Papers.arxiv_2404_18487.hasDerivWithinAt_freqEnergy`,
  `Papers.arxiv_2404_18487.freqEnergy_derivWithin_le_of_pairDiam_le`,
  `Papers.arxiv_2404_18487.freqEnergy_exp_decay_of_pairDiam_le`.
-/

@[expose] public section

namespace Papers.arxiv_2404_18487

/-! ### Shared Trigonometric and Triple-Sum Helpers -/

private lemma abs_sin_sub_le_sin_of_pairDiam_le {N : ℕ} {D_inf : ℝ}
    (hDinf_pos : 0 < D_inf) (hDinf_lt : D_inf < Real.pi / 2)
    {θ : Fin N → ℝ} (hD : pairDiam θ ≤ D_inf) (a b : Fin N) :
    |Real.sin (θ a - θ b)| ≤ Real.sin D_inf := by
  have hab : |θ a - θ b| ≤ D_inf := (abs_sub_le_pairDiam θ a b).trans hD
  have hmem₁ : |θ a - θ b| ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [abs_nonneg (θ a - θ b), Real.pi_pos], hab.trans hDinf_lt.le⟩
  have hmem₂ : D_inf ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hDinf_pos, Real.pi_pos], hDinf_lt.le⟩
  have hsin_abs : |Real.sin (θ a - θ b)| = Real.sin |θ a - θ b| := by
    rcases le_total 0 (θ a - θ b) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      have hle_pi : θ a - θ b ≤ Real.pi := by
        rw [abs_of_nonneg hpos] at hab
        linarith [Real.pi_pos, hDinf_lt]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpos hle_pi)
    · rw [abs_of_nonpos hneg]
      have hpos' : 0 ≤ -(θ a - θ b) := neg_nonneg.mpr hneg
      have hle_pi : -(θ a - θ b) ≤ Real.pi := by
        rw [abs_of_nonpos hneg] at hab
        linarith [Real.pi_pos, hDinf_lt]
      calc |Real.sin (θ a - θ b)|
          = |-Real.sin (-(θ a - θ b))| := by rw [Real.sin_neg, neg_neg]
        _ = |Real.sin (-(θ a - θ b))| := abs_neg _
        _ = Real.sin (-(θ a - θ b)) :=
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpos' hle_pi)
  rw [hsin_abs]
  exact Real.strictMonoOn_sin.monotoneOn hmem₁ hmem₂ hab

private lemma neg_triple_sin_sum_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A) {D_inf : ℝ}
    (hDinf_pos : 0 < D_inf) (hDinf_lt : D_inf < Real.pi / 2)
    {θ : Fin N → ℝ} (hD : pairDiam θ ≤ D_inf) (ω v : Fin N → ℝ) :
    -(∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        (A i l * Real.sin (θ l - θ i) * (ω l - ω i) -
         A j l * Real.sin (θ l - θ j) * (ω l - ω j)) * (2 * (v i - v j))) ≤
      2 * (N : ℝ) * maxWeight A * Real.sin D_inf *
        ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 +
      2 * (N : ℝ) * maxWeight A * Real.sin D_inf *
        ∑ i : Fin N, ∑ j : Fin N, (v i - v j) ^ 2 := by
  have hpt : ∀ i j l : Fin N,
      -((A i l * Real.sin (θ l - θ i) * (ω l - ω i) -
         A j l * Real.sin (θ l - θ j) * (ω l - ω j)) * (2 * (v i - v j))) ≤
        maxWeight A * Real.sin D_inf *
          (((ω l - ω i) ^ 2 + (v i - v j) ^ 2) + ((ω l - ω j) ^ 2 + (v i - v j) ^ 2)) := by
    intro i j l
    have ha₁ : |A i l * Real.sin (θ l - θ i) * (ω l - ω i)| ≤
        maxWeight A * Real.sin D_inf * |ω l - ω i| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hA.nonneg i l)]
      have h1 : A i l * |Real.sin (θ l - θ i)| ≤ maxWeight A * Real.sin D_inf :=
        mul_le_mul (weight_le_maxWeight hA i l)
          (abs_sin_sub_le_sin_of_pairDiam_le hDinf_pos hDinf_lt hD l i)
          (abs_nonneg _) (maxWeight_nonneg A)
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have ha₂ : |A j l * Real.sin (θ l - θ j) * (ω l - ω j)| ≤
        maxWeight A * Real.sin D_inf * |ω l - ω j| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hA.nonneg j l)]
      have h1 : A j l * |Real.sin (θ l - θ j)| ≤ maxWeight A * Real.sin D_inf :=
        mul_le_mul (weight_le_maxWeight hA j l)
          (abs_sin_sub_le_sin_of_pairDiam_le hDinf_pos hDinf_lt hD l j)
          (abs_nonneg _) (maxWeight_nonneg A)
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have hneg : -((A i l * Real.sin (θ l - θ i) * (ω l - ω i) -
        A j l * Real.sin (θ l - θ j) * (ω l - ω j)) * (2 * (v i - v j))) ≤
        (|A i l * Real.sin (θ l - θ i) * (ω l - ω i)| +
          |A j l * Real.sin (θ l - θ j) * (ω l - ω j)|) * (2 * |v i - v j|) := by
      calc -((A i l * Real.sin (θ l - θ i) * (ω l - ω i) -
              A j l * Real.sin (θ l - θ j) * (ω l - ω j)) * (2 * (v i - v j)))
          ≤ |(A i l * Real.sin (θ l - θ i) * (ω l - ω i) -
              A j l * Real.sin (θ l - θ j) * (ω l - ω j)) * (2 * (v i - v j))| :=
            neg_le_abs _
        _ = |A i l * Real.sin (θ l - θ i) * (ω l - ω i) -
              A j l * Real.sin (θ l - θ j) * (ω l - ω j)| * (2 * |v i - v j|) := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (|A i l * Real.sin (θ l - θ i) * (ω l - ω i)| +
              |A j l * Real.sin (θ l - θ j) * (ω l - ω j)|) * (2 * |v i - v j|) :=
            mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
    have hprod_le : (|A i l * Real.sin (θ l - θ i) * (ω l - ω i)| +
        |A j l * Real.sin (θ l - θ j) * (ω l - ω j)|) * (2 * |v i - v j|) ≤
        maxWeight A * Real.sin D_inf *
          (2 * |ω l - ω i| * |v i - v j| + 2 * |ω l - ω j| * |v i - v j|) := by
      have hmul := mul_le_mul_of_nonneg_right (add_le_add ha₁ ha₂)
        (by positivity : 0 ≤ 2 * |v i - v j|)
      linarith
    have hyoung₁ : 2 * |ω l - ω i| * |v i - v j| ≤ (ω l - ω i) ^ 2 + (v i - v j) ^ 2 := by
      nlinarith [sq_nonneg (|ω l - ω i| - |v i - v j|), sq_abs (ω l - ω i), sq_abs (v i - v j)]
    have hyoung₂ : 2 * |ω l - ω j| * |v i - v j| ≤ (ω l - ω j) ^ 2 + (v i - v j) ^ 2 := by
      nlinarith [sq_nonneg (|ω l - ω j| - |v i - v j|), sq_abs (ω l - ω j), sq_abs (v i - v j)]
    have hcoef_nn : 0 ≤ maxWeight A * Real.sin D_inf :=
      mul_nonneg (maxWeight_nonneg A)
        (Real.sin_pos_of_pos_of_lt_pi hDinf_pos (by linarith [Real.pi_pos])).le
    exact hneg.trans (hprod_le.trans
      (mul_le_mul_of_nonneg_left (add_le_add hyoung₁ hyoung₂) hcoef_nn))
  have htriple :
      ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        (((ω l - ω i) ^ 2 + (v i - v j) ^ 2) + ((ω l - ω j) ^ 2 + (v i - v j) ^ 2)) =
      2 * (N : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 +
      2 * (N : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (v i - v j) ^ 2 := by
    have hs₁ : ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N, (ω l - ω i) ^ 2 =
        (N : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 := by
      calc ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N, (ω l - ω i) ^ 2
          = ∑ i : Fin N, (N : ℝ) * ∑ l : Fin N, (ω l - ω i) ^ 2 := by
            congr 1; ext i
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (N : ℝ) * ∑ i : Fin N, ∑ l : Fin N, (ω i - ω l) ^ 2 := by
            rw [← Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hs₂ : ∑ i : Fin N, ∑ j : Fin N, ∑ _l : Fin N, (v i - v j) ^ 2 =
        (N : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (v i - v j) ^ 2 := by
      calc ∑ i : Fin N, ∑ j : Fin N, ∑ _l : Fin N, (v i - v j) ^ 2
          = ∑ i : Fin N, ∑ j : Fin N, (N : ℝ) * (v i - v j) ^ 2 := by
            congr 1; ext i; congr 1; ext j
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (N : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (v i - v j) ^ 2 := by
            simp_rw [← Finset.mul_sum]
    have hs₃ : ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N, (ω l - ω j) ^ 2 =
        (N : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 := by
      rw [Finset.sum_comm]
      exact hs₁
    simp only [Finset.sum_add_distrib]
    linarith [hs₁, hs₂, hs₃]
  calc -(∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.sin (θ l - θ i) * (ω l - ω i) -
           A j l * Real.sin (θ l - θ j) * (ω l - ω j)) * (2 * (v i - v j)))
      = ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          -((A i l * Real.sin (θ l - θ i) * (ω l - ω i) -
             A j l * Real.sin (θ l - θ j) * (ω l - ω j)) * (2 * (v i - v j))) := by
        simp only [Finset.sum_neg_distrib]
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          maxWeight A * Real.sin D_inf *
            (((ω l - ω i) ^ 2 + (v i - v j) ^ 2) + ((ω l - ω j) ^ 2 + (v i - v j) ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦
          hpt i j l
    _ = maxWeight A * Real.sin D_inf *
          (2 * (N : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 +
           2 * (N : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (v i - v j) ^ 2) := by
        simp_rw [← Finset.mul_sum, htriple]
    _ = 2 * (N : ℝ) * maxWeight A * Real.sin D_inf *
          ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 +
        2 * (N : ℝ) * maxWeight A * Real.sin D_inf *
          ∑ i : Fin N, ∑ j : Fin N, (v i - v j) ^ 2 := by ring

/-! ### Frequency-Level Coupling Estimates -/

/-- Upper bound on the sine frustration-coupling triple sum paired with $2(\omega_i - \omega_j)$
when the phase diameter satisfies $D(\theta) \le D^\infty < \pi / 2$ on a symmetric nonnegative
network. -/
theorem freq_sin_coupling_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    {K α D_inf : ℝ} (hK : 0 < K) (hα_pos : 0 < α) (hα_lt : α < Real.pi / 2)
    (hDinf_pos : 0 < D_inf) (hDinf_lt : D_inf < Real.pi / 2)
    {θ : Fin N → ℝ} (hD : pairDiam θ ≤ D_inf) (ω : Fin N → ℝ) :
    -(K / (N : ℝ)) * Real.sin α *
      ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        (A i l * Real.sin (θ l - θ i) * (ω l - ω i) -
         A j l * Real.sin (θ l - θ j) * (ω l - ω j)) * (2 * (ω i - ω j)) ≤
      4 * K * maxWeight A * Real.sin α * Real.sin D_inf *
        ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsinα : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hα_pos (hα_lt.trans (by linarith [Real.pi_pos]))
    have hcoef : 0 ≤ (K / (N : ℝ)) * Real.sin α :=
      mul_nonneg (div_nonneg hK.le hN_pos.le) hsinα.le
    have hsum := neg_triple_sin_sum_le hA hDinf_pos hDinf_lt hD ω ω
    have hmul := mul_le_mul_of_nonneg_left hsum hcoef
    have hlhs : (K / (N : ℝ)) * Real.sin α *
        -(∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.sin (θ l - θ i) * (ω l - ω i) -
           A j l * Real.sin (θ l - θ j) * (ω l - ω j)) * (2 * (ω i - ω j))) =
        -(K / (N : ℝ)) * Real.sin α *
          ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
            (A i l * Real.sin (θ l - θ i) * (ω l - ω i) -
             A j l * Real.sin (θ l - θ j) * (ω l - ω j)) * (2 * (ω i - ω j)) := by ring
    have hrhs : (K / (N : ℝ)) * Real.sin α *
        (2 * (N : ℝ) * maxWeight A * Real.sin D_inf *
          ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 +
        2 * (N : ℝ) * maxWeight A * Real.sin D_inf *
          ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2) =
        4 * K * maxWeight A * Real.sin α * Real.sin D_inf *
          ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 := by
      field_simp [hN_pos.ne']
      ring
    linarith

/-- Coercive negative dissipation bound on the cosine coupling triple sum paired with
$2(\omega_i - \omega_j)$ on a connected symmetric network when
$D(\theta) \le D^\infty < \pi / 2$. -/
theorem freq_cos_coupling_le_of_pairDiam_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    (hconn : (WeightedGraph.loopFreeSupportGraph A hA).Connected)
    {K α D_inf : ℝ} (hK : 0 < K) (hα_pos : 0 < α) (hα_lt : α < Real.pi / 2)
    (hDinf_pos : 0 < D_inf) (hDinf_lt : D_inf < Real.pi / 2)
    {θ : Fin N → ℝ} (hD : pairDiam θ ≤ D_inf) (ω : Fin N → ℝ) :
    (K / (N : ℝ)) * Real.cos α *
      ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        (A i l * Real.cos (θ l - θ i) * (ω l - ω i) -
         A j l * Real.cos (θ l - θ j) * (ω l - ω j)) * (2 * (ω i - ω j)) ≤
      -2 * K * minWeight A * Real.cos α * Real.cos D_inf * graphLambda A hA *
        ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 := by
  by_cases hN2 : 2 ≤ N
  · have hN : 0 < N := by omega
    have hcosα : 0 < Real.cos α :=
      Real.cos_pos_of_mem_Ioo ⟨(neg_neg_of_pos (half_pos Real.pi_pos)).trans hα_pos, hα_lt⟩
    have hcosD : 0 < Real.cos D_inf :=
      Real.cos_pos_of_mem_Ioo ⟨(neg_neg_of_pos (half_pos Real.pi_pos)).trans hDinf_pos, hDinf_lt⟩
    have hal : 0 < minWeight A :=
      minWeight_pos_of_nonempty (edgeFinset_nonempty_of_connected hA hconn hN2)
    have hred := triple_sum_antisymm_eq hA hN
      (fun l i ↦ Real.cos (θ l - θ i) * (ω l - ω i))
      (fun i j ↦ by
        have hc : Real.cos (θ j - θ i) = Real.cos (θ i - θ j) := by
          rw [← Real.cos_neg]; ring_nf
        rw [hc]; ring) ω
    have hlhs_eq :
        (K / (N : ℝ)) * Real.cos α *
          ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
            (A i l * Real.cos (θ l - θ i) * (ω l - ω i) -
             A j l * Real.cos (θ l - θ j) * (ω l - ω j)) * (2 * (ω i - ω j)) =
        -2 * K * Real.cos α *
          ∑ i : Fin N, ∑ j : Fin N, A j i * Real.cos (θ i - θ j) * (ω i - ω j) ^ 2 := by
      have h1 :
          (K / (N : ℝ)) * Real.cos α *
            ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
              (A i l * Real.cos (θ l - θ i) * (ω l - ω i) -
               A j l * Real.cos (θ l - θ j) * (ω l - ω j)) * (2 * (ω i - ω j)) =
          K * Real.cos α * ((1 / (N : ℝ)) *
            ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
              (A i l * (Real.cos (θ l - θ i) * (ω l - ω i)) -
               A j l * (Real.cos (θ l - θ j) * (ω l - ω j))) * (2 * (ω i - ω j))) := by
        simp_rw [← mul_assoc]
        ring
      rw [h1, hred]
      have h2 : ∑ i : Fin N, ∑ j : Fin N,
          A j i * (Real.cos (θ i - θ j) * (ω i - ω j)) * (ω i - ω j) =
          ∑ i : Fin N, ∑ j : Fin N, A j i * Real.cos (θ i - θ j) * (ω i - ω j) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h2]; ring
    rw [hlhs_eq]
    have hedge_eq :
        ∑ i : Fin N, ∑ j : Fin N, A j i * Real.cos (θ i - θ j) * (ω i - ω j) ^ 2 =
        ∑ p ∈ edgeFinset A, A p.1 p.2 * Real.cos (θ p.1 - θ p.2) * (ω p.1 - ω p.2) ^ 2 := by
      have hsymm :
          ∑ i : Fin N, ∑ j : Fin N, A j i * Real.cos (θ i - θ j) * (ω i - ω j) ^ 2 =
          ∑ i : Fin N, ∑ j : Fin N, A i j * Real.cos (θ i - θ j) * (ω i - ω j) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hA.symm j i]
      rw [hsymm, ← Fintype.sum_prod_type', ← union_edgeFinset_complEdgeFinset A,
        Finset.sum_union (disjoint_edgeFinset_complEdgeFinset A)]
      have hcompl_zero :
          ∑ p ∈ complEdgeFinset A,
            A p.1 p.2 * Real.cos (θ p.1 - θ p.2) * (ω p.1 - ω p.2) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hw0 : A p.1 p.2 = 0 :=
          le_antisymm (not_lt.mp (mem_complEdgeFinset.mp hp)) (hA.nonneg p.1 p.2)
        simp [hw0]
      rw [hcompl_zero, add_zero]
    rw [hedge_eq]
    have hlower_edge :
        minWeight A * Real.cos D_inf * ∑ p ∈ edgeFinset A, (ω p.1 - ω p.2) ^ 2 ≤
        ∑ p ∈ edgeFinset A, A p.1 p.2 * Real.cos (θ p.1 - θ p.2) * (ω p.1 - ω p.2) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp_pos : 0 < A p.1 p.2 := mem_edgeFinset.mp hp
      have habs : |θ p.1 - θ p.2| ≤ D_inf := (abs_sub_le_pairDiam θ p.1 p.2).trans hD
      have hcos_ge : Real.cos D_inf ≤ Real.cos (θ p.1 - θ p.2) := by
        have hcos_abs : Real.cos (θ p.1 - θ p.2) = Real.cos |θ p.1 - θ p.2| := by
          rcases le_total 0 (θ p.1 - θ p.2) with hpos | hneg
          · rw [abs_of_nonneg hpos]
          · rw [abs_of_nonpos hneg, Real.cos_neg]
        rw [hcos_abs]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
          ⟨hDinf_pos.le, by linarith [Real.pi_pos]⟩ habs
      have hcoef : minWeight A * Real.cos D_inf ≤ A p.1 p.2 * Real.cos (θ p.1 - θ p.2) :=
        mul_le_mul (minWeight_le_weight hp_pos) hcos_ge hcosD.le hp_pos.le
      have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (ω p.1 - ω p.2))
      linarith
    have hpd := sum_sq_le_of_connected hA hconn ω
    have hcomb :
        minWeight A * Real.cos D_inf * graphLambda A hA *
          ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 ≤
        ∑ p ∈ edgeFinset A, A p.1 p.2 * Real.cos (θ p.1 - θ p.2) * (ω p.1 - ω p.2) ^ 2 := by
      have hcoef : 0 ≤ minWeight A * Real.cos D_inf := mul_nonneg hal.le hcosD.le
      calc minWeight A * Real.cos D_inf * graphLambda A hA *
            ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2
          = minWeight A * Real.cos D_inf *
              (graphLambda A hA * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2) := by ring
        _ ≤ minWeight A * Real.cos D_inf * ∑ p ∈ edgeFinset A, (ω p.1 - ω p.2) ^ 2 :=
            mul_le_mul_of_nonneg_left hpd hcoef
        _ ≤ ∑ p ∈ edgeFinset A,
              A p.1 p.2 * Real.cos (θ p.1 - θ p.2) * (ω p.1 - ω p.2) ^ 2 :=
            hlower_edge
    have hmul := mul_le_mul_of_nonpos_left hcomb (by nlinarith : -2 * K * Real.cos α ≤ 0)
    nlinarith
  · have hsub : ∀ a b : Fin N, a = b := fun a b ↦
      (Fin.subsingleton_iff_le_one.mpr (by omega)).elim a b
    have hzero₁ : ∀ i j l : Fin N,
        (A i l * Real.cos (θ l - θ i) * (ω l - ω i) -
         A j l * Real.cos (θ l - θ j) * (ω l - ω j)) * (2 * (ω i - ω j)) = 0 := by
      intro i j l
      rw [hsub i j]
      ring
    have hzero₂ : ∀ i j : Fin N, (ω i - ω j) ^ 2 = 0 := by
      intro i j
      rw [hsub i j]
      ring
    simp only [hzero₁, hzero₂, Finset.sum_const_zero, mul_zero, le_rfl]

/-! ### Acceleration-Level Coupling Estimates -/

/-- Upper bound on the sine frustration-coupling triple sum paired with $2(\omega'_i - \omega'_j)$
when the phase diameter satisfies $D(\theta) \le D^\infty < \pi / 2$ on a symmetric nonnegative
network. -/
theorem accel_sin_coupling_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    {m K α D_inf : ℝ} (hm : 0 < m) (hK : 0 < K) (hα_pos : 0 < α) (hα_lt : α < Real.pi / 2)
    (hDinf_pos : 0 < D_inf) (hDinf_lt : D_inf < Real.pi / 2)
    {θ : Fin N → ℝ} (hD : pairDiam θ ≤ D_inf) (ω ω' : Fin N → ℝ) :
    -(2 * m * K / (N : ℝ)) * Real.sin α *
      ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        (A i l * Real.sin (θ l - θ i) * (ω l - ω i) -
         A j l * Real.sin (θ l - θ j) * (ω l - ω j)) * (2 * (ω' i - ω' j)) ≤
      4 * m * K * maxWeight A * Real.sin α * Real.sin D_inf *
        ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 +
      4 * m * K * maxWeight A * Real.sin α * Real.sin D_inf *
        ∑ i : Fin N, ∑ j : Fin N, (ω' i - ω' j) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsinα : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hα_pos (hα_lt.trans (by linarith [Real.pi_pos]))
    have hcoef : 0 ≤ (2 * m * K / (N : ℝ)) * Real.sin α :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hm.le) hK.le) hN_pos.le)
        hsinα.le
    have hsum := neg_triple_sin_sum_le hA hDinf_pos hDinf_lt hD ω ω'
    have hmul := mul_le_mul_of_nonneg_left hsum hcoef
    have hlhs : (2 * m * K / (N : ℝ)) * Real.sin α *
        -(∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.sin (θ l - θ i) * (ω l - ω i) -
           A j l * Real.sin (θ l - θ j) * (ω l - ω j)) * (2 * (ω' i - ω' j))) =
        -(2 * m * K / (N : ℝ)) * Real.sin α *
          ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
            (A i l * Real.sin (θ l - θ i) * (ω l - ω i) -
             A j l * Real.sin (θ l - θ j) * (ω l - ω j)) * (2 * (ω' i - ω' j)) := by ring
    have hrhs : (2 * m * K / (N : ℝ)) * Real.sin α *
        (2 * (N : ℝ) * maxWeight A * Real.sin D_inf *
          ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 +
        2 * (N : ℝ) * maxWeight A * Real.sin D_inf *
          ∑ i : Fin N, ∑ j : Fin N, (ω' i - ω' j) ^ 2) =
        4 * m * K * maxWeight A * Real.sin α * Real.sin D_inf *
          ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 +
        4 * m * K * maxWeight A * Real.sin α * Real.sin D_inf *
          ∑ i : Fin N, ∑ j : Fin N, (ω' i - ω' j) ^ 2 := by
      field_simp [hN_pos.ne']
      ring
    linarith

/-- Symmetric index-exchange and Young inequality bound on the cosine coupling triple sum paired
with $2(\omega'_i - \omega'_j)$ on a symmetric nonnegative network. -/
theorem accel_cos_coupling_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    {m K α : ℝ} (hm : 0 < m) (hK : 0 < K) (hα_pos : 0 < α) (hα_lt : α < Real.pi / 2)
    (θ ω ω' : Fin N → ℝ) :
    (2 * m * K / (N : ℝ)) * Real.cos α *
      ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        (A i l * Real.cos (θ l - θ i) * (ω l - ω i) -
         A j l * Real.cos (θ l - θ j) * (ω l - ω j)) * (2 * (ω' i - ω' j)) ≤
      8 * m * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2 *
        ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 +
      (m / 2) * ∑ i : Fin N, ∑ j : Fin N, (ω' i - ω' j) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hcosα : 0 < Real.cos α :=
      Real.cos_pos_of_mem_Ioo ⟨(neg_neg_of_pos (half_pos Real.pi_pos)).trans hα_pos, hα_lt⟩
    have hred := triple_sum_antisymm_eq hA hN
      (fun l i ↦ Real.cos (θ l - θ i) * (ω l - ω i))
      (fun i j ↦ by
        have hc : Real.cos (θ j - θ i) = Real.cos (θ i - θ j) := by
          rw [← Real.cos_neg]; ring_nf
        rw [hc]; ring) ω'
    have hlhs_eq :
        (2 * m * K / (N : ℝ)) * Real.cos α *
          ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
            (A i l * Real.cos (θ l - θ i) * (ω l - ω i) -
             A j l * Real.cos (θ l - θ j) * (ω l - ω j)) * (2 * (ω' i - ω' j)) =
        -4 * m * K * Real.cos α *
          ∑ i : Fin N, ∑ j : Fin N,
            A j i * Real.cos (θ i - θ j) * (ω i - ω j) * (ω' i - ω' j) := by
      have h1 :
          (2 * m * K / (N : ℝ)) * Real.cos α *
            ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
              (A i l * Real.cos (θ l - θ i) * (ω l - ω i) -
               A j l * Real.cos (θ l - θ j) * (ω l - ω j)) * (2 * (ω' i - ω' j)) =
          2 * m * K * Real.cos α * ((1 / (N : ℝ)) *
            ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
              (A i l * (Real.cos (θ l - θ i) * (ω l - ω i)) -
               A j l * (Real.cos (θ l - θ j) * (ω l - ω j))) * (2 * (ω' i - ω' j))) := by
        simp_rw [← mul_assoc]
        ring
      rw [h1, hred]
      have h2 : ∑ i : Fin N, ∑ j : Fin N,
          A j i * (Real.cos (θ i - θ j) * (ω i - ω j)) * (ω' i - ω' j) =
          ∑ i : Fin N, ∑ j : Fin N,
            A j i * Real.cos (θ i - θ j) * (ω i - ω j) * (ω' i - ω' j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h2]; ring
    rw [hlhs_eq]
    have hterm : ∀ i j : Fin N,
        -4 * m * K * Real.cos α *
            (A j i * Real.cos (θ i - θ j) * (ω i - ω j) * (ω' i - ω' j)) ≤
          8 * m * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2 * (ω i - ω j) ^ 2 +
            (m / 2) * (ω' i - ω' j) ^ 2 := by
      intro i j
      have h1 : -4 * m * K * Real.cos α *
          (A j i * Real.cos (θ i - θ j) * (ω i - ω j) * (ω' i - ω' j)) ≤
          4 * m * K * maxWeight A * Real.cos α * (|ω i - ω j| * |ω' i - ω' j|) := by
        have habs : |A j i * Real.cos (θ i - θ j) * (ω i - ω j) * (ω' i - ω' j)| ≤
            maxWeight A * (|ω i - ω j| * |ω' i - ω' j|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hA.nonneg j i)]
          have hw : A j i * |Real.cos (θ i - θ j)| ≤ maxWeight A :=
            (mul_le_of_le_one_right (hA.nonneg j i) (Real.abs_cos_le_one _)).trans
              (weight_le_maxWeight hA j i)
          calc A j i * |Real.cos (θ i - θ j)| * |ω i - ω j| * |ω' i - ω' j|
              = (A j i * |Real.cos (θ i - θ j)|) * (|ω i - ω j| * |ω' i - ω' j|) := by ring
            _ ≤ maxWeight A * (|ω i - ω j| * |ω' i - ω' j|) :=
                mul_le_mul_of_nonneg_right hw (by positivity)
        have hcoef : 0 ≤ 4 * m * K * Real.cos α :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm.le) hK.le) hcosα.le
        calc -4 * m * K * Real.cos α *
              (A j i * Real.cos (θ i - θ j) * (ω i - ω j) * (ω' i - ω' j))
            = (4 * m * K * Real.cos α) *
                (-(A j i * Real.cos (θ i - θ j) * (ω i - ω j) * (ω' i - ω' j))) := by ring
          _ ≤ (4 * m * K * Real.cos α) *
                |A j i * Real.cos (θ i - θ j) * (ω i - ω j) * (ω' i - ω' j)| :=
              mul_le_mul_of_nonneg_left (neg_le_abs _) hcoef
          _ ≤ (4 * m * K * Real.cos α) * (maxWeight A * (|ω i - ω j| * |ω' i - ω' j|)) :=
              mul_le_mul_of_nonneg_left habs hcoef
          _ = 4 * m * K * maxWeight A * Real.cos α * (|ω i - ω j| * |ω' i - ω' j|) := by ring
      have hyoung : 4 * K * maxWeight A * Real.cos α * (|ω i - ω j| * |ω' i - ω' j|) ≤
          8 * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2 * (ω i - ω j) ^ 2 +
            (1 / 2 : ℝ) * (ω' i - ω' j) ^ 2 := by
        have hsq : 0 ≤ (4 * K * maxWeight A * Real.cos α * |ω i - ω j| - |ω' i - ω' j|) ^ 2 :=
          sq_nonneg _
        have hexp : (4 * K * maxWeight A * Real.cos α * |ω i - ω j| - |ω' i - ω' j|) ^ 2 =
            16 * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2 * |ω i - ω j| ^ 2 -
              8 * K * maxWeight A * Real.cos α * (|ω i - ω j| * |ω' i - ω' j|) +
              |ω' i - ω' j| ^ 2 := by ring
        rw [sq_abs, sq_abs] at hexp
        linarith
      calc -4 * m * K * Real.cos α *
            (A j i * Real.cos (θ i - θ j) * (ω i - ω j) * (ω' i - ω' j))
          ≤ 4 * m * K * maxWeight A * Real.cos α * (|ω i - ω j| * |ω' i - ω' j|) := h1
        _ = m * (4 * K * maxWeight A * Real.cos α * (|ω i - ω j| * |ω' i - ω' j|)) := by ring
        _ ≤ m * (8 * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2 * (ω i - ω j) ^ 2 +
              (1 / 2 : ℝ) * (ω' i - ω' j) ^ 2) :=
            mul_le_mul_of_nonneg_left hyoung hm.le
        _ = 8 * m * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2 * (ω i - ω j) ^ 2 +
              (m / 2) * (ω' i - ω' j) ^ 2 := by ring
    calc -4 * m * K * Real.cos α *
          ∑ i : Fin N, ∑ j : Fin N,
            A j i * Real.cos (θ i - θ j) * (ω i - ω j) * (ω' i - ω' j)
        = ∑ i : Fin N, ∑ j : Fin N,
            -4 * m * K * Real.cos α *
              (A j i * Real.cos (θ i - θ j) * (ω i - ω j) * (ω' i - ω' j)) := by
          simp only [Finset.mul_sum]
      _ ≤ ∑ i : Fin N, ∑ j : Fin N,
            (8 * m * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2 * (ω i - ω j) ^ 2 +
              (m / 2) * (ω' i - ω' j) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = 8 * m * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2 *
            ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 +
          (m / 2) * ∑ i : Fin N, ∑ j : Fin N, (ω' i - ω' j) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-! ### Right-Hand Derivative of `freqEnergy` and Exponential Decay -/

private lemma freqEnergy_deriv_algebra_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {m : ℝ} (hm : m ≠ 0) (K α : ℝ) (θ ω ω' : Fin N → ℝ) :
    let b : Fin N → ℝ := fun i ↦
      ((K / (N : ℝ)) * ∑ l : Fin N,
          A i l * Real.cos (θ l - θ i + α) * (ω l - ω i) - ω' i) / m
    2 * m * ∑ i : Fin N, ∑ j : Fin N,
        ((ω' i - ω' j) * (ω' i - ω' j) + (ω i - ω j) * (b i - b j)) +
      (1 - m * Real.sqrt K) * ∑ i : Fin N, ∑ j : Fin N,
        (2 * (ω i - ω j) * (ω' i - ω' j)) +
      2 * m ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (2 * (ω' i - ω' j) * (b i - b j)) =
    (K / (N : ℝ)) * Real.cos α *
        ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.cos (θ l - θ i) * (ω l - ω i) -
           A j l * Real.cos (θ l - θ j) * (ω l - ω j)) * (2 * (ω i - ω j)) -
      (K / (N : ℝ)) * Real.sin α *
        ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.sin (θ l - θ i) * (ω l - ω i) -
           A j l * Real.sin (θ l - θ j) * (ω l - ω j)) * (2 * (ω i - ω j)) +
      (2 * m * K / (N : ℝ)) * Real.cos α *
        ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.cos (θ l - θ i) * (ω l - ω i) -
           A j l * Real.cos (θ l - θ j) * (ω l - ω j)) * (2 * (ω' i - ω' j)) -
      (2 * m * K / (N : ℝ)) * Real.sin α *
        ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.sin (θ l - θ i) * (ω l - ω i) -
           A j l * Real.sin (θ l - θ j) * (ω l - ω j)) * (2 * (ω' i - ω' j)) -
      2 * m * Real.sqrt K * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) * (ω' i - ω' j) -
      2 * m * ∑ i : Fin N, ∑ j : Fin N, (ω' i - ω' j) ^ 2 := by
  intro b
  have hmb : ∀ i j : Fin N,
      m * (b i - b j) =
        -(ω' i - ω' j) +
        (K / (N : ℝ)) * Real.cos α *
          ∑ l : Fin N, (A i l * Real.cos (θ l - θ i) * (ω l - ω i) -
            A j l * Real.cos (θ l - θ j) * (ω l - ω j)) -
        (K / (N : ℝ)) * Real.sin α *
          ∑ l : Fin N, (A i l * Real.sin (θ l - θ i) * (ω l - ω i) -
            A j l * Real.sin (θ l - θ j) * (ω l - ω j)) := by
    intro i j
    have hm₁ : m * (b i - b j) =
        -(ω' i - ω' j) +
        ((K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.cos (θ l - θ i + α) * (ω l - ω i) -
         (K / (N : ℝ)) * ∑ l : Fin N, A j l * Real.cos (θ l - θ j + α) * (ω l - ω j)) := by
      simp only [b]
      field_simp [hm]
      ring
    rw [hm₁, freq_dynamics_expanded_eq A K α θ ω i, freq_dynamics_expanded_eq A K α θ ω j]
    simp_rw [Finset.sum_sub_distrib]
    ring
  have hω_part :
      ∑ i : Fin N, ∑ j : Fin N, m * (b i - b j) * (2 * (ω i - ω j)) =
      -2 * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) * (ω' i - ω' j) +
      (K / (N : ℝ)) * Real.cos α *
        ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.cos (θ l - θ i) * (ω l - ω i) -
           A j l * Real.cos (θ l - θ j) * (ω l - ω j)) * (2 * (ω i - ω j)) -
      (K / (N : ℝ)) * Real.sin α *
        ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.sin (θ l - θ i) * (ω l - ω i) -
           A j l * Real.sin (θ l - θ j) * (ω l - ω j)) * (2 * (ω i - ω j)) := by
    have hpt : ∀ i j : Fin N,
        m * (b i - b j) * (2 * (ω i - ω j)) =
          -2 * ((ω i - ω j) * (ω' i - ω' j)) +
          (K / (N : ℝ)) * Real.cos α *
            ∑ l : Fin N, (A i l * Real.cos (θ l - θ i) * (ω l - ω i) -
              A j l * Real.cos (θ l - θ j) * (ω l - ω j)) * (2 * (ω i - ω j)) -
          (K / (N : ℝ)) * Real.sin α *
            ∑ l : Fin N, (A i l * Real.sin (θ l - θ i) * (ω l - ω i) -
              A j l * Real.sin (θ l - θ j) * (ω l - ω j)) * (2 * (ω i - ω j)) :=
      fun i j ↦ by rw [hmb i j]; simp_rw [← Finset.sum_mul]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hω'_part :
      2 * m * ∑ i : Fin N, ∑ j : Fin N, m * (b i - b j) * (2 * (ω' i - ω' j)) =
      -4 * m * ∑ i : Fin N, ∑ j : Fin N, (ω' i - ω' j) ^ 2 +
      (2 * m * K / (N : ℝ)) * Real.cos α *
        ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.cos (θ l - θ i) * (ω l - ω i) -
           A j l * Real.cos (θ l - θ j) * (ω l - ω j)) * (2 * (ω' i - ω' j)) -
      (2 * m * K / (N : ℝ)) * Real.sin α *
        ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.sin (θ l - θ i) * (ω l - ω i) -
           A j l * Real.sin (θ l - θ j) * (ω l - ω j)) * (2 * (ω' i - ω' j)) := by
    have hpt : ∀ i j : Fin N,
        2 * m * (m * (b i - b j) * (2 * (ω' i - ω' j))) =
          -4 * m * (ω' i - ω' j) ^ 2 +
          (2 * m * K / (N : ℝ)) * Real.cos α *
            ∑ l : Fin N, (A i l * Real.cos (θ l - θ i) * (ω l - ω i) -
              A j l * Real.cos (θ l - θ j) * (ω l - ω j)) * (2 * (ω' i - ω' j)) -
          (2 * m * K / (N : ℝ)) * Real.sin α *
            ∑ l : Fin N, (A i l * Real.sin (θ l - θ i) * (ω l - ω i) -
              A j l * Real.sin (θ l - θ j) * (ω l - ω j)) * (2 * (ω' i - ω' j)) :=
      fun i j ↦ by rw [hmb i j]; simp_rw [← Finset.sum_mul]; ring
    simp_rw [Finset.mul_sum, hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcombine :
      2 * m * ∑ i : Fin N, ∑ j : Fin N,
          ((ω' i - ω' j) * (ω' i - ω' j) + (ω i - ω j) * (b i - b j)) +
        (1 - m * Real.sqrt K) * ∑ i : Fin N, ∑ j : Fin N,
          (2 * (ω i - ω j) * (ω' i - ω' j)) +
        2 * m ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (2 * (ω' i - ω' j) * (b i - b j)) =
      ∑ i : Fin N, ∑ j : Fin N, m * (b i - b j) * (2 * (ω i - ω j)) +
      2 * m * ∑ i : Fin N, ∑ j : Fin N, m * (b i - b j) * (2 * (ω' i - ω' j)) +
      2 * m * ∑ i : Fin N, ∑ j : Fin N, (ω' i - ω' j) ^ 2 +
      2 * (1 - m * Real.sqrt K) * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) * (ω' i - ω' j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcombine, hω_part, hω'_part]
  ring

/-- Right-hand derivative of the frequency energy functional $\mathcal{E}_2(\omega(s), \omega'(s))$
within $[t_*, \infty)$ along any solution of `IsFreqDynamicsSol` with $m \ne 0$. -/
theorem hasDerivWithinAt_freqEnergy {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {m K α t_star : ℝ} (hm : m ≠ 0)
    {θ ω ω' : ℝ → Fin N → ℝ} (hsol : IsFreqDynamicsSol A m K α t_star θ ω ω')
    {t : ℝ} (ht : t_star ≤ t) :
    HasDerivWithinAt (fun s ↦ freqEnergy m K (ω s) (ω' s))
      ((K / (N : ℝ)) * Real.cos α *
          ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
            (A i l * Real.cos (θ t l - θ t i) * (ω t l - ω t i) -
             A j l * Real.cos (θ t l - θ t j) * (ω t l - ω t j)) * (2 * (ω t i - ω t j)) -
        (K / (N : ℝ)) * Real.sin α *
          ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
            (A i l * Real.sin (θ t l - θ t i) * (ω t l - ω t i) -
             A j l * Real.sin (θ t l - θ t j) * (ω t l - ω t j)) * (2 * (ω t i - ω t j)) +
        (2 * m * K / (N : ℝ)) * Real.cos α *
          ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
            (A i l * Real.cos (θ t l - θ t i) * (ω t l - ω t i) -
             A j l * Real.cos (θ t l - θ t j) * (ω t l - ω t j)) * (2 * (ω' t i - ω' t j)) -
        (2 * m * K / (N : ℝ)) * Real.sin α *
          ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
            (A i l * Real.sin (θ t l - θ t i) * (ω t l - ω t i) -
             A j l * Real.sin (θ t l - θ t j) * (ω t l - ω t j)) * (2 * (ω' t i - ω' t j)) -
        2 * m * Real.sqrt K * ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) * (ω' t i - ω' t j) -
        2 * m * ∑ i : Fin N, ∑ j : Fin N, (ω' t i - ω' t j) ^ 2)
      (Set.Ici t_star) t := by
  rw [isFreqDynamicsSol_iff] at hsol
  let b : Fin N → ℝ := fun i ↦
    ((K / (N : ℝ)) * ∑ l : Fin N,
        A i l * Real.cos (θ t l - θ t i + α) * (ω t l - ω t i) - ω' t i) / m
  have hE_deriv : HasDerivWithinAt (fun s ↦ freqEnergy m K (ω s) (ω' s))
      (2 * m * ∑ i : Fin N, ∑ j : Fin N,
          ((ω' t i - ω' t j) * (ω' t i - ω' t j) + (ω t i - ω t j) * (b i - b j)) +
        (1 - m * Real.sqrt K) * ∑ i : Fin N, ∑ j : Fin N,
          (2 * (ω t i - ω t j) * (ω' t i - ω' t j)) +
        2 * m ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (2 * (ω' t i - ω' t j) * (b i - b j)))
      (Set.Ici t_star) t := by
    simp only [freqEnergy_def]
    have h₁ : HasDerivWithinAt
        (fun s ↦ ∑ i : Fin N, ∑ j : Fin N, (ω s i - ω s j) * (ω' s i - ω' s j))
        (∑ i : Fin N, ∑ j : Fin N,
          ((ω' t i - ω' t j) * (ω' t i - ω' t j) + (ω t i - ω t j) * (b i - b j)))
        (Set.Ici t_star) t :=
      HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
        (((hsol t ht i).2.1).fun_sub ((hsol t ht j).2.1)).fun_mul
          (((hsol t ht i).2.2).fun_sub ((hsol t ht j).2.2))
    have h₂ : HasDerivWithinAt
        (fun s ↦ ∑ i : Fin N, ∑ j : Fin N, (ω s i - ω s j) ^ 2)
        (∑ i : Fin N, ∑ j : Fin N, (2 * (ω t i - ω t j) * (ω' t i - ω' t j)))
        (Set.Ici t_star) t :=
      HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
        ((((hsol t ht i).2.1).fun_sub ((hsol t ht j).2.1)).fun_pow 2).congr_deriv (by ring)
    have h₃ : HasDerivWithinAt
        (fun s ↦ ∑ i : Fin N, ∑ j : Fin N, (ω' s i - ω' s j) ^ 2)
        (∑ i : Fin N, ∑ j : Fin N, (2 * (ω' t i - ω' t j) * (b i - b j)))
        (Set.Ici t_star) t :=
      HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
        ((((hsol t ht i).2.2).fun_sub ((hsol t ht j).2.2)).fun_pow 2).congr_deriv (by ring)
    exact ((h₁.const_mul (2 * m)).fun_add (h₂.const_mul (1 - m * Real.sqrt K))).fun_add
      (h₃.const_mul (2 * m ^ 2))
  exact hE_deriv.congr_deriv (freqEnergy_deriv_algebra_eq A hm K α (θ t) (ω t) (ω' t))

private lemma sync_coeff_bounds {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {hA : WeightedGraph.IsSymmWeight A} {m K α D₀ D_inf : ℝ} {Ω θ₀ ω₀ : Fin N → ℝ}
    (hAssump : KuramotoSyncAssumption A hA m K α D₀ D_inf Ω θ₀ ω₀) :
    4 * K * maxWeight A * Real.sin α * Real.sin D_inf ≤
        (1 / 3 : ℝ) * K * minWeight A * Real.cos α * Real.cos D_inf * graphLambda A hA ∧
      4 * m * K * maxWeight A * Real.sin α * Real.sin D_inf ≤
        (1 / 3 : ℝ) * K * minWeight A * Real.cos α * Real.cos D_inf * graphLambda A hA ∧
      8 * m * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2 ≤
        (1 / 3 : ℝ) * K * minWeight A * Real.cos α * Real.cos D_inf * graphLambda A hA ∧
      4 * m * K * maxWeight A * Real.sin α * Real.sin D_inf ≤ m / 2 ∧
      1 - m * Real.sqrt K ≤
        Real.sqrt K * minWeight A * Real.cos α * Real.cos D_inf * graphLambda A hA ∧
      2 * m ^ 2 * Real.sqrt K ≤ m := by
  have hal : 0 < minWeight A := hAssump.minWeight_pos
  have hau : 0 < maxWeight A := hAssump.maxWeight_pos
  have hcos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo
      ⟨(neg_neg_of_pos (half_pos Real.pi_pos)).trans hAssump.hα_pos, hAssump.hα_lt⟩
  have hsinα : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hAssump.hα_pos
      (hAssump.hα_lt.trans (by linarith [Real.pi_pos]))
  have hcosD : 0 < Real.cos D_inf :=
    Real.cos_pos_of_mem_Ioo
      ⟨(neg_neg_of_pos (half_pos Real.pi_pos)).trans hAssump.hDinf_pos, hAssump.hDinf_lt⟩
  have hsinD : 0 < Real.sin D_inf :=
    Real.sin_pos_of_pos_of_lt_pi hAssump.hDinf_pos
      (hAssump.hDinf_lt.trans (by linarith [Real.pi_pos]))
  have hden : 0 < 1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ) :=
    one_add_graphDiam_mul_complEdgeCard_pos A hA
  have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hAssump.hK_pos
  have hK_pos : 0 < K := hAssump.hK_pos
  have hm_pos : 0 < m := hAssump.hm_pos
  have hS₁ : 4 * K * maxWeight A * Real.sin α * Real.sin D_inf ≤
      (1 / 3 : ℝ) * K * minWeight A * Real.cos α * Real.cos D_inf * graphLambda A hA := by
    have hmul := mul_le_mul_of_nonneg_left hAssump.hsinα.le
      (by positivity : 0 ≤ 4 * K * maxWeight A * Real.sin D_inf)
    rw [graphLambda_def]
    have heq : 4 * K * maxWeight A * Real.sin D_inf *
        ((minWeight A * Real.cos α * Real.cos D_inf) /
          (12 * maxWeight A * (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ)) *
            Real.sin D_inf)) =
        (1 / 3 : ℝ) * K * minWeight A * Real.cos α * Real.cos D_inf *
          (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ))⁻¹ := by
      field_simp [hau.ne', hden.ne', hsinD.ne']
      ring
    linarith
  have hS₂ : 4 * m * K * maxWeight A * Real.sin α * Real.sin D_inf ≤
      (1 / 3 : ℝ) * K * minWeight A * Real.cos α * Real.cos D_inf * graphLambda A hA := by
    have h1 : 4 * m * K * maxWeight A * Real.sin α * Real.sin D_inf ≤
        4 * K * maxWeight A * Real.sin α * Real.sin D_inf := by
      have hpos : 0 ≤ 4 * K * maxWeight A * Real.sin α * Real.sin D_inf := by positivity
      nlinarith [hAssump.hm_lt_one]
    exact h1.trans hS₁
  have hS₃ : 8 * m * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2 ≤
      (1 / 3 : ℝ) * K * minWeight A * Real.cos α * Real.cos D_inf * graphLambda A hA := by
    have hmK₂ : m * K < (minWeight A /
        (maxWeight A ^ 2 * (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ)) * Real.cos α)) *
        (Real.cos D_inf / 24) :=
      hAssump.hmK.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hmK₂.le
      (by positivity : 0 ≤ 8 * K * maxWeight A ^ 2 * Real.cos α ^ 2)
    rw [graphLambda_def]
    have heq : 8 * K * maxWeight A ^ 2 * Real.cos α ^ 2 *
        ((minWeight A /
          (maxWeight A ^ 2 * (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ)) * Real.cos α)) *
          (Real.cos D_inf / 24)) =
        (1 / 3 : ℝ) * K * minWeight A * Real.cos α * Real.cos D_inf *
          (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ))⁻¹ := by
      field_simp [hau.ne', hden.ne', hcos.ne']
      ring
    linarith
  have hS₄ : 4 * m * K * maxWeight A * Real.sin α * Real.sin D_inf ≤ m / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hAssump.hK_sinα.le
      (by positivity : 0 ≤ 4 * m * maxWeight A * Real.sin D_inf)
    have heq : 4 * m * maxWeight A * Real.sin D_inf * (1 / (8 * maxWeight A * Real.sin D_inf)) =
        m / 2 := by
      field_simp [hau.ne', hsinD.ne']
      ring
    linarith
  have hcoef₂ : 1 - m * Real.sqrt K ≤
      Real.sqrt K * minWeight A * Real.cos α * Real.cos D_inf * graphLambda A hA := by
    have hK₂ : ((1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ)) /
        (minWeight A * Real.cos α)) * (1 / Real.cos D_inf) < Real.sqrt K :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans_lt hAssump.hK_large
    have h1 : 1 < Real.sqrt K * minWeight A * Real.cos α * Real.cos D_inf * graphLambda A hA := by
      rw [graphLambda_def]
      have hpos : 0 < minWeight A * Real.cos α * Real.cos D_inf *
          (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ))⁻¹ := by positivity
      have hmul := mul_lt_mul_of_pos_right hK₂ hpos
      have hlhs : ((1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ)) /
          (minWeight A * Real.cos α)) * (1 / Real.cos D_inf) *
          (minWeight A * Real.cos α * Real.cos D_inf *
            (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ))⁻¹) = 1 := by
        field_simp [hal.ne', hcos.ne', hcosD.ne', hden.ne']
      linarith
    linarith [mul_pos hm_pos hsqrtK_pos]
  have hcoef₃ : 2 * m ^ 2 * Real.sqrt K ≤ m := by
    nlinarith [hAssump.hm_sqrtK, hm_pos]
  exact ⟨hS₁, hS₂, hS₃, hS₄, hcoef₂, hcoef₃⟩

/-- Differential dissipation inequality for the frequency energy functional
$\mathcal{E}_2(\omega(t), \omega'(t))$ within $[t_*, \infty)$ under `KuramotoSyncAssumption` when
$D(\theta(t)) \le D^\infty$ holds on $[t_*, \infty)$. -/
theorem freqEnergy_derivWithin_le_of_pairDiam_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    (hconn : (WeightedGraph.loopFreeSupportGraph A hA).Connected)
    {m K α D₀ D_inf t_star : ℝ} {Ω θ₀ ω₀ : Fin N → ℝ}
    (hAssump : KuramotoSyncAssumption A hA m K α D₀ D_inf Ω θ₀ ω₀)
    {θ ω ω' : ℝ → Fin N → ℝ} (hsol : IsFreqDynamicsSol A m K α t_star θ ω ω')
    (hD : ∀ t ≥ t_star, pairDiam (θ t) ≤ D_inf) {t : ℝ} (ht : t_star ≤ t) :
    derivWithin (fun s ↦ freqEnergy m K (ω s) (ω' s)) (Set.Ici t_star) t ≤
      -Real.sqrt K * freqEnergy m K (ω t) (ω' t) := by
  rw [(hasDerivWithinAt_freqEnergy hAssump.hm_pos.ne' hsol ht).derivWithin
    (uniqueDiffOn_Ici t_star t ht)]
  obtain ⟨hS₁, hS₂, hS₃, hS₄, hcoef₂, hcoef₃⟩ := sync_coeff_bounds hAssump
  have hF₁ := freq_sin_coupling_le hA hAssump.hK_pos hAssump.hα_pos hAssump.hα_lt
    hAssump.hDinf_pos hAssump.hDinf_lt (hD t ht) (ω t)
  have hF₂ := freq_cos_coupling_le_of_pairDiam_le hA hconn hAssump.hK_pos hAssump.hα_pos
    hAssump.hα_lt hAssump.hDinf_pos hAssump.hDinf_lt (hD t ht) (ω t)
  have hF₃ := accel_sin_coupling_le hA hAssump.hm_pos hAssump.hK_pos hAssump.hα_pos
    hAssump.hα_lt hAssump.hDinf_pos hAssump.hDinf_lt (hD t ht) (ω t) (ω' t)
  have hF₄ := accel_cos_coupling_le hA hAssump.hm_pos hAssump.hK_pos hAssump.hα_pos
    hAssump.hα_lt (θ t) (ω t) (ω' t)
  have hsqrtK_nn : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hsumω_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsumω'_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (ω' t i - ω' t j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hK_factor : K * minWeight A * Real.cos α * Real.cos D_inf * graphLambda A hA =
      Real.sqrt K *
        (Real.sqrt K * minWeight A * Real.cos α * Real.cos D_inf * graphLambda A hA) := by
    calc K * minWeight A * Real.cos α * Real.cos D_inf * graphLambda A hA
        = (Real.sqrt K * Real.sqrt K) * minWeight A * Real.cos α * Real.cos D_inf *
            graphLambda A hA := by rw [Real.mul_self_sqrt hAssump.hK_pos.le]
      _ = Real.sqrt K *
            (Real.sqrt K * minWeight A * Real.cos α * Real.cos D_inf * graphLambda A hA) := by
          ring
  have hω_term :
      Real.sqrt K * (1 - m * Real.sqrt K) * ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) ^ 2 ≤
      K * minWeight A * Real.cos α * Real.cos D_inf * graphLambda A hA *
        ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) ^ 2 := by
    rw [hK_factor]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef₂ hsqrtK_nn) hsumω_nn
  have hω'_term :
      (2 * m ^ 2 * Real.sqrt K) * ∑ i : Fin N, ∑ j : Fin N, (ω' t i - ω' t j) ^ 2 ≤
      m * ∑ i : Fin N, ∑ j : Fin N, (ω' t i - ω' t j) ^ 2 :=
    mul_le_mul_of_nonneg_right hcoef₃ hsumω'_nn
  have hS₁₂₃ : 4 * K * maxWeight A * Real.sin α * Real.sin D_inf *
        ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) ^ 2 +
      4 * m * K * maxWeight A * Real.sin α * Real.sin D_inf *
        ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) ^ 2 +
      8 * m * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2 *
        ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) ^ 2 ≤
      K * minWeight A * Real.cos α * Real.cos D_inf * graphLambda A hA *
        ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (by linarith [hS₁, hS₂, hS₃] :
      4 * K * maxWeight A * Real.sin α * Real.sin D_inf +
        4 * m * K * maxWeight A * Real.sin α * Real.sin D_inf +
        8 * m * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2 ≤
      K * minWeight A * Real.cos α * Real.cos D_inf * graphLambda A hA) hsumω_nn
    linarith [show (4 * K * maxWeight A * Real.sin α * Real.sin D_inf +
        4 * m * K * maxWeight A * Real.sin α * Real.sin D_inf +
        8 * m * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2) *
          ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) ^ 2 =
      4 * K * maxWeight A * Real.sin α * Real.sin D_inf *
          ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) ^ 2 +
        4 * m * K * maxWeight A * Real.sin α * Real.sin D_inf *
          ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) ^ 2 +
        8 * m * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2 *
          ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) ^ 2 by ring]
  have hS₄' : 4 * m * K * maxWeight A * Real.sin α * Real.sin D_inf *
      ∑ i : Fin N, ∑ j : Fin N, (ω' t i - ω' t j) ^ 2 ≤
      (1 / 2 : ℝ) * (m * ∑ i : Fin N, ∑ j : Fin N, (ω' t i - ω' t j) ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hS₄ hsumω'_nn
    linarith [show (m / 2) * ∑ i : Fin N, ∑ j : Fin N, (ω' t i - ω' t j) ^ 2 =
      (1 / 2 : ℝ) * (m * ∑ i : Fin N, ∑ j : Fin N, (ω' t i - ω' t j) ^ 2) by ring]
  have hF₂' : (K / (N : ℝ)) * Real.cos α *
      ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        (A i l * Real.cos (θ t l - θ t i) * (ω t l - ω t i) -
         A j l * Real.cos (θ t l - θ t j) * (ω t l - ω t j)) * (2 * (ω t i - ω t j)) ≤
      -2 * (K * minWeight A * Real.cos α * Real.cos D_inf * graphLambda A hA *
        ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) ^ 2) := by
    linarith [hF₂, show -2 * K * minWeight A * Real.cos α * Real.cos D_inf * graphLambda A hA *
        ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) ^ 2 =
      -2 * (K * minWeight A * Real.cos α * Real.cos D_inf * graphLambda A hA *
        ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) ^ 2) by ring]
  have hF₁' : -((K / (N : ℝ)) * Real.sin α *
      ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        (A i l * Real.sin (θ t l - θ t i) * (ω t l - ω t i) -
         A j l * Real.sin (θ t l - θ t j) * (ω t l - ω t j)) * (2 * (ω t i - ω t j))) ≤
      4 * K * maxWeight A * Real.sin α * Real.sin D_inf *
        ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) ^ 2 := by
    linarith [hF₁, show -(K / (N : ℝ)) * Real.sin α *
        ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.sin (θ t l - θ t i) * (ω t l - ω t i) -
           A j l * Real.sin (θ t l - θ t j) * (ω t l - ω t j)) * (2 * (ω t i - ω t j)) =
      -((K / (N : ℝ)) * Real.sin α *
        ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.sin (θ t l - θ t i) * (ω t l - ω t i) -
           A j l * Real.sin (θ t l - θ t j) * (ω t l - ω t j)) * (2 * (ω t i - ω t j))) by ring]
  have hF₃' : -((2 * m * K / (N : ℝ)) * Real.sin α *
      ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        (A i l * Real.sin (θ t l - θ t i) * (ω t l - ω t i) -
         A j l * Real.sin (θ t l - θ t j) * (ω t l - ω t j)) * (2 * (ω' t i - ω' t j))) ≤
      4 * m * K * maxWeight A * Real.sin α * Real.sin D_inf *
        ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) ^ 2 +
      4 * m * K * maxWeight A * Real.sin α * Real.sin D_inf *
        ∑ i : Fin N, ∑ j : Fin N, (ω' t i - ω' t j) ^ 2 := by
    linarith [hF₃, show -(2 * m * K / (N : ℝ)) * Real.sin α *
        ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.sin (θ t l - θ t i) * (ω t l - ω t i) -
           A j l * Real.sin (θ t l - θ t j) * (ω t l - ω t j)) * (2 * (ω' t i - ω' t j)) =
      -((2 * m * K / (N : ℝ)) * Real.sin α *
        ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (A i l * Real.sin (θ t l - θ t i) * (ω t l - ω t i) -
           A j l * Real.sin (θ t l - θ t j) * (ω t l - ω t j)) * (2 * (ω' t i - ω' t j))) by ring]
  have hF₄' : (2 * m * K / (N : ℝ)) * Real.cos α *
      ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        (A i l * Real.cos (θ t l - θ t i) * (ω t l - ω t i) -
         A j l * Real.cos (θ t l - θ t j) * (ω t l - ω t j)) * (2 * (ω' t i - ω' t j)) ≤
      8 * m * K ^ 2 * maxWeight A ^ 2 * Real.cos α ^ 2 *
        ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) ^ 2 +
      (1 / 2 : ℝ) * (m * ∑ i : Fin N, ∑ j : Fin N, (ω' t i - ω' t j) ^ 2) := by
    linarith [hF₄, show (m / 2) * ∑ i : Fin N, ∑ j : Fin N, (ω' t i - ω' t j) ^ 2 =
      (1 / 2 : ℝ) * (m * ∑ i : Fin N, ∑ j : Fin N, (ω' t i - ω' t j) ^ 2) by ring]
  have hrhs_eq : -Real.sqrt K * freqEnergy m K (ω t) (ω' t) =
      -(2 * m * Real.sqrt K * ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) * (ω' t i - ω' t j)) -
      (Real.sqrt K * (1 - m * Real.sqrt K) * ∑ i : Fin N, ∑ j : Fin N, (ω t i - ω t j) ^ 2) -
      ((2 * m ^ 2 * Real.sqrt K) * ∑ i : Fin N, ∑ j : Fin N, (ω' t i - ω' t j) ^ 2) := by
    rw [freqEnergy_def]
    ring
  have hlhs_ω' : 2 * m * ∑ i : Fin N, ∑ j : Fin N, (ω' t i - ω' t j) ^ 2 =
      2 * (m * ∑ i : Fin N, ∑ j : Fin N, (ω' t i - ω' t j) ^ 2) := by ring
  rw [hrhs_eq, hlhs_ω']
  linarith

/-- Exponential decay of the frequency energy functional $\mathcal{E}_2(\omega(t), \omega'(t))$ at
rate $\sqrt{K}$ and of the frequency diameter $D(\omega(t))$ at rate $\sqrt{K} / 2$ on $[t_*,
\infty)$ under `KuramotoSyncAssumption` along any solution of `IsFreqDynamicsSol` satisfying
$D(\theta(t)) \le D^\infty$ for all $t \ge t_*$. -/
theorem freqEnergy_exp_decay_of_pairDiam_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    (hconn : (WeightedGraph.loopFreeSupportGraph A hA).Connected)
    {m K α D₀ D_inf t_star : ℝ} {Ω θ₀ ω₀ : Fin N → ℝ}
    (hAssump : KuramotoSyncAssumption A hA m K α D₀ D_inf Ω θ₀ ω₀)
    {θ ω ω' : ℝ → Fin N → ℝ} (hsol : IsFreqDynamicsSol A m K α t_star θ ω ω')
    (hD : ∀ t ≥ t_star, pairDiam (θ t) ≤ D_inf) :
    ∀ t ≥ t_star,
      freqEnergy m K (ω t) (ω' t) ≤
        freqEnergy m K (ω t_star) (ω' t_star) * Real.exp (-Real.sqrt K * (t - t_star)) ∧
      pairDiam (ω t) ≤
        Real.sqrt (8 * freqEnergy m K (ω t_star) (ω' t_star)) *
          Real.exp (-(Real.sqrt K / 2) * (t - t_star)) := by
  let V : ℝ → ℝ := fun s ↦ freqEnergy m K (ω s) (ω' s)
  let V' : ℝ → ℝ := fun s ↦ derivWithin V (Set.Ici t_star) s
  have hV_cont : ContinuousOn V (Set.Ici t_star) := fun s hs ↦
    (hasDerivWithinAt_freqEnergy hAssump.hm_pos.ne' hsol hs).continuousWithinAt
  have hV_deriv : ∀ s ∈ Set.Ici t_star, HasDerivWithinAt V (V' s) (Set.Ici s) s := by
    intro s hs
    have hd := hasDerivWithinAt_freqEnergy hAssump.hm_pos.ne' hsol hs
    exact (hd.congr_deriv (hd.derivWithin (uniqueDiffOn_Ici t_star s hs)).symm).mono
      (Set.Ici_subset_Ici.mpr hs)
  have hV_le : ∀ s ∈ Set.Ici t_star, V' s ≤ -Real.sqrt K * V s := fun s hs ↦
    freqEnergy_derivWithin_le_of_pairDiam_le hA hconn hAssump hsol hD hs
  intro t ht
  have hdecay : V t ≤ V t_star * Real.exp (-Real.sqrt K * (t - t_star)) :=
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv hV_le ht
  refine ⟨hdecay, ?_⟩
  have hE_nn : 0 ≤ V t_star := by
    have h := freqEnergy_ge hAssump.hm_sqrtK (ω t_star) (ω' t_star)
    have h₁ : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (ω t_star i - ω t_star j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h₂ : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (ω' t_star i - ω' t_star j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [sq_nonneg m]
  have hsqrt_exp : Real.sqrt (Real.exp (-Real.sqrt K * (t - t_star))) =
      Real.exp (-(Real.sqrt K / 2) * (t - t_star)) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1; ring
  calc pairDiam (ω t)
      ≤ Real.sqrt (8 * V t) := pairDiam_le_sqrt_eight_freqEnergy hAssump.hm_sqrtK (ω t) (ω' t)
    _ ≤ Real.sqrt (8 * (V t_star * Real.exp (-Real.sqrt K * (t - t_star)))) :=
        Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt (8 * V t_star) * Real.sqrt (Real.exp (-Real.sqrt K * (t - t_star))) := by
        rw [← mul_assoc, Real.sqrt_mul (by linarith)]
    _ = Real.sqrt (8 * V t_star) * Real.exp (-(Real.sqrt K / 2) * (t - t_star)) := by
        rw [hsqrt_exp]

end Papers.arxiv_2404_18487
