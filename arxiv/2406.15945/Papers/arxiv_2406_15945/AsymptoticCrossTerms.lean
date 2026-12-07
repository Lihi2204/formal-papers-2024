module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Xiaodan Shao, Hongyu Li,
   Bruno Clerckx, Rui Zhang, "Full-Space Wireless Sensing Enabled by Multi-Sector Intelligent
   Surfaces", arXiv:2406.15945 (v2), https://arxiv.org/abs/2406.15945. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15945.AsymptoticRxLimits
import Papers.arxiv_2406_15945.DirichletSpatialFreq

/-!
# Cross-Sector Derivative Decay and Geometric-Sum Bounds

This module establishes finite geometric, arithmetic-geometric, and quadratic-geometric sum
bounds, the linear expansion of pattern-weighted receive steering derivatives, and the $O(1 / M)$
cross-sector correlation decay limits needed for the large-array transmit-steering asymptotics
and Proposition 1 Cramér-Rao bound convergence.

## Main declarations

* `Papers.arxiv_2406_15945.tendsto_cross_deriv_rx_mul_rx_div_sq`:
  Large-$M$ decay of the cross-sector receive-derivative inner product
  $\sum_m \overline{\dot{a}^{\mathrm{p}}_{l_1, m}} a^{\mathrm{p}}_{l_2, m} / M^2 \to 0$
  for $l_1 \ne l_2$ and $L \ge 2$.
* `Papers.arxiv_2406_15945.tendsto_cross_deriv_rx_mul_deriv_rx_div_cube`:
  Large-$M$ decay of the cross-sector receive-derivative Gram term
  $\sum_m \overline{\dot{a}^{\mathrm{p}}_{l_1, m}} \dot{a}^{\mathrm{p}}_{l_2, m} / M^3 \to 0$
  for $l_1 \ne l_2$ and $L \ge 2$.

## Source correspondence

* Appendix A.2:
  cross-sector receive-steering and derivative correlation decay under $L \ge 2$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_15945

open scoped Matrix ComplexConjugate

/-! ### Private Geometric-Sum and Linear-Expansion Helpers -/

private theorem mul_geom_sum (z : ℂ) (n : ℕ) :
    (z - 1) * ∑ k ∈ Finset.range n, z ^ k = z ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

private theorem exp_ofReal_mul_I_eq (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private theorem norm_exp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

private theorem norm_exp_neg_two_I_sub_one (α : ℝ) :
    ‖Complex.exp (-Complex.I * ((2 * α : ℝ) : ℂ)) - 1‖ = 2 * |Real.sin α| := by
  have h_fact :
      Complex.exp (-Complex.I * ((2 * α : ℝ) : ℂ)) - 1 =
        Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) * (-2 * Complex.I * (Real.sin α : ℂ)) := by
    have h1 : -Complex.I * ((2 * α : ℝ) : ℂ) =
        ((-α : ℝ) : ℂ) * Complex.I + ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : (1 : ℂ) =
        Complex.exp (((-α : ℝ) : ℂ) * Complex.I) * Complex.exp ((α : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, show ((-α : ℝ) : ℂ) * Complex.I + (α : ℂ) * Complex.I = 0 by
        push_cast; ring, Complex.exp_zero]
    rw [h1, Complex.exp_add, h2, ← mul_sub, mul_comm Complex.I ((-α : ℝ) : ℂ)]
    congr 1; rw [exp_ofReal_mul_I_eq, exp_ofReal_mul_I_eq, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h_fact, norm_mul, norm_exp_I_mul_real, one_mul, norm_mul, norm_mul, norm_neg,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private theorem mul_arith_geom_sum (z : ℂ) (n : ℕ) :
    (z - 1) * ∑ k ∈ Finset.range n, (k : ℂ) * z ^ k =
      (n : ℂ) * z ^ n - z * ∑ k ∈ Finset.range n, z ^ k := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, pow_succ]; push_cast; ring

private theorem mul_sq_geom_sum (z : ℂ) (n : ℕ) :
    (z - 1) * ∑ k ∈ Finset.range n, (k : ℂ) ^ 2 * z ^ k =
      (n : ℂ) ^ 2 * z ^ n - 2 * z * (∑ k ∈ Finset.range n, (k : ℂ) * z ^ k) -
        z * ∑ k ∈ Finset.range n, z ^ k := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      mul_add, ih, pow_succ]; push_cast; ring

private theorem norm_geom_sums_bounds {z : ℂ} (hz1 : ‖z‖ = 1) (hz_ne : z ≠ 1) :
    ∃ B₀ B₁ B₂ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      ∀ M : ℕ, 1 ≤ M →
        ‖∑ k ∈ Finset.range M, z ^ k‖ ≤ B₀ ∧
        ‖∑ k ∈ Finset.range M, (k : ℂ) * z ^ k‖ ≤ B₁ * (M : ℝ) ∧
        ‖∑ k ∈ Finset.range M, (k : ℂ) ^ 2 * z ^ k‖ ≤ B₂ * (M : ℝ) ^ 2 := by
  set d : ℝ := ‖z - 1‖
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
  set B₀ : ℝ := 2 / d; set B₁ : ℝ := (1 + B₀) / d; set B₂ : ℝ := (1 + 2 * B₁ + B₀) / d
  have hB₀_nn : 0 ≤ B₀ := by positivity
  have hB₁_nn : 0 ≤ B₁ := by positivity
  refine ⟨B₀, B₁, B₂, hB₀_nn, hB₁_nn, by positivity, fun M hM ↦ ?_⟩
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM_sq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  set G₀ : ℂ := ∑ k ∈ Finset.range M, z ^ k
  set G₁ : ℂ := ∑ k ∈ Finset.range M, (k : ℂ) * z ^ k
  set G₂ : ℂ := ∑ k ∈ Finset.range M, (k : ℂ) ^ 2 * z ^ k
  have h0 : ‖G₀‖ ≤ B₀ := by
    have he := congrArg norm (mul_geom_sum z M); rw [norm_mul] at he
    have hr : ‖z ^ M - 1‖ ≤ 2 := by
      calc ‖z ^ M - 1‖ ≤ ‖z ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hz1, one_pow, norm_one]; norm_num
    exact (le_div_iff₀' hd_pos).mpr (by linarith)
  have h1 : ‖G₁‖ ≤ B₁ * (M : ℝ) := by
    have he := congrArg norm (mul_arith_geom_sum z M); rw [norm_mul] at he
    have hr : ‖(M : ℂ) * z ^ M - z * G₀‖ ≤ (1 + B₀) * (M : ℝ) := by
      calc ‖(M : ℂ) * z ^ M - z * G₀‖ ≤ ‖(M : ℂ) * z ^ M‖ + ‖z * G₀‖ := norm_sub_le _ _
        _ = (M : ℝ) + ‖G₀‖ := by
          rw [norm_mul, Complex.norm_natCast, norm_pow, hz1, one_pow, mul_one, norm_mul,
            hz1, one_mul]
        _ ≤ (1 + B₀) * (M : ℝ) := by
          have : (M : ℝ) + ‖G₀‖ ≤ (M : ℝ) + B₀ := by linarith
          have hB₀ : B₀ ≤ B₀ * (M : ℝ) := le_mul_of_one_le_right hB₀_nn hM1
          linarith
    simpa only [B₁, div_mul_eq_mul_div] using (le_div_iff₀' hd_pos).mpr (by linarith)
  have h2 : ‖G₂‖ ≤ B₂ * (M : ℝ) ^ 2 := by
    have he := congrArg norm (mul_sq_geom_sum z M); rw [norm_mul] at he
    have hr : ‖(M : ℂ) ^ 2 * z ^ M - 2 * z * G₁ - z * G₀‖ ≤ (1 + 2 * B₁ + B₀) * (M : ℝ) ^ 2 := by
      have ht1 := norm_sub_le ((M : ℂ) ^ 2 * z ^ M - 2 * z * G₁) (z * G₀)
      have ht2 := norm_sub_le ((M : ℂ) ^ 2 * z ^ M) (2 * z * G₁)
      have hn1 : ‖(M : ℂ) ^ 2 * z ^ M‖ = (M : ℝ) ^ 2 := by
        rw [norm_mul, norm_pow, Complex.norm_natCast, norm_pow, hz1, one_pow, mul_one]
      have hn2 : ‖2 * z * G₁‖ = 2 * ‖G₁‖ := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, hz1, mul_one]
      have hn3 : ‖z * G₀‖ = ‖G₀‖ := by rw [norm_mul, hz1, one_mul]
      have hM_sq_ge : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
      have hB₀_sq : B₀ ≤ B₀ * (M : ℝ) ^ 2 := le_mul_of_one_le_right hB₀_nn hM_sq_ge
      have hB₁_sq : B₁ * (M : ℝ) ≤ B₁ * (M : ℝ) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hM_sq hB₁_nn
      linarith
    simpa only [B₂, div_mul_eq_mul_div] using (le_div_iff₀' hd_pos).mpr (by linarith)
  exact ⟨h0, h1, h2⟩

private noncomputable def rxDerivLinA (L M l : ℕ) (F dF : ℝ → ℕ → ℝ) (θ : ℝ) : ℂ :=
  (dF θ l : ℂ) + (F θ l : ℂ) * (Complex.I * (Real.pi : ℂ) *
    ((-(((M : ℝ) - 1) / 2) * Real.cos (θ - sectorAngle L l) -
      (M : ℝ) * sectorInradiusFactor L * Real.sin (θ - sectorAngle L l) : ℝ) : ℂ))

private noncomputable def rxDerivLinB (L l : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) : ℂ :=
  (F θ l : ℂ) * (Complex.I * (Real.pi : ℂ) * (Real.cos (θ - sectorAngle L l) : ℂ))

private theorem deriv_patternWeightedRxSector_eq_lin (L M l : ℕ) (F dF : ℝ → ℕ → ℝ) (θ : ℝ)
    (hF : HasDerivAt (fun t ↦ F t l) (dF θ l) θ) (m : Fin M) :
    deriv (fun t ↦ patternWeightedRxSector L M l F t m) θ =
      (rxDerivLinA L M l F dF θ + rxDerivLinB L l F θ * ((m : ℕ) : ℂ)) *
        rxSteeringSector L M l θ m := by
  rw [deriv_patternWeightedRxSector L M l F dF θ hF m, deriv_rxSteeringSector, localElemY_def]
  unfold rxDerivLinA rxDerivLinB; push_cast; ring

private theorem norm_rxDerivLinA_le (L M l : ℕ) (hM : 1 ≤ M) (F dF : ℝ → ℕ → ℝ) (θ : ℝ) :
    ‖rxDerivLinA L M l F dF θ‖ ≤
      (|dF θ l| + |F θ l| * Real.pi * (1 + |sectorInradiusFactor L|)) * (M : ℝ) := by
  unfold rxDerivLinA
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  set φ : ℝ := θ - sectorAngle L l
  set r : ℝ := -(((M : ℝ) - 1) / 2) * Real.cos φ - (M : ℝ) * sectorInradiusFactor L * Real.sin φ
  have hr_abs : |r| ≤ (1 + |sectorInradiusFactor L|) * (M : ℝ) := by
    have h1 : |-(((M : ℝ) - 1) / 2) * Real.cos φ| ≤ (M : ℝ) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ ((M : ℝ) - 1) / 2)]
      nlinarith [Real.abs_cos_le_one φ]
    have h2 : |(M : ℝ) * sectorInradiusFactor L * Real.sin φ| ≤
        |sectorInradiusFactor L| * (M : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (M : ℝ))]
      have hm_nn : 0 ≤ (M : ℝ) * |sectorInradiusFactor L| := by positivity
      linarith [mul_le_of_le_one_right hm_nn (Real.abs_sin_le_one φ)]
    have h_sub : |r| ≤ |-(((M : ℝ) - 1) / 2) * Real.cos φ| +
        |(M : ℝ) * sectorInradiusFactor L * Real.sin φ| := by
      dsimp [r]; simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (-(((M : ℝ) - 1) / 2) * Real.cos φ)
          (-((M : ℝ) * sectorInradiusFactor L * Real.sin φ))
    linarith
  calc ‖(dF θ l : ℂ) + (F θ l : ℂ) * (Complex.I * (Real.pi : ℂ) * (r : ℂ))‖
      ≤ ‖(dF θ l : ℂ)‖ + ‖(F θ l : ℂ) * (Complex.I * (Real.pi : ℂ) * (r : ℂ))‖ := norm_add_le _ _
    _ = |dF θ l| + |F θ l| * Real.pi * |r| := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_eq_abs]; ring
    _ ≤ (|dF θ l| + |F θ l| * Real.pi * (1 + |sectorInradiusFactor L|)) * (M : ℝ) := by
        have hF_pi_nn : 0 ≤ |F θ l| * Real.pi := by positivity
        nlinarith [abs_nonneg (dF θ l)]

private theorem norm_rxDerivLinB_le (L l : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    ‖rxDerivLinB L l F θ‖ ≤ |F θ l| * Real.pi := by
  unfold rxDerivLinB
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real,
    Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

private theorem cross_sector_exp_unit_ne_one {L l₁ l₂ : ℕ} (hL : 2 ≤ L)
    (hl₁ : l₁ ∈ Finset.Icc 1 L) (hl₂ : l₂ ∈ Finset.Icc 1 L) (hne : l₁ ≠ l₂) {θ : ℝ}
    (hc₁ : 0 < Real.cos (θ - sectorAngle L l₁)) (hc₂ : 0 < Real.cos (θ - sectorAngle L l₂)) :
    let z := Complex.exp (-Complex.I * ((2 * (Real.pi * crossSectorBeta2 L l₁ l₂ θ) : ℝ) : ℂ))
    ‖z‖ = 1 ∧ z ≠ 1 := by
  intro z
  have hβ_pos : 0 < |crossSectorBeta2 L l₁ l₂ θ| :=
    abs_crossSectorBeta2_pos_of_cos_pos hL hl₁ hl₂ hne hc₁ hc₂
  have hβ_lt : |crossSectorBeta2 L l₁ l₂ θ| < 1 :=
    abs_crossSectorBeta2_lt_one L l₁ l₂ θ (Or.inl hc₁)
  refine ⟨?_, fun hz_eq ↦ ?_⟩
  · dsimp [z]
    rw [show -Complex.I * ((2 * (Real.pi * crossSectorBeta2 L l₁ l₂ θ) : ℝ) : ℂ) =
      Complex.I * ((-(2 * (Real.pi * crossSectorBeta2 L l₁ l₂ θ)) : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_real]
  · have hn := norm_exp_neg_two_I_sub_one (Real.pi * crossSectorBeta2 L l₁ l₂ θ)
    rw [show Complex.exp (-Complex.I * ((2 * (Real.pi * crossSectorBeta2 L l₁ l₂ θ) : ℝ) : ℂ)) =
      z from rfl, hz_eq, sub_self, norm_zero] at hn
    linarith [abs_sin_pi_mul_pos hβ_pos hβ_lt]

/-! ### Cross-Sector Decay Limits -/

/-- Large-$M$ $O(1 / M)$ decay of the $M^2$-normalized cross-sector inner product between
receive-steering angular derivatives and receive steering vectors for distinct sectors $l_1 \ne l_2$
when $L \ge 2$. -/
theorem tendsto_cross_deriv_rx_mul_rx_div_sq (L : ℕ) (hL : 2 ≤ L) {l₁ l₂ : ℕ}
    (hl₁ : l₁ ∈ Finset.Icc 1 L) (hl₂ : l₂ ∈ Finset.Icc 1 L) (hne : l₁ ≠ l₂)
    (F dF : ℝ → ℕ → ℝ) (θ : ℝ)
    (hdF : ∀ l ∈ Finset.Icc 1 L, HasDerivAt (fun t ↦ F t l) (dF θ l) θ)
    (h_supp : ∀ l ∈ Finset.Icc 1 L,
      (F θ l ≠ 0 ∨ dF θ l ≠ 0) → 0 < Real.cos (θ - sectorAngle L l)) :
    Filter.Tendsto
      (fun M : ℕ ↦ (∑ m : Fin M,
        star (deriv (fun t ↦ patternWeightedRxSector L M l₁ F t m) θ) *
          patternWeightedRxSector L M l₂ F θ m) / ((M : ℝ) ^ 2 : ℂ))
      Filter.atTop (nhds 0) := by
  by_cases h_act : (F θ l₁ ≠ 0 ∨ dF θ l₁ ≠ 0) ∧ F θ l₂ ≠ 0
  · rcases cross_sector_exp_unit_ne_one hL hl₁ hl₂ hne (h_supp l₁ hl₁ h_act.1)
      (h_supp l₂ hl₂ (Or.inl h_act.2)) with ⟨hz1, hz_ne⟩
    set z : ℂ := Complex.exp (-Complex.I * ((2 * (Real.pi * crossSectorBeta2 L l₁ l₂ θ) : ℝ) : ℂ))
    rcases norm_geom_sums_bounds hz1 hz_ne with ⟨B₀, B₁, _, hB₀_nn, hB₁_nn, _, hB_all⟩
    set K₁ : ℝ := |dF θ l₁| + |F θ l₁| * Real.pi * (1 + |sectorInradiusFactor L|)
    set K_B : ℝ := |F θ l₁| * Real.pi
    set C_tot : ℝ := |F θ l₂| * (K₁ * B₀ + K_B * B₁)
    refine tendsto_zero_of_norm_le_div_natCast C_tot fun M hM ↦ ?_
    rcases hB_all M hM with ⟨hG₀, hG₁, _⟩
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    set φ_c : ℝ := -(Real.pi * (M : ℝ) * crossSectorBeta1 L l₁ l₂ θ) +
      Real.pi * ((M : ℝ) - 1) * crossSectorBeta2 L l₁ l₂ θ
    have h_sum_eq :
        (∑ m : Fin M, star (deriv (fun t ↦ patternWeightedRxSector L M l₁ F t m) θ) *
          patternWeightedRxSector L M l₂ F θ m) =
        Complex.exp (Complex.I * (φ_c : ℂ)) * (F θ l₂ : ℂ) *
          (star (rxDerivLinA L M l₁ F dF θ) * (∑ k ∈ Finset.range M, z ^ k) +
            star (rxDerivLinB L l₁ F θ) * (∑ k ∈ Finset.range M, (k : ℂ) * z ^ k)) := by
      have h_t : ∀ m : Fin M,
          star (deriv (fun t ↦ patternWeightedRxSector L M l₁ F t m) θ) *
            patternWeightedRxSector L M l₂ F θ m =
          Complex.exp (Complex.I * (φ_c : ℂ)) * (F θ l₂ : ℂ) *
            (star (rxDerivLinA L M l₁ F dF θ) * z ^ (m : ℕ) +
              star (rxDerivLinB L l₁ F θ) * (((m : ℕ) : ℂ) * z ^ (m : ℕ))) := fun m ↦ by
        rw [deriv_patternWeightedRxSector_eq_lin L M l₁ F dF θ (hdF l₁ hl₁) m,
          patternWeightedRxSector_def]
        have ha : star ((rxDerivLinA L M l₁ F dF θ + rxDerivLinB L l₁ F θ * ((m : ℕ) : ℂ)) *
              rxSteeringSector L M l₁ θ m) * ((F θ l₂ : ℂ) * rxSteeringSector L M l₂ θ m) =
            (F θ l₂ : ℂ) * (star (rxDerivLinA L M l₁ F dF θ) +
              star (rxDerivLinB L l₁ F θ) * ((m : ℕ) : ℂ)) *
              (star (rxSteeringSector L M l₁ θ m) * rxSteeringSector L M l₂ θ m) := by
          simp only [star_mul, star_add, star_natCast]; ring
        rw [ha, star_rxSteeringSector_mul_eq_exp_pow]; ring
      simp_rw [h_t, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ z ^ k) M,
        Fin.sum_univ_eq_sum_range (fun k ↦ (k : ℂ) * z ^ k) M]
    have h_num_le :
        ‖∑ m : Fin M, star (deriv (fun t ↦ patternWeightedRxSector L M l₁ F t m) θ) *
          patternWeightedRxSector L M l₂ F θ m‖ ≤ C_tot * (M : ℝ) := by
      rw [h_sum_eq, norm_mul, norm_mul, norm_exp_I_mul_real, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have h_in : ‖star (rxDerivLinA L M l₁ F dF θ) * (∑ k ∈ Finset.range M, z ^ k) +
            star (rxDerivLinB L l₁ F θ) * (∑ k ∈ Finset.range M, (k : ℂ) * z ^ k)‖ ≤
          (K₁ * B₀ + K_B * B₁) * (M : ℝ) := by
        calc _ ≤ ‖star (rxDerivLinA L M l₁ F dF θ) * (∑ k ∈ Finset.range M, z ^ k)‖ +
              ‖star (rxDerivLinB L l₁ F θ) * (∑ k ∈ Finset.range M, (k : ℂ) * z ^ k)‖ :=
              norm_add_le _ _
          _ = ‖rxDerivLinA L M l₁ F dF θ‖ * ‖∑ k ∈ Finset.range M, z ^ k‖ +
              ‖rxDerivLinB L l₁ F θ‖ * ‖∑ k ∈ Finset.range M, (k : ℂ) * z ^ k‖ := by
              rw [norm_mul, norm_star, norm_mul, norm_star]
          _ ≤ (K₁ * (M : ℝ)) * B₀ + K_B * (B₁ * (M : ℝ)) :=
              add_le_add (mul_le_mul (norm_rxDerivLinA_le L M l₁ hM F dF θ) hG₀ (norm_nonneg _)
                  (by positivity))
                (mul_le_mul (norm_rxDerivLinB_le L l₁ F θ) hG₁ (norm_nonneg _) (by positivity))
          _ = (K₁ * B₀ + K_B * B₁) * (M : ℝ) := by ring
      simpa only [C_tot, mul_assoc] using mul_le_mul_of_nonneg_left h_in (abs_nonneg (F θ l₂))
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    calc _ ≤ (C_tot * (M : ℝ)) / (M : ℝ) ^ 2 := div_le_div_of_nonneg_right h_num_le (by positivity)
      _ = C_tot / (M : ℝ) := by field_simp [hM_pos.ne']
  · refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun M _ ↦ ?_⟩)
    dsimp only; symm; rw [div_eq_zero_iff]; left
    have hz : (F θ l₁ = 0 ∧ dF θ l₁ = 0) ∨ F θ l₂ = 0 := by tauto
    rcases hz with ⟨h1, h2⟩ | h3
    · exact Finset.sum_eq_zero fun m _ ↦ by
        rw [deriv_patternWeightedRxSector L M l₁ F dF θ (hdF l₁ hl₁) m, h1, h2]; simp
    · exact Finset.sum_eq_zero fun m _ ↦ by rw [patternWeightedRxSector_def, h3]; simp

/-- Large-$M$ $O(1 / M)$ decay of the $M^3$-normalized cross-sector Gram inner product between
receive-steering angular derivatives for distinct sectors $l_1 \ne l_2$ when $L \ge 2$. -/
theorem tendsto_cross_deriv_rx_mul_deriv_rx_div_cube (L : ℕ) (hL : 2 ≤ L) {l₁ l₂ : ℕ}
    (hl₁ : l₁ ∈ Finset.Icc 1 L) (hl₂ : l₂ ∈ Finset.Icc 1 L) (hne : l₁ ≠ l₂)
    (F dF : ℝ → ℕ → ℝ) (θ : ℝ)
    (hdF : ∀ l ∈ Finset.Icc 1 L, HasDerivAt (fun t ↦ F t l) (dF θ l) θ)
    (h_supp : ∀ l ∈ Finset.Icc 1 L,
      (F θ l ≠ 0 ∨ dF θ l ≠ 0) → 0 < Real.cos (θ - sectorAngle L l)) :
    Filter.Tendsto
      (fun M : ℕ ↦ (∑ m : Fin M,
        star (deriv (fun t ↦ patternWeightedRxSector L M l₁ F t m) θ) *
          deriv (fun t ↦ patternWeightedRxSector L M l₂ F t m) θ) / ((M : ℝ) ^ 3 : ℂ))
      Filter.atTop (nhds 0) := by
  by_cases h_act : (F θ l₁ ≠ 0 ∨ dF θ l₁ ≠ 0) ∧ (F θ l₂ ≠ 0 ∨ dF θ l₂ ≠ 0)
  · rcases cross_sector_exp_unit_ne_one hL hl₁ hl₂ hne (h_supp l₁ hl₁ h_act.1)
      (h_supp l₂ hl₂ h_act.2) with ⟨hz1, hz_ne⟩
    set z : ℂ := Complex.exp (-Complex.I * ((2 * (Real.pi * crossSectorBeta2 L l₁ l₂ θ) : ℝ) : ℂ))
    rcases norm_geom_sums_bounds hz1 hz_ne with ⟨B₀, B₁, B₂, hB₀_nn, hB₁_nn, hB₂_nn, hB_all⟩
    set K₁ : ℝ := |dF θ l₁| + |F θ l₁| * Real.pi * (1 + |sectorInradiusFactor L|)
    set K₂ : ℝ := |dF θ l₂| + |F θ l₂| * Real.pi * (1 + |sectorInradiusFactor L|)
    set Q₁ : ℝ := |F θ l₁| * Real.pi; set Q₂ : ℝ := |F θ l₂| * Real.pi
    set C_tot : ℝ := K₁ * K₂ * B₀ + (K₁ * Q₂ + Q₁ * K₂) * B₁ + Q₁ * Q₂ * B₂
    refine tendsto_zero_of_norm_le_div_natCast C_tot fun M hM ↦ ?_
    rcases hB_all M hM with ⟨hG₀, hG₁, hG₂⟩
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    set φ_c : ℝ := -(Real.pi * (M : ℝ) * crossSectorBeta1 L l₁ l₂ θ) +
      Real.pi * ((M : ℝ) - 1) * crossSectorBeta2 L l₁ l₂ θ
    set A₁ : ℂ := rxDerivLinA L M l₁ F dF θ; set A₂ : ℂ := rxDerivLinA L M l₂ F dF θ
    set D₁ : ℂ := rxDerivLinB L l₁ F θ; set D₂ : ℂ := rxDerivLinB L l₂ F θ
    have h_sum_eq :
        (∑ m : Fin M, star (deriv (fun t ↦ patternWeightedRxSector L M l₁ F t m) θ) *
          deriv (fun t ↦ patternWeightedRxSector L M l₂ F t m) θ) =
        Complex.exp (Complex.I * (φ_c : ℂ)) *
          ((star A₁ * A₂) * (∑ k ∈ Finset.range M, z ^ k) +
            (star A₁ * D₂ + star D₁ * A₂) * (∑ k ∈ Finset.range M, (k : ℂ) * z ^ k) +
            (star D₁ * D₂) * (∑ k ∈ Finset.range M, (k : ℂ) ^ 2 * z ^ k)) := by
      have h_t : ∀ m : Fin M,
          star (deriv (fun t ↦ patternWeightedRxSector L M l₁ F t m) θ) *
            deriv (fun t ↦ patternWeightedRxSector L M l₂ F t m) θ =
          Complex.exp (Complex.I * (φ_c : ℂ)) *
            ((star A₁ * A₂) * z ^ (m : ℕ) +
              (star A₁ * D₂ + star D₁ * A₂) * (((m : ℕ) : ℂ) * z ^ (m : ℕ)) +
              (star D₁ * D₂) * (((m : ℕ) : ℂ) ^ 2 * z ^ (m : ℕ))) := fun m ↦ by
        rw [deriv_patternWeightedRxSector_eq_lin L M l₁ F dF θ (hdF l₁ hl₁) m,
          deriv_patternWeightedRxSector_eq_lin L M l₂ F dF θ (hdF l₂ hl₂) m]
        have ha : star ((A₁ + D₁ * ((m : ℕ) : ℂ)) * rxSteeringSector L M l₁ θ m) *
              ((A₂ + D₂ * ((m : ℕ) : ℂ)) * rxSteeringSector L M l₂ θ m) =
            (star A₁ + star D₁ * ((m : ℕ) : ℂ)) * (A₂ + D₂ * ((m : ℕ) : ℂ)) *
              (star (rxSteeringSector L M l₁ θ m) * rxSteeringSector L M l₂ θ m) := by
          simp only [star_mul, star_add, star_natCast]; ring
        rw [ha, star_rxSteeringSector_mul_eq_exp_pow]; ring
      simp_rw [h_t, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ z ^ k) M,
        Fin.sum_univ_eq_sum_range (fun k ↦ (k : ℂ) * z ^ k) M,
        Fin.sum_univ_eq_sum_range (fun k ↦ (k : ℂ) ^ 2 * z ^ k) M]
    have hA₁ := norm_rxDerivLinA_le L M l₁ hM F dF θ
    have hA₂ := norm_rxDerivLinA_le L M l₂ hM F dF θ
    have hD₁ := norm_rxDerivLinB_le L l₁ F θ; have hD₂ := norm_rxDerivLinB_le L l₂ F θ
    have h_num_le :
        ‖∑ m : Fin M, star (deriv (fun t ↦ patternWeightedRxSector L M l₁ F t m) θ) *
          deriv (fun t ↦ patternWeightedRxSector L M l₂ F t m) θ‖ ≤ C_tot * (M : ℝ) ^ 2 := by
      rw [h_sum_eq, norm_mul, norm_exp_I_mul_real, one_mul]
      set T₀ := (star A₁ * A₂) * (∑ k ∈ Finset.range M, z ^ k)
      set T₁ := (star A₁ * D₂ + star D₁ * A₂) * (∑ k ∈ Finset.range M, (k : ℂ) * z ^ k)
      set T₂ := (star D₁ * D₂) * (∑ k ∈ Finset.range M, (k : ℂ) ^ 2 * z ^ k)
      have ht0 : ‖T₀‖ ≤ K₁ * K₂ * B₀ * (M : ℝ) ^ 2 := by
        dsimp [T₀]; rw [norm_mul, norm_mul, Complex.norm_conj]
        have h := mul_le_mul (mul_le_mul hA₁ hA₂ (norm_nonneg _) (by positivity)) hG₀
          (norm_nonneg _) (by positivity)
        calc ‖A₁‖ * ‖A₂‖ * ‖∑ k ∈ Finset.range M, z ^ k‖
            ≤ (K₁ * (M : ℝ)) * (K₂ * (M : ℝ)) * B₀ := h
          _ = K₁ * K₂ * B₀ * (M : ℝ) ^ 2 := by ring
      have ht1 : ‖T₁‖ ≤ (K₁ * Q₂ + Q₁ * K₂) * B₁ * (M : ℝ) ^ 2 := by
        dsimp [T₁]; rw [norm_mul]
        have hm : ‖star A₁ * D₂ + star D₁ * A₂‖ ≤ (K₁ * Q₂ + Q₁ * K₂) * (M : ℝ) := by
          calc _ ≤ ‖star A₁ * D₂‖ + ‖star D₁ * A₂‖ := norm_add_le _ _
            _ = ‖A₁‖ * ‖D₂‖ + ‖D₁‖ * ‖A₂‖ := by simp only [norm_mul, norm_star]
            _ ≤ (K₁ * (M : ℝ)) * Q₂ + Q₁ * (K₂ * (M : ℝ)) :=
              add_le_add (mul_le_mul hA₁ hD₂ (norm_nonneg _) (by positivity))
                (mul_le_mul hD₁ hA₂ (norm_nonneg _) (by positivity))
            _ = (K₁ * Q₂ + Q₁ * K₂) * (M : ℝ) := by ring
        have h := mul_le_mul hm hG₁ (norm_nonneg _) (by positivity)
        calc ‖star A₁ * D₂ + star D₁ * A₂‖ * ‖∑ k ∈ Finset.range M, (k : ℂ) * z ^ k‖
            ≤ ((K₁ * Q₂ + Q₁ * K₂) * (M : ℝ)) * (B₁ * (M : ℝ)) := h
          _ = (K₁ * Q₂ + Q₁ * K₂) * B₁ * (M : ℝ) ^ 2 := by ring
      have ht2 : ‖T₂‖ ≤ Q₁ * Q₂ * B₂ * (M : ℝ) ^ 2 := by
        dsimp [T₂]; rw [norm_mul, norm_mul, Complex.norm_conj]
        have h := mul_le_mul (mul_le_mul hD₁ hD₂ (norm_nonneg _) (by positivity)) hG₂
          (norm_nonneg _) (by positivity)
        calc ‖D₁‖ * ‖D₂‖ * ‖∑ k ∈ Finset.range M, (k : ℂ) ^ 2 * z ^ k‖
            ≤ (Q₁ * Q₂) * (B₂ * (M : ℝ) ^ 2) := h
          _ = Q₁ * Q₂ * B₂ * (M : ℝ) ^ 2 := by ring
      calc ‖T₀ + T₁ + T₂‖ ≤ ‖T₀ + T₁‖ + ‖T₂‖ := norm_add_le _ _
        _ ≤ ‖T₀‖ + ‖T₁‖ + ‖T₂‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ C_tot * (M : ℝ) ^ 2 := by dsimp [C_tot]; linarith
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    calc _ ≤ (C_tot * (M : ℝ) ^ 2) / (M : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right h_num_le (by positivity)
      _ = C_tot / (M : ℝ) := by field_simp [hM_pos.ne']
  · refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun M _ ↦ ?_⟩)
    dsimp only; symm; rw [div_eq_zero_iff]; left
    have hz : (F θ l₁ = 0 ∧ dF θ l₁ = 0) ∨ (F θ l₂ = 0 ∧ dF θ l₂ = 0) := by tauto
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Finset.sum_eq_zero fun m _ ↦ by
        rw [deriv_patternWeightedRxSector L M l₁ F dF θ (hdF l₁ hl₁) m, h1, h2]; simp
    · exact Finset.sum_eq_zero fun m _ ↦ by
        rw [deriv_patternWeightedRxSector L M l₂ F dF θ (hdF l₂ hl₂) m, h1, h2]; simp

end Papers.arxiv_2406_15945
