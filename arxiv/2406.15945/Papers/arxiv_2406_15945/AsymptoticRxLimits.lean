module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Xiaodan Shao, Hongyu Li,
   Bruno Clerckx, Rui Zhang, "Full-Space Wireless Sensing Enabled by Multi-Sector Intelligent
   Surfaces", arXiv:2406.15945 (v1), https://arxiv.org/abs/2406.15945. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15945.PeriodicDftKronecker
import Papers.arxiv_2406_15945.DirichletSpatialFreq
public import Papers.arxiv_2406_15945.ScalingExpectationsAndErrata

/-!
# Receive-Steering Asymptotics, $\Gamma_{\mathrm{S}}$ Limit, and Probing Power Limit

This module establishes shared algebraic, summation, and filter helpers together with the
large-array ($M \to \infty$) asymptotic limits for the receive steering vector and probing power:
the exact $M_{\mathrm{S}}^3 + O(M_{\mathrm{S}})$ decomposition of `angleRateSqExact`
(`angleRateSqExact_eq_rxDerivNormSqLead_add`), the cubic-normalized angle-rate limit
(`tendsto_angleRateSqExact_div_cube`), the receive nuisance-projection factor limit
(`tendsto_gammaFactorExact_rx`), and the element-normalized probing-power limit
(`tendsto_probingPowerExact_div_M`).

## Main declarations

* `Papers.arxiv_2406_15945.star_mul_self_eq_norm_sq`, `sum_fin_succ_eq_sum_Icc`,
  `tendsto_finset_sum_nat`, `abs_sin_pi_mul_pos`, `abs_crossSectorBeta2_pos_of_cos_pos`,
  `tendsto_zero_of_norm_le_div_natCast`, `tendsto_inv_natCast_sq_zero`,
  `norm_deriv_patternWeightedRxSector_sq_eq`, `sum_star_deriv_rxPatternVec_mul`:
  Shared algebraic, summation, cross-sector positivity, $O(1 / M)$ decay, and receive-steering
  inner-product helpers.
* `Papers.arxiv_2406_15945.angleRateSqExact_eq_rxDerivNormSqLead_add`,
  `tendsto_angleRateSqExact_div_cube`:
  Exact $M_{\mathrm{S}}^3 + O(M_{\mathrm{S}})$ decomposition and cubic limit of
  `angleRateSqExact`.
* `Papers.arxiv_2406_15945.tendsto_gammaFactorExact_rx`:
  Large-$M_{\mathrm{S}}$ `Filter.Tendsto` convergence of `gammaFactorExact` on `rxPatternVec` to
  `gammaAsympDerived` for $L \ge 2$.
* `Papers.arxiv_2406_15945.tendsto_probingPowerExact_div_M`:
  Large-$M$ `Filter.Tendsto` convergence of `probingPowerExact P_tr L M F θ / M` to
  $P^{\mathrm{tr}} \sum_{l=1}^L F(\theta, l)^2$ for $L \ge 2$.

## Source correspondence

* Section III.A.
* Section III.B.
* Appendix A.1.
* Appendix A.2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_15945

open scoped Matrix ComplexConjugate

/-! ### Algebraic, Summation, and Filter Helpers -/

/-- Complex norm-squared identity $\overline{z} z = \|z\|^2$. -/
theorem star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [Complex.sq_norm, Complex.normSq_apply]; ring

/-- Re-indexing a `Fin L` sum over `i.1 + 1` to `Finset.Icc 1 L`. -/
theorem sum_fin_succ_eq_sum_Icc {α : Type*} [AddCommMonoid α] (L : ℕ) (g : ℕ → α) :
    (∑ i : Fin L, g (i.1 + 1)) = ∑ l ∈ Finset.Icc 1 L, g l := by
  refine Finset.sum_bij (fun (i : Fin L) _ ↦ i.1 + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun l hl ↦ let ⟨h1, h2⟩ := Finset.mem_Icc.mp hl; ⟨⟨l - 1, by omega⟩, Finset.mem_univ _,
      by dsimp; omega⟩)
    (fun _ _ ↦ rfl)

/-- Convergence of a finite sum of `ℕ`-indexed sequences in a topological additive monoid. -/
theorem tendsto_finset_sum_nat {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {a : ι → E}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Strict positivity of $|\sin(\pi x)|$ for $0 < |x| < 1$. -/
theorem abs_sin_pi_mul_pos {x : ℝ} (hx_pos : 0 < |x|) (hx_lt : |x| < 1) :
    0 < |Real.sin (Real.pi * x)| := by
  have hs : 0 < Real.sin (Real.pi * |x|) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx_pos) (by nlinarith [Real.pi_pos])
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at hs; exact abs_pos.mpr hs.ne'
  · rw [show Real.pi * x = -(Real.pi * |x|) by rw [abs_of_neg hx]; ring,
      Real.sin_neg, abs_neg]; exact abs_pos.mpr hs.ne'

/-- Strict positivity of $|\beta_2|$ for distinct co-illuminated sectors when $L \ge 2$. -/
theorem abs_crossSectorBeta2_pos_of_cos_pos {L l₁ l₂ : ℕ} (hL : 2 ≤ L)
    (hl₁ : l₁ ∈ Finset.Icc 1 L) (hl₂ : l₂ ∈ Finset.Icc 1 L) (hne : l₁ ≠ l₂) {θ : ℝ}
    (hc₁ : 0 < Real.cos (θ - sectorAngle L l₁)) (hc₂ : 0 < Real.cos (θ - sectorAngle L l₂)) :
    0 < |crossSectorBeta2 L l₁ l₂ θ| := by
  by_cases hL2 : L = 2
  · subst hL2
    exfalso
    have h_cases : (l₁ = 1 ∧ l₂ = 2) ∨ (l₁ = 2 ∧ l₂ = 1) := by
      simp only [Finset.mem_Icc] at hl₁ hl₂; omega
    have ha1 : Real.cos (θ - sectorAngle 2 1) = -Real.cos θ := by
      rw [show θ - sectorAngle 2 1 = θ - Real.pi by rw [sectorAngle_def]; push_cast; ring,
        Real.cos_sub_pi]
    have ha2 : Real.cos (θ - sectorAngle 2 2) = Real.cos θ := by
      rw [sectorAngle_two_two, Real.cos_sub_two_pi]
    rcases h_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ha1] at hc₁; rw [ha2] at hc₂; linarith
    · rw [ha2] at hc₁; rw [ha1] at hc₂; linarith
  · have hL3 : 3 ≤ L := by omega
    exact lt_of_lt_of_le (sq_pos_of_pos (sin_pi_div_pos hL))
      (abs_crossSectorBeta2_ge_sin_sq L hL3 l₁ l₂ hl₁ hl₂ hne θ hc₁.le hc₂.le)

/-- An $O(1 / M)$ norm bound implies `Filter.Tendsto` convergence to $0$ as $M \to \infty$. -/
theorem tendsto_zero_of_norm_le_div_natCast {E : Type*} [SeminormedAddCommGroup E]
    {f : ℕ → E} (C : ℝ) (hf : ∀ M : ℕ, 1 ≤ M → ‖f M‖ ≤ C / (M : ℝ)) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases exists_nat_gt (C / ε) with ⟨N, hN⟩
  refine ⟨max N 1, fun M hM ↦ ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    (le_trans (le_max_right N 1) hM))
  rw [dist_zero_right]
  refine lt_of_le_of_lt (hf M (le_trans (le_max_right N 1) hM)) ((div_lt_iff₀ hM_pos).mpr ?_)
  have h_lt : C / ε < (M : ℝ) :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr (le_trans (le_max_left N 1) hM))
  linarith [(div_lt_iff₀ hε).mp h_lt]

/-- Inverse quadratic decay $(M^2)^{-1} \to 0$ as $M \to \infty$. -/
theorem tendsto_inv_natCast_sq_zero :
    Filter.Tendsto (fun M : ℕ ↦ ((M : ℝ) ^ 2)⁻¹) Filter.atTop (nhds (0 : ℝ)) := by
  refine tendsto_zero_of_norm_le_div_natCast 1 fun M hM ↦ ?_
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  rw [Real.norm_of_nonneg (by positivity), inv_eq_one_div]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)

/-- Exact squared norm decomposition for the angular derivative of `patternWeightedRxSector`. -/
theorem norm_deriv_patternWeightedRxSector_sq_eq (L M l : ℕ) (F dF : ℝ → ℕ → ℝ) (θ : ℝ)
    (hF : HasDerivAt (fun t ↦ F t l) (dF θ l) θ) (m : Fin M) :
    ‖deriv (fun t ↦ patternWeightedRxSector L M l F t m) θ‖ ^ 2 =
      (dF θ l) ^ 2 + (F θ l) ^ 2 * ‖deriv (fun t ↦ rxSteeringSector L M l t m) θ‖ ^ 2 := by
  rw [deriv_patternWeightedRxSector L M l F dF θ hF m]
  set a : ℂ := rxSteeringSector L M l θ m
  set r : ℝ := localElemY M m * Real.cos (θ - sectorAngle L l) -
    (M : ℝ) * sectorInradiusFactor L * Real.sin (θ - sectorAngle L l)
  rw [show deriv (fun t ↦ rxSteeringSector L M l t m) θ =
    Complex.I * ((Real.pi * r : ℝ) : ℂ) * a by
      rw [deriv_rxSteeringSector]; dsimp [a, r]; push_cast; ring]
  rw [show (dF θ l : ℂ) * a + (F θ l : ℂ) * (Complex.I * ((Real.pi * r : ℝ) : ℂ) * a) =
    ((dF θ l : ℂ) + Complex.I * ((F θ l * (Real.pi * r) : ℝ) : ℂ)) * a by push_cast; ring,
    norm_mul, norm_rxSteeringSector, mul_one, norm_mul, norm_mul, Complex.norm_I, one_mul,
    norm_rxSteeringSector, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_mul_re, Complex.I_mul_im]; ring

/-- Exact inner product $\dot{\mathbf{a}}^{\mathrm{p}}(\theta)^H \mathbf{a}^{\mathrm{p}}(\theta)$
for the receive pattern-weighted steering vector. -/
theorem sum_star_deriv_rxPatternVec_mul (L M_S : ℕ) (F_S dF_S : ℝ → ℕ → ℝ) (θ : ℝ)
    (hFS : ∀ l ∈ Finset.Icc 1 L, HasDerivAt (fun t ↦ F_S t l) (dF_S θ l) θ) :
    ∑ r : Fin L × Fin M_S,
      star (deriv (fun t ↦ patternWeightedRxSector L M_S (r.1.1 + 1) F_S t r.2) θ) *
        rxPatternVec L M_S F_S θ r =
      (((M_S : ℝ) * ∑ l ∈ Finset.Icc 1 L, dF_S θ l * F_S θ l : ℝ) : ℂ) +
        Complex.I * ((Real.pi * (M_S : ℝ) ^ 2 *
          ∑ l ∈ Finset.Icc 1 L,
            (F_S θ l) ^ 2 *
              (sectorInradiusFactor L * Real.sin (θ - sectorAngle L l)) : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type]; simp_rw [rxPatternVec_def]
  rw [sum_fin_succ_eq_sum_Icc L (fun l ↦ ∑ m : Fin M_S,
    star (deriv (fun t ↦ patternWeightedRxSector L M_S l F_S t m) θ) *
      patternWeightedRxSector L M_S l F_S θ m)]
  have h_sec : ∀ l ∈ Finset.Icc 1 L,
      (∑ m : Fin M_S, star (deriv (fun t ↦ patternWeightedRxSector L M_S l F_S t m) θ) *
          patternWeightedRxSector L M_S l F_S θ m) =
      (((M_S : ℝ) * (dF_S θ l * F_S θ l) : ℝ) : ℂ) +
        Complex.I * ((Real.pi * (M_S : ℝ) ^ 2 *
          ((F_S θ l) ^ 2 *
            (sectorInradiusFactor L * Real.sin (θ - sectorAngle L l))) : ℝ) : ℂ) := by
    intro l hl
    have h_m : ∀ m : Fin M_S,
        star (deriv (fun t ↦ patternWeightedRxSector L M_S l F_S t m) θ) *
          patternWeightedRxSector L M_S l F_S θ m =
        ((dF_S θ l * F_S θ l : ℝ) : ℂ) + ((F_S θ l) ^ 2 : ℂ) *
          (star (deriv (fun t ↦ rxSteeringSector L M_S l t m) θ) *
            rxSteeringSector L M_S l θ m) := by
      intro m
      rw [deriv_patternWeightedRxSector L M_S l F_S dF_S θ (hFS l hl) m,
        patternWeightedRxSector_def]
      have ha :
          star ((dF_S θ l : ℂ) * rxSteeringSector L M_S l θ m +
              (F_S θ l : ℂ) * deriv (fun t ↦ rxSteeringSector L M_S l t m) θ) *
            ((F_S θ l : ℂ) * rxSteeringSector L M_S l θ m) =
          ((dF_S θ l * F_S θ l : ℝ) : ℂ) *
            (star (rxSteeringSector L M_S l θ m) * rxSteeringSector L M_S l θ m) +
          ((F_S θ l) ^ 2 : ℂ) * (star (deriv (fun t ↦ rxSteeringSector L M_S l t m) θ) *
            rxSteeringSector L M_S l θ m) := by
        simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
      rw [ha, star_rxSteeringSector_mul_self, mul_one]
    simp_rw [h_m, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_star_deriv_rxSteeringSector_mul_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  rw [Finset.sum_congr rfl h_sec, Finset.sum_add_distrib]; push_cast
  simp_rw [← Finset.mul_sum]

/-! ### Receive Steering Asymptotics and Large-$M_{\mathrm{S}}$ Limit of $\Gamma_{\mathrm{S}}$ -/

/-- Exact closed-form evaluation of the squared angle rate `angleRateSqExact` into its
$M_{\mathrm{S}}^3$ leading term `rxDerivNormSqLead` and exact $O(M_{\mathrm{S}})$ remainder. -/
theorem angleRateSqExact_eq_rxDerivNormSqLead_add (L M_S : ℕ) (F_S dF_S : ℝ → ℕ → ℝ) (θ : ℝ)
    (hFS : ∀ l ∈ Finset.Icc 1 L, HasDerivAt (fun t ↦ F_S t l) (dF_S θ l) θ) :
    angleRateSqExact L M_S F_S θ =
      rxDerivNormSqLead L M_S F_S θ +
        (M_S : ℝ) * ((∑ l ∈ Finset.Icc 1 L, (dF_S θ l) ^ 2) -
          Real.pi ^ 2 / 12 *
            ∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2 * Real.cos (θ - sectorAngle L l) ^ 2) := by
  rw [angleRateSqExact_def]
  have h_sec : ∀ l ∈ Finset.Icc 1 L,
      (∑ m : Fin M_S, ‖deriv (fun t ↦ patternWeightedRxSector L M_S l F_S t m) θ‖ ^ 2) =
        (M_S : ℝ) * (dF_S θ l) ^ 2 +
          (F_S θ l) ^ 2 *
            ∑ m : Fin M_S, ‖deriv (fun t ↦ rxSteeringSector L M_S l t m) θ‖ ^ 2 := by
    intro l hl
    simp_rw [norm_deriv_patternWeightedRxSector_sq_eq L M_S l F_S dF_S θ (hFS l hl),
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_congr rfl h_sec, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_weighted_norm_deriv_rxSteeringSector_sq_eq_lead_sub]; ring

/-- Large-array limit of the cubic-normalized squared angle rate
$r^2(\theta) / M_{\mathrm{S}}^3$. -/
theorem tendsto_angleRateSqExact_div_cube (L : ℕ) (F_S dF_S : ℝ → ℕ → ℝ) (θ : ℝ)
    (hFS : ∀ l ∈ Finset.Icc 1 L, HasDerivAt (fun t ↦ F_S t l) (dF_S θ l) θ) :
    Filter.Tendsto (fun M_S : ℕ ↦ angleRateSqExact L M_S F_S θ / (M_S : ℝ) ^ 3)
      Filter.atTop
      (nhds (∑ l ∈ Finset.Icc 1 L,
        Real.pi ^ 2 * (F_S θ l) ^ 2 *
          (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
            sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2))) := by
  set R₀ : ℝ := ∑ l ∈ Finset.Icc 1 L,
    Real.pi ^ 2 * (F_S θ l) ^ 2 *
      (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
        sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2)
  set C₁ : ℝ := (∑ l ∈ Finset.Icc 1 L, (dF_S θ l) ^ 2) -
    Real.pi ^ 2 / 12 * ∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2 * Real.cos (θ - sectorAngle L l) ^ 2
  have h_lim : Filter.Tendsto (fun M_S : ℕ ↦ R₀ + C₁ * ((M_S : ℝ) ^ 2)⁻¹)
      Filter.atTop (nhds R₀) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_inv_natCast_sq_zero.const_mul C₁)
  refine h_lim.congr' (Filter.eventually_atTop.mpr ⟨1, fun M_S hM ↦ ?_⟩)
  dsimp only
  rw [angleRateSqExact_eq_rxDerivNormSqLead_add L M_S F_S dF_S θ hFS, rxDerivNormSqLead_def,
    ← Finset.sum_mul]
  dsimp [R₀, C₁]; field_simp [Nat.cast_ne_zero.mpr (by omega : M_S ≠ 0)]

/-- Large-$M_{\mathrm{S}}$ asymptotic limit of the exact receive nuisance-projection factor
`gammaFactorExact` toward `gammaAsympDerived` for $L \ge 2$. -/
theorem tendsto_gammaFactorExact_rx (L : ℕ) (hL : 2 ≤ L) (F_S dF_S : ℝ → ℕ → ℝ) (θ : ℝ)
    (hFS : ∀ l ∈ Finset.Icc 1 L, HasDerivAt (fun t ↦ F_S t l) (dF_S θ l) θ)
    (h_den : 0 < (∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2) *
      (∑ l ∈ Finset.Icc 1 L,
        (F_S θ l) ^ 2 *
          (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
            sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2))) :
    Filter.Tendsto
      (fun M_S : ℕ ↦ gammaFactorExact (rxPatternVec L M_S F_S θ)
        (fun r ↦ deriv (fun t ↦ patternWeightedRxSector L M_S (r.1.1 + 1) F_S t r.2) θ))
      Filter.atTop (nhds (gammaAsympDerived L F_S θ)) := by
  have hsin_pos : 0 < Real.sin (Real.pi / (L : ℝ)) := sin_pi_div_pos hL
  set S₀ : ℝ := ∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2
  set D₀ : ℝ := ∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2 *
    (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
      sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2)
  set A₀ : ℝ := ∑ l ∈ Finset.Icc 1 L, dF_S θ l * F_S θ l
  set B₀ : ℝ := ∑ l ∈ Finset.Icc 1 L,
    (F_S θ l) ^ 2 * (sectorInradiusFactor L * Real.sin (θ - sectorAngle L l))
  have h_v : ∀ M_S : ℕ, (∑ r : Fin L × Fin M_S, ‖rxPatternVec L M_S F_S θ r‖ ^ 2) =
      S₀ * (M_S : ℝ) := fun M_S ↦ by
    rw [Fintype.sum_prod_type]; simp_rw [rxPatternVec_def]
    rw [sum_fin_succ_eq_sum_Icc L (fun l ↦ ∑ m : Fin M_S,
      ‖patternWeightedRxSector L M_S l F_S θ m‖ ^ 2),
      sum_norm_patternWeightedRxSector_sq, ← Finset.sum_mul]
  have h_dv : ∀ M_S : ℕ, (∑ r : Fin L × Fin M_S,
        ‖deriv (fun t ↦ patternWeightedRxSector L M_S (r.1.1 + 1) F_S t r.2) θ‖ ^ 2) =
      angleRateSqExact L M_S F_S θ := fun M_S ↦ by
    rw [Fintype.sum_prod_type, angleRateSqExact_def,
      sum_fin_succ_eq_sum_Icc L (fun l ↦ ∑ m : Fin M_S,
        ‖deriv (fun t ↦ patternWeightedRxSector L M_S l F_S t m) θ‖ ^ 2)]
  have h_in : ∀ M_S : ℕ,
      ‖∑ r : Fin L × Fin M_S,
        star (deriv (fun t ↦ patternWeightedRxSector L M_S (r.1.1 + 1) F_S t r.2) θ) *
          rxPatternVec L M_S F_S θ r‖ ^ 2 =
      (M_S : ℝ) ^ 2 * A₀ ^ 2 + Real.pi ^ 2 * (M_S : ℝ) ^ 4 * B₀ ^ 2 := fun M_S ↦ by
    rw [sum_star_deriv_rxPatternVec_mul L M_S F_S dF_S θ hFS, Complex.sq_norm,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_mul_re, Complex.I_mul_im]; ring
  have h_num : Filter.Tendsto (fun M_S : ℕ ↦ A₀ ^ 2 * ((M_S : ℝ) ^ 2)⁻¹ + Real.pi ^ 2 * B₀ ^ 2)
      Filter.atTop (nhds (Real.pi ^ 2 * B₀ ^ 2)) := by
    simpa only [mul_zero, zero_add] using
      (tendsto_inv_natCast_sq_zero.const_mul (A₀ ^ 2)).add tendsto_const_nhds
  have h_den_lim : Filter.Tendsto
      (fun M_S : ℕ ↦ (angleRateSqExact L M_S F_S θ / (M_S : ℝ) ^ 3) * S₀)
      Filter.atTop (nhds ((Real.pi ^ 2 * D₀) * S₀)) := by
    have h_eq : (∑ l ∈ Finset.Icc 1 L, Real.pi ^ 2 * (F_S θ l) ^ 2 *
        (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
          sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2)) =
        Real.pi ^ 2 * D₀ := by
      dsimp [D₀]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← h_eq]; exact (tendsto_angleRateSqExact_div_cube L F_S dF_S θ hFS).mul tendsto_const_nhds
  have h_den_ne : (Real.pi ^ 2 * D₀) * S₀ ≠ 0 := by
    have hpi2 : 0 < Real.pi ^ 2 * (2 * Real.sin (Real.pi / (L : ℝ))) := by positivity
    nlinarith [Real.pi_pos, h_den, hpi2]
  have h_comb := (tendsto_const_nhds (x := (1 : ℝ))).sub (h_num.div h_den_lim h_den_ne)
  have h_eq : 1 - (Real.pi ^ 2 * B₀ ^ 2) / ((Real.pi ^ 2 * D₀) * S₀) =
      gammaAsympDerived L F_S θ := by
    rw [gammaAsympDerived_def]; dsimp only [S₀, D₀, B₀]
    have hS₀_ne : (∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2) ≠ 0 := left_ne_zero_of_mul h_den.ne'
    have hD₀_ne : (∑ l ∈ Finset.Icc 1 L, (F_S θ l) ^ 2 *
      (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
        sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2)) ≠ 0 :=
      right_ne_zero_of_mul h_den.ne'
    field_simp [pow_ne_zero 2 Real.pi_ne_zero, hS₀_ne, hD₀_ne]
    congr 1; simp only [mul_assoc, mul_left_comm]
  rw [← h_eq]
  refine h_comb.congr' (Filter.eventually_atTop.mpr ⟨1, fun M_S hM ↦ ?_⟩)
  dsimp only
  have hM_ne : (M_S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [gammaFactorExact_def, h_in M_S, h_dv M_S, h_v M_S]; congr 1
  set R_val : ℝ := angleRateSqExact L M_S F_S θ
  calc (A₀ ^ 2 * ((M_S : ℝ) ^ 2)⁻¹ + Real.pi ^ 2 * B₀ ^ 2) / ((R_val / (M_S : ℝ) ^ 3) * S₀)
      = ((A₀ ^ 2 * ((M_S : ℝ) ^ 2)⁻¹ + Real.pi ^ 2 * B₀ ^ 2) * (M_S : ℝ) ^ 4) /
          (((R_val / (M_S : ℝ) ^ 3) * S₀) * (M_S : ℝ) ^ 4) := by
        rw [mul_div_mul_right _ _ (pow_ne_zero 4 hM_ne)]
    _ = ((M_S : ℝ) ^ 2 * A₀ ^ 2 + Real.pi ^ 2 * (M_S : ℝ) ^ 4 * B₀ ^ 2) /
          (R_val * (S₀ * (M_S : ℝ))) := by congr 1 <;> field_simp [hM_ne]

/-! ### Probing Power Asymptotics for $L \ge 2$ -/

/-- Large-$M$ asymptotic limit of the element-normalized probing power $e(\theta) / M$: under
half-space antenna support for $L \ge 2$, cross-sector Dirichlet terms decay as $O(1 / M)$ so
$e(\theta) / M \to P^{\mathrm{tr}} \sum_{l=1}^L F(\theta, l)^2$. -/
theorem tendsto_probingPowerExact_div_M (P_tr : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (h_supp : ∀ l ∈ Finset.Icc 1 L, F θ l ≠ 0 → 0 < Real.cos (θ - sectorAngle L l)) :
    Filter.Tendsto (fun M : ℕ ↦ probingPowerExact P_tr L M F θ / (M : ℝ))
      Filter.atTop (nhds (P_tr * ∑ l ∈ Finset.Icc 1 L, (F θ l) ^ 2)) := by
  have h_double : ∀ M : ℕ,
      (∑ m : Fin M, ‖∑ l ∈ Finset.Icc 1 L, patternWeightedTxSector L M l F θ m‖ ^ 2) =
        ∑ l₁ ∈ Finset.Icc 1 L, ∑ l₂ ∈ Finset.Icc 1 L,
          (∑ m : Fin M, star (patternWeightedTxSector L M l₁ F θ m) *
            patternWeightedTxSector L M l₂ F θ m).re := fun M ↦ by
    have h_c : ((∑ m : Fin M, ‖∑ l ∈ Finset.Icc 1 L,
          patternWeightedTxSector L M l F θ m‖ ^ 2 : ℝ) : ℂ) =
        ∑ l₁ ∈ Finset.Icc 1 L, ∑ l₂ ∈ Finset.Icc 1 L, ∑ m : Fin M,
          star (patternWeightedTxSector L M l₁ F θ m) * patternWeightedTxSector L M l₂ F θ m := by
      rw [Complex.ofReal_sum]
      simp_rw [← star_mul_self_eq_norm_sq, star_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    simpa only [Complex.ofReal_re, Complex.re_sum] using congrArg Complex.re h_c
  have h_pair : ∀ l₁ ∈ Finset.Icc 1 L, ∀ l₂ ∈ Finset.Icc 1 L,
      Filter.Tendsto (fun M : ℕ ↦ (∑ m : Fin M,
        star (patternWeightedTxSector L M l₁ F θ m) *
          patternWeightedTxSector L M l₂ F θ m).re / (M : ℝ))
        Filter.atTop (nhds (if l₁ = l₂ then (F θ l₁) ^ 2 else 0)) := by
    intro l₁ hl₁ l₂ hl₂
    by_cases h_eq : l₁ = l₂
    · subst h_eq; simp only [ite_true]
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
      dsimp only
      simp_rw [star_mul_self_eq_norm_sq, norm_patternWeightedTxSector_sq, ← Complex.ofReal_sum,
        Complex.ofReal_re, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [Nat.cast_ne_zero.mpr (by omega : M ≠ 0)]
    · simp only [h_eq, ite_false]
      by_cases hF0 : F θ l₁ = 0 ∨ F θ l₂ = 0
      · refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun M _ ↦ ?_⟩)
        dsimp only; rcases hF0 with h1 | h2
        · simp [patternWeightedTxSector_def, h1]
        · simp [patternWeightedTxSector_def, h2]
      · have hF₁ : F θ l₁ ≠ 0 := fun h ↦ hF0 (Or.inl h)
        have hF₂ : F θ l₂ ≠ 0 := fun h ↦ hF0 (Or.inr h)
        have hc₁ := h_supp l₁ hl₁ hF₁; have hc₂ := h_supp l₂ hl₂ hF₂
        set β₂ : ℝ := crossSectorBeta2 L l₁ l₂ θ
        have hβ_pos : 0 < |β₂| := abs_crossSectorBeta2_pos_of_cos_pos hL hl₁ hl₂ h_eq hc₁ hc₂
        have hβ_lt : |β₂| < 1 := abs_crossSectorBeta2_lt_one L l₁ l₂ θ (Or.inl hc₁)
        have h_sin_pos := abs_sin_pi_mul_pos hβ_pos hβ_lt
        set C_b : ℝ := |F θ l₁ * F θ l₂| / |Real.sin (Real.pi * β₂)|
        refine tendsto_zero_of_norm_le_div_natCast C_b fun M hM ↦ ?_
        have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
        have h_pull : (∑ m : Fin M, star (patternWeightedTxSector L M l₁ F θ m) *
              patternWeightedTxSector L M l₂ F θ m) =
            ((F θ l₁ * F θ l₂ : ℝ) : ℂ) *
              star (∑ m : Fin M, star (rxSteeringSector L M l₁ θ m) *
                rxSteeringSector L M l₂ θ m) := by
          rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [patternWeightedTxSector_eq_star_patternWeightedRxSector,
            patternWeightedTxSector_eq_star_patternWeightedRxSector,
            patternWeightedRxSector_def, patternWeightedRxSector_def]
          simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
        have h_le : |(∑ m : Fin M, star (patternWeightedTxSector L M l₁ F θ m) *
            patternWeightedTxSector L M l₂ F θ m).re| ≤ C_b := by
          refine le_trans (Complex.abs_re_le_norm _) ?_
          rw [h_pull, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
            norm_sum_star_rxSteeringSector_mul_eq L M l₁ l₂ θ hβ_pos hβ_lt, abs_div]
          dsimp [C_b]; rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right
            (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) h_sin_pos.le
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hM_pos]
        exact div_le_div_of_nonneg_right h_le hM_pos.le
  have h_sum_t :
      Filter.Tendsto (fun M : ℕ ↦ ∑ l₁ ∈ Finset.Icc 1 L, ∑ l₂ ∈ Finset.Icc 1 L,
          (∑ m : Fin M, star (patternWeightedTxSector L M l₁ F θ m) *
            patternWeightedTxSector L M l₂ F θ m).re / (M : ℝ))
        Filter.atTop (nhds (∑ l ∈ Finset.Icc 1 L, (F θ l) ^ 2)) := by
    have h_o := tendsto_finset_sum_nat (Finset.Icc 1 L) fun l₁ hl₁ ↦
      tendsto_finset_sum_nat (Finset.Icc 1 L) fun l₂ hl₂ ↦ h_pair l₁ hl₁ l₂ hl₂
    have h_d : (∑ l₁ ∈ Finset.Icc 1 L, ∑ l₂ ∈ Finset.Icc 1 L,
        if l₁ = l₂ then (F θ l₁) ^ 2 else (0 : ℝ)) = ∑ l₁ ∈ Finset.Icc 1 L, (F θ l₁) ^ 2 :=
      Finset.sum_congr rfl fun l₁ hl₁ ↦ by simp [Finset.sum_ite_eq, hl₁]
    rwa [h_d] at h_o
  refine (h_sum_t.const_mul P_tr).congr' (Filter.eventually_atTop.mpr ⟨1, fun M _ ↦ ?_⟩)
  dsimp only; rw [probingPowerExact_def, h_double M, mul_div_assoc]; congr 1
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]

end Papers.arxiv_2406_15945
