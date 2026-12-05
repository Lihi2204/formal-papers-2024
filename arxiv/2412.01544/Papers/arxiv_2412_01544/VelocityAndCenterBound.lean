module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andréasson, Markus Kunze, Gerhard
   Rein, "Steady states of the spherically symmetric Vlasov-Poisson system as fixed points of a
   mass-preserving algorithm", arXiv:2412.01544 (arXiv:2412.01544v1),
   https://arxiv.org/abs/2412.01544. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01544.PotentialCompactness
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Velocity Integration and Uniform Center Potential Bound

This module formalizes the Section 3 induced-density properties and Section 4 Lemma 4.1 of Håkan
Andréasson, Markus Kunze, and Gerhard Rein, *Steady states of the spherically symmetric
Vlasov-Poisson system as fixed points of a mass-preserving algorithm* (`arXiv:2412.01544v1`),
under standard Lean axioms:

1. **Polytropic velocity integral**: evaluation of
   `ρ̃(x) = ∫ (-1 - (1/2) |v|² - U(x))_+^k dv = c_k (-1 - U(x))_+^{k + 3/2}` for `k > -1` via 3D
   spherical coordinates and the 1D change of variables `η = 1 - s² / (2 a)`
   (`polytropicInducedDensity_eq_inducedDensityGen`).
2. **Continuity and radial monotonicity of `U ↦ ρ̃`**: continuity of
   `polytropicInducedDensityMap : C(closedBall 0 1, ℝ) → L^p(B)` for `k > -1` and `1 ≤ p`
   (`continuous_polytropicInducedDensityMap`), vanishing of `ρ̃(x)` outside `closedBall 0 1`, and
   radial decrease of `ρ̃` on `B` (`polytropicInducedDensity_isRadiallyDecreasingOnUnitBall`).
3. **Uniform bound close to the center (Lemma 4.1, `\label{boundatcenter}`)**: existence of
   `r₀ ∈ (0, 1]` and `δ > 0` (`r₀ = 1/10`, `δ = 1/198`) such that `U_ρ(x) ≤ -1 - δ` for all
   `ρ ∈ D` and `‖x‖ ≤ r₀` (`exists_potential_center_bound`).

## Main declarations

* `Papers.«arxiv-2412.01544».polytropicInducedDensity`,
  `polytropicInducedDensity_eq_inducedDensityGen`, `integral_polytropicAnsatz_neg_one_eq`
* `Papers.«arxiv-2412.01544».exists_measurable_radial_profile_of_mem_polytropeSpace`,
  `polytropicInducedDensity_eq_zero_of_one_lt`,
  `polytropicInducedDensity_isRadiallyDecreasingOnUnitBall`
* `Papers.«arxiv-2412.01544».polytropicInducedDensityMap`,
  `continuous_polytropicInducedDensityMap`
* `Papers.«arxiv-2412.01544».exists_potential_center_bound`

## Source correspondence

* `main.tex` (`arXiv:2412.01544v1`):
  * Section 3 (`\label{sect_T}`, lines 247–256): velocity integral `c_k (-1 - U_ρ)_+^{k + 3/2}`,
    radial monotonicity, support in `closedBall 0 1`, and continuity into `L^p(B)`.
  * Section 4, Lemma 4.1 (`\label{boundatcenter}`, lines 269–379): uniform potential upper bound
    `-1 - δ` on `[0, r₀]` (`\label{klein}`, `\label{novap}`, `\label{lgtea}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_01544

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Polytropic Velocity Integral `ρ̃(x) = c_k (-1 - U(x))_+^{k + 3/2}` -/

section VelocityIntegral

/-- Polytropic induced spatial density `ρ̃(x) = c_k (-1 - U(x))_+^{k + 3/2}`. -/
def polytropicInducedDensity (k : ℝ) (U : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  polytropicConst k * posPartRpow (k + 3 / 2) (-1 - U x)

theorem polytropicInducedDensity_def (k : ℝ) (U : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    polytropicInducedDensity k U x =
      polytropicConst k * posPartRpow (k + 3 / 2) (-1 - U x) := by
  rfl

theorem polytropicInducedDensity_nonneg {k : ℝ} (hk : -1 < k) (U : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ polytropicInducedDensity k U x :=
  mul_nonneg (polytropicConst_pos hk).le (posPartRpow_nonneg _ _)

/-- For `k > -1`, integrating the polytropic ansatz `(-1 - E)_+^k` over `v ∈ ℝ³` yields
`c_k (-1 - U(x))_+^{k + 3/2}`. -/
theorem polytropicInducedDensity_eq_inducedDensityGen {k : ℝ} (hk : -1 < k)
    (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (U : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    inducedDensityGen (fun E _ ↦ posPartRpow k (-1 - E)) L U x =
      polytropicInducedDensity k U x := by
  rw [inducedDensityGen_def, polytropicInducedDensity_def]
  set a : ℝ := -1 - U x
  have harg : ∀ v : E3, -1 - particleEnergy U x v = a - (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    intro v; rw [particleEnergy_def]; dsimp only [a]; ring
  simp_rw [harg]
  by_cases ha : a ≤ 0
  · have hzero : ∀ v : E3, posPartRpow k (a - (1 / 2 : ℝ) * ‖v‖ ^ 2) = 0 := fun v ↦
      posPartRpow_of_nonpos (by nlinarith [sq_nonneg ‖v‖])
    simp_rw [hzero, integral_zero]
    rw [posPartRpow_of_nonpos ha, mul_zero]
  · have ha_pos : 0 < a := lt_of_not_ge ha
    set R : ℝ := Real.sqrt (2 * a)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR_sq : R ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
    have hsupp : ∀ v : E3, v ∉ ball (0 : E3) R →
        posPartRpow k (a - (1 / 2 : ℝ) * ‖v‖ ^ 2) = 0 := by
      intro v hv
      have hle : R ≤ ‖v‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hv)
      have hsq : 2 * a ≤ ‖v‖ ^ 2 := by
        calc 2 * a = R ^ 2 := hR_sq.symm
          _ ≤ ‖v‖ ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg hR_pos.le, abs_of_nonneg (norm_nonneg v)]; exact hle)
      exact posPartRpow_of_nonpos (by linarith)
    let φ : ℝ → ℝ := fun s ↦ 1 - s ^ 2 / (2 * a)
    let φ' : ℝ → ℝ := fun s ↦ -(s / a)
    have hφ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) R,
        HasDerivWithinAt φ (φ' s) (Set.Ioo 0 R) s := by
      intro s _
      have hd : HasDerivAt φ (φ' s) s := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / (2 * a))
            (0 - ((2 : ℕ) * s ^ (2 - 1)) / (2 * a)) s :=
          (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const (2 * a))
        have heq : 0 - ((2 : ℕ) * s ^ (2 - 1)) / (2 * a) = φ' s := by
          dsimp [φ']; field_simp [ha_pos.ne']; norm_num
        rwa [heq] at h1
      exact hd.hasDerivWithinAt
    have hφ_inj : InjOn φ (Set.Ioo 0 R) := by
      intro s₁ hs₁ s₂ hs₂ heq
      dsimp [φ] at heq
      have hsq : s₁ ^ 2 = s₂ ^ 2 := by
        have : s₁ ^ 2 / (2 * a) = s₂ ^ 2 / (2 * a) := by linarith
        exact (div_left_inj₀ (by positivity)).mp this
      nlinarith [hs₁.1, hs₂.1]
    have hφ_image : φ '' Set.Ioo (0 : ℝ) R = Set.Ioo (0 : ℝ) 1 := by
      ext η
      simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨s, ⟨hs0, hsR⟩, rfl⟩
        have hs_sq : s ^ 2 < 2 * a := by
          calc s ^ 2 < R ^ 2 := sq_lt_sq.mpr (by
                rw [abs_of_nonneg hs0.le, abs_of_nonneg hR_pos.le]; exact hsR)
            _ = 2 * a := hR_sq
        dsimp [φ]
        refine ⟨?_, ?_⟩
        · rw [sub_pos, div_lt_one (by positivity)]; exact hs_sq
        · rw [sub_lt_self_iff]; positivity
      · rintro ⟨hη0, hη1⟩
        refine ⟨Real.sqrt (2 * a * (1 - η)), ⟨Real.sqrt_pos.mpr (by nlinarith), ?_⟩, ?_⟩
        · dsimp [R]
          exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
        · dsimp [φ]
          rw [Real.sq_sqrt (by nlinarith)]
          field_simp [ha_pos.ne']
          ring
    have h1d :
        (∫ η in Set.Ioo (0 : ℝ) 1, η ^ k * Real.sqrt (1 - η)) =
          (a ^ (-k - 1) / R) * ∫ s in Set.Ioo (0 : ℝ) R, s ^ 2 * (a - (1 / 2 : ℝ) * s ^ 2) ^ k := by
      rw [← hφ_image,
        MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj
          (fun η : ℝ ↦ η ^ k * Real.sqrt (1 - η)),
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hs0 : 0 < s := hs.1
      have hs_sq : s ^ 2 < 2 * a := by
        calc s ^ 2 < R ^ 2 := sq_lt_sq.mpr (by
              rw [abs_of_nonneg hs0.le, abs_of_nonneg hR_pos.le]; exact hs.2)
          _ = 2 * a := hR_sq
      have habs : |φ' s| = s / a := by
        dsimp [φ']
        rw [abs_neg, abs_of_pos (div_pos hs0 ha_pos)]
      have h1m : 1 - φ s = s ^ 2 / (2 * a) := by
        dsimp [φ]; ring
      have hsqrt : Real.sqrt (1 - φ s) = s / R := by
        rw [h1m, Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs0.le]
      have hpow : (φ s) ^ k = a ^ (-k) * (a - (1 / 2 : ℝ) * s ^ 2) ^ k := by
        have hbase : φ s = a⁻¹ * (a - (1 / 2 : ℝ) * s ^ 2) := by
          dsimp [φ]; field_simp [ha_pos.ne']
        have hsub_pos : 0 < a - (1 / 2 : ℝ) * s ^ 2 := by linarith
        rw [hbase, Real.mul_rpow (inv_nonneg.mpr ha_pos.le) hsub_pos.le,
          Real.inv_rpow ha_pos.le, ← Real.rpow_neg ha_pos.le]
      rw [smul_eq_mul, habs, hpow, hsqrt]
      have hpow_a : a⁻¹ * a ^ (-k) = a ^ (-k - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ha_pos]; ring_nf
      calc (s / a) * (a ^ (-k) * (a - (1 / 2 : ℝ) * s ^ 2) ^ k * (s / R))
          = (a⁻¹ * a ^ (-k)) / R * (s ^ 2 * (a - (1 / 2 : ℝ) * s ^ 2) ^ k) := by ring
        _ = (a ^ (-k - 1) / R) * (s ^ 2 * (a - (1 / 2 : ℝ) * s ^ 2) ^ k) := by rw [hpow_a]
    have hint_beta : IntegrableOn (fun η : ℝ ↦ η ^ k * Real.sqrt (1 - η)) (Set.Ioo 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (intervalIntegrable_polytropicIntegrand hk)
    have hint_s : IntegrableOn (fun s : ℝ ↦ s ^ 2 * (a - (1 / 2 : ℝ) * s ^ 2) ^ k)
        (Set.Ioo 0 R) volume := by
      have hint_pull : IntegrableOn
          (fun s : ℝ ↦ |φ' s| * ((φ s) ^ k * Real.sqrt (1 - φ s))) (Set.Ioo 0 R) volume := by
        have hsmul : IntegrableOn
            (fun s : ℝ ↦ |φ' s| • ((φ s) ^ k * Real.sqrt (1 - φ s))) (Set.Ioo 0 R) volume :=
          (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
            measurableSet_Ioo hφ_deriv hφ_inj (fun η : ℝ ↦ η ^ k * Real.sqrt (1 - η))).mp
            (hφ_image.symm ▸ hint_beta)
        simpa [smul_eq_mul] using hsmul
      refine IntegrableOn.congr_fun (hint_pull.const_mul (R * a ^ (k + 1))) (fun s hs ↦ ?_)
        measurableSet_Ioo
      have hs0 : 0 < s := hs.1
      have habs : |φ' s| = s / a := by
        dsimp [φ']; rw [abs_neg, abs_of_pos (div_pos hs0 ha_pos)]
      have h1m : 1 - φ s = s ^ 2 / (2 * a) := by dsimp [φ]; ring
      have hsqrt : Real.sqrt (1 - φ s) = s / R := by
        rw [h1m, Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs0.le]
      have hpow : (φ s) ^ k = a ^ (-k) * (a - (1 / 2 : ℝ) * s ^ 2) ^ k := by
        have hbase : φ s = a⁻¹ * (a - (1 / 2 : ℝ) * s ^ 2) := by
          dsimp [φ]; field_simp [ha_pos.ne']
        have hsub_pos : 0 < a - (1 / 2 : ℝ) * s ^ 2 := by
          have : s ^ 2 < R ^ 2 := sq_lt_sq.mpr (by
            rw [abs_of_nonneg hs0.le, abs_of_nonneg hR_pos.le]; exact hs.2)
          linarith
        rw [hbase, Real.mul_rpow (inv_nonneg.mpr ha_pos.le) hsub_pos.le,
          Real.inv_rpow ha_pos.le, ← Real.rpow_neg ha_pos.le]
      rw [habs, hpow, hsqrt]
      have ha_cancel : a ^ (k + 1) * (a⁻¹ * a ^ (-k)) = 1 := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ha_pos, ← Real.rpow_add ha_pos]
        have : k + 1 + (-1 + -k) = 0 := by ring
        rw [this, Real.rpow_zero]
      calc R * a ^ (k + 1) * (s / a * (a ^ (-k) * (a - 1 / 2 * s ^ 2) ^ k * (s / R)))
          = (a ^ (k + 1) * (a⁻¹ * a ^ (-k))) * (s ^ 2 * (a - 1 / 2 * s ^ 2) ^ k) := by
              field_simp [hR_pos.ne', ha_pos.ne']
        _ = s ^ 2 * (a - 1 / 2 * s ^ 2) ^ k := by rw [ha_cancel, one_mul]
    have hball_int : IntegrableOn (fun v : E3 ↦ posPartRpow k (a - (1 / 2 : ℝ) * ‖v‖ ^ 2))
        (ball (0 : E3) R) volume := by
      rw [integrableOn_ball_radial_iff (φ := fun s ↦ posPartRpow k (a - (1 / 2 : ℝ) * s ^ 2))]
      refine hint_s.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
      have hs_sq : s ^ 2 < 2 * a := by
        calc s ^ 2 < R ^ 2 := sq_lt_sq.mpr (by
              rw [abs_of_nonneg hs.1.le, abs_of_nonneg hR_pos.le]; exact hs.2)
          _ = 2 * a := hR_sq
      rw [posPartRpow_of_pos (by linarith)]
    have hball_eq : (∫ v : E3, posPartRpow k (a - (1 / 2 : ℝ) * ‖v‖ ^ 2)) =
        ∫ v in ball (0 : E3) R, posPartRpow k (a - (1 / 2 : ℝ) * ‖v‖ ^ 2) := by
      rw [← integral_indicator measurableSet_ball]
      congr 1; ext v
      by_cases hv : v ∈ ball (0 : E3) R
      · rw [Set.indicator_of_mem hv]
      · rw [Set.indicator_of_notMem hv, hsupp v hv]
    rw [hball_eq,
      setIntegral_ball_eq_four_pi_integral (fun s ↦ posPartRpow k (a - (1 / 2 : ℝ) * s ^ 2))
        hR_pos.le hball_int,
      intervalIntegral.integral_of_le hR_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr_s :
        (∫ s in Set.Ioo 0 R, s ^ 2 * posPartRpow k (a - (1 / 2 : ℝ) * s ^ 2)) =
          ∫ s in Set.Ioo 0 R, s ^ 2 * (a - (1 / 2 : ℝ) * s ^ 2) ^ k := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hs_sq : s ^ 2 < 2 * a := by
        calc s ^ 2 < R ^ 2 := sq_lt_sq.mpr (by
              rw [abs_of_nonneg hs.1.le, abs_of_nonneg hR_pos.le]; exact hs.2)
          _ = 2 * a := hR_sq
      rw [posPartRpow_of_pos (by linarith)]
    rw [hcongr_s, polytropicConst_def, posPartRpow_of_pos ha_pos,
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo, h1d]
    have hR_split : R = Real.sqrt 2 * a ^ ((1 / 2 : ℝ)) := by
      dsimp [R]
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow a]
    have ha_pow : a ^ (k + 3 / 2) * (a ^ (-k - 1) / R) = (Real.sqrt 2)⁻¹ := by
      rw [hR_split, mul_div_assoc', ← Real.rpow_add ha_pos]
      have hexp : k + 3 / 2 + (-k - 1) = 1 / 2 := by ring
      rw [hexp]
      have ha12 : a ^ ((1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
      field_simp [ha12, Real.sqrt_ne_zero'.mpr zero_lt_two]
    exact (calc 4 * Real.pi * Real.sqrt 2 *
          ((a ^ (-k - 1) / R) * ∫ s in Set.Ioo 0 R, s ^ 2 * (a - 1 / 2 * s ^ 2) ^ k) *
          a ^ (k + 3 / 2)
        = 4 * Real.pi * (Real.sqrt 2 * (a ^ (k + 3 / 2) * (a ^ (-k - 1) / R))) *
            ∫ s in Set.Ioo 0 R, s ^ 2 * (a - 1 / 2 * s ^ 2) ^ k := by ring
      _ = 4 * Real.pi * (Real.sqrt 2 * (Real.sqrt 2)⁻¹) *
            ∫ s in Set.Ioo 0 R, s ^ 2 * (a - 1 / 2 * s ^ 2) ^ k := by rw [ha_pow]
      _ = 4 * Real.pi * ∫ s in Set.Ioo 0 R, s ^ 2 * (a - 1 / 2 * s ^ 2) ^ k := by
            rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two), mul_one]).symm

theorem integral_polytropicAnsatz_neg_one_eq {k : ℝ} (hk : -1 < k)
    (U : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (∫ v : EuclideanSpace ℝ (Fin 3), polytropicAnsatz (-1) k U x v) =
      polytropicInducedDensity k U x := by
  simpa [inducedDensityGen_def, polytropicAnsatz_def] using
    polytropicInducedDensity_eq_inducedDensityGen hk (fun _ _ ↦ 0) U x

end VelocityIntegral

/-! ### 2. Continuity and Invariance of the Polytropic Induced Density Map -/

section InducedDensityMap

/-- Helper inequality `(1 : ℝ≥0∞) ≤ p` whenever `(3 / 2 : ℝ≥0∞) < p`. -/
theorem one_le_of_three_halves_lt {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p) : (1 : ℝ≥0∞) ≤ p := by
  have h1 : (1 : ℝ≥0∞) ≤ 3 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  exact h1.trans hp.le

/-- Extract a globally measurable nonnegative antitone radial profile `g : ℝ → ℝ` (vanishing
outside `(0, 1)`) for any `ρ ∈ polytropeSpace p` with `p > 3/2`. -/
theorem exists_measurable_radial_profile_of_mem_polytropeSpace {p : ℝ≥0∞}
    (hp : (3 / 2 : ℝ≥0∞) < p)
    {ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))}
    (hρ : ρ ∈ polytropeSpace p) :
    ∃ g : ℝ → ℝ,
      Measurable g ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g r) ∧
      AntitoneOn g (Set.Ioo 0 1) ∧
      IntegrableOn (fun s : ℝ ↦ s ^ 2 * g s) (Set.Ioo 0 1) volume ∧
      IntegrableOn (fun s : ℝ ↦ s ^ 2 * radialExtendZero g s) (Set.Ioi 0) volume ∧
      4 * Real.pi * (∫ s in Set.Ioo 0 1, s ^ 2 * g s) = 1 ∧
      (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (Metric.ball 0 1)]
        (fun x ↦ g ‖x‖) ∧
      extendZeroLp ρ =ᵐ[volume] fun y ↦ radialExtendZero g ‖y‖ := by
  have : Fact (volume (ball (0 : E3) 1) < ⊤) := ⟨measure_ball_lt_top⟩
  rcases hρ with ⟨⟨g₀, hg₀_nn, hg₀_anti, hfg₀⟩, hmass⟩
  have hp_ge1 : (1 : ℝ≥0∞) ≤ p := one_le_of_three_halves_lt hp
  let g : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator g₀
  have hg_eq : ∀ r ∈ Set.Ioo (0 : ℝ) 1, g r = g₀ r := fun r hr ↦ Set.indicator_of_mem hr g₀
  have hg_nn : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g r := fun r hr ↦ by
    rw [hg_eq r hr]; exact hg₀_nn r hr
  have hg_anti : AntitoneOn g (Set.Ioo 0 1) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ by
    rw [hg_eq r₁ hr₁, hg_eq r₂ hr₂]; exact hg₀_anti hr₁ hr₂ hr₁₂
  have hg_meas : Measurable g := by
    let gn : ℕ → ℝ → ℝ := fun n r ↦
      if r ≤ 1 / ((n : ℝ) + 2) then g₀ (1 / ((n : ℝ) + 2))
      else if 1 ≤ r then 0 else g₀ r
    have hgn_anti : ∀ n : ℕ, Antitone (gn n) := by
      intro n r₁ r₂ hr₁₂
      set a : ℝ := 1 / ((n : ℝ) + 2)
      have ha_mem : a ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_lt_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      dsimp only [gn]
      change (if r₂ ≤ a then g₀ a else if 1 ≤ r₂ then 0 else g₀ r₂) ≤
        (if r₁ ≤ a then g₀ a else if 1 ≤ r₁ then 0 else g₀ r₁)
      by_cases hr2a : r₂ ≤ a
      · have hr1a : r₁ ≤ a := hr₁₂.trans hr2a
        simp only [hr2a, hr1a, ↓reduceIte, le_rfl]
      · have ha_lt_r₂ : a < r₂ := lt_of_not_ge hr2a
        simp only [hr2a, ↓reduceIte]
        by_cases hr1a : r₁ ≤ a
        · simp only [hr1a, ↓reduceIte]
          by_cases hr21 : 1 ≤ r₂
          · simp only [hr21, ↓reduceIte]
            exact hg₀_nn a ha_mem
          · simp only [hr21, ↓reduceIte]
            exact hg₀_anti ha_mem ⟨ha_mem.1.trans ha_lt_r₂, lt_of_not_ge hr21⟩ ha_lt_r₂.le
        · simp only [hr1a, ↓reduceIte]
          by_cases hr21 : 1 ≤ r₂
          · simp only [hr21, ↓reduceIte]
            by_cases hr11 : 1 ≤ r₁
            · simp only [hr11, ↓reduceIte, le_rfl]
            · simp only [hr11, ↓reduceIte]
              exact hg₀_nn r₁ ⟨ha_mem.1.trans (lt_of_not_ge hr1a), lt_of_not_ge hr11⟩
          · simp only [hr21, ↓reduceIte]
            have hr11 : ¬(1 ≤ r₁) := fun h1 ↦ hr21 (h1.trans hr₁₂)
            simp only [hr11, ↓reduceIte]
            exact hg₀_anti ⟨ha_mem.1.trans (lt_of_not_ge hr1a), lt_of_not_ge hr11⟩
              ⟨ha_mem.1.trans ha_lt_r₂, lt_of_not_ge hr21⟩ hr₁₂
    have hfn_meas : ∀ n : ℕ, Measurable ((Set.Ioo (0 : ℝ) 1).indicator (gn n)) :=
      fun n ↦ (hgn_anti n).measurable.indicator measurableSet_Ioo
    have hfn_lim : ∀ r : ℝ,
        Tendsto (fun n ↦ (Set.Ioo (0 : ℝ) 1).indicator (gn n) r) atTop (𝓝 (g r)) := by
      intro r
      by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hr0 : 0 < r := hr.1
        have hlt : 1 / ((n : ℝ) + 2) < r := by
          rw [div_lt_iff₀ (by positivity)]
          have hNr : 1 < (N : ℝ) * r := (div_lt_iff₀ hr0).mp hN
          have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
          nlinarith
        have hle_not : ¬(r ≤ 1 / ((n : ℝ) + 2)) := not_le.mpr hlt
        have h1_not : ¬(1 ≤ r) := not_le.mpr hr.2
        rw [Set.indicator_of_mem hr, hg_eq r hr]
        dsimp only [gn]
        simp only [hle_not, h1_not, ↓reduceIte]
      · simp [g, Set.indicator_of_notMem hr]
    exact measurable_of_tendsto_metrizable hfn_meas (tendsto_pi_nhds.mpr hfn_lim)
  have hfg : (ρ : E3 → ℝ) =ᵐ[volume.restrict (ball 0 1)] fun x ↦ g ‖x‖ := by
    refine hfg₀.trans ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_ball]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E3))] with x hx0 hxb
    have hmem : ‖x‖ ∈ Set.Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.mpr hx0, mem_ball_zero_iff.mp hxb⟩
    exact (hg_eq ‖x‖ hmem).symm
  have hrad_int_Ioo : IntegrableOn (fun s : ℝ ↦ s ^ 2 * g s) (Set.Ioo 0 1) volume := by
    refine integrableOn_ball_radial_iff.mp ?_
    have hint1 : IntegrableOn (ρ : E3 → ℝ) (ball (0 : E3) 1) volume :=
      ((Lp.memLp ρ).mono_exponent hp_ge1).integrable le_rfl
    exact hint1.congr_fun_ae hfg
  have hrad_int_Ioi :
      IntegrableOn (fun s : ℝ ↦ s ^ 2 * radialExtendZero g s) (Set.Ioi 0) volume := by
    have hcongr : EqOn (fun s : ℝ ↦ s ^ 2 * radialExtendZero g s)
        ((Set.Ioo (0 : ℝ) 1).indicator fun s ↦ s ^ 2 * g s) (Set.Ioi 0) := by
      intro s hs
      have hs0 : 0 < s := hs
      dsimp only
      by_cases hs1 : s < 1
      · have hmem : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs0, hs1⟩
        rw [radialExtendZero_of_mem g hmem, Set.indicator_of_mem hmem]
      · have hnmem : s ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hs1 h.2
        rw [radialExtendZero_of_notMem g hnmem, mul_zero, Set.indicator_of_notMem hnmem]
    exact ((hrad_int_Ioo.integrable_indicator measurableSet_Ioo).integrableOn).congr_fun
      (fun s hs ↦ (hcongr hs).symm) measurableSet_Ioi
  have hrad_mass : 4 * Real.pi * (∫ s in Set.Ioo 0 1, s ^ 2 * g s) = 1 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hball_int : IntegrableOn (fun y : E3 ↦ g ‖y‖) (ball (0 : E3) 1) volume :=
      integrableOn_ball_radial_iff.mpr hrad_int_Ioo
    rw [← setIntegral_ball_eq_four_pi_integral g zero_le_one hball_int,
      ← integral_congr_ae hfg, hmass]
  have hae : extendZeroLp ρ =ᵐ[volume] fun y : E3 ↦ radialExtendZero g ‖y‖ :=
    extendZeroLp_ae_eq_radialExtendZero ρ hfg
  exact ⟨g, hg_meas, hg_nn, hg_anti, hrad_int_Ioo, hrad_int_Ioi, hrad_mass, hfg, hae⟩

/-- For `k > -1` and `ρ ∈ polytropeSpace p` (`p > 3/2`), `polytropicInducedDensity k U_ρ`
vanishes outside `closedBall 0 1`. -/
theorem polytropicInducedDensity_eq_zero_of_one_lt {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p)
    {ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))}
    (hρ : ρ ∈ polytropeSpace p) (k : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : 1 < ‖x‖) :
    polytropicInducedDensity k (gravPotential (extendZeroLp ρ)) x = 0 := by
  obtain ⟨g, hg_meas, hg_nn, _, hrad_int, _, hrad_mass, _, hae⟩ :=
    exists_measurable_radial_profile_of_mem_polytropeSpace hp hρ
  rw [polytropicInducedDensity_def, gravPotential_congr_ae hae x]
  have hgt : -1 < gravPotential (fun y : E3 ↦ radialExtendZero g ‖y‖) x :=
    gravPotential_radial_gt_neg_one_of_one_lt hg_meas hg_nn hrad_int hrad_mass hx
  rw [posPartRpow_of_nonpos (by linarith), mul_zero]

/-- For `k > -1` and `ρ ∈ polytropeSpace p` (`p > 3/2`), `polytropicInducedDensity k U_ρ` is
radially decreasing on `ball 0 1`. -/
theorem polytropicInducedDensity_isRadiallyDecreasingOnUnitBall {p : ℝ≥0∞}
    (hp : (3 / 2 : ℝ≥0∞) < p)
    {ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))}
    (hρ : ρ ∈ polytropeSpace p) {k : ℝ} (hk : -1 < k) :
    IsRadiallyDecreasingOnUnitBall
      (polytropicInducedDensity k (gravPotential (extendZeroLp ρ))) := by
  obtain ⟨g, hg_meas, hg_nn, _, _, hrad_int_Ioi, _, _, hae⟩ :=
    exists_measurable_radial_profile_of_mem_polytropeSpace hp hρ
  let e₁ : E3 := EuclideanSpace.single 0 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  let gtilde : ℝ → ℝ := fun r ↦
    polytropicConst k * posPartRpow (k + 3 / 2)
      (-1 - gravPotential (fun y : E3 ↦ radialExtendZero g ‖y‖) (r • e₁))
  have hk32 : 0 < k + 3 / 2 := by linarith
  refine ⟨gtilde, fun r _ ↦ mul_nonneg (polytropicConst_pos hk).le (posPartRpow_nonneg _ _),
    fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ ?_, ?_⟩
  · dsimp [gtilde]
    refine mul_le_mul_of_nonneg_left ((monotone_posPartRpow hk32.le) ?_) (polytropicConst_pos hk).le
    have hn1 : ‖r₁ • e₁‖ = r₁ := by
      rw [norm_smul, he₁, mul_one, Real.norm_of_nonneg hr₁.1.le]
    have hn2 : ‖r₂ • e₁‖ = r₂ := by
      rw [norm_smul, he₁, mul_one, Real.norm_of_nonneg hr₂.1.le]
    have hmono := gravPotential_radial_mono hg_meas hg_nn hrad_int_Ioi
      (x₁ := r₁ • e₁) (x₂ := r₂ • e₁) (by rw [hn1]; exact hr₁.1) (by rw [hn1, hn2]; exact hr₁₂)
    linarith
  · refine ae_of_all _ fun x ↦ ?_
    rw [polytropicInducedDensity_def, gravPotential_congr_ae hae x]
    dsimp [gtilde]
    have hnorm : ‖x‖ = ‖‖x‖ • e₁‖ := by
      rw [norm_smul, he₁, mul_one, Real.norm_of_nonneg (norm_nonneg x)]
    obtain ⟨e, he⟩ := exists_linearIsometryEquiv_map_eq hnorm
    have hU : gravPotential (fun y : E3 ↦ radialExtendZero g ‖y‖) x =
        gravPotential (fun y : E3 ↦ radialExtendZero g ‖y‖) (‖x‖ • e₁) := by
      rw [gravPotential_def, gravPotential_def, neg_inj]
      have hmp : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume volume :=
        e.measurePreserving
      have hcomp :
          (∫ y : E3, radialExtendZero g ‖e y‖ / ‖‖x‖ • e₁ - e y‖) =
            ∫ y : E3, radialExtendZero g ‖y‖ / ‖‖x‖ • e₁ - y‖ :=
        hmp.integral_comp' (g := fun y : E3 ↦ radialExtendZero g ‖y‖ / ‖‖x‖ • e₁ - y‖)
      rw [← hcomp]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [← he, ← map_sub e x y, e.norm_map, e.norm_map]
    rw [hU]

/-- Continuous radial retraction `ℝ³ → closedBall 0 1` sending `x` to `(max 1 ‖x‖)⁻¹ • x`. -/
def clampClosedUnitBall (x : EuclideanSpace ℝ (Fin 3)) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨(max 1 ‖x‖)⁻¹ • x, by
    rw [mem_closedBall_zero_iff, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (le_max_of_le_left zero_le_one))]
    rcases le_total ‖x‖ 1 with hx | hx
    · rw [max_eq_left hx, inv_one, one_mul]; exact hx
    · have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hx
      rw [max_eq_right hx, inv_mul_cancel₀ hx_pos.ne']⟩

theorem continuous_clampClosedUnitBall : Continuous clampClosedUnitBall := by
  have h1 : Continuous fun x : E3 ↦ (max (1 : ℝ) ‖x‖)⁻¹ • x :=
    (((continuous_const.max continuous_norm).inv₀
      (fun x ↦ (zero_lt_one.trans_le (le_max_left (1 : ℝ) ‖x‖)).ne')).smul continuous_id)
  exact Continuous.subtype_mk h1 _

@[simp]
theorem clampClosedUnitBall_of_mem {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    clampClosedUnitBall x = ⟨x, hx⟩ := by
  ext1
  dsimp [clampClosedUnitBall]
  rw [max_eq_left (mem_closedBall_zero_iff.mp hx), inv_one, one_smul]

private theorem memLp_polytropicClamp {p : ℝ≥0∞} {k : ℝ} (hk : -1 < k)
    (U : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) :
    MemLp (fun x : E3 ↦
      polytropicConst k * posPartRpow (k + 3 / 2) (-1 - U (clampClosedUnitBall x)))
      p (volume.restrict (Metric.ball (0 : E3) 1)) := by
  have : Fact (volume (Metric.ball (0 : E3) 1) < ⊤) := ⟨measure_ball_lt_top⟩
  have hk32 : 0 < k + 3 / 2 := by linarith
  have hcont : Continuous fun x : E3 ↦
      polytropicConst k * posPartRpow (k + 3 / 2) (-1 - U (clampClosedUnitBall x)) :=
    continuous_const.mul ((continuous_posPartRpow hk32).comp
      (continuous_const.sub (U.continuous.comp continuous_clampClosedUnitBall)))
  refine MemLp.of_bound hcont.aestronglyMeasurable
    (polytropicConst k * posPartRpow (k + 3 / 2) (‖U‖ + 1)) (ae_of_all _ fun x ↦ ?_)
  have hc : 0 ≤ polytropicConst k := (polytropicConst_pos hk).le
  rw [Real.norm_of_nonneg (mul_nonneg hc (posPartRpow_nonneg _ _))]
  refine mul_le_mul_of_nonneg_left ((monotone_posPartRpow hk32.le) ?_) hc
  have hUnorm : |U (clampClosedUnitBall x)| ≤ ‖U‖ := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm U (clampClosedUnitBall x)
  linarith [(abs_le.mp hUnorm).1]

/-- Continuous map `C(closedBall 0 1, ℝ) → L^p(B)` sending `U` to the `L^p(B)` class of
`x ↦ c_k (-1 - U(x))_+^{k + 3/2}` for `k > -1`. -/
def polytropicInducedDensityMap {p : ℝ≥0∞} {k : ℝ} (hk : -1 < k)
    (U : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) :
    Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  (memLp_polytropicClamp hk U).toLp _

theorem polytropicInducedDensityMap_coeFn {p : ℝ≥0∞} {k : ℝ} (hk : -1 < k)
    (U : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) :
    (polytropicInducedDensityMap (p := p) hk U : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)]
      fun x ↦ polytropicConst k *
        posPartRpow (k + 3 / 2) (-1 - U (clampClosedUnitBall x)) :=
  (memLp_polytropicClamp hk U).coeFn_toLp

theorem polytropicInducedDensityMap_potentialContinuousMap_coeFn {p : ℝ≥0∞}
    (hp : (3 / 2 : ℝ≥0∞) < p) {k : ℝ} (hk : -1 < k)
    (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    (polytropicInducedDensityMap (p := p) hk (potentialContinuousMap hp ρ) :
        EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)]
      polytropicInducedDensity k (gravPotential (extendZeroLp ρ)) := by
  refine (polytropicInducedDensityMap_coeFn (p := p) hk (potentialContinuousMap hp ρ)).trans ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_ball]
  refine ae_of_all _ fun x hx ↦ ?_
  have hxc : x ∈ Metric.closedBall (0 : E3) 1 := Metric.ball_subset_closedBall hx
  rw [clampClosedUnitBall_of_mem hxc, potentialContinuousMap_apply, polytropicInducedDensity_def]

/-- Continuity of `polytropicInducedDensityMap : C(closedBall 0 1, ℝ) → L^p(B)` for `k > -1` and
`1 ≤ p`. -/
theorem continuous_polytropicInducedDensityMap {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℝ} (hk : -1 < k) :
    Continuous (polytropicInducedDensityMap (p := p) hk) := by
  have hk32 : 0 < k + 3 / 2 := by linarith
  have hp_ge1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  rw [Metric.continuous_iff]
  intro U₁ ε hε
  let M : ℝ := ‖U₁‖ + 2
  let φ : ℝ → ℝ := fun t ↦ polytropicConst k * posPartRpow (k + 3 / 2) (-1 - t)
  have hφ_cont : Continuous φ :=
    continuous_const.mul ((continuous_posPartRpow hk32).comp (continuous_const.sub continuous_id))
  have hφ_ucont : UniformContinuousOn φ (Set.Icc (-M) M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont.continuousOn
  let Cvol : ℝ := (volume (ball (0 : E3) 1) ^ (p.toReal)⁻¹).toReal
  have hCvol_lt : volume (ball (0 : E3) 1) ^ (p.toReal)⁻¹ < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      measure_ball_lt_top.ne
  let η : ℝ := ε / (2 * (Cvol + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp hφ_ucont η hη
  refine ⟨min 1 (δ₀ / 2), lt_min zero_lt_one (half_pos hδ₀_pos), fun U₂ hdist ↦ ?_⟩
  have hdist1 : dist U₂ U₁ < 1 := hdist.trans_le (min_le_left _ _)
  have hdist2 : dist U₂ U₁ < δ₀ / 2 := hdist.trans_le (min_le_right _ _)
  have hae_diff :
      ((polytropicInducedDensityMap (p := p) hk U₂ -
        polytropicInducedDensityMap (p := p) hk U₁ : Lp ℝ p _) : E3 → ℝ)
      =ᵐ[volume.restrict (ball (0 : E3) 1)]
      fun x ↦ φ (U₂ (clampClosedUnitBall x)) - φ (U₁ (clampClosedUnitBall x)) := by
    have hsub := Lp.coeFn_sub (polytropicInducedDensityMap (p := p) hk U₂)
      (polytropicInducedDensityMap (p := p) hk U₁)
    have h1 := polytropicInducedDensityMap_coeFn (p := p) hk U₂
    have h2 := polytropicInducedDensityMap_coeFn (p := p) hk U₁
    filter_upwards [h1, h2, hsub] with x hx1 hx2 hx3
    rw [hx3, Pi.sub_apply, hx1, hx2]
  have hae_bound : ∀ᵐ x : E3 ∂(volume.restrict (ball (0 : E3) 1)),
      ‖((polytropicInducedDensityMap (p := p) hk U₂ -
        polytropicInducedDensityMap (p := p) hk U₁ : Lp ℝ p _) : E3 → ℝ) x‖ ≤ η := by
    filter_upwards [hae_diff] with x hx_eq
    rw [hx_eq, Real.norm_eq_abs]
    let z : Metric.closedBall (0 : E3) 1 := clampClosedUnitBall x
    have hU₁_norm : |U₁ z| ≤ ‖U₁‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm U₁ z
    have hU₁_le : |U₁ z| ≤ M := by dsimp [M]; linarith
    have hU₂_sub : |U₂ z - U₁ z| ≤ dist U₂ U₁ := by
      simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := U₂) (g := U₁) z
    have hU₂_le : |U₂ z| ≤ M := by
      have htri : |U₂ z| ≤ |U₂ z - U₁ z| + |U₁ z| := by
        simpa using abs_add_le (U₂ z - U₁ z) (U₁ z)
      dsimp [M]; linarith
    have hz₁ : U₁ z ∈ Set.Icc (-M) M := abs_le.mp hU₁_le
    have hz₂ : U₂ z ∈ Set.Icc (-M) M := abs_le.mp hU₂_le
    have hclose : dist (U₂ z) (U₁ z) < δ₀ := by
      rw [Real.dist_eq]; linarith
    exact (hδ₀ (U₂ z) hz₂ (U₁ z) hz₁ hclose).le
  have hnorm_le :
      eLpNorm ((polytropicInducedDensityMap (p := p) hk U₂ -
        polytropicInducedDensityMap (p := p) hk U₁ : Lp ℝ p _) : E3 → ℝ) p
        (volume.restrict (ball (0 : E3) 1)) ≤
        volume (ball (0 : E3) 1) ^ (p.toReal)⁻¹ * ENNReal.ofReal η := by
    simpa [Measure.restrict_apply_univ] using
      MeasureTheory.eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable _) hae_bound
  rw [dist_eq_norm, Lp.norm_def]
  calc (eLpNorm ((polytropicInducedDensityMap (p := p) hk U₂ -
          polytropicInducedDensityMap (p := p) hk U₁ : Lp ℝ p _) : E3 → ℝ) p
          (volume.restrict (ball (0 : E3) 1))).toReal
      ≤ (volume (ball (0 : E3) 1) ^ (p.toReal)⁻¹ * ENNReal.ofReal η).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hCvol_lt.ne ENNReal.ofReal_ne_top) hnorm_le
    _ = Cvol * η := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le]
    _ < (2 * (Cvol + 1)) * η := by
        gcongr
        have : 0 ≤ Cvol := ENNReal.toReal_nonneg
        linarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

end InducedDensityMap

/-! ### 3. Uniform Potential Bound Near the Center -/

section UniformCenterBound

/-- **Uniform potential bound near the center**: there exist `r₀ ∈ (0, 1]` and `δ > 0`
(`r₀ = 1/10`, `δ = 1/198`) such that for every `ρ ∈ polytropeSpace p` (`p > 3/2`) and every
`x ∈ closedBall 0 r₀`, `gravPotential (extendZeroLp ρ) x ≤ -1 - δ`. -/
theorem exists_potential_center_bound :
    ∃ (r₀ : ℝ) (δ : ℝ), r₀ ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 < δ ∧
      ∀ {p : ℝ≥0∞}, (3 / 2 : ℝ≥0∞) < p →
        ∀ ρ ∈ polytropeSpace p,
          ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r₀,
            gravPotential (extendZeroLp ρ) x ≤ -1 - δ := by
  refine ⟨1 / 10, 1 / 198, ⟨by norm_num, by norm_num⟩, by norm_num, fun {p} hp ρ hρ x hx ↦ ?_⟩
  have : Fact (1 ≤ p) := ⟨one_le_of_three_halves_lt hp⟩
  obtain ⟨g, hg_meas, hg_nn, hg_anti, hrad_int_Ioo, hrad_int_Ioi, hrad_mass, _, hae⟩ :=
    exists_measurable_radial_profile_of_mem_polytropeSpace hp hρ
  let r₀ : ℝ := 1 / 10
  let r₁ : ℝ := 19 / 20
  let δ : ℝ := 1 / 198
  let e₁ : E3 := EuclideanSpace.single 0 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; norm_num
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; norm_num
  have hr₀_lt_r₁ : r₀ < r₁ := by dsimp [r₀, r₁]; norm_num
  have hr₁_lt_one : r₁ < 1 := by dsimp [r₁]; norm_num
  have hU_r₀ : gravPotential (fun y : E3 ↦ radialExtendZero g ‖y‖) (r₀ • e₁) ≤ -1 - δ := by
    have hnorm_r₀ : ‖r₀ • e₁‖ = r₀ := by
      rw [norm_smul, he₁, mul_one, Real.norm_of_nonneg hr₀_pos.le]
    have hr₀_ne : r₀ • e₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_r₀]; exact hr₀_pos.ne')
    rw [gravPotential_radial_formula hg_meas hg_nn hrad_int_Ioi hr₀_ne, hnorm_r₀]
    have hIoo_r₀ : (∫ s in Set.Ioo 0 r₀, s ^ 2 * radialExtendZero g s) =
        ∫ s in Set.Ioo 0 r₀, s ^ 2 * g s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hmem : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (by dsimp [r₀]; norm_num)⟩
      rw [radialExtendZero_of_mem g hmem]
    have hIoi_r₀ : (∫ s in Set.Ioi r₀, s * radialExtendZero g s) =
        ∫ s in Set.Ioo r₀ 1, s * g s := by
      have hdisj : Disjoint (Set.Ioo r₀ 1) (Set.Ici (1 : ℝ)) := by
        rw [Set.disjoint_left]; intro s h1 h2; linarith [h1.2, mem_Ici.mp h2]
      have hunion : Set.Ioi r₀ = Set.Ioo r₀ 1 ∪ Set.Ici 1 := by
        ext s
        simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
        constructor
        · intro hs
          rcases lt_or_ge s 1 with h1 | h2
          · exact Or.inl ⟨hs, h1⟩
          · exact Or.inr h2
        · rintro (⟨h1, _⟩ | h2)
          · exact h1
          · linarith [show r₀ < 1 by dsimp [r₀]; norm_num]
      have hint_s_Ioi :
          IntegrableOn (fun s : ℝ ↦ s * radialExtendZero g s) (Set.Ioi r₀) volume := by
        have hm : AEStronglyMeasurable (fun s : ℝ ↦ s * radialExtendZero g s)
            (volume.restrict (Set.Ioi r₀)) := by
          have hg_ext_meas : Measurable (radialExtendZero g) := by
            rw [show radialExtendZero g = fun s ↦ if 0 < s ∧ s < 1 then g s else 0 from
              funext (radialExtendZero_def g)]
            exact hg_meas.ite measurableSet_Ioo measurable_const
          exact (measurable_id.mul hg_ext_meas).aestronglyMeasurable
        refine (hrad_int_Ioi.mono_set (Ioi_subset_Ioi hr₀_pos.le)).const_mul r₀⁻¹ |>.mono' hm ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs0 : 0 < s := hr₀_pos.trans hs
        have hrad_nn : 0 ≤ radialExtendZero g s := by
          rw [radialExtendZero_def]
          split_ifs with hm'
          · exact hg_nn s hm'
          · exact le_rfl
        rw [Real.norm_of_nonneg (mul_nonneg hs0.le hrad_nn)]
        calc s * radialExtendZero g s = r₀⁻¹ * (r₀ * s) * radialExtendZero g s := by
              field_simp [hr₀_pos.ne']
          _ ≤ r₀⁻¹ * (s * s) * radialExtendZero g s :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs.le hs0.le)
                  (inv_nonneg.mpr hr₀_pos.le))
                hrad_nn
          _ = r₀⁻¹ * (s ^ 2 * radialExtendZero g s) := by ring
      rw [hunion, setIntegral_union hdisj measurableSet_Ici
        (hint_s_Ioi.mono_set (by rw [hunion]; exact subset_union_left))
        (hint_s_Ioi.mono_set (by rw [hunion]; exact subset_union_right))]
      have hzero_Ici : (∫ s in Set.Ici (1 : ℝ), s * radialExtendZero g s) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        have hnmem : s ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ by linarith [mem_Ici.mp hs, h.2]
        rw [radialExtendZero_of_notMem g hnmem, mul_zero]
      rw [hzero_Ici, add_zero]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hmem : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr₀_pos.trans hs.1, hs.2⟩
      rw [radialExtendZero_of_mem g hmem]
    rw [hIoo_r₀, hIoi_r₀]
    have hint_s2_0_r₀ : IntegrableOn (fun s : ℝ ↦ s ^ 2 * g s) (Set.Ioo 0 r₀) volume :=
      hrad_int_Ioo.mono_set (Ioo_subset_Ioo_right (by dsimp [r₀]; norm_num))
    have hint_s2_r₀_1 : IntegrableOn (fun s : ℝ ↦ s ^ 2 * g s) (Set.Ioo r₀ 1) volume :=
      hrad_int_Ioo.mono_set (Ioo_subset_Ioo_left hr₀_pos.le)
    have hint_s_r₀_1 : IntegrableOn (fun s : ℝ ↦ s * g s) (Set.Ioo r₀ 1) volume := by
      refine (hint_s2_r₀_1.const_mul r₀⁻¹).mono'
        ((measurable_id.mul hg_meas).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs0 : 0 < s := hr₀_pos.trans hs.1
      have hmem : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs0, hs.2⟩
      rw [Real.norm_of_nonneg (mul_nonneg hs0.le (hg_nn s hmem))]
      calc s * g s = r₀⁻¹ * (r₀ * s) * g s := by field_simp [hr₀_pos.ne']
        _ ≤ r₀⁻¹ * (s * s) * g s :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs.1.le hs0.le)
                (inv_nonneg.mpr hr₀_pos.le))
              (hg_nn s hmem)
        _ = r₀⁻¹ * (s ^ 2 * g s) := by ring
    have hsplit_0_1 :
        (∫ s in Set.Ioo 0 1, s ^ 2 * g s) =
          (∫ s in Set.Ioo 0 r₀, s ^ 2 * g s) + ∫ s in Set.Ioo r₀ 1, s ^ 2 * g s := by
      have hdisj : Disjoint (Set.Ioo (0 : ℝ) r₀) (Set.Ioo r₀ 1) := by
        rw [Set.disjoint_left]; intro s h1 h2; linarith [h1.2, h2.1]
      have hunion_ae : (Set.Ioo (0 : ℝ) r₀ ∪ Set.Ioo r₀ 1) =ᵐ[volume] Set.Ioo (0 : ℝ) 1 := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton r₀)] with s hs
        simp only [mem_compl_iff, mem_singleton_iff] at hs
        simp only [mem_union, mem_Ioo]
        refine ⟨?_, ?_⟩
        · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩)
          · exact ⟨h0, h1.trans (by dsimp [r₀]; norm_num)⟩
          · exact ⟨hr₀_pos.trans h1, h2⟩
        · rintro ⟨h0, h2⟩
          rcases lt_or_gt_of_ne hs with hlt | hgt
          · exact Or.inl ⟨h0, hlt⟩
          · exact Or.inr ⟨hgt, h2⟩
      rw [← setIntegral_congr_set hunion_ae,
        setIntegral_union hdisj measurableSet_Ioo hint_s2_0_r₀ hint_s2_r₀_1]
    by_cases hcase : (11 / 10 : ℝ) * r₀ ≤ 4 * Real.pi * ∫ s in Set.Ioo 0 r₀, s ^ 2 * g s
    · have htail_nn : 0 ≤ 4 * Real.pi * ∫ s in Set.Ioo r₀ 1, s * g s :=
        mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
          mul_nonneg (hr₀_pos.trans hs.1).le (hg_nn s ⟨hr₀_pos.trans hs.1, hs.2⟩))
      have hhead_le : (11 / 10 : ℝ) ≤ (4 * Real.pi / r₀) * ∫ s in Set.Ioo 0 r₀, s ^ 2 * g s := by
        calc (11 / 10 : ℝ) = ((11 / 10) * r₀) / r₀ := by field_simp [hr₀_pos.ne']
          _ ≤ (4 * Real.pi * ∫ s in Set.Ioo 0 r₀, s ^ 2 * g s) / r₀ :=
              div_le_div_of_nonneg_right hcase hr₀_pos.le
          _ = (4 * Real.pi / r₀) * ∫ s in Set.Ioo 0 r₀, s ^ 2 * g s := by ring
      dsimp [δ]
      linarith
    · push Not at hcase
      have hsplit_r₀_1 :
          (∫ s in Set.Ioo r₀ 1, s ^ 2 * g s) =
            (∫ s in Set.Ioo r₀ r₁, s ^ 2 * g s) + ∫ s in Set.Ioo r₁ 1, s ^ 2 * g s := by
        have hdisj : Disjoint (Set.Ioo r₀ r₁) (Set.Ioo r₁ 1) := by
          rw [Set.disjoint_left]; intro s h1 h2; linarith [h1.2, h2.1]
        have hunion_ae : (Set.Ioo r₀ r₁ ∪ Set.Ioo r₁ 1) =ᵐ[volume] Set.Ioo r₀ 1 := by
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton r₁)] with s hs
          simp only [mem_compl_iff, mem_singleton_iff] at hs
          simp only [mem_union, mem_Ioo]
          refine ⟨?_, ?_⟩
          · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩)
            · exact ⟨h0, h1.trans hr₁_lt_one⟩
            · exact ⟨hr₀_lt_r₁.trans h1, h2⟩
          · rintro ⟨h0, h2⟩
            rcases lt_or_gt_of_ne hs with hlt | hgt
            · exact Or.inl ⟨h0, hlt⟩
            · exact Or.inr ⟨hgt, h2⟩
        rw [← setIntegral_congr_set hunion_ae,
          setIntegral_union hdisj measurableSet_Ioo
            (hint_s2_r₀_1.mono_set (Ioo_subset_Ioo_right hr₁_lt_one.le))
            (hint_s2_r₀_1.mono_set (Ioo_subset_Ioo_left hr₀_lt_r₁.le))]
      have hmass_split :
          (4 * Real.pi * ∫ s in Set.Ioo 0 r₀, s ^ 2 * g s) +
            4 * Real.pi * ∫ s in Set.Ioo r₀ 1, s ^ 2 * g s = 1 := by
        rw [← mul_add, ← hsplit_0_1, hrad_mass]
      have hα_ge : (1 / 2 : ℝ) ≤ 4 * Real.pi * ∫ s in Set.Ioo r₀ r₁, s ^ 2 * g s := by
        by_contra hlt_half
        push Not at hlt_half
        have hsum_half :
            (1 / 2 : ℝ) < (4 * Real.pi * ∫ s in Set.Ioo 0 r₀, s ^ 2 * g s) +
              4 * Real.pi * ∫ s in Set.Ioo r₁ 1, s ^ 2 * g s := by
          have hmr : 4 * Real.pi * ∫ s in Set.Ioo r₀ 1, s ^ 2 * g s =
              (4 * Real.pi * ∫ s in Set.Ioo r₀ r₁, s ^ 2 * g s) +
                4 * Real.pi * ∫ s in Set.Ioo r₁ 1, s ^ 2 * g s := by
            rw [hsplit_r₀_1, mul_add]
          linarith
        have hint_pow2 : ∀ a b : ℝ, a ≤ b →
            (∫ s in Set.Ioo a b, s ^ 2) = (b ^ 3 - a ^ 3) / 3 := by
          intro a b hab
          rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
            integral_pow]
          norm_num
        have htail_le :
            (∫ s in Set.Ioo r₁ 1, s ^ 2 * g s) ≤ g r₁ * ((1 - r₁ ^ 3) / 3) := by
          calc (∫ s in Set.Ioo r₁ 1, s ^ 2 * g s)
              ≤ ∫ s in Set.Ioo r₁ 1, s ^ 2 * g r₁ := by
                refine setIntegral_mono_on
                  (hint_s2_r₀_1.mono_set (Ioo_subset_Ioo_left hr₀_lt_r₁.le))
                  ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr₁_lt_one.le).mp
                    (intervalIntegral.intervalIntegrable_pow 2) |>.mul_const (g r₁))
                  measurableSet_Ioo fun s hs ↦ ?_
                exact mul_le_mul_of_nonneg_left
                  (hg_anti ⟨hr₁_pos, hr₁_lt_one⟩ ⟨hr₁_pos.trans hs.1, hs.2⟩ hs.1.le)
                  (sq_nonneg s)
            _ = g r₁ * ∫ s in Set.Ioo r₁ 1, s ^ 2 := by
                rw [integral_mul_const, mul_comm]
            _ = g r₁ * ((1 - r₁ ^ 3) / 3) := by
                rw [hint_pow2 r₁ 1 hr₁_lt_one.le, one_pow]
        have hmid_ge :
            g r₁ * ((r₁ ^ 3 - r₀ ^ 3) / 3) ≤ ∫ s in Set.Ioo r₀ r₁, s ^ 2 * g s := by
          calc g r₁ * ((r₁ ^ 3 - r₀ ^ 3) / 3)
              = ∫ s in Set.Ioo r₀ r₁, s ^ 2 * g r₁ := by
                rw [integral_mul_const, mul_comm, hint_pow2 r₀ r₁ hr₀_lt_r₁.le]
            _ ≤ ∫ s in Set.Ioo r₀ r₁, s ^ 2 * g s := by
                refine setIntegral_mono_on
                  ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr₀_lt_r₁.le).mp
                    (intervalIntegral.intervalIntegrable_pow 2) |>.mul_const (g r₁))
                  (hint_s2_r₀_1.mono_set (Ioo_subset_Ioo_right hr₁_lt_one.le))
                  measurableSet_Ioo fun s hs ↦ ?_
                exact mul_le_mul_of_nonneg_left
                  (hg_anti ⟨hr₀_pos.trans hs.1, hs.2.trans hr₁_lt_one⟩ ⟨hr₁_pos, hr₁_lt_one⟩
                    hs.2.le)
                  (sq_nonneg s)
        have h1mr1 : (0 : ℝ) < 1 - r₁ ^ 3 := by dsimp [r₁]; norm_num
        have hgr1_gt :
            (3 / (4 * Real.pi * (1 - r₁ ^ 3))) * (1 / 2 - (11 / 10) * r₀) < g r₁ := by
          have h1 : (1 / 2 - (11 / 10) * r₀) < 4 * Real.pi * (g r₁ * ((1 - r₁ ^ 3) / 3)) := by
            linarith [mul_le_mul_of_nonneg_left htail_le (by positivity : 0 ≤ 4 * Real.pi)]
          have hpi : 0 < 4 * Real.pi := by positivity
          calc (3 / (4 * Real.pi * (1 - r₁ ^ 3))) * (1 / 2 - (11 / 10) * r₀)
              < (3 / (4 * Real.pi * (1 - r₁ ^ 3))) *
                  (4 * Real.pi * (g r₁ * ((1 - r₁ ^ 3) / 3))) := by gcongr
            _ = g r₁ := by field_simp [hpi.ne', h1mr1.ne']
        have hpi : 0 < 4 * Real.pi := by positivity
        have hr1r0 : (0 : ℝ) < r₁ ^ 3 - r₀ ^ 3 := by dsimp [r₀, r₁]; norm_num
        have hge32 : (3 / 2 : ℝ) ≤
            (3 / (1 - r₁ ^ 3)) * (1 / 2 - (11 / 10) * r₀) * ((r₁ ^ 3 - r₀ ^ 3) / 3) := by
          dsimp [r₀, r₁]; norm_num
        have hcontr : (3 / 2 : ℝ) < 4 * Real.pi * ∫ s in Set.Ioo r₀ r₁, s ^ 2 * g s := by
          calc (3 / 2 : ℝ)
              ≤ (3 / (1 - r₁ ^ 3)) * (1 / 2 - (11 / 10) * r₀) *
                  ((r₁ ^ 3 - r₀ ^ 3) / 3) := hge32
            _ = 4 * Real.pi *
                  (((3 / (4 * Real.pi * (1 - r₁ ^ 3))) * (1 / 2 - (11 / 10) * r₀)) *
                    ((r₁ ^ 3 - r₀ ^ 3) / 3)) := by field_simp [hpi.ne', h1mr1.ne']
            _ < 4 * Real.pi * (g r₁ * ((r₁ ^ 3 - r₀ ^ 3) / 3)) := by gcongr
            _ ≤ 4 * Real.pi * ∫ s in Set.Ioo r₀ r₁, s ^ 2 * g s := by gcongr
        linarith
      have hs_split_r₀_1 :
          (∫ s in Set.Ioo r₀ 1, s * g s) =
            (∫ s in Set.Ioo r₀ r₁, s * g s) + ∫ s in Set.Ioo r₁ 1, s * g s := by
        have hdisj : Disjoint (Set.Ioo r₀ r₁) (Set.Ioo r₁ 1) := by
          rw [Set.disjoint_left]; intro s h1 h2; linarith [h1.2, h2.1]
        have hunion_ae : (Set.Ioo r₀ r₁ ∪ Set.Ioo r₁ 1) =ᵐ[volume] Set.Ioo r₀ 1 := by
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton r₁)] with s hs
          simp only [mem_compl_iff, mem_singleton_iff] at hs
          simp only [mem_union, mem_Ioo]
          refine ⟨?_, ?_⟩
          · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩)
            · exact ⟨h0, h1.trans hr₁_lt_one⟩
            · exact ⟨hr₀_lt_r₁.trans h1, h2⟩
          · rintro ⟨h0, h2⟩
            rcases lt_or_gt_of_ne hs with hlt | hgt
            · exact Or.inl ⟨h0, hlt⟩
            · exact Or.inr ⟨hgt, h2⟩
        rw [← setIntegral_congr_set hunion_ae,
          setIntegral_union hdisj measurableSet_Ioo
            (hint_s_r₀_1.mono_set (Ioo_subset_Ioo_right hr₁_lt_one.le))
            (hint_s_r₀_1.mono_set (Ioo_subset_Ioo_left hr₀_lt_r₁.le))]
      have hmid_s :
          r₁⁻¹ * (∫ s in Set.Ioo r₀ r₁, s ^ 2 * g s) ≤ ∫ s in Set.Ioo r₀ r₁, s * g s := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on
          ((hint_s2_r₀_1.mono_set (Ioo_subset_Ioo_right hr₁_lt_one.le)).const_mul r₁⁻¹)
          (hint_s_r₀_1.mono_set (Ioo_subset_Ioo_right hr₁_lt_one.le))
          measurableSet_Ioo fun s hs ↦ ?_
        have hs0 : 0 < s := hr₀_pos.trans hs.1
        have hgnn : 0 ≤ g s := hg_nn s ⟨hs0, hs.2.trans hr₁_lt_one⟩
        calc r₁⁻¹ * (s ^ 2 * g s) = (s / r₁) * (s * g s) := by ring
          _ ≤ 1 * (s * g s) :=
              mul_le_mul_of_nonneg_right ((div_le_one hr₁_pos).mpr hs.2.le)
                (mul_nonneg hs0.le hgnn)
          _ = s * g s := one_mul _
      have htail_s :
          (∫ s in Set.Ioo r₁ 1, s ^ 2 * g s) ≤ ∫ s in Set.Ioo r₁ 1, s * g s := by
        refine setIntegral_mono_on
          (hint_s2_r₀_1.mono_set (Ioo_subset_Ioo_left hr₀_lt_r₁.le))
          (hint_s_r₀_1.mono_set (Ioo_subset_Ioo_left hr₀_lt_r₁.le))
          measurableSet_Ioo fun s hs ↦ ?_
        have hs0 : 0 < s := hr₁_pos.trans hs.1
        have hgnn : 0 ≤ g s := hg_nn s ⟨hs0, hs.2⟩
        calc s ^ 2 * g s = s * (s * g s) := by ring
          _ ≤ 1 * (s * g s) :=
              mul_le_mul_of_nonneg_right hs.2.le (mul_nonneg hs0.le hgnn)
          _ = s * g s := one_mul _
      have htail_bound :
          (1 + δ) * (4 * Real.pi * ∫ s in Set.Ioo r₀ 1, s ^ 2 * g s) ≤
            4 * Real.pi * ∫ s in Set.Ioo r₀ 1, s * g s := by
        have h1 : r₁⁻¹ * (4 * Real.pi * ∫ s in Set.Ioo r₀ r₁, s ^ 2 * g s) +
            4 * Real.pi * ∫ s in Set.Ioo r₁ 1, s ^ 2 * g s ≤
            4 * Real.pi * ∫ s in Set.Ioo r₀ 1, s * g s := by
          rw [hs_split_r₀_1, mul_add]
          linarith [mul_le_mul_of_nonneg_left hmid_s (by positivity : 0 ≤ 4 * Real.pi),
            mul_le_mul_of_nonneg_left htail_s (by positivity : 0 ≤ 4 * Real.pi)]
        have h2 : r₁⁻¹ * (4 * Real.pi * ∫ s in Set.Ioo r₀ r₁, s ^ 2 * g s) +
            4 * Real.pi * ∫ s in Set.Ioo r₁ 1, s ^ 2 * g s =
            (r₁⁻¹ - 1) * (4 * Real.pi * ∫ s in Set.Ioo r₀ r₁, s ^ 2 * g s) +
              4 * Real.pi * ∫ s in Set.Ioo r₀ 1, s ^ 2 * g s := by
          rw [hsplit_r₀_1]; ring
        have hr1_sub : 0 ≤ r₁⁻¹ - 1 := by dsimp [r₁]; norm_num
        have h3 : (1 / 2 : ℝ) * (r₁⁻¹ - 1) ≤
            (r₁⁻¹ - 1) * (4 * Real.pi * ∫ s in Set.Ioo r₀ r₁, s ^ 2 * g s) :=
          (mul_le_mul_of_nonneg_right hα_ge hr1_sub).trans_eq (by ring)
        have htail_le1 : 4 * Real.pi * ∫ s in Set.Ioo r₀ 1, s ^ 2 * g s ≤ 1 := by
          have hhead_nn : 0 ≤ 4 * Real.pi * ∫ s in Set.Ioo 0 r₀, s ^ 2 * g s :=
            mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
              mul_nonneg (sq_nonneg s) (hg_nn s ⟨hs.1, hs.2.trans (by dsimp [r₀]; norm_num)⟩))
          linarith [hmass_split]
        have hδ_le : δ ≤ (1 / 2 : ℝ) * (r₁⁻¹ - 1) := by dsimp [δ, r₁]; norm_num
        have hδT : δ * (4 * Real.pi * ∫ s in Set.Ioo r₀ 1, s ^ 2 * g s) ≤
            (1 / 2 : ℝ) * (r₁⁻¹ - 1) := by
          calc δ * (4 * Real.pi * ∫ s in Set.Ioo r₀ 1, s ^ 2 * g s)
              ≤ δ * 1 := mul_le_mul_of_nonneg_left htail_le1 (by dsimp [δ]; norm_num)
            _ = δ := mul_one δ
            _ ≤ (1 / 2 : ℝ) * (r₁⁻¹ - 1) := hδ_le
        calc (1 + δ) * (4 * Real.pi * ∫ s in Set.Ioo r₀ 1, s ^ 2 * g s)
            = δ * (4 * Real.pi * ∫ s in Set.Ioo r₀ 1, s ^ 2 * g s) +
                4 * Real.pi * ∫ s in Set.Ioo r₀ 1, s ^ 2 * g s := by ring
          _ ≤ (1 / 2 : ℝ) * (r₁⁻¹ - 1) + 4 * Real.pi * ∫ s in Set.Ioo r₀ 1, s ^ 2 * g s :=
              add_le_add_left hδT _
          _ ≤ (r₁⁻¹ - 1) * (4 * Real.pi * ∫ s in Set.Ioo r₀ r₁, s ^ 2 * g s) +
                4 * Real.pi * ∫ s in Set.Ioo r₀ 1, s ^ 2 * g s :=
              add_le_add_left h3 _
          _ = r₁⁻¹ * (4 * Real.pi * ∫ s in Set.Ioo r₀ r₁, s ^ 2 * g s) +
                4 * Real.pi * ∫ s in Set.Ioo r₁ 1, s ^ 2 * g s := h2.symm
          _ ≤ 4 * Real.pi * ∫ s in Set.Ioo r₀ 1, s * g s := h1
      have hhead_nn : 0 ≤ 4 * Real.pi * ∫ s in Set.Ioo 0 r₀, s ^ 2 * g s :=
        mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
          mul_nonneg (sq_nonneg s) (hg_nn s ⟨hs.1, hs.2.trans (by dsimp [r₀]; norm_num)⟩))
      have hcoeff : 1 + δ - r₀⁻¹ ≤ 0 := by dsimp [δ, r₀]; norm_num
      have hrew_U :
          -(4 * Real.pi / r₀) * (∫ s in Set.Ioo 0 r₀, s ^ 2 * g s) -
            4 * Real.pi * (∫ s in Set.Ioo r₀ 1, s * g s) ≤
            -(1 + δ) + (1 + δ - r₀⁻¹) * (4 * Real.pi * ∫ s in Set.Ioo 0 r₀, s ^ 2 * g s) := by
        have hmass_tail : 4 * Real.pi * ∫ s in Set.Ioo r₀ 1, s ^ 2 * g s =
            1 - 4 * Real.pi * ∫ s in Set.Ioo 0 r₀, s ^ 2 * g s := by
          linarith [hmass_split]
        have htb2 : (1 + δ) - (1 + δ) * (4 * Real.pi * ∫ s in Set.Ioo 0 r₀, s ^ 2 * g s) ≤
            4 * Real.pi * ∫ s in Set.Ioo r₀ 1, s * g s := by
          calc (1 + δ) - (1 + δ) * (4 * Real.pi * ∫ s in Set.Ioo 0 r₀, s ^ 2 * g s)
              = (1 + δ) * (1 - 4 * Real.pi * ∫ s in Set.Ioo 0 r₀, s ^ 2 * g s) := by ring
            _ = (1 + δ) * (4 * Real.pi * ∫ s in Set.Ioo r₀ 1, s ^ 2 * g s) := by
                rw [hmass_tail]
            _ ≤ 4 * Real.pi * ∫ s in Set.Ioo r₀ 1, s * g s := htail_bound
        calc -(4 * Real.pi / r₀) * (∫ s in Set.Ioo 0 r₀, s ^ 2 * g s) -
              4 * Real.pi * (∫ s in Set.Ioo r₀ 1, s * g s)
            ≤ -(4 * Real.pi / r₀) * (∫ s in Set.Ioo 0 r₀, s ^ 2 * g s) -
                ((1 + δ) - (1 + δ) * (4 * Real.pi * ∫ s in Set.Ioo 0 r₀, s ^ 2 * g s)) :=
              sub_le_sub_left htb2 _
          _ = -(1 + δ) + (1 + δ - r₀⁻¹) * (4 * Real.pi * ∫ s in Set.Ioo 0 r₀, s ^ 2 * g s) := by
              ring
      have hprod_np :
          (1 + δ - r₀⁻¹) * (4 * Real.pi * ∫ s in Set.Ioo 0 r₀, s ^ 2 * g s) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcoeff hhead_nn
      calc -(4 * Real.pi / r₀) * (∫ s in Set.Ioo 0 r₀, s ^ 2 * g s) -
            4 * Real.pi * (∫ s in Set.Ioo r₀ 1, s * g s)
          ≤ -(1 + δ) + (1 + δ - r₀⁻¹) * (4 * Real.pi * ∫ s in Set.Ioo 0 r₀, s ^ 2 * g s) := hrew_U
        _ ≤ -(1 + δ) + 0 := add_le_add_right hprod_np _
        _ = -1 - δ := by ring
  have hU_nonzero : ∀ y ∈ Metric.closedBall (0 : E3) r₀, y ≠ 0 →
      gravPotential (extendZeroLp ρ) y ≤ -1 - δ := by
    intro y hy hy0
    rw [gravPotential_congr_ae hae y]
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hy_le : ‖y‖ ≤ r₀ := mem_closedBall_zero_iff.mp hy
    have hnorm_r₀ : ‖r₀ • e₁‖ = r₀ := by
      rw [norm_smul, he₁, mul_one, Real.norm_of_nonneg hr₀_pos.le]
    exact (gravPotential_radial_mono hg_meas hg_nn hrad_int_Ioi hy_pos
      (by rw [hnorm_r₀]; exact hy_le)).trans hU_r₀
  by_cases hx0 : x = 0
  · subst hx0
    have hcont := continuous_gravPotential_extendZeroLp hp ρ
    let seq : ℕ → E3 := fun n ↦ (r₀ / (n + 1 : ℝ)) • e₁
    have hseq_lim : Tendsto seq atTop (𝓝 (0 : E3)) := by
      have h0 : Tendsto (fun n : ℕ ↦ r₀ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using h0.smul (tendsto_const_nhds (x := e₁))
    have hseq_le : ∀ n : ℕ, gravPotential (extendZeroLp ρ) (seq n) ≤ -1 - δ := by
      intro n
      have hpos : 0 < r₀ / ((n : ℝ) + 1) := by positivity
      have hle1 : r₀ / ((n : ℝ) + 1) ≤ r₀ :=
        div_le_self hr₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hsn : ‖seq n‖ = r₀ / ((n : ℝ) + 1) := by
        dsimp [seq]; rw [norm_smul, he₁, mul_one, Real.norm_of_nonneg hpos.le]
      exact hU_nonzero (seq n) (mem_closedBall_zero_iff.mpr (by rw [hsn]; exact hle1))
        (norm_ne_zero_iff.mp (by rw [hsn]; exact hpos.ne'))
    exact le_of_tendsto' ((hcont.tendsto 0).comp hseq_lim) hseq_le
  · exact hU_nonzero x hx hx0

end UniformCenterBound

end Papers.arxiv_2412_01544
