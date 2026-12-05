module

public import Papers.arxiv_2401_01121.DipoleWavePacket

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Bounded and Unbounded Schwartz Convolutions of Discrete Distributions

Formalization of Lemmas 1 and 2 from S. Yu. Favorov, *"The crystalline measure that is not a
Fourier Quasicrystal"* (`arXiv:2401.01121`, `main.tex`):

1. **Lemma 1 (`\label{L1}`, lines 124–139)**: If `u` is a discrete measure whose variation measure
   `|u|` is a tempered distribution (i.e. has temperate growth), then `|u|((-r, r)) = O(r^T)` as
   `r → ∞` and `t ↦ (𝓕 u * φ)(t)` is bounded for every Schwartz test function `φ` (both on `ℝ` and
   on `ℝ^d`).
2. **Lemma 2 (`\label{L2}`, lines 144–195)**: If `u ∈ 𝓢'(ℝ, ℂ)` restricts on each interval
   `(λ_n - 1/(2λ_n), λ_n + 1/(2λ_n))` to the dipole `τ_n^{-2/3}(δ_{λ_n + τ_n} - δ_{λ_n})` where
   `τ_n → 0`, `λ_n → ∞`, and `log τ_n / log λ_n → -∞`, then there exists `φ ∈ 𝓢(ℝ, ℂ)` such
   that `t ↦ (𝓕 u * φ)(t)` is unbounded on `ℝ`.

Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2401_01121.ball_variation_bound`
* `Papers.arxiv_2401_01121.bounded_fourier_conv_of_discrete_temperate`
* `Papers.arxiv_2401_01121.bounded_fourier_conv_of_discrete_temperate_euclid`
* `Papers.arxiv_2401_01121.unbounded_fourier_conv_of_dipole_seq`

## Source correspondence

* `main.tex` (`arXiv:2401.01121`):
  * `\label{L1}` (lines 124–139): `ball_variation_bound`,
    `bounded_fourier_conv_of_discrete_temperate`,
    `bounded_fourier_conv_of_discrete_temperate_euclid`.
  * `\label{L2}` (lines 144–195): `unbounded_fourier_conv_of_dipole_seq`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2401_01121

public section

noncomputable section

open Complex Filter Finset MeasureTheory Set Topology
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

/-! ### Section 1: Lemma 1 — Boundedness of `𝓕 u * φ` when `|u|` is tempered -/

/-- Polynomial interval-growth bound for a positive Borel measure of temperate growth on `ℝ`:
there exist `T : ℕ` and `C ≥ 0` such that `|u|((-r, r)) ≤ C * r ^ T` for all `r ≥ 1`. -/
theorem ball_variation_bound (u : 𝓢'(ℝ, ℂ)) [u.variationMeasure.HasTemperateGrowth] :
    ∃ (T : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ r : ℝ, 1 ≤ r → (u.variationMeasure (Set.Ioo (-r) r)).toReal ≤ C * r ^ T := by
  obtain ⟨T, C, hC, hbd⟩ :=
    MeasureTheory.Measure.HasTemperateGrowth.exists_ball_bound
      (inferInstance : u.variationMeasure.HasTemperateGrowth)
  refine ⟨T, C, hC, fun r hr ↦ ?_⟩
  simpa [Real.ball_eq_Ioo] using hbd r hr

/-- **Lemma 1 (`\label{L1}` on `ℝ`)**: if `u : 𝓢'(ℝ, ℂ)` is a discrete measure whose variation
measure has temperate growth, then for every `φ : 𝓢(ℝ, ℂ)` the convolution `𝓕 u * φ` is
bounded on `ℝ`. -/
theorem bounded_fourier_conv_of_discrete_temperate {u : 𝓢'(ℝ, ℂ)} (hu : u.IsDiscreteMeasure)
    [u.variationMeasure.HasTemperateGrowth] (φ : 𝓢(ℝ, ℂ)) :
    BddAbove (Set.range fun t : ℝ ↦ ‖TemperedDistribution.schwartzConv (𝓕 u) φ t‖) :=
  (TemperedDistribution.isDiscreteMeasure_iff.mp hu).1.bddAbove_norm_schwartzConv_fourier φ

/-- **Lemma 1 (`\label{L1}` on `ℝ^d`)**: if `u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)` is a discrete
measure whose variation measure has temperate growth, then for every
`φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)` the convolution `𝓕 u * φ` is bounded on `ℝ^d`. -/
theorem bounded_fourier_conv_of_discrete_temperate_euclid {d : ℕ}
    {u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hu : u.IsDiscreteMeasure)
    [u.variationMeasure.HasTemperateGrowth] (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    BddAbove (Set.range fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖TemperedDistribution.schwartzConv (𝓕 u) φ t‖) :=
  (TemperedDistribution.isDiscreteMeasure_iff.mp hu).1.bddAbove_norm_schwartzConv_fourier φ

/-! ### Section 2: Lemma 2 — Unboundedness of `𝓕 u * φ` under dipole localizations -/

private lemma sum_rpow_neg_one_third_lt {tau : ℕ → ℝ} (htau_pos : ∀ k, 0 < tau k)
    (htau_step : ∀ k, tau (k + 1) ≤ tau k / 64) (k : ℕ) :
    ∑ p ∈ Finset.range k, (tau p) ^ (-(1 / 3 : ℝ)) <
      (1 / 3 : ℝ) * (tau k) ^ (-(1 / 3 : ℝ)) := by
  have hstep4 : ∀ p : ℕ, 4 * (tau p) ^ (-(1 / 3 : ℝ)) ≤ (tau (p + 1)) ^ (-(1 / 3 : ℝ)) := by
    intro p
    have h64 : (64 : ℝ) ^ (1 / 3 : ℝ) = 4 := by
      have h43 : (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h43, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc 4 * (tau p) ^ (-(1 / 3 : ℝ))
        = (tau p) ^ (-(1 / 3 : ℝ)) * (64 : ℝ) ^ (1 / 3 : ℝ) := by rw [h64, mul_comm]
      _ = (tau p / 64) ^ (-(1 / 3 : ℝ)) := by
          rw [Real.div_rpow (htau_pos p).le (by norm_num),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 64)]
          field_simp
      _ ≤ (tau (p + 1)) ^ (-(1 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (htau_pos _) (htau_step p) (by norm_num)
  have hbound : ∀ m : ℕ,
      ∑ p ∈ Finset.range m, (tau p) ^ (-(1 / 3 : ℝ)) ≤
        ((1 / 3 : ℝ) - (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ m) * (tau m) ^ (-(1 / 3 : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm4 := hstep4 m
      calc ∑ p ∈ Finset.range m, (tau p) ^ (-(1 / 3 : ℝ)) + (tau m) ^ (-(1 / 3 : ℝ))
          ≤ ((1 / 3 : ℝ) - (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ m) * (tau m) ^ (-(1 / 3 : ℝ)) +
              (tau m) ^ (-(1 / 3 : ℝ)) :=
            add_le_add ih le_rfl
        _ = ((1 / 3 : ℝ) - (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (m + 1)) *
              (4 * (tau m) ^ (-(1 / 3 : ℝ))) := by rw [pow_succ]; ring
        _ ≤ ((1 / 3 : ℝ) - (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (m + 1)) *
              (tau (m + 1)) ^ (-(1 / 3 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left hm4 ?_
            have h14 : (1 / 4 : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith
  have hpos_k : 0 < (tau k) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos (htau_pos k) _
  have hpow_pos : 0 < (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ k := by positivity
  calc ∑ p ∈ Finset.range k, (tau p) ^ (-(1 / 3 : ℝ))
      ≤ ((1 / 3 : ℝ) - (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ k) * (tau k) ^ (-(1 / 3 : ℝ)) := hbound k
    _ < (1 / 3 : ℝ) * (tau k) ^ (-(1 / 3 : ℝ)) := by nlinarith

private lemma tsum_rpow_two_thirds_lt {tau : ℕ → ℝ} (htau_pos : ∀ k, 0 < tau k)
    (htau_step : ∀ k, tau (k + 1) ≤ tau k / 64) (k : ℕ) :
    Summable (fun j : ℕ ↦ (tau (k + 1 + j)) ^ (2 / 3 : ℝ)) ∧
      ∑' j : ℕ, (tau (k + 1 + j)) ^ (2 / 3 : ℝ) <
        (2 / (3 * Real.pi)) * (tau k) ^ (2 / 3 : ℝ) := by
  have hstep16 : ∀ p : ℕ, (tau (p + 1)) ^ (2 / 3 : ℝ) ≤ (1 / 16 : ℝ) * (tau p) ^ (2 / 3 : ℝ) := by
    intro p
    have h64 : (64 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 / 16 := by
      have h26 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
      rw [h26, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (tau (p + 1)) ^ (2 / 3 : ℝ)
        ≤ (tau p / 64) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (htau_pos _).le (htau_step p) (by norm_num)
      _ = (tau p) ^ (2 / 3 : ℝ) * (64 : ℝ) ^ (-(2 / 3 : ℝ)) := by
          rw [div_eq_mul_inv, Real.mul_rpow (htau_pos p).le (by positivity),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 64)]
      _ = (1 / 16 : ℝ) * (tau p) ^ (2 / 3 : ℝ) := by rw [h64, mul_comm]
  have hterm : ∀ j : ℕ,
      (tau (k + 1 + j)) ^ (2 / 3 : ℝ) ≤ (tau k) ^ (2 / 3 : ℝ) * (1 / 16 : ℝ) ^ (j + 1) := by
    intro j
    induction j with
    | zero => simpa [mul_comm] using hstep16 k
    | succ j ih =>
      rw [show k + 1 + (j + 1) = (k + 1 + j) + 1 by omega]
      calc (tau ((k + 1 + j) + 1)) ^ (2 / 3 : ℝ)
          ≤ (1 / 16 : ℝ) * (tau (k + 1 + j)) ^ (2 / 3 : ℝ) := hstep16 _
        _ ≤ (1 / 16 : ℝ) * ((tau k) ^ (2 / 3 : ℝ) * (1 / 16 : ℝ) ^ (j + 1)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (tau k) ^ (2 / 3 : ℝ) * (1 / 16 : ℝ) ^ (j + 1 + 1) := by rw [pow_succ]; ring
  have hgeom_sum : Summable (fun j : ℕ ↦ (tau k) ^ (2 / 3 : ℝ) * (1 / 16 : ℝ) ^ (j + 1)) := by
    have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
      (by norm_num : (1 / 16 : ℝ) < 1)).mul_left ((tau k) ^ (2 / 3 : ℝ) * (1 / 16 : ℝ))
    refine hs.congr fun j ↦ ?_
    rw [pow_succ]; ring
  have hsumm : Summable (fun j : ℕ ↦ (tau (k + 1 + j)) ^ (2 / 3 : ℝ)) :=
    hgeom_sum.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (htau_pos _).le _) hterm
  refine ⟨hsumm, ?_⟩
  have htsum_geom :
      (∑' j : ℕ, (tau k) ^ (2 / 3 : ℝ) * (1 / 16 : ℝ) ^ (j + 1)) =
        (1 / 15 : ℝ) * (tau k) ^ (2 / 3 : ℝ) := by
    have h1 : (fun j : ℕ ↦ (tau k) ^ (2 / 3 : ℝ) * (1 / 16 : ℝ) ^ (j + 1)) =
        fun j : ℕ ↦ ((tau k) ^ (2 / 3 : ℝ) * (1 / 16 : ℝ)) * (1 / 16 : ℝ) ^ j := by
      ext j; rw [pow_succ]; ring
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hpos_k : 0 < (tau k) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (htau_pos k) _
  have hpi : (1 / 15 : ℝ) < 2 / (3 * Real.pi) := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [Real.pi_pos]
  calc ∑' j : ℕ, (tau (k + 1 + j)) ^ (2 / 3 : ℝ)
      ≤ ∑' j : ℕ, (tau k) ^ (2 / 3 : ℝ) * (1 / 16 : ℝ) ^ (j + 1) :=
        hsumm.tsum_le_tsum hterm hgeom_sum
    _ = (1 / 15 : ℝ) * (tau k) ^ (2 / 3 : ℝ) := htsum_geom
    _ < (2 / (3 * Real.pi)) * (tau k) ^ (2 / 3 : ℝ) := mul_lt_mul_of_pos_right hpi hpos_k

private lemma modulate_dipolePacket_eval (lam tau : ℕ → ℝ) (hlam0 : ∀ k, 4 ≤ lam k)
    (htau_pos : ∀ k, 0 < tau k) (htau_small : ∀ k, tau k < 1 / (3 * lam k))
    {u : 𝓢'(ℝ, ℂ)}
    (hlocal : ∀ (k : ℕ) (ψ : 𝓢(ℝ, ℂ)),
      tsupport (ψ : ℝ → ℂ) ⊆ Set.Ioo (lam k - 1 / (2 * lam k)) (lam k + 1 / (2 * lam k)) →
      u ψ = ((tau k) ^ (-(2 / 3 : ℝ)) : ℝ) • (ψ (lam k + tau k) - ψ (lam k)))
    (t : ℝ) (k : ℕ) :
    u (TemperedDistribution.modulateNegCLM t (dipolePacket lam tau hlam0 k)) =
      ((tau k) ^ (-(1 / 3 : ℝ)) : ℝ) •
        (Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((lam k + tau k : ℝ) : ℂ)) -
          Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (lam k : ℂ))) := by
  have hlam_pos : 0 < lam k := by linarith [hlam0 k]
  have hsupp : tsupport ((TemperedDistribution.modulateNegCLM t (dipolePacket lam tau hlam0 k) :
      𝓢(ℝ, ℂ)) : ℝ → ℂ) ⊆ Set.Ioo (lam k - 1 / (2 * lam k)) (lam k + 1 / (2 * lam k)) := by
    refine (closure_minimal (fun x hx ↦ ?_)
      (isClosed_tsupport ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ))).trans
      (tsupport_dipolePacket_subset lam tau hlam0 k)
    rw [Function.mem_support] at hx
    apply subset_tsupport
    rw [Function.mem_support]
    intro h0
    apply hx
    rw [TemperedDistribution.modulateNegCLM_apply]
    simp [h0]
  rw [hlocal k _ hsupp]
  have heval1 :
      ((TemperedDistribution.modulateNegCLM t (dipolePacket lam tau hlam0 k) : 𝓢(ℝ, ℂ)) : ℝ → ℂ)
        (lam k + tau k) =
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((lam k + tau k : ℝ) : ℂ)) *
          (((tau k) ^ (1 / 3 : ℝ) : ℝ) : ℂ) := by
    rw [TemperedDistribution.modulateNegCLM_apply, dipolePacket_apply]
    have harg : |lam k * (lam k + tau k - lam k)| ≤ 1 / 3 := by
      have heq : lam k * (lam k + tau k - lam k) = lam k * tau k := by ring
      rw [heq, abs_of_pos (mul_pos hlam_pos (htau_pos k))]
      have hlt := htau_small k
      rw [lt_div_iff₀ (by positivity)] at hlt
      linarith
    rw [dipoleSmoothCutoff_eq_one_of_abs_le harg, mul_one]
    simp only [inner, star_trivial, RCLike.re_to_real]
    congr 2; push_cast; ring
  have heval0 :
      ((TemperedDistribution.modulateNegCLM t (dipolePacket lam tau hlam0 k) : 𝓢(ℝ, ℂ)) : ℝ → ℂ)
        (lam k) =
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (lam k : ℂ)) *
          (((tau k) ^ (1 / 3 : ℝ) : ℝ) : ℂ) := by
    rw [TemperedDistribution.modulateNegCLM_apply, dipolePacket_apply]
    have harg : |lam k * (lam k - lam k)| ≤ 1 / 3 := by simp
    rw [dipoleSmoothCutoff_eq_one_of_abs_le harg, mul_one]
    simp only [inner, star_trivial, RCLike.re_to_real]
    congr 2; push_cast; ring
  rw [heval1, heval0, Complex.real_smul, Complex.real_smul]
  have hrpow : ((tau k) ^ (-(2 / 3 : ℝ)) : ℝ) * ((tau k) ^ (1 / 3 : ℝ) : ℝ) =
      (tau k) ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_add (htau_pos k)]; norm_num
  have hrpow_c : (((tau k) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * (((tau k) ^ (1 / 3 : ℝ) : ℝ) : ℂ) =
      (((tau k) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) := by
    exact_mod_cast hrpow
  calc (((tau k) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((lam k + tau k : ℝ) : ℂ)) *
          (((tau k) ^ (1 / 3 : ℝ) : ℝ) : ℂ) -
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (lam k : ℂ)) *
          (((tau k) ^ (1 / 3 : ℝ) : ℝ) : ℂ))
      = ((((tau k) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * (((tau k) ^ (1 / 3 : ℝ) : ℝ) : ℂ)) *
          (Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((lam k + tau k : ℝ) : ℂ)) -
            Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (lam k : ℂ))) := by ring
    _ = (((tau k) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
          (Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((lam k + tau k : ℝ) : ℂ)) -
            Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (lam k : ℂ))) := by rw [hrpow_c]

private lemma norm_modulate_dipolePacket_eval (lam tau : ℕ → ℝ) (hlam0 : ∀ k, 4 ≤ lam k)
    (htau_pos : ∀ k, 0 < tau k) (htau_small : ∀ k, tau k < 1 / (3 * lam k))
    {u : 𝓢'(ℝ, ℂ)}
    (hlocal : ∀ (k : ℕ) (ψ : 𝓢(ℝ, ℂ)),
      tsupport (ψ : ℝ → ℂ) ⊆ Set.Ioo (lam k - 1 / (2 * lam k)) (lam k + 1 / (2 * lam k)) →
      u ψ = ((tau k) ^ (-(2 / 3 : ℝ)) : ℝ) • (ψ (lam k + tau k) - ψ (lam k)))
    (t : ℝ) (k : ℕ) :
    ‖u (TemperedDistribution.modulateNegCLM t (dipolePacket lam tau hlam0 k))‖ =
      (tau k) ^ (-(1 / 3 : ℝ)) *
        ‖Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (tau k : ℂ)) - 1‖ := by
  rw [modulate_dipolePacket_eval lam tau hlam0 htau_pos htau_small hlocal t k,
    Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (htau_pos k).le _)]
  congr 1
  have hfac :
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((lam k + tau k : ℝ) : ℂ)) -
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (lam k : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (lam k : ℂ)) *
        (Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (tau k : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfac, norm_mul]
  have hunit : ‖Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (lam k : ℂ))‖ = 1 := by
    rw [show -2 * Real.pi * Complex.I * (t : ℂ) * (lam k : ℂ) =
        ((-2 * Real.pi * t * lam k : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hunit, one_mul]

private lemma dipole_series_bounds (lam tau : ℕ → ℝ) (hlam0 : ∀ k, 4 ≤ lam k)
    (htau_pos : ∀ k, 0 < tau k) (htau_small : ∀ k, tau k < 1 / (3 * lam k))
    (htau_step : ∀ k, tau (k + 1) ≤ tau k / 64)
    {u : 𝓢'(ℝ, ℂ)}
    (hlocal : ∀ (k : ℕ) (ψ : 𝓢(ℝ, ℂ)),
      tsupport (ψ : ℝ → ℂ) ⊆ Set.Ioo (lam k - 1 / (2 * lam k)) (lam k + 1 / (2 * lam k)) →
      u ψ = ((tau k) ^ (-(2 / 3 : ℝ)) : ℝ) • (ψ (lam k + tau k) - ψ (lam k)))
    (n : ℕ) :
    let t : ℝ := 1 / (2 * tau n)
    let f : ℕ → ℂ := fun k ↦
      u (TemperedDistribution.modulateNegCLM t (dipolePacket lam tau hlam0 k))
    Summable f ∧
      ‖f n‖ = 2 * (tau n) ^ (-(1 / 3 : ℝ)) ∧
      ‖∑ p ∈ Finset.range n, f p‖ < (2 / 3 : ℝ) * (tau n) ^ (-(1 / 3 : ℝ)) ∧
      ‖∑' j : ℕ, f (n + 1 + j)‖ < (2 / 3 : ℝ) * (tau n) ^ (-(1 / 3 : ℝ)) := by
  intro t f
  have ht_pos : 0 < t := div_pos zero_lt_one (mul_pos two_pos (htau_pos n))
  have hterm_norm : ∀ k : ℕ,
      ‖f k‖ = (tau k) ^ (-(1 / 3 : ℝ)) *
        ‖Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (tau k : ℂ)) - 1‖ :=
    norm_modulate_dipolePacket_eval lam tau hlam0 htau_pos htau_small hlocal t
  have hterm_le2 : ∀ k : ℕ, ‖f k‖ ≤ 2 * (tau k) ^ (-(1 / 3 : ℝ)) := by
    intro k
    rw [hterm_norm k, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (htau_pos k).le _)
    calc ‖Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (tau k : ℂ)) - 1‖
        ≤ ‖Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (tau k : ℂ))‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
      _ = 1 + 1 := by
          rw [show -2 * Real.pi * Complex.I * (t : ℂ) * (tau k : ℂ) =
              ((-2 * Real.pi * t * tau k : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, norm_one]
      _ = 2 := by norm_num
  have hterm_tail : ∀ j : ℕ,
      ‖f (n + 1 + j)‖ ≤ Real.pi * (tau n)⁻¹ * (tau (n + 1 + j)) ^ (2 / 3 : ℝ) := by
    intro j
    rw [hterm_norm (n + 1 + j)]
    have hosc :
        ‖Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (tau (n + 1 + j) : ℂ)) - 1‖ ≤
          Real.pi * (tau n)⁻¹ * tau (n + 1 + j) := by
      rw [show -2 * Real.pi * Complex.I * (t : ℂ) * (tau (n + 1 + j) : ℂ) =
          Complex.I * ((-2 * Real.pi * t * tau (n + 1 + j) : ℝ) : ℂ) by push_cast; ring]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_two,
        abs_of_pos Real.pi_pos, abs_of_pos ht_pos, abs_of_pos (htau_pos _)]
      dsimp only [t]
      have hne : tau n ≠ 0 := (htau_pos n).ne'
      field_simp
      linarith
    calc (tau (n + 1 + j)) ^ (-(1 / 3 : ℝ)) *
          ‖Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (tau (n + 1 + j) : ℂ)) - 1‖
        ≤ (tau (n + 1 + j)) ^ (-(1 / 3 : ℝ)) *
            (Real.pi * (tau n)⁻¹ * tau (n + 1 + j)) :=
          mul_le_mul_of_nonneg_left hosc (Real.rpow_nonneg (htau_pos _).le _)
      _ = Real.pi * (tau n)⁻¹ *
            ((tau (n + 1 + j)) ^ (-(1 / 3 : ℝ)) * (tau (n + 1 + j)) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = Real.pi * (tau n)⁻¹ * (tau (n + 1 + j)) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add (htau_pos _)]; norm_num
  obtain ⟨hsumm_two_thirds, htail_sum_lt⟩ := tsum_rpow_two_thirds_lt htau_pos htau_step n
  have hsumm_tail_f : Summable (fun j : ℕ ↦ ‖f (n + 1 + j)‖) :=
    (hsumm_two_thirds.mul_left (Real.pi * (tau n)⁻¹)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hterm_tail
  have hsumm_f : Summable f :=
    ((summable_nat_add_iff (n + 1)).mp (hsumm_tail_f.congr fun j ↦ by rw [add_comm])).of_norm
  refine ⟨hsumm_f, ?_, ?_, ?_⟩
  · rw [hterm_norm n]
    have harg : -2 * Real.pi * Complex.I * (t : ℂ) * (tau n : ℂ) = -(Real.pi * Complex.I) := by
      dsimp only [t]
      have hne : (tau n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (htau_pos n).ne'
      push_cast
      field_simp
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num [mul_comm]
  · calc ‖∑ p ∈ Finset.range n, f p‖
        ≤ ∑ p ∈ Finset.range n, ‖f p‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ Finset.range n, 2 * (tau p) ^ (-(1 / 3 : ℝ)) :=
          Finset.sum_le_sum fun p _ ↦ hterm_le2 p
      _ = 2 * ∑ p ∈ Finset.range n, (tau p) ^ (-(1 / 3 : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ < 2 * ((1 / 3 : ℝ) * (tau n) ^ (-(1 / 3 : ℝ))) :=
          mul_lt_mul_of_pos_left (sum_rpow_neg_one_third_lt htau_pos htau_step n) two_pos
      _ = (2 / 3 : ℝ) * (tau n) ^ (-(1 / 3 : ℝ)) := by ring
  · calc ‖∑' j : ℕ, f (n + 1 + j)‖
        ≤ ∑' j : ℕ, ‖f (n + 1 + j)‖ := norm_tsum_le_tsum_norm hsumm_tail_f
      _ ≤ ∑' j : ℕ, Real.pi * (tau n)⁻¹ * (tau (n + 1 + j)) ^ (2 / 3 : ℝ) :=
          hsumm_tail_f.tsum_le_tsum hterm_tail (hsumm_two_thirds.mul_left _)
      _ = Real.pi * (tau n)⁻¹ * ∑' j : ℕ, (tau (n + 1 + j)) ^ (2 / 3 : ℝ) := tsum_mul_left
      _ < Real.pi * (tau n)⁻¹ * ((2 / (3 * Real.pi)) * (tau n) ^ (2 / 3 : ℝ)) :=
          mul_lt_mul_of_pos_left htail_sum_lt (mul_pos Real.pi_pos (inv_pos.mpr (htau_pos n)))
      _ = (2 / 3 : ℝ) * ((tau n) ^ (-1 : ℝ) * (tau n) ^ (2 / 3 : ℝ)) := by
          rw [Real.rpow_neg_one]
          have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp
      _ = (2 / 3 : ℝ) * (tau n) ^ (-(1 / 3 : ℝ)) := by
          rw [← Real.rpow_add (htau_pos n)]; norm_num

private lemma dipole_conv_lower_bound (lam tau : ℕ → ℝ) (hlam0 : ∀ k, 4 ≤ lam k)
    (htau_pos : ∀ k, 0 < tau k) (htau_small : ∀ k, tau k < 1 / (3 * lam k))
    (htau_step : ∀ k, tau (k + 1) ≤ tau k / 64)
    {u : 𝓢'(ℝ, ℂ)}
    (hlocal : ∀ (k : ℕ) (ψ : 𝓢(ℝ, ℂ)),
      tsupport (ψ : ℝ → ℂ) ⊆ Set.Ioo (lam k - 1 / (2 * lam k)) (lam k + 1 / (2 * lam k)) →
      u ψ = ((tau k) ^ (-(2 / 3 : ℝ)) : ℝ) • (ψ (lam k + tau k) - ψ (lam k)))
    (ψ : 𝓢(ℝ, ℂ))
    (hψ_lim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, dipolePacket lam tau hlam0 k)
      atTop (𝓝 ψ))
    (n : ℕ) :
    (2 / 3 : ℝ) * (tau n) ^ (-(1 / 3 : ℝ)) ≤
      ‖TemperedDistribution.schwartzConv (𝓕 u) (𝓕 ψ) (1 / (2 * tau n))‖ := by
  set t : ℝ := 1 / (2 * tau n)
  let f : ℕ → ℂ := fun k ↦
    u (TemperedDistribution.modulateNegCLM t (dipolePacket lam tau hlam0 k))
  obtain ⟨hsumm_f, hfn, hhead_lt, htail_lt⟩ :=
    dipole_series_bounds lam tau hlam0 htau_pos htau_small htau_step hlocal n
  have hconv_eq :
      TemperedDistribution.schwartzConv (𝓕 u) (𝓕 ψ) t = ∑' k : ℕ, f k := by
    rw [TemperedDistribution.schwartzConv_fourier_eq, FourierPair.fourierInv_fourier_eq]
    have hcont : Continuous (fun φ : 𝓢(ℝ, ℂ) ↦ u (TemperedDistribution.modulateNegCLM t φ)) :=
      u.continuous.comp (TemperedDistribution.modulateNegCLM t).continuous
    have hlim1 :
        Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k) atTop
          (𝓝 (u (TemperedDistribution.modulateNegCLM t ψ))) := by
      have h1 := hcont.continuousAt.tendsto.comp hψ_lim
      refine h1.congr fun N ↦ ?_
      simp [f, map_sum]
    exact tendsto_nhds_unique hlim1 hsumm_f.tendsto_sum_tsum_nat
  rw [hconv_eq, ← hsumm_f.sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ]
  simp only [add_comm _ (n + 1)]
  have htri :
      ‖f n‖ ≤ ‖(∑ p ∈ Finset.range n, f p + f n) + ∑' j : ℕ, f (n + 1 + j)‖ +
        ‖∑ p ∈ Finset.range n, f p‖ + ‖∑' j : ℕ, f (n + 1 + j)‖ := by
    calc ‖f n‖
        = ‖((∑ p ∈ Finset.range n, f p + f n) + ∑' j : ℕ, f (n + 1 + j)) -
            ∑ p ∈ Finset.range n, f p - ∑' j : ℕ, f (n + 1 + j)‖ := by
          congr 1; abel
      _ ≤ ‖((∑ p ∈ Finset.range n, f p + f n) + ∑' j : ℕ, f (n + 1 + j)) -
            ∑ p ∈ Finset.range n, f p‖ + ‖∑' j : ℕ, f (n + 1 + j)‖ := norm_sub_le _ _
      _ ≤ ‖(∑ p ∈ Finset.range n, f p + f n) + ∑' j : ℕ, f (n + 1 + j)‖ +
            ‖∑ p ∈ Finset.range n, f p‖ + ‖∑' j : ℕ, f (n + 1 + j)‖ := by
          linarith [norm_sub_le ((∑ p ∈ Finset.range n, f p + f n) + ∑' j : ℕ, f (n + 1 + j))
            (∑ p ∈ Finset.range n, f p)]
  linarith

/-- **Lemma 2 (`\label{L2}`, lines 144–195)**: if `u : 𝓢'(ℝ, ℂ)` restricts on each interval
`(λ_n - 1/(2λ_n), λ_n + 1/(2λ_n))` to `τ_n^{-2/3}(δ_{λ_n + τ_n} - δ_{λ_n})` with `τ_n → 0`,
`λ_n → ∞`, and `log τ_n / log λ_n → -∞`, then there exists `φ : 𝓢(ℝ, ℂ)` such that
`t ↦ (𝓕 u * φ)(t)` is unbounded on `ℝ`. -/
theorem unbounded_fourier_conv_of_dipole_seq {lam tau : ℕ → ℝ}
    (htau_pos : ∀ n, 0 < tau n)
    (htau_tendsto : Tendsto tau atTop (𝓝 0))
    (hlam_tendsto : Tendsto lam atTop atTop)
    (hratio : Tendsto (fun n ↦ Real.log (tau n) / Real.log (lam n)) atTop atBot)
    {u : 𝓢'(ℝ, ℂ)}
    (hlocal : ∀ (n : ℕ) (ψ : 𝓢(ℝ, ℂ)),
      tsupport (ψ : ℝ → ℂ) ⊆ Set.Ioo (lam n - 1 / (2 * lam n)) (lam n + 1 / (2 * lam n)) →
      u ψ = ((tau n) ^ (-(2 / 3 : ℝ)) : ℝ) • (ψ (lam n + tau n) - ψ (lam n))) :
    ∃ φ : 𝓢(ℝ, ℂ),
      ¬ BddAbove (Set.range fun t : ℝ ↦ ‖TemperedDistribution.schwartzConv (𝓕 u) φ t‖) := by
  obtain ⟨m, hm_mono, hlam0, hlam_step, htau_small, htau_step⟩ :=
    exists_thinned_dipole_seq htau_pos htau_tendsto hlam_tendsto hratio
  let lam' : ℕ → ℝ := fun k ↦ lam (m k)
  let tau' : ℕ → ℝ := fun k ↦ tau (m k)
  have htau'_pos : ∀ k, 0 < tau' k := fun k ↦ htau_pos (m k)
  have hratio' : Tendsto (fun k ↦ Real.log (tau' k) / Real.log (lam' k)) atTop atBot :=
    hratio.comp hm_mono.tendsto_atTop
  have hlocal' : ∀ (k : ℕ) (ψ : 𝓢(ℝ, ℂ)),
      tsupport (ψ : ℝ → ℂ) ⊆ Set.Ioo (lam' k - 1 / (2 * lam' k)) (lam' k + 1 / (2 * lam' k)) →
      u ψ = ((tau' k) ^ (-(2 / 3 : ℝ)) : ℝ) • (ψ (lam' k + tau' k) - ψ (lam' k)) :=
    fun k ψ hsupp ↦ hlocal (m k) ψ hsupp
  let ψ : 𝓢(ℝ, ℂ) := dipoleTestFunction lam' tau' hlam0 hlam_step htau'_pos htau_step hratio'
  refine ⟨𝓕 ψ, ?_⟩
  have hlower := dipole_conv_lower_bound lam' tau' hlam0 htau'_pos htau_small htau_step
    hlocal' ψ (tendsto_partial_sum_dipoleTestFunction lam' tau' hlam0 hlam_step htau'_pos
      htau_step hratio')
  rintro ⟨B, hB⟩
  have hlim_inf : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) * (tau' n) ^ (-(1 / 3 : ℝ))) atTop atTop := by
    have htau'_0 : Tendsto tau' atTop (𝓝 0) := htau_tendsto.comp hm_mono.tendsto_atTop
    have hinv : Tendsto (fun n : ℕ ↦ (tau' n)⁻¹) atTop atTop :=
      Filter.Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htau'_0
          (Filter.Eventually.of_forall htau'_pos))
    have hrpow_inf : Tendsto (fun n : ℕ ↦ (tau' n) ^ (-(1 / 3 : ℝ))) atTop atTop := by
      have heq : (fun n : ℕ ↦ (tau' n) ^ (-(1 / 3 : ℝ))) =
          fun n : ℕ ↦ ((tau' n)⁻¹) ^ (1 / 3 : ℝ) := by
        ext n; rw [Real.inv_rpow (htau'_pos n).le, Real.rpow_neg (htau'_pos n).le]
      rw [heq]
      exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hinv
    exact hrpow_inf.const_mul_atTop (by norm_num : (0 : ℝ) < 2 / 3)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim_inf.eventually_gt_atTop B)
  have hleB : ‖TemperedDistribution.schwartzConv (𝓕 u) (𝓕 ψ) (1 / (2 * tau' N))‖ ≤ B :=
    hB ⟨1 / (2 * tau' N), rfl⟩
  linarith [hlower N, hN N le_rfl]

end

end

end Papers.arxiv_2401_01121
