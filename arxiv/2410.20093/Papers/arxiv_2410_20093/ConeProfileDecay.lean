module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Existence of a
   solution to the scattering problem for the ultrahyperbolic equation", arXiv:2410.20093 (v1),
   https://arxiv.org/abs/2410.20093. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2410_20093.AuxiliaryDecay
public import Papers.arxiv_2410_20093.AuxiliaryLemmas
public import Papers.arxiv_2410_20093.ConeProfileSmoothness
public import Papers.arxiv_2410_20093.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Radial and Spherical Decay Bounds for the Reconstructed Cone Profile

Quantitative rapid-decay estimates for mixed radial and spherical derivatives
`‖∂_r^k ∂_{ζ, σ}^α A(ζ, σ, r)‖ ≤ C_{ℓ, k, α} r^{N/2 - k - 2 + ε} (1 + r)^{-ℓ}` on `r > 0`
for the cone profile `A = coneProfileOfScattering f` associated with admissible scattering data
`f` in Maxim N. Demchenko, *Existence of a solution to the scattering problem for the
ultrahyperbolic equation*, `arXiv:2410.20093v1` (under standard Lean axioms).

## Main declarations

* `Papers.«arxiv-2410.20093».norm_iteratedDeriv_twoSpherePartialDeriv_coneProfileOfScattering_le`:
  multi-index radial and angular derivative estimates
  `‖∂_r^k ∂_{ζ, σ}^α A(ζ, σ, r)‖ ≤ C_{ℓ, k, α} r^{N/2 - k - 2 + ε} (1 + r)^{-ℓ}` on `r > 0`.

## Source correspondence

Section 2 of `main.tex` (`arXiv:2410.20093v1`):
* Section 2, equations `(\ref{U-cond-pointwise})` and `(\ref{Af})` (lines 315–326):
  `norm_iteratedDeriv_twoSpherePartialDeriv_coneProfileOfScattering_le`.
-/

public section

open Asymptotics Filter LineDeriv MeasureTheory Metric Set Topology
open scoped FourierTransform NNReal Real

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕊[" d "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

namespace Papers.arxiv_2410_20093

private lemma V_eps_high_order_explicit_decay (ℓ k : ℕ) {ε C_unif : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hC0 : 0 ≤ C_unif) :
    ∃ D ≥ 0, ∀ (g : ℝ → ℂ),
      ContDiff ℝ ∞ g → Tendsto g atTop (𝓝 0) → Tendsto g atBot (𝓝 0) →
      (∀ m : ℕ, 1 ≤ m → m ≤ ℓ + k + 2 → ∀ p : ℝ,
        ‖iteratedDeriv m g p‖ ≤ C_unif / (1 + |p|) ^ ((m : ℝ) + ε)) →
      ∀ r : ℝ, 0 < r →
        ‖iteratedDeriv k (regularInvFourier g) r‖ ≤
          D / (r ^ ((k : ℝ) + 1 - ε) * (1 + r) ^ (ℓ : ℝ)) := by
  suffices h_glob : ∀ (k ℓ : ℕ) (C_u : ℝ), 0 ≤ C_u → ∃ D ≥ 0, ∀ (g : ℝ → ℂ),
      ContDiff ℝ ∞ g → Tendsto g atTop (𝓝 0) → Tendsto g atBot (𝓝 0) →
      (∀ m : ℕ, 1 ≤ m → m ≤ ℓ + k + 2 → ∀ p : ℝ,
        ‖iteratedDeriv m g p‖ ≤ C_u / (1 + |p|) ^ ((m : ℝ) + ε)) →
      ∀ r : ℝ, r ≠ 0 →
        ‖iteratedDeriv k (regularInvFourier g) r‖ ≤ D / |r| ^ ((ℓ : ℝ) + (k : ℝ) + 1 - ε) by
    obtain ⟨D0, hD0_nn, hD0⟩ := h_glob k 0 C_unif hC0
    obtain ⟨Dℓ, hDℓ_nn, hDℓ⟩ := h_glob k ℓ C_unif hC0
    let D : ℝ := 2 ^ ℓ * max D0 Dℓ
    refine ⟨D, mul_nonneg (by positivity) (le_max_of_le_left hD0_nn),
      fun g hg_sm hg_top hg_bot hg_deriv r hr ↦ ?_⟩
    have hr0 : r ≠ 0 := hr.ne'
    have h_abs : |r| = r := abs_of_pos hr
    by_cases h1 : r ≤ 1
    · have hbd := hD0 g hg_sm hg_top hg_bot
        (fun m hm1 hm2 ↦ hg_deriv m hm1 (hm2.trans (by omega))) r hr0
      rw [Nat.cast_zero, zero_add, h_abs] at hbd
      have h1r : (1 + r) ^ (ℓ : ℝ) ≤ 2 ^ ℓ := by
        rw [← Real.rpow_natCast 2 ℓ]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (Nat.cast_nonneg _)
      refine hbd.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc D0 * (r ^ ((k : ℝ) + 1 - ε) * (1 + r) ^ (ℓ : ℝ))
          ≤ max D0 Dℓ * (r ^ ((k : ℝ) + 1 - ε) * 2 ^ ℓ) :=
            mul_le_mul (le_max_left _ _)
              (mul_le_mul_of_nonneg_left h1r (Real.rpow_nonneg hr.le _))
              (by positivity) (le_max_of_le_left hD0_nn)
        _ = D * r ^ ((k : ℝ) + 1 - ε) := by dsimp only [D]; ring
    · have hr1 : 1 < r := not_le.mp h1
      have hbd := hDℓ g hg_sm hg_top hg_bot hg_deriv r hr0
      rw [h_abs] at hbd
      have h1r_le : (1 + r) ^ (ℓ : ℝ) ≤ (2 * r) ^ (ℓ : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (Nat.cast_nonneg _)
      rw [Real.mul_rpow (by norm_num) hr.le, Real.rpow_natCast 2 ℓ] at h1r_le
      refine hbd.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc Dℓ * (r ^ ((k : ℝ) + 1 - ε) * (1 + r) ^ (ℓ : ℝ))
          ≤ max D0 Dℓ * (r ^ ((k : ℝ) + 1 - ε) * (2 ^ ℓ * r ^ (ℓ : ℝ))) :=
            mul_le_mul (le_max_right _ _)
              (mul_le_mul_of_nonneg_left h1r_le (Real.rpow_nonneg hr.le _))
              (by positivity) (le_max_of_le_right hDℓ_nn)
        _ = D * (r ^ ((k : ℝ) + 1 - ε) * r ^ (ℓ : ℝ)) := by dsimp only [D]; ring
        _ = D * r ^ ((ℓ : ℝ) + (k : ℝ) + 1 - ε) := by
            rw [← Real.rpow_add hr]; congr 2; ring
  intro k; induction k with
  | zero =>
    intro ℓ C_u hCu
    refine ⟨auxConst2 ε * C_u, mul_nonneg (auxConst2_nonneg hε₀ hε₁) hCu,
      fun g hg_sm hg_top hg_bot hg_deriv r hr ↦ ?_⟩
    have hrpos : 0 < |r| := abs_pos.mpr hr
    have hCℓ1 : ∀ p : ℝ, ‖deriv (iteratedDeriv ℓ g) p‖ ≤ C_u / (1 + |p|) ^ (1 + ε) := fun p ↦ by
      rw [← iteratedDeriv_succ]
      exact (hg_deriv (ℓ + 1) (Nat.succ_pos ℓ) (by omega) p).trans
        (div_le_div_of_nonneg_left hCu (by positivity)
          (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p])
            (by push_cast; linarith)))
    have hℓ_tb : Tendsto (iteratedDeriv ℓ g) atTop (𝓝 0) ∧
        Tendsto (iteratedDeriv ℓ g) atBot (𝓝 0) := by
      cases ℓ with
      | zero => simpa [iteratedDeriv_zero] using ⟨hg_top, hg_bot⟩
      | succ ℓ' =>
        exact tendsto_of_rpow_decay hε₀ fun p ↦
          (hg_deriv (ℓ' + 1) (Nat.succ_pos ℓ') (by omega) p).trans
            (div_le_div_of_nonneg_left hCu (by positivity)
              (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p])
                (by push_cast; linarith)))
    have hsm_ℓ : ContDiff ℝ 1 (iteratedDeriv ℓ g) :=
      (contDiff_iteratedDeriv_of_infty ℓ hg_sm).of_le (by simp)
    let L_const : ℝ≥0 := ⟨C_u, hCu⟩
    have h_lip : LipschitzWith L_const (iteratedDeriv ℓ g) :=
      lipschitzWith_of_nnNorm_deriv_le (hsm_ℓ.differentiable one_ne_zero) fun p ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hCℓ1 p).trans (div_le_self hCu
          (Real.one_le_rpow (by linarith [abs_nonneg p]) (by linarith)))
    obtain ⟨_, _, hb⟩ := lemma_V_eps_quant hε₀ hε₁ ⟨_, h_lip⟩ hℓ_tb.1 hℓ_tb.2 hCℓ1
    have h_eq : ∀ j : ℕ, j ≤ ℓ →
        regularInvFourier (iteratedDeriv j g) r =
          (-Complex.I * (r : ℂ)) ^ j * regularInvFourier g r := by
      intro j hj; induction j with
      | zero => simp [iteratedDeriv_zero]
      | succ j ih_j =>
        have hstep := regularInvFourier_deriv_eq (C1 := C_u) (C2 := C_u) hε₀
          ((contDiff_iteratedDeriv_of_infty j hg_sm).of_le (by simp))
          (fun p ↦ by
            rw [← iteratedDeriv_succ]
            exact (hg_deriv (j + 1) (Nat.succ_pos j) (by omega) p).trans
              (div_le_div_of_nonneg_left hCu (by positivity)
                (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p])
                  (by
                    have hj_le : (1 : ℝ) + ε ≤ (j : ℝ) + 1 + ε := by
                      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
                      linarith
                    convert hj_le using 1; push_cast; ring))))
          (fun p ↦ by
            rw [show iteratedDeriv 2 (iteratedDeriv j g) p =
                iteratedDeriv (j + 2) g p by
              simp only [iteratedDeriv_succ, iteratedDeriv_zero]]
            exact (hg_deriv (j + 2) (by omega) (by omega : j + 2 ≤ ℓ + 0 + 2) p).trans
              (div_le_div_of_nonneg_left hCu (by positivity)
                (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p])
                  (show (2 : ℝ) + ε ≤ ((j + 2 : ℕ) : ℝ) + ε by
                    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
                    push_cast; linarith))))
          r hr
        rw [iteratedDeriv_succ, hstep, ih_j (by omega), pow_succ']; ring
    have hpow_norm : ‖(-Complex.I * (r : ℂ)) ^ ℓ * regularInvFourier g r‖ =
        |r| ^ ℓ * ‖regularInvFourier g r‖ := by
      rw [norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    have hbd := hb r hr
    rw [max_eq_left hCu] at hbd
    rw [h_eq ℓ le_rfl, hpow_norm] at hbd
    have hdiv := (le_div_iff₀' (pow_pos hrpos ℓ)).mpr hbd
    rw [iteratedDeriv_zero]
    refine hdiv.trans_eq ?_
    rw [div_div, ← Real.rpow_natCast |r| ℓ, ← Real.rpow_add hrpos]
    congr 2; ring
  | succ m ih =>
    intro ℓ C_u hCu
    let Cg_u : ℝ := ((ℓ + m + 4 : ℕ) : ℝ) * C_u
    obtain ⟨Dg, hDg_nn, hbg⟩ := ih ℓ Cg_u (mul_nonneg (Nat.cast_nonneg _) hCu)
    obtain ⟨Df, hDf_nn, hbf⟩ := ih ℓ C_u hCu
    refine ⟨Dg + (m : ℝ) * Df, add_nonneg hDg_nn (mul_nonneg (Nat.cast_nonneg m) hDf_nn),
      fun g hg_sm hg_top hg_bot hg_deriv r hr ↦ ?_⟩
    have hrpos : 0 < |r| := abs_pos.mpr hr
    have hV_cd : ContDiffOn ℝ (m + 1 : ℕ) (regularInvFourier g) ({0}ᶜ) := by
      have hK_le : ∀ j : ℕ, 1 ≤ j → j ≤ m + 2 → ∀ p : ℝ,
          ‖iteratedDeriv j g p‖ ≤ C_u / (1 + |p|) ^ ((j : ℝ) + ε) :=
        fun j hj1 hj2 ↦ hg_deriv j hj1 (hj2.trans (by omega))
      simpa using (lemma_V_eps_high_order_quant (Nat.succ_pos (m + 1)) hε₀ hε₁
        (hg_sm.of_le (mod_cast le_top)) hg_top hg_bot hK_le).2.1
    let h_g : ℝ → ℂ := deriv (fun q : ℝ ↦ (q : ℂ) * g q)
    have h_eq : ∀ p : ℝ, h_g p = g p + (p : ℂ) * deriv g p := fun p ↦ by
      dsimp only [h_g]
      have hd : HasDerivAt (fun q : ℝ ↦ (q : ℂ) * g q)
          ((1 : ℂ) * g p + (p : ℂ) * deriv g p) p :=
        (Complex.ofRealCLM.hasDerivAt (x := p)).mul
          (hg_sm.differentiable (by simp) p).hasDerivAt
      rw [hd.deriv]; ring
    have hg_smooth : ContDiff ℝ ∞ h_g := by
      have h1 : ContDiff ℝ ∞ (fun q : ℝ ↦ (q : ℂ) * g q) :=
        Complex.ofRealCLM.contDiff.mul hg_sm
      simpa [h_g, iteratedDeriv_one] using contDiff_iteratedDeriv_of_infty 1 h1
    have hpdf_b : ∀ p : ℝ, ‖(p : ℂ) * deriv g p‖ ≤ C_u / (1 + |p|) ^ ε := fun p ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← iteratedDeriv_one]
      have h1p : 0 < 1 + |p| := by positivity
      have hb1 := mul_le_mul_of_nonneg_left (hg_deriv 1 le_rfl (by omega) p) (abs_nonneg p)
      have hC1m : |p| * (C_u / (1 + |p|) ^ (((1 : ℕ) : ℝ) + ε)) ≤
          (1 + |p|) * (C_u / (1 + |p|) ^ (((1 : ℕ) : ℝ) + ε)) :=
        mul_le_mul (by linarith [abs_nonneg p]) le_rfl (div_nonneg hCu (by positivity))
          (by positivity)
      refine (hb1.trans hC1m).trans_eq ?_
      rw [Nat.cast_one, add_comm (1 : ℝ) ε, Real.rpow_add h1p, Real.rpow_one]
      field_simp [h1p.ne']
    obtain ⟨hpdf_top, hpdf_bot⟩ := tendsto_of_rpow_decay hε₀ hpdf_b
    have h_top : Tendsto h_g atTop (𝓝 0) := by rw [funext h_eq]; simpa using hg_top.add hpdf_top
    have h_bot : Tendsto h_g atBot (𝓝 0) := by rw [funext h_eq]; simpa using hg_bot.add hpdf_bot
    have h_deriv : ∀ j : ℕ, 1 ≤ j → j ≤ ℓ + m + 2 → ∀ p : ℝ,
        ‖iteratedDeriv j h_g p‖ ≤ Cg_u / (1 + |p|) ^ ((j : ℝ) + ε) := fun j hj1 hj2 p ↦ by
      have hev_d : deriv (fun s : ℝ ↦ (s : ℂ) * g s) =ᶠ[𝓝 p]
          fun s : ℝ ↦ (s : ℂ) * deriv g s + g s := by
        filter_upwards with y
        have hd : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * g s)
            ((1 : ℂ) * g y + (y : ℂ) * deriv g y) y :=
          (Complex.ofRealCLM.hasDerivAt (x := y)).mul
            (hg_sm.differentiable (by simp) y).hasDerivAt
        rw [hd.deriv]; ring
      have hev_id_df : ∀ (j' : ℕ) (q : ℝ), iteratedDeriv j' (fun s : ℝ ↦ (s : ℂ) * deriv g s) q =
          (q : ℂ) * iteratedDeriv (j' + 1) g q + (j' : ℂ) * iteratedDeriv j' g q := by
        intro j'; induction j' with
        | zero => intro q; simp [iteratedDeriv_one]
        | succ j' ih_j =>
          intro q
          have hev_j : iteratedDeriv j' (fun s : ℝ ↦ (s : ℂ) * deriv g s) =ᶠ[𝓝 q]
              fun y : ℝ ↦ (y : ℂ) * iteratedDeriv (j' + 1) g y +
                (j' : ℂ) * iteratedDeriv j' g y := by
            filter_upwards with y; exact ih_j y
          have hd1 : DifferentiableAt ℝ (iteratedDeriv (j' + 1) g) q :=
            (contDiff_iteratedDeriv_of_infty (j' + 1) hg_sm).differentiable (by simp) q
          have hd0 : DifferentiableAt ℝ (iteratedDeriv j' g) q :=
            (contDiff_iteratedDeriv_of_infty j' hg_sm).differentiable (by simp) q
          have hd_prod : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * iteratedDeriv (j' + 1) g y)
              ((1 : ℂ) * iteratedDeriv (j' + 1) g q +
                (q : ℂ) * deriv (iteratedDeriv (j' + 1) g) q) q :=
            (Complex.ofRealCLM.hasDerivAt (x := q)).mul hd1.hasDerivAt
          have hd_rhs : HasDerivAt
              (fun y : ℝ ↦ (y : ℂ) * iteratedDeriv (j' + 1) g y +
                (j' : ℂ) * iteratedDeriv j' g y)
              ((1 : ℂ) * iteratedDeriv (j' + 1) g q +
                (q : ℂ) * deriv (iteratedDeriv (j' + 1) g) q +
                (j' : ℂ) * deriv (iteratedDeriv j' g) q) q :=
            hd_prod.add (hd0.hasDerivAt.const_mul (j' : ℂ))
          rw [iteratedDeriv_succ, hev_j.deriv_eq, hd_rhs.deriv,
            ← iteratedDeriv_succ, ← iteratedDeriv_succ]
          push_cast; ring
      have hc_id_df : ContDiffAt ℝ j (fun s : ℝ ↦ (s : ℂ) * deriv g s) p :=
        ((Complex.ofRealCLM.contDiff.mul
          (show ContDiff ℝ ∞ (deriv g) from by
            rw [show deriv g = iteratedDeriv 1 g from (iteratedDeriv_one (f := g)).symm]
            exact contDiff_iteratedDeriv_of_infty 1 hg_sm)).of_le (by simp)).contDiffAt
      have hg_at : ContDiffAt ℝ j g p := (hg_sm.of_le (by simp)).contDiffAt
      rw [show h_g = deriv (fun s : ℝ ↦ (s : ℂ) * g s) from rfl, hev_d.iteratedDeriv_eq j,
        iteratedDeriv_fun_add hc_id_df hg_at, hev_id_df j p]
      have h1p : 0 < 1 + |p| := by positivity
      have ht1 : ‖(p : ℂ) * iteratedDeriv (j + 1) g p‖ ≤ C_u / (1 + |p|) ^ ((j : ℝ) + ε) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hbd := mul_le_mul_of_nonneg_left
          (hg_deriv (j + 1) (by omega) (by omega) p) (abs_nonneg p)
        have hstep : |p| * (C_u / (1 + |p|) ^ (((j + 1 : ℕ) : ℝ) + ε)) ≤
            (1 + |p|) * (C_u / (1 + |p|) ^ (((j + 1 : ℕ) : ℝ) + ε)) :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg p]) (div_nonneg hCu (by positivity))
        refine (hbd.trans hstep).trans_eq ?_
        rw [show (((j + 1 : ℕ) : ℝ) + ε) = ((j : ℝ) + ε) + 1 by push_cast; ring,
          Real.rpow_add h1p, Real.rpow_one]
        field_simp [h1p.ne']
      have ht2 : ‖((j : ℂ) + 1) * iteratedDeriv j g p‖ ≤
          ((j + 1 : ℕ) : ℝ) * C_u / (1 + |p|) ^ ((j : ℝ) + ε) := by
        rw [show ((j : ℂ) + 1) = ((j + 1 : ℕ) : ℂ) by push_cast; ring,
          norm_mul, Complex.norm_natCast, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hg_deriv j hj1 (by omega) p) (Nat.cast_nonneg _)
      calc ‖(p : ℂ) * iteratedDeriv (j + 1) g p + (j : ℂ) * iteratedDeriv j g p +
              iteratedDeriv j g p‖
          = ‖(p : ℂ) * iteratedDeriv (j + 1) g p +
              ((j : ℂ) + 1) * iteratedDeriv j g p‖ := by ring_nf
        _ ≤ ‖(p : ℂ) * iteratedDeriv (j + 1) g p‖ +
              ‖((j : ℂ) + 1) * iteratedDeriv j g p‖ := norm_add_le _ _
        _ ≤ C_u / (1 + |p|) ^ ((j : ℝ) + ε) +
              ((j + 1 : ℕ) : ℝ) * C_u / (1 + |p|) ^ ((j : ℝ) + ε) := add_le_add ht1 ht2
        _ = ((j + 2 : ℕ) : ℝ) * C_u / (1 + |p|) ^ ((j : ℝ) + ε) := by push_cast; ring
        _ ≤ Cg_u / (1 + |p|) ^ ((j : ℝ) + ε) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hCu) (by positivity)
            exact_mod_cast (by linarith : j + 2 ≤ ℓ + m + 4)
    have hW_eq : ∀ s : ℝ, s ≠ 0 →
        regularInvFourier h_g s = -(s : ℂ) * deriv (regularInvFourier g) s := fun s hs ↦ by
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
      have hV_eq2 : ∀ t : ℝ, t ≠ 0 →
          regularInvFourier g t = -((t : ℂ)⁻¹ ^ 2) * invFourierLine (iteratedDeriv 2 g) t :=
        fun t ht ↦ by
          have h_d1 := regularInvFourier_deriv_eq (C1 := C_u) (C2 := C_u) hε₀
            (hg_sm.of_le (by simp))
            (fun p ↦ by simpa [iteratedDeriv_one] using hg_deriv 1 le_rfl (by omega) p)
            (fun p ↦ hg_deriv 2 (by omega) (by omega) p) t ht
          rw [regularInvFourier_of_ne_zero (deriv g) ht,
            regularInvFourier_of_ne_zero g ht, show deriv (deriv g) = iteratedDeriv 2 g from by
              ext p; rw [iteratedDeriv_succ, iteratedDeriv_one]] at h_d1
          have hinv_f1 : invFourierLine (deriv g) t =
              (Complex.I / (t : ℂ)) * invFourierLine (iteratedDeriv 2 g) t := by
            have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
            apply mul_left_cancel₀ (div_ne_zero Complex.I_ne_zero htC)
            rw [h_d1]; field_simp [htC]; rw [Complex.I_sq]; ring
          rw [regularInvFourier_of_ne_zero g ht, hinv_f1]
          have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
          field_simp [htC]; rw [Complex.I_sq]; ring
      have hev_V : regularInvFourier g =ᶠ[𝓝 s]
          fun t : ℝ ↦ -((t : ℂ)⁻¹ ^ 2) * invFourierLine (iteratedDeriv 2 g) t := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hs] with t ht using hV_eq2 t ht
      have hd_f2 : HasDerivAt (invFourierLine (iteratedDeriv 2 g))
          (invFourierLine (fun p : ℝ ↦ Complex.I * (p : ℂ) * iteratedDeriv 2 g p) s) s := by
        have hb2 : ∀ p : ℝ, ‖iteratedDeriv 2 g p‖ ≤ C_u / (1 + |p|) ^ (2 + ε) := fun p ↦ by
          simpa using hg_deriv 2 (by omega) (by omega) p
        have hb1 : ∀ p : ℝ, ‖iteratedDeriv 2 g p‖ ≤ C_u / (1 + |p|) ^ (1 + ε) := fun p ↦
          (hb2 p).trans (div_le_div_of_nonneg_left hCu (by positivity)
            (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p]) (by linarith)))
        have hph_b : ∀ p : ℝ,
            ‖Complex.I * (p : ℂ) * iteratedDeriv 2 g p‖ ≤ C_u / (1 + |p|) ^ (1 + ε) := fun p ↦ by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1p : 0 < 1 + |p| := by positivity
          have h1 := mul_le_mul_of_nonneg_left (hb2 p) (abs_nonneg p)
          have h2 : |p| * (C_u / (1 + |p|) ^ (2 + ε)) ≤
              (1 + |p|) * (C_u / (1 + |p|) ^ (2 + ε)) :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg p]) (div_nonneg hCu (by positivity))
          refine (h1.trans h2).trans_eq ?_
          rw [show (2 + ε : ℝ) = (1 + ε) + 1 by ring, Real.rpow_add h1p, Real.rpow_one]
          field_simp [h1p.ne']
        have hf2_int : Integrable (iteratedDeriv 2 g) volume :=
          integrable_of_rpow_bound hε₀
            (hg_sm.continuous_iteratedDeriv 2 (by simp)).aestronglyMeasurable hb1
        have hpf2_int : Integrable (fun p : ℝ ↦ Complex.I * (p : ℂ) * iteratedDeriv 2 g p)
            volume :=
          integrable_of_rpow_bound hε₀
            ((Continuous.aestronglyMeasurable (by fun_prop)).mul
              (hg_sm.continuous_iteratedDeriv 2 (by simp)).aestronglyMeasurable) hph_b
        let F : ℝ → ℝ → ℂ := fun t p ↦
          Complex.exp (Complex.I * (p : ℂ) * (t : ℂ)) * iteratedDeriv 2 g p
        let F' : ℝ → ℝ → ℂ := fun t p ↦
          Complex.exp (Complex.I * (p : ℂ) * (t : ℂ)) * (Complex.I * (p : ℂ) * iteratedDeriv 2 g p)
        have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
          univ_mem
          (.of_forall fun t ↦ (integrable_cexp_mul_decay hf2_int t).1)
          (integrable_cexp_mul_decay hf2_int s) (integrable_cexp_mul_decay hpf2_int s).1
          (.of_forall fun p t _ ↦ by
            rw [norm_mul, show Complex.I * (p : ℂ) * (t : ℂ) = ((p * t : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul])
          hpf2_int.norm (.of_forall fun p t _ ↦ by
            have hd1 : HasDerivAt (fun u : ℝ ↦ Complex.I * (p : ℂ) * (u : ℂ))
                (Complex.I * (p : ℂ)) t := by
              simpa [mul_one] using
                (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (p : ℂ))
            exact (hd1.cexp.mul_const (iteratedDeriv 2 g p)).congr_deriv (by ring))).2
        have hmul := hd_int.const_mul (2 * Real.pi : ℂ)⁻¹
        rw [show (fun t : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, F t p) =
            invFourierLine (iteratedDeriv 2 g) from
          funext fun t ↦ (invFourierLine_def _ t).symm] at hmul
        exact hmul.congr_deriv (invFourierLine_def _ s).symm
      have hd_pow : HasDerivAt (fun t : ℝ ↦ -((t : ℂ)⁻¹ ^ 2)) (2 / (s : ℂ) ^ 3) s := by
        have hd_inv : HasDerivAt (fun t : ℝ ↦ (t : ℂ)⁻¹) (-((s : ℂ)⁻¹ ^ 2)) s := by
          have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) s :=
            Complex.ofRealCLM.hasDerivAt (x := s)
          refine (h1.inv hsC).congr_deriv ?_
          rw [neg_div, one_div, inv_pow]
        have hmul := (hd_inv.pow 2).neg
        refine hmul.congr_deriv ?_
        rw [Nat.cast_ofNat]; simp only [Nat.add_one_sub_one, pow_one]
        field_simp [hsC]
      have hdg_eq : deriv h_g = fun p : ℝ ↦ 2 * deriv g p + (p : ℂ) * iteratedDeriv 2 g p := by
        funext p
        have hev_d : deriv (fun q : ℝ ↦ (q : ℂ) * g q) =ᶠ[𝓝 p]
            fun q : ℝ ↦ (q : ℂ) * deriv g q + g q := by
          filter_upwards with y
          have hd : HasDerivAt (fun q : ℝ ↦ (q : ℂ) * g q)
              ((1 : ℂ) * g y + (y : ℂ) * deriv g y) y :=
            (Complex.ofRealCLM.hasDerivAt (x := y)).mul
              (hg_sm.differentiable (by simp) y).hasDerivAt
          rw [hd.deriv]; ring
        have hd_p : HasDerivAt (fun q : ℝ ↦ (q : ℂ) * deriv g q + g q)
            ((1 : ℂ) * deriv g p + (p : ℂ) * iteratedDeriv 2 g p + deriv g p) p := by
          have hd_df : HasDerivAt (deriv g) (iteratedDeriv 2 g p) p := by
            have h1 : DifferentiableAt ℝ (deriv g) p := by
              rw [← iteratedDeriv_one]
              exact hg_sm.differentiable_iteratedDeriv 1
                (by exact_mod_cast WithTop.coe_lt_top 1 : (1 : WithTop ℕ∞) < ∞) p
            simpa [iteratedDeriv_succ, iteratedDeriv_one] using h1.hasDerivAt
          exact ((Complex.ofRealCLM.hasDerivAt (x := p)).mul hd_df).add
            (hg_sm.differentiable (by simp) p).hasDerivAt
        rw [show h_g = deriv (fun q : ℝ ↦ (q : ℂ) * g q) from rfl, hev_d.deriv_eq, hd_p.deriv]
        ring
      have hf1_int : Integrable (deriv g) volume :=
        integrable_of_rpow_bound hε₀
          ((hg_sm.continuous_iteratedDeriv 1 (by simp)).congr
            (fun p ↦ by rw [iteratedDeriv_one])).aestronglyMeasurable
          fun p ↦ by simpa [iteratedDeriv_one] using hg_deriv 1 le_rfl (by omega) p
      have hpf2_int : Integrable (fun p : ℝ ↦ (p : ℂ) * iteratedDeriv 2 g p) volume :=
        integrable_of_rpow_bound hε₀
          (Complex.continuous_ofReal.aestronglyMeasurable.mul
            (hg_sm.continuous_iteratedDeriv 2 (by simp)).aestronglyMeasurable)
          fun p ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have h1p : 0 < 1 + |p| := by positivity
            have h1 := mul_le_mul_of_nonneg_left (hg_deriv 2 (by omega) (by omega) p) (abs_nonneg p)
            have h2 : |p| * (C_u / (1 + |p|) ^ ((2 : ℝ) + ε)) ≤
                (1 + |p|) * (C_u / (1 + |p|) ^ ((2 : ℝ) + ε)) :=
              mul_le_mul_of_nonneg_right (by linarith [abs_nonneg p])
                (div_nonneg hCu (by positivity))
            refine (h1.trans h2).trans_eq ?_
            rw [show ((2 : ℝ) + ε) = (1 + ε) + 1 by ring, Real.rpow_add h1p, Real.rpow_one]
            field_simp [h1p.ne']
      have hinv_f1 : invFourierLine (deriv g) s =
          (Complex.I / (s : ℂ)) * invFourierLine (iteratedDeriv 2 g) s := by
        have hv2 := (regularInvFourier_of_ne_zero g hs).symm.trans (hV_eq2 s hs)
        apply mul_left_cancel₀ (div_ne_zero Complex.I_ne_zero hsC)
        rw [hv2]; field_simp [hsC]; rw [Complex.I_sq]; ring
      have hmul_deriv : deriv
            (fun t : ℝ ↦ -((t : ℂ)⁻¹ ^ 2) * invFourierLine (iteratedDeriv 2 g) t) s =
          (2 / (s : ℂ) ^ 3) * invFourierLine (iteratedDeriv 2 g) s +
            (-((s : ℂ)⁻¹ ^ 2)) *
              invFourierLine (fun p : ℝ ↦ Complex.I * (p : ℂ) * iteratedDeriv 2 g p) s :=
        (hd_pow.mul hd_f2).deriv
      rw [regularInvFourier_of_ne_zero h_g hs, hdg_eq,
        invFourierLine_add_decay (hf1_int.const_mul 2) hpf2_int, invFourierLine_const_mul_decay 2,
        hinv_f1, hev_V.deriv_eq, hmul_deriv]
      have hI_pull : invFourierLine (fun p : ℝ ↦ Complex.I * (p : ℂ) * iteratedDeriv 2 g p) s =
          Complex.I * invFourierLine (fun p : ℝ ↦ (p : ℂ) * iteratedDeriv 2 g p) s := by
        simpa [mul_assoc] using
          invFourierLine_const_mul_decay Complex.I (fun p : ℝ ↦ (p : ℂ) * iteratedDeriv 2 g p) s
      rw [hI_pull]; field_simp [hsC]; ring_nf; rw [Complex.I_sq]; ring
    have hev_W : regularInvFourier h_g =ᶠ[𝓝 r]
        fun s : ℝ ↦ -((s : ℂ) * deriv (regularInvFourier g) s) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hr] with s hs; rw [hW_eq s hs, neg_mul]
    have hV_at : ContDiffAt ℝ (m + 1 : ℕ) (regularInvFourier g) r :=
      hV_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hr)
    have hW_m : iteratedDeriv m (regularInvFourier h_g) r =
        -((r : ℂ) * iteratedDeriv (m + 1) (regularInvFourier g) r +
          (m : ℂ) * iteratedDeriv m (regularInvFourier g) r) := by
      have hid_eq : iteratedDeriv m (fun s : ℝ ↦ (s : ℂ) * deriv (regularInvFourier g) s) r =
          (r : ℂ) * iteratedDeriv (m + 1) (regularInvFourier g) r +
            (m : ℂ) * iteratedDeriv m (regularInvFourier g) r := by
        suffices ∀ j : ℕ, j ≤ m → ∀ x : ℝ, ContDiffAt ℝ (j + 1 : ℕ) (regularInvFourier g) x →
            iteratedDeriv j (fun s : ℝ ↦ (s : ℂ) * deriv (regularInvFourier g) s) x =
              (x : ℂ) * iteratedDeriv (j + 1) (regularInvFourier g) x +
                (j : ℂ) * iteratedDeriv j (regularInvFourier g) x from
          this m le_rfl r hV_at
        intro j hj; induction j with
        | zero => intro x _; simp [iteratedDeriv_one]
        | succ j ih_j =>
          intro x hx
          have hev_j : iteratedDeriv j (fun s : ℝ ↦ (s : ℂ) * deriv (regularInvFourier g) s) =ᶠ[𝓝 x]
              fun y : ℝ ↦ (y : ℂ) * iteratedDeriv (j + 1) (regularInvFourier g) y +
                (j : ℂ) * iteratedDeriv j (regularInvFourier g) y := by
            filter_upwards [hx.eventually (by simp)] with y hy
            exact ih_j (Nat.le_of_succ_le hj) y (hy.of_le (by exact_mod_cast Nat.le_succ (j + 1)))
          have hCD_j1 : ContDiffAt ℝ 1 (iteratedDeriv (j + 1) (regularInvFourier g)) x := by
            rw [iteratedDeriv_eq_equiv_comp (𝕜 := ℝ)]
            exact (ContinuousMultilinearMap.piFieldEquiv ℝ
              (Fin (j + 1)) ℂ).symm.contDiff.contDiffAt.comp x
              (hx.iteratedFDeriv_right (by exact_mod_cast (by omega : 1 + (j + 1) ≤ j + 1 + 1)))
          have hCD_j0 : ContDiffAt ℝ 1 (iteratedDeriv j (regularInvFourier g)) x := by
            rw [iteratedDeriv_eq_equiv_comp (𝕜 := ℝ)]
            exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin j) ℂ).symm.contDiff.contDiffAt.comp
              x (hx.iteratedFDeriv_right (by exact_mod_cast (by omega : 1 + j ≤ j + 1 + 1)))
          have hd1 := hCD_j1.differentiableAt one_ne_zero
          have hd0 := hCD_j0.differentiableAt one_ne_zero
          have hd_prod : HasDerivAt
              (fun y : ℝ ↦ (y : ℂ) * iteratedDeriv (j + 1) (regularInvFourier g) y)
              ((1 : ℂ) * iteratedDeriv (j + 1) (regularInvFourier g) x +
                (x : ℂ) * deriv (iteratedDeriv (j + 1) (regularInvFourier g)) x) x :=
            (Complex.ofRealCLM.hasDerivAt (x := x)).mul hd1.hasDerivAt
          have hd_rhs : HasDerivAt
              (fun y : ℝ ↦ (y : ℂ) * iteratedDeriv (j + 1) (regularInvFourier g) y +
                (j : ℂ) * iteratedDeriv j (regularInvFourier g) y)
              ((1 : ℂ) * iteratedDeriv (j + 1) (regularInvFourier g) x +
                (x : ℂ) * deriv (iteratedDeriv (j + 1) (regularInvFourier g)) x +
                (j : ℂ) * deriv (iteratedDeriv j (regularInvFourier g)) x) x :=
            hd_prod.add (hd0.hasDerivAt.const_mul (j : ℂ))
          rw [iteratedDeriv_succ, hev_j.deriv_eq, hd_rhs.deriv,
            ← iteratedDeriv_succ, ← iteratedDeriv_succ]
          push_cast; ring
      rw [hev_W.iteratedDeriv_eq m, iteratedDeriv_fun_neg, hid_eq]
    have hmul_eq : (r : ℂ) * iteratedDeriv (m + 1) (regularInvFourier g) r =
        -iteratedDeriv m (regularInvFourier h_g) r -
          (m : ℂ) * iteratedDeriv m (regularInvFourier g) r := by linear_combination hW_m
    have hnorm_W := hbg h_g hg_smooth h_top h_bot h_deriv r hr
    have hnorm_Vm := hbf g hg_sm hg_top hg_bot
      (fun j hj1 hj2 ↦ hg_deriv j hj1 (hj2.trans (by omega))) r hr
    have hprod_le : |r| * ‖iteratedDeriv (m + 1) (regularInvFourier g) r‖ ≤
        (Dg + (m : ℝ) * Df) / |r| ^ ((ℓ : ℝ) + (m : ℝ) + 1 - ε) := by
      rw [show |r| * ‖iteratedDeriv (m + 1) (regularInvFourier g) r‖ =
        ‖(r : ℂ) * iteratedDeriv (m + 1) (regularInvFourier g) r‖ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs], hmul_eq]
      calc ‖-iteratedDeriv m (regularInvFourier h_g) r -
              (m : ℂ) * iteratedDeriv m (regularInvFourier g) r‖
          ≤ ‖iteratedDeriv m (regularInvFourier h_g) r‖ +
              (m : ℝ) * ‖iteratedDeriv m (regularInvFourier g) r‖ := by
            refine (norm_sub_le _ _).trans ?_; rw [norm_neg, norm_mul, Complex.norm_natCast]
        _ ≤ Dg / |r| ^ ((ℓ : ℝ) + (m : ℝ) + 1 - ε) +
              (m : ℝ) * (Df / |r| ^ ((ℓ : ℝ) + (m : ℝ) + 1 - ε)) :=
            add_le_add hnorm_W (mul_le_mul_of_nonneg_left hnorm_Vm (Nat.cast_nonneg m))
        _ = (Dg + (m : ℝ) * Df) / |r| ^ ((ℓ : ℝ) + (m : ℝ) + 1 - ε) := by ring
    have hdiv := (le_div_iff₀' hrpos).mpr hprod_le
    refine hdiv.trans_eq ?_
    rw [div_div, show |r| ^ ((ℓ : ℝ) + (m : ℝ) + 1 - ε) * |r| =
        |r| ^ ((ℓ : ℝ) + ((m + 1 : ℕ) : ℝ) + 1 - ε) by
      calc |r| ^ ((ℓ : ℝ) + (m : ℝ) + 1 - ε) * |r|
          = |r| ^ ((ℓ : ℝ) + (m : ℝ) + 1 - ε) * |r| ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = |r| ^ ((ℓ : ℝ) + ((m + 1 : ℕ) : ℝ) + 1 - ε) := by
            rw [← Real.rpow_add hrpos]; congr 1; push_cast; ring]

/-- Multi-index radial and angular derivative estimates for `coneProfileOfScattering f`
(Demchenko 2024, eqs. `(\ref{U-cond-pointwise})` and `(\ref{Af})`):
`‖∂_r^k ∂_{ζ, σ}^α A(ζ, σ, r)‖ ≤ C_{ℓ, k, α} r^{N/2 - k - 2 + ε} (1 + r)^{-ℓ}` for `r > 0`. -/
theorem norm_iteratedDeriv_twoSpherePartialDeriv_coneProfileOfScattering_le {d n : ℕ} {ε : ℝ}
    {f : 𝕊[d] → 𝕊[n] → ℝ → ℂ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hf : IsAdmissibleScatteringData ε f)
    (ℓ k : ℕ) (α : (Fin d → ℕ) × (Fin n → ℕ)) :
    ∃ C : ℝ, ∀ (ζ : 𝕊[d]) (σ : 𝕊[n]) {r : ℝ}, 0 < r →
      ‖iteratedDeriv k (fun t : ℝ ↦
        twoSpherePartialDeriv α (fun ζ' σ' ↦ coneProfileOfScattering f ζ' σ' t) ζ σ) r‖ ≤
        C * r ^ (((d + n : ℝ) / 2) - (k : ℝ) - 2 + ε) * (1 + r) ^ (-(ℓ : ℝ)) := by
  let a : ℝ := ((d + n : ℝ) / 2) - 1
  let c₀ : ℂ := (((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ))
  have hc₀_nn : 0 ≤ ‖c₀‖ := norm_nonneg _
  have hC_ex : ∀ j : ℕ, ∃ B : ℝ, 1 ≤ j → ∀ (θ' : 𝕊[d]) (ω' : 𝕊[n]) (p : ℝ),
      ‖iteratedDeriv j (fun q : ℝ ↦ twoSpherePartialDeriv α (fun ζ σ ↦ f ζ σ q) θ' ω') p‖ ≤
        B / (1 + |p|) ^ ((j : ℝ) + ε) := fun j ↦
    if hj : 1 ≤ j then
      let ⟨B, hB⟩ := ((isAdmissibleScatteringData_iff _ _).mp hf).2.2 j hj α
      ⟨B, fun _ ↦ hB⟩
    else ⟨0, fun h ↦ absurd h hj⟩
  choose C_fn hC_fn using hC_ex
  let N_max : ℕ := ℓ + k + 2
  let C_u : ℝ := ∑ i ∈ Finset.range (N_max + 1), max (C_fn i) 0
  have hCu_nn : 0 ≤ C_u := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  choose D_fn hD_nn hD_bd using fun j : Fin (k + 1) ↦
    V_eps_high_order_explicit_decay ℓ j.1 hε₀ hε₁ hCu_nn
  let D_max : ℝ := ∑ j : Fin (k + 1), D_fn j
  have hDmax_nn : 0 ≤ D_max := Finset.sum_nonneg fun j _ ↦ hD_nn j
  let B_pow : ℕ → ℝ := fun i ↦ ∏ m ∈ Finset.range i, |a - (m : ℝ)|
  let C : ℝ := ‖c₀‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B_pow i * D_max
  refine ⟨C, fun ζ σ r hr ↦ ?_⟩
  let g : ℝ → ℂ := fun p ↦ twoSpherePartialDeriv α (fun ζ' σ' ↦ f ζ' σ' p) ζ σ
  have hsl := isAdmissibleScatteringData_slice hf α ζ σ
  have hg_deriv : ∀ m : ℕ, 1 ≤ m → m ≤ ℓ + k + 2 → ∀ p : ℝ,
      ‖iteratedDeriv m g p‖ ≤ C_u / (1 + |p|) ^ ((m : ℝ) + ε) := by
    intro m hm1 hm2 p
    have hm_le : m ≤ N_max := hm2
    refine (hC_fn m hm1 ζ σ p).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact (le_max_left (C_fn m) 0).trans
      (Finset.single_le_sum (fun i _ ↦ le_max_right (C_fn i) 0)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le)))
  have h_pd_cmul : ∀ {t : ℝ} (ht : 0 < t) (c : ℂ),
      twoSpherePartialDeriv α (fun ζ' σ' ↦
          c * regularInvFourier (fun p ↦ f ζ' σ' p) t) ζ σ =
        c * twoSpherePartialDeriv α (fun ζ' σ' ↦
          regularInvFourier (fun p ↦ f ζ' σ' p) t) ζ σ := by
    intro t ht c
    let V : Set (𝔼[d] × 𝔼[n]) := ({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ
    have hV_open : IsOpen V := isOpen_compl_singleton.prod isOpen_compl_singleton
    have h_reg_cd : ContDiffOn ℝ ∞ (fun z : 𝔼[d] × 𝔼[n] ↦
        regularInvFourier (fun p ↦ twoSphereParamExt f (z, p)) t) V :=
      (regularInvFourier_param_contDiffOn hε₀ hf).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun z hz ↦ ⟨hz, ht⟩
    have hθ_ne : (ζ : 𝔼[d]) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp ζ.2]; exact one_ne_zero)
    have hω_ne : (σ : 𝔼[n]) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp σ.2]; exact one_ne_zero)
    have hθωV : ((ζ : 𝔼[d]), (σ : 𝔼[n])) ∈ V := ⟨hθ_ne, hω_ne⟩
    have h_homog : twoSphereHomogExt (fun ζ' σ' ↦ c * regularInvFourier (fun p ↦ f ζ' σ' p) t) =
        fun z ↦ c * twoSphereHomogExt (fun ζ' σ' ↦ regularInvFourier (fun p ↦ f ζ' σ' p) t) z := by
      funext ⟨x, y⟩; by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
        simp [twoSphereHomogExt_def, hx, hy]
    have h_homog_cd : ContDiffOn ℝ ∞
        (twoSphereHomogExt (fun ζ' σ' ↦ regularInvFourier (fun p ↦ f ζ' σ' p) t)) V := by
      refine h_reg_cd.congr fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_
      rw [twoSphereHomogExt_of_ne_zero _ hx hy]
      congr 1; funext p; rw [twoSphereParamExt_def, twoSphereHomogExt_of_ne_zero _ hx hy]
    have h_fold_cmul : ∀ (ds' : List (𝔼[d] × 𝔼[n])) (H : 𝔼[d] × 𝔼[n] → ℂ),
        ContDiffOn ℝ ∞ H V → ∀ z ∈ V,
        ds'.foldr (fun v G w ↦ lineDeriv ℝ G w v) (fun w ↦ c * H w) z =
          c * ds'.foldr (fun v G w ↦ lineDeriv ℝ G w v) H z := by
      intro ds'; induction ds' with
      | nil => intro H _ z _; simp
      | cons v ds' ih =>
        intro H hH z hz
        have h_iter_cd : ContDiffOn ℝ ∞ (ds'.foldr (fun u G w ↦ lineDeriv ℝ G w u) H) V := by
          clear ih; induction ds' with
          | nil => exact hH
          | cons u ds'' ih'' =>
            exact ((ih''.fderiv_of_isOpen hV_open le_rfl).clm_apply contDiffOn_const).congr
              fun w hw ↦ ((ih''.differentiableOn (by simp)).differentiableAt
                (hV_open.mem_nhds hw)).lineDeriv_eq_fderiv
        have hev : (fun w ↦ ds'.foldr (fun u G w' ↦ lineDeriv ℝ G w' u) (fun w' ↦ c * H w') w) =ᶠ[
            𝓝 z]
            fun w ↦ c * ds'.foldr (fun u G w' ↦ lineDeriv ℝ G w' u) H w :=
          Filter.eventuallyEq_of_mem (hV_open.mem_nhds hz) fun w hw ↦ ih H hH w hw
        dsimp only [List.foldr_cons]
        rw [hev.lineDeriv_eq]
        have hd := (h_iter_cd.differentiableOn (by simp)).differentiableAt (hV_open.mem_nhds hz)
        rw [((hd.hasFDerivAt.const_mul c).hasLineDerivAt v).lineDeriv,
          smul_apply, smul_eq_mul, ← hd.lineDeriv_eq_fderiv]
    rw [twoSpherePartialDeriv_eq_foldr, h_homog,
      h_fold_cmul (twoSphereDirList α) _ h_homog_cd _ hθωV, ← twoSpherePartialDeriv_eq_foldr]
  have hev_fun : (fun t : ℝ ↦ twoSpherePartialDeriv α (fun ζ' σ' ↦
        coneProfileOfScattering f ζ' σ' t) ζ σ) =ᶠ[𝓝 r]
      fun t : ℝ ↦ c₀ * (((t ^ a : ℝ) : ℂ) * regularInvFourier g t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
    rw [show (fun ζ' σ' ↦ coneProfileOfScattering f ζ' σ' t) =
        fun ζ' σ' ↦ (c₀ * ((t ^ a : ℝ) : ℂ)) * regularInvFourier (fun p ↦ f ζ' σ' p) t from
      funext fun ζ' ↦ funext fun σ' ↦ by simp only [coneProfileOfScattering_def, c₀, a],
      h_pd_cmul ht (c₀ * ((t ^ a : ℝ) : ℂ)),
      regularInvFourier_partialDeriv_swap hε₀ hε₁ hf α ζ σ ht]
    ring
  rw [hev_fun.iteratedDeriv_eq k]
  have hr_pow_cd : ContDiffAt ℝ k (fun t : ℝ ↦ ((t ^ a : ℝ) : ℂ)) r := by
    have h1 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t ^ a) r :=
      (contDiffOn_id.rpow_const_of_ne (fun _ h ↦ h)).contDiffAt (isOpen_ne.mem_nhds hr.ne')
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp r (h1.of_le (mod_cast le_top))
  have hV_cd : ContDiffAt ℝ k (regularInvFourier g) r := by
    have hK_le : ∀ m : ℕ, 1 ≤ m → m ≤ k + 1 → ∀ p : ℝ,
        ‖iteratedDeriv m g p‖ ≤ C_u / (1 + |p|) ^ ((m : ℝ) + ε) :=
      fun m hm1 hm2 ↦ hg_deriv m hm1 (hm2.trans (by omega))
    have hq := (lemma_V_eps_high_order_quant (Nat.succ_pos k) hε₀ hε₁
      (hsl.1.of_le (mod_cast le_top)) hsl.2.1 hsl.2.2.1 hK_le).2.1
    exact (hq.contDiffAt (isOpen_compl_singleton.mem_nhds hr.ne')).of_le (by simp)
  change ‖iteratedDeriv k (c₀ • ((fun t : ℝ ↦ ((t ^ a : ℝ) : ℂ)) * regularInvFourier g)) r‖ ≤ _
  rw [iteratedDeriv_const_smul_field, norm_smul, iteratedDeriv_mul hr_pow_cd hV_cd]
  have hr_pow_deriv : ∀ i : ℕ, ‖iteratedDeriv i (fun t : ℝ ↦ ((t ^ a : ℝ) : ℂ)) r‖ ≤
      B_pow i * r ^ (a - (i : ℝ)) := by
    intro i
    have h_it : ∀ (j : ℕ) {t : ℝ}, 0 < t →
        iteratedDeriv j (fun s : ℝ ↦ s ^ a) t =
          (∏ m ∈ Finset.range j, (a - (m : ℝ))) * t ^ (a - (j : ℝ)) := by
      intro j; induction j with
      | zero => intro t _; simp [iteratedDeriv_zero]
      | succ j ih_j =>
        intro t ht
        have hev : iteratedDeriv j (fun s : ℝ ↦ s ^ a) =ᶠ[𝓝 t]
            fun s : ℝ ↦ (∏ m ∈ Finset.range j, (a - (m : ℝ))) * s ^ (a - (j : ℝ)) := by
          filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using ih_j hs
        have hd : HasDerivAt (fun s : ℝ ↦ (∏ m ∈ Finset.range j, (a - (m : ℝ))) * s ^ (a - (j : ℝ)))
            ((∏ m ∈ Finset.range j, (a - (m : ℝ))) * ((a - (j : ℝ)) * t ^ (a - (j : ℝ) - 1))) t :=
          (((hasDerivAt_id t).rpow_const (Or.inl ht.ne')).const_mul _).congr_deriv (by simp)
        rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv, Finset.prod_range_succ]
        rw [show a - (j : ℝ) - 1 = a - ((j + 1 : ℕ) : ℝ) by push_cast; ring]; ring
    have hreal : ∀ (j : ℕ) {t : ℝ}, 0 < t →
        iteratedDeriv j (fun s : ℝ ↦ ((s ^ a : ℝ) : ℂ)) t =
          ((iteratedDeriv j (fun s : ℝ ↦ s ^ a) t : ℝ) : ℂ) := by
      intro j; induction j with
      | zero => intro t _; simp [iteratedDeriv_zero]
      | succ j ih_j =>
        intro t ht
        have hev : iteratedDeriv j (fun s : ℝ ↦ ((s ^ a : ℝ) : ℂ)) =ᶠ[𝓝 t]
            fun s : ℝ ↦ ((iteratedDeriv j (fun u : ℝ ↦ u ^ a) s : ℝ) : ℂ) := by
          filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using ih_j hs
        have hd : DifferentiableAt ℝ (iteratedDeriv j (fun u : ℝ ↦ u ^ a)) t := by
          have hev_r : iteratedDeriv j (fun u : ℝ ↦ u ^ a) =ᶠ[𝓝 t]
              fun s : ℝ ↦ (∏ m ∈ Finset.range j, (a - (m : ℝ))) * s ^ (a - (j : ℝ)) := by
            filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using h_it j hs
          exact hev_r.differentiableAt_iff.mpr
            (((hasDerivAt_id t).rpow_const (Or.inl ht.ne')).const_mul _).differentiableAt
        have hc_d : HasDerivAt (fun s : ℝ ↦ ((iteratedDeriv j (fun u : ℝ ↦ u ^ a) s : ℝ) : ℂ))
            ((deriv (iteratedDeriv j (fun u : ℝ ↦ u ^ a)) t : ℝ) : ℂ) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ ((iteratedDeriv j (fun u : ℝ ↦ u ^ a) s : ℝ) : ℂ))
              (deriv (iteratedDeriv j (fun u : ℝ ↦ u ^ a)) t • Complex.ofRealCLM 1) t :=
            (Complex.ofRealCLM.hasDerivAt (x := iteratedDeriv j (fun u : ℝ ↦ u ^ a) t)).scomp t
              hd.hasDerivAt
          simpa [Complex.real_smul] using h1
        rw [iteratedDeriv_succ, hev.deriv_eq, hc_d.deriv, iteratedDeriv_succ]
    rw [hreal i hr, Complex.norm_real, Real.norm_eq_abs, h_it i hr, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hr.le _)]
    have hprod_abs : |∏ m ∈ Finset.range i, (a - (m : ℝ))| = B_pow i := by
      dsimp only [B_pow]
      induction i with
      | zero => simp
      | succ i' ih_p => rw [Finset.prod_range_succ, Finset.prod_range_succ, abs_mul, ih_p]
    rw [hprod_abs]
  dsimp only [C]; rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc₀_nn
  calc ‖∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) *
          iteratedDeriv i (fun t : ℝ ↦ ((t ^ a : ℝ) : ℂ)) r *
          iteratedDeriv (k - i) (regularInvFourier g) r‖
      ≤ ∑ i ∈ Finset.range (k + 1), ‖(k.choose i : ℂ) *
          iteratedDeriv i (fun t : ℝ ↦ ((t ^ a : ℝ) : ℂ)) r *
          iteratedDeriv (k - i) (regularInvFourier g) r‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (B_pow i * r ^ (a - (i : ℝ))) *
          (D_max / (r ^ (((k - i : ℕ) : ℝ) + 1 - ε) * (1 + r) ^ (ℓ : ℝ))) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        let jf : Fin (k + 1) := ⟨k - i, Nat.lt_succ_of_le (Nat.sub_le k i)⟩
        have hVj := hD_bd jf g hsl.1 hsl.2.1 hsl.2.2.1
          (fun m hm1 hm2 ↦ hg_deriv m hm1 (hm2.trans (by omega))) r hr
        have hDj : D_fn jf ≤ D_max :=
          Finset.single_le_sum (fun j _ ↦ hD_nn j) (Finset.mem_univ jf)
        have hV_le := hVj.trans (div_le_div_of_nonneg_right hDj (by positivity))
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        gcongr
        exact hr_pow_deriv i
    _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B_pow i * D_max) *
          r ^ (((d + n : ℝ) / 2) - (k : ℝ) - 2 + ε) * (1 + r) ^ (-(ℓ : ℝ)) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Real.rpow_neg (by positivity : 0 ≤ 1 + r), div_eq_mul_inv, mul_inv]
        have hr_exp : r ^ (a - (i : ℝ)) * (r ^ (((k - i : ℕ) : ℝ) + 1 - ε))⁻¹ =
            r ^ (((d + n : ℝ) / 2) - (k : ℝ) - 2 + ε) := by
          rw [← Real.rpow_neg hr.le, ← Real.rpow_add hr]
          congr 1; dsimp only [a]
          have hki : ((k - i : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) := by
            exact_mod_cast (Nat.cast_sub hik : ((k - i : ℕ) : ℝ) = (k : ℝ) - (i : ℝ))
          rw [hki]; ring
        calc (k.choose i : ℝ) * (B_pow i * r ^ (a - (i : ℝ))) *
                (D_max * ((r ^ (((k - i : ℕ) : ℝ) + 1 - ε))⁻¹ * ((1 + r) ^ (ℓ : ℝ))⁻¹))
            = (k.choose i : ℝ) * B_pow i * D_max *
                (r ^ (a - (i : ℝ)) * (r ^ (((k - i : ℕ) : ℝ) + 1 - ε))⁻¹) *
                ((1 + r) ^ (ℓ : ℝ))⁻¹ := by ring
          _ = (k.choose i : ℝ) * B_pow i * D_max *
                r ^ (((d + n : ℝ) / 2) - (k : ℝ) - 2 + ε) * ((1 + r) ^ (ℓ : ℝ))⁻¹ := by
              rw [hr_exp]
    _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B_pow i * D_max) *
          (r ^ (((d + n : ℝ) / 2) - (k : ℝ) - 2 + ε) * (1 + r) ^ (-(ℓ : ℝ))) := by ring

end Papers.arxiv_2410_20093
