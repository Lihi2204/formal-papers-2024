module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Locke, Dmitry E. Pelinovsky, "On
   smooth and peaked traveling waves in a local model for shallow water waves",
   arXiv:2406.06722, https://arxiv.org/abs/2406.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06722.EnergeticStability

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Orbital Stability and Spectral Stability of Smooth Periodic Waves (Theorem 2 & Remark 6)

Formalizes Theorem 2 (`\label{theorem-2,constraints-linear,lin-stability}`, lines 332–348, proof
lines 856–912) and Remark 6 (`spec-stab-KdV`, lines 359–367) of Spencer Locke and Dmitry E.
Pelinovsky, *On smooth and peaked traveling waves in a local model for shallow water waves*
(`arXiv:2406.06722`).

## Main declarations
- `theorem_2_linear_orbital_stability`: existence and uniqueness of global solutions
  $\hat{\eta} \in C^0(\mathbb{R}, H^1_{\mathrm{per}}(\mathbb{T}))$ to `lin-model` in the
  constrained subspace `SobolevConstrainedSpace`, existence and uniqueness of the $C^1$ phase
  modulation $a(t)$ fixing $w(t) = \hat{\eta}(t) - a(t)\eta' \perp \eta'$, and uniform linear
  orbital stability estimates $\|w(t)\|_{H^1} \le C\|\hat{\eta}_0\|_{H^1}$ and
  $|a'(t)| \le C\|\hat{\eta}_0\|_{H^1}$ (`lin-stability`, eq. 345).
- `weakSlOp`, `weakSlOp_inclusion`, `slEnergyPairing_eq_fourierPairing_weakSlOp`: weak
  Sobolev realization $\mathcal{L}_{\mathrm{weak}} : H^1_{\mathrm{per}}(\mathbb{T}) \to
  H^{-1}_{\mathrm{per}}(\mathbb{T})$ extending $\mathcal{L}_{\mathrm{sob}}$ via Green's identity.
- `remark_6_spectral_stability`: every nonzero complex eigenvalue $\lambda_0 \in \mathbb{C}
  \setminus \{0\}$ of $\Pi_0 \partial_u^{-1} \Pi_0 \mathcal{L}$ (both on $H^2$ and weakly
  $H^1 \to H^{-1}$) satisfies the constraints in `SobolevConstrainedSpace` (`spec-stab-KdV`,
  eq. 364) and $\mathrm{Re}(\lambda_0) = 0$, together with the polynomial-in-$t$ growth bound on
  `linWaveGroup` implied by Theorem 2.

## Source correspondence
- `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`):
  - `theorem-2` (lines 332–348, proof lines 856–912), `lin-stability` (eq. 345):
    `theorem_2_linear_orbital_stability`.
  - Remark 6 (lines 359–367), `spec-stab-KdV` (eq. 364): `remark_6_spectral_stability`,
    `weakSlOp`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2406_06722

open Set Filter MeasureTheory intervalIntegral TauCeti TauCeti.Semigroups
open scoped Topology InnerProductSpace

local instance instFactTwoPiPosOrb : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Fourier Pairing Helpers for $\eta'$ and the Zero-Mean Antiderivative -/

private lemma fourierPairing_etaDeriv_self {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    fourierPairing
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc)))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc))) =
      (l2InnerPer (deriv (smoothWave c)) (deriv (smoothWave c)) : ℂ) := by
  have hr : IsRealValued
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc)) :=
    isRealValued_inclusion _ (isRealValued_sobolevEtaDeriv hc)
  have him : (fourierPairing
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc)))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc)))).im = 0 :=
    fourierPairing_isRealValued (isRealValued_inclusion _ hr) (isRealValued_inclusion _ hr)
  have hre : (fourierPairing
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc)))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc)))).re =
      l2InnerPer (deriv (smoothWave c)) (deriv (smoothWave c)) := by
    rw [re_fourierPairing_eq_l2InnerPer hr hr, realProfile_sobolevEtaDeriv]
  exact Complex.ext hre him

private lemma fourierPairing_conj_symm (a b : CircleSobolev 0 ℂ) :
    fourierPairing a (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) b) =
      starRingEnd ℂ
        (fourierPairing b (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) a)) := by
  rw [fourierPairing_def, fourierPairing_def, map_mul,
    show starRingEnd ℂ (2 * Real.pi : ℂ) = (2 * Real.pi : ℂ) from by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.conj_ofReal]]
  have hs := summable_fourierPairing_zero b
    (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) a)
  have hconj : starRingEnd ℂ (∑' n : ℤ, b.coeff n *
      starRingEnd ℂ ((CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) a).coeff n)) =
      ∑' n : ℤ, starRingEnd ℂ (b.coeff n *
        starRingEnd ℂ ((CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) a).coeff n)) :=
    (Complex.conjCLE.toContinuousLinearMap.hasSum hs.hasSum).tsum_eq.symm
  rw [hconj]
  congr 1
  refine tsum_congr fun n ↦ ?_
  simp only [CircleSobolev.coeff_inclusion, map_mul, starRingEnd_self_apply]
  ring

private lemma invDerivZeroMean_sobolevEtaDeriv {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    let hprops := smoothWave_sl_coeff_props hc
    let η₀₂ : CircleSobolev 2 ℂ :=
      projZeroMean (sobolevOfSmoothPeriodic₂ (smoothWave c) hprops.1 hprops.2.2.1)
    CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
      (invDerivZeroMean (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc)))) =
      CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) η₀₂ := by
  intro hprops η₀₂
  have hd_eq : CircleSobolev.derivative (2 * Real.pi) (show (1 : ℝ) + 1 ≤ 2 by norm_num)
      (sobolevOfSmoothPeriodic₂ (smoothWave c) hprops.1 hprops.2.2.1) =
      CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc) := by
    rw [(sobolevOfSmoothPeriodic₂_props (smoothWave c) hprops.1 hprops.2.2.1).2,
      sobolevEtaDeriv_def, (sobolevOfSmoothPeriodic₂_props _ _ _).1]
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  rw [CircleSobolev.coeff_inclusion, coeff_invDerivZeroMean, CircleSobolev.coeff_inclusion,
    ← hd_eq, CircleSobolev.coeff_derivative, CircleSobolev.coeff_inclusion]
  dsimp only [η₀₂]
  rw [coeff_projZeroMean, smul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have hin : (Complex.I * (n : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    simp only [hn, ↓reduceIte]
    have hfac : (Complex.I * (n : ℂ))⁻¹ *
        (2 * Real.pi * Complex.I * (n : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      push_cast; field_simp [hpi, hin]
    rw [← mul_assoc, hfac, one_mul]

private lemma slSobolevOp_re_pairing_mod_eq {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (v : CircleSobolev 2 ℂ) :
    let hprops := smoothWave_sl_coeff_props hc
    let η₀₂ : CircleSobolev 2 ℂ :=
      projZeroMean (sobolevOfSmoothPeriodic₂ (smoothWave c) hprops.1 hprops.2.2.1)
    let η'₁ : CircleSobolev 1 ℂ :=
      CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc)
    (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (-(CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
          (invDerivZeroMean (slSobolevOp hc v)))))).re =
      (fourierPairing (slSobolevOp hc η₀₂)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) v))).re := by
  intro hprops η₀₂ η'₁
  have h1 : fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (-(CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
          (invDerivZeroMean (slSobolevOp hc v))))) =
      -(fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ (0 : ℝ) + 1)
            (invDerivZeroMean (slSobolevOp hc v))))) := by
    rw [map_neg,
      show -CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
            (invDerivZeroMean (slSobolevOp hc v))) =
        (-1 : ℂ) • CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
            (invDerivZeroMean (slSobolevOp hc v))) by
        rw [neg_one_smul],
      fourierPairing_csmul_right]
    simp only [map_neg, map_one, neg_mul, one_mul]
    congr 2
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    simp [CircleSobolev.coeff_inclusion]
  rw [h1, Complex.neg_re, fourierPairing_conj_symm, Complex.conj_re]
  have hinc2 : CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁) =
      CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) η'₁ :=
    CircleSobolev.inclusion_inclusion _ _ _
  have hskew := invDerivZeroMean_fourierPairing_skew (slSobolevOp hc v)
    (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁)
  have hinc3 : CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁) =
      CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) η'₁ := hinc2
  have hskew_re : (fourierPairing
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ (0 : ℝ) + 1)
        (invDerivZeroMean (slSobolevOp hc v)))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁))).re =
      -(fourierPairing (slSobolevOp hc v)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ (0 : ℝ) + 1)
          (invDerivZeroMean (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁)))).re := by
    rw [hskew, Complex.neg_re]
  rw [hskew_re, neg_neg]
  have hinv_eta : CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ (0 : ℝ) + 1)
      (invDerivZeroMean (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁)) =
      CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2) η₀₂ := by
    have h0 := invDerivZeroMean_sobolevEtaDeriv hc
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    have hn := congrArg (fun x : CircleSobolev 1 ℂ ↦ x.coeff n) h0
    simpa [η'₁, η₀₂, CircleSobolev.coeff_inclusion] using hn
  rw [hinv_eta, fourierPairing_slSobolevOp_symm hc v η₀₂, Complex.conj_re]
  congr 1
  simp only [fourierPairing_def, CircleSobolev.coeff_inclusion]

/-! ### Theorem 2: Linear Orbital Stability of Smooth Periodic Waves -/

/-- **Theorem 2** (`\label{theorem-2,constraints-linear,lin-stability}`, lines 332–348, proof
lines 856–912): linear orbital stability of smooth single-lobe periodic waves.
For every $c \in (1, c_*)$ there exists $C > 0$ such that for all real-valued initial data
$\hat{\eta}_0 \in H^1_{\mathrm{per}}(\mathbb{T}) \cap \mathcal{X}_c$, there exist a unique global
solution $\hat{\eta} \in C^0(\mathbb{R}, H^1_{\mathrm{per}}(\mathbb{T}))$ of `lin-model`
(preserving real-valuedness and `SobolevConstrainedSpace`) and a unique $a \in C^1(\mathbb{R},
\mathbb{R})$ satisfying the orthogonality decomposition $\langle \eta', \hat{\eta}(t) -
a(t)\eta'\rangle = 0$ and the uniform bounds
$\|\hat{\eta}(t) - a(t)\eta'\|_{H^1} \le C\|\hat{\eta}_0\|_{H^1}$ and
$|a'(t)| \le C\|\hat{\eta}_0\|_{H^1}$ for all $t \in \mathbb{R}$. -/
theorem theorem_2_linear_orbital_stability {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    ∃ C > 0, ∀ u₀ : CircleSobolev 1 ℂ, IsRealValued u₀ → SobolevConstrainedSpace hc u₀ →
      ∃! u : ℝ → CircleSobolev 1 ℂ, IsLinearizedWaveSolution hc u₀ u ∧
        (∀ t : ℝ, IsRealValued (u t) ∧ SobolevConstrainedSpace hc (u t)) ∧
        ∃! a : ℝ → ℝ, ContDiff ℝ 1 a ∧
          (∀ t : ℝ,
            fourierPairing
              (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
                (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc)))
              (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
                (u t - a t •
                  CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc))) =
              0) ∧
          (∀ t : ℝ,
            ‖u t - a t •
                CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc)‖ ≤
              C * ‖u₀‖ ∧
            |deriv a t| ≤ C * ‖u₀‖) := by
  set η'₁ : CircleSobolev 1 ℂ :=
    CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc)
  have hη'_real : IsRealValued η'₁ :=
    isRealValued_inclusion _ (isRealValued_sobolevEtaDeriv hc)
  set norm_η' : ℝ := l2InnerPer (deriv (smoothWave c)) (deriv (smoothWave c))
  have hnorm_η'_pos : 0 < norm_η' := (deriv_smoothWave_props hc).2.2.2.2.1
  have h2c_pos : 0 < 2 * c := by linarith [hc.1]
  have hden_pos : 0 < 2 * c * norm_η' := mul_pos h2c_pos hnorm_η'_pos
  obtain ⟨α, hα, hcoerc⟩ := (remark_7_energetic_stability hc).2
  obtain ⟨M, hM, hquad_le⟩ := slSobolevQuadForm_le hc
  set hprops := smoothWave_sl_coeff_props hc
  set η₀₂ : CircleSobolev 2 ℂ :=
    projZeroMean (sobolevOfSmoothPeriodic₂ (smoothWave c) hprops.1 hprops.2.2.1)
  set g₀ : CircleSobolev 0 ℂ := slSobolevOp hc η₀₂
  let ℓ : CircleSobolev 1 ℂ →L[ℝ] ℝ :=
    { toFun := fun v ↦
        (fourierPairing g₀
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v)).re / (2 * c * norm_η')
      map_add' := fun v₁ v₂ ↦ by
        simp only [map_add, fourierPairing_add_right, Complex.add_re, add_div]
      map_smul' := fun r v ↦ by
        simp only [ContinuousLinearMap.map_smul_of_tower, fourierPairing_smul_right,
          Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul, mul_div_assoc]
      cont := by
        have h1 : (fun v : CircleSobolev 1 ℂ ↦
            (fourierPairing g₀
              (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v)).re /
                (2 * c * norm_η')) =
            fun v ↦ ((2 * Real.pi) * (inner ℂ
              (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) v) g₀).re) /
                (2 * c * norm_η') :=
          funext fun v ↦ by rw [fourierPairing_re_eq_inner g₀ v]
        rw [h1]
        exact (continuous_const.mul (Complex.continuous_re.comp
          ((CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)).continuous.inner
            continuous_const))).div_const _ }
  have hℓ_eta : ℓ η'₁ = 0 := by
    change (fourierPairing g₀
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) η'₁)).re / (2 * c * norm_η') = 0
    have hinc : CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) η'₁ =
        CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2) (sobolevEtaDeriv hc) := by
      simp [η'₁, CircleSobolev.inclusion_inclusion]
    rw [hinc]
    dsimp [g₀]
    rw [fourierPairing_slSobolevOp_symm hc η₀₂ (sobolevEtaDeriv hc),
      slSobolevOp_sobolevEtaDeriv hc, fourierPairing_zero_left, map_zero, Complex.zero_re,
      zero_div]
  set C₁ : ℝ := Real.sqrt (M / α)
  have hC₁_pos : 0 < C₁ := Real.sqrt_pos.mpr (div_pos hM hα)
  set C : ℝ := max C₁ (‖ℓ‖ * C₁) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun u₀ hu₀_real hu₀_con ↦ ?_⟩
  obtain ⟨u, hu_sol, hu_uniq⟩ := existsUnique_linearizedWaveSolution hc u₀
  have hu_prop : ∀ t : ℝ, IsRealValued (u t) ∧ SobolevConstrainedSpace hc (u t) := by
    intro t
    have hu_grp : u = fun s ↦ (linWaveGroup hc s ⟨u₀⟩).toSobolev :=
      (hu_uniq _ (linWaveGroup_solution hc u₀)).symm
    refine ⟨?_, (remark_5_linear_constraints_preserved hc).2.1 u₀ u hu_sol hu₀_con t⟩
    rw [hu_grp]
    exact linWaveGroup_preserves_isRealValued hc hu₀_real t
  let a : ℝ → ℝ := fun t ↦
    (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (u t))).re / norm_η'
  have ha_orth : ∀ (b : ℝ → ℝ) (t : ℝ),
      fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (u t - b t • η'₁)) = 0 ↔
        b t = a t := fun b t ↦ by
    have hsplit : fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (u t - b t • η'₁)) =
        fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (u t)) -
        ((b t * norm_η' : ℝ) : ℂ) := by
      rw [map_sub, sub_eq_add_neg, fourierPairing_add_right,
        show -CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (b t • η'₁) =
          (-b t) • CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) η'₁ by
          rw [ContinuousLinearMap.map_smul_of_tower, neg_smul],
        fourierPairing_smul_right, fourierPairing_etaDeriv_self hc]
      push_cast; ring
    have him : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (u t))).im = 0 :=
      fourierPairing_isRealValued (isRealValued_inclusion _ hη'_real)
        (isRealValued_inclusion _ (hu_prop t).1)
    rw [hsplit, sub_eq_zero]
    constructor
    · intro heq
      have hre := congrArg Complex.re heq
      simp only [Complex.ofReal_re] at hre
      dsimp [a]
      exact (eq_div_iff hnorm_η'_pos.ne').mpr hre.symm
    · intro hb
      rw [hb]
      dsimp [a]
      rw [div_mul_cancel₀ _ hnorm_η'_pos.ne']
      exact Complex.ext rfl him
  have ha_int : ∀ t : ℝ, a t = a 0 + ∫ s in (0 : ℝ)..t, ℓ (u s) := fun t ↦ by
    obtain ⟨hu_cont, hu_0, hint⟩ := (isLinearizedWaveSolution_iff hc u₀ u).mp hu_sol
    obtain ⟨w_int, hw_inc, hw_eq⟩ := hint t
    have hpair_lhs : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          ((2 * c) • (u t - u₀)))).re =
        (2 * c * norm_η') * (a t - a 0) := by
      rw [ContinuousLinearMap.map_smul_of_tower, fourierPairing_smul_right, Complex.re_ofReal_mul,
        map_sub, sub_eq_add_neg, fourierPairing_add_right,
        show -CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) u₀ =
          (-1 : ℝ) • CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) u₀ by
          rw [neg_one_smul],
        fourierPairing_smul_right, Complex.add_re, Complex.re_ofReal_mul]
      dsimp [a]
      rw [← hu_0]
      field_simp [hnorm_η'_pos.ne']
      ring
    have hpair_rhs : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          (-(CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
            (invDerivZeroMean (slSobolevOp hc w_int)))))).re =
        (2 * c * norm_η') * ℓ (∫ s in (0 : ℝ)..t, u s) := by
      have hre_eq := slSobolevOp_re_pairing_mod_eq hc w_int
      dsimp only at hre_eq
      change _ = (2 * c * norm_η') *
        ((fourierPairing g₀
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
            (∫ s in (0 : ℝ)..t, u s))).re / (2 * c * norm_η'))
      rw [mul_div_cancel₀ _ hden_pos.ne', ← hw_inc]
      exact hre_eq
    have hdiff : (2 * c * norm_η') * (a t - a 0) =
        (2 * c * norm_η') * ℓ (∫ s in (0 : ℝ)..t, u s) := by
      rw [← hpair_lhs, hw_eq, hpair_rhs]
    have hsub : a t - a 0 = ℓ (∫ s in (0 : ℝ)..t, u s) := mul_left_cancel₀ hden_pos.ne' hdiff
    have hcomm : ℓ (∫ s in (0 : ℝ)..t, u s) = ∫ s in (0 : ℝ)..t, ℓ (u s) :=
      (ℓ.intervalIntegral_comp_comm (hu_cont.intervalIntegrable 0 t)).symm
    linarith
  have ha_deriv : ∀ t : ℝ, HasDerivAt a (ℓ (u t)) t := fun t ↦ by
    obtain ⟨hu_cont, _, _⟩ := (isLinearizedWaveSolution_iff hc u₀ u).mp hu_sol
    have hcont_l : Continuous fun s : ℝ ↦ ℓ (u s) := ℓ.continuous.comp hu_cont
    have hfun : a = fun τ ↦ a 0 + ∫ s in (0 : ℝ)..τ, ℓ (u s) := funext ha_int
    rw [hfun]
    have hint_d := intervalIntegral.integral_hasDerivAt_right (hcont_l.intervalIntegrable 0 t)
      (hcont_l.stronglyMeasurableAtFilter _ _) hcont_l.continuousAt
    exact ((hasDerivAt_const t (a 0)).add hint_d).congr_deriv (zero_add _)
  have ha_c1 : ContDiff ℝ 1 a := by
    obtain ⟨hu_cont, _, _⟩ := (isLinearizedWaveSolution_iff hc u₀ u).mp hu_sol
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (ha_deriv t).differentiableAt, ?_⟩
    have hder_eq : deriv a = fun t ↦ ℓ (u t) := funext fun t ↦ (ha_deriv t).deriv
    rw [hder_eq]
    exact ℓ.continuous.comp hu_cont
  have hw_bound : ∀ t : ℝ, ‖u t - a t • η'₁‖ ≤ C * ‖u₀‖ ∧ |deriv a t| ≤ C * ‖u₀‖ := fun t ↦ by
    set w := u t - a t • η'₁
    have hw_real : IsRealValued w :=
      isRealValued_sub (hu_prop t).1 (isRealValued_real_smul _ hη'_real)
    have hw_con : SobolevConstrainedSpace hc w :=
      sobolevConstrainedSpace_sub hc (hu_prop t).2
        (sobolevConstrainedSpace_real_smul hc _ (sobolevConstrainedSpace_sobolevEtaDeriv hc))
    have hw_od : fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) w) = 0 :=
      (ha_orth a t).mpr rfl
    have hcoerc_w := hcoerc w hw_real hw_con hw_od
    have hq_shift : slSobolevQuadForm hc w = slSobolevQuadForm hc (u t) := by
      dsimp [w]
      rw [sub_eq_add_neg, ← neg_smul]
      exact slSobolevQuadForm_add_smul_etaDeriv hc (u t) (-a t)
    have hq_cons : slSobolevQuadForm hc (u t) = slSobolevQuadForm hc u₀ :=
      (remark_7_energetic_stability hc).1 u₀ u hu_sol t
    have hq_ub := hquad_le u₀
    have hw_sq : ‖w‖ ^ 2 ≤ (C₁ * ‖u₀‖) ^ 2 := by
      rw [mul_pow, show C₁ ^ 2 = M / α from Real.sq_sqrt (div_pos hM hα).le]
      have h1 : α * ‖w‖ ^ 2 ≤ M * ‖u₀‖ ^ 2 := by linarith
      exact (le_div_iff₀' hα).mpr h1 |>.trans_eq (by ring)
    have hw_le_c1 : ‖w‖ ≤ C₁ * ‖u₀‖ := by
      rw [← Real.sqrt_sq (norm_nonneg w),
        ← Real.sqrt_sq (mul_nonneg hC₁_pos.le (norm_nonneg u₀))]
      exact Real.sqrt_le_sqrt hw_sq
    have hder_w : deriv a t = ℓ w := by
      rw [(ha_deriv t).deriv]
      dsimp [w]
      rw [map_sub, map_smul, smul_eq_mul, hℓ_eta, mul_zero, sub_zero]
    have hda_le : |deriv a t| ≤ (‖ℓ‖ * C₁) * ‖u₀‖ := by
      rw [hder_w, ← Real.norm_eq_abs]
      calc ‖ℓ w‖ ≤ ‖ℓ‖ * ‖w‖ := ℓ.le_opNorm w
        _ ≤ ‖ℓ‖ * (C₁ * ‖u₀‖) := mul_le_mul_of_nonneg_left hw_le_c1 (norm_nonneg ℓ)
        _ = (‖ℓ‖ * C₁) * ‖u₀‖ := by ring
    refine ⟨hw_le_c1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u₀)),
        hda_le.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u₀))⟩
    · linarith [le_max_left C₁ (‖ℓ‖ * C₁)]
    · linarith [le_max_right C₁ (‖ℓ‖ * C₁)]
  refine ⟨u, ⟨hu_sol, hu_prop, a, ⟨ha_c1, fun t ↦ (ha_orth a t).mpr rfl, hw_bound⟩,
      fun b ⟨_, hb_orth, _⟩ ↦ funext fun t ↦ (ha_orth b t).mp (hb_orth t)⟩,
    fun u' ⟨hu'_sol, _, _⟩ ↦ hu_uniq u' hu'_sol⟩

/-! ### Weak $H^1 \to H^{-1}$ Realization and Remark 6: Spectral Stability -/

/-- Weak Sobolev realization $\mathcal{L}_{\mathrm{weak}} : H^1_{\mathrm{per}}(\mathbb{T}) \to
H^{-1}_{\mathrm{per}}(\mathbb{T})$ of the linearized operator $\mathcal{L} = -\partial_u(p
\partial_u) + q$, extending `slSobolevOp hc` from $H^2_{\mathrm{per}}(\mathbb{T})$ to
$H^1_{\mathrm{per}}(\mathbb{T})$. -/
@[expose] noncomputable def weakSlOp {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    CircleSobolev 1 ℂ →L[ℂ] CircleSobolev (-1) ℂ :=
  let hprops := smoothWave_sl_coeff_props hc
  let d0 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
  let dNeg1 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev (-1) ℂ :=
    CircleSobolev.derivative (2 * Real.pi) (show (-1 : ℝ) + 1 ≤ 0 by norm_num)
  let inc10 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
  let inc0Neg1 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev (-1) ℂ :=
    CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0)
  let mp0 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1 hprops.2.2.2.2.2.1.continuous
  let mq0 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
      hprops.2.2.2.2.2.2.2.2.2.2.1.continuous
  ((-dNeg1).comp (mp0.comp d0)) + inc0Neg1.comp (mq0.comp inc10)

/-- Consistency of `weakSlOp hc` with `slSobolevOp hc` on $H^2_{\mathrm{per}}(\mathbb{T})$. -/
theorem weakSlOp_inclusion {c : ℝ} (hc : c ∈ Ioo 1 cStar) (u₂ : CircleSobolev 2 ℂ) :
    weakSlOp hc (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂) =
      CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0) (slSobolevOp hc u₂) := by
  have hprops := smoothWave_sl_coeff_props hc
  set d1 : CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 1 ℂ :=
    CircleSobolev.derivative (2 * Real.pi) (show (1 : ℝ) + 1 ≤ 2 by norm_num)
  set d0 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
  set dNeg1 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev (-1) ℂ :=
    CircleSobolev.derivative (2 * Real.pi) (show (-1 : ℝ) + 1 ≤ 0 by norm_num)
  have hp_sm : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ ↦
      liftPeriodicContinuous (slCoeffP c (smoothWave c)) hprops.2.2.2.1
        hprops.2.2.2.2.2.1.continuous (x : AddCircle (2 * Real.pi)) := by
    simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp hprops.2.2.2.2.2.1
  have hd_comm : d0 (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂) =
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (d1 u₂) := by
    dsimp only [d0, d1]
    rw [CircleSobolev.derivative_inclusion, CircleSobolev.inclusion_derivative]
  have hmp_comm : smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1
      hprops.2.2.2.2.2.1.continuous
      (d0 (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂)) =
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1
          hprops.2.2.2.2.2.1.continuous (d1 u₂)) := by
    rw [hd_comm, smoothMulOp_def, smoothMulOp_def, CircleSobolev.inclusion_mulFourierSeries
      (by norm_num : (0 : ℝ) ≤ 1)
      (CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff hp_sm |1|)
      (CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff hp_sm |0|)]
  have hd_neg_comm : -dNeg1 (smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1
      hprops.2.2.2.2.2.1.continuous
      (d0 (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂))) =
      CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0)
        (-(d0 (smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1
          hprops.2.2.2.2.2.1.continuous (d1 u₂)))) := by
    rw [hmp_comm, map_neg]
    dsimp only [dNeg1, d0]
    rw [CircleSobolev.derivative_inclusion, CircleSobolev.inclusion_derivative]
  have hq_comm : CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0)
      (smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
        hprops.2.2.2.2.2.2.2.2.2.2.1.continuous
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂))) =
      CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0)
        (smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
          hprops.2.2.2.2.2.2.2.2.2.2.1.continuous
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u₂)) := by
    rw [CircleSobolev.inclusion_inclusion]
  change -dNeg1 (smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1
      hprops.2.2.2.2.2.1.continuous
      (d0 (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂))) +
      CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0)
        (smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
          hprops.2.2.2.2.2.2.2.2.2.2.1.continuous
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂))) =
      CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0) (slSobolevOp hc u₂)
  rw [hd_neg_comm, hq_comm, ← map_add, slSobolevOp_def]

/-- Weak Green's identity expressing the shifted energy pairing `slEnergyPairing hc u₁ v₁` via the
weak operator `weakSlOp hc : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev (-1) ℂ`. -/
theorem slEnergyPairing_eq_fourierPairing_weakSlOp {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u₁ v₁ : CircleSobolev 1 ℂ) :
    slEnergyPairing hc u₁ v₁ =
      (fourierPairing
        (weakSlOp hc u₁ +
          slShiftMu hc • CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 1) u₁)
        (CircleSobolev.inclusion (by norm_num : -(-1 : ℝ) ≤ 1) v₁)).re := by
  have hprops := smoothWave_sl_coeff_props hc
  set d0 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
  set dNeg1 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev (-1) ℂ :=
    CircleSobolev.derivative (2 * Real.pi) (show (-1 : ℝ) + 1 ≤ 0 by norm_num)
  set inc10 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
  set inc0Neg1 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev (-1) ℂ :=
    CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0)
  set inc0 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev (-0) ℂ :=
    CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
  set mp0 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1 hprops.2.2.2.2.2.1.continuous
  set mq0 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
      hprops.2.2.2.2.2.2.2.2.2.2.1.continuous
  have h1 : fourierPairing (-dNeg1 (mp0 (d0 u₁)))
      (CircleSobolev.inclusion (by norm_num : -(-1 : ℝ) ≤ 1) v₁) =
      fourierPairing (mp0 (d0 u₁)) (inc0 (d0 v₁)) := by
    simp only [fourierPairing_def, dNeg1, d0, inc0, CircleSobolev.coeff_neg, Pi.neg_apply,
      CircleSobolev.coeff_derivative, CircleSobolev.coeff_inclusion, smul_eq_mul]
    congr 1; refine tsum_congr fun n ↦ ?_
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have hfac : 2 * Real.pi * Complex.I * (n : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (n : ℂ) := by push_cast; field_simp [hpi]
    rw [hfac, map_mul, map_mul, Complex.conj_I, map_intCast]; ring
  have h2 : fourierPairing (inc0Neg1 (mq0 (inc10 u₁)) +
      slShiftMu hc • CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 1) u₁)
      (CircleSobolev.inclusion (by norm_num : -(-1 : ℝ) ≤ 1) v₁) =
      fourierPairing (mq0 (inc10 u₁) + slShiftMu hc • inc10 u₁) (inc0 (inc10 v₁)) := by
    simp only [fourierPairing_def, inc0Neg1, inc10, inc0, CircleSobolev.coeff_add,
      CircleSobolev.coeff_real_smul, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
      CircleSobolev.coeff_inclusion]
  have hsplit : weakSlOp hc u₁ +
      slShiftMu hc • CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 1) u₁ =
      (-dNeg1 (mp0 (d0 u₁))) + (inc0Neg1 (mq0 (inc10 u₁)) +
        slShiftMu hc • CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 1) u₁) := by
    change (-dNeg1 (mp0 (d0 u₁)) + inc0Neg1 (mq0 (inc10 u₁))) +
        slShiftMu hc • CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 1) u₁ = _
    abel
  rw [hsplit, fourierPairing_add_left, h1, h2, slEnergyPairing_def]

private lemma remark_6_h2_eigenfunction {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    {lam₀ : ℂ} (u₂ : CircleSobolev 2 ℂ) (hlam : lam₀ ≠ 0)
    (heig : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
        (invDerivZeroMean (slSobolevOp hc u₂)) =
      lam₀ • CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂) :
    SobolevConstrainedSpace hc (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂) ∧
      (u₂ ≠ 0 → lam₀.re = 0) := by
  set η'₁ : CircleSobolev 1 ℂ :=
    CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc)
  have hη'_real : IsRealValued η'₁ :=
    isRealValued_inclusion _ (isRealValued_sobolevEtaDeriv hc)
  set norm_η' : ℝ := l2InnerPer (deriv (smoothWave c)) (deriv (smoothWave c))
  have hnorm_η'_pos : 0 < norm_η' := (deriv_smoothWave_props hc).2.2.2.2.1
  set u₁ : CircleSobolev 1 ℂ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂
  have hc0 : u₁.coeff 0 = 0 := by
    have h0 := congrArg (fun a : CircleSobolev 1 ℂ ↦ a.coeff 0) heig
    simp only [CircleSobolev.coeff_inclusion, coeff_invDerivZeroMean, ↓reduceIte, zero_mul,
      CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hlam
  have hc2 : fourierPairing
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) u₁) = 0 := by
    have hskew := invDerivZeroMean_fourierPairing_skew
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
      (slSobolevOp hc u₂)
    have hlhs0 : fourierPairing
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ (0 : ℝ) + 1)
          (invDerivZeroMean (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (sobolevEtaDeriv2 hc))))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) (slSobolevOp hc u₂)) = 0 := by
      have hinc : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ (0 : ℝ) + 1)
          (invDerivZeroMean (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (sobolevEtaDeriv2 hc))) =
          CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (sobolevEtaDeriv hc) := by
        refine CircleSobolev.ext (funext fun n ↦ ?_)
        have h0 := congrArg (fun a : CircleSobolev 1 ℂ ↦ a.coeff n)
          (invDerivZeroMean_sobolevEtaDeriv2 hc)
        simpa [CircleSobolev.coeff_inclusion] using h0
      rw [hinc, fourierPairing_conj_symm]
      have hsymm := fourierPairing_slSobolevOp_symm hc u₂ (sobolevEtaDeriv hc)
      rw [slSobolevOp_sobolevEtaDeriv hc, fourierPairing_zero_left, map_zero] at hsymm
      have hconj_eq : fourierPairing (slSobolevOp hc u₂)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (sobolevEtaDeriv hc))) = 0 := by
        convert hsymm using 1
        simp only [fourierPairing_def, CircleSobolev.coeff_inclusion]
      rw [hconj_eq, map_zero]
    rw [hlhs0, zero_eq_neg] at hskew
    have hrhs_eq : fourierPairing
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (lam₀ • u₁)) = 0 := by
      rw [← heig]
      convert hskew using 1
      simp only [fourierPairing_def, CircleSobolev.coeff_inclusion]
    rw [map_smul, fourierPairing_csmul_right] at hrhs_eq
    exact (mul_eq_zero.mp hrhs_eq).resolve_left ((map_ne_zero (starRingEnd ℂ)).mpr hlam)
  have hcon : SobolevConstrainedSpace hc u₁ := (sobolevConstrainedSpace_iff hc u₁).mpr ⟨hc0, hc2⟩
  refine ⟨hcon, fun hu₂_ne ↦ ?_⟩
  have hpair_eq : fourierPairing (slSobolevOp hc u₂)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (lam₀ • u₁)) =
      starRingEnd ℂ lam₀ * (slSobolevQuadForm hc u₁ : ℂ) := by
    rw [map_smul, fourierPairing_csmul_right]
    congr 1
    rw [← fourierPairing_slSobolevOp_self_eq_quadForm hc u₂]
    simp only [u₁, fourierPairing_def, CircleSobolev.coeff_inclusion]
  have hpair_re0 : (fourierPairing (slSobolevOp hc u₂)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (lam₀ • u₁))).re = 0 := by
    rw [← heig]
    have hinc : CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
          (invDerivZeroMean (slSobolevOp hc u₂))) =
        CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ (0 : ℝ) + 1)
          (invDerivZeroMean (slSobolevOp hc u₂)) :=
      CircleSobolev.inclusion_inclusion _ _ _
    rw [hinc]
    exact re_fourierPairing_self_invDerivZeroMean_l2 (slSobolevOp hc u₂)
  rw [hpair_eq, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at hpair_re0
  have hq_ne : slSobolevQuadForm hc u₁ ≠ 0 := by
    intro hq0
    obtain ⟨α, hα, hcoerc⟩ := (remark_7_energetic_stability hc).2
    set uR := realPartSobolev u₁
    set uI := imagPartSobolev u₁
    have hsplit_q := slSobolevQuadForm_eq_real_add_imag hc u₁
    rw [hq0] at hsplit_q
    have hperp_null : ∀ v : CircleSobolev 1 ℂ, IsRealValued v → SobolevConstrainedSpace hc v →
        0 ≤ slSobolevQuadForm hc v ∧
        (slSobolevQuadForm hc v ≤ 0 → ∃ s : ℝ, v = s • η'₁) := fun v hv_real hv_con ↦ by
      set s := (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v)).re / norm_η'
      set w := v - s • η'₁
      have hw_real : IsRealValued w :=
        isRealValued_sub hv_real (isRealValued_real_smul s hη'_real)
      have hw_con : SobolevConstrainedSpace hc w :=
        sobolevConstrainedSpace_sub hc hv_con
          (sobolevConstrainedSpace_real_smul hc s (sobolevConstrainedSpace_sobolevEtaDeriv hc))
      have hw_od : fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) w) = 0 := by
        have hs_eq : fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁)
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) w) =
            fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁)
              (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v) -
            ((s * norm_η' : ℝ) : ℂ) := by
          rw [map_sub, sub_eq_add_neg, fourierPairing_add_right,
            show -CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (s • η'₁) =
              (-s) • CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) η'₁ by
              rw [ContinuousLinearMap.map_smul_of_tower, neg_smul],
            fourierPairing_smul_right, fourierPairing_etaDeriv_self hc]
          push_cast; ring
        have him : (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) η'₁)
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v)).im = 0 :=
          fourierPairing_isRealValued (isRealValued_inclusion _ hη'_real)
            (isRealValued_inclusion _ hv_real)
        rw [hs_eq, sub_eq_zero]
        dsimp [s]
        rw [div_mul_cancel₀ _ hnorm_η'_pos.ne']
        exact Complex.ext rfl him
      have hcoerc_w := hcoerc w hw_real hw_con hw_od
      have hq_w : slSobolevQuadForm hc w = slSobolevQuadForm hc v := by
        dsimp [w]
        rw [sub_eq_add_neg, ← neg_smul]
        exact slSobolevQuadForm_add_smul_etaDeriv hc v (-s)
      rw [hq_w] at hcoerc_w
      refine ⟨le_trans (mul_nonneg hα.le (sq_nonneg ‖w‖)) hcoerc_w, fun hle ↦ ?_⟩
      have hsq0 : ‖w‖ ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right (hcoerc_w.trans hle) hα) (sq_nonneg _)
      exact ⟨s, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))⟩
    obtain ⟨hR_nn, hR_eq⟩ := hperp_null uR (isRealValued_realPartSobolev u₁)
      (sobolevConstrainedSpace_realPart hc hcon)
    obtain ⟨hI_nn, hI_eq⟩ := hperp_null uI (isRealValued_imagPartSobolev u₁)
      (sobolevConstrainedSpace_imagPart hc hcon)
    obtain ⟨sR, hsR⟩ := hR_eq (by linarith)
    obtain ⟨sI, hsI⟩ := hI_eq (by linarith)
    set z : ℂ := (sR : ℂ) + Complex.I * (sI : ℂ)
    have hu₁_span : u₁ = z • η'₁ := by
      calc u₁ = uR + Complex.I • uI := (realPartSobolev_add_I_smul_imagPartSobolev u₁).symm
        _ = sR • η'₁ + Complex.I • (sI • η'₁) := by rw [hsR, hsI]
        _ = z • η'₁ := by
            rw [← Complex.coe_smul sR, ← Complex.coe_smul sI, smul_smul, ← add_smul]
    have hu₂_span : u₂ = z • sobolevEtaDeriv hc := by
      refine CircleSobolev.ext (funext fun n ↦ ?_)
      have hn := congrArg (fun a : CircleSobolev 1 ℂ ↦ a.coeff n) hu₁_span
      simpa [u₁, η'₁, CircleSobolev.coeff_inclusion, CircleSobolev.coeff_smul] using hn
    have hL0 : slSobolevOp hc u₂ = 0 := by
      rw [hu₂_span, map_smul, slSobolevOp_sobolevEtaDeriv hc, smul_zero]
    rw [hL0, map_zero, map_zero] at heig
    have hu₁_0 : u₁ = 0 := smul_eq_zero.mp heig.symm |>.resolve_left hlam
    have hu₂_0 : u₂ = 0 := by
      refine CircleSobolev.ext (funext fun n ↦ ?_)
      have hn := congrArg (fun a : CircleSobolev 1 ℂ ↦ a.coeff n) hu₁_0
      simpa [u₁, CircleSobolev.coeff_inclusion] using hn
    exact hu₂_ne hu₂_0
  exact (mul_eq_zero.mp hpair_re0).resolve_right hq_ne

/-- **Remark 6** (`spec-stab-KdV`, lines 359–367): spectral stability of smooth periodic waves.
1. Any eigenfunction $u_2 \in H^2_{\mathrm{per}}(\mathbb{T}; \mathbb{C})$ of the linearized
   spectral problem $\Pi_0 \partial_u^{-1} \Pi_0 \mathcal{L} u_2 = \lambda_0 u_2$ with
   nonzero eigenvalue $\lambda_0 \in \mathbb{C} \setminus \{0\}$ belongs to the constrained
   subspace `SobolevConstrainedSpace`, and if $u_2 \ne 0$ then $\mathrm{Re}(\lambda_0) = 0$.
2. As an immediate consequence of `theorem_2_linear_orbital_stability`, real constrained orbits of
   `linWaveGroup` satisfy the linear-in-$t$ growth bound
   $\|U(t) \hat{\eta}_0\|_{H^1} \le C(1 + |t|)\|\hat{\eta}_0\|_{H^1}$ for all $t \in \mathbb{R}$.
3. Elliptic regularity upgrade: the same spectral conclusion holds for every weak eigenfunction
   $u_1 \in H^1_{\mathrm{per}}(\mathbb{T}; \mathbb{C})$ of
   $\Pi_0 \partial_u^{-1} \Pi_0 \mathcal{L}_{\mathrm{weak}} u_1 = \lambda_0 u_1$ with
   $\lambda_0 \ne 0$. -/
theorem remark_6_spectral_stability {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    (∀ (lam₀ : ℂ) (u₂ : CircleSobolev 2 ℂ),
      lam₀ ≠ 0 →
      CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
        (invDerivZeroMean (slSobolevOp hc u₂)) =
        lam₀ • CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂ →
      SobolevConstrainedSpace hc
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂) ∧
      (u₂ ≠ 0 → lam₀.re = 0)) ∧
    (∃ C > 0, ∀ u₀ : CircleSobolev 1 ℂ, IsRealValued u₀ → SobolevConstrainedSpace hc u₀ →
      ∀ t : ℝ, ‖(linWaveGroup hc t ⟨u₀⟩).toSobolev‖ ≤ C * (1 + |t|) * ‖u₀‖) ∧
    (∀ (lam₀ : ℂ) (u₁ : CircleSobolev 1 ℂ),
      lam₀ ≠ 0 →
      invDerivZeroMean (weakSlOp hc u₁) =
        lam₀ • CircleSobolev.inclusion (by norm_num : (-1 : ℝ) + 1 ≤ 1) u₁ →
      SobolevConstrainedSpace hc u₁ ∧ (u₁ ≠ 0 → lam₀.re = 0)) := by
  set η'₁ : CircleSobolev 1 ℂ :=
    CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc)
  refine ⟨fun lam₀ u₂ hlam heig ↦ remark_6_h2_eigenfunction hc u₂ hlam heig, ?_, ?_⟩
  · obtain ⟨C₀, hC₀_pos, hthm2⟩ := theorem_2_linear_orbital_stability hc
    set C := 1 + 2 * C₀ + C₀ * ‖η'₁‖
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, fun u₀ hu₀_real hu₀_con t ↦ ?_⟩
    obtain ⟨u, ⟨hu_sol, _, a, ⟨ha_c1, _, ha_b⟩, _⟩, _⟩ := hthm2 u₀ hu₀_real hu₀_con
    have hu_grp : u = fun s ↦ (linWaveGroup hc s ⟨u₀⟩).toSobolev :=
      (existsUnique_linearizedWaveSolution hc u₀).unique hu_sol (linWaveGroup_solution hc u₀)
    have hu_at : (linWaveGroup hc t ⟨u₀⟩).toSobolev = u t := congrFun hu_grp.symm t
    rw [hu_at]
    obtain ⟨_, hu₀_eq, _⟩ := (isLinearizedWaveSolution_iff hc u₀ u).mp hu_sol
    have h0_diff : ‖a 0 • η'₁‖ ≤ (1 + C₀) * ‖u₀‖ := by
      have h1 : ‖a 0 • η'₁‖ = ‖u 0 - (u 0 - a 0 • η'₁)‖ := by rw [sub_sub_cancel]
      have h2 : ‖u 0 - a 0 • η'₁‖ ≤ C₀ * ‖u₀‖ := (ha_b 0).1
      rw [h1]
      calc ‖u 0 - (u 0 - a 0 • η'₁)‖ ≤ ‖u 0‖ + ‖u 0 - a 0 • η'₁‖ := norm_sub_le _ _
        _ = ‖u₀‖ + ‖u 0 - a 0 • η'₁‖ := by rw [hu₀_eq]
        _ ≤ ‖u₀‖ + C₀ * ‖u₀‖ := add_le_add le_rfl h2
        _ = (1 + C₀) * ‖u₀‖ := by ring
    have ha0_norm : |a 0| * ‖η'₁‖ ≤ (1 + C₀) * ‖u₀‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using h0_diff
    have ha_cont_deriv : Continuous (deriv a) := (contDiff_one_iff_deriv.mp ha_c1).2
    have ha_diff : ∀ s : ℝ, HasDerivAt a (deriv a s) s := fun s ↦
      ((contDiff_one_iff_deriv.mp ha_c1).1 s).hasDerivAt
    have hint_eq : a t - a 0 = ∫ s in (0 : ℝ)..t, deriv a s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ ha_diff s)
        (ha_cont_deriv.intervalIntegrable 0 t)).symm
    have hdiff_bound : |a t - a 0| ≤ C₀ * |t| * ‖u₀‖ := by
      rw [hint_eq, ← Real.norm_eq_abs]
      have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
        (f := deriv a) (C := C₀ * ‖u₀‖) fun s _ ↦ by
          simpa only [Real.norm_eq_abs] using (ha_b s).2
      calc ‖∫ s in (0 : ℝ)..t, deriv a s‖ ≤ (C₀ * ‖u₀‖) * |t - 0| := hnb
        _ = C₀ * |t| * ‖u₀‖ := by rw [sub_zero]; ring
    have hat_norm : |a t| * ‖η'₁‖ ≤ (1 + C₀ + C₀ * ‖η'₁‖ * |t|) * ‖u₀‖ := by
      have htri : |a t| ≤ |a 0| + |a t - a 0| := by
        calc |a t| = |a 0 + (a t - a 0)| := by ring_nf
          _ ≤ |a 0| + |a t - a 0| := abs_add_le _ _
      calc |a t| * ‖η'₁‖ ≤ (|a 0| + |a t - a 0|) * ‖η'₁‖ :=
            mul_le_mul_of_nonneg_right htri (norm_nonneg _)
        _ = |a 0| * ‖η'₁‖ + |a t - a 0| * ‖η'₁‖ := by ring
        _ ≤ (1 + C₀) * ‖u₀‖ + (C₀ * |t| * ‖u₀‖) * ‖η'₁‖ :=
            add_le_add ha0_norm (mul_le_mul_of_nonneg_right hdiff_bound (norm_nonneg _))
        _ = (1 + C₀ + C₀ * ‖η'₁‖ * |t|) * ‖u₀‖ := by ring
    have hu_split : u t = (u t - a t • η'₁) + a t • η'₁ := (sub_add_cancel _ _).symm
    have hut_le : ‖u t‖ ≤ (1 + 2 * C₀ + C₀ * ‖η'₁‖ * |t|) * ‖u₀‖ := by
      calc ‖u t‖ = ‖(u t - a t • η'₁) + a t • η'₁‖ := congrArg norm hu_split
        _ ≤ ‖u t - a t • η'₁‖ + ‖a t • η'₁‖ := norm_add_le _ _
        _ = ‖u t - a t • η'₁‖ + |a t| * ‖η'₁‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ C₀ * ‖u₀‖ + (1 + C₀ + C₀ * ‖η'₁‖ * |t|) * ‖u₀‖ := add_le_add (ha_b t).1 hat_norm
        _ = (1 + 2 * C₀ + C₀ * ‖η'₁‖ * |t|) * ‖u₀‖ := by ring
    refine hut_le.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u₀))
    have ht_nn : 0 ≤ |t| := abs_nonneg t
    nlinarith [norm_nonneg η'₁]
  · intro lam₀ u₁ hlam heig
    have hprops := smoothWave_sl_coeff_props hc
    set d0 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
      CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
    set dNeg1 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev (-1) ℂ :=
      CircleSobolev.derivative (2 * Real.pi) (show (-1 : ℝ) + 1 ≤ 0 by norm_num)
    set inc10 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
    set inc0Neg1 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev (-1) ℂ :=
      CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0)
    set mp0 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
      smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1 hprops.2.2.2.2.2.1.continuous
    set mq0 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
      smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
        hprops.2.2.2.2.2.2.2.2.2.2.1.continuous
    have hc0 : u₁.coeff 0 = 0 := by
      have h0 := congrArg (fun a : CircleSobolev ((-1 : ℝ) + 1) ℂ ↦ a.coeff 0) heig
      simp only [CircleSobolev.coeff_inclusion, coeff_invDerivZeroMean, ↓reduceIte, zero_mul,
        CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left hlam
    set g₀ : CircleSobolev 0 ℂ :=
      lam₀ • d0 u₁ + CircleSobolev.single 0 ((mq0 (inc10 u₁)).coeff 0)
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have hweak_eq : weakSlOp hc u₁ = inc0Neg1 g₀ := by
      refine CircleSobolev.ext (funext fun n ↦ ?_)
      rcases eq_or_ne n 0 with rfl | hn
      · change -(dNeg1 (mp0 (d0 u₁))).coeff 0 + (inc0Neg1 (mq0 (inc10 u₁))).coeff 0 =
          (inc0Neg1 g₀).coeff 0
        simp only [dNeg1, d0, inc0Neg1, g₀, CircleSobolev.coeff_derivative,
          CircleSobolev.coeff_inclusion, CircleSobolev.coeff_add, CircleSobolev.coeff_smul,
          CircleSobolev.coeff_single, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
          Int.cast_zero, mul_zero, zero_div, zero_mul, neg_zero, zero_add]
      · have hin : (Complex.I * (n : ℂ)) ≠ 0 :=
          mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
        have hhn := congrArg (fun a : CircleSobolev ((-1 : ℝ) + 1) ℂ ↦ a.coeff n) heig
        simp only [coeff_invDerivZeroMean, hn, ↓reduceIte, CircleSobolev.coeff_smul,
          Pi.smul_apply, smul_eq_mul, CircleSobolev.coeff_inclusion] at hhn
        have hw_n : (weakSlOp hc u₁).coeff n = Complex.I * (n : ℂ) * (lam₀ * u₁.coeff n) := by
          calc (weakSlOp hc u₁).coeff n
              = (Complex.I * (n : ℂ)) * ((Complex.I * (n : ℂ))⁻¹ * (weakSlOp hc u₁).coeff n) := by
                  rw [mul_inv_cancel_left₀ hin]
            _ = Complex.I * (n : ℂ) * (lam₀ * u₁.coeff n) := by rw [hhn]
        rw [hw_n]
        simp only [inc0Neg1, g₀, d0, CircleSobolev.coeff_inclusion, CircleSobolev.coeff_add,
          CircleSobolev.coeff_smul, CircleSobolev.coeff_derivative, CircleSobolev.coeff_single,
          Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hn, smul_eq_mul, add_zero]
        push_cast; field_simp [hpi]
    have hpair_u₁ : ∀ v : H1EnergySpace hc,
        ⟪(⟨u₁⟩ : H1EnergySpace hc), v⟫_ℝ =
          (fourierPairing (g₀ + slShiftMu hc • inc10 u₁)
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v.toSobolev)).re := by
      intro v
      rw [H1EnergySpace.inner_eq, slEnergyPairing_eq_fourierPairing_weakSlOp hc u₁ v.toSobolev,
        hweak_eq]
      congr 1
      simp only [fourierPairing_def, inc0Neg1, inc10, CircleSobolev.coeff_add,
        CircleSobolev.coeff_real_smul, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
        CircleSobolev.coeff_inclusion]
    obtain ⟨u₂, hu₂_inc, hu₂_eq⟩ :=
      exists_shiftedSlSobolevOp_eq_of_pairing hc ⟨u₁⟩ (g₀ + slShiftMu hc • inc10 u₁) hpair_u₁
    change CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂ = u₁ at hu₂_inc
    have hsl_u₂ : slSobolevOp hc u₂ = g₀ := by
      rw [shiftedSlSobolevOp_def,
        show CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u₂ = inc10 u₁ from by
          dsimp [inc10]; rw [← hu₂_inc, CircleSobolev.inclusion_inclusion]] at hu₂_eq
      exact add_right_cancel hu₂_eq
    have heig₂ : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
          (invDerivZeroMean (slSobolevOp hc u₂)) =
        lam₀ • CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂ := by
      rw [hsl_u₂, hu₂_inc]
      refine CircleSobolev.ext (funext fun n ↦ ?_)
      simp only [CircleSobolev.coeff_inclusion, coeff_invDerivZeroMean, CircleSobolev.coeff_smul,
        Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [hc0]
      · have hin : (Complex.I * (n : ℂ)) ≠ 0 :=
          mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
        simp only [hn, ↓reduceIte, g₀, d0, CircleSobolev.coeff_add, CircleSobolev.coeff_smul,
          CircleSobolev.coeff_derivative, CircleSobolev.coeff_single, Pi.add_apply, Pi.smul_apply,
          Pi.single_eq_of_ne hn, smul_eq_mul, add_zero]
        push_cast; field_simp [hpi, hin]
    have hres := remark_6_h2_eigenfunction hc u₂ hlam heig₂
    rw [hu₂_inc] at hres
    refine ⟨hres.1, fun hu₁_ne ↦ hres.2 fun hu₂_0 ↦ hu₁_ne ?_⟩
    rw [← hu₂_inc, hu₂_0, map_zero]

end Papers.arxiv_2406_06722
