module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bochao Chen, Yixian Gao, Zhaosheng Feng,
   Huiying Liu, "Quasi-periodic response solutions of nonlinear plate models with nonlocal
   energy damping", arXiv:2401.02628 (v3), https://arxiv.org/abs/2401.02628. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2401_02628.FullTorusOperators

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quasi-Periodic Smoothness, Classical Derivatives, and Parseval Plate Energy

This module bridges the spectral torus spaces $H^{0,s}$ and $H^{0,s}_0$ to classical
$C^\infty(\mathbb{R} \times \mathbb{R}^d; \mathbb{R})$ functions on physical space-time
for Bochao Chen, Yixian Gao, Zhaosheng Feng, and Huiying Liu, *Quasi-periodic response
solutions of nonlinear plate models with nonlocal energy damping* (`arXiv:2401.02628v3`,
Sections 1–2 and Subsection 4.2):

1. Quasi-periodic evaluation `quasiPeriodicEval` along $(t, x) \mapsto (\omega t, x) \bmod
   (2\pi\mathbb{Z}^\nu \times 2\pi\mathbb{Z}^d)$ and spatial $2\pi\mathbb{Z}^d$-periodicity.
2. Joint $C^\infty(\mathbb{R} \times \mathbb{R}^d; \mathbb{R})$ regularity
   (`contDiff_quasiPeriodicEval_top`) for any compatible Sobolev family
   $u(m) \in H^{0, s+m}$ ($m \in \mathbb{N}$).
3. Classical term-by-term derivatives in time ($\partial_t$, $\partial_{tt}$) and space
   ($\partial_{x_i}$, $\partial_{x_i}^2$, $\Delta_x$, $\Delta_x^2$) matching the spectral
   differential operators under `quasiPeriodicEval`.
4. Exact spatial Parseval identity (`integral_sq_evalSpace_spatial_eq`) and instantaneous
   plate-energy identity (`integral_energy_eq_energyAngleFull`,
   `integral_classical_energy_eq_energyAngleFull`) equating
   $\lambda \int_{\mathbb{T}^d} |\Delta u|^2\,\mathrm{d}x +
   \int_{\mathbb{T}^d} |(\omega \cdot \nabla_\varphi) u|^2\,\mathrm{d}x$ with
   `evalAngle (energyAngleFull _ _ lam ω u) φ`, together with pointwise nonnegativity and
   evaluation homomorphisms (`evalSpace_add`, `evalSpace_smul`, `evalSpace_sub`,
   `evalSpace_mulAngleSpace`, `evalAngle_add`, `evalAngle_smul`, `evalAngle_sub`,
   `evalAngle_mulAngle`).
5. Bohr time-averaging uniqueness (`eq_zero_of_quasiPeriodicEval_eq_zero`) and the
   classical-to-spectral PDE bridge (`fullBeamTorusOp_eq_zero_of_classical_pde`) for the
   rescaled nonlinear plate equation `\eqref{kirchhoff1}`.

## Main declarations

- `quasiPeriodicEval`, `quasiPeriodicEval_def`, `quasiPeriodicEval_periodic_space`
- `contDiff_quasiPeriodicEval_top`
- `hasDerivAt_quasiPeriodicEval_time`, `hasDerivAt_quasiPeriodicEval_time_sq`,
  `hasDerivAt_quasiPeriodicEval_space`, `hasDerivAt_quasiPeriodicEval_space_sq`
- `classicalSpatialLap`, `classicalSpatialLap_eq`, `classicalSpatialBiharm_eq`
- `integral_sq_evalSpace_spatial_eq`, `evalAngle_spatialInnerAngleFull_nonneg`,
  `integral_energy_eq_energyAngleFull`, `evalAngle_energyAngleFull_nonneg`,
  `integral_classical_energy_eq_energyAngleFull`
- `evalSpace_add`, `evalSpace_smul`, `evalSpace_sub`, `evalSpace_mulAngleSpace`
- `evalAngle_add`, `evalAngle_smul`, `evalAngle_sub`, `evalAngle_mulAngle`
- `translateAngleSpace`, `hasDerivAt_evalSpace_traj`, `hasDerivAt_evalAngle_traj`
- `eq_zero_of_quasiPeriodicEval_eq_zero`, `fullBeamTorusOp_eq_zero_of_classical_pde`

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`):
- Sections 1–2 (lines 113–195, 274–289, `\eqref{kirchhoff}`, `\eqref{kirchhoff1}`,
  `\eqref{E:Func}`): classical interpretation of $(\omega \cdot \nabla_\varphi)^2$,
  $\Delta^2$, $\Delta$, and the instantaneous energy
  $\lambda \int_{\mathbb{T}^d} |\Delta u|^2\,\mathrm{d}x +
  \int_{\mathbb{T}^d} |u_t|^2\,\mathrm{d}x$ along $\varphi = \omega t$.
- Subsection 4.2 (lines 982–995): smoothness and quasi-periodicity of the Nash–Moser limit.
-/

@[expose] public section

namespace Papers.arxiv_2401_02628

open Dynamics Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section ClassicalPDE

private lemma torusFourier_add {m : ℕ} (a b : Fin m → ℤ) (φ : TwoPiTorus m) :
    torusFourier (a + b) φ = torusFourier a φ * torusFourier b φ := by
  simp only [torusFourier_apply, Pi.add_apply, fourier_add, Finset.prod_mul_distrib]

/-- Quasi-periodic evaluation $u_{\mathrm{cl}}(t, x) = u(\omega t, x)$ of `u : BeamSpace ν d ρ s`
at $(t, x) \in \mathbb{R} \times \mathbb{R}^d$. -/
noncomputable def quasiPeriodicEval {ν d : ℕ} {ρ s : ℝ} (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamSpace ν d ρ s) (tx : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  evalSpace u (toTwoPiTorus (tx.1 • ω), toTwoPiTorus tx.2)

lemma quasiPeriodicEval_def {ν d : ℕ} {ρ s : ℝ} (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamSpace ν d ρ s) (tx : ℝ × EuclideanSpace ℝ (Fin d)) :
    quasiPeriodicEval ω u tx = evalSpace u (toTwoPiTorus (tx.1 • ω), toTwoPiTorus tx.2) := rfl

/-- Spatial $2\pi\mathbb{Z}^d$-periodicity of `quasiPeriodicEval` (so $x \mapsto u(\omega t, x)$
descends to $\mathbb{T}^d$). -/
theorem quasiPeriodicEval_periodic_space {ν d : ℕ} {ρ s : ℝ} (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamSpace ν d ρ s) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d → ℤ) :
    quasiPeriodicEval ω u (t, x + twoPiLatticeVec j) = quasiPeriodicEval ω u (t, x) := by
  rw [quasiPeriodicEval_def, quasiPeriodicEval_def, toTwoPiTorus_add_twoPiLatticeVec]

private noncomputable def modePhaseFunctional {ν d : ℕ} (ω : EuclideanSpace ℝ (Fin ν))
    (q : (Fin ν → ℤ) × (Fin d → ℤ)) : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ :=
  Complex.I •
    (Complex.ofRealCLM.comp
      ((freqPairing q.1 ω.ofLp) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)) +
        (LinearMap.mkContinuous
          ({ toFun := fun x : EuclideanSpace ℝ (Fin d) ↦ freqPairing q.2 x.ofLp
             map_add' := fun x y ↦ by
               simp only [freqPairing_def, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
             map_smul' := fun r x ↦ by
               simp only [freqPairing_def, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
                 Finset.mul_sum]
               refine Finset.sum_congr rfl fun i _ ↦ ?_; ring } :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ)
          (spatiotemporalBracket q.1 q.2) fun x ↦ by
            have hcs : |freqPairing q.2 x.ofLp| ≤ spatialFreqNorm q.2 * ‖x‖ := by
              rw [freqPairing_def]
              have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d))
                (fun i ↦ |(q.2 i : ℝ)|) (fun i ↦ |x.ofLp i|)
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              simp only [abs_mul, sq_abs] at h ⊢
              rw [← spatialFreqSq_def, ← spatialFreqNorm_def,
                ← EuclideanSpace.real_norm_sq_eq x, Real.sqrt_sq (norm_nonneg x)] at h
              exact h
            exact hcs.trans (mul_le_mul_of_nonneg_right
              (spatialFreqNorm_le_spatiotemporalBracket q.1 q.2) (norm_nonneg x))).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))))

private lemma modePhaseFunctional_apply {ν d : ℕ} (ω : EuclideanSpace ℝ (Fin ν))
    (q : (Fin ν → ℤ) × (Fin d → ℤ)) (tx : ℝ × EuclideanSpace ℝ (Fin d)) :
    modePhaseFunctional ω q tx =
      Complex.I * ((freqPairing q.1 (tx.1 • ω).ofLp + freqPairing q.2 tx.2.ofLp : ℝ) : ℂ) := by
  simp only [modePhaseFunctional, smul_apply, ContinuousLinearMap.comp_apply,
    add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, Complex.ofRealCLM_apply,
    smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  have hp : freqPairing q.1 (tx.1 • ω).ofLp = tx.1 * freqPairing q.1 ω.ofLp := by
    simp only [freqPairing_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hp]
  congr 1
  congr 1
  push_cast; ring

private lemma norm_exp_modePhaseFunctional {ν d : ℕ} (ω : EuclideanSpace ℝ (Fin ν))
    (q : (Fin ν → ℤ) × (Fin d → ℤ)) (tx : ℝ × EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp (modePhaseFunctional ω q tx)‖ = 1 := by
  rw [modePhaseFunctional_apply, Complex.norm_exp_I_mul_ofReal]

private lemma norm_modePhaseFunctional_le {ν d : ℕ} (ω : EuclideanSpace ℝ (Fin ν))
    (q : (Fin ν → ℤ) × (Fin d → ℤ)) :
    ‖modePhaseFunctional ω q‖ ≤ (‖ω‖ + 1) * spatiotemporalBracket q.1 q.2 := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by positivity) (spatiotemporalBracket_pos q.1 q.2).le) fun tx ↦ ?_
  rw [modePhaseFunctional_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have h1 : |freqPairing q.1 (tx.1 • ω).ofLp| ≤
      ‖ω‖ * spatiotemporalBracket q.1 q.2 * ‖tx‖ := by
    have hp : freqPairing q.1 (tx.1 • ω).ofLp = tx.1 * freqPairing q.1 ω.ofLp := by
      simp only [freqPairing_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hp, abs_mul]
    calc |tx.1| * |freqPairing q.1 ω.ofLp|
        ≤ ‖tx‖ * (‖ω‖ * spatiotemporalBracket q.1 q.2) :=
          mul_le_mul (Real.norm_eq_abs tx.1 ▸ norm_fst_le tx)
            (abs_freqPairing_le_norm_mul_bracket_full ω q.1 q.2) (abs_nonneg _) (norm_nonneg tx)
      _ = ‖ω‖ * spatiotemporalBracket q.1 q.2 * ‖tx‖ := by ring
  have h2 : |freqPairing q.2 tx.2.ofLp| ≤ spatiotemporalBracket q.1 q.2 * ‖tx‖ := by
    have hcs : |freqPairing q.2 tx.2.ofLp| ≤ spatialFreqNorm q.2 * ‖tx.2‖ := by
      rw [freqPairing_def]
      have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d))
        (fun i ↦ |(q.2 i : ℝ)|) (fun i ↦ |tx.2.ofLp i|)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp only [abs_mul, sq_abs] at h ⊢
      rw [← spatialFreqSq_def, ← spatialFreqNorm_def,
        ← EuclideanSpace.real_norm_sq_eq tx.2, Real.sqrt_sq (norm_nonneg tx.2)] at h
      exact h
    calc |freqPairing q.2 tx.2.ofLp|
        ≤ spatialFreqNorm q.2 * ‖tx.2‖ := hcs
      _ ≤ spatiotemporalBracket q.1 q.2 * ‖tx‖ :=
          mul_le_mul (spatialFreqNorm_le_spatiotemporalBracket q.1 q.2) (norm_snd_le tx)
            (norm_nonneg tx.2) (spatiotemporalBracket_pos q.1 q.2).le
  calc |freqPairing q.1 (tx.1 • ω).ofLp + freqPairing q.2 tx.2.ofLp|
      ≤ |freqPairing q.1 (tx.1 • ω).ofLp| + |freqPairing q.2 tx.2.ofLp| := abs_add_le _ _
    _ ≤ ‖ω‖ * spatiotemporalBracket q.1 q.2 * ‖tx‖ + spatiotemporalBracket q.1 q.2 * ‖tx‖ :=
        add_le_add h1 h2
    _ = (‖ω‖ + 1) * spatiotemporalBracket q.1 q.2 * ‖tx‖ := by ring

private lemma norm_iteratedFDeriv_exp_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) :
    ∀ (m : ℕ) (c : ℂ) (x : E),
      ‖iteratedFDeriv ℝ m (fun y : E ↦ c * Complex.exp (L y)) x‖ ≤
        ‖c‖ * ‖Complex.exp (L x)‖ * ‖L‖ ^ m
  | 0, c, x => by
    rw [iteratedFDeriv_zero_eq_comp]
    simp
  | m + 1, c, x => by
    let scaleL : ℂ →L[ℝ] (E →L[ℝ] ℂ) := (ContinuousLinearMap.id ℝ ℂ).smulRight L
    have hfderiv : (fderiv ℝ fun y : E ↦ c * Complex.exp (L y)) =
        fun y : E ↦ scaleL (c * Complex.exp (L y)) := by
      ext y
      have hd : HasFDerivAt (fun z : E ↦ c * Complex.exp (L z))
          ((c * Complex.exp (L y)) • L) y := by
        simpa [smul_eq_mul, mul_assoc, mul_smul] using ((L.hasFDerivAt.cexp).const_mul c)
      rw [hd.fderiv]; rfl
    rw [iteratedFDeriv_succ_eq_comp_right]
    simp only [Function.comp_apply, LinearIsometryEquiv.norm_map, hfderiv]
    have hcomp := scaleL.norm_iteratedFDeriv_comp_left
      (f := fun y : E ↦ c * Complex.exp (L y)) (n := m)
      ((contDiff_const.mul (L.contDiff.cexp)).contDiffAt) le_top (x := x)
    have hsmul_norm : ‖scaleL‖ ≤ ‖L‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun z ↦ by
        simp [scaleL, norm_smul, mul_comm]
    calc ‖iteratedFDeriv ℝ m
            (scaleL ∘ fun y : E ↦ c * Complex.exp (L y)) x‖
        ≤ ‖scaleL‖ *
            ‖iteratedFDeriv ℝ m (fun y : E ↦ c * Complex.exp (L y)) x‖ := hcomp
      _ ≤ ‖L‖ * (‖c‖ * ‖Complex.exp (L x)‖ * ‖L‖ ^ m) :=
          mul_le_mul hsmul_norm (norm_iteratedFDeriv_exp_clm L m c x) (norm_nonneg _)
            (norm_nonneg L)
      _ = ‖c‖ * ‖Complex.exp (L x)‖ * ‖L‖ ^ (m + 1) := by rw [pow_succ]; ring

private noncomputable def shiftBracketSpace {ν d : ℕ} {s : ℝ} (m : ℕ)
    (u : BeamSpace ν d 0 (s + (m : ℝ))) : BeamSpace ν d 0 s where
  coeff q := ((spatiotemporalBracket q.1 q.2 ^ m : ℝ) : ℂ) * u.coeff q
  conj_symm k j := by
    simp only [spatiotemporalBracket_neg, star_mul', Complex.star_def, Complex.conj_ofReal,
      u.conj_symm k j]
  mem_weighted_l2 := by
    convert u.mem_weighted_l2 using 1
    ext ⟨k, j⟩
    simp only [zero_mul, Real.exp_zero, one_mul, Complex.ofReal_pow,
      Real.rpow_add (spatiotemporalBracket_pos k j), Real.rpow_natCast, Complex.ofReal_mul]
    ring

/-- Joint $C^\infty(\mathbb{R} \times \mathbb{R}^d; \mathbb{R})$ regularity of any compatible
Sobolev family $u(m) \in H^{0, s+m}$ ($m \in \mathbb{N}$) for $s > (\nu + d)/2$. -/
theorem contDiff_quasiPeriodicEval_top {ν d : ℕ} {s : ℝ} (hs : ((ν + d : ℝ) / 2) < s)
    (ω : EuclideanSpace ℝ (Fin ν)) (u : ∀ m : ℕ, BeamSpace ν d 0 (s + (m : ℝ)))
    (hcompat : ∀ (m : ℕ) (p : (Fin ν → ℤ) × (Fin d → ℤ)), (u m).coeff p = (u 0).coeff p) :
    ContDiff ℝ (⊤ : ℕ∞) (quasiPeriodicEval ω (u 0)) := by
  let term : (Fin ν → ℤ) × (Fin d → ℤ) → (ℝ × EuclideanSpace ℝ (Fin d)) → ℂ :=
    fun q tx ↦ (u 0).coeff q * Complex.exp (modePhaseFunctional ω q tx)
  have heq : quasiPeriodicEval ω (u 0) = fun tx ↦ (∑' q, term q tx).re := by
    ext ⟨t, x⟩
    rw [quasiPeriodicEval_def, evalSpace_toTwoPiTorus]
    congr 1; refine tsum_congr fun q ↦ ?_
    dsimp only [term]; rw [modePhaseFunctional_apply]
  rw [heq]
  dsimp only [term]
  refine (Complex.reCLM.contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).comp
    (contDiff_tsum (N := (⊤ : ℕ∞))
      (v := fun m q ↦ (‖ω‖ + 1) ^ m * ‖(shiftBracketSpace m (u m)).coeff q‖)
      (fun q ↦ (contDiff_const (c := (u 0).coeff q)).mul ((modePhaseFunctional ω q).contDiff.cexp))
      (fun m _ ↦ (summable_norm_coeff_space (shiftBracketSpace m (u m))
        (Or.inl ⟨le_rfl, hs⟩)).mul_left _)
      fun m q tx _ ↦ ?_)
  calc ‖iteratedFDeriv ℝ m (fun y ↦ (u 0).coeff q * Complex.exp (modePhaseFunctional ω q y)) tx‖
      ≤ ‖(u 0).coeff q‖ * ‖Complex.exp (modePhaseFunctional ω q tx)‖ *
          ‖modePhaseFunctional ω q‖ ^ m :=
        norm_iteratedFDeriv_exp_clm (modePhaseFunctional ω q) m ((u 0).coeff q) tx
    _ ≤ ‖(u 0).coeff q‖ * 1 * ((‖ω‖ + 1) * spatiotemporalBracket q.1 q.2) ^ m := by
        rw [norm_exp_modePhaseFunctional]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_modePhaseFunctional_le ω q) m)
          (mul_nonneg (norm_nonneg _) zero_le_one)
    _ = (‖ω‖ + 1) ^ m * ‖(shiftBracketSpace m (u m)).coeff q‖ := by
        dsimp only [shiftBracketSpace]
        rw [hcompat m q, mul_pow, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (spatiotemporalBracket_pos q.1 q.2).le m)]
        ring

private lemma evalSpace_eq_re_tsum_toTwoPiTorus {ν d : ℕ} {s : ℝ}
    {ω : EuclideanSpace ℝ (Fin ν)}
    (u : BeamSpace ν d 0 s) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quasiPeriodicEval ω u (t, x) =
      (∑' q : (Fin ν → ℤ) × (Fin d → ℤ),
        u.coeff q * Complex.exp (modePhaseFunctional ω q (t, x))).re := by
  rw [quasiPeriodicEval_def, evalSpace_toTwoPiTorus]
  congr 1; refine tsum_congr fun q ↦ ?_; rw [modePhaseFunctional_apply]

/-- First classical time derivative $\partial_t (u(\omega t, x)) =
((\omega \cdot \nabla_\varphi) u)(\omega t, x)$. -/
theorem hasDerivAt_quasiPeriodicEval_time {ν d : ℕ} {s : ℝ} (hs : ((ν + d : ℝ) / 2) < s)
    (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamSpace ν d 0 (s + 1))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun τ : ℝ ↦ quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u) (τ, x))
      (quasiPeriodicEval ω (omegaDerivSpace ω u) (t, x)) t := by
  let f : (Fin ν → ℤ) × (Fin d → ℤ) → ℝ → ℂ :=
    fun q τ ↦ u.coeff q * Complex.exp (modePhaseFunctional ω q (τ, x))
  let f' : (Fin ν → ℤ) × (Fin d → ℤ) → ℝ → ℂ :=
    fun q τ ↦ (omegaDerivSpace ω u).coeff q * Complex.exp (modePhaseFunctional ω q (τ, x))
  have hf_deriv : ∀ q τ, HasDerivAt (f q) (f' q τ) τ := by
    intro q τ
    have hlin : HasDerivAt (fun r : ℝ ↦ modePhaseFunctional ω q (r, x))
        (Complex.I * (freqPairing q.1 ω.ofLp : ℂ)) τ := by
      have h1 : HasDerivAt (fun r : ℝ ↦
          (freqPairing q.1 ω.ofLp : ℂ) * (r : ℂ) +
            (freqPairing q.2 x.ofLp : ℂ))
          (freqPairing q.1 ω.ofLp : ℂ) τ := by
        simpa using ((Complex.ofRealCLM.hasDerivAt.const_mul (freqPairing q.1 ω.ofLp : ℂ)).add_const
          (freqPairing q.2 x.ofLp : ℂ))
      have heq_fn : (fun r : ℝ ↦ modePhaseFunctional ω q (r, x)) =
          fun r : ℝ ↦ Complex.I * ((freqPairing q.1 ω.ofLp : ℂ) * (r : ℂ) +
            (freqPairing q.2 x.ofLp : ℂ)) := by
        ext r; rw [modePhaseFunctional_apply]
        have hp : freqPairing q.1 (r • ω).ofLp = r * freqPairing q.1 ω.ofLp := by
          simp only [freqPairing_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        rw [hp]; push_cast; ring
      rw [heq_fn]
      simpa [mul_comm] using h1.const_mul Complex.I
    convert (hlin.cexp.const_mul (u.coeff q)) using 1
    dsimp only [f']; rw [coeff_omegaDerivSpace]; ring
  have hsum_bound : Summable fun q : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      ‖(omegaDerivSpace ω u).coeff q‖ :=
    summable_norm_coeff_space (omegaDerivSpace ω u) (Or.inl ⟨le_rfl, hs⟩)
  have hsum_t : Summable fun q ↦ f q t := by
    refine .of_norm <| (summable_norm_coeff_space u (Or.inl ⟨le_rfl, by linarith⟩)).congr fun q ↦ ?_
    dsimp only [f]; rw [norm_mul, norm_exp_modePhaseFunctional, mul_one]
  have htsum_d := hasDerivAt_tsum hsum_bound hf_deriv
    (fun q τ ↦ by dsimp only [f']; rw [norm_mul, norm_exp_modePhaseFunctional, mul_one]) hsum_t t
  have heq1 : (fun τ : ℝ ↦
      quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u) (τ, x)) =
      fun τ ↦ (∑' q, f q τ).re := by
    ext τ; rw [evalSpace_eq_re_tsum_toTwoPiTorus]; rfl
  rw [heq1, evalSpace_eq_re_tsum_toTwoPiTorus]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t htsum_d

/-- Second classical time derivative $\partial_{tt} (u(\omega t, x)) =
((\omega \cdot \nabla_\varphi)^2 u)(\omega t, x)$. -/
theorem hasDerivAt_quasiPeriodicEval_time_sq {ν d : ℕ} {s : ℝ} (hs : ((ν + d : ℝ) / 2) < s)
    (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamSpace ν d 0 (s + 2))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun τ : ℝ ↦ deriv (fun r : ℝ ↦
        quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u) (r, x)) τ)
      (quasiPeriodicEval ω (omegaDerivSqSpace ω u) (t, x)) t := by
  let u12 : BeamSpace ν d 0 ((s + 1) + 1) :=
    inclusionSpace (s' := (s + 1) + 1) le_rfl (by linarith) u
  have h1 : (fun τ : ℝ ↦ deriv (fun r : ℝ ↦
      quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u) (r, x)) τ) =
      fun τ : ℝ ↦ quasiPeriodicEval ω
        (inclusionSpace (s' := s) le_rfl (by linarith)
          (omegaDerivSpace (ρ := 0) (s := s + 1) ω u12)) (τ, x) := by
    ext τ
    have heq_u : (fun r : ℝ ↦
        quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u) (r, x)) =
        fun r : ℝ ↦
          quasiPeriodicEval ω (inclusionSpace (s' := s + 1) le_rfl (by linarith) u12) (r, x) := by
      ext r; rfl
    rw [heq_u]
    exact (hasDerivAt_quasiPeriodicEval_time (by linarith : ((ν + d : ℝ) / 2) < s + 1)
      ω u12 τ x).deriv
  rw [h1]
  have heq_sq : omegaDerivSqSpace ω u =
      omegaDerivSpace (ρ := 0) (s := s) ω (omegaDerivSpace (ρ := 0) (s := s + 1) ω u12) := by
    ext p
    rw [coeff_omegaDerivSqSpace, coeff_omegaDerivSpace, coeff_omegaDerivSpace, Complex.ofReal_pow]
    change -((freqPairing p.1 ω.ofLp : ℂ) ^ 2) * u.coeff p =
      Complex.I * (freqPairing p.1 ω.ofLp : ℂ) *
        (Complex.I * (freqPairing p.1 ω.ofLp : ℂ) * u.coeff p)
    calc -((freqPairing p.1 ω.ofLp : ℂ) ^ 2) * u.coeff p
        = (Complex.I * Complex.I) * (freqPairing p.1 ω.ofLp : ℂ) ^ 2 * u.coeff p := by
            rw [Complex.I_mul_I]; ring
      _ = _ := by ring
  rw [heq_sq]
  exact hasDerivAt_quasiPeriodicEval_time hs ω
    (omegaDerivSpace (ρ := 0) (s := s + 1) ω u12) t x

/-- Directional spatial partial derivative $\partial_{x_i} (u(\omega t, x)) =
(\partial_{x_i} u)(\omega t, x)$. -/
theorem hasDerivAt_quasiPeriodicEval_space {ν d : ℕ} {s : ℝ} (hs : ((ν + d : ℝ) / 2) < s)
    (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamSpace ν d 0 (s + 1))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    HasDerivAt
      (fun r : ℝ ↦ quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u)
        (t, x + r • EuclideanSpace.single i 1))
      (quasiPeriodicEval ω (partialSpace i u) (t, x)) 0 := by
  let f : (Fin ν → ℤ) × (Fin d → ℤ) → ℝ → ℂ :=
    fun q r ↦ u.coeff q *
      Complex.exp (modePhaseFunctional ω q (t, x + r • EuclideanSpace.single i 1))
  let f' : (Fin ν → ℤ) × (Fin d → ℤ) → ℝ → ℂ :=
    fun q r ↦ (partialSpace i u).coeff q *
      Complex.exp (modePhaseFunctional ω q (t, x + r • EuclideanSpace.single i 1))
  have hf_deriv : ∀ q r, HasDerivAt (f q) (f' q r) r := by
    intro q r
    have hlin : HasDerivAt
        (fun τ : ℝ ↦ modePhaseFunctional ω q (t, x + τ • EuclideanSpace.single i 1))
        (Complex.I * (q.2 i : ℂ)) r := by
      have h1 : HasDerivAt
          (fun τ : ℝ ↦ (q.2 i : ℂ) * (τ : ℂ) +
            ((freqPairing q.1 (t • ω).ofLp + freqPairing q.2 x.ofLp : ℝ) : ℂ))
          (q.2 i : ℂ) r := by
        simpa using ((Complex.ofRealCLM.hasDerivAt.const_mul (q.2 i : ℂ)).add_const
          (((freqPairing q.1 (t • ω).ofLp + freqPairing q.2 x.ofLp : ℝ) : ℂ)))
      have heq_fn :
          (fun τ : ℝ ↦ modePhaseFunctional ω q (t, x + τ • EuclideanSpace.single i 1)) =
          fun τ : ℝ ↦ Complex.I * ((q.2 i : ℂ) * (τ : ℂ) +
            ((freqPairing q.1 (t • ω).ofLp + freqPairing q.2 x.ofLp : ℝ) : ℂ)) := by
        ext τ; rw [modePhaseFunctional_apply]
        have hp : freqPairing q.2 (x + τ • EuclideanSpace.single i 1).ofLp =
            freqPairing q.2 x.ofLp + τ * (q.2 i : ℝ) := by
          simp only [freqPairing_def, PiLp.add_apply, PiLp.smul_apply,
            PiLp.ofLp_single, Pi.single_apply, smul_eq_mul]
          have hsum_split :
              (∑ l : Fin d, (q.2 l : ℝ) * (x.ofLp l + τ * if l = i then 1 else 0)) =
              (∑ l : Fin d, (q.2 l : ℝ) * x.ofLp l) +
                ∑ l : Fin d, if l = i then τ * (q.2 i : ℝ) else 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            split_ifs with h
            · subst h; ring
            · ring
          rw [hsum_split, Finset.sum_ite_eq']
          simp
        rw [hp]; push_cast; ring
      rw [heq_fn]
      simpa [mul_comm] using h1.const_mul Complex.I
    convert (hlin.cexp.const_mul (u.coeff q)) using 1
    dsimp only [f']; rw [coeff_partialSpace]; ring
  have hsum_bound : Summable fun q : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      ‖(partialSpace i u).coeff q‖ :=
    summable_norm_coeff_space (partialSpace i u) (Or.inl ⟨le_rfl, hs⟩)
  have hsum_0 : Summable fun q ↦ f q 0 := by
    refine .of_norm <| (summable_norm_coeff_space u (Or.inl ⟨le_rfl, by linarith⟩)).congr fun q ↦ ?_
    dsimp only [f]; rw [norm_mul, norm_exp_modePhaseFunctional, mul_one]
  have htsum_d := hasDerivAt_tsum hsum_bound hf_deriv
    (fun q r ↦ by dsimp only [f']; rw [norm_mul, norm_exp_modePhaseFunctional, mul_one]) hsum_0 0
  have hsum0_eq : (∑' q, f' q 0) =
      ∑' q, (partialSpace i u).coeff q * Complex.exp (modePhaseFunctional ω q (t, x)) := by
    refine tsum_congr fun q ↦ ?_; dsimp only [f']; simp
  have heq1 : (fun r : ℝ ↦
      quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u)
        (t, x + r • EuclideanSpace.single i 1)) =
      fun r ↦ (∑' q, f q r).re := by
    ext r; rw [evalSpace_eq_re_tsum_toTwoPiTorus]; rfl
  rw [heq1, evalSpace_eq_re_tsum_toTwoPiTorus, ← hsum0_eq]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 htsum_d

/-- Second directional spatial partial derivative $\partial_{x_i}^2 (u(\omega t, x)) =
(\partial_{x_i}^2 u)(\omega t, x)$. -/
theorem hasDerivAt_quasiPeriodicEval_space_sq {ν d : ℕ} {s : ℝ} (hs : ((ν + d : ℝ) / 2) < s)
    (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamSpace ν d 0 (s + 2))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    HasDerivAt
      (fun r : ℝ ↦ deriv (fun τ : ℝ ↦
        quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u)
          (t, x + (r + τ) • EuclideanSpace.single i 1)) 0)
      (quasiPeriodicEval ω
        (partialSpace (ρ := 0) (s := s) i
          (partialSpace (ρ := 0) (s := s + 1) i
            (inclusionSpace (s' := (s + 1) + 1) le_rfl (by linarith) u))) (t, x)) 0 := by
  let u12 : BeamSpace ν d 0 ((s + 1) + 1) :=
    inclusionSpace (s' := (s + 1) + 1) le_rfl (by linarith) u
  have h1 : (fun r : ℝ ↦ deriv (fun τ : ℝ ↦
      quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u)
        (t, x + (r + τ) • EuclideanSpace.single i 1)) 0) =
      fun r : ℝ ↦ quasiPeriodicEval ω
        (inclusionSpace (s' := s) le_rfl (by linarith)
          (partialSpace (ρ := 0) (s := s + 1) i u12))
        (t, x + r • EuclideanSpace.single i 1) := by
    ext r
    have hshift : ∀ τ : ℝ, x + (r + τ) • EuclideanSpace.single i 1 =
        (x + r • EuclideanSpace.single i 1) + τ • EuclideanSpace.single i 1 := fun τ ↦ by
      rw [add_smul, add_assoc]
    simp_rw [hshift]
    have heq_u : (fun τ : ℝ ↦
        quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u)
          (t, (x + r • EuclideanSpace.single i 1) + τ • EuclideanSpace.single i 1)) =
        fun τ : ℝ ↦
          quasiPeriodicEval ω (inclusionSpace (s' := s + 1) le_rfl (by linarith) u12)
            (t, (x + r • EuclideanSpace.single i 1) + τ • EuclideanSpace.single i 1) := by
      ext τ; rfl
    rw [heq_u]
    exact (hasDerivAt_quasiPeriodicEval_space (by linarith : ((ν + d : ℝ) / 2) < s + 1)
      ω u12 t (x + r • EuclideanSpace.single i 1) i).deriv
  rw [h1]
  exact hasDerivAt_quasiPeriodicEval_space hs ω
    (partialSpace (ρ := 0) (s := s + 1) i u12) t x i

/-- Classical spatial Laplacian $\Delta_x f(x) = \sum_{i=1}^d \partial_{x_i}^2 f(x)$
on $\mathbb{R}^d$. -/
noncomputable def classicalSpatialLap {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, deriv (fun r : ℝ ↦ deriv (fun τ : ℝ ↦
    f (x + (r + τ) • EuclideanSpace.single i 1)) 0) 0

lemma classicalSpatialLap_def {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    classicalSpatialLap f x =
      ∑ i : Fin d, deriv (fun r : ℝ ↦ deriv (fun τ : ℝ ↦
        f (x + (r + τ) • EuclideanSpace.single i 1)) 0) 0 := rfl

theorem classicalSpatialLap_eq {ν d : ℕ} {s : ℝ} (hs : ((ν + d : ℝ) / 2) < s)
    (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamSpace ν d 0 (s + 2))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    classicalSpatialLap
        (fun y ↦ quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u) (t, y))
        x =
      quasiPeriodicEval ω (spatialLapSpace u) (t, x) := by
  dsimp only [classicalSpatialLap]
  let u12 : BeamSpace ν d 0 ((s + 1) + 1) :=
    inclusionSpace (s' := (s + 1) + 1) le_rfl (by linarith) u
  have hterm : ∀ i : Fin d,
      deriv (fun r : ℝ ↦ deriv (fun τ : ℝ ↦
        quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u)
          (t, x + (r + τ) • EuclideanSpace.single i 1)) 0) 0 =
      quasiPeriodicEval ω
        (partialSpace (ρ := 0) (s := s) i (partialSpace (ρ := 0) (s := s + 1) i u12)) (t, x) :=
    fun i ↦ (hasDerivAt_quasiPeriodicEval_space_sq hs ω u t x i).deriv
  simp_rw [hterm, quasiPeriodicEval_def, evalSpace_def, coeff_spatialLapSpace, spatialFreqSq_def,
    Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_intCast]
  have hsum : ∀ p : (Fin ν → ℤ) × (Fin d → ℤ),
      (-(∑ i : Fin d, (p.2 i : ℂ) ^ 2) * u.coeff p) *
        (torusFourier p.1 (toTwoPiTorus (t • ω)) * torusFourier p.2 (toTwoPiTorus x)) =
      ∑ i : Fin d, ((partialSpace (ρ := 0) (s := s) i
        (partialSpace (ρ := 0) (s := s + 1) i u12)).coeff p *
        (torusFourier p.1 (toTwoPiTorus (t • ω)) * torusFourier p.2 (toTwoPiTorus x))) := by
    intro p
    rw [← Finset.sum_mul]
    congr 1
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [coeff_partialSpace]
    calc -((p.2 i : ℂ) ^ 2) * u.coeff p
        = (Complex.I * Complex.I) * (p.2 i : ℂ) ^ 2 * u.coeff p := by
            rw [Complex.I_mul_I]; ring
      _ = Complex.I * (p.2 i : ℂ) * (Complex.I * (p.2 i : ℂ) * u12.coeff p) := by
            change _ = Complex.I * (p.2 i : ℂ) * (Complex.I * (p.2 i : ℂ) * u.coeff p)
            ring
  simp_rw [hsum]
  rw [Summable.tsum_finsetSum, Complex.re_sum]
  intro i _
  refine .of_norm <| (summable_norm_coeff_space
    (partialSpace (ρ := 0) (s := s) i (partialSpace (ρ := 0) (s := s + 1) i u12))
    (Or.inl ⟨le_rfl, hs⟩)).congr fun p ↦ ?_
  rw [norm_mul, norm_mul, norm_torusFourier, norm_torusFourier, mul_one, mul_one]

/-- Classical spatial biharmonic $\Delta_x^2 f(x) = \Delta_x(\Delta_x f)(x)$ equals
`quasiPeriodicEval ω (spatialBiharmSpace u) (t, x)`. -/
theorem classicalSpatialBiharm_eq {ν d : ℕ} {s : ℝ} (hs : ((ν + d : ℝ) / 2) < s)
    (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamSpace ν d 0 (s + 4))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    classicalSpatialLap (classicalSpatialLap
        (fun y ↦ quasiPeriodicEval ω
          (inclusionSpace (s' := s) le_rfl (by linarith) u) (t, y))) x =
      quasiPeriodicEval ω (spatialBiharmSpace u) (t, x) := by
  let u24 : BeamSpace ν d 0 ((s + 2) + 2) :=
    inclusionSpace (s' := (s + 2) + 2) le_rfl (by linarith) u
  have hlap : classicalSpatialLap
        (fun y ↦ quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u) (t, y)) =
      fun y ↦ quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith)
        (spatialLapSpace (ρ := 0) (s := s + 2) u24)) (t, y) := by
    ext y
    have heq_y : (fun z ↦
        quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u) (t, z)) =
        fun z ↦
          quasiPeriodicEval ω (inclusionSpace (s' := s + 2) le_rfl (by linarith) u24) (t, z) := by
      ext z; rfl
    rw [heq_y]
    exact classicalSpatialLap_eq (by linarith : ((ν + d : ℝ) / 2) < s + 2) ω u24 t y
  rw [hlap]
  have hbih : spatialBiharmSpace u =
      spatialLapSpace (ρ := 0) (s := s) (spatialLapSpace (ρ := 0) (s := s + 2) u24) := by
    ext p
    simp only [coeff_spatialBiharmSpace, coeff_spatialLapSpace, Complex.ofReal_pow]
    change ((spatialFreqSq p.2 : ℂ) ^ 2) * u24.coeff p =
      -((spatialFreqSq p.2 : ℂ)) * (-((spatialFreqSq p.2 : ℂ)) * u24.coeff p)
    ring
  rw [hbih]
  exact classicalSpatialLap_eq hs ω (spatialLapSpace (ρ := 0) (s := s + 2) u24) t x

/-- Spatial Parseval identity on $\mathbb{T}^d$: for every $w \in H^{0, s}$ ($s > (\nu + d)/2$)
and $\varphi \in \mathbb{T}^\nu$, the spatial $L^2(\mathbb{T}^d)$-squared integral
$\int_{\mathbb{T}^d} w(\varphi, x)^2\,\mathrm{d}x$ equals
`evalAngle (spatialInnerAngleFull le_rfl hs_nu w w) φ`. -/
theorem integral_sq_evalSpace_spatial_eq {ν d : ℕ} {s : ℝ}
    (hs : ((ν + d : ℝ) / 2) < s) (hs_nu : (ν : ℝ) / 2 < s)
    (w : BeamSpace ν d 0 s) (φ : TwoPiTorus ν) :
    (∫ x : TwoPiTorus d, (evalSpace w (φ, x)) ^ 2) =
      evalAngle (spatialInnerAngleFull le_rfl hs_nu w w) φ := by
  let coeffW (q : (Fin ν → ℤ) × (Fin d → ℤ)) : ℂ :=
    w.coeff q * torusFourier q.1 φ
  have hsum_w : Summable fun q : (Fin ν → ℤ) × (Fin d → ℤ) ↦ ‖coeffW q‖ := by
    refine (summable_norm_coeff_space w (Or.inl ⟨le_rfl, hs⟩)).congr fun q ↦ ?_
    dsimp only [coeffW]; rw [norm_mul, norm_torusFourier, mul_one]
  have heval_w : ∀ x : TwoPiTorus d,
      ((evalSpace w (φ, x) : ℝ) : ℂ) = ∑' q, coeffW q * torusFourier q.2 x := by
    intro x
    rw [Complex.ext_iff]
    refine ⟨?_, ?_⟩
    · simp [evalSpace_def, coeffW, mul_assoc]
    · simp only [Complex.ofReal_im]
      have h1 : (∑' q, coeffW q * torusFourier q.2 x) =
          ∑' q, w.coeff q * (torusFourier q.1 φ * torusFourier q.2 x) := by
        refine tsum_congr fun q ↦ ?_; dsimp only [coeffW]; ring
      have him0 := evalSpace_series_im_eq_zero w (Or.inl ⟨le_rfl, hs⟩) (φ, x)
      rw [h1]
      exact him0.symm
  let termProd
      (p : ((Fin ν → ℤ) × (Fin d → ℤ)) × ((Fin ν → ℤ) × (Fin d → ℤ)))
      (x : TwoPiTorus d) : ℂ :=
    (coeffW p.1 * coeffW p.2) * (torusFourier p.1.2 x * torusFourier p.2.2 x)
  have hsum_prod_norm :
      Summable fun p : ((Fin ν → ℤ) × (Fin d → ℤ)) × ((Fin ν → ℤ) × (Fin d → ℤ)) ↦
        ‖coeffW p.1 * coeffW p.2‖ := by
    simpa only [norm_mul] using hsum_w.mul_of_nonneg hsum_w
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hsq_eq : ∀ x : TwoPiTorus d,
      ((evalSpace w (φ, x) ^ 2 : ℝ) : ℂ) = ∑' p, termProd p x := by
    intro x
    have h1 : Summable fun q ↦ coeffW q * torusFourier q.2 x :=
      .of_norm <| hsum_w.congr fun q ↦ by
        have hnorm : ‖coeffW q * torusFourier q.2 x‖ = ‖coeffW q‖ := by
          rw [norm_mul, norm_torusFourier, mul_one]
        exact hnorm.symm
    have hprod_x : Summable fun p : ((Fin ν → ℤ) × (Fin d → ℤ)) × ((Fin ν → ℤ) × (Fin d → ℤ)) ↦
        (coeffW p.1 * torusFourier p.1.2 x) * (coeffW p.2 * torusFourier p.2.2 x) :=
      .of_norm <| hsum_prod_norm.congr fun p ↦ by
        have hnorm : ‖(coeffW p.1 * torusFourier p.1.2 x) *
            (coeffW p.2 * torusFourier p.2.2 x)‖ = ‖coeffW p.1 * coeffW p.2‖ := by
          calc ‖(coeffW p.1 * torusFourier p.1.2 x) * (coeffW p.2 * torusFourier p.2.2 x)‖
              = (‖coeffW p.1‖ * ‖torusFourier p.1.2 x‖) *
                  (‖coeffW p.2‖ * ‖torusFourier p.2.2 x‖) := by
                  rw [norm_mul, norm_mul, norm_mul, norm_mul]
            _ = ‖coeffW p.1‖ * ‖coeffW p.2‖ := by
                  rw [norm_torusFourier, norm_torusFourier]; ring
            _ = ‖coeffW p.1 * coeffW p.2‖ := (norm_mul _ _).symm
        exact hnorm.symm
    calc ((evalSpace w (φ, x) ^ 2 : ℝ) : ℂ)
        = ((evalSpace w (φ, x) : ℝ) : ℂ) * ((evalSpace w (φ, x) : ℝ) : ℂ) := by
            push_cast; ring
      _ = (∑' q, coeffW q * torusFourier q.2 x) * (∑' q, coeffW q * torusFourier q.2 x) := by
            rw [heval_w x]
      _ = ∑' p, termProd p x := by
            rw [h1.tsum_mul_tsum h1 hprod_x]
            refine tsum_congr fun p ↦ ?_; dsimp only [termProd]; ring
  have hint_contin : Integrable fun x : TwoPiTorus d ↦ evalSpace w (φ, x) ^ 2 :=
    (((continuous_evalSpace w (Or.inl ⟨le_rfl, hs⟩)).comp
      (continuous_const.prodMk continuous_id)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_eq_re :
      (∫ x : TwoPiTorus d, evalSpace w (φ, x) ^ 2) =
        (∑' p, ∫ x : TwoPiTorus d, termProd p x).re := by
    have hint_c : Integrable (fun x : TwoPiTorus d ↦ ((evalSpace w (φ, x) ^ 2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.integrable_comp hint_contin
    have hre1 : (∫ x : TwoPiTorus d, evalSpace w (φ, x) ^ 2) =
        (∫ x : TwoPiTorus d, ((evalSpace w (φ, x) ^ 2 : ℝ) : ℂ)).re := by
      have hc := Complex.reCLM.integral_comp_comm hint_c
      simp only [Complex.reCLM_apply, Complex.ofReal_re] at hc
      exact hc
    have hint_eq : (∫ x : TwoPiTorus d, ((evalSpace w (φ, x) ^ 2 : ℝ) : ℂ)) =
        ∫ x : TwoPiTorus d, ∑' p, termProd p x :=
      integral_congr_ae (Filter.Eventually.of_forall hsq_eq)
    rw [hre1, hint_eq, integral_tsum (f := termProd)
      (fun p ↦ (continuous_const.mul ((torusFourier p.1.2).continuous.mul
        (torusFourier p.2.2).continuous)).aestronglyMeasurable)]
    have hterm : ∀ p, (∫⁻ x : TwoPiTorus d, ‖termProd p x‖ₑ) =
        ENNReal.ofReal ((2 * Real.pi) ^ d * ‖coeffW p.1 * coeffW p.2‖) := fun p ↦ by
      have hconst : ∀ x : TwoPiTorus d, ‖termProd p x‖ₑ =
          ENNReal.ofReal ‖coeffW p.1 * coeffW p.2‖ := fun x ↦ by
        rw [← ofReal_norm]
        simp [termProd, norm_torusFourier]
      simp_rw [hconst]
      rw [lintegral_const, volume_twoPiTorus_univ, ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_prod_norm.mul_left _)]
    exact ENNReal.ofReal_ne_top
  have hsingle : ∀ p : ((Fin ν → ℤ) × (Fin d → ℤ)) × ((Fin ν → ℤ) × (Fin d → ℤ)),
      (∫ x : TwoPiTorus d, termProd p x) =
        if p.1.2 + p.2.2 = 0 then
          (((2 * Real.pi) ^ d : ℝ) : ℂ) * (coeffW p.1 * coeffW p.2)
        else 0 := by
    intro p
    dsimp only [termProd]
    have hmul : (fun x : TwoPiTorus d ↦ torusFourier p.1.2 x * torusFourier p.2.2 x) =
        torusFourier (p.1.2 + p.2.2) := by ext x; rw [torusFourier_add]
    rw [integral_const_mul, hmul, integral_torusFourier]
    split_ifs
    · simp [mul_comm]
    · simp
  let emb : (Fin ν → ℤ) × ((Fin ν → ℤ) × (Fin d → ℤ)) →
      ((Fin ν → ℤ) × (Fin d → ℤ)) × ((Fin ν → ℤ) × (Fin d → ℤ)) :=
    fun r ↦ ((r.1 - r.2.1, r.2.2), (r.2.1, -r.2.2))
  have hemb_inj : Function.Injective emb := by
    rintro ⟨k₁, l₁, j₁⟩ ⟨k₂, l₂, j₂⟩ h
    simp only [emb, Prod.mk.injEq, neg_inj] at h
    rcases h with ⟨⟨hk, hj⟩, hl, _⟩
    subst hl hj
    exact Prod.ext (sub_left_inj.mp hk) rfl
  have hint_rew : (∑' p, ∫ x : TwoPiTorus d, termProd p x) =
      ∑' r : (Fin ν → ℤ) × ((Fin ν → ℤ) × (Fin d → ℤ)),
        (((2 * Real.pi) ^ d : ℝ) : ℂ) *
          ((w.coeff (r.1 - r.2.1, r.2.2) * w.coeff (r.2.1, -r.2.2)) * torusFourier r.1 φ) := by
    simp_rw [hsingle]
    rw [← hemb_inj.tsum_eq]
    · refine tsum_congr fun ⟨k, l, j⟩ ↦ ?_
      simp only [emb, add_neg_cancel, ↓reduceIte, coeffW]
      have htf : torusFourier (k - l) φ * torusFourier l φ = torusFourier k φ := by
        rw [← torusFourier_add, sub_add_cancel]
      calc (((2 * Real.pi) ^ d : ℝ) : ℂ) *
              ((w.coeff (k - l, j) * torusFourier (k - l) φ) *
                (w.coeff (l, -j) * torusFourier l φ))
          = (((2 * Real.pi) ^ d : ℝ) : ℂ) *
              ((w.coeff (k - l, j) * w.coeff (l, -j)) *
                (torusFourier (k - l) φ * torusFourier l φ)) := by ring
        _ = _ := by rw [htf]
    · rintro ⟨⟨k₁, j₁⟩, ⟨l, j₂⟩⟩ hp
      simp only [Function.mem_support, ne_eq] at hp
      have hj : j₁ + j₂ = 0 := by
        by_contra hne; apply hp; simp [hne]
      refine Set.mem_range.mpr ⟨⟨k₁ + l, l, j₁⟩, ?_⟩
      simp only [emb, add_sub_cancel_right, eq_neg_of_add_eq_zero_right hj]
  have hsum_r :
      Summable fun r : (Fin ν → ℤ) × ((Fin ν → ℤ) × (Fin d → ℤ)) ↦
        (((2 * Real.pi) ^ d : ℝ) : ℂ) *
          ((w.coeff (r.1 - r.2.1, r.2.2) * w.coeff (r.2.1, -r.2.2)) * torusFourier r.1 φ) := by
    have hcomp := (Summable.of_norm hsum_prod_norm).comp_injective hemb_inj
    refine (hcomp.mul_left (((2 * Real.pi) ^ d : ℝ) : ℂ)).congr fun ⟨k, l, j⟩ ↦ ?_
    dsimp only [Function.comp_apply, emb, coeffW]
    have htf : torusFourier (k - l) φ * torusFourier l φ = torusFourier k φ := by
      rw [← torusFourier_add, sub_add_cancel]
    calc (((2 * Real.pi) ^ d : ℝ) : ℂ) *
            ((w.coeff (k - l, j) * torusFourier (k - l) φ) *
              (w.coeff (l, -j) * torusFourier l φ))
        = (((2 * Real.pi) ^ d : ℝ) : ℂ) *
            ((w.coeff (k - l, j) * w.coeff (l, -j)) *
              (torusFourier (k - l) φ * torusFourier l φ)) := by ring
      _ = _ := by rw [htf]
  rw [hint_eq_re, hint_rew, evalAngle_def]
  congr 1
  rw [hsum_r.tsum_prod]
  refine tsum_congr fun k ↦ ?_
  rw [coeff_spatialInnerAngleFull, mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
  refine tsum_congr fun ⟨l, j⟩ ↦ ?_
  push_cast; ring

/-- Pointwise nonnegativity of the diagonal spatial inner product `spatialInnerAngleFull w w`
at every $\varphi \in \mathbb{T}^\nu$. -/
theorem evalAngle_spatialInnerAngleFull_nonneg {ν d : ℕ} {s : ℝ}
    (hs : ((ν + d : ℝ) / 2) < s) (hs_nu : (ν : ℝ) / 2 < s)
    (w : BeamSpace ν d 0 s) (φ : TwoPiTorus ν) :
    0 ≤ evalAngle (spatialInnerAngleFull le_rfl hs_nu w w) φ := by
  rw [← integral_sq_evalSpace_spatial_eq hs hs_nu w φ]
  exact integral_nonneg fun _ ↦ sq_nonneg _

lemma evalSpace_add {ν d : ℕ} {ρ s : ℝ}
    (hreg : (0 ≤ ρ ∧ ((ν + d : ℝ) / 2) < s) ∨ (0 < ρ ∧ 0 ≤ s))
    (u w : BeamSpace ν d ρ s) (p : TwoPiTorus ν × TwoPiTorus d) :
    evalSpace (u + w) p = evalSpace u p + evalSpace w p := by
  have hu : Summable fun q : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      u.coeff q * (torusFourier q.1 p.1 * torusFourier q.2 p.2) :=
    .of_norm <| (summable_norm_coeff_space u hreg).congr fun q ↦ by
      rw [norm_mul, norm_mul, norm_torusFourier, norm_torusFourier, mul_one, mul_one]
  have hw : Summable fun q : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      w.coeff q * (torusFourier q.1 p.1 * torusFourier q.2 p.2) :=
    .of_norm <| (summable_norm_coeff_space w hreg).congr fun q ↦ by
      rw [norm_mul, norm_mul, norm_torusFourier, norm_torusFourier, mul_one, mul_one]
  simp only [evalSpace_def, BeamSpace.coeff_add, add_mul]
  rw [hu.tsum_add hw, Complex.add_re]

lemma evalSpace_smul {ν d : ℕ} {ρ s : ℝ} (c : ℝ)
    (u : BeamSpace ν d ρ s) (p : TwoPiTorus ν × TwoPiTorus d) :
    evalSpace (c • u) p = c * evalSpace u p := by
  simp only [evalSpace_def, BeamSpace.coeff_smul, mul_assoc, tsum_mul_left,
    Complex.re_ofReal_mul]

lemma evalSpace_sub {ν d : ℕ} {ρ s : ℝ}
    (hreg : (0 ≤ ρ ∧ ((ν + d : ℝ) / 2) < s) ∨ (0 < ρ ∧ 0 ≤ s))
    (u w : BeamSpace ν d ρ s) (p : TwoPiTorus ν × TwoPiTorus d) :
    evalSpace (u - w) p = evalSpace u p - evalSpace w p := by
  have h1 := evalSpace_add hreg (u - w) w p
  rw [sub_add_cancel] at h1
  linarith

lemma evalSpace_mulAngleSpace {ν d : ℕ} {s : ℝ}
    (hs_nu : (ν : ℝ) / 2 < s) (hs_full : ((ν + d : ℝ) / 2) < s)
    (b : BeamAngleSpace ν 0 s) (w : BeamSpace ν d 0 s)
    (p : TwoPiTorus ν × TwoPiTorus d) :
    evalSpace (mulAngleSpace le_rfl hs_nu b w) p = evalAngle b p.1 * evalSpace w p := by
  have hreal_b :
      ((evalAngle b p.1 : ℝ) : ℂ) = ∑' l : Fin ν → ℤ, b.coeff l * torusFourier l p.1 := by
    rw [Complex.ext_iff]
    refine ⟨rfl, (evalAngle_series_im_eq_zero b (Or.inl ⟨le_rfl, hs_nu⟩) p.1).symm⟩
  have hreal_w :
      ((evalSpace w p : ℝ) : ℂ) =
        ∑' q : (Fin ν → ℤ) × (Fin d → ℤ),
          w.coeff q * (torusFourier q.1 p.1 * torusFourier q.2 p.2) := by
    rw [Complex.ext_iff]
    refine ⟨rfl, (evalSpace_series_im_eq_zero w (Or.inl ⟨le_rfl, hs_full⟩) p).symm⟩
  have hsum_b : Summable fun l : Fin ν → ℤ ↦ ‖b.coeff l * torusFourier l p.1‖ :=
    (summable_norm_coeff_angle b (Or.inl ⟨le_rfl, hs_nu⟩)).congr fun l ↦ by
      rw [norm_mul, norm_torusFourier, mul_one]
  have hsum_w : Summable fun q : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      ‖w.coeff q * (torusFourier q.1 p.1 * torusFourier q.2 p.2)‖ :=
    (summable_norm_coeff_space w (Or.inl ⟨le_rfl, hs_full⟩)).congr fun q ↦ by
      rw [norm_mul, norm_mul, norm_torusFourier, norm_torusFourier, mul_one, mul_one]
  have hprod_norm :
      Summable fun r : (Fin ν → ℤ) × ((Fin ν → ℤ) × (Fin d → ℤ)) ↦
        ‖(b.coeff r.1 * torusFourier r.1 p.1) *
          (w.coeff r.2 * (torusFourier r.2.1 p.1 * torusFourier r.2.2 p.2))‖ := by
    simpa only [norm_mul] using hsum_b.mul_of_nonneg hsum_w
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  let shear : (Fin ν → ℤ) × ((Fin ν → ℤ) × (Fin d → ℤ)) ≃
      (Fin ν → ℤ) × ((Fin ν → ℤ) × (Fin d → ℤ)) :=
    { toFun := fun ⟨l, m, j⟩ ↦ (l + m, l, j)
      invFun := fun ⟨k, l, j⟩ ↦ (l, k - l, j)
      left_inv := fun ⟨l, m, j⟩ ↦ by simp
      right_inv := fun ⟨k, l, j⟩ ↦ by simp }
  have hsum_shear :
      Summable fun r : (Fin ν → ℤ) × ((Fin ν → ℤ) × (Fin d → ℤ)) ↦
        (b.coeff r.2.1 * w.coeff (r.1 - r.2.1, r.2.2)) *
          (torusFourier r.1 p.1 * torusFourier r.2.2 p.2) := by
    have hcomp := (Summable.of_norm hprod_norm).comp_injective shear.symm.injective
    refine hcomp.congr fun ⟨k, l, j⟩ ↦ ?_
    dsimp only [Function.comp_apply, shear]
    have htf : torusFourier l p.1 * torusFourier (k - l) p.1 = torusFourier k p.1 := by
      rw [← torusFourier_add, add_sub_cancel]
    calc (b.coeff l * torusFourier l p.1) *
            (w.coeff (k - l, j) * (torusFourier (k - l) p.1 * torusFourier j p.2))
        = (b.coeff l * w.coeff (k - l, j)) *
            ((torusFourier l p.1 * torusFourier (k - l) p.1) * torusFourier j p.2) := by ring
      _ = _ := by rw [htf]
  have hshear_eq :
      (∑' r : (Fin ν → ℤ) × ((Fin ν → ℤ) × (Fin d → ℤ)),
        (b.coeff r.1 * torusFourier r.1 p.1) *
          (w.coeff r.2 * (torusFourier r.2.1 p.1 * torusFourier r.2.2 p.2))) =
      ∑' r : (Fin ν → ℤ) × ((Fin ν → ℤ) × (Fin d → ℤ)),
        (b.coeff r.2.1 * w.coeff (r.1 - r.2.1, r.2.2)) *
          (torusFourier r.1 p.1 * torusFourier r.2.2 p.2) := by
    rw [← shear.symm.tsum_eq]
    refine tsum_congr fun ⟨k, l, j⟩ ↦ ?_
    dsimp only [shear]
    have htf : torusFourier l p.1 * torusFourier (k - l) p.1 = torusFourier k p.1 := by
      rw [← torusFourier_add, add_sub_cancel]
    calc (b.coeff l * torusFourier l p.1) *
            (w.coeff (k - l, j) * (torusFourier (k - l) p.1 * torusFourier j p.2))
        = (b.coeff l * w.coeff (k - l, j)) *
            ((torusFourier l p.1 * torusFourier (k - l) p.1) * torusFourier j p.2) := by ring
      _ = _ := by rw [htf]
  have hcomplex :
      ((evalAngle b p.1 * evalSpace w p : ℝ) : ℂ) =
        ∑' q : (Fin ν → ℤ) × (Fin d → ℤ),
          (mulAngleSpace le_rfl hs_nu b w).coeff q *
            (torusFourier q.1 p.1 * torusFourier q.2 p.2) := by
    calc ((evalAngle b p.1 * evalSpace w p : ℝ) : ℂ)
        = ((evalAngle b p.1 : ℝ) : ℂ) * ((evalSpace w p : ℝ) : ℂ) := by push_cast; ring
      _ = (∑' l : Fin ν → ℤ, b.coeff l * torusFourier l p.1) *
            (∑' q : (Fin ν → ℤ) × (Fin d → ℤ),
              w.coeff q * (torusFourier q.1 p.1 * torusFourier q.2 p.2)) := by
            rw [hreal_b, hreal_w]
      _ = ∑' r : (Fin ν → ℤ) × ((Fin ν → ℤ) × (Fin d → ℤ)),
            (b.coeff r.1 * torusFourier r.1 p.1) *
              (w.coeff r.2 * (torusFourier r.2.1 p.1 * torusFourier r.2.2 p.2)) :=
            Summable.tsum_mul_tsum (.of_norm hsum_b) (.of_norm hsum_w) (.of_norm hprod_norm)
      _ = ∑' r : (Fin ν → ℤ) × ((Fin ν → ℤ) × (Fin d → ℤ)),
            (b.coeff r.2.1 * w.coeff (r.1 - r.2.1, r.2.2)) *
              (torusFourier r.1 p.1 * torusFourier r.2.2 p.2) := hshear_eq
      _ = ∑' k : Fin ν → ℤ, ∑' m : (Fin ν → ℤ) × (Fin d → ℤ),
            (b.coeff m.1 * w.coeff (k - m.1, m.2)) *
              (torusFourier k p.1 * torusFourier m.2 p.2) := hsum_shear.tsum_prod
      _ = ∑' k : Fin ν → ℤ, ∑' j : Fin d → ℤ, ∑' l : Fin ν → ℤ,
            (b.coeff l * w.coeff (k - l, j)) *
              (torusFourier k p.1 * torusFourier j p.2) := by
            refine tsum_congr fun k ↦ ?_
            rw [← (Equiv.prodComm (Fin ν → ℤ) (Fin d → ℤ)).symm.tsum_eq]
            have hinner : Summable fun m : (Fin d → ℤ) × (Fin ν → ℤ) ↦
                (b.coeff m.2 * w.coeff (k - m.2, m.1)) *
                  (torusFourier k p.1 * torusFourier m.1 p.2) := by
              have hrow := hsum_shear.prod_factor k
              exact hrow.comp_injective (Equiv.prodComm (Fin ν → ℤ) (Fin d → ℤ)).symm.injective
            exact hinner.tsum_prod
      _ = ∑' q : (Fin ν → ℤ) × (Fin d → ℤ),
            (mulAngleSpace le_rfl hs_nu b w).coeff q *
              (torusFourier q.1 p.1 * torusFourier q.2 p.2) := by
            have houter : Summable fun q : (Fin ν → ℤ) × (Fin d → ℤ) ↦
                (mulAngleSpace le_rfl hs_nu b w).coeff q *
                  (torusFourier q.1 p.1 * torusFourier q.2 p.2) :=
              .of_norm <| (summable_norm_coeff_space (mulAngleSpace le_rfl hs_nu b w)
                (Or.inl ⟨le_rfl, hs_full⟩)).congr fun q ↦ by
                rw [norm_mul, norm_mul, norm_torusFourier, norm_torusFourier, mul_one, mul_one]
            rw [houter.tsum_prod]
            refine tsum_congr fun k ↦ tsum_congr fun j ↦ ?_
            rw [coeff_mulAngleSpace, tsum_mul_right]
  simpa [evalSpace_def] using (congr_arg Complex.re hcomplex).symm

/-- `evalAngle` on `BeamAngleSpace` coincides with `evalSpace` of `angleLift (d := 0)`. -/
lemma evalSpace_angleLift_zero_dim {ν : ℕ} {ρ s : ℝ} (a : BeamAngleSpace ν ρ s)
    (φ : TwoPiTorus ν) (x : TwoPiTorus 0) :
    evalSpace (angleLift (d := 0) a) (φ, x) = evalAngle a φ := by
  rw [evalSpace_def, evalAngle_def]
  congr 1
  have hinj : Function.Injective (fun k : Fin ν → ℤ ↦ (k, (0 : Fin 0 → ℤ))) :=
    fun _ _ h ↦ (Prod.mk.inj h).1
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun k ↦ ?_
    have htf0 : torusFourier (0 : Fin 0 → ℤ) x = 1 := by simp [torusFourier_apply]
    rw [coeff_angleLift_zero, htf0, mul_one]
  · rintro ⟨k, j⟩ _
    exact Set.mem_range.mpr ⟨k, Prod.ext rfl (Subsingleton.elim 0 j)⟩

lemma evalAngle_add {ν : ℕ} {ρ s : ℝ}
    (hreg : (0 ≤ ρ ∧ (ν : ℝ) / 2 < s) ∨ (0 < ρ ∧ 0 ≤ s))
    (u w : BeamAngleSpace ν ρ s) (φ : TwoPiTorus ν) :
    evalAngle (u + w) φ = evalAngle u φ + evalAngle w φ := by
  have hreg0 : (0 ≤ ρ ∧ ((ν + (0 : ℕ) : ℝ) / 2) < s) ∨ (0 < ρ ∧ 0 ≤ s) := by simpa using hreg
  rw [← evalSpace_angleLift_zero_dim _ φ 0, map_add, evalSpace_add hreg0,
    evalSpace_angleLift_zero_dim, evalSpace_angleLift_zero_dim]

lemma evalAngle_smul {ν : ℕ} {ρ s : ℝ} (c : ℝ) (u : BeamAngleSpace ν ρ s) (φ : TwoPiTorus ν) :
    evalAngle (c • u) φ = c * evalAngle u φ := by
  rw [← evalSpace_angleLift_zero_dim _ φ 0, map_smul, evalSpace_smul, evalSpace_angleLift_zero_dim]

lemma evalAngle_sub {ν : ℕ} {ρ s : ℝ}
    (hreg : (0 ≤ ρ ∧ (ν : ℝ) / 2 < s) ∨ (0 < ρ ∧ 0 ≤ s))
    (u w : BeamAngleSpace ν ρ s) (φ : TwoPiTorus ν) :
    evalAngle (u - w) φ = evalAngle u φ - evalAngle w φ := by
  have hreg0 : (0 ≤ ρ ∧ ((ν + (0 : ℕ) : ℝ) / 2) < s) ∨ (0 < ρ ∧ 0 ≤ s) := by simpa using hreg
  rw [← evalSpace_angleLift_zero_dim _ φ 0, map_sub, evalSpace_sub hreg0,
    evalSpace_angleLift_zero_dim, evalSpace_angleLift_zero_dim]

lemma evalAngle_mulAngle {ν : ℕ} {s : ℝ} (hs_nu : (ν : ℝ) / 2 < s)
    (b a : BeamAngleSpace ν 0 s) (φ : TwoPiTorus ν) :
    evalAngle (mulAngle le_rfl hs_nu b a) φ = evalAngle b φ * evalAngle a φ := by
  have hs0 : ((ν + (0 : ℕ) : ℝ) / 2) < s := by simpa using hs_nu
  have hlift : angleLift (d := 0) (mulAngle le_rfl hs_nu b a) =
      mulAngleSpace le_rfl hs_nu b (angleLift (d := 0) a) := by
    ext ⟨k, j⟩
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    rw [coeff_angleLift_zero, coeff_mulAngle, coeff_mulAngleSpace, ← (Equiv.subLeft k).tsum_eq]
    refine tsum_congr fun l ↦ ?_
    rw [Equiv.subLeft_apply, sub_sub_cancel, coeff_angleLift_zero]
  rw [← evalSpace_angleLift_zero_dim _ φ 0, hlift, evalSpace_mulAngleSpace hs_nu hs0,
    evalSpace_angleLift_zero_dim]

/-- Parseval identity for the instantaneous plate energy on $\mathbb{T}^d$: for every
$u \in H^{0, s+2}$ ($s > (\nu + d)/2$) and $\varphi \in \mathbb{T}^\nu$,
$\lambda \int_{\mathbb{T}^d} |\Delta u(\varphi, x)|^2\,\mathrm{d}x +
\int_{\mathbb{T}^d} |(\omega \cdot \nabla_\varphi) u(\varphi, x)|^2\,\mathrm{d}x$
equals `evalAngle (energyAngleFull le_rfl hs_nu lam ω u) φ`. -/
theorem integral_energy_eq_energyAngleFull {ν d : ℕ} {s : ℝ}
    (hs : ((ν + d : ℝ) / 2) < s) (hs_nu : (ν : ℝ) / 2 < s)
    (lam : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamSpace ν d 0 (s + 2)) (φ : TwoPiTorus ν) :
    lam * (∫ x : TwoPiTorus d, (evalSpace (spatialLapSpace u) (φ, x)) ^ 2) +
      (∫ x : TwoPiTorus d,
        (evalSpace (omegaDerivSpace (s := s) ω
          (inclusionSpace (s' := s + 1) le_rfl (by linarith) u)) (φ, x)) ^ 2) =
    evalAngle (energyAngleFull le_rfl hs_nu lam ω u) φ := by
  rw [energyAngleFull_def, evalAngle_add (Or.inl ⟨le_rfl, hs_nu⟩), evalAngle_smul,
    integral_sq_evalSpace_spatial_eq hs hs_nu (spatialLapSpace u) φ,
    integral_sq_evalSpace_spatial_eq hs hs_nu
      (omegaDerivSpace (s := s) ω (inclusionSpace (s' := s + 1) le_rfl (by linarith) u)) φ]

/-- Pointwise nonnegativity of `evalAngle (energyAngleFull le_rfl hs_nu lam ω u) φ` whenever
$\lambda \ge 0$. -/
theorem evalAngle_energyAngleFull_nonneg {ν d : ℕ} {s : ℝ}
    (hs : ((ν + d : ℝ) / 2) < s) (hs_nu : (ν : ℝ) / 2 < s)
    {lam : ℝ} (hlam : 0 ≤ lam) (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamSpace ν d 0 (s + 2)) (φ : TwoPiTorus ν) :
    0 ≤ evalAngle (energyAngleFull le_rfl hs_nu lam ω u) φ := by
  rw [← integral_energy_eq_energyAngleFull hs hs_nu lam ω u φ]
  exact add_nonneg (mul_nonneg hlam (integral_nonneg fun _ ↦ sq_nonneg _))
    (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Classical companion to `integral_energy_eq_energyAngleFull` along the quasi-periodic
trajectory $\varphi = \omega t$: expresses the instantaneous energy directly via
`classicalSpatialLap` and the classical time derivative $\partial_t u_{\mathrm{cl}}$. -/
theorem integral_classical_energy_eq_energyAngleFull {ν d : ℕ} {s : ℝ}
    (hs : ((ν + d : ℝ) / 2) < s) (hs_nu : (ν : ℝ) / 2 < s)
    (lam : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamSpace ν d 0 (s + 2)) (t : ℝ) :
    let u_cl : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun τ z ↦ quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u) (τ, z)
    lam * (∫ y : TwoPiTorus d,
        (classicalSpatialLap (u_cl t)
          (WithLp.toLp 2 (fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ)))) ^ 2) +
      (∫ y : TwoPiTorus d,
        (deriv (fun r : ℝ ↦ u_cl r
          (WithLp.toLp 2 (fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ)))) t) ^ 2) =
    evalAngle (energyAngleFull le_rfl hs_nu lam ω u) (toTwoPiTorus (t • ω)) := by
  dsimp only
  have hrep : ∀ y : TwoPiTorus d,
      toTwoPiTorus
          (WithLp.toLp 2 (fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ))) = y := by
    intro y; ext l; simp only [toTwoPiTorus_apply]; exact AddCircle.coe_equivIco
  have hlap_y : ∀ y : TwoPiTorus d,
      classicalSpatialLap
          (fun z ↦ quasiPeriodicEval ω
            (inclusionSpace (s' := s) le_rfl (by linarith) u) (t, z))
          (WithLp.toLp 2 (fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ))) =
        evalSpace (spatialLapSpace u) (toTwoPiTorus (t • ω), y) := fun y ↦ by
    rw [classicalSpatialLap_eq hs ω u t _, quasiPeriodicEval_def, hrep y]
  have hdt_y : ∀ y : TwoPiTorus d,
      deriv (fun r : ℝ ↦ quasiPeriodicEval ω
          (inclusionSpace (s' := s) le_rfl (by linarith) u)
          (r, WithLp.toLp 2 (fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ)))) t =
        evalSpace (omegaDerivSpace (s := s) ω
            (inclusionSpace (s' := s + 1) le_rfl (by linarith) u))
          (toTwoPiTorus (t • ω), y) := fun y ↦ by
    let u₁ : BeamSpace ν d 0 (s + 1) := inclusionSpace (s' := s + 1) le_rfl (by linarith) u
    have hfn : (fun r : ℝ ↦ quasiPeriodicEval ω
          (inclusionSpace (s' := s) le_rfl (by linarith) u)
          (r, WithLp.toLp 2 (fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ)))) =
        fun r : ℝ ↦ quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u₁)
          (r, WithLp.toLp 2 (fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ))) := by
      ext r; rfl
    rw [hfn, (hasDerivAt_quasiPeriodicEval_time hs ω u₁ t _).deriv, quasiPeriodicEval_def, hrep y]
  simp_rw [hlap_y, hdt_y]
  exact integral_energy_eq_energyAngleFull hs hs_nu lam ω u (toTwoPiTorus (t • ω))

lemma torusFourier_apply_add {m : ℕ} (k : Fin m → ℤ) (φ θ : TwoPiTorus m) :
    torusFourier k (φ + θ) = torusFourier k φ * torusFourier k θ := by
  simp only [torusFourier_apply, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, fourier_apply,
    fourier_apply]

/-- Norm-preserving angle translation on `BeamSpace ν d 0 s`. -/
noncomputable def translateAngleSpace {ν d : ℕ} {s : ℝ} (φ₀ : TwoPiTorus ν)
    (u : BeamSpace ν d 0 s) : BeamSpace ν d 0 s where
  coeff q := u.coeff q * torusFourier q.1 φ₀
  conj_symm k j := by
    rw [u.conj_symm k j, torusFourier_neg, star_mul', mul_comm]
  mem_weighted_l2 := u.mem_weighted_l2.mono' fun q ↦ by
    simp only [norm_mul, norm_torusFourier, mul_one, le_rfl]

@[simp, grind =]
lemma coeff_translateAngleSpace {ν d : ℕ} {s : ℝ} (φ₀ : TwoPiTorus ν)
    (u : BeamSpace ν d 0 s) (q : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (translateAngleSpace φ₀ u).coeff q = u.coeff q * torusFourier q.1 φ₀ := rfl

lemma evalSpace_translateAngleSpace {ν d : ℕ} {s : ℝ} (φ₀ : TwoPiTorus ν)
    (u : BeamSpace ν d 0 s) (θ : TwoPiTorus ν) (x : TwoPiTorus d) :
    evalSpace (translateAngleSpace φ₀ u) (θ, x) = evalSpace u (φ₀ + θ, x) := by
  simp only [evalSpace_def, coeff_translateAngleSpace, torusFourier_apply_add]
  congr 1; exact tsum_congr fun _ ↦ by ring

/-- Directional time derivative along an arbitrary shifted torus trajectory
$\tau \mapsto (\varphi_0 + \tau \omega, x)$. -/
theorem hasDerivAt_evalSpace_traj {ν d : ℕ} {s : ℝ} (hs : ((ν + d : ℝ) / 2) < s)
    (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamSpace ν d 0 (s + 1))
    (φ₀ : TwoPiTorus ν) (x : TwoPiTorus d) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ evalSpace (inclusionSpace (s' := s) le_rfl (by linarith) u)
        (φ₀ + toTwoPiTorus (τ • ω), x))
      (evalSpace (omegaDerivSpace ω u) (φ₀ + toTwoPiTorus (t • ω), x)) t := by
  obtain ⟨x_euc, rfl⟩ := surjective_toTwoPiTorus d x
  have hd := hasDerivAt_quasiPeriodicEval_time hs ω (translateAngleSpace φ₀ u) t x_euc
  have hfn : (fun τ : ℝ ↦ quasiPeriodicEval ω
      (inclusionSpace (s' := s) le_rfl (by linarith) (translateAngleSpace φ₀ u)) (τ, x_euc)) =
      fun τ : ℝ ↦ evalSpace (inclusionSpace (s' := s) le_rfl (by linarith) u)
        (φ₀ + toTwoPiTorus (τ • ω), toTwoPiTorus x_euc) := by
    ext τ
    rw [quasiPeriodicEval_def, ← evalSpace_translateAngleSpace]
    rfl
  have hval : quasiPeriodicEval ω (omegaDerivSpace ω (translateAngleSpace φ₀ u)) (t, x_euc) =
      evalSpace (omegaDerivSpace ω u) (φ₀ + toTwoPiTorus (t • ω), toTwoPiTorus x_euc) := by
    have hcomm : omegaDerivSpace ω (translateAngleSpace φ₀ u) =
        translateAngleSpace φ₀ (omegaDerivSpace ω u) := by
      ext q; simp [coeff_translateAngleSpace, mul_assoc]
    rw [quasiPeriodicEval_def, hcomm, evalSpace_translateAngleSpace]
  rwa [hfn, hval] at hd

/-- Directional time derivative of `evalAngle` along $\tau \mapsto \varphi_0 + \tau \omega$. -/
theorem hasDerivAt_evalAngle_traj {ν : ℕ} {s : ℝ} (hs : (ν : ℝ) / 2 < s)
    (ω : EuclideanSpace ℝ (Fin ν)) (a : BeamAngleSpace ν 0 (s + 1))
    (φ₀ : TwoPiTorus ν) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ evalAngle (inclusionAngle (s' := s) le_rfl (by linarith) a)
        (φ₀ + toTwoPiTorus (τ • ω)))
      (evalAngle (omegaDerivAngle ω a) (φ₀ + toTwoPiTorus (t • ω))) t := by
  have hs0 : ((ν + (0 : ℕ) : ℝ) / 2) < s := by simpa using hs
  have hd := hasDerivAt_evalSpace_traj hs0 ω (angleLift (d := 0) a) φ₀ 0 t
  have hfn : (fun τ : ℝ ↦ evalSpace
      (inclusionSpace (s' := s) le_rfl (by linarith) (angleLift (d := 0) a))
      (φ₀ + toTwoPiTorus (τ • ω), 0)) =
      fun τ : ℝ ↦ evalAngle (inclusionAngle (s' := s) le_rfl (by linarith) a)
        (φ₀ + toTwoPiTorus (τ • ω)) := by
    ext τ
    have hinc : inclusionSpace (s' := s) le_rfl (by linarith) (angleLift (d := 0) a) =
        angleLift (d := 0) (inclusionAngle (s' := s) le_rfl (by linarith) a) := by
      ext ⟨k, j⟩; have hj : j = 0 := Subsingleton.elim j 0; subst hj; rfl
    rw [hinc, evalSpace_angleLift_zero_dim]
  have hval : evalSpace (omegaDerivSpace ω (angleLift (d := 0) a))
      (φ₀ + toTwoPiTorus (t • ω), 0) =
      evalAngle (omegaDerivAngle ω a) (φ₀ + toTwoPiTorus (t • ω)) := by
    have hcomm : omegaDerivSpace ω (angleLift (d := 0) a) =
        angleLift (d := 0) (omegaDerivAngle ω a) := by
      ext ⟨k, j⟩
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      rw [coeff_omegaDerivSpace, coeff_angleLift_zero, coeff_angleLift_zero, coeff_omegaDerivAngle]
    rw [hcomm, evalSpace_angleLift_zero_dim]
  rwa [hfn, hval] at hd

private lemma freqPairing_sub_left {m : ℕ} (a b : Fin m → ℤ) (v : Fin m → ℝ) :
    freqPairing (a - b) v = freqPairing a v - freqPairing b v := by
  simp only [freqPairing_def, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

/-- **Bohr Time-Averaging Uniqueness Bridge**: If $\omega \in \mathbb{R}^\nu$ is non-resonant
($\omega \cdot k \ne 0$ for all $k \ne 0$) and $R \in H^{0, s}$ ($s > (\nu + d)/2$) vanishes
pointwise along the quasi-periodic orbit $(t, x) \mapsto (\omega t, x)$, then $R = 0$ in
$H^{0, s}$. -/
theorem eq_zero_of_quasiPeriodicEval_eq_zero {ν d : ℕ} {s : ℝ} (hs : ((ν + d : ℝ) / 2) < s)
    {ω : EuclideanSpace ℝ (Fin ν)} (hnr : ∀ k : Fin ν → ℤ, k ≠ 0 → freqPairing k ω.ofLp ≠ 0)
    (R : BeamSpace ν d 0 s)
    (hzero : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)), quasiPeriodicEval ω R (t, x) = 0) :
    R = 0 := by
  have hsum_R : Summable fun q : (Fin ν → ℤ) × (Fin d → ℤ) ↦ ‖R.coeff q‖ :=
    summable_norm_coeff_space R (Or.inl ⟨le_rfl, hs⟩)
  have hseries_zero : ∀ (t : ℝ) (x : TwoPiTorus d),
      (∑' q : (Fin ν → ℤ) × (Fin d → ℤ),
        R.coeff q * (torusFourier q.1 (toTwoPiTorus (t • ω)) * torusFourier q.2 x)) = 0 := by
    intro t x
    obtain ⟨x_euc, rfl⟩ := surjective_toTwoPiTorus d x
    have hre : (∑' q : (Fin ν → ℤ) × (Fin d → ℤ), R.coeff q *
        (torusFourier q.1 (toTwoPiTorus (t • ω)) * torusFourier q.2 (toTwoPiTorus x_euc))).re = 0 :=
      hzero t x_euc
    have him := evalSpace_series_im_eq_zero R (Or.inl ⟨le_rfl, hs⟩)
      (toTwoPiTorus (t • ω), toTwoPiTorus x_euc)
    exact Complex.ext hre him
  ext ⟨k₀, j₀⟩
  rw [BeamSpace.coeff_zero]
  have hspatial : ∀ t : ℝ,
      (∑' k : Fin ν → ℤ,
        R.coeff (k, j₀) * Complex.exp (Complex.I * ((t * freqPairing k ω.ofLp : ℝ) : ℂ))) = 0 := by
    intro t
    let term : (Fin ν → ℤ) × (Fin d → ℤ) → TwoPiTorus d → ℂ := fun q x ↦
      (R.coeff q * torusFourier q.1 (toTwoPiTorus (t • ω))) *
        (torusFourier q.2 x * torusFourier (-j₀) x)
    have hpt : ∀ x : TwoPiTorus d, (∑' q, term q x) = 0 := fun x ↦ by
      have hmul := congr_arg (· * torusFourier (-j₀) x) (hseries_zero t x)
      rw [ zero_mul, ← tsum_mul_right] at hmul
      exact (tsum_congr fun q ↦ by dsimp only [term]; ring).trans hmul
    have hint0 : (∫ x : TwoPiTorus d, ∑' q, term q x) = 0 := by simp [hpt]
    have htsum_int : (∫ x : TwoPiTorus d, ∑' q, term q x) =
        ∑' q, ∫ x : TwoPiTorus d, term q x := by
      refine integral_tsum
        (fun q ↦ (continuous_const.mul
          ((torusFourier q.2).continuous.mul (torusFourier (-j₀)).continuous)).aestronglyMeasurable)
        ?_
      have hterm : ∀ q, (∫⁻ x : TwoPiTorus d, ‖term q x‖ₑ) =
          ENNReal.ofReal ((2 * Real.pi) ^ d * ‖R.coeff q‖) := fun q ↦ by
        have hconst : ∀ x, ‖term q x‖ₑ = ENNReal.ofReal ‖R.coeff q‖ := fun x ↦ by
          rw [← ofReal_norm]; simp [term, norm_torusFourier]
        simp_rw [hconst]
        rw [lintegral_const, volume_twoPiTorus_univ,
          ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_R.mul_left _)]
      exact ENNReal.ofReal_ne_top
    rw [htsum_int] at hint0
    have hsingle : ∀ q : (Fin ν → ℤ) × (Fin d → ℤ),
        (∫ x : TwoPiTorus d, term q x) =
          if q.2 = j₀ then
            (((2 * Real.pi) ^ d : ℝ) : ℂ) * (R.coeff q * torusFourier q.1 (toTwoPiTorus (t • ω)))
          else 0 := fun ⟨k, j⟩ ↦ by
      dsimp only [term]
      have hmul : (fun x : TwoPiTorus d ↦ torusFourier j x * torusFourier (-j₀) x) =
          torusFourier (j + -j₀) := by ext x; rw [torusFourier_add]
      rw [integral_const_mul, hmul, integral_torusFourier]
      by_cases hj : j = j₀
      · subst hj; simp; ring
      · have hne : j + -j₀ ≠ 0 := fun h ↦ hj (eq_of_sub_eq_zero h)
        simp [hj, hne]
    simp_rw [hsingle] at hint0
    have hinj : Function.Injective (fun k : Fin ν → ℤ ↦ (k, j₀)) :=
      fun _ _ h ↦ (Prod.mk.inj h).1
    have hcol : (∑' q : (Fin ν → ℤ) × (Fin d → ℤ),
        if q.2 = j₀ then
          (((2 * Real.pi) ^ d : ℝ) : ℂ) * (R.coeff q * torusFourier q.1 (toTwoPiTorus (t • ω)))
        else 0) =
        (((2 * Real.pi) ^ d : ℝ) : ℂ) *
          ∑' k : Fin ν → ℤ, R.coeff (k, j₀) * torusFourier k (toTwoPiTorus (t • ω)) := by
      rw [← hinj.tsum_eq, ← tsum_mul_left]
      · simp
      · rintro ⟨k, j⟩ hmem
        simp only [Function.mem_support, ne_eq] at hmem
        have hj : j = j₀ := by by_contra hne; exact hmem (by simp [hne])
        exact Set.mem_range.mpr ⟨k, Prod.ext rfl hj.symm⟩
    rw [hcol] at hint0
    have hpi_ne : (((2 * Real.pi) ^ d : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_pos Real.two_pi_pos d).ne'
    have hsum0 := (mul_eq_zero.mp hint0).resolve_left hpi_ne
    refine (tsum_congr fun k ↦ ?_).trans hsum0
    rw [torusFourier_toTwoPiTorus]
    have hp : freqPairing k (t • ω).ofLp = t * freqPairing k ω.ofLp := by
      simp only [freqPairing_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hp]
  have hsum_k : Summable fun k : Fin ν → ℤ ↦ ‖R.coeff (k, j₀)‖ :=
    hsum_R.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1
  have hshift_zero : ∀ t : ℝ,
      (∑' k : Fin ν → ℤ, R.coeff (k, j₀) *
        Complex.exp (Complex.I * ((t * freqPairing (k - k₀) ω.ofLp : ℝ) : ℂ))) = 0 := fun t ↦ by
    have hmul := congr_arg
      (· * Complex.exp (Complex.I * ((-(t * freqPairing k₀ ω.ofLp) : ℝ) : ℂ))) (hspatial t)
    rw [zero_mul, ← tsum_mul_right] at hmul
    refine (tsum_congr fun k ↦ ?_).trans hmul
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    rw [freqPairing_sub_left]; push_cast; ring
  let avgTerm (N : ℕ) (k : Fin ν → ℤ) : ℂ :=
    ((N : ℝ) : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(N : ℝ),
      R.coeff (k, j₀) * Complex.exp (Complex.I * ((t * freqPairing (k - k₀) ω.ofLp : ℝ) : ℂ))
  have havg_sum_zero : ∀ N : ℕ, ∑' k, avgTerm N k = 0 := fun N ↦ by
    let F : (Fin ν → ℤ) → ℝ → ℂ := fun k t ↦
      R.coeff (k, j₀) * Complex.exp (Complex.I * ((t * freqPairing (k - k₀) ω.ofLp : ℝ) : ℂ))
    have hcont_F : ∀ k, Continuous (F k) := fun k ↦
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))))
    have hnorm_F : ∀ k t, ‖F k t‖ = ‖R.coeff (k, j₀)‖ := fun k t ↦ by
      dsimp only [F]; rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    have hhasSum : HasSum (fun k : Fin ν → ℤ ↦ ∫ t in (0 : ℝ)..(N : ℝ), F k t)
        (∫ t in (0 : ℝ)..(N : ℝ), (0 : ℂ)) :=
      intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun k (_ : ℝ) ↦ ‖R.coeff (k, j₀)‖)
        (fun k ↦ (hcont_F k).aestronglyMeasurable)
        (fun k ↦ Filter.Eventually.of_forall fun t _ ↦ (hnorm_F k t).le)
        (Filter.Eventually.of_forall fun _ _ ↦ hsum_k)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun t _ ↦ by
          rw [← hshift_zero t]
          exact (Summable.of_norm (hsum_k.congr fun k ↦ (hnorm_F k t).symm)).hasSum)
    dsimp only [avgTerm]
    rw [tsum_mul_left, hhasSum.tsum_eq, intervalIntegral.integral_zero, mul_zero]
  have havg_bound : ∀ᶠ N : ℕ in atTop, ∀ k : Fin ν → ℤ, ‖avgTerm N k‖ ≤ ‖R.coeff (k, j₀)‖ := by
    filter_upwards [eventually_ge_atTop 1] with N hN k
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    dsimp only [avgTerm]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN_pos.le]
    have hint_le : ‖∫ t in (0 : ℝ)..(N : ℝ),
        R.coeff (k, j₀) * Complex.exp (Complex.I * ((t * freqPairing (k - k₀) ω.ofLp : ℝ) : ℂ))‖ ≤
        ‖R.coeff (k, j₀)‖ * |(N : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
        rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    rw [sub_zero, abs_of_pos hN_pos] at hint_le
    calc (N : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..(N : ℝ), _‖
        ≤ (N : ℝ)⁻¹ * (‖R.coeff (k, j₀)‖ * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hN_pos.le)
      _ = ‖R.coeff (k, j₀)‖ := by field_simp [hN_pos.ne']
  have havg_tendsto : ∀ k : Fin ν → ℤ,
      Tendsto (fun N : ℕ ↦ avgTerm N k) atTop
        (𝓝 (if k = k₀ then R.coeff (k₀, j₀) else 0)) := by
    intro k
    by_cases hk : k = k₀
    · subst hk
      simp only [↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_ne : ((N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by exact_mod_cast (by omega))
      dsimp only [avgTerm]
      simp only [sub_self, freqPairing_zero_left, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
        mul_one, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      rw [← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
    · simp only [hk, ↓reduceIte]
      set α := freqPairing (k - k₀) ω.ofLp
      have hα : α ≠ 0 := hnr (k - k₀) (sub_ne_zero.mpr hk)
      have hIα : Complex.I * (α : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hα)
      let antideriv (t : ℝ) : ℂ :=
        R.coeff (k, j₀) * Complex.exp (Complex.I * ((t * α : ℝ) : ℂ)) / (Complex.I * (α : ℂ))
      have hderiv : ∀ t : ℝ, HasDerivAt antideriv
          (R.coeff (k, j₀) * Complex.exp (Complex.I * ((t * α : ℝ) : ℂ))) t := fun t ↦ by
        have hlin : HasDerivAt (fun τ : ℝ ↦ Complex.I * ((τ * α : ℝ) : ℂ))
            (Complex.I * (α : ℂ)) t := by
          have h1 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ) * (α : ℂ)) (1 * (α : ℂ)) t :=
            Complex.ofRealCLM.hasDerivAt.mul_const (α : ℂ)
          have heq : (fun τ : ℝ ↦ Complex.I * ((τ * α : ℝ) : ℂ)) =
              fun τ : ℝ ↦ Complex.I * ((τ : ℂ) * (α : ℂ)) := by ext τ; push_cast; rfl
          rw [heq]; simpa using h1.const_mul Complex.I
        convert (hlin.cexp.const_mul (R.coeff (k, j₀))).div_const (Complex.I * (α : ℂ)) using 1
        rw [← mul_assoc, mul_div_cancel_right₀ _ hIα]
      have hftc : ∀ N : ℕ, avgTerm N k = ((N : ℝ) : ℂ)⁻¹ * (antideriv (N : ℝ) - antideriv 0) :=
        fun N ↦ by
          dsimp only [avgTerm]
          congr 1
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
            ((continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_id.mul continuous_const))))).intervalIntegrable _ _)
      let C := 2 * ‖R.coeff (k, j₀)‖ / |α|
      have htend0 : Tendsto (fun N : ℕ ↦ C * (N : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
      refine squeeze_zero_norm' ?_ htend0
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [hftc N, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN_pos.le,
        mul_comm (N : ℝ)⁻¹]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hN_pos.le)
      have hant : ∀ t : ℝ, ‖antideriv t‖ = ‖R.coeff (k, j₀)‖ / |α| := fun t ↦ by
        dsimp only [antideriv]
        rw [norm_div, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, norm_mul,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖antideriv (N : ℝ) - antideriv 0‖
          ≤ ‖antideriv (N : ℝ)‖ + ‖antideriv 0‖ := norm_sub_le _ _
        _ = C := by rw [hant, hant]; dsimp only [C]; ring
  have htend_tsum := tendsto_tsum_of_dominated_convergence hsum_k havg_tendsto havg_bound
  have hconst0 : Tendsto (fun N : ℕ ↦ ∑' k, avgTerm N k) atTop (𝓝 0) := by
    simp_rw [havg_sum_zero]; exact tendsto_const_nhds
  have hlim_eq := tendsto_nhds_unique htend_tsum hconst0
  rwa [tsum_ite_eq] at hlim_eq

/-- **Classical-to-Spectral PDE Bridge**: If $\omega \in \mathbb{R}^\nu$ is non-resonant and
$u_{\mathrm{cl}}(t, x) = \mathrm{quasiPeriodicEval}\,\omega\,u\,(t, x)$ ($u \in H^{0, s+4}$,
$s > (\nu + d)/2$) solves the classical rescaled nonlinear plate PDE `\eqref{kirchhoff1}`
pointwise on $\mathbb{R} \times \mathbb{R}^d$, then
`fullBeamTorusOp le_rfl hs_nu lam mu α p ε ω g u = 0`. -/
theorem fullBeamTorusOp_eq_zero_of_classical_pde {ν d : ℕ} {s lam mu α p ε : ℝ}
    (hs : ((ν + d : ℝ) / 2) < s) (hs_nu : (ν : ℝ) / 2 < s)
    {ω : EuclideanSpace ℝ (Fin ν)} (hnr : ∀ k : Fin ν → ℤ, k ≠ 0 → freqPairing k ω.ofLp ≠ 0)
    (g : BeamSpace ν d 0 s) (u : BeamSpace ν d 0 (s + 4))
    (hpde : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      let u_cl : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
        fun τ z ↦ quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u) (τ, z)
      deriv (fun τ : ℝ ↦ deriv (fun r : ℝ ↦ u_cl r x) τ) t +
        lam * classicalSpatialLap (classicalSpatialLap (u_cl t)) x -
        mu * classicalSpatialLap (u_cl t) x +
        (ε + ε ^ (2 * p) * α *
          (lam * (∫ y : TwoPiTorus d,
              (classicalSpatialLap (u_cl t)
                (WithLp.toLp 2 (fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ)))) ^ 2) +
            (∫ y : TwoPiTorus d,
              (deriv (fun r : ℝ ↦ u_cl r
                (WithLp.toLp 2
                  (fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ)))) t) ^ 2))) *
          deriv (fun r : ℝ ↦ u_cl r x) t =
        ε ^ (2 - p) * quasiPeriodicEval ω g (t, x)) :
    fullBeamTorusOp le_rfl hs_nu lam mu α p ε ω g u = 0 := by
  refine eq_zero_of_quasiPeriodicEval_eq_zero hs hnr _ fun t x ↦ ?_
  let u₀ := inclusionSpace (s' := s) le_rfl (by linarith) u
  let u₁ := inclusionSpace (s' := s + 1) le_rfl (by linarith) u
  let u₂ := inclusionSpace (s' := s + 2) le_rfl (by linarith) u
  let u_cl : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun τ z ↦ quasiPeriodicEval ω u₀ (τ, z)
  have hu1_0 : inclusionSpace (s' := s) le_rfl (by linarith) u₁ = u₀ := by ext q; rfl
  have hu2_0 : inclusionSpace (s' := s) le_rfl (by linarith) u₂ = u₀ := by ext q; rfl
  have hdt :
      deriv (fun r : ℝ ↦ u_cl r x) t = quasiPeriodicEval ω (omegaDerivSpace ω u₁) (t, x) := by
    have h1 : (fun r : ℝ ↦ u_cl r x) = fun r : ℝ ↦
        quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u₁) (r, x) := by
      ext r; dsimp only [u_cl]; rw [hu1_0]
    rw [h1]; exact (hasDerivAt_quasiPeriodicEval_time hs ω u₁ t x).deriv
  have hdtt : deriv (fun τ : ℝ ↦ deriv (fun r : ℝ ↦ u_cl r x) τ) t =
      quasiPeriodicEval ω (omegaDerivSqSpace ω u₂) (t, x) := by
    have h2 : (fun r : ℝ ↦ u_cl r x) = fun r : ℝ ↦
        quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u₂) (r, x) := by
      ext r; dsimp only [u_cl]; rw [hu2_0]
    rw [h2]; exact (hasDerivAt_quasiPeriodicEval_time_sq hs ω u₂ t x).deriv
  have hlap : classicalSpatialLap (u_cl t) x =
      quasiPeriodicEval ω (spatialLapSpace u₂) (t, x) := by
    have h2 : u_cl t = fun y ↦
        quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u₂) (t, y) := by
      ext y; dsimp only [u_cl]; rw [hu2_0]
    rw [h2]; exact classicalSpatialLap_eq hs ω u₂ t x
  have hbih : classicalSpatialLap (classicalSpatialLap (u_cl t)) x =
      quasiPeriodicEval ω (spatialBiharmSpace u) (t, x) :=
    classicalSpatialBiharm_eq hs ω u t x
  have henergy :
      lam * (∫ y : TwoPiTorus d,
          (classicalSpatialLap (u_cl t)
            (WithLp.toLp 2 (fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ)))) ^ 2) +
        (∫ y : TwoPiTorus d,
          (deriv (fun r : ℝ ↦ u_cl r
            (WithLp.toLp 2 (fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ)))) t) ^ 2) =
      evalAngle (energyAngleFull le_rfl hs_nu lam ω u₂) (toTwoPiTorus (t • ω)) := by
    have hcl_eq : u_cl = fun τ z ↦
        quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u₂) (τ, z) := by
      ext τ z; dsimp only [u_cl]; rw [hu2_0]
    rw [hcl_eq]
    exact integral_classical_energy_eq_energyAngleFull hs hs_nu lam ω u₂ t
  have hp := hpde t x
  dsimp only at hp
  change deriv (fun τ : ℝ ↦ deriv (fun r : ℝ ↦ u_cl r x) τ) t +
      lam * classicalSpatialLap (classicalSpatialLap (u_cl t)) x -
      mu * classicalSpatialLap (u_cl t) x +
      (ε + ε ^ (2 * p) * α *
        (lam * (∫ y : TwoPiTorus d,
            (classicalSpatialLap (u_cl t)
              (WithLp.toLp 2 (fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ)))) ^ 2) +
          (∫ y : TwoPiTorus d,
            (deriv (fun r : ℝ ↦ u_cl r
              (WithLp.toLp 2 (fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ)))) t) ^ 2))) *
        deriv (fun r : ℝ ↦ u_cl r x) t =
      ε ^ (2 - p) * quasiPeriodicEval ω g (t, x) at hp
  rw [hdtt, hbih, hlap, henergy, hdt] at hp
  rw [quasiPeriodicEval_def, fullBeamTorusOp_def]
  dsimp only
  rw [evalSpace_sub (Or.inl ⟨le_rfl, hs⟩),
    evalSpace_add (Or.inl ⟨le_rfl, hs⟩),
    evalSpace_add (Or.inl ⟨le_rfl, hs⟩),
    evalSpace_sub (Or.inl ⟨le_rfl, hs⟩),
    evalSpace_add (Or.inl ⟨le_rfl, hs⟩),
    evalSpace_smul, evalSpace_smul, evalSpace_smul, evalSpace_smul, evalSpace_smul,
    evalSpace_mulAngleSpace hs_nu hs]
  change quasiPeriodicEval ω (omegaDerivSqSpace ω u₂) (t, x) +
      lam * quasiPeriodicEval ω (spatialBiharmSpace u) (t, x) -
      mu * quasiPeriodicEval ω (spatialLapSpace u₂) (t, x) +
      ε * quasiPeriodicEval ω (omegaDerivSpace ω u₁) (t, x) +
      (ε ^ (2 * p) * α) *
        (evalAngle (energyAngleFull le_rfl hs_nu lam ω u₂) (toTwoPiTorus (t • ω)) *
          quasiPeriodicEval ω (omegaDerivSpace ω u₁) (t, x)) -
      ε ^ (2 - p) * quasiPeriodicEval ω g (t, x) = 0
  linarith

end ClassicalPDE

end Papers.arxiv_2401_02628
