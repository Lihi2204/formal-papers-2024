module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liejun Shen, Marco Squassina, Xiaoyu Zeng,
   "Infinitely many solutions for a class of fractional Schrodinger equations coupled with
   neutral scalar field", arXiv:2402.12006, https://arxiv.org/abs/2402.12006. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.Ekeland
public import Papers.arxiv_2402_12006.EnergyFunctional

import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Palais–Smale Condition for the Coupled Energy Functional: Lemma 2.3

This module formalizes Lemma 2.3 of Shen, Squassina, and Zeng
(`arXiv:2402.12006`, Section 2.1, lines 704–807): under `3/4 < s < 1`, `0 < t`, `(H₁)`
(`HasSpectralGapPotential s V`), `(H₂)` (`HasCouplingWeight s K`), and one of `(H₃)`–`(H₅)`
(`HasNonlinearityAssumption s q g`), the Euler–Lagrange functional `energyFunctional` satisfies
the Palais–Smale condition `TauCeti.IsPalaisSmaleAt` at every real level `c`.

## Main declarations

* `Papers.arxiv_2402_12006.formBilin_self_negProj`,
  `Papers.arxiv_2402_12006.formBilin_self_posProj`: spectral projection pairings
  `B_{s,V}(u, Pu) = -‖Pu‖_X²` and `B_{s,V}(u, Qu) = ‖Qu‖_X²`.
* `Papers.arxiv_2402_12006.abs_nonlocalDeriv_le_mul_rpow_specNorm`: nonlocal derivative bound
  `\eqref{bounded2}`, `|Ψ'(u)[v]| ≤ C Ψ(u)^{3/4} ‖v‖_X`.
* `Papers.arxiv_2402_12006.abs_nonlinDeriv_le_mul_rpow_integral_abs_mul`: weighted
  `L^{q/(q-1)}`–`L^q` Hölder bound `|G'(u)[v]| ≤ C (∫ |g| |u|^q)^{(q-1)/q} ‖v‖_X`.
* `Papers.arxiv_2402_12006.exists_isBounded_of_isPalaisSmaleSeqAt`: uniform boundedness in
  `H^s(ℝ³)` of every `(PS)_c` sequence under `(H₃)`, `(H₄)`, or `(H₅)`.
* `Papers.arxiv_2402_12006.isPalaisSmaleAt_energyFunctional`,
  `Papers.arxiv_2402_12006.isPalaisSmale_energyFunctional`: Lemma 2.3.

## Source correspondence

* `LMX24.tex` (`\subsection{Formulation of problem}`,
  lines 704–807):
  * Estimate `\eqref{bounded2}` (lines 730–742): `abs_nonlocalDeriv_le_mul_rpow_specNorm`.
  * Uniform boundedness of `(PS)_c` sequences (lines 710–775):
    `exists_isBounded_of_isPalaisSmaleSeqAt`.
  * Strong subsequential convergence and Lemma 2.3 `\label{PSc}` (lines 704–707, 776–807):
    `isPalaisSmaleAt_energyFunctional`, `isPalaisSmale_energyFunctional`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_2402_12006

/-! ### Spectral Projection Pairings and Nonlocal Derivative Bound `\eqref{bounded2}` -/

section SpectralAndNonlocalBounds

private lemma formBilin_symm {s : ℝ} {V : R3 → ℝ} (u v : Hs s) :
    formBilin s V u v = formBilin s V v u := by
  rw [formBilin_def, formBilin_def, PaperLib.RealFracSobolev.fracDirichletForm_symm]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ by ring)

private lemma formBilin_negProj_posProj {s : ℝ} {V : R3 → ℝ}
    (hV : HasSpectralGapPotential s V) (u v : Hs s) :
    formBilin s V (negProj s V u) (posProj s V v) = 0 := by
  have ha := isSelfAdjoint_formOperator s V
  have hneg_sa : IsSelfAdjoint (negProj s V) := cfc_predicate _ (formOperator s V)
  have hcomm : Commute (formOperator s V) (negProj s V) := by
    have hc := cfc_commute_cfc id
      (Set.indicator (Iio (0 : ℝ)) (fun _ ↦ (1 : ℝ))) (formOperator s V)
    rwa [cfc_id ℝ (formOperator s V) ha] at hc
  have h1 : formOperator s V (negProj s V u) = negProj s V (formOperator s V u) := by
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hcomm u
  have hadj : ⟪negProj s V (formOperator s V u), posProj s V v⟫_ℝ =
      ⟪formOperator s V u, negProj s V (posProj s V v)⟫_ℝ := by
    simpa using (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hneg_sa)
      (formOperator s V u) (posProj s V v)
  rw [← inner_formOperator hV.1.2, h1, hadj, negProj_posProj hV, inner_zero_right]

private lemma formBilin_posProj_negProj {s : ℝ} {V : R3 → ℝ}
    (hV : HasSpectralGapPotential s V) (u v : Hs s) :
    formBilin s V (posProj s V u) (negProj s V v) = 0 := by
  rw [formBilin_symm]
  exact formBilin_negProj_posProj hV v u

private lemma formBilin_negProj_negProj {s : ℝ} {V : R3 → ℝ}
    (hV : HasSpectralGapPotential s V) (u : Hs s) :
    formBilin s V (negProj s V u) (negProj s V u) = -specNorm s V (negProj s V u) ^ 2 := by
  rw [formBilin_self_eq_specNorm_sq_sub hV (negProj s V u), posProj_negProj hV u,
    negProj_negProj hV u, specNorm_zero, zero_pow two_ne_zero, zero_sub]

private lemma formBilin_posProj_posProj {s : ℝ} {V : R3 → ℝ}
    (hV : HasSpectralGapPotential s V) (u : Hs s) :
    formBilin s V (posProj s V u) (posProj s V u) = specNorm s V (posProj s V u) ^ 2 := by
  rw [formBilin_self_eq_specNorm_sq_sub hV (posProj s V u), posProj_posProj hV u,
    negProj_posProj hV u, specNorm_zero, zero_pow two_ne_zero, sub_zero]

/-- Spectral pairing `B_{s,V}(u, Pu) = -‖Pu‖_X²` with the negative spectral projection `Pu`. -/
theorem formBilin_self_negProj {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (u : Hs s) :
    formBilin s V u (negProj s V u) = -specNorm s V (negProj s V u) ^ 2 := by
  calc formBilin s V u (negProj s V u)
      = ⟪formOperator s V (negProj s V u + posProj s V u), negProj s V u⟫_ℝ := by
        rw [← inner_formOperator hV.1.2, negProj_add_posProj hV u]
    _ = formBilin s V (negProj s V u) (negProj s V u) +
          formBilin s V (posProj s V u) (negProj s V u) := by
        rw [map_add, inner_add_left, inner_formOperator hV.1.2, inner_formOperator hV.1.2]
    _ = -specNorm s V (negProj s V u) ^ 2 := by
        rw [formBilin_negProj_negProj hV u, formBilin_posProj_negProj hV u u, add_zero]

/-- Spectral pairing `B_{s,V}(u, Qu) = ‖Qu‖_X²` with the positive spectral projection `Qu`. -/
theorem formBilin_self_posProj {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (u : Hs s) :
    formBilin s V u (posProj s V u) = specNorm s V (posProj s V u) ^ 2 := by
  calc formBilin s V u (posProj s V u)
      = ⟪formOperator s V (negProj s V u + posProj s V u), posProj s V u⟫_ℝ := by
        rw [← inner_formOperator hV.1.2, negProj_add_posProj hV u]
    _ = formBilin s V (negProj s V u) (posProj s V u) +
          formBilin s V (posProj s V u) (posProj s V u) := by
        rw [map_add, inner_add_left, inner_formOperator hV.1.2, inner_formOperator hV.1.2]
    _ = specNorm s V (posProj s V u) ^ 2 := by
        rw [formBilin_negProj_posProj hV u u, formBilin_posProj_posProj hV u, zero_add]

private lemma ae_abs_weight_le_eLpNorm_top {K : R3 → ℝ} (hK : MemLp K ⊤ volume) :
    ∀ᵐ x ∂volume, |K x| ≤ (eLpNorm K ⊤ volume).toReal := by
  have hlt : eLpNorm K ⊤ volume < ⊤ := hK.eLpNorm_lt_top
  rw [eLpNorm_exponent_top] at hlt ⊢
  · filter_upwards [ae_le_eLpNormEssSup (f := K) (μ := volume)] with x hx
    simpa [Real.norm_eq_abs] using ENNReal.toReal_mono hlt.ne hx
  · exact hK.aestronglyMeasurable
  · exact hK.aestronglyMeasurable

private lemma norm_couplingSourceLp_le {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {V K : R3 → ℝ} (hV : HasSpectralGapPotential s V) (hK : HasCouplingWeight s K) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ v : Hs s,
      ‖couplingSourceLp hs₀ hs₁ hK v‖ ≤ K₀ * specNorm s V v ^ 2 := by
  obtain ⟨C4, hC4_pos, hC4⟩ := exists_integral_weight_mul_pow_four_le hs₀ hs₁ hK
  obtain ⟨c₁, _, hc₁_pos, _, hc_equiv⟩ := exists_specNorm_equiv hV
  set M_inf : ℝ := (eLpNorm K ⊤ volume).toReal
  refine ⟨Real.sqrt (M_inf * C4 / c₁ ^ 4), Real.sqrt_nonneg _, fun v ↦ ?_⟩
  have hK_inf := ae_abs_weight_le_eLpNorm_top hK.2.1
  have hint4 : Integrable (fun x : R3 ↦ K x * v.toLp x ^ 4) volume :=
    (integral_weight_mul_pow_four_le hs₀ hs₁ hK.1 (hK.2.2.mono fun _ h ↦ h.le) v).1
  have hsq_int : Integrable (fun x : R3 ↦ (K x * v.toLp x ^ 2) ^ 2) volume :=
    ((Lp.memLp (couplingSourceLp hs₀ hs₁ hK v)).integrable_sq).congr (by
      filter_upwards [couplingSourceLp_ae hs₀ hs₁ hK v] with x hx
      rw [hx])
  have hnorm_sq : ‖couplingSourceLp hs₀ hs₁ hK v‖ ^ 2 =
      ∫ x : R3, (K x * v.toLp x ^ 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [couplingSourceLp_ae hs₀ hs₁ hK v] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx]
    ring
  have hle_int : ∫ x : R3, (K x * v.toLp x ^ 2) ^ 2 ≤
      M_inf * ∫ x : R3, K x * v.toLp x ^ 4 := by
    rw [← integral_const_mul]
    refine integral_mono_ae hsq_int (hint4.const_mul M_inf) ?_
    filter_upwards [hK_inf, hK.2.2] with x hinf hKp
    calc (K x * v.toLp x ^ 2) ^ 2
        = K x * (K x * v.toLp x ^ 4) := by ring
      _ ≤ |K x| * (K x * v.toLp x ^ 4) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hKp.le (by positivity))
      _ ≤ M_inf * (K x * v.toLp x ^ 4) :=
          mul_le_mul_of_nonneg_right hinf (mul_nonneg hKp.le (by positivity))
  have hv_le : ‖v‖ ≤ specNorm s V v / c₁ := (le_div_iff₀' hc₁_pos).mpr (hc_equiv v).1
  have hsq_bd : ‖couplingSourceLp hs₀ hs₁ hK v‖ ^ 2 ≤
      (Real.sqrt (M_inf * C4 / c₁ ^ 4) * specNorm s V v ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hnorm_sq]
    calc ∫ x : R3, (K x * v.toLp x ^ 2) ^ 2
        ≤ M_inf * ∫ x : R3, K x * v.toLp x ^ 4 := hle_int
      _ ≤ M_inf * (C4 * ‖v‖ ^ 4) := mul_le_mul_of_nonneg_left (hC4 v) ENNReal.toReal_nonneg
      _ ≤ M_inf * (C4 * (specNorm s V v / c₁) ^ 4) := by
          gcongr
      _ = (M_inf * C4 / c₁ ^ 4) * (specNorm s V v ^ 2) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_bd

/-- Nonlocal derivative bound `\eqref{bounded2}`: there exists `C > 0` such that
`|Ψ'(u)[v]| ≤ C Ψ(u)^{3/4} ‖v‖_X` for all `u, v ∈ H^s(ℝ³)`. -/
theorem abs_nonlocalDeriv_le_mul_rpow_specNorm {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : Hs s,
      |nonlocalDeriv hs₀ hs₁ ht₀ hK u v| ≤
        C * nonlocalFunctional hs₀ hs₁ ht₀ hK u ^ (3 / 4 : ℝ) * specNorm s V v := by
  obtain ⟨K₀, hK₀_nn, hK₀⟩ := norm_couplingSourceLp_le hs₀ hs₁ hV hK
  refine ⟨4 * (Real.sqrt K₀ + 1), by positivity, fun u v ↦ ?_⟩
  set φu : Lt2 t := phiOf hs₀ hs₁ ht₀ hK u
  have hphi_nn := phiOf_toLp_nonneg_ae hs₀ hs₁ ht₀ hK u
  have hK_pos := hK.2.2
  let wfn : R3 → ℝ := fun x ↦ Real.sqrt (K x * φu.toLp x)
  have hw_meas : AEStronglyMeasurable wfn volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (hK.2.1.aestronglyMeasurable.mul (Lp.aestronglyMeasurable φu.toLp))
  let afn : R3 → ℝ := fun x ↦ wfn x * u.toLp x
  let bfn : R3 → ℝ := fun x ↦ wfn x * v.toLp x
  have ha_meas : AEStronglyMeasurable afn volume := hw_meas.mul (Lp.aestronglyMeasurable u.toLp)
  have hb_meas : AEStronglyMeasurable bfn volume := hw_meas.mul (Lp.aestronglyMeasurable v.toLp)
  have ha_sq_ae : (fun x : R3 ↦ afn x ^ 2) =ᵐ[volume]
      fun x : R3 ↦ φu.toLp x * (couplingSourceLp hs₀ hs₁ hK u) x := by
    filter_upwards [hK_pos, hphi_nn, couplingSourceLp_ae hs₀ hs₁ hK u] with x hKp hphi hsrc
    rw [hsrc]
    dsimp only [afn, wfn]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hKp.le hphi)]
    ring
  have hb_sq_ae : (fun x : R3 ↦ bfn x ^ 2) =ᵐ[volume]
      fun x : R3 ↦ φu.toLp x * (couplingSourceLp hs₀ hs₁ hK v) x := by
    filter_upwards [hK_pos, hphi_nn, couplingSourceLp_ae hs₀ hs₁ hK v] with x hKp hphi hsrc
    rw [hsrc]
    dsimp only [bfn, wfn]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hKp.le hphi)]
    ring
  have ha_mem : MemLp afn 2 volume := (memLp_two_iff_integrable_sq ha_meas).mpr
    (((Lp.memLp φu.toLp).integrable_mul (Lp.memLp (couplingSourceLp hs₀ hs₁ hK u))).congr
      ha_sq_ae.symm)
  have hb_mem : MemLp bfn 2 volume := (memLp_two_iff_integrable_sq hb_meas).mpr
    (((Lp.memLp φu.toLp).integrable_mul (Lp.memLp (couplingSourceLp hs₀ hs₁ hK v))).congr
      hb_sq_ae.symm)
  let aLp : Lp ℝ 2 volume := ha_mem.toLp afn
  let bLp : Lp ℝ 2 volume := hb_mem.toLp bfn
  have hPsi_nn : 0 ≤ nonlocalFunctional hs₀ hs₁ ht₀ hK u :=
    nonlocalFunctional_nonneg hs₀ hs₁ ht₀ hK u
  have ha_norm_sq : ‖aLp‖ ^ 2 = nonlocalFunctional hs₀ hs₁ ht₀ hK u := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, nonlocalFunctional_def]
    refine integral_congr_ae ?_
    filter_upwards [ha_mem.coeFn_toLp, hK_pos, hphi_nn] with x hax hKp hphi
    rw [RCLike.inner_apply, conj_trivial, hax]
    dsimp only [afn, wfn]
    calc (Real.sqrt (K x * φu.toLp x) * u.toLp x) * (Real.sqrt (K x * φu.toLp x) * u.toLp x)
        = (Real.sqrt (K x * φu.toLp x) * Real.sqrt (K x * φu.toLp x)) * u.toLp x ^ 2 := by ring
      _ = (K x * φu.toLp x) * u.toLp x ^ 2 := by
          rw [Real.mul_self_sqrt (mul_nonneg hKp.le hphi)]
      _ = K x * (φu.toLp x * u.toLp x ^ 2) := by ring
  have ha_norm : ‖aLp‖ = nonlocalFunctional hs₀ hs₁ ht₀ hK u ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg aLp), ha_norm_sq, Real.sqrt_eq_rpow]
  have hphi_norm : ‖φu.toLp‖ ≤ nonlocalFunctional hs₀ hs₁ ht₀ hK u ^ (1 / 2 : ℝ) := by
    have h1 := eLpNorm_two_le_besselNorm ht₀.le φu
    rw [← Lp.norm_def] at h1
    have h2 : besselNorm φu = nonlocalFunctional hs₀ hs₁ ht₀ hK u ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_sq (besselNorm_nonneg φu), ← nonlocalFunctional_eq_besselNorm_sq,
        Real.sqrt_eq_rpow]
    exact h1.trans_eq h2
  have hb_norm_sq : ‖bLp‖ ^ 2 ≤
      (Real.sqrt K₀ * nonlocalFunctional hs₀ hs₁ ht₀ hK u ^ (1 / 4 : ℝ) * specNorm s V v) ^ 2 := by
    have hinner : ‖bLp‖ ^ 2 = ⟪φu.toLp, couplingSourceLp hs₀ hs₁ hK v⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hb_mem.coeFn_toLp, hb_sq_ae] with x hbx hsq
      rw [RCLike.inner_apply, conj_trivial, RCLike.inner_apply, conj_trivial, hbx, ← sq, hsq]
      ring
    have hcs := hinner.le.trans (real_inner_le_norm φu.toLp (couplingSourceLp hs₀ hs₁ hK v))
    have hcs' : ‖bLp‖ ^ 2 ≤
        nonlocalFunctional hs₀ hs₁ ht₀ hK u ^ (1 / 2 : ℝ) * (K₀ * specNorm s V v ^ 2) :=
      hcs.trans (mul_le_mul hphi_norm (hK₀ v) (norm_nonneg _) (by positivity))
    refine hcs'.trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hK₀_nn,
      ← Real.rpow_natCast (nonlocalFunctional hs₀ hs₁ ht₀ hK u ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul hPsi_nn]
    norm_num
    ring
  have hb_norm : ‖bLp‖ ≤
      Real.sqrt K₀ * nonlocalFunctional hs₀ hs₁ ht₀ hK u ^ (1 / 4 : ℝ) * specNorm s V v :=
    le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg K₀) (Real.rpow_nonneg hPsi_nn _))
        (specNorm_nonneg s V v))
      hb_norm_sq
  have hderiv_eq : nonlocalDeriv hs₀ hs₁ ht₀ hK u v = 4 * ⟪aLp, bLp⟫_ℝ := by
    rw [nonlocalDeriv_def, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ha_mem.coeFn_toLp, hb_mem.coeFn_toLp, hK_pos, hphi_nn] with x hax hbx hKp hphi
    rw [RCLike.inner_apply, conj_trivial, hax, hbx]
    dsimp only [afn, bfn, wfn]
    calc K x * (φu.toLp x * (u.toLp x * v.toLp x))
        = (K x * φu.toLp x) * (u.toLp x * v.toLp x) := by ring
      _ = (Real.sqrt (K x * φu.toLp x) * Real.sqrt (K x * φu.toLp x)) *
            (u.toLp x * v.toLp x) := by rw [Real.mul_self_sqrt (mul_nonneg hKp.le hphi)]
      _ = (Real.sqrt (K x * φu.toLp x) * v.toLp x) * (Real.sqrt (K x * φu.toLp x) * u.toLp x) :=
          by ring
  have hrpow_mul :
      nonlocalFunctional hs₀ hs₁ ht₀ hK u ^ (1 / 2 : ℝ) *
          nonlocalFunctional hs₀ hs₁ ht₀ hK u ^ (1 / 4 : ℝ) =
        nonlocalFunctional hs₀ hs₁ ht₀ hK u ^ (3 / 4 : ℝ) := by
    rcases hPsi_nn.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by norm_num), zero_mul, Real.zero_rpow (by norm_num)]
    · rw [← Real.rpow_add hpos]; norm_num
  calc |nonlocalDeriv hs₀ hs₁ ht₀ hK u v|
      = 4 * |⟪aLp, bLp⟫_ℝ| := by
        rw [hderiv_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    _ ≤ 4 * (‖aLp‖ * ‖bLp‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm aLp bLp) (by norm_num)
    _ ≤ 4 * (nonlocalFunctional hs₀ hs₁ ht₀ hK u ^ (1 / 2 : ℝ) *
          (Real.sqrt K₀ * nonlocalFunctional hs₀ hs₁ ht₀ hK u ^ (1 / 4 : ℝ) *
            specNorm s V v)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [ha_norm]
        exact mul_le_mul_of_nonneg_left hb_norm (by positivity)
    _ = 4 * Real.sqrt K₀ * (nonlocalFunctional hs₀ hs₁ ht₀ hK u ^ (1 / 2 : ℝ) *
          nonlocalFunctional hs₀ hs₁ ht₀ hK u ^ (1 / 4 : ℝ)) * specNorm s V v := by ring
    _ = 4 * Real.sqrt K₀ * nonlocalFunctional hs₀ hs₁ ht₀ hK u ^ (3 / 4 : ℝ) * specNorm s V v := by
        rw [hrpow_mul]
    _ ≤ 4 * (Real.sqrt K₀ + 1) * nonlocalFunctional hs₀ hs₁ ht₀ hK u ^ (3 / 4 : ℝ) *
          specNorm s V v := by
        refine mul_le_mul_of_nonneg_right ?_ (specNorm_nonneg s V v)
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hPsi_nn _)
        linarith

end SpectralAndNonlocalBounds

/-! ### Uniform Boundedness of `(PS)_c` Sequences -/

section BoundednessPS

/-- Weighted `L^{q/(q-1)}`–`L^q` Hölder bound for Case 2 (`(H₄)`–`(H₅)`):
`|G'(u)[v]| ≤ C (∫ |g(x)| |u(x)|^q dx)^{(q-1)/q} ‖v‖_X`. -/
theorem abs_nonlinDeriv_le_mul_rpow_integral_abs_mul {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {V g : R3 → ℝ} (hV : HasSpectralGapPotential s V) (hq : HasSubcritNonlinWeight s q g) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : Hs s,
      |nonlinDeriv q g u v| ≤
        C * (∫ x : R3, |g x| * |u.toLp x| ^ q) ^ ((q - 1) / q) * specNorm s V v := by
  have hq_abs : HasSubcritNonlinWeight s q (fun x ↦ |g x|) :=
    ⟨hq.1, hq.2.1, hq.2.2.norm⟩
  obtain ⟨C_abs, hC_pos, hC_abs⟩ := exists_abs_nonlinFunctional_le_mul_specNorm hs₀ hs₁ hV hq_abs
  have hq_pos : 0 < q := by linarith [hq.1]
  have hq1_pos : 0 < q - 1 := by linarith [hq.1]
  set p : ℝ := q / (q - 1)
  have hp_pos : 0 < p := div_pos hq_pos hq1_pos
  have hconj : p.HolderConjugate q :=
    ((Real.holderConjugate_iff_eq_conjExponent hq.1).mpr rfl).symm
  refine ⟨(q * C_abs) ^ (1 / q) + 1, by positivity, fun u v ↦ ?_⟩
  let f₁ : R3 → ℝ := fun x ↦ |g x| ^ ((q - 1) / q) * |u.toLp x| ^ (q - 1)
  let f₂ : R3 → ℝ := fun x ↦ |g x| ^ (1 / q) * |v.toLp x|
  have hg_meas : AEStronglyMeasurable (fun x : R3 ↦ |g x|) volume :=
    hq.2.2.aestronglyMeasurable.norm
  have hf₁_meas : AEStronglyMeasurable f₁ volume :=
    ((Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable hg_meas).mul
      ((Real.continuous_rpow_const hq1_pos.le).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u.toLp).norm)
  have hf₂_meas : AEStronglyMeasurable f₂ volume :=
    ((Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable hg_meas).mul
      (Lp.aestronglyMeasurable v.toLp).norm
  have hf₁_eq : (fun x : R3 ↦ ‖f₁ x‖ ^ (ENNReal.ofReal p).toReal) =
      fun x : R3 ↦ |g x| * |u.toLp x| ^ q := by
    ext x
    have hf₁_nn : 0 ≤ f₁ x := by positivity
    rw [ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs, abs_of_nonneg hf₁_nn]
    dsimp only [f₁]
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
    have h1 : ((q - 1) / q) * p = 1 := by
      dsimp only [p]; field_simp [hq_pos.ne', hq1_pos.ne']
    have h2 : (q - 1) * p = q := by
      dsimp only [p]; field_simp [hq1_pos.ne']
    rw [h1, h2, Real.rpow_one]
  have hf₂_eq : (fun x : R3 ↦ ‖f₂ x‖ ^ (ENNReal.ofReal q).toReal) =
      fun x : R3 ↦ |g x| * |v.toLp x| ^ q := by
    ext x
    have hf₂_nn : 0 ≤ f₂ x := by positivity
    rw [ENNReal.toReal_ofReal hq_pos.le, Real.norm_eq_abs, abs_of_nonneg hf₂_nn]
    dsimp only [f₂]
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _),
      ← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  have hf₁_mem : MemLp f₁ (ENNReal.ofReal p) volume := by
    rw [← MeasureTheory.integrable_norm_rpow_iff hf₁_meas (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top, hf₁_eq]
    exact integrable_nonlinFunctional hs₀ hs₁ hq_abs u
  have hf₂_mem : MemLp f₂ (ENNReal.ofReal q) volume := by
    rw [← MeasureTheory.integrable_norm_rpow_iff hf₂_meas (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top, hf₂_eq]
    exact integrable_nonlinFunctional hs₀ hs₁ hq_abs v
  have hprod_eq : (fun x : R3 ↦ |g x * (|u.toLp x| ^ (q - 2) * u.toLp x * v.toLp x)|) =
      fun x : R3 ↦ f₁ x * f₂ x := by
    ext x
    have hpderiv : |(|u.toLp x| ^ (q - 2) * u.toLp x)| = |u.toLp x| ^ (q - 1) := by
      rw [← pDeriv_def, abs_pDeriv_eq hq.1]
    rw [abs_mul, abs_mul (|u.toLp x| ^ (q - 2) * u.toLp x), hpderiv]
    dsimp only [f₁, f₂]
    have hmul_g : |g x| ^ ((q - 1) / q) * |g x| ^ (1 / q) = |g x| := by
      by_cases hgx : g x = 0
      · simp [hgx, Real.zero_rpow (div_pos hq1_pos hq_pos).ne']
      · rw [← Real.rpow_add (abs_pos.mpr hgx)]
        have hexp : (q - 1) / q + 1 / q = 1 := by field_simp [hq_pos.ne']; ring
        rw [hexp, Real.rpow_one]
    calc |g x| * (|u.toLp x| ^ (q - 1) * |v.toLp x|)
        = (|g x| ^ ((q - 1) / q) * |g x| ^ (1 / q)) * (|u.toLp x| ^ (q - 1) * |v.toLp x|) := by
          rw [hmul_g]
      _ = (|g x| ^ ((q - 1) / q) * |u.toLp x| ^ (q - 1)) * (|g x| ^ (1 / q) * |v.toLp x|) := by
          ring
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (.of_forall fun x ↦ by dsimp only [f₁]; positivity)
    (.of_forall fun x ↦ by dsimp only [f₂]; positivity) hf₁_mem hf₂_mem
  have hf₁_pow : (fun x : R3 ↦ f₁ x ^ p) = fun x : R3 ↦ |g x| * |u.toLp x| ^ q := by
    ext x
    have hx := congr_fun hf₁_eq x
    rwa [ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs,
      abs_of_nonneg (by dsimp only [f₁]; positivity)] at hx
  have hf₂_pow : (fun x : R3 ↦ f₂ x ^ q) = fun x : R3 ↦ |g x| * |v.toLp x| ^ q := by
    ext x
    have hx := congr_fun hf₂_eq x
    rwa [ENNReal.toReal_ofReal hq_pos.le, Real.norm_eq_abs,
      abs_of_nonneg (by dsimp only [f₂]; positivity)] at hx
  have h1p : 1 / p = (q - 1) / q := by dsimp only [p]; rw [one_div_div]
  rw [hf₁_pow, hf₂_pow, h1p] at hhold
  have hv_int_le : ∫ x : R3, |g x| * |v.toLp x| ^ q ≤ (q * C_abs) * specNorm s V v ^ q := by
    have hv_abs := hC_abs v
    rw [nonlinFunctional_def, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)] at hv_abs
    calc ∫ x : R3, |g x| * |v.toLp x| ^ q
        = q * ((1 / q) * ∫ x : R3, |g x| * |v.toLp x| ^ q) := by
          field_simp [hq_pos.ne']
      _ ≤ q * (C_abs * specNorm s V v ^ q) := mul_le_mul_of_nonneg_left hv_abs hq_pos.le
      _ = (q * C_abs) * specNorm s V v ^ q := by ring
  have hv_rpow_le : (∫ x : R3, |g x| * |v.toLp x| ^ q) ^ (1 / q) ≤
      (q * C_abs) ^ (1 / q) * specNorm s V v := by
    calc (∫ x : R3, |g x| * |v.toLp x| ^ q) ^ (1 / q)
        ≤ ((q * C_abs) * specNorm s V v ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hv_int_le (by positivity)
      _ = (q * C_abs) ^ (1 / q) * (specNorm s V v ^ q) ^ (1 / q) :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg (specNorm_nonneg s V v) q)
      _ = (q * C_abs) ^ (1 / q) * specNorm s V v := by
          rw [← Real.rpow_mul (specNorm_nonneg s V v), mul_one_div_cancel hq_pos.ne',
            Real.rpow_one]
  have hu_rpow_nn : 0 ≤ (∫ x : R3, |g x| * |u.toLp x| ^ q) ^ ((q - 1) / q) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  calc |nonlinDeriv q g u v|
      = ‖∫ x : R3, g x * (|u.toLp x| ^ (q - 2) * u.toLp x * v.toLp x)‖ := by
        rw [nonlinDeriv_def, Real.norm_eq_abs]
    _ ≤ ∫ x : R3, ‖g x * (|u.toLp x| ^ (q - 2) * u.toLp x * v.toLp x)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : R3, |g x * (|u.toLp x| ^ (q - 2) * u.toLp x * v.toLp x)| := by
        simp only [Real.norm_eq_abs]
    _ = ∫ x : R3, f₁ x * f₂ x := by rw [hprod_eq]
    _ ≤ (∫ x : R3, |g x| * |u.toLp x| ^ q) ^ ((q - 1) / q) *
          (∫ x : R3, |g x| * |v.toLp x| ^ q) ^ (1 / q) := hhold
    _ ≤ (∫ x : R3, |g x| * |u.toLp x| ^ q) ^ ((q - 1) / q) *
          ((q * C_abs) ^ (1 / q) * specNorm s V v) :=
        mul_le_mul_of_nonneg_left hv_rpow_le hu_rpow_nn
    _ = (q * C_abs) ^ (1 / q) * (∫ x : R3, |g x| * |u.toLp x| ^ q) ^ ((q - 1) / q) *
          specNorm s V v := by ring
    _ ≤ ((q * C_abs) ^ (1 / q) + 1) * (∫ x : R3, |g x| * |u.toLp x| ^ q) ^ ((q - 1) / q) *
          specNorm s V v := by
        refine mul_le_mul_of_nonneg_right ?_ (specNorm_nonneg s V v)
        refine mul_le_mul_of_nonneg_right ?_ hu_rpow_nn
        linarith

private lemma bound_of_sq_le_mul_rpow {x B θ : ℝ} (hx : 1 ≤ x) (hθ : θ < 2)
    (hle : x ^ 2 ≤ B * x ^ θ) : x ≤ B ^ (2 - θ)⁻¹ := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hpow_pos : 0 < x ^ θ := Real.rpow_pos_of_pos hx_pos θ
  have h2θ : 0 < 2 - θ := by linarith
  have hmul : x ^ (2 - θ) * x ^ θ ≤ B * x ^ θ := by
    calc x ^ (2 - θ) * x ^ θ = x ^ (2 - θ + θ) := (Real.rpow_add hx_pos (2 - θ) θ).symm
      _ = x ^ (2 : ℝ) := by ring_nf
      _ = x ^ 2 := Real.rpow_two x
      _ ≤ B * x ^ θ := hle
  have hbase : x ^ (2 - θ) ≤ B := le_of_mul_le_mul_right hmul hpow_pos
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hx_pos.le _) hbase (inv_pos.mpr h2θ).le
  rwa [← Real.rpow_mul hx_pos.le, mul_inv_cancel₀ h2θ.ne', Real.rpow_one] at hrpow

private lemma exists_nat_tail_le_of_isPalaisSmaleSeqAt {s t q : ℝ} (hs₀ : 3 / 4 < s)
    (hs₁ : s < 1) (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (hq : HasSubcritNonlinWeight s q g) {c : ℝ} {u : ℕ → Hs s}
    (hps : TauCeti.IsPalaisSmaleSeqAt (energyFunctional hs₀ hs₁ ht₀ V hK q g) c u) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∀ v : Hs s, |energyDeriv hs₀ hs₁ ht₀ V hK q g (u n) v| ≤ specNorm s V v) ∧
      (1 / 4 : ℝ) * nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) +
        (1 / 2 - 1 / q) * ∫ x : R3, g x * |(u n).toLp x| ^ q ≤
          (|c| + 1) + specNorm s V (u n) := by
  obtain ⟨c₁, _, hc₁_pos, _, hc_equiv⟩ := exists_specNorm_equiv hV
  have hval : ∀ᶠ n in atTop, energyFunctional hs₀ hs₁ ht₀ V hK q g (u n) ≤ |c| + 1 := by
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hps.1 1 zero_lt_one)] with
      n hn
    rw [Function.comp_apply, Real.dist_eq] at hn
    linarith [abs_lt.mp hn, le_abs_self c]
  have hderiv : ∀ᶠ n in atTop,
      ‖fderiv ℝ (energyFunctional hs₀ hs₁ ht₀ V hK q g) (u n)‖ ≤ c₁ := by
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hps.2 c₁ hc₁_pos)] with
      n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn
    exact hn.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hval.and hderiv)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hv_le, hd_le⟩ := hN n hn
  have hev : ∀ v : Hs s, |energyDeriv hs₀ hs₁ ht₀ V hK q g (u n) v| ≤ specNorm s V v := by
    intro v
    rw [← energyDerivCLM_apply hs₀ hs₁ ht₀ hV.1.2 hK hq,
      ← (hasFDerivAt_energyFunctional hs₀ hs₁ ht₀ hV hK hq (u n)).fderiv, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ (energyFunctional hs₀ hs₁ ht₀ V hK q g) (u n) v‖
        ≤ ‖fderiv ℝ (energyFunctional hs₀ hs₁ ht₀ V hK q g) (u n)‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ v
      _ ≤ c₁ * ‖v‖ := mul_le_mul_of_nonneg_right hd_le (norm_nonneg v)
      _ ≤ specNorm s V v := (hc_equiv v).1
  refine ⟨hev, ?_⟩
  have hid := energyFunctional_sub_half_energyDeriv_self hs₀ hs₁ ht₀ hV hK hq.1 g (u n)
  have hself : -(1 / 2 : ℝ) * energyDeriv hs₀ hs₁ ht₀ V hK q g (u n) (u n) ≤
      specNorm s V (u n) := by
    have h1 := neg_le_abs (energyDeriv hs₀ hs₁ ht₀ V hK q g (u n) (u n))
    have h2 : -energyDeriv hs₀ hs₁ ht₀ V hK q g (u n) (u n) ≤ specNorm s V (u n) :=
      h1.trans (hev (u n))
    linarith [specNorm_nonneg s V (u n)]
  linarith [hid, hv_le, hself]

private lemma proj_specNorm_sq_le {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V) (hK : HasCouplingWeight s K)
    (u : Hs s) :
    specNorm s V (negProj s V u) ^ 2 + specNorm s V (posProj s V u) ^ 2 ≤
      (|energyDeriv hs₀ hs₁ ht₀ V hK q g u (negProj s V u)| +
          |energyDeriv hs₀ hs₁ ht₀ V hK q g u (posProj s V u)|) +
        (1 / 4 : ℝ) * (|nonlocalDeriv hs₀ hs₁ ht₀ hK u (negProj s V u)| +
          |nonlocalDeriv hs₀ hs₁ ht₀ hK u (posProj s V u)|) +
        (|nonlinDeriv q g u (negProj s V u)| + |nonlinDeriv q g u (posProj s V u)|) := by
  have hy_eq : specNorm s V (negProj s V u) ^ 2 =
      -energyDeriv hs₀ hs₁ ht₀ V hK q g u (negProj s V u) -
        (1 / 4 : ℝ) * nonlocalDeriv hs₀ hs₁ ht₀ hK u (negProj s V u) -
        nonlinDeriv q g u (negProj s V u) := by
    rw [energyDeriv_def, formBilin_self_negProj hV u]; ring
  have hz_eq : specNorm s V (posProj s V u) ^ 2 =
      energyDeriv hs₀ hs₁ ht₀ V hK q g u (posProj s V u) +
        (1 / 4 : ℝ) * nonlocalDeriv hs₀ hs₁ ht₀ hK u (posProj s V u) +
        nonlinDeriv q g u (posProj s V u) := by
    rw [energyDeriv_def, formBilin_self_posProj hV u]; ring
  have hy_le : specNorm s V (negProj s V u) ^ 2 ≤
      |energyDeriv hs₀ hs₁ ht₀ V hK q g u (negProj s V u)| +
        (1 / 4 : ℝ) * |nonlocalDeriv hs₀ hs₁ ht₀ hK u (negProj s V u)| +
        |nonlinDeriv q g u (negProj s V u)| := by
    rw [hy_eq]
    linarith [neg_le_abs (energyDeriv hs₀ hs₁ ht₀ V hK q g u (negProj s V u)),
      neg_le_abs (nonlocalDeriv hs₀ hs₁ ht₀ hK u (negProj s V u)),
      neg_le_abs (nonlinDeriv q g u (negProj s V u))]
  have hz_le : specNorm s V (posProj s V u) ^ 2 ≤
      |energyDeriv hs₀ hs₁ ht₀ V hK q g u (posProj s V u)| +
        (1 / 4 : ℝ) * |nonlocalDeriv hs₀ hs₁ ht₀ hK u (posProj s V u)| +
        |nonlinDeriv q g u (posProj s V u)| := by
    rw [hz_eq]
    linarith [le_abs_self (energyDeriv hs₀ hs₁ ht₀ V hK q g u (posProj s V u)),
      le_abs_self (nonlocalDeriv hs₀ hs₁ ht₀ hK u (posProj s V u)),
      le_abs_self (nonlinDeriv q g u (posProj s V u))]
  linarith

private lemma specNorm_proj_le {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (u : Hs s) :
    specNorm s V (negProj s V u) ≤ specNorm s V u ∧
      specNorm s V (posProj s V u) ≤ specNorm s V u := by
  have hsq := specNorm_sq_eq_specNorm_negProj_add_posProj hV u
  refine ⟨?_, ?_⟩
  · exact le_of_pow_le_pow_left₀ two_ne_zero (specNorm_nonneg s V u)
      (by linarith [sq_nonneg (specNorm s V (posProj s V u))])
  · exact le_of_pow_le_pow_left₀ two_ne_zero (specNorm_nonneg s V u)
      (by linarith [sq_nonneg (specNorm s V (negProj s V u))])

private lemma specNorm_bounded_sublinear {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (hq : HasSublinearNonlinearity s q g) {c : ℝ} {u : ℕ → Hs s}
    (hps : TauCeti.IsPalaisSmaleSeqAt (energyFunctional hs₀ hs₁ ht₀ V hK q g) c u) :
    ∃ M_spec : ℝ, ∀ n : ℕ, specNorm s V (u n) ≤ M_spec := by
  have hq_sub : HasSubcritNonlinWeight s q g := hq.hasSubcritNonlinWeight hs₀ hs₁
  obtain ⟨N, hN⟩ := exists_nat_tail_le_of_isPalaisSmaleSeqAt hs₀ hs₁ ht₀ hV hK hq_sub hps
  obtain ⟨C_nl, hC_nl_pos, hC_nl⟩ := abs_nonlocalDeriv_le_mul_rpow_specNorm hs₀ hs₁ ht₀ hV hK
  obtain ⟨C_G, hC_G_pos, hC_G⟩ := exists_abs_nonlinFunctional_le_mul_specNorm hs₀ hs₁ hV hq_sub
  obtain ⟨C_d, hC_d_pos, hC_d⟩ := exists_abs_nonlinDeriv_le_mul_specNorm hs₀ hs₁ hV hq_sub
  let θ : ℝ := 1 + (3 / 4 : ℝ) * q
  have hθ_lt : θ < 2 := by dsimp only [θ]; linarith [hq.2.1]
  have hq_ge1 : 1 ≤ q := hq.1.le
  have hq_le_θ : q ≤ θ := by dsimp only [θ]; linarith [hq.2.1]
  have h1_le_θ : 1 ≤ θ := by dsimp only [θ]; linarith [hq.1]
  let A_psi : ℝ := 4 * (|c| + 2 + (1 - q / 2) * C_G)
  have hA_psi_pos : 0 < A_psi := by
    have hq2 : 0 ≤ 1 - q / 2 := by linarith [hq.2.1]
    have hca : 0 ≤ |c| := abs_nonneg c
    dsimp only [A_psi]; positivity
  let B : ℝ := 2 + (1 / 2 : ℝ) * C_nl * A_psi ^ (3 / 4 : ℝ) + 2 * C_d
  let M_tail : ℝ := max 1 (B ^ (2 - θ)⁻¹)
  have htail : ∀ n : ℕ, N ≤ n → specNorm s V (u n) ≤ M_tail := fun n hn ↦ by
    by_cases hX1 : specNorm s V (u n) ≤ 1
    · exact hX1.trans (le_max_left _ _)
    · have hX_ge1 : 1 ≤ specNorm s V (u n) := (not_le.mp hX1).le
      set X : ℝ := specNorm s V (u n)
      obtain ⟨hev, htail_n⟩ := hN n hn
      have hX1_q : 1 ≤ X ^ q := Real.one_le_rpow hX_ge1 (by linarith [hq.1])
      have hX_le_q : X ≤ X ^ q := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX_ge1 hq_ge1
      have hq_int_bd : |∫ x : R3, g x * |(u n).toLp x| ^ q| ≤ (q * C_G) * X ^ q := by
        have hG := hC_G (u n)
        rw [nonlinFunctional_def, abs_mul, abs_of_nonneg (by positivity)] at hG
        calc |∫ x : R3, g x * |(u n).toLp x| ^ q|
            = q * ((1 / q) * |∫ x : R3, g x * |(u n).toLp x| ^ q|) := by
              field_simp [(by linarith [hq.1] : q ≠ 0)]
          _ ≤ q * (C_G * X ^ q) := mul_le_mul_of_nonneg_left hG (by linarith [hq.1])
          _ = (q * C_G) * X ^ q := by ring
      have hpsi_bd : nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) ≤ A_psi * X ^ q := by
        have hcoef : -(1 / 2 - 1 / q) = (1 - q / 2) / q := by
          field_simp [(by linarith [hq.1] : q ≠ 0)]; ring
        have h12q_neg : 1 / 2 - 1 / q ≤ 0 := by
          rw [sub_nonpos, one_div_le_one_div two_pos (by linarith [hq.1])]; linarith [hq.2.1]
        have hlin : (1 / 4 : ℝ) * nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) ≤
            (|c| + 1) + X + (-(1 / 2 - 1 / q)) * |∫ x : R3, g x * |(u n).toLp x| ^ q| := by
          have hneg : -(1 / 2 - 1 / q) * ∫ x : R3, g x * |(u n).toLp x| ^ q ≤
              (-(1 / 2 - 1 / q)) * |∫ x : R3, g x * |(u n).toLp x| ^ q| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (neg_nonneg.mpr h12q_neg)
          linarith
        have hterm : (-(1 / 2 - 1 / q)) * |∫ x : R3, g x * |(u n).toLp x| ^ q| ≤
            ((1 - q / 2) * C_G) * X ^ q := by
          rw [hcoef]
          calc ((1 - q / 2) / q) * |∫ x : R3, g x * |(u n).toLp x| ^ q|
              ≤ ((1 - q / 2) / q) * ((q * C_G) * X ^ q) :=
                mul_le_mul_of_nonneg_left hq_int_bd (div_nonneg (by linarith [hq.2.1])
                  (by linarith [hq.1]))
            _ = ((1 - q / 2) * C_G) * X ^ q := by
                field_simp [(by linarith [hq.1] : q ≠ 0)]
        have h4 : nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) ≤
            4 * ((|c| + 1) + X + ((1 - q / 2) * C_G) * X ^ q) := by linarith
        refine h4.trans ?_
        have hc1 : |c| + 1 ≤ (|c| + 1) * X ^ q := le_mul_of_one_le_right (by positivity) hX1_q
        linarith [show (4 : ℝ) * ((|c| + 1) + X + ((1 - q / 2) * C_G) * X ^ q) ≤
            4 * ((|c| + 1) * X ^ q + X ^ q + ((1 - q / 2) * C_G) * X ^ q) by linarith,
          show 4 * ((|c| + 1) * X ^ q + X ^ q + ((1 - q / 2) * C_G) * X ^ q) = A_psi * X ^ q by
            dsimp only [A_psi]; ring]
      have hpsi_rpow : nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) ^ (3 / 4 : ℝ) ≤
          A_psi ^ (3 / 4 : ℝ) * X ^ ((3 / 4 : ℝ) * q) := by
        calc nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) ^ (3 / 4 : ℝ)
            ≤ (A_psi * X ^ q) ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow (nonlocalFunctional_nonneg hs₀ hs₁ ht₀ hK _) hpsi_bd (by norm_num)
          _ = A_psi ^ (3 / 4 : ℝ) * (X ^ q) ^ (3 / 4 : ℝ) :=
              Real.mul_rpow hA_psi_pos.le (Real.rpow_nonneg (by positivity) q)
          _ = A_psi ^ (3 / 4 : ℝ) * X ^ ((3 / 4 : ℝ) * q) := by
              rw [← Real.rpow_mul (by positivity)]; ring_nf
      obtain ⟨hy_le, hz_le⟩ := specNorm_proj_le hV (u n)
      have hX_le_θ : X ≤ X ^ θ := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX_ge1 h1_le_θ
      have hXq_le_θ : X ^ q ≤ X ^ θ := Real.rpow_le_rpow_of_exponent_le hX_ge1 hq_le_θ
      have hXsq_le : X ^ 2 ≤ B * X ^ θ := by
        have hsum := specNorm_sq_eq_specNorm_negProj_add_posProj hV (u n)
        have hproj := proj_specNorm_sq_le hs₀ hs₁ ht₀ hV hK (u n) (q := q) (g := g)
        have he1 : |energyDeriv hs₀ hs₁ ht₀ V hK q g (u n) (negProj s V (u n))| ≤ X ^ θ :=
          (hev _).trans (hy_le.trans hX_le_θ)
        have he2 : |energyDeriv hs₀ hs₁ ht₀ V hK q g (u n) (posProj s V (u n))| ≤ X ^ θ :=
          (hev _).trans (hz_le.trans hX_le_θ)
        have hnl_prod : nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) ^ (3 / 4 : ℝ) * X ≤
            A_psi ^ (3 / 4 : ℝ) * X ^ θ := by
          calc nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) ^ (3 / 4 : ℝ) * X
              ≤ (A_psi ^ (3 / 4 : ℝ) * X ^ ((3 / 4 : ℝ) * q)) * X :=
                mul_le_mul_of_nonneg_right hpsi_rpow (by positivity)
            _ = A_psi ^ (3 / 4 : ℝ) * (X ^ ((3 / 4 : ℝ) * q) * X ^ (1 : ℝ)) := by
                rw [Real.rpow_one]; ring
            _ = A_psi ^ (3 / 4 : ℝ) * X ^ θ := by
                rw [← Real.rpow_add (by positivity)]; dsimp only [θ]; ring_nf
        have hnl1 : |nonlocalDeriv hs₀ hs₁ ht₀ hK (u n) (negProj s V (u n))| ≤
            C_nl * A_psi ^ (3 / 4 : ℝ) * X ^ θ := by
          refine (hC_nl (u n) _).trans ?_
          calc C_nl * nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) ^ (3 / 4 : ℝ) *
                specNorm s V (negProj s V (u n))
              ≤ C_nl * (nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) ^ (3 / 4 : ℝ) * X) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hy_le (Real.rpow_nonneg
                    (nonlocalFunctional_nonneg hs₀ hs₁ ht₀ hK _) _)) hC_nl_pos.le
            _ ≤ C_nl * (A_psi ^ (3 / 4 : ℝ) * X ^ θ) :=
                mul_le_mul_of_nonneg_left hnl_prod hC_nl_pos.le
            _ = C_nl * A_psi ^ (3 / 4 : ℝ) * X ^ θ := by ring
        have hnl2 : |nonlocalDeriv hs₀ hs₁ ht₀ hK (u n) (posProj s V (u n))| ≤
            C_nl * A_psi ^ (3 / 4 : ℝ) * X ^ θ := by
          refine (hC_nl (u n) _).trans ?_
          calc C_nl * nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) ^ (3 / 4 : ℝ) *
                specNorm s V (posProj s V (u n))
              ≤ C_nl * (nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) ^ (3 / 4 : ℝ) * X) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hz_le (Real.rpow_nonneg
                    (nonlocalFunctional_nonneg hs₀ hs₁ ht₀ hK _) _)) hC_nl_pos.le
            _ ≤ C_nl * (A_psi ^ (3 / 4 : ℝ) * X ^ θ) :=
                mul_le_mul_of_nonneg_left hnl_prod hC_nl_pos.le
            _ = C_nl * A_psi ^ (3 / 4 : ℝ) * X ^ θ := by ring
        have hXq_prod : X ^ (q - 1) * X = X ^ q := by
          conv_lhs => rhs; rw [← Real.rpow_one X]
          rw [← Real.rpow_add (by positivity)]
          ring_nf
        have hd1 : |nonlinDeriv q g (u n) (negProj s V (u n))| ≤ C_d * X ^ θ := by
          refine (hC_d (u n) _).trans ?_
          calc C_d * X ^ (q - 1) * specNorm s V (negProj s V (u n))
              ≤ C_d * X ^ (q - 1) * X := by
                gcongr
            _ = C_d * (X ^ (q - 1) * X) := by ring
            _ = C_d * X ^ q := by rw [hXq_prod]
            _ ≤ C_d * X ^ θ := mul_le_mul_of_nonneg_left hXq_le_θ hC_d_pos.le
        have hd2 : |nonlinDeriv q g (u n) (posProj s V (u n))| ≤ C_d * X ^ θ := by
          refine (hC_d (u n) _).trans ?_
          calc C_d * X ^ (q - 1) * specNorm s V (posProj s V (u n))
              ≤ C_d * X ^ (q - 1) * X := by
                gcongr
            _ = C_d * (X ^ (q - 1) * X) := by ring
            _ = C_d * X ^ q := by rw [hXq_prod]
            _ ≤ C_d * X ^ θ := mul_le_mul_of_nonneg_left hXq_le_θ hC_d_pos.le
        have hcalc : X ^ 2 ≤ (X ^ θ + X ^ θ) +
            (1 / 4 : ℝ) * (C_nl * A_psi ^ (3 / 4 : ℝ) * X ^ θ +
              C_nl * A_psi ^ (3 / 4 : ℝ) * X ^ θ) +
            (C_d * X ^ θ + C_d * X ^ θ) := by
          linarith [hsum, hproj, he1, he2, hnl1, hnl2, hd1, hd2]
        exact hcalc.trans_eq (by dsimp only [B]; ring)
      exact (bound_of_sq_le_mul_rpow hX_ge1 hθ_lt hXsq_le).trans (le_max_right _ _)
  obtain ⟨k, _, hk⟩ := (Finset.range (N + 1)).exists_max_image (fun i ↦ specNorm s V (u i))
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  refine ⟨max M_tail (specNorm s V (u k)), fun n ↦ ?_⟩
  rcases le_or_gt N n with hn | hn
  · exact (htail n hn).trans (le_max_left _ _)
  · exact (hk n (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn))).trans (le_max_right _ _)

private lemma specNorm_bounded_case2 {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V) (hK : HasCouplingWeight s K)
    (hq : HasSubquadraticNegNonlinearity s q g ∨ HasSuperquadraticPosNonlinearity s q g)
    {c : ℝ} {u : ℕ → Hs s}
    (hps : TauCeti.IsPalaisSmaleSeqAt (energyFunctional hs₀ hs₁ ht₀ V hK q g) c u) :
    ∃ M_spec : ℝ, ∀ n : ℕ, specNorm s V (u n) ≤ M_spec := by
  have hq_sub : HasSubcritNonlinWeight s q g := by
    rcases hq with h4 | h5
    · exact h4.hasSubcritNonlinWeight hs₀ hs₁
    · exact h5.hasSubcritNonlinWeight
  obtain ⟨N, hN⟩ := exists_nat_tail_le_of_isPalaisSmaleSeqAt hs₀ hs₁ ht₀ hV hK hq_sub hps
  obtain ⟨C_nl, hC_nl_pos, hC_nl⟩ := abs_nonlocalDeriv_le_mul_rpow_specNorm hs₀ hs₁ ht₀ hV hK
  obtain ⟨C_d, hC_d_pos, hC_d⟩ := abs_nonlinDeriv_le_mul_rpow_integral_abs_mul hs₀ hs₁ hV hq_sub
  have hq_pos : 0 < q := by linarith [hq_sub.1]
  have hq1_pos : 0 < q - 1 := by linarith [hq_sub.1]
  let κ : ℝ := |1 / 2 - 1 / q|
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    rcases hq with h4 | h5
    · have hlt : 1 / 2 - 1 / q < 0 := by
        rw [sub_neg, one_div_lt_one_div two_pos (by linarith [h4.1])]
        exact h4.2.1
      exact abs_pos.mpr hlt.ne
    · have hgt : 0 < 1 / 2 - 1 / q := by
        rw [sub_pos, one_div_lt_one_div (by linarith [h5.1]) two_pos]
        exact h5.1
      exact abs_pos.mpr hgt.ne'
  have hae_sign : ∀ᵐ x ∂volume, (1 / 2 - 1 / q) * g x = κ * |g x| := by
    rcases hq with h4 | h5
    · have hlt : 1 / 2 - 1 / q < 0 := by
        rw [sub_neg, one_div_lt_one_div two_pos (by linarith [h4.1])]
        exact h4.2.1
      filter_upwards [h4.2.2.2] with x hxg
      rw [show κ = -(1 / 2 - 1 / q) from abs_of_neg hlt, abs_of_neg hxg]
      ring
    · have hgt : 0 < 1 / 2 - 1 / q := by
        rw [sub_pos, one_div_lt_one_div (by linarith [h5.1]) two_pos]
        exact h5.1
      filter_upwards [h5.2.2.2] with x hxg
      rw [show κ = 1 / 2 - 1 / q from abs_of_pos hgt, abs_of_pos hxg]
  let θ : ℝ := max (7 / 4 : ℝ) (2 - 1 / q)
  have hθ_lt : θ < 2 := max_lt (by norm_num) (by linarith [one_div_pos.mpr hq_pos])
  have h1_le_θ : 1 ≤ θ := (by norm_num : (1 : ℝ) ≤ 7 / 4).trans (le_max_left _ _)
  have h74_le_θ : (7 / 4 : ℝ) ≤ θ := le_max_left _ _
  have h2q_le_θ : 2 - 1 / q ≤ θ := le_max_right _ _
  let A_psi : ℝ := 4 * (|c| + 2)
  let A_g : ℝ := κ⁻¹ * (|c| + 2)
  have hA_psi_pos : 0 < A_psi := by dsimp only [A_psi]; positivity
  have hA_g_pos : 0 < A_g := by dsimp only [A_g]; positivity
  let B : ℝ := 2 + (1 / 2 : ℝ) * C_nl * A_psi ^ (3 / 4 : ℝ) +
    2 * C_d * A_g ^ ((q - 1) / q)
  let M_tail : ℝ := max 1 (B ^ (2 - θ)⁻¹)
  have htail : ∀ n : ℕ, N ≤ n → specNorm s V (u n) ≤ M_tail := fun n hn ↦ by
    by_cases hX1 : specNorm s V (u n) ≤ 1
    · exact hX1.trans (le_max_left _ _)
    · have hX_ge1 : 1 ≤ specNorm s V (u n) := (not_le.mp hX1).le
      set X : ℝ := specNorm s V (u n)
      obtain ⟨hev, htail_n⟩ := hN n hn
      have hκ_eq : (1 / 2 - 1 / q) * ∫ x : R3, g x * |(u n).toLp x| ^ q =
          κ * ∫ x : R3, |g x| * |(u n).toLp x| ^ q := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hae_sign] with x hx
        calc (1 / 2 - 1 / q) * (g x * |(u n).toLp x| ^ q)
            = ((1 / 2 - 1 / q) * g x) * |(u n).toLp x| ^ q := by ring
          _ = (κ * |g x|) * |(u n).toLp x| ^ q := by rw [hx]
          _ = κ * (|g x| * |(u n).toLp x| ^ q) := by ring
      rw [hκ_eq] at htail_n
      have hint_abs_nn : 0 ≤ ∫ x : R3, |g x| * |(u n).toLp x| ^ q :=
        integral_nonneg fun _ ↦ by positivity
      have hpsi_nn : 0 ≤ nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) :=
        nonlocalFunctional_nonneg hs₀ hs₁ ht₀ hK _
      have h12X : (|c| + 1) + X ≤ (|c| + 2) * X := by
        have hca1 : 0 ≤ |c| + 1 := by positivity
        calc (|c| + 1) + X ≤ (|c| + 1) * X + 1 * X := by
              nlinarith [le_mul_of_one_le_right hca1 hX_ge1]
          _ = (|c| + 2) * X := by ring
      have hpsi_bd : nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) ≤ A_psi * X := by
        have h14 : (1 / 4 : ℝ) * nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) ≤
            (|c| + 1) + X := by linarith [mul_nonneg hκ_pos.le hint_abs_nn]
        calc nonlocalFunctional hs₀ hs₁ ht₀ hK (u n)
            ≤ 4 * ((|c| + 1) + X) := by linarith
          _ ≤ 4 * ((|c| + 2) * X) := by linarith
          _ = A_psi * X := by dsimp only [A_psi]; ring
      have hg_bd : ∫ x : R3, |g x| * |(u n).toLp x| ^ q ≤ A_g * X := by
        have hκ_le : κ * ∫ x : R3, |g x| * |(u n).toLp x| ^ q ≤ (|c| + 1) + X := by
          linarith
        calc ∫ x : R3, |g x| * |(u n).toLp x| ^ q
            = κ⁻¹ * (κ * ∫ x : R3, |g x| * |(u n).toLp x| ^ q) := by
              rw [← mul_assoc, inv_mul_cancel₀ hκ_pos.ne', one_mul]
          _ ≤ κ⁻¹ * ((|c| + 1) + X) := mul_le_mul_of_nonneg_left hκ_le (inv_pos.mpr hκ_pos).le
          _ ≤ κ⁻¹ * ((|c| + 2) * X) := mul_le_mul_of_nonneg_left h12X (inv_pos.mpr hκ_pos).le
          _ = A_g * X := by dsimp only [A_g]; ring
      have hpsi_rpow : nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) ^ (3 / 4 : ℝ) ≤
          A_psi ^ (3 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := by
        calc nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) ^ (3 / 4 : ℝ)
            ≤ (A_psi * X) ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow hpsi_nn hpsi_bd (by norm_num)
          _ = A_psi ^ (3 / 4 : ℝ) * X ^ (3 / 4 : ℝ) :=
              Real.mul_rpow hA_psi_pos.le (by positivity)
      have hg_rpow : (∫ x : R3, |g x| * |(u n).toLp x| ^ q) ^ ((q - 1) / q) ≤
          A_g ^ ((q - 1) / q) * X ^ ((q - 1) / q) := by
        calc (∫ x : R3, |g x| * |(u n).toLp x| ^ q) ^ ((q - 1) / q)
            ≤ (A_g * X) ^ ((q - 1) / q) :=
              Real.rpow_le_rpow hint_abs_nn hg_bd (div_nonneg hq1_pos.le hq_pos.le)
          _ = A_g ^ ((q - 1) / q) * X ^ ((q - 1) / q) :=
              Real.mul_rpow hA_g_pos.le (by positivity)
      obtain ⟨hy_le, hz_le⟩ := specNorm_proj_le hV (u n)
      have hX_le_θ : X ≤ X ^ θ := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX_ge1 h1_le_θ
      have hX74_le_θ : X ^ (7 / 4 : ℝ) ≤ X ^ θ := Real.rpow_le_rpow_of_exponent_le hX_ge1 h74_le_θ
      have hX2q_le_θ : X ^ (2 - 1 / q) ≤ X ^ θ := Real.rpow_le_rpow_of_exponent_le hX_ge1 h2q_le_θ
      have hnl_prod : nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) ^ (3 / 4 : ℝ) * X ≤
          A_psi ^ (3 / 4 : ℝ) * X ^ θ := by
        calc nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) ^ (3 / 4 : ℝ) * X
            ≤ (A_psi ^ (3 / 4 : ℝ) * X ^ (3 / 4 : ℝ)) * X :=
              mul_le_mul_of_nonneg_right hpsi_rpow (by positivity)
          _ = A_psi ^ (3 / 4 : ℝ) * (X ^ (3 / 4 : ℝ) * X ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = A_psi ^ (3 / 4 : ℝ) * X ^ (7 / 4 : ℝ) := by
              rw [← Real.rpow_add (by positivity)]; norm_num
          _ ≤ A_psi ^ (3 / 4 : ℝ) * X ^ θ :=
              mul_le_mul_of_nonneg_left hX74_le_θ (by positivity)
      have hg_prod : (∫ x : R3, |g x| * |(u n).toLp x| ^ q) ^ ((q - 1) / q) * X ≤
          A_g ^ ((q - 1) / q) * X ^ θ := by
        have hexp : (q - 1) / q + 1 = 2 - 1 / q := by field_simp [hq_pos.ne']; ring
        calc (∫ x : R3, |g x| * |(u n).toLp x| ^ q) ^ ((q - 1) / q) * X
            ≤ (A_g ^ ((q - 1) / q) * X ^ ((q - 1) / q)) * X :=
              mul_le_mul_of_nonneg_right hg_rpow (by positivity)
          _ = A_g ^ ((q - 1) / q) * (X ^ ((q - 1) / q) * X ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = A_g ^ ((q - 1) / q) * X ^ (2 - 1 / q) := by
              rw [← Real.rpow_add (by positivity), hexp]
          _ ≤ A_g ^ ((q - 1) / q) * X ^ θ :=
              mul_le_mul_of_nonneg_left hX2q_le_θ (by positivity)
      have hXsq_le : X ^ 2 ≤ B * X ^ θ := by
        have hsum := specNorm_sq_eq_specNorm_negProj_add_posProj hV (u n)
        have hproj := proj_specNorm_sq_le hs₀ hs₁ ht₀ hV hK (u n) (q := q) (g := g)
        have he1 : |energyDeriv hs₀ hs₁ ht₀ V hK q g (u n) (negProj s V (u n))| ≤ X ^ θ :=
          (hev _).trans (hy_le.trans hX_le_θ)
        have he2 : |energyDeriv hs₀ hs₁ ht₀ V hK q g (u n) (posProj s V (u n))| ≤ X ^ θ :=
          (hev _).trans (hz_le.trans hX_le_θ)
        have hnl1 : |nonlocalDeriv hs₀ hs₁ ht₀ hK (u n) (negProj s V (u n))| ≤
            C_nl * A_psi ^ (3 / 4 : ℝ) * X ^ θ := by
          refine (hC_nl (u n) _).trans ?_
          calc C_nl * nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) ^ (3 / 4 : ℝ) *
                specNorm s V (negProj s V (u n))
              ≤ C_nl * (nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) ^ (3 / 4 : ℝ) * X) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hy_le (Real.rpow_nonneg hpsi_nn _)) hC_nl_pos.le
            _ ≤ C_nl * (A_psi ^ (3 / 4 : ℝ) * X ^ θ) :=
                mul_le_mul_of_nonneg_left hnl_prod hC_nl_pos.le
            _ = C_nl * A_psi ^ (3 / 4 : ℝ) * X ^ θ := by ring
        have hnl2 : |nonlocalDeriv hs₀ hs₁ ht₀ hK (u n) (posProj s V (u n))| ≤
            C_nl * A_psi ^ (3 / 4 : ℝ) * X ^ θ := by
          refine (hC_nl (u n) _).trans ?_
          calc C_nl * nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) ^ (3 / 4 : ℝ) *
                specNorm s V (posProj s V (u n))
              ≤ C_nl * (nonlocalFunctional hs₀ hs₁ ht₀ hK (u n) ^ (3 / 4 : ℝ) * X) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hz_le (Real.rpow_nonneg hpsi_nn _)) hC_nl_pos.le
            _ ≤ C_nl * (A_psi ^ (3 / 4 : ℝ) * X ^ θ) :=
                mul_le_mul_of_nonneg_left hnl_prod hC_nl_pos.le
            _ = C_nl * A_psi ^ (3 / 4 : ℝ) * X ^ θ := by ring
        have hd1 : |nonlinDeriv q g (u n) (negProj s V (u n))| ≤
            C_d * A_g ^ ((q - 1) / q) * X ^ θ := by
          refine (hC_d (u n) _).trans ?_
          calc C_d * (∫ x : R3, |g x| * |(u n).toLp x| ^ q) ^ ((q - 1) / q) *
                specNorm s V (negProj s V (u n))
              ≤ C_d * ((∫ x : R3, |g x| * |(u n).toLp x| ^ q) ^ ((q - 1) / q) * X) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_le
                  (Real.rpow_nonneg hint_abs_nn _)) hC_d_pos.le
            _ ≤ C_d * (A_g ^ ((q - 1) / q) * X ^ θ) :=
                mul_le_mul_of_nonneg_left hg_prod hC_d_pos.le
            _ = C_d * A_g ^ ((q - 1) / q) * X ^ θ := by ring
        have hd2 : |nonlinDeriv q g (u n) (posProj s V (u n))| ≤
            C_d * A_g ^ ((q - 1) / q) * X ^ θ := by
          refine (hC_d (u n) _).trans ?_
          calc C_d * (∫ x : R3, |g x| * |(u n).toLp x| ^ q) ^ ((q - 1) / q) *
                specNorm s V (posProj s V (u n))
              ≤ C_d * ((∫ x : R3, |g x| * |(u n).toLp x| ^ q) ^ ((q - 1) / q) * X) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_le
                  (Real.rpow_nonneg hint_abs_nn _)) hC_d_pos.le
            _ ≤ C_d * (A_g ^ ((q - 1) / q) * X ^ θ) :=
                mul_le_mul_of_nonneg_left hg_prod hC_d_pos.le
            _ = C_d * A_g ^ ((q - 1) / q) * X ^ θ := by ring
        have hcalc : X ^ 2 ≤ (X ^ θ + X ^ θ) +
            (1 / 4 : ℝ) * (C_nl * A_psi ^ (3 / 4 : ℝ) * X ^ θ +
              C_nl * A_psi ^ (3 / 4 : ℝ) * X ^ θ) +
            (C_d * A_g ^ ((q - 1) / q) * X ^ θ + C_d * A_g ^ ((q - 1) / q) * X ^ θ) := by
          linarith [hsum, hproj, he1, he2, hnl1, hnl2, hd1, hd2]
        exact hcalc.trans_eq (by dsimp only [B]; ring)
      exact (bound_of_sq_le_mul_rpow hX_ge1 hθ_lt hXsq_le).trans (le_max_right _ _)
  obtain ⟨k, _, hk⟩ := (Finset.range (N + 1)).exists_max_image (fun i ↦ specNorm s V (u i))
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  refine ⟨max M_tail (specNorm s V (u k)), fun n ↦ ?_⟩
  rcases le_or_gt N n with hn | hn
  · exact (htail n hn).trans (le_max_left _ _)
  · exact (hk n (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn))).trans (le_max_right _ _)

/-- Every Palais–Smale sequence for `energyFunctional` at level `c` is norm-bounded in `H^s(ℝ³)`
under `(H₁)`–`(H₂)` and any of `(H₃)`–`(H₅)`. -/
theorem exists_isBounded_of_isPalaisSmaleSeqAt {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (hq : HasNonlinearityAssumption s q g) {c : ℝ}
    {u : ℕ → Hs s}
    (hps : TauCeti.IsPalaisSmaleSeqAt (energyFunctional hs₀ hs₁ ht₀ V hK q g) c u) :
    ∃ M : ℝ, ∀ n : ℕ, ‖u n‖ ≤ M := by
  have hspec : ∃ M_spec : ℝ, ∀ n : ℕ, specNorm s V (u n) ≤ M_spec := by
    rcases hq with h3 | h45
    · exact specNorm_bounded_sublinear hs₀ hs₁ ht₀ hV hK h3 hps
    · exact specNorm_bounded_case2 hs₀ hs₁ ht₀ hV hK h45 hps
  obtain ⟨M_spec, hM_spec⟩ := hspec
  obtain ⟨c₁, _, hc₁_pos, _, hc_equiv⟩ := exists_specNorm_equiv hV
  refine ⟨M_spec / c₁, fun n ↦ ?_⟩
  exact ((le_div_iff₀' hc₁_pos).mpr (hc_equiv (u n)).1).trans
    (div_le_div_of_nonneg_right (hM_spec n) hc₁_pos.le)

end BoundednessPS

/-! ### Palais–Smale Condition at Level `c`: Strong Convergence -/

section PalaisSmaleCondition

private lemma tendsto_eval_clm_proj_sub_zero {s : ℝ} {u : ℕ → Hs s} {u₀ : Hs s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Hs s) u₀)))
    (T : Hs s →L[ℝ] Hs s) (L : StrongDual ℝ (Hs s)) :
    Tendsto (fun n ↦ L (T (u n) - T u₀)) atTop (𝓝 0) := by
  rw [tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw
  have hlim := hw (L.comp T)
  have hsub : Tendsto (fun n ↦ L (T (u n)) - L (T u₀)) atTop (𝓝 (L (T u₀) - L (T u₀))) :=
    hlim.sub_const _
  rw [sub_self] at hsub
  refine hsub.congr fun n ↦ ?_
  rw [map_sub]

private lemma tendsto_sub_fderiv_eval_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℕ → StrongDual ℝ E} {L₀ : StrongDual ℝ E}
    (hF : Tendsto (fun n ↦ ‖F n - L₀‖) atTop (𝓝 0))
    {v : ℕ → E} {M : ℝ} (hM : ∀ n : ℕ, ‖v n‖ ≤ M) :
    Tendsto (fun n ↦ (F n) (v n) - L₀ (v n)) atTop (𝓝 0) := by
  have hrhs : Tendsto (fun n ↦ ‖F n - L₀‖ * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using hF.mul_const M
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hrhs
  rw [← sub_apply]
  exact ((F n - L₀).le_opNorm (v n)).trans (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _))

private lemma tendsto_fderiv_eval_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℕ → StrongDual ℝ E} (hF : Tendsto (fun n ↦ ‖F n‖) atTop (𝓝 0))
    {v : ℕ → E} {M : ℝ} (hM : ∀ n : ℕ, ‖v n‖ ≤ M) :
    Tendsto (fun n ↦ (F n) (v n)) atTop (𝓝 0) := by
  have hF0 : Tendsto (fun n ↦ ‖F n - (0 : StrongDual ℝ E)‖) atTop (𝓝 0) := by
    simpa only [sub_zero] using hF
  simpa only [zero_apply, sub_zero] using tendsto_sub_fderiv_eval_zero hF0 hM

private lemma formBilin_sub_proj_eq_neg {s : ℝ} {V : R3 → ℝ}
    (hV : HasSpectralGapPotential s V) (u₁ u₀ : Hs s) :
    formBilin s V u₁ (negProj s V u₁ - negProj s V u₀) -
        formBilin s V u₀ (negProj s V u₁ - negProj s V u₀) =
      -specNorm s V (negProj s V u₁ - negProj s V u₀) ^ 2 := by
  rw [← inner_formOperator hV.1.2, ← inner_formOperator hV.1.2, ← inner_sub_left, ← map_sub,
    inner_formOperator hV.1.2, ← map_sub (negProj s V) u₁ u₀]
  exact formBilin_self_negProj hV (u₁ - u₀)

private lemma formBilin_sub_proj_eq_pos {s : ℝ} {V : R3 → ℝ}
    (hV : HasSpectralGapPotential s V) (u₁ u₀ : Hs s) :
    formBilin s V u₁ (posProj s V u₁ - posProj s V u₀) -
        formBilin s V u₀ (posProj s V u₁ - posProj s V u₀) =
      specNorm s V (posProj s V u₁ - posProj s V u₀) ^ 2 := by
  rw [← inner_formOperator hV.1.2, ← inner_formOperator hV.1.2, ← inner_sub_left, ← map_sub,
    inner_formOperator hV.1.2, ← map_sub (posProj s V) u₁ u₀]
  exact formBilin_self_posProj hV (u₁ - u₀)

/-- Lemma 2.3: under `3/4 < s < 1`, `0 < t`, `(H₁)`–`(H₂)`, and any of
`(H₃)`–`(H₅)`, the Euler–Lagrange functional `energyFunctional` satisfies the Palais–Smale
condition at every level `c : ℝ`. -/
theorem isPalaisSmaleAt_energyFunctional {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (hq : HasNonlinearityAssumption s q g) (c : ℝ) :
    TauCeti.IsPalaisSmaleAt (energyFunctional hs₀ hs₁ ht₀ V hK q g) c := by
  intro u hps
  have hq_sub : HasSubcritNonlinWeight s q g := hq.hasSubcritNonlinWeight hs₀ hs₁
  obtain ⟨M, hM⟩ := exists_isBounded_of_isPalaisSmaleSeqAt hs₀ hs₁ ht₀ hV hK hq hps
  obtain ⟨u₀, σ, hσ, hw⟩ := PaperLib.RealFracSobolev.exists_weak_tendsto_subseq ⟨M, hM⟩
  let y : ℕ → Hs s := fun n ↦ negProj s V (u (σ n))
  let y₀ : Hs s := negProj s V u₀
  let z : ℕ → Hs s := fun n ↦ posProj s V (u (σ n))
  let z₀ : Hs s := posProj s V u₀
  have hy_bd : ∃ My : ℝ, ∀ n : ℕ, ‖y n - y₀‖ ≤ My := by
    refine ⟨‖negProj s V‖ * (M + ‖u₀‖), fun n ↦ ?_⟩
    calc ‖y n - y₀‖ = ‖negProj s V (u (σ n) - u₀)‖ := by dsimp only [y, y₀]; rw [map_sub]
      _ ≤ ‖negProj s V‖ * ‖u (σ n) - u₀‖ := (negProj s V).le_opNorm _
      _ ≤ ‖negProj s V‖ * (M + ‖u₀‖) := mul_le_mul_of_nonneg_left
          (by linarith [norm_sub_le (u (σ n)) u₀, hM (σ n)]) (norm_nonneg _)
  have hz_bd : ∃ Mz : ℝ, ∀ n : ℕ, ‖z n - z₀‖ ≤ Mz := by
    refine ⟨‖posProj s V‖ * (M + ‖u₀‖), fun n ↦ ?_⟩
    calc ‖z n - z₀‖ = ‖posProj s V (u (σ n) - u₀)‖ := by dsimp only [z, z₀]; rw [map_sub]
      _ ≤ ‖posProj s V‖ * ‖u (σ n) - u₀‖ := (posProj s V).le_opNorm _
      _ ≤ ‖posProj s V‖ * (M + ‖u₀‖) := mul_le_mul_of_nonneg_left
          (by linarith [norm_sub_le (u (σ n)) u₀, hM (σ n)]) (norm_nonneg _)
  obtain ⟨My, hMy⟩ := hy_bd
  obtain ⟨Mz, hMz⟩ := hz_bd
  have hfderiv_φ : Tendsto (fun n ↦ ‖fderiv ℝ (energyFunctional hs₀ hs₁ ht₀ V hK q g) (u (σ n))‖)
      atTop (𝓝 0) :=
    hps.2.comp hσ.tendsto_atTop
  have hfderiv_ψ : Tendsto (fun n ↦
      ‖fderiv ℝ (nonlocalFunctional hs₀ hs₁ ht₀ hK) (u (σ n)) -
        fderiv ℝ (nonlocalFunctional hs₀ hs₁ ht₀ hK) u₀‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_fderiv_nonlocalFunctional_of_weak hs₀ hs₁ ht₀ hK hw)
  have hy_spec_tend : Tendsto (fun n ↦ specNorm s V (y n - y₀) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ energyDeriv hs₀ hs₁ ht₀ V hK q g (u (σ n)) (y n - y₀))
        atTop (𝓝 0) := by
      refine (tendsto_fderiv_eval_zero hfderiv_φ hMy).congr fun n ↦ ?_
      rw [(hasFDerivAt_energyFunctional hs₀ hs₁ ht₀ hV hK hq_sub (u (σ n))).fderiv,
        energyDerivCLM_apply hs₀ hs₁ ht₀ hV.1.2 hK hq_sub]
    have h2 : Tendsto (fun n ↦ energyDeriv hs₀ hs₁ ht₀ V hK q g u₀ (y n - y₀))
        atTop (𝓝 0) := by
      refine (tendsto_eval_clm_proj_sub_zero hw (negProj s V)
        (energyDerivCLM hs₀ hs₁ ht₀ V hK hq_sub u₀)).congr fun n ↦ ?_
      rw [energyDerivCLM_apply hs₀ hs₁ ht₀ hV.1.2 hK hq_sub]
    have h3 : Tendsto (fun n ↦ nonlocalDeriv hs₀ hs₁ ht₀ hK (u (σ n)) (y n - y₀) -
        nonlocalDeriv hs₀ hs₁ ht₀ hK u₀ (y n - y₀)) atTop (𝓝 0) := by
      refine (tendsto_sub_fderiv_eval_zero hfderiv_ψ hMy).congr fun n ↦ ?_
      rw [(hasFDerivAt_nonlocalFunctional hs₀ hs₁ ht₀ hK (u (σ n))).fderiv,
        (hasFDerivAt_nonlocalFunctional hs₀ hs₁ ht₀ hK u₀).fderiv,
        nonlocalDerivCLM_apply, nonlocalDerivCLM_apply]
    have h4 : Tendsto (fun n ↦ nonlinDeriv q g (u (σ n)) (y n - y₀) -
        nonlinDeriv q g u₀ (y n - y₀)) atTop (𝓝 0) :=
      tendsto_nonlinDeriv_sub_test_zero_of_weak hs₀ hs₁ hq_sub hw ⟨My, hMy⟩
    have hlim : Tendsto (fun n ↦
        -energyDeriv hs₀ hs₁ ht₀ V hK q g (u (σ n)) (y n - y₀) +
          energyDeriv hs₀ hs₁ ht₀ V hK q g u₀ (y n - y₀) -
          (1 / 4 : ℝ) * (nonlocalDeriv hs₀ hs₁ ht₀ hK (u (σ n)) (y n - y₀) -
            nonlocalDeriv hs₀ hs₁ ht₀ hK u₀ (y n - y₀)) -
          (nonlinDeriv q g (u (σ n)) (y n - y₀) -
            nonlinDeriv q g u₀ (y n - y₀))) atTop (𝓝 0) := by
      simpa only [neg_zero, add_zero, mul_zero, sub_zero] using
        ((h1.neg.add h2).sub (h3.const_mul (1 / 4 : ℝ))).sub h4
    refine hlim.congr fun n ↦ ?_
    have hform := formBilin_sub_proj_eq_neg hV (u (σ n)) u₀
    change formBilin s V (u (σ n)) (y n - y₀) - formBilin s V u₀ (y n - y₀) =
      -specNorm s V (y n - y₀) ^ 2 at hform
    rw [energyDeriv_def, energyDeriv_def]
    linarith [hform]
  have hz_spec_tend : Tendsto (fun n ↦ specNorm s V (z n - z₀) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ energyDeriv hs₀ hs₁ ht₀ V hK q g (u (σ n)) (z n - z₀))
        atTop (𝓝 0) := by
      refine (tendsto_fderiv_eval_zero hfderiv_φ hMz).congr fun n ↦ ?_
      rw [(hasFDerivAt_energyFunctional hs₀ hs₁ ht₀ hV hK hq_sub (u (σ n))).fderiv,
        energyDerivCLM_apply hs₀ hs₁ ht₀ hV.1.2 hK hq_sub]
    have h2 : Tendsto (fun n ↦ energyDeriv hs₀ hs₁ ht₀ V hK q g u₀ (z n - z₀))
        atTop (𝓝 0) := by
      refine (tendsto_eval_clm_proj_sub_zero hw (posProj s V)
        (energyDerivCLM hs₀ hs₁ ht₀ V hK hq_sub u₀)).congr fun n ↦ ?_
      rw [energyDerivCLM_apply hs₀ hs₁ ht₀ hV.1.2 hK hq_sub]
    have h3 : Tendsto (fun n ↦ nonlocalDeriv hs₀ hs₁ ht₀ hK (u (σ n)) (z n - z₀) -
        nonlocalDeriv hs₀ hs₁ ht₀ hK u₀ (z n - z₀)) atTop (𝓝 0) := by
      refine (tendsto_sub_fderiv_eval_zero hfderiv_ψ hMz).congr fun n ↦ ?_
      rw [(hasFDerivAt_nonlocalFunctional hs₀ hs₁ ht₀ hK (u (σ n))).fderiv,
        (hasFDerivAt_nonlocalFunctional hs₀ hs₁ ht₀ hK u₀).fderiv,
        nonlocalDerivCLM_apply, nonlocalDerivCLM_apply]
    have h4 : Tendsto (fun n ↦ nonlinDeriv q g (u (σ n)) (z n - z₀) -
        nonlinDeriv q g u₀ (z n - z₀)) atTop (𝓝 0) :=
      tendsto_nonlinDeriv_sub_test_zero_of_weak hs₀ hs₁ hq_sub hw ⟨Mz, hMz⟩
    have hlim : Tendsto (fun n ↦
        energyDeriv hs₀ hs₁ ht₀ V hK q g (u (σ n)) (z n - z₀) -
          energyDeriv hs₀ hs₁ ht₀ V hK q g u₀ (z n - z₀) +
          (1 / 4 : ℝ) * (nonlocalDeriv hs₀ hs₁ ht₀ hK (u (σ n)) (z n - z₀) -
            nonlocalDeriv hs₀ hs₁ ht₀ hK u₀ (z n - z₀)) +
          (nonlinDeriv q g (u (σ n)) (z n - z₀) -
            nonlinDeriv q g u₀ (z n - z₀))) atTop (𝓝 0) := by
      simpa only [sub_zero, mul_zero, add_zero] using
        ((h1.sub h2).add (h3.const_mul (1 / 4 : ℝ))).add h4
    refine hlim.congr fun n ↦ ?_
    have hform := formBilin_sub_proj_eq_pos hV (u (σ n)) u₀
    change formBilin s V (u (σ n)) (z n - z₀) - formBilin s V u₀ (z n - z₀) =
      specNorm s V (z n - z₀) ^ 2 at hform
    rw [energyDeriv_def, energyDeriv_def]
    linarith [hform]
  have hu_spec_sq : Tendsto (fun n ↦ specNorm s V (u (σ n) - u₀) ^ 2) atTop (𝓝 0) := by
    have hsum := by simpa only [add_zero] using hy_spec_tend.add hz_spec_tend
    refine hsum.congr fun n ↦ ?_
    rw [specNorm_sq_eq_specNorm_negProj_add_posProj hV (u (σ n) - u₀), map_sub, map_sub]
  have hu_spec : Tendsto (fun n ↦ specNorm s V (u (σ n) - u₀)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (specNorm s V (u (σ n) - u₀) ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hu_spec_sq
    refine hsqrt.congr fun n ↦ ?_
    rw [Real.sqrt_sq (specNorm_nonneg s V _)]
  obtain ⟨c₁, _, hc₁_pos, _, hc_equiv⟩ := exists_specNorm_equiv hV
  refine ⟨u₀, σ, hσ, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by
    simpa only [mul_zero] using hu_spec.const_mul c₁⁻¹)
  exact (le_div_iff₀' hc₁_pos).mpr (hc_equiv (u (σ n) - u₀)).1 |>.trans_eq (by ring)

/-- Lemma 2.3, global form: `energyFunctional` satisfies the global Palais–Smale
condition `TauCeti.IsPalaisSmale`. -/
theorem isPalaisSmale_energyFunctional {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (hq : HasNonlinearityAssumption s q g) :
    TauCeti.IsPalaisSmale (energyFunctional hs₀ hs₁ ht₀ V hK q g) :=
  fun c ↦ isPalaisSmaleAt_energyFunctional hs₀ hs₁ ht₀ hV hK hq c

end PalaisSmaleCondition

end Papers.arxiv_2402_12006
