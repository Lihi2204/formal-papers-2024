module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bakhtawar, C. Carminati, S. Marmi,
   "Global and local minima of $\alpha$-Brjuno functions", arXiv:2401.17679 (v2),
   https://arxiv.org/abs/2401.17679, DOI: https://doi.org/10.1007/s00605-025-02074-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17679.Defs
public import Papers.arxiv_2401_17679.CaseAlphaHalf
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Scaling Behaviour and Local Minima of $B_{1/2}$ at Preimages of $\gamma$

Formalization of Subsection 5.2 and the preimage local-minima claim
(`BCM.tex:326`) of Bakhtawar--Carminati--Marmi (`arXiv:2401.17679v2`,
`BCM.tex:326, 1181-1241`) under standard Lean axioms only:
- **Theorem 5.5 (`\label{SLB1/2}`, `BCM.tex:1181-1241`)**: cusp-like scaling bound
  `brjunoFun_half_cusp_min_silverInv` on $(0, 1/2)$ and `brjunoFun_half_cusp_min_silverInv_Icc`
  on $[0, 1/2]$ ($B_{1/2}(x) - B_{1/2}(\gamma) \ge c |x - \gamma|^{1/2}$).
- **Preimages of $\gamma$ under $A_{1/2}$ (`BCM.tex:326`)**: every $\nu \in \mathbb{R}$ whose
  orbit hits $\gamma$ under $A_{1/2}$ is a local cusp-like minimum of $B_{1/2}$
  (`brjunoFun_half_cusp_min_of_orbit_eq_silverInv`,
  `isLocalMin_brjunoFun_half_of_orbit_eq_silverInv`,
  `isLocalMin_brjunoFun_half_of_iterate_eq_silverInv`).
-/

public section

open Filter Function Set
open scoped ENNReal

namespace Papers.arxiv_2401_17679

/-! ### Numerical Estimates for $\gamma$, $g$, and $B_{1/2}(\gamma)$ -/

section NumericalBounds

private lemma irrational_goldenInv : Irrational goldenInv := by
  rw [goldenInv_eq_goldenRatio_sub_one]
  simpa [sub_eq_add_neg] using Real.goldenRatio_irrational.add_intCast (-1)

private lemma brjunoFun_half_silverInv_ne_top : brjunoFun (1 / 2) silverInv ≠ ⊤ := by
  rw [brjunoFun_half_silverInv]; exact ENNReal.ofReal_ne_top

private lemma lt_sqrt_num {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 2 < b) : a < Real.sqrt b :=
  Real.sqrt_sq ha ▸ Real.sqrt_lt_sqrt (sq_nonneg a) h

private lemma sqrt_lt_num {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a < b ^ 2) :
    Real.sqrt a < b := Real.sqrt_sq hb ▸ Real.sqrt_lt_sqrt ha h

private lemma sqrt_two_gt_d5 : (141421 : ℝ) / 100000 < Real.sqrt 2 :=
  lt_sqrt_num (by norm_num) (by norm_num)

private lemma sqrt_two_lt_d5 : Real.sqrt 2 < (141422 : ℝ) / 100000 :=
  sqrt_lt_num (by norm_num) (by norm_num) (by norm_num)

private lemma log_le_log_add_div_sub_one {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    Real.log x ≤ Real.log r + (x / r - 1) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hr)
  rw [Real.log_div hx.ne' hr.ne'] at h; linarith

private lemma log_twelve_fifths :
    Real.log (12 / 5 : ℝ) = 2 * Real.log 2 + Real.log 3 - Real.log 5 := by
  rw [show (12 / 5 : ℝ) = (2 ^ 2 * 3) / 5 by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring

private lemma log_silverVal_bounds :
    2 * Real.log 2 + Real.log 3 - Real.log 5 + (17 - 12 * Real.sqrt 2) / 5 ≤ Real.log silverVal ∧
      Real.log silverVal ≤
        2 * Real.log 2 + Real.log 3 - Real.log 5 + (5 * Real.sqrt 2 - 7) / 12 := by
  have hpos : 0 < silverVal := by rw [silverVal_eq_two_add_silverInv]; linarith [silverInv_pos]
  have hlog : Real.log silverVal = Real.log (12 / 5) + Real.log (5 * silverVal / 12) := by
    nth_rw 1 [show silverVal = (12 / 5 : ℝ) * (5 * silverVal / 12) by ring]
    rw [Real.log_mul (by norm_num) (by positivity)]
  have hinv : (5 * silverVal / 12)⁻¹ = 12 * silverInv / 5 := by
    rw [inv_div, show 12 / (5 * silverVal) = (12 / 5 : ℝ) * silverVal⁻¹ by ring,
      silverVal_eq_inv_silverInv, inv_inv]; ring
  have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 5 * silverVal / 12)
  have h2 := log_le_log_add_div_sub_one hpos (by norm_num : (0 : ℝ) < 12 / 5)
  rw [hinv, silverInv_def] at h1; rw [log_twelve_fifths] at hlog h2
  rw [silverVal_def] at hlog h1 h2 ⊢; exact ⟨by linarith, by linarith⟩

private lemma silverHalfVal_bounds :
    (15045 : ℝ) / 10000 < -Real.log silverInv / (1 - silverInv) ∧
      -Real.log silverInv / (1 - silverInv) < 150465 / 100000 := by
  have hinv : (1 - silverInv)⁻¹ = 1 + Real.sqrt 2 / 2 := inv_eq_of_mul_eq_one_right <| by
    rw [silverInv_def]; have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination -(1 / 2 : ℝ) * h2
  rw [show -Real.log silverInv / (1 - silverInv) = Real.log silverVal * (1 + Real.sqrt 2 / 2) by
    rw [div_eq_mul_inv, hinv, silverVal_eq_inv_silverInv, Real.log_inv]]
  have hlog_nn : 0 ≤ Real.log silverVal := by
    rw [silverVal_eq_inv_silverInv, Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos silverInv_pos.le (by linarith [silverInv_lt_one_half]))
  have hlo : (88134 : ℝ) / 100000 < Real.log silverVal := by linarith [log_silverVal_bounds.1,
    Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9, sqrt_two_lt_d5]
  have hhi : Real.log silverVal < 88140 / 100000 := by linarith [log_silverVal_bounds.2,
    Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, sqrt_two_lt_d5]
  exact ⟨lt_trans (by norm_num) (mul_lt_mul'' hlo (by linarith [sqrt_two_gt_d5] :
      (1707105 : ℝ) / 1000000 < 1 + Real.sqrt 2 / 2) (by norm_num) (by norm_num)),
    lt_trans (mul_lt_mul'' hhi (by linarith [sqrt_two_lt_d5] :
      1 + Real.sqrt 2 / 2 < 170711 / 100000) hlog_nn (by positivity)) (by norm_num)⟩

private lemma brjunoFun_half_silverInv_toReal :
    (brjunoFun (1 / 2) silverInv).toReal = -Real.log silverInv / (1 - silverInv) := by
  rw [brjunoFun_half_silverInv, ENNReal.toReal_ofReal (by linarith [silverHalfVal_bounds.1])]

private lemma phi0_two_fifths_excess_gt :
    (1 : ℝ) / 100 < -Real.log (2 / 5) + (2 / 5) * (brjunoFun (1 / 2) silverInv).toReal -
      (brjunoFun (1 / 2) silverInv).toReal := by
  rw [brjunoFun_half_silverInv_toReal, show -Real.log (2 / 5 : ℝ) = Real.log 5 - Real.log 2 by
    rw [Real.log_div (by norm_num) (by norm_num)]; ring]
  linarith [Real.log_five_gt_d9, Real.log_two_lt_d9, silverHalfVal_bounds.2]

private lemma phi1_two_fifths_excess_gt :
    (3 : ℝ) / 1000 < Real.log (12 / 5) +
      (-Real.log (2 / 5) + (2 / 5) * (brjunoFun (1 / 2) silverInv).toReal) / (12 / 5) -
      (brjunoFun (1 / 2) silverInv).toReal := by
  rw [brjunoFun_half_silverInv_toReal, show -Real.log (2 / 5 : ℝ) = Real.log 5 - Real.log 2 by
    rw [Real.log_div (by norm_num) (by norm_num)]; ring]
  linarith [log_twelve_fifths, Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9, silverHalfVal_bounds.2]

end NumericalBounds

/-! ### $\Psi(t) = (2 + t)^{-1}$, Base Region $(0, 2/5]$, and Step-1 Seed -/

section BaseRegions

private noncomputable def psiHalf (t : ℝ) : ℝ := (2 + t)⁻¹
private noncomputable def psiHalfInv (t : ℝ) : ℝ := t⁻¹ - 2

private lemma alphaGaussMap_half_of_mem_Ioo {x : ℝ} (hx0 : 2 / 5 < x) (hx1 : x < 1 / 2) :
    alphaGaussMap (1 / 2) x = 1 / x - 2 := by
  have hx : 0 < x := by linarith
  have h1 : 2 < x⁻¹ := (lt_inv_comm₀ (by norm_num) hx).mpr (by linarith)
  have h2 : x⁻¹ < 5 / 2 := (inv_lt_comm₀ hx (by norm_num)).mpr (by linarith)
  have hfl : ⌊x⁻¹ - 1 / 2 + 1⌋ = 2 := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [alphaGaussMap_of_ne_zero hx.ne', hfl, Int.cast_ofNat, abs_of_pos (by linarith), one_div]

private lemma psiHalf_mem_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    psiHalf t ∈ Ioo (2 / 5) (1 / 2) :=
  ⟨(lt_inv_comm₀ (by norm_num) (by linarith)).mpr (by linarith),
    (inv_lt_comm₀ (by linarith) (by norm_num)).mpr (by linarith)⟩

private lemma alphaGaussMap_half_psiHalf {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    alphaGaussMap (1 / 2) (psiHalf t) = t := by
  have hm := psiHalf_mem_Ioo ht0 ht1
  rw [alphaGaussMap_half_of_mem_Ioo hm.1 hm.2, psiHalf, one_div, inv_inv]; ring

private lemma psiHalf_psiHalfInv (t : ℝ) : psiHalf (psiHalfInv t) = t := by
  rw [psiHalf, psiHalfInv, add_sub_cancel, inv_inv]

private lemma psiHalfInv_mem_Ioo {t : ℝ} (ht0 : 2 / 5 < t) (ht1 : t < 1 / 2) :
    psiHalfInv t ∈ Ioo 0 (1 / 2) := by
  have htpos : 0 < t := by linarith
  have h1 : 2 < t⁻¹ := (lt_inv_comm₀ (by norm_num) htpos).mpr (by linarith)
  have h2 : t⁻¹ < 5 / 2 := (inv_lt_comm₀ htpos (by norm_num)).mpr (by linarith)
  dsimp [psiHalfInv]; exact ⟨by linarith, by linarith⟩

private lemma brjunoFun_half_toReal_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (hfin : brjunoFun (1 / 2) t ≠ ⊤) :
    brjunoFun (1 / 2) (alphaGaussMap (1 / 2) t) ≠ ⊤ ∧ (brjunoFun (1 / 2) t).toReal =
      -Real.log t + t * (brjunoFun (1 / 2) (alphaGaussMap (1 / 2) t)).toReal := by
  have hfe := brjunoFun_half_eq_add_mul ht0 ht1
  have hmul : ENNReal.ofReal t * brjunoFun (1 / 2) (alphaGaussMap (1 / 2) t) ≠ ⊤ :=
    fun ht ↦ hfin (by rw [hfe, ht, add_top])
  have hto := congrArg ENNReal.toReal hfe
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hmul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ht0.le,
    ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos ht0.le (ht1.le.trans (by norm_num))))]
    at hto
  exact ⟨fun ht ↦ hmul (by rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht0).ne']), hto⟩

private lemma brjunoFun_half_psiHalf_ne_top {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (hfin : brjunoFun (1 / 2) (psiHalf t) ≠ ⊤) :
    brjunoFun (1 / 2) t ≠ ⊤ ∧ (brjunoFun (1 / 2) (psiHalf t)).toReal =
      -Real.log (psiHalf t) + psiHalf t * (brjunoFun (1 / 2) t).toReal := by
  have hm := psiHalf_mem_Ioo ht0 ht1
  have hrec := brjunoFun_half_toReal_eq (by linarith [hm.1]) hm.2 hfin
  rwa [alphaGaussMap_half_psiHalf ht0 ht1] at hrec

private lemma brjunoFun_half_ge_phi0 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (hfin : brjunoFun (1 / 2) t ≠ ⊤) :
    -Real.log t + t * (brjunoFun (1 / 2) silverInv).toReal ≤ (brjunoFun (1 / 2) t).toReal := by
  obtain ⟨hA, heq⟩ := brjunoFun_half_toReal_eq ht0 ht1 hfin
  rw [heq]; linarith [mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hA (brjunoFun_half_ge_silverInv (alphaGaussMap (1 / 2) t))) ht0.le]

private lemma strictAntiOn_phi0 :
    StrictAntiOn (fun t : ℝ ↦ -Real.log t + t * (brjunoFun (1 / 2) silverInv).toReal)
      (Ioc 0 (2 / 5)) := by
  have hlog : ContinuousOn Real.log (Ioc (0 : ℝ) (2 / 5)) :=
    Real.continuousOn_log.mono fun _ hx ↦ hx.1.ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (2 / 5))
    (hlog.neg.add (continuous_id.continuousOn.mul continuousOn_const)) fun t ht ↦ ?_
  rw [interior_Ioc] at ht
  have hd : HasDerivAt (fun s : ℝ ↦ -Real.log s + s * (brjunoFun (1 / 2) silverInv).toReal)
      (-(t⁻¹) + (brjunoFun (1 / 2) silverInv).toReal) t :=
    ((Real.hasDerivAt_log ht.1.ne').neg.add ((hasDerivAt_id' t).mul_const _)).congr_deriv (by ring)
  have hinv_gt : (5 / 2 : ℝ) < t⁻¹ := (lt_inv_comm₀ (by norm_num) ht.1).mpr (by linarith [ht.2])
  rw [hd.deriv, brjunoFun_half_silverInv_toReal]; linarith [silverHalfVal_bounds.2]

private lemma cusp_bound_left_Ioc {x : ℝ} (hx0 : 0 < x) (hx_le : x ≤ 2 / 5)
    (hfin : brjunoFun (1 / 2) x ≠ ⊤) :
    (1 / 100 : ℝ) * |x - silverInv| ^ (1 / 2 : ℝ) ≤
      (brjunoFun (1 / 2) x).toReal - (brjunoFun (1 / 2) silverInv).toReal := by
  have hphi0_le : -Real.log (2 / 5) + (2 / 5) * (brjunoFun (1 / 2) silverInv).toReal ≤
      -Real.log x + x * (brjunoFun (1 / 2) silverInv).toReal := hx_le.eq_or_lt.elim
    (fun h ↦ h ▸ le_rfl) fun h ↦ (strictAntiOn_phi0 ⟨hx0, hx_le⟩ ⟨by norm_num, le_rfl⟩ h).le
  have hdiff :
      (1 / 100 : ℝ) ≤ (brjunoFun (1 / 2) x).toReal - (brjunoFun (1 / 2) silverInv).toReal :=
    by linarith [brjunoFun_half_ge_phi0 hx0 (by linarith) hfin, hphi0_le, phi0_two_fifths_excess_gt]
  have habs : |x - silverInv| ≤ 1 :=
    abs_le.mpr ⟨by linarith [silverInv_lt_one_half], by linarith [silverInv_pos]⟩
  linarith [mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 1 / 100)
    (Real.rpow_le_one (abs_nonneg _) habs (by norm_num : (0 : ℝ) ≤ 1 / 2))]

private lemma strictAntiOn_phi1 :
    StrictAntiOn (fun t : ℝ ↦ Real.log (2 + t) +
        (-Real.log t + t * (brjunoFun (1 / 2) silverInv).toReal) / (2 + t))
      (Ioc 0 (2 / 5)) := by
  let b := (brjunoFun (1 / 2) silverInv).toReal
  have hlog1 : ContinuousOn (fun t : ℝ ↦ Real.log (2 + t)) (Ioc 0 (2 / 5)) :=
    Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
      fun x hx ↦ (by linarith [hx.1] : 2 + x ≠ 0)
  have hlog0 : ContinuousOn Real.log (Ioc (0 : ℝ) (2 / 5)) :=
    Real.continuousOn_log.mono fun _ hx ↦ hx.1.ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (2 / 5))
    (hlog1.add ((hlog0.neg.add (continuous_id.continuousOn.mul continuousOn_const)).div
      (continuous_const.add continuous_id).continuousOn
        fun x hx ↦ (by linarith [hx.1] : 2 + x ≠ 0)))
    fun t ht ↦ ?_
  rw [interior_Ioc] at ht; have h2t : 0 < 2 + t := by linarith [ht.1]
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (2 + s)) (1 / (2 + t)) t := by
    simpa using ((hasDerivAt_id' t).const_add 2).log h2t.ne'
  have hdnum : HasDerivAt (fun s : ℝ ↦ -Real.log s + s * b) (-t⁻¹ + b) t :=
    ((Real.hasDerivAt_log ht.1.ne').neg.add ((hasDerivAt_id' t).mul_const b)).congr_deriv (by ring)
  have hd : HasDerivAt (fun s : ℝ ↦ Real.log (2 + s) + (-Real.log s + s * b) / (2 + s))
      (1 / (2 + t) + ((-t⁻¹ + b) * (2 + t) - (-Real.log t + t * b) * 1) / (2 + t) ^ 2) t :=
    hd1.add (hdnum.div ((hasDerivAt_id' t).const_add 2) h2t.ne')
  rw [hd.deriv, show 1 / (2 + t) +
      ((-t⁻¹ + b) * (2 + t) - (-Real.log t + t * b) * 1) / (2 + t) ^ 2 =
      (1 + t - 2 * t⁻¹ + Real.log t + 2 * b) / (2 + t) ^ 2 by field_simp [ht.1.ne', h2t.ne']; ring]
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos h2t)
  have hinv_gt : (5 / 2 : ℝ) < t⁻¹ := (lt_inv_comm₀ (by norm_num) ht.1).mpr (by linarith [ht.2])
  have hb_lt : b < 150465 / 100000 := by
    change (brjunoFun (1 / 2) silverInv).toReal < _
    rw [brjunoFun_half_silverInv_toReal]; exact silverHalfVal_bounds.2
  linarith [ht.2, Real.log_neg ht.1 (by linarith [ht.2])]

private lemma excess_psiHalf_ge_seed {x₀ : ℝ} (hx0 : 0 < x₀) (hx_lt : x₀ < 2 / 5)
    (hfin : brjunoFun (1 / 2) (psiHalf x₀) ≠ ⊤) :
    (3 : ℝ) / 1000 ≤
      (brjunoFun (1 / 2) (psiHalf x₀)).toReal - (brjunoFun (1 / 2) silverInv).toReal := by
  obtain ⟨hx0_fin, heq⟩ := brjunoFun_half_psiHalf_ne_top hx0 (by linarith) hfin
  have hphi1_ge : Real.log (2 + x₀) +
      (-Real.log x₀ + x₀ * (brjunoFun (1 / 2) silverInv).toReal) / (2 + x₀) ≤
      (brjunoFun (1 / 2) (psiHalf x₀)).toReal := by
    rw [heq, show -Real.log (psiHalf x₀) = Real.log (2 + x₀) by rw [psiHalf, Real.log_inv, neg_neg],
      psiHalf, inv_mul_eq_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (brjunoFun_half_ge_phi0 hx0 (by linarith) hx0_fin) (by linarith))
  have hmono := (strictAntiOn_phi1 ⟨hx0, hx_lt.le⟩ ⟨by norm_num, le_rfl⟩ hx_lt).le
  norm_num at hmono; linarith [hphi1_ge, hmono, phi1_two_fifths_excess_gt]

end BaseRegions

/-! ### Pell Sequence, Exact Two-Step Recurrence, and Bound on $(\gamma, 1/2)$ -/

section PellAndRightRegion

private def pell : ℕ → ℕ | 0 => 0 | 1 => 1 | n + 2 => 2 * pell (n + 1) + pell n

private lemma pell_pos : ∀ {n : ℕ}, 1 ≤ n → 0 < pell n
  | 0, hn => by omega | 1, _ => by decide
  | m + 2, _ => by have := pell_pos (n := m + 1) (by omega); simp only [pell]; omega

private lemma pell_ge_id : ∀ n : ℕ, n ≤ pell n
  | 0 => by decide | 1 => by decide
  | m + 2 => by have := pell_ge_id (m + 1); simp only [pell]; omega

private lemma pell_le_succ : ∀ n : ℕ, pell n ≤ pell (n + 1)
  | 0 => by decide | m + 1 => by simp only [pell]; omega

private lemma pell_cassini : ∀ k : ℕ,
    (pell (k + 1) : ℤ) * pell (k + 1) - (pell k : ℤ) * pell (k + 2) = (-1 : ℤ) ^ k
  | 0 => by decide
  | k + 1 => by
    have h2 : (pell (k + 2) : ℤ) = 2 * pell (k + 1) + pell k := by exact_mod_cast rfl
    have h3 : (pell (k + 3) : ℤ) = 2 * pell (k + 2) + pell (k + 1) := by exact_mod_cast rfl
    rw [show k + 1 + 1 = k + 2 by rfl, show k + 1 + 2 = k + 3 by rfl, h3, pow_succ]
    linear_combination -(pell_cassini k) + (pell (k + 2) : ℤ) * h2

private noncomputable def pellRatio (k : ℕ) : ℝ := (pell k : ℝ) / (pell (k + 1) : ℝ)
private lemma pellRatio_one : pellRatio 1 = 1 / 2 := by norm_num [pellRatio, pell]
private lemma pellRatio_pos {k : ℕ} (hk : 1 ≤ k) : 0 < pellRatio k :=
  div_pos (by exact_mod_cast pell_pos hk) (by exact_mod_cast pell_pos (by omega : 1 ≤ k + 1))
private lemma pellRatio_irrational_ne {y : ℝ} (hy : Irrational y) (k : ℕ) : y ≠ pellRatio k :=
  fun h ↦ hy.ne_rat ((pell k : ℚ) / (pell (k + 1) : ℚ)) (by rw [h, pellRatio]; push_cast; rfl)

private lemma psiHalfInv_pellRatio_succ (k : ℕ) :
    psiHalfInv (pellRatio (k + 1)) = pellRatio k := by
  have hp : (pell (k + 1) : ℝ) ≠ 0 := by exact_mod_cast (pell_pos (by omega : 1 ≤ k + 1)).ne'
  rw [psiHalfInv, pellRatio, pellRatio, inv_div,
    show pell (k + 2) = 2 * pell (k + 1) + pell k from rfl]
  push_cast; field_simp [hp]; ring

private lemma psiHalf_iterate_succ (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (psiHalf)^[k + 1] t = ((pell (k + 1) : ℝ) + (pell k : ℝ) * t) /
      ((pell (k + 2) : ℝ) + (pell (k + 1) : ℝ) * t) := by
  induction k with
  | zero => simp [psiHalf, pell]
  | succ k ih =>
    have hp : (0 : ℝ) < pell (k + 2) := by exact_mod_cast pell_pos (by omega : 1 ≤ k + 2)
    have hden : 0 < (pell (k + 2) : ℝ) + (pell (k + 1) : ℝ) * t := by positivity
    have h3 : (pell (k + 3) : ℝ) = 2 * pell (k + 2) + pell (k + 1) := by exact_mod_cast rfl
    have h2 : (pell (k + 2) : ℝ) = 2 * pell (k + 1) + pell k := by exact_mod_cast rfl
    rw [Function.iterate_succ_apply', ih, psiHalf, show k + 1 + 1 = k + 2 by rfl,
      show k + 1 + 2 = k + 3 by rfl, show (2 : ℝ) + ((pell (k + 1) : ℝ) + (pell k : ℝ) * t) /
          ((pell (k + 2) : ℝ) + (pell (k + 1) : ℝ) * t) =
        ((pell (k + 3) : ℝ) + (pell (k + 2) : ℝ) * t) /
          ((pell (k + 2) : ℝ) + (pell (k + 1) : ℝ) * t) by
        field_simp [hden.ne']; rw [h3, h2]; ring, inv_div]

private lemma psiHalf_iterate_silverInv (k : ℕ) : (psiHalf)^[k] silverInv = silverInv := by
  have hs : psiHalf silverInv = silverInv := by
    rw [psiHalf, ← silverVal_eq_two_add_silverInv, silverVal_eq_inv_silverInv, inv_inv]
  induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, hs]

private lemma psiHalf_iterate_diff (k : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (psiHalf)^[k + 1] t - (psiHalf)^[k + 1] s = (-1 : ℝ) ^ k * (s - t) /
      (((pell (k + 2) : ℝ) + (pell (k + 1) : ℝ) * t) *
        ((pell (k + 2) : ℝ) + (pell (k + 1) : ℝ) * s)) := by
  rw [psiHalf_iterate_succ k ht, psiHalf_iterate_succ k hs]
  have hp : (0 : ℝ) < pell (k + 2) := by exact_mod_cast pell_pos (by omega : 1 ≤ k + 2)
  have hdt : 0 < (pell (k + 2) : ℝ) + (pell (k + 1) : ℝ) * t := by positivity
  have hds : 0 < (pell (k + 2) : ℝ) + (pell (k + 1) : ℝ) * s := by positivity
  have hcas : (pell (k + 1) : ℝ) * pell (k + 1) - (pell k : ℝ) * pell (k + 2) = (-1 : ℝ) ^ k := by
    exact_mod_cast pell_cassini k
  field_simp [hdt.ne', hds.ne']; linear_combination (s - t) * hcas

private lemma psiHalf_iterate_odd_sub_bounds (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < silverInv) :
    silverInv < (psiHalf)^[2 * n + 1] t ∧
      (psiHalf)^[2 * n + 1] t - silverInv ≤ 1 / (pell (2 * n + 2) : ℝ) ^ 2 := by
  have hd := psiHalf_iterate_diff (2 * n) silverInv_pos.le ht0
  rw [psiHalf_iterate_silverInv, show (-1 : ℝ) ^ (2 * n) = 1 by simp [pow_mul], one_mul] at hd
  have hp2 : (0 : ℝ) < pell (2 * n + 2) := by exact_mod_cast pell_pos (by omega : 1 ≤ 2 * n + 2)
  have hd1 : (pell (2 * n + 2) : ℝ) ≤ (pell (2 * n + 2) : ℝ) + (pell (2 * n + 1) : ℝ) * t :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) ht0)
  have hd2 : (pell (2 * n + 2) : ℝ) ≤
      (pell (2 * n + 2) : ℝ) + (pell (2 * n + 1) : ℝ) * silverInv :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) silverInv_pos.le)
  have hdp := mul_pos (hp2.trans_le hd1) (hp2.trans_le hd2)
  refine ⟨by linarith [div_pos (sub_pos.mpr ht1) hdp], hd ▸
    (div_le_div_of_nonneg_right (by linarith [silverInv_lt_one_half]) hdp.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hp2)
        (by rw [sq]; exact mul_le_mul hd1 hd2 hp2.le (hp2.trans_le hd1).le))⟩

private lemma exists_pellRatio_odd_lt {y : ℝ} (hy : silverInv < y) :
    ∃ n : ℕ, pellRatio (2 * n + 3) < y := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (y - silverInv))
  have hzero : (psiHalf)^[2 * (N + 1) + 1] (0 : ℝ) = pellRatio (2 * N + 3) := by
    rw [psiHalf_iterate_succ (2 * (N + 1)) le_rfl]
    simp [pellRatio, show 2 * (N + 1) + 1 = 2 * N + 3 by ring,
      show 2 * (N + 1) + 2 = 2 * N + 3 + 1 by ring]
  have hsub := hzero ▸ (psiHalf_iterate_odd_sub_bounds (N + 1) le_rfl silverInv_pos).2
  have hp : (2 * (N + 1) + 2 : ℝ) ≤ (pell (2 * (N + 1) + 2) : ℝ) := by
    exact_mod_cast pell_ge_id (2 * (N + 1) + 2)
  have hN_lt : (N : ℝ) < (pell (2 * (N + 1) + 2) : ℝ) ^ 2 :=
    (by linarith : (N : ℝ) < 2 * (N + 1) + 2).trans_le
      (hp.trans (le_self_pow₀ (by linarith) (by omega)))
  have hp2_pos : 0 < (pell (2 * (N + 1) + 2) : ℝ) ^ 2 :=
    sq_pos_of_pos (by exact_mod_cast pell_pos (by omega : 1 ≤ 2 * (N + 1) + 2))
  exact ⟨N, by linarith [(div_lt_comm₀ hp2_pos (sub_pos.mpr hy)).mpr (hN.trans hN_lt)]⟩

private lemma psiHalfInv_preimage_aux : ∀ k : ℕ, 1 ≤ k → ∀ z : ℝ,
    (Odd k → pellRatio (k + 2) < z → z < pellRatio k →
      (psiHalfInv)^[k] z ∈ Ioo 0 (2 / 5) ∧ (psiHalf)^[k] ((psiHalfInv)^[k] z) = z) ∧
    (Even k → pellRatio k < z → z < pellRatio (k + 2) →
      (psiHalfInv)^[k] z ∈ Ioo 0 (2 / 5) ∧ (psiHalf)^[k] ((psiHalfInv)^[k] z) = z)
  | 0, hk, _ => by omega
  | 1, _, z => by
    refine ⟨fun _ hlo hhi ↦ ?_, fun hev ↦ by cases hev with | intro _ _ => omega⟩
    rw [show pellRatio 3 = 5 / 12 by norm_num [pellRatio, pell]] at hlo; rw [pellRatio_one] at hhi
    have h1 := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 0 < z)).mpr hhi
    have h2 := (inv_lt_inv₀ (by linarith : 0 < z) (by norm_num : (0 : ℝ) < 5 / 12)).mpr hlo
    norm_num at h1 h2; simp only [Function.iterate_one, psiHalfInv, mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, psiHalf_psiHalfInv z⟩
  | m + 2, _, z => by
    have ih := psiHalfInv_preimage_aux (m + 1) (by omega) (psiHalfInv z)
    have hst : ∀ a b : ℝ, 0 < a → a < z → z < b →
        psiHalfInv b < psiHalfInv z ∧ psiHalfInv z < psiHalfInv a ∧ psiHalf (psiHalfInv z) = z :=
      fun a b ha haz hzb ↦
        ⟨sub_lt_sub_right ((inv_lt_inv₀ ((ha.trans haz).trans hzb) (ha.trans haz)).mpr hzb) 2,
          sub_lt_sub_right ((inv_lt_inv₀ (ha.trans haz) ha).mpr haz) 2, psiHalf_psiHalfInv z⟩
    have hpr1 := psiHalfInv_pellRatio_succ (m + 1); have hpr3 := psiHalfInv_pellRatio_succ (m + 3)
    refine ⟨fun hodd hlo hhi ↦ ?_, fun hev hlo hhi ↦ ?_⟩
    · obtain ⟨h1, h2, hpsi⟩ := hst _ _ (pellRatio_pos (by omega : 1 ≤ m + 4)) hlo hhi
      rw [hpr1] at h1; rw [show m + 2 + 2 = m + 4 by rfl, hpr3] at h2
      obtain ⟨hmem, hback⟩ := ih.2 (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)) h1 h2
      rw [Function.iterate_succ_apply psiHalfInv (m + 1) z]
      exact ⟨hmem, by rw [Function.iterate_succ_apply', hback, hpsi]⟩
    · obtain ⟨h1, h2, hpsi⟩ := hst _ _ (pellRatio_pos (by omega : 1 ≤ m + 2)) hlo hhi
      rw [show m + 2 + 2 = m + 4 by rfl, hpr3] at h1; rw [hpr1] at h2
      obtain ⟨hmem, hback⟩ := ih.1 (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)) h1 h2
      rw [Function.iterate_succ_apply psiHalfInv (m + 1) z]
      exact ⟨hmem, by rw [Function.iterate_succ_apply', hback, hpsi]⟩

private lemma exists_preimage_Ioo_silverInv {y : ℝ} (hy_irr : Irrational y)
    (hy0 : silverInv < y) (hy1 : y < 1 / 2) :
    ∃ n : ℕ, ∃ x₀ ∈ Ioo (0 : ℝ) (2 / 5), (psiHalf)^[2 * n + 1] x₀ = y := by
  classical
  have hex := exists_pellRatio_odd_lt hy0
  have hy_lt_hi : y < pellRatio (2 * Nat.find hex + 1) := by
    cases hn : Nat.find hex with
    | zero => simpa [pellRatio_one] using hy1
    | succ m =>
      have hle : y ≤ pellRatio (2 * m + 3) := by
        by_contra hlt; push Not at hlt; exact Nat.find_min hex (by omega : m < Nat.find hex) hlt
      exact lt_of_le_of_ne hle (pellRatio_irrational_ne hy_irr (2 * m + 3))
  obtain ⟨hmem, hback⟩ := (psiHalfInv_preimage_aux (2 * Nat.find hex + 1) (by omega) y).1
    ⟨Nat.find hex, by ring⟩ (Nat.find_spec hex) hy_lt_hi
  exact ⟨Nat.find hex, (psiHalfInv)^[2 * Nat.find hex + 1] y, hmem, hback⟩

private lemma psiHalf_iterate_mem_Ioo {x₀ : ℝ} (hx0 : 0 < x₀) (hx_lt : x₀ < 2 / 5) (k : ℕ) :
    (psiHalf)^[k] x₀ ∈ Ioo 0 (1 / 2) := by
  induction k with
  | zero => simpa [mem_Ioo] using ⟨hx0, by linarith⟩
  | succ k ih => rw [Function.iterate_succ_apply']; have h := psiHalf_mem_Ioo ih.1 ih.2
                 exact ⟨by linarith [h.1], h.2⟩

private lemma psiHalf_iterate_ne_top_le {x₀ : ℝ} (hx0 : 0 < x₀) (hx_lt : x₀ < 2 / 5)
    {M : ℕ} (hfin : brjunoFun (1 / 2) ((psiHalf)^[M] x₀) ≠ ⊤) {k : ℕ} (hk : k ≤ M) :
    brjunoFun (1 / 2) ((psiHalf)^[k] x₀) ≠ ⊤ := by
  have hup : ∀ j : ℕ, brjunoFun (1 / 2) ((psiHalf)^[j] x₀) = ⊤ →
      brjunoFun (1 / 2) ((psiHalf)^[j + 1] x₀) = ⊤ := fun j htop ↦ by
    have hm := psiHalf_iterate_mem_Ioo hx0 hx_lt j; have hpm := psiHalf_mem_Ioo hm.1 hm.2
    rw [Function.iterate_succ_apply', brjunoFun_half_eq_add_mul (by linarith [hpm.1]) hpm.2,
      alphaGaussMap_half_psiHalf hm.1 hm.2, htop,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith [hpm.1])).ne', add_top]
  intro hk_top; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hreach : ∀ d : ℕ, brjunoFun (1 / 2) ((psiHalf)^[k + d] x₀) = ⊤ := fun d ↦ by
    induction d with | zero => simpa using hk_top | succ d ih => rw [← add_assoc]; exact hup _ ih
  exact hfin (hreach d)

private lemma silverVal_sub_b_pos : 0 < silverVal - (brjunoFun (1 / 2) silverInv).toReal := by
  rw [brjunoFun_half_silverInv_toReal, silverVal_def]
  linarith [sqrt_two_gt_d5, silverHalfVal_bounds.2]

private lemma brjuno_excess_step {x y : ℝ} (hx0 : 0 < x)
    (hfe : (brjunoFun (1 / 2) x).toReal = -Real.log x + x * (brjunoFun (1 / 2) y).toReal) :
    let b := (brjunoFun (1 / 2) silverInv).toReal
    x * ((brjunoFun (1 / 2) y).toReal - b) - (silverVal - b) * (x - silverInv) ≤
      (brjunoFun (1 / 2) x).toReal - b := by
  intro b
  have hb_eq : b = -Real.log silverInv + silverInv * b := by
    have hb_def : b = -Real.log silverInv / (1 - silverInv) := brjunoFun_half_silverInv_toReal
    have h1g : 1 - silverInv ≠ 0 := (sub_pos.mpr (silverInv_lt_one_half.trans (by norm_num))).ne'
    field_simp [h1g] at hb_def ⊢; linarith
  have hlog : 1 - x / silverInv ≤ -Real.log x + Real.log silverInv := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 silverInv_pos)
    rw [Real.log_div hx0.ne' silverInv_pos.ne'] at h1; linarith
  have hid : 1 - x / silverInv + (x - silverInv) * b = -(silverVal - b) * (x - silverInv) := by
    rw [silverVal_eq_inv_silverInv]; field_simp [silverInv_pos.ne']; ring
  linarith

private lemma excess_two_step {x₀ : ℝ} (hx0 : 0 < x₀) (hx_lt : x₀ < 2 / 5) (m : ℕ)
    (hfin : brjunoFun (1 / 2) ((psiHalf)^[2 * m + 3] x₀) ≠ ⊤) :
    let x := fun k ↦ (psiHalf)^[k] x₀
    let b := (brjunoFun (1 / 2) silverInv).toReal
    (brjunoFun (1 / 2) (x (2 * m + 3))).toReal - b ≥
      x (2 * m + 3) * x (2 * m + 2) * ((brjunoFun (1 / 2) (x (2 * m + 1))).toReal - b) := by
  intro x b
  have hstep : ∀ j, brjunoFun (1 / 2) (x (j + 1)) ≠ ⊤ →
      x (j + 1) * ((brjunoFun (1 / 2) (x j)).toReal - b) -
        (silverVal - b) * (x (j + 1) - silverInv) ≤
        (brjunoFun (1 / 2) (x (j + 1))).toReal - b := fun j hfj ↦ by
    have hxj := psiHalf_iterate_mem_Ioo hx0 hx_lt j
    have hx1_eq : x (j + 1) = psiHalf (x j) := Function.iterate_succ_apply' _ j x₀
    have hfe := (brjunoFun_half_psiHalf_ne_top hxj.1 hxj.2 (by simpa [x, hx1_eq] using hfj)).2
    rw [← hx1_eq] at hfe; exact brjuno_excess_step (psiHalf_iterate_mem_Ioo hx0 hx_lt (j + 1)).1 hfe
  have hs1 := hstep (2 * m + 1) (psiHalf_iterate_ne_top_le hx0 hx_lt hfin (by omega))
  have hs2 := hstep (2 * m + 2) hfin
  have hx3_pos : 0 < x (2 * m + 3) := (psiHalf_iterate_mem_Ioo hx0 hx_lt (2 * m + 3)).1
  have hx3_rec : x (2 * m + 3) * (2 + x (2 * m + 2)) = 1 := by
    rw [show x (2 * m + 3) = (2 + x (2 * m + 2))⁻¹ from Function.iterate_succ_apply' _ _ _]
    exact inv_mul_cancel₀ (by linarith [(psiHalf_iterate_mem_Ioo hx0 hx_lt (2 * m + 2)).1])
  have hg_rec : silverInv * (2 + silverInv) = 1 :=
    silverVal_eq_two_add_silverInv ▸ silverInv_mul_silverVal
  have halg : x (2 * m + 3) * (x (2 * m + 2) - silverInv) + (x (2 * m + 3) - silverInv) =
      (1 + silverInv) * (silverInv - x (2 * m + 3)) := by linear_combination hx3_rec - hg_rec
  have hx3_gt : silverInv < x (2 * m + 3) := by
    simpa [x, show 2 * (m + 1) + 1 = 2 * m + 3 by ring] using
      (psiHalf_iterate_odd_sub_bounds (m + 1) hx0.le (hx_lt.trans two_fifths_lt_silverInv)).1
  have hnonpos : (silverVal - b) *
      (x (2 * m + 3) * (x (2 * m + 2) - silverInv) + (x (2 * m + 3) - silverInv)) ≤ 0 := by
    rw [halg]; exact mul_nonpos_of_nonneg_of_nonpos silverVal_sub_b_pos.le
      (mul_nonpos_of_nonneg_of_nonpos (by linarith [silverInv_pos]) (by linarith))
  nlinarith [mul_le_mul_of_nonneg_left hs1 hx3_pos.le]

private lemma prod_psiHalf_telescope (x₀ : ℝ) (hx0 : 0 ≤ x₀) (m : ℕ) :
    ∏ j ∈ Finset.Ico 2 (m + 2), (psiHalf)^[j] x₀ =
      (2 + x₀) / ((pell (m + 2) : ℝ) + (pell (m + 1) : ℝ) * x₀) := by
  induction m with
  | zero => simp [pell]; field_simp [(by linarith : 2 + x₀ ≠ 0)]
  | succ m ih =>
    rw [show m + 1 + 2 = m + 2 + 1 by omega, Finset.prod_Ico_succ_top (by omega : 2 ≤ m + 2),
      ih, psiHalf_iterate_succ (m + 1) hx0,
      show m + 1 + 1 = m + 2 by rfl, show m + 1 + 2 = m + 3 by rfl]
    have hp2 : (0 : ℝ) < pell (m + 2) := by exact_mod_cast pell_pos (by omega : 1 ≤ m + 2)
    have hp3 : (0 : ℝ) < pell (m + 3) := by exact_mod_cast pell_pos (by omega : 1 ≤ m + 3)
    have hdm : 0 < (pell (m + 2) : ℝ) + (pell (m + 1) : ℝ) * x₀ := by positivity
    have hdm1 : 0 < (pell (m + 3) : ℝ) + (pell (m + 2) : ℝ) * x₀ := by positivity
    field_simp [hdm.ne', hdm1.ne']

private lemma prod_excess_ge (x₀ : ℝ) (hx0 : 0 < x₀) (hx_lt : x₀ < 2 / 5) :
    ∀ n : ℕ, brjunoFun (1 / 2) ((psiHalf)^[2 * n + 1] x₀) ≠ ⊤ →
      (∏ j ∈ Finset.Ico 2 (2 * n + 2), (psiHalf)^[j] x₀) *
        ((brjunoFun (1 / 2) (psiHalf x₀)).toReal - (brjunoFun (1 / 2) silverInv).toReal) ≤
        (brjunoFun (1 / 2) ((psiHalf)^[2 * n + 1] x₀)).toReal -
          (brjunoFun (1 / 2) silverInv).toReal
  | 0, _ => by simp
  | k + 1, hfin => by
    have hih := prod_excess_ge x₀ hx0 hx_lt k (psiHalf_iterate_ne_top_le hx0 hx_lt hfin (by omega))
    have h2x_pos : 0 ≤ (psiHalf)^[2 * k + 3] x₀ * (psiHalf)^[2 * k + 2] x₀ :=
      mul_nonneg (psiHalf_iterate_mem_Ioo hx0 hx_lt (2 * k + 3)).1.le
        (psiHalf_iterate_mem_Ioo hx0 hx_lt (2 * k + 2)).1.le
    rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by ring,
      Finset.prod_Ico_succ_top (by omega : 2 ≤ 2 * k + 3),
      show 2 * k + 3 = (2 * k + 2) + 1 by ring,
      Finset.prod_Ico_succ_top (by omega : 2 ≤ 2 * k + 2)]
    set P := ∏ j ∈ Finset.Ico 2 (2 * k + 2), (psiHalf)^[j] x₀
    set e1 := (brjunoFun (1 / 2) (psiHalf x₀)).toReal - (brjunoFun (1 / 2) silverInv).toReal
    calc (P * (psiHalf)^[2 * k + 2] x₀ * (psiHalf)^[2 * k + 3] x₀) * e1 =
        ((psiHalf)^[2 * k + 3] x₀ * (psiHalf)^[2 * k + 2] x₀) * (P * e1) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hih h2x_pos).trans (excess_two_step hx0 hx_lt k hfin)

private lemma cusp_bound_right {y : ℝ} (hy0 : silverInv < y) (hy1 : y < 1 / 2)
    (hfin : brjunoFun (1 / 2) y ≠ ⊤) :
    (3 : ℝ) / 1000 * |y - silverInv| ^ (1 / 2 : ℝ) ≤
      (brjunoFun (1 / 2) y).toReal - (brjunoFun (1 / 2) silverInv).toReal := by
  have hy_irr : Irrational y := by_contra fun h ↦ hfin (brjunoFun_of_not_irrational h)
  obtain ⟨n, x₀, hx₀_mem, hx₀_eq⟩ := exists_preimage_Ioo_silverInv hy_irr hy0 hy1
  have hprod_ge := prod_excess_ge x₀ hx₀_mem.1 hx₀_mem.2 n (hx₀_eq.symm ▸ hfin)
  have hfin1 : brjunoFun (1 / 2) (psiHalf x₀) ≠ ⊤ := by
    simpa using psiHalf_iterate_ne_top_le hx₀_mem.1 hx₀_mem.2 (hx₀_eq.symm ▸ hfin) (k := 1)
      (by omega)
  have hseed := excess_psiHalf_ge_seed hx₀_mem.1 hx₀_mem.2 hfin1
  have hp2 : (0 : ℝ) < pell (2 * n + 2) := by exact_mod_cast pell_pos (by omega : 1 ≤ 2 * n + 2)
  have htel : 1 / (pell (2 * n + 2) : ℝ) ≤ ∏ j ∈ Finset.Ico 2 (2 * n + 2), (psiHalf)^[j] x₀ := by
    rw [prod_psiHalf_telescope x₀ hx₀_mem.1.le (2 * n)]
    have hple : (pell (2 * n + 1) : ℝ) ≤ pell (2 * n + 2) := by exact_mod_cast pell_le_succ _
    have hden : 0 < (pell (2 * n + 2) : ℝ) + (pell (2 * n + 1) : ℝ) * x₀ := by
      linarith [mul_nonneg (Nat.cast_nonneg (pell (2 * n + 1))) hx₀_mem.1.le]
    rw [div_le_div_iff₀ hp2 hden]; nlinarith [hx₀_mem.1, hx₀_mem.2]
  have hsqrt : |y - silverInv| ^ (1 / 2 : ℝ) ≤ 1 / (pell (2 * n + 2) : ℝ) := by
    rw [abs_of_pos (sub_pos.mpr hy0), ← Real.sqrt_eq_rpow]
    have hsub : y - silverInv ≤ 1 / (pell (2 * n + 2) : ℝ) ^ 2 := by simpa [hx₀_eq] using
      (psiHalf_iterate_odd_sub_bounds n hx₀_mem.1.le (hx₀_mem.2.trans two_fifths_lt_silverInv)).2
    exact (Real.sqrt_le_sqrt hsub).trans_eq
      (by rw [one_div, Real.sqrt_inv, Real.sqrt_sq hp2.le, one_div])
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.Ico 2 (2 * n + 2), (psiHalf)^[j] x₀ :=
    Finset.prod_nonneg fun j _ ↦ (psiHalf_iterate_mem_Ioo hx₀_mem.1 hx₀_mem.2 j).1.le
  rw [hx₀_eq] at hprod_ge
  exact ((mul_le_mul_of_nonneg_left (hsqrt.trans htel) (by norm_num)).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hseed hprod_nn)).trans hprod_ge

end PellAndRightRegion

/-! ### Region $(2/5, \gamma)$ and Theorem 5.5 -/

section Theorem55

private lemma cusp_bound_middle {x : ℝ} (hx0 : 2 / 5 < x) (hx_lt : x < silverInv)
    (hfin : brjunoFun (1 / 2) x ≠ ⊤) :
    ((2 / 5 : ℝ) * (3 / 1000)) * |x - silverInv| ^ (1 / 2 : ℝ) ≤
      (brjunoFun (1 / 2) x).toReal - (brjunoFun (1 / 2) silverInv).toReal := by
  have hx_pos : 0 < x := by linarith
  have hx1 : x < 1 / 2 := hx_lt.trans silverInv_lt_one_half
  set y := psiHalfInv x
  have hy_eq : alphaGaussMap (1 / 2) x = y := by
    rw [alphaGaussMap_half_of_mem_Ioo hx0 hx1, one_div]; rfl
  have hy0 : silverInv < y := by
    have hinv : silverInv⁻¹ < x⁻¹ := (inv_lt_inv₀ silverInv_pos hx_pos).mpr hx_lt
    rw [← silverVal_eq_inv_silverInv, silverVal_eq_two_add_silverInv] at hinv
    change silverInv < x⁻¹ - 2; linarith
  obtain ⟨hy_fin, heq⟩ := brjunoFun_half_toReal_eq hx_pos hx1 hfin
  rw [hy_eq] at hy_fin heq; set b := (brjunoFun (1 / 2) silverInv).toReal
  have hstep : x * ((brjunoFun (1 / 2) y).toReal - b) ≤ (brjunoFun (1 / 2) x).toReal - b := by
    have h1 := brjuno_excess_step hx_pos heq
    have h2 := mul_nonneg silverVal_sub_b_pos.le (sub_pos.mpr hx_lt).le; linarith
  have hy_diff : silverInv - x ≤ y - silverInv := by
    have hs : silverInv⁻¹ = 2 + silverInv :=
      silverVal_eq_inv_silverInv ▸ silverVal_eq_two_add_silverInv
    have hy_sub : y - silverInv = (silverInv - x) / (x * silverInv) := by
      change x⁻¹ - 2 - silverInv = (silverInv - x) / (x * silverInv)
      rw [sub_sub, ← hs]; field_simp [hx_pos.ne', silverInv_pos.ne']
    rw [hy_sub]; exact le_div_self (sub_pos.mpr hx_lt).le (mul_pos hx_pos silverInv_pos)
      (by nlinarith [hx1, silverInv_lt_one_half])
  have hrpow : |x - silverInv| ^ (1 / 2 : ℝ) ≤ |y - silverInv| ^ (1 / 2 : ℝ) := by
    rw [abs_of_neg (sub_neg.mpr hx_lt), neg_sub, abs_of_pos (sub_pos.mpr hy0),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hy_diff
  have h1 : (2 / 5 : ℝ) * (3 / 1000) * |x - silverInv| ^ (1 / 2 : ℝ) ≤
      x * ((3 / 1000) * |y - silverInv| ^ (1 / 2 : ℝ)) := by
    rw [mul_assoc]; exact mul_le_mul hx0.le
      (mul_le_mul_of_nonneg_left hrpow (by norm_num)) (by positivity) hx_pos.le
  exact h1.trans ((mul_le_mul_of_nonneg_left
    (cusp_bound_right hy0 (psiHalfInv_mem_Ioo hx0 hx1).2 hy_fin) hx_pos.le).trans hstep)

/-- **Theorem (\label{SLB1/2}, `BCM.tex:1181-1187`, on $(0, 1/2)$)**:
there exists $c > 0$ such that $B_{1/2}(x) - B_{1/2}(\gamma) \ge c |x - \gamma|^{1/2}$
for all $x \in (0, 1/2)$. -/
theorem brjunoFun_half_cusp_min_silverInv :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
      ENNReal.ofReal (c * |x - silverInv| ^ (1 / 2 : ℝ)) ≤
        brjunoFun (1 / 2) x - brjunoFun (1 / 2) silverInv := by
  refine ⟨(2 / 5 : ℝ) * (3 / 1000), by norm_num, fun x hx ↦ ?_⟩
  by_cases hfin : brjunoFun (1 / 2) x = ⊤
  · rw [hfin, ENNReal.top_sub brjunoFun_half_silverInv_ne_top]; exact le_top
  have hreal_diff : ((2 / 5 : ℝ) * (3 / 1000)) * |x - silverInv| ^ (1 / 2 : ℝ) ≤
      (brjunoFun (1 / 2) x).toReal - (brjunoFun (1 / 2) silverInv).toReal := by
    rcases le_or_gt x (2 / 5) with hx_le | hx_gt
    · exact (mul_le_mul_of_nonneg_right (by norm_num)
        (Real.rpow_nonneg (abs_nonneg _) _)).trans (cusp_bound_left_Ioc hx.1 hx_le hfin)
    · rcases lt_trichotomy x silverInv with hx_lt | rfl | hx_gt_s
      · exact cusp_bound_middle hx_gt hx_lt hfin
      · simp
      · exact (mul_le_mul_of_nonneg_right (by norm_num)
          (Real.rpow_nonneg (abs_nonneg _) _)).trans (cusp_bound_right hx_gt_s hx.2 hfin)
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal brjunoFun_half_silverInv_ne_top,
    ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hreal_diff

/-- **Theorem (\label{SLB1/2}, extension to $[0, 1/2]$)**:
the sharp cusp bound holds on the closed interval $[0, 1/2]$. -/
theorem brjunoFun_half_cusp_min_silverInv_Icc :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc (0 : ℝ) (1 / 2),
      ENNReal.ofReal (c * |x - silverInv| ^ (1 / 2 : ℝ)) ≤
        brjunoFun (1 / 2) x - brjunoFun (1 / 2) silverInv := by
  obtain ⟨c, hc, hbound⟩ := brjunoFun_half_cusp_min_silverInv
  refine ⟨c, hc, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [brjunoFun_zero, ENNReal.top_sub brjunoFun_half_silverInv_ne_top]; exact le_top
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · have h12 : brjunoFun (1 / 2) (1 / 2 : ℝ) = ⊤ := by
        convert brjunoFun_rat (1 / 2 : ℝ) (1 / 2 : ℚ); norm_num
      rw [h12, ENNReal.top_sub brjunoFun_half_silverInv_ne_top]; exact le_top
    · exact hbound x ⟨hx0, hx1⟩

end Theorem55

/-! ### Local Minima at $A_{1/2}$-Preimages of $\gamma$ (`BCM.tex:326`) -/

section PreimageMinima

private lemma irrational_silverInv_half : Irrational silverInv := by
  rw [silverInv_def]
  simpa [sub_eq_add_neg] using irrational_sqrt_two.add_intCast (-1)

private lemma alphaOrbit_rat_of_rat_half (q : ℚ) (k : ℕ) :
    ∃ r : ℚ, alphaOrbit (1 / 2) (q : ℝ) k = (r : ℝ) := by
  induction k with
  | zero =>
    rw [alphaOrbit_zero, alphaMod_def]
    set m : ℤ := ⌊(q : ℝ) - alphaBar (1 / 2) + 1⌋
    rcases le_total 0 ((q : ℝ) - (m : ℝ)) with h | h
    · exact ⟨q - m, by rw [abs_of_nonneg h]; push_cast; rfl⟩
    · exact ⟨m - q, by rw [abs_of_nonpos h]; push_cast; ring⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    rw [alphaOrbit_succ, hr]
    by_cases hr0 : r = 0
    · exact ⟨0, by simp [hr0]⟩
    · have hr0' : (r : ℝ) ≠ 0 := by exact_mod_cast hr0
      rw [alphaGaussMap_of_ne_zero hr0']
      set m : ℤ := ⌊(r : ℝ)⁻¹ - (1 / 2 : ℝ) + 1⌋
      rcases le_total 0 ((r : ℝ)⁻¹ - (m : ℝ)) with h | h
      · exact ⟨r⁻¹ - m, by rw [abs_of_nonneg h]; push_cast; rfl⟩
      · exact ⟨m - r⁻¹, by rw [abs_of_nonpos h]; push_cast; ring⟩

private lemma irrational_of_alphaOrbit_half_irrational {ν : ℝ} {K : ℕ}
    (hK : Irrational (alphaOrbit (1 / 2) ν K)) : Irrational ν := by
  by_contra hnot
  simp only [Irrational, Set.mem_range, not_not] at hnot
  rcases hnot with ⟨q, rfl⟩
  obtain ⟨r, hr⟩ := alphaOrbit_rat_of_rat_half q K
  exact hK.ne_rat r hr

private lemma alphaOrbit_half_eq_iterate_alphaMod (ν : ℝ) (K : ℕ) :
    alphaOrbit (1 / 2) ν K = (alphaGaussMap (1 / 2))^[K] (alphaMod (1 / 2) ν) := by
  induction K with
  | zero => rw [alphaOrbit_zero, Function.iterate_zero_apply]
  | succ K ih => rw [alphaOrbit_succ, Function.iterate_succ_apply', ih]

private lemma alphaMod_half_lt_of_irrational {x : ℝ} (hx : Irrational x) :
    alphaMod (1 / 2) x < 1 / 2 := by
  have h := alphaMod_lt_alphaBar_of_rat_irrational (1 / 2 : ℚ) hx
  norm_num [alphaBar_half] at h
  exact h

private lemma brjunoFun_half_alphaMod_eq {x : ℝ} (hx : Irrational x) :
    brjunoFun (1 / 2) x = brjunoFun (1 / 2) (alphaMod (1 / 2) x) := by
  have hm : Irrational (alphaMod (1 / 2) x) := irrational_alphaMod hx
  have heq : alphaMod (1 / 2) (alphaMod (1 / 2) x) = alphaMod (1 / 2) x :=
    alphaMod_eq_self (by norm_num) (alphaMod_nonneg (1 / 2) x) (alphaMod_half_lt_of_irrational hx)
  have horb : ∀ j : ℕ, alphaOrbit (1 / 2) (alphaMod (1 / 2) x) j = alphaOrbit (1 / 2) x j := by
    intro j; induction j with
    | zero => simpa [alphaOrbit_zero] using heq
    | succ j ih => rw [alphaOrbit_succ, alphaOrbit_succ, ih]
  have hbeta : ∀ j : ℕ, alphaBeta (1 / 2) (alphaMod (1 / 2) x) j = alphaBeta (1 / 2) x j := by
    intro j; induction j with
    | zero => simp
    | succ j ih => rw [alphaBeta_succ, alphaBeta_succ, ih, horb]
  rw [brjunoFun_of_irrational hx, brjunoFun_of_irrational hm]
  congr 1 with j; rw [hbeta, horb]

private lemma brjunoFun_half_eq_partialSum_add_any {x : ℝ} (hx : Irrational x) (m : ℕ) :
    brjunoFun (1 / 2) x =
      ENNReal.ofReal (brjunoPartialSum (1 / 2) x m) +
        ENNReal.ofReal (alphaBeta (1 / 2) x (m + 1)) *
          brjunoFun (1 / 2) (alphaOrbit (1 / 2) x (m + 1)) := by
  have hm_irr : Irrational (alphaMod (1 / 2) x) := irrational_alphaMod hx
  have hm_pos : 0 < alphaMod (1 / 2) x :=
    lt_of_le_of_ne (alphaMod_nonneg (1 / 2) x) hm_irr.ne_zero.symm
  have hm_lt : alphaMod (1 / 2) x < 1 / 2 := alphaMod_half_lt_of_irrational hx
  have heq_m : alphaMod (1 / 2) (alphaMod (1 / 2) x) = alphaMod (1 / 2) x :=
    alphaMod_eq_self (by norm_num) hm_pos.le hm_lt
  have horb : ∀ j : ℕ, alphaOrbit (1 / 2) (alphaMod (1 / 2) x) j = alphaOrbit (1 / 2) x j := by
    intro j; induction j with
    | zero => simpa [alphaOrbit_zero] using heq_m
    | succ j ih => rw [alphaOrbit_succ, alphaOrbit_succ, ih]
  have hbeta : ∀ j : ℕ, alphaBeta (1 / 2) (alphaMod (1 / 2) x) j = alphaBeta (1 / 2) x j := by
    intro j; induction j with
    | zero => simp
    | succ j ih => rw [alphaBeta_succ, alphaBeta_succ, ih, horb]
  have hps : brjunoPartialSum (1 / 2) (alphaMod (1 / 2) x) m = brjunoPartialSum (1 / 2) x m := by
    simp only [brjunoPartialSum_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hbeta, horb]
  have hs := brjunoFun_eq_partialSum_add le_rfl (by norm_num) hm_irr hm_pos hm_lt m
  rw [← brjunoFun_half_alphaMod_eq hx, hps, hbeta,
    ← alphaOrbit_eq_iterate (by norm_num) hm_pos.le hm_lt (m + 1), horb] at hs
  exact hs

private lemma contDiffAt_alphaMod_half_of_irrational {y : ℝ} (hy : Irrational y) :
    ContDiffAt ℝ ⊤ (alphaMod (1 / 2)) y ∧ deriv (alphaMod (1 / 2)) y ≠ 0 := by
  have hy_int : ∀ m : ℤ, y ≠ m := fun m h ↦ hy ⟨m, by simpa using h.symm⟩
  have hyα_int : ∀ m : ℤ, y - (1 / 2 : ℝ) + 1 ≠ m := fun m h ↦
    hy.ne_rat (((2 * m - 1 : ℤ) : ℚ) / 2) (by push_cast; linarith)
  set m : ℤ := ⌊y - (1 / 2 : ℝ) + 1⌋
  have hlo : (m : ℝ) < y - (1 / 2 : ℝ) + 1 :=
    lt_of_le_of_ne (Int.floor_le _) (Ne.symm (hyα_int m))
  have hhi : y - (1 / 2 : ℝ) + 1 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hfl_eq : ∀ z ∈ Ioo ((m : ℝ) + 1 / 2 - 1) ((m : ℝ) + 1 / 2), ⌊z - (1 / 2 : ℝ) + 1⌋ = m :=
    fun z hz ↦ Int.floor_eq_iff.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rcases lt_or_gt_of_ne (hy_int m) with hlt | hgt
  · have hopen : IsOpen (Ioo ((m : ℝ) + 1 / 2 - 1) ((m : ℝ) + 1 / 2) ∩ Iio (m : ℝ)) :=
      isOpen_Ioo.inter isOpen_Iio
    have hymem : y ∈ Ioo ((m : ℝ) + 1 / 2 - 1) ((m : ℝ) + 1 / 2) ∩ Iio (m : ℝ) :=
      ⟨⟨by linarith, by linarith⟩, hlt⟩
    have hcongr : alphaMod (1 / 2) =ᶠ[nhds y] fun z ↦ (m : ℝ) - z :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hymem) fun z hz ↦ by
        rw [alphaMod_of_ge_half le_rfl, hfl_eq z hz.1, abs_of_neg (sub_neg.mpr hz.2), neg_sub]
    refine ⟨(contDiffAt_const.sub contDiffAt_id).congr_of_eventuallyEq hcongr, ?_⟩
    have hd := ((hasDerivAt_const y (m : ℝ)).sub (hasDerivAt_id y)).congr_of_eventuallyEq hcongr
    rw [hd.deriv]; norm_num
  · have hopen : IsOpen (Ioo ((m : ℝ) + 1 / 2 - 1) ((m : ℝ) + 1 / 2) ∩ Ioi (m : ℝ)) :=
      isOpen_Ioo.inter isOpen_Ioi
    have hymem : y ∈ Ioo ((m : ℝ) + 1 / 2 - 1) ((m : ℝ) + 1 / 2) ∩ Ioi (m : ℝ) :=
      ⟨⟨by linarith, by linarith⟩, hgt⟩
    have hcongr : alphaMod (1 / 2) =ᶠ[nhds y] fun z ↦ z - (m : ℝ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hymem) fun z hz ↦ by
        rw [alphaMod_of_ge_half le_rfl, hfl_eq z hz.1, abs_of_pos (sub_pos.mpr hz.2)]
    refine ⟨(contDiffAt_id.sub contDiffAt_const).congr_of_eventuallyEq hcongr, ?_⟩
    have hd := ((hasDerivAt_id y).sub (hasDerivAt_const y (m : ℝ))).congr_of_eventuallyEq hcongr
    rw [hd.deriv]; norm_num

private lemma contDiffAt_alphaGaussMap_half_of_irrational {y : ℝ} (hy : Irrational y) :
    ContDiffAt ℝ ⊤ (alphaGaussMap (1 / 2)) y ∧ deriv (alphaGaussMap (1 / 2)) y ≠ 0 := by
  obtain ⟨hmod_cd, hmod_d⟩ := contDiffAt_alphaMod_half_of_irrational hy.inv
  have hinv_cd : ContDiffAt ℝ ⊤ (fun z : ℝ ↦ z⁻¹) y := contDiffAt_id.inv hy.ne_zero
  have hcomp_cd : ContDiffAt ℝ ⊤ (fun z : ℝ ↦ alphaMod (1 / 2) z⁻¹) y := hmod_cd.comp y hinv_cd
  have hcongr : alphaGaussMap (1 / 2) =ᶠ[nhds y] fun z : ℝ ↦ alphaMod (1 / 2) z⁻¹ :=
    Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hy.ne_zero) fun z hz ↦ by
      rw [alphaGaussMap_of_ne_zero hz, alphaMod_of_ge_half le_rfl]
  have hd_mod : HasDerivAt (alphaMod (1 / 2)) (deriv (alphaMod (1 / 2)) y⁻¹) y⁻¹ :=
    (hmod_cd.differentiableAt (by simp)).hasDerivAt
  have hd_inv : HasDerivAt (fun z : ℝ ↦ z⁻¹) (-(y ^ 2)⁻¹) y := hasDerivAt_inv hy.ne_zero
  have hd_comp := (hd_mod.comp y hd_inv).congr_of_eventuallyEq hcongr
  refine ⟨hcomp_cd.congr_of_eventuallyEq hcongr, ?_⟩
  rw [hd_comp.deriv]
  exact mul_ne_zero hmod_d (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hy.ne_zero)))

private lemma contDiffAt_alphaOrbit_half_of_irrational {ν : ℝ} (hν : Irrational ν) (j : ℕ) :
    ContDiffAt ℝ ⊤ (fun z ↦ alphaOrbit (1 / 2) z j) ν ∧
      deriv (fun z ↦ alphaOrbit (1 / 2) z j) ν ≠ 0 := by
  induction j with
  | zero => simpa [alphaOrbit_zero] using contDiffAt_alphaMod_half_of_irrational hν
  | succ j ih =>
    obtain ⟨hj_cd, hj_d⟩ := ih
    have hstep :=
      contDiffAt_alphaGaussMap_half_of_irrational (irrational_alphaOrbit (α := 1 / 2) hν j)
    simp only [alphaOrbit_succ]
    refine ⟨hstep.1.comp ν hj_cd, ?_⟩
    have hd1 : HasDerivAt (alphaGaussMap (1 / 2))
        (deriv (alphaGaussMap (1 / 2)) (alphaOrbit (1 / 2) ν j)) (alphaOrbit (1 / 2) ν j) :=
      (hstep.1.differentiableAt (by simp)).hasDerivAt
    have hd2 : HasDerivAt (fun z ↦ alphaOrbit (1 / 2) z j)
        (deriv (fun z ↦ alphaOrbit (1 / 2) z j) ν) ν :=
      (hj_cd.differentiableAt (by simp)).hasDerivAt
    have hcomp : deriv (fun z ↦ alphaGaussMap (1 / 2) (alphaOrbit (1 / 2) z j)) ν =
        deriv (alphaGaussMap (1 / 2)) (alphaOrbit (1 / 2) ν j) *
          deriv (fun z ↦ alphaOrbit (1 / 2) z j) ν :=
      (hd1.comp ν hd2).deriv
    rw [hcomp]
    exact mul_ne_zero hstep.2 hj_d

private lemma contDiffAt_alphaBeta_half_of_irrational {ν : ℝ} (hν : Irrational ν) (j : ℕ) :
    ContDiffAt ℝ ⊤ (fun z ↦ alphaBeta (1 / 2) z j) ν := by
  induction j with
  | zero => simpa [alphaBeta_zero] using contDiffAt_const
  | succ j ih =>
    simpa [alphaBeta_succ] using ih.mul (contDiffAt_alphaOrbit_half_of_irrational hν j).1

private lemma contDiffAt_brjunoPartialSum_half_of_irrational {ν : ℝ} (hν : Irrational ν)
    (m : ℕ) :
    ContDiffAt ℝ ⊤ (fun z ↦ brjunoPartialSum (1 / 2) z m) ν := by
  have hsum : ContDiffAt ℝ ⊤ (fun z ↦ ∑ j ∈ Finset.range (m + 1),
      alphaBeta (1 / 2) z j * (-Real.log (alphaOrbit (1 / 2) z j))) ν := by
    refine ContDiffAt.sum fun j _ ↦ ?_
    have horb := (contDiffAt_alphaOrbit_half_of_irrational hν j).1
    have hbeta := contDiffAt_alphaBeta_half_of_irrational hν j
    have hlog :=
      ((Real.contDiffAt_log.mpr (irrational_alphaOrbit hν j).ne_zero).comp ν horb).neg
    exact hbeta.mul hlog
  simpa [brjunoPartialSum_def, one_div, Real.log_inv] using hsum

private lemma lipschitz_on_Icc_around_half {f : ℝ → ℝ} {ν r : ℝ} (hr : 0 < r)
    (hcd : ContDiffOn ℝ ⊤ f (Ioo (ν - 2 * r) (ν + 2 * r))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ Icc (ν - r) (ν + r), |f y - f ν| ≤ L * |y - ν| := by
  have hsub : Icc (ν - r) (ν + r) ⊆ Ioo (ν - 2 * r) (ν + 2 * r) := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hcont : ContinuousOn (deriv f) (Icc (ν - r) (ν + r)) :=
    (hcd.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).mono hsub
  obtain ⟨yM, _, hyM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith)) hcont.norm
  refine ⟨‖deriv f yM‖, norm_nonneg _, fun y hy ↦ ?_⟩
  have hdiff : ∀ z ∈ Icc (ν - r) (ν + r), DifferentiableAt ℝ f z := fun z hz ↦
    (hcd.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds (hsub hz))
  simpa [Real.norm_eq_abs] using
    (convex_Icc (ν - r) (ν + r)).norm_image_sub_le_of_norm_deriv_le
      hdiff (fun z hz ↦ hyM hz) ⟨by linarith, by linarith⟩ hy

private lemma mvt_abs_lower_around_half {f : ℝ → ℝ} {ν r d : ℝ} (hr : 0 < r)
    (hcd : ContDiffOn ℝ ⊤ f (Ioo (ν - 2 * r) (ν + 2 * r)))
    (hd : ∀ t ∈ Icc (ν - r) (ν + r), d ≤ |deriv f t|) :
    ∀ y ∈ Icc (ν - r) (ν + r), d * |y - ν| ≤ |f y - f ν| := by
  have hsub : Icc (ν - r) (ν + r) ⊆ Ioo (ν - 2 * r) (ν + 2 * r) := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hdiff : ∀ t ∈ Icc (ν - r) (ν + r), HasDerivAt f (deriv f t) t := fun t ht ↦
    ((hcd.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds (hsub ht))).hasDerivAt
  intro y hy
  rcases lt_trichotomy y ν with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt
      (fun t ht ↦
        (hdiff t ⟨by linarith [hy.1, ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ hdiff t ⟨by linarith [hy.1, ht.1], by linarith [ht.2]⟩)
    have hc_mem : c ∈ Icc (ν - r) (ν + r) := ⟨by linarith [hy.1, hc.1], by linarith [hc.2]⟩
    have hc_abs := hd c hc_mem
    rw [hslope, abs_div, le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hlt.ne.symm)),
      abs_sub_comm (f ν) (f y), abs_sub_comm ν y] at hc_abs
    exact hc_abs
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hgt
      (fun t ht ↦
        (hdiff t ⟨by linarith [ht.1], by linarith [hy.2, ht.2]⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ hdiff t ⟨by linarith [ht.1], by linarith [hy.2, ht.2]⟩)
    have hc_mem : c ∈ Icc (ν - r) (ν + r) := ⟨by linarith [hc.1], by linarith [hy.2, hc.2]⟩
    have hc_abs := hd c hc_mem
    rw [hslope, abs_div, le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hgt.ne.symm))] at hc_abs
    exact hc_abs

private lemma open_ball_around_of_mem_nhds_half {x : ℝ} {U : Set ℝ} (hU : U ∈ nhds x) :
    ∃ r : ℝ, 0 < r ∧ Ioo (x - r) (x + r) ⊆ U := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨r, hr, fun y hy ↦ hsub (by simpa [Real.dist_eq, abs_sub_lt_iff] using
    ⟨by linarith [hy.2], by linarith [hy.1]⟩)⟩

/-- **Preimages of $\gamma$ (`BCM.tex:326`, cusp-like minimum)**: every $\nu \in \mathbb{R}$
whose $A_{1/2}$-orbit reaches $\gamma$ satisfies a local cusp-like lower bound
$B_{1/2}(\nu) + c |x - \nu|^{1/2} \le B_{1/2}(x)$ in a neighbourhood of $\nu$. -/
theorem brjunoFun_half_cusp_min_of_orbit_eq_silverInv {ν : ℝ} (K : ℕ)
    (hK : alphaOrbit (1 / 2) ν K = silverInv) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in nhds ν,
      brjunoFun (1 / 2) ν + ENNReal.ofReal (c * Real.sqrt |x - ν|) ≤ brjunoFun (1 / 2) x := by
  have hν_irr : Irrational ν :=
    irrational_of_alphaOrbit_half_irrational (hK ▸ irrational_silverInv_half)
  have hBg_ne : brjunoFun (1 / 2) silverInv ≠ ⊤ := brjunoFun_half_silverInv_ne_top
  obtain ⟨c₀, hc₀, hcusp⟩ := brjunoFun_half_cusp_min_silverInv
  have hcusp' : ∀ y ∈ Ioo (0 : ℝ) (1 / 2),
      brjunoFun (1 / 2) silverInv + ENNReal.ofReal (c₀ * Real.sqrt |y - silverInv|) ≤
        brjunoFun (1 / 2) y := fun y hy ↦ by
    by_cases htop : brjunoFun (1 / 2) y = ⊤
    · rw [htop]; exact le_top
    · have h1 := hcusp y hy
      rw [← Real.sqrt_eq_rpow, ← ENNReal.ofReal_toReal htop,
        ← ENNReal.ofReal_toReal hBg_ne,
        ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg] at h1
      have hge : (brjunoFun (1 / 2) silverInv).toReal ≤ (brjunoFun (1 / 2) y).toReal :=
        ENNReal.toReal_mono htop (brjunoFun_half_ge_silverInv y)
      rw [ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hge)] at h1
      rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_toReal hBg_ne,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hc₀.le (Real.sqrt_nonneg _)),
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
      linarith
  obtain ⟨hK_cd, hK_d⟩ := contDiffAt_alphaOrbit_half_of_irrational hν_irr K
  obtain ⟨U_K, hU_K_nhds, hU_K_cd⟩ := hK_cd.contDiffOn le_rfl fun _ ↦ rfl
  let orbK : ℝ → ℝ := fun z ↦ alphaOrbit (1 / 2) z K
  have hK_cont_d : ContinuousAt (deriv orbK) ν :=
    ((hU_K_cd.mono interior_subset).continuousOn_deriv_of_isOpen isOpen_interior
      (by simp)).continuousAt (interior_mem_nhds.mpr hU_K_nhds)
  have hK_d_nhds : ∀ᶠ z in nhds ν, |deriv orbK ν| / 2 ≤ |deriv orbK z| := by
    have hd_pos : 0 < ‖deriv orbK ν‖ := norm_pos_iff.mpr hK_d
    have hball := hK_cont_d.norm.eventually (Ioi_mem_nhds (half_lt_self hd_pos))
    exact hball.mono fun z hz ↦ le_of_lt (by simpa [Real.norm_eq_abs] using hz)
  have hK_mem_nhds : ∀ᶠ z in nhds ν, orbK z ∈ Ioo (0 : ℝ) (1 / 2) := by
    have hcont : ContinuousAt orbK ν := hK_cd.continuousAt
    rw [ContinuousAt, show orbK ν = silverInv from hK] at hcont
    exact hcont.eventually (isOpen_Ioo.mem_nhds ⟨silverInv_pos, silverInv_lt_one_half⟩)
  cases K with
  | zero =>
    obtain ⟨r₂, hr₂, hsub_K⟩ := open_ball_around_of_mem_nhds_half
      (inter_mem (interior_mem_nhds.mpr hU_K_nhds) (inter_mem hK_d_nhds hK_mem_nhds))
    let r : ℝ := r₂ / 2
    have hr : 0 < r := half_pos hr₂
    have h2r : 2 * r = r₂ := by dsimp [r]; ring
    have hcd_r : ContDiffOn ℝ ⊤ orbK (Ioo (ν - 2 * r) (ν + 2 * r)) :=
      hU_K_cd.mono fun z hz ↦ interior_subset (hsub_K (h2r ▸ hz)).1
    have hd_r : ∀ t ∈ Icc (ν - r) (ν + r), |deriv orbK ν| / 2 ≤ |deriv orbK t| := fun t ht ↦
      (hsub_K ⟨by dsimp [r] at ht; linarith [ht.1, hr₂],
        by dsimp [r] at ht; linarith [ht.2, hr₂]⟩).2.1
    have hmvt := mvt_abs_lower_around_half hr hcd_r hd_r
    let d := |deriv orbK ν| / 2
    have hd_pos : 0 < d := half_pos (abs_pos.mpr hK_d)
    refine ⟨c₀ * Real.sqrt d, mul_pos hc₀ (Real.sqrt_pos.mpr hd_pos),
      Filter.eventually_of_mem (Ioo_mem_nhds (sub_lt_self ν hr) (lt_add_of_pos_right ν hr))
        fun z hz ↦ ?_⟩
    by_cases hz_irr : Irrational z
    · have hz_Icc : z ∈ Icc (ν - r) (ν + r) := ⟨hz.1.le, hz.2.le⟩
      have horb_mem : orbK z ∈ Ioo (0 : ℝ) (1 / 2) :=
        (hsub_K ⟨by dsimp [r] at hz; linarith [hz.1, hr₂],
          by dsimp [r] at hz; linarith [hz.2, hr₂]⟩).2.2
      have hsqrt_le : Real.sqrt (d * |z - ν|) ≤ Real.sqrt |orbK z - silverInv| := by
        rw [← hK]; exact Real.sqrt_le_sqrt (hmvt z hz_Icc)
      have hsqrt_mul : Real.sqrt d * Real.sqrt |z - ν| ≤ Real.sqrt |orbK z - silverInv| := by
        simpa [Real.sqrt_mul hd_pos.le] using hsqrt_le
      have hscale :
          c₀ * Real.sqrt d * Real.sqrt |z - ν| ≤ c₀ * Real.sqrt |orbK z - silverInv| := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsqrt_mul hc₀.le
      have hBν_eq : brjunoFun (1 / 2) ν = brjunoFun (1 / 2) silverInv := by
        rw [brjunoFun_half_alphaMod_eq hν_irr, ← alphaOrbit_zero (1 / 2) ν, hK]
      have hBz_eq : brjunoFun (1 / 2) z = brjunoFun (1 / 2) (orbK z) := by
        rw [brjunoFun_half_alphaMod_eq hz_irr]; dsimp only [orbK]; rw [alphaOrbit_zero]
      rw [hBν_eq, hBz_eq]
      exact (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hscale)).trans (hcusp' (orbK z) horb_mem)
    · rw [brjunoFun_of_not_irrational hz_irr]; exact le_top
  | succ m =>
    let FS : ℝ → ℝ := fun z ↦ brjunoPartialSum (1 / 2) z m
    let βS : ℝ → ℝ := fun z ↦ alphaBeta (1 / 2) z (m + 1)
    have hFS_cd := contDiffAt_brjunoPartialSum_half_of_irrational hν_irr m
    have hβS_cd := contDiffAt_alphaBeta_half_of_irrational hν_irr (m + 1)
    obtain ⟨U_F, hU_F_nhds, hU_F_cd⟩ := hFS_cd.contDiffOn le_rfl fun _ ↦ rfl
    obtain ⟨U_β, hU_β_nhds, hU_β_cd⟩ := hβS_cd.contDiffOn le_rfl fun _ ↦ rfl
    have hβν_pos : 0 < βS ν := alphaBeta_pos_of_orbit_ne_zero
      fun k _ ↦ (irrational_alphaOrbit hν_irr k).ne_zero
    have hβ_nhds : ∀ᶠ z in nhds ν, βS ν / 2 ≤ βS z :=
      (hβS_cd.continuousAt.eventually (Ioi_mem_nhds (half_lt_self hβν_pos))).mono
        fun _ h ↦ le_of_lt h
    obtain ⟨r₂, hr₂, hsub⟩ := open_ball_around_of_mem_nhds_half
      (inter_mem (interior_mem_nhds.mpr hU_K_nhds)
        (inter_mem (interior_mem_nhds.mpr hU_F_nhds)
          (inter_mem (interior_mem_nhds.mpr hU_β_nhds)
            (inter_mem hK_d_nhds (inter_mem hK_mem_nhds hβ_nhds)))))
    let r : ℝ := r₂ / 2
    have hr : 0 < r := half_pos hr₂
    have h2r : 2 * r = r₂ := by dsimp [r]; ring
    have hcd_K : ContDiffOn ℝ ⊤ orbK (Ioo (ν - 2 * r) (ν + 2 * r)) :=
      hU_K_cd.mono fun z hz ↦ interior_subset (hsub (h2r ▸ hz)).1
    have hcd_F : ContDiffOn ℝ ⊤ FS (Ioo (ν - 2 * r) (ν + 2 * r)) :=
      hU_F_cd.mono fun z hz ↦ interior_subset (hsub (h2r ▸ hz)).2.1
    have hcd_β : ContDiffOn ℝ ⊤ βS (Ioo (ν - 2 * r) (ν + 2 * r)) :=
      hU_β_cd.mono fun z hz ↦ interior_subset (hsub (h2r ▸ hz)).2.2.1
    obtain ⟨LF, _, hF_lip⟩ := lipschitz_on_Icc_around_half hr hcd_F
    obtain ⟨Lβ, _, hβ_lip⟩ := lipschitz_on_Icc_around_half hr hcd_β
    have hmvt := mvt_abs_lower_around_half hr hcd_K fun t ht ↦
      (hsub ⟨by dsimp [r] at ht; linarith [ht.1, hr₂],
        by dsimp [r] at ht; linarith [ht.2, hr₂]⟩).2.2.2.1
    let d := |deriv orbK ν| / 2
    have hd_pos : 0 < d := half_pos (abs_pos.mpr hK_d)
    let c₁ := (βS ν / 4) * (c₀ * Real.sqrt d)
    have hc₁_pos : 0 < c₁ := by positivity
    let C := (brjunoFun (1 / 2) silverInv).toReal
    have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
    let M : ℝ := LF + Lβ * C + 1
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := min r ((c₁ / M) ^ 2)
    have hδ_pos : 0 < δ := lt_min hr (sq_pos_of_pos (div_pos hc₁_pos hM_pos))
    have hBν_eq : brjunoFun (1 / 2) ν =
        ENNReal.ofReal (FS ν) + ENNReal.ofReal (βS ν) * brjunoFun (1 / 2) silverInv := by
      have h := brjunoFun_half_eq_partialSum_add_any hν_irr m
      rw [hK] at h; exact h
    have hBν_ne : brjunoFun (1 / 2) ν ≠ ⊤ := hBν_eq ▸ ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBg_ne⟩
    have hBν_real : (brjunoFun (1 / 2) ν).toReal = FS ν + βS ν * C := by
      rw [hBν_eq, ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBg_ne),
        ENNReal.toReal_ofReal (brjunoPartialSum_nonneg le_rfl (by norm_num) hν_irr m),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hβν_pos.le]
    refine ⟨c₁, hc₁_pos,
      Filter.eventually_of_mem (Ioo_mem_nhds (sub_lt_self ν hδ_pos) (lt_add_of_pos_right ν hδ_pos))
        fun z hz ↦ ?_⟩
    by_cases hz_irr : Irrational z
    · have hz_Icc : z ∈ Icc (ν - r) (ν + r) :=
        ⟨by linarith [hz.1, min_le_left r ((c₁ / M) ^ 2)],
         by linarith [hz.2, min_le_left r ((c₁ / M) ^ 2)]⟩
      have hz_r₂ : z ∈ Ioo (ν - r₂) (ν + r₂) :=
        ⟨by dsimp [r] at hz_Icc; linarith [hz_Icc.1, hr₂],
         by dsimp [r] at hz_Icc; linarith [hz_Icc.2, hr₂]⟩
      have hprop := hsub hz_r₂
      have horb_mem : orbK z ∈ Ioo (0 : ℝ) (1 / 2) := hprop.2.2.2.2.1
      have hβz_ge : βS ν / 2 ≤ βS z := hprop.2.2.2.2.2
      have hβz_pos : 0 < βS z := lt_of_lt_of_le (half_pos hβν_pos) hβz_ge
      have hBz_eq := brjunoFun_half_eq_partialSum_add_any hz_irr m
      change brjunoFun (1 / 2) z =
        ENNReal.ofReal (FS z) + ENNReal.ofReal (βS z) * brjunoFun (1 / 2) (orbK z) at hBz_eq
      by_cases htop : brjunoFun (1 / 2) (orbK z) = ⊤
      · rw [hBz_eq, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hβz_pos).ne', add_top]
        exact le_top
      · have hBz_ne : brjunoFun (1 / 2) z ≠ ⊤ := hBz_eq ▸ ENNReal.add_ne_top.mpr
          ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop⟩
        have hBz_real :
            (brjunoFun (1 / 2) z).toReal = FS z + βS z * (brjunoFun (1 / 2) (orbK z)).toReal := by
          rw [hBz_eq, ENNReal.toReal_add ENNReal.ofReal_ne_top
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop),
            ENNReal.toReal_ofReal (brjunoPartialSum_nonneg le_rfl (by norm_num) hz_irr m),
            ENNReal.toReal_mul, ENNReal.toReal_ofReal hβz_pos.le]
        have hcusp_real : c₀ * Real.sqrt |orbK z - silverInv| ≤
            (brjunoFun (1 / 2) (orbK z)).toReal - C := by
          have hc_mem := hcusp' (orbK z) horb_mem
          rw [← ENNReal.ofReal_toReal hBg_ne, ← ENNReal.ofReal_toReal htop,
            ← ENNReal.ofReal_add ENNReal.toReal_nonneg
              (mul_nonneg hc₀.le (Real.sqrt_nonneg _)),
            ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hc_mem
          linarith
        have hsqrt_mul : Real.sqrt d * Real.sqrt |z - ν| ≤ Real.sqrt |orbK z - silverInv| := by
          rw [← Real.sqrt_mul hd_pos.le, ← hK]; exact Real.sqrt_le_sqrt (hmvt z hz_Icc)
        have hterm2 : (2 * c₁) * Real.sqrt |z - ν| ≤
            βS z * ((brjunoFun (1 / 2) (orbK z)).toReal - C) := by
          have hstep1 : 2 * c₁ * Real.sqrt |z - ν| ≤
              (βS ν / 2) * (c₀ * Real.sqrt |orbK z - silverInv|) := by
            calc 2 * c₁ * Real.sqrt |z - ν|
                = (βS ν / 2) * (c₀ * (Real.sqrt d * Real.sqrt |z - ν|)) := by dsimp [c₁]; ring
              _ ≤ (βS ν / 2) * (c₀ * Real.sqrt |orbK z - silverInv|) := by gcongr
          exact hstep1.trans ((mul_le_mul_of_nonneg_right hβz_ge
            (mul_nonneg hc₀.le (Real.sqrt_nonneg _))).trans
            (mul_le_mul_of_nonneg_left hcusp_real hβz_pos.le))
        have hF_diff := (abs_sub_le_iff.mp (hF_lip z hz_Icc)).2
        have hβ_diff := (abs_sub_le_iff.mp (hβ_lip z hz_Icc)).2
        have hsqrt_bound : M * |z - ν| ≤ c₁ * Real.sqrt |z - ν| := by
          have hδ2 : δ ≤ (c₁ / M) ^ 2 := min_le_right _ _
          have hsq : Real.sqrt |z - ν| ≤ c₁ / M := Real.sqrt_le_iff.mpr ⟨by positivity,
            abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
          calc M * |z - ν| = M * Real.sqrt |z - ν| * Real.sqrt |z - ν| := by
                rw [mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
            _ ≤ M * (c₁ / M) * Real.sqrt |z - ν| := by gcongr
            _ = c₁ * Real.sqrt |z - ν| := by field_simp [hM_pos.ne']
        have hterm3 : -(Lβ * C * |z - ν|) ≤ (βS z - βS ν) * C := by nlinarith
        have hreal_ineq : c₁ * Real.sqrt |z - ν| ≤
            (brjunoFun (1 / 2) z).toReal - (brjunoFun (1 / 2) ν).toReal := by
          rw [hBz_real, hBν_real]; nlinarith [abs_nonneg (z - ν)]
        rw [← ENNReal.ofReal_toReal hBν_ne, ← ENNReal.ofReal_toReal hBz_ne,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg
            (mul_nonneg hc₁_pos.le (Real.sqrt_nonneg _)),
          ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
        linarith
    · rw [brjunoFun_of_not_irrational hz_irr]; exact le_top

/-- **Preimages of $\gamma$ (`BCM.tex:326`)**: every $\nu \in \mathbb{R}$ whose $A_{1/2}$-orbit
reaches $\gamma$ is a local minimum of $B_{1/2}$. -/
theorem isLocalMin_brjunoFun_half_of_orbit_eq_silverInv {ν : ℝ} (K : ℕ)
    (hK : alphaOrbit (1 / 2) ν K = silverInv) :
    IsLocalMin (brjunoFun (1 / 2)) ν := by
  obtain ⟨_, _, hle⟩ := brjunoFun_half_cusp_min_of_orbit_eq_silverInv K hK
  exact hle.mono fun _ hx ↦ le_self_add.trans hx

/-- **Preimages of $\gamma$ (`BCM.tex:326`, iterate form)**: every $\nu \in \mathbb{R}$ such that
$A_{1/2}^K(x_0(\nu)) = \gamma$ is a local minimum of $B_{1/2}$. -/
theorem isLocalMin_brjunoFun_half_of_iterate_eq_silverInv {ν : ℝ} (K : ℕ)
    (hK : (alphaGaussMap (1 / 2))^[K] (alphaMod (1 / 2) ν) = silverInv) :
    IsLocalMin (brjunoFun (1 / 2)) ν :=
  isLocalMin_brjunoFun_half_of_orbit_eq_silverInv K
    (by rwa [alphaOrbit_half_eq_iterate_alphaMod])

end PreimageMinima

end Papers.arxiv_2401_17679
