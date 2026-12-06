module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07951.AnsatzRegularity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Holder

/-!
# Error Estimates and Mixed Bubble Bounds in Dimension 3

Error terms `\mathcal{E}_1, \mathcal{E}_2`, Riesz-inverse error representatives
`\mathcal{E}_1^*, \mathcal{E}_2^*`, Proposition `\ref{P.error}`, and sharp `L^{3/2}` mixed bubble
estimates for Fernández–Medina–Pistoia (*Blowing-up solutions to competitive critical systems in
dimension 3*, `arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.E1`, `E2`, `E1Star`, `E2Star`, `memLp_E1`, `memLp_E2`,
  `E1Star_mem_Xk`, `E2Star_mem_Xk`, `prop_error`, `prop_error_star`:
  error terms in `L^{6/5}(ℝ³)`, their `(-Δ)⁻¹` representatives in `X_k`, and Proposition
  `\ref{P.error}`.
* `eLpNorm_U_sq_V_sq_le`, `eLpNorm_U_V_cubed_le`, `eLpNorm_U_cubed_V_le`:
  sharp `L^{3/2}` estimates for `U^2 V^2`, `U V^3`, and `U^3 V`.
* `XkSymmFn`, `symm_of_embVal_ae_mem_Xk`:
  pointwise a.e. `X_k` symmetry predicate and transfer from `DotH1`.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * `\eqref{E.error}`, L759–761: `E1`, `E2`, `E1Star`, `E2Star`.
  * Proposition `\ref{P.error}` (L846–913): `prop_error`, `prop_error_star`.

## Formalization Notes

None in this module (see `SymmetryAndProjections.lean` and `Errata.lean` for `\eqref{E.Kk}`,
`\ref{T.mainResultIntro}`, and `\ref{P.reduction3}`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

/-! ### 1. `L^{6/5}` and `L^{3/2}` Hölder, Scaling, and Algebraic Helpers -/

private lemma fact_dual_ee : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
  ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩

private lemma holderTriple_ofReal_ee {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a⁻¹ + b⁻¹ = c⁻¹) :
    ENNReal.HolderTriple (ENNReal.ofReal a) (ENNReal.ofReal b) (ENNReal.ofReal c) :=
  ⟨by rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_inv_of_pos hb,
    ← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_add (by positivity) (by positivity), h]⟩

private lemma holderTriple_6_6_3 : ENNReal.HolderTriple (6 : ℝ≥0∞) 6 3 := by
  simpa only [ENNReal.ofReal_ofNat] using holderTriple_ofReal_ee (a := 6) (b := 6) (c := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma holderTriple_3_3_32 :
    ENNReal.HolderTriple (3 : ℝ≥0∞) 3 (ENNReal.ofReal (3 / 2 : ℝ)) := by
  simpa only [ENNReal.ofReal_ofNat] using holderTriple_ofReal_ee (a := 3) (b := 3) (c := 3 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma holderTriple_32_6_dual :
    ENNReal.HolderTriple (ENNReal.ofReal (3 / 2 : ℝ)) 6 (Sobolev.sobolevDualExp 3) := by
  rw [Sobolev.sobolevDualExp_three]; simpa only [ENNReal.ofReal_ofNat] using holderTriple_ofReal_ee
    (a := 3 / 2) (b := 6) (c := 6 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Product of four `L⁶(ℝ³)` functions belongs to `L^{3/2}(ℝ³)`. -/
theorem memLp_three_halves_of_four_memLp_six {f₁ f₂ f₃ f₄ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h₁ : MemLp f₁ 6 volume) (h₂ : MemLp f₂ 6 volume) (h₃ : MemLp f₃ 6 volume)
    (h₄ : MemLp f₄ 6 volume) :
    MemLp (fun x ↦ f₁ x * f₂ x * f₃ x * f₄ x) (ENNReal.ofReal (3 / 2 : ℝ)) volume := by
  let _ := holderTriple_6_6_3; let _ := holderTriple_3_3_32
  exact (((h₁.fun_mul h₂ : MemLp _ 3 volume).fun_mul (h₃.fun_mul h₄ : MemLp _ 3 volume)) :
    MemLp _ (ENNReal.ofReal (3 / 2 : ℝ)) volume).ae_eq (ae_of_all _ fun _ ↦ by ring)

/-- Product of an `L^{3/2}(ℝ³)` function and an `L⁶(ℝ³)` function belongs to `L^{6/5}(ℝ³)`. -/
theorem memLp_dual_of_three_halves_six {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f (ENNReal.ofReal (3 / 2 : ℝ)) volume) (hg : MemLp g 6 volume) :
    MemLp (fun x ↦ f x * g x) (Sobolev.sobolevDualExp 3) volume := by
  let _ := holderTriple_32_6_dual
  exact (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin (Sobolev.sobolevDualExp 3) hf hg

private lemma eLpNorm_mul_le_ee {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun x ↦ f x * g x) r volume ≤ eLpNorm f p volume * eLpNorm g q volume := by
  simpa only [ENNReal.coe_one, one_mul] using eLpNorm_le_eLpNorm_mul_eLpNorm (μ := volume)
    (p := p) (q := q) (r := r) (· * ·) 1 continuous_mul hf hg
    (ae_of_all _ fun _ ↦ by rw [one_mul, nnNorm_mul])

/-- `L^{3/2}` Hölder inequality for a product of four `L⁶` functions. -/
theorem eLpNorm_three_halves_le_mul_four {f₁ f₂ f₃ f₄ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h₁ : MemLp f₁ 6 volume) (h₂ : MemLp f₂ 6 volume) (h₃ : MemLp f₃ 6 volume)
    (h₄ : MemLp f₄ 6 volume) :
    (eLpNorm (fun x ↦ f₁ x * f₂ x * f₃ x * f₄ x) (ENNReal.ofReal (3 / 2 : ℝ)) volume).toReal ≤
      (eLpNorm f₁ 6 volume).toReal * (eLpNorm f₂ 6 volume).toReal *
        (eLpNorm f₃ 6 volume).toReal * (eLpNorm f₄ 6 volume).toReal := by
  let _ := holderTriple_6_6_3; let _ := holderTriple_3_3_32
  have hm := eLpNorm_mul_le_ee (p := 3) (q := 3) (r := ENNReal.ofReal (3 / 2 : ℝ))
    (h₁.aestronglyMeasurable.mul h₂.aestronglyMeasurable)
    (h₃.aestronglyMeasurable.mul h₄.aestronglyMeasurable)
  have hprod : eLpNorm (fun x ↦ f₁ x * f₂ x * f₃ x * f₄ x) (ENNReal.ofReal (3 / 2 : ℝ)) volume ≤
      eLpNorm f₁ 6 volume * eLpNorm f₂ 6 volume * eLpNorm f₃ 6 volume * eLpNorm f₄ 6 volume := by
    rw [show (fun x ↦ f₁ x * f₂ x * f₃ x * f₄ x) = fun x ↦ (f₁ x * f₂ x) * (f₃ x * f₄ x) by
      ext x; ring]
    exact hm.trans ((mul_le_mul' (eLpNorm_mul_le_ee h₁.aestronglyMeasurable h₂.aestronglyMeasurable)
      (eLpNorm_mul_le_ee h₃.aestronglyMeasurable h₄.aestronglyMeasurable)).trans_eq (by ring))
  have hne := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top h₁.eLpNorm_ne_top h₂.eLpNorm_ne_top) h₃.eLpNorm_ne_top) h₄.eLpNorm_ne_top
  exact (ENNReal.toReal_mono hne hprod).trans_eq (by simp only [ENNReal.toReal_mul])

/-- Pointwise a.e. domination `|f| ≤ |g|` gives `‖f‖_{6/5} ≤ ‖g‖_{6/5}`. -/
theorem norm_toLp_dual_le_of_mono {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f (Sobolev.sobolevDualExp 3) volume)
    (hg : MemLp g (Sobolev.sobolevDualExp 3) volume) (hpt : ∀ᵐ x ∂volume, |f x| ≤ |g x|) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
      ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
    ‖hf.toLp f‖ ≤ ‖hg.toLp g‖ := by
  let _ := fact_dual_ee; rw [Lp.norm_toLp, Lp.norm_toLp]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf.aestronglyMeasurable
    (hpt.mono fun _ hx ↦ by simpa only [Real.norm_eq_abs] using hx))

/-- Triangle inequality for `L^{6/5}` norms under `|f| ≤ |g₁| + |g₂|`. -/
theorem norm_toLp_dual_le_add {f g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f (Sobolev.sobolevDualExp 3) volume)
    (hg₁ : MemLp g₁ (Sobolev.sobolevDualExp 3) volume)
    (hg₂ : MemLp g₂ (Sobolev.sobolevDualExp 3) volume)
    (hpt : ∀ᵐ x ∂volume, |f x| ≤ |g₁ x| + |g₂ x|) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
      ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
    ‖hf.toLp f‖ ≤ ‖hg₁.toLp g₁‖ + ‖hg₂.toLp g₂‖ := by
  let _ := fact_dual_ee
  have ha1 : MemLp (fun x ↦ |g₁ x|) (Sobolev.sobolevDualExp 3) volume := hg₁.abs
  have ha2 : MemLp (fun x ↦ |g₂ x|) (Sobolev.sobolevDualExp 3) volume := hg₂.abs
  have h1 := norm_toLp_dual_le_of_mono hf (ha1.add ha2) (hpt.mono fun x hx ↦ by
    change |f x| ≤ |(|g₁ x| + |g₂ x|)|
    rwa [abs_of_nonneg (show 0 ≤ |g₁ x| + |g₂ x| by positivity)])
  have htri : ‖(ha1.add ha2).toLp (fun x ↦ |g₁ x| + |g₂ x|)‖ ≤
      ‖ha1.toLp (fun x ↦ |g₁ x|)‖ + ‖ha2.toLp (fun x ↦ |g₂ x|)‖ := by
    have hadd : (ha1.add ha2).toLp (fun x ↦ |g₁ x| + |g₂ x|) =
        ha1.toLp (fun x ↦ |g₁ x|) + ha2.toLp (fun x ↦ |g₂ x|) :=
      MemLp.toLp_add ha1 ha2
    rw [hadd]
    exact norm_add_le _ _
  simpa only [Lp.norm_toLp, ← Real.norm_eq_abs, eLpNorm_norm _ hg₁.aestronglyMeasurable,
    eLpNorm_norm _ hg₂.aestronglyMeasurable] using h1.trans htri

/-- `L^{6/5}` bound for `|h| ≤ c |f| |g|` with `f ∈ L^{3/2}` and `g ∈ L⁶`. -/
theorem norm_toLp_dual_le_mul_three_halves_six {h f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hh : MemLp h (Sobolev.sobolevDualExp 3) volume)
    (hf : MemLp f (ENNReal.ofReal (3 / 2 : ℝ)) volume) (hg : MemLp g 6 volume)
    {c : ℝ} (hc : 0 ≤ c) (hpt : ∀ᵐ x ∂volume, |h x| ≤ c * |f x| * |g x|) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
      ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
    ‖hh.toLp h‖ ≤
      c * (eLpNorm f (ENNReal.ofReal (3 / 2 : ℝ)) volume).toReal * (eLpNorm g 6 volume).toReal := by
  let _ := fact_dual_ee; let _ := holderTriple_32_6_dual
  have h1 : eLpNorm h (Sobolev.sobolevDualExp 3) volume ≤
      eLpNorm (c • fun x ↦ f x * g x) (Sobolev.sobolevDualExp 3) volume :=
    eLpNorm_mono_ae hh.aestronglyMeasurable (hpt.mono fun x hx ↦ by
      simpa only [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc,
        ← mul_assoc] using hx)
  have hm : eLpNorm h (Sobolev.sobolevDualExp 3) volume ≤
      ENNReal.ofReal c * (eLpNorm f (ENNReal.ofReal (3 / 2 : ℝ)) volume * eLpNorm g 6 volume) := by
    refine h1.trans ?_
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (eLpNorm_mul_le_ee (p := ENNReal.ofReal (3 / 2 : ℝ)) (q := 6)
      (r := Sobolev.sobolevDualExp 3) hf.aestronglyMeasurable hg.aestronglyMeasurable) (by simp)
  rw [Lp.norm_toLp]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c))
    (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)) hm).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ← mul_assoc])

/-- `L^{6/5}` bound for `|h| ≤ c |f₁| |f₂| |f₃| |f₄| |f₅|` with `fᵢ ∈ L⁶`. -/
theorem norm_toLp_dual_le_mul_five_six {h f₁ f₂ f₃ f₄ f₅ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hh : MemLp h (Sobolev.sobolevDualExp 3) volume)
    (h₁ : MemLp f₁ 6 volume) (h₂ : MemLp f₂ 6 volume) (h₃ : MemLp f₃ 6 volume)
    (h₄ : MemLp f₄ 6 volume) (h₅ : MemLp f₅ 6 volume) {c : ℝ} (hc : 0 ≤ c)
    (hpt : ∀ᵐ x ∂volume, |h x| ≤ c * |f₁ x| * |f₂ x| * |f₃ x| * |f₄ x| * |f₅ x|) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
      ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
    ‖hh.toLp h‖ ≤ c * (eLpNorm f₁ 6 volume).toReal * (eLpNorm f₂ 6 volume).toReal *
        (eLpNorm f₃ 6 volume).toReal * (eLpNorm f₄ 6 volume).toReal *
        (eLpNorm f₅ 6 volume).toReal := by
  let _ := fact_dual_ee
  have hle := norm_toLp_dual_le_mul_three_halves_six hh
    (memLp_three_halves_of_four_memLp_six h₁ h₂ h₃ h₄) h₅ hc
    (hpt.mono fun _ hx ↦ by rw [abs_mul, abs_mul, abs_mul]; exact hx.trans_eq (by ring))
  exact hle.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (eLpNorm_three_halves_le_mul_four h₁ h₂ h₃ h₄) hc) ENNReal.toReal_nonneg).trans_eq (by ring))

/-- `L⁶` norm of `embVal u` bounded by `S_{3,2} ‖u‖`. -/
theorem eLpNorm_six_embVal_toReal_le (u : DotH1) :
    (eLpNorm (embVal u) 6 volume).toReal ≤ TauCeti.sharpSobolevConst 3 2 * ‖u‖ := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) :=
    ⟨TauCeti.one_le_of_inv_add_eq_inv inv_sobolevConjugate_three⟩
  have hnorm : ‖emb6 u‖ = (eLpNorm (embVal u) 6 volume).toReal := by
    rw [Lp.norm_def, ← embVal_def, Sobolev.ofReal_sobolevConjugate_three_two,
      Opens.coe_top, Measure.restrict_univ]
  exact hnorm ▸ norm_emb6_le u

private lemma eLpNorm_toReal_rpow_eq_integral {p : ℝ} (hp1 : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    (eLpNorm f (ENNReal.ofReal p) volume).toReal = (∫ x, |f x| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hpe : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hfi : Integrable (fun x ↦ |f x| ^ p) volume := by
    simpa only [hpe, Real.norm_eq_abs] using hf.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
  have h_lint : (∫⁻ x, ‖f x‖ₑ ^ p) = ENNReal.ofReal (∫ x, |f x| ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun _ ↦ by positivity)]
    exact lintegral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le])
  have hint_nn : 0 ≤ ∫ x, |f x| ^ p := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    hpe, h_lint, ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _)]

private lemma eLpNorm_six_bubble_toReal {d : ℝ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin 3)) :
    (eLpNorm (bubble d c) 6 volume).toReal = TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ)) := by
  have hS := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
  have hm : MemLp (bubble d c) (ENNReal.ofReal 6) volume := by
    rw [ENNReal.ofReal_ofNat]; exact memLp_bubble hd c
  have hint : ∫ x, |bubble d c x| ^ (6 : ℝ) = TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ) := by
    have hpt (x) : |bubble d c x| ^ (6 : ℝ) = d ^ (-3 : ℝ) * U (d⁻¹ • (x - c)) ^ (6 : ℝ) := by
      rw [abs_of_nonneg (bubble_nonneg hd.le _ _), bubble_def,
        Real.mul_rpow (by positivity) (U_nonneg _), ← Real.rpow_mul hd.le]; norm_num
    simp_rw [hpt, integral_const_mul, TauCeti.integral_comp_inv_smul_sub hd c
      (fun y ↦ U y ^ (6 : ℝ)), integral_U_pow_six, ← mul_assoc, ← Real.rpow_add hd]; norm_num
  rw [← ENNReal.ofReal_ofNat (n := 6), eLpNorm_toReal_rpow_eq_integral (by norm_num) hm, hint,
    ← Real.rpow_mul hS.le]; norm_num

/-- Exact `L⁶` norm of the standard bubble `U`. -/
theorem eLpNorm_six_U_toReal :
    (eLpNorm U 6 volume).toReal = TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ)) := by
  rw [show U = bubble 1 0 from funext fun x ↦ by
    rw [bubble_def, Real.one_rpow, inv_one, one_mul, one_smul, sub_zero]]
  exact eLpNorm_six_bubble_toReal zero_lt_one 0

/-- Membership `Utj k t β j ∈ L⁶(ℝ³)` for `t > 0`, `β < -√2`. -/
theorem memLp_Utj {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) (j : Fin k) :
    MemLp (Utj k t β j) 6 volume := by
  rw [show Utj k t β j = bubble (t * deltaBeta β) (xi k t β j) from funext (Utj_def k t β j)]
  exact memLp_bubble (mul_pos ht (deltaBeta_pos hβ)) (xi k t β j)

/-- Bound `‖V‖₆ ≤ k S_{3,2}^{-1/2}` for `t > 0`, `β < -√2`. -/
theorem eLpNorm_six_V_toReal_le {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    (eLpNorm (V k t β) 6 volume).toReal ≤
      (k : ℝ) * TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ)) := by
  have heq : V k t β = ∑ j : Fin k, Utj k t β j :=
    funext fun x ↦ (V_def k t β x).trans (Finset.sum_apply x Finset.univ (Utj k t β)).symm
  have hsum_le : eLpNorm (V k t β) 6 volume ≤ ∑ j : Fin k, eLpNorm (Utj k t β j) 6 volume := by
    rw [heq]; exact eLpNorm_sum_le (by norm_num)
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ ↦
    (memLp_Utj ht hβ j).eLpNorm_ne_top) hsum_le).trans_eq ?_
  rw [ENNReal.toReal_sum fun j _ ↦ (memLp_Utj ht hβ j).eLpNorm_ne_top]
  have htut (j : Fin k) : (eLpNorm (Utj k t β j) 6 volume).toReal =
      TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ)) := by
    rw [show Utj k t β j = bubble (t * deltaBeta β) (xi k t β j) from funext (Utj_def k t β j)]
    exact eLpNorm_six_bubble_toReal (mul_pos ht (deltaBeta_pos hβ)) _
  simp_rw [htut, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma eLpNorm_ofReal_toReal_le_of_integral {p : ℝ} (hp1 : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : MemLp f (ENNReal.ofReal p) volume)
    {B : ℝ} (hint : ∫ x, |f x| ^ p ≤ B) :
    (eLpNorm f (ENNReal.ofReal p) volume).toReal ≤ B ^ (1 / p) := by
  rw [eLpNorm_toReal_rpow_eq_integral hp1 hf]
  exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint
    (by positivity)

private lemma norm_toLp_dual_le_of_integral {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f (Sobolev.sobolevDualExp 3) volume) {B : ℝ}
    (hint : ∫ x, |f x| ^ (6 / 5 : ℝ) ≤ B) :
    let _ := fact_dual_ee; ‖hf.toLp f‖ ≤ B ^ (5 / 6 : ℝ) := by
  let _ := fact_dual_ee; rw [Lp.norm_toLp]
  have hf' : MemLp f (ENNReal.ofReal (6 / 5 : ℝ)) volume := by rwa [← Sobolev.sobolevDualExp_three]
  simpa only [Sobolev.sobolevDualExp_three, one_div_div] using
    eLpNorm_ofReal_toReal_le_of_integral (by norm_num) hf' hint

private lemma add_rpow_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h2 : max a b ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha p)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb p)
  exact (Real.rpow_le_rpow (add_nonneg ha hb) h1 hp).trans
    ((Real.mul_rpow (by norm_num) (le_trans ha (le_max_left a b))).trans_le (by gcongr))

private lemma V_pow_five_sub_sum_nonneg {k : ℕ} {t β : ℝ} (ht : 0 ≤ t) (hβ : β < -Real.sqrt 2)
    (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ V k t β x ^ 5 - ∑ j : Fin k, Utj k t β j x ^ 5 := by
  have hle : ∑ j : Fin k, Utj k t β j x ^ 5 ≤ (∑ j : Fin k, Utj k t β j x) ^ 5 := by
    calc ∑ j : Fin k, Utj k t β j x ^ 5
        ≤ ∑ j : Fin k, (∑ i : Fin k, Utj k t β i x) ^ 4 * Utj k t β j x :=
          Finset.sum_le_sum fun j _ ↦ by
            have := Utj_nonneg ht hβ j x
            have := Finset.single_le_sum (fun i _ ↦ Utj_nonneg ht hβ i x) (Finset.mem_univ j)
            exact (by ring : Utj k t β j x ^ 5 = Utj k t β j x ^ 4 * Utj k t β j x).trans_le
              (by gcongr)
      _ = (∑ j : Fin k, Utj k t β j x) ^ 5 := by rw [← Finset.mul_sum]; ring
  rw [V_def]; linarith

private lemma V_pow_five_sub_sum_le {k : ℕ} [NeZero k] {t β : ℝ} (ht : 0 ≤ t)
    (hβ : β < -Real.sqrt 2) (x : EuclideanSpace ℝ (Fin 3)) :
    V k t β x ^ 5 - ∑ j : Fin k, Utj k t β j x ^ 5 ≤
      31 * (Utj k t β 0 x ^ 4 * (∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x) +
        (∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x) ^ 5) := by
  set a := Utj k t β (0 : Fin k) x; set S := ∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x
  have ha := Utj_nonneg ht hβ (0 : Fin k) x
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ Utj_nonneg ht hβ j x
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x ^ 5 :=
    Finset.sum_nonneg fun j _ ↦ pow_nonneg (Utj_nonneg ht hβ j x) 5
  have hsplit : ∑ j : Fin k, Utj k t β j x ^ 5 =
      a ^ 5 + ∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x ^ 5 :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ Utj k t β j x ^ 5) (Finset.mem_univ 0)).symm
  have hprod (m n : ℕ) (hmn : m + n = 5) (hn1 : 1 ≤ n) : a ^ m * S ^ n ≤ a ^ 4 * S + S ^ 5 := by
    rcases le_total a S with h | h
    · exact le_add_of_nonneg_of_le (by positivity) ((mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ha h m) (pow_nonneg hS n)).trans_eq (by rw [← pow_add, hmn]))
    · exact le_add_of_le_of_nonneg ((by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn1] :
        a ^ m * S ^ n = a ^ m * S ^ (n - 1) * S).trans_le ((by gcongr :
        a ^ m * S ^ (n - 1) * S ≤ a ^ m * a ^ (n - 1) * S).trans_eq
          (by rw [← pow_add, show m + (n - 1) = 4 by omega]))) (by positivity)
  have h32 := hprod 3 2 rfl (by omega); have h23 := hprod 2 3 rfl (by omega)
  have h14 := hprod 1 4 rfl (by omega)
  rw [V_eq_Utj_zero_add_sum, hsplit, pow_one] at *
  linarith [mul_nonneg (pow_nonneg ha 4) hS, pow_nonneg hS 5]

/-! ### 2. Mixed Bubble Integrals and Sharp `L^{3/2}` Bounds -/

private lemma integral_rpow_six_V_le {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    ∫ x, V k t β x ^ (6 : ℝ) ≤
      ((k : ℝ) * TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ))) ^ (6 : ℝ) := by
  have hm : MemLp (V k t β) (ENNReal.ofReal 6) volume := by
    rw [ENNReal.ofReal_ofNat]; exact memLp_V (k := k) ht hβ
  have heq : (eLpNorm (V k t β) 6 volume).toReal = (∫ x, V k t β x ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
    rw [← ENNReal.ofReal_ofNat (n := 6), eLpNorm_toReal_rpow_eq_integral (by norm_num) hm]
    exact congrArg (· ^ (1 / 6 : ℝ)) (integral_congr_ae (ae_of_all _ fun x ↦
      congrArg (· ^ (6 : ℝ)) (abs_of_nonneg (V_nonneg (k := k) ht.le hβ x))))
  have hnn : 0 ≤ ∫ x, V k t β x ^ (6 : ℝ) :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (V_nonneg (k := k) ht.le hβ x) _
  exact ((by rw [heq, ← Real.rpow_mul hnn]; norm_num :
    ∫ x, V k t β x ^ (6 : ℝ) = (eLpNorm (V k t β) 6 volume).toReal ^ (6 : ℝ)).trans_le
      (Real.rpow_le_rpow ENNReal.toReal_nonneg (eLpNorm_six_V_toReal_le ht hβ) (by norm_num)))

private lemma U_rpow_mul_V_rpow_le_add {k : ℕ} [NeZero k] {t β ν : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (hν0 : 0 ≤ ν) (hν6 : ν ≤ 6) (x : EuclideanSpace ℝ (Fin 3)) :
    U x ^ (6 - ν) * V k t β x ^ ν ≤ U x ^ (6 : ℝ) + V k t β x ^ (6 : ℝ) := by
  have hUnn := U_nonneg x; have hVnn := V_nonneg (k := k) ht.le hβ x
  have hV_pos : 0 < V k t β x := by
    rw [V_def]; refine Finset.sum_pos' (fun j _ ↦ Utj_nonneg ht.le hβ j x)
      ⟨0, Finset.mem_univ 0, by rw [Utj_def]; exact bubble_pos (mul_pos ht (deltaBeta_pos hβ)) _ _⟩
  rcases le_total (U x) (V k t β x) with h | h
  · exact ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hUnn h (by linarith))
      (Real.rpow_nonneg hVnn _)).trans_eq (by rw [← Real.rpow_add hV_pos, sub_add_cancel])).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hUnn _))
  · exact ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hVnn h hν0)
      (Real.rpow_nonneg hUnn _)).trans_eq (by rw [← Real.rpow_add (U_pos x), sub_add_cancel])).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hVnn _))

private lemma integrable_pow_six {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 6 volume) (hnn : ∀ x, 0 ≤ f x) : Integrable (fun x ↦ f x ^ (6 : ℝ)) volume :=
  (hf.integrable_norm_rpow (by norm_num) (by norm_num)).congr (ae_of_all _ fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofNat, Real.norm_of_nonneg (hnn x)])

private lemma integrable_U_rpow_mul_V_rpow {k : ℕ} (hk : 2 ≤ k) {t β ν : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (hν0 : 0 ≤ ν) (hν6 : ν ≤ 6) :
    Integrable (fun x ↦ U x ^ (6 - ν) * V k t β x ^ ν) volume := by
  have : NeZero k := ⟨by omega⟩
  have hm := ((contDiff_U.continuous.measurable.pow_const (6 - ν)).mul
    ((measurable_V k t β).pow_const ν)).aestronglyMeasurable (μ := volume)
  refine ((integrable_pow_six memLp_U U_nonneg).add
    (integrable_pow_six (memLp_V (k := k) ht hβ) (V_nonneg ht.le hβ))).mono' hm
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (U_nonneg x) _)
    (Real.rpow_nonneg (V_nonneg (k := k) ht.le hβ x) _))]
  exact U_rpow_mul_V_rpow_le_add ht hβ hν0 hν6 x

private lemma integral_le_mul_Omega1_pv_add {k : ℕ} [NeZero k] (hk : 2 ≤ k) {t β : ℝ}
    (ht : 0 < t) (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β < 1)
    (ν₁ γ₁ ν₂ γ₂ : ℝ) (hν₁ : 0 ≤ ν₁) (hγ₁ : 0 ≤ γ₁) (hνγ₁ : ν₁ + γ₁ ≤ 6)
    (hν₂ : 0 ≤ ν₂) (hγ₂ : 0 ≤ γ₂) (hνγ₂ : ν₂ + γ₂ ≤ 6)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g volume) (hg_rot : ∀ x, g (rot (2 * Real.pi / k) x) = g x) (c : ℝ)
    (hpt : ∀ x, g x ≤ c * (U x ^ (6 - ν₁ - γ₁) * Utj k t β 0 x ^ ν₁ *
      (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ γ₁ +
      U x ^ (6 - ν₂ - γ₂) * Utj k t β 0 x ^ ν₂ *
        (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ γ₂)) :
    ∫ x, g x ≤ (k : ℝ) * c *
      ((∫ x in Omega1 k t β, U x ^ (6 - ν₁ - γ₁) * Utj k t β 0 x ^ ν₁ *
        (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ γ₁) +
      (∫ x in Omega1 k t β, U x ^ (6 - ν₂ - γ₂) * Utj k t β 0 x ^ ν₂ *
        (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ γ₂)) := by
  have hi₁ := integrableOn_Omega1_PremoselliVetois hk hν₁ hγ₁ hνγ₁ ht hβ
  have hi₂ := integrableOn_Omega1_PremoselliVetois hk hν₂ hγ₂ hνγ₂ ht hβ
  have hmono : ∫ x in Omega1 k t β, g x ≤ c * ((∫ x in Omega1 k t β,
      U x ^ (6 - ν₁ - γ₁) * Utj k t β 0 x ^ ν₁ *
        (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ γ₁) +
      ∫ x in Omega1 k t β, U x ^ (6 - ν₂ - γ₂) * Utj k t β 0 x ^ ν₂ *
        (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ γ₂) := by
    rw [← integral_add hi₁ hi₂, ← integral_const_mul]
    exact integral_mono hg_int.integrableOn ((hi₁.add hi₂).const_mul c) hpt
  rw [integral_rot_symm_eq_mul_Omega1 hk ht hβ htδ hg_nn hg_int.aestronglyMeasurable hg_rot]
  exact (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg k)).trans_eq (by ring)

private lemma f2_zero_fst_le {k : ℕ} (hk : 1 ≤ k) {δ γ : ℝ} (hδ : 0 < δ) :
    f2 δ k 0 γ ≤ δ ^ (γ / 2) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [f2_def, ite_eq_left_iff.mpr (by norm_num), zero_add, zero_sub]
  refine mul_le_of_le_one_right (Real.rpow_nonneg hδ.le _) ?_
  rw [Real.rpow_neg (by positivity), inv_le_one_iff₀]
  exact Or.inr (Real.one_le_rpow hk1 (by norm_num))

private lemma integral_U_rpow_mul_V_rpow_general (k : ℕ) (hk : 2 ≤ k) {a b ν : ℝ} (ha : 0 < a)
    (hab : a < b) (hν0 : 0 ≤ ν) (hν6 : ν ≤ 6) :
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Set.Icc a b →
      ∫ x, U x ^ (6 - ν) * V k t β x ^ ν ≤
        C * (if ν = 3 then deltaBeta β ^ (3 / 2 : ℝ) * |Real.log (deltaBeta β)|
          else deltaBeta β ^ min (ν / 2) (3 - ν / 2)) := by
  let _ : NeZero k := ⟨by omega⟩; have hk1_r : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hS := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
  obtain ⟨Cp1, _, hPV1⟩ := lemma_PremoselliVetois_fixed_k k hk hν0 le_rfl (by linarith) ha hab
  obtain ⟨Cp2, _, hPV2⟩ := lemma_PremoselliVetois_fixed_k k hk le_rfl hν0 (by linarith) ha hab
  let e : ℝ := min (ν / 2) (3 - ν / 2); have he_nn : 0 ≤ e := le_min (by linarith) (by linarith)
  let C_hi : ℝ := (2 * b) ^ e * (1 + (k : ℝ) ^ 6) * TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ)
  let C_lo : ℝ := (k : ℝ) * 2 ^ ν * (2 * Cp1 + 2 * Cp2); have hb : 0 < b := ha.trans hab
  refine ⟨C_hi + C_lo, by dsimp only [C_hi, C_lo]; positivity, fun {β} hβ {t} htIcc ↦ ?_⟩
  have ht : 0 < t := ha.trans_le htIcc.1; have hδ := deltaBeta_pos hβ
  have hδ_lt : deltaBeta β < 1 :=
    (deltaBeta_lt_exp_neg_two hβ).trans (Real.exp_lt_one_iff.mpr (by norm_num))
  let rhs : ℝ := if ν = 3 then deltaBeta β ^ (3 / 2 : ℝ) * |Real.log (deltaBeta β)|
    else deltaBeta β ^ e
  have hrhs_nn : 0 ≤ rhs := by dsimp only [rhs]; split_ifs <;> positivity
  have he_le : deltaBeta β ^ e ≤ rhs := by
    dsimp only [rhs]; split_ifs with h3
    · rw [show e = 3 / 2 by dsimp only [e]; rw [h3]; norm_num]
      exact le_mul_of_one_le_right (by positivity) (by linarith [two_lt_abs_log_deltaBeta hβ])
    · exact le_rfl
  by_cases hhalf : 1 / 2 ≤ t * deltaBeta β
  · have h1_2b : 1 ≤ 2 * b * deltaBeta β := by
      have : t * deltaBeta β ≤ b * deltaBeta β := mul_le_mul_of_nonneg_right htIcc.2 hδ.le; linarith
    have h1_le : 1 ≤ (2 * b) ^ e * rhs := calc
      (1 : ℝ) = 1 ^ e := (Real.one_rpow e).symm
      _ ≤ (2 * b * deltaBeta β) ^ e := Real.rpow_le_rpow zero_le_one h1_2b he_nn
      _ = (2 * b) ^ e * deltaBeta β ^ e := Real.mul_rpow (by positivity) hδ.le
      _ ≤ (2 * b) ^ e * rhs := by gcongr
    have hV6_le : ∫ x, V k t β x ^ (6 : ℝ) ≤
        (k : ℝ) ^ 6 * TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ) := by
      refine (integral_rpow_six_V_le ht hβ).trans_eq ?_
      rw [Real.mul_rpow (Nat.cast_nonneg k) (by positivity), ← Real.rpow_mul hS.le]; norm_num
    have hiU := integrable_pow_six memLp_U U_nonneg
    have hiV := integrable_pow_six (memLp_V (k := k) ht hβ) (V_nonneg ht.le hβ)
    have hm := (integral_mono (integrable_U_rpow_mul_V_rpow hk ht hβ hν0 hν6) (hiU.add hiV)
      (fun x ↦ U_rpow_mul_V_rpow_le_add ht hβ hν0 hν6 x)).trans_eq (integral_add hiU hiV)
    rw [integral_U_pow_six] at hm
    have hm1 : ∫ x, U x ^ (6 - ν) * V k t β x ^ ν ≤
        (1 + (k : ℝ) ^ 6) * TauCeti.sharpSobolevConst 3 2 ^ (-3 : ℝ) :=
      (hm.trans (add_le_add le_rfl hV6_le)).trans_eq (by ring)
    exact (hm1.trans (le_mul_of_one_le_right (by positivity) h1_le)).trans
      ((by dsimp only [C_hi]; ring : _ = C_hi * rhs).trans_le (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by dsimp only [C_lo]; positivity)) hrhs_nn))
  · push Not at hhalf; have htδ : t * deltaBeta β < 1 := hhalf.trans (by norm_num)
    have hpt : ∀ x, U x ^ (6 - ν) * V k t β x ^ ν ≤ 2 ^ ν *
        (U x ^ (6 - ν - 0) * Utj k t β 0 x ^ ν *
          (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ (0 : ℝ) +
        U x ^ (6 - 0 - ν) * Utj k t β 0 x ^ (0 : ℝ) *
          (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ ν) := fun x ↦ by
      have hadd := add_rpow_le_two_rpow_mul (Utj_nonneg (k := k) ht.le hβ 0 x)
        (Finset.sum_nonneg (s := Finset.univ.erase (0 : Fin k)) fun j _ ↦
          Utj_nonneg (k := k) ht.le hβ j x) hν0
      rw [← V_eq_Utj_zero_add_sum (k := k)] at hadd; simp only [Real.rpow_zero, mul_one, sub_zero]
      exact (mul_le_mul_of_nonneg_left hadd (Real.rpow_nonneg (U_nonneg x) _)).trans_eq (by ring)
    have hint := integral_le_mul_Omega1_pv_add hk ht hβ htδ ν 0 0 ν hν0 le_rfl (by linarith)
      le_rfl hν0 (by linarith) (fun x ↦ mul_nonneg (Real.rpow_nonneg (U_nonneg x) _)
        (Real.rpow_nonneg (V_nonneg (k := k) ht.le hβ x) _))
      (integrable_U_rpow_mul_V_rpow hk ht hβ hν0 hν6)
      (fun x ↦ by rw [U_rot_eq, V_rot_eq (by omega)]) (2 ^ ν) hpt
    have h1 := hPV1 hβ htIcc; have h2 := hPV2 hβ htIcc; rw [add_zero] at h1; rw [zero_add] at h2
    have hδ_le1 : deltaBeta β ^ (ν / 2) ≤ rhs :=
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ_lt.le (min_le_left _ _)).trans he_le
    have hf2_1 : f2 (deltaBeta β) k ν 0 ≤ rhs := by
      rw [f2_def]; rcases lt_trichotomy ν 3 with hlt | rfl | hgt
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, add_zero]
        have hk_inv : (k : ℝ) ^ (ν - 3) ≤ 1 := by
          rw [← Real.rpow_zero (k : ℝ)]; exact Real.rpow_le_rpow_of_exponent_le hk1_r (by linarith)
        exact (mul_le_mul hδ_le1 hk_inv (by positivity) hrhs_nn).trans_eq (mul_one _)
      · rw [ite_eq_right_iff.mpr (by norm_num), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          add_zero]; dsimp only [rhs]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_gt,
          ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne', zero_sub]
        exact (Real.rpow_le_rpow_of_exponent_ge hδ hδ_lt.le
          ((min_le_right _ _).trans_eq (by ring))).trans he_le
    have hf2_2 : f2 (deltaBeta β) k 0 ν ≤ rhs := (f2_zero_fst_le (by omega) hδ).trans hδ_le1
    refine (hint.trans (by gcongr)).trans ((by gcongr : (k : ℝ) * 2 ^ ν *
      (Cp1 * (deltaBeta β ^ (ν / 2) + f2 (deltaBeta β) k ν 0) +
        Cp2 * (deltaBeta β ^ (ν / 2) + f2 (deltaBeta β) k 0 ν)) ≤
      (k : ℝ) * 2 ^ ν * (Cp1 * (rhs + rhs) + Cp2 * (rhs + rhs))).trans ?_)
    exact (by dsimp only [C_lo]; ring : _ = C_lo * rhs).trans_le (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by dsimp only [C_hi]; positivity)) hrhs_nn)

private lemma eLpNorm_U_pow_V_pow_toReal_le (k : ℕ) (hk : 2 ≤ k) {a b r : ℝ} (ha : 0 < a)
    (hab : a < b) (hr1 : 1 ≤ r) (p q : ℕ) (hsum : (p + q : ℝ) * r = 6) :
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Set.Icc a b →
      MemLp (fun x ↦ U x ^ p * V k t β x ^ q) (ENNReal.ofReal r) volume →
        (eLpNorm (fun x ↦ U x ^ p * V k t β x ^ q) (ENNReal.ofReal r) volume).toReal ≤
          C * (if (q : ℝ) * r = 3
            then deltaBeta β ^ (3 / 2 / r) * |Real.log (deltaBeta β)| ^ (1 / r)
            else deltaBeta β ^ (min ((q * r) / 2) (3 - (q * r) / 2) / r)) := by
  let ν : ℝ := q * r; have hν0 : 0 ≤ ν := by dsimp only [ν]; positivity
  have hν6 : ν ≤ 6 := by
    dsimp only [ν]; nlinarith [add_mul (p : ℝ) (q : ℝ) r, Nat.cast_nonneg (α := ℝ) p]
  have h6ν : 6 - ν = (p : ℝ) * r := by dsimp only [ν]; linarith [add_mul (p : ℝ) (q : ℝ) r]
  obtain ⟨C, hC, h0⟩ := integral_U_rpow_mul_V_rpow_general k hk ha hab hν0 hν6
  refine ⟨C ^ (1 / r), Real.rpow_pos_of_pos hC _, fun {β} hβ {t} htIcc hm ↦ ?_⟩
  have ht : 0 < t := ha.trans_le htIcc.1; have hδ := deltaBeta_pos hβ
  have hint : ∫ x, |U x ^ p * V k t β x ^ q| ^ r ≤
      C * (if ν = 3 then deltaBeta β ^ (3 / 2 : ℝ) * |Real.log (deltaBeta β)|
        else deltaBeta β ^ min (ν / 2) (3 - ν / 2)) := by
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans_le (h0 hβ htIcc)
    have hU := U_nonneg x; have hV := V_nonneg (k := k) ht.le hβ x
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg hU p) (pow_nonneg hV q)),
      Real.mul_rpow (pow_nonneg hU p) (pow_nonneg hV q), ← Real.rpow_natCast (U x) p,
      ← Real.rpow_mul hU, ← Real.rpow_natCast (V k t β x) q, ← Real.rpow_mul hV, h6ν]
  refine (eLpNorm_ofReal_toReal_le_of_integral hr1 hm hint).trans_eq ?_
  dsimp only [ν]; split_ifs
  · rw [Real.mul_rpow hC.le (by positivity), Real.mul_rpow (Real.rpow_nonneg hδ.le _)
      (abs_nonneg _), ← Real.rpow_mul hδ.le, mul_one_div]
  · rw [Real.mul_rpow hC.le (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le, mul_one_div]

private lemma eLpNorm_U_V_half_le (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (p q : ℕ) (hpq : p + q = 4) (hq : q = 1 ∨ q = 3) :
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Set.Icc a b →
      MemLp (fun x ↦ U x ^ p * V k t β x ^ q) (ENNReal.ofReal (3 / 2 : ℝ)) volume →
        (eLpNorm (fun x ↦ U x ^ p * V k t β x ^ q) (ENNReal.ofReal (3 / 2 : ℝ)) volume).toReal ≤
          C * Real.sqrt (deltaBeta β) := by
  obtain ⟨C, hC, hbd⟩ := eLpNorm_U_pow_V_pow_toReal_le k hk ha hab (r := 3 / 2) (by norm_num) p q
    (by rw [← Nat.cast_add, hpq]; norm_num)
  refine ⟨C, hC, fun {β} hβ {t} ht hm ↦ ?_⟩
  have h1 := hbd hβ ht hm
  rwa [ite_eq_right_iff.mpr (by rcases hq with rfl | rfl <;> norm_num),
    show min ((q : ℝ) * (3 / 2) / 2) (3 - (q : ℝ) * (3 / 2) / 2) / (3 / 2) = 1 / 2 by
      rcases hq with rfl | rfl <;> norm_num, ← Real.sqrt_eq_rpow] at h1

/-- Membership `U^2 V^2 ∈ L^{3/2}(ℝ³)` for `t > 0`, `β < -√2`. -/
theorem memLp_U_sq_V_sq {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    MemLp (fun x ↦ U x ^ 2 * V k t β x ^ 2) (ENNReal.ofReal (3 / 2 : ℝ)) volume :=
  (memLp_three_halves_of_four_memLp_six memLp_U memLp_U (memLp_V ht hβ) (memLp_V ht hβ)).ae_eq
    (ae_of_all _ fun _ ↦ by ring)

/-- Sharp `L^{3/2}` bound `‖U^2 V^2‖_{3/2} ≤ C δ_β |log δ_β|^{2/3}` (`arXiv:2411.07951` L1203). -/
theorem eLpNorm_U_sq_V_sq_le (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Set.Icc a b →
      (eLpNorm (fun x ↦ U x ^ 2 * V k t β x ^ 2) (ENNReal.ofReal (3 / 2 : ℝ)) volume).toReal ≤
        C * deltaBeta β * |Real.log (deltaBeta β)| ^ (2 / 3 : ℝ) := by
  obtain ⟨C, hC, hbd⟩ :=
    eLpNorm_U_pow_V_pow_toReal_le k hk ha hab (r := 3 / 2) (by norm_num) 2 2 (by norm_num)
  refine ⟨C, hC, fun {β} hβ {t} ht ↦ ?_⟩
  have h1 := hbd hβ ht (memLp_U_sq_V_sq (k := k) (ha.trans_le ht.1) hβ)
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num : ((2 : ℕ) : ℝ) * (3 / 2) = 3) h)] at h1
  exact h1.trans_eq (by norm_num; ring)

/-- Membership `U V^3 ∈ L^{3/2}(ℝ³)` for `t > 0`, `β < -√2`. -/
theorem memLp_U_V_cubed {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    MemLp (fun x ↦ U x * V k t β x ^ 3) (ENNReal.ofReal (3 / 2 : ℝ)) volume :=
  (memLp_three_halves_of_four_memLp_six memLp_U (memLp_V ht hβ) (memLp_V ht hβ)
    (memLp_V ht hβ)).ae_eq (ae_of_all _ fun _ ↦ by ring)

/-- Sharp `L^{3/2}` bound `‖U V^3‖_{3/2} ≤ C √δ_β` (`arXiv:2411.07951` L1211–1216). -/
theorem eLpNorm_U_V_cubed_le (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Set.Icc a b →
      (eLpNorm (fun x ↦ U x * V k t β x ^ 3) (ENNReal.ofReal (3 / 2 : ℝ)) volume).toReal ≤
        C * Real.sqrt (deltaBeta β) := by
  obtain ⟨C, hC, hbd⟩ := eLpNorm_U_V_half_le k hk ha hab 1 3 rfl (Or.inr rfl)
  exact ⟨C, hC, fun {β} hβ {t} ht ↦ by
    simpa only [pow_one] using hbd hβ ht
      ((memLp_U_V_cubed (k := k) (ha.trans_le ht.1) hβ).ae_eq (ae_of_all _ fun _ ↦ by simp))⟩

/-- Membership `U^3 V ∈ L^{3/2}(ℝ³)` for `t > 0`, `β < -√2`. -/
theorem memLp_U_cubed_V {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    MemLp (fun x ↦ U x ^ 3 * V k t β x) (ENNReal.ofReal (3 / 2 : ℝ)) volume :=
  (memLp_three_halves_of_four_memLp_six memLp_U memLp_U memLp_U (memLp_V ht hβ)).ae_eq
    (ae_of_all _ fun _ ↦ by ring)

/-- Sharp `L^{3/2}` bound `‖U^3 V‖_{3/2} ≤ C √δ_β` (`arXiv:2411.07951` L1218–1221). -/
theorem eLpNorm_U_cubed_V_le (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Set.Icc a b →
      (eLpNorm (fun x ↦ U x ^ 3 * V k t β x) (ENNReal.ofReal (3 / 2 : ℝ)) volume).toReal ≤
        C * Real.sqrt (deltaBeta β) := by
  obtain ⟨C, hC, hbd⟩ := eLpNorm_U_V_half_le k hk ha hab 3 1 rfl (Or.inl rfl)
  exact ⟨C, hC, fun {β} hβ {t} ht ↦ by
    simpa only [pow_one] using hbd hβ ht
      ((memLp_U_cubed_V (k := k) (ha.trans_le ht.1) hβ).ae_eq (ae_of_all _ fun _ ↦ by simp))⟩

/-! ### 3. Error Terms `E1`, `E2`, `E1Star`, `E2Star` and Proposition `P.error` -/

/-- First error term `\mathcal{E}_1(x) = \beta U(x)^2 V(x)^3` from `\eqref{E.error}`. -/
def E1 (k : ℕ) (t β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ := β * U x ^ 2 * V k t β x ^ 3

/-- Unfolding lemma for `E1`. -/
theorem E1_def (k : ℕ) (t β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    E1 k t β x = β * U x ^ 2 * V k t β x ^ 3 := by rfl

/-- Membership `E1 k t β ∈ L^{6/5}(ℝ³)` for `t > 0`, `β < -√2`. -/
theorem memLp_E1 {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    MemLp (E1 k t β) (Sobolev.sobolevDualExp 3) volume :=
  ((memLp_dual_of_five_memLp_six memLp_U memLp_U (memLp_V ht hβ) (memLp_V ht hβ)
    (memLp_V ht hβ)).const_mul β).ae_eq (ae_of_all _ fun _ ↦ by simp only [E1]; ring)

private lemma memLp_V_pow_five_sub_sum {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    MemLp (fun x ↦ V k t β x ^ 5 - ∑ j : Fin k, Utj k t β j x ^ 5)
      (Sobolev.sobolevDualExp 3) volume :=
  ((memLp_dual_of_five_memLp_six (memLp_V ht hβ) (memLp_V ht hβ) (memLp_V ht hβ)
    (memLp_V ht hβ) (memLp_V ht hβ)).ae_eq (ae_of_all _ fun _ ↦ by ring)).sub
    (memLp_finsetSum Finset.univ fun (j : Fin k) _ ↦ memLp_Utj_pow_five ht hβ j)

/-- Second error term `\mathcal{E}_2(x) = V^5 - \sum U_{t,j}^5 + \beta U^3 V^2`
from `\eqref{E.error}`. -/
def E2 (k : ℕ) (t β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  V k t β x ^ 5 - ∑ j : Fin k, Utj k t β j x ^ 5 + β * U x ^ 3 * V k t β x ^ 2

/-- Unfolding lemma for `E2`. -/
theorem E2_def (k : ℕ) (t β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    E2 k t β x =
      V k t β x ^ 5 - ∑ j : Fin k, Utj k t β j x ^ 5 + β * U x ^ 3 * V k t β x ^ 2 := by rfl

/-- Membership `E2 k t β ∈ L^{6/5}(ℝ³)` for `t > 0`, `β < -√2`. -/
theorem memLp_E2 {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    MemLp (E2 k t β) (Sobolev.sobolevDualExp 3) volume :=
  (memLp_V_pow_five_sub_sum ht hβ).add
    (((memLp_dual_of_five_memLp_six memLp_U memLp_U memLp_U (memLp_V ht hβ)
      (memLp_V ht hβ)).const_mul β).ae_eq (ae_of_all _ fun _ ↦ by ring))

/-- First error term `E1Star k t β = (-Δ)⁻¹(E1 k t β)` in `\dot{H}^1(ℝ³)` (`0` outside domain). -/
def E1Star (k : ℕ) (t β : ℝ) : DotH1 :=
  if ht : 0 < t then
    if hβ : β < -Real.sqrt 2 then rieszInv ((memLp_E1 ht hβ).toLp (E1 k t β)) else 0
  else 0

/-- Unfolding lemma for `E1Star`. -/
theorem E1Star_def (k : ℕ) (t β : ℝ) :
    E1Star k t β = if ht : 0 < t then
      if hβ : β < -Real.sqrt 2 then rieszInv ((memLp_E1 ht hβ).toLp (E1 k t β)) else 0
    else 0 := by rfl

/-- Evaluation of `E1Star` for `0 < t` and `β < -√2`. -/
@[simp]
theorem E1Star_of_pos (k : ℕ) {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    E1Star k t β = rieszInv ((memLp_E1 ht hβ).toLp (E1 k t β)) := by
  simp only [E1Star_def, ht, hβ, ↓reduceDIte]

/-- Second error term `E2Star k t β = (-Δ)⁻¹(E2 k t β)` in `\dot{H}^1(ℝ³)` (`0` outside domain). -/
def E2Star (k : ℕ) (t β : ℝ) : DotH1 :=
  if ht : 0 < t then
    if hβ : β < -Real.sqrt 2 then rieszInv ((memLp_E2 ht hβ).toLp (E2 k t β)) else 0
  else 0

/-- Unfolding lemma for `E2Star`. -/
theorem E2Star_def (k : ℕ) (t β : ℝ) :
    E2Star k t β = if ht : 0 < t then
      if hβ : β < -Real.sqrt 2 then rieszInv ((memLp_E2 ht hβ).toLp (E2 k t β)) else 0
    else 0 := by rfl

/-- Evaluation of `E2Star` for `0 < t` and `β < -√2`. -/
@[simp]
theorem E2Star_of_pos (k : ℕ) {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    E2Star k t β = rieszInv ((memLp_E2 ht hβ).toLp (E2 k t β)) := by
  simp only [E2Star_def, ht, hβ, ↓reduceDIte]

private lemma kelvinTransform_three_of_ne_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    kelvinTransform f x = ‖x‖⁻¹ * f (EuclideanGeometry.inversion 0 1 x) := by
  rw [kelvinTransform_of_ne_zero _ hx, finrank_euclideanSpace_fin, smul_eq_mul,
    show (2 : ℝ) - (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]

private lemma kelvinDualTransform_three_of_ne_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    Sobolev.kelvinDualTransform f x = (‖x‖⁻¹) ^ 5 * f (EuclideanGeometry.inversion 0 1 x) := by
  rw [Sobolev.kelvinDualTransform_of_ne_zero _ hx, finrank_euclideanSpace_fin,
    show -((3 : ℕ) : ℝ) - 2 = -((5 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (norm_pos_iff.mpr hx).le, Real.rpow_natCast, inv_pow]

/-- Pointwise almost-everywhere `X_k` symmetry predicate on measurable functions `ℝ³ → ℝ`. -/
def XkSymmFn (k : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ((fun x ↦ f (reflX2 x)) =ᵐ[volume] f) ∧ ((fun x ↦ f (reflX3 x)) =ᵐ[volume] f) ∧
  ((fun x ↦ f (rot (2 * Real.pi / (k : ℝ)) x)) =ᵐ[volume] f) ∧ (kelvinTransform f =ᵐ[volume] f)

/-- Unfolding lemma for `XkSymmFn`. -/
theorem xkSymmFn_def (k : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    XkSymmFn k f ↔
      ((fun x ↦ f (reflX2 x)) =ᵐ[volume] f) ∧ ((fun x ↦ f (reflX3 x)) =ᵐ[volume] f) ∧
      ((fun x ↦ f (rot (2 * Real.pi / (k : ℝ)) x)) =ᵐ[volume] f) ∧
      (kelvinTransform f =ᵐ[volume] f) := Iff.rfl

/-- Transfer `X_k` symmetry from `u ∈ Xk k` to any function `f =ᵐ embVal u`. -/
theorem symm_of_embVal_ae_mem_Xk {k : ℕ} {u : DotH1}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : embVal u =ᵐ[volume] f) (hmem : u ∈ Xk k) :
    XkSymmFn k f := by
  obtain ⟨h1, h2, h3, hK⟩ := mem_Xk_iff_embVal_ae.mp hmem
  have hisom (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (hT : (fun x ↦ embVal u (T x)) =ᵐ[volume] embVal u) : (fun x ↦ f (T x)) =ᵐ[volume] f := by
    filter_upwards [T.measurePreserving.quasiMeasurePreserving.ae_eq_comp hu, hT, hu] with
      x hx1 hx2 hx3; simp only [Function.comp_apply] at hx1; rw [← hx1, hx2, hx3]
  refine ⟨hisom _ h1, hisom _ h2, hisom _ h3, ?_⟩
  filter_upwards [Sobolev.kelvinTransform_ae_eq_of_ae_eq hu (μ := volume), hK, hu] with
    x hx1 hx2 hx3; rw [← hx1, hx2, hx3]

private lemma sum_Utj_pow_five_symm {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1) :
    ((fun x ↦ ∑ j : Fin k, Utj k t β j (reflX2 x) ^ 5) =ᵐ[volume]
      fun x ↦ ∑ j : Fin k, Utj k t β j x ^ 5) ∧
    ((fun x ↦ ∑ j : Fin k, Utj k t β j (reflX3 x) ^ 5) =ᵐ[volume]
      fun x ↦ ∑ j : Fin k, Utj k t β j x ^ 5) ∧
    ((fun x ↦ ∑ j : Fin k, Utj k t β j (rot (2 * Real.pi / (k : ℝ)) x) ^ 5) =ᵐ[volume]
      fun x ↦ ∑ j : Fin k, Utj k t β j x ^ 5) ∧
    (Sobolev.kelvinDualTransform (fun x ↦ ∑ j : Fin k, Utj k t β j x ^ 5) =ᵐ[volume]
      fun x ↦ ∑ j : Fin k, Utj k t β j x ^ 5) := by
  have htd := mul_pos ht (deltaBeta_pos hβ)
  have hnorm_j (j : Fin k) : (t * deltaBeta β) ^ 2 + ‖xi k t β j‖ ^ 2 = 1 := by
    have := pow_le_pow_left₀ htd.le htδ 2
    rw [norm_sq_xi (by linarith [mul_pow t (deltaBeta β) 2]) j, mul_pow]; ring
  refine ⟨ae_of_all _ fun x ↦ ?_, ae_of_all _ fun x ↦ ?_, ae_of_all _ fun x ↦ ?_, ?_⟩
  · refine (Finset.sum_congr rfl fun j _ ↦ congrArg (· ^ 5) ?_).trans
      (Fintype.sum_equiv (Equiv.neg (Fin k)) _ _ fun _ ↦ rfl)
    have hinvol : reflX2 (reflX2 (xi k t β j)) = xi k t β j := by
      have h := reflX2.apply_symm_apply (xi k t β j); rwa [reflX2_symm] at h
    simp only [Utj_def, bubble_def, U_def, norm_smul, Equiv.neg_apply]
    rw [← reflX2_xi k t β j, show ‖reflX2 x - xi k t β j‖ = ‖x - reflX2 (xi k t β j)‖ by
      rw [← reflX2.norm_map (x - reflX2 (xi k t β j)), map_sub, hinvol]]
  · refine Finset.sum_congr rfl fun j _ ↦ congrArg (· ^ 5) ?_
    simp only [Utj_def, bubble_def, U_def, norm_smul]
    rw [show ‖reflX3 x - xi k t β j‖ = ‖x - xi k t β j‖ by
      conv_lhs => rw [← reflX3_xi k t β j, ← map_sub reflX3 x (xi k t β j), reflX3.norm_map]]
  · simpa only [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      sum_Utj_rpow_rot_eq (k := k) (by omega) t β 5 x
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 3)))] with
      x hx0
    rw [kelvinDualTransform_three_of_ne_zero hx0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hk_b := kelvinTransform_bubble_eq htd (hnorm_j j) hx0
    rw [kelvinTransform_three_of_ne_zero hx0] at hk_b
    rw [← mul_pow]; exact congrArg (· ^ 5) (by simpa only [Utj_def] using hk_b)

private lemma kelvinDual_c_pow_mul_ae_ee (c : ℝ) (a b : ℕ) (hab : a + b = 5)
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hfK : kelvinTransform f =ᵐ[volume] f) (hgK : kelvinTransform g =ᵐ[volume] g) :
    Sobolev.kelvinDualTransform (fun x ↦ c * f x ^ a * g x ^ b) =ᵐ[volume]
      fun x ↦ c * f x ^ a * g x ^ b := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 3))),
    hfK, hgK] with x hx0 hfx hgx
  rw [kelvinDualTransform_three_of_ne_zero hx0, show (‖x‖⁻¹) ^ 5 *
      (c * f (EuclideanGeometry.inversion 0 1 x) ^ a * g (EuclideanGeometry.inversion 0 1 x) ^ b) =
      c * kelvinTransform f x ^ a * kelvinTransform g x ^ b by
    rw [kelvinTransform_three_of_ne_zero hx0 f, kelvinTransform_three_of_ne_zero hx0 g,
      ← hab, pow_add]; ring, hfx, hgx]

/-- Symmetry `E1Star k t β ∈ Xk k` whenever `2 ≤ k` and `t * δ_β ≤ 1`. -/
theorem E1Star_mem_Xk {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (htδ : t * deltaBeta β ≤ 1) :
    E1Star k t β ∈ Xk k := by
  by_cases ht : 0 < t <;> by_cases hβ : β < -Real.sqrt 2
  · rw [E1Star_of_pos k ht hβ]
    obtain ⟨hu1, hu2, hu3, huK⟩ := symm_of_embVal_ae_mem_Xk embVal_U_D1p0_ae (U_D1p0_mem_Xk k)
    obtain ⟨hv1, hv2, hv3, hvK⟩ :=
      symm_of_embVal_ae_mem_Xk (embVal_VD1p0_ae ht hβ) (VD1p0_mem_Xk hk ht hβ htδ)
    have hsym (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
        (hTu : (fun x ↦ U (T x)) =ᵐ[volume] U) (hTv : (fun x ↦ V k t β (T x)) =ᵐ[volume] V k t β) :
        (fun x ↦ E1 k t β (T x)) =ᵐ[volume] E1 k t β :=
      hTu.mp (hTv.mono fun x hvx hux ↦ by simp only [E1_def, hux, hvx])
    exact rieszInv_mem_Xk_of_symm (memLp_E1 ht hβ) (hsym _ hu1 hv1) (hsym _ hu2 hv2)
      (hsym _ hu3 hv3) (by
        rw [show E1 k t β = fun x ↦ β * U x ^ 2 * V k t β x ^ 3 from funext (E1_def k t β)]
        exact kelvinDual_c_pow_mul_ae_ee β 2 3 rfl huK hvK)
  all_goals simp only [E1Star_def, ht, hβ, ↓reduceDIte]; exact (Xk k).zero_mem

/-- Symmetry `E2Star k t β ∈ Xk k` whenever `2 ≤ k` and `t * δ_β ≤ 1`. -/
theorem E2Star_mem_Xk {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (htδ : t * deltaBeta β ≤ 1) :
    E2Star k t β ∈ Xk k := by
  by_cases ht : 0 < t <;> by_cases hβ : β < -Real.sqrt 2
  · rw [E2Star_of_pos k ht hβ]
    obtain ⟨hu1, hu2, hu3, huK⟩ := symm_of_embVal_ae_mem_Xk embVal_U_D1p0_ae (U_D1p0_mem_Xk k)
    obtain ⟨hv1, hv2, hv3, hvK⟩ :=
      symm_of_embVal_ae_mem_Xk (embVal_VD1p0_ae ht hβ) (VD1p0_mem_Xk hk ht hβ htδ)
    obtain ⟨hs1, hs2, hs3, hsK⟩ := sum_Utj_pow_five_symm hk ht hβ htδ
    have hsym (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
        (hTu : (fun x ↦ U (T x)) =ᵐ[volume] U) (hTv : (fun x ↦ V k t β (T x)) =ᵐ[volume] V k t β)
        (hTs : (fun x ↦ ∑ j : Fin k, Utj k t β j (T x) ^ 5) =ᵐ[volume]
          fun x ↦ ∑ j : Fin k, Utj k t β j x ^ 5) :
        (fun x ↦ E2 k t β (T x)) =ᵐ[volume] E2 k t β := by
      filter_upwards [hTu, hTv, hTs] with x hux hvx hsx; simp only [E2_def]; rw [hvx, hsx, hux]
    have hK : Sobolev.kelvinDualTransform (E2 k t β) =ᵐ[volume] E2 k t β := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 3))),
        kelvinDual_c_pow_mul_ae_ee 1 5 0 rfl hvK hvK, hsK,
        kelvinDual_c_pow_mul_ae_ee β 3 2 rfl huK hvK] with x hx0 hx5 hxs hxuv
      simp only [one_mul, pow_zero, mul_one] at hx5
      rw [kelvinDualTransform_three_of_ne_zero hx0]; dsimp only [E2]
      rw [mul_add, mul_sub, ← kelvinDualTransform_three_of_ne_zero hx0 (fun y ↦ V k t β y ^ 5),
        hx5, ← kelvinDualTransform_three_of_ne_zero hx0 (fun y ↦ ∑ j : Fin k, Utj k t β j y ^ 5),
        hxs, ← kelvinDualTransform_three_of_ne_zero hx0 (fun y ↦ β * U y ^ 3 * V k t β y ^ 2),
        hxuv]
    exact rieszInv_mem_Xk_of_symm (memLp_E2 ht hβ)
      (hsym _ hu1 hv1 hs1) (hsym _ hu2 hv2 hs2) (hsym _ hu3 hv3 hs3) hK
  all_goals simp only [E2Star_def, ht, hβ, ↓reduceDIte]; exact (Xk k).zero_mem

private lemma norm_toLp_beta_U_pow_mul_V_pow_le (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (p q : ℕ) (hpq : p + q = 5) (hq : q = 2 ∨ q = 3) :
    let _ := fact_dual_ee
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Set.Icc a b →
      ∀ hm : MemLp (fun x ↦ β * U x ^ p * V k t β x ^ q) (Sobolev.sobolevDualExp 3) volume,
        ‖hm.toLp _‖ ≤ C * deltaBeta β * (1 + |β|) := by
  let _ := fact_dual_ee
  obtain ⟨C, hC, hbd⟩ := eLpNorm_U_pow_V_pow_toReal_le k hk ha hab (r := 6 / 5) (by norm_num) p q
    (by rw [← Nat.cast_add, hpq]; norm_num)
  refine ⟨C, hC, fun {β} hβ {t} htIcc hm ↦ ?_⟩
  have ht : 0 < t := ha.trans_le htIcc.1
  have hm0 : MemLp (fun x ↦ U x ^ p * V k t β x ^ q) (ENNReal.ofReal (6 / 5 : ℝ)) volume := by
    rw [← Sobolev.sobolevDualExp_three]; rcases hq with rfl | rfl
    · obtain rfl : p = 3 := by omega
      exact (memLp_dual_of_five_memLp_six memLp_U memLp_U memLp_U (memLp_V ht hβ)
        (memLp_V ht hβ)).ae_eq (ae_of_all _ fun _ ↦ by ring)
    · obtain rfl : p = 2 := by omega
      exact (memLp_dual_of_five_memLp_six memLp_U memLp_U (memLp_V ht hβ) (memLp_V ht hβ)
        (memLp_V ht hβ)).ae_eq (ae_of_all _ fun _ ↦ by ring)
  have h1 := hbd hβ htIcc hm0
  rw [ite_eq_right_iff.mpr (by rcases hq with rfl | rfl <;> norm_num),
    show min (((q : ℝ) * (6 / 5)) / 2) (3 - ((q : ℝ) * (6 / 5)) / 2) / (6 / 5) = 1 by
      rcases hq with rfl | rfl <;> norm_num, Real.rpow_one] at h1
  rw [Lp.norm_toLp, Sobolev.sobolevDualExp_three,
    show (fun x ↦ β * U x ^ p * V k t β x ^ q) = β • fun x ↦ U x ^ p * V k t β x ^ q from
      funext fun _ ↦ by simp [mul_assoc],
    eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  exact ((mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (mul_nonneg hC.le (deltaBeta_pos hβ).le))).trans_eq
    (by ring)

private lemma prop_error_E2b_norm_le (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let _ := fact_dual_ee
    ∃ C > 0, ∀ {β : ℝ} (hβ : β < -Real.sqrt 2) {t : ℝ} (htIcc : t ∈ Set.Icc a b),
      ‖(memLp_V_pow_five_sub_sum (k := k) (ha.trans_le htIcc.1) hβ).toLp
        (fun x ↦ V k t β x ^ 5 - ∑ j : Fin k, Utj k t β j x ^ 5)‖ ≤
        C * deltaBeta β * (1 + |β|) := by
  let _ := fact_dual_ee; let _ : NeZero k := ⟨by omega⟩
  have hS := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
  obtain ⟨Cp3, hCp3, hPV3⟩ := lemma_PremoselliVetois_fixed_k k hk (ν := 24 / 5) (γ := 6 / 5)
    (by norm_num) (by norm_num) (by norm_num) ha hab
  obtain ⟨Cp4, hCp4, hPV4⟩ := lemma_PremoselliVetois_fixed_k k hk (ν := 0) (γ := 6)
    (by norm_num) (by norm_num) (by norm_num) ha hab
  let C_hi : ℝ := 2 * b * (k : ℝ) ^ 5 * TauCeti.sharpSobolevConst 3 2 ^ (-(5 / 2 : ℝ))
  let C_lo : ℝ := ((k : ℝ) * (31 * 2) ^ (6 / 5 : ℝ) * (2 * Cp3 + 2 * Cp4)) ^ (5 / 6 : ℝ)
  have hb0 : 0 < b := ha.trans hab
  have hClo : 0 < C_lo := by dsimp only [C_lo]; positivity
  refine ⟨C_hi + C_lo + 1, by dsimp only [C_hi]; positivity, fun {β} hβ {t} htIcc ↦ ?_⟩
  have ht : 0 < t := ha.trans_le htIcc.1; have hδ := deltaBeta_pos hβ
  have hδ_lt : deltaBeta β < 1 :=
    (deltaBeta_lt_exp_neg_two hβ).trans (Real.exp_lt_one_iff.mpr (by norm_num))
  set hm := memLp_V_pow_five_sub_sum (k := k) ht hβ
  have hb_fi : Integrable
      (fun x ↦ |V k t β x ^ 5 - ∑ j : Fin k, Utj k t β j x ^ 5| ^ (6 / 5 : ℝ)) volume := by
    simpa only [Sobolev.sobolevDualExp_three, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6 / 5),
      Real.norm_eq_abs] using hm.integrable_norm_rpow
      (by rw [Sobolev.sobolevDualExp_three]; simp)
      (by rw [Sobolev.sobolevDualExp_three]; exact ENNReal.ofReal_ne_top)
  have h1β : (1 : ℝ) ≤ 1 + |β| := le_add_of_nonneg_right (abs_nonneg _)
  by_cases hhalf : 1 / 2 ≤ t * deltaBeta β
  · have h1_le : 1 ≤ 2 * b * deltaBeta β := by nlinarith [htIcc.2]
    have hint_le : ∫ x, |V k t β x ^ 5 - ∑ j : Fin k, Utj k t β j x ^ 5| ^ (6 / 5 : ℝ) ≤
        ((k : ℝ) * TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ))) ^ (6 : ℝ) := by
      refine (integral_mono hb_fi (integrable_pow_six (memLp_V (k := k) ht hβ)
        (V_nonneg ht.le hβ)) fun x ↦ ?_).trans (integral_rpow_six_V_le ht hβ)
      have hnn := V_pow_five_sub_sum_nonneg (k := k) ht.le hβ x
      rw [abs_of_nonneg hnn]
      refine (Real.rpow_le_rpow hnn (sub_le_self _ (Finset.sum_nonneg fun j _ ↦
        pow_nonneg (Utj_nonneg ht.le hβ j x) 5)) (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast (V k t β x) 5, ← Real.rpow_mul (V_nonneg (k := k) ht.le hβ x)]
      norm_num
    have hb_norm := norm_toLp_dual_le_of_integral hm hint_le
    rw [← Real.rpow_mul (by positivity), show (6 : ℝ) * (5 / 6 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, mul_pow, show (TauCeti.sharpSobolevConst 3 2 ^ (-(1 / 2 : ℝ))) ^ 5 =
        TauCeti.sharpSobolevConst 3 2 ^ (-(5 / 2 : ℝ)) by
        rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hS.le]; norm_num] at hb_norm
    exact hb_norm.trans ((le_mul_of_one_le_left (by positivity) h1_le).trans
      ((le_mul_of_one_le_left (by positivity) h1β).trans ((by dsimp only [C_hi]; ring :
        (1 + |β|) * (2 * b * deltaBeta β * ((k : ℝ) ^ 5 *
          TauCeti.sharpSobolevConst 3 2 ^ (-(5 / 2 : ℝ)))) =
        C_hi * deltaBeta β * (1 + |β|)).trans_le (by gcongr; linarith))))
  · push Not at hhalf; have htδ : t * deltaBeta β < 1 := hhalf.trans (by norm_num)
    have hb_pt : ∀ x, |V k t β x ^ 5 - ∑ j : Fin k, Utj k t β j x ^ 5| ^ (6 / 5 : ℝ) ≤
        (31 * 2) ^ (6 / 5 : ℝ) * (U x ^ ((6 : ℝ) - 24 / 5 - 6 / 5) * Utj k t β 0 x ^ (24 / 5 : ℝ) *
            (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ (6 / 5 : ℝ) +
          U x ^ ((6 : ℝ) - 0 - 6) * Utj k t β 0 x ^ (0 : ℝ) *
            (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ (6 : ℝ)) := fun x ↦ by
      have hU0 := Utj_nonneg ht.le hβ (0 : Fin k) x
      have hS_nn : 0 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x :=
        Finset.sum_nonneg fun j _ ↦ Utj_nonneg ht.le hβ j x
      have hsub_nn := V_pow_five_sub_sum_nonneg (k := k) ht.le hβ x
      have hadd := add_rpow_le_two_rpow_mul (mul_nonneg (pow_nonneg hU0 4) hS_nn)
        (pow_nonneg hS_nn 5) (by norm_num : (0 : ℝ) ≤ 6 / 5)
      rw [abs_of_nonneg hsub_nn]
      refine (((Real.rpow_le_rpow hsub_nn (V_pow_five_sub_sum_le (k := k) ht.le hβ x)
        (by norm_num)).trans_eq (Real.mul_rpow (by norm_num) (by positivity))).trans
        (mul_le_mul_of_nonneg_left hadd (by positivity))).trans_eq ?_
      rw [← mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 31) (by norm_num : (0 : ℝ) ≤ 2),
        Real.mul_rpow (pow_nonneg hU0 4) hS_nn, ← Real.rpow_natCast (Utj k t β 0 x) 4,
        ← Real.rpow_mul hU0, ← Real.rpow_natCast (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) 5,
        ← Real.rpow_mul hS_nn, show ((4 : ℕ) : ℝ) * (6 / 5 : ℝ) = 24 / 5 by norm_num,
        show ((5 : ℕ) : ℝ) * (6 / 5 : ℝ) = 6 by norm_num,
        show (6 : ℝ) - 24 / 5 - 6 / 5 = 0 by norm_num, show (6 : ℝ) - 0 - 6 = 0 by norm_num]
      simp only [Real.rpow_zero, one_mul]
    have hb_rot : ∀ x, |V k t β (rot (2 * Real.pi / k) x) ^ 5 -
          ∑ j : Fin k, Utj k t β j (rot (2 * Real.pi / k) x) ^ 5| ^ (6 / 5 : ℝ) =
        |V k t β x ^ 5 - ∑ j : Fin k, Utj k t β j x ^ 5| ^ (6 / 5 : ℝ) := fun x ↦ by
      rw [V_rot_eq (by omega), show ∑ j : Fin k, Utj k t β j (rot (2 * Real.pi / k) x) ^ 5 =
        ∑ j : Fin k, Utj k t β j x ^ 5 by simpa only [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast] using sum_Utj_rpow_rot_eq (k := k) (by omega) t β 5 x]
    have hb_int := integral_le_mul_Omega1_pv_add hk ht hβ htδ (24 / 5) (6 / 5) 0 6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hb_fi hb_rot ((31 * 2) ^ (6 / 5 : ℝ)) hb_pt
    have hr1 : deltaBeta β ^ ((24 / 5 + 6 / 5 : ℝ) / 2) ≤ deltaBeta β ^ (6 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ_lt.le (by norm_num)
    have hr2 : deltaBeta β ^ ((0 + 6 : ℝ) / 2) ≤ deltaBeta β ^ (6 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ_lt.le (by norm_num)
    have hpv3 : ∫ x in Omega1 k t β, U x ^ ((6 : ℝ) - 24 / 5 - 6 / 5) *
        Utj k t β 0 x ^ (24 / 5 : ℝ) * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ (6 / 5 : ℝ) ≤
        2 * Cp3 * deltaBeta β ^ (6 / 5 : ℝ) := by
      have hf2 : f2 (deltaBeta β) k (24 / 5) (6 / 5) = deltaBeta β ^ (6 / 5 : ℝ) := by
        rw [f2_def, ite_eq_right_iff.mpr (by norm_num), ite_eq_right_iff.mpr (by norm_num)]
        congr 1; norm_num
      have h0 := hPV3 hβ htIcc; rw [hf2] at h0
      exact h0.trans
        ((mul_le_mul_of_nonneg_left (add_le_add hr1 le_rfl) hCp3.le).trans_eq (by ring))
    have hpv4 : ∫ x in Omega1 k t β, U x ^ ((6 : ℝ) - 0 - 6) * Utj k t β 0 x ^ (0 : ℝ) *
        (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ (6 : ℝ) ≤
        2 * Cp4 * deltaBeta β ^ (6 / 5 : ℝ) :=
      (hPV4 hβ htIcc).trans ((mul_le_mul_of_nonneg_left (add_le_add hr2
        ((f2_zero_fst_le (by omega) hδ).trans (by simpa only [zero_add] using hr2)))
        hCp4.le).trans_eq (by ring))
    have hint_all : ∫ x, |V k t β x ^ 5 - ∑ j : Fin k, Utj k t β j x ^ 5| ^ (6 / 5 : ℝ) ≤
        ((k : ℝ) * (31 * 2) ^ (6 / 5 : ℝ) * (2 * Cp3 + 2 * Cp4)) * deltaBeta β ^ (6 / 5 : ℝ) :=
      hb_int.trans ((mul_le_mul_of_nonneg_left (add_le_add hpv3 hpv4) (by positivity)).trans_eq
        (by ring))
    have hb_norm := norm_toLp_dual_le_of_integral hm hint_all
    have hChi : 0 < C_hi := by dsimp only [C_hi]; positivity
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le,
      show (6 / 5 : ℝ) * (5 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at hb_norm
    exact hb_norm.trans ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hδ.le h1β)
      hClo.le).trans (by rw [← mul_assoc]; gcongr; linarith [hChi]))

/-- Proposition `\ref{P.error}` (`arXiv:2411.07951`, L846–913): for fixed `k ≥ 2` and `0 < a < b`,
there exists `C > 0` such that `C⁻¹ (‖E₁*‖ + ‖E₂*‖) ≤ ‖E₁‖_{6/5} + ‖E₂‖_{6/5} ≤ C δ_β (1 + |β|)`
for all `β < -√2` and `t ∈ [a, b]`. -/
theorem prop_error (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
      ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
    ∃ C > 0, ∀ {β : ℝ} (hβ : β < -Real.sqrt 2) {t : ℝ} (htIcc : t ∈ Set.Icc a b),
      C⁻¹ * (‖E1Star k t β‖ + ‖E2Star k t β‖) ≤
        ‖(memLp_E1 (ha.trans_le htIcc.1) hβ).toLp (E1 k t β)‖ +
          ‖(memLp_E2 (ha.trans_le htIcc.1) hβ).toLp (E2 k t β)‖ ∧
      ‖(memLp_E1 (ha.trans_le htIcc.1) hβ).toLp (E1 k t β)‖ +
        ‖(memLp_E2 (ha.trans_le htIcc.1) hβ).toLp (E2 k t β)‖ ≤
        C * deltaBeta β * (1 + |β|) := by
  let _ := fact_dual_ee
  have hS := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
  obtain ⟨C₁, _, hE₁⟩ := norm_toLp_beta_U_pow_mul_V_pow_le k hk ha hab 2 3 rfl (Or.inr rfl)
  obtain ⟨C₂a, _, hE₂a⟩ := norm_toLp_beta_U_pow_mul_V_pow_le k hk ha hab 3 2 rfl (Or.inl rfl)
  obtain ⟨C₂b, _, hE₂b⟩ := prop_error_E2b_norm_le k hk ha hab
  let C : ℝ := max (TauCeti.sharpSobolevConst 3 2) (C₁ + C₂a + C₂b)
  refine ⟨C, lt_max_of_lt_left hS, fun {β} hβ {t} htIcc ↦ ⟨?_, ?_⟩⟩
  · have ht := ha.trans_le htIcc.1
    have h1 : ‖E1Star k t β‖ ≤ TauCeti.sharpSobolevConst 3 2 *
        ‖(memLp_E1 (k := k) ht hβ).toLp (E1 k t β)‖ := by
      rw [E1Star_of_pos k ht hβ]; exact norm_rieszInv_le _
    have h2 : ‖E2Star k t β‖ ≤ TauCeti.sharpSobolevConst 3 2 *
        ‖(memLp_E2 (k := k) ht hβ).toLp (E2 k t β)‖ := by
      rw [E2Star_of_pos k ht hβ]; exact norm_rieszInv_le _
    have hSC : TauCeti.sharpSobolevConst 3 2 ≤ C := le_max_left _ _
    have hnn : 0 ≤ ‖(memLp_E1 ht hβ).toLp (E1 k t β)‖ + ‖(memLp_E2 ht hβ).toLp (E2 k t β)‖ :=
      add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [inv_mul_le_iff₀ (lt_max_of_lt_left hS)]
    exact (add_le_add h1 h2).trans ((mul_add _ _ _).symm.trans_le (by gcongr))
  · have ht := ha.trans_le htIcc.1
    have h1 := hE₁ hβ htIcc (memLp_E1 ht hβ)
    change ‖(memLp_E1 ht hβ).toLp (E1 k t β)‖ ≤ C₁ * deltaBeta β * (1 + |β|) at h1
    have h2a_mem : MemLp (fun x ↦ β * U x ^ 3 * V k t β x ^ 2)
        (Sobolev.sobolevDualExp 3) volume :=
      ((memLp_dual_of_five_memLp_six memLp_U memLp_U memLp_U (memLp_V ht hβ)
        (memLp_V ht hβ)).const_mul β).ae_eq (ae_of_all _ fun _ ↦ by ring)
    have h2a := hE₂a hβ htIcc h2a_mem; have h2b := hE₂b hβ htIcc
    have h2_split := norm_toLp_dual_le_add (memLp_E2 ht hβ) (memLp_V_pow_five_sub_sum ht hβ) h2a_mem
      (ae_of_all _ fun x ↦ by rw [E2_def]; exact abs_add_le _ _)
    have hδ := (deltaBeta_pos hβ).le; have hC12 : C₁ + C₂a + C₂b ≤ C := le_max_right _ _
    exact (by linarith : ‖(memLp_E1 ht hβ).toLp (E1 k t β)‖ + ‖(memLp_E2 ht hβ).toLp (E2 k t β)‖ ≤
      (C₁ + C₂a + C₂b) * deltaBeta β * (1 + |β|)).trans (by gcongr)

/-- Corollary of Proposition `\ref{P.error}`: `‖E₁*‖ + ‖E₂*‖ ≤ C δ_β (1 + |β|)` on `[a, b]`. -/
theorem prop_error_star (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Set.Icc a b →
      ‖E1Star k t β‖ + ‖E2Star k t β‖ ≤ C * deltaBeta β * (1 + |β|) := by
  let _ := fact_dual_ee; obtain ⟨C, hC, h⟩ := prop_error k hk ha hab
  refine ⟨C ^ 2, sq_pos_of_pos hC, fun {β} hβ {t} htIcc ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h hβ htIcc
  exact ((inv_mul_le_iff₀ hC).mp h1).trans ((mul_le_mul_of_nonneg_left h2 hC.le).trans_eq (by ring))

end Papers.arxiv_2411_07951
