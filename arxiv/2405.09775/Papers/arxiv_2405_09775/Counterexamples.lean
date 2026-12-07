module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleh Lopushansky, "Some exact constants for
   bilateral approximations in quasi-normed groups", arXiv:2405.09775,
   https://arxiv.org/abs/2405.09775. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09775.Basic
public import Papers.arxiv_2405_09775.LebesgueLorentz
public import Papers.arxiv_2405_09775.ExamplesSpectralProb
public import Papers.arxiv_2405_09775.ExamplesFourierTrig
public import PaperLib.Analysis.Interpolation.ApproxReiteration
public import PaperLib.Analysis.Approximation.Jackson.Basic
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Counterexamples Refuting Source Discrepancies on Genuine Carriers

Genuine-carrier counterexamples refuting each mathematical discrepancy in Oleh Lopushansky's
preprint (`arXiv:2405.09775v2`, `oll2024.tex`):
1. Def `\ref{Bes0}` (`L170`): Bergh–Löfström modulus failure on
   `lebesgueZeroInfCouple ℝ ℝ volume`.
2. Thm `\ref{t2.1}` (`L207, L216, L219, L221, L277, L287, L310, L337`) on
   `(Unit, Measure.dirac ())`.
3. Cor `\ref{c2.2}` (`L426`): reiteration exponent mismatch on `(ℕ, Measure.count)`.
4. McLean `K_2` vs Bergh–Löfström `N_{θ,2}` (`L207` vs `L518/L650`) on `realReflCouple`.
5. Thm `\ref{1}`(a) (`L564` vs `L511/L674`): strict `< t` discrepancy in `\eqref{E0infty}`.
6. Lorentz vs Lebesgue, `\eqref{q2}`, `\eqref{jackson1}`, intro `\eqref{jackson}`
   (`L110, L115, L568, L578, L617, L690, L706`).
7. Ex 3 `\eqref{spectrum}` (`L854, L870`): `2/(π t)` failure on `(0 : ℂ →ₗ.[ℂ] ℂ)`.
8. Ex 1 (`L762`) non-homogeneity on `ExpTypeSpace 1 2` & Ex 2 (`L785, L803`) `deg 1 = 0`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2405_09775

open Filter Function Interpolation Interpolation.GroupCouple MeasureTheory Set TauCeti
open scoped ComplexInnerProductSpace ENNReal Topology

/-! ### (E1) Def `\ref{Bes0}` (`oll2024.tex` L170): printed Bergh–Löfström modulus -/

private lemma real_indicator_eLpInfFun_lt_top {S : Set ℝ} (c : ℝ) :
    eLpInfFun (volume : Measure ℝ) (S.indicator fun _ : ℝ ↦ c) < ∞ := by
  rw [eLpInfFun_def]; refine (essSup_le_of_ae_le (ENNReal.ofReal |c|) (ae_of_all _ fun x ↦
    ENNReal.ofReal_le_ofReal (by by_cases hx : x ∈ S <;> simp [hx, Real.norm_eq_abs]))).trans_lt
    ENNReal.ofReal_lt_top

private lemma approxScaleENorm_real_Ico_quarter {a b c : ℝ} (hab : a < b) :
    let hA := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ
    let C := lebesgueZeroInfCouple ℝ ℝ volume hA
    C.approxScaleENorm 1 (ENNReal.ofReal (1 / 4)) (C.sndToSum (LInfSpace.ofMeasFun
        (measurable_const.indicator (measurableSet_Ico (a := a) (b := b)))
        (real_indicator_eLpInfFun_lt_top (S := Set.Ico a b) c))) =
      ENNReal.ofReal (256 * (b - a) * |c|) := by
  intro hA C; rw [approxScaleENorm_ofMeasFun_eq_eLorentzNorm hA continuous_norm.measurable
      one_pos _ (measurable_const.indicator measurableSet_Ico) _,
    show (fun x : ℝ ↦ ENNReal.ofReal ‖(Set.Ico a b).indicator (fun _ ↦ c) x‖) =
      (Set.Ico a b).indicator fun _ ↦ ENNReal.ofReal |c| from funext fun x ↦ by
        by_cases hx : x ∈ Set.Ico a b <;> simp [hx, Real.norm_eq_abs],
    eLorentzNorm_indicator (Set.Ico a b) (ENNReal.ofReal |c|) (by norm_num) ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top volume, Real.volume_Ico,
    eNorm_eq_self, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num), ENNReal.ofReal_rpow_of_pos (by norm_num),
    ENNReal.ofReal_rpow_of_pos (sub_pos.mpr hab), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]; congr 1; norm_num

private lemma real_indicator_rearr_ge (g : ℝ → ℝ≥0∞) {b c t : ℝ} (hb : 0 < b) (ht : t ∈ Ioo 0 b)
    (hle : ∀ x ∈ Set.Ico 0 b, ENNReal.ofReal c ≤ g x) :
    ENNReal.ofReal c ≤ volume.decreasingRearrangement g t := by
  refine le_of_forall_lt fun d hd ↦ ?_; rw [Measure.lt_decreasingRearrangement_iff]
  calc ENNReal.ofReal t < ENNReal.ofReal b := (ENNReal.ofReal_lt_ofReal_iff hb).mpr ht.2
    _ = volume (Set.Ico (0 : ℝ) b) := by simp
    _ ≤ volume {x : ℝ | d < g x} := measure_mono fun x hx ↦ hd.trans_le (hle x hx)

/-- At `K₀ = K₁ = 1, s = 1, q = 1/2`, the printed Bergh–Löfström modulus (`oll2024.tex` L170)
evaluates to `4`. -/
theorem printedBerghLofstromKappa_value_discrepancy :
    printedBerghLofstromKappa 1 1 1 (1 / 2 : ℝ≥0∞) = 4 := by
  rw [printedBerghLofstromKappa_apply, show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num]; norm_num

/-- Genuine counterexample on `lebesgueZeroInfCouple ℝ ℝ volume` at `s = 1, θ = 1/2, q = 1/2,
τ = 1/4` refuting `oll2024.tex` L170: `x₁ = 1_{[0,1)}` and `x₂ = 2^{-8} 1_{[1,257)}` have
`‖x₁‖ = 256`, `‖x₂‖ = 256`, and `4 * (‖x₁‖ + ‖x₂‖) = 2048 < 2401 < ‖x₁ + x₂‖`. -/
theorem berghLofstromKappa_counterexample :
    let C := lebesgueZeroInfCouple ℝ ℝ volume
      (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)
    let τ : ℝ≥0∞ := ENNReal.ofReal (1 / 4)
    ∃ x₁ x₂ : C.ApproxScaleSpace 1 τ,
      ‖x₁‖ = 256 ∧ ‖x₂‖ = 256 ∧ (2401 : ℝ) < ‖x₁ + x₂‖ ∧
      printedBerghLofstromKappa 1 1 1 (1 / 2 : ℝ≥0∞) * (‖x₁‖ + ‖x₂‖) < ‖x₁ + x₂‖ ∧
      ¬ NormedSpace.IsQuasiNormedGroup (C.ApproxScaleSpace 1 τ)
          (printedBerghLofstromKappa 1 1 1 (1 / 2 : ℝ≥0∞)) := by
  intro C τ; have hA := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ
  let f₁ : ℝ → ℝ := Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
  let f₂ : ℝ → ℝ := Set.indicator (Set.Ico (1 : ℝ) 257) (fun _ ↦ ((2 : ℝ) ^ (-8 : ℤ)))
  have hf₁m : Measurable f₁ := measurable_const.indicator measurableSet_Ico
  have hf₂m : Measurable f₂ := measurable_const.indicator measurableSet_Ico
  have hτ0 : τ ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hE₁ : C.approxScaleENorm 1 τ (C.sndToSum (LInfSpace.ofMeasFun hf₁m
      (real_indicator_eLpInfFun_lt_top 1))) = ENNReal.ofReal 256 := by
    convert approxScaleENorm_real_Ico_quarter (c := 1) one_pos; norm_num
  have hE₂ : C.approxScaleENorm 1 τ (C.sndToSum (LInfSpace.ofMeasFun hf₂m
      (real_indicator_eLpInfFun_lt_top _))) = ENNReal.ofReal 256 := by
    convert approxScaleENorm_real_Ico_quarter (c := (2 : ℝ) ^ (-8 : ℤ))
      (by norm_num : (1 : ℝ) < 257); norm_num
  let x₁ : C.ApproxScaleSpace 1 τ := ⟨C.sndToSum (LInfSpace.ofMeasFun hf₁m _),
    by rw [C.mem_approxScaleSubgroup_iff, hE₁]; exact ENNReal.ofReal_lt_top⟩
  let x₂ : C.ApproxScaleSpace 1 τ := ⟨C.sndToSum (LInfSpace.ofMeasFun hf₂m _),
    by rw [C.mem_approxScaleSubgroup_iff, hE₂]; exact ENNReal.ofReal_lt_top⟩
  have hx₁ : ‖x₁‖ = 256 := by
    rw [ApproxScaleSpace.norm_def]; dsimp only [x₁]; rw [hE₁, ENNReal.toReal_ofReal (by norm_num)]
  have hx₂ : ‖x₂‖ = 256 := by
    rw [ApproxScaleSpace.norm_def]; dsimp only [x₂]; rw [hE₂, ENNReal.toReal_ofReal (by norm_num)]
  have hf₁₂Inf : eLpInfFun volume (f₁ + f₂) < ∞ := (eLpInfFun_add_le hA volume _ _).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
      ⟨real_indicator_eLpInfFun_lt_top 1, real_indicator_eLpInfFun_lt_top _⟩))
  have hsum_eq : (x₁ + x₂).toSum = C.sndToSum (LInfSpace.ofMeasFun (hf₁m.add hf₂m) hf₁₂Inf) :=
    (map_add C.sndToSum _ _).symm.trans (congrArg C.sndToSum
      (LInfSpace.ext (by simp [LInfSpace.toAEMeasFun_add, AEMeasFun.mk_add])))
  set g := fun x : ℝ ↦ ENNReal.ofReal ‖(f₁ + f₂) x‖
  have hrearr₁ : ∀ t ∈ Ioo (0 : ℝ) 1, 1 ≤ volume.decreasingRearrangement g t := fun t ht ↦ by
    simpa only [ENNReal.ofReal_one] using real_indicator_rearr_ge g (c := 1) one_pos ht
      fun x hx ↦ by
        have hx2 : x ∉ Set.Ico (1 : ℝ) 257 := fun h ↦ by linarith [hx.2, h.1]
        simp [g, f₁, f₂, indicator_of_mem hx, indicator_of_notMem hx2]
  have hrearr₂ : ∀ t ∈ Ioo (0 : ℝ) 257, ENNReal.ofReal (256⁻¹ : ℝ) ≤
      volume.decreasingRearrangement g t := fun t ht ↦ real_indicator_rearr_ge g (c := 256⁻¹)
    (by norm_num) ht fun x hx ↦ ENNReal.ofReal_le_ofReal <| by
      by_cases hx1 : x ∈ Set.Ico (0 : ℝ) 1
      · have hx2 : x ∉ Set.Ico (1 : ℝ) 257 := fun h ↦ by linarith [hx1.2, h.1]
        simp [f₁, f₂, indicator_of_mem hx1, indicator_of_notMem hx2]; norm_num
      · have hx2 : x ∈ Set.Ico (1 : ℝ) 257 := ⟨not_lt.mp fun h ↦ hx1 ⟨hx.1, h⟩, hx.2⟩
        simp [f₁, f₂, indicator_of_notMem hx1, indicator_of_mem hx2]; norm_num
  let k₁ : ℝ → ℝ≥0∞ :=
    (Ioo (0 : ℝ) 1).indicator fun t ↦ ENNReal.ofReal (3 / 4) * ENNReal.ofReal (t ^ (-(3 / 4 : ℝ)))
  let k₂ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (1 / 4) * ENNReal.ofReal (t ^ (-(3 / 4 : ℝ)))
  have hmpow : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(3 / 4 : ℝ))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  have hk₁_int : ∫⁻ t in Ioo (0 : ℝ) 257, k₁ t = ENNReal.ofReal 3 := by
    rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioo_right
      (by norm_num)), lintegral_const_mul (f := fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(3 / 4 : ℝ))))
      _ hmpow, TauCeti.lintegral_ofReal_rpow_Ioo (by norm_num) zero_le_one,
      ← ENNReal.ofReal_mul (by norm_num)]; congr 1; norm_num
  have hk₂_int : ENNReal.ofReal 4 < ∫⁻ t in Ioo (0 : ℝ) 257, k₂ t := by
    rw [lintegral_const_mul (f := fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(3 / 4 : ℝ)))) _ hmpow,
      TauCeti.lintegral_ofReal_rpow_Ioo (by norm_num) (by norm_num : (0 : ℝ) ≤ 257),
      ← ENNReal.ofReal_mul (by norm_num)]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    have h4 : (4 : ℝ) < (257 : ℝ) ^ (1 / 4 : ℝ) := (Real.rpow_lt_rpow_iff (by norm_num)
      (by positivity) zero_lt_four).mp (by rw [← Real.rpow_mul (by norm_num)]; norm_num)
    linarith [show (1 / 4 : ℝ) * ((257 : ℝ) ^ (-(3 / 4 : ℝ) + 1) / (-(3 / 4 : ℝ) + 1)) =
      (257 : ℝ) ^ (1 / 4 : ℝ) by ring_nf]
  set F : ℝ → ℝ≥0∞ := fun t ↦ (ENNReal.ofReal t ^ ((ENNReal.ofReal (1 : ℝ)⁻¹ : ℝ≥0∞)⁻¹).toReal *
    volume.decreasingRearrangement g t) ^ τ.toReal * (ENNReal.ofReal t)⁻¹
  have hlow : ∀ t ∈ Ioo (0 : ℝ) 257, k₁ t + k₂ t ≤ F t := fun t ht ↦ by
    have ht' := mem_Ioo.mp ht; dsimp [F]
    rw [show ((ENNReal.ofReal (1 : ℝ)⁻¹ : ℝ≥0∞)⁻¹).toReal = 1 by simp, ENNReal.rpow_one,
      show τ.toReal = 1 / 4 from ENNReal.toReal_ofReal (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_pos ht'.1,
      ← ENNReal.ofReal_inv_of_pos ht'.1, mul_right_comm,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ht'.1.le _), show t ^ (1 / 4 : ℝ) * t⁻¹ =
        t ^ (-(3 / 4 : ℝ)) by rw [← Real.rpow_neg_one, ← Real.rpow_add ht'.1]; congr 1; norm_num]
    by_cases ht1 : t < 1
    · rw [show k₁ t + k₂ t = ENNReal.ofReal (t ^ (-(3 / 4 : ℝ))) by
        dsimp [k₁, k₂]; rw [indicator_of_mem (mem_Ioo.mpr ⟨ht'.1, ht1⟩), ← add_mul,
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num]
      simpa using mul_le_mul_of_nonneg_left
        (ENNReal.rpow_le_rpow (hrearr₁ t ⟨ht'.1, ht1⟩) (by norm_num)) zero_le
    · rw [show k₁ t + k₂ t = ENNReal.ofReal (t ^ (-(3 / 4 : ℝ))) *
          ENNReal.ofReal (256⁻¹ : ℝ) ^ (1 / 4 : ℝ) by
        dsimp [k₁, k₂]; rw [indicator_of_notMem fun h ↦ ht1 (mem_Ioo.mp h).2, zero_add, mul_comm,
          ENNReal.ofReal_rpow_of_pos (by norm_num), show (256⁻¹ : ℝ) = (1 / 4 : ℝ) ^ (4 : ℕ) by
            norm_num, ← Real.rpow_natCast (1 / 4 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num]
      gcongr; exact hrearr₂ t ht
  have hJ_gt : ENNReal.ofReal 7 < ∫⁻ t in Ioi (0 : ℝ), F t := calc
    ENNReal.ofReal 7 = ENNReal.ofReal 3 + ENNReal.ofReal 4 := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    _ < (∫⁻ t in Ioo (0 : ℝ) 257, k₁ t) + ∫⁻ t in Ioo (0 : ℝ) 257, k₂ t := by
          rw [hk₁_int]; exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hk₂_int
    _ = ∫⁻ t in Ioo (0 : ℝ) 257, (k₁ t + k₂ t) :=
          (lintegral_add_left ((measurable_const.mul hmpow).indicator measurableSet_Ioo) _).symm
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) 257, F t :=
          lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo hlow)
    _ ≤ _ := lintegral_mono_set fun _ ht ↦ ht.1
  have h2401 : (2401 : ℝ) < ‖x₁ + x₂‖ := by
    have hpow := (ENNReal.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) < 4)).mpr hJ_gt
    have hEq : eLorentzNorm g (ENNReal.ofReal 1⁻¹) τ volume =
        (∫⁻ t in Ioi (0 : ℝ), F t) ^ (4 : ℝ) := by
      rw [eLorentzNorm_eq_lintegral_rpow g (by norm_num) hτ0 ENNReal.ofReal_ne_top volume,
        show (τ⁻¹).toReal = 4 by
          rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)]; norm_num]
      simp only [eNorm_eq_self, F]
    rw [ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 7), show (7 : ℝ) ^ (4 : ℝ) = 2401 by
        norm_num, ← hEq, ← approxScaleENorm_ofMeasFun_eq_eLorentzNorm hA
        continuous_norm.measurable one_pos τ (hf₁m.add hf₂m) hf₁₂Inf, ← hsum_eq,
      ← ApproxScaleSpace.ofReal_norm] at hpow
    exact lt_of_not_ge fun hle ↦ hpow.not_ge (ENNReal.ofReal_le_ofReal hle)
  have hfail : printedBerghLofstromKappa 1 1 1 (1 / 2 : ℝ≥0∞) * (‖x₁‖ + ‖x₂‖) < ‖x₁ + x₂‖ := by
    rw [printedBerghLofstromKappa_value_discrepancy, hx₁, hx₂]; linarith
  exact ⟨x₁, x₂, hx₁, hx₂, h2401, hfail, fun hQ ↦ hfail.not_ge (hQ.norm_add_le x₁ x₂)⟩

/-! ### (E2) Theorem `\ref{t2.1}` (`oll2024.tex` L207, L216, L219, L221, L277, L337) -/

/-- The Dirac-point couple `(L⁰(Unit, δ), L^∞(Unit, δ))` over `ℝ`. -/
abbrev unitDiracCouple :=
  lebesgueZeroInfCouple Unit ℝ (Measure.dirac ())
    (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)

private lemma unitOne_eLpInfFun_lt_top :
    eLpInfFun (Measure.dirac ()) (fun _ : Unit ↦ (1 : ℝ)) < ∞ := by
  rw [eLpInfFun_def, essSup_const _ Measure.dirac_ne_zero]; exact ENNReal.ofReal_lt_top

/-- The constant-`1` intersection element in `unitDiracCouple.InterType`. -/
def unitDiracOne : unitDiracCouple.InterType :=
  lebesgueZeroInfInter (Measure.dirac ())
    (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ) (f := fun _ : Unit ↦ (1 : ℝ))
    measurable_const (by simp [eLpZeroFun_def]) unitOne_eLpInfFun_lt_top

theorem unitDiracOne_def :
    unitDiracOne = lebesgueZeroInfInter (Measure.dirac ())
      (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ) (f := fun _ : Unit ↦ (1 : ℝ))
      measurable_const (by simp [eLpZeroFun_def])
      (by
        rw [eLpInfFun_def, essSup_const _ Measure.dirac_ne_zero]
        exact ENNReal.ofReal_lt_top) := by rfl

private lemma unitOneInter_fst_norm : ‖unitDiracCouple.interFst unitDiracOne‖ = 1 := by
  rw [unitDiracOne_def, lebesgueZeroInfInter_fst]
  simp [L0Space.norm_def, eLpZeroFun_def]

private lemma unitOneInter_snd_norm : ‖unitDiracCouple.interSnd unitDiracOne‖ = 1 := by
  rw [unitDiracOne_def, lebesgueZeroInfInter_snd]
  simp [LInfSpace.norm_def, eLpInfFun_def, essSup_const _ Measure.dirac_ne_zero]

private lemma unit_l0_norm_eq_zero_or_one (a₀ : L0Space Unit ℝ (Measure.dirac ())) :
    a₀ = 0 ∨ ‖a₀‖ = 1 := by
  by_cases h0 : a₀ = 0; · exact Or.inl h0
  right; have hne : {x : Unit | a₀.toAEMeasFun.rep x ≠ 0}.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    exact h0 (L0Space.ext ((eLpZero_eq_zero_iff (Measure.dirac ()) _).mp
      (by rw [eLpZero_rep, eLpZeroFun_def, h, measure_empty])))
  rw [L0Space.norm_def, eLpZero_rep, eLpZeroFun_def, show {x : Unit | a₀.toAEMeasFun.rep x ≠ 0} =
    Set.univ from Set.eq_univ_iff_forall.mpr fun ⟨⟩ ↦ hne.some_mem]; simp

private lemma unitOneInter_snd_eq_of_lt_one {a₀ : L0Space Unit ℝ (Measure.dirac ())}
    {a₁ : LInfSpace Unit ℝ (Measure.dirac ())
      (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)}
    (h : unitDiracCouple.fstToSum a₀ + unitDiracCouple.sndToSum a₁ =
      unitDiracCouple.interToSum unitDiracOne)
    (ha₀ : ‖a₀‖ < 1) : a₁ = unitDiracCouple.interSnd unitDiracOne := by
  rcases unit_l0_norm_eq_zero_or_one a₀ with rfl | h1
  · exact unitDiracCouple.sndToSum_injective
      (by simpa [unitDiracCouple.interToSum_eq_sndToSum] using h)
  · linarith

private lemma unitOneInter_eFunctional {t : ℝ} (ht : 0 ≤ t) :
    unitDiracCouple.eFunctional t (unitDiracCouple.interToSum unitDiracOne) =
      if t < 1 then 1 else 0 := by
  split_ifs with hlt
  · refine le_antisymm ((unitDiracCouple.eFunctional_interToSum_le ht unitDiracOne).trans_eq
      (by rw [unitOneInter_snd_norm, ENNReal.ofReal_one])) ?_
    rw [unitDiracCouple.eFunctional_def]; refine le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hd ↦
      le_iInf fun ha₀ ↦ ?_
    rw [unitOneInter_snd_eq_of_lt_one hd (lt_of_le_of_lt ha₀ hlt), unitOneInter_snd_norm,
      ENNReal.ofReal_one]
  · exact unitDiracCouple.eFunctional_interToSum_eq_zero unitDiracOne
      (by rw [unitOneInter_fst_norm]; exact not_lt.mp hlt)

private lemma unitOneInter_eFunctionalStrict {t : ℝ} (ht : 0 < t) :
    unitDiracCouple.eFunctionalStrict t (unitDiracCouple.interToSum unitDiracOne) =
      if t ≤ 1 then 1 else 0 := by
  split_ifs with hle
  · refine le_antisymm ((unitDiracCouple.eFunctionalStrict_le_of_decomp (a₀ := 0)
        (a₁ := unitDiracCouple.interSnd unitDiracOne)
        (by rw [unitDiracCouple.interToSum_eq_sndToSum, map_zero, zero_add])
        (by simpa [L0Space.norm_def] using ht)).trans_eq
        (by rw [unitOneInter_snd_norm, ENNReal.ofReal_one])) ?_
    rw [unitDiracCouple.eFunctionalStrict_def]; refine le_iInf fun a₀ ↦ le_iInf fun a₁ ↦
      le_iInf fun hd ↦ le_iInf fun ha₀ ↦ ?_
    rw [unitOneInter_snd_eq_of_lt_one hd (ha₀.trans_le hle), unitOneInter_snd_norm,
      ENNReal.ofReal_one]
  · rw [← nonpos_iff_eq_zero]; refine (unitDiracCouple.eFunctionalStrict_le_of_decomp
      (a₀ := unitDiracCouple.interFst unitDiracOne) (a₁ := 0) (by simp)
      (by rw [unitOneInter_fst_norm]; exact not_le.mp hle)).trans_eq ?_
    simp [LInfSpace.norm_def, eLpInf_zero (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)]

private lemma unitOneInter_approxScaleENorm {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0) :
    unitDiracCouple.approxScaleENorm s τ (unitDiracCouple.interToSum unitDiracOne) =
      ENNReal.ofReal (sharpBernsteinConst s τ) := by
  have hA := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ
  rw [unitDiracCouple.interToSum_eq_sndToSum, unitDiracOne_def, lebesgueZeroInfInter_snd,
    approxScaleENorm_ofMeasFun_eq_eLorentzNorm hA continuous_norm.measurable hs τ,
    show (fun _ : Unit ↦ ENNReal.ofReal ‖(1 : ℝ)‖) =
      Set.univ.indicator fun _ : Unit ↦ (1 : ℝ≥0∞) by ext; simp]
  rcases eq_or_ne τ ∞ with rfl | hτtop
  · rw [eLorentzNorm_indicator_top_right Set.univ (1 : ℝ≥0∞) (ENNReal.ofReal_pos.mpr
      (inv_pos.mpr hs)).ne' ENNReal.ofReal_ne_top (Measure.dirac ())]
    simp [sharpBernsteinConst_apply]
  · have hp : 0 < τ.toReal := ENNReal.toReal_pos hτ hτtop
    rw [eLorentzNorm_indicator Set.univ (1 : ℝ≥0∞) (ENNReal.ofReal_pos.mpr (inv_pos.mpr hs)).ne'
      ENNReal.ofReal_ne_top hτ hτtop (Measure.dirac ()),
      Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, ENNReal.one_rpow, mul_one,
      eNorm_eq_self, ENNReal.toReal_ofReal (inv_pos.mpr hs).le, ENNReal.toReal_inv,
      ENNReal.ofReal_rpow_of_pos (div_pos (inv_pos.mpr hs) hp),
      sharpBernsteinConst_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hτtop]
    congr 1; rw [Real.rpow_neg (mul_pos hp hs).le, ← Real.inv_rpow (mul_pos hp hs).le]
    congr 1; field_simp [hs.ne', hp.ne']

/-- Membership of `unitDiracOne` in `unitDiracCouple.approxScaleSubgroup s τ` for `s > 0`,
`τ ≠ 0`. -/
theorem unitDiracOne_mem_approxScale {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0) :
    unitDiracCouple.interToSum unitDiracOne ∈ unitDiracCouple.approxScaleSubgroup s τ := by
  rw [unitDiracCouple.mem_approxScaleSubgroup_iff, unitOneInter_approxScaleENorm hs hτ]
  exact ENNReal.ofReal_lt_top

/-- Exact functionals on `unitDiracCouple` at `unitDiracOne`. -/
theorem unitDirac_exact_values_counterexample {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0) :
    (∀ t : ℝ, 0 ≤ t → unitDiracCouple.eFunctional t (unitDiracCouple.interToSum unitDiracOne) =
      if t < 1 then 1 else 0) ∧
    (∀ t : ℝ, 0 < t →
      unitDiracCouple.eFunctionalStrict t (unitDiracCouple.interToSum unitDiracOne) =
        if t ≤ 1 then 1 else 0) ∧
    unitDiracCouple.approxScaleENorm s τ (unitDiracCouple.interToSum unitDiracOne) =
      ENNReal.ofReal (sharpBernsteinConst s τ) ∧
    ‖unitDiracCouple.interFst unitDiracOne‖ = 1 ∧
    ‖unitDiracCouple.interSnd unitDiracOne‖ = 1 :=
  ⟨fun _ ht ↦ unitOneInter_eFunctional ht, fun _ ht ↦ unitOneInter_eFunctionalStrict ht,
    unitOneInter_approxScaleENorm hs hτ, unitOneInter_fst_norm, unitOneInter_snd_norm⟩

/-- For **every** `s > 0` and `0 < τ < ∞` with `1 < τ.toReal * (s + 1)` (`1 < q < ∞`),
printed `\eqref{jackson}` (`oll2024.tex` L221) and left-hand `\eqref{bernstein}` (`L216`) fail on
`unitDiracCouple` at `unitDiracOne` and `t = 1`. -/
theorem printedJackson_gt_one_q_counterexample {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ0 : τ ≠ 0)
    (hτtop : τ ≠ ∞) (hq : 1 < τ.toReal * (s + 1)) :
    let x : unitDiracCouple.ApproxScaleSpace s τ :=
      ⟨unitDiracCouple.interToSum unitDiracOne, unitDiracOne_mem_approxScale hs hτ0⟩
    printedCConst s τ * ‖x‖ <
      (1 : ℝ) ^ s *
        (unitDiracCouple.eFunctionalStrict 1 (unitDiracCouple.interToSum unitDiracOne)).toReal := by
  intro x
  rw [ApproxScaleSpace.norm_def, unitOneInter_approxScaleENorm hs hτ0,
    ENNReal.toReal_ofReal (sharpBernsteinConst_pos hs hτ0).le,
    unitOneInter_eFunctionalStrict one_pos, ite_eq_left_iff.mpr (by norm_num),
    Real.one_rpow, ENNReal.toReal_one, mul_one]
  exact (printedCConst_mul_sharpBernsteinConst_lt_one_iff hs hτ0 hτtop).mpr hq

/-- At `s = 1, τ = 1, t = 1/2`, both `eFunctional` and `eFunctionalStrict` refute printed
`\eqref{jackson}` (`oll2024.tex` L221) and left-hand `\eqref{bernstein}` (`L216`):
`1/4 < 1/2`. -/
theorem printedJackson_s_one_tau_one_counterexample :
    let x : unitDiracCouple.ApproxScaleSpace 1 1 :=
      ⟨unitDiracCouple.interToSum unitDiracOne, unitDiracOne_mem_approxScale one_pos one_ne_zero⟩
    printedCConst 1 1 * ‖x‖ = 1 / 4 ∧
    (1 / 2 : ℝ) ^ (1 : ℝ) *
        (unitDiracCouple.eFunctional (1 / 2) (unitDiracCouple.interToSum unitDiracOne)).toReal =
      1 / 2 ∧
    printedCConst 1 1 * ‖x‖ <
      (1 / 2 : ℝ) ^ (1 : ℝ) *
        (unitDiracCouple.eFunctional (1 / 2) (unitDiracCouple.interToSum unitDiracOne)).toReal ∧
    printedCConst 1 1 * ‖x‖ <
      (1 / 2 : ℝ) ^ (1 : ℝ) *
        (unitDiracCouple.eFunctionalStrict (1 / 2)
          (unitDiracCouple.interToSum unitDiracOne)).toReal := by
  intro x
  rw [show ‖x‖ = 1 by rw [ApproxScaleSpace.norm_def,
      unitOneInter_approxScaleENorm one_pos one_ne_zero, sharpBernsteinConst_apply]; simp,
    show printedCConst 1 1 = 1 / 4 by rw [printedCConst_apply]; simp; norm_num,
    show unitDiracCouple.eFunctional (1 / 2) (unitDiracCouple.interToSum unitDiracOne) = 1 by
      rw [unitOneInter_eFunctional (by norm_num)]; norm_num,
    show unitDiracCouple.eFunctionalStrict (1 / 2)
        (unitDiracCouple.interToSum unitDiracOne) = 1 by
      rw [unitOneInter_eFunctionalStrict (by norm_num)]; norm_num]; norm_num

/-- At `s = 1, τ = 1/4` (`q = 1/2`), printed right-hand `\eqref{bernstein}` (`oll2024.tex` L216)
fails on `unitDiracCouple` at `unitDiracOne`:
`√2 * (‖x₀‖^1 * ‖x₁‖) = √2 < 256 = c_{1,1/4} * ‖x‖`. -/
theorem printedBernstein_small_q_counterexample :
    let τ : ℝ≥0∞ := ENNReal.ofReal (1 / 4)
    let x : unitDiracCouple.ApproxScaleSpace 1 τ :=
      ⟨unitDiracCouple.interToSum unitDiracOne,
        unitDiracOne_mem_approxScale one_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'⟩
    Real.sqrt 2 *
        (‖unitDiracCouple.interFst unitDiracOne‖ ^ (1 : ℝ) *
          ‖unitDiracCouple.interSnd unitDiracOne‖) <
      printedCConst 1 τ * ‖x‖ := by
  intro τ x; have hτ0 : τ ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  rw [unitOneInter_fst_norm, unitOneInter_snd_norm, Real.one_rpow, mul_one, mul_one,
    ApproxScaleSpace.norm_def, unitOneInter_approxScaleENorm one_pos hτ0,
    ENNReal.toReal_ofReal (sharpBernsteinConst_pos one_pos hτ0).le]
  exact sqrt_two_lt_printedCConst_mul_sharpBernsteinConst_witness

/-- Failure of `\eqref{crucial1}` (`oll2024.tex` L207) at `θ = 1/2, q = 2` (`s = 1, τ = 1`):
`N_{1/2, 2}^{1/2} (1/2 · 2²)^{-1} = 2^{-5/4} ≠ 1/4 = c_{1,1}`. -/
theorem printedCrucial1_discrepancy :
    printedNormFactorBL (1 / 2) 2 ^ (2 : ℝ)⁻¹ *
        ((1 / 2 : ℝ) * 2 ^ 2) ^ (-((1 / 2 : ℝ) * 2)⁻¹) ≠ printedCConst 1 1 := by
  rw [show printedCConst 1 1 = 1 / 4 by rw [printedCConst_apply]; simp; norm_num,
    show printedNormFactorBL (1 / 2) 2 = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) by
      rw [printedNormFactorBL_apply]; simp; norm_num, ← Real.rpow_mul (by norm_num),
    show ((1 / 2 : ℝ) * 2 ^ 2) ^ (-((1 / 2 : ℝ) * 2)⁻¹) = (1 / 2 : ℝ) ^ (1 : ℝ) by norm_num,
    ← Real.rpow_add (by norm_num), show (1 / 2 : ℝ) * 2⁻¹ + 1 = 5 / 4 by norm_num]
  exact ((Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num) :
    (1 / 2 : ℝ) ^ (2 : ℝ) < (1 / 2 : ℝ) ^ (5 / 4 : ℝ)).trans_eq' (by norm_num)).ne'

/-- Failure of the Tonelli coefficient `1 / (θ q²)` (`oll2024.tex` L277/L287/L310) on
`unitDiracCouple` at `θ = 1/2, q = 2` (`s = 1, τ = 1`):
`kInfMethodENorm (1/2) 2 1 ^ 2 = 2` whereas `(1/2 · 2²)⁻¹ * ‖1‖_{ℬ_1^1}^1 = 1/2`. -/
theorem tonelliFactor_discrepancy :
    unitDiracCouple.kInfMethodENorm (1 / 2) 2 (unitDiracCouple.interToSum unitDiracOne) ^ (2 : ℝ) =
      2 ∧
    ENNReal.ofReal (((1 / 2 : ℝ) * 2 ^ 2)⁻¹) *
        unitDiracCouple.approxScaleENorm 1 1 (unitDiracCouple.interToSum unitDiracOne) ^ (1 : ℝ) =
      ENNReal.ofReal (1 / 2) ∧
    unitDiracCouple.kInfMethodENorm (1 / 2) 2 (unitDiracCouple.interToSum unitDiracOne) ^ (2 : ℝ) ≠
      ENNReal.ofReal (((1 / 2 : ℝ) * 2 ^ 2)⁻¹) *
        unitDiracCouple.approxScaleENorm 1 1 (unitDiracCouple.interToSum unitDiracOne) ^
          (1 : ℝ) := by
  have hk : ∀ {v : ℝ}, 0 < v →
      unitDiracCouple.kInfFunctional v (unitDiracCouple.interToSum unitDiracOne) =
        ENNReal.ofReal (min 1 v) := by
    intro v hv; refine le_antisymm ?_ ?_
    · rw [ENNReal.ofReal_min]; refine le_min ?_ ?_
      · rw [unitDiracCouple.interToSum_apply]
        exact (unitDiracCouple.kInfFunctional_fstToSum_le v _).trans_eq
          (by rw [unitOneInter_fst_norm])
      · rw [unitDiracCouple.interToSum_eq_sndToSum]
        exact (unitDiracCouple.kInfFunctional_sndToSum_le hv.le _).trans_eq <| by
          rw [unitOneInter_snd_norm, mul_one]
    · rw [unitDiracCouple.kInfFunctional_def]
      refine le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hs ↦ ?_
      rcases unit_l0_norm_eq_zero_or_one a₀ with rfl | h1
      · have hsnd : unitDiracCouple.sndToSum a₁ =
            unitDiracCouple.sndToSum (unitDiracCouple.interSnd unitDiracOne) := by
          simpa [unitDiracCouple.interToSum_eq_sndToSum] using hs
        rw [unitDiracCouple.sndToSum_injective hsnd, unitOneInter_snd_norm, ENNReal.ofReal_one,
          mul_one]
        exact (ENNReal.ofReal_le_ofReal (min_le_right 1 v)).trans (le_max_right _ _)
      · rw [h1]; exact (ENNReal.ofReal_le_ofReal (min_le_left 1 v)).trans (le_max_left _ _)
  have hLHS : unitDiracCouple.kInfMethodENorm (1 / 2) 2
      (unitDiracCouple.interToSum unitDiracOne) ^ (2 : ℝ) = 2 := by
    rw [unitDiracCouple.kInfMethodENorm_def]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one]
    have hae : ∀ᵐ t ∂TauCeti.multHaar, (ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) *
        unitDiracCouple.kInfFunctional t (unitDiracCouple.interToSum unitDiracOne)) ^ (2 : ℝ) =
        (ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) * min 1 (t / 1))) ^ (2 : ℝ) := by
      filter_upwards [TauCeti.ae_pos_multHaar] with t ht
      rw [hk ht, div_one, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
    rw [lintegral_congr_ae hae, lintegral_rpow_neg_theta_min_one_div (by norm_num) (by norm_num)
      (by norm_num) one_pos]; norm_num
  have hRHS : ENNReal.ofReal (((1 / 2 : ℝ) * 2 ^ 2)⁻¹) *
        unitDiracCouple.approxScaleENorm 1 1 (unitDiracCouple.interToSum unitDiracOne) ^ (1 : ℝ) =
      ENNReal.ofReal (1 / 2) := by
    rw [unitOneInter_approxScaleENorm one_pos one_ne_zero, sharpBernsteinConst_apply,
      show ((1 / 2 : ℝ) * 2 ^ 2)⁻¹ = 1 / 2 by norm_num]; simp
  refine ⟨hLHS, hRHS, fun heq ↦ ?_⟩; rw [hLHS, hRHS] at heq
  have h2 := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by norm_num)] at h2; norm_num at h2

/-- Failure of `\eqref{inq0002}` (`oll2024.tex` L337) at `θ = 1/4, q = 1/2` (`s = 3, τ = 1/8`):
`‖x₁‖_{ℬ_{1/8}^3}^{1/4} = 64/9 > 4/9 = ((1/2) / (1 - 1/4))^{(1/2)⁻¹}`. -/
theorem printedInq0002_counterexample :
    let τ : ℝ≥0∞ := ENNReal.ofReal (1 / 8)
    let x : unitDiracCouple.ApproxScaleSpace 3 τ :=
      ⟨unitDiracCouple.interToSum unitDiracOne,
        unitDiracOne_mem_approxScale (by norm_num) (ENNReal.ofReal_pos.mpr (by norm_num)).ne'⟩
    ‖x‖ ^ (1 / 4 : ℝ) = 64 / 9 ∧
    ((1 / 2 : ℝ) / (1 - 1 / 4 : ℝ)) ^ (1 / 2 : ℝ)⁻¹ *
        ‖unitDiracCouple.interFst unitDiracOne‖ ^ (1 - 1 / 4 : ℝ) *
        ‖unitDiracCouple.interSnd unitDiracOne‖ ^ (1 / 4 : ℝ) = 4 / 9 ∧
    ((1 / 2 : ℝ) / (1 - 1 / 4 : ℝ)) ^ (1 / 2 : ℝ)⁻¹ *
        ‖unitDiracCouple.interFst unitDiracOne‖ ^ (1 - 1 / 4 : ℝ) *
        ‖unitDiracCouple.interSnd unitDiracOne‖ ^ (1 / 4 : ℝ) <
      ‖x‖ ^ (1 / 4 : ℝ) := by
  intro τ x; have hτ0 : τ ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hLHS : ‖x‖ ^ (1 / 4 : ℝ) = 64 / 9 := by
    rw [show ‖x‖ = (8 / 3 : ℝ) ^ (8 : ℝ) by
        rw [ApproxScaleSpace.norm_def, unitOneInter_approxScaleENorm (by norm_num) hτ0,
          ENNReal.toReal_ofReal (sharpBernsteinConst_pos (by norm_num) hτ0).le,
          sharpBernsteinConst_apply, ite_eq_right_iff.mpr fun h ↦ absurd h ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by norm_num), Real.rpow_neg (by norm_num),
          ← Real.inv_rpow (by norm_num)]; norm_num,
      ← Real.rpow_mul (by norm_num)]; norm_num [← Real.rpow_natCast]
  have hRHS : ((1 / 2 : ℝ) / (1 - 1 / 4 : ℝ)) ^ (1 / 2 : ℝ)⁻¹ *
      ‖unitDiracCouple.interFst unitDiracOne‖ ^ (1 - 1 / 4 : ℝ) *
      ‖unitDiracCouple.interSnd unitDiracOne‖ ^ (1 / 4 : ℝ) = 4 / 9 := by
    rw [unitOneInter_fst_norm, unitOneInter_snd_norm, Real.one_rpow, Real.one_rpow]; norm_num
  exact ⟨hLHS, hRHS, by linarith⟩

/-! ### (E3) Corollary `\ref{c2.2}` (`oll2024.tex` L426) reiteration exponent mismatch -/

private lemma nat_rpow_tendsto_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ α) atTop atTop :=
  (tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma count_nat_rpow_gt {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ENNReal.ofReal ((m : ℝ) + 1) ≤ Measure.count {n : ℕ |
      ENNReal.ofReal (((m : ℝ) + 2) ^ (-α)) < ENNReal.ofReal ‖((n : ℝ) + 1) ^ (-α)‖} := by
  refine le_trans (by rw [← ENNReal.ofReal_natCast]; push_cast; rfl) (le_trans
    (by rw [Measure.count_apply_finset, Finset.card_range] :
      ((m + 1 : ℕ) : ℝ≥0∞) ≤ Measure.count (Finset.range (m + 1) : Set ℕ))
    (measure_mono fun n hn ↦ by
      have hnm : (n : ℝ) ≤ m := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      change ENNReal.ofReal (((m : ℝ) + 2) ^ (-α)) < ENNReal.ofReal ‖((n : ℝ) + 1) ^ (-α)‖
      rw [Real.norm_of_nonneg (by positivity)]
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (by positivity) _)).mpr
        (Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (neg_lt_zero.mpr hα))))

/-- Genuine counterexample refuting Corollary `\ref{c2.2}` `\eqref{reit}` (`oll2024.tex` L426) on
`lebesgueZeroInfCouple ℕ ℝ Measure.count` with `A'₀ = K_{1/2, ∞}`, `A'₁ = K_{3/4, ∞}`, `q = ∞`,
and `η = 1/2` (`θ = 5/8`, `sOfTheta θ = 3/5`): `f(n) = (n + 1)^{-4/7}` lies in
`(D.approxScaleSubgroup (3/5) ∞).map j` (`= C.approxScaleSubgroup (11/21) ∞`) but not in
`C.approxScaleSubgroup (3/5) ∞`. -/
theorem reiteration_exponent_counterexample :
    let hA := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ
    let C := lebesgueZeroInfCouple ℕ ℝ Measure.count hA
    let hsep := isSeparated_lebesgueZeroInfCouple ℕ ℝ Measure.count hA
    let D : GroupCouple (C.KTwoSpace (1 / 2) ∞) (C.KTwoSpace (3 / 4) ∞) C.SumType :=
      { embed₀ := ⟨⟨KTwoSpace.toSum, rfl⟩, fun _ _ ↦ rfl⟩
        embed₁ := ⟨⟨KTwoSpace.toSum, rfl⟩, fun _ _ ↦ rfl⟩
        embed₀_injective := fun _ _ h ↦ KTwoSpace.ext h
        embed₁_injective := fun _ _ h ↦ KTwoSpace.ext h
        K₀ := C.kTwoQuasiModulus ∞, K₁ := C.kTwoQuasiModulus ∞
        quasi₀ := KTwoSpace.isQuasiNormedGroup hsep ENNReal.top_ne_zero
        quasi₁ := KTwoSpace.isQuasiNormedGroup hsep ENNReal.top_ne_zero }
    let j : D.SumType →+ C.SumType := D.sumSubgroup.subtype
    let f : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(4 / 7 : ℝ))
    have hfInf : eLpInfFun Measure.count f < ∞ := by
      rw [eLpInfFun_def]; refine (essSup_le_of_ae_le 1 (ae_of_all _ fun n ↦
        ENNReal.ofReal_le_one.mpr (by
          rw [Real.norm_of_nonneg (by positivity)]
          exact Real.rpow_le_one_of_one_le_of_nonpos
            (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)))).trans_lt
        ENNReal.one_lt_top
    let u : C.SumType := C.sndToSum (LInfSpace.ofMeasFun measurable_from_top hfInf)
    u ∈ (D.approxScaleSubgroup (3 / 5) ∞).map j ∧ u ∉ C.approxScaleSubgroup (3 / 5) ∞ ∧
    (D.approxScaleSubgroup ((1 - (5 / 8 : ℝ)) / (5 / 8 : ℝ)) ∞).map j ≠
      C.approxScaleSubgroup ((1 - (5 / 8 : ℝ)) / (5 / 8 : ℝ)) ∞ := by
  intro hA C hsep D j f hfInf u
  have hreit := approxScaleSubgroup_reiterate j Subtype.coe_injective (θ₀ := 1 / 2)
    (θ₁ := 3 / 4) (η := 5 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (q := ∞) ENNReal.top_ne_zero (M₀ := 1) (M₁ := 1) zero_le_one zero_le_one
    (fun _ ↦ by simp [D, j, KTwoSpace.ofReal_norm])
    (fun _ ↦ by simp [D, j, KTwoSpace.ofReal_norm]) (m₀ := 1) (m₁ := 1) zero_le_one zero_le_one
    (fun w hw ↦ ⟨⟨w, C.mem_kTwoSubgroup_iff.mpr hw⟩, by dsimp [j]; rw [D.coe_fstToSum]; rfl,
      by simp [KTwoSpace.ofReal_norm]⟩)
    (fun w hw ↦ ⟨⟨w, C.mem_kTwoSubgroup_iff.mpr hw⟩, by dsimp [j]; rw [D.coe_sndToSum]; rfl,
      by simp [KTwoSpace.ofReal_norm]⟩)
  have h1_sub : (1 - (5 / 8 : ℝ)) / (5 / 8 : ℝ) = 3 / 5 := by norm_num
  have h2_sub : (1 - ((1 - (5 / 8 : ℝ)) * (1 / 2 : ℝ) + (5 / 8 : ℝ) * (3 / 4 : ℝ))) /
      ((1 - (5 / 8 : ℝ)) * (1 / 2 : ℝ) + (5 / 8 : ℝ) * (3 / 4 : ℝ)) = 11 / 21 := by norm_num
  simp only [↓reduceIte, h1_sub, h2_sub] at hreit
  have hu_mem : u ∈ C.approxScaleSubgroup (11 / 21) ∞ := by
    rw [sndToSum_mem_approxScaleSubgroup_iff hA continuous_norm.measurable (by norm_num) ∞
        measurable_from_top hfInf, memLorentz_iff]
    refine ⟨measurable_from_top.aestronglyMeasurable, ?_⟩
    rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        ENNReal.ofReal_ne_top Measure.count,
      show ((ENNReal.ofReal (11 / 21 : ℝ)⁻¹ : ℝ≥0∞)⁻¹).toReal = 11 / 21 by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num), inv_inv,
          ENNReal.toReal_ofReal (by norm_num)]]
    refine (iSup₂_le fun t (ht : 0 < t) ↦ ?_).trans_lt ENNReal.one_lt_top
    rcases le_or_gt 1 t with ht1 | ht1
    · rw [show {n : ℕ | ENNReal.ofReal t < ‖ENNReal.ofReal ‖f n‖‖ₑ} = ∅ from
        eq_empty_of_forall_notMem fun n hn ↦ absurd hn <| not_lt.mpr <|
          (ENNReal.ofReal_le_one.mpr <| by
            simpa [f, Real.norm_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1) ^ (-(4 / 7 : ℝ)))]
              using Real.rpow_le_one_of_one_le_of_nonpos
                (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)).trans
            (ENNReal.one_le_ofReal.mpr ht1),
        measure_empty, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]; exact zero_le_one
    · have hsub : {n : ℕ | ENNReal.ofReal t < ‖ENNReal.ofReal ‖f n‖‖ₑ} ⊆
          (Finset.range (Nat.floor (t ^ (-(7 / 4 : ℝ)))) : Set ℕ) := fun n hn ↦ by
        have hfn : 0 < ((n : ℝ) + 1) ^ (-(4 / 7 : ℝ)) := by positivity
        simp only [mem_ofPred_eq, eNorm_eq_self, f, Real.norm_of_nonneg hfn.le] at hn
        have hpow := Real.rpow_lt_rpow_of_neg ht ((ENNReal.ofReal_lt_ofReal_iff hfn).mp hn)
          (by norm_num : -(7 / 4 : ℝ) < 0)
        rw [← Real.rpow_mul (by positivity), show -(4 / 7 : ℝ) * -(7 / 4 : ℝ) = 1 by norm_num,
          Real.rpow_one] at hpow
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Nat.lt_of_succ_le (Nat.le_floor (by push_cast; exact hpow.le))))
      have hcnt : Measure.count {n : ℕ | ENNReal.ofReal t < ‖ENNReal.ofReal ‖f n‖‖ₑ} ≤
          ENNReal.ofReal (t ^ (-(7 / 4 : ℝ))) := (measure_mono hsub).trans <| by
        rw [Measure.count_apply_finset, Finset.card_range, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity))
      calc ENNReal.ofReal t *
            Measure.count {n : ℕ | ENNReal.ofReal t < ‖ENNReal.ofReal ‖f n‖‖ₑ} ^ (11 / 21 : ℝ)
          ≤ ENNReal.ofReal t * ENNReal.ofReal (t ^ (-(7 / 4 : ℝ))) ^ (11 / 21 : ℝ) := by gcongr
        _ = ENNReal.ofReal (t ^ (1 / 12 : ℝ)) := by
            rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul ht.le,
              ← ENNReal.ofReal_mul ht.le]; congr 1; conv_lhs => lhs; rw [← Real.rpow_one t]
            rw [← Real.rpow_add ht]; congr 1; norm_num
        _ ≤ 1 := ENNReal.ofReal_le_one.mpr (Real.rpow_le_one ht.le ht1.le (by norm_num))
  have hu_not : u ∉ C.approxScaleSubgroup (3 / 5) ∞ := by
    rw [sndToSum_mem_approxScaleSubgroup_iff hA continuous_norm.measurable (by norm_num) ∞
        measurable_from_top hfInf, memLorentz_iff, not_and, not_lt, top_le_iff]
    intro _
    rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        ENNReal.ofReal_ne_top Measure.count,
      show ((ENNReal.ofReal (3 / 5 : ℝ)⁻¹ : ℝ≥0∞)⁻¹).toReal = 3 / 5 by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num), inv_inv,
          ENNReal.toReal_ofReal (by norm_num)], eq_top_iff]
    refine ENNReal.le_of_forall_pos_nnreal_lt fun M hM_pos _ ↦ ?_
    obtain ⟨m, hm⟩ := (tendsto_atTop.mp (Filter.Tendsto.const_mul_atTop
      (r := (2 : ℝ) ^ (-(4 / 7 : ℝ))) (by positivity)
      (nat_rpow_tendsto_atTop (by norm_num : (0 : ℝ) < 1 / 35))) ((M : ℝ) + 1)).exists
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      subst h0; simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at hm
      linarith [hm.trans (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)),
        NNReal.coe_pos.mpr hM_pos]
    set t_m : ℝ := ((m : ℝ) + 2) ^ (-(4 / 7 : ℝ))
    have hcnt : ENNReal.ofReal ((m : ℝ) + 1) ≤
        Measure.count {n : ℕ | ENNReal.ofReal t_m < ‖ENNReal.ofReal ‖f n‖‖ₑ} := by
      simpa [t_m, f] using count_nat_rpow_gt (by norm_num : (0 : ℝ) < 4 / 7) m
    have hlow : (M : ℝ) < t_m * ((m : ℝ) + 1) ^ (3 / 5 : ℝ) := by
      have h1 : (2 * ((m : ℝ) + 1)) ^ (-(4 / 7 : ℝ)) ≤ t_m := Real.rpow_le_rpow_of_nonpos
        (by positivity) (by linarith [show (1 : ℝ) ≤ m from Nat.one_le_cast.mpr hm1])
        (by norm_num)
      have h2 : (2 : ℝ) ^ (-(4 / 7 : ℝ)) * ((m : ℝ) + 1) ^ (1 / 35 : ℝ) =
          (2 * ((m : ℝ) + 1)) ^ (-(4 / 7 : ℝ)) * ((m : ℝ) + 1) ^ (3 / 5 : ℝ) := by
        rw [Real.mul_rpow zero_le_two (by positivity), mul_assoc, ← Real.rpow_add (by positivity)]
        congr 2; norm_num
      nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ((m : ℝ) + 1) ^ (3 / 5 : ℝ)),
        NNReal.coe_nonneg M]
    refine le_trans ?_ (le_iSup₂_of_le t_m (mem_Ioi.mpr (by positivity)) le_rfl)
    rw [← ENNReal.ofReal_coe_nnreal]
    calc ENNReal.ofReal (M : ℝ) ≤ ENNReal.ofReal (t_m * ((m : ℝ) + 1) ^ (3 / 5 : ℝ)) :=
          ENNReal.ofReal_le_ofReal hlow.le
      _ = ENNReal.ofReal t_m * ENNReal.ofReal ((m : ℝ) + 1) ^ (3 / 5 : ℝ) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity)]
      _ ≤ _ := by gcongr
  have hu_map : u ∈ (D.approxScaleSubgroup (3 / 5) ∞).map j := hreit ▸ hu_mem
  refine ⟨hu_map, hu_not, ?_⟩; rw [h1_sub]; exact fun heq ↦ hu_not (heq ▸ hu_map)

private lemma multHaar_Ici_one_eq_top : TauCeti.multHaar (Ici (1 : ℝ)) = ∞ := by
  rw [← TauCeti.map_volume_exp, Measure.map_apply Real.measurable_exp measurableSet_Ici,
    show Real.exp ⁻¹' Ici (1 : ℝ) = Ici 0 from by ext x; simp [Real.one_le_exp_iff],
    Real.volume_Ici]

private lemma multHaar_Ioc_zero_one_eq_top : TauCeti.multHaar (Ioc (0 : ℝ) 1) = ∞ := by
  rw [← TauCeti.map_volume_exp, Measure.map_apply Real.measurable_exp measurableSet_Ioc,
    show Real.exp ⁻¹' Ioc (0 : ℝ) 1 = Iic 0 from by
      ext x; simp [Real.exp_pos, Real.exp_le_one_iff],
    Real.volume_Iic]

private lemma realReflCouple_kInfFunctional_fstToSum_ge_half {t : ℝ} (ht : 1 ≤ t) (x : ℝ) :
    ENNReal.ofReal (|x| / 2) ≤ realReflCouple.kInfFunctional t (realReflCouple.fstToSum x) := by
  rw [realReflCouple.kInfFunctional_def]
  refine le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hu ↦ ?_
  have hsum : a₀ + a₁ = x := by
    have hv := congrArg Subtype.val hu
    simpa [realReflCouple_embed₀_apply, realReflCouple_embed₁_apply] using hv
  have h0 : |a₀| ≤ max ‖a₀‖ (t * ‖a₁‖) := by
    simp [Real.norm_eq_abs]
  have h1 : |a₁| ≤ max ‖a₀‖ (t * ‖a₁‖) :=
    (le_mul_of_one_le_left (abs_nonneg a₁) ht).trans (by simp [Real.norm_eq_abs])
  have hle : |x| ≤ 2 * max ‖a₀‖ (t * ‖a₁‖) := by
    have htri := abs_add_le a₀ a₁; rw [hsum] at htri; linarith
  rw [← ENNReal.ofReal_mul (zero_le_one.trans ht), ← ENNReal.ofReal_max]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma realReflCouple_kInfFunctional_fstToSum_ge_mul_half {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (x : ℝ) :
    ENNReal.ofReal (t * |x| / 2) ≤
      realReflCouple.kInfFunctional t (realReflCouple.fstToSum x) := by
  rw [realReflCouple.kInfFunctional_def]
  refine le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hu ↦ ?_
  have hsum : a₀ + a₁ = x := by
    have hv := congrArg Subtype.val hu
    simpa [realReflCouple_embed₀_apply, realReflCouple_embed₁_apply] using hv
  have h0 : t * |a₀| ≤ max ‖a₀‖ (t * ‖a₁‖) :=
    (mul_le_of_le_one_left (abs_nonneg a₀) ht1).trans (by simp [Real.norm_eq_abs])
  have h1 : t * |a₁| ≤ max ‖a₀‖ (t * ‖a₁‖) := by
    simp [Real.norm_eq_abs]
  have hle : t * |x| ≤ 2 * max ‖a₀‖ (t * ‖a₁‖) := by
    calc t * |x| = t * |a₀ + a₁| := by rw [hsum]
      _ ≤ t * (|a₀| + |a₁|) := mul_le_mul_of_nonneg_left (abs_add_le a₀ a₁) ht0
      _ = t * |a₀| + t * |a₁| := mul_add _ _ _
      _ ≤ _ := by linarith
  rw [← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_max]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma realReflCouple_sum_eq_fstToSum (u : realReflCouple.SumType) :
    u = realReflCouple.fstToSum (u : ℝ) :=
  Subtype.ext (by simp [realReflCouple_embed₀_apply])

private lemma realReflCouple_kTwoMethodENorm_half_two_ge (u : realReflCouple.SumType) :
    ENNReal.ofReal ‖(u : ℝ)‖ ≤ ENNReal.ofReal 4 * realReflCouple.kTwoMethodENorm (1 / 2) 2 u := by
  have hu_eq := realReflCouple_sum_eq_fstToSum u
  have hlog4 : 1 ≤ Real.log 4 :=
    ((Real.lt_log_iff_exp_lt (by norm_num)).mpr (lt_trans Real.exp_one_lt_three (by norm_num))).le
  have hmeas : TauCeti.multHaar (Icc (1 : ℝ) 4) = ENNReal.ofReal (Real.log 4) := by
    rw [TauCeti.multHaar_Icc one_pos (by norm_num), Real.log_one, sub_zero]
  have hIcc : ENNReal.ofReal (‖(u : ℝ)‖ / 4) ^ (2 : ℝ) ≤
      ∫⁻ t in Icc (1 : ℝ) 4, (ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) *
        realReflCouple.kTwoFunctional t u) ^ (2 : ℝ) ∂TauCeti.multHaar := by
    have hpt : ∀ t ∈ Icc (1 : ℝ) 4, ENNReal.ofReal (‖(u : ℝ)‖ / 4) ^ (2 : ℝ) ≤
        (ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) * realReflCouple.kTwoFunctional t u) ^ (2 : ℝ) := by
      intro t ht; refine ENNReal.rpow_le_rpow ?_ zero_le_two
      have ht0 : 0 < t := lt_of_lt_of_le one_pos ht.1
      have hpow : (1 / 2 : ℝ) ≤ t ^ (-(1 / 2 : ℝ)) :=
        (show (1 / 2 : ℝ) = (4 : ℝ) ^ (-(1 / 2 : ℝ)) by norm_num [Real.rpow_neg]).trans_le
          (Real.rpow_le_rpow_of_nonpos ht0 ht.2 (by norm_num))
      have hK : ENNReal.ofReal (|(u : ℝ)| / 2) ≤ realReflCouple.kTwoFunctional t u := by
        refine (realReflCouple_kInfFunctional_fstToSum_ge_half ht.1 (u : ℝ)).trans ?_
        rw [← hu_eq]; exact realReflCouple.kInfFunctional_le_kTwoFunctional t u
      calc ENNReal.ofReal (‖(u : ℝ)‖ / 4)
            = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (|(u : ℝ)| / 2) := by
            rw [← ENNReal.ofReal_mul (by norm_num), Real.norm_eq_abs]; congr 1; ring
        _ ≤ ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) * realReflCouple.kTwoFunctional t u := by gcongr
    calc ENNReal.ofReal (‖(u : ℝ)‖ / 4) ^ (2 : ℝ)
        ≤ ENNReal.ofReal (Real.log 4) * ENNReal.ofReal (‖(u : ℝ)‖ / 4) ^ (2 : ℝ) :=
          le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr hlog4)
      _ = ∫⁻ _ in Icc (1 : ℝ) 4, ENNReal.ofReal (‖(u : ℝ)‖ / 4) ^ (2 : ℝ) ∂TauCeti.multHaar := by
          rw [setLIntegral_const, hmeas, mul_comm]
      _ ≤ _ := setLIntegral_mono_ae' measurableSet_Icc (.of_forall hpt)
  have h2_le := ENNReal.rpow_le_rpow (hIcc.trans (setLIntegral_le_lintegral _ _))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one] at h2_le
  have hnorm : ENNReal.ofReal (‖(u : ℝ)‖ / 4) ≤ realReflCouple.kTwoMethodENorm (1 / 2) 2 u := by
    refine h2_le.trans_eq ?_
    rw [realReflCouple.kTwoMethodENorm_def]; simp
  calc ENNReal.ofReal ‖(u : ℝ)‖ = ENNReal.ofReal 4 * ENNReal.ofReal (‖(u : ℝ)‖ / 4) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    _ ≤ ENNReal.ofReal 4 * realReflCouple.kTwoMethodENorm (1 / 2) 2 u := by gcongr

private lemma realReflCouple_kTwoMethodENorm_half_inf_inter (x : ℝ) :
    realReflCouple.kTwoMethodENorm (1 / 2) ∞ (realReflCouple.fstToSum x) ≤
      ENNReal.ofReal 1 * ENNReal.ofReal ‖x‖ := by
  let y : realReflCouple.InterType :=
    ⟨(x, x), realReflCouple.mem_interSubgroup_iff.mpr (by simp)⟩
  have hbd := realReflCouple.kTwoMethodENorm_interToSum_le (θ := 1 / 2) (by norm_num)
    (by norm_num) ENNReal.top_ne_zero y
  simp only [↓reduceIte, realReflCouple.interToSum_apply, realReflCouple.interFst_apply,
    realReflCouple.interSnd_apply] at hbd
  refine hbd.trans_eq ?_; congr 2
  rcases eq_or_lt_of_le (norm_nonneg x) with h0 | hx
  · rw [← h0]; norm_num [Real.zero_rpow]
  · rw [← Real.rpow_add hx]; norm_num

private lemma lintegral_sq_kTwoFunctional_lt_top_of_mem {A'₀ A'₁ W : Type*}
    [AddCommGroup A'₀] [Norm A'₀] [AddCommGroup A'₁] [Norm A'₁] [AddCommGroup W]
    {D : GroupCouple A'₀ A'₁ W} {θ : ℝ} {u : D.SumType} (hu : u ∈ D.kTwoSubgroup θ 2) :
    ∫⁻ t, (ENNReal.ofReal (t ^ (-θ)) * D.kTwoFunctional t u) ^ (2 : ℝ) ∂TauCeti.multHaar < ∞ := by
  rw [D.mem_kTwoSubgroup_iff] at hu
  rw [D.kTwoMethodENorm_def] at hu
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat] at hu
  by_contra! htop; rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (by norm_num)] at hu
  exact lt_irrefl ∞ hu

private lemma realReflCouple_kTwoSubgroup_zero_eq_bot :
    realReflCouple.kTwoSubgroup 0 2 = ⊥ := by
  rw [eq_bot_iff]; intro u hu
  have hI_lt := lintegral_sq_kTwoFunctional_lt_top_of_mem hu
  by_contra hne
  have hx0 : (u : ℝ) ≠ 0 := fun h ↦ hne (Subtype.ext h)
  have hu_eq := realReflCouple_sum_eq_fstToSum u
  have hc_pos : 0 < ENNReal.ofReal ((|(u : ℝ)| / 2) ^ (2 : ℝ)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (half_pos (abs_pos.mpr hx0)) _)
  have hI_top : ∫⁻ t, (ENNReal.ofReal (t ^ (-(0 : ℝ))) *
      realReflCouple.kTwoFunctional t u) ^ (2 : ℝ) ∂TauCeti.multHaar = ∞ := by
    rw [eq_top_iff]; refine le_trans ?_ (setLIntegral_le_lintegral (Ici (1 : ℝ)) _)
    calc ∞ = ENNReal.ofReal ((|(u : ℝ)| / 2) ^ (2 : ℝ)) * TauCeti.multHaar (Ici (1 : ℝ)) := by
          rw [multHaar_Ici_one_eq_top, ENNReal.mul_top hc_pos.ne']
      _ = ∫⁻ _ in Ici (1 : ℝ), ENNReal.ofReal ((|(u : ℝ)| / 2) ^ (2 : ℝ)) ∂TauCeti.multHaar := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ _ := setLIntegral_mono_ae' measurableSet_Ici (.of_forall fun t ht ↦ by
          rw [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
            ← ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two]
          refine ENNReal.rpow_le_rpow ((realReflCouple_kInfFunctional_fstToSum_ge_half ht
            (u : ℝ)).trans ?_) zero_le_two
          rw [← hu_eq]; exact realReflCouple.kInfFunctional_le_kTwoFunctional t u)
  exact lt_irrefl ∞ (hI_top ▸ hI_lt)

private lemma realReflCouple_kTwoSubgroup_one_eq_bot :
    realReflCouple.kTwoSubgroup 1 2 = ⊥ := by
  rw [eq_bot_iff]; intro u hu
  have hI_lt := lintegral_sq_kTwoFunctional_lt_top_of_mem hu
  by_contra hne
  have hx0 : (u : ℝ) ≠ 0 := fun h ↦ hne (Subtype.ext h)
  have hu_eq := realReflCouple_sum_eq_fstToSum u
  have hc_pos : 0 < ENNReal.ofReal ((|(u : ℝ)| / 2) ^ (2 : ℝ)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (half_pos (abs_pos.mpr hx0)) _)
  have hI_top : ∫⁻ t, (ENNReal.ofReal (t ^ (-(1 : ℝ))) *
      realReflCouple.kTwoFunctional t u) ^ (2 : ℝ) ∂TauCeti.multHaar = ∞ := by
    rw [eq_top_iff]; refine le_trans ?_ (setLIntegral_le_lintegral (Ioc (0 : ℝ) 1) _)
    calc ∞ = ENNReal.ofReal ((|(u : ℝ)| / 2) ^ (2 : ℝ)) *
          TauCeti.multHaar (Ioc (0 : ℝ) 1) := by
          rw [multHaar_Ioc_zero_one_eq_top, ENNReal.mul_top hc_pos.ne']
      _ = ∫⁻ _ in Ioc (0 : ℝ) 1,
          ENNReal.ofReal ((|(u : ℝ)| / 2) ^ (2 : ℝ)) ∂TauCeti.multHaar := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ _ := setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun t ht ↦ by
          rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two]
          refine ENNReal.rpow_le_rpow ?_ zero_le_two
          have hK : ENNReal.ofReal (t * |(u : ℝ)| / 2) ≤ realReflCouple.kTwoFunctional t u := by
            refine (realReflCouple_kInfFunctional_fstToSum_ge_mul_half ht.1.le ht.2
              (u : ℝ)).trans ?_
            rw [← hu_eq]; exact realReflCouple.kInfFunctional_le_kTwoFunctional t u
          calc ENNReal.ofReal (|(u : ℝ)| / 2) =
                ENNReal.ofReal (t ^ (-(1 : ℝ))) * ENNReal.ofReal (t * |(u : ℝ)| / 2) := by
                  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), Real.rpow_neg_one]
                  congr 1; field_simp [ht.1.ne']
            _ ≤ ENNReal.ofReal (t ^ (-(1 : ℝ))) * realReflCouple.kTwoFunctional t u := by gcongr)
  exact lt_irrefl ∞ (hI_top ▸ hI_lt)

private lemma realReflCouple_one_mem_kTwo_approx {θ s τ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hs : (1 - θ) / θ = s) (hτ : θ * 2 = τ) :
    realReflCouple.fstToSum 1 ∈ realReflCouple.kTwoSubgroup θ 2 ∧
      realReflCouple.fstToSum 1 ∈ realReflCouple.approxScaleSubgroup s (ENNReal.ofReal τ) := by
  let y : realReflCouple.InterType :=
    ⟨(1, 1), realReflCouple.mem_interSubgroup_iff.mpr (by simp)⟩
  have hk2 : realReflCouple.fstToSum 1 ∈ realReflCouple.kTwoSubgroup θ 2 := by
    have hbd := realReflCouple.kTwoMethodENorm_interToSum_le hθ0 hθ1 two_ne_zero y
    rw [realReflCouple.interToSum_apply, realReflCouple.interFst_apply] at hbd
    rw [realReflCouple.mem_kTwoSubgroup_iff]
    exact hbd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hEq := realReflCouple.approxScaleSubgroup_eq_kTwoSubgroup hθ0 hθ1 two_ne_zero
  have hτ' : (if (2 : ℝ≥0∞) = ∞ then ∞ else ENNReal.ofReal (θ * (2 : ℝ≥0∞).toReal)) =
      ENNReal.ofReal τ := by
    rw [ite_eq_right_iff.mpr (by simp), ENNReal.toReal_ofNat, hτ]
  rw [hs, hτ'] at hEq
  exact ⟨hk2, hEq ▸ hk2⟩

/-- Genuine counterexample refuting Corollary `\ref{c2.2}` (`oll2024.tex` L419–436) at the
endpoint `ϑ₀ = 0, q = 2 < ∞` on `C = realReflCouple`: taking `ϑ₁ = 1/2, η = 1/2, θ = 1/4` and
`D₀ = (⊥ : Submodule ℝ ℝ, ℝ)` (`A'₀ = C_{0, 2} = {0}`, `A'₁ = ℝ = C_{1/2, 2}`), all four
inclusion hypotheses of `\ref{c2.2}` hold, yet `1 ∈ C_{1/4, 2} = ℬ_{1/2}^3(C)` lies outside
`(D₀)_{1/2, 2} = ℬ_1^1(D₀)`. -/
theorem reiteration_endpoint_zero_counterexample :
    let A'₀ := ↥(⊥ : Submodule ℝ ℝ)
    let D₀ : GroupCouple A'₀ ℝ ℝ :=
      { embed₀ := 0
        embed₁ := AddMonoidHom.id ℝ
        embed₀_injective := fun a b _ ↦ Subsingleton.elim a b
        embed₁_injective := injective_id
        K₀ := 1
        K₁ := 1
        quasi₀ := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup A'₀
        quasi₁ := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ }
    let j₀ : D₀.SumType →+ realReflCouple.SumType :=
      { toFun := fun v ↦ ⟨v.1, realReflCouple.mem_sumSubgroup_iff.mpr ⟨0, v.1, by simp⟩⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    Function.Injective j₀ ∧
    (∀ a'₀ : A'₀, realReflCouple.kTwoMethodENorm 0 ∞ (j₀ (D₀.fstToSum a'₀)) ≤
      ENNReal.ofReal 1 * ENNReal.ofReal ‖a'₀‖) ∧
    (∀ a'₁ : ℝ, realReflCouple.kTwoMethodENorm (1 / 2) ∞ (j₀ (D₀.sndToSum a'₁)) ≤
      ENNReal.ofReal 1 * ENNReal.ofReal ‖a'₁‖) ∧
    (∀ u : realReflCouple.SumType, realReflCouple.kTwoMethodENorm 0 2 u < ∞ →
      ∃ a'₀ : A'₀, j₀ (D₀.fstToSum a'₀) = u ∧
        ENNReal.ofReal ‖a'₀‖ ≤ ENNReal.ofReal 1 * realReflCouple.kTwoMethodENorm 0 2 u) ∧
    (∀ u : realReflCouple.SumType, realReflCouple.kTwoMethodENorm (1 / 2) 2 u < ∞ →
      ∃ a'₁ : ℝ, j₀ (D₀.sndToSum a'₁) = u ∧
        ENNReal.ofReal ‖a'₁‖ ≤ ENNReal.ofReal 4 * realReflCouple.kTwoMethodENorm (1 / 2) 2 u) ∧
    realReflCouple.fstToSum 1 ∈ realReflCouple.kTwoSubgroup (1 / 4) 2 ∧
    realReflCouple.fstToSum 1 ∈ realReflCouple.approxScaleSubgroup 3 (ENNReal.ofReal (1 / 2)) ∧
    realReflCouple.fstToSum 1 ∉ (D₀.kTwoSubgroup (1 / 2) 2).map j₀ ∧
    realReflCouple.fstToSum 1 ∉ (D₀.approxScaleSubgroup 1 1).map j₀ := by
  intro A'₀ D₀ j₀
  have hj₀ : Function.Injective j₀ := fun _ _ h ↦
    Subtype.ext (by simpa [j₀] using congrArg Subtype.val h)
  have hj₀_fst : ∀ a'₀ : A'₀, j₀ (D₀.fstToSum a'₀) = 0 := fun a'₀ ↦
    Subtype.ext (by simp [D₀, j₀])
  have hj₀_snd : ∀ a'₁ : ℝ, j₀ (D₀.sndToSum a'₁) = realReflCouple.fstToSum a'₁ := fun a'₁ ↦
    Subtype.ext (by simp [D₀, j₀, realReflCouple_embed₀_apply])
  have hsub₀ : ∀ a'₀ : A'₀, realReflCouple.kTwoMethodENorm 0 ∞ (j₀ (D₀.fstToSum a'₀)) ≤
      ENNReal.ofReal 1 * ENNReal.ofReal ‖a'₀‖ := fun a'₀ ↦ by
    rw [hj₀_fst, realReflCouple.kTwoMethodENorm_zero]; exact zero_le
  have hsub₁ : ∀ a'₁ : ℝ, realReflCouple.kTwoMethodENorm (1 / 2) ∞ (j₀ (D₀.sndToSum a'₁)) ≤
      ENNReal.ofReal 1 * ENNReal.ofReal ‖a'₁‖ := fun a'₁ ↦ by
    rw [hj₀_snd]; exact realReflCouple_kTwoMethodENorm_half_inf_inter a'₁
  have hlift₀ : ∀ u : realReflCouple.SumType, realReflCouple.kTwoMethodENorm 0 2 u < ∞ →
      ∃ a'₀ : A'₀, j₀ (D₀.fstToSum a'₀) = u ∧
        ENNReal.ofReal ‖a'₀‖ ≤ ENNReal.ofReal 1 * realReflCouple.kTwoMethodENorm 0 2 u := by
    intro u hu
    have hu0 : u = 0 := by
      have : u ∈ realReflCouple.kTwoSubgroup 0 2 := realReflCouple.mem_kTwoSubgroup_iff.mpr hu
      rwa [realReflCouple_kTwoSubgroup_zero_eq_bot, AddSubgroup.mem_bot] at this
    subst hu0
    exact ⟨0, hj₀_fst 0, by rw [D₀.quasi₀.norm_zero, ENNReal.ofReal_zero]; exact zero_le⟩
  have hlift₁ : ∀ u : realReflCouple.SumType, realReflCouple.kTwoMethodENorm (1 / 2) 2 u < ∞ →
      ∃ a'₁ : ℝ, j₀ (D₀.sndToSum a'₁) = u ∧
        ENNReal.ofReal ‖a'₁‖ ≤ ENNReal.ofReal 4 * realReflCouple.kTwoMethodENorm (1 / 2) 2 u := by
    intro u _
    exact ⟨(u : ℝ), (hj₀_snd (u : ℝ)).trans (realReflCouple_sum_eq_fstToSum u).symm,
      realReflCouple_kTwoMethodENorm_half_two_ge u⟩
  obtain ⟨h1_k2, h1_approx⟩ := realReflCouple_one_mem_kTwo_approx (θ := 1 / 4) (s := 3)
    (τ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnot_k2 : realReflCouple.fstToSum 1 ∉ (D₀.kTwoSubgroup (1 / 2) 2).map j₀ := by
    rintro ⟨v, hv, hv_eq⟩
    have hv_snd : v = D₀.sndToSum 1 := by
      have hv1 : (v : ℝ) = 1 := by
        simpa [j₀, realReflCouple_embed₀_apply] using congrArg Subtype.val hv_eq
      exact Subtype.ext (by simp [D₀, hv1])
    have hI_lt := lintegral_sq_kTwoFunctional_lt_top_of_mem (hv_snd ▸ hv)
    have hI_top : ∫⁻ t, (ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) *
        D₀.kTwoFunctional t (D₀.sndToSum 1)) ^ (2 : ℝ) ∂TauCeti.multHaar = ∞ := by
      rw [eq_top_iff]; refine le_trans ?_ (setLIntegral_le_lintegral (Ici (1 : ℝ)) _)
      calc ∞ = TauCeti.multHaar (Ici (1 : ℝ)) := multHaar_Ici_one_eq_top.symm
        _ = ∫⁻ _ in Ici (1 : ℝ), (1 : ℝ≥0∞) ∂TauCeti.multHaar := by rw [setLIntegral_const, one_mul]
        _ ≤ _ := setLIntegral_mono_ae' measurableSet_Ici (.of_forall fun t (ht : 1 ≤ t) ↦ by
            have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
            have hKt : ENNReal.ofReal t ≤ D₀.kTwoFunctional t (D₀.sndToSum 1) := by
              refine le_trans ?_ (D₀.kInfFunctional_le_kTwoFunctional t (D₀.sndToSum 1))
              rw [D₀.kInfFunctional_def]
              refine le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun ha ↦ ?_
              have ha1 : a₁ = 1 := by
                have hv' := congrArg Subtype.val ha; simpa [D₀] using hv'
              subst ha1; simp
            have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) *
                D₀.kTwoFunctional t (D₀.sndToSum 1) := by
              calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) * t) := by
                    rw [show t ^ (-(1 / 2 : ℝ)) * t = t ^ (1 / 2 : ℝ) by
                      conv_lhs => rhs; rw [← Real.rpow_one t]
                      rw [← Real.rpow_add ht0]; norm_num]
                    exact ENNReal.one_le_ofReal.mpr (Real.one_le_rpow ht (by norm_num))
                _ = ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal t :=
                    ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)
                _ ≤ _ := by gcongr
            simpa using ENNReal.rpow_le_rpow h1_le zero_le_two)
    exact lt_irrefl ∞ (hI_top ▸ hI_lt)
  have hnot_approx : realReflCouple.fstToSum 1 ∉ (D₀.approxScaleSubgroup 1 1).map j₀ := by
    have hEq := D₀.approxScaleSubgroup_eq_kTwoSubgroup (θ := 1 / 2) (by norm_num) (by norm_num)
      two_ne_zero
    rw [ite_eq_right_iff.mpr (by simp), show (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 1 by norm_num,
      show ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ≥0∞).toReal) = 1 by norm_num] at hEq
    exact hEq ▸ hnot_k2
  exact ⟨hj₀, hsub₀, hsub₁, hlift₀, hlift₁, h1_k2, h1_approx, hnot_k2, hnot_approx⟩

/-- Genuine counterexample refuting Corollary `\ref{c2.2}` (`oll2024.tex` L419–436) at the
endpoint `ϑ₁ = 1, q = 2 < ∞` on `C = realReflCouple`: taking `ϑ₀ = 1/2, η = 1/2, θ = 3/4` and
`D₁ = (ℝ, ⊥ : Submodule ℝ ℝ)` (`A'₀ = ℝ = C_{1/2, 2}`, `A'₁ = C_{1, 2} = {0}`), all four
inclusion hypotheses of `\ref{c2.2}` hold, yet `1 ∈ C_{3/4, 2} = ℬ_{3/2}^{1/3}(C)` lies outside
`(D₁)_{1/2, 2} = ℬ_1^1(D₁)`. -/
theorem reiteration_endpoint_one_counterexample :
    let A'₁ := ↥(⊥ : Submodule ℝ ℝ)
    let D₁ : GroupCouple ℝ A'₁ ℝ :=
      { embed₀ := AddMonoidHom.id ℝ
        embed₁ := 0
        embed₀_injective := injective_id
        embed₁_injective := fun a b _ ↦ Subsingleton.elim a b
        K₀ := 1
        K₁ := 1
        quasi₀ := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ
        quasi₁ := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup A'₁ }
    let j₁ : D₁.SumType →+ realReflCouple.SumType :=
      { toFun := fun v ↦ ⟨v.1, realReflCouple.mem_sumSubgroup_iff.mpr ⟨v.1, 0, by simp⟩⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    Function.Injective j₁ ∧
    (∀ a'₀ : ℝ, realReflCouple.kTwoMethodENorm (1 / 2) ∞ (j₁ (D₁.fstToSum a'₀)) ≤
      ENNReal.ofReal 1 * ENNReal.ofReal ‖a'₀‖) ∧
    (∀ a'₁ : A'₁, realReflCouple.kTwoMethodENorm 1 ∞ (j₁ (D₁.sndToSum a'₁)) ≤
      ENNReal.ofReal 1 * ENNReal.ofReal ‖a'₁‖) ∧
    (∀ u : realReflCouple.SumType, realReflCouple.kTwoMethodENorm (1 / 2) 2 u < ∞ →
      ∃ a'₀ : ℝ, j₁ (D₁.fstToSum a'₀) = u ∧
        ENNReal.ofReal ‖a'₀‖ ≤ ENNReal.ofReal 4 * realReflCouple.kTwoMethodENorm (1 / 2) 2 u) ∧
    (∀ u : realReflCouple.SumType, realReflCouple.kTwoMethodENorm 1 2 u < ∞ →
      ∃ a'₁ : A'₁, j₁ (D₁.sndToSum a'₁) = u ∧
        ENNReal.ofReal ‖a'₁‖ ≤ ENNReal.ofReal 1 * realReflCouple.kTwoMethodENorm 1 2 u) ∧
    realReflCouple.fstToSum 1 ∈ realReflCouple.kTwoSubgroup (3 / 4) 2 ∧
    realReflCouple.fstToSum 1 ∈
      realReflCouple.approxScaleSubgroup (1 / 3) (ENNReal.ofReal (3 / 2)) ∧
    realReflCouple.fstToSum 1 ∉ (D₁.kTwoSubgroup (1 / 2) 2).map j₁ ∧
    realReflCouple.fstToSum 1 ∉ (D₁.approxScaleSubgroup 1 1).map j₁ := by
  intro A'₁ D₁ j₁
  have hj₁ : Function.Injective j₁ := fun _ _ h ↦
    Subtype.ext (by simpa [j₁] using congrArg Subtype.val h)
  have hj₁_fst : ∀ a'₀ : ℝ, j₁ (D₁.fstToSum a'₀) = realReflCouple.fstToSum a'₀ := fun a'₀ ↦
    Subtype.ext (by simp [D₁, j₁, realReflCouple_embed₀_apply])
  have hj₁_snd : ∀ a'₁ : A'₁, j₁ (D₁.sndToSum a'₁) = 0 := fun a'₁ ↦
    Subtype.ext (by simp [D₁, j₁])
  have hsub₀ : ∀ a'₀ : ℝ, realReflCouple.kTwoMethodENorm (1 / 2) ∞ (j₁ (D₁.fstToSum a'₀)) ≤
      ENNReal.ofReal 1 * ENNReal.ofReal ‖a'₀‖ := fun a'₀ ↦ by
    rw [hj₁_fst]; exact realReflCouple_kTwoMethodENorm_half_inf_inter a'₀
  have hsub₁ : ∀ a'₁ : A'₁, realReflCouple.kTwoMethodENorm 1 ∞ (j₁ (D₁.sndToSum a'₁)) ≤
      ENNReal.ofReal 1 * ENNReal.ofReal ‖a'₁‖ := fun a'₁ ↦ by
    rw [hj₁_snd, realReflCouple.kTwoMethodENorm_zero]; exact zero_le
  have hlift₀ : ∀ u : realReflCouple.SumType, realReflCouple.kTwoMethodENorm (1 / 2) 2 u < ∞ →
      ∃ a'₀ : ℝ, j₁ (D₁.fstToSum a'₀) = u ∧
        ENNReal.ofReal ‖a'₀‖ ≤ ENNReal.ofReal 4 * realReflCouple.kTwoMethodENorm (1 / 2) 2 u := by
    intro u _
    exact ⟨(u : ℝ), (hj₁_fst (u : ℝ)).trans (realReflCouple_sum_eq_fstToSum u).symm,
      realReflCouple_kTwoMethodENorm_half_two_ge u⟩
  have hlift₁ : ∀ u : realReflCouple.SumType, realReflCouple.kTwoMethodENorm 1 2 u < ∞ →
      ∃ a'₁ : A'₁, j₁ (D₁.sndToSum a'₁) = u ∧
        ENNReal.ofReal ‖a'₁‖ ≤ ENNReal.ofReal 1 * realReflCouple.kTwoMethodENorm 1 2 u := by
    intro u hu
    have hu0 : u = 0 := by
      have : u ∈ realReflCouple.kTwoSubgroup 1 2 := realReflCouple.mem_kTwoSubgroup_iff.mpr hu
      rwa [realReflCouple_kTwoSubgroup_one_eq_bot, AddSubgroup.mem_bot] at this
    subst hu0
    exact ⟨0, hj₁_snd 0, by rw [D₁.quasi₁.norm_zero, ENNReal.ofReal_zero]; exact zero_le⟩
  obtain ⟨h1_k2, h1_approx⟩ := realReflCouple_one_mem_kTwo_approx (θ := 3 / 4) (s := 1 / 3)
    (τ := 3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnot_k2 : realReflCouple.fstToSum 1 ∉ (D₁.kTwoSubgroup (1 / 2) 2).map j₁ := by
    rintro ⟨v, hv, hv_eq⟩
    have hv_fst : v = D₁.fstToSum 1 := by
      have hv1 : (v : ℝ) = 1 := by
        simpa [j₁, realReflCouple_embed₀_apply] using congrArg Subtype.val hv_eq
      exact Subtype.ext (by simp [D₁, hv1])
    have hI_lt := lintegral_sq_kTwoFunctional_lt_top_of_mem (hv_fst ▸ hv)
    have hI_top : ∫⁻ t, (ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) *
        D₁.kTwoFunctional t (D₁.fstToSum 1)) ^ (2 : ℝ) ∂TauCeti.multHaar = ∞ := by
      rw [eq_top_iff]; refine le_trans ?_ (setLIntegral_le_lintegral (Ioc (0 : ℝ) 1) _)
      calc ∞ = TauCeti.multHaar (Ioc (0 : ℝ) 1) := multHaar_Ioc_zero_one_eq_top.symm
        _ = ∫⁻ _ in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) ∂TauCeti.multHaar := by
            rw [setLIntegral_const, one_mul]
        _ ≤ _ := setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun t ht ↦ by
            have hKt : 1 ≤ D₁.kTwoFunctional t (D₁.fstToSum 1) := by
              refine le_trans ?_ (D₁.kInfFunctional_le_kTwoFunctional t (D₁.fstToSum 1))
              rw [D₁.kInfFunctional_def]
              refine le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun ha ↦ ?_
              have ha0 : a₀ = 1 := by
                have hv' := congrArg Subtype.val ha; simpa [D₁] using hv'
              subst ha0; simp
            have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) *
                D₁.kTwoFunctional t (D₁.fstToSum 1) := by
              calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) :=
                    ENNReal.one_le_ofReal.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
                      ht.1 ht.2 (by norm_num))
                _ = ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) * 1 := (mul_one _).symm
                _ ≤ _ := by gcongr
            simpa using ENNReal.rpow_le_rpow h1_le zero_le_two)
    exact lt_irrefl ∞ (hI_top ▸ hI_lt)
  have hnot_approx : realReflCouple.fstToSum 1 ∉ (D₁.approxScaleSubgroup 1 1).map j₁ := by
    have hEq := D₁.approxScaleSubgroup_eq_kTwoSubgroup (θ := 1 / 2) (by norm_num) (by norm_num)
      two_ne_zero
    rw [ite_eq_right_iff.mpr (by simp), show (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 1 by norm_num,
      show ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ≥0∞).toReal) = 1 by norm_num] at hEq
    exact hEq ▸ hnot_k2
  exact ⟨hj₁, hsub₀, hsub₁, hlift₀, hlift₁, h1_k2, h1_approx, hnot_k2, hnot_approx⟩

/-! ### (E4) & (E5) McLean `K_2` vs `N_{θ,2}` & Strict `< t` in `\eqref{E0infty}` -/

/-- Discrepancy (`oll2024.tex` L207 vs L518/L650): McLean's `K_2`-normalization `mcleanNormFactor`
differs from Bergh–Löfström's `printedNormFactorBL` at `(θ, q) = (1/2, 2)`, and on
`realReflCouple` we have `‖1‖_{K_{1/2,2}} = √(π/2) ≠ √2 = (printedNormFactorBL (1/2) 2)⁻¹`. -/
theorem mclean_vs_printedNormFactorBL_discrepancy :
    mcleanNormFactor (1 / 2) 2 ≠ printedNormFactorBL (1 / 2) 2 ∧
    realReflCouple.kTwoMethodENorm (1 / 2) 2 (realReflCouple.fstToSum 1) =
      ENNReal.ofReal (Real.sqrt (Real.pi / 2)) ∧
    realReflCouple.kTwoMethodENorm (1 / 2) 2 (realReflCouple.fstToSum 1) ≠
      ENNReal.ofReal (printedNormFactorBL (1 / 2) 2)⁻¹ := by
  have hk := kTwoMethodENorm_refl_real_one_two (θ := 1 / 2) (by norm_num) (by norm_num)
  rw [mul_one_div, Real.sin_pi_div_two, mul_one] at hk
  have hb : (printedNormFactorBL (1 / 2) 2)⁻¹ = Real.sqrt 2 := by
    rw [printedNormFactorBL_apply, ite_eq_right_iff.mpr (by simp),
      show (2 : ℝ≥0∞).toReal = 2 by norm_num]; norm_num [← Real.inv_rpow, Real.sqrt_eq_rpow]
  refine ⟨mcleanNormFactor_two_ne_printedNormFactorBL, hk, fun heq ↦ ?_⟩; rw [hk, hb] at heq
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    at hreal
  have hsq := congrArg (· ^ 2) hreal
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)] at hsq; linarith [Real.pi_lt_four]

/-- Counterexample refuting `\eqref{E0infty}` (`oll2024.tex` L564 vs L511/L674) for strict `< t`:
at `(Unit, Measure.dirac ())`, `x = const 1`, and `t = 1`, `f*(1) = 0 ≠ 1 = E_<(1, 1)`. -/
theorem rearrangement_ne_eFunctionalStrict_dirac_counterexample :
    let hA := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ
    let C := lebesgueZeroInfCouple Unit ℝ (Measure.dirac ()) hA
    let x : LInfSpace Unit ℝ (Measure.dirac ()) hA :=
      LInfSpace.ofMeasFun (f := fun _ : Unit ↦ (1 : ℝ)) measurable_const
        (by rw [eLpInfFun_def, essSup_const _ Measure.dirac_ne_zero]; exact ENNReal.ofReal_lt_top)
    rearrangement (Measure.dirac ()) x.toAEMeasFun 1 = 0 ∧
    C.eFunctional 1 (C.sndToSum x) = 0 ∧ C.eFunctionalStrict 1 (C.sndToSum x) = 1 ∧
    rearrangement (Measure.dirac ()) x.toAEMeasFun 1 ≠ C.eFunctionalStrict 1 (C.sndToSum x) := by
  intro hA C x
  have heq : C.sndToSum x = unitDiracCouple.interToSum unitDiracOne := by
    rw [unitDiracCouple.interToSum_eq_sndToSum, unitDiracOne_def, lebesgueZeroInfInter_snd]
  have hE : C.eFunctional 1 (C.sndToSum x) = 0 := by
    rw [heq, unitOneInter_eFunctional zero_le_one]; simp
  have hEs : C.eFunctionalStrict 1 (C.sndToSum x) = 1 := by
    rw [heq, unitOneInter_eFunctionalStrict one_pos]; simp
  have hr : rearrangement (Measure.dirac ()) x.toAEMeasFun 1 = 0 := by
    rw [← eFunctional_sndToSum_eq_rearrangement _ continuous_norm.measurable x zero_le_one, hE]
  exact ⟨hr, hE, hEs, by rw [hr, hEs]; exact zero_ne_one⟩

/-! ### (E6) Lorentz vs Lebesgue, `\eqref{q2}`, `\eqref{jackson1}`, and intro `\eqref{jackson}` -/

private lemma indicator_Ico_zero_one_rearrangement {t : ℝ} (ht1 : t < 1) :
    (volume.decreasingRearrangement
      (‖Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) ·‖ₑ) t).toReal = 1 := by
  have heq : (‖Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) ·‖ₑ) =
      (Set.Ico (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ≥0∞) :=
    funext fun x ↦ by by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;> simp [hx]
  rw [heq, volume.decreasingRearrangement_indicator, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one, ite_eq_left_iff.mpr fun h ↦ absurd ((ENNReal.ofReal_lt_ofReal_iff
      one_pos).mpr ht1 |>.trans_eq ENNReal.ofReal_one) h, ENNReal.toReal_one]

/-- On `(ℝ, volume)` at `s = 2, τ = 2` (`θ = 1/3, q = 6, τ/s = 1`), `f = 1_{[0, 100)}` has
`‖f‖_{L¹} = 100` whereas `‖f‖_{L^{1/2, 2}} = 5000 ≠ 100`, refuting `\eqref{besov}` (`L568`),
`\eqref{isometry}` (`L617`), and `L706`. -/
theorem lorentz_ne_lebesgue_indicator_counterexample :
    let f : ℝ → ℝ := Set.indicator (Set.Ico (0 : ℝ) 100) (fun _ ↦ (1 : ℝ))
    eLpNorm f 1 volume = 100 ∧ eLorentzNorm f (ENNReal.ofReal (1 / 2)) 2 volume = 5000 ∧
    eLorentzNorm f (ENNReal.ofReal (1 / 2)) 2 volume ≠ eLpNorm f 1 volume := by
  intro f
  have hLp : eLpNorm f 1 volume = 100 := by
    rw [eLpNorm_indicator_const measurableSet_Ico.nullMeasurableSet one_ne_zero
      ENNReal.one_ne_top]; norm_num
  have hLor : eLorentzNorm f (ENNReal.ofReal (1 / 2)) 2 volume = 5000 := by
    rw [eLorentzNorm_indicator (Set.Ico (0 : ℝ) 100) (1 : ℝ)
        (ENNReal.ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top (by norm_num)
        ENNReal.ofNat_ne_top volume, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal
        (by norm_num), show (2 : ℝ≥0∞).toReal = 2 by norm_num, ENNReal.toReal_inv,
      show (2 : ℝ≥0∞).toReal = 2 by norm_num, ENNReal.toReal_inv, ENNReal.toReal_ofReal
        (by norm_num), eNorm_one, mul_one, ENNReal.ofReal_rpow_of_pos (by norm_num),
      ENNReal.ofReal_rpow_of_pos (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    norm_num [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast (1 / 2 : ℝ) 2, ← Real.rpow_mul]
  exact ⟨hLp, hLor, by rw [hLp, hLor]; norm_num⟩

/-- On `(ℕ, Measure.count)`, `g(n) = (n + 1)^{-3/2}` belongs to `L^1` (`τ/s = 1`) yet has
infinite `L^{1/2, 2}` Lorentz norm (`¬ MemLorentz g (1/2) 2 Measure.count`), refuting
`L^1 = L^{1/2, 2}` (`oll2024.tex` L568/L617/L706). -/
theorem memLp_one_not_memLorentz_half_two_counterexample :
    let g : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))
    MemLp g 1 Measure.count ∧ eLorentzNorm g (ENNReal.ofReal (1 / 2)) 2 Measure.count = ∞ ∧
    ¬ MemLorentz g (ENNReal.ofReal (1 / 2)) 2 Measure.count := by
  intro g
  have hLp : MemLp g 1 Measure.count := memLp_one_iff_integrable.mpr <|
    integrable_count_iff.mpr <| (((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2))).congr fun n ↦ by
        simp [g, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]).congr fun n ↦
          (Real.norm_of_nonneg (by positivity : 0 ≤ g n)).symm
  have hLor : eLorentzNorm g (ENNReal.ofReal (1 / 2)) 2 Measure.count = ∞ := by
    rw [eLorentzNorm_eq_lintegral_rpow g (ENNReal.ofReal_pos.mpr (by norm_num)).ne' (by norm_num)
        ENNReal.ofNat_ne_top Measure.count,
      show (2⁻¹ : ℝ≥0∞).toReal = 1 / 2 by rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div],
      show ((ENNReal.ofReal (1 / 2 : ℝ))⁻¹).toReal = 2 by
        rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)]; norm_num,
      show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    have hpt : ∀ t ∈ Ici (1 : ℝ), ENNReal.ofReal (1 / 27 : ℝ) ≤
        (ENNReal.ofReal t ^ (2 : ℝ) * Measure.count.decreasingRearrangement (‖g ·‖ₑ) t) ^
            (2 : ℝ) * (ENNReal.ofReal t)⁻¹ := fun t ht ↦ by
      have ht1 : (1 : ℝ) ≤ t := mem_Ici.mp ht; have ht0 : 0 < t := by linarith
      set m : ℕ := Nat.floor t
      have hc_low : ENNReal.ofReal ((3 * t) ^ (-(3 / 2 : ℝ))) ≤
          Measure.count.decreasingRearrangement (‖g ·‖ₑ) t := by
        refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity)
          (show (m : ℝ) + 2 ≤ 3 * t by linarith [Nat.floor_le ht0.le]) (by norm_num))).trans ?_
        rw [Measure.decreasingRearrangement_def]
        refine le_iSup₂_of_le (ENNReal.ofReal (((m : ℝ) + 2) ^ (-(3 / 2 : ℝ))))
          (((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (Nat.lt_floor_add_one t)).trans_le
            ?_) le_rfl
        rw [show {n : ℕ | ENNReal.ofReal (((m : ℝ) + 2) ^ (-(3 / 2 : ℝ))) < ‖g n‖ₑ} = {n : ℕ |
          ENNReal.ofReal (((m : ℝ) + 2) ^ (-(3 / 2 : ℝ))) <
            ENNReal.ofReal ‖((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))‖} from by
              ext n; simp [g, ← _root_.ofReal_norm]]
        exact count_nat_rpow_gt (by norm_num : (0 : ℝ) < 3 / 2) m
      have heq_id : ENNReal.ofReal (1 / 27 : ℝ) =
          (ENNReal.ofReal t ^ (2 : ℝ) * ENNReal.ofReal ((3 * t) ^ (-(3 / 2 : ℝ)))) ^ (2 : ℝ) *
            (ENNReal.ofReal t)⁻¹ := by
        rw [ENNReal.ofReal_rpow_of_pos ht0, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
          ← ENNReal.ofReal_inv_of_pos ht0, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [Real.mul_rpow zero_le_three ht0.le, Real.mul_rpow (by positivity)
          (by positivity), Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht0.le,
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
          show (3 : ℝ) ^ (-(3 / 2 : ℝ) * (2 : ℝ)) = 1 / 27 by norm_num [Real.rpow_neg]]
        have htp : t ^ ((2 : ℝ) * (2 : ℝ)) * t ^ (-(3 / 2 : ℝ) * (2 : ℝ)) * t⁻¹ = 1 := by
          rw [← Real.rpow_add ht0, ← Real.rpow_neg_one t, ← Real.rpow_add ht0]; norm_num
        calc (1 / 27 : ℝ) = (1 / 27 : ℝ) * 1 := by ring
          _ = _ := by rw [← htp]; ring
      exact heq_id ▸ by gcongr
    have hinf : ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal t ^ (2 : ℝ) *
        Measure.count.decreasingRearrangement (‖g ·‖ₑ) t) ^ (2 : ℝ) *
          (ENNReal.ofReal t)⁻¹ = ∞ := by
      rw [eq_top_iff]
      calc ∞ = ENNReal.ofReal (1 / 27 : ℝ) * volume (Ici (1 : ℝ)) := by
            rw [Real.volume_Ici, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne']
        _ = ∫⁻ _ in Ici (1 : ℝ), ENNReal.ofReal (1 / 27 : ℝ) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ t in Ici (1 : ℝ), _ :=
            lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ici hpt)
        _ ≤ _ := lintegral_mono_set (Ici_subset_Ioi.mpr zero_lt_one)
    rw [hinf, ENNReal.top_rpow_of_pos (by norm_num)]
  exact ⟨hLp, hLor, fun hmem ↦ by rw [memLorentz_iff, hLor] at hmem; exact lt_irrefl ∞ hmem.2⟩

/-- Counterexample refuting `\eqref{q2}` (`oll2024.tex` L690) and `\eqref{jackson1}` (`L578`) at
`θ = 1/3, q = 2, t = 19/20` on `(ℝ, volume)` with `f = 1_{[0, 1)}` (for both `eLpNorm` and
`eLorentzNorm`). -/
theorem printedBigCConst_q2_and_jackson1_counterexample :
    let f : ℝ → ℝ := Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
    (eLpNorm f (ENNReal.ofReal (1 / 3)) volume).toReal = 1 ∧
    (eLorentzNorm f (ENNReal.ofReal (1 / 2)) (ENNReal.ofReal (2 / 3)) volume).toReal =
      (3 / 4 : ℝ) ^ (3 / 2 : ℝ) ∧
    (volume.decreasingRearrangement (‖f ·‖ₑ) (19 / 20)).toReal = 1 ∧
    printedBigCConst (1 / 3) 2 * (eLpNorm f (ENNReal.ofReal (1 / 3)) volume).toReal <
      (19 / 20 : ℝ) ^ (2 : ℝ) * (volume.decreasingRearrangement (‖f ·‖ₑ) (19 / 20)).toReal ∧
    (Real.sin (Real.pi * (1 / 3)) / (Real.pi * (1 / 3))) ^ (1 / (2 * (1 / 3 : ℝ))) *
        (eLpNorm f (ENNReal.ofReal (1 / 3)) volume).toReal <
      (19 / 20 : ℝ) ^ (2 : ℝ) * (volume.decreasingRearrangement (‖f ·‖ₑ) (19 / 20)).toReal ∧
    printedBigCConst (1 / 3) 2 *
        (eLorentzNorm f (ENNReal.ofReal (1 / 2)) (ENNReal.ofReal (2 / 3)) volume).toReal <
      (19 / 20 : ℝ) ^ (2 : ℝ) * (volume.decreasingRearrangement (‖f ·‖ₑ) (19 / 20)).toReal ∧
    (Real.sin (Real.pi * (1 / 3)) / (Real.pi * (1 / 3))) ^ (1 / (2 * (1 / 3 : ℝ))) *
        (eLorentzNorm f (ENNReal.ofReal (1 / 2)) (ENNReal.ofReal (2 / 3)) volume).toReal <
      (19 / 20 : ℝ) ^ (2 : ℝ) * (volume.decreasingRearrangement (‖f ·‖ₑ) (19 / 20)).toReal := by
  intro f
  have hLp : (eLpNorm f (ENNReal.ofReal (1 / 3)) volume).toReal = 1 := by
    rw [eLpNorm_indicator_const measurableSet_Ico.nullMeasurableSet
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top]; simp
  have hLor : (eLorentzNorm f (ENNReal.ofReal (1 / 2)) (ENNReal.ofReal (2 / 3)) volume).toReal =
      (3 / 4 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [eLorentzNorm_indicator (Set.Ico (0 : ℝ) 1) (1 : ℝ)
        (ENNReal.ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top
        (ENNReal.ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top volume,
      Real.volume_Ico, sub_zero, ENNReal.ofReal_one, ENNReal.one_rpow, eNorm_one, mul_one,
      mul_one, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.toReal_ofReal (by positivity)]; norm_num
  have hrearr := indicator_Ico_zero_one_rearrangement (t := 19 / 20) (by norm_num)
  have hBigC : printedBigCConst (1 / 3) 2 = (2 / 3 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [printedBigCConst_apply, sOfTheta_apply, tauOfThetaQ_apply, ite_eq_right_iff.mpr (by simp),
      show (2 : ℝ≥0∞).toReal = 2 by norm_num, printedCConst_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num)]; norm_num [← Real.mul_rpow]
  have hBigC_lt : (2 / 3 : ℝ) ^ (3 / 2 : ℝ) < (19 / 20 : ℝ) ^ (2 : ℝ) :=
    (Real.rpow_lt_rpow_iff (by positivity) (by positivity) zero_lt_two).mp
      (by rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]; norm_num)
  have hSin_pos : 0 < Real.sin (Real.pi * (1 / 3)) / (Real.pi * (1 / 3)) := div_pos
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])) (by positivity)
  have hSin_lt : Real.sin (Real.pi * (1 / 3)) / (Real.pi * (1 / 3)) < Real.sqrt 3 / 2 := by
    rw [mul_one_div, Real.sin_pi_div_three, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hSin_pow_lt : (Real.sin (Real.pi * (1 / 3)) / (Real.pi * (1 / 3))) ^
      (1 / (2 * (1 / 3 : ℝ))) < (19 / 20 : ℝ) ^ (2 : ℝ) := by
    have hsq : ((Real.sqrt 3 / 2) ^ (3 / 2 : ℝ)) ^ (2 : ℝ) <
        ((19 / 20 : ℝ) ^ (2 : ℝ)) ^ (2 : ℝ) := by
      rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num)]
      norm_num [show (3 : ℝ) = ((3 : ℕ) : ℝ) by rfl, Real.rpow_natCast]
      have hsqrt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      nlinarith [sq_nonneg (Real.sqrt 3), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [show 1 / (2 * (1 / 3 : ℝ)) = 3 / 2 by norm_num]
    exact (Real.rpow_lt_rpow hSin_pos.le hSin_lt (by norm_num)).trans
      ((Real.rpow_lt_rpow_iff (by positivity) (by positivity) zero_lt_two).mp hsq)
  have hLor_lt_one : (3 / 4 : ℝ) ^ (3 / 2 : ℝ) < 1 := Real.rpow_lt_one (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨hLp, hLor, hrearr, by rw [hLp, hrearr, hBigC]; simpa using hBigC_lt,
    by rw [hLp, hrearr]; simpa using hSin_pow_lt,
    by rw [hLor, hrearr, hBigC, mul_one]; exact (mul_lt_of_lt_one_right (by positivity)
      hLor_lt_one).trans hBigC_lt,
    by rw [hLor, hrearr, mul_one]; exact (mul_lt_of_lt_one_right
      (Real.rpow_pos_of_pos hSin_pos _) hLor_lt_one).trans hSin_pow_lt⟩

/-- Counterexample refuting the introduction sign errors in `\eqref{jackson}` (`oll2024.tex` L110,
`t^s` instead of `t^{-s}`) and `\eqref{bernstein}` (`L115`, `t^{-s}` instead of `t^s`) on
`(ℝ, volume)` at `s = 1, τ = 1, t = 1/10`, `f = 1_{[0, 1)}`. -/
theorem intro_jackson_wrong_exponent_sign_counterexample :
    let f : ℝ → ℝ := Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
    (volume.decreasingRearrangement (‖f ·‖ₑ) (1 / 10)).toReal = 1 ∧
    (eLpNorm f 1 volume).toReal = 1 ∧
    (1 / 10 : ℝ) ^ (1 : ℝ) * 2 ^ ((1 + 1 : ℝ) / 2) * printedCConst 1 1 *
        (eLpNorm f 1 volume).toReal <
      (volume.decreasingRearrangement (‖f ·‖ₑ) (1 / 10)).toReal ∧
    printedCConst 1 1 * (eLpNorm f 1 volume).toReal <
      (1 / 10 : ℝ) ^ (-1 : ℝ) * 2 ^ (-((1 + 1 : ℝ) / 2)) *
        (volume.decreasingRearrangement (‖f ·‖ₑ) (1 / 10)).toReal := by
  intro f
  have hrearr := indicator_Ico_zero_one_rearrangement (t := 1 / 10) (by norm_num)
  have hLp : (eLpNorm f 1 volume).toReal = 1 := by
    rw [eLpNorm_indicator_const measurableSet_Ico.nullMeasurableSet one_ne_zero
      ENNReal.one_ne_top]; simp
  have hc : printedCConst 1 1 = 1 / 4 := by rw [printedCConst_apply]; simp; norm_num
  refine ⟨hrearr, hLp, ?_, ?_⟩ <;> (rw [hrearr, hLp, hc]; norm_num)

/-- Direct Lebesgue counterexample on `(ℝ, volume)` refuting `\eqref{l1}` (`oll2024.tex` L119,
L695): `f = 1_{[0, 1)}` lies in `L¹(ℝ)` with `∫ |f| = 1`, yet at `t = 3/4` we have
`(2 / (π · (3/4))) * ∫ |f| = 8 / (3π) < 1 = f*(3/4)`. -/
theorem chebyshev_l1_two_div_pi_counterexample :
    let f : ℝ → ℝ := Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
    Integrable f (volume : Measure ℝ) ∧
    (∫ x : ℝ, |f x| ∂volume) = 1 ∧
    (volume.decreasingRearrangement (‖f ·‖ₑ) (3 / 4)).toReal = 1 ∧
    (2 / (Real.pi * (3 / 4))) * (∫ x : ℝ, |f x| ∂volume) <
      (volume.decreasingRearrangement (‖f ·‖ₑ) (3 / 4)).toReal := by
  intro f
  have hf_int : Integrable f (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (hs := by simp))
  have habs : (fun x : ℝ ↦ |f x|) = Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) := by
    ext x; by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;> simp [f, hx]
  have hint : (∫ x : ℝ, |f x| ∂volume) = 1 := by
    rw [habs, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  have hrearr := indicator_Ico_zero_one_rearrangement (t := 3 / 4) (by norm_num)
  have hlt : 2 / (Real.pi * (3 / 4)) * (∫ x : ℝ, |f x| ∂volume) <
      (volume.decreasingRearrangement (‖f ·‖ₑ) (3 / 4)).toReal := by
    rw [hint, hrearr, mul_one, show 2 / (Real.pi * (3 / 4)) = 8 / (3 * Real.pi) by ring,
      div_lt_one (by positivity)]
    linarith [Real.pi_gt_three]
  exact ⟨hf_int, hint, hrearr, hlt⟩

/-! ### (E7) Example 3 `\eqref{spectrum}` (`oll2024.tex` L854, L870) `2 / (π t)` failure -/

/-- Counterexample refuting both the quadratic-form bound (`oll2024.tex` L854) and the
operator-valued bound (`oll2024.tex` L870) with `2 / (π t)` on `A = 0 : ℂ →ₗ.[ℂ] ℂ`, `ψ = 1`,
`f = 1`, `t = 3/4`. -/
theorem spectral_chebyshev_two_div_pi_counterexample :
    let A : ℂ →ₗ.[ℂ] ℂ := 0
    let P := A.spectralPVM LinearPMap.isSelfAdjoint_zero
    let μ := P.diag (1 : ℂ)
    let f : ℝ → ℝ := fun _ ↦ 1
    (2 / (Real.pi * (3 / 4))) * (∫ r : ℝ, |f r| ∂μ) <
      (μ.decreasingRearrangement (‖f ·‖ₑ) (3 / 4)).toReal ∧
    (2 / (Real.pi * (3 / 4))) * ‖P.integral (1 : BoundedBorelFunction ℝ)‖ <
      (μ.decreasingRearrangement (‖f ·‖ₑ) (3 / 4)).toReal ∧
    (2 / (Real.pi * (3 / 4))) * ‖P.integral (1 : BoundedBorelFunction ℝ)‖ <
      (μ.decreasingRearrangement
        (‖spectralOpValued (H := ℂ) (1 : BoundedBorelFunction ℝ) ·‖ₑ) (3 / 4)).toReal := by
  intro A P μ f; obtain ⟨h1, h2⟩ := spectral_chebyshev_two_div_pi_lt_witness
  have heq : (‖spectralOpValued (H := ℂ) (1 : BoundedBorelFunction ℝ) ·‖ₑ) = (‖f ·‖ₑ) := by
    ext r; rw [spectralOpValued_apply, BoundedBorelFunction.coe_one, Pi.one_apply, one_smul,
      ← ofReal_norm, ContinuousLinearMap.norm_id, ENNReal.ofReal_one]; simp [f]
  exact ⟨h1, h2, by rwa [heq]⟩

/-! ### (E8) Example 1 (`L762`) non-homogeneity & Example 2 (`L785`, `L803`) `deg 1 = 0` -/

/-- Counterexample refuting homogeneity of the printed formula `oll2024.tex` L762 on
`ExpTypeSpace 1 2`. -/
theorem expType_printed_non_homogeneous_counterexample :
    ∃ g : ExpTypeSpace 1 2, 0 < expTypeRadius g ∧
      printedExpTypeQuasiNorm ((2 : ℕ) • g) ≠ 2 * printedExpTypeQuasiNorm g ∧
      printedExpTypeQuasiNorm ((2 : ℂ) • g) ≠ ‖(2 : ℂ)‖ * printedExpTypeQuasiNorm g := by
  obtain ⟨g, hg⟩ := exists_expTypeRadius_pos (d := 1) one_pos (p := 2) (by simp)
  have h2n := printedExpTypeQuasiNorm_not_homogeneous g hg
  exact ⟨g, hg, h2n, by
    simpa [show (2 : ℕ) • g = (2 : ℂ) • g by ext1; simp [two_smul], Complex.norm_ofNat] using h2n⟩

/-- AddSubgroup `⋃ N : ℕ, (AddCircle.trigPolySubspace 1 N).toAddSubgroup` inside
`C(UnitAddCircle, ℂ)` used in Example 2 (`oll2024.tex` L785, L803). -/
def trigPolyCounterexampleSubgroup : AddSubgroup C(UnitAddCircle, ℂ) where
  carrier := ⋃ N : ℕ, ((AddCircle.trigPolySubspace 1 N).toAddSubgroup : Set C(UnitAddCircle, ℂ))
  zero_mem' := mem_iUnion.mpr ⟨0, (AddCircle.trigPolySubspace 1 0).zero_mem⟩
  add_mem' := fun {f g} hf hg ↦ by
    rcases mem_iUnion.mp hf with ⟨M, hf⟩; rcases mem_iUnion.mp hg with ⟨N, hg⟩
    exact mem_iUnion.mpr ⟨max M N, (AddCircle.trigPolySubspace 1 (max M N)).add_mem
      (AddCircle.trigPolySubspace_mono (le_max_left M N) hf)
      (AddCircle.trigPolySubspace_mono (le_max_right M N) hg)⟩
  neg_mem' := fun {f} hf ↦ by
    rcases mem_iUnion.mp hf with ⟨N, hf⟩
    exact mem_iUnion.mpr ⟨N, (AddCircle.trigPolySubspace 1 N).neg_mem hf⟩

/-- Trigonometric polynomials on `UnitAddCircle` equipped with the unshifted degree
`sInf {N : ℕ | P ∈ trigPolySubspace 1 N}`. -/
@[ext]
structure TrigPolyDegCounterexample where
  /-- Underlying continuous periodic function. -/
  toContinuousMap : C(UnitAddCircle, ℂ)
  /-- Membership in `trigPolyCounterexampleSubgroup`. -/
  mem : toContinuousMap ∈ trigPolyCounterexampleSubgroup

namespace TrigPolyDegCounterexample

instance : Zero TrigPolyDegCounterexample := ⟨⟨0, trigPolyCounterexampleSubgroup.zero_mem⟩⟩
instance : Add TrigPolyDegCounterexample := ⟨fun P Q ↦ ⟨P.1 + Q.1, add_mem P.2 Q.2⟩⟩
instance : Neg TrigPolyDegCounterexample := ⟨fun P ↦ ⟨-P.1, neg_mem P.2⟩⟩
instance : Sub TrigPolyDegCounterexample := ⟨fun P Q ↦ ⟨P.1 - Q.1, sub_mem P.2 Q.2⟩⟩
instance : SMul ℕ TrigPolyDegCounterexample := ⟨fun n P ↦ ⟨n • P.1, nsmul_mem P.2 n⟩⟩
instance : SMul ℤ TrigPolyDegCounterexample := ⟨fun n P ↦ ⟨n • P.1, zsmul_mem P.2 n⟩⟩
instance : AddCommGroup TrigPolyDegCounterexample :=
  Function.Injective.addCommGroup toContinuousMap (fun _ _ ↦ TrigPolyDegCounterexample.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance : Norm TrigPolyDegCounterexample :=
  ⟨fun P ↦ ((sInf {N : ℕ | P.toContinuousMap ∈ AddCircle.trigPolySubspace 1 N} : ℕ) : ℝ)⟩

theorem norm_def (P : TrigPolyDegCounterexample) :
    ‖P‖ = ((sInf {N : ℕ | P.toContinuousMap ∈ AddCircle.trigPolySubspace 1 N} : ℕ) : ℝ) := rfl

end TrigPolyDegCounterexample

/-- Refutation of `|a₀|_0 = Deg a₀` as a quasi-norm in Example 2 (`oll2024.tex` L785, L803):
the nonzero constant `1` has degree `0`, so `TrigPolyDegCounterexample` is not a `K`-quasi-normed
Abelian group for **any** `K : ℝ`. -/
theorem trigPoly_deg_one_eq_zero_counterexample :
    (1 : C(UnitAddCircle, ℂ)) ≠ 0 ∧ (1 : C(UnitAddCircle, ℂ)) ∈ AddCircle.trigPolySubspace 1 0 ∧
    (∃ oneP : TrigPolyDegCounterexample, oneP.toContinuousMap = 1 ∧ oneP ≠ 0 ∧ ‖oneP‖ = 0) ∧
    ∀ K : ℝ, ¬ NormedSpace.IsQuasiNormedGroup TrigPolyDegCounterexample K := by
  have h1_ne : (1 : C(UnitAddCircle, ℂ)) ≠ 0 :=
    fun h ↦ by simpa using congrArg (fun f : C(UnitAddCircle, ℂ) ↦ f 0) h
  have h1_mem := AddCircle.one_mem_trigPolySubspace 1 0
  let oneP : TrigPolyDegCounterexample := ⟨1, mem_iUnion.mpr ⟨0, h1_mem⟩⟩
  have honeP_ne : oneP ≠ 0 := fun h ↦ h1_ne (congrArg TrigPolyDegCounterexample.toContinuousMap h)
  have honeP_norm : ‖oneP‖ = 0 := by
    rw [TrigPolyDegCounterexample.norm_def, Nat.eq_zero_of_le_zero (Nat.sInf_le h1_mem)]; simp
  exact ⟨h1_ne, h1_mem, ⟨oneP, rfl, honeP_ne, honeP_norm⟩,
    fun K hQ ↦ honeP_ne ((hQ.norm_eq_zero oneP).mp honeP_norm)⟩

end Papers.arxiv_2405_09775
