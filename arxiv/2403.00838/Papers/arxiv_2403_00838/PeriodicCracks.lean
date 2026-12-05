module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy J. Healey, Roberto Paroni, Phoebus
   Rosakis, "Sharp-interface limits for brittle fracture via the inverse-deformation
   formulation", arXiv:2403.00838, https://arxiv.org/abs/2403.00838. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00838.SharpInterfaceDefs
import all Papers.arxiv_2403_00838.SharpInterfaceDefs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Energy-Minimizing Periodic Crack Configurations (Section 4)

This module formalizes Section 4 (lines 766–1222) of Healey, Paroni, and Rosakis
(`arXiv:2403.00838`), determining the global minimizers of the sharp-interface elastic-foundation
functional `V[h]` (`\label{eq11}`) for every stretch `λ ≥ 1`:

* **Unbroken regime (`λ = 1`)**: `h(y) = y` attains the global minimum `V = 0`, and every
  minimizer satisfies `h' = 1` a.e. (`foundation_limit_minimizer_eq_one`).
* **Fracture onset (`λ > 1`)**: every finite-energy configuration `h` has `#D(h') ≥ 1` and
  `V[h] > C_{W*}` (`jumpCount_pos_of_sharpFoundationEnergy_lt_top`).
* **Partial-segment building blocks (`\label{eq12}`–`\label{eq13}`)**: the elementary single-jump
  profiles `h_{(1)}` and `h_{(2)}` on `[0, ℓ]` both carry foundation integral
  `(μ (λ - 1)² / (6 λ³)) ℓ³`.
* **Alternating `n`-segment configurations (`\label{eq16}`–`\label{eq17}`)**: alternating
  sequences of `h_{(1)}` and `h_{(2)}` on `n` equal segments of length `ℓ = λ / n` have exact jump
  count `n` and energy `V_n = n C_{W*} + μ (λ - 1)² / (6 n²)`.
* **Global lower bound and Theorem 4 (`\label{nlambda}`)**: every `h ∈ H¹(0, λ)` with `V[h] < ∞`
  and `n = #D(h')` satisfies `V_n ≤ V[h]`, so the two equal-length alternating configurations with
  `n = ⟦(μ (λ - 1)² / (3 C_{W*}))^{1/3}⟧` globally minimize `V`.
* **Monotonicity and Lennard-Jones example**: `n(λ)` is monotone increasing in `λ > 1`, and for
  `W*(H) = H(1 - H)²`, `μ = 200`, `λ = 3/2`, the optimal crack count is `n = 4`.

## Main declarations

* `Papers.«arxiv-2403.00838».foundation_limit_minimizer_eq_one`: global optimality of `h(y) = y` at
  `λ = 1`.
* `Papers.«arxiv-2403.00838».jumpCount_pos_of_sharpFoundationEnergy_lt_top`: necessity of at least
  one crack for `λ > 1`.
* `Papers.«arxiv-2403.00838».segmentTemplateOne`, `Papers.«arxiv-2403.00838».segmentTemplateTwo`,
  `Papers.«arxiv-2403.00838».segmentTemplate_energy`: building blocks (`\label{eq12}`) and energy
  formula (`\label{eq13}`).
* `Papers.«arxiv-2403.00838».alternatingConfigOne`,
  `Papers.«arxiv-2403.00838».alternatingConfigTwo`, `Papers.«arxiv-2403.00838».equalLengthEnergy`:
  equal-length `n`-segment crack configurations and energy `V_n` (`\label{eq17}`).
* `Papers.«arxiv-2403.00838».sharpFoundationEnergy_ge_equalLengthEnergy`: sharp lower bound
  `V_{#D(h')} ≤ V[h]`.
* `Papers.«arxiv-2403.00838».crackCountRounding`, `Papers.«arxiv-2403.00838».optimalCrackCount`,
  `Papers.«arxiv-2403.00838».theorem_4_minimizing_configurations`,
  `Papers.«arxiv-2403.00838».optimalCrackCount_mono`,
  `Papers.«arxiv-2403.00838».lennardJones_example_crack_count_four`: rounding operator `⟦x⟧`,
  optimal crack count (`\label{nlambda}`), Theorem 4, monotonicity, and Lennard-Jones benchmark.

## Source correspondence

In `paper_jmps_5.tex`:
* Section 4, lines 768–773: `foundation_limit_minimizer_eq_one`,
  `jumpCount_pos_of_sharpFoundationEnergy_lt_top`.
* Section 4, `\label{eq12}` and `\label{eq13}` (lines 778–864): `segmentTemplateOne`,
  `segmentTemplateTwo`, `segmentTemplate_energy`.
* Section 4, `\label{eq16}` and `\label{eq17}` (lines 954–979): `alternatingConfigOne`,
  `alternatingConfigTwo`, `equalLengthEnergy`, `alternatingPartitionEnergy_eq`.
* Section 4, lines 981–1001 (`\label{nlambda}`): `crackCountRounding`, `optimalCrackCount`,
  `theorem_4_minimizing_configurations`.
* Section 4, lines 1003–1018 and 1213–1220: `lennardJones_example_crack_count_four`,
  `optimalCrackCount_mono`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2403_00838

/-! ### `H¹(0, λ)` Primitive Constructor and Integral Helpers -/

private abbrev IsAdmissibleSharpFoundation {lam : ℝ} (hlam : 0 < lam) (h : H1Interval lam) : Prop :=
  IsPiecewiseAffineOnInterval lam h ∧
  (∀ᵐ y ∂volume.restrict (Ioo 0 lam),
    TauCeti.W1p.gradient h y = 0 ∨ TauCeti.W1p.gradient h y = 1) ∧
  TauCeti.W1p.intervalRepresentativeL hlam h ⟨0, ⟨le_rfl, hlam.le⟩⟩ = 0 ∧
  TauCeti.W1p.intervalRepresentativeL hlam h ⟨lam, ⟨hlam.le, le_rfl⟩⟩ = 1

private lemma sharpFoundationEnergy_eval (W : ℝ → ℝ) (mu lam : ℝ) (hlam : 0 < lam)
    (h : H1Interval lam) :
    sharpFoundationEnergy W mu lam hlam h =
      (by classical exact if IsPiecewiseAffineOnInterval lam h ∧
        (∀ᵐ y ∂volume.restrict (Ioo 0 lam),
          TauCeti.W1p.gradient h y = 0 ∨ TauCeti.W1p.gradient h y = 1) ∧
        TauCeti.W1p.intervalRepresentativeL hlam h ⟨0, ⟨le_rfl, hlam.le⟩⟩ = 0 ∧
        TauCeti.W1p.intervalRepresentativeL hlam h ⟨lam, ⟨hlam.le, le_rfl⟩⟩ = 1 then
        ((surfaceEnergyConst W * (jumpCount lam (TauCeti.W1p.gradient h) : ℝ) +
          (mu / 2) * ∫ y in (0 : ℝ)..lam,
            TauCeti.W1p.gradient h y * (y - lam * TauCeti.W1p.value h y) ^ 2 : ℝ) : EReal)
      else ⊤) := rfl

private lemma sharpFoundationEnergy_eq_of_adm (W : ℝ → ℝ) (mu lam : ℝ) (hlam : 0 < lam)
    (h : H1Interval lam) (hadm : IsAdmissibleSharpFoundation hlam h) :
    sharpFoundationEnergy W mu lam hlam h =
      ((surfaceEnergyConst W * (jumpCount lam (TauCeti.W1p.gradient h) : ℝ) +
        (mu / 2) * ∫ y in (0 : ℝ)..lam,
          TauCeti.W1p.gradient h y * (y - lam * TauCeti.W1p.value h y) ^ 2 : ℝ) : EReal) := by
  rw [sharpFoundationEnergy_eval]; split_ifs with h'
  · rfl
  · exact absurd hadm h'

private lemma sharpFoundationEnergy_eq_top_of_not_adm (W : ℝ → ℝ) (mu lam : ℝ) (hlam : 0 < lam)
    (h : H1Interval lam) (hnadm : ¬IsAdmissibleSharpFoundation hlam h) :
    sharpFoundationEnergy W mu lam hlam h = ⊤ := by
  rw [sharpFoundationEnergy_eval]; split_ifs with h'
  · exact absurd h' hnadm
  · rfl

private lemma sharpFoundationEnergy_lt_top_iff (W : ℝ → ℝ) (mu lam : ℝ) (hlam : 0 < lam)
    (h : H1Interval lam) :
    sharpFoundationEnergy W mu lam hlam h < ⊤ ↔ IsAdmissibleSharpFoundation hlam h := by
  rw [sharpFoundationEnergy_eval]; split_ifs with h'
  · exact ⟨fun _ ↦ h', fun _ ↦ EReal.coe_lt_top _⟩
  · exact ⟨fun htop ↦ absurd htop (lt_irrefl _), fun hadm ↦ absurd hadm h'⟩

/-- Existence of an `H¹(0, λ)` primitive `h(t) = c + ∫_0^t g'(s) ds` for any `g' ∈ L²(0, λ)`. -/
theorem exists_h1_of_grad {lam : ℝ} (hlam : 0 < lam) {g' : ℝ → ℝ}
    (hg'_mem : MemLp g' 2 (volume.restrict (Ioo 0 lam))) (c : ℝ) :
    ∃ h : H1Interval lam,
      (TauCeti.W1p.value h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)]
        (fun t ↦ c + ∫ s in (0 : ℝ)..t, g' s) ∧
      (TauCeti.W1p.gradient h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] g' ∧
      ∀ t : Icc 0 lam,
        TauCeti.W1p.intervalRepresentativeL hlam h t = c + ∫ s in (0 : ℝ)..t.1, g' s := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 lam)) := ⟨by simp⟩
  have hg'_int : IntegrableOn g' (Ioo 0 lam) volume := hg'_mem.integrable one_le_two
  let g : ℝ → ℝ := fun t ↦ c + ∫ s in (0 : ℝ)..t, g' s
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩ g g' 1 :=
    ((TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo 0 lam, isOpen_Ioo⟩)
      (v := (1 : ℝ)) c).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hg'_int)).congr_ae_deriv
      (EventuallyEq.of_eq (zero_add g'))
  have hint_ab : IntervalIntegrable g' volume 0 lam :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hlam.le).2 hg'_int
  have hg_cont : ContinuousOn g (Icc 0 lam) := by
    have hp := intervalIntegral.continuousOn_primitive_interval' hint_ab
      (by rw [uIcc_of_le hlam.le]; exact left_mem_Icc.mpr hlam.le)
    rw [uIcc_of_le hlam.le] at hp; exact continuousOn_const.add hp
  have hg_mem : MemLp g 2 (volume.restrict (Ioo 0 lam)) :=
    hg_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hF : TauCeti.HasWeakFDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩ g
      (fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g' x)) :=
    TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ by
      have hv := hweak.smul_direction v; simp only [smul_eq_mul, mul_one] at hv
      exact hv.congr_ae_deriv (Eventually.of_forall fun x ↦ by simp [Pi.smul_apply, smul_eq_mul])
  obtain ⟨h, hval, hgrad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hg_mem
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).comp_memLp' hg'_mem) hF
  have hgrad' : (TauCeti.W1p.gradient h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] g' := by
    filter_upwards [hgrad] with x hx
    rw [hx, (InnerProductSpace.toDual ℝ ℝ).symm_apply_eq]; ext; simp [mul_comm]
  let gMap : C(Icc 0 lam, ℝ) := ⟨fun t : Icc 0 lam ↦ g t.1, hg_cont.domRestrict⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL hlam h = gMap := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem hlam.le (Ioo_subset_Icc_self htI)]; rfl
  refine ⟨h, hval, hgrad', fun t ↦ ?_⟩; rw [hrep]; rfl

private lemma integral_gradient_eq_sub_rep {lam : ℝ} (hlam : 0 < lam) (h : H1Interval lam)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hblam : b ≤ lam) :
    ∫ y in Ioo a b, TauCeti.W1p.gradient h y =
      TauCeti.W1p.intervalRepresentativeL hlam h ⟨b, ⟨ha0.trans hab, hblam⟩⟩ -
        TauCeti.W1p.intervalRepresentativeL hlam h ⟨a, ⟨ha0, hab.trans hblam⟩⟩ := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hlam h
    ⟨a, ⟨ha0, hab.trans hblam⟩⟩ ⟨b, ⟨ha0.trans hab, hblam⟩⟩
  rwa [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc

private lemma intervalIntegrable_foundation_of_binary {lam : ℝ} (hlam : 0 < lam)
    (h : H1Interval lam)
    (hbin : ∀ᵐ y ∂volume.restrict (Ioo 0 lam),
      TauCeti.W1p.gradient h y = 0 ∨ TauCeti.W1p.gradient h y = 1) :
    IntervalIntegrable (fun y : ℝ ↦
      TauCeti.W1p.gradient h y *
        (y - lam * TauCeti.W1p.intervalRepresentativeL hlam h (projIcc 0 lam hlam.le y)) ^ 2)
      volume 0 lam := by
  let rep : ℝ → ℝ := fun y ↦
    TauCeti.W1p.intervalRepresentativeL hlam h (projIcc 0 lam hlam.le y)
  have hrep_cont : Continuous rep :=
    (TauCeti.W1p.intervalRepresentativeL hlam h).continuous.comp continuous_projIcc
  have hdom : IntegrableOn (fun y ↦ 1 * (y - lam * rep y) ^ 2) (Ioc 0 lam) volume :=
    ((continuous_const.mul ((continuous_id.sub (continuous_const.mul hrep_cont)).pow 2))
      |>.continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmeas : AEStronglyMeasurable
      (fun y ↦ TauCeti.W1p.gradient h y * (y - lam * rep y) ^ 2) (volume.restrict (Ioc 0 lam)) := by
    have hg_m : AEStronglyMeasurable (TauCeti.W1p.gradient h : ℝ → ℝ)
        (volume.restrict (Ioc 0 lam)) := by
      rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
      exact Lp.aestronglyMeasurable (TauCeti.W1p.gradient h)
    exact hg_m.mul ((continuous_id.aestronglyMeasurable.sub
      (hrep_cont.aestronglyMeasurable.const_mul lam)).pow 2)
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hlam.le).2 (hdom.mono' hmeas ?_)
  rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc.symm]
  filter_upwards [hbin] with y hy1
  rw [Real.norm_eq_abs, abs_mul, abs_sq]
  have hgrad_le : |TauCeti.W1p.gradient h y| ≤ 1 := by
    rcases hy1 with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  exact mul_le_mul_of_nonneg_right hgrad_le (sq_nonneg _)

private lemma integral_split_at {G : ℝ → ℝ} {a c b : ℝ} (hG : IntervalIntegrable G volume a b)
    (hac : a ≤ c) (hcb : c ≤ b) :
    (∫ x in a..c, G x) + (∫ x in c..b, G x) = ∫ x in a..b, G x :=
  intervalIntegral.integral_add_adjacent_intervals
    (hG.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨hac, hcb⟩)))
    (hG.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ⟨hac, hcb⟩) right_mem_uIcc))

private lemma intervalIntegrable_ite_lt {a b c : ℝ} {f₁ f₂ : ℝ → ℝ} (hab : a ≤ b)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    IntervalIntegrable (fun y : ℝ ↦ if y < c then f₁ y else f₂ y) volume a b := by
  have hmeas : Measurable (fun y : ℝ ↦ if y < c then f₁ y else f₂ y) :=
    Measurable.ite measurableSet_Iio hf₁.measurable hf₂.measurable
  have hdom : IntegrableOn (fun y ↦ ‖f₁ y‖ + ‖f₂ y‖) (Ioc a b) volume :=
    ((hf₁.norm.add hf₂.norm).continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    (hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_))
  rw [Real.norm_eq_abs]; split_ifs
  · exact le_add_of_le_of_nonneg le_rfl (norm_nonneg _)
  · exact le_add_of_nonneg_of_le (norm_nonneg _) le_rfl

private lemma integral_ite_lt_left_fn {a b c : ℝ} {f₁ f₂ : ℝ → ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ x in a..b, (if x < c then f₁ x else f₂ x) = ∫ x in a..b, f₁ x :=
  intervalIntegral.integral_congr_ae (by
    filter_upwards [volume.ae_ne c] with x hne hx; rw [uIoc_of_le hab] at hx
    exact ite_eq_left_iff.mpr (fun h ↦ absurd (lt_of_le_of_ne (hx.2.trans hbc) hne) h))

private lemma integral_ite_lt_right_fn {a b c : ℝ} {f₁ f₂ : ℝ → ℝ} (hac : c ≤ a) (hab : a ≤ b) :
    ∫ x in a..b, (if x < c then f₁ x else f₂ x) = ∫ x in a..b, f₂ x :=
  intervalIntegral.integral_congr_ae (by
    filter_upwards with x hx; rw [uIoc_of_le hab] at hx
    exact ite_eq_right_iff.mpr (fun h ↦ absurd (hac.trans_lt hx.1) (not_lt.mpr h.le)))

private lemma integral_ite_lt_left {a b c v₁ v₂ : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ x in a..b, (if x < c then v₁ else v₂) = v₁ * (b - a) :=
  (integral_ite_lt_left_fn hab hbc).trans (by simp [mul_comm])

private lemma integral_ite_lt {a b c v₁ v₂ : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    ∫ x in a..b, (if x < c then v₁ else v₂) = v₁ * (c - a) + v₂ * (b - c) := by
  rw [← integral_split_at (intervalIntegrable_ite_lt (hac.trans hcb) continuous_const
    continuous_const) hac hcb, integral_ite_lt_left_fn hac le_rfl,
    integral_ite_lt_right_fn le_rfl hcb]; simp [mul_comm]

private lemma integral_sq_affine (a b α β : ℝ) :
    ∫ y in a..b, (α - β * (y - a)) ^ 2 =
      (b - a) * (α - β * (b - a) / 2) ^ 2 + ((b - a) ^ 3 * β ^ 2) / 12 := by
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun t : ℝ ↦ (α - β * t) ^ 2) a (a := a) (b := b)
  rw [sub_self, show (fun t : ℝ ↦ (α - β * t) ^ 2) =
      fun t : ℝ ↦ α ^ 2 - (2 * α * β) * t + β ^ 2 * t ^ 2 from funext fun t ↦ by ring,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t : ℝ ↦ α ^ 2 - (2 * α * β) * t).intervalIntegrable 0 (b - a))
      ((by fun_prop : Continuous fun t : ℝ ↦ β ^ 2 * t ^ 2).intervalIntegrable 0 (b - a)),
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 (b - a))
      ((by fun_prop : Continuous fun t : ℝ ↦ (2 * α * β) * t).intervalIntegrable 0 (b - a)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow] at hshift
  rw [hshift]; norm_num; ring

private lemma integral_sq_affine_ge {a b α β : ℝ} (hab : a ≤ b) :
    ((b - a) ^ 3 * β ^ 2) / 12 ≤ ∫ y in a..b, (α - β * (y - a)) ^ 2 := by
  rw [integral_sq_affine]; nlinarith [sub_nonneg.mpr hab, sq_nonneg (α - β * (b - a) / 2)]

private lemma integral_sq_affine_boundary {a b α β : ℝ} (hcase : α = 0 ∨ α = β * (b - a)) :
    ∫ y in a..b, (α - β * (y - a)) ^ 2 = ((b - a) ^ 3 * β ^ 2) / 3 := by
  rw [integral_sq_affine]; rcases hcase with rfl | rfl <;> ring

private lemma integral_sum_partition {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (hs0 : s 0 = 0) {lam : ℝ} (hsm : s (Fin.last m) = lam) {G : ℝ → ℝ}
    (hG_int : IntervalIntegrable G volume 0 lam) :
    ∫ y in (0 : ℝ)..lam, G y = ∑ i : Fin m, ∫ y in (s i.castSucc)..(s i.succ), G y := by
  subst hsm; induction m with
  | zero => simp [hs0]
  | succ m' ih =>
    have h1 : 0 ≤ s (Fin.last m').castSucc := hs0 ▸ hs.monotone (Fin.zero_le _)
    have h2 : s (Fin.last m').castSucc ≤ s (Fin.last (m' + 1)) := hs.monotone (Fin.le_last _)
    rw [← integral_split_at hG_int h1 h2,
      ih (fun a b hab ↦ hs (Fin.castSucc_lt_castSucc_iff.mpr hab)) hs0
        (hG_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨h1, h2⟩))),
      Fin.sum_univ_castSucc]; rfl

private lemma exists_cell_of_partition {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : StrictMono t)
    {y : ℝ} (hy0 : t 0 < y) (hym : y < t (Fin.last m)) (hnot : ∀ j : Fin (m + 1), y ≠ t j) :
    ∃ i : Fin m, y ∈ Ioo (t i.castSucc) (t i.succ) := by
  induction m with
  | zero => exfalso; change t (Fin.last 0) < y at hy0; linarith
  | succ m' ih =>
    let last' : Fin (m' + 1) := Fin.last m'
    by_cases hlt : y < t last'.castSucc
    · obtain ⟨i', hi'⟩ := ih (fun a b hab ↦ ht (Fin.castSucc_lt_castSucc_iff.mpr hab))
        hy0 hlt (fun j ↦ hnot j.castSucc)
      exact ⟨i'.castSucc, hi'⟩
    · exact ⟨last', ⟨lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (hnot last'.castSucc)),
        (Fin.succ_last m') ▸ hym⟩⟩

private lemma ae_eq_of_cells {lam : ℝ} {u v : ℝ → ℝ}
    {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : StrictMono t) (ht0 : t 0 = 0) (htm : t (Fin.last m) = lam)
    (hcell : ∀ i : Fin m, u =ᵐ[volume.restrict (Ioo (t i.castSucc) (t i.succ))] v) :
    u =ᵐ[volume.restrict (Ioo 0 lam)] v := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  have hall : ∀ᵐ y ∂volume, ∀ i : Fin m, y ∈ Ioo (t i.castSucc) (t i.succ) → u y = v y := by
    rw [ae_all_iff]; intro i; exact (ae_restrict_iff' measurableSet_Ioo).1 (hcell i)
  have hnot_bp : ∀ᵐ y ∂volume, ∀ j : Fin (m + 1), y ≠ t j := by
    rw [ae_all_iff]; intro j; exact volume.ae_ne (t j)
  filter_upwards [hall, hnot_bp] with y hy_cell hy_bp hyI
  obtain ⟨i, hi⟩ := exists_cell_of_partition ht (ht0 ▸ hyI.1) (htm ▸ hyI.2) hy_bp
  exact hy_cell i hi

private lemma ae_const_of_jumpCount_eq_zero_and_endpoints {lam : ℝ} (hlam : 0 < lam)
    {h : H1Interval lam} (hpa : IsPiecewiseAffineOnInterval lam h)
    (hjump : jumpCount lam (TauCeti.W1p.gradient h) = 0)
    (hbc0 : TauCeti.W1p.intervalRepresentativeL hlam h ⟨0, ⟨le_rfl, hlam.le⟩⟩ = 0)
    (hbc1 : TauCeti.W1p.intervalRepresentativeL hlam h ⟨lam, ⟨hlam.le, le_rfl⟩⟩ = 1) :
    (TauCeti.W1p.gradient h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] fun _ ↦ 1 / lam := by
  obtain ⟨m, t, c, hm, ht, ht0, htm, hu⟩ := hpa
  have hemp : jumpSet lam (TauCeti.W1p.gradient h) = ∅ :=
    (Set.ncard_eq_zero ((Set.toFinite _).subset
      (jumpSet_subset_interior_breakpoints ht ht0 htm hu))).mp hjump
  have hadj : ∀ i : Fin (m - 1), c ⟨i.1, by omega⟩ = c ⟨i.1 + 1, by omega⟩ := fun i ↦ by
    by_contra hne; have hmem := mem_jumpSet_of_adjacent_ne ht ht0 htm hu i hne
    rw [hemp] at hmem; exact hmem
  have hconst : ∀ i : Fin m, c i = c ⟨0, hm⟩ := fun ⟨k, hk⟩ ↦ by
    induction k with
    | zero => rfl
    | succ k' ih => exact (hadj ⟨k', by omega⟩).symm.trans (ih (Nat.lt_of_succ_lt hk))
  have hc : (TauCeti.W1p.gradient h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] fun _ ↦ c ⟨0, hm⟩ :=
    ae_eq_of_cells ht ht0 htm fun i ↦ by filter_upwards [hu i] with y hy; rw [hy, hconst i]
  have hftc := integral_gradient_eq_sub_rep hlam h le_rfl hlam.le le_rfl
  rw [hbc0, hbc1, sub_zero, integral_congr_ae hc, setIntegral_const, measureReal_def,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hlam.le, smul_eq_mul] at hftc
  have hceq : c ⟨0, hm⟩ = 1 / lam := by field_simp [hlam.ne']; linarith
  filter_upwards [hc] with y hy; rw [hy, hceq]

private lemma exists_reduced_partition {lam : ℝ} {u : ℝ → ℝ}
    (hpc : IsPiecewiseConstantOnInterval lam u)
    (hbin : ∀ᵐ y ∂volume.restrict (Ioo 0 lam), u y = 0 ∨ u y = 1) :
    ∃ (k : ℕ) (s : Fin (k + 1) → ℝ) (d : Fin k → ℝ),
      0 < k ∧ StrictMono s ∧ s 0 = 0 ∧ s (Fin.last k) = lam ∧
      (∀ i : Fin k, u =ᵐ[volume.restrict (Ioo (s i.castSucc) (s i.succ))] fun _ ↦ d i) ∧
      (∀ i : Fin k, d i = 0 ∨ d i = 1) ∧
      (∀ i : Fin (k - 1), d ⟨i.1, by omega⟩ ≠ d ⟨i.1 + 1, by omega⟩) := by
  obtain ⟨m, t, c, hm, ht, ht0, htm, hu⟩ := hpc
  have hc_bin : ∀ i : Fin m, c i = 0 ∨ c i = 1 := by
    intro i
    have hsub : Ioo (t i.castSucc) (t i.succ) ⊆ Ioo 0 lam := fun x hx ↦
      ⟨lt_of_le_of_lt (ht0 ▸ ht.monotone (Fin.zero_le _)) hx.1,
       lt_of_lt_of_le hx.2 (htm ▸ ht.monotone (Fin.le_last _))⟩
    have hne : NeZero (volume.restrict (Ioo (t i.castSucc) (t i.succ))) := ⟨fun h0 ↦ by
      have hv := congrArg (· Set.univ) h0; simp [Real.volume_Ioo] at hv
      linarith [ht i.castSucc_lt_succ]⟩
    obtain ⟨y, hy1, hy2⟩ := ((hu i).and (ae_restrict_of_ae_restrict_of_subset hsub hbin)).exists
    have hy1' : u y = c i := hy1; rwa [← hy1']
  induction m with
  | zero => omega
  | succ m' ih =>
    by_cases hex : ∃ i : Fin m', c ⟨i.1, by omega⟩ = c ⟨i.1 + 1, by omega⟩
    · obtain ⟨i, hi_eq⟩ := hex
      have hm' : 0 < m' := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 i)
      let t' : Fin (m' + 1) → ℝ :=
        fun j ↦ if j.1 ≤ i.1 then t ⟨j.1, by omega⟩ else t ⟨j.1 + 1, by omega⟩
      let c' : Fin m' → ℝ :=
        fun j ↦ if j.1 ≤ i.1 then c ⟨j.1, by omega⟩ else c ⟨j.1 + 1, by omega⟩
      have ht' : StrictMono t' := fun a b hab ↦ by
        dsimp only [t']; split_ifs <;> first | omega | exact ht (Fin.mk_lt_mk.mpr (by omega))
      have ht'0 : t' 0 = 0 := (ite_eq_left_iff.mpr (by simp)).trans ht0
      have ht'm : t' (Fin.last m') = lam :=
        (ite_eq_right_iff.mpr (by simp)).trans ((congrArg t (Fin.ext (by simp))).trans htm)
      have hu' : ∀ j : Fin m',
          u =ᵐ[volume.restrict (Ioo (t' j.castSucc) (t' j.succ))] fun _ ↦ c' j := by
        intro j; dsimp only [t', c']; by_cases hj_lt : j.1 < i.1
        · rw [ite_eq_left_iff.mpr (by simp; omega), ite_eq_left_iff.mpr (by simp; omega),
            ite_eq_left_iff.mpr (by omega)]; exact hu ⟨j.1, by omega⟩
        · by_cases hj_gt : i.1 < j.1
          · rw [ite_eq_right_iff.mpr (by simp; omega), ite_eq_right_iff.mpr (by simp; omega),
              ite_eq_right_iff.mpr (by omega)]; exact hu ⟨j.1 + 1, by omega⟩
          · have hji : j.1 = i.1 := by omega
            have h1 : t' j.castSucc = t ⟨i.1, by omega⟩ :=
              (ite_eq_left_iff.mpr (by simp; omega)).trans
                (congrArg (t : Fin (m' + 2) → ℝ) (Fin.ext (by simp [hji])))
            have h2 : t' j.succ = t ⟨i.1 + 2, by omega⟩ :=
              (ite_eq_right_iff.mpr (by simp; omega)).trans
                (congrArg (t : Fin (m' + 2) → ℝ) (Fin.ext (by simp [hji])))
            have h3 : c' j = c ⟨i.1, by omega⟩ :=
              (ite_eq_left_iff.mpr (by omega)).trans
                (congrArg (c : Fin (m' + 1) → ℝ) (Fin.ext (by simp [hji])))
            dsimp only [t', c'] at h1 h2 h3
            rw [h1, h2, h3, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
            filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (hu ⟨i.1, by omega⟩),
              (ae_restrict_iff' measurableSet_Ioo).1 (hu ⟨i.1 + 1, by omega⟩),
              volume.ae_ne (t ⟨i.1 + 1, by omega⟩)] with y hyL hyR hyne hyI
            rcases lt_or_gt_of_ne hyne with h_lt | h_gt
            · exact hyL ⟨hyI.1, h_lt⟩
            · exact (hyR ⟨h_gt, hyI.2⟩).trans hi_eq.symm
      exact ih t' c' hm' ht' ht'0 ht'm hu' fun j ↦ by dsimp only [c']; split_ifs <;> exact hc_bin _
    · push Not at hex; exact ⟨m' + 1, t, c, hm, ht, ht0, htm, hu, hc_bin, fun i ↦ hex i⟩

/-! ### Unbroken Limit (`λ = 1`) and Positive Crack Count (`λ > 1`) -/

/-- The unbroken identity inverse deformation `h(y) = y` on `(0, λ)`. -/
def identityInverseDeformation (lam : ℝ) (hlam : 0 < lam) : H1Interval lam :=
  (exists_h1_of_grad hlam (memLp_const (1 : ℝ)) 0).choose

/-- Value, gradient, and boundary traces of `identityInverseDeformation`. -/
theorem identityInverseDeformation_spec {lam : ℝ} (hlam : 0 < lam) :
    (TauCeti.W1p.value (identityInverseDeformation lam hlam) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 lam)] (fun y ↦ y) ∧
    (TauCeti.W1p.gradient (identityInverseDeformation lam hlam) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 lam)] (fun _ ↦ 1) ∧
    TauCeti.W1p.intervalRepresentativeL hlam (identityInverseDeformation lam hlam)
      ⟨0, ⟨le_rfl, hlam.le⟩⟩ = 0 ∧
    TauCeti.W1p.intervalRepresentativeL hlam (identityInverseDeformation lam hlam)
      ⟨lam, ⟨hlam.le, le_rfl⟩⟩ = lam := by
  obtain ⟨hval, hgrad, hrep⟩ := (exists_h1_of_grad hlam (memLp_const (1 : ℝ)) 0).choose_spec
  dsimp only [identityInverseDeformation]
  refine ⟨?_, hgrad, by rw [hrep]; simp, by rw [hrep]; simp⟩
  filter_upwards [hval] with y hy; rw [hy]; simp

/-- **Unbroken global minimizer at `λ = 1` (Section 4, lines 768–769)**: for `λ = 1` and `μ ≥ 0`,
`h(y) = y` minimizes `sharpFoundationEnergy W μ 1 zero_lt_one` with value `(0 : EReal)`, and any
minimizer satisfies `h' = 1` almost everywhere on `(0, 1)`. -/
theorem foundation_limit_minimizer_eq_one {W : ℝ → ℝ} (hW : IsStoredEnergy W) {mu : ℝ}
    (hmu : 0 ≤ mu) :
    sharpFoundationEnergy W mu 1 zero_lt_one (identityInverseDeformation 1 zero_lt_one) =
      (0 : EReal) ∧
    (∀ h : H1Interval 1,
      sharpFoundationEnergy W mu 1 zero_lt_one (identityInverseDeformation 1 zero_lt_one) ≤
        sharpFoundationEnergy W mu 1 zero_lt_one h) ∧
    (∀ h : H1Interval 1,
      sharpFoundationEnergy W mu 1 zero_lt_one h ≤ (0 : EReal) →
        (TauCeti.W1p.gradient h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] fun _ ↦ 1) := by
  classical
  set h0 := identityInverseDeformation 1 zero_lt_one
  obtain ⟨hval0, hgrad0, hbc0, hbc1⟩ := identityInverseDeformation_spec zero_lt_one
  have hpa0 : IsPiecewiseAffineOnInterval 1 h0 :=
    ⟨1, ![0, 1], ![1], zero_lt_one,
      fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all, rfl, rfl,
      fun i ↦ by fin_cases i; exact hgrad0⟩
  have hbin0 : ∀ᵐ y ∂volume.restrict (Ioo 0 1),
      TauCeti.W1p.gradient h0 y = 0 ∨ TauCeti.W1p.gradient h0 y = 1 := by
    filter_upwards [hgrad0] with y hy; exact Or.inr hy
  have hjump0 : jumpCount 1 (TauCeti.W1p.gradient h0) = 0 := by
    rw [jumpCount_congr_ae hgrad0, jumpCount_def, (show jumpSet 1 (fun _ : ℝ ↦ (1 : ℝ)) = ∅ by
      ext y; simp only [mem_empty_iff_false, iff_false]; intro hy
      obtain ⟨i, _⟩ := jumpSet_subset_interior_breakpoints (m := 1) (t := ![0, 1]) (c := ![1])
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all) rfl rfl
        (fun i ↦ by fin_cases i; exact EventuallyEq.rfl) hy
      exact Fin.elim0 i), Set.ncard_empty]
  have henergy0 : sharpFoundationEnergy W mu 1 zero_lt_one h0 = (0 : EReal) := by
    rw [sharpFoundationEnergy_eq_of_adm W mu 1 zero_lt_one h0 ⟨hpa0, hbin0, hbc0, hbc1⟩, hjump0]
    have hae : (fun y : ℝ ↦
        TauCeti.W1p.gradient h0 y * (y - 1 * TauCeti.W1p.value h0 y) ^ 2) =ᵐ[
        volume.restrict (Ioo 0 1)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hval0] with y hy; rw [hy]; ring
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      integral_congr_ae hae, integral_zero]; norm_num
  have hfund_nn : ∀ h : H1Interval 1,
      (∀ᵐ y ∂volume.restrict (Ioo 0 1),
        TauCeti.W1p.gradient h y = 0 ∨ TauCeti.W1p.gradient h y = 1) →
      0 ≤ (mu / 2) * ∫ y in (0 : ℝ)..1,
        TauCeti.W1p.gradient h y * (y - 1 * TauCeti.W1p.value h y) ^ 2 := by
    intro h hbin; refine mul_nonneg (by positivity) ?_
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hbin] with y hy
    exact mul_nonneg (by rcases hy with h0 | h1 <;> linarith) (sq_nonneg _)
  have hnonneg : ∀ h : H1Interval 1, (0 : EReal) ≤ sharpFoundationEnergy W mu 1 zero_lt_one h := by
    intro h; by_cases hadm : IsAdmissibleSharpFoundation zero_lt_one h
    · rw [sharpFoundationEnergy_eq_of_adm W mu 1 zero_lt_one h hadm, ← EReal.coe_zero,
        EReal.coe_le_coe_iff]
      have h1 : 0 ≤ surfaceEnergyConst W * (jumpCount 1 (TauCeti.W1p.gradient h) : ℝ) :=
        mul_nonneg (surfaceEnergyConst_pos hW).le (Nat.cast_nonneg _)
      linarith [hfund_nn h hadm.2.1]
    · rw [sharpFoundationEnergy_eq_top_of_not_adm W mu 1 zero_lt_one h hadm]; exact le_top
  refine ⟨henergy0, fun h ↦ henergy0 ▸ hnonneg h, fun h hle ↦ ?_⟩
  have hadm := (sharpFoundationEnergy_lt_top_iff W mu 1 zero_lt_one h).mp
    (lt_of_le_of_lt hle (EReal.coe_lt_top 0))
  rw [sharpFoundationEnergy_eq_of_adm W mu 1 zero_lt_one h hadm, ← EReal.coe_zero,
    EReal.coe_le_coe_iff] at hle
  have h1 : 0 ≤ surfaceEnergyConst W * (jumpCount 1 (TauCeti.W1p.gradient h) : ℝ) :=
    mul_nonneg (surfaceEnergyConst_pos hW).le (Nat.cast_nonneg _)
  have h2 := hfund_nn h hadm.2.1
  have hjump_eq : jumpCount 1 (TauCeti.W1p.gradient h) = 0 := by
    rcases mul_eq_zero.mp (by linarith :
        surfaceEnergyConst W * (jumpCount 1 (TauCeti.W1p.gradient h) : ℝ) = 0) with hC | hN
    · exact absurd hC (surfaceEnergyConst_pos hW).ne'
    · exact Nat.cast_eq_zero.mp hN
  have hc := ae_const_of_jumpCount_eq_zero_and_endpoints zero_lt_one hadm.1 hjump_eq
    hadm.2.2.1 hadm.2.2.2
  filter_upwards [hc] with y hy; rw [hy]; norm_num

/-- **Necessity of fracture for `λ > 1` (Section 4, lines 769–773)**: for `λ > 1` and `μ > 0`,
every finite-energy configuration `h` suffers at least one jump (`#D(h') ≥ 1`) and has strictly
positive elastic-foundation energy, so `V[h] > C_{W*}`. -/
theorem jumpCount_pos_of_sharpFoundationEnergy_lt_top {W : ℝ → ℝ} (hW : IsStoredEnergy W)
    {mu lam : ℝ} (hmu : 0 < mu) (hlam1 : 1 < lam) (hlam : 0 < lam) {h : H1Interval lam}
    (hlt : sharpFoundationEnergy W mu lam hlam h < ⊤) :
    1 ≤ jumpCount lam (TauCeti.W1p.gradient h) ∧
      (surfaceEnergyConst W : EReal) < sharpFoundationEnergy W mu lam hlam h := by
  have hadm := (sharpFoundationEnergy_lt_top_iff W mu lam hlam h).mp hlt
  rw [sharpFoundationEnergy_eq_of_adm W mu lam hlam h hadm]
  have hjump_pos : 1 ≤ jumpCount lam (TauCeti.W1p.gradient h) := by
    by_contra hnot
    have hc := ae_const_of_jumpCount_eq_zero_and_endpoints hlam hadm.1 (by omega)
      hadm.2.2.1 hadm.2.2.2
    have hne : NeZero (volume.restrict (Ioo (0 : ℝ) lam)) := ⟨fun h0 ↦ by
      have hv := congrArg (· Set.univ) h0; simp [Real.volume_Ioo] at hv; linarith⟩
    obtain ⟨y, hy1, hy2⟩ := (hc.and hadm.2.1).exists
    rw [hy1] at hy2; rcases hy2 with h0 | h1
    · exact div_ne_zero one_ne_zero hlam.ne' h0
    · have : lam = 1 := by field_simp [hlam.ne'] at h1; linarith
      linarith
  refine ⟨hjump_pos, ?_⟩; rw [EReal.coe_lt_coe_iff]
  have hC_pos : 0 < surfaceEnergyConst W := surfaceEnergyConst_pos hW
  have hN_ge : (1 : ℝ) ≤ (jumpCount lam (TauCeti.W1p.gradient h) : ℝ) :=
    Nat.one_le_cast.mpr hjump_pos
  have hsurf : surfaceEnergyConst W ≤
      surfaceEnergyConst W * (jumpCount lam (TauCeti.W1p.gradient h) : ℝ) := by nlinarith
  have hint_pos : 0 < ∫ y in (0 : ℝ)..lam,
      TauCeti.W1p.gradient h y * (y - lam * TauCeti.W1p.value h y) ^ 2 := by
    rw [intervalIntegral.integral_of_le hlam.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    let g : ℝ → ℝ := fun y ↦ TauCeti.W1p.gradient h y * (y - lam * TauCeti.W1p.value h y) ^ 2
    have hg_nn : 0 ≤ᵐ[volume.restrict (Ioo 0 lam)] g := by
      filter_upwards [hadm.2.1] with y hy
      exact mul_nonneg (by rcases hy with h0 | h1 <;> linarith) (sq_nonneg _)
    let rep : ℝ → ℝ := fun y ↦
      TauCeti.W1p.intervalRepresentativeL hlam h (projIcc 0 lam hlam.le y)
    have hrep_cont : Continuous rep :=
      (TauCeti.W1p.intervalRepresentativeL hlam h).continuous.comp continuous_projIcc
    have hg_int : IntegrableOn g (Ioo 0 lam) volume := by
      refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlam.le).1
        (intervalIntegrable_foundation_of_binary hlam h hadm.2.1)).congr_fun_ae ?_
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hlam h] with y hy
      dsimp only [g, rep]; rw [hy]
    refine lt_of_le_of_ne (integral_nonneg_of_ae hg_nn) (fun heq ↦ ?_)
    have hg_zero : g =ᵐ[volume.restrict (Ioo 0 lam)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp heq.symm
    obtain ⟨m, t, c, hm, ht, ht0, htm, hu⟩ := hadm.1
    have hex_one : ∃ i : Fin m, c i ≠ 0 := by
      by_contra hno; push Not at hno
      have hu0 : (TauCeti.W1p.gradient h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] fun _ ↦ 0 :=
        ae_eq_of_cells ht ht0 htm fun i ↦ by filter_upwards [hu i] with y hy; rw [hy, hno i]
      have hftc := integral_gradient_eq_sub_rep hlam h le_rfl hlam.le le_rfl
      rw [hadm.2.2.1, hadm.2.2.2, sub_zero, integral_congr_ae hu0, integral_zero] at hftc
      norm_num at hftc
    obtain ⟨i, hci⟩ := hex_one
    have hsub : Ioo (t i.castSucc) (t i.succ) ⊆ Ioo 0 lam := fun x hx ↦
      ⟨lt_of_le_of_lt (ht0 ▸ ht.monotone (Fin.zero_le _)) hx.1,
       lt_of_lt_of_le hx.2 (htm ▸ ht.monotone (Fin.le_last _))⟩
    have hne_i : NeZero (volume.restrict (Ioo (t i.castSucc) (t i.succ))) := ⟨fun h0 ↦ by
      have hv := congrArg (· Set.univ) h0; simp [Real.volume_Ioo] at hv
      linarith [ht i.castSucc_lt_succ]⟩
    have hci_one : c i = 1 := by
      obtain ⟨y, hy1, hy2⟩ :=
        ((hu i).and (ae_restrict_of_ae_restrict_of_subset hsub hadm.2.1)).exists
      rw [hy1] at hy2; exact hy2.resolve_left hci
    have hrep_eq : EqOn rep (fun y ↦ y / lam) (Ioo (t i.castSucc) (t i.succ)) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
        hrep_cont.continuousOn (by fun_prop)
      filter_upwards [hu i, ae_restrict_of_ae_restrict_of_subset hsub hg_zero,
        ae_restrict_of_ae_restrict_of_subset hsub
          (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hlam h)] with y hyu hyg hyv
      have hgy : TauCeti.W1p.gradient h y * (y - lam * TauCeti.W1p.value h y) ^ 2 = 0 := hyg
      rw [hyu, hci_one, one_mul, sq_eq_zero_iff, hyv] at hgy
      dsimp only [rep]; field_simp [hlam.ne']; linarith
    have hrep_Icc : EqOn rep (fun y ↦ y / lam) (Icc (t i.castSucc) (t i.succ)) := by
      have hcl := hrep_eq.closure hrep_cont (by fun_prop)
      rwa [closure_Ioo (ht i.castSucc_lt_succ).ne] at hcl
    have h0_ti : 0 ≤ t i.castSucc := ht0 ▸ ht.monotone (Fin.zero_le _)
    have hti_lam : t i.succ ≤ lam := htm ▸ ht.monotone (Fin.le_last _)
    have hftc_i := integral_gradient_eq_sub_rep hlam h h0_ti (ht i.castSucc_lt_succ).le hti_lam
    have hu_i_one : (TauCeti.W1p.gradient h : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (t i.castSucc) (t i.succ))] fun _ ↦ 1 := by
      filter_upwards [hu i] with y hy; rw [hy, hci_one]
    rw [integral_congr_ae hu_i_one, setIntegral_const, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (ht i.castSucc_lt_succ).le), smul_eq_mul,
      mul_one] at hftc_i
    have hrep_end : ∀ (x : ℝ) (hx0 : 0 ≤ x) (hxl : x ≤ lam),
        x ∈ Icc (t i.castSucc) (t i.succ) →
        TauCeti.W1p.intervalRepresentativeL hlam h ⟨x, ⟨hx0, hxl⟩⟩ = x / lam := by
      intro x hx0 hxl hxI; have h1 := hrep_Icc hxI; dsimp only [rep] at h1
      rwa [projIcc_of_mem hlam.le ⟨hx0, hxl⟩] at h1
    rw [hrep_end _ h0_ti ((ht i.castSucc_lt_succ).le.trans hti_lam)
        (left_mem_Icc.mpr (ht i.castSucc_lt_succ).le),
      hrep_end _ (h0_ti.trans (ht i.castSucc_lt_succ).le) hti_lam
        (right_mem_Icc.mpr (ht i.castSucc_lt_succ).le)] at hftc_i
    have hlen_pos : 0 < t i.succ - t i.castSucc := sub_pos.mpr (ht i.castSucc_lt_succ)
    have hlam_eq : (t i.succ - t i.castSucc) * lam = (t i.succ - t i.castSucc) * 1 := by
      have hmul := congrArg (· * lam) hftc_i; field_simp [hlam.ne'] at hmul; linarith
    have h1 : lam = 1 := mul_left_cancel₀ hlen_pos.ne' hlam_eq
    linarith
  have hfund_pos := mul_pos (half_pos hmu) hint_pos; linarith

/-! ### Partial-Segment Building Blocks (`\label{eq12}`–`\label{eq13}`) -/

/-- First partial-segment inverse-deformation template `h_{(1)}` on `[0, ℓ]` (`\label{eq12}`):
linear of slope `1` on `[0, ℓ / λ)` and constant `ℓ / λ` on `[ℓ / λ, ℓ]`. -/
def segmentTemplateOne (lam ell y : ℝ) : ℝ :=
  if y < ell / lam then y else ell / lam

/-- Second partial-segment inverse-deformation template `h_{(2)}` on `[0, ℓ]` (`\label{eq12}`):
constant `0` on `[0, ℓ - ℓ / λ)` and linear of slope `1` on `[ℓ - ℓ / λ, ℓ]`. -/
def segmentTemplateTwo (lam ell y : ℝ) : ℝ :=
  if y < ell - ell / lam then 0 else y - ell * (lam - 1) / lam

/-- Piecewise-constant derivative `h_{(1)}'` of `segmentTemplateOne`. -/
def segmentTemplateOneDeriv (lam ell y : ℝ) : ℝ :=
  if y < ell / lam then 1 else 0

/-- Piecewise-constant derivative `h_{(2)}'` of `segmentTemplateTwo`. -/
def segmentTemplateTwoDeriv (lam ell y : ℝ) : ℝ :=
  if y < ell - ell / lam then 0 else 1

private lemma segmentTemplateOne_integral_deriv {lam ell u : ℝ} (hlam : 1 ≤ lam) (hell : 0 ≤ ell)
    (hu0 : 0 ≤ u) :
    ∫ x in (0 : ℝ)..u, segmentTemplateOneDeriv lam ell x = segmentTemplateOne lam ell u := by
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  dsimp only [segmentTemplateOneDeriv, segmentTemplateOne]; by_cases hup : u < ell / lam
  · rw [integral_ite_lt_left hu0 hup.le, ite_eq_left_iff.mpr (fun h ↦ absurd hup h)]; ring
  · rw [integral_ite_lt (div_nonneg hell hlam0.le) (not_lt.mp hup),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hup)]; ring

private lemma segmentTemplateTwo_integral_deriv {lam ell u : ℝ} (hlam : 1 ≤ lam) (hell : 0 ≤ ell)
    (hu0 : 0 ≤ u) :
    ∫ x in (0 : ℝ)..u, segmentTemplateTwoDeriv lam ell x = segmentTemplateTwo lam ell u := by
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  dsimp only [segmentTemplateTwoDeriv, segmentTemplateTwo]; set q := ell - ell / lam
  by_cases huq : u < q
  · rw [integral_ite_lt_left hu0 huq.le, ite_eq_left_iff.mpr (fun h ↦ absurd huq h)]; ring
  · rw [integral_ite_lt (sub_nonneg.mpr (div_le_self hell hlam)) (not_lt.mp huq),
      ite_eq_right_iff.mpr (fun h ↦ absurd h huq)]; field_simp [hlam0.ne']; ring

/-- Elastic-foundation integral of `h_{(1)}` on `(0, ℓ)` (`\label{eq13}`). -/
theorem segmentTemplateOne_foundation_integral (mu lam ell : ℝ) (hlam : 1 ≤ lam) (hell : 0 ≤ ell) :
    (mu / 2) * ∫ y in (0 : ℝ)..ell,
      segmentTemplateOneDeriv lam ell y * (y - lam * segmentTemplateOne lam ell y) ^ 2 =
    (mu * (lam - 1) ^ 2 / (6 * lam ^ 3)) * ell ^ 3 := by
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam; set p := ell / lam
  have hp0 : 0 ≤ p := div_nonneg hell hlam0.le; have hp_le : p ≤ ell := div_le_self hell hlam
  have hcongr_f : ∀ y : ℝ,
      segmentTemplateOneDeriv lam ell y * (y - lam * segmentTemplateOne lam ell y) ^ 2 =
        if y < p then (0 - (lam - 1) * (y - 0)) ^ 2 else 0 :=
    fun y ↦ by dsimp only [segmentTemplateOneDeriv, segmentTemplateOne]; split_ifs <;> ring
  simp_rw [hcongr_f]
  rw [← integral_split_at (intervalIntegrable_ite_lt hell (by fun_prop) continuous_const) hp0 hp_le,
    integral_ite_lt_left_fn hp0 le_rfl, integral_sq_affine_boundary (Or.inl rfl),
    integral_ite_lt_right_fn le_rfl hp_le, intervalIntegral.integral_zero, add_zero]
  dsimp only [p]; field_simp [hlam0.ne']; ring

/-- Elastic-foundation integral of `h_{(2)}` on `(0, ℓ)` (`\label{eq13}`). -/
theorem segmentTemplateTwo_foundation_integral (mu lam ell : ℝ) (hlam : 1 ≤ lam) (hell : 0 ≤ ell) :
    (mu / 2) * ∫ y in (0 : ℝ)..ell,
      segmentTemplateTwoDeriv lam ell y * (y - lam * segmentTemplateTwo lam ell y) ^ 2 =
    (mu * (lam - 1) ^ 2 / (6 * lam ^ 3)) * ell ^ 3 := by
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam; set q := ell - ell / lam
  have hq0 : 0 ≤ q := sub_nonneg.mpr (div_le_self hell hlam)
  have hq_le : q ≤ ell := sub_le_self ell (div_nonneg hell hlam0.le)
  have hcongr_f : ∀ y : ℝ,
      segmentTemplateTwoDeriv lam ell y * (y - lam * segmentTemplateTwo lam ell y) ^ 2 =
        if y < q then 0 else ((lam - 1) * (ell - q) - (lam - 1) * (y - q)) ^ 2 := by
    intro y; dsimp only [segmentTemplateTwoDeriv, segmentTemplateTwo]; split_ifs
    · ring
    · have hid : y - lam * (y - ell * (lam - 1) / lam) =
          (lam - 1) * (ell - q) - (lam - 1) * (y - q) := by
        dsimp only [q]; field_simp [hlam0.ne']; ring
      rw [hid]; ring
  simp_rw [hcongr_f]
  rw [← integral_split_at (intervalIntegrable_ite_lt hell continuous_const (by fun_prop)) hq0 hq_le,
    integral_ite_lt_left_fn hq0 le_rfl, intervalIntegral.integral_zero,
    integral_ite_lt_right_fn le_rfl hq_le, integral_sq_affine_boundary (Or.inr rfl),
    zero_add, (by dsimp only [q]; ring : ell - q = ell / lam)]
  field_simp [hlam0.ne']; ring

/-- **Partial-segment energy formula (`\label{eq13}`)**: both `h_{(1)}` and `h_{(2)}` on `[0, ℓ]`
have single-jump sharp-interface energy `C_{W*} + (μ (λ - 1)² / (6 λ³)) ℓ³`. -/
theorem segmentTemplate_energy (W : ℝ → ℝ) (mu lam ell : ℝ) (hlam : 1 ≤ lam) (hell : 0 ≤ ell) :
    surfaceEnergyConst W + (mu / 2) * ∫ y in (0 : ℝ)..ell,
      segmentTemplateOneDeriv lam ell y * (y - lam * segmentTemplateOne lam ell y) ^ 2 =
      surfaceEnergyConst W + (mu * (lam - 1) ^ 2 / (6 * lam ^ 3)) * ell ^ 3 ∧
    surfaceEnergyConst W + (mu / 2) * ∫ y in (0 : ℝ)..ell,
      segmentTemplateTwoDeriv lam ell y * (y - lam * segmentTemplateTwo lam ell y) ^ 2 =
      surfaceEnergyConst W + (mu * (lam - 1) ^ 2 / (6 * lam ^ 3)) * ell ^ 3 :=
  ⟨by rw [segmentTemplateOne_foundation_integral mu lam ell hlam hell],
   by rw [segmentTemplateTwo_foundation_integral mu lam ell hlam hell]⟩

/-! ### Alternating `n`-Segment Configurations (`\label{eq16}`–`\label{eq17}`) -/

/-- Equal-length `n`-segment energy `V_n := n C_{W*} + μ (λ - 1)² / (6 n²)` (`\label{eq17}`). -/
def equalLengthEnergy (W : ℝ → ℝ) (mu lam : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * surfaceEnergyConst W + mu * (lam - 1) ^ 2 / (6 * (n : ℝ) ^ 2)

/-- General `n`-segment alternating-template energy (`\label{eq16}`) for segment lengths
`ℓ₁, …, ℓₙ` summing to `λ`. -/
theorem alternatingPartitionEnergy_eq (W : ℝ → ℝ) (mu lam : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (ell : Fin n → ℝ) (hsum : ∑ j : Fin n, ell j = lam) :
    (n : ℝ) * surfaceEnergyConst W +
      (mu * (lam - 1) ^ 2 / (6 * lam ^ 3)) *
        (∑ j ∈ Finset.univ.erase ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, ell j ^ 3 +
          (lam - ∑ j ∈ Finset.univ.erase ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, ell j) ^ 3) =
    (n : ℝ) * surfaceEnergyConst W +
      (mu * (lam - 1) ^ 2 / (6 * lam ^ 3)) * ∑ j : Fin n, ell j ^ 3 := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hsplit := Finset.add_sum_erase Finset.univ ell (Finset.mem_univ lastIdx)
  have hsplit3 := Finset.add_sum_erase Finset.univ (fun j ↦ ell j ^ 3) (Finset.mem_univ lastIdx)
  rw [(by linarith : lam - ∑ j ∈ Finset.univ.erase lastIdx, ell j = ell lastIdx), ← hsplit3]; ring

/-- Piecewise-constant slope profile of the equal-length `n`-segment alternating configuration
parameterized by `firstOne : Bool` (`true` starts with `h_{(1)}`, `false` with `h_{(2)}`). -/
def alternatingGrad (lam : ℝ) (n : ℕ) (firstOne : Bool) (y : ℝ) : ℝ :=
  let ell := lam / (n : ℝ)
  ∑ j : Fin n, if (j : ℝ) * ell ≤ y ∧ y < ((j : ℝ) + 1) * ell then
    if decide (Even j.1) == firstOne then
      segmentTemplateOneDeriv lam ell (y - (j : ℝ) * ell)
    else segmentTemplateTwoDeriv lam ell (y - (j : ℝ) * ell)
  else 0

/-- `L²(0, λ)` membership of `alternatingGrad`. -/
theorem alternatingGrad_memLp (lam : ℝ) (n : ℕ) (firstOne : Bool) :
    MemLp (alternatingGrad lam n firstOne) 2 (volume.restrict (Ioo 0 lam)) := by
  have hmeas : Measurable (alternatingGrad lam n firstOne) := by
    unfold alternatingGrad segmentTemplateOneDeriv segmentTemplateTwoDeriv
    refine Finset.measurable_sum Finset.univ fun j _ ↦
      Measurable.ite (measurableSet_Ici.inter measurableSet_Iio) ?_ measurable_const
    split_ifs <;>
      exact Measurable.ite (measurableSet_lt (measurable_id.sub measurable_const) measurable_const)
        measurable_const measurable_const
  refine MemLp.of_bound hmeas.aestronglyMeasurable (n : ℝ) (ae_of_all _ fun y ↦ ?_)
  dsimp only [alternatingGrad, segmentTemplateOneDeriv, segmentTemplateTwoDeriv]
  rw [Real.norm_eq_abs]; exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ : Fin n ↦ (1 : ℝ)) fun j _ ↦ by split_ifs <;> norm_num).trans
      (by simp))

/-- Equal-length `n`-segment alternating configuration starting with `h_{(1)}` (Figure 7a). -/
def alternatingConfigOne (lam : ℝ) (hlam : 0 < lam) (n : ℕ) : H1Interval lam :=
  (exists_h1_of_grad hlam (alternatingGrad_memLp lam n true) 0).choose

/-- Equal-length `n`-segment alternating configuration starting with `h_{(2)}` (Figure 7b). -/
def alternatingConfigTwo (lam : ℝ) (hlam : 0 < lam) (n : ℕ) : H1Interval lam :=
  (exists_h1_of_grad hlam (alternatingGrad_memLp lam n false) 0).choose

private lemma alternatingConfig_properties (W : ℝ → ℝ) (mu lam : ℝ) (hlam1 : 1 < lam)
    (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) (firstOne : Bool) :
    let h := (exists_h1_of_grad hlam (alternatingGrad_memLp lam n firstOne) 0).choose
    IsPiecewiseAffineOnInterval lam h ∧
      jumpCount lam (TauCeti.W1p.gradient h) = n ∧
      sharpFoundationEnergy W mu lam hlam h = (equalLengthEnergy W mu lam n : EReal) := by
  classical
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn; have hlam0 : 0 < lam := hlam
  set ell := lam / (n : ℝ); have hell_pos : 0 < ell := div_pos hlam0 hn_pos
  have hell_lam_pos : 0 < ell / lam := div_pos hell_pos hlam0
  have hell_lam_lt : ell / lam < ell := div_lt_self hell_pos hlam1
  let g' : ℝ → ℝ := alternatingGrad lam n firstOne
  obtain ⟨hval, hgrad, hrep⟩ :=
    (exists_h1_of_grad hlam (alternatingGrad_memLp lam n firstOne) 0).choose_spec
  set h := (exists_h1_of_grad hlam (alternatingGrad_memLp lam n firstOne) 0).choose
  have hg'_seg : ∀ (k : Fin n) {y : ℝ},
      (k : ℝ) * ell ≤ y → y < ((k : ℝ) + 1) * ell →
      g' y = if decide (Even k.1) == firstOne then
        segmentTemplateOneDeriv lam ell (y - (k : ℝ) * ell)
      else segmentTemplateTwoDeriv lam ell (y - (k : ℝ) * ell) := by
    intro k y hy1 hy2; dsimp only [g', alternatingGrad]
    rw [Finset.sum_eq_single k _ (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    · exact ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hy1, hy2⟩ hnot)
    · intro j _ hjk
      refine ite_eq_right_iff.mpr (fun hj ↦ absurd ?_ hjk)
      ext; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((j : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have := mul_le_mul_of_nonneg_right hle hell_pos.le; linarith [hj.2]
      · have hle : ((k : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        have := mul_le_mul_of_nonneg_right hle hell_pos.le; linarith [hj.1]
  let t : Fin (2 * n + 1) → ℝ := fun r ↦
    if r.1 % 2 = 0 then ((r.1 / 2 : ℕ) : ℝ) * ell
    else if decide (Even (r.1 / 2)) == firstOne then
      ((r.1 / 2 : ℕ) : ℝ) * ell + ell / lam
    else (((r.1 / 2 + 1 : ℕ) : ℝ) * ell - ell / lam)
  let c : Fin (2 * n) → ℝ := fun r ↦
    if r.1 % 2 = 0 then
      if decide (Even (r.1 / 2)) == firstOne then 1 else 0
    else
      if decide (Even (r.1 / 2)) == firstOne then 0 else 1
  have ht_2q : ∀ (q : ℕ) (hq : 2 * q < 2 * n + 1), t ⟨2 * q, hq⟩ = (q : ℝ) * ell := by
    intro q hq; dsimp only [t]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), (show (2 * q) / 2 = q by omega)]
  have ht_2q1 : ∀ (q : ℕ) (hq : 2 * q + 1 < 2 * n + 1),
      t ⟨2 * q + 1, hq⟩ = if decide (Even q) == firstOne then (q : ℝ) * ell + ell / lam
        else ((q : ℝ) + 1) * ell - ell / lam := by
    intro q hq; dsimp only [t]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), (show (2 * q + 1) / 2 = q by omega)]
    push_cast; rfl
  have ht_even : ∀ (r : Fin (2 * n)) (q : ℕ), r.1 = 2 * q →
      t r.castSucc = (q : ℝ) * ell ∧
      t r.succ = if decide (Even q) == firstOne then (q : ℝ) * ell + ell / lam
        else ((q : ℝ) + 1) * ell - ell / lam := fun r q hq ↦
    ⟨(congrArg t (Fin.ext (by simp [Fin.val_castSucc, hq]))).trans (ht_2q q (by omega)),
     (congrArg t (Fin.ext (by simp [Fin.val_succ, hq]))).trans (ht_2q1 q (by omega))⟩
  have ht_odd : ∀ (r : Fin (2 * n)) (q : ℕ), r.1 = 2 * q + 1 →
      t r.castSucc = (if decide (Even q) == firstOne then (q : ℝ) * ell + ell / lam
        else ((q : ℝ) + 1) * ell - ell / lam) ∧
      t r.succ = ((q + 1 : ℕ) : ℝ) * ell := fun r q hq ↦
    ⟨(congrArg t (Fin.ext (by simp [Fin.val_castSucc, hq]))).trans (ht_2q1 q (by omega)),
     (congrArg t (Fin.ext (by simp [Fin.val_succ, hq]; ring))).trans (ht_2q (q + 1) (by omega))⟩
  have hc_even : ∀ (r : Fin (2 * n)) (q : ℕ), r.1 = 2 * q →
      c r = if decide (Even q) == firstOne then 1 else 0 := fun r q hq ↦ by
    dsimp only [c]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), (show r.1 / 2 = q by omega)]
  have hc_odd : ∀ (r : Fin (2 * n)) (q : ℕ), r.1 = 2 * q + 1 →
      c r = if decide (Even q) == firstOne then 0 else 1 := fun r q hq ↦ by
    dsimp only [c]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega), (show r.1 / 2 = q by omega)]
  have ht_mono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun r ↦ by
    rcases Nat.even_or_odd r.1 with ⟨q, hq⟩ | ⟨q, hq⟩
    · obtain ⟨hL, hR⟩ := ht_even r q (by omega); rw [hL, hR]; split_ifs <;> linarith
    · obtain ⟨hL, hR⟩ := ht_odd r q (by omega); rw [hL, hR]; push_cast; split_ifs <;> linarith
  have ht0 : t 0 = 0 := by simp [t]
  have htm : t (Fin.last (2 * n)) = lam := by
    dsimp only [t]; rw [ite_eq_left_iff.mpr (by simp), show (Fin.last (2 * n)).1 / 2 = n by simp]
    dsimp only [ell]; field_simp [hn_pos.ne']
  have hcell : ∀ r : Fin (2 * n),
      g' =ᵐ[volume.restrict (Ioo (t r.castSucc) (t r.succ))] fun _ ↦ c r := by
    intro r; rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun y hy ↦ ?_
    let k : Fin n := ⟨r.1 / 2, by omega⟩
    rcases Nat.even_or_odd r.1 with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hkq : k.1 = q := by simp [k, hq]; omega
      obtain ⟨hL, hR⟩ := ht_even r q (by omega); rw [hL, hR] at hy
      have hk_cast : (k : ℝ) = (q : ℝ) := by exact_mod_cast hkq
      have hy_seg : (k : ℝ) * ell ≤ y ∧ y < ((k : ℝ) + 1) * ell := by
        rw [hk_cast]; split_ifs at hy <;> constructor <;> linarith [hy.1, hy.2]
      rw [hg'_seg k hy_seg.1 hy_seg.2, hc_even r q (by omega), hkq]
      dsimp only [segmentTemplateOneDeriv, segmentTemplateTwoDeriv]
      split_ifs at hy ⊢ <;> linarith [hy.1, hy.2]
    · have hkq : k.1 = q := by simp [k, hq]; omega
      obtain ⟨hL, hR⟩ := ht_odd r q (by omega); rw [hL, hR] at hy; push_cast at hy
      have hk_cast : (k : ℝ) = (q : ℝ) := by exact_mod_cast hkq
      have hy_seg : (k : ℝ) * ell ≤ y ∧ y < ((k : ℝ) + 1) * ell := by
        rw [hk_cast]; split_ifs at hy <;> constructor <;> linarith [hy.1, hy.2]
      rw [hg'_seg k hy_seg.1 hy_seg.2, hc_odd r q (by omega), hkq]
      dsimp only [segmentTemplateOneDeriv, segmentTemplateTwoDeriv]
      split_ifs at hy ⊢ <;> linarith [hy.1, hy.2]
  have hpa : IsPiecewiseAffineOnInterval lam h :=
    (isPiecewiseConstantOnInterval_congr_ae hgrad).2
      ⟨2 * n, t, c, by omega, ht_mono, ht0, htm, hcell⟩
  have hadj_c : ∀ r : Fin (2 * n - 1),
      c ⟨r.1, by omega⟩ ≠ c ⟨r.1 + 1, by omega⟩ ↔ Even r.1 := by
    intro r; rcases Nat.even_or_odd r.1 with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [hc_even _ q (by simp; omega), hc_odd _ q (by simp; omega)]
      refine ⟨fun _ ↦ ⟨q, hq⟩, fun _ ↦ ?_⟩; split_ifs <;> norm_num
    · rw [hc_odd _ q (by simp; omega), hc_even _ (q + 1) (by simp; omega)]
      have hnot_even : ¬ Even r.1 := by rw [hq]; exact Nat.not_even_two_mul_add_one q
      rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have he1 : Even (m + m) := ⟨m, rfl⟩
        have he2 : ¬ Even (m + m + 1) := by simp
        cases firstOne <;> simp [hnot_even, he1, he2]
      · have he1 : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
        have he2 : Even (2 * m + 1 + 1) := ⟨m + 1, by ring⟩
        cases firstOne <;> simp [hnot_even, he1, he2]
  have hjump_set : jumpSet lam g' =
      Set.range (fun j : Fin n ↦ t ⟨2 * j.1 + 1, by omega⟩) := by
    ext y; constructor
    · intro hy
      obtain ⟨r, hr⟩ := jumpSet_subset_interior_breakpoints ht_mono ht0 htm hcell hy
      by_cases hev : Even r.1
      · obtain ⟨q, hq⟩ := hev
        exact ⟨⟨q, by omega⟩, by rw [← hr]; exact congrArg t (Fin.ext (by simp [hq]; omega))⟩
      · exfalso
        have heq : c ⟨r.1, by omega⟩ = c ⟨r.1 + 1, by omega⟩ :=
          by_contra fun hne ↦ hev ((hadj_c r).mp hne)
        set δ := min (y - t ⟨r.1, by omega⟩) (t ⟨r.1 + 2, by omega⟩ - y)
        have hδ : 0 < δ := by
          dsimp only [δ]; rw [← hr]
          exact lt_min (sub_pos.mpr (ht_mono (Fin.mk_lt_mk.mpr (by omega))))
            (sub_pos.mpr (ht_mono (Fin.mk_lt_mk.mpr (by omega))))
        refine hy.2 δ hδ ⟨c ⟨r.1, by omega⟩, ?_⟩
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (hcell ⟨r.1, by omega⟩),
          (ae_restrict_iff' measurableSet_Ioo).1 (hcell ⟨r.1 + 1, by omega⟩),
          volume.ae_ne y] with z hzL hzR hzne hzI
        have hle1 : t ⟨r.1, by omega⟩ ≤ max 0 (y - δ) :=
          (by have := min_le_left (y - t ⟨r.1, by omega⟩) (t ⟨r.1 + 2, by omega⟩ - y); linarith :
            t ⟨r.1, by omega⟩ ≤ y - δ).trans (le_max_right 0 _)
        have hle2 : min lam (y + δ) ≤ t ⟨r.1 + 2, by omega⟩ :=
          (min_le_right lam _).trans
            (by have := min_le_right (y - t ⟨r.1, by omega⟩) (t ⟨r.1 + 2, by omega⟩ - y); linarith)
        rcases lt_or_gt_of_ne hzne with hlt | hgt
        · exact hzL ⟨lt_of_le_of_lt hle1 hzI.1,
            lt_of_lt_of_eq hlt (hr.symm.trans (congrArg t (Fin.ext rfl)))⟩
        · exact (hzR ⟨lt_of_eq_of_lt ((congrArg t (Fin.ext rfl)).trans hr) hgt,
            lt_of_lt_of_le hzI.2 hle2⟩).trans heq.symm
    · rintro ⟨j, rfl⟩
      exact mem_jumpSet_of_adjacent_ne ht_mono ht0 htm hcell ⟨2 * j.1, by omega⟩
        ((hadj_c ⟨2 * j.1, by omega⟩).mpr ⟨j.1, by ring⟩)
  have hjump : jumpCount lam (TauCeti.W1p.gradient h) = n := by
    rw [jumpCount_congr_ae hgrad, jumpCount_def, hjump_set, Set.ncard_range_of_injective]
    · simp
    · intro a b hab; have hidx := ht_mono.injective hab; ext; simp at hidx; omega
  have hg'_int : IntervalIntegrable g' volume 0 lam :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hlam0.le).2
      ((alternatingGrad_memLp lam n firstOne).integrable one_le_two)
  have hseg_grad_int : ∀ k : Fin n,
      ∫ s in ((k : ℝ) * ell)..(((k : ℝ) + 1) * ell), g' s = ell / lam := by
    intro k
    have hcongr : ∀ᵐ s ∂volume, s ∈ Ι ((k : ℝ) * ell) (((k : ℝ) + 1) * ell) →
        g' s = if decide (Even k.1) == firstOne then
          segmentTemplateOneDeriv lam ell (s - (k : ℝ) * ell)
        else segmentTemplateTwoDeriv lam ell (s - (k : ℝ) * ell) := by
      filter_upwards [volume.ae_ne (((k : ℝ) + 1) * ell)] with s hne hs
      rw [uIoc_of_le (by linarith)] at hs; exact hg'_seg k hs.1.le (lt_of_le_of_ne hs.2 hne)
    rw [intervalIntegral.integral_congr_ae hcongr]
    have hsh := intervalIntegral.integral_comp_sub_right
      (fun u ↦ if decide (Even k.1) == firstOne then
        segmentTemplateOneDeriv lam ell u else segmentTemplateTwoDeriv lam ell u)
      ((k : ℝ) * ell) (a := (k : ℝ) * ell) (b := ((k : ℝ) + 1) * ell)
    rw [sub_self, show ((k : ℝ) + 1) * ell - (k : ℝ) * ell = ell by ring] at hsh
    rw [hsh]; split_ifs
    · dsimp only [segmentTemplateOneDeriv]
      rw [integral_ite_lt hell_lam_pos.le hell_lam_lt.le]; ring
    · dsimp only [segmentTemplateTwoDeriv]; rw [integral_ite_lt (by linarith) (by linarith)]; ring
  let segPt : Fin (n + 1) → ℝ := fun m ↦ (m : ℝ) * ell
  have hsegPt_mono : StrictMono segPt := fun a b hab ↦
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) hell_pos
  have hsegPt_last : segPt (Fin.last n) = lam := by
    dsimp only [segPt, ell]; simp; field_simp [hn_pos.ne']
  have hprefix_int : ∀ m ≤ n, ∫ s in (0 : ℝ)..((m : ℝ) * ell), g' s = (m : ℝ) * (ell / lam) := by
    intro m hm; induction m with
    | zero => simp
    | succ m' ih =>
      have hm' : m' ≤ n := Nat.le_of_succ_le hm
      have hsub : uIcc (0 : ℝ) (((m' + 1 : ℕ) : ℝ) * ell) ⊆ uIcc 0 lam := by
        rw [uIcc_of_le (by positivity), uIcc_of_le hlam0.le]; refine Icc_subset_Icc le_rfl ?_
        have hle : (((m' + 1 : ℕ) : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hm
        exact (mul_le_mul_of_nonneg_right hle hell_pos.le).trans_eq
          (by dsimp only [ell]; field_simp [hn_pos.ne'])
      have hbound_mid : (m' : ℝ) * ell ≤ ((m' + 1 : ℕ) : ℝ) * ell := by push_cast; nlinarith
      have hstep := hseg_grad_int ⟨m', hm⟩; dsimp only [Fin.val_mk] at hstep
      rw [← integral_split_at (hg'_int.mono_set hsub) (by positivity) hbound_mid, ih hm']
      push_cast at hstep ⊢; rw [hstep]; ring
  have hbc0 : TauCeti.W1p.intervalRepresentativeL hlam h ⟨0, ⟨le_rfl, hlam.le⟩⟩ = 0 := by
    rw [hrep]; simp
  have hbc1 : TauCeti.W1p.intervalRepresentativeL hlam h ⟨lam, ⟨hlam.le, le_rfl⟩⟩ = 1 := by
    rw [hrep]
    have hlam_eq : (n : ℝ) * ell = lam := by dsimp only [ell]; field_simp [hn_pos.ne']
    have hp := hprefix_int n le_rfl; rw [hlam_eq] at hp
    change 0 + ∫ s in (0 : ℝ)..lam, g' s = 1
    rw [hp, zero_add]; dsimp only [ell]; field_simp [hn_pos.ne', hlam0.ne']
  have hbin : ∀ᵐ y ∂volume.restrict (Ioo 0 lam),
      TauCeti.W1p.gradient h y = 0 ∨ TauCeti.W1p.gradient h y = 1 := by
    filter_upwards [hgrad, ae_restrict_mem measurableSet_Ioo] with y hy hyI
    rw [hy]; change g' y = 0 ∨ g' y = 1
    have hq_nonneg : 0 ≤ y / ell := div_nonneg hyI.1.le hell_pos.le
    have hq_lt : Nat.floor (y / ell) < n := by
      rw [Nat.floor_lt hq_nonneg, div_lt_iff₀ hell_pos]
      have hlam_eq : (n : ℝ) * ell = lam := by dsimp only [ell]; field_simp [hn_pos.ne']
      linarith [hyI.2]
    let k : Fin n := ⟨Nat.floor (y / ell), hq_lt⟩
    rw [hg'_seg k ((le_div_iff₀ hell_pos).mp (Nat.floor_le hq_nonneg))
      ((div_lt_iff₀ hell_pos).mp (Nat.lt_floor_add_one _))]
    dsimp only [segmentTemplateOneDeriv, segmentTemplateTwoDeriv]; split_ifs <;> simp
  refine ⟨hpa, hjump, ?_⟩
  rw [sharpFoundationEnergy_eq_of_adm W mu lam hlam h ⟨hpa, hbin, hbc0, hbc1⟩, hjump,
    EReal.coe_eq_coe_iff]
  dsimp only [equalLengthEnergy]; rw [mul_comm (surfaceEnergyConst W) (n : ℝ)]; congr 1
  let F : ℝ → ℝ := fun y ↦ g' y * (y - lam * (0 + ∫ s in (0 : ℝ)..y, g' s)) ^ 2
  have hcongr_F : ∫ y in (0 : ℝ)..lam,
      TauCeti.W1p.gradient h y * (y - lam * TauCeti.W1p.value h y) ^ 2 =
      ∫ y in (0 : ℝ)..lam, F y := by
    rw [intervalIntegral.integral_of_le hlam0.le, intervalIntegral.integral_of_le hlam0.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hgrad, hval] with y hy1 hy2; dsimp only [F]; rw [hy1, hy2]
  rw [hcongr_F]
  have hF_int : IntervalIntegrable F volume 0 lam := by
    refine ⟨(intervalIntegrable_foundation_of_binary hlam h hbin).1.congr_fun_ae ?_, ?_⟩
    · rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [hgrad, ae_restrict_mem measurableSet_Ioo] with y hy1 hyI
      dsimp only [F]; rw [hy1, projIcc_of_mem hlam0.le (Ioo_subset_Icc_self hyI), hrep]
    · rw [Ioc_eq_empty (not_lt.mpr hlam0.le)]; exact integrableOn_empty
  rw [integral_sum_partition hsegPt_mono (by simp [segPt]) hsegPt_last hF_int]
  have hseg_F : ∀ k : Fin n,
      ∫ y in (segPt k.castSucc)..(segPt k.succ), F y =
        (2 * ((lam - 1) ^ 2 / (6 * lam ^ 3))) * ell ^ 3 := by
    intro k; dsimp only [segPt, Fin.val_castSucc, Fin.val_succ]
    have hbound_mid : (k : ℝ) * ell ≤ ((k.1 + 1 : ℕ) : ℝ) * ell := by push_cast; nlinarith
    have hcongr : ∀ᵐ y ∂volume, y ∈ Ι ((k : ℝ) * ell) (((k.1 + 1 : ℕ) : ℝ) * ell) →
        F y = (if decide (Even k.1) == firstOne then
          segmentTemplateOneDeriv lam ell (y - (k : ℝ) * ell) *
            (y - (k : ℝ) * ell - lam * segmentTemplateOne lam ell (y - (k : ℝ) * ell)) ^ 2
        else
          segmentTemplateTwoDeriv lam ell (y - (k : ℝ) * ell) *
            (y - (k : ℝ) * ell - lam * segmentTemplateTwo lam ell (y - (k : ℝ) * ell)) ^ 2) := by
      filter_upwards [volume.ae_ne (((k.1 + 1 : ℕ) : ℝ) * ell)] with y hne hy
      rw [uIoc_of_le hbound_mid] at hy
      have hlt : y < ((k : ℝ) + 1) * ell := by push_cast at hy hne ⊢; exact lt_of_le_of_ne hy.2 hne
      have hge : (k : ℝ) * ell ≤ y := hy.1.le
      dsimp only [F]; rw [hg'_seg k hge hlt]
      have hprim_y : 0 + ∫ s in (0 : ℝ)..y, g' s =
          (k : ℝ) * (ell / lam) +
            (if decide (Even k.1) == firstOne then
              segmentTemplateOne lam ell (y - (k : ℝ) * ell)
            else segmentTemplateTwo lam ell (y - (k : ℝ) * ell)) := by
        have hy_nonneg : 0 ≤ y := by
          have := hy.1; linarith [show (0 : ℝ) ≤ (k : ℝ) * ell by positivity]
        have hsub_y : uIcc (0 : ℝ) y ⊆ uIcc 0 lam := by
          rw [uIcc_of_le hy_nonneg, uIcc_of_le hlam0.le]; refine Icc_subset_Icc le_rfl ?_
          have hle : ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast k.2
          exact hlt.le.trans ((mul_le_mul_of_nonneg_right hle hell_pos.le).trans_eq
            (by dsimp only [ell]; field_simp [hn_pos.ne']))
        rw [zero_add, ← integral_split_at (hg'_int.mono_set hsub_y) (by positivity) hge,
          hprefix_int k.1 k.2.le]; congr 1
        have hcongr_y : ∀ᵐ s ∂volume, s ∈ Ι ((k : ℝ) * ell) y →
            g' s = if decide (Even k.1) == firstOne then
              segmentTemplateOneDeriv lam ell (s - (k : ℝ) * ell)
            else segmentTemplateTwoDeriv lam ell (s - (k : ℝ) * ell) := by
          filter_upwards with s hs; rw [uIoc_of_le hge] at hs
          exact hg'_seg k hs.1.le (hs.2.trans_lt hlt)
        rw [intervalIntegral.integral_congr_ae hcongr_y]
        have hsh := intervalIntegral.integral_comp_sub_right
          (fun u ↦ if decide (Even k.1) == firstOne then
            segmentTemplateOneDeriv lam ell u else segmentTemplateTwoDeriv lam ell u)
          ((k : ℝ) * ell) (a := (k : ℝ) * ell) (b := y)
        rw [sub_self] at hsh; rw [hsh]
        have hu0 : 0 ≤ y - (k : ℝ) * ell := sub_nonneg.mpr hge
        split_ifs
        · exact segmentTemplateOne_integral_deriv hlam1.le hell_pos.le hu0
        · exact segmentTemplateTwo_integral_deriv hlam1.le hell_pos.le hu0
      rw [hprim_y]
      have hlin : ∀ u : ℝ, y - lam * ((k : ℝ) * (ell / lam) + u) = (y - (k : ℝ) * ell) - lam * u :=
        fun u ↦ by field_simp [hlam0.ne']; ring
      rw [hlin]; split_ifs <;> rfl
    rw [intervalIntegral.integral_congr_ae hcongr]
    have hsh := intervalIntegral.integral_comp_sub_right
      (fun u ↦ if decide (Even k.1) == firstOne then
        segmentTemplateOneDeriv lam ell u * (u - lam * segmentTemplateOne lam ell u) ^ 2
      else segmentTemplateTwoDeriv lam ell u * (u - lam * segmentTemplateTwo lam ell u) ^ 2)
      ((k : ℝ) * ell) (a := (k : ℝ) * ell) (b := ((k.1 + 1 : ℕ) : ℝ) * ell)
    rw [sub_self, show (((k.1 + 1 : ℕ) : ℝ)) * ell - (k : ℝ) * ell = ell by push_cast; ring] at hsh
    rw [hsh]; split_ifs
    · have h1 := segmentTemplateOne_foundation_integral 2 lam ell hlam1.le hell_pos.le
      norm_num at h1; rw [h1]; ring
    · have h2 := segmentTemplateTwo_foundation_integral 2 lam ell hlam1.le hell_pos.le
      norm_num at h2; rw [h2]; ring
  simp_rw [hseg_F, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [ell]; field_simp [hlam0.ne', hn_pos.ne']

/-- Admissibility, exact jump count `n`, and energy `V_n` (`\label{eq17}`) of
`alternatingConfigOne` for `λ > 1` and `n ≥ 1`. -/
theorem alternatingConfigOne_spec (W : ℝ → ℝ) (mu lam : ℝ) (hlam1 : 1 < lam) (hlam : 0 < lam)
    {n : ℕ} (hn : 1 ≤ n) :
    IsPiecewiseAffineOnInterval lam (alternatingConfigOne lam hlam n) ∧
      jumpCount lam (TauCeti.W1p.gradient (alternatingConfigOne lam hlam n)) = n ∧
      sharpFoundationEnergy W mu lam hlam (alternatingConfigOne lam hlam n) =
        (equalLengthEnergy W mu lam n : EReal) :=
  alternatingConfig_properties W mu lam hlam1 hlam hn true

/-- Admissibility, exact jump count `n`, and energy `V_n` (`\label{eq17}`) of
`alternatingConfigTwo` for `λ > 1` and `n ≥ 1`. -/
theorem alternatingConfigTwo_spec (W : ℝ → ℝ) (mu lam : ℝ) (hlam1 : 1 < lam) (hlam : 0 < lam)
    {n : ℕ} (hn : 1 ≤ n) :
    IsPiecewiseAffineOnInterval lam (alternatingConfigTwo lam hlam n) ∧
      jumpCount lam (TauCeti.W1p.gradient (alternatingConfigTwo lam hlam n)) = n ∧
      sharpFoundationEnergy W mu lam hlam (alternatingConfigTwo lam hlam n) =
        (equalLengthEnergy W mu lam n : EReal) :=
  alternatingConfig_properties W mu lam hlam1 hlam hn false

/-! ### Global Lower Bound `V_{#D(h')} ≤ V[h]` -/

private lemma sum_cube_ge_of_sum_eq_one {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ)
    (ha : ∀ j : Fin n, 0 ≤ a j) (hsum : ∑ j : Fin n, a j = 1) :
    1 / (n : ℝ) ^ 2 ≤ ∑ j : Fin n, a j ^ 3 := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpt : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      3 * (1 / (n : ℝ)) ^ 2 * (a j - 1 / (n : ℝ)) + (1 / (n : ℝ)) ^ 3 ≤ a j ^ 3 := fun j _ ↦ by
    have hj := ha j
    have hid : a j ^ 3 - (3 * (1 / (n : ℝ)) ^ 2 * (a j - 1 / (n : ℝ)) + (1 / (n : ℝ)) ^ 3) =
        (a j - 1 / (n : ℝ)) ^ 2 * (a j + 2 / (n : ℝ)) := by ring
    linarith [mul_nonneg (sq_nonneg (a j - 1 / (n : ℝ))) (by positivity : 0 ≤ a j + 2 / (n : ℝ))]
  have hle := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have hid : 3 * (1 / (n : ℝ)) ^ 2 * (1 - (n : ℝ) * (1 / (n : ℝ))) +
      (n : ℝ) * (1 / (n : ℝ)) ^ 3 = 1 / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']; ring
  linarith

private lemma sum_adjacent_fin_succ {n : ℕ} (hn : 1 ≤ n) (g : Fin (n + 1) → ℝ) :
    ∑ j ∈ (Finset.univ : Finset (Fin n)), (g ⟨j.1, by omega⟩ + g ⟨j.1 + 1, by omega⟩) =
      ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))),
        (if i.1 = 0 ∨ i.1 = n then (1 : ℝ) else 2) * g i := by
  have hL : ∑ j ∈ (Finset.univ : Finset (Fin n)),
      (g ⟨j.1, by omega⟩ + g ⟨j.1 + 1, by omega⟩) =
      (∑ j : Fin n, g j.castSucc) + (∑ j : Fin n, g j.succ) := Finset.sum_add_distrib
  have hcast := Fin.sum_univ_castSucc g; have hsucc := Fin.sum_univ_succ g
  have hR : ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      (if i.1 = 0 ∨ i.1 = n then (1 : ℝ) else 2) * g i =
      2 * (∑ i : Fin (n + 1), g i) - g 0 - g (Fin.last n) := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
        (if i.1 = 0 ∨ i.1 = n then (1 : ℝ) else 2) * g i =
          2 * g i - (if i = 0 then g i else 0) - (if i = Fin.last n then g i else 0) :=
      fun i _ ↦ by
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
        split_ifs <;> first | omega | ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ (0 : Fin (n + 1)),
      Finset.sum_ite_eq' Finset.univ (Fin.last n)]; simp
  rw [hL, hR]; linarith

/-- **Global lower bound (`V_{#D(h')} ≤ V[h]`, Section 4, lines 954–979)**: for any `λ > 1`,
`μ > 0`, and `h ∈ H¹(0, λ)` with `V[h] < ∞`, setting `n := #D(h')`, we have `1 ≤ n` and
`V_n ≤ V[h]`. -/
theorem sharpFoundationEnergy_ge_equalLengthEnergy {W : ℝ → ℝ} (hW : IsStoredEnergy W)
    {mu lam : ℝ} (hmu : 0 < mu) (hlam1 : 1 < lam) (hlam : 0 < lam) {h : H1Interval lam}
    (hlt : sharpFoundationEnergy W mu lam hlam h < ⊤) :
    1 ≤ jumpCount lam (TauCeti.W1p.gradient h) ∧
      (equalLengthEnergy W mu lam (jumpCount lam (TauCeti.W1p.gradient h)) : EReal) ≤
        sharpFoundationEnergy W mu lam hlam h := by
  have hadm := (sharpFoundationEnergy_lt_top_iff W mu lam hlam h).mp hlt
  have hpos_jump := (jumpCount_pos_of_sharpFoundationEnergy_lt_top hW hmu hlam1 hlam hlt).1
  refine ⟨hpos_jump, ?_⟩
  rw [sharpFoundationEnergy_eq_of_adm W mu lam hlam h hadm, EReal.coe_le_coe_iff]
  obtain ⟨k, s, d, hk, hs, hs0, hsk, hu, hd_bin, hd_alt⟩ :=
    exists_reduced_partition hadm.1 hadm.2.1
  have hjump_set : jumpSet lam (TauCeti.W1p.gradient h) =
      Set.range (fun i : Fin (k - 1) ↦ s ⟨i.1 + 1, by omega⟩) := by
    refine Subset.antisymm (jumpSet_subset_interior_breakpoints hs hs0 hsk hu) ?_
    rintro _ ⟨i, rfl⟩; exact mem_jumpSet_of_adjacent_ne hs hs0 hsk hu i (hd_alt i)
  set n := jumpCount lam (TauCeti.W1p.gradient h)
  have hn_eq : n = k - 1 := by
    dsimp only [n]; rw [jumpCount_def, hjump_set, Set.ncard_range_of_injective]
    · simp
    · intro a b hab; have hidx := hs.injective hab; ext; simp at hidx; omega
  have hk_eq : k = n + 1 := by omega
  subst hk_eq; dsimp only [equalLengthEnergy]
  suffices hfund_bound : mu * (lam - 1) ^ 2 / (6 * (n : ℝ) ^ 2) ≤
      (mu / 2) * ∫ y in (0 : ℝ)..lam,
        TauCeti.W1p.gradient h y * (y - lam * TauCeti.W1p.value h y) ^ 2 by linarith
  let rep : ℝ → ℝ := fun y ↦
    TauCeti.W1p.intervalRepresentativeL hlam h (projIcc 0 lam hlam.le y)
  let F : ℝ → ℝ := fun y ↦ TauCeti.W1p.gradient h y * (y - lam * rep y) ^ 2
  have hF_congr : ∫ y in (0 : ℝ)..lam,
      TauCeti.W1p.gradient h y * (y - lam * TauCeti.W1p.value h y) ^ 2 =
      ∫ y in (0 : ℝ)..lam, F y := by
    rw [intervalIntegral.integral_of_le hlam.le, intervalIntegral.integral_of_le hlam.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hlam h] with y hy
    dsimp only [F, rep]; rw [hy]
  rw [hF_congr, integral_sum_partition hs hs0 hsk
    (intervalIntegrable_foundation_of_binary hlam h hadm.2.1)]
  have hrep_cell : ∀ (i : Fin (n + 1)) {y : ℝ}, y ∈ Icc (s i.castSucc) (s i.succ) →
      rep y = rep (s i.castSucc) + d i * (y - s i.castSucc) := by
    intro i y hy
    have h0_ti : 0 ≤ s i.castSucc := hs0 ▸ hs.monotone (Fin.zero_le _)
    have hy_lam : y ≤ lam := hy.2.trans (hsk ▸ hs.monotone (Fin.le_last _))
    have hftc := integral_gradient_eq_sub_rep hlam h h0_ti hy.1 hy_lam
    have hu_sub : (TauCeti.W1p.gradient h : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (s i.castSucc) y)] fun _ ↦ d i :=
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hy.2) (hu i)
    rw [integral_congr_ae hu_sub, setIntegral_const, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hy.1), smul_eq_mul] at hftc
    dsimp only [rep]
    rw [projIcc_of_mem hlam.le ⟨h0_ti.trans hy.1, hy_lam⟩,
      projIcc_of_mem hlam.le ⟨h0_ti, hy.1.trans hy_lam⟩]; linarith
  let adj : Fin (n + 1) → ℝ := fun i ↦ if i.1 = 0 ∨ i.1 = n then 1 else 2
  have hcell_lb : ∀ i : Fin (n + 1),
      adj i * d i * ((lam - 1) ^ 2 / 3) * ((s i.succ - s i.castSucc) / adj i) ^ 3 ≤
        ∫ y in (s i.castSucc)..(s i.succ), F y := by
    intro i; have hle_i : s i.castSucc ≤ s i.succ := (hs i.castSucc_lt_succ).le
    rcases hd_bin i with hdi0 | hdi1
    · rw [hdi0]; simp only [mul_zero, zero_mul]
      have hF0 : F =ᵐ[volume.restrict (Ioo (s i.castSucc) (s i.succ))] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hu i] with y hy; dsimp only [F]; rw [hy, hdi0, zero_mul]
      rw [intervalIntegral.integral_of_le hle_i, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        integral_congr_ae hF0, integral_zero]
    · have hcongr : ∀ᵐ y ∂volume, y ∈ Ι (s i.castSucc) (s i.succ) →
          F y =
            ((s i.castSucc - lam * rep (s i.castSucc)) - (lam - 1) * (y - s i.castSucc)) ^ 2 := by
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (hu i),
          volume.ae_ne (s i.succ)] with y hyu hne hyI
        rw [uIoc_of_le hle_i] at hyI; dsimp only [F]
        have hy_oo : y ∈ Ioo (s i.castSucc) (s i.succ) := ⟨hyI.1, lt_of_le_of_ne hyI.2 hne⟩
        rw [hyu hy_oo, hdi1, one_mul, hrep_cell i (Ioo_subset_Icc_self hy_oo), hdi1, one_mul]
        congr 1; ring
      rw [intervalIntegral.integral_congr_ae hcongr]; dsimp only [adj]
      by_cases hbd : i.1 = 0 ∨ i.1 = n
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbd h), hdi1, one_mul, div_one]
        have hcase : s i.castSucc - lam * rep (s i.castSucc) = 0 ∨
            s i.castSucc - lam * rep (s i.castSucc) = (lam - 1) * (s i.succ - s i.castSucc) := by
          rcases hbd with hi0 | hin
          · left
            have hs_i : s i.castSucc = 0 := (congrArg s (Fin.ext (by simp [hi0]))).trans hs0
            have hrep0 : rep 0 = 0 := by
              dsimp only [rep]; rw [projIcc_of_mem hlam.le ⟨le_rfl, hlam.le⟩]; exact hadm.2.2.1
            rw [hs_i, hrep0]; ring
          · right
            have hs_succ : s i.succ = lam := (congrArg s (Fin.ext (by simp [hin]))).trans hsk
            have hrep_lam : rep lam = 1 := by
              dsimp only [rep]; rw [projIcc_of_mem hlam.le ⟨hlam.le, le_rfl⟩]; exact hadm.2.2.2
            have hrep_top := hrep_cell i (right_mem_Icc.mpr hle_i)
            rw [hs_succ, hrep_lam, hdi1, one_mul] at hrep_top
            have hrep_s : rep (s i.castSucc) = 1 - (lam - s i.castSucc) := by linarith
            rw [hs_succ, hrep_s]; ring
        rw [integral_sq_affine_boundary hcase]; ring_nf; exact le_rfl
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbd), hdi1, mul_one]
        have hge := integral_sq_affine_ge (a := s i.castSucc) (b := s i.succ)
          (α := s i.castSucc - lam * rep (s i.castSucc)) (β := lam - 1) hle_i
        have heq_alg : 2 * ((lam - 1) ^ 2 / 3) * ((s i.succ - s i.castSucc) / 2) ^ 3 =
            ((s i.succ - s i.castSucc) ^ 3 * (lam - 1) ^ 2) / 12 := by ring
        rw [heq_alg]; exact hge
  let eff : Fin n → ℝ := fun j ↦
    let iL : Fin (n + 1) := ⟨j.1, by omega⟩; let iR : Fin (n + 1) := ⟨j.1 + 1, by omega⟩
    if d iL = 1 then (s iL.succ - s iL.castSucc) / adj iL
    else (s iR.succ - s iR.castSucc) / adj iR
  have heff_nonneg : ∀ j : Fin n, 0 ≤ eff j := fun j ↦ by
    dsimp only [eff, adj]; split_ifs <;>
      exact div_nonneg (sub_nonneg.mpr (hs Fin.castSucc_lt_succ).le) (by norm_num)
  have heff_decomp : ∀ (p : ℕ) (j : Fin n),
      eff j ^ p =
        d ⟨j.1, by omega⟩ * ((s (⟨j.1, by omega⟩ : Fin (n + 1)).succ -
          s (⟨j.1, by omega⟩ : Fin (n + 1)).castSucc) / adj ⟨j.1, by omega⟩) ^ p +
        d ⟨j.1 + 1, by omega⟩ * ((s (⟨j.1 + 1, by omega⟩ : Fin (n + 1)).succ -
          s (⟨j.1 + 1, by omega⟩ : Fin (n + 1)).castSucc) / adj ⟨j.1 + 1, by omega⟩) ^ p := by
    intro p j; have halt := hd_alt j
    rcases hd_bin ⟨j.1, by omega⟩ with hL0 | hL1 <;>
      rcases hd_bin ⟨j.1 + 1, by omega⟩ with hR0 | hR1
    · exact absurd (hL0.trans hR0.symm) halt
    · dsimp only [eff]; simp only [hL0, hR1]; norm_num
    · dsimp only [eff]; simp only [hL1, hR0]; norm_num
    · exact absurd (hL1.trans hR1.symm) halt
  let g1 : Fin (n + 1) → ℝ := fun i ↦ d i * ((s i.succ - s i.castSucc) / adj i)
  let g3 : Fin (n + 1) → ℝ := fun i ↦ d i * ((s i.succ - s i.castSucc) / adj i) ^ 3
  have heff_sum : ∑ j : Fin n, eff j = 1 := by
    rw [Finset.sum_congr rfl (fun j _ ↦ by simpa only [pow_one] using heff_decomp 1 j),
      sum_adjacent_fin_succ hpos_jump g1]
    have hadj_cancel : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
        (if i.1 = 0 ∨ i.1 = n then (1 : ℝ) else 2) * g1 i =
          d i * (s i.succ - s i.castSucc) := fun i _ ↦ by
      dsimp only [g1, adj]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hadj_cancel]
    have hgrad_cells : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
        d i * (s i.succ - s i.castSucc) =
          ∫ y in (s i.castSucc)..(s i.succ), TauCeti.W1p.gradient h y := fun i _ ↦ by
      have hlen := (hs i.castSucc_lt_succ).le
      rw [intervalIntegral.integral_of_le hlen, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        integral_congr_ae (hu i), setIntegral_const, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hlen), smul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hgrad_cells]
    have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 lam)) := ⟨by simp⟩
    have hint_g : IntervalIntegrable (TauCeti.W1p.gradient h) volume 0 lam :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hlam.le).2
        ((Lp.memLp (TauCeti.W1p.gradient h)).integrable one_le_two)
    rw [← integral_sum_partition hs hs0 hsk hint_g, intervalIntegral.integral_of_le hlam.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      integral_gradient_eq_sub_rep hlam h le_rfl hlam.le le_rfl,
      hadm.2.2.1, hadm.2.2.2, sub_zero]
  have heff_cube_sum :
      ((lam - 1) ^ 2 / 3) * ∑ j : Fin n, eff j ^ 3 ≤
        ∑ i : Fin (n + 1), ∫ y in (s i.castSucc)..(s i.succ), F y := by
    rw [Finset.sum_congr rfl (fun j _ ↦ heff_decomp 3 j),
      sum_adjacent_fin_succ hpos_jump g3, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hli := hcell_lb i
    have heq_lhs : ((lam - 1) ^ 2 / 3) *
        ((if i.1 = 0 ∨ i.1 = n then (1 : ℝ) else 2) * g3 i) =
        adj i * d i * ((lam - 1) ^ 2 / 3) * ((s i.succ - s i.castSucc) / adj i) ^ 3 := by
      dsimp only [g3, adj]; ring
    linarith
  have hpow3 := sum_cube_ge_of_sum_eq_one hpos_jump eff heff_nonneg heff_sum
  have hmul_mu : (mu / 2) * (((lam - 1) ^ 2 / 3) * (1 / (n : ℝ) ^ 2)) ≤
      (mu / 2) * ∑ i : Fin (n + 1), ∫ y in (s i.castSucc)..(s i.succ), F y :=
    mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hpow3 (by positivity)).trans heff_cube_sum) (by positivity)
  linarith [(by ring : mu * (lam - 1) ^ 2 / (6 * (n : ℝ) ^ 2) =
    (mu / 2) * (((lam - 1) ^ 2 / 3) * (1 / (n : ℝ) ^ 2)))]

/-! ### Crack-Count Rounding, Optimal Crack Count (`\label{nlambda}`), and Theorem 4 -/

/-- Custom rounding operator `⟦x⟧` (lines 981–988) selecting the integer `n ≥ 1` that minimizes
`V_n` for `x = (μ (λ - 1)² / (3 C_{W*}))^{1/3}`. -/
def crackCountRounding (x : ℝ) : ℕ :=
  if x < 1 then 1
  else
    let m := Nat.floor x
    if x ^ 3 * (2 * (m : ℝ) + 1) ≤ 2 * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 then m else m + 1

/-- `1 ≤ ⟦x⟧` for every `x : ℝ`. -/
theorem crackCountRounding_pos (x : ℝ) : 1 ≤ crackCountRounding x := by
  dsimp only [crackCountRounding]; split_ifs with hx1 hcmp
  · exact le_rfl
  · exact Nat.le_floor (by exact_mod_cast not_lt.mp hx1)
  · omega

/-- Monotonicity of `crackCountRounding` on `ℝ`. -/
theorem crackCountRounding_mono : Monotone crackCountRounding := by
  intro x y hxy; dsimp only [crackCountRounding]
  by_cases hy1 : y < 1
  · have hx1 : x < 1 := lt_of_le_of_lt hxy hy1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx1 h), ite_eq_left_iff.mpr (fun h ↦ absurd hy1 h)]
  · by_cases hx1 : x < 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx1 h)]; exact crackCountRounding_pos y
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx1), ite_eq_right_iff.mpr (fun h ↦ absurd h hy1)]
      set mx := Nat.floor x; set my := Nat.floor y
      have hmx_le_my : mx ≤ my := Nat.floor_mono hxy
      by_cases hfl : mx = my
      · rw [hfl]; split_ifs with hcx hcy hcy <;> try omega
        have hpow := pow_le_pow_left₀ (zero_le_one.trans (not_lt.mp hx1)) hxy 3
        linarith [mul_le_mul_of_nonneg_right hpow (by positivity : (0 : ℝ) ≤ 2 * (my : ℝ) + 1)]
      · split_ifs <;> omega

/-- `crackCountRounding` minimizes `equalLengthEnergy` over all `k ≥ 1`. -/
theorem equalLengthEnergy_crackCountRounding_le (W : ℝ → ℝ) {mu lam : ℝ}
    (hC : 0 < surfaceEnergyConst W) (hmu : 0 < mu) (hlam1 : 1 < lam) {k : ℕ} (hk : 1 ≤ k) :
    let x := (mu * (lam - 1) ^ 2 / (3 * surfaceEnergyConst W)) ^ ((1 : ℝ) / 3)
    equalLengthEnergy W mu lam (crackCountRounding x) ≤ equalLengthEnergy W mu lam k := by
  intro x; set C := surfaceEnergyConst W
  have hx_nonneg : 0 ≤ x := Real.rpow_nonneg (by positivity) _
  have hx_cube : x ^ 3 = mu * (lam - 1) ^ 2 / (3 * C) := by
    dsimp only [x, C]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hdiff : ∀ j : ℕ, 1 ≤ j →
      equalLengthEnergy W mu lam (j + 1) - equalLengthEnergy W mu lam j =
        C * (1 - x ^ 3 * (2 * (j : ℝ) + 1) / (2 * (j : ℝ) ^ 2 * ((j : ℝ) + 1) ^ 2)) := by
    intro j hj; have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
    dsimp only [equalLengthEnergy]; rw [hx_cube]; push_cast; field_simp [hC.ne', hj_pos.ne']; ring
  have hstep_lt : ∀ j : ℕ, 1 ≤ j → (j + 1 : ℝ) ≤ x →
      equalLengthEnergy W mu lam (j + 1) < equalLengthEnergy W mu lam j := by
    intro j hj hle; have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
    rw [← sub_neg, hdiff j hj]; refine mul_neg_of_pos_of_neg hC (sub_neg.mpr ?_)
    rw [one_lt_div (by positivity)]
    have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1) hle 3
    have hpoly : 2 * (j : ℝ) ^ 2 * ((j : ℝ) + 1) ^ 2 < ((j : ℝ) + 1) ^ 3 * (2 * (j : ℝ) + 1) := by
      nlinarith [sq_nonneg (j : ℝ)]
    linarith [mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ 2 * (j : ℝ) + 1)]
  have hstep_gt : ∀ j : ℕ, 1 ≤ j → x < (j : ℝ) →
      equalLengthEnergy W mu lam j < equalLengthEnergy W mu lam (j + 1) := by
    intro j hj hlt; have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
    rw [← sub_pos, hdiff j hj]; refine mul_pos hC (sub_pos.mpr ?_)
    rw [div_lt_one (by positivity)]
    have hpow : x ^ 3 < (j : ℝ) ^ 3 := pow_lt_pow_left₀ hlt hx_nonneg (by decide)
    have hpoly : (j : ℝ) ^ 3 * (2 * (j : ℝ) + 1) < 2 * (j : ℝ) ^ 2 * ((j : ℝ) + 1) ^ 2 := by
      nlinarith [sq_nonneg (j : ℝ)]
    linarith [mul_lt_mul_of_pos_right hpow (by positivity : 0 < 2 * (j : ℝ) + 1)]
  have hmono_down : ∀ a b : ℕ, 1 ≤ a → a ≤ b → (b : ℝ) ≤ x →
      equalLengthEnergy W mu lam b ≤ equalLengthEnergy W mu lam a := by
    intro a b ha hab hbx; induction hab with
    | refl => exact le_rfl
    | @step b' hab' ih =>
      exact (hstep_lt b' (ha.trans hab') (by exact_mod_cast hbx)).le.trans
        (ih ((Nat.cast_le.mpr (Nat.le_succ b')).trans (by exact_mod_cast hbx)))
  have hmono_up : ∀ a b : ℕ, 1 ≤ a → x < (a : ℝ) → a ≤ b →
      equalLengthEnergy W mu lam a ≤ equalLengthEnergy W mu lam b := by
    intro a b ha hxa hab; induction hab with
    | refl => exact le_rfl
    | @step b' hab' ih =>
      exact ih.trans (hstep_gt b' (ha.trans hab') (hxa.trans_le (Nat.cast_le.mpr hab'))).le
  dsimp only [crackCountRounding]
  by_cases hx1 : x < 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx1 h)]
    exact hmono_up 1 k le_rfl (by exact_mod_cast hx1) hk
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx1)]
    set m := Nat.floor x
    have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast not_lt.mp hx1)
    have hmx : (m : ℝ) ≤ x := Nat.floor_le hx_nonneg
    have hup_k : m < k → equalLengthEnergy W mu lam (m + 1) ≤ equalLengthEnergy W mu lam k :=
      fun hmk ↦ hmono_up (m + 1) k (by omega)
        (by push_cast; exact Nat.lt_floor_add_one x) (Nat.succ_le_of_lt hmk)
    split_ifs with hcmp
    · have hm_le : equalLengthEnergy W mu lam m ≤ equalLengthEnergy W mu lam (m + 1) := by
        rw [← sub_nonneg, hdiff m hm1]
        exact mul_nonneg hC.le (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hcmp))
      rcases le_or_gt k m with hkm | hmk
      · exact hmono_down k m hk hkm hmx
      · exact hm_le.trans (hup_k hmk)
    · have hm1_le : equalLengthEnergy W mu lam (m + 1) ≤ equalLengthEnergy W mu lam m := by
        rw [← sub_nonpos, hdiff m hm1]
        refine mul_nonpos_of_nonneg_of_nonpos hC.le (sub_nonpos.mpr ?_)
        rw [one_le_div (by positivity)]; linarith
      rcases le_or_gt k m with hkm | hmk
      · exact hm1_le.trans (hmono_down k m hk hkm hmx)
      · exact hup_k hmk

/-- Optimal number of cracks `n(λ)` (`\label{nlambda}`). -/
def optimalCrackCount (W : ℝ → ℝ) (mu lam : ℝ) : ℕ :=
  crackCountRounding ((mu * (lam - 1) ^ 2 / (3 * surfaceEnergyConst W)) ^ ((1 : ℝ) / 3))

/-- **Theorem 4 (`\label{nlambda}`, lines 990–1001)**: for `hW : IsStoredEnergy W`, `μ > 0`, and
`λ > 1`, both equal-length `n`-segment alternating configurations (`alternatingConfigOne` and
`alternatingConfigTwo`) with `n = optimalCrackCount W μ λ` attain the global minimum of
`sharpFoundationEnergy W μ λ hlam` over all `h : H1Interval lam`. -/
theorem theorem_4_minimizing_configurations {W : ℝ → ℝ} (hW : IsStoredEnergy W)
    {mu lam : ℝ} (hmu : 0 < mu) (hlam1 : 1 < lam) (hlam : 0 < lam) :
    let n := optimalCrackCount W mu lam
    1 ≤ n ∧
      sharpFoundationEnergy W mu lam hlam (alternatingConfigOne lam hlam n) =
        (equalLengthEnergy W mu lam n : EReal) ∧
      sharpFoundationEnergy W mu lam hlam (alternatingConfigTwo lam hlam n) =
        (equalLengthEnergy W mu lam n : EReal) ∧
      (∀ h : H1Interval lam,
        sharpFoundationEnergy W mu lam hlam (alternatingConfigOne lam hlam n) ≤
          sharpFoundationEnergy W mu lam hlam h) ∧
      (∀ h : H1Interval lam,
        sharpFoundationEnergy W mu lam hlam (alternatingConfigTwo lam hlam n) ≤
          sharpFoundationEnergy W mu lam hlam h) := by
  intro n; have hn : 1 ≤ n := crackCountRounding_pos _
  have h1 := (alternatingConfigOne_spec W mu lam hlam1 hlam hn).2.2
  have h2 := (alternatingConfigTwo_spec W mu lam hlam1 hlam hn).2.2
  have hmin : ∀ h : H1Interval lam,
      (equalLengthEnergy W mu lam n : EReal) ≤ sharpFoundationEnergy W mu lam hlam h := by
    intro h; rcases eq_top_or_lt_top (sharpFoundationEnergy W mu lam hlam h) with htop | hlt
    · rw [htop]; exact le_top
    · obtain ⟨hk, hle⟩ := sharpFoundationEnergy_ge_equalLengthEnergy hW hmu hlam1 hlam hlt
      exact (EReal.coe_le_coe_iff.mpr (equalLengthEnergy_crackCountRounding_le W
        (surfaceEnergyConst_pos hW) hmu hlam1 hk)).trans hle
  exact ⟨hn, h1, h2, fun h ↦ h1.symm ▸ hmin h, fun h ↦ h2.symm ▸ hmin h⟩

/-- **Monotonicity of optimal crack count (Section 4, lines 1213–1220)**: for `0 ≤ μ` and
`1 < λ₁ ≤ λ₂`, `optimalCrackCount W μ λ₁ ≤ optimalCrackCount W μ λ₂`. -/
theorem optimalCrackCount_mono {W : ℝ → ℝ} (hW : IsStoredEnergy W) {mu lam1 lam2 : ℝ}
    (hmu : 0 ≤ mu) (hlam1 : 1 < lam1) (hle : lam1 ≤ lam2) :
    optimalCrackCount W mu lam1 ≤ optimalCrackCount W mu lam2 := by
  have hC : 0 < surfaceEnergyConst W := surfaceEnergyConst_pos hW
  dsimp only [optimalCrackCount]
  refine crackCountRounding_mono (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) 2) hmu) (by positivity)) (by norm_num))

/-- **Lennard-Jones-type benchmark (Section 4, lines 1003–1018)**: for `W(F) = (1 - F⁻¹)²`
(`W*(H) = H(1 - H)²`), `μ = 200`, and `λ = 3/2`, the optimal crack count is `4`, with
`2.057 < V_3 < 2.058` and `2.029 < V_4 < 2.030`. -/
theorem lennardJones_example_crack_count_four :
    optimalCrackCount lennardJonesEnergy 200 (3 / 2) = 4 ∧
      (2.057 : ℝ) < equalLengthEnergy lennardJonesEnergy 200 (3 / 2) 3 ∧
      equalLengthEnergy lennardJonesEnergy 200 (3 / 2) 3 < (2.058 : ℝ) ∧
      (2.029 : ℝ) < equalLengthEnergy lennardJonesEnergy 200 (3 / 2) 4 ∧
      equalLengthEnergy lennardJonesEnergy 200 (3 / 2) 4 < (2.030 : ℝ) := by
  have hC := surfaceEnergyConst_lennardJonesEnergy
  have hsqrt_lo : (1.4142 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hsqrt_hi : Real.sqrt 2 < (1.4143 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hx_eq :
      ((200 : ℝ) * ((3 / 2 : ℝ) - 1) ^ 2 / (3 * surfaceEnergyConst lennardJonesEnergy)) ^
        ((1 : ℝ) / 3) = 5 / Real.sqrt 2 := by
    rw [hC, show (200 : ℝ) * ((3 / 2 : ℝ) - 1) ^ 2 / (3 * (4 * Real.sqrt 2 / 15)) =
        (5 / Real.sqrt 2) ^ 3 by field_simp [hs_ne]; nlinarith [hsq],
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hfloor : Nat.floor (5 / Real.sqrt 2) = 3 :=
    (Nat.floor_eq_iff (by positivity)).2 ⟨by norm_num; rw [le_div_iff₀ (by positivity)]; linarith,
      by norm_num; rw [div_lt_iff₀ (by positivity)]; linarith⟩
  have hopt : optimalCrackCount lennardJonesEnergy 200 (3 / 2) = 4 := by
    dsimp only [optimalCrackCount, crackCountRounding]
    rw [hx_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h (by
      rw [not_lt, le_div_iff₀ (by positivity)]; linarith)), hfloor,
      (show (5 / Real.sqrt 2) ^ 3 = 125 * Real.sqrt 2 / 4 by field_simp [hs_ne]; nlinarith [hsq])]
    norm_num; linarith
  have hV : ∀ k : ℕ, equalLengthEnergy lennardJonesEnergy 200 (3 / 2) k =
      k * (4 * Real.sqrt 2 / 15) + 25 / (3 * (k : ℝ) ^ 2) := fun k ↦ by
    dsimp only [equalLengthEnergy]; rw [hC]; ring
  refine ⟨hopt, by rw [hV 3]; norm_num; linarith, by rw [hV 3]; norm_num; linarith,
    by rw [hV 4]; norm_num; linarith, by rw [hV 4]; norm_num; linarith⟩

end Papers.arxiv_2403_00838
