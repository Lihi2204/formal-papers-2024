module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Aguilar, Karina Behera, Tron Omland,
   Nicole Wu, "On the Bures metric, C*-norm, and the quantum metric", arXiv:2406.07219,
   https://arxiv.org/abs/2406.07219v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07219.CStarBuresTopology
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Strict Fineness of the $C^*$-Norm Topology over the Bures Topology on $C([0,1])$

This module formalizes Section 2.2 of Aguilar, Behera, Omland, and Wu
(`arXiv:2406.07219`):

* `lebesgueTrace`, `isTracialState_lebesgueTrace`, `isFaithful_lebesgueTrace`: the faithful tracial
  state $\rho(f) = \int_0^1 f(x)\,dx$ on the unital commutative $C^*$-algebra $C([0,1])$.
* `tentDensitySeq` and `oneDensity`: the sequence $(f_n)_{n \ge 1}$ of piecewise-linear densities
  in Eq. and the constant density $f \equiv 1$ in $D_\rho(C([0,1]))$.
* `buresFidelity_tentDensitySeq_oneDensity` and `buresDist_tentDensitySeq_oneDensity`: exact
  evaluations $\rho(\sqrt{f_n}\sqrt{f}) = 1 - \frac{3 - 2\sqrt{2}}{3n}$ and
  $d_B^\rho(f_n, f) = \sqrt{\frac{3 - 2\sqrt{2}}{3n}} \to 0$.
* `one_le_norm_tentDensitySeq_sub_oneDensity` and `not_tendsto_norm_tentDensitySeq`: failure of
  uniform ($C^*$-norm) convergence since $|f_n(1) - f(1)| = 1$ for every $n \ge 1$.
* `strictlyFiner_cstarTopology_buresTopology`: the $C^*$-norm topology
  on $D_\rho(C([0,1]))$ is strictly finer than the Bures metric topology.

## Main declarations

* `Papers.arxiv_2406_07219.UnitInterval`
* `Papers.arxiv_2406_07219.lebesgueTrace`
* `Papers.arxiv_2406_07219.isTracialState_lebesgueTrace`
* `Papers.arxiv_2406_07219.isFaithful_lebesgueTrace`
* `Papers.arxiv_2406_07219.tentDensitySeq`
* `Papers.arxiv_2406_07219.oneDensity`
* `Papers.arxiv_2406_07219.buresFidelity_tentDensitySeq_oneDensity`
* `Papers.arxiv_2406_07219.buresDist_tentDensitySeq_oneDensity`
* `Papers.arxiv_2406_07219.not_tendsto_norm_tentDensitySeq`
* `Papers.arxiv_2406_07219.strictlyFiner_cstarTopology_buresTopology`

## Source correspondence

* `main.tex`: `\label{p:strictly-finer}`, `\label{eq:sequence}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder NNReal Topology
open Filter MeasureTheory CStarAlgebra PositiveLinearMap PaperLib.CStarAlgebra
  PaperLib.PositiveLinearMap

namespace Papers.arxiv_2406_07219

/-- The compact unit interval `[0, 1] ⊂ ℝ`. -/
abbrev UnitInterval : Type :=
  Set.Icc (0 : ℝ) 1

section LebesgueTrace

/-- Extension by zero of a continuous function `f : C([0, 1], ℂ)` to `ℝ`. -/
noncomputable def extendUnitInterval (f : C(UnitInterval, ℂ)) (x : ℝ) : ℂ :=
  if hx : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0

private lemma extendUnitInterval_of_mem {f : C(UnitInterval, ℂ)} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    extendUnitInterval f x = f ⟨x, hx⟩ := by
  simp only [extendUnitInterval, hx, ↓reduceDIte]

private lemma intervalIntegrable_extendUnitInterval (f : C(UnitInterval, ℂ)) :
    IntervalIntegrable (extendUnitInterval f) volume 0 1 := by
  let g : ℝ → ℂ := fun x ↦ f (Set.projIcc (0 : ℝ) 1 zero_le_one x)
  have hg_cont : Continuous g := f.continuous.comp continuous_projIcc
  refine (hg_cont.intervalIntegrable 0 1).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  have hx' : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hx
  rw [extendUnitInterval_of_mem hx']
  dsimp [g]
  rw [Set.projIcc_of_mem zero_le_one hx']

private lemma continuousMap_nonneg_apply {f : C(UnitInterval, ℂ)} (hf : 0 ≤ f)
    (t : UnitInterval) : (0 : ℂ) ≤ f t := by
  obtain ⟨g, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hf
  simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply]
  exact star_mul_self_nonneg (g t)

private lemma lebesgueTraceVal_nonneg {f : C(UnitInterval, ℂ)} (hf : 0 ≤ f) :
    (0 : ℂ) ≤ ∫ x in (0 : ℝ)..1, extendUnitInterval f x := by
  have hint := intervalIntegrable_extendUnitInterval f
  have hre_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (extendUnitInterval f x).re := by
    intro x hx
    rw [extendUnitInterval_of_mem hx]
    exact (Complex.le_def.mp (continuousMap_nonneg_apply hf ⟨x, hx⟩)).1
  have him_zero : ∀ x ∈ Set.Icc (0 : ℝ) 1, (extendUnitInterval f x).im = 0 := by
    intro x hx
    rw [extendUnitInterval_of_mem hx]
    exact (Complex.le_def.mp (continuousMap_nonneg_apply hf ⟨x, hx⟩)).2.symm
  rw [Complex.le_def]
  refine ⟨?_, ?_⟩
  · change 0 ≤ RCLike.re (∫ x in (0 : ℝ)..1, extendUnitInterval f x)
    rw [← intervalIntegral.intervalIntegral_re hint]
    exact intervalIntegral.integral_nonneg zero_le_one hre_nonneg
  · change 0 = RCLike.im (∫ x in (0 : ℝ)..1, extendUnitInterval f x)
    rw [← intervalIntegral.intervalIntegral_im hint]
    change 0 = ∫ x in (0 : ℝ)..1, (extendUnitInterval f x).im
    have hcongr : ∫ x in (0 : ℝ)..1, (extendUnitInterval f x).im = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact him_zero x hx
    rw [hcongr, intervalIntegral.integral_zero]

/-- The Lebesgue integration functional `ρ(f) = ∫_0^1 f(x) dx` on `C([0, 1], ℂ)`. -/
noncomputable def lebesgueTrace : C(UnitInterval, ℂ) →ₚ[ℂ] ℂ where
  toFun f := ∫ x in (0 : ℝ)..1, extendUnitInterval f x
  map_add' f g := by
    have hcongr : extendUnitInterval (f + g) =
        fun x ↦ extendUnitInterval f x + extendUnitInterval g x := by
      ext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp [extendUnitInterval_of_mem hx]
      · simp [extendUnitInterval, hx]
    rw [hcongr, intervalIntegral.integral_add (intervalIntegrable_extendUnitInterval f)
      (intervalIntegrable_extendUnitInterval g)]
  map_smul' c f := by
    have hcongr : extendUnitInterval (c • f) = fun x ↦ c * extendUnitInterval f x := by
      ext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp [extendUnitInterval_of_mem hx]
      · simp [extendUnitInterval, hx]
    rw [hcongr, intervalIntegral.integral_const_mul]
    rfl
  monotone' f g hfg := by
    have hsub : 0 ≤ g - f := sub_nonneg.mpr hfg
    have hpos := lebesgueTraceVal_nonneg hsub
    have hadd : (∫ x in (0 : ℝ)..1, extendUnitInterval (g - f) x) =
        (∫ x in (0 : ℝ)..1, extendUnitInterval g x) -
          (∫ x in (0 : ℝ)..1, extendUnitInterval f x) := by
      have hcongr : extendUnitInterval (g - f) =
          fun x ↦ extendUnitInterval g x - extendUnitInterval f x := by
        ext x
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · simp [extendUnitInterval_of_mem hx]
        · simp [extendUnitInterval, hx]
      rw [hcongr, intervalIntegral.integral_sub (intervalIntegrable_extendUnitInterval g)
        (intervalIntegrable_extendUnitInterval f)]
    rw [hadd] at hpos
    exact sub_nonneg.mp hpos

/-- Evaluation formula `lebesgueTrace f = ∫ x in 0..1, extendUnitInterval f x`. -/
lemma lebesgueTrace_apply (f : C(UnitInterval, ℂ)) :
    lebesgueTrace f = ∫ x in (0 : ℝ)..1, extendUnitInterval f x :=
  rfl

/-- `lebesgueTrace` is a tracial state on `C([0, 1], ℂ)`. -/
theorem isTracialState_lebesgueTrace : lebesgueTrace.IsTracialState := by
  refine ⟨?_, fun f g ↦ by rw [mul_comm]⟩
  rw [lebesgueTrace_apply]
  have hcongr : ∫ x in (0 : ℝ)..1, extendUnitInterval 1 x = ∫ _ in (0 : ℝ)..1, (1 : ℂ) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    rw [extendUnitInterval_of_mem hx, ContinuousMap.one_apply]
  rw [hcongr, intervalIntegral.integral_const]
  norm_num

/-- `lebesgueTrace` is faithful on `C([0, 1], ℂ)`. -/
theorem isFaithful_lebesgueTrace : lebesgueTrace.IsFaithful := by
  intro f hf0
  by_contra hne
  have hex : ∃ t₀ : UnitInterval, f t₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (ContinuousMap.ext hall)
  obtain ⟨t₀, ht₀⟩ := hex
  let g : ℝ → ℝ := fun x ↦ ‖f (Set.projIcc (0 : ℝ) 1 zero_le_one x)‖ ^ 2
  have hg_cont : Continuous g :=
    (f.continuous.comp continuous_projIcc).norm.pow 2
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := fun _ ↦ sq_nonneg _
  have hgt₀ : 0 < g t₀.1 := by
    dsimp [g]
    rw [Set.projIcc_of_mem zero_le_one t₀.2]
    exact sq_pos_of_pos (norm_pos_iff.mpr ht₀)
  have hre0 : ∫ x in (0 : ℝ)..1, g x = 0 := by
    have hcongr : ∫ x in (0 : ℝ)..1, g x =
        ∫ x in (0 : ℝ)..1, (extendUnitInterval (star f * f) x).re := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      rw [extendUnitInterval_of_mem hx]
      dsimp [g]
      rw [Set.projIcc_of_mem zero_le_one hx]
      change ‖f ⟨x, hx⟩‖ ^ 2 = (star (f ⟨x, hx⟩) * f ⟨x, hx⟩).re
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hcongr]
    change ∫ x in (0 : ℝ)..1, RCLike.re (extendUnitInterval (star f * f) x) = 0
    rw [intervalIntegral.intervalIntegral_re
      (intervalIntegrable_extendUnitInterval (star f * f))]
    change (lebesgueTrace (star f * f)).re = 0
    rw [hf0, Complex.zero_re]
  have hae := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall hg_nonneg) (hg_cont.intervalIntegrable 0 1)).mp hre0
  have heq_ioc : Set.EqOn g 0 (Set.Ioc (0 : ℝ) 1) := by
    intro x₀ hx₀
    by_contra hx₀_ne
    have hx₀_pos : 0 < g x₀ := lt_of_le_of_ne (hg_nonneg x₀) (Ne.symm hx₀_ne)
    have hopen : IsOpen ({x : ℝ | 0 < g x} ∩ Set.Ioo (0 : ℝ) 1) :=
      (isOpen_lt continuous_const hg_cont).inter isOpen_Ioo
    have hne_empty : ({x : ℝ | 0 < g x} ∩ Set.Ioo (0 : ℝ) 1).Nonempty := by
      rcases lt_or_eq_of_le hx₀.2 with hx₀_lt | rfl
      · exact ⟨x₀, hx₀_pos, hx₀.1, hx₀_lt⟩
      · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := 1))
          (g 1 / 2) (half_pos hx₀_pos)
        let y := 1 - min (δ / 2) (1 / 2)
        have hy_mem : y ∈ Set.Ioo (0 : ℝ) 1 := by
          have hm_pos : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
          have hm_le : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
          exact ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
        have hy_dist : dist y 1 < δ := by
          rw [Real.dist_eq]
          have hm_pos : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
          have hm_le : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
          rw [abs_of_neg (by dsimp [y]; linarith)]
          dsimp [y]; linarith
        have hy_pos : 0 < g y := by
          have := hball hy_dist
          rw [Real.dist_eq] at this
          linarith [(abs_lt.mp this).1]
        exact ⟨y, hy_pos, hy_mem⟩
    have hmeas_pos : 0 < volume ({x : ℝ | 0 < g x} ∩ Set.Ioo (0 : ℝ) 1) :=
      hopen.measure_pos volume hne_empty
    have hsub : {x : ℝ | 0 < g x} ∩ Set.Ioo (0 : ℝ) 1 ⊆
        {x | g x ≠ 0} ∩ (Set.Ioc (0 : ℝ) 1 ∪ Set.Ioc 1 0) := by
      rintro x ⟨hx_pos, hx_ioo⟩
      exact ⟨hx_pos.ne', Or.inl (Set.Ioo_subset_Ioc_self hx_ioo)⟩
    have hnull : volume ({x | g x ≠ 0} ∩ (Set.Ioc (0 : ℝ) 1 ∪ Set.Ioc 1 0)) = 0 := by
      rw [← Measure.restrict_apply' (measurableSet_Ioc.union measurableSet_Ioc)]
      exact ae_iff.mp hae
    exact hmeas_pos.ne' (measure_mono_null hsub hnull)
  have hg0 : g t₀.1 = 0 := by
    rcases eq_or_lt_of_le t₀.2.1 with h0 | hpos
    · have hseq : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have hg_seq : Tendsto (fun k : ℕ ↦ g ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (g 0)) :=
        (hg_cont.continuousAt (x := 0)).tendsto.comp hseq
      have hg_zero : (fun k : ℕ ↦ g ((k + 1 : ℕ) : ℝ)⁻¹) = fun _ ↦ 0 := by
        ext k
        have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hk_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        exact heq_ioc ⟨inv_pos.mpr hk_pos, inv_le_one_of_one_le₀ hk_ge⟩
      rw [hg_zero] at hg_seq
      have h0_eq : g 0 = 0 := tendsto_nhds_unique hg_seq tendsto_const_nhds
      rw [← h0, h0_eq]
    · exact heq_ioc ⟨hpos, t₀.2.2⟩
  linarith

end LebesgueTrace

section TentSequence

/-- The piecewise-linear real tent function `f_n` from Eq.. -/
noncomputable def tentFunReal (n : ℕ) (x : ℝ) : ℝ :=
  max (min (2 * (n : ℝ) * x) 1) (2 * (n : ℝ) * x - 2 * (n : ℝ) + 2)

lemma continuous_tentFunReal (n : ℕ) : Continuous (tentFunReal n) :=
  ((continuous_const.mul continuous_id).min continuous_const).max
    (((continuous_const.mul continuous_id).sub continuous_const).add continuous_const)

private lemma tentFunReal_nonneg {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ tentFunReal n x := by
  refine le_max_of_le_left (le_min ?_ zero_le_one)
  positivity

private lemma tentFunReal_eq_left {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (_hx0 : 0 ≤ x) (hx1 : x ≤ (2 * (n : ℝ))⁻¹) :
    tentFunReal n x = 2 * (n : ℝ) * x := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 2 * (n : ℝ) * x ≤ 1 := by
    calc 2 * (n : ℝ) * x
      _ ≤ 2 * (n : ℝ) * (2 * (n : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hx1 (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have h2 : 2 * (n : ℝ) * x - 2 * (n : ℝ) + 2 ≤ 2 * (n : ℝ) * x := by linarith
  dsimp [tentFunReal]
  rw [min_eq_left h1, max_eq_left h2]

private lemma tentFunReal_eq_mid {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx0 : (2 * (n : ℝ))⁻¹ ≤ x) (hx1 : x ≤ 1 - (2 * (n : ℝ))⁻¹) :
    tentFunReal n x = 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 1 ≤ 2 * (n : ℝ) * x := by
    calc (1 : ℝ)
      _ = 2 * (n : ℝ) * (2 * (n : ℝ))⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
      _ ≤ 2 * (n : ℝ) * x := mul_le_mul_of_nonneg_left hx0 (by positivity)
  have h2 : 2 * (n : ℝ) * x - 2 * (n : ℝ) + 2 ≤ 1 := by
    have hmul : 2 * (n : ℝ) * x ≤ 2 * (n : ℝ) * (1 - (2 * (n : ℝ))⁻¹) :=
      mul_le_mul_of_nonneg_left hx1 (by positivity)
    have hcancel : 2 * (n : ℝ) * (1 - (2 * (n : ℝ))⁻¹) = 2 * (n : ℝ) - 1 := by
      rw [mul_sub, mul_one, mul_inv_cancel₀ (by positivity)]
    linarith
  dsimp [tentFunReal]
  rw [min_eq_right h1, max_eq_left h2]

private lemma tentFunReal_eq_right {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx0 : 1 - (2 * (n : ℝ))⁻¹ ≤ x) :
    tentFunReal n x = 2 * (n : ℝ) * x - 2 * (n : ℝ) + 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv_le : (2 * (n : ℝ))⁻¹ ≤ 1 - (2 * (n : ℝ))⁻¹ := by
    have hle : (2 * (n : ℝ))⁻¹ ≤ (2 : ℝ)⁻¹ :=
      inv_anti₀ zero_lt_two (by linarith)
    linarith
  have h1 : 1 ≤ 2 * (n : ℝ) * x := by
    calc (1 : ℝ)
      _ = 2 * (n : ℝ) * (2 * (n : ℝ))⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
      _ ≤ 2 * (n : ℝ) * x :=
          mul_le_mul_of_nonneg_left (hinv_le.trans hx0) (by positivity)
  have h2 : 1 ≤ 2 * (n : ℝ) * x - 2 * (n : ℝ) + 2 := by
    have hmul : 2 * (n : ℝ) * (1 - (2 * (n : ℝ))⁻¹) ≤ 2 * (n : ℝ) * x :=
      mul_le_mul_of_nonneg_left hx0 (by positivity)
    have hcancel : 2 * (n : ℝ) * (1 - (2 * (n : ℝ))⁻¹) = 2 * (n : ℝ) - 1 := by
      rw [mul_sub, mul_one, mul_inv_cancel₀ (by positivity)]
    linarith
  dsimp [tentFunReal]
  rw [min_eq_right h1, max_eq_right h2]

private lemma integral_tentFunReal {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..1, tentFunReal n x = 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set a : ℝ := (2 * (n : ℝ))⁻¹
  set b : ℝ := 1 - a
  have ha0 : 0 ≤ a := by positivity
  have hab : a ≤ b := by
    have ha_le : a ≤ (2 : ℝ)⁻¹ := by
      dsimp [a]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact inv_anti₀ zero_lt_two (by linarith)
    dsimp [b]
    linarith
  have hb1 : b ≤ 1 := by dsimp [b]; linarith
  have hint : IntervalIntegrable (tentFunReal n) volume 0 1 :=
    (continuous_tentFunReal n).intervalIntegrable 0 1
  have hint_0b : IntervalIntegrable (tentFunReal n) volume 0 b :=
    hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le (ha0.trans hab) hb1))
  have hsplit : ∫ x in (0 : ℝ)..1, tentFunReal n x =
      (∫ x in (0 : ℝ)..a, tentFunReal n x) +
        ((∫ x in a..b, tentFunReal n x) + ∫ x in b..1, tentFunReal n x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0b
          (hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le (ha0.trans hab) hb1))),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hint_0b.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ha0 hab)))
          (hint_0b.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ha0 hab)))]
    exact add_assoc _ _ _
  have hI1 : ∫ x in (0 : ℝ)..a, tentFunReal n x = (4 * (n : ℝ))⁻¹ := by
    have hcongr : ∫ x in (0 : ℝ)..a, tentFunReal n x = ∫ x in (0 : ℝ)..a, 2 * (n : ℝ) * x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le ha0] at hx
      exact tentFunReal_eq_left hn hx.1 hx.2
    rw [hcongr, intervalIntegral.integral_const_mul, integral_id]
    dsimp [a]
    field_simp [hn_ne]
    ring
  have hI2 : ∫ x in a..b, tentFunReal n x = 1 - (n : ℝ)⁻¹ := by
    have hcongr : ∫ x in a..b, tentFunReal n x = ∫ _ in a..b, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hab] at hx
      exact tentFunReal_eq_mid hn hx.1 hx.2
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    dsimp [b, a]
    field_simp [hn_ne]
    ring
  have hI3 : ∫ x in b..1, tentFunReal n x = 3 * (4 * (n : ℝ))⁻¹ := by
    have hcongr : ∫ x in b..1, tentFunReal n x =
        ∫ x in b..1, (2 * (n : ℝ) * x + (-2 * (n : ℝ) + 2)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hb1] at hx
      rw [tentFunReal_eq_right hn hx.1]
      ring
    rw [hcongr,
      intervalIntegral.integral_add (f := fun x : ℝ ↦ 2 * (n : ℝ) * x)
        (g := fun _ : ℝ ↦ -2 * (n : ℝ) + 2)
        ((continuous_const.mul continuous_id).intervalIntegrable b 1)
        (continuous_const.intervalIntegrable b 1),
      intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    dsimp [b, a]
    field_simp [hn_ne]
    ring
  rw [hsplit, hI1, hI2, hI3]
  field_simp [hn_ne]
  ring

private lemma integral_sqrt_tentFunReal {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..1, Real.sqrt (tentFunReal n x) = 1 - (3 - 2 * Real.sqrt 2) / (3 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set a : ℝ := (2 * (n : ℝ))⁻¹
  set b : ℝ := 1 - a
  have ha0 : 0 ≤ a := by positivity
  have hab : a ≤ b := by
    have ha_le : a ≤ (2 : ℝ)⁻¹ := by
      dsimp [a]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact inv_anti₀ zero_lt_two (by linarith)
    dsimp [b]
    linarith
  have hb1 : b ≤ 1 := by dsimp [b]; linarith
  have hint : IntervalIntegrable (fun x ↦ Real.sqrt (tentFunReal n x)) volume 0 1 :=
    (Real.continuous_sqrt.comp (continuous_tentFunReal n)).intervalIntegrable 0 1
  have hint_0b : IntervalIntegrable (fun x ↦ Real.sqrt (tentFunReal n x)) volume 0 b :=
    hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le (ha0.trans hab) hb1))
  have hsplit : ∫ x in (0 : ℝ)..1, Real.sqrt (tentFunReal n x) =
      (∫ x in (0 : ℝ)..a, Real.sqrt (tentFunReal n x)) +
        ((∫ x in a..b, Real.sqrt (tentFunReal n x)) +
          ∫ x in b..1, Real.sqrt (tentFunReal n x)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0b
          (hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le (ha0.trans hab) hb1))),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hint_0b.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ha0 hab)))
          (hint_0b.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ha0 hab)))]
    exact add_assoc _ _ _
  have hI1 : ∫ x in (0 : ℝ)..a, Real.sqrt (tentFunReal n x) = (3 * (n : ℝ))⁻¹ := by
    have hcongr : ∫ x in (0 : ℝ)..a, Real.sqrt (tentFunReal n x) =
        Real.sqrt (2 * (n : ℝ)) * ∫ x in (0 : ℝ)..a, x ^ ((1 : ℝ) / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le ha0] at hx
      rw [tentFunReal_eq_left hn hx.1 hx.2, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow x]
    rw [hcongr, integral_rpow (Or.inl (by norm_num))]
    have ha_rpow : a ^ ((1 : ℝ) / 2 + 1) = a * Real.sqrt a := by
      have h32 : (1 : ℝ) / 2 + 1 = 1 + 1 / 2 := by norm_num
      rw [h32, Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [Real.zero_rpow (by norm_num), sub_zero, ha_rpow]
    have hsqrt_cancel : Real.sqrt (2 * (n : ℝ)) * Real.sqrt a = 1 := by
      dsimp [a]
      rw [← Real.sqrt_mul (by positivity), mul_inv_cancel₀ (by positivity), Real.sqrt_one]
    calc Real.sqrt (2 * (n : ℝ)) * (a * Real.sqrt a / ((1 : ℝ) / 2 + 1))
      _ = (Real.sqrt (2 * (n : ℝ)) * Real.sqrt a) * a / ((1 : ℝ) / 2 + 1) := by ring
      _ = 1 * a / ((1 : ℝ) / 2 + 1) := by rw [hsqrt_cancel]
      _ = (3 * (n : ℝ))⁻¹ := by
          dsimp [a]
          field_simp [hn_ne]
          ring
  have hI2 : ∫ x in a..b, Real.sqrt (tentFunReal n x) = 1 - (n : ℝ)⁻¹ := by
    have hcongr : ∫ x in a..b, Real.sqrt (tentFunReal n x) = ∫ _ in a..b, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hab] at hx
      rw [tentFunReal_eq_mid hn hx.1 hx.2, Real.sqrt_one]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    dsimp [b, a]
    field_simp [hn_ne]
    ring
  have hI3 : ∫ x in b..1, Real.sqrt (tentFunReal n x) = (2 * Real.sqrt 2 - 1) / (3 * (n : ℝ)) := by
    have hcongr : ∫ x in b..1, Real.sqrt (tentFunReal n x) =
        ∫ x in b..1, Real.sqrt (2 * (n : ℝ) * x + (-2 * (n : ℝ) + 2)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hb1] at hx
      rw [tentFunReal_eq_right hn hx.1]
      ring_nf
    rw [hcongr, intervalIntegral.integral_comp_mul_left
          (f := fun u : ℝ ↦ Real.sqrt (u + (-2 * (n : ℝ) + 2))) (by positivity),
        intervalIntegral.integral_comp_add_right Real.sqrt (-2 * (n : ℝ) + 2)]
    have hlo : 2 * (n : ℝ) * b + (-2 * (n : ℝ) + 2) = 1 := by
      dsimp [b, a]
      field_simp [hn_ne]
      ring
    have hhi : 2 * (n : ℝ) * 1 + (-2 * (n : ℝ) + 2) = 2 := by ring
    rw [hlo, hhi]
    have hpow : ∫ u in (1 : ℝ)..2, Real.sqrt u = ∫ u in (1 : ℝ)..2, u ^ ((1 : ℝ) / 2) :=
      intervalIntegral.integral_congr fun u _ ↦ Real.sqrt_eq_rpow u
    rw [hpow, integral_rpow (Or.inl (by norm_num))]
    have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2 + 1) = 2 * Real.sqrt 2 := by
      have h32 : (1 : ℝ) / 2 + 1 = 1 + 1 / 2 := by norm_num
      rw [h32, Real.rpow_add zero_lt_two, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have h1 : (1 : ℝ) ^ ((1 : ℝ) / 2 + 1) = 1 := Real.one_rpow _
    rw [h2, h1, smul_eq_mul]
    field_simp [hn_ne]
    ring
  rw [hsplit, hI1, hI2, hI3]
  field_simp [hn_ne]
  ring

/-- The continuous function `f_n ∈ C([0, 1], ℂ)` from Eq.. -/
noncomputable def tentContinuousMap (n : ℕ) : C(UnitInterval, ℂ) where
  toFun t := (tentFunReal n t.1 : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp
    ((continuous_tentFunReal n).comp continuous_subtype_val)

lemma tentContinuousMap_nonneg (n : ℕ) : 0 ≤ tentContinuousMap n := by
  let g : C(UnitInterval, ℂ) :=
    { toFun := fun t ↦ (Real.sqrt (tentFunReal n t.1) : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp
        ((Real.continuous_sqrt.comp (continuous_tentFunReal n)).comp continuous_subtype_val) }
  have hsq : star g * g = tentContinuousMap n := by
    ext t
    simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, RCLike.star_def,
      tentContinuousMap, ContinuousMap.coe_mk, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (tentFunReal_nonneg t.2.1), g]
  rw [← hsq]
  exact star_mul_self_nonneg g

lemma lebesgueTrace_tentContinuousMap {n : ℕ} (hn : 1 ≤ n) :
    lebesgueTrace (tentContinuousMap n) = 1 := by
  rw [lebesgueTrace_apply]
  have hcongr : ∫ x in (0 : ℝ)..1, extendUnitInterval (tentContinuousMap n) x =
      ((∫ x in (0 : ℝ)..1, tentFunReal n x : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    rw [extendUnitInterval_of_mem hx]
    rfl
  rw [hcongr, integral_tentFunReal hn, Complex.ofReal_one]

/-- The sequence `(f_n)_{n ≥ 1}` of continuous density elements in `D_ρ(C([0, 1]))` defined in
Eq.. -/
noncomputable def tentDensitySeq (n : ℕ) (hn : 1 ≤ n) :
    densitySpace (C(UnitInterval, ℂ)) lebesgueTrace :=
  ⟨tentContinuousMap n, ⟨tentContinuousMap_nonneg n, lebesgueTrace_tentContinuousMap hn⟩⟩

/-- The constant density function `f(x) = 1` in `D_ρ(C([0, 1]))`. -/
noncomputable def oneDensity :
    densitySpace (C(UnitInterval, ℂ)) lebesgueTrace :=
  ⟨1, ⟨zero_le_one, isTracialState_lebesgueTrace.1⟩⟩

private lemma cfc_sqrt_tentContinuousMap_apply {n : ℕ} (t : UnitInterval) :
    CFC.sqrt (tentContinuousMap n) t = (Real.sqrt (tentFunReal n t.1) : ℂ) := by
  have hnonneg : 0 ≤ CFC.sqrt (tentContinuousMap n) t :=
    continuousMap_nonneg_apply (CFC.sqrt_nonneg _) t
  have hsq : CFC.sqrt (tentContinuousMap n) t * CFC.sqrt (tentContinuousMap n) t =
      (tentFunReal n t.1 : ℂ) := by
    have h := congrArg (fun g : C(UnitInterval, ℂ) ↦ g t)
      (CFC.sqrt_mul_sqrt_self (tentContinuousMap n) (tentContinuousMap_nonneg n))
    simpa [tentContinuousMap] using h
  have hre_nonneg : 0 ≤ (CFC.sqrt (tentContinuousMap n) t).re :=
    (Complex.le_def.mp hnonneg).1
  have him_zero : (CFC.sqrt (tentContinuousMap n) t).im = 0 :=
    (Complex.le_def.mp hnonneg).2.symm
  have hre_sq : (CFC.sqrt (tentContinuousMap n) t).re * (CFC.sqrt (tentContinuousMap n) t).re =
      tentFunReal n t.1 := by
    have := congrArg Complex.re hsq
    simpa [Complex.mul_re, him_zero] using this
  have hre_eq : (CFC.sqrt (tentContinuousMap n) t).re = Real.sqrt (tentFunReal n t.1) :=
    ((Real.sqrt_eq_iff_mul_self_eq (tentFunReal_nonneg (n := n) t.2.1) hre_nonneg).mpr
      hre_sq.symm).symm
  exact Complex.ext hre_eq him_zero

/-- Exact Bures fidelity `ρ(|√f_n √f|) = 1 - (3 - 2√2) / (3n)` for `n ≥ 1`. -/
theorem buresFidelity_tentDensitySeq_oneDensity (n : ℕ) (hn : 1 ≤ n) :
    buresFidelity lebesgueTrace (tentDensitySeq n hn).1 oneDensity.1 =
      1 - (3 - 2 * Real.sqrt 2) / (3 * (n : ℝ)) := by
  have habs : cstarAbs (CFC.sqrt (tentDensitySeq n hn).1 * CFC.sqrt oneDensity.1) =
      CFC.sqrt (tentContinuousMap n) := by
    have h1 : (tentDensitySeq n hn).1 = tentContinuousMap n := rfl
    have h2 : oneDensity.1 = (1 : C(UnitInterval, ℂ)) := rfl
    have hsqrt1 : CFC.sqrt (1 : C(UnitInterval, ℂ)) = 1 :=
      (CFC.sqrt_eq_iff (1 : C(UnitInterval, ℂ)) 1 zero_le_one zero_le_one).mpr (mul_one 1)
    rw [h1, h2, hsqrt1, mul_one]
    exact cstarAbs_of_nonneg (CFC.sqrt_nonneg _)
  rw [buresFidelity_def, habs, lebesgueTrace_apply]
  have hcongr : ∫ x in (0 : ℝ)..1, extendUnitInterval (CFC.sqrt (tentContinuousMap n)) x =
      ((∫ x in (0 : ℝ)..1, Real.sqrt (tentFunReal n x) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    rw [extendUnitInterval_of_mem hx, cfc_sqrt_tentContinuousMap_apply]
  rw [hcongr, Complex.ofReal_re, integral_sqrt_tentFunReal hn]

/-- Exact Bures distance `d_B^ρ(f_n, f) = √((3 - 2√2) / (3n))` for `n ≥ 1`. -/
theorem buresDist_tentDensitySeq_oneDensity (n : ℕ) (hn : 1 ≤ n) :
    buresDist lebesgueTrace (tentDensitySeq n hn) oneDensity =
      Real.sqrt ((3 - 2 * Real.sqrt 2) / (3 * (n : ℝ))) := by
  rw [buresDist_def, buresFidelity_tentDensitySeq_oneDensity n hn]
  ring_nf

/-- Convergence `lim_{n → ∞} d_B^ρ(f_{n+1}, f) = 0` in the Bures metric. -/
theorem tendsto_buresDist_tentDensitySeq_oneDensity :
    Tendsto
      (fun n : ℕ ↦ buresDist lebesgueTrace (tentDensitySeq (n + 1) (Nat.succ_pos n)) oneDensity)
      atTop (𝓝 0) := by
  have heq :
      (fun n : ℕ ↦ buresDist lebesgueTrace (tentDensitySeq (n + 1) (Nat.succ_pos n)) oneDensity) =
      fun n : ℕ ↦ Real.sqrt ((3 - 2 * Real.sqrt 2) / (3 * ((n + 1 : ℕ) : ℝ))) := by
    ext n
    exact buresDist_tentDensitySeq_oneDensity (n + 1) (Nat.succ_pos n)
  rw [heq]
  have hden : Tendsto (fun n : ℕ ↦ 3 * ((n + 1 : ℕ) : ℝ)) atTop atTop := by
    have hn : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact hn.const_mul_atTop (by norm_num)
  have hfrac : Tendsto (fun n : ℕ ↦ (3 - 2 * Real.sqrt 2) / (3 * ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hfrac
  rw [Real.sqrt_zero] at hsq
  exact hsq

/-- Uniform separation `1 ≤ ‖f_n - f‖_{C([0,1])}` for every `n ≥ 1`, witnessed at `x = 1`. -/
theorem one_le_norm_tentDensitySeq_sub_oneDensity (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ ‖(tentDensitySeq n hn).1 - oneDensity.1‖ := by
  let t₁ : UnitInterval := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  have hval : ((tentDensitySeq n hn).1 - oneDensity.1) t₁ = 1 := by
    have h0 : (0 : ℝ) ≤ (2 * (n : ℝ))⁻¹ := by positivity
    have h1 : tentFunReal n 1 = 2 := by
      rw [tentFunReal_eq_right hn (by linarith)]
      ring
    simp [tentDensitySeq, oneDensity, tentContinuousMap, t₁, h1]
    norm_num
  calc (1 : ℝ)
    _ = ‖((tentDensitySeq n hn).1 - oneDensity.1) t₁‖ := by rw [hval, norm_one]
    _ ≤ ‖(tentDensitySeq n hn).1 - oneDensity.1‖ :=
        ContinuousMap.norm_coe_le_norm _ t₁

/-- Failure of $C^*$-norm convergence: `(f_{n+1})` does not converge to `f` in `C([0, 1], ℂ)`. -/
theorem not_tendsto_norm_tentDensitySeq :
    ¬ Tendsto (fun n : ℕ ↦ (tentDensitySeq (n + 1) (Nat.succ_pos n)).1)
        atTop (𝓝 oneDensity.1) := by
  intro hlim
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim (1 / 2) (by norm_num)
  have h1 := hN N le_rfl
  rw [dist_eq_norm] at h1
  have h2 := one_le_norm_tentDensitySeq_sub_oneDensity (N + 1) (Nat.succ_pos N)
  linarith

/-- Strict fineness: on `D_ρ(C([0, 1]))`, the topology induced by the
$C^*$-norm metric is strictly finer (`<` in Lean's `TopologicalSpace` order) than the topology
induced by the Bures metric `d_B^ρ`. -/
theorem strictlyFiner_cstarTopology_buresTopology :
    (inferInstance : TopologicalSpace (densitySpace (C(UnitInterval, ℂ)) lebesgueTrace)) <
      (buresMetricSpace isTracialState_lebesgueTrace.isTracial
        isFaithful_lebesgueTrace).toUniformSpace.toTopologicalSpace := by
  refine lt_of_le_of_ne
    (cstarTopology_le_buresTopology isTracialState_lebesgueTrace isFaithful_lebesgueTrace) ?_
  intro heq
  let seq : ℕ → densitySpace (C(UnitInterval, ℂ)) lebesgueTrace :=
    fun n ↦ tentDensitySeq (n + 1) (Nat.succ_pos n)
  have hbures_lim :
      @Tendsto ℕ (densitySpace (C(UnitInterval, ℂ)) lebesgueTrace) seq atTop
        (@nhds (densitySpace (C(UnitInterval, ℂ)) lebesgueTrace)
          (buresMetricSpace isTracialState_lebesgueTrace.isTracial
            isFaithful_lebesgueTrace).toUniformSpace.toTopologicalSpace oneDensity) := by
    rw [@Metric.tendsto_nhds (densitySpace (C(UnitInterval, ℂ)) lebesgueTrace) _
      (buresMetricSpace isTracialState_lebesgueTrace.isTracial
        isFaithful_lebesgueTrace).toPseudoMetricSpace]
    intro ε hε
    have hlim := tendsto_buresDist_tentDensitySeq_oneDensity
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim ε hε
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (buresDist_nonneg _ _ _)] at h
    exact h
  have hcstar_sub_lim : Tendsto seq atTop (𝓝 oneDensity) := by
    change Tendsto seq atTop (@nhds _ inferInstance oneDensity)
    rw [heq]
    exact hbures_lim
  have hcstar_val_lim : Tendsto (fun n : ℕ ↦ (seq n).1) atTop (𝓝 oneDensity.1) :=
    (@continuous_subtype_val (C(UnitInterval, ℂ)) _
      (fun a : C(UnitInterval, ℂ) ↦ a ∈ densitySpace _ lebesgueTrace)).continuousAt.tendsto.comp
      hcstar_sub_lim
  exact not_tendsto_norm_tentDensitySeq hcstar_val_lim

end TentSequence

end Papers.arxiv_2406_07219
