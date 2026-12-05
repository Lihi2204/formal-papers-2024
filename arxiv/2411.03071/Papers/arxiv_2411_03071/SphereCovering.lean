module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingyu Wang, "Multi-dimensional Approximate
   Counting", arXiv:2411.03071, https://arxiv.org/abs/2411.03071. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03071.Defs
public import Mathlib.Data.Finset.Card

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sphere and Spherical-Shell Multiplicative Covering Lower Bounds

This module formalizes the geometric covering lower bounds in Section 3 (`sec:lower`) of Dingyu
Wang, *Multi-dimensional Approximate Counting* (`arXiv:2411.03071`):

* **Lemma 5 (`lem:cover_sphere`)**: any `σ`-multiplicative covering `R ⊂ ℝ^d` of `S₊^{d-1}` with
  `σ ∈ (0, 1/3)` has size `|R| ≥ 2^(-d) σ^(-(d-1))`. We give a completely elementary,
  self-contained proof under standard Lean axioms using Lebesgue volume of radial cones over
  spherical caps, Fubini's theorem, and Householder reflections, yielding the sharper factor
  `(4d / (d + 1)) √(1 - σ²)` for all `d ≥ 2` and `σ ∈ (0, 1)`.
* **Corollary 2 (`cor:cover_shell`)**: any `σ`-multiplicative covering `R` of the positive shell
  `[α, β] S₊^{d-1}` (`0 < α < β`, `σ ∈ (0, 1/3)`) has size
  `|R| ≥ (1/3) 2^(-d) σ^(-d) log(β / (e α))`.
* **Sharp shell covering helper**: anchored geometric layers `b_k = α ((1 + σ) / (1 - σ))^k` valid
  for all `σ ∈ (0, 1)` (used to prove Corollary 3 on the full range `σ ∈ (0, 1/3)`).

## Main results

* `Papers.arxiv_2411_03071.cover_sphere_sharp`: sharp volumetric sphere covering bound for
  `d ≥ 2`, `σ ∈ (0, 1)`.
* `Papers.arxiv_2411_03071.cover_sphere_card_ge`: Lemma 5 (`lem:cover_sphere`).
* `Papers.arxiv_2411_03071.cover_shell_card_ge`: Corollary 2 (`cor:cover_shell`).
* `Papers.arxiv_2411_03071.cover_shell_anchored`,
  `Papers.arxiv_2411_03071.cover_shell_anchored_sharp`: anchored geometric shell bounds.
-/

public section

namespace Papers.arxiv_2411_03071

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-! ### Orthant symmetry of the open Euclidean unit ball -/

private def posOpenUnitBall (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ‖z‖ < 1 ∧ ∀ i : Fin d, 0 < z i}

private noncomputable def signFlip {d : ℕ} (s : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun z := WithLp.toLp 2 fun i ↦ if s i then z i else -z i
  invFun z := WithLp.toLp 2 fun i ↦ if s i then z i else -z i
  map_add' x y := by
    ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  left_inv z := by
    ext i; change (if s i then (if s i then z i else -z i) else -(if s i then z i else -z i)) = z i
    split_ifs <;> ring
  right_inv z := by
    ext i; change (if s i then (if s i then z i else -z i) else -(if s i then z i else -z i)) = z i
    split_ifs <;> ring
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖if s i then z i else -z i‖ ^ 2 = ‖z i‖ ^ 2
    split_ifs <;> simp

private theorem volume_posOpenUnitBall (d : ℕ) :
    (2 : ℝ≥0∞) ^ d * volume (posOpenUnitBall d) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  let H : Fin d → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ {z | z i = 0}
  have hH_zero : ∀ i : Fin d, volume (H i) = 0 := by
    intro i
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.ker (EuclideanSpace.projₗ i)
    have hK_eq : (K : Set (EuclideanSpace ℝ (Fin d))) = H i := by
      ext z; simp [K, H, LinearMap.mem_ker]
    have hK_ne : K ≠ ⊤ := by
      intro htop
      have hmem : EuclideanSpace.single i (1 : ℝ) ∈ K := htop ▸ Submodule.mem_top
      simp [K, LinearMap.mem_ker, EuclideanSpace.single] at hmem
    rw [← hK_eq]
    exact Measure.addHaar_submodule volume K hK_ne
  have hH_union_zero : volume (⋃ i : Fin d, H i) = 0 :=
    measure_iUnion_null hH_zero
  have hdisj : Pairwise (Function.onFun Disjoint fun s : Fin d → Bool ↦
      (signFlip s) '' posOpenUnitBall d) := by
    intro s t hst
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyz⟩
    have hne : ∃ i : Fin d, s i ≠ t i := by
      by_contra hall
      push Not at hall
      exact hst (funext hall)
    obtain ⟨i, hi⟩ := hne
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hyz
    simp only [signFlip, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk] at hcoord
    have hxi := hx.2 i
    have hyi := hy.2 i
    cases hs : s i <;> cases ht : t i <;> simp [hs, ht] at hi hcoord <;> linarith
  have hmeas_pos : MeasurableSet (posOpenUnitBall d) := by
    have h1 : MeasurableSet {z : EuclideanSpace ℝ (Fin d) | ‖z‖ < 1} :=
      isOpen_lt continuous_norm continuous_const |>.measurableSet
    have h2 : MeasurableSet (⋂ i : Fin d, {z : EuclideanSpace ℝ (Fin d) | 0 < z i}) :=
      MeasurableSet.iInter fun i ↦
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)).measurableSet
    convert h1.inter h2 using 1
    ext z; simp [posOpenUnitBall]
  have hmeas_img : ∀ s : Fin d → Bool, MeasurableSet ((signFlip s) '' posOpenUnitBall d) := by
    intro s
    exact (signFlip s).toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hmeas_pos
  have hunion : (⋃ s : Fin d → Bool, (signFlip s) '' posOpenUnitBall d) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ ⋃ i : Fin d, H i := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_sdiff, Metric.mem_ball, dist_zero_right,
      posOpenUnitBall, Set.mem_ofPred_eq, H]
    constructor
    · rintro ⟨s, x, ⟨hxnorm, hxpos⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simpa using hxnorm
      · push Not
        intro i
        simp only [signFlip, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk]
        have hi := hxpos i
        cases hs : s i <;> simp [hs] <;> linarith
    · rintro ⟨hznorm, hzne⟩
      push Not at hzne
      let s : Fin d → Bool := fun i ↦ decide (0 < z i)
      refine ⟨s, signFlip s z, ⟨by simpa using hznorm, fun i ↦ ?_⟩, ?_⟩
      · simp only [signFlip, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, s]
        have hzi := hzne i
        by_cases hp : 0 < z i
        · simp [hp]
        · simp [hp]
          have : z i < 0 := lt_of_le_of_ne (not_lt.mp hp) hzi
          linarith
      · exact (signFlip s).left_inv z
  have hvol_diff : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ ⋃ i : Fin d, H i) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    measure_sdiff_null hH_union_zero
  rw [← hvol_diff, ← hunion, measure_iUnion hdisj hmeas_img]
  have hvol_eq : ∀ s : Fin d → Bool,
      volume ((signFlip s) '' posOpenUnitBall d) = volume (posOpenUnitBall d) := by
    intro s
    have himg : (signFlip s) '' posOpenUnitBall d = (signFlip s).symm ⁻¹' posOpenUnitBall d := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hxz⟩ ↦ by subst hxz; simpa using hx,
        fun hz ↦ ⟨(signFlip s).symm z, hz, (signFlip s).apply_symm_apply z⟩⟩
    rw [himg]
    exact (signFlip s).symm.measurePreserving.measure_preimage hmeas_pos.nullMeasurableSet
  simp_rw [hvol_eq, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-! ### Coordinate splitting `ℝ^{d+1} ≃ᵐ ℝ × ℝ^d` and Fubini volume ratio -/

private noncomputable def splitEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin d) :=
  ((MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin d → ℝ)))

private theorem splitEquiv_measurePreserving (d : ℕ) :
    MeasurePreserving (splitEquiv d) volume (volume.prod volume) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0) volume
      (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin d → ℝ)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin d))
  exact h3.comp (h2.comp h1)

private theorem splitEquiv_fst {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    (splitEquiv d z).1 = z 0 := rfl

private theorem splitEquiv_snd_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    (splitEquiv d z).2 i = z i.succ := rfl

private theorem norm_sq_eq_split {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖z‖ ^ 2 = (splitEquiv d z).1 ^ 2 + ‖(splitEquiv d z).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, sq_abs, splitEquiv_fst, splitEquiv_snd_apply]

private theorem lintegral_one_sub_rpow_Ioo (r : ℝ) (hr : 0 ≤ r) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ r) = ENNReal.ofReal (1 / (r + 1)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ r) (Set.Icc 0 1) := by
    intro t ht
    exact (ContinuousAt.rpow_const (continuous_const.sub continuous_id).continuousAt
      (Or.inr hr)).continuousWithinAt
  have hint : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ r) (Set.Ioo 0 1) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] (fun t : ℝ ↦ (1 - t) ^ r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg (by linarith [ht.2]) r
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ r) 1]
  simp only [sub_zero, sub_self]
  rw [integral_rpow (Or.inl (by linarith))]
  rw [Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]

private theorem volume_unitBall_succ_ge (d : ℕ) :
    ENNReal.ofReal (4 / ((d : ℝ) + 2)) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := {p | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.1 ^ 2 + ‖p.2‖ ^ 2) := by
      fun_prop
    exact (isOpen_lt hcont continuous_const).measurableSet
  have hpre : splitEquiv d ⁻¹' S = Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
    ext z
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
      ← norm_sq_eq_split]
    constructor
    · intro h; nlinarith [norm_nonneg z]
    · intro h; nlinarith [norm_nonneg z]
  rw [← hpre, (splitEquiv_measurePreserving d).measure_preimage hS_meas.nullMeasurableSet,
    Measure.prod_apply hS_meas]
  have hslice : ∀ t : ℝ, |t| < 1 →
      volume (Prod.mk t ⁻¹' S) =
        ENNReal.ofReal ((1 - t ^ 2) ^ ((d : ℝ) / 2)) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    intro t ht
    have h1t : 0 < 1 - t ^ 2 := by
      have : t ^ 2 < 1 := by nlinarith [abs_lt.mp ht]
      linarith
    have hset : Prod.mk t ⁻¹' S =
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (1 - t ^ 2)) := by
      ext z'
      simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
      constructor
      · intro h
        rw [Real.lt_sqrt (norm_nonneg z')]
        linarith
      · intro h
        have hsq := (Real.lt_sqrt (norm_nonneg z')).mp h
        linarith
    rw [hset, Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin d))
      (Real.sqrt_pos.mpr h1t)]
    have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
    rw [hfr]
    congr 2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1t.le]
    ring_nf
  have hlower_pos : ENNReal.ofReal (2 / ((d : ℝ) + 2)) *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, volume (Prod.mk t ⁻¹' S) := by
    calc
      ENNReal.ofReal (2 / ((d : ℝ) + 2)) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
        = (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ ((d : ℝ) / 2))) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
          rw [lintegral_one_sub_rpow_Ioo ((d : ℝ) / 2) (by positivity)]
          congr 2; field_simp
      _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((1 - t) ^ ((d : ℝ) / 2)) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
          (lintegral_mul_const _ (Measurable.ennreal_ofReal (by fun_prop))).symm
      _ ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1, volume (Prod.mk t ⁻¹' S) := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
          rw [hslice t (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩)]
          have h1 : 1 - t ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
          have hrpow : (1 - t) ^ ((d : ℝ) / 2) ≤ (1 - t ^ 2) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow (by linarith [ht.2]) h1 (by positivity)
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hrpow) (by simp)
  have hlower_neg : ENNReal.ofReal (2 / ((d : ℝ) + 2)) *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      ∫⁻ t in Set.Ioo (-1 : ℝ) 0, volume (Prod.mk t ⁻¹' S) := by
    have hsym : ∫⁻ t in Set.Ioo (-1 : ℝ) 0, volume (Prod.mk t ⁻¹' S) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, volume (Prod.mk t ⁻¹' S) := by
      have hneg_set : (fun t : ℝ ↦ -t) ⁻¹' Set.Ioo (-1 : ℝ) 0 = Set.Ioo (0 : ℝ) 1 := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      have hmp : MeasurePreserving (fun t : ℝ ↦ -t) volume volume :=
        (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving
      have h1 : ∫⁻ t in Set.Ioo (0 : ℝ) 1, volume (Prod.mk (-t) ⁻¹' S) =
          ∫⁻ t in Set.Ioo (-1 : ℝ) 0, volume (Prod.mk t ⁻¹' S) := by
        rw [← hneg_set]
        exact hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun t ↦ volume (Prod.mk t ⁻¹' S)) (Set.Ioo (-1 : ℝ) 0)
      rw [← h1]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      congr 1; ext z'; simp [S]
    rw [hsym]
    exact hlower_pos
  have hdisj_Ioo : Disjoint (Set.Ioo (-1 : ℝ) 0) (Set.Ioo (0 : ℝ) 1) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    linarith [ht1.2, ht2.1]
  calc
    ENNReal.ofReal (4 / ((d : ℝ) + 2)) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      = (ENNReal.ofReal (2 / ((d : ℝ) + 2)) + ENNReal.ofReal (2 / ((d : ℝ) + 2))) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; ring
    _ = ENNReal.ofReal (2 / ((d : ℝ) + 2)) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) +
        ENNReal.ofReal (2 / ((d : ℝ) + 2)) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := add_mul ..
    _ ≤ (∫⁻ t in Set.Ioo (-1 : ℝ) 0, volume (Prod.mk t ⁻¹' S)) +
        (∫⁻ t in Set.Ioo (0 : ℝ) 1, volume (Prod.mk t ⁻¹' S)) :=
        add_le_add hlower_neg hlower_pos
    _ = ∫⁻ t in (Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1), volume (Prod.mk t ⁻¹' S) :=
        (lintegral_union measurableSet_Ioo hdisj_Ioo).symm
    _ ≤ ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' S) := setLIntegral_le_lintegral _ _

/-! ### Householder reflection sending a unit vector to `e₀` -/

private theorem exists_linearIsometryEquiv_map_to_single_zero {d : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1))) (hu : ‖u‖ = 1) :
    ∃ Φ : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      Φ u = EuclideanSpace.single 0 (1 : ℝ) := by
  let e0 : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  by_cases hneg : u = -e0
  · refine ⟨LinearIsometryEquiv.neg ℝ, ?_⟩
    simp [hneg, e0]
  · let w : EuclideanSpace ℝ (Fin (d + 1)) := u + e0
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) := Submodule.span ℝ {w}
    refine ⟨K.reflection, ?_⟩
    have hsplit : u = (1 / 2 : ℝ) • (u + e0) + (1 / 2 : ℝ) • (u - e0) := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    have hmemK : (1 / 2 : ℝ) • (u + e0) ∈ K :=
      Submodule.smul_mem K _ (Submodule.subset_span (Set.mem_singleton w))
    have horth : (1 / 2 : ℝ) • (u - e0) ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      rw [Submodule.mem_span_singleton] at hv
      rcases hv with ⟨c, rfl⟩
      rw [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm e0 u, hu, he0]
      simp
    have hproj : K.starProjection u = (1 / 2 : ℝ) • (u + e0) := by
      conv_lhs => rw [hsplit]
      rw [map_add, (Submodule.starProjection_eq_self_iff).mpr hmemK,
        (Submodule.starProjection_apply_eq_zero_iff K).mpr horth, add_zero]
    rw [Submodule.reflection_apply, hproj]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring

/-! ### Cone volume bound for a single covering ball -/

private def capCone {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {z | 0 < ‖z‖ ∧ ‖z‖ < 1 ∧ ‖(‖z‖⁻¹ • z) - y‖ < σ}

private theorem sqrt_sub_cone_le {σ r : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hr0 : 0 ≤ r) (hrσ : r ≤ σ) :
    Real.sqrt (1 - r ^ 2) - (Real.sqrt (1 - σ ^ 2) / σ) * r ≤
      (1 / Real.sqrt (1 - σ ^ 2)) * (1 - r / σ) := by
  have h1σ : 0 < 1 - σ ^ 2 := by nlinarith
  have hspos : 0 < Real.sqrt (1 - σ ^ 2) := Real.sqrt_pos.mpr h1σ
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hcs : Real.sqrt (1 - σ ^ 2) * Real.sqrt (1 - r ^ 2) ≤ 1 - σ * r := by
    have hsq : (Real.sqrt (1 - σ ^ 2) * Real.sqrt (1 - r ^ 2)) ^ 2 ≤ (1 - σ * r) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1σ.le, Real.sq_sqrt h1r]
      nlinarith [sq_nonneg (σ - r)]
    have hnn : 0 ≤ 1 - σ * r := by nlinarith
    nlinarith [sq_nonneg (Real.sqrt (1 - σ ^ 2) * Real.sqrt (1 - r ^ 2) - (1 - σ * r)),
      mul_nonneg hspos.le (Real.sqrt_nonneg (1 - r ^ 2))]
  have hgoal : Real.sqrt (1 - σ ^ 2) *
      (Real.sqrt (1 - r ^ 2) - (Real.sqrt (1 - σ ^ 2) / σ) * r) ≤ 1 - r / σ := by
    have heq : Real.sqrt (1 - σ ^ 2) *
        (Real.sqrt (1 - r ^ 2) - (Real.sqrt (1 - σ ^ 2) / σ) * r) =
        Real.sqrt (1 - σ ^ 2) * Real.sqrt (1 - r ^ 2) - ((1 - σ ^ 2) / σ) * r := by
      have hsq : Real.sqrt (1 - σ ^ 2) * Real.sqrt (1 - σ ^ 2) = 1 - σ ^ 2 :=
        Real.mul_self_sqrt h1σ.le
      field_simp [hσ0.ne']
      rw [mul_sub, ← mul_assoc (Real.sqrt (1 - σ ^ 2)) (Real.sqrt (1 - σ ^ 2)) r, hsq]
      ring
    rw [heq]
    have hident : 1 - σ * r - ((1 - σ ^ 2) / σ) * r = 1 - r / σ := by
      field_simp [hσ0.ne']
      ring
    linarith
  have hdiv := (le_div_iff₀' hspos).mpr hgoal
  simpa [one_div, div_eq_inv_mul] using hdiv

private theorem lintegral_cone_height_ball (d : ℕ) {σ : ℝ} (hσ0 : 0 < σ) :
    ∫⁻ z' in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) σ, ENNReal.ofReal (1 - ‖z'‖ / σ) =
      ENNReal.ofReal (σ ^ d / ((d : ℝ) + 1)) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := {p | 0 < p.1 ∧ p.1 < 1 ∧ ‖p.2‖ < σ * (1 - p.1)}
  have hK_meas : MeasurableSet K := by
    have h1 : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin d) | 0 < p.1} :=
      (isOpen_lt continuous_const continuous_fst).measurableSet
    have h2 : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin d) | p.1 < 1} :=
      (isOpen_lt continuous_fst continuous_const).measurableSet
    have h3 : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin d) | ‖p.2‖ < σ * (1 - p.1)} :=
      (isOpen_lt (continuous_norm.comp continuous_snd) (by fun_prop)).measurableSet
    convert (h1.inter h2).inter h3 using 1
    ext p; simp [K, and_assoc]
  have hlhs : volume.prod volume K =
      ∫⁻ z' in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) σ, ENNReal.ofReal (1 - ‖z'‖ / σ) := by
    rw [Measure.prod_apply_symm hK_meas, ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun z' ↦ ?_
    by_cases hz : z' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) σ
    · rw [Set.indicator_of_mem hz]
      simp only [Metric.mem_ball, dist_zero_right] at hz
      have hset : (fun h : ℝ ↦ (h, z')) ⁻¹' K = Set.Ioo (0 : ℝ) (1 - ‖z'‖ / σ) := by
        ext h
        simp only [Set.mem_preimage, K, Set.mem_ofPred_eq, Set.mem_Ioo]
        constructor
        · rintro ⟨h0, _, hlt⟩
          refine ⟨h0, ?_⟩
          have h1 : ‖z'‖ / σ < 1 - h := (div_lt_iff₀ hσ0).mpr (by linarith)
          linarith
        · rintro ⟨h0, hlt⟩
          have hnn : 0 ≤ ‖z'‖ / σ := div_nonneg (norm_nonneg z') hσ0.le
          refine ⟨h0, by linarith, ?_⟩
          have h1 : ‖z'‖ / σ < 1 - h := by linarith
          have := (div_lt_iff₀ hσ0).mp h1
          linarith
      rw [hset, Real.volume_Ioo, sub_zero]
    · rw [Set.indicator_of_notMem hz]
      simp only [Metric.mem_ball, dist_zero_right, not_lt] at hz
      have hempty : (fun h : ℝ ↦ (h, z')) ⁻¹' K = ∅ := by
        ext h
        simp only [Set.mem_preimage, K, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h0, _, hlt⟩
        have : σ * (1 - h) < σ := by nlinarith
        linarith
      rw [hempty, measure_empty]
  have hrhs : volume.prod volume K =
      ENNReal.ofReal (σ ^ d / ((d : ℝ) + 1)) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [Measure.prod_apply hK_meas]
    have hslice : ∀ h : ℝ,
        volume (Prod.mk h ⁻¹' K) =
          Set.indicator (Set.Ioo (0 : ℝ) 1)
            (fun h ↦ ENNReal.ofReal ((σ * (1 - h)) ^ d) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) h := by
      intro h
      by_cases hh : h ∈ Set.Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hh]
        have hpos : 0 < σ * (1 - h) := mul_pos hσ0 (by linarith [hh.2])
        have hset : Prod.mk h ⁻¹' K = Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (σ * (1 - h)) := by
          ext z'
          simp [K, hh.1, hh.2]
        rw [hset, Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin d)) hpos]
        simp
      · rw [Set.indicator_of_notMem hh]
        have hempty : Prod.mk h ⁻¹' K = ∅ := by
          ext z'
          simp only [Set.mem_preimage, K, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h0, h1, _⟩
          exact hh ⟨h0, h1⟩
        rw [hempty, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Ioo,
      lintegral_mul_const _ (Measurable.ennreal_ofReal (by fun_prop))]
    congr 1
    have hpow : ∀ h : ℝ, (σ * (1 - h)) ^ d = σ ^ d * (1 - h) ^ (d : ℝ) := by
      intro h; rw [mul_pow, Real.rpow_natCast]
    simp_rw [hpow, ENNReal.ofReal_mul (pow_nonneg hσ0.le d)]
    rw [lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop)),
      lintegral_one_sub_rpow_Ioo (d : ℝ) (Nat.cast_nonneg d),
      ← ENNReal.ofReal_mul (pow_nonneg hσ0.le d)]
    congr 1
    ring
  rw [← hlhs, hrhs]

private theorem volume_capCone_le {d : ℕ} (y : EuclideanSpace ℝ (Fin (d + 1))) {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    volume (capCone y σ) ≤
      ENNReal.ofReal (σ ^ d / (((d : ℝ) + 1) * Real.sqrt (1 - σ ^ 2))) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  by_cases hy0 : y = 0
  · have hempty : capCone y σ = ∅ := by
      ext z
      simp only [capCone, hy0, sub_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hpos, _, hlt⟩
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne'] at hlt
      linarith
    rw [hempty, measure_empty]
    simp
  · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let u : EuclideanSpace ℝ (Fin (d + 1)) := ‖y‖⁻¹ • y
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, hypos.ne']
    obtain ⟨Φ, hΦu⟩ := exists_linearIsometryEquiv_map_to_single_zero u hu
    have hΦy : Φ y = ‖y‖ • EuclideanSpace.single 0 (1 : ℝ) := by
      have hyu : y = ‖y‖ • u := by simp [u, smul_smul, hypos.ne']
      conv_lhs => rw [hyu]
      rw [map_smul, hΦu]
    let D : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
      {p | ‖p.2‖ < σ ∧ (Real.sqrt (1 - σ ^ 2) / σ) * ‖p.2‖ ≤ p.1 ∧
        p.1 ≤ Real.sqrt (1 - ‖p.2‖ ^ 2)}
    have hD_meas : MeasurableSet D := by
      have h1 : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin d) | ‖p.2‖ < σ} :=
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).measurableSet
      have h2 : MeasurableSet
          {p : ℝ × EuclideanSpace ℝ (Fin d) | (Real.sqrt (1 - σ ^ 2) / σ) * ‖p.2‖ ≤ p.1} :=
        (isClosed_le (by fun_prop) continuous_fst).measurableSet
      have h3 : MeasurableSet
          {p : ℝ × EuclideanSpace ℝ (Fin d) | p.1 ≤ Real.sqrt (1 - ‖p.2‖ ^ 2)} :=
        (isClosed_le continuous_fst (by fun_prop)).measurableSet
      convert (h1.inter h2).inter h3 using 1
      ext p; simp [D, and_assoc]
    have hsub : capCone y σ ⊆ (splitEquiv d ∘ Φ) ⁻¹' D := by
      intro z hz
      rcases hz with ⟨hzpos, hz1, hdist⟩
      simp only [Set.mem_preimage, Function.comp_apply, D, Set.mem_ofPred_eq]
      let x : EuclideanSpace ℝ (Fin (d + 1)) := ‖z‖⁻¹ • z
      have hxnorm : ‖x‖ = 1 := by simp [x, norm_smul, hzpos.ne']
      let w : EuclideanSpace ℝ (Fin (d + 1)) := Φ x
      have hwnorm : ‖w‖ = 1 := by simp [w, hxnorm]
      have hwdist : ‖w - ‖y‖ • EuclideanSpace.single 0 (1 : ℝ)‖ < σ := by
        rw [← hΦy, ← map_sub, Φ.norm_map]
        exact hdist
      have hwsplit : ‖w - ‖y‖ • EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2 =
          ((splitEquiv d w).1 - ‖y‖) ^ 2 + ‖(splitEquiv d w).2‖ ^ 2 := by
        rw [norm_sq_eq_split]
        have h1 : (splitEquiv d (w - ‖y‖ • EuclideanSpace.single 0 (1 : ℝ))).1 =
            (splitEquiv d w).1 - ‖y‖ := by
          simp [splitEquiv_fst, EuclideanSpace.single]
        have h2 : (splitEquiv d (w - ‖y‖ • EuclideanSpace.single 0 (1 : ℝ))).2 =
            (splitEquiv d w).2 := by
          ext i
          simp [splitEquiv_snd_apply, EuclideanSpace.single]
        rw [h1, h2]
      have hwsq : ((splitEquiv d w).1 - ‖y‖) ^ 2 + ‖(splitEquiv d w).2‖ ^ 2 < σ ^ 2 := by
        rw [← hwsplit]
        nlinarith [norm_nonneg (w - ‖y‖ • EuclideanSpace.single 0 (1 : ℝ))]
      have hw_norm_sq : (splitEquiv d w).1 ^ 2 + ‖(splitEquiv d w).2‖ ^ 2 = 1 := by
        rw [← norm_sq_eq_split, hwnorm, one_pow]
      have hw2_lt : ‖(splitEquiv d w).2‖ < σ := by
        have hsq : ‖(splitEquiv d w).2‖ ^ 2 < σ ^ 2 := by
          nlinarith [sq_nonneg ((splitEquiv d w).1 - ‖y‖)]
        nlinarith [norm_nonneg (splitEquiv d w).2]
      have hw1_pos : 0 < (splitEquiv d w).1 := by
        have h1 : 1 - 2 * ‖y‖ * (splitEquiv d w).1 + ‖y‖ ^ 2 < σ ^ 2 := by linarith
        have h2 : 0 < 2 * ‖y‖ * (splitEquiv d w).1 := by nlinarith
        nlinarith
      have hw1_ge : Real.sqrt (1 - σ ^ 2) ≤ (splitEquiv d w).1 := by
        rw [Real.sqrt_le_iff]
        refine ⟨hw1_pos.le, ?_⟩
        nlinarith [hw2_lt, norm_nonneg (splitEquiv d w).2]
      have hΦz : Φ z = ‖z‖ • w := by
        have hzx : z = ‖z‖ • x := by simp [x, smul_smul, hzpos.ne']
        conv_lhs => rw [hzx]
        rw [map_smul]
      have hscale_fst : (splitEquiv d (Φ z)).1 = ‖z‖ * (splitEquiv d w).1 := by
        rw [hΦz]; simp [splitEquiv_fst]
      have hscale_snd : (splitEquiv d (Φ z)).2 = ‖z‖ • (splitEquiv d w).2 := by
        ext i; rw [hΦz]; simp [splitEquiv_snd_apply]
      have hnorm_snd : ‖(splitEquiv d (Φ z)).2‖ = ‖z‖ * ‖(splitEquiv d w).2‖ := by
        rw [hscale_snd, norm_smul, Real.norm_of_nonneg hzpos.le]
      refine ⟨?_, ?_, ?_⟩
      · rw [hnorm_snd]
        calc
          ‖z‖ * ‖(splitEquiv d w).2‖ ≤ 1 * ‖(splitEquiv d w).2‖ :=
            mul_le_mul_of_nonneg_right hz1.le (norm_nonneg _)
          _ < σ := by simpa using hw2_lt
      · rw [hscale_fst, hnorm_snd]
        rw [div_mul_eq_mul_div, div_le_iff₀ hσ0]
        calc
          Real.sqrt (1 - σ ^ 2) * (‖z‖ * ‖(splitEquiv d w).2‖)
            ≤ Real.sqrt (1 - σ ^ 2) * (‖z‖ * σ) := by gcongr
          _ = ‖z‖ * Real.sqrt (1 - σ ^ 2) * σ := by ring
          _ ≤ ‖z‖ * (splitEquiv d w).1 * σ := by gcongr
      · have hnorm_z : (splitEquiv d (Φ z)).1 ^ 2 + ‖(splitEquiv d (Φ z)).2‖ ^ 2 < 1 := by
          rw [← norm_sq_eq_split, Φ.norm_map]
          nlinarith [norm_nonneg z]
        rw [Real.le_sqrt (by rw [hscale_fst]; positivity)
          (by linarith [sq_nonneg (splitEquiv d (Φ z)).1])]
        linarith
    have hmp_comp : MeasurePreserving (splitEquiv d ∘ Φ) volume (volume.prod volume) :=
      (splitEquiv_measurePreserving d).comp Φ.measurePreserving
    have hvol_le : volume (capCone y σ) ≤ volume.prod volume D := by
      calc
        volume (capCone y σ) ≤ volume ((splitEquiv d ∘ Φ) ⁻¹' D) := measure_mono hsub
        _ = volume.prod volume D := hmp_comp.measure_preimage hD_meas.nullMeasurableSet
    have h1σ : 0 < 1 - σ ^ 2 := by nlinarith
    have hspos : 0 < Real.sqrt (1 - σ ^ 2) := Real.sqrt_pos.mpr h1σ
    calc
      volume (capCone y σ) ≤ volume.prod volume D := hvol_le
      _ = ∫⁻ z', volume ((fun t : ℝ ↦ (t, z')) ⁻¹' D) := Measure.prod_apply_symm hD_meas
      _ ≤ ∫⁻ z' in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) σ,
            ENNReal.ofReal ((1 / Real.sqrt (1 - σ ^ 2)) * (1 - ‖z'‖ / σ)) := by
          rw [← lintegral_indicator measurableSet_ball]
          refine lintegral_mono fun z' ↦ ?_
          by_cases hz : z' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) σ
          · rw [Set.indicator_of_mem hz]
            simp only [Metric.mem_ball, dist_zero_right] at hz
            have hset : (fun t : ℝ ↦ (t, z')) ⁻¹' D =
                Set.Icc ((Real.sqrt (1 - σ ^ 2) / σ) * ‖z'‖) (Real.sqrt (1 - ‖z'‖ ^ 2)) := by
              ext t; simp [D, hz]
            rw [hset, Real.volume_Icc]
            exact ENNReal.ofReal_le_ofReal (sqrt_sub_cone_le hσ0 hσ1 (norm_nonneg z') hz.le)
          · rw [Set.indicator_of_notMem hz]
            simp only [Metric.mem_ball, dist_zero_right, not_lt] at hz
            have hempty : (fun t : ℝ ↦ (t, z')) ⁻¹' D = ∅ := by
              ext t; simp only [Set.mem_preimage, D, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                iff_false]
              rintro ⟨hlt, _⟩; linarith
            rw [hempty, measure_empty]
      _ = ENNReal.ofReal (1 / Real.sqrt (1 - σ ^ 2)) *
            ∫⁻ z' in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) σ,
              ENNReal.ofReal (1 - ‖z'‖ / σ) := by
          simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Real.sqrt (1 - σ ^ 2))]
          exact lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop))
      _ = ENNReal.ofReal (σ ^ d / (((d : ℝ) + 1) * Real.sqrt (1 - σ ^ 2))) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
          rw [lintegral_cone_height_ball d hσ0, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hspos.ne', hd1]

/-! ### Lemma 5 (`lem:cover_sphere`) and sharp sphere covering bound -/

/-- Sharp volumetric sphere-covering lower bound for all `d ≥ 2` and `σ ∈ (0, 1)`:
any finite `σ`-multiplicative covering `R` of `S₊^{d-1}` satisfies
`2^(-d) * σ^(-(d - 1)) * ((4d / (d + 1)) * √(1 - σ²)) ≤ |R|`. -/
theorem cover_sphere_sharp {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {R : Finset (EuclideanSpace ℝ (Fin d))}
    (hR : IsMultiplicativeCovering σ (posSphere d 1) (R : Set (EuclideanSpace ℝ (Fin d)))) :
    (2 : ℝ)⁻¹ ^ d * σ⁻¹ ^ (d - 1) *
        ((4 * (d : ℝ) / ((d : ℝ) + 1)) * Real.sqrt (1 - σ ^ 2)) ≤ (R.card : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hcover : posOpenUnitBall (m + 2) ⊆ ⋃ y ∈ (R : Set (EuclideanSpace ℝ (Fin (m + 2)))),
      capCone y σ := by
    intro z hz
    have hzpos : 0 < ‖z‖ := by
      have h0 : z 0 ≠ 0 := (hz.2 0).ne'
      exact norm_pos_iff.mpr fun h ↦ h0 (by simp [h])
    let x : EuclideanSpace ℝ (Fin (m + 2)) := ‖z‖⁻¹ • z
    have hx : x ∈ posSphere (m + 2) 1 := by
      refine ⟨fun j ↦ ?_, ?_⟩
      · simp only [x, PiLp.smul_apply, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hzpos.le) (hz.2 j).le
      · simp [x, norm_smul, hzpos.ne']
    obtain ⟨y, hyR, hxy⟩ := hR x hx
    rw [hx.2, mul_one] at hxy
    exact Set.mem_biUnion hyR ⟨hzpos, hz.1, hxy⟩
  let V := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
  let capCoef : ℝ := σ ^ (m + 1) / ((((m + 1 : ℕ) : ℝ) + 1) * Real.sqrt (1 - σ ^ 2))
  have hvol_chain :
      ENNReal.ofReal (4 / (((m + 1 : ℕ) : ℝ) + 2)) * V ≤
      ((2 : ℝ≥0∞) ^ (m + 2) * ((R.card : ℝ≥0∞) * ENNReal.ofReal capCoef)) * V := by
    have h1 : ENNReal.ofReal (4 / (((m + 1 : ℕ) : ℝ) + 2)) * V ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
      volume_unitBall_succ_ge (m + 1)
    have h2 : volume (posOpenUnitBall (m + 2)) ≤ ∑ y ∈ R, volume (capCone y σ) := by
      calc
        volume (posOpenUnitBall (m + 2))
          ≤ volume (⋃ y ∈ (R : Set (EuclideanSpace ℝ (Fin (m + 2)))), capCone y σ) :=
            measure_mono hcover
        _ ≤ ∑ y ∈ R, volume (capCone y σ) := measure_biUnion_finset_le R _
    have h3 : ∑ y ∈ R, volume (capCone y σ) ≤ (R.card : ℝ≥0∞) * (ENNReal.ofReal capCoef * V) := by
      calc
        ∑ y ∈ R, volume (capCone y σ)
          ≤ ∑ _y ∈ R, ENNReal.ofReal capCoef * V :=
            Finset.sum_le_sum fun y _ ↦ volume_capCone_le y hσ0 hσ1
        _ = (R.card : ℝ≥0∞) * (ENNReal.ofReal capCoef * V) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    calc
      ENNReal.ofReal (4 / (((m + 1 : ℕ) : ℝ) + 2)) * V
        ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) := h1
      _ = (2 : ℝ≥0∞) ^ (m + 2) * volume (posOpenUnitBall (m + 2)) :=
          (volume_posOpenUnitBall (m + 2)).symm
      _ ≤ (2 : ℝ≥0∞) ^ (m + 2) * ∑ y ∈ R, volume (capCone y σ) := by gcongr
      _ ≤ (2 : ℝ≥0∞) ^ (m + 2) * ((R.card : ℝ≥0∞) * (ENNReal.ofReal capCoef * V)) := by gcongr
      _ = ((2 : ℝ≥0∞) ^ (m + 2) * ((R.card : ℝ≥0∞) * ENNReal.ofReal capCoef)) * V := by ring
  have hball_pos : V ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (m + 1))) zero_lt_one).ne'
  have hball_lt_top : V ≠ ⊤ := measure_ball_lt_top.ne
  have hcancel :
      ENNReal.ofReal (4 / (((m + 1 : ℕ) : ℝ) + 2)) ≤
        (2 : ℝ≥0∞) ^ (m + 2) * ((R.card : ℝ≥0∞) * ENNReal.ofReal capCoef) := by
    have hmul : ENNReal.ofReal (4 / (((m + 1 : ℕ) : ℝ) + 2)) * V * V⁻¹ ≤
        ((2 : ℝ≥0∞) ^ (m + 2) * ((R.card : ℝ≥0∞) * ENNReal.ofReal capCoef)) * V * V⁻¹ := by
      gcongr
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hball_pos hball_lt_top, mul_one, mul_one] at
      hmul
  have h1σ : 0 < 1 - σ ^ 2 := by nlinarith
  have hspos : 0 < Real.sqrt (1 - σ ^ 2) := Real.sqrt_pos.mpr h1σ
  have hcap_nn : 0 ≤ capCoef := by dsimp [capCoef]; positivity
  have hrhs_ofReal :
      (2 : ℝ≥0∞) ^ (m + 2) * ((R.card : ℝ≥0∞) * ENNReal.ofReal capCoef) =
      ENNReal.ofReal ((2 : ℝ) ^ (m + 2) * (R.card : ℝ) * capCoef) := by
    have h2 : (2 : ℝ≥0∞) ^ (m + 2) = ENNReal.ofReal ((2 : ℝ) ^ (m + 2)) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; simp
    have hc : (R.card : ℝ≥0∞) = ENNReal.ofReal (R.card : ℝ) := by simp
    rw [h2, hc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [hrhs_ofReal] at hcancel
  have hreal : 4 / (((m + 1 : ℕ) : ℝ) + 2) ≤ (2 : ℝ) ^ (m + 2) * (R.card : ℝ) * capCoef :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub]
  have hpos_fac : 0 < (2 : ℝ) ^ (m + 2) * capCoef := by dsimp [capCoef]; positivity
  have hmul : (2 : ℝ)⁻¹ ^ (m + 2) * σ⁻¹ ^ (m + 1) *
      ((4 * ((m + 2 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ) + 1)) * Real.sqrt (1 - σ ^ 2)) *
      ((2 : ℝ) ^ (m + 2) * capCoef) = 4 / (((m + 1 : ℕ) : ℝ) + 2) := by
    dsimp [capCoef]
    have hpow2 : (2 : ℝ)⁻¹ ^ (m + 2) * (2 : ℝ) ^ (m + 2) = 1 := by
      rw [← mul_pow]; norm_num
    have hpowσ : σ⁻¹ ^ (m + 1) * σ ^ (m + 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hσ0.ne', one_pow]
    have hm1 : (((m + 2 : ℕ) : ℝ)) = (((m + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
    rw [hm1]
    have hne1 : (((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : (((m + 1 : ℕ) : ℝ) + 2) ≠ 0 := by positivity
    have h2eq : (((m + 1 : ℕ) : ℝ) + 1 + 1) = (((m + 1 : ℕ) : ℝ) + 2) := by ring
    rw [h2eq]
    calc
      (2 : ℝ)⁻¹ ^ (m + 2) * σ⁻¹ ^ (m + 1) *
          (4 * (((m + 1 : ℕ) : ℝ) + 1) / (((m + 1 : ℕ) : ℝ) + 2) * Real.sqrt (1 - σ ^ 2)) *
          ((2 : ℝ) ^ (m + 2) *
            (σ ^ (m + 1) / ((((m + 1 : ℕ) : ℝ) + 1) * Real.sqrt (1 - σ ^ 2))))
        = ((2 : ℝ)⁻¹ ^ (m + 2) * (2 : ℝ) ^ (m + 2)) * (σ⁻¹ ^ (m + 1) * σ ^ (m + 1)) *
            ((4 * (((m + 1 : ℕ) : ℝ) + 1) / (((m + 1 : ℕ) : ℝ) + 2) * Real.sqrt (1 - σ ^ 2)) /
              ((((m + 1 : ℕ) : ℝ) + 1) * Real.sqrt (1 - σ ^ 2))) := by ring
      _ = 1 * 1 * (4 / (((m + 1 : ℕ) : ℝ) + 2)) := by
            rw [hpow2, hpowσ]
            congr 1
            field_simp [hspos.ne', hne1, hne2]
      _ = 4 / (((m + 1 : ℕ) : ℝ) + 2) := by ring
  nlinarith

/-- **Lemma 5 (`lem:cover_sphere`)**: for any `d ≥ 1` and `σ ∈ (0, 2/3)` (in particular for
`σ ∈ (0, 1/3)`), any finite `σ`-multiplicative covering `R ⊂ ℝ^d` of `S₊^{d-1}` satisfies
`|R| ≥ 2^(-d) σ^(-(d - 1))`. -/
theorem cover_sphere_card_ge {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ < 2 / 3)
    {R : Finset (EuclideanSpace ℝ (Fin d))}
    (hR : IsMultiplicativeCovering σ (posSphere d 1) (R : Set (EuclideanSpace ℝ (Fin d)))) :
    (2 : ℝ)⁻¹ ^ d * σ⁻¹ ^ (d - 1) ≤ (R.card : ℝ) := by
  by_cases hd2 : 2 ≤ d
  · have hsharp := cover_sphere_sharp hd2 hσ0 (by linarith) hR
    have hfac : 1 ≤ (4 * (d : ℝ) / ((d : ℝ) + 1)) * Real.sqrt (1 - σ ^ 2) := by
      have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      have hfrac : (8 / 3 : ℝ) ≤ 4 * (d : ℝ) / ((d : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      have hsq : (2 / 3 : ℝ) ≤ Real.sqrt (1 - σ ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by nlinarith)]
        nlinarith
      nlinarith
    have hnn : 0 ≤ (2 : ℝ)⁻¹ ^ d * σ⁻¹ ^ (d - 1) := by positivity
    nlinarith
  · have hd1 : d = 1 := by omega
    subst hd1
    have hx : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ posSphere 1 1 := by
      refine ⟨fun j ↦ ?_, by simp⟩
      simp only [EuclideanSpace.single, PiLp.single_apply]
      split_ifs <;> norm_num
    obtain ⟨y, hyR, _⟩ := hR _ hx
    have hcard1 : 1 ≤ R.card := Finset.one_le_card.mpr ⟨y, hyR⟩
    have hcardR : (1 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hcard1
    norm_num
    linarith

/-! ### Anchored shell covering and Corollary 2 (`cor:cover_shell`) -/

private theorem cover_shell_anchored_of_sphere_bound {d : ℕ} {α β σ γ c : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hγ : (1 + σ) / (1 - σ) ≤ γ) (hc0 : 0 ≤ c)
    (hsphere : ∀ R' : Finset (EuclideanSpace ℝ (Fin d)),
      IsMultiplicativeCovering σ (posSphere d 1) (R' : Set (EuclideanSpace ℝ (Fin d))) →
        c ≤ (R'.card : ℝ))
    {R : Finset (EuclideanSpace ℝ (Fin d))}
    (hR : IsMultiplicativeCovering σ (posShell d α β) (R : Set (EuclideanSpace ℝ (Fin d)))) :
    c * (Real.log (β / α) / Real.log γ) ≤ (R.card : ℝ) := by
  have h1σ : 0 < 1 - σ := by linarith
  have hγ1 : 1 < γ := by
    have : 1 < (1 + σ) / (1 - σ) := by rw [one_lt_div h1σ]; linarith
    linarith
  have hlogγ : 0 < Real.log γ := Real.log_pos hγ1
  let K : ℕ := Nat.floor (Real.log (β / α) / Real.log γ)
  let layer : ℕ → Finset (EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ R.filter fun y ↦ (1 - σ) * (α * γ ^ k) < ‖y‖ ∧ ‖y‖ < (1 + σ) * (α * γ ^ k)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (K + 1)) : Set ℕ) layer := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro y hyi hyj
    simp only [layer, Finset.mem_filter] at hyi hyj
    have hsep : ∀ p q : ℕ, p < q →
        (1 + σ) * (α * γ ^ p) ≤ (1 - σ) * (α * γ ^ q) := by
      intro p q hpq
      have hpow : γ ^ (p + 1) ≤ γ ^ q := pow_le_pow_right₀ hγ1.le hpq
      have h1 : 1 + σ ≤ (1 - σ) * γ := by
        have := (div_le_iff₀ h1σ).mp hγ
        linarith
      have hstep : (1 + σ) * (α * γ ^ p) ≤ (1 - σ) * (α * γ ^ (p + 1)) := by
        rw [pow_succ]
        have hpos : 0 < α * γ ^ p := by positivity
        nlinarith
      have hstep2 : (1 - σ) * (α * γ ^ (p + 1)) ≤ (1 - σ) * (α * γ ^ q) := by gcongr
      exact hstep.trans hstep2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [hsep i j hlt, hyi.2.2, hyj.2.1]
    · linarith [hsep j i hgt, hyj.2.2, hyi.2.1]
  have hlayer_card : ∀ k ∈ Finset.range (K + 1), c ≤ ((layer k).card : ℝ) := by
    intro k hk
    have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hbk_pos : 0 < α * γ ^ k := by positivity
    have hbk_ge : α ≤ α * γ ^ k := by
      have : 1 ≤ γ ^ k := one_le_pow₀ hγ1.le
      nlinarith
    have hbk_le : α * γ ^ k ≤ β := by
      have hk_real : (k : ℝ) ≤ Real.log (β / α) / Real.log γ :=
        (Nat.cast_le.mpr hk_le).trans (Nat.floor_le (by
          exact div_nonneg (Real.log_nonneg ((one_le_div hα).mpr hαβ)) hlogγ.le))
      have hmul : (k : ℝ) * Real.log γ ≤ Real.log (β / α) := (le_div_iff₀ hlogγ).mp hk_real
      have hexp : γ ^ k ≤ β / α := by
        rw [← Real.exp_log (pow_pos (by linarith) k), Real.log_pow]
        calc
          Real.exp ((k : ℝ) * Real.log γ) ≤ Real.exp (Real.log (β / α)) :=
            Real.exp_le_exp.mpr hmul
          _ = β / α := Real.exp_log (div_pos (hα.trans_le hαβ) hα)
      exact (le_div_iff₀ hα).mp hexp |> fun h ↦ by linarith
    classical
    let Rk : Finset (EuclideanSpace ℝ (Fin d)) :=
      (layer k).image fun y ↦ (α * γ ^ k)⁻¹ • y
    have hRk_cov : IsMultiplicativeCovering σ (posSphere d 1)
        (Rk : Set (EuclideanSpace ℝ (Fin d))) := by
      intro x hx
      let bx : EuclideanSpace ℝ (Fin d) := (α * γ ^ k) • x
      have hbx_norm : ‖bx‖ = α * γ ^ k := by
        simp [bx, norm_smul, Real.norm_of_nonneg hbk_pos.le, hx.2]
      have hbx_mem : bx ∈ posShell d α β := by
        refine ⟨fun j ↦ ?_, by rw [hbx_norm]; exact hbk_ge, by rw [hbx_norm]; exact hbk_le⟩
        simp only [bx, PiLp.smul_apply, smul_eq_mul]
        exact mul_nonneg hbk_pos.le (hx.1 j)
      obtain ⟨y, hyR, hdist⟩ := hR bx hbx_mem
      rw [hbx_norm] at hdist
      have hy_norm_lo : (1 - σ) * (α * γ ^ k) < ‖y‖ := by
        have htri : ‖bx‖ - ‖y‖ ≤ ‖bx - y‖ := norm_sub_norm_le bx y
        rw [hbx_norm] at htri; linarith
      have hy_norm_hi : ‖y‖ < (1 + σ) * (α * γ ^ k) := by
        have htri : ‖y‖ - ‖bx‖ ≤ ‖y - bx‖ := norm_sub_norm_le y bx
        rw [norm_sub_rev, hbx_norm] at htri; linarith
      have hy_layer : y ∈ layer k := Finset.mem_filter.mpr ⟨hyR, hy_norm_lo, hy_norm_hi⟩
      refine ⟨(α * γ ^ k)⁻¹ • y, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy_layer), ?_⟩
      have hsmul : x - (α * γ ^ k)⁻¹ • y = (α * γ ^ k)⁻¹ • (bx - y) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hbk_pos.ne', one_smul]
      rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbk_pos.le), hx.2, mul_one,
        inv_mul_lt_iff₀ hbk_pos]
      linarith
    have hRk_bound := hsphere Rk hRk_cov
    have hcard_le : (Rk.card : ℝ) ≤ ((layer k).card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    exact hRk_bound.trans hcard_le
  have hsub : (Finset.range (K + 1)).biUnion layer ⊆ R := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨_, _, hyf⟩
    exact (Finset.mem_filter.mp hyf).1
  have hcard_sum : ∑ k ∈ Finset.range (K + 1), ((layer k).card : ℝ) ≤ (R.card : ℝ) := by
    have hnat : ∑ k ∈ Finset.range (K + 1), (layer k).card ≤ R.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    exact_mod_cast hnat
  have hK_gt : Real.log (β / α) / Real.log γ ≤ ((K + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one _).le
  calc
    c * (Real.log (β / α) / Real.log γ)
      ≤ c * ((K + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hK_gt hc0
    _ = ∑ _k ∈ Finset.range (K + 1), c := by simp [mul_comm]
    _ ≤ ∑ k ∈ Finset.range (K + 1), ((layer k).card : ℝ) := Finset.sum_le_sum hlayer_card
    _ ≤ (R.card : ℝ) := hcard_sum

/-- Anchored geometric shell-covering bound for `d ≥ 1`, `σ ∈ (0, 2/3)`, and
`γ ≥ (1 + σ) / (1 - σ)`. -/
theorem cover_shell_anchored {d : ℕ} (hd : 1 ≤ d) {α β σ γ : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hσ0 : 0 < σ) (hσ : σ < 2 / 3) (hγ : (1 + σ) / (1 - σ) ≤ γ)
    {R : Finset (EuclideanSpace ℝ (Fin d))}
    (hR : IsMultiplicativeCovering σ (posShell d α β) (R : Set (EuclideanSpace ℝ (Fin d)))) :
    (2 : ℝ)⁻¹ ^ d * σ⁻¹ ^ (d - 1) * (Real.log (β / α) / Real.log γ) ≤ (R.card : ℝ) :=
  cover_shell_anchored_of_sphere_bound hα hαβ hσ0 (by linarith) hγ (by positivity)
    (fun _ hR' ↦ cover_sphere_card_ge hd hσ0 hσ hR') hR

/-- Sharp anchored geometric shell-covering bound for `d ≥ 2` and `σ ∈ (0, 1)`, preserving the
geometric factor `(4d / (d + 1)) √(1 - σ²)` per layer. -/
theorem cover_shell_anchored_sharp {d : ℕ} (hd : 2 ≤ d) {α β σ γ : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hγ : (1 + σ) / (1 - σ) ≤ γ)
    {R : Finset (EuclideanSpace ℝ (Fin d))}
    (hR : IsMultiplicativeCovering σ (posShell d α β) (R : Set (EuclideanSpace ℝ (Fin d)))) :
    (2 : ℝ)⁻¹ ^ d * σ⁻¹ ^ (d - 1) *
        ((4 * (d : ℝ) / ((d : ℝ) + 1)) * Real.sqrt (1 - σ ^ 2)) *
        (Real.log (β / α) / Real.log γ) ≤ (R.card : ℝ) :=
  cover_shell_anchored_of_sphere_bound hα hαβ hσ0 hσ1 hγ (by positivity)
    (fun _ hR' ↦ cover_sphere_sharp hd hσ0 hσ1 hR') hR

/-- **Corollary 2 (`cor:cover_shell`)**: for `d ≥ 1`, `0 < α < β`, and `σ ∈ (0, 1/3)`, any finite
`σ`-multiplicative covering `R ⊂ ℝ^d` of `[α, β] S₊^{d-1}` satisfies
`|R| ≥ (1 / 3) * 2^(-d) * σ^(-d) * log(β / (e α))`. -/
theorem cover_shell_card_ge {d : ℕ} (hd : 1 ≤ d) {α β σ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hσ0 : 0 < σ) (hσ3 : σ < 1 / 3) {R : Finset (EuclideanSpace ℝ (Fin d))}
    (hR : IsMultiplicativeCovering σ (posShell d α β) (R : Set (EuclideanSpace ℝ (Fin d)))) :
    (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ d * σ⁻¹ ^ d * Real.log (β / (Real.exp 1 * α)) ≤ (R.card : ℝ) := by
  have hγ : (1 + σ) / (1 - σ) ≤ 1 + 3 * σ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hanch := cover_shell_anchored hd hα hαβ.le hσ0 (by linarith) hγ hR
  have hlog_le : Real.log (1 + 3 * σ) ≤ 3 * σ := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 3 * σ by linarith)
    linarith
  have hlog_pos : 0 < Real.log (1 + 3 * σ) := Real.log_pos (by linarith)
  have hβ : 0 < β := hα.trans hαβ
  have hlog_ratio : Real.log (β / (Real.exp 1 * α)) ≤ Real.log (β / α) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) hα]
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    nlinarith [mul_pos hβ hα]
  have hdiv : Real.log (β / (Real.exp 1 * α)) / (3 * σ) ≤
      Real.log (β / α) / Real.log (1 + 3 * σ) := by
    by_cases hpos : 0 ≤ Real.log (β / (Real.exp 1 * α))
    · calc
        Real.log (β / (Real.exp 1 * α)) / (3 * σ)
          ≤ Real.log (β / (Real.exp 1 * α)) / Real.log (1 + 3 * σ) :=
            div_le_div_of_nonneg_left hpos hlog_pos hlog_le
        _ ≤ Real.log (β / α) / Real.log (1 + 3 * σ) :=
            div_le_div_of_nonneg_right hlog_ratio hlog_pos.le
    · have hneg : Real.log (β / (Real.exp 1 * α)) / (3 * σ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos) (by positivity)
      have hnn : 0 ≤ Real.log (β / α) / Real.log (1 + 3 * σ) :=
        div_nonneg (Real.log_nonneg ((one_le_div hα).mpr hαβ.le)) hlog_pos.le
      exact hneg.trans hnn
  have hpowσ : σ⁻¹ ^ (d - 1) * σ⁻¹ = σ⁻¹ ^ d := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  calc
    (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ d * σ⁻¹ ^ d * Real.log (β / (Real.exp 1 * α))
      = (2 : ℝ)⁻¹ ^ d * σ⁻¹ ^ (d - 1) * (Real.log (β / (Real.exp 1 * α)) / (3 * σ)) := by
        rw [← hpowσ]
        field_simp [hσ0.ne']
    _ ≤ (2 : ℝ)⁻¹ ^ d * σ⁻¹ ^ (d - 1) * (Real.log (β / α) / Real.log (1 + 3 * σ)) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ ≤ (R.card : ℝ) := hanch

end Papers.arxiv_2411_03071
