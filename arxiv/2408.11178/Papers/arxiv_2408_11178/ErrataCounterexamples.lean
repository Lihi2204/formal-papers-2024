module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Bian, Jeroen S. W. Lamb, Tiago
   Pereira, "Mean-field and Fluctuations for Hub Dynamics in Heterogeneous Random Networks",
   arXiv:2408.11178, https://arxiv.org/abs/2408.11178, DOI:
   https://doi.org/10.1007/s00220-025-05335-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11178.MainTheorems
public import Papers.arxiv_2408_11178.StarReduction
public import Papers.arxiv_2408_11178.SineBerryEsseen
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.StrongLaw

/-!
# Star-Network and Gaussian Counterexamples

Constructs compiling counterexamples on the canonical star-network and circle carriers
(`UnitAddCircle`, `AddCircle.haarAddCircle`, `starGraph (0 : Fin (L + 1))`, and
`ProbabilityTheory.gaussianReal`) under standard Lean axioms.

## Main declarations

* `errata_item1_integral_exampleCoupling_ne`: Haar average of `exampleCoupling` and resulting
  `reducedHubStep` sign evaluation on `UnitAddCircle`.
* `errataStarNoiseMeasure`, `errataStarProbMeasure`, `errataStarOrbit`, `errataStarFluctuation`,
  `errata_item2a_window_prob_le_pow`, `errata_item2a_long_window_and_t0_counterexample`,
  `errata_item2a_exampleStar_window_prob_le_pow`,
  `errata_item2a_exampleStar_and_hub_long_window_counterexample`,
  `errata_item2b_inhomogeneous_K_sq_counterexample`: finite-window length upper vs. lower bound on
  both `errataStarFluctuation` (`networkOrbit`, Theorem A.2(ii)) and `exampleStarFluctuation` /
  `exampleHubFluctuation` (`exampleNetworkOrbit` under `exampleProbMeasure`, Theorems A(ii) and
  C(ii)), `t₀`-dependence of the exceptional set, and linear vs. quadratic `C^4`-norm scaling.
* `errata_item3_haar_abs_circleSin_gt_half`, `errata_item3_unsquared_K_counterexample`: quadratic
  `450 / K^2` vs. unsquared `450 / K` decay rate in the star reduction frequency bound.
* `errata_item6_unscaled_variance_gaussian_counterexample`: `1 / L` variance scaling in the
  Gaussian fluctuation bound under absolutely continuous shadowing.

## Source correspondence

Corresponds to `eg:intro_star_dynamics`, `eq:h_omega`, `sec:intro_informal_star`, `thm:star`, and
`thm:star_ACS` in `reduction_CMP_f2.tex` (`arXiv:2408.11178v2`);
see `README.md#formalization-notes` (Items 1, 2, 3, and 6) and
`ErrataPowerLawCounterexamples` (Items 4 and 5).

## Formalization Notes

Documents and verifies the statement repairs recorded in Items 1, 2, 3, and 6 of
`README.md#formalization-notes`.
-/

public section

open scoped Real NNReal ENNReal Topology Asymptotics

namespace Papers.arxiv_2408_11178

open MeasureTheory ProbabilityTheory Filter Set

/-! ## Item 1: Sign in the Reduced Hub Space Average -/

/-- At `ω = 0` and `z = 1 / 4` on `UnitAddCircle`, `∫ exampleCoupling 0 z = -1` whereas
`circleSin z - 0 / (18 / 5) = 1`, so `reducedHubStep` at `α = 1 / 4` differs on `UnitAddCircle` from
the `+circleSin z` formula (`arXiv:2408.11178v2`, line 294 vs. Eq. `eq:h_omega` line 248). -/
theorem errata_item1_integral_exampleCoupling_ne :
    ∫ y : UnitAddCircle, exampleCoupling 0 ((1 / 4 : ℝ) : UnitAddCircle) y
        ∂AddCircle.haarAddCircle = -1 ∧
      circleSin ((1 / 4 : ℝ) : UnitAddCircle) - ((0 : Fin 4) : ℝ) / (18 / 5) = 1 ∧
      ∫ y : UnitAddCircle, exampleCoupling 0 ((1 / 4 : ℝ) : UnitAddCircle) y
          ∂AddCircle.haarAddCircle ≠
        circleSin ((1 / 4 : ℝ) : UnitAddCircle) - ((0 : Fin 4) : ℝ) / (18 / 5) ∧
      reducedHubStep exampleContraction AddCircle.haarAddCircle exampleCoupling (1 / 4) 0
          ((1 / 4 : ℝ) : UnitAddCircle) ≠
        exampleContraction 0 ((1 / 4 : ℝ) : UnitAddCircle) +
          (((1 / 4) * (circleSin ((1 / 4 : ℝ) : UnitAddCircle) -
            ((0 : Fin 4) : ℝ) / (18 / 5)) : ℝ) : UnitAddCircle) := by
  have hsin : circleSin ((1 / 4 : ℝ) : UnitAddCircle) = 1 := by
    rw [circleSin_coe, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hint : ∫ y : UnitAddCircle, exampleCoupling 0 ((1 / 4 : ℝ) : UnitAddCircle) y
      ∂AddCircle.haarAddCircle = -1 := by
    rw [integral_exampleCoupling_haarAddCircle, hsin]; simp
  have hpr : circleSin ((1 / 4 : ℝ) : UnitAddCircle) - ((0 : Fin 4) : ℝ) / (18 / 5) = 1 := by
    rw [hsin]; simp
  refine ⟨hint, hpr, by linarith, fun heq ↦ ?_⟩
  rw [reducedHubStep_def, hint, hpr, add_right_inj] at heq
  have hsub : (((1 / 4 : ℝ) - ((1 / 4 : ℝ) * (-1)) : ℝ) : UnitAddCircle) = 0 := by
    rw [QuotientAddGroup.mk_sub, show ((1 / 4 : ℝ) : UnitAddCircle) =
      (((1 / 4 : ℝ) * 1 : ℝ) : UnitAddCircle) by ring_nf, ← heq, sub_self]
  rw [show (1 / 4 : ℝ) - (1 / 4 : ℝ) * (-1) = 1 / 2 by ring] at hsub
  have hnorm : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 0 := by rw [hsub, norm_zero]
  rw [UnitAddCircle.norm_eq] at hnorm
  obtain ⟨k, hk⟩ : ∃ k : ℤ, round (1 / 2 : ℝ) = k := ⟨round (1 / 2 : ℝ), rfl⟩
  have h2k : (1 : ℤ) = 2 * k := by
    exact_mod_cast (by linarith [sub_eq_zero.mp (abs_eq_zero.mp (hk ▸ hnorm))] : (1 : ℝ) = 2 * k)
  omega

/-! ## Item 2: Finite-Window Direction, `t₀`-Uniformity, and `K` vs. `K^2` Scaling -/

/-- Canonical i.i.d. uniform Bernoulli noise measure on `ℕ → Fin (L + 1) → Fin 4`. -/
noncomputable def errataStarNoiseMeasure (L : ℕ) : Measure (ℕ → Fin (L + 1) → Fin 4) :=
  Measure.infinitePi fun _ : ℕ ↦
    Measure.pi fun _ : Fin (L + 1) ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))

theorem errataStarNoiseMeasure_def (L : ℕ) :
    errataStarNoiseMeasure L = Measure.infinitePi fun _ : ℕ ↦
      Measure.pi fun _ : Fin (L + 1) ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4)) := by
  rfl

/-- Canonical joint measure `ℙ ⊗ Leb_𝕋^{⊗ (L + 1)}` for the four-contraction star network. -/
noncomputable def errataStarProbMeasure (L : ℕ) :
    Measure ((ℕ → Fin (L + 1) → Fin 4) × (Fin (L + 1) → UnitAddCircle)) :=
  (errataStarNoiseMeasure L).prod (Measure.pi fun _ : Fin (L + 1) ↦ AddCircle.haarAddCircle)

theorem errataStarProbMeasure_def (L : ℕ) :
    errataStarProbMeasure L =
      (errataStarNoiseMeasure L).prod (Measure.pi fun _ : Fin (L + 1) ↦ AddCircle.haarAddCircle) :=
  by rfl

/-- Coupled trajectory of the four-contraction circle star network on
`starGraph (0 : Fin (L + 1))`. -/
noncomputable def errataStarOrbit (L : ℕ) (α : ℝ) (t : ℕ)
    (ω : ℕ → Fin (L + 1) → Fin 4) (x : Fin (L + 1) → UnitAddCircle) :
    Fin (L + 1) → UnitAddCircle :=
  networkOrbit (SimpleGraph.starGraph (0 : Fin (L + 1))) (fun u s ↦ u (s + 1))
    (fun u i ↦ exampleContraction (u 0 i)) (fun u ↦ exampleCoupling (u 0 0)) α t ω x

theorem errataStarOrbit_def (L : ℕ) (α : ℝ) (t : ℕ)
    (ω : ℕ → Fin (L + 1) → Fin 4) (x : Fin (L + 1) → UnitAddCircle) :
    errataStarOrbit L α t ω x =
      networkOrbit (SimpleGraph.starGraph (0 : Fin (L + 1))) (fun u s ↦ u (s + 1))
        (fun u i ↦ exampleContraction (u 0 i)) (fun u ↦ exampleCoupling (u 0 0)) α t ω x := by rfl

/-- Hub mean-field fluctuation `ξ^t(ω, x)` of the four-contraction star network at time `t`. -/
noncomputable def errataStarFluctuation (L : ℕ) (α : ℝ) (t : ℕ)
    (ω : ℕ → Fin (L + 1) → Fin 4) (x : Fin (L + 1) → UnitAddCircle) : ℝ :=
  starFluctuation L AddCircle.haarAddCircle (fun u : ℕ → Fin (L + 1) → Fin 4 ↦
    exampleCoupling (u 0 0)) α ((fun u s ↦ u (s + 1))^[t] ω) (errataStarOrbit L α t ω x)

theorem errataStarFluctuation_def (L : ℕ) (α : ℝ) (t : ℕ)
    (ω : ℕ → Fin (L + 1) → Fin 4) (x : Fin (L + 1) → UnitAddCircle) :
    errataStarFluctuation L α t ω x =
      starFluctuation L AddCircle.haarAddCircle (fun u : ℕ → Fin (L + 1) → Fin 4 ↦
        exampleCoupling (u 0 0)) α ((fun u s ↦ u (s + 1))^[t] ω) (errataStarOrbit L α t ω x) := by
  rfl

private instance instIsProbUniformFin4 :
    IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

private instance instIsProbErrataStarNoise (L : ℕ) :
    IsProbabilityMeasure (errataStarNoiseMeasure L) := by
  rw [errataStarNoiseMeasure_def]; infer_instance

private instance instIsProbErrataStarProb (L : ℕ) :
    IsProbabilityMeasure (errataStarProbMeasure L) := by
  rw [errataStarProbMeasure_def]; infer_instance

private lemma shift_iterate_zero {α : Type*} (t : ℕ) (ω : ℕ → α) :
    ((fun u s ↦ u (s + 1))^[t] ω) 0 = ω t := by
  suffices ∀ s : ℕ, ((fun u r ↦ u (r + 1))^[t] ω) s = ω (s + t) from by simpa using this 0
  induction t with
  | zero => simp
  | succ t ih => intro s; rw [Function.iterate_succ_apply', ih]; congr 1; omega

private lemma neighborFinset_starGraph_succ {L : ℕ} (j : Fin L) :
    (SimpleGraph.starGraph (0 : Fin (L + 1))).neighborFinset j.succ = {0} := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, Fin.succ_ne_zero,
    false_or, Finset.mem_singleton]
  exact ⟨And.right, fun h ↦ ⟨h ▸ Fin.succ_ne_zero j, h⟩⟩

private lemma sin_two_pi_ge_half_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (1 / 12 : ℝ) (5 / 12)) :
    1 / 2 ≤ Real.sin (2 * Real.pi * u) := by
  have hpi := Real.pi_pos
  rcases le_total u (1 / 4) with hle | hge
  · calc (1 / 2 : ℝ) = Real.sin (Real.pi / 6) := Real.sin_pi_div_six.symm
      _ ≤ Real.sin (2 * Real.pi * u) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [hu.1]) (by nlinarith)
          (by nlinarith [hu.1])
  · rw [← Real.sin_pi_sub]
    calc (1 / 2 : ℝ) = Real.sin (Real.pi / 6) := Real.sin_pi_div_six.symm
      _ ≤ Real.sin (Real.pi - 2 * Real.pi * u) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [hu.2]) (by nlinarith)
          (by nlinarith [hu.2])

private lemma errataStarOrbit_leaf_step {L : ℕ} (hL : 1 ≤ L) (α : ℝ) (t : ℕ)
    (ω : ℕ → Fin (L + 1) → Fin 4) (x : Fin (L + 1) → UnitAddCircle) (j : Fin L) :
    ∃ c : ℝ, |c| ≤ |α| / (L : ℝ) * (17 / 6) ∧
      errataStarOrbit L α (t + 1) ω x j.succ =
        ((dist (errataStarOrbit L α t ω x j.succ) 0 / 2 +
          ((ω t j.succ : ℝ) / 4) + c : ℝ) : UnitAddCircle) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  refine ⟨(α / (L : ℝ)) *
    exampleCoupling (ω t 0) (errataStarOrbit L α t ω x j.succ) (errataStarOrbit L α t ω x 0),
    ?_, ?_⟩
  · rw [abs_mul, abs_div, abs_of_pos hLpos]
    exact mul_le_mul_of_nonneg_left (abs_exampleCoupling_le _ _ _) (by positivity)
  · rw [errataStarOrbit_def, networkOrbit_succ, networkStep_def, maxDegree_starGraph_zero hL,
      neighborFinset_starGraph_succ, Finset.sum_singleton, shift_iterate_zero,
      exampleContraction_def, ← QuotientAddGroup.mk_add]
    rfl

private lemma errataStarFluctuation_ge_half_of_block {L : ℕ} (hL : 1 ≤ L) {α : ℝ}
    (hα0 : 0 < α) (hαL : α ≤ (L : ℝ) / 60) (r : ℕ)
    (ω : ℕ → Fin (L + 1) → Fin 4) (x : Fin (L + 1) → UnitAddCircle)
    (hb0 : ∀ j : Fin L, ω (3 * r) j.succ = 0)
    (hb1 : ∀ j : Fin L, ω (3 * r + 1) j.succ = 0)
    (hb2 : ∀ j : Fin L, ω (3 * r + 2) j.succ = 1) :
    α / 2 ≤ errataStarFluctuation L α (3 * r + 3) ω x := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hc_bd : |α| / (L : ℝ) * (17 / 6) ≤ 1 / 20 := by
    rw [abs_of_pos hα0]
    have hdiv : α / (L : ℝ) ≤ 1 / 60 := (div_le_div_iff₀ hLpos (by norm_num)).mpr (by linarith)
    linarith
  have hd_half (y : UnitAddCircle) : dist y 0 ≤ 1 / 2 := by
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [dist_zero_right, UnitAddCircle.norm_eq]; exact abs_sub_round u
  have hd_coe (u : ℝ) : dist (u : UnitAddCircle) 0 ≤ |u| := by
    rw [dist_zero_right, UnitAddCircle.norm_eq]; simpa using round_le u 0
  have hleaf : ∀ j : Fin L, 1 / 2 ≤ circleSin (errataStarOrbit L α (3 * r + 3) ω x j.succ) := by
    intro j
    obtain ⟨c₀, hc₀, hstep₀⟩ := errataStarOrbit_leaf_step hL α (3 * r) ω x j
    obtain ⟨c₁, hc₁, hstep₁⟩ := errataStarOrbit_leaf_step hL α (3 * r + 1) ω x j
    obtain ⟨c₂, hc₂, hstep₂⟩ := errataStarOrbit_leaf_step hL α (3 * r + 2) ω x j
    have hc₀' : |c₀| ≤ 1 / 20 := hc₀.trans hc_bd
    have hc₁' : |c₁| ≤ 1 / 20 := hc₁.trans hc_bd
    have hc₂' : |c₂| ≤ 1 / 20 := hc₂.trans hc_bd
    have hd₀ := hd_half (errataStarOrbit L α (3 * r) ω x j.succ)
    have hd₀_nn : 0 ≤ dist (errataStarOrbit L α (3 * r) ω x j.succ) 0 := dist_nonneg
    have hd₁ : dist (errataStarOrbit L α (3 * r + 1) ω x j.succ) 0 ≤ 3 / 10 := by
      rw [hstep₀, hb0 j]; simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero,
        zero_div, add_zero]
      exact (hd_coe _).trans (abs_le.mpr ⟨by linarith [abs_le.mp hc₀'],
        by linarith [abs_le.mp hc₀']⟩)
    have hd₁_nn : 0 ≤ dist (errataStarOrbit L α (3 * r + 1) ω x j.succ) 0 := dist_nonneg
    have hd₂ : dist (errataStarOrbit L α (3 * r + 2) ω x j.succ) 0 ≤ 1 / 5 := by
      rw [show 3 * r + 2 = (3 * r + 1) + 1 by omega, hstep₁, hb1 j]
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, zero_div, add_zero]
      exact (hd_coe _).trans (abs_le.mpr ⟨by linarith [abs_le.mp hc₁'],
        by linarith [abs_le.mp hc₁']⟩)
    have hd₂_nn : 0 ≤ dist (errataStarOrbit L α (3 * r + 2) ω x j.succ) 0 := dist_nonneg
    rw [show 3 * r + 3 = (3 * r + 2) + 1 by omega, hstep₂, hb2 j]
    simp only [Fin.val_one, Nat.cast_one, circleSin_coe]
    exact sin_two_pi_ge_half_of_mem_Icc
      ⟨by linarith [(abs_le.mp hc₂').1], by linarith [(abs_le.mp hc₂').2]⟩
  have hfluct : errataStarFluctuation L α (3 * r + 3) ω x =
      α * ((L : ℝ)⁻¹ * ∑ j : Fin L, circleSin (errataStarOrbit L α (3 * r + 3) ω x j.succ)) := by
    rw [errataStarFluctuation_def, starFluctuation_def, integral_exampleCoupling_haarAddCircle]
    simp_rw [exampleCoupling_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hL0 : (L : ℝ) ≠ 0 := hLpos.ne'; field_simp; ring
  rw [hfluct]
  have hsum : (L : ℝ) * (1 / 2) ≤
      ∑ j : Fin L, circleSin (errataStarOrbit L α (3 * r + 3) ω x j.succ) := by
    calc (L : ℝ) * (1 / 2) = ∑ _j : Fin L, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin L, circleSin (errataStarOrbit L α (3 * r + 3) ω x j.succ) :=
          Finset.sum_le_sum fun j _ ↦ hleaf j
  have havg : 1 / 2 ≤
      (L : ℝ)⁻¹ * ∑ j : Fin L, circleSin (errataStarOrbit L α (3 * r + 3) ω x j.succ) := by
    rw [← inv_mul_cancel_left₀ hLpos.ne' (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  linarith [mul_le_mul_of_nonneg_left havg hα0.le]

private def blockEquivThree : ℕ × Fin 3 ≃ ℕ where
  toFun p := 3 * p.1 + p.2.1
  invFun t := (t / 3, ⟨t % 3, Nat.mod_lt t (by decide)⟩)
  left_inv p := by
    rcases p with ⟨r, ⟨k, hk⟩⟩
    apply Prod.ext
    · dsimp; omega
    · apply Fin.ext; dsimp; omega
  right_inv t := by dsimp; omega

/-- On the four-contraction circle star network (`1 ≤ L`, `0 < α ≤ L / 60`), across `M` disjoint
3-step blocks, `Prob(∀ t ≤ 3 * M, |ξ^t| ≤ ε) ≤ (1 - (1 / 64) ^ L) ^ M` whenever `ε < α / 2`. -/
theorem errata_item2a_window_prob_le_pow {L : ℕ} (hL : 1 ≤ L) {α ε : ℝ}
    (hα0 : 0 < α) (hαL : α ≤ (L : ℝ) / 60) (hε : ε < α / 2) (M : ℕ) :
    (errataStarProbMeasure L).real
        {p | ∀ t ∈ Finset.Ico 0 (3 * M + 1), |errataStarFluctuation L α t p.1 p.2| ≤ ε} ≤
      (1 - (1 / 64 : ℝ) ^ L) ^ M := by
  let μStep : Measure (Fin (L + 1) → Fin 4) :=
    Measure.pi fun _ : Fin (L + 1) ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))
  let μBlk : Measure (Fin 3 → Fin (L + 1) → Fin 4) := Measure.pi fun _ : Fin 3 ↦ μStep
  let stepSet (c : Fin 4) : Set (Fin (L + 1) → Fin 4) :=
    Set.univ.pi fun i : Fin (L + 1) ↦ if i = 0 then Set.univ else {c}
  let hitBlk : Set (Fin 3 → Fin (L + 1) → Fin 4) :=
    Set.univ.pi fun k : Fin 3 ↦ stepSet (if k.1 < 2 then 0 else 1)
  have hunif (c : Fin 4) :
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4)) {c} = 1 / 4 := by
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton', Fintype.card_fin]
    · norm_num
    · exact (Set.toFinite {c}).measurableSet
  have hstep_meas (c : Fin 4) : μStep (stepSet c) = (1 / 4 : ℝ≥0∞) ^ L := by
    rw [Measure.pi_pi, Fin.prod_univ_succ]
    simp only [↓reduceIte, measure_univ, one_mul, Fin.succ_ne_zero, hunif, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hhit_meas : μBlk hitBlk = (1 / 64 : ℝ≥0∞) ^ L := by
    rw [Measure.pi_pi, Fin.prod_univ_three]
    simp only [Fin.isValue, Fin.val_zero, Nat.ofNat_pos, ↓reduceIte, hstep_meas, Fin.val_one,
      Nat.one_lt_ofNat, Fin.val_two, lt_self_iff_false]
    rw [← mul_pow, ← mul_pow]; congr 1
    rw [one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hcompl_real : μBlk.real hitBlkᶜ = 1 - (1 / 64 : ℝ) ^ L := by
    rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet, measureReal_def, hhit_meas,
      ENNReal.toReal_pow]
    norm_num
  let ePerm := (MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ Fin (L + 1) → Fin 4)
    blockEquivThree).symm
  let toBlocks : (ℕ → Fin (L + 1) → Fin 4) → (ℕ → Fin 3 → Fin (L + 1) → Fin 4) :=
    (MeasurableEquiv.curry ℕ (Fin 3) (Fin (L + 1) → Fin 4)) ∘ ePerm
  have htoBlocks_apply (ω : ℕ → Fin (L + 1) → Fin 4) (r : ℕ) (k : Fin 3) :
      toBlocks ω r k = ω (3 * r + k.1) := rfl
  have hmap : (errataStarNoiseMeasure L).map toBlocks = Measure.infinitePi fun _ : ℕ ↦ μBlk := by
    have h1 : (errataStarNoiseMeasure L).map ePerm =
        Measure.infinitePi fun p : ℕ × Fin 3 ↦ (fun _ : ℕ ↦ fun _ : Fin 3 ↦ μStep) p.1 p.2 := by
      rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]
      simpa [ePerm, errataStarNoiseMeasure_def, μStep] using
        (Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℕ ↦ μStep) blockEquivThree).symm
    have h2 : (errataStarNoiseMeasure L).map toBlocks =
        ((errataStarNoiseMeasure L).map ePerm).map
          (MeasurableEquiv.curry ℕ (Fin 3) (Fin (L + 1) → Fin 4)) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rw [h2, h1, Measure.infinitePi_map_curry (fun _ : ℕ ↦ fun _ : Fin 3 ↦ μStep)]
    simp [μBlk, Measure.infinitePi_eq_pi]
  let avoidNoise : Set (ℕ → Fin (L + 1) → Fin 4) :=
    toBlocks ⁻¹' ((Finset.range M : Set ℕ).pi fun _ ↦ hitBlkᶜ)
  have havoid_real : (errataStarNoiseMeasure L).real avoidNoise = (1 - (1 / 64 : ℝ) ^ L) ^ M := by
    have hm : MeasurableSet ((Finset.range M : Set ℕ).pi fun _ ↦ hitBlkᶜ) :=
      MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ (Set.toFinite _).measurableSet
    have hmeas_toBlocks : Measurable toBlocks :=
      (MeasurableEquiv.curry ℕ (Fin 3) (Fin (L + 1) → Fin 4)).measurable.comp ePerm.measurable
    have hval : errataStarNoiseMeasure L avoidNoise =
        (Measure.infinitePi fun _ : ℕ ↦ μBlk) ((Finset.range M : Set ℕ).pi fun _ ↦ hitBlkᶜ) := by
      rw [← hmap, Measure.map_apply hmeas_toBlocks hm]
    rw [measureReal_def, hval, Measure.infinitePi_pi _ fun _ _ ↦ (Set.toFinite _).measurableSet,
      Finset.prod_const, Finset.card_range, ENNReal.toReal_pow, ← measureReal_def, hcompl_real]
  have hsub : {p : (ℕ → Fin (L + 1) → Fin 4) × (Fin (L + 1) → UnitAddCircle) |
      ∀ t ∈ Finset.Ico 0 (3 * M + 1), |errataStarFluctuation L α t p.1 p.2| ≤ ε} ⊆
      avoidNoise ×ˢ Set.univ := by
    rintro ⟨ω, x⟩ hωx
    refine ⟨fun r hr hhit ↦ ?_, Set.mem_univ x⟩
    have hrM : r < M := Finset.mem_range.mp hr
    have hb0 : ∀ j : Fin L, ω (3 * r) j.succ = 0 := fun j ↦ by
      simpa [htoBlocks_apply, stepSet, Fin.succ_ne_zero] using
        hhit (0 : Fin 3) (Set.mem_univ _) j.succ (Set.mem_univ _)
    have hb1 : ∀ j : Fin L, ω (3 * r + 1) j.succ = 0 := fun j ↦ by
      simpa [htoBlocks_apply, stepSet, Fin.succ_ne_zero] using
        hhit (1 : Fin 3) (Set.mem_univ _) j.succ (Set.mem_univ _)
    have hb2 : ∀ j : Fin L, ω (3 * r + 2) j.succ = 1 := fun j ↦ by
      simpa [htoBlocks_apply, stepSet, Fin.succ_ne_zero] using
        hhit (2 : Fin 3) (Set.mem_univ _) j.succ (Set.mem_univ _)
    have hge := errataStarFluctuation_ge_half_of_block hL hα0 hαL r ω x hb0 hb1 hb2
    have hle := hωx (3 * r + 3) (Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩)
    linarith [le_abs_self (errataStarFluctuation L α (3 * r + 3) ω x)]
  calc (errataStarProbMeasure L).real
        {p | ∀ t ∈ Finset.Ico 0 (3 * M + 1), |errataStarFluctuation L α t p.1 p.2| ≤ ε}
      ≤ (errataStarProbMeasure L).real (avoidNoise ×ˢ Set.univ) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ = (errataStarNoiseMeasure L).real avoidNoise := by
        rw [errataStarProbMeasure_def, measureReal_def, Measure.prod_prod, measure_univ, mul_one,
          ← measureReal_def]
    _ = (1 - (1 / 64 : ℝ) ^ L) ^ M := havoid_real

/-- **Item 2a (long-window reversal and `t₀`-uniformity counterexample)**: When `6 < L ^ κ` and
`0 < α ≤ L / 60`, (1) for all sufficiently large `T ≥ exp(L^(1 - 2κ))`,
`Prob(max_{t < T} |ξ^t| ≤ 3 L^(-κ) α) < 1 - exp(-L^(1 - 2κ))` (lines 377, 613, 1619); and
(2) `Prob(∀ t₀, |ξ^{t₀}| ≤ 3 L^(-κ) α) = 0` (lines 1617–1620). -/
theorem errata_item2a_long_window_and_t0_counterexample {L : ℕ} (hL : 1 ≤ L) {κ α : ℝ}
    (hLκ : 6 < (L : ℝ) ^ κ) (hα : α ∈ Set.Ioc (0 : ℝ) ((L : ℝ) / 60)) :
    (∃ T₀ : ℕ, Real.exp ((L : ℝ) ^ (1 - 2 * κ)) ≤ (T₀ : ℝ) ∧
      ∀ T ≥ T₀, (errataStarProbMeasure L).real
        {p | ∀ t ∈ Finset.Ico 0 T,
          |errataStarFluctuation L α t p.1 p.2| ≤ 3 * (L : ℝ) ^ (-κ) * α} <
        1 - Real.exp (-(L : ℝ) ^ (1 - 2 * κ))) ∧
      (errataStarProbMeasure L).real
        {p | ∀ t₀ : ℕ, |errataStarFluctuation L α t₀ p.1 p.2| ≤ 3 * (L : ℝ) ^ (-κ) * α} = 0 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hε : 3 * (L : ℝ) ^ (-κ) * α < α / 2 := by
    rw [Real.rpow_neg hLpos.le]
    have hinv : ((L : ℝ) ^ κ)⁻¹ < 1 / 6 := by rw [one_div]; exact inv_strictAnti₀ (by norm_num) hLκ
    nlinarith [hα.1]
  have htend : Tendsto (fun M : ℕ ↦ (1 - (1 / 64 : ℝ) ^ L) ^ M) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (by linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 1 / 64) (by norm_num) (n := L)])
      (by linarith [pow_pos (by positivity : (0 : ℝ) < 1 / 64) L])
  have htarget_pos : 0 < 1 - Real.exp (-(L : ℝ) ^ (1 - 2 * κ)) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.rpow_pos_of_pos hLpos (1 - 2 * κ)))]
  refine ⟨?_, ?_⟩
  · obtain ⟨M₁, hM₁⟩ := (htend.eventually (Iio_mem_nhds htarget_pos)).exists_forall_of_atTop
    let M₀ : ℕ := max M₁ (Nat.ceil (Real.exp ((L : ℝ) ^ (1 - 2 * κ))))
    have hM₀_le : M₀ ≤ 3 * M₀ + 1 := by omega
    refine ⟨3 * M₀ + 1, (Nat.le_ceil _).trans ((Nat.cast_le.mpr (le_max_right M₁ _)).trans
      (Nat.cast_le.mpr hM₀_le)), fun T hT ↦ ?_⟩
    have hsub : {p : (ℕ → Fin (L + 1) → Fin 4) × (Fin (L + 1) → UnitAddCircle) |
        ∀ t ∈ Finset.Ico 0 T, |errataStarFluctuation L α t p.1 p.2| ≤ 3 * (L : ℝ) ^ (-κ) * α} ⊆
        {p | ∀ t ∈ Finset.Ico 0 (3 * M₀ + 1),
          |errataStarFluctuation L α t p.1 p.2| ≤ 3 * (L : ℝ) ^ (-κ) * α} :=
      fun p hp t ht ↦ hp t (Finset.mem_Ico.mpr ⟨Nat.zero_le _,
        lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hT⟩)
    exact ((measureReal_mono hsub).trans
      (errata_item2a_window_prob_le_pow hL hα.1 hα.2 hε M₀)).trans_lt (hM₁ M₀ (le_max_left _ _))
  · apply le_antisymm _ measureReal_nonneg
    refine ge_of_tendsto htend (Eventually.of_forall fun M ↦ ?_)
    have hsub2 : {p : (ℕ → Fin (L + 1) → Fin 4) × (Fin (L + 1) → UnitAddCircle) |
        ∀ t₀ : ℕ, |errataStarFluctuation L α t₀ p.1 p.2| ≤ 3 * (L : ℝ) ^ (-κ) * α} ⊆
        {p | ∀ t ∈ Finset.Ico 0 (3 * M + 1),
          |errataStarFluctuation L α t p.1 p.2| ≤ 3 * (L : ℝ) ^ (-κ) * α} :=
      fun _ hp t _ ↦ hp t
    exact (measureReal_mono hsub2).trans (errata_item2a_window_prob_le_pow hL hα.1 hα.2 hε M)

private lemma exampleStarOrbit_leaf_step {L : ℕ} (hL : 1 ≤ L) (α : ℝ) (t : ℕ)
    (ω : (Fin (L + 1) × ℕ) → Fin 4) (x : Fin (L + 1) → UnitAddCircle) (j : Fin L) :
    ∃ c : ℝ, |c| ≤ |α| / (L : ℝ) * (17 / 6) ∧
      exampleNetworkOrbit (SimpleGraph.starGraph (0 : Fin (L + 1))) α (t + 1) ω x j.succ =
        ((dist (exampleNetworkOrbit (SimpleGraph.starGraph (0 : Fin (L + 1))) α t ω x j.succ)
          0 / 2 + ((ω (j.succ, t) : ℝ) / 4) + c : ℝ) : UnitAddCircle) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let xt := exampleNetworkOrbit (SimpleGraph.starGraph (0 : Fin (L + 1))) α t ω x
  refine ⟨(α / (L : ℝ)) * exampleCoupling (ω (j.succ, t)) (xt j.succ) (xt 0), ?_, ?_⟩
  · rw [abs_mul, abs_div, abs_of_pos hLpos]
    exact mul_le_mul_of_nonneg_left (abs_exampleCoupling_le _ _ _) (by positivity)
  · rw [exampleNetworkOrbit_succ, exampleNetworkStep_def, maxDegree_starGraph_zero hL,
      neighborFinset_starGraph_succ, Finset.sum_singleton, iterate_exampleNoiseShift, zero_add,
      exampleContraction_def, ← QuotientAddGroup.mk_add]

private lemma exampleStarFluctuation_ge_half_of_block {L : ℕ} (hL : 1 ≤ L) {α : ℝ}
    (hα0 : 0 < α) (hαL : α ≤ (L : ℝ) / 60) (r : ℕ)
    (ω : (Fin (L + 1) × ℕ) → Fin 4) (x : Fin (L + 1) → UnitAddCircle)
    (hb0 : ∀ j : Fin L, ω (j.succ, 3 * r) = 0)
    (hb1 : ∀ j : Fin L, ω (j.succ, 3 * r + 1) = 0)
    (hb2 : ∀ j : Fin L, ω (j.succ, 3 * r + 2) = 1) :
    α / 2 ≤ exampleStarFluctuation L α (3 * r + 3) ω x := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hc_bd : |α| / (L : ℝ) * (17 / 6) ≤ 1 / 20 := by
    rw [abs_of_pos hα0]
    have hdiv : α / (L : ℝ) ≤ 1 / 60 := (div_le_div_iff₀ hLpos (by norm_num)).mpr (by linarith)
    linarith
  have hd_half (y : UnitAddCircle) : dist y 0 ≤ 1 / 2 := by
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [dist_zero_right, UnitAddCircle.norm_eq]; exact abs_sub_round u
  have hd_coe (u : ℝ) : dist (u : UnitAddCircle) 0 ≤ |u| := by
    rw [dist_zero_right, UnitAddCircle.norm_eq]; simpa using round_le u 0
  let orb := exampleNetworkOrbit (SimpleGraph.starGraph (0 : Fin (L + 1))) α
  have hleaf : ∀ j : Fin L, 1 / 2 ≤ circleSin (orb (3 * r + 3) ω x j.succ) := by
    intro j
    obtain ⟨c₀, hc₀, hstep₀⟩ := exampleStarOrbit_leaf_step hL α (3 * r) ω x j
    obtain ⟨c₁, hc₁, hstep₁⟩ := exampleStarOrbit_leaf_step hL α (3 * r + 1) ω x j
    obtain ⟨c₂, hc₂, hstep₂⟩ := exampleStarOrbit_leaf_step hL α (3 * r + 2) ω x j
    have hc₀' : |c₀| ≤ 1 / 20 := hc₀.trans hc_bd
    have hc₁' : |c₁| ≤ 1 / 20 := hc₁.trans hc_bd
    have hc₂' : |c₂| ≤ 1 / 20 := hc₂.trans hc_bd
    have hd₀ := hd_half (orb (3 * r) ω x j.succ)
    have hd₀_nn : 0 ≤ dist (orb (3 * r) ω x j.succ) 0 := dist_nonneg
    have hd₁ : dist (orb (3 * r + 1) ω x j.succ) 0 ≤ 3 / 10 := by
      dsimp only [orb]; rw [hstep₀, hb0 j]
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, zero_div, add_zero]
      exact (hd_coe _).trans (abs_le.mpr ⟨by linarith [abs_le.mp hc₀'],
        by linarith [abs_le.mp hc₀']⟩)
    have hd₁_nn : 0 ≤ dist (orb (3 * r + 1) ω x j.succ) 0 := dist_nonneg
    have hd₂ : dist (orb (3 * r + 2) ω x j.succ) 0 ≤ 1 / 5 := by
      dsimp only [orb]; rw [show 3 * r + 2 = (3 * r + 1) + 1 by omega, hstep₁, hb1 j]
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, zero_div, add_zero]
      exact (hd_coe _).trans (abs_le.mpr ⟨by linarith [abs_le.mp hc₁'],
        by linarith [abs_le.mp hc₁']⟩)
    have hd₂_nn : 0 ≤ dist (orb (3 * r + 2) ω x j.succ) 0 := dist_nonneg
    dsimp only [orb]; rw [show 3 * r + 3 = (3 * r + 2) + 1 by omega, hstep₂, hb2 j]
    simp only [Fin.val_one, Nat.cast_one, circleSin_coe]
    exact sin_two_pi_ge_half_of_mem_Icc
      ⟨by linarith [(abs_le.mp hc₂').1], by linarith [(abs_le.mp hc₂').2]⟩
  rw [exampleStarFluctuation_eq_avg_circleSin hL α (3 * r + 3) ω x]
  have hsum : (L : ℝ) * (1 / 2) ≤
      ∑ j : Fin L, circleSin (orb (3 * r + 3) ω x j.succ) := by
    calc (L : ℝ) * (1 / 2) = ∑ _j : Fin L, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin L, circleSin (orb (3 * r + 3) ω x j.succ) :=
          Finset.sum_le_sum fun j _ ↦ hleaf j
  have havg : 1 / 2 ≤
      (L : ℝ)⁻¹ * ∑ j : Fin L, circleSin (orb (3 * r + 3) ω x j.succ) := by
    rw [← inv_mul_cancel_left₀ hLpos.ne' (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hmul := mul_le_mul_of_nonneg_left havg hα0.le
  dsimp only [orb] at hmul
  linarith [show (α / (L : ℝ)) * ∑ j : Fin L, circleSin
      (exampleNetworkOrbit (SimpleGraph.starGraph (0 : Fin (L + 1))) α (3 * r + 3) ω x j.succ) =
    α * ((L : ℝ)⁻¹ * ∑ j : Fin L, circleSin
      (exampleNetworkOrbit (SimpleGraph.starGraph (0 : Fin (L + 1))) α (3 * r + 3) ω x j.succ))
    by ring]

private def exampleBlockEquiv (L : ℕ) : (ℕ × (Fin 3 × Fin (L + 1))) ≃ (Fin (L + 1) × ℕ) :=
  (Equiv.prodAssoc ℕ (Fin 3) (Fin (L + 1))).symm.trans
    ((Equiv.prodCongr blockEquivThree (Equiv.refl (Fin (L + 1)))).trans
      (Equiv.prodComm ℕ (Fin (L + 1))))

/-- On the Example 1.2 star network (`eq:star_dynamics`, `1 ≤ L`, `0 < α ≤ L / 60`) with
independent per-node noise `exampleProbMeasure (Fin (L + 1))`, across `M` disjoint 3-step blocks,
`Prob(∀ t ≤ 3 * M, |exampleStarFluctuation L α t| ≤ ε) ≤ (1 - (1 / 64) ^ L) ^ M` for `ε < α / 2`. -/
theorem errata_item2a_exampleStar_window_prob_le_pow {L : ℕ} (hL : 1 ≤ L) {α ε : ℝ}
    (hα0 : 0 < α) (hαL : α ≤ (L : ℝ) / 60) (hε : ε < α / 2) (M : ℕ) :
    (exampleProbMeasure (Fin (L + 1))).real
        {p | ∀ t ∈ Finset.Ico 0 (3 * M + 1), |exampleStarFluctuation L α t p.1 p.2| ≤ ε} ≤
      (1 - (1 / 64 : ℝ) ^ L) ^ M := by
  let μ₀ : Measure (Fin 4) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))
  let μBlk : Measure ((Fin 3 × Fin (L + 1)) → Fin 4) := Measure.pi fun _ ↦ μ₀
  let hitBlk : Set ((Fin 3 × Fin (L + 1)) → Fin 4) :=
    Set.univ.pi fun q : Fin 3 × Fin (L + 1) ↦
      if q.2 = 0 then Set.univ else {if q.1.1 < 2 then 0 else 1}
  have hunif (c : Fin 4) : μ₀ {c} = 1 / 4 := by
    dsimp only [μ₀]
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton', Fintype.card_fin]
    · norm_num
    · exact (Set.toFinite {c}).measurableSet
  have hslice (c : Fin 4) :
      (∏ i : Fin (L + 1), μ₀ (if i = 0 then Set.univ else {c})) = (1 / 4 : ℝ≥0∞) ^ L := by
    rw [Fin.prod_univ_succ]
    simp only [↓reduceIte, measure_univ, one_mul, Fin.succ_ne_zero, hunif, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hhit_meas : μBlk hitBlk = (1 / 64 : ℝ≥0∞) ^ L := by
    rw [Measure.pi_pi, Fintype.prod_prod_type, Fin.prod_univ_three]
    simp only [Fin.isValue, Fin.val_zero, Nat.ofNat_pos, ↓reduceIte, hslice, Fin.val_one,
      Nat.one_lt_ofNat, Fin.val_two, lt_self_iff_false]
    rw [← mul_pow, ← mul_pow]; congr 1
    rw [one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hcompl_real : μBlk.real hitBlkᶜ = 1 - (1 / 64 : ℝ) ^ L := by
    rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet, measureReal_def, hhit_meas,
      ENNReal.toReal_pow]
    norm_num
  let ePerm := (MeasurableEquiv.piCongrLeft (fun _ : Fin (L + 1) × ℕ ↦ Fin 4)
    (exampleBlockEquiv L)).symm
  let toBlocks : ((Fin (L + 1) × ℕ) → Fin 4) → (ℕ → (Fin 3 × Fin (L + 1)) → Fin 4) :=
    (MeasurableEquiv.curry ℕ (Fin 3 × Fin (L + 1)) (Fin 4)) ∘ ePerm
  have htoBlocks_apply (ω : (Fin (L + 1) × ℕ) → Fin 4) (r : ℕ) (k : Fin 3) (i : Fin (L + 1)) :
      toBlocks ω r (k, i) = ω (i, 3 * r + k.1) := rfl
  have hmap : (exampleNoiseMeasure (Fin (L + 1))).map toBlocks =
      Measure.infinitePi fun _ : ℕ ↦ μBlk := by
    have h1 : (exampleNoiseMeasure (Fin (L + 1))).map ePerm =
        Measure.infinitePi fun p : ℕ × (Fin 3 × Fin (L + 1)) ↦
          (fun _ : ℕ ↦ fun _ : Fin 3 × Fin (L + 1) ↦ μ₀) p.1 p.2 := by
      rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]
      simpa [ePerm, exampleNoiseMeasure_def, μ₀] using
        (Measure.infinitePi_map_piCongrLeft
          (μ := fun _ : Fin (L + 1) × ℕ ↦ μ₀) (exampleBlockEquiv L)).symm
    have h2 : (exampleNoiseMeasure (Fin (L + 1))).map toBlocks =
        ((exampleNoiseMeasure (Fin (L + 1))).map ePerm).map
          (MeasurableEquiv.curry ℕ (Fin 3 × Fin (L + 1)) (Fin 4)) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rw [h2, h1, Measure.infinitePi_map_curry (fun _ : ℕ ↦ fun _ : Fin 3 × Fin (L + 1) ↦ μ₀)]
    simp [μBlk, Measure.infinitePi_eq_pi]
  let avoidNoise : Set ((Fin (L + 1) × ℕ) → Fin 4) :=
    toBlocks ⁻¹' ((Finset.range M : Set ℕ).pi fun _ ↦ hitBlkᶜ)
  have havoid_real : (exampleNoiseMeasure (Fin (L + 1))).real avoidNoise =
      (1 - (1 / 64 : ℝ) ^ L) ^ M := by
    have hm : MeasurableSet ((Finset.range M : Set ℕ).pi fun _ ↦ hitBlkᶜ) :=
      MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ (Set.toFinite _).measurableSet
    have hmeas_toBlocks : Measurable toBlocks :=
      (MeasurableEquiv.curry ℕ (Fin 3 × Fin (L + 1)) (Fin 4)).measurable.comp ePerm.measurable
    have hval : exampleNoiseMeasure (Fin (L + 1)) avoidNoise =
        (Measure.infinitePi fun _ : ℕ ↦ μBlk) ((Finset.range M : Set ℕ).pi fun _ ↦ hitBlkᶜ) := by
      rw [← hmap, Measure.map_apply hmeas_toBlocks hm]
    rw [measureReal_def, hval, Measure.infinitePi_pi _ fun _ _ ↦ (Set.toFinite _).measurableSet,
      Finset.prod_const, Finset.card_range, ENNReal.toReal_pow, ← measureReal_def, hcompl_real]
  have hsub : {p : ((Fin (L + 1) × ℕ) → Fin 4) × (Fin (L + 1) → UnitAddCircle) |
      ∀ t ∈ Finset.Ico 0 (3 * M + 1), |exampleStarFluctuation L α t p.1 p.2| ≤ ε} ⊆
      avoidNoise ×ˢ Set.univ := by
    rintro ⟨ω, x⟩ hωx
    refine ⟨fun r hr hhit ↦ ?_, Set.mem_univ x⟩
    have hrM : r < M := Finset.mem_range.mp hr
    have hb0 : ∀ j : Fin L, ω (j.succ, 3 * r) = 0 := fun j ↦ by
      simpa [htoBlocks_apply, hitBlk, Fin.succ_ne_zero] using
        hhit ((0 : Fin 3), j.succ) (Set.mem_univ _)
    have hb1 : ∀ j : Fin L, ω (j.succ, 3 * r + 1) = 0 := fun j ↦ by
      simpa [htoBlocks_apply, hitBlk, Fin.succ_ne_zero] using
        hhit ((1 : Fin 3), j.succ) (Set.mem_univ _)
    have hb2 : ∀ j : Fin L, ω (j.succ, 3 * r + 2) = 1 := fun j ↦ by
      simpa [htoBlocks_apply, hitBlk, Fin.succ_ne_zero] using
        hhit ((2 : Fin 3), j.succ) (Set.mem_univ _)
    have hge := exampleStarFluctuation_ge_half_of_block hL hα0 hαL r ω x hb0 hb1 hb2
    have hle := hωx (3 * r + 3) (Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩)
    linarith [le_abs_self (exampleStarFluctuation L α (3 * r + 3) ω x)]
  calc (exampleProbMeasure (Fin (L + 1))).real
        {p | ∀ t ∈ Finset.Ico 0 (3 * M + 1), |exampleStarFluctuation L α t p.1 p.2| ≤ ε}
      ≤ (exampleProbMeasure (Fin (L + 1))).real (avoidNoise ×ˢ Set.univ) :=
        measureReal_mono hsub
    _ = (exampleNoiseMeasure (Fin (L + 1))).real avoidNoise := by
        rw [exampleProbMeasure_def, measureReal_def, Measure.prod_prod, measure_univ, mul_one,
          ← measureReal_def]
    _ = (1 - (1 / 64 : ℝ) ^ L) ^ M := havoid_real

/-- **Item 2a on `exampleStarFluctuation` and `exampleHubFluctuation` (Theorems A(ii) and C(ii),
lines 377–380 and 613–616 of `arXiv:2408.11178v2`)**:
Directly on the per-node noise product space `exampleProbMeasure (Fin (L + 1))` of Eq. (3)
(`eq:star_dynamics`) and the `(L, 1, 1)`-locally star-like graph `starGraph (0 : Fin (L + 1))`,
when `6 < L ^ κ` and `0 < α ≤ L / 60`, there exists `T₀ ≥ exp(L ^ (1 - 2 * κ))` such that for all
`T ≥ T₀`, both `exampleStarFluctuation` (Theorem A(ii)) and `exampleHubFluctuation` on
`hubSet (starGraph 0) L` (Theorem C(ii)) violate the `1 - exp(-L ^ (1 - 2 * κ))` lower bound, and
`Prob(∀ t₀, |exampleStarFluctuation L α t₀| ≤ 3 * L ^ (-κ) * α) = 0`. -/
theorem errata_item2a_exampleStar_and_hub_long_window_counterexample {L : ℕ} (hL : 1 ≤ L)
    {κ α : ℝ} (hLκ : 6 < (L : ℝ) ^ κ) (hα : α ∈ Set.Ioc (0 : ℝ) ((L : ℝ) / 60)) :
    IsLocallyStarLike (SimpleGraph.starGraph (0 : Fin (L + 1))) L 1 1 ∧
      (∃ T₀ : ℕ, Real.exp ((L : ℝ) ^ (1 - 2 * κ)) ≤ (T₀ : ℝ) ∧
        ∀ T ≥ T₀,
          (exampleProbMeasure (Fin (L + 1))).real
            {p | ∀ t ∈ Finset.Ico 0 T,
              |exampleStarFluctuation L α t p.1 p.2| ≤ 3 * (L : ℝ) ^ (-κ) * α} <
            1 - Real.exp (-(L : ℝ) ^ (1 - 2 * κ)) ∧
          (exampleProbMeasure (Fin (L + 1))).real
            {p | ∀ i ∈ hubSet (SimpleGraph.starGraph (0 : Fin (L + 1))) L,
              ∀ t ∈ Finset.Ico 0 T,
                |exampleHubFluctuation (SimpleGraph.starGraph (0 : Fin (L + 1))) 1 α t p.1 p.2 i| ≤
                  3 * α * (L : ℝ) ^ (-κ)} <
            1 - Real.exp (-(L : ℝ) ^ (1 - 2 * κ))) ∧
      (exampleProbMeasure (Fin (L + 1))).real
        {p | ∀ t₀ : ℕ, |exampleStarFluctuation L α t₀ p.1 p.2| ≤ 3 * (L : ℝ) ^ (-κ) * α} = 0 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hε : 3 * (L : ℝ) ^ (-κ) * α < α / 2 := by
    rw [Real.rpow_neg hLpos.le]
    have hinv : ((L : ℝ) ^ κ)⁻¹ < 1 / 6 := by rw [one_div]; exact inv_strictAnti₀ (by norm_num) hLκ
    nlinarith [hα.1]
  have htend : Tendsto (fun M : ℕ ↦ (1 - (1 / 64 : ℝ) ^ L) ^ M) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (by linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 1 / 64) (by norm_num) (n := L)])
      (by linarith [pow_pos (by positivity : (0 : ℝ) < 1 / 64) L])
  have htarget_pos : 0 < 1 - Real.exp (-(L : ℝ) ^ (1 - 2 * κ)) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.rpow_pos_of_pos hLpos (1 - 2 * κ)))]
  have h0_hub : (0 : Fin (L + 1)) ∈ hubSet (SimpleGraph.starGraph (0 : Fin (L + 1))) L := by
    simp [mem_hubSet]
  refine ⟨isLocallyStarLike_starGraph_zero hL, ?_, ?_⟩
  · obtain ⟨M₁, hM₁⟩ := (htend.eventually (Iio_mem_nhds htarget_pos)).exists_forall_of_atTop
    let M₀ : ℕ := max M₁ (Nat.ceil (Real.exp ((L : ℝ) ^ (1 - 2 * κ))))
    have hM₀_le : M₀ ≤ 3 * M₀ + 1 := by omega
    refine ⟨3 * M₀ + 1, (Nat.le_ceil _).trans ((Nat.cast_le.mpr (le_max_right M₁ _)).trans
      (Nat.cast_le.mpr hM₀_le)), fun T hT ↦ ?_⟩
    have hstar_lt : (exampleProbMeasure (Fin (L + 1))).real
        {p | ∀ t ∈ Finset.Ico 0 T,
          |exampleStarFluctuation L α t p.1 p.2| ≤ 3 * (L : ℝ) ^ (-κ) * α} <
        1 - Real.exp (-(L : ℝ) ^ (1 - 2 * κ)) := by
      have hsub : {p : ((Fin (L + 1) × ℕ) → Fin 4) × (Fin (L + 1) → UnitAddCircle) |
          ∀ t ∈ Finset.Ico 0 T, |exampleStarFluctuation L α t p.1 p.2| ≤ 3 * (L : ℝ) ^ (-κ) * α} ⊆
          {p | ∀ t ∈ Finset.Ico 0 (3 * M₀ + 1),
            |exampleStarFluctuation L α t p.1 p.2| ≤ 3 * (L : ℝ) ^ (-κ) * α} :=
        fun p hp t ht ↦ hp t (Finset.mem_Ico.mpr ⟨Nat.zero_le _,
          lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hT⟩)
      exact ((measureReal_mono hsub).trans
        (errata_item2a_exampleStar_window_prob_le_pow hL hα.1 hα.2 hε M₀)).trans_lt
        (hM₁ M₀ (le_max_left _ _))
    refine ⟨hstar_lt, (measureReal_mono ?_).trans_lt hstar_lt⟩
    intro p hp t ht
    have h0 := hp 0 h0_hub t ht
    rwa [exampleHubFluctuation_def, hubFluctuation_starGraph_zero_eq_starFluctuation hL,
      ← exampleStarFluctuation_def, show 3 * α * (L : ℝ) ^ (-κ) = 3 * (L : ℝ) ^ (-κ) * α by ring]
      at h0
  · apply le_antisymm _ measureReal_nonneg
    refine ge_of_tendsto htend (Eventually.of_forall fun M ↦ ?_)
    have hsub2 : {p : ((Fin (L + 1) × ℕ) → Fin 4) × (Fin (L + 1) → UnitAddCircle) |
        ∀ t₀ : ℕ, |exampleStarFluctuation L α t₀ p.1 p.2| ≤ 3 * (L : ℝ) ^ (-κ) * α} ⊆
        {p | ∀ t ∈ Finset.Ico 0 (3 * M + 1),
          |exampleStarFluctuation L α t p.1 p.2| ≤ 3 * (L : ℝ) ^ (-κ) * α} :=
      fun _ hp t _ ↦ hp t
    exact (measureReal_mono hsub2).trans
      (errata_item2a_exampleStar_window_prob_le_pow hL hα.1 hα.2 hε M)

private lemma torusC4Norm_const_mul_circleSin {c : ℝ} (hc : 0 ≤ c) :
    IsTorusC4 (fun p : UnitAddCircle × UnitAddCircle ↦ c * circleSin p.2) ∧
      c ≤ torusC4Norm (fun p : UnitAddCircle × UnitAddCircle ↦ c * circleSin p.2) ∧
      torusC4Norm (fun p : UnitAddCircle × UnitAddCircle ↦ c * circleSin p.2) ≤
        c * (2 * Real.pi) ^ 4 := by
  let f : UnitAddCircle × UnitAddCircle → ℝ := fun p ↦ c * circleSin p.2
  let Lproj : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (2 * Real.pi) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let g : ℝ → ℝ := fun u ↦ c * Real.sin u
  have hlift : torusLift f = g ∘ Lproj := by ext x; simp [torusLift_apply, f, g, Lproj, smul_eq_mul]
  have hg_cd : ContDiff ℝ 4 g := contDiff_const.mul (Real.contDiff_sin.of_le le_top)
  have hf_c4 : IsTorusC4 f := by rw [isTorusC4_iff, hlift]; exact hg_cd.comp Lproj.contDiff
  have hL_norm : ‖Lproj‖ ≤ 2 * Real.pi := by
    refine ContinuousLinearMap.opNorm_le_bound Lproj (by positivity) fun x ↦ ?_
    simp only [Lproj, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x 1) (by positivity)
  have hlow : c ≤ torusC4Norm f := by
    have hpt := hf_c4.abs_le_torusC4Norm 0 ((1 / 4 : ℝ) : UnitAddCircle)
    have hval : f (0, ((1 / 4 : ℝ) : UnitAddCircle)) = c := by
      simp only [f, circleSin_coe, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
        Real.sin_pi_div_two, mul_one]
    rwa [hval, abs_of_nonneg hc] at hpt
  have hhi : torusC4Norm f ≤ c * (2 * Real.pi) ^ 4 := by
    rw [torusC4Norm_def]
    refine csSup_le ⟨0, ⟨(⟨0, by decide⟩, 0), by simp [torusLift_apply, f]⟩⟩ ?_
    rintro _ ⟨⟨⟨j, hj⟩, x⟩, rfl⟩
    dsimp only
    rw [hlift]
    have hcomp := Lproj.norm_iteratedFDeriv_comp_right_le hg_cd x (by exact_mod_cast hj)
    have hg_norm : ‖iteratedFDeriv ℝ j g (Lproj x)‖ ≤ c := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
        show g = fun u ↦ c * Real.sin u from rfl,
        iteratedDeriv_const_mul c (Real.contDiff_sin.contDiffAt.of_le le_top),
        abs_mul, abs_of_nonneg hc]
      exact mul_le_of_le_one_right hc (Real.abs_iteratedDeriv_sin_le_one j (Lproj x))
    have hpow : ‖Lproj‖ ^ j ≤ (2 * Real.pi) ^ 4 :=
      (pow_le_pow_left₀ (norm_nonneg _) hL_norm j).trans
        (pow_le_pow_right₀ (by linarith [Real.two_le_pi]) hj)
    exact hcomp.trans (mul_le_mul hg_norm hpow (by positivity) hc)
  exact ⟨hf_c4, hlow, hhi⟩

/-! ## Item 3 (and Haar Lower Bound Shared with Item 2b) -/

/-- The Haar probability on `UnitAddCircle` of `{y | 1 / 2 < |circleSin y|}` is at least `2 / 3`. -/
theorem errata_item3_haar_abs_circleSin_gt_half :
    2 / 3 ≤ AddCircle.haarAddCircle.real {y : UnitAddCircle | 1 / 2 < |circleSin y|} := by
  have hpi := Real.pi_pos
  have hmp : MeasurePreserving (QuotientAddGroup.mk : ℝ → UnitAddCircle)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) AddCircle.haarAddCircle := by
    have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    simpa [hvol, zero_add] using UnitAddCircle.measurePreserving_mk 0
  have hmeas_set : MeasurableSet {y : UnitAddCircle | 1 / 2 < |circleSin y|} :=
    (isOpen_lt continuous_const (continuous_abs.comp continuous_circleSin)).measurableSet
  have hpre : (volume.restrict (Set.Ioc (0 : ℝ) 1)).real
      ((QuotientAddGroup.mk : ℝ → UnitAddCircle) ⁻¹' {y | 1 / 2 < |circleSin y|}) =
      AddCircle.haarAddCircle.real {y : UnitAddCircle | 1 / 2 < |circleSin y|} := by
    simp only [Measure.real, hmp.measure_preimage hmeas_set.nullMeasurableSet]
  rw [← hpre, measureReal_restrict_apply
    (hmeas_set.preimage QuotientAddGroup.continuous_mk.measurable)]
  let U : Set ℝ := Set.Ioo (1 / 12 : ℝ) (5 / 12) ∪ Set.Ioo (7 / 12 : ℝ) (11 / 12)
  have hsub : U ⊆ ((QuotientAddGroup.mk : ℝ → UnitAddCircle) ⁻¹' {y | 1 / 2 < |circleSin y|}) ∩
      Set.Ioc (0 : ℝ) 1 := by
    intro t ht
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, circleSin_coe, Set.mem_Ioc]
    have hsin_gt {u : ℝ} (hu : u ∈ Set.Ioo (1 / 12 : ℝ) (5 / 12)) :
        1 / 2 < Real.sin (2 * Real.pi * u) := by
      rcases le_total u (1 / 4) with hq | hq
      · calc (1 / 2 : ℝ) = Real.sin (Real.pi / 6) := Real.sin_pi_div_six.symm
          _ < Real.sin (2 * Real.pi * u) := Real.sin_lt_sin_of_lt_of_le_pi_div_two
              (by nlinarith [hu.1]) (by nlinarith) (by nlinarith [hu.1])
      · rw [← Real.sin_pi_sub]
        calc (1 / 2 : ℝ) = Real.sin (Real.pi / 6) := Real.sin_pi_div_six.symm
          _ < Real.sin (Real.pi - 2 * Real.pi * u) := Real.sin_lt_sin_of_lt_of_le_pi_div_two
              (by nlinarith [hu.2]) (by nlinarith) (by nlinarith [hu.2])
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(hsin_gt ⟨h1, h2⟩).trans_le (le_abs_self _), ⟨by linarith, by linarith⟩⟩
    · refine ⟨?_, ⟨by linarith, by linarith⟩⟩
      rw [show 2 * Real.pi * t = 2 * Real.pi * (t - 1 / 2) + Real.pi by ring,
        Real.sin_add_pi, abs_neg]
      exact (hsin_gt ⟨by linarith, by linarith⟩).trans_le (le_abs_self _)
  have hdisj : Disjoint (Set.Ioo (1 / 12 : ℝ) (5 / 12)) (Set.Ioo (7 / 12 : ℝ) (11 / 12)) :=
    Set.disjoint_left.mpr fun u hu1 hu2 ↦ by linarith [hu1.2, hu2.1]
  have hU_val : volume.real U = 2 / 3 := by
    rw [measureReal_union hdisj measurableSet_Ioo measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne,
      Real.volume_real_Ioo, Real.volume_real_Ioo]
    norm_num
  exact hU_val ▸ measureReal_mono hsub (lt_of_le_of_lt (measure_mono Set.inter_subset_right)
    measure_Ioc_lt_top).ne

/-- **Item 2b (`K^2` vs. `K` scaling inhomogeneity in `thm:star_ACS`(ii))**: For scaled sinusoidal
coupling `h_c(z, y) = c * circleSin y` (`0 < c < 1 / (2 * (2 * π) ^ 8)`) on `L = 1` at `α > 0`,
`K_c = torusC4Norm h_c` satisfies `0 < K_c ≤ c * (2 * π) ^ 4` and `(1 : ℝ)^(-κ) * α * K_c ^ 2 <
α * c / 2`, so at `t = 0` under Haar measure `|ξ| > (1 : ℝ)^(-κ) * α * K_c ^ 2` with probability at
least `2 / 3` (`arXiv:2408.11178v2`, line 1620). -/
theorem errata_item2b_inhomogeneous_K_sq_counterexample {α κ c : ℝ}
    (hα : 0 < α) (hc0 : 0 < c) (hc : c < 1 / (2 * (2 * Real.pi) ^ 8)) :
    let K_c := torusC4Norm (fun p : UnitAddCircle × UnitAddCircle ↦ c * circleSin p.2)
    IsTorusC4 (fun p : UnitAddCircle × UnitAddCircle ↦ c * circleSin p.2) ∧
      0 < K_c ∧ K_c ≤ c * (2 * Real.pi) ^ 4 ∧
      (1 : ℝ) ^ (-κ) * α * K_c ^ 2 < α * c / 2 ∧
      2 / 3 ≤ (Measure.pi fun _ : Fin 2 ↦ AddCircle.haarAddCircle).real
        {x | (1 : ℝ) ^ (-κ) * α * K_c ^ 2 <
          |starFluctuation 1 AddCircle.haarAddCircle
            (fun _ : Unit ↦ fun _ y ↦ c * circleSin y) α () x|} := by
  intro K_c
  obtain ⟨hc4, hlow, hhi⟩ := torusC4Norm_const_mul_circleSin hc0.le
  have hKpos : 0 < K_c := lt_of_lt_of_le hc0 hlow
  have hK2_lt : (1 : ℝ) ^ (-κ) * α * K_c ^ 2 < α * c / 2 := by
    rw [Real.one_rpow, one_mul]
    have hKsq : K_c ^ 2 ≤ c ^ 2 * (2 * Real.pi) ^ 8 :=
      (pow_le_pow_left₀ hKpos.le hhi 2).trans_eq (by ring)
    have hc_mul : c * (2 * (2 * Real.pi) ^ 8) < 1 := (lt_div_iff₀ (by positivity)).mp hc
    nlinarith [mul_lt_mul_of_pos_left (by nlinarith [hc0] : c ^ 2 * (2 * Real.pi) ^ 8 < c / 2) hα]
  refine ⟨hc4, hKpos, hhi, hK2_lt, ?_⟩
  have hmp := measurePreserving_eval
    (fun _ : Fin 2 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) 1
  have hm0 : MeasurableSet {y : UnitAddCircle | 1 / 2 < |circleSin y|} :=
    (isOpen_lt continuous_const (continuous_abs.comp continuous_circleSin)).measurableSet
  have hpre : (Measure.pi fun _ : Fin 2 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)).real
      ((fun x : Fin 2 → UnitAddCircle ↦ x 1) ⁻¹' {y | 1 / 2 < |circleSin y|}) =
      AddCircle.haarAddCircle.real {y | 1 / 2 < |circleSin y|} := by
    simp only [Measure.real, hmp.measure_preimage hm0.nullMeasurableSet]
  refine (hpre ▸ errata_item3_haar_abs_circleSin_gt_half).trans
    (measureReal_mono fun x hx ↦ ?_)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
  have hf : starFluctuation 1 AddCircle.haarAddCircle
      (fun _ : Unit ↦ fun _ y ↦ c * circleSin y) α () x = (α * c) * circleSin (x 1) := by
    rw [starFluctuation_def, integral_const_mul, integral_circleSin_haarAddCircle, mul_zero,
      sub_zero, Fin.sum_univ_one]
    simp only [Fin.succ_zero_eq_one]; ring
  rw [hf, abs_mul, abs_of_pos (mul_pos hα hc0)]
  exact hK2_lt.trans (by linarith [mul_lt_mul_of_pos_left hx (mul_pos hα hc0)])

private lemma exists_haar_typical_leaf_orbit :
    ∃ xs : ℕ → Fin 2 → UnitAddCircle,
      (∀ f : C(Fin 1 → UnitAddCircle, ℝ),
        Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (fun j ↦ xs t j.succ))
          atTop (𝓝 (∫ y, f y ∂(Measure.pi fun _ : Fin 1 ↦ AddCircle.haarAddCircle)))) ∧
      ∃ r : ℝ, 2 / 3 ≤ r ∧
        Tendsto (fun T : ℕ ↦ visitFreq {y : UnitAddCircle | 1 / 2 < |circleSin y|}
          (fun t ↦ xs t 1) T) atTop (𝓝 r) := by
  let Q : Measure (Fin 1 → UnitAddCircle) :=
    Measure.pi fun _ : Fin 1 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)
  let P : Measure (ℕ → Fin 1 → UnitAddCircle) := Measure.infinitePi fun _ : ℕ ↦ Q
  let dseq : ℕ → C(Fin 1 → UnitAddCircle, ℝ) :=
    TopologicalSpace.denseSeq C(Fin 1 → UnitAddCircle, ℝ)
  have hd_ae : ∀ k : ℕ, ∀ᵐ u ∂P,
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, dseq k (u t))
        atTop (𝓝 (∫ y, dseq k y ∂Q)) := fun k ↦ by
    simpa [smul_eq_mul] using TauCeti.Probability.strong_law_ae_infinitePi Q
      ((dseq k).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  let B : Set (Fin 1 → UnitAddCircle) := {y | 1 / 2 < |circleSin (y 0)|}
  have hB_meas : MeasurableSet B :=
    (isOpen_lt continuous_const (continuous_abs.comp (continuous_circleSin.comp
      (continuous_apply 0)))).measurableSet
  let oneFun : (Fin 1 → UnitAddCircle) → ℝ := fun _ ↦ 1
  have hB_ae : ∀ᵐ u ∂P,
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, B.indicator oneFun (u t))
        atTop (𝓝 (∫ y, B.indicator oneFun y ∂Q)) := by
    simpa [smul_eq_mul, oneFun, P] using TauCeti.Probability.strong_law_ae_infinitePi Q
      ((integrable_const (1 : ℝ)).indicator hB_meas)
  obtain ⟨u, hu_d, hu_B⟩ := ((ae_all_iff.mpr hd_ae).and hB_ae).exists
  refine ⟨fun t i ↦ if i = 0 then 0 else u t 0, fun f ↦ ?_,
    ∫ y, B.indicator oneFun y ∂Q, ?_, ?_⟩
  · have hfeq : ∀ t, (fun j : Fin 1 ↦ if j.succ = (0 : Fin 2) then (0 : UnitAddCircle)
        else u t 0) = u t := fun t ↦ by ext j; fin_cases j; simp
    simp_rw [hfeq]; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨g, ⟨k, rfl⟩, hfg⟩ := Metric.mem_closure_iff.mp
      ((TopologicalSpace.denseRange_denseSeq C(Fin 1 → UnitAddCircle, ℝ)) f) (ε / 3) (by positivity)
    have hpt : ∀ y, |f y - dseq k y| ≤ ‖f - dseq k‖ := fun y ↦ by
      simpa [Real.norm_eq_abs] using (f - dseq k).norm_coe_le_norm y
    have hint : |∫ y, f y ∂Q - ∫ y, dseq k y ∂Q| ≤ ‖f - dseq k‖ := by
      rw [← integral_sub (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        ((dseq k).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
        ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans
        ((integral_mono ((f - dseq k).continuous.norm.integrable_of_hasCompactSupport
          (.of_compactSpace _)) (integrable_const _) fun y ↦ by
            simpa [Real.norm_eq_abs] using hpt y).trans_eq (by simp))
    filter_upwards [(Metric.tendsto_nhds.mp (hu_d k)) (ε / 3) (by positivity),
      eventually_ge_atTop 1] with T hT hT1
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
    have havg : |(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (u t) -
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, dseq k (u t)| ≤ ‖f - dseq k‖ := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hTpos)]
      exact ((mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hpt (u t))
          (by positivity))).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hTpos.ne'])
    rw [Real.dist_eq] at hT ⊢
    have h1 := abs_sub_le ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (u t))
      ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, dseq k (u t)) (∫ y, f y ∂Q)
    have h2 := abs_sub_le ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, dseq k (u t))
      (∫ y, dseq k y ∂Q) (∫ y, f y ∂Q)
    rw [abs_sub_comm (∫ y, dseq k y ∂Q) (∫ y, f y ∂Q)] at h2
    linarith [show ‖f - dseq k‖ < ε / 3 by simpa [dist_eq_norm] using hfg]
  · rw [show oneFun = 1 from rfl, integral_indicator_one hB_meas]
    have hmp0 := measurePreserving_eval
      (fun _ : Fin 1 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) 0
    have hm0 : MeasurableSet {z : UnitAddCircle | 1 / 2 < |circleSin z|} :=
      (isOpen_lt continuous_const (continuous_abs.comp continuous_circleSin)).measurableSet
    have hB_eq : B = (Function.eval 0) ⁻¹' {z : UnitAddCircle | 1 / 2 < |circleSin z|} := rfl
    have hpre0 : Q.real B = AddCircle.haarAddCircle.real {z | 1 / 2 < |circleSin z|} := by
      rw [Measure.real, Measure.real, hB_eq]
      dsimp only [Q]
      rw [hmp0.measure_preimage hm0.nullMeasurableSet]
    exact hpre0 ▸ errata_item3_haar_abs_circleSin_gt_half
  · refine hu_B.congr fun T ↦ ?_
    rw [visitFreq_def]; congr 1

/-- Along a `haarAddCircle`-typical decoupled trajectory `xs` on `L = 1`, `h_A(z, y) = A *
circleSin y` with `α_A = A⁻¹` and `K_A = A * (2 * π) ^ 4` satisfies all hypotheses of
`star_reduction_theorem` for `A ≥ 2`, yet `|ξ^t| > 1 / 2` has asymptotic frequency `≥ 2 / 3` while
the unsquared `450 / K_A` bound tends to `0` as `A → +∞` (`thm:star`, `arXiv:2408.11178v2`,
line 764). -/
theorem errata_item3_unsquared_K_counterexample :
    ∃ xs : ℕ → Fin 2 → UnitAddCircle,
      (∀ f : C(Fin 1 → UnitAddCircle, ℝ),
        Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (fun j ↦ xs t j.succ))
          atTop (𝓝 (∫ y, f y ∂(Measure.pi fun _ : Fin 1 ↦ AddCircle.haarAddCircle)))) ∧
      (∀ A : ℝ, 2 ≤ A →
        AdmitsEpsReductionWithFreq
          (fun t ↦ starFluctuation 1 AddCircle.haarAddCircle
            (fun _ : Unit ↦ fun _ y ↦ A * circleSin y) A⁻¹ () (xs t)) (1 / 2)
          (4 * (fourierCutoff A⁻¹ (A * (2 * Real.pi) ^ 4) (1 / 2) : ℝ) *
            Real.exp (-(1 : ℝ) * (1 / 2) ^ 2 * (A⁻¹)⁻¹ ^ 2 *
              (450 / (A * (2 * Real.pi) ^ 4) ^ 2)))) ∧
      ∀ᶠ A : ℝ in atTop,
        ¬ AdmitsEpsReductionWithFreq
          (fun t ↦ starFluctuation 1 AddCircle.haarAddCircle
            (fun _ : Unit ↦ fun _ y ↦ A * circleSin y) A⁻¹ () (xs t)) (1 / 2)
          (4 * (fourierCutoff A⁻¹ (A * (2 * Real.pi) ^ 4) (1 / 2) : ℝ) *
            Real.exp (-(1 : ℝ) * (1 / 2) ^ 2 * (A⁻¹)⁻¹ ^ 2 *
              (450 / (A * (2 * Real.pi) ^ 4)))) := by
  obtain ⟨xs, htyp, r, hr, hfreq⟩ := exists_haar_typical_leaf_orbit
  refine ⟨xs, htyp, fun A hA2 ↦ ?_, ?_⟩
  · have hA0 : 0 < A := by linarith
    have hK0 : 0 < A * (2 * Real.pi) ^ 4 := by positivity
    obtain ⟨hc4, -, hhi⟩ := torusC4Norm_const_mul_circleSin hA0.le
    have hred := star_reduction_theorem (L := 1) le_rfl AddCircle.haarAddCircle
      (h := fun _ : Unit ↦ fun _ y ↦ A * circleSin y) (θ := id)
      (α := A⁻¹) (K := A * (2 * Real.pi) ^ 4) (Lh := A * (2 * Real.pi) ^ 4) (δs := 0) (ε := 1 / 2)
      (inv_pos.mpr hA0) hK0 hK0.le (by norm_num) (ω := ()) (x := xs) (xs := xs)
      (fun _ ↦ ⟨hc4, hhi⟩)
      (fun _ z y₁ y₂ ↦ (hc4.lipschitz_snd z y₁ y₂).trans
        (mul_le_mul_of_nonneg_right hhi dist_nonneg))
      (fun _ _ ↦ by simp) htyp (by norm_num)
    simpa only [Function.iterate_id, id_eq, Nat.cast_one] using hred
  · let Dconst : ℕ := fourierCutoff 1 ((2 * Real.pi) ^ 4) (1 / 2)
    let cExp : ℝ := 225 / (2 * (2 * Real.pi) ^ 4)
    have hcExp_pos : 0 < cExp := by positivity
    have hlim0 : Tendsto (fun A : ℝ ↦ 4 * (Dconst : ℝ) * Real.exp (-(cExp * A))) atTop (𝓝 0) := by
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hcExp_pos))).const_mul
        (4 * (Dconst : ℝ))
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      hlim0.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < r))] with A hA1 hAlt hAdm
    have hA0 : 0 < A := by linarith
    have hD_eq : fourierCutoff A⁻¹ (A * (2 * Real.pi) ^ 4) (1 / 2) = Dconst := by
      dsimp only [Dconst]; rw [fourierCutoff_def, fourierCutoff_def]; congr 2; field_simp [hA0.ne']
    have hexp_eq : -(1 : ℝ) * (1 / 2) ^ 2 * (A⁻¹)⁻¹ ^ 2 * (450 / (A * (2 * Real.pi) ^ 4)) =
        -(cExp * A) := by
      dsimp only [cExp]; field_simp [hA0.ne']; ring
    have hv_eq : (fun T : ℕ ↦ visitFreq {t : ℕ | (1 / 2 : ℝ) <
        |starFluctuation 1 AddCircle.haarAddCircle
          (fun _ : Unit ↦ fun _ y ↦ A * circleSin y) A⁻¹ () (xs t)|} id T) =
        fun T ↦ visitFreq {y : UnitAddCircle | 1 / 2 < |circleSin y|} (fun t ↦ xs t 1) T := by
      ext T; rw [visitFreq_def, visitFreq_def]; congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hf : starFluctuation 1 AddCircle.haarAddCircle
          (fun _ : Unit ↦ fun _ y ↦ A * circleSin y) A⁻¹ () (xs t) = circleSin (xs t 1) := by
        rw [starFluctuation_def, integral_const_mul, integral_circleSin_haarAddCircle, mul_zero,
          sub_zero, Fin.sum_univ_one]
        simp [inv_mul_cancel_left₀ hA0.ne']
      rw [Set.indicator_apply, Set.indicator_apply]
      simp only [Set.mem_ofPred_eq, id_eq, hf]
    rw [admitsEpsReductionWithFreq_iff, hv_eq, hfreq.limsup_eq, hD_eq, hexp_eq] at hAdm
    linarith

/-! ## Item 6: Variance Scaling `1 / L` in `thm:star_ACS`(iii) -/

private lemma measurePreserving_errataStarLeaf (L : ℕ) :
    MeasurePreserving
      (fun p : (ℕ → Fin (L + 1) → Fin 4) × (Fin (L + 1) → UnitAddCircle) ↦
        fun j : Fin L ↦ p.2 j.succ)
      (errataStarProbMeasure L) (Measure.pi fun _ : Fin L ↦ AddCircle.haarAddCircle) := by
  let m₀ : Measure UnitAddCircle := AddCircle.haarAddCircle
  have hsnd_prod : MeasurePreserving Prod.snd (errataStarProbMeasure L)
      (Measure.pi fun _ : Fin (L + 1) ↦ m₀) :=
    ⟨measurable_snd, by
      rw [errataStarProbMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hdecomp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (L + 1) ↦ m₀) 0
  have hsnd_tail : MeasurePreserving Prod.snd
      (m₀.prod (Measure.pi fun _ : Fin L ↦ m₀)) (Measure.pi fun _ : Fin L ↦ m₀) :=
    ⟨measurable_snd, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  convert (hsnd_tail.comp hdecomp).comp hsnd_prod using 1
  ext p j; simp [MeasurableEquiv.piFinSuccAbove, Fin.tail]

/-- For the four-contraction circle star network (`α = 1`, `φ = -circleSin`, single-leaf variance
`σ^2 = 1 / 2`) at `t = 0` and `s = -1 / 4`, for every pair of correction sequences `c₁ L = O(L⁻¹)`
and `c₂ L = O(L^(-1/2))`, the fluctuation CDF satisfies `Prob(ξ^0 ≤ -1/4) ≤ 2 * exp(-L / 50)` for
all `L ≥ 1`, whereas `F_unscaled(-1/4 - c₁ L) - c₂ L → F_unscaled(-1/4) > 0`, so `Prob(ξ^0 ≤ -1/4)`
eventually falls strictly below the unscaled Gaussian interval (`thm:star_ACS`,
`arXiv:2408.11178v2`, line 1623 vs. line 1691). -/
theorem errata_item6_unscaled_variance_gaussian_counterexample :
    (∫ y : UnitAddCircle, (-circleSin y) ^ 2 ∂AddCircle.haarAddCircle -
        (∫ y : UnitAddCircle, (-circleSin y) ∂AddCircle.haarAddCircle) ^ 2 = 1 / 2) ∧
      (∀ L : ℕ, 1 ≤ L →
        (errataStarProbMeasure L).real {p | errataStarFluctuation L 1 0 p.1 p.2 ≤ -1 / 4} ≤
          2 * Real.exp (-(L : ℝ) / 50)) ∧
      ∀ c₁ c₂ : ℕ → ℝ,
        (c₁ =O[atTop] fun L : ℕ ↦ (L : ℝ)⁻¹) →
        (c₂ =O[atTop] fun L : ℕ ↦ (L : ℝ) ^ (-(1 / 2 : ℝ))) →
        ∀ᶠ L : ℕ in atTop,
          (errataStarProbMeasure L).real {p | errataStarFluctuation L 1 0 p.1 p.2 ≤ -1 / 4} <
            cdf (gaussianReal 0 ⟨1 / 2, by norm_num⟩) (-1 / 4 - c₁ L) - c₂ L ∧
          (errataStarProbMeasure L).real {p | errataStarFluctuation L 1 0 p.1 p.2 ≤ -1 / 4} ∉
            Set.Icc
              (cdf (gaussianReal 0 ⟨1 / 2, by norm_num⟩) (-1 / 4 - c₁ L) - c₂ L)
              (cdf (gaussianReal 0 ⟨1 / 2, by norm_num⟩) (-1 / 4 + c₁ L) + c₂ L) := by
  have hvar : ∫ y : UnitAddCircle, (-circleSin y) ^ 2 ∂AddCircle.haarAddCircle -
      (∫ y : UnitAddCircle, (-circleSin y) ∂AddCircle.haarAddCircle) ^ 2 = 1 / 2 := by
    simp only [neg_sq, integral_circleSin_sq, integral_neg, integral_circleSin_haarAddCircle,
      neg_zero]
    norm_num
  have hprob : ∀ L : ℕ, 1 ≤ L →
      (errataStarProbMeasure L).real {p | errataStarFluctuation L 1 0 p.1 p.2 ≤ -1 / 4} ≤
        2 * Real.exp (-(L : ℝ) / 50) := fun L hL ↦ by
    have hwin := star_singleMode_window_measureReal_le (μ := errataStarProbMeasure L) hL
      (ωof := Prod.fst) (sym := fun u : ℕ → Fin (L + 1) → Fin 4 ↦ u 0 0)
      (θ := fun u s ↦ u (s + 1)) (α := 1) (δs := 0) (εb := 1 / 5) (ε := 1 / 5)
      zero_lt_one (by norm_num)
      (x := fun p t ↦ errataStarOrbit L 1 t p.1 p.2) (xs := fun p _ ↦ p.2) 0 1
      (fun p t ht j ↦ by
        have ht0 : t = 0 := by simpa using ht
        subst ht0; simp [errataStarOrbit_def, networkOrbit_zero])
      (fun _ _ ↦ measurePreserving_errataStarLeaf L) (by norm_num)
    have hsub : {p : (ℕ → Fin (L + 1) → Fin 4) × (Fin (L + 1) → UnitAddCircle) |
        errataStarFluctuation L 1 0 p.1 p.2 ≤ -1 / 4} ⊆
        {p | ∃ t ∈ Finset.Ico 0 (0 + 1),
          1 / 5 < |starFluctuation L AddCircle.haarAddCircle
            (fun u : ℕ → Fin (L + 1) → Fin 4 ↦ exampleCoupling (u 0 0)) 1
            ((fun u s ↦ u (s + 1))^[t] p.1) (errataStarOrbit L 1 t p.1 p.2)|} := fun p hp ↦ by
      refine ⟨0, by simp, ?_⟩
      rw [← errataStarFluctuation_def]
      have hp' : (1 / 4 : ℝ) ≤ -errataStarFluctuation L 1 0 p.1 p.2 :=
        by linarith [Set.mem_ofPred.mp hp]
      exact (by norm_num : (1 / 5 : ℝ) < 1 / 4).trans_le (hp'.trans (neg_le_abs _))
    have hexp_eq : 2 * (1 : ℕ) * Real.exp (-(L : ℝ) * 2⁻¹ * (1 / 5 : ℝ) ^ 2) =
        2 * Real.exp (-(L : ℝ) / 50) := by
      push_cast; rw [mul_one]; congr 1; congr 1; ring
    exact (measureReal_mono hsub).trans (hwin.trans_eq hexp_eq)
  refine ⟨hvar, hprob, fun c₁ c₂ hc₁O hc₂O ↦ ?_⟩
  have hc₁_lim : Tendsto c₁ atTop (𝓝 0) :=
    hc₁O.trans_tendsto (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hc₂_lim : Tendsto c₂ atTop (𝓝 0) :=
    hc₂O.trans_tendsto
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
  let v₀ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hv₀ : v₀ ≠ 0 := fun h ↦ (by norm_num : (1 / 2 : ℝ) ≠ 0) (congrArg Subtype.val h)
  have hcdf_pos : 0 < cdf (gaussianReal 0 v₀) (-1 / 4) :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 hv₀ (-1 / 4)
  have hcdf_cont : ContinuousAt (cdf (gaussianReal 0 v₀)) (-1 / 4) :=
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 hv₀ (-1 / 4)).continuousAt
  have hrhs_lim : Tendsto (fun L : ℕ ↦ cdf (gaussianReal 0 v₀) (-1 / 4 - c₁ L) - c₂ L) atTop
      (𝓝 (cdf (gaussianReal 0 v₀) (-1 / 4))) := by
    have harg : Tendsto (fun L : ℕ ↦ -1 / 4 - c₁ L) atTop (𝓝 (-1 / 4)) := by
      simpa using tendsto_const_nhds.sub hc₁_lim
    simpa using (hcdf_cont.tendsto.comp harg).sub hc₂_lim
  have hlhs_lim : Tendsto (fun L : ℕ ↦ 2 * Real.exp (-(L : ℝ) / 50)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun L : ℕ ↦ -(L : ℝ) / 50) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 50⁻¹)
          tendsto_natCast_atTop_atTop)).congr fun L ↦ by dsimp; ring
    simpa using (Real.tendsto_exp_atBot.comp hexp).const_mul 2
  filter_upwards [eventually_ge_atTop 1,
    hlhs_lim.eventually (Iio_mem_nhds (half_pos hcdf_pos)),
    hrhs_lim.eventually (Ioi_mem_nhds (half_lt_self hcdf_pos))] with L hL1 hlhs hrhs
  have hlt : (errataStarProbMeasure L).real {p | errataStarFluctuation L 1 0 p.1 p.2 ≤ -1 / 4} <
      cdf (gaussianReal 0 v₀) (-1 / 4 - c₁ L) - c₂ L :=
    (hprob L hL1).trans_lt (hlhs.trans hrhs)
  exact ⟨hlt, fun hmem ↦ hlt.not_ge hmem.1⟩

end Papers.arxiv_2408_11178
