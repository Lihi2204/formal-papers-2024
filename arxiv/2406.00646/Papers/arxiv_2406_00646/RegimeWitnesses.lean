module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Bailie, Henk A. Dijkstra, Bernd
   Krauskopf, "A detailed analysis of the origin of deep-decoupling oscillations",
   arXiv:2406.00646, https://arxiv.org/abs/2406.00646. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00646.ErrataWitnesses

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Bifurcation Loci, Regime Confinement, and Large-`ε` Disappearance of Oscillations

This module formalizes the remaining bifurcation and regime results in Sections 5.3 and 7
(`arXiv:2406.00646v1`, Figs. 6 and 9) for the non-dimensional adjusted Welander model:

1. **Existence of Bogdanov–Takens (`BT`) and saddle-node (`S`) bifurcations (Section 5.3,
   Fig. 6(a))**: at the canonical mixing rates `κ₁ = 0.1`, `κ₂ = 1.0` and switching timescale
   `ε = 0.009`, there exists a parameter pair `(μ_BT, η_BT)` admitting a Bogdanov–Takens
   equilibrium (`welanderTrace = 0` and `welanderDet = 0`, hence also a saddle-node bifurcation
   point `IsSaddleNodeBifurcationPoint`), `exists_bogdanovTakens_and_saddleNode_canonical`.
2. **Disappearance of Hopf and Bogdanov–Takens bifurcations for large switching timescale `ε`
   (Section 7, line 352)**: for `κ₁ = 0.1`, `κ₂ = 1.0`, and every `ε ≥ 0.148` (above the paper's
   critical value `ε* ≈ 0.147`), the determinant `welanderDet` is strictly negative at every
   equilibrium with `welanderTrace = 0`, so neither Hopf bifurcations
   (`no_hopfBifurcation_of_eps_ge`) nor Bogdanov–Takens points (`no_bogdanovTakens_of_eps_ge`)
   exist for any `(μ, η) ∈ ℝ²`.
3. **Global disappearance of periodic orbits for sufficiently large `ε` (Section 7)**: for
   `κ₁ = 0.1`, `κ₂ = 1.0`, `ε ≥ 1 / 2`, `μ ≥ 0`, and any `η ∈ ℝ`, `welanderTrace < 0` on the open
   convex half-plane `{z | -(5 / 4) < density z}` containing every periodic orbit, ruling out
   all non-constant periodic solutions (`no_periodicOrbit_of_eps_ge`).
4. **Regime confinement and suppression of deep-(de)coupling phases (Sections 5.3 & 7, Figs. 6(b)
   and 9(c)–(d))**: quantitative sufficient conditions on `(μ, η, ε)` confining any periodic orbit
   to `zoneS` (`IsRegimePS`, `isRegimePS_of_periodicOrbit_large_eps`) or preventing deep-coupling
   (`not_hasDeepCouplingPhase_of_mu_div_le_eta`) or deep-decoupling phases
   (`not_hasDeepDecouplingPhase_of_eta_le_neg_one`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `exists_bogdanovTakens_and_saddleNode_canonical`.
* `no_hopfBifurcation_of_eps_ge`, `no_bogdanovTakens_of_eps_ge`, `no_periodicOrbit_of_eps_ge`.
* `not_hasDeepCouplingPhase_of_mu_div_le_eta`, `not_hasDeepDecouplingPhase_of_eta_le_neg_one`,
  `isRegimePS_of_periodicOrbit_large_eps`.

## Source correspondence

* Sections 5.2 (`\label{sec:existence}`), 7 (`\label{sec:disapear_occ}`), and Figures 6 and 9 of
  `BDK_AMOC_ARVIX.tex`.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2406_00646

/-! ## 1. Bogdanov–Takens (`BT`) and Saddle-Node (`S`) Bifurcations (Section 5.3) -/

section BogdanovTakensExistence

private lemma tanh_half_log_div {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    Real.tanh (Real.log ((1 + t) / (1 - t)) / 2) = t := by
  have h1t_pos : 0 < 1 + t := by linarith
  have h1mt_pos : 0 < 1 - t := by linarith
  have hratio_pos : 0 < (1 + t) / (1 - t) := div_pos h1t_pos h1mt_pos
  set u : ℝ := Real.log ((1 + t) / (1 - t)) / 2
  have h2u : 2 * u = Real.log ((1 + t) / (1 - t)) := by dsimp [u]; ring
  have hexp2 : Real.exp (2 * u) = (1 + t) / (1 - t) := by
    rw [h2u]
    exact Real.exp_log hratio_pos
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hexp_sq : Real.exp u * Real.exp u = (1 + t) / (1 - t) := by
    rw [← Real.exp_add, ← two_mul]
    exact hexp2
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_iff (by positivity)]
  have hmul : (Real.exp u - (Real.exp u)⁻¹) * Real.exp u =
      (1 + t) / (1 - t) - 1 := by
    calc (Real.exp u - (Real.exp u)⁻¹) * Real.exp u
        = Real.exp u * Real.exp u - (Real.exp u)⁻¹ * Real.exp u := by ring
      _ = (1 + t) / (1 - t) - 1 := by rw [hexp_sq, inv_mul_cancel₀ hexp_pos.ne']
  have hmul2 : (Real.exp u + (Real.exp u)⁻¹) * Real.exp u =
      (1 + t) / (1 - t) + 1 := by
    calc (Real.exp u + (Real.exp u)⁻¹) * Real.exp u
        = Real.exp u * Real.exp u + (Real.exp u)⁻¹ * Real.exp u := by ring
      _ = (1 + t) / (1 - t) + 1 := by rw [hexp_sq, inv_mul_cancel₀ hexp_pos.ne']
  refine mul_right_cancel₀ hexp_pos.ne' ?_
  calc (Real.exp u - (Real.exp u)⁻¹) * Real.exp u
      = (1 + t) / (1 - t) - 1 := hmul
    _ = t * ((1 + t) / (1 - t) + 1) := by
        field_simp [h1mt_pos.ne']
        ring
    _ = t * (Real.exp u + (Real.exp u)⁻¹) * Real.exp u := by
        rw [← hmul2]
        ring

/-- **Existence of Bogdanov–Takens (`BT`) and saddle-node (`S`) bifurcations (Section 5.3,
Fig. 6(a))**: at the canonical mixing rates `κ₁ = 0.1`, `κ₂ = 1.0` and switching timescale
`ε = 0.009`, there exists a parameter pair `(μ_BT, η_BT)` at which `welanderField` admits a
Bogdanov–Takens equilibrium (`welanderTrace = 0` and `welanderDet = 0`), which is also a
saddle-node bifurcation point (`IsSaddleNodeBifurcationPoint`). -/
public theorem exists_bogdanovTakens_and_saddleNode_canonical :
    ∃ μ_BT η_BT : ℝ,
      IsBogdanovTakensPoint canonicalKappa1 canonicalKappa2 (9 / 1000) μ_BT η_BT ∧
      IsSaddleNodeBifurcationPoint canonicalKappa1 canonicalKappa2 (9 / 1000) μ_BT η_BT := by
  let P : ℝ → ℝ := fun t ↦ 400000 * (1 - t ^ 2) - (31 + 9 * t) ^ 3
  have hP_cont : Continuous P := by
    dsimp [P]
    fun_prop
  have hP0 : P 0 = 370209 := by dsimp [P]; norm_num
  have hP1 : P 1 = -64000 := by dsimp [P]; norm_num
  obtain ⟨t₀, ht₀_mem, ht₀_root⟩ :=
    intermediate_value_Ioo' (a := (0 : ℝ)) (b := (1 : ℝ)) (by norm_num)
      hP_cont.continuousOn (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Ioo (P 1) (P 0))
  have ht₀_poly : 400000 * (1 - t₀ ^ 2) = (31 + 9 * t₀) ^ 3 := by
    dsimp [P] at ht₀_root
    linarith
  let K₀ : ℝ := (11 + 9 * t₀) / 20
  let K'₀ : ℝ := 50 * (1 - t₀ ^ 2)
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; linarith [ht₀_mem.1]
  have h1K₀_pos : 0 < 1 + K₀ := by linarith
  have hK'₀_pos : 0 < K'₀ := by
    dsimp [K'₀]
    nlinarith [ht₀_mem.1, ht₀_mem.2]
  have hK'₀_cube : K'₀ = (1 + K₀) ^ 3 := by
    have h1K : 1 + K₀ = (31 + 9 * t₀) / 20 := by dsimp [K₀]; ring
    rw [h1K]
    dsimp [K'₀]
    linarith
  let ρ_BT : ℝ := -(1 + 2 * K₀) / K'₀
  let u₀ : ℝ := Real.log ((1 + t₀) / (1 - t₀)) / 2
  let η_BT : ℝ := ρ_BT - (9 / 1000) * u₀
  let μ_BT : ℝ := equilibriumMuOfDensity canonicalKappa1 canonicalKappa2 (9 / 1000) η_BT ρ_BT
  let z_BT : EuclideanSpace ℝ (Fin 2) :=
    equilibriumPointOfDensity canonicalKappa1 canonicalKappa2 (9 / 1000) η_BT ρ_BT
  have htanh_val : Real.tanh ((ρ_BT - η_BT) / (9 / 1000)) = t₀ := by
    have harg : (ρ_BT - η_BT) / (9 / 1000) = u₀ := by
      dsimp [η_BT]
      ring
    rw [harg]
    exact tanh_half_log_div (by linarith [ht₀_mem.1]) ht₀_mem.2
  have hK_eq : convExchange canonicalKappa1 canonicalKappa2 (9 / 1000) η_BT ρ_BT = K₀ := by
    rw [convExchange_def, canonicalKappa1_def, canonicalKappa2_def, htanh_val]
    dsimp [K₀]
    ring
  have hK'_eq : convExchangeDeriv1 canonicalKappa1 canonicalKappa2 (9 / 1000) η_BT ρ_BT = K'₀ := by
    rw [convExchangeDeriv1_def, canonicalKappa1_def, canonicalKappa2_def]
    dsimp [K'₀]
    rw [← htanh_val, Real.tanh_eq_sinh_div_cosh]
    have hc_pos : 0 < Real.cosh ((ρ_BT - η_BT) / (9 / 1000)) := Real.cosh_pos _
    have hsq := Real.cosh_sq_sub_sinh_sq ((ρ_BT - η_BT) / (9 / 1000))
    have h1 : 1 - (Real.sinh ((ρ_BT - η_BT) / (9 / 1000)) /
        Real.cosh ((ρ_BT - η_BT) / (9 / 1000))) ^ 2 =
        1 / Real.cosh ((ρ_BT - η_BT) / (9 / 1000)) ^ 2 := by
      field_simp [hc_pos.ne']
      linarith
    rw [h1]
    field_simp [hc_pos.ne']
    ring
  have heq_BT : IsWelanderEquilibrium canonicalKappa1 canonicalKappa2 (9 / 1000) μ_BT η_BT z_BT :=
    isWelanderEquilibrium_equilibriumPointOfDensity canonicalKappa1_pos
      canonicalKappa1_lt_canonicalKappa2.le (9 / 1000) η_BT ρ_BT
  have htr_BT : welanderTrace canonicalKappa1 canonicalKappa2 (9 / 1000) η_BT z_BT = 0 := by
    rw [welanderTrace_def]
    simp only [z_BT, equilibriumPointOfDensity_def, convExchange2D_def, density_def,
      vec2_apply_zero, vec2_apply_one, add_sub_cancel_right]
    rw [hK_eq, hK'_eq]
    dsimp [ρ_BT]
    field_simp [hK'₀_pos.ne']
    ring
  have hdet_BT : welanderDet canonicalKappa1 canonicalKappa2 (9 / 1000) η_BT z_BT = 0 := by
    rw [welanderDet_def]
    simp only [z_BT, equilibriumPointOfDensity_def, convExchange2D_def, density_def,
      vec2_apply_zero, vec2_apply_one, add_sub_cancel_right]
    rw [hK_eq, hK'_eq]
    have hbr : (1 + K₀) * (ρ_BT + 1 / (1 + K₀)) - K₀ * (1 / (1 + K₀)) =
        (1 + K₀) * ρ_BT + 1 / (1 + K₀) := by
      field_simp [h1K₀_pos.ne']
      ring
    rw [hbr]
    have hK'ρ : K'₀ * ρ_BT = -(1 + 2 * K₀) := by
      dsimp [ρ_BT]
      field_simp [hK'₀_pos.ne']
    calc K₀ * (1 + K₀) + K'₀ * ((1 + K₀) * ρ_BT + 1 / (1 + K₀))
        = K₀ * (1 + K₀) + (1 + K₀) * (K'₀ * ρ_BT) + K'₀ / (1 + K₀) := by ring
      _ = K₀ * (1 + K₀) + (1 + K₀) * (-(1 + 2 * K₀)) + (1 + K₀) ^ 3 / (1 + K₀) := by
          rw [hK'ρ, hK'₀_cube]
      _ = 0 := by
          field_simp [h1K₀_pos.ne']
          ring
  exact ⟨μ_BT, η_BT, ⟨z_BT, heq_BT, htr_BT, hdet_BT⟩, ⟨z_BT, heq_BT, hdet_BT⟩⟩

end BogdanovTakensExistence

/-! ## 2. Disappearance of Bifurcations and Periodic Orbits for Large `ε` (Section 7) -/

section LargeEpsilonDisappearance

private lemma welanderDet_neg_of_welanderTrace_eq_zero_of_eps_ge
    {eps μ η : ℝ} (heps : 148 / 1000 ≤ eps)
    {z : EuclideanSpace ℝ (Fin 2)}
    (heq : IsWelanderEquilibrium (1 / 10) 1 eps μ η z)
    (htr : welanderTrace (1 / 10) 1 eps η z = 0) :
    welanderDet (1 / 10) 1 eps η z < 0 := by
  have heps_pos : 0 < eps := by linarith
  have heq_iff := (isWelanderEquilibrium_iff (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (1 / 10 : ℝ) ≤ 1) eps μ η z).mp heq
  set ρ : ℝ := density z
  set K : ℝ := convExchange (1 / 10) 1 eps η ρ
  set K' : ℝ := convExchangeDeriv1 (1 / 10) 1 eps η ρ
  have hz0 : z 0 = 1 / (1 + K) := by
    have h := heq_iff.1
    rw [convExchange2D_def] at h
    exact h
  have hz1 : z 1 = ρ + 1 / (1 + K) := by
    have hρ : density z = ρ := rfl
    rw [density_def] at hρ
    linarith
  have hK_ge : (1 / 10 : ℝ) ≤ K :=
    convExchange_ge_left (by norm_num : (1 / 10 : ℝ) ≤ 1) eps η ρ
  have h1K_pos : 0 < 1 + K := by linarith
  have hK'ρ : K' * ρ = -(1 + 2 * K) := by
    rw [welanderTrace_def, convExchange2D_def] at htr
    linarith
  have hdet_eq : welanderDet (1 / 10) 1 eps η z = (K' - (1 + K) ^ 3) / (1 + K) := by
    rw [welanderDet_def, convExchange2D_def]
    change K * (1 + K) + K' * ((1 + K) * z 1 - K * z 0) = (K' - (1 + K) ^ 3) / (1 + K)
    rw [hz0, hz1]
    have hbr : (1 + K) * (ρ + 1 / (1 + K)) - K * (1 / (1 + K)) =
        (1 + K) * ρ + 1 / (1 + K) := by
      field_simp [h1K_pos.ne']
      ring
    rw [hbr]
    calc K * (1 + K) + K' * ((1 + K) * ρ + 1 / (1 + K))
        = K * (1 + K) + (1 + K) * (K' * ρ) + K' / (1 + K) := by ring
      _ = K * (1 + K) + (1 + K) * (-(1 + 2 * K)) + K' / (1 + K) := by rw [hK'ρ]
      _ = (K' - (1 + K) ^ 3) / (1 + K) := by
          field_simp [h1K_pos.ne']
          ring
  rw [hdet_eq, div_neg_iff]
  refine Or.inr ⟨?_, h1K_pos⟩
  let t : ℝ := Real.tanh ((ρ - η) / eps)
  have ht_lt_one : t < 1 := Real.tanh_lt_one ((ρ - η) / eps)
  have ht_gt_neg_one : -1 < t := Real.neg_one_lt_tanh ((ρ - η) / eps)
  have h1K_t : 1 + K = (31 + 9 * t) / 20 := by
    dsimp [K]
    rw [convExchange_def]
    dsimp [t]
    ring
  have hK'_t : K' = 9 * (1 - t ^ 2) / (20 * eps) := by
    dsimp [K', t]
    rw [convExchangeDeriv1_def, Real.tanh_eq_sinh_div_cosh]
    have hc_pos : 0 < Real.cosh ((ρ - η) / eps) := Real.cosh_pos _
    have hsq := Real.cosh_sq_sub_sinh_sq ((ρ - η) / eps)
    have h1 : 1 - (Real.sinh ((ρ - η) / eps) / Real.cosh ((ρ - η) / eps)) ^ 2 =
        1 / Real.cosh ((ρ - η) / eps) ^ 2 := by
      field_simp [hc_pos.ne']
      linarith
    rw [h1]
    field_simp [heps_pos.ne', hc_pos.ne']
    ring
  rw [sub_neg, h1K_t, hK'_t, div_pow, div_lt_div_iff₀ (by positivity) (by norm_num)]
  have hpoly : 900000 * (1 - t ^ 2) < 37 * (31 + 9 * t) ^ 3 := by
    let s : ℝ := t + 41 / 100
    have hs_gt : -(59 / 100 : ℝ) < s := by dsimp [s]; linarith
    have hs_sq : 0 ≤ s ^ 2 := sq_nonneg s
    have hcoeff1 : 0 < (4935003967 : ℝ) + 7090263900 * s := by linarith
    have hcoeff2 : 0 < (1145544210000 : ℝ) + 26973000000 * s := by linarith
    have hid : 1000000 * (37 * (31 + 9 * t) ^ 3 - 900000 * (1 - t ^ 2)) =
        4935003967 + 7090263900 * s + (1145544210000 + 26973000000 * s) * s ^ 2 := by
      dsimp [s]
      ring
    nlinarith
  have h31_pos : 0 < (31 + 9 * t) ^ 3 := by
    have : 0 < 31 + 9 * t := by linarith
    positivity
  have heps_mul : (37 / 250 : ℝ) * (31 + 9 * t) ^ 3 ≤ eps * (31 + 9 * t) ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) h31_pos.le
  linarith

/-- **Disappearance of Hopf bifurcations for `ε ≥ 0.148` (Section 7, line 352)**: for
`κ₁ = 0.1`, `κ₂ = 1.0`, and every switching timescale `ε ≥ 0.148` (exceeding the critical value
`ε* ≈ 0.147`), no Hopf bifurcation exists for any `(μ, η) ∈ ℝ²`. -/
public theorem no_hopfBifurcation_of_eps_ge
    {eps : ℝ} (heps : 148 / 1000 ≤ eps) (μ η : ℝ) :
    ¬ IsHopfBifurcationPoint (1 / 10) 1 eps μ η := by
  rintro ⟨z, heq, htr, hdet⟩
  linarith [welanderDet_neg_of_welanderTrace_eq_zero_of_eps_ge heps heq htr]

/-- **Disappearance of Bogdanov–Takens points for `ε ≥ 0.148` (Section 7, line 352)**: for
`κ₁ = 0.1`, `κ₂ = 1.0`, and every `ε ≥ 0.148`, no Bogdanov–Takens bifurcation point exists for any
`(μ, η) ∈ ℝ²`. -/
public theorem no_bogdanovTakens_of_eps_ge
    {eps : ℝ} (heps : 148 / 1000 ≤ eps) (μ η : ℝ) :
    ¬ IsBogdanovTakensPoint (1 / 10) 1 eps μ η := by
  rintro ⟨z, heq, htr, hdet⟩
  linarith [welanderDet_neg_of_welanderTrace_eq_zero_of_eps_ge heps heq htr]

/-- **Global disappearance of periodic orbits for sufficiently large `ε` (Section 7)**: for
`κ₁ = 0.1`, `κ₂ = 1.0`, every `ε ≥ 1 / 2`, every `μ ≥ 0`, and every `η ∈ ℝ`, `welanderTrace < 0` on
the open convex half-plane `{w | -(5 / 4) < density w}` containing every periodic orbit, so no
non-constant periodic solution exists. -/
public theorem no_periodicOrbit_of_eps_ge
    {eps μ : ℝ} (heps : 1 / 2 ≤ eps) (hμ : 0 ≤ μ) (η T : ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsPeriodicWelanderOrbit (1 / 10) 1 eps μ η T z := by
  intro horb
  have heps_pos : 0 < eps := by linarith
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {w | -(5 / 4 : ℝ) < density w}
  have hU_open : IsOpen U := isOpen_lt continuous_const contDiff_density.continuous
  have hU_conv : Convex ℝ U := by
    intro u hu v hv a b ha hb hab
    change -(5 / 4 : ℝ) < density (a • u + b • v)
    have hlin : density (a • u + b • v) = a * density u + b * density v := by
      simp [density_def]
      ring
    rw [hlin]
    have hu' : -(5 / 4 : ℝ) < density u := hu
    have hv' : -(5 / 4 : ℝ) < density v := hv
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith
    · have h1 : a * (-(5 / 4 : ℝ)) < a * density u := mul_lt_mul_of_pos_left hu' ha_pos
      have h2 : b * (-(5 / 4 : ℝ)) ≤ b * density v := mul_le_mul_of_nonneg_left hv'.le hb
      linarith [show a * (-(5 / 4 : ℝ)) + b * (-(5 / 4 : ℝ)) = -(5 / 4 : ℝ) by
        linear_combination -(5 / 4 : ℝ) * hab]
  have hdiv : ∀ w ∈ U, welanderTrace (1 / 10) 1 eps η w < 0 := by
    intro w hw
    rw [welanderTrace_def]
    set ρ : ℝ := density w
    have hK_ge : (1 / 10 : ℝ) ≤ convExchange2D (1 / 10) 1 eps η w := by
      rw [convExchange2D_def]
      exact convExchange_ge_left (by norm_num : (1 / 10 : ℝ) ≤ 1) eps η ρ
    have hK'_nn : 0 ≤ convExchangeDeriv1 (1 / 10) 1 eps η ρ :=
      (convExchangeDeriv1_pos (by norm_num : (1 / 10 : ℝ) < 1) heps_pos η ρ).le
    have hK'_le : convExchangeDeriv1 (1 / 10) 1 eps η ρ ≤ 9 / 10 := by
      rw [convExchangeDeriv1_def]
      have hcosh_ge : (1 : ℝ) ≤ Real.cosh ((ρ - η) / eps) ^ 2 := by
        nlinarith [Real.one_le_cosh ((ρ - η) / eps)]
      have hden_ge : (1 : ℝ) ≤ 2 * eps * Real.cosh ((ρ - η) / eps) ^ 2 := by
        nlinarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    rcases le_total 0 ρ with hρ_nonneg | hρ_neg
    · have hprod : 0 ≤ convExchangeDeriv1 (1 / 10) 1 eps η ρ * ρ :=
        mul_nonneg hK'_nn hρ_nonneg
      linarith
    · have hρ_gt : -(5 / 4 : ℝ) < ρ := hw
      have hprod : -(9 / 8 : ℝ) ≤ convExchangeDeriv1 (1 / 10) 1 eps η ρ * ρ := by
        nlinarith
      linarith
  have hzU : ∀ t : ℝ, z t ∈ U := by
    intro t
    have hb := periodic_bounds_of_welanderField (by norm_num : (0 : ℝ) < 1 / 10)
      (by norm_num : (1 / 10 : ℝ) ≤ 1) hμ horb.1 horb.2.1 horb.2.2.1 t
    change -(5 / 4 : ℝ) < density (z t)
    linarith [hb.2.2.2.2]
  exact not_periodicWelanderOrbit_of_div_neg_on_convex_open heps_pos.ne' hU_open hU_conv hdiv
    horb hzU

end LargeEpsilonDisappearance

/-! ## 3. Regime Confinement and Suppression of Deep-(De)Coupling Phases (Sections 5.3 & 7) -/

section RegimeConfinement

/-- **Suppression of the deep-coupling phase for high density threshold `η` (Sections 5.3 & 7,
Figs. 6(b) & 9(c))**: whenever `0 < κ₁`, `κ₁ < κ₂`, `0 < eps`, `0 ≤ μ`, and `μ / κ₁ ≤ η`, every
periodic solution `z` satisfies `density (z t) ≤ μ / κ₁ ≤ η < upperCurvatureRho`, so `z` never
enters `zoneR2` (`¬ HasDeepCouplingPhase`) and cannot be a Welander oscillation (`W`) or a `P₂`
oscillation. -/
public theorem not_hasDeepCouplingPhase_of_mu_div_le_eta
    {κ₁ κ₂ eps μ η T : ℝ} (hκ₁ : 0 < κ₁) (hκ : κ₁ < κ₂) (heps : 0 < eps)
    (hμ : 0 ≤ μ) (hη : μ / κ₁ ≤ η)
    {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (horb : IsPeriodicWelanderOrbit κ₁ κ₂ eps μ η T z) :
    ¬ HasDeepCouplingPhase κ₁ κ₂ eps η z ∧
    ¬ IsWelanderOscillation κ₁ κ₂ eps η z ∧
    ¬ IsRegimeP2 κ₁ κ₂ eps η z := by
  have hnoR2 : ¬ HasDeepCouplingPhase κ₁ κ₂ eps η z := by
    rintro ⟨t, ht⟩
    rw [mem_zoneR2_iff_density_gt hκ heps] at ht
    have hb := periodic_bounds_of_welanderField hκ₁ hκ.le hμ horb.1 horb.2.1 horb.2.2.1 t
    have hρ_le : density (z t) ≤ μ / κ₁ := by
      rw [density_def]
      linarith [hb.1, hb.2.2.2.1]
    linarith [eta_lt_upperCurvatureRho κ₁ κ₂ heps η]
  exact ⟨hnoR2, fun hW ↦ hnoR2 hW.2, fun hP2 ↦ hnoR2 hP2.2⟩

/-- **Suppression of the deep-decoupling phase for low density threshold `η ≤ -1` (Section 5.3)**:
whenever `0 < κ₁`, `κ₁ < κ₂`, `0 < eps`, `0 ≤ μ`, and `η ≤ -1`, every periodic solution `z`
satisfies `lowerCurvatureRho < η ≤ -1 ≤ density (z t)`, so `z` never enters `zoneR1`
(`¬ HasDeepDecouplingPhase`) and cannot be a Welander oscillation (`W`) or a `P₁` oscillation. -/
public theorem not_hasDeepDecouplingPhase_of_eta_le_neg_one
    {κ₁ κ₂ eps μ η T : ℝ} (hκ₁ : 0 < κ₁) (hκ : κ₁ < κ₂) (heps : 0 < eps)
    (hμ : 0 ≤ μ) (hη : η ≤ -1)
    {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (horb : IsPeriodicWelanderOrbit κ₁ κ₂ eps μ η T z) :
    ¬ HasDeepDecouplingPhase κ₁ κ₂ eps η z ∧
    ¬ IsWelanderOscillation κ₁ κ₂ eps η z ∧
    ¬ IsRegimeP1 κ₁ κ₂ eps η z := by
  have hnoR1 : ¬ HasDeepDecouplingPhase κ₁ κ₂ eps η z := by
    rintro ⟨t, ht⟩
    rw [mem_zoneR1_iff_density_lt hκ heps] at ht
    have hb := periodic_bounds_of_welanderField hκ₁ hκ.le hμ horb.1 horb.2.1 horb.2.2.1 t
    linarith [lowerCurvatureRho_lt_eta κ₁ κ₂ heps η, hb.2.2.2.2]
  exact ⟨hnoR1, fun hW ↦ hnoR1 hW.1, fun hP1 ↦ hnoR1 hP1.1⟩

private lemma cosh_one_and_three_bounds :
    (3 / 2 : ℝ) ≤ Real.cosh 1 ∧ Real.cosh 3 ≤ 12 := by
  have hexp1_lo : (271 / 100 : ℝ) ≤ Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have hexp1_hi : Real.exp 1 ≤ 272 / 100 := by
    have h := Real.exp_one_lt_d9
    linarith
  have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_neg1_lo : (36 / 100 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) hexp1_pos]
    linarith
  have hexp_neg1_hi : Real.exp (-1) ≤ 40 / 100 := by
    rw [Real.exp_neg, inv_le_comm₀ hexp1_pos (by norm_num)]
    linarith
  have hcosh1_lo : (3 / 2 : ℝ) ≤ Real.cosh 1 := by
    rw [Real.cosh_eq]
    linarith
  have hcosh1_hi : Real.cosh 1 ≤ 8 / 5 := by
    rw [Real.cosh_eq]
    linarith
  have hcosh3_hi : Real.cosh 3 ≤ 12 := by
    have h3 : (3 : ℝ) = 1 + 2 := by ring
    have h2 : (2 : ℝ) = 2 * 1 := by ring
    have hcosh2 : Real.cosh 2 = 2 * Real.cosh 1 ^ 2 - 1 := by
      rw [h2]
      linarith [Real.cosh_two_mul 1, Real.cosh_sq_sub_sinh_sq 1]
    have hsinh2 : Real.sinh 2 = 2 * Real.sinh 1 * Real.cosh 1 := by
      rw [h2]
      simpa using Real.sinh_two_mul 1
    have hcosh3_eq : Real.cosh 3 = Real.cosh 1 * Real.cosh 2 + Real.sinh 1 * Real.sinh 2 := by
      rw [h3]
      exact Real.cosh_add 1 2
    have hsinh_sq : Real.sinh 1 ^ 2 = Real.cosh 1 ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq 1]
    have hexpand : Real.cosh 3 = 4 * Real.cosh 1 ^ 3 - 3 * Real.cosh 1 := by
      rw [hcosh3_eq, hcosh2, hsinh2]
      calc Real.cosh 1 * (2 * Real.cosh 1 ^ 2 - 1) +
            Real.sinh 1 * (2 * Real.sinh 1 * Real.cosh 1)
          = 2 * Real.cosh 1 ^ 3 - Real.cosh 1 + 2 * Real.sinh 1 ^ 2 * Real.cosh 1 := by ring
        _ = 2 * Real.cosh 1 ^ 3 - Real.cosh 1 + 2 * (Real.cosh 1 ^ 2 - 1) * Real.cosh 1 := by
            rw [hsinh_sq]
        _ = 4 * Real.cosh 1 ^ 3 - 3 * Real.cosh 1 := by ring
    rw [hexpand]
    nlinarith [Real.cosh_pos 1]
  exact ⟨hcosh1_lo, hcosh3_hi⟩

private lemma curvatureRootFun_pos_at_half_eps
    {κ₁ κ₂ eps η r : ℝ} (heps : 0 < eps) (hr : |r - η| = eps / 2) :
    0 < curvatureRootFun κ₁ κ₂ eps η r := by
  obtain ⟨hcosh1_lo, hcosh3_hi⟩ := cosh_one_and_three_bounds
  rw [curvatureRootFun_def]
  have hcosh1_eq : Real.cosh (2 * (r - η) / eps) = Real.cosh 1 := by
    rcases abs_cases (r - η) with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · have h1 : 2 * (r - η) / eps = 1 := by
        rw [div_eq_iff heps.ne']
        linarith
      rw [h1]
    · have h1 : 2 * (r - η) / eps = -1 := by
        rw [div_eq_iff heps.ne']
        linarith
      rw [h1, Real.cosh_neg]
  have hcosh3_eq : Real.cosh (6 * (r - η) / eps) = Real.cosh 3 := by
    rcases abs_cases (r - η) with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · have h1 : 6 * (r - η) / eps = 3 := by
        rw [div_eq_iff heps.ne']
        linarith
      rw [h1]
    · have h1 : 6 * (r - η) / eps = -3 := by
        rw [div_eq_iff heps.ne']
        linarith
      rw [h1, Real.cosh_neg]
  rw [hcosh1_eq, hcosh3_eq]
  have h1 : 0 ≤ 8 * (κ₁ - κ₂) ^ 2 * Real.cosh 1 := by positivity
  have h2 : 0 ≤ 4 * (κ₁ - κ₂) ^ 2 := by positivity
  have h3 : 9 * eps ^ 2 * (3 / 2 : ℝ) ≤ 9 * eps ^ 2 * Real.cosh 1 :=
    mul_le_mul_of_nonneg_left hcosh1_lo (by positivity)
  have h4 : eps ^ 2 * Real.cosh 3 ≤ eps ^ 2 * 12 :=
    mul_le_mul_of_nonneg_left hcosh3_hi (sq_nonneg eps)
  nlinarith [sq_pos_of_ne_zero heps.ne']

private lemma continuous_curvatureRootFun_local (κ₁ κ₂ eps η : ℝ) :
    Continuous (curvatureRootFun κ₁ κ₂ eps η) := by
  have heq : curvatureRootFun κ₁ κ₂ eps η = fun r ↦
      8 * eps ^ 2 - 4 * (κ₁ - κ₂) ^ 2 +
        (9 * eps ^ 2 + 8 * (κ₁ - κ₂) ^ 2) * Real.cosh (2 * (r - η) / eps) -
        eps ^ 2 * Real.cosh (6 * (r - η) / eps) :=
    funext (curvatureRootFun_def κ₁ κ₂ eps η)
  rw [heq]
  fun_prop

private lemma lowerCurvatureRho_lt_sub_half_eps
    {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps) (η : ℝ) :
    lowerCurvatureRho κ₁ κ₂ eps η < η - eps / 2 := by
  by_contra hge
  push Not at hge
  have hpos_half := curvatureRootFun_pos_at_half_eps (κ₁ := κ₁) (κ₂ := κ₂) heps (by
    have hsub : η - eps / 2 - η = -(eps / 2) := by ring
    rw [hsub, abs_neg, abs_of_pos (half_pos heps)])
  have hne_root : η - eps / 2 ≠ lowerCurvatureRho κ₁ κ₂ eps η := by
    intro heq
    have hzero := (curvatureRootFun_eq_zero_iff κ₁ κ₂ eps η
      (lowerCurvatureRho κ₁ κ₂ eps η) heps.ne').mpr (Or.inl rfl)
    rw [← heq] at hzero
    linarith
  have hlt_root : η - eps / 2 < lowerCurvatureRho κ₁ κ₂ eps η :=
    lt_of_le_of_ne hge hne_root
  have hlt_g := graphCurvature_lt_at_lowerCurvatureRho hκ heps hne_root
  have hanti : StrictAntiOn (graphCurvature κ₁ κ₂ eps η)
      (Set.Icc (η - eps / 2) (lowerCurvatureRho κ₁ κ₂ eps η)) := by
    refine strictAntiOn_of_deriv_neg
      (convex_Icc (η - eps / 2) (lowerCurvatureRho κ₁ κ₂ eps η))
      (continuous_iff_continuousAt.mpr fun r ↦
        (hasDerivAt_graphCurvature κ₁ κ₂ eps η r
          heps.ne').differentiableAt.continuousAt).continuousOn
      fun r hr ↦ ?_
    rw [interior_Icc, Set.mem_Ioo] at hr
    rw [deriv_graphCurvature κ₁ κ₂ eps η r heps.ne']
    have hpre : (κ₁ - κ₂) / (16 * eps ^ 5 * Real.cosh ((r - η) / eps) ^ 8 *
        (1 + convExchangeDeriv1 κ₁ κ₂ eps η r ^ 2) ^ (5 / 2 : ℝ)) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr hκ) (by positivity)
    have hroot_r : 0 < curvatureRootFun κ₁ κ₂ eps η r := by
      by_contra hle_r
      push Not at hle_r
      rcases eq_or_lt_of_le hle_r with heq0 | hneg_r
      · rcases (curvatureRootFun_eq_zero_iff κ₁ κ₂ eps η r heps.ne').mp heq0 with rfl | rfl
        · exact (lt_irrefl _ hr.2).elim
        · linarith [lowerCurvatureRho_lt_upperCurvatureRho κ₁ κ₂ heps η, hr.2]
      · obtain ⟨ρ₀, hρ₀_mem, hρ₀_root⟩ :=
          intermediate_value_Ioo' (a := η - eps / 2) (b := r) hr.1.le
            (continuous_curvatureRootFun_local κ₁ κ₂ eps η).continuousOn
            (⟨hneg_r, hpos_half⟩ : (0 : ℝ) ∈ Set.Ioo (curvatureRootFun κ₁ κ₂ eps η r)
              (curvatureRootFun κ₁ κ₂ eps η (η - eps / 2)))
        rcases (curvatureRootFun_eq_zero_iff κ₁ κ₂ eps η ρ₀ heps.ne').mp hρ₀_root with rfl | rfl
        · linarith [hρ₀_mem.2, hr.2]
        · linarith [lowerCurvatureRho_lt_upperCurvatureRho κ₁ κ₂ heps η, hρ₀_mem.2, hr.2]
    exact mul_neg_of_neg_of_pos hpre hroot_r
  have hcontra := hanti ⟨le_rfl, hlt_root.le⟩ ⟨hlt_root.le, le_rfl⟩ hlt_root
  linarith

private lemma add_half_eps_lt_upperCurvatureRho
    {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps) (η : ℝ) :
    η + eps / 2 < upperCurvatureRho κ₁ κ₂ eps η := by
  by_contra hle
  push Not at hle
  have hpos_half := curvatureRootFun_pos_at_half_eps (κ₁ := κ₁) (κ₂ := κ₂) heps (by
    have hsub : η + eps / 2 - η = eps / 2 := by ring
    rw [hsub, abs_of_pos (half_pos heps)])
  have hne_root : η + eps / 2 ≠ upperCurvatureRho κ₁ κ₂ eps η := by
    intro heq
    have hzero := (curvatureRootFun_eq_zero_iff κ₁ κ₂ eps η
      (upperCurvatureRho κ₁ κ₂ eps η) heps.ne').mpr (Or.inr rfl)
    rw [← heq] at hzero
    linarith
  have hgt_root : upperCurvatureRho κ₁ κ₂ eps η < η + eps / 2 :=
    lt_of_le_of_ne hle hne_root.symm
  have hlt_g := at_upperCurvatureRho_lt_graphCurvature hκ heps hne_root
  have hanti : StrictAntiOn (graphCurvature κ₁ κ₂ eps η)
      (Set.Icc (upperCurvatureRho κ₁ κ₂ eps η) (η + eps / 2)) := by
    refine strictAntiOn_of_deriv_neg
      (convex_Icc (upperCurvatureRho κ₁ κ₂ eps η) (η + eps / 2))
      (continuous_iff_continuousAt.mpr fun r ↦
        (hasDerivAt_graphCurvature κ₁ κ₂ eps η r
          heps.ne').differentiableAt.continuousAt).continuousOn
      fun r hr ↦ ?_
    rw [interior_Icc, Set.mem_Ioo] at hr
    rw [deriv_graphCurvature κ₁ κ₂ eps η r heps.ne']
    have hpre : (κ₁ - κ₂) / (16 * eps ^ 5 * Real.cosh ((r - η) / eps) ^ 8 *
        (1 + convExchangeDeriv1 κ₁ κ₂ eps η r ^ 2) ^ (5 / 2 : ℝ)) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr hκ) (by positivity)
    have hroot_r : 0 < curvatureRootFun κ₁ κ₂ eps η r := by
      by_contra hle_r
      push Not at hle_r
      rcases eq_or_lt_of_le hle_r with heq0 | hneg_r
      · rcases (curvatureRootFun_eq_zero_iff κ₁ κ₂ eps η r heps.ne').mp heq0 with rfl | rfl
        · linarith [lowerCurvatureRho_lt_upperCurvatureRho κ₁ κ₂ heps η, hr.1]
        · exact (lt_irrefl _ hr.1).elim
      · obtain ⟨ρ₀, hρ₀_mem, hρ₀_root⟩ :=
          intermediate_value_Ioo (a := r) (b := η + eps / 2) hr.2.le
            (continuous_curvatureRootFun_local κ₁ κ₂ eps η).continuousOn
            (⟨hneg_r, hpos_half⟩ : (0 : ℝ) ∈ Set.Ioo (curvatureRootFun κ₁ κ₂ eps η r)
              (curvatureRootFun κ₁ κ₂ eps η (η + eps / 2)))
        rcases (curvatureRootFun_eq_zero_iff κ₁ κ₂ eps η ρ₀ heps.ne').mp hρ₀_root with rfl | rfl
        · linarith [lowerCurvatureRho_lt_upperCurvatureRho κ₁ κ₂ heps η, hρ₀_mem.1, hr.1]
        · linarith [hρ₀_mem.1, hr.1]
    exact mul_neg_of_neg_of_pos hpre hroot_r
  have hcontra := hanti ⟨le_rfl, hgt_root.le⟩ ⟨hgt_root.le, le_rfl⟩ hgt_root
  linarith

/-- **Confinement to the switching zone (`IsRegimePS`) for large switching timescale `ε` (Section 7,
Fig. 9(d))**: when `0 < κ₁`, `κ₁ < κ₂`, `0 < eps`, `0 ≤ μ`, `η - eps / 2 ≤ -1`, and
`μ / κ₁ ≤ η + eps / 2`, the switching zone `zoneS` contains the entire absorbing interval
`[-1, μ / κ₁]` of density values, so every periodic orbit `z` is strictly confined to `zoneS`
(`IsRegimePS`), ruling out `IsRegimeP1`, `IsRegimeP2`, and `IsWelanderOscillation`. -/
public theorem isRegimePS_of_periodicOrbit_large_eps
    {κ₁ κ₂ eps μ η T : ℝ} (hκ₁ : 0 < κ₁) (hκ : κ₁ < κ₂) (heps : 0 < eps)
    (hμ : 0 ≤ μ) (hlow : η - eps / 2 ≤ -1) (hhigh : μ / κ₁ ≤ η + eps / 2)
    {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (horb : IsPeriodicWelanderOrbit κ₁ κ₂ eps μ η T z) :
    IsRegimePS κ₁ κ₂ eps η z ∧
    ¬ IsRegimeP1 κ₁ κ₂ eps η z ∧
    ¬ IsRegimeP2 κ₁ κ₂ eps η z ∧
    ¬ IsWelanderOscillation κ₁ κ₂ eps η z := by
  have hρ_lo : lowerCurvatureRho κ₁ κ₂ eps η < η - eps / 2 :=
    lowerCurvatureRho_lt_sub_half_eps hκ heps η
  have hρ_hi : η + eps / 2 < upperCurvatureRho κ₁ κ₂ eps η :=
    add_half_eps_lt_upperCurvatureRho hκ heps η
  have hPS : IsRegimePS κ₁ κ₂ eps η z := by
    intro t
    rw [mem_zoneS_iff_density_mem_Ioo hκ heps, Set.mem_Ioo]
    have hb := periodic_bounds_of_welanderField hκ₁ hκ.le hμ horb.1 horb.2.1 horb.2.2.1 t
    have hρ_le : density (z t) ≤ μ / κ₁ := by
      rw [density_def]
      linarith [hb.1, hb.2.2.2.1]
    exact ⟨by linarith [hb.2.2.2.2], by linarith⟩
  have hcl := isRegimeClosurePS_of_isRegimePS hκ heps hPS
  exact ⟨hPS, fun hP1 ↦ hcl.1 hP1.1, fun hP2 ↦ hcl.2 hP2.2, fun hW ↦ hcl.1 hW.1⟩

end RegimeConfinement

end Papers.arxiv_2406_00646
