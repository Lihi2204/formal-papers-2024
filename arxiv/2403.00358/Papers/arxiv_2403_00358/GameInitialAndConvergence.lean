module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00358.GameConvergenceSemilimits
public import Papers.arxiv_2403_00358.EvolutionUniqueness
public import Papers.arxiv_2403_00358.SignedDistData

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Initial-Time Game Semilimits, Uniform Convergence, and Existence of Evolutions

Initial-time half-relaxed limit identities (`lem:inigame`), viscosity sub- and supersolution
convergence of the game value functions (`prop:gconv_gene`, `prop:gconv_cor`), locally uniform
convergence `u^ε → u` when `f = 0`, global existence of open and closed obstacle MCF evolutions
(`def:evolution`, Remark 2.3), and game-to-evolution sign-transfer principles (`arXiv:2403.00358`).

## Main declarations

* `barU_of_lt_zero`, `underU_of_lt_zero`: `barU` and `underU` equal `u0` on `ℝ^d × (-∞, 0)`.
* `barU_zero_eq`, `underU_zero_eq`, `barU_zero_le`, `le_underU_zero`, `u0_le_barU_zero`,
  `underU_zero_le_u0`: exact formulas `barU x 0 = max (ψMinus x) (u0 x)` and
  `underU x 0 = min (ψPlus x) (u0 x)` at `t = 0`.
* `lem_inigame`: `barU x 0 = underU x 0 = u0 x` (and envelope agreement) under `ψMinus ≤ u0 ≤ ψPlus`
  (Proposition A.11).
* `lem_inigame_counterexample_without_compat`: genuine `ℝ²` counterexample when
  `ψMinus ≤ u0 ≤ ψPlus` is omitted.
* `prop_gconv_gene`, `prop_gconv_cor`: Propositions A.3 and 1.1.
* `barU_eq_underU_of_plateau`, `gameValue_tendstoUniformlyOn`, `gameValue_tendsto_pt`: coincidence
  `barU = underU ∈ K_a`, viscosity solution property, and locally uniform convergence as `ε → 0⁺`.
* `canonicalUpperObs`, `exists_open_and_closed_evolution`: canonical upper-obstacle function and
  existence of open and closed evolutions for bounded open `D0` with `OMinus ⊆ D0 ⊆ OPlus`.
* `isOpenEvolution_barU_pos`, `isClosedEvolution_barU_nonneg`,
  `mem_openEvolution_of_eventually_gameValue_ge`, `mem_openEvolution_of_seq_gameValue_ge`,
  `notMem_closedEvolution_of_eventually_gameValue_le`,
  `notMem_closedEvolution_of_seq_gameValue_le`: game-value sign transfer to `D_t` and `E_t`.

## Source correspondence

* `0_main.tex`:
  - `257–260`: `prop_gconv_cor`.
  - `381–397` (`\label{def:evolution}` and Remark 2.3): `exists_open_and_closed_evolution`.
  - `1779–1782`: `prop_gconv_gene`.
  - `2120–2196`: `lem_inigame`.

## Formalization notes

* Proposition A.11 (`\label{lem:inigame}`, `0_main.tex:2120–2123`) states
  `ū(x, 0) = u̲(x, 0) = u₀(x)` assuming only continuity of `u₀`, while its proof explicitly uses
  `Ψ₊(x) ≥ u₀(x)` at line 2178 (and `Ψ₋(x) ≤ u₀(x)` symmetrically). Without `Ψ₋ ≤ u₀ ≤ Ψ₊`, one
  has `ū(x, 0) = max(Ψ₋(x), u₀(x))` and `u̲(x, 0) = min(Ψ₊(x), u₀(x))` (`barU_zero_eq`,
  `underU_zero_eq`, `lem_inigame_counterexample_without_compat`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Bornology Filter Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Sequential Half-Relaxed Limit Helpers and Negative-Time Values -/

private lemma le_upperHalfRelaxedLimit_of_seq {X : Type*} [TopologicalSpace X]
    {v : ℝ → X → ℝ} (hv : IsLocallyBoundedAlong (𝓝[>] (0 : ℝ)) univ v) {q₀ : X} {c : ℝ}
    {εSeq : ℕ → ℝ} {qSeq : ℕ → X} (hε : Tendsto εSeq atTop (𝓝[>] (0 : ℝ)))
    (hq : Tendsto qSeq atTop (𝓝 q₀)) (hle : ∀ n, c ≤ v (εSeq n) (qSeq n)) :
    c ≤ upperHalfRelaxedLimit (𝓝[>] (0 : ℝ)) v q₀ := by
  by_contra! hlt
  obtain ⟨n, hn⟩ := ((hε.prodMk hq).eventually
    (eventually_lt_of_upperHalfRelaxedLimit_lt hv (mem_univ q₀) hlt)).exists
  exact hn.not_ge (hle n)

private lemma lowerHalfRelaxedLimit_le_of_seq {X : Type*} [TopologicalSpace X]
    {v : ℝ → X → ℝ} (hv : IsLocallyBoundedAlong (𝓝[>] (0 : ℝ)) univ v) {q₀ : X} {c : ℝ}
    {εSeq : ℕ → ℝ} {qSeq : ℕ → X} (hε : Tendsto εSeq atTop (𝓝[>] (0 : ℝ)))
    (hq : Tendsto qSeq atTop (𝓝 q₀)) (hle : ∀ n, v (εSeq n) (qSeq n) ≤ c) :
    lowerHalfRelaxedLimit (𝓝[>] (0 : ℝ)) v q₀ ≤ c := by
  by_contra! hgt
  obtain ⟨n, hn⟩ := ((hε.prodMk hq).eventually
    (eventually_gt_of_lt_lowerHalfRelaxedLimit hv (mem_univ q₀) hgt)).exists
  exact hn.not_ge (hle n)

private lemma inv_succ_tendsto_nhdsGT_zero :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun n ↦ mem_Ioi.mpr (by positivity)⟩
  simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private lemma continuous_locallyBoundedAlong_univ {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] {w : X → ℝ} (hw : Continuous w) :
    IsLocallyBoundedAlong (𝓝[>] (0 : ℝ)) univ (fun (_ : ℝ) ↦ w) := fun x _ ↦ by
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds x
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hw.continuousOn
  exact ⟨K, hK_nhds, univ, Filter.univ_mem, M, fun _ _ y hy ↦ by
    simpa only [Real.norm_eq_abs] using hM y hy⟩

/-- For strictly negative times `t < 0`, `barU` coincides with `u0`. -/
theorem barU_of_lt_zero {d : ℕ} (ν : ℝ) {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hψ : ∀ x, ψMinus x ≤ ψPlus x) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t < 0) :
    barU ν ψMinus ψPlus u0 f x t = u0 x := by
  rw [barU_def]
  have hw := hu0.comp (continuous_fst (Y := ℝ))
  have hv := gameValue_locallyBoundedAlong (f := f) ν hψm hψp hu0 hψ
  have hwc := continuous_locallyBoundedAlong_univ hw
  have hU : univ ×ˢ Iio (0 : ℝ) ∈ 𝓝 (x, t) := (isOpen_univ.prod isOpen_Iio).mem_nhds ⟨trivial, ht⟩
  have h1 := upperHalfRelaxedLimit_mono hv hwc (mem_univ (x, t))
    (Filter.mem_of_superset (Filter.prod_mem_prod Filter.univ_mem hU) fun p ⟨_, _, hs⟩ ↦
      (gameValue_nonpos_time ν ψMinus ψPlus u0 f p.2.1 (le_of_lt hs) p.1).le)
  have h2 := upperHalfRelaxedLimit_mono hwc hv (mem_univ (x, t))
    (Filter.mem_of_superset (Filter.prod_mem_prod Filter.univ_mem hU) fun p ⟨_, _, hs⟩ ↦
      (gameValue_nonpos_time ν ψMinus ψPlus u0 f p.2.1 (le_of_lt hs) p.1).ge)
  rw [upperHalfRelaxedLimit_const hw.continuousAt] at h1 h2
  exact le_antisymm h1 h2

/-- For strictly negative times `t < 0`, `underU` coincides with `u0`. -/
theorem underU_of_lt_zero {d : ℕ} (ν : ℝ) {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hψ : ∀ x, ψMinus x ≤ ψPlus x) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t < 0) :
    underU ν ψMinus ψPlus u0 f x t = u0 x := by
  rw [underU_def]
  have hw := hu0.comp (continuous_fst (Y := ℝ))
  have hv := gameValue_locallyBoundedAlong (f := f) ν hψm hψp hu0 hψ
  have hwc := continuous_locallyBoundedAlong_univ hw
  have hU : univ ×ˢ Iio (0 : ℝ) ∈ 𝓝 (x, t) := (isOpen_univ.prod isOpen_Iio).mem_nhds ⟨trivial, ht⟩
  have h1 := lowerHalfRelaxedLimit_mono hv hwc (mem_univ (x, t))
    (Filter.mem_of_superset (Filter.prod_mem_prod Filter.univ_mem hU) fun p ⟨_, _, hs⟩ ↦
      (gameValue_nonpos_time ν ψMinus ψPlus u0 f p.2.1 (le_of_lt hs) p.1).le)
  have h2 := lowerHalfRelaxedLimit_mono hwc hv (mem_univ (x, t))
    (Filter.mem_of_superset (Filter.prod_mem_prod Filter.univ_mem hU) fun p ⟨_, _, hs⟩ ↦
      (gameValue_nonpos_time ν ψMinus ψPlus u0 f p.2.1 (le_of_lt hs) p.1).ge)
  rw [lowerHalfRelaxedLimit_const hw.continuousAt] at h1 h2
  exact le_antisymm h1 h2

/-! ### Discrete Gronwall Ball-Confinement for Concentric / Reversed-Concentric Play -/

private def stepConfinementConst (d : ℕ) (ν : ℝ) : ℝ :=
  4 * ((d - 1 : ℕ) : ℝ) + 2 * ν ^ 2 + 1

private lemma one_le_stepConfinementConst (d : ℕ) (ν : ℝ) :
    1 ≤ stepConfinementConst d ν := by
  dsimp only [stepConfinementConst]
  linarith [sq_nonneg ν, show (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) by positivity]

private lemma sq_add_drift_le (A ν : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (A + |ν| * ε ^ 2) ^ 2 ≤ A ^ 2 * (1 + ε ^ 2) + 2 * ν ^ 2 * ε ^ 2 := by
  have h2 : 2 * A * |ν| ≤ A ^ 2 + ν ^ 2 := by nlinarith [sq_nonneg (A - |ν|), sq_abs ν]
  have h2ε : (2 * A * |ν|) * ε ^ 2 ≤ (A ^ 2 + ν ^ 2) * ε ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (sq_nonneg ε)
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hε4_le : ε ^ 4 ≤ ε ^ 2 := by
    calc ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
      _ ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left hε2 (sq_nonneg ε)
      _ = ε ^ 2 := mul_one _
  have hε4 : ν ^ 2 * ε ^ 4 ≤ ν ^ 2 * ε ^ 2 :=
    mul_le_mul_of_nonneg_left hε4_le (sq_nonneg ν)
  have hexp : (A + |ν| * ε ^ 2) ^ 2 = A ^ 2 + (2 * A * |ν|) * ε ^ 2 + ν ^ 2 * ε ^ 4 := by
    rw [← sq_abs ν]; ring
  linarith

private lemma paul_confinement_step {d : ℕ} (hd : 1 ≤ d) (ν : ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∃ v : Fin (d - 1) → EuclideanSpace ℝ (Fin d), Orthonormal ℝ v ∧
      ∀ {w : EuclideanSpace ℝ (Fin d)}, ‖w‖ = 1 → ∀ b : Fin (d - 1) → Bool,
        (‖x + playerStep ε ν v w b - z‖ ^ 2 + stepConfinementConst d ν) ≤
          (‖x - z‖ ^ 2 + stepConfinementConst d ν) * Real.exp (ε ^ 2) := by
  obtain ⟨v, w₀, hp⟩ := exists_isPaulConcentric hd x z
  refine ⟨v, ((isPaulConcentric_def x z v w₀).mp hp).1, fun {w} hw b ↦ ?_⟩
  set y := x + playerStep ε 0 v w₀ b - z
  have hy_sq : ‖y‖ ^ 2 = ‖x - z‖ ^ 2 + 2 * ((d - 1 : ℕ) : ℝ) * ε ^ 2 := by
    have h0 := norm_sq_paulConcentric_step (ε := ε) (ν := 0) hp b
    simpa [y] using h0
  have hsplit : x + playerStep ε ν v w b - z = y + (ν * ε ^ 2) • w := by
    dsimp only [y]; rw [playerStep_def, playerStep_def, zero_mul, zero_smul, add_zero]; abel
  have hnw : ‖(ν * ε ^ 2) • w‖ = |ν| * ε ^ 2 := by
    rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ε)]
  have htri : ‖x + playerStep ε ν v w b - z‖ ≤ ‖y‖ + |ν| * ε ^ 2 := by
    rw [hsplit, ← hnw]; exact norm_add_le _ _
  have hsq1 : ‖x + playerStep ε ν v w b - z‖ ^ 2 ≤ (‖y‖ + |ν| * ε ^ 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq2 := sq_add_drift_le ‖y‖ ν hε0 hε1
  rw [hy_sq] at hsq2
  have hε2_1 : ε ^ 2 ≤ 1 := by nlinarith
  have hd_term : 2 * ((d - 1 : ℕ) : ℝ) * ε ^ 2 * (1 + ε ^ 2) ≤
      4 * ((d - 1 : ℕ) : ℝ) * ε ^ 2 := by
    calc 2 * ((d - 1 : ℕ) : ℝ) * ε ^ 2 * (1 + ε ^ 2)
        ≤ 2 * ((d - 1 : ℕ) : ℝ) * ε ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * ((d - 1 : ℕ) : ℝ) * ε ^ 2 := by ring
  set K := stepConfinementConst d ν
  have hK_nn : 0 ≤ ‖x - z‖ ^ 2 + K := add_nonneg (sq_nonneg _)
    (zero_le_one.trans (one_le_stepConfinementConst d ν))
  have hlin : ‖x + playerStep ε ν v w b - z‖ ^ 2 + K ≤ (‖x - z‖ ^ 2 + K) * (1 + ε ^ 2) := by
    dsimp only [K, stepConfinementConst]; linarith [sq_nonneg ε]
  exact hlin.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (ε ^ 2)]) hK_nn)

private lemma carol_confinement_step {d : ℕ} (ν : ℝ) (x z : EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} (hv : Orthonormal ℝ v)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) :
    ∃ b : Fin (d - 1) → Bool,
      (‖x + playerStep ε ν v w b - z‖ ^ 2 + stepConfinementConst d ν) ≤
        (‖x - z‖ ^ 2 + stepConfinementConst d ν) * Real.exp (ε ^ 2) := by
  obtain ⟨b, hb⟩ := exists_isCarolRevConcentric x z ν ε v w
  refine ⟨b, ?_⟩
  have h1 := norm_sq_carolRevConcentric_step hε0 hv hw hb
  have h2 := sq_add_drift_le ‖x - z‖ ν hε0 hε1
  set K := stepConfinementConst d ν
  have hK_nn : 0 ≤ ‖x - z‖ ^ 2 + K := add_nonneg (sq_nonneg _)
    (zero_le_one.trans (one_le_stepConfinementConst d ν))
  have hlin : ‖x + playerStep ε ν v w b - z‖ ^ 2 + K ≤ (‖x - z‖ ^ 2 + K) * (1 + ε ^ 2) := by
    dsimp only [K, stepConfinementConst]
    linarith [sq_nonneg ε, show (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * ε ^ 2 by positivity,
      show (0 : ℝ) ≤ ν ^ 2 * ε ^ 2 by positivity]
  exact hlin.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (ε ^ 2)]) hK_nn)

private lemma local_abs_bounds {d : ℕ} {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hf : IsLocallyBoundedOn f univ) :
    (∀ R : ℝ, ∃ M : ℝ, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      |ψMinus y| ≤ M ∧ |ψPlus y| ≤ M) ∧
    (∀ R : ℝ, ∃ M : ℝ, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |u0 y| ≤ M) ∧
    (∀ R : ℝ, ∃ M : ℝ, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |f y| ≤ M) := by
  refine ⟨fun R ↦ ?_, fun R ↦ ?_, fun R ↦ ?_⟩
  · obtain ⟨M₁, h1⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn hψm.continuousOn
    obtain ⟨M₂, h2⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn hψp.continuousOn
    refine ⟨max M₁ M₂, fun y hy ↦ ⟨?_, ?_⟩⟩
    · have h1y : |ψMinus y| ≤ M₁ := by simpa [Real.norm_eq_abs] using h1 y hy
      exact h1y.trans (le_max_left _ _)
    · have h2y : |ψPlus y| ≤ M₂ := by simpa [Real.norm_eq_abs] using h2 y hy
      exact h2y.trans (le_max_right _ _)
  · obtain ⟨M, hM⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn hu0.continuousOn
    exact ⟨M, fun y hy ↦ by simpa [Real.norm_eq_abs] using hM y hy⟩
  · obtain ⟨M, _, hM⟩ :=
      hf.exists_nonneg_norm_le_of_isCompact (subset_univ _) (isCompact_closedBall 0 R)
    exact ⟨M, fun y hy ↦ by simpa [Real.norm_eq_abs] using hM y hy⟩

private lemma bellmanStep_le_of_carol {d : ℕ} (hd : 1 ≤ d) (ν : ℝ)
    {ψMinus ψPlus f u : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hu_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |u y| ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hcarol : ∀ {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)},
      Orthonormal ℝ v → ‖w‖ = 1 → ∃ b : Fin (d - 1) → Bool,
        u (x + playerStep ε ν v w b) + ε ^ 2 * f x ≤ B) :
    bellmanStep ν ψMinus ψPlus f ε u x ≤ max (ψMinus x) (min (ψPlus x) B) := by
  have : Nonempty (PaulDriftMove d) := nonempty_paulDriftMove hd
  have : Nonempty (PaulOrthoFrame d) := nonempty_paulOrthoFrame hd
  obtain ⟨w₀⟩ := nonempty_unitDir hd
  let stepBd : ℝ := Real.sqrt (2 * ((d - 1 : ℕ) : ℝ)) * ε + |ν| * ε ^ 2
  obtain ⟨M, hM⟩ := hu_loc (‖x‖ + stepBd)
  have hlb : ∀ {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)},
      Orthonormal ℝ v → ‖w‖ = 1 → ∀ b : Fin (d - 1) → Bool,
      -M - ε ^ 2 * |f x| ≤ u (x + playerStep ε ν v w b) + ε ^ 2 * f x := fun {v w} hv hw b ↦ by
    have hmem : x + playerStep ε ν v w b ∈ closedBall 0 (‖x‖ + stepBd) := by
      rw [mem_closedBall, dist_zero_right]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_playerStep_le hε0 ν hv hw b))
    have hu_bd := (abs_le.mp (hM _ hmem)).1
    have hf_bd : -(ε ^ 2 * |f x|) ≤ ε ^ 2 * f x := by
      nlinarith [neg_abs_le (f x), sq_nonneg ε]
    linarith
  rw [bellmanStep_def]; split_ifs with hν
  · have hQ : (⨆ pm : PaulDriftMove d, ⨅ b : Fin (d - 1) → Bool,
        u (x + playerStep ε ν pm.1.1 pm.1.2 b) + ε ^ 2 * f x) ≤ B := by
      refine ciSup_le fun pm ↦ ?_
      obtain ⟨b, hb⟩ := hcarol pm.2.1 pm.2.2
      exact ciInf_le_of_le (Finite.bddBelow_range _) b hb
    exact max_le_max_left _ (min_le_min_left _ hQ)
  · have hQ : (⨆ vf : PaulOrthoFrame d, ⨅ wb : UnitDir d × (Fin (d - 1) → Bool),
        u (x + playerStep ε ν vf.1 wb.1.1 wb.2) + ε ^ 2 * f x) ≤ B := by
      refine ciSup_le fun vf ↦ ?_
      obtain ⟨b, hb⟩ := hcarol vf.2 w₀.2
      refine ciInf_le_of_le ⟨-M - ε ^ 2 * |f x|, ?_⟩ (w₀, b) hb
      rintro r ⟨wb, rfl⟩; exact hlb vf.2 wb.1.2 wb.2
    exact max_le_max_left _ (min_le_min_left _ hQ)

private lemma le_bellmanStep_of_paul {d : ℕ} (hd : 1 ≤ d) (ν : ℝ)
    {ψMinus ψPlus f u : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hu_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |u y| ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hpaul : ∃ v : Fin (d - 1) → EuclideanSpace ℝ (Fin d), Orthonormal ℝ v ∧
      ∀ {w : EuclideanSpace ℝ (Fin d)}, ‖w‖ = 1 → ∀ b : Fin (d - 1) → Bool,
        B ≤ u (x + playerStep ε ν v w b) + ε ^ 2 * f x) :
    max (ψMinus x) (min (ψPlus x) B) ≤ bellmanStep ν ψMinus ψPlus f ε u x := by
  obtain ⟨w₀⟩ := nonempty_unitDir hd
  let b₀ : Fin (d - 1) → Bool := Function.const (Fin (d - 1)) true
  have : Nonempty (Fin (d - 1) → Bool) := ⟨b₀⟩
  have : Nonempty (UnitDir d × (Fin (d - 1) → Bool)) := ⟨(w₀, b₀)⟩
  let stepBd : ℝ := Real.sqrt (2 * ((d - 1 : ℕ) : ℝ)) * ε + |ν| * ε ^ 2
  obtain ⟨M, hM⟩ := hu_loc (‖x‖ + stepBd)
  have hub : ∀ {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)},
      Orthonormal ℝ v → ‖w‖ = 1 → ∀ b : Fin (d - 1) → Bool,
      u (x + playerStep ε ν v w b) + ε ^ 2 * f x ≤ M + ε ^ 2 * |f x| := fun {v w} hv hw b ↦ by
    have hmem : x + playerStep ε ν v w b ∈ closedBall 0 (‖x‖ + stepBd) := by
      rw [mem_closedBall, dist_zero_right]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_playerStep_le hε0 ν hv hw b))
    have hu_bd := (abs_le.mp (hM _ hmem)).2
    have hf_bd : ε ^ 2 * f x ≤ ε ^ 2 * |f x| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg ε)
    linarith
  obtain ⟨v, hv, hv_lb⟩ := hpaul
  rw [bellmanStep_def]; split_ifs with hν
  · have hQ : B ≤ ⨆ pm : PaulDriftMove d, ⨅ b : Fin (d - 1) → Bool,
        u (x + playerStep ε ν pm.1.1 pm.1.2 b) + ε ^ 2 * f x := by
      refine le_ciSup_of_le ⟨M + ε ^ 2 * |f x|, ?_⟩ ⟨(v, w₀.1), hv, w₀.2⟩
        (le_ciInf fun b ↦ hv_lb w₀.2 b)
      rintro r ⟨pm, rfl⟩
      exact ciInf_le_of_le (Finite.bddBelow_range _) b₀ (hub pm.2.1 pm.2.2 b₀)
    exact max_le_max_left _ (min_le_min_left _ hQ)
  · have hQ : B ≤ ⨆ vf : PaulOrthoFrame d, ⨅ wb : UnitDir d × (Fin (d - 1) → Bool),
        u (x + playerStep ε ν vf.1 wb.1.1 wb.2) + ε ^ 2 * f x := by
      refine le_ciSup_of_le ⟨M + ε ^ 2 * |f x|, ?_⟩ ⟨v, hv⟩ (le_ciInf fun wb ↦ hv_lb wb.1.2 wb.2)
      rintro r ⟨vf, rfl⟩
      refine ciInf_le_of_le ⟨-M - ε ^ 2 * |f x|, ?_⟩ (w₀, b₀) (hub vf.2 w₀.2 b₀)
      rintro s ⟨wb, rfl⟩
      have hmem : x + playerStep ε ν vf.1 wb.1.1 wb.2 ∈ closedBall 0 (‖x‖ + stepBd) := by
        rw [mem_closedBall, dist_zero_right]
        exact (norm_add_le _ _).trans
          (add_le_add le_rfl (norm_playerStep_le hε0 ν vf.2 wb.1.2 wb.2))
      have hf_bd : -(ε ^ 2 * |f x|) ≤ ε ^ 2 * f x := by nlinarith [neg_abs_le (f x), sq_nonneg ε]
      linarith [(abs_le.mp (hM _ hmem)).1]
    exact max_le_max_left _ (min_le_min_left _ hQ)

private lemma gronwall_in_closedBall {d : ℕ} {x z : EuclideanSpace ℝ (Fin d)} {K τ δ : ℝ}
    (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (h : (‖x - z‖ ^ 2 + K) * Real.exp τ ≤ δ ^ 2 + K)
    (hK : 0 ≤ K) : x ∈ closedBall z δ := by
  have h1 : 1 ≤ Real.exp τ := Real.one_le_exp hτ
  have h2 : ‖x - z‖ ^ 2 + K ≤ (‖x - z‖ ^ 2 + K) * Real.exp τ :=
    le_mul_of_one_le_right (by positivity) h1
  have hsq : ‖x - z‖ ^ 2 ≤ δ ^ 2 := by linarith
  rw [mem_closedBall, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hδ]
  exact Real.sqrt_le_sqrt hsq

private lemma gameValueRounds_le_of_ball {d : ℕ} (hd : 1 ≤ d) (ν : ℝ)
    {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hf : IsLocallyBoundedOn f univ) {ε δ U₀ M_f : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hδ : 0 ≤ δ) (hMf : 0 ≤ M_f) {z : EuclideanSpace ℝ (Fin d)}
    (hub : ∀ y ∈ closedBall z δ, u0 y ≤ U₀ ∧ ψMinus y ≤ U₀ ∧ |f y| ≤ M_f) :
    ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      (‖x - z‖ ^ 2 + stepConfinementConst d ν) * Real.exp ((k : ℝ) * ε ^ 2) ≤
        δ ^ 2 + stepConfinementConst d ν →
      gameValueRounds ν ψMinus ψPlus u0 f ε k x ≤ U₀ + (k : ℝ) * M_f * ε ^ 2 := by
  obtain ⟨hψ_loc, hu_loc, hf_loc⟩ := local_abs_bounds hψm hψp hu0 hf
  set K := stepConfinementConst d ν
  have hK : 0 ≤ K := zero_le_one.trans (one_le_stepConfinementConst d ν)
  intro k; induction k with
  | zero =>
    intro x hx
    have hmem := gronwall_in_closedBall (by simp) hδ hx hK
    simpa using (hub x hmem).1
  | succ k ih =>
    intro x hx
    have hτ : 0 ≤ ((k + 1 : ℕ) : ℝ) * ε ^ 2 := by positivity
    have hx_mem := gronwall_in_closedBall hτ hδ hx hK
    obtain ⟨_, hψm_x, hfx_bd⟩ := hub x hx_mem
    have hexp_split : Real.exp (((k + 1 : ℕ) : ℝ) * ε ^ 2) =
        Real.exp (ε ^ 2) * Real.exp ((k : ℝ) * ε ^ 2) := by
      rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, mul_comm]
    rw [gameValueRounds_succ]
    refine (bellmanStep_le_of_carol hd ν hε0
      (gameValueRounds_abs_bound hd ν ψMinus ψPlus u0 f hε0 hψ_loc hu_loc hf_loc k)
      (B := U₀ + ((k + 1 : ℕ) : ℝ) * M_f * ε ^ 2) fun {v w} hv hw ↦ ?_).trans ?_
    · obtain ⟨b, hb⟩ := carol_confinement_step ν x z hε0 hε1 hv hw
      refine ⟨b, ?_⟩
      have hnext : (‖x + playerStep ε ν v w b - z‖ ^ 2 + K) * Real.exp ((k : ℝ) * ε ^ 2) ≤
          δ ^ 2 + K := by
        calc (‖x + playerStep ε ν v w b - z‖ ^ 2 + K) * Real.exp ((k : ℝ) * ε ^ 2)
            ≤ (‖x - z‖ ^ 2 + K) * Real.exp (ε ^ 2) * Real.exp ((k : ℝ) * ε ^ 2) :=
              mul_le_mul_of_nonneg_right hb (Real.exp_nonneg _)
          _ = (‖x - z‖ ^ 2 + K) * Real.exp (((k + 1 : ℕ) : ℝ) * ε ^ 2) := by
              rw [hexp_split, mul_assoc]
          _ ≤ δ ^ 2 + K := hx
      have hih := ih (x + playerStep ε ν v w b) hnext
      have hf_le : ε ^ 2 * f x ≤ M_f * ε ^ 2 := by
        nlinarith [(abs_le.mp hfx_bd).2, sq_nonneg ε]
      rw [Nat.cast_succ]; linarith
    · have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * M_f * ε ^ 2 := by positivity
      exact max_le (by linarith) (min_le_right _ _)

private lemma le_gameValueRounds_of_ball {d : ℕ} (hd : 1 ≤ d) (ν : ℝ)
    {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hf : IsLocallyBoundedOn f univ) {ε δ L₀ M_f : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hδ : 0 ≤ δ) (hMf : 0 ≤ M_f) {z : EuclideanSpace ℝ (Fin d)}
    (hlb : ∀ y ∈ closedBall z δ, L₀ ≤ u0 y ∧ L₀ ≤ ψPlus y ∧ |f y| ≤ M_f) :
    ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      (‖x - z‖ ^ 2 + stepConfinementConst d ν) * Real.exp ((k : ℝ) * ε ^ 2) ≤
        δ ^ 2 + stepConfinementConst d ν →
      L₀ - (k : ℝ) * M_f * ε ^ 2 ≤ gameValueRounds ν ψMinus ψPlus u0 f ε k x := by
  obtain ⟨hψ_loc, hu_loc, hf_loc⟩ := local_abs_bounds hψm hψp hu0 hf
  set K := stepConfinementConst d ν
  have hK : 0 ≤ K := zero_le_one.trans (one_le_stepConfinementConst d ν)
  intro k; induction k with
  | zero =>
    intro x hx
    have hmem := gronwall_in_closedBall (by simp) hδ hx hK
    simpa using (hlb x hmem).1
  | succ k ih =>
    intro x hx
    have hτ : 0 ≤ ((k + 1 : ℕ) : ℝ) * ε ^ 2 := by positivity
    have hx_mem := gronwall_in_closedBall hτ hδ hx hK
    obtain ⟨_, hψp_x, hfx_bd⟩ := hlb x hx_mem
    have hexp_split : Real.exp (((k + 1 : ℕ) : ℝ) * ε ^ 2) =
        Real.exp (ε ^ 2) * Real.exp ((k : ℝ) * ε ^ 2) := by
      rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, mul_comm]
    rw [gameValueRounds_succ]
    refine le_trans ?_ (le_bellmanStep_of_paul hd ν hε0
      (gameValueRounds_abs_bound hd ν ψMinus ψPlus u0 f hε0 hψ_loc hu_loc hf_loc k)
      (B := L₀ - ((k + 1 : ℕ) : ℝ) * M_f * ε ^ 2) ?_)
    · have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * M_f * ε ^ 2 := by positivity
      exact (le_min (by linarith) le_rfl).trans (le_max_right _ _)
    · obtain ⟨v, hv, hstep⟩ := paul_confinement_step hd ν x z hε0 hε1
      refine ⟨v, hv, fun {w} hw b ↦ ?_⟩
      have hnext : (‖x + playerStep ε ν v w b - z‖ ^ 2 + K) * Real.exp ((k : ℝ) * ε ^ 2) ≤
          δ ^ 2 + K := by
        calc (‖x + playerStep ε ν v w b - z‖ ^ 2 + K) * Real.exp ((k : ℝ) * ε ^ 2)
            ≤ (‖x - z‖ ^ 2 + K) * Real.exp (ε ^ 2) * Real.exp ((k : ℝ) * ε ^ 2) :=
              mul_le_mul_of_nonneg_right (hstep hw b) (Real.exp_nonneg _)
          _ = (‖x - z‖ ^ 2 + K) * Real.exp (((k + 1 : ℕ) : ℝ) * ε ^ 2) := by
              rw [hexp_split, mul_assoc]
          _ ≤ δ ^ 2 + K := hx
      have hih := ih (x + playerStep ε ν v w b) hnext
      have hf_ge : -(M_f * ε ^ 2) ≤ ε ^ 2 * f x := by
        nlinarith [(abs_le.mp hfx_bd).1, sq_nonneg ε]
      rw [Nat.cast_succ]; linarith

/-! ### Initial-Time Game Semilimits (`lem:inigame`) and Counterexample -/

/-- Pointwise lower bound `u0 x ≤ barU x 0` via negative-time approach `(x, -ε) → (x, 0)`. -/
theorem u0_le_barU_zero {d : ℕ} (ν : ℝ) {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hψ : ∀ x, ψMinus x ≤ ψPlus x) (x : EuclideanSpace ℝ (Fin d)) :
    u0 x ≤ barU ν ψMinus ψPlus u0 f x 0 := by
  rw [barU_def]
  have hε := inv_succ_tendsto_nhdsGT_zero
  have ht : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_nhdsWithin_iff.mp hε).1.neg
  refine le_upperHalfRelaxedLimit_of_seq (gameValue_locallyBoundedAlong (f := f) ν hψm hψp hu0 hψ)
    hε (tendsto_const_nhds.prodMk_nhds ht) fun n ↦ ?_
  rw [gameValue_nonpos_time _ _ _ _ _ x (neg_nonpos.mpr (by positivity))]

/-- Pointwise upper bound `underU x 0 ≤ u0 x` via negative-time approach `(x, -ε) → (x, 0)`. -/
theorem underU_zero_le_u0 {d : ℕ} (ν : ℝ) {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hψ : ∀ x, ψMinus x ≤ ψPlus x) (x : EuclideanSpace ℝ (Fin d)) :
    underU ν ψMinus ψPlus u0 f x 0 ≤ u0 x := by
  rw [underU_def]
  have hε := inv_succ_tendsto_nhdsGT_zero
  have ht : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_nhdsWithin_iff.mp hε).1.neg
  refine lowerHalfRelaxedLimit_le_of_seq (gameValue_locallyBoundedAlong (f := f) ν hψm hψp hu0 hψ)
    hε (tendsto_const_nhds.prodMk_nhds ht) fun n ↦ ?_
  rw [gameValue_nonpos_time _ _ _ _ _ x (neg_nonpos.mpr (by positivity))]

/-- Pointwise lower bound `ψMinus x ≤ barU x 0` via positive-time approach `(x, ε) → (x, 0)`. -/
theorem psiMinus_le_barU_zero {d : ℕ} (ν : ℝ) {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hψ : ∀ x, ψMinus x ≤ ψPlus x) (x : EuclideanSpace ℝ (Fin d)) :
    ψMinus x ≤ barU ν ψMinus ψPlus u0 f x 0 := by
  rw [barU_def]
  have hε := inv_succ_tendsto_nhdsGT_zero
  refine le_upperHalfRelaxedLimit_of_seq (gameValue_locallyBoundedAlong (f := f) ν hψm hψp hu0 hψ)
    hε (tendsto_const_nhds.prodMk_nhds (tendsto_nhdsWithin_iff.mp hε).1) fun n ↦
    psiMinus_le_gameValue_of_pos ν ψMinus ψPlus u0 f x (by positivity) (by positivity)

/-- Pointwise upper bound `underU x 0 ≤ ψPlus x` via positive-time approach `(x, ε) → (x, 0)`. -/
theorem underU_zero_le_psiPlus {d : ℕ} (ν : ℝ) {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hψ : ∀ x, ψMinus x ≤ ψPlus x) (x : EuclideanSpace ℝ (Fin d)) :
    underU ν ψMinus ψPlus u0 f x 0 ≤ ψPlus x := by
  rw [underU_def]
  have hε := inv_succ_tendsto_nhdsGT_zero
  refine lowerHalfRelaxedLimit_le_of_seq (gameValue_locallyBoundedAlong (f := f) ν hψm hψp hu0 hψ)
    hε (tendsto_const_nhds.prodMk_nhds (tendsto_nhdsWithin_iff.mp hε).1) fun n ↦
    gameValue_le_psiPlus_of_pos ν hψ u0 f x (by positivity) (by positivity)

/-- Initial-time upper bound `barU x 0 ≤ max (ψMinus x) (u0 x)` via reversed-concentric confinement
(`\eqref{ineq:1116P}`). -/
theorem barU_zero_le {d : ℕ} (hd : 1 ≤ d) (ν : ℝ)
    {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hψ : ∀ x, ψMinus x ≤ ψPlus x) (hf : IsLocallyBoundedOn f univ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    barU ν ψMinus ψPlus u0 f x₀ 0 ≤ max (ψMinus x₀) (u0 x₀) := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set M₀ := max (ψMinus x₀) (u0 x₀)
  have hu0_nhds : ∀ᶠ y in 𝓝 x₀, u0 y < M₀ + η / 2 :=
    hu0.continuousAt.eventually (gt_mem_nhds (by linarith [le_max_right (ψMinus x₀) (u0 x₀)]))
  have hψm_nhds : ∀ᶠ y in 𝓝 x₀, ψMinus y < M₀ + η / 2 :=
    hψm.continuousAt.eventually (gt_mem_nhds (by linarith [le_max_left (ψMinus x₀) (u0 x₀)]))
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (hu0_nhds.and hψm_nhds)
  set δ := min (r₀ / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hr₀_pos) zero_lt_one
  have hcb_sub : closedBall x₀ δ ⊆ ball x₀ r₀ :=
    closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr₀_pos))
  obtain ⟨M_f, hMf_nn, hMf_bd⟩ :=
    hf.exists_nonneg_norm_le_of_isCompact (subset_univ _) (isCompact_closedBall x₀ δ)
  set K := stepConfinementConst d ν
  have hexp_cont : ContinuousAt (fun τ : ℝ ↦ (δ ^ 2 / 4 + K) * Real.exp τ) 0 :=
    (continuous_const.mul Real.continuous_exp).continuousAt
  have hexp_lt : (δ ^ 2 / 4 + K) * Real.exp 0 < δ ^ 2 + K := by
    rw [Real.exp_zero, mul_one]; nlinarith [sq_pos_of_pos hδ_pos]
  obtain ⟨τ₀, hτ₀_pos, hτ₀_exp⟩ :=
    Metric.mem_nhds_iff.mp (hexp_cont.eventually (gt_mem_nhds hexp_lt))
  let τ₁ : ℝ := min (τ₀ / 2) (η / (2 * (M_f + 1)))
  have hτ₁_pos : 0 < τ₁ := lt_min (half_pos hτ₀_pos) (div_pos hη (by positivity))
  let r_ε : ℝ := min 1 (Real.sqrt (τ₁ / 2))
  have hrε_pos : 0 < r_ε := lt_min zero_lt_one (Real.sqrt_pos.mpr (half_pos hτ₁_pos))
  have hW : ball x₀ (δ / 2) ×ˢ ball (0 : ℝ) (τ₁ / 2) ∈ 𝓝 (x₀, (0 : ℝ)) :=
    (isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_self (half_pos hδ_pos), mem_ball_self (half_pos hτ₁_pos)⟩
  rw [barU_def]
  refine upperHalfRelaxedLimit_le_of_eventually_le
    (gameValue_locallyBoundedAlong (f := f) ν hψm hψp hu0 hψ) (mem_univ (x₀, 0)) ?_
  filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT hrε_pos) hW] with
    ⟨ε, y, s⟩ ⟨⟨hε0, hε_lt⟩, hy_ball, hs_ball⟩
  dsimp only at *
  have hy_norm : ‖y - x₀‖ < δ / 2 := by simpa [mem_ball, dist_eq_norm] using hy_ball
  by_cases hs : s ≤ 0
  · rw [gameValue_nonpos_time _ _ _ _ _ y hs]
    have hy_r₀ : y ∈ ball x₀ r₀ := hcb_sub (mem_closedBall.mpr
      (by rw [dist_eq_norm]; linarith [hδ_pos]))
    linarith [(hr₀_sub hy_r₀).1]
  · push Not at hs
    rw [gameValue_def]
    have hε1 : ε ≤ 1 := hε_lt.le.trans (min_le_left _ _)
    have hε_sq : ε ^ 2 ≤ τ₁ / 2 :=
      (pow_le_pow_left₀ hε0.le (hε_lt.le.trans (min_le_right _ _)) 2).trans_eq
        (Real.sq_sqrt (half_pos hτ₁_pos).le)
    have hs_lt : s < τ₁ / 2 := by
      have habs : |s| < τ₁ / 2 := by simpa [mem_ball, Real.dist_eq] using hs_ball
      exact (le_abs_self s).trans_lt habs
    set N := numRounds s ε
    have hN_lt : (N : ℝ) * ε ^ 2 < τ₁ :=
      (numRounds_mul_sq_lt hs.le hε0).trans (by linarith)
    have hN_nn : 0 ≤ (N : ℝ) * ε ^ 2 := by positivity
    have hτ_ball : (N : ℝ) * ε ^ 2 ∈ ball (0 : ℝ) τ₀ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hN_nn]
      exact hN_lt.trans_le ((min_le_left _ _).trans (half_lt_self hτ₀_pos).le)
    have hexp_N : (‖y - x₀‖ ^ 2 + K) * Real.exp ((N : ℝ) * ε ^ 2) ≤ δ ^ 2 + K := by
      have hy_sq : ‖y - x₀‖ ^ 2 ≤ δ ^ 2 / 4 := by nlinarith [norm_nonneg (y - x₀)]
      exact (mul_le_mul_of_nonneg_right (add_le_add hy_sq le_rfl) (Real.exp_nonneg _)).trans
        (hτ₀_exp hτ_ball).le
    have hub : ∀ z ∈ closedBall x₀ δ,
        u0 z ≤ M₀ + η / 2 ∧ ψMinus z ≤ M₀ + η / 2 ∧ |f z| ≤ M_f := fun z hz ↦
      ⟨(hr₀_sub (hcb_sub hz)).1.le, (hr₀_sub (hcb_sub hz)).2.le,
        by simpa [Real.norm_eq_abs] using hMf_bd z hz⟩
    have hval := gameValueRounds_le_of_ball hd ν hψm hψp hu0 hf hε0.le hε1 hδ_pos.le hMf_nn hub N y
      hexp_N
    have h3 := (le_div_iff₀ (by positivity : 0 < 2 * (M_f + 1))).mp
      (min_le_right (τ₀ / 2) (η / (2 * (M_f + 1))) : τ₁ ≤ _)
    nlinarith

/-- Initial-time lower bound `min (ψPlus x) (u0 x) ≤ underU x 0` via concentric confinement
(`\eqref{ineq:1117c}`). -/
theorem le_underU_zero {d : ℕ} (hd : 1 ≤ d) (ν : ℝ)
    {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hψ : ∀ x, ψMinus x ≤ ψPlus x) (hf : IsLocallyBoundedOn f univ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    min (ψPlus x₀) (u0 x₀) ≤ underU ν ψMinus ψPlus u0 f x₀ 0 := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set L₀ := min (ψPlus x₀) (u0 x₀)
  have hu0_nhds : ∀ᶠ y in 𝓝 x₀, L₀ - η / 2 < u0 y :=
    hu0.continuousAt.eventually (lt_mem_nhds (by linarith [min_le_right (ψPlus x₀) (u0 x₀)]))
  have hψp_nhds : ∀ᶠ y in 𝓝 x₀, L₀ - η / 2 < ψPlus y :=
    hψp.continuousAt.eventually (lt_mem_nhds (by linarith [min_le_left (ψPlus x₀) (u0 x₀)]))
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (hu0_nhds.and hψp_nhds)
  set δ := min (r₀ / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hr₀_pos) zero_lt_one
  have hcb_sub : closedBall x₀ δ ⊆ ball x₀ r₀ :=
    closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr₀_pos))
  obtain ⟨M_f, hMf_nn, hMf_bd⟩ :=
    hf.exists_nonneg_norm_le_of_isCompact (subset_univ _) (isCompact_closedBall x₀ δ)
  set K := stepConfinementConst d ν
  have hexp_cont : ContinuousAt (fun τ : ℝ ↦ (δ ^ 2 / 4 + K) * Real.exp τ) 0 :=
    (continuous_const.mul Real.continuous_exp).continuousAt
  have hexp_lt : (δ ^ 2 / 4 + K) * Real.exp 0 < δ ^ 2 + K := by
    rw [Real.exp_zero, mul_one]; nlinarith [sq_pos_of_pos hδ_pos]
  obtain ⟨τ₀, hτ₀_pos, hτ₀_exp⟩ :=
    Metric.mem_nhds_iff.mp (hexp_cont.eventually (gt_mem_nhds hexp_lt))
  let τ₁ : ℝ := min (τ₀ / 2) (η / (2 * (M_f + 1)))
  have hτ₁_pos : 0 < τ₁ := lt_min (half_pos hτ₀_pos) (div_pos hη (by positivity))
  let r_ε : ℝ := min 1 (Real.sqrt (τ₁ / 2))
  have hrε_pos : 0 < r_ε := lt_min zero_lt_one (Real.sqrt_pos.mpr (half_pos hτ₁_pos))
  have hW : ball x₀ (δ / 2) ×ˢ ball (0 : ℝ) (τ₁ / 2) ∈ 𝓝 (x₀, (0 : ℝ)) :=
    (isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_self (half_pos hδ_pos), mem_ball_self (half_pos hτ₁_pos)⟩
  have hlow : L₀ - η ≤ underU ν ψMinus ψPlus u0 f x₀ 0 := by
    rw [underU_def]
    refine le_lowerHalfRelaxedLimit_of_eventually_le
      (gameValue_locallyBoundedAlong (f := f) ν hψm hψp hu0 hψ) (mem_univ (x₀, 0)) ?_
    filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT hrε_pos) hW] with
      ⟨ε, y, s⟩ ⟨⟨hε0, hε_lt⟩, hy_ball, hs_ball⟩
    dsimp only at *
    have hy_norm : ‖y - x₀‖ < δ / 2 := by simpa [mem_ball, dist_eq_norm] using hy_ball
    by_cases hs : s ≤ 0
    · rw [gameValue_nonpos_time _ _ _ _ _ y hs]
      have hy_r₀ : y ∈ ball x₀ r₀ := hcb_sub (mem_closedBall.mpr
        (by rw [dist_eq_norm]; linarith [hδ_pos]))
      linarith [(hr₀_sub hy_r₀).1]
    · push Not at hs
      rw [gameValue_def]
      have hε1 : ε ≤ 1 := hε_lt.le.trans (min_le_left _ _)
      have hε_sq : ε ^ 2 ≤ τ₁ / 2 :=
        (pow_le_pow_left₀ hε0.le (hε_lt.le.trans (min_le_right _ _)) 2).trans_eq
          (Real.sq_sqrt (half_pos hτ₁_pos).le)
      have hs_lt : s < τ₁ / 2 :=
        (le_abs_self s).trans_lt (by simpa [mem_ball, Real.dist_eq] using hs_ball)
      set N := numRounds s ε
      have hN_lt : (N : ℝ) * ε ^ 2 < τ₁ := (numRounds_mul_sq_lt hs.le hε0).trans (by linarith)
      have hN_nn : 0 ≤ (N : ℝ) * ε ^ 2 := by positivity
      have hτ_ball : (N : ℝ) * ε ^ 2 ∈ ball (0 : ℝ) τ₀ := by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hN_nn]
        exact hN_lt.trans_le ((min_le_left _ _).trans (half_lt_self hτ₀_pos).le)
      have hexp_N : (‖y - x₀‖ ^ 2 + K) * Real.exp ((N : ℝ) * ε ^ 2) ≤ δ ^ 2 + K := by
        have hy_sq : ‖y - x₀‖ ^ 2 ≤ δ ^ 2 / 4 := by nlinarith [norm_nonneg (y - x₀)]
        exact (mul_le_mul_of_nonneg_right (add_le_add hy_sq le_rfl) (Real.exp_nonneg _)).trans
          (hτ₀_exp hτ_ball).le
      have hlb : ∀ z ∈ closedBall x₀ δ,
          L₀ - η / 2 ≤ u0 z ∧ L₀ - η / 2 ≤ ψPlus z ∧ |f z| ≤ M_f := fun z hz ↦
        ⟨(hr₀_sub (hcb_sub hz)).1.le, (hr₀_sub (hcb_sub hz)).2.le,
          by simpa [Real.norm_eq_abs] using hMf_bd z hz⟩
      have hval := le_gameValueRounds_of_ball hd ν hψm hψp hu0 hf hε0.le hε1 hδ_pos.le hMf_nn
        hlb N y hexp_N
      have h3 := (le_div_iff₀ (by positivity : 0 < 2 * (M_f + 1))).mp
        (min_le_right (τ₀ / 2) (η / (2 * (M_f + 1))) : τ₁ ≤ _)
      nlinarith
  linarith

/-- Exact initial-time identity `barU x 0 = max (ψMinus x) (u0 x)` without obstacle-initial
compatibility. -/
theorem barU_zero_eq {d : ℕ} (hd : 1 ≤ d) (ν : ℝ)
    {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hψ : ∀ x, ψMinus x ≤ ψPlus x) (hf : IsLocallyBoundedOn f univ)
    (x : EuclideanSpace ℝ (Fin d)) :
    barU ν ψMinus ψPlus u0 f x 0 = max (ψMinus x) (u0 x) :=
  le_antisymm (barU_zero_le hd ν hψm hψp hu0 hψ hf x)
    (max_le (psiMinus_le_barU_zero ν hψm hψp hu0 hψ x) (u0_le_barU_zero ν hψm hψp hu0 hψ x))

/-- Exact initial-time identity `underU x 0 = min (ψPlus x) (u0 x)` without obstacle-initial
compatibility. -/
theorem underU_zero_eq {d : ℕ} (hd : 1 ≤ d) (ν : ℝ)
    {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hψ : ∀ x, ψMinus x ≤ ψPlus x) (hf : IsLocallyBoundedOn f univ)
    (x : EuclideanSpace ℝ (Fin d)) :
    underU ν ψMinus ψPlus u0 f x 0 = min (ψPlus x) (u0 x) :=
  le_antisymm
    (le_min (underU_zero_le_psiPlus ν hψm hψp hu0 hψ x) (underU_zero_le_u0 ν hψm hψp hu0 hψ x))
    (le_underU_zero hd ν hψm hψp hu0 hψ hf x)

/-- Proposition A.11 (`\label{lem:inigame}`, `0_main.tex:2120-2196`) under the compatibility
assumption `ψMinus ≤ u0 ≤ ψPlus` used in its proof (`0_main.tex:2178`). -/
theorem lem_inigame {d : ℕ} (hd : 1 ≤ d) (ν : ℝ)
    {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hcompat : ∀ x, ψMinus x ≤ u0 x ∧ u0 x ≤ ψPlus x) (hf : IsLocallyBoundedOn f univ)
    (x : EuclideanSpace ℝ (Fin d)) :
    barU ν ψMinus ψPlus u0 f x 0 = u0 x ∧ underU ν ψMinus ψPlus u0 f x 0 = u0 x ∧
      timeUscEnv (barU ν ψMinus ψPlus u0 f) x 0 = u0 x ∧
      timeLscEnv (underU ν ψMinus ψPlus u0 f) x 0 = u0 x := by
  have hψ : ∀ y, ψMinus y ≤ ψPlus y := fun y ↦ (hcompat y).1.trans (hcompat y).2
  have hb : barU ν ψMinus ψPlus u0 f x 0 = u0 x := by
    rw [barU_zero_eq hd ν hψm hψp hu0 hψ hf x, max_eq_right (hcompat x).1]
  have hu : underU ν ψMinus ψPlus u0 f x 0 = u0 x := by
    rw [underU_zero_eq hd ν hψm hψp hu0 hψ hf x, min_eq_right (hcompat x).2]
  exact ⟨hb, hu, (timeUscEnv_barU (f := f) ν hψm hψp hu0 hψ x 0 le_rfl).trans hb,
    (timeLscEnv_underU (f := f) ν hψm hψp hu0 hψ x 0 le_rfl).trans hu⟩

/-- Counterexample on `ℝ²` showing that Proposition A.11 fails without
`ψMinus ≤ u0 ≤ ψPlus`: for `ψMinus ≡ 1`, `ψPlus ≡ 2`, `u0 ≡ 0`, `f ≡ 0`, and `ν = 0`, all standing
regularity and obstacle-ordering assumptions hold, yet `barU 0 ψMinus ψPlus u0 f 0 0 = 1 ≠ u0 0`. -/
theorem lem_inigame_counterexample_without_compat :
    let ψMinus : EuclideanSpace ℝ (Fin 2) → ℝ := Function.const (EuclideanSpace ℝ (Fin 2)) 1
    let ψPlus : EuclideanSpace ℝ (Fin 2) → ℝ := Function.const (EuclideanSpace ℝ (Fin 2)) 2
    let u0 : EuclideanSpace ℝ (Fin 2) → ℝ := Function.const (EuclideanSpace ℝ (Fin 2)) 0
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := 0
    LipschitzWith 0 ψMinus ∧ LipschitzWith 0 ψPlus ∧ Continuous u0 ∧
      (∀ x, ψMinus x ≤ ψPlus x) ∧ IsLocallyBoundedOn f univ ∧
      barU 0 ψMinus ψPlus u0 f 0 0 = 1 ∧ barU 0 ψMinus ψPlus u0 f 0 0 ≠ u0 0 := by
  dsimp only
  have hbar : barU 0 (Function.const (EuclideanSpace ℝ (Fin 2)) 1)
      (Function.const (EuclideanSpace ℝ (Fin 2)) 2)
      (Function.const (EuclideanSpace ℝ (Fin 2)) 0) 0 0 0 = 1 :=
    (barU_zero_eq (d := 2) (by omega) 0
      (ψMinus := Function.const (EuclideanSpace ℝ (Fin 2)) 1)
      (ψPlus := Function.const (EuclideanSpace ℝ (Fin 2)) 2)
      (u0 := Function.const (EuclideanSpace ℝ (Fin 2)) 0) (f := 0)
      continuous_const continuous_const continuous_const
      (fun _ ↦ by norm_num) (isLocallyBoundedOn_const (0 : ℝ) univ) 0).trans (by norm_num)
  exact ⟨LipschitzWith.const 1, LipschitzWith.const 2, continuous_const, fun _ ↦ by norm_num,
    isLocallyBoundedOn_const (0 : ℝ) univ, hbar, by rw [hbar]; norm_num⟩

/-! ### Propositions A.3 (`prop:gconv_gene`) and 1.1 (`prop:gconv_cor`) -/

/-- Proposition A.3 (`\label{prop:gconv_gene}`, `0_main.tex:1779-1782`): `barU` and `underU` are
respectively viscosity sub- and supersolutions of the general obstacle problem `(2.1)` with
`barU x 0 = underU x 0 = u0 x`, across all `1 ≤ d` and `ν ∈ ℝ`. -/
theorem prop_gconv_gene {d : ℕ} (hd : 1 ≤ d) (ν : ℝ)
    {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm_lip : ∃ C, LipschitzWith C ψMinus) (hψp_lip : ∃ C, LipschitzWith C ψPlus)
    (hu0 : Continuous u0) (hcompat : ∀ x, ψMinus x ≤ u0 x ∧ u0 x ≤ ψPlus x)
    (hf : IsLocallyBoundedOn f univ) :
    IsViscositySubsol ν ψMinus ψPlus u0 f (barU ν ψMinus ψPlus u0 f) ∧
      IsViscositySupersol ν ψMinus ψPlus u0 f (underU ν ψMinus ψPlus u0 f) ∧
      ∀ x, barU ν ψMinus ψPlus u0 f x 0 = u0 x ∧ underU ν ψMinus ψPlus u0 f x 0 = u0 x := by
  obtain ⟨Cm, hCm⟩ := hψm_lip; obtain ⟨Cp, hCp⟩ := hψp_lip
  have hψm : Continuous ψMinus := hCm.continuous
  have hψp : Continuous ψPlus := hCp.continuous
  have hψ : ∀ x, ψMinus x ≤ ψPlus x := fun x ↦ (hcompat x).1.trans (hcompat x).2
  have hini := fun x ↦ lem_inigame hd ν hψm hψp hu0 hcompat hf x
  refine ⟨?_, ?_, fun x ↦ ⟨(hini x).1, (hini x).2.1⟩⟩
  · rw [isViscositySubsol_iff]
    refine ⟨barU_locallyBoundedOn ν hψm hψp hu0 hψ, fun x t ht ↦ ?_,
      fun x ↦ (hini x).2.2.1.le,
      fun φ hφ x₀ t₀ ht₀ hmax hstrict ↦
        barU_isViscositySubsol_pde hd ν ⟨Cm, hCm⟩ hψp hu0 hψ hf hφ x₀ ht₀ hmax hstrict⟩
    rw [timeUscEnv_barU (f := f) ν hψm hψp hu0 hψ x t ht.le]
    exact ⟨psiMinus_le_barU_of_pos ν hψm hψp hu0 hψ x ht,
      barU_le_psiPlus_of_pos ν hψm hψp hu0 hψ x ht⟩
  · rw [isViscositySupersol_iff]
    refine ⟨underU_locallyBoundedOn ν hψm hψp hu0 hψ, fun x t ht ↦ ?_,
      fun x ↦ (hini x).2.2.2.ge,
      fun φ hφ x₀ t₀ ht₀ hmin hstrict ↦
        underU_isViscositySupersol_pde hd ν hψm ⟨Cp, hCp⟩ hu0 hψ hf hφ x₀ ht₀ hmin hstrict⟩
    rw [timeLscEnv_underU (f := f) ν hψm hψp hu0 hψ x t ht.le]
    exact ⟨psiMinus_le_underU_of_pos ν hψm hψp hu0 hψ x ht,
      underU_le_psiPlus_of_pos ν hψm hψp hu0 hψ x ht⟩

/-- Proposition 1.1 (`\label{prop:gconv_cor}`, `0_main.tex:257-260`): specialization of
`prop_gconv_gene` to `f = 0`. -/
theorem prop_gconv_cor {d : ℕ} (hd : 1 ≤ d) (ν : ℝ)
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm_lip : ∃ C, LipschitzWith C ψMinus) (hψp_lip : ∃ C, LipschitzWith C ψPlus)
    (hu0 : Continuous u0) (hcompat : ∀ x, ψMinus x ≤ u0 x ∧ u0 x ≤ ψPlus x) :
    IsViscositySubsol ν ψMinus ψPlus u0 0 (barU ν ψMinus ψPlus u0 0) ∧
      IsViscositySupersol ν ψMinus ψPlus u0 0 (underU ν ψMinus ψPlus u0 0) ∧
      ∀ x, barU ν ψMinus ψPlus u0 0 x 0 = u0 x ∧ underU ν ψMinus ψPlus u0 0 x 0 = u0 x :=
  prop_gconv_gene hd ν hψm_lip hψp_lip hu0 hcompat (isLocallyBoundedOn_const (0 : ℝ) univ)

/-! ### Exterior Plateau, Uniform Convergence on Compacts, and Viscosity Solution `u ∈ K_a` -/

private lemma barU_underU_eq_plateau_outside {d : ℕ} (hd : 1 ≤ d) (ν : ℝ)
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ} {a R₀ : ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hψ : ∀ x, ψMinus x ≤ ψPlus x) (hR₀ : 0 < R₀)
    (hext : ∀ y, y ∉ ball (0 : EuclideanSpace ℝ (Fin d)) R₀ →
      u0 y = a ∧ ψMinus y ≤ a ∧ a ≤ ψPlus y) :
    ∀ T > 0, ∃ R > 0, ∀ x, x ∉ ball (0 : EuclideanSpace ℝ (Fin d)) R →
      ∀ t ∈ Icc (0 : ℝ) T,
        barU ν ψMinus ψPlus u0 0 x t = a ∧ underU ν ψMinus ψPlus u0 0 x t = a := by
  intro T hT
  set K := stepConfinementConst d ν
  have hK_nn : 0 ≤ K := zero_le_one.trans (one_le_stepConfinementConst d ν)
  set R_conf := Real.sqrt (K * Real.exp (T + 2))
  have hRc_nn : 0 ≤ R_conf := Real.sqrt_nonneg _
  let R : ℝ := R₀ + R_conf + 2
  refine ⟨R, by dsimp only [R]; positivity, fun x hx t ht ↦ ?_⟩
  have hx_norm : R ≤ ‖x‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hx
  have hW : ball x 1 ×ˢ ball t 1 ∈ 𝓝 (x, t) :=
    (isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self zero_lt_one, mem_ball_self zero_lt_one⟩
  have hv := gameValue_locallyBoundedAlong (f := 0) ν hψm hψp hu0 hψ
  have hf0 : IsLocallyBoundedOn (0 : EuclideanSpace ℝ (Fin d) → ℝ) univ :=
    isLocallyBoundedOn_const (0 : ℝ) univ
  have hev : ∀ᶠ p : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 (x, t),
      gameValue ν ψMinus ψPlus u0 0 p.2.1 p.2.2 p.1 = a := by
    filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT zero_lt_one) hW] with
      ⟨ε, y, s⟩ ⟨⟨hε0, hε1⟩, hy_ball, hs_ball⟩
    dsimp only at *
    have hyx : ‖x - y‖ < 1 := by simpa [mem_ball, dist_comm, dist_eq_norm] using hy_ball
    have hy_norm : R₀ + R_conf + 1 ≤ ‖y‖ := by
      have htri := norm_sub_norm_le x (x - y)
      rw [sub_sub_cancel] at htri
      dsimp only [R] at hx_norm; linarith
    have hcb_out : ∀ z ∈ closedBall y R_conf, z ∉ ball (0 : EuclideanSpace ℝ (Fin d)) R₀ := by
      intro z hz hzb
      have hzy : ‖y - z‖ ≤ R_conf := by simpa [mem_closedBall, dist_comm, dist_eq_norm] using hz
      have hzn : ‖z‖ < R₀ := by simpa [mem_ball, dist_eq_norm] using hzb
      have htri := norm_sub_norm_le y (y - z)
      rw [sub_sub_cancel] at htri; linarith
    by_cases hs : s ≤ 0
    · rw [gameValue_nonpos_time _ _ _ _ _ y hs]
      exact (hext y (hcb_out y (mem_closedBall_self hRc_nn))).1
    · push Not at hs
      rw [gameValue_def]
      have hs_lt : s < T + 1 := by
        have habs : |s - t| < 1 := by simpa [mem_ball, Real.dist_eq] using hs_ball
        linarith [(abs_lt.mp habs).2, ht.2]
      set N := numRounds s ε
      have hN_lt : (N : ℝ) * ε ^ 2 < T + 2 := by
        have h1 := numRounds_mul_sq_lt hs.le hε0
        have h2 : ε ^ 2 ≤ 1 := by nlinarith
        linarith
      have hexp_N : (‖y - y‖ ^ 2 + K) * Real.exp ((N : ℝ) * ε ^ 2) ≤ R_conf ^ 2 + K := by
        rw [sub_self, norm_zero, sq, zero_mul, zero_add]
        have h1 : K * Real.exp ((N : ℝ) * ε ^ 2) ≤ K * Real.exp (T + 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hN_lt.le) hK_nn
        have h2 : R_conf ^ 2 = K * Real.exp (T + 2) := Real.sq_sqrt (by positivity)
        linarith
      have hub : ∀ z ∈ closedBall y R_conf, u0 z ≤ a ∧ ψMinus z ≤ a ∧ |(0 : ℝ)| ≤ (0 : ℝ) :=
        fun z hz ↦ ⟨(hext z (hcb_out z hz)).1.le, (hext z (hcb_out z hz)).2.1, by simp⟩
      have hlb : ∀ z ∈ closedBall y R_conf, a ≤ u0 z ∧ a ≤ ψPlus z ∧ |(0 : ℝ)| ≤ (0 : ℝ) :=
        fun z hz ↦ ⟨(hext z (hcb_out z hz)).1.ge, (hext z (hcb_out z hz)).2.2, by simp⟩
      have hle := gameValueRounds_le_of_ball hd ν hψm hψp hu0 hf0 hε0.le hε1.le hRc_nn le_rfl
        hub N y hexp_N
      have hge := le_gameValueRounds_of_ball hd ν hψm hψp hu0 hf0 hε0.le hε1.le hRc_nn le_rfl
        hlb N y hexp_N
      linarith
  have hhi : barU ν ψMinus ψPlus u0 0 x t ≤ a := by
    rw [barU_def]
    exact upperHalfRelaxedLimit_le_of_eventually_le hv (mem_univ (x, t))
      (Filter.mem_of_superset hev fun p hp ↦ hp.le)
  have hlo : a ≤ underU ν ψMinus ψPlus u0 0 x t := by
    rw [underU_def]
    exact le_lowerHalfRelaxedLimit_of_eventually_le hv (mem_univ (x, t))
      (Filter.mem_of_superset hev fun p hp ↦ hp.ge)
  have hmid := underU_le_barU (f := 0) ν hψm hψp hu0 hψ x t
  exact ⟨le_antisymm hhi (hlo.trans hmid), le_antisymm (hmid.trans hhi) hlo⟩

/-- Coincidence `barU = underU`, membership in `K_a(ℝ^d × [0, ∞))`, and viscosity solution
property for `f = 0` under exterior plateau data (`0_main.tex:257-264`, `\cite{koike,Mercier}`). -/
theorem barU_eq_underU_of_plateau {d : ℕ} (hd : 1 ≤ d) (ν : ℝ) {a : ℝ}
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm_lip : ∃ C, LipschitzWith C ψMinus) (hψp_lip : ∃ C, LipschitzWith C ψPlus)
    (hu0 : Continuous u0) (hu0_plat : InitialPlateau a u0)
    (hcompat : ∀ x, ψMinus x ≤ u0 x ∧ u0 x ≤ ψPlus x)
    (hobs_ext : ∃ R₀ > 0, ∀ y, y ∉ ball (0 : EuclideanSpace ℝ (Fin d)) R₀ →
      ψMinus y ≤ a ∧ a ≤ ψPlus y) :
    barU ν ψMinus ψPlus u0 0 = underU ν ψMinus ψPlus u0 0 ∧
      InKa a (barU ν ψMinus ψPlus u0 0) ∧
      IsViscositySol ν ψMinus ψPlus u0 0 (barU ν ψMinus ψPlus u0 0) := by
  obtain ⟨Cm, hCm⟩ := hψm_lip; obtain ⟨Cp, hCp⟩ := hψp_lip
  have hψm : Continuous ψMinus := hCm.continuous
  have hψp : Continuous ψPlus := hCp.continuous
  have hψ : ∀ x, ψMinus x ≤ ψPlus x := fun x ↦ (hcompat x).1.trans (hcompat x).2
  obtain ⟨_, R₁, hR₁, hu0_ext⟩ := initialPlateau_iff.mp hu0_plat
  obtain ⟨R₀, hR₀, hψ_ext⟩ := hobs_ext
  have hext_max : ∀ y, y ∉ ball (0 : EuclideanSpace ℝ (Fin d)) (max R₀ R₁) →
      u0 y = a ∧ ψMinus y ≤ a ∧ a ≤ ψPlus y := fun y hy ↦
    ⟨hu0_ext y fun h ↦ hy (ball_subset_ball (le_max_right _ _) h),
      hψ_ext y fun h ↦ hy (ball_subset_ball (le_max_left _ _) h)⟩
  have hplat := barU_underU_eq_plateau_outside hd ν hψm hψp hu0 hψ
    (lt_max_of_lt_left hR₀) hext_max
  obtain ⟨hsub, hsup, _⟩ := prop_gconv_cor hd ν ⟨Cm, hCm⟩ ⟨Cp, hCp⟩ hu0 hcompat
  have hcomp : ∀ x, ∀ t ≥ 0,
      barU ν ψMinus ψPlus u0 0 x t ≤ underU ν ψMinus ψPlus u0 0 x t :=
    obstacle_comparison_Ka hd (a := a) hψm hψp
      (upperSemicontinuousOn_barU ν hψm hψp hu0 hψ)
      (lowerSemicontinuousOn_underU ν hψm hψp hu0 hψ)
      (timeUscEnv_barU (f := 0) ν hψm hψp hu0 hψ)
      (timeLscEnv_underU (f := 0) ν hψm hψp hu0 hψ) hsub hsup
      fun T hT ↦ let ⟨R, hR, hExt⟩ := hplat T hT
        ⟨R, hR, fun x hx t ht ↦ ⟨(hExt x hx t ht).1.le, (hExt x hx t ht).2.ge⟩⟩
  have heq : barU ν ψMinus ψPlus u0 0 = underU ν ψMinus ψPlus u0 0 := by
    ext x t
    rcases le_or_gt 0 t with ht | ht
    · exact le_antisymm (hcomp x t ht) (underU_le_barU ν hψm hψp hu0 hψ x t)
    · rw [barU_of_lt_zero ν hψm hψp hu0 hψ x ht, underU_of_lt_zero ν hψm hψp hu0 hψ x ht]
  have hv := gameValue_locallyBoundedAlong (f := 0) ν hψm hψp hu0 hψ
  have hcont_univ := (tendstoUniformlyOn_of_lowerHalfRelaxedLimit_eq_upperHalfRelaxedLimit
    isOpen_univ hv
    (w := Function.uncurry (barU ν ψMinus ψPlus u0 0))
    (fun ⟨x, t⟩ _ ↦ (underU_def ν ψMinus ψPlus u0 0 x t).symm.trans
      (congrFun (congrFun heq.symm x) t))
    (fun ⟨x, t⟩ _ ↦ (barU_def ν ψMinus ψPlus u0 0 x t).symm)).1
  have hKa : InKa a (barU ν ψMinus ψPlus u0 0) :=
    inKa_iff.mpr ⟨hcont_univ.mono (subset_univ _),
      fun T hT ↦ let ⟨R, hR, hExt⟩ := hplat T hT; ⟨R, hR, fun x hx t ht ↦ (hExt x hx t ht).1⟩⟩
  exact ⟨heq, hKa, isViscositySol_iff.mpr ⟨hsub, heq.symm ▸ hsup⟩⟩

/-- Locally uniform convergence `u^ε → barU` on every compact subset `K ⊆ ℝ^d × ℝ` as `ε → 0⁺`
when `f = 0` under exterior plateau data. -/
theorem gameValue_tendstoUniformlyOn {d : ℕ} (hd : 1 ≤ d) (ν : ℝ) {a : ℝ}
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm_lip : ∃ C, LipschitzWith C ψMinus) (hψp_lip : ∃ C, LipschitzWith C ψPlus)
    (hu0 : Continuous u0) (hu0_plat : InitialPlateau a u0)
    (hcompat : ∀ x, ψMinus x ≤ u0 x ∧ u0 x ≤ ψPlus x)
    (hobs_ext : ∃ R₀ > 0, ∀ y, y ∉ ball (0 : EuclideanSpace ℝ (Fin d)) R₀ →
      ψMinus y ≤ a ∧ a ≤ ψPlus y)
    {K : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun ε (q : EuclideanSpace ℝ (Fin d) × ℝ) ↦ gameValue ν ψMinus ψPlus u0 0 q.1 q.2 ε)
      (Function.uncurry (barU ν ψMinus ψPlus u0 0)) (𝓝[>] (0 : ℝ)) K := by
  obtain ⟨Cm, hCm⟩ := hψm_lip; obtain ⟨Cp, hCp⟩ := hψp_lip
  have hψ : ∀ x, ψMinus x ≤ ψPlus x := fun x ↦ (hcompat x).1.trans (hcompat x).2
  have heq := (barU_eq_underU_of_plateau hd ν ⟨Cm, hCm⟩ ⟨Cp, hCp⟩ hu0 hu0_plat hcompat hobs_ext).1
  have hv := gameValue_locallyBoundedAlong (f := 0) ν hCm.continuous hCp.continuous hu0 hψ
  exact (tendstoUniformlyOn_of_lowerHalfRelaxedLimit_eq_upperHalfRelaxedLimit isOpen_univ hv
    (w := Function.uncurry (barU ν ψMinus ψPlus u0 0))
    (fun ⟨x, t⟩ _ ↦ (underU_def ν ψMinus ψPlus u0 0 x t).symm.trans
      (congrFun (congrFun heq.symm x) t))
    (fun ⟨x, t⟩ _ ↦ (barU_def ν ψMinus ψPlus u0 0 x t).symm)).2 hK (subset_univ _)

/-- Pointwise convergence `u^ε(x, t) → barU(x, t)` as `ε → 0⁺` for every `(x, t) ∈ ℝ^d × ℝ`. -/
theorem gameValue_tendsto_pt {d : ℕ} (hd : 1 ≤ d) (ν : ℝ) {a : ℝ}
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm_lip : ∃ C, LipschitzWith C ψMinus) (hψp_lip : ∃ C, LipschitzWith C ψPlus)
    (hu0 : Continuous u0) (hu0_plat : InitialPlateau a u0)
    (hcompat : ∀ x, ψMinus x ≤ u0 x ∧ u0 x ≤ ψPlus x)
    (hobs_ext : ∃ R₀ > 0, ∀ y, y ∉ ball (0 : EuclideanSpace ℝ (Fin d)) R₀ →
      ψMinus y ≤ a ∧ a ≤ ψPlus y)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Tendsto (fun ε ↦ gameValue ν ψMinus ψPlus u0 0 x t ε) (𝓝[>] (0 : ℝ))
      (𝓝 (barU ν ψMinus ψPlus u0 0 x t)) := by
  have hunif := gameValue_tendstoUniformlyOn hd ν hψm_lip hψp_lip hu0 hu0_plat hcompat hobs_ext
    (isCompact_singleton (x := (x, t)))
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif η hη] with ε hε
  simpa [Real.dist_eq, dist_comm] using hε (x, t) rfl

/-! ### Canonical Upper Obstacle, Existence of Evolutions, and Sign-Transfer Lemmas -/

/-- Canonical Lipschitz upper-obstacle function for an open superset `OPlus ⊇ D0`
(`D0 ⊆ ball 0 R₀`), handling both `OPlus = Set.univ` (one-sided lower obstacle problem,
`0_main.tex:1805-1807`) and proper open `OPlus ≠ Set.univ` uniformly. -/
def canonicalUpperObs {d : ℕ} (a R₀ : ℝ) (OPlus : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if OPlus = univ then max (2 * R₀ + 2) (1 - a) else signedDistPlateau a OPlus x

theorem canonicalUpperObs_def {d : ℕ} (a R₀ : ℝ) (OPlus : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    canonicalUpperObs a R₀ OPlus x =
      if OPlus = univ then max (2 * R₀ + 2) (1 - a) else signedDistPlateau a OPlus x := by
  rw [canonicalUpperObs]

theorem lipschitzWith_canonicalUpperObs {d : ℕ} (a R₀ : ℝ)
    (OPlus : Set (EuclideanSpace ℝ (Fin d))) :
    LipschitzWith 2 (canonicalUpperObs a R₀ OPlus) := by
  classical
  by_cases hu : OPlus = univ
  · have hfn : canonicalUpperObs a R₀ OPlus =
        Function.const (EuclideanSpace ℝ (Fin d)) (max (2 * R₀ + 2) (1 - a)) :=
      funext fun x ↦ by simp [canonicalUpperObs, hu]
    rw [hfn]; exact (LipschitzWith.const _).weaken zero_le_two
  · have hfn : canonicalUpperObs a R₀ OPlus = signedDistPlateau a OPlus :=
      funext fun x ↦ by simp [canonicalUpperObs, hu]
    rw [hfn]; exact lipschitzWith_signedDistPlateau a OPlus

theorem le_canonicalUpperObs {d : ℕ} {a : ℝ} (ha : a < 0) (R₀ : ℝ)
    (OPlus : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    a ≤ canonicalUpperObs a R₀ OPlus x := by
  classical
  rw [canonicalUpperObs]
  split_ifs with hu
  · linarith [le_max_right (2 * R₀ + 2) (1 - a)]
  · exact le_signedDistPlateau ha OPlus x

theorem signedDistPlateau_le_canonicalUpperObs {d : ℕ} (hd : 1 ≤ d) {a R₀ : ℝ}
    (ha : a < 0) (hR₀ : 0 < R₀) {D0 OPlus : Set (EuclideanSpace ℝ (Fin d))}
    (hD0_ball : D0 ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) R₀) (hsub : D0 ⊆ OPlus)
    (x : EuclideanSpace ℝ (Fin d)) :
    signedDistPlateau a D0 x ≤ canonicalUpperObs a R₀ OPlus x := by
  classical
  rw [canonicalUpperObs]
  split_ifs with hu
  · exact (signedDistPlateau_le_of_subset_ball hd ha hR₀ hD0_ball x).trans
      (by linarith [le_max_left (2 * R₀ + 2) (1 - a)])
  · exact signedDistPlateau_mono ha hsub hu x

@[simp]
theorem setOf_pos_canonicalUpperObs {d : ℕ} {a R₀ : ℝ} (ha : a < 0)
    {OPlus : Set (EuclideanSpace ℝ (Fin d))} (hOP : IsOpen OPlus) :
    {x | 0 < canonicalUpperObs a R₀ OPlus x} = OPlus := by
  classical
  by_cases hu : OPlus = univ
  · subst hu; ext x
    simp [canonicalUpperObs, show (0 : ℝ) < max (2 * R₀ + 2) (1 - a) by
      linarith [le_max_right (2 * R₀ + 2) (1 - a)]]
  · simp [canonicalUpperObs, hu, setOf_pos_signedDistPlateau ha hOP]

@[simp]
theorem setOf_nonneg_canonicalUpperObs {d : ℕ} {a R₀ : ℝ} (ha : a < 0)
    {OPlus : Set (EuclideanSpace ℝ (Fin d))} (hOP : IsOpen OPlus) :
    {x | 0 ≤ canonicalUpperObs a R₀ OPlus x} = closure OPlus := by
  classical
  by_cases hu : OPlus = univ
  · subst hu; ext x
    simp [canonicalUpperObs, show (0 : ℝ) ≤ max (2 * R₀ + 2) (1 - a) by
      linarith [le_max_right (2 * R₀ + 2) (1 - a)]]
  · simp [canonicalUpperObs, hu, setOf_nonneg_signedDistPlateau ha hOP]

/-- Level-set identification of the unique open evolution `D` with `{x | 0 < barU ... x t}` for any
admissible `(a, ψMinus, ψPlus, u0)` game data. -/
theorem isOpenEvolution_barU_pos {d : ℕ} (hd : 1 ≤ d) (ν : ℝ) {a : ℝ}
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm_lip : ∃ C, LipschitzWith C ψMinus) (hψp_lip : ∃ C, LipschitzWith C ψPlus)
    (hu0 : Continuous u0) (hu0_plat : InitialPlateau a u0)
    (hcompat : ∀ x, ψMinus x ≤ u0 x ∧ u0 x ≤ ψPlus x)
    (hobs_ext : ∃ R₀ > 0, ∀ y, y ∉ ball (0 : EuclideanSpace ℝ (Fin d)) R₀ →
      ψMinus y ≤ a ∧ a ≤ ψPlus y) :
    IsOpenEvolution ν {x | 0 < u0 x} {x | 0 < ψMinus x} {x | 0 < ψPlus x}
      (fun t ↦ {x | 0 < barU ν ψMinus ψPlus u0 0 x t}) := by
  obtain ⟨_, hKa, hsol⟩ := barU_eq_underU_of_plateau hd ν hψm_lip hψp_lip hu0 hu0_plat hcompat
    hobs_ext
  obtain ⟨_, _, hini⟩ := prop_gconv_cor hd ν hψm_lip hψp_lip hu0 hcompat
  rw [isOpenEvolution_iff]
  refine ⟨by ext x; simp [(hini x).1], a, ψMinus, ψPlus, u0, barU ν ψMinus ψPlus u0 0,
    hψm_lip, hψp_lip, hu0, hu0_plat, fun x ↦ (hcompat x).1.trans (hcompat x).2,
    hKa, hsol, rfl, rfl, fun _ _ ↦ rfl⟩

/-- Level-set identification of the unique closed evolution `E` with `{x | 0 ≤ barU ... x t}` for
any admissible `(a, ψMinus, ψPlus, u0)` game data. -/
theorem isClosedEvolution_barU_nonneg {d : ℕ} (hd : 1 ≤ d) (ν : ℝ) {a : ℝ}
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm_lip : ∃ C, LipschitzWith C ψMinus) (hψp_lip : ∃ C, LipschitzWith C ψPlus)
    (hu0 : Continuous u0) (hu0_plat : InitialPlateau a u0)
    (hcompat : ∀ x, ψMinus x ≤ u0 x ∧ u0 x ≤ ψPlus x)
    (hobs_ext : ∃ R₀ > 0, ∀ y, y ∉ ball (0 : EuclideanSpace ℝ (Fin d)) R₀ →
      ψMinus y ≤ a ∧ a ≤ ψPlus y) :
    IsClosedEvolution ν {x | 0 ≤ u0 x} {x | 0 ≤ ψMinus x} {x | 0 ≤ ψPlus x}
      (fun t ↦ {x | 0 ≤ barU ν ψMinus ψPlus u0 0 x t}) := by
  obtain ⟨_, hKa, hsol⟩ := barU_eq_underU_of_plateau hd ν hψm_lip hψp_lip hu0 hu0_plat hcompat
    hobs_ext
  obtain ⟨_, _, hini⟩ := prop_gconv_cor hd ν hψm_lip hψp_lip hu0 hcompat
  rw [isClosedEvolution_iff]
  refine ⟨by ext x; simp [(hini x).1], a, ψMinus, ψPlus, u0, barU ν ψMinus ψPlus u0 0,
    hψm_lip, hψp_lip, hu0, hu0_plat, fun x ↦ (hcompat x).1.trans (hcompat x).2,
    hKa, hsol, rfl, rfl, fun _ _ ↦ rfl⟩

/-- Global existence of the open evolution `D` and closed evolution `E` (`def:evolution`,
Remark 2.3, `0_main.tex:381-397`) for any bounded open `D0 ⊆ ℝ^d` and open obstacles
`OMinus ⊆ D0 ⊆ OPlus`. -/
theorem exists_open_and_closed_evolution {d : ℕ} (hd : 1 ≤ d) (ν : ℝ)
    {D0 OMinus OPlus : Set (EuclideanSpace ℝ (Fin d))}
    (hD0_open : IsOpen D0) (hD0_bdd : IsBounded D0)
    (hOM_open : IsOpen OMinus) (hOP_open : IsOpen OPlus)
    (hOM_sub : OMinus ⊆ D0) (hOP_sup : D0 ⊆ OPlus) :
    (∃ D : ℝ → Set (EuclideanSpace ℝ (Fin d)), IsOpenEvolution ν D0 OMinus OPlus D) ∧
      (∃ E : ℝ → Set (EuclideanSpace ℝ (Fin d)),
        IsClosedEvolution ν (closure D0) (closure OMinus) (closure OPlus) E) := by
  obtain ⟨R₁, hR₁_sub⟩ := hD0_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  set R₀ := max R₁ 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R₁ 1)
  have hD0_ball : D0 ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) R₀ :=
    hR₁_sub.trans (ball_subset_ball (le_max_left R₁ 1))
  have ha : (-1 : ℝ) < 0 := by norm_num
  set ψMinus := signedDistPlateau (-1) OMinus
  set ψPlus := canonicalUpperObs (-1) R₀ OPlus
  set u0 := signedDistPlateau (-1) D0
  have hD0_u : D0 ≠ univ := by
    intro hu
    let e₀ : EuclideanSpace ℝ (Fin d) := R₀ • EuclideanSpace.single ⟨0, hd⟩ 1
    have he₀ : e₀ ∉ ball (0 : EuclideanSpace ℝ (Fin d)) R₀ := by
      simp [e₀, mem_ball, dist_eq_norm, norm_smul, Real.norm_of_nonneg hR₀_pos.le]
    exact he₀ (hD0_ball (hu ▸ mem_univ e₀))
  have hcompat : ∀ x, ψMinus x ≤ u0 x ∧ u0 x ≤ ψPlus x := fun x ↦
    ⟨signedDistPlateau_mono ha hOM_sub hD0_u x,
      signedDistPlateau_le_canonicalUpperObs hd ha hR₀_pos hD0_ball hOP_sup x⟩
  obtain ⟨_, R_om, hR_om, hom_ext⟩ :=
    initialPlateau_iff.mp (initialPlateau_signedDistPlateau ha (hD0_bdd.subset hOM_sub))
  have hobs_ext : ∃ R_ext > 0, ∀ y, y ∉ ball (0 : EuclideanSpace ℝ (Fin d)) R_ext →
      ψMinus y ≤ -1 ∧ -1 ≤ ψPlus y :=
    ⟨R_om, hR_om, fun y hy ↦ ⟨(hom_ext y hy).le, le_canonicalUpperObs ha R₀ OPlus y⟩⟩
  have hD := isOpenEvolution_barU_pos hd ν ⟨2, lipschitzWith_signedDistPlateau (-1) OMinus⟩
    ⟨2, lipschitzWith_canonicalUpperObs (-1) R₀ OPlus⟩ (continuous_signedDistPlateau (-1) D0)
    (initialPlateau_signedDistPlateau ha hD0_bdd) hcompat hobs_ext
  have hE := isClosedEvolution_barU_nonneg hd ν ⟨2, lipschitzWith_signedDistPlateau (-1) OMinus⟩
    ⟨2, lipschitzWith_canonicalUpperObs (-1) R₀ OPlus⟩ (continuous_signedDistPlateau (-1) D0)
    (initialPlateau_signedDistPlateau ha hD0_bdd) hcompat hobs_ext
  rw [setOf_pos_signedDistPlateau ha hD0_open, setOf_pos_signedDistPlateau ha hOM_open,
    setOf_pos_canonicalUpperObs ha hOP_open] at hD
  rw [setOf_nonneg_signedDistPlateau ha hD0_open, setOf_nonneg_signedDistPlateau ha hOM_open,
    setOf_nonneg_canonicalUpperObs ha hOP_open] at hE
  exact ⟨⟨_, hD⟩, ⟨_, hE⟩⟩

/-- Positive game-value lower bound along `ε → 0⁺` implies membership in the open evolution
`D t`. -/
theorem mem_openEvolution_of_eventually_gameValue_ge {d : ℕ} (hd : 1 ≤ d) (ν : ℝ) {a : ℝ}
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm_lip : ∃ C, LipschitzWith C ψMinus) (hψp_lip : ∃ C, LipschitzWith C ψPlus)
    (hu0 : Continuous u0) (hu0_plat : InitialPlateau a u0)
    (hcompat : ∀ x, ψMinus x ≤ u0 x ∧ u0 x ≤ ψPlus x)
    (hobs_ext : ∃ R₀ > 0, ∀ y, y ∉ ball (0 : EuclideanSpace ℝ (Fin d)) R₀ →
      ψMinus y ≤ a ∧ a ≤ ψPlus y)
    {D0 OMinus OPlus : Set (EuclideanSpace ℝ (Fin d))}
    (hD0 : D0 = {y | 0 < u0 y}) (hOM : OMinus = {y | 0 < ψMinus y})
    (hOP : OPlus = {y | 0 < ψPlus y}) {D : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpenEvolution ν D0 OMinus OPlus D) {x : EuclideanSpace ℝ (Fin d)} {t c : ℝ}
    (ht : 0 ≤ t) (hc : 0 < c)
    (hge : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c ≤ gameValue ν ψMinus ψPlus u0 0 x t ε) :
    x ∈ D t := by
  subst hD0 hOM hOP
  have hbar := isOpenEvolution_barU_pos hd ν hψm_lip hψp_lip hu0 hu0_plat hcompat hobs_ext
  rw [isOpenEvolution_unique hD hbar t ht]
  have hlim := gameValue_tendsto_pt hd ν hψm_lip hψp_lip hu0 hu0_plat hcompat hobs_ext x t
  exact hc.trans_le (ge_of_tendsto hlim hge)

/-- Positive game-value lower bound along any sequence `ε_n → 0⁺` implies `x ∈ D t`
(covering dyadic subsequences `ε_n = 2⁻ⁿ ε₀` as in `prop:squareBoxes`). -/
theorem mem_openEvolution_of_seq_gameValue_ge {d : ℕ} (hd : 1 ≤ d) (ν : ℝ) {a : ℝ}
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm_lip : ∃ C, LipschitzWith C ψMinus) (hψp_lip : ∃ C, LipschitzWith C ψPlus)
    (hu0 : Continuous u0) (hu0_plat : InitialPlateau a u0)
    (hcompat : ∀ x, ψMinus x ≤ u0 x ∧ u0 x ≤ ψPlus x)
    (hobs_ext : ∃ R₀ > 0, ∀ y, y ∉ ball (0 : EuclideanSpace ℝ (Fin d)) R₀ →
      ψMinus y ≤ a ∧ a ≤ ψPlus y)
    {D0 OMinus OPlus : Set (EuclideanSpace ℝ (Fin d))}
    (hD0 : D0 = {y | 0 < u0 y}) (hOM : OMinus = {y | 0 < ψMinus y})
    (hOP : OPlus = {y | 0 < ψPlus y}) {D : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpenEvolution ν D0 OMinus OPlus D) {x : EuclideanSpace ℝ (Fin d)} {t c : ℝ}
    (ht : 0 ≤ t) (hc : 0 < c) {εSeq : ℕ → ℝ} (hε_pos : ∀ n, 0 < εSeq n)
    (hε_lim : Tendsto εSeq atTop (𝓝 0))
    (hge : ∀ n, c ≤ gameValue ν ψMinus ψPlus u0 0 x t (εSeq n)) :
    x ∈ D t := by
  subst hD0 hOM hOP
  have hbar := isOpenEvolution_barU_pos hd ν hψm_lip hψp_lip hu0 hu0_plat hcompat hobs_ext
  rw [isOpenEvolution_unique hD hbar t ht]
  have hε_gt : Tendsto εSeq atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim, Eventually.of_forall hε_pos⟩
  have hlim := (gameValue_tendsto_pt hd ν hψm_lip hψp_lip hu0 hu0_plat hcompat hobs_ext x t).comp
    hε_gt
  exact hc.trans_le (ge_of_tendsto hlim (Eventually.of_forall hge))

/-- Negative game-value upper bound along `ε → 0⁺` implies exclusion from the closed evolution
`x ∉ E t`. -/
theorem notMem_closedEvolution_of_eventually_gameValue_le {d : ℕ} (hd : 1 ≤ d) (ν : ℝ) {a : ℝ}
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm_lip : ∃ C, LipschitzWith C ψMinus) (hψp_lip : ∃ C, LipschitzWith C ψPlus)
    (hu0 : Continuous u0) (hu0_plat : InitialPlateau a u0)
    (hcompat : ∀ x, ψMinus x ≤ u0 x ∧ u0 x ≤ ψPlus x)
    (hobs_ext : ∃ R₀ > 0, ∀ y, y ∉ ball (0 : EuclideanSpace ℝ (Fin d)) R₀ →
      ψMinus y ≤ a ∧ a ≤ ψPlus y)
    {E0 CMinus CPlus : Set (EuclideanSpace ℝ (Fin d))}
    (hE0 : E0 = {y | 0 ≤ u0 y}) (hCM : CMinus = {y | 0 ≤ ψMinus y})
    (hCP : CPlus = {y | 0 ≤ ψPlus y}) {E : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsClosedEvolution ν E0 CMinus CPlus E) {x : EuclideanSpace ℝ (Fin d)} {t c : ℝ}
    (ht : 0 ≤ t) (hc : c < 0)
    (hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), gameValue ν ψMinus ψPlus u0 0 x t ε ≤ c) :
    x ∉ E t := by
  subst hE0 hCM hCP
  have hbar := isClosedEvolution_barU_nonneg hd ν hψm_lip hψp_lip hu0 hu0_plat hcompat hobs_ext
  rw [isClosedEvolution_unique hE hbar t ht]
  have hlim := gameValue_tendsto_pt hd ν hψm_lip hψp_lip hu0 hu0_plat hcompat hobs_ext x t
  exact not_le.mpr ((le_of_tendsto hlim hle).trans_lt hc)

/-- Negative game-value upper bound along any sequence `ε_n → 0⁺` implies `x ∉ E t`. -/
theorem notMem_closedEvolution_of_seq_gameValue_le {d : ℕ} (hd : 1 ≤ d) (ν : ℝ) {a : ℝ}
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm_lip : ∃ C, LipschitzWith C ψMinus) (hψp_lip : ∃ C, LipschitzWith C ψPlus)
    (hu0 : Continuous u0) (hu0_plat : InitialPlateau a u0)
    (hcompat : ∀ x, ψMinus x ≤ u0 x ∧ u0 x ≤ ψPlus x)
    (hobs_ext : ∃ R₀ > 0, ∀ y, y ∉ ball (0 : EuclideanSpace ℝ (Fin d)) R₀ →
      ψMinus y ≤ a ∧ a ≤ ψPlus y)
    {E0 CMinus CPlus : Set (EuclideanSpace ℝ (Fin d))}
    (hE0 : E0 = {y | 0 ≤ u0 y}) (hCM : CMinus = {y | 0 ≤ ψMinus y})
    (hCP : CPlus = {y | 0 ≤ ψPlus y}) {E : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsClosedEvolution ν E0 CMinus CPlus E) {x : EuclideanSpace ℝ (Fin d)} {t c : ℝ}
    (ht : 0 ≤ t) (hc : c < 0) {εSeq : ℕ → ℝ} (hε_pos : ∀ n, 0 < εSeq n)
    (hε_lim : Tendsto εSeq atTop (𝓝 0))
    (hle : ∀ n, gameValue ν ψMinus ψPlus u0 0 x t (εSeq n) ≤ c) :
    x ∉ E t := by
  subst hE0 hCM hCP
  have hbar := isClosedEvolution_barU_nonneg hd ν hψm_lip hψp_lip hu0 hu0_plat hcompat hobs_ext
  rw [isClosedEvolution_unique hE hbar t ht]
  have hε_gt : Tendsto εSeq atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim, Eventually.of_forall hε_pos⟩
  have hlim := (gameValue_tendsto_pt hd ν hψm_lip hψp_lip hu0 hu0_plat hcompat hobs_ext x t).comp
    hε_gt
  exact not_le.mpr ((le_of_tendsto hlim (Eventually.of_forall hle)).trans_lt hc)

end Papers.arxiv_2403_00358
