module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstić, Tamer Başar, "Sliding-Mode Nash Equilibrium Seeking for a
   Quadratic Duopoly Game", arXiv:2405.15762, https://arxiv.org/abs/2405.15762. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15762.Defs
public import Papers.arxiv_2405_15762.NashEquilibrium
public import Papers.arxiv_2405_15762.DemodulationAveraging
public import Papers.arxiv_2405_15762.AverageStability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Non-Average Analysis and Unfiltered Relay Counterexample

This module formalizes the non-average convergence analysis of Section III (Theorem 1 Part II,
Eq. (73) and proof equations on lines 570–591) of Rodrigues–Oliveira–Krstić–Başar
(`arXiv:2405.15762`), together with genuine-carrier counterexamples to the unfiltered relay loop
(Discrepancy 3). The unconditional moving-average sliding-mode repair and its global Filippov
existence proof live in `Papers.arxiv_2405_15762.MovingAverageRepair`.

## Main declarations

- `Papers.arxiv_2405_15762.probingSignal_zero_time`, `ditherAmp_nonneg`,
  `norm_probingSignal_le`: Euclidean norm bound `‖S(t)‖ ≤ √(a₁² + a₂²)` for the sinusoidal dither.
- `Papers.arxiv_2405_15762.theorem1_nonaverage_of_averaging_bound`: exact Theorem 1 Part II
  piecewise bound (Eq. (73)) with `M_θ = ‖H⁻¹‖ ‖H‖` and `m = ‖H⁻¹‖ α₀` from an `O(1 / ω)`
  averaging-proximity bound.
- `Papers.arxiv_2405_15762.counterexampleGame`, `counterexampleParams`, `triangleWave`,
  `counterexampleThetaTilde`, `counterexampleThetaTilde_solves_exact_and_lin`,
  `counterexample_violates_theorem1_bound`: strictly concave quadratic duopoly game satisfying
  Assumption 1 whose exact unfiltered relay trajectory (for both full and linearized demodulated
  estimates) locks to a periodic triangle wave and violates any `O(a + 1 / ω)` ultimate bound.
- `Papers.arxiv_2405_15762.counterexampleGameZero`, `counterexampleThetaTildeZero`,
  `counterexampleThetaTildeZero_solves_exact`, `not_theorem1_unfiltered_bound`: coupled duopoly
  game with `c₁ = c₂ = 0`, `J₁(θ*) = J₂(θ*) = 0`, and nonzero off-diagonal couplings refuting
  the unfiltered relay convergence claim in Theorem 1 Part II.

## Source correspondence

- `VSS_2024_SMC-NES_v10.tex`:
  - Section III, Theorem 1 (Eq. (73), lines 491–498 and 570–591):
    `probingSignal_zero_time`, `norm_probingSignal_le`, `theorem1_nonaverage_of_averaging_bound`.
  - Discrepancy 3 (counterexamples to unfiltered relay loop):
    `counterexampleGame`, `counterexampleThetaTilde_solves_exact_and_lin`,
    `counterexample_violates_theorem1_bound`, `counterexampleGameZero`,
    `counterexampleThetaTildeZero_solves_exact`, `not_theorem1_unfiltered_bound`.
-/

namespace Papers.arxiv_2405_15762

public section

open Filter MeasureTheory intervalIntegral Set
open scoped InnerProductSpace NNReal Topology

/-! ## 1. Probing Signal Bounds -/

/-- At `t = 0`, the sinusoidal probing signal vanishes: `S(0) = 0`. -/
@[simp]
theorem probingSignal_zero_time (p : NESParams) : p.probingSignal 0 = 0 := by
  ext i
  match i with
  | 0 => simp [NESParams.probingSignal_zero]
  | 1 => simp [NESParams.probingSignal_one]

/-- The Euclidean dither amplitude `√(a₁² + a₂²)` is nonnegative. -/
theorem ditherAmp_nonneg (p : NESParams) : 0 ≤ p.ditherAmp := by
  rw [NESParams.ditherAmp_def]
  exact Real.sqrt_nonneg _

/-- Uniform Euclidean norm bound on the sinusoidal probing signal:
`‖S(t)‖ ≤ √(a₁² + a₂²) = p.ditherAmp` for all `t ∈ ℝ`. -/
theorem norm_probingSignal_le (p : NESParams) (t : ℝ) :
    ‖WithLp.toLp 2 (p.probingSignal t)‖ ≤ p.ditherAmp := by
  rw [EuclideanSpace.norm_eq, NESParams.ditherAmp_def]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_two]
  simp only [NESParams.probingSignal_zero, NESParams.probingSignal_one,
    Real.norm_eq_abs, sq_abs]
  have hs1 : Real.sin (p.ω₁ * t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hs2 : Real.sin (p.ω₂ * t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  nlinarith [sq_nonneg p.a₁, sq_nonneg p.a₂]

/-! ## 2. Theorem 1 Part II — Averaging-Proximity Bridge -/

/-- **Theorem 1 Part II (averaging-proximity bridge)**: given any Filippov solution `G` of the
average system under Assumption 1 and any non-average error trajectory `θ̃` starting at `H⁻¹ G₀`
and staying within `Cω / ω` of the average trajectory `H⁻¹ G(t)` for all `t ≥ 0` (line 572), the
applied strategy `θ(t) = θ* + θ̃(t) + S(t)` satisfies the exact piecewise finite-time bound
Eq. (73) with `M_θ = ‖H⁻¹‖ ‖H‖` and `m = ‖H⁻¹‖ α₀ > 0`. -/
theorem theorem1_nonaverage_of_averaging_bound {g : DuopolyGame} {p : NESParams}
    (hA1 : Assumption1 g p.K₁ p.K₂)
    {G₀ : EuclideanSpace ℝ (Fin 2)} {G : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hG : ODE.IsAutFilippovSol (avgSetFieldOrig g p.K₁ p.K₂) G₀ G)
    {θTilde : ℝ → EuclideanSpace ℝ (Fin 2)} (hinit : θTilde 0 = hessianInvCLM g G₀)
    {Cω : ℝ} (hprox : ∀ t ≥ 0, ‖θTilde t - hessianInvCLM g (G t)‖ ≤ Cω / p.ω) :
    let θ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 g.nashEquilibrium + θTilde t + WithLp.toLp 2 (p.probingSignal t)
    let t_s := ODE.trajSettlingTime G
    let M_θ := ‖hessianInvCLM g‖ * ‖hessianCLM g‖
    let m := ‖hessianInvCLM g‖ * alpha0 g p.K₁ p.K₂
    (0 ≤ t_s ∧ t_s ≤ ‖G₀‖ / alpha0 g p.K₁ p.K₂) ∧
    (G₀ ≠ 0 → 0 < t_s) ∧
    0 < m ∧
    ∀ t ≥ 0, ‖θ t - WithLp.toLp 2 g.nashEquilibrium‖ ≤
      p.ditherAmp + Cω / p.ω +
        if t < t_s then M_θ * ‖θ 0 - WithLp.toLp 2 g.nashEquilibrium‖ - m * t else 0 := by
  intro θ t_s M_θ m
  obtain ⟨hts_bounds, hts_pos, hm_pos, _, _, hθ_Ico, hθ_zero⟩ :=
    avg_finiteTime_sliding_orig hA1 hG
  refine ⟨hts_bounds, hts_pos, hm_pos, fun t ht ↦ ?_⟩
  have hθ0 : θ 0 - WithLp.toLp 2 g.nashEquilibrium = hessianInvCLM g (G 0) := by
    simp only [θ, probingSignal_zero_time, WithLp.toLp_zero, add_zero, add_sub_cancel_left,
      hinit, hG.init]
  have hdiff : θ t - WithLp.toLp 2 g.nashEquilibrium =
      (θTilde t - hessianInvCLM g (G t)) + hessianInvCLM g (G t) +
        WithLp.toLp 2 (p.probingSignal t) := by
    simp only [θ]
    abel
  have htri : ‖θ t - WithLp.toLp 2 g.nashEquilibrium‖ ≤
      ‖θTilde t - hessianInvCLM g (G t)‖ + ‖hessianInvCLM g (G t)‖ +
        ‖WithLp.toLp 2 (p.probingSignal t)‖ := by
    rw [hdiff]
    linarith [norm_add_le (θTilde t - hessianInvCLM g (G t) + hessianInvCLM g (G t))
        (WithLp.toLp 2 (p.probingSignal t)),
      norm_add_le (θTilde t - hessianInvCLM g (G t)) (hessianInvCLM g (G t))]
  have hS : ‖WithLp.toLp 2 (p.probingSignal t)‖ ≤ p.ditherAmp := norm_probingSignal_le p t
  have hP : ‖θTilde t - hessianInvCLM g (G t)‖ ≤ Cω / p.ω := hprox t ht
  split_ifs with hlt
  · have havg := hθ_Ico t ⟨ht, hlt⟩
    dsimp only at havg
    rw [← hθ0] at havg
    linarith
  · push Not at hlt
    have hzero : hessianInvCLM g (G t) = 0 := hθ_zero t hlt
    have hzn : ‖hessianInvCLM g (G t)‖ = 0 := by rw [hzero, norm_zero]
    linarith

/-! ## 3. Counterexample to the Unfiltered Non-Average System (Discrepancy 3) -/

/-- Strictly concave diagonal quadratic duopoly game `J₁(θ) = -θ₁²/2 + 4`, `J₂(θ) = -θ₂²/2 + 4`
with `H = -I₂`, `h = 0`, `θ* = 0`, and strictly positive equilibrium payoffs `Jᵢ(θ*) = 4`. -/
def counterexampleGame : DuopolyGame :=
  { h11₁ := -1, h22₁ := 0, h12₁ := 0, lin1₁ := 0, lin2₁ := 0, c₁ := 4,
    h11₂ := 0, h22₂ := -1, h21₂ := 0, lin1₂ := 0, lin2₂ := 0, c₂ := 4 }

/-- Definitional unfolding of `counterexampleGame`. -/
theorem counterexampleGame_def :
    counterexampleGame =
      { h11₁ := -1, h22₁ := 0, h12₁ := 0, lin1₁ := 0, lin2₁ := 0, c₁ := 4,
        h11₂ := 0, h22₂ := -1, h21₂ := 0, lin1₂ := 0, lin2₂ := 0, c₂ := 4 } := by rfl

/-- NES parameters for `counterexampleGame` with `a₁ = a₂ = a`, `ω₁' = 2`, `ω₂' = 1`,
`K₁ = K₂ = 1`. -/
def counterexampleParams (a ω : ℝ) : NESParams :=
  { a₁ := a, a₂ := a, ω := ω, ω₁' := 2, ω₂' := 1, K₁ := 1, K₂ := 1 }

/-- Definitional unfolding of `counterexampleParams`. -/
theorem counterexampleParams_def (a ω : ℝ) :
    counterexampleParams a ω =
      { a₁ := a, a₂ := a, ω := ω, ω₁' := 2, ω₂' := 1, K₁ := 1, K₂ := 1 } := by rfl

/-- `counterexampleGame` is strictly concave in each player's own action. -/
theorem counterexampleGame_isStrictlyConcaveSelf :
    counterexampleGame.IsStrictlyConcaveSelf :=
  DuopolyGame.isStrictlyConcaveSelf_iff.mpr ⟨by norm_num [counterexampleGame_def],
    by norm_num [counterexampleGame_def]⟩

/-- `counterexampleGame` satisfies Assumption 1 with unit gains `K₁ = K₂ = 1`. -/
theorem counterexampleGame_assumption1 : Assumption1 counterexampleGame 1 1 := by
  rw [assumption1_iff, Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos]
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · match i with
    | 0 =>
      rw [← alpha1_def, alpha1_eq]
      norm_num [counterexampleGame_def]
    | 1 =>
      rw [← alpha2_def, alpha2_eq]
      norm_num [counterexampleGame_def]
  · simp [counterexampleGame_def]
  · simp [counterexampleGame_def]

/-- The unique Nash equilibrium of `counterexampleGame` is `θ* = 0`. -/
theorem counterexampleGame_nashEquilibrium : counterexampleGame.nashEquilibrium = 0 := by
  have hne : counterexampleGame.pseudogradient 0 = 0 := by
    ext i
    match i with
    | 0 => simp [counterexampleGame_def]
    | 1 => simp [counterexampleGame_def]
  have his : GameTheory.IsNashEquilibrium counterexampleGame.payoff 0 :=
    (isNashEquilibrium_iff_pseudogradient_eq_zero counterexampleGame_isStrictlyConcaveSelf 0).mpr
      hne
  exact (eq_nashEquilibrium_of_isNashEquilibrium counterexampleGame_isStrictlyConcaveSelf
    counterexampleGame_assumption1.isUnit_hessian his).symm

/-- For every `ω > 0`, `T = 2π / ω` is a common period of `counterexampleParams a ω`. -/
theorem counterexampleParams_hasCommonPeriod (a : ℝ) {ω : ℝ} (hω : 0 < ω) :
    HasCommonPeriod (counterexampleParams a ω) (2 * Real.pi / ω) := by
  refine hasCommonPeriod_iff.mpr ⟨div_pos (by positivity) hω, 2, 1, by norm_num, by norm_num,
    by norm_num, ?_, ?_⟩
  · simp only [NESParams.ω₁_apply, counterexampleParams_def, Nat.cast_ofNat]
    field_simp [hω.ne']
  · simp only [NESParams.ω₂_apply, counterexampleParams_def, Nat.cast_one]
    field_simp [hω.ne']

/-- Periodic triangle wave `∫₀ᵗ sgn(sin(ω₀ s)) ds`. -/
noncomputable def triangleWave (ω₀ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ODE.scalarSgn (Real.sin (ω₀ * s))

/-- Definitional unfolding of `triangleWave`. -/
theorem triangleWave_def (ω₀ t : ℝ) :
    triangleWave ω₀ t = ∫ s in (0 : ℝ)..t, ODE.scalarSgn (Real.sin (ω₀ * s)) := by rfl

private lemma measurable_scalarSgn : Measurable ODE.scalarSgn := by
  have h : ODE.scalarSgn = fun x : ℝ ↦ if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0 := by
    funext x
    exact ODE.scalarSgn_def x
  rw [h]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

private lemma intervalIntegrable_sgn_sin (ω₀ a b : ℝ) :
    IntervalIntegrable (fun s ↦ ODE.scalarSgn (Real.sin (ω₀ * s))) volume a b := by
  have hm : Measurable (fun s ↦ ODE.scalarSgn (Real.sin (ω₀ * s))) :=
    measurable_scalarSgn.comp (Real.continuous_sin.measurable.comp
      (continuous_const.mul continuous_id).measurable)
  refine IntervalIntegrable.mono_fun' (g := fun _ : ℝ ↦ (1 : ℝ)) intervalIntegrable_const
    hm.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  simpa [Real.norm_eq_abs] using ODE.abs_scalarSgn_le_one (Real.sin (ω₀ * s))

private lemma integral_sgn_sin_zero_to_le_half {ω₀ r : ℝ} (hω₀ : 0 < ω₀)
    (hr0 : 0 ≤ r) (hr : r ≤ Real.pi / ω₀) :
    ∫ s in (0 : ℝ)..r, ODE.scalarSgn (Real.sin (ω₀ * s)) = r := by
  have hcongr : ∫ s in (0 : ℝ)..r, ODE.scalarSgn (Real.sin (ω₀ * s)) =
      ∫ _ in (0 : ℝ)..r, (1 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    have hpt : ∀ᵐ s ∂volume, s ≠ r := by
      rw [ae_iff]
      simp [measure_singleton]
    filter_upwards [hpt] with s hne hs
    rw [Set.uIoc_of_le hr0] at hs
    have hs_lt : s < r := lt_of_le_of_ne hs.2 hne
    have h1 : 0 < ω₀ * s := mul_pos hω₀ hs.1
    have h2 : ω₀ * s < Real.pi := by
      have hlt : s < Real.pi / ω₀ := lt_of_lt_of_le hs_lt hr
      have := (lt_div_iff₀ hω₀).mp hlt
      linarith
    exact ODE.scalarSgn_of_pos (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma integral_sgn_sin_half_to_full {ω₀ r : ℝ} (hω₀ : 0 < ω₀)
    (hr1 : Real.pi / ω₀ ≤ r) (hr2 : r ≤ 2 * Real.pi / ω₀) :
    ∫ s in (Real.pi / ω₀)..r, ODE.scalarSgn (Real.sin (ω₀ * s)) = -(r - Real.pi / ω₀) := by
  have hcongr : ∫ s in (Real.pi / ω₀)..r, ODE.scalarSgn (Real.sin (ω₀ * s)) =
      ∫ _ in (Real.pi / ω₀)..r, (-1 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    have hpt : ∀ᵐ s ∂volume, s ≠ r := by
      rw [ae_iff]
      simp [measure_singleton]
    filter_upwards [hpt] with s hne hs
    rw [Set.uIoc_of_le hr1] at hs
    have hs_lt : s < r := lt_of_le_of_ne hs.2 hne
    have h1 : Real.pi < ω₀ * s := by
      have := (div_lt_iff₀ hω₀).mp hs.1
      linarith
    have h2 : ω₀ * s < 2 * Real.pi := by
      have hlt : s < 2 * Real.pi / ω₀ := lt_of_lt_of_le hs_lt hr2
      have := (lt_div_iff₀ hω₀).mp hlt
      linarith
    have hneg : Real.sin (ω₀ * s) < 0 := by
      have hshift : Real.sin (ω₀ * s) = -Real.sin (ω₀ * s - Real.pi) := by
        rw [Real.sin_sub_pi, neg_neg]
      rw [hshift]
      have hpos : 0 < Real.sin (ω₀ * s - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
    exact ODE.scalarSgn_of_neg hneg
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The triangle wave stays strictly within `[0, π / ω₀]` for all `t ≥ 0`. -/
theorem triangleWave_bounds {ω₀ t : ℝ} (hω₀ : 0 < ω₀) (ht : 0 ≤ t) :
    0 ≤ triangleWave ω₀ t ∧ triangleWave ω₀ t ≤ Real.pi / ω₀ := by
  set P : ℝ := Real.pi / ω₀
  have hP_pos : 0 < P := div_pos Real.pi_pos hω₀
  have h2P_pos : 0 < 2 * P := by linarith
  have hper : ∀ s : ℝ, ODE.scalarSgn (Real.sin (ω₀ * (s + 2 * P))) =
      ODE.scalarSgn (Real.sin (ω₀ * s)) := fun s ↦ by
    have harg : ω₀ * (s + 2 * P) = ω₀ * s + 2 * Real.pi := by
      simp only [P]
      field_simp [hω₀.ne']
    rw [harg, Real.sin_add_two_pi]
  have hfull : ∫ s in (0 : ℝ)..(2 * P), ODE.scalarSgn (Real.sin (ω₀ * s)) = 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sgn_sin ω₀ 0 P) (intervalIntegrable_sgn_sin ω₀ P (2 * P))]
    have h1 := integral_sgn_sin_zero_to_le_half hω₀ hP_pos.le le_rfl
    have h2 := integral_sgn_sin_half_to_full hω₀ (r := 2 * P) (by linarith)
      (by simp only [P]; ring_nf; exact le_rfl)
    rw [h1, h2]
    ring
  have hper_nat : ∀ n : ℕ, ∀ s : ℝ,
      ODE.scalarSgn (Real.sin (ω₀ * (s + n * (2 * P)))) =
        ODE.scalarSgn (Real.sin (ω₀ * s)) := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      have harg : s + ((k + 1 : ℕ) : ℝ) * (2 * P) = (s + k * (2 * P)) + 2 * P := by
        push_cast; ring
      rw [harg, hper, ih]
  have hnat_zero : ∀ n : ℕ,
      ∫ s in (0 : ℝ)..((n : ℝ) * (2 * P)), ODE.scalarSgn (Real.sin (ω₀ * s)) = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have harg : ((k + 1 : ℕ) : ℝ) * (2 * P) = (k : ℝ) * (2 * P) + 2 * P := by push_cast; ring
      rw [harg, ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sgn_sin ω₀ 0 ((k : ℝ) * (2 * P)))
        (intervalIntegrable_sgn_sin ω₀ ((k : ℝ) * (2 * P)) ((k : ℝ) * (2 * P) + 2 * P)),
        ih, zero_add]
      have hshift := intervalIntegral.integral_comp_add_right
        (f := fun s ↦ ODE.scalarSgn (Real.sin (ω₀ * s))) ((k : ℝ) * (2 * P))
        (a := 0) (b := 2 * P)
      simp only [zero_add] at hshift
      have hfun : (fun x ↦ ODE.scalarSgn (Real.sin (ω₀ * (x + (k : ℝ) * (2 * P))))) =
          fun x ↦ ODE.scalarSgn (Real.sin (ω₀ * x)) := funext fun x ↦ hper_nat k x
      rw [hfun, hfull] at hshift
      have hcomm : (k : ℝ) * (2 * P) + 2 * P = 2 * P + (k : ℝ) * (2 * P) := add_comm _ _
      rw [hcomm, ← hshift]
  set n : ℕ := Nat.floor (t / (2 * P))
  set r : ℝ := t - (n : ℝ) * (2 * P)
  have hr0 : 0 ≤ r := by
    have hfl : (n : ℝ) ≤ t / (2 * P) := Nat.floor_le (div_nonneg ht h2P_pos.le)
    have : (n : ℝ) * (2 * P) ≤ t := (le_div_iff₀ h2P_pos).mp hfl
    linarith
  have hr2 : r < 2 * P := by
    have hfl : t / (2 * P) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have : t < ((n : ℝ) + 1) * (2 * P) := (div_lt_iff₀ h2P_pos).mp hfl
    linarith
  have ht_eq : t = (n : ℝ) * (2 * P) + r := by simp [r]
  have htw : triangleWave ω₀ t = ∫ s in (0 : ℝ)..r, ODE.scalarSgn (Real.sin (ω₀ * s)) := by
    rw [triangleWave_def, ht_eq, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sgn_sin ω₀ 0 ((n : ℝ) * (2 * P)))
      (intervalIntegrable_sgn_sin ω₀ ((n : ℝ) * (2 * P)) ((n : ℝ) * (2 * P) + r)),
      hnat_zero n, zero_add]
    have hshift := intervalIntegral.integral_comp_add_right
      (f := fun s ↦ ODE.scalarSgn (Real.sin (ω₀ * s))) ((n : ℝ) * (2 * P)) (a := 0) (b := r)
    simp only [zero_add] at hshift
    have hfun : (fun x ↦ ODE.scalarSgn (Real.sin (ω₀ * (x + (n : ℝ) * (2 * P))))) =
        fun x ↦ ODE.scalarSgn (Real.sin (ω₀ * x)) := funext fun x ↦ hper_nat n x
    rw [hfun] at hshift
    have hcomm : (n : ℝ) * (2 * P) + r = r + (n : ℝ) * (2 * P) := add_comm _ _
    rw [hcomm, ← hshift]
  rw [htw]
  by_cases hrP : r ≤ P
  · rw [integral_sgn_sin_zero_to_le_half hω₀ hr0 hrP]
    exact ⟨hr0, hrP⟩
  · push Not at hrP
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sgn_sin ω₀ 0 P) (intervalIntegrable_sgn_sin ω₀ P r),
      integral_sgn_sin_zero_to_le_half hω₀ hP_pos.le le_rfl,
      integral_sgn_sin_half_to_full hω₀ hrP.le
        (by linarith [show 2 * P = 2 * Real.pi / ω₀ by simp only [P]; ring])]
    constructor <;> linarith

/-- `triangleWave ω₀` is absolutely continuous on `[0, T]` with a.e. derivative
`sgn(sin(ω₀ t))`. -/
theorem triangleWave_ac (ω₀ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ODE.IsAbsolutelyContinuousOn (triangleWave ω₀) 0 T ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        HasDerivAt (triangleWave ω₀) (ODE.scalarSgn (Real.sin (ω₀ * t))) t := by
  have hint := intervalIntegrable_sgn_sin ω₀ 0 T
  have hrep : ∀ t ∈ Set.Icc 0 T,
      triangleWave ω₀ t = triangleWave ω₀ 0 + ∫ s in (0 : ℝ)..t,
        ODE.scalarSgn (Real.sin (ω₀ * s)) := fun t _ ↦ by
    simp [triangleWave_def]
  exact ⟨ODE.isAbsolutelyContinuousOn_iff.mpr ⟨_, hint, hrep⟩,
    ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT hint hrep⟩

/-- Explicit locked triangle-wave parameter-error trajectory
`θ̃(t) = (1 + triangleWave (2ω) t, 1 + triangleWave ω t)` for `counterexampleGame`. -/
noncomputable def counterexampleThetaTilde (ω t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 + triangleWave (2 * ω) t, 1 + triangleWave ω t]

/-- Definitional unfolding of `counterexampleThetaTilde`. -/
theorem counterexampleThetaTilde_def (ω t : ℝ) :
    counterexampleThetaTilde ω t =
      WithLp.toLp 2 ![1 + triangleWave (2 * ω) t, 1 + triangleWave ω t] := by rfl

private lemma scalarSgn_mul_pos_right {x y : ℝ} (hy : 0 < y) :
    ODE.scalarSgn (x * y) = ODE.scalarSgn x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ODE.scalarSgn_of_neg hx, ODE.scalarSgn_of_neg (mul_neg_of_neg_of_pos hx hy)]
  · simp
  · rw [ODE.scalarSgn_of_pos hx, ODE.scalarSgn_of_pos (mul_pos hx hy)]

/-- For any `a ∈ (0, 1/4]` and `ω ≥ 10`, the explicit trajectory `counterexampleThetaTilde ω` is
locally absolutely continuous and solves BOTH the exact unfiltered relay system
`θ̃ᵢ' = Kᵢ sgn(Ĝᵢ)` and the linearized unfiltered relay system `θ̃ᵢ' = Kᵢ sgn(Ĝᵢˡⁱⁿ)` a.e. -/
theorem counterexampleThetaTilde_solves_exact_and_lin {a ω : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1 / 4) (hω : 10 ≤ ω) :
    ∀ T > 0,
      ODE.IsAbsolutelyContinuousOn (counterexampleThetaTilde ω) 0 T ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ∀ i : Fin 2,
        deriv (fun s ↦ (counterexampleThetaTilde ω s).ofLp i) t =
          ![(counterexampleParams a ω).K₁, (counterexampleParams a ω).K₂] i *
            ODE.scalarSgn (pseudoGradEst counterexampleGame (counterexampleParams a ω) t
              ((counterexampleThetaTilde ω t).ofLp) i) ∧
        deriv (fun s ↦ (counterexampleThetaTilde ω s).ofLp i) t =
          ![(counterexampleParams a ω).K₁, (counterexampleParams a ω).K₂] i *
            ODE.scalarSgn (pseudoGradEstLin counterexampleGame (counterexampleParams a ω) 0 t
              ((counterexampleThetaTilde ω t).ofLp) i) := by
  have hω_pos : 0 < ω := by linarith
  have h2ω_pos : 0 < 2 * ω := by linarith
  have hpi_le : Real.pi < 4 := Real.pi_lt_four
  intro T hT
  set v : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ WithLp.toLp 2 ![ODE.scalarSgn (Real.sin (2 * ω * s)),
      ODE.scalarSgn (Real.sin (ω * s))]
  have hv_int : IntervalIntegrable v volume 0 T := by
    have hm0 : Measurable (fun s ↦ ODE.scalarSgn (Real.sin (2 * ω * s))) :=
      measurable_scalarSgn.comp (Real.continuous_sin.measurable.comp
        (continuous_const.mul continuous_id).measurable)
    have hm1 : Measurable (fun s ↦ ODE.scalarSgn (Real.sin (ω * s))) :=
      measurable_scalarSgn.comp (Real.continuous_sin.measurable.comp
        (continuous_const.mul continuous_id).measurable)
    have hm_pi : Measurable (fun s : ℝ ↦
        ![ODE.scalarSgn (Real.sin (2 * ω * s)), ODE.scalarSgn (Real.sin (ω * s))]) := by
      rw [measurable_pi_iff]
      intro i
      match i with
      | 0 => exact hm0
      | 1 => exact hm1
    have hm_v : AEStronglyMeasurable v (volume.restrict (Set.uIoc 0 T)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_aestronglyMeasurable
        hm_pi.aestronglyMeasurable
    refine IntervalIntegrable.mono_fun' (g := fun _ : ℝ ↦ Real.sqrt 2) intervalIntegrable_const
      hm_v (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    apply Real.sqrt_le_sqrt
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    have h0 : |ODE.scalarSgn (Real.sin (2 * ω * s))| ≤ 1 := ODE.abs_scalarSgn_le_one _
    have h1 : |ODE.scalarSgn (Real.sin (ω * s))| ≤ 1 := ODE.abs_scalarSgn_le_one _
    nlinarith [abs_nonneg (ODE.scalarSgn (Real.sin (2 * ω * s))),
      abs_nonneg (ODE.scalarSgn (Real.sin (ω * s))),
      sq_abs (ODE.scalarSgn (Real.sin (2 * ω * s))),
      sq_abs (ODE.scalarSgn (Real.sin (ω * s)))]
  have hv_rep : ∀ t ∈ Set.Icc 0 T,
      counterexampleThetaTilde ω t = counterexampleThetaTilde ω 0 + ∫ s in (0 : ℝ)..t, v s := by
    intro t ht
    apply PiLp.ext
    intro i
    have hcomm := (EuclideanSpace.proj i).intervalIntegral_comp_comm
      (hv_int.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ht)))
    change (EuclideanSpace.proj i) (counterexampleThetaTilde ω t) =
      (EuclideanSpace.proj i) (counterexampleThetaTilde ω 0 + ∫ s in (0 : ℝ)..t, v s)
    rw [map_add, ← hcomm]
    match i with
    | 0 =>
      simp [counterexampleThetaTilde_def, triangleWave_def, v]
    | 1 =>
      simp [counterexampleThetaTilde_def, triangleWave_def, v]
  refine ⟨ODE.isAbsolutelyContinuousOn_iff.mpr ⟨v, hv_int, hv_rep⟩, ?_⟩
  have htw1 := (triangleWave_ac (2 * ω) hT.le).2
  have htw2 := (triangleWave_ac ω hT.le).2
  filter_upwards [htw1, htw2, ae_restrict_mem measurableSet_Icc] with t hd1 hd2 ht
  have hb1 := triangleWave_bounds h2ω_pos ht.1
  have hb2 := triangleWave_bounds hω_pos ht.1
  have hpi_ω : Real.pi / ω ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hω_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hpi_2ω : Real.pi / (2 * ω) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ h2ω_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hθ0_lo : 1 ≤ 1 + triangleWave (2 * ω) t := by linarith [hb1.1]
  have hθ0_hi : 1 + triangleWave (2 * ω) t ≤ 3 / 2 := by linarith [hb1.2, hpi_2ω]
  have hθ1_lo : 1 ≤ 1 + triangleWave ω t := by linarith [hb2.1]
  have hθ1_hi : 1 + triangleWave ω t ≤ 3 / 2 := by linarith [hb2.2, hpi_ω]
  intro i
  match i with
  | 0 =>
    have hfun : (fun s ↦ (counterexampleThetaTilde ω s).ofLp 0) =
        fun s ↦ 1 + triangleWave (2 * ω) s := by
      funext s; simp [counterexampleThetaTilde_def]
    rw [hfun, (hd1.const_add 1).deriv]
    have hs_bdd : |Real.sin (2 * ω * t)| ≤ 1 := Real.abs_sin_le_one _
    have hJpos : 0 < 2 / a * (counterexampleGame.payoff1
        ((counterexampleThetaTilde ω t).ofLp + (counterexampleParams a ω).probingSignal t)) := by
      apply mul_pos (div_pos (by norm_num) ha0)
      simp only [DuopolyGame.payoff1_apply, counterexampleGame_def, counterexampleThetaTilde_def,
        counterexampleParams_def, Pi.add_apply, WithLp.ofLp_toLp, NESParams.probingSignal_zero,
        NESParams.ω₁_apply, Matrix.cons_val_zero]
      have hx : |1 + triangleWave (2 * ω) t + a * Real.sin (2 * ω * t)| ≤ 7 / 4 := by
        rw [abs_le]
        have h1 : |a * Real.sin (2 * ω * t)| ≤ 1 / 4 := by
          rw [abs_mul, abs_of_pos ha0]
          nlinarith
        have h2 := abs_le.mp h1
        constructor <;> linarith
      have hx2 : (1 + triangleWave (2 * ω) t + a * Real.sin (2 * ω * t)) ^ 2 ≤ (7 / 4) ^ 2 := by
        nlinarith [sq_abs (1 + triangleWave (2 * ω) t + a * Real.sin (2 * ω * t)),
          abs_nonneg (1 + triangleWave (2 * ω) t + a * Real.sin (2 * ω * t))]
      linarith
    have hexact : pseudoGradEst counterexampleGame (counterexampleParams a ω) t
        ((counterexampleThetaTilde ω t).ofLp) 0 =
        Real.sin (2 * ω * t) * (2 / a * counterexampleGame.payoff1
          ((counterexampleThetaTilde ω t).ofLp +
            (counterexampleParams a ω).probingSignal t)) := by
      simp only [pseudoGradEst_apply, NESParams.demodSignal_zero, DuopolyGame.payoff_zero,
        counterexampleParams_def, NESParams.ω₁_apply]
      ring
    have hlin_eq : pseudoGradEstLin counterexampleGame (counterexampleParams a ω) 0 t
        ((counterexampleThetaTilde ω t).ofLp) 0 =
        Real.sin (2 * ω * t) *
          (8 / a - 2 * Real.sin (2 * ω * t) * (1 + triangleWave (2 * ω) t) -
            a * Real.sin (2 * ω * t) ^ 2) := by
      have hpg0 : counterexampleGame.pseudogradient 0 = 0 := by
        ext j; match j with
        | 0 => simp [counterexampleGame_def]
        | 1 => simp [counterexampleGame_def]
      have hsub := congrFun (pseudoGradEst_sub_lin counterexampleGame (counterexampleParams a ω)
        ha0.ne' ha0.ne' hpg0 ((counterexampleThetaTilde ω t).ofLp) t) 0
      simp only [Pi.sub_apply, zero_add, Matrix.cons_val_zero] at hsub
      have hpg : pseudoGradEst counterexampleGame (counterexampleParams a ω) t
          ((counterexampleThetaTilde ω t).ofLp) 0 =
          2 / a * Real.sin (2 * ω * t) *
            (-(1 + triangleWave (2 * ω) t + a * Real.sin (2 * ω * t)) ^ 2 / 2 + 4) := by
        simp only [pseudoGradEst_apply, NESParams.demodSignal_zero, DuopolyGame.payoff_zero,
          DuopolyGame.payoff1_apply, counterexampleGame_def, counterexampleThetaTilde_def,
          counterexampleParams_def, Pi.add_apply, WithLp.ofLp_toLp, NESParams.probingSignal_zero,
          NESParams.ω₁_apply, Matrix.cons_val_zero]
        ring
      have hrem : (counterexampleGame.h11₁ / (counterexampleParams a ω).a₁) *
            Real.sin ((counterexampleParams a ω).ω₁ * t) *
              ((counterexampleThetaTilde ω t).ofLp 0) ^ 2 +
          (counterexampleGame.h22₁ / (counterexampleParams a ω).a₁) *
            Real.sin ((counterexampleParams a ω).ω₁ * t) *
              ((counterexampleThetaTilde ω t).ofLp 1) ^ 2 +
          (2 * counterexampleGame.h12₁ / (counterexampleParams a ω).a₁) *
            Real.sin ((counterexampleParams a ω).ω₁ * t) *
              ((counterexampleThetaTilde ω t).ofLp 0) * ((counterexampleThetaTilde ω t).ofLp 1) =
          -(1 / a) * Real.sin (2 * ω * t) * (1 + triangleWave (2 * ω) t) ^ 2 := by
        simp only [counterexampleGame_def, counterexampleParams_def, counterexampleThetaTilde_def,
          NESParams.ω₁_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero]
        ring
      rw [hpg, hrem] at hsub
      have halg : 2 / a * Real.sin (2 * ω * t) *
            (-(1 + triangleWave (2 * ω) t + a * Real.sin (2 * ω * t)) ^ 2 / 2 + 4) +
            (1 / a) * Real.sin (2 * ω * t) * (1 + triangleWave (2 * ω) t) ^ 2 =
          Real.sin (2 * ω * t) *
            (8 / a - 2 * Real.sin (2 * ω * t) * (1 + triangleWave (2 * ω) t) -
              a * Real.sin (2 * ω * t) ^ 2) := by
        field_simp [ha0.ne']
        ring
      linarith
    have hlin_pos : 0 < 8 / a - 2 * Real.sin (2 * ω * t) * (1 + triangleWave (2 * ω) t) -
        a * Real.sin (2 * ω * t) ^ 2 := by
      have h8a : 32 ≤ 8 / a := by
        rw [le_div_iff₀ ha0]; linarith
      have hterm1 : 2 * Real.sin (2 * ω * t) * (1 + triangleWave (2 * ω) t) ≤ 3 := by
        have hsin_le : Real.sin (2 * ω * t) ≤ 1 := Real.sin_le_one _
        nlinarith
      have hterm2 : a * Real.sin (2 * ω * t) ^ 2 ≤ 1 / 4 := by
        nlinarith [Real.sin_sq_le_one (2 * ω * t)]
      linarith
    rw [hexact, hlin_eq, scalarSgn_mul_pos_right hJpos, scalarSgn_mul_pos_right hlin_pos]
    simp [counterexampleParams_def]
  | 1 =>
    have hfun : (fun s ↦ (counterexampleThetaTilde ω s).ofLp 1) =
        fun s ↦ 1 + triangleWave ω s := by
      funext s; simp [counterexampleThetaTilde_def]
    rw [hfun, (hd2.const_add 1).deriv]
    have hJpos : 0 < 2 / a * (counterexampleGame.payoff2
        ((counterexampleThetaTilde ω t).ofLp + (counterexampleParams a ω).probingSignal t)) := by
      apply mul_pos (div_pos (by norm_num) ha0)
      simp only [DuopolyGame.payoff2_apply, counterexampleGame_def, counterexampleThetaTilde_def,
        counterexampleParams_def, Pi.add_apply, WithLp.ofLp_toLp, NESParams.probingSignal_one,
        NESParams.ω₂_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
      have hx : |1 + triangleWave ω t + a * Real.sin (ω * t)| ≤ 7 / 4 := by
        rw [abs_le]
        have h1 : |a * Real.sin (ω * t)| ≤ 1 / 4 := by
          rw [abs_mul, abs_of_pos ha0]
          nlinarith [Real.abs_sin_le_one (ω * t)]
        have h2 := abs_le.mp h1
        constructor <;> linarith
      have hx2 : (1 + triangleWave ω t + a * Real.sin (ω * t)) ^ 2 ≤ (7 / 4) ^ 2 := by
        nlinarith [sq_abs (1 + triangleWave ω t + a * Real.sin (ω * t)),
          abs_nonneg (1 + triangleWave ω t + a * Real.sin (ω * t))]
      linarith
    have hexact : pseudoGradEst counterexampleGame (counterexampleParams a ω) t
        ((counterexampleThetaTilde ω t).ofLp) 1 =
        Real.sin (ω * t) * (2 / a * counterexampleGame.payoff2
          ((counterexampleThetaTilde ω t).ofLp +
            (counterexampleParams a ω).probingSignal t)) := by
      simp only [pseudoGradEst_apply, NESParams.demodSignal_one, DuopolyGame.payoff_one,
        counterexampleParams_def, NESParams.ω₂_apply, one_mul]
      ring
    have hlin_eq : pseudoGradEstLin counterexampleGame (counterexampleParams a ω) 0 t
        ((counterexampleThetaTilde ω t).ofLp) 1 =
        Real.sin (ω * t) *
          (8 / a - 2 * Real.sin (ω * t) * (1 + triangleWave ω t) -
            a * Real.sin (ω * t) ^ 2) := by
      have hpg0 : counterexampleGame.pseudogradient 0 = 0 := by
        ext j; match j with
        | 0 => simp [counterexampleGame_def]
        | 1 => simp [counterexampleGame_def]
      have hsub := congrFun (pseudoGradEst_sub_lin counterexampleGame (counterexampleParams a ω)
        ha0.ne' ha0.ne' hpg0 ((counterexampleThetaTilde ω t).ofLp) t) 1
      simp only [Pi.sub_apply, zero_add, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsub
      have hpg : pseudoGradEst counterexampleGame (counterexampleParams a ω) t
          ((counterexampleThetaTilde ω t).ofLp) 1 =
          2 / a * Real.sin (ω * t) *
            (-(1 + triangleWave ω t + a * Real.sin (ω * t)) ^ 2 / 2 + 4) := by
        simp only [pseudoGradEst_apply, NESParams.demodSignal_one, DuopolyGame.payoff_one,
          DuopolyGame.payoff2_apply, counterexampleGame_def, counterexampleThetaTilde_def,
          counterexampleParams_def, Pi.add_apply, WithLp.ofLp_toLp, NESParams.probingSignal_one,
          NESParams.ω₂_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
        ring
      have hrem : (counterexampleGame.h11₂ / (counterexampleParams a ω).a₂) *
            Real.sin ((counterexampleParams a ω).ω₂ * t) *
              ((counterexampleThetaTilde ω t).ofLp 0) ^ 2 +
          (counterexampleGame.h22₂ / (counterexampleParams a ω).a₂) *
            Real.sin ((counterexampleParams a ω).ω₂ * t) *
              ((counterexampleThetaTilde ω t).ofLp 1) ^ 2 +
          (2 * counterexampleGame.h21₂ / (counterexampleParams a ω).a₂) *
            Real.sin ((counterexampleParams a ω).ω₂ * t) *
              ((counterexampleThetaTilde ω t).ofLp 0) * ((counterexampleThetaTilde ω t).ofLp 1) =
          -(1 / a) * Real.sin (ω * t) * (1 + triangleWave ω t) ^ 2 := by
        simp only [counterexampleGame_def, counterexampleParams_def, counterexampleThetaTilde_def,
          NESParams.ω₂_apply, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          one_mul]
        ring
      rw [hpg, hrem] at hsub
      have halg : 2 / a * Real.sin (ω * t) *
            (-(1 + triangleWave ω t + a * Real.sin (ω * t)) ^ 2 / 2 + 4) +
            (1 / a) * Real.sin (ω * t) * (1 + triangleWave ω t) ^ 2 =
          Real.sin (ω * t) *
            (8 / a - 2 * Real.sin (ω * t) * (1 + triangleWave ω t) -
              a * Real.sin (ω * t) ^ 2) := by
        field_simp [ha0.ne']
        ring
      linarith
    have hlin_pos : 0 < 8 / a - 2 * Real.sin (ω * t) * (1 + triangleWave ω t) -
        a * Real.sin (ω * t) ^ 2 := by
      have h8a : 32 ≤ 8 / a := by
        rw [le_div_iff₀ ha0]; linarith
      have hterm1 : 2 * Real.sin (ω * t) * (1 + triangleWave ω t) ≤ 3 := by
        nlinarith [Real.sin_le_one (ω * t)]
      have hterm2 : a * Real.sin (ω * t) ^ 2 ≤ 1 / 4 := by
        nlinarith [Real.sin_sq_le_one (ω * t)]
      linarith
    rw [hexact, hlin_eq, scalarSgn_mul_pos_right hJpos, scalarSgn_mul_pos_right hlin_pos]
    simp [counterexampleParams_def]

/-- **Discrepancy 3 counterexample**: for every constant `C : ℝ`, there exist `a ∈ (0, 1/4]` and
`ω₀ ≥ 10` such that for every `ω ≥ ω₀` and every `t ≥ 0` (including all `t ≥ t_s`), the exact
unfiltered relay trajectory `counterexampleThetaTilde ω` violates the ultimate `O(a + 1 / ω)`
bound of Theorem 1. -/
theorem counterexample_violates_theorem1_bound (C : ℝ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 4 ∧ ∃ ω₀ ≥ (10 : ℝ), ∀ ω ≥ ω₀, ∀ t ≥ 0,
      C * ((counterexampleParams a ω).ditherAmp + 1 / ω) <
        ‖counterexampleThetaTilde ω t +
          WithLp.toLp 2 ((counterexampleParams a ω).probingSignal t) -
          WithLp.toLp 2 counterexampleGame.nashEquilibrium‖ := by
  set M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC_le : C ≤ M := le_max_left _ _
  set a : ℝ := min (1 / 4) (1 / (4 * M))
  have ha_pos : 0 < a := lt_min (by norm_num) (by positivity)
  have ha_le1 : a ≤ 1 / 4 := min_le_left _ _
  have ha_le2 : a ≤ 1 / (4 * M) := min_le_right _ _
  set ω₀ : ℝ := max 10 (4 * M)
  refine ⟨a, ha_pos, ha_le1, ω₀, le_max_left _ _, fun ω hω t ht ↦ ?_⟩
  have hω_pos : 0 < ω := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hω)
  have h2ω_pos : 0 < 2 * ω := by linarith
  have hS : ‖WithLp.toLp 2 ((counterexampleParams a ω).probingSignal t)‖ ≤
      (counterexampleParams a ω).ditherAmp := norm_probingSignal_le _ t
  have hdither : (counterexampleParams a ω).ditherAmp = Real.sqrt 2 * a := by
    rw [NESParams.ditherAmp_def, counterexampleParams_def]
    have : a ^ 2 + a ^ 2 = 2 * a ^ 2 := by ring
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq ha_pos.le]
  have hθnorm : Real.sqrt 2 ≤ ‖counterexampleThetaTilde ω t‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    apply Real.sqrt_le_sqrt
    simp only [counterexampleThetaTilde_def, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    have h1 : 1 ≤ 1 + triangleWave (2 * ω) t := by linarith [(triangleWave_bounds h2ω_pos ht).1]
    have h2 : 1 ≤ 1 + triangleWave ω t := by linarith [(triangleWave_bounds hω_pos ht).1]
    nlinarith
  have hlow : 1 < ‖counterexampleThetaTilde ω t +
      WithLp.toLp 2 ((counterexampleParams a ω).probingSignal t) -
      WithLp.toLp 2 counterexampleGame.nashEquilibrium‖ := by
    rw [counterexampleGame_nashEquilibrium, WithLp.toLp_zero, sub_zero]
    have hrev := norm_sub_norm_le (counterexampleThetaTilde ω t)
      (-WithLp.toLp 2 ((counterexampleParams a ω).probingSignal t))
    rw [sub_neg_eq_add, norm_neg] at hrev
    have hsq2 : (1.4 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hdither] at hS
    nlinarith
  have hhigh : C * ((counterexampleParams a ω).ditherAmp + 1 / ω) ≤ 1 := by
    have hnn : 0 ≤ (counterexampleParams a ω).ditherAmp + 1 / ω :=
      add_nonneg (ditherAmp_nonneg _) (div_nonneg zero_le_one hω_pos.le)
    have hstep1 : C * ((counterexampleParams a ω).ditherAmp + 1 / ω) ≤
        M * (Real.sqrt 2 * a + 1 / ω) := by
      rw [hdither]
      exact mul_le_mul_of_nonneg_right hC_le (by rw [← hdither]; exact hnn)
    have hMa : M * a ≤ 1 / 4 := by
      have := (le_div_iff₀ (by positivity : 0 < 4 * M)).mp ha_le2
      linarith
    have hMω : M * (1 / ω) ≤ 1 / 4 := by
      have h4M : 4 * M ≤ ω := (le_max_right _ _).trans hω
      rw [mul_one_div, div_le_iff₀ hω_pos]
      linarith
    have hsq2_lt : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hMa_nn : 0 ≤ M * a := mul_nonneg hM_pos.le ha_pos.le
    nlinarith
  linarith

/-! ## 4. Coupled Zero-Constant Counterexample (`c₁ = c₂ = 0`, `Jᵢ(θ*) = 0`) -/

/-- Coupled strictly concave quadratic duopoly game
`J₁(θ) = -θ₁² + θ₁ θ₂`, `J₂(θ) = -θ₂² + θ₁ θ₂` with `c₁ = c₂ = 0`, `H₂₂¹ = H₁₁² = 0`,
nonzero off-diagonal couplings `H₁₂¹ = H₂₁² = 1`, `θ* = 0`, and `J₁(θ*) = J₂(θ*) = 0`. -/
def counterexampleGameZero : DuopolyGame :=
  { h11₁ := -2, h22₁ := 0, h12₁ := 1, lin1₁ := 0, lin2₁ := 0, c₁ := 0,
    h11₂ := 0, h22₂ := -2, h21₂ := 1, lin1₂ := 0, lin2₂ := 0, c₂ := 0 }

/-- Definitional unfolding of `counterexampleGameZero`. -/
theorem counterexampleGameZero_def :
    counterexampleGameZero =
      { h11₁ := -2, h22₁ := 0, h12₁ := 1, lin1₁ := 0, lin2₁ := 0, c₁ := 0,
        h11₂ := 0, h22₂ := -2, h21₂ := 1, lin1₂ := 0, lin2₂ := 0, c₂ := 0 } := by rfl

/-- `counterexampleGameZero` is strictly concave in each player's own action. -/
theorem counterexampleGameZero_isStrictlyConcaveSelf :
    counterexampleGameZero.IsStrictlyConcaveSelf := by
  simp [DuopolyGame.isStrictlyConcaveSelf_iff, counterexampleGameZero_def]

/-- `counterexampleGameZero` satisfies Assumption 1 with unit gains `K₁ = K₂ = 1`. -/
theorem counterexampleGameZero_assumption1 : Assumption1 counterexampleGameZero 1 1 := by
  rw [assumption1_iff, Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos]
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · match i with
    | 0 =>
      rw [← alpha1_def, alpha1_eq]
      norm_num [counterexampleGameZero_def]
    | 1 =>
      rw [← alpha2_def, alpha2_eq]
      norm_num [counterexampleGameZero_def]
  · simp [counterexampleGameZero_def]
  · simp [counterexampleGameZero_def]

/-- The unique Nash equilibrium of `counterexampleGameZero` is `θ* = 0`. -/
theorem counterexampleGameZero_nashEquilibrium : counterexampleGameZero.nashEquilibrium = 0 := by
  rw [DuopolyGame.nashEquilibrium_def]
  have hlin : counterexampleGameZero.linearVec = 0 := by
    ext i; fin_cases i <;> simp [counterexampleGameZero_def]
  rw [hlin, Matrix.mulVec_zero, neg_zero]

/-- Both equilibrium payoffs vanish: `J₁(θ*) = 0` and `J₂(θ*) = 0`. -/
theorem counterexampleGameZero_payoff_zero :
    counterexampleGameZero.payoff 0 counterexampleGameZero.nashEquilibrium = 0 ∧
      counterexampleGameZero.payoff 1 counterexampleGameZero.nashEquilibrium = 0 := by
  rw [counterexampleGameZero_nashEquilibrium]
  simp [counterexampleGameZero_def]

/-- Explicit locked triangle-wave parameter-error trajectory
`θ̃(t) = (4 - triangleWave (2ω) t, 1 + triangleWave ω t)` for `counterexampleGameZero`. -/
noncomputable def counterexampleThetaTildeZero (ω t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![4 - triangleWave (2 * ω) t, 1 + triangleWave ω t]

/-- Definitional unfolding of `counterexampleThetaTildeZero`. -/
theorem counterexampleThetaTildeZero_def (ω t : ℝ) :
    counterexampleThetaTildeZero ω t =
      WithLp.toLp 2 ![4 - triangleWave (2 * ω) t, 1 + triangleWave ω t] := by rfl

private lemma scalarSgn_mul_neg_right {x y : ℝ} (hy : y < 0) :
    ODE.scalarSgn (x * y) = -ODE.scalarSgn x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [ODE.scalarSgn_of_neg hx, ODE.scalarSgn_of_pos (mul_pos_of_neg_of_neg hx hy)]
  · simp
  · simp [ODE.scalarSgn_of_pos hx, ODE.scalarSgn_of_neg (mul_neg_of_pos_of_neg hx hy)]

/-- For any `a ∈ (0, 1/4]` and `ω ≥ 10`, `counterexampleThetaTildeZero ω` is locally absolutely
continuous and solves the exact unfiltered relay system `θ̃ᵢ' = Kᵢ sgn(Ĝᵢ)` a.e. on `[0, T]` for
every `T > 0`. -/
theorem counterexampleThetaTildeZero_solves_exact {a ω : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1 / 4) (hω : 10 ≤ ω) :
    ∀ T > 0,
      ODE.IsAbsolutelyContinuousOn (counterexampleThetaTildeZero ω) 0 T ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ∀ i : Fin 2,
        deriv (fun s ↦ (counterexampleThetaTildeZero ω s).ofLp i) t =
          ![(counterexampleParams a ω).K₁, (counterexampleParams a ω).K₂] i *
            ODE.scalarSgn (pseudoGradEst counterexampleGameZero (counterexampleParams a ω) t
              (counterexampleGameZero.nashEquilibrium +
                (counterexampleThetaTildeZero ω t).ofLp) i) := by
  have hω_pos : 0 < ω := by linarith
  have h2ω_pos : 0 < 2 * ω := by linarith
  have hpi_le : Real.pi < 4 := Real.pi_lt_four
  intro T hT
  set v : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ WithLp.toLp 2 ![-ODE.scalarSgn (Real.sin (2 * ω * s)),
      ODE.scalarSgn (Real.sin (ω * s))]
  have hv_int : IntervalIntegrable v volume 0 T := by
    have hm0 : Measurable (fun s ↦ -ODE.scalarSgn (Real.sin (2 * ω * s))) :=
      (measurable_scalarSgn.comp (Real.continuous_sin.measurable.comp
        (continuous_const.mul continuous_id).measurable)).neg
    have hm1 : Measurable (fun s ↦ ODE.scalarSgn (Real.sin (ω * s))) :=
      measurable_scalarSgn.comp (Real.continuous_sin.measurable.comp
        (continuous_const.mul continuous_id).measurable)
    have hm_pi : Measurable (fun s : ℝ ↦
        ![-ODE.scalarSgn (Real.sin (2 * ω * s)), ODE.scalarSgn (Real.sin (ω * s))]) := by
      rw [measurable_pi_iff]
      intro i
      match i with
      | 0 => exact hm0
      | 1 => exact hm1
    have hm_v : AEStronglyMeasurable v (volume.restrict (Set.uIoc 0 T)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_aestronglyMeasurable
        hm_pi.aestronglyMeasurable
    refine IntervalIntegrable.mono_fun' (g := fun _ : ℝ ↦ Real.sqrt 2) intervalIntegrable_const
      hm_v (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    apply Real.sqrt_le_sqrt
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, abs_neg, sq_abs]
    have h0 : |ODE.scalarSgn (Real.sin (2 * ω * s))| ≤ 1 := ODE.abs_scalarSgn_le_one _
    have h1 : |ODE.scalarSgn (Real.sin (ω * s))| ≤ 1 := ODE.abs_scalarSgn_le_one _
    nlinarith [abs_nonneg (ODE.scalarSgn (Real.sin (2 * ω * s))),
      abs_nonneg (ODE.scalarSgn (Real.sin (ω * s))),
      sq_abs (ODE.scalarSgn (Real.sin (2 * ω * s))),
      sq_abs (ODE.scalarSgn (Real.sin (ω * s)))]
  have hv_rep : ∀ t ∈ Set.Icc 0 T,
      counterexampleThetaTildeZero ω t =
        counterexampleThetaTildeZero ω 0 + ∫ s in (0 : ℝ)..t, v s := by
    intro t ht
    apply PiLp.ext
    intro i
    have hcomm := (EuclideanSpace.proj i).intervalIntegral_comp_comm
      (hv_int.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ht)))
    change (EuclideanSpace.proj i) (counterexampleThetaTildeZero ω t) =
      (EuclideanSpace.proj i) (counterexampleThetaTildeZero ω 0 + ∫ s in (0 : ℝ)..t, v s)
    rw [map_add, ← hcomm]
    match i with
    | 0 =>
      simp [counterexampleThetaTildeZero_def, triangleWave_def, v, sub_eq_add_neg,
        intervalIntegral.integral_neg]
    | 1 =>
      simp [counterexampleThetaTildeZero_def, triangleWave_def, v]
  refine ⟨ODE.isAbsolutelyContinuousOn_iff.mpr ⟨v, hv_int, hv_rep⟩, ?_⟩
  have htw1 := (triangleWave_ac (2 * ω) hT.le).2
  have htw2 := (triangleWave_ac ω hT.le).2
  filter_upwards [htw1, htw2, ae_restrict_mem measurableSet_Icc] with t hd1 hd2 ht
  have hb1 := triangleWave_bounds h2ω_pos ht.1
  have hb2 := triangleWave_bounds hω_pos ht.1
  have hpi_ω : Real.pi / ω ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hω_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hpi_2ω : Real.pi / (2 * ω) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ h2ω_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hθ0_lo : 7 / 2 ≤ 4 - triangleWave (2 * ω) t := by linarith [hb1.2, hpi_2ω]
  have hθ0_hi : 4 - triangleWave (2 * ω) t ≤ 4 := by linarith [hb1.1]
  have hθ1_lo : 1 ≤ 1 + triangleWave ω t := by linarith [hb2.1]
  have hθ1_hi : 1 + triangleWave ω t ≤ 3 / 2 := by linarith [hb2.2, hpi_ω]
  have hs1_bdd : |a * Real.sin (2 * ω * t)| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos ha0]
    nlinarith [Real.abs_sin_le_one (2 * ω * t)]
  have hs2_bdd : |a * Real.sin (ω * t)| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos ha0]
    nlinarith [Real.abs_sin_le_one (ω * t)]
  have h1_lo : 3 < 4 - triangleWave (2 * ω) t + a * Real.sin (2 * ω * t) := by
    linarith [(abs_le.mp hs1_bdd).1]
  have h2_lo : 1 / 2 < 1 + triangleWave ω t + a * Real.sin (ω * t) := by
    linarith [(abs_le.mp hs2_bdd).1]
  have h2_hi : 1 + triangleWave ω t + a * Real.sin (ω * t) < 2 := by
    linarith [(abs_le.mp hs2_bdd).2]
  intro i
  rw [counterexampleGameZero_nashEquilibrium, zero_add]
  match i with
  | 0 =>
    have hfun : (fun s ↦ (counterexampleThetaTildeZero ω s).ofLp 0) =
        fun s ↦ 4 - triangleWave (2 * ω) s := by
      funext s; simp [counterexampleThetaTildeZero_def]
    rw [hfun, (hd1.const_sub 4).deriv]
    have hJneg : 2 / a * (counterexampleGameZero.payoff1
        ((counterexampleThetaTildeZero ω t).ofLp +
          (counterexampleParams a ω).probingSignal t)) < 0 := by
      apply mul_neg_of_pos_of_neg (div_pos (by norm_num) ha0)
      simp only [DuopolyGame.payoff1_apply, counterexampleGameZero_def,
        counterexampleThetaTildeZero_def, counterexampleParams_def, Pi.add_apply,
        WithLp.ofLp_toLp, NESParams.probingSignal_zero, NESParams.probingSignal_one,
        NESParams.ω₁_apply, NESParams.ω₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul]
      set x₁ : ℝ := 4 - triangleWave (2 * ω) t + a * Real.sin (2 * ω * t)
      set x₂ : ℝ := 1 + triangleWave ω t + a * Real.sin (ω * t)
      have hfactor : (-2 : ℝ) / 2 * x₁ ^ 2 + 0 / 2 * x₂ ^ 2 + x₁ * x₂ +
          0 * x₁ + 0 * x₂ + 0 = x₁ * (x₂ - x₁) := by ring
      rw [hfactor]
      nlinarith
    have hexact : pseudoGradEst counterexampleGameZero (counterexampleParams a ω) t
        ((counterexampleThetaTildeZero ω t).ofLp) 0 =
        Real.sin (2 * ω * t) * (2 / a * counterexampleGameZero.payoff1
          ((counterexampleThetaTildeZero ω t).ofLp +
            (counterexampleParams a ω).probingSignal t)) := by
      simp only [pseudoGradEst_apply, NESParams.demodSignal_zero, DuopolyGame.payoff_zero,
        counterexampleParams_def, NESParams.ω₁_apply]
      ring
    rw [hexact, scalarSgn_mul_neg_right hJneg]
    simp [counterexampleParams_def]
  | 1 =>
    have hfun : (fun s ↦ (counterexampleThetaTildeZero ω s).ofLp 1) =
        fun s ↦ 1 + triangleWave ω s := by
      funext s; simp [counterexampleThetaTildeZero_def]
    rw [hfun, (hd2.const_add 1).deriv]
    have hJpos : 0 < 2 / a * (counterexampleGameZero.payoff2
        ((counterexampleThetaTildeZero ω t).ofLp +
          (counterexampleParams a ω).probingSignal t)) := by
      apply mul_pos (div_pos (by norm_num) ha0)
      simp only [DuopolyGame.payoff2_apply, counterexampleGameZero_def,
        counterexampleThetaTildeZero_def, counterexampleParams_def, Pi.add_apply,
        WithLp.ofLp_toLp, NESParams.probingSignal_zero, NESParams.probingSignal_one,
        NESParams.ω₁_apply, NESParams.ω₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul]
      set x₁ : ℝ := 4 - triangleWave (2 * ω) t + a * Real.sin (2 * ω * t)
      set x₂ : ℝ := 1 + triangleWave ω t + a * Real.sin (ω * t)
      have hfactor : (0 : ℝ) / 2 * x₁ ^ 2 + -2 / 2 * x₂ ^ 2 + x₁ * x₂ +
          0 * x₁ + 0 * x₂ + 0 = x₂ * (x₁ - x₂) := by ring
      rw [hfactor]
      nlinarith
    have hexact : pseudoGradEst counterexampleGameZero (counterexampleParams a ω) t
        ((counterexampleThetaTildeZero ω t).ofLp) 1 =
        Real.sin (ω * t) * (2 / a * counterexampleGameZero.payoff2
          ((counterexampleThetaTildeZero ω t).ofLp +
            (counterexampleParams a ω).probingSignal t)) := by
      simp only [pseudoGradEst_apply, NESParams.demodSignal_one, DuopolyGame.payoff_one,
        counterexampleParams_def, NESParams.ω₂_apply, one_mul]
      ring
    rw [hexact, scalarSgn_mul_pos_right hJpos]
    simp [counterexampleParams_def]

/-- **Formal refutation of Theorem 1 Part II for the unfiltered relay loop**: there exists a
coupled strictly self-concave game (`H₂₂¹ = H₁₁² = 0`, `c₁ = c₂ = 0`, `J₁(θ*) = J₂(θ*) = 0`)
satisfying Assumption 1, with fixed gains, commensurate frequencies, and initial error `θ̃₀`, for
which no constant `C` and small-dither threshold `a₀ > 0` can enforce the `O(a + 1 / ω)` ultimate
bound of Theorem 1 Part II along all unfiltered relay trajectories. -/
theorem not_theorem1_unfiltered_bound :
    ∃ (g : DuopolyGame) (K₁ K₂ : ℝ) (q₁ q₂ : ℚ) (θTilde₀ : EuclideanSpace ℝ (Fin 2)),
      g.IsStrictlyConcaveSelf ∧ g.h22₁ = 0 ∧ g.h11₂ = 0 ∧ g.c₁ = 0 ∧ g.c₂ = 0 ∧
      g.payoff 0 g.nashEquilibrium = 0 ∧ g.payoff 1 g.nashEquilibrium = 0 ∧
      Assumption1 g K₁ K₂ ∧ 0 < q₁ ∧ 0 < q₂ ∧ q₁ ≠ q₂ ∧
      ¬ ∃ (C a₀ : ℝ), 0 < a₀ ∧ ∀ (a₁ a₂ : ℝ), 0 < a₁ → a₁ ≤ a₀ → 0 < a₂ → a₂ ≤ a₀ →
        ∃ ω₀ > (0 : ℝ), ∀ ω ≥ ω₀,
          let p : NESParams :=
            { a₁ := a₁, a₂ := a₂, ω := ω, ω₁' := (q₁ : ℝ), ω₂' := (q₂ : ℝ),
              K₁ := K₁, K₂ := K₂ }
          ∀ (θTilde : ℝ → EuclideanSpace ℝ (Fin 2)),
            θTilde 0 = θTilde₀ →
            (∀ T > 0, ODE.IsAbsolutelyContinuousOn θTilde 0 T ∧
              ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ∀ i : Fin 2,
                deriv (fun s ↦ (θTilde s).ofLp i) t = ![p.K₁, p.K₂] i *
                  ODE.scalarSgn (pseudoGradEst g p t
                    (g.nashEquilibrium + (θTilde t).ofLp) i)) →
            ∃ t_s ≥ (0 : ℝ), ∀ t ≥ t_s,
              ‖WithLp.toLp 2 g.nashEquilibrium + θTilde t +
                WithLp.toLp 2 (p.probingSignal t) -
                WithLp.toLp 2 g.nashEquilibrium‖ ≤ C * (p.ditherAmp + 1 / ω) := by
  refine ⟨counterexampleGameZero, 1, 1, 2, 1, WithLp.toLp 2 ![4, 1],
    counterexampleGameZero_isStrictlyConcaveSelf, rfl, rfl, rfl, rfl,
    counterexampleGameZero_payoff_zero.1, counterexampleGameZero_payoff_zero.2,
    counterexampleGameZero_assumption1, by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨C, a₀, ha₀_pos, hC⟩
  set M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC_le : C ≤ M := le_max_left _ _
  set a : ℝ := min a₀ (min (1 / 4) (1 / (4 * M)))
  have ha_pos : 0 < a := lt_min ha₀_pos (lt_min (by norm_num) (by positivity))
  have ha_le_a0 : a ≤ a₀ := min_le_left _ _
  have ha_le1 : a ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have ha_le2 : a ≤ 1 / (4 * M) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ω₀, hω₀_pos, hω₀⟩ := hC a a ha_pos ha_le_a0 ha_pos ha_le_a0
  set ω : ℝ := max ω₀ (max 10 (4 * M))
  have hω_ge_ω₀ : ω₀ ≤ ω := le_max_left _ _
  have hω_ge_10 : 10 ≤ ω := (le_max_left _ _).trans (le_max_right _ _)
  have hω_ge_4M : 4 * M ≤ ω := (le_max_right _ _).trans (le_max_right _ _)
  have hω_pos : 0 < ω := by linarith
  have h2ω_pos : 0 < 2 * ω := by linarith
  have hp_eq : (⟨a, a, ω, ((2 : ℚ) : ℝ), ((1 : ℚ) : ℝ), 1, 1⟩ : NESParams) =
      counterexampleParams a ω := by
    norm_num [counterexampleParams_def]
  have hinit0 : counterexampleThetaTildeZero ω 0 = WithLp.toLp 2 ![4, 1] := by
    simp [counterexampleThetaTildeZero_def, triangleWave_def]
  obtain ⟨t_s, hts_nn, hts⟩ := hω₀ ω hω_ge_ω₀ (counterexampleThetaTildeZero ω) hinit0 (by
    simpa only [hp_eq, counterexampleParams_def] using
      counterexampleThetaTildeZero_solves_exact ha_pos ha_le1 hω_ge_10)
  have hbound := hts t_s le_rfl
  rw [hp_eq] at hbound
  have hdither : (counterexampleParams a ω).ditherAmp = Real.sqrt 2 * a := by
    rw [NESParams.ditherAmp_def, counterexampleParams_def]
    have : a ^ 2 + a ^ 2 = 2 * a ^ 2 := by ring
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq ha_pos.le]
  have hS : ‖WithLp.toLp 2 ((counterexampleParams a ω).probingSignal t_s)‖ ≤
      (counterexampleParams a ω).ditherAmp := norm_probingSignal_le _ t_s
  have hθ0norm : 3 < ‖counterexampleThetaTildeZero ω t_s‖ := by
    have hcomp : |(counterexampleThetaTildeZero ω t_s).ofLp 0| ≤
        ‖counterexampleThetaTildeZero ω t_s‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (counterexampleThetaTildeZero ω t_s) 0
    have hb1 := (triangleWave_bounds h2ω_pos hts_nn).2
    have hpi_2ω : Real.pi / (2 * ω) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h2ω_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [Real.pi_lt_four]
    have h0_gt : 3 < 4 - triangleWave (2 * ω) t_s := by linarith
    have h0_eq : (counterexampleThetaTildeZero ω t_s).ofLp 0 = 4 - triangleWave (2 * ω) t_s := by
      simp [counterexampleThetaTildeZero_def]
    rw [h0_eq, abs_of_pos (by linarith)] at hcomp
    linarith
  have hlow : 2 < ‖WithLp.toLp 2 counterexampleGameZero.nashEquilibrium +
      counterexampleThetaTildeZero ω t_s +
      WithLp.toLp 2 ((counterexampleParams a ω).probingSignal t_s) -
      WithLp.toLp 2 counterexampleGameZero.nashEquilibrium‖ := by
    rw [counterexampleGameZero_nashEquilibrium, WithLp.toLp_zero, zero_add, sub_zero]
    have hrev := norm_sub_norm_le (counterexampleThetaTildeZero ω t_s)
      (-WithLp.toLp 2 ((counterexampleParams a ω).probingSignal t_s))
    rw [sub_neg_eq_add, norm_neg] at hrev
    have hsq2_lt : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hdither] at hS
    nlinarith
  have hhigh : C * ((counterexampleParams a ω).ditherAmp + 1 / ω) ≤ 1 := by
    have hnn : 0 ≤ (counterexampleParams a ω).ditherAmp + 1 / ω :=
      add_nonneg (ditherAmp_nonneg _) (div_nonneg zero_le_one hω_pos.le)
    have hstep1 : C * ((counterexampleParams a ω).ditherAmp + 1 / ω) ≤
        M * (Real.sqrt 2 * a + 1 / ω) := by
      rw [hdither]
      exact mul_le_mul_of_nonneg_right hC_le (by rw [← hdither]; exact hnn)
    have hMa : M * a ≤ 1 / 4 := by
      have := (le_div_iff₀ (by positivity : 0 < 4 * M)).mp ha_le2
      linarith
    have hMω : M * (1 / ω) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ hω_pos]
      linarith
    have hsq2_lt : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hMa_nn : 0 ≤ M * a := mul_nonneg hM_pos.le ha_pos.le
    nlinarith
  linarith

end

end Papers.arxiv_2405_15762
