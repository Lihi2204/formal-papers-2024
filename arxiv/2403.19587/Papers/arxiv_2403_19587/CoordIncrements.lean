module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Johnston, Nikolaos Makras, Sotirios
   Sabanis, "Taming the Interacting Particle Langevin Algorithm: The Superlinear case",
   arXiv:2403.19587, https://arxiv.org/abs/2403.19587. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19587.CoordMoments

/-!
# Increment and Interpolation Moment Bounds for Coordinate-Wise Tamed `tIPLAc`

Continuous-time interpolation increment decompositions, uniform `L⁴` increment bounds, and
uniform `4 * ℓ`-th moment and `L²` integrability estimates for the interpolated particle pairs
`tIplaCInterpPair` and rescaled interpolation `tIplaCRescaleInterp` in Tim Johnston, Nikolaos
Makras, and Sotirios Sabanis, *Taming the Interacting Particle Langevin Algorithm: The Superlinear
case* (`arXiv:2403.19587`, `tIPLA_arxiv.tex`):

1. Exact pathwise sub-grid increment formulas (`tIplaCRescaleInterp_sub_floor_eq` and
   `tIplaCInterpPair_sub_floor_eq`) separating fractional drift and Gaussian increments.
2. Uniform-in-`(N, n, t, lam)` `L⁴` bounds on discrete steps `V_{n+1}^{i,λ,c} - V_n^{i,λ,c}` and
   interpolated increments `\overline{V}_t^{i,λ,c} - V_{⌊t⌋}^{i,λ,c}` under both `A3-i` and
   `A3-ii`.
3. Uniform-in-`(N, t, lam)` `4 * ℓ`-th moment bounds on `\overline{V}_t^{i,λ,c}` and `MemLp _ 2 P`
   integrability of both `tIplaCInterpPair` and `tIplaCRescaleInterp` for Proposition 6.

## Main declarations

* `Papers.arxiv_2403_19587.tIplaCIncrConst`,
  `Papers.arxiv_2403_19587.tIplaCInterpFourEllConst`.
* `Papers.arxiv_2403_19587.tIplaCRescaleInterp_sub_floor_eq`,
  `Papers.arxiv_2403_19587.tIplaCInterpPair_sub_floor_eq`.
* `Papers.arxiv_2403_19587.lemma6_tIPLAc_coordDissip_increment_l4`,
  `Papers.arxiv_2403_19587.lemma6_tIPLAc_coupledCoordDissip_increment_l4`.
* `Papers.arxiv_2403_19587.integral_tIplaCInterpPair_sub_floor_pow_four_le_coordDissip`,
  `Papers.arxiv_2403_19587.integral_tIplaCInterpPair_sub_floor_pow_four_le_coupledCoordDissip`.
* `Papers.arxiv_2403_19587.integral_tIplaCInterpPair_rpow_four_ell_le_coordDissip`,
  `Papers.arxiv_2403_19587.integral_tIplaCInterpPair_rpow_four_ell_le_coupledCoordDissip`.
* `Papers.arxiv_2403_19587.memLp_tIplaCInterpPair_coordDissip`,
  `Papers.arxiv_2403_19587.memLp_tIplaCInterpPair_coupledCoordDissip`,
  `Papers.arxiv_2403_19587.memLp_tIplaCRescaleInterp_coordDissip`,
  `Papers.arxiv_2403_19587.memLp_tIplaCRescaleInterp_coupledCoordDissip`.

## Source correspondence

* `tIPLA_arxiv.tex`:
  * Appendix A.3 (`\label{lemma6}` & `\label{Proof6}`, lines 1272–1424): `L⁴` increment and
    `4 * ℓ`-th interpolated particle moment estimates used in the proof of Proposition 6.

## Formalization Notes

* Uses `HasUniformParticleInitialMoment` per Erratum 5 (documented in `CoordMoments.lean`) so
  per-particle interpolated bounds hold uniformly in `N`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2403_19587

local notation3 "tPair(" dθ ", " dx ")" => EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)
local notation3 "tState(" dθ ", " dx ", " N ")" => EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))

/-! ### Part 1: Explicit constants and pathwise sub-grid increment identities -/

section ConstantsAndSubGrid

variable {dθ dx d N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Explicit `(N, n, t, lam, dθ, dx)`-independent constant for the `L⁴` pair increment bound of
`tIPLAc`. -/
def tIplaCIncrConst (μ b M₀ : ℝ) : ℝ := 4 * μ ^ 2 * tIplaCMomentConst 2 μ b M₀ + 352

/-- Nonnegativity of `tIplaCIncrConst` when `0 < μ`, `0 ≤ b`, and `0 ≤ M₀`. -/
theorem tIplaCIncrConst_nonneg {μ b M₀ : ℝ} (hμ : 0 < μ) (hb : 0 ≤ b) (hM₀ : 0 ≤ M₀) :
    0 ≤ tIplaCIncrConst μ b M₀ := by
  have := tIplaCMomentConst_nonneg (q := 2) hμ hb hM₀; dsimp [tIplaCIncrConst]; positivity

/-- Monotonicity of `tIplaCIncrConst` in `b`. -/
theorem tIplaCIncrConst_mono_b {μ b₁ b₂ M₀ : ℝ} (hμ : 0 < μ) (hb1 : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    tIplaCIncrConst μ b₁ M₀ ≤ tIplaCIncrConst μ b₂ M₀ := by
  dsimp only [tIplaCIncrConst]; gcongr
  exact tIplaCMomentConst_mono_b zero_le_two hμ hb1 hb

/-- Explicit `(N, t, lam, dθ, dx)`-independent constant for the `4 * ℓ`-th moment of the
interpolated particle pair `\overline{V}_t^{i,λ,c}`. -/
def tIplaCInterpFourEllConst (ℓ μ b M₀ : ℝ) : ℝ :=
  (3 : ℝ) ^ (4 * ℓ) * ((2 : ℝ) ^ (4 * ℓ) * tIplaCFourellConst ℓ μ b M₀ +
    (1 / (2 * μ)) ^ (2 * ℓ) + (2 * max 1 (4 * ℓ - 1)) ^ (2 * ℓ) * (1 / (4 * μ)) ^ (2 * ℓ))

/-- Nonnegativity of `tIplaCInterpFourEllConst` when `0 < μ`, `0 ≤ b`, and `0 ≤ M₀`. -/
theorem tIplaCInterpFourEllConst_nonneg {ℓ μ b M₀ : ℝ} (hμ : 0 < μ) (hb : 0 ≤ b) (hM₀ : 0 ≤ M₀) :
    0 ≤ tIplaCInterpFourEllConst ℓ μ b M₀ := by
  have := tIplaCFourellConst_nonneg (ℓ := ℓ) hμ hb hM₀
  dsimp [tIplaCInterpFourEllConst]; positivity

/-- Monotonicity of `tIplaCInterpFourEllConst` in `b`. -/
theorem tIplaCInterpFourEllConst_mono_b {ℓ μ b₁ b₂ M₀ : ℝ} (hℓ : 0 ≤ ℓ) (hμ : 0 < μ)
    (hb1 : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    tIplaCInterpFourEllConst ℓ μ b₁ M₀ ≤ tIplaCInterpFourEllConst ℓ μ b₂ M₀ := by
  dsimp only [tIplaCInterpFourEllConst]
  have := tIplaCFourellConst_mono_b hℓ hμ hb1 hb (M₀ := M₀)
  gcongr

private lemma isStandardBrownianVec_init_and_cont_coord {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P) :
    (∀ ω, B 0 ω = 0) ∧ (∀ ω, Continuous (fun t ↦ B t ω)) :=
  ⟨fun ω ↦ by simpa [tIplaVecToFinBM_apply] using
      congrArg (tIplaStateEquivFin dθ dx N).symm (hB.init_zero ω),
   fun ω ↦ (funext fun t ↦ (tIplaFinToVecBM_tIplaVecToFinBM B t ω).symm) ▸
      (tIplaStateEquivFin dθ dx N).symm.continuous.comp (hB.continuous_path ω)⟩

omit [MeasurableSpace Ω] in
/-- Exact sub-grid increment decomposition `\overline{Z}_t^{λ,c} - Z_{⌊t⌋}^{λ,c}` for
`tIplaCRescaleInterp` at `0 ≤ t`. -/
theorem tIplaCRescaleInterp_sub_floor_eq (μ lam : ℝ) {N : ℕ} (hN : 0 < N)
    (U : tPair(dθ, dx) → ℝ) {B : ℝ → Ω → tState(dθ, dx, N)} (hB0 : ∀ ω, B 0 ω = 0)
    (hB_cont : ∀ ω, Continuous (fun s ↦ B s ω)) (z₀ : Ω → tState(dθ, dx, N))
    {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω - tIplaCRescaleIter μ lam N U
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀ ω) ⌊t⌋₊ =
      (t - (⌊t⌋₊ : ℝ)) • lam • tIplaCRescaleDrift μ lam N U (tIplaCRescaleIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀ ω) ⌊t⌋₊) +
      Real.sqrt (2 * lam / (N : ℝ)) •
        (tIplaScaledBM lam B t ω - tIplaScaledBM lam B (⌊t⌋₊ : ℝ) ω) := by
  have hsub := sub_eulerGridFloor_eq_of_isAdditiveNoiseProcess one_pos
    (isAdditiveNoiseProcess_tIplaCRescaleInterp t μ lam N U hB0 hB_cont (z₀ ω)) ⟨ht, le_rfl⟩ ω
  rw [eulerGridFloor_of_pos one_pos t, div_one, one_mul] at hsub
  have h1 v : (√(2 * lam / (N : ℝ)) • Matrix.toEuclideanLin
      (1 : Matrix (Fin (dθ + N * dx)) _ ℝ)) v = √(2 * lam / (N : ℝ)) • v := by
    rw [LinearMap.smul_apply]; ext i; simp
  simpa only [map_sub, map_add, map_smul, Function.comp_apply, h1, tIplaVecToFinBM_apply,
    LinearIsometryEquiv.symm_apply_apply, tIplaCRescaleInterp_nat μ lam hN, ← smul_sub] using
    congrArg (tIplaStateEquivFin dθ dx N).symm hsub

omit [MeasurableSpace Ω] in
/-- Exact sub-grid pair increment decomposition `\overline{V}_t^{i,λ,c} - V_{⌊t⌋}^{i,λ,c}` for
`tIplaCInterpPair` at `0 ≤ t`. -/
theorem tIplaCInterpPair_sub_floor_eq (μ lam : ℝ) {N : ℕ} (hN : 0 < N)
    (U : tPair(dθ, dx) → ℝ) {B : ℝ → Ω → tState(dθ, dx, N)} (hB0 : ∀ ω, B 0 ω = 0)
    (hB_cont : ∀ ω, Continuous (fun s ↦ B s ω)) (z₀ : Ω → tState(dθ, dx, N))
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) (ω : Ω) :
    tIplaCInterpPair μ lam N U B z₀ t i ω - tIplaCPair μ lam N U B z₀ ⌊t⌋₊ i ω =
      (t - (⌊t⌋₊ : ℝ)) • lam • tIplaStatePair (tIplaCDrift μ lam N U
        (tIplaCIter μ lam N U (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
          (tIplaUnrescale N (z₀ ω)) ⌊t⌋₊)) i +
      tIplaCNoisePair lam N i (tIplaScaledBM lam B t ω - tIplaScaledBM lam B (⌊t⌋₊ : ℝ) ω) := by
  have hz : z₀ ω = tIplaRescale N (tIplaUnrescale N (z₀ ω)) :=
    (tIplaRescale_tIplaUnrescale hN (z₀ ω)).symm
  have hres := congrArg (fun z ↦ tIplaStatePair (tIplaUnrescale N z) i)
    (tIplaCRescaleInterp_sub_floor_eq μ lam hN U hB0 hB_cont z₀ ht ω)
  have h1 : tIplaUnrescale N (tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω) =
      tIplaCInterp μ lam N U B (tIplaUnrescale N (z₀ ω)) t ω := by
    conv_lhs => rw [hz]
    rw [tIplaCRescaleInterp_eq_tIplaRescale_tIplaCInterp μ lam hN, tIplaUnrescale_tIplaRescale hN]
  have h2 : tIplaUnrescale N (tIplaCRescaleIter μ lam N U
      (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀ ω) ⌊t⌋₊) =
      tIplaCIter μ lam N U (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
        (tIplaUnrescale N (z₀ ω)) ⌊t⌋₊ := by
    conv_lhs => rw [hz, ← tIplaRescale_tIplaCIter μ lam hN]
    exact tIplaUnrescale_tIplaRescale hN _
  have h3 : tIplaUnrescale N (tIplaCRescaleDrift μ lam N U (tIplaCRescaleIter μ lam N U
      (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀ ω) ⌊t⌋₊)) =
      tIplaCDrift μ lam N U (tIplaCIter μ lam N U
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (tIplaUnrescale N (z₀ ω)) ⌊t⌋₊) := by
    rw [← h2, ← tIplaRescale_tIplaUnrescale hN (tIplaCRescaleIter _ _ _ _ _ _ _),
      tIplaCRescaleDrift_tIplaRescale μ lam hN, tIplaUnrescale_tIplaRescale hN,
      tIplaUnrescale_tIplaRescale hN]
  have h4 (w : tState(dθ, dx, N)) :
      tIplaStatePair (tIplaUnrescale N (Real.sqrt (2 * lam / (N : ℝ)) • w)) i =
        tIplaCNoisePair lam N i w := by
    have hsq : Real.sqrt N * Real.sqrt (2 * lam / (N : ℝ)) = Real.sqrt (2 * lam) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg N)]; congr 1
      field_simp [Nat.cast_ne_zero.mpr hN.ne']
    ext q; rcases q with k | r
    · simp [tIplaStatePair_def, tIplaCNoisePair_def]
    · simp only [tIplaStatePair_def, tIplaPair_apply_inr, tIplaStateParticle_tIplaUnrescale,
        tIplaStateParticle_smul, PiLp.smul_apply, smul_eq_mul, tIplaCNoisePair_def, ← mul_assoc,
        hsq]
  rw [map_sub, tIplaStatePair_sub, h1, h2, map_add, tIplaStatePair_add, h4, map_smul, map_smul, h3,
    tIplaStatePair_smul, tIplaStatePair_smul] at hres
  exact hres

end ConstantsAndSubGrid

/-! ### Part 2: Core `L⁴` increment and `4 * ℓ`-th interpolated moment estimates -/

section CoreIncrementBounds

variable {dθ dx d N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma measurable_tIplaScaledBM_eval_coord (lam s : ℝ) {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P) :
    Measurable (fun ω ↦ tIplaScaledBM lam B s ω) := by
  have h1 : Measurable (fun ω ↦ B (lam * s) ω) := by
    simpa only [Function.comp_def, tIplaVecToFinBM_apply, LinearIsometryEquiv.symm_apply_apply]
      using (tIplaStateEquivFin dθ dx N).symm.continuous.measurable.comp
        (hB.measurable_eval (lam * s))
  simpa only [tIplaScaledBM_apply, Function.comp_def] using
    (continuous_const_smul (Real.sqrt lam)⁻¹).measurable.comp h1

private lemma norm_add_pow_four_le_coord {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 4 ≤ 8 * ‖u‖ ^ 4 + 8 * ‖v‖ ^ 4 := by
  have h1 : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2; nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [← pow_mul] at h2; nlinarith [sq_nonneg (‖u‖ ^ 2 - ‖v‖ ^ 2)]

private lemma add_three_rpow_le_coord {a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : 0 ≤ r) : (a + b + c) ^ r ≤ (3 : ℝ) ^ r * (a ^ r + b ^ r + c ^ r) := by
  have hm : a + b + c ≤ 3 * max a (max b c) := by
    linarith [le_max_left a (max b c), (le_max_left b c).trans (le_max_right a (max b c)),
      (le_max_right b c).trans (le_max_right a (max b c))]
  have hmax {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : (max x y) ^ r ≤ x ^ r + y ^ r := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg hx r)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hy r)
  refine (Real.rpow_le_rpow (by linarith) hm hr).trans ?_
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left ha)]
  exact mul_le_mul_of_nonneg_left ((hmax ha (le_max_of_le_left hb)).trans
    (add_le_add le_rfl (hmax hb hc)) |>.trans_eq (by ring)) (by positivity)

private lemma integrable_norm_rpow_of_le_coord {E : Type*} [NormedAddCommGroup E] {f : Ω → E}
    {g : Ω → ℝ} {r : ℝ} (hf : AEStronglyMeasurable f P) (hg : Integrable g P)
    (hpt : ∀ ω, ‖f ω‖ ^ r ≤ g ω) : Integrable (fun ω ↦ ‖f ω‖ ^ r) P :=
  hg.mono' (hf.norm.aemeasurable.pow_const r).aestronglyMeasurable (.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hpt ω)

private lemma norm_coordDrift_add_pow_four_le {μ lam c : ℝ} {U : tPair(dθ, dx) → ℝ}
    (hμ : 0 < μ) (hN : 0 < N) (hlam_pos : 0 < lam) (hlam_μ : lam * μ < 1 / 4)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (s : tState(dθ, dx, N)) (i : Fin N) (g : tPair(dθ, dx)) :
    ‖c • lam • tIplaStatePair (tIplaCDrift μ lam N U s) i + g‖ ^ 4 ≤
      lam ^ 2 * (4 * μ ^ 2 * ‖tIplaStatePair s i‖ ^ 4 + 64 * (1 + (dθ : ℝ) + dx) ^ 2) +
        8 * ‖g‖ ^ 4 := by
  have hc_le : ‖c • lam • tIplaStatePair (tIplaCDrift μ lam N U s) i‖ ≤
      ‖lam • tIplaStatePair (tIplaCDrift μ lam N U s) i‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc0]; exact mul_le_of_le_one_left (norm_nonneg _) hc1
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) hc_le 2).trans
    (norm_sq_tIplaCDrift_smul_pair_le μ hN hlam_pos U s i)
  have h4 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
  rw [← pow_mul] at h4
  have hlam_sq : lam ^ 2 * μ ^ 2 ≤ 1 / 16 := by nlinarith [mul_pos hlam_pos hμ]
  have h8 : 8 * lam ^ 4 * μ ^ 4 * ‖tIplaStatePair s i‖ ^ 4 ≤
      (1 / 2 : ℝ) * lam ^ 2 * μ ^ 2 * ‖tIplaStatePair s i‖ ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hlam_sq (mul_nonneg (sq_nonneg lam)
      (pow_nonneg (norm_nonneg (tIplaStatePair s i)) 4))]
  have hd_le : ((dθ : ℝ) + dx) ^ 2 ≤ (1 + (dθ : ℝ) + dx) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ (dθ : ℝ) + dx by positivity]
  nlinarith [norm_add_pow_four_le_coord (c • lam • tIplaStatePair (tIplaCDrift μ lam N U s) i) g,
    sq_nonneg (2 * lam ^ 2 * μ ^ 2 * ‖tIplaStatePair s i‖ ^ 2 - 2 * lam * ((dθ : ℝ) + dx)),
    mul_le_mul_of_nonneg_left hd_le (by positivity : 0 ≤ 64 * lam ^ 2)]

private lemma norm_smul_tIplaCDrift_pair_le {μ lam : ℝ} (hμ : 0 < μ) (hN : 0 < N)
    (hlam_pos : 0 < lam) (hlam_μ : lam * μ < 1 / 4) (U : tPair(dθ, dx) → ℝ)
    (s : tState(dθ, dx, N)) (i : Fin N) :
    ‖lam • tIplaStatePair (tIplaCDrift μ lam N U s) i‖ ≤
      ‖tIplaStatePair s i‖ + √(1 / (2 * μ)) * √(1 + (dθ : ℝ) + dx) := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have h1 : 2 * lam ^ 2 * μ ^ 2 ≤ 1 := by nlinarith [mul_pos hlam_pos hμ]
  have h2 : 2 * lam ≤ 1 / (2 * μ) := by
    have : lam ≤ 1 / (4 * μ) := (lt_div_iff₀ (by positivity : 0 < 4 * μ)).mpr (by linarith) |>.le
    exact (mul_le_mul_of_nonneg_left this zero_le_two).trans_eq (by ring)
  have h3 : 2 * lam * ((dθ : ℝ) + dx) ≤ (1 / (2 * μ)) * (1 + (dθ : ℝ) + dx) := by
    have hd : (dθ : ℝ) + dx ≤ 1 + (dθ : ℝ) + dx := by linarith
    exact (mul_le_mul h2 hd (by positivity) (by positivity))
  rw [add_sq, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [norm_sq_tIplaCDrift_smul_pair_le μ hN hlam_pos U s i,
    sq_nonneg ‖tIplaStatePair s i‖, mul_nonneg (norm_nonneg (tIplaStatePair s i))
      (mul_nonneg (Real.sqrt_nonneg (1 / (2 * μ))) (Real.sqrt_nonneg (1 + (dθ : ℝ) + dx)))]

private lemma cDrift_step_pow_four_core {μ lam ℓ M₀ c : ℝ} {U : tPair(dθ, dx) → ℝ}
    (hμ : 0 < μ) (hN : 0 < N) (hlam0 : 0 ≤ lam) (hlam_μ : lam * μ < 1 / 4)
    {z₀ : Ω → tState(dθ, dx, N)} (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hV4 : ∀ n i, Integrable (fun ω ↦ ‖tIplaCPair μ lam N U B z₀ n i ω‖ ^ (2 * (2 : ℝ))) P ∧
      ∫ ω, ‖tIplaCPair μ lam N U B z₀ n i ω‖ ^ (2 * (2 : ℝ)) ∂P ≤
        tIplaCMomentConst 2 μ (tIplaDissipConst μ U) M₀ * (1 + (dθ : ℝ) + dx) ^ (2 : ℝ))
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (r s : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) (hs1 : s - r ≤ 1)
    (n : ℕ) (i : Fin N) :
    Integrable (fun ω ↦ ‖c • lam • tIplaStatePair (tIplaCDrift μ lam N U
        (tIplaCIter μ lam N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω)
          (tIplaUnrescale N (z₀ ω)) n)) i +
        tIplaCNoisePair lam N i (tIplaScaledBM lam B s ω - tIplaScaledBM lam B r ω)‖ ^ 4) P ∧
      ∫ ω, ‖c • lam • tIplaStatePair (tIplaCDrift μ lam N U
          (tIplaCIter μ lam N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω)
            (tIplaUnrescale N (z₀ ω)) n)) i +
          tIplaCNoisePair lam N i (tIplaScaledBM lam B s ω - tIplaScaledBM lam B r ω)‖ ^ 4 ∂P ≤
        lam ^ 2 * tIplaCIncrConst μ (tIplaDissipConst μ U) M₀ * (1 + (dθ : ℝ) + dx) ^ 2 := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · simp only [zero_smul, smul_zero, add_zero, tIplaCNoisePair_def, mul_zero, zero_div,
      Real.sqrt_zero, tIplaPair_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact ⟨integrable_zero _ _ P, by simp⟩
  · let S_n ω := tIplaCIter μ lam N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω)
      (tIplaUnrescale N (z₀ ω)) n
    let G ω := tIplaCNoisePair lam N i (tIplaScaledBM lam B s ω - tIplaScaledBM lam B r ω)
    let D ω := c • lam • tIplaStatePair (tIplaCDrift μ lam N U (S_n ω)) i + G ω
    have hS_asm := aestronglyMeasurable_tIplaCIter (μ := μ) U hB hz₀.1 hlam_pos n
    have hDr_meas : Measurable (fun s₀ ↦ c • lam • tIplaStatePair (tIplaCDrift μ lam N U s₀) i) :=
      (((tIplaStatePairCLM dθ dx N i).continuous.measurable.comp
        (measurable_tIplaCDrift μ lam N U)).const_smul lam).const_smul c
    have hG_meas : Measurable G := (tIplaCNoisePairCLM dθ dx N lam i).continuous.measurable.comp
      ((measurable_tIplaScaledBM_eval_coord lam s hB).sub
        (measurable_tIplaScaledBM_eval_coord lam r hB))
    have hD_asm : AEStronglyMeasurable D P :=
      ((hDr_meas.comp_aemeasurable hS_asm.aemeasurable).aestronglyMeasurable).add
        hG_meas.aestronglyMeasurable
    obtain ⟨hV4_int, hV4_le⟩ := hV4 n i
    obtain ⟨hG4_int, hG4_le⟩ := integral_norm_rpow_tIplaCNoisePair_sub_le (q := 2) hN hlam_pos
      two_pos hB hr hrs i
    rw [show max (1 : ℝ) (2 * 2 - 1) = 3 by norm_num] at hG4_le
    simp only [show 2 * (2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_two]
      at hV4_int hV4_le hG4_int hG4_le
    let g1 ω := lam ^ 2 * (4 * μ ^ 2 * ‖tIplaCPair μ lam N U B z₀ n i ω‖ ^ 4 +
      64 * (1 + (dθ : ℝ) + dx) ^ 2)
    have hpt ω : ‖D ω‖ ^ 4 ≤ g1 ω + 8 * ‖G ω‖ ^ 4 :=
      norm_coordDrift_add_pow_four_le hμ hN hlam_pos hlam_μ hc0 hc1 (S_n ω) i (G ω)
    have hg1_int : Integrable g1 P :=
      ((hV4_int.const_mul (4 * μ ^ 2)).add (integrable_const _)).const_mul (lam ^ 2)
    have hrhs_int : Integrable (fun ω ↦ g1 ω + 8 * ‖G ω‖ ^ 4) P := hg1_int.add (hG4_int.const_mul 8)
    have hD4_int : Integrable (fun ω ↦ ‖D ω‖ ^ 4) P := by
      simpa only [Real.rpow_natCast] using integrable_norm_rpow_of_le_coord (f := D) (r := (4 : ℕ))
        hD_asm hrhs_int fun ω ↦ by simpa only [Real.rpow_natCast] using hpt ω
    refine ⟨hD4_int, ?_⟩
    have hm := integral_mono hD4_int hrhs_int hpt
    have hg1_eq : ∫ ω, g1 ω ∂P = lam ^ 2 * (4 * μ ^ 2 *
        ∫ ω, ‖tIplaCPair μ lam N U B z₀ n i ω‖ ^ 4 ∂P + 64 * (1 + (dθ : ℝ) + dx) ^ 2) := by
      dsimp [g1]; rw [integral_const_mul, integral_add (hV4_int.const_mul _) (integrable_const _),
        integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul]
    rw [integral_add hg1_int (hG4_int.const_mul 8), hg1_eq, integral_const_mul] at hm
    have hd2 : ((dθ : ℝ) + dx) ^ 2 ≤ (1 + (dθ : ℝ) + dx) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ (dθ : ℝ) + dx by positivity]
    have hsr2 : (s - r) ^ 2 ≤ 1 := by nlinarith [sub_nonneg.mpr hrs]
    have hG_step : 8 * ∫ ω, ‖G ω‖ ^ 4 ∂P ≤ 288 * lam ^ 2 * (1 + (dθ : ℝ) + dx) ^ 2 := by
      have hg' : ∫ ω, ‖G ω‖ ^ 4 ∂P ≤ 36 * lam ^ 2 * (1 + (dθ : ℝ) + dx) ^ 2 := by
        have h1 : 3 ^ 2 * (2 * lam * ((dθ : ℝ) + dx)) ^ 2 * (s - r) ^ 2 ≤
            36 * lam ^ 2 * ((dθ : ℝ) + dx) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hsr2
            (by positivity : 0 ≤ 3 ^ 2 * (2 * lam * ((dθ : ℝ) + dx)) ^ 2)
          linarith [show 3 ^ 2 * (2 * lam * ((dθ : ℝ) + dx)) ^ 2 * 1 =
            36 * lam ^ 2 * ((dθ : ℝ) + dx) ^ 2 by ring]
        exact (hG4_le.trans h1).trans (mul_le_mul_of_nonneg_left hd2 (by positivity))
      exact (mul_le_mul_of_nonneg_left hg' (by norm_num)).trans_eq (by ring)
    have hV_step : lam ^ 2 * (4 * μ ^ 2 * ∫ ω, ‖tIplaCPair μ lam N U B z₀ n i ω‖ ^ 4 ∂P +
        64 * (1 + (dθ : ℝ) + dx) ^ 2) ≤ lam ^ 2 * (4 * μ ^ 2 *
          tIplaCMomentConst 2 μ (tIplaDissipConst μ U) M₀ + 64) * (1 + (dθ : ℝ) + dx) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hV4_le (by positivity : 0 ≤ 4 * μ ^ 2)
      exact (mul_le_mul_of_nonneg_left (add_le_add this le_rfl) (sq_nonneg lam)).trans_eq (by ring)
    exact (hm.trans (add_le_add hV_step hG_step)).trans_eq (by dsimp [tIplaCIncrConst]; ring)

private lemma cInterpPair_four_ell_core {μ lam ℓ M₀ : ℝ} {U : tPair(dθ, dx) → ℝ}
    (hμ : 0 < μ) (hN : 0 < N) (hlam0 : 0 ≤ lam) (hlam_μ : lam * μ < 1 / 4) (hℓ : 0 < ℓ)
    {z₀ : Ω → tState(dθ, dx, N)} (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hV4ℓ : ∀ n i, Integrable (fun ω ↦ ‖tIplaCPair μ lam N U B z₀ n i ω‖ ^ (4 * ℓ)) P ∧
      ∫ ω, ‖tIplaCPair μ lam N U B z₀ n i ω‖ ^ (4 * ℓ) ∂P ≤
        tIplaCFourellConst ℓ μ (tIplaDissipConst μ U) M₀ * (1 + (dθ : ℝ) + dx) ^ (2 * ℓ))
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    Integrable (fun ω ↦ ‖tIplaCInterpPair μ lam N U B z₀ t i ω‖ ^ (4 * ℓ)) P ∧
      ∫ ω, ‖tIplaCInterpPair μ lam N U B z₀ t i ω‖ ^ (4 * ℓ) ∂P ≤
        tIplaCInterpFourEllConst ℓ μ (tIplaDissipConst μ U) M₀ *
          (1 + (dθ : ℝ) + dx) ^ (2 * ℓ) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  obtain ⟨hB0, hB_cont⟩ := isStandardBrownianVec_init_and_cont_coord hB
  let D_dim : ℝ := 1 + (dθ : ℝ) + dx
  have hD_pos : 1 ≤ D_dim := by dsimp [D_dim]; linarith [show (0 : ℝ) ≤ (dθ : ℝ) + dx by positivity]
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · have hveq ω : tIplaCInterpPair μ 0 N U B z₀ t i ω = tIplaCPair μ 0 N U B z₀ ⌊t⌋₊ i ω := by
      have hs := tIplaCInterpPair_sub_floor_eq μ 0 hN U hB0 hB_cont z₀ ht i ω
      simpa [tIplaCNoisePair_def, sub_eq_zero] using hs
    obtain ⟨hint, hle⟩ := hV4ℓ ⌊t⌋₊ i
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * ℓ) := Real.one_le_rpow (by norm_num) (by positivity)
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (4 * ℓ) := Real.one_le_rpow (by norm_num) (by positivity)
    have hF_nn := tIplaCFourellConst_nonneg (ℓ := ℓ) hμ hb_nn hz₀.2.1
    have hconst_le : tIplaCFourellConst ℓ μ (tIplaDissipConst μ U) M₀ ≤
        tIplaCInterpFourEllConst ℓ μ (tIplaDissipConst μ U) M₀ := by
      dsimp [tIplaCInterpFourEllConst]
      calc tIplaCFourellConst ℓ μ (tIplaDissipConst μ U) M₀
          = 1 * (1 * tIplaCFourellConst ℓ μ (tIplaDissipConst μ U) M₀ + 0 + 0) := by ring
        _ ≤ _ := by gcongr <;> positivity
    simp_rw [hveq]
    exact ⟨hint, hle.trans (mul_le_mul_of_nonneg_right hconst_le (by positivity))⟩
  · let S_fl ω := tIplaCIter μ lam N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω)
      (tIplaUnrescale N (z₀ ω)) ⌊t⌋₊
    let V_fl ω := tIplaCPair μ lam N U B z₀ ⌊t⌋₊ i ω
    let G ω := tIplaCNoisePair lam N i (tIplaScaledBM lam B t ω - tIplaScaledBM lam B (⌊t⌋₊ : ℝ) ω)
    have hVbar_eq ω : tIplaCInterpPair μ lam N U B z₀ t i ω = V_fl ω +
        (t - (⌊t⌋₊ : ℝ)) • lam • tIplaStatePair (tIplaCDrift μ lam N U (S_fl ω)) i + G ω := by
      rw [eq_add_of_sub_eq (tIplaCInterpPair_sub_floor_eq μ lam hN U hB0 hB_cont z₀ ht i ω)]; abel
    have hS_asm := aestronglyMeasurable_tIplaCIter (μ := μ) U hB hz₀.1 hlam_pos ⌊t⌋₊
    have hV_asm : AEStronglyMeasurable V_fl P :=
      (tIplaStatePairCLM dθ dx N i).continuous.comp_aestronglyMeasurable hS_asm
    have hDr_asm : AEStronglyMeasurable
        (fun ω ↦ (t - (⌊t⌋₊ : ℝ)) • lam • tIplaStatePair (tIplaCDrift μ lam N U (S_fl ω)) i) P :=
      (((((tIplaStatePairCLM dθ dx N i).continuous.measurable.comp
        (measurable_tIplaCDrift μ lam N U)).const_smul lam).const_smul
          (t - (⌊t⌋₊ : ℝ))).comp_aemeasurable hS_asm.aemeasurable).aestronglyMeasurable
    have hG_meas : Measurable G := (tIplaCNoisePairCLM dθ dx N lam i).continuous.measurable.comp
      ((measurable_tIplaScaledBM_eval_coord lam t hB).sub
        (measurable_tIplaScaledBM_eval_coord lam (⌊t⌋₊ : ℝ) hB))
    have hVbar_asm : AEStronglyMeasurable (fun ω ↦ tIplaCInterpPair μ lam N U B z₀ t i ω) P := by
      rw [funext hVbar_eq]; exact (hV_asm.add hDr_asm).add hG_meas.aestronglyMeasurable
    have hpt_norm ω : ‖tIplaCInterpPair μ lam N U B z₀ t i ω‖ ≤
        2 * ‖V_fl ω‖ + √(1 / (2 * μ)) * √D_dim + ‖G ω‖ := by
      rw [hVbar_eq ω]
      have h3 : ‖(t - (⌊t⌋₊ : ℝ)) • lam • tIplaStatePair (tIplaCDrift μ lam N U (S_fl ω)) i‖ ≤
          ‖lam • tIplaStatePair (tIplaCDrift μ lam N U (S_fl ω)) i‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht))]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one t).le)
      linarith [norm_add_le (V_fl ω + (t - (⌊t⌋₊ : ℝ)) • lam •
          tIplaStatePair (tIplaCDrift μ lam N U (S_fl ω)) i) (G ω),
        norm_add_le (V_fl ω) ((t - (⌊t⌋₊ : ℝ)) • lam •
          tIplaStatePair (tIplaCDrift μ lam N U (S_fl ω)) i),
        norm_smul_tIplaCDrift_pair_le hμ hN hlam_pos hlam_μ U (S_fl ω) i]
    have hpt_rpow ω : ‖tIplaCInterpPair μ lam N U B z₀ t i ω‖ ^ (4 * ℓ) ≤
        (3 : ℝ) ^ (4 * ℓ) * ((2 : ℝ) ^ (4 * ℓ) * ‖V_fl ω‖ ^ (4 * ℓ) +
          (1 / (2 * μ)) ^ (2 * ℓ) * D_dim ^ (2 * ℓ) + ‖G ω‖ ^ (4 * ℓ)) := by
      have hr2 := add_three_rpow_le_coord (by positivity : 0 ≤ 2 * ‖V_fl ω‖)
        (by positivity : 0 ≤ √(1 / (2 * μ)) * √D_dim) (norm_nonneg (G ω))
        (by positivity : 0 ≤ 4 * ℓ)
      have hsq : (√(1 / (2 * μ)) * √D_dim) ^ (4 * ℓ) =
          (1 / (2 * μ)) ^ (2 * ℓ) * D_dim ^ (2 * ℓ) := by
        rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by dsimp [D_dim]; positivity)]
        congr 1 <;> (congr 1; ring)
      rw [Real.mul_rpow zero_le_two (norm_nonneg _), hsq] at hr2
      exact (Real.rpow_le_rpow (norm_nonneg _) (hpt_norm ω) (by positivity)).trans hr2
    obtain ⟨hV4ℓ_int, hV4ℓ_le⟩ := hV4ℓ ⌊t⌋₊ i
    obtain ⟨hG4ℓ_int, hG4ℓ_bd⟩ := integral_norm_rpow_tIplaCNoisePair_sub_le (q := 2 * ℓ) hN hlam_pos
      (by positivity : 0 < 2 * ℓ) hB (Nat.cast_nonneg ⌊t⌋₊) (Nat.floor_le ht) i
    rw [show 2 * (2 * ℓ) = 4 * ℓ by ring] at hG4ℓ_int hG4ℓ_bd
    have hrhs_int : Integrable (fun ω ↦ (3 : ℝ) ^ (4 * ℓ) * ((2 : ℝ) ^ (4 * ℓ) *
        ‖V_fl ω‖ ^ (4 * ℓ) + (1 / (2 * μ)) ^ (2 * ℓ) * D_dim ^ (2 * ℓ) + ‖G ω‖ ^ (4 * ℓ))) P :=
      (((hV4ℓ_int.const_mul _).add (integrable_const _)).add hG4ℓ_int).const_mul _
    have hVbar_int := integrable_norm_rpow_of_le_coord
      (f := fun ω ↦ tIplaCInterpPair μ lam N U B z₀ t i ω) hVbar_asm hrhs_int hpt_rpow
    refine ⟨hVbar_int, ?_⟩
    have hm := integral_mono hVbar_int hrhs_int hpt_rpow
    have hadd3 : ∫ a, (2 : ℝ) ^ (4 * ℓ) * ‖V_fl a‖ ^ (4 * ℓ) +
        (1 / (2 * μ)) ^ (2 * ℓ) * D_dim ^ (2 * ℓ) + ‖G a‖ ^ (4 * ℓ) ∂P =
        ((2 : ℝ) ^ (4 * ℓ) * ∫ a, ‖V_fl a‖ ^ (4 * ℓ) ∂P +
          (1 / (2 * μ)) ^ (2 * ℓ) * D_dim ^ (2 * ℓ)) + ∫ a, ‖G a‖ ^ (4 * ℓ) ∂P :=
      (integral_add (Integrable.add (hV4ℓ_int.const_mul _) (integrable_const _)) hG4ℓ_int).trans
        (congrArg (· + ∫ a, ‖G a‖ ^ (4 * ℓ) ∂P)
          ((integral_add (hV4ℓ_int.const_mul _) (integrable_const _)).trans
            (by rw [integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul])))
    rw [integral_const_mul, hadd3] at hm
    have hG4ℓ_le : ∫ ω, ‖G ω‖ ^ (4 * ℓ) ∂P ≤ (2 * max 1 (4 * ℓ - 1)) ^ (2 * ℓ) *
        (1 / (4 * μ)) ^ (2 * ℓ) * D_dim ^ (2 * ℓ) := by
      have hlam_ub : lam ≤ 1 / (4 * μ) :=
        (lt_div_iff₀ (by positivity : 0 < 4 * μ)).mpr (by linarith) |>.le
      have hsr : (t - (⌊t⌋₊ : ℝ)) ^ (2 * ℓ) ≤ 1 := Real.rpow_le_one
        (sub_nonneg.mpr (Nat.floor_le ht))
        (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one t).le) (by positivity)
      have hprod : 2 * lam * ((dθ : ℝ) + dx) ≤ 2 * (1 / (4 * μ)) * D_dim := by
        have hd : (dθ : ℝ) + dx ≤ D_dim := by dsimp [D_dim]; linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left hlam_ub zero_le_two) hd
          (by positivity) (by positivity)
      have hp1 : (2 * lam * ((dθ : ℝ) + dx)) ^ (2 * ℓ) ≤
          (2 : ℝ) ^ (2 * ℓ) * (1 / (4 * μ)) ^ (2 * ℓ) * D_dim ^ (2 * ℓ) :=
        (Real.rpow_le_rpow (by positivity) hprod (by positivity)).trans_eq
          (by rw [Real.mul_rpow (by positivity) (zero_le_one.trans hD_pos),
            Real.mul_rpow zero_le_two (by positivity)])
      calc ∫ ω, ‖G ω‖ ^ (4 * ℓ) ∂P
          ≤ max 1 (4 * ℓ - 1) ^ (2 * ℓ) * (2 * lam * ((dθ : ℝ) + dx)) ^ (2 * ℓ) * 1 :=
            hG4ℓ_bd.trans (mul_le_mul_of_nonneg_left hsr (by positivity))
        _ ≤ max 1 (4 * ℓ - 1) ^ (2 * ℓ) *
              ((2 : ℝ) ^ (2 * ℓ) * (1 / (4 * μ)) ^ (2 * ℓ) * D_dim ^ (2 * ℓ)) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hp1 (by positivity)
        _ = (2 * max 1 (4 * ℓ - 1)) ^ (2 * ℓ) * (1 / (4 * μ)) ^ (2 * ℓ) * D_dim ^ (2 * ℓ) := by
            rw [Real.mul_rpow zero_le_two (le_max_of_le_left zero_le_one)]; ring
    refine hm.trans ?_
    calc (3 : ℝ) ^ (4 * ℓ) * ((2 : ℝ) ^ (4 * ℓ) * ∫ ω, ‖V_fl ω‖ ^ (4 * ℓ) ∂P +
          (1 / (2 * μ)) ^ (2 * ℓ) * D_dim ^ (2 * ℓ) + ∫ ω, ‖G ω‖ ^ (4 * ℓ) ∂P)
        ≤ (3 : ℝ) ^ (4 * ℓ) * ((2 : ℝ) ^ (4 * ℓ) *
            (tIplaCFourellConst ℓ μ (tIplaDissipConst μ U) M₀ * D_dim ^ (2 * ℓ)) +
            (1 / (2 * μ)) ^ (2 * ℓ) * D_dim ^ (2 * ℓ) +
            (2 * max 1 (4 * ℓ - 1)) ^ (2 * ℓ) * (1 / (4 * μ)) ^ (2 * ℓ) * D_dim ^ (2 * ℓ)) := by
          gcongr
      _ = tIplaCInterpFourEllConst ℓ μ (tIplaDissipConst μ U) M₀ * D_dim ^ (2 * ℓ) := by
          dsimp [tIplaCInterpFourEllConst]; ring

end CoreIncrementBounds

/-! ### Part 3: Exported increment, interpolation moment, and `MemLp` theorems -/

section ExportedCoordIncrements

variable {dθ dx d N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Uniform-in-`(N, n, lam)` `L⁴` one-step pair increment bound for `tIPLAc` under
`HasCoordDissipativity`. -/
theorem lemma6_tIPLAc_coordDissip_increment_l4 {μ lam ℓ M₀ : ℝ} {U : tPair(dθ, dx) → ℝ}
    (hU : HasCoordDissipativity μ U) (hN : 0 < N) (hlam0 : 0 ≤ lam) (hlam : lam < 1 / (4 * μ))
    (hℓ : 0 ≤ ℓ) {z₀ : Ω → tState(dθ, dx, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) (i : Fin N) :
    Integrable (fun ω ↦ ‖tIplaCPair μ lam N U B z₀ (n + 1) i ω -
        tIplaCPair μ lam N U B z₀ n i ω‖ ^ 4) P ∧
      ∫ ω, ‖tIplaCPair μ lam N U B z₀ (n + 1) i ω -
          tIplaCPair μ lam N U B z₀ n i ω‖ ^ 4 ∂P ≤
        lam ^ 2 * tIplaCIncrConst μ (tIplaDissipConst μ U) M₀ * (1 + (dθ : ℝ) + dx) ^ 2 := by
  have hμ : 0 < μ := hU.1
  have hμlam : lam * μ < 1 / 4 := by linarith [(lt_div_iff₀ (by positivity : 0 < 4 * μ)).mp hlam]
  rw [show (fun ω ↦ ‖tIplaCPair μ lam N U B z₀ (n + 1) i ω -
      tIplaCPair μ lam N U B z₀ n i ω‖ ^ 4) = fun ω ↦ ‖(1 : ℝ) • lam • tIplaStatePair
        (tIplaCDrift μ lam N U (tIplaCIter μ lam N U
          (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (tIplaUnrescale N (z₀ ω)) n)) i +
      tIplaCNoisePair lam N i (tIplaScaledBM lam B ((n : ℝ) + 1) ω -
        tIplaScaledBM lam B (n : ℝ) ω)‖ ^ 4 from
    funext fun ω ↦ congrArg (fun x ↦ ‖x‖ ^ 4) (by
      have hstep : tIplaCPair μ lam N U B z₀ (n + 1) i ω = _ := tIplaCIter_succ_pair ..
      rw [hstep, tIplaCDetPair_def, tIplaStatePair_add, tIplaStatePair_smul,
        tIplaBMIncrement_apply, one_smul]
      abel)]
  exact cDrift_step_pow_four_core hμ hN hlam0 hμlam hz₀ hB
    (fun k j ↦ lemma6_tIPLAc_coordDissip_rpow_moment hU hN hlam0 hlam (q := 2)
      (by norm_num) (by linarith) hz₀ hB hzB k j)
    zero_le_one le_rfl (n : ℝ) ((n : ℝ) + 1) (Nat.cast_nonneg n) (by linarith) (by linarith) n i

/-- Uniform-in-`(N, n, lam)` `L⁴` one-step pair increment bound for `tIPLAc` under
`HasCoupledCoordDissipativity`. -/
theorem lemma6_tIPLAc_coupledCoordDissip_increment_l4 {μ ρ lam ℓ M₀ : ℝ} {U : tPair(d, d) → ℝ}
    (hU : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1 / (8 * μ)) (hℓ : 0 ≤ ℓ) {z₀ : Ω → tState(d, d, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(d, d, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) (i : Fin N) :
    Integrable (fun ω ↦ ‖tIplaCPair μ lam N U B z₀ (n + 1) i ω -
        tIplaCPair μ lam N U B z₀ n i ω‖ ^ 4) P ∧
      ∫ ω, ‖tIplaCPair μ lam N U B z₀ (n + 1) i ω -
          tIplaCPair μ lam N U B z₀ n i ω‖ ^ 4 ∂P ≤
        lam ^ 2 * tIplaCIncrConst μ (tIplaDissipConst μ U) M₀ * (1 + (d : ℝ) + d) ^ 2 := by
  have hμ : 0 < μ := hU.1
  have hμlam : lam * μ < 1 / 4 := by
    have : lam * μ < 1 / 8 := by linarith [(lt_div_iff₀ (by positivity : 0 < 8 * μ)).mp hlam]
    linarith
  rw [show (fun ω ↦ ‖tIplaCPair μ lam N U B z₀ (n + 1) i ω -
      tIplaCPair μ lam N U B z₀ n i ω‖ ^ 4) = fun ω ↦ ‖(1 : ℝ) • lam • tIplaStatePair
        (tIplaCDrift μ lam N U (tIplaCIter μ lam N U
          (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (tIplaUnrescale N (z₀ ω)) n)) i +
      tIplaCNoisePair lam N i (tIplaScaledBM lam B ((n : ℝ) + 1) ω -
        tIplaScaledBM lam B (n : ℝ) ω)‖ ^ 4 from
    funext fun ω ↦ congrArg (fun x ↦ ‖x‖ ^ 4) (by
      have hstep : tIplaCPair μ lam N U B z₀ (n + 1) i ω = _ := tIplaCIter_succ_pair ..
      rw [hstep, tIplaCDetPair_def, tIplaStatePair_add, tIplaStatePair_smul,
        tIplaBMIncrement_apply, one_smul]
      abel)]
  exact cDrift_step_pow_four_core hμ hN hlam0 hμlam hz₀ hB
    (fun k j ↦ lemma6_tIPLAc_coupledCoordDissip_rpow_moment hU hN hlam0 hlam (q := 2)
      (by norm_num) (by linarith) hz₀ hB hzB k j)
    zero_le_one le_rfl (n : ℝ) ((n : ℝ) + 1) (Nat.cast_nonneg n) (by linarith) (by linarith) n i

private lemma cInterpPair_sub_floor_pow_four_coordDissip_pack {μ lam ℓ M₀ : ℝ}
    {U : tPair(dθ, dx) → ℝ} (hU : HasCoordDissipativity μ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1 / (4 * μ)) (hℓ : 0 ≤ ℓ) {z₀ : Ω → tState(dθ, dx, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    Integrable (fun ω ↦ ‖tIplaCInterpPair μ lam N U B z₀ t i ω -
        tIplaCPair μ lam N U B z₀ ⌊t⌋₊ i ω‖ ^ 4) P ∧
      ∫ ω, ‖tIplaCInterpPair μ lam N U B z₀ t i ω -
          tIplaCPair μ lam N U B z₀ ⌊t⌋₊ i ω‖ ^ 4 ∂P ≤
        lam ^ 2 * tIplaCIncrConst μ (tIplaDissipConst μ U) M₀ * (1 + (dθ : ℝ) + dx) ^ 2 := by
  obtain ⟨hB0, hB_cont⟩ := isStandardBrownianVec_init_and_cont_coord hB
  have hμ : 0 < μ := hU.1
  have hμlam : lam * μ < 1 / 4 := by linarith [(lt_div_iff₀ (by positivity : 0 < 4 * μ)).mp hlam]
  rw [show (fun ω ↦ ‖tIplaCInterpPair μ lam N U B z₀ t i ω -
      tIplaCPair μ lam N U B z₀ ⌊t⌋₊ i ω‖ ^ 4) = fun ω ↦ ‖(t - (⌊t⌋₊ : ℝ)) • lam • tIplaStatePair
        (tIplaCDrift μ lam N U (tIplaCIter μ lam N U
          (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (tIplaUnrescale N (z₀ ω)) ⌊t⌋₊)) i +
      tIplaCNoisePair lam N i (tIplaScaledBM lam B t ω - tIplaScaledBM lam B (⌊t⌋₊ : ℝ) ω)‖ ^ 4 from
    funext fun ω ↦ congrArg (fun x ↦ ‖x‖ ^ 4)
      (tIplaCInterpPair_sub_floor_eq μ lam hN U hB0 hB_cont z₀ ht i ω)]
  exact cDrift_step_pow_four_core hμ hN hlam0 hμlam hz₀ hB
    (fun k j ↦ lemma6_tIPLAc_coordDissip_rpow_moment hU hN hlam0 hlam (q := 2)
      (by norm_num) (by linarith) hz₀ hB hzB k j)
    (sub_nonneg.mpr (Nat.floor_le ht)) (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one t).le)
    (⌊t⌋₊ : ℝ) t (Nat.cast_nonneg ⌊t⌋₊) (Nat.floor_le ht)
    (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one t).le) ⌊t⌋₊ i

private lemma cInterpPair_sub_floor_pow_four_coupled_pack {μ ρ lam ℓ M₀ : ℝ}
    {U : tPair(d, d) → ℝ} (hU : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1 / (8 * μ)) (hℓ : 0 ≤ ℓ) {z₀ : Ω → tState(d, d, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(d, d, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    Integrable (fun ω ↦ ‖tIplaCInterpPair μ lam N U B z₀ t i ω -
        tIplaCPair μ lam N U B z₀ ⌊t⌋₊ i ω‖ ^ 4) P ∧
      ∫ ω, ‖tIplaCInterpPair μ lam N U B z₀ t i ω -
          tIplaCPair μ lam N U B z₀ ⌊t⌋₊ i ω‖ ^ 4 ∂P ≤
        lam ^ 2 * tIplaCIncrConst μ (tIplaDissipConst μ U) M₀ * (1 + (d : ℝ) + d) ^ 2 := by
  obtain ⟨hB0, hB_cont⟩ := isStandardBrownianVec_init_and_cont_coord hB
  have hμ : 0 < μ := hU.1
  have hμlam : lam * μ < 1 / 4 := by
    have : lam * μ < 1 / 8 := by linarith [(lt_div_iff₀ (by positivity : 0 < 8 * μ)).mp hlam]
    linarith
  rw [show (fun ω ↦ ‖tIplaCInterpPair μ lam N U B z₀ t i ω -
      tIplaCPair μ lam N U B z₀ ⌊t⌋₊ i ω‖ ^ 4) = fun ω ↦ ‖(t - (⌊t⌋₊ : ℝ)) • lam • tIplaStatePair
        (tIplaCDrift μ lam N U (tIplaCIter μ lam N U
          (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (tIplaUnrescale N (z₀ ω)) ⌊t⌋₊)) i +
      tIplaCNoisePair lam N i (tIplaScaledBM lam B t ω - tIplaScaledBM lam B (⌊t⌋₊ : ℝ) ω)‖ ^ 4 from
    funext fun ω ↦ congrArg (fun x ↦ ‖x‖ ^ 4)
      (tIplaCInterpPair_sub_floor_eq μ lam hN U hB0 hB_cont z₀ ht i ω)]
  exact cDrift_step_pow_four_core hμ hN hlam0 hμlam hz₀ hB
    (fun k j ↦ lemma6_tIPLAc_coupledCoordDissip_rpow_moment hU hN hlam0 hlam (q := 2)
      (by norm_num) (by linarith) hz₀ hB hzB k j)
    (sub_nonneg.mpr (Nat.floor_le ht)) (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one t).le)
    (⌊t⌋₊ : ℝ) t (Nat.cast_nonneg ⌊t⌋₊) (Nat.floor_le ht)
    (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one t).le) ⌊t⌋₊ i

/-- `L⁴` integrability of `\overline{V}_t^{i,λ,c} - V_{⌊t⌋}^{i,λ,c}` under `A3-i`. -/
theorem integrable_tIplaCInterpPair_sub_floor_pow_four_coordDissip {μ lam ℓ M₀ : ℝ}
    {U : tPair(dθ, dx) → ℝ} (hU : HasCoordDissipativity μ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1 / (4 * μ)) (hℓ : 0 ≤ ℓ) {z₀ : Ω → tState(dθ, dx, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    Integrable (fun ω ↦ ‖tIplaCInterpPair μ lam N U B z₀ t i ω -
      tIplaCPair μ lam N U B z₀ ⌊t⌋₊ i ω‖ ^ 4) P :=
  (cInterpPair_sub_floor_pow_four_coordDissip_pack hU hN hlam0 hlam hℓ hz₀ hB hzB ht i).1

/-- Uniform-in-`(N, t, lam)` `L⁴` bound on `\overline{V}_t^{i,λ,c} - V_{⌊t⌋}^{i,λ,c}` under
`A3-i`. -/
theorem integral_tIplaCInterpPair_sub_floor_pow_four_le_coordDissip {μ lam ℓ M₀ : ℝ}
    {U : tPair(dθ, dx) → ℝ} (hU : HasCoordDissipativity μ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1 / (4 * μ)) (hℓ : 0 ≤ ℓ) {z₀ : Ω → tState(dθ, dx, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    ∫ ω, ‖tIplaCInterpPair μ lam N U B z₀ t i ω - tIplaCPair μ lam N U B z₀ ⌊t⌋₊ i ω‖ ^ 4 ∂P ≤
      lam ^ 2 * tIplaCIncrConst μ (tIplaDissipConst μ U) M₀ * (1 + (dθ : ℝ) + dx) ^ 2 :=
  (cInterpPair_sub_floor_pow_four_coordDissip_pack hU hN hlam0 hlam hℓ hz₀ hB hzB ht i).2

/-- `L⁴` integrability of `\overline{V}_t^{i,λ,c} - V_{⌊t⌋}^{i,λ,c}` under `A3-ii`. -/
theorem integrable_tIplaCInterpPair_sub_floor_pow_four_coupledCoordDissip {μ ρ lam ℓ M₀ : ℝ}
    {U : tPair(d, d) → ℝ} (hU : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1 / (8 * μ)) (hℓ : 0 ≤ ℓ) {z₀ : Ω → tState(d, d, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(d, d, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    Integrable (fun ω ↦ ‖tIplaCInterpPair μ lam N U B z₀ t i ω -
      tIplaCPair μ lam N U B z₀ ⌊t⌋₊ i ω‖ ^ 4) P :=
  (cInterpPair_sub_floor_pow_four_coupled_pack hU hN hlam0 hlam hℓ hz₀ hB hzB ht i).1

/-- Uniform-in-`(N, t, lam)` `L⁴` bound on `\overline{V}_t^{i,λ,c} - V_{⌊t⌋}^{i,λ,c}` under
`A3-ii`. -/
theorem integral_tIplaCInterpPair_sub_floor_pow_four_le_coupledCoordDissip {μ ρ lam ℓ M₀ : ℝ}
    {U : tPair(d, d) → ℝ} (hU : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1 / (8 * μ)) (hℓ : 0 ≤ ℓ) {z₀ : Ω → tState(d, d, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(d, d, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    ∫ ω, ‖tIplaCInterpPair μ lam N U B z₀ t i ω - tIplaCPair μ lam N U B z₀ ⌊t⌋₊ i ω‖ ^ 4 ∂P ≤
      lam ^ 2 * tIplaCIncrConst μ (tIplaDissipConst μ U) M₀ * (1 + (d : ℝ) + d) ^ 2 :=
  (cInterpPair_sub_floor_pow_four_coupled_pack hU hN hlam0 hlam hℓ hz₀ hB hzB ht i).2

/-- `4 * ℓ`-th moment integrability of `\overline{V}_t^{i,λ,c}` under `A3-i` (`ℓ > 0`). -/
theorem integrable_tIplaCInterpPair_rpow_four_ell_coordDissip {μ lam ℓ M₀ : ℝ}
    {U : tPair(dθ, dx) → ℝ} (hU : HasCoordDissipativity μ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1 / (4 * μ)) (hℓ : 0 < ℓ) {z₀ : Ω → tState(dθ, dx, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    Integrable (fun ω ↦ ‖tIplaCInterpPair μ lam N U B z₀ t i ω‖ ^ (4 * ℓ)) P := by
  have hμ : 0 < μ := hU.1
  exact (cInterpPair_four_ell_core hμ hN hlam0
    (by linarith [(lt_div_iff₀ (by positivity : 0 < 4 * μ)).mp hlam]) hℓ hz₀ hB
    (fun k j ↦ lemma6_tIPLAc_coordDissip_four_ell_moment hU hN hlam0 hlam hℓ hz₀ hB hzB k j)
    ht i).1

/-- Uniform-in-`(N, t, lam)` `4 * ℓ`-th moment bound on `\overline{V}_t^{i,λ,c}` under `A3-i`
(`ℓ > 0`). -/
theorem integral_tIplaCInterpPair_rpow_four_ell_le_coordDissip {μ lam ℓ M₀ : ℝ}
    {U : tPair(dθ, dx) → ℝ} (hU : HasCoordDissipativity μ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1 / (4 * μ)) (hℓ : 0 < ℓ) {z₀ : Ω → tState(dθ, dx, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    ∫ ω, ‖tIplaCInterpPair μ lam N U B z₀ t i ω‖ ^ (4 * ℓ) ∂P ≤
      tIplaCInterpFourEllConst ℓ μ (tIplaDissipConst μ U) M₀ * (1 + (dθ : ℝ) + dx) ^ (2 * ℓ) := by
  have hμ : 0 < μ := hU.1
  exact (cInterpPair_four_ell_core hμ hN hlam0
    (by linarith [(lt_div_iff₀ (by positivity : 0 < 4 * μ)).mp hlam]) hℓ hz₀ hB
    (fun k j ↦ lemma6_tIPLAc_coordDissip_four_ell_moment hU hN hlam0 hlam hℓ hz₀ hB hzB k j)
    ht i).2

/-- `4 * ℓ`-th moment integrability of `\overline{V}_t^{i,λ,c}` under `A3-ii` (`ℓ > 0`). -/
theorem integrable_tIplaCInterpPair_rpow_four_ell_coupledCoordDissip {μ ρ lam ℓ M₀ : ℝ}
    {U : tPair(d, d) → ℝ} (hU : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1 / (8 * μ)) (hℓ : 0 < ℓ) {z₀ : Ω → tState(d, d, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(d, d, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    Integrable (fun ω ↦ ‖tIplaCInterpPair μ lam N U B z₀ t i ω‖ ^ (4 * ℓ)) P := by
  have hμ : 0 < μ := hU.1
  have hμlam : lam * μ < 1 / 8 := by linarith [(lt_div_iff₀ (by positivity : 0 < 8 * μ)).mp hlam]
  exact (cInterpPair_four_ell_core hμ hN hlam0 (by linarith) hℓ hz₀ hB
    (fun k j ↦ lemma6_tIPLAc_coupledCoordDissip_four_ell_moment hU hN hlam0 hlam hℓ hz₀ hB hzB k j)
    ht i).1

/-- Uniform-in-`(N, t, lam)` `4 * ℓ`-th moment bound on `\overline{V}_t^{i,λ,c}` under `A3-ii`
(`ℓ > 0`). -/
theorem integral_tIplaCInterpPair_rpow_four_ell_le_coupledCoordDissip {μ ρ lam ℓ M₀ : ℝ}
    {U : tPair(d, d) → ℝ} (hU : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1 / (8 * μ)) (hℓ : 0 < ℓ) {z₀ : Ω → tState(d, d, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(d, d, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    ∫ ω, ‖tIplaCInterpPair μ lam N U B z₀ t i ω‖ ^ (4 * ℓ) ∂P ≤
      tIplaCInterpFourEllConst ℓ μ (tIplaDissipConst μ U) M₀ * (1 + (d : ℝ) + d) ^ (2 * ℓ) := by
  have hμ : 0 < μ := hU.1
  have hμlam : lam * μ < 1 / 8 := by linarith [(lt_div_iff₀ (by positivity : 0 < 8 * μ)).mp hlam]
  exact (cInterpPair_four_ell_core hμ hN hlam0 (by linarith) hℓ hz₀ hB
    (fun k j ↦ lemma6_tIPLAc_coupledCoordDissip_four_ell_moment hU hN hlam0 hlam hℓ hz₀ hB hzB k j)
    ht i).2

private lemma memLp_cInterpPair_and_rescale_core {μ lam ℓ M₀ : ℝ} {U : tPair(dθ, dx) → ℝ}
    (hN : 0 < N) (hlam0 : 0 ≤ lam) {z₀ : Ω → tState(dθ, dx, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    {t : ℝ} (hV2 : ∀ i, MemLp (tIplaCPair μ lam N U B z₀ ⌊t⌋₊ i) 2 P)
    (hR4 : ∀ i, Integrable (fun ω ↦ ‖tIplaCInterpPair μ lam N U B z₀ t i ω -
      tIplaCPair μ lam N U B z₀ ⌊t⌋₊ i ω‖ ^ 4) P)
    (ht : 0 ≤ t) :
    (∀ i, MemLp (tIplaCInterpPair μ lam N U B z₀ t i) 2 P) ∧
      MemLp (fun ω ↦ tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω) 2 P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨hB0, hB_cont⟩ := isStandardBrownianVec_init_and_cont_coord hB
  have hpair_mem (i : Fin N) : MemLp (tIplaCInterpPair μ lam N U B z₀ t i) 2 P := by
    let R ω := tIplaCInterpPair μ lam N U B z₀ t i ω - tIplaCPair μ lam N U B z₀ ⌊t⌋₊ i ω
    have hR_asm : AEStronglyMeasurable R P := by
      rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
      · have h0 : R = 0 := funext fun ω ↦ by
          dsimp [R]
          rw [tIplaCInterpPair_sub_floor_eq μ 0 hN U hB0 hB_cont z₀ ht i ω]
          simp [tIplaCNoisePair_def]
        rw [h0]; exact aestronglyMeasurable_zero
      · have hS_asm := aestronglyMeasurable_tIplaCIter (μ := μ) U hB hz₀.1 hlam_pos ⌊t⌋₊
        have hDr_asm : AEStronglyMeasurable (fun ω ↦ (t - (⌊t⌋₊ : ℝ)) • lam •
            tIplaStatePair (tIplaCDrift μ lam N U _) i) P :=
          (((((tIplaStatePairCLM dθ dx N i).continuous.measurable.comp
            (measurable_tIplaCDrift μ lam N U)).const_smul lam).const_smul
              (t - (⌊t⌋₊ : ℝ))).comp_aemeasurable hS_asm.aemeasurable).aestronglyMeasurable
        have hG_meas : Measurable (fun ω ↦ tIplaCNoisePair lam N i
            (tIplaScaledBM lam B t ω - tIplaScaledBM lam B (⌊t⌋₊ : ℝ) ω)) :=
          (tIplaCNoisePairCLM dθ dx N lam i).continuous.measurable.comp
            ((measurable_tIplaScaledBM_eval_coord lam t hB).sub
              (measurable_tIplaScaledBM_eval_coord lam (⌊t⌋₊ : ℝ) hB))
        rw [show R = _ from funext fun ω ↦
          tIplaCInterpPair_sub_floor_eq μ lam hN U hB0 hB_cont z₀ ht i ω]
        exact hDr_asm.add hG_meas.aestronglyMeasurable
    have hR_sq : Integrable (fun ω ↦ ‖R ω‖ ^ 2) P :=
      ((integrable_const (1 : ℝ)).add (hR4 i)).mono'
        (hR_asm.norm.aemeasurable.pow_const 2).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          simp only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
          nlinarith [sq_nonneg (‖R ω‖ ^ 2 - 1)])
    exact (funext fun ω ↦ by dsimp [R]; abel :
      tIplaCInterpPair μ lam N U B z₀ t i = fun ω ↦ tIplaCPair μ lam N U B z₀ ⌊t⌋₊ i ω + R ω) ▸
      (hV2 i).add ((memLp_two_iff_integrable_sq_norm hR_asm).mpr hR_sq)
  refine ⟨hpair_mem, ?_⟩
  have hZ_eq ω : tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω =
      tIplaRescale N (tIplaCInterp μ lam N U B (tIplaUnrescale N (z₀ ω)) t ω) := by
    conv_lhs => rw [← tIplaRescale_tIplaUnrescale hN (z₀ ω)]
    exact tIplaCRescaleInterp_eq_tIplaRescale_tIplaCInterp μ lam hN U B _ t ω
  have hZ_asm : AEStronglyMeasurable
      (fun ω ↦ tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω) P := by
    rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
    · have h0 : (fun ω ↦ tIplaCRescaleInterp μ 0 N U B (z₀ ω) t ω) = z₀ := funext fun ω ↦ by
        have hs := tIplaCRescaleInterp_sub_floor_eq μ 0 hN U hB0 hB_cont z₀ ht ω
        rw [← tIplaRescale_tIplaUnrescale hN (z₀ ω), ← tIplaRescale_tIplaCIter μ 0 hN,
          tIplaCIter_lam_zero, tIplaRescale_tIplaUnrescale hN] at hs
        simpa [sub_eq_zero] using hs
      rw [h0]; exact hz₀.1
    · set z₀' := hz₀.1.aemeasurable.mk z₀
      have hz_ae : z₀ =ᵐ[P] z₀' := hz₀.1.aemeasurable.ae_eq_mk
      have hm : Measurable (fun ω ↦ tIplaCRescaleInterp μ lam N U B (z₀' ω) t ω) := by
        have hfl_eq (ω : Ω) : tIplaCRescaleInterp μ lam N U B (z₀' ω) t ω =
            tIplaCRescaleIter μ lam N U
              (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀' ω) ⌊t⌋₊ +
            (t - (⌊t⌋₊ : ℝ)) • lam • tIplaCRescaleDrift μ lam N U (tIplaCRescaleIter μ lam N U
              (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀' ω) ⌊t⌋₊) +
            Real.sqrt (2 * lam / (N : ℝ)) •
              (tIplaScaledBM lam B t ω - tIplaScaledBM lam B (⌊t⌋₊ : ℝ) ω) := by
          rw [eq_add_of_sub_eq (tIplaCRescaleInterp_sub_floor_eq μ lam hN U hB0 hB_cont z₀' ht ω)]
          abel
        have hZ_fl_meas := measurable_tIplaCRescaleIter μ lam N U
          (measurable_tIplaBMIncrement (isStandardBrownianVec_tIplaScaledBM hlam_pos hB))
          hz₀.1.aemeasurable.measurable_mk ⌊t⌋₊
        rw [funext hfl_eq]
        exact (hZ_fl_meas.add (((measurable_tIplaCRescaleDrift μ lam N U).comp
          hZ_fl_meas).const_smul lam |>.const_smul (t - (⌊t⌋₊ : ℝ)))).add
          (((measurable_tIplaScaledBM_eval_coord lam t hB).sub
            (measurable_tIplaScaledBM_eval_coord lam (⌊t⌋₊ : ℝ) hB)).const_smul
            (Real.sqrt (2 * lam / (N : ℝ))))
      exact hm.aestronglyMeasurable.congr (hz_ae.symm.mono fun ω hω ↦ by simp [hω])
  have hZ_sq : Integrable (fun ω ↦ ‖tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω‖ ^ 2) P := by
    have hpt (ω : Ω) : ‖tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω‖ ^ 2 =
        (N : ℝ)⁻¹ * ∑ i : Fin N, ‖tIplaCInterpPair μ lam N U B z₀ t i ω‖ ^ 2 := by
      rw [hZ_eq ω, norm_sq_tIplaRescale_eq_mean_pair hN]
    simp_rw [hpt]
    exact (integrable_finsetSum Finset.univ fun i _ ↦
      (memLp_two_iff_integrable_sq_norm (hpair_mem i).aestronglyMeasurable).mp
        (hpair_mem i)).const_mul (N : ℝ)⁻¹
  exact (memLp_two_iff_integrable_sq_norm hZ_asm).mpr hZ_sq

/-- `L²(P)` integrability (`MemLp _ 2 P`) of `tIplaCInterpPair` under `HasCoordDissipativity`. -/
theorem memLp_tIplaCInterpPair_coordDissip {μ lam ℓ M₀ : ℝ} {U : tPair(dθ, dx) → ℝ}
    (hU : HasCoordDissipativity μ U) (hN : 0 < N) (hlam0 : 0 ≤ lam) (hlam : lam < 1 / (4 * μ))
    (hℓ : 0 ≤ ℓ) {z₀ : Ω → tState(dθ, dx, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    MemLp (tIplaCInterpPair μ lam N U B z₀ t i) 2 P :=
  (memLp_cInterpPair_and_rescale_core hN hlam0 hz₀ hB
    (fun j ↦ (lemma5_tIPLAc_coordDissip_sq_moment hU hN hlam0 hlam (by linarith) hz₀ hB hzB
      ⌊t⌋₊ j).1)
    (fun j ↦ integrable_tIplaCInterpPair_sub_floor_pow_four_coordDissip hU hN hlam0 hlam hℓ hz₀
      hB hzB ht j) ht).1 i

/-- `L²(P)` integrability (`MemLp _ 2 P`) of `tIplaCInterpPair` under
`HasCoupledCoordDissipativity`. -/
theorem memLp_tIplaCInterpPair_coupledCoordDissip {μ ρ lam ℓ M₀ : ℝ} {U : tPair(d, d) → ℝ}
    (hU : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1 / (8 * μ)) (hℓ : 0 ≤ ℓ) {z₀ : Ω → tState(d, d, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(d, d, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    MemLp (tIplaCInterpPair μ lam N U B z₀ t i) 2 P :=
  (memLp_cInterpPair_and_rescale_core hN hlam0 hz₀ hB
    (fun j ↦ (lemma5_tIPLAc_coupledCoordDissip_sq_moment hU hN hlam0 hlam (by linarith) hz₀ hB hzB
      ⌊t⌋₊ j).1)
    (fun j ↦ integrable_tIplaCInterpPair_sub_floor_pow_four_coupledCoordDissip hU hN hlam0 hlam hℓ
      hz₀ hB hzB ht j) ht).1 i

/-- `L²(P)` integrability (`MemLp _ 2 P`) of `tIplaCRescaleInterp` under `HasCoordDissipativity`. -/
theorem memLp_tIplaCRescaleInterp_coordDissip {μ lam ℓ M₀ : ℝ} {U : tPair(dθ, dx) → ℝ}
    (hU : HasCoordDissipativity μ U) (hN : 0 < N) (hlam0 : 0 ≤ lam) (hlam : lam < 1 / (4 * μ))
    (hℓ : 0 ≤ ℓ) {z₀ : Ω → tState(dθ, dx, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ω ↦ tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω) 2 P :=
  (memLp_cInterpPair_and_rescale_core hN hlam0 hz₀ hB
    (fun j ↦ (lemma5_tIPLAc_coordDissip_sq_moment hU hN hlam0 hlam (by linarith) hz₀ hB hzB
      ⌊t⌋₊ j).1)
    (fun j ↦ integrable_tIplaCInterpPair_sub_floor_pow_four_coordDissip hU hN hlam0 hlam hℓ hz₀
      hB hzB ht j) ht).2

/-- `L²(P)` integrability (`MemLp _ 2 P`) of `tIplaCRescaleInterp` under
`HasCoupledCoordDissipativity`. -/
theorem memLp_tIplaCRescaleInterp_coupledCoordDissip {μ ρ lam ℓ M₀ : ℝ} {U : tPair(d, d) → ℝ}
    (hU : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1 / (8 * μ)) (hℓ : 0 ≤ ℓ) {z₀ : Ω → tState(d, d, N)}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) {B : ℝ → Ω → tState(d, d, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ω ↦ tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω) 2 P :=
  (memLp_cInterpPair_and_rescale_core hN hlam0 hz₀ hB
    (fun j ↦ (lemma5_tIPLAc_coupledCoordDissip_sq_moment hU hN hlam0 hlam (by linarith) hz₀ hB hzB
      ⌊t⌋₊ j).1)
    (fun j ↦ integrable_tIplaCInterpPair_sub_floor_pow_four_coupledCoordDissip hU hN hlam0 hlam hℓ
      hz₀ hB hzB ht j) ht).2

end ExportedCoordIncrements

end Papers.arxiv_2403_19587

end
end
