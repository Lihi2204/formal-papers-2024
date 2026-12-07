module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, "STAR-RIS-Assisted Communication Radar Coexistence: Analysis
   and Optimization", arXiv:2404.16394 (v1), https://arxiv.org/abs/2404.16394. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WirtingerGradient
public import Papers.arxiv_2404_16394.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Set.Finite.Lemmas

/-!
# STAR-RIS Passive Beamforming Projections, PGAM, and Quantization

Formalization of the STAR-RIS passive beamforming subproblem `(P2)`, closed-form phase and
amplitude unit-circle projections, sign-rectification invariance, STAR-RIS covariance and sum-SE
wrappers, projected gradient ascent method (PGAM) iterations with Armijo backtracking line search,
and uniform `b`-bit discrete phase quantization under standard Lean axioms (`arXiv:2404.16394v1`).

## Main declarations

- `IsFeasibleP2`, `projStarRisPhase`, `projUnitCirclePair`, `projStarRisAmplitude`,
  `rectifyAmplitude`, `rectifyPhase`: `(P2)` feasibility, minimum-distance projections onto
  `\Theta` and `S^1`, and sign-rectification invariance.
- `userCovBSk`, `userCovRSk`, `starRisSigPower`, `starRisInterfGauss`, `starRisInterfLiteral`,
  `starRisSumSEGauss`, `starRisSumSELiteral`, `starRisObjectives_rectify`: STAR-RIS-parameterized
  covariances and sum-SE objectives with rectification invariance.
- `realCoordGrad`, `armijoQuadModel`, `armijoQuadModelRepaired`, `pgamNextPhase`,
  `pgamNextAmplitude`, `phase_proj_inner_ge_normSq_div`, `amplitude_proj_inner_ge_normSq_div`,
  `le_armijoQuadModelRepaired_pgam`, `armijo_ge_of_lipschitz_grad`,
  `armijoQuadModelRepaired_le_of_lipschitz_grad`, `monotone_of_armijo_steps`,
  `monotone_pgam_armijo_repaired`: PGAM updates and Armijo line search.
- `discretePhaseAngles`, `discreteUnitPhases`, `quantizePhase`, `quantizeStarRisPhase`,
  `isFeasibleP2_quantizeStarRisPhase`, `norm_sub_quantizePhase_le_two_mul_sin`: uniform `b`-bit
  discrete phase quantization and error bounds.

## Source correspondence

- Section IV.A: problem `(P2)` (eqs. (22a)–(22d)), PGAM iterations (eqs. (23), (23a)–(23b)),
  closed-form projections onto `\Theta` and `\mathcal{B}`, Armijo quadratic model (eq. (26),
  Algorithm 1), and uniform `b`-bit phase quantization.
-/

public section

namespace Papers.arxiv_2404_16394

open Complex Matrix Topology
open scoped Matrix ComplexOrder BigOperators

noncomputable section

/-! ### 1. Problem `(P2)`, Closed-Form Projections, and Sign Rectification -/

/-- Joint feasibility predicate for the STAR-RIS subproblem `(P2)`: unit-modulus transmission
and reflection phase shifts together with energy-splitting amplitudes. -/
def IsFeasibleP2 {N : ℕ} (θt θr : Fin N → ℂ) (βt βr : Fin N → ℝ) : Prop :=
  IsStarRisPhase θt θr ∧ IsEnergySplittingAmplitude βt βr

theorem isFeasibleP2_def {N : ℕ} (θt θr : Fin N → ℂ) (βt βr : Fin N → ℝ) :
    IsFeasibleP2 θt θr βt βr ↔ IsStarRisPhase θt θr ∧ IsEnergySplittingAmplitude βt βr := by rfl

@[simp] theorem isFeasibleP2_iff {N : ℕ} {θt θr : Fin N → ℂ} {βt βr : Fin N → ℝ} :
    IsFeasibleP2 θt θr βt βr ↔ IsStarRisPhase θt θr ∧ IsEnergySplittingAmplitude βt βr := by rfl

/-- Entrywise unit-circle phase projection `P_\Theta(\theta)_n = \exp(j \arg \theta_n)`. -/
def projStarRisPhase {N : ℕ} (θ : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ Complex.unitCircleProj (θ n)

theorem projStarRisPhase_def {N : ℕ} (θ : Fin N → ℂ) :
    projStarRisPhase θ = fun n ↦ Complex.unitCircleProj (θ n) := by rfl

@[simp] theorem projStarRisPhase_apply {N : ℕ} (θ : Fin N → ℂ) (n : Fin N) :
    projStarRisPhase θ n = Complex.unitCircleProj (θ n) := by rfl

/-- The projected phase vector always satisfies the unit-modulus constraint. -/
theorem isUnitModulusPhase_projStarRisPhase {N : ℕ} (θ : Fin N → ℂ) :
    IsUnitModulusPhase (projStarRisPhase θ) := by
  rw [isUnitModulusPhase_iff]
  intro n
  simp

/-- Entrywise phase projection maps any pair `(\theta^t, \theta^r)` into `\Theta`. -/
theorem isStarRisPhase_projStarRisPhase {N : ℕ} (θt θr : Fin N → ℂ) :
    IsStarRisPhase (projStarRisPhase θt) (projStarRisPhase θr) :=
  isStarRisPhase_iff.mpr
    ⟨isUnitModulusPhase_projStarRisPhase θt, isUnitModulusPhase_projStarRisPhase θr⟩

/-- At every nonzero entry, `projStarRisPhase` equals radial normalization
`\theta_n / \|\theta_n\|`. -/
theorem projStarRisPhase_apply_of_ne_zero {N : ℕ} {θ : Fin N → ℂ} {n : Fin N} (h : θ n ≠ 0) :
    projStarRisPhase θ n = θ n / (‖θ n‖ : ℂ) :=
  Complex.unitCircleProj_eq_div_norm h

/-- Every unit-modulus phase vector is fixed by `projStarRisPhase`. -/
theorem projStarRisPhase_eq_self {N : ℕ} {θ : Fin N → ℂ} (hθ : IsUnitModulusPhase θ) :
    projStarRisPhase θ = θ := by
  ext n
  exact Complex.unitCircleProj_of_norm_eq_one (isUnitModulusPhase_iff.mp hθ n)

/-- Scalar minimum-distance optimality of `Complex.unitCircleProj` over the complex unit circle. -/
theorem norm_sub_unitCircleProj_le (z : ℂ) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖z - Complex.unitCircleProj z‖ ≤ ‖z - w‖ := by
  have hz : (‖z‖ : ℂ) * Complex.unitCircleProj z = z := by
    rw [Complex.unitCircleProj_def, mul_comm Complex.I]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hsub : z - Complex.unitCircleProj z = ((‖z‖ - 1 : ℝ) : ℂ) * Complex.unitCircleProj z := by
    calc z - Complex.unitCircleProj z
        = (‖z‖ : ℂ) * Complex.unitCircleProj z - 1 * Complex.unitCircleProj z := by rw [hz, one_mul]
      _ = ((‖z‖ - 1 : ℝ) : ℂ) * Complex.unitCircleProj z := by push_cast; ring
  rw [hsub, norm_mul, Complex.norm_unitCircleProj, mul_one, Complex.norm_real,
    Real.norm_eq_abs, ← hw]
  exact abs_norm_sub_norm_le z w

/-- Vector minimum-distance optimality of `projStarRisPhase` over `(S^1)^N`. -/
theorem vecNormSq_sub_projStarRisPhase_le {N : ℕ} (θ : Fin N → ℂ) {w : Fin N → ℂ}
    (hw : IsUnitModulusPhase w) :
    vecNormSq (θ - projStarRisPhase θ) ≤ vecNormSq (θ - w) := by
  rw [vecNormSq_def, vecNormSq_def]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_unitCircleProj_le (θ n) (isUnitModulusPhase_iff.mp hw n)) 2

/-- Projection of a real pair `(bt, br)` onto the unit circle `S^1 \subseteq \mathbb{R}^2`,
defaulting to `(1, 0)` at the origin. -/
def projUnitCirclePair (bt br : ℝ) : ℝ × ℝ :=
  if bt = 0 ∧ br = 0 then (1, 0)
  else (bt / Real.sqrt (bt ^ 2 + br ^ 2), br / Real.sqrt (bt ^ 2 + br ^ 2))

theorem projUnitCirclePair_def (bt br : ℝ) :
    projUnitCirclePair bt br =
      if bt = 0 ∧ br = 0 then (1, 0)
      else (bt / Real.sqrt (bt ^ 2 + br ^ 2), br / Real.sqrt (bt ^ 2 + br ^ 2)) := by rfl

/-- Closed-form radial normalization of `projUnitCirclePair` away from `(0, 0)`. -/
theorem projUnitCirclePair_of_ne_zero {bt br : ℝ} (h : (bt, br) ≠ (0, 0)) :
    projUnitCirclePair bt br =
      (bt / Real.sqrt (bt ^ 2 + br ^ 2), br / Real.sqrt (bt ^ 2 + br ^ 2)) := by
  rw [projUnitCirclePair_def]
  exact ite_eq_right_iff.mpr fun h0 ↦ absurd (Prod.ext h0.1 h0.2) h

/-- Every projected pair `projUnitCirclePair bt br` lies on the unit circle `x^2 + y^2 = 1`. -/
theorem sq_add_sq_projUnitCirclePair (bt br : ℝ) :
    (projUnitCirclePair bt br).1 ^ 2 + (projUnitCirclePair bt br).2 ^ 2 = 1 := by
  rw [projUnitCirclePair_def]
  split_ifs with h0
  · norm_num
  · have hpos : 0 < bt ^ 2 + br ^ 2 := by
      rcases not_and_or.mp h0 with hbt | hbr
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hbt) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hbr)
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hpos.le, div_self hpos.ne']

/-- Minimum Euclidean squared-distance optimality of `projUnitCirclePair` over `x^2 + y^2 = 1`. -/
theorem sq_dist_projUnitCirclePair_le (bt br : ℝ) {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    (bt - (projUnitCirclePair bt br).1) ^ 2 + (br - (projUnitCirclePair bt br).2) ^ 2 ≤
      (bt - x) ^ 2 + (br - y) ^ 2 := by
  rw [projUnitCirclePair_def]
  split_ifs with h0
  · rcases h0 with ⟨rfl, rfl⟩; linarith
  · set s := bt ^ 2 + br ^ 2; set r := Real.sqrt s
    have hs : 0 < s := by
      rcases not_and_or.mp h0 with hbt | hbr
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hbt) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hbr)
    have hr : 0 < r := Real.sqrt_pos.mpr hs
    have hrsq : r ^ 2 = s := Real.sq_sqrt hs.le
    have hcs : bt * x + br * y ≤ r := by
      have hid : r ^ 2 - (bt * x + br * y) ^ 2 = (bt * y - br * x) ^ 2 := by
        calc r ^ 2 - (bt * x + br * y) ^ 2
            = (bt ^ 2 + br ^ 2) * (x ^ 2 + y ^ 2) - (bt * x + br * y) ^ 2 := by
              rw [hrsq, hxy, mul_one]
          _ = (bt * y - br * x) ^ 2 := by ring
      nlinarith [sq_nonneg (bt * y - br * x)]
    have hunit : (bt / r) ^ 2 + (br / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, hrsq, div_self hs.ne']
    have hdot : bt * (bt / r) + br * (br / r) = r := by
      calc bt * (bt / r) + br * (br / r) = r ^ 2 / r := by rw [hrsq]; ring
        _ = r := by field_simp [hr.ne']
    nlinarith

/-- Coordinatewise STAR-RIS amplitude projection `P_{\mathcal{B}}(\boldsymbol{\beta})` onto
`(S^1)^N`. -/
def projStarRisAmplitude {N : ℕ} (βt βr : Fin N → ℝ) : (Fin N → ℝ) × (Fin N → ℝ) :=
  (fun n ↦ (projUnitCirclePair (βt n) (βr n)).1, fun n ↦ (projUnitCirclePair (βt n) (βr n)).2)

theorem projStarRisAmplitude_def {N : ℕ} (βt βr : Fin N → ℝ) :
    projStarRisAmplitude βt βr =
      (fun n ↦ (projUnitCirclePair (βt n) (βr n)).1,
        fun n ↦ (projUnitCirclePair (βt n) (βr n)).2) := by rfl

/-- Closed-form transmission component of `projStarRisAmplitude` for nonzero `(βt n, βr n)`. -/
theorem projStarRisAmplitude_fst_of_ne_zero {N : ℕ} {βt βr : Fin N → ℝ} {n : Fin N}
    (h : (βt n, βr n) ≠ (0, 0)) :
    (projStarRisAmplitude βt βr).1 n = βt n / Real.sqrt (βt n ^ 2 + βr n ^ 2) := by
  rw [projStarRisAmplitude_def]; dsimp only; rw [projUnitCirclePair_of_ne_zero h]

/-- Closed-form reflection component of `projStarRisAmplitude` for nonzero `(βt n, βr n)`. -/
theorem projStarRisAmplitude_snd_of_ne_zero {N : ℕ} {βt βr : Fin N → ℝ} {n : Fin N}
    (h : (βt n, βr n) ≠ (0, 0)) :
    (projStarRisAmplitude βt βr).2 n = βr n / Real.sqrt (βt n ^ 2 + βr n ^ 2) := by
  rw [projStarRisAmplitude_def]; dsimp only; rw [projUnitCirclePair_of_ne_zero h]

/-- Every element of `projStarRisAmplitude βt βr` satisfies unit energy conservation. -/
theorem sq_add_sq_projStarRisAmplitude {N : ℕ} (βt βr : Fin N → ℝ) (n : Fin N) :
    (projStarRisAmplitude βt βr).1 n ^ 2 + (projStarRisAmplitude βt βr).2 n ^ 2 = 1 :=
  sq_add_sq_projUnitCirclePair (βt n) (βr n)

/-- Every energy-splitting amplitude pair is fixed by `projStarRisAmplitude`. -/
theorem projStarRisAmplitude_eq_self {N : ℕ} {βt βr : Fin N → ℝ}
    (hβ : IsEnergySplittingAmplitude βt βr) :
    projStarRisAmplitude βt βr = (βt, βr) := by
  have hsum := (isEnergySplittingAmplitude_iff.mp hβ).2.2
  have hne : ∀ n, (βt n, βr n) ≠ (0, 0) := fun n h0 ↦ by
    have h1 := hsum n; rw [(Prod.mk.inj h0).1, (Prod.mk.inj h0).2] at h1; norm_num at h1
  refine Prod.ext (funext fun n ↦ ?_) (funext fun n ↦ ?_)
  · rw [projStarRisAmplitude_fst_of_ne_zero (hne n), hsum n, Real.sqrt_one, div_one]
  · rw [projStarRisAmplitude_snd_of_ne_zero (hne n), hsum n, Real.sqrt_one, div_one]

/-- Coordinatewise Euclidean squared-distance optimality of `projStarRisAmplitude`. -/
theorem sum_sq_sub_projStarRisAmplitude_le {N : ℕ} (βt βr : Fin N → ℝ) {xt xr : Fin N → ℝ}
    (hx : ∀ n, xt n ^ 2 + xr n ^ 2 = 1) :
    ∑ n : Fin N, ((βt n - (projStarRisAmplitude βt βr).1 n) ^ 2 +
        (βr n - (projStarRisAmplitude βt βr).2 n) ^ 2) ≤
      ∑ n : Fin N, ((βt n - xt n) ^ 2 + (βr n - xr n) ^ 2) :=
  Finset.sum_le_sum fun n _ ↦ sq_dist_projUnitCirclePair_le (βt n) (βr n) (hx n)

/-- Entrywise absolute-value amplitude rectification `|\beta_n|`. -/
def rectifyAmplitude {N : ℕ} (β : Fin N → ℝ) : Fin N → ℝ := fun n ↦ |β n|

theorem rectifyAmplitude_def {N : ℕ} (β : Fin N → ℝ) :
    rectifyAmplitude β = fun n ↦ |β n| := by rfl

@[simp] theorem rectifyAmplitude_apply {N : ℕ} (β : Fin N → ℝ) (n : Fin N) :
    rectifyAmplitude β n = |β n| := by rfl

/-- Entrywise sign-coupled phase rectification flipping `\theta_n` wherever `\beta_n < 0`. -/
def rectifyPhase {N : ℕ} (β : Fin N → ℝ) (θ : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ (if 0 ≤ β n then (1 : ℂ) else -1) * θ n

theorem rectifyPhase_def {N : ℕ} (β : Fin N → ℝ) (θ : Fin N → ℂ) :
    rectifyPhase β θ = fun n ↦ (if 0 ≤ β n then (1 : ℂ) else -1) * θ n := by rfl

@[simp] theorem rectifyPhase_apply {N : ℕ} (β : Fin N → ℝ) (θ : Fin N → ℂ) (n : Fin N) :
    rectifyPhase β θ n = (if 0 ≤ β n then (1 : ℂ) else -1) * θ n := by rfl

/-- Simultaneous sign rectification of amplitudes and phases leaves `passiveBeamforming`
identically unchanged. -/
@[simp] theorem passiveBeamforming_rectify {N : ℕ} (β : Fin N → ℝ) (θ : Fin N → ℂ) :
    passiveBeamforming (rectifyAmplitude β) (rectifyPhase β θ) = passiveBeamforming β θ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [passiveBeamforming_apply_same, rectifyAmplitude_apply, rectifyPhase_apply]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h)]
      push_cast
      ring
  · simp [hij]

/-- Sign rectification preserves the unit-modulus phase constraint. -/
theorem isUnitModulusPhase_rectifyPhase {N : ℕ} (β : Fin N → ℝ) {θ : Fin N → ℂ}
    (hθ : IsUnitModulusPhase θ) : IsUnitModulusPhase (rectifyPhase β θ) := by
  rw [isUnitModulusPhase_iff]
  intro n
  rw [rectifyPhase_apply, norm_mul, isUnitModulusPhase_iff.mp hθ n, mul_one]
  split_ifs <;> simp

/-- Sign rectification maps any unit-modulus phases and unit-circle amplitudes into the `(P2)`
feasible set `IsFeasibleP2`. -/
theorem isFeasibleP2_rectify {N : ℕ} {θt θr : Fin N → ℂ} {βt βr : Fin N → ℝ}
    (hθ : IsStarRisPhase θt θr) (hβ : ∀ n, βt n ^ 2 + βr n ^ 2 = 1) :
    IsFeasibleP2 (rectifyPhase βt θt) (rectifyPhase βr θr)
      (rectifyAmplitude βt) (rectifyAmplitude βr) := by
  rw [isFeasibleP2_iff, isStarRisPhase_iff, isEnergySplittingAmplitude_iff]
  rcases isStarRisPhase_iff.mp hθ with ⟨hθt, hθr⟩
  exact ⟨⟨isUnitModulusPhase_rectifyPhase βt hθt, isUnitModulusPhase_rectifyPhase βr hθr⟩,
    fun n ↦ abs_nonneg _, fun n ↦ abs_nonneg _, fun n ↦ by simp [sq_abs, hβ n]⟩

/-- Region-selected passive beamforming is invariant under sign rectification. -/
theorem modeSelect_passiveBeamforming_rectify {N : ℕ} (βt βr : Fin N → ℝ) (θt θr : Fin N → ℂ)
    (u : RisRegion) :
    passiveBeamforming (modeSelect (rectifyAmplitude βt) (rectifyAmplitude βr) u)
        (modeSelect (rectifyPhase βt θt) (rectifyPhase βr θr) u) =
      passiveBeamforming (modeSelect βt βr u) (modeSelect θt θr u) := by
  rcases risRegion_eq_trans_or_refl u with rfl | rfl <;> simp

/-! ### 2. STAR-RIS Objective Wrappers and Rectification Invariance -/

/-- Effective BS-to-UE `i` spatial covariance matrix `\mathbf{R}_{BSi}` parameterized by the
STAR-RIS amplitudes `(\beta^t, \beta^r)` and phases `(\theta^t, \theta^r)`. -/
def userCovBSk {K M N : ℕ} (βBk βBSk : Fin K → ℝ) (Rbs : Matrix (Fin M) (Fin M) ℂ)
    (Rris : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (βt βr : Fin N → ℝ)
    (θt θr : Fin N → ℂ) (i : Fin K) : Matrix (Fin M) (Fin M) ℂ :=
  covBSk (βBk i) (βBSk i) Rbs Rris
    (passiveBeamforming (modeSelect βt βr (w i)) (modeSelect θt θr (w i)))

theorem userCovBSk_def {K M N : ℕ} (βBk βBSk : Fin K → ℝ) (Rbs : Matrix (Fin M) (Fin M) ℂ)
    (Rris : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (βt βr : Fin N → ℝ)
    (θt θr : Fin N → ℂ) (i : Fin K) :
    userCovBSk βBk βBSk Rbs Rris w βt βr θt θr i =
      covBSk (βBk i) (βBSk i) Rbs Rris
        (passiveBeamforming (modeSelect βt βr (w i)) (modeSelect θt θr (w i))) := by rfl

/-- Effective radar-to-UE `k` spatial covariance matrix `\mathbf{R}_{RSk}` parameterized by the
STAR-RIS amplitudes `(\beta^t, \beta^r)` and phases `(\theta^t, \theta^r)`. -/
def userCovRSk {K N Q : ℕ} (βRk βRSk : Fin K → ℝ) (Rr : Matrix (Fin Q) (Fin Q) ℂ)
    (Rris : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (βt βr : Fin N → ℝ)
    (θt θr : Fin N → ℂ) (k : Fin K) : Matrix (Fin Q) (Fin Q) ℂ :=
  covRSk (βRk k) (βRSk k) Rr Rris
    (passiveBeamforming (modeSelect βt βr (w k)) (modeSelect θt θr (w k)))

theorem userCovRSk_def {K N Q : ℕ} (βRk βRSk : Fin K → ℝ) (Rr : Matrix (Fin Q) (Fin Q) ℂ)
    (Rris : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (βt βr : Fin N → ℝ)
    (θt θr : Fin N → ℂ) (k : Fin K) :
    userCovRSk βRk βRSk Rr Rris w βt βr θt θr k =
      covRSk (βRk k) (βRSk k) Rr Rris
        (passiveBeamforming (modeSelect βt βr (w k)) (modeSelect θt θr (w k))) := by rfl

/-- Desired communication signal power `S_k(\boldsymbol{\theta}, \boldsymbol{\beta})` at UE `k`. -/
def starRisSigPower {K M N : ℕ} (βBk βBSk : Fin K → ℝ) (Rbs : Matrix (Fin M) (Fin M) ℂ)
    (Rris : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (βt βr : Fin N → ℝ)
    (θt θr : Fin N → ℂ) (k : Fin K) : ℝ :=
  sigPower (userCovBSk βBk βBSk Rbs Rris w βt βr θt θr k)

theorem starRisSigPower_def {K M N : ℕ} (βBk βBSk : Fin K → ℝ) (Rbs : Matrix (Fin M) (Fin M) ℂ)
    (Rris : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (βt βr : Fin N → ℝ)
    (θt θr : Fin N → ℂ) (k : Fin K) :
    starRisSigPower βBk βBSk Rbs Rris w βt βr θt θr k =
      sigPower (userCovBSk βBk βBSk Rbs Rris w βt βr θt θr k) := by rfl

/-- Gaussian-equivalent interference-plus-noise power `I_k^{\mathrm{Gauss}}(\boldsymbol{\theta},
\boldsymbol{\beta})` with `\bar{\lambda} = \mathrm{normFactor}(\mathbf{R}_{BS})`. -/
def starRisInterfGauss {K M N Q Z : ℕ} (βBk βBSk βRk βRSk : Fin K → ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Rr : Matrix (Fin Q) (Fin Q) ℂ) (uBar : Fin Z → Fin Q → ℂ) (w : Fin K → RisRegion)
    (ρ σcSq : ℝ) (L : ℕ) (βt βr : Fin N → ℝ) (θt θr : Fin N → ℂ) (k : Fin K) : ℝ :=
  let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
  interfPowerGauss Rbsi (userCovRSk βRk βRSk Rr Rris w βt βr θt θr k) uBar
    (normFactor Rbsi) ρ σcSq L k

theorem starRisInterfGauss_def {K M N Q Z : ℕ} (βBk βBSk βRk βRSk : Fin K → ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Rr : Matrix (Fin Q) (Fin Q) ℂ) (uBar : Fin Z → Fin Q → ℂ) (w : Fin K → RisRegion)
    (ρ σcSq : ℝ) (L : ℕ) (βt βr : Fin N → ℝ) (θt θr : Fin N → ℂ) (k : Fin K) :
    starRisInterfGauss βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L βt βr θt θr k =
      let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
      interfPowerGauss Rbsi (userCovRSk βRk βRSk Rr Rris w βt βr θt θr k) uBar
        (normFactor Rbsi) ρ σcSq L k := by rfl

/-- Literal interference-plus-noise power `I_k(\boldsymbol{\theta}, \boldsymbol{\beta})`
subtracting `S_k`, with `\bar{\lambda} = \mathrm{normFactor}(\mathbf{R}_{BS})`. -/
def starRisInterfLiteral {K M N Q Z : ℕ} (βBk βBSk βRk βRSk : Fin K → ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Rr : Matrix (Fin Q) (Fin Q) ℂ) (uBar : Fin Z → Fin Q → ℂ) (w : Fin K → RisRegion)
    (ρ σcSq : ℝ) (L : ℕ) (βt βr : Fin N → ℝ) (θt θr : Fin N → ℂ) (k : Fin K) : ℝ :=
  let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
  interfPowerLiteral Rbsi (userCovRSk βRk βRSk Rr Rris w βt βr θt θr k) uBar
    (normFactor Rbsi) ρ σcSq L k

theorem starRisInterfLiteral_def {K M N Q Z : ℕ} (βBk βBSk βRk βRSk : Fin K → ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Rr : Matrix (Fin Q) (Fin Q) ℂ) (uBar : Fin Z → Fin Q → ℂ) (w : Fin K → RisRegion)
    (ρ σcSq : ℝ) (L : ℕ) (βt βr : Fin N → ℝ) (θt θr : Fin N → ℂ) (k : Fin K) :
    starRisInterfLiteral βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L βt βr θt θr k =
      let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
      interfPowerLiteral Rbsi (userCovRSk βRk βRSk Rr Rris w βt βr θt θr k) uBar
        (normFactor Rbsi) ρ σcSq L k := by rfl

/-- Achievable downlink sum spectral efficiency `\mathrm{SE}(\boldsymbol{\theta},
\boldsymbol{\beta})` under the Gaussian-equivalent SINR denominator. -/
def starRisSumSEGauss {K M N Q Z : ℕ} (τc : ℝ) (βBk βBSk βRk βRSk : Fin K → ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Rr : Matrix (Fin Q) (Fin Q) ℂ) (uBar : Fin Z → Fin Q → ℂ) (w : Fin K → RisRegion)
    (ρ σcSq : ℝ) (L : ℕ) (βt βr : Fin N → ℝ) (θt θr : Fin N → ℂ) : ℝ :=
  let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
  sumSE τc fun k ↦ commSINRGauss Rbsi (userCovRSk βRk βRSk Rr Rris w βt βr θt θr k) uBar
    (normFactor Rbsi) ρ σcSq L k

theorem starRisSumSEGauss_def {K M N Q Z : ℕ} (τc : ℝ) (βBk βBSk βRk βRSk : Fin K → ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Rr : Matrix (Fin Q) (Fin Q) ℂ) (uBar : Fin Z → Fin Q → ℂ) (w : Fin K → RisRegion)
    (ρ σcSq : ℝ) (L : ℕ) (βt βr : Fin N → ℝ) (θt θr : Fin N → ℂ) :
    starRisSumSEGauss τc βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L βt βr θt θr =
      let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
      sumSE τc fun k ↦ commSINRGauss Rbsi (userCovRSk βRk βRSk Rr Rris w βt βr θt θr k) uBar
        (normFactor Rbsi) ρ σcSq L k := by rfl

/-- Achievable downlink sum spectral efficiency `\mathrm{SE}(\boldsymbol{\theta},
\boldsymbol{\beta})` under the literal SINR denominator. -/
def starRisSumSELiteral {K M N Q Z : ℕ} (τc : ℝ) (βBk βBSk βRk βRSk : Fin K → ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Rr : Matrix (Fin Q) (Fin Q) ℂ) (uBar : Fin Z → Fin Q → ℂ) (w : Fin K → RisRegion)
    (ρ σcSq : ℝ) (L : ℕ) (βt βr : Fin N → ℝ) (θt θr : Fin N → ℂ) : ℝ :=
  let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
  sumSE τc fun k ↦ commSINRLiteral Rbsi (userCovRSk βRk βRSk Rr Rris w βt βr θt θr k) uBar
    (normFactor Rbsi) ρ σcSq L k

theorem starRisSumSELiteral_def {K M N Q Z : ℕ} (τc : ℝ) (βBk βBSk βRk βRSk : Fin K → ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Rr : Matrix (Fin Q) (Fin Q) ℂ) (uBar : Fin Z → Fin Q → ℂ) (w : Fin K → RisRegion)
    (ρ σcSq : ℝ) (L : ℕ) (βt βr : Fin N → ℝ) (θt θr : Fin N → ℂ) :
    starRisSumSELiteral τc βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L βt βr θt θr =
      let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
      sumSE τc fun k ↦ commSINRLiteral Rbsi (userCovRSk βRk βRSk Rr Rris w βt βr θt θr k) uBar
        (normFactor Rbsi) ρ σcSq L k := by rfl

/-- Sign rectification preserves every BS-to-UE covariance matrix `\mathbf{R}_{BSi}`, every
radar-to-UE covariance matrix `\mathbf{R}_{RSk}`, and both Gaussian and literal sum-SE
objectives. -/
theorem starRisObjectives_rectify {K M N Q Z : ℕ} (τc : ℝ) (βBk βBSk βRk βRSk : Fin K → ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Rr : Matrix (Fin Q) (Fin Q) ℂ) (uBar : Fin Z → Fin Q → ℂ) (w : Fin K → RisRegion)
    (ρ σcSq : ℝ) (L : ℕ) (βt βr : Fin N → ℝ) (θt θr : Fin N → ℂ) :
    userCovBSk βBk βBSk Rbs Rris w (rectifyAmplitude βt) (rectifyAmplitude βr)
        (rectifyPhase βt θt) (rectifyPhase βr θr) =
      userCovBSk βBk βBSk Rbs Rris w βt βr θt θr ∧
    userCovRSk βRk βRSk Rr Rris w (rectifyAmplitude βt) (rectifyAmplitude βr)
        (rectifyPhase βt θt) (rectifyPhase βr θr) =
      userCovRSk βRk βRSk Rr Rris w βt βr θt θr ∧
    starRisSumSEGauss τc βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L
        (rectifyAmplitude βt) (rectifyAmplitude βr)
        (rectifyPhase βt θt) (rectifyPhase βr θr) =
      starRisSumSEGauss τc βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L βt βr θt θr ∧
    starRisSumSELiteral τc βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L
        (rectifyAmplitude βt) (rectifyAmplitude βr)
        (rectifyPhase βt θt) (rectifyPhase βr θr) =
      starRisSumSELiteral τc βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L βt βr θt θr := by
  have hBS : userCovBSk βBk βBSk Rbs Rris w (rectifyAmplitude βt) (rectifyAmplitude βr)
      (rectifyPhase βt θt) (rectifyPhase βr θr) = userCovBSk βBk βBSk Rbs Rris w βt βr θt θr := by
    ext i p q; simp only [userCovBSk_def, modeSelect_passiveBeamforming_rectify]
  have hRS : userCovRSk βRk βRSk Rr Rris w (rectifyAmplitude βt) (rectifyAmplitude βr)
      (rectifyPhase βt θt) (rectifyPhase βr θr) = userCovRSk βRk βRSk Rr Rris w βt βr θt θr := by
    ext k p q; simp only [userCovRSk_def, modeSelect_passiveBeamforming_rectify]
  exact ⟨hBS, hRS, by simp only [starRisSumSEGauss_def, hBS, hRS],
    by simp only [starRisSumSELiteral_def, hBS, hRS]⟩

/-! ### 3. PGAM Iterations, Armijo Quadratic Model, and `b`-Bit Phase Quantization -/

/-- Coordinate real gradient `\nabla_{\boldsymbol{\beta}} f(\boldsymbol{\beta})` on
`Fin N → ℝ`, with `n`-th component `Df(\boldsymbol{\beta})(e_n)`. -/
def realCoordGrad {N : ℕ} (f : (Fin N → ℝ) → ℝ) (β : Fin N → ℝ) : Fin N → ℝ :=
  fun n ↦ fderiv ℝ f β (Pi.single n 1)

theorem realCoordGrad_def {N : ℕ} (f : (Fin N → ℝ) → ℝ) (β : Fin N → ℝ) :
    realCoordGrad f β = fun n ↦ fderiv ℝ f β (Pi.single n 1) := by rfl

@[simp] theorem realCoordGrad_apply {N : ℕ} (f : (Fin N → ℝ) → ℝ) (β : Fin N → ℝ) (n : Fin N) :
    realCoordGrad f β n = fderiv ℝ f β (Pi.single n 1) := by rfl

/-- Expansion of `fderiv ℝ f β h` in the coordinate basis via `realCoordGrad`. -/
theorem fderiv_apply_eq_sum_realCoordGrad {N : ℕ} (f : (Fin N → ℝ) → ℝ) (β h : Fin N → ℝ) :
    fderiv ℝ f β h = ∑ n : Fin N, realCoordGrad f β n * h n := by
  conv_lhs => rw [pi_eq_sum_univ' h]
  simp only [map_sum, map_smul, smul_eq_mul, realCoordGrad_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Armijo quadratic approximation `Q_\mu(\boldsymbol{\theta}, \boldsymbol{\beta};
\mathbf{x}, \mathbf{y})` pairing conjugate Wirtinger phase gradients `(gθt, gθr)` and real
amplitude gradients `(gβt, gβr)` with candidate steps `(xt, xr)` and `(yt, yr)`. -/
def armijoQuadModel {N : ℕ} (μ fVal : ℝ) (θt θr gθt gθr : Fin N → ℂ)
    (βt βr gβt gβr : Fin N → ℝ) (xt xr : Fin N → ℂ) (yt yr : Fin N → ℝ) : ℝ :=
  fVal +
    2 * (∑ n : Fin N, ((star (gθt n) * (xt n - θt n)).re +
      (star (gθr n) * (xr n - θr n)).re)) -
    (1 / μ) * (vecNormSq (xt - θt) + vecNormSq (xr - θr)) +
    (∑ n : Fin N, (gβt n * (yt n - βt n) + gβr n * (yr n - βr n))) -
    (1 / μ) * (∑ n : Fin N, ((yt n - βt n) ^ 2 + (yr n - βr n) ^ 2))

theorem armijoQuadModel_def {N : ℕ} (μ fVal : ℝ) (θt θr gθt gθr : Fin N → ℂ)
    (βt βr gβt gβr : Fin N → ℝ) (xt xr : Fin N → ℂ) (yt yr : Fin N → ℝ) :
    armijoQuadModel μ fVal θt θr gθt gθr βt βr gβt gβr xt xr yt yr =
      fVal +
        2 * (∑ n : Fin N, ((star (gθt n) * (xt n - θt n)).re +
          (star (gθr n) * (xr n - θr n)).re)) -
        (1 / μ) * (vecNormSq (xt - θt) + vecNormSq (xr - θr)) +
        (∑ n : Fin N, (gβt n * (yt n - βt n) + gβr n * (yr n - βr n))) -
        (1 / μ) * (∑ n : Fin N, ((yt n - βt n) ^ 2 + (yr n - βr n) ^ 2)) := by rfl

/-- At a stationary iterate `(x, y) = (θ, β)`, `armijoQuadModel` equals `fVal`. -/
@[simp] theorem armijoQuadModel_self {N : ℕ} (μ fVal : ℝ) (θt θr gθt gθr : Fin N → ℂ)
    (βt βr gβt gβr : Fin N → ℝ) :
    armijoQuadModel μ fVal θt θr gθt gθr βt βr gβt gβr θt θr βt βr = fVal := by
  simp [armijoQuadModel_def, vecNormSq_def]

/-- Repaired Armijo quadratic approximation `Q_\mu^{\mathrm{rep}}` halving the real amplitude
quadratic penalty from `1 / \mu` to `1 / (2 \mu)` to match the sharp `1 / (2 \mu)` sphere
projection bound of `amplitude_proj_inner_ge_normSq_div`. -/
def armijoQuadModelRepaired {N : ℕ} (μ fVal : ℝ) (θt θr gθt gθr : Fin N → ℂ)
    (βt βr gβt gβr : Fin N → ℝ) (xt xr : Fin N → ℂ) (yt yr : Fin N → ℝ) : ℝ :=
  fVal +
    2 * (∑ n : Fin N, ((star (gθt n) * (xt n - θt n)).re +
      (star (gθr n) * (xr n - θr n)).re)) -
    (1 / μ) * (vecNormSq (xt - θt) + vecNormSq (xr - θr)) +
    (∑ n : Fin N, (gβt n * (yt n - βt n) + gβr n * (yr n - βr n))) -
    (1 / (2 * μ)) * (∑ n : Fin N, ((yt n - βt n) ^ 2 + (yr n - βr n) ^ 2))

theorem armijoQuadModelRepaired_def {N : ℕ} (μ fVal : ℝ) (θt θr gθt gθr : Fin N → ℂ)
    (βt βr gβt gβr : Fin N → ℝ) (xt xr : Fin N → ℂ) (yt yr : Fin N → ℝ) :
    armijoQuadModelRepaired μ fVal θt θr gθt gθr βt βr gβt gβr xt xr yt yr =
      fVal +
        2 * (∑ n : Fin N, ((star (gθt n) * (xt n - θt n)).re +
          (star (gθr n) * (xr n - θr n)).re)) -
        (1 / μ) * (vecNormSq (xt - θt) + vecNormSq (xr - θr)) +
        (∑ n : Fin N, (gβt n * (yt n - βt n) + gβr n * (yr n - βr n))) -
        (1 / (2 * μ)) * (∑ n : Fin N, ((yt n - βt n) ^ 2 + (yr n - βr n) ^ 2)) := by rfl

/-- At a stationary iterate `(x, y) = (θ, β)`, `armijoQuadModelRepaired` equals `fVal`. -/
@[simp] theorem armijoQuadModelRepaired_self {N : ℕ} (μ fVal : ℝ) (θt θr gθt gθr : Fin N → ℂ)
    (βt βr gβt gβr : Fin N → ℝ) :
    armijoQuadModelRepaired μ fVal θt θr gθt gθr βt βr gβt gβr θt θr βt βr = fVal := by
  simp [armijoQuadModelRepaired_def, vecNormSq_def]

/-- Single PGAM phase update `P_\Theta(\boldsymbol{\theta} + \mu \mathbf{g}_\theta)`. -/
def pgamNextPhase {N : ℕ} (μ : ℝ) (θ gθ : Fin N → ℂ) : Fin N → ℂ :=
  projStarRisPhase (fun n ↦ θ n + (μ : ℂ) * gθ n)

theorem pgamNextPhase_def {N : ℕ} (μ : ℝ) (θ gθ : Fin N → ℂ) :
    pgamNextPhase μ θ gθ = projStarRisPhase (fun n ↦ θ n + (μ : ℂ) * gθ n) := by rfl

/-- Single PGAM amplitude update `P_{\mathcal{B}}(\boldsymbol{\beta} + \mu \mathbf{g}_\beta)`. -/
def pgamNextAmplitude {N : ℕ} (μ : ℝ) (βt βr gβt gβr : Fin N → ℝ) :
    (Fin N → ℝ) × (Fin N → ℝ) :=
  projStarRisAmplitude (fun n ↦ βt n + μ * gβt n) (fun n ↦ βr n + μ * gβr n)

theorem pgamNextAmplitude_def {N : ℕ} (μ : ℝ) (βt βr gβt gβr : Fin N → ℝ) :
    pgamNextAmplitude μ βt βr gβt gβr =
      projStarRisAmplitude (fun n ↦ βt n + μ * gβt n) (fun n ↦ βr n + μ * gβr n) := by rfl

/-- Every PGAM iterate after sign rectification lies in the `(P2)` feasible set `IsFeasibleP2`. -/
theorem isFeasibleP2_rectify_pgamStep {N : ℕ} (μ : ℝ) (θt θr gθt gθr : Fin N → ℂ)
    (βt βr gβt gβr : Fin N → ℝ) :
    let βNext := pgamNextAmplitude μ βt βr gβt gβr
    IsFeasibleP2
      (rectifyPhase βNext.1 (pgamNextPhase μ θt gθt))
      (rectifyPhase βNext.2 (pgamNextPhase μ θr gθr))
      (rectifyAmplitude βNext.1) (rectifyAmplitude βNext.2) := by
  refine isFeasibleP2_rectify (isStarRisPhase_iff.mpr
    ⟨isUnitModulusPhase_projStarRisPhase _, isUnitModulusPhase_projStarRisPhase _⟩) ?_
  intro n
  exact sq_add_sq_projStarRisAmplitude _ _ n

/-- Metric-projection directional ascent bound for `pgamNextPhase` on `(S^1)^N`: for every
unit-modulus `\theta` and every `\mu > 0`, `2 \sum_n \mathrm{Re}(g_{\theta,n}^* (x_n - \theta_n))
\ge (1/\mu) \|\mathbf{x} - \boldsymbol{\theta}\|_2^2`. -/
theorem phase_proj_inner_ge_normSq_div {N : ℕ} {μ : ℝ} (hμ : 0 < μ) {θ : Fin N → ℂ}
    (hθ : IsUnitModulusPhase θ) (gθ : Fin N → ℂ) :
    (1 / μ) * vecNormSq (pgamNextPhase μ θ gθ - θ) ≤
      2 * ∑ n : Fin N, (star (gθ n) * (pgamNextPhase μ θ gθ n - θ n)).re := by
  set x := pgamNextPhase μ θ gθ
  have hproj := vecNormSq_sub_projStarRisPhase_le (fun n ↦ θ n + (μ : ℂ) * gθ n) hθ
  change vecNormSq ((fun n ↦ θ n + (μ : ℂ) * gθ n) - x) ≤
    vecNormSq ((fun n ↦ θ n + (μ : ℂ) * gθ n) - θ) at hproj
  rw [vecNormSq_def, vecNormSq_def] at hproj
  have hcoord : ∀ n : Fin N, ‖(θ n + (μ : ℂ) * gθ n) - x n‖ ^ 2 - ‖(μ : ℂ) * gθ n‖ ^ 2 =
      ‖x n - θ n‖ ^ 2 - 2 * μ * (star (gθ n) * (x n - θ n)).re := fun n ↦ by
    simp only [← Complex.normSq_eq_norm_sq]
    have hsplit : (θ n + (μ : ℂ) * gθ n) - x n = (μ : ℂ) * gθ n - (x n - θ n) := by ring
    rw [hsplit]; simp [Complex.normSq_apply]; ring
  have hdiff : ∑ n : Fin N, (‖(θ n + (μ : ℂ) * gθ n) - x n‖ ^ 2 -
      ‖(θ n + (μ : ℂ) * gθ n) - θ n‖ ^ 2) ≤ 0 := by
    rw [Finset.sum_sub_distrib]
    simpa only [Pi.sub_apply, sub_le_iff_le_add, zero_add] using hproj
  have heq : ∑ n : Fin N, (‖(θ n + (μ : ℂ) * gθ n) - x n‖ ^ 2 -
      ‖(θ n + (μ : ℂ) * gθ n) - θ n‖ ^ 2) =
      vecNormSq (x - θ) - 2 * μ * ∑ n : Fin N, (star (gθ n) * (x n - θ n)).re := by
    rw [vecNormSq_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by simpa [Pi.sub_apply] using hcoord n
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hμ]; linarith

/-- Metric-projection directional ascent bound for `pgamNextAmplitude` on `(S^1)^N`: for every
unit-circle pair `(\beta^t, \beta^r)` and `\mu > 0`, the real inner product with `(gβt, gβr)` is
at least `(1 / (2 \mu)) \|\mathbf{y} - \boldsymbol{\beta}\|_2^2`. -/
theorem amplitude_proj_inner_ge_normSq_div {N : ℕ} {μ : ℝ} (hμ : 0 < μ) {βt βr : Fin N → ℝ}
    (hβ : ∀ n, βt n ^ 2 + βr n ^ 2 = 1) (gβt gβr : Fin N → ℝ) :
    let y := pgamNextAmplitude μ βt βr gβt gβr
    (1 / (2 * μ)) * ∑ n : Fin N, ((y.1 n - βt n) ^ 2 + (y.2 n - βr n) ^ 2) ≤
      ∑ n : Fin N, (gβt n * (y.1 n - βt n) + gβr n * (y.2 n - βr n)) := by
  intro y
  have hproj := sum_sq_sub_projStarRisAmplitude_le
    (fun n ↦ βt n + μ * gβt n) (fun n ↦ βr n + μ * gβr n) hβ
  change ∑ n : Fin N, (((βt n + μ * gβt n) - y.1 n) ^ 2 + ((βr n + μ * gβr n) - y.2 n) ^ 2) ≤
    ∑ n : Fin N, (((βt n + μ * gβt n) - βt n) ^ 2 + ((βr n + μ * gβr n) - βr n) ^ 2) at hproj
  have hid : ∑ n : Fin N, ((y.1 n - βt n) ^ 2 + (y.2 n - βr n) ^ 2 -
      2 * μ * (gβt n * (y.1 n - βt n) + gβr n * (y.2 n - βr n))) =
      ∑ n : Fin N, (((βt n + μ * gβt n) - y.1 n) ^ 2 + ((βr n + μ * gβr n) - y.2 n) ^ 2) -
        ∑ n : Fin N, (((βt n + μ * gβt n) - βt n) ^ 2 +
          ((βr n + μ * gβr n) - βr n) ^ 2) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hdiff : ∑ n : Fin N, ((y.1 n - βt n) ^ 2 + (y.2 n - βr n) ^ 2) -
      2 * μ * ∑ n : Fin N, (gβt n * (y.1 n - βt n) + gβr n * (y.2 n - βr n)) ≤ 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; linarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith

/-- Mean-value quadratic lower bound for Armijo backtracking: if the directional derivative of
`f` along the segment from `(θ, β)` to `(x, y)` is `L`-Lipschitz (`L > 0`) and `0 < μ ≤ 2 / L`,
then the Armijo inequality `f(x, y) ≥ Q_μ(θ, β; x, y)` holds. -/
theorem armijo_ge_of_lipschitz_grad {N : ℕ} {μ L : ℝ} (hL : 0 < L) (hμ0 : 0 < μ)
    (hμL : μ ≤ 2 / L) (f : (Fin N → ℂ) → (Fin N → ℂ) → (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (θt θr gθt gθr xt xr : Fin N → ℂ) (βt βr gβt gβr yt yr : Fin N → ℝ)
    (φ' : ℝ → ℝ)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ ↦ f (θt + (s : ℂ) • (xt - θt)) (θr + (s : ℂ) • (xr - θr))
        (βt + s • (yt - βt)) (βr + s • (yr - βr))) (φ' t) t)
    (hφ0 : φ' 0 = 2 * (∑ n : Fin N, ((star (gθt n) * (xt n - θt n)).re +
        (star (gθr n) * (xr n - θr n)).re)) +
      ∑ n : Fin N, (gβt n * (yt n - βt n) + gβr n * (yr n - βr n)))
    (hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ' t - φ' 0| ≤
      t * L * (vecNormSq (xt - θt) + vecNormSq (xr - θr) +
        ∑ n : Fin N, ((yt n - βt n) ^ 2 + (yr n - βr n) ^ 2))) :
    armijoQuadModel μ (f θt θr βt βr) θt θr gθt gθr βt βr gβt gβr xt xr yt yr ≤
      f xt xr yt yr := by
  set D := vecNormSq (xt - θt) + vecNormSq (xr - θr) +
    ∑ n : Fin N, ((yt n - βt n) ^ 2 + (yr n - βr n) ^ 2)
  let φ : ℝ → ℝ := fun s ↦ f (θt + (s : ℂ) • (xt - θt)) (θr + (s : ℂ) • (xr - θr))
    (βt + s • (yt - βt)) (βr + s • (yr - βr))
  let ψ : ℝ → ℝ := fun s ↦ φ s - s * φ' 0 + (L * D / 2) * s ^ 2
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (φ' t - φ' 0 + L * D * t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s ↦ φ s - s * φ' 0) (φ' t - 1 * φ' 0) t :=
      (hderiv t ht).sub ((hasDerivAt_id t).mul_const (φ' 0))
    have h2 : HasDerivAt (fun s : ℝ ↦ (L * D / 2) * s ^ 2) (L * D * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (L * D / 2) using 1; ring
    simpa only [ψ, one_mul] using h1.fun_add h2
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
    fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ
    (fun t ↦ φ' t - φ' 0 + L * D * t) (by norm_num) hψ_cont
    (fun t ht ↦ hψ_deriv t (Set.Ioo_subset_Icc_self ht))
  have hnonneg : 0 ≤ φ' c - φ' 0 + L * D * c := by
    linarith [(abs_le.mp (hlip c (Set.Ioo_subset_Icc_self hc))).1]
  have hψ0 : ψ 0 = f θt θr βt βr := by simp [ψ, φ]
  have hψ1 : ψ 1 = f xt xr yt yr - φ' 0 + L * D / 2 := by simp [ψ, φ]
  have hD_nonneg : 0 ≤ D :=
    add_nonneg (add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hL_le : L / 2 ≤ 1 / μ := by
    rw [div_le_div_iff₀ (by norm_num) hμ0]; linarith [(le_div_iff₀ hL).mp hμL]
  have hpen : L * D / 2 ≤ (1 / μ) * D := by
    calc L * D / 2 = (L / 2) * D := by ring
      _ ≤ (1 / μ) * D := mul_le_mul_of_nonneg_right hL_le hD_nonneg
  rw [sub_zero, div_one, hψ1, hψ0] at hslope
  rw [armijoQuadModel_def]
  have hmodel : f θt θr βt βr +
      2 * (∑ n : Fin N, ((star (gθt n) * (xt n - θt n)).re +
        (star (gθr n) * (xr n - θr n)).re)) -
      (1 / μ) * (vecNormSq (xt - θt) + vecNormSq (xr - θr)) +
      (∑ n : Fin N, (gβt n * (yt n - βt n) + gβr n * (yr n - βr n))) -
      (1 / μ) * (∑ n : Fin N, ((yt n - βt n) ^ 2 + (yr n - βr n) ^ 2)) =
      f θt θr βt βr + φ' 0 - (1 / μ) * D := by
    rw [hφ0]; dsimp [D]; ring
  rw [hmodel]; linarith

/-- Monotonicity of any accepted PGAM trajectory satisfying `Q_{\mu_n} \ge f_n` and the Armijo
acceptance condition `f_{n+1} \ge Q_{\mu_n}`. -/
theorem monotone_of_armijo_steps {fSeq qSeq : ℕ → ℝ} (hq : ∀ n, fSeq n ≤ qSeq n)
    (harm : ∀ n, qSeq n ≤ fSeq (n + 1)) : Monotone fSeq :=
  monotone_nat_of_le_succ fun n ↦ le_trans (hq n) (harm n)

/-- Projection-based lower bound `fVal ≤ armijoQuadModelRepaired` at any PGAM iterate
`(pgamNextPhase, pgamNextAmplitude)` for `μ > 0`, unit-modulus `(θt, θr)`, and unit-circle
`(βt, βr)`. -/
theorem le_armijoQuadModelRepaired_pgam {N : ℕ} {μ : ℝ} (hμ : 0 < μ) (fVal : ℝ)
    {θt θr : Fin N → ℂ} (hθ : IsStarRisPhase θt θr) (gθt gθr : Fin N → ℂ)
    {βt βr : Fin N → ℝ} (hβ : ∀ n, βt n ^ 2 + βr n ^ 2 = 1) (gβt gβr : Fin N → ℝ) :
    let xt := pgamNextPhase μ θt gθt
    let xr := pgamNextPhase μ θr gθr
    let y := pgamNextAmplitude μ βt βr gβt gβr
    fVal ≤ armijoQuadModelRepaired μ fVal θt θr gθt gθr βt βr gβt gβr xt xr y.1 y.2 := by
  intro xt xr y
  rw [isStarRisPhase_iff] at hθ
  have ht := phase_proj_inner_ge_normSq_div hμ hθ.1 gθt
  have hr := phase_proj_inner_ge_normSq_div hμ hθ.2 gθr
  have ha := amplitude_proj_inner_ge_normSq_div hμ hβ gβt gβr
  change (1 / (2 * μ)) * ∑ n : Fin N, ((y.1 n - βt n) ^ 2 + (y.2 n - βr n) ^ 2) ≤
    ∑ n : Fin N, (gβt n * (y.1 n - βt n) + gβr n * (y.2 n - βr n)) at ha
  rw [armijoQuadModelRepaired_def]
  simp only [Finset.sum_add_distrib] at ha ⊢
  linarith [ht, hr, ha]

/-- Mean-value quadratic lower bound for `armijoQuadModelRepaired`: if the directional derivative
along the segment from `(θ, β)` to `(x, y)` is `L`-Lipschitz (`L > 0`) and `0 < μ ≤ 1 / L`, then
the Armijo acceptance condition `armijoQuadModelRepaired ≤ f(x, y)` holds. -/
theorem armijoQuadModelRepaired_le_of_lipschitz_grad {N : ℕ} {μ L : ℝ} (hL : 0 < L)
    (hμ0 : 0 < μ) (hμL : μ ≤ 1 / L)
    (f : (Fin N → ℂ) → (Fin N → ℂ) → (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (θt θr gθt gθr xt xr : Fin N → ℂ) (βt βr gβt gβr yt yr : Fin N → ℝ)
    (φ' : ℝ → ℝ)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ ↦ f (θt + (s : ℂ) • (xt - θt)) (θr + (s : ℂ) • (xr - θr))
        (βt + s • (yt - βt)) (βr + s • (yr - βr))) (φ' t) t)
    (hφ0 : φ' 0 = 2 * (∑ n : Fin N, ((star (gθt n) * (xt n - θt n)).re +
        (star (gθr n) * (xr n - θr n)).re)) +
      ∑ n : Fin N, (gβt n * (yt n - βt n) + gβr n * (yr n - βr n)))
    (hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ' t - φ' 0| ≤
      t * L * (vecNormSq (xt - θt) + vecNormSq (xr - θr) +
        ∑ n : Fin N, ((yt n - βt n) ^ 2 + (yr n - βr n) ^ 2))) :
    armijoQuadModelRepaired μ (f θt θr βt βr) θt θr gθt gθr βt βr gβt gβr xt xr yt yr ≤
      f xt xr yt yr := by
  set Dθ := vecNormSq (xt - θt) + vecNormSq (xr - θr)
  set Dβ := ∑ n : Fin N, ((yt n - βt n) ^ 2 + (yr n - βr n) ^ 2)
  have hDθ : 0 ≤ Dθ := add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
  have hDβ : 0 ≤ Dβ := Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hL_le : L / 2 ≤ 1 / (2 * μ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hmul : μ * L ≤ 1 := (le_div_iff₀ hL).mp hμL
    linarith
  have hL_le_phase : L / 2 ≤ 1 / μ := by
    have h12 : 1 / (2 * μ) ≤ 1 / μ := by
      rw [div_le_div_iff₀ (by positivity) hμ0]; linarith
    exact le_trans hL_le h12
  have hφ_bound : f θt θr βt βr + φ' 0 - L * (Dθ + Dβ) / 2 ≤ f xt xr yt yr := by
    let φ : ℝ → ℝ := fun s ↦ f (θt + (s : ℂ) • (xt - θt)) (θr + (s : ℂ) • (xr - θr))
      (βt + s • (yt - βt)) (βr + s • (yr - βr))
    let ψ : ℝ → ℝ := fun s ↦ φ s - s * φ' 0 + (L * (Dθ + Dβ) / 2) * s ^ 2
    have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt ψ (φ' t - φ' 0 + L * (Dθ + Dβ) * t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s ↦ φ s - s * φ' 0) (φ' t - 1 * φ' 0) t :=
        (hderiv t ht).sub ((hasDerivAt_id t).mul_const (φ' 0))
      have h2 : HasDerivAt (fun s : ℝ ↦ (L * (Dθ + Dβ) / 2) * s ^ 2) (L * (Dθ + Dβ) * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (L * (Dθ + Dβ) / 2) using 1; ring
      simpa only [ψ, one_mul] using h1.fun_add h2
    have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
      fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ
      (fun t ↦ φ' t - φ' 0 + L * (Dθ + Dβ) * t) (by norm_num) hψ_cont
      (fun t ht ↦ hψ_deriv t (Set.Ioo_subset_Icc_self ht))
    have hnonneg : 0 ≤ φ' c - φ' 0 + L * (Dθ + Dβ) * c := by
      linarith [(abs_le.mp (hlip c (Set.Ioo_subset_Icc_self hc))).1]
    have hψ0 : ψ 0 = f θt θr βt βr := by simp [ψ, φ]
    have hψ1 : ψ 1 = f xt xr yt yr - φ' 0 + L * (Dθ + Dβ) / 2 := by simp [ψ, φ]
    rw [sub_zero, div_one, hψ1, hψ0] at hslope
    linarith
  have hpenθ : (L / 2) * Dθ ≤ (1 / μ) * Dθ := mul_le_mul_of_nonneg_right hL_le_phase hDθ
  have hpenβ : (L / 2) * Dβ ≤ (1 / (2 * μ)) * Dβ := mul_le_mul_of_nonneg_right hL_le hDβ
  rw [armijoQuadModelRepaired_def]
  have hmodel : f θt θr βt βr +
      2 * (∑ n : Fin N, ((star (gθt n) * (xt n - θt n)).re +
        (star (gθr n) * (xr n - θr n)).re)) -
      (1 / μ) * (vecNormSq (xt - θt) + vecNormSq (xr - θr)) +
      (∑ n : Fin N, (gβt n * (yt n - βt n) + gβr n * (yr n - βr n))) -
      (1 / (2 * μ)) * (∑ n : Fin N, ((yt n - βt n) ^ 2 + (yr n - βr n) ^ 2)) =
      f θt θr βt βr + φ' 0 - (1 / μ) * Dθ - (1 / (2 * μ)) * Dβ := by
    rw [hφ0]; dsimp [Dθ, Dβ]; ring
  rw [hmodel]
  linarith [hφ_bound, hpenθ, hpenβ]

/-- Monotonicity of any PGAM trajectory accepted under `armijoQuadModelRepaired`: combines
`le_armijoQuadModelRepaired_pgam` with `monotone_of_armijo_steps`. -/
theorem monotone_pgam_armijo_repaired {N : ℕ}
    (f : (Fin N → ℂ) → (Fin N → ℂ) → (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (θtSeq θrSeq gθtSeq gθrSeq : ℕ → Fin N → ℂ)
    (βtSeq βrSeq gβtSeq gβrSeq : ℕ → Fin N → ℝ) (μSeq : ℕ → ℝ)
    (hμ : ∀ n, 0 < μSeq n)
    (hθ : ∀ n, IsStarRisPhase (θtSeq n) (θrSeq n))
    (hβ : ∀ n k, βtSeq n k ^ 2 + βrSeq n k ^ 2 = 1)
    (hstepθt : ∀ n, θtSeq (n + 1) = pgamNextPhase (μSeq n) (θtSeq n) (gθtSeq n))
    (hstepθr : ∀ n, θrSeq (n + 1) = pgamNextPhase (μSeq n) (θrSeq n) (gθrSeq n))
    (hstepβt : ∀ n, βtSeq (n + 1) =
      (pgamNextAmplitude (μSeq n) (βtSeq n) (βrSeq n) (gβtSeq n) (gβrSeq n)).1)
    (hstepβr : ∀ n, βrSeq (n + 1) =
      (pgamNextAmplitude (μSeq n) (βtSeq n) (βrSeq n) (gβtSeq n) (gβrSeq n)).2)
    (harm : ∀ n, armijoQuadModelRepaired (μSeq n) (f (θtSeq n) (θrSeq n) (βtSeq n) (βrSeq n))
        (θtSeq n) (θrSeq n) (gθtSeq n) (gθrSeq n) (βtSeq n) (βrSeq n) (gβtSeq n) (gβrSeq n)
        (θtSeq (n + 1)) (θrSeq (n + 1)) (βtSeq (n + 1)) (βrSeq (n + 1)) ≤
      f (θtSeq (n + 1)) (θrSeq (n + 1)) (βtSeq (n + 1)) (βrSeq (n + 1))) :
    Monotone (fun n ↦ f (θtSeq n) (θrSeq n) (βtSeq n) (βrSeq n)) := by
  refine monotone_of_armijo_steps
    (qSeq := fun n ↦ armijoQuadModelRepaired (μSeq n)
      (f (θtSeq n) (θrSeq n) (βtSeq n) (βrSeq n))
      (θtSeq n) (θrSeq n) (gθtSeq n) (gθrSeq n) (βtSeq n) (βrSeq n) (gβtSeq n) (gβrSeq n)
      (θtSeq (n + 1)) (θrSeq (n + 1)) (βtSeq (n + 1)) (βrSeq (n + 1)))
    (fun n ↦ ?_) harm
  rw [hstepθt n, hstepθr n, hstepβt n, hstepβr n]
  exact le_armijoQuadModelRepaired_pgam (hμ n) _ (hθ n) (gθtSeq n) (gθrSeq n) (hβ n)
    (gβtSeq n) (gβrSeq n)

/-- Uniform `b`-bit quantized phase angle grid `\mathcal{F} = \{0, \Delta\theta, \ldots,
(2^b - 1)\Delta\theta\}` with `\Delta\theta = 2\pi / 2^b`. -/
def discretePhaseAngles (b : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ b)).image (fun m : ℕ ↦ (m : ℝ) * (2 * Real.pi / (2 ^ b : ℝ)))

theorem discretePhaseAngles_def (b : ℕ) :
    discretePhaseAngles b =
      (Finset.range (2 ^ b)).image (fun m : ℕ ↦ (m : ℝ) * (2 * Real.pi / (2 ^ b : ℝ))) := by rfl

/-- Uniform `b`-bit discrete unit-modulus phase codebook `\{\exp(j \varphi) : \varphi \in
\mathcal{F}\}`. -/
def discreteUnitPhases (b : ℕ) : Finset ℂ :=
  (discretePhaseAngles b).image (fun φ : ℝ ↦ Complex.exp (Complex.I * (φ : ℂ)))

theorem discreteUnitPhases_def (b : ℕ) :
    discreteUnitPhases b =
      (discretePhaseAngles b).image (fun φ : ℝ ↦ Complex.exp (Complex.I * (φ : ℂ))) := by rfl

/-- `1` belongs to `discreteUnitPhases b` for every bit resolution `b`. -/
theorem one_mem_discreteUnitPhases (b : ℕ) : (1 : ℂ) ∈ discreteUnitPhases b := by
  rw [discreteUnitPhases_def, discretePhaseAngles_def, Finset.mem_image]
  refine ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by positivity), by simp⟩, by simp⟩

/-- `discreteUnitPhases b` is nonempty for every `b : ℕ`. -/
theorem discreteUnitPhases_nonempty (b : ℕ) : (discreteUnitPhases b).Nonempty :=
  ⟨1, one_mem_discreteUnitPhases b⟩

/-- Every element of `discreteUnitPhases b` has unit modulus `1`. -/
theorem norm_eq_one_of_mem_discreteUnitPhases {b : ℕ} {z : ℂ} (hz : z ∈ discreteUnitPhases b) :
    ‖z‖ = 1 := by
  rcases Finset.mem_image.mp hz with ⟨φ, _, rfl⟩
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I φ

private theorem exists_min_discreteUnitPhases (b : ℕ) (z : ℂ) :
    ∃ w ∈ discreteUnitPhases b, ∀ w' ∈ discreteUnitPhases b, ‖z - w‖ ≤ ‖z - w'‖ := by
  obtain ⟨w, hw, hmin⟩ := Set.exists_min_image (discreteUnitPhases b : Set ℂ) (fun u ↦ ‖z - u‖)
    (discreteUnitPhases b).finite_toSet
    ((discreteUnitPhases b).coe_nonempty.mpr (discreteUnitPhases_nonempty b))
  exact ⟨w, Finset.mem_coe.mp hw, fun w' hw' ↦ hmin w' (Finset.mem_coe.mpr hw')⟩

/-- Nearest-point `b`-bit phase quantizer minimizing `\|z - w\|` over `w ∈ discreteUnitPhases b`. -/
def quantizePhase (b : ℕ) (z : ℂ) : ℂ :=
  (exists_min_discreteUnitPhases b z).choose

/-- `quantizePhase b z` belongs to the `b`-bit discrete phase codebook. -/
theorem quantizePhase_mem (b : ℕ) (z : ℂ) : quantizePhase b z ∈ discreteUnitPhases b :=
  (exists_min_discreteUnitPhases b z).choose_spec.1

/-- Every quantized phase has unit modulus `1`. -/
@[simp] theorem norm_quantizePhase (b : ℕ) (z : ℂ) : ‖quantizePhase b z‖ = 1 :=
  norm_eq_one_of_mem_discreteUnitPhases (quantizePhase_mem b z)

/-- Nearest-point optimality of `quantizePhase` over `discreteUnitPhases b`. -/
theorem norm_sub_quantizePhase_le (b : ℕ) (z : ℂ) {w : ℂ} (hw : w ∈ discreteUnitPhases b) :
    ‖z - quantizePhase b z‖ ≤ ‖z - w‖ :=
  (exists_min_discreteUnitPhases b z).choose_spec.2 w hw

/-- Coordinatewise `b`-bit STAR-RIS phase quantization. -/
def quantizeStarRisPhase {N : ℕ} (b : ℕ) (θ : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ quantizePhase b (θ n)

theorem quantizeStarRisPhase_def {N : ℕ} (b : ℕ) (θ : Fin N → ℂ) :
    quantizeStarRisPhase b θ = fun n ↦ quantizePhase b (θ n) := by rfl

@[simp] theorem quantizeStarRisPhase_apply {N : ℕ} (b : ℕ) (θ : Fin N → ℂ) (n : Fin N) :
    quantizeStarRisPhase b θ n = quantizePhase b (θ n) := by rfl

/-- Coordinatewise `b`-bit quantized phases satisfy `IsUnitModulusPhase`. -/
theorem isUnitModulusPhase_quantizeStarRisPhase {N : ℕ} (b : ℕ) (θ : Fin N → ℂ) :
    IsUnitModulusPhase (quantizeStarRisPhase b θ) := by
  rw [isUnitModulusPhase_iff]
  intro n
  simp

/-- Uniform `b`-bit phase quantization preserves `(P2)` feasibility `IsFeasibleP2`. -/
theorem isFeasibleP2_quantizeStarRisPhase {N : ℕ} (b : ℕ) {θt θr : Fin N → ℂ}
    {βt βr : Fin N → ℝ} (h : IsFeasibleP2 θt θr βt βr) :
    IsFeasibleP2 (quantizeStarRisPhase b θt) (quantizeStarRisPhase b θr) βt βr :=
  isFeasibleP2_iff.mpr
    ⟨isStarRisPhase_iff.mpr ⟨isUnitModulusPhase_quantizeStarRisPhase b θt,
      isUnitModulusPhase_quantizeStarRisPhase b θr⟩, (isFeasibleP2_iff.mp h).2⟩

private theorem norm_exp_I_mul_sub_exp_I_mul (φ ψ : ℝ) :
    ‖Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (Complex.I * (ψ : ℂ))‖ =
      2 * |Real.sin ((φ - ψ) / 2)| := by
  set μ : ℝ := (φ + ψ) / 2
  set δ : ℝ := (φ - ψ) / 2
  have hφ : (φ : ℂ) = (μ : ℂ) + (δ : ℂ) := by push_cast [μ, δ]; ring
  have hψ : (ψ : ℂ) = (μ : ℂ) - (δ : ℂ) := by push_cast [μ, δ]; ring
  have hdiff : Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (Complex.I * (ψ : ℂ)) =
      Complex.exp (Complex.I * (μ : ℂ)) * ((2 : ℂ) * Complex.I * (Real.sin δ : ℂ)) := by
    rw [hφ, hψ]
    have h1 : Complex.I * ((μ : ℂ) + (δ : ℂ)) = Complex.I * (μ : ℂ) + (δ : ℂ) * Complex.I := by
      ring
    have h2 : Complex.I * ((μ : ℂ) - (δ : ℂ)) = Complex.I * (μ : ℂ) + (-(δ : ℂ)) * Complex.I := by
      ring
    rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_sub]
    congr 1
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp [Complex.ofReal_sin]
    ring
  rw [hdiff, norm_mul, norm_mul, norm_mul, mul_comm Complex.I (μ : ℂ),
    Complex.norm_exp_ofReal_mul_I, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs]
  ring

/-- Sharp worst-case chordal quantization error bound on the unit circle: for every `‖u‖ = 1`,
`‖u - quantizePhase b u‖ ≤ 2 * sin(π / 2^(b + 1))`. -/
theorem norm_sub_quantizePhase_le_two_mul_sin (b : ℕ) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖u - quantizePhase b u‖ ≤ 2 * Real.sin (Real.pi / (2 ^ (b + 1) : ℝ)) := by
  set Q : ℕ := 2 ^ b
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  set Δ : ℝ := 2 * Real.pi / (Q : ℝ)
  have hΔ_pos : 0 < Δ := div_pos (by positivity [Real.pi_pos]) hQ_pos
  set φ : ℝ := if 0 ≤ Complex.arg u then Complex.arg u else Complex.arg u + 2 * Real.pi
  have hφ_nonneg : 0 ≤ φ := by
    dsimp [φ]; split_ifs with h
    · exact h
    · linarith [Complex.neg_pi_lt_arg u, Real.pi_pos]
  have hφ_lt : φ < 2 * Real.pi := by
    dsimp [φ]; split_ifs with h
    · linarith [Complex.arg_le_pi u, Real.pi_pos]
    · linarith [not_le.mp h]
  have hu_eq : u = Complex.exp (Complex.I * (φ : ℂ)) := by
    have hbase : Complex.exp (Complex.I * (Complex.arg u : ℂ)) = u := by
      have h := Complex.norm_mul_exp_arg_mul_I u
      rwa [hu, Complex.ofReal_one, one_mul, mul_comm _ Complex.I] at h
    dsimp [φ]; split_ifs with h
    · exact hbase.symm
    · have hadd : Complex.I * ((Complex.arg u + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * (Complex.arg u : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by push_cast; ring
      rw [hadd, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hbase]
  set t : ℝ := φ / Δ
  have ht_lt : t < (Q : ℝ) := by
    rw [div_lt_iff₀ hΔ_pos]; dsimp [Δ]; rw [mul_div_cancel₀ _ hQ_pos.ne']; exact hφ_lt
  set k : ℕ := ⌊t + 1 / 2⌋₊
  have hk_le_t : (k : ℝ) ≤ t + 1 / 2 := Nat.floor_le (by linarith [div_nonneg hφ_nonneg hΔ_pos.le])
  have ht_lt_k : t + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have habs_tk : |t - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hk_le_Q : k ≤ Q := by
    by_contra hgt; push Not at hgt
    have hQ1 : (Q : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
    linarith
  obtain ⟨w, hw_mem, hw_eq⟩ : ∃ w ∈ discreteUnitPhases b,
      w = Complex.exp (Complex.I * (((k : ℝ) * Δ : ℝ) : ℂ)) := by
    rcases lt_or_eq_of_le hk_le_Q with hlt | hQ
    · refine ⟨Complex.exp (Complex.I * (((k : ℝ) * Δ : ℝ) : ℂ)), ?_, rfl⟩
      rw [discreteUnitPhases_def, discretePhaseAngles_def, Finset.mem_image]
      exact ⟨(k : ℝ) * Δ,
        Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hlt, by dsimp [Δ, Q]; push_cast; rfl⟩, rfl⟩
    · rw [hQ]
      refine ⟨1, one_mem_discreteUnitPhases b, ?_⟩
      have h2pi : Complex.I * (((Q : ℝ) * Δ : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * Complex.I := by
        rw [mul_div_cancel₀ _ hQ_pos.ne']; push_cast; ring
      rw [h2pi, Complex.exp_two_pi_mul_I]
  have hmin : ‖u - quantizePhase b u‖ ≤ 2 * |Real.sin ((φ - (k : ℝ) * Δ) / 2)| := by
    have h0 := norm_sub_quantizePhase_le b u hw_mem
    have h1 : ‖u - w‖ = 2 * |Real.sin ((φ - (k : ℝ) * Δ) / 2)| := by
      rw [hu_eq, hw_eq, norm_exp_I_mul_sub_exp_I_mul]
    linarith
  have hδ_le : |(φ - (k : ℝ) * Δ) / 2| ≤ Real.pi / (2 ^ (b + 1) : ℝ) := by
    have hφ_sub : φ - (k : ℝ) * Δ = (t - (k : ℝ)) * Δ := by
      dsimp [t]; rw [sub_mul, div_mul_cancel₀ _ hΔ_pos.ne']
    rw [hφ_sub, abs_div, abs_mul, abs_of_pos hΔ_pos, show |(2 : ℝ)| = 2 by norm_num]
    have hstep : |t - (k : ℝ)| * Δ / 2 ≤ (1 / 2) * Δ / 2 := by nlinarith
    have hhalf : (1 / 2) * Δ / 2 = Real.pi / (2 ^ (b + 1) : ℝ) := by
      dsimp [Δ, Q]; rw [pow_succ]; push_cast; ring
    linarith
  have hpi_half : Real.pi / (2 ^ (b + 1) : ℝ) ≤ Real.pi / 2 := by
    have h2 : (2 : ℝ) ≤ (2 ^ (b + 1) : ℝ) := by
      rw [pow_succ']; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := b)]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2
  have hsin_nonneg : 0 ≤ Real.sin |(φ - (k : ℝ) * Δ) / 2| :=
    Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _)
      (le_trans hδ_le (le_trans hpi_half (by linarith [Real.pi_pos])))
  have hsin_abs : |Real.sin ((φ - (k : ℝ) * Δ) / 2)| = Real.sin |(φ - (k : ℝ) * Δ) / 2| := by
    rcases le_total 0 ((φ - (k : ℝ) * Δ) / 2) with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (by rwa [abs_of_nonneg h0] at hsin_nonneg)]
    · rw [abs_of_nonpos h0] at hsin_nonneg ⊢
      have heq : (φ - (k : ℝ) * Δ) / 2 = -(-((φ - (k : ℝ) * Δ) / 2)) := by ring
      conv_lhs => rw [heq, Real.sin_neg, abs_neg]
      exact abs_of_nonneg hsin_nonneg
  have hsin_mono : Real.sin |(φ - (k : ℝ) * Δ) / 2| ≤ Real.sin (Real.pi / (2 ^ (b + 1) : ℝ)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [abs_nonneg ((φ - (k : ℝ) * Δ) / 2), Real.pi_pos]) hpi_half hδ_le
  linarith

/-- Linearized `b`-bit phase quantization bound `‖u - quantizePhase b u‖ ≤ π / 2^b`. -/
theorem norm_sub_quantizePhase_le_pi_div (b : ℕ) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖u - quantizePhase b u‖ ≤ Real.pi / (2 ^ b : ℝ) := by
  have h1 := norm_sub_quantizePhase_le_two_mul_sin b hu
  have h2 := Real.sin_le (by positivity [Real.pi_pos] : 0 ≤ Real.pi / (2 ^ (b + 1) : ℝ))
  have h3 : 2 * (Real.pi / (2 ^ (b + 1) : ℝ)) = Real.pi / (2 ^ b : ℝ) := by rw [pow_succ]; ring
  linarith

end

end Papers.arxiv_2404_16394
