module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinzi Zhang, Ashok Cutkosky, "Random
   Scaling and Momentum for Non-smooth Non-convex Optimization", arXiv:2405.09742 (v1),
   https://arxiv.org/abs/2405.09742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09742.LowerBoundCore

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Decoupled Stochastic Gradient Oracle for the Smooth Hard Objective (`LowerBoundOracle`)

Constructs the Bernoulli stochastic gradient oracle `penalizedGradEst` on `Bool` for
`smoothHardObjective`, together with its decoupled prefix truncations `safeGradFromM` and
`penalizedGradEstTrunc` used in the `SO(d)` stabilizer-invariance proof of
`Corollary \ref{cor:lower-bound}`.

## Main declarations

- `bernoulliBoolMeasure`: Bernoulli(`p`) probability measure on `Bool`.
- `revBasisVec`, `yHatCoord`: rotated reversed-chain basis vectors `L_U e_{d - 1 - i}` and the
  compressed chain coordinates `⟪ballMap R (lam⁻¹ • x), revBasisVec U hi⟫`.
- `activeChainIdx`, `truncChainIdx`: smallest active index `m ≤ T` (resp. `m ≤ mBound`) after
  which all compressed coordinates lie in `[-1 / 2, 1 / 2]`.
- `safeChainCoeff`, `liftChainVec`, `safeGradFromM`, `safeGrad`: prefix-truncated chain gradient
  and safe deterministic estimator satisfying `‖∇F_U(x) - safeGrad U x‖ ≤ 5 * H0 * lam`.
- `penalizedGradEst`, `penalizedGradEstTrunc`: unbiased bounded-variance Bernoulli oracle
  (`HasStochasticGradOracle`) and its decoupled `mBound`-truncated surrogate invariant under
  `stabilizerEmb (Nat.sub_le d m)`.

## Source correspondence

- `lower.tex`: `Corollary \ref{cor:lower-bound}` stochastic gradient oracle construction.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2405_09742

/-! ### 1. Bernoulli Probability Measure on `Bool` -/

section BernoulliBool

/-- Bernoulli(`p`) measure on `Bool` (`p` mass on `true`, `1 - p` mass on `false`). -/
def bernoulliBoolMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - p) • Measure.dirac false + ENNReal.ofReal p • Measure.dirac true

theorem bernoulliBoolMeasure_def (p : ℝ) :
    bernoulliBoolMeasure p =
      ENNReal.ofReal (1 - p) • Measure.dirac false + ENNReal.ofReal p • Measure.dirac true := by
  unfold bernoulliBoolMeasure; rfl

theorem isProbabilityMeasure_bernoulliBoolMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure p) := by
  refine ⟨?_⟩
  rw [bernoulliBoolMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _),
    Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0]
  simp

theorem integrable_bernoulliBoolMeasure {E : Type*} [NormedAddCommGroup E]
    (p : ℝ) (f : Bool → E) : Integrable f (bernoulliBoolMeasure p) := by
  rw [bernoulliBoolMeasure_def]
  exact (Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top).add_measure
    (Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top)

theorem integral_bernoulliBoolMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → E) :
    ∫ b : Bool, f b ∂(bernoulliBoolMeasure p) = (1 - p) • f false + p • f true := by
  rw [bernoulliBoolMeasure_def,
    integral_add_measure
      (Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top)
      (Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0]

theorem bernoulliBoolMeasure_real_true {p : ℝ} (hp0 : 0 ≤ p) :
    (bernoulliBoolMeasure p).real {true} = p := by
  rw [Measure.real, bernoulliBoolMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (MeasurableSet.singleton true),
    Measure.dirac_apply' _ (MeasurableSet.singleton true)]
  simp [hp0]

end BernoulliBool

/-! ### 2. Orthogonal Equivariance, Basis Vectors, and Compressed Chain Coordinates -/

section Coordinates

/-- Rotated reversed-chain basis vector `L_U e_{d - 1 - i}` for `i < T ≤ d`. -/
def revBasisVec {d T : ℕ} (hTd : T ≤ d) (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    {i : ℕ} (hi : i < T) : EuclideanSpace ℝ (Fin d) :=
  Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
    (EuclideanSpace.single (revChainIdx hTd hi) (1 : ℝ))

theorem revBasisVec_def {d T : ℕ} (hTd : T ≤ d) (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    {i : ℕ} (hi : i < T) :
    revBasisVec hTd U hi =
      Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
        (EuclideanSpace.single (revChainIdx hTd hi) (1 : ℝ)) := by
  unfold revBasisVec; rfl

theorem norm_revBasisVec {d T : ℕ} (hTd : T ≤ d) (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    {i : ℕ} (hi : i < T) : ‖revBasisVec hTd U hi‖ = 1 := by
  rw [revBasisVec_def, LinearIsometryEquiv.norm_map, EuclideanSpace.single, PiLp.norm_single,
    norm_one]

theorem continuous_revBasisVec {d T : ℕ} (hTd : T ≤ d) {i : ℕ} (hi : i < T) :
    Continuous (fun U : Matrix.specialOrthogonalGroup (Fin d) ℝ ↦ revBasisVec hTd U hi) := by
  have heq :
      (fun U : Matrix.specialOrthogonalGroup (Fin d) ℝ ↦ revBasisVec hTd U hi) =
        fun U : Matrix.specialOrthogonalGroup (Fin d) ℝ ↦
          WithLp.toLp 2 ((U : Matrix (Fin d) (Fin d) ℝ).col (revChainIdx hTd hi)) := by
    ext U k
    rw [revBasisVec_def, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_single]
  rw [heq]
  refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)) ?_
  exact continuous_pi fun k ↦ (continuous_subtype_val.matrix_elem k (revChainIdx hTd hi))

theorem revBasisVec_mul_stabilizerEmb {d T m : ℕ} (hTd : T ≤ d)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (h : Matrix.specialOrthogonalGroup (Fin (d - m)) ℝ)
    {i : ℕ} (hi : i < T) (him : i < m) :
    revBasisVec hTd (U * Matrix.SpecialOrthogonalGroup.stabilizerEmb (Nat.sub_le d m) h) hi =
      revBasisVec hTd U hi := by
  rw [revBasisVec_def, revBasisVec_def, map_mul, LinearIsometryEquiv.mul_def,
    LinearIsometryEquiv.trans_apply]
  congr 1
  ext r
  rw [Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_single, WithLp.ofLp_toLp,
    Matrix.col_apply, Matrix.SpecialOrthogonalGroup.stabilizerEmb_apply_of_le_right
      (Nat.sub_le d m) h r (le_revChainIdx_of_lt hTd hi him)]
  simp [EuclideanSpace.single]

theorem ballScale_toLinearIsometryEquiv_symm {d : ℕ} (R : ℝ)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ballScale R (lam⁻¹ • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x) =
      ballScale R (lam⁻¹ • x) := by
  simp only [ballScale_def, norm_smul, LinearIsometryEquiv.norm_map]

theorem toLinearIsometryEquiv_ballMap {d : ℕ} (R : ℝ)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
        (ballMap R (lam⁻¹ • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x)) =
      ballMap R (lam⁻¹ • x) := by
  rw [ballMap_def, ballMap_def, ballScale_toLinearIsometryEquiv_symm, map_smul, map_smul,
    LinearIsometryEquiv.apply_symm_apply]

theorem toLinearIsometryEquiv_ballMapDeriv {d : ℕ} (R : ℝ)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (lam : ℝ)
    (x δ : EuclideanSpace ℝ (Fin d)) :
    Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
        (ballMapDeriv R (lam⁻¹ •
          (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x) δ) =
      ballMapDeriv R (lam⁻¹ • x)
        (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U δ) := by
  let L := Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
  simp only [ballMapDeriv_apply, ballScale_toLinearIsometryEquiv_symm, map_sub, map_smul]
  have hinner : ⟪lam⁻¹ • L.symm x, δ⟫_ℝ = ⟪lam⁻¹ • x, L δ⟫_ℝ := by
    calc ⟪lam⁻¹ • L.symm x, δ⟫_ℝ
        = ⟪L (lam⁻¹ • L.symm x), L δ⟫_ℝ := (L.inner_map_map _ _).symm
      _ = ⟪lam⁻¹ • x, L δ⟫_ℝ := by rw [map_smul, LinearIsometryEquiv.apply_symm_apply]
  rw [hinner, LinearIsometryEquiv.apply_symm_apply]

/-- Compressed chain coordinate `i` (`0` for `T ≤ i`) of
`ballMap (chainBallRadius T) (lam⁻¹ • U⁻¹ x)`. -/
def yHatCoord {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (T : ℕ) (hTd : T ≤ d)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : ℕ) : ℝ :=
  if hi : i < T then
    ⟪ballMap (chainBallRadius T) (lam⁻¹ • x), revBasisVec hTd U hi⟫_ℝ
  else 0

theorem yHatCoord_def {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (T : ℕ) (hTd : T ≤ d)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    yHatCoord U T hTd lam x i =
      if hi : i < T then
        ⟪ballMap (chainBallRadius T) (lam⁻¹ • x), revBasisVec hTd U hi⟫_ℝ
      else 0 := by
  unfold yHatCoord; rfl

theorem yHatCoord_eq_ofLp {d T : ℕ} (hTd : T ≤ d)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {i : ℕ} (hi : i < T) :
    yHatCoord U T hTd lam x i =
      (revEquiv d (ballMap (chainBallRadius T)
        (lam⁻¹ • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x))).ofLp
        ⟨i, Nat.lt_of_lt_of_le hi hTd⟩ := by
  let L := Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
  rw [yHatCoord_def, dite_eq_left hi, revEquiv_apply_ofLp, revBasisVec_def]
  have hrev : Fin.rev (⟨i, Nat.lt_of_lt_of_le hi hTd⟩ : Fin d) = revChainIdx hTd hi :=
    (revChainIdx_def hTd hi).symm
  rw [hrev]
  calc ⟪ballMap (chainBallRadius T) (lam⁻¹ • x),
          L (EuclideanSpace.single (revChainIdx hTd hi) (1 : ℝ))⟫_ℝ
      = ⟪L (ballMap (chainBallRadius T) (lam⁻¹ • L.symm x)),
          L (EuclideanSpace.single (revChainIdx hTd hi) (1 : ℝ))⟫_ℝ := by
          rw [toLinearIsometryEquiv_ballMap]
    _ = ⟪ballMap (chainBallRadius T) (lam⁻¹ • L.symm x),
          EuclideanSpace.single (revChainIdx hTd hi) (1 : ℝ)⟫_ℝ :=
          L.inner_map_map _ _
    _ = (ballMap (chainBallRadius T) (lam⁻¹ • L.symm x)).ofLp (revChainIdx hTd hi) := by
          simp [EuclideanSpace.inner_single_right]

theorem yHatCoord_mul_stabilizerEmb {d T m : ℕ} (hTd : T ≤ d)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (h : Matrix.specialOrthogonalGroup (Fin (d - m)) ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) {i : ℕ} (him : i < m) :
    yHatCoord (U * Matrix.SpecialOrthogonalGroup.stabilizerEmb (Nat.sub_le d m) h)
        T hTd lam x i =
      yHatCoord U T hTd lam x i := by
  rw [yHatCoord_def, yHatCoord_def]
  split_ifs with hi
  · rw [revBasisVec_mul_stabilizerEmb hTd U h hi him]
  · rfl

theorem continuous_ballScale {d : ℕ} (R : ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ ballScale R z) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ ballScale R z) =
      fun z ↦ Real.sqrt (1 + ‖z‖ ^ 2 / R ^ 2) := funext (ballScale_def R)
  rw [heq]
  exact Real.continuous_sqrt.comp
    (continuous_const.add ((continuous_norm.pow 2).div_const (R ^ 2)))

theorem continuous_ballMap {d : ℕ} (R : ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ ballMap R z) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ ballMap R z) =
      fun z ↦ (ballScale R z)⁻¹ • z := funext (ballMap_def R)
  rw [heq]
  exact ((continuous_ballScale R).inv₀ fun z ↦ (ballScale_pos R z).ne').smul continuous_id

theorem continuous_yHatCoord_prod {d T : ℕ} (hTd : T ≤ d) (lam : ℝ) (i : ℕ) :
    Continuous (fun p : Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      yHatCoord p.1 T hTd lam p.2 i) := by
  by_cases hi : i < T
  · have heq :
        (fun p : Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
          yHatCoord p.1 T hTd lam p.2 i) =
        fun p ↦ ⟪ballMap (chainBallRadius T) (lam⁻¹ • p.2), revBasisVec hTd p.1 hi⟫_ℝ :=
      funext fun p ↦ by rw [yHatCoord_def, dite_eq_left hi]
    rw [heq]
    have hsm : Continuous (fun p :
        Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦ lam⁻¹ • p.2) :=
      (continuous_const : Continuous fun _ :
        Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦ lam⁻¹).smul
        continuous_snd
    exact ((continuous_ballMap (chainBallRadius T)).comp hsm).inner
      ((continuous_revBasisVec hTd hi).comp continuous_fst)
  · have heq :
        (fun p : Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
          yHatCoord p.1 T hTd lam p.2 i) = fun _ ↦ 0 :=
      funext fun p ↦ by rw [yHatCoord_def, dite_eq_right hi]
    rw [heq]
    exact continuous_const

end Coordinates

/-! ### 3. Active and Truncated Progress Indices (`activeChainIdx`, `truncChainIdx`) -/

section ProgressIndices

/-- Smallest `m ≤ T` such that `|yHatCoord U T hTd lam x j| ≤ 1 / 2` for all `j ∈ [m, T)`. -/
def activeChainIdx {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (T : ℕ) (hTd : T ≤ d)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℕ := by
  classical
  exact Nat.find (show ∃ m : ℕ, m ≤ T ∧
      ∀ j : ℕ, m ≤ j → j < T → |yHatCoord U T hTd lam x j| ≤ 1 / 2 from
    ⟨T, le_rfl, fun _ hj1 hj2 ↦ absurd hj1 (not_le_of_gt hj2)⟩)

/-- Truncated smallest index `m ≤ mBound` such that `|yHatCoord ... j| ≤ 1 / 2` on `[m, mBound)`. -/
def truncChainIdx {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (T : ℕ) (hTd : T ≤ d)
    (lam : ℝ) (mBound : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℕ := by
  classical
  exact Nat.find (show ∃ m : ℕ, m ≤ mBound ∧
      ∀ j : ℕ, m ≤ j → j < mBound → |yHatCoord U T hTd lam x j| ≤ 1 / 2 from
    ⟨mBound, le_rfl, fun _ hj1 hj2 ↦ absurd hj1 (not_le_of_gt hj2)⟩)

theorem activeChainIdx_le {d T : ℕ} (hTd : T ≤ d)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    activeChainIdx U T hTd lam x ≤ T := by
  classical
  have hex : ∃ m : ℕ, m ≤ T ∧
      ∀ j : ℕ, m ≤ j → j < T → |yHatCoord U T hTd lam x j| ≤ 1 / 2 :=
    ⟨T, le_rfl, fun _ hj1 hj2 ↦ absurd hj1 (not_le_of_gt hj2)⟩
  exact (Nat.find_spec hex).1

theorem abs_yHatCoord_le_of_activeChainIdx_le {d T : ℕ} (hTd : T ≤ d)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {j : ℕ} (hj1 : activeChainIdx U T hTd lam x ≤ j) (hj2 : j < T) :
    |yHatCoord U T hTd lam x j| ≤ 1 / 2 := by
  classical
  have hex : ∃ m : ℕ, m ≤ T ∧
      ∀ j : ℕ, m ≤ j → j < T → |yHatCoord U T hTd lam x j| ≤ 1 / 2 :=
    ⟨T, le_rfl, fun _ h1 h2 ↦ absurd h1 (not_le_of_gt h2)⟩
  exact (Nat.find_spec hex).2 j hj1 hj2

theorem truncChainIdx_le {d T : ℕ} (hTd : T ≤ d)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (lam : ℝ) (mBound : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    truncChainIdx U T hTd lam mBound x ≤ mBound := by
  classical
  have hex : ∃ m : ℕ, m ≤ mBound ∧
      ∀ j : ℕ, m ≤ j → j < mBound → |yHatCoord U T hTd lam x j| ≤ 1 / 2 :=
    ⟨mBound, le_rfl, fun _ hj1 hj2 ↦ absurd hj1 (not_le_of_gt hj2)⟩
  exact (Nat.find_spec hex).1

theorem abs_yHatCoord_le_of_truncChainIdx_le {d T : ℕ} (hTd : T ≤ d)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (lam : ℝ) (mBound : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) {j : ℕ}
    (hj1 : truncChainIdx U T hTd lam mBound x ≤ j) (hj2 : j < mBound) :
    |yHatCoord U T hTd lam x j| ≤ 1 / 2 := by
  classical
  have hex : ∃ m : ℕ, m ≤ mBound ∧
      ∀ j : ℕ, m ≤ j → j < mBound → |yHatCoord U T hTd lam x j| ≤ 1 / 2 :=
    ⟨mBound, le_rfl, fun _ h1 h2 ↦ absurd h1 (not_le_of_gt h2)⟩
  exact (Nat.find_spec hex).2 j hj1 hj2

theorem activeChainIdx_eq_truncChainIdx {d T mBound : ℕ} (hTd : T ≤ d) (hm : mBound ≤ T)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hgood : ∀ j : ℕ, mBound ≤ j → j < T → |yHatCoord U T hTd lam x j| ≤ 1 / 2) :
    activeChainIdx U T hTd lam x = truncChainIdx U T hTd lam mBound x := by
  classical
  have ha_le_mb : activeChainIdx U T hTd lam x ≤ mBound :=
    Nat.find_min' _ ⟨hm, hgood⟩
  have htr_le_a : truncChainIdx U T hTd lam mBound x ≤ activeChainIdx U T hTd lam x :=
    Nat.find_min' _ ⟨ha_le_mb, fun j hj1 hj2 ↦
      abs_yHatCoord_le_of_activeChainIdx_le hTd U lam x hj1 (lt_of_lt_of_le hj2 hm)⟩
  have ha_le_tr : activeChainIdx U T hTd lam x ≤ truncChainIdx U T hTd lam mBound x := by
    refine Nat.find_min' _ ⟨(truncChainIdx_le hTd U lam mBound x).trans hm, fun j hj1 hj2 ↦ ?_⟩
    by_cases hjb : j < mBound
    · exact abs_yHatCoord_le_of_truncChainIdx_le hTd U lam mBound x hj1 hjb
    · exact hgood j (Nat.le_of_not_lt hjb) hj2
  exact Nat.le_antisymm ha_le_tr htr_le_a

theorem truncChainIdx_mul_stabilizerEmb {d T mBound m : ℕ} (hTd : T ≤ d)
    (hbm : mBound ≤ m) (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (h : Matrix.specialOrthogonalGroup (Fin (d - m)) ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    truncChainIdx (U * Matrix.SpecialOrthogonalGroup.stabilizerEmb (Nat.sub_le d m) h)
        T hTd lam mBound x =
      truncChainIdx U T hTd lam mBound x := by
  classical
  have heq : ∀ j : ℕ, j < mBound →
      yHatCoord (U * Matrix.SpecialOrthogonalGroup.stabilizerEmb (Nat.sub_le d m) h)
        T hTd lam x j = yHatCoord U T hTd lam x j :=
    fun j hj ↦ yHatCoord_mul_stabilizerEmb hTd U h lam x (lt_of_lt_of_le hj hbm)
  refine Nat.le_antisymm ?_ ?_
  · refine Nat.find_min' _ ⟨truncChainIdx_le hTd U lam mBound x, fun j hj1 hj2 ↦ ?_⟩
    rw [heq j hj2]
    exact abs_yHatCoord_le_of_truncChainIdx_le hTd U lam mBound x hj1 hj2
  · refine Nat.find_min' _ ⟨truncChainIdx_le hTd _ lam mBound x, fun j hj1 hj2 ↦ ?_⟩
    rw [← heq j hj2]
    exact abs_yHatCoord_le_of_truncChainIdx_le hTd _ lam mBound x hj1 hj2

private lemma activeChainIdx_eq_sum_range {d T : ℕ} (hTd : T ≤ d)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    activeChainIdx U T hTd lam x =
      ∑ m ∈ Finset.range T,
        if ∃ j ∈ Finset.Ico m T, (1 / 2 : ℝ) < |yHatCoord U T hTd lam x j| then 1 else 0 := by
  classical
  have ha := activeChainIdx_le hTd U lam x
  have hcond : ∀ m : ℕ, m < activeChainIdx U T hTd lam x ↔
      ∃ j ∈ Finset.Ico m T, (1 / 2 : ℝ) < |yHatCoord U T hTd lam x j| := fun m ↦ by
    constructor
    · intro hm
      by_contra hno; push Not at hno
      have hmin : activeChainIdx U T hTd lam x ≤ m :=
        Nat.find_min' _ ⟨hm.le.trans ha, fun j hj1 hj2 ↦ hno j (Finset.mem_Ico.mpr ⟨hj1, hj2⟩)⟩
      omega
    · rintro ⟨j, hj, hgt⟩
      rw [Finset.mem_Ico] at hj
      by_contra hge
      have hle := abs_yHatCoord_le_of_activeChainIdx_le hTd U lam x
        ((Nat.le_of_not_lt hge).trans hj.1) hj.2
      linarith
  have hcongr : ∑ m ∈ Finset.range T,
      (if ∃ j ∈ Finset.Ico m T, (1 / 2 : ℝ) < |yHatCoord U T hTd lam x j| then 1 else 0) =
      ∑ m ∈ Finset.range T, if m < activeChainIdx U T hTd lam x then 1 else 0 :=
    Finset.sum_congr rfl fun m _ ↦ by
      by_cases hm : m < activeChainIdx U T hTd lam x
      · rw [ite_eq_left ((hcond m).mp hm), ite_eq_left hm]
      · rw [ite_eq_right (mt (hcond m).mpr hm), ite_eq_right hm]
  rw [hcongr, ← Finset.sum_filter]
  have hfilt : (Finset.range T).filter (fun m ↦ m < activeChainIdx U T hTd lam x) =
      Finset.range (activeChainIdx U T hTd lam x) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp [hfilt]

private lemma truncChainIdx_eq_sum_range {d T mBound : ℕ} (hTd : T ≤ d)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    truncChainIdx U T hTd lam mBound x =
      ∑ m ∈ Finset.range mBound,
        if ∃ j ∈ Finset.Ico m mBound, (1 / 2 : ℝ) < |yHatCoord U T hTd lam x j|
        then 1 else 0 := by
  classical
  have htr := truncChainIdx_le hTd U lam mBound x
  have hcond : ∀ m : ℕ, m < truncChainIdx U T hTd lam mBound x ↔
      ∃ j ∈ Finset.Ico m mBound, (1 / 2 : ℝ) < |yHatCoord U T hTd lam x j| := fun m ↦ by
    constructor
    · intro hm
      by_contra hno; push Not at hno
      have hmin : truncChainIdx U T hTd lam mBound x ≤ m :=
        Nat.find_min' _ ⟨hm.le.trans htr,
          fun j hj1 hj2 ↦ hno j (Finset.mem_Ico.mpr ⟨hj1, hj2⟩)⟩
      omega
    · rintro ⟨j, hj, hgt⟩
      rw [Finset.mem_Ico] at hj
      by_contra hge
      have hle := abs_yHatCoord_le_of_truncChainIdx_le hTd U lam mBound x
        ((Nat.le_of_not_lt hge).trans hj.1) hj.2
      linarith
  have hcongr : ∑ m ∈ Finset.range mBound,
      (if ∃ j ∈ Finset.Ico m mBound, (1 / 2 : ℝ) < |yHatCoord U T hTd lam x j|
        then 1 else 0) =
      ∑ m ∈ Finset.range mBound, if m < truncChainIdx U T hTd lam mBound x then 1 else 0 :=
    Finset.sum_congr rfl fun m _ ↦ by
      by_cases hm : m < truncChainIdx U T hTd lam mBound x
      · rw [ite_eq_left ((hcond m).mp hm), ite_eq_left hm]
      · rw [ite_eq_right (mt (hcond m).mpr hm), ite_eq_right hm]
  rw [hcongr, ← Finset.sum_filter]
  have hfilt : (Finset.range mBound).filter (fun m ↦ m < truncChainIdx U T hTd lam mBound x) =
      Finset.range (truncChainIdx U T hTd lam mBound x) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp [hfilt]

theorem measurable_activeChainIdx_prod {d T : ℕ} (hTd : T ≤ d) (lam : ℝ) :
    Measurable (fun p : Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      activeChainIdx p.1 T hTd lam p.2) := by
  classical
  have heq : (fun p : Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      activeChainIdx p.1 T hTd lam p.2) =
      fun p ↦ ∑ m ∈ Finset.range T,
        if ∃ j ∈ Finset.Ico m T, (1 / 2 : ℝ) < |yHatCoord p.1 T hTd lam p.2 j| then 1 else 0 :=
    funext fun p ↦ activeChainIdx_eq_sum_range hTd p.1 lam p.2
  rw [heq]
  refine Finset.measurable_sum _ fun m _ ↦ Measurable.ite ?_ measurable_const measurable_const
  have hset : {p : Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) |
      ∃ j ∈ Finset.Ico m T, (1 / 2 : ℝ) < |yHatCoord p.1 T hTd lam p.2 j|} =
      ⋃ j ∈ Finset.Ico m T,
        {p | (1 / 2 : ℝ) < |yHatCoord p.1 T hTd lam p.2 j|} := by
    ext p; simp
  rw [hset]
  exact Finset.measurableSet_biUnion (Finset.Ico m T) fun j _ ↦
    measurableSet_lt measurable_const (continuous_yHatCoord_prod hTd lam j).abs.measurable

theorem measurable_truncChainIdx_prod {d T : ℕ} (hTd : T ≤ d) (lam : ℝ) (mBound : ℕ) :
    Measurable (fun p : Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      truncChainIdx p.1 T hTd lam mBound p.2) := by
  classical
  have heq : (fun p : Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      truncChainIdx p.1 T hTd lam mBound p.2) =
      fun p ↦ ∑ m ∈ Finset.range mBound,
        if ∃ j ∈ Finset.Ico m mBound, (1 / 2 : ℝ) < |yHatCoord p.1 T hTd lam p.2 j|
        then 1 else 0 :=
    funext fun p ↦ truncChainIdx_eq_sum_range hTd p.1 lam p.2
  rw [heq]
  refine Finset.measurable_sum _ fun m _ ↦ Measurable.ite ?_ measurable_const measurable_const
  have hset : {p : Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) |
      ∃ j ∈ Finset.Ico m mBound, (1 / 2 : ℝ) < |yHatCoord p.1 T hTd lam p.2 j|} =
      ⋃ j ∈ Finset.Ico m mBound,
        {p | (1 / 2 : ℝ) < |yHatCoord p.1 T hTd lam p.2 j|} := by
    ext p; simp
  rw [hset]
  exact Finset.measurableSet_biUnion (Finset.Ico m mBound) fun j _ ↦
    measurableSet_lt measurable_const (continuous_yHatCoord_prod hTd lam j).abs.measurable

end ProgressIndices

/-! ### 4. Safe Truncated Gradient, Decoupled Estimator, and Stochastic Oracle -/

section SafeGradient

/-- Prefix-truncated chain gradient coefficient at index `i`, reading only `yHat j` for `j < m`
and vanishing for `m ≤ i`. Equals `zeroChainBaseGradCoord` when `m = T`. -/
def safeChainCoeff (yHat : ℕ → ℝ) (m i : ℕ) : ℝ :=
  if i < m then
    -((if i = 0 then deriv phiChain (yHat 0) else 0) +
      (if 1 ≤ i then
        psiChain (-yHat (i - 1)) * deriv phiChain (-yHat i) +
          psiChain (yHat (i - 1)) * deriv phiChain (yHat i)
      else 0) +
      (if i + 1 < m then
        deriv psiChain (-yHat i) * phiChain (-yHat (i + 1)) +
          deriv psiChain (yHat i) * phiChain (yHat (i + 1))
      else 0))
  else 0

theorem safeChainCoeff_def (yHat : ℕ → ℝ) (m i : ℕ) :
    safeChainCoeff yHat m i =
      if i < m then
        -((if i = 0 then deriv phiChain (yHat 0) else 0) +
          (if 1 ≤ i then
            psiChain (-yHat (i - 1)) * deriv phiChain (-yHat i) +
              psiChain (yHat (i - 1)) * deriv phiChain (yHat i)
          else 0) +
          (if i + 1 < m then
            deriv psiChain (-yHat i) * phiChain (-yHat (i + 1)) +
              deriv psiChain (yHat i) * phiChain (yHat (i + 1))
          else 0))
      else 0 := by
  unfold safeChainCoeff; rfl

theorem safeChainCoeff_congr_lt {yHat₁ yHat₂ : ℕ → ℝ} {m i : ℕ}
    (h : ∀ j < m, yHat₁ j = yHat₂ j) :
    safeChainCoeff yHat₁ m i = safeChainCoeff yHat₂ m i := by
  rw [safeChainCoeff_def, safeChainCoeff_def]
  by_cases him : i < m
  · rw [ite_eq_left him, ite_eq_left him]
    congr 2
    · congr 1
      · by_cases h0 : i = 0
        · simp [h0, h 0 (h0 ▸ him)]
        · simp [h0]
      · by_cases h1 : 1 ≤ i
        · simp [h1, h (i - 1) (by omega), h i him]
        · simp [h1]
    · by_cases h2 : i + 1 < m
      · simp [h2, h i him, h (i + 1) h2]
      · simp [h2]
  · simp [him]

/-- Lifts chain coefficients `c : ℕ → ℝ` (`0 ≤ i < min mLim T`) into `EuclideanSpace ℝ (Fin d)`. -/
def liftChainVec {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (T : ℕ) (hTd : T ≤ d)
    (c : ℕ → ℝ) (mLim : ℕ) : EuclideanSpace ℝ (Fin d) :=
  ∑ i ∈ Finset.range (min mLim T),
    if hi : i < T then c i • revBasisVec hTd U hi else 0

theorem liftChainVec_def {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (T : ℕ)
    (hTd : T ≤ d) (c : ℕ → ℝ) (mLim : ℕ) :
    liftChainVec U T hTd c mLim =
      ∑ i ∈ Finset.range (min mLim T),
        if hi : i < T then c i • revBasisVec hTd U hi else 0 := by
  unfold liftChainVec; rfl

theorem liftChainVec_eq_T_of_zero {d T : ℕ} (hTd : T ≤ d)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (c : ℕ → ℝ) {mLim : ℕ}
    (hm : mLim ≤ T) (hc : ∀ i, mLim ≤ i → i < T → c i = 0) :
    liftChainVec U T hTd c mLim = liftChainVec U T hTd c T := by
  rw [liftChainVec_def, liftChainVec_def, min_eq_left hm, min_self]
  refine Finset.sum_subset (Finset.range_mono hm) fun i hi1 hi2 ↦ ?_
  rw [Finset.mem_range] at hi1 hi2
  rw [dite_eq_left hi1, hc i (Nat.le_of_not_lt hi2) hi1, zero_smul]

theorem liftChainVec_mul_stabilizerEmb {d T mLim m : ℕ} (hTd : T ≤ d)
    (hlim : mLim ≤ m) (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (h : Matrix.specialOrthogonalGroup (Fin (d - m)) ℝ) (c : ℕ → ℝ) :
    liftChainVec (U * Matrix.SpecialOrthogonalGroup.stabilizerEmb (Nat.sub_le d m) h)
        T hTd c mLim =
      liftChainVec U T hTd c mLim := by
  rw [liftChainVec_def, liftChainVec_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have him : i < m := lt_of_lt_of_le (lt_of_lt_of_le hi (min_le_left _ _)) hlim
  split_ifs with hiT
  · rw [revBasisVec_mul_stabilizerEmb hTd U h hiT him]
  · rfl

private lemma liftChainVec_eq_toLinearIsometryEquiv_revEquiv {d T : ℕ} (hTd : T ≤ d)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d))
    (hw : ∀ k : Fin d, T ≤ k.val → w.ofLp k = 0) :
    liftChainVec U T hTd
        (fun i ↦ if hi : i < T then w.ofLp ⟨i, Nat.lt_of_lt_of_le hi hTd⟩ else 0) T =
      Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U (revEquiv d w) := by
  apply (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm.injective
  apply (revEquiv d).injective
  rw [LinearIsometryEquiv.symm_apply_apply, revEquiv_revEquiv]
  ext k
  rw [liftChainVec_def, min_self, map_sum, map_sum]
  have hterm : ∀ i ∈ Finset.range T,
      (revEquiv d ((Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm
        (if hi : i < T then (if hi' : i < T then w.ofLp ⟨i, Nat.lt_of_lt_of_le hi' hTd⟩ else 0) •
          revBasisVec hTd U hi else 0))).ofLp k =
      if i = k.val then w.ofLp k else 0 := fun i hi ↦ by
    have hiT : i < T := Finset.mem_range.mp hi
    rw [dite_eq_left hiT, dite_eq_left hiT, revBasisVec_def, map_smul,
      LinearIsometryEquiv.symm_apply_apply, map_smul, revEquiv_single, rev_revChainIdx,
      PiLp.smul_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, smul_eq_mul]
    by_cases hki : i = k.val
    · have hkeq : (⟨i, Nat.lt_of_lt_of_le hiT hTd⟩ : Fin d) = k := Fin.ext hki
      rw [ite_eq_left hki, ite_eq_left hkeq.symm, hkeq, mul_one]
    · have hne : k ≠ ⟨i, Nat.lt_of_lt_of_le hiT hTd⟩ := fun h ↦ hki (congrArg Fin.val h).symm
      rw [ite_eq_right hki, ite_eq_right hne, mul_zero]
  have hofSum : ∀ s : Finset ℕ, ∀ g : ℕ → EuclideanSpace ℝ (Fin d),
      (∑ i ∈ s, g i).ofLp k = ∑ i ∈ s, (g i).ofLp k := fun s g ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hofSum, Finset.sum_congr rfl hterm]
  by_cases hk : k.val < T
  · rw [Finset.sum_eq_single k.val]
    · simp
    · intro i _ hik; simp [hik]
    · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
  · have hzero : ∀ i ∈ Finset.range T, (if i = k.val then w.ofLp k else 0) = 0 := fun i hi ↦ by
      have hiT : i < T := Finset.mem_range.mp hi
      have hne : i ≠ k.val := by omega
      simp [hne]
    rw [Finset.sum_eq_zero hzero, hw k (Nat.le_of_not_lt hk)]

/-- Safe prefix-truncated objective gradient at scale `(lam, H0)` using chain index bound `m`. -/
def safeGradFromM {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (T : ℕ) (hTd : T ≤ d)
    (lam H0 : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if T = 0 then 0 else
    let R := chainBallRadius T
    let g := liftChainVec U T hTd (safeChainCoeff (yHatCoord U T hTd lam x) m) m
    (H0 * lam) • (ballMapDeriv R (lam⁻¹ • x) g + ((1 : ℝ) / 100) • ballMap R (lam⁻¹ • x))

theorem safeGradFromM_def {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (T : ℕ)
    (hTd : T ≤ d) (lam H0 : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    safeGradFromM U T hTd lam H0 m x =
      if T = 0 then 0 else
        let R := chainBallRadius T
        let g := liftChainVec U T hTd (safeChainCoeff (yHatCoord U T hTd lam x) m) m
        (H0 * lam) • (ballMapDeriv R (lam⁻¹ • x) g + ((1 : ℝ) / 100) • ballMap R (lam⁻¹ • x)) := by
  unfold safeGradFromM; rfl

theorem safeGradFromM_mul_stabilizerEmb {d T mLim m : ℕ} (hTd : T ≤ d)
    (hlim : mLim ≤ m) (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (h : Matrix.specialOrthogonalGroup (Fin (d - m)) ℝ)
    (lam H0 : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    safeGradFromM (U * Matrix.SpecialOrthogonalGroup.stabilizerEmb (Nat.sub_le d m) h)
        T hTd lam H0 mLim x =
      safeGradFromM U T hTd lam H0 mLim x := by
  rw [safeGradFromM_def, safeGradFromM_def]
  split_ifs with hT
  · rfl
  · have hcoeff : safeChainCoeff
        (yHatCoord (U * Matrix.SpecialOrthogonalGroup.stabilizerEmb (Nat.sub_le d m) h)
          T hTd lam x) mLim =
        safeChainCoeff (yHatCoord U T hTd lam x) mLim := by
      ext i
      exact safeChainCoeff_congr_lt fun j hj ↦
        yHatCoord_mul_stabilizerEmb hTd U h lam x (lt_of_lt_of_le hj hlim)
    rw [hcoeff, liftChainVec_mul_stabilizerEmb hTd hlim]

private lemma safeChainCoeff_T_eq_zeroChainBaseGradCoord {d T : ℕ} (hTd : T ≤ d) (hT : 0 < T)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {i : ℕ} (hi : i < T) :
    safeChainCoeff (yHatCoord U T hTd lam x) T i =
      zeroChainBaseGradCoord T
        (revEquiv d (ballMap (chainBallRadius T)
          (lam⁻¹ • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x)))
        ⟨i, Nat.lt_of_lt_of_le hi hTd⟩ := by
  rw [safeChainCoeff_def, zeroChainBaseGradCoord_def, ite_eq_left hi, dite_eq_left ⟨hT, hTd⟩]
  congr 1
  simp only [yHatCoord_eq_ofLp hTd U lam x (show 0 < T from hT),
    yHatCoord_eq_ofLp hTd U lam x hi]
  congr 1
  · congr 1
    by_cases h1 : 1 ≤ i
    · have him : i - 1 < T := by omega
      have h1' : 1 ≤ i ∧ i < T := ⟨h1, hi⟩
      rw [ite_eq_left h1, dite_eq_left h1', yHatCoord_eq_ofLp hTd U lam x him]
    · have hnot : ¬(1 ≤ i ∧ i < T) := fun h ↦ h1 h.1
      rw [ite_eq_right h1, dite_eq_right hnot]
  · by_cases h2 : i + 1 < T
    · have h2' : i < T - 1 := by omega
      rw [ite_eq_left h2, dite_eq_left h2', yHatCoord_eq_ofLp hTd U lam x h2]
    · have hnot : ¬(i < T - 1) := by omega
      rw [ite_eq_right h2, dite_eq_right hnot]

theorem safeGradFromM_T_eq_gradient {d T : ℕ} (hTd : T ≤ d)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) {lam : ℝ} (hlam : lam ≠ 0) (H0 : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    safeGradFromM U T hTd lam H0 T x = gradient (smoothHardObjective U T lam H0) x := by
  rw [gradient_smoothHardObjective_eq U T hlam H0 x]
  by_cases hT : T = 0
  · subst hT
    simp [safeGradFromM_def, gradient_penalizedCore_eq, penalizedCoreGrad_def]
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
    let L := Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
    let R := chainBallRadius T
    let y := lam⁻¹ • L.symm x
    let z := revEquiv d (ballMap R y)
    have hgrad_p : gradient (penalizedCore T) y =
        ballMapDeriv R y (revEquiv d (zeroChainBaseGrad T z)) +
          ((1 : ℝ) / 100) • ballMap R y := by
      rw [gradient_penalizedCore_eq, penalizedCoreGrad_def, ite_eq_right hT]
      dsimp only
      rw [gradient_zeroChainBase_eq]
    have hlhs : safeGradFromM U T hTd lam H0 T x =
        (H0 * lam) • (ballMapDeriv R (lam⁻¹ • x)
          (liftChainVec U T hTd (safeChainCoeff (yHatCoord U T hTd lam x) T) T) +
            ((1 : ℝ) / 100) • ballMap R (lam⁻¹ • x)) := by
      rw [safeGradFromM_def, ite_eq_right hT]
    have hcoeff : liftChainVec U T hTd (safeChainCoeff (yHatCoord U T hTd lam x) T) T =
        L (revEquiv d (zeroChainBaseGrad T z)) := by
      have hsub : liftChainVec U T hTd (safeChainCoeff (yHatCoord U T hTd lam x) T) T =
          liftChainVec U T hTd (fun i ↦
            if hi : i < T then (zeroChainBaseGrad T z).ofLp ⟨i, Nat.lt_of_lt_of_le hi hTd⟩
            else 0) T := by
        rw [liftChainVec_def, liftChainVec_def, min_self]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiT : i < T := Finset.mem_range.mp hi
        dsimp only [z, R, y, L]
        simp only [hiT, ↓reduceDIte, zeroChainBaseGrad_apply,
          safeChainCoeff_T_eq_zeroChainBaseGradCoord hTd hTpos U lam x hiT]
      rw [hsub]
      refine liftChainVec_eq_toLinearIsometryEquiv_revEquiv hTd U (zeroChainBaseGrad T z)
        fun k hk ↦ ?_
      rw [zeroChainBaseGrad_apply]
      have h0 : k.val ≠ 0 := by omega
      have h1 : ¬(1 ≤ k.val ∧ k.val < T) := by omega
      have h2 : ¬(k.val < T - 1) := by omega
      rw [zeroChainBaseGradCoord_def, dite_eq_left ⟨hTpos, hTd⟩,
        ite_eq_right h0, dite_eq_right h1, dite_eq_right h2]
      ring
    rw [hlhs, hgrad_p, map_add, map_smul, toLinearIsometryEquiv_ballMap,
      toLinearIsometryEquiv_ballMapDeriv, hcoeff]

private lemma psiChain_eq_zero_of_abs_le_half {u : ℝ} (hu : |u| ≤ 1 / 2) :
    psiChain (-u) = 0 ∧ psiChain u = 0 := by
  rw [abs_le] at hu
  exact ⟨psiChain_of_le_half (by linarith), psiChain_of_le_half (by linarith)⟩

private lemma deriv_psiChain_eq_zero_of_abs_le_half {u : ℝ} (hu : |u| ≤ 1 / 2) :
    deriv psiChain (-u) = 0 ∧ deriv psiChain u = 0 := by
  rw [abs_le] at hu
  exact ⟨deriv_psiChain_of_le_half (by linarith), deriv_psiChain_of_le_half (by linarith)⟩

theorem safeGradFromM_succ_eq_gradient {d T mBound : ℕ} (hTd : T ≤ d) (hm : mBound < T)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) {lam : ℝ} (hlam : lam ≠ 0) (H0 : ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hgood : ∀ j : ℕ, mBound ≤ j → j < T → |yHatCoord U T hTd lam x j| ≤ 1 / 2) :
    safeGradFromM U T hTd lam H0 (mBound + 1) x = gradient (smoothHardObjective U T lam H0) x := by
  rw [← safeGradFromM_T_eq_gradient hTd U hlam H0 x]
  have hTpos : 0 < T := lt_of_le_of_lt (Nat.zero_le mBound) hm
  have hTne : T ≠ 0 := hTpos.ne'
  rw [safeGradFromM_def, safeGradFromM_def, ite_eq_right hTne, ite_eq_right hTne]
  have hlift : liftChainVec U T hTd (safeChainCoeff (yHatCoord U T hTd lam x) (mBound + 1))
        (mBound + 1) =
      liftChainVec U T hTd (safeChainCoeff (yHatCoord U T hTd lam x) T) T := by
    rw [liftChainVec_eq_T_of_zero hTd U _ hm fun i hi _ ↦ by
      rw [safeChainCoeff_def, ite_eq_right (not_lt.mpr hi)]]
    rw [liftChainVec_def, liftChainVec_def, min_self]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiT : i < T := Finset.mem_range.mp hi
    simp only [hiT, ↓reduceDIte]
    congr 1
    rw [safeChainCoeff_def, safeChainCoeff_def, ite_eq_left hiT]
    rcases lt_trichotomy i mBound with hlt | heq | hgt
    · have h1 : i < mBound + 1 := by omega
      have h2a : i + 1 < mBound + 1 := by omega
      have h2b : i + 1 < T := by omega
      rw [ite_eq_left h1, ite_eq_left h2a, ite_eq_left h2b]
    · subst heq
      have h1 : i < i + 1 := Nat.lt_succ_self i
      have h2a : ¬(i + 1 < i + 1) := lt_irrefl _
      have hd0 := deriv_psiChain_eq_zero_of_abs_le_half (hgood i le_rfl hm)
      rw [ite_eq_left h1, ite_eq_right h2a, add_zero]
      by_cases h2b : i + 1 < T
      · rw [ite_eq_left h2b, hd0.1, hd0.2]; ring
      · rw [ite_eq_right h2b, add_zero]
    · have h1 : ¬(i < mBound + 1) := by omega
      have hi0 : i ≠ 0 := by omega
      have h1i : 1 ≤ i := by omega
      have hp := psiChain_eq_zero_of_abs_le_half (hgood (i - 1) (by omega) (by omega))
      have hd := deriv_psiChain_eq_zero_of_abs_le_half (hgood i hgt.le hiT)
      rw [ite_eq_right h1, ite_eq_right hi0, ite_eq_left h1i, hp.1, hp.2]
      by_cases h2b : i + 1 < T
      · rw [ite_eq_left h2b, hd.1, hd.2]; ring
      · rw [ite_eq_right h2b]; ring
  dsimp only
  rw [hlift]

/-- Safe estimator `safeGrad` evaluating `safeGradFromM` at `activeChainIdx`. -/
def safeGrad {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (T : ℕ) (hTd : T ≤ d)
    (lam H0 : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  safeGradFromM U T hTd lam H0 (activeChainIdx U T hTd lam x) x

theorem safeGrad_def {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (T : ℕ) (hTd : T ≤ d)
    (lam H0 : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    safeGrad U T hTd lam H0 x =
      safeGradFromM U T hTd lam H0 (activeChainIdx U T hTd lam x) x := by
  unfold safeGrad; rfl

private lemma abs_disjoint_mul_pair_le {a₁ a₂ b₁ b₂ A B : ℝ}
    (hdisj : a₁ = 0 ∨ a₂ = 0) (ha₁ : |a₁| ≤ A) (ha₂ : |a₂| ≤ A)
    (hb₁ : |b₁| ≤ B) (hb₂ : |b₂| ≤ B) (hA : 0 ≤ A) :
    |a₁ * b₁ + a₂ * b₂| ≤ A * B := by
  rcases hdisj with rfl | rfl
  · simp only [zero_mul, zero_add, abs_mul]; exact mul_le_mul ha₂ hb₂ (abs_nonneg _) hA
  · simp only [zero_mul, add_zero, abs_mul]; exact mul_le_mul ha₁ hb₁ (abs_nonneg _) hA

private lemma psiChain_neg_or_self_eq_zero_loc (u : ℝ) :
    psiChain (-u) = 0 ∨ psiChain u = 0 := by
  by_cases hu : u ≤ 2⁻¹
  · exact Or.inr (psiChain_of_le_half hu)
  · exact Or.inl (psiChain_of_le_half (by linarith))

private lemma deriv_psiChain_neg_or_self_eq_zero_loc (u : ℝ) :
    deriv psiChain (-u) = 0 ∨ deriv psiChain u = 0 := by
  by_cases hu : u ≤ 2⁻¹
  · exact Or.inr (deriv_psiChain_of_le_half hu)
  · exact Or.inl (deriv_psiChain_of_le_half (by linarith))

private lemma abs_safeChainCoeff_sub_le {yHat : ℕ → ℝ} {T m : ℕ} (hm : m ≤ T)
    (hgood : ∀ j : ℕ, m ≤ j → j < T → |yHat j| ≤ 1 / 2) {i : ℕ} (hi : i < T) :
    |safeChainCoeff yHat T i - safeChainCoeff yHat m i| ≤
      (if 1 ≤ m ∧ i = m - 1 then (4 : ℝ) else 0) + (if i = m then 1 else 0) := by
  by_cases hmT : m = T
  · subst hmT
    simp only [sub_self, abs_zero]
    positivity
  · have hm_lt : m < T := lt_of_le_of_ne hm hmT
    rcases lt_trichotomy i m with him | heq | him
    · by_cases hi_last : i + 1 = m
      · have hp : 1 ≤ m ∧ i = m - 1 := ⟨by omega, by omega⟩
        have hltT : i + 1 < T := by omega
        have hn1 : ¬(i + 1 < m) := by omega
        rw [ite_eq_left hp, ite_eq_right him.ne, add_zero, safeChainCoeff_def, safeChainCoeff_def,
          ite_eq_left hi, ite_eq_left him, ite_eq_left hltT, ite_eq_right hn1]
        set A : ℝ := if i = 0 then deriv phiChain (yHat 0) else 0
        set B : ℝ := if 1 ≤ i then
          psiChain (-yHat (i - 1)) * deriv phiChain (-yHat i) +
            psiChain (yHat (i - 1)) * deriv phiChain (yHat i) else 0
        set C : ℝ :=
          deriv psiChain (-yHat i) * phiChain (-yHat (i + 1)) +
            deriv psiChain (yHat i) * phiChain (yHat (i + 1))
        have heq : -(A + B + C) - -(A + B + 0) = -C := by ring
        rw [heq, abs_neg]
        exact (abs_disjoint_mul_pair_le (A := 4) (B := 1)
          (deriv_psiChain_neg_or_self_eq_zero_loc (yHat i))
          (by rw [abs_of_nonneg (deriv_psiChain_nonneg _)]
              exact (deriv_psiChain_le _).trans (by norm_num))
          (by rw [abs_of_nonneg (deriv_psiChain_nonneg _)]
              exact (deriv_psiChain_le _).trans (by norm_num))
          (by rw [abs_of_nonneg (phiChain_nonneg _)]; exact phiChain_le_one _)
          (by rw [abs_of_nonneg (phiChain_nonneg _)]; exact phiChain_le_one _)
          (by norm_num)).trans (by norm_num)
      · have hltm : i + 1 < m := by omega
        have hltT : i + 1 < T := lt_trans hltm hm_lt
        rw [safeChainCoeff_def, safeChainCoeff_def, ite_eq_left hi, ite_eq_left him,
          ite_eq_left hltT, ite_eq_left hltm, sub_self, abs_zero]
        positivity
    · subst heq
      have hnot : ¬(1 ≤ i ∧ i = i - 1) := by omega
      rw [ite_eq_right hnot, ite_eq_left rfl, zero_add, safeChainCoeff_def, safeChainCoeff_def,
        ite_eq_left hi, ite_eq_right (lt_irrefl i), sub_zero]
      have hd := deriv_psiChain_eq_zero_of_abs_le_half (hgood i le_rfl hi)
      rw [abs_neg]
      have h3 : (if i + 1 < T then
          deriv psiChain (-yHat i) * phiChain (-yHat (i + 1)) +
            deriv psiChain (yHat i) * phiChain (yHat (i + 1)) else 0) = 0 := by
        split_ifs <;> simp [hd.1, hd.2]
      rw [h3, add_zero]
      by_cases hi0 : i = 0
      · subst hi0
        rw [ite_eq_left rfl, ite_eq_right (by omega : ¬(1 ≤ 0)), add_zero,
          abs_of_nonneg (deriv_phiChain_nonneg _)]
        exact (deriv_phiChain_le _).trans (by norm_num)
      · have h1i : 1 ≤ i := Nat.pos_of_ne_zero hi0
        rw [ite_eq_right hi0, ite_eq_left h1i, zero_add]
        exact (abs_disjoint_mul_pair_le (A := 1) (B := 1)
          (psiChain_neg_or_self_eq_zero_loc (yHat (i - 1)))
          (by rw [abs_of_nonneg (psiChain_nonneg _)]; exact psiChain_le_one _)
          (by rw [abs_of_nonneg (psiChain_nonneg _)]; exact psiChain_le_one _)
          (by rw [abs_of_nonneg (deriv_phiChain_nonneg _)]
              exact (deriv_phiChain_le _).trans (by norm_num))
          (by rw [abs_of_nonneg (deriv_phiChain_nonneg _)]
              exact (deriv_phiChain_le _).trans (by norm_num))
          zero_le_one).trans (by norm_num)
    · have hi0 : i ≠ 0 := by omega
      have h1i : 1 ≤ i := by omega
      have hp := psiChain_eq_zero_of_abs_le_half (hgood (i - 1) (by omega) (by omega))
      have hd := deriv_psiChain_eq_zero_of_abs_le_half (hgood i him.le hi)
      have h3 : (if i + 1 < T then
          deriv psiChain (-yHat i) * phiChain (-yHat (i + 1)) +
            deriv psiChain (yHat i) * phiChain (yHat (i + 1)) else 0) = 0 := by
        split_ifs <;> simp [hd.1, hd.2]
      rw [safeChainCoeff_def, safeChainCoeff_def, ite_eq_left hi, ite_eq_right (not_lt_of_gt him),
        sub_zero, ite_eq_right hi0, ite_eq_left h1i, h3]
      simp only [hp.1, hp.2, zero_mul, add_zero, neg_zero, abs_zero]
      positivity

theorem norm_gradient_smoothHardObjective_sub_safeGrad_le {d T : ℕ} (hTd : T ≤ d)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) {lam H0 : ℝ} (hlam : 0 < lam) (hH0 : 0 ≤ H0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (smoothHardObjective U T lam H0) x - safeGrad U T hTd lam H0 x‖ ≤
      5 * H0 * lam := by
  by_cases hT : T = 0
  · subst hT
    rw [safeGrad_def, ← safeGradFromM_T_eq_gradient hTd U hlam.ne' H0 x,
      safeGradFromM_def, safeGradFromM_def]
    simp only [↓reduceIte, sub_self, norm_zero]
    positivity
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
    have hR : 0 < chainBallRadius T := chainBallRadius_pos hTpos
    let m : ℕ := activeChainIdx U T hTd lam x
    have hm : m ≤ T := activeChainIdx_le hTd U lam x
    have hgood : ∀ j : ℕ, m ≤ j → j < T → |yHatCoord U T hTd lam x j| ≤ 1 / 2 :=
      fun j hj1 hj2 ↦ abs_yHatCoord_le_of_activeChainIdx_le hTd U lam x hj1 hj2
    rw [safeGrad_def, ← safeGradFromM_T_eq_gradient hTd U hlam.ne' H0 x,
      safeGradFromM_def, safeGradFromM_def, ite_eq_right hT, ite_eq_right hT]
    dsimp only
    change ‖(H0 * lam) •
          (ballMapDeriv (chainBallRadius T) (lam⁻¹ • x)
              (liftChainVec U T hTd (safeChainCoeff (yHatCoord U T hTd lam x) T) T) +
            ((1 : ℝ) / 100) • ballMap (chainBallRadius T) (lam⁻¹ • x)) -
        (H0 * lam) •
          (ballMapDeriv (chainBallRadius T) (lam⁻¹ • x)
              (liftChainVec U T hTd (safeChainCoeff (yHatCoord U T hTd lam x) m) m) +
            ((1 : ℝ) / 100) • ballMap (chainBallRadius T) (lam⁻¹ • x))‖ ≤ 5 * H0 * lam
    have hlift_m :
        liftChainVec U T hTd (safeChainCoeff (yHatCoord U T hTd lam x) m) m =
          liftChainVec U T hTd (safeChainCoeff (yHatCoord U T hTd lam x) m) T :=
      liftChainVec_eq_T_of_zero hTd U _ hm fun i him _ ↦ by
        rw [safeChainCoeff_def, ite_eq_right (not_lt.mpr him)]
    rw [hlift_m, ← smul_sub, add_sub_add_right_eq_sub, ← map_sub]
    have hdiff_vec :
        liftChainVec U T hTd (safeChainCoeff (yHatCoord U T hTd lam x) T) T -
          liftChainVec U T hTd (safeChainCoeff (yHatCoord U T hTd lam x) m) T =
        liftChainVec U T hTd (fun i ↦
          safeChainCoeff (yHatCoord U T hTd lam x) T i -
            safeChainCoeff (yHatCoord U T hTd lam x) m i) T := by
      rw [liftChainVec_def, liftChainVec_def, liftChainVec_def, min_self, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiT : i < T := Finset.mem_range.mp hi
      simp only [hiT, ↓reduceDIte, sub_smul]
    rw [hdiff_vec, norm_smul, Real.norm_of_nonneg (mul_nonneg hH0 hlam.le)]
    have hvec_norm :
        ‖liftChainVec U T hTd (fun i ↦
          safeChainCoeff (yHatCoord U T hTd lam x) T i -
            safeChainCoeff (yHatCoord U T hTd lam x) m i) T‖ ≤ 5 := by
      rw [liftChainVec_def, min_self]
      calc ‖∑ i ∈ Finset.range T,
              if hi : i < T then
                (safeChainCoeff (yHatCoord U T hTd lam x) T i -
                  safeChainCoeff (yHatCoord U T hTd lam x) m i) • revBasisVec hTd U hi
              else 0‖
          ≤ ∑ i ∈ Finset.range T,
              ‖if hi : i < T then
                (safeChainCoeff (yHatCoord U T hTd lam x) T i -
                  safeChainCoeff (yHatCoord U T hTd lam x) m i) • revBasisVec hTd U hi
              else 0‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.range T,
              |safeChainCoeff (yHatCoord U T hTd lam x) T i -
                safeChainCoeff (yHatCoord U T hTd lam x) m i| := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hiT : i < T := Finset.mem_range.mp hi
            rw [dite_eq_left hiT, norm_smul, Real.norm_eq_abs, norm_revBasisVec hTd U hiT, mul_one]
        _ ≤ ∑ i ∈ Finset.range T,
              ((if 1 ≤ m ∧ i = m - 1 then (4 : ℝ) else 0) + (if i = m then 1 else 0)) :=
            Finset.sum_le_sum fun i hi ↦
              abs_safeChainCoeff_sub_le hm hgood (Finset.mem_range.mp hi)
        _ ≤ 4 + 1 := by
            rw [Finset.sum_add_distrib]
            have hsum1 : ∑ i ∈ Finset.range T,
                (if 1 ≤ m ∧ i = m - 1 then (4 : ℝ) else 0) ≤ 4 := by
              by_cases h1m : 1 ≤ m ∧ m - 1 ∈ Finset.range T
              · calc ∑ i ∈ Finset.range T, (if 1 ≤ m ∧ i = m - 1 then (4 : ℝ) else 0)
                    ≤ ∑ i ∈ Finset.range T, (if i = m - 1 then (4 : ℝ) else 0) :=
                      Finset.sum_le_sum fun i _ ↦ by
                        split_ifs with ha hb <;> first | exact absurd ha.2 hb | norm_num
                  _ = 4 := by rw [Finset.sum_ite_eq' _ _ (fun _ ↦ (4 : ℝ)), ite_eq_left h1m.2]
              · calc ∑ i ∈ Finset.range T, (if 1 ≤ m ∧ i = m - 1 then (4 : ℝ) else 0)
                    = 0 := Finset.sum_eq_zero fun i hi ↦ by
                        split_ifs with hp
                        · exact absurd ⟨hp.1, hp.2 ▸ hi⟩ h1m
                        · rfl
                  _ ≤ 4 := by norm_num
            have hsum2 : ∑ i ∈ Finset.range T, (if i = m then (1 : ℝ) else 0) ≤ 1 := by
              rw [Finset.sum_ite_eq' _ _ (fun _ ↦ (1 : ℝ))]
              split_ifs <;> norm_num
            exact add_le_add hsum1 hsum2
        _ = 5 := by norm_num
    have hop : ‖ballMapDeriv (chainBallRadius T) (lam⁻¹ • x)
        (liftChainVec U T hTd (fun i ↦
          safeChainCoeff (yHatCoord U T hTd lam x) T i -
            safeChainCoeff (yHatCoord U T hTd lam x) m i) T)‖ ≤ 5 :=
      (ContinuousLinearMap.le_opNorm
        (ballMapDeriv (chainBallRadius T) (lam⁻¹ • x)) _).trans
        ((mul_le_mul (norm_ballMapDeriv_le hR (lam⁻¹ • x)) hvec_norm
          (norm_nonneg _) zero_le_one).trans (by norm_num))
    calc H0 * lam * ‖ballMapDeriv (chainBallRadius T) (lam⁻¹ • x) _‖
        ≤ H0 * lam * 5 := mul_le_mul_of_nonneg_left hop (mul_nonneg hH0 hlam.le)
      _ = 5 * H0 * lam := by ring

/-- Bernoulli stochastic gradient oracle for `smoothHardObjective U T lam H0`: returns
`safeGrad` when `b = false`, and `safeGrad + p⁻¹ • (∇F_U - safeGrad)` when `b = true`. -/
def penalizedGradEst {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (T : ℕ) (hTd : T ≤ d)
    (lam H0 p : ℝ) (x : EuclideanSpace ℝ (Fin d)) (b : Bool) : EuclideanSpace ℝ (Fin d) :=
  let gs := safeGrad U T hTd lam H0 x
  if b then gs + p⁻¹ • (gradient (smoothHardObjective U T lam H0) x - gs) else gs

theorem penalizedGradEst_def {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (T : ℕ)
    (hTd : T ≤ d) (lam H0 p : ℝ) (x : EuclideanSpace ℝ (Fin d)) (b : Bool) :
    penalizedGradEst U T hTd lam H0 p x b =
      let gs := safeGrad U T hTd lam H0 x
      if b then gs + p⁻¹ • (gradient (smoothHardObjective U T lam H0) x - gs) else gs := by
  unfold penalizedGradEst; rfl

/-- Decoupled `mBound`-truncated stochastic gradient oracle, depending only on chain coordinates
`i < mBound + (if b then 1 else 0)`. -/
def penalizedGradEstTrunc {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (T : ℕ)
    (hTd : T ≤ d) (lam H0 p : ℝ) (mBound : ℕ) (x : EuclideanSpace ℝ (Fin d)) (b : Bool) :
    EuclideanSpace ℝ (Fin d) :=
  let gs := safeGradFromM U T hTd lam H0 (truncChainIdx U T hTd lam mBound x) x
  if b then gs + p⁻¹ • (safeGradFromM U T hTd lam H0 (mBound + 1) x - gs) else gs

theorem penalizedGradEstTrunc_def {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (T : ℕ)
    (hTd : T ≤ d) (lam H0 p : ℝ) (mBound : ℕ) (x : EuclideanSpace ℝ (Fin d)) (b : Bool) :
    penalizedGradEstTrunc U T hTd lam H0 p mBound x b =
      let gs := safeGradFromM U T hTd lam H0 (truncChainIdx U T hTd lam mBound x) x
      if b then gs + p⁻¹ • (safeGradFromM U T hTd lam H0 (mBound + 1) x - gs) else gs := by
  unfold penalizedGradEstTrunc; rfl

theorem penalizedGradEstTrunc_eq {d T mBound : ℕ} (hTd : T ≤ d) (hm : mBound < T)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) {lam : ℝ} (hlam : lam ≠ 0) (H0 p : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (b : Bool)
    (hgood : ∀ j : ℕ, mBound ≤ j → j < T → |yHatCoord U T hTd lam x j| ≤ 1 / 2) :
    penalizedGradEstTrunc U T hTd lam H0 p mBound x b =
      penalizedGradEst U T hTd lam H0 p x b := by
  rw [penalizedGradEstTrunc_def, penalizedGradEst_def, safeGrad_def,
    activeChainIdx_eq_truncChainIdx hTd hm.le U lam x hgood]
  cases b
  · simp
  · simp [safeGradFromM_succ_eq_gradient hTd hm U hlam H0 x hgood]

theorem penalizedGradEstTrunc_mul_stabilizerEmb {d T mBound m : ℕ} (hTd : T ≤ d)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (h : Matrix.specialOrthogonalGroup (Fin (d - m)) ℝ)
    (lam H0 p : ℝ) (x : EuclideanSpace ℝ (Fin d)) (b : Bool)
    (hbm : mBound + (if b then 1 else 0) ≤ m) :
    penalizedGradEstTrunc
        (U * Matrix.SpecialOrthogonalGroup.stabilizerEmb (Nat.sub_le d m) h)
        T hTd lam H0 p mBound x b =
      penalizedGradEstTrunc U T hTd lam H0 p mBound x b := by
  have hbm₀ : mBound ≤ m := by cases b <;> omega
  have htr :
      truncChainIdx (U * Matrix.SpecialOrthogonalGroup.stabilizerEmb (Nat.sub_le d m) h)
          T hTd lam mBound x =
        truncChainIdx U T hTd lam mBound x :=
    truncChainIdx_mul_stabilizerEmb hTd hbm₀ U h lam x
  have hgs :
      safeGradFromM (U * Matrix.SpecialOrthogonalGroup.stabilizerEmb (Nat.sub_le d m) h)
          T hTd lam H0 (truncChainIdx U T hTd lam mBound x) x =
        safeGradFromM U T hTd lam H0 (truncChainIdx U T hTd lam mBound x) x :=
    safeGradFromM_mul_stabilizerEmb hTd
      ((truncChainIdx_le hTd U lam mBound x).trans hbm₀) U h lam H0 x
  rw [penalizedGradEstTrunc_def, penalizedGradEstTrunc_def, htr, hgs]
  cases b
  · simp
  · have hbm₁ : mBound + 1 ≤ m := by simpa using hbm
    have hex :
        safeGradFromM (U * Matrix.SpecialOrthogonalGroup.stabilizerEmb (Nat.sub_le d m) h)
            T hTd lam H0 (mBound + 1) x =
          safeGradFromM U T hTd lam H0 (mBound + 1) x :=
      safeGradFromM_mul_stabilizerEmb hTd hbm₁ U h lam H0 x
    simp [hex]

private lemma continuous_deriv_phiChain : Continuous (deriv phiChain) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_deriv_phiChain u).continuousAt

private lemma continuous_deriv_psiChain : Continuous (deriv psiChain) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_deriv_psiChain u).continuousAt

private lemma continuous_safeChainCoeff_prod {d T : ℕ} (hTd : T ≤ d) (lam : ℝ) (m i : ℕ) :
    Continuous (fun p : Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      safeChainCoeff (yHatCoord p.1 T hTd lam p.2) m i) := by
  by_cases him : i < m
  · have hfun :
        (fun p : Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
          safeChainCoeff (yHatCoord p.1 T hTd lam p.2) m i) =
        fun p ↦
          -((if i = 0 then deriv phiChain (yHatCoord p.1 T hTd lam p.2 0) else 0) +
            (if 1 ≤ i then
              psiChain (-yHatCoord p.1 T hTd lam p.2 (i - 1)) *
                  deriv phiChain (-yHatCoord p.1 T hTd lam p.2 i) +
                psiChain (yHatCoord p.1 T hTd lam p.2 (i - 1)) *
                  deriv phiChain (yHatCoord p.1 T hTd lam p.2 i)
            else 0) +
            (if i + 1 < m then
              deriv psiChain (-yHatCoord p.1 T hTd lam p.2 i) *
                  phiChain (-yHatCoord p.1 T hTd lam p.2 (i + 1)) +
                deriv psiChain (yHatCoord p.1 T hTd lam p.2 i) *
                  phiChain (yHatCoord p.1 T hTd lam p.2 (i + 1))
            else 0)) := by
      funext p; rw [safeChainCoeff_def, ite_eq_left him]
    rw [hfun]
    have hc : ∀ j : ℕ, Continuous (fun p :
        Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
        yHatCoord p.1 T hTd lam p.2 j) := continuous_yHatCoord_prod hTd lam
    refine Continuous.neg (Continuous.add (Continuous.add ?_ ?_) ?_)
    · by_cases hi0 : i = 0
      · simp only [hi0, ↓reduceIte]; exact continuous_deriv_phiChain.comp (hc 0)
      · simp only [hi0, ↓reduceIte]; exact continuous_const
    · by_cases h1i : 1 ≤ i
      · simp only [h1i, ↓reduceIte]
        exact ((contDiff_psiChain.continuous.comp (hc (i - 1)).neg).mul
            (continuous_deriv_phiChain.comp (hc i).neg)).add
          ((contDiff_psiChain.continuous.comp (hc (i - 1))).mul
            (continuous_deriv_phiChain.comp (hc i)))
      · simp only [h1i, ↓reduceIte]; exact continuous_const
    · by_cases h2 : i + 1 < m
      · simp only [h2, ↓reduceIte]
        exact ((continuous_deriv_psiChain.comp (hc i).neg).mul
            (contDiff_phiChain.continuous.comp (hc (i + 1)).neg)).add
          ((continuous_deriv_psiChain.comp (hc i)).mul
            (contDiff_phiChain.continuous.comp (hc (i + 1))))
      · simp only [h2, ↓reduceIte]; exact continuous_const
  · have hfun :
        (fun p : Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
          safeChainCoeff (yHatCoord p.1 T hTd lam p.2) m i) = fun _ ↦ 0 := by
      funext p; rw [safeChainCoeff_def, ite_eq_right him]
    rw [hfun]; exact continuous_const

private lemma continuous_finset_sum_loc {α β M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset β) {f : β → α → M} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a ↦ ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert b s hb ih =>
      have hsub : ∀ c ∈ s, Continuous (f c) := fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
      have heq : (fun a ↦ ∑ c ∈ insert b s, f c a) = fun a ↦ f b a + ∑ c ∈ s, f c a :=
        funext fun a ↦ Finset.sum_insert hb
      rw [heq]
      exact (hf b (Finset.mem_insert_self b s)).add (ih hsub)

theorem continuous_safeGradFromM_prod {d T : ℕ} (hTd : T ≤ d) (lam H0 : ℝ) (m : ℕ) :
    Continuous (fun p : Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      safeGradFromM p.1 T hTd lam H0 m p.2) := by
  by_cases hT : T = 0
  · subst hT
    have hfun : (fun p : Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
        safeGradFromM p.1 0 hTd lam H0 m p.2) = fun _ ↦ 0 := by
      funext p; simp [safeGradFromM_def]
    rw [hfun]; exact continuous_const
  · have hfun : (fun p : Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
        safeGradFromM p.1 T hTd lam H0 m p.2) =
        fun p ↦ (H0 * lam) •
          (ballMapDeriv (chainBallRadius T) (lam⁻¹ • p.2)
              (liftChainVec p.1 T hTd (safeChainCoeff (yHatCoord p.1 T hTd lam p.2) m) m) +
            ((1 : ℝ) / 100) • ballMap (chainBallRadius T) (lam⁻¹ • p.2)) := by
      funext p; rw [safeGradFromM_def, ite_eq_right hT]
    rw [hfun]
    have hlift : Continuous (fun p :
        Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
        liftChainVec p.1 T hTd (safeChainCoeff (yHatCoord p.1 T hTd lam p.2) m) m) := by
      simp_rw [liftChainVec_def]
      refine continuous_finset_sum_loc _ fun i _ ↦ ?_
      by_cases hi : i < T
      · simp only [hi, ↓reduceDIte]
        exact (continuous_safeChainCoeff_prod hTd lam m i).smul
          ((continuous_revBasisVec hTd hi).comp continuous_fst)
      · simp only [hi, ↓reduceDIte]; exact continuous_const
    have hscaled : Continuous (fun p :
        Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
        lam⁻¹ • p.2) :=
      (continuous_const : Continuous fun _ :
        Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦ lam⁻¹).smul
        continuous_snd
    have hsc : Continuous (fun p :
        Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
        ballScale (chainBallRadius T) (lam⁻¹ • p.2)) :=
      (continuous_ballScale (chainBallRadius T)).comp hscaled
    have hTpos : 0 < T := Nat.pos_of_ne_zero hT
    have hRne : chainBallRadius T ≠ 0 := (chainBallRadius_pos hTpos).ne'
    have hbd : Continuous (fun p :
        Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
        ballMapDeriv (chainBallRadius T) (lam⁻¹ • p.2)
          (liftChainVec p.1 T hTd (safeChainCoeff (yHatCoord p.1 T hTd lam p.2) m) m)) := by
      simp_rw [ballMapDeriv_apply]
      refine Continuous.sub ?_ ?_
      · exact (hsc.inv₀ fun p ↦ (ballScale_pos _ _).ne').smul hlift
      · have hden : Continuous (fun p :
            Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
            ((chainBallRadius T ^ 2 * ballScale (chainBallRadius T) (lam⁻¹ • p.2) ^ 3)⁻¹ *
              ⟪lam⁻¹ • p.2,
                liftChainVec p.1 T hTd (safeChainCoeff (yHatCoord p.1 T hTd lam p.2) m) m⟫_ℝ)) :=
          (((continuous_const : Continuous fun _ :
            Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
            chainBallRadius T ^ 2).mul (hsc.pow 3)).inv₀ fun p ↦ by
            have hRpos := chainBallRadius_pos hTpos
            have hscpos := ballScale_pos (chainBallRadius T) (lam⁻¹ • p.2)
            exact mul_ne_zero (pow_ne_zero 2 hRpos.ne') (pow_ne_zero 3 hscpos.ne')).mul
              (hscaled.inner hlift)
        exact hden.smul hscaled
    exact (continuous_const : Continuous fun _ :
      Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦ H0 * lam).smul
      (hbd.add ((continuous_const : Continuous fun _ :
        Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) / 100).smul
        ((continuous_ballMap (chainBallRadius T)).comp hscaled)))

theorem measurable_safeGrad_prod {d T : ℕ} (hTd : T ≤ d) (lam H0 : ℝ) :
    Measurable (fun p : Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      safeGrad p.1 T hTd lam H0 p.2) := by
  have heq : (fun p : Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      safeGrad p.1 T hTd lam H0 p.2) =
      fun p ↦ ∑ m ∈ Finset.range (T + 1),
        if activeChainIdx p.1 T hTd lam p.2 = m then
          safeGradFromM p.1 T hTd lam H0 m p.2
        else 0 := by
    funext p
    rw [safeGrad_def, Finset.sum_ite_eq _ _ (fun m ↦ safeGradFromM p.1 T hTd lam H0 m p.2)]
    have hmem : activeChainIdx p.1 T hTd lam p.2 ∈ Finset.range (T + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (activeChainIdx_le hTd p.1 lam p.2))
    rw [ite_eq_left hmem]
  rw [heq]
  refine Finset.measurable_sum _ fun m _ ↦ Measurable.ite ?_
    (continuous_safeGradFromM_prod hTd lam H0 m).measurable measurable_const
  exact (measurable_activeChainIdx_prod hTd lam) (measurableSet_singleton m)

theorem measurable_safeGradTrunc_prod {d T : ℕ} (hTd : T ≤ d) (lam H0 : ℝ) (mBound : ℕ) :
    Measurable (fun p : Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      safeGradFromM p.1 T hTd lam H0 (truncChainIdx p.1 T hTd lam mBound p.2) p.2) := by
  have heq : (fun p : Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      safeGradFromM p.1 T hTd lam H0 (truncChainIdx p.1 T hTd lam mBound p.2) p.2) =
      fun p ↦ ∑ m ∈ Finset.range (mBound + 1),
        if truncChainIdx p.1 T hTd lam mBound p.2 = m then
          safeGradFromM p.1 T hTd lam H0 m p.2
        else 0 := by
    funext p
    rw [Finset.sum_ite_eq _ _ (fun m ↦ safeGradFromM p.1 T hTd lam H0 m p.2)]
    have hmem : truncChainIdx p.1 T hTd lam mBound p.2 ∈ Finset.range (mBound + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (truncChainIdx_le hTd p.1 lam mBound p.2))
    rw [ite_eq_left hmem]
  rw [heq]
  refine Finset.measurable_sum _ fun m _ ↦ Measurable.ite ?_
    (continuous_safeGradFromM_prod hTd lam H0 m).measurable measurable_const
  exact (measurable_truncChainIdx_prod hTd lam mBound) (measurableSet_singleton m)

theorem measurable_penalizedGradEstTrunc_prod {d T : ℕ} (hTd : T ≤ d) (lam H0 p : ℝ)
    (mBound : ℕ) (b : Bool) :
    Measurable (fun q : Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      penalizedGradEstTrunc q.1 T hTd lam H0 p mBound q.2 b) := by
  have heq : (fun q : Matrix.specialOrthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      penalizedGradEstTrunc q.1 T hTd lam H0 p mBound q.2 b) =
      if b then
        fun q ↦ safeGradFromM q.1 T hTd lam H0 (truncChainIdx q.1 T hTd lam mBound q.2) q.2 +
          p⁻¹ • (safeGradFromM q.1 T hTd lam H0 (mBound + 1) q.2 -
            safeGradFromM q.1 T hTd lam H0 (truncChainIdx q.1 T hTd lam mBound q.2) q.2)
      else
        fun q ↦ safeGradFromM q.1 T hTd lam H0 (truncChainIdx q.1 T hTd lam mBound q.2) q.2 := by
    funext q; cases b <;> simp [penalizedGradEstTrunc_def]
  rw [heq]
  have hgs := measurable_safeGradTrunc_prod hTd lam H0 mBound
  cases b
  · simpa using hgs
  · simp only [ite_true]
    exact hgs.add ((measurable_const :
      Measurable fun _ : Matrix.specialOrthogonalGroup (Fin d) ℝ ×
        EuclideanSpace ℝ (Fin d) ↦ p⁻¹).smul
      ((continuous_safeGradFromM_prod hTd lam H0 (mBound + 1)).measurable.sub hgs))

theorem hasStochasticGradOracle_penalizedGradEst {d T : ℕ} (hTd : T ≤ d)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) {lam H0 p : ℝ}
    (hlam : 0 < lam) (hH0 : 0 ≤ H0) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasStochasticGradOracle (smoothHardObjective U T lam H0)
      (penalizedGradEst U T hTd lam H0 p) (bernoulliBoolMeasure p)
      (5 * H0 * lam / Real.sqrt p) := by
  rw [hasStochasticGradOracle_def]
  have hprob : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hp0.le hp1
  have hmeas_gs : Measurable (safeGrad U T hTd lam H0) :=
    @Measurable.of_uncurry_left _ _ _ _ _ _ (fun V x ↦ safeGrad V T hTd lam H0 x)
      (measurable_safeGrad_prod hTd lam H0) U
  have hmeas_grad : Measurable (gradient (smoothHardObjective U T lam H0)) :=
    gradient_measurable_of_differentiable
      (differentiable_smoothHardObjective U T hlam.ne' H0)
  have hmeas_uncurry :
      Measurable (Function.uncurry (penalizedGradEst U T hTd lam H0 p)) := by
    have heq : Function.uncurry (penalizedGradEst U T hTd lam H0 p) =
        fun q : EuclideanSpace ℝ (Fin d) × Bool ↦
          if q.2 = true then
            safeGrad U T hTd lam H0 q.1 +
              p⁻¹ • (gradient (smoothHardObjective U T lam H0) q.1 - safeGrad U T hTd lam H0 q.1)
          else safeGrad U T hTd lam H0 q.1 := by
      funext ⟨x, b⟩
      cases b <;> simp [penalizedGradEst_def]
    rw [heq]
    refine Measurable.ite ?_ ?_ (hmeas_gs.comp measurable_fst)
    · exact measurable_snd (measurableSet_singleton true)
    · exact (hmeas_gs.comp measurable_fst).add
        ((measurable_const : Measurable fun _ : EuclideanSpace ℝ (Fin d) × Bool ↦ p⁻¹).smul
          ((hmeas_grad.comp measurable_fst).sub (hmeas_gs.comp measurable_fst)))
  refine ⟨by positivity, hprob, hmeas_uncurry,
    fun x ↦ integrable_bernoulliBoolMeasure p _, fun x ↦ ?_,
    fun x ↦ integrable_bernoulliBoolMeasure p _, fun x ↦ ?_⟩
  · rw [integral_bernoulliBoolMeasure hp0.le hp1]
    simp only [penalizedGradEst_def, Bool.false_eq_true, ↓reduceIte]
    match_scalars
    · field_simp [hp0.ne']; ring
    · field_simp [hp0.ne']
  · rw [integral_bernoulliBoolMeasure hp0.le hp1]
    set gs := safeGrad U T hTd lam H0 x
    set δ := gradient (smoothHardObjective U T lam H0) x - gs
    have hδ : ‖δ‖ ≤ 5 * H0 * lam :=
      norm_gradient_smoothHardObjective_sub_safeGrad_le hTd U hlam hH0 x
    have hf : gradient (smoothHardObjective U T lam H0) x -
        penalizedGradEst U T hTd lam H0 p x false = δ := by
      simp [penalizedGradEst_def, gs, δ]
    have ht : gradient (smoothHardObjective U T lam H0) x -
        penalizedGradEst U T hTd lam H0 p x true = (-((1 - p) / p)) • δ := by
      simp only [penalizedGradEst_def, ↓reduceIte]
      match_scalars <;> · field_simp [hp0.ne']; ring
    rw [hf, ht, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hp1) hp0.le),
      mul_pow, smul_eq_mul, smul_eq_mul]
    have hcoeff : (1 - p) * ‖δ‖ ^ 2 + p * (((1 - p) / p) ^ 2 * ‖δ‖ ^ 2) =
        ((1 - p) / p) * ‖δ‖ ^ 2 := by
      field_simp [hp0.ne']; ring
    rw [hcoeff]
    have hcoeff_le : (1 - p) / p ≤ 1 / p :=
      div_le_div_of_nonneg_right (by linarith) hp0.le
    have hδ_sq : ‖δ‖ ^ 2 ≤ (5 * H0 * lam) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hδ)
    calc ((1 - p) / p) * ‖δ‖ ^ 2
        ≤ (1 / p) * (5 * H0 * lam) ^ 2 :=
          mul_le_mul hcoeff_le hδ_sq (sq_nonneg _) (by positivity)
      _ = (5 * H0 * lam) ^ 2 / p := by ring
      _ = (5 * H0 * lam / Real.sqrt p) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hp0.le]

end SafeGradient

end Papers.arxiv_2405_09742

end

end


