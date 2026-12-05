module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Guillemot, Pierre Lairez,
   "Validated numerics for algebraic path tracking", arXiv:2401.17973 (v1),
   https://arxiv.org/abs/2401.17973, DOI: https://doi.org/10.1145/3666000.3669673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17973.ErrataHelpers
public import Papers.arxiv_2401_17973.MaximalZeroCurve
public import Papers.arxiv_2401_17973.TaylorModels

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erratum 4 Counterexample: Algorithm 4 Unchecked Predictor Midpoint (`algo:track:fast` Line 1243)

Formalizes a valid rounded rational interval model `rationalRoundedModel` (exact addition and
`0`/`±1` multiplications, relative outward rounding on general products) together with the 1D
circuit `erratum4Circuit` ($F_t(z) = (z - 2t)(1 + 24(z - 2t))$) witnessing that replacing the
Moore-box-certified predictor point `(evalPolyPredictor (linearPredictorCoeffs 2 x₀ v) h, r, A)`
with its rounded midpoint `x₁ ← mid(X(h))` (`erratumPredictorMid`) on line 1243 of Algorithm 4
(`path-continuation.tex:1243`) without re-certifying or intersecting can exit the Moore box and
fail to be a `ρ`-Moore box for any `ρ : ℝ` (`erratum_algo_track_fast_line1243`).
-/

public section

open Filter Metric MvPolynomial NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

section RationalRoundedModel

/-- Rational relative outward-rounding parameter `1 / (⌈2 / u⌉ + 1) ≤ u / 2` for `0 < u`. -/
def roundMulEps (u : ℝ) : ℝ :=
  ((1 / ((Nat.ceil (2 / u) + 1 : ℕ) : ℚ)) : ℝ)

/-- Positivity of `roundMulEps u`. -/
theorem roundMulEps_pos (u : ℝ) : 0 < roundMulEps u := by
  rw [roundMulEps]
  push_cast
  positivity

/-- Rationality of `roundMulEps u`. -/
theorem roundMulEps_mem (u : ℝ) : roundMulEps u ∈ Set.range ((↑) : ℚ → ℝ) :=
  ⟨1 / ((Nat.ceil (2 / u) + 1 : ℕ) : ℚ), by rw [roundMulEps]; push_cast; rfl⟩

/-- Upper bound `roundMulEps u ≤ u / 2` for `0 < u`. -/
theorem roundMulEps_le_half {u : ℝ} (hu0 : 0 < u) : roundMulEps u ≤ u / 2 := by
  have hceil : 2 / u ≤ (Nat.ceil (2 / u) : ℝ) := Nat.le_ceil (2 / u)
  have hden : 2 / u ≤ (Nat.ceil (2 / u) : ℝ) + 1 := by linarith
  have hpos : 0 < 2 / u := div_pos zero_lt_two hu0
  rw [roundMulEps]
  push_cast
  rw [one_div]
  exact (inv_anti₀ hpos hden).trans (by rw [inv_div])

/-- Exact evaluation `roundMulEps (1 / 256) = 1 / 513`. -/
theorem roundMulEps_one_div_256 : roundMulEps (1 / 256 : ℝ) = (1 / 513 : ℝ) := by
  rw [roundMulEps, show (2 : ℝ) / (1 / 256 : ℝ) = ((512 : ℕ) : ℝ) by norm_num,
    Nat.ceil_natCast]
  norm_num

private def isExactMulFactor (I : RealInterval) : Prop :=
  I = RealInterval.singleton 0 ∨ I = RealInterval.singleton 1 ∨
    I = RealInterval.singleton (-1)

/-- Real interval multiplication that is exact on `{0, ±1}` singletons and otherwise widens
`I.mul J` outward by `I.abs.hi * J.abs.hi * roundMulEps u`. -/
def roundBoxMul (u : ℝ) (_ : 0 < u) (_ : u < 1) (I J : RealInterval) : RealInterval := by
  classical
  exact if isExactMulFactor I ∨ isExactMulFactor J then I.mul J
  else
    ⟨(I.mul J).lo - I.abs.hi * J.abs.hi * roundMulEps u,
      (I.mul J).hi + I.abs.hi * J.abs.hi * roundMulEps u, by
        have hI : 0 ≤ I.abs.hi := le_trans I.abs_lo_nonneg I.abs.le
        have hJ : 0 ≤ J.abs.hi := le_trans J.abs_lo_nonneg J.abs.le
        have hδ : 0 ≤ I.abs.hi * J.abs.hi * roundMulEps u :=
          mul_nonneg (mul_nonneg hI hJ) (roundMulEps_pos u).le
        linarith [(I.mul J).le]⟩

private lemma roundBoxMul_of_exact {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {I J : RealInterval}
    (h : isExactMulFactor I ∨ isExactMulFactor J) :
    roundBoxMul u hu0 hu1 I J = I.mul J := by
  classical
  dsimp only [roundBoxMul]
  split_ifs
  rfl

private lemma roundBoxMul_of_not_exact {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {I J : RealInterval}
    (h : ¬ (isExactMulFactor I ∨ isExactMulFactor J)) :
    roundBoxMul u hu0 hu1 I J =
      ⟨(I.mul J).lo - I.abs.hi * J.abs.hi * roundMulEps u,
        (I.mul J).hi + I.abs.hi * J.abs.hi * roundMulEps u, by
          have hI : 0 ≤ I.abs.hi := le_trans I.abs_lo_nonneg I.abs.le
          have hJ : 0 ≤ J.abs.hi := le_trans J.abs_lo_nonneg J.abs.le
          have hδ : 0 ≤ I.abs.hi * J.abs.hi * roundMulEps u :=
            mul_nonneg (mul_nonneg hI hJ) (roundMulEps_pos u).le
          linarith [(I.mul J).le]⟩ := by
  classical
  dsimp only [roundBoxMul]
  split_ifs
  rfl

private lemma not_isExactMulFactor_of_ne {I : RealInterval}
    (h0 : I ≠ RealInterval.singleton 0) (h1 : I ≠ RealInterval.singleton 1)
    (hm1 : I ≠ RealInterval.singleton (-1)) : ¬ isExactMulFactor I := by
  rintro (h | h | h) <;> contradiction

private lemma realInterval_abs_hi_mem_rat {I : RealInterval}
    (hI : IsRepReal (Set.range ((↑) : ℚ → ℝ)) I) :
    I.abs.hi ∈ Set.range ((↑) : ℚ → ℝ) := by
  rw [RealInterval.abs_hi]
  rcases max_choice (-I.lo) I.hi with h | h <;> rw [h]
  · obtain ⟨q, hq⟩ := hI.1
    exact ⟨-q, by push_cast; rw [hq]⟩
  · exact hI.2

/-- Concrete rounded rational interval arithmetic model (`F = Set.range ((↑) : ℚ → ℝ)`) with
exact addition/subtraction, exact `0`/`±1` multiplication, outward relative rounding `roundBoxMul`
on general products, and lower-endpoint midpoint selection `I.lo`. -/
def rationalRoundedModel : AdaptiveIntervalModel (Set.range ((↑) : ℚ → ℝ)) where
  zero_mem := rationalExactModel.zero_mem
  one_mem := rationalExactModel.one_mem
  neg_mem := rationalExactModel.neg_mem
  half_mem := rationalExactModel.half_mem
  two_mul_mem := rationalExactModel.two_mul_mem
  five_quarter_mul_mem := rationalExactModel.five_quarter_mul_mem
  boxAdd := rationalExactModel.boxAdd
  boxMul := roundBoxMul
  boxInvPos := rationalExactModel.boxInvPos
  boxMid := rationalExactModel.boxMid
  approxMatInv := @rationalExactModel.approxMatInv
  rep_boxAdd := rationalExactModel.rep_boxAdd
  rep_boxMul := by
    intro u hu0 hu1 I J hI hJ
    classical
    by_cases hex : isExactMulFactor I ∨ isExactMulFactor J
    · rw [roundBoxMul_of_exact hu0 hu1 hex, ← rationalExactModel_boxMul u hu0 hu1]
      exact rationalExactModel.rep_boxMul hu0 hu1 hI hJ
    · rw [roundBoxMul_of_not_exact hu0 hu1 hex]
      have hmul := rationalExactModel.rep_boxMul hu0 hu1 hI hJ
      rw [rationalExactModel_boxMul u hu0 hu1, IsRepReal_def] at hmul
      obtain ⟨qlo, hqlo⟩ := hmul.1
      obtain ⟨qhi, hqhi⟩ := hmul.2
      obtain ⟨qA, hqA⟩ := realInterval_abs_hi_mem_rat hI
      obtain ⟨qB, hqB⟩ := realInterval_abs_hi_mem_rat hJ
      obtain ⟨qE, hqE⟩ := roundMulEps_mem u
      refine ⟨⟨qlo - qA * qB * qE, ?_⟩, ⟨qhi + qA * qB * qE, ?_⟩⟩
      · push_cast; rw [hqlo, hqA, hqB, hqE]
      · push_cast; rw [hqhi, hqA, hqB, hqE]
  rep_boxInvPos := rationalExactModel.rep_boxInvPos
  rep_boxMid := rationalExactModel.rep_boxMid
  rep_approxMatInv := @rationalExactModel.rep_approxMatInv
  mem_boxAdd := rationalExactModel.mem_boxAdd
  mem_boxMul := by
    intro u hu0 hu1 I J x y hx hy
    classical
    have hmul := RealInterval.mem_mul hx hy
    by_cases hex : isExactMulFactor I ∨ isExactMulFactor J
    · rwa [roundBoxMul_of_exact hu0 hu1 hex]
    · rw [roundBoxMul_of_not_exact hu0 hu1 hex, RealInterval.mem_mk]
      have hI : 0 ≤ I.abs.hi := le_trans I.abs_lo_nonneg I.abs.le
      have hJ : 0 ≤ J.abs.hi := le_trans J.abs_lo_nonneg J.abs.le
      have hδ : 0 ≤ I.abs.hi * J.abs.hi * roundMulEps u :=
        mul_nonneg (mul_nonneg hI hJ) (roundMulEps_pos u).le
      exact ⟨by linarith [hmul.1], by linarith [hmul.2]⟩
  mem_boxInvPos := rationalExactModel.mem_boxInvPos
  mem_boxMid := rationalExactModel.mem_boxMid
  boxAdd_bound := rationalExactModel.boxAdd_bound
  boxMul_bound := by
    intro u hu0 hu1 M₁ M₂ hM₁ hM₂ I J hI hJ
    classical
    have hnonneg : 0 ≤ max 1 (M₁ * M₂) * u :=
      mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hu0.le
    by_cases hex : isExactMulFactor I ∨ isExactMulFactor J
    · rw [roundBoxMul_of_exact hu0 hu1 hex]
      exact ⟨by linarith, by linarith⟩
    · rw [roundBoxMul_of_not_exact hu0 hu1 hex]
      have hIA : I.abs.hi ≤ M₁ := by
        rw [RealInterval.abs_hi_eq_max_abs]
        exact max_le (hI _ I.mem_lo) (hI _ I.mem_hi)
      have hJB : J.abs.hi ≤ M₂ := by
        rw [RealInterval.abs_hi_eq_max_abs]
        exact max_le (hJ _ J.mem_lo) (hJ _ J.mem_hi)
      have hI0 : 0 ≤ I.abs.hi := le_trans I.abs_lo_nonneg I.abs.le
      have hJ0 : 0 ≤ J.abs.hi := le_trans J.abs_lo_nonneg J.abs.le
      have hprod : I.abs.hi * J.abs.hi ≤ max 1 (M₁ * M₂) :=
        (mul_le_mul hIA hJB hJ0 hM₁).trans (le_max_right _ _)
      have heps : roundMulEps u ≤ u := (roundMulEps_le_half hu0).trans (half_le_self hu0.le)
      have hδ : I.abs.hi * J.abs.hi * roundMulEps u ≤ max 1 (M₁ * M₂) * u :=
        mul_le_mul hprod heps (roundMulEps_pos u).le (le_trans zero_le_one (le_max_left _ _))
      exact ⟨by linarith, by linarith⟩
  boxInvPos_bound := rationalExactModel.boxInvPos_bound
  approxMatInv_bound := @rationalExactModel.approxMatInv_bound

/-- `rationalRoundedModel.boxAdd` computes exact interval addition `I.add J`. -/
@[simp]
theorem rationalRoundedModel_boxAdd (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (I J : RealInterval) :
    rationalRoundedModel.boxAdd u hu0 hu1 I J = I.add J := by
  rw [rationalRoundedModel]
  exact rationalExactModel_boxAdd u hu0 hu1 I J

/-- `rationalRoundedModel.boxMul` computes `roundBoxMul u hu0 hu1 I J`. -/
@[simp]
theorem rationalRoundedModel_boxMul (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (I J : RealInterval) :
    rationalRoundedModel.boxMul u hu0 hu1 I J = roundBoxMul u hu0 hu1 I J := by
  rw [rationalRoundedModel]

/-- `rationalRoundedModel.boxMid` selects the lower endpoint `I.lo`. -/
@[simp]
theorem rationalRoundedModel_boxMid (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval) :
    rationalRoundedModel.boxMid u hu0 hu1 I = I.lo := by
  rw [rationalRoundedModel]
  exact rationalExactModel_boxMid u hu0 hu1 I

/-- On positive rational inputs `(q : ℝ)`, `rationalRoundedModel.boxInvPos` returns the exact
singleton `(q : ℝ)⁻¹`. -/
@[simp]
theorem rationalRoundedModel_boxInvPos_rat (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) {q : ℚ}
    (hq : 0 < (q : ℝ)) :
    rationalRoundedModel.boxInvPos u hu0 hu1 (q : ℝ) = RealInterval.singleton (q : ℝ)⁻¹ := by
  rw [rationalRoundedModel]
  exact rationalExactModel_boxInvPos_rat u hu0 hu1 hq

/-- On nonsingular matrices, `rationalRoundedModel.approxMatInv` returns `M⁻¹`. -/
theorem rationalRoundedModel_approxMatInv_of_isUnit {n : ℕ} (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M.det) :
    rationalRoundedModel.approxMatInv u hu0 hu1 M = M⁻¹ := by
  rw [rationalRoundedModel]
  exact rationalExactModel_approxMatInv_of_isUnit u hu0 hu1 hM

end RationalRoundedModel

section Erratum4Circuit

private def erratum4Nodes (i : Fin 10) : CircuitNode 2 i.1 :=
  if _ : i.1 = 0 then .input 0
  else if _ : i.1 = 1 then .input 1
  else if _ : i.1 = 2 then .const (-2 : ℂ)
  else if _ : i.1 = 3 then .mul ⟨2, by omega⟩ ⟨0, by omega⟩
  else if _ : i.1 = 4 then .add ⟨1, by omega⟩ ⟨3, by omega⟩
  else if _ : i.1 = 5 then .const (24 : ℂ)
  else if _ : i.1 = 6 then .mul ⟨5, by omega⟩ ⟨4, by omega⟩
  else if _ : i.1 = 7 then .const (1 : ℂ)
  else if _ : i.1 = 8 then .add ⟨7, by omega⟩ ⟨6, by omega⟩
  else .mul ⟨4, by have := i.isLt; omega⟩ ⟨8, by have := i.isLt; omega⟩

/-- Concrete 1D path-tracking circuit $F_t(z) = (z - 2t)(1 + 24(z - 2t))$ witnessing the
unchecked predictor midpoint bug on line 1243 of Algorithm 4 (`\label{algo:track:fast}`,
`path-continuation.tex:1243`). -/
def erratum4Circuit : ArithCircuit 2 1 where
  size := 10
  nodes := erratum4Nodes
  outputs := fun _ ↦ ⟨9, by decide⟩

/-- All constant nodes of `erratum4Circuit` have rational real and imaginary parts. -/
theorem hasRepConsts_erratum4Circuit :
    erratum4Circuit.HasRepConsts (Set.range ((↑) : ℚ → ℝ)) := by
  intro ⟨k, hk⟩
  dsimp only [erratum4Circuit, erratum4Nodes]
  split_ifs
  all_goals try trivial
  · exact ⟨⟨-2, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · exact ⟨⟨24, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · exact ⟨⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩

private lemma erratum4_toMvPolynomial :
    erratum4Circuit.toMvPolynomial 0 =
      (MvPolynomial.X 1 + MvPolynomial.C (-2 : ℂ) * MvPolynomial.X 0) *
        (1 + MvPolynomial.C (24 : ℂ) *
          (MvPolynomial.X 1 + MvPolynomial.C (-2 : ℂ) * MvPolynomial.X 0)) := by
  rw [ArithCircuit.toMvPolynomial_apply, show erratum4Circuit.outputs 0 = ⟨9, by decide⟩ from rfl]
  have h0 : erratum4Circuit.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨0, by decide⟩ =
      MvPolynomial.X 0 := by rw [ArithCircuit.evalNodeRing_eq]; rfl
  have h1 : erratum4Circuit.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨1, by decide⟩ =
      MvPolynomial.X 1 := by rw [ArithCircuit.evalNodeRing_eq]; rfl
  have h2 : erratum4Circuit.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨2, by decide⟩ =
      MvPolynomial.C (-2 : ℂ) := by rw [ArithCircuit.evalNodeRing_eq]; rfl
  have h3 : erratum4Circuit.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨3, by decide⟩ =
      MvPolynomial.C (-2 : ℂ) * MvPolynomial.X 0 := by
    rw [ArithCircuit.evalNodeRing_eq,
      show erratum4Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨0, by decide⟩ from rfl]
    dsimp only; rw [h2, h0]
  have h4 : erratum4Circuit.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨4, by decide⟩ =
      MvPolynomial.X 1 + MvPolynomial.C (-2 : ℂ) * MvPolynomial.X 0 := by
    rw [ArithCircuit.evalNodeRing_eq,
      show erratum4Circuit.nodes ⟨4, by decide⟩ = .add ⟨1, by decide⟩ ⟨3, by decide⟩ from rfl]
    dsimp only; rw [h1, h3]
  have h5 : erratum4Circuit.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨5, by decide⟩ =
      MvPolynomial.C (24 : ℂ) := by rw [ArithCircuit.evalNodeRing_eq]; rfl
  have h6 : erratum4Circuit.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨6, by decide⟩ =
      MvPolynomial.C (24 : ℂ) *
        (MvPolynomial.X 1 + MvPolynomial.C (-2 : ℂ) * MvPolynomial.X 0) := by
    rw [ArithCircuit.evalNodeRing_eq,
      show erratum4Circuit.nodes ⟨6, by decide⟩ = .mul ⟨5, by decide⟩ ⟨4, by decide⟩ from rfl]
    dsimp only; rw [h5, h4]
  have h7 : erratum4Circuit.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨7, by decide⟩ = 1 := by
    rw [ArithCircuit.evalNodeRing_eq,
      show erratum4Circuit.nodes ⟨7, by decide⟩ = .const (1 : ℂ) from rfl]
    simp
  have h8 : erratum4Circuit.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨8, by decide⟩ =
      1 + MvPolynomial.C (24 : ℂ) *
        (MvPolynomial.X 1 + MvPolynomial.C (-2 : ℂ) * MvPolynomial.X 0) := by
    rw [ArithCircuit.evalNodeRing_eq,
      show erratum4Circuit.nodes ⟨8, by decide⟩ = .add ⟨7, by decide⟩ ⟨6, by decide⟩ from rfl]
    dsimp only; rw [h7, h6]
  rw [ArithCircuit.evalNodeRing_eq,
    show erratum4Circuit.nodes ⟨9, by decide⟩ = .mul ⟨4, by decide⟩ ⟨8, by decide⟩ from rfl]
  dsimp only; rw [h4, h8]

/-- Polynomial evaluation `polyMap erratum4Circuit.toMvPolynomial t z 0`. -/
theorem erratum4_polyMap (t : ℝ) (z : Fin 1 → ℂ) :
    polyMap erratum4Circuit.toMvPolynomial t z 0 =
      (z 0 - 2 * (t : ℂ)) * (1 + 24 * (z 0 - 2 * (t : ℂ))) := by
  rw [polyMap_apply, erratum4_toMvPolynomial]
  simp only [map_mul, map_add, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X, Fin.cons_zero,
    Fin.cons_one]
  ring

/-- Polynomial spatial Jacobian `polyJac erratum4Circuit.toMvPolynomial t z 0 0`. -/
theorem erratum4_polyJac (t : ℝ) (z : Fin 1 → ℂ) :
    polyJac erratum4Circuit.toMvPolynomial t z 0 0 = 1 + 48 * (z 0 - 2 * (t : ℂ)) := by
  rw [polyJac_apply, erratum4_toMvPolynomial]
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_one, map_zero,
    MvPolynomial.pderiv_one, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Fin.succ_zero_eq_one,
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), MvPolynomial.eval_X,
    MvPolynomial.eval_C, Fin.cons_zero, Fin.cons_one]
  ring

/-- The maximal regular zero interval of `erratum4Circuit` starting at `(0, 0)` is all of `ℝ`
(with exact branch $Z_t = 2t$); in particular
`1 ∈ maximalInterval erratum4Circuit.toMvPolynomial 0`. -/
theorem maximalInterval_erratum4Circuit :
    maximalInterval erratum4Circuit.toMvPolynomial 0 = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun t ↦ ?_
  refine subset_maximalInterval_of_isRegularZeroBranch (γ := fun s _ ↦ 2 * (s : ℂ)) ?_
    (Set.mem_univ t)
  refine ⟨isOpen_univ, isPreconnected_univ, Set.mem_univ 0, ?_, ?_, fun s _ ↦ ?_⟩
  · rw [continuousOn_univ, continuous_pi_iff]
    intro _
    exact continuous_const.mul Complex.continuous_ofReal
  · ext i; simp
  · refine ⟨?_, ?_⟩
    · ext i; rw [Subsingleton.elim i 0, erratum4_polyMap]; simp
    · rw [Matrix.det_fin_one, erratum4_polyJac]; simp

end Erratum4Circuit

section ErratumTrackMidpointBug

private lemma rround_boxSub {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (I J : RealInterval) :
    rationalRoundedModel.boxSub u hu0 hu1 I J = I.sub J := by
  rw [AdaptiveIntervalModel.boxSub_def, rationalRoundedModel_boxAdd]
  ext <;> simp [sub_eq_add_neg]

private lemma rround_boxCAdd {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (Z W : ComplexRectInterval) :
    rationalRoundedModel.boxCAdd u hu0 hu1 Z W = Z.add W := by
  ext <;> simp

private lemma rround_boxCSub {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (Z W : ComplexRectInterval) :
    rationalRoundedModel.boxCSub u hu0 hu1 Z W = Z.sub W := by
  ext <;> simp [rround_boxSub hu0 hu1]

private lemma realInterval_mul_comm (I J : RealInterval) : I.mul J = J.mul I := by
  ext
  · rw [RealInterval.mul_lo, RealInterval.mul_lo]
    simp only [mul_comm I.lo, mul_comm I.hi]
    ac_rfl
  · rw [RealInterval.mul_hi, RealInterval.mul_hi]
    simp only [mul_comm I.lo, mul_comm I.hi]
    ac_rfl

private lemma roundBoxMul_comm {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (I J : RealInterval) :
    roundBoxMul u hu0 hu1 I J = roundBoxMul u hu0 hu1 J I := by
  classical
  by_cases hex : isExactMulFactor I ∨ isExactMulFactor J
  · rw [roundBoxMul_of_exact hu0 hu1 hex, roundBoxMul_of_exact hu0 hu1 hex.symm,
      realInterval_mul_comm]
  · rw [roundBoxMul_of_not_exact hu0 hu1 hex,
      roundBoxMul_of_not_exact hu0 hu1 (fun h ↦ hex h.symm)]
    ext <;> dsimp only <;> rw [realInterval_mul_comm I J, mul_comm I.abs.hi J.abs.hi]

private lemma rround_mul_exact_zero_left {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval) :
    roundBoxMul u hu0 hu1 (RealInterval.singleton 0) I = RealInterval.singleton 0 := by
  rw [roundBoxMul_of_exact hu0 hu1 (Or.inl (Or.inl rfl))]
  ext <;> simp [RealInterval.mul_lo, RealInterval.mul_hi]

private lemma rround_mul_exact_zero_right {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval) :
    roundBoxMul u hu0 hu1 I (RealInterval.singleton 0) = RealInterval.singleton 0 := by
  rw [roundBoxMul_comm, rround_mul_exact_zero_left]

private lemma rround_mul_exact_one_left {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval) :
    roundBoxMul u hu0 hu1 (RealInterval.singleton 1) I = I := by
  rw [roundBoxMul_of_exact hu0 hu1 (Or.inl (Or.inr (Or.inl rfl)))]
  ext <;> [rw [RealInterval.mul_lo]; rw [RealInterval.mul_hi]] <;>
    simp [min_eq_left I.le, max_eq_right I.le]

private lemma rround_mul_exact_one_right {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval) :
    roundBoxMul u hu0 hu1 I (RealInterval.singleton 1) = I := by
  rw [roundBoxMul_comm, rround_mul_exact_one_left]

private lemma rround_boxSmulRealInterval_zero {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (I : RealInterval) :
    rationalRoundedModel.boxSmulRealInterval u hu0 hu1 I (ComplexRectInterval.singleton 0) =
      ComplexRectInterval.singleton 0 := by
  ext <;> simp [rround_mul_exact_zero_right hu0 hu1]

private lemma rround_boxCMul_zero_left {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (Z : ComplexRectInterval) :
    rationalRoundedModel.boxCMul u hu0 hu1 (ComplexRectInterval.singleton 0) Z =
      ComplexRectInterval.singleton 0 := by
  ext <;> simp [rround_boxSub hu0 hu1, rround_mul_exact_zero_left hu0 hu1]

private lemma rround_boxCMul_zero_right {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (Z : ComplexRectInterval) :
    rationalRoundedModel.boxCMul u hu0 hu1 Z (ComplexRectInterval.singleton 0) =
      ComplexRectInterval.singleton 0 := by
  ext <;> simp [rround_boxSub hu0 hu1, rround_mul_exact_zero_right hu0 hu1]

private lemma rround_boxCMul_one_left {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (Z : ComplexRectInterval) :
    rationalRoundedModel.boxCMul u hu0 hu1 (ComplexRectInterval.singleton 1) Z = Z := by
  ext <;> simp [rround_boxSub hu0 hu1, rround_mul_exact_one_left hu0 hu1,
    rround_mul_exact_zero_left hu0 hu1]

private lemma rround_boxCMul_one_right {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (Z : ComplexRectInterval) :
    rationalRoundedModel.boxCMul u hu0 hu1 Z (ComplexRectInterval.singleton 1) = Z := by
  ext <;> simp [rround_boxSub hu0 hu1, rround_mul_exact_one_right hu0 hu1,
    rround_mul_exact_zero_right hu0 hu1]

private lemma rround_boxCSum_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (f : Fin 1 → ComplexRectInterval) :
    rationalRoundedModel.boxCSum u hu0 hu1 1 f = f 0 := by
  change Fin.foldl 1 (fun acc j ↦ rationalRoundedModel.boxCAdd u hu0 hu1 acc (f j))
    (ComplexRectInterval.singleton 0) = f 0
  rw [Fin.foldl_succ_last, Fin.foldl_zero, rround_boxCAdd hu0 hu1]
  exact singleton_zero_add (f 0)

private lemma rround_boxMatMulVec_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (M : Matrix (Fin 1) (Fin 1) ComplexRectInterval) (X : Fin 1 → ComplexRectInterval) :
    rationalRoundedModel.boxMatMulVec u hu0 hu1 M X 0 =
      rationalRoundedModel.boxCMul u hu0 hu1 (M 0 0) (X 0) := by
  rw [AdaptiveIntervalModel.boxMatMulVec_apply, rround_boxCSum_one hu0 hu1]

private lemma rround_boxMatMul_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (M₁ M₂ : Matrix (Fin 1) (Fin 1) ComplexRectInterval) :
    rationalRoundedModel.boxMatMul u hu0 hu1 M₁ M₂ 0 0 =
      rationalRoundedModel.boxCMul u hu0 hu1 (M₁ 0 0) (M₂ 0 0) := by
  rw [AdaptiveIntervalModel.boxMatMul_apply, rround_boxCSum_one hu0 hu1]

private lemma tmConst_zero (Z : ComplexRectInterval) : tmConst Z 0 = Z := rfl
private lemma tmConst_one (Z : ComplexRectInterval) :
    tmConst Z 1 = ComplexRectInterval.singleton 0 := rfl
private lemma tmConst_two (Z : ComplexRectInterval) :
    tmConst Z 2 = ComplexRectInterval.singleton 0 := rfl
private lemma tmConst_three (Z : ComplexRectInterval) :
    tmConst Z 3 = ComplexRectInterval.singleton 0 := rfl
private lemma tmAffine_zero (a₀ a₁ : ComplexRectInterval) : tmAffine a₀ a₁ 0 = a₀ := rfl
private lemma tmAffine_one (a₀ a₁ : ComplexRectInterval) : tmAffine a₀ a₁ 1 = a₁ := rfl
private lemma tmAffine_two (a₀ a₁ : ComplexRectInterval) :
    tmAffine a₀ a₁ 2 = ComplexRectInterval.singleton 0 := rfl
private lemma tmAffine_three (a₀ a₁ : ComplexRectInterval) :
    tmAffine a₀ a₁ 3 = ComplexRectInterval.singleton 0 := rfl

private lemma tmAdd_apply {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (P Q : Fin 4 → ComplexRectInterval) (k : Fin 4) :
    tmAdd mInt u hu0 hu1 P Q k = mInt.boxCAdd u hu0 hu1 (P k) (Q k) := rfl

private lemma tmSub_apply {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (P Q : Fin 4 → ComplexRectInterval) (k : Fin 4) :
    tmSub mInt u hu0 hu1 P Q k = mInt.boxCSub u hu0 hu1 (P k) (Q k) := rfl

private lemma tmNeg_apply (P : Fin 4 → ComplexRectInterval) (k : Fin 4) :
    tmNeg P k = (P k).neg := rfl

private lemma tmSmulReal_apply {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval) (P : Fin 4 → ComplexRectInterval)
    (k : Fin 4) :
    tmSmulReal mInt u hu0 hu1 I P k = mInt.boxSmulRealInterval u hu0 hu1 I (P k) := rfl

private lemma tmEval_apply {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (J : RealInterval) (P : Fin 4 → ComplexRectInterval) :
    tmEval mInt u hu0 hu1 J P =
      mInt.boxCAdd u hu0 hu1 (P 0) (mInt.boxSmulRealInterval u hu0 hu1 J
        (mInt.boxCAdd u hu0 hu1 (P 1) (mInt.boxSmulRealInterval u hu0 hu1 J
          (mInt.boxCAdd u hu0 hu1 (P 2)
            (mInt.boxSmulRealInterval u hu0 hu1 J (P 3)))))) := rfl

private lemma tmMul_zero {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (I : RealInterval) (P Q : Fin 4 → ComplexRectInterval) :
    tmMul mInt u hu0 hu1 I P Q 0 = mInt.boxCMul u hu0 hu1 (P 0) (Q 0) := rfl

private lemma tmMul_one {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (I : RealInterval) (P Q : Fin 4 → ComplexRectInterval) :
    tmMul mInt u hu0 hu1 I P Q 1 = mInt.boxCAdd u hu0 hu1
      (mInt.boxCMul u hu0 hu1 (P 0) (Q 1)) (mInt.boxCMul u hu0 hu1 (P 1) (Q 0)) := rfl

private lemma tmMul_two {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (I : RealInterval) (P Q : Fin 4 → ComplexRectInterval) :
    tmMul mInt u hu0 hu1 I P Q 2 =
      let add := mInt.boxCAdd u hu0 hu1; let mul := mInt.boxCMul u hu0 hu1
      add (add (mul (P 0) (Q 2)) (mul (P 1) (Q 1))) (mul (P 2) (Q 0)) := rfl

private lemma tmMul_three {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (I : RealInterval) (P Q : Fin 4 → ComplexRectInterval) :
    tmMul mInt u hu0 hu1 I P Q 3 =
      let add := mInt.boxCAdd u hu0 hu1; let mul := mInt.boxCMul u hu0 hu1
      let smul := mInt.boxSmulRealInterval u hu0 hu1 I
      let d₃ := add (add (add (mul (P 0) (Q 3)) (mul (P 1) (Q 2))) (mul (P 2) (Q 1)))
        (mul (P 3) (Q 0))
      let d₄ := add (add (mul (P 1) (Q 3)) (mul (P 2) (Q 2))) (mul (P 3) (Q 1))
      let d₅ := add (mul (P 2) (Q 3)) (mul (P 3) (Q 2)); let d₆ := mul (P 3) (Q 3)
      add d₃ (smul (add d₄ (smul (add d₅ (smul d₆))))) := rfl

private lemma fin4_eq_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

private lemma rround_tmMul_const_const {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval)
    (Z W : ComplexRectInterval) :
    tmMul rationalRoundedModel u hu0 hu1 I (tmConst Z) (tmConst W) =
      tmConst (rationalRoundedModel.boxCMul u hu0 hu1 Z W) := by
  funext k
  rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
  · simp only [tmMul_zero, tmConst_zero]
  · simp only [tmMul_one, tmConst_zero, tmConst_one, rround_boxCMul_zero_left hu0 hu1,
      rround_boxCMul_zero_right hu0 hu1, rround_boxCAdd hu0 hu1, singleton_zero_add]
  · simp only [tmMul_two, tmConst_zero, tmConst_one, tmConst_two,
      rround_boxCMul_zero_left hu0 hu1, rround_boxCMul_zero_right hu0 hu1,
      rround_boxCAdd hu0 hu1, singleton_zero_add]
  · simp only [tmMul_three, tmConst_zero, tmConst_one, tmConst_two, tmConst_three,
      rround_boxCMul_zero_left hu0 hu1, rround_boxCMul_zero_right hu0 hu1, rround_boxCAdd hu0 hu1,
      rround_boxSmulRealInterval_zero hu0 hu1, singleton_zero_add]

private lemma rround_tmMul_const_affine {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval)
    (Z a₀ a₁ : ComplexRectInterval) :
    tmMul rationalRoundedModel u hu0 hu1 I (tmConst Z) (tmAffine a₀ a₁) =
      tmAffine (rationalRoundedModel.boxCMul u hu0 hu1 Z a₀)
        (rationalRoundedModel.boxCMul u hu0 hu1 Z a₁) := by
  funext k
  rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
  · simp only [tmMul_zero, tmConst_zero, tmAffine_zero]
  · simp only [tmMul_one, tmConst_zero, tmConst_one, tmAffine_zero, tmAffine_one,
      rround_boxCMul_zero_left hu0 hu1, rround_boxCAdd hu0 hu1, add_singleton_zero]
  · simp only [tmMul_two, tmConst_zero, tmConst_one, tmConst_two, tmAffine_zero, tmAffine_one,
      tmAffine_two, rround_boxCMul_zero_left hu0 hu1, rround_boxCMul_zero_right hu0 hu1,
      rround_boxCAdd hu0 hu1, add_singleton_zero]
  · simp only [tmMul_three, tmConst_zero, tmConst_one, tmConst_two, tmConst_three, tmAffine_zero,
      tmAffine_one, tmAffine_two, tmAffine_three, rround_boxCMul_zero_left hu0 hu1,
      rround_boxCMul_zero_right hu0 hu1, rround_boxCAdd hu0 hu1,
      rround_boxSmulRealInterval_zero hu0 hu1, add_singleton_zero]

private lemma rround_tmAdd_const {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (Z W : ComplexRectInterval) :
    tmAdd rationalRoundedModel u hu0 hu1 (tmConst Z) (tmConst W) = tmConst (Z.add W) := by
  funext k
  rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
  · simp only [tmAdd_apply, tmConst_zero, rround_boxCAdd hu0 hu1]
  · simp only [tmAdd_apply, tmConst_one, rround_boxCAdd hu0 hu1, singleton_zero_add]
  · simp only [tmAdd_apply, tmConst_two, rround_boxCAdd hu0 hu1, singleton_zero_add]
  · simp only [tmAdd_apply, tmConst_three, rround_boxCAdd hu0 hu1, singleton_zero_add]

private lemma rround_tmSub_const {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (Z W : ComplexRectInterval) :
    tmSub rationalRoundedModel u hu0 hu1 (tmConst Z) (tmConst W) = tmConst (Z.sub W) := by
  funext k
  rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
  · simp only [tmSub_apply, tmConst_zero, rround_boxCSub hu0 hu1]
  · simp only [tmSub_apply, tmConst_one, rround_boxCSub hu0 hu1, singleton_sub_singleton,
      sub_zero]
  · simp only [tmSub_apply, tmConst_two, rround_boxCSub hu0 hu1, singleton_sub_singleton,
      sub_zero]
  · simp only [tmSub_apply, tmConst_three, rround_boxCSub hu0 hu1, singleton_sub_singleton,
      sub_zero]

private lemma rround_tmAdd_affine {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (a₀ a₁ b₀ b₁ : ComplexRectInterval) :
    tmAdd rationalRoundedModel u hu0 hu1 (tmAffine a₀ a₁) (tmAffine b₀ b₁) =
      tmAffine (a₀.add b₀) (a₁.add b₁) := by
  funext k
  rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
  · simp only [tmAdd_apply, tmAffine_zero, rround_boxCAdd hu0 hu1]
  · simp only [tmAdd_apply, tmAffine_one, rround_boxCAdd hu0 hu1]
  · simp only [tmAdd_apply, tmAffine_two, rround_boxCAdd hu0 hu1, singleton_zero_add]
  · simp only [tmAdd_apply, tmAffine_three, rround_boxCAdd hu0 hu1, singleton_zero_add]

private lemma rround_tmSmulReal_const {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval)
    (Z : ComplexRectInterval) :
    tmSmulReal rationalRoundedModel u hu0 hu1 I (tmConst Z) =
      tmConst (rationalRoundedModel.boxSmulRealInterval u hu0 hu1 I Z) := by
  funext k
  rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
  · simp only [tmSmulReal_apply, tmConst_zero]
  · simp only [tmSmulReal_apply, tmConst_one, rround_boxSmulRealInterval_zero hu0 hu1]
  · simp only [tmSmulReal_apply, tmConst_two, rround_boxSmulRealInterval_zero hu0 hu1]
  · simp only [tmSmulReal_apply, tmConst_three, rround_boxSmulRealInterval_zero hu0 hu1]

private lemma rround_tmNeg_const (Z : ComplexRectInterval) :
    tmNeg (tmConst Z) = tmConst Z.neg := by
  funext k
  rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
  · simp only [tmNeg_apply, tmConst_zero]
  · simp only [tmNeg_apply, tmConst_one, cbox_neg_singleton, neg_zero]
  · simp only [tmNeg_apply, tmConst_two, cbox_neg_singleton, neg_zero]
  · simp only [tmNeg_apply, tmConst_three, cbox_neg_singleton, neg_zero]

private lemma rround_tmSum_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (f : Fin 1 → Fin 4 → ComplexRectInterval) :
    tmSum rationalRoundedModel u hu0 hu1 1 f = f 0 := by
  funext k
  change (Fin.foldl 1 (fun acc j ↦ tmAdd rationalRoundedModel u hu0 hu1 acc (f j))
    (tmConst (ComplexRectInterval.singleton 0))) k = f 0 k
  rw [Fin.foldl_succ_last, Fin.foldl_zero, show Fin.last 0 = (0 : Fin 1) from rfl]
  rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
  · simp only [tmAdd_apply, tmConst_zero, rround_boxCAdd hu0 hu1, singleton_zero_add]
  · simp only [tmAdd_apply, tmConst_one, rround_boxCAdd hu0 hu1, singleton_zero_add]
  · simp only [tmAdd_apply, tmConst_two, rround_boxCAdd hu0 hu1, singleton_zero_add]
  · simp only [tmAdd_apply, tmConst_three, rround_boxCAdd hu0 hu1, singleton_zero_add]

private lemma rround_tmEval_const {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (J : RealInterval)
    (Z : ComplexRectInterval) :
    tmEval rationalRoundedModel u hu0 hu1 J (tmConst Z) = Z := by
  simp only [tmEval_apply, tmConst_zero, tmConst_one, tmConst_two, tmConst_three,
    rround_boxCAdd hu0 hu1, rround_boxSmulRealInterval_zero hu0 hu1, add_singleton_zero]

private lemma symRealInterval_ne_singletons {a : ℝ} (ha : 0 < a) :
    ¬ isExactMulFactor ⟨-a, a, by linarith⟩ := by
  refine not_isExactMulFactor_of_ne ?_ ?_ ?_
  · intro h; have := congrArg RealInterval.lo h; simp at this; linarith
  · intro h; have := congrArg RealInterval.lo h; simp at this; linarith
  · intro h; have := congrArg RealInterval.hi h; simp at this; linarith

private lemma singleton_ne_exact {c : ℝ} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hcm1 : c ≠ -1) :
    ¬ isExactMulFactor (RealInterval.singleton c) := by
  refine not_isExactMulFactor_of_ne ?_ ?_ ?_
  · intro h; exact hc0 (by simpa using congrArg RealInterval.lo h)
  · intro h; exact hc1 (by simpa using congrArg RealInterval.lo h)
  · intro h; exact hcm1 (by simpa using congrArg RealInterval.lo h)

private lemma unitInterval_ne_exact : ¬ isExactMulFactor RealInterval.unitInterval := by
  refine not_isExactMulFactor_of_ne ?_ ?_ ?_
  · intro h; have := congrArg RealInterval.lo h; simp at this
  · intro h; have := congrArg RealInterval.lo h; simp at this; norm_num at this
  · intro h; have := congrArg RealInterval.hi h; simp at this; norm_num at this

private lemma roundBoxMul_sym_singleton_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {c a : ℝ}
    (hc : 0 < c) (hc1 : c ≠ 1) (ha : 0 < a) :
    roundBoxMul u hu0 hu1 (RealInterval.singleton c) ⟨-a, a, by linarith⟩ =
      ⟨-(c * a * (1 + roundMulEps u)), c * a * (1 + roundMulEps u), by
        have hpos : 0 ≤ c * a * (1 + roundMulEps u) := by
          have := roundMulEps_pos u; positivity
        linarith⟩ := by
  have hne : ¬ (isExactMulFactor (RealInterval.singleton c) ∨
      isExactMulFactor ⟨-a, a, by linarith⟩) := by
    rintro (h | h)
    · exact singleton_ne_exact hc.ne' hc1 (by linarith) h
    · exact symRealInterval_ne_singletons ha h
  rw [roundBoxMul_of_not_exact hu0 hu1 hne]
  have hmul : (RealInterval.singleton c).mul ⟨-a, a, by linarith⟩ =
      ⟨-(c * a), c * a, by nlinarith⟩ := by
    ext
    · rw [RealInterval.mul_lo]
      simp only [RealInterval.singleton_lo, RealInterval.singleton_hi, min_self, mul_neg]
      exact min_eq_left (by nlinarith)
    · rw [RealInterval.mul_hi]
      simp only [RealInterval.singleton_lo, RealInterval.singleton_hi, max_self, mul_neg]
      exact max_eq_right (by nlinarith)
  have habs1 : (RealInterval.singleton c).abs.hi = c := by
    rw [RealInterval.abs_hi]; simp [max_eq_right (by linarith : -c ≤ c)]
  have habs2 : (RealInterval.mk (-a) a (by linarith)).abs.hi = a := by
    rw [RealInterval.abs_hi]; simp
  ext <;> dsimp only <;> rw [hmul, habs1, habs2] <;> dsimp only <;> ring

private lemma roundBoxMul_sym_unit {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {a : ℝ} (ha : 0 < a) :
    roundBoxMul u hu0 hu1 ⟨-a, a, by linarith⟩ RealInterval.unitInterval =
      ⟨-(a * (1 + roundMulEps u)), a * (1 + roundMulEps u), by
        have hpos : 0 ≤ a * (1 + roundMulEps u) := by
          have := roundMulEps_pos u; positivity
        linarith⟩ := by
  have hne : ¬ (isExactMulFactor ⟨-a, a, by linarith⟩ ∨
      isExactMulFactor RealInterval.unitInterval) :=
    not_or.mpr ⟨symRealInterval_ne_singletons ha, unitInterval_ne_exact⟩
  rw [roundBoxMul_of_not_exact hu0 hu1 hne]
  have hmul : (RealInterval.mk (-a) a (by linarith)).mul RealInterval.unitInterval =
      ⟨-a, a, by linarith⟩ := by
    ext
    · rw [RealInterval.mul_lo]
      simp only [RealInterval.unitInterval_lo, RealInterval.unitInterval_hi, mul_neg, mul_one,
        neg_neg]
      rw [min_eq_right (by linarith : -a ≤ a), min_eq_left (by linarith : -a ≤ a), min_self]
    · rw [RealInterval.mul_hi]
      simp only [RealInterval.unitInterval_lo, RealInterval.unitInterval_hi, mul_neg, mul_one,
        neg_neg]
      rw [max_eq_left (by linarith : -a ≤ a), max_eq_right (by linarith : -a ≤ a), max_self]
  have habs1 : (RealInterval.mk (-a) a (by linarith)).abs.hi = a := by
    rw [RealInterval.abs_hi]; simp
  have habs2 : RealInterval.unitInterval.abs.hi = 1 := by
    rw [RealInterval.abs_hi]; simp [RealInterval.unitInterval_lo, RealInterval.unitInterval_hi]
  ext <;> dsimp only <;> rw [hmul, habs1, habs2] <;> dsimp only <;> ring

private lemma rround_centeredUnitVecBox_zero {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≠ 1) :
    centeredUnitVecBox rationalRoundedModel u hu0 hu1 (fun _ : Fin 1 ↦ 0) r 0 =
      let s := r * (1 + roundMulEps u)
      have hs : 0 < s := mul_pos hr0 (by linarith [roundMulEps_pos u])
      ⟨⟨-s, s, by linarith⟩, ⟨-s, s, by linarith⟩⟩ := by
  change rationalRoundedModel.boxCAdd u hu0 hu1 (ComplexRectInterval.singleton 0)
    (ComplexRectInterval.mk
      (roundBoxMul u hu0 hu1 (RealInterval.singleton r) RealInterval.unitInterval)
      (roundBoxMul u hu0 hu1 (RealInterval.singleton r) RealInterval.unitInterval)) = _
  rw [rround_boxCAdd hu0 hu1, singleton_zero_add]
  have hne : ¬ (isExactMulFactor (RealInterval.singleton r) ∨
      isExactMulFactor RealInterval.unitInterval) :=
    not_or.mpr ⟨singleton_ne_exact hr0.ne' hr1 (by linarith), unitInterval_ne_exact⟩
  rw [roundBoxMul_of_not_exact hu0 hu1 hne]
  have hmul : (RealInterval.singleton r).mul RealInterval.unitInterval =
      ⟨-r, r, by linarith⟩ := by
    ext
    · rw [RealInterval.mul_lo]
      simp only [RealInterval.singleton_lo, RealInterval.singleton_hi,
        RealInterval.unitInterval_lo, RealInterval.unitInterval_hi, mul_neg, mul_one, min_self]
      exact min_eq_left (by linarith)
    · rw [RealInterval.mul_hi]
      simp only [RealInterval.singleton_lo, RealInterval.singleton_hi,
        RealInterval.unitInterval_lo, RealInterval.unitInterval_hi, mul_neg, mul_one, max_self]
      exact max_eq_right (by linarith)
  have habs1 : (RealInterval.singleton r).abs.hi = r := by
    rw [RealInterval.abs_hi]; simp [max_eq_right (by linarith : -r ≤ r)]
  have habs2 : RealInterval.unitInterval.abs.hi = 1 := by
    rw [RealInterval.abs_hi]; simp [RealInterval.unitInterval_lo, RealInterval.unitInterval_hi]
  ext <;> dsimp only <;> rw [hmul, habs1, habs2] <;> dsimp only <;> ring

private lemma rround_symBox_mul_unit {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {a : ℝ} (ha : 0 < a) :
    rationalRoundedModel.boxCMul u hu0 hu1
        ⟨⟨-a, a, by linarith⟩, ⟨-a, a, by linarith⟩⟩ unitComplexBox =
      let b := 2 * a * (1 + roundMulEps u)
      have hb : 0 < b := by have := roundMulEps_pos u; positivity
      ⟨⟨-b, b, by linarith⟩, ⟨-b, b, by linarith⟩⟩ := by
  ext <;>
    simp [rround_boxSub hu0 hu1, unitComplexBox_eq, roundBoxMul_sym_unit hu0 hu1 ha] <;> ring

private lemma rround_evalBoxNode_zero_t {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (S : ComplexRectInterval) :
    let X : Fin 2 → ComplexRectInterval := Fin.cons (ComplexRectInterval.singleton 0) (fun _ ↦ S)
    erratum4Circuit.evalBoxNode rationalRoundedModel u hu0 hu1 X ⟨0, by decide⟩ =
        ComplexRectInterval.singleton 0 ∧
      erratum4Circuit.evalBoxNode rationalRoundedModel u hu0 hu1 X ⟨2, by decide⟩ =
        ComplexRectInterval.singleton (-2) ∧
      erratum4Circuit.evalBoxNode rationalRoundedModel u hu0 hu1 X ⟨4, by decide⟩ = S ∧
      erratum4Circuit.evalBoxNode rationalRoundedModel u hu0 hu1 X ⟨5, by decide⟩ =
        ComplexRectInterval.singleton 24 ∧
      erratum4Circuit.evalBoxNode rationalRoundedModel u hu0 hu1 X ⟨8, by decide⟩ =
        (ComplexRectInterval.singleton 1).add
          (rationalRoundedModel.boxCMul u hu0 hu1 (ComplexRectInterval.singleton 24) S) ∧
      erratum4Circuit.evalBoxNode rationalRoundedModel u hu0 hu1 X ⟨9, by decide⟩ =
        rationalRoundedModel.boxCMul u hu0 hu1 S
          ((ComplexRectInterval.singleton 1).add
            (rationalRoundedModel.boxCMul u hu0 hu1 (ComplexRectInterval.singleton 24) S)) := by
  intro X
  have hv0 : erratum4Circuit.evalBoxNode rationalRoundedModel u hu0 hu1 X ⟨0, by decide⟩ =
      ComplexRectInterval.singleton 0 := by rw [ArithCircuit.evalBoxNode_eq]; rfl
  have hv1 : erratum4Circuit.evalBoxNode rationalRoundedModel u hu0 hu1 X ⟨1, by decide⟩ = S := by
    rw [ArithCircuit.evalBoxNode_eq]; rfl
  have hv2 : erratum4Circuit.evalBoxNode rationalRoundedModel u hu0 hu1 X ⟨2, by decide⟩ =
      ComplexRectInterval.singleton (-2) := by rw [ArithCircuit.evalBoxNode_eq]; rfl
  have hv3 : erratum4Circuit.evalBoxNode rationalRoundedModel u hu0 hu1 X ⟨3, by decide⟩ =
      ComplexRectInterval.singleton 0 := by
    rw [ArithCircuit.evalBoxNode_eq,
      show erratum4Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨0, by decide⟩ from rfl]
    dsimp only; rw [hv2, hv0, rround_boxCMul_zero_right hu0 hu1]
  have hv4 : erratum4Circuit.evalBoxNode rationalRoundedModel u hu0 hu1 X ⟨4, by decide⟩ = S := by
    rw [ArithCircuit.evalBoxNode_eq,
      show erratum4Circuit.nodes ⟨4, by decide⟩ = .add ⟨1, by decide⟩ ⟨3, by decide⟩ from rfl]
    dsimp only; rw [rround_boxCAdd hu0 hu1, hv1, hv3, add_singleton_zero]
  have hv5 : erratum4Circuit.evalBoxNode rationalRoundedModel u hu0 hu1 X ⟨5, by decide⟩ =
      ComplexRectInterval.singleton 24 := by rw [ArithCircuit.evalBoxNode_eq]; rfl
  have hv6 : erratum4Circuit.evalBoxNode rationalRoundedModel u hu0 hu1 X ⟨6, by decide⟩ =
      rationalRoundedModel.boxCMul u hu0 hu1 (ComplexRectInterval.singleton 24) S := by
    rw [ArithCircuit.evalBoxNode_eq,
      show erratum4Circuit.nodes ⟨6, by decide⟩ = .mul ⟨5, by decide⟩ ⟨4, by decide⟩ from rfl]
    dsimp only; rw [hv5, hv4]
  have hv7 : erratum4Circuit.evalBoxNode rationalRoundedModel u hu0 hu1 X ⟨7, by decide⟩ =
      ComplexRectInterval.singleton 1 := by rw [ArithCircuit.evalBoxNode_eq]; rfl
  have hv8 : erratum4Circuit.evalBoxNode rationalRoundedModel u hu0 hu1 X ⟨8, by decide⟩ =
      (ComplexRectInterval.singleton 1).add
        (rationalRoundedModel.boxCMul u hu0 hu1 (ComplexRectInterval.singleton 24) S) := by
    rw [ArithCircuit.evalBoxNode_eq,
      show erratum4Circuit.nodes ⟨8, by decide⟩ = .add ⟨7, by decide⟩ ⟨6, by decide⟩ from rfl]
    dsimp only; rw [rround_boxCAdd hu0 hu1, hv7, hv6]
  have hv9 : erratum4Circuit.evalBoxNode rationalRoundedModel u hu0 hu1 X ⟨9, by decide⟩ =
      rationalRoundedModel.boxCMul u hu0 hu1 S
        ((ComplexRectInterval.singleton 1).add
          (rationalRoundedModel.boxCMul u hu0 hu1 (ComplexRectInterval.singleton 24) S)) := by
    rw [ArithCircuit.evalBoxNode_eq,
      show erratum4Circuit.nodes ⟨9, by decide⟩ = .mul ⟨4, by decide⟩ ⟨8, by decide⟩ from rfl]
    dsimp only; rw [hv4, hv8]
  exact ⟨hv0, hv2, hv4, hv5, hv8, hv9⟩

private lemma rround_evalBox_zero {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (erratum4Circuit.specializeParam 0).evalBox rationalRoundedModel u hu0 hu1
        (singletonVecBox (fun _ : Fin 1 ↦ 0)) 0 = ComplexRectInterval.singleton 0 := by
  rw [ArithCircuit.evalBox_specializeParam, ArithCircuit.evalBox_apply,
    show erratum4Circuit.outputs 0 = ⟨9, by decide⟩ from rfl,
    show singletonVecBox (fun _ : Fin 1 ↦ 0) = fun _ ↦ ComplexRectInterval.singleton 0 from rfl,
    (rround_evalBoxNode_zero_t hu0 hu1 (ComplexRectInterval.singleton 0)).2.2.2.2.2,
    rround_boxCMul_zero_left hu0 hu1]

private lemma rround_evalJacBox_zero_sym {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {s : ℝ}
    (hs : 0 < s) :
    let α := 24 * s * (1 + roundMulEps u)
    have hα : 0 < α := by have := roundMulEps_pos u; positivity
    (erratum4Circuit.specializeParam 0).evalJacBox rationalRoundedModel u hu0 hu1
        (fun _ ↦ ⟨⟨-s, s, by linarith⟩, ⟨-s, s, by linarith⟩⟩) 0 0 =
      ⟨⟨1 - 2 * α, 1 + 2 * α, by linarith⟩, ⟨-(2 * α), 2 * α, by linarith⟩⟩ := by
  intro α hα
  rw [ArithCircuit.evalJacBox_specializeParam, ArithCircuit.evalParamJacBox_apply,
    ArithCircuit.evalBox_apply, ArithCircuit.partialCircuit_outputs,
    show erratum4Circuit.outputs 0 = ⟨9, by decide⟩ from rfl, Fin.succ_zero_eq_one]
  set S : ComplexRectInterval := ⟨⟨-s, s, by linarith⟩, ⟨-s, s, by linarith⟩⟩
  set Xb : Fin 2 → ComplexRectInterval := Fin.cons (ComplexRectInterval.singleton 0) (fun _ ↦ S)
  obtain ⟨hv0, hv2, hv4, hv5, hv8, _⟩ := rround_evalBoxNode_zero_t hu0 hu1 S
  have hmul24 : rationalRoundedModel.boxCMul u hu0 hu1 (ComplexRectInterval.singleton 24) S =
      ⟨⟨-α, α, by linarith⟩, ⟨-α, α, by linarith⟩⟩ := by
    ext <;> simp [S, α, rround_boxSub hu0 hu1, rround_mul_exact_zero_left hu0 hu1,
      roundBoxMul_sym_singleton_pos hu0 hu1 (by norm_num : (0 : ℝ) < 24) (by norm_num) hs]
  have hmulS24 : rationalRoundedModel.boxCMul u hu0 hu1 S (ComplexRectInterval.singleton 24) =
      ⟨⟨-α, α, by linarith⟩, ⟨-α, α, by linarith⟩⟩ := by
    ext <;> simp [S, α, rround_boxSub hu0 hu1, rround_mul_exact_zero_right hu0 hu1,
      roundBoxMul_comm, roundBoxMul_sym_singleton_pos hu0 hu1 (by norm_num : (0 : ℝ) < 24)
        (by norm_num) hs]
  have hd0 : (erratum4Circuit.partialCircuit 1).evalBoxNode rationalRoundedModel u hu0 hu1 Xb
      (erratum4Circuit.partialDerivIdx 1 ⟨0, by decide⟩) = ComplexRectInterval.singleton 0 := by
    rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
  have hd1 : (erratum4Circuit.partialCircuit 1).evalBoxNode rationalRoundedModel u hu0 hu1 Xb
      (erratum4Circuit.partialDerivIdx 1 ⟨1, by decide⟩) = ComplexRectInterval.singleton 1 := by
    rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
  have hd2 : (erratum4Circuit.partialCircuit 1).evalBoxNode rationalRoundedModel u hu0 hu1 Xb
      (erratum4Circuit.partialDerivIdx 1 ⟨2, by decide⟩) = ComplexRectInterval.singleton 0 := by
    rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
  have hd3 : (erratum4Circuit.partialCircuit 1).evalBoxNode rationalRoundedModel u hu0 hu1 Xb
      (erratum4Circuit.partialDerivIdx 1 ⟨3, by decide⟩) = ComplexRectInterval.singleton 0 := by
    rw [ArithCircuit.evalBoxNode_partialDerivIdx,
      show erratum4Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨0, by decide⟩ from rfl]
    dsimp only; rw [rround_boxCAdd hu0 hu1, hd2, hv0, hv2, hd0, rround_boxCMul_zero_left hu0 hu1,
      rround_boxCMul_zero_right hu0 hu1, singleton_zero_add]
  have hd4 : (erratum4Circuit.partialCircuit 1).evalBoxNode rationalRoundedModel u hu0 hu1 Xb
      (erratum4Circuit.partialDerivIdx 1 ⟨4, by decide⟩) = ComplexRectInterval.singleton 1 := by
    rw [ArithCircuit.evalBoxNode_partialDerivIdx,
      show erratum4Circuit.nodes ⟨4, by decide⟩ = .add ⟨1, by decide⟩ ⟨3, by decide⟩ from rfl]
    dsimp only; rw [rround_boxCAdd hu0 hu1, hd1, hd3, add_singleton_zero]
  have hd5 : (erratum4Circuit.partialCircuit 1).evalBoxNode rationalRoundedModel u hu0 hu1 Xb
      (erratum4Circuit.partialDerivIdx 1 ⟨5, by decide⟩) = ComplexRectInterval.singleton 0 := by
    rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
  have hd6 : (erratum4Circuit.partialCircuit 1).evalBoxNode rationalRoundedModel u hu0 hu1 Xb
      (erratum4Circuit.partialDerivIdx 1 ⟨6, by decide⟩) = ComplexRectInterval.singleton 24 := by
    rw [ArithCircuit.evalBoxNode_partialDerivIdx,
      show erratum4Circuit.nodes ⟨6, by decide⟩ = .mul ⟨5, by decide⟩ ⟨4, by decide⟩ from rfl]
    dsimp only; rw [rround_boxCAdd hu0 hu1, hd5, hv4, hv5, hd4, rround_boxCMul_zero_left hu0 hu1,
      rround_boxCMul_one_right hu0 hu1, singleton_zero_add]
  have hd7 : (erratum4Circuit.partialCircuit 1).evalBoxNode rationalRoundedModel u hu0 hu1 Xb
      (erratum4Circuit.partialDerivIdx 1 ⟨7, by decide⟩) = ComplexRectInterval.singleton 0 := by
    rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
  have hd8 : (erratum4Circuit.partialCircuit 1).evalBoxNode rationalRoundedModel u hu0 hu1 Xb
      (erratum4Circuit.partialDerivIdx 1 ⟨8, by decide⟩) = ComplexRectInterval.singleton 24 := by
    rw [ArithCircuit.evalBoxNode_partialDerivIdx,
      show erratum4Circuit.nodes ⟨8, by decide⟩ = .add ⟨7, by decide⟩ ⟨6, by decide⟩ from rfl]
    dsimp only; rw [rround_boxCAdd hu0 hu1, hd7, hd6, singleton_zero_add]
  rw [ArithCircuit.evalBoxNode_partialDerivIdx,
    show erratum4Circuit.nodes ⟨9, by decide⟩ = .mul ⟨4, by decide⟩ ⟨8, by decide⟩ from rfl]
  dsimp only
  rw [rround_boxCAdd hu0 hu1, hd4, hv8, hv4, hd8, rround_boxCMul_one_left hu0 hu1, hmul24,
    hmulS24]
  ext <;> simp <;> ring

private lemma erratum4_algoMBox_norm_rat {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {q : ℚ}
    (hq : 0 < (q : ℝ)) (hq1 : (q : ℝ) ≠ 1) :
    let F₀ := erratum4Circuit.specializeParam 0
    vecBoxNorm (algoMBox rationalRoundedModel u hu0 hu1
      (F₀.evalBox rationalRoundedModel u hu0 hu1)
      (F₀.evalJacBox rationalRoundedModel u hu0 hu1) (fun _ ↦ 0) (q : ℝ) 1) =
      96 * (q : ℝ) * (1 + roundMulEps u) ^ 3 := by
  intro F₀
  rw [vecBoxNorm_fin1, algoMBox_def, AdaptiveIntervalModel.boxVecAdd_apply,
    rround_boxCAdd hu0 hu1, AdaptiveIntervalModel.boxVecNeg_apply, boxVecSmulReal_apply,
    rationalRoundedModel_boxInvPos_rat u hu0 hu1 hq, rround_boxMatMulVec_one hu0 hu1,
    singletonMatBox_apply, rround_evalBox_zero hu0 hu1,
    show ((1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) = 1 from rfl,
    rround_boxCMul_one_left hu0 hu1, rround_boxSmulRealInterval_zero hu0 hu1,
    cbox_neg_singleton, neg_zero, singleton_zero_add, rround_boxMatMulVec_one hu0 hu1,
    boxMatSub_apply, rround_boxCSub hu0 hu1, idMatBox_apply, Matrix.one_apply_eq,
    rround_boxMatMul_one hu0 hu1, singletonMatBox_apply,
    show ((1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) = 1 from rfl,
    rround_boxCMul_one_left hu0 hu1]
  have hbox : centeredUnitVecBox rationalRoundedModel u hu0 hu1 (fun _ : Fin 1 ↦ 0) (q : ℝ) =
      fun _ ↦
        let s := (q : ℝ) * (1 + roundMulEps u)
        have hs : 0 < s := mul_pos hq (by linarith [roundMulEps_pos u])
        ⟨⟨-s, s, by linarith⟩, ⟨-s, s, by linarith⟩⟩ := by
    ext i
    · rw [Subsingleton.elim i 0, rround_centeredUnitVecBox_zero hu0 hu1 hq hq1]
    · rw [Subsingleton.elim i 0, rround_centeredUnitVecBox_zero hu0 hu1 hq hq1]
    · rw [Subsingleton.elim i 0, rround_centeredUnitVecBox_zero hu0 hu1 hq hq1]
    · rw [Subsingleton.elim i 0, rround_centeredUnitVecBox_zero hu0 hu1 hq hq1]
  have hs : 0 < (q : ℝ) * (1 + roundMulEps u) :=
    mul_pos hq (by linarith [roundMulEps_pos u])
  rw [hbox, rround_evalJacBox_zero_sym hu0 hu1 hs]
  set α := 24 * ((q : ℝ) * (1 + roundMulEps u)) * (1 + roundMulEps u)
  have hα : 0 < α := by have := roundMulEps_pos u; positivity
  have hsub : (ComplexRectInterval.singleton 1).sub
      ⟨⟨1 - 2 * α, 1 + 2 * α, by linarith⟩, ⟨-(2 * α), 2 * α, by linarith⟩⟩ =
      ⟨⟨-(2 * α), 2 * α, by linarith⟩, ⟨-(2 * α), 2 * α, by linarith⟩⟩ := by
    ext <;> simp
  rw [hsub, show (unitVecBox 1 0) = unitComplexBox from rfl, rround_symBox_mul_unit hu0 hu1
    (by linarith)]
  rw [complexBoxNorm_def, RealInterval.abs_hi_eq_max_abs]
  dsimp only
  have hpos : 0 ≤ 2 * (2 * α) * (1 + roundMulEps u) := by
    have := roundMulEps_pos u; positivity
  rw [abs_neg, abs_of_nonneg hpos, max_self, max_self]
  dsimp only [α]
  ring

private lemma erratum4_tangentVel_eq {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    erratumTangentVel erratum4Circuit rationalRoundedModel u hu0 hu1 0 (fun _ ↦ 0) 1 =
      fun _ ↦ 2 := by
  ext i
  rw [Subsingleton.elim i 0, erratumTangentVel_def, AdaptiveIntervalModel.boxVecMid_apply,
    AdaptiveIntervalModel.boxVecNeg_apply, rround_boxMatMulVec_one hu0 hu1,
    singletonMatBox_apply, show ((1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) = 1 from rfl,
    rround_boxCMul_one_left hu0 hu1]
  have hdot : (erratum4Circuit.partialCircuit 0).evalBox rationalRoundedModel u hu0 hu1
      (singletonVecBox (Fin.cons ((0 : ℝ) : ℂ) (fun _ ↦ 0))) 0 =
      ComplexRectInterval.singleton (-2) := by
    rw [ArithCircuit.evalBox_apply, ArithCircuit.partialCircuit_outputs,
      show erratum4Circuit.outputs 0 = ⟨9, by decide⟩ from rfl]
    set X0 := singletonVecBox (Fin.cons ((0 : ℝ) : ℂ) (fun _ : Fin 1 ↦ 0))
    have hX0 : X0 = Fin.cons (ComplexRectInterval.singleton 0)
        (fun _ ↦ ComplexRectInterval.singleton 0) := by
      funext j; fin_cases j <;> rfl
    rw [hX0]
    set Xc : Fin 2 → ComplexRectInterval :=
      Fin.cons (ComplexRectInterval.singleton 0) (fun _ ↦ ComplexRectInterval.singleton 0)
    obtain ⟨hv0, hv2, hv4, _, hv8, _⟩ :=
      rround_evalBoxNode_zero_t hu0 hu1 (ComplexRectInterval.singleton 0)
    have hv8' : erratum4Circuit.evalBoxNode rationalRoundedModel u hu0 hu1 Xc ⟨8, by decide⟩ =
        ComplexRectInterval.singleton 1 := by
      rw [hv8, rround_boxCMul_zero_right hu0 hu1, add_singleton_zero]
    have hd0 : (erratum4Circuit.partialCircuit 0).evalBoxNode rationalRoundedModel u hu0 hu1 Xc
        (erratum4Circuit.partialDerivIdx 0 ⟨0, by decide⟩) = ComplexRectInterval.singleton 1 := by
      rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
    have hd1 : (erratum4Circuit.partialCircuit 0).evalBoxNode rationalRoundedModel u hu0 hu1 Xc
        (erratum4Circuit.partialDerivIdx 0 ⟨1, by decide⟩) = ComplexRectInterval.singleton 0 := by
      rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
    have hd2 : (erratum4Circuit.partialCircuit 0).evalBoxNode rationalRoundedModel u hu0 hu1 Xc
        (erratum4Circuit.partialDerivIdx 0 ⟨2, by decide⟩) = ComplexRectInterval.singleton 0 := by
      rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
    have hd3 : (erratum4Circuit.partialCircuit 0).evalBoxNode rationalRoundedModel u hu0 hu1 Xc
        (erratum4Circuit.partialDerivIdx 0 ⟨3, by decide⟩) =
        ComplexRectInterval.singleton (-2) := by
      rw [ArithCircuit.evalBoxNode_partialDerivIdx,
        show erratum4Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨0, by decide⟩ from rfl]
      dsimp only
      rw [rround_boxCAdd hu0 hu1, hd2, hv0, hv2, hd0, rround_boxCMul_zero_left hu0 hu1,
        rround_boxCMul_one_right hu0 hu1, singleton_zero_add]
    have hd4 : (erratum4Circuit.partialCircuit 0).evalBoxNode rationalRoundedModel u hu0 hu1 Xc
        (erratum4Circuit.partialDerivIdx 0 ⟨4, by decide⟩) =
        ComplexRectInterval.singleton (-2) := by
      rw [ArithCircuit.evalBoxNode_partialDerivIdx,
        show erratum4Circuit.nodes ⟨4, by decide⟩ = .add ⟨1, by decide⟩ ⟨3, by decide⟩ from rfl]
      dsimp only; rw [rround_boxCAdd hu0 hu1, hd1, hd3, singleton_zero_add]
    rw [ArithCircuit.evalBoxNode_partialDerivIdx,
      show erratum4Circuit.nodes ⟨9, by decide⟩ = .mul ⟨4, by decide⟩ ⟨8, by decide⟩ from rfl]
    dsimp only; rw [rround_boxCAdd hu0 hu1, hd4, hv8', hv4, rround_boxCMul_one_right hu0 hu1,
      rround_boxCMul_zero_left hu0 hu1, add_singleton_zero]
  rw [hdot, cbox_neg_singleton, neg_neg]
  change rationalRoundedModel.boxCMid u hu0 hu1 (ComplexRectInterval.singleton 2) = 2
  apply Complex.ext <;> simp

private lemma erratum4_K_norm {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {h : ℝ} (hh : 0 ≤ h) :
    vecBoxNorm (erratumOrder2KBox erratum4Circuit rationalRoundedModel u hu0 hu1
      0 (fun _ ↦ 0) (fun _ ↦ 2) (1 / 1024) 1 h hh h hh) =
      96 * (1 / 1024 : ℝ) * (1 + roundMulEps u) ^ 3 := by
  rw [vecBoxNorm_fin1, erratumOrder2KBox_def]; dsimp only
  set I : RealInterval := ⟨0, h, hh⟩
  set tTM := tmAffine (ComplexRectInterval.singleton ((0 : ℝ) : ℂ))
    (ComplexRectInterval.singleton 1)
  set xTM : Fin 1 → Fin 4 → ComplexRectInterval :=
    fun _ ↦ tmAffine (ComplexRectInterval.singleton 0) (ComplexRectInterval.singleton 2)
  set xbBox := centeredUnitVecBox rationalRoundedModel u hu0 hu1 (fun _ ↦ 0) (1 / 1024)
  set xbTM : Fin 1 → Fin 4 → ComplexRectInterval :=
    fun i ↦ tmAffine (xbBox i) (ComplexRectInterval.singleton 2)
  have hval0 : erratumEvalTMNodeAux rationalRoundedModel u hu0 hu1 I (Fin.cons tTM xTM)
      erratum4Circuit.nodes 0 (by decide) = tTM := by
    rw [erratumEvalTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨0, by decide⟩ = .input 0 from rfl]; rfl
  have hval1 : erratumEvalTMNodeAux rationalRoundedModel u hu0 hu1 I (Fin.cons tTM xTM)
      erratum4Circuit.nodes 1 (by decide) =
      tmAffine (ComplexRectInterval.singleton 0) (ComplexRectInterval.singleton 2) := by
    rw [erratumEvalTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨1, by decide⟩ = .input 1 from rfl]; rfl
  have hval2 : erratumEvalTMNodeAux rationalRoundedModel u hu0 hu1 I (Fin.cons tTM xTM)
      erratum4Circuit.nodes 2 (by decide) = tmConst (ComplexRectInterval.singleton (-2)) := by
    rw [erratumEvalTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨2, by decide⟩ = .const (-2 : ℂ) from rfl]
  have hval3 : erratumEvalTMNodeAux rationalRoundedModel u hu0 hu1 I (Fin.cons tTM xTM)
      erratum4Circuit.nodes 3 (by decide) =
      tmAffine (ComplexRectInterval.singleton 0) (ComplexRectInterval.singleton (-2)) := by
    rw [erratumEvalTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨0, by decide⟩ from rfl]
    dsimp only
    rw [hval2, hval0, rround_tmMul_const_affine hu0 hu1, Complex.ofReal_zero,
      rround_boxCMul_zero_right hu0 hu1, rround_boxCMul_one_right hu0 hu1]
  have hval4 : erratumEvalTMNodeAux rationalRoundedModel u hu0 hu1 I (Fin.cons tTM xTM)
      erratum4Circuit.nodes 4 (by decide) = tmConst (ComplexRectInterval.singleton 0) := by
    rw [erratumEvalTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨4, by decide⟩ = .add ⟨1, by decide⟩ ⟨3, by decide⟩ from rfl]
    dsimp only; rw [hval1, hval3, rround_tmAdd_affine hu0 hu1, singleton_add_singleton,
      singleton_add_singleton, add_zero, show (2 + -2 : ℂ) = 0 from by ring,
      ← tmConst_eq_tmAffine]
  have hval : erratumEvalCircuitTM erratum4Circuit rationalRoundedModel u hu0 hu1 I
      (Fin.cons tTM xTM) 0 = tmConst (ComplexRectInterval.singleton 0) := by
    rw [erratumEvalCircuitTM_apply]
    change erratumEvalTMNodeAux rationalRoundedModel u hu0 hu1 I (Fin.cons tTM xTM)
        erratum4Circuit.nodes 9 (by decide) = _
    rw [erratumEvalTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨9, by decide⟩ = .mul ⟨4, by decide⟩ ⟨8, by decide⟩ from rfl]
    dsimp only
    have hval8 : erratumEvalTMNodeAux rationalRoundedModel u hu0 hu1 I (Fin.cons tTM xTM)
        erratum4Circuit.nodes 8 (by decide) =
        tmConst (ComplexRectInterval.singleton 1) := by
      have hv5 : erratumEvalTMNodeAux rationalRoundedModel u hu0 hu1 I (Fin.cons tTM xTM)
          erratum4Circuit.nodes 5 (by decide) = tmConst (ComplexRectInterval.singleton 24) := by
        rw [erratumEvalTMNodeAux_eq,
          show erratum4Circuit.nodes ⟨5, by decide⟩ = .const (24 : ℂ) from rfl]
      have hv6 : erratumEvalTMNodeAux rationalRoundedModel u hu0 hu1 I (Fin.cons tTM xTM)
          erratum4Circuit.nodes 6 (by decide) = tmConst (ComplexRectInterval.singleton 0) := by
        rw [erratumEvalTMNodeAux_eq,
          show erratum4Circuit.nodes ⟨6, by decide⟩ = .mul ⟨5, by decide⟩ ⟨4, by decide⟩ from rfl]
        dsimp only; rw [hv5, hval4, rround_tmMul_const_const hu0 hu1,
          rround_boxCMul_zero_right hu0 hu1]
      have hv7 : erratumEvalTMNodeAux rationalRoundedModel u hu0 hu1 I (Fin.cons tTM xTM)
          erratum4Circuit.nodes 7 (by decide) = tmConst (ComplexRectInterval.singleton 1) := by
        rw [erratumEvalTMNodeAux_eq,
          show erratum4Circuit.nodes ⟨7, by decide⟩ = .const (1 : ℂ) from rfl]
      rw [erratumEvalTMNodeAux_eq,
        show erratum4Circuit.nodes ⟨8, by decide⟩ = .add ⟨7, by decide⟩ ⟨6, by decide⟩ from rfl]
      dsimp only; rw [hv7, hv6, rround_tmAdd_const hu0 hu1, add_singleton_zero]
    rw [hval4, hval8, rround_tmMul_const_const hu0 hu1, rround_boxCMul_zero_left hu0 hu1]
  have hxb : xbBox 0 =
      ⟨⟨-(1 / 1024 * (1 + roundMulEps u)), 1 / 1024 * (1 + roundMulEps u), by
        have := roundMulEps_pos u; linarith⟩,
       ⟨-(1 / 1024 * (1 + roundMulEps u)), 1 / 1024 * (1 + roundMulEps u), by
        have := roundMulEps_pos u; linarith⟩⟩ :=
    rround_centeredUnitVecBox_zero hu0 hu1 (by norm_num) (by norm_num)
  set s := 1 / 1024 * (1 + roundMulEps u)
  have hs : 0 < s := mul_pos (by norm_num) (by linarith [roundMulEps_pos u])
  set S : ComplexRectInterval := ⟨⟨-s, s, by linarith⟩, ⟨-s, s, by linarith⟩⟩
  set α := 24 * s * (1 + roundMulEps u)
  have hα : 0 < α := by have := roundMulEps_pos u; positivity
  have hmul24S : rationalRoundedModel.boxCMul u hu0 hu1 (ComplexRectInterval.singleton 24) S =
      ⟨⟨-α, α, by linarith⟩, ⟨-α, α, by linarith⟩⟩ := by
    ext <;> simp [S, α, rround_boxSub hu0 hu1, rround_mul_exact_zero_left hu0 hu1,
      roundBoxMul_sym_singleton_pos hu0 hu1 (by norm_num : (0 : ℝ) < 24) (by norm_num) hs]
  have hmulS24 : rationalRoundedModel.boxCMul u hu0 hu1 S (ComplexRectInterval.singleton 24) =
      ⟨⟨-α, α, by linarith⟩, ⟨-α, α, by linarith⟩⟩ := by
    ext <;> simp [S, α, rround_boxSub hu0 hu1, rround_mul_exact_zero_right hu0 hu1,
      roundBoxMul_comm, roundBoxMul_sym_singleton_pos hu0 hu1 (by norm_num : (0 : ℝ) < 24)
        (by norm_num) hs]
  have hjb0 : erratumEvalTMNodeAux rationalRoundedModel u hu0 hu1 I (Fin.cons tTM xbTM)
      erratum4Circuit.nodes 0 (by decide) = tTM := by
    rw [erratumEvalTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨0, by decide⟩ = .input 0 from rfl]; rfl
  have hjb1 : erratumEvalTMNodeAux rationalRoundedModel u hu0 hu1 I (Fin.cons tTM xbTM)
      erratum4Circuit.nodes 1 (by decide) = tmAffine S (ComplexRectInterval.singleton 2) := by
    rw [erratumEvalTMNodeAux_eq, show erratum4Circuit.nodes ⟨1, by decide⟩ = .input 1 from rfl]
    change xbTM 0 = _; dsimp only [xbTM]; rw [hxb]
  have hjb2 : erratumEvalTMNodeAux rationalRoundedModel u hu0 hu1 I (Fin.cons tTM xbTM)
      erratum4Circuit.nodes 2 (by decide) = tmConst (ComplexRectInterval.singleton (-2)) := by
    rw [erratumEvalTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨2, by decide⟩ = .const (-2 : ℂ) from rfl]
  have hjb3 : erratumEvalTMNodeAux rationalRoundedModel u hu0 hu1 I (Fin.cons tTM xbTM)
      erratum4Circuit.nodes 3 (by decide) =
      tmAffine (ComplexRectInterval.singleton 0) (ComplexRectInterval.singleton (-2)) := by
    rw [erratumEvalTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨0, by decide⟩ from rfl]
    dsimp only
    rw [hjb2, hjb0, rround_tmMul_const_affine hu0 hu1, Complex.ofReal_zero,
      rround_boxCMul_zero_right hu0 hu1, rround_boxCMul_one_right hu0 hu1]
  have hjb4 : erratumEvalTMNodeAux rationalRoundedModel u hu0 hu1 I (Fin.cons tTM xbTM)
      erratum4Circuit.nodes 4 (by decide) = tmConst S := by
    rw [erratumEvalTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨4, by decide⟩ = .add ⟨1, by decide⟩ ⟨3, by decide⟩ from rfl]
    dsimp only; rw [hjb1, hjb3, rround_tmAdd_affine hu0 hu1, add_singleton_zero,
      singleton_add_singleton, show (2 + -2 : ℂ) = 0 from by ring, ← tmConst_eq_tmAffine]
  have hjb5 : erratumEvalTMNodeAux rationalRoundedModel u hu0 hu1 I (Fin.cons tTM xbTM)
      erratum4Circuit.nodes 5 (by decide) = tmConst (ComplexRectInterval.singleton 24) := by
    rw [erratumEvalTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨5, by decide⟩ = .const (24 : ℂ) from rfl]
  have hjb6 : erratumEvalTMNodeAux rationalRoundedModel u hu0 hu1 I (Fin.cons tTM xbTM)
      erratum4Circuit.nodes 6 (by decide) =
      tmConst ⟨⟨-α, α, by linarith⟩, ⟨-α, α, by linarith⟩⟩ := by
    rw [erratumEvalTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨6, by decide⟩ = .mul ⟨5, by decide⟩ ⟨4, by decide⟩ from rfl]
    dsimp only; rw [hjb5, hjb4, rround_tmMul_const_const hu0 hu1, hmul24S]
  have hjb7 : erratumEvalTMNodeAux rationalRoundedModel u hu0 hu1 I (Fin.cons tTM xbTM)
      erratum4Circuit.nodes 7 (by decide) = tmConst (ComplexRectInterval.singleton 1) := by
    rw [erratumEvalTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨7, by decide⟩ = .const (1 : ℂ) from rfl]
  have hjb8 : erratumEvalTMNodeAux rationalRoundedModel u hu0 hu1 I (Fin.cons tTM xbTM)
      erratum4Circuit.nodes 8 (by decide) =
      tmConst ⟨⟨1 - α, 1 + α, by linarith⟩, ⟨-α, α, by linarith⟩⟩ := by
    rw [erratumEvalTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨8, by decide⟩ = .add ⟨7, by decide⟩ ⟨6, by decide⟩ from rfl]
    dsimp only; rw [hjb7, hjb6, rround_tmAdd_const hu0 hu1]
    congr 1; ext <;> simp [sub_eq_add_neg]
  have hjd0 : erratumEvalJacTMNodeAux rationalRoundedModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
      erratum4Circuit.nodes 0 (by decide) = tmConst (ComplexRectInterval.singleton 0) := by
    rw [erratumEvalJacTMNodeAux_eq, show erratum4Circuit.nodes ⟨0, by decide⟩ = .input 0 from rfl]
    rfl
  have hjd1 : erratumEvalJacTMNodeAux rationalRoundedModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
      erratum4Circuit.nodes 1 (by decide) = tmConst (ComplexRectInterval.singleton 1) := by
    rw [erratumEvalJacTMNodeAux_eq, show erratum4Circuit.nodes ⟨1, by decide⟩ = .input 1 from rfl]
    rfl
  have hjd2 : erratumEvalJacTMNodeAux rationalRoundedModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
      erratum4Circuit.nodes 2 (by decide) = tmConst (ComplexRectInterval.singleton 0) := by
    rw [erratumEvalJacTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨2, by decide⟩ = .const (-2 : ℂ) from rfl]
  have hjd3 : erratumEvalJacTMNodeAux rationalRoundedModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
      erratum4Circuit.nodes 3 (by decide) = tmConst (ComplexRectInterval.singleton 0) := by
    rw [erratumEvalJacTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨0, by decide⟩ from rfl]
    dsimp only
    rw [hjd2, hjb0, hjb2, hjd0, rround_tmMul_const_affine hu0 hu1, Complex.ofReal_zero]
    simp only [rround_boxCMul_zero_left hu0 hu1]
    rw [← tmConst_eq_tmAffine, rround_tmMul_const_const hu0 hu1,
      rround_boxCMul_zero_right hu0 hu1, rround_tmAdd_const hu0 hu1, singleton_zero_add]
  have hjd4 : erratumEvalJacTMNodeAux rationalRoundedModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
      erratum4Circuit.nodes 4 (by decide) = tmConst (ComplexRectInterval.singleton 1) := by
    rw [erratumEvalJacTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨4, by decide⟩ = .add ⟨1, by decide⟩ ⟨3, by decide⟩ from rfl]
    dsimp only; rw [hjd1, hjd3, rround_tmAdd_const hu0 hu1, add_singleton_zero]
  have hjd5 : erratumEvalJacTMNodeAux rationalRoundedModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
      erratum4Circuit.nodes 5 (by decide) = tmConst (ComplexRectInterval.singleton 0) := by
    rw [erratumEvalJacTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨5, by decide⟩ = .const (24 : ℂ) from rfl]
  have hjd6 : erratumEvalJacTMNodeAux rationalRoundedModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
      erratum4Circuit.nodes 6 (by decide) = tmConst (ComplexRectInterval.singleton 24) := by
    rw [erratumEvalJacTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨6, by decide⟩ = .mul ⟨5, by decide⟩ ⟨4, by decide⟩ from rfl]
    dsimp only; rw [hjd5, hjb4, hjb5, hjd4, rround_tmMul_const_const hu0 hu1,
      rround_tmMul_const_const hu0 hu1, rround_boxCMul_zero_left hu0 hu1,
      rround_boxCMul_one_right hu0 hu1, rround_tmAdd_const hu0 hu1, singleton_zero_add]
  have hjd7 : erratumEvalJacTMNodeAux rationalRoundedModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
      erratum4Circuit.nodes 7 (by decide) = tmConst (ComplexRectInterval.singleton 0) := by
    rw [erratumEvalJacTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨7, by decide⟩ = .const (1 : ℂ) from rfl]
  have hjd8 : erratumEvalJacTMNodeAux rationalRoundedModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
      erratum4Circuit.nodes 8 (by decide) = tmConst (ComplexRectInterval.singleton 24) := by
    rw [erratumEvalJacTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨8, by decide⟩ = .add ⟨7, by decide⟩ ⟨6, by decide⟩ from rfl]
    dsimp only; rw [hjd7, hjd6, rround_tmAdd_const hu0 hu1, singleton_zero_add]
  have hjac : erratumEvalJacTMNodeAux rationalRoundedModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
      erratum4Circuit.nodes 9 (by decide) =
      tmConst ⟨⟨1 - 2 * α, 1 + 2 * α, by linarith⟩, ⟨-(2 * α), 2 * α, by linarith⟩⟩ := by
    rw [erratumEvalJacTMNodeAux_eq,
      show erratum4Circuit.nodes ⟨9, by decide⟩ = .mul ⟨4, by decide⟩ ⟨8, by decide⟩ from rfl]
    dsimp only
    rw [hjd4, hjb8, hjb4, hjd8, rround_tmMul_const_const hu0 hu1,
      rround_tmMul_const_const hu0 hu1, rround_boxCMul_one_left hu0 hu1, hmulS24,
      rround_tmAdd_const hu0 hu1]
    congr 1; ext <;> simp <;> ring
  rw [rround_tmSum_one hu0 hu1, rround_tmSum_one hu0 hu1, rround_tmSum_one hu0 hu1,
    Matrix.one_apply_eq, hval, Fin.succ_zero_eq_one]
  change complexBoxNorm (tmEval rationalRoundedModel u hu0 hu1 I
    (tmAdd rationalRoundedModel u hu0 hu1
      (tmNeg (tmSmulReal rationalRoundedModel u hu0 hu1
        (rationalRoundedModel.boxInvPos u hu0 hu1 (1 / 1024))
        (tmMul rationalRoundedModel u hu0 hu1 I (tmConst (ComplexRectInterval.singleton 1))
          (tmConst (ComplexRectInterval.singleton 0)))))
      (tmMul rationalRoundedModel u hu0 hu1 I
        (tmSub rationalRoundedModel u hu0 hu1 (tmConst (idMatBox 1 0 0))
          (tmMul rationalRoundedModel u hu0 hu1 I (tmConst (ComplexRectInterval.singleton 1))
            (erratumEvalJacTMNodeAux rationalRoundedModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
              erratum4Circuit.nodes 9 (by decide))))
        (tmConst unitComplexBox)))) = _
  rw [hjac, rround_tmMul_const_const hu0 hu1, rround_boxCMul_zero_right hu0 hu1,
    rround_tmSmulReal_const hu0 hu1, rround_boxSmulRealInterval_zero hu0 hu1, rround_tmNeg_const,
    cbox_neg_singleton, neg_zero, rround_tmMul_const_const hu0 hu1,
    rround_boxCMul_one_left hu0 hu1,
    show idMatBox 1 0 0 = ComplexRectInterval.singleton 1 from by simp,
    rround_tmSub_const hu0 hu1,
    show ((ComplexRectInterval.singleton 1).sub
        ⟨⟨1 - 2 * α, 1 + 2 * α, by linarith⟩, ⟨-(2 * α), 2 * α, by linarith⟩⟩) =
        ⟨⟨-(2 * α), 2 * α, by linarith⟩, ⟨-(2 * α), 2 * α, by linarith⟩⟩ from by
      ext <;> simp,
    rround_tmMul_const_const hu0 hu1, rround_symBox_mul_unit hu0 hu1 (by linarith),
    rround_tmAdd_const hu0 hu1, singleton_zero_add, rround_tmEval_const hu0 hu1]
  rw [complexBoxNorm_def, RealInterval.abs_hi_eq_max_abs]
  dsimp only
  have hpos : 0 ≤ 2 * (2 * α) * (1 + roundMulEps u) := by
    have := roundMulEps_pos u; positivity
  rw [abs_neg, abs_of_nonneg hpos, max_self, max_self]
  dsimp only [α, s]
  ring

/-- **Erratum 4 (`\label{algo:track:fast}`, `path-continuation.tex:1243`):**
In `rationalRoundedModel` at working precision `u = 1 / 256`, on `erratum4Circuit`
($F_t(z) = (z - 2t)(1 + 24(z - 2t))$) starting at `(t, x₀, r, A) = (0, 0, 1/1024, 1)` with step
`h = 5/8`:
1. `1 ∈ maximalInterval erratum4Circuit.toMvPolynomial 0` (`= Set.univ`, exact branch $Z_t = 2t$);
2. `(x₀, r, A)` passes `algoM` with tolerance `1 / 8` (and fails at `2 * r = 1 / 512`, so `refine`
   returns `(x₀, r, A)` unchanged) and has exact tangent velocity `v = 2`;
3. The order-2 Taylor-model check satisfies `vecBoxNorm (erratumOrder2KBox ...) ≤ 7 / 8`, and the
   exact predictor point
   `(evalPolyPredictor (linearPredictorCoeffs 2 x₀ v) h, r, A) = (5 / 4, r, A)`
   IS a `(7 / 8)`-Moore box for $F_h$;
4. Yet the Line 1243 midpoint update `x₁ := erratumPredictorMid ... x₀ v h` equals
   `5 / 4 - 5 / 2052 = 640 / 513`, which exits the Moore box and is **not** a `ρ`-Moore box for
   $F_h$ for **any** `ρ : ℝ`. -/
theorem erratum_algo_track_fast_line1243 :
    let u : ℝ := 1 / 256
    have hu0 : 0 < u := by norm_num
    have hu1 : u < 1 := by norm_num
    let x₀ : Fin 1 → ℂ := fun _ ↦ 0
    let r : ℝ := 1 / 1024
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1
    let h : ℝ := 5 / 8
    have hh : 0 ≤ h := by norm_num
    let F₀ := erratum4Circuit.specializeParam 0
    let v : Fin 1 → ℂ :=
      erratumTangentVel erratum4Circuit rationalRoundedModel u hu0 hu1 0 x₀ A
    let x_pred : Fin 1 → ℂ := evalPolyPredictor (linearPredictorCoeffs 2 x₀ v) h
    let x₁ : Fin 1 → ℂ := erratumPredictorMid rationalRoundedModel u hu0 hu1 x₀ v h
    (1 : ℝ) ∈ maximalInterval erratum4Circuit.toMvPolynomial 0 ∧
      algoM rationalRoundedModel u hu0 hu1
        (F₀.evalBox rationalRoundedModel u hu0 hu1)
        (F₀.evalJacBox rationalRoundedModel u hu0 hu1) x₀ r A (1 / 8) = true ∧
      algoM rationalRoundedModel u hu0 hu1
        (F₀.evalBox rationalRoundedModel u hu0 hu1)
        (F₀.evalJacBox rationalRoundedModel u hu0 hu1) x₀ (2 * r) A (1 / 8) = false ∧
      v = (fun _ ↦ 2) ∧
      vecBoxNorm (erratumOrder2KBox erratum4Circuit rationalRoundedModel u hu0 hu1
        0 x₀ v r A h hh h hh) ≤ 7 / 8 ∧
      IsMooreBox (polyMap erratum4Circuit.toMvPolynomial h)
        (polyJac erratum4Circuit.toMvPolynomial h) (7 / 8) x_pred r A ∧
      x₁ = (fun _ ↦ ((5 / 4 - 5 / 2052 : ℚ) : ℂ)) ∧
      ∀ ρ : ℝ, ¬ IsMooreBox (polyMap erratum4Circuit.toMvPolynomial h)
        (polyJac erratum4Circuit.toMvPolynomial h) ρ x₁ r A := by
  intro u hu0 hu1 x₀ r A h hh F₀ v x_pred x₁
  have h1_mem : (1 : ℝ) ∈ maximalInterval erratum4Circuit.toMvPolynomial 0 := by
    rw [maximalInterval_erratum4Circuit]; exact Set.mem_univ 1
  have hM_true : algoM rationalRoundedModel u hu0 hu1
      (F₀.evalBox rationalRoundedModel u hu0 hu1)
      (F₀.evalJacBox rationalRoundedModel u hu0 hu1) x₀ r A (1 / 8) = true := by
    rw [algoM_eq_true_iff]
    have hrq : r = ((1 / 1024 : ℚ) : ℝ) := by norm_num [r]
    rw [hrq, show x₀ = fun _ ↦ 0 from rfl, show A = 1 from rfl,
      erratum4_algoMBox_norm_rat hu0 hu1 (q := 1 / 1024) (by norm_num) (by norm_num)]
    have hu_eq : u = (1 / 256 : ℝ) := rfl
    rw [hu_eq, roundMulEps_one_div_256]
    norm_num
  have hM_false : algoM rationalRoundedModel u hu0 hu1
      (F₀.evalBox rationalRoundedModel u hu0 hu1)
      (F₀.evalJacBox rationalRoundedModel u hu0 hu1) x₀ (2 * r) A (1 / 8) = false := by
    rw [Bool.eq_false_iff, ne_eq, algoM_eq_true_iff, not_le]
    have hrq : 2 * r = ((1 / 512 : ℚ) : ℝ) := by norm_num [r]
    rw [hrq, show x₀ = fun _ ↦ 0 from rfl, show A = 1 from rfl,
      erratum4_algoMBox_norm_rat hu0 hu1 (q := 1 / 512) (by norm_num) (by norm_num)]
    have hu_eq : u = (1 / 256 : ℝ) := rfl
    rw [hu_eq, roundMulEps_one_div_256]
    norm_num
  have hv : v = fun _ ↦ 2 := erratum4_tangentVel_eq hu0 hu1
  have hK : vecBoxNorm (erratumOrder2KBox erratum4Circuit rationalRoundedModel u hu0 hu1
      0 x₀ v r A h hh h hh) ≤ 7 / 8 := by
    rw [show x₀ = fun _ ↦ 0 from rfl, hv, show r = (1 / 1024 : ℝ) from rfl,
      show A = 1 from rfl, erratum4_K_norm hu0 hu1 hh]
    have hu_eq : u = (1 / 256 : ℝ) := rfl
    rw [hu_eq, roundMulEps_one_div_256]
    norm_num
  have hx_pred : x_pred = fun _ ↦ ((5 / 4 : ℝ) : ℂ) := by
    ext i
    rw [Subsingleton.elim i 0]
    dsimp only [x_pred]
    rw [evalPolyPredictor_linearPredictorCoeffs]
    simp [x₀, hv, h]
    norm_num
  have hmoore_pred : IsMooreBox (polyMap erratum4Circuit.toMvPolynomial h)
      (polyJac erratum4Circuit.toMvPolynomial h) (7 / 8) x_pred r A := by
    rw [IsMooreBox_def]
    refine ⟨by norm_num, by norm_num, by norm_num [r], fun u₀ v₀ hu₀ hv₀ ↦ ?_⟩
    rw [realInfNorm_le_iff (by norm_num)]
    intro i
    rw [Subsingleton.elim i 0]
    set wPt : Fin 1 → ℂ :=
      -((r⁻¹ : ℂ) • (A *ᵥ polyMap erratum4Circuit.toMvPolynomial h x_pred)) +
        (1 - A * polyJac erratum4Circuit.toMvPolynomial h (x_pred + (r : ℂ) • u₀)) *ᵥ v₀
    have hpt : wPt 0 = -((48 / 1024 : ℂ) * u₀ 0 * v₀ 0) := by
      dsimp only [wPt]
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_one, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply,
        erratum4_polyMap, erratum4_polyJac, hx_pred, h, r, A, smul_eq_mul]
      rw [show ((1 / 1024 : ℝ) : ℂ)⁻¹ = (1024 : ℂ) from by norm_num]
      push_cast
      ring
    change |(wPt 0).re| ≤ 7 / 8 ∧ |(wPt 0).im| ≤ 7 / 8
    rw [hpt]
    have hure := abs_re_le_realInfNorm u₀ 0
    have huim := abs_im_le_realInfNorm u₀ 0
    have hvre := abs_re_le_realInfNorm v₀ 0
    have hvim := abs_im_le_realInfNorm v₀ 0
    have hre_uv : |(u₀ 0 * v₀ 0).re| ≤ 2 := by
      rw [Complex.mul_re]
      calc |(u₀ 0).re * (v₀ 0).re - (u₀ 0).im * (v₀ 0).im|
          ≤ |(u₀ 0).re * (v₀ 0).re| + |(u₀ 0).im * (v₀ 0).im| := abs_sub _ _
        _ = |(u₀ 0).re| * |(v₀ 0).re| + |(u₀ 0).im| * |(v₀ 0).im| := by simp [abs_mul]
        _ ≤ 1 * 1 + 1 * 1 := by gcongr <;> linarith
        _ = 2 := by norm_num
    have him_uv : |(u₀ 0 * v₀ 0).im| ≤ 2 := by
      rw [Complex.mul_im]
      calc |(u₀ 0).re * (v₀ 0).im + (u₀ 0).im * (v₀ 0).re|
          ≤ |(u₀ 0).re * (v₀ 0).im| + |(u₀ 0).im * (v₀ 0).re| := abs_add_le _ _
        _ = |(u₀ 0).re| * |(v₀ 0).im| + |(u₀ 0).im| * |(v₀ 0).re| := by simp [abs_mul]
        _ ≤ 1 * 1 + 1 * 1 := by gcongr <;> linarith
        _ = 2 := by norm_num
    have hmul_re : (-((48 / 1024 : ℂ) * u₀ 0 * v₀ 0)).re = -(48 / 1024) * (u₀ 0 * v₀ 0).re := by
      rw [mul_assoc]; simp
    have hmul_im : (-((48 / 1024 : ℂ) * u₀ 0 * v₀ 0)).im = -(48 / 1024) * (u₀ 0 * v₀ 0).im := by
      rw [mul_assoc]; simp
    constructor
    · rw [hmul_re, abs_mul, abs_neg, abs_of_pos (by norm_num)]
      linarith
    · rw [hmul_im, abs_mul, abs_neg, abs_of_pos (by norm_num)]
      linarith
  have hx1 : x₁ = fun _ ↦ ((5 / 4 - 5 / 2052 : ℚ) : ℂ) := by
    ext i
    rw [Subsingleton.elim i 0, show x₁ =
      erratumPredictorMid rationalRoundedModel u hu0 hu1 x₀ v h from rfl,
      erratumPredictorMid_def, AdaptiveIntervalModel.boxVecMid_apply,
      AdaptiveIntervalModel.boxVecAdd_apply, rround_boxCAdd hu0 hu1, boxVecSmulReal_apply,
      singletonVecBox_apply, singletonVecBox_apply, hv, show x₀ = fun _ ↦ 0 from rfl]
    change rationalRoundedModel.boxCMid u hu0 hu1
      ((ComplexRectInterval.singleton 0).add
        ⟨roundBoxMul u hu0 hu1 (RealInterval.singleton h) (RealInterval.singleton 2),
         roundBoxMul u hu0 hu1 (RealInterval.singleton h) (RealInterval.singleton 0)⟩) = _
    have hne : ¬ (isExactMulFactor (RealInterval.singleton h) ∨
        isExactMulFactor (RealInterval.singleton 2)) := by
      rintro (h' | h')
      · exact singleton_ne_exact (by norm_num [h]) (by norm_num [h]) (by norm_num [h]) h'
      · exact singleton_ne_exact (by norm_num) (by norm_num) (by norm_num) h'
    have hmul_h2 : roundBoxMul u hu0 hu1 (RealInterval.singleton h) (RealInterval.singleton 2) =
        ⟨5 / 4 - 5 / 2052, 5 / 4 + 5 / 2052, by norm_num⟩ := by
      rw [roundBoxMul_of_not_exact hu0 hu1 hne]
      have hm : (RealInterval.singleton h).mul (RealInterval.singleton 2) =
          RealInterval.singleton (5 / 4) := by
        rw [real_singleton_mul_singleton]; dsimp only [h]; norm_num
      have habs1 : (RealInterval.singleton h).abs.hi = 5 / 8 := by
        rw [RealInterval.abs_hi]; simp [h]; norm_num
      have habs2 : (RealInterval.singleton (2 : ℝ)).abs.hi = 2 := by
        rw [RealInterval.abs_hi]; simp
      have hu_eq : u = (1 / 256 : ℝ) := rfl
      ext <;> dsimp only <;> rw [hm, habs1, habs2, hu_eq, roundMulEps_one_div_256] <;> norm_num
    rw [rround_mul_exact_zero_right hu0 hu1, hmul_h2]
    apply Complex.ext
    · change (rationalRoundedModel.boxMid u hu0 hu1 _ : ℝ) = _
      rw [rationalRoundedModel_boxMid]; simp
    · change (rationalRoundedModel.boxMid u hu0 hu1 _ : ℝ) = _
      rw [rationalRoundedModel_boxMid]; simp
  have hnot_moore : ∀ ρ : ℝ, ¬ IsMooreBox (polyMap erratum4Circuit.toMvPolynomial h)
      (polyJac erratum4Circuit.toMvPolynomial h) ρ x₁ r A := by
    intro ρ hmoore
    rw [IsMooreBox_def] at hmoore
    obtain ⟨_, hρ1, _, hbox⟩ := hmoore
    let u₀ : Fin 1 → ℂ := fun _ ↦ 0
    let v₀ : Fin 1 → ℂ := fun _ ↦ 0
    have hu₀ : realInfNorm u₀ ≤ 1 := by rw [realInfNorm_fin1]; simp [u₀]
    have hv₀ : realInfNorm v₀ ≤ 1 := by rw [realInfNorm_fin1]; simp [v₀]
    have hpt := hbox u₀ v₀ hu₀ hv₀
    set wPt : Fin 1 → ℂ :=
      -((r⁻¹ : ℂ) • (A *ᵥ polyMap erratum4Circuit.toMvPolynomial h x₁)) +
        (1 - A * polyJac erratum4Circuit.toMvPolynomial h (x₁ + (r : ℂ) • u₀)) *ᵥ v₀
    have hre_le := abs_re_le_realInfNorm wPt 0
    have hpt_val : (wPt 0).re = 2472960 / 1052676 := by
      dsimp only [wPt]
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_one, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply,
        erratum4_polyMap, erratum4_polyJac, hx1, h, r, v₀, A, smul_eq_mul]
      norm_num
    rw [hpt_val] at hre_le
    norm_num at hre_le
    linarith [hre_le.trans hpt]
  exact ⟨h1_mem, hM_true, hM_false, hv, hK, hmoore_pred, hx1, hnot_moore⟩

end ErratumTrackMidpointBug

end

end Papers.arxiv_2401_17973
