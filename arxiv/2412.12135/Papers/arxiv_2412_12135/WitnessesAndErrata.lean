module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleena Thomas, Abhijith Ajayakumar, Raju K.
   George, "Controllability of a Class of Nonlinear Networked Systems", arXiv:2412.12135v1 (2024),
   https://arxiv.org/abs/2412.12135v1 (published in Mathematics of Control, Signals, and Systems,
   2026, DOI: https://doi.org/10.1007/s00498-026-00463-x). Original e-print copyright (c) 2024
   Aleena Thomas, Abhijith Ajayakumar, Raju K. George, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Steering
public import Papers.arxiv_2412_12135.MainResult

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Non-Vacuity Witness and Counterexamples (`arXiv:2412.12135v1`)

Concrete mathematical witnesses and counterexamples accompanying the formalization of
Thomas--Ajayakumar--George (`arXiv:2412.12135v1`):

1. **Non-vacuity witness (`exists_nonvacuous_nodewise_boydWong_witness`)**: a concrete 2-node
   heterogeneous nonlinear coupled network (`Fin 2` nodes of dimensions `2` and `1`, nonzero
   coupling $\beta_{0,1} = 1/10$, and nonlinear $\sin$ perturbations) simultaneously satisfying all
   hypotheses of `isNodewiseControllable_of_nodewise_lipschitz` and
   `isNodewiseControllable_of_boydWong_le_one` on $[0, 1]$, establishing `IsNodewiseControllable`.
2. **Counterexample 1 (`counterexample_missing_horizon_factor`)**: a controllable 2-state linear
   system on $[0, 1000]$ with Lipschitz nonlinearity $F(t, x) = -\mathcal{A} x$ whose
   `paperContractionFactor` satisfies $M = 101 / 500 < 1$ (because the $(t_1 - t_0)$ factor is
   omitted in `main.tex:84,98`), yet `¬ IsCompactControllable`.
3. **Counterexample 2 (`counterexample_endpoint_only_phi_bound`)**: a controllable 2-state linear
   system on $[0, 1]$ ($t_1 - t_0 = 1$, so `paperContractionFactor = repairedContractionFactor`)
   with $\alpha = 1$, $\beta = 1$, $\gamma = 2$, $\delta = 3072000$, and endpoint bound
   $\|\Phi(1, 0)\|_2 \le 2 e^{-20} =: \alpha_0$ making $M < 1$, yet `¬ IsCompactControllable`
   because $\Phi(t, \tau)$ is not uniformly bounded by $\alpha_0$ on $0 \le \tau \le t \le 1$.
4. **Counterexample 3 (`counterexample_discontinuous_forcing`)**: a controllable 2-state linear
   system on $[0, 1]$ with autonomous jump-discontinuous forcing $F(t, x) = (1_{[1/2, 1]}(t), 0)$
   ($\alpha = 0, \rho = 1$, $M = 0 < 1$) satisfying all uniform operator bounds and Lipschitz
   conditions, yet `¬ IsCompactControllable`.

## Main declarations

* `witnessNodeDim`, `witnessA`, `witnessB`, `witnessC`, `witnessH`, `witnessBeta`,
  `witnessNonlin`, `witness_isNodewiseControllable`, `exists_nonvacuous_nodewise_boydWong_witness`:
  concrete 2-node heterogeneous nonlinear coupled witness.
* `counterexample_missing_horizon_factor`: disproof of the un-repaired Theorem 2.1 bound for
  $t_1 - t_0 > 1$.
* `counterexample_endpoint_only_phi_bound`: disproof of Theorem 2.1 when $\|\Phi(t_1, t_0)\| \le
  \alpha_0$ is assumed only at the single endpoint pair $(t_1, t_0)$ rather than uniformly on
  $t_0 \le \tau \le t \le t_1$.
* `counterexample_discontinuous_forcing`: disproof of Theorem 2.1 when time-continuity of
  $F(\cdot, x)$ on $[t_0, t_1]$ is omitted.

## Source correspondence

* `main.tex` (`arXiv:2412.12135v1`):
  - Section 1 (Eq. (1)): `witness_isNodewiseControllable`,
    `exists_nonvacuous_nodewise_boydWong_witness`.
  - Section 2, Theorem 2.1 (and lines 46, 77, 84, 98):
    `counterexample_missing_horizon_factor`, `counterexample_endpoint_only_phi_bound`,
    `counterexample_discontinuous_forcing`.
-/

public section

namespace Papers.arxiv_2412_12135

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Matrix norm, exponential, and calculus helpers -/

section WitnessHelpers

private lemma l2_opNorm_le_of_sum_sq_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) {C : ℝ} (hC : 0 ≤ C) (hsum : ∑ i : m, ∑ j : n, M i j ^ 2 ≤ C ^ 2) :
    ‖M‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  have hsq : ‖M.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have h1 : (∑ i : m, (M *ᵥ v.ofLp) i ^ 2) ≤
        (∑ i : m, ∑ j : n, M i j ^ 2) * ∑ j : n, v.ofLp j ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa [Matrix.mulVec, dotProduct] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ v.ofLp j)
    exact h1.trans (mul_le_mul_of_nonneg_right hsum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg v))).mp (hsq.trans_eq (by ring))

private lemma posDef_and_l2_opNorm_inv_le_of_bound {d : Type*} [Fintype d] [DecidableEq d]
    {W : Matrix d d ℝ} (hSymm : W.IsSymm) {c : ℝ} (hc : 0 < c)
    (hlb : ∀ v : d → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (W *ᵥ v)) :
    W.PosDef ∧ ‖W⁻¹‖ ≤ c⁻¹ := by
  have hpd : W.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hSymm, fun v hv ↦ ?_⟩
    rw [star_trivial]
    have hvp : 0 < v ⬝ᵥ v := by
      have hne : WithLp.toLp 2 v ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
      have hpos : 0 < ‖WithLp.toLp 2 v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      have hv_eq : v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [dotProduct, sq]
      rwa [hv_eq]
    exact (mul_pos hc hvp).trans_le (hlb v)
  refine ⟨hpd, ?_⟩
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun y ↦ ?_
  let u : d → ℝ := W⁻¹ *ᵥ y.ofLp
  change ‖WithLp.toLp 2 u‖ ≤ c⁻¹ * ‖y‖
  have hWu : W *ᵥ u = y.ofLp := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      hpd.isUnit), Matrix.one_mulVec]
  have hcs : u ⬝ᵥ y.ofLp ≤ ‖WithLp.toLp 2 u‖ * ‖y‖ := by
    have hin : u ⬝ᵥ y.ofLp = @inner ℝ (EuclideanSpace ℝ d) _ (WithLp.toLp 2 u) y := by
      rw [PiLp.inner_apply]
      simp only [dotProduct, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hin]
    exact real_inner_le_norm (WithLp.toLp 2 u) y
  have hquad : c * ‖WithLp.toLp 2 u‖ ^ 2 ≤ ‖WithLp.toLp 2 u‖ * ‖y‖ := by
    have hnorm_sq : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct, pow_two]
    rw [hnorm_sq]
    exact (hlb u).trans (hWu ▸ hcs)
  rcases eq_or_lt_of_le (norm_nonneg (WithLp.toLp 2 u)) with hr0 | hrpos
  · rw [← hr0]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg y)
  · have hcr : c * ‖WithLp.toLp 2 u‖ ≤ ‖y‖ := by nlinarith
    calc
      ‖WithLp.toLp 2 u‖ = c⁻¹ * (c * ‖WithLp.toLp 2 u‖) := by rw [inv_mul_cancel_left₀ hc.ne']
      _ ≤ c⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hcr (inv_nonneg.mpr hc.le)

private lemma eq_of_hasDerivAt_zero_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) :
    f b = f a := by
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hab hcont (fun t ht ↦ hderiv t ht)
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hdiff : f b - f a = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hba
  linarith

private lemma exp_smul_of_sq_zero {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : M ^ 2 = 0) (s : ℝ) :
    NormedSpace.exp (s • M) = 1 + s • M := by
  have hvanish : ∀ k : ℕ, k ∉ Finset.range 2 → (Nat.factorial k : ℝ)⁻¹ • (s • M) ^ k = 0 := by
    intro k hk
    have hk2 : 2 ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
    have hpow : (s • M) ^ k = 0 := by
      rw [smul_pow, ← Nat.sub_add_cancel hk2, pow_add M, hM, mul_zero, smul_zero]
    rw [hpow, smul_zero]
  have hsum : HasSum (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • (s • M) ^ k) (1 + s • M) := by
    have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
      (s := Finset.range 2) hvanish
    simpa [Finset.sum_range_succ, Finset.sum_range_one] using h
  rw [NormedSpace.exp_eq_tsum ℝ]
  exact ((NormedSpace.expSeries_summable (𝕂 := ℝ) (s • M)).congr
    fun k ↦ NormedSpace.expSeries_apply_eq (s • M) k).hasSum.unique hsum

private lemma exp_smul_one {d : Type*} [Fintype d] [DecidableEq d] (a : ℝ) :
    NormedSpace.exp (a • (1 : Matrix d d ℝ)) = Real.exp a • (1 : Matrix d d ℝ) := by
  let L : ℝ →L[ℝ] Matrix d d ℝ :=
    (LinearMap.toSpanSingleton ℝ (Matrix d d ℝ) 1).toContinuousLinearMap
  have hsum : HasSum (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • a ^ k) (Real.exp a) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    exact ((NormedSpace.expSeries_summable (𝕂 := ℝ) a).congr
      fun k ↦ NormedSpace.expSeries_apply_eq a k).hasSum
  have hmap : HasSum (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • (a • (1 : Matrix d d ℝ)) ^ k)
      (Real.exp a • (1 : Matrix d d ℝ)) := by
    refine (hsum.map L.toAddMonoidHom L.continuous).congr_fun fun k ↦ Eq.symm ?_
    change L ((Nat.factorial k : ℝ)⁻¹ • a ^ k) = _
    simp [L, smul_pow, mul_smul]
  rw [NormedSpace.exp_eq_tsum ℝ]
  exact ((NormedSpace.expSeries_summable (𝕂 := ℝ) (a • (1 : Matrix d d ℝ))).congr
    fun k ↦ NormedSpace.expSeries_apply_eq (a • (1 : Matrix d d ℝ)) k).hasSum.unique hmap

private lemma exp_smul_add_nilpotent {d : Type*} [Fintype d] [DecidableEq d]
    (c : ℝ) {N : Matrix d d ℝ} (hN : N ^ 2 = 0) (s : ℝ) :
    NormedSpace.exp (s • (c • (1 : Matrix d d ℝ) + N)) =
      Real.exp (s * c) • ((1 : Matrix d d ℝ) + s • N) := by
  rw [smul_add, smul_smul]
  have hcomm : Commute ((s * c) • (1 : Matrix d d ℝ)) (s • N) :=
    ((Commute.one_left N).smul_left (s * c)).smul_right s
  rw [Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one, exp_smul_of_sq_zero hN s, smul_mul_assoc,
    one_mul]

private lemma integral_sq_linear_ge (a b L : ℝ) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) :
    L ^ 3 / 24 * (a ^ 2 + b ^ 2) ≤ ∫ u in (0 : ℝ)..L, (a + u * b) ^ 2 := by
  have hd : ∀ u ∈ Set.uIcc 0 L,
      HasDerivAt (fun r : ℝ ↦ a ^ 2 * r + a * b * r ^ 2 + b ^ 2 * r ^ 3 / 3)
        ((a + u * b) ^ 2) u := by
    intro u _
    have h1 := ((hasDerivAt_id u).const_mul (a ^ 2)).add
      ((hasDerivAt_pow 2 u).const_mul (a * b))
    have h2 := h1.add (((hasDerivAt_pow 3 u).const_mul (b ^ 2)).div_const 3)
    refine h2.congr_deriv ?_
    ring
  have hcont : Continuous fun u : ℝ ↦ (a + u * b) ^ 2 := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 L)]
  have hzero : a ^ 2 * 0 + a * b * 0 ^ 2 + b ^ 2 * 0 ^ 3 / 3 = 0 := by norm_num
  rw [hzero, sub_zero]
  have hcube : L ^ 3 ≤ L := by nlinarith [sq_nonneg L]
  have hquad : 0 ≤ (23 / 24 : ℝ) * a ^ 2 + a * (L * b) + (7 / 24 : ℝ) * (L * b) ^ 2 := by
    nlinarith [sq_nonneg (23 * a + 12 * (L * b)), sq_nonneg (L * b)]
  have hmul := mul_le_mul_of_nonneg_left hquad hL0
  nlinarith [sq_nonneg a]

private lemma dotProduct_continuousTimeGramian_eq {d q : Type*} [Fintype d] [DecidableEq d]
    [Fintype q] (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁) (v : d → ℝ) :
    v ⬝ᵥ (continuousTimeGramian 𝒜 ℬ t₀ t₁ *ᵥ v) =
      ∫ u in (0 : ℝ)..(t₁ - t₀),
        (ℬᵀ *ᵥ (NormedSpace.exp (u • 𝒜ᵀ) *ᵥ v)) ⬝ᵥ (ℬᵀ *ᵥ (NormedSpace.exp (u • 𝒜ᵀ) *ᵥ v)) := by
  rw [continuousTimeGramian_eq_weightedControllabilityGramian,
    Matrix.dotProduct_weightedControllabilityGramian_mulVec 𝒜 ℬ (sub_nonpos.mpr ht₀₁)
      continuousOn_const v]
  simp only [one_mul]
  have hcomp := intervalIntegral.integral_comp_neg
    (fun u : ℝ ↦
      (ℬᵀ *ᵥ (NormedSpace.exp (u • 𝒜ᵀ) *ᵥ v)) ⬝ᵥ (ℬᵀ *ᵥ (NormedSpace.exp (u • 𝒜ᵀ) *ᵥ v)))
    (a := t₀ - t₁) (b := 0)
  simpa only [neg_neg, neg_zero, neg_sub] using hcomp

end WitnessHelpers

/-! ### 2. Non-vacuity 2-node heterogeneous nonlinear coupled witness -/

section NonVacuityWitness

/-- Heterogeneous state index types for the 2-node witness (`Fin 2` at node `0`, `Fin 1` at
node `1`). -/
abbrev witnessNodeDim (i : Fin 2) : Type := Fin (if i = 0 then 2 else 1)

/-- Node state matrices $A_0 = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$, $A_1 = 0$ for the
2-node non-vacuity witness. -/
def witnessA (i : Fin 2) : Matrix (witnessNodeDim i) (witnessNodeDim i) ℝ :=
  match i with
  | 0 => Matrix.shiftMatrixFinTwo
  | 1 => 0

/-- Node input matrices $B_0 = \begin{pmatrix} 0 \\ 1 \end{pmatrix}$, $B_1 = (1)$ for the
2-node non-vacuity witness. -/
def witnessB (i : Fin 2) : Matrix (witnessNodeDim i) (Fin 1) ℝ :=
  match i with
  | 0 => Matrix.singleInputFinTwo
  | 1 => Matrix.of fun _ _ ↦ 1

/-- Node output matrices $C_0 = \begin{pmatrix} 0 & 1 \end{pmatrix}$, $C_1 = (1)$ for the
2-node non-vacuity witness. -/
def witnessC (i : Fin 2) : Matrix (Fin 1) (witnessNodeDim i) ℝ :=
  match i with
  | 0 => Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  | 1 => Matrix.of fun _ _ ↦ 1

/-- Node inner-coupling matrices $H_0 = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$, $H_1 = 0$ for the
2-node non-vacuity witness. -/
def witnessH (i : Fin 2) : Matrix (witnessNodeDim i) (Fin 1) ℝ :=
  match i with
  | 0 => Matrix.of fun a _ ↦ if a = 0 then 1 else 0
  | 1 => 0

/-- Network adjacency weights $\beta_{0,1} = 1/10$ and $0$ otherwise for the 2-node witness. -/
noncomputable def witnessBeta (i j : Fin 2) : ℝ :=
  if i = 0 ∧ j = 1 then (1 / 10 : ℝ) else 0

/-- Smooth $\sin$-type nonlinear node perturbation $f_i(t, x)_a = 10^{-4} \sin(x_a)$ for the
2-node witness. -/
noncomputable def witnessNonlin (i : Fin 2) (_ : ℝ) (x : witnessNodeDim i → ℝ) :
    witnessNodeDim i → ℝ :=
  fun a ↦ (1 / 10000 : ℝ) * Real.sin (x a)

private lemma witness_agg_sq_zero :
    aggregatedStateMatrix witnessA witnessC witnessH witnessBeta ^ 2 = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [sq, Matrix.mul_apply, Fintype.sum_sigma]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [witnessA, witnessC, witnessH, witnessBeta, Fin.sum_univ_two, Matrix.mul_apply]

private lemma sum_witnessNodeDim (f : ∀ i : Fin 2, witnessNodeDim i → ℝ) :
    (∑ i : Fin 2, ∑ a : witnessNodeDim i, f i a) =
      f 0 ⟨0, by decide⟩ + f 0 ⟨1, by decide⟩ + f 1 ⟨0, by decide⟩ := by
  rw [Fin.sum_univ_two]
  have h0 : (∑ a : witnessNodeDim 0, f 0 a) = f 0 ⟨0, by decide⟩ + f 0 ⟨1, by decide⟩ :=
    Fin.sum_univ_two (fun a : Fin 2 ↦ f 0 a)
  have h1 : (∑ a : witnessNodeDim 1, f 1 a) = f 1 ⟨0, by decide⟩ :=
    Fin.sum_univ_one (fun a : Fin 1 ↦ f 1 a)
  rw [h0, h1, add_assoc]

private lemma witness_agg_norm_le :
    ‖aggregatedStateMatrix witnessA witnessC witnessH witnessBeta‖ ≤ 2 := by
  refine l2_opNorm_le_of_sum_sq_le _ (by norm_num) ?_
  simp only [Fintype.sum_sigma, sum_witnessNodeDim, aggregatedStateMatrix_apply, witnessA,
    witnessC, witnessH, witnessBeta, Matrix.shiftMatrixFinTwo_apply, Matrix.mul_apply,
    Matrix.of_apply, Matrix.zero_apply]
  norm_num

private lemma witness_input_norm_le :
    ‖aggregatedInputMatrix witnessB (fun _ ↦ 1) *
        (aggregatedInputMatrix witnessB (fun _ ↦ 1))ᵀ‖ ≤ 2 := by
  refine l2_opNorm_le_of_sum_sq_le _ (by norm_num) ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sigma, sum_witnessNodeDim,
    Fin.sum_univ_one, aggregatedInputMatrix_apply, witnessB, Matrix.singleInputFinTwo_apply,
    Matrix.of_apply]
  norm_num

private lemma sum_node0 (f : witnessNodeDim 0 → ℝ) :
    (∑ x : witnessNodeDim 0, f x) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
  Fin.sum_univ_two (f := f)

private lemma sum_node1 (f : witnessNodeDim 1 → ℝ) :
    (∑ x : witnessNodeDim 1, f x) = f ⟨0, by decide⟩ :=
  Fin.sum_univ_one (f := f)

private lemma witness_gramian_posDef_and_inv_norm :
    (continuousTimeGramian (aggregatedStateMatrix witnessA witnessC witnessH witnessBeta)
      (aggregatedInputMatrix witnessB (fun _ ↦ 1)) 0 1).PosDef ∧
      ‖(continuousTimeGramian (aggregatedStateMatrix witnessA witnessC witnessH witnessBeta)
        (aggregatedInputMatrix witnessB (fun _ ↦ 1)) 0 1)⁻¹‖ ≤ 24 := by
  let 𝒜 := aggregatedStateMatrix witnessA witnessC witnessH witnessBeta
  let ℬ := aggregatedInputMatrix witnessB (fun _ ↦ 1)
  have hSymm : (continuousTimeGramian 𝒜 ℬ 0 1).IsSymm := by
    rw [continuousTimeGramian_eq_weightedControllabilityGramian]
    exact Matrix.isSymm_weightedControllabilityGramian _ _ _ _ _
  have hbnd : (continuousTimeGramian 𝒜 ℬ 0 1).PosDef ∧
      ‖(continuousTimeGramian 𝒜 ℬ 0 1)⁻¹‖ ≤ (1 / 24 : ℝ)⁻¹ := by
    refine posDef_and_l2_opNorm_inv_le_of_bound hSymm (c := 1 / 24) (by norm_num) fun v ↦ ?_
    rw [dotProduct_continuousTimeGramian_eq 𝒜 ℬ zero_le_one v]
    simp only [sub_zero]
    have hexpT : ∀ u : ℝ, NormedSpace.exp (u • 𝒜ᵀ) = 1 + u • 𝒜ᵀ := fun u ↦ by
      rw [← Matrix.transpose_smul, Matrix.exp_transpose, exp_smul_of_sq_zero witness_agg_sq_zero u,
        Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
    have hint_eq : ∀ u : ℝ,
        (ℬᵀ *ᵥ (NormedSpace.exp (u • 𝒜ᵀ) *ᵥ v)) ⬝ᵥ (ℬᵀ *ᵥ (NormedSpace.exp (u • 𝒜ᵀ) *ᵥ v)) =
          (v ⟨0, 1⟩ + u * v ⟨0, 0⟩) ^ 2 + (v ⟨1, 0⟩ + u * ((1 / 10 : ℝ) * v ⟨0, 0⟩)) ^ 2 := by
      intro u
      rw [hexpT u]
      dsimp only [𝒜, ℬ]
      have hc0 : ((aggregatedInputMatrix witnessB (fun _ ↦ 1))ᵀ *ᵥ
          ((1 + u • (aggregatedStateMatrix witnessA witnessC witnessH witnessBeta)ᵀ) *ᵥ v))
          ⟨0, 0⟩ = v ⟨0, 1⟩ + u * v ⟨0, 0⟩ := by
        simp only [Fintype.sum_sigma, Fin.sum_univ_two, sum_node0, sum_node1, Matrix.mulVec,
          dotProduct, Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply,
          Matrix.smul_apply, smul_eq_mul, aggregatedInputMatrix_apply,
          aggregatedStateMatrix_apply, witnessB, witnessA, witnessC, witnessH, witnessBeta,
          Matrix.shiftMatrixFinTwo_apply, Matrix.singleInputFinTwo_apply, Matrix.mul_apply,
          Matrix.of_apply, Matrix.zero_apply, Fin.isValue, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, one_div, ↓reduceDIte, ↓reduceIte, zero_ne_one,
          one_ne_zero, true_and, false_and, and_true, zero_mul, one_mul, mul_zero, mul_one,
          add_zero, zero_add]
        norm_num
        ring
      have hc1 : ((aggregatedInputMatrix witnessB (fun _ ↦ 1))ᵀ *ᵥ
          ((1 + u • (aggregatedStateMatrix witnessA witnessC witnessH witnessBeta)ᵀ) *ᵥ v))
          ⟨1, 0⟩ = v ⟨1, 0⟩ + u * ((1 / 10 : ℝ) * v ⟨0, 0⟩) := by
        simp only [Fintype.sum_sigma, Fin.sum_univ_two, sum_node0, sum_node1, Matrix.mulVec,
          dotProduct, Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply,
          Matrix.smul_apply, smul_eq_mul, aggregatedInputMatrix_apply,
          aggregatedStateMatrix_apply, witnessB, witnessA, witnessC, witnessH, witnessBeta,
          Matrix.shiftMatrixFinTwo_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply,
          Fin.isValue, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_div,
          ↓reduceDIte, ↓reduceIte, zero_ne_one, one_ne_zero, true_and, false_and, zero_mul,
          one_mul, mul_zero, mul_one, add_zero, zero_add]
        norm_num
        ring
      simp only [dotProduct, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one, hc0, hc1]
      ring
    simp_rw [hint_eq]
    have hcont1 : Continuous fun u : ℝ ↦ (v ⟨0, 1⟩ + u * v ⟨0, 0⟩) ^ 2 := by fun_prop
    have hcont2 : Continuous fun u : ℝ ↦ (v ⟨1, 0⟩ + u * ((1 / 10 : ℝ) * v ⟨0, 0⟩)) ^ 2 := by
      fun_prop
    rw [intervalIntegral.integral_add (hcont1.intervalIntegrable 0 1)
      (hcont2.intervalIntegrable 0 1)]
    have h1 := integral_sq_linear_ge (v ⟨0, 1⟩) (v ⟨0, 0⟩) 1 zero_le_one le_rfl
    have h2 := integral_sq_linear_ge (v ⟨1, 0⟩) ((1 / 10 : ℝ) * v ⟨0, 0⟩) 1 zero_le_one le_rfl
    have hvv : v ⬝ᵥ v = v ⟨0, 0⟩ ^ 2 + v ⟨0, 1⟩ ^ 2 + v ⟨1, 0⟩ ^ 2 := by
      simp only [dotProduct, Fintype.sum_sigma, sum_witnessNodeDim, pow_two]
      rfl
    rw [hvv]
    nlinarith [sq_nonneg (v ⟨0, 0⟩)]
  norm_num at hbnd
  exact hbnd

/-- The concrete 2-node heterogeneous coupled nonlinear network `(witnessA, witnessB, witnessC,
witnessH, witnessBeta, fun _ ↦ 1, witnessNonlin)` is controllable on `[0, 1]`. -/
theorem witness_isNodewiseControllable :
    IsNodewiseControllable witnessA witnessB witnessC witnessH witnessBeta (fun _ ↦ 1)
      witnessNonlin 0 1 := by
  let 𝒜 := aggregatedStateMatrix witnessA witnessC witnessH witnessBeta
  let ℬ := aggregatedInputMatrix witnessB (fun _ ↦ 1)
  obtain ⟨hpd, hW⟩ := witness_gramian_posDef_and_inv_norm
  have hctrl : Matrix.IsControllable 𝒜 ℬ := by
    refine Matrix.isControllable_of_posDef_weightedControllabilityGramian (S := fun _ ↦ 1)
      (a := -1) (b := 0) (by norm_num) continuousOn_const ?_
    simpa [𝒜, ℬ, continuousTimeGramian_eq_weightedControllabilityGramian] using hpd
  have hΦ_unif : ∀ t τ, (0 : ℝ) ≤ τ → τ ≤ t → t ≤ 1 → ‖stateTransitionMatrix 𝒜 t τ‖ ≤ 3 := by
    intro t τ hτ ht htt
    rw [stateTransitionMatrix_def, exp_smul_of_sq_zero witness_agg_sq_zero]
    have hle1 : ‖(1 : Matrix (Σ i, witnessNodeDim i) (Σ i, witnessNodeDim i) ℝ)‖ ≤ 1 :=
      Matrix.l2_opNorm_one_le
    have hsmul : ‖(t - τ) • 𝒜‖ ≤ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht)]
      nlinarith [witness_agg_norm_le]
    have hadd := (norm_add_le
      (1 : Matrix (Σ i, witnessNodeDim i) (Σ i, witnessNodeDim i) ℝ) ((t - τ) • 𝒜)).trans
      (add_le_add hle1 hsmul)
    linarith
  have hΦ_tr : ∀ τ ∈ Icc (0 : ℝ) 1, ‖(stateTransitionMatrix 𝒜 1 τ)ᵀ‖ ≤ 3 := by
    intro τ hτ
    rw [stateTransitionMatrix_def, exp_smul_of_sq_zero witness_agg_sq_zero, Matrix.transpose_add,
      Matrix.transpose_one, Matrix.transpose_smul]
    have hle1 : ‖(1 : Matrix (Σ i, witnessNodeDim i) (Σ i, witnessNodeDim i) ℝ)‖ ≤ 1 :=
      Matrix.l2_opNorm_one_le
    have hTnorm : ‖𝒜ᵀ‖ ≤ 2 := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.l2_opNorm_conjTranspose 𝒜).le.trans witness_agg_norm_le
    have hsmul : ‖(1 - τ) • 𝒜ᵀ‖ ≤ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hτ.2)]
      nlinarith [hτ.1, norm_nonneg (𝒜ᵀ)]
    have hadd := (norm_add_le
      (1 : Matrix (Σ i, witnessNodeDim i) (Σ i, witnessNodeDim i) ℝ) ((1 - τ) • 𝒜ᵀ)).trans
      (add_le_add hle1 hsmul)
    linarith
  have hf_lip : ∀ i : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : witnessNodeDim i → ℝ,
      ‖WithLp.toLp 2 (witnessNonlin i t x - witnessNonlin i t y)‖ ≤
        (1 / 10000 : ℝ) * ‖WithLp.toLp 2 (x - y)‖ := by
    intro i t _ x y
    have hsq : ‖WithLp.toLp 2 (witnessNonlin i t x - witnessNonlin i t y)‖ ^ 2 ≤
        ((1 / 10000 : ℝ) * ‖WithLp.toLp 2 (x - y)‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      change ((1 / 10000 : ℝ) * Real.sin (x a) - (1 / 10000 : ℝ) * Real.sin (y a)) ^ 2 ≤
        (1 / 10000 : ℝ) ^ 2 * (x a - y a) ^ 2
      have hsin := Real.lipschitzWith_sin.dist_le_mul (x a) (y a)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hsin
      have hsq_sin : (Real.sin (x a) - Real.sin (y a)) ^ 2 ≤ (x a - y a) ^ 2 := by
        simpa only [sq_abs] using sq_le_sq'
          (by linarith [abs_nonneg (x a - y a), abs_nonneg (Real.sin (x a) - Real.sin (y a))]) hsin
      have hfac : ((1 / 10000 : ℝ) * Real.sin (x a) - (1 / 10000 : ℝ) * Real.sin (y a)) ^ 2 =
          (1 / 10000 : ℝ) ^ 2 * (Real.sin (x a) - Real.sin (y a)) ^ 2 := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_left hsq_sin (by positivity)
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (by norm_num) (norm_nonneg _))).2
  exact isNodewiseControllable_of_nodewise_lipschitz (α := 1 / 10000) (α₀ := 3) (β := 2)
    (γ := 3) (δ := 24) zero_lt_one hctrl hΦ_unif witness_input_norm_le hΦ_tr hW
    (fun _ _ ↦ continuousOn_const) hf_lip
    (by norm_num [repairedContractionFactor_def])

/-- Non-vacuity witness for the heterogeneous coupled nonlinear networked controllability theorem:
there exists a concrete heterogeneous coupled 2-node nonlinear network (`witnessBeta 0 1 ≠ 0`,
`Fintype.card (n 0) ≠ Fintype.card (n 1)`, non-affine `witnessNonlin`) satisfying all hypotheses
of `isNodewiseControllable_of_nodewise_lipschitz` and `IsNodewiseControllable`. -/
theorem exists_nonvacuous_nodewise_boydWong_witness :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (n : ι → Type) (_ : ∀ i, Fintype (n i)) (_ : ∀ i, DecidableEq (n i))
      (p : ι → Type) (_ : ∀ i, Fintype (p i)) (m : Type) (_ : Fintype m)
      (A : ∀ i, Matrix (n i) (n i) ℝ) (B : ∀ i, Matrix (n i) (p i) ℝ)
      (C : ∀ i, Matrix m (n i) ℝ) (H : ∀ i, Matrix (n i) m ℝ) (β_net : ι → ι → ℝ)
      (δ_ctrl : ι → ℝ) (f : ∀ i, ℝ → (n i → ℝ) → (n i → ℝ))
      (t₀ t₁ : ℝ),
      t₀ < t₁ ∧ (∃ i j, β_net i j ≠ 0) ∧ (∃ i j, Fintype.card (n i) ≠ Fintype.card (n j)) ∧
        Matrix.IsControllable (aggregatedStateMatrix A C H β_net)
          (aggregatedInputMatrix B δ_ctrl) ∧
        IsNodewiseControllable A B C H β_net δ_ctrl f t₀ t₁ := by
  refine ⟨Fin 2, inferInstance, inferInstance, witnessNodeDim, inferInstance, inferInstance,
    fun _ ↦ Fin 1, inferInstance, Fin 1, inferInstance, witnessA, witnessB, witnessC, witnessH,
    witnessBeta, (fun _ ↦ 1), witnessNonlin, 0, 1, zero_lt_one,
    ⟨0, 1, by norm_num [witnessBeta]⟩, ⟨0, 1, by decide⟩, ?_, witness_isNodewiseControllable⟩
  refine Matrix.isControllable_of_posDef_weightedControllabilityGramian (S := fun _ ↦ 1)
    (a := -1) (b := 0) (by norm_num) continuousOn_const ?_
  simpa [continuousTimeGramian_eq_weightedControllabilityGramian] using
    witness_gramian_posDef_and_inv_norm.1

end NonVacuityWitness

/-! ### 3. Counterexample 1: Missing $(t_1 - t_0)$ factor -/

section CounterexampleOne

private noncomputable def cex1A : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 1000 : ℝ) • Matrix.shiftMatrixFinTwo

private def cex1B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.singleInputFinTwo

private noncomputable def cex1F (_ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ := -(cex1A *ᵥ x)

private lemma cex1A_sq_zero : cex1A ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cex1A, sq, Matrix.mul_apply, Matrix.shiftMatrixFinTwo_apply]

private lemma cex1_gramian_posDef_and_inv_norm :
    (continuousTimeGramian cex1A cex1B 0 1000).PosDef ∧
      ‖(continuousTimeGramian cex1A cex1B 0 1000)⁻¹‖ ≤ 1 / 40 := by
  have hSymm : (continuousTimeGramian cex1A cex1B 0 1000).IsSymm := by
    rw [continuousTimeGramian_eq_weightedControllabilityGramian]
    exact Matrix.isSymm_weightedControllabilityGramian _ _ _ _ _
  have hbnd : (continuousTimeGramian cex1A cex1B 0 1000).PosDef ∧
      ‖(continuousTimeGramian cex1A cex1B 0 1000)⁻¹‖ ≤ (40 : ℝ)⁻¹ := by
    refine posDef_and_l2_opNorm_inv_le_of_bound hSymm (c := 40) (by norm_num) fun v ↦ ?_
    rw [dotProduct_continuousTimeGramian_eq cex1A cex1B (by norm_num) v]
    simp only [sub_zero]
    have hexpT : ∀ u : ℝ, NormedSpace.exp (u • cex1Aᵀ) = 1 + u • cex1Aᵀ := fun u ↦ by
      rw [← Matrix.transpose_smul, Matrix.exp_transpose, exp_smul_of_sq_zero cex1A_sq_zero u,
        Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
    have hint_eq : ∀ u : ℝ,
        (cex1Bᵀ *ᵥ (NormedSpace.exp (u • cex1Aᵀ) *ᵥ v)) ⬝ᵥ
          (cex1Bᵀ *ᵥ (NormedSpace.exp (u • cex1Aᵀ) *ᵥ v)) =
          (v 1 + (u / 1000) * v 0) ^ 2 := fun u ↦ by
      rw [hexpT u]
      simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec, cex1A, cex1B]
      ring
    simp_rw [hint_eq]
    have hsub := intervalIntegral.integral_comp_div
      (fun w : ℝ ↦ (v 1 + w * v 0) ^ 2) (a := (0 : ℝ)) (b := 1000)
      (by norm_num : (1000 : ℝ) ≠ 0)
    simp only [zero_div, smul_eq_mul, div_self (by norm_num : (1000 : ℝ) ≠ 0)] at hsub
    have h1000 : ∫ u in (0 : ℝ)..1000, (v 1 + u / 1000 * v 0) ^ 2 =
        1000 * ∫ w in (0 : ℝ)..1, (v 1 + w * v 0) ^ 2 := by
      have heq : (fun u : ℝ ↦ (v 1 + u / 1000 * v 0) ^ 2) =
          fun u ↦ (v 1 + (u / 1000) * v 0) ^ 2 := rfl
      linarith [hsub]
    have hlb := integral_sq_linear_ge (v 1) (v 0) 1 zero_le_one le_rfl
    have hvv : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 := by simp [dotProduct, Fin.sum_univ_two, pow_two]
    rw [h1000, hvv]
    nlinarith
  norm_num at hbnd
  exact hbnd

/-- For $t_0 = 0, t_1 = 1000$, $(\mathcal{A}, \mathcal{B})$ is controllable, all uniform
bounds $(\alpha, \alpha_0, \beta, \gamma, \delta)$ hold, and the paper's contraction factor
`paperContractionFactor` satisfies $M t^1 < t$ for all $t > 0$ (missing the $(t_1 - t_0)$
factor), yet `¬ IsCompactControllable cex1A cex1B cex1F 0 1000`. -/
theorem counterexample_missing_horizon_factor :
    ∃ (𝒜 : Matrix (Fin 2) (Fin 2) ℝ) (ℬ : Matrix (Fin 2) (Fin 1) ℝ)
      (F : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (t₀ t₁ α α₀ β γ δ : ℝ),
      t₀ < t₁ ∧ 0 ≤ α ∧ 0 ≤ α₀ ∧ 0 ≤ β ∧ 0 ≤ γ ∧ 0 ≤ δ ∧
        Matrix.IsControllable 𝒜 ℬ ∧
        (∀ t τ, t₀ ≤ τ → τ ≤ t → t ≤ t₁ → ‖stateTransitionMatrix 𝒜 t τ‖ ≤ α₀) ∧
        ‖ℬ * ℬᵀ‖ ≤ β ∧
        (∀ τ ∈ Icc t₀ t₁, ‖(stateTransitionMatrix 𝒜 t₁ τ)ᵀ‖ ≤ γ) ∧
        ‖(continuousTimeGramian 𝒜 ℬ t₀ t₁)⁻¹‖ ≤ δ ∧
        (∀ x, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁)) ∧
        (∀ t ∈ Icc t₀ t₁, ∀ x y,
          ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ (1 : ℝ)) ∧
        (∀ t : ℝ, 0 < t → paperContractionFactor α α₀ β γ δ t₀ t₁ * t ^ (1 : ℝ) < t) ∧
        ¬ IsCompactControllable 𝒜 ℬ F t₀ t₁ := by
  refine ⟨cex1A, cex1B, cex1F, 0, 1000, 1 / 1000, 2, 1, 2, 1 / 40, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_,
    cex1_gramian_posDef_and_inv_norm.2, fun _ ↦ continuousOn_const, ?_, ?_, ?_⟩
  · refine Matrix.isControllable_of_posDef_weightedControllabilityGramian (S := fun _ ↦ 1)
      (a := -1000) (b := 0) (by norm_num) continuousOn_const ?_
    simpa [continuousTimeGramian_eq_weightedControllabilityGramian] using
      cex1_gramian_posDef_and_inv_norm.1
  · intro t τ hτ ht htt
    rw [stateTransitionMatrix_def, exp_smul_of_sq_zero cex1A_sq_zero]
    have hN : ‖cex1A‖ ≤ 1 / 1000 := by
      refine l2_opNorm_le_of_sum_sq_le _ (by norm_num) ?_
      simp only [Fin.sum_univ_two]
      norm_num [cex1A]
    have hsmul : ‖(t - τ) • cex1A‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht)]
      nlinarith
    have hadd := (norm_add_le (1 : Matrix (Fin 2) (Fin 2) ℝ) ((t - τ) • cex1A)).trans
      (add_le_add Matrix.l2_opNorm_one_le hsmul)
    linarith
  · refine l2_opNorm_le_of_sum_sq_le _ (by norm_num) ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    norm_num [cex1B]
  · intro τ hτ
    rw [stateTransitionMatrix_def, exp_smul_of_sq_zero cex1A_sq_zero, Matrix.transpose_add,
      Matrix.transpose_one, Matrix.transpose_smul]
    have hNT : ‖cex1Aᵀ‖ ≤ 1 / 1000 := by
      refine l2_opNorm_le_of_sum_sq_le _ (by norm_num) ?_
      simp only [Fin.sum_univ_two]
      norm_num [cex1A]
    have hsmul : ‖(1000 - τ) • cex1Aᵀ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hτ.2)]
      nlinarith [hτ.1, norm_nonneg (cex1Aᵀ)]
    have hadd := (norm_add_le (1 : Matrix (Fin 2) (Fin 2) ℝ) ((1000 - τ) • cex1Aᵀ)).trans
      (add_le_add Matrix.l2_opNorm_one_le hsmul)
    linarith
  · intro t _ x y
    rw [Real.rpow_one]
    have hsub : WithLp.toLp 2 (cex1F t x - cex1F t y) = -WithLp.toLp 2 (cex1A *ᵥ (x - y)) := by
      ext i
      simp only [Pi.sub_apply, Pi.neg_apply, PiLp.neg_apply, cex1F, Matrix.mulVec_sub]
      ring
    have hN : ‖cex1A‖ ≤ 1 / 1000 := by
      refine l2_opNorm_le_of_sum_sq_le _ (by norm_num) ?_
      simp only [Fin.sum_univ_two]
      norm_num [cex1A]
    rw [hsub, norm_neg]
    exact (Matrix.l2_opNorm_mulVec cex1A (WithLp.toLp 2 (x - y))).trans
      (mul_le_mul_of_nonneg_right hN (norm_nonneg _))
  · intro t ht
    rw [Real.rpow_one]
    have hM : paperContractionFactor (1 / 1000) 2 1 2 (1 / 40) 0 1000 < 1 := by
      norm_num [paperContractionFactor_def]
    exact mul_lt_of_lt_one_left ht hM
  · intro hctrl
    rw [isCompactControllable_iff] at hctrl
    obtain ⟨X, U, hsol, hX0, hX1⟩ := hctrl 0 (fun i ↦ if i = 0 then 1 else 0)
    rw [isCompactClassicalSolution_iff] at hsol
    rcases hsol with ⟨_, hXcont, _, hderiv⟩
    have h0_cont : ContinuousOn (fun t ↦ X t 0) (Icc 0 1000) :=
      (continuous_apply 0).comp_continuousOn hXcont
    have h0_deriv : ∀ t ∈ Ioo (0 : ℝ) 1000, HasDerivAt (fun t ↦ X t 0) 0 t := by
      intro t ht
      have hdt := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).toContinuousLinearMap
        |>.hasFDerivAt.comp_hasDerivAt t (hderiv t ht)
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.proj_apply] at hdt
      have hrhs : (cex1A *ᵥ X t + cex1B *ᵥ U t + cex1F t (X t)) 0 = 0 := by
        simp [cex1F, cex1B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rwa [hrhs] at hdt
    have hconst := eq_of_hasDerivAt_zero_Icc (by norm_num) h0_cont h0_deriv
    have h0 : X 0 0 = 0 := congrFun hX0 0
    have h1 : X 1000 0 = 1 := by simpa using congrFun hX1 0
    linarith

end CounterexampleOne

/-! ### 4. Counterexample 2: Endpoint-only $\|\Phi(t_1, t_0)\| \le \alpha_0$ -/

section CounterexampleTwo

private noncomputable def cex2A : Matrix (Fin 2) (Fin 2) ℝ :=
  (-20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.shiftMatrixFinTwo

private def cex2B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.singleInputFinTwo

private def cex2F (_ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ := -(Matrix.shiftMatrixFinTwo *ᵥ x)

private lemma shift_sq_zero : Matrix.shiftMatrixFinTwo ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Matrix.shiftMatrixFinTwo_apply]

private lemma cex2_gramian_posDef_and_inv_norm :
    (continuousTimeGramian cex2A cex2B 0 1).PosDef ∧
      ‖(continuousTimeGramian cex2A cex2B 0 1)⁻¹‖ ≤ 3072000 := by
  have hSymm : (continuousTimeGramian cex2A cex2B 0 1).IsSymm := by
    rw [continuousTimeGramian_eq_weightedControllabilityGramian]
    exact Matrix.isSymm_weightedControllabilityGramian _ _ _ _ _
  have hbnd : (continuousTimeGramian cex2A cex2B 0 1).PosDef ∧
      ‖(continuousTimeGramian cex2A cex2B 0 1)⁻¹‖ ≤ (1 / 3072000 : ℝ)⁻¹ := by
    refine posDef_and_l2_opNorm_inv_le_of_bound hSymm (c := 1 / 3072000) (by norm_num) fun v ↦ ?_
    rw [dotProduct_continuousTimeGramian_eq cex2A cex2B zero_le_one v]
    simp only [sub_zero]
    have hexpT : ∀ u : ℝ,
        NormedSpace.exp (u • cex2Aᵀ) = Real.exp (-20 * u) • (1 + u • Matrix.shiftMatrixFinTwoᵀ) :=
      fun u ↦ by
        rw [← Matrix.transpose_smul, Matrix.exp_transpose, cex2A,
          exp_smul_add_nilpotent (-20) shift_sq_zero u, Matrix.transpose_smul,
          Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, mul_comm u (-20)]
    let g : ℝ → ℝ := fun u ↦
      (cex2Bᵀ *ᵥ (NormedSpace.exp (u • cex2Aᵀ) *ᵥ v)) ⬝ᵥ
        (cex2Bᵀ *ᵥ (NormedSpace.exp (u • cex2Aᵀ) *ᵥ v))
    have hg_eq : ∀ u : ℝ, g u = Real.exp (-40 * u) * (v 1 + u * v 0) ^ 2 := fun u ↦ by
      change (cex2Bᵀ *ᵥ (NormedSpace.exp (u • cex2Aᵀ) *ᵥ v)) ⬝ᵥ _ = _
      rw [hexpT u]
      have hsq : Real.exp (-20 * u) ^ 2 = Real.exp (-40 * u) := by
        rw [← Real.exp_nat_mul]
        ring_nf
      simp only [dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.mulVec, cex2B,
        Matrix.transpose_apply, Matrix.singleInputFinTwo_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.shiftMatrixFinTwo_apply, smul_eq_mul, neg_mul, zero_ne_one,
        one_ne_zero, true_and, false_and, ↓reduceIte, zero_mul, one_mul, zero_add] at hsq ⊢
      nlinarith [hsq]
    have hg_cont : Continuous g := by
      rw [show g = fun u ↦ Real.exp (-40 * u) * (v 1 + u * v 0) ^ 2 from funext hg_eq]
      fun_prop
    have hsplit : (∫ u in (0 : ℝ)..(1 / 20), g u) + (∫ u in (1 / 20 : ℝ)..1, g u) =
        ∫ u in (0 : ℝ)..1, g u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 (1 / 20)) (hg_cont.intervalIntegrable (1 / 20) 1)
    have htail : 0 ≤ ∫ u in (1 / 20 : ℝ)..1, g u :=
      intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hhead : (1 / 16 : ℝ) * ∫ u in (0 : ℝ)..(1 / 20), (v 1 + u * v 0) ^ 2 ≤
        ∫ u in (0 : ℝ)..(1 / 20), g u := by
      have hcont_lin : Continuous fun u : ℝ ↦ (v 1 + u * v 0) ^ 2 := by fun_prop
      rw [← intervalIntegral.integral_const_mul (1 / 16 : ℝ) (a := (0 : ℝ)) (b := 1 / 20)]
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((hcont_lin.intervalIntegrable 0 (1 / 20)).const_mul _)
        (hg_cont.intervalIntegrable 0 (1 / 20)) fun u hu ↦ ?_
      rw [hg_eq u]
      have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hexp2 : Real.exp 2 < 9 := by
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos 1]
      have hexp_lb : (1 / 16 : ℝ) ≤ Real.exp (-40 * u) := by
        have hle : (-2 : ℝ) ≤ -40 * u := by linarith [hu.2]
        have h9 : (1 / 9 : ℝ) ≤ Real.exp (-2) := by
          rw [one_div, Real.exp_neg]
          exact (inv_le_inv₀ (by norm_num) (Real.exp_pos 2)).mpr hexp2.le
        exact le_trans (by norm_num) (h9.trans (Real.exp_le_exp.mpr hle))
      exact mul_le_mul_of_nonneg_right hexp_lb (sq_nonneg _)
    have hlb := integral_sq_linear_ge (v 1) (v 0) (1 / 20) (by norm_num) (by norm_num)
    have hvv : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 := by simp [dotProduct, Fin.sum_univ_two, pow_two]
    change (1 / 3072000 : ℝ) * (v ⬝ᵥ v) ≤ ∫ u in (0 : ℝ)..1, g u
    rw [← hsplit, hvv]
    linarith
  norm_num at hbnd
  exact hbnd

/-- On $[0, 1]$ ($t_1 - t_0 = 1$, so `paperContractionFactor = repairedContractionFactor`),
$(\mathcal{A}, \mathcal{B})$ is controllable, the endpoint bound
$\|\Phi(1, 0)\|_2 \le 2 e^{-20} =: \alpha_0$ holds together with uniform bounds $\beta = 1,
\gamma = 2, \delta = 3072000, \alpha = 1, \rho = 1$, and $M t^1 < t$ for all $t > 0$, yet
`¬ IsCompactControllable cex2A cex2B cex2F 0 1` because $\|\Phi(t, \tau)\|_2$ is not uniformly
bounded by $\alpha_0$ for $0 \le \tau \le t \le 1$. -/
theorem counterexample_endpoint_only_phi_bound :
    ∃ (𝒜 : Matrix (Fin 2) (Fin 2) ℝ) (ℬ : Matrix (Fin 2) (Fin 1) ℝ)
      (F : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (t₀ t₁ α α₀ β γ δ : ℝ),
      t₀ < t₁ ∧ 0 ≤ α ∧ 0 ≤ α₀ ∧ 0 ≤ β ∧ 0 ≤ γ ∧ 0 ≤ δ ∧
        Matrix.IsControllable 𝒜 ℬ ∧
        ‖stateTransitionMatrix 𝒜 t₁ t₀‖ ≤ α₀ ∧
        ‖ℬ * ℬᵀ‖ ≤ β ∧
        (∀ τ ∈ Icc t₀ t₁, ‖(stateTransitionMatrix 𝒜 t₁ τ)ᵀ‖ ≤ γ) ∧
        ‖(continuousTimeGramian 𝒜 ℬ t₀ t₁)⁻¹‖ ≤ δ ∧
        (∀ x, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁)) ∧
        (∀ t ∈ Icc t₀ t₁, ∀ x y,
          ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ (1 : ℝ)) ∧
        (∀ t : ℝ, 0 < t → paperContractionFactor α α₀ β γ δ t₀ t₁ * t ^ (1 : ℝ) < t) ∧
        (∀ t : ℝ, 0 < t → repairedContractionFactor α α₀ β γ δ t₀ t₁ * t ^ (1 : ℝ) < t) ∧
        ¬ IsCompactControllable 𝒜 ℬ F t₀ t₁ := by
  refine ⟨cex2A, cex2B, cex2F, 0, 1, 1, 2 * Real.exp (-20), 1, 2, 3072000, zero_lt_one,
    zero_le_one, by positivity, zero_le_one, by norm_num, by norm_num, ?_, ?_, ?_, ?_,
    cex2_gramian_posDef_and_inv_norm.2, fun _ ↦ continuousOn_const, ?_, ?_, ?_, ?_⟩
  · refine Matrix.isControllable_of_posDef_weightedControllabilityGramian (S := fun _ ↦ 1)
      (a := -1) (b := 0) (by norm_num) continuousOn_const ?_
    simpa [continuousTimeGramian_eq_weightedControllabilityGramian] using
      cex2_gramian_posDef_and_inv_norm.1
  · rw [stateTransitionMatrix_def, sub_zero, cex2A, exp_smul_add_nilpotent (-20) shift_sq_zero 1,
      norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hN : ‖Matrix.shiftMatrixFinTwo‖ ≤ 1 := by
      refine l2_opNorm_le_of_sum_sq_le _ zero_le_one ?_
      simp only [Fin.sum_univ_two]
      norm_num
    have hsum : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 : ℝ) • Matrix.shiftMatrixFinTwo‖ ≤ 2 := by
      rw [one_smul]
      have hadd := (norm_add_le
        (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.shiftMatrixFinTwo).trans
        (add_le_add Matrix.l2_opNorm_one_le hN)
      linarith
    rw [one_mul, mul_comm (2 : ℝ) (Real.exp (-20))]
    exact mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
  · refine l2_opNorm_le_of_sum_sq_le _ zero_le_one ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    norm_num [cex2B]
  · intro τ hτ
    rw [stateTransitionMatrix_def, cex2A, exp_smul_add_nilpotent (-20) shift_sq_zero (1 - τ),
      Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
      norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_le : Real.exp ((1 - τ) * -20) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hτ.1, hτ.2])
    have hNT : ‖Matrix.shiftMatrixFinTwoᵀ‖ ≤ 1 := by
      refine l2_opNorm_le_of_sum_sq_le _ zero_le_one ?_
      simp only [Fin.sum_univ_two]
      norm_num
    have hsmul : ‖(1 - τ) • Matrix.shiftMatrixFinTwoᵀ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hτ.2)]
      nlinarith [hτ.1, norm_nonneg (Matrix.shiftMatrixFinTwoᵀ)]
    have hsum : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 - τ) • Matrix.shiftMatrixFinTwoᵀ‖ ≤ 2 := by
      have hadd := (norm_add_le
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ((1 - τ) • Matrix.shiftMatrixFinTwoᵀ)).trans
        (add_le_add Matrix.l2_opNorm_one_le hsmul)
      linarith
    calc
      Real.exp ((1 - τ) * -20) *
          ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 - τ) • Matrix.shiftMatrixFinTwoᵀ‖ ≤ 1 * 2 :=
        mul_le_mul hexp_le hsum (norm_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  · intro t _ x y
    rw [Real.rpow_one, one_mul]
    have hsub : WithLp.toLp 2 (cex2F t x - cex2F t y) =
        -WithLp.toLp 2 (Matrix.shiftMatrixFinTwo *ᵥ (x - y)) := by
      ext i
      simp only [Pi.sub_apply, Pi.neg_apply, PiLp.neg_apply, cex2F, Matrix.mulVec_sub]
      ring
    have hN : ‖Matrix.shiftMatrixFinTwo‖ ≤ 1 := by
      refine l2_opNorm_le_of_sum_sq_le _ zero_le_one ?_
      simp only [Fin.sum_univ_two]
      norm_num
    rw [hsub, norm_neg]
    exact (Matrix.l2_opNorm_mulVec Matrix.shiftMatrixFinTwo (WithLp.toLp 2 (x - y))).trans
      (by simpa using mul_le_mul_of_nonneg_right hN (norm_nonneg _))
  · intro t ht
    rw [Real.rpow_one]
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp20 : (2 : ℝ) ^ 20 < Real.exp 20 := by
      have h20 : Real.exp 20 = Real.exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h20]
      exact pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    have he20 : Real.exp (-20) < (1 / 1048576 : ℝ) := by
      rw [Real.exp_neg]
      have hinv := (inv_lt_inv₀ (Real.exp_pos 20) (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 20)).mpr hexp20
      norm_num at hinv
      exact hinv
    have he40 : Real.exp (-20) ^ 2 < (1 / 1048576 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ he20 (Real.exp_pos _).le (by norm_num)
    have hM : paperContractionFactor 1 (2 * Real.exp (-20)) 1 2 3072000 0 1 < 1 := by
      rw [paperContractionFactor_def]
      nlinarith
    exact mul_lt_of_lt_one_left ht hM
  · intro t ht
    rw [Real.rpow_one]
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp20 : (2 : ℝ) ^ 20 < Real.exp 20 := by
      have h20 : Real.exp 20 = Real.exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h20]
      exact pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    have he20 : Real.exp (-20) < (1 / 1048576 : ℝ) := by
      rw [Real.exp_neg]
      have hinv := (inv_lt_inv₀ (Real.exp_pos 20) (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 20)).mpr hexp20
      norm_num at hinv
      exact hinv
    have he40 : Real.exp (-20) ^ 2 < (1 / 1048576 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ he20 (Real.exp_pos _).le (by norm_num)
    have hM : repairedContractionFactor 1 (2 * Real.exp (-20)) 1 2 3072000 0 1 < 1 := by
      rw [repairedContractionFactor_def]
      nlinarith
    exact mul_lt_of_lt_one_left ht hM
  · intro hctrl
    rw [isCompactControllable_iff] at hctrl
    obtain ⟨X, U, hsol, hX0, hX1⟩ := hctrl 0 (fun i ↦ if i = 0 then 1 else 0)
    rw [isCompactClassicalSolution_iff] at hsol
    rcases hsol with ⟨_, hXcont, _, hderiv⟩
    have h0_cont : ContinuousOn (fun t ↦ Real.exp (20 * t) * X t 0) (Icc 0 1) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        ((continuous_apply 0).comp_continuousOn hXcont)
    have h0_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun t ↦ Real.exp (20 * t) * X t 0) 0 t := by
      intro t ht
      have hdt := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).toContinuousLinearMap
        |>.hasFDerivAt.comp_hasDerivAt t (hderiv t ht)
      change HasDerivAt (fun r ↦ X r 0) ((cex2A *ᵥ X t + cex2B *ᵥ U t + cex2F t (X t)) 0) t at hdt
      have hrhs : (cex2A *ᵥ X t + cex2B *ᵥ U t + cex2F t (X t)) 0 = -20 * X t 0 := by
        simp [cex2A, cex2B, cex2F, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hrhs] at hdt
      have hexp_d : HasDerivAt (fun r ↦ Real.exp (20 * r)) (Real.exp (20 * t) * 20) t := by
        have hlin : HasDerivAt (fun r : ℝ ↦ 20 * r) 20 t := by
          simpa using (hasDerivAt_id t).const_mul (20 : ℝ)
        exact (Real.hasDerivAt_exp (20 * t)).comp t hlin
      have hprod := hexp_d.mul hdt
      refine hprod.congr_deriv ?_
      ring
    have hconst := eq_of_hasDerivAt_zero_Icc zero_lt_one h0_cont h0_deriv
    have h0 : X 0 0 = 0 := congrFun hX0 0
    have h1 : X 1 0 = 1 := by simpa using congrFun hX1 0
    simp only [mul_zero, Real.exp_zero, h0, h1, mul_one] at hconst
    exact (Real.exp_pos 20).ne' hconst

end CounterexampleTwo

/-! ### 5. Counterexample 3: Omitted time-regularity hypothesis on $F(t, x)$ -/

section CounterexampleThree

private noncomputable def cex3F (t : ℝ) (_ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then (if t < 1 / 2 then (0 : ℝ) else 1) else 0

/-- For $t_0 = 0, t_1 = 1$, $(\mathcal{A}, \mathcal{B})$ is controllable and the autonomous
forcing $F(t, x) = (1_{[1/2, 1]}(t), 0)$ satisfies all uniform operator bounds and Euclidean
Lipschitz conditions ($\alpha = 0, \rho = 1$, so $M t^1 = 0 < t$ for all $t > 0$), yet
`¬ IsCompactControllable Matrix.shiftMatrixFinTwo Matrix.singleInputFinTwo cex3F 0 1` because
$F(\cdot, 0)$ has a jump discontinuity at $t = 1/2$. -/
theorem counterexample_discontinuous_forcing :
    ∃ (𝒜 : Matrix (Fin 2) (Fin 2) ℝ) (ℬ : Matrix (Fin 2) (Fin 1) ℝ)
      (F : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (t₀ t₁ α α₀ β γ δ : ℝ),
      t₀ < t₁ ∧ 0 ≤ α ∧ 0 ≤ α₀ ∧ 0 ≤ β ∧ 0 ≤ γ ∧ 0 ≤ δ ∧
        Matrix.IsControllable 𝒜 ℬ ∧
        (∀ t τ, t₀ ≤ τ → τ ≤ t → t ≤ t₁ → ‖stateTransitionMatrix 𝒜 t τ‖ ≤ α₀) ∧
        ‖ℬ * ℬᵀ‖ ≤ β ∧
        (∀ τ ∈ Icc t₀ t₁, ‖(stateTransitionMatrix 𝒜 t₁ τ)ᵀ‖ ≤ γ) ∧
        ‖(continuousTimeGramian 𝒜 ℬ t₀ t₁)⁻¹‖ ≤ δ ∧
        (∀ t ∈ Icc t₀ t₁, ∀ x y,
          ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ (1 : ℝ)) ∧
        (∀ t : ℝ, 0 < t → paperContractionFactor α α₀ β γ δ t₀ t₁ * t ^ (1 : ℝ) < t) ∧
        (∀ t : ℝ, 0 < t → repairedContractionFactor α α₀ β γ δ t₀ t₁ * t ^ (1 : ℝ) < t) ∧
        ¬ IsCompactControllable 𝒜 ℬ F t₀ t₁ := by
  let δ₀ : ℝ :=
    ‖(continuousTimeGramian Matrix.shiftMatrixFinTwo Matrix.singleInputFinTwo 0 1)⁻¹‖
  refine ⟨Matrix.shiftMatrixFinTwo, Matrix.singleInputFinTwo, cex3F, 0, 1, 0, 2, 1, 2, δ₀,
    zero_lt_one, le_rfl, by norm_num, zero_le_one, by norm_num, norm_nonneg _,
    Matrix.isControllable_shiftMatrixFinTwo, ?_, ?_, ?_, le_rfl, ?_, ?_, ?_, ?_⟩
  · intro t τ hτ ht htt
    rw [stateTransitionMatrix_def, exp_smul_of_sq_zero shift_sq_zero]
    have hN : ‖Matrix.shiftMatrixFinTwo‖ ≤ 1 := by
      refine l2_opNorm_le_of_sum_sq_le _ zero_le_one ?_
      simp only [Fin.sum_univ_two]
      norm_num
    have hsmul : ‖(t - τ) • Matrix.shiftMatrixFinTwo‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht)]
      nlinarith
    have hadd := (norm_add_le (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((t - τ) • Matrix.shiftMatrixFinTwo)).trans (add_le_add Matrix.l2_opNorm_one_le hsmul)
    linarith
  · refine l2_opNorm_le_of_sum_sq_le _ zero_le_one ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    norm_num
  · intro τ hτ
    rw [stateTransitionMatrix_def, exp_smul_of_sq_zero shift_sq_zero, Matrix.transpose_add,
      Matrix.transpose_one, Matrix.transpose_smul]
    have hNT : ‖Matrix.shiftMatrixFinTwoᵀ‖ ≤ 1 := by
      refine l2_opNorm_le_of_sum_sq_le _ zero_le_one ?_
      simp only [Fin.sum_univ_two]
      norm_num
    have hsmul : ‖(1 - τ) • Matrix.shiftMatrixFinTwoᵀ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hτ.2)]
      nlinarith [hτ.1, norm_nonneg (Matrix.shiftMatrixFinTwoᵀ)]
    have hadd := (norm_add_le (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((1 - τ) • Matrix.shiftMatrixFinTwoᵀ)).trans (add_le_add Matrix.l2_opNorm_one_le hsmul)
    linarith
  · intro t _ x y
    have hzero : cex3F t x - cex3F t y = 0 := by ext i; simp [cex3F]
    simp [hzero]
  · intro t ht
    simpa [paperContractionFactor_def] using ht
  · intro t ht
    simpa [repairedContractionFactor_def] using ht
  · intro hctrl
    rw [isCompactControllable_iff] at hctrl
    obtain ⟨X, U, hsol, _, _⟩ := hctrl 0 0
    rw [isCompactClassicalSolution_iff] at hsol
    rcases hsol with ⟨_, hXcont, _, hderiv⟩
    let g : ℝ → ℝ := fun t ↦ X t 0
    have hg_cont : ContinuousOn g (Icc 0 1) := (continuous_apply 0).comp_continuousOn hXcont
    have hx1_cont : ContinuousOn (fun t ↦ X t 1) (Icc 0 1) :=
      (continuous_apply 1).comp_continuousOn hXcont
    have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt g (X t 1 + if t < 1 / 2 then (0 : ℝ) else 1) t := by
      intro t ht
      have hdt := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).toContinuousLinearMap
        |>.hasFDerivAt.comp_hasDerivAt t (hderiv t ht)
      change HasDerivAt g ((Matrix.shiftMatrixFinTwo *ᵥ X t +
        Matrix.singleInputFinTwo *ᵥ U t + cex3F t (X t)) 0) t at hdt
      have hrhs : (Matrix.shiftMatrixFinTwo *ᵥ X t + Matrix.singleInputFinTwo *ᵥ U t +
          cex3F t (X t)) 0 = X t 1 + if t < 1 / 2 then (0 : ℝ) else 1 := by
        simp [cex3F, Matrix.mulVec, dotProduct]
      rwa [hrhs] at hdt
    have hhalf_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hderiv_half : HasDerivAt g (X (1 / 2) 1 + 1) (1 / 2) := by
      simpa using hg_deriv (1 / 2) hhalf_mem
    let tn : ℕ → ℝ := fun n ↦ 1 / 2 - 1 / ((n : ℝ) + 4)
    have htn_lt : ∀ n : ℕ, tn n < 1 / 2 := fun n ↦ by
      dsimp [tn]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
      linarith
    have htn_pos : ∀ n : ℕ, 0 < tn n := fun n ↦ by
      dsimp [tn]
      have hge : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hle : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hge
      linarith
    have hmvt : ∀ n : ℕ, ∃ c ∈ Ioo (tn n) (1 / 2),
        (g (1 / 2) - g (tn n)) / (1 / 2 - tn n) = X c 1 := by
      intro n
      have hsub_icc : Icc (tn n) (1 / 2) ⊆ Icc 0 1 :=
        Icc_subset_Icc (htn_pos n).le (by norm_num)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ X t 1) (htn_lt n)
        (hg_cont.mono hsub_icc) fun t ht_ioo ↦ by
          have ht_in : t ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_trans (htn_pos n) ht_ioo.1, lt_trans ht_ioo.2 (by norm_num)⟩
          have hd := hg_deriv t ht_in
          simp only [ht_ioo.2, ↓reduceIte, add_zero] at hd
          exact hd
      exact ⟨c, hc_mem, hc_eq.symm⟩
    choose cn hcn_mem hcn_eq using hmvt
    have htn_tendsto : Filter.Tendsto tn Filter.atTop (nhds (1 / 2)) := by
      have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 4)) Filter.atTop (nhds (0 : ℝ)) := by
        refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (Filter.tendsto_add_atTop_nat 3)).congr fun n ↦ ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
        ring
      simpa [tn] using tendsto_const_nhds.sub hinv
    have hcn_tendsto : Filter.Tendsto cn Filter.atTop (nhds (1 / 2)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le htn_tendsto tendsto_const_nhds
        (fun n ↦ (hcn_mem n).1.le) (fun n ↦ (hcn_mem n).2.le)
    have hlim_rhs : Filter.Tendsto (fun n : ℕ ↦ X (cn n) 1) Filter.atTop (nhds (X (1 / 2) 1)) :=
      (hx1_cont.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))).tendsto.comp hcn_tendsto
    have hlim_lhs : Filter.Tendsto (fun n : ℕ ↦ (g (1 / 2) - g (tn n)) / (1 / 2 - tn n))
        Filter.atTop (nhds (X (1 / 2) 1 + 1)) := by
      have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv_half).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htn_tendsto
          (Filter.Eventually.of_forall fun n ↦ (htn_lt n).ne))
      refine hslope.congr fun n ↦ ?_
      simp only [Function.comp_apply, slope_def_field]
      have hne : (1 / 2 : ℝ) - tn n ≠ 0 := sub_ne_zero.mpr (htn_lt n).ne'
      field_simp [hne]
      ring
    have heq_lim : X (1 / 2) 1 = X (1 / 2) 1 + 1 :=
      tendsto_nhds_unique hlim_rhs (hlim_lhs.congr fun n ↦ hcn_eq n)
    linarith

end CounterexampleThree

end Papers.arxiv_2412_12135

end
