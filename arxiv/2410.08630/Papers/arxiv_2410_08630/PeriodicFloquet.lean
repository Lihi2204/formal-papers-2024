module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Gadella, Luis Pedro Lara, "A note on
   linear differential equations with variable coefficients", arXiv:2410.08630,
   https://arxiv.org/abs/2410.08630. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_08630/README.md.
-/

public import PaperLib.Analysis.ODE.Floquet
public import Papers.arxiv_2410_08630.PlanarSpectral

import PaperLib.Analysis.Matrix.SchurTriangular
import PaperLib.Analysis.ODE.ComplexFloquet
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Periodic Linear Differential Systems, Floquet Reduction, and Time-Average Exponents

This module formalizes Sections 3 and 4 (`\label{21}` through `\label{36}`, lines 252–368) of
M. Gadella and L. P. Lara, *"A note on linear differential equations with variable coefficients"*,
`arXiv:2410.08630v1` (2024; CC0 1.0 Universal public-domain dedication,
`https://arxiv.org/abs/2410.08630`).

Section 3 develops `n × n` Floquet theory on `TauCeti.dysonSeriesLeft`, `TauCeti.monodromyOp`,
`TauCeti.floquetPeriodicFactor`, and `TauCeti.IsFloquetRepresentation`: the periodicity criterion
`Φ(T) = exp(T • B)` for `P(t) = Φ(t) exp(-t • B)`, the multiplier–exponent relation `ρ = exp(λ T)`,
the matrix kinematic reduction `x(t) = P(t) y(t)` between `x' = A(t) x` and `y' = B y` over `ℝ` and
`ℂ`, and the Liouville–Jacobi multiplier product and Floquet exponent sum congruence identities.
Section 4 specializes to periodic `2 × 2` commuting systems
`A(t) = planarCommMatrix α β (a₁₁ t) (a₁₂ t)`, defines `timeAverage` and
`matrixTimeAverage`, proves that `B = matrixTimeAverage A T` gives a single-period real Floquet
representation whose eigenvalues express the Floquet exponents via `timeAverage a₁₁ T` and
`timeAverage a₁₂ T`, establishes the qualitative asymptotic regimes, and provides real-analytic
periodic counterexamples documenting the statement discrepancies in Section 4.

## Main declarations

* `Papers.arxiv_2410_08630.dysonSeriesLeft_eq_floquetPeriodicFactor_mul_exp`,
  `Papers.arxiv_2410_08630.periodic_floquetPeriodicFactor_iff`,
  `Papers.arxiv_2410_08630.isFloquetRepresentation_floquetPeriodicFactor_iff`: Banach-algebra
  Floquet factorization and periodicity equivalence `Φ(T) = exp(T • Q)`.
* `Papers.arxiv_2410_08630.exp_smul_mulVec_of_mulVec_eq_smul`,
  `Papers.arxiv_2410_08630.roots_charpoly_exp_smul`,
  `Papers.arxiv_2410_08630.isRoot_charpoly_exp_smul_iff`,
  `Papers.arxiv_2410_08630.isRoot_charpoly_dysonSeriesLeft_of_isFloquetRepresentation_iff`:
  eigenvector and characteristic-root multiplier–exponent correspondence `ρ = exp(λ T)`.
* `Papers.arxiv_2410_08630.eq_inv_floquetPeriodicFactor_mulVec_iff`,
  `Papers.arxiv_2410_08630.inv_floquetPeriodicFactor_mul_sub_eq`,
  `Papers.arxiv_2410_08630.hasDerivAt_floquetPeriodicFactor_mulVec_iff`: matrix kinematic
  Floquet reduction (`ℝ`/`ℂ`).
* `Papers.arxiv_2410_08630.prod_roots_charpoly_monodromy_eq_exp_integral_trace`,
  `Papers.arxiv_2410_08630.exists_int_sum_roots_charpoly_floquetGen_eq`,
  `Papers.arxiv_2410_08630.exists_isFloquetRepresentation_and_sum_roots_charpoly_eq`:
  Liouville–Jacobi multiplier product formula and Floquet exponent sum congruence modulo
  `2 π i / T`.
* `Papers.arxiv_2410_08630.timeAverage`, `Papers.arxiv_2410_08630.matrixTimeAverage`,
  `Papers.arxiv_2410_08630.matrixTimeAverage_eq_smul_matrixPrimitive`,
  `Papers.arxiv_2410_08630.matrixTimeAverage_planarCommMatrix`,
  `Papers.arxiv_2410_08630.planarFundMatrix_zero_add_period`,
  `Papers.arxiv_2410_08630.planarFundMatrix_inv_mul_add_period`,
  `Papers.arxiv_2410_08630.exp_smul_matrixTimeAverage_planarCommMatrix`,
  `Papers.arxiv_2410_08630.floquetPeriodicFactor_planarCommMatrix_eq_exp`,
  `Papers.arxiv_2410_08630.isFloquetRepresentation_planarCommMatrix`,
  `Papers.arxiv_2410_08630.isRoot_charpoly_matrixTimeAverage_planarCommMatrix_complex_iff`,
  `Papers.arxiv_2410_08630.isRoot_charpoly_matrixTimeAverage_planarCommMatrix_real_iff`:
  commuting `2 × 2` average-matrix Floquet theorem and Floquet exponent formulas.
* `Papers.arxiv_2410_08630.tendsto_norm_planarFundMatrix_mulVec_atTop_of_neg`,
  `Papers.arxiv_2410_08630.tendsto_planarFundMatrix_mulVec_zero_of_neg`,
  `Papers.arxiv_2410_08630.exists_oscillating_zero_planarFundMatrix_mulVec_of_neg`,
  `Papers.arxiv_2410_08630.exists_norm_planarFundMatrix_mulVec_le_of_average_eq_zero`,
  `Papers.arxiv_2410_08630.im_eq_zero_of_isRoot_charpoly_matrixTimeAverage_planarCommMatrix`,
`Papers.arxiv_2410_08630.forall_eq_zero_or_eventually_ne_zero_planarFundMatrix_mulVec_of_nonneg`,
  `Papers.arxiv_2410_08630.forall_eq_zero_or_eventually_ne_zero_planarFundMatrix_mulVec_of_pos`,
  `Papers.arxiv_2410_08630.isRoot_charpoly_matrixTimeAverage_planarCommMatrix_zero_iff`,
  `Papers.arxiv_2410_08630.erratum3_eq33_nonunique_log_counterexample`,
  `Papers.arxiv_2410_08630.erratum3_bounded_counterexamples`,
  `Papers.arxiv_2410_08630.erratum3_real_gamma_oscillatory_counterexample`,
  `Papers.arxiv_2410_08630.erratum3_eq36_alpha_zero_counterexample`,
  `Papers.arxiv_2410_08630.nonautonomous_periodic_planarCommMatrix_witness`: qualitative
  regimes, repaired `α = 0` exponents, Section 4 counterexamples, and non-autonomous periodic
  witness.

## Source correspondence

* `\label{21}`, line 266:
  `Papers.arxiv_2410_08630.dysonSeriesLeft_eq_floquetPeriodicFactor_mul_exp`,
  `Papers.arxiv_2410_08630.dysonSeriesLeft_add_period_eq_mul_monodromyOp`,
  `Papers.arxiv_2410_08630.periodic_floquetPeriodicFactor_iff`,
  `Papers.arxiv_2410_08630.isFloquetRepresentation_floquetPeriodicFactor_iff`.
* `\label{23}`: `Papers.arxiv_2410_08630.exp_smul_mulVec_of_mulVec_eq_smul`,
  `Papers.arxiv_2410_08630.dysonSeriesLeft_mulVec_of_isFloquetRepresentation_eigenvector`,
  `Papers.arxiv_2410_08630.roots_charpoly_exp_smul`,
  `Papers.arxiv_2410_08630.isRoot_charpoly_exp_smul_iff`,
  `Papers.arxiv_2410_08630.isRoot_charpoly_dysonSeriesLeft_of_isFloquetRepresentation_iff`.
* `\label{24}`–`\label{28}`: `Papers.arxiv_2410_08630.eq_inv_floquetPeriodicFactor_mulVec_iff`,
  `Papers.arxiv_2410_08630.inv_floquetPeriodicFactor_mul_sub_eq`,
  `Papers.arxiv_2410_08630.hasDerivAt_floquetPeriodicFactor_mulVec_iff`.
* `\label{29}`, `\label{30}`:
  `Papers.arxiv_2410_08630.prod_roots_charpoly_monodromy_eq_exp_integral_trace`,
  `Papers.arxiv_2410_08630.exists_int_sum_roots_charpoly_floquetGen_eq`,
  `Papers.arxiv_2410_08630.exists_isFloquetRepresentation_and_sum_roots_charpoly_eq`.
* `\label{31}`–`\label{35}`, line 367: `Papers.arxiv_2410_08630.timeAverage`,
  `Papers.arxiv_2410_08630.matrixTimeAverage`,
  `Papers.arxiv_2410_08630.matrixTimeAverage_eq_smul_matrixPrimitive`,
  `Papers.arxiv_2410_08630.smul_matrixTimeAverage`,
  `Papers.arxiv_2410_08630.matrixTimeAverage_planarCommMatrix`,
  `Papers.arxiv_2410_08630.planarFundMatrix_zero_add_period`,
  `Papers.arxiv_2410_08630.planarFundMatrix_inv_mul_add_period`,
  `Papers.arxiv_2410_08630.monodromyOp_planarCommMatrix_eq_planarFundMatrix`,
  `Papers.arxiv_2410_08630.exp_smul_matrixTimeAverage_planarCommMatrix`,
  `Papers.arxiv_2410_08630.floquetPeriodicFactor_planarCommMatrix_eq_exp`,
  `Papers.arxiv_2410_08630.isFloquetRepresentation_planarCommMatrix`,
  `Papers.arxiv_2410_08630.isRoot_charpoly_matrixTimeAverage_planarCommMatrix_complex_iff`,
  `Papers.arxiv_2410_08630.isRoot_charpoly_matrixTimeAverage_planarCommMatrix_real_iff`.
* Section 4 bullets (lines 350–365) & `\label{36}`:
  `Papers.arxiv_2410_08630.tendsto_norm_planarFundMatrix_mulVec_atTop_of_neg`,
  `Papers.arxiv_2410_08630.tendsto_planarFundMatrix_mulVec_zero_of_neg`,
  `Papers.arxiv_2410_08630.exists_oscillating_zero_planarFundMatrix_mulVec_of_neg`,
  `Papers.arxiv_2410_08630.exists_norm_planarFundMatrix_mulVec_le_of_average_eq_zero`,
  `Papers.arxiv_2410_08630.im_eq_zero_of_isRoot_charpoly_matrixTimeAverage_planarCommMatrix`,
`Papers.arxiv_2410_08630.forall_eq_zero_or_eventually_ne_zero_planarFundMatrix_mulVec_of_nonneg`,
  `Papers.arxiv_2410_08630.forall_eq_zero_or_eventually_ne_zero_planarFundMatrix_mulVec_of_pos`,
  `Papers.arxiv_2410_08630.isRoot_charpoly_matrixTimeAverage_planarCommMatrix_zero_iff`.

## Formalization Notes

In `arXiv:2410.08630v1`, Section 4 contains four substantive statement discrepancies (alongside
minor slips: Eq. `(24)` writes `y(t) := P(t) x(t)` for `y(t) := P⁻¹(t) x(t)`, Eq. `(26)` writes
`y(y)` for `y(t)`, Eq. `(29)` omits `λ_k`, and line 325 writes `D(t₀) = I` for `D(t₀) = 0`):
1. Equation `(33)` writes `exp(D(T)) = exp(T • B) ↔ B = (1 / T) • D(T)`. While `⟸` holds, the
   converse `⟹` fails because the matrix exponential is non-injective
   (`Papers.arxiv_2410_08630.erratum3_eq33_nonunique_log_counterexample`).
2. Bullet 2 of Section 4 (line 354) states without qualification that if
   `timeAverage a₁₁ T + (β / 2) * timeAverage a₁₂ T = 0`, all solutions are bounded. This holds
   when `4 * α + β ^ 2 < 0` or `timeAverage a₁₂ T = 0`
   (`Papers.arxiv_2410_08630.exists_norm_planarFundMatrix_mulVec_le_of_average_eq_zero`),
   but fails for hyperbolic (`0 < 4 * α + β ^ 2`) and parabolic (`4 * α + β ^ 2 = 0`) periodic
   systems with `timeAverage a₁₂ T ≠ 0`
   (`Papers.arxiv_2410_08630.erratum3_bounded_counterexamples`).
3. Bullet 3 of Section 4 (line 356) states without mean hypothesis that if `γ` is real
   (`0 ≤ 4 * α + β ^ 2`), there are no oscillatory solutions. This holds when
   `timeAverage a₁₂ T ≠ 0`, via
`Papers.arxiv_2410_08630.forall_eq_zero_or_eventually_ne_zero_planarFundMatrix_mulVec_of_nonneg`,
   but fails when `timeAverage a₁₂ T = 0`, e.g., for `a₁₁ = 0`, `a₁₂ = cos t`, `α = 1, β = 0`
   (`Papers.arxiv_2410_08630.erratum3_real_gamma_oscillatory_counterexample`).
4. Bullet 4 of Section 4 (Eq. `(36)`, line 361) states that for `α = 0`,
   `λ_+ = timeAverage a₁₁ T + (β / 2) * timeAverage a₁₂ T` and `λ_- = timeAverage a₁₁ T`. Since
   `γ = |β| / 2` when `α = 0`, Eq. `(34)` gives `{β / 2 ± |β| / 2} = {β, 0}`, so the upper
   Floquet exponent is `timeAverage a₁₁ T + β * timeAverage a₁₂ T`
   (`Papers.arxiv_2410_08630.isRoot_charpoly_matrixTimeAverage_planarCommMatrix_zero_iff`,
   `Papers.arxiv_2410_08630.erratum3_eq36_alpha_zero_counterexample`).
-/

public section

namespace Papers.arxiv_2410_08630

open Set intervalIntegral Polynomial
open scoped Matrix Matrix.Norms.Operator Topology

section PrivateHelpers

private lemma hasDerivAt_matrix_rclike_iff {m n 𝕜 : Type*} [Finite m] [Finite n] [RCLike 𝕜]
    {f : ℝ → Matrix m n 𝕜} {f' : Matrix m n 𝕜} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j, HasDerivAt (fun s ↦ f s i j) (f' i j) t := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n
  exact (hasDerivAt_pi (φ := fun s i ↦ f s i) (φ' := fun i ↦ f' i)).trans
    (forall_congr' fun _ ↦ hasDerivAt_pi)

private lemma hasDerivAt_mulVec_rclike {m n 𝕜 : Type*} [Finite m] [Fintype n] [RCLike 𝕜]
    {M : ℝ → Matrix m n 𝕜} {M' : Matrix m n 𝕜} {v : ℝ → n → 𝕜} {v' : n → 𝕜} {t : ℝ}
    (hM : HasDerivAt M M' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ M s *ᵥ v s) (M' *ᵥ v t + M t *ᵥ v') t := by
  let _ := Fintype.ofFinite m
  rw [hasDerivAt_pi]; intro i
  have hMi := fun j ↦ hasDerivAt_matrix_rclike_iff.1 hM i j
  have hvj := hasDerivAt_pi.1 hv
  have hd := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ (hMi j).mul (hvj j)
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    simp [Matrix.mulVec, dotProduct])).congr_deriv
    (by simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib])

private lemma exp_reindex_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (X : Matrix m m ℂ) :
    NormedSpace.exp (Matrix.reindex e e X) = Matrix.reindex e e (NormedSpace.exp X) := by
  ext i j
  refine Matrix.exp_apply_eq_of_forall_pow_apply_eq (Matrix.reindex e e X) X i j
    (e.symm i) (e.symm j) fun k ↦ ?_
  have hpow := (map_pow (Matrix.reindexAlgEquiv ℂ ℂ e) X k).symm
  simpa only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply] using
    congrFun (congrFun hpow i) j

private lemma exists_bound_of_continuous_periodic {φ : ℝ → ℝ} (hφ : Continuous φ) {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic φ T) :
    ∃ M ≥ 0, ∀ t : ℝ, |φ t| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ.continuousOn (s := Icc 0 T))
  refine ⟨max M₀ 0, le_max_right M₀ 0, fun t ↦ ?_⟩
  let r := Int.fract (t / T) * T
  rw [← Int.fract_div_mul_self_add_zsmul_eq T t hT.ne', hper.zsmul ⌊t / T⌋ r]
  exact (hM₀ r (mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T t hT))).trans (le_max_left M₀ 0)

end PrivateHelpers

/-! ### General `n × n` Periodic Systems -/

section BanachFloquetPeriodicity

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- Exponential factorization `Φ(t) = P(t) * NormedSpace.exp (t • Q)` of `TauCeti.dysonSeriesLeft`
via `TauCeti.floquetPeriodicFactor`. -/
theorem dysonSeriesLeft_eq_floquetPeriodicFactor_mul_exp (p : ℝ → B) (Q : B) (t : ℝ) :
    TauCeti.dysonSeriesLeft p t =
      TauCeti.floquetPeriodicFactor p Q t * NormedSpace.exp (t • Q) := by
  rw [TauCeti.floquetPeriodicFactor_def, mul_assoc, ← NormedSpace.exp_add_smul Q (-t) t,
    neg_add_cancel, zero_smul, NormedSpace.exp_zero, mul_one]

/-- Period-translation identity `Φ(t + T) = Φ(t) * TauCeti.monodromyOp p T 0` for continuous
`T`-periodic `p`. -/
theorem dysonSeriesLeft_add_period_eq_mul_monodromyOp {p : ℝ → B} (hp : Continuous p) {T : ℝ}
    (hper : Function.Periodic p T) (t : ℝ) :
    TauCeti.dysonSeriesLeft p (t + T) =
      TauCeti.dysonSeriesLeft p t * TauCeti.monodromyOp p T 0 := by
  rw [TauCeti.monodromyOp_zero_right, TauCeti.dysonSeriesLeft_add_of_periodic hp hper t]

/-- Necessary and sufficient periodicity condition for the Floquet periodic factor: for continuous
`T`-periodic `p : ℝ → B`, `TauCeti.floquetPeriodicFactor p Q` is `T`-periodic if and only if
`TauCeti.dysonSeriesLeft p T = NormedSpace.exp (T • Q)`. -/
theorem periodic_floquetPeriodicFactor_iff {p : ℝ → B} (hp : Continuous p) {T : ℝ}
    (hper : Function.Periodic p T) (Q : B) :
    Function.Periodic (TauCeti.floquetPeriodicFactor p Q) T ↔
      TauCeti.dysonSeriesLeft p T = NormedSpace.exp (T • Q) :=
  ⟨fun hP ↦ (TauCeti.isFloquetRepresentation_iff.2
    ⟨hP, TauCeti.isUnit_floquetPeriodicFactor hp Q,
      dysonSeriesLeft_eq_floquetPeriodicFactor_mul_exp p Q⟩).dysonSeriesLeft_period, fun hQ ↦
    (TauCeti.isFloquetRepresentation_iff.1
      (TauCeti.isFloquetRepresentation_floquetPeriodicFactor hp hper hQ.symm)).1⟩

/-- Equivalence between `TauCeti.IsFloquetRepresentation p T (floquetPeriodicFactor p Q) Q` and
`TauCeti.dysonSeriesLeft p T = NormedSpace.exp (T • Q)`. -/
theorem isFloquetRepresentation_floquetPeriodicFactor_iff {p : ℝ → B} (hp : Continuous p) {T : ℝ}
    (hper : Function.Periodic p T) (Q : B) :
    TauCeti.IsFloquetRepresentation p T (TauCeti.floquetPeriodicFactor p Q) Q ↔
      TauCeti.dysonSeriesLeft p T = NormedSpace.exp (T • Q) :=
  ⟨TauCeti.IsFloquetRepresentation.dysonSeriesLeft_period, fun hQ ↦
    TauCeti.isFloquetRepresentation_floquetPeriodicFactor hp hper hQ.symm⟩

end BanachFloquetPeriodicity

section MultiplierExponentRelation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Eigenvector multiplier–exponent relation: if `B *ᵥ v = lam • v` for `B : Matrix n n ℂ`, then
`NormedSpace.exp (T • B) *ᵥ v = Complex.exp (lam * T) • v`. -/
theorem exp_smul_mulVec_of_mulVec_eq_smul (B : Matrix n n ℂ) (T : ℝ) {lam : ℂ} {v : n → ℂ}
    (hv : B *ᵥ v = lam • v) :
    NormedSpace.exp (T • B) *ᵥ v = Complex.exp (lam * T) • v := by
  let x : ℝ → n → ℂ := fun s ↦ Complex.exp (lam * s) • v
  have hx (s : ℝ) : HasDerivAt x ((fun _ : ℝ ↦ B) s *ᵥ x s) s := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ lam * (τ : ℂ)) lam s :=
      ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul lam).congr_deriv (by simp)
    have hcexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (lam * (τ : ℂ)))
        (Complex.exp (lam * s) * lam) s :=
      ((Complex.hasDerivAt_exp (lam * s)).scomp s hlin).congr_deriv (by simp [mul_comm])
    have hw : HasDerivAt x ((Complex.exp (lam * s) * lam) • v) s := by
      rw [hasDerivAt_pi]; intro i
      simpa only [x, Pi.smul_apply, smul_eq_mul] using hcexp.mul_const (v i)
    exact hw.congr_deriv (by dsimp only [x]; rw [Matrix.mulVec_smul, hv, smul_smul])
  have heq := TauCeti.eq_dysonSeriesLeft_mulVec_complex (A := fun _ ↦ B) continuous_const hx T
  rw [show x 0 = v by simp [x], TauCeti.dysonSeriesLeft_const] at heq
  exact heq.symm

/-- Monodromy eigenvector identity for a Floquet representation `(P, B)`: if `B *ᵥ v = lam • v`,
then `TauCeti.dysonSeriesLeft A T *ᵥ v = Complex.exp (lam * T) • v`. -/
theorem dysonSeriesLeft_mulVec_of_isFloquetRepresentation_eigenvector {A P : ℝ → Matrix n n ℂ}
    {T : ℝ} {B : Matrix n n ℂ} (hfl : TauCeti.IsFloquetRepresentation A T P B) {lam : ℂ}
    {v : n → ℂ} (hv : B *ᵥ v = lam • v) :
    TauCeti.dysonSeriesLeft A T *ᵥ v = Complex.exp (lam * T) • v :=
  hfl.dysonSeriesLeft_period ▸ exp_smul_mulVec_of_mulVec_eq_smul B T hv

/-- Multiset spectral mapping identity `(NormedSpace.exp (T • B)).charpoly.roots =
B.charpoly.roots.map (fun lam ↦ Complex.exp (lam * T))` preserving algebraic multiplicities. -/
theorem roots_charpoly_exp_smul (B : Matrix n n ℂ) (T : ℝ) :
    (NormedSpace.exp (T • B)).charpoly.roots =
      B.charpoly.roots.map (fun lam ↦ Complex.exp (lam * T)) := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let B' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := Matrix.reindex e e B
  have hTB' : Matrix.reindex e e (T • B) = T • B' := by ext i j; simp [B']
  have hexp_re : Matrix.reindex e e (NormedSpace.exp (T • B)) = NormedSpace.exp (T • B') := by
    rw [← exp_reindex_eq e (T • B), hTB']
  rw [← Matrix.charpoly_reindex e (NormedSpace.exp (T • B)), hexp_re, ← Matrix.charpoly_reindex e B]
  obtain ⟨U, hU, htri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular B'
  let M := star U * B' * U
  have htri_TM : (T • M).IsUpperTriangular := fun i j hji ↦ by simp [M, htri hji]
  let u : (Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ)ˣ :=
    ⟨U, star U, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.mem_unitaryGroup_iff'.mp hU⟩
  have hconj_exp : star U * NormedSpace.exp (T • B') * U = NormedSpace.exp (T • M) := by
    have hu := (Matrix.exp_units_conj' u (T • B')).symm
    have hTM_eq : (↑u⁻¹ : Matrix _ _ ℂ) * (T • B') * (u : Matrix _ _ ℂ) = T • M := by
      change star U * (T • B') * U = T • (star U * B' * U); rw [Matrix.mul_smul, Matrix.smul_mul]
    rwa [hTM_eq] at hu
  have htri_exp : (star U * NormedSpace.exp (T • B') * U).IsUpperTriangular :=
    hconj_exp ▸ htri_TM.exp
  rw [Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU htri_exp,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU htri,
    Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  change (star U * NormedSpace.exp (T • B') * U) i i = Complex.exp (M i i * T)
  rw [hconj_exp, Matrix.IsUpperTriangular.exp_apply_diag htri_TM i, Complex.exp_eq_exp_ℂ]
  simp [Complex.real_smul, mul_comm]

/-- Characteristic-root multiplier–exponent equivalence: `ρ : ℂ` is a root of
`(NormedSpace.exp (T • B)).charpoly` if and only if `ρ = Complex.exp (lam * T)` for a root `lam`
of `B.charpoly`. -/
theorem isRoot_charpoly_exp_smul_iff (B : Matrix n n ℂ) (T : ℝ) (ρ : ℂ) :
    (NormedSpace.exp (T • B)).charpoly.IsRoot ρ ↔
      ∃ lam : ℂ, B.charpoly.IsRoot lam ∧ ρ = Complex.exp (lam * T) := by
  rw [← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, roots_charpoly_exp_smul,
    Multiset.mem_map]
  exact ⟨fun ⟨lam, hlam, hρ⟩ ↦ ⟨lam, Polynomial.isRoot_of_mem_roots hlam, hρ.symm⟩,
    fun ⟨lam, hlam, hρ⟩ ↦ ⟨lam, (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).2 hlam,
      hρ.symm⟩⟩

/-- Monodromy characteristic-root equivalence for a Floquet representation `(P, B)` of `A`. -/
theorem isRoot_charpoly_dysonSeriesLeft_of_isFloquetRepresentation_iff {A P : ℝ → Matrix n n ℂ}
    {T : ℝ} {B : Matrix n n ℂ} (hfl : TauCeti.IsFloquetRepresentation A T P B) (ρ : ℂ) :
    (TauCeti.dysonSeriesLeft A T).charpoly.IsRoot ρ ↔
      ∃ lam : ℂ, B.charpoly.IsRoot lam ∧ ρ = Complex.exp (lam * T) :=
  hfl.dysonSeriesLeft_period ▸ isRoot_charpoly_exp_smul_iff B T ρ

end MultiplierExponentRelation

/-! ### Matrix Kinematic Floquet Reduction -/

section MatrixKinematicReduction

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

private lemma floquetPeriodicFactor_mul_inv_matrix {A : ℝ → Matrix n n 𝕜} (hA : Continuous A)
    (B : Matrix n n 𝕜) (t : ℝ) :
    TauCeti.floquetPeriodicFactor A B t * (TauCeti.floquetPeriodicFactor A B t)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).1 (TauCeti.isUnit_floquetPeriodicFactor hA B t))

private lemma inv_floquetPeriodicFactor_mul_matrix {A : ℝ → Matrix n n 𝕜} (hA : Continuous A)
    (B : Matrix n n 𝕜) (t : ℝ) :
    (TauCeti.floquetPeriodicFactor A B t)⁻¹ * TauCeti.floquetPeriodicFactor A B t = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).1 (TauCeti.isUnit_floquetPeriodicFactor hA B t))

private lemma inv_floquetPeriodicFactor_eq_exp_mul_dysonSeries {A : ℝ → Matrix n n 𝕜}
    (hA : Continuous A) (B : Matrix n n 𝕜) (t : ℝ) :
    (TauCeti.floquetPeriodicFactor A B t)⁻¹ =
      NormedSpace.exp (t • B) * TauCeti.dysonSeries (-A) t := by
  let _ : NormedAlgebra ℚ 𝕜 := NormedAlgebra.restrictScalars ℚ ℝ 𝕜
  let Q := NormedSpace.exp (t • B) * TauCeti.dysonSeries (-A) t
  have hQP : Q * TauCeti.floquetPeriodicFactor A B t = 1 := by
    rw [TauCeti.floquetPeriodicFactor_def, Matrix.mul_assoc (NormedSpace.exp (t • B)),
      ← Matrix.mul_assoc (TauCeti.dysonSeries (-A) t),
      TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hA t, Matrix.one_mul, neg_smul]
    exact Matrix.exp_mul_exp_neg (t • B)
  calc (TauCeti.floquetPeriodicFactor A B t)⁻¹
      = (Q * TauCeti.floquetPeriodicFactor A B t) * (TauCeti.floquetPeriodicFactor A B t)⁻¹ := by
          rw [hQP, Matrix.one_mul]
    _ = Q := by rw [Matrix.mul_assoc, floquetPeriodicFactor_mul_inv_matrix hA B t, Matrix.mul_one]

/-- Invertible Floquet state-vector change of variables `y t = P(t)⁻¹ *ᵥ x t ↔ x t = P(t) *ᵥ y t`
over `ℝ` or `ℂ`. -/
theorem eq_inv_floquetPeriodicFactor_mulVec_iff {A : ℝ → Matrix n n 𝕜} (hA : Continuous A)
    (B : Matrix n n 𝕜) (x y : ℝ → n → 𝕜) (t : ℝ) :
    y t = (TauCeti.floquetPeriodicFactor A B t)⁻¹ *ᵥ x t ↔
      x t = TauCeti.floquetPeriodicFactor A B t *ᵥ y t :=
  ⟨fun hy ↦ by rw [hy, Matrix.mulVec_mulVec, floquetPeriodicFactor_mul_inv_matrix hA B t,
      Matrix.one_mulVec],
    fun hx ↦ by rw [hx, Matrix.mulVec_mulVec, inv_floquetPeriodicFactor_mul_matrix hA B t,
      Matrix.one_mulVec]⟩

/-- Algebraic Floquet generator cancellation: substituting `P'(t) = A(t) P(t) - P(t) B` into
`P(t)⁻¹ * (A(t) P(t) - P'(t))` yields `B`. -/
theorem inv_floquetPeriodicFactor_mul_sub_eq {A : ℝ → Matrix n n 𝕜} (hA : Continuous A)
    (B : Matrix n n 𝕜) (t : ℝ) :
    (TauCeti.floquetPeriodicFactor A B t)⁻¹ *
        (A t * TauCeti.floquetPeriodicFactor A B t -
          (A t * TauCeti.floquetPeriodicFactor A B t - TauCeti.floquetPeriodicFactor A B t * B)) =
      B := by
  rw [sub_sub_cancel, ← Matrix.mul_assoc, inv_floquetPeriodicFactor_mul_matrix hA B t,
    Matrix.one_mul]

/-- Matrix kinematic Floquet reduction over `ℝ` and `ℂ`: if
`x t = TauCeti.floquetPeriodicFactor A B t *ᵥ y t` for all `t`, then `x` solves
`x'(t) = A(t) *ᵥ x(t)` on `ℝ` if and only if `y` solves `y'(t) = B *ᵥ y(t)` on `ℝ`. -/
theorem hasDerivAt_floquetPeriodicFactor_mulVec_iff {A : ℝ → Matrix n n 𝕜} (hA : Continuous A)
    (B : Matrix n n 𝕜) {x y : ℝ → n → 𝕜}
    (hxy : ∀ t, x t = TauCeti.floquetPeriodicFactor A B t *ᵥ y t) :
    (∀ t, HasDerivAt x (A t *ᵥ x t) t) ↔ ∀ t, HasDerivAt y (B *ᵥ y t) t := by
  constructor
  · intro hx t
    let Q : ℝ → Matrix n n 𝕜 := fun s ↦ NormedSpace.exp (s • B) * TauCeti.dysonSeries (-A) s
    have hy_eq : y = fun s ↦ Q s *ᵥ x s := funext fun s ↦ funext fun i ↦ by
      have hy_s := (eq_inv_floquetPeriodicFactor_mulVec_iff hA B x y s).2 (hxy s)
      rw [inv_floquetPeriodicFactor_eq_exp_mul_dysonSeries hA B s] at hy_s
      exact congrFun hy_s i
    have hQ : HasDerivAt Q (B * Q t - Q t * A t) t :=
      (((hasDerivAt_exp_smul_const' (𝕂 := ℝ) B t).mul
        (TauCeti.hasDerivAt_dysonSeries hA.neg t)).congr_deriv
        (by dsimp only [Q]; rw [Pi.neg_apply]; noncomm_ring))
    have hd := hasDerivAt_mulVec_rclike hQ (hx t)
    rw [← hy_eq] at hd
    refine hd.congr_deriv ?_
    have hyt : Q t *ᵥ x t = y t := (congrFun hy_eq t).symm
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec (x t) B (Q t),
      ← Matrix.mulVec_mulVec (x t) (Q t) (A t), hyt, sub_add_cancel]
  · intro hy t
    have hx_eq : x = fun s ↦ TauCeti.floquetPeriodicFactor A B s *ᵥ y s := funext hxy
    have hd := hasDerivAt_mulVec_rclike (TauCeti.hasDerivAt_floquetPeriodicFactor hA B t) (hy t)
    rw [← hx_eq] at hd
    exact hd.congr_deriv (by rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec (y t) (A t),
      ← Matrix.mulVec_mulVec (y t) _ B, sub_add_cancel, ← hxy t])

end MatrixKinematicReduction

/-! ### Liouville–Jacobi Trace and Multiplier Relations -/

section LiouvilleJacobiFloquet

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma det_map_ofReal (M : Matrix n n ℝ) : (M.map Complex.ofReal).det = (M.det : ℂ) := by
  rw [← Complex.coe_algebraMap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

/-- Complex Floquet multiplier product formula: for continuous `T`-periodic `A : ℝ → Matrix n n ℝ`,
the product of the characteristic multipliers of `TauCeti.monodromyOp A T t₀` equals
`Complex.exp (∫ s in 0..T, ((A s).trace : ℂ))`. -/
theorem prod_roots_charpoly_monodromy_eq_exp_integral_trace {A : ℝ → Matrix n n ℝ}
    (hA : Continuous A) {T : ℝ} (hper : Function.Periodic A T) (t₀ : ℝ) :
    (((TauCeti.monodromyOp A T t₀).map Complex.ofReal).charpoly.roots).prod =
      Complex.exp (∫ s in 0..T, ((A s).trace : ℂ)) := by
  rw [← Matrix.det_eq_prod_roots_charpoly, det_map_ofReal,
    TauCeti.det_monodromyOp_eq_exp_integral_trace hA hper t₀, Complex.ofReal_exp,
    intervalIntegral.integral_ofReal]

/-- Floquet exponent sum congruence modulo `2 π i / T`: for continuous `A : ℝ → Matrix n n ℝ`,
`T ≠ 0`, and `B : Matrix n n ℂ` satisfying
`NormedSpace.exp (T • B) = (TauCeti.dysonSeriesLeft A T).map Complex.ofReal`,
`B.charpoly.roots.sum` equals `B.trace` and `(1 / T) * ∫ s in 0..T, (A s).trace + k * (2 π I / T)`
for some `k : ℤ`. -/
theorem exists_int_sum_roots_charpoly_floquetGen_eq {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    {T : ℝ} (hT : T ≠ 0) {B : Matrix n n ℂ}
    (hB : NormedSpace.exp (T • B) = (TauCeti.dysonSeriesLeft A T).map Complex.ofReal) :
    B.charpoly.roots.sum = B.trace ∧ ∃ k : ℤ, B.charpoly.roots.sum =
      (1 / (T : ℂ)) * (∫ s in 0..T, ((A s).trace : ℂ)) +
        (k : ℂ) * (2 * Real.pi * Complex.I / (T : ℂ)) := by
  have hsum : B.charpoly.roots.sum = B.trace := (Matrix.trace_eq_sum_roots_charpoly B).symm
  have hdet_lhs : (NormedSpace.exp (T • B)).det = Complex.exp ((T : ℂ) * B.trace) := by
    rw [Matrix.det_exp, Matrix.trace_smul, Complex.real_smul, Complex.exp_eq_exp_ℂ]
  have hexp_eq : Complex.exp ((T : ℂ) * B.trace) =
      Complex.exp (∫ s in 0..T, ((A s).trace : ℂ)) := by
    rw [← hdet_lhs, hB, det_map_ofReal, TauCeti.det_dysonSeriesLeft_matrix hA T,
      Complex.ofReal_exp, intervalIntegral.integral_ofReal]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp_eq
  have hTℂ : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT
  exact ⟨hsum, k, by rw [hsum]; apply mul_left_cancel₀ hTℂ; rw [hk]; field_simp [hTℂ]⟩

/-- Unconditional existence of a single-period complex Floquet representation `(P, B)` together
with the trace-integral congruence modulo `2 π i / T` for any continuous `T`-periodic
`A : ℝ → Matrix n n ℝ` with `T ≠ 0`. -/
theorem exists_isFloquetRepresentation_and_sum_roots_charpoly_eq {A : ℝ → Matrix n n ℝ}
    (hA : Continuous A) {T : ℝ} (hT : T ≠ 0) (hper : Function.Periodic A T) :
    ∃ (P : ℝ → Matrix n n ℂ) (B : Matrix n n ℂ),
      TauCeti.IsFloquetRepresentation (fun t ↦ (A t).map Complex.ofReal) T P B ∧
        NormedSpace.exp (T • B) = (TauCeti.dysonSeriesLeft A T).map Complex.ofReal ∧
        ∃ k : ℤ, B.charpoly.roots.sum = (1 / (T : ℂ)) * (∫ s in 0..T, ((A s).trace : ℂ)) +
          (k : ℂ) * (2 * Real.pi * Complex.I / (T : ℂ)) := by
  let Aℂ : ℝ → Matrix n n ℂ := fun t ↦ (A t).map Complex.ofReal
  have hAℂ : Continuous Aℂ := continuous_matrix fun i j ↦
    Complex.continuous_ofReal.comp ((continuous_apply j).comp ((continuous_apply i).comp hA))
  obtain ⟨P, B, hfl, _, _⟩ := TauCeti.exists_isFloquetRepresentation_of_continuous_periodic
    hAℂ hT (fun t ↦ by simp only [Aℂ, hper t])
  have hdyson_map (t : ℝ) :
      (TauCeti.dysonSeriesLeft A t).map Complex.ofReal = TauCeti.dysonSeriesLeft Aℂ t := by
    have hd_A := TauCeti.hasDerivAt_dysonSeriesLeft hA
    have hderiv (s : ℝ) : HasDerivAt (fun τ ↦ (TauCeti.dysonSeriesLeft A τ).map Complex.ofReal)
        (Aℂ s * (TauCeti.dysonSeriesLeft A s).map Complex.ofReal) s :=
      hasDerivAt_matrix_rclike_iff.2 fun i j ↦
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_matrix_rclike_iff.1 (hd_A s) i j)).congr_deriv
          (by simp [Aℂ, Matrix.mul_apply])
    have h0 : (TauCeti.dysonSeriesLeft A 0).map Complex.ofReal = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    simpa only [h0, Matrix.mul_one] using TauCeti.eq_dysonSeriesLeft_mul hAℂ hderiv t
  have hB : NormedSpace.exp (T • B) = (TauCeti.dysonSeriesLeft A T).map Complex.ofReal := by
    rw [hdyson_map T, hfl.dysonSeriesLeft_period]; rfl
  exact ⟨P, B, hfl, hB, (exists_int_sum_roots_charpoly_floquetGen_eq hA hT hB).2⟩

end LiouvilleJacobiFloquet

/-! ### Time Averages & Commuting `2 × 2` Floquet Theorem -/

section TimeAverage

/-- The scalar time average `(1 / T) * ∫ s in 0..T, h s` over `[0, T]`. -/
noncomputable def timeAverage (h : ℝ → ℝ) (T : ℝ) : ℝ := (1 / T) * ∫ s in 0..T, h s

/-- Unfolded integral formula for `timeAverage`. -/
theorem timeAverage_def (h : ℝ → ℝ) (T : ℝ) :
    timeAverage h T = (1 / T) * ∫ s in 0..T, h s := by rfl

@[simp, grind =]
theorem timeAverage_apply (h : ℝ → ℝ) (T : ℝ) :
    timeAverage h T = (1 / T) * ∫ s in 0..T, h s := by rfl

/-- Recovering `∫ s in 0..T, h s` as `T * timeAverage h T` when `T ≠ 0`. -/
theorem mul_timeAverage (h : ℝ → ℝ) {T : ℝ} (hT : T ≠ 0) :
    T * timeAverage h T = ∫ s in 0..T, h s := by
  rw [timeAverage_apply, ← mul_assoc, mul_one_div_cancel hT, one_mul]

/-- Entrywise time-average matrix `(1 / T) • ∫_0^T A(s) ds` over `[0, T]`. -/
noncomputable def matrixTimeAverage {n : Type*} (A : ℝ → Matrix n n ℝ) (T : ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ timeAverage (fun s ↦ A s i j) T

/-- Unfolded `Matrix.of` formula for `matrixTimeAverage`. -/
theorem matrixTimeAverage_def {n : Type*} (A : ℝ → Matrix n n ℝ) (T : ℝ) :
    matrixTimeAverage A T = Matrix.of fun i j ↦ timeAverage (fun s ↦ A s i j) T := by rfl

@[simp, grind =]
theorem matrixTimeAverage_apply {n : Type*} (A : ℝ → Matrix n n ℝ) (T : ℝ) (i j : n) :
    matrixTimeAverage A T i j = timeAverage (fun s ↦ A s i j) T := by rfl

/-- Expressing `matrixTimeAverage A T` as `T⁻¹ • matrixPrimitive A 0 T`. -/
theorem matrixTimeAverage_eq_smul_matrixPrimitive {n : Type*} (A : ℝ → Matrix n n ℝ) (T : ℝ) :
    matrixTimeAverage A T = T⁻¹ • matrixPrimitive A 0 T := by ext i j; simp [one_div]

/-- Scaling `matrixTimeAverage A T` by `T ≠ 0` recovers `matrixPrimitive A 0 T`. -/
theorem smul_matrixTimeAverage {n : Type*} (A : ℝ → Matrix n n ℝ) {T : ℝ} (hT : T ≠ 0) :
    T • matrixTimeAverage A T = matrixPrimitive A 0 T := by
  rw [matrixTimeAverage_eq_smul_matrixPrimitive, smul_smul, mul_inv_cancel₀ hT, one_smul]

/-- Entrywise time averaging preserves `planarCommMatrix` with averaged coordinates
`timeAverage a₁₁ T` and `timeAverage a₁₂ T`. -/
theorem matrixTimeAverage_planarCommMatrix (α β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ}
    (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (T : ℝ) :
    matrixTimeAverage (fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)) T =
      planarCommMatrix α β (timeAverage a₁₁ T) (timeAverage a₁₂ T) := by
  rw [matrixTimeAverage_eq_smul_matrixPrimitive,
    matrixPrimitive_planarCommMatrix α β (ha₁₁.intervalIntegrable 0 T)
      (ha₁₂.intervalIntegrable 0 T), planarCommMatrix_smul]
  simp [one_div]

end TimeAverage

section CommutingPlanarFloquet

/-- Period-shift factorization `Φ(t + T) = Φ(t) * Φ(T)` for `planarFundMatrix α β a₁₁ a₁₂ 0`. -/
theorem planarFundMatrix_zero_add_period (α β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ}
    (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) {T : ℝ}
    (hper₁₁ : Function.Periodic a₁₁ T) (hper₁₂ : Function.Periodic a₁₂ T) (t : ℝ) :
    planarFundMatrix α β a₁₁ a₁₂ 0 (t + T) =
      planarFundMatrix α β a₁₁ a₁₂ 0 t * planarFundMatrix α β a₁₁ a₁₂ 0 T := by
  have hint₁ : ∫ s in 0..(t + T), a₁₁ s = (∫ s in 0..t, a₁₁ s) + ∫ s in 0..T, a₁₁ s := by
    simpa only [zero_add] using
      hper₁₁.intervalIntegral_add_eq_add 0 t (fun a b ↦ ha₁₁.intervalIntegrable a b)
  have hint₂ : ∫ s in 0..(t + T), a₁₂ s = (∫ s in 0..t, a₁₂ s) + ∫ s in 0..T, a₁₂ s := by
    simpa only [zero_add] using
      hper₁₂.intervalIntegral_add_eq_add 0 t (fun a b ↦ ha₁₂.intervalIntegrable a b)
  rw [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ 0 (t + T),
    planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ 0 t,
    planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ 0 T,
    hint₁, hint₂, planarCommMatrix_add,
    Matrix.exp_add_of_commute _ _ (commute_planarCommMatrix α β _ _ _ _)]

/-- Basepoint-independent monodromy `(Φ(t₀))⁻¹ * Φ(t₀ + T) = Φ(T)` for `planarFundMatrix` with
`T`-periodic `a₁₁, a₁₂`. -/
theorem planarFundMatrix_inv_mul_add_period (α β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ}
    (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) {T : ℝ}
    (hper₁₁ : Function.Periodic a₁₁ T) (hper₁₂ : Function.Periodic a₁₂ T) (t₀ : ℝ) :
    (planarFundMatrix α β a₁₁ a₁₂ 0 t₀)⁻¹ * planarFundMatrix α β a₁₁ a₁₂ 0 (t₀ + T) =
      planarFundMatrix α β a₁₁ a₁₂ 0 T := by
  rw [planarFundMatrix_zero_add_period α β ha₁₁ ha₁₂ hper₁₁ hper₁₂ t₀, ← Matrix.mul_assoc,
    planarFundMatrix_inv, planarFundMatrixInv_mul_planarFundMatrix, Matrix.one_mul]

/-- Identification of `TauCeti.monodromyOp` at `t₀` with `planarFundMatrix α β a₁₁ a₁₂ 0 T` for
continuous `T`-periodic `a₁₁, a₁₂`. -/
theorem monodromyOp_planarCommMatrix_eq_planarFundMatrix (α β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ}
    (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) {T : ℝ}
    (hper₁₁ : Function.Periodic a₁₁ T) (hper₁₂ : Function.Periodic a₁₂ T) (t₀ : ℝ) :
    TauCeti.monodromyOp (fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)) T t₀ =
      planarFundMatrix α β a₁₁ a₁₂ 0 T := by
  rw [TauCeti.monodromyOp_def, ← planarFundMatrix_eq_linearPropagator α β ha₁₁ ha₁₂ t₀ (t₀ + T),
    planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ t₀ (t₀ + T),
    planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ 0 T,
    hper₁₁.intervalIntegral_add_eq t₀ 0, hper₁₂.intervalIntegral_add_eq t₀ 0, zero_add]

/-- Commuting monodromy-average exponential identity: for `T ≠ 0`,
`NormedSpace.exp (T • matrixTimeAverage A T) = planarFundMatrix α β a₁₁ a₁₂ 0 T`. -/
theorem exp_smul_matrixTimeAverage_planarCommMatrix (α β : ℝ) (a₁₁ a₁₂ : ℝ → ℝ) {T : ℝ}
    (hT : T ≠ 0) :
    NormedSpace.exp (T • matrixTimeAverage (fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)) T) =
      planarFundMatrix α β a₁₁ a₁₂ 0 T := by
  rw [smul_matrixTimeAverage _ hT, planarFundMatrix_def]

/-- Closed-form exponential formula `P(t) = exp (D(t) - t • B)` for `TauCeti.floquetPeriodicFactor`
on `A(s) = planarCommMatrix α β (a₁₁ s) (a₁₂ s)` and `B = matrixTimeAverage A T`. -/
theorem floquetPeriodicFactor_planarCommMatrix_eq_exp (α β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ}
    (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (T t : ℝ) :
    let A := fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)
    let B := matrixTimeAverage A T
    TauCeti.floquetPeriodicFactor A B t = NormedSpace.exp (matrixPrimitive A 0 t - t • B) := by
  intro A B
  have hcomm : Commute (matrixPrimitive A 0 t) ((-t) • B) := by
    dsimp only [A]
    rw [matrixPrimitive_planarCommMatrix α β (ha₁₁.intervalIntegrable 0 t)
        (ha₁₂.intervalIntegrable 0 t),
      show (-t) • B = planarCommMatrix α β ((-t) * timeAverage a₁₁ T) ((-t) * timeAverage a₁₂ T) by
        rw [show B = planarCommMatrix α β (timeAverage a₁₁ T) (timeAverage a₁₂ T) from
          matrixTimeAverage_planarCommMatrix α β ha₁₁ ha₁₂ T, planarCommMatrix_smul]]
    exact commute_planarCommMatrix α β _ _ _ _
  have hmul : NormedSpace.exp (matrixPrimitive A 0 t) * NormedSpace.exp ((-t) • B) =
      NormedSpace.exp (matrixPrimitive A 0 t - t • B) := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm, neg_smul, sub_eq_add_neg]
  rw [TauCeti.floquetPeriodicFactor_def,
    ← planarFundMatrix_zero_eq_dysonSeriesLeft α β ha₁₁ ha₁₂ t, planarFundMatrix_def]
  exact hmul

/-- Single-period real Floquet theorem for commuting planar periodic systems: for continuous
`T`-periodic `a₁₁, a₁₂` with `T ≠ 0`, `(TauCeti.floquetPeriodicFactor A B, B)` with
`B = matrixTimeAverage A T` is a single-period real Floquet representation of
`A(s) = planarCommMatrix α β (a₁₁ s) (a₁₂ s)`. -/
theorem isFloquetRepresentation_planarCommMatrix (α β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ}
    (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) {T : ℝ} (hT : T ≠ 0)
    (hper₁₁ : Function.Periodic a₁₁ T) (hper₁₂ : Function.Periodic a₁₂ T) :
    let A := fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)
    let B := matrixTimeAverage A T
    TauCeti.IsFloquetRepresentation A T (TauCeti.floquetPeriodicFactor A B) B := by
  intro A B
  have hQ : NormedSpace.exp (T • B) = TauCeti.dysonSeriesLeft A T := by
    rw [exp_smul_matrixTimeAverage_planarCommMatrix α β a₁₁ a₁₂ hT,
      planarFundMatrix_zero_eq_dysonSeriesLeft α β ha₁₁ ha₁₂ T]
  exact TauCeti.isFloquetRepresentation_floquetPeriodicFactor
    (continuous_planarCommMatrix α β ha₁₁ ha₁₂)
    (fun s ↦ by dsimp only [A]; rw [hper₁₁ s, hper₁₂ s]) hQ

private lemma isRoot_charpoly_planarCommMatrix_field_iff {K : Type*} [Field K] [CharZero K]
    (α β u v lam : K) :
    (planarCommMatrix α β u v).charpoly.IsRoot lam ↔
      (v • planarTracelessGen α β).charpoly.IsRoot (lam - (u + β / 2 * v)) := by
  rw [planarCommMatrix_eq_smul_one_add, Polynomial.IsRoot.def, Polynomial.IsRoot.def,
    Matrix.eval_charpoly, Matrix.eval_charpoly]
  have hmat : Matrix.scalar (Fin 2) lam - ((u + β / 2 * v) • 1 + v • planarTracelessGen α β) =
      Matrix.scalar (Fin 2) (lam - (u + β / 2 * v)) - v • planarTracelessGen α β := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hmat]

/-- Complex Floquet-exponent characterization for `matrixTimeAverage` on `planarCommMatrix`
for any `γ : ℂ` satisfying `γ ^ 2 = ((4 * α + β ^ 2 : ℝ) : ℂ) / 4`. -/
theorem isRoot_charpoly_matrixTimeAverage_planarCommMatrix_complex_iff (α β : ℝ)
    {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (T : ℝ) {γ : ℂ}
    (hγ : γ ^ 2 = ((4 * α + β ^ 2 : ℝ) : ℂ) / 4) (lam : ℂ) :
    ((matrixTimeAverage (fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)) T).map
        Complex.ofReal).charpoly.IsRoot lam ↔
      lam = (timeAverage a₁₁ T : ℂ) + (β / 2 : ℂ) * (timeAverage a₁₂ T : ℂ) +
          γ * (timeAverage a₁₂ T : ℂ) ∨
        lam = (timeAverage a₁₁ T : ℂ) + (β / 2 : ℂ) * (timeAverage a₁₂ T : ℂ) -
          γ * (timeAverage a₁₂ T : ℂ) := by
  have hmap : (matrixTimeAverage (fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)) T).map
      Complex.ofReal =
      planarCommMatrix (α : ℂ) (β : ℂ) (timeAverage a₁₁ T : ℂ) (timeAverage a₁₂ T : ℂ) := by
    rw [matrixTimeAverage_planarCommMatrix α β ha₁₁ ha₁₂ T]
    exact planarCommMatrix_map (algebraMap ℝ ℂ) α β (timeAverage a₁₁ T) (timeAverage a₁₂ T)
  have hγ' : γ ^ 2 = (4 * (α : ℂ) + (β : ℂ) ^ 2) / 4 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_pow] using hγ
  rw [hmap, isRoot_charpoly_planarCommMatrix_field_iff,
    isRoot_charpoly_smul_planarTracelessGen_complex_iff hγ', sub_eq_iff_eq_add',
    sub_eq_iff_eq_add']
  exact or_congr (by constructor <;> intro h <;> linear_combination h)
    (by constructor <;> intro h <;> linear_combination h)

/-- Real Floquet-exponent characterization for `matrixTimeAverage` on `planarCommMatrix`
when `0 ≤ 4 * α + β ^ 2`. -/
theorem isRoot_charpoly_matrixTimeAverage_planarCommMatrix_real_iff {α β : ℝ}
    (hΔ : 0 ≤ 4 * α + β ^ 2) {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂)
    (T μ : ℝ) :
    (matrixTimeAverage (fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)) T).charpoly.IsRoot μ ↔
      μ = timeAverage a₁₁ T + β / 2 * timeAverage a₁₂ T +
          planarGamma α β * timeAverage a₁₂ T ∨
        μ = timeAverage a₁₁ T + β / 2 * timeAverage a₁₂ T -
          planarGamma α β * timeAverage a₁₂ T := by
  rw [matrixTimeAverage_planarCommMatrix α β ha₁₁ ha₁₂ T,
    isRoot_charpoly_planarCommMatrix_field_iff,
    isRoot_charpoly_smul_planarTracelessGen_iff hΔ, sub_eq_iff_eq_add', sub_eq_iff_eq_add']
  exact or_congr (by constructor <;> intro h <;> linarith)
    (by constructor <;> intro h <;> linarith)

end CommutingPlanarFloquet

/-! ### Qualitative Stability and Oscillation Regimes -/

section QualitativeRegimes

private lemma periodic_primitive_sub_timeAverage {h : ℝ → ℝ} (hh : Continuous h) {T : ℝ}
    (hT : T ≠ 0) (hper : Function.Periodic h T) :
    Function.Periodic (fun t ↦ (∫ s in 0..t, h s) - t * timeAverage h T) T := by
  intro t; dsimp only
  have hint : ∫ s in 0..(t + T), h s = (∫ s in 0..t, h s) + ∫ s in 0..T, h s := by
    simpa only [zero_add] using
      hper.intervalIntegral_add_eq_add 0 t (fun a b ↦ hh.intervalIntegrable a b)
  rw [hint, add_mul, mul_timeAverage h hT]; ring

private lemma exists_bound_primitive_sub_timeAverage {h : ℝ → ℝ} (hh : Continuous h) {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic h T) :
    ∃ M ≥ 0, ∀ t : ℝ, |(∫ s in 0..t, h s) - t * timeAverage h T| ≤ M :=
  exists_bound_of_continuous_periodic
    ((continuous_primitive (fun a b ↦ hh.intervalIntegrable a b) 0).sub
      (continuous_id.mul continuous_const))
    hT (periodic_primitive_sub_timeAverage hh hT.ne' hper)

private lemma exists_bound_combo_sub_avg (β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁)
    (ha₁₂ : Continuous a₁₂) {T : ℝ} (hT : 0 < T) (hper₁₁ : Function.Periodic a₁₁ T)
    (hper₁₂ : Function.Periodic a₁₂ T) :
    ∃ M ≥ 0, ∀ t : ℝ, |((∫ s in 0..t, a₁₁ s) + β / 2 * ∫ s in 0..t, a₁₂ s) -
      (timeAverage a₁₁ T + β / 2 * timeAverage a₁₂ T) * t| ≤ M := by
  obtain ⟨M₁, _, hM₁⟩ := exists_bound_primitive_sub_timeAverage ha₁₁ hT hper₁₁
  obtain ⟨M₂, _, hM₂⟩ := exists_bound_primitive_sub_timeAverage ha₁₂ hT hper₁₂
  refine ⟨M₁ + |β / 2| * M₂, by positivity, fun t ↦ ?_⟩
  rw [show ((∫ s in 0..t, a₁₁ s) + β / 2 * ∫ s in 0..t, a₁₂ s) -
      (timeAverage a₁₁ T + β / 2 * timeAverage a₁₂ T) * t =
      ((∫ s in 0..t, a₁₁ s) - t * timeAverage a₁₁ T) +
        (β / 2) * ((∫ s in 0..t, a₁₂ s) - t * timeAverage a₁₂ T) by ring]
  exact (abs_add_le _ _).trans
    (by rw [abs_mul]; exact add_le_add (hM₁ t) (mul_le_mul_of_nonneg_left (hM₂ t) (abs_nonneg _)))

private lemma norm_exp_planarCommMatrix_of_neg_le {α β : ℝ} (hΔ : 4 * α + β ^ 2 < 0) (f g : ℝ) :
    ‖NormedSpace.exp (planarCommMatrix α β f g)‖ ≤ Real.exp (f + β / 2 * g) *
      (‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + (1 / planarOmega α β) * ‖planarTracelessGen α β‖) := by
  have hω : 0 < planarOmega α β := (planarOmega_pos_iff α β).2 hΔ
  rw [exp_planarCommMatrix_of_neg hΔ, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (Real.exp_nonneg _)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hω]
  have hc := mul_le_of_le_one_left (norm_nonneg (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (Real.abs_cos_le_one (planarOmega α β * g))
  have hs : |Real.sin (planarOmega α β * g)| / planarOmega α β * ‖planarTracelessGen α β‖ ≤
      (1 / planarOmega α β) * ‖planarTracelessGen α β‖ := by gcongr; exact Real.abs_sin_le_one _
  linarith

/-- Divergent elliptic trajectories: if `0 < T`, `a₁₁, a₁₂` are continuous and `T`-periodic,
`4 * α + β ^ 2 < 0`, and `0 < timeAverage a₁₁ T + β / 2 * timeAverage a₁₂ T`, then for every
nonzero `x₀ : Fin 2 → ℝ`, `‖planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ x₀‖ → +∞` as `t → +∞`. -/
theorem tendsto_norm_planarFundMatrix_mulVec_atTop_of_neg {α β : ℝ} (hΔ : 4 * α + β ^ 2 < 0)
    {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) {T : ℝ} (hT : 0 < T)
    (hper₁₁ : Function.Periodic a₁₁ T) (hper₁₂ : Function.Periodic a₁₂ T)
    (hpos : 0 < timeAverage a₁₁ T + β / 2 * timeAverage a₁₂ T) {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ≠ 0) :
    Filter.Tendsto (fun t ↦ ‖planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ x₀‖)
      Filter.atTop Filter.atTop := by
  let σ := timeAverage a₁₁ T + β / 2 * timeAverage a₁₂ T
  have hω : 0 < planarOmega α β := (planarOmega_pos_iff α β).2 hΔ
  obtain ⟨M, _, hM⟩ := exists_bound_combo_sub_avg β ha₁₁ ha₁₂ hT hper₁₁ hper₁₂
  let K₀ := ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ +
    (1 / planarOmega α β) * ‖planarTracelessGen α β‖ + 1
  let D := K₀ * Real.exp M
  have hD_pos : 0 < D := mul_pos (by positivity) (Real.exp_pos M)
  have hinv_le (t : ℝ) : ‖planarFundMatrixInv α β a₁₁ a₁₂ 0 t‖ ≤ D * Real.exp (-σ * t) := by
    rw [planarFundMatrixInv_def,
      matrixPrimitive_planarCommMatrix α β (ha₁₁.intervalIntegrable 0 t)
        (ha₁₂.intervalIntegrable 0 t), ← planarCommMatrix_neg]
    refine (norm_exp_planarCommMatrix_of_neg_le hΔ _ _).trans ?_
    have hexp_le : Real.exp ((-∫ s in 0..t, a₁₁ s) + β / 2 * (-∫ s in 0..t, a₁₂ s)) ≤
        Real.exp (M + -σ * t) := Real.exp_le_exp.2 (by
      have habs : -M ≤ ((∫ s in 0..t, a₁₁ s) + β / 2 * ∫ s in 0..t, a₁₂ s) - σ * t :=
        (abs_le.1 (hM t)).1
      linarith)
    calc Real.exp ((-∫ s in 0..t, a₁₁ s) + β / 2 * (-∫ s in 0..t, a₁₂ s)) *
          (‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + (1 / planarOmega α β) * ‖planarTracelessGen α β‖)
        ≤ Real.exp (M + -σ * t) * K₀ :=
          mul_le_mul hexp_le (by dsimp [K₀]; linarith) (by positivity) (Real.exp_nonneg _)
      _ = D * Real.exp (-σ * t) := by rw [Real.exp_add]; dsimp [D]; ring
  have hlower (t : ℝ) :
      (‖x₀‖ / D) * Real.exp (σ * t) ≤ ‖planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ x₀‖ := by
    have h1 : ‖x₀‖ ≤ (D * Real.exp (-σ * t)) * ‖planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ x₀‖ := by
      calc ‖x₀‖ = ‖planarFundMatrixInv α β a₁₁ a₁₂ 0 t *ᵥ
              (planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ x₀)‖ := by
            rw [Matrix.mulVec_mulVec, planarFundMatrixInv_mul_planarFundMatrix, Matrix.one_mulVec]
        _ ≤ ‖planarFundMatrixInv α β a₁₁ a₁₂ 0 t‖ *
            ‖planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ x₀‖ := Matrix.linfty_opNorm_mulVec _ _
        _ ≤ (D * Real.exp (-σ * t)) * ‖planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ x₀‖ :=
            mul_le_mul_of_nonneg_right (hinv_le t) (norm_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left h1 (div_pos (Real.exp_pos (σ * t)) hD_pos).le
    have hcancel : (Real.exp (σ * t) / D) * (D * Real.exp (-σ * t)) = 1 := by
      rw [div_mul_eq_mul_div, mul_comm (Real.exp (σ * t)), mul_assoc, ← Real.exp_add,
        show -σ * t + σ * t = 0 by ring, Real.exp_zero, mul_one, div_self hD_pos.ne']
    rwa [← mul_assoc, hcancel, one_mul, div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div] at hmul
  exact Filter.tendsto_atTop_mono hlower
    ((Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop hpos)).const_mul_atTop
      (div_pos (norm_pos_iff.2 hx₀) hD_pos))

/-- Asymptotic elliptic decay to zero: if `0 < T`, `a₁₁, a₁₂` are continuous and `T`-periodic,
`4 * α + β ^ 2 < 0`, and `timeAverage a₁₁ T + β / 2 * timeAverage a₁₂ T < 0`, then every trajectory
`t ↦ planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ x₀` converges to `0` as `t → +∞`. -/
theorem tendsto_planarFundMatrix_mulVec_zero_of_neg {α β : ℝ} (hΔ : 4 * α + β ^ 2 < 0)
    {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) {T : ℝ} (hT : 0 < T)
    (hper₁₁ : Function.Periodic a₁₁ T) (hper₁₂ : Function.Periodic a₁₂ T)
    (hneg : timeAverage a₁₁ T + β / 2 * timeAverage a₁₂ T < 0) (x₀ : Fin 2 → ℝ) :
    Filter.Tendsto (fun t ↦ planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ x₀) Filter.atTop (𝓝 0) := by
  let σ := timeAverage a₁₁ T + β / 2 * timeAverage a₁₂ T
  have hω : 0 < planarOmega α β := (planarOmega_pos_iff α β).2 hΔ
  obtain ⟨M, _, hM⟩ := exists_bound_combo_sub_avg β ha₁₁ ha₁₂ hT hper₁₁ hper₁₂
  let K₀ := ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ +
    (1 / planarOmega α β) * ‖planarTracelessGen α β‖
  have hK₀_nn : 0 ≤ K₀ := by positivity
  have hupper (t : ℝ) : ‖planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ x₀‖ ≤
      (Real.exp M * K₀ * ‖x₀‖) * Real.exp (σ * t) := by
    have hΦ_le : ‖planarFundMatrix α β a₁₁ a₁₂ 0 t‖ ≤ Real.exp (σ * t + M) * K₀ := by
      rw [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ 0 t]
      refine (norm_exp_planarCommMatrix_of_neg_le hΔ _ _).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hK₀_nn)
      have habs : ((∫ s in 0..t, a₁₁ s) + β / 2 * ∫ s in 0..t, a₁₂ s) - σ * t ≤ M :=
        (abs_le.1 (hM t)).2
      linarith
    exact (Matrix.linfty_opNorm_mulVec _ _).trans
      ((mul_le_mul_of_nonneg_right hΦ_le (norm_nonneg _)).trans_eq (by rw [Real.exp_add]; ring))
  have h0 := (Real.tendsto_exp_atBot.comp
    (Filter.tendsto_id.const_mul_atTop_of_neg hneg)).const_mul (Real.exp M * K₀ * ‖x₀‖)
  exact squeeze_zero_norm hupper (by simpa only [Function.comp_def, id_eq, mul_zero] using h0)

private lemma tendsto_abs_primitive_atTop_of_timeAverage_ne_zero {h : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic h T) (hne : timeAverage h T ≠ 0) :
    Filter.Tendsto (fun t ↦ ∫ s in 0..t, h s) Filter.atTop Filter.atTop ∨
      Filter.Tendsto (fun t ↦ -∫ s in 0..t, h s) Filter.atTop Filter.atTop := by
  have hint_ne : ∫ s in 0..T, h s ≠ 0 := by
    rw [← mul_timeAverage h hT.ne']; exact mul_ne_zero hT.ne' hne
  rcases lt_or_gt_of_ne hint_ne with hlt | hgt
  · right
    have hpos_neg : 0 < ∫ s in 0..T, -h s := by rw [intervalIntegral.integral_neg]; linarith
    have hper_neg : Function.Periodic (fun s ↦ -h s) T := fun s ↦ by simp [hper s]
    simpa only [intervalIntegral.integral_neg] using
      hper_neg.tendsto_atTop_intervalIntegral_of_pos hpos_neg hT
  · exact Or.inl (hper.tendsto_atTop_intervalIntegral_of_pos hgt hT)

private lemma exists_ge_sin_eq_of_tendsto_atTop {θ : ℝ → ℝ} (hθ : Continuous θ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (htop : Filter.Tendsto (fun t ↦ ε * θ t) Filter.atTop Filter.atTop)
    (M y : ℝ) (hy : y = 0 ∨ y = 1 ∨ y = -1) : ∃ t ≥ M, Real.sin (θ t) = y := by
  let ψ : ℝ → ℝ := fun t ↦ ε * θ t
  have hψ_cont : Continuous ψ := continuous_const.mul hθ
  obtain ⟨k, hk⟩ := exists_nat_ge (ψ M / (2 * Real.pi))
  have hM_le : ψ M ≤ (k : ℝ) * (2 * Real.pi) := (div_le_iff₀ (mul_pos two_pos Real.pi_pos)).1 hk
  obtain ⟨t₂, ht₂_val, ht₂_ge⟩ := ((htop.eventually_ge_atTop (((k : ℝ) + 1) * (2 * Real.pi))).and
    (Filter.eventually_ge_atTop M)).exists
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨δ, hδ_le, hδ_hi, hsin_δ⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 2 * Real.pi ∧ ε * Real.sin δ = y := by
    rcases hy with rfl | rfl | rfl
    · exact ⟨0, le_rfl, by nlinarith, by simp⟩
    · rcases hε with rfl | rfl
      · exact ⟨Real.pi / 2, by nlinarith, by nlinarith, by simp⟩
      · exact ⟨Real.pi + Real.pi / 2, by nlinarith, by nlinarith,
          by rw [add_comm Real.pi, Real.sin_add_pi, Real.sin_pi_div_two]; ring⟩
    · rcases hε with rfl | rfl
      · exact ⟨Real.pi + Real.pi / 2, by nlinarith, by nlinarith,
          by rw [add_comm Real.pi, Real.sin_add_pi, Real.sin_pi_div_two, one_mul]⟩
      · exact ⟨Real.pi / 2, by nlinarith, by nlinarith, by simp⟩
  have hmem : δ + (k : ℝ) * (2 * Real.pi) ∈ Icc (ψ M) (ψ t₂) := by
    refine ⟨?_, ?_⟩
    · nlinarith
    · dsimp only [ψ]; nlinarith
  obtain ⟨t, ht_mem, htz⟩ := intermediate_value_Icc ht₂_ge hψ_cont.continuousOn hmem
  refine ⟨t, ht_mem.1, ?_⟩
  have hsin_θ : Real.sin (θ t) = ε * Real.sin (ψ t) := by rcases hε with rfl | rfl <;> simp [ψ]
  rw [hsin_θ, htz, show (k : ℝ) * (2 * Real.pi) = (k : ℤ) * (2 * Real.pi) by push_cast; rfl,
    Real.sin_add_int_mul_two_pi, hsin_δ]

/-- Damped sign-changing oscillatory solution: if `0 < T`, `a₁₁, a₁₂` are continuous and
`T`-periodic, `4 * α + β ^ 2 < 0`, `timeAverage a₁₂ T ≠ 0`, and
`timeAverage a₁₁ T + β / 2 * timeAverage a₁₂ T < 0`, then
`x t := planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ ![0, 1]` is a nonzero global solution converging to
`0` as `t → +∞` whose first coordinate hits `0` and both signs for arbitrarily large `t`. -/
theorem exists_oscillating_zero_planarFundMatrix_mulVec_of_neg {α β : ℝ}
    (hΔ : 4 * α + β ^ 2 < 0) {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂)
    {T : ℝ} (hT : 0 < T) (hper₁₁ : Function.Periodic a₁₁ T) (hper₁₂ : Function.Periodic a₁₂ T)
    (hv : timeAverage a₁₂ T ≠ 0) (hneg : timeAverage a₁₁ T + β / 2 * timeAverage a₁₂ T < 0) :
    ∃ x : ℝ → Fin 2 → ℝ, (∀ t, x t = planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ ![0, 1]) ∧
      x ≠ 0 ∧ (∀ t, HasDerivAt x (planarCommMatrix α β (a₁₁ t) (a₁₂ t) *ᵥ x t) t) ∧
      Filter.Tendsto x Filter.atTop (𝓝 0) ∧ (∀ M : ℝ, ∃ t ≥ M, x t 0 = 0) ∧
      (∀ M : ℝ, ∃ t ≥ M, 0 < x t 0) ∧ ∀ M : ℝ, ∃ t ≥ M, x t 0 < 0 := by
  let x : ℝ → Fin 2 → ℝ := fun t ↦ planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ ![0, 1]
  have hx_ne : x ≠ 0 := fun h0 ↦ by have h01 := congrFun (congrFun h0 0) 1; simp [x] at h01
  have hω : 0 < planarOmega α β := (planarOmega_pos_iff α β).2 hΔ
  let θ : ℝ → ℝ := fun t ↦ planarOmega α β * ∫ s in 0..t, a₁₂ s
  have hθ_cont : Continuous θ :=
    continuous_const.mul (continuous_primitive (fun a b ↦ ha₁₂.intervalIntegrable a b) 0)
  have hx0_eq (t : ℝ) : x t 0 = Real.exp ((∫ s in 0..t, a₁₁ s) + β / 2 * ∫ s in 0..t, a₁₂ s) *
      (Real.sin (θ t) / planarOmega α β) := by
    dsimp only [x, θ]
    rw [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ 0 t,
      exp_planarCommMatrix_of_neg hΔ]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨ε, hε, htop⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      Filter.Tendsto (fun t ↦ ε * θ t) Filter.atTop Filter.atTop := by
    rcases tendsto_abs_primitive_atTop_of_timeAverage_ne_zero hT hper₁₂ hv with h1 | h2
    · exact ⟨1, Or.inl rfl, by simpa only [one_mul] using h1.const_mul_atTop hω⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [show (fun t ↦ (-1 : ℝ) * θ t) = fun t ↦ planarOmega α β * (-∫ s in 0..t, a₁₂ s) by
        ext t; simp [θ]]
      exact h2.const_mul_atTop hω
  refine ⟨x, fun _ ↦ rfl, hx_ne, hasDerivAt_planarFundMatrix_mulVec α β ha₁₁ ha₁₂ 0 ![0, 1],
    tendsto_planarFundMatrix_mulVec_zero_of_neg hΔ ha₁₁ ha₁₂ hT hper₁₁ hper₁₂ hneg ![0, 1],
    fun M ↦ ?_, fun M ↦ ?_, fun M ↦ ?_⟩
  · obtain ⟨t, htM, hs0⟩ := exists_ge_sin_eq_of_tendsto_atTop hθ_cont hε htop M 0 (Or.inl rfl)
    exact ⟨t, htM, by rw [hx0_eq t, hs0, zero_div, mul_zero]⟩
  · obtain ⟨t, htM, hs1⟩ :=
      exists_ge_sin_eq_of_tendsto_atTop hθ_cont hε htop M 1 (Or.inr (Or.inl rfl))
    exact ⟨t, htM, by rw [hx0_eq t, hs1]; exact mul_pos (Real.exp_pos _) (div_pos zero_lt_one hω)⟩
  · obtain ⟨t, htM, hsm1⟩ :=
      exists_ge_sin_eq_of_tendsto_atTop hθ_cont hε htop M (-1) (Or.inr (Or.inr rfl))
    refine ⟨t, htM, ?_⟩
    rw [hx0_eq t, hsm1, neg_div, mul_neg]
    exact neg_lt_zero.2 (mul_pos (Real.exp_pos _) (div_pos zero_lt_one hω))

/-- Uniformly bounded trajectories: if `0 < T`, `a₁₁, a₁₂` are continuous and `T`-periodic,
`4 * α + β ^ 2 < 0 ∨ timeAverage a₁₂ T = 0`, and
`timeAverage a₁₁ T + β / 2 * timeAverage a₁₂ T = 0`, then every trajectory
`t ↦ planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ x₀` is uniformly bounded on `ℝ`. -/
theorem exists_norm_planarFundMatrix_mulVec_le_of_average_eq_zero {α β : ℝ}
    {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) {T : ℝ} (hT : 0 < T)
    (hper₁₁ : Function.Periodic a₁₁ T) (hper₁₂ : Function.Periodic a₁₂ T)
    (hregime : 4 * α + β ^ 2 < 0 ∨ timeAverage a₁₂ T = 0)
    (havg : timeAverage a₁₁ T + β / 2 * timeAverage a₁₂ T = 0) (x₀ : Fin 2 → ℝ) :
    ∃ C : ℝ, ∀ t : ℝ, ‖planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ x₀‖ ≤ C := by
  rcases hregime with hΔ | hv0
  · have hω : 0 < planarOmega α β := (planarOmega_pos_iff α β).2 hΔ
    obtain ⟨M, _, hM⟩ := exists_bound_combo_sub_avg β ha₁₁ ha₁₂ hT hper₁₁ hper₁₂
    let K₀ := ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ +
      (1 / planarOmega α β) * ‖planarTracelessGen α β‖
    have hK₀_nn : 0 ≤ K₀ := by positivity
    refine ⟨Real.exp M * K₀ * ‖x₀‖, fun t ↦ ?_⟩
    have hΦ_le : ‖planarFundMatrix α β a₁₁ a₁₂ 0 t‖ ≤ Real.exp M * K₀ := by
      rw [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ 0 t]
      refine (norm_exp_planarCommMatrix_of_neg_le hΔ _ _).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hK₀_nn)
      have habs := (abs_le.1 (hM t)).2
      rw [havg, zero_mul, sub_zero] at habs; exact habs
    exact (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right hΦ_le (norm_nonneg _))
  · have hu0 : timeAverage a₁₁ T = 0 := by rw [hv0, mul_zero, add_zero] at havg; exact havg
    have hper_f : Function.Periodic (fun t ↦ ∫ s in 0..t, a₁₁ s) T := by
      simpa only [hu0, mul_zero, sub_zero] using
        periodic_primitive_sub_timeAverage ha₁₁ hT.ne' hper₁₁
    have hper_g : Function.Periodic (fun t ↦ ∫ s in 0..t, a₁₂ s) T := by
      simpa only [hv0, mul_zero, sub_zero] using
        periodic_primitive_sub_timeAverage ha₁₂ hT.ne' hper₁₂
    let φ : ℝ → ℝ := fun t ↦ ‖planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ x₀‖
    have hφ_cont : Continuous φ := (continuous_iff_continuousAt.2 fun t ↦
      (hasDerivAt_planarFundMatrix_mulVec α β ha₁₁ ha₁₂ 0 x₀ t).continuousAt).norm
    have hφ_per : Function.Periodic φ T := fun t ↦ by
      dsimp only [φ]
      rw [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ 0 (t + T),
        planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ 0 t,
        show (∫ s in 0..(t + T), a₁₁ s) = ∫ s in 0..t, a₁₁ s from hper_f t,
        show (∫ s in 0..(t + T), a₁₂ s) = ∫ s in 0..t, a₁₂ s from hper_g t]
    obtain ⟨C, _, hC⟩ := exists_bound_of_continuous_periodic hφ_cont hT hφ_per
    exact ⟨C, fun t ↦ (le_abs_self (φ t)).trans (hC t)⟩

/-- Real Floquet exponents when `0 ≤ 4 * α + β ^ 2`: every complex characteristic root `lam` of
`matrixTimeAverage (fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)) T` has `lam.im = 0`. -/
theorem im_eq_zero_of_isRoot_charpoly_matrixTimeAverage_planarCommMatrix {α β : ℝ}
    (hΔ : 0 ≤ 4 * α + β ^ 2) {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂)
    (T : ℝ) {lam : ℂ}
    (hlam : ((matrixTimeAverage (fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)) T).map
      Complex.ofReal).charpoly.IsRoot lam) : lam.im = 0 := by
  have hγ : ((planarGamma α β : ℂ)) ^ 2 = ((4 * α + β ^ 2 : ℝ) : ℂ) / 4 := by
    exact_mod_cast planarGamma_sq hΔ
  rcases (isRoot_charpoly_matrixTimeAverage_planarCommMatrix_complex_iff α β ha₁₁ ha₁₂ T hγ
    lam).1 hlam with rfl | rfl <;> norm_cast

/-- Real-`γ` non-oscillation at `+∞`: if `0 < T`, `a₁₁` is continuous, `a₁₂` is continuous and
`T`-periodic with `timeAverage a₁₂ T ≠ 0`, and `0 ≤ 4 * α + β ^ 2`, then for every
`x₀ : Fin 2 → ℝ` and `i : Fin 2`, either `(planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ x₀) i = 0` for
all `t : ℝ` or it is eventually nonzero as `t → +∞`. -/
theorem forall_eq_zero_or_eventually_ne_zero_planarFundMatrix_mulVec_of_nonneg {α β : ℝ}
    (hΔ : 0 ≤ 4 * α + β ^ 2) {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂)
    {T : ℝ} (hT : 0 < T) (hper₁₂ : Function.Periodic a₁₂ T)
    (hv : timeAverage a₁₂ T ≠ 0) (x₀ : Fin 2 → ℝ) (i : Fin 2) :
    (∀ t : ℝ, (planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ x₀) i = 0) ∨
      ∀ᶠ t in Filter.atTop, (planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ x₀) i ≠ 0 := by
  rcases lt_or_eq_of_le hΔ with hpos | hzero
  · let γ := planarGamma α β
    have hγ : 0 < γ := (planarGamma_pos_iff α β).2 hpos
    let K := planarTracelessGen α β
    let cpos := (x₀ i + (K *ᵥ x₀) i / γ) / 2
    let cneg := (x₀ i - (K *ᵥ x₀) i / γ) / 2
    let u : ℝ → ℝ := fun t ↦ γ * ∫ s in 0..t, a₁₂ s
    have hcoord (t : ℝ) : (planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ x₀) i =
        Real.exp ((∫ s in 0..t, a₁₁ s) + β / 2 * ∫ s in 0..t, a₁₂ s) *
          (cpos * Real.exp (u t) + cneg * Real.exp (-u t)) := by
      rw [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ 0 t,
        exp_planarCommMatrix_of_pos hpos, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      congr 1
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        Real.cosh_eq, Real.sinh_eq]
      dsimp only [cpos, cneg, u, γ, K]; ring
    by_cases hc : cpos = 0 ∧ cneg = 0
    · exact Or.inl fun t ↦ by rw [hcoord t, hc.1, hc.2, zero_mul, zero_mul, add_zero, mul_zero]
    · right
      have hev_lin (w : ℝ → ℝ) (hw : Filter.Tendsto w Filter.atTop Filter.atTop) (a b : ℝ)
          (hab : a ≠ 0 ∨ b ≠ 0) :
          ∀ᶠ t in Filter.atTop, a * Real.exp (w t) + b * Real.exp (-w t) ≠ 0 := by
        by_cases ha : a = 0
        · have hb : b ≠ 0 := hab.resolve_left (not_not.2 ha)
          exact Filter.Eventually.of_forall fun t h0 ↦
            mul_ne_zero hb (Real.exp_ne_zero _) (by rwa [ha, zero_mul, zero_add] at h0)
        · have h2w : Filter.Tendsto (fun t ↦ Real.exp (2 * w t)) Filter.atTop Filter.atTop :=
            Real.tendsto_exp_atTop.comp (hw.const_mul_atTop two_pos)
          filter_upwards [h2w.eventually_gt_atTop (|b / a| + 1)] with t ht h0
          have hzero : a * Real.exp (2 * w t) + b = 0 := by
            calc a * Real.exp (2 * w t) + b
                = (a * Real.exp (w t) + b * Real.exp (-w t)) * Real.exp (w t) := by
                  rw [add_mul, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add,
                    neg_add_cancel, Real.exp_zero, mul_one, two_mul]
              _ = 0 := by rw [h0, zero_mul]
          have hexp_val : Real.exp (2 * w t) = -b / a := by
            apply mul_left_cancel₀ ha; field_simp [ha]; linarith
          have hle : Real.exp (2 * w t) ≤ |b / a| := by
            rw [hexp_val, neg_div]; exact (le_abs_self _).trans (by rw [abs_neg])
          linarith
      rcases tendsto_abs_primitive_atTop_of_timeAverage_ne_zero hT hper₁₂ hv with htop | hbot
      · filter_upwards [hev_lin u (htop.const_mul_atTop hγ) cpos cneg (not_and_or.1 hc)] with t
          ht
        rw [hcoord t]; exact mul_ne_zero (Real.exp_ne_zero _) ht
      · have hnu_top : Filter.Tendsto (fun t ↦ -u t) Filter.atTop Filter.atTop := by
          rw [show (fun t ↦ -u t) = fun t ↦ γ * (-∫ s in 0..t, a₁₂ s) by ext t; simp [u]]
          exact hbot.const_mul_atTop hγ
        filter_upwards [hev_lin (fun t ↦ -u t) hnu_top cneg cpos (not_and_or.1 hc).symm] with t ht
        rw [hcoord t]
        refine mul_ne_zero (Real.exp_ne_zero _) fun h0 ↦ ht ?_
        simpa only [neg_neg, add_comm] using h0
  · let K := planarTracelessGen α β
    let c₀ : ℝ := x₀ i
    let c₁ : ℝ := (K *ᵥ x₀) i
    let g : ℝ → ℝ := fun t ↦ ∫ s in 0..t, a₁₂ s
    have hcoord (t : ℝ) : (planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ x₀) i =
        Real.exp ((∫ s in 0..t, a₁₁ s) + β / 2 * g t) * (c₀ + g t * c₁) := by
      rw [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ 0 t,
        exp_planarCommMatrix_eq_exp_smul_exp, exp_smul_planarTracelessGen_of_eq_zero hzero.symm,
        Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      congr 1
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm]
    by_cases hc : c₀ = 0 ∧ c₁ = 0
    · exact Or.inl fun t ↦ by rw [hcoord t, hc.1, hc.2, mul_zero, add_zero, mul_zero]
    · right
      by_cases hc₁ : c₁ = 0
      · have hc₀ : c₀ ≠ 0 := (not_and_or.1 hc).resolve_right (not_not.2 hc₁)
        exact Filter.Eventually.of_forall fun t ↦ by
          rw [hcoord t, hc₁, mul_zero, add_zero]; exact mul_ne_zero (Real.exp_ne_zero _) hc₀
      · rcases tendsto_abs_primitive_atTop_of_timeAverage_ne_zero hT hper₁₂ hv with htop | hbot
        · filter_upwards [htop.eventually_gt_atTop |c₀ / c₁|] with t ht
          rw [hcoord t]
          refine mul_ne_zero (Real.exp_ne_zero _) fun h0 ↦ ?_
          have hgt : g t = -(c₀ / c₁) := by apply mul_right_cancel₀ hc₁; field_simp [hc₁]; linarith
          have hle : g t ≤ |c₀ / c₁| := by
            rw [hgt]; exact (le_abs_self _).trans (by rw [abs_neg])
          linarith
        · filter_upwards [hbot.eventually_gt_atTop |c₀ / c₁|] with t ht
          rw [hcoord t]
          refine mul_ne_zero (Real.exp_ne_zero _) fun h0 ↦ ?_
          have hgt : -g t = c₀ / c₁ := by apply mul_right_cancel₀ hc₁; field_simp [hc₁]; linarith
          have hle : -g t ≤ |c₀ / c₁| := by rw [hgt]; exact le_abs_self _
          linarith

/-- Hyperbolic non-oscillation at `+∞`: if `0 < T`, `a₁₁` is continuous, `a₁₂` is continuous and
`T`-periodic with `timeAverage a₁₂ T ≠ 0`, and `0 < 4 * α + β ^ 2`, then for every
`x₀ : Fin 2 → ℝ` and `i : Fin 2`, either `(planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ x₀) i = 0` for all
`t : ℝ` or it is eventually nonzero as `t → +∞`. -/
theorem forall_eq_zero_or_eventually_ne_zero_planarFundMatrix_mulVec_of_pos {α β : ℝ}
    (hΔ : 0 < 4 * α + β ^ 2) {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂)
    {T : ℝ} (hT : 0 < T) (hper₁₂ : Function.Periodic a₁₂ T)
    (hv : timeAverage a₁₂ T ≠ 0) (x₀ : Fin 2 → ℝ) (i : Fin 2) :
    (∀ t : ℝ, (planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ x₀) i = 0) ∨
      ∀ᶠ t in Filter.atTop, (planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ x₀) i ≠ 0 :=
  forall_eq_zero_or_eventually_ne_zero_planarFundMatrix_mulVec_of_nonneg hΔ.le ha₁₁ ha₁₂ hT
    hper₁₂ hv x₀ i

/-- Upper-triangular (`α = 0`) Floquet-exponent characterization: the roots of
`(matrixTimeAverage (fun s ↦ planarCommMatrix 0 β (a₁₁ s) (a₁₂ s)) T).charpoly` are
`timeAverage a₁₁ T + β * timeAverage a₁₂ T` and `timeAverage a₁₁ T`. -/
theorem isRoot_charpoly_matrixTimeAverage_planarCommMatrix_zero_iff (β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ}
    (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (T μ : ℝ) :
    (matrixTimeAverage (fun s ↦ planarCommMatrix 0 β (a₁₁ s) (a₁₂ s)) T).charpoly.IsRoot μ ↔
      μ = timeAverage a₁₁ T + β * timeAverage a₁₂ T ∨ μ = timeAverage a₁₁ T := by
  rw [matrixTimeAverage_planarCommMatrix 0 β ha₁₁ ha₁₂ T, charpoly_planarCommMatrix,
    Polynomial.IsRoot.def]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, zero_mul, sub_zero]
  rw [show μ ^ 2 - (2 * timeAverage a₁₁ T + β * timeAverage a₁₂ T) * μ +
      timeAverage a₁₁ T * (timeAverage a₁₁ T + β * timeAverage a₁₂ T) =
      (μ - (timeAverage a₁₁ T + β * timeAverage a₁₂ T)) * (μ - timeAverage a₁₁ T) by ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

end QualitativeRegimes

/-! ### Counterexample Witnesses & Non-Autonomous Periodic Witness -/

section ErrataAndWitnesses

/-- For `α = -1, β = 0`, `T = 1`, and constant `1`-periodic real-analytic `a₁₁ = 0, a₁₂ = 2π`,
`exp(D(1)) = 1 = exp(1 • 0)`, yet `0 ≠ (1 / 1) • D(1) = matrixTimeAverage A 1`. -/
theorem erratum3_eq33_nonunique_log_counterexample :
    let a₁₁ : ℝ → ℝ := fun _ ↦ 0
    let a₁₂ : ℝ → ℝ := fun _ ↦ 2 * Real.pi
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ planarCommMatrix (-1) 0 (a₁₁ s) (a₁₂ s)
    (0 : ℝ) < 1 ∧ Function.Periodic a₁₁ 1 ∧ Function.Periodic a₁₂ 1 ∧
      AnalyticOnNhd ℝ a₁₁ Set.univ ∧ AnalyticOnNhd ℝ a₁₂ Set.univ ∧
      NormedSpace.exp (matrixPrimitive A 0 1) =
        NormedSpace.exp ((1 : ℝ) • (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ) ≠ (1 / (1 : ℝ)) • matrixPrimitive A 0 1 ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ) ≠ matrixTimeAverage A 1 := by
  intro a₁₁ a₁₂ A
  have hΔ : 4 * (-1 : ℝ) + 0 ^ 2 < 0 := by norm_num
  have hω : planarOmega (-1) 0 = 1 := by
    rw [planarOmega_def, show (-(4 * (-1 : ℝ) + 0 ^ 2)) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hD : matrixPrimitive A 0 1 = planarCommMatrix (-1) 0 0 (2 * Real.pi) := by
    dsimp only [A, a₁₁, a₁₂]
    rw [matrixPrimitive_planarCommMatrix (-1) 0 intervalIntegrable_const intervalIntegrable_const]
    simp
  have hexp : NormedSpace.exp (matrixPrimitive A 0 1) =
      NormedSpace.exp ((1 : ℝ) • (0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [hD, exp_planarCommMatrix_of_neg hΔ, hω]
    simp [Real.cos_two_pi, Real.sin_two_pi]
  refine ⟨zero_lt_one, fun _ ↦ rfl, fun _ ↦ rfl, analyticOnNhd_const, analyticOnNhd_const,
    hexp, ?_, ?_⟩
  · intro h0
    have h01 := congrFun (congrFun h0 0) 1
    rw [hD] at h01
    simp at h01
  · intro h0
    have h01 := congrFun (congrFun h0 0) 1
    rw [matrixTimeAverage_eq_smul_matrixPrimitive, hD] at h01
    simp at h01

/-- For `1`-periodic real-analytic `a₁₁ = 0`, `a₁₂ = 1` (`T = 1 > 0`),
`timeAverage a₁₁ 1 + (β / 2) * timeAverage a₁₂ 1` vanishes both at `α = 1, β = 0`
(`0 < 4 * α + β ^ 2`) and at `α = 0, β = 0` (`4 * α + β ^ 2 = 0`), yet the trajectories starting
at `![1, 1]` and `![0, 1]` diverge in norm to `+∞`. -/
theorem erratum3_bounded_counterexamples :
    let a₁₁ : ℝ → ℝ := fun _ ↦ 0
    let a₁₂ : ℝ → ℝ := fun _ ↦ 1
    (0 : ℝ) < 1 ∧ Function.Periodic a₁₁ 1 ∧ Function.Periodic a₁₂ 1 ∧
      AnalyticOnNhd ℝ a₁₁ Set.univ ∧ AnalyticOnNhd ℝ a₁₂ Set.univ ∧
      ((0 : ℝ) < 4 * 1 + 0 ^ 2 ∧ timeAverage a₁₁ 1 + (0 : ℝ) / 2 * timeAverage a₁₂ 1 = 0 ∧
        Filter.Tendsto (fun t ↦ ‖planarFundMatrix 1 0 a₁₁ a₁₂ 0 t *ᵥ ![1, 1]‖)
          Filter.atTop Filter.atTop) ∧
      ((4 : ℝ) * 0 + 0 ^ 2 = 0 ∧ timeAverage a₁₁ 1 + (0 : ℝ) / 2 * timeAverage a₁₂ 1 = 0 ∧
        Filter.Tendsto (fun t ↦ ‖planarFundMatrix 0 0 a₁₁ a₁₂ 0 t *ᵥ ![0, 1]‖)
          Filter.atTop Filter.atTop) := by
  intro a₁₁ a₁₂
  refine ⟨zero_lt_one, fun _ ↦ rfl, fun _ ↦ rfl, analyticOnNhd_const, analyticOnNhd_const,
    ⟨by norm_num, by simp [a₁₁, a₁₂], ?_⟩, ⟨by norm_num, by simp [a₁₁, a₁₂], ?_⟩⟩
  · have hγ1 : planarGamma 1 0 = 1 := by
      rw [planarGamma_def, show (4 * (1 : ℝ) + 0 ^ 2 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; norm_num
    refine Filter.tendsto_atTop_mono (fun t ↦ ?_) Real.tendsto_exp_atTop
    have h0 : (planarFundMatrix 1 0 a₁₁ a₁₂ 0 t *ᵥ ![1, 1]) 0 = Real.exp t := by
      dsimp only [a₁₁, a₁₂]
      rw [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous 1 0
        continuous_const continuous_const 0 t, exp_planarCommMatrix_of_pos (by norm_num), hγ1]
      simp only [intervalIntegral.integral_zero, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, mul_one, one_mul, zero_div, zero_mul, add_zero, Real.exp_zero, one_smul,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, div_one, Pi.add_apply,
        Pi.smul_apply, Matrix.cons_val_zero]
      have hK0 : (planarTracelessGen (1 : ℝ) 0 *ᵥ ![1, 1]) 0 = 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hK0, mul_one, Real.cosh_add_sinh]
    exact (le_abs_self _).trans ((by rw [h0, Real.norm_eq_abs] :
      |Real.exp t| = ‖(planarFundMatrix 1 0 a₁₁ a₁₂ 0 t *ᵥ ![1, 1]) 0‖).trans_le
      (norm_le_pi_norm _ 0))
  · refine Filter.tendsto_atTop_mono (fun t ↦ ?_) Filter.tendsto_id
    have h0 : (planarFundMatrix 0 0 a₁₁ a₁₂ 0 t *ᵥ ![0, 1]) 0 = t := by
      dsimp only [a₁₁, a₁₂]
      rw [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous 0 0
        continuous_const continuous_const 0 t, exp_planarCommMatrix_of_eq_zero (by norm_num)]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact (le_abs_self t).trans ((by rw [h0, Real.norm_eq_abs] :
      |t| = ‖(planarFundMatrix 0 0 a₁₁ a₁₂ 0 t *ᵥ ![0, 1]) 0‖).trans_le (norm_le_pi_norm _ 0))

/-- For `α = 1, β = 0` (`0 < 4 * 1 + 0 ^ 2`), `2π`-periodic real-analytic `a₁₁ = 0` and
`a₁₂ = cos`, and initial vector `![0, 1]`, the solution satisfies `x(t) 0 = sinh(sin t)`, hitting
`0`, positive values, and negative values for arbitrarily large `t`. -/
theorem erratum3_real_gamma_oscillatory_counterexample :
    let a₁₁ : ℝ → ℝ := fun _ ↦ 0
    let a₁₂ : ℝ → ℝ := Real.cos
    let x : ℝ → Fin 2 → ℝ := fun t ↦ planarFundMatrix 1 0 a₁₁ a₁₂ 0 t *ᵥ ![0, 1]
    (0 : ℝ) < 2 * Real.pi ∧ Function.Periodic a₁₁ (2 * Real.pi) ∧
      Function.Periodic a₁₂ (2 * Real.pi) ∧
      AnalyticOnNhd ℝ a₁₁ Set.univ ∧ AnalyticOnNhd ℝ a₁₂ Set.univ ∧
      (0 : ℝ) ≤ 4 * 1 + 0 ^ 2 ∧ x ≠ 0 ∧
      (∀ t, HasDerivAt x (planarCommMatrix 1 0 (a₁₁ t) (a₁₂ t) *ᵥ x t) t) ∧
      (∀ M : ℝ, ∃ t ≥ M, x t 0 = 0) ∧ (∀ M : ℝ, ∃ t ≥ M, 0 < x t 0) ∧
      ∀ M : ℝ, ∃ t ≥ M, x t 0 < 0 := by
  intro a₁₁ a₁₂ x
  have hT : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have ha₁₂_c : Continuous a₁₂ := Real.continuous_cos
  have hper₁₂ : Function.Periodic a₁₂ (2 * Real.pi) := fun t ↦ Real.cos_add_two_pi t
  have hx_ne : x ≠ 0 := fun h0 ↦ by have h01 := congrFun (congrFun h0 0) 1; simp [x] at h01
  have hγ1 : planarGamma 1 0 = 1 := by
    rw [planarGamma_def, show (4 * (1 : ℝ) + 0 ^ 2 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hx0 (t : ℝ) : x t 0 = Real.sinh (Real.sin t) := by
    dsimp only [x]
    rw [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous 1 0 continuous_const ha₁₂_c 0 t,
      exp_planarCommMatrix_of_pos (by norm_num), hγ1]
    simp [a₁₂, integral_cos, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hT, fun _ ↦ rfl, hper₁₂, analyticOnNhd_const, Real.analyticOnNhd_cos, by norm_num,
    hx_ne, hasDerivAt_planarFundMatrix_mulVec 1 0 continuous_const ha₁₂_c 0 ![0, 1], ?_, ?_, ?_⟩
  · intro M
    obtain ⟨n, hn⟩ := exists_nat_ge (M / (2 * Real.pi))
    refine ⟨(n : ℝ) * (2 * Real.pi), (div_le_iff₀ hT).1 hn, ?_⟩
    rw [hx0, show (n : ℝ) * (2 * Real.pi) = (n : ℤ) * (2 * Real.pi) by push_cast; rfl,
      ← zero_add ((n : ℤ) * (2 * Real.pi)), Real.sin_add_int_mul_two_pi, Real.sin_zero,
      Real.sinh_zero]
  · intro M
    obtain ⟨n, hn⟩ := exists_nat_ge (M / (2 * Real.pi))
    have hMn : M ≤ (n : ℝ) * (2 * Real.pi) := (div_le_iff₀ hT).1 hn
    refine ⟨Real.pi / 2 + (n : ℝ) * (2 * Real.pi), by linarith [Real.pi_pos], ?_⟩
    rw [hx0, show (n : ℝ) * (2 * Real.pi) = (n : ℤ) * (2 * Real.pi) by push_cast; rfl,
      Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two, Real.sinh_eq]
    linarith [Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num),
      Real.one_lt_exp_iff.2 zero_lt_one]
  · intro M
    obtain ⟨n, hn⟩ := exists_nat_ge (M / (2 * Real.pi))
    have hMn : M ≤ (n : ℝ) * (2 * Real.pi) := (div_le_iff₀ hT).1 hn
    refine ⟨Real.pi + Real.pi / 2 + (n : ℝ) * (2 * Real.pi), by linarith [Real.pi_pos], ?_⟩
    rw [hx0, show (n : ℝ) * (2 * Real.pi) = (n : ℤ) * (2 * Real.pi) by push_cast; rfl,
      Real.sin_add_int_mul_two_pi, add_comm Real.pi (Real.pi / 2), Real.sin_add_pi,
      Real.sin_pi_div_two, Real.sinh_eq, neg_neg]
    linarith [Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num),
      Real.one_lt_exp_iff.2 zero_lt_one]

/-- For `α = 0`, `β = 2`, `T = 1`, and `1`-periodic real-analytic `a₁₁ = 0`, `a₁₂ = 1`, the value
`timeAverage a₁₁ 1 + (2 / 2) * timeAverage a₁₂ 1 = 1` is not a root of
`(matrixTimeAverage (fun s ↦ planarCommMatrix 0 2 (a₁₁ s) (a₁₂ s)) 1).charpoly`. -/
theorem erratum3_eq36_alpha_zero_counterexample :
    let a₁₁ : ℝ → ℝ := fun _ ↦ 0
    let a₁₂ : ℝ → ℝ := fun _ ↦ 1
    (0 : ℝ) < 1 ∧ Function.Periodic a₁₁ 1 ∧ Function.Periodic a₁₂ 1 ∧
      AnalyticOnNhd ℝ a₁₁ Set.univ ∧ AnalyticOnNhd ℝ a₁₂ Set.univ ∧
      ¬ (matrixTimeAverage (fun s ↦ planarCommMatrix 0 2 (a₁₁ s) (a₁₂ s)) 1).charpoly.IsRoot
        (timeAverage a₁₁ 1 + (2 : ℝ) / 2 * timeAverage a₁₂ 1) := by
  intro a₁₁ a₁₂
  refine ⟨zero_lt_one, fun _ ↦ rfl, fun _ ↦ rfl, analyticOnNhd_const, analyticOnNhd_const, ?_⟩
  rw [isRoot_charpoly_matrixTimeAverage_planarCommMatrix_zero_iff 2
    continuous_const continuous_const 1]
  simp [a₁₁, a₁₂]

/-- Non-autonomous `2π`-periodic witness (`a₁₁ t = -1 + cos t`, `a₁₂ t = 1 + sin t`, `α = -1`,
`β = 0`) jointly inhabiting the commuting Floquet representation and damped sign-changing
oscillation hypotheses. -/
theorem nonautonomous_periodic_planarCommMatrix_witness :
    let a₁₁ : ℝ → ℝ := fun t ↦ -1 + Real.cos t
    let a₁₂ : ℝ → ℝ := fun t ↦ 1 + Real.sin t
    let T := 2 * Real.pi
    let A := fun s ↦ planarCommMatrix (-1 : ℝ) 0 (a₁₁ s) (a₁₂ s)
    let B := matrixTimeAverage A T
    0 < T ∧ a₁₁ 0 ≠ a₁₁ Real.pi ∧ Function.Periodic a₁₁ T ∧ Function.Periodic a₁₂ T ∧
      TauCeti.IsFloquetRepresentation A T (TauCeti.floquetPeriodicFactor A B) B ∧
      timeAverage a₁₁ T = -1 ∧ timeAverage a₁₂ T = 1 ∧
      ∃ x : ℝ → Fin 2 → ℝ, x ≠ 0 ∧ (∀ t, HasDerivAt x (A t *ᵥ x t) t) ∧
        Filter.Tendsto x Filter.atTop (𝓝 0) ∧
        (∀ M : ℝ, ∃ t ≥ M, 0 < x t 0) ∧ ∀ M : ℝ, ∃ t ≥ M, x t 0 < 0 := by
  intro a₁₁ a₁₂ T A B
  have hT : 0 < T := mul_pos two_pos Real.pi_pos
  have ha₁₁ : Continuous a₁₁ := continuous_const.add Real.continuous_cos
  have ha₁₂ : Continuous a₁₂ := continuous_const.add Real.continuous_sin
  have hper₁₁ : Function.Periodic a₁₁ T := fun t ↦ by simp [a₁₁, T, Real.cos_add_two_pi]
  have hper₁₂ : Function.Periodic a₁₂ T := fun t ↦ by simp [a₁₂, T, Real.sin_add_two_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have havg₁₁ : timeAverage a₁₁ T = -1 := by
    rw [timeAverage_apply, intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 T)
      (Real.continuous_cos.intervalIntegrable 0 T)]
    simp only [T, intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_cos,
      Real.sin_two_pi, Real.sin_zero, add_zero]; field_simp
  have havg₁₂ : timeAverage a₁₂ T = 1 := by
    rw [timeAverage_apply, intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 T)
      (Real.continuous_sin.intervalIntegrable 0 T)]
    simp only [T, intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_sin,
      Real.cos_zero, Real.cos_two_pi]; field_simp; ring
  obtain ⟨x, _, hx_ne, hx_ode, hx_lim, _, hx_pos, hx_neg⟩ :=
    exists_oscillating_zero_planarFundMatrix_mulVec_of_neg (α := -1) (β := 0) (by norm_num)
      ha₁₁ ha₁₂ hT hper₁₁ hper₁₂ (by rw [havg₁₂]; exact one_ne_zero)
      (by rw [havg₁₁, havg₁₂]; norm_num)
  exact ⟨hT, by norm_num [a₁₁], hper₁₁, hper₁₂,
    isFloquetRepresentation_planarCommMatrix (-1) 0 ha₁₁ ha₁₂ hT.ne' hper₁₁ hper₁₂,
    havg₁₁, havg₁₂, x, hx_ne, hx_ode, hx_lim, hx_pos, hx_neg⟩

end ErrataAndWitnesses

end Papers.arxiv_2410_08630

end
