module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Kunik, Adrian Kolb, Siegfried
   Müller, Ferdinand Thein, "Radially symmetric solutions of the ultra-relativistic Euler
   equations in several space dimensions", arXiv:2402.12857 (v1),
   https://arxiv.org/abs/2402.12857. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2402_12857.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Contour-Integration Staggered-Grid Scheme and Positive Pressure Preservation

This module formalizes the radially symmetric contour-integration numerical scheme on a staggered
grid, its local balance-region solver `eulerStep`, unconditional preservation of positive pressure,
and exact reconstruction of stationary constant-pressure states for the two-dimensional
ultra-relativistic Euler equations (`arXiv:2402.12857v1`), under standard Lean axioms.

## Main declarations

* `schemeDt`, `schemeTimeStep`, `schemeM`, `schemeDx`, `schemeSpaceNode`, `schemeLambda`,
  `computationalDomain`: temporal and spatial mesh parameters, Courant-Friedrichs-Lewy ratio
  `λ = Δx / (2 Δt) ≥ 1`, and trapezoidal computational domain `𝒟` containing `[0, t_*] × [0, x_*]`.
* `auxFlux_cfl_bounds_minus`, `auxFlux_cfl_bounds_plus`, `discriminant_and_explicit_root_bounds`:
  characteristic flux bounds for `(a_±, b_±) ∈ S̃_eul` with `λ ≥ 1` and discriminant/root bounds for
  the quadratic momentum balance step.
* `balancePath0`, `balancePath1`, `balancePath2`, `contourBalanceIntegral`, `eulerQ`,
  `eulerAPrime`, `eulerEta`, `eulerXi`, `eulerBPrime`, `eulerStep`: straight-line boundary cords of
  the triangular balance region `Ω`, exact contour integral evaluations, equivalence of the
  discretized balance laws with the explicit/implicit update equations, uniqueness of
  `b' ∈ (-a', a')`, and the local solver `Euler(a_-, b_-, a_+, b_+, x̄, Δx, λ)`.
* `eulerStep_mem_transformedStateSpace`: state-space invariance `|b'| < a'` of `eulerStep` in both
  interior (`x̄ > 0`) and boundary reflection (`x̄ = 0`) regimes.
* `staggeredGridX`, `staggeredSchemeState`, `staggeredScheme_preserves_pos_pressure`,
  `eulerStep_stationary`, `staggeredSchemeState_stationary`: staggered-grid evolution on `𝒟`,
  preservation of `|b_{n,j}| < a_{n,j}` and positive pressure `p_{n,j} > 0` for arbitrary positive
  initial pressure data (instantiated on all five radial benchmarks), and exact preservation of
  stationary constant-pressure states `(p_0, 0)`.

## Source correspondence

* `sym_scheme.tex` items 1)–4) (lines 15–83): `schemeDt`, `schemeTimeStep`, `schemeM`, `schemeDx`,
  `schemeSpaceNode`, `schemeLambda`, `one_le_schemeM`, `one_le_schemeLambda`,
  `computationalDomain`, `targetBox_subset_computationalDomain`.
* `sym_scheme.tex` Lemma 3.1 `\label{hilfssatz1}` (lines 87–100): `auxFlux_cfl_bounds_minus`,
  `auxFlux_cfl_bounds_plus`, `cfl_combination_minus_pos`, `cfl_combination_plus_pos`.
* `sym_scheme.tex` Lemma 3.2 `\label{hilfssatz2}` (lines 102–109):
  `discriminant_and_explicit_root_bounds`.
* `sym_scheme.tex` `\eqref{euler_solve}`–`\eqref{case2}`, Theorem 3.3 `\label{apbp}`, and
  Definition 3.4 `\label{eulerfunction}` (lines 112–410): `balancePath0`, `balancePath1`,
  `balancePath2`, `contourBalanceIntegral`, `contourBalanceIntegral_balancePath0`,
  `contourBalanceIntegral_balancePath1`, `contourBalanceIntegral_balancePath2`, `eulerQ`,
  `eulerAPrime`, `eulerEta`, `eulerXi`, `eulerBPrime`, `balance_a_iff_eulerAPrime`,
  `balance_b_iff_implicit`, `eulerBPrime_unique`, `eulerStep`,
  `eulerStep_mem_transformedStateSpace`.
* `sym_scheme.tex` steps (I)–(IV) and Theorem 3.5 `\label{stable_scheme}` (lines 417–472):
  `staggeredGridX`, `staggeredGridPoint_mem_computationalDomain`, `staggeredSchemeState`,
  `staggeredScheme_preserves_pos_pressure`, and benchmark instantiations.
* `num_res.tex` lines 52–54: `eulerStep_stationary`, `staggeredSchemeState_stationary`.
-/

public section

namespace Papers.arxiv_2402_12857

open Set

/-! ### 1. Computational domain and staggered grid discretization parameters -/

/-- Time step size `Δt = t_* / (2 N)`. -/
noncomputable def schemeDt (tStar : ℝ) (N : ℕ) : ℝ := tStar / (2 * N)

lemma schemeDt_def : schemeDt = fun (tStar : ℝ) (N : ℕ) ↦ tStar / (2 * N) := by rfl
lemma schemeDt_apply (tStar : ℝ) (N : ℕ) : schemeDt tStar N = tStar / (2 * N) := by rfl

/-- Discrete time level `t_n = (n - 1) Δt` for `n = 1, ..., 2N + 1`. -/
noncomputable def schemeTimeStep (tStar : ℝ) (N n : ℕ) : ℝ := ((n : ℝ) - 1) * schemeDt tStar N

lemma schemeTimeStep_def :
    schemeTimeStep = fun (tStar : ℝ) (N n : ℕ) ↦ ((n : ℝ) - 1) * schemeDt tStar N := by rfl
lemma schemeTimeStep_apply (tStar : ℝ) (N n : ℕ) :
    schemeTimeStep tStar N n = ((n : ℝ) - 1) * schemeDt tStar N := by rfl

@[simp]
lemma schemeTimeStep_one (tStar : ℝ) (N : ℕ) : schemeTimeStep tStar N 1 = 0 := by
  simp [schemeTimeStep]

lemma schemeTimeStep_add_one (tStar : ℝ) (N n : ℕ) :
    schemeTimeStep tStar N (n + 1) = schemeTimeStep tStar N n + schemeDt tStar N := by
  simp [schemeTimeStep]; ring

/-- Spatial cell count `M = ⌊(x_* / t_*) N⌋₊` on the target interval `[0, x_*]`. -/
noncomputable def schemeM (tStar xStar : ℝ) (N : ℕ) : ℕ := ⌊xStar / tStar * N⌋₊

lemma schemeM_def : schemeM = fun (tStar xStar : ℝ) (N : ℕ) ↦ ⌊xStar / tStar * N⌋₊ := by rfl
lemma schemeM_apply (tStar xStar : ℝ) (N : ℕ) : schemeM tStar xStar N = ⌊xStar / tStar * N⌋₊ := by
  rfl

/-- Spatial mesh size `Δx = x_* / M`. -/
noncomputable def schemeDx (tStar xStar : ℝ) (N : ℕ) : ℝ := xStar / schemeM tStar xStar N

lemma schemeDx_def :
    schemeDx = fun (tStar xStar : ℝ) (N : ℕ) ↦ xStar / schemeM tStar xStar N := by rfl
lemma schemeDx_apply (tStar xStar : ℝ) (N : ℕ) :
    schemeDx tStar xStar N = xStar / schemeM tStar xStar N := by rfl

/-- Spatial grid node `x_j = (j - 1) Δx` for `j = 1, ..., N + M + 1`. -/
noncomputable def schemeSpaceNode (tStar xStar : ℝ) (N j : ℕ) : ℝ :=
  ((j : ℝ) - 1) * schemeDx tStar xStar N

lemma schemeSpaceNode_def :
    schemeSpaceNode =
      fun (tStar xStar : ℝ) (N j : ℕ) ↦ ((j : ℝ) - 1) * schemeDx tStar xStar N := by rfl
lemma schemeSpaceNode_apply (tStar xStar : ℝ) (N j : ℕ) :
    schemeSpaceNode tStar xStar N j = ((j : ℝ) - 1) * schemeDx tStar xStar N := by rfl

@[simp]
lemma schemeSpaceNode_one (tStar xStar : ℝ) (N : ℕ) : schemeSpaceNode tStar xStar N 1 = 0 := by
  simp [schemeSpaceNode]

lemma schemeSpaceNode_add_one (tStar xStar : ℝ) (N j : ℕ) :
    schemeSpaceNode tStar xStar N (j + 1) =
      schemeSpaceNode tStar xStar N j + schemeDx tStar xStar N := by
  simp [schemeSpaceNode]; ring

/-- Mesh ratio `λ = Δx / (2 Δt)` governing the Courant-Friedrichs-Lewy condition and trapezoidal
computational domain slope. -/
noncomputable def schemeLambda (tStar xStar : ℝ) (N : ℕ) : ℝ :=
  schemeDx tStar xStar N / (2 * schemeDt tStar N)

lemma schemeLambda_def :
    schemeLambda =
      fun (tStar xStar : ℝ) (N : ℕ) ↦ schemeDx tStar xStar N / (2 * schemeDt tStar N) := by rfl
lemma schemeLambda_apply (tStar xStar : ℝ) (N : ℕ) :
    schemeLambda tStar xStar N = schemeDx tStar xStar N / (2 * schemeDt tStar N) := by rfl

/-- Trapezoidal spacetime computational domain
`𝒟 = {(t, x) ∈ ℝ² : 0 ≤ t ≤ t_*, 0 ≤ x ≤ x_* + λ (t_* - t)}`. -/
def computationalDomain (tStar xStar lam : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ q.1 ≤ tStar ∧ 0 ≤ q.2 ∧ q.2 ≤ xStar + lam * (tStar - q.1)}

lemma computationalDomain_def (tStar xStar lam : ℝ) :
    computationalDomain tStar xStar lam =
      {q | 0 ≤ q.1 ∧ q.1 ≤ tStar ∧ 0 ≤ q.2 ∧ q.2 ≤ xStar + lam * (tStar - q.1)} := by rfl

@[simp]
lemma mem_computationalDomain_iff {tStar xStar lam : ℝ} {q : ℝ × ℝ} :
    q ∈ computationalDomain tStar xStar lam ↔
      0 ≤ q.1 ∧ q.1 ≤ tStar ∧ 0 ≤ q.2 ∧ q.2 ≤ xStar + lam * (tStar - q.1) := Iff.rfl

/-- The condition `0 < t_*` and `t_* ≤ N x_*` forces `1 ≤ N`. -/
theorem one_le_gridN {tStar xStar : ℝ} {N : ℕ} (ht : 0 < tStar) (hN : tStar ≤ N * xStar) :
    1 ≤ N := by
  by_contra hlt
  have hzero : N = 0 := Nat.lt_one_iff.mp (not_le.mp hlt)
  subst hzero
  simp at hN
  linarith

/-- Under `0 < t_*` and `t_* ≤ N x_*`, the time step `Δt` is strictly positive. -/
theorem schemeDt_pos {tStar xStar : ℝ} {N : ℕ} (ht : 0 < tStar) (hN : tStar ≤ N * xStar) :
    0 < schemeDt tStar N := by
  have hN1 : 1 ≤ N := one_le_gridN ht hN
  rw [schemeDt_apply]; positivity

/-- Under `0 < t_*` and `t_* ≤ N x_*`, the spatial cell count satisfies `1 ≤ M`. -/
theorem one_le_schemeM {tStar xStar : ℝ} {N : ℕ} (ht : 0 < tStar) (hN : tStar ≤ N * xStar) :
    1 ≤ schemeM tStar xStar N := by
  rw [schemeM_apply]
  refine Nat.le_floor ?_
  rw [Nat.cast_one, div_mul_eq_mul_div, one_le_div ht]
  linarith

/-- Under `0 < t_*`, `0 < x_*`, and `t_* ≤ N x_*`, the spatial step `Δx` is strictly positive. -/
theorem schemeDx_pos {tStar xStar : ℝ} {N : ℕ} (ht : 0 < tStar) (hx : 0 < xStar)
    (hN : tStar ≤ N * xStar) : 0 < schemeDx tStar xStar N := by
  have hM : 1 ≤ schemeM tStar xStar N := one_le_schemeM ht hN
  rw [schemeDx_apply]; positivity

/-- Under `0 < t_*`, `0 < x_*`, and `t_* ≤ N x_*`, the mesh ratio satisfies `1 ≤ λ`. -/
theorem one_le_schemeLambda {tStar xStar : ℝ} {N : ℕ} (ht : 0 < tStar) (hx : 0 < xStar)
    (hN : tStar ≤ N * xStar) : 1 ≤ schemeLambda tStar xStar N := by
  have hN1 : 1 ≤ N := one_le_gridN ht hN
  have hM1 : 1 ≤ schemeM tStar xStar N := one_le_schemeM ht hN
  have hM_pos : (0 : ℝ) < schemeM tStar xStar N := by positivity
  have hN_pos : (0 : ℝ) < N := by positivity
  have hfloor : (schemeM tStar xStar N : ℝ) ≤ xStar / tStar * N :=
    Nat.floor_le (mul_nonneg (div_nonneg hx.le ht.le) (Nat.cast_nonneg N))
  have hdt_pos : 0 < 2 * schemeDt tStar N := by have := schemeDt_pos ht hN; positivity
  rw [schemeLambda_apply, one_le_div hdt_pos, schemeDx_apply, schemeDt_apply]
  have h2dt : 2 * (tStar / (2 * (N : ℝ))) = tStar / N := by field_simp [hN_pos.ne']
  rw [h2dt, div_le_div_iff₀ hN_pos hM_pos]
  have hfl' : (schemeM tStar xStar N : ℝ) ≤ xStar * N / tStar := by
    rwa [div_mul_eq_mul_div] at hfloor
  linarith [(le_div_iff₀ ht).mp hfl']

/-- Exact relation `Δx = 2 λ Δt` for positive `t_*` and `t_* ≤ N x_*`. -/
theorem schemeDx_eq_two_mul_schemeLambda_mul_schemeDt {tStar xStar : ℝ} {N : ℕ}
    (ht : 0 < tStar) (hN : tStar ≤ N * xStar) :
    schemeDx tStar xStar N = 2 * schemeLambda tStar xStar N * schemeDt tStar N := by
  have hdt : 0 < schemeDt tStar N := schemeDt_pos ht hN
  rw [schemeLambda_apply]; field_simp [hdt.ne']

/-- The target rectangle `[0, t_*] × [0, x_*]` is contained in `𝒟` whenever `0 ≤ λ`. -/
theorem targetBox_subset_computationalDomain {tStar xStar lam : ℝ} (hlam : 0 ≤ lam) :
    Icc 0 tStar ×ˢ Icc 0 xStar ⊆ computationalDomain tStar xStar lam := by
  rintro ⟨t, x⟩ ⟨⟨ht0, ht1⟩, ⟨hx0, hx1⟩⟩
  exact ⟨ht0, ht1, hx0, by linarith [mul_nonneg hlam (sub_nonneg.mpr ht1)]⟩

/-! ### 2. Characteristic flux bounds and quadratic root bounds -/

/-- Left-state CFL flux bounds: for `|b_-| < a_-` and `1 ≤ λ`, setting `c_- = c(a_-, b_-)`, we have
`-(a_- + b_- / λ) < b_- + c_- / λ < a_- + b_- / λ`. -/
theorem auxFlux_cfl_bounds_minus {aMinus bMinus lam : ℝ} (hab : |bMinus| < aMinus)
    (hlam : 1 ≤ lam) :
    -(aMinus + bMinus / lam) < bMinus + auxFlux aMinus bMinus / lam ∧
      bMinus + auxFlux aMinus bMinus / lam < aMinus + bMinus / lam := by
  have hlam_pos : 0 < lam := by linarith
  rcases abs_lt.mp hab with ⟨hb_gt, hb_lt⟩
  set p := invStatePressure aMinus bMinus
  set u := invStateVelocity aMinus bMinus
  have hp : 0 < p := invStatePressure_pos hab
  have hst : stateTransform p u = (aMinus, bMinus) := stateTransform_invStateTransform hab
  have ha_eq : aMinus = p * (3 + 4 * u ^ 2) := by
    have h := congrArg Prod.fst hst; rw [stateTransform_fst] at h; exact h.symm
  have hb_eq : bMinus = 4 * p * u * Real.sqrt (1 + u ^ 2) := by
    have h := congrArg Prod.snd hst; rw [stateTransform_snd] at h; exact h.symm
  have hc_eq : auxFlux aMinus bMinus = p * (1 + 4 * u ^ 2) := by
    have h1 : (stateTransform p u).1 = aMinus := congrArg Prod.fst hst
    have h2 : (stateTransform p u).2 = bMinus := congrArg Prod.snd hst
    have hc := auxFlux_stateTransform (u := u) hp
    rwa [h1, h2] at hc
  constructor
  · have hsum_pos : 0 < aMinus + 2 * bMinus + auxFlux aMinus bMinus := by
      have hsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
      have hfac : aMinus + 2 * bMinus + auxFlux aMinus bMinus =
          4 * p * (Real.sqrt (1 + u ^ 2) + u) ^ 2 := by
        rw [hc_eq, ha_eq, hb_eq]
        calc p * (3 + 4 * u ^ 2) + 2 * (4 * p * u * Real.sqrt (1 + u ^ 2)) + p * (1 + 4 * u ^ 2)
            = 4 * p * (Real.sqrt (1 + u ^ 2) ^ 2 + 2 * u * Real.sqrt (1 + u ^ 2) + u ^ 2) := by
              rw [hsq]; ring
          _ = 4 * p * (Real.sqrt (1 + u ^ 2) + u) ^ 2 := by ring
      have hu_lt : |u| < Real.sqrt (1 + u ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
      have hsu_pos : 0 < Real.sqrt (1 + u ^ 2) + u := by linarith [neg_le_abs u]
      rw [hfac]; positivity
    have hdiv : 0 < ((lam - 1) * (aMinus + bMinus) +
        (aMinus + 2 * bMinus + auxFlux aMinus bMinus)) / lam :=
      div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith)) hsum_pos) hlam_pos
    have hid : ((lam - 1) * (aMinus + bMinus) +
        (aMinus + 2 * bMinus + auxFlux aMinus bMinus)) / lam =
        (aMinus + bMinus / lam) + (bMinus + auxFlux aMinus bMinus / lam) := by
      field_simp [hlam_pos.ne']; ring
    linarith
  · have hac_pos : 0 < aMinus - auxFlux aMinus bMinus := by
      linarith [half_sub_auxFlux_eq_invStatePressure aMinus bMinus]
    have hdiv : 0 < ((lam - 1) * (aMinus - bMinus) + (aMinus - auxFlux aMinus bMinus)) / lam :=
      div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith)) hac_pos) hlam_pos
    have hid : ((lam - 1) * (aMinus - bMinus) + (aMinus - auxFlux aMinus bMinus)) / lam =
        (aMinus + bMinus / lam) - (bMinus + auxFlux aMinus bMinus / lam) := by
      field_simp [hlam_pos.ne']; ring
    linarith

/-- Right-state CFL flux bounds: for `|b_+| < a_+` and `1 ≤ λ`, setting `c_+ = c(a_+, b_+)`, we
have `-(a_+ - b_+ / λ) < b_+ - c_+ / λ < a_+ - b_+ / λ`. -/
theorem auxFlux_cfl_bounds_plus {aPlus bPlus lam : ℝ} (hab : |bPlus| < aPlus) (hlam : 1 ≤ lam) :
    -(aPlus - bPlus / lam) < bPlus - auxFlux aPlus bPlus / lam ∧
      bPlus - auxFlux aPlus bPlus / lam < aPlus - bPlus / lam := by
  have hab_neg : |-bPlus| < aPlus := by rwa [abs_neg]
  have h := auxFlux_cfl_bounds_minus hab_neg hlam
  rw [auxFlux_neg_right, neg_div] at h
  constructor <;> linarith

/-- Positivity `0 < a_- + b_- / λ` when `|b_-| < a_-` and `1 ≤ λ`. -/
theorem cfl_combination_minus_pos {aMinus bMinus lam : ℝ} (hab : |bMinus| < aMinus)
    (hlam : 1 ≤ lam) : 0 < aMinus + bMinus / lam := by
  linarith [auxFlux_cfl_bounds_minus hab hlam]

/-- Positivity `0 < a_+ - b_+ / λ` when `|b_+| < a_+` and `1 ≤ λ`. -/
theorem cfl_combination_plus_pos {aPlus bPlus lam : ℝ} (hab : |bPlus| < aPlus) (hlam : 1 ≤ lam) :
    0 < aPlus - bPlus / lam := by
  linarith [auxFlux_cfl_bounds_plus hab hlam]

/-- Discriminant positivity and strict `(-a, a)` bound for the explicit root of the quadratic
momentum step under `0 < a`, `η ∈ (0, 1/3]`, and `ξ ∈ (-a(1 + η), a(1 - η))`. -/
theorem discriminant_and_explicit_root_bounds {a η ξ : ℝ} (ha : 0 < a) (hη : η ∈ Ioc 0 (1 / 3))
    (hξ : ξ ∈ Ioo (-a * (1 + η)) (a * (1 - η))) :
    0 < 4 * a ^ 2 * (1 + 3 * η ^ 2) - 3 * ξ ^ 2 ∧
      |(ξ + η * Real.sqrt (4 * a ^ 2 * (1 + 3 * η ^ 2) - 3 * ξ ^ 2)) / (1 + 3 * η ^ 2)| < a := by
  rcases hη with ⟨hη_pos, hη_le⟩
  rcases hξ with ⟨hξ_gt, hξ_lt⟩
  have ha_eta : a * (1 - η) < a * (1 + η) := by linarith [mul_pos ha hη_pos]
  have hξ_abs : |ξ| < a * (1 + η) := abs_lt.mpr ⟨by linarith, hξ_lt.trans ha_eta⟩
  have hξ_sq : ξ ^ 2 < (a * (1 + η)) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hξ_abs (abs_nonneg ξ) two_ne_zero
  have hdisc_gt : (a * (1 - 3 * η)) ^ 2 < 4 * a ^ 2 * (1 + 3 * η ^ 2) - 3 * ξ ^ 2 := by
    linarith [show 4 * a ^ 2 * (1 + 3 * η ^ 2) - 3 * (a * (1 + η)) ^ 2 = (a * (1 - 3 * η)) ^ 2 by
      ring]
  have hdisc_pos : 0 < 4 * a ^ 2 * (1 + 3 * η ^ 2) - 3 * ξ ^ 2 :=
    (sq_nonneg _).trans_lt hdisc_gt
  refine ⟨hdisc_pos, ?_⟩
  have hden_pos : 0 < 1 + 3 * η ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos, abs_lt]
  constructor
  · have h13_nonneg : 0 ≤ a * (1 - 3 * η) := mul_nonneg ha.le (by linarith)
    have hsqrt_gt : a * (1 - 3 * η) < Real.sqrt (4 * a ^ 2 * (1 + 3 * η ^ 2) - 3 * ξ ^ 2) := by
      rw [← Real.sqrt_sq h13_nonneg]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc_gt
    have hmul : η * (a * (1 - 3 * η)) <
        η * Real.sqrt (4 * a ^ 2 * (1 + 3 * η ^ 2) - 3 * ξ ^ 2) :=
      mul_lt_mul_of_pos_left hsqrt_gt hη_pos
    linarith [show -a * (1 + η) + η * (a * (1 - 3 * η)) = -(a * (1 + 3 * η ^ 2)) by ring]
  · have hrhs_pos : 0 < a * (1 + 3 * η ^ 2) - ξ := by
      have : 0 < a * η + 3 * a * η ^ 2 := by positivity
      linarith
    have hsq_lt : (η * Real.sqrt (4 * a ^ 2 * (1 + 3 * η ^ 2) - 3 * ξ ^ 2)) ^ 2 <
        (a * (1 + 3 * η ^ 2) - ξ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hdisc_pos.le]
      have hfac : (a * (1 + 3 * η ^ 2) - ξ) ^ 2 -
          η ^ 2 * (4 * a ^ 2 * (1 + 3 * η ^ 2) - 3 * ξ ^ 2) =
          (1 + 3 * η ^ 2) * (a * (1 - η) - ξ) * (a * (1 + η) - ξ) := by ring
      have hf1 : 0 < a * (1 - η) - ξ := by linarith
      have hf2 : 0 < a * (1 + η) - ξ := by linarith
      linarith [show 0 < (1 + 3 * η ^ 2) * (a * (1 - η) - ξ) * (a * (1 + η) - ξ) by positivity]
    have hnonneg : 0 ≤ η * Real.sqrt (4 * a ^ 2 * (1 + 3 * η ^ 2) - 3 * ξ ^ 2) := by positivity
    have hlt : η * Real.sqrt (4 * a ^ 2 * (1 + 3 * η ^ 2) - 3 * ξ ^ 2) <
        a * (1 + 3 * η ^ 2) - ξ := by
      rw [← Real.sqrt_sq hnonneg, ← Real.sqrt_sq hrhs_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    linarith

/-! ### 3. Triangular balance region path integrals and the local `Euler` solver -/

/-- Forward vertical boundary cord `γ_0(s) = (t̄ + Δt, x̄ - Δx + 2 Δx s)` (`s ∈ [0, 1]`) of the
triangular balance region `Ω`, with midpoint `P' = (t̄ + Δt, x̄)`. -/
def balancePath0 (tBar xBar dt dx s : ℝ) : ℝ × ℝ := (tBar + dt, xBar - dx + 2 * dx * s)

/-- Upper backward boundary cord `γ_1(s) = (t̄ + Δt - 2 Δt s, x̄ + Δx - Δx s)` (`s ∈ [0, 1]`) of
the triangular balance region `Ω`, with midpoint `P_+ = (t̄, x̄ + Δx / 2)`. -/
def balancePath1 (tBar xBar dt dx s : ℝ) : ℝ × ℝ := (tBar + dt - 2 * dt * s, xBar + dx - dx * s)

/-- Lower backward boundary cord `γ_2(s) = (t̄ - Δt + 2 Δt s, x̄ - Δx s)` (`s ∈ [0, 1]`) of the
triangular balance region `Ω`, with midpoint `P_- = (t̄, x̄ - Δx / 2)`. -/
def balancePath2 (tBar xBar dt dx s : ℝ) : ℝ × ℝ := (tBar - dt + 2 * dt * s, xBar - dx * s)

lemma balancePath0_def :
    balancePath0 = fun tBar xBar dt dx s ↦ (tBar + dt, xBar - dx + 2 * dx * s) := by rfl
lemma balancePath1_def :
    balancePath1 = fun tBar xBar dt dx s ↦ (tBar + dt - 2 * dt * s, xBar + dx - dx * s) := by rfl
lemma balancePath2_def :
    balancePath2 = fun tBar xBar dt dx s ↦ (tBar - dt + 2 * dt * s, xBar - dx * s) := by rfl

/-- The midpoints (`s = 1 / 2`) of `γ_0`, `γ_1`, `γ_2` are `P' = (t̄ + Δt, x̄)`,
`P_+ = (t̄, x̄ + Δx / 2)`, and `P_- = (t̄, x̄ - Δx / 2)`. -/
theorem balancePath_midpoints (tBar xBar dt dx : ℝ) :
    balancePath0 tBar xBar dt dx (1 / 2) = (tBar + dt, xBar) ∧
      balancePath1 tBar xBar dt dx (1 / 2) = (tBar, xBar + dx / 2) ∧
      balancePath2 tBar xBar dt dx (1 / 2) = (tBar, xBar - dx / 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [balancePath0, balancePath1, balancePath2] <;> ring

/-- Line integral `∫_γ (x α dx - x β dt)` of a constant-state radial conservation 1-form along a
curve `γ : ℝ → ℝ × ℝ` parametrized on `[0, 1]`. -/
noncomputable def contourBalanceIntegral (γ : ℝ → ℝ × ℝ) (α β : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    ((γ s).2 * α * deriv (fun τ ↦ (γ τ).2) s - (γ s).2 * β * deriv (fun τ ↦ (γ τ).1) s)

lemma contourBalanceIntegral_def :
    contourBalanceIntegral = fun γ α β ↦
      ∫ s in (0 : ℝ)..1,
        ((γ s).2 * α * deriv (fun τ ↦ (γ τ).2) s - (γ s).2 * β * deriv (fun τ ↦ (γ τ).1) s) := by
  rfl

lemma contourBalanceIntegral_apply (γ : ℝ → ℝ × ℝ) (α β : ℝ) :
    contourBalanceIntegral γ α β =
      ∫ s in (0 : ℝ)..1,
        ((γ s).2 * α * deriv (fun τ ↦ (γ τ).2) s - (γ s).2 * β * deriv (fun τ ↦ (γ τ).1) s) := by
  rfl

private lemma deriv_affine (c₀ c₁ s : ℝ) : deriv (fun τ : ℝ ↦ c₀ + c₁ * τ) s = c₁ := by
  have h : HasDerivAt (fun τ : ℝ ↦ c₀ + c₁ * τ) (0 + c₁ * 1) s :=
    (hasDerivAt_const s c₀).add ((hasDerivAt_id s).const_mul c₁)
  rw [h.deriv]; ring

private lemma integral_affine (c₀ c₁ a b : ℝ) :
    (∫ s in a..b, (c₀ + c₁ * s)) = (c₀ * b + c₁ / 2 * b ^ 2) - (c₀ * a + c₁ / 2 * a ^ 2) := by
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun τ : ℝ ↦ c₀ * τ + c₁ / 2 * τ ^ 2) (c₀ + c₁ * s) s := by
    intro s _
    have h1 : HasDerivAt (fun τ : ℝ ↦ c₀ * τ) (c₀ * 1) s := (hasDerivAt_id s).const_mul c₀
    have h2 : HasDerivAt (fun τ : ℝ ↦ c₁ / 2 * τ ^ 2) (c₁ / 2 * (2 * s ^ (2 - 1))) s :=
      (hasDerivAt_pow 2 s).const_mul (c₁ / 2)
    convert h1.add h2 using 1; ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by continuity) a b)

private lemma contourBalanceIntegral_affine (t₀ vt x₀ vx α β : ℝ) :
    contourBalanceIntegral (fun s ↦ (t₀ + vt * s, x₀ + vx * s)) α β =
      (x₀ + vx / 2) * (α * vx - β * vt) := by
  rw [contourBalanceIntegral_apply]
  have hcongr : (fun s : ℝ ↦
      (x₀ + vx * s) * α * deriv (fun τ ↦ x₀ + vx * τ) s -
        (x₀ + vx * s) * β * deriv (fun τ ↦ t₀ + vt * τ) s) =
      fun s : ℝ ↦ x₀ * (α * vx - β * vt) + vx * (α * vx - β * vt) * s := by
    ext s; rw [deriv_affine x₀ vx s, deriv_affine t₀ vt s]; ring
  rw [hcongr, integral_affine _ _ 0 1]; ring

/-- Exact evaluation of the path integral along `γ_0`: when `Δx = 2 λ Δt`,
`∫_{γ_0} (x α dx - x β dt) = α ∫_{x̄ - Δx}^{x̄ + Δx} x dx = 4 α λ Δt x̄`. -/
theorem contourBalanceIntegral_balancePath0 {tBar xBar dt dx lam : ℝ} (hdx : dx = 2 * lam * dt)
    (α β : ℝ) :
    contourBalanceIntegral (balancePath0 tBar xBar dt dx) α β =
        α * (∫ x in (xBar - dx)..(xBar + dx), x) ∧
      contourBalanceIntegral (balancePath0 tBar xBar dt dx) α β = 4 * α * lam * dt * xBar := by
  have hp : balancePath0 tBar xBar dt dx =
      fun s ↦ ((tBar + dt) + 0 * s, (xBar - dx) + (2 * dx) * s) := by
    ext s <;> simp [balancePath0]
  have hint_x : (∫ x in (xBar - dx)..(xBar + dx), x) = 2 * dx * xBar := by
    have hx_eq : (fun x : ℝ ↦ x) = fun x : ℝ ↦ 0 + 1 * x := by ext x; ring
    rw [hx_eq, integral_affine 0 1 (xBar - dx) (xBar + dx)]; ring
  rw [hp, contourBalanceIntegral_affine, hint_x]
  exact ⟨by ring, by rw [hdx]; ring⟩

/-- Exact evaluation of the path integral along `γ_1`: when `Δx = 2 λ Δt`,
`∫_{γ_1} (x α dx - x β dt) = -2 (λ α - β) Δt (x̄ + (1 / 2) Δx)`. -/
theorem contourBalanceIntegral_balancePath1 {tBar xBar dt dx lam : ℝ} (hdx : dx = 2 * lam * dt)
    (α β : ℝ) :
    contourBalanceIntegral (balancePath1 tBar xBar dt dx) α β =
      -2 * (lam * α - β) * dt * (xBar + 1 / 2 * dx) := by
  have hp : balancePath1 tBar xBar dt dx =
      fun s ↦ ((tBar + dt) + (-2 * dt) * s, (xBar + dx) + (-dx) * s) := by
    ext s <;> simp [balancePath1] <;> ring
  rw [hp, contourBalanceIntegral_affine, hdx]; ring

/-- Exact evaluation of the path integral along `γ_2`: when `Δx = 2 λ Δt`,
`∫_{γ_2} (x α dx - x β dt) = -2 (λ α + β) Δt (x̄ - (1 / 2) Δx)`. -/
theorem contourBalanceIntegral_balancePath2 {tBar xBar dt dx lam : ℝ} (hdx : dx = 2 * lam * dt)
    (α β : ℝ) :
    contourBalanceIntegral (balancePath2 tBar xBar dt dx) α β =
      -2 * (lam * α + β) * dt * (xBar - 1 / 2 * dx) := by
  have hp : balancePath2 tBar xBar dt dx =
      fun s ↦ ((tBar - dt) + (2 * dt) * s, xBar + (-dx) * s) := by
    ext s <;> simp [balancePath2]; ring
  rw [hp, contourBalanceIntegral_affine, hdx]; ring

/-- Relative radial mesh ratio `q̃ = Δx / (2 x̄)` for `x̄ > 0`. -/
noncomputable def eulerQ (xBar dx : ℝ) : ℝ := dx / (2 * xBar)

lemma eulerQ_def : eulerQ = fun xBar dx ↦ dx / (2 * xBar) := by rfl
lemma eulerQ_apply (xBar dx : ℝ) : eulerQ xBar dx = dx / (2 * xBar) := by rfl

/-- Explicit energy-variable update
`a' = (1/2)(a_- + b_- / λ)(1 - q̃) + (1/2)(a_+ - b_+ / λ)(1 + q̃)` for `x̄ > 0`. -/
noncomputable def eulerAPrime (aMinus bMinus aPlus bPlus xBar dx lam : ℝ) : ℝ :=
  1 / 2 * (aMinus + bMinus / lam) * (1 - eulerQ xBar dx) +
    1 / 2 * (aPlus - bPlus / lam) * (1 + eulerQ xBar dx)

lemma eulerAPrime_def :
    eulerAPrime = fun aMinus bMinus aPlus bPlus xBar dx lam ↦
      1 / 2 * (aMinus + bMinus / lam) * (1 - eulerQ xBar dx) +
        1 / 2 * (aPlus - bPlus / lam) * (1 + eulerQ xBar dx) := by rfl

lemma eulerAPrime_apply (aMinus bMinus aPlus bPlus xBar dx lam : ℝ) :
    eulerAPrime aMinus bMinus aPlus bPlus xBar dx lam =
      1 / 2 * (aMinus + bMinus / lam) * (1 - eulerQ xBar dx) +
        1 / 2 * (aPlus - bPlus / lam) * (1 + eulerQ xBar dx) := by rfl

/-- Dimensionless radial source parameter `η = q̃ / (3 λ)`. -/
noncomputable def eulerEta (xBar dx lam : ℝ) : ℝ := eulerQ xBar dx / (3 * lam)

lemma eulerEta_def : eulerEta = fun xBar dx lam ↦ eulerQ xBar dx / (3 * lam) := by rfl
lemma eulerEta_apply (xBar dx lam : ℝ) : eulerEta xBar dx lam = eulerQ xBar dx / (3 * lam) := by
  rfl

/-- Shifted momentum-balance right-hand side
`ξ = (1/2)(b_- + c_- / λ)(1 - q̃) + (1/2)(b_+ - c_+ / λ)(1 + q̃) - a' η`. -/
noncomputable def eulerXi (aMinus bMinus aPlus bPlus xBar dx lam : ℝ) : ℝ :=
  1 / 2 * (bMinus + auxFlux aMinus bMinus / lam) * (1 - eulerQ xBar dx) +
    1 / 2 * (bPlus - auxFlux aPlus bPlus / lam) * (1 + eulerQ xBar dx) -
    eulerAPrime aMinus bMinus aPlus bPlus xBar dx lam * eulerEta xBar dx lam

lemma eulerXi_def :
    eulerXi = fun aMinus bMinus aPlus bPlus xBar dx lam ↦
      1 / 2 * (bMinus + auxFlux aMinus bMinus / lam) * (1 - eulerQ xBar dx) +
        1 / 2 * (bPlus - auxFlux aPlus bPlus / lam) * (1 + eulerQ xBar dx) -
        eulerAPrime aMinus bMinus aPlus bPlus xBar dx lam * eulerEta xBar dx lam := by rfl

lemma eulerXi_apply (aMinus bMinus aPlus bPlus xBar dx lam : ℝ) :
    eulerXi aMinus bMinus aPlus bPlus xBar dx lam =
      1 / 2 * (bMinus + auxFlux aMinus bMinus / lam) * (1 - eulerQ xBar dx) +
        1 / 2 * (bPlus - auxFlux aPlus bPlus / lam) * (1 + eulerQ xBar dx) -
        eulerAPrime aMinus bMinus aPlus bPlus xBar dx lam * eulerEta xBar dx lam := by rfl

/-- Explicit positive-branch momentum-variable update
`b' = (ξ + η √(4 a'² (1 + 3 η²) - 3 ξ²)) / (1 + 3 η²)` for `x̄ > 0`. -/
noncomputable def eulerBPrime (aMinus bMinus aPlus bPlus xBar dx lam : ℝ) : ℝ :=
  let a' := eulerAPrime aMinus bMinus aPlus bPlus xBar dx lam
  let η := eulerEta xBar dx lam
  let ξ := eulerXi aMinus bMinus aPlus bPlus xBar dx lam
  (ξ + η * Real.sqrt (4 * a' ^ 2 * (1 + 3 * η ^ 2) - 3 * ξ ^ 2)) / (1 + 3 * η ^ 2)

lemma eulerBPrime_def :
    eulerBPrime = fun aMinus bMinus aPlus bPlus xBar dx lam ↦
      let a' := eulerAPrime aMinus bMinus aPlus bPlus xBar dx lam
      let η := eulerEta xBar dx lam
      let ξ := eulerXi aMinus bMinus aPlus bPlus xBar dx lam
      (ξ + η * Real.sqrt (4 * a' ^ 2 * (1 + 3 * η ^ 2) - 3 * ξ ^ 2)) / (1 + 3 * η ^ 2) := by rfl

lemma eulerBPrime_apply (aMinus bMinus aPlus bPlus xBar dx lam : ℝ) :
    eulerBPrime aMinus bMinus aPlus bPlus xBar dx lam =
      let a' := eulerAPrime aMinus bMinus aPlus bPlus xBar dx lam
      let η := eulerEta xBar dx lam
      let ξ := eulerXi aMinus bMinus aPlus bPlus xBar dx lam
      (ξ + η * Real.sqrt (4 * a' ^ 2 * (1 + 3 * η ^ 2) - 3 * ξ ^ 2)) / (1 + 3 * η ^ 2) := by rfl

/-- Local staggered-grid update map `Euler(a_-, b_-, a_+, b_+, x̄, Δx, λ) = (a', b')`, evaluating
`(eulerAPrime, eulerBPrime)` for `x̄ > 0` and the boundary reflection `(a_+ - b_+ / λ, 0)` at
`x̄ = 0`. -/
noncomputable def eulerStep (aMinus bMinus aPlus bPlus xBar dx lam : ℝ) : ℝ × ℝ :=
  if 0 < xBar then
    (eulerAPrime aMinus bMinus aPlus bPlus xBar dx lam,
      eulerBPrime aMinus bMinus aPlus bPlus xBar dx lam)
  else
    (aPlus - bPlus / lam, 0)

lemma eulerStep_def :
    eulerStep = fun aMinus bMinus aPlus bPlus xBar dx lam ↦
      if 0 < xBar then
        (eulerAPrime aMinus bMinus aPlus bPlus xBar dx lam,
          eulerBPrime aMinus bMinus aPlus bPlus xBar dx lam)
      else
        (aPlus - bPlus / lam, 0) := by rfl

lemma eulerStep_of_pos {xBar : ℝ} (hx : 0 < xBar) (aMinus bMinus aPlus bPlus dx lam : ℝ) :
    eulerStep aMinus bMinus aPlus bPlus xBar dx lam =
      (eulerAPrime aMinus bMinus aPlus bPlus xBar dx lam,
        eulerBPrime aMinus bMinus aPlus bPlus xBar dx lam) := by
  simp [eulerStep, hx]

@[simp]
lemma eulerStep_zero (aMinus bMinus aPlus bPlus dx lam : ℝ) :
    eulerStep aMinus bMinus aPlus bPlus 0 dx lam = (aPlus - bPlus / lam, 0) := by
  simp [eulerStep]

/-- For `x̄ > 0`, `Δt > 0`, `λ > 0`, and `Δx = 2 λ Δt`, the discretized first contour balance law
`Ĩ_{0,a} = -Ĩ_{1,a} - Ĩ_{2,a}` is equivalent to
`a' = eulerAPrime(a_-, b_-, a_+, b_+, x̄, Δx, λ)`. -/
theorem balance_a_iff_eulerAPrime {tBar xBar dt dx lam : ℝ} (hxBar : 0 < xBar) (hdt : 0 < dt)
    (hlam : 0 < lam) (hdx : dx = 2 * lam * dt)
    (aMinus bMinus aPlus bPlus aPrime bPrime : ℝ) :
    contourBalanceIntegral (balancePath0 tBar xBar dt dx) aPrime bPrime =
        -contourBalanceIntegral (balancePath1 tBar xBar dt dx) aPlus bPlus -
          contourBalanceIntegral (balancePath2 tBar xBar dt dx) aMinus bMinus ↔
      aPrime = eulerAPrime aMinus bMinus aPlus bPlus xBar dx lam := by
  rw [(contourBalanceIntegral_balancePath0 hdx aPrime bPrime).2,
    contourBalanceIntegral_balancePath1 hdx aPlus bPlus,
    contourBalanceIntegral_balancePath2 hdx aMinus bMinus, eulerAPrime_apply, eulerQ_apply]
  have hne : 4 * lam * dt * xBar ≠ 0 := by positivity
  have hid : -(-2 * (lam * aPlus - bPlus) * dt * (xBar + 1 / 2 * dx)) -
      -2 * (lam * aMinus + bMinus) * dt * (xBar - 1 / 2 * dx) =
      (1 / 2 * (aMinus + bMinus / lam) * (1 - dx / (2 * xBar)) +
        1 / 2 * (aPlus - bPlus / lam) * (1 + dx / (2 * xBar))) * (4 * lam * dt * xBar) := by
    field_simp [hlam.ne', hxBar.ne']; ring
  rw [hid, show 4 * aPrime * lam * dt * xBar = aPrime * (4 * lam * dt * xBar) by ring]
  exact mul_left_inj' hne

/-- For `x̄ > 0`, `Δt > 0`, `λ > 0`, and `Δx = 2 λ Δt`, the discretized second contour balance law
`Ĩ_{0,b} = -Ĩ_{1,b} - Ĩ_{2,b} + (a' - c') Δt Δx` is equivalent to the momentum ansatz and, upon
substituting `c' = c(a', b')` with `a' = eulerAPrime(...)`, to `b' = ξ + η √(4 a'² - 3 b'²)`. -/
theorem balance_b_iff_implicit {tBar xBar dt dx lam : ℝ} (hxBar : 0 < xBar) (hdt : 0 < dt)
    (hlam : 0 < lam) (hdx : dx = 2 * lam * dt) (aMinus bMinus aPlus bPlus bPrime : ℝ) :
    let aPrime := eulerAPrime aMinus bMinus aPlus bPlus xBar dx lam
    let cMinus := auxFlux aMinus bMinus
    let cPlus := auxFlux aPlus bPlus
    let cPrime := auxFlux aPrime bPrime
    (contourBalanceIntegral (balancePath0 tBar xBar dt dx) bPrime cPrime =
        -contourBalanceIntegral (balancePath1 tBar xBar dt dx) bPlus cPlus -
          contourBalanceIntegral (balancePath2 tBar xBar dt dx) bMinus cMinus +
          (aPrime - cPrime) * dt * dx ↔
      bPrime =
        1 / 2 * (bPlus - cPlus / lam) * (1 + eulerQ xBar dx) +
          1 / 2 * (bMinus + cMinus / lam) * (1 - eulerQ xBar dx) +
          (aPrime - cPrime) * (eulerQ xBar dx / (2 * lam))) ∧
    (contourBalanceIntegral (balancePath0 tBar xBar dt dx) bPrime cPrime =
        -contourBalanceIntegral (balancePath1 tBar xBar dt dx) bPlus cPlus -
          contourBalanceIntegral (balancePath2 tBar xBar dt dx) bMinus cMinus +
          (aPrime - cPrime) * dt * dx ↔
      bPrime =
        eulerXi aMinus bMinus aPlus bPlus xBar dx lam +
          eulerEta xBar dx lam * Real.sqrt (4 * aPrime ^ 2 - 3 * bPrime ^ 2)) := by
  intro aPrime cMinus cPlus cPrime
  have h1 :
      contourBalanceIntegral (balancePath0 tBar xBar dt dx) bPrime cPrime =
          -contourBalanceIntegral (balancePath1 tBar xBar dt dx) bPlus cPlus -
            contourBalanceIntegral (balancePath2 tBar xBar dt dx) bMinus cMinus +
            (aPrime - cPrime) * dt * dx ↔
        bPrime =
          1 / 2 * (bPlus - cPlus / lam) * (1 + eulerQ xBar dx) +
            1 / 2 * (bMinus + cMinus / lam) * (1 - eulerQ xBar dx) +
            (aPrime - cPrime) * (eulerQ xBar dx / (2 * lam)) := by
    rw [(contourBalanceIntegral_balancePath0 hdx bPrime cPrime).2,
      contourBalanceIntegral_balancePath1 hdx bPlus cPlus,
      contourBalanceIntegral_balancePath2 hdx bMinus cMinus, eulerQ_apply]
    have hne : 4 * lam * dt * xBar ≠ 0 := by positivity
    have hid : -(-2 * (lam * bPlus - cPlus) * dt * (xBar + 1 / 2 * dx)) -
        -2 * (lam * bMinus + cMinus) * dt * (xBar - 1 / 2 * dx) + (aPrime - cPrime) * dt * dx =
        (1 / 2 * (bPlus - cPlus / lam) * (1 + dx / (2 * xBar)) +
          1 / 2 * (bMinus + cMinus / lam) * (1 - dx / (2 * xBar)) +
          (aPrime - cPrime) * (dx / (2 * xBar) / (2 * lam))) * (4 * lam * dt * xBar) := by
      field_simp [hlam.ne', hxBar.ne']; ring
    rw [hid, show 4 * bPrime * lam * dt * xBar = bPrime * (4 * lam * dt * xBar) by ring]
    exact mul_left_inj' hne
  refine ⟨h1, h1.trans ?_⟩
  have hrhs :
      1 / 2 * (bPlus - cPlus / lam) * (1 + eulerQ xBar dx) +
          1 / 2 * (bMinus + cMinus / lam) * (1 - eulerQ xBar dx) +
          (aPrime - cPrime) * (eulerQ xBar dx / (2 * lam)) =
        eulerXi aMinus bMinus aPlus bPlus xBar dx lam +
          eulerEta xBar dx lam * Real.sqrt (4 * aPrime ^ 2 - 3 * bPrime ^ 2) := by
    simp only [cPrime, cMinus, cPlus, aPrime, auxFlux_apply, eulerXi_apply, eulerEta_apply]; ring
  rw [hrhs]

private lemma implicit_momentum_root_unique_aux {a η ξ b : ℝ} (ha : 0 < a)
    (hη : η ∈ Ioc 0 (1 / 3)) (hξ : ξ ∈ Ioo (-a * (1 + η)) (a * (1 - η))) :
    (|b| < a ∧ b = ξ + η * Real.sqrt (4 * a ^ 2 - 3 * b ^ 2)) ↔
      b = (ξ + η * Real.sqrt (4 * a ^ 2 * (1 + 3 * η ^ 2) - 3 * ξ ^ 2)) / (1 + 3 * η ^ 2) := by
  rcases discriminant_and_explicit_root_bounds ha hη hξ with ⟨hdisc, hroot_lt⟩
  rcases hη with ⟨hη_pos, hη_le⟩
  rcases hξ with ⟨hξ_gt, hξ_lt⟩
  have hS_pos_raw : 0 < Real.sqrt (4 * a ^ 2 * (1 + 3 * η ^ 2) - 3 * ξ ^ 2) :=
    Real.sqrt_pos.mpr hdisc
  have hS_sq_raw : Real.sqrt (4 * a ^ 2 * (1 + 3 * η ^ 2) - 3 * ξ ^ 2) ^ 2 =
      4 * a ^ 2 * (1 + 3 * η ^ 2) - 3 * ξ ^ 2 := Real.sq_sqrt hdisc.le
  generalize Real.sqrt (4 * a ^ 2 * (1 + 3 * η ^ 2) - 3 * ξ ^ 2) = S at *
  have hden_pos : 0 < 1 + 3 * η ^ 2 := by positivity
  have ha_eta_pos : 0 < a * η := mul_pos ha hη_pos
  constructor
  · rintro ⟨hb_abs, hb_eq⟩
    have hb_disc : 0 < 4 * a ^ 2 - 3 * b ^ 2 := four_sq_sub_three_sq_pos hb_abs
    have hb_ge_ξ : ξ ≤ b := by
      linarith [show 0 ≤ η * Real.sqrt (4 * a ^ 2 - 3 * b ^ 2) by positivity]
    have hsq1 : (b - ξ) ^ 2 = η ^ 2 * (4 * a ^ 2 - 3 * b ^ 2) := by
      rw [show b - ξ = η * Real.sqrt (4 * a ^ 2 - 3 * b ^ 2) by linarith, mul_pow,
        Real.sq_sqrt hb_disc.le]
    have hsq2 : ((1 + 3 * η ^ 2) * b - ξ) ^ 2 = (η * S) ^ 2 := by
      have hid : ((1 + 3 * η ^ 2) * b - ξ) ^ 2 -
          (1 + 3 * η ^ 2) * ((b - ξ) ^ 2 - η ^ 2 * (4 * a ^ 2 - 3 * b ^ 2)) =
          η ^ 2 * (4 * a ^ 2 * (1 + 3 * η ^ 2) - 3 * ξ ^ 2) := by ring
      rw [hsq1, sub_self, mul_zero, sub_zero, ← hS_sq_raw] at hid
      linarith [show (η * S) ^ 2 = η ^ 2 * S ^ 2 by ring]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with hpos | hneg
    · rw [eq_div_iff hden_pos.ne']; linarith
    · exfalso
      have hmul_gt : (1 + 3 * η ^ 2) * (-a) < (1 + 3 * η ^ 2) * b :=
        mul_lt_mul_of_pos_left (abs_lt.mp hb_abs).1 hden_pos
      have hηS_lt : η * S < ξ + a * (1 + 3 * η ^ 2) := by
        linarith [show (1 + 3 * η ^ 2) * (-a) = -(a * (1 + 3 * η ^ 2)) by ring]
      have hsq_lt : (η * S) ^ 2 < (ξ + a * (1 + 3 * η ^ 2)) ^ 2 :=
        pow_lt_pow_left₀ hηS_lt (by positivity) two_ne_zero
      have hfac : (η * S) ^ 2 - (ξ + a * (1 + 3 * η ^ 2)) ^ 2 =
          ((1 + 3 * η ^ 2) * (ξ + a * (1 + η))) * (-a * (1 - η) - ξ) := by
        rw [mul_pow, hS_sq_raw]; ring
      have hf1 : 0 < (1 + 3 * η ^ 2) * (ξ + a * (1 + η)) := mul_pos hden_pos (by linarith)
      have hneg_ξ_lt : -ξ < a * (1 - η) := by
        by_contra hge
        have hprod := mul_nonneg hf1.le (by linarith : 0 ≤ -a * (1 - η) - ξ)
        linarith
      have hmul_ge : (1 + 3 * η ^ 2) * ξ ≤ (1 + 3 * η ^ 2) * b :=
        mul_le_mul_of_nonneg_left hb_ge_ξ hden_pos.le
      have h3ηξ : S ≤ -3 * η * ξ := by
        apply le_of_mul_le_mul_left _ hη_pos
        linarith [show (1 + 3 * η ^ 2) * ξ - ξ = -(η * (-3 * η * ξ)) by ring]
      have hξ_neg : 0 < -ξ := by
        by_contra hle
        have : -3 * η * ξ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
          (by linarith : -3 * η ≤ 0) (by linarith : 0 ≤ ξ)
        linarith
      have h9 : S ^ 2 ≤ 9 * η ^ 2 * ξ ^ 2 := by
        have := pow_le_pow_left₀ hS_pos_raw.le h3ηξ 2
        linarith [show (-3 * η * ξ) ^ 2 = 9 * η ^ 2 * ξ ^ 2 by ring]
      have h3ξ2 : 4 * a ^ 2 ≤ 3 * ξ ^ 2 := by
        by_contra hlt3
        have hpos3 : 0 < (1 + 3 * η ^ 2) * (4 * a ^ 2 - 3 * ξ ^ 2) :=
          mul_pos hden_pos (by linarith)
        linarith [show (1 + 3 * η ^ 2) * (4 * a ^ 2 - 3 * ξ ^ 2) = S ^ 2 - 9 * η ^ 2 * ξ ^ 2 by
          rw [hS_sq_raw]; ring]
      have hξ2_lt : ξ ^ 2 < a ^ 2 := by
        have hlt_a : -ξ < a := by linarith
        have := pow_lt_pow_left₀ hlt_a hξ_neg.le two_ne_zero
        linarith [show (-ξ) ^ 2 = ξ ^ 2 by ring]
      have ha2_pos : 0 < a ^ 2 := pow_pos ha 2
      linarith
  · rintro rfl
    refine ⟨hroot_lt, ?_⟩
    have hb₀_disc : 4 * a ^ 2 - 3 * ((ξ + η * S) / (1 + 3 * η ^ 2)) ^ 2 =
        ((S - 3 * η * ξ) / (1 + 3 * η ^ 2)) ^ 2 := by
      have hid : 4 * a ^ 2 * (1 + 3 * η ^ 2) ^ 2 - 3 * (ξ + η * S) ^ 2 =
          (S - 3 * η * ξ) ^ 2 +
            (1 + 3 * η ^ 2) * (4 * a ^ 2 * (1 + 3 * η ^ 2) - 3 * ξ ^ 2 - S ^ 2) := by ring
      rw [← hS_sq_raw, sub_self, mul_zero, add_zero] at hid
      field_simp [hden_pos.ne']
      linarith [show (S - 3 * ξ * η) ^ 2 = (S - 3 * η * ξ) ^ 2 by ring]
    have hnum_nonneg : 0 ≤ (S - 3 * η * ξ) / (1 + 3 * η ^ 2) := by
      apply div_nonneg _ hden_pos.le
      by_cases hξ0 : ξ ≤ 0
      · have : 3 * η * ξ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hξ0
        linarith
      · push Not at hξ0
        have hlt_a : ξ < a := by linarith
        have hξ2 : ξ ^ 2 < a ^ 2 := pow_lt_pow_left₀ hlt_a hξ0.le two_ne_zero
        have hdiff : (3 * η * ξ) ^ 2 < S ^ 2 := by
          have : 0 < (1 + 3 * η ^ 2) * (4 * a ^ 2 - 3 * ξ ^ 2) :=
            mul_pos hden_pos (by linarith [pow_pos ha 2])
          linarith [show S ^ 2 - (3 * η * ξ) ^ 2 =
            (1 + 3 * η ^ 2) * (4 * a ^ 2 - 3 * ξ ^ 2) by rw [hS_sq_raw]; ring]
        have h3_nonneg : 0 ≤ 3 * η * ξ := by positivity
        have hlt_sqrt : 3 * η * ξ < S := by
          rw [← Real.sqrt_sq h3_nonneg, ← Real.sqrt_sq hS_pos_raw.le]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hdiff
        linarith
    rw [hb₀_disc, Real.sqrt_sq hnum_nonneg]
    field_simp [hden_pos.ne']; ring

private lemma euler_interior_params_valid {aMinus bMinus aPlus bPlus xBar dx lam : ℝ}
    (hxBar : 0 < xBar) (hdx_pos : 0 < dx) (hdx_le : dx ≤ 2 * xBar) (hlam : 1 ≤ lam)
    (hMinus : |bMinus| < aMinus) (hPlus : |bPlus| < aPlus) :
    0 < eulerAPrime aMinus bMinus aPlus bPlus xBar dx lam ∧
      eulerEta xBar dx lam ∈ Ioc 0 (1 / 3) ∧
      eulerXi aMinus bMinus aPlus bPlus xBar dx lam ∈
        Ioo (-eulerAPrime aMinus bMinus aPlus bPlus xBar dx lam * (1 + eulerEta xBar dx lam))
          (eulerAPrime aMinus bMinus aPlus bPlus xBar dx lam * (1 - eulerEta xBar dx lam)) := by
  have hq_pos : 0 < eulerQ xBar dx := by rw [eulerQ_apply]; positivity
  have hq_le : eulerQ xBar dx ≤ 1 := by rw [eulerQ_apply, div_le_one (by positivity)]; exact hdx_le
  have hm := auxFlux_cfl_bounds_minus hMinus hlam
  have hp := auxFlux_cfl_bounds_plus hPlus hlam
  have hm_pos : 0 < aMinus + bMinus / lam := by linarith
  have hp_pos : 0 < aPlus - bPlus / lam := by linarith
  have h1q_nonneg : 0 ≤ 1 / 2 * (1 - eulerQ xBar dx) := by linarith
  have h1q_pos : 0 < 1 / 2 * (1 + eulerQ xBar dx) := by linarith
  have ha_pos : 0 < eulerAPrime aMinus bMinus aPlus bPlus xBar dx lam := by
    rw [eulerAPrime_apply]
    have t1 : 0 ≤ 1 / 2 * (aMinus + bMinus / lam) * (1 - eulerQ xBar dx) :=
      by linarith [mul_nonneg hm_pos.le h1q_nonneg]
    have t2 : 0 < 1 / 2 * (aPlus - bPlus / lam) * (1 + eulerQ xBar dx) :=
      by linarith [mul_pos hp_pos h1q_pos]
    linarith
  have hη_mem : eulerEta xBar dx lam ∈ Ioc 0 (1 / 3) := by
    rw [eulerEta_apply]
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨ha_pos, hη_mem, ?_⟩
  rw [mem_Ioo, eulerXi_apply, eulerAPrime_apply]
  have ml1 := mul_le_mul_of_nonneg_right hm.1.le h1q_nonneg
  have mu1 := mul_le_mul_of_nonneg_right hm.2.le h1q_nonneg
  have pl1 := mul_lt_mul_of_pos_right hp.1 h1q_pos
  have pu1 := mul_lt_mul_of_pos_right hp.2 h1q_pos
  constructor <;> linarith

/-- In the interior regime (`0 < x̄`, `0 < Δx ≤ 2 x̄`, `1 ≤ λ`, `|b_±| < a_±`), `eulerBPrime` is the
unique state `b' ∈ (-a', a')` solving the implicit momentum balance equation
`b' = ξ + η √(4 a'² - 3 b'²)`. -/
theorem eulerBPrime_unique {aMinus bMinus aPlus bPlus xBar dx lam : ℝ} (hxBar : 0 < xBar)
    (hdx_pos : 0 < dx) (hdx_le : dx ≤ 2 * xBar) (hlam : 1 ≤ lam)
    (hMinus : |bMinus| < aMinus) (hPlus : |bPlus| < aPlus) (bPrime : ℝ) :
    let aPrime := eulerAPrime aMinus bMinus aPlus bPlus xBar dx lam
    let η := eulerEta xBar dx lam
    let ξ := eulerXi aMinus bMinus aPlus bPlus xBar dx lam
    (|bPrime| < aPrime ∧ bPrime = ξ + η * Real.sqrt (4 * aPrime ^ 2 - 3 * bPrime ^ 2)) ↔
      bPrime = eulerBPrime aMinus bMinus aPlus bPlus xBar dx lam := by
  rcases euler_interior_params_valid hxBar hdx_pos hdx_le hlam hMinus hPlus with ⟨ha, hη, hξ⟩
  exact implicit_momentum_root_unique_aux ha hη hξ

/-- State-space invariance of `eulerStep`: for `0 ≤ x̄`, `0 < Δx`, `1 ≤ λ`, `|b_-| < a_-`,
`|b_+| < a_+`, and `(0 < x̄ → Δx ≤ 2 x̄)`, the updated state `(a', b') = eulerStep(...)` satisfies
`|b'| < a'` (`(a', b') ∈ transformedStateSpace`) in both interior (`x̄ > 0`) and boundary (`x̄ = 0`)
cases. -/
theorem eulerStep_mem_transformedStateSpace {aMinus bMinus aPlus bPlus xBar dx lam : ℝ}
    (hxBar : 0 ≤ xBar) (hdx : 0 < dx) (hlam : 1 ≤ lam)
    (hMinus : |bMinus| < aMinus) (hPlus : |bPlus| < aPlus)
    (hcfl : 0 < xBar → dx ≤ 2 * xBar) :
    eulerStep aMinus bMinus aPlus bPlus xBar dx lam ∈ transformedStateSpace := by
  rcases hxBar.eq_or_lt with rfl | hxPos
  · rw [eulerStep_zero, mem_transformedStateSpace_iff, abs_zero]
    exact cfl_combination_plus_pos hPlus hlam
  · rw [eulerStep_of_pos hxPos, mem_transformedStateSpace_iff]
    rcases euler_interior_params_valid hxPos hdx (hcfl hxPos) hlam hMinus hPlus with ⟨ha, hη, hξ⟩
    exact (discriminant_and_explicit_root_bounds ha hη hξ).2

/-! ### 4. Staggered grid scheme, positive pressure preservation, and stationary states -/

/-- Staggered spatial grid coordinate `x_{n,j}`, equal to `(x_j + x_{j+1}) / 2` for odd `n` and
`x_j` for even `n`. -/
noncomputable def staggeredGridX (tStar xStar : ℝ) (N n j : ℕ) : ℝ :=
  if Odd n then (schemeSpaceNode tStar xStar N j + schemeSpaceNode tStar xStar N (j + 1)) / 2
  else schemeSpaceNode tStar xStar N j

lemma staggeredGridX_def :
    staggeredGridX = fun tStar xStar N n j ↦
      if Odd n then (schemeSpaceNode tStar xStar N j + schemeSpaceNode tStar xStar N (j + 1)) / 2
      else schemeSpaceNode tStar xStar N j := by rfl

@[simp]
lemma staggeredGridX_of_odd {n : ℕ} (hn : Odd n) (tStar xStar : ℝ) (N j : ℕ) :
    staggeredGridX tStar xStar N n j =
      (schemeSpaceNode tStar xStar N j + schemeSpaceNode tStar xStar N (j + 1)) / 2 := by
  simp [staggeredGridX, hn]

@[simp]
lemma staggeredGridX_of_even {n : ℕ} (hn : Even n) (tStar xStar : ℝ) (N j : ℕ) :
    staggeredGridX tStar xStar N n j = schemeSpaceNode tStar xStar N j := by
  simp [staggeredGridX, Nat.not_odd_iff_even.mpr hn]

lemma staggeredGridX_odd_eq_mul_dx {n : ℕ} (hn : Odd n) (tStar xStar : ℝ) (N j : ℕ) :
    staggeredGridX tStar xStar N n j = ((j : ℝ) - 1 / 2) * schemeDx tStar xStar N := by
  rw [staggeredGridX_of_odd hn, schemeSpaceNode_add_one, schemeSpaceNode_apply]; ring

/-- Every staggered grid point `(t_n, x_{n,j})` with `1 ≤ n ≤ 2N + 1` and
`1 ≤ j ≤ M + N - ⌊(n - 1) / 2⌋` belongs to the trapezoidal computational domain `𝒟`. -/
theorem staggeredGridPoint_mem_computationalDomain {tStar xStar : ℝ} {N n j : ℕ}
    (ht : 0 < tStar) (hx : 0 < xStar) (hN : tStar ≤ N * xStar)
    (hn : n ∈ Finset.Icc 1 (2 * N + 1))
    (hj : j ∈ Finset.Icc 1 (schemeM tStar xStar N + N - (n - 1) / 2)) :
    (schemeTimeStep tStar N n, staggeredGridX tStar xStar N n j) ∈
      computationalDomain tStar xStar (schemeLambda tStar xStar N) := by
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
  have hN1 : 1 ≤ N := one_le_gridN ht hN
  have hM1 : 1 ≤ schemeM tStar xStar N := one_le_schemeM ht hN
  have hdt : 0 < schemeDt tStar N := schemeDt_pos ht hN
  have hdx : 0 < schemeDx tStar xStar N := schemeDx_pos ht hx hN
  have hdx_rel := schemeDx_eq_two_mul_schemeLambda_mul_schemeDt ht hN
  have h2Ndt : 2 * (N : ℝ) * schemeDt tStar N = tStar := by
    rw [schemeDt_apply]; have hN_ne : (N : ℝ) ≠ 0 := by positivity
    field_simp [hN_ne]
  have hMdx : (schemeM tStar xStar N : ℝ) * schemeDx tStar xStar N = xStar := by
    rw [schemeDx_apply]; have hM_ne : (schemeM tStar xStar N : ℝ) ≠ 0 := by positivity
    field_simp [hM_ne]
  have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  have hn2_r : (n : ℝ) ≤ 2 * N + 1 := by exact_mod_cast hn2
  have hj1_r : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj1
  rw [mem_computationalDomain_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only; rw [schemeTimeStep_apply]; exact mul_nonneg (by linarith) hdt.le
  · dsimp only; rw [schemeTimeStep_apply]
    linarith [mul_le_mul_of_nonneg_right (by linarith : (n : ℝ) - 1 ≤ 2 * N) hdt.le]
  · dsimp only
    rcases Nat.even_or_odd n with heven | hodd
    · rw [staggeredGridX_of_even heven, schemeSpaceNode_apply]
      exact mul_nonneg (by linarith) hdx.le
    · rw [staggeredGridX_odd_eq_mul_dx hodd]; exact mul_nonneg (by linarith) hdx.le
  · dsimp only
    have hrhs : xStar + schemeLambda tStar xStar N * (tStar - schemeTimeStep tStar N n) =
        ((schemeM tStar xStar N : ℝ) + N - ((n : ℝ) - 1) / 2) * schemeDx tStar xStar N := by
      rw [schemeTimeStep_apply]
      calc xStar + schemeLambda tStar xStar N * (tStar - ((n : ℝ) - 1) * schemeDt tStar N)
          = (schemeM tStar xStar N : ℝ) * schemeDx tStar xStar N +
              schemeLambda tStar xStar N *
                (2 * (N : ℝ) * schemeDt tStar N - ((n : ℝ) - 1) * schemeDt tStar N) := by
              rw [hMdx, h2Ndt]
        _ = (schemeM tStar xStar N : ℝ) * schemeDx tStar xStar N +
              (N - ((n : ℝ) - 1) / 2) *
                (2 * schemeLambda tStar xStar N * schemeDt tStar N) := by ring
        _ = ((schemeM tStar xStar N : ℝ) + N - ((n : ℝ) - 1) / 2) *
              schemeDx tStar xStar N := by rw [← hdx_rel]; ring
    rw [hrhs]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk1 : 1 ≤ k := by omega
      have hsub : k - 1 ≤ schemeM tStar xStar N + N := by omega
      rw [show (k + k - 1) / 2 = k - 1 by omega] at hj2
      have hj_le : (j : ℝ) ≤ (schemeM tStar xStar N : ℝ) + N - ((k : ℝ) - 1) := by
        have hc : ((schemeM tStar xStar N + N - (k - 1) : ℕ) : ℝ) =
            (schemeM tStar xStar N : ℝ) + N - ((k : ℝ) - 1) := by
          rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_sub hk1, Nat.cast_one]
        rw [← hc]; exact_mod_cast hj2
      rw [staggeredGridX_of_even ⟨k, rfl⟩, schemeSpaceNode_apply]
      have hkc : ((k + k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
      rw [hkc]; exact mul_le_mul_of_nonneg_right (by linarith) hdx.le
    · have hsub : k ≤ schemeM tStar xStar N + N := by omega
      rw [show (2 * k + 1 - 1) / 2 = k by omega] at hj2
      have hj_le : (j : ℝ) ≤ (schemeM tStar xStar N : ℝ) + N - k := by
        have hc : ((schemeM tStar xStar N + N - k : ℕ) : ℝ) =
            (schemeM tStar xStar N : ℝ) + N - k := by rw [Nat.cast_sub hsub, Nat.cast_add]
        rw [← hc]; exact_mod_cast hj2
      rw [staggeredGridX_odd_eq_mul_dx ⟨k, rfl⟩]
      have hkc : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
      rw [hkc]; exact mul_le_mul_of_nonneg_right (by linarith) hdx.le

/-- Recursive staggered-grid numerical solution `(a_{n,j}, b_{n,j})` initialized by midpoint
sampling at `n = 1` and evolved via `eulerStep` with reflection at `x = 0` for odd `n` and
interior averaging for even `n`. -/
noncomputable def staggeredSchemeState (tStar xStar : ℝ) (N : ℕ) (a₀ b₀ : ℝ → ℝ) :
    ℕ → ℕ → ℝ × ℝ
  | 0 => Function.const ℕ (0, 0)
  | 1 => fun j ↦ (a₀ (staggeredGridX tStar xStar N 1 j), b₀ (staggeredGridX tStar xStar N 1 j))
  | n + 2 => fun j ↦
    let prev := staggeredSchemeState tStar xStar N a₀ b₀ (n + 1)
    let dx := schemeDx tStar xStar N
    let lam := schemeLambda tStar xStar N
    if Odd (n + 1) then
      if j = 1 then eulerStep (prev 1).1 (-(prev 1).2) (prev 1).1 (prev 1).2 0 dx lam
      else eulerStep (prev (j - 1)).1 (prev (j - 1)).2 (prev j).1 (prev j).2
        (schemeSpaceNode tStar xStar N j) dx lam
    else
      eulerStep (prev j).1 (prev j).2 (prev (j + 1)).1 (prev (j + 1)).2
        ((schemeSpaceNode tStar xStar N j + schemeSpaceNode tStar xStar N (j + 1)) / 2) dx lam

@[simp]
theorem staggeredSchemeState_one (tStar xStar : ℝ) (N : ℕ) (a₀ b₀ : ℝ → ℝ) (j : ℕ) :
    staggeredSchemeState tStar xStar N a₀ b₀ 1 j =
      (a₀ (staggeredGridX tStar xStar N 1 j), b₀ (staggeredGridX tStar xStar N 1 j)) := by rfl

/-- Boundary update at `j = 1` from an odd time index `n` (`x_{n+1,1} = 0`), implementing the
reflection `(a_-, b_-) = (a_{n,1}, -b_{n,1})` and `(a_+, b_+) = (a_{n,1}, b_{n,1})`. -/
theorem staggeredSchemeState_succ_odd_one (tStar xStar : ℝ) (N : ℕ) (a₀ b₀ : ℝ → ℝ) {n : ℕ}
    (hn : Odd n) :
    staggeredSchemeState tStar xStar N a₀ b₀ (n + 1) 1 =
      eulerStep (staggeredSchemeState tStar xStar N a₀ b₀ n 1).1
        (-(staggeredSchemeState tStar xStar N a₀ b₀ n 1).2)
        (staggeredSchemeState tStar xStar N a₀ b₀ n 1).1
        (staggeredSchemeState tStar xStar N a₀ b₀ n 1).2
        0 (schemeDx tStar xStar N) (schemeLambda tStar xStar N) := by
  rcases hn with ⟨k, rfl⟩
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  change (if Odd (2 * k + 1) then _ else _) = _; simp [hodd]

/-- Interior update for `j ≥ 2` from an odd time index `n` at `x̄ = x_{n+1,j} = x_j`. -/
theorem staggeredSchemeState_succ_odd_of_two_le (tStar xStar : ℝ) (N : ℕ) (a₀ b₀ : ℝ → ℝ)
    {n j : ℕ} (hn : Odd n) (hj : 2 ≤ j) :
    staggeredSchemeState tStar xStar N a₀ b₀ (n + 1) j =
      eulerStep (staggeredSchemeState tStar xStar N a₀ b₀ n (j - 1)).1
        (staggeredSchemeState tStar xStar N a₀ b₀ n (j - 1)).2
        (staggeredSchemeState tStar xStar N a₀ b₀ n j).1
        (staggeredSchemeState tStar xStar N a₀ b₀ n j).2
        (schemeSpaceNode tStar xStar N j)
        (schemeDx tStar xStar N) (schemeLambda tStar xStar N) := by
  rcases hn with ⟨k, rfl⟩
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hj1 : j ≠ 1 := by omega
  change (if Odd (2 * k + 1) then _ else _) = _; simp [hodd, hj1]

/-- Staggered update from an even time index `n ≥ 1` at `x̄ = x_{n+1,j} = (x_j + x_{j+1}) / 2`. -/
theorem staggeredSchemeState_succ_even (tStar xStar : ℝ) (N : ℕ) (a₀ b₀ : ℝ → ℝ) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : Even n) (j : ℕ) :
    staggeredSchemeState tStar xStar N a₀ b₀ (n + 1) j =
      eulerStep (staggeredSchemeState tStar xStar N a₀ b₀ n j).1
        (staggeredSchemeState tStar xStar N a₀ b₀ n j).2
        (staggeredSchemeState tStar xStar N a₀ b₀ n (j + 1)).1
        (staggeredSchemeState tStar xStar N a₀ b₀ n (j + 1)).2
        ((schemeSpaceNode tStar xStar N j + schemeSpaceNode tStar xStar N (j + 1)) / 2)
        (schemeDx tStar xStar N) (schemeLambda tStar xStar N) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  have hnot : ¬ Odd (m + 1) := Nat.not_odd_iff_even.mpr hn
  change (if Odd (m + 1) then _ else _) = _; simp [hnot]

/-- Unconditional positive-pressure preservation of the staggered contour-integration scheme:
for any `t_* > 0`, `x_* > 0`, `t_* ≤ N x_*`, and initial primitive functions `(p_0, u_0)` with
`p_0(x) > 0` for all `x > 0`, every staggered grid state `(a_{n,j}, b_{n,j})` lies in
`transformedStateSpace` (`|b_{n,j}| < a_{n,j}`) and has strictly positive recovered pressure
`invStatePressure a_{n,j} b_{n,j} > 0`. -/
theorem staggeredScheme_preserves_pos_pressure {tStar xStar : ℝ} {N : ℕ}
    (ht : 0 < tStar) (hx : 0 < xStar) (hN : tStar ≤ N * xStar)
    (p₀ u₀ : ℝ → ℝ) (hp₀ : ∀ x > 0, 0 < p₀ x)
    {n j : ℕ} (hn : n ∈ Finset.Icc 1 (2 * N + 1))
    (hj : j ∈ Finset.Icc 1 (schemeM tStar xStar N + N - (n - 1) / 2)) :
    let a₀ := fun x ↦ (stateTransform (p₀ x) (u₀ x)).1
    let b₀ := fun x ↦ (stateTransform (p₀ x) (u₀ x)).2
    staggeredSchemeState tStar xStar N a₀ b₀ n j ∈ transformedStateSpace ∧
      0 < invStatePressure (staggeredSchemeState tStar xStar N a₀ b₀ n j).1
        (staggeredSchemeState tStar xStar N a₀ b₀ n j).2 := by
  intro a₀ b₀
  have hM1 : 1 ≤ schemeM tStar xStar N := one_le_schemeM ht hN
  have hdx : 0 < schemeDx tStar xStar N := schemeDx_pos ht hx hN
  have hlam : 1 ≤ schemeLambda tStar xStar N := one_le_schemeLambda ht hx hN
  suffices hmem : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * N + 1 →
      ∀ i : ℕ, 1 ≤ i → i ≤ schemeM tStar xStar N + N - (m - 1) / 2 →
        |(staggeredSchemeState tStar xStar N a₀ b₀ m i).2| <
          (staggeredSchemeState tStar xStar N a₀ b₀ m i).1 by
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    have hm := hmem n hn1 hn2 j hj1 hj2
    exact ⟨mem_transformedStateSpace_iff.mpr hm, invStatePressure_pos hm⟩
  intro m
  induction m with
  | zero => intro hm1; omega
  | succ m ih =>
    rcases m with _ | m
    · intro _ _ i hi1 _
      rw [staggeredSchemeState_one]
      have hx1_pos : 0 < staggeredGridX tStar xStar N 1 i := by
        rw [staggeredGridX_odd_eq_mul_dx odd_one]
        exact mul_pos (by linarith [Nat.one_le_cast (α := ℝ).mpr hi1]) hdx
      exact mem_transformedStateSpace_iff.mp
        (stateTransform_mem_transformedStateSpace (hp₀ _ hx1_pos))
    · intro _ hm2 i hi1 hi2
      rcases Nat.even_or_odd (m + 1) with heven | hodd
      · rw [staggeredSchemeState_succ_even tStar xStar N a₀ b₀ (by omega) heven i]
        rcases heven with ⟨k, hk⟩
        have hMinus := ih (by omega) (by omega) i hi1 (by omega)
        have hPlus := ih (by omega) (by omega) (i + 1) (by omega) (by omega)
        have hxBar_eq :
            (schemeSpaceNode tStar xStar N i + schemeSpaceNode tStar xStar N (i + 1)) / 2 =
              ((i : ℝ) - 1 / 2) * schemeDx tStar xStar N := by
          rw [schemeSpaceNode_add_one, schemeSpaceNode_apply]; ring
        have hi_r : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr hi1
        have hxBar_nn : 0 ≤
            (schemeSpaceNode tStar xStar N i + schemeSpaceNode tStar xStar N (i + 1)) / 2 := by
          rw [hxBar_eq]; exact mul_nonneg (by linarith) hdx.le
        refine mem_transformedStateSpace_iff.mp
          (eulerStep_mem_transformedStateSpace hxBar_nn hdx hlam hMinus hPlus fun _ ↦ ?_)
        rw [hxBar_eq]
        have : 1 ≤ 2 * ((i : ℝ) - 1 / 2) := by linarith
        linarith [le_mul_of_one_le_left hdx.le this]
      · rcases hodd with ⟨k, hk⟩
        by_cases hi_eq : i = 1
        · subst hi_eq
          rw [staggeredSchemeState_succ_odd_one tStar xStar N a₀ b₀ ⟨k, hk⟩]
          have h1 := ih (by omega) (by omega) 1 (le_refl 1) (by omega)
          have h1_neg : |-(staggeredSchemeState tStar xStar N a₀ b₀ (m + 1) 1).2| <
              (staggeredSchemeState tStar xStar N a₀ b₀ (m + 1) 1).1 := by rwa [abs_neg]
          exact mem_transformedStateSpace_iff.mp
            (eulerStep_mem_transformedStateSpace (le_refl 0) hdx hlam h1_neg h1
              fun h0 ↦ False.elim (lt_irrefl 0 h0))
        · have hi2_ge : 2 ≤ i := by omega
          rw [staggeredSchemeState_succ_odd_of_two_le tStar xStar N a₀ b₀ ⟨k, hk⟩ hi2_ge]
          have hMinus := ih (by omega) (by omega) (i - 1) (by omega) (by omega)
          have hPlus := ih (by omega) (by omega) i hi1 (by omega)
          have hi_r : (2 : ℝ) ≤ i := by exact_mod_cast hi2_ge
          have hxBar_nn : 0 ≤ schemeSpaceNode tStar xStar N i := by
            rw [schemeSpaceNode_apply]; exact mul_nonneg (by linarith) hdx.le
          refine mem_transformedStateSpace_iff.mp
            (eulerStep_mem_transformedStateSpace hxBar_nn hdx hlam hMinus hPlus fun _ ↦ ?_)
          rw [schemeSpaceNode_apply]
          have : 1 ≤ 2 * ((i : ℝ) - 1) := by linarith
          linarith [le_mul_of_one_le_left hdx.le this]

/-- Exact single-step stationary-state preservation: for constant non-negative pressure `p_0 ≥ 0`
and zero velocity (`(a, b) = (3 p_0, 0)`), `eulerStep` returns `(3 p_0, 0)` identically at every
radial position `x̄` whenever `λ ≠ 0`. -/
theorem eulerStep_stationary {p₀ : ℝ} (hp₀ : 0 ≤ p₀) (xBar dx : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    eulerStep (3 * p₀) 0 (3 * p₀) 0 xBar dx lam = (3 * p₀, 0) := by
  by_cases hx : 0 < xBar
  · rw [eulerStep_of_pos hx]
    have ha' : eulerAPrime (3 * p₀) 0 (3 * p₀) 0 xBar dx lam = 3 * p₀ := by
      rw [eulerAPrime_apply]; ring
    have hξ : eulerXi (3 * p₀) 0 (3 * p₀) 0 xBar dx lam = -6 * p₀ * eulerEta xBar dx lam := by
      rw [eulerXi_apply, ha', auxFlux_three_mul_zero hp₀, eulerEta_apply]
      field_simp [hlam]; ring
    ext
    · exact ha'
    · dsimp only; rw [eulerBPrime_apply]; dsimp only; rw [ha', hξ]
      have hdisc : 4 * (3 * p₀) ^ 2 * (1 + 3 * eulerEta xBar dx lam ^ 2) -
          3 * (-6 * p₀ * eulerEta xBar dx lam) ^ 2 = (6 * p₀) ^ 2 := by ring
      rw [hdisc, Real.sqrt_sq (by positivity)]
      rw [show -6 * p₀ * eulerEta xBar dx lam + eulerEta xBar dx lam * (6 * p₀) = 0 by ring,
        zero_div]
  · simp [eulerStep, hx]

/-- Exact multi-step stationary-state reconstruction: for constant initial pressure `p_0 > 0` and
zero initial velocity `u_0 = 0` (`v_0 = 0`), the staggered scheme reconstructs `(3 p_0, 0)` and
recovers the exact primitive stationary state `(p_0, 0)` at every valid grid point `(n, j)`. -/
theorem staggeredSchemeState_stationary {tStar xStar p₀ : ℝ} {N : ℕ}
    (ht : 0 < tStar) (hx : 0 < xStar) (hN : tStar ≤ N * xStar) (hp₀ : 0 < p₀)
    {n j : ℕ} (hn : n ∈ Finset.Icc 1 (2 * N + 1))
    (hj : j ∈ Finset.Icc 1 (schemeM tStar xStar N + N - (n - 1) / 2)) :
    let a₀ : ℝ → ℝ := Function.const ℝ (stateTransform p₀ 0).1
    let b₀ : ℝ → ℝ := Function.const ℝ (stateTransform p₀ 0).2
    staggeredSchemeState tStar xStar N a₀ b₀ n j = (3 * p₀, 0) ∧
      invStateTransform (staggeredSchemeState tStar xStar N a₀ b₀ n j).1
        (staggeredSchemeState tStar xStar N a₀ b₀ n j).2 = (p₀, 0) := by
  intro a₀ b₀
  have hlam : schemeLambda tStar xStar N ≠ 0 := by linarith [one_le_schemeLambda ht hx hN]
  have hst : ∀ m : ℕ, 1 ≤ m → ∀ i : ℕ, 1 ≤ i →
      staggeredSchemeState tStar xStar N a₀ b₀ m i = (3 * p₀, 0) := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      rcases m with _ | m
      · intro _ i _; simp [a₀, b₀, stateTransform_zero_right]
      · intro _ i hi1
        rcases Nat.even_or_odd (m + 1) with heven | hodd
        · rw [staggeredSchemeState_succ_even tStar xStar N a₀ b₀ (by omega) heven i,
            ih (by omega) i hi1, ih (by omega) (i + 1) (by omega)]
          exact eulerStep_stationary hp₀.le _ _ hlam
        · by_cases hi : i = 1
          · subst hi
            rw [staggeredSchemeState_succ_odd_one tStar xStar N a₀ b₀ hodd,
              ih (by omega) 1 (le_refl 1), neg_zero]
            exact eulerStep_stationary hp₀.le 0 (schemeDx tStar xStar N) hlam
          · have hi2 : 2 ≤ i := by omega
            rw [staggeredSchemeState_succ_odd_of_two_le tStar xStar N a₀ b₀ hodd hi2,
              ih (by omega) (i - 1) (by omega), ih (by omega) i hi1]
            exact eulerStep_stationary hp₀.le _ _ hlam
  have heq := hst n (Finset.mem_Icc.mp hn).1 j (Finset.mem_Icc.mp hj).1
  refine ⟨heq, ?_⟩
  rw [heq]
  simpa [stateTransform_zero_right] using invStateTransform_stateTransform (u := 0) hp₀

/-! ### 5. Positive-pressure preservation on the five radial benchmark configurations -/

/-- Helper applying `staggeredScheme_preserves_pos_pressure` to any bundled primitive profile
`init : ℝ → ℝ × ℝ` taking values in `eulerStateSpace` for positive radii. -/
theorem staggeredScheme_preserves_pos_pressure_of_profile {tStar xStar : ℝ} {N : ℕ}
    (ht : 0 < tStar) (hx : 0 < xStar) (hN : tStar ≤ N * xStar)
    (init : ℝ → ℝ × ℝ) (hinit : ∀ x > 0, init x ∈ eulerStateSpace)
    {n j : ℕ} (hn : n ∈ Finset.Icc 1 (2 * N + 1))
    (hj : j ∈ Finset.Icc 1 (schemeM tStar xStar N + N - (n - 1) / 2)) :
    let a₀ := fun x ↦ (stateTransform (init x).1 (init x).2).1
    let b₀ := fun x ↦ (stateTransform (init x).1 (init x).2).2
    staggeredSchemeState tStar xStar N a₀ b₀ n j ∈ transformedStateSpace ∧
      0 < invStatePressure (staggeredSchemeState tStar xStar N a₀ b₀ n j).1
        (staggeredSchemeState tStar xStar N a₀ b₀ n j).2 :=
  staggeredScheme_preserves_pos_pressure ht hx hN (fun x ↦ (init x).1) (fun x ↦ (init x).2)
    (fun x hx_pos ↦ mem_eulerStateSpace_iff.mp (hinit x hx_pos)) hn hj

private lemma mem_transformedStateSpace_of_all_radii {tStar xStar : ℝ} {N n j : ℕ}
    (ht : 0 < tStar) (hx : 0 < xStar) (hN : tStar ≤ N * xStar)
    (init : ℝ → ℝ × ℝ) (hinit : ∀ x, init x ∈ eulerStateSpace)
    (hn : n ∈ Finset.Icc 1 (2 * N + 1))
    (hj : j ∈ Finset.Icc 1 (schemeM tStar xStar N + N - (n - 1) / 2)) :
    staggeredSchemeState tStar xStar N
      (fun x ↦ (stateTransform (init x).1 (init x).2).1)
      (fun x ↦ (stateTransform (init x).1 (init x).2).2) n j ∈ transformedStateSpace :=
  (staggeredScheme_preserves_pos_pressure_of_profile ht hx hN init
    (fun x ↦ Function.const (0 < x) (hinit x)) hn hj).1

/-- Positive-pressure preservation of `staggeredSchemeState` on Benchmark 1..5 initial data. -/
theorem staggeredScheme_benchmarks_preserve_pos_pressure {tStar xStar : ℝ} {N : ℕ}
    (ht : 0 < tStar) (hx : 0 < xStar) (hN : tStar ≤ N * xStar)
    {n j : ℕ} (hn : n ∈ Finset.Icc 1 (2 * N + 1))
    (hj : j ∈ Finset.Icc 1 (schemeM tStar xStar N + N - (n - 1) / 2)) :
    (staggeredSchemeState tStar xStar N
        (fun x ↦ (stateTransform (benchmark1Initial x).1 (benchmark1Initial x).2).1)
        (fun x ↦ (stateTransform (benchmark1Initial x).1 (benchmark1Initial x).2).2) n j ∈
      transformedStateSpace) ∧
    (staggeredSchemeState tStar xStar N
        (fun x ↦ (stateTransform (benchmark2Initial x).1 (benchmark2Initial x).2).1)
        (fun x ↦ (stateTransform (benchmark2Initial x).1 (benchmark2Initial x).2).2) n j ∈
      transformedStateSpace) ∧
    (staggeredSchemeState tStar xStar N
        (fun x ↦ (stateTransform (benchmark3Initial x).1 (benchmark3Initial x).2).1)
        (fun x ↦ (stateTransform (benchmark3Initial x).1 (benchmark3Initial x).2).2) n j ∈
      transformedStateSpace) ∧
    (staggeredSchemeState tStar xStar N
        (fun x ↦ (stateTransform (benchmark4Initial x).1 (benchmark4Initial x).2).1)
        (fun x ↦ (stateTransform (benchmark4Initial x).1 (benchmark4Initial x).2).2) n j ∈
      transformedStateSpace) ∧
    (staggeredSchemeState tStar xStar N
        (fun x ↦ (stateTransform (benchmark5Initial x).1 (benchmark5Initial x).2).1)
        (fun x ↦ (stateTransform (benchmark5Initial x).1 (benchmark5Initial x).2).2) n j ∈
      transformedStateSpace) :=
  ⟨mem_transformedStateSpace_of_all_radii ht hx hN benchmark1Initial
      benchmark1Initial_mem_eulerStateSpace hn hj,
   mem_transformedStateSpace_of_all_radii ht hx hN benchmark2Initial
      benchmark2Initial_mem_eulerStateSpace hn hj,
   mem_transformedStateSpace_of_all_radii ht hx hN benchmark3Initial
      benchmark3Initial_mem_eulerStateSpace hn hj,
   mem_transformedStateSpace_of_all_radii ht hx hN benchmark4Initial
      benchmark4Initial_mem_eulerStateSpace hn hj,
   mem_transformedStateSpace_of_all_radii ht hx hN benchmark5Initial
      benchmark5Initial_mem_eulerStateSpace hn hj⟩

end Papers.arxiv_2402_12857
