module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Davide Tebaldi and Roberto Zanasi, "Residues in Partial Fraction Decomposition Applied to Pole
Sensitivity Analysis and Root Locus Construction", arXiv:2410.16518 (v1),
https://arxiv.org/abs/2410.16518 (DOI: 10.1109/LCSYS.2024.3511995). Original paper copyright
(c) 2024 Davide Tebaldi and Roberto Zanasi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Transfer Functions, Residues, and Partial Fraction Decomposition

This module formalizes the foundational control-theoretic and complex-analytic objects for
linearly controlled rational feedback systems:

1. `PoleSensitivity.FeedbackPlant`: an open-loop rational transfer plant `G(s) = N(s) / D(s)`
   with closed-loop characteristic polynomial `Δ(s, K) = D(s) + K * N(s)` and closed-loop
   transfer function `G₀(s) = N(s) / Δ(s, K)`.
2. `PoleSensitivity.HasPoleSensitivity`: the pole velocity `dp / dK` of a root branch `p(K)`
   of a parameterized family of characteristic polynomials `Δ(s, K)` at a parameter value `K₀`.
3. `PoleSensitivity.coverUpResidue` and `PoleSensitivity.simplePoleResidue`: the algebraic
   cover-up residue `N(p_j) / ∏_{h ≠ j} (p_j - p_h)` and derivative residue `N(p_j) / D'(p_j)`,
   together with their exact relation `simplePoleResidue_eq_coverUpResidue_div` when `D` has
   leading factor `a`.
4. `PoleSensitivity.partial_fraction_poly_identity` and `PoleSensitivity.partial_fraction_simple`:
   exact polynomial and rational partial fraction decompositions for proper rational functions
   with distinct poles.
5. `PoleSensitivity.cauchy_circleIntegral_simplePole`: Cauchy contour integral bridge showing
   that `∮ z in C(p_j, R), N(z) / D(z)` equals `2 * π * I * simplePoleResidue N D (p_j)` on
   any isolating circle around a simple pole `p_j`.

## Main declarations

- `PoleSensitivity.FeedbackPlant`, `PoleSensitivity.FeedbackPlant.charPoly`,
  `PoleSensitivity.FeedbackPlant.openLoopTF`, `PoleSensitivity.FeedbackPlant.closedLoopTF`.
- `PoleSensitivity.HasPoleSensitivity`, `PoleSensitivity.HasPoleSensitivity.unique`.
- `PoleSensitivity.coverUpResidue`, `PoleSensitivity.simplePoleResidue`,
  `PoleSensitivity.simplePoleResidue_eq_coverUpResidue_of_monic`,
  `PoleSensitivity.simplePoleResidue_eq_coverUpResidue_div`.
- `PoleSensitivity.partial_fraction_poly_identity`, `PoleSensitivity.partial_fraction_simple`,
  `PoleSensitivity.cauchy_circleIntegral_simplePole`.
-/

@[expose] public section

open scoped BigOperators Filter Topology
open Polynomial Complex

namespace Papers.arxiv_2410_16518.PoleSensitivity

/-! ### 1. Linearly Controlled Feedback Plants and Pole Sensitivity -/

/-- A single-input single-output linear time-invariant open-loop plant represented by its
numerator polynomial `openNum` and denominator polynomial `openDen` over `ℂ`. -/
@[ext]
structure FeedbackPlant where
  /-- Open-loop numerator polynomial `N(s)`. -/
  openNum : ℂ[X]
  /-- Open-loop denominator polynomial `D(s)`. -/
  openDen : ℂ[X]

namespace FeedbackPlant

/-- The closed-loop characteristic polynomial `Δ(s, K) = D(s) + K * N(s)` of a feedback plant
under proportional gain `K : ℂ`. -/
noncomputable def charPoly (sys : FeedbackPlant) (K : ℂ) : ℂ[X] :=
  sys.openDen + C K * sys.openNum

@[simp]
theorem charPoly_def (sys : FeedbackPlant) (K : ℂ) :
    sys.charPoly K = sys.openDen + C K * sys.openNum :=
  rfl

/-- Evaluation of the closed-loop characteristic polynomial `Δ(s, K) = D(s) + K * N(s)`. -/
theorem charPoly_eval (sys : FeedbackPlant) (K s : ℂ) :
    (sys.charPoly K).eval s = sys.openDen.eval s + K * sys.openNum.eval s := by
  simp [charPoly]

/-- At zero gain `K = 0`, the closed-loop characteristic polynomial reduces to `openDen`. -/
theorem charPoly_zero (sys : FeedbackPlant) :
    sys.charPoly 0 = sys.openDen := by
  simp [charPoly]

/-- Shifting the proportional gain by `δK` adds `δK * N(s)` to the closed-loop characteristic
polynomial. -/
theorem charPoly_add (sys : FeedbackPlant) (K δK : ℂ) :
    sys.charPoly (K + δK) = sys.charPoly K + C δK * sys.openNum := by
  simp only [charPoly, map_add, add_mul]
  ring

/-- Difference form of the closed-loop characteristic polynomial relative to reference gain `K₀`. -/
theorem charPoly_sub (sys : FeedbackPlant) (K K₀ : ℂ) :
    sys.charPoly K = sys.charPoly K₀ + C (K - K₀) * sys.openNum := by
  have h := sys.charPoly_add K₀ (K - K₀)
  rwa [add_sub_cancel] at h

/-- The open-loop transfer function `G(s) = N(s) / D(s)`. -/
noncomputable def openLoopTF (sys : FeedbackPlant) (s : ℂ) : ℂ :=
  sys.openNum.eval s / sys.openDen.eval s

@[simp]
theorem openLoopTF_def (sys : FeedbackPlant) (s : ℂ) :
    sys.openLoopTF s = sys.openNum.eval s / sys.openDen.eval s :=
  rfl

/-- The closed-loop transfer function `G₀(s) = N(s) / Δ(s, K)` under proportional gain `K`. -/
noncomputable def closedLoopTF (sys : FeedbackPlant) (K s : ℂ) : ℂ :=
  sys.openNum.eval s / (sys.charPoly K).eval s

@[simp]
theorem closedLoopTF_def (sys : FeedbackPlant) (K s : ℂ) :
    sys.closedLoopTF K s = sys.openNum.eval s / (sys.charPoly K).eval s :=
  rfl

/-- At zero gain `K = 0`, the closed-loop transfer function reduces to `openLoopTF`. -/
theorem closedLoopTF_zero (sys : FeedbackPlant) (s : ℂ) :
    sys.closedLoopTF 0 s = sys.openLoopTF s := by
  simp [closedLoopTF, openLoopTF]

end FeedbackPlant

/-- A parameterized polynomial family `Δ : ℂ → ℂ[X]` has pole sensitivity (velocity) `v : ℂ`
along the root branch `p : ℂ → ℂ` at parameter value `K₀ : ℂ` when `p(K)` is a root of `Δ(K)`
for all `K` in a neighborhood of `K₀` and `p` is complex-differentiable at `K₀` with derivative
`v`. -/
structure HasPoleSensitivity (Δ : ℂ → ℂ[X]) (K₀ : ℂ) (p : ℂ → ℂ) (v : ℂ) : Prop where
  /-- `p(K)` solves the characteristic equation `Δ(K)(p(K)) = 0` near `K₀`. -/
  eventually_root : ∀ᶠ K in 𝓝 K₀, (Δ K).eval (p K) = 0
  /-- The complex derivative `dp / dK` at `K₀` equals `v`. -/
  hasDerivAt : HasDerivAt p v K₀

theorem hasPoleSensitivity_iff (Δ : ℂ → ℂ[X]) (K₀ : ℂ) (p : ℂ → ℂ) (v : ℂ) :
    HasPoleSensitivity Δ K₀ p v ↔
      (∀ᶠ K in 𝓝 K₀, (Δ K).eval (p K) = 0) ∧ HasDerivAt p v K₀ :=
  ⟨fun h ↦ ⟨h.eventually_root, h.hasDerivAt⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- At the base parameter value `K₀`, a pole sensitivity branch evaluates to a root of `Δ(K₀)`. -/
theorem HasPoleSensitivity.eval_eq_zero {Δ : ℂ → ℂ[X]} {K₀ : ℂ} {p : ℂ → ℂ} {v : ℂ}
    (h : HasPoleSensitivity Δ K₀ p v) : (Δ K₀).eval (p K₀) = 0 :=
  h.eventually_root.self_of_nhds

/-- The pole velocity along a given root branch `p` at `K₀` is unique. -/
theorem HasPoleSensitivity.unique {Δ : ℂ → ℂ[X]} {K₀ : ℂ} {p : ℂ → ℂ} {v₁ v₂ : ℂ}
    (h₁ : HasPoleSensitivity Δ K₀ p v₁) (h₂ : HasPoleSensitivity Δ K₀ p v₂) : v₁ = v₂ :=
  h₁.hasDerivAt.unique h₂.hasDerivAt

/-! ### 2. Cover-Up and Derivative Residues -/

/-- The algebraic cover-up residue `N(p_j) / ∏_{h ≠ j} (p_j - p_h)` at pole `p_j` for a monic
factored denominator with distinct roots `p : Fin n → ℂ`. -/
noncomputable def coverUpResidue (N : ℂ[X]) {n : ℕ} (p : Fin n → ℂ) (j : Fin n) : ℂ :=
  N.eval (p j) / ∏ h ∈ Finset.univ.erase j, (p j - p h)

@[simp]
theorem coverUpResidue_def (N : ℂ[X]) {n : ℕ} (p : Fin n → ℂ) (j : Fin n) :
    coverUpResidue N p j = N.eval (p j) / ∏ h ∈ Finset.univ.erase j, (p j - p h) :=
  rfl

/-- The simple-pole residue `N(z) / D'(z)` of a rational function `N(s) / D(s)` at `z : ℂ`. -/
noncomputable def simplePoleResidue (N D : ℂ[X]) (z : ℂ) : ℂ :=
  N.eval z / D.derivative.eval z

@[simp]
theorem simplePoleResidue_def (N D : ℂ[X]) (z : ℂ) :
    simplePoleResidue N D z = N.eval z / D.derivative.eval z :=
  rfl

private theorem eval_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (z : ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z :=
  map_sum (evalRingHom z) f s

private theorem eval_finset_prod' {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (z : ℂ) :
    (∏ i ∈ s, f i).eval z = ∏ i ∈ s, (f i).eval z :=
  map_prod (evalRingHom z) f s

private theorem eval_prod_X_sub {n : ℕ} (s : Finset (Fin n)) (p : Fin n → ℂ) (z : ℂ) :
    (∏ h ∈ s, (X - C (p h))).eval z = ∏ h ∈ s, (z - p h) := by
  rw [eval_finset_prod']
  simp

/-- Derivative of a monic linear-factored polynomial `∏ h, (X - C (p h))` evaluated at `p j`. -/
theorem derivative_prod_X_sub_eval {n : ℕ} (p : Fin n → ℂ) (j : Fin n) :
    (∏ h : Fin n, (X - C (p h))).derivative.eval (p j) =
      ∏ h ∈ Finset.univ.erase j, (p j - p h) := by
  classical
  rw [derivative_prod_finset, eval_finset_sum']
  rw [Finset.sum_eq_single j]
  · simp [eval_prod_X_sub]
  · intro h _ hne
    rw [eval_mul, eval_prod_X_sub]
    exact mul_eq_zero_of_left
      (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩) (sub_self _)) _
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ j))

private theorem derivative_C_mul_prod_X_sub_eval (a : ℂ) {n : ℕ} (p : Fin n → ℂ) (j : Fin n) :
    (C a * ∏ h : Fin n, (X - C (p h))).derivative.eval (p j) =
      a * ∏ h ∈ Finset.univ.erase j, (p j - p h) := by
  rw [derivative_C_mul, eval_mul, eval_C, derivative_prod_X_sub_eval]

/-- Relation between the derivative residue and the monic cover-up residue when the denominator
has leading scalar factor `a`. -/
theorem simplePoleResidue_eq_coverUpResidue_div (N : ℂ[X]) (a : ℂ) {n : ℕ} (p : Fin n → ℂ)
    (j : Fin n) :
    simplePoleResidue N (C a * ∏ h : Fin n, (X - C (p h))) (p j) =
      coverUpResidue N p j / a := by
  rw [simplePoleResidue_def, derivative_C_mul_prod_X_sub_eval, coverUpResidue_def]
  ring

/-- Equality of `simplePoleResidue` and `coverUpResidue` for a monic denominator factored into
distinct linear factors. -/
theorem simplePoleResidue_eq_coverUpResidue_of_monic (N : ℂ[X]) {n : ℕ} (p : Fin n → ℂ)
    (j : Fin n) :
    simplePoleResidue N (∏ h : Fin n, (X - C (p h))) (p j) = coverUpResidue N p j := by
  have h := simplePoleResidue_eq_coverUpResidue_div N 1 p j
  simpa using h

/-! ### 3. Partial Fraction Decomposition and Cauchy Contour Integral -/

private theorem prod_erase_eq_zero_of_ne {n : ℕ} (p : Fin n → ℂ) {j k : Fin n} (hjk : j ≠ k) :
    (∏ h ∈ Finset.univ.erase k, (p j - p h)) = 0 :=
  Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩) (sub_self (p j))

/-- For an injective pole tuple `p : Fin n → ℂ`, the cover-up denominator `∏_{h ≠ j} (p j - p h)`
is nonzero. -/
theorem prod_erase_ne_zero {n : ℕ} {p : Fin n → ℂ} (hp : Function.Injective p) (j : Fin n) :
    (∏ h ∈ Finset.univ.erase j, (p j - p h)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun h hh ↦ ?_
  exact sub_ne_zero.mpr (hp.ne (Finset.ne_of_mem_erase hh).symm)

/-- Polynomial partial fraction identity: if `p : Fin n → ℂ` is injective and `deg N < n`,
then `N(s) = ∑ j, coverUpResidue N p j * ∏ h ≠ j, (s - p h)`. -/
theorem partial_fraction_poly_identity (N : ℂ[X]) {n : ℕ} {p : Fin n → ℂ}
    (hp : Function.Injective p) (hdeg : N.degree < n) :
    N = ∑ j : Fin n, C (coverUpResidue N p j) * ∏ h ∈ Finset.univ.erase j, (X - C (p h)) := by
  classical
  cases n with
  | zero =>
    have hN0 : N = 0 := by
      by_contra hne
      have hle : (0 : WithBot ℕ) ≤ N.degree := zero_le_degree_iff.mpr hne
      exact absurd (hle.trans_lt hdeg) (by decide)
    simp [hN0]
  | succ m =>
    let P : ℂ[X] :=
      ∑ j : Fin (m + 1), C (coverUpResidue N p j) * ∏ h ∈ Finset.univ.erase j, (X - C (p h))
    have hPdeg : P.degree < ((m + 1 : ℕ) : WithBot ℕ) := by
      refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 ?_)
      intro j _
      refine (degree_mul_le _ _).trans_lt ?_
      have h1 : (C (coverUpResidue N p j)).degree ≤ 0 := degree_C_le
      have h2 : (∏ h ∈ Finset.univ.erase j, (X - C (p h))).degree ≤ (m : WithBot ℕ) := by
        refine (degree_prod_le _ _).trans ?_
        have hsum : (∑ h ∈ Finset.univ.erase j, (X - C (p h)).degree) = (m : WithBot ℕ) := by
          have hterm : ∀ h ∈ Finset.univ.erase j, (X - C (p h)).degree = 1 :=
            fun h _ ↦ degree_X_sub_C (p h)
          rw [Finset.sum_congr rfl hterm, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
            Nat.add_sub_cancel]
          simp
        exact hsum.le
      have hadd := add_le_add h1 h2
      rw [zero_add] at hadd
      exact hadd.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))
    have hdiffDeg : (N - P).natDegree < m + 1 := by
      by_cases h0 : N - P = 0
      · simp [h0]
      · have hlt : (N - P).degree < ((m + 1 : ℕ) : WithBot ℕ) :=
          (degree_sub_le N P).trans_lt (max_lt hdeg hPdeg)
        rw [degree_eq_natDegree h0] at hlt
        exact WithBot.coe_lt_coe.mp hlt
    have heval : ∀ j : Fin (m + 1), (N - P).eval (p j) = 0 := by
      intro j
      rw [eval_sub, sub_eq_zero]
      simp only [P, eval_finset_sum']
      rw [Finset.sum_eq_single j]
      · rw [eval_mul, eval_C, eval_prod_X_sub, coverUpResidue_def]
        exact (div_mul_cancel₀ _ (prod_erase_ne_zero hp j)).symm
      · intro k _ hkj
        rw [eval_mul, eval_prod_X_sub, prod_erase_eq_zero_of_ne p hkj.symm, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ j))
    have hzero : N - P = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (N - P) (Finset.univ.image p) ?_ ?_
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
        exact heval j
      · rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
        exact hdiffDeg
    exact sub_eq_zero.mp hzero

/-- Rational partial fraction decomposition for simple poles: if `D(s) = a * ∏ h, (s - p h)` with
`a ≠ 0`, `p : Fin n → ℂ` injective, and `deg N < n`, then for all `s` outside `{p_0, ..., p_{n-1}}`,
`N(s) / D(s) = ∑ j, simplePoleResidue N D (p j) / (s - p j)`. -/
theorem partial_fraction_simple (N : ℂ[X]) {a : ℂ} (ha : a ≠ 0) {n : ℕ} {p : Fin n → ℂ}
    (hp : Function.Injective p) (hdeg : N.degree < n) {s : ℂ} (hs : ∀ j : Fin n, s ≠ p j) :
    N.eval s / (C a * ∏ h : Fin n, (X - C (p h))).eval s =
      ∑ j : Fin n, simplePoleResidue N (C a * ∏ h : Fin n, (X - C (p h))) (p j) / (s - p j) := by
  have hpoly := congrArg (eval s) (partial_fraction_poly_identity N hp hdeg)
  rw [eval_finset_sum'] at hpoly
  simp_rw [eval_mul, eval_C, eval_prod_X_sub] at hpoly
  rw [eval_mul, eval_C, eval_prod_X_sub, hpoly, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [simplePoleResidue_eq_coverUpResidue_div]
  have hprod : (∏ h : Fin n, (s - p h)) = (s - p j) * ∏ h ∈ Finset.univ.erase j, (s - p h) :=
    (Finset.mul_prod_erase Finset.univ (fun h ↦ s - p h) (Finset.mem_univ j)).symm
  have hsj : s - p j ≠ 0 := sub_ne_zero.mpr (hs j)
  have herase : (∏ h ∈ Finset.univ.erase j, (s - p h)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun h _ ↦ sub_ne_zero.mpr (hs h)
  rw [hprod]
  field_simp

/-- Complex-analytic Cauchy contour integral representation of a simple-pole residue: if
`D(s) = a * ∏ h, (s - p h)` with `a ≠ 0` and `0 < R` is strictly smaller than the distance from
`p j` to every other pole `p h` (`h ≠ j`), then
`∮ z in C(p j, R), N(z) / D(z) = 2 * π * I * simplePoleResidue N D (p j)`. -/
theorem cauchy_circleIntegral_simplePole (N : ℂ[X]) {a : ℂ} (ha : a ≠ 0) {n : ℕ} (p : Fin n → ℂ)
    (j : Fin n) {R : ℝ} (hR : 0 < R) (hiso : ∀ h : Fin n, h ≠ j → R < ‖p j - p h‖) :
    (∮ z in C(p j, R), N.eval z / (C a * ∏ h : Fin n, (X - C (p h))).eval z) =
      2 * Real.pi * I * simplePoleResidue N (C a * ∏ h : Fin n, (X - C (p h))) (p j) := by
  let Q : ℂ[X] := C a * ∏ h ∈ Finset.univ.erase j, (X - C (p h))
  have hQne : ∀ z ∈ Metric.closedBall (p j) R, Q.eval z ≠ 0 := by
    intro z hz
    rw [eval_mul, eval_C, eval_prod_X_sub, mul_ne_zero_iff]
    refine ⟨ha, Finset.prod_ne_zero_iff.mpr fun h hh ↦ ?_⟩
    have hne : h ≠ j := Finset.ne_of_mem_erase hh
    have hlt : R < ‖p j - p h‖ := hiso h hne
    have hle : ‖z - p j‖ ≤ R := by simpa [Metric.mem_closedBall, Complex.dist_eq] using hz
    have hpos : 0 < ‖z - p h‖ := by
      have htri : ‖p j - p h‖ ≤ ‖z - p j‖ + ‖z - p h‖ := by
        calc
          ‖p j - p h‖ = ‖(z - p h) - (z - p j)‖ := by ring_nf
          _ ≤ ‖z - p h‖ + ‖z - p j‖ := norm_sub_le _ _
          _ = ‖z - p j‖ + ‖z - p h‖ := add_comm _ _
      linarith
    exact norm_pos_iff.mp hpos
  let f : ℂ → ℂ := fun z ↦ N.eval z / Q.eval z
  have hdiff : DifferentiableOn ℂ f (Metric.closedBall (p j) R) := by
    intro z hz
    exact (N.differentiableAt.div Q.differentiableAt (hQne z hz)).differentiableWithinAt
  have hcauchy := circleIntegral_div_sub_of_differentiable_on_off_countable
    Set.countable_empty (Metric.mem_ball_self hR) hdiff.continuousOn
    (fun z hz ↦ hdiff.differentiableAt (Metric.closedBall_mem_nhds_of_mem hz.1))
  have hcongr : (∮ z in C(p j, R), N.eval z / (C a * ∏ h : Fin n, (X - C (p h))).eval z) =
      ∮ z in C(p j, R), f z / (z - p j) := by
    refine circleIntegral.integral_congr hR.le fun z _ ↦ ?_
    simp only [f, Q]
    rw [eval_mul, eval_C, eval_prod_X_sub, eval_mul, eval_C, eval_prod_X_sub]
    have hprod : (∏ h : Fin n, (z - p h)) = (z - p j) * ∏ h ∈ Finset.univ.erase j, (z - p h) :=
      (Finset.mul_prod_erase Finset.univ (fun h ↦ z - p h) (Finset.mem_univ j)).symm
    rw [hprod]
    simp only [div_eq_mul_inv, mul_inv, mul_left_comm, mul_comm]
  rw [hcongr, hcauchy]
  simp only [f, Q]
  rw [eval_mul, eval_C, eval_prod_X_sub, simplePoleResidue_eq_coverUpResidue_div,
    coverUpResidue_def]
  simp only [div_eq_mul_inv, mul_inv, mul_assoc, mul_left_comm, mul_comm]

end Papers.arxiv_2410_16518.PoleSensitivity
