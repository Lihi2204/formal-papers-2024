module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klingler, Tim Netzer, "Homotopy
   Methods for Convex Optimization", arXiv:2403.02095, https://arxiv.org/abs/2403.02095, DOI:
   https://doi.org/10.1137/24m1693416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.RenegarSmoothing
public import Papers.arxiv_2403_02095.HomotopyODE
public import Papers.arxiv_2403_02095.SymmetricSlice
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Regular Real-Zero Polynomial Homotopies and Global Optimal Trajectory Existence

This module formalizes, under standard Lean axioms, real-zero polynomial homotopies via Nuij–Renegar
smoothing and Netzer–Sanyal strict quasi-concavity, proving global existence and uniqueness of the
optimal homotopy ODE trajectory on `[0, 1]`.

## Main declarations

* `isStrictlyQuasiConcaveAt_rzPolyFun`: strict quasi-concavity of smooth real-zero polynomials on
  bounded rigidly convex sets.
* `isRealZero_renegarSmooth_paper`, `rzSet_subset_renegarSmooth`, `isBounded_rzSet_renegarSmooth`,
  `rootMultiplicity_renegarSmooth_of_ge_two`, `rootMultiplicity_renegarSmooth_eq_one_of_other`:
  convexity, boundedness preservation, and ray multiplicity reduction under Nuij–Renegar smoothing.
* `rzHatHomotopy`, `rzHomotopy`, `rzHomotopy_eq_renegarSmoothDeg`,
  `contDiffOn_rzPolyFun_rzHomotopy`, `rzSet_rzHomotopy_zero`, `rzSet_rzHomotopy_one`: product
  scaling and smoothed real-zero homotopies.
* `isRealZero_rzHatHomotopy`, `isRealZero_rzHomotopy`, `isBounded_rzSet_rzHatHomotopy`,
  `isBounded_rzSet_rzHomotopy`, `isCompact_rzSet_rzHomotopy`, `isSmoothRealZero_rzHomotopy`:
  compactness and smooth real-zero properties along the homotopy.
* `isRegularHomotopy_rzHomotopy`, `existsUnique_rzHomotopy_ode_solution`,
  `unitBall_to_smoothedSquare_ode_witness`: regularity, global `[0, 1]` ODE solution, and a concrete
  planar witness from the unit disk to the smoothed unit square.
* `isSmoothRealZero_iterate_rzHatHomotopy`, `isBounded_rzSet_iterate_rzHatHomotopy`: iterated
  smoothing when the target polynomial is not assumed smooth.

## Source correspondence

From `main.tex` (`arXiv:2403.02095`):
* `\label{lem:RZ-properties}` (second part): `isStrictlyQuasiConcaveAt_rzPolyFun`.
* `\label{lem:smoothing_properties}`: `isRealZero_renegarSmooth_paper`,
  `rzSet_subset_renegarSmooth`, `isBounded_rzSet_renegarSmooth`,
  `rootMultiplicity_renegarSmooth_of_ge_two`, `rootMultiplicity_renegarSmooth_eq_one_of_other`.
* `\label{def:RZ-homotopy}`, `\label{thm:RZ-homotopy}`: `rzHatHomotopy`, `rzHomotopy`,
  `isBounded_rzSet_rzHatHomotopy`, `isBounded_rzSet_rzHomotopy`, `isSmoothRealZero_rzHomotopy`.
* Theorem and Remark at `main.tex` L495–L504: `isRegularHomotopy_rzHomotopy`,
  `existsUnique_rzHomotopy_ode_solution`, `unitBall_to_smoothedSquare_ode_witness`,
  `isSmoothRealZero_iterate_rzHatHomotopy`, `isBounded_rzSet_iterate_rzHatHomotopy`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_02095

open Filter Function Matrix Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Polynomial Real

/-! ### 1. Strict Quasi-Concavity on Bounded Smooth Rigidly Convex Sets -/

/-- If `p` is a smooth real-zero polynomial and `rzSet p` is bounded, then `rzPolyFun p` is
strictly quasi-concave at every `x ∈ rzSet p`. -/
theorem isStrictlyQuasiConcaveAt_rzPolyFun {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsSmoothRealZero) (hbdd : Bornology.IsBounded (rzSet p))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ rzSet p) :
    IsStrictlyQuasiConcaveAt (rzPolyFun p) x := by
  rw [isStrictlyQuasiConcaveAt_iff]
  intro v hv horth
  rw [rzPolyFun_def] at horth ⊢
  exact MvPolynomial.strictlyQuasiConcave_of_isSmoothRealZero hp
    (isBounded_rzSet_iff.mp hbdd) (mem_rzSet_iff.mp hx) hv horth

/-! ### 2. Properties of Nuij–Renegar Smoothing on Euclidean Rigidly Convex Sets -/

/-- For `p.IsRealZero` and `0 < ε`, `MvPolynomial.renegarSmooth ε p` is a real-zero polynomial and
`rzSet (MvPolynomial.renegarSmooth ε p)` is convex. -/
theorem isRealZero_renegarSmooth_paper {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsRealZero) {ε : ℝ} (hε : 0 < ε) :
    (MvPolynomial.renegarSmooth ε p).IsRealZero ∧
      Convex ℝ (rzSet (MvPolynomial.renegarSmooth ε p)) :=
  ⟨MvPolynomial.isRealZero_renegarSmooth hp hε,
    convex_rzSet (MvPolynomial.isRealZero_renegarSmooth hp hε)⟩

/-- Outer containment `rzSet p ⊆ rzSet (MvPolynomial.renegarSmooth ε p)` for `0 < ε`. -/
theorem rzSet_subset_renegarSmooth {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsRealZero) {ε : ℝ} (hε : 0 < ε) :
    rzSet p ⊆ rzSet (MvPolynomial.renegarSmooth ε p) :=
  fun _ hx ↦ mem_rzSet_iff.mpr
    (MvPolynomial.rigidlyConvexSet_subset_renegarSmooth hp hε (mem_rzSet_iff.mp hx))

/-- If `p.IsRealZero`, `0 < ε`, and `rzSet p` is bounded, then
`rzSet (MvPolynomial.renegarSmooth ε p)` is bounded. -/
theorem isBounded_rzSet_renegarSmooth {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsRealZero) {ε : ℝ} (hε : 0 < ε) (hbdd : Bornology.IsBounded (rzSet p)) :
    Bornology.IsBounded (rzSet (MvPolynomial.renegarSmooth ε p)) :=
  isBounded_rzSet_iff.mpr
    (MvPolynomial.isBounded_rigidlyConvexSet_renegarSmooth hp hε (isBounded_rzSet_iff.mp hbdd))

/-- If `p.IsRealZero`, `0 < ε`, and `lam` has root multiplicity `k ≥ 2` in `rayPoly p x`, then `lam`
is a root of `rayPoly (renegarSmooth ε p) x` of multiplicity `k - 1`. -/
theorem rootMultiplicity_renegarSmooth_of_ge_two {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsRealZero) {ε : ℝ} (hε : 0 < ε) {x : Fin n → ℝ} {lam : ℝ}
    (hmult : 2 ≤ (MvPolynomial.rayPoly p x).rootMultiplicity lam) :
    (MvPolynomial.rayPoly (MvPolynomial.renegarSmooth ε p) x).IsRoot lam ∧
      (MvPolynomial.rayPoly (MvPolynomial.renegarSmooth ε p) x).rootMultiplicity lam =
        (MvPolynomial.rayPoly p x).rootMultiplicity lam - 1 := by
  have hroot : (MvPolynomial.rayPoly p x).IsRoot lam :=
    (Polynomial.rootMultiplicity_pos (hp.rayPoly_ne_zero x)).mp (by omega)
  have hrm := MvPolynomial.rootMultiplicity_rayPoly_renegarSmooth_of_isRoot hp hε hroot
  have hq := MvPolynomial.isRealZero_renegarSmooth hp hε
  refine ⟨(Polynomial.rootMultiplicity_pos (hq.rayPoly_ne_zero x)).mp ?_, hrm⟩
  omega

/-- Every root `lam` of `rayPoly (renegarSmooth ε p) x` that did not have multiplicity `≥ 2` in
`rayPoly p x` has multiplicity `1` in `rayPoly (renegarSmooth ε p) x`. -/
theorem rootMultiplicity_renegarSmooth_eq_one_of_other {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsRealZero) {ε : ℝ} (hε : 0 < ε) {x : Fin n → ℝ} {lam : ℝ}
    (hroot : (MvPolynomial.rayPoly (MvPolynomial.renegarSmooth ε p) x).IsRoot lam)
    (hother : ¬ 2 ≤ (MvPolynomial.rayPoly p x).rootMultiplicity lam) :
    (MvPolynomial.rayPoly (MvPolynomial.renegarSmooth ε p) x).rootMultiplicity lam = 1 := by
  have hq := MvPolynomial.isRealZero_renegarSmooth hp hε
  have hpos : 0 <
      (MvPolynomial.rayPoly (MvPolynomial.renegarSmooth ε p) x).rootMultiplicity lam :=
    (Polynomial.rootMultiplicity_pos (hq.rayPoly_ne_zero x)).mpr hroot
  by_cases hr : (MvPolynomial.rayPoly p x).IsRoot lam
  · have hrm := MvPolynomial.rootMultiplicity_rayPoly_renegarSmooth_of_isRoot hp hε hr
    omega
  · have hle := MvPolynomial.rootMultiplicity_rayPoly_renegarSmooth_le_one_of_not_isRoot hp hε hr
    omega

/-! ### 3. Definition 12: Real-Zero Homotopy, Fixed-Degree Form, and Joint Smoothness -/

private noncomputable def scaleVars {n : ℕ} (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.C c * MvPolynomial.X i) p

private lemma eval_scaleVars {n : ℕ} (c : ℝ) (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (scaleVars c p) = MvPolynomial.eval (c • x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [scaleVars]
  | add p q hp hq => simp only [scaleVars, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [scaleVars, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul] at hp ⊢
    rw [hp]

private lemma rayPoly_scaleVars {n : ℕ} (c : ℝ) (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.rayPoly (scaleVars c p) x = MvPolynomial.rayPoly p (c • x) :=
  Polynomial.funext fun s ↦ by
    rw [MvPolynomial.eval_rayPoly, eval_scaleVars, MvPolynomial.eval_rayPoly, smul_comm]

private lemma scaleVars_zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    scaleVars 0 p = MvPolynomial.C (MvPolynomial.eval 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [scaleVars]
  | add p q hp hq => simp only [scaleVars, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp => simp [scaleVars]

private lemma scaleVars_one {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    scaleVars 1 p = p := by
  induction p using MvPolynomial.induction_on <;> simp_all [scaleVars]

private lemma coeff_scaleVars {n : ℕ} (c : ℝ) (p : MvPolynomial (Fin n) ℝ) (m : Fin n →₀ ℕ) :
    (scaleVars c p).coeff m = c ^ (∑ i ∈ m.support, m i) * p.coeff m := by
  classical
  have hsum : scaleVars c p =
      ∑ m' ∈ p.support, MvPolynomial.monomial m'
        (c ^ (∑ i ∈ m'.support, m' i) * p.coeff m') := by
    dsimp [scaleVars]
    conv_lhs => rw [p.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← MvPolynomial.C_pow, ← map_prod,
      Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← MvPolynomial.C_mul, mul_comm (p.coeff m')]
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
  rw [hsum, MvPolynomial.coeff_sum]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m (fun m' _ hm' ↦ by simp [MvPolynomial.coeff_monomial, hm'])
      (fun h ↦ (h hm).elim)]
    simp [MvPolynomial.coeff_monomial]
  · rw [Finset.sum_eq_zero fun m' hm' ↦ by
      simp [MvPolynomial.coeff_monomial, show m' ≠ m from fun heq ↦ hm (heq ▸ hm')],
      MvPolynomial.notMem_support_iff.mp hm, mul_zero]

private lemma support_scaleVars_subset {n : ℕ} (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    (scaleVars c p).support ⊆ p.support := fun m hm ↦ by
  rw [MvPolynomial.mem_support_iff, coeff_scaleVars] at hm
  exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)

private lemma support_scaleVars_eq {n : ℕ} {c : ℝ} (hc : c ≠ 0) (p : MvPolynomial (Fin n) ℝ) :
    (scaleVars c p).support = p.support := by
  ext m
  simp only [MvPolynomial.mem_support_iff, coeff_scaleVars, mul_ne_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨pow_ne_zero _ hc, h⟩⟩

private lemma totalDegree_scaleVars_le {n : ℕ} (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    (scaleVars c p).totalDegree ≤ p.totalDegree := by
  simp only [MvPolynomial.totalDegree]
  exact Finset.sup_mono (support_scaleVars_subset c p)

private lemma totalDegree_scaleVars_eq {n : ℕ} {c : ℝ} (hc : c ≠ 0) (p : MvPolynomial (Fin n) ℝ) :
    (scaleVars c p).totalDegree = p.totalDegree := by
  simp only [MvPolynomial.totalDegree, support_scaleVars_eq hc p]

/-- Unsmoothed product homotopy `p̂_t(x) = p₀((1 - t) x) · p₁(t x)` for
`p₀, p₁ : MvPolynomial (Fin n) ℝ`. -/
noncomputable def rzHatHomotopy {n : ℕ} (p₀ p₁ : MvPolynomial (Fin n) ℝ) (t : ℝ) :
    MvPolynomial (Fin n) ℝ :=
  (MvPolynomial.aeval (fun i ↦ MvPolynomial.C (1 - t) * MvPolynomial.X i) p₀) *
    (MvPolynomial.aeval (fun i ↦ MvPolynomial.C t * MvPolynomial.X i) p₁)

/-- Definitional equation for `rzHatHomotopy`. -/
theorem rzHatHomotopy_def {n : ℕ} (p₀ p₁ : MvPolynomial (Fin n) ℝ) (t : ℝ) :
    rzHatHomotopy p₀ p₁ t =
      (MvPolynomial.aeval (fun i ↦ MvPolynomial.C (1 - t) * MvPolynomial.X i) p₀) *
        (MvPolynomial.aeval (fun i ↦ MvPolynomial.C t * MvPolynomial.X i) p₁) := by rfl

/-- Pointwise `MvPolynomial.eval` formula for `rzHatHomotopy`. -/
@[simp, grind =]
theorem eval_rzHatHomotopy {n : ℕ} (p₀ p₁ : MvPolynomial (Fin n) ℝ) (t : ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (rzHatHomotopy p₀ p₁ t) =
      MvPolynomial.eval ((1 - t) • x) p₀ * MvPolynomial.eval (t • x) p₁ := by
  change MvPolynomial.eval x (scaleVars (1 - t) p₀ * scaleVars t p₁) = _
  rw [map_mul, eval_scaleVars, eval_scaleVars]

/-- Pointwise `rzPolyFun` evaluation formula for `rzHatHomotopy`. -/
@[grind =]
theorem rzPolyFun_rzHatHomotopy {n : ℕ} (p₀ p₁ : MvPolynomial (Fin n) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rzPolyFun (rzHatHomotopy p₀ p₁ t) x = rzPolyFun p₀ ((1 - t) • x) * rzPolyFun p₁ (t • x) := by
  simp [rzPolyFun_apply, WithLp.ofLp_smul]

/-- Ray polynomial factorization for `rzHatHomotopy`. -/
@[simp]
theorem rayPoly_rzHatHomotopy {n : ℕ} (p₀ p₁ : MvPolynomial (Fin n) ℝ) (t : ℝ) (x : Fin n → ℝ) :
    MvPolynomial.rayPoly (rzHatHomotopy p₀ p₁ t) x =
      MvPolynomial.rayPoly p₀ ((1 - t) • x) * MvPolynomial.rayPoly p₁ (t • x) := by
  change MvPolynomial.rayPoly (scaleVars (1 - t) p₀ * scaleVars t p₁) x = _
  rw [MvPolynomial.rayPoly_mul, rayPoly_scaleVars, rayPoly_scaleVars]

/-- Total degree bound `(rzHatHomotopy p₀ p₁ t).totalDegree ≤ p₀.totalDegree + p₁.totalDegree`. -/
theorem totalDegree_rzHatHomotopy_le {n : ℕ} (p₀ p₁ : MvPolynomial (Fin n) ℝ) (t : ℝ) :
    (rzHatHomotopy p₀ p₁ t).totalDegree ≤ p₀.totalDegree + p₁.totalDegree := by
  change (scaleVars (1 - t) p₀ * scaleVars t p₁).totalDegree ≤ _
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (add_le_add (totalDegree_scaleVars_le (1 - t) p₀) (totalDegree_scaleVars_le t p₁))

/-- On `t ∈ (0, 1)`, if `p₀ ≠ 0` and `p₁ ≠ 0`, then
`(rzHatHomotopy p₀ p₁ t).totalDegree = p₀.totalDegree + p₁.totalDegree`. -/
theorem totalDegree_rzHatHomotopy_eq {n : ℕ} {p₀ p₁ : MvPolynomial (Fin n) ℝ}
    (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (rzHatHomotopy p₀ p₁ t).totalDegree = p₀.totalDegree + p₁.totalDegree := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
  have ht0 : t ≠ 0 := ht.1.ne'
  have hq₀ : scaleVars (1 - t) p₀ ≠ 0 := by
    rwa [← MvPolynomial.support_nonempty, support_scaleVars_eq h1t, MvPolynomial.support_nonempty]
  have hq₁ : scaleVars t p₁ ≠ 0 := by
    rwa [← MvPolynomial.support_nonempty, support_scaleVars_eq ht0, MvPolynomial.support_nonempty]
  change (scaleVars (1 - t) p₀ * scaleVars t p₁).totalDegree = _
  rw [MvPolynomial.totalDegree_mul_of_isDomain hq₀ hq₁,
    totalDegree_scaleVars_eq h1t, totalDegree_scaleVars_eq ht0]

/-- Nuij–Renegar smoothed homotopy `p_t = renegarSmooth (ε t) (rzHatHomotopy p₀ p₁ t)`. -/
noncomputable def rzHomotopy {n : ℕ} (p₀ p₁ : MvPolynomial (Fin n) ℝ) (ε : ℝ → ℝ) (t : ℝ) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.renegarSmooth (ε t) (rzHatHomotopy p₀ p₁ t)

/-- Definitional equation for `rzHomotopy`. -/
theorem rzHomotopy_def {n : ℕ} (p₀ p₁ : MvPolynomial (Fin n) ℝ) (ε : ℝ → ℝ) (t : ℝ) :
    rzHomotopy p₀ p₁ ε t = MvPolynomial.renegarSmooth (ε t) (rzHatHomotopy p₀ p₁ t) := by rfl

/-- Fixed-degree representation on `[0, 1]`: when `ε 0 = 0` and `ε 1 = 0`, `rzHomotopy p₀ p₁ ε t`
equals `renegarSmoothDeg (p₀.totalDegree + p₁.totalDegree) (ε t) (rzHatHomotopy p₀ p₁ t)` for
all `t ∈ [0, 1]`. -/
theorem rzHomotopy_eq_renegarSmoothDeg {n : ℕ} (p₀ p₁ : MvPolynomial (Fin n) ℝ)
    {ε : ℝ → ℝ} (hε0 : ε 0 = 0) (hε1 : ε 1 = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    rzHomotopy p₀ p₁ ε t =
      MvPolynomial.renegarSmoothDeg (p₀.totalDegree + p₁.totalDegree) (ε t)
        (rzHatHomotopy p₀ p₁ t) := by
  rw [rzHomotopy_def]
  rcases eq_or_ne p₀ 0 with rfl | hp₀
  · have hz : rzHatHomotopy 0 p₁ t = 0 := by simp [rzHatHomotopy_def]
    rw [hz]
    ext m; simp [MvPolynomial.renegarSmooth_def, MvPolynomial.coeff_renegarSmoothDeg]
  rcases eq_or_ne p₁ 0 with rfl | hp₁
  · have hz : rzHatHomotopy p₀ 0 t = 0 := by simp [rzHatHomotopy_def]
    rw [hz]
    ext m; simp [MvPolynomial.renegarSmooth_def, MvPolynomial.coeff_renegarSmoothDeg]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hε0, MvPolynomial.renegarSmooth_zero, MvPolynomial.renegarSmoothDeg_zero]
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
  · rw [hε1, MvPolynomial.renegarSmooth_zero, MvPolynomial.renegarSmoothDeg_zero]
  exact MvPolynomial.renegarSmooth_eq_renegarSmoothDeg
    (totalDegree_rzHatHomotopy_eq hp₀ hp₁ ⟨ht_pos, ht_lt1⟩) (ε t)

private lemma rzHatHomotopy_eq_double_sum {n : ℕ} (p₀ p₁ : MvPolynomial (Fin n) ℝ) (t : ℝ) :
    rzHatHomotopy p₀ p₁ t =
      ∑ m₀ ∈ p₀.support, ∑ m₁ ∈ p₁.support,
        MvPolynomial.monomial (m₀ + m₁)
          ((1 - t) ^ (∑ i ∈ m₀.support, m₀ i) * t ^ (∑ i ∈ m₁.support, m₁ i) *
            p₀.coeff m₀ * p₁.coeff m₁) := by
  change scaleVars (1 - t) p₀ * scaleVars t p₁ = _
  have hs0 : scaleVars (1 - t) p₀ = ∑ m₀ ∈ p₀.support,
      MvPolynomial.monomial m₀ ((1 - t) ^ (∑ i ∈ m₀.support, m₀ i) * p₀.coeff m₀) := by
    conv_lhs => rw [(scaleVars (1 - t) p₀).as_sum]
    rw [Finset.sum_subset (support_scaleVars_subset (1 - t) p₀)
      (fun m _ hm ↦ by rw [MvPolynomial.notMem_support_iff.mp hm, MvPolynomial.monomial_zero])]
    exact Finset.sum_congr rfl fun m₀ _ ↦ by rw [coeff_scaleVars]
  have hs1 : scaleVars t p₁ = ∑ m₁ ∈ p₁.support,
      MvPolynomial.monomial m₁ (t ^ (∑ i ∈ m₁.support, m₁ i) * p₁.coeff m₁) := by
    conv_lhs => rw [(scaleVars t p₁).as_sum]
    rw [Finset.sum_subset (support_scaleVars_subset t p₁)
      (fun m _ hm ↦ by rw [MvPolynomial.notMem_support_iff.mp hm, MvPolynomial.monomial_zero])]
    exact Finset.sum_congr rfl fun m₁ _ ↦ by rw [coeff_scaleVars]
  rw [hs0, hs1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m₀ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [MvPolynomial.monomial_mul_monomial]
  congr 1; ring

private lemma renegarSmoothDeg_eq_sum_rzHatHomotopy {n : ℕ} (p₀ p₁ : MvPolynomial (Fin n) ℝ)
    (e t : ℝ) :
    MvPolynomial.renegarSmoothDeg (p₀.totalDegree + p₁.totalDegree) e (rzHatHomotopy p₀ p₁ t) =
      ∑ m₀ ∈ p₀.support, ∑ m₁ ∈ p₁.support,
        MvPolynomial.C ((1 + e * ((p₀.totalDegree + p₁.totalDegree -
            ∑ i ∈ (m₀ + m₁).support, (m₀ + m₁) i : ℕ) : ℝ)) *
          ((1 - t) ^ (∑ i ∈ m₀.support, m₀ i) * t ^ (∑ i ∈ m₁.support, m₁ i) *
            p₀.coeff m₀ * p₁.coeff m₁)) * MvPolynomial.monomial (m₀ + m₁) 1 := by
  classical
  ext m
  rw [MvPolynomial.coeff_renegarSmoothDeg, rzHatHomotopy_eq_double_sum,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₀ _ ↦ Finset.sum_congr rfl fun m₁ _ ↦ ?_
  split_ifs with h
  · subst h; ring
  · ring

/-- Joint $C^m$ smoothness (in particular $C^3$ and $C^1$) of
`(t, x) ↦ rzPolyFun (rzHomotopy p₀ p₁ ε t) x` on `Set.Icc 0 1 ×ˢ Set.univ` whenever `ε` is $C^m$
on `Set.Icc 0 1` and vanishes at `0` and `1`. -/
theorem contDiffOn_rzPolyFun_rzHomotopy {n : ℕ} {m : WithTop ℕ∞}
    (p₀ p₁ : MvPolynomial (Fin n) ℝ) {ε : ℝ → ℝ}
    (hε : ContDiffOn ℝ m ε (Icc (0 : ℝ) 1)) (hε0 : ε 0 = 0) (hε1 : ε 1 = 0) :
    ContDiffOn ℝ m
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ rzPolyFun (rzHomotopy p₀ p₁ ε q.1) q.2)
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
  let F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
    ∑ m₀ ∈ p₀.support, ∑ m₁ ∈ p₁.support,
      ((1 + ε q.1 * ((p₀.totalDegree + p₁.totalDegree -
          ∑ i ∈ (m₀ + m₁).support, (m₀ + m₁) i : ℕ) : ℝ)) *
        ((1 - q.1) ^ (∑ i ∈ m₀.support, m₀ i) * q.1 ^ (∑ i ∈ m₁.support, m₁ i) *
          p₀.coeff m₀ * p₁.coeff m₁)) *
        rzPolyFun (MvPolynomial.monomial (m₀ + m₁) 1) q.2
  have hε_fst : ContDiffOn ℝ m (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ε q.1)
      (Icc (0 : ℝ) 1 ×ˢ univ) :=
    hε.comp contDiff_fst.contDiffOn (fun _ hq ↦ hq.1)
  have hF : ContDiffOn ℝ m F (Icc (0 : ℝ) 1 ×ˢ univ) := by
    refine ContDiffOn.sum fun m₀ _ ↦ ContDiffOn.sum fun m₁ _ ↦ ?_
    have h1 : ContDiffOn ℝ m
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ 1 + ε q.1 * ((p₀.totalDegree + p₁.totalDegree -
          ∑ i ∈ (m₀ + m₁).support, (m₀ + m₁) i : ℕ) : ℝ)) (Icc (0 : ℝ) 1 ×ˢ univ) :=
      contDiffOn_const.add (hε_fst.mul contDiffOn_const)
    have h2 : ContDiffOn ℝ m
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
          (1 - q.1) ^ (∑ i ∈ m₀.support, m₀ i) * q.1 ^ (∑ i ∈ m₁.support, m₁ i) *
            p₀.coeff m₀ * p₁.coeff m₁) (Icc (0 : ℝ) 1 ×ˢ univ) :=
      ((((contDiff_const.sub contDiff_fst).pow _).mul (contDiff_fst.pow _)).mul
        contDiff_const |>.mul contDiff_const).contDiffOn
    have h3 : ContDiffOn ℝ m
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
          rzPolyFun (MvPolynomial.monomial (m₀ + m₁) 1) q.2) (Icc (0 : ℝ) 1 ×ˢ univ) :=
      ((contDiff_rzPolyFun _).comp contDiff_snd).contDiffOn
    exact (h1.mul h2).mul h3
  refine hF.congr fun ⟨t, x⟩ hq ↦ ?_
  rw [rzHomotopy_eq_renegarSmoothDeg p₀ p₁ hε0 hε1 hq.1,
    rzPolyFun_apply, renegarSmoothDeg_eq_sum_rzHatHomotopy]
  simp only [F, map_sum, map_mul, MvPolynomial.eval_C, rzPolyFun_apply]

/-- At `t = 0`, `rzSet (rzHomotopy p₀ p₁ ε 0) = rzSet p₀` when `ε 0 = 0` and
`0 < p₁.constantCoeff`. -/
@[simp]
theorem rzSet_rzHomotopy_zero {n : ℕ} (p₀ : MvPolynomial (Fin n) ℝ)
    {p₁ : MvPolynomial (Fin n) ℝ} {ε : ℝ → ℝ} (hε0 : ε 0 = 0)
    (hp₁0 : 0 < p₁.constantCoeff) :
    rzSet (rzHomotopy p₀ p₁ ε 0) = rzSet p₀ := by
  have hp₁_eval : MvPolynomial.eval 0 p₁ ≠ 0 := by simpa using hp₁0.ne'
  have h0 : rzHomotopy p₀ p₁ ε 0 = MvPolynomial.C (MvPolynomial.eval 0 p₁) * p₀ := by
    rw [rzHomotopy_def, hε0, MvPolynomial.renegarSmooth_zero]
    change scaleVars (1 - 0) p₀ * scaleVars 0 p₁ = _
    rw [sub_zero, scaleVars_one, scaleVars_zero, mul_comm]
  rw [h0, rzSet_def, MvPolynomial.rigidlyConvexSet_C_mul p₀ hp₁_eval, ← rzSet_def]

/-- At `t = 1`, `rzSet (rzHomotopy p₀ p₁ ε 1) = rzSet p₁` when `ε 1 = 0` and
`0 < p₀.constantCoeff`. -/
@[simp]
theorem rzSet_rzHomotopy_one {n : ℕ} {p₀ : MvPolynomial (Fin n) ℝ}
    (p₁ : MvPolynomial (Fin n) ℝ) {ε : ℝ → ℝ} (hε1 : ε 1 = 0)
    (hp₀0 : 0 < p₀.constantCoeff) :
    rzSet (rzHomotopy p₀ p₁ ε 1) = rzSet p₁ := by
  have hp₀_eval : MvPolynomial.eval 0 p₀ ≠ 0 := by simpa using hp₀0.ne'
  have h1 : rzHomotopy p₀ p₁ ε 1 = MvPolynomial.C (MvPolynomial.eval 0 p₀) * p₁ := by
    rw [rzHomotopy_def, hε1, MvPolynomial.renegarSmooth_zero]
    change scaleVars (1 - 1) p₀ * scaleVars 1 p₁ = _
    rw [sub_self, scaleVars_zero, scaleVars_one]
  rw [h1, rzSet_def, MvPolynomial.rigidlyConvexSet_C_mul p₁ hp₀_eval, ← rzSet_def]

/-! ### 4. Proposition 13: Real-Zero, Boundedness, and Smoothness of `rzHomotopy` -/

/-- If `p₀` and `p₁` are real-zero polynomials, `rzHatHomotopy p₀ p₁ t` is real-zero for all
`t`. -/
theorem isRealZero_rzHatHomotopy {n : ℕ} {p₀ p₁ : MvPolynomial (Fin n) ℝ}
    (hp₀ : p₀.IsRealZero) (hp₁ : p₁.IsRealZero) (t : ℝ) :
    (rzHatHomotopy p₀ p₁ t).IsRealZero :=
  (hp₀.scale (1 - t)).mul (hp₁.scale t)

/-- If `p₀` and `p₁` are real-zero and `0 ≤ ε t`, `rzHomotopy p₀ p₁ ε t` is real-zero. -/
theorem isRealZero_rzHomotopy {n : ℕ} {p₀ p₁ : MvPolynomial (Fin n) ℝ}
    (hp₀ : p₀.IsRealZero) (hp₁ : p₁.IsRealZero) {ε : ℝ → ℝ}
    (hε0 : ε 0 = 0) (hε1 : ε 1 = 0) (hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (rzHomotopy p₀ p₁ ε t).IsRealZero := by
  rw [rzHomotopy_def]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hε0, MvPolynomial.renegarSmooth_zero]; exact isRealZero_rzHatHomotopy hp₀ hp₁ 0
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
  · rw [hε1, MvPolynomial.renegarSmooth_zero]; exact isRealZero_rzHatHomotopy hp₀ hp₁ 1
  exact MvPolynomial.isRealZero_renegarSmooth (isRealZero_rzHatHomotopy hp₀ hp₁ t)
    (hε_pos t ⟨ht_pos, ht_lt1⟩)

private lemma isBounded_rzSet_scaleVars {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    {p : MvPolynomial (Fin n) ℝ} (hb : Bornology.IsBounded (rzSet p)) :
    Bornology.IsBounded (rzSet (scaleVars c p)) := by
  have hsub : rzSet (scaleVars c p) ⊆
      (fun x : EuclideanSpace ℝ (Fin n) ↦ c⁻¹ • x) '' rzSet p := by
    intro x hx
    refine ⟨c • x, ?_, inv_smul_smul₀ hc x⟩
    rw [mem_rzSet_iff, MvPolynomial.mem_rigidlyConvexSet_iff] at hx ⊢
    intro s hs
    have hxs := hx s hs
    rwa [rayPoly_scaleVars, ← WithLp.ofLp_smul] at hxs
  exact (hb.smul₀ c⁻¹).subset hsub

/-- Unsmoothed boundedness: if `rzSet p₀` and `rzSet p₁` are bounded, then
`rzSet (rzHatHomotopy p₀ p₁ t)` is bounded for every `t : ℝ`. -/
theorem isBounded_rzSet_rzHatHomotopy {n : ℕ} {p₀ p₁ : MvPolynomial (Fin n) ℝ}
    (hb₀ : Bornology.IsBounded (rzSet p₀)) (hb₁ : Bornology.IsBounded (rzSet p₁)) (t : ℝ) :
    Bornology.IsBounded (rzSet (rzHatHomotopy p₀ p₁ t)) := by
  have hmul : rzSet (rzHatHomotopy p₀ p₁ t) =
      rzSet (scaleVars (1 - t) p₀) ∩ rzSet (scaleVars t p₁) := rzSet_mul _ _
  rw [hmul]
  rcases le_or_gt t (1 / 2) with hle | hgt
  · exact (isBounded_rzSet_scaleVars (by linarith : 1 - t ≠ 0) hb₀).subset inter_subset_left
  · exact (isBounded_rzSet_scaleVars (by linarith : t ≠ 0) hb₁).subset inter_subset_right

/-- Smoothed boundedness: if `p₀, p₁` are real-zero polynomials with bounded rigidly convex sets
and `ε 0 = ε 1 = 0`, `ε t > 0` on `(0, 1)`, then `rzSet (rzHomotopy p₀ p₁ ε t)` is bounded for
every `t ∈ [0, 1]`. -/
theorem isBounded_rzSet_rzHomotopy {n : ℕ} {p₀ p₁ : MvPolynomial (Fin n) ℝ}
    (hp₀ : p₀.IsRealZero) (hp₁ : p₁.IsRealZero)
    (hb₀ : Bornology.IsBounded (rzSet p₀)) (hb₁ : Bornology.IsBounded (rzSet p₁))
    {ε : ℝ → ℝ} (hε0 : ε 0 = 0) (hε1 : ε 1 = 0) (hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Bornology.IsBounded (rzSet (rzHomotopy p₀ p₁ ε t)) := by
  have hhat_bdd := isBounded_rzSet_rzHatHomotopy hb₀ hb₁ t
  rw [rzHomotopy_def]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rwa [hε0, MvPolynomial.renegarSmooth_zero]
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
  · rwa [hε1, MvPolynomial.renegarSmooth_zero]
  exact isBounded_rzSet_renegarSmooth (isRealZero_rzHatHomotopy hp₀ hp₁ t)
    (hε_pos t ⟨ht_pos, ht_lt1⟩) hhat_bdd

/-- Compactness of `rzSet (rzHomotopy p₀ p₁ ε t)` for every `t ∈ [0, 1]`. -/
theorem isCompact_rzSet_rzHomotopy {n : ℕ} {p₀ p₁ : MvPolynomial (Fin n) ℝ}
    (hp₀ : p₀.IsRealZero) (hp₁ : p₁.IsRealZero)
    (hb₀ : Bornology.IsBounded (rzSet p₀)) (hb₁ : Bornology.IsBounded (rzSet p₁))
    {ε : ℝ → ℝ} (hε0 : ε 0 = 0) (hε1 : ε 1 = 0) (hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsCompact (rzSet (rzHomotopy p₀ p₁ ε t)) :=
  isCompact_rzSet (isRealZero_rzHomotopy hp₀ hp₁ hε0 hε1 hε_pos ht)
    (isBounded_rzSet_rzHomotopy hp₀ hp₁ hb₀ hb₁ hε0 hε1 hε_pos ht)

/-- If `p₀` and `p₁` are smooth real-zero polynomials, then `rzHomotopy p₀ p₁ ε t` is a smooth
real-zero polynomial for every `t ∈ [0, 1]`. -/
theorem isSmoothRealZero_rzHomotopy {n : ℕ} {p₀ p₁ : MvPolynomial (Fin n) ℝ}
    (hp₀ : p₀.IsSmoothRealZero) (hp₁ : p₁.IsSmoothRealZero)
    {ε : ℝ → ℝ} (hε0 : ε 0 = 0) (hε1 : ε 1 = 0) (hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (rzHomotopy p₀ p₁ ε t).IsSmoothRealZero := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have h0 : rzHomotopy p₀ p₁ ε 0 = MvPolynomial.C (MvPolynomial.eval 0 p₁) * p₀ := by
      rw [rzHomotopy_def, hε0, MvPolynomial.renegarSmooth_zero]
      change scaleVars (1 - 0) p₀ * scaleVars 0 p₁ = _
      rw [sub_zero, scaleVars_one, scaleVars_zero, mul_comm]
    rw [h0]
    exact hp₀.C_mul hp₁.isRealZero.eval_zero_pos
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
  · have h1 : rzHomotopy p₀ p₁ ε 1 = MvPolynomial.C (MvPolynomial.eval 0 p₀) * p₁ := by
      rw [rzHomotopy_def, hε1, MvPolynomial.renegarSmooth_zero]
      change scaleVars (1 - 1) p₀ * scaleVars 1 p₁ = _
      rw [sub_self, scaleVars_zero, scaleVars_one]
    rw [h1]
    exact hp₁.C_mul hp₀.isRealZero.eval_zero_pos
  rw [rzHomotopy_def]
  have hs0 : (scaleVars (1 - t) p₀).IsSmoothRealZero := hp₀.scale (sub_ne_zero.mpr ht_lt1.ne')
  have hs1 : (scaleVars t p₁).IsSmoothRealZero := hp₁.scale ht_pos.ne'
  refine MvPolynomial.isSmoothRealZero_renegarSmooth
    (isRealZero_rzHatHomotopy hp₀.isRealZero hp₁.isRealZero t)
    (hε_pos t ⟨ht_pos, ht_lt1⟩) fun x hx lam ↦ ?_
  change (MvPolynomial.rayPoly (scaleVars (1 - t) p₀ * scaleVars t p₁) x).rootMultiplicity lam ≤ 2
  rw [MvPolynomial.rayPoly_mul, Polynomial.rootMultiplicity_mul
    (mul_ne_zero (hs0.isRealZero.rayPoly_ne_zero x) (hs1.isRealZero.rayPoly_ne_zero x))]
  have hm0 := (MvPolynomial.isSmoothRealZero_iff.mp hs0).2 x hx lam
  have hm1 := (MvPolynomial.isSmoothRealZero_iff.mp hs1).2 x hx lam
  omega

/-! ### 5. Theorem 14: Regularity and Global Optimal Trajectory on `[0, 1]` -/

private lemma rayPoly_pos_on_Ico_of_mem_rzSet {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsRealZero) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ rzSet p)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    0 < (MvPolynomial.rayPoly p x.ofLp).eval s := by
  have hx' := MvPolynomial.mem_rigidlyConvexSet_iff.mp (mem_rzSet_iff.mp hx)
  by_contra hle; push Not at hle
  have hne := hx' s hs
  rcases intermediate_value_Icc' hs.1 (MvPolynomial.rayPoly p x.ofLp).continuous.continuousOn
      ⟨(lt_of_le_of_ne hle hne).le, by simpa using hp.eval_zero_pos.le⟩ with ⟨c, hc, hc0⟩
  exact hx' c ⟨hc.1, lt_of_le_of_lt hc.2 hs.2⟩ hc0

private lemma rayPoly_deriv_one_neg_of_smooth_boundary {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsSmoothRealZero) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ rzSet p) (hx0 : rzPolyFun p x = 0) :
    (MvPolynomial.rayPoly p x.ofLp).derivative.eval 1 < 0 := by
  rw [rzPolyFun_apply] at hx0
  have hp_rz := hp.isRealZero
  have hx_ne : x.ofLp ≠ 0 := fun h0 ↦ hp_rz.eval_zero_pos.ne' (h0 ▸ hx0)
  have hroot1 : (MvPolynomial.rayPoly p x.ofLp).IsRoot 1 := by
    simp [Polynomial.IsRoot, hx0]
  have hle : (MvPolynomial.rayPoly p x.ofLp).derivative.eval 1 ≤ 0 := by
    rcases Polynomial.dvd_iff_isRoot.mpr hroot1 with ⟨u, hfu⟩
    rw [show (MvPolynomial.rayPoly p x.ofLp).derivative.eval 1 = u.eval 1 by
      rw [hfu, Polynomial.derivative_mul]; simp]
    have : (𝓝[<] (1 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; simp)
    refine le_of_tendsto (x := 𝓝[<] (1 : ℝ))
      ((u.continuous.tendsto 1).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    have hpos := rayPoly_pos_on_Ico_of_mem_rzSet hp_rz hx ⟨hs.1.le, hs.2⟩
    rw [hfu] at hpos
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hpos
    by_contra hu_pos; push Not at hu_pos
    nlinarith [hs.2]
  have hne : (MvPolynomial.rayPoly p x.ofLp).derivative.eval 1 ≠ 0 := fun hd0 ↦ by
    have hdeg : 0 < (MvPolynomial.rayPoly p x.ofLp).natDegree := by
      by_contra h0; push Not at h0
      have heq := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)
      have e0 := congrArg (Polynomial.eval 0) heq
      have e1 := congrArg (Polynomial.eval 1) heq
      simp only [MvPolynomial.eval_rayPoly, zero_smul, one_smul, Polynomial.eval_C] at e0 e1
      linarith [hp_rz.eval_zero_pos, hx0]
    have hm_der := (Polynomial.rootMultiplicity_pos
      (Polynomial.derivative_ne_zero.mpr hdeg.ne')).mpr hd0
    rw [Polynomial.rootMultiplicity_derivative_of_isRoot hroot1] at hm_der
    have hsm := (MvPolynomial.isSmoothRealZero_iff.mp hp).2 x.ofLp hx_ne 1
    omega
  exact lt_of_le_of_ne hle hne

private lemma continuousOn_sum_finset {X α : Type*} [TopologicalSpace X] {s : Set X}
    (t : Finset α) {f : α → X → ℝ} (hf : ∀ a ∈ t, ContinuousOn (f a) s) :
    ContinuousOn (fun x ↦ ∑ a ∈ t, f a x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a u hau ih =>
    simp_rw [Finset.sum_insert hau]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_sum_finset {X α : Type*} [TopologicalSpace X]
    (t : Finset α) {f : α → X → ℝ} (hf : ∀ a ∈ t, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ t, f a x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a u hau ih =>
    simp_rw [Finset.sum_insert hau]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuousOn_eval_pderiv_rzHomotopy {n : ℕ} (p₀ p₁ : MvPolynomial (Fin n) ℝ)
    {ε : ℝ → ℝ} (hε : ContinuousOn ε (Icc (0 : ℝ) 1)) (hε0 : ε 0 = 0) (hε1 : ε 1 = 0)
    (i : Fin n) :
    ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
        rzPolyFun (MvPolynomial.pderiv i (rzHomotopy p₀ p₁ ε q.1)) q.2)
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
  let G : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
    ∑ m₀ ∈ p₀.support, ∑ m₁ ∈ p₁.support,
      ((1 + ε q.1 * ((p₀.totalDegree + p₁.totalDegree -
          ∑ j ∈ (m₀ + m₁).support, (m₀ + m₁) j : ℕ) : ℝ)) *
        ((1 - q.1) ^ (∑ j ∈ m₀.support, m₀ j) * q.1 ^ (∑ j ∈ m₁.support, m₁ j) *
          p₀.coeff m₀ * p₁.coeff m₁)) *
        rzPolyFun (MvPolynomial.pderiv i (MvPolynomial.monomial (m₀ + m₁) 1)) q.2
  have hε_fst : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ε q.1)
      (Icc (0 : ℝ) 1 ×ˢ univ) :=
    hε.comp continuous_fst.continuousOn (fun _ hq ↦ hq.1)
  have hG : ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ univ) := by
    refine continuousOn_sum_finset _ fun m₀ _ ↦ continuousOn_sum_finset _ fun m₁ _ ↦ ?_
    have h1 : ContinuousOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ 1 + ε q.1 * ((p₀.totalDegree + p₁.totalDegree -
          ∑ j ∈ (m₀ + m₁).support, (m₀ + m₁) j : ℕ) : ℝ)) (Icc (0 : ℝ) 1 ×ˢ univ) :=
      continuousOn_const.add (hε_fst.mul continuousOn_const)
    have h2 : ContinuousOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
          (1 - q.1) ^ (∑ j ∈ m₀.support, m₀ j) * q.1 ^ (∑ j ∈ m₁.support, m₁ j) *
            p₀.coeff m₀ * p₁.coeff m₁) (Icc (0 : ℝ) 1 ×ˢ univ) :=
      ((((continuous_const.sub continuous_fst).pow _).mul (continuous_fst.pow _)).mul
        continuous_const |>.mul continuous_const).continuousOn
    have h3 : ContinuousOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
          rzPolyFun (MvPolynomial.pderiv i (MvPolynomial.monomial (m₀ + m₁) 1)) q.2)
        (Icc (0 : ℝ) 1 ×ˢ univ) :=
      ((contDiff_rzPolyFun (m := 1) _).continuous.comp continuous_snd).continuousOn
    exact (h1.mul h2).mul h3
  refine hG.congr fun ⟨t, x⟩ hq ↦ ?_
  rw [rzHomotopy_eq_renegarSmoothDeg p₀ p₁ hε0 hε1 hq.1, rzPolyFun_apply,
    renegarSmoothDeg_eq_sum_rzHatHomotopy, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m₀ _ ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add, map_mul,
    MvPolynomial.eval_C, rzPolyFun_apply]

/-- Regularity of the smoothed real-zero homotopy: if `p₀` and `p₁` are smooth real-zero
polynomials and `ε` is $C^1$ on `[0, 1]` with `ε 0 = ε 1 = 0` and `ε t > 0` on `(0, 1)`, then
`rzHomotopy p₀ p₁ ε` defines a regular homotopy of smooth descriptions. -/
theorem isRegularHomotopy_rzHomotopy {n : ℕ} {p₀ p₁ : MvPolynomial (Fin n) ℝ}
    (hp₀ : p₀.IsSmoothRealZero) (hp₁ : p₁.IsSmoothRealZero)
    {ε : ℝ → ℝ} (hε : ContDiffOn ℝ 1 ε (Icc (0 : ℝ) 1))
    (hε0 : ε 0 = 0) (hε1 : ε 1 = 0) (hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t) :
    IsRegularHomotopy (fun t ↦ rzSet (rzHomotopy p₀ p₁ ε t))
      (fun t x ↦ rzPolyFun (rzHomotopy p₀ p₁ ε t) x) := by
  set C : ℝ → Set (EuclideanSpace ℝ (Fin n)) := fun t ↦ rzSet (rzHomotopy p₀ p₁ ε t)
  set P : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ rzPolyFun (rzHomotopy p₀ p₁ ε t) x
  have hP_c1 : ContDiffOn ℝ 1 (Function.uncurry P) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    contDiffOn_rzPolyFun_rzHomotopy p₀ p₁ hε hε0 hε1
  have hsm_all : ∀ t ∈ Icc (0 : ℝ) 1, (rzHomotopy p₀ p₁ ε t).IsSmoothRealZero :=
    fun t ht ↦ isSmoothRealZero_rzHomotopy hp₀ hp₁ hε0 hε1 hε_pos ht
  rw [isRegularHomotopy_iff]
  refine ⟨(isSmoothDescriptionHomotopy_iff C P).mpr
    ⟨hP_c1, fun t ht ↦ isSmoothDescription_rzSet (hsm_all t ht)⟩,
    fun tStar htStar δ hδ a ha_c1 ha_star ha_zero ↦ ?_⟩
  set I : Set ℝ := Icc (tStar - δ) (tStar + δ) ∩ Icc (0 : ℝ) 1
  have hI_sub : I ⊆ Icc (0 : ℝ) 1 := inter_subset_right
  have htStar_I : tStar ∈ I := ⟨⟨by linarith, by linarith⟩, htStar⟩
  have hI_conv : Convex ℝ I := (convex_Icc _ _).inter (convex_Icc 0 1)
  have : PreconnectedSpace ↥I := Subtype.preconnectedSpace hI_conv.ordConnected.isPreconnected
  have ha_cont : Continuous (fun u : ↥I ↦ a u.1) :=
    ha_c1.continuousOn.comp_continuous continuous_subtype_val fun u ↦ u.2
  have ha_eval : ∀ u : ↥I, MvPolynomial.eval (a u.1).ofLp (rzHomotopy p₀ p₁ ε u.1) = 0 :=
    fun u ↦ by simpa [P, rzPolyFun_apply] using ha_zero u.1 u.2
  have hmem_fr_iff : ∀ u : ↥I, a u.1 ∈ frontier (C u.1) ↔ a u.1 ∈ C u.1 := fun u ↦ by
    have hrz := (hsm_all u.1 (hI_sub u.2)).isRealZero
    rw [frontier, (isClosed_rzSet hrz).closure_eq, Set.mem_sdiff]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hint ↦ ?_⟩⟩
    rw [interior_rzSet hrz, Set.mem_preimage, MvPolynomial.mem_openRigidlyConvexSet_iff] at hint
    exact hint 1 ⟨zero_le_one, le_rfl⟩ (by
      rw [MvPolynomial.eval_rayPoly, one_smul]
      exact ha_eval u)
  let g : ↥I × ℝ → ℝ := fun us ↦ P us.1.1 (us.2 • a us.1.1)
  have hg_eq : ∀ (u : ↥I) (s : ℝ),
      g (u, s) = (MvPolynomial.rayPoly (rzHomotopy p₀ p₁ ε u.1) (a u.1).ofLp).eval s :=
    fun u s ↦ by
      dsimp [g, P]
      rw [MvPolynomial.eval_rayPoly, rzPolyFun_apply, WithLp.ofLp_smul]
  have hg_cont : Continuous g := by
    have hmap : Continuous (fun us : ↥I × ℝ ↦ (us.1.1, us.2 • a us.1.1)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_snd.smul (ha_cont.comp continuous_fst))
    exact hP_c1.continuousOn.comp_continuous hmap fun us ↦ ⟨hI_sub us.1.2, mem_univ _⟩
  let gd : ↥I × ℝ → ℝ := fun us ↦
    (MvPolynomial.rayPoly (rzHomotopy p₀ p₁ ε us.1.1) (a us.1.1).ofLp).derivative.eval us.2
  have hgd_cont : Continuous gd := by
    have heq : gd = fun us : ↥I × ℝ ↦ ∑ i : Fin n,
        (a us.1.1).ofLp i *
          rzPolyFun (MvPolynomial.pderiv i (rzHomotopy p₀ p₁ ε us.1.1))
            (us.2 • a us.1.1) := by
      ext us
      dsimp [gd]
      rw [MvPolynomial.eval_derivative_rayPoly]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [rzPolyFun_apply, WithLp.ofLp_smul]
    rw [heq]
    refine continuous_sum_finset _ fun i _ ↦ ?_
    have hcoord : Continuous (fun us : ↥I × ℝ ↦ (a us.1.1).ofLp i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ha_cont.comp continuous_fst)
    have hmap : Continuous (fun us : ↥I × ℝ ↦ (us.1.1, us.2 • a us.1.1)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_snd.smul (ha_cont.comp continuous_fst))
    exact hcoord.mul ((continuousOn_eval_pderiv_rzHomotopy p₀ p₁ hε.continuousOn hε0 hε1 i
      ).comp_continuous hmap fun us ↦ ⟨hI_sub us.1.2, mem_univ _⟩)
  set J : Set ↥I := {u : ↥I | a u.1 ∈ C u.1}
  have hJ_closed : IsClosed J := by
    rw [← closure_subset_iff_isClosed]
    intro u₀ hu₀
    change a u₀.1 ∈ C u₀.1
    have hsm₀ := hsm_all u₀.1 (hI_sub u₀.2)
    have hrz₀ := hsm₀.isRealZero
    have hnn : ∀ s ∈ Ico (0 : ℝ) 1, 0 ≤ g (u₀, s) := fun s hs ↦ by
      have hcs : Continuous (fun u : ↥I ↦ g (u, s)) :=
        hg_cont.comp (continuous_id.prodMk continuous_const)
      refine closure_minimal (fun u hu ↦ ?_) (isClosed_le continuous_const hcs) hu₀
      rw [Set.mem_ofPred_eq, hg_eq]
      exact (rayPoly_pos_on_Ico_of_mem_rzSet (hsm_all u.1 (hI_sub u.2)).isRealZero hu hs).le
    rw [mem_rzSet_iff, MvPolynomial.mem_rigidlyConvexSet_iff]
    intro s₀ hs₀ hzero
    rcases eq_or_lt_of_le hs₀.1 with rfl | hs₀_pos
    · rw [MvPolynomial.eval_rayPoly, zero_smul] at hzero
      exact hrz₀.eval_zero_pos.ne' hzero
    have hroot_s₀ : (MvPolynomial.rayPoly (rzHomotopy p₀ p₁ ε u₀.1) (a u₀.1).ofLp).IsRoot s₀ :=
      hzero
    have hroot_1 : (MvPolynomial.rayPoly (rzHomotopy p₀ p₁ ε u₀.1) (a u₀.1).ofLp).IsRoot 1 := by
      rw [Polynomial.IsRoot, MvPolynomial.eval_rayPoly, one_smul]
      exact ha_eval u₀
    have ha_ne : (a u₀.1).ofLp ≠ 0 := fun h0 ↦
      hrz₀.eval_zero_pos.ne' (by simpa [h0, Polynomial.IsRoot] using hroot_1)
    rcases Polynomial.dvd_iff_isRoot.mpr hroot_s₀ with ⟨w, hfw⟩
    have hder_eq : (MvPolynomial.rayPoly (rzHomotopy p₀ p₁ ε u₀.1)
        (a u₀.1).ofLp).derivative.eval s₀ = w.eval s₀ := by
      rw [hfw, Polynomial.derivative_mul]; simp
    have hw_nonneg : 0 ≤ w.eval s₀ := by
      have : (𝓝[>] s₀).NeBot := nhdsGT_neBot s₀
      refine ge_of_tendsto (x := 𝓝[>] s₀)
        ((w.continuous.tendsto s₀).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsGT hs₀.2] with s hs
      have hgs := hnn s ⟨le_trans hs₀_pos.le hs.1.le, hs.2⟩
      rw [hg_eq, hfw] at hgs
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hgs
      by_contra hw_neg; push Not at hw_neg
      nlinarith [hs.1]
    have hw_nonpos : w.eval s₀ ≤ 0 := by
      have : (𝓝[<] s₀).NeBot := nhdsLT_neBot s₀
      refine le_of_tendsto (x := 𝓝[<] s₀)
        ((w.continuous.tendsto s₀).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsLT hs₀_pos] with s hs
      have hgs := hnn s ⟨hs.1.le, lt_trans hs.2 hs₀.2⟩
      rw [hg_eq, hfw] at hgs
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hgs
      by_contra hw_pos; push Not at hw_pos
      nlinarith [hs.2]
    have hd0 : (MvPolynomial.rayPoly (rzHomotopy p₀ p₁ ε u₀.1)
        (a u₀.1).ofLp).derivative.eval s₀ = 0 := by
      rw [hder_eq]; exact le_antisymm hw_nonpos hw_nonneg
    have hdeg : 0 < (MvPolynomial.rayPoly (rzHomotopy p₀ p₁ ε u₀.1) (a u₀.1).ofLp).natDegree := by
      by_contra h0; push Not at h0
      have heq := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)
      have e0 := congrArg (Polynomial.eval 0) heq
      have e1 := congrArg (Polynomial.eval 1) heq
      simp only [MvPolynomial.eval_rayPoly, zero_smul, one_smul, Polynomial.eval_C] at e0 e1
      linarith [hrz₀.eval_zero_pos, ha_eval u₀]
    have hm_der := (Polynomial.rootMultiplicity_pos
      (Polynomial.derivative_ne_zero.mpr hdeg.ne')).mpr hd0
    rw [Polynomial.rootMultiplicity_derivative_of_isRoot hroot_s₀] at hm_der
    have hsm := (MvPolynomial.isSmoothRealZero_iff.mp hsm₀).2 (a u₀.1).ofLp ha_ne s₀
    omega
  have hJ_open : IsOpen J := by
    rw [isOpen_iff_mem_nhds]
    intro u₀ hu₀
    have hsm₀ := hsm_all u₀.1 (hI_sub u₀.2)
    have hneg1 : gd (u₀, 1) < 0 :=
      rayPoly_deriv_one_neg_of_smooth_boundary hsm₀ hu₀ (ha_zero u₀.1 u₀.2)
    have hnhds1 : {us : ↥I × ℝ | gd us < 0} ∈ 𝓝 (u₀, (1 : ℝ)) :=
      (isOpen_lt hgd_cont continuous_const).mem_nhds hneg1
    rcases mem_nhds_prod_iff.mp hnhds1 with ⟨U₁, hU₁, V₁, hV₁, hUV₁⟩
    rcases Metric.mem_nhds_iff.mp hV₁ with ⟨r, hr_pos, hr_ball⟩
    let η : ℝ := max (1 / 2) (1 - r / 2)
    have hη_pos : 0 < η := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hη_lt1 : η < 1 := max_lt (by norm_num) (by linarith)
    have hIcc_ball : Icc η 1 ⊆ V₁ := fun s hs ↦ hr_ball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
      linarith [le_max_right (1 / 2) (1 - r / 2), hs.1]
    have hU₂ : ∀ᶠ u in 𝓝 u₀, ∀ s ∈ Icc (0 : ℝ) η, 0 < g (u, s) := by
      refine isCompact_Icc.induction_on (Filter.Eventually.of_forall fun _ _ h ↦ h.elim)
        (fun _ _ hst hs ↦ hs.mono fun u hu s hs' ↦ hu s (hst hs'))
        (fun _ _ hs ht ↦ (hs.and ht).mono fun u ⟨h1, h2⟩ s hs' ↦ hs'.elim (h1 s) (h2 s))
        fun s hs ↦ ?_
      have hpos_s : 0 < g (u₀, s) := by
        rw [hg_eq]
        exact rayPoly_pos_on_Ico_of_mem_rzSet hsm₀.isRealZero hu₀
          ⟨hs.1, lt_of_le_of_lt hs.2 hη_lt1⟩
      rcases mem_nhds_prod_iff.mp ((isOpen_lt continuous_const hg_cont).mem_nhds hpos_s) with
        ⟨U', hU', V', hV', hsub'⟩
      exact ⟨V', mem_nhdsWithin_of_mem_nhds hV',
        Filter.eventually_of_mem hU' fun u hu s' hs' ↦ hsub' ⟨hu, hs'⟩⟩
    filter_upwards [hU₁, hU₂] with u hu₁ hu₂
    rw [Set.mem_ofPred_eq, mem_rzSet_iff, MvPolynomial.mem_rigidlyConvexSet_iff]
    intro s hs
    rw [← hg_eq]
    rcases le_or_gt s η with hle_η | hgt_η
    · exact (hu₂ s ⟨hs.1, hle_η⟩).ne'
    · let q_u := MvPolynomial.rayPoly (rzHomotopy p₀ p₁ ε u.1) (a u.1).ofLp
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ q_u.eval τ)
        (fun τ ↦ q_u.derivative.eval τ) hs.2 q_u.continuous.continuousOn
        (fun τ _ ↦ q_u.hasDerivAt τ)
      have hc_in : c ∈ Icc η 1 := ⟨le_trans hgt_η.le hc.1.le, hc.2.le⟩
      have hder_neg : q_u.derivative.eval c < 0 :=
        Set.mem_ofPred_eq.mp (hUV₁ (mk_mem_prod hu₁ (hIcc_ball hc_in)))
      have hq1 : q_u.eval 1 = 0 := by
        rw [MvPolynomial.eval_rayPoly, one_smul]; exact ha_eval u
      rw [hq1, zero_sub, neg_div] at hslope
      have hpos_s : 0 < q_u.eval s := by
        have hdiv : 0 < q_u.eval s / (1 - s) := by linarith
        exact (div_pos_iff_of_pos_right (sub_pos.mpr hs.2)).mp hdiv
      rw [hg_eq]
      exact hpos_s.ne'
  have hJ_ne : J ≠ ∅ := Set.nonempty_iff_ne_empty.mp
    ⟨⟨tStar, htStar_I⟩, (hmem_fr_iff ⟨tStar, htStar_I⟩).mp ha_star⟩
  have hJ_univ : J = univ := (isClopen_iff.mp ⟨hJ_closed, hJ_open⟩).resolve_left hJ_ne
  intro t ht
  have hmem : (⟨t, ht⟩ : ↥I) ∈ J := by rw [hJ_univ]; exact mem_univ _
  exact (hmem_fr_iff ⟨t, ht⟩).mpr hmem

private lemma gradient_linear_coord_eq {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (k : Fin n) :
    (∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) 0).ofLp k = f (EuclideanSpace.single k 1) := by
  have h1 : ⟪∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) 0, EuclideanSpace.single k (1 : ℝ)⟫_ℝ =
      f (EuclideanSpace.single k 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply, f.fderiv]
  rwa [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real] at h1

/-- Global optimal trajectory for smooth real-zero homotopies on `[0, 1]`: when `p₀` and `p₁` are
smooth real-zero polynomials with bounded `rzSet p₀` and `rzSet p₁`, `ε` is $C^3$ on `[0, 1]` with
`ε 0 = ε 1 = 0` and `ε t > 0` on `(0, 1)`, and `f (EuclideanSpace.single k 1) ≠ 0`, there exist
unique `f`-maximizers `a₀ ∈ rzSet p₀` and `a₁ ∈ rzSet p₁`, and a unique $C^1$ curve `a` on the
entire closed interval `[0, 1]` solving the homotopy ODE from `a₀` and tracking the unique
`f`-maximizer on `rzSet (rzHomotopy p₀ p₁ ε t)` for all `t ∈ [0, 1]` (ending at `a 1 = a₁` on
`rzSet p₁`). -/
theorem existsUnique_rzHomotopy_ode_solution {n : ℕ} {k : Fin n}
    {p₀ p₁ : MvPolynomial (Fin n) ℝ}
    (hp₀ : p₀.IsSmoothRealZero) (hp₁ : p₁.IsSmoothRealZero)
    (hb₀ : Bornology.IsBounded (rzSet p₀)) (hb₁ : Bornology.IsBounded (rzSet p₁))
    {ε : ℝ → ℝ} (hε_c3 : ContDiffOn ℝ 3 ε (Icc (0 : ℝ) 1))
    (hε0 : ε 0 = 0) (hε1 : ε 1 = 0) (hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t)
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hfk : f (EuclideanSpace.single k 1) ≠ 0) :
    (∃! x : EuclideanSpace ℝ (Fin n), x ∈ rzSet p₀ ∧ IsMaxOn f (rzSet p₀) x) ∧
    (∃! x : EuclideanSpace ℝ (Fin n), x ∈ rzSet p₁ ∧ IsMaxOn f (rzSet p₁) x) ∧
    ∀ {a₀ : EuclideanSpace ℝ (Fin n)}, a₀ ∈ rzSet p₀ ∧ IsMaxOn f (rzSet p₀) a₀ →
      ∃ a : ℝ → EuclideanSpace ℝ (Fin n),
        ContDiffOn ℝ 1 a (Icc (0 : ℝ) 1) ∧ a 0 = a₀ ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          linearHomotopyMatrix k f (fun s x ↦ rzPolyFun (rzHomotopy p₀ p₁ ε s) x) (a t) t *ᵥ
            (derivWithin a (Icc (0 : ℝ) 1) t).ofLp +
          linearHomotopyRhs k f (fun s x ↦ rzPolyFun (rzHomotopy p₀ p₁ ε s) x) (a t) t = 0) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          a t ∈ rzSet (rzHomotopy p₀ p₁ ε t) ∧
            IsMaxOn f (rzSet (rzHomotopy p₀ p₁ ε t)) (a t)) ∧
        (a 1 ∈ rzSet p₁ ∧ IsMaxOn f (rzSet p₁) (a 1)) ∧
        (∀ b : ℝ → EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1) → b 0 = a₀ →
          (∀ t ∈ Icc (0 : ℝ) 1,
            linearHomotopyMatrix k f (fun s x ↦ rzPolyFun (rzHomotopy p₀ p₁ ε s) x) (b t) t *ᵥ
              (derivWithin b (Icc (0 : ℝ) 1) t).ofLp +
            linearHomotopyRhs k f (fun s x ↦ rzPolyFun (rzHomotopy p₀ p₁ ε s) x) (b t) t = 0) →
          EqOn b a (Icc (0 : ℝ) 1)) := by
  let C : ℝ → Set (EuclideanSpace ℝ (Fin n)) := fun t ↦ rzSet (rzHomotopy p₀ p₁ ε t)
  let P : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ rzPolyFun (rzHomotopy p₀ p₁ ε t) x
  have hf_ne : f ≠ 0 := fun h0 ↦ hfk (by simp [h0])
  have hfk_grad : (∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) 0).ofLp k ≠ 0 := by
    rwa [gradient_linear_coord_eq]
  have hC0 : C 0 = rzSet p₀ :=
    rzSet_rzHomotopy_zero p₀ hε0 (by simpa using hp₁.isRealZero.eval_zero_pos)
  have hC1 : C 1 = rzSet p₁ :=
    rzSet_rzHomotopy_one p₁ hε1 (by simpa using hp₀.isRealZero.eval_zero_pos)
  have huniq0 : ∃! x : EuclideanSpace ℝ (Fin n), x ∈ rzSet p₀ ∧ IsMaxOn f (rzSet p₀) x :=
    existsUnique_isMaxOn_linear (isCompact_rzSet hp₀.isRealZero hb₀) (convex_rzSet hp₀.isRealZero)
      ⟨0, zero_mem_interior_rzSet hp₀.isRealZero⟩ (isSmoothDescription_rzSet hp₀)
      (contDiff_rzPolyFun p₀)
      (fun x hx ↦ isStrictlyQuasiConcaveAt_rzPolyFun hp₀ hb₀
        ((isClosed_rzSet hp₀.isRealZero).closure_subset hx.1)) hf_ne
  have huniq1 : ∃! x : EuclideanSpace ℝ (Fin n), x ∈ rzSet p₁ ∧ IsMaxOn f (rzSet p₁) x :=
    existsUnique_isMaxOn_linear (isCompact_rzSet hp₁.isRealZero hb₁) (convex_rzSet hp₁.isRealZero)
      ⟨0, zero_mem_interior_rzSet hp₁.isRealZero⟩ (isSmoothDescription_rzSet hp₁)
      (contDiff_rzPolyFun p₁)
      (fun x hx ↦ isStrictlyQuasiConcaveAt_rzPolyFun hp₁ hb₁
        ((isClosed_rzSet hp₁.isRealZero).closure_subset hx.1)) hf_ne
  have hC_props : ∀ t ∈ Icc (0 : ℝ) 1,
      IsCompact (C t) ∧ Convex ℝ (C t) ∧ (interior (C t)).Nonempty := fun t ht ↦ by
    have hrz := isRealZero_rzHomotopy hp₀.isRealZero hp₁.isRealZero hε0 hε1 hε_pos ht
    exact ⟨isCompact_rzSet_rzHomotopy hp₀.isRealZero hp₁.isRealZero hb₀ hb₁ hε0 hε1 hε_pos ht,
      convex_rzSet hrz, ⟨0, zero_mem_interior_rzSet hrz⟩⟩
  have hreg : IsRegularHomotopy C P :=
    isRegularHomotopy_rzHomotopy hp₀ hp₁ (hε_c3.of_le (by norm_num)) hε0 hε1 hε_pos
  have hP_c3 : ContDiffOn ℝ 3 (Function.uncurry P) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    contDiffOn_rzPolyFun_rzHomotopy p₀ p₁ hε_c3 hε0 hε1
  have hsqc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier (C t), IsStrictlyQuasiConcaveAt (P t) x :=
    fun t ht x hx ↦ by
      have hsm := isSmoothRealZero_rzHomotopy hp₀ hp₁ hε0 hε1 hε_pos ht
      have hbdd :=
        isBounded_rzSet_rzHomotopy hp₀.isRealZero hp₁.isRealZero hb₀ hb₁ hε0 hε1 hε_pos ht
      exact isStrictlyQuasiConcaveAt_rzPolyFun hsm hbdd
        ((isClosed_rzSet hsm.isRealZero).closure_subset hx.1)
  refine ⟨huniq0, huniq1, fun {a₀} ha₀ ↦ ?_⟩
  have ha₀_C0 : a₀ ∈ C 0 ∧ IsMaxOn f (C 0) a₀ := by rwa [hC0]
  obtain ⟨a, ha_c1, ha0, ha_ode, ha_max, ha_uniq⟩ :=
    existsUnique_optimal_homotopy_path_Icc hC_props hreg hP_c3 hsqc f hfk_grad ha₀_C0
  have ha1 : a 1 ∈ rzSet p₁ ∧ IsMaxOn f (rzSet p₁) (a 1) := by
    simpa [hC1] using ha_max 1 (right_mem_Icc.mpr zero_le_one)
  exact ⟨a, ha_c1, ha0, ha_ode, ha_max, ha1, ha_uniq⟩

private lemma isBounded_rzSet_unitSquarePoly :
    Bornology.IsBounded (rzSet MvPolynomial.unitSquarePoly) := by
  rw [isBounded_rzSet_iff, Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  by_contra hgt; push Not at hgt
  rw [Real.norm_eq_abs] at hgt
  have habs_pos : 0 < |x i| := lt_trans zero_lt_one hgt
  have h1 : (|x i|⁻¹ * x i) ^ 2 = 1 := by
    rw [mul_pow, inv_pow, sq_abs, inv_mul_cancel₀ (pow_ne_zero 2 (abs_pos.mp habs_pos))]
  have hmem := (MvPolynomial.mem_rigidlyConvexSet_iff.mp hx) |x i|⁻¹
    ⟨inv_nonneg.mpr habs_pos.le, inv_lt_one_of_one_lt₀ hgt⟩
  refine hmem ?_
  rw [MvPolynomial.eval_rayPoly, MvPolynomial.unitSquarePoly_def]
  fin_cases i <;> (dsimp at h1; simp [Pi.smul_apply, smul_eq_mul, h1])

/-- Concrete planar real-zero homotopy witness from the unit disk `unitBallPoly 2` (`deg = 2`) to
the smoothed unit square `renegarSmooth (1 / 2) unitSquarePoly` (`deg = 4`) with `ε(t) = t (1 - t)`
and linear objective `f(x₀, x₁) = x₀`, inhabiting all hypotheses and producing a unique global
$C^1$ optimal trajectory across `[0, 1]`. -/
theorem unitBall_to_smoothedSquare_ode_witness :
    let p₀ : MvPolynomial (Fin 2) ℝ := MvPolynomial.unitBallPoly 2
    let p₁ : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.renegarSmooth (1 / 2) MvPolynomial.unitSquarePoly
    let ε : ℝ → ℝ := fun t ↦ t * (1 - t)
    let f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    p₀.IsSmoothRealZero ∧ p₁.IsSmoothRealZero ∧
      Bornology.IsBounded (rzSet p₀) ∧ Bornology.IsBounded (rzSet p₁) ∧
      IsRegularHomotopy (fun t ↦ rzSet (rzHomotopy p₀ p₁ ε t))
        (fun t x ↦ rzPolyFun (rzHomotopy p₀ p₁ ε t) x) ∧
      ∃ a : ℝ → EuclideanSpace ℝ (Fin 2),
        ContDiffOn ℝ 1 a (Icc (0 : ℝ) 1) ∧
        (a 0 ∈ rzSet p₀ ∧ IsMaxOn f (rzSet p₀) (a 0)) ∧
        (a 1 ∈ rzSet p₁ ∧ IsMaxOn f (rzSet p₁) (a 1)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          linearHomotopyMatrix (0 : Fin 2) f
            (fun s x ↦ rzPolyFun (rzHomotopy p₀ p₁ ε s) x) (a t) t *ᵥ
              (derivWithin a (Icc (0 : ℝ) 1) t).ofLp +
          linearHomotopyRhs (0 : Fin 2) f
            (fun s x ↦ rzPolyFun (rzHomotopy p₀ p₁ ε s) x) (a t) t = 0 := by
  intro p₀ p₁ ε f
  have hp₀ : p₀.IsSmoothRealZero := MvPolynomial.isSmoothRealZero_unitBallPoly 2
  have hp₁ : p₁.IsSmoothRealZero :=
    MvPolynomial.isSmoothRealZero_renegarSmooth_unitSquarePoly (by norm_num : (0 : ℝ) < 1 / 2)
  have hb₀ : Bornology.IsBounded (rzSet p₀) :=
    isBounded_rzSet_iff.mpr (MvPolynomial.isBounded_rigidlyConvexSet_unitBallPoly 2)
  have hb₁ : Bornology.IsBounded (rzSet p₁) :=
    isBounded_rzSet_renegarSmooth MvPolynomial.isRealZero_unitSquarePoly
      (by norm_num : (0 : ℝ) < 1 / 2) isBounded_rzSet_unitSquarePoly
  have hε_c3 : ContDiffOn ℝ 3 ε (Icc (0 : ℝ) 1) :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn
  have hε0 : ε 0 = 0 := by simp [ε]
  have hε1 : ε 1 = 0 := by simp [ε]
  have hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t := fun t ht ↦ mul_pos ht.1 (sub_pos.mpr ht.2)
  have hfk : f (EuclideanSpace.single (0 : Fin 2) 1) ≠ 0 := by
    simp [f, EuclideanSpace.single]
  have hreg := isRegularHomotopy_rzHomotopy hp₀ hp₁ (hε_c3.of_le (by norm_num)) hε0 hε1 hε_pos
  obtain ⟨⟨a₀, ha₀, _⟩, _, hsol⟩ :=
    existsUnique_rzHomotopy_ode_solution hp₀ hp₁ hb₀ hb₁ hε_c3 hε0 hε1 hε_pos f hfk
  obtain ⟨a, ha_c1, ha0_eq, ha_ode, _, ha1, _⟩ := hsol ha₀
  refine ⟨hp₀, hp₁, hb₀, hb₁, hreg, a, ha_c1, ?_, ha1, ha_ode⟩
  rwa [ha0_eq]

/-! ### 6. Remark 15: Iterated Smoothing Without Smoothness of `p₁` -/

private lemma isSmoothRealZero_iterate_of_mult_le_succ {n : ℕ} {d : ℕ}
    {q : MvPolynomial (Fin n) ℝ} (hq : q.IsRealZero) {δ : ℝ} (hδ : 0 < δ)
    (hmult : ∀ x : Fin n → ℝ, x ≠ 0 → ∀ lam : ℝ,
      (MvPolynomial.rayPoly q x).rootMultiplicity lam ≤ d + 1) :
    ((MvPolynomial.renegarSmooth δ)^[d] q).IsSmoothRealZero := by
  induction d generalizing q with
  | zero =>
    exact MvPolynomial.isSmoothRealZero_iff.mpr ⟨hq, hmult⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (MvPolynomial.isRealZero_renegarSmooth hq hδ)
      (MvPolynomial.rootMultiplicity_rayPoly_renegarSmooth_le hq hδ (Nat.succ_pos k) hmult)

private lemma natDegree_rayPoly_le_totalDegree {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) :
    (MvPolynomial.rayPoly p x).natDegree ≤ p.totalDegree := by
  rw [MvPolynomial.rayPoly_def]
  conv_lhs => rw [p.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Finsupp.prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
    (Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hm))
  exact (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _
    ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))).trans_eq (mul_one _)

/-- Iterated smoothing without target smoothness: if `p₀.IsSmoothRealZero` and `p₁.IsRealZero`
(without assuming `p₁` is smooth), then for every `t ∈ (0, 1)` with `0 < ε t`, applying
`MvPolynomial.renegarSmooth (ε t)` `p₁.totalDegree` times to `rzHatHomotopy p₀ p₁ t` yields a
smooth real-zero polynomial. -/
theorem isSmoothRealZero_iterate_rzHatHomotopy {n : ℕ} {p₀ p₁ : MvPolynomial (Fin n) ℝ}
    (hp₀ : p₀.IsSmoothRealZero) (hp₁ : p₁.IsRealZero)
    {ε : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε t) :
    ((MvPolynomial.renegarSmooth (ε t))^[p₁.totalDegree]
      (rzHatHomotopy p₀ p₁ t)).IsSmoothRealZero := by
  have hs0 : (scaleVars (1 - t) p₀).IsSmoothRealZero := hp₀.scale (sub_ne_zero.mpr ht.2.ne')
  have hr1 : (scaleVars t p₁).IsRealZero := hp₁.scale t
  refine isSmoothRealZero_iterate_of_mult_le_succ
    (isRealZero_rzHatHomotopy hp₀.isRealZero hp₁ t) hε fun x hx lam ↦ ?_
  change (MvPolynomial.rayPoly (scaleVars (1 - t) p₀ * scaleVars t p₁) x).rootMultiplicity lam ≤
    p₁.totalDegree + 1
  rw [MvPolynomial.rayPoly_mul, Polynomial.rootMultiplicity_mul
    (mul_ne_zero (hs0.isRealZero.rayPoly_ne_zero x) (hr1.rayPoly_ne_zero x))]
  have hm0 : (MvPolynomial.rayPoly (scaleVars (1 - t) p₀) x).rootMultiplicity lam ≤ 1 :=
    (MvPolynomial.isSmoothRealZero_iff.mp hs0).2 x hx lam
  have hm1_deg := Polynomial.natDegree_le_of_dvd
    (Polynomial.pow_rootMultiplicity_dvd _ lam) (hr1.rayPoly_ne_zero x)
  have hm1 : (MvPolynomial.rayPoly (scaleVars t p₁) x).rootMultiplicity lam ≤ p₁.totalDegree := by
    have h1 : (MvPolynomial.rayPoly (scaleVars t p₁) x).rootMultiplicity lam ≤
        (MvPolynomial.rayPoly (scaleVars t p₁) x).natDegree := by
      simpa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] using hm1_deg
    exact h1.trans ((natDegree_rayPoly_le_totalDegree _ x).trans (totalDegree_scaleVars_le t p₁))
  omega

/-- Boundedness under iterated smoothing: if `rzSet p₀` and `rzSet p₁` are bounded, then for
every `t : ℝ` with `0 < ε t`, `rzSet ((renegarSmooth (ε t))^[m] (rzHatHomotopy p₀ p₁ t))` is
bounded for any number of smoothing iterations `m` (in particular `m = p₁.totalDegree`). -/
theorem isBounded_rzSet_iterate_rzHatHomotopy {n : ℕ} {p₀ p₁ : MvPolynomial (Fin n) ℝ}
    (hp₀ : p₀.IsRealZero) (hp₁ : p₁.IsRealZero)
    (hb₀ : Bornology.IsBounded (rzSet p₀)) (hb₁ : Bornology.IsBounded (rzSet p₁))
    {ε : ℝ → ℝ} {t : ℝ} (hε : 0 < ε t) (m : ℕ) :
    Bornology.IsBounded
      (rzSet ((MvPolynomial.renegarSmooth (ε t))^[m] (rzHatHomotopy p₀ p₁ t))) := by
  have hstep : ∀ k : ℕ,
      ((MvPolynomial.renegarSmooth (ε t))^[k] (rzHatHomotopy p₀ p₁ t)).IsRealZero ∧
      Bornology.IsBounded
        (rzSet ((MvPolynomial.renegarSmooth (ε t))^[k] (rzHatHomotopy p₀ p₁ t))) := by
    intro k; induction k with
    | zero =>
      exact ⟨isRealZero_rzHatHomotopy hp₀ hp₁ t, isBounded_rzSet_rzHatHomotopy hb₀ hb₁ t⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨MvPolynomial.isRealZero_renegarSmooth ih.1 hε,
        isBounded_rzSet_renegarSmooth ih.1 hε ih.2⟩
  exact (hstep m).2

end Papers.arxiv_2403_02095
