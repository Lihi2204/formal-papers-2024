module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Maurice Rojas, "On the BCSS Proof of the
   Fundamental Theorem of Algebra", arXiv:2406.12198, https://arxiv.org/abs/2406.12198. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Papers.arxiv_2406_12198.SylvesterDiscriminant

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Topology.Algebra.Ring.Real
import TauCeti.Analysis.Analytic.Inverse

/-!
# Analytic Preliminaries for the BCSS Proof of the Fundamental Theorem of Algebra

This module formalizes the analytic and geometric preliminaries from Section 1 of J. Maurice
Rojas, *On the BCSS Proof of the Fundamental Theorem of Algebra* (`arXiv:2406.12198`), under
standard Lean axioms and strictly without importing `Complex.isAlgClosed` (so that the subsequent
homotopy proof of the Fundamental Theorem of Algebra remains non-circular).

## Main declarations

* **Complex hypersurface complements**:
  - `complexZeroSet`: the complex zero set of a multivariate polynomial `g : MvPolynomial σ ℂ`,
    with `complexZeroSet_def`, `mem_complexZeroSet`, `mem_compl_complexZeroSet`,
    `isClosed_complexZeroSet`, and `isOpen_compl_complexZeroSet`.
  - `exists_parabola_avoiding_roots`: avoids the finitely many roots of a nonzero univariate
    polynomial not vanishing at `0` or `1` along a real parabola `t ↦ t + i c t (1 - t)`.
  - `exists_analyticPath_compl_complexZeroSet` and `analyticPathConnected_compl_complexZeroSet`:
    analytic path-connectedness of `ℂ^N \ Z` (and `(complexZeroSet g)ᶜ` for general `[Fintype σ]`),
    along with `exists_analyticSubtypePath_compl_complexZeroSet`, `joinedIn_compl_complexZeroSet`,
    and `isPathConnected_compl_complexZeroSet`.
* **Cauchy--Fujiwara root disk bound and sharp edge-case repairs**:
  - `rojasRootRadius`: the Cauchy--Fujiwara radius
    `2 * max_{i < d} ‖f.coeff i / f.coeff d‖ ^ (1 / (d - i))` for `d ≥ 1` (and `0` for `d = 0`),
    with `rojasRootRadius_def`, `rojasRootRadius_of_pos`, `rojasRootRadius_zero`,
    `rojasRootRadius_nonneg`, `rojasRootRadius_X_pow`, `rojasRootRadius_C_mul_X_pow`, and
    `rojasRootRadius_pos_iff`.
  - `not_mem_ball_rojasRootRadius_X_pow`: explicit counterexample showing that for every `d ≥ 1`,
    `X ^ d` has degree `d` and root `0` not lying in the open disk of radius
    `rojasRootRadius d (X ^ d) = 0`.
  - `norm_le_rojasRootRadius_of_isRoot`, `mem_closedBall_rojasRootRadius_of_isRoot`: unconditional
    closed-disk bound for every root.
  - `norm_lt_rojasRootRadius_of_isRoot_of_pos`, `norm_lt_rojasRootRadius_of_isRoot_of_ne_zero`,
    `mem_ball_rojasRootRadius_of_exists_coeff_ne_zero`: strict open-disk bound whenever
    `rojasRootRadius d f > 0` (equivalently some lower coefficient is nonzero), or for every
    nonzero root.
  - `rojasRootRadius_le_two_mul_max` and `norm_lt_two_mul_max_of_isRoot`: uniform family bound
    for polynomials with `‖coeff d‖ ≥ m > 0` and `‖coeff i‖ ≤ M` for `i < d`.
* **Extreme Value Theorem**:
  - `extreme_value_theorem_proper`, `extreme_value_theorem`, `extreme_value_theorem_on_proper`,
    `extreme_value_theorem_on`, `extreme_value_theorem_Icc`, and `not_exists_extreme_values_empty`.
* **Implicit Function Theorem and real-parameter polynomial root branches**:
  - `complex_implicit_function_theorem_at` and `complex_implicit_function_theorem`: complex
    analytic implicit function theorem with local disk existence and local uniqueness.
  - `real_complex_implicit_function_theorem_at`: real-analytic parameter with complex implicit
    variable.
  - `analyticAt_polySum`, `exists_analyticOnNhd_poly_root_branch`, and
    `exists_analyticOnNhd_polyOfCoeffs_root_branch`: existence and local uniqueness of real-analytic
    root branches for real-analytic families of complex polynomials at a simple root.

## Source correspondence

* `main.tex` (Section 1, lines 250--375):
  - `\label{prop:con}`: `exists_analyticPath_compl_complexZeroSet`,
    `analyticPathConnected_compl_complexZeroSet`,
    `exists_analyticSubtypePath_compl_complexZeroSet`, `isPathConnected_compl_complexZeroSet`.
  - `\label{lemma:bound}`: `rojasRootRadius`, `norm_le_rojasRootRadius_of_isRoot`,
    `mem_ball_rojasRootRadius_of_exists_coeff_ne_zero`,
    `norm_lt_rojasRootRadius_of_isRoot_of_ne_zero`.
  - `\begin{evt}`: `extreme_value_theorem`, `extreme_value_theorem_on`,
    `extreme_value_theorem_proper`, `extreme_value_theorem_on_proper`.
  - `\begin{ift}`: `complex_implicit_function_theorem`, `complex_implicit_function_theorem_at`.

## Formalization notes

* In `\label{lemma:bound}`, the stated strict open-disk conclusion fails when all lower
  coefficients `γ_0, ..., γ_{d-1}` vanish (for instance `f(x) = x^d` with `d ≥ 1`), because the
  bound formula evaluates to `0`, making the open disk around `0` empty while `0` is a root. We
  record `not_mem_ball_rojasRootRadius_X_pow` as an explicit counterexample and formalize the
  sharp repairs (`norm_le_rojasRootRadius_of_isRoot`,
  `mem_ball_rojasRootRadius_of_exists_coeff_ne_zero`,
  `norm_lt_rojasRootRadius_of_isRoot_of_ne_zero`).
* In `\begin{evt}`, nonemptiness of `S` is omitted from the stated hypotheses (`S = ∅` is closed
  and bounded, yet has no elements attaining extrema; see `not_exists_extreme_values_empty`).
-/

public section

assert_not_exists Complex.isAlgClosed

open Filter Metric Set Topology
open scoped Polynomial

namespace Papers.arxiv_2406_12198

/-! ### Complex Hypersurface Complements -/

section HypersurfaceComplement

/-- The complex zero set of a multivariate polynomial `g` in `σ → ℂ`. -/
@[expose] def complexZeroSet {σ : Type*} (g : MvPolynomial σ ℂ) : Set (σ → ℂ) :=
  {z | MvPolynomial.eval z g = 0}

/-- Definitional unfolding of `complexZeroSet`. -/
theorem complexZeroSet_def {σ : Type*} (g : MvPolynomial σ ℂ) :
    complexZeroSet g = {z | MvPolynomial.eval z g = 0} := rfl

/-- Membership in `complexZeroSet g` is vanishing of `MvPolynomial.eval z g`. -/
@[simp, grind =]
theorem mem_complexZeroSet {σ : Type*} {g : MvPolynomial σ ℂ} {z : σ → ℂ} :
    z ∈ complexZeroSet g ↔ MvPolynomial.eval z g = 0 := Iff.rfl

/-- Membership in the complement of `complexZeroSet g` is nonvanishing of
`MvPolynomial.eval z g`. -/
theorem mem_compl_complexZeroSet {σ : Type*} {g : MvPolynomial σ ℂ} {z : σ → ℂ} :
    z ∈ (complexZeroSet g)ᶜ ↔ MvPolynomial.eval z g ≠ 0 := Iff.rfl

/-- Polynomial evaluation on `σ → ℂ` is continuous for any index type `σ`. -/
private theorem continuous_mvPolynomial_eval {σ : Type*} (g : MvPolynomial σ ℂ) :
    Continuous (fun z : σ → ℂ ↦ MvPolynomial.eval z g) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
      simpa using continuous_const
  | add p q hp hq =>
      exact (hp.add hq).congr fun z ↦ by simp [map_add]
  | mul_X p i hp =>
      exact (hp.mul (continuous_apply i)).congr fun z ↦ by simp [map_mul]

/-- The complex zero set of a multivariate polynomial on `σ → ℂ` is closed. -/
theorem isClosed_complexZeroSet {σ : Type*} (g : MvPolynomial σ ℂ) :
    IsClosed (complexZeroSet g) := by
  rw [complexZeroSet_def]
  exact isClosed_singleton.preimage (continuous_mvPolynomial_eval g)

/-- The complement of the complex zero set of a multivariate polynomial on `σ → ℂ` is open. -/
theorem isOpen_compl_complexZeroSet {σ : Type*} (g : MvPolynomial σ ℂ) :
    IsOpen (complexZeroSet g)ᶜ :=
  (isClosed_complexZeroSet g).isOpen_compl

/-- A nonzero univariate complex polynomial not vanishing at `0` or `1` avoids all points on the
parabola `t ↦ t + i * c * t * (1 - t)` over `[0, 1]` for a sufficiently large `c > 0`. -/
theorem exists_parabola_avoiding_roots (h : ℂ[X]) (hh : h ≠ 0) (h0 : h.eval 0 ≠ 0)
    (h1 : h.eval 1 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      h.eval ((t : ℂ) + ((c * t * (1 - t) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  classical
  let S : Finset ℂ := h.roots.toFinset
  let c : ℝ := 1 + ∑ ζ ∈ S, |ζ.im / (ζ.re * (1 - ζ.re))|
  have hc_pos : 0 < c := by
    have hsum_nonneg : 0 ≤ ∑ ζ ∈ S, |ζ.im / (ζ.re * (1 - ζ.re))| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp [c]
    linarith
  refine ⟨c, hc_pos, fun t ht hroot ↦ ?_⟩
  let w : ℂ := (t : ℂ) + ((c * t * (1 - t) : ℝ) : ℂ) * Complex.I
  have hw_mem : w ∈ S := by
    rw [Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hh).mpr hroot
  have ht0 : t ≠ 0 := by
    intro ht0'
    apply h0
    simpa [w, ht0'] using hroot
  have ht1 : t ≠ 1 := by
    intro ht1'
    apply h1
    simpa [w, ht1'] using hroot
  have hw_re : w.re = t := by simp [w]
  have hw_im : w.im = c * t * (1 - t) := by simp [w]
  have hden : t * (1 - t) ≠ 0 := mul_ne_zero ht0 (sub_ne_zero.mpr ht1.symm)
  have hratio : w.im / (w.re * (1 - w.re)) = c := by
    rw [hw_re, hw_im]
    field_simp [hden]
  have hle_sum : |w.im / (w.re * (1 - w.re))| ≤ ∑ ζ ∈ S, |ζ.im / (ζ.re * (1 - ζ.re))| :=
    Finset.single_le_sum (f := fun ζ : ℂ ↦ |ζ.im / (ζ.re * (1 - ζ.re))|)
      (fun ζ _ ↦ abs_nonneg _) hw_mem
  have hle_abs : w.im / (w.re * (1 - w.re)) ≤ |w.im / (w.re * (1 - w.re))| := le_abs_self _
  have hlt_c : w.im / (w.re * (1 - w.re)) < c := by
    dsimp [c]
    linarith [hle_abs, hle_sum]
  linarith [hratio, hlt_c]

/-- The quadratic complex-parabola path `s ↦ (1 - w(s)) • p + w(s) • q` in a complex normed
space is real-analytic everywhere on `ℝ`. -/
theorem analyticAt_parabola_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p q : E) (c : ℝ) (t : ℝ) :
    AnalyticAt ℝ (fun s : ℝ ↦
      (1 - ((s : ℂ) + ((c * s * (1 - s) : ℝ) : ℂ) * Complex.I)) • p +
        ((s : ℂ) + ((c * s * (1 - s) : ℝ) : ℂ) * Complex.I) • q) t := by
  have hreal_poly : AnalyticAt ℝ (fun s : ℝ ↦ c * s * (1 - s)) t :=
    (analyticAt_const.mul analyticAt_id).mul (analyticAt_const.sub analyticAt_id)
  have hofReal : AnalyticAt ℝ (fun s : ℝ ↦ (s : ℂ)) t :=
    Complex.ofRealCLM.analyticAt t
  have him : AnalyticAt ℝ (fun s : ℝ ↦ ((c * s * (1 - s) : ℝ) : ℂ) * Complex.I) t :=
    ((Complex.ofRealCLM.analyticAt _).comp hreal_poly).mul analyticAt_const
  have hw : AnalyticAt ℝ (fun s : ℝ ↦ (s : ℂ) + ((c * s * (1 - s) : ℝ) : ℂ) * Complex.I) t :=
    hofReal.add him
  have hw1 : AnalyticAt ℝ
      (fun s : ℝ ↦ 1 - ((s : ℂ) + ((c * s * (1 - s) : ℝ) : ℂ) * Complex.I)) t :=
    analyticAt_const.sub hw
  let w0 : ℂ := (t : ℂ) + ((c * t * (1 - t) : ℝ) : ℂ) * Complex.I
  have hLp : AnalyticAt ℝ (fun z : ℂ ↦ z • p) (1 - w0) :=
    ((ContinuousLinearMap.toSpanSingleton ℂ p).restrictScalars ℝ).analyticAt (1 - w0)
  have hLq : AnalyticAt ℝ (fun z : ℂ ↦ z • q) w0 :=
    ((ContinuousLinearMap.toSpanSingleton ℂ q).restrictScalars ℝ).analyticAt w0
  exact (hLp.comp_of_eq hw1 rfl).add (hLq.comp_of_eq hw rfl)

/-- Restricting a multivariate polynomial `g` along the complex affine line
`z ↦ (1 - z) • p + z • q` gives a univariate polynomial `h : ℂ[X]` satisfying
`h.eval z = MvPolynomial.eval ((1 - z) • p + z • q) g`. -/
private noncomputable def linePullbackPoly {σ : Type*} (g : MvPolynomial σ ℂ) (p q : σ → ℂ) :
    ℂ[X] :=
  MvPolynomial.aeval (fun i ↦ Polynomial.C (p i) * (1 - Polynomial.X) + Polynomial.C (q i) *
    Polynomial.X) g

private theorem linePullbackPoly_eval {σ : Type*} (g : MvPolynomial σ ℂ) (p q : σ → ℂ) (z : ℂ) :
    (linePullbackPoly g p q).eval z = MvPolynomial.eval ((1 - z) • p + z • q) g := by
  induction g using MvPolynomial.induction_on with
  | C a =>
      simp [linePullbackPoly]
  | add h₁ h₂ ih₁ ih₂ =>
      simp only [linePullbackPoly, map_add, Polynomial.eval_add] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
  | mul_X h i ih =>
      simp only [linePullbackPoly, map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ih ⊢
      rw [ih]
      ring

/-- The complement of the complex zero set of a multivariate polynomial `g` on `σ → ℂ` is
analytically path-connected: any two points outside `complexZeroSet g` are joined by an entire
real-analytic path `ϕ : ℝ → (σ → ℂ)` taking `[0, 1]` into `(complexZeroSet g)ᶜ`. -/
theorem exists_analyticPath_compl_complexZeroSet {σ : Type*} [Fintype σ]
    {g : MvPolynomial σ ℂ} {p q : σ → ℂ} (hp : p ∉ complexZeroSet g)
    (hq : q ∉ complexZeroSet g) :
    ∃ ϕ : ℝ → (σ → ℂ), (∀ t : ℝ, AnalyticAt ℝ ϕ t) ∧ AnalyticOnNhd ℝ ϕ (Icc 0 1) ∧
      ϕ 0 = p ∧ ϕ 1 = q ∧ MapsTo ϕ (Icc 0 1) (complexZeroSet g)ᶜ := by
  let h : ℂ[X] := linePullbackPoly g p q
  have h0 : h.eval 0 ≠ 0 := by
    simpa [h, linePullbackPoly_eval, mem_complexZeroSet] using hp
  have h1 : h.eval 1 ≠ 0 := by
    simpa [h, linePullbackPoly_eval, mem_complexZeroSet] using hq
  have hh : h ≠ 0 := by
    intro hh0
    apply h0
    simp [hh0]
  obtain ⟨c, -, hc⟩ := exists_parabola_avoiding_roots h hh h0 h1
  let w : ℝ → ℂ := fun t ↦ (t : ℂ) + ((c * t * (1 - t) : ℝ) : ℂ) * Complex.I
  let ϕ : ℝ → (σ → ℂ) := fun t ↦ (1 - w t) • p + w t • q
  refine ⟨ϕ, fun t ↦ analyticAt_parabola_path p q c t,
    fun t _ ↦ analyticAt_parabola_path p q c t, ?_, ?_, fun t ht ↦ ?_⟩
  · have hw0 : w 0 = 0 := by simp [w]
    simp [ϕ, hw0]
  · have hw1 : w 1 = 1 := by simp [w]
    simp [ϕ, hw1]
  · rw [mem_compl_complexZeroSet, ← linePullbackPoly_eval]
    exact hc t ht

/-- Analytic path-connectedness of `ℂ^N \ Z`, where `Z` is the complex zero set of a multivariate
polynomial `g ∈ ℂ[x_1, ..., x_N]`. -/
theorem analyticPathConnected_compl_complexZeroSet {N : ℕ} {g : MvPolynomial (Fin N) ℂ}
    {p q : Fin N → ℂ} (hp : p ∉ complexZeroSet g) (hq : q ∉ complexZeroSet g) :
    ∃ ϕ : ℝ → (Fin N → ℂ), AnalyticOnNhd ℝ ϕ (Icc 0 1) ∧ ϕ 0 = p ∧ ϕ 1 = q ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ϕ t ∉ complexZeroSet g := by
  obtain ⟨ϕ, _, han, hp0, hq1, hmaps⟩ := exists_analyticPath_compl_complexZeroSet hp hq
  exact ⟨ϕ, han, hp0, hq1, fun t ht ↦ hmaps ht⟩

/-- Subtype-codomain form of analytic path-connectedness of `ℂ^N \ Z`: produces a continuous map
`[0, 1] → ↥(complexZeroSet g)ᶜ` whose ambient evaluation extends to a real-analytic function on a
neighborhood of `[0, 1]`. -/
theorem exists_analyticSubtypePath_compl_complexZeroSet {N : ℕ} {g : MvPolynomial (Fin N) ℂ}
    {p q : Fin N → ℂ} (hp : p ∉ complexZeroSet g) (hq : q ∉ complexZeroSet g) :
    ∃ ϕ : Icc (0 : ℝ) 1 → ↥(complexZeroSet g)ᶜ,
      (∃ ψ : ℝ → (Fin N → ℂ), AnalyticOnNhd ℝ ψ (Icc 0 1) ∧
        ∀ t : Icc (0 : ℝ) 1, (ϕ t : Fin N → ℂ) = ψ t) ∧
      Continuous ϕ ∧
      (ϕ ⟨0, by norm_num⟩ : Fin N → ℂ) = p ∧
      (ϕ ⟨1, by norm_num⟩ : Fin N → ℂ) = q := by
  obtain ⟨ψ, -, han, h0, h1, hmaps⟩ := exists_analyticPath_compl_complexZeroSet hp hq
  refine ⟨fun t ↦ ⟨ψ t.1, hmaps t.2⟩, ⟨ψ, han, fun _ ↦ rfl⟩, ?_, ?_, ?_⟩
  · exact Continuous.subtype_mk
      ((continuousOn_iff_continuous_domRestrict.mp han.continuousOn).comp continuous_id) _
  · exact h0
  · exact h1

/-- Two points in `(complexZeroSet g)ᶜ` are joined by a topological path inside
`(complexZeroSet g)ᶜ`. -/
theorem joinedIn_compl_complexZeroSet {σ : Type*} {g : MvPolynomial σ ℂ}
    {p q : σ → ℂ} (hp : p ∉ complexZeroSet g) (hq : q ∉ complexZeroSet g) :
    JoinedIn (complexZeroSet g)ᶜ p q := by
  let h : ℂ[X] := linePullbackPoly g p q
  have h0 : h.eval 0 ≠ 0 := by simpa [h, linePullbackPoly_eval, mem_complexZeroSet] using hp
  have h1 : h.eval 1 ≠ 0 := by simpa [h, linePullbackPoly_eval, mem_complexZeroSet] using hq
  have hh : h ≠ 0 := fun hh0 ↦ h0 (by simp [hh0])
  obtain ⟨c, -, hc⟩ := exists_parabola_avoiding_roots h hh h0 h1
  let w : ℝ → ℂ := fun t ↦ (t : ℂ) + ((c * t * (1 - t) : ℝ) : ℂ) * Complex.I
  let ϕ : ℝ → (σ → ℂ) := fun t ↦ (1 - w t) • p + w t • q
  have hw_cont : Continuous w := by
    have hpoly : Continuous (fun t : ℝ ↦ c * t * (1 - t)) :=
      (continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)
    exact Complex.continuous_ofReal.add
      ((Complex.continuous_ofReal.comp hpoly).mul continuous_const)
  have hϕ_cont : Continuous ϕ :=
    ((continuous_const.sub hw_cont).smul continuous_const).add (hw_cont.smul continuous_const)
  have h0' : ϕ 0 = p := by
    have hw0 : w 0 = 0 := by simp [w]
    simp [ϕ, hw0]
  have h1' : ϕ 1 = q := by
    have hw1 : w 1 = 1 := by simp [w]
    simp [ϕ, hw1]
  refine ⟨⟨⟨fun t ↦ ϕ t, hϕ_cont.comp continuous_subtype_val⟩, h0', h1'⟩, fun t ↦ ?_⟩
  change MvPolynomial.eval (ϕ t.1) g ≠ 0
  rw [← linePullbackPoly_eval]
  exact hc t.1 t.2

/-- The complement of the complex zero set of a nonzero multivariate polynomial on `σ → ℂ` is
path-connected (and nonempty). -/
theorem isPathConnected_compl_complexZeroSet {σ : Type*} {g : MvPolynomial σ ℂ}
    (hg : g ≠ 0) : IsPathConnected (complexZeroSet g)ᶜ := by
  have hne : (complexZeroSet g)ᶜ.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hempty
    apply hg
    rw [MvPolynomial.funext_iff]
    intro z
    have hz : z ∈ complexZeroSet g := by rw [hempty]; exact mem_univ z
    simpa [mem_complexZeroSet] using hz
  obtain ⟨p, hp⟩ := hne
  refine ⟨p, hp, fun {q} hq ↦ joinedIn_compl_complexZeroSet hp hq⟩

end HypersurfaceComplement

/-! ### Cauchy--Fujiwara Root Disk Bound and Sharp Repairs -/

section RootBound

/-- The Cauchy--Fujiwara root radius `2 * max_{i < d} ‖f.coeff i / f.coeff d‖ ^ (1 / (d - i))`
for `d ≥ 1` (and `0` for `d = 0`). -/
@[expose] noncomputable def rojasRootRadius (d : ℕ) (f : ℂ[X]) : ℝ :=
  if h : 0 < d then
    2 * (Finset.range d).sup' (Finset.nonempty_range_iff.mpr h.ne') fun i ↦
      ‖f.coeff i / f.coeff d‖ ^ ((1 : ℝ) / ((d - i : ℕ) : ℝ))
  else 0

/-- Definitional unfolding of `rojasRootRadius`. -/
theorem rojasRootRadius_def (d : ℕ) (f : ℂ[X]) :
    rojasRootRadius d f =
      if h : 0 < d then
        2 * (Finset.range d).sup' (Finset.nonempty_range_iff.mpr h.ne') fun i ↦
          ‖f.coeff i / f.coeff d‖ ^ ((1 : ℝ) / ((d - i : ℕ) : ℝ))
      else 0 := rfl

/-- Unfolding `rojasRootRadius d f` when `0 < d`. -/
theorem rojasRootRadius_of_pos {d : ℕ} (hd : 0 < d) (f : ℂ[X]) :
    rojasRootRadius d f =
      2 * (Finset.range d).sup' (Finset.nonempty_range_iff.mpr hd.ne') fun i ↦
        ‖f.coeff i / f.coeff d‖ ^ ((1 : ℝ) / ((d - i : ℕ) : ℝ)) := by
  rw [rojasRootRadius_def]
  split_ifs
  rfl

/-- At degree `0`, `rojasRootRadius 0 f` equals `0`. -/
@[simp]
theorem rojasRootRadius_zero (f : ℂ[X]) : rojasRootRadius 0 f = 0 := by
  rw [rojasRootRadius_def]
  split_ifs with h
  · exact absurd h (lt_irrefl 0)
  · rfl

/-- `rojasRootRadius d f` is always nonnegative. -/
@[simp]
theorem rojasRootRadius_nonneg (d : ℕ) (f : ℂ[X]) : 0 ≤ rojasRootRadius d f := by
  by_cases hd : 0 < d
  · rw [rojasRootRadius_of_pos hd]
    have h0 : 0 ∈ Finset.range d := Finset.mem_range.mpr hd
    let g : ℕ → ℝ := fun i ↦ ‖f.coeff i / f.coeff d‖ ^ ((1 : ℝ) / ((d - i : ℕ) : ℝ))
    have hle : g 0 ≤ (Finset.range d).sup' (Finset.nonempty_range_iff.mpr hd.ne') g :=
      Finset.le_sup' g h0
    have hterm : 0 ≤ g 0 := Real.rpow_nonneg (norm_nonneg _) _
    exact mul_nonneg (by norm_num) (hterm.trans hle)
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    simp [hd0]

/-- For a pure monomial `c * X ^ d`, the Cauchy--Fujiwara radius vanishes. -/
@[simp]
theorem rojasRootRadius_C_mul_X_pow {d : ℕ} (hd : 0 < d) (c : ℂ) :
    rojasRootRadius d (Polynomial.C c * Polynomial.X ^ d) = 0 := by
  rw [rojasRootRadius_of_pos hd]
  let p : ℂ[X] := Polynomial.C c * Polynomial.X ^ d
  let g : ℕ → ℝ := fun i ↦ ‖p.coeff i / p.coeff d‖ ^ ((1 : ℝ) / ((d - i : ℕ) : ℝ))
  have hzero : (Finset.range d).sup' (Finset.nonempty_range_iff.mpr hd.ne') g = 0 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i hi ↦ ?_
      have hid : i < d := Finset.mem_range.mp hi
      have hcoeff : p.coeff i = 0 := by simp [p, hid.ne]
      have hpos : (0 : ℝ) < (1 : ℝ) / ((d - i : ℕ) : ℝ) := by
        positivity [show 0 < d - i from Nat.sub_pos_of_lt hid]
      dsimp [g]
      rw [hcoeff, zero_div, norm_zero, Real.zero_rpow hpos.ne']
    · have h0 : 0 ∈ Finset.range d := Finset.mem_range.mpr hd
      exact le_trans (Real.rpow_nonneg (norm_nonneg _) _) (Finset.le_sup' g h0)
  change 2 * (Finset.range d).sup' (Finset.nonempty_range_iff.mpr hd.ne') g = 0
  rw [hzero, mul_zero]

/-- For `X ^ d` with `d ≥ 1`, the Cauchy--Fujiwara radius equals `0`. -/
@[simp]
theorem rojasRootRadius_X_pow {d : ℕ} (hd : 0 < d) :
    rojasRootRadius d (Polynomial.X ^ d : ℂ[X]) = 0 := by
  rw [← one_mul (Polynomial.X ^ d : ℂ[X]), ← Polynomial.C_1]
  exact rojasRootRadius_C_mul_X_pow hd 1

/-- When `d ≥ 1` and `f.coeff d ≠ 0`, `rojasRootRadius d f > 0` if and only if at least one
coefficient of index `i < d` is nonzero. -/
theorem rojasRootRadius_pos_iff {d : ℕ} (hd : 0 < d) {f : ℂ[X]} (hfd : f.coeff d ≠ 0) :
    0 < rojasRootRadius d f ↔ ∃ i < d, f.coeff i ≠ 0 := by
  rw [rojasRootRadius_of_pos hd]
  have hmul :
      0 < 2 * (Finset.range d).sup' (Finset.nonempty_range_iff.mpr hd.ne') (fun i ↦
          ‖f.coeff i / f.coeff d‖ ^ ((1 : ℝ) / ((d - i : ℕ) : ℝ))) ↔
        0 < (Finset.range d).sup' (Finset.nonempty_range_iff.mpr hd.ne') (fun i ↦
          ‖f.coeff i / f.coeff d‖ ^ ((1 : ℝ) / ((d - i : ℕ) : ℝ))) :=
    mul_pos_iff_of_pos_left (by norm_num)
  rw [hmul, Finset.lt_sup'_iff]
  constructor
  · rintro ⟨i, hi, hpos⟩
    have hid : i < d := Finset.mem_range.mp hi
    refine ⟨i, hid, fun hci ↦ ?_⟩
    have hexp : (0 : ℝ) < (1 : ℝ) / ((d - i : ℕ) : ℝ) := by
      positivity [show 0 < d - i from Nat.sub_pos_of_lt hid]
    rw [hci, zero_div, norm_zero, Real.zero_rpow hexp.ne'] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨i, hid, hci⟩
    refine ⟨i, Finset.mem_range.mpr hid, ?_⟩
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (div_ne_zero hci hfd)) _

/-- Explicit counterexample to the literal open-disk statement of the Cauchy--Fujiwara bound:
for every `d ≥ 1`, `X ^ d` has degree `d` and root `0`, while `rojasRootRadius d (X ^ d) = 0`,
so `0` does not belong to `Metric.ball 0 (rojasRootRadius d (X ^ d))`. -/
theorem not_mem_ball_rojasRootRadius_X_pow {d : ℕ} (hd : 0 < d) :
    (Polynomial.X ^ d : ℂ[X]).natDegree = d ∧
      (Polynomial.X ^ d : ℂ[X]).IsRoot 0 ∧
      rojasRootRadius d (Polynomial.X ^ d : ℂ[X]) = 0 ∧
      (0 : ℂ) ∉ Metric.ball (0 : ℂ) (rojasRootRadius d (Polynomial.X ^ d : ℂ[X])) := by
  refine ⟨Polynomial.natDegree_X_pow d, ?_, rojasRootRadius_X_pow hd, ?_⟩
  · simp [Polynomial.IsRoot, zero_pow hd.ne']
  · simp [rojasRootRadius_X_pow hd]

/-- Core Cauchy--Fujiwara inequality: when `0 < rojasRootRadius d f` and `f.natDegree ≤ d` with
`f.coeff d ≠ 0`, every complex root `ζ` of `f` satisfies `‖ζ‖ < rojasRootRadius d f`. -/
theorem norm_lt_rojasRootRadius_of_isRoot_of_pos_of_le {d : ℕ} (hd : 0 < d) {f : ℂ[X]}
    (hdeg : f.natDegree ≤ d) (hfd : f.coeff d ≠ 0) (hr : 0 < rojasRootRadius d f)
    {ζ : ℂ} (hζ : f.IsRoot ζ) :
    ‖ζ‖ < rojasRootRadius d f := by
  let C : ℝ := (Finset.range d).sup' (Finset.nonempty_range_iff.mpr hd.ne') fun i ↦
    ‖f.coeff i / f.coeff d‖ ^ ((1 : ℝ) / ((d - i : ℕ) : ℝ))
  have hrad : rojasRootRadius d f = 2 * C := rojasRootRadius_of_pos hd f
  have hC_pos : 0 < C := by
    rw [hrad] at hr
    linarith
  by_contra hnot
  push Not at hnot
  have h2C : 2 * C ≤ ‖ζ‖ := by rwa [← hrad]
  let r : ℝ := ‖ζ‖ / C
  have hr2 : 2 ≤ r := (le_div_iff₀ hC_pos).mpr h2C
  have heval_sum : f.eval ζ = ∑ i ∈ Finset.range (d + 1), f.coeff i * ζ ^ i := by
    rw [← Nat.succ_eq_add_one]
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) ζ
  have hsplit : ∑ i ∈ Finset.range (d + 1), f.coeff i * ζ ^ i =
      (∑ i ∈ Finset.range d, f.coeff i * ζ ^ i) + f.coeff d * ζ ^ d :=
    Finset.sum_range_succ _ d
  have hzd : ζ ^ d = -∑ i ∈ Finset.range d, (f.coeff i / f.coeff d) * ζ ^ i := by
    have h0 : (∑ i ∈ Finset.range d, f.coeff i * ζ ^ i) + f.coeff d * ζ ^ d = 0 := by
      rw [← hsplit, ← heval_sum]
      exact hζ
    have h1 : f.coeff d * ζ ^ d = -∑ i ∈ Finset.range d, f.coeff i * ζ ^ i :=
      eq_neg_of_add_eq_zero_right h0
    apply mul_left_cancel₀ hfd
    rw [h1, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hfd]
  have hnorm_zd : ‖ζ‖ ^ d ≤ ∑ i ∈ Finset.range d, ‖f.coeff i / f.coeff d‖ * ‖ζ‖ ^ i := by
    calc ‖ζ‖ ^ d = ‖ζ ^ d‖ := (norm_pow ζ d).symm
      _ = ‖-∑ i ∈ Finset.range d, (f.coeff i / f.coeff d) * ζ ^ i‖ := by rw [hzd]
      _ = ‖∑ i ∈ Finset.range d, (f.coeff i / f.coeff d) * ζ ^ i‖ := norm_neg _
      _ ≤ ∑ i ∈ Finset.range d, ‖(f.coeff i / f.coeff d) * ζ ^ i‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range d, ‖f.coeff i / f.coeff d‖ * ‖ζ‖ ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, norm_pow]
  have hterm_le (i : ℕ) (hi : i ∈ Finset.range d) :
      ‖f.coeff i / f.coeff d‖ ≤ C ^ (d - i) := by
    have hid : i < d := Finset.mem_range.mp hi
    have hsub_pos : 0 < d - i := Nat.sub_pos_of_lt hid
    have hsup : ‖f.coeff i / f.coeff d‖ ^ ((1 : ℝ) / ((d - i : ℕ) : ℝ)) ≤ C :=
      Finset.le_sup' (fun j ↦ ‖f.coeff j / f.coeff d‖ ^ ((1 : ℝ) / ((d - j : ℕ) : ℝ))) hi
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hsup (d - i)
    have hleft : (‖f.coeff i / f.coeff d‖ ^ ((1 : ℝ) / ((d - i : ℕ) : ℝ))) ^ (d - i) =
        ‖f.coeff i / f.coeff d‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hsub_pos.ne'), Real.rpow_one]
    rwa [hleft] at hpow
  have hnorm_C : ‖ζ‖ ^ d ≤ ∑ i ∈ Finset.range d, C ^ (d - i) * ‖ζ‖ ^ i := by
    refine hnorm_zd.trans (Finset.sum_le_sum fun i hi ↦ ?_)
    exact mul_le_mul_of_nonneg_right (hterm_le i hi) (pow_nonneg (norm_nonneg _) i)
  have hCd_pos : 0 < C ^ d := pow_pos hC_pos d
  have hr_sum : r ^ d ≤ ∑ i ∈ Finset.range d, r ^ i := by
    have hdiv := div_le_div_of_nonneg_right hnorm_C hCd_pos.le
    rw [← div_pow] at hdiv
    simp_rw [div_eq_mul_inv, Finset.sum_mul] at hdiv
    refine hdiv.trans_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hid : i ≤ d := (Finset.mem_range.mp hi).le
    have hCd_split : C ^ d = C ^ (d - i) * C ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hid]
    rw [← div_eq_mul_inv, hCd_split, mul_div_mul_left _ _ (pow_pos hC_pos (d - i)).ne', ← div_pow]
  have hS_nonneg : 0 ≤ ∑ i ∈ Finset.range d, r ^ i :=
    Finset.sum_nonneg fun i _ ↦ pow_nonneg (by linarith) i
  have hgeom : (∑ i ∈ Finset.range d, r ^ i) * (r - 1) = r ^ d - 1 := geom_sum_mul r d
  have hr_sub : 1 ≤ r - 1 := by linarith
  have hmul_le : ∑ i ∈ Finset.range d, r ^ i ≤ (∑ i ∈ Finset.range d, r ^ i) * (r - 1) :=
    le_mul_of_one_le_right hS_nonneg hr_sub
  linarith

/-- If `f : ℂ[X]` has degree `d ≥ 1` and `0 < rojasRootRadius d f`, then all complex roots of
`f` lie in the open disk of radius `rojasRootRadius d f` centered at `0`. -/
theorem norm_lt_rojasRootRadius_of_isRoot_of_pos {d : ℕ} (hd : 0 < d) {f : ℂ[X]}
    (hdeg : f.natDegree = d) (hr : 0 < rojasRootRadius d f) {ζ : ℂ} (hζ : f.IsRoot ζ) :
    ‖ζ‖ < rojasRootRadius d f := by
  have hfd : f.coeff d ≠ 0 := by
    have hnat_pos : 0 < f.natDegree := by rw [hdeg]; exact hd
    have hne : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hnat_pos
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne
  exact norm_lt_rojasRootRadius_of_isRoot_of_pos_of_le hd hdeg.le hfd hr hζ

/-- Every complex root of a polynomial `f` of degree `d ≥ 1` having at least one nonzero lower
coefficient lies in the open disk of radius `rojasRootRadius d f` centered at `0`. -/
theorem mem_ball_rojasRootRadius_of_exists_coeff_ne_zero {d : ℕ} (hd : 0 < d) {f : ℂ[X]}
    (hdeg : f.natDegree = d) (hi : ∃ i < d, f.coeff i ≠ 0) {ζ : ℂ} (hζ : f.IsRoot ζ) :
    ζ ∈ Metric.ball (0 : ℂ) (rojasRootRadius d f) := by
  have hfd : f.coeff d ≠ 0 := by
    have hnat_pos : 0 < f.natDegree := by rw [hdeg]; exact hd
    have hne : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hnat_pos
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne
  have hr : 0 < rojasRootRadius d f := (rojasRootRadius_pos_iff hd hfd).mpr hi
  simpa [Metric.mem_ball, dist_zero_right] using
    norm_lt_rojasRootRadius_of_isRoot_of_pos hd hdeg hr hζ

/-- Every nonzero complex root of a polynomial `f` of degree `d ≥ 1` lies strictly inside the open
disk of radius `rojasRootRadius d f` centered at `0`. -/
theorem norm_lt_rojasRootRadius_of_isRoot_of_ne_zero {d : ℕ} (hd : 0 < d) {f : ℂ[X]}
    (hdeg : f.natDegree = d) {ζ : ℂ} (hζ : f.IsRoot ζ) (hζ0 : ζ ≠ 0) :
    ‖ζ‖ < rojasRootRadius d f := by
  have hfd : f.coeff d ≠ 0 := by
    have hnat_pos : 0 < f.natDegree := by rw [hdeg]; exact hd
    have hne : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hnat_pos
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne
  by_cases hi : ∃ i < d, f.coeff i ≠ 0
  · exact norm_lt_rojasRootRadius_of_isRoot_of_pos hd hdeg ((rojasRootRadius_pos_iff hd hfd).mpr hi)
      hζ
  · push Not at hi
    have heval : f.eval ζ = f.coeff d * ζ ^ d := by
      have hev : f.eval ζ = ∑ i ∈ Finset.range (d + 1), f.coeff i * ζ ^ i := by
        rw [← Nat.succ_eq_add_one]
        exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg.le) ζ
      rw [hev, Finset.sum_range_succ]
      have hsum0 : ∑ i ∈ Finset.range d, f.coeff i * ζ ^ i = 0 :=
        Finset.sum_eq_zero fun i hmem ↦ by simp [hi i (Finset.mem_range.mp hmem)]
      rw [hsum0, zero_add]
    have hz : f.coeff d * ζ ^ d = 0 := by
      rw [← heval]
      exact hζ
    rcases mul_eq_zero.mp hz with h0 | h0
    · exact absurd h0 hfd
    · exact absurd (eq_zero_of_pow_eq_zero h0) hζ0

/-- Unconditional sharp repair of the Cauchy--Fujiwara bound: for every polynomial `f` of degree
`d ≥ 1`, every complex root `ζ` of `f` satisfies `‖ζ‖ ≤ rojasRootRadius d f`. -/
theorem norm_le_rojasRootRadius_of_isRoot {d : ℕ} (hd : 0 < d) {f : ℂ[X]}
    (hdeg : f.natDegree = d) {ζ : ℂ} (hζ : f.IsRoot ζ) :
    ‖ζ‖ ≤ rojasRootRadius d f := by
  by_cases hζ0 : ζ = 0
  · subst hζ0
    simp
  · exact (norm_lt_rojasRootRadius_of_isRoot_of_ne_zero hd hdeg hζ hζ0).le

/-- Every complex root of a polynomial `f` of degree `d ≥ 1` lies in the closed disk of radius
`rojasRootRadius d f` centered at `0`. -/
theorem mem_closedBall_rojasRootRadius_of_isRoot {d : ℕ} (hd : 0 < d) {f : ℂ[X]}
    (hdeg : f.natDegree = d) {ζ : ℂ} (hζ : f.IsRoot ζ) :
    ζ ∈ Metric.closedBall (0 : ℂ) (rojasRootRadius d f) := by
  simpa [Metric.mem_closedBall, dist_zero_right] using norm_le_rojasRootRadius_of_isRoot hd hdeg hζ

/-- Uniform bound on `rojasRootRadius d f` when `‖f.coeff d‖ ≥ m > 0` and
`‖f.coeff i‖ ≤ M` for all `i < d`. -/
theorem rojasRootRadius_le_two_mul_max {d : ℕ} (hd : 0 < d) {f : ℂ[X]} {M m : ℝ}
    (hM : 0 ≤ M) (hm : 0 < m) (hcoeff_d : m ≤ ‖f.coeff d‖)
    (hcoeff_lt : ∀ i < d, ‖f.coeff i‖ ≤ M) :
    rojasRootRadius d f ≤ 2 * max 1 (M / m) := by
  rw [rojasRootRadius_of_pos hd]
  refine mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun i hi ↦ ?_) (by norm_num)
  have hid : i < d := Finset.mem_range.mp hi
  have hdiv : ‖f.coeff i / f.coeff d‖ ≤ M / m := by
    rw [norm_div]
    exact div_le_div₀ hM (hcoeff_lt i hid) hm hcoeff_d
  have hsub_ge : (1 : ℕ) ≤ d - i := Nat.sub_pos_of_lt hid
  have hexp_pos : (0 : ℝ) < (1 : ℝ) / ((d - i : ℕ) : ℝ) := by positivity
  have hexp_le : (1 : ℝ) / ((d - i : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hsub_ge)]
    exact_mod_cast hsub_ge
  have hpow1 : ‖f.coeff i / f.coeff d‖ ^ ((1 : ℝ) / ((d - i : ℕ) : ℝ)) ≤
      (M / m) ^ ((1 : ℝ) / ((d - i : ℕ) : ℝ)) :=
    Real.rpow_le_rpow (norm_nonneg _) hdiv hexp_pos.le
  refine hpow1.trans ?_
  by_cases hMm : M / m ≤ 1
  · calc (M / m) ^ ((1 : ℝ) / ((d - i : ℕ) : ℝ)) ≤ (1 : ℝ) ^ ((1 : ℝ) / ((d - i : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (div_nonneg hM hm.le) hMm hexp_pos.le
      _ = 1 := Real.one_rpow _
      _ ≤ max 1 (M / m) := le_max_left 1 (M / m)
  · push Not at hMm
    calc (M / m) ^ ((1 : ℝ) / ((d - i : ℕ) : ℝ)) ≤ (M / m) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hMm.le hexp_le
      _ = M / m := Real.rpow_one _
      _ ≤ max 1 (M / m) := le_max_right 1 (M / m)

/-- Uniform open-disk bound for every complex root of a polynomial of degree `≤ d` whose leading
`d`-th coefficient has norm `≥ m > 0` and whose lower coefficients have norm `≤ M`. -/
theorem norm_lt_two_mul_max_of_isRoot {d : ℕ} (hd : 0 < d) {f : ℂ[X]} (hdeg : f.natDegree ≤ d)
    {M m : ℝ} (hM : 0 ≤ M) (hm : 0 < m) (hcoeff_d : m ≤ ‖f.coeff d‖)
    (hcoeff_lt : ∀ i < d, ‖f.coeff i‖ ≤ M) {ζ : ℂ} (hζ : f.IsRoot ζ) :
    ‖ζ‖ < 2 * max 1 (M / m) := by
  have hfd : f.coeff d ≠ 0 := norm_pos_iff.mp (hm.trans_le hcoeff_d)
  have hdeg_eq : f.natDegree = d := le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero hfd)
  have hrad_le : rojasRootRadius d f ≤ 2 * max 1 (M / m) :=
    rojasRootRadius_le_two_mul_max hd hM hm hcoeff_d hcoeff_lt
  by_cases hζ0 : ζ = 0
  · subst hζ0
    have hpos : (0 : ℝ) < 2 * max 1 (M / m) :=
      mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (le_max_left 1 (M / m)))
    simp [hpos]
  · exact (norm_lt_rojasRootRadius_of_isRoot_of_ne_zero hd hdeg_eq hζ hζ0).trans_le hrad_le

end RootBound

/-! ### The Extreme Value Theorem -/

section ExtremeValueTheorem

/-- The Extreme Value Theorem on a proper metric space: a continuous real-valued function on a
nonempty closed bounded set attains its infimum and supremum and has bounded range. -/
theorem extreme_value_theorem_proper {E : Type*} [MetricSpace E] [ProperSpace E] {S : Set E}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_bd : Bornology.IsBounded S)
    (f : S → ℝ) (hf : Continuous f) :
    ∃ a₁ a₂ : S, f a₁ = sInf (Set.range f) ∧ f a₂ = sSup (Set.range f) ∧
      (∀ x : S, f a₁ ≤ f x ∧ f x ≤ f a₂) ∧ Bornology.IsBounded (Set.range f) := by
  have hK : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bd⟩
  have : CompactSpace S := isCompact_iff_compactSpace.mp hK
  have : Nonempty S := hS_ne.to_subtype
  obtain ⟨a₁, -, ha₁⟩ := IsCompact.exists_isMinOn isCompact_univ Set.univ_nonempty hf.continuousOn
  obtain ⟨a₂, -, ha₂⟩ := IsCompact.exists_isMaxOn isCompact_univ Set.univ_nonempty hf.continuousOn
  have hmin : ∀ x : S, f a₁ ≤ f x := fun x ↦ ha₁ (mem_univ x)
  have hmax : ∀ x : S, f x ≤ f a₂ := fun x ↦ ha₂ (mem_univ x)
  have hbd : Bornology.IsBounded (Set.range f) := (isCompact_range hf).isBounded
  refine ⟨a₁, a₂, ?_, ?_, fun x ↦ ⟨hmin x, hmax x⟩, hbd⟩
  · apply le_antisymm
    · exact le_csInf (Set.range_nonempty f) (by rintro y ⟨x, rfl⟩; exact hmin x)
    · exact csInf_le ⟨f a₁, by rintro y ⟨x, rfl⟩; exact hmin x⟩ ⟨a₁, rfl⟩
  · apply le_antisymm
    · exact le_csSup ⟨f a₂, by rintro y ⟨x, rfl⟩; exact hmax x⟩ ⟨a₂, rfl⟩
    · exact csSup_le (Set.range_nonempty f) (by rintro y ⟨x, rfl⟩; exact hmax x)

/-- The Extreme Value Theorem on `ℝ^N`: a continuous real-valued function on a nonempty closed
bounded subset `S ⊆ ℝ^N` attains its infimum and supremum and is bounded. -/
theorem extreme_value_theorem {N : ℕ} {S : Set (Fin N → ℝ)} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_bd : Bornology.IsBounded S) (f : S → ℝ) (hf : Continuous f) :
    ∃ a₁ a₂ : S, f a₁ = sInf (Set.range f) ∧ f a₂ = sSup (Set.range f) ∧
      (∀ x : S, f a₁ ≤ f x ∧ f x ≤ f a₂) ∧ Bornology.IsBounded (Set.range f) :=
  extreme_value_theorem_proper hS_ne hS_closed hS_bd f hf

/-- `ContinuousOn` form of the Extreme Value Theorem on a proper metric space. -/
theorem extreme_value_theorem_on_proper {E : Type*} [MetricSpace E] [ProperSpace E] {S : Set E}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_bd : Bornology.IsBounded S)
    {f : E → ℝ} (hf : ContinuousOn f S) :
    ∃ a₁ ∈ S, ∃ a₂ ∈ S, f a₁ = sInf (f '' S) ∧ f a₂ = sSup (f '' S) ∧
      (∀ x ∈ S, f a₁ ≤ f x ∧ f x ≤ f a₂) ∧ Bornology.IsBounded (f '' S) := by
  have hK : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bd⟩
  obtain ⟨a₁, ha₁S, hmin⟩ := hK.exists_isMinOn hS_ne hf
  obtain ⟨a₂, ha₂S, hmax⟩ := hK.exists_isMaxOn hS_ne hf
  have hbd : Bornology.IsBounded (f '' S) := (hK.image_of_continuousOn hf).isBounded
  refine ⟨a₁, ha₁S, a₂, ha₂S, ?_, ?_, fun x hx ↦ ⟨hmin hx, hmax hx⟩, hbd⟩
  · apply le_antisymm
    · exact le_csInf (hS_ne.image f) (by rintro y ⟨x, hx, rfl⟩; exact hmin hx)
    · exact csInf_le ⟨f a₁, by rintro y ⟨x, hx, rfl⟩; exact hmin hx⟩ ⟨a₁, ha₁S, rfl⟩
  · apply le_antisymm
    · exact le_csSup ⟨f a₂, by rintro y ⟨x, hx, rfl⟩; exact hmax hx⟩ ⟨a₂, ha₂S, rfl⟩
    · exact csSup_le (hS_ne.image f) (by rintro y ⟨x, hx, rfl⟩; exact hmax hx)

/-- `ContinuousOn` form of the Extreme Value Theorem on `ℝ^N`. -/
theorem extreme_value_theorem_on {N : ℕ} {S : Set (Fin N → ℝ)} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_bd : Bornology.IsBounded S) {f : (Fin N → ℝ) → ℝ}
    (hf : ContinuousOn f S) :
    ∃ a₁ ∈ S, ∃ a₂ ∈ S, f a₁ = sInf (f '' S) ∧ f a₂ = sSup (f '' S) ∧
      (∀ x ∈ S, f a₁ ≤ f x ∧ f x ≤ f a₂) ∧ Bornology.IsBounded (f '' S) :=
  extreme_value_theorem_on_proper hS_ne hS_closed hS_bd hf

/-- Extreme Value Theorem specialized to `[0, 1] ⊂ ℝ`. -/
theorem extreme_value_theorem_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ∃ a₁ ∈ Icc (0 : ℝ) 1, ∃ a₂ ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1, f a₁ ≤ f t ∧ f t ≤ f a₂ := by
  obtain ⟨a₁, ha₁, a₂, ha₂, _, _, hbounds, _⟩ := extreme_value_theorem_on_proper
    ⟨0, by norm_num⟩ isClosed_Icc (Metric.isBounded_Icc 0 1) hf
  exact ⟨a₁, ha₁, a₂, ha₂, hbounds⟩

/-- Explicit counterexample showing that nonemptiness of `S` cannot be omitted from the Extreme
Value Theorem: `S = ∅ ⊆ ℝ^N` is closed and bounded and `f : S → ℝ := fun _ ↦ 0` is continuous,
yet there exist no `a₁ a₂ : S` attaining `sInf (Set.range f)` and `sSup (Set.range f)`. -/
theorem not_exists_extreme_values_empty (N : ℕ) :
    let S : Set (Fin N → ℝ) := ∅
    let f : S → ℝ := fun _ ↦ 0
    IsClosed S ∧ Bornology.IsBounded S ∧ Continuous f ∧
      ¬ ∃ a₁ a₂ : S, f a₁ = sInf (Set.range f) ∧ f a₂ = sSup (Set.range f) :=
  ⟨isClosed_empty, Bornology.isBounded_empty, continuous_const, fun ⟨a₁, _⟩ ↦ a₁.2⟩

end ExtremeValueTheorem

/-! ### The Implicit Function Theorem and Real-Parameter Analytic Root Branches -/

section ImplicitFunctionTheorem

/-- Helper to shrink eventual analyticity, equation vanishing, and local equivalence along
`𝓝 t₀` and `𝓝 (t₀, x₀)` to concrete open metric balls `Metric.ball t₀ r` and `Metric.ball x₀ δ`. -/
private theorem shrink_analytic_implicit_branch {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] {G : E × F → F} {t₀ : E} {x₀ : F} {χ : E → F}
    (hχ : AnalyticAt 𝕜 χ t₀) (hχ0 : χ t₀ = x₀)
    (hsol : ∀ᶠ t in 𝓝 t₀, G (t, χ t) = 0)
    (huniq : ∀ᶠ v in 𝓝 (t₀, x₀), G v = 0 ↔ χ v.1 = v.2) :
    ∃ r > (0 : ℝ), ∃ δ > (0 : ℝ),
      AnalyticOnNhd 𝕜 χ (Metric.ball t₀ r) ∧ χ t₀ = x₀ ∧
      (∀ t ∈ Metric.ball t₀ r, G (t, χ t) = 0) ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ x ∈ Metric.ball x₀ δ, G (t, x) = 0 ↔ x = χ t) := by
  have han_nhds : {t | AnalyticAt 𝕜 χ t} ∈ 𝓝 t₀ := (isOpen_analyticAt 𝕜 χ).mem_nhds hχ
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp han_nhds
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hsol
  have huniq_mem : {v : E × F | G v = 0 ↔ χ v.1 = v.2} ∈ 𝓝 t₀ ×ˢ 𝓝 x₀ := by
    rwa [← nhds_prod_eq]
  rw [(Metric.nhds_basis_ball.prod Metric.nhds_basis_ball).mem_iff] at huniq_mem
  obtain ⟨⟨r₃, δ⟩, ⟨hr₃, hδ⟩, huniq_ball⟩ := huniq_mem
  let r : ℝ := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  refine ⟨r, hr, δ, hδ, ?_, hχ0, ?_, ?_⟩
  · intro t ht
    exact hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) ht)
  · intro t ht
    exact hr₂_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) ht)
  · intro t ht x hx
    have ht₃ : t ∈ Metric.ball t₀ r₃ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) ht
    have hiff := huniq_ball (Set.mk_mem_prod ht₃ hx)
    simpa [eq_comm] using hiff

/-- Local complex-analytic Implicit Function Theorem: if `G : ℂ × ℂ → ℂ` is analytic at `(t₀, x₀)`
with `G (t₀, x₀) = 0` and nonzero `x`-derivative at `(t₀, x₀)`, then on an open disk
`Metric.ball t₀ r` (`r > 0`) there is an analytic branch `χ : ℂ → ℂ` solving `G (t, χ t) = 0` with
`χ t₀ = x₀`, uniquely characterizing solutions in `Metric.ball t₀ r × Metric.ball x₀ δ`. -/
theorem complex_implicit_function_theorem_at {G : ℂ × ℂ → ℂ} {t₀ x₀ : ℂ}
    (hG : AnalyticAt ℂ G (t₀, x₀)) (h0 : G (t₀, x₀) = 0)
    (hderiv : deriv (fun x ↦ G (t₀, x)) x₀ ≠ 0) :
    ∃ r > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ χ : ℂ → ℂ,
      AnalyticOnNhd ℂ χ (Metric.ball t₀ r) ∧ χ t₀ = x₀ ∧
      (∀ t ∈ Metric.ball t₀ r, G (t, χ t) = 0) ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ x ∈ Metric.ball x₀ δ, G (t, x) = 0 ↔ x = χ t) := by
  obtain ⟨χ, hχ, hχ0, hsol, huniq⟩ := hG.exists_analyticAt_eventually_eq_zero_iff h0 hderiv
  obtain ⟨r, hr, δ, hδ, han, hval, hzero, hloc⟩ :=
    shrink_analytic_implicit_branch hχ hχ0 hsol huniq
  exact ⟨r, hr, δ, hδ, χ, han, hval, hzero, hloc⟩

/-- Global complex-analytic Implicit Function Theorem: if `G : ℂ × ℂ → ℂ` is analytic everywhere on
`ℂ × ℂ` with `G (t₀, x₀) = 0` and nonzero `x`-derivative at `(t₀, x₀)`, then there exist `r > 0`,
`δ > 0`, and an analytic branch `χ` on the open disk `Metric.ball t₀ r` solving `G (t, χ t) = 0`
with `χ t₀ = x₀` and local uniqueness on `Metric.ball x₀ δ`. -/
theorem complex_implicit_function_theorem {G : ℂ × ℂ → ℂ} (hG : AnalyticOnNhd ℂ G univ)
    {t₀ x₀ : ℂ} (h0 : G (t₀, x₀) = 0) (hderiv : deriv (fun x ↦ G (t₀, x)) x₀ ≠ 0) :
    ∃ r > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ χ : ℂ → ℂ,
      AnalyticOnNhd ℂ χ (Metric.ball t₀ r) ∧ χ t₀ = x₀ ∧
      (∀ t ∈ Metric.ball t₀ r, G (t, χ t) = 0) ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ x ∈ Metric.ball x₀ δ, G (t, x) = 0 ↔ x = χ t) :=
  complex_implicit_function_theorem_at (hG (t₀, x₀) (mem_univ _)) h0 hderiv

/-- Real-parameter complex-variable analytic Implicit Function Theorem: if `G : ℝ × ℂ → ℂ` is
real-analytic at `(t₀, x₀)` with `G (t₀, x₀) = 0` and complex `x`-derivative `dG ≠ 0`, then there
exist `ε > 0`, `δ > 0`, and a real-analytic function `χ : ℝ → ℂ` on `Metric.ball t₀ ε` with
`χ t₀ = x₀`, `G (t, χ t) = 0` on `Metric.ball t₀ ε`, and local uniqueness on `Metric.ball x₀ δ`. -/
theorem real_complex_implicit_function_theorem_at {G : ℝ × ℂ → ℂ} {t₀ : ℝ} {x₀ : ℂ}
    (hG : AnalyticAt ℝ G (t₀, x₀)) (h0 : G (t₀, x₀) = 0) {dG : ℂ}
    (hderiv : HasDerivAt (fun x : ℂ ↦ G (t₀, x)) dG x₀) (hdG : dG ≠ 0) :
    ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ χ : ℝ → ℂ,
      AnalyticOnNhd ℝ χ (Metric.ball t₀ ε) ∧ χ t₀ = x₀ ∧
      (∀ t ∈ Metric.ball t₀ ε, G (t, χ t) = 0) ∧
      (∀ t ∈ Metric.ball t₀ ε, ∀ x ∈ Metric.ball x₀ δ, G (t, x) = 0 ↔ x = χ t) := by
  have dfu : HasStrictFDerivAt G (fderiv ℝ G (t₀, x₀)) (t₀, x₀) := hG.hasStrictFDerivAt
  have hpartial_fderiv :
      HasFDerivAt (fun x : ℂ ↦ G (t₀, x)) (fderiv ℝ G (t₀, x₀) ∘L .inr ℝ ℝ ℂ) x₀ :=
    hG.differentiableAt.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right t₀ x₀)
  have hderiv_C : HasFDerivAt (fun x : ℂ ↦ G (t₀, x))
      (ContinuousLinearMap.toSpanSingleton ℂ dG) x₀ :=
    hderiv.hasFDerivAt
  have hderiv_R : HasFDerivAt (fun x : ℂ ↦ G (t₀, x))
      ((ContinuousLinearMap.toSpanSingleton ℂ dG).restrictScalars ℝ) x₀ :=
    hderiv_C.restrictScalars ℝ
  have hpartial_eq :
      fderiv ℝ G (t₀, x₀) ∘L .inr ℝ ℝ ℂ =
        (ContinuousLinearMap.toSpanSingleton ℂ dG).restrictScalars ℝ :=
    hpartial_fderiv.unique hderiv_R
  let Lℂ : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 dG hdG)
  let L : ℂ ≃L[ℝ] ℂ := Lℂ.restrictScalars ℝ
  have hL_eq : (L : ℂ →L[ℝ] ℂ) = fderiv ℝ G (t₀, x₀) ∘L .inr ℝ ℝ ℂ := by
    rw [hpartial_eq]
    ext z
    simp [L, Lℂ, smul_eq_mul, mul_comm]
  have if₂u : (fderiv ℝ G (t₀, x₀) ∘L .inr ℝ ℝ ℂ).IsInvertible := ⟨L, hL_eq⟩
  let χ : ℝ → ℂ := dfu.implicitFunctionOfProdDomain if₂u
  have hχ : AnalyticAt ℝ χ t₀ := dfu.analyticAt_implicitFunctionOfProdDomain if₂u hG
  have hχ0 : χ t₀ = x₀ := eq_of_tendsto_nhds (dfu.tendsto_implicitFunctionOfProdDomain if₂u)
  have hsol : ∀ᶠ t in 𝓝 t₀, G (t, χ t) = 0 := by
    simpa [h0] using dfu.eventually_apply_implicitFunctionOfProdDomain if₂u
  have huniq : ∀ᶠ v in 𝓝 (t₀, x₀), G v = 0 ↔ χ v.1 = v.2 := by
    simpa [h0, eq_comm] using dfu.eventually_apply_eq_iff_implicitFunctionOfProdDomain if₂u
  obtain ⟨ε, hε, δ, hδ, han, hval, hzero, hloc⟩ :=
    shrink_analytic_implicit_branch hχ hχ0 hsol huniq
  exact ⟨ε, hε, δ, hδ, χ, han, hval, hzero, hloc⟩

/-- Real-analyticity of `(t, z) ↦ ∑ k : Fin (d + 1), ϕ t k * z ^ k` on `ℝ × ℂ` when `ϕ` is
real-analytic at `t₀`. -/
theorem analyticAt_polySum {d : ℕ} {ϕ : ℝ → (Fin (d + 1) → ℂ)} {t₀ : ℝ}
    (hϕ : AnalyticAt ℝ ϕ t₀) (z₀ : ℂ) :
    AnalyticAt ℝ (fun p : ℝ × ℂ ↦ ∑ k : Fin (d + 1), ϕ p.1 k * p.2 ^ (k : ℕ)) (t₀, z₀) := by
  refine Finset.analyticAt_fun_sum _ fun k _ ↦ ?_
  have hcoeff : AnalyticAt ℝ (fun p : ℝ × ℂ ↦ ϕ p.1 k) (t₀, z₀) :=
    ((analyticAt_pi_iff.mp hϕ) k).comp_of_eq analyticAt_fst rfl
  have hpow : AnalyticAt ℝ (fun p : ℝ × ℂ ↦ p.2 ^ (k : ℕ)) (t₀, z₀) :=
    ((analyticAt_id (𝕜 := ℂ) (z := z₀)).pow (k : ℕ)).restrictScalars.comp_of_eq analyticAt_snd rfl
  exact hcoeff.mul hpow

/-- Real-parameter polynomial root branch lemma: if `ϕ : ℝ → (Fin (d + 1) → ℂ)` is real-analytic
at `t₀` and `ζ` is a simple root of `∑ k, ϕ t₀ k * z ^ k` (meaning the sum vanishes and its
derivative with respect to `z` at `ζ` is nonzero), then on a neighborhood `Metric.ball t₀ ε`
there exists a real-analytic root branch `χ : ℝ → ℂ` with `χ t₀ = ζ` that uniquely captures all
roots near `(t₀, ζ)`. -/
theorem exists_analyticOnNhd_poly_root_branch {d : ℕ} {ϕ : ℝ → (Fin (d + 1) → ℂ)} {t₀ : ℝ}
    {ζ : ℂ} (hϕ : AnalyticAt ℝ ϕ t₀)
    (hroot : (∑ k : Fin (d + 1), ϕ t₀ k * ζ ^ (k : ℕ)) = 0)
    (hderiv : (∑ k : Fin (d + 1), ϕ t₀ k * (k : ℂ) * ζ ^ ((k : ℕ) - 1)) ≠ 0) :
    ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ χ : ℝ → ℂ,
      AnalyticOnNhd ℝ χ (Metric.ball t₀ ε) ∧ χ t₀ = ζ ∧
      (∀ t ∈ Metric.ball t₀ ε, (∑ k : Fin (d + 1), ϕ t k * χ t ^ (k : ℕ)) = 0) ∧
      (∀ t ∈ Metric.ball t₀ ε, ∀ z ∈ Metric.ball ζ δ,
        (∑ k : Fin (d + 1), ϕ t k * z ^ (k : ℕ)) = 0 ↔ z = χ t) := by
  let G : ℝ × ℂ → ℂ := fun p ↦ ∑ k : Fin (d + 1), ϕ p.1 k * p.2 ^ (k : ℕ)
  have hG : AnalyticAt ℝ G (t₀, ζ) := analyticAt_polySum hϕ ζ
  have hhasDeriv : HasDerivAt (fun x : ℂ ↦ G (t₀, x))
      (∑ k : Fin (d + 1), ϕ t₀ k * (k : ℂ) * ζ ^ ((k : ℕ) - 1)) ζ := by
    have hpoly := (polyOfCoeffs d (ϕ t₀)).hasDerivAt ζ
    simpa [G, eval_polyOfCoeffs, eval_derivative_polyOfCoeffs] using hpoly
  exact real_complex_implicit_function_theorem_at hG hroot hhasDeriv hderiv

/-- Polynomial-form variant of `exists_analyticOnNhd_poly_root_branch` phrased via
`polyOfCoeffs`. -/
theorem exists_analyticOnNhd_polyOfCoeffs_root_branch {d : ℕ} {ϕ : ℝ → (Fin (d + 1) → ℂ)}
    {t₀ : ℝ} {ζ : ℂ} (hϕ : AnalyticAt ℝ ϕ t₀) (hroot : (polyOfCoeffs d (ϕ t₀)).IsRoot ζ)
    (hderiv : (polyOfCoeffs d (ϕ t₀)).derivative.eval ζ ≠ 0) :
    ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ χ : ℝ → ℂ,
      AnalyticOnNhd ℝ χ (Metric.ball t₀ ε) ∧ χ t₀ = ζ ∧
      (∀ t ∈ Metric.ball t₀ ε, (polyOfCoeffs d (ϕ t)).IsRoot (χ t)) ∧
      (∀ t ∈ Metric.ball t₀ ε, ∀ z ∈ Metric.ball ζ δ,
        (polyOfCoeffs d (ϕ t)).IsRoot z ↔ z = χ t) := by
  rw [Polynomial.IsRoot, eval_polyOfCoeffs] at hroot
  rw [eval_derivative_polyOfCoeffs] at hderiv
  simpa only [Polynomial.IsRoot, eval_polyOfCoeffs] using
    exists_analyticOnNhd_poly_root_branch hϕ hroot hderiv

end ImplicitFunctionTheorem

end Papers.arxiv_2406_12198
