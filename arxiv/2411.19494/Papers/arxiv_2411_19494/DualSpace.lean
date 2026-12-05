module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "Differential geometry of
   curves in dual space", arXiv:2411.19494, https://arxiv.org/abs/2411.19494. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.OpenInterval
public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import Mathlib.Analysis.Normed.Algebra.DualNumber

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Within
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dual Euclidean Space and Arc-Length Reparametrization of Dual Curves

This module formalizes the algebraic, analytic, and differential-geometric foundations of curves
of a real variable in $n$-dimensional dual Euclidean space $\mathbb{D}^n$, corresponding to
Sections 1 and 2 (up to the straight-line characterization) of Rafael López,
*Differential geometry of curves in dual space* (`arXiv:2411.19494`).

1. **Canonical dual Euclidean space $\mathbb{D}^n$**: modeled as `DualSpace n := Fin n → ℝ[ε]`
   over Mathlib's `DualNumber ℝ`, with continuous $\mathbb{R}$-linear equivalence `dualSpaceEquiv`
   to `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`, projections `realPartVec`,
   `dualPartVec`, `realPartCurve`, `dualPartCurve`, higher-derivative component formulas, and
   $3$-dimensional dual cross-product differentiation rules.
2. **Dual bilinear inner product, dual modulus, and Study line representation**: `dualInner`,
   `dualNorm`, positive-real-part square-root uniqueness, and Study's dual-vector line model
   `studyLineVec` in $\mathbb{R}^3$.
3. **Open intervals and smooth diffeomorphisms**: `Real.IsOpenInterval` (imported from
   `PaperLib.Analysis.Real.OpenInterval`), four-case interval classification, and explicit
   orientation-preserving $C^\infty$ diffeomorphisms `ℝ ≃ I`.
4. **Arc-length reparametrization, examples, normalization, and dual straight lines**:
   `IsArcLengthDualCurveOn`, existence of $C^k$ arc-length reparametrizations, benchmark curves in
   $\mathbb{D}^3$, `IsNormalizedDualCurveOn`, `dualTangent`, and characterization of arc-length
   dual curves with $\gamma'' = 0$ as dual straight lines, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_19494.DualSpace`, `Papers.arxiv_2411_19494.dualVec`,
  `Papers.arxiv_2411_19494.realPartVec`, `Papers.arxiv_2411_19494.dualPartVec`,
  `Papers.arxiv_2411_19494.dualSpaceEquiv`, `Papers.arxiv_2411_19494.dualInner`,
  `Papers.arxiv_2411_19494.dualNorm`, `Papers.arxiv_2411_19494.studyLineVec`.
- `Papers.arxiv_2411_19494.openInterval_exists_Ioo_subset`,
  `Papers.arxiv_2411_19494.openInterval_eq_of_hasDerivAt_zero`,
  `Papers.arxiv_2411_19494.openInterval_eq_cases`,
  `Papers.arxiv_2411_19494.openInterval_exists_contDiff_diffeo_univ`.
- `Papers.arxiv_2411_19494.IsArcLengthDualCurveOn`,
  `Papers.arxiv_2411_19494.exists_arcLength_reparam`,
  `Papers.arxiv_2411_19494.arcLength_reparam_imp_regular_and_orthog`.
- `Papers.arxiv_2411_19494.example1aCurve`, `Papers.arxiv_2411_19494.example1bCurve`,
  `Papers.arxiv_2411_19494.example2Curve`, `Papers.arxiv_2411_19494.IsNormalizedDualCurveOn`,
  `Papers.arxiv_2411_19494.dualTangent`,
  `Papers.arxiv_2411_19494.deriv_deriv_eq_zero_iff_eq_dualLine`.

## Source correspondence

- Section 1 (`arXiv:2411.19494v1`, `curves-dual-space.tex`, lines 128–132): `DualSpace`,
  `dualVec`, `dualInner`, `studyLineVec`, `studyLineVec_add_smul`, `inner_studyLineVec_moment`,
  `dualInner_studyLineVec_self`.
- Section 2 (`arXiv:2411.19494v1`, `curves-dual-space.tex`, lines 171–226):
  `IsArcLengthDualCurveOn`, `exists_arcLength_reparam`, `example1aCurve`,
  `example1bCurve`, `example2Curve`, `IsNormalizedDualCurveOn`, `dualTangent`,
  `deriv_deriv_eq_zero_iff_eq_dualLine`.

## Formalization Notes

In `curves-dual-space.tex` line 131 (`arXiv:2411.19494v1`), the display formula for the bilinear
extension of the Euclidean inner product prints $\langle a_1, b_1\rangle$ instead of
$\langle a_1, a_2\rangle$ in the real part; `dualInner` implements the bilinear extension stated on
line 130 and used on line 174 (see `README.md#formalization-notes`).
-/

public section

open Filter InnerProductGeometry Matrix MeasureTheory Set Topology WithLp
open scoped ContDiff DualNumber EuclideanSpace Interval Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_19494

/-! ### 1. Canonical Dual Euclidean Space $\mathbb{D}^n$ -/

/-- Canonical $n$-dimensional dual Euclidean space $\mathbb{D}^n = (\mathbb{R}[\varepsilon])^n$,
modeled as functions `Fin n → DualNumber ℝ`. -/
abbrev DualSpace (n : ℕ) : Type := Fin n → DualNumber ℝ

/-- Combines real and dual Euclidean vectors $a, b \in \mathbb{R}^n$ into
$a + \varepsilon b \in \mathbb{D}^n$. -/
noncomputable def dualVec {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) : DualSpace n :=
  fun i ↦ TrivSqZeroExt.inl (a.ofLp i) + TrivSqZeroExt.inr (b.ofLp i)

/-- Real Euclidean part $\alpha \in \mathbb{R}^n$ of $w = \alpha + \varepsilon \beta \in
\mathbb{D}^n$. -/
noncomputable def realPartVec {n : ℕ} (w : DualSpace n) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 (fun i ↦ (w i).fst)

/-- Dual Euclidean part $\beta \in \mathbb{R}^n$ of $w = \alpha + \varepsilon \beta \in
\mathbb{D}^n$. -/
noncomputable def dualPartVec {n : ℕ} (w : DualSpace n) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 (fun i ↦ (w i).snd)

lemma dualVec_def {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    dualVec a b = fun i ↦ TrivSqZeroExt.inl (a.ofLp i) + TrivSqZeroExt.inr (b.ofLp i) := by rfl

@[simp, grind =] lemma dualVec_apply {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    dualVec a b i = TrivSqZeroExt.inl (a.ofLp i) + TrivSqZeroExt.inr (b.ofLp i) := by rfl

@[grind =] lemma fst_dualVec_apply {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (dualVec a b i).fst = a.ofLp i := by simp [dualVec_apply]

@[grind =] lemma snd_dualVec_apply {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (dualVec a b i).snd = b.ofLp i := by simp [dualVec_apply]

lemma realPartVec_def {n : ℕ} (w : DualSpace n) :
    realPartVec w = toLp 2 (fun i ↦ (w i).fst) := by rfl

@[simp, grind =] lemma ofLp_realPartVec {n : ℕ} (w : DualSpace n) (i : Fin n) :
    (realPartVec w).ofLp i = (w i).fst := by rfl

lemma dualPartVec_def {n : ℕ} (w : DualSpace n) :
    dualPartVec w = toLp 2 (fun i ↦ (w i).snd) := by rfl

@[simp, grind =] lemma ofLp_dualPartVec {n : ℕ} (w : DualSpace n) (i : Fin n) :
    (dualPartVec w).ofLp i = (w i).snd := by rfl

@[simp, grind =] theorem realPartVec_dualVec {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    realPartVec (dualVec a b) = a := by ext i; simp

@[simp, grind =] theorem dualPartVec_dualVec {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    dualPartVec (dualVec a b) = b := by ext i; simp

@[simp, grind =] theorem dualVec_realPartVec_dualPartVec {n : ℕ} (w : DualSpace n) :
    dualVec (realPartVec w) (dualPartVec w) = w := by ext i <;> simp

theorem dualSpace_ext {n : ℕ} {u v : DualSpace n}
    (h1 : realPartVec u = realPartVec v) (h2 : dualPartVec u = dualPartVec v) : u = v := by
  rw [← dualVec_realPartVec_dualPartVec u, ← dualVec_realPartVec_dualPartVec v, h1, h2]

@[simp, grind =] theorem dualVec_zero_zero {n : ℕ} :
    dualVec (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by ext i <;> simp

@[simp, grind =] theorem dualVec_add {n : ℕ} (a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin n)) :
    dualVec a₁ b₁ + dualVec a₂ b₂ = dualVec (a₁ + a₂) (b₁ + b₂) := by ext i <;> simp

@[simp, grind =] theorem dualVec_sub {n : ℕ} (a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin n)) :
    dualVec a₁ b₁ - dualVec a₂ b₂ = dualVec (a₁ - a₂) (b₁ - b₂) := by ext i <;> simp

@[simp, grind =] theorem dualVec_neg {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    -dualVec a b = dualVec (-a) (-b) := by ext i <;> simp

@[simp, grind =] theorem dualVec_real_smul {n : ℕ} (c : ℝ) (a b : EuclideanSpace ℝ (Fin n)) :
    c • dualVec a b = dualVec (c • a) (c • b) := by ext i <;> simp

/-- Dual-number scalar multiplication on `dualVec`:
$(x + \varepsilon y)(a + \varepsilon b) = x a + \varepsilon(x b + y a)$. -/
@[simp, grind =] theorem dualVec_dual_smul {n : ℕ} (z : DualNumber ℝ)
    (a b : EuclideanSpace ℝ (Fin n)) :
    z • dualVec a b = dualVec (z.fst • a) (z.fst • b + z.snd • a) := by
  ext i
  · simp [smul_eq_mul]
  · rw [Pi.smul_apply, smul_eq_mul, DualNumber.snd_mul]; simp

@[simp, grind =] theorem dualVec_eq_iff {n : ℕ} {a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin n)} :
    dualVec a₁ b₁ = dualVec a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg realPartVec h, by simpa using congrArg dualPartVec h⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩

@[simp, grind =] theorem dualVec_eq_zero_iff {n : ℕ} {a b : EuclideanSpace ℝ (Fin n)} :
    dualVec a b = 0 ↔ a = 0 ∧ b = 0 := by rw [← dualVec_zero_zero, dualVec_eq_iff]

@[simp, grind =] theorem realPartVec_zero {n : ℕ} : realPartVec (0 : DualSpace n) = 0 := by
  ext i; simp

@[simp, grind =] theorem dualPartVec_zero {n : ℕ} : dualPartVec (0 : DualSpace n) = 0 := by
  ext i; simp

@[simp, grind =] theorem realPartVec_add {n : ℕ} (u v : DualSpace n) :
    realPartVec (u + v) = realPartVec u + realPartVec v := by ext i; simp

@[simp, grind =] theorem dualPartVec_add {n : ℕ} (u v : DualSpace n) :
    dualPartVec (u + v) = dualPartVec u + dualPartVec v := by ext i; simp

@[simp, grind =] theorem realPartVec_sub {n : ℕ} (u v : DualSpace n) :
    realPartVec (u - v) = realPartVec u - realPartVec v := by ext i; simp

@[simp, grind =] theorem dualPartVec_sub {n : ℕ} (u v : DualSpace n) :
    dualPartVec (u - v) = dualPartVec u - dualPartVec v := by ext i; simp

@[simp, grind =] theorem realPartVec_neg {n : ℕ} (u : DualSpace n) :
    realPartVec (-u) = -realPartVec u := by ext i; simp

@[simp, grind =] theorem dualPartVec_neg {n : ℕ} (u : DualSpace n) :
    dualPartVec (-u) = -dualPartVec u := by ext i; simp

@[simp, grind =] theorem realPartVec_real_smul {n : ℕ} (c : ℝ) (u : DualSpace n) :
    realPartVec (c • u) = c • realPartVec u := by ext i; simp

@[simp, grind =] theorem dualPartVec_real_smul {n : ℕ} (c : ℝ) (u : DualSpace n) :
    dualPartVec (c • u) = c • dualPartVec u := by ext i; simp

private noncomputable def dualNumberEquivProd : (ℝ × ℝ) ≃L[ℝ] DualNumber ℝ where
  toFun p := TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
  invFun z := (z.fst, z.snd)
  map_add' p q := by ext <;> simp
  map_smul' c p := by ext <;> simp
  left_inv p := by ext <;> simp
  right_inv z := by ext <;> simp
  continuous_toFun :=
    (TrivSqZeroExt.continuous_inl.comp continuous_fst).add
      (TrivSqZeroExt.continuous_inr.comp continuous_snd)
  continuous_invFun := TrivSqZeroExt.continuous_fst.prodMk TrivSqZeroExt.continuous_snd

/-- Continuous $\mathbb{R}$-linear equivalence identifying
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` with `DualSpace n` via
$(a, b) \mapsto a + \varepsilon b$. -/
noncomputable def dualSpaceEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] DualSpace n where
  toFun p := dualVec p.1 p.2
  invFun w := (realPartVec w, dualPartVec w)
  map_add' p q := by simp
  map_smul' c p := by simp
  left_inv p := by simp
  right_inv w := by simp
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (p.1.ofLp i, p.2.ofLp i) :=
      ((PiLp.continuous_apply 2 _ i).comp continuous_fst).prodMk
        ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
    exact dualNumberEquivProd.continuous.comp h1
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
        (dualNumberEquivProd.symm.continuous.comp (continuous_apply i)).fst
    · exact (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
        (dualNumberEquivProd.symm.continuous.comp (continuous_apply i)).snd

@[simp, grind =] theorem dualSpaceEquiv_apply {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    dualSpaceEquiv n p = dualVec p.1 p.2 := by rfl

@[simp, grind =] theorem dualSpaceEquiv_symm_apply {n : ℕ} (w : DualSpace n) :
    (dualSpaceEquiv n).symm w = (realPartVec w, dualPartVec w) := by rfl

private noncomputable def realPartCLM (n : ℕ) : DualSpace n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).comp
    (dualSpaceEquiv n).symm.toContinuousLinearMap

private noncomputable def dualPartCLM (n : ℕ) : DualSpace n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).comp
    (dualSpaceEquiv n).symm.toContinuousLinearMap

@[simp] private lemma realPartCLM_apply {n : ℕ} (w : DualSpace n) :
    realPartCLM n w = realPartVec w := by rfl

@[simp] private lemma dualPartCLM_apply {n : ℕ} (w : DualSpace n) :
    dualPartCLM n w = dualPartVec w := by rfl

/-- Real-part curve $\alpha : \mathbb{R} \to \mathbb{R}^n$ of $\gamma : \mathbb{R} \to
\mathbb{D}^n$. -/
noncomputable def realPartCurve {n : ℕ} (γ : ℝ → DualSpace n) (s : ℝ) :
    EuclideanSpace ℝ (Fin n) := realPartVec (γ s)

/-- Dual-part curve $\beta : \mathbb{R} \to \mathbb{R}^n$ of $\gamma : \mathbb{R} \to
\mathbb{D}^n$. -/
noncomputable def dualPartCurve {n : ℕ} (γ : ℝ → DualSpace n) (s : ℝ) :
    EuclideanSpace ℝ (Fin n) := dualPartVec (γ s)

lemma realPartCurve_def {n : ℕ} (γ : ℝ → DualSpace n) (s : ℝ) :
    realPartCurve γ s = realPartVec (γ s) := by rfl

lemma dualPartCurve_def {n : ℕ} (γ : ℝ → DualSpace n) (s : ℝ) :
    dualPartCurve γ s = dualPartVec (γ s) := by rfl

@[simp] theorem realPartCurve_dualVec_apply {n : ℕ} (α β : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    realPartCurve (fun s ↦ dualVec (α s) (β s)) t = α t := by simp [realPartCurve_def]

@[simp] theorem dualPartCurve_dualVec_apply {n : ℕ} (α β : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    dualPartCurve (fun s ↦ dualVec (α s) (β s)) t = β t := by simp [dualPartCurve_def]

@[simp] theorem realPartCurve_dualVec {n : ℕ} (α β : ℝ → EuclideanSpace ℝ (Fin n)) :
    realPartCurve (fun t ↦ dualVec (α t) (β t)) = α := by ext t i; simp [realPartCurve_def]

@[simp] theorem dualPartCurve_dualVec {n : ℕ} (α β : ℝ → EuclideanSpace ℝ (Fin n)) :
    dualPartCurve (fun t ↦ dualVec (α t) (β t)) = β := by ext t i; simp [dualPartCurve_def]

@[simp] theorem dualVec_realPartCurve_dualPartCurve {n : ℕ} (γ : ℝ → DualSpace n) (s : ℝ) :
    dualVec (realPartCurve γ s) (dualPartCurve γ s) = γ s :=
  dualVec_realPartVec_dualPartVec (γ s)

/-- Derivative equivalence for $s \mapsto \alpha(s) + \varepsilon\beta(s)$ at $t$. -/
theorem hasDerivAt_dualVec_iff {n : ℕ} {α β : ℝ → EuclideanSpace ℝ (Fin n)}
    {α' β' : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    HasDerivAt (fun s ↦ dualVec (α s) (β s)) (dualVec α' β') t ↔
      HasDerivAt α α' t ∧ HasDerivAt β β' t := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hα, hβ⟩ ↦ ?_⟩
  · simpa [Function.comp_def] using (realPartCLM n).hasFDerivAt.comp_hasDerivAt t h
  · simpa [Function.comp_def] using (dualPartCLM n).hasFDerivAt.comp_hasDerivAt t h
  · simpa [Function.comp_def] using
      (dualSpaceEquiv n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (HasDerivAt.prodMk hα hβ)

theorem differentiableAt_dualVec_iff {n : ℕ} {α β : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    DifferentiableAt ℝ (fun s ↦ dualVec (α s) (β s)) t ↔
      DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ β t := by
  refine ⟨fun h ↦ ?_, fun ⟨hα, hβ⟩ ↦
    (hasDerivAt_dualVec_iff.mpr ⟨hα.hasDerivAt, hβ.hasDerivAt⟩).differentiableAt⟩
  have hw' := h.hasDerivAt
  rw [← dualVec_realPartVec_dualPartVec (deriv _ t), hasDerivAt_dualVec_iff] at hw'
  exact ⟨hw'.1.differentiableAt, hw'.2.differentiableAt⟩

theorem differentiableAt_dualCurve_iff {n : ℕ} {γ : ℝ → DualSpace n} {t : ℝ} :
    DifferentiableAt ℝ γ t ↔
      DifferentiableAt ℝ (realPartCurve γ) t ∧ DifferentiableAt ℝ (dualPartCurve γ) t := by
  conv_lhs => rw [show γ = fun s ↦ dualVec (realPartCurve γ s) (dualPartCurve γ s) from
    funext fun s ↦ (dualVec_realPartCurve_dualPartCurve γ s).symm]
  exact differentiableAt_dualVec_iff

theorem contDiffAt_dualVec_iff {n : ℕ} {k : WithTop ℕ∞}
    {α β : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    ContDiffAt ℝ k (fun s ↦ dualVec (α s) (β s)) t ↔
      ContDiffAt ℝ k α t ∧ ContDiffAt ℝ k β t := by
  have heq : (fun s ↦ dualVec (α s) (β s)) = (dualSpaceEquiv n) ∘ (fun s ↦ (α s, β s)) :=
    funext fun s ↦ (dualSpaceEquiv_apply (α s, β s)).symm
  rw [heq, (dualSpaceEquiv n).comp_contDiffAt_iff]
  exact ⟨fun h ↦ ⟨contDiff_fst.contDiffAt.comp t h, contDiff_snd.contDiffAt.comp t h⟩,
    fun ⟨hα, hβ⟩ ↦ hα.prodMk hβ⟩

theorem contDiffOn_dualVec_iff {n : ℕ} {k : WithTop ℕ∞}
    {α β : ℝ → EuclideanSpace ℝ (Fin n)} {s : Set ℝ} :
    ContDiffOn ℝ k (fun t ↦ dualVec (α t) (β t)) s ↔
      ContDiffOn ℝ k α s ∧ ContDiffOn ℝ k β s := by
  have heq : (fun t ↦ dualVec (α t) (β t)) = (dualSpaceEquiv n) ∘ (fun t ↦ (α t, β t)) :=
    funext fun t ↦ (dualSpaceEquiv_apply (α t, β t)).symm
  rw [heq, (dualSpaceEquiv n).comp_contDiffOn_iff]
  exact ⟨fun h ↦ ⟨contDiff_fst.comp_contDiffOn h, contDiff_snd.comp_contDiffOn h⟩,
    fun ⟨hα, hβ⟩ ↦ hα.prodMk hβ⟩

theorem contDiff_dualVec_iff {n : ℕ} {k : WithTop ℕ∞}
    {α β : ℝ → EuclideanSpace ℝ (Fin n)} :
    ContDiff ℝ k (fun t ↦ dualVec (α t) (β t)) ↔ ContDiff ℝ k α ∧ ContDiff ℝ k β := by
  simp only [← contDiffOn_univ, contDiffOn_dualVec_iff]

theorem contDiffOn_realPartCurve {n : ℕ} {k : WithTop ℕ∞} {γ : ℝ → DualSpace n} {s : Set ℝ}
    (hγ : ContDiffOn ℝ k γ s) : ContDiffOn ℝ k (realPartCurve γ) s := by
  rw [show γ = fun t ↦ dualVec (realPartCurve γ t) (dualPartCurve γ t) from
    funext fun t ↦ (dualVec_realPartCurve_dualPartCurve γ t).symm, contDiffOn_dualVec_iff] at hγ
  exact hγ.1

theorem contDiffOn_dualPartCurve {n : ℕ} {k : WithTop ℕ∞} {γ : ℝ → DualSpace n} {s : Set ℝ}
    (hγ : ContDiffOn ℝ k γ s) : ContDiffOn ℝ k (dualPartCurve γ) s := by
  rw [show γ = fun t ↦ dualVec (realPartCurve γ t) (dualPartCurve γ t) from
    funext fun t ↦ (dualVec_realPartCurve_dualPartCurve γ t).symm, contDiffOn_dualVec_iff] at hγ
  exact hγ.2

theorem deriv_dualVec {n : ℕ} {α β : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hβ : DifferentiableAt ℝ β t) :
    deriv (fun s ↦ dualVec (α s) (β s)) t = dualVec (deriv α t) (deriv β t) :=
  (hasDerivAt_dualVec_iff.mpr ⟨hα.hasDerivAt, hβ.hasDerivAt⟩).deriv

theorem deriv_realPartCurve {n : ℕ} {γ : ℝ → DualSpace n} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    deriv (realPartCurve γ) t = realPartVec (deriv γ t) := by
  have heq : γ = fun s ↦ dualVec (realPartCurve γ s) (dualPartCurve γ s) :=
    funext fun s ↦ (dualVec_realPartCurve_dualPartCurve γ s).symm
  have hw : HasDerivAt (fun s ↦ dualVec (realPartCurve γ s) (dualPartCurve γ s))
      (dualVec (realPartVec (deriv γ t)) (dualPartVec (deriv γ t))) t := by
    rw [← heq, dualVec_realPartVec_dualPartVec]; exact hγ.hasDerivAt
  exact (hasDerivAt_dualVec_iff.mp hw).1.deriv

theorem deriv_dualPartCurve {n : ℕ} {γ : ℝ → DualSpace n} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    deriv (dualPartCurve γ) t = dualPartVec (deriv γ t) := by
  have heq : γ = fun s ↦ dualVec (realPartCurve γ s) (dualPartCurve γ s) :=
    funext fun s ↦ (dualVec_realPartCurve_dualPartCurve γ s).symm
  have hw : HasDerivAt (fun s ↦ dualVec (realPartCurve γ s) (dualPartCurve γ s))
      (dualVec (realPartVec (deriv γ t)) (dualPartVec (deriv γ t))) t := by
    rw [← heq, dualVec_realPartVec_dualPartVec]; exact hγ.hasDerivAt
  exact (hasDerivAt_dualVec_iff.mp hw).2.deriv

theorem deriv_eq_dualVec {n : ℕ} {γ : ℝ → DualSpace n} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    deriv γ t = dualVec (deriv (realPartCurve γ) t) (deriv (dualPartCurve γ) t) := by
  rw [deriv_realPartCurve hγ, deriv_dualPartCurve hγ, dualVec_realPartVec_dualPartVec]

theorem deriv2_eq_dualVec {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {t : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (ht : t ∈ I) :
    deriv (deriv γ) t =
      dualVec (deriv (deriv (realPartCurve γ)) t) (deriv (deriv (dualPartCurve γ)) t) := by
  have hd_diff : DifferentiableAt ℝ (deriv γ) t :=
    ((hγ.deriv_of_isOpen hI (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (hI.mem_nhds ht)
  have h1 : realPartCurve (deriv γ) =ᶠ[𝓝 t] deriv (realPartCurve γ) := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact (deriv_realPartCurve ((hγ.differentiableOn (by norm_num)).differentiableAt
      (hI.mem_nhds hs))).symm
  have h2 : dualPartCurve (deriv γ) =ᶠ[𝓝 t] deriv (dualPartCurve γ) := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact (deriv_dualPartCurve ((hγ.differentiableOn (by norm_num)).differentiableAt
      (hI.mem_nhds hs))).symm
  rw [deriv_eq_dualVec hd_diff, h1.deriv_eq, h2.deriv_eq]

theorem deriv3_eq_dualVec {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} {t : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 3 γ I) (ht : t ∈ I) :
    deriv (deriv (deriv γ)) t =
      dualVec (deriv (deriv (deriv (realPartCurve γ))) t)
        (deriv (deriv (deriv (dualPartCurve γ))) t) := by
  have hd1 : ContDiffOn ℝ 2 (deriv γ) I := hγ.deriv_of_isOpen hI (by norm_num)
  have h1 : realPartCurve (deriv γ) =ᶠ[𝓝 t] deriv (realPartCurve γ) := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact (deriv_realPartCurve ((hγ.differentiableOn (by norm_num)).differentiableAt
      (hI.mem_nhds hs))).symm
  have h2 : dualPartCurve (deriv γ) =ᶠ[𝓝 t] deriv (dualPartCurve γ) := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact (deriv_dualPartCurve ((hγ.differentiableOn (by norm_num)).differentiableAt
      (hI.mem_nhds hs))).symm
  rw [deriv2_eq_dualVec hI hd1 ht, h1.deriv.deriv_eq, h2.deriv.deriv_eq]

/-- Cross product in `DualSpace 3` expressed in real and dual Euclidean parts. -/
@[simp, grind =]
theorem crossProduct_dualVec (a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin 3)) :
    dualVec a₁ b₁ ⨯₃ dualVec a₂ b₂ =
      dualVec (cross3 a₁ a₂) (cross3 a₁ b₂ + cross3 b₁ a₂) := by
  ext i
  · fin_cases i <;> simp [cross_apply, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  · fin_cases i <;>
      simp [cross_apply, cross3_apply_zero, cross3_apply_one, cross3_apply_two] <;> ring

/-- Leibniz differentiation rule for the $3$-dimensional dual cross product `⨯₃`. -/
theorem hasDerivAt_dualCross3 {u v : ℝ → DualSpace 3} {u' v' : DualSpace 3} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ u s ⨯₃ v s) (u' ⨯₃ v t + u t ⨯₃ v') t := by
  have hu' : HasDerivAt (fun s ↦ dualVec (realPartCurve u s) (dualPartCurve u s))
      (dualVec (realPartVec u') (dualPartVec u')) t := by
    simpa [realPartCurve_def, dualPartCurve_def] using hu
  have hv' : HasDerivAt (fun s ↦ dualVec (realPartCurve v s) (dualPartCurve v s))
      (dualVec (realPartVec v') (dualPartVec v')) t := by
    simpa [realPartCurve_def, dualPartCurve_def] using hv
  rw [hasDerivAt_dualVec_iff] at hu' hv'
  have h := hasDerivAt_dualVec_iff.mpr ⟨hasDerivAt_cross3 hu'.1 hv'.1,
    (hasDerivAt_cross3 hu'.1 hv'.2).add (hasDerivAt_cross3 hu'.2 hv'.1)⟩
  have hfun : (fun s ↦ u s ⨯₃ v s) = fun s ↦
      dualVec (cross3 (realPartCurve u s) (realPartCurve v s))
        (cross3 (realPartCurve u s) (dualPartCurve v s) +
          cross3 (dualPartCurve u s) (realPartCurve v s)) := by
    funext s
    conv_lhs => rw [← dualVec_realPartCurve_dualPartCurve u s,
      ← dualVec_realPartCurve_dualPartCurve v s, crossProduct_dualVec]
  have hval : u' ⨯₃ v t + u t ⨯₃ v' =
      dualVec (cross3 (realPartVec u') (realPartCurve v t) +
          cross3 (realPartCurve u t) (realPartVec v'))
        ((cross3 (realPartVec u') (dualPartCurve v t) +
            cross3 (realPartCurve u t) (dualPartVec v')) +
          (cross3 (dualPartVec u') (realPartCurve v t) +
            cross3 (dualPartCurve u t) (realPartVec v'))) := by
    conv_lhs =>
      rw [← dualVec_realPartVec_dualPartVec u', ← dualVec_realPartCurve_dualPartCurve v t,
        ← dualVec_realPartCurve_dualPartCurve u t, ← dualVec_realPartVec_dualPartVec v']
    simp only [crossProduct_dualVec, dualVec_add]
    congr 1; abel
  rw [hfun, hval]; exact h

theorem deriv_dualCross3 {u v : ℝ → DualSpace 3} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    deriv (fun s ↦ u s ⨯₃ v s) t = deriv u t ⨯₃ v t + u t ⨯₃ deriv v t :=
  (hasDerivAt_dualCross3 hu.hasDerivAt hv.hasDerivAt).deriv

/-! ### 2. Dual Bilinear Inner Product, Dual Modulus & Study Line Representation -/

private lemma euclidean_inner_eq_sum {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    ⟪a, b⟫ = ∑ i : Fin n, a.ofLp i * b.ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The $\mathbb{D}$-bilinear inner product on `DualSpace n`, extending the Euclidean inner product
on $\mathbb{R}^n$: $\langle u, v \rangle = \sum_{i=1}^n u_i v_i \in \mathbb{R}[\varepsilon]$. -/
def dualInner {n : ℕ} (u v : DualSpace n) : DualNumber ℝ := u ⬝ᵥ v

lemma dualInner_def {n : ℕ} (u v : DualSpace n) : dualInner u v = u ⬝ᵥ v := by rfl

@[simp, grind =] theorem fst_dualInner {n : ℕ} (u v : DualSpace n) :
    (dualInner u v).fst = ⟪realPartVec u, realPartVec v⟫ := by
  rw [dualInner_def, dotProduct, TrivSqZeroExt.fst_sum, euclidean_inner_eq_sum]; rfl

@[simp, grind =] theorem snd_dualInner {n : ℕ} (u v : DualSpace n) :
    (dualInner u v).snd =
      ⟪realPartVec u, dualPartVec v⟫ + ⟪dualPartVec u, realPartVec v⟫ := by
  rw [dualInner_def, dotProduct, TrivSqZeroExt.snd_sum, euclidean_inner_eq_sum,
    euclidean_inner_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

@[simp, grind =] theorem dualInner_dualVec {n : ℕ} (a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin n)) :
    dualInner (dualVec a₁ b₁) (dualVec a₂ b₂) =
      TrivSqZeroExt.inl ⟪a₁, a₂⟫ + TrivSqZeroExt.inr (⟪a₁, b₂⟫ + ⟪b₁, a₂⟫) := by ext <;> simp

theorem dualInner_comm {n : ℕ} (u v : DualSpace n) : dualInner u v = dualInner v u := by
  rw [dualInner_def, dualInner_def, dotProduct_comm]

@[simp, grind =] theorem dualInner_zero_left {n : ℕ} (v : DualSpace n) :
    dualInner 0 v = 0 := by simp [dualInner_def]

@[simp, grind =] theorem dualInner_zero_right {n : ℕ} (u : DualSpace n) :
    dualInner u 0 = 0 := by simp [dualInner_def]

theorem dualInner_add_left {n : ℕ} (u₁ u₂ v : DualSpace n) :
    dualInner (u₁ + u₂) v = dualInner u₁ v + dualInner u₂ v := by
  simp [dualInner_def, add_dotProduct]

theorem dualInner_add_right {n : ℕ} (u v₁ v₂ : DualSpace n) :
    dualInner u (v₁ + v₂) = dualInner u v₁ + dualInner u v₂ := by
  simp [dualInner_def, dotProduct_add]

theorem dualInner_sub_left {n : ℕ} (u₁ u₂ v : DualSpace n) :
    dualInner (u₁ - u₂) v = dualInner u₁ v - dualInner u₂ v := by
  simp [dualInner_def, sub_dotProduct]

theorem dualInner_sub_right {n : ℕ} (u v₁ v₂ : DualSpace n) :
    dualInner u (v₁ - v₂) = dualInner u v₁ - dualInner u v₂ := by
  simp [dualInner_def, dotProduct_sub]

@[simp, grind =] theorem dualInner_neg_left {n : ℕ} (u v : DualSpace n) :
    dualInner (-u) v = -dualInner u v := by simp [dualInner_def]

@[simp, grind =] theorem dualInner_neg_right {n : ℕ} (u v : DualSpace n) :
    dualInner u (-v) = -dualInner u v := by simp [dualInner_def]

@[simp, grind =] theorem dualInner_smul_left {n : ℕ} (z : DualNumber ℝ) (u v : DualSpace n) :
    dualInner (z • u) v = z * dualInner u v := by simp [dualInner_def, smul_dotProduct]

@[simp, grind =] theorem dualInner_smul_right {n : ℕ} (z : DualNumber ℝ) (u v : DualSpace n) :
    dualInner u (z • v) = z * dualInner u v := by
  rw [dualInner_comm, dualInner_smul_left, dualInner_comm]

@[simp] theorem dualInner_real_smul_left {n : ℕ} (c : ℝ) (u v : DualSpace n) :
    dualInner (c • u) v = c • dualInner u v := by simp [dualInner_def, smul_dotProduct]

@[simp] theorem dualInner_real_smul_right {n : ℕ} (c : ℝ) (u v : DualSpace n) :
    dualInner u (c • v) = c • dualInner u v := by simp [dualInner_def, dotProduct_smul]

private theorem hasDerivAt_dualNumber_iff {f g : ℝ → ℝ} {f' g' t : ℝ} :
    HasDerivAt (fun s ↦ (TrivSqZeroExt.inl (f s) + TrivSqZeroExt.inr (g s) : DualNumber ℝ))
      (TrivSqZeroExt.inl f' + TrivSqZeroExt.inr g') t ↔
      HasDerivAt f f' t ∧ HasDerivAt g g' t := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hf, hg⟩ ↦ ?_⟩
  · simpa [Function.comp_def] using (TrivSqZeroExt.fstCLM ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  · simpa [Function.comp_def] using (TrivSqZeroExt.sndCLM ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  · have h1 : HasDerivAt (fun s ↦ (TrivSqZeroExt.inl (f s) : DualNumber ℝ))
        (TrivSqZeroExt.inl f') t := by
      simpa [Function.comp_def] using (TrivSqZeroExt.inlCLM ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf
    have h2 : HasDerivAt (fun s ↦ (TrivSqZeroExt.inr (g s) : DualNumber ℝ))
        (TrivSqZeroExt.inr g') t := by
      simpa [Function.comp_def] using (TrivSqZeroExt.inrCLM ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hg
    exact h1.add h2

/-- Leibniz differentiation rule for `dualInner`. -/
theorem hasDerivAt_dualInner {n : ℕ} {u v : ℝ → DualSpace n} {u' v' : DualSpace n} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ dualInner (u s) (v s)) (dualInner u' (v t) + dualInner (u t) v') t := by
  have hu' : HasDerivAt (fun s ↦ dualVec (realPartCurve u s) (dualPartCurve u s))
      (dualVec (realPartVec u') (dualPartVec u')) t := by
    simpa [realPartCurve_def, dualPartCurve_def] using hu
  have hv' : HasDerivAt (fun s ↦ dualVec (realPartCurve v s) (dualPartCurve v s))
      (dualVec (realPartVec v') (dualPartVec v')) t := by
    simpa [realPartCurve_def, dualPartCurve_def] using hv
  rw [hasDerivAt_dualVec_iff] at hu' hv'
  have h := hasDerivAt_dualNumber_iff.mpr ⟨hu'.1.inner ℝ hv'.1,
    (hu'.1.inner ℝ hv'.2).add (hu'.2.inner ℝ hv'.1)⟩
  have hfun : (fun s ↦ dualInner (u s) (v s)) = fun s ↦
      TrivSqZeroExt.inl ⟪realPartCurve u s, realPartCurve v s⟫ +
        TrivSqZeroExt.inr (⟪realPartCurve u s, dualPartCurve v s⟫ +
          ⟪dualPartCurve u s, realPartCurve v s⟫) := by
    funext s; ext <;> simp [realPartCurve_def, dualPartCurve_def]
  have hval : dualInner u' (v t) + dualInner (u t) v' =
      TrivSqZeroExt.inl (⟪realPartCurve u t, realPartVec v'⟫ +
          ⟪realPartVec u', realPartCurve v t⟫) +
        TrivSqZeroExt.inr
          ((⟪realPartCurve u t, dualPartVec v'⟫ + ⟪realPartVec u', dualPartCurve v t⟫) +
            (⟪dualPartCurve u t, realPartVec v'⟫ + ⟪dualPartVec u', realPartCurve v t⟫)) := by
    ext <;> simp [realPartCurve_def, dualPartCurve_def] <;> ring
  rw [hfun, hval]; exact h

/-- Dual modulus $|w| = \|a\| + \varepsilon \frac{\langle a, b\rangle}{\|a\|}$ of
$w = a + \varepsilon b \in \mathbb{D}^n$. -/
noncomputable def dualNorm {n : ℕ} (w : DualSpace n) : DualNumber ℝ :=
  TrivSqZeroExt.inl ‖realPartVec w‖ +
    TrivSqZeroExt.inr (⟪realPartVec w, dualPartVec w⟫ / ‖realPartVec w‖)

lemma dualNorm_def {n : ℕ} (w : DualSpace n) :
    dualNorm w = TrivSqZeroExt.inl ‖realPartVec w‖ +
      TrivSqZeroExt.inr (⟪realPartVec w, dualPartVec w⟫ / ‖realPartVec w‖) := by rfl

@[simp, grind =] theorem fst_dualNorm {n : ℕ} (w : DualSpace n) :
    (dualNorm w).fst = ‖realPartVec w‖ := by simp [dualNorm_def]

@[simp, grind =] theorem snd_dualNorm {n : ℕ} (w : DualSpace n) :
    (dualNorm w).snd = ⟪realPartVec w, dualPartVec w⟫ / ‖realPartVec w‖ := by simp [dualNorm_def]

@[simp, grind =] theorem dualNorm_zero {n : ℕ} : dualNorm (0 : DualSpace n) = 0 := by ext <;> simp

@[simp, grind =] theorem dualNorm_dualVec {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    dualNorm (dualVec a b) = TrivSqZeroExt.inl ‖a‖ + TrivSqZeroExt.inr (⟪a, b⟫ / ‖a‖) := by
  ext <;> simp

theorem dualNorm_sq_eq_dualInner {n : ℕ} {w : DualSpace n}
    (hw : realPartVec w ≠ 0 ∨ dualPartVec w = 0) :
    dualNorm w ^ 2 = dualInner w w := by
  rw [sq]; ext
  · simp [sq]
  · simp only [DualNumber.snd_mul, fst_dualNorm, snd_dualNorm, snd_dualInner]
    rcases hw with ha | hb
    · have hnorm : ‖realPartVec w‖ ≠ 0 := norm_ne_zero_iff.mpr ha
      rw [real_inner_comm (dualPartVec w) (realPartVec w)]; field_simp [hnorm]
    · simp [hb]

theorem dualNorm_eq_one_iff_dualInner_eq_one {n : ℕ} {w : DualSpace n} :
    dualNorm w = 1 ↔ dualInner w w = 1 := by
  have hcomm : ⟪dualPartVec w, realPartVec w⟫ = ⟪realPartVec w, dualPartVec w⟫ :=
    real_inner_comm (realPartVec w) (dualPartVec w)
  constructor
  · intro h
    have hfst : ‖realPartVec w‖ = 1 := by simpa using congrArg TrivSqZeroExt.fst h
    have hsnd : ⟪realPartVec w, dualPartVec w⟫ / ‖realPartVec w‖ = 0 := by
      simpa using congrArg TrivSqZeroExt.snd h
    rw [hfst, div_one] at hsnd; ext
    · simp [hfst]
    · rw [snd_dualInner, hcomm, hsnd, add_zero, TrivSqZeroExt.snd_one]
  · intro h
    have hfst : ⟪realPartVec w, realPartVec w⟫ = 1 := by simpa using congrArg TrivSqZeroExt.fst h
    have hsnd : ⟪realPartVec w, dualPartVec w⟫ + ⟪dualPartVec w, realPartVec w⟫ = 0 := by
      simpa using congrArg TrivSqZeroExt.snd h
    rw [hcomm] at hsnd
    have hsnd' : ⟪realPartVec w, dualPartVec w⟫ = 0 := by linarith
    have hnorm : ‖realPartVec w‖ = 1 := by
      rw [real_inner_self_eq_norm_sq] at hfst; nlinarith [norm_nonneg (realPartVec w)]
    ext <;> simp [hnorm, hsnd']

theorem isUnit_dualNorm_iff {n : ℕ} {w : DualSpace n} :
    IsUnit (dualNorm w) ↔ realPartVec w ≠ 0 := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero, fst_dualNorm, norm_ne_zero_iff]

theorem inv_dualNorm_mul {n : ℕ} {w : DualSpace n} (hw : realPartVec w ≠ 0) :
    (dualNorm w)⁻¹ * dualNorm w = 1 := TrivSqZeroExt.inv_mul_cancel (by simpa using hw)

theorem mul_inv_dualNorm {n : ℕ} {w : DualSpace n} (hw : realPartVec w ≠ 0) :
    dualNorm w * (dualNorm w)⁻¹ = 1 := TrivSqZeroExt.mul_inv_cancel (by simpa using hw)

/-- Uniqueness of square roots with positive real part in `DualNumber ℝ`. -/
theorem dualNumber_eq_of_sq_eq_of_fst_pos {z₁ z₂ : DualNumber ℝ}
    (h₁ : 0 < z₁.fst) (h₂ : 0 < z₂.fst) (hsq : z₁ ^ 2 = z₂ ^ 2) : z₁ = z₂ := by
  have hfst_sq : z₁.fst ^ 2 = z₂.fst ^ 2 := by simpa [sq] using congrArg TrivSqZeroExt.fst hsq
  have hfst : z₁.fst = z₂.fst := by nlinarith
  have hsnd : 2 * z₁.fst * z₁.snd = 2 * z₂.fst * z₂.snd := by
    have h := congrArg TrivSqZeroExt.snd hsq; simp only [sq, DualNumber.snd_mul] at h; linarith
  rw [hfst] at hsnd
  ext
  · exact hfst
  · nlinarith

private lemma hasDerivAt_euclidean_norm {n : ℕ} {a : ℝ → EuclideanSpace ℝ (Fin n)}
    {a' : EuclideanSpace ℝ (Fin n)} {s : ℝ} (ha : HasDerivAt a a' s) (hne : a s ≠ 0) :
    HasDerivAt (fun t ↦ ‖a t‖) (⟪a s, a'⟫ / ‖a s‖) s := by
  have hpos : 0 < ‖a s‖ := norm_pos_iff.mpr hne
  have hsqrt := ha.norm_sq.sqrt (pow_ne_zero 2 hpos.ne')
  rw [show (fun t ↦ √(‖a t‖ ^ 2)) = fun t ↦ ‖a t‖ from funext fun _ ↦ Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact hsqrt.congr_deriv (by field_simp [hpos.ne'])

/-- Differentiation rule for `dualNorm` at a point where `realPartVec (f s) ≠ 0`. -/
theorem hasDerivAt_dualNorm {n : ℕ} {f : ℝ → DualSpace n} {f' : DualSpace n} {s : ℝ}
    (hf : HasDerivAt f f' s) (hne : realPartVec (f s) ≠ 0) :
    HasDerivAt (fun t ↦ dualNorm (f t))
      (TrivSqZeroExt.inl (⟪realPartVec (f s), realPartVec f'⟫ / ‖realPartVec (f s)‖) +
        TrivSqZeroExt.inr
          (((⟪realPartVec f', dualPartVec (f s)⟫ + ⟪realPartVec (f s), dualPartVec f'⟫) *
              ‖realPartVec (f s)‖ -
            ⟪realPartVec (f s), dualPartVec (f s)⟫ *
              (⟪realPartVec (f s), realPartVec f'⟫ / ‖realPartVec (f s)‖)) /
            ‖realPartVec (f s)‖ ^ 2)) s := by
  have hf' : HasDerivAt (fun t ↦ dualVec (realPartCurve f t) (dualPartCurve f t))
      (dualVec (realPartVec f') (dualPartVec f')) s := by
    simpa [realPartCurve_def, dualPartCurve_def] using hf
  rw [hasDerivAt_dualVec_iff] at hf'
  have hnorm := hasDerivAt_euclidean_norm hf'.1 hne
  have hinner : HasDerivAt (fun t ↦ ⟪realPartCurve f t, dualPartCurve f t⟫)
      (⟪realPartVec f', dualPartVec (f s)⟫ + ⟪realPartVec (f s), dualPartVec f'⟫) s := by
    simpa [realPartCurve_def, dualPartCurve_def, add_comm] using hf'.1.inner ℝ hf'.2
  exact hasDerivAt_dualNumber_iff.mpr ⟨hnorm, hinner.div hnorm (norm_ne_zero_iff.mpr hne)⟩

/-- Study's dual-vector representation $v + \varepsilon(p \times v) \in \mathbb{D}^3$ of an
oriented line $L = p + \langle v \rangle$ in $\mathbb{R}^3$. -/
noncomputable def studyLineVec (p v : EuclideanSpace ℝ (Fin 3)) : DualSpace 3 :=
  dualVec v (cross3 p v)

lemma studyLineVec_def (p v : EuclideanSpace ℝ (Fin 3)) :
    studyLineVec p v = dualVec v (cross3 p v) := by rfl

@[simp, grind =] theorem studyLineVec_add_smul (p v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    studyLineVec (p + t • v) v = studyLineVec p v := by
  simp [studyLineVec_def, cross3_add_left, cross3_smul_left]

@[grind =] theorem inner_studyLineVec_moment (p v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, cross3 p v⟫ = 0 := inner_cross3_self p v

theorem dualInner_studyLineVec_self {p v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    dualInner (studyLineVec p v) (studyLineVec p v) = 1 := by
  rw [studyLineVec_def, dualInner_dualVec]
  ext <;> simp [hv, inner_cross3_self, inner_cross3_right_self]

/-! ### 3. Open Intervals & Smooth Orientation-Preserving Diffeomorphism `ℝ ≃ I` -/

theorem openInterval_exists_Ioo_subset {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    ∃ a b, a < b ∧ s₁ ∈ Set.Ioo a b ∧ s₂ ∈ Set.Ioo a b ∧ Set.Ioo a b ⊆ I := by
  obtain ⟨r₁, hr₁pos, hr₁⟩ := Metric.isOpen_iff.mp hI.isOpen (min s₁ s₂)
    (by rcases min_choice s₁ s₂ with h | h <;> rwa [h])
  obtain ⟨r₂, hr₂pos, hr₂⟩ := Metric.isOpen_iff.mp hI.isOpen (max s₁ s₂)
    (by rcases max_choice s₁ s₂ with h | h <;> rwa [h])
  refine ⟨min s₁ s₂ - r₁ / 2, max s₁ s₂ + r₂ / 2, by linarith [min_le_max (a := s₁) (b := s₂)],
    ⟨by linarith [min_le_left s₁ s₂], by linarith [le_max_left s₁ s₂]⟩,
    ⟨by linarith [min_le_right s₁ s₂], by linarith [le_max_right s₁ s₂]⟩, fun x hx ↦ ?_⟩
  have ha : min s₁ s₂ - r₁ / 2 ∈ I := hr₁ <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr₁pos)]
    linarith
  have hb : max s₁ s₂ + r₂ / 2 ∈ I := hr₂ <| by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr₂pos)]; linarith
  exact hI.ordConnected.out ha hb ⟨hx.1.le, hx.2.le⟩

theorem openInterval_eq_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : Real.IsOpenInterval I) {f : ℝ → E}
    (hf : ∀ s ∈ I, HasDerivAt f 0 s) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    f s₁ = f s₂ := by
  refine hI.convex.is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) hs₁ hs₂
  rw [fderivWithin_of_isOpen hI.isOpen hs, (hf s hs).hasFDerivAt.fderiv]; ext; simp

/-- Classification of nonempty open intervals in $\mathbb{R}$. -/
theorem openInterval_eq_cases {I : Set ℝ} (hI : Real.IsOpenInterval I) :
    I = Set.univ ∨ (∃ a, I = Set.Ioi a) ∨ (∃ b, I = Set.Iio b) ∨
      (∃ a b, a < b ∧ I = Set.Ioo a b) := by
  have hgt : ∀ x ∈ I, ∃ z ∈ I, x < z := fun x hx ↦ by
    obtain ⟨r, hrpos, hr⟩ := Metric.isOpen_iff.mp hI.isOpen x hx
    refine ⟨x + r / 2, hr ?_, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hrpos)]; linarith
  have hlt : ∀ x ∈ I, ∃ z ∈ I, z < x := fun x hx ↦ by
    obtain ⟨r, hrpos, hr⟩ := Metric.isOpen_iff.mp hI.isOpen x hx
    refine ⟨x - r / 2, hr ?_, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hrpos)]
    linarith
  let a₀ := sInf I; let b₀ := sSup I
  have hcases : I ∈ ({Icc a₀ b₀, Ico a₀ b₀, Ioc a₀ b₀, Ioo a₀ b₀,
      Ici a₀, Ioi a₀, Iic b₀, Iio b₀, univ, ∅} : Set (Set ℝ)) :=
    hI.ordConnected.isPreconnected.mem_intervals
  rcases hcases with h | h | h | h | h | h | h | h | h | h
  · obtain ⟨x₀, hx₀⟩ := hI.nonempty; have hmem : x₀ ∈ Icc a₀ b₀ := h ▸ hx₀
    obtain ⟨z, hz, _⟩ := hgt b₀ (by rw [h]; exact right_mem_Icc.mpr (le_trans hmem.1 hmem.2))
    rw [h] at hz; linarith [hz.2]
  · obtain ⟨x₀, hx₀⟩ := hI.nonempty; have hmem : x₀ ∈ Ico a₀ b₀ := h ▸ hx₀
    obtain ⟨z, hz, _⟩ := hlt a₀ (by rw [h]; exact left_mem_Ico.mpr (lt_of_le_of_lt hmem.1 hmem.2))
    rw [h] at hz; linarith [hz.1]
  · obtain ⟨x₀, hx₀⟩ := hI.nonempty; have hmem : x₀ ∈ Ioc a₀ b₀ := h ▸ hx₀
    obtain ⟨z, hz, _⟩ := hgt b₀ (by rw [h]; exact right_mem_Ioc.mpr (lt_of_lt_of_le hmem.1 hmem.2))
    rw [h] at hz; linarith [hz.2]
  · obtain ⟨x₀, hx₀⟩ := hI.nonempty; have hmem : x₀ ∈ Ioo a₀ b₀ := h ▸ hx₀
    exact Or.inr (Or.inr (Or.inr ⟨a₀, b₀, lt_trans hmem.1 hmem.2, h⟩))
  · obtain ⟨z, hz, _⟩ := hlt a₀ (by rw [h]; exact self_mem_Ici)
    rw [h] at hz; linarith [mem_Ici.mp hz]
  · exact Or.inr (Or.inl ⟨a₀, h⟩)
  · obtain ⟨z, hz, _⟩ := hgt b₀ (by rw [h]; exact self_mem_Iic)
    rw [h] at hz; linarith [mem_Iic.mp hz]
  · exact Or.inr (Or.inr (Or.inl ⟨b₀, h⟩))
  · exact Or.inl h
  · exact False.elim (hI.nonempty.ne_empty h)

/-- Explicit orientation-preserving $C^\infty$ diffeomorphism $\psi : \mathbb{R} \to I$ with smooth
inverse $\varphi : I \to \mathbb{R}$ on $I$. -/
theorem openInterval_exists_contDiff_diffeo_univ {I : Set ℝ} (hI : Real.IsOpenInterval I) :
    ∃ ψ φ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ContDiffOn ℝ ∞ φ I ∧
      (∀ u, ψ u ∈ I) ∧ (∀ u, 0 < deriv ψ u) ∧
      (∀ u, φ (ψ u) = u) ∧ (∀ s ∈ I, ψ (φ s) = s) := by
  rcases openInterval_eq_cases hI with rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨a, b, hab, rfl⟩
  · exact ⟨id, id, contDiff_id, contDiffOn_id, fun _ ↦ mem_univ _,
      fun _ ↦ by simp, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  · refine ⟨fun u ↦ a + Real.exp u, fun s ↦ Real.log (s - a),
      contDiff_const.add Real.contDiff_exp,
      (contDiffOn_id.sub contDiffOn_const).log (fun s hs ↦ sub_ne_zero.mpr (mem_Ioi.mp hs).ne'),
      fun _ ↦ by simp [Real.exp_pos], fun u ↦ ?_, fun _ ↦ by simp,
      fun s hs ↦ by simp [Real.exp_log (sub_pos.mpr (mem_Ioi.mp hs))]⟩
    have hd : HasDerivAt (fun x ↦ a + Real.exp x) (0 + Real.exp u) u :=
      (hasDerivAt_const u a).add (Real.hasDerivAt_exp u)
    rw [hd.deriv, zero_add]; exact Real.exp_pos u
  · refine ⟨fun u ↦ b - Real.exp (-u), fun s ↦ -Real.log (b - s),
      contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg),
      ((contDiffOn_const.sub contDiffOn_id).log
        (fun s hs ↦ sub_ne_zero.mpr (mem_Iio.mp hs).ne')).neg,
      fun u ↦ mem_Iio.mpr (sub_lt_self b (Real.exp_pos (-u))), fun u ↦ ?_, fun _ ↦ by simp,
      fun s hs ↦ by simp [Real.exp_log (sub_pos.mpr (mem_Iio.mp hs))]⟩
    have hd : HasDerivAt (fun x ↦ b - Real.exp (-x)) (0 - Real.exp (-u) * (-1)) u :=
      (hasDerivAt_const u b).sub ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg)
    rw [hd.deriv]; linarith [Real.exp_pos (-u)]
  · have hba : 0 < b - a := sub_pos.mpr hab
    let g : ℝ → ℝ := fun u ↦ u / √(1 + u ^ 2)
    let y : ℝ → ℝ := fun s ↦ (2 * s - (a + b)) / (b - a)
    let ψ : ℝ → ℝ := fun u ↦ (a + b) / 2 + (b - a) / 2 * g u
    let φ : ℝ → ℝ := fun s ↦ y s / √(1 - y s ^ 2)
    have hsqrt_pos : ∀ u : ℝ, 0 < √(1 + u ^ 2) := fun u ↦ Real.sqrt_pos.mpr (by positivity)
    have hg_abs : ∀ u : ℝ, |g u| < 1 := fun u ↦ by
      rw [abs_div, abs_of_pos (hsqrt_pos u), div_lt_one (hsqrt_pos u)]
      exact Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
    have hy_abs : ∀ s ∈ Ioo a b, |y s| < 1 := fun s hs ↦ by
      rw [abs_div, abs_of_pos hba, div_lt_one hba, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1_pos : ∀ s ∈ Ioo a b, 0 < 1 - y s ^ 2 := fun s hs ↦ by
      obtain ⟨hl, hr⟩ := abs_lt.mp (hy_abs s hs); nlinarith
    have hψ_smooth : ContDiff ℝ ∞ ψ := contDiff_const.add <| contDiff_const.mul <|
      contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun _ ↦ by positivity)
        fun u ↦ (hsqrt_pos u).ne'
    have hφ_smooth : ContDiffOn ℝ ∞ φ (Ioo a b) := by
      have hy_s : ContDiffOn ℝ ∞ y (Ioo a b) :=
        ((contDiffOn_const.mul contDiffOn_id).sub contDiffOn_const).div_const (b - a)
      exact hy_s.div ((contDiffOn_const.sub (hy_s.pow 2)).sqrt fun s hs ↦ (h1_pos s hs).ne')
        fun s hs ↦ (Real.sqrt_pos.mpr (h1_pos s hs)).ne'
    have hψ_mem : ∀ u, ψ u ∈ Ioo a b := fun u ↦ by
      obtain ⟨hl, hr⟩ := abs_lt.mp (hg_abs u); dsimp [ψ]; constructor <;> nlinarith
    have hψ_deriv : ∀ u, 0 < deriv ψ u := fun u ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u :=
        ((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id' u).pow 2)).congr_deriv (by ring)
      have hdg : HasDerivAt g
          ((1 * √(1 + u ^ 2) - u * (2 * u / (2 * √(1 + u ^ 2)))) / √(1 + u ^ 2) ^ 2) u :=
        (hasDerivAt_id u).div (hd1.sqrt (by positivity)) (hsqrt_pos u).ne'
      have hdψ : HasDerivAt ψ
          (0 + (b - a) / 2 *
            ((1 * √(1 + u ^ 2) - u * (2 * u / (2 * √(1 + u ^ 2)))) / √(1 + u ^ 2) ^ 2)) u :=
        (hasDerivAt_const u ((a + b) / 2)).add (hdg.const_mul ((b - a) / 2))
      rw [hdψ.deriv]
      have hp := hsqrt_pos u
      have hsq : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
      have hval : (1 * √(1 + u ^ 2) - u * (2 * u / (2 * √(1 + u ^ 2)))) /
          √(1 + u ^ 2) ^ 2 = 1 / (√(1 + u ^ 2) * (1 + u ^ 2)) := by
        field_simp [hp.ne']; nlinarith [hsq]
      rw [zero_add, hval]; positivity
    have hleft : ∀ u, φ (ψ u) = u := fun u ↦ by
      have hyψ : y (ψ u) = g u := by dsimp [y, ψ]; field_simp [hba.ne']; ring
      dsimp [φ]; rw [hyψ]
      have hp := hsqrt_pos u
      have hsq : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
      have h1 : 1 - g u ^ 2 = 1 / (1 + u ^ 2) := by
        dsimp [g]; rw [div_pow, hsq]; field_simp [(by positivity : (1 : ℝ) + u ^ 2 ≠ 0)]; ring
      rw [h1, Real.sqrt_div zero_le_one, Real.sqrt_one]; dsimp [g]; field_simp [hp.ne']
    have hright : ∀ s ∈ Ioo a b, ψ (φ s) = s := fun s hs ↦ by
      have hp_1 := h1_pos s hs
      have hsq1 : √(1 - y s ^ 2) ^ 2 = 1 - y s ^ 2 := Real.sq_sqrt hp_1.le
      have hp1 : 0 < √(1 - y s ^ 2) := Real.sqrt_pos.mpr hp_1
      have hgφ : g (φ s) = y s := by
        dsimp [g, φ]
        have h2 : 1 + (y s / √(1 - y s ^ 2)) ^ 2 = 1 / (1 - y s ^ 2) := by
          rw [div_pow, hsq1]; field_simp [hp_1.ne']; ring
        rw [h2, Real.sqrt_div zero_le_one, Real.sqrt_one]; field_simp [hp1.ne']
      dsimp [ψ]; rw [hgφ]; dsimp [y]; field_simp [hba.ne']; ring
    exact ⟨ψ, φ, hψ_smooth, hφ_smooth, hψ_mem, hψ_deriv, hleft, hright⟩

/-! ### 4. Arc-Length Reparametrization, Examples, Normalization & Straight Lines -/

/-- A $C^1$ dual curve $\gamma : \mathbb{R} \to \mathbb{D}^n$ is parametrized by arc-length on $I$
when $\langle \gamma'(s), \gamma'(s)\rangle = 1$ for all $s \in I$. -/
def IsArcLengthDualCurveOn {n : ℕ} (γ : ℝ → DualSpace n) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ 1 γ I ∧ ∀ s ∈ I, dualInner (deriv γ s) (deriv γ s) = 1

lemma isArcLengthDualCurveOn_def {n : ℕ} (γ : ℝ → DualSpace n) (I : Set ℝ) :
    IsArcLengthDualCurveOn γ I =
      (ContDiffOn ℝ 1 γ I ∧ ∀ s ∈ I, dualInner (deriv γ s) (deriv γ s) = 1) := by rfl

@[simp, grind =] theorem isArcLengthDualCurveOn_def_iff {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} :
    IsArcLengthDualCurveOn γ I ↔
      ContDiffOn ℝ 1 γ I ∧ ∀ s ∈ I, dualInner (deriv γ s) (deriv γ s) = 1 := Iff.rfl

/-- Unit dual self-inner product $\langle w, w\rangle = 1$ is equivalent to $\|\mathrm{Re}(w)\| = 1$
and $\langle \mathrm{Re}(w), \mathrm{Du}(w)\rangle = 0$. -/
theorem norm_realPartVec_and_inner_eq_zero_of_dualInner_self_eq_one {n : ℕ} {w : DualSpace n} :
    dualInner w w = 1 ↔ ‖realPartVec w‖ = 1 ∧ ⟪realPartVec w, dualPartVec w⟫ = 0 := by
  rw [← dualNorm_eq_one_iff_dualInner_eq_one]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by ext <;> simp [h1, h2]⟩
  have h1 : ‖realPartVec w‖ = 1 := by simpa using congrArg TrivSqZeroExt.fst h
  have h2 : ⟪realPartVec w, dualPartVec w⟫ / ‖realPartVec w‖ = 0 := by
    simpa using congrArg TrivSqZeroExt.snd h
  rw [h1, div_one] at h2; exact ⟨h1, h2⟩

theorem dualInner_deriv_self_eq_one_iff {n : ℕ} {γ : ℝ → DualSpace n} {s : ℝ}
    (hγ : DifferentiableAt ℝ γ s) :
    dualInner (deriv γ s) (deriv γ s) = 1 ↔
      ‖deriv (realPartCurve γ) s‖ = 1 ∧
        ⟪deriv (realPartCurve γ) s, deriv (dualPartCurve γ) s⟫ = 0 := by
  rw [deriv_eq_dualVec hγ, norm_realPartVec_and_inner_eq_zero_of_dualInner_self_eq_one,
    realPartVec_dualVec, dualPartVec_dualVec]

theorem isArcLengthDualCurveOn_iff {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} (hI : IsOpen I) :
    IsArcLengthDualCurveOn γ I ↔
      ContDiffOn ℝ 1 γ I ∧
        ∀ s ∈ I, ‖deriv (realPartCurve γ) s‖ = 1 ∧
          ⟪deriv (realPartCurve γ) s, deriv (dualPartCurve γ) s⟫ = 0 := by
  refine ⟨fun ⟨hγ, hu⟩ ↦ ⟨hγ, fun s hs ↦ ?_⟩, fun ⟨hγ, hu⟩ ↦ ⟨hγ, fun s hs ↦ ?_⟩⟩
  · exact (dualInner_deriv_self_eq_one_iff
      ((hγ.differentiableOn one_ne_zero).differentiableAt (hI.mem_nhds hs))).mp (hu s hs)
  · exact (dualInner_deriv_self_eq_one_iff
      ((hγ.differentiableOn one_ne_zero).differentiableAt (hI.mem_nhds hs))).mpr (hu s hs)

/-- Chain-rule characterization of the arc-length condition for $\tilde{\gamma} = \gamma \circ
\varphi$. -/
theorem dualInner_deriv_comp_eq_one_iff {n : ℕ} {γ : ℝ → DualSpace n} {φ : ℝ → ℝ} {s : ℝ}
    (hγ : DifferentiableAt ℝ γ (φ s)) (hφ : DifferentiableAt ℝ φ s) (hφ' : deriv φ s ≠ 0) :
    dualInner (deriv (γ ∘ φ) s) (deriv (γ ∘ φ) s) = 1 ↔
      deriv φ s ^ 2 * ‖deriv (realPartCurve γ) (φ s)‖ ^ 2 = 1 ∧
        ⟪deriv (realPartCurve γ) (φ s), deriv (dualPartCurve γ) (φ s)⟫ = 0 := by
  rw [deriv.scomp s hγ hφ, deriv_eq_dualVec hγ, dualVec_real_smul, dualInner_dualVec]
  have hcomm : ⟪deriv φ s • deriv (dualPartCurve γ) (φ s),
      deriv φ s • deriv (realPartCurve γ) (φ s)⟫ =
      ⟪deriv φ s • deriv (realPartCurve γ) (φ s),
        deriv φ s • deriv (dualPartCurve γ) (φ s)⟫ :=
    real_inner_comm (deriv φ s • deriv (realPartCurve γ) (φ s))
      (deriv φ s • deriv (dualPartCurve γ) (φ s))
  constructor
  · intro h
    have h1 : ⟪deriv φ s • deriv (realPartCurve γ) (φ s),
        deriv φ s • deriv (realPartCurve γ) (φ s)⟫ = 1 := by
      simpa using congrArg TrivSqZeroExt.fst h
    have h2 : ⟪deriv φ s • deriv (realPartCurve γ) (φ s),
        deriv φ s • deriv (dualPartCurve γ) (φ s)⟫ +
      ⟪deriv φ s • deriv (dualPartCurve γ) (φ s),
        deriv φ s • deriv (realPartCurve γ) (φ s)⟫ = 0 := by
      simpa using congrArg TrivSqZeroExt.snd h
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
    rw [hcomm, real_inner_smul_left, real_inner_smul_right] at h2
    have h2' : (deriv φ s * deriv φ s) *
        ⟪deriv (realPartCurve γ) (φ s), deriv (dualPartCurve γ) (φ s)⟫ = 0 := by linarith
    exact ⟨h1, (mul_eq_zero.mp h2').resolve_left (mul_ne_zero hφ' hφ')⟩
  · rintro ⟨h1, h2⟩
    ext
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        TrivSqZeroExt.fst_one, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]; exact h1
    · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        TrivSqZeroExt.snd_one, hcomm, real_inner_smul_left, real_inner_smul_right, h2]; ring

theorem arcLength_reparam_imp_regular_and_orthog {n : ℕ} {γ : ℝ → DualSpace n}
    {I J : Set ℝ} {φ : ℝ → ℝ}
    (hγ : ∀ t ∈ I, DifferentiableAt ℝ γ t) (hφ : ∀ s ∈ J, DifferentiableAt ℝ φ s)
    (hφ' : ∀ s ∈ J, deriv φ s ≠ 0) (hsurj : ∀ t ∈ I, ∃ s ∈ J, φ s = t)
    (harc : ∀ s ∈ J, dualInner (deriv (γ ∘ φ) s) (deriv (γ ∘ φ) s) = 1) :
    (∀ t ∈ I, deriv (realPartCurve γ) t ≠ 0) ∧
      (∀ t ∈ I, ⟪deriv (realPartCurve γ) t, deriv (dualPartCurve γ) t⟫ = 0) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨s, hs, rfl⟩ := hsurj t ht
    obtain ⟨h1, -⟩ := (dualInner_deriv_comp_eq_one_iff (hγ (φ s) ht) (hφ s hs) (hφ' s hs)).mp
      (harc s hs)
    intro hzero; rw [hzero, norm_zero, zero_pow two_ne_zero, mul_zero] at h1; exact zero_ne_one h1
  · obtain ⟨s, hs, rfl⟩ := hsurj t ht
    exact ((dualInner_deriv_comp_eq_one_iff (hγ (φ s) ht) (hφ s hs) (hφ' s hs)).mp (harc s hs)).2

private lemma exists_analyticAt_antideriv {g : ℝ → ℝ} {x₀ : ℝ} (hg : AnalyticAt ℝ g x₀) :
    ∃ G : ℝ → ℝ, AnalyticAt ℝ G x₀ ∧ ∀ᶠ x in 𝓝 x₀, HasDerivAt G (g x) x := by
  obtain ⟨p, r, hp⟩ := hg
  let c : ℕ → ℝ := fun n ↦ p.coeff n
  let d : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | m + 1 => c m / (m + 1 : ℝ)
  let q : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ d
  have hq_rad : p.radius ≤ q.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ q.le_radius_of_summable_norm ?_
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((p.summable_norm_mul_pow hρ).mul_right (ρ : ℝ))
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hd_eq : ‖d (n + 1)‖ = ‖c n‖ / (n + 1 : ℝ) := by
      change ‖c n / (n + 1 : ℝ)‖ = ‖c n‖ / (n + 1 : ℝ)
      rw [norm_div, Real.norm_of_nonneg (Nat.cast_add_one_pos n).le]
    have hdiv_le : ‖c n‖ / (n + 1 : ℝ) ≤ ‖p n‖ :=
      (div_le_self (norm_nonneg _) (by linarith)).trans
        (le_of_eq (p.norm_apply_eq_norm_coef (n := n)).symm)
    rw [hd_eq, pow_succ]
    calc (‖c n‖ / (n + 1 : ℝ)) * ((ρ : ℝ) ^ n * (ρ : ℝ))
        = (‖c n‖ / (n + 1 : ℝ)) * (ρ : ℝ) ^ n * (ρ : ℝ) := by ring
      _ ≤ ‖p n‖ * (ρ : ℝ) ^ n * (ρ : ℝ) := by gcongr
  have hr_q : 0 < q.radius := lt_of_lt_of_le hp.r_pos (le_trans hp.r_le hq_rad)
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ (δ : ENNReal) < r := by
    obtain ⟨y, hy0, hyr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
    exact ⟨y, ENNReal.coe_pos.mp hy0, hyr⟩
  let G : ℝ → ℝ := fun x ↦ q.sum (x - x₀)
  have hG_ana : AnalyticAt ℝ G x₀ := by
    have hG_ser : HasFPowerSeriesOnBall G q (0 + x₀) q.radius :=
      (q.hasFPowerSeriesOnBall hr_q).comp_sub x₀
    rw [zero_add] at hG_ser; exact hG_ser.analyticAt_of_mem (by simp [hr_q])
  refine ⟨G, hG_ana, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x₀ (NNReal.coe_pos.mpr hδ_pos)] with x hx
  have hsum_u : Summable fun n : ℕ ↦ ‖c n‖ * (δ : ℝ) ^ n := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (p.summable_norm_mul_pow (lt_of_lt_of_le hδ_lt hp.r_le))
    gcongr; exact le_of_eq (p.norm_apply_eq_norm_coef (n := n)).symm
  let term : ℕ → ℝ → ℝ := fun n z ↦ d n * (z - x₀) ^ n
  let term' : ℕ → ℝ → ℝ := fun n z ↦ match n with | 0 => 0 | m + 1 => c m * (z - x₀) ^ m
  let bound : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | m + 1 => ‖c m‖ * (δ : ℝ) ^ m
  have hbound_sum : Summable bound := by rw [← summable_nat_add_iff 1]; exact hsum_u
  have hterm_deriv : ∀ n z, z ∈ Metric.ball x₀ (δ : ℝ) → HasDerivAt (term n) (term' n z) z := by
    intro n z _
    cases n with
    | zero => dsimp [term, term', d]; simpa using hasDerivAt_const z (0 : ℝ)
    | succ m =>
      dsimp [term, term', d]
      have hpow : HasDerivAt (fun y : ℝ ↦ (y - x₀) ^ (m + 1))
          ((m + 1 : ℕ) * (z - x₀) ^ m * 1) z :=
        ((hasDerivAt_id' z).sub_const x₀).pow (m + 1)
      refine (hpow.const_mul (c m / (m + 1 : ℝ))).congr_deriv ?_
      have hm1 : (m + 1 : ℝ) ≠ 0 := (Nat.cast_add_one_pos m).ne'
      push_cast; field_simp [hm1]
  have hterm_le : ∀ n z, z ∈ Metric.ball x₀ (δ : ℝ) → ‖term' n z‖ ≤ bound n := by
    intro n z hz
    cases n with
    | zero => simp [term', bound]
    | succ m =>
      change ‖c m * (z - x₀) ^ m‖ ≤ ‖c m‖ * (δ : ℝ) ^ m
      rw [norm_mul, norm_pow]
      have hdist : ‖z - x₀‖ ≤ (δ : ℝ) :=
        le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      gcongr
  have hterm0 : Summable fun n ↦ term n x₀ :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [term, zero_pow (by simpa using hn : n ≠ 0)]
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hbound_sum Metric.isOpen_ball
    (convex_ball x₀ (δ : ℝ)).isPreconnected hterm_deriv hterm_le
    (Metric.mem_ball_self (NNReal.coe_pos.mpr hδ_pos)) hterm0 hx
  have hG_eq : (fun z ↦ ∑' n, term n z) = G := funext fun z ↦ tsum_congr fun n ↦ by
    dsimp [G, FormalMultilinearSeries.sum, term, q]
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hg_eq : ∑' n, term' n x = g x := by
    have hx_eball : x ∈ Metric.eball x₀ r := by
      rw [Metric.mem_eball, edist_dist]
      exact (((ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hδ_pos)).mpr hx).trans_eq
        ENNReal.ofReal_coe_nnreal).trans hδ_lt
    have hsum_gx : HasSum (fun m : ℕ ↦ p m fun _ ↦ x - x₀) (g x) := hp.hasSum_sub hx_eball
    have hp_term : (fun m : ℕ ↦ p m fun _ ↦ x - x₀) = fun m ↦ term' (m + 1) x :=
      funext fun m ↦ by dsimp [term', c]; rw [p.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
    rw [hp_term] at hsum_gx
    have hshift : HasSum (fun n ↦ term' n x) (g x) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa [term'] using hsum_gx
    exact hshift.tsum_eq
  rw [hG_eq, hg_eq] at htsum_deriv; exact htsum_deriv

private lemma contDiffOn_succ_of_hasDerivAt {I : Set ℝ} (hI : IsOpen I) {m : WithTop ℕ∞}
    {F g : ℝ → ℝ} (hderiv : ∀ t ∈ I, HasDerivAt F (g t) t) (hg : ContDiffOn ℝ m g I) :
    ContDiffOn ℝ (m + 1) F I := by
  rw [contDiffOn_succ_iff_deriv_of_isOpen hI]
  refine ⟨fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt, ?_,
    hg.congr fun t ht ↦ (hderiv t ht).deriv⟩
  rintro rfl
  rw [contDiffOn_omega_iff_analyticOn hI.uniqueDiffOn, hI.analyticOn_iff_analyticOnNhd] at hg
  rw [hI.analyticOn_iff_analyticOnNhd]
  intro x₀ hx₀
  obtain ⟨G, hG_ana, hG_deriv⟩ := exists_analyticAt_antideriv (hg x₀ hx₀)
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (hI.mem_nhds hx₀) hG_deriv)
  have hball_int : Real.IsOpenInterval (Metric.ball x₀ r) := by
    rw [Real.ball_eq_Ioo]; exact Real.isOpenInterval_Ioo (by linarith)
  have hFG_const : ∀ x ∈ Metric.ball x₀ r, F x - G x = F x₀ - G x₀ := fun x hx ↦ by
    refine openInterval_eq_of_hasDerivAt_zero hball_int (f := fun s ↦ F s - G s) (fun s hs ↦ ?_)
      hx (Metric.mem_ball_self hr_pos)
    obtain ⟨hsI, hsG⟩ := hr_sub hs
    exact ((hderiv s hsI).sub hsG).congr_deriv (sub_self _)
  have hF_eq : F =ᶠ[𝓝 x₀] fun x ↦ G x + (F x₀ - G x₀) := by
    filter_upwards [Metric.ball_mem_nhds x₀ hr_pos] with x hx; linarith [hFG_const x hx]
  exact (hG_ana.add analyticAt_const).congr hF_eq.symm

/-- **Existence of arc-length reparametrization**: if $\gamma : \mathbb{R} \to \mathbb{D}^n$ is
$C^k$ ($k \ge 1$) on an open interval $I$, its real part $\alpha$ is regular on $I$, and its real
and dual velocity vectors are orthogonal on $I$, then there exist an open interval $J$ and inverse
$C^k$ orientation-preserving diffeomorphisms $\varphi : J \to I$ and $\sigma : I \to J$ such that
$\gamma \circ \varphi$ is $C^k$ and parametrized by arc-length on $J$. -/
theorem exists_arcLength_reparam {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ}
    (hI : Real.IsOpenInterval I) {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hγ : ContDiffOn ℝ k γ I)
    (hreg : ∀ t ∈ I, deriv (realPartCurve γ) t ≠ 0)
    (horth : ∀ t ∈ I, ⟪deriv (realPartCurve γ) t, deriv (dualPartCurve γ) t⟫ = 0) :
    ∃ (J : Set ℝ) (φ σ : ℝ → ℝ),
      Real.IsOpenInterval J ∧ Set.BijOn φ J I ∧ ContDiffOn ℝ k φ J ∧ ContDiffOn ℝ k σ I ∧
      (∀ s ∈ J, σ (φ s) = s) ∧ (∀ t ∈ I, φ (σ t) = t) ∧ (∀ s ∈ J, 0 < deriv φ s) ∧
      ContDiffOn ℝ k (γ ∘ φ) J ∧ IsArcLengthDualCurveOn (γ ∘ φ) J := by
  classical
  obtain ⟨t₀, ht₀⟩ := hI.nonempty
  obtain ⟨m, rfl⟩ : ∃ m : WithTop ℕ∞, m + 1 = k := by
    cases k with
    | top => exact ⟨⊤, rfl⟩
    | coe k' =>
      cases k' with
      | top => exact ⟨(⊤ : ℕ∞), rfl⟩
      | coe n' =>
        have hn' : 1 ≤ n' := by exact_mod_cast hk
        refine ⟨((n' - 1 : ℕ) : WithTop ℕ∞), ?_⟩
        change (((n' - 1 + 1 : ℕ) : WithTop ℕ∞) = (n' : WithTop ℕ∞))
        rw [Nat.sub_add_cancel hn']
  have hk_ne_zero : (m + 1 : WithTop ℕ∞) ≠ 0 := fun h0 ↦ not_le_of_gt zero_lt_one (h0 ▸ hk)
  let g : ℝ → ℝ := fun u ↦ ‖deriv (realPartCurve γ) u‖
  have hg_smooth : ContDiffOn ℝ m g I :=
    ((contDiffOn_realPartCurve hγ).deriv_of_isOpen hI.isOpen le_rfl).norm ℝ hreg
  have hg_cont : ContinuousOn g I := hg_smooth.continuousOn
  have hg_pos : ∀ t ∈ I, 0 < g t := fun t ht ↦ norm_pos_iff.mpr (hreg t ht)
  let σ : ℝ → ℝ := fun t ↦ ∫ u in t₀..t, g u
  have hσ_deriv : ∀ t ∈ I, HasDerivAt σ (g t) t := fun t ht ↦
    intervalIntegral.integral_hasDerivAt_right
      (hg_cont.mono (hI.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable
      (hg_cont.stronglyMeasurableAtFilter hI.isOpen t ht)
      (hg_cont.continuousAt (hI.isOpen.mem_nhds ht))
  have hσ_smooth : ContDiffOn ℝ (m + 1) σ I :=
    contDiffOn_succ_of_hasDerivAt hI.isOpen hσ_deriv hg_smooth
  have hσ_mono : StrictMonoOn σ I :=
    strictMonoOn_of_deriv_pos hI.convex
      (fun t ht ↦ (hσ_deriv t ht).differentiableAt.continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_eq_iff_isOpen.mpr hI.isOpen] at ht
        rw [(hσ_deriv t ht).deriv]
        exact hg_pos t ht)
  let J : Set ℝ := σ '' I
  let φ : ℝ → ℝ := Function.invFunOn σ I
  have hleft_σ : ∀ t ∈ I, φ (σ t) = t := fun t ht ↦ hσ_mono.injOn.leftInvOn_invFunOn ht
  have hright_φ : ∀ s ∈ J, σ (φ s) = s := by rintro _ ⟨t, ht, rfl⟩; rw [hleft_σ t ht]
  have hφ_maps : MapsTo φ J I := by rintro _ ⟨t, ht, rfl⟩; rwa [hleft_σ t ht]
  have hboth : ∀ s ∈ J,
      (∃ U ∈ 𝓝 s, U ⊆ J) ∧ ContDiffAt ℝ (m + 1) φ s ∧ HasDerivAt φ (g (φ s))⁻¹ s := by
    rintro _ ⟨t, ht, rfl⟩
    have hcd_t : ContDiffAt ℝ (m + 1) σ t := hσ_smooth.contDiffAt (hI.isOpen.mem_nhds ht)
    have hfderiv_t := (hσ_deriv t ht).hasFDerivAt_equiv (hg_pos t ht).ne'
    let e := hcd_t.toOpenPartialHomeomorph σ hfderiv_t hk_ne_zero
    have he_coe : (e : ℝ → ℝ) = σ := hcd_t.toOpenPartialHomeomorph_coe hfderiv_t hk_ne_zero
    have ht_src : t ∈ e.source := hcd_t.mem_toOpenPartialHomeomorph_source hfderiv_t hk_ne_zero
    have hV_open : IsOpen (e '' (e.source ∩ I)) :=
      e.isOpen_image_of_subset_source (e.open_source.inter hI.isOpen) inter_subset_left
    have hV_nhds : e '' (e.source ∩ I) ∈ 𝓝 (σ t) :=
      hV_open.mem_nhds ⟨t, ⟨ht_src, ht⟩, by rw [he_coe]⟩
    have hV_sub_J : e '' (e.source ∩ I) ⊆ J := by
      rintro y ⟨x, ⟨_, hxI⟩, rfl⟩; rw [he_coe]; exact ⟨x, hxI, rfl⟩
    have hφ_eq_symm : φ =ᶠ[𝓝 (σ t)] e.symm := by
      filter_upwards [hV_nhds] with y hy
      rcases hy with ⟨x, ⟨hx_src, hxI⟩, rfl⟩
      rw [e.left_inv hx_src, he_coe, hleft_σ x hxI]
    have hσt_tgt : σ t ∈ e.target := he_coe ▸ e.map_source ht_src
    have hsymm_t : e.symm (σ t) = t := by rw [← he_coe, e.left_inv ht_src]
    have hcd_symm : ContDiffAt ℝ (m + 1) e.symm (σ t) :=
      e.contDiffAt_symm hσt_tgt (by rw [he_coe, hsymm_t]; exact hfderiv_t)
        (by rw [he_coe, hsymm_t]; exact hcd_t)
    have hderiv_symm : HasDerivAt e.symm (g t)⁻¹ (σ t) :=
      HasDerivAt.of_local_left_inverse (e.symm.continuousAt hσt_tgt)
        (by rw [hsymm_t]; exact hσ_deriv t ht) (hg_pos t ht).ne'
        (by simpa [he_coe] using e.eventually_right_inverse hσt_tgt)
    refine ⟨⟨e '' (e.source ∩ I), hV_nhds, hV_sub_J⟩, hcd_symm.congr_of_eventuallyEq hφ_eq_symm, ?_⟩
    rw [hleft_σ t ht]; exact hderiv_symm.congr_of_eventuallyEq hφ_eq_symm
  have hJ_open : IsOpen J := isOpen_iff_mem_nhds.mpr fun s hs ↦
    let ⟨U, hU_nhds, hU_sub⟩ := (hboth s hs).1; mem_of_superset hU_nhds hU_sub
  have hJ_int : Real.IsOpenInterval J :=
    ⟨⟨σ t₀, t₀, ht₀, rfl⟩, hJ_open,
      (hI.ordConnected.isPreconnected.image σ hσ_smooth.continuousOn).ordConnected⟩
  have hφ_smooth : ContDiffOn ℝ (m + 1) φ J := fun s hs ↦ (hboth s hs).2.1.contDiffWithinAt
  have hφ_pos : ∀ s ∈ J, 0 < deriv φ s := fun s hs ↦ by
    rw [(hboth s hs).2.2.deriv]; exact inv_pos.mpr (hg_pos (φ s) (hφ_maps hs))
  have hbij : Set.BijOn φ J I :=
    ⟨hφ_maps, fun s₁ hs₁ s₂ hs₂ heq ↦ by rw [← hright_φ s₁ hs₁, ← hright_φ s₂ hs₂, heq],
      fun t ht ↦ ⟨σ t, ⟨t, ht, rfl⟩, hleft_σ t ht⟩⟩
  have hγφ_smooth : ContDiffOn ℝ (m + 1) (γ ∘ φ) J := hγ.comp hφ_smooth hφ_maps
  have harc : IsArcLengthDualCurveOn (γ ∘ φ) J := by
    refine ⟨hγφ_smooth.of_le hk, fun s hs ↦ ?_⟩
    have htI : φ s ∈ I := hφ_maps hs
    have hγ_diff : DifferentiableAt ℝ γ (φ s) :=
      ((hγ.of_le hk).differentiableOn one_ne_zero).differentiableAt (hI.isOpen.mem_nhds htI)
    rw [dualInner_deriv_comp_eq_one_iff hγ_diff (hboth s hs).2.2.differentiableAt (hφ_pos s hs).ne']
    refine ⟨?_, horth (φ s) htI⟩
    rw [(hboth s hs).2.2.deriv]; dsimp [g]
    field_simp [norm_ne_zero_iff.mpr (hreg (φ s) htI)]
  exact ⟨J, φ, σ, hJ_int, hbij, hφ_smooth, hσ_smooth, hright_φ, hleft_σ, hφ_pos,
    hγφ_smooth, harc⟩

/-! #### Benchmark Reparametrization Examples -/

private lemma hasDerivAt_vec3 {f₁ f₂ f₃ : ℝ → ℝ} {f₁' f₂' f₃' t : ℝ}
    (h₁ : HasDerivAt f₁ f₁' t) (h₂ : HasDerivAt f₂ f₂' t) (h₃ : HasDerivAt f₃ f₃' t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₁ s, f₂ s, f₃ s] : EuclideanSpace ℝ (Fin 3)))
      (toLp 2 ![f₁', f₂', f₃']) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![f₁', f₂', f₃'] : EuclideanSpace ℝ (Fin 3)) =
      ContinuousLinearMap.toSpanSingleton ℝ (![f₁', f₂', f₃'] i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i
  · exact h₁
  · exact h₂
  · exact h₃

private lemma contDiff_vec3 {k : WithTop ℕ∞} {f₁ f₂ f₃ : ℝ → ℝ}
    (h₁ : ContDiff ℝ k f₁) (h₂ : ContDiff ℝ k f₂) (h₃ : ContDiff ℝ k f₃) :
    ContDiff ℝ k (fun s ↦ (toLp 2 ![f₁ s, f₂ s, f₃ s] : EuclideanSpace ℝ (Fin 3))) := by
  rw [contDiff_piLp]; intro i; fin_cases i
  · exact h₁
  · exact h₂
  · exact h₃

private lemma contDiffOn_vec3 {k : WithTop ℕ∞} {f₁ f₂ f₃ : ℝ → ℝ} {I : Set ℝ}
    (h₁ : ContDiffOn ℝ k f₁ I) (h₂ : ContDiffOn ℝ k f₂ I) (h₃ : ContDiffOn ℝ k f₃ I) :
    ContDiffOn ℝ k (fun s ↦ (toLp 2 ![f₁ s, f₂ s, f₃ s] : EuclideanSpace ℝ (Fin 3))) I := by
  rw [contDiffOn_piLp]; intro i; fin_cases i
  · exact h₁
  · exact h₂
  · exact h₃

/-- Non-reparametrizable dual curve with constant real part and regular dual part:
$\gamma(t) = (0, 0, 1) + \varepsilon(t, 0, 0) \in \mathbb{D}^3$. -/
noncomputable def example1aCurve (t : ℝ) : DualSpace 3 :=
  dualVec (toLp 2 ![0, 0, 1]) (toLp 2 ![t, 0, 0])

/-- Non-reparametrizable dual curve with regular real part non-orthogonal to its dual velocity:
$\gamma(t) = (t, 0, 0) + \varepsilon(t, t, 0) \in \mathbb{D}^3$. -/
noncomputable def example1bCurve (t : ℝ) : DualSpace 3 :=
  dualVec (toLp 2 ![t, 0, 0]) (toLp 2 ![t, t, 0])

/-- `example1aCurve` admits no $C^1$ arc-length reparametrization $\varphi : J \to \mathbb{R}$
with $\varphi'(s) \neq 0$ on any nonempty open set $J \subseteq \mathbb{R}$. -/
theorem not_exists_arcLength_reparam_example1aCurve :
    ¬ ∃ (J : Set ℝ) (φ : ℝ → ℝ), IsOpen J ∧ J.Nonempty ∧
      ContDiffOn ℝ 1 φ J ∧ (∀ s ∈ J, deriv φ s ≠ 0) ∧
      IsArcLengthDualCurveOn (example1aCurve ∘ φ) J := by
  rintro ⟨J, φ, hJ_open, ⟨s₀, hs₀⟩, hφ_smooth, hφ'_ne, harc⟩
  have hα_deriv : deriv (realPartCurve example1aCurve) (φ s₀) = 0 := by
    rw [show realPartCurve example1aCurve = fun _ ↦ toLp 2 ![0, 0, 1] from
      funext fun _ ↦ realPartVec_dualVec _ _, deriv_const]
  have hγ_smooth : ContDiff ℝ ∞ example1aCurve := contDiff_dualVec_iff.mpr
    ⟨contDiff_const, contDiff_vec3 contDiff_id contDiff_const contDiff_const⟩
  obtain ⟨h1, -⟩ := (dualInner_deriv_comp_eq_one_iff
    (hγ_smooth.differentiable (by simp)).differentiableAt
    ((hφ_smooth.differentiableOn one_ne_zero).differentiableAt (hJ_open.mem_nhds hs₀))
    (hφ'_ne s₀ hs₀)).mp (harc.2 s₀ hs₀)
  rw [hα_deriv, norm_zero, zero_pow two_ne_zero, mul_zero] at h1
  exact zero_ne_one h1

/-- `example1bCurve` admits no $C^1$ arc-length reparametrization $\varphi : J \to \mathbb{R}$
with $\varphi'(s) \neq 0$ on any nonempty open set $J \subseteq \mathbb{R}$. -/
theorem not_exists_arcLength_reparam_example1bCurve :
    ¬ ∃ (J : Set ℝ) (φ : ℝ → ℝ), IsOpen J ∧ J.Nonempty ∧
      ContDiffOn ℝ 1 φ J ∧ (∀ s ∈ J, deriv φ s ≠ 0) ∧
      IsArcLengthDualCurveOn (example1bCurve ∘ φ) J := by
  rintro ⟨J, φ, hJ_open, ⟨s₀, hs₀⟩, hφ_smooth, hφ'_ne, harc⟩
  have hα_deriv : deriv (realPartCurve example1bCurve) (φ s₀) = toLp 2 ![1, 0, 0] := by
    rw [show realPartCurve example1bCurve = fun t ↦ toLp 2 ![t, 0, 0] from
      funext fun _ ↦ realPartVec_dualVec _ _]
    exact (hasDerivAt_vec3 (hasDerivAt_id (φ s₀)) (hasDerivAt_const _ 0)
      (hasDerivAt_const _ 0)).deriv
  have hβ_deriv : deriv (dualPartCurve example1bCurve) (φ s₀) = toLp 2 ![1, 1, 0] := by
    rw [show dualPartCurve example1bCurve = fun t ↦ toLp 2 ![t, t, 0] from
      funext fun _ ↦ dualPartVec_dualVec _ _]
    exact (hasDerivAt_vec3 (hasDerivAt_id (φ s₀)) (hasDerivAt_id (φ s₀))
      (hasDerivAt_const _ 0)).deriv
  have hγ_smooth : ContDiff ℝ ∞ example1bCurve :=
    contDiff_dualVec_iff.mpr ⟨contDiff_vec3 contDiff_id contDiff_const contDiff_const,
      contDiff_vec3 contDiff_id contDiff_id contDiff_const⟩
  obtain ⟨-, h2⟩ := (dualInner_deriv_comp_eq_one_iff
    (hγ_smooth.differentiable (by simp)).differentiableAt
    ((hφ_smooth.differentiableOn one_ne_zero).differentiableAt (hJ_open.mem_nhds hs₀))
    (hφ'_ne s₀ hs₀)).mp (harc.2 s₀ hs₀)
  rw [hα_deriv, hβ_deriv, euclidean_inner_eq_sum, Fin.sum_univ_three] at h2
  norm_num at h2

/-- Reparametrizable dual curve
$\gamma(t) = (\cos(t^2), \sin(t^2), 0) + \varepsilon(0, 0, \cos t) \in \mathbb{D}^3$. -/
noncomputable def example2Curve (t : ℝ) : DualSpace 3 :=
  dualVec (toLp 2 ![Real.cos (t ^ 2), Real.sin (t ^ 2), 0]) (toLp 2 ![0, 0, Real.cos t])

theorem contDiffOn_example2Curve : ContDiffOn ℝ ∞ example2Curve (Set.Ioi 0) :=
  (contDiff_dualVec_iff.mpr ⟨contDiff_vec3 (Real.contDiff_cos.comp (contDiff_id.pow 2))
    (Real.contDiff_sin.comp (contDiff_id.pow 2)) contDiff_const,
    contDiff_vec3 contDiff_const contDiff_const Real.contDiff_cos⟩).contDiffOn

private lemma deriv_realPartCurve_example2Curve (t : ℝ) :
    deriv (realPartCurve example2Curve) t =
      toLp 2 ![-Real.sin (t ^ 2) * (2 * t), Real.cos (t ^ 2) * (2 * t), 0] := by
  rw [show realPartCurve example2Curve =
      fun s ↦ toLp 2 ![Real.cos (s ^ 2), Real.sin (s ^ 2), 0] from
    funext fun _ ↦ realPartVec_dualVec _ _]
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
    ((hasDerivAt_id' t).pow 2).congr_deriv (by ring)
  exact (hasDerivAt_vec3 ((Real.hasDerivAt_cos (t ^ 2)).comp t hsq)
    ((Real.hasDerivAt_sin (t ^ 2)).comp t hsq) (hasDerivAt_const t 0)).deriv

private lemma deriv_dualPartCurve_example2Curve (t : ℝ) :
    deriv (dualPartCurve example2Curve) t = toLp 2 ![0, 0, -Real.sin t] := by
  rw [show dualPartCurve example2Curve = fun s ↦ toLp 2 ![0, 0, Real.cos s] from
    funext fun _ ↦ dualPartVec_dualVec _ _]
  exact (hasDerivAt_vec3 (hasDerivAt_const t 0) (hasDerivAt_const t 0)
    (Real.hasDerivAt_cos t)).deriv

/-- Regularity of the real part of `example2Curve` on `(0, ∞)`. -/
theorem deriv_realPartCurve_example2Curve_ne_zero {t : ℝ} (ht : t ∈ Set.Ioi 0) :
    deriv (realPartCurve example2Curve) t ≠ 0 := by
  rw [deriv_realPartCurve_example2Curve]
  intro h0
  have hsin : -Real.sin (t ^ 2) * (2 * t) = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h0
  have hcos : Real.cos (t ^ 2) * (2 * t) = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) h0
  nlinarith [Real.sin_sq_add_cos_sq (t ^ 2), mem_Ioi.mp ht]

/-- Orthogonality $\langle \alpha'(t), \beta'(t)\rangle = 0$ for `example2Curve`. -/
theorem inner_deriv_example2Curve_eq_zero (t : ℝ) :
    ⟪deriv (realPartCurve example2Curve) t, deriv (dualPartCurve example2Curve) t⟫ = 0 := by
  rw [deriv_realPartCurve_example2Curve, deriv_dualPartCurve_example2Curve,
    euclidean_inner_eq_sum, Fin.sum_univ_three]; simp

/-- Explicit formula for $\tilde{\gamma}(s) = \gamma(\sqrt{s})$ on `(0, ∞)`. -/
theorem example2Curve_sqrt_eq {s : ℝ} (hs : s ∈ Set.Ioi 0) :
    example2Curve (√s) =
      dualVec (toLp 2 ![Real.cos s, Real.sin s, 0]) (toLp 2 ![0, 0, Real.cos (√s)]) := by
  simp [example2Curve, Real.sq_sqrt (mem_Ioi.mp hs).le]

/-- The reparametrization $s \mapsto \gamma(\sqrt{s})$ of `example2Curve` is an arc-length dual
curve on `(0, ∞)`. -/
theorem isArcLengthDualCurveOn_example2Curve_sqrt :
    IsArcLengthDualCurveOn (fun s ↦ example2Curve (√s)) (Set.Ioi 0) := by
  let γ_tilde : ℝ → DualSpace 3 := fun s ↦
    dualVec (toLp 2 ![Real.cos s, Real.sin s, 0]) (toLp 2 ![0, 0, Real.cos (√s)])
  have hcongr : EqOn γ_tilde (fun s ↦ example2Curve (√s)) (Set.Ioi 0) :=
    fun s hs ↦ (example2Curve_sqrt_eq hs).symm
  have hsmooth_tilde : ContDiffOn ℝ 1 γ_tilde (Set.Ioi 0) :=
    contDiffOn_dualVec_iff.mpr
      ⟨contDiffOn_vec3 Real.contDiff_cos.contDiffOn Real.contDiff_sin.contDiffOn contDiffOn_const,
        contDiffOn_vec3 contDiffOn_const contDiffOn_const
          (Real.contDiff_cos.comp_contDiffOn (contDiffOn_id.sqrt fun _ hs ↦ (mem_Ioi.mp hs).ne'))⟩
  refine ⟨hsmooth_tilde.congr hcongr.symm, fun s hs ↦ ?_⟩
  have h_ev : (fun u ↦ example2Curve (√u)) =ᶠ[𝓝 s] γ_tilde :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs) fun u hu ↦ example2Curve_sqrt_eq hu
  have hd_α :=
    hasDerivAt_vec3 (Real.hasDerivAt_cos s) (Real.hasDerivAt_sin s) (hasDerivAt_const s 0)
  have hd_β : HasDerivAt (fun u ↦ (toLp 2 ![0, 0, Real.cos (√u)] : EuclideanSpace ℝ (Fin 3)))
      (toLp 2 ![0, 0, -Real.sin (√s) * (1 / (2 * √s))]) s :=
    hasDerivAt_vec3 (hasDerivAt_const s 0) (hasDerivAt_const s 0)
      ((Real.hasDerivAt_cos (√s)).comp s ((hasDerivAt_id' s).sqrt (mem_Ioi.mp hs).ne'))
  have hd_tilde : HasDerivAt γ_tilde
      (dualVec (toLp 2 ![-Real.sin s, Real.cos s, 0])
        (toLp 2 ![0, 0, -Real.sin (√s) * (1 / (2 * √s))])) s :=
    hasDerivAt_dualVec_iff.mpr ⟨hd_α, hd_β⟩
  rw [h_ev.deriv_eq, hd_tilde.deriv, dualInner_dualVec]
  ext
  · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      TrivSqZeroExt.fst_one, euclidean_inner_eq_sum, Fin.sum_univ_three]
    change -Real.sin s * -Real.sin s + Real.cos s * Real.cos s + 0 * 0 = 1
    nlinarith [Real.sin_sq_add_cos_sq s]
  · simp [euclidean_inner_eq_sum, Fin.sum_univ_three]

/-! #### Normalized Dual Curves, Dual Tangent & Dual Straight Lines -/

/-- An arc-length dual curve $\gamma : \mathbb{R} \to \mathbb{D}^n$ on $I$ is **normalized** when
its dual part $\beta$ is also parametrized by Euclidean arc-length on $I$. -/
def IsNormalizedDualCurveOn {n : ℕ} (γ : ℝ → DualSpace n) (I : Set ℝ) : Prop :=
  IsArcLengthDualCurveOn γ I ∧ ∀ s ∈ I, ‖deriv (dualPartCurve γ) s‖ = 1

lemma isNormalizedDualCurveOn_def {n : ℕ} (γ : ℝ → DualSpace n) (I : Set ℝ) :
    IsNormalizedDualCurveOn γ I =
      (IsArcLengthDualCurveOn γ I ∧ ∀ s ∈ I, ‖deriv (dualPartCurve γ) s‖ = 1) := by rfl

@[simp, grind =]
theorem isNormalizedDualCurveOn_iff {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ} :
    IsNormalizedDualCurveOn γ I ↔
      IsArcLengthDualCurveOn γ I ∧ ∀ s ∈ I, ‖deriv (dualPartCurve γ) s‖ = 1 := Iff.rfl

/-- The dual tangent vector $T(s) = \gamma'(s) \in \mathbb{D}^n$ of a dual curve $\gamma$. -/
noncomputable def dualTangent {n : ℕ} (γ : ℝ → DualSpace n) (s : ℝ) : DualSpace n := deriv γ s

lemma dualTangent_def {n : ℕ} (γ : ℝ → DualSpace n) (s : ℝ) : dualTangent γ s = deriv γ s := by rfl

theorem dualTangent_eq_dualVec {n : ℕ} {γ : ℝ → DualSpace n} {s : ℝ}
    (hγ : DifferentiableAt ℝ γ s) :
    dualTangent γ s = dualVec (deriv (realPartCurve γ) s) (deriv (dualPartCurve γ) s) :=
  deriv_eq_dualVec hγ

/-- Differentiating $\langle T(s), T(s)\rangle = 1$ along a $C^2$ arc-length dual curve on an open
set $I$ yields orthogonality $\langle \gamma''(s), T(s)\rangle = 0$ for all $s \in I$. -/
theorem dualInner_deriv_deriv_dualTangent_eq_zero {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (harc : IsArcLengthDualCurveOn γ I) :
    ∀ s ∈ I, dualInner (deriv (deriv γ) s) (dualTangent γ s) = 0 := by
  intro s hs
  have hd_diff : DifferentiableAt ℝ (deriv γ) s :=
    ((hγ.deriv_of_isOpen hI (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (hI.mem_nhds hs)
  have hderiv_inner := hasDerivAt_dualInner hd_diff.hasDerivAt hd_diff.hasDerivAt
  have hconst_ev : (fun u ↦ dualInner (deriv γ u) (deriv γ u)) =ᶠ[𝓝 s]
      fun _ ↦ (1 : DualNumber ℝ) :=
    Filter.eventuallyEq_of_mem (hI.mem_nhds hs) fun u hu ↦ harc.2 u hu
  have hzero : dualInner (deriv (deriv γ) s) (deriv γ s) +
      dualInner (deriv γ s) (deriv (deriv γ) s) = 0 :=
    (hderiv_inner.congr_of_eventuallyEq hconst_ev.symm).unique
      (hasDerivAt_const s (1 : DualNumber ℝ))
  rw [dualInner_comm (deriv γ s) (deriv (deriv γ) s)] at hzero
  rw [dualTangent_def]
  ext
  · have hf := congrArg TrivSqZeroExt.fst hzero
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_zero] at hf ⊢; linarith
  · have hsnd := congrArg TrivSqZeroExt.snd hzero
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_zero] at hsnd ⊢; linarith

/-- **Straight-line characterization of arc-length dual curves**: for a $C^2$ arc-length dual curve
$\gamma : \mathbb{R} \to \mathbb{D}^n$ on an open interval $I$, $\gamma''(s) = 0$ for all $s \in I$
if and only if $\gamma(s) = P_0 + s V_0$ on $I$ for some $P_0, V_0 \in \mathbb{D}^n$ with
$\langle V_0, V_0\rangle = 1$. -/
theorem deriv_deriv_eq_zero_iff_eq_dualLine {n : ℕ} {γ : ℝ → DualSpace n} {I : Set ℝ}
    (hI : Real.IsOpenInterval I) (hγ : ContDiffOn ℝ 2 γ I) (harc : IsArcLengthDualCurveOn γ I) :
    (∀ s ∈ I, deriv (deriv γ) s = 0) ↔
      ∃ P₀ V₀ : DualSpace n, dualInner V₀ V₀ = 1 ∧ ∀ s ∈ I, γ s = P₀ + s • V₀ := by
  constructor
  · intro h0
    obtain ⟨s₀, hs₀⟩ := hI.nonempty
    have hd_on : ContDiffOn ℝ 1 (deriv γ) I := hγ.deriv_of_isOpen hI.isOpen (by norm_num)
    have hV_const : ∀ s ∈ I, deriv γ s = deriv γ s₀ := fun s hs ↦ by
      refine openInterval_eq_of_hasDerivAt_zero hI (f := deriv γ) (fun u hu ↦ ?_) hs hs₀
      have hd_u : DifferentiableAt ℝ (deriv γ) u :=
        (hd_on.differentiableOn one_ne_zero).differentiableAt (hI.isOpen.mem_nhds hu)
      simpa [h0 u hu] using hd_u.hasDerivAt
    let V₀ : DualSpace n := deriv γ s₀
    let P₀ : DualSpace n := γ s₀ - s₀ • V₀
    refine ⟨P₀, V₀, harc.2 s₀ hs₀, fun s hs ↦ ?_⟩
    have hdiff_const : γ s - s • V₀ = γ s₀ - s₀ • V₀ := by
      refine openInterval_eq_of_hasDerivAt_zero hI (f := fun x ↦ γ x - x • V₀)
        (fun u hu ↦ ?_) hs hs₀
      have hγ_u : DifferentiableAt ℝ γ u :=
        (harc.1.differentiableOn one_ne_zero).differentiableAt (hI.isOpen.mem_nhds hu)
      have hlin : HasDerivAt (fun x : ℝ ↦ x • V₀) V₀ u :=
        ((hasDerivAt_id u).smul_const V₀).congr_deriv (one_smul ℝ V₀)
      exact (hγ_u.hasDerivAt.sub hlin).congr_deriv (by rw [hV_const u hu, sub_self])
    dsimp [P₀]; rw [← hdiff_const, sub_add_cancel]
  · rintro ⟨P₀, V₀, -, hline⟩ s hs
    have hev' : deriv γ =ᶠ[𝓝 s] fun _ ↦ V₀ := by
      filter_upwards [hI.isOpen.mem_nhds hs] with u hu
      have hu_ev : γ =ᶠ[𝓝 u] fun x ↦ P₀ + x • V₀ :=
        Filter.eventuallyEq_of_mem (hI.isOpen.mem_nhds hu) fun x hx ↦ hline x hx
      have hsmul : HasDerivAt (fun x : ℝ ↦ x • V₀) V₀ u :=
        ((hasDerivAt_id u).smul_const V₀).congr_deriv (one_smul ℝ V₀)
      have hlin : HasDerivAt (fun x : ℝ ↦ P₀ + x • V₀) V₀ u :=
        ((hasDerivAt_const u P₀).add hsmul).congr_deriv (zero_add V₀)
      rw [hu_ev.deriv_eq, hlin.deriv]
    rw [hev'.deriv_eq, deriv_const]

/-- For any dual line $\gamma(s) = P_0 + s V_0$ with unit direction $\langle V_0, V_0\rangle = 1$,
its real direction vector has norm $1$ and is orthogonal to its dual direction vector. -/
theorem dualLine_realPart_unit_and_orthog {n : ℕ} {V₀ : DualSpace n}
    (hV₀ : dualInner V₀ V₀ = 1) :
    ‖realPartVec V₀‖ = 1 ∧ ⟪realPartVec V₀, dualPartVec V₀⟫ = 0 :=
  norm_realPartVec_and_inner_eq_zero_of_dualInner_self_eq_one.mp hV₀

end Papers.arxiv_2411_19494
