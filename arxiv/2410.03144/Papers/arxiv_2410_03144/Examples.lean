module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Pasupathi, "Box dimension of fractal
   functions on attractors", arXiv:2410.03144 (v1), https://arxiv.org/abs/2410.03144. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03144.GasketBounds
public import Papers.arxiv_2410_03144.IntervalAndExamples
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Example 4.1, Figures 1–2 Numerical Bounds, and Discrepancy Analysis

This module formalizes Example 4.1 (`\label{0102ex2}`) and the box-dimension enclosures in
Figures 1 and 2 (`\label{fig1}`) of R. Pasupathi, *"Box dimension of fractal functions on
attractors"* (`arXiv:2410.03144v1`), under standard Lean axioms, together with formal proofs
documenting two numerical/threshold discrepancies in the source text (`\gamma = 3/2` and the
critical-exponent threshold when `f ≡ sin`).

## Main declarations

- `Papers.«arxiv-2410.03144».exampleGrid`, `Papers.«arxiv-2410.03144».exampleSignature`,
  `Papers.«arxiv-2410.03144».exampleData`, `Papers.«arxiv-2410.03144».exampleScaleSin`,
  `Papers.«arxiv-2410.03144».exampleScaleOne`, `Papers.«arxiv-2410.03144».exampleOffset`,
  `Papers.«arxiv-2410.03144».exampleFIFSin`, `Papers.«arxiv-2410.03144».exampleFIFOne`:
  concrete non-uniform and uniform 3-branch interval FIF constructions on $[0, 1]$ with
  variable scaling $s_0(x) = f(x) / 4$ and nonlinear offsets $-x^{\eta_2}/6$, $-x^{\eta_3}/3$.
- `Papers.«arxiv-2410.03144».example_scaleNormSum_sin`,
  `Papers.«arxiv-2410.03144».example_scaleNormSum_sin_ne_three_halves`,
  `Papers.«arxiv-2410.03144».example_sin_critical_threshold_discrepancy`:
  exact calculation $\gamma = \frac{5 + \sin 1}{4} \ne \frac{3}{2}$ when $f \equiv \sin$ and
  witness $\eta_1 = 0.77$ lying strictly between $\log_{5/2} 2$ and
  $\log_{5/2}(12 / (5 + \sin 1))$.
- `Papers.«arxiv-2410.03144».example_caseOne_sin_bounds`,
  `Papers.«arxiv-2410.03144».example_caseOne_one_bounds`,
  `Papers.«arxiv-2410.03144».example_caseTwo_boxDim`,
  `Papers.«arxiv-2410.03144».example_figureOne_numeric_bounds`,
  `Papers.«arxiv-2410.03144».example_figureTwo_numeric_bounds`:
  Example 4.1 Cases (i) and (ii) and Figures 1 and 2 box-dimension enclosures.

## Source correspondence

- `arXiv:2410.03144v1`, Section 4, Example 4.1 (`\label{0102ex2}`) and Figures 1–2 (`\label{fig1}`,
  `boxdimfifa.tex`, lines 605–644): `exampleGrid`, `exampleSignature`, `exampleData`,
  `exampleScaleSin`, `exampleScaleOne`, `exampleOffset`, `exampleFIFSin`, `exampleFIFOne`,
  `example_caseOne_sin_bounds`, `example_caseOne_one_bounds`, `example_caseTwo_boxDim`,
  `example_figureOne_numeric_bounds`, `example_figureTwo_numeric_bounds`.

## Formalization notes

- In `arXiv:2410.03144v1`, Section 4, Example 4.1 (`boxdimfifa.tex`, lines 616–617), the text
  writes $\gamma = \frac{3}{2}$ when $f \equiv \sin$. Because
  $\sup_{x \in [0, 1]} |f(x)/4| = \frac{\sin 1}{4} < \frac{1}{4}$, for $f \equiv \sin$ the true
  value is $\gamma = \frac{5 + \sin 1}{4} \ne \frac{3}{2}$ (`example_scaleNormSum_sin`,
  `example_scaleNormSum_sin_ne_three_halves`), and the inequality
  $\gamma \le 3/\Lambda^\eta$ holds iff $\eta \le \log_\Lambda(12 / (5 + \sin 1))$, which strictly
  exceeds $\log_\Lambda 2$ (`example_sin_critical_threshold_discrepancy`).
-/

public section

namespace Papers.arxiv_2410_03144

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped CubeGridScopes ENNReal NNReal Topology

section Example41

lemma nodes_strictMono {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1) :
    StrictMono ![0, x₁, x₂, 1] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def] <;> linarith

/-- Grid partition of $[0, 1]$ with nodes $0 < x_1 < x_2 < 1$ from Example 4.1. -/
noncomputable abbrev exampleGrid {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1) :
    CubeGrid 1 :=
  intervalCubeGrid 3 (by omega) ![0, x₁, x₂, 1] (nodes_strictMono hx₁ hx₁₂ hx₂)

@[simp]
lemma exampleGrid_subdiv {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1) (u : Fin 1) :
    (exampleGrid hx₁ hx₁₂ hx₂).subdiv u = 3 := rfl

@[simp]
lemma exampleGrid_nodes {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1) (u : Fin 1)
    (k : Fin 4) : (exampleGrid hx₁ hx₁₂ hx₂).nodes u k = (![0, x₁, x₂, 1] : Fin 4 → ℝ) k := rfl

lemma cubeLeftEndpoint_exampleGrid {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1) :
    cubeLeftEndpoint (exampleGrid hx₁ hx₁₂ hx₂) 0 = 0 := rfl

lemma cubeRightEndpoint_exampleGrid {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1) :
    cubeRightEndpoint (exampleGrid hx₁ hx₁₂ hx₂) 0 = 1 := rfl

lemma cubeSideLength_exampleGrid {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1) :
    cubeSideLength (exampleGrid hx₁ hx₁₂ hx₂) 0 = 1 := by
  simp [cubeSideLength_def, cubeLeftEndpoint_exampleGrid, cubeRightEndpoint_exampleGrid]

private lemma cubeCoordRatio_exampleGrid {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
    (hx₂ : x₂ < 1) (j : Fin ((exampleGrid hx₁ hx₁₂ hx₂).subdiv 0)) :
    cubeCoordRatio (exampleGrid hx₁ hx₁₂ hx₂) 0 j =
      (![0, x₁, x₂, 1] : Fin 4 → ℝ) ⟨j.1 + 1, by have := j.2; change j.1 < 3 at this; omega⟩ -
        (![0, x₁, x₂, 1] : Fin 4 → ℝ) ⟨j.1, by have := j.2; change j.1 < 3 at this; omega⟩ := by
  rw [cubeCoordRatio_def, cubeSideLength_exampleGrid, div_one]; rfl

lemma mem_cubeBox_exampleGrid_iff {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ cubeBox (exampleGrid hx₁ hx₁₂ hx₂) ↔ x 0 ∈ Icc (0 : ℝ) 1 := by
  simp only [mem_cubeBox_iff]
  exact ⟨fun h ↦ by
      simpa only [cubeLeftEndpoint_exampleGrid, cubeRightEndpoint_exampleGrid] using h 0,
    fun h u ↦ by
      rw [Subsingleton.elim u 0, cubeLeftEndpoint_exampleGrid, cubeRightEndpoint_exampleGrid]
      exact h⟩

/-- All-zero signature $\varepsilon_1 = (0, 0, 0)$ from Example 4.1. -/
def exampleSignature {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1) :
    ∀ u : Fin 1, Fin ((exampleGrid hx₁ hx₁₂ hx₂).subdiv u) → Bool :=
  fun _ _ ↦ false

/-- Interpolation data function $p : \mathbb{R}^1 \to \mathbb{R}$ mapping $0 \mapsto 0$,
$x_1 \mapsto 1/2$, $x_2 \mapsto 1/3$, $1 \mapsto 0$. -/
noncomputable def exampleData (x₁ x₂ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if x 0 = x₁ then (1 / 2 : ℝ) else if x 0 = x₂ then (1 / 3 : ℝ) else 0

lemma exampleData_apply_val (x₁ x₂ t : ℝ) :
    exampleData x₁ x₂ (WithLp.toLp 2 (fun _ ↦ t)) =
      if t = x₁ then (1 / 2 : ℝ) else if t = x₂ then (1 / 3 : ℝ) else 0 := by
  simp [exampleData]

/-- Branch index `(fun _ ↦ k) : CubeIndex (exampleGrid hx₁ hx₁₂ hx₂)` for $k \in \{0, 1, 2\}$. -/
abbrev branchIdx (x₁ x₂ : ℝ) (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1) (k : Fin 3) :
    CubeIndex (exampleGrid hx₁ hx₁₂ hx₂) :=
  fun _ ↦ k

private lemma branchIdx_ext {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    (i : CubeIndex (exampleGrid hx₁ hx₁₂ hx₂)) :
    i = branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ (i 0) :=
  funext fun u ↦ by rw [Subsingleton.elim u 0]

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (k : Fin 3) :
    P k := by
  fin_cases k <;> assumption

private lemma eq_branchIdx_cases {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    (i : CubeIndex (exampleGrid hx₁ hx₁₂ hx₂)) :
    i = branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 0 ∨
      i = branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 1 ∨
      i = branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 2 := by
  have hlt : (i 0).1 < 3 := (i 0).2
  rcases (by omega : (i 0).1 = 0 ∨ (i 0).1 = 1 ∨ (i 0).1 = 2) with h | h | h
  · left; funext u; rw [Subsingleton.elim u 0]; exact Fin.ext h
  · right; left; funext u; rw [Subsingleton.elim u 0]; exact Fin.ext h
  · right; right; funext u; rw [Subsingleton.elim u 0]; exact Fin.ext h

private lemma continuous_rpow_on_box {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    {η : ℝ} (hη : 0 < η) :
    Continuous (fun x : cubeBox (exampleGrid hx₁ hx₁₂ hx₂) ↦ (x.1 0) ^ η) :=
  ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous |>.comp
    continuous_subtype_val).rpow_const fun _ ↦ Or.inr hη.le

/-- Variable vertical scaling family for $f \equiv \sin$ in Example 4.1:
$s_0(x) = \frac{1}{4}\sin(x)$, $s_1(x) = \frac{1}{2}$, $s_2(x) = \frac{3}{4}$. -/
noncomputable def exampleScaleSin {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1) :
    CubeIndex (exampleGrid hx₁ hx₁₂ hx₂) → C(cubeBox (exampleGrid hx₁ hx₁₂ hx₂), ℝ) :=
  fun i ↦
    let c₀ : C(cubeBox (exampleGrid hx₁ hx₁₂ hx₂), ℝ) :=
      ⟨fun x ↦ Real.sin (x.1 0) / 4,
        (Real.continuous_sin.comp ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
          continuous_subtype_val)).div_const 4⟩
    Fin.cases c₀ (fun j ↦ Fin.cases (ContinuousMap.const _ (1 / 2 : ℝ))
      (fun _ ↦ ContinuousMap.const _ (3 / 4 : ℝ)) j) (i 0)

/-- Constant vertical scaling family for $f \equiv 1$ in Example 4.1:
$s_0(x) = \frac{1}{4}$, $s_1(x) = \frac{1}{2}$, $s_2(x) = \frac{3}{4}$. -/
noncomputable def exampleScaleOne {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1) :
    CubeIndex (exampleGrid hx₁ hx₁₂ hx₂) → C(cubeBox (exampleGrid hx₁ hx₁₂ hx₂), ℝ) :=
  fun i ↦ Fin.cases (ContinuousMap.const _ (1 / 4 : ℝ))
    (fun j ↦ Fin.cases (ContinuousMap.const _ (1 / 2 : ℝ))
      (fun _ ↦ ContinuousMap.const _ (3 / 4 : ℝ)) j) (i 0)

/-- Nonlinear offset family in Example 4.1:
$q_0(x) = x^{\eta_1}/2$, $q_1(x) = -x^{\eta_2}/6 + 1/2$, $q_2(x) = -x^{\eta_3}/3 + 1/3$. -/
noncomputable def exampleOffset {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    {η₁ η₂ η₃ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃) :
    CubeIndex (exampleGrid hx₁ hx₁₂ hx₂) → C(cubeBox (exampleGrid hx₁ hx₁₂ hx₂), ℝ) :=
  fun i ↦
    let q₀ : C(cubeBox (exampleGrid hx₁ hx₁₂ hx₂), ℝ) :=
      ⟨fun x ↦ (x.1 0) ^ η₁ / 2, (continuous_rpow_on_box hx₁ hx₁₂ hx₂ hη₁).div_const 2⟩
    let q₁ : C(cubeBox (exampleGrid hx₁ hx₁₂ hx₂), ℝ) :=
      ⟨fun x ↦ -(x.1 0) ^ η₂ / 6 + 1 / 2,
        ((continuous_rpow_on_box hx₁ hx₁₂ hx₂ hη₂).neg.div_const 6).add continuous_const⟩
    let q₂ : C(cubeBox (exampleGrid hx₁ hx₁₂ hx₂), ℝ) :=
      ⟨fun x ↦ -(x.1 0) ^ η₃ / 3 + 1 / 3,
        ((continuous_rpow_on_box hx₁ hx₁₂ hx₂ hη₃).neg.div_const 3).add continuous_const⟩
    Fin.cases q₀ (fun j ↦ Fin.cases q₁ (fun _ ↦ q₂) j) (i 0)

@[simp] lemma exampleScaleSin_0 {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    (x : cubeBox (exampleGrid hx₁ hx₁₂ hx₂)) :
    exampleScaleSin hx₁ hx₁₂ hx₂ (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 0) x =
      Real.sin (x.1 0) / 4 := by rfl
@[simp] lemma exampleScaleSin_1 {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    (x : cubeBox (exampleGrid hx₁ hx₁₂ hx₂)) :
    exampleScaleSin hx₁ hx₁₂ hx₂ (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 1) x = 1 / 2 := by rfl
@[simp] lemma exampleScaleSin_2 {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    (x : cubeBox (exampleGrid hx₁ hx₁₂ hx₂)) :
    exampleScaleSin hx₁ hx₁₂ hx₂ (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 2) x = 3 / 4 := by rfl

@[simp] lemma exampleScaleOne_0 {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    (x : cubeBox (exampleGrid hx₁ hx₁₂ hx₂)) :
    exampleScaleOne hx₁ hx₁₂ hx₂ (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 0) x = 1 / 4 := by rfl
@[simp] lemma exampleScaleOne_1 {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    (x : cubeBox (exampleGrid hx₁ hx₁₂ hx₂)) :
    exampleScaleOne hx₁ hx₁₂ hx₂ (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 1) x = 1 / 2 := by rfl
@[simp] lemma exampleScaleOne_2 {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    (x : cubeBox (exampleGrid hx₁ hx₁₂ hx₂)) :
    exampleScaleOne hx₁ hx₁₂ hx₂ (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 2) x = 3 / 4 := by rfl

@[simp] lemma exampleOffset_0 {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    {η₁ η₂ η₃ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (x : cubeBox (exampleGrid hx₁ hx₁₂ hx₂)) :
    exampleOffset hx₁ hx₁₂ hx₂ hη₁ hη₂ hη₃ (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 0) x =
      (x.1 0) ^ η₁ / 2 := by rfl
@[simp] lemma exampleOffset_1 {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    {η₁ η₂ η₃ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (x : cubeBox (exampleGrid hx₁ hx₁₂ hx₂)) :
    exampleOffset hx₁ hx₁₂ hx₂ hη₁ hη₂ hη₃ (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 1) x =
      -(x.1 0) ^ η₂ / 6 + 1 / 2 := by rfl
@[simp] lemma exampleOffset_2 {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    {η₁ η₂ η₃ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (x : cubeBox (exampleGrid hx₁ hx₁₂ hx₂)) :
    exampleOffset hx₁ hx₁₂ hx₂ hη₁ hη₂ hη₃ (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 2) x =
      -(x.1 0) ^ η₃ / 3 + 1 / 3 := by rfl

private lemma exampleData_zero {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) :
    exampleData x₁ x₂ (WithLp.toLp 2 (fun _ ↦ 0)) = 0 := by
  simp [exampleData, hx₁.ne, (hx₁.trans hx₁₂).ne]

private lemma exampleData_one {x₁ x₂ : ℝ} (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1) :
    exampleData x₁ x₂ (WithLp.toLp 2 (fun _ ↦ 1)) = 0 := by
  simp [exampleData, (hx₁₂.trans hx₂).ne', hx₂.ne']

private lemma exampleData_x1 (x₁ x₂ : ℝ) :
    exampleData x₁ x₂ (WithLp.toLp 2 (fun _ ↦ x₁)) = 1 / 2 := by
  simp [exampleData]

private lemma exampleData_x2 {x₁ x₂ : ℝ} (hx₁₂ : x₁ < x₂) :
    exampleData x₁ x₂ (WithLp.toLp 2 (fun _ ↦ x₂)) = 1 / 3 := by
  simp [exampleData, hx₁₂.ne']

lemma isJoinUp_exampleScaleSin {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    {η₁ η₂ η₃ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃) :
    IsJoinUp (cubeBox (exampleGrid hx₁ hx₁₂ hx₂))
      (cubeIFSMap (exampleGrid hx₁ hx₁₂ hx₂) (exampleSignature hx₁ hx₁₂ hx₂))
      (cubeCorners (exampleGrid hx₁ hx₁₂ hx₂))
      (exampleData x₁ x₂) (exampleScaleSin hx₁ hx₁₂ hx₂)
      (exampleOffset hx₁ hx₁₂ hx₂ hη₁ hη₂ hη₃) := by
  intro i x hx
  have hx0 : x.1 0 = 0 ∨ x.1 0 = 1 := by
    have h0 := hx 0
    simpa only [cubeLeftEndpoint_exampleGrid, cubeRightEndpoint_exampleGrid] using h0
  have hl0 : ∀ k : Fin 3,
      cubeIFSMap (exampleGrid hx₁ hx₁₂ hx₂) (exampleSignature hx₁ hx₁₂ hx₂)
        (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ k) (WithLp.toLp 2 (fun _ ↦ (0 : ℝ))) =
        WithLp.toLp 2 (fun _ ↦ (![0, x₁, x₂, 1] : Fin 4 → ℝ) k.castSucc) := fun k ↦ by
    ext u; rw [Subsingleton.elim u 0, cubeIFSMap_apply, ← cubeLeftEndpoint_exampleGrid hx₁ hx₁₂ hx₂,
      cubeCoordMap_leftEndpoint]; rfl
  have hl1 : ∀ k : Fin 3,
      cubeIFSMap (exampleGrid hx₁ hx₁₂ hx₂) (exampleSignature hx₁ hx₁₂ hx₂)
        (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ k) (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) =
        WithLp.toLp 2 (fun _ ↦ (![0, x₁, x₂, 1] : Fin 4 → ℝ) k.succ) := fun k ↦ by
    ext u; rw [Subsingleton.elim u 0, cubeIFSMap_apply,
      ← cubeRightEndpoint_exampleGrid hx₁ hx₁₂ hx₂, cubeCoordMap_rightEndpoint]; rfl
  have hmem0 : WithLp.toLp 2 (fun _ ↦ (0 : ℝ)) ∈ cubeBox (exampleGrid hx₁ hx₁₂ hx₂) :=
    (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mpr ⟨le_rfl, zero_le_one⟩
  have hmem1 : WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) ∈ cubeBox (exampleGrid hx₁ hx₁₂ hx₂) :=
    (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mpr ⟨zero_le_one, le_rfl⟩
  rcases eq_branchIdx_cases hx₁ hx₁₂ hx₂ i with rfl | rfl | rfl
  · rcases hx0 with h0 | h1
    · have hxeq : x = ⟨WithLp.toLp 2 (fun _ ↦ (0 : ℝ)), hmem0⟩ :=
        Subtype.ext (by ext u; rw [Subsingleton.elim u 0]; exact h0)
      rw [hxeq, exampleOffset_0, exampleScaleSin_0, hl0 0]
      simp [exampleData_zero hx₁ hx₁₂, hη₁.ne']
    · have hxeq : x = ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), hmem1⟩ :=
        Subtype.ext (by ext u; rw [Subsingleton.elim u 0]; exact h1)
      rw [hxeq, exampleOffset_0, exampleScaleSin_0, hl1 0]
      simp [exampleData_one hx₁₂ hx₂, exampleData_x1]
  · rcases hx0 with h0 | h1
    · have hxeq : x = ⟨WithLp.toLp 2 (fun _ ↦ (0 : ℝ)), hmem0⟩ :=
        Subtype.ext (by ext u; rw [Subsingleton.elim u 0]; exact h0)
      rw [hxeq, exampleOffset_1, exampleScaleSin_1, hl0 1]
      simp [exampleData_zero hx₁ hx₁₂, exampleData_x1, hη₂.ne']
    · have hxeq : x = ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), hmem1⟩ :=
        Subtype.ext (by ext u; rw [Subsingleton.elim u 0]; exact h1)
      rw [hxeq, exampleOffset_1, exampleScaleSin_1, hl1 1]
      simp [exampleData_one hx₁₂ hx₂, exampleData_x2 hx₁₂]; norm_num
  · rcases hx0 with h0 | h1
    · have hxeq : x = ⟨WithLp.toLp 2 (fun _ ↦ (0 : ℝ)), hmem0⟩ :=
        Subtype.ext (by ext u; rw [Subsingleton.elim u 0]; exact h0)
      rw [hxeq, exampleOffset_2, exampleScaleSin_2, hl0 2]
      simp [exampleData_zero hx₁ hx₁₂, exampleData_x2 hx₁₂, hη₃.ne']
    · have hxeq : x = ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), hmem1⟩ :=
        Subtype.ext (by ext u; rw [Subsingleton.elim u 0]; exact h1)
      rw [hxeq, exampleOffset_2, exampleScaleSin_2, hl1 2]
      simp [exampleData_one hx₁₂ hx₂]; norm_num

lemma isJoinUp_exampleScaleOne {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    {η₁ η₂ η₃ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃) :
    IsJoinUp (cubeBox (exampleGrid hx₁ hx₁₂ hx₂))
      (cubeIFSMap (exampleGrid hx₁ hx₁₂ hx₂) (exampleSignature hx₁ hx₁₂ hx₂))
      (cubeCorners (exampleGrid hx₁ hx₁₂ hx₂))
      (exampleData x₁ x₂) (exampleScaleOne hx₁ hx₁₂ hx₂)
      (exampleOffset hx₁ hx₁₂ hx₂ hη₁ hη₂ hη₃) := by
  intro i x hx
  have hx0 : x.1 0 = 0 ∨ x.1 0 = 1 := by
    have h0 := hx 0
    simpa only [cubeLeftEndpoint_exampleGrid, cubeRightEndpoint_exampleGrid] using h0
  have hl0 : ∀ k : Fin 3,
      cubeIFSMap (exampleGrid hx₁ hx₁₂ hx₂) (exampleSignature hx₁ hx₁₂ hx₂)
        (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ k) (WithLp.toLp 2 (fun _ ↦ (0 : ℝ))) =
        WithLp.toLp 2 (fun _ ↦ (![0, x₁, x₂, 1] : Fin 4 → ℝ) k.castSucc) := fun k ↦ by
    ext u; rw [Subsingleton.elim u 0, cubeIFSMap_apply, ← cubeLeftEndpoint_exampleGrid hx₁ hx₁₂ hx₂,
      cubeCoordMap_leftEndpoint]; rfl
  have hl1 : ∀ k : Fin 3,
      cubeIFSMap (exampleGrid hx₁ hx₁₂ hx₂) (exampleSignature hx₁ hx₁₂ hx₂)
        (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ k) (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) =
        WithLp.toLp 2 (fun _ ↦ (![0, x₁, x₂, 1] : Fin 4 → ℝ) k.succ) := fun k ↦ by
    ext u; rw [Subsingleton.elim u 0, cubeIFSMap_apply,
      ← cubeRightEndpoint_exampleGrid hx₁ hx₁₂ hx₂, cubeCoordMap_rightEndpoint]; rfl
  have hmem0 : WithLp.toLp 2 (fun _ ↦ (0 : ℝ)) ∈ cubeBox (exampleGrid hx₁ hx₁₂ hx₂) :=
    (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mpr ⟨le_rfl, zero_le_one⟩
  have hmem1 : WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) ∈ cubeBox (exampleGrid hx₁ hx₁₂ hx₂) :=
    (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mpr ⟨zero_le_one, le_rfl⟩
  rcases eq_branchIdx_cases hx₁ hx₁₂ hx₂ i with rfl | rfl | rfl
  · rcases hx0 with h0 | h1
    · have hxeq : x = ⟨WithLp.toLp 2 (fun _ ↦ (0 : ℝ)), hmem0⟩ :=
        Subtype.ext (by ext u; rw [Subsingleton.elim u 0]; exact h0)
      rw [hxeq, exampleOffset_0, exampleScaleOne_0, hl0 0]
      simp [exampleData_zero hx₁ hx₁₂, hη₁.ne']
    · have hxeq : x = ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), hmem1⟩ :=
        Subtype.ext (by ext u; rw [Subsingleton.elim u 0]; exact h1)
      rw [hxeq, exampleOffset_0, exampleScaleOne_0, hl1 0]
      simp [exampleData_one hx₁₂ hx₂, exampleData_x1]
  · rcases hx0 with h0 | h1
    · have hxeq : x = ⟨WithLp.toLp 2 (fun _ ↦ (0 : ℝ)), hmem0⟩ :=
        Subtype.ext (by ext u; rw [Subsingleton.elim u 0]; exact h0)
      rw [hxeq, exampleOffset_1, exampleScaleOne_1, hl0 1]
      simp [exampleData_zero hx₁ hx₁₂, exampleData_x1, hη₂.ne']
    · have hxeq : x = ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), hmem1⟩ :=
        Subtype.ext (by ext u; rw [Subsingleton.elim u 0]; exact h1)
      rw [hxeq, exampleOffset_1, exampleScaleOne_1, hl1 1]
      simp [exampleData_one hx₁₂ hx₂, exampleData_x2 hx₁₂]; norm_num
  · rcases hx0 with h0 | h1
    · have hxeq : x = ⟨WithLp.toLp 2 (fun _ ↦ (0 : ℝ)), hmem0⟩ :=
        Subtype.ext (by ext u; rw [Subsingleton.elim u 0]; exact h0)
      rw [hxeq, exampleOffset_2, exampleScaleOne_2, hl0 2]
      simp [exampleData_zero hx₁ hx₁₂, exampleData_x2 hx₁₂, hη₃.ne']
    · have hxeq : x = ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), hmem1⟩ :=
        Subtype.ext (by ext u; rw [Subsingleton.elim u 0]; exact h1)
      rw [hxeq, exampleOffset_2, exampleScaleOne_2, hl1 2]
      simp [exampleData_one hx₁₂ hx₂]; norm_num

lemma maxScaleNorm_exampleScaleSin_lt_one {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
    (hx₂ : x₂ < 1) :
    maxScaleNorm (exampleScaleSin hx₁ hx₁₂ hx₂) < 1 := by
  refine maxScaleNorm_lt_one_iff.mpr fun i ↦ ?_
  rcases eq_branchIdx_cases hx₁ hx₁₂ hx₂ i with rfl | rfl | rfl
  · refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by norm_num)).mpr fun x ↦ ?_)
      (by norm_num : (1 / 4 : ℝ) < 1)
    rw [exampleScaleSin_0, Real.norm_eq_abs, abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by norm_num)
  · rw [norm_eq_abs_of_const (cubeBox_nonempty _) (c := 1 / 2)
      (exampleScaleSin_1 hx₁ hx₁₂ hx₂)]; norm_num
  · rw [norm_eq_abs_of_const (cubeBox_nonempty _) (c := 3 / 4)
      (exampleScaleSin_2 hx₁ hx₁₂ hx₂)]; norm_num

lemma maxScaleNorm_exampleScaleOne_lt_one {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
    (hx₂ : x₂ < 1) :
    maxScaleNorm (exampleScaleOne hx₁ hx₁₂ hx₂) < 1 := by
  refine maxScaleNorm_lt_one_iff.mpr fun i ↦ ?_
  rcases eq_branchIdx_cases hx₁ hx₁₂ hx₂ i with rfl | rfl | rfl
  · rw [norm_eq_abs_of_const (cubeBox_nonempty _) (c := 1 / 4)
      (exampleScaleOne_0 hx₁ hx₁₂ hx₂)]; norm_num
  · rw [norm_eq_abs_of_const (cubeBox_nonempty _) (c := 1 / 2)
      (exampleScaleOne_1 hx₁ hx₁₂ hx₂)]; norm_num
  · rw [norm_eq_abs_of_const (cubeBox_nonempty _) (c := 3 / 4)
      (exampleScaleOne_2 hx₁ hx₁₂ hx₂)]; norm_num

/-- Unique FIF $f^*$ for $f \equiv \sin$ in Example 4.1. -/
noncomputable def exampleFIFSin {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    {η₁ η₂ η₃ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃) :
    C(cubeBox (exampleGrid hx₁ hx₁₂ hx₂), ℝ) :=
  let G := exampleGrid hx₁ hx₁₂ hx₂
  let ε := exampleSignature hx₁ hx₁₂ hx₂
  fractalInterpFun (iUnion_cubeIFSMap_cubeBox G ε) (continuous_cubeIFSMap G ε)
    (fun i ↦ (injective_cubeIFSMap G ε i).injOn) (finite_cubeCorners G)
    (cubeCorners_subset_cubeBox G)
    (by rw [interpNodes_cubeIFSMap_cubeCorners]; exact cubeCorners_subset_cubeGridSet G)
    (isJoinUp_exampleScaleSin hx₁ hx₁₂ hx₂ hη₁ hη₂ hη₃)
    (isRBWellDefined_cubeGrid_dim_one G ε (isJoinUp_exampleScaleSin hx₁ hx₁₂ hx₂ hη₁ hη₂ hη₃))
    (maxScaleNorm_exampleScaleSin_lt_one hx₁ hx₁₂ hx₂)

/-- Unique FIF $f^*$ for $f \equiv 1$ in Example 4.1. -/
noncomputable def exampleFIFOne {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    {η₁ η₂ η₃ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃) :
    C(cubeBox (exampleGrid hx₁ hx₁₂ hx₂), ℝ) :=
  let G := exampleGrid hx₁ hx₁₂ hx₂
  let ε := exampleSignature hx₁ hx₁₂ hx₂
  fractalInterpFun (iUnion_cubeIFSMap_cubeBox G ε) (continuous_cubeIFSMap G ε)
    (fun i ↦ (injective_cubeIFSMap G ε i).injOn) (finite_cubeCorners G)
    (cubeCorners_subset_cubeBox G)
    (by rw [interpNodes_cubeIFSMap_cubeCorners]; exact cubeCorners_subset_cubeGridSet G)
    (isJoinUp_exampleScaleOne hx₁ hx₁₂ hx₂ hη₁ hη₂ hη₃)
    (isRBWellDefined_cubeGrid_dim_one G ε (isJoinUp_exampleScaleOne hx₁ hx₁₂ hx₂ hη₁ hη₂ hη₃))
    (maxScaleNorm_exampleScaleOne_lt_one hx₁ hx₁₂ hx₂)

/-- Exact total scaling norm $\gamma = \frac{5 + \sin 1}{4}$ for $f \equiv \sin$ in Example 4.1. -/
theorem example_scaleNormSum_sin {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1) :
    scaleNormSum (exampleScaleSin hx₁ hx₁₂ hx₂) = (5 + Real.sin 1) / 4 := by
  let G := exampleGrid hx₁ hx₁₂ hx₂
  let s := exampleScaleSin hx₁ hx₁₂ hx₂
  have h1pi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  have h1_pi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have hnorm0 : ‖s (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 0)‖ = Real.sin 1 / 4 := by
    refine le_antisymm ?_ ?_
    · refine (ContinuousMap.norm_le _
        (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi zero_le_one h1pi.le)
          (by norm_num))).mpr fun x ↦ ?_
      have hx0 : x.1 0 ∈ Icc (0 : ℝ) 1 := (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mp x.2
      rw [exampleScaleSin_0, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx0.1 (hx0.2.trans h1pi.le)),
        abs_of_pos (four_pos : (0 : ℝ) < 4)]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [hx0.1, Real.pi_pos], hx0.2.trans h1_pi2⟩
        ⟨by linarith [Real.pi_pos], h1_pi2⟩ hx0.2
    · let pt : cubeBox G := ⟨WithLp.toLp 2 (fun _ ↦ 1),
        (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mpr ⟨zero_le_one, le_rfl⟩⟩
      have hle := (s (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 0)).norm_coe_le_norm pt
      have hpt : (s (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 0)) pt = Real.sin 1 / 4 := rfl
      rw [hpt, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.sin_pos_of_pos_of_lt_pi zero_lt_one h1pi),
        abs_of_pos (four_pos : (0 : ℝ) < 4)] at hle
      exact hle
  have hnorm1 : ‖s (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 1)‖ = 1 / 2 := by
    rw [norm_eq_abs_of_const (cubeBox_nonempty _) (c := 1 / 2)
      (exampleScaleSin_1 hx₁ hx₁₂ hx₂)]; norm_num
  have hnorm2 : ‖s (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 2)‖ = 3 / 4 := by
    rw [norm_eq_abs_of_const (cubeBox_nonempty _) (c := 3 / 4)
      (exampleScaleSin_2 hx₁ hx₁₂ hx₂)]; norm_num
  have hsum : ∑ i : CubeIndex G, ‖s i‖ =
      ‖s (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 0)‖ + ‖s (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 1)‖ +
        ‖s (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 2)‖ := by
    have heq : ∑ i : CubeIndex G, ‖s i‖ =
        ∑ k : Fin 3, ‖s (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ k)‖ :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun i ↦ by
        rw [branchIdx_ext hx₁ hx₁₂ hx₂ i]; rfl
    rw [heq, Fin.sum_univ_three]
  rw [scaleNormSum_def, hsum, hnorm0, hnorm1, hnorm2]; ring

/-- Exact calculation $\gamma = \frac{3}{2}$ for $f \equiv 1$ in Example 4.1. -/
theorem example_scaleNormSum_one {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1) :
    scaleNormSum (exampleScaleOne hx₁ hx₁₂ hx₂) = 3 / 2 := by
  let G := exampleGrid hx₁ hx₁₂ hx₂
  let s := exampleScaleOne hx₁ hx₁₂ hx₂
  have hnorm0 : ‖s (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 0)‖ = 1 / 4 := by
    rw [norm_eq_abs_of_const (cubeBox_nonempty _) (c := 1 / 4)
      (exampleScaleOne_0 hx₁ hx₁₂ hx₂)]; norm_num
  have hnorm1 : ‖s (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 1)‖ = 1 / 2 := by
    rw [norm_eq_abs_of_const (cubeBox_nonempty _) (c := 1 / 2)
      (exampleScaleOne_1 hx₁ hx₁₂ hx₂)]; norm_num
  have hnorm2 : ‖s (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 2)‖ = 3 / 4 := by
    rw [norm_eq_abs_of_const (cubeBox_nonempty _) (c := 3 / 4)
      (exampleScaleOne_2 hx₁ hx₁₂ hx₂)]; norm_num
  have hsum : ∑ i : CubeIndex G, ‖s i‖ =
      ‖s (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 0)‖ + ‖s (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 1)‖ +
        ‖s (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 2)‖ := by
    have heq : ∑ i : CubeIndex G, ‖s i‖ =
        ∑ k : Fin 3, ‖s (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ k)‖ :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun i ↦ by
        rw [branchIdx_ext hx₁ hx₁₂ hx₂ i]; rfl
    rw [heq, Fin.sum_univ_three]
  rw [scaleNormSum_def, hsum, hnorm0, hnorm1, hnorm2]; norm_num

/-- **Erratum counterexample 1**: In Example 4.1 (`boxdimfifa.tex`, line 616), $\gamma = 3/2$ fails
for $f \equiv \sin$ since $\sin 1 < 1$ implies $\gamma = \frac{5 + \sin 1}{4} < \frac{3}{2}$. -/
theorem example_scaleNormSum_sin_ne_three_halves {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
    (hx₂ : x₂ < 1) :
    scaleNormSum (exampleScaleSin hx₁ hx₁₂ hx₂) ≠ 3 / 2 := by
  rw [example_scaleNormSum_sin]
  have hsin_lt : Real.sin 1 < 1 := Real.sin_lt (by norm_num : (0 : ℝ) < 1)
  linarith

/-- **Erratum counterexample 2**: When $f \equiv \sin$ with $(x_1, x_2) = (4/15, 3/5)$
($\Lambda = 5/2$), the text claims (`boxdimfifa.tex`, line 617) $\gamma \le 3 / \Lambda^\eta$ iff
$\eta \le \log_\Lambda 2$. At $\eta = 0.77 > \log_{5/2} 2 \approx 0.7565$, we still have
$\gamma = \frac{5 + \sin 1}{4} < 3 / (5/2)^{0.77}$, so the upper bound falls in Theorem 4.1(i)
($1 - \eta + \log_{5/2} 3$), contradicting the stated threshold $\log_{5/2} 2$. -/
theorem example_sin_critical_threshold_discrepancy :
    let x₁ : ℝ := 4 / 15
    let x₂ : ℝ := 3 / 5
    let hx₁ : 0 < x₁ := by norm_num
    let hx₁₂ : x₁ < x₂ := by norm_num
    let hx₂ : x₂ < 1 := by norm_num
    let Λ : ℝ := 5 / 2
    let η : ℝ := 77 / 100
    Real.logb Λ 2 < η ∧
      scaleNormSum (exampleScaleSin hx₁ hx₁₂ hx₂) < 3 / Λ ^ η := by
  intro x₁ x₂ hx₁ hx₁₂ hx₂ Λ η
  have hΛ : Λ = 5 / 2 := rfl
  have hΛ1 : 1 < Λ := by rw [hΛ]; norm_num
  have hlogΛ : 0 < Real.log Λ := Real.log_pos hΛ1
  have hfirst : Real.logb Λ 2 < η := by
    rw [Real.logb, div_lt_iff₀ hlogΛ, ← Real.log_rpow (zero_lt_one.trans hΛ1)]
    refine Real.log_lt_log two_pos ?_
    rw [show η = (77 : ℝ) / 100 by rfl, ← Real.rpow_lt_rpow_iff
      (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 2) _).le
      (by norm_num : (0 : ℝ) < 100),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    norm_num
  have hsin_ub : Real.sin 1 ≤ 253 / 300 := by
    have hsb := (abs_le.mp (Real.sin_bound (x := 1) (by norm_num))).2
    norm_num at hsb
    linarith
  have hsecond : scaleNormSum (exampleScaleSin hx₁ hx₁₂ hx₂) < 3 / Λ ^ η := by
    rw [example_scaleNormSum_sin]
    have hpow : Λ ^ η < 204 / 100 := by
      rw [show η = (77 : ℝ) / 100 by rfl, ← Real.rpow_lt_rpow_iff
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 2) _).le
        (by norm_num : (0 : ℝ) ≤ 204 / 100) (by norm_num : (0 : ℝ) < 100),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5 / 2)]
      norm_num
    have hdiv_gt : 3 / (204 / 100 : ℝ) < 3 / Λ ^ η :=
      div_lt_div_of_pos_left (by norm_num) (Real.rpow_pos_of_pos (zero_lt_one.trans hΛ1) η) hpow
    linarith
  exact ⟨hfirst, hsecond⟩

private lemma exampleScaleSin_memOsc {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    {η₁ : ℝ} (hη₁ : η₁ ∈ Ioc (0 : ℝ) 1) (i : CubeIndex (exampleGrid hx₁ hx₁₂ hx₂)) :
    let G := exampleGrid hx₁ hx₁₂ hx₂
    let ε := exampleSignature hx₁ hx₁₂ hx₂
    MemOscSpace (cubeBox G) (cubeIFSMap G ε) (cubeIFSContractRatio G) η₁
      (exampleScaleSin hx₁ hx₁₂ hx₂ i) := by
  intro G ε
  have hr0 : ∀ j, 0 < cubeIFSContractRatio G j := fun j ↦ cubeIFSContractRatio_pos G le_rfl j
  have hc : ∀ j, IsContractionWith (cubeIFSContractRatio G j) (cubeIFSMap G ε j) := fun j ↦
    isContractionWith_cubeIFSMap G le_rfl (fun _ ↦ by dsimp [G]; simp) ε j
  have hlK : ∀ j, MapsTo (cubeIFSMap G ε j) (cubeBox G) (cubeBox G) :=
    mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε)
  rcases eq_branchIdx_cases hx₁ hx₁₂ hx₂ i with rfl | rfl | rfl
  · change MemOscSpace (cubeBox G) (cubeIFSMap G ε) (cubeIFSContractRatio G) η₁
      ((cubeBox G).domRestrict fun x ↦ Real.sin (x 0) / 4)
    refine memOscSpace_of_lipschitzOnWith (isCompact_cubeBox G) (cubeBox_nonempty G) hr0 hc hlK
      (C := (1 : ℝ≥0)) ?_ ⟨hη₁.1.le, hη₁.2⟩
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    change |Real.sin (x 0) / 4 - Real.sin (y 0) / 4| ≤ 1 * dist x y
    rw [one_mul, ← sub_div, abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4)]
    have hlip := (Real.lipschitzWith_sin.dist_le_mul (x 0) (y 0))
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hlip
    have hcoord : |x 0 - y 0| ≤ dist x y := by
      rw [← Real.norm_eq_abs, dist_eq_norm]; exact PiLp.norm_apply_le (x - y) 0
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans (hlip.trans hcoord)
  · change MemOscSpace (cubeBox G) (cubeIFSMap G ε) (cubeIFSContractRatio G) η₁ (fun _ ↦ 1 / 2)
    exact memOscSpace_const (cubeBox_nonempty G) hlK _ η₁ (1 / 2)
  · change MemOscSpace (cubeBox G) (cubeIFSMap G ε) (cubeIFSContractRatio G) η₁ (fun _ ↦ 3 / 4)
    exact memOscSpace_const (cubeBox_nonempty _) hlK _ η₁ (3 / 4)

private lemma rpow_holder_on_Icc {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ α - b ^ α| ≤ |a - b| ^ α := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow ha hab hα0.le)),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]
    have hsub := Real.rpow_add_le_add_rpow ha (sub_nonneg.mpr hab) hα0.le hα1
    rw [add_sub_cancel] at hsub
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba hα0.le)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    have hsub := Real.rpow_add_le_add_rpow hb (sub_nonneg.mpr hba) hα0.le hα1
    rw [add_sub_cancel] at hsub
    linarith

private lemma exampleOffset_memOsc {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    {η₁ η₂ η₃ : ℝ} (hη₁ : η₁ ∈ Ioc (0 : ℝ) 1) (hη₂ : 1 ≤ η₂) (hη₃ : 1 ≤ η₃)
    (i : CubeIndex (exampleGrid hx₁ hx₁₂ hx₂)) :
    let G := exampleGrid hx₁ hx₁₂ hx₂
    let ε := exampleSignature hx₁ hx₁₂ hx₂
    MemOscSpace (cubeBox G) (cubeIFSMap G ε) (cubeIFSContractRatio G) η₁
      (exampleOffset hx₁ hx₁₂ hx₂ hη₁.1 (zero_lt_one.trans_le hη₂)
        (zero_lt_one.trans_le hη₃) i) := by
  intro G ε
  have hr0 : ∀ j, 0 < cubeIFSContractRatio G j := fun j ↦ cubeIFSContractRatio_pos G le_rfl j
  have hc : ∀ j, IsContractionWith (cubeIFSContractRatio G j) (cubeIFSMap G ε j) := fun j ↦
    isContractionWith_cubeIFSMap G le_rfl (fun _ ↦ by dsimp [G]; simp) ε j
  have hlK : ∀ j, MapsTo (cubeIFSMap G ε j) (cubeBox G) (cubeBox G) :=
    mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε)
  have hη₂pos : 0 < η₂ := zero_lt_one.trans_le hη₂
  have hη₃pos : 0 < η₃ := zero_lt_one.trans_le hη₃
  rcases eq_branchIdx_cases hx₁ hx₁₂ hx₂ i with rfl | rfl | rfl
  · refine memOscSpace_of_isHolderWithExp (isCompact_cubeBox G) (cubeBox_nonempty G) hr0 hc hlK
      ⟨⟨hη₁.1, hη₁.2⟩, 1 / 2, by norm_num, fun x y ↦ ?_⟩
    have hx0 := (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mp x.2
    have hy0 := (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mp y.2
    have hx' : x.1 ∈ cubeBox (exampleGrid hx₁ hx₁₂ hx₂) := x.2
    have hy' : y.1 ∈ cubeBox (exampleGrid hx₁ hx₁₂ hx₂) := y.2
    change |(exampleOffset hx₁ hx₁₂ hx₂ hη₁.1 hη₂pos hη₃pos
      (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 0)) ⟨x.1, hx'⟩ -
      (exampleOffset hx₁ hx₁₂ hx₂ hη₁.1 hη₂pos hη₃pos
        (branchIdx x₁ x₂ hx₁ hx₁₂ hx₂ 0)) ⟨y.1, hy'⟩| ≤ 1 / 2 * dist x y ^ η₁
    rw [exampleOffset_0, exampleOffset_0, ← sub_div, abs_div,
      abs_of_pos (a := (2 : ℝ)) two_pos, div_eq_mul_inv, ← one_div, mul_comm _ (1 / 2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hcoord : |x.1 0 - y.1 0| ≤ dist x y := by
      change |x.1 0 - y.1 0| ≤ dist x.1 y.1
      rw [← Real.norm_eq_abs, dist_eq_norm]; exact PiLp.norm_apply_le (x.1 - y.1) 0
    exact (rpow_holder_on_Icc hη₁.1 hη₁.2 hx0.1 hy0.1).trans
      (Real.rpow_le_rpow (abs_nonneg _) hcoord hη₁.1.le)
  · change MemOscSpace (cubeBox G) (cubeIFSMap G ε) (cubeIFSContractRatio G) η₁
      ((cubeBox G).domRestrict fun x ↦ -(x 0) ^ η₂ / 6 + 1 / 2)
    refine memOscSpace_of_lipschitzOnWith (isCompact_cubeBox G) (cubeBox_nonempty G) hr0 hc hlK
      (C := Real.toNNReal (η₂ / 6)) ?_ ⟨hη₁.1.le, hη₁.2⟩
    have hLip : LipschitzOnWith (Real.toNNReal η₂) (fun t : ℝ ↦ t ^ η₂) (Icc 0 1) := by
      refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ) (fun t _ ↦
          (Real.hasDerivAt_rpow_const (Or.inr hη₂)).differentiableAt)
        (fun t ht ↦ ?_) (convex_Icc 0 1)
      rw [Real.deriv_rpow_const, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hη₂pos.le, abs_of_nonneg (Real.rpow_nonneg ht.1 _),
        Real.coe_toNNReal _ hη₂pos.le]
      have hle1 : t ^ (η₂ - 1) ≤ 1 := Real.rpow_le_one ht.1 ht.2 (sub_nonneg.mpr hη₂)
      nlinarith
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
    have hx0 := (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mp hx
    have hy0 := (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mp hy
    change |(-(x 0) ^ η₂ / 6 + 1 / 2) - (-(y 0) ^ η₂ / 6 + 1 / 2)| ≤ (η₂ / 6) * dist x y
    have hrew : (-(x 0) ^ η₂ / 6 + 1 / 2) - (-(y 0) ^ η₂ / 6 + 1 / 2) =
        -((x 0) ^ η₂ - (y 0) ^ η₂) / 6 := by ring
    rw [hrew, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hdl := hLip.dist_le_mul (x 0) hx0 (y 0) hy0
    rw [Real.coe_toNNReal _ hη₂pos.le, Real.dist_eq, Real.dist_eq] at hdl
    have hcoord : |x 0 - y 0| ≤ dist x y := by
      rw [← Real.norm_eq_abs, dist_eq_norm]; exact PiLp.norm_apply_le (x - y) 0
    have hdiv6 : |x 0 ^ η₂ - y 0 ^ η₂| / 6 ≤ (η₂ * dist x y) / 6 :=
      div_le_div_of_nonneg_right (hdl.trans (mul_le_mul_of_nonneg_left hcoord hη₂pos.le))
        (by norm_num)
    linarith
  · change MemOscSpace (cubeBox G) (cubeIFSMap G ε) (cubeIFSContractRatio G) η₁
      ((cubeBox G).domRestrict fun x ↦ -(x 0) ^ η₃ / 3 + 1 / 3)
    refine memOscSpace_of_lipschitzOnWith (isCompact_cubeBox G) (cubeBox_nonempty G) hr0 hc hlK
      (C := Real.toNNReal (η₃ / 3)) ?_ ⟨hη₁.1.le, hη₁.2⟩
    have hLip : LipschitzOnWith (Real.toNNReal η₃) (fun t : ℝ ↦ t ^ η₃) (Icc 0 1) := by
      refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ) (fun t _ ↦
          (Real.hasDerivAt_rpow_const (Or.inr hη₃)).differentiableAt)
        (fun t ht ↦ ?_) (convex_Icc 0 1)
      rw [Real.deriv_rpow_const, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hη₃pos.le, abs_of_nonneg (Real.rpow_nonneg ht.1 _),
        Real.coe_toNNReal _ hη₃pos.le]
      have hle1 : t ^ (η₃ - 1) ≤ 1 := Real.rpow_le_one ht.1 ht.2 (sub_nonneg.mpr hη₃)
      nlinarith
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
    have hx0 := (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mp hx
    have hy0 := (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mp hy
    change |(-(x 0) ^ η₃ / 3 + 1 / 3) - (-(y 0) ^ η₃ / 3 + 1 / 3)| ≤ (η₃ / 3) * dist x y
    have hrew : (-(x 0) ^ η₃ / 3 + 1 / 3) - (-(y 0) ^ η₃ / 3 + 1 / 3) =
        -((x 0) ^ η₃ - (y 0) ^ η₃) / 3 := by ring
    rw [hrew, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hdl := hLip.dist_le_mul (x 0) hx0 (y 0) hy0
    rw [Real.coe_toNNReal _ hη₃pos.le, Real.dist_eq, Real.dist_eq] at hdl
    have hcoord : |x 0 - y 0| ≤ dist x y := by
      rw [← Real.norm_eq_abs, dist_eq_norm]; exact PiLp.norm_apply_le (x - y) 0
    have hdiv3 : |x 0 ^ η₃ - y 0 ^ η₃| / 3 ≤ (η₃ * dist x y) / 3 :=
      div_le_div_of_nonneg_right (hdl.trans (mul_le_mul_of_nonneg_left hcoord hη₃pos.le))
        (by norm_num)
    linarith

private lemma exampleOffset_concave {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    {η₁ η₂ η₃ : ℝ} (hη₁ : η₁ ∈ Ioc (0 : ℝ) 1) (hη₂ : 1 ≤ η₂) (hη₃ : 1 ≤ η₃)
    (i : CubeIndex (exampleGrid hx₁ hx₁₂ hx₂)) :
    IsCoordConcaveOnK (cubeBox (exampleGrid hx₁ hx₁₂ hx₂)) 0
      (exampleOffset hx₁ hx₁₂ hx₂ hη₁.1 (zero_lt_one.trans_le hη₂)
        (zero_lt_one.trans_le hη₃) i) := by
  rcases eq_branchIdx_cases hx₁ hx₁₂ hx₂ i with rfl | rfl | rfl
  · intro x y t _ ht0 ht1 _
    have hx0 := (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mp x.2
    have hy0 := (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mp y.2
    have hcomb : ((1 - t) • x.1 + t • y.1) 0 = (1 - t) * x.1 0 + t * y.1 0 := rfl
    simp only [exampleOffset_0, hcomb]
    have hconc := Real.concaveOn_rpow hη₁.1.le hη₁.2
    have hcv := hconc.2 hx0.1 hy0.1 (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul] at hcv
    linarith
  · intro x y t _ ht0 ht1 _
    have hx0 := (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mp x.2
    have hy0 := (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mp y.2
    have hcomb : ((1 - t) • x.1 + t • y.1) 0 = (1 - t) * x.1 0 + t * y.1 0 := rfl
    simp only [exampleOffset_1, hcomb]
    have hconv := convexOn_rpow hη₂
    have hcv := hconv.2 hx0.1 hy0.1 (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul] at hcv
    linarith
  · intro x y t _ ht0 ht1 _
    have hx0 := (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mp x.2
    have hy0 := (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mp y.2
    have hcomb : ((1 - t) • x.1 + t • y.1) 0 = (1 - t) * x.1 0 + t * y.1 0 := rfl
    simp only [exampleOffset_2, hcomb]
    have hconv := convexOn_rpow hη₃
    have hcv := hconv.2 hx0.1 hy0.1 (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul] at hcv
    linarith

private lemma caseOne_ratios :
    let hx₁ : (0 : ℝ) < 4 / 15 := by norm_num
    let hx₁₂ : (4 / 15 : ℝ) < 3 / 5 := by norm_num
    let hx₂ : (3 / 5 : ℝ) < 1 := by norm_num
    let G := exampleGrid hx₁ hx₁₂ hx₂
    cubeMinCoordRatio G = 4 / 15 ∧ cubeLambdaZero G = 15 / 4 ∧
      ifsLambda (cubeIFSContractRatio G) = 5 / 2 := by
  intro hx₁ hx₁₂ hx₂ G
  let j0 : Fin (G.subdiv 0) := ⟨0, by change 0 < 3; omega⟩
  let j1 : Fin (G.subdiv 0) := ⟨1, by change 1 < 3; omega⟩
  let j2 : Fin (G.subdiv 0) := ⟨2, by change 2 < 3; omega⟩
  have h0 : cubeCoordRatio G 0 j0 = 4 / 15 := by
    rw [cubeCoordRatio_exampleGrid]; simp [j0]
  have h1 : cubeCoordRatio G 0 j1 = 1 / 3 := by
    rw [cubeCoordRatio_exampleGrid]; simp [j1]; norm_num
  have h2 : cubeCoordRatio G 0 j2 = 2 / 5 := by
    rw [cubeCoordRatio_exampleGrid]; simp [j2]; norm_num
  have hcoord : ∀ j : Fin (G.subdiv 0),
      cubeCoordRatio G 0 j = 4 / 15 ∨ cubeCoordRatio G 0 j = 1 / 3 ∨
        cubeCoordRatio G 0 j = 2 / 5 := fun j ↦ by
    have hj_lt : j.1 < 3 := j.2
    rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) with h | h | h
    · left; exact (congr_arg (cubeCoordRatio G 0) (Fin.ext h)).trans h0
    · right; left; exact (congr_arg (cubeCoordRatio G 0) (Fin.ext h)).trans h1
    · right; right; exact (congr_arg (cubeCoordRatio G 0) (Fin.ext h)).trans h2
  have hmin : cubeMinCoordRatio G = 4 / 15 := by
    classical
    let _ : Nonempty (Σ u : Fin 1, Fin (G.subdiv u)) := ⟨⟨0, j0⟩⟩
    refine le_antisymm ((cubeMinCoordRatio_le G 0 j0).trans_eq h0) ?_
    change 4 / 15 ≤ if _ : Nonempty (Σ u : Fin 1, Fin (G.subdiv u)) then
      Finset.univ.inf' Finset.univ_nonempty
        (fun p : Σ u : Fin 1, Fin (G.subdiv u) ↦ cubeCoordRatio G p.1 p.2)
      else 0
    simp only [‹Nonempty (Σ u : Fin 1, Fin (G.subdiv u))›, ↓reduceDIte]
    refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun p _ ↦ ?_
    rw [Subsingleton.elim p.1 0]
    rcases hcoord p.2 with hj | hj | hj <;> rw [hj] <;> norm_num
  have hΛ₀ : cubeLambdaZero G = 15 / 4 := by
    rw [cubeLambdaZero_def, hmin]; norm_num
  have hmax : ∀ i : CubeIndex G, cubeIFSContractRatio G i ≤ 2 / 5 := fun i ↦ by
    classical
    change (if _ : Nonempty (Fin 1) then
      Finset.univ.sup' Finset.univ_nonempty (fun u : Fin 1 ↦ cubeCoordRatio G u (i u))
      else 0) ≤ 2 / 5
    simp only [show Nonempty (Fin 1) from ⟨0⟩, ↓reduceDIte]
    refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun u _ ↦ ?_
    rw [Subsingleton.elim u 0]
    rcases hcoord (i 0) with hj | hj | hj <;> rw [hj] <;> norm_num
  have hmax_att : cubeIFSContractRatio G (branchIdx (4 / 15) (3 / 5) hx₁ hx₁₂ hx₂ 2) = 2 / 5 := by
    refine le_antisymm (hmax _) ?_
    exact h2.symm.trans_le
      (cubeCoordRatio_le_cubeIFSContractRatio G (branchIdx (4 / 15) (3 / 5) hx₁ hx₁₂ hx₂ 2) 0)
  have hmaxRatio : ifsMaxRatio (cubeIFSContractRatio G) = 2 / 5 := by
    refine le_antisymm ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦ hmax i) ?_
    exact hmax_att.symm.trans_le (le_ifsMaxRatio _ _)
  have hΛ : ifsLambda (cubeIFSContractRatio G) = 5 / 2 := by
    rw [ifsLambda_def, hmaxRatio]; norm_num
  exact ⟨hmin, hΛ₀, hΛ⟩

private lemma exampleFIF_functional_eq {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
    (hx₂ : x₂ < 1) {p : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s q : CubeIndex (exampleGrid hx₁ hx₁₂ hx₂) → C(cubeBox (exampleGrid hx₁ hx₁₂ hx₂), ℝ)}
    (hjoin : IsJoinUp (cubeBox (exampleGrid hx₁ hx₁₂ hx₂))
      (cubeIFSMap (exampleGrid hx₁ hx₁₂ hx₂) (exampleSignature hx₁ hx₁₂ hx₂))
      (cubeCorners (exampleGrid hx₁ hx₁₂ hx₂)) p s q)
    (hs : maxScaleNorm s < 1) (i : CubeIndex (exampleGrid hx₁ hx₁₂ hx₂))
    (x : cubeBox (exampleGrid hx₁ hx₁₂ hx₂)) :
    let G := exampleGrid hx₁ hx₁₂ hx₂
    let ε := exampleSignature hx₁ hx₁₂ hx₂
    let fStar := fractalInterpFun (iUnion_cubeIFSMap_cubeBox G ε)
      (continuous_cubeIFSMap G ε) (fun j ↦ (injective_cubeIFSMap G ε j).injOn)
      (finite_cubeCorners G) (cubeCorners_subset_cubeBox G)
      (by rw [interpNodes_cubeIFSMap_cubeCorners]; exact cubeCorners_subset_cubeGridSet G)
      hjoin (isRBWellDefined_cubeGrid_dim_one G ε hjoin) hs
    fStar ⟨cubeIFSMap G ε i x.1,
      mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε) i x.2⟩ =
      s i x * fStar x + q i x :=
  fractalInterpFun_functional_eq _ _ _ _ _ _ _ _ _ i x _

private lemma exampleFIF_eq_on_grid {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
    (hx₂ : x₂ < 1) {p : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s q : CubeIndex (exampleGrid hx₁ hx₁₂ hx₂) → C(cubeBox (exampleGrid hx₁ hx₁₂ hx₂), ℝ)}
    (hjoin : IsJoinUp (cubeBox (exampleGrid hx₁ hx₁₂ hx₂))
      (cubeIFSMap (exampleGrid hx₁ hx₁₂ hx₂) (exampleSignature hx₁ hx₁₂ hx₂))
      (cubeCorners (exampleGrid hx₁ hx₁₂ hx₂)) p s q)
    (hs : maxScaleNorm s < 1) (y : cubeBox (exampleGrid hx₁ hx₁₂ hx₂))
    (hy : y.1 ∈ cubeGridSet (exampleGrid hx₁ hx₁₂ hx₂)) :
    let G := exampleGrid hx₁ hx₁₂ hx₂
    let ε := exampleSignature hx₁ hx₁₂ hx₂
    let fStar := fractalInterpFun (iUnion_cubeIFSMap_cubeBox G ε)
      (continuous_cubeIFSMap G ε) (fun j ↦ (injective_cubeIFSMap G ε j).injOn)
      (finite_cubeCorners G) (cubeCorners_subset_cubeBox G)
      (by rw [interpNodes_cubeIFSMap_cubeCorners]; exact cubeCorners_subset_cubeGridSet G)
      hjoin (isRBWellDefined_cubeGrid_dim_one G ε hjoin) hs
    fStar y = p y.1 :=
  fractalInterpFun_eq_on_interpNodes _ _ _ _ _ _ _ _ hs y
    (by rwa [interpNodes_cubeIFSMap_cubeCorners])

/-- **Example 4.1, Case (i) for $f \equiv \sin$**: with $(x_1, x_2) = (4/15, 3/5)$,
$\Lambda_0 = 15/4$, $\Lambda = 5/2$, $\gamma_{2, 1} = 5/4$, $\gamma = (5 + \sin 1)/4$:
$1 + \log_{15/4}(5/4) \le \underline{\dim}_{\mathrm{B}}(G_{f^*}) \le
\overline{\dim}_{\mathrm{B}}(G_{f^*}) \le 1 + \log_{5/2}(\gamma) \le 1 + \log_{5/2}(3/2)$
(and in Case (i) with $\gamma \le 3/\Lambda^{\eta_1}$ when
$\eta_1 \le \log_{5/2}(12 / (5 + \sin 1))$, the upper bound is $1 - \eta_1 + \log_{5/2} 3$). -/
theorem example_caseOne_sin_bounds {η₁ η₂ η₃ : ℝ} (hη₁ : η₁ ∈ Ioc (0 : ℝ) 1)
    (hη₂ : 1 ≤ η₂) (hη₃ : 1 ≤ η₃) :
    let hx₁ : (0 : ℝ) < 4 / 15 := by norm_num
    let hx₁₂ : (4 / 15 : ℝ) < 3 / 5 := by norm_num
    let hx₂ : (3 / 5 : ℝ) < 1 := by norm_num
    let fStar := exampleFIFSin hx₁ hx₁₂ hx₂ hη₁.1 (zero_lt_one.trans_le hη₂)
      (zero_lt_one.trans_le hη₃)
    ENNReal.ofReal (1 + Real.logb (15 / 4) (5 / 4)) ≤ Metric.lowerBoxDim (graphOf fStar) ∧
      Metric.lowerBoxDim (graphOf fStar) ≤ Metric.upperBoxDim (graphOf fStar) ∧
      Metric.upperBoxDim (graphOf fStar) ≤
        if ((5 + Real.sin 1) / 4 : ℝ) ≤ 3 / (5 / 2 : ℝ) ^ η₁ then
          ENNReal.ofReal (1 - η₁ + Real.logb (5 / 2) 3)
        else ENNReal.ofReal (1 + Real.logb (5 / 2) ((5 + Real.sin 1) / 4)) := by
  intro hx₁ hx₁₂ hx₂ fStar
  let G := exampleGrid hx₁ hx₁₂ hx₂
  let ε := exampleSignature hx₁ hx₁₂ hx₂
  let s := exampleScaleSin hx₁ hx₁₂ hx₂
  let q := exampleOffset hx₁ hx₁₂ hx₂ hη₁.1 (zero_lt_one.trans_le hη₂)
    (zero_lt_one.trans_le hη₃)
  obtain ⟨_, hΛ₀, hΛ⟩ := caseOne_ratios
  have hr0 : ∀ i, 0 < cubeIFSContractRatio G i := fun i ↦ cubeIFSContractRatio_pos G le_rfl i
  have hr1 : ∀ i, cubeIFSContractRatio G i < 1 := fun i ↦
    cubeIFSContractRatio_lt_one G (fun _ ↦ by simp [G]) i
  have h2 : ∀ u : Fin 1, 2 ≤ G.subdiv u := fun _ ↦ by simp [G]
  have hmaps : ∀ i, MapsTo (cubeIFSMap G ε i) (cubeBox G) (cubeBox G) :=
    mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε)
  have hfe := exampleFIF_functional_eq hx₁ hx₁₂ hx₂
    (isJoinUp_exampleScaleSin hx₁ hx₁₂ hx₂ hη₁.1 (zero_lt_one.trans_le hη₂)
      (zero_lt_one.trans_le hη₃))
    (maxScaleNorm_exampleScaleSin_lt_one hx₁ hx₁₂ hx₂)
  let y₁ : cubeBox G := ⟨WithLp.toLp 2 (fun _ ↦ 0),
    (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mpr (by norm_num)⟩
  let y₂ : cubeBox G := ⟨WithLp.toLp 2 (fun _ ↦ 3 / 5),
    (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mpr (by norm_num)⟩
  let y₃ : cubeBox G := ⟨WithLp.toLp 2 (fun _ ↦ 4 / 15),
    (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mpr (by norm_num)⟩
  have hp_fn := exampleFIF_eq_on_grid hx₁ hx₁₂ hx₂
    (isJoinUp_exampleScaleSin hx₁ hx₁₂ hx₂ hη₁.1 (zero_lt_one.trans_le hη₂)
      (zero_lt_one.trans_le hη₃))
    (maxScaleNorm_exampleScaleSin_lt_one hx₁ hx₁₂ hx₂)
  have hy₁V : y₁.1 ∈ cubeGridSet G := fun u ↦ by rw [Subsingleton.elim u 0]; exact ⟨0, rfl⟩
  have hy₂V : y₂.1 ∈ cubeGridSet G := fun u ↦ by rw [Subsingleton.elim u 0]; exact ⟨2, rfl⟩
  have hy₃V : y₃.1 ∈ cubeGridSet G := fun u ↦ by rw [Subsingleton.elim u 0]; exact ⟨1, rfl⟩
  have hy₃_comb : y₃.1 = (1 - (4 / 9 : ℝ)) • y₁.1 + (4 / 9 : ℝ) • y₂.1 := by
    ext u; rw [Subsingleton.elim u 0]; simp [y₁, y₂, y₃]; norm_num
  have hL_pos : 0 < exampleData (4 / 15) (3 / 5) y₃.1 -
      ((1 - (4 / 9 : ℝ)) * exampleData (4 / 15) (3 / 5) y₁.1 +
        (4 / 9 : ℝ) * exampleData (4 / 15) (3 / 5) y₂.1) := by
    simp [y₁, y₂, y₃, exampleData_apply_val]; norm_num
  have hγ2_eq : scaleWeightSumConcaveCoord s q 0 = 5 / 4 := by
    have h0 : scaleWeightConcaveCoord s q 0 (branchIdx _ _ hx₁ hx₁₂ hx₂ 0) = 0 := by
      refine scaleWeightConcaveCoord_eq_zero_of_not s q 0 _ fun h ↦ ?_
      rcases h.1.1 with ⟨c, hc⟩
      have hc0 : Real.sin 0 / 4 = c := hc ⟨WithLp.toLp 2 (fun _ ↦ 0),
        (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mpr (by norm_num)⟩
      have hc1 : Real.sin 1 / 4 = c := hc ⟨WithLp.toLp 2 (fun _ ↦ 1),
        (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mpr (by norm_num)⟩
      rw [Real.sin_zero, zero_div] at hc0
      have hsin0 : Real.sin 1 = 0 := by linarith
      exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne' hsin0
    have h1 : scaleWeightConcaveCoord s q 0 (branchIdx _ _ hx₁ hx₁₂ hx₂ 1) = 1 / 2 := by
      have : Nonempty (cubeBox G) := (cubeBox_nonempty G).to_subtype
      exact scaleWeightConcaveCoord_eq_of_const (by norm_num)
        (exampleScaleSin_1 hx₁ hx₁₂ hx₂) (exampleOffset_concave hx₁ hx₁₂ hx₂ hη₁ hη₂ hη₃ _)
    have h2' : scaleWeightConcaveCoord s q 0 (branchIdx _ _ hx₁ hx₁₂ hx₂ 2) = 3 / 4 := by
      have : Nonempty (cubeBox G) := (cubeBox_nonempty G).to_subtype
      exact scaleWeightConcaveCoord_eq_of_const (by norm_num)
        (exampleScaleSin_2 hx₁ hx₁₂ hx₂) (exampleOffset_concave hx₁ hx₁₂ hx₂ hη₁ hη₂ hη₃ _)
    have hsum : scaleWeightSumConcaveCoord s q 0 =
        ∑ k : Fin 3, scaleWeightConcaveCoord s q 0 (branchIdx _ _ hx₁ hx₁₂ hx₂ k) := by
      rw [scaleWeightSumConcaveCoord_def]
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun i ↦ by
        rw [branchIdx_ext hx₁ hx₁₂ hx₂ i]; rfl
    rw [hsum, Fin.sum_univ_three, h0, h1, h2']; norm_num
  have hlow := lowerBoxDim_cubeBox_fifGraph_ge_of_noncollinear_concaveCoord le_rfl G h2 ε hfe 0
    (fun v hv ↦ absurd (Subsingleton.elim v 0) hv) (by norm_num) (by norm_num) hy₃_comb
    (hp_fn y₁ hy₁V) (hp_fn y₂ hy₂V) (hp_fn y₃ hy₃V) hL_pos (by rw [hγ2_eq]; norm_num)
  rw [hΛ₀, hγ2_eq] at hlow
  have hs_osc : ∀ i, MemOscSpace (cubeBox G) (cubeIFSMap G ε) (cubeIFSContractRatio G) η₁ (s i) :=
    exampleScaleSin_memOsc hx₁ hx₁₂ hx₂ hη₁
  have hq_osc : ∀ i, MemOscSpace (cubeBox G) (cubeIFSMap G ε) (cubeIFSContractRatio G) η₁ (q i) :=
    exampleOffset_memOsc hx₁ hx₁₂ hx₂ hη₁ hη₂ hη₃
  have hcard : (Fintype.card (CubeIndex G) : ℝ) = 3 := by
    rw [card_cubeIndex, Fin.prod_univ_one]; simp [G]
  have hηeff : effectiveHolderExp η₁ = η₁ := min_eq_right hη₁.2
  have hγ_eq : scaleNormSum s = (5 + Real.sin 1) / 4 := example_scaleNormSum_sin hx₁ hx₁₂ hx₂
  refine ⟨hlow, Metric.lowerBoxDim_le_upperBoxDim _, ?_⟩
  split_ifs with hcase
  · have hup := upperBoxDim_fifGraph_le_of_le (isCompact_cubeBox G) (cubeBox_nonempty G) hr0 hr1
      (fun i ↦ isContractionWith_cubeIFSMap G le_rfl h2 ε i) (iUnion_cubeIFSMap_cubeBox G ε)
      hs_osc hq_osc hfe (by rwa [hcard, hΛ, hηeff, hγ_eq])
    have hΛ' : ifsLambda (cubeIFSContractRatio G) = 5 / 2 := hΛ
    dsimp [fStar, exampleFIFSin]
    simpa only [hcard, hΛ', hηeff] using hup.2.2.2
  · have hup := upperBoxDim_fifGraph_le_of_gt (isCompact_cubeBox G) (cubeBox_nonempty G) hr0 hr1
      (fun i ↦ isContractionWith_cubeIFSMap G le_rfl h2 ε i) (iUnion_cubeIFSMap_cubeBox G ε)
      hs_osc hq_osc hfe (by rw [hcard, hΛ, hηeff, hγ_eq]; exact lt_of_not_ge hcase)
    have hΛ' : ifsLambda (cubeIFSContractRatio G) = 5 / 2 := hΛ
    dsimp [fStar, exampleFIFSin]
    simpa only [hΛ', hγ_eq] using hup.2.2.2

/-- **Example 4.1, Case (i) for $f \equiv 1$**: with $(x_1, x_2) = (4/15, 3/5)$,
$\Lambda_0 = 15/4$, $\Lambda = 5/2$, $\gamma_{2, 1} = \gamma = 3/2$:
$1 + \log_{15/4}(3/2) \le \underline{\dim}_{\mathrm{B}}(G_{f^*}) \le
\overline{\dim}_{\mathrm{B}}(G_{f^*}) \le 1 - \eta_1 + \log_{5/2} 3$ if $\eta_1 \le \log_{5/2} 2$,
and $\le 1 + \log_{5/2}(3/2)$ otherwise. -/
theorem example_caseOne_one_bounds {η₁ η₂ η₃ : ℝ} (hη₁ : η₁ ∈ Ioc (0 : ℝ) 1)
    (hη₂ : 1 ≤ η₂) (hη₃ : 1 ≤ η₃) :
    let hx₁ : (0 : ℝ) < 4 / 15 := by norm_num
    let hx₁₂ : (4 / 15 : ℝ) < 3 / 5 := by norm_num
    let hx₂ : (3 / 5 : ℝ) < 1 := by norm_num
    let fStar := exampleFIFOne hx₁ hx₁₂ hx₂ hη₁.1 (zero_lt_one.trans_le hη₂)
      (zero_lt_one.trans_le hη₃)
    ENNReal.ofReal (1 + Real.logb (15 / 4) (3 / 2)) ≤ Metric.lowerBoxDim (graphOf fStar) ∧
      Metric.lowerBoxDim (graphOf fStar) ≤ Metric.upperBoxDim (graphOf fStar) ∧
      Metric.upperBoxDim (graphOf fStar) ≤
        if η₁ ≤ Real.logb (5 / 2) 2 then
          ENNReal.ofReal (1 - η₁ + Real.logb (5 / 2) 3)
        else ENNReal.ofReal (1 + Real.logb (5 / 2) (3 / 2)) := by
  intro hx₁ hx₁₂ hx₂ fStar
  let G := exampleGrid hx₁ hx₁₂ hx₂
  let ε := exampleSignature hx₁ hx₁₂ hx₂
  let s := exampleScaleOne hx₁ hx₁₂ hx₂
  let q := exampleOffset hx₁ hx₁₂ hx₂ hη₁.1 (zero_lt_one.trans_le hη₂)
    (zero_lt_one.trans_le hη₃)
  obtain ⟨_, hΛ₀, hΛ⟩ := caseOne_ratios
  have hr0 : ∀ i, 0 < cubeIFSContractRatio G i := fun i ↦ cubeIFSContractRatio_pos G le_rfl i
  have hr1 : ∀ i, cubeIFSContractRatio G i < 1 := fun i ↦
    cubeIFSContractRatio_lt_one G (fun _ ↦ by simp [G]) i
  have h2 : ∀ u : Fin 1, 2 ≤ G.subdiv u := fun _ ↦ by simp [G]
  have hmaps : ∀ i, MapsTo (cubeIFSMap G ε i) (cubeBox G) (cubeBox G) :=
    mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε)
  have hfe := exampleFIF_functional_eq hx₁ hx₁₂ hx₂
    (isJoinUp_exampleScaleOne hx₁ hx₁₂ hx₂ hη₁.1 (zero_lt_one.trans_le hη₂)
      (zero_lt_one.trans_le hη₃))
    (maxScaleNorm_exampleScaleOne_lt_one hx₁ hx₁₂ hx₂)
  let y₁ : cubeBox G := ⟨WithLp.toLp 2 (fun _ ↦ 0),
    (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mpr (by norm_num)⟩
  let y₂ : cubeBox G := ⟨WithLp.toLp 2 (fun _ ↦ 3 / 5),
    (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mpr (by norm_num)⟩
  let y₃ : cubeBox G := ⟨WithLp.toLp 2 (fun _ ↦ 4 / 15),
    (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mpr (by norm_num)⟩
  have hp_fn := exampleFIF_eq_on_grid hx₁ hx₁₂ hx₂
    (isJoinUp_exampleScaleOne hx₁ hx₁₂ hx₂ hη₁.1 (zero_lt_one.trans_le hη₂)
      (zero_lt_one.trans_le hη₃))
    (maxScaleNorm_exampleScaleOne_lt_one hx₁ hx₁₂ hx₂)
  have hy₁V : y₁.1 ∈ cubeGridSet G := fun u ↦ by rw [Subsingleton.elim u 0]; exact ⟨0, rfl⟩
  have hy₂V : y₂.1 ∈ cubeGridSet G := fun u ↦ by rw [Subsingleton.elim u 0]; exact ⟨2, rfl⟩
  have hy₃V : y₃.1 ∈ cubeGridSet G := fun u ↦ by rw [Subsingleton.elim u 0]; exact ⟨1, rfl⟩
  have hy₃_comb : y₃.1 = (1 - (4 / 9 : ℝ)) • y₁.1 + (4 / 9 : ℝ) • y₂.1 := by
    ext u; rw [Subsingleton.elim u 0]; simp [y₁, y₂, y₃]; norm_num
  have hL_pos : 0 < exampleData (4 / 15) (3 / 5) y₃.1 -
      ((1 - (4 / 9 : ℝ)) * exampleData (4 / 15) (3 / 5) y₁.1 +
        (4 / 9 : ℝ) * exampleData (4 / 15) (3 / 5) y₂.1) := by
    simp [y₁, y₂, y₃, exampleData_apply_val]; norm_num
  have hγ2_eq : scaleWeightSumConcaveCoord s q 0 = 3 / 2 := by
    have : Nonempty (cubeBox G) := (cubeBox_nonempty G).to_subtype
    have hsum : scaleWeightSumConcaveCoord s q 0 =
        ∑ k : Fin 3, scaleWeightConcaveCoord s q 0 (branchIdx _ _ hx₁ hx₁₂ hx₂ k) := by
      rw [scaleWeightSumConcaveCoord_def]
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun i ↦ by
        rw [branchIdx_ext hx₁ hx₁₂ hx₂ i]; rfl
    rw [hsum, Fin.sum_univ_three]
    rw [scaleWeightConcaveCoord_eq_of_const (by norm_num) (exampleScaleOne_0 hx₁ hx₁₂ hx₂)
        (exampleOffset_concave hx₁ hx₁₂ hx₂ hη₁ hη₂ hη₃ _),
      scaleWeightConcaveCoord_eq_of_const (by norm_num) (exampleScaleOne_1 hx₁ hx₁₂ hx₂)
        (exampleOffset_concave hx₁ hx₁₂ hx₂ hη₁ hη₂ hη₃ _),
      scaleWeightConcaveCoord_eq_of_const (by norm_num) (exampleScaleOne_2 hx₁ hx₁₂ hx₂)
        (exampleOffset_concave hx₁ hx₁₂ hx₂ hη₁ hη₂ hη₃ _)]
    norm_num
  have hlow := lowerBoxDim_cubeBox_fifGraph_ge_of_noncollinear_concaveCoord le_rfl G h2 ε hfe 0
    (fun v hv ↦ absurd (Subsingleton.elim v 0) hv) (by norm_num) (by norm_num) hy₃_comb
    (hp_fn y₁ hy₁V) (hp_fn y₂ hy₂V) (hp_fn y₃ hy₃V) hL_pos (by rw [hγ2_eq]; norm_num)
  rw [hΛ₀, hγ2_eq] at hlow
  have hs_osc : ∀ i, MemOscSpace (cubeBox G) (cubeIFSMap G ε) (cubeIFSContractRatio G) η₁ (s i) :=
    fun i ↦ by
      rw [branchIdx_ext hx₁ hx₁₂ hx₂ i]
      refine fin3_cases (P := fun k ↦ MemOscSpace (cubeBox G) (cubeIFSMap G ε)
        (cubeIFSContractRatio G) η₁ (s (branchIdx (4 / 15) (3 / 5) hx₁ hx₁₂ hx₂ k))) ?_ ?_ ?_ (i 0)
      · change MemOscSpace (cubeBox G) (cubeIFSMap G ε) (cubeIFSContractRatio G) η₁ (fun _ ↦ 1 / 4)
        exact memOscSpace_const (cubeBox_nonempty G) hmaps _ η₁ (1 / 4)
      · change MemOscSpace (cubeBox G) (cubeIFSMap G ε) (cubeIFSContractRatio G) η₁ (fun _ ↦ 1 / 2)
        exact memOscSpace_const (cubeBox_nonempty G) hmaps _ η₁ (1 / 2)
      · change MemOscSpace (cubeBox G) (cubeIFSMap G ε) (cubeIFSContractRatio G) η₁ (fun _ ↦ 3 / 4)
        exact memOscSpace_const (cubeBox_nonempty G) hmaps _ η₁ (3 / 4)
  have hq_osc : ∀ i, MemOscSpace (cubeBox G) (cubeIFSMap G ε) (cubeIFSContractRatio G) η₁ (q i) :=
    exampleOffset_memOsc hx₁ hx₁₂ hx₂ hη₁ hη₂ hη₃
  have hcard : (Fintype.card (CubeIndex G) : ℝ) = 3 := by
    rw [card_cubeIndex, Fin.prod_univ_one]; simp [G]
  have hηeff : effectiveHolderExp η₁ = η₁ := min_eq_right hη₁.2
  have hγ_eq : scaleNormSum s = 3 / 2 := example_scaleNormSum_one hx₁ hx₁₂ hx₂
  have h52_pos : (0 : ℝ) < 5 / 2 := by norm_num
  have hthresh_iff : ((3 / 2 : ℝ) ≤ 3 / (5 / 2 : ℝ) ^ η₁) ↔ η₁ ≤ Real.logb (5 / 2) 2 := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos h52_pos η₁)]
    calc (3 / 2 : ℝ) * (5 / 2 : ℝ) ^ η₁ ≤ 3 ↔ (5 / 2 : ℝ) ^ η₁ ≤ 2 := by
          constructor <;> intro h <;> linarith
      _ ↔ η₁ ≤ Real.logb (5 / 2) 2 := by
          conv_lhs => rhs; rw [← Real.rpow_logb h52_pos (by norm_num) two_pos]
          exact Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 5 / 2)
  have hΛ' : ifsLambda (cubeIFSContractRatio G) = 5 / 2 := hΛ
  refine ⟨hlow, Metric.lowerBoxDim_le_upperBoxDim _, ?_⟩
  split_ifs with hcase
  · have hγle : scaleNormSum s ≤ (Fintype.card (CubeIndex G) : ℝ) /
        (ifsLambda (cubeIFSContractRatio G)) ^ effectiveHolderExp η₁ := by
      rw [hcard, hΛ', hηeff, hγ_eq]; exact hthresh_iff.mpr hcase
    have hup := upperBoxDim_fifGraph_le_of_le (isCompact_cubeBox G) (cubeBox_nonempty G) hr0 hr1
      (fun i ↦ isContractionWith_cubeIFSMap G le_rfl h2 ε i) (iUnion_cubeIFSMap_cubeBox G ε)
      hs_osc hq_osc hfe hγle
    dsimp [fStar, exampleFIFOne]
    simpa only [hcard, hΛ', hηeff] using hup.2.2.2
  · have hγgt : (Fintype.card (CubeIndex G) : ℝ) /
        (ifsLambda (cubeIFSContractRatio G)) ^ effectiveHolderExp η₁ < scaleNormSum s := by
      rw [hcard, hΛ', hηeff, hγ_eq]
      exact lt_of_not_ge (fun h ↦ hcase (hthresh_iff.mp h))
    have hup := upperBoxDim_fifGraph_le_of_gt (isCompact_cubeBox G) (cubeBox_nonempty G) hr0 hr1
      (fun i ↦ isContractionWith_cubeIFSMap G le_rfl h2 ε i) (iUnion_cubeIFSMap_cubeBox G ε)
      hs_osc hq_osc hfe hγgt
    dsimp [fStar, exampleFIFOne]
    simpa only [hΛ', hγ_eq] using hup.2.2.2

/-- **Example 4.1, Case (ii)**: with $(x_1, x_2) = (1/3, 2/3)$, $f \equiv 1$, and
$\eta_1 > \log_3 2$, Corollary 4.1(iii) gives
$\dim_{\mathrm{B}}(G_{f^*}) = 1 + \frac{\log(3/2)}{\log 3}$. -/
theorem example_caseTwo_boxDim {η₁ η₂ η₃ : ℝ} (hη₁ : η₁ ∈ Ioc (0 : ℝ) 1)
    (hη_gt : Real.logb 3 2 < η₁) (hη₂ : 1 ≤ η₂) (hη₃ : 1 ≤ η₃) :
    let hx₁ : (0 : ℝ) < 1 / 3 := by norm_num
    let hx₁₂ : (1 / 3 : ℝ) < 2 / 3 := by norm_num
    let hx₂ : (2 / 3 : ℝ) < 1 := by norm_num
    let fStar := exampleFIFOne hx₁ hx₁₂ hx₂ hη₁.1 (zero_lt_one.trans_le hη₂)
      (zero_lt_one.trans_le hη₃)
    HasBoxDim (graphOf fStar) (1 + Real.log (3 / 2) / Real.log 3) ∧
      boxDim (graphOf fStar) = 1 + Real.log (3 / 2) / Real.log 3 := by
  intro hx₁ hx₁₂ hx₂ fStar
  let G := exampleGrid hx₁ hx₁₂ hx₂
  let ε := exampleSignature hx₁ hx₁₂ hx₂
  let s := exampleScaleOne hx₁ hx₁₂ hx₂
  let q := exampleOffset hx₁ hx₁₂ hx₂ hη₁.1 (zero_lt_one.trans_le hη₂)
    (zero_lt_one.trans_le hη₃)
  have hmaps : ∀ i, MapsTo (cubeIFSMap G ε i) (cubeBox G) (cubeBox G) :=
    mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε)
  have hfe := exampleFIF_functional_eq hx₁ hx₁₂ hx₂
    (isJoinUp_exampleScaleOne hx₁ hx₁₂ hx₂ hη₁.1 (zero_lt_one.trans_le hη₂)
      (zero_lt_one.trans_le hη₃))
    (maxScaleNorm_exampleScaleOne_lt_one hx₁ hx₁₂ hx₂)
  have hcard : (Fintype.card (CubeIndex G) : ℝ) = 3 := by
    rw [card_cubeIndex, Fin.prod_univ_one]; simp [G]
  have hcoord : ∀ j : Fin (G.subdiv 0), cubeCoordRatio G 0 j = 1 / 3 := fun j ↦ by
    have hj_lt : j.1 < 3 := j.2
    rw [cubeCoordRatio_exampleGrid]
    rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) with h | h | h
    · simp [h]
    · simp [h]; norm_num
    · simp [h]; norm_num
  let j0 : Fin (G.subdiv 0) := ⟨0, by change 0 < 3; omega⟩
  have hmin : cubeMinCoordRatio G = 1 / 3 := by
    classical
    let _ : Nonempty (Σ u : Fin 1, Fin (G.subdiv u)) := ⟨⟨0, j0⟩⟩
    refine le_antisymm ((cubeMinCoordRatio_le G 0 j0).trans_eq (hcoord j0)) ?_
    change 1 / 3 ≤ if _ : Nonempty (Σ u : Fin 1, Fin (G.subdiv u)) then
      Finset.univ.inf' Finset.univ_nonempty
        (fun p : Σ u : Fin 1, Fin (G.subdiv u) ↦ cubeCoordRatio G p.1 p.2)
      else 0
    simp only [‹Nonempty (Σ u : Fin 1, Fin (G.subdiv u))›, ↓reduceDIte]
    refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun p _ ↦ ?_
    rw [Subsingleton.elim p.1 0, hcoord p.2]
  have hΛ₀ : cubeLambdaZero G = 3 := by rw [cubeLambdaZero_def, hmin]; norm_num
  have hmax_i : ∀ i : CubeIndex G, cubeIFSContractRatio G i = 1 / 3 := fun i ↦ by
    classical
    refine le_antisymm ?_
      ((hcoord (i 0)).symm.trans_le (cubeCoordRatio_le_cubeIFSContractRatio G i 0))
    change (if _ : Nonempty (Fin 1) then
      Finset.univ.sup' Finset.univ_nonempty (fun u : Fin 1 ↦ cubeCoordRatio G u (i u))
      else 0) ≤ 1 / 3
    simp only [show Nonempty (Fin 1) from ⟨0⟩, ↓reduceDIte]
    exact (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun u _ ↦ by
      rw [Subsingleton.elim u 0, hcoord (i 0)]
  have hΛ : ifsLambda (cubeIFSContractRatio G) = 3 := by
    have hm : ifsMaxRatio (cubeIFSContractRatio G) = 1 / 3 := by
      refine le_antisymm ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦ (hmax_i i).le)
        ((hmax_i (branchIdx (1 / 3) (2 / 3) hx₁ hx₁₂ hx₂ 0)).symm.trans_le (le_ifsMaxRatio _ _))
    rw [ifsLambda_def, hm]; norm_num
  let y₁ : cubeBox G := ⟨WithLp.toLp 2 (fun _ ↦ 0),
    (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mpr (by norm_num)⟩
  let y₂ : cubeBox G := ⟨WithLp.toLp 2 (fun _ ↦ 2 / 3),
    (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mpr (by norm_num)⟩
  let y₃ : cubeBox G := ⟨WithLp.toLp 2 (fun _ ↦ 1 / 3),
    (mem_cubeBox_exampleGrid_iff hx₁ hx₁₂ hx₂).mpr (by norm_num)⟩
  have hp_fn := exampleFIF_eq_on_grid hx₁ hx₁₂ hx₂
    (isJoinUp_exampleScaleOne hx₁ hx₁₂ hx₂ hη₁.1 (zero_lt_one.trans_le hη₂)
      (zero_lt_one.trans_le hη₃))
    (maxScaleNorm_exampleScaleOne_lt_one hx₁ hx₁₂ hx₂)
  have hy₁V : y₁.1 ∈ cubeGridSet G := fun u ↦ by rw [Subsingleton.elim u 0]; exact ⟨0, rfl⟩
  have hy₂V : y₂.1 ∈ cubeGridSet G := fun u ↦ by rw [Subsingleton.elim u 0]; exact ⟨2, rfl⟩
  have hy₃V : y₃.1 ∈ cubeGridSet G := fun u ↦ by rw [Subsingleton.elim u 0]; exact ⟨1, rfl⟩
  have hy₃_comb : y₃.1 = (1 - (1 / 2 : ℝ)) • y₁.1 + (1 / 2 : ℝ) • y₂.1 := by
    ext u; rw [Subsingleton.elim u 0]; simp [y₁, y₂, y₃]; norm_num
  have hL_pos : 0 < exampleData (1 / 3) (2 / 3) y₃.1 -
      ((1 - (1 / 2 : ℝ)) * exampleData (1 / 3) (2 / 3) y₁.1 +
        (1 / 2 : ℝ) * exampleData (1 / 3) (2 / 3) y₂.1) := by
    simp [y₁, y₂, y₃, exampleData_apply_val]; norm_num
  have h2 : ∀ u : Fin 1, 2 ≤ G.subdiv u := fun _ ↦ by simp [G]
  have hs_const : ∀ i, IsConstMap (s i) := fun i ↦ by
    rcases eq_branchIdx_cases hx₁ hx₁₂ hx₂ i with rfl | rfl | rfl
    · exact ⟨1 / 4, exampleScaleOne_0 hx₁ hx₁₂ hx₂⟩
    · exact ⟨1 / 2, exampleScaleOne_1 hx₁ hx₁₂ hx₂⟩
    · exact ⟨3 / 4, exampleScaleOne_2 hx₁ hx₁₂ hx₂⟩
  have hγ_gt : (Fintype.card (CubeIndex G) : ℝ) /
      (ifsLambda (cubeIFSContractRatio G)) ^ (effectiveHolderExp η₁) < scaleNormSum s := by
    rw [hcard, hΛ, effectiveHolderExp_def, min_eq_right hη₁.2,
      example_scaleNormSum_one hx₁ hx₁₂ hx₂,
      div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) η₁)]
    have hpow : (2 : ℝ) < (3 : ℝ) ^ η₁ := by
      rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 3) (by norm_num) two_pos]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) hη_gt
    linarith
  have hb := boxDimBounds_cubeBox_fifGraph_of_gt le_rfl G h2 ε hs_const
    (exampleOffset_memOsc hx₁ hx₁₂ hx₂ hη₁ hη₂ hη₃) hfe 0
    (fun v hv ↦ absurd (Subsingleton.elim v 0) hv) (by norm_num) (by norm_num) hy₃_comb
    (hp_fn y₁ hy₁V) (hp_fn y₂ hy₂V) (hp_fn y₃ hy₃V) hL_pos.ne'
    (Or.inr (Or.inl ⟨hL_pos, fun i ↦ exampleOffset_concave hx₁ hx₁₂ hx₂ hη₁ hη₂ hη₃ i,
      fun i x ↦ by
        rcases eq_branchIdx_cases hx₁ hx₁₂ hx₂ i with rfl | rfl | rfl
        · rw [exampleScaleOne_0]; norm_num
        · rw [exampleScaleOne_1]; norm_num
        · rw [exampleScaleOne_2]; norm_num⟩))
    hγ_gt
  rw [hΛ₀, hΛ, example_scaleNormSum_one hx₁ hx₁₂ hx₂, Real.logb] at hb
  have hd_nn : 0 ≤ 1 + Real.log (3 / 2) / Real.log 3 := by
    have := div_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)).le
      (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
    linarith
  dsimp [fStar, exampleFIFOne]
  exact hasBoxDim_of_lower_le_upper hd_nn hb.1 hb.2.1 hb.2.2

private lemma numeric_logb_154_54 : (11688 / 10000 : ℝ) ≤ 1 + Real.logb (15 / 4) (5 / 4) := by
  have hnum : Real.log (5 / 4 : ℝ) = Real.log 5 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
  have hden : Real.log (15 / 4 : ℝ) = Real.log 3 + Real.log 5 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_four_eq]
  have hlog_den_pos : 0 < Real.log (15 / 4 : ℝ) := Real.log_pos (by norm_num)
  suffices h : (211 : ℝ) / 1250 ≤ Real.logb (15 / 4) (5 / 4) by linarith
  rw [Real.logb, le_div_iff₀ hlog_den_pos, hnum, hden]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]

private lemma numeric_logb_154_32 : (13067 / 10000 : ℝ) ≤ 1 + Real.logb (15 / 4) (3 / 2) := by
  have hnum : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hden : Real.log (15 / 4 : ℝ) = Real.log 3 + Real.log 5 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_four_eq]
  have hlog_den_pos : 0 < Real.log (15 / 4 : ℝ) := Real.log_pos (by norm_num)
  suffices h : (3067 : ℝ) / 10000 ≤ Real.logb (15 / 4) (3 / 2) by linarith
  rw [Real.logb, le_div_iff₀ hlog_den_pos, hnum, hden]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9,
    Real.log_five_lt_d9]

private lemma numeric_logb_52_32 : 1 + Real.logb (5 / 2) (3 / 2) ≤ (144251 / 100000 : ℝ) := by
  have hnum : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hden : Real.log (5 / 2 : ℝ) = Real.log 5 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog_den_pos : 0 < Real.log (5 / 2 : ℝ) := Real.log_pos (by norm_num)
  suffices h : Real.logb (5 / 2) (3 / 2) ≤ (44251 : ℝ) / 100000 by linarith
  rw [Real.logb, div_le_iff₀ hlog_den_pos, hnum, hden]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]

private lemma numeric_logb_52_2_lt : Real.logb (5 / 2) 2 < (4 / 5 : ℝ) := by
  have hden : Real.log (5 / 2 : ℝ) = Real.log 5 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog_den_pos : 0 < Real.log (5 / 2 : ℝ) := Real.log_pos (by norm_num)
  rw [Real.logb, div_lt_iff₀ hlog_den_pos, hden]
  linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]

/-- **Figure 1 numerical box-dimension enclosure (`\label{fig1}`)**: for $f \equiv \sin$ with
$(\eta_1, \eta_2, \eta_3) = (0.8, 2, 1)$ in Case (i),
$1.1688 \le \underline{\dim}_{\mathrm{B}}(G_{f^*}) \le
\overline{\dim}_{\mathrm{B}}(G_{f^*}) \le 1.44251$. -/
theorem example_figureOne_numeric_bounds :
    let hx₁ : (0 : ℝ) < 4 / 15 := by norm_num
    let hx₁₂ : (4 / 15 : ℝ) < 3 / 5 := by norm_num
    let hx₂ : (3 / 5 : ℝ) < 1 := by norm_num
    let fStar := exampleFIFSin hx₁ hx₁₂ hx₂ (by norm_num : (0 : ℝ) < 4 / 5)
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
    ENNReal.ofReal (11688 / 10000) ≤ Metric.lowerBoxDim (graphOf fStar) ∧
      Metric.lowerBoxDim (graphOf fStar) ≤ Metric.upperBoxDim (graphOf fStar) ∧
      Metric.upperBoxDim (graphOf fStar) ≤ ENNReal.ofReal (144251 / 100000) := by
  intro hx₁ hx₁₂ hx₂ fStar
  have hc := example_caseOne_sin_bounds (η₁ := 4 / 5) (η₂ := 2) (η₃ := 1)
    ⟨by norm_num, by norm_num⟩ (by norm_num) le_rfl
  have hlow := (ENNReal.ofReal_le_ofReal numeric_logb_154_54).trans hc.1
  have hsin1 : Real.sin 1 < 1 := Real.sin_lt (by norm_num : (0 : ℝ) < 1)
  have hsin_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have hgamma_lt : (5 + Real.sin 1) / 4 < 3 / 2 := by linarith
  have hup_le : Metric.upperBoxDim (graphOf fStar) ≤
      ENNReal.ofReal (1 + Real.logb (5 / 2) (3 / 2)) := by
    by_cases hcond : ((5 + Real.sin 1) / 4 : ℝ) ≤ 3 / (5 / 2 : ℝ) ^ (4 / 5 : ℝ)
    · have hc2 : Metric.upperBoxDim (graphOf fStar) ≤
          ENNReal.ofReal (1 - 4 / 5 + Real.logb (5 / 2) 3) := by
        simpa [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)] using hc.2.2
      refine hc2.trans (ENNReal.ofReal_le_ofReal ?_)
      have hlog_352 : Real.logb (5 / 2) 3 - (4 / 5 : ℝ) ≤ Real.logb (5 / 2) (3 / 2) := by
        have hden : Real.log (5 / 2 : ℝ) = Real.log 5 - Real.log 2 :=
          Real.log_div (by norm_num) (by norm_num)
        have hlog_den_pos : 0 < Real.log (5 / 2 : ℝ) := Real.log_pos (by norm_num)
        have h32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
          Real.log_div (by norm_num) (by norm_num)
        rw [Real.logb, Real.logb, sub_le_iff_le_add]
        have : Real.log 3 ≤ Real.log (3 / 2) + (4 / 5 : ℝ) * Real.log (5 / 2) := by
          rw [h32, hden]
          linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]
        exact (div_le_iff₀ hlog_den_pos).mpr
          (by linarith [mul_add ((Real.log (3 / 2)) / Real.log (5 / 2)) (4 / 5) 0,
            div_mul_cancel₀ (Real.log (3 / 2 : ℝ)) hlog_den_pos.ne'])
      linarith
    · have hc2 : Metric.upperBoxDim (graphOf fStar) ≤
          ENNReal.ofReal (1 + Real.logb (5 / 2) ((5 + Real.sin 1) / 4)) := by
        simpa [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)] using hc.2.2
      refine hc2.trans (ENNReal.ofReal_le_ofReal ?_)
      linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 5 / 2)
        (by linarith : (0 : ℝ) < (5 + Real.sin 1) / 4) hgamma_lt.le]
  exact ⟨hlow, hc.2.1, hup_le.trans (ENNReal.ofReal_le_ofReal numeric_logb_52_32)⟩

/-- **Figure 2 numerical box-dimension enclosure (`\label{fig1}`)**: for $f \equiv 1$ with
$(\eta_1, \eta_2, \eta_3) = (0.8, 2, 1)$ in Case (i),
$1.3067 \le \underline{\dim}_{\mathrm{B}}(G_{f^*}) \le
\overline{\dim}_{\mathrm{B}}(G_{f^*}) \le 1.44251$. -/
theorem example_figureTwo_numeric_bounds :
    let hx₁ : (0 : ℝ) < 4 / 15 := by norm_num
    let hx₁₂ : (4 / 15 : ℝ) < 3 / 5 := by norm_num
    let hx₂ : (3 / 5 : ℝ) < 1 := by norm_num
    let fStar := exampleFIFOne hx₁ hx₁₂ hx₂ (by norm_num : (0 : ℝ) < 4 / 5)
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
    ENNReal.ofReal (13067 / 10000) ≤ Metric.lowerBoxDim (graphOf fStar) ∧
      Metric.lowerBoxDim (graphOf fStar) ≤ Metric.upperBoxDim (graphOf fStar) ∧
      Metric.upperBoxDim (graphOf fStar) ≤ ENNReal.ofReal (144251 / 100000) := by
  intro hx₁ hx₁₂ hx₂ fStar
  have hc := example_caseOne_one_bounds (η₁ := 4 / 5) (η₂ := 2) (η₃ := 1)
    ⟨by norm_num, by norm_num⟩ (by norm_num) le_rfl
  have hlow := (ENNReal.ofReal_le_ofReal numeric_logb_154_32).trans hc.1
  have hnot : ¬ ((4 / 5 : ℝ) ≤ Real.logb (5 / 2) 2) := not_le.mpr numeric_logb_52_2_lt
  have hc2 : Metric.upperBoxDim (graphOf fStar) ≤
      ENNReal.ofReal (1 + Real.logb (5 / 2) (3 / 2)) := by
    simpa [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] using hc.2.2
  exact ⟨hlow, hc.2.1, hc2.trans (ENNReal.ofReal_le_ofReal numeric_logb_52_32)⟩

end Example41

end Papers.arxiv_2410_03144
