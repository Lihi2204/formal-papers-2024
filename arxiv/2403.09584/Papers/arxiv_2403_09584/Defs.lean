module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Functions Analytic at
   Infinity and Normality", arXiv:2403.09584 (v1), https://arxiv.org/abs/2403.09584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Definitions of Analyticity at Infinity and Normality

Core definitions from Tristram de Piro, *Functions Analytic at Infinity and Normality*
(`arXiv:2403.09584v1`):

1. One-dimensional non-oscillation, very moderate decrease, and moderate decrease
   (`\label{decrease}`).
2. Analyticity at infinity for smooth functions on $\mathbb{R} \setminus W$ (`\label{analytic}`).
3. Two-dimensional moderate decrease, normality, quasi-normality, and quasi-split normality
   on $\mathbb{R}^2 \setminus W$ (`\label{normaldef}`).
4. Three-dimensional moderate decrease, normality, quasi-normality, and quasi-split normality
   on $\mathbb{R}^3 \setminus W$ (`\label{normal3}`).

## Main declarations

* `Papers.«arxiv-2403.09584».Euclid2`, `Papers.«arxiv-2403.09584».Euclid3`: canonical 2D and 3D
  Euclidean spaces `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`.
* `Papers.«arxiv-2403.09584».IsNonOscillatory`,
  `Papers.«arxiv-2403.09584».IsVeryModerateDecrease1D`,
  `Papers.«arxiv-2403.09584».IsModerateDecrease1D`: 1D decay and eventual monotonicity.
* `Papers.«arxiv-2403.09584».IsAnalyticAtInfinity`: 1D analyticity at infinity via convergent
  Laurent-type series in $1/x$ near $+\infty$ and $-\infty$.
* `Papers.«arxiv-2403.09584».IsNormal2D`, `Papers.«arxiv-2403.09584».IsQuasiNormal2D`,
  `Papers.«arxiv-2403.09584».IsQuasiSplitNormal2D`: 2D normality classes.
* `Papers.«arxiv-2403.09584».IsNormal3D`, `Papers.«arxiv-2403.09584».IsQuasiNormal3D`,
  `Papers.«arxiv-2403.09584».IsQuasiSplitNormal3D`: 3D normality classes.

## Source correspondence

* `\label{decrease}`: `IsNonOscillatory`, `IsVeryModerateDecrease1D`, `IsModerateDecrease1D`.
* `\label{analytic}`: `IsAnalyticAtInfinity`.
* `\label{normaldef}`: `IsVeryModerateDecrease2D`, `IsModerateDecrease2D`,
  `IsModerateDecreaseN2D`, `IsNormal2D`, `IsQuasiNormal2D`, `IsQuasiSplitNormal2D`.
* `\label{normal3}`: `IsVeryModerateDecrease3D`, `IsModerateDecrease3D`,
  `IsModerateDecreaseN3D`, `IsNormal3D`, `IsQuasiNormal3D`, `IsQuasiSplitNormal3D`.

## Formalization notes

In Definition 0.1, the paper writes "similarly for $f|_{(-\infty, r)}$" for $r > 0$, a sign
typo for $(-\infty, -r)$ (as confirmed by the proof of Lemma 0.5 showing
$\mathrm{Zero}(f') \subseteq [-s, s]$). `IsNonOscillatory` uses `Ioi r` and `Iio (-r)`; see
`README.md#formalization-notes` for a counterexample showing `f(x) = (1 + x^2)^{-1}` is
analytic at infinity yet not monotone on `Iio r` for any `r > 0`.
-/

open Filter Set Topology
open scoped ContDiff

@[expose] public section

namespace Papers.arxiv_2403_09584

/-! ### Euclidean Coordinates and Slices -/

/-- Canonical two-dimensional Euclidean space $\mathbb{R}^2$. -/
abbrev Euclid2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Canonical three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev Euclid3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Construct a point $(x, y) \in \mathbb{R}^2$. -/
noncomputable def vec2 (x y : ℝ) : Euclid2 := WithLp.toLp 2 ![x, y]

/-- Construct a point $(x, y, z) \in \mathbb{R}^3$. -/
noncomputable def vec3 (x y z : ℝ) : Euclid3 := WithLp.toLp 2 ![x, y, z]

/-- First standard basis vector $(1, 0) \in \mathbb{R}^2$. -/
noncomputable def e20 : Euclid2 := vec2 1 0

/-- Second standard basis vector $(0, 1) \in \mathbb{R}^2$. -/
noncomputable def e21 : Euclid2 := vec2 0 1

/-- First standard basis vector $(1, 0, 0) \in \mathbb{R}^3$. -/
noncomputable def e30 : Euclid3 := vec3 1 0 0

/-- Second standard basis vector $(0, 1, 0) \in \mathbb{R}^3$. -/
noncomputable def e31 : Euclid3 := vec3 0 1 0

/-- Third standard basis vector $(0, 0, 1) \in \mathbb{R}^3$. -/
noncomputable def e32 : Euclid3 := vec3 0 0 1

/-- Defining formula for `vec2`. -/
theorem vec2_def (x y : ℝ) : vec2 x y = WithLp.toLp 2 ![x, y] := rfl

/-- Defining formula for `vec3`. -/
theorem vec3_def (x y z : ℝ) : vec3 x y z = WithLp.toLp 2 ![x, y, z] := rfl

/-- Defining formula for `e20`. -/
theorem e20_def : e20 = vec2 1 0 := rfl

/-- Defining formula for `e21`. -/
theorem e21_def : e21 = vec2 0 1 := rfl

/-- Defining formula for `e30`. -/
theorem e30_def : e30 = vec3 1 0 0 := rfl

/-- Defining formula for `e31`. -/
theorem e31_def : e31 = vec3 0 1 0 := rfl

/-- Defining formula for `e32`. -/
theorem e32_def : e32 = vec3 0 0 1 := rfl

@[simp]
theorem vec2_apply_zero (x y : ℝ) : vec2 x y 0 = x := rfl

@[simp]
theorem vec2_apply_one (x y : ℝ) : vec2 x y 1 = y := rfl

@[simp]
theorem vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl

@[simp]
theorem vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y := rfl

@[simp]
theorem vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

@[simp]
theorem vec2_eq_vec2_iff {x₁ y₁ x₂ y₂ : ℝ} :
    vec2 x₁ y₁ = vec2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨congr_arg (fun p : Euclid2 ↦ p 0) h, congr_arg (fun p : Euclid2 ↦ p 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
theorem vec3_eq_vec3_iff {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} :
    vec3 x₁ y₁ z₁ = vec3 x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  constructor
  · intro h
    exact ⟨congr_arg (fun p : Euclid3 ↦ p 0) h,
      congr_arg (fun p : Euclid3 ↦ p 1) h,
      congr_arg (fun p : Euclid3 ↦ p 2) h⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

@[simp]
theorem vec2_eta (p : Euclid2) : vec2 (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem vec3_eta (p : Euclid3) : vec3 (p 0) (p 1) (p 2) = p := by
  ext i
  fin_cases i <;> rfl

/-- Squared Euclidean norm of `(x, y)` in $\mathbb{R}^2$. -/
theorem norm_vec2_sq (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean norm of `(x, y, z)` in $\mathbb{R}^3$. -/
theorem norm_vec3_sq (x y z : ℝ) : ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]

/-! ### 1D Non-Oscillation, Decay, and Analyticity (`\label{decrease}`, `\label{analytic}`) -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is non-oscillatory if there exists $r > 0$ such
that $f$ is monotone (increasing or decreasing) on $(r, \infty)$ and on $(-\infty, -r)$. -/
def IsNonOscillatory (f : ℝ → ℝ) : Prop :=
  ∃ r > 0, (MonotoneOn f (Ioi r) ∨ AntitoneOn f (Ioi r)) ∧
    (MonotoneOn f (Iio (-r)) ∨ AntitoneOn f (Iio (-r)))

/-- A real function $f : \mathbb{R} \to \mathbb{R}$ is of very moderate decrease if there exists
$C > 0$ such that $|f(x)| \le C / |x|$ for all $|x| > 1$. -/
def IsVeryModerateDecrease1D (f : ℝ → ℝ) : Prop :=
  ∃ C > 0, ∀ x : ℝ, 1 < |x| → |f x| ≤ C / |x|

/-- A real function $f : \mathbb{R} \to \mathbb{R}$ is of moderate decrease if there exists
$C > 0$ such that $|f(x)| \le C / |x|^2$ for all $|x| > 1$. -/
def IsModerateDecrease1D (f : ℝ → ℝ) : Prop :=
  ∃ C > 0, ∀ x : ℝ, 1 < |x| → |f x| ≤ C / |x| ^ 2

/-- A complex-valued function $f : \mathbb{R} \to \mathbb{C}$ is of moderate decrease if there
exists $C > 0$ such that $\|f(x)\| \le C / |x|^2$ for all $|x| > 1$. -/
def IsModerateDecrease1DC (f : ℝ → ℂ) : Prop :=
  ∃ C > 0, ∀ x : ℝ, 1 < |x| → ‖f x‖ ≤ C / |x| ^ 2

/-- A function $f : \mathbb{R} \setminus W \to \mathbb{R}$ (with $W$ closed and bounded) is
analytic at infinity if $f$ is smooth on $W^c$ and $f(1/x)$ agrees with absolutely convergent
power series $\sum_{n=1}^\infty a_n x^n$ on $(0, \epsilon_1)$ and $\sum_{n=1}^\infty b_n x^n$ on
$(-\epsilon_2, 0)$ for some $\epsilon_1, \epsilon_2 > 0$. -/
def IsAnalyticAtInfinity (W : Set ℝ) (f : ℝ → ℝ) : Prop :=
  IsClosed W ∧ Bornology.IsBounded W ∧ ContDiffOn ℝ ∞ f Wᶜ ∧
  (∃ ε₁ > 0, ∃ a : ℕ → ℝ, ∀ x ∈ Ioo 0 ε₁,
    x⁻¹ ∈ Wᶜ ∧ Summable (fun n ↦ ‖a (n + 1) * x ^ (n + 1)‖) ∧
    f x⁻¹ = ∑' n, a (n + 1) * x ^ (n + 1)) ∧
  (∃ ε₂ > 0, ∃ b : ℕ → ℝ, ∀ x ∈ Ioo (-ε₂) 0,
    x⁻¹ ∈ Wᶜ ∧ Summable (fun n ↦ ‖b (n + 1) * x ^ (n + 1)‖) ∧
    f x⁻¹ = ∑' n, b (n + 1) * x ^ (n + 1))

/-! ### 2D Moderate Decrease and Normality (`\label{normaldef}`) -/

/-- A function $f : \mathbb{R}^2 \setminus W \to \mathbb{R}$ is of very moderate decrease if
there exists $C > 0$ such that $|f(p)| \le C / \|p\|$ for all $p \in W^c$ with $\|p\| > 1$. -/
def IsVeryModerateDecrease2D (W : Set Euclid2) (f : Euclid2 → ℝ) : Prop :=
  ∃ C > 0, ∀ p ∈ Wᶜ, 1 < ‖p‖ → |f p| ≤ C / ‖p‖

/-- A function $f : \mathbb{R}^2 \setminus W \to \mathbb{R}$ is of moderate decrease if there
exists $C > 0$ such that $|f(p)| \le C / \|p\|^2$ for all $p \in W^c$ with $\|p\| > 1$. -/
def IsModerateDecrease2D (W : Set Euclid2) (f : Euclid2 → ℝ) : Prop :=
  ∃ C > 0, ∀ p ∈ Wᶜ, 1 < ‖p‖ → |f p| ≤ C / ‖p‖ ^ 2

/-- A function $f : \mathbb{R}^2 \setminus W \to \mathbb{R}$ is of moderate decrease $n$ if
there exists $C > 0$ such that $|f(p)| \le C / \|p\|^n$ for all $p \in W^c$ with $\|p\| > 1$. -/
def IsModerateDecreaseN2D (n : ℕ) (W : Set Euclid2) (f : Euclid2 → ℝ) : Prop :=
  ∃ C > 0, ∀ p ∈ Wᶜ, 1 < ‖p‖ → |f p| ≤ C / ‖p‖ ^ n

/-- A complex-valued function $f : \mathbb{R}^2 \setminus W \to \mathbb{C}$ is of moderate
decrease $n$ if there exists $C > 0$ such that $\|f(p)\| \le C / \|p\|^n$ for all $p \in W^c$
with $\|p\| > 1$. -/
def IsModerateDecreaseN2DC (n : ℕ) (W : Set Euclid2) (f : Euclid2 → ℂ) : Prop :=
  ∃ C > 0, ∀ p ∈ Wᶜ, 1 < ‖p‖ → ‖f p‖ ≤ C / ‖p‖ ^ n

/-- Horizontal slice $f_x(y) = f(x, y)$ of a function $f : \mathbb{R}^2 \to \mathbb{R}$. -/
noncomputable def sliceX2 (f : Euclid2 → ℝ) (x : ℝ) : ℝ → ℝ := fun y ↦ f (vec2 x y)

/-- Vertical slice $f_y(x) = f(x, y)$ of a function $f : \mathbb{R}^2 \to \mathbb{R}$. -/
noncomputable def sliceY2 (f : Euclid2 → ℝ) (y : ℝ) : ℝ → ℝ := fun x ↦ f (vec2 x y)

/-- Horizontal slice $\{y \in \mathbb{R} \mid (x, y) \in W\}$ of a subset
$W \subseteq \mathbb{R}^2$. -/
noncomputable def sliceSetX2 (W : Set Euclid2) (x : ℝ) : Set ℝ := {y | vec2 x y ∈ W}

/-- Vertical slice $\{x \in \mathbb{R} \mid (x, y) \in W\}$ of a subset
$W \subseteq \mathbb{R}^2$. -/
noncomputable def sliceSetY2 (W : Set Euclid2) (y : ℝ) : Set ℝ := {x | vec2 x y ∈ W}

/-- Defining formula for `sliceX2`. -/
theorem sliceX2_def (f : Euclid2 → ℝ) (x y : ℝ) : sliceX2 f x y = f (vec2 x y) := rfl

/-- Defining formula for `sliceY2`. -/
theorem sliceY2_def (f : Euclid2 → ℝ) (y x : ℝ) : sliceY2 f y x = f (vec2 x y) := rfl

/-- Defining formula for `sliceSetX2`. -/
theorem sliceSetX2_def (W : Set Euclid2) (x : ℝ) : sliceSetX2 W x = {y | vec2 x y ∈ W} := rfl

/-- Defining formula for `sliceSetY2`. -/
theorem sliceSetY2_def (W : Set Euclid2) (y : ℝ) : sliceSetY2 W y = {x | vec2 x y ∈ W} := rfl

/-- Condition `(v)` of 2D normality: a uniform bound `val` on the number of zeros on $W^c$ of
$f_x, f_x', f_x''$ (for all $x \in \mathbb{R}$) and of $f_y, f_y', f_y''$ (for all
$y \in \mathbb{R}$). -/
def HasUniformZeroBound2D (W : Set Euclid2) (f : Euclid2 → ℝ) : Prop :=
  ∃ val : ℕ,
    (∀ x : ℝ, ∀ k ≤ 2,
      {y ∈ (sliceSetX2 W x)ᶜ | iteratedDeriv k (sliceX2 f x) y = 0}.Finite ∧
      {y ∈ (sliceSetX2 W x)ᶜ | iteratedDeriv k (sliceX2 f x) y = 0}.ncard ≤ val) ∧
    (∀ y : ℝ, ∀ k ≤ 2,
      {x ∈ (sliceSetY2 W y)ᶜ | iteratedDeriv k (sliceY2 f y) x = 0}.Finite ∧
      {x ∈ (sliceSetY2 W y)ᶜ | iteratedDeriv k (sliceY2 f y) x = 0}.ncard ≤ val)

/-- Condition `(v)'` of 2D quasi-normality: for sufficiently large $|x|$ (resp. $|y|$), the zeros
of $f_x, f_x', f_x''$ (resp. $f_y, f_y', f_y''$) on $W^c$ lie in a symmetric pair of bounded
intervals $(a - L, a + L) \cup (-a - L, -a + L)$ with $a \ge 0$ and $0 < L \le B$ uniformly. -/
def HasBoundedZeroIntervals2D (W : Set Euclid2) (f : Euclid2 → ℝ) : Prop :=
  ∃ R₀ > 0, ∃ B > 0,
    (∀ x : ℝ, R₀ < |x| → ∀ k ≤ 2, ∃ a ≥ 0, ∃ L ∈ Ioc 0 B,
      {y ∈ (sliceSetX2 W x)ᶜ | iteratedDeriv k (sliceX2 f x) y = 0} ⊆
        Ioo (a - L) (a + L) ∪ Ioo (-a - L) (-a + L)) ∧
    (∀ y : ℝ, R₀ < |y| → ∀ k ≤ 2, ∃ a ≥ 0, ∃ L ∈ Ioc 0 B,
      {x ∈ (sliceSetY2 W y)ᶜ | iteratedDeriv k (sliceY2 f y) x = 0} ⊆
        Ioo (a - L) (a + L) ∪ Ioo (-a - L) (-a + L))

/-- A smooth function $f : \mathbb{R}^2 \setminus W \to \mathbb{R}$ ($W$ closed and bounded) is
normal if its coordinate slices are analytic at infinity, $f$ is of very moderate decrease,
$\partial_x f$ and $\partial_y f$ are of moderate decrease, and $f_x, f_x', f_x''$ and
$f_y, f_y', f_y''$ have uniformly bounded zero counts. -/
def IsNormal2D (W : Set Euclid2) (f : Euclid2 → ℝ) : Prop :=
  IsClosed W ∧ Bornology.IsBounded W ∧ ContDiffOn ℝ ∞ f Wᶜ ∧
  (∀ x : ℝ, IsAnalyticAtInfinity (sliceSetX2 W x) (sliceX2 f x)) ∧
  (∀ y : ℝ, IsAnalyticAtInfinity (sliceSetY2 W y) (sliceY2 f y)) ∧
  IsVeryModerateDecrease2D W f ∧
  IsModerateDecrease2D W (fun p ↦ fderiv ℝ f p e20) ∧
  IsModerateDecrease2D W (fun p ↦ fderiv ℝ f p e21) ∧
  HasUniformZeroBound2D W f

/-- A smooth function $f : \mathbb{R}^2 \setminus W \to \mathbb{R}$ ($W$ closed and bounded) is
quasi-normal if conditions `(i)`–`(iv)` of 2D normality hold together with
`HasBoundedZeroIntervals2D` (`(v)'`). -/
def IsQuasiNormal2D (W : Set Euclid2) (f : Euclid2 → ℝ) : Prop :=
  IsClosed W ∧ Bornology.IsBounded W ∧ ContDiffOn ℝ ∞ f Wᶜ ∧
  (∀ x : ℝ, IsAnalyticAtInfinity (sliceSetX2 W x) (sliceX2 f x)) ∧
  (∀ y : ℝ, IsAnalyticAtInfinity (sliceSetY2 W y) (sliceY2 f y)) ∧
  IsVeryModerateDecrease2D W f ∧
  IsModerateDecrease2D W (fun p ↦ fderiv ℝ f p e20) ∧
  IsModerateDecrease2D W (fun p ↦ fderiv ℝ f p e21) ∧
  HasBoundedZeroIntervals2D W f

/-- A smooth function $f : \mathbb{R}^2 \setminus W \to \mathbb{R}$ ($W$ closed and bounded) is
quasi-split normal if conditions `(i)`–`(iv)` hold and for sufficiently large $\|p\|$,
$f = f_1 + f_2$ with $f_1, f_2$ quasi-normal outside a closed ball. -/
def IsQuasiSplitNormal2D (W : Set Euclid2) (f : Euclid2 → ℝ) : Prop :=
  IsClosed W ∧ Bornology.IsBounded W ∧ ContDiffOn ℝ ∞ f Wᶜ ∧
  (∀ x : ℝ, IsAnalyticAtInfinity (sliceSetX2 W x) (sliceX2 f x)) ∧
  (∀ y : ℝ, IsAnalyticAtInfinity (sliceSetY2 W y) (sliceY2 f y)) ∧
  IsVeryModerateDecrease2D W f ∧
  IsModerateDecrease2D W (fun p ↦ fderiv ℝ f p e20) ∧
  IsModerateDecrease2D W (fun p ↦ fderiv ℝ f p e21) ∧
  (∃ R₀ > 0, ∃ f₁ f₂ : Euclid2 → ℝ,
    IsQuasiNormal2D (Metric.closedBall 0 R₀) f₁ ∧
    IsQuasiNormal2D (Metric.closedBall 0 R₀) f₂ ∧
    ∀ p : Euclid2, R₀ < ‖p‖ → f p = f₁ p + f₂ p)

/-! ### 3D Moderate Decrease and Normality (`\label{normal3}`) -/

/-- A function $f : \mathbb{R}^3 \setminus W \to \mathbb{R}$ is of very moderate decrease if
there exists $C > 0$ such that $|f(p)| \le C / \|p\|$ for all $p \in W^c$ with $\|p\| > 1$. -/
def IsVeryModerateDecrease3D (W : Set Euclid3) (f : Euclid3 → ℝ) : Prop :=
  ∃ C > 0, ∀ p ∈ Wᶜ, 1 < ‖p‖ → |f p| ≤ C / ‖p‖

/-- A function $f : \mathbb{R}^3 \setminus W \to \mathbb{R}$ is of moderate decrease if there
exists $C > 0$ such that $|f(p)| \le C / \|p\|^2$ for all $p \in W^c$ with $\|p\| > 1$. -/
def IsModerateDecrease3D (W : Set Euclid3) (f : Euclid3 → ℝ) : Prop :=
  ∃ C > 0, ∀ p ∈ Wᶜ, 1 < ‖p‖ → |f p| ≤ C / ‖p‖ ^ 2

/-- A function $f : \mathbb{R}^3 \setminus W \to \mathbb{R}$ is of moderate decrease $n$ if
there exists $C > 0$ such that $|f(p)| \le C / \|p\|^n$ for all $p \in W^c$ with $\|p\| > 1$. -/
def IsModerateDecreaseN3D (n : ℕ) (W : Set Euclid3) (f : Euclid3 → ℝ) : Prop :=
  ∃ C > 0, ∀ p ∈ Wᶜ, 1 < ‖p‖ → |f p| ≤ C / ‖p‖ ^ n

/-- Two-dimensional slice $f_x(y, z) = f(x, y, z)$. -/
noncomputable def sliceX3 (f : Euclid3 → ℝ) (x : ℝ) : Euclid2 → ℝ :=
  fun q ↦ f (vec3 x (q 0) (q 1))

/-- Two-dimensional slice $f_y(x, z) = f(x, y, z)$. -/
noncomputable def sliceY3 (f : Euclid3 → ℝ) (y : ℝ) : Euclid2 → ℝ :=
  fun q ↦ f (vec3 (q 0) y (q 1))

/-- Two-dimensional slice $f_z(x, y) = f(x, y, z)$. -/
noncomputable def sliceZ3 (f : Euclid3 → ℝ) (z : ℝ) : Euclid2 → ℝ :=
  fun q ↦ f (vec3 (q 0) (q 1) z)

/-- Slice $\{(y, z) \in \mathbb{R}^2 \mid (x, y, z) \in W\}$ of $W \subseteq \mathbb{R}^3$. -/
noncomputable def sliceSetX3 (W : Set Euclid3) (x : ℝ) : Set Euclid2 :=
  {q | vec3 x (q 0) (q 1) ∈ W}

/-- Slice $\{(x, z) \in \mathbb{R}^2 \mid (x, y, z) \in W\}$ of $W \subseteq \mathbb{R}^3$. -/
noncomputable def sliceSetY3 (W : Set Euclid3) (y : ℝ) : Set Euclid2 :=
  {q | vec3 (q 0) y (q 1) ∈ W}

/-- Slice $\{(x, y) \in \mathbb{R}^2 \mid (x, y, z) \in W\}$ of $W \subseteq \mathbb{R}^3$. -/
noncomputable def sliceSetZ3 (W : Set Euclid3) (z : ℝ) : Set Euclid2 :=
  {q | vec3 (q 0) (q 1) z ∈ W}

/-- One-dimensional slice $f_{x,y}(z) = f(x, y, z)$. -/
noncomputable def sliceXY3 (f : Euclid3 → ℝ) (x y : ℝ) : ℝ → ℝ := fun z ↦ f (vec3 x y z)

/-- One-dimensional slice $f_{x,z}(y) = f(x, y, z)$. -/
noncomputable def sliceXZ3 (f : Euclid3 → ℝ) (x z : ℝ) : ℝ → ℝ := fun y ↦ f (vec3 x y z)

/-- One-dimensional slice $f_{y,z}(x) = f(x, y, z)$. -/
noncomputable def sliceYZ3 (f : Euclid3 → ℝ) (y z : ℝ) : ℝ → ℝ := fun x ↦ f (vec3 x y z)

/-- Slice $\{z \in \mathbb{R} \mid (x, y, z) \in W\}$ of $W \subseteq \mathbb{R}^3$. -/
noncomputable def sliceSetXY3 (W : Set Euclid3) (x y : ℝ) : Set ℝ := {z | vec3 x y z ∈ W}

/-- Slice $\{y \in \mathbb{R} \mid (x, y, z) \in W\}$ of $W \subseteq \mathbb{R}^3$. -/
noncomputable def sliceSetXZ3 (W : Set Euclid3) (x z : ℝ) : Set ℝ := {y | vec3 x y z ∈ W}

/-- Slice $\{x \in \mathbb{R} \mid (x, y, z) \in W\}$ of $W \subseteq \mathbb{R}^3$. -/
noncomputable def sliceSetYZ3 (W : Set Euclid3) (y z : ℝ) : Set ℝ := {x | vec3 x y z ∈ W}

/-- Defining formula for `sliceX3`. -/
theorem sliceX3_def (f : Euclid3 → ℝ) (x : ℝ) (q : Euclid2) :
    sliceX3 f x q = f (vec3 x (q 0) (q 1)) := rfl

/-- Defining formula for `sliceY3`. -/
theorem sliceY3_def (f : Euclid3 → ℝ) (y : ℝ) (q : Euclid2) :
    sliceY3 f y q = f (vec3 (q 0) y (q 1)) := rfl

/-- Defining formula for `sliceZ3`. -/
theorem sliceZ3_def (f : Euclid3 → ℝ) (z : ℝ) (q : Euclid2) :
    sliceZ3 f z q = f (vec3 (q 0) (q 1) z) := rfl

/-- Defining formula for `sliceSetX3`. -/
theorem sliceSetX3_def (W : Set Euclid3) (x : ℝ) :
    sliceSetX3 W x = {q | vec3 x (q 0) (q 1) ∈ W} := rfl

/-- Defining formula for `sliceSetY3`. -/
theorem sliceSetY3_def (W : Set Euclid3) (y : ℝ) :
    sliceSetY3 W y = {q | vec3 (q 0) y (q 1) ∈ W} := rfl

/-- Defining formula for `sliceSetZ3`. -/
theorem sliceSetZ3_def (W : Set Euclid3) (z : ℝ) :
    sliceSetZ3 W z = {q | vec3 (q 0) (q 1) z ∈ W} := rfl

/-- Defining formula for `sliceXY3`. -/
theorem sliceXY3_def (f : Euclid3 → ℝ) (x y z : ℝ) :
    sliceXY3 f x y z = f (vec3 x y z) := rfl

/-- Defining formula for `sliceXZ3`. -/
theorem sliceXZ3_def (f : Euclid3 → ℝ) (x z y : ℝ) :
    sliceXZ3 f x z y = f (vec3 x y z) := rfl

/-- Defining formula for `sliceYZ3`. -/
theorem sliceYZ3_def (f : Euclid3 → ℝ) (y z x : ℝ) :
    sliceYZ3 f y z x = f (vec3 x y z) := rfl

/-- Defining formula for `sliceSetXY3`. -/
theorem sliceSetXY3_def (W : Set Euclid3) (x y : ℝ) :
    sliceSetXY3 W x y = {z | vec3 x y z ∈ W} := rfl

/-- Defining formula for `sliceSetXZ3`. -/
theorem sliceSetXZ3_def (W : Set Euclid3) (x z : ℝ) :
    sliceSetXZ3 W x z = {y | vec3 x y z ∈ W} := rfl

/-- Defining formula for `sliceSetYZ3`. -/
theorem sliceSetYZ3_def (W : Set Euclid3) (y z : ℝ) :
    sliceSetYZ3 W y z = {x | vec3 x y z ∈ W} := rfl

/-- Iterated partial derivative $\frac{\partial^{i+j+k} f}{\partial x^i \partial y^j \partial z^k}$
on $\mathbb{R}^3$, defined by iterating directional derivatives along `e30`, `e31`, `e32`. -/
noncomputable def partialDeriv3 : ℕ → ℕ → ℕ → (Euclid3 → ℝ) → (Euclid3 → ℝ)
  | 0, 0, 0, f => f
  | i + 1, j, k, f =>
      partialDeriv3 i j k (fun p ↦ fderiv ℝ f p e30)
  | 0, j + 1, k, f =>
      partialDeriv3 0 j k (fun p ↦ fderiv ℝ f p e31)
  | 0, 0, k + 1, f =>
      partialDeriv3 0 0 k (fun p ↦ fderiv ℝ f p e32)

/-- Zero-order partial derivative `partialDeriv3 0 0 0 f` equals `f`. -/
@[simp]
theorem partialDeriv3_zero_eq (f : Euclid3 → ℝ) : partialDeriv3 0 0 0 f = f := by
  rw [partialDeriv3]

/-- Step along $x$: `partialDeriv3 (i + 1) j k f` equals `partialDeriv3 i j k (∂_x f)`. -/
@[simp]
theorem partialDeriv3_succ_x_eq (i j k : ℕ) (f : Euclid3 → ℝ) :
    partialDeriv3 (i + 1) j k f = partialDeriv3 i j k (fun p ↦ fderiv ℝ f p e30) := by
  rw [partialDeriv3]

/-- Step along $y$: `partialDeriv3 0 (j + 1) k f` equals `partialDeriv3 0 j k (∂_y f)`. -/
@[simp]
theorem partialDeriv3_zero_succ_y_eq (j k : ℕ) (f : Euclid3 → ℝ) :
    partialDeriv3 0 (j + 1) k f = partialDeriv3 0 j k (fun p ↦ fderiv ℝ f p e31) := by
  rw [partialDeriv3]

/-- Step along $z$: `partialDeriv3 0 0 (k + 1) f` equals `partialDeriv3 0 0 k (∂_z f)`. -/
@[simp]
theorem partialDeriv3_zero_zero_succ_z_eq (k : ℕ) (f : Euclid3 → ℝ) :
    partialDeriv3 0 0 (k + 1) f = partialDeriv3 0 0 k (fun p ↦ fderiv ℝ f p e32) := by
  rw [partialDeriv3]

/-- Condition `(vi)` of 3D normality: uniform bound `val` on the zero counts on $W^c$ of
$g, g', g'', g''', g''''$ for $g \in \{f_{x,y}, f_{x,z}, f_{y,z}\}$. -/
def HasUniformZeroBound3D (W : Set Euclid3) (f : Euclid3 → ℝ) : Prop :=
  ∃ val : ℕ,
    (∀ x y : ℝ, ∀ m ≤ 4,
      {z ∈ (sliceSetXY3 W x y)ᶜ | iteratedDeriv m (sliceXY3 f x y) z = 0}.Finite ∧
      {z ∈ (sliceSetXY3 W x y)ᶜ | iteratedDeriv m (sliceXY3 f x y) z = 0}.ncard ≤ val) ∧
    (∀ x z : ℝ, ∀ m ≤ 4,
      {y ∈ (sliceSetXZ3 W x z)ᶜ | iteratedDeriv m (sliceXZ3 f x z) y = 0}.Finite ∧
      {y ∈ (sliceSetXZ3 W x z)ᶜ | iteratedDeriv m (sliceXZ3 f x z) y = 0}.ncard ≤ val) ∧
    (∀ y z : ℝ, ∀ m ≤ 4,
      {x ∈ (sliceSetYZ3 W y z)ᶜ | iteratedDeriv m (sliceYZ3 f y z) x = 0}.Finite ∧
      {x ∈ (sliceSetYZ3 W y z)ᶜ | iteratedDeriv m (sliceYZ3 f y z) x = 0}.ncard ≤ val)

/-- A finite union of at most `S` open intervals of total length at most `R`. -/
def InBoundedIntervals (S : ℕ) (R : ℝ) (Z : Set ℝ) : Prop :=
  ∃ (n : ℕ) (a b : Fin n → ℝ), n ≤ S ∧
    (∀ i, a i ≤ b i) ∧
    (∑ i, (b i - a i)) ≤ R ∧
    Z ⊆ ⋃ i, Ioo (a i) (b i)

/-- Condition `(vi)'` of 3D quasi-normality: for sufficiently large two-variable slices, the
zeros on $W^c$ of derivatives up to order $4$ lie in at most `S` intervals of total length at
most `R`. -/
def HasBoundedZeroIntervals3D (W : Set Euclid3) (f : Euclid3 → ℝ) : Prop :=
  ∃ R₀ > 0, ∃ S : ℕ, ∃ R > 0,
    (∀ x y : ℝ, R₀ < ‖vec2 x y‖ → ∀ m ≤ 4,
      InBoundedIntervals S R
        {z ∈ (sliceSetXY3 W x y)ᶜ | iteratedDeriv m (sliceXY3 f x y) z = 0}) ∧
    (∀ x z : ℝ, R₀ < ‖vec2 x z‖ → ∀ m ≤ 4,
      InBoundedIntervals S R
        {y ∈ (sliceSetXZ3 W x z)ᶜ | iteratedDeriv m (sliceXZ3 f x z) y = 0}) ∧
    (∀ y z : ℝ, R₀ < ‖vec2 y z‖ → ∀ m ≤ 4,
      InBoundedIntervals S R
        {x ∈ (sliceSetYZ3 W y z)ᶜ | iteratedDeriv m (sliceYZ3 f y z) x = 0})

/-- A smooth function $f : \mathbb{R}^3 \setminus W \to \mathbb{R}$ ($W$ closed and bounded) is
normal if every 2D coordinate slice is 2D normal, $f$ is of very moderate decrease, every
partial derivative of order $i + j + k \ge 1$ is of moderate decrease $i + j + k + 1$, and
derivatives up to order $4$ along lines have uniformly bounded zero counts. -/
def IsNormal3D (W : Set Euclid3) (f : Euclid3 → ℝ) : Prop :=
  IsClosed W ∧ Bornology.IsBounded W ∧ ContDiffOn ℝ ∞ f Wᶜ ∧
  (∀ x : ℝ, IsNormal2D (sliceSetX3 W x) (sliceX3 f x)) ∧
  (∀ y : ℝ, IsNormal2D (sliceSetY3 W y) (sliceY3 f y)) ∧
  (∀ z : ℝ, IsNormal2D (sliceSetZ3 W z) (sliceZ3 f z)) ∧
  IsVeryModerateDecrease3D W f ∧
  (∀ i j k : ℕ, 1 ≤ i + j + k → IsModerateDecreaseN3D (i + j + k + 1) W (partialDeriv3 i j k f)) ∧
  HasUniformZeroBound3D W f

/-- A smooth function $f : \mathbb{R}^3 \setminus W \to \mathbb{R}$ ($W$ closed and bounded) is
quasi-normal if every 2D coordinate slice is 2D quasi-normal, `(iv)` and `(v)` hold, and
`HasBoundedZeroIntervals3D` (`(vi)'`) holds. -/
def IsQuasiNormal3D (W : Set Euclid3) (f : Euclid3 → ℝ) : Prop :=
  IsClosed W ∧ Bornology.IsBounded W ∧ ContDiffOn ℝ ∞ f Wᶜ ∧
  (∀ x : ℝ, IsQuasiNormal2D (sliceSetX3 W x) (sliceX3 f x)) ∧
  (∀ y : ℝ, IsQuasiNormal2D (sliceSetY3 W y) (sliceY3 f y)) ∧
  (∀ z : ℝ, IsQuasiNormal2D (sliceSetZ3 W z) (sliceZ3 f z)) ∧
  IsVeryModerateDecrease3D W f ∧
  (∀ i j k : ℕ, 1 ≤ i + j + k → IsModerateDecreaseN3D (i + j + k + 1) W (partialDeriv3 i j k f)) ∧
  HasBoundedZeroIntervals3D W f

/-- A smooth function $f : \mathbb{R}^3 \setminus W \to \mathbb{R}$ ($W$ closed and bounded) is
quasi-split normal if every 2D coordinate slice is 2D quasi-split normal, `(iv)` and `(v)` hold,
and outside a closed ball $f = f_1 + f_2$ with $f_1, f_2$ 3D quasi-normal. -/
def IsQuasiSplitNormal3D (W : Set Euclid3) (f : Euclid3 → ℝ) : Prop :=
  IsClosed W ∧ Bornology.IsBounded W ∧ ContDiffOn ℝ ∞ f Wᶜ ∧
  (∀ x : ℝ, IsQuasiSplitNormal2D (sliceSetX3 W x) (sliceX3 f x)) ∧
  (∀ y : ℝ, IsQuasiSplitNormal2D (sliceSetY3 W y) (sliceY3 f y)) ∧
  (∀ z : ℝ, IsQuasiSplitNormal2D (sliceSetZ3 W z) (sliceZ3 f z)) ∧
  IsVeryModerateDecrease3D W f ∧
  (∀ i j k : ℕ, 1 ≤ i + j + k → IsModerateDecreaseN3D (i + j + k + 1) W (partialDeriv3 i j k f)) ∧
  (∃ R₀ > 0, ∃ f₁ f₂ : Euclid3 → ℝ,
    IsQuasiNormal3D (Metric.closedBall 0 R₀) f₁ ∧
    IsQuasiNormal3D (Metric.closedBall 0 R₀) f₂ ∧
    ∀ p : Euclid3, R₀ < ‖p‖ → f p = f₁ p + f₂ p)

end Papers.arxiv_2403_09584
