module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Phuong Tran, Thanh-Nhan Nguyen,
   Thai-Hung Nguyen, Tan-Phuc Nguyen, Tien-Khai Nguyen, Cong-Duy-Nguyen Nguyen, and
   Trung-Hieu Huynh, "A new approach to convergence analysis of iterative models with
   optimal error bounds", arXiv:2401.02093 (v1), https://arxiv.org/abs/2401.02093v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Foundations for Optimal Error Bounds of Iterative Fixed-Point Models

This module formalizes the foundational definitions and basic API from Sections 1–3 of
Minh-Phuong Tran et al., *"A new approach to convergence analysis of iterative models with
optimal error bounds"* (`arXiv:2401.02093v1`), building on
`PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging`.

## Main declarations

- **Operator classes and common fixed points**: `IsNonexpansiveWithOn`, `IsContractionWithOn`,
  `commonFixedPointsOn`, together with bridges to `IsNonexpansiveOn` and `fixedPointsOn`.
- **Convergence ratios and asymptotic equivalences**: `convRatio`, `ConvergesFaster`, `SeqEquiv`,
  and `SeriesEquiv`.
- **Iterative schemes**: `iterSeq`, `ishikawaStep`, and `modifiedIshikawaStep`, with
  convex-set invariance and common-fixed-point invariance lemmas.
- **Optimal error bounds (OUEB / OLEB)**: `IsUpperErrorBoundOn`, `IsOptimalUpperErrorBoundOn`,
  `IsLowerErrorBoundOn`, `IsOptimalLowerErrorBoundOn`, `IsPicardUpperErrorBoundOn`, and
  `IsPicardOptimalUpperErrorBoundOn`, together with convergence consequences.

## Source correspondence

- `\label{def-Ne}`: `IsNonexpansiveWithOn`, `IsContractionWithOn`.
- Definition of $\mathcal{F}(T_1, T_2)$: `commonFixedPointsOn`.
- `\label{def-conv-rate}`, `\label{faster}`, `\label{Ra}`: `convRatio`, `ConvergesFaster`.
- `\label{def-approx}`: `SeqEquiv`.
- `\label{eq:equiv}`: `SeriesEquiv`.
- `\label{P}`, `\label{xn-I}`, `\label{xn-IM}`, `\label{xn-IM-yn}`: `iterSeq`, `ishikawaStep`,
  `modifiedIshikawaStep`.
- `\label{def:upper}`: `IsUpperErrorBoundOn`, `IsOptimalUpperErrorBoundOn`,
  `IsPicardUpperErrorBoundOn`, `IsPicardOptimalUpperErrorBoundOn`.
- `\label{def:lower}`: `IsLowerErrorBoundOn`, `IsOptimalLowerErrorBoundOn`.

## Formalization notes

See `ExamplesAndErrata` and `README.md#formalization-notes` for the Picard optimal upper error
bound index shift (Example 2.5) and later theorem hypotheses.
-/

@[expose] public section

namespace Papers.arxiv_2401_02093.FixedPoint.OptimalErrorBounds

open Filter Topology

section OperatorClasses

variable {X : Type*} [NormedAddCommGroup X]

/-- A mapping $T : X \to X$ belongs to $\mathbf{Ne}_{\alpha}(\Omega)$ if $\alpha \in [0, 1]$,
$T(\Omega) \subseteq \Omega$, and $\|T(x) - T(y)\| \le \alpha \|x - y\|$ for all $x, y \in \Omega$.
-/
def IsNonexpansiveWithOn (Ω : Set X) (α : ℝ) (T : X → X) : Prop :=
  α ∈ Set.Icc (0 : ℝ) 1 ∧ Set.MapsTo T Ω Ω ∧
    ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → ‖T x - T y‖ ≤ α * ‖x - y‖

/-- Definitional equality for `IsNonexpansiveWithOn`. -/
theorem isNonexpansiveWithOn_def (Ω : Set X) (α : ℝ) (T : X → X) :
    IsNonexpansiveWithOn Ω α T = (α ∈ Set.Icc (0 : ℝ) 1 ∧ Set.MapsTo T Ω Ω ∧
      ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → ‖T x - T y‖ ≤ α * ‖x - y‖) := rfl

/-- Unfolding equivalence for `IsNonexpansiveWithOn`. -/
@[simp, grind =]
theorem isNonexpansiveWithOn_iff {Ω : Set X} {α : ℝ} {T : X → X} :
    IsNonexpansiveWithOn Ω α T ↔ α ∈ Set.Icc (0 : ℝ) 1 ∧ Set.MapsTo T Ω Ω ∧
      ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → ‖T x - T y‖ ≤ α * ‖x - y‖ := Iff.rfl

/-- Extraction of `α ∈ [0, 1]` from `IsNonexpansiveWithOn`. -/
theorem IsNonexpansiveWithOn.const_mem {Ω : Set X} {α : ℝ} {T : X → X}
    (hT : IsNonexpansiveWithOn Ω α T) : α ∈ Set.Icc (0 : ℝ) 1 := hT.1

/-- Extraction of self-mapping invariance from `IsNonexpansiveWithOn`. -/
theorem IsNonexpansiveWithOn.mapsTo {Ω : Set X} {α : ℝ} {T : X → X}
    (hT : IsNonexpansiveWithOn Ω α T) : Set.MapsTo T Ω Ω := hT.2.1

/-- Extraction of the $\alpha$-Lipschitz norm bound from `IsNonexpansiveWithOn`. -/
theorem IsNonexpansiveWithOn.norm_sub_le {Ω : Set X} {α : ℝ} {T : X → X}
    (hT : IsNonexpansiveWithOn Ω α T) {x y : X} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖T x - T y‖ ≤ α * ‖x - y‖ := hT.2.2 hx hy

/-- Every `IsNonexpansiveWithOn` map is nonexpansive in the sense of `IsNonexpansiveOn`. -/
theorem IsNonexpansiveWithOn.isNonexpansiveOn {Ω : Set X} {α : ℝ} {T : X → X}
    (hT : IsNonexpansiveWithOn Ω α T) : IsNonexpansiveOn Ω T := fun _ hx _ hy ↦
  (hT.2.2 hx hy).trans (mul_le_of_le_one_left (norm_nonneg _) hT.1.2)

/-- Bridge identifying $\mathbf{Ne}_{1}(\Omega)$ with self-maps satisfying `IsNonexpansiveOn`. -/
theorem isNonexpansiveWithOn_one_iff {Ω : Set X} {T : X → X} :
    IsNonexpansiveWithOn Ω 1 T ↔ Set.MapsTo T Ω Ω ∧ IsNonexpansiveOn Ω T := by
  simp [isNonexpansiveWithOn_iff, isNonexpansiveOn_iff]

/-- A mapping $T : X \to X$ is an $\alpha$-contraction on $\Omega$
($T \in \mathbf{Co}_{\alpha}(\Omega)$) if $\alpha < 1$ and $T \in \mathbf{Ne}_{\alpha}(\Omega)$. -/
def IsContractionWithOn (Ω : Set X) (α : ℝ) (T : X → X) : Prop :=
  α < 1 ∧ IsNonexpansiveWithOn Ω α T

/-- Definitional equality for `IsContractionWithOn`. -/
theorem isContractionWithOn_def (Ω : Set X) (α : ℝ) (T : X → X) :
    IsContractionWithOn Ω α T = (α < 1 ∧ IsNonexpansiveWithOn Ω α T) := rfl

/-- Unfolding equivalence for `IsContractionWithOn`. -/
@[simp, grind =]
theorem isContractionWithOn_iff {Ω : Set X} {α : ℝ} {T : X → X} :
    IsContractionWithOn Ω α T ↔ α < 1 ∧ IsNonexpansiveWithOn Ω α T := Iff.rfl

/-- The common fixed-point locus $\mathcal{F}(T_1, T_2) = \Omega \cap \mathrm{Fix}(T_1) \cap
\mathrm{Fix}(T_2)$ of two mappings on $\Omega$. -/
def commonFixedPointsOn {Y : Type*} (Ω : Set Y) (T₁ T₂ : Y → Y) : Set Y :=
  fixedPointsOn Ω T₁ ∩ fixedPointsOn Ω T₂

/-- Definitional equality for `commonFixedPointsOn`. -/
theorem commonFixedPointsOn_def {Y : Type*} (Ω : Set Y) (T₁ T₂ : Y → Y) :
    commonFixedPointsOn Ω T₁ T₂ = fixedPointsOn Ω T₁ ∩ fixedPointsOn Ω T₂ := rfl

/-- Membership characterization for `commonFixedPointsOn`. -/
@[simp, grind =]
theorem mem_commonFixedPointsOn_iff {Y : Type*} {Ω : Set Y} {T₁ T₂ : Y → Y} {x : Y} :
    x ∈ commonFixedPointsOn Ω T₁ T₂ ↔
      x ∈ Ω ∧ Function.IsFixedPt T₁ x ∧ Function.IsFixedPt T₂ x := by
  simp only [commonFixedPointsOn, Set.mem_inter_iff, mem_fixedPointsOn_iff]
  tauto

/-- Every point of `commonFixedPointsOn Ω T₁ T₂` lies in `Ω`. -/
theorem commonFixedPointsOn_subset {Y : Type*} (Ω : Set Y) (T₁ T₂ : Y → Y) :
    commonFixedPointsOn Ω T₁ T₂ ⊆ Ω :=
  Set.inter_subset_left.trans (fixedPointsOn_subset Ω T₁)

end OperatorClasses

section RatesAndEquivalence

variable {X : Type*} [NormedAddCommGroup X]

/-- Convergence comparison ratio $\mathcal{R}(u, x, p)$ defined by $\|u - p\| / \|x - p\|$ when
$x \neq p$, $1$ when $u \neq x = p$, and $0$ when $u = x = p$. -/
noncomputable def convRatio (u x p : X) : ℝ :=
  @ite ℝ (x ≠ p) (Classical.propDecidable _) (‖u - p‖ / ‖x - p‖)
    (@ite ℝ (u ≠ p) (Classical.propDecidable _) 1 0)

/-- Definitional equality for `convRatio`. -/
theorem convRatio_def (u x p : X) :
    convRatio u x p = @ite ℝ (x ≠ p) (Classical.propDecidable _) (‖u - p‖ / ‖x - p‖)
      (@ite ℝ (u ≠ p) (Classical.propDecidable _) 1 0) := rfl

/-- When $x \neq p$, `convRatio u x p` equals $\|u - p\| / \|x - p\|$. -/
@[simp]
theorem convRatio_of_ne {u x p : X} (hx : x ≠ p) :
    convRatio u x p = ‖u - p‖ / ‖x - p‖ := by
  classical simp [convRatio, hx]

/-- When $u = p$, `convRatio p x p` vanishes. -/
@[simp]
theorem convRatio_self_left (x p : X) : convRatio p x p = 0 := by
  classical by_cases hx : x = p <;> simp [convRatio, hx]

/-- Nonnegativity of `convRatio`. -/
theorem convRatio_nonneg (u x p : X) : 0 ≤ convRatio u x p := by
  classical
  by_cases hx : x ≠ p
  · rw [convRatio_of_ne hx]; positivity
  · by_cases hu : u ≠ p <;> simp [convRatio, hx, hu]

/-- Upper and lower bounds on `convRatio u x p` from positive constants bounding $\|u - p\|$ and
$\|x - p\|$ when $x \neq p$. -/
theorem convRatio_le_div_of_bounds {u x p : X} (hx : x ≠ p) {a b : ℝ} (hb : 0 < b)
    (hu : ‖u - p‖ ≤ a) (hl : b ≤ ‖x - p‖) :
    convRatio u x p ≤ a / b := by
  rw [convRatio_of_ne hx]
  exact div_le_div₀ (le_trans (norm_nonneg _) hu) hu hb hl

/-- Lower bound on `convRatio u x p` from a lower bound on $\|u - p\|$ and upper bound on
$\|x - p\|$ when $x \neq p$. -/
theorem div_le_convRatio_of_bounds {u x p : X} (hx : x ≠ p) {a b : ℝ}
    (hl : a ≤ ‖u - p‖) (hu : ‖x - p‖ ≤ b) :
    a / b ≤ convRatio u x p := by
  rw [convRatio_of_ne hx]
  exact div_le_div₀ (norm_nonneg _) hl (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) hu

/-- A sequence $(u_n)$ converges to $p$ faster than $(x_n)$ if both converge to $p$ and
$\mathcal{R}(u_n, x_n, p) \to 0$ as $n \to \infty$. -/
def ConvergesFaster (u x : ℕ → X) (p : X) : Prop :=
  Tendsto u atTop (𝓝 p) ∧ Tendsto x atTop (𝓝 p) ∧
    Tendsto (fun n ↦ convRatio (u n) (x n) p) atTop (𝓝 0)

/-- Definitional equality for `ConvergesFaster`. -/
theorem convergesFaster_def (u x : ℕ → X) (p : X) :
    ConvergesFaster u x p = (Tendsto u atTop (𝓝 p) ∧ Tendsto x atTop (𝓝 p) ∧
      Tendsto (fun n ↦ convRatio (u n) (x n) p) atTop (𝓝 0)) := rfl

/-- Unfolding equivalence for `ConvergesFaster`. -/
@[simp, grind =]
theorem convergesFaster_iff {u x : ℕ → X} {p : X} :
    ConvergesFaster u x p ↔ Tendsto u atTop (𝓝 p) ∧ Tendsto x atTop (𝓝 p) ∧
      Tendsto (fun n ↦ convRatio (u n) (x n) p) atTop (𝓝 0) := Iff.rfl

/-- Asymptotic two-sided constant equivalence $u_n \approx v_n$ on $\mathbb{N}$: there exist
constants $c_1, c_2 > 0$ such that $c_1 u_n \le v_n \le c_2 u_n$ for all $n \in \mathbb{N}$. -/
def SeqEquiv (u v : ℕ → ℝ) : Prop :=
  ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, c₁ * u n ≤ v n ∧ v n ≤ c₂ * u n

/-- Definitional equality for `SeqEquiv`. -/
theorem seqEquiv_def (u v : ℕ → ℝ) :
    SeqEquiv u v = (∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, c₁ * u n ≤ v n ∧ v n ≤ c₂ * u n) := rfl

/-- Unfolding equivalence for `SeqEquiv`. -/
@[simp, grind =]
theorem seqEquiv_iff {u v : ℕ → ℝ} :
    SeqEquiv u v ↔ ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, c₁ * u n ≤ v n ∧ v n ≤ c₂ * u n := Iff.rfl

/-- Symmetry of two-sided constant equivalence `SeqEquiv`. -/
theorem SeqEquiv.symm {u v : ℕ → ℝ} (h : SeqEquiv u v) : SeqEquiv v u := by
  rcases h with ⟨c₁, hc₁, c₂, hc₂, hbound⟩
  refine ⟨c₂⁻¹, inv_pos.mpr hc₂, c₁⁻¹, inv_pos.mpr hc₁, fun n ↦ ?_⟩
  rcases hbound n with ⟨h1, h2⟩
  exact ⟨(inv_mul_le_iff₀ hc₂).mpr h2, (le_inv_mul_iff₀ hc₁).mpr h1⟩

/-- Symmetry equivalence for `SeqEquiv`. -/
theorem seqEquiv_comm {u v : ℕ → ℝ} : SeqEquiv u v ↔ SeqEquiv v u :=
  ⟨SeqEquiv.symm, SeqEquiv.symm⟩

/-- Equivalence of series convergence/divergence $\sum_{k=0}^\infty a_k \sim \sum_{k=0}^\infty b_k$
for nonnegative real sequences (both summable or both non-summable). -/
def SeriesEquiv (a b : ℕ → ℝ) : Prop := Summable a ↔ Summable b

/-- Definitional equality for `SeriesEquiv`. -/
theorem seriesEquiv_def (a b : ℕ → ℝ) :
    SeriesEquiv a b = (Summable a ↔ Summable b) := rfl

/-- Unfolding equivalence for `SeriesEquiv`. -/
@[simp, grind =]
theorem seriesEquiv_iff {a b : ℕ → ℝ} :
    SeriesEquiv a b ↔ (Summable a ↔ Summable b) := Iff.rfl

end RatesAndEquivalence

section IterativeProcesses

/-- General time-dependent two-operator iterative sequence
$x_{n+1} = \mathrm{step}_n(T_1, T_2, x_n)$ starting from $x_0$. -/
def iterSeq {X : Type*} (step : ℕ → (X → X) → (X → X) → X → X)
    (T₁ T₂ : X → X) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 => step n T₁ T₂ (iterSeq step T₁ T₂ x₀ n)

/-- Initial term of `iterSeq`. -/
@[simp, grind =]
theorem iterSeq_zero {X : Type*} (step : ℕ → (X → X) → (X → X) → X → X)
    (T₁ T₂ : X → X) (x₀ : X) : iterSeq step T₁ T₂ x₀ 0 = x₀ := rfl

/-- Recurrence step of `iterSeq`. -/
@[simp, grind =]
theorem iterSeq_succ {X : Type*} (step : ℕ → (X → X) → (X → X) → X → X)
    (T₁ T₂ : X → X) (x₀ : X) (n : ℕ) :
    iterSeq step T₁ T₂ x₀ (n + 1) = step n T₁ T₂ (iterSeq step T₁ T₂ x₀ n) := rfl

/-- Orbit invariance of `iterSeq` inside $\Omega$ when every step preserves $\Omega$. -/
theorem iterSeq_mem {X : Type*} {step : ℕ → (X → X) → (X → X) → X → X}
    {T₁ T₂ : X → X} {Ω : Set X} (hstep : ∀ n : ℕ, ∀ x ∈ Ω, step n T₁ T₂ x ∈ Ω)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) (n : ℕ) : iterSeq step T₁ T₂ x₀ n ∈ Ω := by
  induction n with
  | zero => exact hx₀
  | succ k ih => exact hstep k _ ih

/-- Stationarity of `iterSeq` when started at a point fixed by every step. -/
theorem iterSeq_fixedPt {X : Type*} {step : ℕ → (X → X) → (X → X) → X → X}
    {T₁ T₂ : X → X} {xStar : X} (hstep : ∀ n : ℕ, step n T₁ T₂ xStar = xStar)
    (n : ℕ) : iterSeq step T₁ T₂ xStar n = xStar := by
  induction n with
  | zero => rfl
  | succ k ih => rw [iterSeq_succ, ih, hstep k]

section IshikawaSteps

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- One step of the two-mapping Ishikawa iteration scheme:
$(1 - b_n) x + b_n T_2((1 - a_n) x + a_n T_1(x))$. -/
def ishikawaStep (a b : ℕ → ℝ) (n : ℕ) (T₁ T₂ : X → X) (x : X) : X :=
  (1 - b n) • x + b n • T₂ (krasnoselskiiAvg (a n) T₁ x)

/-- Definitional equality for `ishikawaStep`. -/
theorem ishikawaStep_def (a b : ℕ → ℝ) (n : ℕ) (T₁ T₂ : X → X) :
    ishikawaStep a b n T₁ T₂ =
      fun x ↦ (1 - b n) • x + b n • T₂ (krasnoselskiiAvg (a n) T₁ x) := rfl

/-- Evaluation formula for `ishikawaStep`. -/
@[simp, grind =]
theorem ishikawaStep_apply (a b : ℕ → ℝ) (n : ℕ) (T₁ T₂ : X → X) (x : X) :
    ishikawaStep a b n T₁ T₂ x =
      (1 - b n) • x + b n • T₂ (krasnoselskiiAvg (a n) T₁ x) := rfl

/-- Convex-set invariance of `ishikawaStep` when parameters lie in $[0, 1]$ and $T_1, T_2$ map
$\Omega$ to $\Omega$. -/
theorem mapsTo_ishikawaStep {Ω : Set X} (hΩ : Convex ℝ Ω) {a b : ℕ → ℝ}
    (ha : ∀ n : ℕ, a n ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ n : ℕ, b n ∈ Set.Icc (0 : ℝ) 1)
    {T₁ T₂ : X → X} (hT₁ : Set.MapsTo T₁ Ω Ω) (hT₂ : Set.MapsTo T₂ Ω Ω) (n : ℕ) :
    Set.MapsTo (ishikawaStep a b n T₁ T₂) Ω Ω := by
  intro x hx
  have hy : krasnoselskiiAvg (a n) T₁ x ∈ Ω := mapsTo_krasnoselskiiAvg hΩ hT₁ (ha n) hx
  exact hΩ hx (hT₂ hy) (sub_nonneg.mpr (hb n).2) (hb n).1 (sub_add_cancel 1 (b n))

/-- Every common fixed point of $T_1, T_2$ is fixed by `ishikawaStep`. -/
theorem isFixedPt_ishikawaStep {T₁ T₂ : X → X} {xStar : X}
    (h₁ : Function.IsFixedPt T₁ xStar) (h₂ : Function.IsFixedPt T₂ xStar)
    (a b : ℕ → ℝ) (n : ℕ) : ishikawaStep a b n T₁ T₂ xStar = xStar := by
  rw [ishikawaStep_apply, (isFixedPt_krasnoselskiiAvg_of_isFixedPt h₁ (a n)).eq, h₂.eq,
    ← add_smul, sub_add_cancel, one_smul]

/-- One step of the modified two-mapping Ishikawa iteration scheme:
$(1 - b_n) y + b_n T_2(y)$ where $y = (1 - a_n) x + a_n T_1(x)$. -/
def modifiedIshikawaStep (a b : ℕ → ℝ) (n : ℕ) (T₁ T₂ : X → X) (x : X) : X :=
  krasnoselskiiAvg (b n) T₂ (krasnoselskiiAvg (a n) T₁ x)

/-- Definitional equality for `modifiedIshikawaStep`. -/
theorem modifiedIshikawaStep_def (a b : ℕ → ℝ) (n : ℕ) (T₁ T₂ : X → X) :
    modifiedIshikawaStep a b n T₁ T₂ =
      fun x ↦ krasnoselskiiAvg (b n) T₂ (krasnoselskiiAvg (a n) T₁ x) := rfl

/-- Evaluation formula for `modifiedIshikawaStep`. -/
@[simp, grind =]
theorem modifiedIshikawaStep_apply (a b : ℕ → ℝ) (n : ℕ) (T₁ T₂ : X → X) (x : X) :
    modifiedIshikawaStep a b n T₁ T₂ x =
      krasnoselskiiAvg (b n) T₂ (krasnoselskiiAvg (a n) T₁ x) := rfl

/-- Convex-set invariance of `modifiedIshikawaStep` when parameters lie in $[0, 1]$ and
$T_1, T_2$ map $\Omega$ to $\Omega$. -/
theorem mapsTo_modifiedIshikawaStep {Ω : Set X} (hΩ : Convex ℝ Ω) {a b : ℕ → ℝ}
    (ha : ∀ n : ℕ, a n ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ n : ℕ, b n ∈ Set.Icc (0 : ℝ) 1)
    {T₁ T₂ : X → X} (hT₁ : Set.MapsTo T₁ Ω Ω) (hT₂ : Set.MapsTo T₂ Ω Ω) (n : ℕ) :
    Set.MapsTo (modifiedIshikawaStep a b n T₁ T₂) Ω Ω :=
  (mapsTo_krasnoselskiiAvg hΩ hT₂ (hb n)).comp (mapsTo_krasnoselskiiAvg hΩ hT₁ (ha n))

/-- Every common fixed point of $T_1, T_2$ is fixed by `modifiedIshikawaStep`. -/
theorem isFixedPt_modifiedIshikawaStep {T₁ T₂ : X → X} {xStar : X}
    (h₁ : Function.IsFixedPt T₁ xStar) (h₂ : Function.IsFixedPt T₂ xStar)
    (a b : ℕ → ℝ) (n : ℕ) : modifiedIshikawaStep a b n T₁ T₂ xStar = xStar := by
  rw [modifiedIshikawaStep_apply, (isFixedPt_krasnoselskiiAvg_of_isFixedPt h₁ (a n)).eq,
    (isFixedPt_krasnoselskiiAvg_of_isFixedPt h₂ (b n)).eq]

end IshikawaSteps

end IterativeProcesses

section OptimalErrorBounds

variable {X : Type*} [NormedAddCommGroup X]

/-- A nonnegative sequence $(\mathcal{U}_n)_{n \in \mathbb{N}}$ is an upper error bound sequence
for the iterative process `step` on $\Omega$ with parameters $(\alpha_1, \alpha_2)$ if
$\|x_{n+1} - x^*\| \le \mathcal{U}_n \|x_0 - x^*\|$ for all
$T_1 \in \mathbf{Ne}_{\alpha_1}(\Omega)$, $T_2 \in \mathbf{Ne}_{\alpha_2}(\Omega)$,
$x_0 \in \Omega$, $x^* \in \mathcal{F}(T_1, T_2)$, and $n \in \mathbb{N}$. -/
def IsUpperErrorBoundOn (Ω : Set X) (α₁ α₂ : ℝ)
    (step : ℕ → (X → X) → (X → X) → X → X) (U : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 ≤ U n) ∧
    ∀ T₁ T₂ : X → X, IsNonexpansiveWithOn Ω α₁ T₁ → IsNonexpansiveWithOn Ω α₂ T₂ →
      ∀ x₀ ∈ Ω, ∀ xStar ∈ commonFixedPointsOn Ω T₁ T₂,
        ∀ n : ℕ, ‖iterSeq step T₁ T₂ x₀ (n + 1) - xStar‖ ≤ U n * ‖x₀ - xStar‖

/-- Definitional equality for `IsUpperErrorBoundOn`. -/
theorem isUpperErrorBoundOn_def (Ω : Set X) (α₁ α₂ : ℝ)
    (step : ℕ → (X → X) → (X → X) → X → X) (U : ℕ → ℝ) :
    IsUpperErrorBoundOn Ω α₁ α₂ step U = ((∀ n : ℕ, 0 ≤ U n) ∧
      ∀ T₁ T₂ : X → X, IsNonexpansiveWithOn Ω α₁ T₁ → IsNonexpansiveWithOn Ω α₂ T₂ →
        ∀ x₀ ∈ Ω, ∀ xStar ∈ commonFixedPointsOn Ω T₁ T₂,
          ∀ n : ℕ, ‖iterSeq step T₁ T₂ x₀ (n + 1) - xStar‖ ≤ U n * ‖x₀ - xStar‖) := rfl

/-- Unfolding equivalence for `IsUpperErrorBoundOn`. -/
@[simp, grind =]
theorem isUpperErrorBoundOn_iff {Ω : Set X} {α₁ α₂ : ℝ}
    {step : ℕ → (X → X) → (X → X) → X → X} {U : ℕ → ℝ} :
    IsUpperErrorBoundOn Ω α₁ α₂ step U ↔ (∀ n : ℕ, 0 ≤ U n) ∧
      ∀ T₁ T₂ : X → X, IsNonexpansiveWithOn Ω α₁ T₁ → IsNonexpansiveWithOn Ω α₂ T₂ →
        ∀ x₀ ∈ Ω, ∀ xStar ∈ commonFixedPointsOn Ω T₁ T₂,
          ∀ n : ℕ, ‖iterSeq step T₁ T₂ x₀ (n + 1) - xStar‖ ≤ U n * ‖x₀ - xStar‖ := Iff.rfl

/-- An upper error bound sequence $(\mathcal{U}_n)$ is optimal (OUEB) if some pair
$T_1 \in \mathbf{Ne}_{\alpha_1}(\Omega)$, $T_2 \in \mathbf{Ne}_{\alpha_2}(\Omega)$ with
$x^* \in \mathcal{F}(T_1, T_2)$ and $x_0 \in \Omega$ (with $x_0 \neq x^*$ whenever $\Omega$ is
nontrivial) realizes $\|x_{n+1} - x^*\| = \mathcal{U}_n \|x_0 - x^*\|$ for all $n \in \mathbb{N}$.
-/
def IsOptimalUpperErrorBoundOn (Ω : Set X) (α₁ α₂ : ℝ)
    (step : ℕ → (X → X) → (X → X) → X → X) (U : ℕ → ℝ) : Prop :=
  IsUpperErrorBoundOn Ω α₁ α₂ step U ∧
    ∃ T₁ T₂ : X → X, IsNonexpansiveWithOn Ω α₁ T₁ ∧ IsNonexpansiveWithOn Ω α₂ T₂ ∧
      ∃ xStar ∈ commonFixedPointsOn Ω T₁ T₂, ∃ x₀ ∈ Ω, (Ω.Nontrivial → x₀ ≠ xStar) ∧
        ∀ n : ℕ, ‖iterSeq step T₁ T₂ x₀ (n + 1) - xStar‖ = U n * ‖x₀ - xStar‖

/-- Definitional equality for `IsOptimalUpperErrorBoundOn`. -/
theorem isOptimalUpperErrorBoundOn_def (Ω : Set X) (α₁ α₂ : ℝ)
    (step : ℕ → (X → X) → (X → X) → X → X) (U : ℕ → ℝ) :
    IsOptimalUpperErrorBoundOn Ω α₁ α₂ step U = (IsUpperErrorBoundOn Ω α₁ α₂ step U ∧
      ∃ T₁ T₂ : X → X, IsNonexpansiveWithOn Ω α₁ T₁ ∧ IsNonexpansiveWithOn Ω α₂ T₂ ∧
        ∃ xStar ∈ commonFixedPointsOn Ω T₁ T₂, ∃ x₀ ∈ Ω, (Ω.Nontrivial → x₀ ≠ xStar) ∧
          ∀ n : ℕ, ‖iterSeq step T₁ T₂ x₀ (n + 1) - xStar‖ = U n * ‖x₀ - xStar‖) := rfl

/-- Unfolding equivalence for `IsOptimalUpperErrorBoundOn`. -/
@[simp, grind =]
theorem isOptimalUpperErrorBoundOn_iff {Ω : Set X} {α₁ α₂ : ℝ}
    {step : ℕ → (X → X) → (X → X) → X → X} {U : ℕ → ℝ} :
    IsOptimalUpperErrorBoundOn Ω α₁ α₂ step U ↔ IsUpperErrorBoundOn Ω α₁ α₂ step U ∧
      ∃ T₁ T₂ : X → X, IsNonexpansiveWithOn Ω α₁ T₁ ∧ IsNonexpansiveWithOn Ω α₂ T₂ ∧
        ∃ xStar ∈ commonFixedPointsOn Ω T₁ T₂, ∃ x₀ ∈ Ω, (Ω.Nontrivial → x₀ ≠ xStar) ∧
          ∀ n : ℕ, ‖iterSeq step T₁ T₂ x₀ (n + 1) - xStar‖ = U n * ‖x₀ - xStar‖ := Iff.rfl

/-- A nonnegative sequence $(\mathcal{L}_n)_{n \in \mathbb{N}}$ is a lower error bound sequence
for `step` on $\Omega$ with parameters $(\alpha_1, \alpha_2)$ if
$\mathcal{L}_n \|x_0 - x^*\| \le \|x_{n+1} - x^*\|$ for all
$T_1 \in \mathbf{Ne}_{\alpha_1}(\Omega)$, $T_2 \in \mathbf{Ne}_{\alpha_2}(\Omega)$,
$x_0 \in \Omega$, $x^* \in \mathcal{F}(T_1, T_2)$, and $n \in \mathbb{N}$. -/
def IsLowerErrorBoundOn (Ω : Set X) (α₁ α₂ : ℝ)
    (step : ℕ → (X → X) → (X → X) → X → X) (L : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 ≤ L n) ∧
    ∀ T₁ T₂ : X → X, IsNonexpansiveWithOn Ω α₁ T₁ → IsNonexpansiveWithOn Ω α₂ T₂ →
      ∀ x₀ ∈ Ω, ∀ xStar ∈ commonFixedPointsOn Ω T₁ T₂,
        ∀ n : ℕ, L n * ‖x₀ - xStar‖ ≤ ‖iterSeq step T₁ T₂ x₀ (n + 1) - xStar‖

/-- Definitional equality for `IsLowerErrorBoundOn`. -/
theorem isLowerErrorBoundOn_def (Ω : Set X) (α₁ α₂ : ℝ)
    (step : ℕ → (X → X) → (X → X) → X → X) (L : ℕ → ℝ) :
    IsLowerErrorBoundOn Ω α₁ α₂ step L = ((∀ n : ℕ, 0 ≤ L n) ∧
      ∀ T₁ T₂ : X → X, IsNonexpansiveWithOn Ω α₁ T₁ → IsNonexpansiveWithOn Ω α₂ T₂ →
        ∀ x₀ ∈ Ω, ∀ xStar ∈ commonFixedPointsOn Ω T₁ T₂,
          ∀ n : ℕ, L n * ‖x₀ - xStar‖ ≤ ‖iterSeq step T₁ T₂ x₀ (n + 1) - xStar‖) := rfl

/-- Unfolding equivalence for `IsLowerErrorBoundOn`. -/
@[simp, grind =]
theorem isLowerErrorBoundOn_iff {Ω : Set X} {α₁ α₂ : ℝ}
    {step : ℕ → (X → X) → (X → X) → X → X} {L : ℕ → ℝ} :
    IsLowerErrorBoundOn Ω α₁ α₂ step L ↔ (∀ n : ℕ, 0 ≤ L n) ∧
      ∀ T₁ T₂ : X → X, IsNonexpansiveWithOn Ω α₁ T₁ → IsNonexpansiveWithOn Ω α₂ T₂ →
        ∀ x₀ ∈ Ω, ∀ xStar ∈ commonFixedPointsOn Ω T₁ T₂,
          ∀ n : ℕ, L n * ‖x₀ - xStar‖ ≤ ‖iterSeq step T₁ T₂ x₀ (n + 1) - xStar‖ := Iff.rfl

/-- A lower error bound sequence $(\mathcal{L}_n)$ is optimal (OLEB) if some pair
$T_1 \in \mathbf{Ne}_{\alpha_1}(\Omega)$, $T_2 \in \mathbf{Ne}_{\alpha_2}(\Omega)$ with
$x^* \in \mathcal{F}(T_1, T_2)$ and $x_0 \in \Omega$ ($x_0 \neq x^*$ when $\Omega$ is nontrivial)
realizes $\|x_{n+1} - x^*\| = \mathcal{L}_n \|x_0 - x^*\|$ for all $n \in \mathbb{N}$. -/
def IsOptimalLowerErrorBoundOn (Ω : Set X) (α₁ α₂ : ℝ)
    (step : ℕ → (X → X) → (X → X) → X → X) (L : ℕ → ℝ) : Prop :=
  IsLowerErrorBoundOn Ω α₁ α₂ step L ∧
    ∃ T₁ T₂ : X → X, IsNonexpansiveWithOn Ω α₁ T₁ ∧ IsNonexpansiveWithOn Ω α₂ T₂ ∧
      ∃ xStar ∈ commonFixedPointsOn Ω T₁ T₂, ∃ x₀ ∈ Ω, (Ω.Nontrivial → x₀ ≠ xStar) ∧
        ∀ n : ℕ, ‖iterSeq step T₁ T₂ x₀ (n + 1) - xStar‖ = L n * ‖x₀ - xStar‖

/-- Definitional equality for `IsOptimalLowerErrorBoundOn`. -/
theorem isOptimalLowerErrorBoundOn_def (Ω : Set X) (α₁ α₂ : ℝ)
    (step : ℕ → (X → X) → (X → X) → X → X) (L : ℕ → ℝ) :
    IsOptimalLowerErrorBoundOn Ω α₁ α₂ step L = (IsLowerErrorBoundOn Ω α₁ α₂ step L ∧
      ∃ T₁ T₂ : X → X, IsNonexpansiveWithOn Ω α₁ T₁ ∧ IsNonexpansiveWithOn Ω α₂ T₂ ∧
        ∃ xStar ∈ commonFixedPointsOn Ω T₁ T₂, ∃ x₀ ∈ Ω, (Ω.Nontrivial → x₀ ≠ xStar) ∧
          ∀ n : ℕ, ‖iterSeq step T₁ T₂ x₀ (n + 1) - xStar‖ = L n * ‖x₀ - xStar‖) := rfl

/-- Unfolding equivalence for `IsOptimalLowerErrorBoundOn`. -/
@[simp, grind =]
theorem isOptimalLowerErrorBoundOn_iff {Ω : Set X} {α₁ α₂ : ℝ}
    {step : ℕ → (X → X) → (X → X) → X → X} {L : ℕ → ℝ} :
    IsOptimalLowerErrorBoundOn Ω α₁ α₂ step L ↔ IsLowerErrorBoundOn Ω α₁ α₂ step L ∧
      ∃ T₁ T₂ : X → X, IsNonexpansiveWithOn Ω α₁ T₁ ∧ IsNonexpansiveWithOn Ω α₂ T₂ ∧
        ∃ xStar ∈ commonFixedPointsOn Ω T₁ T₂, ∃ x₀ ∈ Ω, (Ω.Nontrivial → x₀ ≠ xStar) ∧
          ∀ n : ℕ, ‖iterSeq step T₁ T₂ x₀ (n + 1) - xStar‖ = L n * ‖x₀ - xStar‖ := Iff.rfl

/-- Upper error bound property for the single-mapping Picard iteration $x_{n+1} = T(x_n)$ on
$\mathbf{Co}_{\alpha}(\Omega)$. -/
def IsPicardUpperErrorBoundOn (Ω : Set X) (α : ℝ) (U : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 ≤ U n) ∧
    ∀ T : X → X, IsContractionWithOn Ω α T →
      ∀ x₀ ∈ Ω, ∀ xStar ∈ fixedPointsOn Ω T,
        ∀ n : ℕ, ‖T^[n + 1] x₀ - xStar‖ ≤ U n * ‖x₀ - xStar‖

/-- Definitional equality for `IsPicardUpperErrorBoundOn`. -/
theorem isPicardUpperErrorBoundOn_def (Ω : Set X) (α : ℝ) (U : ℕ → ℝ) :
    IsPicardUpperErrorBoundOn Ω α U = ((∀ n : ℕ, 0 ≤ U n) ∧
      ∀ T : X → X, IsContractionWithOn Ω α T →
        ∀ x₀ ∈ Ω, ∀ xStar ∈ fixedPointsOn Ω T,
          ∀ n : ℕ, ‖T^[n + 1] x₀ - xStar‖ ≤ U n * ‖x₀ - xStar‖) := rfl

/-- Unfolding equivalence for `IsPicardUpperErrorBoundOn`. -/
@[simp, grind =]
theorem isPicardUpperErrorBoundOn_iff {Ω : Set X} {α : ℝ} {U : ℕ → ℝ} :
    IsPicardUpperErrorBoundOn Ω α U ↔ (∀ n : ℕ, 0 ≤ U n) ∧
      ∀ T : X → X, IsContractionWithOn Ω α T →
        ∀ x₀ ∈ Ω, ∀ xStar ∈ fixedPointsOn Ω T,
          ∀ n : ℕ, ‖T^[n + 1] x₀ - xStar‖ ≤ U n * ‖x₀ - xStar‖ := Iff.rfl

/-- Optimal upper error bound (OUEB) property for the single-mapping Picard iteration on
$\mathbf{Co}_{\alpha}(\Omega)$. -/
def IsPicardOptimalUpperErrorBoundOn (Ω : Set X) (α : ℝ) (U : ℕ → ℝ) : Prop :=
  IsPicardUpperErrorBoundOn Ω α U ∧
    ∃ T : X → X, IsContractionWithOn Ω α T ∧
      ∃ xStar ∈ fixedPointsOn Ω T, ∃ x₀ ∈ Ω, (Ω.Nontrivial → x₀ ≠ xStar) ∧
        ∀ n : ℕ, ‖T^[n + 1] x₀ - xStar‖ = U n * ‖x₀ - xStar‖

/-- Definitional equality for `IsPicardOptimalUpperErrorBoundOn`. -/
theorem isPicardOptimalUpperErrorBoundOn_def (Ω : Set X) (α : ℝ) (U : ℕ → ℝ) :
    IsPicardOptimalUpperErrorBoundOn Ω α U = (IsPicardUpperErrorBoundOn Ω α U ∧
      ∃ T : X → X, IsContractionWithOn Ω α T ∧
        ∃ xStar ∈ fixedPointsOn Ω T, ∃ x₀ ∈ Ω, (Ω.Nontrivial → x₀ ≠ xStar) ∧
          ∀ n : ℕ, ‖T^[n + 1] x₀ - xStar‖ = U n * ‖x₀ - xStar‖) := rfl

/-- Unfolding equivalence for `IsPicardOptimalUpperErrorBoundOn`. -/
@[simp, grind =]
theorem isPicardOptimalUpperErrorBoundOn_iff {Ω : Set X} {α : ℝ} {U : ℕ → ℝ} :
    IsPicardOptimalUpperErrorBoundOn Ω α U ↔ IsPicardUpperErrorBoundOn Ω α U ∧
      ∃ T : X → X, IsContractionWithOn Ω α T ∧
        ∃ xStar ∈ fixedPointsOn Ω T, ∃ x₀ ∈ Ω, (Ω.Nontrivial → x₀ ≠ xStar) ∧
          ∀ n : ℕ, ‖T^[n + 1] x₀ - xStar‖ = U n * ‖x₀ - xStar‖ := Iff.rfl

/-- If an upper error bound sequence $(\mathcal{U}_n)$ tends to $0$, then every generated sequence
converges to $x^*$. -/
theorem IsUpperErrorBoundOn.tendsto_of_tendsto_zero {Ω : Set X} {α₁ α₂ : ℝ}
    {step : ℕ → (X → X) → (X → X) → X → X} {U : ℕ → ℝ}
    (hU : IsUpperErrorBoundOn Ω α₁ α₂ step U) (hU₀ : Tendsto U atTop (𝓝 0))
    {T₁ T₂ : X → X} (hT₁ : IsNonexpansiveWithOn Ω α₁ T₁) (hT₂ : IsNonexpansiveWithOn Ω α₂ T₂)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) {xStar : X} (hxStar : xStar ∈ commonFixedPointsOn Ω T₁ T₂) :
    Tendsto (iterSeq step T₁ T₂ x₀) atTop (𝓝 xStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, ← tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero (fun n ↦ norm_nonneg _)
    (fun n ↦ hU.2 T₁ T₂ hT₁ hT₂ x₀ hx₀ xStar hxStar n) ?_
  simpa using hU₀.mul_const ‖x₀ - xStar‖

/-- If $(\mathcal{L}_n)$ is a lower error bound sequence and $x_n \to x^*$ from $x_0 \neq x^*$,
then $\mathcal{L}_n \to 0$. -/
theorem IsLowerErrorBoundOn.tendsto_zero_of_tendsto {Ω : Set X} {α₁ α₂ : ℝ}
    {step : ℕ → (X → X) → (X → X) → X → X} {L : ℕ → ℝ}
    (hL : IsLowerErrorBoundOn Ω α₁ α₂ step L)
    {T₁ T₂ : X → X} (hT₁ : IsNonexpansiveWithOn Ω α₁ T₁) (hT₂ : IsNonexpansiveWithOn Ω α₂ T₂)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) {xStar : X} (hxStar : xStar ∈ commonFixedPointsOn Ω T₁ T₂)
    (hne : x₀ ≠ xStar) (htend : Tendsto (iterSeq step T₁ T₂ x₀) atTop (𝓝 xStar)) :
    Tendsto L atTop (𝓝 0) := by
  have hnorm_pos : 0 < ‖x₀ - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hshift : Tendsto (fun n ↦ ‖iterSeq step T₁ T₂ x₀ (n + 1) - xStar‖ / ‖x₀ - xStar‖)
      atTop (𝓝 0) := by
    have h0 := (tendsto_iff_norm_sub_tendsto_zero.mp htend).comp (tendsto_add_atTop_nat 1)
    simpa using h0.div_const ‖x₀ - xStar‖
  exact squeeze_zero hL.1
    (fun n ↦ (le_div_iff₀ hnorm_pos).mpr (hL.2 T₁ T₂ hT₁ hT₂ x₀ hx₀ xStar hxStar n)) hshift

end OptimalErrorBounds

end Papers.arxiv_2401_02093.FixedPoint.OptimalErrorBounds
