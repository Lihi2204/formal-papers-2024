module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Tommaso Lorenzi, and
   Fiona R. Macfarlane, "Spatial segregation across travelling fronts in individual-based and
   continuum models for the growth of heterogeneous cell populations", arXiv:2412.08535v3 (source
   dated 2025-04-03), https://arxiv.org/abs/2412.08535v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Segregated Support Partition, Travelling-Wave Formulations, and Pressure Kinks

Segregated support intervals, classical and distributional travelling-wave formulations, and
interface pressure-kink predicates and slope-jump relations under standard Lean axioms for the
multi-phenotype porous-medium model (`2 ≤ I`).

## Main declarations

- `segOpenInterval`, `segHalfOpenInterval`, `pairwise_disjoint_segOpenInterval`,
  `pairwise_disjoint_segHalfOpenInterval`, `iUnion_segHalfOpenInterval`.
- `IsSegregatedDensity`, `IsClassicalTWOnOpen`, `IsWeakTWSolution`, `HasPressureKinks`.
- `HasPressureKinks.neg_mul_derivWithin_Iio`, `HasPressureKinks.neg_mul_derivWithin_Ioi`,
  `HasPressureKinks.not_differentiableAt`, `HasPressureKinks.abs_derivWithin_Ioi_eq`,
  `HasPressureKinks.abs_derivWithin_Ioi_lt`.

## Source correspondence

Corresponds to `ArxivVersion.tex` (`arXiv:2412.08535v3`):
- Section 3: `\label{ass:SuppTW1}`, and Remark 4.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2412_08535

/-! ### Segregated partition intervals -/

/-- Open support interval of phenotype `i`: `(-∞, z 0)` for `i = 0`, `(z (i - 1), z i)`
for `0 < i.val`. -/
def segOpenInterval {I : ℕ} (z : Fin I → ℝ) (i : Fin I) : Set ℝ :=
  if h : 0 < i.val then Set.Ioo (z ⟨i.val - 1, by omega⟩) (z i) else Set.Iio (z i)

theorem segOpenInterval_def {I : ℕ} (z : Fin I → ℝ) (i : Fin I) :
    segOpenInterval z i =
      if h : 0 < i.val then Set.Ioo (z ⟨i.val - 1, by omega⟩) (z i) else Set.Iio (z i) := by rfl

@[simp] theorem segOpenInterval_zero {I : ℕ} (hI : 0 < I) (z : Fin I → ℝ) :
    segOpenInterval z ⟨0, hI⟩ = Set.Iio (z ⟨0, hI⟩) := by simp [segOpenInterval]

/-- For `0 < i.val`, `segOpenInterval z i` equals `(z (i - 1), z i)`. -/
theorem segOpenInterval_pos {I : ℕ} (z : Fin I → ℝ) {i : Fin I} (hi : 0 < i.val) :
    segOpenInterval z i = Set.Ioo (z ⟨i.val - 1, by omega⟩) (z i) := by simp [segOpenInterval, hi]

/-- Each segregated support interval `segOpenInterval z i` is open in `ℝ`. -/
theorem isOpen_segOpenInterval {I : ℕ} (z : Fin I → ℝ) (i : Fin I) :
    IsOpen (segOpenInterval z i) := by
  rw [segOpenInterval_def]; split_ifs <;> [exact isOpen_Ioo; exact isOpen_Iio]

/-- Closure of `segOpenInterval z i` when `z` is strictly increasing. -/
theorem closure_segOpenInterval {I : ℕ} {z : Fin I → ℝ} (hz : StrictMono z) (i : Fin I) :
    closure (segOpenInterval z i) =
      if h : 0 < i.val then Set.Icc (z ⟨i.val - 1, by omega⟩) (z i) else Set.Iic (z i) := by
  rw [segOpenInterval_def]; split_ifs with hi
  · exact closure_Ioo (ne_of_lt (hz (by change i.val - 1 < i.val; omega)))
  · exact closure_Iio (a := z i)

private lemma lt_of_mem_segOpenInterval {I : ℕ} {z : Fin I → ℝ} {i : Fin I} {ζ : ℝ}
    (hζ : ζ ∈ segOpenInterval z i) : ζ < z i := by
  rw [segOpenInterval_def] at hζ; split_ifs at hζ <;> [exact hζ.2; exact hζ]

private lemma le_of_mem_closure_segOpenInterval {I : ℕ} {z : Fin I → ℝ} (hz : StrictMono z)
    {i : Fin I} {ζ : ℝ} (hζ : ζ ∈ closure (segOpenInterval z i)) : ζ ≤ z i := by
  rw [closure_segOpenInterval hz] at hζ; split_ifs at hζ <;> [exact hζ.2; exact hζ]

/-- Points in `segOpenInterval z i` lie outside `closure (segOpenInterval z j)` for `i ≠ j`. -/
theorem not_mem_closure_segOpenInterval_of_mem_ne {I : ℕ} {z : Fin I → ℝ} (hz : StrictMono z)
    {i j : Fin I} (hij : i ≠ j) {ζ : ℝ} (hζ : ζ ∈ segOpenInterval z i) :
    ζ ∉ closure (segOpenInterval z j) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hj : 0 < j.val := by omega
    rw [closure_segOpenInterval hz, dite_eq_left hj]; intro hmem
    linarith [lt_of_mem_segOpenInterval hζ, hmem.1,
      hz.monotone (show i ≤ ⟨j.val - 1, by omega⟩ by change i.val ≤ j.val - 1; omega)]
  · rw [segOpenInterval_pos z (by omega)] at hζ; intro hmem
    linarith [hζ.1, le_of_mem_closure_segOpenInterval hz hmem,
      hz.monotone (show j ≤ ⟨i.val - 1, by omega⟩ by change j.val ≤ i.val - 1; omega)]

/-- The open segregated intervals are pairwise disjoint when `z` is strictly increasing. -/
theorem pairwise_disjoint_segOpenInterval {I : ℕ} {z : Fin I → ℝ} (hz : StrictMono z) :
    Pairwise (Function.onFun Disjoint (segOpenInterval z)) := fun _ _ hij ↦
  Set.disjoint_left.mpr fun _ hζi hζj ↦
    not_mem_closure_segOpenInterval_of_mem_ne hz hij hζi (subset_closure hζj)

/-- Half-open partition interval of phenotype `i`: `(-∞, z 0]` for `i = 0`, `(z (i - 1), z i]` for
`0 < i.val`. -/
def segHalfOpenInterval {I : ℕ} (z : Fin I → ℝ) (i : Fin I) : Set ℝ :=
  if h : 0 < i.val then Set.Ioc (z ⟨i.val - 1, by omega⟩) (z i) else Set.Iic (z i)

theorem segHalfOpenInterval_def {I : ℕ} (z : Fin I → ℝ) (i : Fin I) :
    segHalfOpenInterval z i =
      if h : 0 < i.val then Set.Ioc (z ⟨i.val - 1, by omega⟩) (z i) else Set.Iic (z i) := by rfl

@[simp] theorem segHalfOpenInterval_zero {I : ℕ} (hI : 0 < I) (z : Fin I → ℝ) :
    segHalfOpenInterval z ⟨0, hI⟩ = Set.Iic (z ⟨0, hI⟩) := by simp [segHalfOpenInterval]

/-- For `0 < i.val`, `segHalfOpenInterval z i` equals `(z (i - 1), z i]`. -/
theorem segHalfOpenInterval_pos {I : ℕ} (z : Fin I → ℝ) {i : Fin I} (hi : 0 < i.val) :
    segHalfOpenInterval z i = Set.Ioc (z ⟨i.val - 1, by omega⟩) (z i) := by
  simp [segHalfOpenInterval, hi]

private lemma le_of_mem_segHalfOpenInterval {I : ℕ} {z : Fin I → ℝ} {i : Fin I} {ζ : ℝ}
    (hζ : ζ ∈ segHalfOpenInterval z i) : ζ ≤ z i := by
  rw [segHalfOpenInterval_def] at hζ; split_ifs at hζ <;> [exact hζ.2; exact hζ]

/-- The half-open segregated intervals are pairwise disjoint when `z` is strictly increasing. -/
theorem pairwise_disjoint_segHalfOpenInterval {I : ℕ} {z : Fin I → ℝ} (hz : StrictMono z) :
    Pairwise (Function.onFun Disjoint (segHalfOpenInterval z)) := by
  intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro ζ hζi hζj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [segHalfOpenInterval_pos z (by omega)] at hζj
    linarith [le_of_mem_segHalfOpenInterval hζi, hζj.1,
      hz.monotone (show i ≤ ⟨j.val - 1, by omega⟩ by change i.val ≤ j.val - 1; omega)]
  · rw [segHalfOpenInterval_pos z (by omega)] at hζi
    linarith [le_of_mem_segHalfOpenInterval hζj, hζi.1,
      hz.monotone (show j ≤ ⟨i.val - 1, by omega⟩ by change j.val ≤ i.val - 1; omega)]

/-- The union of all half-open segregated intervals equals `(-∞, z (I - 1)]`. -/
theorem iUnion_segHalfOpenInterval {I : ℕ} (hI : 0 < I) {z : Fin I → ℝ} (hz : StrictMono z) :
    (⋃ i : Fin I, segHalfOpenInterval z i) = Set.Iic (z ⟨I - 1, by omega⟩) := by
  ext ζ; simp only [Set.mem_iUnion, Set.mem_Iic]; constructor
  · rintro ⟨i, hi⟩
    exact (le_of_mem_segHalfOpenInterval hi).trans (hz.monotone (by change i.val ≤ I - 1; omega))
  · intro hζ
    let S : Finset (Fin I) := Finset.univ.filter (fun i : Fin I ↦ ζ ≤ z i)
    have hS : S.Nonempty := ⟨⟨I - 1, by omega⟩, by simp [S, hζ]⟩
    let i₀ := S.min' hS
    have hi₀_le : ζ ≤ z i₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    refine ⟨i₀, ?_⟩; rw [segHalfOpenInterval_def]; split_ifs with hpos
    · refine ⟨?_, hi₀_le⟩; by_contra hnot; push Not at hnot
      have : i₀.val ≤ i₀.val - 1 := Finset.min'_le S ⟨i₀.val - 1, by omega⟩ (by simp [S, hnot])
      omega
    · exact hi₀_le

/-! ### Segregated densities, travelling-wave ODEs, and pressure kinks -/

/-- Spatial segregation and regularity conditions for a multi-phenotype density profile `n`. -/
@[expose] def IsSegregatedDensity {I : ℕ} (z : Fin I → ℝ) (n : Fin I → ℝ → ℝ) : Prop :=
  (∀ i : Fin I, ∀ ζ ∈ segOpenInterval z i, 0 < n i ζ) ∧
  (∀ i : Fin I, ∀ ζ ∉ closure (segOpenInterval z i), n i ζ = 0) ∧
  (∀ i j : Fin I, i ≠ j → ∀ ζ : ℝ, n i ζ = 0 ∨ n j ζ = 0) ∧
  (∀ i : Fin I, ContinuousOn (n i) (segOpenInterval z i) ∧
    StrictAntiOn (n i) (segOpenInterval z i))

@[simp, grind =]
theorem isSegregatedDensity_iff {I : ℕ} (z : Fin I → ℝ) (n : Fin I → ℝ → ℝ) :
    IsSegregatedDensity z n ↔
      (∀ i : Fin I, ∀ ζ ∈ segOpenInterval z i, 0 < n i ζ) ∧
      (∀ i : Fin I, ∀ ζ ∉ closure (segOpenInterval z i), n i ζ = 0) ∧
      (∀ i j : Fin I, i ≠ j → ∀ ζ : ℝ, n i ζ = 0 ∨ n j ζ = 0) ∧
      (∀ i : Fin I, ContinuousOn (n i) (segOpenInterval z i) ∧
        StrictAntiOn (n i) (segOpenInterval z i)) := by rfl

/-- On `segOpenInterval z i`, the total pressure `p = ∑ j, ω j * n j` reduces to `ω i * n i`. -/
theorem IsSegregatedDensity.pressure_eq_mul_on_segOpenInterval {I : ℕ} {z : Fin I → ℝ}
    {ω : Fin I → ℝ} {n : Fin I → ℝ → ℝ} {p : ℝ → ℝ}
    (hn : IsSegregatedDensity z n) (hz : StrictMono z)
    (hp_eq : ∀ ζ : ℝ, p ζ = ∑ j : Fin I, ω j * n j ζ)
    {i : Fin I} {ζ : ℝ} (hζ : ζ ∈ segOpenInterval z i) : p ζ = ω i * n i ζ := by
  rw [hp_eq ζ]
  refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hni ↦ (hni (Finset.mem_univ i)).elim)
  rw [hn.2.1 j ζ (not_mem_closure_segOpenInterval_of_mem_ne hz hji.symm hζ), mul_zero]

/-- Beyond the leading front edge `z (I - 1)`, every segregated density component vanishes. -/
theorem IsSegregatedDensity.eq_zero_of_gt_last {I : ℕ} (hI : 0 < I) {z : Fin I → ℝ}
    {n : Fin I → ℝ → ℝ} (hn : IsSegregatedDensity z n) (hz : StrictMono z)
    {ζ : ℝ} (hζ : z ⟨I - 1, by omega⟩ < ζ) (i : Fin I) : n i ζ = 0 :=
  hn.2.1 i ζ fun hmem ↦ by
    have h2 : z i ≤ z ⟨I - 1, by omega⟩ := hz.monotone (by change i.val ≤ I - 1; omega)
    linarith [le_of_mem_closure_segOpenInterval hz hmem]

/-- Classical pointwise satisfaction of the travelling-wave ODEs on each `segOpenInterval z i`. -/
@[expose] def IsClassicalTWOnOpen {I : ℕ} (hI : 2 ≤ I) (c : ℝ) (μ : Fin I → ℝ) (G₁ : ℝ → ℝ)
    (z : Fin I → ℝ) (n : Fin I → ℝ → ℝ) (p : ℝ → ℝ) : Prop :=
  (∀ ζ < z ⟨0, by omega⟩,
    DifferentiableAt ℝ (n ⟨0, by omega⟩) ζ ∧ DifferentiableAt ℝ p ζ ∧
    DifferentiableAt ℝ (fun y ↦ n ⟨0, by omega⟩ y * deriv p y) ζ ∧
    -c * deriv (n ⟨0, by omega⟩) ζ -
      μ ⟨0, by omega⟩ * deriv (fun y ↦ n ⟨0, by omega⟩ y * deriv p y) ζ =
      G₁ (p ζ) * n ⟨0, by omega⟩ ζ) ∧
  (∀ i : Fin I, 0 < i.val → ∀ ζ ∈ segOpenInterval z i,
    DifferentiableAt ℝ (n i) ζ ∧ DifferentiableAt ℝ p ζ ∧
    DifferentiableAt ℝ (fun y ↦ n i y * deriv p y) ζ ∧
    -c * deriv (n i) ζ - μ i * deriv (fun y ↦ n i y * deriv p y) ζ = 0)

@[simp, grind =]
theorem isClassicalTWOnOpen_iff {I : ℕ} (hI : 2 ≤ I) (c : ℝ) (μ : Fin I → ℝ) (G₁ : ℝ → ℝ)
    (z : Fin I → ℝ) (n : Fin I → ℝ → ℝ) (p : ℝ → ℝ) :
    IsClassicalTWOnOpen hI c μ G₁ z n p ↔
      (∀ ζ < z ⟨0, by omega⟩,
        DifferentiableAt ℝ (n ⟨0, by omega⟩) ζ ∧ DifferentiableAt ℝ p ζ ∧
        DifferentiableAt ℝ (fun y ↦ n ⟨0, by omega⟩ y * deriv p y) ζ ∧
        -c * deriv (n ⟨0, by omega⟩) ζ -
          μ ⟨0, by omega⟩ * deriv (fun y ↦ n ⟨0, by omega⟩ y * deriv p y) ζ =
          G₁ (p ζ) * n ⟨0, by omega⟩ ζ) ∧
      (∀ i : Fin I, 0 < i.val → ∀ ζ ∈ segOpenInterval z i,
        DifferentiableAt ℝ (n i) ζ ∧ DifferentiableAt ℝ p ζ ∧
        DifferentiableAt ℝ (fun y ↦ n i y * deriv p y) ζ ∧
        -c * deriv (n i) ζ - μ i * deriv (fun y ↦ n i y * deriv p y) ζ = 0) := by rfl

private lemma pressure_ode_lhs_eq {I : ℕ} {c : ℝ} {ω μ : Fin I → ℝ} {z : Fin I → ℝ}
    {n : Fin I → ℝ → ℝ} {p : ℝ → ℝ} (hz : StrictMono z) (hn : IsSegregatedDensity z n)
    (hp_eq : ∀ ζ : ℝ, p ζ = ∑ j : Fin I, ω j * n j ζ) {i : Fin I} {ζ : ℝ}
    (hζ : ζ ∈ segOpenInterval z i) (hdn : DifferentiableAt ℝ (n i) ζ)
    (hdnp : DifferentiableAt ℝ (fun y ↦ n i y * deriv p y) ζ) :
    -c * deriv p ζ - μ i * deriv (fun y ↦ p y * deriv p y) ζ =
      ω i * (-c * deriv (n i) ζ - μ i * deriv (fun y ↦ n i y * deriv p y) ζ) := by
  have hp_ev : p =ᶠ[𝓝 ζ] fun y ↦ ω i * n i y :=
    Filter.eventually_of_mem ((isOpen_segOpenInterval z i).mem_nhds hζ) fun y hy ↦
      hn.pressure_eq_mul_on_segOpenInterval hz hp_eq hy
  have hpp_ev : (fun y ↦ p y * deriv p y) =ᶠ[𝓝 ζ] fun y ↦ ω i * (n i y * deriv p y) :=
    hp_ev.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy, mul_assoc]
  rw [hp_ev.deriv_eq, deriv_const_mul _ hdn, hpp_ev.deriv_eq, deriv_const_mul _ hdnp]; ring

/-- Reduced pressure ODE on `(-∞, z 0)` derived from `IsClassicalTWOnOpen` and `p = ω 0 * n 0`. -/
theorem IsClassicalTWOnOpen.pressure_ode_zero {I : ℕ} {hI : 2 ≤ I} {c : ℝ} {ω μ : Fin I → ℝ}
    {G₁ : ℝ → ℝ} {z : Fin I → ℝ} {n : Fin I → ℝ → ℝ} {p : ℝ → ℝ}
    (hclass : IsClassicalTWOnOpen hI c μ G₁ z n p) (hz : StrictMono z)
    (hn : IsSegregatedDensity z n) (hp_eq : ∀ ζ : ℝ, p ζ = ∑ j : Fin I, ω j * n j ζ)
    {ζ : ℝ} (hζ : ζ < z ⟨0, by omega⟩) :
    -c * deriv p ζ - μ ⟨0, by omega⟩ * deriv (fun y ↦ p y * deriv p y) ζ = G₁ (p ζ) * p ζ := by
  have hmem : ζ ∈ segOpenInterval z ⟨0, by omega⟩ := by
    rw [segOpenInterval_zero (by omega : 0 < I)]; exact hζ
  rw [pressure_ode_lhs_eq hz hn hp_eq hmem (hclass.1 ζ hζ).1 (hclass.1 ζ hζ).2.2.1,
    (hclass.1 ζ hζ).2.2.2, hn.pressure_eq_mul_on_segOpenInterval hz hp_eq hmem]; ring

/-- Reduced homogeneous pressure ODE on `segOpenInterval z i` for `0 < i.val`. -/
theorem IsClassicalTWOnOpen.pressure_ode_pos {I : ℕ} {hI : 2 ≤ I} {c : ℝ} {ω μ : Fin I → ℝ}
    {G₁ : ℝ → ℝ} {z : Fin I → ℝ} {n : Fin I → ℝ → ℝ} {p : ℝ → ℝ}
    (hclass : IsClassicalTWOnOpen hI c μ G₁ z n p) (hz : StrictMono z)
    (hn : IsSegregatedDensity z n) (hp_eq : ∀ ζ : ℝ, p ζ = ∑ j : Fin I, ω j * n j ζ)
    {i : Fin I} (hi : 0 < i.val) {ζ : ℝ} (hζ : ζ ∈ segOpenInterval z i) :
    -c * deriv p ζ - μ i * deriv (fun y ↦ p y * deriv p y) ζ = 0 := by
  rw [pressure_ode_lhs_eq hz hn hp_eq hζ (hclass.2 i hi ζ hζ).1 (hclass.2 i hi ζ hζ).2.2.1,
    (hclass.2 i hi ζ hζ).2.2.2, mul_zero]

/-- Global distributional (weak) satisfaction of the travelling-wave ODE system on `ℝ`. -/
@[expose] def IsWeakTWSolution {I : ℕ} (hI : 2 ≤ I) (c : ℝ) (μ : Fin I → ℝ) (G₁ : ℝ → ℝ)
    (n : Fin I → ℝ → ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (Integrable (fun ζ ↦
        (c * n ⟨0, by omega⟩ ζ + μ ⟨0, by omega⟩ * n ⟨0, by omega⟩ ζ * deriv p ζ) *
          deriv φ ζ) volume ∧
     Integrable (fun ζ ↦ G₁ (p ζ) * n ⟨0, by omega⟩ ζ * φ ζ) volume ∧
     ∫ ζ, (c * n ⟨0, by omega⟩ ζ + μ ⟨0, by omega⟩ * n ⟨0, by omega⟩ ζ * deriv p ζ) *
         deriv φ ζ =
       ∫ ζ, G₁ (p ζ) * n ⟨0, by omega⟩ ζ * φ ζ) ∧
    (∀ i : Fin I, 0 < i.val →
      Integrable (fun ζ ↦ (c * n i ζ + μ i * n i ζ * deriv p ζ) * deriv φ ζ) volume ∧
      ∫ ζ, (c * n i ζ + μ i * n i ζ * deriv p ζ) * deriv φ ζ = 0)

@[simp, grind =]
theorem isWeakTWSolution_iff {I : ℕ} (hI : 2 ≤ I) (c : ℝ) (μ : Fin I → ℝ) (G₁ : ℝ → ℝ)
    (n : Fin I → ℝ → ℝ) (p : ℝ → ℝ) :
    IsWeakTWSolution hI c μ G₁ n p ↔
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        (Integrable (fun ζ ↦
            (c * n ⟨0, by omega⟩ ζ + μ ⟨0, by omega⟩ * n ⟨0, by omega⟩ ζ * deriv p ζ) *
              deriv φ ζ) volume ∧
         Integrable (fun ζ ↦ G₁ (p ζ) * n ⟨0, by omega⟩ ζ * φ ζ) volume ∧
         ∫ ζ, (c * n ⟨0, by omega⟩ ζ + μ ⟨0, by omega⟩ * n ⟨0, by omega⟩ ζ * deriv p ζ) *
             deriv φ ζ =
           ∫ ζ, G₁ (p ζ) * n ⟨0, by omega⟩ ζ * φ ζ) ∧
        (∀ i : Fin I, 0 < i.val →
          Integrable (fun ζ ↦ (c * n i ζ + μ i * n i ζ * deriv p ζ) * deriv φ ζ) volume ∧
          ∫ ζ, (c * n i ζ + μ i * n i ζ * deriv p ζ) * deriv φ ζ = 0) := by rfl

/-- Interface kink condition for `p` at every interior interface `z i` (`i.val + 1 < I`). -/
@[expose] def HasPressureKinks {I : ℕ} (c : ℝ) (μ z : Fin I → ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ (i : Fin I) (hi : i.val + 1 < I),
    let i' : Fin I := ⟨i.val + 1, hi⟩
    HasDerivWithinAt p (-c / μ i) (Set.Iic (z i)) (z i) ∧
    HasDerivWithinAt p (-c / μ i') (Set.Ici (z i)) (z i) ∧
    Tendsto (deriv p) (𝓝[<] (z i)) (𝓝 (-c / μ i)) ∧
    Tendsto (deriv p) (𝓝[>] (z i)) (𝓝 (-c / μ i'))

@[simp, grind =]
theorem hasPressureKinks_iff {I : ℕ} (c : ℝ) (μ z : Fin I → ℝ) (p : ℝ → ℝ) :
    HasPressureKinks c μ z p ↔
      ∀ (i : Fin I) (hi : i.val + 1 < I),
        let i' : Fin I := ⟨i.val + 1, hi⟩
        HasDerivWithinAt p (-c / μ i) (Set.Iic (z i)) (z i) ∧
        HasDerivWithinAt p (-c / μ i') (Set.Ici (z i)) (z i) ∧
        Tendsto (deriv p) (𝓝[<] (z i)) (𝓝 (-c / μ i)) ∧
        Tendsto (deriv p) (𝓝[>] (z i)) (𝓝 (-c / μ i')) := by rfl

/-- Left derivative `derivWithin p (Iio (z i)) (z i)` at an interior interface equals `-c / μ i`. -/
theorem HasPressureKinks.derivWithin_Iio {I : ℕ} {c : ℝ} {μ z : Fin I → ℝ} {p : ℝ → ℝ}
    (hk : HasPressureKinks c μ z p) {i : Fin I} (hi : i.val + 1 < I) :
    derivWithin p (Set.Iio (z i)) (z i) = -c / μ i :=
  ((hk i hi).1.mono Set.Iio_subset_Iic_self).derivWithin (uniqueDiffWithinAt_Iio (z i))

/-- Right derivative `derivWithin p (Ioi (z i)) (z i)` equals `-c / μ (i + 1)`. -/
theorem HasPressureKinks.derivWithin_Ioi {I : ℕ} {c : ℝ} {μ z : Fin I → ℝ} {p : ℝ → ℝ}
    (hk : HasPressureKinks c μ z p) {i : Fin I} (hi : i.val + 1 < I) :
    derivWithin p (Set.Ioi (z i)) (z i) = -c / μ ⟨i.val + 1, hi⟩ :=
  ((hk i hi).2.1.mono Set.Ioi_subset_Ici_self).derivWithin (uniqueDiffWithinAt_Ioi (z i))

/-- Left-hand kink flux relation `-μ i * p'(z_i⁻) = c` at an interior interface. -/
theorem HasPressureKinks.neg_mul_derivWithin_Iio {I : ℕ} {c : ℝ} {μ z : Fin I → ℝ} {p : ℝ → ℝ}
    (hk : HasPressureKinks c μ z p) {i : Fin I} (hi : i.val + 1 < I) (hμ : μ i ≠ 0) :
    -μ i * derivWithin p (Set.Iio (z i)) (z i) = c := by
  rw [hk.derivWithin_Iio hi]; field_simp [hμ]

/-- Right-hand kink flux relation `-μ (i + 1) * p'(z_i⁺) = c` at an interior interface. -/
theorem HasPressureKinks.neg_mul_derivWithin_Ioi {I : ℕ} {c : ℝ} {μ z : Fin I → ℝ} {p : ℝ → ℝ}
    (hk : HasPressureKinks c μ z p) {i : Fin I} (hi : i.val + 1 < I)
    (hμ : μ ⟨i.val + 1, hi⟩ ≠ 0) :
    -μ ⟨i.val + 1, hi⟩ * derivWithin p (Set.Ioi (z i)) (z i) = c := by
  rw [hk.derivWithin_Ioi hi]; field_simp [hμ]

/-- For `0 < c` and `0 < μ i < μ (i + 1)`, the left derivative at `z i` is strictly below the
right derivative. -/
theorem HasPressureKinks.derivWithin_Iio_lt_Ioi {I : ℕ} {c : ℝ} {μ z : Fin I → ℝ} {p : ℝ → ℝ}
    (hk : HasPressureKinks c μ z p) {i : Fin I} (hi : i.val + 1 < I)
    (hc : 0 < c) (hμi : 0 < μ i) (hμlt : μ i < μ ⟨i.val + 1, hi⟩) :
    derivWithin p (Set.Iio (z i)) (z i) < derivWithin p (Set.Ioi (z i)) (z i) := by
  rw [hk.derivWithin_Iio hi, hk.derivWithin_Ioi hi]
  linarith [div_lt_div_of_pos_left hc hμi hμlt, neg_div (μ i) c, neg_div (μ ⟨i.val + 1, hi⟩) c]

/-- For `0 < c` and `0 < μ i < μ (i + 1)`, `p` is not differentiable at the interface `z i`. -/
theorem HasPressureKinks.not_differentiableAt {I : ℕ} {c : ℝ} {μ z : Fin I → ℝ} {p : ℝ → ℝ}
    (hk : HasPressureKinks c μ z p) {i : Fin I} (hi : i.val + 1 < I)
    (hc : 0 < c) (hμi : 0 < μ i) (hμlt : μ i < μ ⟨i.val + 1, hi⟩) :
    ¬ DifferentiableAt ℝ p (z i) := fun hdiff ↦ by
  have hL := hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio (z i))
  have hR := hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (z i))
  linarith [hk.derivWithin_Iio_lt_Ioi hi hc hμi hμlt]

/-- Slope-magnitude ratio `|p'(z_i⁺)| = (μ i / μ (i + 1)) * |p'(z_i⁻)|` at an interior interface. -/
theorem HasPressureKinks.abs_derivWithin_Ioi_eq {I : ℕ} {c : ℝ} {μ z : Fin I → ℝ} {p : ℝ → ℝ}
    (hk : HasPressureKinks c μ z p) {i : Fin I} (hi : i.val + 1 < I)
    (hc : 0 < c) (hμi : 0 < μ i) (hμi' : 0 < μ ⟨i.val + 1, hi⟩) :
    |derivWithin p (Set.Ioi (z i)) (z i)| =
      (μ i / μ ⟨i.val + 1, hi⟩) * |derivWithin p (Set.Iio (z i)) (z i)| := by
  rw [hk.derivWithin_Ioi hi, hk.derivWithin_Iio hi, neg_div, neg_div, abs_neg, abs_neg,
    abs_of_pos (div_pos hc hμi'), abs_of_pos (div_pos hc hμi)]; field_simp [hμi.ne', hμi'.ne']

/-- When `0 < c` and `0 < μ i < μ (i + 1)`, `|p'(z_i⁺)| < |p'(z_i⁻)|` at `z i`. -/
theorem HasPressureKinks.abs_derivWithin_Ioi_lt {I : ℕ} {c : ℝ} {μ z : Fin I → ℝ} {p : ℝ → ℝ}
    (hk : HasPressureKinks c μ z p) {i : Fin I} (hi : i.val + 1 < I)
    (hc : 0 < c) (hμi : 0 < μ i) (hμlt : μ i < μ ⟨i.val + 1, hi⟩) :
    |derivWithin p (Set.Ioi (z i)) (z i)| < |derivWithin p (Set.Iio (z i)) (z i)| := by
  have hμi' : 0 < μ ⟨i.val + 1, hi⟩ := hμi.trans hμlt
  rw [hk.abs_derivWithin_Ioi_eq hi hc hμi hμi']
  have hpos : 0 < |derivWithin p (Set.Iio (z i)) (z i)| := by
    rw [hk.derivWithin_Iio hi, neg_div, abs_neg, abs_of_pos (div_pos hc hμi)]; exact div_pos hc hμi
  nlinarith [(div_lt_one hμi').mpr hμlt]


end Papers.arxiv_2412_08535
