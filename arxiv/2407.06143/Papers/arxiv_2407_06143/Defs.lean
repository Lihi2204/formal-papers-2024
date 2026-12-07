module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Göß, Robert Burlacu, Alexander
   Martin, "Parabolic Approximation & Relaxation for MINLP", arXiv:2407.06143 (v2),
   https://arxiv.org/abs/2407.06143. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Analysis.BoxIntegral.Box.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Parabolic Approximation and MIP Model

Foundational definitions for the one-sided parabolic approximation framework of Göß, Burlacu,
and Martin (`arXiv:2407.06143v2`), covering paraboloids and their partial derivatives, the
approximation conditions `(C1)` and `(C2)`, `ℓ¹`-Lipschitz continuity on boxes via `PiLp 1`,
discretization grids, neighbor sets, and both the literal and repaired mixed-integer linear
programs for computing paraboloid approximations.

## Main declarations

- `Papers.arxiv_2407_06143.Paraboloid`: separable quadratic polynomial on `Fin n → ℝ` with
  partial derivative `partialDeriv` and `HasDerivAt`/`deriv` verification along coordinates.
- `Papers.arxiv_2407_06143.maxParaboloid`, `IsEpsBelowApprox`, `IsOneSidedUnderestimator`,
  `IsParabolicApprox`: pointwise max of paraboloids and global approximation conditions `(C1)`
  and `(C2)`.
- `Papers.arxiv_2407_06143.l1LipschitzOn`: `LipschitzOnWith` wrt the `PiLp 1` norm.
- `Papers.arxiv_2407_06143.gridSet`, `gridFinset`, `gridHalfOpenSet`, `gridHalfOpenFinset`,
  `subBox`, `neighborSet`: discretization grids, sub-boxes `ℬ(d)`, and neighbor sets `𝒩(t)`.
- `Papers.arxiv_2407_06143.IsApproxMipFeasibleRaw`, `IsApproxMipFeasible`,
  `approxMipObjective`, `IsZeroObjApproxMipOptimal`: literal and repaired MIP formulations.

## Source correspondence

Corresponds to `arXiv:2407.06143v2`:

- `introduction.tex` (§1.2): `Paraboloid`, `l1Norm`.
- `approximation.tex` (§2, `(C1)`, `(C2)`): `l1LipschitzOn`, `maxParaboloid`,
  `IsEpsBelowApprox`, `IsOneSidedUnderestimator`, `IsParabolicApprox`.
- `approximation.tex` (§2.1, eqs. `(2)`–`(5k)`): `gridSet`, `gridFinset`, `gridHalfOpenSet`,
  `gridHalfOpenFinset`, `subBox`, `neighborSet`, `IsApproxMipFeasibleRaw`,
  `IsApproxMipFeasible`, `approxMipObjective`, `IsZeroObjApproxMipOptimal`.
-/

@[expose] public section

namespace Papers.arxiv_2407_06143

open MeasureTheory Set
open scoped NNReal ENNReal

/-! ### Paraboloids and Coordinate Derivatives -/

/-- A separable quadratic function (paraboloid) on `Fin n → ℝ`,
`p(x) = ∑ i, α i * (x i)^2 + ∑ i, β i * x i + γ`. -/
@[ext]
structure Paraboloid (n : ℕ) where
  /-- Quadratic coefficients `α_i`. -/
  quad : Fin n → ℝ
  /-- Linear coefficients `β_i`. -/
  lin : Fin n → ℝ
  /-- Constant term `γ`. -/
  const : ℝ

/-- Evaluate a paraboloid `p` at `x : Fin n → ℝ`. -/
def Paraboloid.eval {n : ℕ} (p : Paraboloid n) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, p.quad i * (x i) ^ 2 + ∑ i : Fin n, p.lin i * x i + p.const

instance instCoeFunParaboloid (n : ℕ) : CoeFun (Paraboloid n) fun _ ↦ (Fin n → ℝ) → ℝ where
  coe := Paraboloid.eval

lemma Paraboloid.eval_def {n : ℕ} (p : Paraboloid n) (x : Fin n → ℝ) :
    p.eval x = ∑ i : Fin n, p.quad i * (x i) ^ 2 + ∑ i : Fin n, p.lin i * x i + p.const := rfl

lemma Paraboloid.apply_eq {n : ℕ} (p : Paraboloid n) (x : Fin n → ℝ) :
    p x = ∑ i : Fin n, p.quad i * (x i) ^ 2 + ∑ i : Fin n, p.lin i * x i + p.const := rfl

/-- Constant paraboloid taking the value `c` everywhere. -/
def Paraboloid.constFn (n : ℕ) (c : ℝ) : Paraboloid n where
  quad := 0
  lin := 0
  const := c

@[simp]
lemma Paraboloid.constFn_apply (n : ℕ) (c : ℝ) (x : Fin n → ℝ) :
    Paraboloid.constFn n c x = c := by
  simp [Paraboloid.constFn, Paraboloid.apply_eq]

/-- Translation of a paraboloid's values by an additive scalar `c`. -/
def Paraboloid.shift {n : ℕ} (p : Paraboloid n) (c : ℝ) : Paraboloid n where
  quad := p.quad
  lin := p.lin
  const := p.const + c

@[simp]
lemma Paraboloid.shift_apply {n : ℕ} (p : Paraboloid n) (c : ℝ) (x : Fin n → ℝ) :
    p.shift c x = p x + c := by
  simp [Paraboloid.shift, Paraboloid.apply_eq]; ring

/-- The `i`-th partial derivative `2 * α_i * x_i + β_i` of a paraboloid `p` at `x`. -/
def Paraboloid.partialDeriv {n : ℕ} (p : Paraboloid n) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  2 * p.quad i * x i + p.lin i

lemma Paraboloid.partialDeriv_def {n : ℕ} (p : Paraboloid n) (i : Fin n) (x : Fin n → ℝ) :
    p.partialDeriv i x = 2 * p.quad i * x i + p.lin i := rfl

@[simp]
lemma Paraboloid.partialDeriv_constFn (n : ℕ) (c : ℝ) (i : Fin n) (x : Fin n → ℝ) :
    (Paraboloid.constFn n c).partialDeriv i x = 0 := by
  simp [Paraboloid.partialDeriv, Paraboloid.constFn]

@[simp]
lemma Paraboloid.partialDeriv_shift {n : ℕ} (p : Paraboloid n) (c : ℝ) (i : Fin n)
    (x : Fin n → ℝ) : (p.shift c).partialDeriv i x = p.partialDeriv i x := rfl

/-- Coordinate slice of a paraboloid has derivative `p.partialDeriv i x`. -/
theorem Paraboloid.hasDerivAt_update {n : ℕ} (p : Paraboloid n) (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t ↦ p (Function.update x i t)) (p.partialDeriv i x) (x i) := by
  have hsingle : ∀ j : Fin n,
      HasDerivAt (fun t ↦ p.quad j * (Function.update x i t j) ^ 2 +
          p.lin j * Function.update x i t j)
        (if j = i then 2 * p.quad i * x i + p.lin i else 0) (x i) := by
    intro j
    by_cases hij : j = i
    · subst hij
      simp only [Function.update_self, ↓reduceIte]
      have h1 : HasDerivAt (fun t : ℝ ↦ p.quad j * t ^ 2) (p.quad j * (2 * x j ^ 1)) (x j) :=
        (hasDerivAt_pow 2 (x j)).const_mul (p.quad j)
      have h2 : HasDerivAt (fun t : ℝ ↦ p.lin j * t) (p.lin j * 1) (x j) :=
        (hasDerivAt_id (x j)).const_mul (p.lin j)
      convert h1.add h2 using 1
      ring
    · simp only [hij, ↓reduceIte, Function.update_of_ne hij]
      exact hasDerivAt_const (x i) _
  have hsum : HasDerivAt
      (fun t ↦ ∑ j : Fin n,
        (p.quad j * (Function.update x i t j) ^ 2 + p.lin j * Function.update x i t j))
      (∑ j : Fin n, if j = i then 2 * p.quad i * x i + p.lin i else 0) (x i) :=
    HasDerivAt.fun_sum fun j _ ↦ hsingle j
  have hconst := hsum.add_const p.const
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hconst
  have hfun : (fun t ↦ p (Function.update x i t)) =
      (fun t ↦ ∑ j : Fin n,
        (p.quad j * (Function.update x i t j) ^ 2 + p.lin j * Function.update x i t j) +
        p.const) := by
    ext t
    simp [Paraboloid.apply_eq, Finset.sum_add_distrib]
  rw [hfun]
  exact hconst

@[simp]
theorem Paraboloid.deriv_update {n : ℕ} (p : Paraboloid n) (x : Fin n → ℝ) (i : Fin n) :
    deriv (fun t ↦ p (Function.update x i t)) (x i) = p.partialDeriv i x :=
  (p.hasDerivAt_update x i).deriv

private theorem continuous_finset_sum_fun {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s has ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert has]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem Paraboloid.continuous {n : ℕ} (p : Paraboloid n) : Continuous (p : (Fin n → ℝ) → ℝ) := by
  have hfun : (p : (Fin n → ℝ) → ℝ) =
      fun x ↦ (∑ i : Fin n, p.quad i * (x i) ^ 2 + ∑ i : Fin n, p.lin i * x i) + p.const := by
    ext x; simp [Paraboloid.apply_eq]
  rw [hfun]
  refine Continuous.add (Continuous.add ?_ ?_) continuous_const
  · exact continuous_finset_sum_fun Finset.univ _ fun i _ ↦
      continuous_const.mul ((continuous_apply i).pow 2)
  · exact continuous_finset_sum_fun Finset.univ _ fun i _ ↦
      continuous_const.mul (continuous_apply i)

/-- Difference of a paraboloid at two points expressed via midpoint partial derivatives. -/
theorem Paraboloid.sub_eq_sum_midpoint {n : ℕ} (p : Paraboloid n) (x y : Fin n → ℝ) :
    p x - p y = ∑ i : Fin n, (x i - y i) * p.partialDeriv i (fun j ↦ (x j + y j) / 2) := by
  simp only [Paraboloid.apply_eq, Paraboloid.partialDeriv]
  have hsub :
      (∑ i : Fin n, p.quad i * (x i) ^ 2 + ∑ i : Fin n, p.lin i * x i + p.const) -
        (∑ i : Fin n, p.quad i * (y i) ^ 2 + ∑ i : Fin n, p.lin i * y i + p.const) =
      ∑ i : Fin n, (p.quad i * ((x i) ^ 2 - (y i) ^ 2) + p.lin i * (x i - y i)) := by
    rw [add_sub_add_right_eq_sub, add_sub_add_comm, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ### Approximation Conditions `(C1)` and `(C2)` -/

/-- Pointwise maximum of a nonempty finite family of paraboloids. -/
def maxParaboloid {n K : ℕ} [NeZero K] (p : Fin K → Paraboloid n) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun l ↦ p l x

lemma maxParaboloid_def {n K : ℕ} [NeZero K] (p : Fin K → Paraboloid n) (x : Fin n → ℝ) :
    maxParaboloid p x = Finset.univ.sup' Finset.univ_nonempty fun l ↦ p l x := rfl

lemma le_maxParaboloid {n K : ℕ} [NeZero K] (p : Fin K → Paraboloid n) (l : Fin K)
    (x : Fin n → ℝ) : p l x ≤ maxParaboloid p x :=
  Finset.le_sup' (fun j ↦ p j x) (Finset.mem_univ l)

lemma maxParaboloid_le_iff {n K : ℕ} [NeZero K] {p : Fin K → Paraboloid n} {x : Fin n → ℝ}
    {r : ℝ} : maxParaboloid p x ≤ r ↔ ∀ l : Fin K, p l x ≤ r := by
  simp [maxParaboloid, Finset.sup'_le_iff]

lemma le_maxParaboloid_iff {n K : ℕ} [NeZero K] {p : Fin K → Paraboloid n} {x : Fin n → ℝ}
    {r : ℝ} : r ≤ maxParaboloid p x ↔ ∃ l : Fin K, r ≤ p l x := by
  simp [maxParaboloid, Finset.le_sup'_iff]

theorem exists_eq_maxParaboloid {n K : ℕ} [NeZero K] (p : Fin K → Paraboloid n)
    (x : Fin n → ℝ) : ∃ l : Fin K, p l x = maxParaboloid p x := by
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun l ↦ p l x
  exact ⟨l, hl.symm⟩

theorem continuous_maxParaboloid {n K : ℕ} [NeZero K] (p : Fin K → Paraboloid n) :
    Continuous (maxParaboloid p) := by
  classical
  have hfun : maxParaboloid p =
      Finset.univ.sup' Finset.univ_nonempty (fun l ↦ (fun x ↦ p l x)) := by
    ext x
    simp [maxParaboloid, Finset.sup'_apply]
  rw [hfun]
  exact Continuous.finset_sup' Finset.univ_nonempty fun l _ ↦ (p l).continuous

/-- Condition `(C1)`: `max_{l ∈ [K]} p^l(x) ≥ f(x) - ε` for all `x ∈ D`. -/
def IsEpsBelowApprox {n K : ℕ} [NeZero K] (p : Fin K → Paraboloid n)
    (f : (Fin n → ℝ) → ℝ) (D : Set (Fin n → ℝ)) (ε : ℝ) : Prop :=
  ∀ x ∈ D, f x - ε ≤ maxParaboloid p x

lemma isEpsBelowApprox_def {n K : ℕ} [NeZero K] (p : Fin K → Paraboloid n)
    (f : (Fin n → ℝ) → ℝ) (D : Set (Fin n → ℝ)) (ε : ℝ) :
    IsEpsBelowApprox p f D ε = ∀ x ∈ D, f x - ε ≤ maxParaboloid p x := rfl

@[simp]
lemma isEpsBelowApprox_iff {n K : ℕ} [NeZero K] {p : Fin K → Paraboloid n}
    {f : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)} {ε : ℝ} :
    IsEpsBelowApprox p f D ε ↔ ∀ x ∈ D, f x - ε ≤ maxParaboloid p x := Iff.rfl

theorem isEpsBelowApprox_iff_exists {n K : ℕ} [NeZero K] {p : Fin K → Paraboloid n}
    {f : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)} {ε : ℝ} :
    IsEpsBelowApprox p f D ε ↔ ∀ x ∈ D, ∃ l : Fin K, f x - ε ≤ p l x := by
  simp only [IsEpsBelowApprox, le_maxParaboloid_iff]

/-- Condition `(C2)`: `max_{l ∈ [K]} p^l(x) ≤ f(x)` for all `x ∈ D`. -/
def IsOneSidedUnderestimator {n K : ℕ} [NeZero K] (p : Fin K → Paraboloid n)
    (f : (Fin n → ℝ) → ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ D, maxParaboloid p x ≤ f x

lemma isOneSidedUnderestimator_def {n K : ℕ} [NeZero K] (p : Fin K → Paraboloid n)
    (f : (Fin n → ℝ) → ℝ) (D : Set (Fin n → ℝ)) :
    IsOneSidedUnderestimator p f D = ∀ x ∈ D, maxParaboloid p x ≤ f x := rfl

@[simp]
lemma isOneSidedUnderestimator_iff {n K : ℕ} [NeZero K] {p : Fin K → Paraboloid n}
    {f : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)} :
    IsOneSidedUnderestimator p f D ↔ ∀ x ∈ D, maxParaboloid p x ≤ f x := Iff.rfl

theorem isOneSidedUnderestimator_iff_forall {n K : ℕ} [NeZero K] {p : Fin K → Paraboloid n}
    {f : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)} :
    IsOneSidedUnderestimator p f D ↔ ∀ l : Fin K, ∀ x ∈ D, p l x ≤ f x := by
  simp only [IsOneSidedUnderestimator, maxParaboloid_le_iff]
  exact ⟨fun h l x hx ↦ h x hx l, fun h x hx l ↦ h l x hx⟩

/-- Combined global one-sided `ε`-approximation from below: `(C1)` and `(C2)`. -/
def IsParabolicApprox {n K : ℕ} [NeZero K] (p : Fin K → Paraboloid n)
    (f : (Fin n → ℝ) → ℝ) (D : Set (Fin n → ℝ)) (ε : ℝ) : Prop :=
  IsEpsBelowApprox p f D ε ∧ IsOneSidedUnderestimator p f D

@[simp]
lemma isParabolicApprox_iff {n K : ℕ} [NeZero K] {p : Fin K → Paraboloid n}
    {f : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)} {ε : ℝ} :
    IsParabolicApprox p f D ε ↔
      IsEpsBelowApprox p f D ε ∧ IsOneSidedUnderestimator p f D := Iff.rfl

/-! ### `ℓ¹`-Norm and Lipschitz Continuity on `Fin n → ℝ` via `PiLp 1` -/

/-- The `ℓ¹`-norm `∑ i, |x i|` on `Fin n → ℝ`. -/
def l1Norm {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i : Fin n, |x i|

lemma l1Norm_def {n : ℕ} (x : Fin n → ℝ) : l1Norm x = ∑ i : Fin n, |x i| := rfl

lemma l1Norm_eq_piLp_norm {n : ℕ} (x : Fin n → ℝ) :
    ‖WithLp.toLp 1 x‖ = l1Norm x := by
  rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one, Real.norm_eq_abs, l1Norm]

lemma l1Norm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)

/-- Lipschitz continuity on `D` with respect to the `ℓ¹`-norm via `PiLp 1`. -/
def l1LipschitzOn {n : ℕ} (L : ℝ≥0) (f : (Fin n → ℝ) → ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  LipschitzOnWith L (fun x : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ f x) (WithLp.ofLp ⁻¹' D)

lemma l1LipschitzOn_def {n : ℕ} (L : ℝ≥0) (f : (Fin n → ℝ) → ℝ) (D : Set (Fin n → ℝ)) :
    l1LipschitzOn L f D =
      LipschitzOnWith L (fun x : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ f x) (WithLp.ofLp ⁻¹' D) := rfl

theorem l1LipschitzOn_iff {n : ℕ} {L : ℝ≥0} {f : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)} :
    l1LipschitzOn L f D ↔ ∀ x ∈ D, ∀ y ∈ D, |f x - f y| ≤ (L : ℝ) * l1Norm (x - y) := by
  simp only [l1LipschitzOn, lipschitzOnWith_iff_dist_le_mul, Set.mem_preimage, Real.dist_eq,
    PiLp.dist_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal), ENNReal.toReal_one,
    Real.rpow_one, div_one, l1Norm, Pi.sub_apply]
  constructor
  · intro h x hx y hy
    simpa [PiLp.toLp_apply] using h (WithLp.toLp 1 x) hx (WithLp.toLp 1 y) hy
  · intro h x hx y hy
    exact h (WithLp.ofLp x) hx (WithLp.ofLp y) hy

theorem l1LipschitzOn.abs_sub_le {n : ℕ} {L : ℝ≥0} {f : (Fin n → ℝ) → ℝ}
    {D : Set (Fin n → ℝ)} (hf : l1LipschitzOn L f D) {x y : Fin n → ℝ}
    (hx : x ∈ D) (hy : y ∈ D) :
    |f x - f y| ≤ (L : ℝ) * l1Norm (x - y) :=
  l1LipschitzOn_iff.mp hf x hx y hy

theorem l1LipschitzOn.continuousOn {n : ℕ} {L : ℝ≥0} {f : (Fin n → ℝ) → ℝ}
    {D : Set (Fin n → ℝ)} (hf : l1LipschitzOn L f D) : ContinuousOn f D := by
  have hcont : ContinuousOn (fun x : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ f x) (WithLp.ofLp ⁻¹' D) :=
    LipschitzOnWith.continuousOn hf
  have hto : Continuous (@WithLp.toLp 1 (Fin n → ℝ)) :=
    PiLp.continuous_toLp 1 (fun _ : Fin n ↦ ℝ)
  exact hcont.comp (_root_.Continuous.continuousOn hto) fun x hx ↦ hx

theorem l1LipschitzOn.mono {n : ℕ} {L₁ L₂ : ℝ≥0} {f : (Fin n → ℝ) → ℝ}
    {D₁ D₂ : Set (Fin n → ℝ)} (hf : l1LipschitzOn L₁ f D₂) (hL : L₁ ≤ L₂) (hD : D₁ ⊆ D₂) :
    l1LipschitzOn L₂ f D₁ :=
  (LipschitzOnWith.mono hf (Set.preimage_mono hD)).weaken hL

theorem l1LipschitzOn.sub {n : ℕ} {L₁ L₂ : ℝ≥0} {f g : (Fin n → ℝ) → ℝ}
    {D : Set (Fin n → ℝ)} (hf : l1LipschitzOn L₁ f D) (hg : l1LipschitzOn L₂ g D) :
    l1LipschitzOn (L₁ + L₂) (fun x ↦ f x - g x) D := by
  rw [l1LipschitzOn_iff] at hf hg ⊢
  intro x hx y hy
  have htri : |(f x - g x) - (f y - g y)| ≤ |f x - f y| + |g x - g y| := by
    calc |(f x - g x) - (f y - g y)| = |(f x - f y) - (g x - g y)| := by ring_nf
      _ ≤ |f x - f y| + |g x - g y| := abs_sub _ _
  calc |(f x - g x) - (f y - g y)|
      ≤ |f x - f y| + |g x - g y| := htri
    _ ≤ (L₁ : ℝ) * l1Norm (x - y) + (L₂ : ℝ) * l1Norm (x - y) :=
        add_le_add (hf x hx y hy) (hg x hx y hy)
    _ = ((L₁ + L₂ : ℝ≥0) : ℝ) * l1Norm (x - y) := by push_cast; ring

theorem l1LipschitzOn.sub_const {n : ℕ} {L : ℝ≥0} {f : (Fin n → ℝ) → ℝ}
    {D : Set (Fin n → ℝ)} (hf : l1LipschitzOn L f D) (c : ℝ) :
    l1LipschitzOn L (fun x ↦ f x - c) D := by
  rw [l1LipschitzOn_iff] at hf ⊢
  intro x hx y hy
  simpa only [sub_sub_sub_cancel_right] using hf x hx y hy

/-! ### Box Vertices, Grids, Sub-Boxes, and Neighbor Sets -/

/-- Set of vertices of the box `[a', b']`: vectors with `i`-th coordinate in `{a' i, b' i}`. -/
def boxVertices {n : ℕ} (a' b' : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i ↦ {a' i, b' i}

@[simp]
lemma mem_boxVertices_iff {n : ℕ} {a' b' v : Fin n → ℝ} :
    v ∈ boxVertices a' b' ↔ ∀ i, v i = a' i ∨ v i = b' i := by
  simp [boxVertices]

lemma boxVertices_subset_Icc {n : ℕ} {a' b' : Fin n → ℝ} (hab : a' ≤ b') :
    boxVertices a' b' ⊆ Set.Icc a' b' := by
  intro v hv
  rw [mem_boxVertices_iff] at hv
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rcases hv i with h | h <;> [exact h ▸ le_rfl; exact h ▸ hab i]
  · rcases hv i with h | h <;> [exact h ▸ hab i; exact h ▸ le_rfl]

/-- Grid point `a + k * Δ` for integer step multi-index `k : Fin n → ℕ`. -/
def gridPoint {n : ℕ} (a Δ : Fin n → ℝ) (k : Fin n → ℕ) : Fin n → ℝ :=
  fun i ↦ a i + (k i : ℝ) * Δ i

@[simp]
lemma gridPoint_apply {n : ℕ} (a Δ : Fin n → ℝ) (k : Fin n → ℕ) (i : Fin n) :
    gridPoint a Δ k i = a i + (k i : ℝ) * Δ i := rfl

/-- Discretization grid `𝒢` (or `𝒢_ε`) of points `a_i + k_i * Δ_i` with `0 ≤ k_i ≤ m_i`. -/
def gridSet {n : ℕ} (a Δ : Fin n → ℝ) (m : Fin n → ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i ↦ {x : ℝ | ∃ k : ℕ, k ≤ m i ∧ x = a i + (k : ℝ) * Δ i}

@[simp]
lemma mem_gridSet_iff {n : ℕ} {a Δ : Fin n → ℝ} {m : Fin n → ℕ} {t : Fin n → ℝ} :
    t ∈ gridSet a Δ m ↔ ∀ i, ∃ k : ℕ, k ≤ m i ∧ t i = a i + (k : ℝ) * Δ i := by
  simp [gridSet]

lemma gridPoint_mem_gridSet {n : ℕ} (a Δ : Fin n → ℝ) (m : Fin n → ℕ)
    {k : Fin n → ℕ} (hk : ∀ i, k i ≤ m i) : gridPoint a Δ k ∈ gridSet a Δ m := by
  rw [mem_gridSet_iff]
  exact fun i ↦ ⟨k i, hk i, rfl⟩

lemma gridSet_subset_Icc {n : ℕ} {D : BoxIntegral.Box (Fin n)} {Δ : Fin n → ℝ}
    {m : Fin n → ℕ} (hΔ : ∀ i, 0 < Δ i) (hm : ∀ i, D.upper i - D.lower i = (m i : ℝ) * Δ i) :
    gridSet D.lower Δ m ⊆ BoxIntegral.Box.Icc D := by
  intro t ht
  rw [mem_gridSet_iff] at ht
  rw [BoxIntegral.Box.Icc_def]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨k, _, hk⟩ := ht i
    rw [hk]
    have : (0 : ℝ) ≤ (k : ℝ) * Δ i := mul_nonneg (Nat.cast_nonneg k) (le_of_lt (hΔ i))
    linarith
  · obtain ⟨k, hkm, hk⟩ := ht i
    rw [hk]
    have hk_le : (k : ℝ) ≤ (m i : ℝ) := Nat.cast_le.mpr hkm
    have hmul := mul_le_mul_of_nonneg_right hk_le (le_of_lt (hΔ i))
    linarith [hm i]

/-- Finite set representation of `gridSet a Δ m`. -/
noncomputable def gridFinset {n : ℕ} (a Δ : Fin n → ℝ) (m : Fin n → ℕ) : Finset (Fin n → ℝ) := by
  classical
  exact Finset.image (fun k : ∀ i, Fin (m i + 1) ↦ gridPoint a Δ fun i ↦ (k i : ℕ)) Finset.univ

@[simp]
lemma mem_gridFinset_iff {n : ℕ} {a Δ : Fin n → ℝ} {m : Fin n → ℕ} {t : Fin n → ℝ} :
    t ∈ gridFinset a Δ m ↔ t ∈ gridSet a Δ m := by
  classical
  simp only [gridFinset, Finset.mem_image, Finset.mem_univ, true_and, mem_gridSet_iff]
  constructor
  · rintro ⟨k, rfl⟩ i
    exact ⟨(k i : ℕ), Nat.lt_succ_iff.mp (k i).isLt, rfl⟩
  · intro ht
    choose k hkm hk using ht
    refine ⟨fun i ↦ ⟨k i, Nat.lt_succ_of_le (hkm i)⟩, ?_⟩
    ext i
    exact (hk i).symm

theorem card_gridFinset {n : ℕ} {a Δ : Fin n → ℝ} {m : Fin n → ℕ} (hΔ : ∀ i, Δ i ≠ 0) :
    (gridFinset a Δ m).card = ∏ i : Fin n, (m i + 1) := by
  classical
  rw [gridFinset, Finset.card_image_of_injective]
  · simp [Fintype.card_pi]
  · intro k₁ k₂ h
    ext i
    have hi := congr_fun h i
    simp only [gridPoint_apply, add_right_inj, mul_eq_mul_right_iff, Nat.cast_inj] at hi
    exact hi.resolve_right (hΔ i)

/-- Half-open intersection `gridSet D.lower Δ m ∩ [a, b)`, i.e. `0 ≤ k_i < m_i`. -/
def gridHalfOpenSet {n : ℕ} (D : BoxIntegral.Box (Fin n)) (Δ : Fin n → ℝ) (m : Fin n → ℕ) :
    Set (Fin n → ℝ) :=
  {t ∈ gridSet D.lower Δ m | ∀ i, t i ∈ Set.Ico (D.lower i) (D.upper i)}

@[simp]
lemma mem_gridHalfOpenSet_iff {n : ℕ} {D : BoxIntegral.Box (Fin n)} {Δ : Fin n → ℝ}
    {m : Fin n → ℕ} {t : Fin n → ℝ} :
    t ∈ gridHalfOpenSet D Δ m ↔
      t ∈ gridSet D.lower Δ m ∧ ∀ i, t i ∈ Set.Ico (D.lower i) (D.upper i) := Iff.rfl

theorem mem_gridHalfOpenSet_iff_exists_lt {n : ℕ} {D : BoxIntegral.Box (Fin n)} {Δ : Fin n → ℝ}
    {m : Fin n → ℕ} (hΔ : ∀ i, 0 < Δ i) (hm : ∀ i, D.upper i - D.lower i = (m i : ℝ) * Δ i)
    {t : Fin n → ℝ} :
    t ∈ gridHalfOpenSet D Δ m ↔ ∀ i, ∃ k : ℕ, k < m i ∧ t i = D.lower i + (k : ℝ) * Δ i := by
  rw [mem_gridHalfOpenSet_iff, mem_gridSet_iff]
  constructor
  · rintro ⟨ht, hIco⟩ i
    obtain ⟨k, hkm, hk⟩ := ht i
    refine ⟨k, lt_of_le_of_ne hkm ?_, hk⟩
    intro heq
    have hlt := (hIco i).2
    rw [hk, heq, ← hm i] at hlt
    linarith
  · intro ht
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨k, hkm, hk⟩ := ht i
      exact ⟨k, le_of_lt hkm, hk⟩
    · obtain ⟨k, hkm, hk⟩ := ht i
      rw [hk]
      refine ⟨?_, ?_⟩
      · have : (0 : ℝ) ≤ (k : ℝ) * Δ i := mul_nonneg (Nat.cast_nonneg k) (le_of_lt (hΔ i))
        linarith
      · have hlt : (k : ℝ) < (m i : ℝ) := Nat.cast_lt.mpr hkm
        have hmul := mul_lt_mul_of_pos_right hlt (hΔ i)
        linarith [hm i]

/-- Finite set representation of `gridHalfOpenSet D Δ m`. -/
noncomputable def gridHalfOpenFinset {n : ℕ} (D : BoxIntegral.Box (Fin n)) (Δ : Fin n → ℝ)
    (m : Fin n → ℕ) : Finset (Fin n → ℝ) := by
  classical
  exact Finset.image (fun k : ∀ i, Fin (m i) ↦ gridPoint D.lower Δ fun i ↦ (k i : ℕ)) Finset.univ

theorem mem_gridHalfOpenFinset_iff {n : ℕ} {D : BoxIntegral.Box (Fin n)} {Δ : Fin n → ℝ}
    {m : Fin n → ℕ} (hΔ : ∀ i, 0 < Δ i) (hm : ∀ i, D.upper i - D.lower i = (m i : ℝ) * Δ i)
    {t : Fin n → ℝ} :
    t ∈ gridHalfOpenFinset D Δ m ↔ t ∈ gridHalfOpenSet D Δ m := by
  classical
  rw [mem_gridHalfOpenSet_iff_exists_lt hΔ hm]
  simp only [gridHalfOpenFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩ i
    exact ⟨(k i : ℕ), (k i).isLt, rfl⟩
  · intro ht
    choose k hkm hk using ht
    refine ⟨fun i ↦ ⟨k i, hkm i⟩, ?_⟩
    ext i
    exact (hk i).symm

/-- Sub-box `ℬ(d) = [d, d + Δ]` generated by a lower corner `d` and widths `Δ`. -/
def subBox {n : ℕ} (d Δ : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.Icc d (d + Δ)

@[simp]
lemma mem_subBox_iff {n : ℕ} {d Δ x : Fin n → ℝ} :
    x ∈ subBox d Δ ↔ ∀ i, d i ≤ x i ∧ x i ≤ d i + Δ i := by
  simp only [subBox, Set.mem_Icc, Pi.le_def, Pi.add_apply]
  exact forall_and.symm

lemma subBox_subset_Icc {n : ℕ} {D : BoxIntegral.Box (Fin n)} {Δ : Fin n → ℝ}
    {m : Fin n → ℕ} (hΔ : ∀ i, 0 < Δ i) (hm : ∀ i, D.upper i - D.lower i = (m i : ℝ) * Δ i)
    {d : Fin n → ℝ} (hd : d ∈ gridHalfOpenSet D Δ m) :
    subBox d Δ ⊆ BoxIntegral.Box.Icc D := by
  rw [mem_gridHalfOpenSet_iff_exists_lt hΔ hm] at hd
  intro x hx
  rw [mem_subBox_iff] at hx
  rw [BoxIntegral.Box.Icc_def]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨k, _, hkd⟩ := hd i
    have : (0 : ℝ) ≤ (k : ℝ) * Δ i := mul_nonneg (Nat.cast_nonneg k) (le_of_lt (hΔ i))
    linarith [(hx i).1]
  · obtain ⟨k, hkm, hkd⟩ := hd i
    have hk1 : (k + 1 : ℕ) ≤ m i := hkm
    have hmul : ((k : ℝ) + 1) * Δ i ≤ (m i : ℝ) * Δ i := by
      have : ((k : ℝ) + 1) ≤ (m i : ℝ) := by exact_mod_cast hk1
      exact mul_le_mul_of_nonneg_right this (le_of_lt (hΔ i))
    have : d i + Δ i ≤ D.upper i := by linarith [hm i]
    linarith [(hx i).2]

/-- Every point `x ∈ [a, b]` lies in some sub-box `[t, t + Δ]` with `t ∈ 𝒢 ∩ [a, b)`. -/
theorem exists_gridHalfOpen_subBox {n : ℕ} {D : BoxIntegral.Box (Fin n)} {Δ : Fin n → ℝ}
    {m : Fin n → ℕ} (hΔ : ∀ i, 0 < Δ i) (hm : ∀ i, D.upper i - D.lower i = (m i : ℝ) * Δ i)
    {x : Fin n → ℝ} (hx : x ∈ BoxIntegral.Box.Icc D) :
    ∃ t ∈ gridHalfOpenSet D Δ m, x ∈ subBox t Δ := by
  rw [BoxIntegral.Box.Icc_def] at hx
  have hm_pos : ∀ i, 0 < m i := by
    intro i
    by_contra h0
    have hm0 : m i = 0 := Nat.eq_zero_of_not_pos h0
    have hlt := D.lower_lt_upper i
    have heq := hm i
    rw [hm0, Nat.cast_zero, zero_mul] at heq
    linarith
  have hcoord : ∀ i, ∃ k : ℕ, k < m i ∧
      D.lower i + (k : ℝ) * Δ i ≤ x i ∧ x i ≤ D.lower i + (k : ℝ) * Δ i + Δ i := by
    intro i
    let q : ℝ := (x i - D.lower i) / Δ i
    have hq_nonneg : 0 ≤ q := div_nonneg (sub_nonneg.mpr (hx.1 i)) (le_of_lt (hΔ i))
    have hq_le : q ≤ (m i : ℝ) := by
      rw [div_le_iff₀ (hΔ i), ← hm i]
      exact sub_le_sub_right (hx.2 i) (D.lower i)
    by_cases htop : x i = D.upper i
    · refine ⟨m i - 1, Nat.sub_lt (hm_pos i) Nat.one_pos, ?_, ?_⟩
      · have h1 : ((m i - 1 : ℕ) : ℝ) = (m i : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.succ_le_of_lt (hm_pos i)), Nat.cast_one]
        rw [h1, htop]
        have : (m i : ℝ) * Δ i = D.upper i - D.lower i := (hm i).symm
        linarith [hΔ i]
      · have h1 : ((m i - 1 : ℕ) : ℝ) = (m i : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.succ_le_of_lt (hm_pos i)), Nat.cast_one]
        rw [h1, htop]
        linarith [hm i]
    · have hq_lt : q < (m i : ℝ) := by
        rw [div_lt_iff₀ (hΔ i), ← hm i]
        exact sub_lt_sub_right (lt_of_le_of_ne (hx.2 i) htop) (D.lower i)
      let k := Nat.floor q
      have hk_le : (k : ℝ) ≤ q := Nat.floor_le hq_nonneg
      have hq_lt_succ : q < (k : ℝ) + 1 := Nat.lt_floor_add_one q
      have hk_lt_m : k < m i := by
        have : (k : ℝ) < (m i : ℝ) := lt_of_le_of_lt hk_le hq_lt
        exact_mod_cast this
      refine ⟨k, hk_lt_m, ?_, ?_⟩
      · have hmul := (le_div_iff₀ (hΔ i)).mp hk_le
        linarith
      · have hmul := (div_lt_iff₀ (hΔ i)).mp hq_lt_succ
        linarith
  choose k hk_lt hk_lo hk_hi using hcoord
  refine ⟨gridPoint D.lower Δ k, ?_, ?_⟩
  · rw [mem_gridHalfOpenSet_iff_exists_lt hΔ hm]
    exact fun i ↦ ⟨k i, hk_lt i, rfl⟩
  · rw [mem_subBox_iff]
    exact fun i ↦ ⟨hk_lo i, hk_hi i⟩

lemma boxVertices_subBox_subset_gridSet {n : ℕ} {D : BoxIntegral.Box (Fin n)} {Δ : Fin n → ℝ}
    {m : Fin n → ℕ} (hΔ : ∀ i, 0 < Δ i) (hm : ∀ i, D.upper i - D.lower i = (m i : ℝ) * Δ i)
    {t : Fin n → ℝ} (ht : t ∈ gridHalfOpenSet D Δ m) :
    boxVertices t (t + Δ) ⊆ gridSet D.lower Δ m := by
  rw [mem_gridHalfOpenSet_iff_exists_lt hΔ hm] at ht
  intro v hv
  rw [mem_boxVertices_iff] at hv
  rw [mem_gridSet_iff]
  intro i
  obtain ⟨k, hkm, hkt⟩ := ht i
  rcases hv i with hvi | hvi
  · exact ⟨k, le_of_lt hkm, by rw [hvi, hkt]⟩
  · refine ⟨k + 1, hkm, ?_⟩
    rw [hvi, Pi.add_apply, hkt, Nat.cast_add, Nat.cast_one]
    ring

/-- Neighbor set `𝒩(t)` of grid points in `gridSet a Δt mt` differing in each coordinate
by `± Δt_i`. -/
def neighborSet {n : ℕ} (a Δt : Fin n → ℝ) (mt : Fin n → ℕ) (t : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {t' ∈ gridSet a Δt mt | ∃ u : Fin n → ℝ,
    (∀ i, u i = -1 ∨ u i = 1) ∧ t' = fun i ↦ t i + u i * Δt i}

@[simp]
lemma mem_neighborSet_iff {n : ℕ} {a Δt : Fin n → ℝ} {mt : Fin n → ℕ}
    {t t' : Fin n → ℝ} :
    t' ∈ neighborSet a Δt mt t ↔
      t' ∈ gridSet a Δt mt ∧ ∃ u : Fin n → ℝ,
        (∀ i, u i = -1 ∨ u i = 1) ∧ t' = fun i ↦ t i + u i * Δt i := Iff.rfl

/-! ### MIP Formulation `(5a)`–`(5k)` (Literal and Repaired) -/

/-- Literal MIP feasibility for `(5b)`–`(5k)` as written in `approximation.tex`
(with `t' ∈ 𝒩(t)` in `(5d)` and `d ∈ 𝒢` in `(5f)`/`(5k)`). -/
def IsApproxMipFeasibleRaw {n K : ℕ}
    (D : BoxIntegral.Box (Fin n)) (f : (Fin n → ℝ) → ℝ)
    (L ε δ ν C : ℝ) (Δt Δd : Fin n → ℝ) (mt md : Fin n → ℕ)
    (M₁ M₂ : ℝ) (p : Fin K → Paraboloid n)
    (s v : Fin K → (Fin n → ℝ) → ℝ) : Prop :=
  (∀ l : Fin K, ∀ t ∈ gridSet D.lower Δt mt,
      f t - δ - M₁ * (1 - s l t) ≤ p l t) ∧
  (∀ t ∈ gridSet D.lower Δt mt, 1 ≤ ∑ l : Fin K, s l t) ∧
  (∀ l : Fin K, ∀ i : Fin n, ∀ t ∈ gridSet D.lower Δt mt,
      ∀ t' ∈ neighborSet D.lower Δt mt t,
        |(p l).partialDeriv i t'| ≤ 2 * L + M₂ * (1 - s l t)) ∧
  (∀ l : Fin K, ∀ d ∈ gridSet D.lower Δd md,
      p l d ≤ f d - ν * ε) ∧
  (∀ l : Fin K, ∀ d ∈ gridSet D.lower Δd md,
      (∫ x in subBox d Δd, p l x - (f x - ν * ε)) ≤ v l d) ∧
  (∀ l : Fin K, ∀ i : Fin n, |(p l).partialDeriv i D.lower| ≤ C) ∧
  (∀ l : Fin K, ∀ i : Fin n, |(p l).partialDeriv i D.upper| ≤ C) ∧
  (∀ l : Fin K, ∀ t ∈ gridSet D.lower Δt mt, Optimization.IsBinary (s l t)) ∧
  (∀ l : Fin K, ∀ d ∈ gridSet D.lower Δd md, 0 ≤ v l d)

/-- Repaired MIP feasibility for `(5b)`–`(5k)`: constraint `(5d)` ranges over
`t' ∈ insert t (neighborSet D.lower Δt mt t)` to cover boundary grid points, and `(5f)`/`(5k)`
range over `d ∈ gridHalfOpenSet D Δd md` so every `ℬ(d)` stays inside `D`. -/
def IsApproxMipFeasible {n K : ℕ}
    (D : BoxIntegral.Box (Fin n)) (f : (Fin n → ℝ) → ℝ)
    (L ε δ ν C : ℝ) (Δt Δd : Fin n → ℝ) (mt md : Fin n → ℕ)
    (M₁ M₂ : ℝ) (p : Fin K → Paraboloid n)
    (s v : Fin K → (Fin n → ℝ) → ℝ) : Prop :=
  (∀ l : Fin K, ∀ t ∈ gridSet D.lower Δt mt,
      f t - δ - M₁ * (1 - s l t) ≤ p l t) ∧
  (∀ t ∈ gridSet D.lower Δt mt, 1 ≤ ∑ l : Fin K, s l t) ∧
  (∀ l : Fin K, ∀ i : Fin n, ∀ t ∈ gridSet D.lower Δt mt,
      ∀ t' ∈ insert t (neighborSet D.lower Δt mt t),
        |(p l).partialDeriv i t'| ≤ 2 * L + M₂ * (1 - s l t)) ∧
  (∀ l : Fin K, ∀ d ∈ gridSet D.lower Δd md,
      p l d ≤ f d - ν * ε) ∧
  (∀ l : Fin K, ∀ d ∈ gridHalfOpenSet D Δd md,
      (∫ x in subBox d Δd, p l x - (f x - ν * ε)) ≤ v l d) ∧
  (∀ l : Fin K, ∀ i : Fin n, |(p l).partialDeriv i D.lower| ≤ C) ∧
  (∀ l : Fin K, ∀ i : Fin n, |(p l).partialDeriv i D.upper| ≤ C) ∧
  (∀ l : Fin K, ∀ t ∈ gridSet D.lower Δt mt, Optimization.IsBinary (s l t)) ∧
  (∀ l : Fin K, ∀ d ∈ gridHalfOpenSet D Δd md, 0 ≤ v l d)

/-- Objective `(5a)` of the approximation MIP: `∑ l, ∑ d ∈ 𝒢 ∩ [a, b), v l d`. -/
noncomputable def approxMipObjective {n K : ℕ}
    (D : BoxIntegral.Box (Fin n)) (Δd : Fin n → ℝ) (md : Fin n → ℕ)
    (v : Fin K → (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ l : Fin K, ∑ d ∈ gridHalfOpenFinset D Δd md, v l d

theorem approxMipObjective_nonneg {n K : ℕ}
    {D : BoxIntegral.Box (Fin n)} {Δd : Fin n → ℝ} {md : Fin n → ℕ}
    (hΔd : ∀ i, 0 < Δd i) (hmd : ∀ i, D.upper i - D.lower i = (md i : ℝ) * Δd i)
    {v : Fin K → (Fin n → ℝ) → ℝ}
    (hv : ∀ l : Fin K, ∀ d ∈ gridHalfOpenSet D Δd md, 0 ≤ v l d) :
    0 ≤ approxMipObjective D Δd md v := by
  refine Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun d hd ↦ hv l d ?_
  rwa [← mem_gridHalfOpenFinset_iff hΔd hmd]

theorem eq_zero_of_approxMipObjective_eq_zero {n K : ℕ}
    {D : BoxIntegral.Box (Fin n)} {Δd : Fin n → ℝ} {md : Fin n → ℕ}
    (hΔd : ∀ i, 0 < Δd i) (hmd : ∀ i, D.upper i - D.lower i = (md i : ℝ) * Δd i)
    {v : Fin K → (Fin n → ℝ) → ℝ}
    (hv : ∀ l : Fin K, ∀ d ∈ gridHalfOpenSet D Δd md, 0 ≤ v l d)
    (hobj : approxMipObjective D Δd md v = 0)
    (l : Fin K) {d : Fin n → ℝ} (hd : d ∈ gridHalfOpenSet D Δd md) :
    v l d = 0 := by
  have h1 : ∑ d ∈ gridHalfOpenFinset D Δd md, v l d = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Finset.sum_nonneg fun d' hd' ↦
      hv j d' ((mem_gridHalfOpenFinset_iff hΔd hmd).mp hd')) |>.mp hobj l (Finset.mem_univ l)
  exact Finset.sum_eq_zero_iff_of_nonneg (fun d' hd' ↦
    hv l d' ((mem_gridHalfOpenFinset_iff hΔd hmd).mp hd')) |>.mp h1 d
    ((mem_gridHalfOpenFinset_iff hΔd hmd).mpr hd)

/-- Zero-objective optimal solution predicate for the repaired MIP. -/
def IsZeroObjApproxMipOptimal {n K : ℕ}
    (D : BoxIntegral.Box (Fin n)) (f : (Fin n → ℝ) → ℝ)
    (L ε δ ν C : ℝ) (Δt Δd : Fin n → ℝ) (mt md : Fin n → ℕ)
    (M₁ M₂ : ℝ) (p : Fin K → Paraboloid n)
    (s v : Fin K → (Fin n → ℝ) → ℝ) : Prop :=
  IsApproxMipFeasible (n := n) (K := K) D f L ε δ ν C Δt Δd mt md M₁ M₂ p s v ∧
    approxMipObjective D Δd md v = 0 ∧
    ∀ p' s' v',
      IsApproxMipFeasible (n := n) (K := K) D f L ε δ ν C Δt Δd mt md M₁ M₂ p' s' v' →
        approxMipObjective D Δd md v ≤ approxMipObjective D Δd md v'

end Papers.arxiv_2407_06143
