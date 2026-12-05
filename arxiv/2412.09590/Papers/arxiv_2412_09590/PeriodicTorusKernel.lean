module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590, https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Periodic Torus Calculus and Space-Time Regularity

This module develops the spatial domain $\mathbb{T}^d = (\mathbb{R} / 2\pi\mathbb{Z})^d$, its
centered fundamental-domain representative in $(-\pi, \pi]^d$, the spatial variance identity,
periodic $C^1$/$C^2$/$C^\infty$ differential calculus, divergence and integration-by-parts
identities, and space-time $C^1([0, T] \times \mathbb{T}^d)$ test functions and chain rules under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.09590».PeriodicTorus`: the periodic torus $(\mathbb{R} / 2\pi\mathbb{Z})^d$.
- `Papers.«arxiv-2412.09590».torusMean`, `Papers.«arxiv-2412.09590».torusCenteredRep`: spatial
  average and centered fundamental-domain representative in $(-\pi, \pi]^d$.
- `Papers.«arxiv-2412.09590».IsC1Torus`, `Papers.«arxiv-2412.09590».torusPartDeriv`,
  `Papers.«arxiv-2412.09590».torusGrad`, `Papers.«arxiv-2412.09590».torusJacobian`,
  `Papers.«arxiv-2412.09590».torusDiv`, `Papers.«arxiv-2412.09590».torusC1Norm`: periodic $C^1$
  calculus, divergence theorem, product/chain rules, and mean-value Lipschitz estimate.
- `Papers.«arxiv-2412.09590».IsC1SpaceTime`, `Papers.«arxiv-2412.09590».spaceTimeDt`: space-time
  $C^1([0, T] \times \mathbb{T}^d)$ test functions, time differentiation, fundamental theorem of
  calculus, and uniform $C^1$/Lipschitz bounds.

## Source correspondence

- `arXiv:2412.09590` (`main.tex`), Section 2
  (`\label{dissipative weak solution}`, `\label{DD1}`) and Section 4 (`\eqref{RE1}`–`\eqref{RE3}`).
-/

public section

namespace Papers.arxiv_2412_09590

open Filter MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

/-! ### 1. The periodic torus $\mathbb{T}^d = (\mathbb{R} / 2\pi\mathbb{Z})^d$ -/

/-- Positivity of the spatial period $2\pi$ for `AddCircle (2 * Real.pi)`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The $d$-dimensional $2\pi$-periodic torus $(\mathbb{R} / 2\pi\mathbb{Z})^d$. -/
abbrev PeriodicTorus (d : ℕ) : Type := Fin d → AddCircle (2 * Real.pi)

/-- Canonical quotient map $\mathbb{R}^d \to \mathbb{T}^d$ from Euclidean space. -/
noncomputable def torusQuot {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : PeriodicTorus d :=
  fun i ↦ (x i : AddCircle (2 * Real.pi))
lemma torusQuot_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    torusQuot x = fun i ↦ (x i : AddCircle (2 * Real.pi)) := by rfl
@[simp] lemma torusQuot_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    torusQuot x i = (x i : AddCircle (2 * Real.pi)) := by rfl
@[simp] lemma torusQuot_zero {d : ℕ} : torusQuot (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i; simp
@[simp] lemma torusQuot_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    torusQuot (x + y) = torusQuot x + torusQuot y := by ext i; simp
@[simp] lemma torusQuot_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    torusQuot (-x) = -torusQuot x := by ext i; simp
@[simp] lemma torusQuot_sub {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    torusQuot (x - y) = torusQuot x - torusQuot y := by ext i; simp
/-- Continuity of the canonical quotient map $\mathbb{R}^d \to \mathbb{T}^d$. -/
theorem continuous_torusQuot {d : ℕ} : Continuous (@torusQuot d) :=
  continuous_pi fun i ↦ continuous_quotient_mk'.comp (EuclideanSpace.proj i).continuous

/-- The $(2\pi\mathbb{Z})^d$ lattice vector $2\pi n \in \mathbb{R}^d$ for $n \in \mathbb{Z}^d$. -/
noncomputable def latticePoint {d : ℕ} (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (n i : ℝ))
lemma latticePoint_def {d : ℕ} (n : Fin d → ℤ) :
    latticePoint n = WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (n i : ℝ)) := by rfl
@[simp] lemma latticePoint_apply {d : ℕ} (n : Fin d → ℤ) (i : Fin d) :
    latticePoint n i = 2 * Real.pi * (n i : ℝ) := by rfl
@[simp] lemma latticePoint_zero {d : ℕ} : latticePoint (0 : Fin d → ℤ) = 0 := by ext i; simp
lemma latticePoint_add {d : ℕ} (m n : Fin d → ℤ) :
    latticePoint (m + n) = latticePoint m + latticePoint n := by ext i; simp [mul_add]
lemma latticePoint_neg {d : ℕ} (n : Fin d → ℤ) :
    latticePoint (-n) = -latticePoint n := by ext i; simp
lemma latticePoint_sub {d : ℕ} (m n : Fin d → ℤ) :
    latticePoint (m - n) = latticePoint m - latticePoint n := by ext i; simp [mul_sub]
@[simp] lemma torusQuot_latticePoint {d : ℕ} (n : Fin d → ℤ) : torusQuot (latticePoint n) = 0 := by
  ext i; change ((2 * Real.pi * (n i : ℝ) : ℝ) : AddCircle (2 * Real.pi)) = 0
  have h : 2 * Real.pi * (n i : ℝ) = n i • (2 * Real.pi) := by simp [zsmul_eq_mul, mul_comm]
  rw [h, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]
lemma torusQuot_add_latticePoint {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    torusQuot (x + latticePoint n) = torusQuot x := by
  rw [torusQuot_add, torusQuot_latticePoint, add_zero]

/-- Centered fundamental-domain representative of $z \in \mathbb{T}^d$ in $(-\pi, \pi]^d$. -/
noncomputable def torusCenteredRep {d : ℕ} (z : PeriodicTorus d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (z i) : ℝ))
lemma torusCenteredRep_def {d : ℕ} (z : PeriodicTorus d) :
    torusCenteredRep z =
      WithLp.toLp 2 (fun i ↦ (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (z i) : ℝ)) := by rfl
@[simp] lemma torusCenteredRep_apply {d : ℕ} (z : PeriodicTorus d) (i : Fin d) :
    torusCenteredRep z i = (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (z i) : ℝ) := by rfl
/-- The quotient of the centered representative recovers the torus point. -/
@[simp] theorem torusQuot_torusCenteredRep {d : ℕ} (z : PeriodicTorus d) :
    torusQuot (torusCenteredRep z) = z := by
  ext i; exact (AddCircle.equivIoc (2 * Real.pi) (-Real.pi)).symm_apply_apply (z i)
/-- Surjectivity of the quotient map $\mathbb{R}^d \to \mathbb{T}^d$. -/
theorem surjective_torusQuot {d : ℕ} : Function.Surjective (@torusQuot d) :=
  fun z ↦ ⟨torusCenteredRep z, torusQuot_torusCenteredRep z⟩
/-- Measurability of the centered fundamental-domain representative. -/
theorem measurable_torusCenteredRep {d : ℕ} : Measurable (@torusCenteredRep d) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp <| Measurable.of_eval fun i ↦
    measurable_subtype_coe.comp <|
      (AddCircle.measurableEquivIoc (2 * Real.pi) (-Real.pi)).measurable.comp
        (measurable_pi_apply i)
lemma torusCenteredRep_apply_mem_Ioc {d : ℕ} (z : PeriodicTorus d) (i : Fin d) :
    torusCenteredRep z i ∈ Ioc (-Real.pi) Real.pi := by
  have h := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (z i)).2
  rw [torusCenteredRep_apply]; exact ⟨h.1, by linarith [h.2]⟩
/-- Each coordinate of `torusCenteredRep z` has absolute value at most $\pi$. -/
theorem abs_torusCenteredRep_apply_le_pi {d : ℕ} (z : PeriodicTorus d) (i : Fin d) :
    |torusCenteredRep z i| ≤ Real.pi :=
  abs_le.mpr ⟨(torusCenteredRep_apply_mem_Ioc z i).1.le, (torusCenteredRep_apply_mem_Ioc z i).2⟩
/-- Uniform Euclidean norm bound $\|z_{\mathrm{rep}}\| \le \sqrt{d}\,\pi$ on $\mathbb{T}^d$. -/
theorem norm_torusCenteredRep_le {d : ℕ} (z : PeriodicTorus d) :
    ‖torusCenteredRep z‖ ≤ Real.sqrt d * Real.pi := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt d * Real.pi)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin d, ‖torusCenteredRep z i‖ ^ 2
      ≤ ∑ _i : Fin d, Real.pi ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have habs := abs_torusCenteredRep_apply_le_pi z i
        rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (torusCenteredRep z i), Real.pi_pos]
    _ = (Real.sqrt d * Real.pi) ^ 2 := by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
@[simp] lemma torusCenteredRep_zero {d : ℕ} : torusCenteredRep (0 : PeriodicTorus d) = 0 := by
  ext i; have h0 : (0 : ℝ) ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  simpa using congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := 2 * Real.pi) (a := -Real.pi) h0)
/-- The centered representative vanishes if and only if the torus element is zero. -/
@[simp] theorem torusCenteredRep_eq_zero_iff {d : ℕ} {z : PeriodicTorus d} :
    torusCenteredRep z = 0 ↔ z = 0 :=
  ⟨fun h ↦ by simpa [h] using (torusQuot_torusCenteredRep z).symm,
    fun h ↦ h ▸ torusCenteredRep_zero⟩

private lemma neg_pi_eq_pi_addCircle :
    ((-Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (Real.pi : AddCircle (2 * Real.pi)) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]; exact ⟨1, by simp; ring⟩
private lemma torusCenteredRep_neg_apply {d : ℕ} (z : PeriodicTorus d) (i : Fin d) :
    torusCenteredRep (-z) i =
      if torusCenteredRep z i = Real.pi then Real.pi else -torusCenteredRep z i := by
  have hmem := torusCenteredRep_apply_mem_Ioc z i
  have hcoe : ((torusCenteredRep z i : ℝ) : AddCircle (2 * Real.pi)) = z i :=
    congrFun (torusQuot_torusCenteredRep z) i
  split_ifs with hpi
  · have hzi := hcoe.symm.trans (congrArg ((↑) : ℝ → AddCircle (2 * Real.pi)) hpi)
    have hneg : (-z) i = (Real.pi : AddCircle (2 * Real.pi)) := by
      rw [Pi.neg_apply, hzi, ← AddCircle.coe_neg, neg_pi_eq_pi_addCircle]
    rw [torusCenteredRep_apply, hneg]
    exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  · have hlt : torusCenteredRep z i < Real.pi := lt_of_le_of_ne hmem.2 hpi
    have hneg : (-z) i = ((-torusCenteredRep z i : ℝ) : AddCircle (2 * Real.pi)) := by
      rw [Pi.neg_apply, AddCircle.coe_neg, hcoe]
    rw [torusCenteredRep_apply, hneg]
    exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq ⟨by linarith, by linarith [hmem.1]⟩)
/-- Symmetry of the centered-representative norm under negation on $\mathbb{T}^d$. -/
@[simp] theorem norm_torusCenteredRep_neg {d : ℕ} (z : PeriodicTorus d) :
    ‖torusCenteredRep (-z)‖ = ‖torusCenteredRep z‖ := by
  simp only [EuclideanSpace.norm_eq]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [torusCenteredRep_neg_apply z i]; split_ifs with hpi; · rw [← hpi]
  · simp
private lemma exists_latticePoint_eq {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    ∃ m : Fin d → ℤ, y = torusCenteredRep (torusQuot y) + latticePoint m := by
  have hcoord : ∀ i : Fin d, ∃ k : ℤ,
      y i = torusCenteredRep (torusQuot y) i + 2 * Real.pi * (k : ℝ) := fun i ↦ by
    have hq : ((y i : ℝ) : AddCircle (2 * Real.pi)) =
        ((torusCenteredRep (torusQuot y) i : ℝ) : AddCircle (2 * Real.pi)) :=
      (congrFun (torusQuot_torusCenteredRep (torusQuot y)) i).symm
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hq
    rcases hq with ⟨k, hk⟩; refine ⟨-k, ?_⟩
    have hk' : (k : ℝ) * (2 * Real.pi) = -y i + torusCenteredRep (torusQuot y) i := by
      simpa [zsmul_eq_mul] using hk
    push_cast; linarith
  choose m hm using hcoord; exact ⟨m, by ext i; simpa using hm i⟩

/-- Volume of the periodic torus $\mathbb{T}^d$ is $(2\pi)^d$. -/
theorem volume_periodicTorus_univ {d : ℕ} :
    (volume : Measure (PeriodicTorus d)) univ = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure (AddCircle (2 * Real.pi)))) univ = _
  rw [Measure.pi_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, AddCircle.measure_univ]
  rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * Real.pi)]
/-- Real-valued volume of the periodic torus $\mathbb{T}^d$ is $(2\pi)^d$. -/
@[simp] theorem volume_real_periodicTorus_univ {d : ℕ} :
    (volume : Measure (PeriodicTorus d)).real univ = (2 * Real.pi) ^ d := by
  rw [Measure.real, volume_periodicTorus_univ, ENNReal.toReal_ofReal (by positivity)]
/-- The diagonal $\{ (x, y) \in \mathbb{T}^d \times \mathbb{T}^d \mid x = y \}$ has product
measure zero in positive dimension $d \ge 1$. -/
theorem volume_diag_periodicTorus_eq_zero {d : ℕ} [NeZero d] :
    (volume : Measure (PeriodicTorus d × PeriodicTorus d)) {p | p.1 = p.2} = 0 := by
  change (volume.prod volume) (diagonal (PeriodicTorus d)) = 0
  rw [Measure.prod_apply isClosed_diagonal.measurableSet]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left isClosed_diagonal.measurableSet)).2
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hx : Prod.mk x ⁻¹' diagonal (PeriodicTorus d) = univ.pi (fun i ↦ {x i}) := by
    ext y; simp [funext_iff, eq_comm]
  dsimp only [Pi.zero_apply]; rw [hx]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure (AddCircle (2 * Real.pi))))
      (univ.pi fun i ↦ {x i}) = 0
  rw [Measure.pi_pi]
  have h1 : ∀ i : Fin d, (volume : Measure (AddCircle (2 * Real.pi))) {x i} = 0 := fun i ↦ by
    rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
    simp [min_eq_right (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  simp [h1, zero_pow (NeZero.ne d)]

/-- Spatial average $\bar{f} = (2\pi)^{-d} \int_{\mathbb{T}^d} f(x)\,dx$ on $\mathbb{T}^d$. -/
noncomputable def torusMean {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PeriodicTorus d → E) : E := ((2 * Real.pi) ^ d)⁻¹ • ∫ x : PeriodicTorus d, f x
lemma torusMean_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PeriodicTorus d → E) :
    torusMean f = ((2 * Real.pi) ^ d)⁻¹ • ∫ x : PeriodicTorus d, f x := by rfl
@[simp] lemma torusMean_const {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : E) : torusMean (fun _ : PeriodicTorus d ↦ c) = c := by
  have hpos : (2 * Real.pi) ^ d ≠ 0 := by positivity
  rw [torusMean_def, integral_const, volume_real_periodicTorus_univ, smul_smul,
    inv_mul_cancel₀ hpos, one_smul]
lemma torusMean_add {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : PeriodicTorus d → E} (hf : Integrable f volume) (hg : Integrable g volume) :
    torusMean (fun x ↦ f x + g x) = torusMean f + torusMean g := by
  rw [torusMean_def, integral_add hf hg, smul_add, ← torusMean_def, ← torusMean_def]
lemma torusMean_sub {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : PeriodicTorus d → E} (hf : Integrable f volume) (hg : Integrable g volume) :
    torusMean (fun x ↦ f x - g x) = torusMean f - torusMean g := by
  rw [torusMean_def, integral_sub hf hg, smul_sub, ← torusMean_def, ← torusMean_def]
lemma torusMean_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : PeriodicTorus d → E) :
    torusMean (fun x ↦ c • f x) = c • torusMean f := by
  rw [torusMean_def, integral_smul, smul_comm, ← torusMean_def]

/-- Subtracting the spatial mean yields zero integral over $\mathbb{T}^d$. -/
theorem integral_sub_torusMean_eq_zero {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : PeriodicTorus d → E} (hf : Integrable f volume) :
    ∫ x : PeriodicTorus d, (f x - torusMean f) = 0 := by
  have hpos : (2 * Real.pi) ^ d ≠ 0 := by positivity
  rw [integral_sub hf (integrable_const _), integral_const, volume_real_periodicTorus_univ,
    torusMean_def, smul_smul, mul_inv_cancel₀ hpos, one_smul, sub_self]

/-- Variance identity on $\mathbb{T}^d$:
$\int_{\mathbb{T}^d} \|f(x) - \bar{f}\|^2\,dx =
\frac{1}{2 (2\pi)^d} \int_{\mathbb{T}^d}\int_{\mathbb{T}^d} \|f(x) - f(y)\|^2\,dy\,dx$. -/
theorem integral_norm_sub_torusMean_sq_eq {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : PeriodicTorus d → H} (hf : MemLp f 2 volume) :
    ∫ x : PeriodicTorus d, ‖f x - torusMean f‖ ^ 2 =
      (2 * (2 * Real.pi) ^ d)⁻¹ *
        ∫ x : PeriodicTorus d, ∫ y : PeriodicTorus d, ‖f x - f y‖ ^ 2 := by
  set m := torusMean f
  have hfm : MemLp (fun x ↦ f x - m) 2 volume := hf.sub (memLp_const m)
  have hfm1 : Integrable (fun x ↦ f x - m) volume := hfm.integrable one_le_two
  have hfm2 : Integrable (fun x ↦ ‖f x - m‖ ^ 2) volume := by
    simpa using hfm.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hzero : ∫ y : PeriodicTorus d, (f y - m) = 0 :=
    integral_sub_torusMean_eq_zero (hf.integrable one_le_two)
  have dinner : ∀ x : PeriodicTorus d, ∫ y : PeriodicTorus d, ‖f x - f y‖ ^ 2 =
      (2 * Real.pi) ^ d * ‖f x - m‖ ^ 2 + ∫ y : PeriodicTorus d, ‖f y - m‖ ^ 2 := fun x ↦ by
    have heq : (fun y : PeriodicTorus d ↦ ‖f x - f y‖ ^ 2) =
        fun y ↦ (‖f x - m‖ ^ 2 - 2 * ⟪f x - m, f y - m⟫) + ‖f y - m‖ ^ 2 := by
      ext y; rw [(sub_sub_sub_cancel_right (f x) (f y) m).symm, norm_sub_sq_real]
    have hlin : Integrable (fun y : PeriodicTorus d ↦ ⟪f x - m, f y - m⟫) volume :=
      (innerSL ℝ (f x - m)).integrable_comp hfm1
    have hint_inner : ∫ y : PeriodicTorus d, ⟪f x - m, f y - m⟫ = 0 := by
      change ∫ y : PeriodicTorus d, innerSL ℝ (f x - m) (f y - m) = 0
      rw [(innerSL ℝ (f x - m)).integral_comp_comm hfm1, hzero, map_zero]
    have hsub : Integrable (fun y : PeriodicTorus d ↦ ‖f x - m‖ ^ 2 - 2 * ⟪f x - m, f y - m⟫)
        volume := (integrable_const _).sub (hlin.const_mul 2)
    rw [heq, integral_add hsub hfm2, integral_sub (integrable_const _) (hlin.const_mul 2),
      integral_const, volume_real_periodicTorus_univ, smul_eq_mul, integral_const_mul, hint_inner,
      mul_zero, sub_zero]
  simp_rw [dinner]
  rw [integral_add (hfm2.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    volume_real_periodicTorus_univ, smul_eq_mul]
  have hpos : (2 * Real.pi) ^ d ≠ 0 := by positivity
  field_simp [hpos]; ring

/-! ### 2. Periodic differential calculus on $\mathbb{T}^d$ and $[0, T] \times \mathbb{T}^d$ -/

/-- Periodic lift $(f \circ \pi) : \mathbb{R}^d \to E$ of a function $f : \mathbb{T}^d \to E$. -/
noncomputable def torusLift {d : ℕ} {E : Type*} (f : PeriodicTorus d → E)
    (x : EuclideanSpace ℝ (Fin d)) : E := f (torusQuot x)

lemma torusLift_def {d : ℕ} {E : Type*} (f : PeriodicTorus d → E) (x : EuclideanSpace ℝ (Fin d)) :
    torusLift f x = f (torusQuot x) := by rfl
@[simp] lemma torusLift_apply {d : ℕ} {E : Type*} (f : PeriodicTorus d → E)
    (x : EuclideanSpace ℝ (Fin d)) : torusLift f x = f (torusQuot x) := by rfl
lemma torusLift_torusCenteredRep {d : ℕ} {E : Type*} (f : PeriodicTorus d → E)
    (z : PeriodicTorus d) : torusLift f (torusCenteredRep z) = f z := by simp
lemma torusLift_add_latticePoint {d : ℕ} {E : Type*} (f : PeriodicTorus d → E)
    (x : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    torusLift f (x + latticePoint n) = torusLift f x := by simp

private noncomputable def localTorusSection {d : ℕ} (z₀ w : PeriodicTorus d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    (AddCircle.equivIoc (2 * Real.pi) (torusCenteredRep z₀ i - Real.pi) (w i) : ℝ)

private lemma torusQuot_localTorusSection {d : ℕ} (z₀ w : PeriodicTorus d) :
    torusQuot (localTorusSection z₀ w) = w := by
  ext i; exact (AddCircle.equivIoc (2 * Real.pi) _).symm_apply_apply (w i)

private lemma continuousAt_localTorusSection {d : ℕ} (z₀ : PeriodicTorus d) :
    ContinuousAt (localTorusSection z₀) z₀ := by
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.continuousAt.comp
    (continuousAt_pi.mpr fun i ↦ ?_)
  have hne : z₀ i ≠ ((torusCenteredRep z₀ i - Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by
    intro heq
    have hcoe : ((torusCenteredRep z₀ i : ℝ) : AddCircle (2 * Real.pi)) = z₀ i :=
      congrFun (torusQuot_torusCenteredRep z₀) i
    have h0 : ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      simpa [← AddCircle.coe_sub] using sub_eq_zero.mpr (hcoe.trans heq)
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
    rcases h0 with ⟨k, hk⟩
    have hk' : (k : ℝ) * (2 * Real.pi) = Real.pi := by simpa [zsmul_eq_mul] using hk
    rcases le_or_gt k 0 with hk0 | hk0
    · have : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
      nlinarith [Real.pi_pos]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      nlinarith [Real.pi_pos]
  exact continuous_subtype_val.continuousAt.comp <|
    (AddCircle.continuousAt_equivIoc (2 * Real.pi) _ hne).comp (f := fun p : PeriodicTorus d ↦ p i)
      ((continuous_apply i).continuousAt)

@[simp] lemma continuous_torusLift_iff {d : ℕ} {E : Type*} [TopologicalSpace E]
    {f : PeriodicTorus d → E} : Continuous (torusLift f) ↔ Continuous f := by
  refine ⟨fun hL ↦ continuous_iff_continuousAt.mpr fun z₀ ↦ ?_,
    fun hf ↦ hf.comp continuous_torusQuot⟩
  have heq : f = torusLift f ∘ localTorusSection z₀ := by ext w; simp [torusQuot_localTorusSection]
  rw [heq]; exact hL.continuousAt.comp (continuousAt_localTorusSection z₀)

/-- Predicate that $f : \mathbb{T}^d \to E$ is $C^1$ via its periodic lift on $\mathbb{R}^d$. -/
def IsC1Torus {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PeriodicTorus d → E) : Prop := ContDiff ℝ 1 (torusLift f)

/-- Predicate that $f : \mathbb{T}^d \to E$ is $C^2$ via its periodic lift on $\mathbb{R}^d$. -/
def IsC2Torus {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PeriodicTorus d → E) : Prop := ContDiff ℝ 2 (torusLift f)

/-- Predicate that $f : \mathbb{T}^d \to E$ is smooth ($C^\infty$) via its periodic lift. -/
def IsSmoothTorus {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PeriodicTorus d → E) : Prop := ContDiff ℝ (⊤ : ℕ∞) (torusLift f)

@[simp] lemma isC1Torus_iff {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : PeriodicTorus d → E} : IsC1Torus f ↔ ContDiff ℝ 1 (torusLift f) := Iff.rfl
@[simp] lemma isC2Torus_iff {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : PeriodicTorus d → E} : IsC2Torus f ↔ ContDiff ℝ 2 (torusLift f) := Iff.rfl
@[simp] lemma isSmoothTorus_iff {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : PeriodicTorus d → E} :
    IsSmoothTorus f ↔ ContDiff ℝ (⊤ : ℕ∞) (torusLift f) := Iff.rfl
lemma IsSmoothTorus.isC2Torus {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : PeriodicTorus d → E} (hf : IsSmoothTorus f) : IsC2Torus f := hf.of_le (by norm_cast)
lemma IsC2Torus.isC1Torus {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : PeriodicTorus d → E} (hf : IsC2Torus f) : IsC1Torus f := hf.of_le one_le_two
lemma IsC1Torus.differentiable_torusLift {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : PeriodicTorus d → E} (hf : IsC1Torus f) :
    Differentiable ℝ (torusLift f) := hf.differentiable one_ne_zero
lemma IsC1Torus.continuous {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : PeriodicTorus d → E} (hf : IsC1Torus f) : Continuous f :=
  continuous_torusLift_iff.mp (ContDiff.continuous hf)
lemma isSmoothTorus_const {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) :
    IsSmoothTorus (fun _ : PeriodicTorus d ↦ c) := contDiff_const
lemma IsC1Torus.add {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : PeriodicTorus d → E} (hf : IsC1Torus f) (hg : IsC1Torus g) :
    IsC1Torus (fun x ↦ f x + g x) := ContDiff.add hf hg
lemma IsC1Torus.sub {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : PeriodicTorus d → E} (hf : IsC1Torus f) (hg : IsC1Torus g) :
    IsC1Torus (fun x ↦ f x - g x) := ContDiff.sub hf hg
lemma IsC1Torus.smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : PeriodicTorus d → ℝ} {u : PeriodicTorus d → E} (hr : IsC1Torus r) (hu : IsC1Torus u) :
    IsC1Torus (fun x ↦ r x • u x) := ContDiff.smul hr hu
lemma IsC1Torus.mul {d : ℕ} {f g : PeriodicTorus d → ℝ} (hf : IsC1Torus f) (hg : IsC1Torus g) :
    IsC1Torus (fun x ↦ f x * g x) := ContDiff.mul hf hg
lemma IsC1Torus.inner {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u v : PeriodicTorus d → H} (hu : IsC1Torus u) (hv : IsC1Torus v) :
    IsC1Torus (fun x ↦ ⟪u x, v x⟫) := ContDiff.inner ℝ hu hv

private lemma fderiv_comp_add_right_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : EuclideanSpace ℝ (Fin d) → E) (y c : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z ↦ g (z + c)) y = fderiv ℝ g (y + c) := by
  by_cases hg : DifferentiableAt ℝ g (y + c)
  · exact (hg.hasFDerivAt.comp y ((hasFDerivAt_id y).add_const c)).fderiv
  · have hg' : ¬ DifferentiableAt ℝ (fun z ↦ g (z + c)) y := fun h ↦ hg <| by
      have hsub : DifferentiableAt ℝ ((fun z ↦ g (z + c)) ∘ fun w ↦ w - c) (y + c) :=
        DifferentiableAt.comp (y + c) (by simpa using h) (differentiableAt_id.sub_const c)
      exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by simp)
    rw [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hg']

/-- Lattice-periodicity of the Fréchet derivative of `torusLift f`. -/
theorem fderiv_torusLift_add_latticePoint {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : PeriodicTorus d → E) (y : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    fderiv ℝ (torusLift f) (y + latticePoint m) = fderiv ℝ (torusLift f) y := by
  rw [← fderiv_comp_add_right_eq (torusLift f) y (latticePoint m)]; congr 1; ext z; simp

/-- The $j$-th spatial partial derivative $\partial_{x_j} f$ on $\mathbb{T}^d$. -/
noncomputable def torusPartDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (f : PeriodicTorus d → E) (x : PeriodicTorus d) : E :=
  fderiv ℝ (torusLift f) (torusCenteredRep x) (EuclideanSpace.single j (1 : ℝ))
lemma torusPartDeriv_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (f : PeriodicTorus d → E) (x : PeriodicTorus d) :
    torusPartDeriv j f x =
      fderiv ℝ (torusLift f) (torusCenteredRep x) (EuclideanSpace.single j (1 : ℝ)) := by rfl
/-- Evaluation of `torusPartDeriv` at any quotient point `torusQuot y` agrees with the directional
derivative of `torusLift f` at `y` without seam jumps. -/
@[simp] theorem torusPartDeriv_torusQuot {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (j : Fin d) (f : PeriodicTorus d → E) (y : EuclideanSpace ℝ (Fin d)) :
    torusPartDeriv j f (torusQuot y) =
      fderiv ℝ (torusLift f) y (EuclideanSpace.single j (1 : ℝ)) := by
  rcases exists_latticePoint_eq y with ⟨m, hm⟩
  rw [torusPartDeriv_def]; conv_rhs => rw [hm, fderiv_torusLift_add_latticePoint]
lemma torusLift_torusPartDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (f : PeriodicTorus d → E) :
    torusLift (torusPartDeriv j f) =
      fun y ↦ fderiv ℝ (torusLift f) y (EuclideanSpace.single j (1 : ℝ)) := by
  ext y; exact torusPartDeriv_torusQuot j f y
lemma IsC1Torus.continuous_torusPartDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : PeriodicTorus d → E} (hf : IsC1Torus f) (j : Fin d) :
    Continuous (torusPartDeriv j f) := by
  rw [← continuous_torusLift_iff, torusLift_torusPartDeriv]
  exact (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single j (1 : ℝ))).continuous.comp
    (hf.continuous_fderiv one_ne_zero)
lemma IsC2Torus.isC1Torus_torusPartDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : PeriodicTorus d → E} (hf : IsC2Torus f) (j : Fin d) :
    IsC1Torus (torusPartDeriv j f) := by
  rw [isC1Torus_iff, torusLift_torusPartDeriv]
  exact (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
lemma IsSmoothTorus.torusPartDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : PeriodicTorus d → E} (hf : IsSmoothTorus f) (j : Fin d) :
    IsSmoothTorus (torusPartDeriv j f) := by
  rw [isSmoothTorus_iff, torusLift_torusPartDeriv]
  exact (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
    (hf.fderiv_right (by norm_cast))
lemma torusPartDeriv_coord {d : ℕ} (j i : Fin d) (u : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (hu : Differentiable ℝ (torusLift u)) (x : PeriodicTorus d) :
    torusPartDeriv j (fun z ↦ u z i) x = torusPartDeriv j u x i := by
  have hcomp := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.comp
    (torusCenteredRep x) (hu (torusCenteredRep x)).hasFDerivAt
  have heq : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ∘ torusLift u =
      torusLift fun z ↦ u z i := rfl
  rw [heq] at hcomp; rw [torusPartDeriv_def, hcomp.fderiv]; rfl
private lemma euclideanSpace_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by ext i; simp [Pi.single_apply]

/-- Spatial gradient $\nabla f : \mathbb{T}^d \to \mathbb{R}^d$ of a scalar function. -/
noncomputable def torusGrad {d : ℕ} (f : PeriodicTorus d → ℝ) (x : PeriodicTorus d) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ torusPartDeriv j f x)
lemma torusGrad_def {d : ℕ} (f : PeriodicTorus d → ℝ) (x : PeriodicTorus d) :
    torusGrad f x = WithLp.toLp 2 (fun j ↦ torusPartDeriv j f x) := by rfl
@[simp] lemma torusGrad_apply {d : ℕ} (f : PeriodicTorus d → ℝ) (x : PeriodicTorus d) (j : Fin d) :
    torusGrad f x j = torusPartDeriv j f x := by rfl
lemma inner_torusGrad_eq_fderiv {d : ℕ} {f : PeriodicTorus d → ℝ}
    (y v : EuclideanSpace ℝ (Fin d)) :
    ⟪torusGrad f (torusQuot y), v⟫ = fderiv ℝ (torusLift f) y v := by
  conv_rhs => rw [euclideanSpace_eq_sum_single v]
  rw [map_sum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← torusPartDeriv_torusQuot, star_trivial, torusGrad_apply, mul_comm]

/-- Spatial Jacobian matrix $(\partial_{x_j} u_i)_{i,j}$ of a vector field on $\mathbb{T}^d$. -/
noncomputable def torusJacobian {d : ℕ} (u : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (x : PeriodicTorus d) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ torusPartDeriv j u x i
lemma torusJacobian_def {d : ℕ} (u : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (x : PeriodicTorus d) :
    torusJacobian u x = Matrix.of fun i j ↦ torusPartDeriv j u x i := by rfl
@[simp] lemma torusJacobian_apply {d : ℕ} (u : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (x : PeriodicTorus d) (i j : Fin d) : torusJacobian u x i j = torusPartDeriv j u x i := by rfl
/-- Spatial divergence $\mathrm{div}\, u = \sum_{i=1}^d \partial_{x_i} u_i$ on $\mathbb{T}^d$. -/
noncomputable def torusDiv {d : ℕ} (u : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (x : PeriodicTorus d) : ℝ := ∑ i : Fin d, torusPartDeriv i u x i
lemma torusDiv_def {d : ℕ} (u : PeriodicTorus d → EuclideanSpace ℝ (Fin d)) (x : PeriodicTorus d) :
    torusDiv u x = ∑ i : Fin d, torusPartDeriv i u x i := by rfl
/-- $C^1(\mathbb{T}^d)$ norm $\sup_x \|f(x)\| + \sum_{j=1}^d \sup_x \|\partial_{x_j} f(x)\|$. -/
noncomputable def torusC1Norm {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PeriodicTorus d → E) : ℝ :=
  sSup (range fun x ↦ ‖f x‖) + ∑ j : Fin d, sSup (range fun x ↦ ‖torusPartDeriv j f x‖)
lemma torusC1Norm_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PeriodicTorus d → E) :
    torusC1Norm f =
      sSup (range fun x ↦ ‖f x‖) + ∑ j : Fin d, sSup (range fun x ↦ ‖torusPartDeriv j f x‖) := by
  rfl

private lemma integrable_of_continuous_torus {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {g : PeriodicTorus d → E} (hg : Continuous g) : Integrable g volume :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
private lemma bddAbove_range_norm_of_continuous {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {g : PeriodicTorus d → E} (hg : Continuous g) : BddAbove (range fun x ↦ ‖g x‖) :=
  (isCompact_range hg.norm).bddAbove
private lemma nonneg_sSup_range_norm {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {g : PeriodicTorus d → E} (hg : Continuous g) : 0 ≤ sSup (range fun x ↦ ‖g x‖) :=
  (norm_nonneg (g 0)).trans (le_csSup (bddAbove_range_norm_of_continuous hg) ⟨0, rfl⟩)

lemma norm_le_torusC1Norm {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : PeriodicTorus d → E} (hf : IsC1Torus f) (x : PeriodicTorus d) :
    ‖f x‖ ≤ torusC1Norm f := by
  have h1 := le_csSup (bddAbove_range_norm_of_continuous hf.continuous) ⟨x, rfl⟩
  have h2 : 0 ≤ ∑ j : Fin d, sSup (range fun z ↦ ‖torusPartDeriv j f z‖) :=
    Finset.sum_nonneg fun j _ ↦ nonneg_sSup_range_norm (hf.continuous_torusPartDeriv j)
  linarith [torusC1Norm_def f]

lemma sum_norm_torusPartDeriv_le_torusC1Norm {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : PeriodicTorus d → E} (hf : IsC1Torus f) (x : PeriodicTorus d) :
    ∑ j : Fin d, ‖torusPartDeriv j f x‖ ≤ torusC1Norm f := by
  have h0 := nonneg_sSup_range_norm hf.continuous
  have hsum : ∑ j : Fin d, ‖torusPartDeriv j f x‖ ≤
      ∑ j : Fin d, sSup (range fun z ↦ ‖torusPartDeriv j f z‖) :=
    Finset.sum_le_sum fun j _ ↦
      le_csSup (bddAbove_range_norm_of_continuous (hf.continuous_torusPartDeriv j)) ⟨x, rfl⟩
  linarith [torusC1Norm_def f]
lemma norm_torusPartDeriv_le_torusC1Norm {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : PeriodicTorus d → E} (hf : IsC1Torus f) (j : Fin d)
    (x : PeriodicTorus d) : ‖torusPartDeriv j f x‖ ≤ torusC1Norm f :=
  (Finset.single_le_sum (fun i _ ↦ norm_nonneg (torusPartDeriv i f x)) (Finset.mem_univ j)).trans
    (sum_norm_torusPartDeriv_le_torusC1Norm hf x)
lemma torusC1Norm_nonneg {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : PeriodicTorus d → E} (hf : IsC1Torus f) : 0 ≤ torusC1Norm f :=
  (norm_nonneg (f 0)).trans (norm_le_torusC1Norm hf 0)
lemma norm_torusGrad_le_torusC1Norm {d : ℕ} {f : PeriodicTorus d → ℝ} (hf : IsC1Torus f)
    (x : PeriodicTorus d) : ‖torusGrad f x‖ ≤ torusC1Norm f := by
  have hnn : 0 ≤ ∑ j : Fin d, ‖torusPartDeriv j f x‖ := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  refine (?_ : ‖torusGrad f x‖ ≤ ∑ j : Fin d, ‖torusPartDeriv j f x‖).trans
    (sum_norm_torusPartDeriv_le_torusC1Norm hf x)
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ norm_nonneg _)

private lemma norm_fderiv_torusLift_le {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : PeriodicTorus d → E} (hf : IsC1Torus f) (y : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (torusLift f) y‖ ≤ torusC1Norm f := by
  refine ContinuousLinearMap.opNorm_le_bound _ (torusC1Norm_nonneg hf) fun v ↦ ?_
  conv_lhs => rw [euclideanSpace_eq_sum_single v]
  rw [map_sum]
  calc ‖∑ j : Fin d, fderiv ℝ (torusLift f) y (v j • EuclideanSpace.single j (1 : ℝ))‖
      ≤ ∑ j : Fin d, ‖v‖ * ‖torusPartDeriv j f (torusQuot y)‖ :=
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
          rw [map_smul, torusPartDeriv_torusQuot, norm_smul]
          exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v j) (norm_nonneg _)
    _ = (∑ j : Fin d, ‖torusPartDeriv j f (torusQuot y)‖) * ‖v‖ := by
        rw [← Finset.mul_sum, mul_comm]
    _ ≤ torusC1Norm f * ‖v‖ :=
        mul_le_mul_of_nonneg_right (sum_norm_torusPartDeriv_le_torusC1Norm hf _) (norm_nonneg v)

/-- Mean-value Lipschitz estimate on $\mathbb{T}^d$ controlled by `torusC1Norm` and the centered
representative distance. -/
theorem norm_sub_le_of_isC1Torus {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : PeriodicTorus d → E} (hf : IsC1Torus f) (x y : PeriodicTorus d) :
    ‖f x - f y‖ ≤ torusC1Norm f * ‖torusCenteredRep (x - y)‖ := by
  set p := torusCenteredRep y; set h := torusCenteredRep (x - y)
  have hfx : f x = torusLift f (p + h) := by simp [torusLift, p, h, add_sub_cancel]
  have hfy : f y = torusLift f p := by simp [torusLift, p]
  rw [hfx, hfy]
  simpa [add_sub_cancel_left] using Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hf.differentiable_torusLift z) (fun z _ ↦ norm_fderiv_torusLift_le hf z)
    convex_univ (mem_univ p) (mem_univ (p + h))

/-- Periodic integration by parts (zero integral of any partial derivative on $\mathbb{T}^d$). -/
theorem integral_torusPartDeriv_eq_zero {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : PeriodicTorus d → E} (hf : IsC1Torus f) (j : Fin d) :
    ∫ x : PeriodicTorus d, torusPartDeriv j f x = 0 := by
  set ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  let F : ℝ → PeriodicTorus d → E := fun h x ↦ h⁻¹ • (f (x + torusQuot (h • ej)) - f x)
  have hzero : (fun _ : ℝ ↦ (0 : E)) =ᶠ[𝓝[≠] 0] fun h ↦ ∫ x : PeriodicTorus d, F h x := by
    filter_upwards [self_mem_nhdsWithin] with h _
    have hcont1 : Continuous (fun x : PeriodicTorus d ↦ f (x + torusQuot (h • ej))) :=
      hf.continuous.comp (continuous_id.add continuous_const)
    simp only [F, integral_smul]
    rw [integral_sub (integrable_of_continuous_torus hcont1)
      (integrable_of_continuous_torus hf.continuous),
      integral_add_right_eq_self f (torusQuot (h • ej)), sub_self, smul_zero]
  have hmeas : ∀ᶠ h : ℝ in 𝓝[≠] 0, AEStronglyMeasurable (F h) volume := by
    filter_upwards [self_mem_nhdsWithin] with h _
    exact (continuous_const.smul <|
      (hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous
      ).aestronglyMeasurable
  have hbound : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ x : PeriodicTorus d ∂volume, ‖F h x‖ ≤ torusC1Norm f := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have heq : f (x + torusQuot (h • ej)) - f x =
        torusLift f (torusCenteredRep x + h • ej) - torusLift f (torusCenteredRep x) := by
      simp [torusLift]
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hf.differentiable_torusLift z) (fun z _ ↦ norm_fderiv_torusLift_le hf z)
      convex_univ (mem_univ (torusCenteredRep x)) (mem_univ (torusCenteredRep x + h • ej))
    have hej : ‖ej‖ = 1 := by simp [ej]
    have hmvt' : ‖torusLift f (torusCenteredRep x + h • ej) - torusLift f (torusCenteredRep x)‖ ≤
        torusC1Norm f * |h| := by
      simpa [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hej] using hmvt
    have habs : 0 < |h| := abs_pos.mpr hh
    rw [norm_smul, Real.norm_eq_abs, abs_inv, heq]
    exact (mul_le_mul_of_nonneg_left hmvt' (inv_nonneg.mpr habs.le)).trans_eq
      (by field_simp [habs.ne'])
  have hlim : ∀ᵐ x : PeriodicTorus d ∂volume,
      Tendsto (fun h : ℝ ↦ F h x) (𝓝[≠] 0) (𝓝 (torusPartDeriv j f x)) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have h1 : HasFDerivAt (torusLift f) (fderiv ℝ (torusLift f) (torusCenteredRep x))
        (torusCenteredRep x + (0 : ℝ) • ej) := by
      simpa using (hf.differentiable_torusLift (torusCenteredRep x)).hasFDerivAt
    have h2 : HasDerivAt (fun h : ℝ ↦ torusCenteredRep x + h • ej) ej 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add (torusCenteredRep x)
    have hderiv : HasDerivAt (fun h : ℝ ↦ f (x + torusQuot (h • ej)))
        (torusPartDeriv j f x) 0 := (h1.comp_hasDerivAt 0 h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun h ↦ by simp [Function.comp_apply, torusLift])
    simpa [F, slope_def_module] using hderiv.tendsto_slope_zero
  exact tendsto_nhds_unique
    (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ torusC1Norm f)
      hmeas hbound (integrable_const _) hlim)
    (tendsto_const_nhds.congr' hzero)

private lemma integrable_and_integral_sum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {g : ι → α → E}
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ ∧
      (∫ x, ∑ i ∈ s, g i x ∂μ) = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int := hg a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, (integral_add ha_int hs_int).trans (by rw [hs_eq])⟩

/-- Periodic divergence theorem: $\int_{\mathbb{T}^d} \mathrm{div}\, u(x)\,dx = 0$. -/
theorem integral_torusDiv_eq_zero {d : ℕ} {u : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hu : IsC1Torus u) : ∫ x : PeriodicTorus d, torusDiv u x = 0 := by
  simp only [torusDiv_def]
  have hint := integrable_and_integral_sum (g := fun i x ↦ torusPartDeriv i u x i) Finset.univ
    fun i _ ↦ integrable_of_continuous_torus <|
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
        (hu.continuous_torusPartDeriv i)
  rw [hint.2]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hcoord : IsC1Torus (fun z ↦ u z i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp hu
  simpa [torusPartDeriv_coord i i u hu.differentiable_torusLift] using
    integral_torusPartDeriv_eq_zero hcoord i

/-- Product rule for `torusPartDeriv` on scalar $C^1(\mathbb{T}^d)$ functions. -/
theorem torusPartDeriv_mul {d : ℕ} (j : Fin d) {f g : PeriodicTorus d → ℝ}
    (hf : IsC1Torus f) (hg : IsC1Torus g) (x : PeriodicTorus d) :
    torusPartDeriv j (fun z ↦ f z * g z) x =
      torusPartDeriv j f x * g x + f x * torusPartDeriv j g x := by
  set y := torusCenteredRep x
  have hl : (torusLift fun z ↦ f z * g z) = torusLift f * torusLift g := by ext; simp
  have hmul := (hf.differentiable_torusLift y).hasFDerivAt.mul
    (hg.differentiable_torusLift y).hasFDerivAt
  rw [torusPartDeriv_def, hl, hmul.fderiv]; simp [torusPartDeriv_def, y, mul_comm, add_comm]
/-- Product rule for `torusPartDeriv` on scalar-vector multiplication. -/
theorem torusPartDeriv_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) {r : PeriodicTorus d → ℝ} {u : PeriodicTorus d → E}
    (hr : IsC1Torus r) (hu : IsC1Torus u) (x : PeriodicTorus d) :
    torusPartDeriv j (fun z ↦ r z • u z) x =
      torusPartDeriv j r x • u x + r x • torusPartDeriv j u x := by
  set y := torusCenteredRep x
  have hl : (torusLift fun z ↦ r z • u z) = torusLift r • torusLift u := by ext; simp
  have hsmul := (hr.differentiable_torusLift y).hasFDerivAt.smul
    (hu.differentiable_torusLift y).hasFDerivAt
  rw [torusPartDeriv_def, hl, hsmul.fderiv]; simp [torusPartDeriv_def, y, add_comm]
/-- Product rule for `torusPartDeriv` of the Euclidean inner product. -/
theorem torusPartDeriv_inner {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : Fin d) {u v : PeriodicTorus d → H} (hu : IsC1Torus u) (hv : IsC1Torus v)
    (x : PeriodicTorus d) :
    torusPartDeriv j (fun z ↦ ⟪u z, v z⟫) x =
      ⟪torusPartDeriv j u x, v x⟫ + ⟪u x, torusPartDeriv j v x⟫ := by
  set y := torusCenteredRep x
  have hl : (torusLift fun z ↦ ⟪u z, v z⟫) = fun w ↦ ⟪torusLift u w, torusLift v w⟫ := by ext; simp
  have hinner := (hu.differentiable_torusLift y).hasFDerivAt.inner ℝ
    (hv.differentiable_torusLift y).hasFDerivAt
  rw [torusPartDeriv_def, hl, hinner.fderiv]
  simp [torusPartDeriv_def, y, real_inner_comm, add_comm]
/-- Product rule for divergence: $\mathrm{div}(r\,u) = \nabla r \cdot u + r\,\mathrm{div}\,u$. -/
theorem torusDiv_smul {d : ℕ} {r : PeriodicTorus d → ℝ}
    {u : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hr : IsC1Torus r) (hu : IsC1Torus u)
    (x : PeriodicTorus d) :
    torusDiv (fun z ↦ r z • u z) x = ⟪torusGrad r x, u x⟫ + r x * torusDiv u x := by
  simp only [torusDiv_def, torusPartDeriv_smul _ hr hu, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, star_trivial, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [mul_comm]
lemma integral_inner_torusPartDeriv_eq_neg {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u v : PeriodicTorus d → H} (hu : IsC1Torus u) (hv : IsC1Torus v)
    (j : Fin d) :
    ∫ x : PeriodicTorus d, ⟪torusPartDeriv j u x, v x⟫ =
      -∫ x : PeriodicTorus d, ⟪u x, torusPartDeriv j v x⟫ := by
  have hzero := integral_torusPartDeriv_eq_zero (hu.inner hv) j
  simp_rw [torusPartDeriv_inner j hu hv] at hzero
  have hi1 := integrable_of_continuous_torus
    (Continuous.inner (𝕜 := ℝ) (hu.continuous_torusPartDeriv j) hv.continuous)
  have hi2 := integrable_of_continuous_torus
    (Continuous.inner (𝕜 := ℝ) hu.continuous (hv.continuous_torusPartDeriv j))
  change ∫ x, (⟪torusPartDeriv j u x, v x⟫ + ⟪u x, torusPartDeriv j v x⟫) = 0 at hzero
  rw [integral_add hi1 hi2] at hzero; linarith
/-- Spatial partial derivative of $\frac{1}{2}\|u\|^2$ on $\mathbb{T}^d$. -/
theorem torusPartDeriv_norm_sq {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : Fin d) {u : PeriodicTorus d → H} (hu : IsC1Torus u) (x : PeriodicTorus d) :
    torusPartDeriv j (fun z ↦ (1 / 2 : ℝ) * ‖u z‖ ^ 2) x = ⟪u x, torusPartDeriv j u x⟫ := by
  have heq : (fun z ↦ (1 / 2 : ℝ) * ‖u z‖ ^ 2) = fun z ↦ (1 / 2 : ℝ) * ⟪u z, u z⟫ := by
    ext z; rw [← real_inner_self_eq_norm_sq]
  rw [heq, torusPartDeriv_mul j (isSmoothTorus_const _).isC2Torus.isC1Torus (hu.inner hu) x,
    torusPartDeriv_inner j hu hu x]
  have hc : torusPartDeriv j (fun _ : PeriodicTorus d ↦ (1 / 2 : ℝ)) x = 0 := by
    rw [torusPartDeriv_def]; change (fderiv ℝ (fun _ ↦ (1 / 2 : ℝ)) _) _ = 0; simp
  rw [hc, real_inner_comm (torusPartDeriv j u x) (u x)]; ring
/-- Coordinate formula for $\nabla(\frac{1}{2}\|u\|^2)$ on $\mathbb{T}^d$. -/
theorem torusGrad_norm_sq_half {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : PeriodicTorus d → H} (hu : IsC1Torus u) (x : PeriodicTorus d) (j : Fin d) :
    torusGrad (fun z ↦ (1 / 2 : ℝ) * ‖u z‖ ^ 2) x j = ⟪u x, torusPartDeriv j u x⟫ := by
  rw [torusGrad_apply, torusPartDeriv_norm_sq j hu x]
/-- Chain rule for `torusPartDeriv` of a scalar composition $g \circ r$. -/
theorem torusPartDeriv_comp_scalar {d : ℕ} (j : Fin d) {r : PeriodicTorus d → ℝ}
    (hr : IsC1Torus r) {g : ℝ → ℝ} {x : PeriodicTorus d} (hg : DifferentiableAt ℝ g (r x)) :
    torusPartDeriv j (fun z ↦ g (r z)) x = deriv g (r x) * torusPartDeriv j r x := by
  set y := torusCenteredRep x
  have hl : (torusLift fun z ↦ g (r z)) = g ∘ torusLift r := by ext; simp
  have hcomp := hg.hasDerivAt.comp_hasFDerivAt_of_eq y
    (hr.differentiable_torusLift y).hasFDerivAt (by simp [y])
  rw [torusPartDeriv_def, hl, hcomp.fderiv]; simp [torusPartDeriv_def, y]
/-- Chain rule for `torusGrad` of a scalar composition $g \circ r$. -/
theorem torusGrad_comp_scalar {d : ℕ} {r : PeriodicTorus d → ℝ} (hr : IsC1Torus r)
    {g : ℝ → ℝ} {x : PeriodicTorus d} (hg : DifferentiableAt ℝ g (r x)) :
    torusGrad (fun z ↦ g (r z)) x = deriv g (r x) • torusGrad r x := by
  ext j; simp [torusPartDeriv_comp_scalar j hr hg]

/-- Space-time $C^1([0, T] \times \mathbb{T}^d; E)$ regularity via a globally $C^1$, spatially
$(2\pi\mathbb{Z})^d$-periodic extension on $\mathbb{R} \times \mathbb{R}^d$. -/
def IsC1SpaceTime {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (ψ : ℝ → PeriodicTorus d → E) : Prop :=
  ∃ Ψ : ℝ → EuclideanSpace ℝ (Fin d) → E, ContDiff ℝ 1 (Function.uncurry Ψ) ∧
    (∀ t (m : Fin d → ℤ) x, Ψ t (x + latticePoint m) = Ψ t x) ∧
    ∀ t ∈ Icc 0 T, ∀ x, ψ t (torusQuot x) = Ψ t x
@[simp] lemma isC1SpaceTime_iff {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {ψ : ℝ → PeriodicTorus d → E} :
    IsC1SpaceTime T ψ ↔ ∃ Ψ : ℝ → EuclideanSpace ℝ (Fin d) → E,
      ContDiff ℝ 1 (Function.uncurry Ψ) ∧
      (∀ t (m : Fin d → ℤ) x, Ψ t (x + latticePoint m) = Ψ t x) ∧
      ∀ t ∈ Icc 0 T, ∀ x, ψ t (torusQuot x) = Ψ t x := Iff.rfl
/-- Time partial derivative $\partial_t \psi(t, x)$ on $[0, T] \times \mathbb{T}^d$. -/
noncomputable def spaceTimeDt {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (ψ : ℝ → PeriodicTorus d → E) (t : ℝ) (x : PeriodicTorus d) : E :=
  derivWithin (fun s ↦ ψ s x) (Icc 0 T) t
lemma spaceTimeDt_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (ψ : ℝ → PeriodicTorus d → E) (t : ℝ) (x : PeriodicTorus d) :
    spaceTimeDt T ψ t x = derivWithin (fun s ↦ ψ s x) (Icc 0 T) t := by rfl
@[simp] lemma spaceTimeDt_of_mem_Ioo {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (ψ : ℝ → PeriodicTorus d → E) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : PeriodicTorus d) :
    spaceTimeDt T ψ t x = deriv (fun s ↦ ψ s x) t :=
  derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
lemma isC1SpaceTime_const {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (c : E) : IsC1SpaceTime T (fun _ (_ : PeriodicTorus d) ↦ c) :=
  ⟨fun _ _ ↦ c, contDiff_const, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
lemma IsC1SpaceTime.add {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
    {φ ψ : ℝ → PeriodicTorus d → E} (hφ : IsC1SpaceTime T φ) (hψ : IsC1SpaceTime T ψ) :
    IsC1SpaceTime T (fun t x ↦ φ t x + ψ t x) := by
  rcases hφ with ⟨Φ, hΦ, hpΦ, heΦ⟩; rcases hψ with ⟨Ψ, hΨ, hpΨ, heΨ⟩
  exact ⟨fun t y ↦ Φ t y + Ψ t y, hΦ.add hΨ, fun t m y ↦ by simp [hpΦ, hpΨ],
    fun t ht y ↦ by simp [heΦ t ht, heΨ t ht]⟩
lemma IsC1SpaceTime.sub {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
    {φ ψ : ℝ → PeriodicTorus d → E} (hφ : IsC1SpaceTime T φ) (hψ : IsC1SpaceTime T ψ) :
    IsC1SpaceTime T (fun t x ↦ φ t x - ψ t x) := by
  rcases hφ with ⟨Φ, hΦ, hpΦ, heΦ⟩; rcases hψ with ⟨Ψ, hΨ, hpΨ, heΨ⟩
  exact ⟨fun t y ↦ Φ t y - Ψ t y, hΦ.sub hΨ, fun t m y ↦ by simp [hpΦ, hpΨ],
    fun t ht y ↦ by simp [heΦ t ht, heΨ t ht]⟩
lemma IsC1SpaceTime.smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
    {r : ℝ → PeriodicTorus d → ℝ} {u : ℝ → PeriodicTorus d → E}
    (hr : IsC1SpaceTime T r) (hu : IsC1SpaceTime T u) :
    IsC1SpaceTime T (fun t x ↦ r t x • u t x) := by
  rcases hr with ⟨R, hR, hpR, heR⟩; rcases hu with ⟨U, hU, hpU, heU⟩
  exact ⟨fun t y ↦ R t y • U t y, hR.smul hU, fun t m y ↦ by simp [hpR, hpU],
    fun t ht y ↦ by simp [heR t ht, heU t ht]⟩
lemma IsC1SpaceTime.inner {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℝ} {u v : ℝ → PeriodicTorus d → H} (hu : IsC1SpaceTime T u) (hv : IsC1SpaceTime T v) :
    IsC1SpaceTime T (fun t x ↦ ⟪u t x, v t x⟫) := by
  rcases hu with ⟨U, hU, hpU, heU⟩; rcases hv with ⟨V, hV, hpV, heV⟩
  exact ⟨fun t y ↦ ⟪U t y, V t y⟫, hU.inner ℝ hV, fun t m y ↦ by simp [hpU, hpV],
    fun t ht y ↦ by simp [heU t ht, heV t ht]⟩
lemma IsC1SpaceTime.norm_sq {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℝ} {u : ℝ → PeriodicTorus d → H} (hu : IsC1SpaceTime T u) :
    IsC1SpaceTime T (fun t x ↦ ‖u t x‖ ^ 2) := by
  simpa [real_inner_self_eq_norm_sq] using hu.inner hu
lemma IsC1SpaceTime.comp_contDiff {d : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {ψ : ℝ → PeriodicTorus d → E}
    (hψ : IsC1SpaceTime T ψ) {g : E → F} (hg : ContDiff ℝ 1 g) :
    IsC1SpaceTime T (fun t x ↦ g (ψ t x)) := by
  rcases hψ with ⟨Ψ, hΨ, hpΨ, heΨ⟩
  exact ⟨fun t y ↦ g (Ψ t y), hg.comp hΨ, fun t m y ↦ by simp [hpΨ],
    fun t ht y ↦ by simp [heΨ t ht]⟩
lemma IsC1SpaceTime.isC1Torus {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {ψ : ℝ → PeriodicTorus d → E} (hψ : IsC1SpaceTime T ψ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsC1Torus (ψ t) := by
  rcases hψ with ⟨Ψ, hΨ, _, heq⟩
  have hfun : torusLift (ψ t) = Ψ t := by ext y; exact heq t ht y
  rw [isC1Torus_iff, hfun]; exact hΨ.comp (contDiff_const.prodMk contDiff_id)
lemma IsC1SpaceTime.hasDerivAt {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {ψ : ℝ → PeriodicTorus d → E} (hψ : IsC1SpaceTime T ψ) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (x : PeriodicTorus d) : HasDerivAt (fun s ↦ ψ s x) (spaceTimeDt T ψ t x) t := by
  rcases hψ with ⟨Ψ, hΨ, _, heq⟩; set g : ℝ → E := fun s ↦ Ψ s (torusCenteredRep x)
  have hg : HasDerivAt g (deriv g t) t :=
    ((hΨ.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero t).hasDerivAt
  have hev : (fun s ↦ ψ s x) =ᶠ[𝓝 t] g := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    simpa [g] using heq s hs (torusCenteredRep x)
  rw [spaceTimeDt_of_mem_Ioo ψ ht, hev.deriv_eq]; exact hg.congr_of_eventuallyEq hev
/-- Time derivative of $\frac{1}{2}\|u\|^2$ on $(0, T) \times \mathbb{T}^d$. -/
theorem spaceTimeDt_norm_sq {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℝ} {u : ℝ → PeriodicTorus d → H} (hu : IsC1SpaceTime T u) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (x : PeriodicTorus d) :
    spaceTimeDt T (fun s z ↦ (1 / 2 : ℝ) * ‖u s z‖ ^ 2) t x = ⟪u t x, spaceTimeDt T u t x⟫ := by
  have hd := ((hu.hasDerivAt ht x).inner ℝ (hu.hasDerivAt ht x)).const_mul (1 / 2 : ℝ)
  have heq : (fun s ↦ (1 / 2 : ℝ) * ‖u s x‖ ^ 2) = fun s ↦ (1 / 2 : ℝ) * ⟪u s x, u s x⟫ := by
    ext s; rw [← real_inner_self_eq_norm_sq]
  rw [spaceTimeDt_of_mem_Ioo _ ht, heq, hd.deriv, real_inner_comm (spaceTimeDt T u t x) (u t x)]
  ring
/-- Chain rule in time for a scalar composition $g \circ r$ on $(0, T) \times \mathbb{T}^d$. -/
theorem spaceTimeDt_comp_scalar {d : ℕ} {T : ℝ} {r : ℝ → PeriodicTorus d → ℝ}
    (hr : IsC1SpaceTime T r) {g : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo 0 T) (x : PeriodicTorus d)
    (hg : DifferentiableAt ℝ g (r t x)) :
    spaceTimeDt T (fun s z ↦ g (r s z)) t x = deriv g (r t x) * spaceTimeDt T r t x := by
  rw [spaceTimeDt_of_mem_Ioo _ ht]; exact (hg.hasDerivAt.comp t (hr.hasDerivAt ht x)).deriv

private lemma continuous_sum_aux {X ι E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma continuousOn_sum_aux {X ι E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E} {u : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) u) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma continuousAt_prod_localTorusSection {d : ℕ} (t₀ : ℝ) (z₀ : PeriodicTorus d) :
    ContinuousAt (fun p : ℝ × PeriodicTorus d ↦ (p.1, localTorusSection z₀ p.2)) (t₀, z₀) :=
  continuousAt_fst.prodMk <| ContinuousAt.comp (f := Prod.snd) (g := localTorusSection z₀)
    (continuousAt_localTorusSection z₀) continuousAt_snd

lemma IsC1SpaceTime.continuousOn {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {ψ : ℝ → PeriodicTorus d → E} (hψ : IsC1SpaceTime T ψ) :
    ContinuousOn (Function.uncurry ψ) (Icc 0 T ×ˢ univ) := by
  rcases hψ with ⟨Ψ, hΨ, _, heq⟩; intro ⟨t₀, z₀⟩ hmem₀
  have hcont : ContinuousAt
      (Function.uncurry Ψ ∘ fun p : ℝ × PeriodicTorus d ↦ (p.1, localTorusSection z₀ p.2))
      (t₀, z₀) := hΨ.continuous.continuousAt.comp (continuousAt_prod_localTorusSection t₀ z₀)
  refine hcont.continuousWithinAt.congr (fun ⟨t, z⟩ hp ↦ ?_) ?_
  · simpa [Function.uncurry, torusQuot_localTorusSection] using heq t hp.1 (localTorusSection z₀ z)
  · simpa [Function.uncurry, torusQuot_localTorusSection] using
      heq t₀ hmem₀.1 (localTorusSection z₀ z₀)
lemma IsC1SpaceTime.continuousOn_spaceTimeDt {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {ψ : ℝ → PeriodicTorus d → E} (hψ : IsC1SpaceTime T ψ) :
    ContinuousOn (Function.uncurry (spaceTimeDt T ψ)) (Icc 0 T ×ˢ univ) := by
  rcases lt_trichotomy T 0 with hneg | rfl | hpos
  · rw [Icc_eq_empty_of_lt hneg, empty_prod]; exact continuousOn_empty _
  · refine (continuousOn_const (c := (0 : E))).congr fun p hp ↦ ?_
    have hp0 : p.1 = 0 := by simpa using hp.1
    simp only [Function.uncurry, spaceTimeDt_def, hp0, Icc_self]
    refine derivWithin_zero_of_not_accPt fun h ↦
      (accPt_iff_clusterPt.mp h).ne <| empty_mem_iff_bot.mp ?_
    have h0 : ∅ ∈ 𝓟 {(0 : ℝ)}ᶜ ⊓ 𝓟 {(0 : ℝ)} := by
      simpa using inter_mem_inf (mem_principal_self {(0 : ℝ)}ᶜ) (mem_principal_self {(0 : ℝ)})
    exact mem_inf_of_right h0
  · rcases hψ with ⟨Ψ, hΨ, _, heq⟩; intro ⟨t₀, z₀⟩ hmem₀
    let G : ℝ × EuclideanSpace ℝ (Fin d) → E := fun q ↦ fderiv ℝ (Function.uncurry Ψ) q (1, 0)
    have hG : Continuous G :=
      (ContinuousLinearMap.apply ℝ E (1, 0)).continuous.comp (hΨ.continuous_fderiv one_ne_zero)
    have hF : ContinuousAt (G ∘ fun p : ℝ × PeriodicTorus d ↦ (p.1, localTorusSection z₀ p.2))
        (t₀, z₀) := hG.continuousAt.comp (continuousAt_prod_localTorusSection t₀ z₀)
    have heqF : ∀ p ∈ Icc 0 T ×ˢ (univ : Set (PeriodicTorus d)),
        Function.uncurry (spaceTimeDt T ψ) p =
          (G ∘ fun q : ℝ × PeriodicTorus d ↦ (q.1, localTorusSection z₀ q.2)) p :=
      fun ⟨t, z⟩ hp ↦ by
        set w := localTorusSection z₀ z
        have hd0 := (((hΨ.differentiable one_ne_zero (t, w)).hasFDerivAt.comp t
          ((hasFDerivAt_id t).prodMk (hasFDerivAt_const w t))).hasDerivAt)
        have hd : HasDerivAt (fun s ↦ Ψ s w) (G (t, w)) t :=
          hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
        have hdw : HasDerivWithinAt (fun s ↦ ψ s z) (G (t, w)) (Icc 0 T) t :=
          hd.hasDerivWithinAt.congr
            (fun s hs ↦ by simpa [w, torusQuot_localTorusSection] using heq s hs w)
            (by simpa [w, torusQuot_localTorusSection] using heq t hp.1 w)
        exact hdw.derivWithin (uniqueDiffOn_Icc hpos t hp.1)
    exact hF.continuousWithinAt.congr heqF (heqF _ hmem₀)
lemma IsC1SpaceTime.continuousOn_torusPartDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {ψ : ℝ → PeriodicTorus d → E} (hψ : IsC1SpaceTime T ψ) (j : Fin d) :
    ContinuousOn (Function.uncurry fun t ↦ torusPartDeriv j (ψ t)) (Icc 0 T ×ˢ univ) := by
  rcases hψ with ⟨Ψ, hΨ, _, heq⟩; intro ⟨t₀, z₀⟩ hmem₀
  let G : ℝ × EuclideanSpace ℝ (Fin d) → E := fun q ↦
    fderiv ℝ (Function.uncurry Ψ) q (0, EuclideanSpace.single j (1 : ℝ))
  have hG : Continuous G := (ContinuousLinearMap.apply ℝ E
    (0, EuclideanSpace.single j (1 : ℝ))).continuous.comp (hΨ.continuous_fderiv one_ne_zero)
  have hF : ContinuousAt (G ∘ fun p : ℝ × PeriodicTorus d ↦ (p.1, localTorusSection z₀ p.2))
      (t₀, z₀) := hG.continuousAt.comp (continuousAt_prod_localTorusSection t₀ z₀)
  have heqF : ∀ p ∈ Icc 0 T ×ˢ (univ : Set (PeriodicTorus d)),
      Function.uncurry (fun t ↦ torusPartDeriv j (ψ t)) p =
        (G ∘ fun q : ℝ × PeriodicTorus d ↦ (q.1, localTorusSection z₀ q.2)) p :=
    fun ⟨t, z⟩ hp ↦ by
      set w := localTorusSection z₀ z
      have hfun : torusLift (ψ t) = Function.uncurry Ψ ∘ Prod.mk t := by ext u; exact heq t hp.1 u
      have hfd := ((hΨ.differentiable one_ne_zero (t, w)).hasFDerivAt.comp w
        ((hasFDerivAt_const t w).prodMk (hasFDerivAt_id w))).fderiv
      have hz : z = torusQuot w := (torusQuot_localTorusSection z₀ z).symm
      change torusPartDeriv j (ψ t) z = G (t, w)
      rw [hz, torusPartDeriv_torusQuot, hfun, hfd]; rfl
  exact hF.continuousWithinAt.congr heqF (heqF _ hmem₀)
lemma IsC1SpaceTime.continuousOn_torusGrad {d : ℕ} {T : ℝ} {ψ : ℝ → PeriodicTorus d → ℝ}
    (hψ : IsC1SpaceTime T ψ) :
    ContinuousOn (Function.uncurry fun t ↦ torusGrad (ψ t)) (Icc 0 T ×ˢ univ) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn <|
    continuousOn_pi.mpr fun j ↦ hψ.continuousOn_torusPartDeriv j
lemma IsC1SpaceTime.continuousOn_torusDiv {d : ℕ} {T : ℝ}
    {u : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hu : IsC1SpaceTime T u) :
    ContinuousOn (Function.uncurry fun t ↦ torusDiv (u t)) (Icc 0 T ×ˢ univ) := by
  have heq : (Function.uncurry fun t ↦ torusDiv (u t)) =
      fun p : ℝ × PeriodicTorus d ↦ ∑ i : Fin d, torusPartDeriv i (u p.1) p.2 i := by
    ext ⟨t, x⟩; exact torusDiv_def (u t) x
  rw [heq]; exact continuousOn_sum_aux Finset.univ fun i _ ↦
    (EuclideanSpace.proj i).continuous.comp_continuousOn (hu.continuousOn_torusPartDeriv i)
lemma IsC1SpaceTime.continuousOn_torusJacobian {d : ℕ} {T : ℝ}
    {u : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hu : IsC1SpaceTime T u) :
    ContinuousOn (Function.uncurry fun t ↦ torusJacobian (u t)) (Icc 0 T ×ˢ univ) :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    (EuclideanSpace.proj i).continuous.comp_continuousOn (hu.continuousOn_torusPartDeriv j)

/-- Fundamental theorem of calculus in time for `IsC1SpaceTime` test functions on $[0, \tau]$. -/
theorem integral_Ioo_spaceTimeDt {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T τ : ℝ} {ψ : ℝ → PeriodicTorus d → E} (hψ : IsC1SpaceTime T ψ)
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (x : PeriodicTorus d) :
    ∫ t in Ioo 0 τ, spaceTimeDt T ψ t x = ψ τ x - ψ 0 x := by
  rcases eq_or_lt_of_le hτ0 with rfl | hpos
  · simp
  · rcases hψ with ⟨Ψ, hΨ, _, heq⟩; set g : ℝ → E := fun s ↦ Ψ s (torusCenteredRep x)
    have hg : ContDiff ℝ 1 g := hΨ.comp (contDiff_id.prodMk contDiff_const)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := g) (f' := deriv g) (a := 0) (b := τ)
      (fun s _ ↦ (hg.differentiable one_ne_zero s).hasDerivAt)
      ((hg.continuous_deriv le_rfl).intervalIntegrable 0 τ)
    rw [intervalIntegral.integral_of_le hpos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hftc
    have hcongr : ∫ t in Ioo 0 τ, spaceTimeDt T ψ t x = ∫ t in Ioo 0 τ, deriv g t := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_le hτT⟩
      rw [spaceTimeDt_of_mem_Ioo ψ htT]; refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Icc_mem_nhds htT.1 htT.2] with s hs
      simpa [g] using heq s hs (torusCenteredRep x)
    have h0 : ψ 0 x = g 0 := by
      simpa [g] using heq 0 ⟨le_rfl, hpos.le.trans hτT⟩ (torusCenteredRep x)
    have hτ : ψ τ x = g τ := by simpa [g] using heq τ ⟨hpos.le, hτT⟩ (torusCenteredRep x)
    rw [hcongr, hftc, hτ, h0]

/-- Uniform bound on `torusC1Norm (ψ t)` across $t \in [0, T]$ for `IsC1SpaceTime` functions. -/
theorem IsC1SpaceTime.torusC1Norm_bdd {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {ψ : ℝ → PeriodicTorus d → E} (hψ : IsC1SpaceTime T ψ)
    (hT : 0 ≤ T) : ∃ M ≥ 0, ∀ t ∈ Icc 0 T, torusC1Norm (ψ t) ≤ M := by
  rcases hψ with ⟨Ψ, hΨ, _, heq⟩
  have hcomp : IsCompact (Icc (0 : ℝ) T ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d * Real.pi)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  let G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ ‖Ψ p.1 p.2‖ + ∑ j : Fin d,
    ‖fderiv ℝ (Function.uncurry Ψ) p (0, EuclideanSpace.single j (1 : ℝ))‖
  have hGcont : Continuous G := (hΨ.continuous.norm).add <| continuous_sum_aux Finset.univ
    fun j _ ↦ ((ContinuousLinearMap.apply ℝ E
      (0, EuclideanSpace.single j (1 : ℝ))).continuous.comp (hΨ.continuous_fderiv one_ne_zero)).norm
  obtain ⟨L, hL⟩ := (hcomp.image hGcont).bddAbove
  have hL0 : 0 ≤ L := by
    have hmem : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) ∈ Icc 0 T ×ˢ
        Metric.closedBall 0 (Real.sqrt d * Real.pi) :=
      ⟨⟨le_rfl, hT⟩, Metric.mem_closedBall_self (by positivity)⟩
    have hG0 : 0 ≤ G (0, 0) :=
      add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    exact hG0.trans (hL ⟨(0, 0), hmem, rfl⟩)
  refine ⟨(d + 1 : ℝ) * L, by positivity, fun t ht ↦ ?_⟩
  have hbd : ∀ z : PeriodicTorus d,
      ‖ψ t z‖ + ∑ j : Fin d, ‖torusPartDeriv j (ψ t) z‖ ≤ L := fun z ↦ by
    set w := torusCenteredRep z
    have hw : (t, w) ∈ Icc 0 T ×ˢ Metric.closedBall 0 (Real.sqrt d * Real.pi) :=
      ⟨ht, by simpa [dist_zero_right] using norm_torusCenteredRep_le z⟩
    have hval : ‖ψ t z‖ = ‖Ψ t w‖ :=
      congrArg norm ((congrArg (ψ t) (torusQuot_torusCenteredRep z).symm).trans (heq t ht w))
    have hpd : ∀ j : Fin d, torusPartDeriv j (ψ t) z =
        fderiv ℝ (Function.uncurry Ψ) (t, w) (0, EuclideanSpace.single j (1 : ℝ)) := fun j ↦ by
      have hfun : torusLift (ψ t) = Function.uncurry Ψ ∘ Prod.mk t := by ext u; exact heq t ht u
      have hfd := ((hΨ.differentiable one_ne_zero (t, w)).hasFDerivAt.comp w
        ((hasFDerivAt_const t w).prodMk (hasFDerivAt_id w))).fderiv
      change (fderiv ℝ (torusLift (ψ t)) w) (EuclideanSpace.single j 1) = _
      rw [hfun, hfd]; rfl
    simpa [G, hval, hpd] using hL ⟨(t, w), hw, rfl⟩
  have hs0 : sSup (range fun z ↦ ‖ψ t z‖) ≤ L := csSup_le (range_nonempty _) <| by
    rintro _ ⟨z, rfl⟩
    exact le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (hbd z)
  have hsj : ∀ j : Fin d, sSup (range fun z ↦ ‖torusPartDeriv j (ψ t) z‖) ≤ L := fun j ↦
    csSup_le (range_nonempty _) <| by
      rintro _ ⟨z, rfl⟩
      have hj := Finset.single_le_sum (fun i _ ↦ norm_nonneg (torusPartDeriv i (ψ t) z))
        (Finset.mem_univ j)
      exact hj.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans (hbd z))
  have hsum : ∑ j : Fin d, sSup (range fun z ↦ ‖torusPartDeriv j (ψ t) z‖) ≤ (d : ℝ) * L := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hsj j
  rw [torusC1Norm_def]; linarith

/-- Uniform-in-time spatial Lipschitz estimate on $[0, T] \times \mathbb{T}^d$. -/
theorem exists_lipschitz_of_isC1SpaceTime {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {ψ : ℝ → PeriodicTorus d → E} (hψ : IsC1SpaceTime T ψ)
    (hT : 0 ≤ T) : ∃ L ≥ 0, ∀ t ∈ Icc 0 T, ∀ x y : PeriodicTorus d,
      ‖ψ t x - ψ t y‖ ≤ L * ‖torusCenteredRep (x - y)‖ := by
  obtain ⟨L, hL0, hL⟩ := hψ.torusC1Norm_bdd hT
  refine ⟨L, hL0, fun t ht x y ↦ (norm_sub_le_of_isC1Torus (hψ.isC1Torus ht) x y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (hL t ht) (norm_nonneg _)

end Papers.arxiv_2412_09590
