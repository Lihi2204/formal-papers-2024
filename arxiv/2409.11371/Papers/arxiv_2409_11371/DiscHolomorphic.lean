module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Bonet, "Ces\`aro operators on the
   space of analytic functions with logarithmic growth", arXiv:2409.11371,
   https://arxiv.org/abs/2409.11371v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.LocallyConvex.Montel
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Basic
public import TauCeti.Topology.ContinuousMap.CompactConvergence
public import TauCeti.Topology.ContinuousMap.Polynormable

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Topology.ContinuousMap.LocallyConvex
import TauCeti.Analysis.Analytic.ExtractZeros

/-!
# Analytic Functions on the Unit Disc and Maximum Modulus

This module formalizes the basic function-theoretic infrastructure on the open unit disc
$\mathbb{D}$ used in Section 1 of José Bonet's *Cesàro operators on the space of analytic
functions with logarithmic growth* (`arXiv:2409.11371`) under standard Lean axioms.

## Main declarations

* `unitDisc`, `HolomorphicOnDisc`, `toFunC`, `ofHolomorphicOn`, `evalAt`, `evalZeroCLM`:
  the open unit disc $\mathbb{D}$ and the Fréchet space $H(\mathbb{D})$ with the compact-open
  topology.
* `taylorCoeff`, `hasSum_taylorCoeff`, `ext_taylorCoeff`, `ofPolynomial`,
  `denseRange_ofPolynomial`, `zeroMultiplicityAtOrigin`, `maxModulus`:
  Taylor expansions, polynomial density in $H(\mathbb{D})$, origin vanishing multiplicity
  $m_0(f)$, and the radial maximum modulus $M(f, r)$.

## Source correspondence

* `main.tex`, Section 1 (lines 187–215):
  definition of $H(\mathbb{D})$, Taylor coefficients, $m_0(h)$, and $M(f, r)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11371

open Bornology Filter Metric Set Topology TopologicalSpace
open scoped BigOperators ComplexOrder NNReal Uniformity

/-! ### Part 1: The open unit disc $\mathbb{D}$ and $H(\mathbb{D})$ -/

section UnitDiscAndHolomorphic

/-- The open unit disc $\mathbb{D} = \{z \in \mathbb{C} : \lVert z \rVert < 1\}$ as an open subset
of $\mathbb{C}$. -/
noncomputable def unitDisc : Opens ℂ := ⟨ball (0 : ℂ) 1, isOpen_ball⟩

/-- Definitional unfolding of `unitDisc`. -/
theorem unitDisc_def : (unitDisc : Set ℂ) = ball (0 : ℂ) 1 := rfl

/-- Membership characterization for `unitDisc`. -/
@[simp, grind =]
theorem mem_unitDisc_iff {z : ℂ} : z ∈ unitDisc ↔ ‖z‖ < 1 := by
  simp [unitDisc]

/-- The origin belongs to the open unit disc $\mathbb{D}$. -/
theorem zero_mem_unitDisc : (0 : ℂ) ∈ unitDisc := by
  simp

/-- The open unit disc $\mathbb{D}$ is nonempty. -/
theorem unitDisc_nonempty : (unitDisc : Set ℂ).Nonempty := ⟨0, zero_mem_unitDisc⟩

/-- The open unit disc $\mathbb{D}$ is connected. -/
theorem isConnected_unitDisc : IsConnected (unitDisc : Set ℂ) :=
  ⟨unitDisc_nonempty, (convex_ball (0 : ℂ) 1).isPreconnected⟩

/-- The space $H(\mathbb{D})$ of holomorphic functions on the open unit disc endowed with the
compact-open topology. -/
abbrev HolomorphicOnDisc : Type := TauCeti.holomorphicFunctions unitDisc

/-- Canonical ambient representative $ℂ \to ℂ$ (extended by zero outside $\mathbb{D}$) of a
function $f \in H(\mathbb{D})$. -/
noncomputable def toFunC (f : HolomorphicOnDisc) : ℂ → ℂ :=
  TauCeti.HolomorphicFunctions.extend f

/-- Definitional unfolding of `toFunC`. -/
theorem toFunC_def (f : HolomorphicOnDisc) :
    toFunC f = TauCeti.HolomorphicFunctions.extend f := rfl

/-- Evaluation of `toFunC f` at a point of `unitDisc`. -/
@[simp, grind =]
theorem toFunC_apply_coe (f : HolomorphicOnDisc) (z : unitDisc) :
    toFunC f z.1 = f.val z :=
  TauCeti.HolomorphicFunctions.extend_apply f z

/-- `toFunC f` vanishes outside `unitDisc`. -/
theorem toFunC_apply_of_notMem (f : HolomorphicOnDisc) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    toFunC f z = 0 :=
  TauCeti.HolomorphicFunctions.extend_apply_of_not_mem f (by simpa [mem_unitDisc_iff] using hz)

/-- `toFunC f` is complex differentiable on the open unit disc $\mathbb{D}$. -/
theorem differentiableOn_toFunC (f : HolomorphicOnDisc) :
    DifferentiableOn ℂ (toFunC f) (ball (0 : ℂ) 1) :=
  TauCeti.HolomorphicFunctions.differentiableOn_extend f

/-- `toFunC f` is analytic at every point of $\mathbb{D}$. -/
theorem analyticOnNhd_toFunC (f : HolomorphicOnDisc) :
    AnalyticOnNhd ℂ (toFunC f) (ball (0 : ℂ) 1) :=
  TauCeti.HolomorphicFunctions.analyticOnNhd_extend subset_rfl f

/-- `toFunC f` is analytic at any point `z` with `‖z‖ < 1`. -/
theorem analyticAt_toFunC (f : HolomorphicOnDisc) {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (toFunC f) z :=
  analyticOnNhd_toFunC f z (mem_ball_zero_iff.mpr hz)

/-- `toFunC f` is continuous on the open unit disc $\mathbb{D}$. -/
theorem continuousOn_toFunC (f : HolomorphicOnDisc) :
    ContinuousOn (toFunC f) (ball (0 : ℂ) 1) :=
  (differentiableOn_toFunC f).continuousOn

/-- Ambient evaluation of `0 : HolomorphicOnDisc`. -/
@[simp, grind =]
theorem toFunC_zero (z : ℂ) : toFunC 0 z = 0 := by
  by_cases hz : ‖z‖ < 1
  · have h := toFunC_apply_coe 0 ⟨z, mem_unitDisc_iff.mpr hz⟩
    simpa using h
  · exact toFunC_apply_of_notMem 0 (not_lt.mp hz)

/-- Ambient evaluation of `1 : HolomorphicOnDisc` on $\mathbb{D}$. -/
@[simp, grind =]
theorem toFunC_one {z : ℂ} (hz : ‖z‖ < 1) : toFunC 1 z = 1 := by
  have h := toFunC_apply_coe 1 ⟨z, mem_unitDisc_iff.mpr hz⟩
  simpa using h

/-- Ambient evaluation of `f + g` in $H(\mathbb{D})$. -/
@[simp, grind =]
theorem toFunC_add (f g : HolomorphicOnDisc) (z : ℂ) :
    toFunC (f + g) z = toFunC f z + toFunC g z := by
  by_cases hz : ‖z‖ < 1
  · let w : unitDisc := ⟨z, mem_unitDisc_iff.mpr hz⟩
    calc toFunC (f + g) z = (f + g).val w := toFunC_apply_coe (f + g) w
      _ = f.val w + g.val w := rfl
      _ = toFunC f z + toFunC g z := by
          rw [← toFunC_apply_coe f w, ← toFunC_apply_coe g w]
  · simp [toFunC_apply_of_notMem _ (not_lt.mp hz)]

/-- Ambient evaluation of `-f` in $H(\mathbb{D})$. -/
@[simp, grind =]
theorem toFunC_neg (f : HolomorphicOnDisc) (z : ℂ) :
    toFunC (-f) z = -toFunC f z := by
  by_cases hz : ‖z‖ < 1
  · let w : unitDisc := ⟨z, mem_unitDisc_iff.mpr hz⟩
    calc toFunC (-f) z = (-f).val w := toFunC_apply_coe (-f) w
      _ = -f.val w := rfl
      _ = -toFunC f z := by rw [← toFunC_apply_coe f w]
  · simp [toFunC_apply_of_notMem _ (not_lt.mp hz)]

/-- Ambient evaluation of `f - g` in $H(\mathbb{D})$. -/
@[simp, grind =]
theorem toFunC_sub (f g : HolomorphicOnDisc) (z : ℂ) :
    toFunC (f - g) z = toFunC f z - toFunC g z := by
  rw [sub_eq_add_neg, toFunC_add, toFunC_neg, sub_eq_add_neg]

/-- Ambient evaluation of `c • f` in $H(\mathbb{D})$. -/
@[simp, grind =]
theorem toFunC_smul (c : ℂ) (f : HolomorphicOnDisc) (z : ℂ) :
    toFunC (c • f) z = c * toFunC f z := by
  by_cases hz : ‖z‖ < 1
  · let w : unitDisc := ⟨z, mem_unitDisc_iff.mpr hz⟩
    calc toFunC (c • f) z = (c • f).val w := toFunC_apply_coe (c • f) w
      _ = c * f.val w := rfl
      _ = c * toFunC f z := by rw [← toFunC_apply_coe f w]
  · simp [toFunC_apply_of_notMem _ (not_lt.mp hz)]

/-- Ambient evaluation of `f * g` in $H(\mathbb{D})$. -/
@[simp, grind =]
theorem toFunC_mul (f g : HolomorphicOnDisc) (z : ℂ) :
    toFunC (f * g) z = toFunC f z * toFunC g z := by
  by_cases hz : ‖z‖ < 1
  · let w : unitDisc := ⟨z, mem_unitDisc_iff.mpr hz⟩
    calc toFunC (f * g) z = (f * g).val w := toFunC_apply_coe (f * g) w
      _ = f.val w * g.val w := rfl
      _ = toFunC f z * toFunC g z := by
          rw [← toFunC_apply_coe f w, ← toFunC_apply_coe g w]
  · simp [toFunC_apply_of_notMem _ (not_lt.mp hz)]

/-- Construct an element of $H(\mathbb{D})$ from an ambient holomorphic function on
`Metric.ball (0 : ℂ) 1`. -/
noncomputable def ofHolomorphicOn (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    HolomorphicOnDisc :=
  TauCeti.HolomorphicFunctions.of unitDisc g hg

/-- Definitional unfolding of `ofHolomorphicOn`. -/
theorem ofHolomorphicOn_def (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    ofHolomorphicOn g hg = TauCeti.HolomorphicFunctions.of unitDisc g hg := rfl

/-- Ambient evaluation of `ofHolomorphicOn g hg` inside $\mathbb{D}$. -/
@[simp, grind =]
theorem toFunC_ofHolomorphicOn (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : ‖z‖ < 1) :
    toFunC (ofHolomorphicOn g hg) z = g z := by
  let w : unitDisc := ⟨z, mem_unitDisc_iff.mpr hz⟩
  calc toFunC (ofHolomorphicOn g hg) z = (ofHolomorphicOn g hg).val w := toFunC_apply_coe _ w
    _ = g z := TauCeti.HolomorphicFunctions.of_apply g hg w

/-- Extensionality for $H(\mathbb{D})$ via values of `toFunC` on $\mathbb{D}$. -/
@[ext]
theorem ext_holomorphicOnDisc {f g : HolomorphicOnDisc}
    (h : ∀ z : ℂ, ‖z‖ < 1 → toFunC f z = toFunC g z) : f = g := by
  apply Subtype.ext
  ext z
  have hz : ‖z.1‖ < 1 := mem_unitDisc_iff.mp z.2
  calc f.val z = toFunC f z.1 := (toFunC_apply_coe f z).symm
    _ = toFunC g z.1 := h z.1 hz
    _ = g.val z := toFunC_apply_coe g z

/-- Continuous point evaluation at $z \in \mathbb{D}$ on $H(\mathbb{D})$. -/
noncomputable def evalAt (z : ℂ) (hz : ‖z‖ < 1) : HolomorphicOnDisc →L[ℂ] ℂ where
  toFun f := toFunC f z
  map_add' f g := toFunC_add f g z
  map_smul' c f := toFunC_smul c f z
  cont := by
    have hfun : (fun f : HolomorphicOnDisc ↦ toFunC f z) =
        fun f : HolomorphicOnDisc ↦ f.val ⟨z, mem_unitDisc_iff.mpr hz⟩ :=
      funext fun f ↦ toFunC_apply_coe f ⟨z, mem_unitDisc_iff.mpr hz⟩
    rw [hfun]
    exact (continuous_eval_const (⟨z, mem_unitDisc_iff.mpr hz⟩ : unitDisc)).comp
      continuous_subtype_val

/-- Evaluation formula for `evalAt`. -/
@[simp, grind =]
theorem evalAt_apply (z : ℂ) (hz : ‖z‖ < 1) (f : HolomorphicOnDisc) :
    evalAt z hz f = toFunC f z := rfl

/-- Continuous evaluation at the origin on $H(\mathbb{D})$. -/
noncomputable def evalZeroCLM : HolomorphicOnDisc →L[ℂ] ℂ :=
  evalAt 0 (by simp)

/-- Evaluation formula for `evalZeroCLM`. -/
@[simp, grind =]
theorem evalZeroCLM_apply (f : HolomorphicOnDisc) : evalZeroCLM f = toFunC f 0 := rfl

/-- Continuous linear functionals separate points of $H(\mathbb{D})$. -/
instance instSeparatingDualHolomorphicOnDisc : SeparatingDual ℂ HolomorphicOnDisc where
  exists_ne_zero' f hf := by
    by_contra! hzero
    apply hf
    ext z hz
    rw [toFunC_zero]
    exact hzero (evalAt z hz)

/-- $H(\mathbb{D})$ is a locally convex real topological vector space. -/
instance instLocallyConvexSpaceRealHolomorphicOnDisc :
    LocallyConvexSpace ℝ HolomorphicOnDisc :=
  LocallyConvexSpace.induced
    ((TauCeti.holomorphicFunctions unitDisc).toSubmodule.subtype.restrictScalars ℝ)

/-- $H(\mathbb{D})$ is a locally convex complex topological vector space. -/
instance instLocallyConvexSpaceComplexHolomorphicOnDisc :
    LocallyConvexSpace ℂ HolomorphicOnDisc :=
  have : IsScalarTower ℝ ℂ HolomorphicOnDisc := inferInstance
  LocallyConvexSpace.of_real

/-- $H(\mathbb{D})$ is a Fréchet space over $\mathbb{C}$. -/
theorem isFrechetSpace_holomorphicOnDisc : IsFrechetSpace ℂ HolomorphicOnDisc := by
  have hcl : IsClosed (TauCeti.holomorphicFunctions unitDisc : Set C(unitDisc, ℂ)) :=
    TauCeti.isClosed_holomorphicFunctions unitDisc
  have : LocallyCompactSpace unitDisc := unitDisc.isOpen.locallyCompactSpace
  have : SigmaCompactSpace unitDisc := inferInstance
  have : IsUniformAddGroup C(unitDisc, ℂ) := inferInstance
  have : (𝓤 C(unitDisc, ℂ)).IsCountablyGenerated := inferInstance
  have : FirstCountableTopology C(unitDisc, ℂ) := inferInstance
  have : T2Space C(unitDisc, ℂ) := inferInstance
  have : CompleteSpace C(unitDisc, ℂ) := inferInstance
  have hFC : IsFrechetSpace ℂ C(unitDisc, ℂ) :=
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  exact hFC.submodule_of_isClosed (S := (TauCeti.holomorphicFunctions unitDisc).toSubmodule) hcl

end UnitDiscAndHolomorphic

/-! ### Part 2: Taylor coefficients, polynomial density, vanishing order, and maximum modulus -/

section TaylorPolynomialsAndMaxModulus

/-- The $n$-th Taylor coefficient $\widehat{f}(n) = f^{(n)}(0) / n!$ of $f \in H(\mathbb{D})$. -/
noncomputable def taylorCoeff (f : HolomorphicOnDisc) (n : ℕ) : ℂ :=
  iteratedDeriv n (toFunC f) 0 / (n.factorial : ℂ)

/-- Definitional unfolding of `taylorCoeff`. -/
theorem taylorCoeff_def (f : HolomorphicOnDisc) (n : ℕ) :
    taylorCoeff f n = iteratedDeriv n (toFunC f) 0 / (n.factorial : ℂ) := rfl

/-- Taylor coefficients of `0` vanish. -/
@[simp, grind =]
theorem taylorCoeff_zero (n : ℕ) : taylorCoeff 0 n = 0 := by
  have heq : toFunC 0 = (0 : ℂ → ℂ) := funext toFunC_zero
  simp [taylorCoeff, heq]

/-- Additivity of Taylor coefficients on $H(\mathbb{D})$. -/
@[simp, grind =]
theorem taylorCoeff_add (f g : HolomorphicOnDisc) (n : ℕ) :
    taylorCoeff (f + g) n = taylorCoeff f n + taylorCoeff g n := by
  have heq : toFunC (f + g) = toFunC f + toFunC g := funext (toFunC_add f g)
  have hf : ContDiffAt ℂ n (toFunC f) 0 :=
    (analyticAt_toFunC f (z := 0) (by simp)).contDiffAt.of_le le_top
  have hg : ContDiffAt ℂ n (toFunC g) 0 :=
    (analyticAt_toFunC g (z := 0) (by simp)).contDiffAt.of_le le_top
  rw [taylorCoeff, heq, iteratedDeriv_add hf hg, add_div, taylorCoeff, taylorCoeff]

/-- Complex homogeneity of Taylor coefficients on $H(\mathbb{D})$. -/
@[simp, grind =]
theorem taylorCoeff_smul (c : ℂ) (f : HolomorphicOnDisc) (n : ℕ) :
    taylorCoeff (c • f) n = c * taylorCoeff f n := by
  have heq : toFunC (c • f) = c • toFunC f := funext (toFunC_smul c f)
  rw [taylorCoeff, heq, iteratedDeriv_const_smul_field, smul_eq_mul, mul_div_assoc, taylorCoeff]

/-- Power-series representation $f(z) = \sum_{n=0}^\infty \widehat{f}(n) z^n$ for all
$z \in \mathbb{D}$. -/
theorem hasSum_taylorCoeff (f : HolomorphicOnDisc) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ taylorCoeff f n * z ^ n) (toFunC f z) := by
  have hs := Complex.hasSum_taylorSeries_on_ball (differentiableOn_toFunC f)
    (mem_ball_zero_iff.mpr hz)
  refine hs.congr_fun fun n ↦ ?_
  simp only [taylorCoeff, sub_zero, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Two functions in $H(\mathbb{D})$ with identical Taylor coefficients at $0$ are equal. -/
theorem ext_taylorCoeff {f g : HolomorphicOnDisc} (h : ∀ n : ℕ, taylorCoeff f n = taylorCoeff g n) :
    f = g := by
  ext z hz
  exact (hasSum_taylorCoeff f hz).unique
    (by simpa [h] using hasSum_taylorCoeff g hz)

/-- The canonical embedding of complex polynomials into $H(\mathbb{D})$. -/
noncomputable def ofPolynomial : Polynomial ℂ →ₐ[ℂ] HolomorphicOnDisc where
  toFun p := ofHolomorphicOn (fun z ↦ p.eval z) (Polynomial.differentiable p).differentiableOn
  map_one' := by
    ext z hz
    rw [toFunC_ofHolomorphicOn _ _ hz, toFunC_one hz, Polynomial.eval_one]
  map_mul' p q := by
    ext z hz
    rw [toFunC_ofHolomorphicOn _ _ hz, toFunC_mul, toFunC_ofHolomorphicOn _ _ hz,
      toFunC_ofHolomorphicOn _ _ hz, Polynomial.eval_mul]
  map_zero' := by
    ext z hz
    rw [toFunC_ofHolomorphicOn _ _ hz, toFunC_zero, Polynomial.eval_zero]
  map_add' p q := by
    ext z hz
    rw [toFunC_ofHolomorphicOn _ _ hz, toFunC_add, toFunC_ofHolomorphicOn _ _ hz,
      toFunC_ofHolomorphicOn _ _ hz, Polynomial.eval_add]
  commutes' c := by
    ext z hz
    rw [toFunC_ofHolomorphicOn _ _ hz, Polynomial.algebraMap_eq, Polynomial.eval_C,
      Algebra.algebraMap_eq_smul_one, toFunC_smul, toFunC_one hz, mul_one]

/-- Definitional unfolding of `ofPolynomial`. -/
theorem ofPolynomial_def (p : Polynomial ℂ) :
    ofPolynomial p =
      ofHolomorphicOn (fun z ↦ p.eval z) (Polynomial.differentiable p).differentiableOn := rfl

/-- Ambient evaluation of `ofPolynomial p` inside $\mathbb{D}$. -/
@[simp, grind =]
theorem toFunC_ofPolynomial (p : Polynomial ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    toFunC (ofPolynomial p) z = p.eval z :=
  toFunC_ofHolomorphicOn _ _ hz

private lemma iteratedDeriv_polynomial_eval (p : Polynomial ℂ) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun w ↦ p.eval w) z = (Polynomial.derivative^[k] p).eval z := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hd : deriv (fun w ↦ p.eval w) = fun w ↦ p.derivative.eval w :=
      funext fun w ↦ Polynomial.deriv p
    rw [hd, ih]

/-- The $n$-th Taylor coefficient of `ofPolynomial p` equals `p.coeff n`. -/
@[simp, grind =]
theorem taylorCoeff_ofPolynomial (p : Polynomial ℂ) (n : ℕ) :
    taylorCoeff (ofPolynomial p) n = p.coeff n := by
  have heq : toFunC (ofPolynomial p) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ p.eval z := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    exact toFunC_ofPolynomial p (mem_ball_zero_iff.mp hz)
  rw [taylorCoeff, heq.iteratedDeriv_eq n, iteratedDeriv_polynomial_eval,
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul]
  have hfac : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [mul_comm, mul_div_cancel_right₀ _ hfac]

/-- The polynomial embedding into $H(\mathbb{D})$ is injective. -/
theorem ofPolynomial_injective : Function.Injective ofPolynomial := by
  intro p q hpq
  ext n
  simpa using congrArg (fun f ↦ taylorCoeff f n) hpq

/-- Uniform convergence of Taylor partial sums on closed subdiscs `closedBall 0 r` (`r < 1`). -/
theorem tendstoUniformlyOn_taylorPartialSum (f : HolomorphicOnDisc) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    TendstoUniformlyOn
      (fun (N : ℕ) (z : ℂ) ↦ ∑ n ∈ Finset.range N, taylorCoeff f n * z ^ n)
      (toFunC f) atTop (closedBall (0 : ℂ) r) := by
  let R : ℝ := (r + 1) / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hrR : r < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hsum := hasSum_taylorCoeff f (z := (R : ℂ)) (by
    rw [Complex.norm_real, Real.norm_of_nonneg hR_pos.le]; exact hR1)
  have htend : Tendsto (fun n : ℕ ↦ ‖taylorCoeff f n * (R : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa using hsum.summable.tendsto_atTop_zero.norm
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend 1 one_pos
  let M : ℝ := 1 + ∑ n ∈ Finset.range N₀, ‖taylorCoeff f n * (R : ℂ) ^ n‖
  have hM_bound : ∀ n : ℕ, ‖taylorCoeff f n‖ * R ^ n ≤ M := by
    intro n
    have hnorm : ‖taylorCoeff f n * (R : ℂ) ^ n‖ = ‖taylorCoeff f n‖ * R ^ n := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    rw [← hnorm]
    by_cases hn : n < N₀
    · have hmem : ‖taylorCoeff f n * (R : ℂ) ^ n‖ ≤
          ∑ k ∈ Finset.range N₀, ‖taylorCoeff f k * (R : ℂ) ^ k‖ :=
        Finset.single_le_sum (f := fun k ↦ ‖taylorCoeff f k * (R : ℂ) ^ k‖)
          (fun k _ ↦ norm_nonneg _) (Finset.mem_range.mpr hn)
      dsimp [M]; linarith
    · have h1 := hN₀ n (not_lt.mp hn)
      rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at h1
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N₀, ‖taylorCoeff f k * (R : ℂ) ^ k‖ :=
        Finset.sum_nonneg fun k _ ↦ norm_nonneg _
      dsimp [M]; linarith
  let q : ℝ := r / R
  have hq0 : 0 ≤ q := div_nonneg hr0 hR_pos.le
  have hq1 : q < 1 := (div_lt_one hR_pos).mpr hrR
  have hq_sum : Summable (fun n : ℕ ↦ M * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left M
  have hbound : ∀ (n : ℕ) (z : ℂ), z ∈ closedBall (0 : ℂ) r →
      ‖taylorCoeff f n * z ^ n‖ ≤ M * q ^ n := fun n z hz ↦ by
    rw [mem_closedBall_zero_iff] at hz
    have hz_pow : ‖z‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg z) hz n
    have hrq : r = R * q := by dsimp [q]; field_simp [hR_pos.ne']
    calc ‖taylorCoeff f n * z ^ n‖ = ‖taylorCoeff f n‖ * ‖z‖ ^ n := by rw [norm_mul, norm_pow]
      _ ≤ ‖taylorCoeff f n‖ * r ^ n := mul_le_mul_of_nonneg_left hz_pow (norm_nonneg _)
      _ = (‖taylorCoeff f n‖ * R ^ n) * q ^ n := by rw [hrq, mul_pow, mul_assoc]
      _ ≤ M * q ^ n := mul_le_mul_of_nonneg_right (hM_bound n) (pow_nonneg hq0 n)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hq_sum.hasSum.tendsto_sum_nat ε hε
  refine eventually_atTop.mpr ⟨N, fun k hk z hz ↦ ?_⟩
  have hzf : ‖z‖ < 1 := (mem_closedBall_zero_iff.mp hz).trans_lt hr1
  have hz_sum := hasSum_taylorCoeff f hzf
  have hdiff : HasSum (fun n : ℕ ↦ taylorCoeff f (n + k) * z ^ (n + k))
      (toFunC f z - ∑ n ∈ Finset.range k, taylorCoeff f n * z ^ n) := by
    have hshift := (hasSum_nat_add_iff' k).mpr hz_sum
    simpa [sub_eq_add_neg] using hshift
  have hq_shift : HasSum (fun n : ℕ ↦ M * q ^ (n + k))
      ((∑' n : ℕ, M * q ^ n) - ∑ n ∈ Finset.range k, M * q ^ n) := by
    have hshift := (hasSum_nat_add_iff' k).mpr hq_sum.hasSum
    simpa [sub_eq_add_neg] using hshift
  have hdist : dist (toFunC f z) (∑ n ∈ Finset.range k, taylorCoeff f n * z ^ n) ≤
      (∑' n : ℕ, M * q ^ n) - ∑ n ∈ Finset.range k, M * q ^ n := by
    rw [dist_eq_norm]
    exact hdiff.norm_le_of_bounded hq_shift fun n ↦ hbound (n + k) z hz
  have htail := hN k hk
  have hnn_term : ∀ n : ℕ, 0 ≤ M * q ^ n := fun n ↦
    mul_nonneg (by dsimp [M]; positivity) (pow_nonneg hq0 n)
  rw [dist_comm, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (hq_sum.sum_le_tsum (Finset.range k) fun n _ ↦ hnn_term n))]
    at htail
  exact hdist.trans_lt htail

/-- The image of complex polynomials under `ofPolynomial` is dense in $H(\mathbb{D})$. -/
theorem denseRange_ofPolynomial : DenseRange ofPolynomial := by
  rw [DenseRange, dense_iff_closure_eq, eq_univ_iff_forall]
  intro f
  let p : ℕ → Polynomial ℂ := fun N ↦ ∑ n ∈ Finset.range N, Polynomial.C (taylorCoeff f n) *
    Polynomial.X ^ n
  refine mem_closure_of_tendsto (b := atTop) (f := fun N ↦ ofPolynomial (p N)) ?_
    (Eventually.of_forall fun N ↦ mem_range_self (p N))
  rw [TauCeti.HolomorphicFunctions.tendsto_iff_tendstoLocallyUniformlyOn, unitDisc_def,
    tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hK_sub hK_comp
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · simp [tendstoUniformlyOn_empty]
  · obtain ⟨z₀, hz₀, hz₀_max⟩ := hK_comp.exists_isMaxOn hK_ne continuous_norm.continuousOn
    let r : ℝ := ‖z₀‖
    have hr0 : 0 ≤ r := norm_nonneg z₀
    have hr1 : r < 1 := mem_ball_zero_iff.mp (hK_sub hz₀)
    have hKr : K ⊆ closedBall (0 : ℂ) r := fun w hw ↦ by
      rw [mem_closedBall_zero_iff]
      exact hz₀_max hw
    have hunif := (tendstoUniformlyOn_taylorPartialSum f hr0 hr1).mono hKr
    refine hunif.congr ?_
    refine Eventually.of_forall fun N z hz ↦ ?_
    have hz1 : ‖z‖ < 1 := (hKr hz |> mem_closedBall_zero_iff.mp).trans_lt hr1
    rw [← toFunC_def, toFunC_ofPolynomial (p N) hz1]
    simp [p, Polynomial.eval_finsetSum]

/-- The multiplicity $m_0(f)$ of the zero of $f \in H(\mathbb{D})$ at the origin ($0$ when
$f = 0$ or $f(0) \ne 0$). -/
noncomputable def zeroMultiplicityAtOrigin (f : HolomorphicOnDisc) : ℕ :=
  (analyticOrderAt (toFunC f) 0).toNat

/-- Definitional unfolding of `zeroMultiplicityAtOrigin`. -/
theorem zeroMultiplicityAtOrigin_def (f : HolomorphicOnDisc) :
    zeroMultiplicityAtOrigin f = (analyticOrderAt (toFunC f) 0).toNat := rfl

/-- At `0 : HolomorphicOnDisc`, `zeroMultiplicityAtOrigin 0 = 0`. -/
@[simp, grind =]
theorem zeroMultiplicityAtOrigin_zero : zeroMultiplicityAtOrigin 0 = 0 := by
  have htop : analyticOrderAt (toFunC 0) 0 = ⊤ :=
    analyticOrderAt_eq_top.mpr (Eventually.of_forall fun z ↦ toFunC_zero z)
  simp [zeroMultiplicityAtOrigin, htop]

/-- A nonzero function $f \in H(\mathbb{D})$ has finite analytic vanishing order at $0$. -/
theorem analyticOrderAt_toFunC_ne_top {f : HolomorphicOnDisc} (hf : f ≠ 0) :
    analyticOrderAt (toFunC f) 0 ≠ ⊤ := by
  intro htop
  rw [analyticOrderAt_eq_top] at htop
  apply hf
  ext z hz
  have heq := (analyticOnNhd_toFunC f).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self one_pos) htop
  simpa using heq (mem_ball_zero_iff.mpr hz)

/-- If $f(0) \ne 0$, then $m_0(f) = 0$. -/
theorem zeroMultiplicityAtOrigin_eq_zero_of_eval_ne_zero {f : HolomorphicOnDisc}
    (hf : toFunC f 0 ≠ 0) : zeroMultiplicityAtOrigin f = 0 := by
  rw [zeroMultiplicityAtOrigin,
    (analyticAt_toFunC f (z := 0) (by simp)).analyticOrderAt_eq_zero.mpr hf, ENat.toNat_zero]

/-- For $f \ne 0$ in $H(\mathbb{D})$, `(zeroMultiplicityAtOrigin f : ℕ∞)` equals
`analyticOrderAt (toFunC f) 0`. -/
theorem natCast_zeroMultiplicityAtOrigin {f : HolomorphicOnDisc} (hf : f ≠ 0) :
    (zeroMultiplicityAtOrigin f : ℕ∞) = analyticOrderAt (toFunC f) 0 := by
  rw [zeroMultiplicityAtOrigin, ENat.natCast_toNat (analyticOrderAt_toFunC_ne_top hf)]

/-- All Taylor coefficients of index $k < m_0(f)$ vanish. -/
theorem taylorCoeff_eq_zero_of_lt_zeroMultiplicityAtOrigin {f : HolomorphicOnDisc} {k : ℕ}
    (hk : k < zeroMultiplicityAtOrigin f) : taylorCoeff f k = 0 := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hk
  have hle : (zeroMultiplicityAtOrigin f : ℕ∞) ≤ analyticOrderAt (toFunC f) 0 :=
    (natCast_zeroMultiplicityAtOrigin hf).le
  have hder := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (analyticAt_toFunC f (z := 0) (by simp))).mp hle k hk
  simp [taylorCoeff, hder]

/-- Factorization $f(z) = z^{m_0(f)} g(z)$ on $\mathbb{D}$ with $g \in H(\mathbb{D})$ and
$g(0) \ne 0$, for every $f \ne 0$ in $H(\mathbb{D})$. -/
theorem exists_factor_zeroMultiplicityAtOrigin (f : HolomorphicOnDisc) (hf : f ≠ 0) :
    ∃ g : HolomorphicOnDisc, toFunC g 0 ≠ 0 ∧
      ∀ z : ℂ, ‖z‖ < 1 → toFunC f z = z ^ zeroMultiplicityAtOrigin f * toFunC g z := by
  let m := zeroMultiplicityAtOrigin f
  have hle : (m : ℕ∞) ≤ analyticOrderAt (toFunC f) 0 := (natCast_zeroMultiplicityAtOrigin hf).le
  obtain ⟨g₀, hg₀_an, hg₀_eq⟩ :=
    (analyticOnNhd_toFunC f).exists_eq_prod_pow_smul ({0} : Finset ℂ) (fun _ ↦ m)
      (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact hle)
  let g : HolomorphicOnDisc := ofHolomorphicOn g₀ hg₀_an.differentiableOn
  refine ⟨g, ?_, fun z hz ↦ ?_⟩
  · intro hg0
    have hg0' : g₀ 0 = 0 := by simpa [g, zero_mem_unitDisc] using hg0
    have hmem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hg₀_at : AnalyticAt ℂ g₀ 0 := hg₀_an 0 hmem
    have hpow : analyticOrderAt (fun z : ℂ ↦ z ^ m) 0 = m := by
      have hpow' := analyticOrderAt_pow (f := fun z : ℂ ↦ z) (z₀ := (0 : ℂ)) analyticAt_id m
      have hid_pow : ((fun z : ℂ ↦ z) ^ m) = fun z ↦ z ^ m := rfl
      have hid_ord : analyticOrderAt (fun z : ℂ ↦ z) (0 : ℂ) = 1 := analyticOrderAt_id
      rw [hid_pow, hid_ord, nsmul_one] at hpow'
      exact hpow'
    have hfac : ∀ z : ℂ, toFunC f z = (z - 0) ^ m * g₀ z := fun z ↦ by
      simpa [Finset.prod_singleton] using hg₀_eq z
    have hf_ord : analyticOrderAt (toFunC f) 0 =
        analyticOrderAt (fun z : ℂ ↦ z ^ m) 0 + analyticOrderAt g₀ 0 := by
      have hfeq : toFunC f = (fun z : ℂ ↦ z ^ m) * g₀ := funext fun z ↦ by simpa using hfac z
      rw [hfeq]
      exact analyticOrderAt_mul (by fun_prop) hg₀_at
    have hg_ord_pos : (0 : ℕ∞) < analyticOrderAt g₀ 0 :=
      pos_iff_ne_zero.mpr (hg₀_at.analyticOrderAt_ne_zero.mpr hg0')
    have hm_lt : (m : ℕ∞) < analyticOrderAt (toFunC f) 0 := by
      rw [hf_ord, hpow]
      calc (m : ℕ∞) = (m : ℕ∞) + 0 := (add_zero _).symm
        _ < (m : ℕ∞) + analyticOrderAt g₀ 0 :=
          (ENat.add_lt_add_iff_left (ENat.natCast_ne_top m)).mpr hg_ord_pos
    exact hm_lt.ne (natCast_zeroMultiplicityAtOrigin hf)
  · have hfg := hg₀_eq z
    simp only [Finset.prod_singleton, sub_zero, smul_eq_mul] at hfg
    rw [hfg, toFunC_ofHolomorphicOn _ _ hz]

/-- The radial maximum modulus $M(f, r) = \sup_{|z| = r} |f(z)|$ for $f \in H(\mathbb{D})$ and
$r \in [0, 1)$. -/
noncomputable def maxModulus (f : HolomorphicOnDisc) (r : ℝ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖toFunC f z‖) '' sphere (0 : ℂ) r)

/-- Definitional unfolding of `maxModulus`. -/
theorem maxModulus_def (f : HolomorphicOnDisc) (r : ℝ) :
    maxModulus f r = sSup ((fun z : ℂ ↦ ‖toFunC f z‖) '' sphere (0 : ℂ) r) := rfl

/-- At radius $0$, `maxModulus f 0 = ‖toFunC f 0‖`. -/
@[simp, grind =]
theorem maxModulus_zero (f : HolomorphicOnDisc) : maxModulus f 0 = ‖toFunC f 0‖ := by
  simp [maxModulus]

private lemma bddAbove_norm_sphere_toFunC (f : HolomorphicOnDisc) {r : ℝ} (hr1 : r < 1) :
    BddAbove ((fun z : ℂ ↦ ‖toFunC f z‖) '' sphere (0 : ℂ) r) := by
  have hsub : sphere (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by
    simpa [mem_sphere_zero_iff_norm.mp hz] using hr1
  exact (isCompact_sphere (0 : ℂ) r).bddAbove_image
    ((continuousOn_toFunC f).mono hsub).norm

/-- On any circle of radius $0 \le r < 1$, `maxModulus f r` is nonnegative. -/
theorem maxModulus_nonneg (f : HolomorphicOnDisc) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ maxModulus f r := by
  obtain ⟨z, hz⟩ := NormedSpace.sphere_nonempty (x := (0 : ℂ)).mpr hr0
  exact (norm_nonneg (toFunC f z)).trans
    (le_csSup (bddAbove_norm_sphere_toFunC f hr1) ⟨z, hz, rfl⟩)

/-- Pointwise bound `‖toFunC f z‖ ≤ maxModulus f ‖z‖` for all `z` with `‖z‖ < 1`. -/
theorem norm_le_maxModulus (f : HolomorphicOnDisc) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖toFunC f z‖ ≤ maxModulus f ‖z‖ :=
  le_csSup (bddAbove_norm_sphere_toFunC f hz) ⟨z, mem_sphere_zero_iff_norm.mpr rfl, rfl⟩

/-- Compactness attainment: for `0 ≤ r < 1`, there exists `z ∈ sphere 0 r` with
`‖toFunC f z‖ = maxModulus f r`. -/
theorem exists_mem_sphere_norm_eq_maxModulus (f : HolomorphicOnDisc) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) : ∃ z ∈ sphere (0 : ℂ) r, ‖toFunC f z‖ = maxModulus f r := by
  have hsub : sphere (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by
    simpa [mem_sphere_zero_iff_norm.mp hz] using hr1
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hr0) ((continuousOn_toFunC f).mono hsub).norm
  refine ⟨z₀, hz₀, le_antisymm (le_csSup (bddAbove_norm_sphere_toFunC f hr1) ⟨z₀, hz₀, rfl⟩) ?_⟩
  exact csSup_le ((NormedSpace.sphere_nonempty.mpr hr0).image _) fun _ ⟨z, hz, hzr⟩ ↦
    hzr ▸ isMaxOn_iff.mp hmax z hz

/-- Least-upper-bound characterization of `maxModulus f r` for `0 ≤ r < 1`. -/
theorem maxModulus_le_iff (f : HolomorphicOnDisc) {r M : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    maxModulus f r ≤ M ↔ ∀ z : ℂ, ‖z‖ = r → ‖toFunC f z‖ ≤ M := by
  rw [maxModulus_def, csSup_le_iff (bddAbove_norm_sphere_toFunC f hr1)
    ((NormedSpace.sphere_nonempty.mpr hr0).image _)]
  simp

/-- Maximum modulus bound on closed subdiscs: if `‖z‖ ≤ r < 1`, then
`‖toFunC f z‖ ≤ maxModulus f r`. -/
theorem norm_le_maxModulus_of_norm_le (f : HolomorphicOnDisc) {z : ℂ} {r : ℝ}
    (hzr : ‖z‖ ≤ r) (hr1 : r < 1) : ‖toFunC f z‖ ≤ maxModulus f r := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hzr
  rcases hr0.eq_or_lt with rfl | hr_pos
  · have hz0 : z = 0 := norm_le_zero_iff.mp hzr
    subst hz0
    simp
  · have hcl : closure (ball (0 : ℂ) r) = closedBall (0 : ℂ) r := closure_ball 0 hr_pos.ne'
    have hcb : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 :=
      closedBall_subset_ball hr1
    have hd : DiffContOnCl ℂ (toFunC f) (ball (0 : ℂ) r) :=
      ⟨(differentiableOn_toFunC f).mono (ball_subset_ball hr1.le),
        hcl ▸ (continuousOn_toFunC f).mono hcb⟩
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun w hw ↦ ?_)
      (hcl ▸ mem_closedBall_zero_iff.mpr hzr)
    rw [frontier_ball 0 hr_pos.ne'] at hw
    exact le_csSup (bddAbove_norm_sphere_toFunC f hr1) ⟨w, hw, rfl⟩

/-- **Maximum Modulus Principle** (radial monotonicity): `r ↦ maxModulus f r` is nondecreasing on
$[0, 1)$. -/
theorem maxModulus_mono (f : HolomorphicOnDisc) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂)
    (hr₂ : r₂ < 1) : maxModulus f r₁ ≤ maxModulus f r₂ :=
  (maxModulus_le_iff f hr₁ (hr₁₂.trans_lt hr₂)).mpr fun _ hz ↦
    norm_le_maxModulus_of_norm_le f (hz.le.trans hr₁₂) hr₂

/-- Scalar homogeneity of `maxModulus` for `0 ≤ r < 1`. -/
theorem maxModulus_smul (c : ℂ) (f : HolomorphicOnDisc) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    maxModulus (c • f) r = ‖c‖ * maxModulus f r := by
  apply le_antisymm
  · refine (maxModulus_le_iff (c • f) hr0 hr1).mpr fun z hz ↦ ?_
    rw [toFunC_smul, norm_mul]
    have hz1 : ‖z‖ < 1 := hz.symm ▸ hr1
    exact mul_le_mul_of_nonneg_left (hz ▸ norm_le_maxModulus f hz1) (norm_nonneg c)
  · obtain ⟨z, hz, hmax⟩ := exists_mem_sphere_norm_eq_maxModulus f hr0 hr1
    rw [← hmax, ← norm_mul, ← toFunC_smul]
    have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    exact hzn ▸ norm_le_maxModulus (c • f) (hzn.symm ▸ hr1)

/-- Subadditivity of `maxModulus` for `0 ≤ r < 1`. -/
theorem maxModulus_add_le (f g : HolomorphicOnDisc) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    maxModulus (f + g) r ≤ maxModulus f r + maxModulus g r := by
  refine (maxModulus_le_iff (f + g) hr0 hr1).mpr fun z hz ↦ ?_
  have hz1 : ‖z‖ < 1 := hz.symm ▸ hr1
  calc ‖toFunC (f + g) z‖ = ‖toFunC f z + toFunC g z‖ := by rw [toFunC_add]
    _ ≤ ‖toFunC f z‖ + ‖toFunC g z‖ := norm_add_le _ _
    _ ≤ maxModulus f r + maxModulus g r :=
        add_le_add (hz ▸ norm_le_maxModulus f hz1) (hz ▸ norm_le_maxModulus g hz1)

end TaylorPolynomialsAndMaxModulus


end Papers.arxiv_2409_11371
