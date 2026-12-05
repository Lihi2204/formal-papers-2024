module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Hindov, Shahaf Nitzan, Jan-Fredrik
   Olsen, Eskil Rydhe, "A sharp higher order Sobolev embedding", arXiv:2411.10201v1,
   https://arxiv.org/abs/2411.10201v1, DOI: https://doi.org/10.1112/mtk.70012. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Zero
import PaperLib.Analysis.Sobolev.ContinuousBoundary
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Zero-Boundary One-Dimensional Sobolev Spaces and the Landau Kernel

This module connects the canonical zero-boundary Sobolev carrier `TauCeti.Wkp0` on the open unit
interval `(-1, 1)` to the classical function-space description of $W^{k,p}_0(-1, 1)$ on `ℝ` used in
Raul Hindov, Shahaf Nitzan, Jan-Fredrik Olsen, and Eskil Rydhe, *A sharp higher order Sobolev
embedding* (`arXiv:2411.10201v1`), and constructs the extremal Landau kernels $L_k(x) = (1 - x^2)^k$
inside $W^{k,2}_0(-1, 1)$. All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_10201.unitIntervalIoo`, `Papers.arxiv_2411_10201.Wkp0UnitInterval`:
  the open interval `(-1, 1)` and its canonical zero-boundary Sobolev space $W^{k,p}_0(-1, 1)$.
* `Papers.arxiv_2411_10201.iteratedGradientScalar`,
  `Papers.arxiv_2411_10201.weakDerivFun`: scalar extraction of the top-order weak derivative on
  `(-1, 1)` extended by zero to `ℝ`, together with $L^2$ norm identities, test-function agreement,
  and orthogonality against polynomials of degree strictly less than $k$.
* `Papers.arxiv_2411_10201.sobolevRep`: canonical $C^{k-1}(\mathbb{R})$ representative obtained
  by $k$-fold integration from `-1`, vanishing outside `(-1, 1)` with boundary values
  $f^{(j)}(\pm 1) = 0$ for $0 \le j < k$.
* `Papers.arxiv_2411_10201.MemWkp0UnitInterval`,
  `Papers.arxiv_2411_10201.memWkp0UnitInterval_iff_exists_wkp0`: exact equivalence between
  `TauCeti.Wkp0` on `(-1, 1)` and functions supported in `[-1, 1]` with $C^{k-1}$ regularity,
  absolutely continuous $(k-1)$-st derivative on `[-1, 1]`, and $k$-th derivative in
  $L^p(\mathbb{R})$.
* `Papers.arxiv_2411_10201.landauKernel`, `Papers.arxiv_2411_10201.landauKernelExt`,
  `Papers.arxiv_2411_10201.landauKernelWkp0`,
  `Papers.arxiv_2411_10201.wkp0Submodule_zero_eq_top`: the Landau kernel $(1 - x^2)^k$ and its
  canonical realization in $W^{k,2}_0(-1, 1)$.

## Source correspondence

* Section 1 (`main.tex` lines 82–97): boundary conditions $f^{(j)}(\pm 1) = 0$ for $0 \le j < k$
  and the Landau kernel $L_k(x) = (1 - x^2)^k$.
* Section 2 preamble (`main.tex` lines 138–145): function-space definition of $W^{k,p}_0(-1, 1)$,
  iterated primitive representation from `-1`, absolute continuity of lower derivatives, and the
  seminorm $\|f^{(k)}\|_{L^p(-1, 1)}$.
-/

public section

namespace Papers.arxiv_2411_10201

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace LineDeriv Topology

/-! ### 1. Canonical Sobolev Carrier and Scalar Weak Derivative -/

/-- The open interval `(-1, 1)` as an open subset of `ℝ`. -/
def unitIntervalIoo : TopologicalSpace.Opens ℝ :=
  ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩

theorem unitIntervalIoo_def :
    unitIntervalIoo = ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ := by rfl

@[simp]
theorem coe_unitIntervalIoo :
    (unitIntervalIoo : Set ℝ) = Set.Ioo (-1 : ℝ) 1 := by rfl

private lemma ae_unitIntervalIoo_iff {P : ℝ → Prop} :
    (∀ᵐ x ∂volume.restrict (unitIntervalIoo : Set ℝ), P x) ↔
      ∀ᵐ x ∂volume, x ∈ Set.Ioo (-1 : ℝ) 1 → P x := by
  rw [coe_unitIntervalIoo, ae_restrict_iff' measurableSet_Ioo]

private lemma measure_unitIntervalIoo_univ :
    (volume.restrict (unitIntervalIoo : Set ℝ)) Set.univ = 2 := by
  rw [coe_unitIntervalIoo, Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num

private local instance instIsFiniteMeasureUnitIntervalIoo :
    IsFiniteMeasure (volume.restrict (unitIntervalIoo : Set ℝ)) := by
  rw [coe_unitIntervalIoo]; infer_instance

private lemma tsupport_iteratedDeriv_subset :
    ∀ (m : ℕ) (f : ℝ → ℝ), tsupport (iteratedDeriv m f) ⊆ tsupport f
  | 0, _ => by simp
  | m + 1, f => by
      rw [iteratedDeriv_succ]
      exact tsupport_deriv_subset.trans (tsupport_iteratedDeriv_subset m f)

private lemma contDiff_infty_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ m : ℕ, ContDiff ℝ ∞ (iteratedDeriv m f)
  | 0 => by simpa using hf
  | m + 1 => by
      rw [iteratedDeriv_succ]
      exact ((contDiff_succ_iff_deriv (n := (⊤ : ℕ∞))).mp
        (by simpa using contDiff_infty_iteratedDeriv hf m)).2.2

/-- The canonical zero-boundary Sobolev space $W^{k,p}_0(-1, 1)$ with respect to Lebesgue
measure. -/
abbrev Wkp0UnitInterval (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) : Type :=
  TauCeti.Wkp0 MeasureTheory.volume unitIntervalIoo p k

private noncomputable def evalOneLIE (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (ℝ →L[ℝ] F) ≃ₗᵢ[ℝ] F where
  toFun A := A 1
  invFun v := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by ext; simp
  right_inv v := by change ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 1 = v; simp
  norm_map' A := by
    change ‖A 1‖ = ‖A‖
    refine le_antisymm (by simpa using A.le_opNorm 1)
      (ContinuousLinearMap.opNorm_le_bound A (norm_nonneg _) fun x ↦ ?_)
    rw [show A x = x • A 1 by simpa using A.map_smul x (1 : ℝ), norm_smul, mul_comm]

/-- Linear isometric identification of the nested one-dimensional iterated-gradient space
`TauCeti.IteratedGradient ℝ j` with `ℝ` via repeated evaluation in direction `1`. -/
noncomputable def iteratedGradientScalar :
    (j : ℕ) → TauCeti.IteratedGradient ℝ j ≃ₗᵢ[ℝ] ℝ
  | 0 => LinearIsometryEquiv.refl ℝ ℝ
  | j + 1 => (evalOneLIE (TauCeti.IteratedGradient ℝ j)).trans (iteratedGradientScalar j)

theorem iteratedGradientScalar_zero_def :
    iteratedGradientScalar 0 = LinearIsometryEquiv.refl ℝ ℝ := by rfl

theorem iteratedGradientScalar_zero_apply (x : TauCeti.IteratedGradient ℝ 0) :
    iteratedGradientScalar 0 x = x := by rfl

theorem iteratedGradientScalar_succ_apply (j : ℕ) (A : TauCeti.IteratedGradient ℝ (j + 1)) :
    iteratedGradientScalar (j + 1) A = iteratedGradientScalar j (A 1) := by rfl

private lemma iteratedGradientScalar_zero_symm_apply (s : ℝ) :
    (iteratedGradientScalar 0).symm s = s := rfl

private lemma iteratedGradientScalar_symm_succ_apply_one (j : ℕ) (s : ℝ) :
    (iteratedGradientScalar (j + 1)).symm s 1 = (iteratedGradientScalar j).symm s := by
  change (1 : ℝ) • (iteratedGradientScalar j).symm s = _; simp

private lemma lie_fderiv_apply_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : F ≃ₗᵢ[ℝ] ℝ) (g : ℝ → F) (x : ℝ) :
    e (fderiv ℝ g x 1) = deriv (fun y ↦ e (g y)) x := by
  by_cases hg : DifferentiableAt ℝ g x
  · exact ((e.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp x
      hg.hasFDerivAt).hasDerivAt).deriv.symm
  · have hng : ¬ DifferentiableAt ℝ (fun y ↦ e (g y)) x := fun h ↦
      hg (by simpa [Function.comp_def] using
        e.symm.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp x h)
    rw [fderiv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hng]; simp

private lemma iteratedGradientScalar_iteratedGradientChain (f : ℝ → ℝ) :
    ∀ (j : ℕ) (x : ℝ),
      iteratedGradientScalar j (TauCeti.iteratedGradientChain f j x) =
        iteratedDeriv (j + 1) f x
  | 0, x => by
      rw [TauCeti.iteratedGradientChain_zero, iteratedGradientScalar_zero_apply, iteratedDeriv_one]
      have h1 : inner ℝ (gradient f x) (1 : ℝ) = gradient f x := by simp
      rw [← h1]
      exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℝ) (x := (1 : ℝ)) (y := fderiv ℝ f x)
  | j + 1, x => by
      rw [TauCeti.iteratedGradientChain_succ, iteratedGradientScalar_succ_apply,
        lie_fderiv_apply_one (iteratedGradientScalar j),
        funext (iteratedGradientScalar_iteratedGradientChain f j), ← iteratedDeriv_succ]

/-- Pointwise representative on `ℝ` of the $k$-th weak derivative of `u ∈ W^{k,p}_0(-1, 1)`,
defined on `(-1, 1)` from the Sobolev value (`k = 0`) or top iterated weak gradient (`k ≥ 1`) and
extended by zero outside `(-1, 1)`. -/
noncomputable def weakDerivFun (k : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp0UnitInterval p k) : ℝ → ℝ :=
  match k, u with
  | 0, u =>
      Set.indicator (Set.Ioo (-1 : ℝ) 1)
        (TauCeti.Wkp.value 0 (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo p 0))
  | m + 1, u =>
      Set.indicator (Set.Ioo (-1 : ℝ) 1) fun x ↦
        iteratedGradientScalar m
          (TauCeti.Wkp.iteratedGradient m
            (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo p (m + 1)) x)

theorem weakDerivFun_zero_def {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Wkp0UnitInterval p 0) :
    weakDerivFun 0 u =
      Set.indicator (Set.Ioo (-1 : ℝ) 1)
        (TauCeti.Wkp.value 0 (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo p 0)) := by rfl

@[simp]
theorem weakDerivFun_zero_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Wkp0UnitInterval p 0) (x : ℝ) :
    weakDerivFun 0 u x =
      Set.indicator (Set.Ioo (-1 : ℝ) 1)
        (TauCeti.Wkp.value 0 (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo p 0)) x := by
  rfl

theorem weakDerivFun_succ_def (m : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp0UnitInterval p (m + 1)) :
    weakDerivFun (m + 1) u =
      Set.indicator (Set.Ioo (-1 : ℝ) 1) fun x ↦
        iteratedGradientScalar m
          (TauCeti.Wkp.iteratedGradient m
            (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo p (m + 1)) x) := by rfl

@[simp]
theorem weakDerivFun_succ_apply (m : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp0UnitInterval p (m + 1)) (x : ℝ) :
    weakDerivFun (m + 1) u x =
      Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun y ↦
        iteratedGradientScalar m
          (TauCeti.Wkp.iteratedGradient m
            (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo p (m + 1)) y)) x := by rfl

/-- `weakDerivFun` vanishes identically outside `(-1, 1)`. -/
theorem weakDerivFun_eq_zero_of_notMem_Ioo {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Wkp0UnitInterval p k} {x : ℝ} (hx : x ∉ Set.Ioo (-1 : ℝ) 1) :
    weakDerivFun k u x = 0 := by
  rcases k with _ | m
  · rw [weakDerivFun_zero_apply]; exact Set.indicator_of_notMem hx _
  · rw [weakDerivFun_succ_apply]; exact Set.indicator_of_notMem hx _

private lemma indicator_Ioo_weakDerivFun {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp0UnitInterval p k) :
    Set.indicator (Set.Ioo (-1 : ℝ) 1) (weakDerivFun k u) = weakDerivFun k u := by
  ext x
  by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx, weakDerivFun_eq_zero_of_notMem_Ioo hx]

/-- The zero-extended $k$-th weak derivative belongs to $L^p(\mathbb{R})$. -/
theorem memLp_weakDerivFun {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Wkp0UnitInterval p k) :
    MeasureTheory.MemLp (weakDerivFun k u) p MeasureTheory.volume := by
  rcases k with _ | m
  · rw [weakDerivFun_zero_def, memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
    exact Lp.memLp (TauCeti.Wkp.value 0 (u : TauCeti.Wkp volume unitIntervalIoo p 0))
  · rw [weakDerivFun_succ_def, memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
    exact (iteratedGradientScalar m).toLinearIsometry.toContinuousLinearMap.comp_memLp'
      (Lp.memLp (TauCeti.Wkp.iteratedGradient m
        (u : TauCeti.Wkp volume unitIntervalIoo p (m + 1))))

private lemma memLp_weakDerivFun_restrict {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp0UnitInterval p k) :
    MeasureTheory.MemLp (weakDerivFun k u) p
      (MeasureTheory.volume.restrict (unitIntervalIoo : Set ℝ)) :=
  (memLp_weakDerivFun u).restrict (unitIntervalIoo : Set ℝ)

/-- Because `weakDerivFun k u` is supported in `(-1, 1)` and `1 ≤ p`, it is integrable on `ℝ`. -/
theorem integrable_weakDerivFun {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Wkp0UnitInterval p k) :
    MeasureTheory.Integrable (weakDerivFun k u) MeasureTheory.volume := by
  rw [← indicator_Ioo_weakDerivFun u, integrable_indicator_iff measurableSet_Ioo,
    ← coe_unitIntervalIoo]
  exact (memLp_weakDerivFun_restrict u).integrable Fact.out

/-- `weakDerivFun k u` is interval-integrable on every compact interval `[a, b]`. -/
theorem intervalIntegrable_weakDerivFun {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp0UnitInterval p k) (a b : ℝ) :
    IntervalIntegrable (weakDerivFun k u) MeasureTheory.volume a b :=
  (integrable_weakDerivFun u).intervalIntegrable

private lemma weakDerivFun_add_ae {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : Wkp0UnitInterval p k) :
    weakDerivFun k (u + v) =ᵐ[MeasureTheory.volume] weakDerivFun k u + weakDerivFun k v := by
  rcases k with _ | m
  · have hadd : TauCeti.Wkp.value 0 ((u + v : Wkp0UnitInterval p 0) :
        TauCeti.Wkp volume unitIntervalIoo p 0) =
      TauCeti.Wkp.value 0 (u : TauCeti.Wkp volume unitIntervalIoo p 0) +
        TauCeti.Wkp.value 0 (v : TauCeti.Wkp volume unitIntervalIoo p 0) := by
      rw [Submodule.coe_add, TauCeti.Wkp.value_add]
    filter_upwards [ae_unitIntervalIoo_iff.mp (Lp.coeFn_add
      (TauCeti.Wkp.value 0 (u : TauCeti.Wkp volume unitIntervalIoo p 0))
      (TauCeti.Wkp.value 0 (v : TauCeti.Wkp volume unitIntervalIoo p 0)))] with x hx
    by_cases h : x ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Pi.add_apply, weakDerivFun_zero_apply, weakDerivFun_zero_apply, weakDerivFun_zero_apply,
        Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h, hadd]
      exact hx h
    · simp [h]
  · have hadd : TauCeti.Wkp.iteratedGradient m ((u + v : Wkp0UnitInterval p (m + 1)) :
        TauCeti.Wkp volume unitIntervalIoo p (m + 1)) =
      TauCeti.Wkp.iteratedGradient m (u : TauCeti.Wkp volume unitIntervalIoo p (m + 1)) +
        TauCeti.Wkp.iteratedGradient m (v : TauCeti.Wkp volume unitIntervalIoo p (m + 1)) := by
      simp [Submodule.coe_add, ← TauCeti.Wkp.iteratedGradientL_apply]
    filter_upwards [ae_unitIntervalIoo_iff.mp (Lp.coeFn_add
      (TauCeti.Wkp.iteratedGradient m (u : TauCeti.Wkp volume unitIntervalIoo p (m + 1)))
      (TauCeti.Wkp.iteratedGradient m (v : TauCeti.Wkp volume unitIntervalIoo p (m + 1))))]
      with x hx
    by_cases h : x ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Pi.add_apply, weakDerivFun_succ_apply, weakDerivFun_succ_apply, weakDerivFun_succ_apply,
        Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h, hadd, hx h,
        Pi.add_apply, map_add]
    · simp [h]

private lemma weakDerivFun_smul_ae {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : ℝ) (u : Wkp0UnitInterval p k) :
    weakDerivFun k (c • u) =ᵐ[MeasureTheory.volume] c • weakDerivFun k u := by
  rcases k with _ | m
  · have hsmul : TauCeti.Wkp.value 0 ((c • u : Wkp0UnitInterval p 0) :
        TauCeti.Wkp volume unitIntervalIoo p 0) =
      c • TauCeti.Wkp.value 0 (u : TauCeti.Wkp volume unitIntervalIoo p 0) := by
      rw [Submodule.coe_smul_of_tower, TauCeti.Wkp.value_smul]
    filter_upwards [ae_unitIntervalIoo_iff.mp (Lp.coeFn_smul c
      (TauCeti.Wkp.value 0 (u : TauCeti.Wkp volume unitIntervalIoo p 0)))] with x hx
    by_cases h : x ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Pi.smul_apply, weakDerivFun_zero_apply, weakDerivFun_zero_apply, Set.indicator_of_mem h,
        Set.indicator_of_mem h, hsmul]
      exact hx h
    · simp [h]
  · have hsmul : TauCeti.Wkp.iteratedGradient m ((c • u : Wkp0UnitInterval p (m + 1)) :
        TauCeti.Wkp volume unitIntervalIoo p (m + 1)) =
      c • TauCeti.Wkp.iteratedGradient m (u : TauCeti.Wkp volume unitIntervalIoo p (m + 1)) := by
      simp [← TauCeti.Wkp.iteratedGradientL_apply]
    filter_upwards [ae_unitIntervalIoo_iff.mp (Lp.coeFn_smul c
      (TauCeti.Wkp.iteratedGradient m (u : TauCeti.Wkp volume unitIntervalIoo p (m + 1))))]
      with x hx
    by_cases h : x ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Pi.smul_apply, weakDerivFun_succ_apply, weakDerivFun_succ_apply, Set.indicator_of_mem h,
        Set.indicator_of_mem h, hsmul, hx h, Pi.smul_apply, map_smul]
    · simp [h]

private lemma integral_norm_weakDerivFun_le {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp0UnitInterval p k) :
    (∫ x : ℝ, ‖weakDerivFun k u x‖) ≤ 2 * ‖u‖ := by
  have hind : (fun x : ℝ ↦ ‖weakDerivFun k u x‖) =
      Set.indicator (unitIntervalIoo : Set ℝ) (fun x ↦ ‖weakDerivFun k u x‖) := by
    ext x; rw [coe_unitIntervalIoo]
    by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1 <;>
      simp [hx, weakDerivFun_eq_zero_of_notMem_Ioo (u := u)]
  rw [hind, integral_indicator unitIntervalIoo.isOpen.measurableSet]
  let μ := volume.restrict (unitIntervalIoo : Set ℝ)
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hmeas := (memLp_weakDerivFun_restrict u).aestronglyMeasurable
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) hp1 hmeas
  have hpow_le : μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≤ 2 := by
    rw [show μ Set.univ = 2 from measure_unitIntervalIoo_univ]
    simp only [ENNReal.toReal_one, div_one]
    exact (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
      (sub_le_self _ (by positivity))).trans_eq (ENNReal.rpow_one 2)
  have hnorm_p : (eLpNorm (weakDerivFun k u) p μ).toReal ≤ ‖u‖ := by
    rcases k with _ | m
    · rw [show eLpNorm (weakDerivFun 0 u) p μ =
          ‖TauCeti.Wkp.value 0 (u : TauCeti.Wkp volume unitIntervalIoo p 0)‖ₑ by
        rw [Lp.eNorm_def]
        exact eLpNorm_congr_ae (ae_unitIntervalIoo_iff.mpr
          (.of_forall fun _ hx ↦ Set.indicator_of_mem hx _)), toReal_eNorm]
      exact TauCeti.Wkp.norm_value_le 0 (u : TauCeti.Wkp volume unitIntervalIoo p 0)
    · rw [show eLpNorm (weakDerivFun (m + 1) u) p μ =
          ‖TauCeti.Wkp.iteratedGradient m
            (u : TauCeti.Wkp volume unitIntervalIoo p (m + 1))‖ₑ by
        rw [Lp.eNorm_def]
        exact eLpNorm_congr_norm_ae hmeas (Lp.memLp _).aestronglyMeasurable
          (ae_unitIntervalIoo_iff.mpr (.of_forall fun x hx ↦ by
            rw [weakDerivFun_succ_apply, Set.indicator_of_mem hx, LinearIsometryEquiv.norm_map])),
        toReal_eNorm]
      exact TauCeti.Wkp.norm_iteratedGradient_le m
        (u : TauCeti.Wkp volume unitIntervalIoo p (m + 1))
  have hint_μ : Integrable (weakDerivFun k u) μ := (memLp_weakDerivFun_restrict u).integrable hp1
  rw [show ∫ x, ‖weakDerivFun k u x‖ ∂μ = (eLpNorm (weakDerivFun k u) 1 μ).toReal by
    rw [eLpNorm_one_eq_lintegral_eNorm hmeas, ← ofReal_integral_norm_eq_lintegral_eNorm hint_μ,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]]
  calc (eLpNorm (weakDerivFun k u) 1 μ).toReal
      ≤ (eLpNorm (weakDerivFun k u) p μ * 2).toReal :=
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top (memLp_weakDerivFun_restrict u).eLpNorm_lt_top.ne (by norm_num))
          (he.trans (by gcongr))
    _ = 2 * (eLpNorm (weakDerivFun k u) p μ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, mul_comm]
    _ ≤ 2 * ‖u‖ := mul_le_mul_of_nonneg_left hnorm_p (by norm_num)

/-- Successor-indexed $L^2$ norm identity for `weakDerivFun (m + 1) u` on `(-1, 1)`. -/
theorem integral_weakDerivFun_succ_sq (m : ℕ) (u : Wkp0UnitInterval 2 (m + 1)) :
    (∫ x in (-1 : ℝ)..1, (weakDerivFun (m + 1) u x) ^ 2) =
      ‖TauCeti.Wkp.iteratedGradient m
        (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 (m + 1))‖ ^ 2 := by
  let g := TauCeti.Wkp.iteratedGradient m
    (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 (m + 1))
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← coe_unitIntervalIoo,
    ← Lp.integral_norm_sq_eq_norm_sq g]
  refine setIntegral_congr_fun unitIntervalIoo.isOpen.measurableSet fun x hx ↦ ?_
  have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := coe_unitIntervalIoo ▸ hx
  rw [weakDerivFun_succ_apply, Set.indicator_of_mem hx', ← sq_abs, ← Real.norm_eq_abs,
    LinearIsometryEquiv.norm_map]

/-- For $p = 2$ and $k \ge 1$, the $L^2$ integral of $(u^{(k)})^2$ over `(-1, 1)` equals the
squared norm of the top iterated weak gradient of `u`. -/
theorem integral_weakDerivFun_sq {k : ℕ} (hk : 1 ≤ k) (u : Wkp0UnitInterval 2 k) :
    (∫ x in (-1 : ℝ)..1, (weakDerivFun k u x) ^ 2) =
      ‖TauCeti.Wkp.iteratedGradient (k - 1)
        ((Nat.sub_add_cancel hk).symm ▸
          (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 k))‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact integral_weakDerivFun_succ_sq m u

/-- Successor-indexed square-root form of `integral_weakDerivFun_succ_sq`. -/
theorem sqrt_integral_weakDerivFun_succ_sq (m : ℕ) (u : Wkp0UnitInterval 2 (m + 1)) :
    Real.sqrt (∫ x in (-1 : ℝ)..1, (weakDerivFun (m + 1) u x) ^ 2) =
      ‖TauCeti.Wkp.iteratedGradient m
        (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 (m + 1))‖ := by
  rw [integral_weakDerivFun_succ_sq m u, Real.sqrt_sq (norm_nonneg _)]

/-- Square-root form of `integral_weakDerivFun_sq` for $p = 2$ and $k \ge 1$. -/
theorem sqrt_integral_weakDerivFun_sq {k : ℕ} (hk : 1 ≤ k) (u : Wkp0UnitInterval 2 k) :
    Real.sqrt (∫ x in (-1 : ℝ)..1, (weakDerivFun k u x) ^ 2) =
      ‖TauCeti.Wkp.iteratedGradient (k - 1)
        ((Nat.sub_add_cancel hk).symm ▸
          (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 k))‖ := by
  rw [integral_weakDerivFun_sq hk u, Real.sqrt_sq (norm_nonneg _)]

/-- On an embedded compactly supported smooth test function $\varphi \in \mathcal{D}(-1, 1)$,
`weakDerivFun k` agrees almost everywhere on `ℝ` with the classical $k$-th derivative
`iteratedDeriv k φ`. -/
theorem weakDerivFun_ofTestFunctionₗ {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ)
    (φ : 𝓓(unitIntervalIoo, ℝ)) :
    weakDerivFun k (TauCeti.Wkp0.ofTestFunctionₗ (mu := MeasureTheory.volume) (p := p) k φ) =ᵐ[
      MeasureTheory.volume] iteratedDeriv k (φ : ℝ → ℝ) := by
  rcases k with _ | m
  · have hval : TauCeti.Wkp.value 0
        ((TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (p := p) 0 φ : Wkp0UnitInterval p 0) :
          TauCeti.Wkp volume unitIntervalIoo p 0) = TauCeti.testFunctionLp p φ := by
      rw [TauCeti.Wkp0.coe_ofTestFunctionₗ, TauCeti.Wkp.value_ofTestFunctionₗ]
    filter_upwards [ae_unitIntervalIoo_iff.mp (TauCeti.testFunctionLp_apply_ae (mu := volume) p φ)]
      with x hx
    rw [weakDerivFun_zero_apply, hval, iteratedDeriv_zero]
    by_cases hmem : x ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hmem, hx hmem]
    · rw [Set.indicator_of_notMem hmem]
      exact (image_eq_zero_of_notMem_tsupport fun hts ↦
        hmem (coe_unitIntervalIoo ▸ φ.tsupport_subset hts)).symm
  · have hgrad : TauCeti.Wkp.iteratedGradient m
        ((TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (p := p) (m + 1) φ :
          Wkp0UnitInterval p (m + 1)) :
          TauCeti.Wkp volume unitIntervalIoo p (m + 1)) =
        TauCeti.iteratedGradientTestFunctionLp p m φ := by
      rw [TauCeti.Wkp0.coe_ofTestFunctionₗ, TauCeti.Wkp.iteratedGradient_ofTestFunctionₗ]
    filter_upwards [ae_unitIntervalIoo_iff.mp
      (TauCeti.iteratedGradientTestFunctionLp_apply_ae (mu := volume) p m φ)] with x hx
    rw [weakDerivFun_succ_apply, hgrad]
    by_cases hmem : x ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hmem, hx hmem, TauCeti.iteratedGradientTestFunction_def,
        iteratedGradientScalar_iteratedGradientChain]
    · rw [Set.indicator_of_notMem hmem]
      exact (image_eq_zero_of_notMem_tsupport fun h ↦
        hmem (coe_unitIntervalIoo ▸ ((tsupport_iteratedDeriv_subset (m + 1) _).trans
          φ.tsupport_subset) h)).symm

private lemma integral_Ioo_poly_mul_iteratedDeriv_testFunction :
    ∀ (k : ℕ) {Q : Polynomial ℝ}, Q.degree < (k : WithBot ℕ) →
      ∀ (φ : 𝓓(unitIntervalIoo, ℝ)),
        (∫ y in (-1 : ℝ)..1, Q.eval y * iteratedDeriv k (φ : ℝ → ℝ) y) = 0
  | 0, Q, hQ, _ => by
      have hQ0 : Q = 0 := by
        by_contra hne
        have hlt : Q.natDegree < 0 := by
          rw [Polynomial.degree_eq_natDegree hne] at hQ
          exact_mod_cast hQ
        exact Nat.not_lt_zero _ hlt
      simp [hQ0]
  | m + 1, Q, hQ, φ => by
      let ψ : ℝ → ℝ := iteratedDeriv m (φ : ℝ → ℝ)
      have hψ : ContDiff ℝ ∞ ψ := contDiff_infty_iteratedDeriv φ.contDiff m
      have hψ_end : ∀ y ∉ Set.Ioo (-1 : ℝ) 1, ψ y = 0 := fun y hy ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦
          hy (coe_unitIntervalIoo ▸ ((tsupport_iteratedDeriv_subset m _).trans
            φ.tsupport_subset) hm)
      have hd : ∀ y : ℝ, HasDerivAt (fun t ↦ Q.eval t * ψ t)
          ((Polynomial.derivative Q).eval y * ψ y + Q.eval y * deriv ψ y) y :=
        fun y ↦ (Q.hasDerivAt y).mul ((hψ.differentiable (by simp) y).hasDerivAt)
      have hi1 : IntervalIntegrable (fun y ↦ (Polynomial.derivative Q).eval y * ψ y)
          volume (-1) 1 :=
        ((Polynomial.derivative Q).continuous.mul hψ.continuous).intervalIntegrable (-1) 1
      have hi2 : IntervalIntegrable (fun y ↦ Q.eval y * deriv ψ y) volume (-1) 1 :=
        (Q.continuous.mul (hψ.continuous_deriv (by simp))).intervalIntegrable (-1) 1
      have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
        (fun y _ ↦ hd y) (hi1.add hi2)
      rw [hψ_end 1 (by simp), hψ_end (-1) (by simp), mul_zero, mul_zero, sub_self,
        intervalIntegral.integral_add hi1 hi2] at hibp
      have hdeg' : (Polynomial.derivative Q).degree < (m : WithBot ℕ) := by
        rw [Polynomial.degree_lt_iff_coeff_zero] at hQ ⊢
        intro n hn; rw [Polynomial.coeff_derivative, hQ (n + 1) (by omega), zero_mul]
      have hih := integral_Ioo_poly_mul_iteratedDeriv_testFunction m hdeg' φ
      have hsucc : (fun y ↦ Q.eval y * iteratedDeriv (m + 1) (φ : ℝ → ℝ) y) =
          fun y ↦ Q.eval y * deriv ψ y := funext fun _ ↦ by rw [iteratedDeriv_succ]
      rw [hsucc]; linarith

/-- Every polynomial of degree strictly less than $k$ is orthogonal on `ℝ` to `weakDerivFun k u`
for any $u \in W^{k,p}_0(-1, 1)$. -/
theorem integral_poly_mul_weakDerivFun_eq_zero {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Q : Polynomial ℝ} (hQ : Q.degree < (k : WithBot ℕ)) (u : Wkp0UnitInterval p k) :
    (∫ y : ℝ, Q.eval y * weakDerivFun k u y) = 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) Q.continuous.continuousOn
  let M₀ : ℝ := max M 0
  have hpt : ∀ (v : Wkp0UnitInterval p k) (y : ℝ),
      ‖Q.eval y * weakDerivFun k v y‖ ≤ M₀ * ‖weakDerivFun k v y‖ := fun v y ↦ by
    by_cases hy : y ∈ Set.Ioo (-1 : ℝ) 1
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hM y (Set.Ioo_subset_Icc_self hy)).trans (le_max_left M 0)) (norm_nonneg _)
    · simp [weakDerivFun_eq_zero_of_notMem_Ioo (u := v) hy]
  have hint : ∀ v : Wkp0UnitInterval p k,
      Integrable (fun y : ℝ ↦ Q.eval y * weakDerivFun k v y) volume := fun v ↦
    ((integrable_weakDerivFun v).norm.const_mul M₀).mono'
      (Q.continuous.aestronglyMeasurable.mul (integrable_weakDerivFun v).aestronglyMeasurable)
      (.of_forall (hpt v))
  let Llin : Wkp0UnitInterval p k →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∫ y : ℝ, Q.eval y * weakDerivFun k v y
      map_add' := fun v₁ v₂ ↦ by
        have hae : (fun y ↦ Q.eval y * weakDerivFun k (v₁ + v₂) y) =ᵐ[volume]
            fun y ↦ Q.eval y * weakDerivFun k v₁ y + Q.eval y * weakDerivFun k v₂ y := by
          filter_upwards [weakDerivFun_add_ae v₁ v₂] with y hy; simp [hy, mul_add]
        rw [integral_congr_ae hae, integral_add (hint v₁) (hint v₂)]
      map_smul' := fun c v ↦ by
        have hae : (fun y ↦ Q.eval y * weakDerivFun k (c • v) y) =ᵐ[volume]
            fun y ↦ c * (Q.eval y * weakDerivFun k v y) := by
          filter_upwards [weakDerivFun_smul_ae c v] with y hy; simp [hy, mul_left_comm]
        simp [integral_congr_ae hae, integral_const_mul] }
  let L : Wkp0UnitInterval p k →L[ℝ] ℝ :=
    Llin.mkContinuous (2 * M₀) fun v ↦ by
      change ‖∫ y : ℝ, Q.eval y * weakDerivFun k v y‖ ≤ 2 * M₀ * ‖v‖
      calc ‖∫ y : ℝ, Q.eval y * weakDerivFun k v y‖
          ≤ ∫ y : ℝ, ‖Q.eval y * weakDerivFun k v y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y : ℝ, M₀ * ‖weakDerivFun k v y‖ :=
            integral_mono (hint v).norm ((integrable_weakDerivFun v).norm.const_mul M₀) (hpt v)
        _ = M₀ * ∫ y : ℝ, ‖weakDerivFun k v y‖ := integral_const_mul _ _
        _ ≤ M₀ * (2 * ‖v‖) :=
            mul_le_mul_of_nonneg_left (integral_norm_weakDerivFun_le v) (le_max_right M 0)
        _ = 2 * M₀ * ‖v‖ := by ring
  change L u = 0
  refine (TauCeti.Wkp0.denseRange_ofTestFunctionₗ
    (mu := volume) (Omega := unitIntervalIoo) (p := p) k).induction_on u
    (isClosed_eq L.continuous continuous_const) fun φ ↦ ?_
  change ∫ y : ℝ, Q.eval y * weakDerivFun k (TauCeti.Wkp0.ofTestFunctionₗ (p := p) k φ) y = 0
  have hae : (fun y : ℝ ↦
      Q.eval y * weakDerivFun k (TauCeti.Wkp0.ofTestFunctionₗ (p := p) k φ) y) =ᵐ[volume]
      Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun y ↦ Q.eval y * iteratedDeriv k (φ : ℝ → ℝ) y) := by
    filter_upwards [weakDerivFun_ofTestFunctionₗ (p := p) k φ] with y hy
    by_cases hmem : y ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hmem, hy]
    · rw [Set.indicator_of_notMem hmem,
        weakDerivFun_eq_zero_of_notMem_Ioo
          (u := TauCeti.Wkp0.ofTestFunctionₗ (p := p) k φ) hmem, mul_zero]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact integral_Ioo_poly_mul_iteratedDeriv_testFunction k hQ φ

/-- Monomial orthogonality: $\int_{-1}^1 y^m u^{(k)}(y)\,dy = 0$ for all $m < k$ and
$u \in W^{k,p}_0(-1, 1)$. -/
theorem integral_pow_mul_weakDerivFun_eq_zero {k m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hm : m < k) (u : Wkp0UnitInterval p k) :
    (∫ y in (-1 : ℝ)..1, y ^ m * weakDerivFun k u y) = 0 := by
  have hdeg : (Polynomial.X ^ m : Polynomial ℝ).degree < (k : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]; exact_mod_cast hm
  have h := integral_poly_mul_weakDerivFun_eq_zero hdeg u
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo, ← h]
  congr 1; ext y
  by_cases hy : y ∈ Set.Ioo (-1 : ℝ) 1
  · simp [Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem hy, weakDerivFun_eq_zero_of_notMem_Ioo (u := u) hy]

/-! ### 2. Canonical Continuous Representative `sobolevRep` -/

private noncomputable def iterPrim : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, g => g
  | m + 1, g => fun x ↦ ∫ t in (-1 : ℝ)..x, iterPrim m g t

@[simp]
private lemma iterPrim_zero (g : ℝ → ℝ) : iterPrim 0 g = g := rfl

@[simp]
private lemma iterPrim_succ (m : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    iterPrim (m + 1) g x = ∫ t in (-1 : ℝ)..x, iterPrim m g t := rfl

private lemma contDiff_iterPrim_succ {g : ℝ → ℝ} (hg : Integrable g volume) :
    ∀ r : ℕ, ContDiff ℝ (r : ℕ∞) (iterPrim (r + 1) g)
  | 0 => contDiff_zero.mpr
      (intervalIntegral.continuous_primitive (fun _ _ ↦ hg.intervalIntegrable) (-1))
  | r + 1 => by
      have ih := contDiff_iterPrim_succ hg r
      have hderiv : ∀ x : ℝ, HasDerivAt (iterPrim (r + 2) g) (iterPrim (r + 1) g x) x :=
        fun x ↦ (ih.continuous.integral_hasStrictDerivAt (-1) x).hasDerivAt
      rw [show (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = (r : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hderiv x).differentiableAt, by simp, ?_⟩
      rwa [show deriv (iterPrim (r + 2) g) = iterPrim (r + 1) g from
        funext fun x ↦ (hderiv x).deriv]

private lemma deriv_iterPrim_succ_succ {g : ℝ → ℝ} (hg : Integrable g volume) (r : ℕ) :
    deriv (iterPrim (r + 2) g) = iterPrim (r + 1) g :=
  funext fun x ↦ (((contDiff_iterPrim_succ hg r).continuous.integral_hasStrictDerivAt
    (-1) x).hasDerivAt).deriv

private lemma iteratedDeriv_iterPrim {g : ℝ → ℝ} (hg : Integrable g volume) :
    ∀ {k j : ℕ}, j < k → iteratedDeriv j (iterPrim k g) = iterPrim (k - j) g
  | _, 0, _ => by simp
  | k, j + 1, hj => by
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
      rw [iteratedDeriv_succ', deriv_iterPrim_succ_succ hg r,
        iteratedDeriv_iterPrim hg (by omega : j < r + 1)]
      congr 1; omega

private lemma iterPrim_succ_congr_ae {g₁ g₂ : ℝ → ℝ} (h : g₁ =ᵐ[volume] g₂) :
    ∀ m : ℕ, iterPrim (m + 1) g₁ = iterPrim (m + 1) g₂
  | 0 => funext fun x ↦ intervalIntegral.integral_congr_ae (h.mono fun _ ht _ ↦ ht)
  | m + 1 => funext fun x ↦ by rw [iterPrim_succ, iterPrim_succ, iterPrim_succ_congr_ae h m]

private lemma iterPrim_succ_add {g₁ g₂ : ℝ → ℝ} (hg₁ : Integrable g₁ volume)
    (hg₂ : Integrable g₂ volume) :
    ∀ m : ℕ, iterPrim (m + 1) (g₁ + g₂) = iterPrim (m + 1) g₁ + iterPrim (m + 1) g₂
  | 0 => funext fun _ ↦ intervalIntegral.integral_add hg₁.intervalIntegrable
      hg₂.intervalIntegrable
  | m + 1 => funext fun x ↦ by
      rw [iterPrim_succ, iterPrim_succ_add hg₁ hg₂ m, Pi.add_apply, iterPrim_succ, iterPrim_succ]
      exact intervalIntegral.integral_add
        ((contDiff_iterPrim_succ hg₁ m).continuous.intervalIntegrable (-1) x)
        ((contDiff_iterPrim_succ hg₂ m).continuous.intervalIntegrable (-1) x)

private lemma iterPrim_succ_smul (c : ℝ) (g : ℝ → ℝ) :
    ∀ m : ℕ, iterPrim (m + 1) (c • g) = c • iterPrim (m + 1) g
  | 0 => funext fun _ ↦ by simp [iterPrim_succ]
  | m + 1 => funext fun _ ↦ by
      rw [iterPrim_succ, iterPrim_succ_smul c g m, Pi.smul_apply, iterPrim_succ]; simp

private lemma norm_iterPrim_succ_le {g : ℝ → ℝ} (hg : Integrable g volume) :
    ∀ (m : ℕ) (x : ℝ), ‖iterPrim (m + 1) g x‖ ≤ (max 1 ‖x‖ + 1) ^ m * ∫ t : ℝ, ‖g t‖
  | 0, _ => by
      simp only [pow_zero, one_mul, iterPrim_succ, iterPrim_zero]
      exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
        (setIntegral_le_integral hg.norm (.of_forall fun _ ↦ norm_nonneg _))
  | m + 1, x => by
      rw [iterPrim_succ]
      let R : ℝ := max 1 ‖x‖ + 1
      have hR : 0 ≤ R := by dsimp [R]; positivity
      have hbound : ∀ t ∈ Set.uIoc (-1 : ℝ) x,
          ‖iterPrim (m + 1) g t‖ ≤ R ^ m * ∫ s : ℝ, ‖g s‖ := fun t ht ↦ by
        have ht_le : max 1 ‖t‖ + 1 ≤ R := by
          obtain ⟨h1, h2⟩ := Set.uIoc_subset_uIcc ht
          change max 1 |t| + 1 ≤ max 1 |x| + 1
          have habs : |t| ≤ max 1 |x| := abs_le.mpr
            ⟨(le_min (by linarith [le_max_left 1 |x|])
              (by linarith [le_max_right 1 |x|, neg_abs_le x])).trans h1,
              h2.trans (max_le (by linarith [le_max_left 1 |x|])
                (by linarith [le_max_right 1 |x|, le_abs_self x]))⟩
          linarith [max_le (le_max_left 1 |x|) habs]
        exact (norm_iterPrim_succ_le hg m t).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht_le m)
            (integral_nonneg fun _ ↦ norm_nonneg _))
      have hlen : |x - (-1)| ≤ R := by
        change |x - (-1)| ≤ max 1 |x| + 1
        rw [sub_neg_eq_add]
        linarith [abs_add_le x 1, le_max_right 1 |x|, show |(1 : ℝ)| = 1 by norm_num]
      calc ‖∫ t in (-1 : ℝ)..x, iterPrim (m + 1) g t‖
          ≤ (R ^ m * ∫ s : ℝ, ‖g s‖) * |x - (-1)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbound
        _ ≤ (R ^ m * ∫ s : ℝ, ‖g s‖) * R :=
            mul_le_mul_of_nonneg_left hlen
              (mul_nonneg (pow_nonneg hR m) (integral_nonneg fun _ ↦ norm_nonneg _))
        _ = R ^ (m + 1) * ∫ s : ℝ, ‖g s‖ := by ring

/-- Canonical pointwise representative on `ℝ` of `u ∈ W^{k,p}_0(-1, 1)`, defined as the $k$-fold
iterated primitive from `-1` of `weakDerivFun k u`. -/
noncomputable def sobolevRep (k : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp0UnitInterval p k) : ℝ → ℝ :=
  iterPrim k (weakDerivFun k u)

theorem sobolevRep_zero_order_def {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Wkp0UnitInterval p 0) :
    sobolevRep 0 u = weakDerivFun 0 u := by rfl

@[simp]
theorem sobolevRep_zero_order_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Wkp0UnitInterval p 0)
    (x : ℝ) :
    sobolevRep 0 u x = weakDerivFun 0 u x := by rfl

/-- On an embedded test function $\varphi \in \mathcal{D}(-1, 1)$, `sobolevRep k` (`k ≥ 1`)
recovers $\varphi$ everywhere on `ℝ`. -/
theorem sobolevRep_ofTestFunctionₗ {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hk : 1 ≤ k)
    (φ : 𝓓(unitIntervalIoo, ℝ)) :
    sobolevRep k (TauCeti.Wkp0.ofTestFunctionₗ (mu := MeasureTheory.volume) (p := p) k φ) =
      (φ : ℝ → ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  change iterPrim (m + 1) (weakDerivFun (m + 1) (TauCeti.Wkp0.ofTestFunctionₗ (m + 1) φ)) = _
  rw [iterPrim_succ_congr_ae (weakDerivFun_ofTestFunctionₗ (p := p) (m + 1) φ) m]
  have hrec : ∀ (r : ℕ) (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Set.Ioo (-1 : ℝ) 1 →
      iterPrim r (iteratedDeriv r ψ) = ψ := fun r ↦ by
    induction r with
    | zero => intro ψ _ _; rfl
    | succ r ih =>
      intro ψ hψ hts
      have hd_smooth : ContDiff ℝ ∞ (deriv ψ) :=
        ((contDiff_succ_iff_deriv (n := (⊤ : ℕ∞))).mp (by simpa using hψ)).2.2
      ext x
      rw [iterPrim_succ, iteratedDeriv_succ', ih (deriv ψ) hd_smooth (tsupport_deriv_subset.trans
        hts), intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ (hψ.differentiable (by simp) t).hasDerivAt)
          (hd_smooth.continuous.intervalIntegrable _ _),
        image_eq_zero_of_notMem_tsupport (fun hm ↦ (hts hm).1.ne rfl), sub_zero]
  exact hrec (m + 1) φ φ.contDiff (coe_unitIntervalIoo ▸ φ.tsupport_subset)

/-- `sobolevRep k` (`k ≥ 1`) preserves addition pointwise everywhere on `ℝ`. -/
theorem sobolevRep_add {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hk : 1 ≤ k)
    (u v : Wkp0UnitInterval p k) :
    sobolevRep k (u + v) = sobolevRep k u + sobolevRep k v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  change iterPrim (m + 1) (weakDerivFun (m + 1) (u + v)) = _
  rw [iterPrim_succ_congr_ae (weakDerivFun_add_ae u v) m]
  exact iterPrim_succ_add (integrable_weakDerivFun u) (integrable_weakDerivFun v) m

/-- `sobolevRep k` (`k ≥ 1`) maps `0` to `0`. -/
@[simp]
theorem sobolevRep_zero {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hk : 1 ≤ k) :
    sobolevRep (p := p) k 0 = 0 := by
  ext x
  have h := congrFun (sobolevRep_add (p := p) hk 0 0) x
  simp only [add_zero, Pi.add_apply] at h
  rw [Pi.zero_apply]; linarith

/-- `sobolevRep k` (`k ≥ 1`) preserves scalar multiplication pointwise everywhere on `ℝ`. -/
theorem sobolevRep_smul {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hk : 1 ≤ k) (c : ℝ)
    (u : Wkp0UnitInterval p k) :
    sobolevRep k (c • u) = c • sobolevRep k u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  change iterPrim (m + 1) (weakDerivFun (m + 1) (c • u)) = _
  rw [iterPrim_succ_congr_ae (weakDerivFun_smul_ae c u) m]
  exact iterPrim_succ_smul c (weakDerivFun (m + 1) u) m

private lemma norm_sobolevRep_le {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hk : 1 ≤ k)
    (u : Wkp0UnitInterval p k) (x : ℝ) :
    ‖sobolevRep k u x‖ ≤ 2 * (max 1 ‖x‖ + 1) ^ (k - 1) * ‖u‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  calc ‖iterPrim (m + 1) (weakDerivFun (m + 1) u) x‖
      ≤ (max 1 ‖x‖ + 1) ^ m * ∫ t : ℝ, ‖weakDerivFun (m + 1) u t‖ :=
        norm_iterPrim_succ_le (integrable_weakDerivFun u) m x
    _ ≤ (max 1 ‖x‖ + 1) ^ m * (2 * ‖u‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_weakDerivFun_le u) (by positivity)
    _ = 2 * (max 1 ‖x‖ + 1) ^ m * ‖u‖ := by ring

private noncomputable def sobolevRepEvalCLM {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hk : 1 ≤ k)
    (x : ℝ) : Wkp0UnitInterval p k →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ sobolevRep k u x
      map_add' := fun u v ↦ congrFun (sobolevRep_add hk u v) x
      map_smul' := fun c u ↦ congrFun (sobolevRep_smul hk c u) x }
    (2 * (max 1 ‖x‖ + 1) ^ (k - 1)) (fun u ↦ norm_sobolevRep_le hk u x)

/-- For `1 ≤ k`, `sobolevRep k u` vanishes identically outside `(-1, 1)`. -/
theorem sobolevRep_eq_zero_of_notMem_Ioo {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hk : 1 ≤ k)
    {u : Wkp0UnitInterval p k} {x : ℝ} (hx : x ∉ Set.Ioo (-1 : ℝ) 1) :
    sobolevRep k u x = 0 := by
  change sobolevRepEvalCLM hk x u = 0
  refine (TauCeti.Wkp0.denseRange_ofTestFunctionₗ
    (mu := volume) (Omega := unitIntervalIoo) (p := p) k).induction_on u
    (isClosed_eq (sobolevRepEvalCLM hk x).continuous continuous_const) fun φ ↦ ?_
  change sobolevRep k (TauCeti.Wkp0.ofTestFunctionₗ k φ) x = 0
  rw [sobolevRep_ofTestFunctionₗ hk φ]
  exact image_eq_zero_of_notMem_tsupport fun hts ↦
    hx (coe_unitIntervalIoo ▸ φ.tsupport_subset hts)

/-- The topological support of `sobolevRep k u` (`1 ≤ k`) is contained in `[-1, 1]`. -/
theorem tsupport_sobolevRep_subset {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hk : 1 ≤ k)
    (u : Wkp0UnitInterval p k) :
    tsupport (sobolevRep k u) ⊆ Set.Icc (-1 : ℝ) 1 := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  by_contra hnot
  exact hx (sobolevRep_eq_zero_of_notMem_Ioo hk (u := u)
    fun hm ↦ hnot (Set.Ioo_subset_Icc_self hm))

/-- `sobolevRep k u` (`1 ≤ k`) is of class $C^{k-1}$ on all of `ℝ`. -/
theorem contDiff_sobolevRep {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hk : 1 ≤ k)
    (u : Wkp0UnitInterval p k) :
    ContDiff ℝ ((k - 1 : ℕ) : ℕ∞) (sobolevRep k u) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact contDiff_iterPrim_succ (integrable_weakDerivFun u) m

/-- `sobolevRep k u` (`1 ≤ k`) is continuous on all of `ℝ`. -/
theorem continuous_sobolevRep {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hk : 1 ≤ k)
    (u : Wkp0UnitInterval p k) :
    Continuous (sobolevRep k u) :=
  (contDiff_sobolevRep hk u).continuous

private lemma continuous_eq_zero_of_tsupport_subset_Icc {g : ℝ → ℝ} (hg : Continuous g)
    (hts : tsupport g ⊆ Set.Icc (-1 : ℝ) 1) : g (-1) = 0 ∧ g 1 = 0 := by
  have hcl : IsClosed {x : ℝ | g x = 0} := isClosed_eq hg continuous_const
  exact ⟨closure_minimal (s := Set.Iio (-1 : ℝ)) (fun _ (hx : _ < -1) ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx.not_ge (hts hm).1) hcl (by simp [closure_Iio]),
    closure_minimal (s := Set.Ioi (1 : ℝ)) (fun _ (hx : 1 < _) ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx.not_ge (hts hm).2) hcl (by simp [closure_Ioi])⟩

/-- Boundary condition at `-1`: every classical derivative of order $j < k$ of `sobolevRep k u`
vanishes at `-1`. -/
theorem iteratedDeriv_sobolevRep_neg_one {k j : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hj : j < k)
    (u : Wkp0UnitInterval p k) :
    iteratedDeriv j (sobolevRep k u) (-1) = 0 := by
  change iteratedDeriv j (iterPrim k (weakDerivFun k u)) (-1) = 0
  rw [iteratedDeriv_iterPrim (integrable_weakDerivFun u) hj,
    show k - j = (k - j - 1) + 1 by omega, iterPrim_succ, intervalIntegral.integral_same]

/-- Boundary condition at `1`: every classical derivative of order $j < k$ of `sobolevRep k u`
vanishes at `1`. -/
theorem iteratedDeriv_sobolevRep_one {k j : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hj : j < k)
    (u : Wkp0UnitInterval p k) :
    iteratedDeriv j (sobolevRep k u) 1 = 0 := by
  have hk : 1 ≤ k := by omega
  exact (continuous_eq_zero_of_tsupport_subset_Icc
    ((contDiff_sobolevRep hk u).continuous_iteratedDeriv j
      (by exact_mod_cast Nat.le_sub_one_of_lt hj))
    ((tsupport_iteratedDeriv_subset j _).trans (tsupport_sobolevRep_subset hk u))).2

/-- Every derivative of order $j < k$ of `sobolevRep k u` is absolutely continuous on `[-1, 1]`. -/
theorem absolutelyContinuousOnInterval_iteratedDeriv_sobolevRep {k j : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hj : j < k) (u : Wkp0UnitInterval p k) :
    AbsolutelyContinuousOnInterval (iteratedDeriv j (sobolevRep k u)) (-1) 1 := by
  change AbsolutelyContinuousOnInterval (iteratedDeriv j (iterPrim k (weakDerivFun k u))) (-1) 1
  rw [iteratedDeriv_iterPrim (integrable_weakDerivFun u) hj]
  obtain ⟨m, hm⟩ : ∃ m, k - j = m + 1 := ⟨k - j - 1, by omega⟩
  rw [hm]
  have hint : IntervalIntegrable (iterPrim m (weakDerivFun k u)) volume (-1) 1 := by
    rcases m with _ | r
    · exact intervalIntegrable_weakDerivFun u (-1) 1
    · exact (contDiff_iterPrim_succ (integrable_weakDerivFun u) r).continuous.intervalIntegrable
        (-1) 1
  exact hint.absolutelyContinuousOnInterval_intervalIntegral' Set.left_mem_uIcc

/-- Integral recursion for lower derivatives of `sobolevRep k u`: for $j + 1 < k$,
$f^{(j)}(x) = \int_{-1}^x f^{(j+1)}(t)\,dt$. -/
theorem iteratedDeriv_sobolevRep_eq_integral {k j : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hj : j + 1 < k) (u : Wkp0UnitInterval p k) (x : ℝ) :
    iteratedDeriv j (sobolevRep k u) x =
      ∫ t in (-1 : ℝ)..x, iteratedDeriv (j + 1) (sobolevRep k u) t := by
  change iteratedDeriv j (iterPrim k (weakDerivFun k u)) x =
    ∫ t in (-1 : ℝ)..x, iteratedDeriv (j + 1) (iterPrim k (weakDerivFun k u)) t
  rw [iteratedDeriv_iterPrim (integrable_weakDerivFun u) (by omega : j < k),
    iteratedDeriv_iterPrim (integrable_weakDerivFun u) hj,
    show k - j = (k - (j + 1)) + 1 by omega, iterPrim_succ]

/-- Integral representation of the $(k - 1)$-st derivative of `sobolevRep k u` (`1 ≤ k`) as the
primitive from `-1` of `weakDerivFun k u`. -/
theorem iteratedDeriv_pred_sobolevRep_eq_integral {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hk : 1 ≤ k) (u : Wkp0UnitInterval p k) (x : ℝ) :
    iteratedDeriv (k - 1) (sobolevRep k u) x = ∫ t in (-1 : ℝ)..x, weakDerivFun k u t := by
  change iteratedDeriv (k - 1) (iterPrim k (weakDerivFun k u)) x = _
  rw [iteratedDeriv_iterPrim (integrable_weakDerivFun u) (by omega : k - 1 < k),
    show k - (k - 1) = 1 by omega, iterPrim_succ, iterPrim_zero]

/-- The classical $k$-th derivative of `sobolevRep k u` (`1 ≤ k`) agrees almost everywhere on `ℝ`
with `weakDerivFun k u`. -/
theorem iteratedDeriv_top_sobolevRep_ae_eq {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hk : 1 ≤ k)
    (u : Wkp0UnitInterval p k) :
    iteratedDeriv k (sobolevRep k u) =ᵐ[MeasureTheory.volume] weakDerivFun k u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [iteratedDeriv_succ]
  have hpred := funext (iteratedDeriv_pred_sobolevRep_eq_integral (by omega : 1 ≤ m + 1) u)
  simp only [Nat.add_sub_cancel] at hpred
  rw [hpred]
  exact (LocallyIntegrable.ae_hasDerivAt_integral
    (integrable_weakDerivFun u).locallyIntegrable).mono fun x hx ↦ (hx (-1)).deriv

/-- On `(-1, 1)`, the `Lp` value of `u ∈ W^{k,p}_0(-1, 1)` (`1 ≤ k`) agrees almost everywhere with
its canonical continuous representative `sobolevRep k u`. -/
theorem value_ae_eq_sobolevRep {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hk : 1 ≤ k)
    (u : Wkp0UnitInterval p k) :
    (TauCeti.Wkp.value k
        (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo p k) : ℝ → ℝ) =ᵐ[
      MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)] sobolevRep k u := by
  let μ := volume.restrict (unitIntervalIoo : Set ℝ)
  have hmemLp : ∀ v : Wkp0UnitInterval p k, MemLp (sobolevRep k v) p μ := fun v ↦
    (continuous_sobolevRep hk v).memLp_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_sobolevRep_subset hk v))
  have hnorm_le : ∀ v : Wkp0UnitInterval p k,
      ‖(hmemLp v).toLp (sobolevRep k v)‖ ≤ 2 ^ (k + 1) * ‖v‖ := fun v ↦ by
    have hpt : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, ‖sobolevRep k v x‖ ≤ (2 ^ k : ℝ) * ‖v‖ := fun x hx ↦ by
      have hx_norm : max 1 ‖x‖ + 1 ≤ 2 := by
        rw [Real.norm_eq_abs, max_eq_left (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)]; norm_num
      calc ‖sobolevRep k v x‖
          ≤ 2 * (max 1 ‖x‖ + 1) ^ (k - 1) * ‖v‖ := norm_sobolevRep_le hk v x
        _ ≤ 2 * (2 : ℝ) ^ (k - 1) * ‖v‖ := by gcongr
        _ = (2 ^ k : ℝ) * ‖v‖ := by rw [← pow_succ', Nat.sub_add_cancel hk]
    have he := eLpNorm_le_of_ae_bound (p := p) (hmemLp v).aestronglyMeasurable
      (ae_unitIntervalIoo_iff.mpr (.of_forall hpt))
    have hpow : μ Set.univ ^ p.toReal⁻¹ ≤ 2 := by
      rw [show μ Set.univ = 2 from measure_unitIntervalIoo_univ]
      refine (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans_eq (ENNReal.rpow_one 2)
      rcases eq_or_ne p ⊤ with rfl | hptop
      · simp
      · exact inv_le_one_of_one_le₀
          (by simpa using ENNReal.toReal_mono hptop (Fact.out : (1 : ℝ≥0∞) ≤ p))
    rw [Lp.norm_toLp]
    calc (eLpNorm (sobolevRep k v) p μ).toReal
        ≤ ((2 : ℝ≥0∞) * ENNReal.ofReal ((2 ^ k : ℝ) * ‖v‖)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
            (he.trans (by gcongr))
      _ = 2 ^ (k + 1) * ‖v‖ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by positivity)]
          ring
  let repCLM : Wkp0UnitInterval p k →L[ℝ] Lp ℝ p μ :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ (hmemLp v).toLp (sobolevRep k v)
        map_add' := fun v₁ v₂ ↦ by
          apply Lp.ext
          filter_upwards [(hmemLp (v₁ + v₂)).coeFn_toLp,
            Lp.coeFn_add ((hmemLp v₁).toLp (sobolevRep k v₁))
              ((hmemLp v₂).toLp (sobolevRep k v₂)),
            (hmemLp v₁).coeFn_toLp, (hmemLp v₂).coeFn_toLp] with x h12 hadd h1 h2
          rw [h12, sobolevRep_add hk v₁ v₂, Pi.add_apply, hadd, Pi.add_apply, h1, h2]
        map_smul' := fun c v ↦ by
          apply Lp.ext; simp only [RingHom.id_apply]
          filter_upwards [(hmemLp (c • v)).coeFn_toLp,
            Lp.coeFn_smul c ((hmemLp v).toLp (sobolevRep k v)),
            (hmemLp v).coeFn_toLp] with x hc hsm hv
          rw [hc, sobolevRep_smul hk c v, Pi.smul_apply, hsm, Pi.smul_apply, hv] }
      (2 ^ (k + 1)) hnorm_le
  have hval_eq : TauCeti.Wkp.value k (u : TauCeti.Wkp volume unitIntervalIoo p k) = repCLM u := by
    have hcont_lhs : Continuous fun v : Wkp0UnitInterval p k ↦
        TauCeti.Wkp.value k (v : TauCeti.Wkp volume unitIntervalIoo p k) := by
      simpa only [Function.comp_def, TauCeti.Wkp.valueL_apply] using
        (TauCeti.Wkp.valueL (mu := volume) (Omega := unitIntervalIoo) (p := p) k).continuous.comp
          continuous_subtype_val
    refine (TauCeti.Wkp0.denseRange_ofTestFunctionₗ
      (mu := volume) (Omega := unitIntervalIoo) (p := p) k).induction_on u
      (isClosed_eq hcont_lhs repCLM.continuous) fun φ ↦ ?_
    apply Lp.ext
    rw [TauCeti.Wkp0.coe_ofTestFunctionₗ, TauCeti.Wkp.value_ofTestFunctionₗ]
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) p φ,
      (hmemLp (TauCeti.Wkp0.ofTestFunctionₗ k φ)).coeFn_toLp] with x hx1 hx2
    change TauCeti.testFunctionLp p φ x = (hmemLp _).toLp _ x
    rw [hx1, hx2, sobolevRep_ofTestFunctionₗ hk φ]
  have hcoe : (TauCeti.Wkp.value k
      (u : TauCeti.Wkp volume unitIntervalIoo p k) : ℝ → ℝ) =ᵐ[μ] sobolevRep k u := by
    rw [hval_eq]; exact (hmemLp u).coeFn_toLp
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_unitIntervalIoo_iff.mp hcoe)

/-- `sobolevRep k` (`1 ≤ k`) is injective on `Wkp0UnitInterval p k`. -/
theorem sobolevRep_injective {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hk : 1 ≤ k) :
    Function.Injective (sobolevRep (p := p) k) := by
  intro u v huv
  apply Subtype.ext; apply TauCeti.Wkp.ext k; apply Lp.ext
  have h := (value_ae_eq_sobolevRep hk u).trans (huv ▸ (value_ae_eq_sobolevRep hk v).symm)
  exact ae_unitIntervalIoo_iff.mpr ((ae_restrict_iff' measurableSet_Ioo).mp h)

/-! ### 3. Function-Space Equivalence and the Landau Kernel -/

/-- Classical function-space predicate on `ℝ` for membership in $W^{k,p}_0(-1, 1)$: `f` is
supported in `[-1, 1]`, has $C^{k-1}(\mathbb{R})$ regularity with absolutely continuous $(k - 1)$-st
derivative on `[-1, 1]` when $k \ge 1$, and satisfies $f^{(k)} \in L^p(\mathbb{R})$. -/
def MemWkp0UnitInterval (k : ℕ) (p : ℝ≥0∞) (f : ℝ → ℝ) : Prop :=
  tsupport f ⊆ Set.Icc (-1 : ℝ) 1 ∧
    (1 ≤ k → ContDiff ℝ ((k - 1 : ℕ) : ℕ∞) f ∧
      AbsolutelyContinuousOnInterval (iteratedDeriv (k - 1) f) (-1) 1) ∧
    MeasureTheory.MemLp (iteratedDeriv k f) p MeasureTheory.volume

theorem memWkp0UnitInterval_def (k : ℕ) (p : ℝ≥0∞) (f : ℝ → ℝ) :
    MemWkp0UnitInterval k p f =
      (tsupport f ⊆ Set.Icc (-1 : ℝ) 1 ∧
        (1 ≤ k → ContDiff ℝ ((k - 1 : ℕ) : ℕ∞) f ∧
          AbsolutelyContinuousOnInterval (iteratedDeriv (k - 1) f) (-1) 1) ∧
        MeasureTheory.MemLp (iteratedDeriv k f) p MeasureTheory.volume) := by rfl

@[simp]
theorem memWkp0UnitInterval_iff (k : ℕ) (p : ℝ≥0∞) (f : ℝ → ℝ) :
    MemWkp0UnitInterval k p f ↔
      tsupport f ⊆ Set.Icc (-1 : ℝ) 1 ∧
        (1 ≤ k → ContDiff ℝ ((k - 1 : ℕ) : ℕ∞) f ∧
          AbsolutelyContinuousOnInterval (iteratedDeriv (k - 1) f) (-1) 1) ∧
        MeasureTheory.MemLp (iteratedDeriv k f) p MeasureTheory.volume := by rfl

/-- For `1 ≤ k`, `sobolevRep k u` satisfies `MemWkp0UnitInterval k p`. -/
theorem memWkp0UnitInterval_sobolevRep {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hk : 1 ≤ k)
    (u : Wkp0UnitInterval p k) :
    MemWkp0UnitInterval k p (sobolevRep k u) :=
  ⟨tsupport_sobolevRep_subset hk u,
    fun _ ↦ ⟨contDiff_sobolevRep hk u,
      absolutelyContinuousOnInterval_iteratedDeriv_sobolevRep (by omega : k - 1 < k) u⟩,
    (memLp_weakDerivFun u).ae_eq (iteratedDeriv_top_sobolevRep_ae_eq hk u).symm⟩

private lemma restrictL_mem_wkp0Submodule_of_ae_zero_off_Icc {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (w : TauCeti.Wkp MeasureTheory.volume (⊤ : TopologicalSpace.Opens ℝ) p k)
    (hw : ∀ᵐ x ∂MeasureTheory.volume, x ∉ Set.Icc (-1 : ℝ) 1 →
      TauCeti.Wkp.value k w x = 0) :
    TauCeti.Wkp.restrictL (le_top : unitIntervalIoo ≤ ⊤) k w ∈
      TauCeti.wkp0Submodule MeasureTheory.volume unitIntervalIoo p k := by
  let r : ℕ → ℝ := fun m ↦ 1 + 1 / ((m : ℝ) + 2)
  have hr_pos : ∀ m, 0 < r m := fun m ↦ by dsimp [r]; positivity
  let B : ℕ → ℝ ≃L[ℝ] ℝ := fun m ↦
    Units.mk0 (r m) (hr_pos m).ne' • ContinuousLinearEquiv.refl ℝ ℝ
  have hB_apply : ∀ m x, B m x = r m * x := fun m x ↦ by simp [B]
  have hB_eq : ∀ m, (B m : ℝ →L[ℝ] ℝ) = r m • ContinuousLinearMap.id ℝ ℝ := fun m ↦ by ext; simp [B]
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun m ↦ by dsimp [Function.comp_def]; push_cast; ring_nf
    simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have hB_lim : Tendsto (fun m ↦ (B m : ℝ →L[ℝ] ℝ)) atTop (𝓝 (ContinuousLinearMap.id ℝ ℝ)) := by
    simp_rw [hB_eq]; simpa using hr_lim.smul_const (ContinuousLinearMap.id ℝ ℝ)
  have hw_lim : Tendsto (fun m ↦ TauCeti.Wkp.restrictL (le_top : unitIntervalIoo ≤ ⊤) k
      (TauCeti.affinePullbackWkp volume p hp k (B m) 0 w)) atTop
      (𝓝 (TauCeti.Wkp.restrictL (le_top : unitIntervalIoo ≤ ⊤) k w)) :=
    ((TauCeti.Wkp.restrictL (mu := volume) (p := p) (le_top : unitIntervalIoo ≤ ⊤)
      k).continuous.tendsto w).comp
      (TauCeti.tendsto_affinePullbackWkp hp k hB_lim tendsto_const_nhds w)
  refine (TauCeti.wkp0Submodule volume unitIntervalIoo p k).isClosed.mem_of_tendsto hw_lim
    (Eventually.of_forall fun m ↦ ?_)
  let a : ℝ := 1 / r m
  have ha_lt : a < 1 := (div_lt_one (hr_pos m)).mpr
    (by dsimp [r]; linarith [show 0 < 1 / ((m : ℝ) + 2) by positivity])
  have hK_sub : Set.Icc (-a) a ⊆ (unitIntervalIoo : Set ℝ) := fun x hx ↦ by
    rw [coe_unitIntervalIoo]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨ψ, hψ_smooth, -, hK_one, hψ_cpt, hψ_ts⟩ :=
    isCompact_Icc.exists_contDiff_cutoff unitIntervalIoo.isOpen hK_sub
  let u_m := TauCeti.Wkp.restrictL (le_top : unitIntervalIoo ≤ ⊤) k
    (TauCeti.affinePullbackWkp volume p hp k (B m) 0 w)
  obtain ⟨v_m, hv_mem, hv_ae⟩ :=
    TauCeti.Wkp.exists_mem_wkp0Submodule_value_ae_eq_mul hp hψ_smooth hψ_cpt hψ_ts k u_m
  have hvm_eq : v_m = u_m := by
    apply TauCeti.Wkp.ext k; apply Lp.ext
    have hw_top : ∀ᵐ y ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ),
        y ∉ Set.Icc (-1 : ℝ) 1 → TauCeti.Wkp.value k w y = 0 := by simpa using hw
    filter_upwards [hv_ae,
      TauCeti.Wkp.value_restrictL_ae (le_top : unitIntervalIoo ≤ ⊤) k
        (TauCeti.affinePullbackWkp volume p hp k (B m) 0 w),
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr le_top)
        (TauCeti.value_affinePullbackWkp_ae hp k (B m) 0 w),
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr le_top)
        ((TauCeti.Wkp.isChangeOfVariables_affine 0 (B m) 0).ae_comp hw_top)] with
      x hvx hrx hpx hcx
    rw [hvx]
    by_cases hxK : x ∈ Set.Icc (-a) a
    · rw [interior_subset (hK_one hxK), one_mul]
    · have hnotIcc : B m x + 0 ∉ Set.Icc (-1 : ℝ) 1 := fun hmem ↦ hxK (by
        rw [add_zero, hB_apply] at hmem
        exact ⟨by dsimp [a]; rw [← neg_div, div_le_iff₀ (hr_pos m)]; linarith [hmem.1],
          by dsimp [a]; rw [le_div_iff₀ (hr_pos m)]; linarith [hmem.2]⟩)
      rw [hrx, hpx, hcx hnotIcc, mul_zero]
  change u_m ∈ TauCeti.wkp0Submodule volume unitIntervalIoo p k
  rwa [← hvm_eq]

/-- Equivalence between `Wkp0UnitInterval p k` (`1 ≤ k`, `1 ≤ p < ∞`) and the function-space
characterization `MemWkp0UnitInterval k p`. -/
theorem memWkp0UnitInterval_iff_exists_wkp0 {k : ℕ} (hk : 1 ≤ k) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (f : ℝ → ℝ) :
    MemWkp0UnitInterval k p f ↔ ∃ u : Wkp0UnitInterval p k, sobolevRep k u = f := by
  refine ⟨fun hf ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ memWkp0UnitInterval_sobolevRep hk u⟩
  rw [memWkp0UnitInterval_iff] at hf
  obtain ⟨htsupp, hreg, hlp_top⟩ := hf
  obtain ⟨hcd, hac⟩ := hreg hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel] at hcd hac
  have hts_i : ∀ i : ℕ, tsupport (iteratedDeriv i f) ⊆ Set.Icc (-1 : ℝ) 1 :=
    fun i ↦ (tsupport_iteratedDeriv_subset i f).trans htsupp
  have hlp_i : ∀ i ≤ n + 1, MemLp (iteratedDeriv i f) p volume := fun i hi ↦ by
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact hlp_top
    · exact (hcd.continuous_iteratedDeriv i
        (by exact_mod_cast Nat.le_of_lt_succ hlt)).memLp_of_hasCompactSupport
        (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hts_i i))
  have hwld_i : ∀ i ≤ n,
      TauCeti.HasWeakLineDerivOn volume ⊤ (iteratedDeriv i f) (iteratedDeriv (i + 1) f) 1 := by
    intro i hi
    have hli := ((hlp_i i (by omega)).locallyIntegrable Fact.out).locallyIntegrableOn (⊤ : Opens ℝ)
    have hli' := ((hlp_i (i + 1) (by omega)).locallyIntegrable Fact.out).locallyIntegrableOn
      (⊤ : Opens ℝ)
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [TauCeti.hasWeakLineDerivOn_iff hli hli']
      intro φ hφ _ _
      let g := iteratedDeriv i f
      have hg_cont : Continuous g := hcd.continuous_iteratedDeriv i le_rfl
      obtain ⟨hg_neg1, hg_one⟩ := continuous_eq_zero_of_tsupport_subset_Icc hg_cont (hts_i i)
      have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
      have hne_ae : ∀ᵐ x : ℝ ∂volume, x ≠ -1 := by rw [ae_iff]; simp
      have hlhs : (∫ x : ℝ, lineDeriv ℝ φ x 1 • g x) = ∫ x in (-1 : ℝ)..1, deriv φ x • g x := by
        rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (hne_ae.mono fun x hx ↦ ?_)
        have hld : lineDeriv ℝ φ x 1 = deriv φ x := by
          simp [(hφ1.differentiable one_ne_zero x).lineDeriv_eq_fderiv (v := 1)]
        dsimp only; rw [hld]
        by_cases hmem : x ∈ Set.Ioc (-1 : ℝ) 1
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]
          have hnot : x ∉ Set.Icc (-1 : ℝ) 1 := fun hc ↦ hmem ⟨lt_of_le_of_ne hc.1 hx.symm, hc.2⟩
          simp [g, image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hts_i i hm)]
      have hrhs : (∫ x : ℝ, φ x • iteratedDeriv (i + 1) f x) =
          ∫ x in (-1 : ℝ)..1, φ x • deriv g x := by
        rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (hne_ae.mono fun x hx ↦ ?_)
        by_cases hmem : x ∈ Set.Ioc (-1 : ℝ) 1
        · rw [Set.indicator_of_mem hmem, iteratedDeriv_succ]
        · rw [Set.indicator_of_notMem hmem]
          have hnot : x ∉ Set.Icc (-1 : ℝ) 1 := fun hc ↦ hmem ⟨lt_of_le_of_ne hc.1 hx.symm, hc.2⟩
          simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hts_i (i + 1) hm)]
      have hg'_int : IntegrableOn (deriv g) (Set.Ioo (-1 : ℝ) 1) volume := by
        rw [show deriv g = iteratedDeriv (i + 1) f from (iteratedDeriv_succ (n := i) (f := f)).symm]
        exact ((hlp_i (i + 1) le_rfl).restrict (Set.Ioo (-1 : ℝ) 1)).integrable Fact.out
      have hibp := hac.hasWeakLineDerivOn.integral_deriv_smul_eq_sub hg'_int
        hg_cont.continuousOn EventuallyEq.rfl (by norm_num : (-1 : ℝ) ≤ 1) hφ1
      rw [hlhs, hrhs]; dsimp [g] at hibp hg_one hg_neg1 ⊢; rw [hibp]; simp [hg_one, hg_neg1]
    · refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hli hli' fun x _ ↦ ?_
      rw [iteratedDeriv_succ]
      exact ((hcd.differentiable_iteratedDeriv i (by exact_mod_cast hlt)) x
        ).hasFDerivAt.hasLineDerivAt 1
  let G : (i : ℕ) → ℝ → TauCeti.IteratedGradient ℝ i :=
    fun i x ↦ (iteratedGradientScalar i).symm (iteratedDeriv (i + 1) f x)
  have hGp_vol : ∀ i ≤ n, MemLp (G i) p volume := fun i hi ↦
    (iteratedGradientScalar i).symm.toLinearIsometry.toContinuousLinearMap.comp_memLp'
      (hlp_i (i + 1) (by omega))
  have hGp : ∀ i ≤ n, MemLp (G i) p (volume.restrict (⊤ : Opens ℝ)) := fun i hi ↦ by
    simpa [Opens.coe_top, Measure.restrict_univ] using hGp_vol i hi
  let b1 : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  have h0_fderiv : TauCeti.HasWeakFDerivOn volume ⊤ f (fun x ↦ innerSL ℝ (G 0 x)) := by
    refine b1.hasWeakFDerivOn_of_forall
      (((hlp_i 0 (by omega)).locallyIntegrable Fact.out).locallyIntegrableOn _) fun u_idx ↦ ?_
    rw [show b1 u_idx = 1 by simp [b1]]
    refine ((hwld_i 0 (Nat.zero_le n)).congr_ae (by simp)).congr_ae_deriv (.of_forall fun x ↦ ?_)
    dsimp [G]; rw [iteratedGradientScalar_zero_symm_apply]; simp
  have hG_fderiv : ∀ i < n, TauCeti.HasWeakFDerivOn volume ⊤ (G i) (G (i + 1)) := fun i hi ↦ by
    refine b1.hasWeakFDerivOn_of_forall
      (((hGp_vol i hi.le).locallyIntegrable Fact.out).locallyIntegrableOn _) fun u_idx ↦ ?_
    rw [show b1 u_idx = 1 by simp [b1]]
    exact ((hwld_i (i + 1) hi).clm_comp
      (iteratedGradientScalar i).symm.toLinearIsometry.toContinuousLinearMap).congr_ae_deriv
      (.of_forall fun _ ↦ (iteratedGradientScalar_symm_succ_apply_one i _).symm)
  obtain ⟨w, hw_val, -⟩ := TauCeti.Wkp.exists_value_iteratedGradient_ae_eq_of_chain n
    (by simpa [Opens.coe_top, Measure.restrict_univ] using hlp_i 0 (Nat.zero_le _))
    h0_fderiv hG_fderiv hGp
  have hw_val' : (TauCeti.Wkp.value (n + 1) w : ℝ → ℝ) =ᵐ[volume] f := by
    simpa [Opens.coe_top, Measure.restrict_univ] using hw_val
  have hw_off : ∀ᵐ x ∂volume, x ∉ Set.Icc (-1 : ℝ) 1 → TauCeti.Wkp.value (n + 1) w x = 0 := by
    filter_upwards [hw_val'] with x hx hnot
    rw [hx]; exact image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (htsupp hm)
  let u : Wkp0UnitInterval p (n + 1) :=
    ⟨TauCeti.Wkp.restrictL le_top (n + 1) w,
      restrictL_mem_wkp0Submodule_of_ae_zero_off_Icc hp w hw_off⟩
  refine ⟨u, ?_⟩
  have h2 : (TauCeti.Wkp.value (n + 1) (u : TauCeti.Wkp volume unitIntervalIoo p (n + 1)) :
      ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] TauCeti.Wkp.value (n + 1) w :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (ae_unitIntervalIoo_iff.mp
      (TauCeti.Wkp.value_restrictL_ae (le_top : unitIntervalIoo ≤ ⊤) (n + 1) w))
  have hae_Ioo : sobolevRep (n + 1) u =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] f :=
    (value_ae_eq_sobolevRep hk u).symm.trans (h2.trans (ae_restrict_of_ae hw_val'))
  have heq_Icc : Set.EqOn (sobolevRep (n + 1) u) f (Set.Icc (-1 : ℝ) 1) := by
    rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact (MeasureTheory.Measure.eqOn_open_of_ae_eq hae_Ioo isOpen_Ioo
      (continuous_sobolevRep hk u).continuousOn hcd.continuous.continuousOn).closure
      (continuous_sobolevRep hk u) hcd.continuous
  ext x
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
  · exact heq_Icc hx
  · rw [sobolevRep_eq_zero_of_notMem_Ioo hk (u := u) (fun hm ↦ hx (Set.Ioo_subset_Icc_self hm)),
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx (htsupp hm)]

/-- At order $k = 0$, every function in $L^2(-1, 1)$ belongs to the zero-boundary Sobolev
submodule $W^{0,2}_0(-1, 1)$. -/
theorem wkp0Submodule_zero_eq_top :
    TauCeti.wkp0Submodule MeasureTheory.volume unitIntervalIoo 2 0 = ⊤ := by
  rw [eq_top_iff]; intro u _
  have hm : NullMeasurableSet (unitIntervalIoo : Set ℝ) volume :=
    unitIntervalIoo.isOpen.measurableSet.nullMeasurableSet
  have hsub := SetLike.coe_subset_coe.mpr (le_top : unitIntervalIoo ≤ ⊤)
  let w : TauCeti.Wkp volume (⊤ : Opens ℝ) 2 0 :=
    TauCeti.extendByZeroLpₗᵢ ℝ volume hm hsub (TauCeti.Wkp.value 0 u)
  have hw_off : ∀ᵐ x ∂volume, x ∉ Set.Icc (-1 : ℝ) 1 → TauCeti.Wkp.value 0 w x = 0 := by
    have hae : ∀ᵐ x ∂volume, x ∉ (unitIntervalIoo : Set ℝ) → (w : ℝ → ℝ) x = 0 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ hm hsub (TauCeti.Wkp.value 0 u)
    filter_upwards [hae] with x hx hnotIcc
    rw [TauCeti.Wkp.value_zero]
    exact hx fun h ↦ hnotIcc (Set.Ioo_subset_Icc_self (coe_unitIntervalIoo ▸ h))
  have hrest : TauCeti.Wkp.restrictL (le_top : unitIntervalIoo ≤ ⊤) 0 w = u := by
    refine TauCeti.Wkp.restrictL_eq_of_value_ae_eq (le_top : unitIntervalIoo ≤ ⊤) 0 ?_
    rw [TauCeti.Wkp.value_zero]
    exact TauCeti.coeFn_extendByZeroLpₗᵢ_restrict ℝ hm hsub (TauCeti.Wkp.value 0 u)
  exact hrest ▸ restrictL_mem_wkp0Submodule_of_ae_zero_off_Icc (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) w
    hw_off

/-- The Landau kernel polynomial $L_k(x) = (1 - x^2)^k$ on `ℝ`. -/
def landauKernel (k : ℕ) (x : ℝ) : ℝ := (1 - x ^ 2) ^ k

theorem landauKernel_def (k : ℕ) : landauKernel k = fun x ↦ (1 - x ^ 2) ^ k := by rfl

@[simp]
theorem landauKernel_apply (k : ℕ) (x : ℝ) : landauKernel k x = (1 - x ^ 2) ^ k := by rfl

/-- Zero-extended Landau kernel on `ℝ`, equal to $(1 - x^2)^k$ on `[-1, 1]` and `0` outside
`[-1, 1]`. -/
noncomputable def landauKernelExt (k : ℕ) (x : ℝ) : ℝ :=
  Set.indicator (Set.Icc (-1 : ℝ) 1) (landauKernel k) x

theorem landauKernelExt_def (k : ℕ) :
    landauKernelExt k = Set.indicator (Set.Icc (-1 : ℝ) 1) (landauKernel k) := by rfl

@[simp]
theorem landauKernelExt_apply (k : ℕ) (x : ℝ) :
    landauKernelExt k x = Set.indicator (Set.Icc (-1 : ℝ) 1) (landauKernel k) x := by rfl

private lemma iteratedDeriv_sub_pow_mul_eq_zero (a : ℝ) :
    ∀ {j k : ℕ}, j < k → ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g →
      iteratedDeriv j (fun x ↦ (x - a) ^ k * g x) a = 0
  | 0, k, hk, _, _ => by simp [zero_pow (by omega : k ≠ 0)]
  | j + 1, k, hj, g, hg => by
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
      have hgd : ContDiff ℝ ∞ (deriv g) :=
        ((contDiff_succ_iff_deriv (n := (⊤ : ℕ∞))).mp (by simpa using hg)).2.2
      let g₁ : ℝ → ℝ := fun x ↦ ((r + 1 : ℕ) : ℝ) * g x + (x - a) * deriv g x
      have hderiv : deriv (fun x ↦ (x - a) ^ (r + 1) * g x) = fun x ↦ (x - a) ^ r * g₁ x := by
        ext x
        have hmul : HasDerivAt (fun y : ℝ ↦ (y - a) ^ (r + 1) * g y)
            (((r + 1 : ℕ) : ℝ) * (x - a) ^ r * 1 * g x + (x - a) ^ (r + 1) * deriv g x) x :=
          (((hasDerivAt_id x).sub_const a).fun_pow (r + 1)).mul
            ((hg.differentiable (by simp) x).hasDerivAt)
        rw [hmul.deriv]; dsimp [g₁]; ring
      rw [iteratedDeriv_succ', hderiv]
      exact iteratedDeriv_sub_pow_mul_eq_zero a (by omega : j < r)
        ((contDiff_const.mul hg).add ((contDiff_id.sub contDiff_const).mul hgd))

private lemma iteratedDeriv_landauKernel_one {k j : ℕ} (hj : j < k) :
    iteratedDeriv j (landauKernel k) 1 = 0 := by
  rw [show landauKernel k = fun x ↦ (x - 1) ^ k * ((-1 : ℝ) ^ k * (x + 1) ^ k) by
    ext x; rw [landauKernel_apply, ← mul_assoc, ← mul_pow, ← mul_pow]; congr 1; ring]
  exact iteratedDeriv_sub_pow_mul_eq_zero 1 hj
    (contDiff_const.mul ((contDiff_id.add contDiff_const).pow k))

private lemma iteratedDeriv_landauKernel_neg_one {k j : ℕ} (hj : j < k) :
    iteratedDeriv j (landauKernel k) (-1) = 0 := by
  rw [show landauKernel k = fun x ↦ (x - (-1)) ^ k * (1 - x) ^ k by
    ext x; rw [landauKernel_apply, ← mul_pow]; congr 1; ring]
  exact iteratedDeriv_sub_pow_mul_eq_zero (-1) hj ((contDiff_const.sub contDiff_id).pow k)

private lemma contDiff_landauKernel (k : ℕ) : ContDiff ℝ ∞ (landauKernel k) :=
  (contDiff_const.sub (contDiff_id.pow 2)).pow k

private lemma continuous_indicator_Icc_of_zero_endpoints {h : ℝ → ℝ} (hh : Continuous h)
    (h_neg : h (-1) = 0) (h_one : h 1 = 0) :
    Continuous (Set.indicator (Set.Icc (-1 : ℝ) 1) h) := by
  let F := Set.indicator (Set.Icc (-1 : ℝ) 1) h
  have h1 : ContinuousOn F (Set.Iic (-1 : ℝ)) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun x (hx : x ≤ -1) ↦ by
      rcases hx.eq_or_lt with rfl | _
      · simp [F, h_neg]
      · exact Set.indicator_of_notMem (fun hm : x ∈ Set.Icc (-1 : ℝ) 1 ↦ by linarith [hm.1]) h
  have h2 : ContinuousOn F (Set.Icc (-1 : ℝ) 1) :=
    hh.continuousOn.congr fun _ hx ↦ Set.indicator_of_mem hx h
  have h3 : ContinuousOn F (Set.Ici (1 : ℝ)) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun x (hx : 1 ≤ x) ↦ by
      rcases hx.eq_or_lt with rfl | _
      · simp [F, h_one]
      · exact Set.indicator_of_notMem (fun hm : x ∈ Set.Icc (-1 : ℝ) 1 ↦ by linarith [hm.2]) h
  have hu : Set.Iic (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1 = Set.Iic (1 : ℝ) := by
    ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun hx ↦ by rcases hx with hx | ⟨_, hx⟩ <;> linarith,
      fun hx ↦ if hle : x ≤ -1 then Or.inl hle else Or.inr ⟨by linarith, hx⟩⟩
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (1 : ℝ)), ← hu]
  exact (h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc).union_of_isClosed h3
    (hu.symm ▸ isClosed_Iic) isClosed_Ici

private lemma hasDerivAt_indicator_Icc_of_zero_endpoints {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (h_neg : h (-1) = 0) (h_one : h 1 = 0)
    (hd_neg : deriv h (-1) = 0) (hd_one : deriv h 1 = 0) (x : ℝ) :
    HasDerivAt (Set.indicator (Set.Icc (-1 : ℝ) 1) h)
      (Set.indicator (Set.Icc (-1 : ℝ) 1) (deriv h) x) x := by
  let I : Set ℝ := Set.Icc (-1 : ℝ) 1
  by_cases hx : x ∈ I
  · rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · rw [Set.indicator_of_mem hx (deriv h), hd_neg, ← hasDerivWithinAt_univ,
        ← Set.Iic_union_Ici (a := (-1 : ℝ))]
      refine HasDerivWithinAt.union ((hasDerivWithinAt_const (-1 : ℝ) (Set.Iic (-1 : ℝ))
        (0 : ℝ)).congr (fun y (hy : y ≤ -1) ↦ ?_) (by simp [h_neg])) ?_
      · rcases hy.eq_or_lt with rfl | _
        · simp [h_neg]
        · exact Set.indicator_of_notMem (fun hm : y ∈ I ↦ by linarith [hm.1]) h
      · exact (hd_neg ▸ ((hh.differentiable (by simp) (-1)).hasDerivAt).hasDerivWithinAt
          ).congr_of_eventuallyEq (Filter.eventually_of_mem
          (Ico_mem_nhdsGE (by norm_num : (-1 : ℝ) < 1)) fun _ hy ↦
          Set.indicator_of_mem (show _ ∈ I from ⟨hy.1, hy.2.le⟩) h) (by simp)
    · rcases eq_or_lt_of_le hx.2 with rfl | hlt1
      · rw [Set.indicator_of_mem hx (deriv h), hd_one, ← hasDerivWithinAt_univ,
          ← Set.Iic_union_Ici (a := (1 : ℝ))]
        refine HasDerivWithinAt.union ?_ ((hasDerivWithinAt_const (1 : ℝ) (Set.Ici (1 : ℝ))
          (0 : ℝ)).congr (fun y (hy : 1 ≤ y) ↦ ?_) (by simp [h_one]))
        · exact (hd_one ▸ ((hh.differentiable (by simp) 1).hasDerivAt).hasDerivWithinAt
            ).congr_of_eventuallyEq (Filter.eventually_of_mem
            (Ioc_mem_nhdsLE (by norm_num : (-1 : ℝ) < 1)) fun _ hy ↦
            Set.indicator_of_mem (show _ ∈ I from ⟨hy.1.le, hy.2⟩) h) (by simp)
        · rcases hy.eq_or_lt with rfl | _
          · simp [h_one]
          · exact Set.indicator_of_notMem (fun hm : y ∈ I ↦ by linarith [hm.2]) h
      · rw [Set.indicator_of_mem hx (deriv h)]
        exact ((hh.differentiable (by simp) x).hasDerivAt).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hgt hlt1) fun _ hy ↦
            Set.indicator_of_mem (show _ ∈ I from ⟨hy.1.le, hy.2.le⟩) h)
  · rw [Set.indicator_of_notMem hx (deriv h)]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hx) fun _ hy ↦
        Set.indicator_of_notMem hy h)

private lemma iteratedDeriv_landauKernelExt_lt {k : ℕ} :
    ∀ {j : ℕ}, j < k →
      iteratedDeriv j (landauKernelExt k) =
        Set.indicator (Set.Icc (-1 : ℝ) 1) (iteratedDeriv j (landauKernel k))
  | 0, _ => by simp [landauKernelExt_def]
  | j + 1, hj => by
      rw [iteratedDeriv_succ, iteratedDeriv_landauKernelExt_lt (by omega : j < k)]
      ext x
      rw [(hasDerivAt_indicator_Icc_of_zero_endpoints
        (contDiff_infty_iteratedDeriv (contDiff_landauKernel k) j)
        (iteratedDeriv_landauKernel_neg_one (by omega : j < k))
        (iteratedDeriv_landauKernel_one (by omega : j < k))
        (by rw [← iteratedDeriv_succ]; exact iteratedDeriv_landauKernel_neg_one hj)
        (by rw [← iteratedDeriv_succ]; exact iteratedDeriv_landauKernel_one hj) x).deriv,
        ← iteratedDeriv_succ]

private lemma iteratedDeriv_top_landauKernelExt_ae (k : ℕ) :
    iteratedDeriv k (landauKernelExt k) =ᵐ[MeasureTheory.volume]
      Set.indicator (Set.Ioo (-1 : ℝ) 1) (iteratedDeriv k (landauKernel k)) := by
  have hmeas : ({(-1 : ℝ), (1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume :=
    compl_mem_ae_iff.mpr (Set.Countable.measure_zero (by simp) volume)
  have hnotIcc : ∀ {x : ℝ}, x ∈ ({(-1 : ℝ), (1 : ℝ)} : Set ℝ)ᶜ →
      x ∉ Set.Ioo (-1 : ℝ) 1 → x ∉ Set.Icc (-1 : ℝ) 1 := fun hx hm hc ↦ hm
    ⟨lt_of_le_of_ne hc.1 fun h ↦ hx (by simp [h.symm]),
      lt_of_le_of_ne hc.2 fun h ↦ hx (by simp [h])⟩
  rcases k with _ | m
  · filter_upwards [hmeas] with x hx
    rw [iteratedDeriv_zero, iteratedDeriv_zero, landauKernelExt_apply]
    by_cases hm : x ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem (Set.Ioo_subset_Icc_self hm), Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem (hnotIcc hx hm), Set.indicator_of_notMem hm]
  · rw [iteratedDeriv_succ, iteratedDeriv_landauKernelExt_lt (Nat.lt_succ_self m)]
    let F := Set.indicator (Set.Icc (-1 : ℝ) 1) (iteratedDeriv m (landauKernel (m + 1)))
    filter_upwards [hmeas] with x hx
    by_cases hm : x ∈ Set.Ioo (-1 : ℝ) 1
    · have heq : F =ᶠ[𝓝 x] iteratedDeriv m (landauKernel (m + 1)) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hm.1 hm.2) fun _ hy ↦
          Set.indicator_of_mem (Set.Ioo_subset_Icc_self hy) _
      rw [Set.indicator_of_mem hm, iteratedDeriv_succ, heq.deriv_eq]
    · have heq : F =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds (hnotIcc hx hm)) fun _ hy ↦
          Set.indicator_of_notMem hy _
      rw [Set.indicator_of_notMem hm, heq.deriv_eq, deriv_const]

/-- The zero-extended Landau kernel `landauKernelExt k` satisfies `MemWkp0UnitInterval k p` for all
$k \in \mathbb{N}$ and $p \in [0, \infty]$. -/
theorem memWkp0UnitInterval_landauKernelExt (k : ℕ) (p : ℝ≥0∞) :
    MemWkp0UnitInterval k p (landauKernelExt k) := by
  rw [memWkp0UnitInterval_iff]
  refine ⟨closure_minimal (fun x hx ↦ ?_) isClosed_Icc, fun hk ↦ ?_, ?_⟩
  · by_contra hnot; exact hx (by simp [landauKernelExt_apply, Set.indicator_of_notMem hnot])
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel]
    have hcd_aux : ∀ r ≤ m, ContDiff ℝ (r : ℕ∞) (Set.indicator (Set.Icc (-1 : ℝ) 1)
        (iteratedDeriv (m - r) (landauKernel (m + 1)))) := fun r hr ↦ by
      induction r with
      | zero =>
        exact contDiff_zero.mpr (continuous_indicator_Icc_of_zero_endpoints
          ((contDiff_landauKernel (m + 1)).continuous_iteratedDeriv m (by simp))
          (iteratedDeriv_landauKernel_neg_one (Nat.lt_succ_self m))
          (iteratedDeriv_landauKernel_one (Nat.lt_succ_self m)))
      | succ r ih =>
        have hderiv : ∀ x : ℝ, HasDerivAt (Set.indicator (Set.Icc (-1 : ℝ) 1)
            (iteratedDeriv (m - (r + 1)) (landauKernel (m + 1))))
            (Set.indicator (Set.Icc (-1 : ℝ) 1)
              (iteratedDeriv (m - r) (landauKernel (m + 1))) x) x := fun x ↦ by
          have hd := hasDerivAt_indicator_Icc_of_zero_endpoints
            (contDiff_infty_iteratedDeriv (contDiff_landauKernel (m + 1)) (m - (r + 1)))
            (iteratedDeriv_landauKernel_neg_one (by omega))
            (iteratedDeriv_landauKernel_one (by omega))
            (by rw [← iteratedDeriv_succ]; exact iteratedDeriv_landauKernel_neg_one (by omega))
            (by rw [← iteratedDeriv_succ]; exact iteratedDeriv_landauKernel_one (by omega)) x
          rwa [← iteratedDeriv_succ, show m - (r + 1) + 1 = m - r by omega] at hd
        rw [show (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = (r : WithTop ℕ∞) + 1 by norm_cast,
          contDiff_succ_iff_deriv]
        refine ⟨fun x ↦ (hderiv x).differentiableAt, by simp, ?_⟩
        rw [show deriv (Set.indicator (Set.Icc (-1 : ℝ) 1)
            (iteratedDeriv (m - (r + 1)) (landauKernel (m + 1)))) =
          Set.indicator (Set.Icc (-1 : ℝ) 1)
            (iteratedDeriv (m - r) (landauKernel (m + 1))) from funext fun x ↦ (hderiv x).deriv]
        exact ih (by omega)
    refine ⟨by simpa [landauKernelExt_def] using hcd_aux m le_rfl, ?_⟩
    rw [iteratedDeriv_landauKernelExt_lt (Nat.lt_succ_self m)]
    refine (continuous_indicator_Icc_of_zero_endpoints
      ((contDiff_landauKernel (m + 1)).continuous_iteratedDeriv m (by simp))
      (iteratedDeriv_landauKernel_neg_one (Nat.lt_succ_self m))
      (iteratedDeriv_landauKernel_one (Nat.lt_succ_self m))).continuousOn
      |>.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable Set.countable_empty
      (fun t ht ↦ ?_) (((contDiff_landauKernel (m + 1)).continuous_iteratedDeriv (m + 1)
        (by simp)).intervalIntegrable (μ := volume) (-1) 1)
    have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := by
      simpa [min_eq_left (by norm_num : (-1 : ℝ) ≤ 1),
        max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)] using ht.1
    rw [iteratedDeriv_succ]
    exact (((contDiff_infty_iteratedDeriv (contDiff_landauKernel (m + 1)) m).differentiable
      (by simp) t).hasDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds ht'.1 ht'.2) fun _ hy ↦
        Set.indicator_of_mem (Set.Ioo_subset_Icc_self hy) _)
  · have hcont : Continuous (iteratedDeriv k (landauKernel k)) :=
      (contDiff_landauKernel k).continuous_iteratedDeriv k (by simp)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (-1 : ℝ) 1) hcont.continuousOn
    exact ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
      (MemLp.of_bound hcont.aestronglyMeasurable M ((ae_restrict_iff' measurableSet_Ioo).mpr
        (.of_forall fun x hx ↦ hM x (Set.Ioo_subset_Icc_self hx))))).ae_eq
      (iteratedDeriv_top_landauKernelExt_ae k).symm

/-- Canonical realization of the Landau kernel $(1 - x^2)^k$ as an element of
`Wkp0UnitInterval 2 k` ($W^{k,2}_0(-1, 1)$). -/
noncomputable def landauKernelWkp0 : (k : ℕ) → Wkp0UnitInterval 2 k
  | 0 =>
      let hmem : MemLp (landauKernel 0) 2 (volume.restrict (unitIntervalIoo : Set ℝ)) := by
        simpa [landauKernel_def] using
          (memLp_const (μ := volume.restrict (unitIntervalIoo : Set ℝ)) (p := 2) (1 : ℝ))
      ⟨hmem.toLp (landauKernel 0), show _ ∈ TauCeti.wkp0Submodule volume unitIntervalIoo 2 0 by
        rw [wkp0Submodule_zero_eq_top]; trivial⟩
  | m + 1 =>
      ((memWkp0UnitInterval_iff_exists_wkp0 (by omega : 1 ≤ m + 1) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (landauKernelExt (m + 1))).mp (memWkp0UnitInterval_landauKernelExt (m + 1) 2)).choose

/-- For `1 ≤ k`, the canonical continuous representative of `landauKernelWkp0 k` is
`landauKernelExt k`. -/
theorem sobolevRep_landauKernelWkp0 {k : ℕ} (hk : 1 ≤ k) :
    sobolevRep k (landauKernelWkp0 k) = landauKernelExt k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ((memWkp0UnitInterval_iff_exists_wkp0 (by omega : 1 ≤ m + 1)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (landauKernelExt (m + 1))).mp
    (memWkp0UnitInterval_landauKernelExt (m + 1) 2)).choose_spec

/-- On `(-1, 1)`, the `L^2` value of `landauKernelWkp0 k` agrees almost everywhere with
`landauKernel k`. -/
theorem value_landauKernelWkp0_ae (k : ℕ) :
    (TauCeti.Wkp.value k
        (landauKernelWkp0 k : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 k) : ℝ → ℝ) =ᵐ[
      MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)] landauKernel k := by
  rcases k with _ | m
  · dsimp [landauKernelWkp0]; rw [TauCeti.Wkp.value_zero]
    exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_unitIntervalIoo_iff.mp (MemLp.coeFn_toLp _))
  · refine (value_ae_eq_sobolevRep (by omega : 1 ≤ m + 1) (landauKernelWkp0 (m + 1))).trans ?_
    rw [sobolevRep_landauKernelWkp0 (by omega : 1 ≤ m + 1)]
    exact (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun _ hx ↦
      Set.indicator_of_mem (Set.Ioo_subset_Icc_self hx) _)

/-- Across `ℝ`, `weakDerivFun k (landauKernelWkp0 k)` agrees almost everywhere with the indicator on
`(-1, 1)` of `iteratedDeriv k (landauKernel k)`. -/
theorem weakDerivFun_landauKernelWkp0_ae (k : ℕ) :
    weakDerivFun k (landauKernelWkp0 k) =ᵐ[MeasureTheory.volume]
      Set.indicator (Set.Ioo (-1 : ℝ) 1) (iteratedDeriv k (landauKernel k)) := by
  rcases k with _ | m
  · filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (value_landauKernelWkp0_ae 0)] with x hx
    rw [weakDerivFun_zero_apply, iteratedDeriv_zero]
    by_cases h : x ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hx h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  · exact (iteratedDeriv_top_sobolevRep_ae_eq (by omega : 1 ≤ m + 1)
      (landauKernelWkp0 (m + 1))).symm.trans
      (sobolevRep_landauKernelWkp0 (by omega : 1 ≤ m + 1) ▸
        iteratedDeriv_top_landauKernelExt_ae (m + 1))

end Papers.arxiv_2411_10201
