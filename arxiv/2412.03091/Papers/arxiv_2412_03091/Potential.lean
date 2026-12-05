module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruy Coimbra Charão, Ryo Ikehata, "Fast
   energy decay for damped wave equations with a potential and rotational inertia terms",
   arXiv:2412.03091, https://arxiv.org/abs/2412.03091, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129939. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PseudoParabolic.Sobolev1D
public import PaperLib.Analysis.Sobolev.WholeLineRegularity

import PaperLib.Analysis.PseudoParabolic.FluxIdentity1D
import PaperLib.Analysis.Sobolev.RealLineH2
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Bounded Continuous Potentials, Assumption `(V.1)`, and Smooth Sobolev Witnesses

Function spaces `BC(ℝ)`, `BC¹(ℝ)`, `BC²(ℝ)`, the potential hypothesis `(V.1)`, concrete positive
and negative potential examples, and smooth-to-Sobolev (`W^{k,2}(ℝ)`) constructors with Gaussian
witnesses for `arXiv:2412.03091` (`main.tex`).

## Main declarations

* `IsBC`, `IsBC1`, `IsBC2`, `SatisfiesV1`, `IsBC.toBoundedContinuousFunction`, `IsBC.toLpTop`.
* `polyDecayPotential`, `realSupNorm_polyDecayPotential`,
  `alpha_sq_realSupNorm_polyDecayPotential_lt_one_iff`, `satisfiesV1_polyDecayPotential`,
  `gaussianPotential`, `not_satisfiesV1_gaussianPotential`, `isBC2_const`, `satisfiesV1_const`.
* `wkpOfContDiff1D`, `gaussianScaledWkp`, `gaussianWkp`.

## Source correspondence

* Section 1 Notation (`main.tex:93`): `BC(ℝ)`, `BC¹(ℝ)`, `BC²(ℝ)`.
* Assumption `(V.1)` (`main.tex:150`) and examples (`main.tex:152, 170`): polynomial-decay
  potential `V₀ (1 + x²)^{-α/2}`, constant potential `V₀`, and negative Gaussian counterexample
  `exp (-x²)`.

## Formalization Notes

* None in these potential definitions and Section 1 examples.
-/

public section
noncomputable section
namespace Papers.arxiv_2412_03091

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace Real Topology

/-! ### 1. `BC`, `BC¹`, `BC²` and `(V.1)` -/

/-- A function `f : ℝ → ℝ` belongs to `BC(ℝ)` if it is continuous and uniformly bounded. -/
def IsBC (f : ℝ → ℝ) : Prop := Continuous f ∧ BddAbove (Set.range fun x : ℝ ↦ |f x|)

theorem isBC_def (f : ℝ → ℝ) :
    IsBC f ↔ Continuous f ∧ BddAbove (Set.range fun x : ℝ ↦ |f x|) := Iff.rfl

@[simp, grind =] theorem isBC_iff {f : ℝ → ℝ} :
    IsBC f ↔ Continuous f ∧ ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C := by
  simp only [isBC_def, bddAbove_def, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

namespace IsBC

/-- Underlying continuity of a function in `BC(ℝ)`. -/
theorem continuous {f : ℝ → ℝ} (hf : IsBC f) : Continuous f := hf.1

/-- Uniform upper bound on `|f|` for `f ∈ BC(ℝ)`. -/
theorem bddAbove_abs {f : ℝ → ℝ} (hf : IsBC f) :
    BddAbove (Set.range fun x : ℝ ↦ |f x|) := hf.2

/-- Pointwise bound `|f x| ≤ ‖f‖_∞` for `f ∈ BC(ℝ)`. -/
theorem abs_le_realSupNorm {f : ℝ → ℝ} (hf : IsBC f) (x : ℝ) : |f x| ≤ realSupNorm f :=
  MeasureTheory.abs_le_realSupNorm hf.bddAbove_abs x

/-- Bundle `f : ℝ → ℝ` with `IsBC f` as a `BoundedContinuousFunction ℝ ℝ`. -/
def toBoundedContinuousFunction {f : ℝ → ℝ} (hf : IsBC f) : ℝ →ᵇ ℝ where
  toFun := f
  continuous_toFun := hf.continuous
  map_bounded' := ⟨2 * realSupNorm f, fun x y ↦ by
    calc dist (f x) (f y) = |f x - f y| := Real.dist_eq _ _
      _ ≤ |f x| + |f y| := abs_sub _ _
      _ ≤ realSupNorm f + realSupNorm f :=
          add_le_add (hf.abs_le_realSupNorm x) (hf.abs_le_realSupNorm y)
      _ = 2 * realSupNorm f := by ring⟩

@[simp, grind =] theorem toBoundedContinuousFunction_apply {f : ℝ → ℝ} (hf : IsBC f) (x : ℝ) :
    hf.toBoundedContinuousFunction x = f x := by unfold toBoundedContinuousFunction; rfl

/-- The norm of `hf.toBoundedContinuousFunction` equals `realSupNorm f`. -/
theorem norm_toBoundedContinuousFunction {f : ℝ → ℝ} (hf : IsBC f) :
    ‖hf.toBoundedContinuousFunction‖ = realSupNorm f := le_antisymm
  ((BoundedContinuousFunction.norm_le (realSupNorm_nonneg f)).2 fun x ↦ by
    simpa [Real.norm_eq_abs, toBoundedContinuousFunction_apply] using hf.abs_le_realSupNorm x)
  (realSupNorm_le fun x ↦ by
    simpa [Real.norm_eq_abs, toBoundedContinuousFunction_apply] using
      hf.toBoundedContinuousFunction.norm_coe_le_norm x)

/-- Canonical `L^∞(ℝ)` class associated to `f : ℝ → ℝ` satisfying `IsBC f`. -/
def toLpTop {f : ℝ → ℝ} (hf : IsBC f) : Lp ℝ ⊤ (volume : Measure ℝ) :=
  BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ hf.toBoundedContinuousFunction

/-- Almost-everywhere evaluation of `hf.toLpTop` equals `f`. -/
theorem coeFn_toLpTop_ae {f : ℝ → ℝ} (hf : IsBC f) : (hf.toLpTop : ℝ → ℝ) =ᵐ[volume] f :=
  (BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ)
    hf.toBoundedContinuousFunction).mono fun _ hx ↦ by simpa [toLpTop] using hx

/-- The `L^∞(ℝ)` norm of `hf.toLpTop` equals `realSupNorm f`. -/
theorem norm_toLpTop {f : ℝ → ℝ} (hf : IsBC f) : ‖hf.toLpTop‖ = realSupNorm f := by
  rw [toLpTop, BoundedContinuousFunction.norm_toLpTop, hf.norm_toBoundedContinuousFunction]

end IsBC

/-- A function `f : ℝ → ℝ` belongs to `BC¹(ℝ)` if it is `C¹` and `f`, `deriv f` are bounded. -/
def IsBC1 (f : ℝ → ℝ) : Prop := ContDiff ℝ 1 f ∧
  BddAbove (Set.range fun x : ℝ ↦ |f x|) ∧ BddAbove (Set.range fun x : ℝ ↦ |deriv f x|)

theorem isBC1_def (f : ℝ → ℝ) : IsBC1 f ↔ ContDiff ℝ 1 f ∧
    BddAbove (Set.range fun x : ℝ ↦ |f x|) ∧ BddAbove (Set.range fun x : ℝ ↦ |deriv f x|) :=
  Iff.rfl

@[simp, grind =] theorem isBC1_iff {f : ℝ → ℝ} : IsBC1 f ↔ ContDiff ℝ 1 f ∧
    (∃ C₀ : ℝ, ∀ x : ℝ, |f x| ≤ C₀) ∧ (∃ C₁ : ℝ, ∀ x : ℝ, |deriv f x| ≤ C₁) := by
  simp only [isBC1_def, bddAbove_def, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

namespace IsBC1

/-- Underlying `C¹` regularity for `f ∈ BC¹(ℝ)`. -/
theorem contDiff {f : ℝ → ℝ} (hf : IsBC1 f) : ContDiff ℝ 1 f := hf.1

/-- Underlying continuity for `f ∈ BC¹(ℝ)`. -/
theorem continuous {f : ℝ → ℝ} (hf : IsBC1 f) : Continuous f := hf.1.continuous

/-- Differentiability everywhere for `f ∈ BC¹(ℝ)`. -/
theorem differentiable {f : ℝ → ℝ} (hf : IsBC1 f) : Differentiable ℝ f :=
  hf.1.differentiable one_ne_zero

/-- Uniform upper bound on `|f|` for `f ∈ BC¹(ℝ)`. -/
theorem bddAbove_abs {f : ℝ → ℝ} (hf : IsBC1 f) :
    BddAbove (Set.range fun x : ℝ ↦ |f x|) := hf.2.1

/-- Uniform upper bound on `|deriv f|` for `f ∈ BC¹(ℝ)`. -/
theorem bddAbove_abs_deriv {f : ℝ → ℝ} (hf : IsBC1 f) :
    BddAbove (Set.range fun x : ℝ ↦ |deriv f x|) := hf.2.2

/-- Pointwise bound `|f x| ≤ ‖f‖_∞` for `f ∈ BC¹(ℝ)`. -/
theorem abs_le_realSupNorm {f : ℝ → ℝ} (hf : IsBC1 f) (x : ℝ) : |f x| ≤ realSupNorm f :=
  MeasureTheory.abs_le_realSupNorm hf.bddAbove_abs x

/-- Pointwise bound `|deriv f x| ≤ ‖deriv f‖_∞` for `f ∈ BC¹(ℝ)`. -/
theorem abs_deriv_le_realSupNorm {f : ℝ → ℝ} (hf : IsBC1 f) (x : ℝ) :
    |deriv f x| ≤ realSupNorm (deriv f) := MeasureTheory.abs_le_realSupNorm hf.bddAbove_abs_deriv x

/-- Forget derivative bounds from `BC¹(ℝ)` to `BC(ℝ)`. -/
theorem isBC {f : ℝ → ℝ} (hf : IsBC1 f) : IsBC f := ⟨hf.continuous, hf.bddAbove_abs⟩

/-- The derivative of a function in `BC¹(ℝ)` belongs to `BC(ℝ)`. -/
theorem deriv_isBC {f : ℝ → ℝ} (hf : IsBC1 f) : IsBC (deriv f) :=
  ⟨hf.contDiff.continuous_deriv le_rfl, hf.bddAbove_abs_deriv⟩

end IsBC1

/-- A function `f : ℝ → ℝ` belongs to `BC²(ℝ)` if it is `C²` and `f`, `f'`, `f''` are bounded. -/
def IsBC2 (f : ℝ → ℝ) : Prop := ContDiff ℝ 2 f ∧ BddAbove (Set.range fun x : ℝ ↦ |f x|) ∧
  BddAbove (Set.range fun x : ℝ ↦ |deriv f x|) ∧
  BddAbove (Set.range fun x : ℝ ↦ |iteratedDeriv 2 f x|)

theorem isBC2_def (f : ℝ → ℝ) : IsBC2 f ↔ ContDiff ℝ 2 f ∧
    BddAbove (Set.range fun x : ℝ ↦ |f x|) ∧ BddAbove (Set.range fun x : ℝ ↦ |deriv f x|) ∧
    BddAbove (Set.range fun x : ℝ ↦ |iteratedDeriv 2 f x|) := Iff.rfl

@[simp, grind =] theorem isBC2_iff {f : ℝ → ℝ} : IsBC2 f ↔ ContDiff ℝ 2 f ∧
    (∃ C₀ : ℝ, ∀ x : ℝ, |f x| ≤ C₀) ∧ (∃ C₁ : ℝ, ∀ x : ℝ, |deriv f x| ≤ C₁) ∧
    (∃ C₂ : ℝ, ∀ x : ℝ, |iteratedDeriv 2 f x| ≤ C₂) := by
  simp only [isBC2_def, bddAbove_def, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

namespace IsBC2

/-- Underlying `C²` regularity for `f ∈ BC²(ℝ)`. -/
theorem contDiff {f : ℝ → ℝ} (hf : IsBC2 f) : ContDiff ℝ 2 f := hf.1

/-- Underlying `C¹` regularity for `f ∈ BC²(ℝ)`. -/
theorem contDiff_one {f : ℝ → ℝ} (hf : IsBC2 f) : ContDiff ℝ 1 f := hf.1.of_le one_le_two

/-- Underlying continuity for `f ∈ BC²(ℝ)`. -/
theorem continuous {f : ℝ → ℝ} (hf : IsBC2 f) : Continuous f := hf.1.continuous

/-- First differentiability for `f ∈ BC²(ℝ)`. -/
theorem differentiable {f : ℝ → ℝ} (hf : IsBC2 f) : Differentiable ℝ f :=
  hf.contDiff_one.differentiable one_ne_zero

/-- Second differentiability for `f ∈ BC²(ℝ)`. -/
theorem differentiable_deriv {f : ℝ → ℝ} (hf : IsBC2 f) : Differentiable ℝ (deriv f) :=
  hf.contDiff.deriv'.differentiable one_ne_zero

/-- Uniform upper bound on `|f|` for `f ∈ BC²(ℝ)`. -/
theorem bddAbove_abs {f : ℝ → ℝ} (hf : IsBC2 f) :
    BddAbove (Set.range fun x : ℝ ↦ |f x|) := hf.2.1

/-- Uniform upper bound on `|deriv f|` for `f ∈ BC²(ℝ)`. -/
theorem bddAbove_abs_deriv {f : ℝ → ℝ} (hf : IsBC2 f) :
    BddAbove (Set.range fun x : ℝ ↦ |deriv f x|) := hf.2.2.1

/-- Uniform upper bound on `|iteratedDeriv 2 f|` for `f ∈ BC²(ℝ)`. -/
theorem bddAbove_abs_iteratedDeriv_two {f : ℝ → ℝ} (hf : IsBC2 f) :
    BddAbove (Set.range fun x : ℝ ↦ |iteratedDeriv 2 f x|) := hf.2.2.2

/-- Pointwise bound `|f x| ≤ ‖f‖_∞` for `f ∈ BC²(ℝ)`. -/
theorem abs_le_realSupNorm {f : ℝ → ℝ} (hf : IsBC2 f) (x : ℝ) : |f x| ≤ realSupNorm f :=
  MeasureTheory.abs_le_realSupNorm hf.bddAbove_abs x

/-- Pointwise bound `|deriv f x| ≤ ‖deriv f‖_∞` for `f ∈ BC²(ℝ)`. -/
theorem abs_deriv_le_realSupNorm {f : ℝ → ℝ} (hf : IsBC2 f) (x : ℝ) :
    |deriv f x| ≤ realSupNorm (deriv f) := MeasureTheory.abs_le_realSupNorm hf.bddAbove_abs_deriv x

/-- Pointwise bound `|iteratedDeriv 2 f x| ≤ ‖iteratedDeriv 2 f‖_∞` for `f ∈ BC²(ℝ)`. -/
theorem abs_iteratedDeriv_two_le_realSupNorm {f : ℝ → ℝ} (hf : IsBC2 f) (x : ℝ) :
    |iteratedDeriv 2 f x| ≤ realSupNorm (iteratedDeriv 2 f) :=
  MeasureTheory.abs_le_realSupNorm hf.bddAbove_abs_iteratedDeriv_two x

/-- Coerce `BC²(ℝ)` to `BC¹(ℝ)`. -/
theorem isBC1 {f : ℝ → ℝ} (hf : IsBC2 f) : IsBC1 f :=
  ⟨hf.contDiff_one, hf.bddAbove_abs, hf.bddAbove_abs_deriv⟩

/-- Coerce `BC²(ℝ)` to `BC(ℝ)`. -/
theorem isBC {f : ℝ → ℝ} (hf : IsBC2 f) : IsBC f := hf.isBC1.isBC

/-- The derivative of a function in `BC²(ℝ)` belongs to `BC¹(ℝ)`. -/
theorem deriv_isBC1 {f : ℝ → ℝ} (hf : IsBC2 f) : IsBC1 (deriv f) := by
  refine ⟨hf.contDiff.deriv', hf.bddAbove_abs_deriv, ?_⟩
  rw [show deriv (deriv f) = iteratedDeriv 2 f by ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]]
  exact hf.bddAbove_abs_iteratedDeriv_two

/-- The derivative of a function in `BC²(ℝ)` belongs to `BC(ℝ)`. -/
theorem deriv_isBC {f : ℝ → ℝ} (hf : IsBC2 f) : IsBC (deriv f) := hf.deriv_isBC1.isBC

/-- The second derivative of a function in `BC²(ℝ)` belongs to `BC(ℝ)`. -/
theorem iteratedDeriv_two_isBC {f : ℝ → ℝ} (hf : IsBC2 f) : IsBC (iteratedDeriv 2 f) :=
  ⟨hf.contDiff.continuous_iteratedDeriv 2 (by norm_num), hf.bddAbove_abs_iteratedDeriv_two⟩

end IsBC2

/-- Potential assumption `(V.1)`: `V ∈ BC²(ℝ)`, `V(x) > 0`, `α > 0`, and `|V'(x)| ≤ α V(x)`. -/
def SatisfiesV1 (V : ℝ → ℝ) (α : ℝ) : Prop :=
  IsBC2 V ∧ (∀ x : ℝ, 0 < V x) ∧ 0 < α ∧ ∀ x : ℝ, |deriv V x| ≤ α * V x

theorem satisfiesV1_def (V : ℝ → ℝ) (α : ℝ) : SatisfiesV1 V α ↔
    IsBC2 V ∧ (∀ x : ℝ, 0 < V x) ∧ 0 < α ∧ ∀ x : ℝ, |deriv V x| ≤ α * V x := Iff.rfl

@[simp, grind =] theorem satisfiesV1_iff {V : ℝ → ℝ} {α : ℝ} : SatisfiesV1 V α ↔
    ContDiff ℝ 2 V ∧ (∃ C₀ : ℝ, ∀ x : ℝ, |V x| ≤ C₀) ∧ (∃ C₁ : ℝ, ∀ x : ℝ, |deriv V x| ≤ C₁) ∧
      (∃ C₂ : ℝ, ∀ x : ℝ, |iteratedDeriv 2 V x| ≤ C₂) ∧
      (∀ x : ℝ, 0 < V x) ∧ 0 < α ∧ ∀ x : ℝ, |deriv V x| ≤ α * V x := by
  simp only [satisfiesV1_def, isBC2_iff, and_assoc]

namespace SatisfiesV1

/-- Underlying `BC²(ℝ)` regularity from `(V.1)`. -/
theorem isBC2 {V : ℝ → ℝ} {α : ℝ} (h : SatisfiesV1 V α) : IsBC2 V := h.1

/-- Underlying `BC¹(ℝ)` regularity from `(V.1)`. -/
theorem isBC1 {V : ℝ → ℝ} {α : ℝ} (h : SatisfiesV1 V α) : IsBC1 V := h.1.isBC1

/-- Underlying `BC(ℝ)` regularity from `(V.1)`. -/
theorem isBC {V : ℝ → ℝ} {α : ℝ} (h : SatisfiesV1 V α) : IsBC V := h.1.isBC

/-- Strict positivity of `V` everywhere on `ℝ`. -/
theorem pos {V : ℝ → ℝ} {α : ℝ} (h : SatisfiesV1 V α) (x : ℝ) : 0 < V x := h.2.1 x

/-- Nonnegativity of `V` everywhere on `ℝ`. -/
theorem nonneg {V : ℝ → ℝ} {α : ℝ} (h : SatisfiesV1 V α) (x : ℝ) : 0 ≤ V x := (h.pos x).le

/-- Strict positivity of the gradient-ratio constant `α`. -/
theorem alpha_pos {V : ℝ → ℝ} {α : ℝ} (h : SatisfiesV1 V α) : 0 < α := h.2.2.1

/-- Gradient-dominance inequality `|V'(x)| ≤ α V(x)`. -/
theorem abs_deriv_le {V : ℝ → ℝ} {α : ℝ} (h : SatisfiesV1 V α) (x : ℝ) :
    |deriv V x| ≤ α * V x := h.2.2.2 x

/-- Strict positivity of `‖V‖_∞` under `(V.1)`. -/
theorem realSupNorm_pos {V : ℝ → ℝ} {α : ℝ} (h : SatisfiesV1 V α) : 0 < realSupNorm V :=
  (h.pos 0).trans_le ((le_abs_self (V 0)).trans (h.isBC.abs_le_realSupNorm 0))

end SatisfiesV1

/-! ### 2. Potential Examples -/

/-- Polynomial-decay potential `V(x) = V₀ (1 + x²)^{-α/2}`. -/
def polyDecayPotential (V₀ α x : ℝ) : ℝ := V₀ * (1 + x ^ 2) ^ (-(α / 2))

theorem polyDecayPotential_def (V₀ α x : ℝ) :
    polyDecayPotential V₀ α x = V₀ * (1 + x ^ 2) ^ (-(α / 2)) := by
  unfold polyDecayPotential; rfl

/-- Positivity of `V₀ (1 + x²)^{-α/2}` whenever `V₀ > 0`. -/
theorem polyDecayPotential_pos {V₀ α : ℝ} (hV₀ : 0 < V₀) (x : ℝ) :
    0 < polyDecayPotential V₀ α x := by
  rw [polyDecayPotential_def]; exact mul_pos hV₀ (Real.rpow_pos_of_pos (by positivity) _)

/-- Upper bound `V₀ (1 + x²)^{-α/2} ≤ V₀` for `0 ≤ V₀`, `0 ≤ α`. -/
theorem polyDecayPotential_le {V₀ α : ℝ} (hV₀ : 0 ≤ V₀) (hα : 0 ≤ α) (x : ℝ) :
    polyDecayPotential V₀ α x ≤ V₀ := by
  rw [polyDecayPotential_def]
  have h1 : (1 + x ^ 2) ^ (-(α / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg x]) (by linarith)
  simpa using mul_le_mul_of_nonneg_left h1 hV₀

/-- For `0 ≤ V₀` and `0 ≤ α`, `‖V₀ (1 + x²)^{-α/2}‖_∞ = V₀`. -/
theorem realSupNorm_polyDecayPotential {V₀ α : ℝ} (hV₀ : 0 ≤ V₀) (hα : 0 ≤ α) :
    realSupNorm (polyDecayPotential V₀ α) = V₀ := by
  have hbd : ∀ x : ℝ, |polyDecayPotential V₀ α x| ≤ V₀ := fun x ↦ by
    rw [abs_of_nonneg (by rw [polyDecayPotential_def]; positivity)]
    exact polyDecayPotential_le hV₀ hα x
  refine le_antisymm (realSupNorm_le hbd) ?_
  simpa [polyDecayPotential_def, abs_of_nonneg hV₀] using
    MeasureTheory.abs_le_realSupNorm (bddAbove_range_abs_of_forall_le hbd) 0

/-- Equivalence `α² ‖V‖_∞ < 1 ↔ α² V₀ < 1` for `polyDecayPotential V₀ α`. -/
theorem alpha_sq_realSupNorm_polyDecayPotential_lt_one_iff {V₀ α : ℝ} (hV₀ : 0 ≤ V₀)
    (hα : 0 ≤ α) : α ^ 2 * realSupNorm (polyDecayPotential V₀ α) < 1 ↔ α ^ 2 * V₀ < 1 := by
  rw [realSupNorm_polyDecayPotential hV₀ hα]

private lemma hasDerivAt_one_add_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2 : ℝ)) (2 * x) x := by
  simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)

private lemma deriv_polyDecayPotential (V₀ α : ℝ) : deriv (polyDecayPotential V₀ α) =
    fun x : ℝ ↦ -V₀ * α * x * (1 + x ^ 2) ^ (-(α / 2) - 1) := by
  ext x
  have hrpow := ((Real.hasDerivAt_rpow_const (p := -(α / 2))
    (Or.inl (by positivity : 1 + x ^ 2 ≠ 0))).comp x (hasDerivAt_one_add_sq x)).const_mul V₀
  have hfun : (fun t : ℝ ↦ V₀ * ((fun z : ℝ ↦ z ^ (-(α / 2))) ∘ fun t ↦ 1 + t ^ 2) t) =
      polyDecayPotential V₀ α := funext fun t ↦ (polyDecayPotential_def V₀ α t).symm
  rw [hfun] at hrpow; rw [hrpow.deriv]; ring

/-- The polynomial-decay potential `V₀ (1 + x²)^{-α/2}` satisfies `(V.1)` for `V₀ > 0`, `α > 0`. -/
theorem satisfiesV1_polyDecayPotential {V₀ α : ℝ} (hV₀ : 0 < V₀) (hα : 0 < α) :
    SatisfiesV1 (polyDecayPotential V₀ α) α := by
  have hcd : ContDiff ℝ 2 (polyDecayPotential V₀ α) := contDiff_const.mul
    ((contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne fun x ↦ by positivity)
  have hv1 : ∀ x : ℝ, |deriv (polyDecayPotential V₀ α) x| ≤ α * polyDecayPotential V₀ α x := by
    intro x; have hp : 0 < 1 + x ^ 2 := by positivity
    have hsp : (1 + x ^ 2) ^ (-(α / 2) - 1) = (1 + x ^ 2) ^ (-(α / 2)) * (1 + x ^ 2)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_neg_one]
    have hrew : deriv (polyDecayPotential V₀ α) x =
        -(α * (x / (1 + x ^ 2))) * polyDecayPotential V₀ α x := by
      rw [deriv_polyDecayPotential]; dsimp only; rw [hsp, polyDecayPotential_def]; ring
    have hfrac : |x / (1 + x ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hp, div_le_one hp]; nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    rw [hrew, abs_mul, abs_neg, abs_mul, abs_of_pos hα, abs_of_pos (polyDecayPotential_pos hV₀ x)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hα.le hfrac)
      (polyDecayPotential_pos hV₀ x).le
  have hc2 : ∀ x : ℝ, |iteratedDeriv 2 (polyDecayPotential V₀ α) x| ≤
      V₀ * α * (1 + (α + 2)) := fun x ↦ by
    have hp : 0 < 1 + x ^ 2 := by positivity
    have hmul := ((hasDerivAt_id x).mul ((Real.hasDerivAt_rpow_const (p := -(α / 2) - 1)
      (Or.inl hp.ne')).comp x (hasDerivAt_one_add_sq x))).const_mul (-V₀ * α)
    have hder : (fun t : ℝ ↦ -V₀ * α * (id t * ((fun z : ℝ ↦ z ^ (-(α / 2) - 1)) ∘
        fun s : ℝ ↦ 1 + s ^ 2) t)) = deriv (polyDecayPotential V₀ α) := by
      ext y; rw [deriv_polyDecayPotential]; dsimp only [Function.comp_def, id_eq]; ring
    change HasDerivAt (fun t : ℝ ↦ -V₀ * α * (id t * ((fun z : ℝ ↦ z ^ (-(α / 2) - 1)) ∘
      fun s : ℝ ↦ 1 + s ^ 2) t)) _ x at hmul; rw [hder] at hmul
    have hle1 : (1 + x ^ 2) ^ (-(α / 2) - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg x]) (by linarith)
    have hle2 : x ^ 2 * (1 + x ^ 2) ^ (-(α / 2) - 2) ≤ 1 := by
      rw [show -(α / 2) - 2 = (-(α / 2) - 1) + (-1 : ℝ) by ring, Real.rpow_add hp,
        Real.rpow_neg_one]
      calc x ^ 2 * ((1 + x ^ 2) ^ (-(α / 2) - 1) * (1 + x ^ 2)⁻¹)
          = (x ^ 2 / (1 + x ^ 2)) * (1 + x ^ 2) ^ (-(α / 2) - 1) := by ring
        _ ≤ 1 * 1 := mul_le_mul ((div_le_one hp).mpr (by linarith)) hle1
            (Real.rpow_nonneg hp.le _) zero_le_one
        _ = 1 := one_mul 1
    have hlin : 1 * ((1 + x ^ 2) ^ (-(α / 2) - 1)) +
        id x * ((-(α / 2) - 1) * (1 + x ^ 2) ^ (-(α / 2) - 1 - 1) * (2 * x)) =
        (1 + x ^ 2) ^ (-(α / 2) - 1) - (α + 2) * (x ^ 2 * (1 + x ^ 2) ^ (-(α / 2) - 2)) := by
      rw [show -(α / 2) - 1 - 1 = -(α / 2) - 2 by ring]; simp only [id_eq]; ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, hmul.deriv, abs_mul, abs_mul, abs_neg,
      abs_of_pos hV₀, abs_of_pos hα]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq (congrArg abs (by
      simpa only [Function.comp_def] using hlin))) ((abs_sub _ _).trans ?_)) (by positivity)
    rw [abs_of_nonneg (Real.rpow_nonneg hp.le _), abs_mul, abs_of_pos (by linarith : 0 < α + 2),
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hp.le _))]; nlinarith
  exact satisfiesV1_iff.mpr ⟨hcd, ⟨V₀, fun x ↦ by
      rw [abs_of_pos (polyDecayPotential_pos hV₀ x)]; exact polyDecayPotential_le hV₀.le hα.le x⟩,
    ⟨α * V₀, fun x ↦ (hv1 x).trans
      (mul_le_mul_of_nonneg_left (polyDecayPotential_le hV₀.le hα.le x) hα.le)⟩,
    ⟨V₀ * α * (1 + (α + 2)), hc2⟩, polyDecayPotential_pos hV₀, hα, hv1⟩

/-- Gaussian potential `V(x) = exp (-x²)`. -/
def gaussianPotential (x : ℝ) : ℝ := Real.exp (-x ^ 2)

theorem gaussianPotential_def (x : ℝ) : gaussianPotential x = Real.exp (-x ^ 2) := by
  unfold gaussianPotential; rfl

/-- Explicit derivative of the Gaussian `t ↦ exp (-c * t²)` at `x`. -/
theorem hasDerivAt_gaussian (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t ^ 2)) (-2 * c * x * Real.exp (-c * x ^ 2)) x := by
  convert ((hasDerivAt_pow 2 x).const_mul (-c)).exp using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring

/-- The Gaussian potential `exp (-x²)` violates `(V.1)` for every `α : ℝ`. -/
theorem not_satisfiesV1_gaussianPotential (α : ℝ) : ¬ SatisfiesV1 gaussianPotential α := by
  intro h
  have hd : ∀ x : ℝ, deriv gaussianPotential x = -2 * x * Real.exp (-x ^ 2) := fun x ↦ by
    have h1 : HasDerivAt gaussianPotential (-2 * 1 * x * Real.exp (-1 * x ^ 2)) x := by
      convert hasDerivAt_gaussian 1 x using 1; ext t; rw [gaussianPotential_def]; ring_nf
    simpa using h1.deriv
  let R : ℝ := max α 0 + 1; have hb := h.abs_deriv_le R
  rw [hd R, gaussianPotential_def, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
    abs_of_pos (by positivity : 0 < R), abs_of_pos (Real.exp_pos _)] at hb
  have hle : 2 * R ≤ α := (mul_le_mul_iff_left₀ (Real.exp_pos (-R ^ 2))).mp (by linarith)
  linarith [le_max_left α 0, le_max_right α 0]

/-- Every constant function belongs to `BC²(ℝ)`. -/
theorem isBC2_const (c : ℝ) : IsBC2 (fun _ : ℝ ↦ c) := isBC2_iff.mpr ⟨contDiff_const,
  ⟨|c|, fun _ ↦ le_rfl⟩, ⟨0, fun _ ↦ by simp⟩, ⟨0, fun _ ↦ by simp [iteratedDeriv_const]⟩⟩

/-- Any positive constant potential satisfies `(V.1)` for every `α > 0`. -/
theorem satisfiesV1_const {V₀ α : ℝ} (hV₀ : 0 < V₀) (hα : 0 < α) :
    SatisfiesV1 (fun _ : ℝ ↦ V₀) α := (satisfiesV1_def _ _).mpr ⟨isBC2_const V₀, fun _ ↦ hV₀, hα,
  fun _ ↦ by simp only [deriv_const', abs_zero]; positivity⟩

/-! ### 3. Smooth-to-Sobolev Constructor `wkpOfContDiff1D` and Gaussian Witnesses -/

private lemma restrict_top_vol_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma exists_wkpOfContDiff1D (k : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ k f)
    (hmem : ∀ j ≤ k, MemLp (iteratedDeriv j f) 2 (volume : Measure ℝ)) :
    ∃ u : Wkp (volume : Measure ℝ) ⊤ 2 k, (wkpValue1D k u : ℝ → ℝ) =ᵐ[volume] f := by
  have hmemF : ∀ i ≤ k,
      MemLp (iteratedFDeriv ℝ i f) 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
    fun i hi ↦ by
      rw [Opens.coe_top, Measure.restrict_univ]
      exact (hmem i hi).congr_norm
        ((hf.continuous_iteratedFDeriv (by exact_mod_cast hi)).aestronglyMeasurable)
        (.of_forall fun _ ↦ (norm_iteratedFDeriv_eq_norm_iteratedDeriv).symm)
  obtain ⟨u, hu⟩ := Wkp.exists_value_ae_eq_of_contDiffOn k hf.contDiffOn hmemF
  refine ⟨u, ?_⟩; filter_upwards [hu.filter_mono (ae_mono restrict_top_vol_eq.ge)] with x hx
  rw [coeFn_wkpValue1D, hx]

/-- Construct `W^{k,2}(ℝ)` from `ContDiff ℝ k f` with `iteratedDeriv j f ∈ L²(ℝ)` for `j ≤ k`. -/
def wkpOfContDiff1D (k : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ k f)
    (hmem : ∀ j ≤ k, MemLp (iteratedDeriv j f) 2 (volume : Measure ℝ)) :
    Wkp (volume : Measure ℝ) ⊤ 2 k := (exists_wkpOfContDiff1D k hf hmem).choose

/-- The `L²` value of `wkpOfContDiff1D k hf hmem` agrees with `f` almost everywhere. -/
theorem wkpValue1D_wkpOfContDiff1D_ae (k : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ k f)
    (hmem : ∀ j ≤ k, MemLp (iteratedDeriv j f) 2 (volume : Measure ℝ)) :
    (wkpValue1D k (wkpOfContDiff1D k hf hmem) : ℝ → ℝ) =ᵐ[volume] f :=
  (exists_wkpOfContDiff1D k hf hmem).choose_spec

/-- Pointwise evaluation of `wkpOfContDiff1D k hf hmem` equals `f x` for `k ≥ 1`. -/
theorem wkpEval1D_wkpOfContDiff1D {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ} (hf : ContDiff ℝ k f)
    (hmem : ∀ j ≤ k, MemLp (iteratedDeriv j f) 2 (volume : Measure ℝ)) (x : ℝ) :
    wkpEval1D k hk (wkpOfContDiff1D k hf hmem) x = f x := by
  have hae :=
    (wkpValue1D_ae_eq_wkpEval1D k hk _).symm.trans (wkpValue1D_wkpOfContDiff1D_ae k hf hmem)
  exact congrFun ((Continuous.ae_eq_iff_eq (volume : Measure ℝ)
    (wkpEval1D k hk (wkpOfContDiff1D k hf hmem)).continuous hf.continuous).mp hae) x

/-- Almost-everywhere `wkpEval1D` agreement for `wkpOfContDiff1D`. -/
theorem wkpEval1D_wkpOfContDiff1D_ae {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ} (hf : ContDiff ℝ k f)
    (hmem : ∀ j ≤ k, MemLp (iteratedDeriv j f) 2 (volume : Measure ℝ)) :
    (wkpEval1D k hk (wkpOfContDiff1D k hf hmem) : ℝ → ℝ) =ᵐ[volume] f :=
  .of_forall (wkpEval1D_wkpOfContDiff1D hk hf hmem)

private lemma wkpDeriv1D_eq_of_ae_contDiff {m : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    {u : Wkp (volume : Measure ℝ) ⊤ 2 (m + 1)} {v : Wkp (volume : Measure ℝ) ⊤ 2 m}
    (hu : (wkpValue1D (m + 1) u : ℝ → ℝ) =ᵐ[volume] g)
    (hv : (wkpValue1D m v : ℝ → ℝ) =ᵐ[volume] deriv g) : wkpDeriv1D m u = v := by
  apply wkpDeriv1D_eq_of_hasWeakLineDerivOn
  have hline := hasWeakLineDerivOn_of_ac_ae_deriv ((Lp.memLp _).ae_eq hu)
    ((Lp.memLp _).ae_eq hv) fun T _ ↦
      ⟨absolutelyContinuousOnInterval_of_contDiff_one hg (-T) T,
        .of_forall fun x _ ↦ (hg.differentiable one_ne_zero x).hasDerivAt⟩
  refine (hline.congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [hu.filter_mono (ae_mono restrict_top_vol_eq.le)] with x hx
    rw [← coeFn_wkpValue1D (m + 1) u x, hx]
  · filter_upwards [hv.filter_mono (ae_mono restrict_top_vol_eq.le)] with x hx
    rw [← coeFn_wkpValue1D m v x, hx]

/-- Iterated weak derivatives of `wkpOfContDiff1D` agree with `iteratedDeriv j f` a.e. -/
theorem wkpIterDeriv1D_wkpOfContDiff1D_ae : ∀ (j k : ℕ) (hjk : j ≤ k) {f : ℝ → ℝ}
    (hf : ContDiff ℝ k f) (hmem : ∀ i ≤ k, MemLp (iteratedDeriv i f) 2 (volume : Measure ℝ)),
    (wkpIterDeriv1D j k hjk (wkpOfContDiff1D k hf hmem) : ℝ → ℝ) =ᵐ[volume] iteratedDeriv j f
  | 0, k, _, f, hf, hmem => by
      simpa only [wkpIterDeriv1D_zero, iteratedDeriv_zero] using
        wkpValue1D_wkpOfContDiff1D_ae k hf hmem
  | j + 1, k + 1, hjk, f, hf, hmem => by
      have hf' : ContDiff ℝ k (deriv f) := by simpa [Nat.cast_add] using hf.deriv'
      have hmem' : ∀ i ≤ k, MemLp (iteratedDeriv i (deriv f)) 2 (volume : Measure ℝ) :=
        fun i hi ↦ by simpa only [← iteratedDeriv_succ'] using hmem (i + 1) (Nat.succ_le_succ hi)
      rw [wkpIterDeriv1D_succ_apply, wkpDeriv1D_eq_of_ae_contDiff
        (hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)))
        (wkpValue1D_wkpOfContDiff1D_ae (k + 1) hf hmem) (wkpValue1D_wkpOfContDiff1D_ae k hf' hmem')]
      filter_upwards [wkpIterDeriv1D_wkpOfContDiff1D_ae j k (Nat.le_of_succ_le_succ hjk)
        hf' hmem'] with x hx; rw [hx, ← iteratedDeriv_succ']

private lemma memLp_pow_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) (m : ℕ) :
    MemLp (fun x : ℝ ↦ x ^ m * Real.exp (-c * x ^ 2)) 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  refine (integrable_rpow_mul_exp_neg_mul_sq (b := 2 * c) (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) (2 * m)] : (-1 : ℝ) < ((2 * m : ℕ) : ℝ))).congr
    (.of_forall fun x ↦ ?_)
  dsimp only; rw [Real.rpow_natCast, mul_pow, ← pow_mul, mul_comm m 2, ← Real.exp_nat_mul]
  congr 2; push_cast; ring

/-- Any polynomial multiplied by `exp (-c * x²)` with `c > 0` belongs to `L²(ℝ)`. -/
theorem memLp_poly_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) (P : Polynomial ℝ) :
    MemLp (fun x : ℝ ↦ P.eval x * Real.exp (-c * x ^ 2)) 2 (volume : Measure ℝ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      have hsum : (fun x : ℝ ↦ (p + q).eval x * Real.exp (-c * x ^ 2)) =
          (fun x ↦ p.eval x * Real.exp (-c * x ^ 2)) +
            (fun x ↦ q.eval x * Real.exp (-c * x ^ 2)) := by ext x; simp [add_mul]
      rw [hsum]; exact hp.add hq
  | monomial n a => simpa [Polynomial.eval_monomial, mul_assoc] using
      (memLp_pow_mul_exp_neg_mul hc n).const_mul a

private lemma exists_poly_iteratedDeriv_exp_neg_mul (c : ℝ) : ∀ j : ℕ, ∃ P : Polynomial ℝ,
    iteratedDeriv j (fun x : ℝ ↦ Real.exp (-c * x ^ 2)) =
      fun x : ℝ ↦ P.eval x * Real.exp (-c * x ^ 2)
  | 0 => ⟨1, by ext x; simp⟩
  | j + 1 => by
      obtain ⟨P, hP⟩ := exists_poly_iteratedDeriv_exp_neg_mul c j
      refine ⟨P.derivative - Polynomial.C (2 * c) * Polynomial.X * P, ?_⟩
      rw [iteratedDeriv_succ, hP]; ext x
      have hd : HasDerivAt (fun t : ℝ ↦ P.eval t * Real.exp (-c * t ^ 2))
          (P.derivative.eval x * Real.exp (-c * x ^ 2) +
            P.eval x * (-2 * c * x * Real.exp (-c * x ^ 2))) x :=
        (P.hasDerivAt x).mul (hasDerivAt_gaussian c x)
      rw [hd.deriv]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]; ring

private lemma memLp_iteratedDeriv_gaussianScaled {R : ℝ} (hR : 0 < R) (j : ℕ) :
    MemLp (iteratedDeriv j (fun x : ℝ ↦ Real.exp (-(x / R) ^ 2))) 2 (volume : Measure ℝ) := by
  rw [show (fun x : ℝ ↦ Real.exp (-(x / R) ^ 2)) =
    fun x : ℝ ↦ Real.exp (-(R⁻¹ ^ 2) * x ^ 2) by ext x; congr 1; ring]
  obtain ⟨P, hP⟩ := exists_poly_iteratedDeriv_exp_neg_mul (R⁻¹ ^ 2) j
  rw [hP]; exact memLp_poly_mul_exp_neg_mul (by positivity) P

/-- Scaled Gaussian Sobolev witness `x ↦ exp (-(x / R)²)` in `W^{k,2}(ℝ)` for `R > 0`. -/
def gaussianScaledWkp (R : ℝ) (hR : 0 < R) (k : ℕ) : Wkp (volume : Measure ℝ) ⊤ 2 k :=
  wkpOfContDiff1D k (by fun_prop) fun j _ ↦ memLp_iteratedDeriv_gaussianScaled hR j

/-- The `L²` value of `gaussianScaledWkp R hR k` agrees a.e. with `exp (-(x / R)²)`. -/
theorem wkpValue1D_gaussianScaledWkp_ae (R : ℝ) (hR : 0 < R) (k : ℕ) :
    (wkpValue1D k (gaussianScaledWkp R hR k) : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ Real.exp (-(x / R) ^ 2) := wkpValue1D_wkpOfContDiff1D_ae k (by fun_prop) _

/-- Pointwise evaluation of `gaussianScaledWkp R hR k` (`k ≥ 1`) equals `exp (-(x / R)²)`. -/
theorem wkpEval1D_gaussianScaledWkp (R : ℝ) (hR : 0 < R) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    wkpEval1D k hk (gaussianScaledWkp R hR k) x = Real.exp (-(x / R) ^ 2) :=
  wkpEval1D_wkpOfContDiff1D hk (by fun_prop) _ x

/-- Iterated weak derivatives of `gaussianScaledWkp` equal `iteratedDeriv j` of the Gaussian. -/
theorem wkpIterDeriv1D_gaussianScaledWkp_ae (R : ℝ) (hR : 0 < R) (j k : ℕ) (hjk : j ≤ k) :
    (wkpIterDeriv1D j k hjk (gaussianScaledWkp R hR k) : ℝ → ℝ) =ᵐ[volume]
      iteratedDeriv j (fun x : ℝ ↦ Real.exp (-(x / R) ^ 2)) :=
  wkpIterDeriv1D_wkpOfContDiff1D_ae j k hjk (by fun_prop) _

/-- `gaussianScaledWkp R hR k` is nonzero in `W^{k,2}(ℝ)`. -/
theorem gaussianScaledWkp_ne_zero (R : ℝ) (hR : 0 < R) (k : ℕ) :
    gaussianScaledWkp R hR k ≠ 0 := fun h ↦ by
  have hae : (fun x : ℝ ↦ Real.exp (-(x / R) ^ 2)) =ᵐ[volume] (0 : ℝ → ℝ) :=
    (wkpValue1D_gaussianScaledWkp_ae R hR k).symm.trans (by
      rw [h, map_zero]; exact Lp.coeFn_zero ℝ 2 volume)
  have h0 := congrFun
    ((Continuous.ae_eq_iff_eq (volume : Measure ℝ) (by fun_prop) continuous_zero).mp hae) 0
  simp at h0

/-- Standard Gaussian Sobolev witness `x ↦ exp (-x²)` in `W^{k,2}(ℝ)`. -/
def gaussianWkp (k : ℕ) : Wkp (volume : Measure ℝ) ⊤ 2 k := gaussianScaledWkp 1 zero_lt_one k

/-- The `L²` value of `gaussianWkp k` agrees a.e. with `exp (-x²)`. -/
theorem wkpValue1D_gaussianWkp_ae (k : ℕ) :
    (wkpValue1D k (gaussianWkp k) : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ Real.exp (-x ^ 2) := by
  simpa only [gaussianWkp, div_one] using wkpValue1D_gaussianScaledWkp_ae 1 zero_lt_one k

/-- Pointwise evaluation of `gaussianWkp k` (`k ≥ 1`) equals `exp (-x²)`. -/
theorem wkpEval1D_gaussianWkp {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    wkpEval1D k hk (gaussianWkp k) x = Real.exp (-x ^ 2) := by
  simpa only [gaussianWkp, div_one] using wkpEval1D_gaussianScaledWkp 1 zero_lt_one hk x

/-- Iterated weak derivatives of `gaussianWkp k` agree a.e. with `iteratedDeriv j`
of `exp (-x²)`. -/
theorem wkpIterDeriv1D_gaussianWkp_ae (j k : ℕ) (hjk : j ≤ k) :
    (wkpIterDeriv1D j k hjk (gaussianWkp k) : ℝ → ℝ) =ᵐ[volume]
      iteratedDeriv j (fun x : ℝ ↦ Real.exp (-x ^ 2)) := by
  simpa only [gaussianWkp, div_one] using
    wkpIterDeriv1D_gaussianScaledWkp_ae 1 zero_lt_one j k hjk

/-- `gaussianWkp k` is nonzero in `W^{k,2}(ℝ)`. -/
theorem gaussianWkp_ne_zero (k : ℕ) : gaussianWkp k ≠ 0 := gaussianScaledWkp_ne_zero 1 zero_lt_one k

end Papers.arxiv_2412_03091
