module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tea Martinić Bilać, Stjepan Meljanac,
   Salvatore Mignemi, "Generalized Triply Special Relativity models and their classical limit",
   arXiv:2407.10616 (v1), https://arxiv.org/abs/2407.10616v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10616.QuantumHeisenberg
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Smooth Momentum-Space Operator Representations and Maggiore Realization

This module constructs the canonical momentum-space differential-operator representation of the
4-dimensional Minkowski Heisenberg algebra on smooth wavefunctions over arbitrary open subsets
`U ⊆ ℝ⁴`, extends the Snyder and generalized Triply Special Relativity (TSR) realizations from
polynomials to general `C^∞` functions `φ₁(u), φ₂(u)` of `u = β² p²`, and specializes to the
non-polynomial square-root Maggiore model `φ₁(u) = √(1 - u), φ₂(u) = 0` on `{p | β² p² < 1}`,
all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_10616.SmoothWaveFun`, `Papers.arxiv_2407_10616.WaveOp`: smooth (`C^∞`)
  complex-valued momentum-space wavefunctions on `U ⊆ Spacetime` vanishing outside `U` and their
  associative unital `ℂ`-algebra `Module.End ℂ (SmoothWaveFun U)` of linear operators.
- `Papers.arxiv_2407_10616.mulSmoothOp`, `Papers.arxiv_2407_10616.schrodingerP`,
  `Papers.arxiv_2407_10616.schrodingerX`,
  `Papers.arxiv_2407_10616.isMinkowskiHeisenberg_schrodinger`,
  `Papers.arxiv_2407_10616.nontrivial_waveOp_of_nonempty`: smooth multiplication, canonical
  momentum and position operators, verification of `IsMinkowskiHeisenberg`, and non-triviality
  on non-empty domains.
- `Papers.arxiv_2407_10616.φOp`, `Papers.arxiv_2407_10616.lie_schrodingerX_φOp`,
  `Papers.arxiv_2407_10616.lie_minkowskiAlgDot_φOp`,
  `Papers.arxiv_2407_10616.smooth_snyder_lie_p`,
  `Papers.arxiv_2407_10616.smooth_snyder_isSnyderAlgebra`,
  `Papers.arxiv_2407_10616.smooth_tsr_isGeneralizedTSRRelations`: smooth (`C^∞`) functional
  calculus in `u = β² p²` and general `C^∞` Snyder and generalized TSR realizations.
- `Papers.arxiv_2407_10616.maggioreDomain`, `Papers.arxiv_2407_10616.maggiorePhi1`,
  `Papers.arxiv_2407_10616.maggioreH`, `Papers.arxiv_2407_10616.maggioreXHat`,
  `Papers.arxiv_2407_10616.maggiorePHat`, `Papers.arxiv_2407_10616.maggioreM`,
  `Papers.arxiv_2407_10616.maggiore_isSnyderAlgebra`,
  `Papers.arxiv_2407_10616.maggiore_isGeneralizedTSR`: Maggiore square-root model on the open
  domain `{p | β² p² < 1}`.
- `Papers.arxiv_2407_10616.maggiore_lie_xHat_pHat`,
  `Papers.arxiv_2407_10616.maggiore_lie_h_xHat`,
  `Papers.arxiv_2407_10616.maggiore_lie_h_pHat`,
  `Papers.arxiv_2407_10616.maggiore_paper_lie_xHat_pHat_false`,
  `Papers.arxiv_2407_10616.maggiore_paper_lie_h_xHat_false`,
  `Papers.arxiv_2407_10616.maggiore_paper_lie_h_pHat_false`: repaired nonlinear Maggiore TSR
  commutators and concrete operator refutations of the omitted-`i` display formulas.

## Source correspondence

From `main.tex` (`arXiv:2407.10616v1`):
- Section 2 (`\label{s-j}`, lines 172--189): general smooth Snyder realizations in `u = β² p²`,
  commutator `[x̂_μ, p_ν]`, Jacobi ODE compatibility condition, and Maggiore square-root
  specialization `φ₁(u) = √(1 - u), φ₂(u) = 0`.
- Section 3 (`\label{def}`, lines 196--208 and 230--241):
  generalized TSR realizations for smooth `φ₁, φ₂` and nonlinear Maggiore TSR commutators.

## Formalization Notes

In `main.tex` (`arXiv:2407.10616v1`), Section 3, lines 232 and
238--239, the factor of `i` multiplying `-α β M_{μν}` in `[x̂_μ, p̂_ν]` (present in `\eqref{s-1}`)
and the factor of `i` on the right-hand sides of `[h, x̂_μ]` and `[h, p̂_μ]` are omitted in the
displayed Maggiore equations: the true commutators are `[x̂_μ, p̂_ν] = i η_{μν} h - i α β M_{μν}`,
`[h, x̂_μ] = i β (α x̂_μ + β p̂_μ)`, and `[h, p̂_μ] = -i α (α x̂_μ + β p̂_μ)` (proved in
`maggiore_lie_xHat_pHat`, `maggiore_lie_h_xHat`, and `maggiore_lie_h_pHat`, with counterexamples
to the printed formulas on `WaveOp (maggioreDomain 1)` in `maggiore_paper_lie_xHat_pHat_false`,
`maggiore_paper_lie_h_xHat_false`, and `maggiore_paper_lie_h_pHat_false`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_10616

open scoped ContDiff Topology

private lemma indicator_eventuallyEq_nhds_spacetime {U : Set Spacetime}
    (hU : IsOpen U) (f : Spacetime → ℂ) {p : Spacetime} (hp : p ∈ U) :
    Set.indicator U f =ᶠ[𝓝 p] f :=
  Filter.eventuallyEq_of_mem (hU.mem_nhds hp) fun _ hq ↦ Set.indicator_of_mem hq f

/-- Complexification of a `C^∞` real-valued function on `s` remains `C^∞` over `ℝ`. -/
theorem contDiffOn_complexOfReal {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {s : Set α} {f : α → ℝ} (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun x ↦ (f x : ℂ)) s :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn hf).congr fun _ _ ↦ rfl

/-! ### Momentum-Space Smooth Wavefunctions and Operator Algebra -/

/-- Smooth (`C^∞`) complex-valued momentum-space wavefunctions on a subset `U` of `Spacetime`,
canonically extended by zero outside `U`. -/
structure SmoothWaveFun (U : Set Spacetime) : Type where
  /-- Underlying momentum-space wavefunction `Spacetime → ℂ`. -/
  toFun : Spacetime → ℂ
  /-- Smoothness (`C^∞` over `ℝ`) on `U`. -/
  contDiffOn' : ContDiffOn ℝ ∞ toFun U
  /-- Vanishing outside `U` so wavefunction equality matches equality on `U`. -/
  eq_zero_of_not_mem' : ∀ p ∉ U, toFun p = 0

/-- Function-like coercion from `SmoothWaveFun U` to `Spacetime → ℂ`. -/
instance (U : Set Spacetime) : FunLike (SmoothWaveFun U) Spacetime ℂ where
  coe := SmoothWaveFun.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `SmoothWaveFun U`. -/
@[ext]
theorem SmoothWaveFun.ext {U : Set Spacetime} {ψ χ : SmoothWaveFun U}
    (h : ∀ p : Spacetime, ψ p = χ p) : ψ = χ :=
  DFunLike.ext ψ χ h

/-- Definitional unfolding of coercion from `SmoothWaveFun U` to `Spacetime → ℂ`. -/
theorem SmoothWaveFun.coe_def {U : Set Spacetime} (ψ : SmoothWaveFun U) :
    (ψ : Spacetime → ℂ) = ψ.toFun := rfl

@[simp]
theorem SmoothWaveFun.coe_mk {U : Set Spacetime} (f : Spacetime → ℂ)
    (hf : ContDiffOn ℝ ∞ f U) (h0 : ∀ p ∉ U, f p = 0) :
    ((⟨f, hf, h0⟩ : SmoothWaveFun U) : Spacetime → ℂ) = f := rfl

/-- Every element of `SmoothWaveFun U` is `C^∞` on `U`. -/
theorem SmoothWaveFun.contDiffOn {U : Set Spacetime} (ψ : SmoothWaveFun U) :
    ContDiffOn ℝ ∞ ψ U := ψ.contDiffOn'

@[simp]
theorem SmoothWaveFun.eq_zero_of_not_mem {U : Set Spacetime} (ψ : SmoothWaveFun U)
    {p : Spacetime} (hp : p ∉ U) : ψ p = 0 := ψ.eq_zero_of_not_mem' p hp

/-- Construct an element of `SmoothWaveFun U` from any function that is `C^∞` on `U` by
extending by zero outside `U`. -/
def SmoothWaveFun.ofContDiffOn {U : Set Spacetime} (f : Spacetime → ℂ)
    (hf : ContDiffOn ℝ ∞ f U) : SmoothWaveFun U where
  toFun := Set.indicator U f
  contDiffOn' := hf.congr fun _ hp ↦ Set.indicator_of_mem hp f
  eq_zero_of_not_mem' _ hp := Set.indicator_of_notMem hp f

/-- Definitional unfolding of `SmoothWaveFun.ofContDiffOn`. -/
theorem SmoothWaveFun.ofContDiffOn_def {U : Set Spacetime} (f : Spacetime → ℂ)
    (hf : ContDiffOn ℝ ∞ f U) :
    (SmoothWaveFun.ofContDiffOn f hf : Spacetime → ℂ) = Set.indicator U f := by rfl

@[simp]
theorem SmoothWaveFun.ofContDiffOn_apply {U : Set Spacetime} (f : Spacetime → ℂ)
    (hf : ContDiffOn ℝ ∞ f U) (p : Spacetime) :
    SmoothWaveFun.ofContDiffOn f hf p = Set.indicator U f p := by rfl

/-- Pointwise evaluation of `SmoothWaveFun.ofContDiffOn` inside `U`. -/
theorem SmoothWaveFun.ofContDiffOn_apply_of_mem {U : Set Spacetime} {f : Spacetime → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) {p : Spacetime} (hp : p ∈ U) :
    SmoothWaveFun.ofContDiffOn f hf p = f p := by
  rw [SmoothWaveFun.ofContDiffOn_apply]; exact Set.indicator_of_mem hp f

/-- Pointwise evaluation of `SmoothWaveFun.ofContDiffOn` outside `U`. -/
theorem SmoothWaveFun.ofContDiffOn_apply_of_notMem {U : Set Spacetime} {f : Spacetime → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) {p : Spacetime} (hp : p ∉ U) :
    SmoothWaveFun.ofContDiffOn f hf p = 0 := by
  rw [SmoothWaveFun.ofContDiffOn_apply]; exact Set.indicator_of_notMem hp f

/-- Pointwise additive group structure on `SmoothWaveFun U`. -/
instance (U : Set Spacetime) : AddCommGroup (SmoothWaveFun U) where
  zero := ⟨fun _ ↦ 0, contDiffOn_const, fun _ _ ↦ rfl⟩
  add ψ χ := ⟨fun p ↦ ψ p + χ p, ψ.contDiffOn.add χ.contDiffOn,
    fun p hp ↦ by simp [ψ.eq_zero_of_not_mem hp, χ.eq_zero_of_not_mem hp]⟩
  neg ψ := ⟨fun p ↦ -ψ p, ψ.contDiffOn.neg, fun p hp ↦ by simp [ψ.eq_zero_of_not_mem hp]⟩
  sub ψ χ := ⟨fun p ↦ ψ p - χ p, ψ.contDiffOn.sub χ.contDiffOn,
    fun p hp ↦ by simp [ψ.eq_zero_of_not_mem hp, χ.eq_zero_of_not_mem hp]⟩
  nsmul n ψ := ⟨fun p ↦ (n : ℂ) * ψ p, contDiffOn_const.mul ψ.contDiffOn,
    fun p hp ↦ by simp [ψ.eq_zero_of_not_mem hp]⟩
  zsmul z ψ := ⟨fun p ↦ (z : ℂ) * ψ p, contDiffOn_const.mul ψ.contDiffOn,
    fun p hp ↦ by simp [ψ.eq_zero_of_not_mem hp]⟩
  nsmul_zero ψ := by ext p; change (0 : ℕ) * ψ p = 0; simp
  nsmul_succ n ψ := by
    ext p; change ((n + 1 : ℕ) : ℂ) * ψ p = (n : ℂ) * ψ p + ψ p; push_cast; ring
  zsmul_zero' ψ := by ext p; change ((0 : ℤ) : ℂ) * ψ p = 0; simp
  zsmul_succ' n ψ := by
    ext p; change ((Int.ofNat n.succ : ℤ) : ℂ) * ψ p = ((Int.ofNat n : ℤ) : ℂ) * ψ p + ψ p
    simp; ring
  zsmul_neg' n ψ := by
    ext p; change ((Int.negSucc n : ℤ) : ℂ) * ψ p = -(((Int.ofNat n.succ : ℤ) : ℂ) * ψ p)
    simp [Int.negSucc_eq]; ring
  add_assoc a b c := by ext p; exact add_assoc _ _ _
  zero_add a := by ext p; exact zero_add _
  add_zero a := by ext p; exact add_zero _
  neg_add_cancel a := by ext p; exact neg_add_cancel _
  add_comm a b := by ext p; exact add_comm _ _
  sub_eq_add_neg a b := by ext p; exact sub_eq_add_neg _ _

/-- Pointwise `ℂ`-module structure on `SmoothWaveFun U`. -/
instance (U : Set Spacetime) : Module ℂ (SmoothWaveFun U) where
  smul c ψ := ⟨fun p ↦ c * ψ p, contDiffOn_const.mul ψ.contDiffOn,
    fun p hp ↦ by simp [ψ.eq_zero_of_not_mem hp]⟩
  one_smul ψ := by ext p; exact one_mul _
  mul_smul a b ψ := by ext p; exact mul_assoc _ _ _
  smul_zero a := by ext p; exact mul_zero _
  smul_add a ψ χ := by ext p; exact mul_add _ _ _
  add_smul a b ψ := by ext p; exact add_mul _ _ _
  zero_smul ψ := by ext p; exact zero_mul _

@[simp]
theorem SmoothWaveFun.zero_apply {U : Set Spacetime} (p : Spacetime) :
    (0 : SmoothWaveFun U) p = 0 := by rfl

@[simp]
theorem SmoothWaveFun.add_apply {U : Set Spacetime} (ψ χ : SmoothWaveFun U) (p : Spacetime) :
    (ψ + χ) p = ψ p + χ p := by rfl

@[simp]
theorem SmoothWaveFun.neg_apply {U : Set Spacetime} (ψ : SmoothWaveFun U) (p : Spacetime) :
    (-ψ) p = -ψ p := by rfl

@[simp]
theorem SmoothWaveFun.sub_apply {U : Set Spacetime} (ψ χ : SmoothWaveFun U) (p : Spacetime) :
    (ψ - χ) p = ψ p - χ p := by rfl

@[simp]
theorem SmoothWaveFun.smul_apply {U : Set Spacetime} (c : ℂ) (ψ : SmoothWaveFun U)
    (p : Spacetime) : (c • ψ) p = c * ψ p := by rfl

/-- Associative unital `ℂ`-algebra `End_ℂ(SmoothWaveFun U)` of linear quantum operators on
smooth momentum-space wavefunctions supported in `U`. -/
abbrev WaveOp (U : Set Spacetime) : Type := Module.End ℂ (SmoothWaveFun U)

/-! ### Multiplication Operators and Canonical Schrödinger Representation -/

/-- Multiplication operator on `SmoothWaveFun U` induced by a smooth function `f : Spacetime → ℂ`
on `U`. -/
def mulSmoothOp (U : Set Spacetime) (f : Spacetime → ℂ)
    (hf : ContDiffOn ℝ ∞ f U) : WaveOp U where
  toFun ψ := SmoothWaveFun.ofContDiffOn (fun p ↦ f p * ψ p) (hf.mul ψ.contDiffOn)
  map_add' ψ₁ ψ₂ := by ext p; by_cases hp : p ∈ U <;> simp [hp, mul_add]
  map_smul' c ψ := by ext p; by_cases hp : p ∈ U <;> simp [hp, mul_left_comm]

/-- Definitional unfolding of `mulSmoothOp` on a wavefunction. -/
theorem mulSmoothOp_def (U : Set Spacetime) (f : Spacetime → ℂ)
    (hf : ContDiffOn ℝ ∞ f U) (ψ : SmoothWaveFun U) :
    mulSmoothOp U f hf ψ =
      SmoothWaveFun.ofContDiffOn (fun p ↦ f p * ψ p) (hf.mul ψ.contDiffOn) := by rfl

@[simp]
theorem mulSmoothOp_apply (U : Set Spacetime) (f : Spacetime → ℂ)
    (hf : ContDiffOn ℝ ∞ f U) (ψ : SmoothWaveFun U) (p : Spacetime) :
    mulSmoothOp U f hf ψ p = Set.indicator U (fun q ↦ f q * ψ q) p := by rfl

/-- Evaluation of `mulSmoothOp` at a point `p ∈ U`. -/
theorem mulSmoothOp_apply_of_mem {U : Set Spacetime} (f : Spacetime → ℂ)
    (hf : ContDiffOn ℝ ∞ f U) (ψ : SmoothWaveFun U) {p : Spacetime} (hp : p ∈ U) :
    mulSmoothOp U f hf ψ p = f p * ψ p := by
  rw [mulSmoothOp_apply]; exact Set.indicator_of_mem hp _

/-- Evaluation of `mulSmoothOp` outside `U`. -/
theorem mulSmoothOp_apply_of_notMem {U : Set Spacetime} (f : Spacetime → ℂ)
    (hf : ContDiffOn ℝ ∞ f U) (ψ : SmoothWaveFun U) {p : Spacetime} (hp : p ∉ U) :
    mulSmoothOp U f hf ψ p = 0 := by
  rw [mulSmoothOp_apply]; exact Set.indicator_of_notMem hp _

private lemma mulSmoothOp_congr {U : Set Spacetime} {f g : Spacetime → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hfg : ∀ p ∈ U, f p = g p) :
    mulSmoothOp U f hf = mulSmoothOp U g hg := by
  ext ψ p; by_cases hp : p ∈ U <;> simp [hp, hfg]

private lemma mulSmoothOp_one (U : Set Spacetime) :
    mulSmoothOp U (fun _ ↦ 1) contDiffOn_const = (1 : WaveOp U) := by
  ext ψ p; rw [one_apply_eq_self]
  by_cases hp : p ∈ U
  · simp [hp]
  · simp [hp, ψ.eq_zero_of_not_mem hp]

private lemma mulSmoothOp_zero (U : Set Spacetime) :
    mulSmoothOp U (fun _ ↦ 0) contDiffOn_const = (0 : WaveOp U) := by
  ext ψ p; by_cases hp : p ∈ U <;> simp [hp]

private lemma mulSmoothOp_smul (U : Set Spacetime) (c : ℂ) (f : Spacetime → ℂ)
    (hf : ContDiffOn ℝ ∞ f U) :
    c • mulSmoothOp U f hf = mulSmoothOp U (fun p ↦ c * f p) (contDiffOn_const.mul hf) := by
  ext ψ p; by_cases hp : p ∈ U <;> simp [hp, mul_assoc]

private lemma mulSmoothOp_sub (U : Set Spacetime) (f g : Spacetime → ℂ)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    mulSmoothOp U f hf - mulSmoothOp U g hg =
      mulSmoothOp U (fun p ↦ f p - g p) (hf.sub hg) := by
  ext ψ p; by_cases hp : p ∈ U <;> simp [hp, sub_mul]

/-- Composition of smooth multiplication operators corresponds to pointwise multiplication. -/
theorem mulSmoothOp_mul (U : Set Spacetime) (f g : Spacetime → ℂ)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    mulSmoothOp U f hf * mulSmoothOp U g hg =
      mulSmoothOp U (fun p ↦ f p * g p) (hf.mul hg) := by
  ext ψ p; rw [mul_apply_eq_comp]; by_cases hp : p ∈ U <;> simp [hp, mul_assoc]

/-- Any two smooth multiplication operators commute in `WaveOp U`. -/
theorem mulSmoothOp_comm (U : Set Spacetime) (f g : Spacetime → ℂ)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    mulSmoothOp U f hf * mulSmoothOp U g hg = mulSmoothOp U g hg * mulSmoothOp U f hf := by
  rw [mulSmoothOp_mul, mulSmoothOp_mul]
  exact mulSmoothOp_congr _ _ fun p _ ↦ mul_comm (f p) (g p)

/-- Any two smooth multiplication operators have vanishing commutator in `WaveOp U`. -/
theorem lie_mulSmoothOp (U : Set Spacetime) (f g : Spacetime → ℂ)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ⁅mulSmoothOp U f hf, mulSmoothOp U g hg⁆ = 0 := by
  rw [Ring.lie_def, mulSmoothOp_comm, sub_self]

/-- Smoothness (`C^∞`) of the complexified momentum coordinate `p ↦ (p μ : ℂ)`. -/
theorem contDiffOn_coordComplex (U : Set Spacetime) (μ : Fin 4) :
    ContDiffOn ℝ ∞ (fun p : Spacetime ↦ (p μ : ℂ)) U :=
  contDiffOn_complexOfReal
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) μ).contDiff.contDiffOn

/-- Canonical momentum multiplication operator `(p_μ ψ)(p) = p_μ ψ(p)` on `SmoothWaveFun U`. -/
def schrodingerP (U : Set Spacetime) (μ : Fin 4) : WaveOp U :=
  mulSmoothOp U (fun p ↦ (p μ : ℂ)) (contDiffOn_coordComplex U μ)

/-- Definitional unfolding of `schrodingerP`. -/
theorem schrodingerP_def (U : Set Spacetime) (μ : Fin 4) :
    schrodingerP U μ = mulSmoothOp U (fun p ↦ (p μ : ℂ)) (contDiffOn_coordComplex U μ) := by rfl

/-- Pointwise evaluation of `schrodingerP` inside `U`. -/
theorem schrodingerP_apply_of_mem {U : Set Spacetime} (μ : Fin 4) (ψ : SmoothWaveFun U)
    {p : Spacetime} (hp : p ∈ U) :
    schrodingerP U μ ψ p = (p μ : ℂ) * ψ p := by
  rw [schrodingerP_def]; exact mulSmoothOp_apply_of_mem _ _ ψ hp

/-- Pointwise evaluation of `schrodingerP` outside `U`. -/
theorem schrodingerP_apply_of_notMem {U : Set Spacetime} (μ : Fin 4) (ψ : SmoothWaveFun U)
    {p : Spacetime} (hp : p ∉ U) :
    schrodingerP U μ ψ p = 0 := by
  rw [schrodingerP_def]; exact mulSmoothOp_apply_of_notMem _ _ ψ hp

/-- Smoothness of the `μ`-th partial derivative on an open subset `U ⊆ Spacetime`. -/
theorem contDiffOn_fderiv_single {U : Set Spacetime} (hU : IsOpen U)
    {f : Spacetime → ℂ} (hf : ContDiffOn ℝ ∞ f U) (μ : Fin 4) :
    ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ f p (Pi.single μ 1)) U :=
  (ContinuousLinearMap.apply ℝ ℂ (Pi.single μ (1 : ℝ))).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen hU (by simp))

private lemma differentiableAt_of_contDiffOn {U : Set Spacetime} (hU : IsOpen U)
    {f : Spacetime → ℂ} (hf : ContDiffOn ℝ ∞ f U) {p : Spacetime} (hp : p ∈ U) :
    DifferentiableAt ℝ f p :=
  (hf.differentiableOn (by simp) p hp).differentiableAt (hU.mem_nhds hp)

/-- Canonical momentum-space position operator `(x_μ ψ)(p) = i η_{μμ} ∂_{p_μ} ψ(p)` on an open
subset `U ⊆ Spacetime`. -/
def schrodingerX (U : Set Spacetime) (hU : IsOpen U) (μ : Fin 4) : WaveOp U where
  toFun ψ := SmoothWaveFun.ofContDiffOn
    (fun p ↦ (Complex.I * (minkowskiSign μ : ℂ)) * fderiv ℝ ψ p (Pi.single μ 1))
    (contDiffOn_const.mul (contDiffOn_fderiv_single hU ψ.contDiffOn μ))
  map_add' ψ₁ ψ₂ := by
    ext p
    by_cases hp : p ∈ U
    · simp only [SmoothWaveFun.ofContDiffOn_apply_of_mem _ hp, SmoothWaveFun.add_apply]
      have hd₁ := differentiableAt_of_contDiffOn hU ψ₁.contDiffOn hp
      have hd₂ := differentiableAt_of_contDiffOn hU ψ₂.contDiffOn hp
      rw [show (⇑(ψ₁ + ψ₂) : Spacetime → ℂ) = fun q ↦ ψ₁ q + ψ₂ q from
        funext fun q ↦ SmoothWaveFun.add_apply ψ₁ ψ₂ q,
        fderiv_fun_add hd₁ hd₂, add_apply, mul_add]
    · simp [hp]
  map_smul' c ψ := by
    ext p
    by_cases hp : p ∈ U
    · simp only [RingHom.id_apply, SmoothWaveFun.ofContDiffOn_apply_of_mem _ hp,
        SmoothWaveFun.smul_apply]
      have hd := differentiableAt_of_contDiffOn hU ψ.contDiffOn hp
      rw [show (⇑(c • ψ) : Spacetime → ℂ) = fun q ↦ c * ψ q from
        funext fun q ↦ SmoothWaveFun.smul_apply c ψ q,
        fderiv_const_mul hd, smul_apply, smul_eq_mul]
      ring
    · simp [hp]

/-- Definitional unfolding of `schrodingerX` on a wavefunction. -/
theorem schrodingerX_def (U : Set Spacetime) (hU : IsOpen U) (μ : Fin 4)
    (ψ : SmoothWaveFun U) :
    schrodingerX U hU μ ψ = SmoothWaveFun.ofContDiffOn
      (fun p ↦ (Complex.I * (minkowskiSign μ : ℂ)) * fderiv ℝ ψ p (Pi.single μ 1))
      (contDiffOn_const.mul (contDiffOn_fderiv_single hU ψ.contDiffOn μ)) := by rfl

/-- Pointwise evaluation of `schrodingerX` inside `U`. -/
theorem schrodingerX_apply_of_mem {U : Set Spacetime} (hU : IsOpen U) (μ : Fin 4)
    (ψ : SmoothWaveFun U) {p : Spacetime} (hp : p ∈ U) :
    schrodingerX U hU μ ψ p =
      (Complex.I * (minkowskiSign μ : ℂ)) * fderiv ℝ ψ p (Pi.single μ 1) := by
  rw [schrodingerX_def]; exact SmoothWaveFun.ofContDiffOn_apply_of_mem _ hp

/-- Pointwise evaluation of `schrodingerX` outside `U`. -/
theorem schrodingerX_apply_of_notMem {U : Set Spacetime} (hU : IsOpen U) (μ : Fin 4)
    (ψ : SmoothWaveFun U) {p : Spacetime} (hp : p ∉ U) :
    schrodingerX U hU μ ψ p = 0 := by
  rw [schrodingerX_def]; exact SmoothWaveFun.ofContDiffOn_apply_of_notMem _ hp

private lemma fderiv_dir_comm_spacetime {f : Spacetime → ℂ} {p : Spacetime}
    (hf : ContDiffAt ℝ ∞ f p) (u v : Spacetime) :
    fderiv ℝ (fun q ↦ fderiv ℝ f q u) p v = fderiv ℝ (fun q ↦ fderiv ℝ f q v) p u := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).differentiableAt one_ne_zero
  have h2 : ∀ z, fderiv ℝ (fun q ↦ fderiv ℝ f q z) p =
      (ContinuousLinearMap.apply ℝ ℂ z).comp (fderiv ℝ (fderiv ℝ f) p) := fun z ↦
    ((ContinuousLinearMap.apply ℝ ℂ z).hasFDerivAt.comp p h1.hasFDerivAt).fderiv
  rw [h2 u, h2 v]
  exact (hf.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ ∞)).eq v u

/-- Commutator of `schrodingerX U hU μ` with any smooth multiplication operator
`mulSmoothOp U f hf` equals multiplication by `i η_{μμ} ∂_{p_μ} f`. -/
theorem lie_schrodingerX_mulSmoothOp {U : Set Spacetime} (hU : IsOpen U) (μ : Fin 4)
    (f : Spacetime → ℂ) (hf : ContDiffOn ℝ ∞ f U) :
    ⁅schrodingerX U hU μ, mulSmoothOp U f hf⁆ =
      mulSmoothOp U
        (fun p ↦ (Complex.I * (minkowskiSign μ : ℂ)) * fderiv ℝ f p (Pi.single μ 1))
        (contDiffOn_const.mul (contDiffOn_fderiv_single hU hf μ)) := by
  ext ψ p
  rw [Ring.lie_def, LinearMap.sub_apply, SmoothWaveFun.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp]
  by_cases hp : p ∈ U
  · rw [schrodingerX_apply_of_mem hU μ _ hp, mulSmoothOp_apply_of_mem f hf _ hp,
      schrodingerX_apply_of_mem hU μ ψ hp, mulSmoothOp_apply_of_mem _ _ ψ hp]
    have heq : (mulSmoothOp U f hf ψ : Spacetime → ℂ) =ᶠ[𝓝 p] fun q ↦ f q * ψ q :=
      indicator_eventuallyEq_nhds_spacetime hU (fun q ↦ f q * ψ q) hp
    have hdf := differentiableAt_of_contDiffOn hU hf hp
    have hdψ := differentiableAt_of_contDiffOn hU ψ.contDiffOn hp
    rw [heq.fderiv_eq, fderiv_fun_mul hdf hdψ, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring
  · simp [schrodingerX_apply_of_notMem hU μ _ hp, mulSmoothOp_apply_of_notMem _ _ _ hp]

/-- Canonical momentum-space operators `(schrodingerX U hU, schrodingerP U)` satisfy the
4-dimensional Minkowski Heisenberg commutation relations on any open domain `U`. -/
theorem isMinkowskiHeisenberg_schrodinger (U : Set Spacetime) (hU : IsOpen U) :
    IsMinkowskiHeisenberg (schrodingerX U hU) (schrodingerP U) := by
  rw [isMinkowskiHeisenberg_def]
  refine ⟨fun μ ν ↦ ?_, fun μ ν ↦ ?_, fun μ ν ↦ ?_⟩
  · rw [Ring.lie_def]
    ext ψ p
    rw [LinearMap.sub_apply, SmoothWaveFun.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      LinearMap.zero_apply, SmoothWaveFun.zero_apply]
    by_cases hp : p ∈ U
    · rw [schrodingerX_apply_of_mem hU μ _ hp, schrodingerX_apply_of_mem hU ν _ hp]
      have heqν : (schrodingerX U hU ν ψ : Spacetime → ℂ) =ᶠ[𝓝 p]
          fun q ↦ (Complex.I * (minkowskiSign ν : ℂ)) * fderiv ℝ ψ q (Pi.single ν 1) := by
        rw [schrodingerX_def, SmoothWaveFun.ofContDiffOn_def]
        exact indicator_eventuallyEq_nhds_spacetime hU _ hp
      have heqμ : (schrodingerX U hU μ ψ : Spacetime → ℂ) =ᶠ[𝓝 p]
          fun q ↦ (Complex.I * (minkowskiSign μ : ℂ)) * fderiv ℝ ψ q (Pi.single μ 1) := by
        rw [schrodingerX_def, SmoothWaveFun.ofContDiffOn_def]
        exact indicator_eventuallyEq_nhds_spacetime hU _ hp
      have hdν :=
        differentiableAt_of_contDiffOn hU (contDiffOn_fderiv_single hU ψ.contDiffOn ν) hp
      have hdμ :=
        differentiableAt_of_contDiffOn hU (contDiffOn_fderiv_single hU ψ.contDiffOn μ) hp
      rw [heqν.fderiv_eq, heqμ.fderiv_eq, fderiv_const_mul hdν, fderiv_const_mul hdμ,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        fderiv_dir_comm_spacetime (ψ.contDiffOn.contDiffAt (hU.mem_nhds hp))]
      ring
    · simp [schrodingerX_apply_of_notMem hU _ _ hp]
  · rw [schrodingerP_def, schrodingerP_def]; exact lie_mulSmoothOp U _ _ _ _
  · rw [schrodingerP_def, lie_schrodingerX_mulSmoothOp, ← mulSmoothOp_one U, mulSmoothOp_smul]
    refine mulSmoothOp_congr _ _ fun p _ ↦ ?_
    have hd : HasFDerivAt (fun q : Spacetime ↦ (q ν : ℂ))
        (Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) ν)) p :=
      (Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) ν)).hasFDerivAt
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Complex.ofRealCLM_apply, Pi.single_apply, minkowskiMetric_def]
    rcases eq_or_ne ν μ with rfl | hne
    · simp
    · simp [hne, hne.symm]

/-- On any non-empty subset `U ⊆ Spacetime`, the operator algebra `WaveOp U` is nontrivial. -/
theorem nontrivial_waveOp_of_nonempty {U : Set Spacetime} (hne : U.Nonempty) :
    Nontrivial (WaveOp U) := by
  rcases hne with ⟨p₀, hp₀⟩
  refine ⟨1, 0, fun h10 ↦ ?_⟩
  let ψ₀ : SmoothWaveFun U := SmoothWaveFun.ofContDiffOn (fun _ ↦ 1) contDiffOn_const
  have hval : (1 : WaveOp U) ψ₀ p₀ = (0 : WaveOp U) ψ₀ p₀ := by rw [h10]
  rw [one_apply_eq_self, LinearMap.zero_apply, SmoothWaveFun.zero_apply,
    SmoothWaveFun.ofContDiffOn_apply_of_mem contDiffOn_const hp₀] at hval
  exact one_ne_zero hval

/-! ### Smooth (`C^∞`) Functional Calculus in `u = β² p²` and Realizations -/

/-- Smoothness (`C^∞`) of the scaled Lorentzian squared norm `p ↦ β² p²`. -/
theorem contDiff_scaledNormSq (β : ℝ) :
    ContDiff ℝ ∞ (fun p : Spacetime ↦ β ^ 2 * minkowskiNormSq p) :=
  contDiff_const.mul (contDiff_minkowskiNormSq.of_le le_top)

private lemma hasFDerivAt_scaledNormSq (β : ℝ) (p : Spacetime) :
    HasFDerivAt (fun q : Spacetime ↦ β ^ 2 * minkowskiNormSq q)
      (((2 * β ^ 2) • minkowskiPairCLM 0 p).comp
        ((0 : Spacetime →L[ℝ] Spacetime).prod
          (ContinuousLinearMap.id ℝ Spacetime))) p := by
  have hid : HasFDerivAt (fun q : Spacetime ↦ ((0 : Spacetime), q))
      ((0 : Spacetime →L[ℝ] Spacetime).prod (ContinuousLinearMap.id ℝ Spacetime)) p :=
    (hasFDerivAt_const (0 : Spacetime) p).prodMk
      (ContinuousLinearMap.id ℝ Spacetime).hasFDerivAt
  have hcomp := (hasFDerivAt_phaseU β 0 p).comp p hid
  have heq : (phaseU β ∘ fun q : Spacetime ↦ ((0 : Spacetime), q)) =
      fun q : Spacetime ↦ β ^ 2 * minkowskiNormSq q :=
    funext fun q ↦ phaseU_def β (0, q)
  rwa [heq] at hcomp

private lemma fderiv_scaledNormSq_single (β : ℝ) (p : Spacetime) (μ : Fin 4) :
    fderiv ℝ (fun q : Spacetime ↦ β ^ 2 * minkowskiNormSq q) p (Pi.single μ 1) =
      2 * β ^ 2 * minkowskiSign μ * p μ := by
  rw [(hasFDerivAt_scaledNormSq β p).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply, smul_apply,
    minkowskiPairCLM_apply, minkowskiDot_zero_left, zero_add, smul_eq_mul, minkowskiDot_def]
  have hsum : (∑ ν : Fin 4, minkowskiSign ν * p ν * (Pi.single μ (1 : ℝ) : Spacetime) ν) =
      minkowskiSign μ * p μ := by
    rw [Finset.sum_eq_single μ]
    · simp
    · intro ν _ hνμ; simp [Pi.single_eq_of_ne hνμ]
    · intro hμ; exact absurd (Finset.mem_univ μ) hμ
  rw [hsum]; ring

/-- Smooth multiplication operator `φ(β² p²)` on `SmoothWaveFun U` attached to a real-valued
`C^∞` function `φ : ℝ → ℝ` on `I` when `β² p² ∈ I` for all `p ∈ U`. -/
def φOp (U : Set Spacetime) (β : ℝ) {I : Set ℝ} (φ : ℝ → ℝ)
    (hφ : ContDiffOn ℝ ∞ φ I) (hUI : ∀ p ∈ U, β ^ 2 * minkowskiNormSq p ∈ I) : WaveOp U :=
  mulSmoothOp U (fun p ↦ (φ (β ^ 2 * minkowskiNormSq p) : ℂ))
    (contDiffOn_complexOfReal (hφ.comp (contDiff_scaledNormSq β).contDiffOn hUI))

/-- Definitional unfolding of `φOp`. -/
theorem φOp_def (U : Set Spacetime) (β : ℝ) {I : Set ℝ} (φ : ℝ → ℝ)
    (hφ : ContDiffOn ℝ ∞ φ I) (hUI : ∀ p ∈ U, β ^ 2 * minkowskiNormSq p ∈ I) :
    φOp U β φ hφ hUI =
      mulSmoothOp U (fun p ↦ (φ (β ^ 2 * minkowskiNormSq p) : ℂ))
        (contDiffOn_complexOfReal (hφ.comp (contDiff_scaledNormSq β).contDiffOn hUI)) := by rfl

/-- Pointwise evaluation of `φOp` inside `U`. -/
theorem φOp_apply_of_mem {U : Set Spacetime} (β : ℝ) {I : Set ℝ} (φ : ℝ → ℝ)
    (hφ : ContDiffOn ℝ ∞ φ I) (hUI : ∀ p ∈ U, β ^ 2 * minkowskiNormSq p ∈ I)
    (ψ : SmoothWaveFun U) {p : Spacetime} (hp : p ∈ U) :
    φOp U β φ hφ hUI ψ p = (φ (β ^ 2 * minkowskiNormSq p) : ℂ) * ψ p := by
  rw [φOp_def]; exact mulSmoothOp_apply_of_mem _ _ ψ hp

/-- Pointwise evaluation of `φOp` outside `U`. -/
theorem φOp_apply_of_notMem {U : Set Spacetime} (β : ℝ) {I : Set ℝ} (φ : ℝ → ℝ)
    (hφ : ContDiffOn ℝ ∞ φ I) (hUI : ∀ p ∈ U, β ^ 2 * minkowskiNormSq p ∈ I)
    (ψ : SmoothWaveFun U) {p : Spacetime} (hp : p ∉ U) :
    φOp U β φ hφ hUI ψ p = 0 := by
  rw [φOp_def]; exact mulSmoothOp_apply_of_notMem _ _ ψ hp

private lemma minkowskiAlgSq_schrodingerP (U : Set Spacetime) :
    minkowskiAlgSq (schrodingerP U) =
      mulSmoothOp U (fun p ↦ (minkowskiNormSq p : ℂ))
        (contDiffOn_complexOfReal (contDiff_minkowskiNormSq.of_le le_top).contDiffOn) := by
  rw [minkowskiAlgSq_def, minkowskiAlgDot_def]
  ext ψ p
  by_cases hp : p ∈ U
  · have hsum : ∀ s : Finset (Fin 4),
        (∑ μ ∈ s, (minkowskiSign μ : ℂ) • (schrodingerP U μ * schrodingerP U μ)) ψ p =
          (∑ μ ∈ s, (minkowskiSign μ : ℂ) * (p μ : ℂ) * (p μ : ℂ)) * ψ p := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons μ s hμ ih =>
        rw [Finset.sum_cons, Finset.sum_cons, LinearMap.add_apply, SmoothWaveFun.add_apply, ih,
          LinearMap.smul_apply, SmoothWaveFun.smul_apply, mul_apply_eq_comp,
          schrodingerP_apply_of_mem μ _ hp, schrodingerP_apply_of_mem μ ψ hp]
        ring
    rw [hsum Finset.univ, mulSmoothOp_apply_of_mem _ _ ψ hp, minkowskiNormSq_def,
      minkowskiDot_def]
    push_cast; rfl
  · have hsum0 : ∀ s : Finset (Fin 4),
        (∑ μ ∈ s, (minkowskiSign μ : ℂ) • (schrodingerP U μ * schrodingerP U μ)) ψ p = 0 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons μ s hμ ih =>
        rw [Finset.sum_cons, LinearMap.add_apply, SmoothWaveFun.add_apply, ih, add_zero,
          LinearMap.smul_apply, SmoothWaveFun.smul_apply, mul_apply_eq_comp,
          schrodingerP_apply_of_notMem μ _ hp, mul_zero]
    rw [hsum0 Finset.univ, mulSmoothOp_apply_of_notMem _ _ ψ hp]

/-- Smooth functional calculus commutator `[x_μ, φ(β² p²)] = 2 i β² p_μ φ'(β² p²)`. -/
theorem lie_schrodingerX_φOp {U : Set Spacetime} (hU : IsOpen U) (β : ℝ) {I : Set ℝ}
    (hI : IsOpen I) (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ ∞ φ I)
    (hUI : ∀ p ∈ U, β ^ 2 * minkowskiNormSq p ∈ I) (μ : Fin 4) :
    ⁅schrodingerX U hU μ, φOp U β φ hφ hUI⁆ =
      (2 * Complex.I * ((β ^ 2 : ℝ) : ℂ)) •
        (schrodingerP U μ *
          φOp U β (deriv φ) (ContDiffOn.deriv_of_isOpen hφ hI (by simp)) hUI) := by
  rw [φOp_def, φOp_def, schrodingerP_def, lie_schrodingerX_mulSmoothOp, mulSmoothOp_mul,
    mulSmoothOp_smul]
  refine mulSmoothOp_congr _ _ fun p hp ↦ ?_
  have hφ_diff : DifferentiableAt ℝ φ (β ^ 2 * minkowskiNormSq p) :=
    (hφ.differentiableOn (by simp) _ (hUI p hp)).differentiableAt (hI.mem_nhds (hUI p hp))
  have hreal := hφ_diff.hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_scaledNormSq β p)
  have hcplx : HasFDerivAt (fun q : Spacetime ↦ (φ (β ^ 2 * minkowskiNormSq q) : ℂ))
      (Complex.ofRealCLM.comp
        (deriv φ (β ^ 2 * minkowskiNormSq p) •
          (((2 * β ^ 2) • minkowskiPairCLM 0 p).comp
            ((0 : Spacetime →L[ℝ] Spacetime).prod
              (ContinuousLinearMap.id ℝ Spacetime))))) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p hreal
  rw [hcplx.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
    ← (hasFDerivAt_scaledNormSq β p).fderiv, fderiv_scaledNormSq_single,
    Complex.ofRealCLM_apply, smul_eq_mul]
  have hsq : (minkowskiSign μ : ℂ) * (minkowskiSign μ : ℂ) = 1 := by
    exact_mod_cast minkowskiSign_mul_self μ
  push_cast
  set d : ℂ := Complex.ofReal (deriv φ (β ^ 2 * minkowskiNormSq p))
  rw [show Complex.I * (minkowskiSign μ : ℂ) *
      (d * (2 * (β : ℂ) ^ 2 * (minkowskiSign μ : ℂ) * (p μ : ℂ))) =
      (2 * Complex.I * (β : ℂ) ^ 2 * ((p μ : ℂ) * d)) *
        ((minkowskiSign μ : ℂ) * (minkowskiSign μ : ℂ)) from by ring,
    hsq, mul_one]

/-! ### Abstract Commutator Lemmas for Smooth Realizations -/

section SmoothRealizationAlgebra

section RingHelpers

variable {A : Type*} [Ring A]

private lemma lie_skew_ring (a b : A) : ⁅a, b⁆ = -⁅b, a⁆ := by simp [Ring.lie_def]

private lemma add_lie_ring (a b c : A) : ⁅a + b, c⁆ = ⁅a, c⁆ + ⁅b, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

private lemma lie_add_ring (a b c : A) : ⁅a, b + c⁆ = ⁅a, b⁆ + ⁅a, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

private lemma sub_lie_ring (a b c : A) : ⁅a - b, c⁆ = ⁅a, c⁆ - ⁅b, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

private lemma lie_sub_ring (a b c : A) : ⁅a, b - c⁆ = ⁅a, b⁆ - ⁅a, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

private lemma lie_mul_right_ring (a b c : A) : ⁅a * b, c⁆ = a * ⁅b, c⁆ + ⁅a, c⁆ * b := by
  simp only [Ring.lie_def]; noncomm_ring

private lemma lie_mul_left_ring (a b c : A) : ⁅a, b * c⁆ = ⁅a, b⁆ * c + b * ⁅a, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

private lemma mul_eq_of_lie_zero {a b : A} (h : ⁅a, b⁆ = 0) : a * b = b * a := by
  rw [Ring.lie_def] at h; exact sub_eq_zero.mp h

private lemma mul_eq_sub_of_lie {a b c : A} (h : ⁅a, b⁆ = c) : b * a = a * b - c := by
  rw [Ring.lie_def] at h; rw [← h]; abel

end RingHelpers

section AlgebraHelpers

variable {A : Type*} [Ring A] [Algebra ℂ A]

private lemma smul_lie_alg (z : ℂ) (a b : A) : ⁅z • a, b⁆ = z • ⁅a, b⁆ := by
  simp only [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private lemma lie_smul_alg (z : ℂ) (a b : A) : ⁅a, z • b⁆ = z • ⁅a, b⁆ := by
  simp only [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private lemma lie_lorentzAlgGen_of_deriv {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    {β : ℝ} {φ φ' : A} (hpφ : ∀ μ, ⁅p μ, φ⁆ = 0) (hpφ' : ∀ μ, ⁅p μ, φ'⁆ = 0)
    (hxφ : ∀ μ, ⁅x μ, φ⁆ = (2 * Complex.I * ((β ^ 2 : ℝ) : ℂ)) • (p μ * φ'))
    (μ ν : Fin 4) :
    ⁅lorentzAlgGen x p μ ν, φ⁆ = 0 := by
  have h1 : ∀ α γ, ⁅x α * p γ, φ⁆ =
      (2 * Complex.I * ((β ^ 2 : ℝ) : ℂ)) • (p α * p γ * φ') := by
    intro α γ
    rw [lie_mul_right_ring, hpφ γ, mul_zero, zero_add, hxφ α, Algebra.smul_mul_assoc,
      mul_assoc (p α) φ' (p γ), ← mul_eq_of_lie_zero (hpφ' γ), ← mul_assoc (p α) (p γ) φ']
  rw [lorentzAlgGen_def, sub_lie_ring, h1 μ ν, h1 ν μ, mul_eq_of_lie_zero (h.comm_p μ ν),
    sub_self]

private lemma snyderX_isLorentzVector_of_comm {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (β : ℝ) {φ₁ φ₂ : A} (hM₁ : ∀ μ ν, ⁅lorentzAlgGen x p μ ν, φ₁⁆ = 0)
    (hM₂ : ∀ μ ν, ⁅lorentzAlgGen x p μ ν, φ₂⁆ = 0) :
    IsLorentzVector (lorentzAlgGen x p) (snyderX β x p φ₁ φ₂) := by
  have h1 : IsLorentzVector (lorentzAlgGen x p) (fun ρ ↦ x ρ * φ₁) :=
    h.isLorentzVector_x.mul_right hM₁
  have hDp : IsLorentzVector (lorentzAlgGen x p) (fun ρ ↦ minkowskiAlgDot x p * p ρ) := by
    rw [isLorentzVector_def]
    intro μ ν ρ
    rw [lie_mul_left_ring, h.lie_lorentzAlgGen_minkowskiAlgDot μ ν, zero_mul, zero_add]
    have hp := h.isLorentzVector_p
    rw [isLorentzVector_def] at hp
    rw [hp μ ν ρ, Algebra.mul_smul_comm, mul_sub, Algebra.mul_smul_comm, Algebra.mul_smul_comm]
  have h2 : IsLorentzVector (lorentzAlgGen x p)
      (fun ρ ↦ (β ^ 2 : ℂ) • (minkowskiAlgDot x p * p ρ * φ₂)) :=
    (hDp.mul_right hM₂).smul (β ^ 2 : ℂ)
  have hsum := h1.add h2
  have heq : (fun ρ ↦ x ρ * φ₁) +
      (fun ρ ↦ (β ^ 2 : ℂ) • (minkowskiAlgDot x p * p ρ * φ₂)) = snyderX β x p φ₁ φ₂ :=
    funext fun ρ ↦ (snyderX_def β x p φ₁ φ₂ ρ).symm
  rwa [heq] at hsum

private lemma snyderX_lie_p_of_comm {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (β : ℝ) {φ₁ φ₂ : A} (hp₁ : ∀ ν, ⁅p ν, φ₁⁆ = 0) (hp₂ : ∀ ν, ⁅p ν, φ₂⁆ = 0)
    (μ ν : Fin 4) :
    ⁅snyderX β x p φ₁ φ₂ μ, p ν⁆ =
      Complex.I • ((minkowskiMetric μ ν : ℂ) • φ₁ +
        ((β ^ 2 : ℝ) : ℂ) • (p μ * p ν) * φ₂) := by
  have h1 : ⁅x μ * φ₁, p ν⁆ = Complex.I • ((minkowskiMetric μ ν : ℂ) • φ₁) := by
    have hφ₁p : ⁅φ₁, p ν⁆ = 0 := by
      rw [Ring.lie_def, ← mul_eq_of_lie_zero (hp₁ ν), sub_self]
    rw [lie_mul_right_ring, hφ₁p, mul_zero, zero_add, h.lie_x_p μ ν, Algebra.smul_mul_assoc,
      one_mul, mul_smul]
  have h2 : ⁅minkowskiAlgDot x p * p μ * φ₂, p ν⁆ = Complex.I • (p μ * p ν * φ₂) := by
    have hφ₂p : ⁅φ₂, p ν⁆ = 0 := by
      rw [Ring.lie_def, ← mul_eq_of_lie_zero (hp₂ ν), sub_self]
    rw [lie_mul_right_ring, hφ₂p, mul_zero, zero_add, lie_mul_right_ring, h.comm_p μ ν,
      mul_zero, zero_add, h.lie_minkowskiAlgDot_x_p_p ν, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, mul_eq_of_lie_zero (h.comm_p ν μ)]
  rw [snyderX_def, add_lie_ring, smul_lie_alg, h1, h2, smul_comm (β ^ 2 : ℂ) Complex.I,
    ← smul_add, Algebra.smul_mul_assoc, Complex.ofReal_pow]

private lemma snyderX_lie_snyderX_of_deriv {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (β : ℝ) {u φ₁ φ₂ φ₁' φ₂' : A}
    (hp₁ : ∀ ρ, p ρ * φ₁ = φ₁ * p ρ)
    (hp₂ : ∀ ρ, p ρ * φ₂ = φ₂ * p ρ)
    (hp₁' : ∀ ρ, p ρ * φ₁' = φ₁' * p ρ)
    (hp₂' : ∀ ρ, p ρ * φ₂' = φ₂' * p ρ)
    (hpu : ∀ ρ, p ρ * u = u * p ρ)
    (hφ₁₂ : φ₁ * φ₂ = φ₂ * φ₁)
    (hφ₁'₁ : φ₁' * φ₁ = φ₁ * φ₁')
    (hφ₂'₁ : φ₂' * φ₁ = φ₁ * φ₂')
    (hφ₂'₂ : φ₂' * φ₂ = φ₂ * φ₂')
    (hx₁ : ∀ ρ, ⁅x ρ, φ₁⁆ = (2 * Complex.I * ((β ^ 2 : ℝ) : ℂ)) • (p ρ * φ₁'))
    (hx₂ : ∀ ρ, ⁅x ρ, φ₂⁆ = (2 * Complex.I * ((β ^ 2 : ℝ) : ℂ)) • (p ρ * φ₂'))
    (hD₁ : ⁅minkowskiAlgDot x p, φ₁⁆ = (2 * Complex.I) • (u * φ₁'))
    (hD₂ : ⁅minkowskiAlgDot x p, φ₂⁆ = (2 * Complex.I) • (u * φ₂'))
    (μ ν : Fin 4) :
    ⁅snyderX β x p φ₁ φ₂ μ, snyderX β x p φ₁ φ₂ ν⁆ =
      (Complex.I * (β ^ 2 : ℝ)) •
        (lorentzAlgGen x p μ ν *
          ((φ₁ - (2 : ℂ) • (u * φ₁')) * φ₂ - (2 : ℂ) • (φ₁ * φ₁'))) := by
  set D : A := minkowskiAlgDot x p
  have hpμν : p μ * p ν = p ν * p μ := mul_eq_of_lie_zero (h.comm_p μ ν)
  have hφ₁_x : ∀ ρ, φ₁ * x ρ = x ρ * φ₁ - (2 * Complex.I * ((β ^ 2 : ℝ) : ℂ)) • (p ρ * φ₁') :=
    fun ρ ↦ mul_eq_sub_of_lie (hx₁ ρ)
  have hφ₂_x : ∀ ρ, φ₂ * x ρ = x ρ * φ₂ - (2 * Complex.I * ((β ^ 2 : ℝ) : ℂ)) • (p ρ * φ₂') :=
    fun ρ ↦ mul_eq_sub_of_lie (hx₂ ρ)
  have hp_x : ∀ α ρ, p α * x ρ = x ρ * p α - (Complex.I * (minkowskiMetric ρ α : ℂ)) • (1 : A) :=
    fun α ρ ↦ mul_eq_sub_of_lie (h.lie_x_p ρ α)
  have hD_x : ∀ ρ, D * x ρ = x ρ * D - Complex.I • x ρ := by
    intro ρ
    have hc := h.lie_minkowskiAlgDot_x_p_x ρ
    rw [Ring.lie_def] at hc
    rw [show D * x ρ = x ρ * D + (D * x ρ - x ρ * D) from by abel, hc, neg_smul, sub_eq_add_neg]
  have hφ₁_D : φ₁ * D = D * φ₁ - (2 * Complex.I) • (u * φ₁') := mul_eq_sub_of_lie hD₁
  have hφ₂_D : φ₂ * D = D * φ₂ - (2 * Complex.I) • (u * φ₂') := mul_eq_sub_of_lie hD₂
  have hx_comm : x μ * x ν = x ν * x μ := mul_eq_of_lie_zero (h.comm_x μ ν)
  have term1 : ⁅x μ * φ₁, x ν * φ₁⁆ =
      -(2 * Complex.I * ((β ^ 2 : ℝ) : ℂ)) • (lorentzAlgGen x p μ ν * (φ₁ * φ₁')) := by
    rw [Ring.lie_def]
    calc
      (x μ * φ₁) * (x ν * φ₁) - (x ν * φ₁) * (x μ * φ₁)
          = x μ * (φ₁ * x ν) * φ₁ - x ν * (φ₁ * x μ) * φ₁ := by noncomm_ring
      _ = x μ * (x ν * φ₁ - (2 * Complex.I * ((β ^ 2 : ℝ) : ℂ)) • (p ν * φ₁')) * φ₁ -
            x ν * (x μ * φ₁ - (2 * Complex.I * ((β ^ 2 : ℝ) : ℂ)) • (p μ * φ₁')) * φ₁ := by
          rw [hφ₁_x ν, hφ₁_x μ]
      _ = (x μ * x ν - x ν * x μ) * (φ₁ * φ₁) +
            (2 * Complex.I * ((β ^ 2 : ℝ) : ℂ)) • ((x ν * p μ - x μ * p ν) * (φ₁' * φ₁)) := by
          simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
          noncomm_ring
      _ = -(2 * Complex.I * ((β ^ 2 : ℝ) : ℂ)) • (lorentzAlgGen x p μ ν * (φ₁ * φ₁')) := by
          have hantisym : x ν * p μ - x μ * p ν = -lorentzAlgGen x p μ ν := by
            rw [lorentzAlgGen_def]; abel
          rw [hx_comm, sub_self, zero_mul, zero_add, hφ₁'₁, hantisym, neg_mul, smul_neg, neg_smul]
  have cross : ∀ α γ,
      ⁅x α * φ₁, D * p γ * φ₂⁆ =
        Complex.I • (x α * p γ * (φ₁ * φ₂) - (2 : ℂ) • (x α * p γ * (u * φ₁' * φ₂)) +
          (minkowskiMetric α γ : ℂ) • (D * (φ₁ * φ₂)) +
          (2 * ((β ^ 2 : ℝ) : ℂ)) • (D * (p α * p γ) * (φ₁ * φ₂'))) := by
    intro α γ
    have hprod1 : (x α * φ₁) * (D * p γ * φ₂) =
        x α * D * p γ * (φ₁ * φ₂) - (2 * Complex.I) • (x α * p γ * (u * φ₁' * φ₂)) := by
      calc
        (x α * φ₁) * (D * p γ * φ₂) = x α * (φ₁ * D) * p γ * φ₂ := by noncomm_ring
        _ = x α * (D * φ₁ - (2 * Complex.I) • (u * φ₁')) * p γ * φ₂ := by rw [hφ₁_D]
        _ = x α * D * (φ₁ * p γ) * φ₂ -
              (2 * Complex.I) • (x α * (u * φ₁' * p γ) * φ₂) := by
            simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
            noncomm_ring
        _ = x α * D * p γ * (φ₁ * φ₂) -
              (2 * Complex.I) • (x α * p γ * (u * φ₁' * φ₂)) := by
            rw [← hp₁ γ, show u * φ₁' * p γ = p γ * (u * φ₁') from by
              rw [mul_assoc, ← hp₁' γ, ← mul_assoc, ← hpu γ, mul_assoc]]
            noncomm_ring
    have hprod2 : (D * p γ * φ₂) * (x α * φ₁) =
        x α * D * p γ * (φ₁ * φ₂) -
          Complex.I • (x α * p γ * (φ₁ * φ₂) +
            (minkowskiMetric α γ : ℂ) • (D * (φ₁ * φ₂)) +
            (2 * ((β ^ 2 : ℝ) : ℂ)) • (D * (p α * p γ) * (φ₁ * φ₂'))) := by
      calc
        (D * p γ * φ₂) * (x α * φ₁) = D * p γ * (φ₂ * x α) * φ₁ := by noncomm_ring
        _ = D * p γ * (x α * φ₂ - (2 * Complex.I * ((β ^ 2 : ℝ) : ℂ)) • (p α * φ₂')) * φ₁ := by
            rw [hφ₂_x α]
        _ = D * (p γ * x α) * φ₂ * φ₁ -
              (2 * Complex.I * ((β ^ 2 : ℝ) : ℂ)) • (D * (p γ * p α) * (φ₂' * φ₁)) := by
            simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
            noncomm_ring
        _ = D * (x α * p γ - (Complex.I * (minkowskiMetric α γ : ℂ)) • (1 : A)) * φ₂ * φ₁ -
              (2 * Complex.I * ((β ^ 2 : ℝ) : ℂ)) • (D * (p α * p γ) * (φ₁ * φ₂')) := by
            rw [hp_x γ α, mul_eq_of_lie_zero (h.comm_p γ α), hφ₂'₁]
        _ = (D * x α) * p γ * (φ₂ * φ₁) -
              (Complex.I * (minkowskiMetric α γ : ℂ)) • (D * (φ₂ * φ₁)) -
              (2 * Complex.I * ((β ^ 2 : ℝ) : ℂ)) • (D * (p α * p γ) * (φ₁ * φ₂')) := by
            simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one]
            noncomm_ring
        _ = (x α * D - Complex.I • x α) * p γ * (φ₁ * φ₂) -
              (Complex.I * (minkowskiMetric α γ : ℂ)) • (D * (φ₁ * φ₂)) -
              (2 * Complex.I * ((β ^ 2 : ℝ) : ℂ)) • (D * (p α * p γ) * (φ₁ * φ₂')) := by
            rw [hD_x α, hφ₁₂]
        _ = x α * D * p γ * (φ₁ * φ₂) -
              Complex.I • (x α * p γ * (φ₁ * φ₂) +
                (minkowskiMetric α γ : ℂ) • (D * (φ₁ * φ₂)) +
                (2 * ((β ^ 2 : ℝ) : ℂ)) • (D * (p α * p γ) * (φ₁ * φ₂'))) := by
            simp only [sub_mul, Algebra.smul_mul_assoc, smul_add, smul_smul]
            rw [show Complex.I * (2 * ((β ^ 2 : ℝ) : ℂ)) =
              2 * Complex.I * ((β ^ 2 : ℝ) : ℂ) from by ring]
            abel
    rw [Ring.lie_def, hprod1, hprod2]
    simp only [smul_add, smul_sub, smul_smul]
    rw [show (2 : ℂ) * Complex.I = Complex.I * 2 from by ring]
    abel
  have term23 : ⁅x μ * φ₁, D * p ν * φ₂⁆ - ⁅x ν * φ₁, D * p μ * φ₂⁆ =
      Complex.I • (lorentzAlgGen x p μ ν * ((φ₁ - (2 : ℂ) • (u * φ₁')) * φ₂)) := by
    rw [cross μ ν, cross ν μ, minkowskiMetric_symm ν μ, ← hpμν, ← smul_sub]
    congr 1
    simp only [sub_mul, Algebra.smul_mul_assoc, lorentzAlgGen_def]; noncomm_ring
  have quad : ∀ α γ,
      (D * p α * φ₂) * (D * p γ * φ₂) =
        (D * D * (φ₂ * φ₂) - Complex.I • (D * (φ₂ * φ₂)) -
          (2 * Complex.I) • (D * (u * φ₂ * φ₂'))) * (p α * p γ) := by
    intro α γ
    have hpα_D : p α * D = D * p α - Complex.I • p α :=
      mul_eq_sub_of_lie (h.lie_minkowskiAlgDot_x_p_p α)
    have hmove : ∀ b : A, b * (p α * φ₂) * (p γ * φ₂) = b * (φ₂ * φ₂) * (p α * p γ) := by
      intro b
      calc
        b * (p α * φ₂) * (p γ * φ₂) = b * (φ₂ * p α) * (φ₂ * p γ) := by rw [hp₂ α, hp₂ γ]
        _ = b * φ₂ * (p α * φ₂) * p γ := by noncomm_ring
        _ = b * φ₂ * (φ₂ * p α) * p γ := by rw [hp₂ α]
        _ = b * (φ₂ * φ₂) * (p α * p γ) := by noncomm_ring
    calc
      (D * p α * φ₂) * (D * p γ * φ₂) = D * p α * (φ₂ * D) * (p γ * φ₂) := by noncomm_ring
      _ = D * p α * (D * φ₂ - (2 * Complex.I) • (u * φ₂')) * (p γ * φ₂) := by rw [hφ₂_D]
      _ = D * (p α * D) * φ₂ * (p γ * φ₂) -
            (2 * Complex.I) • (D * (p α * u * φ₂') * (p γ * φ₂)) := by
          simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          noncomm_ring
      _ = D * (D * p α - Complex.I • p α) * φ₂ * (p γ * φ₂) -
            (2 * Complex.I) • (D * (u * φ₂' * p α) * (p γ * φ₂)) := by
          rw [hpα_D, show p α * u * φ₂' = u * φ₂' * p α from by
            rw [hpu α, mul_assoc, hp₂' α, ← mul_assoc]]
      _ = (D * D * (φ₂ * φ₂) - Complex.I • (D * (φ₂ * φ₂)) -
            (2 * Complex.I) • (D * (u * φ₂ * φ₂'))) * (p α * p γ) := by
          simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          have h1 : D * (D * p α) * φ₂ * (p γ * φ₂) = D * D * (φ₂ * φ₂) * (p α * p γ) := by
            simpa only [mul_assoc] using hmove (D * D)
          have h2 : D * p α * φ₂ * (p γ * φ₂) = D * (φ₂ * φ₂) * (p α * p γ) := by
            simpa only [mul_assoc] using hmove D
          have h3 : D * (u * φ₂' * p α) * (p γ * φ₂) = D * (u * φ₂ * φ₂') * (p α * p γ) := by
            calc
              D * (u * φ₂' * p α) * (p γ * φ₂)
                  = D * u * φ₂' * (p α * (φ₂ * p γ)) := by rw [hp₂ γ]; noncomm_ring
              _ = D * u * φ₂' * ((φ₂ * p α) * p γ) := by
                  rw [← mul_assoc (p α) φ₂ (p γ), hp₂ α]
              _ = D * u * (φ₂' * φ₂) * (p α * p γ) := by noncomm_ring
              _ = D * (u * φ₂ * φ₂') * (p α * p γ) := by rw [hφ₂'₂]; noncomm_ring
          rw [h1, h2, h3]
  have term4 : ⁅D * p μ * φ₂, D * p ν * φ₂⁆ = 0 := by
    rw [Ring.lie_def, quad μ ν, quad ν μ, hpμν, sub_self]
  rw [snyderX_def, snyderX_def, lie_add_ring, add_lie_ring, add_lie_ring, smul_lie_alg,
    smul_lie_alg, lie_smul_alg, lie_smul_alg]
  change ⁅x μ * φ₁, x ν * φ₁⁆ + (β ^ 2 : ℂ) • ⁅D * p μ * φ₂, x ν * φ₁⁆ +
      ((β ^ 2 : ℂ) • ⁅x μ * φ₁, D * p ν * φ₂⁆ +
        (β ^ 2 : ℂ) • ((β ^ 2 : ℂ) • ⁅D * p μ * φ₂, D * p ν * φ₂⁆)) = _
  rw [term1, term4, smul_zero, smul_zero, add_zero]
  have hmid : (β ^ 2 : ℂ) • ⁅D * p μ * φ₂, x ν * φ₁⁆ + (β ^ 2 : ℂ) • ⁅x μ * φ₁, D * p ν * φ₂⁆ =
      (β ^ 2 : ℂ) • (⁅x μ * φ₁, D * p ν * φ₂⁆ - ⁅x ν * φ₁, D * p μ * φ₂⁆) := by
    rw [lie_skew_ring (D * p μ * φ₂) (x ν * φ₁), smul_neg, neg_add_eq_sub, ← smul_sub]
  rw [add_assoc, hmid, term23]
  simp only [mul_sub, Algebra.mul_smul_comm, smul_sub, smul_smul, neg_smul, Complex.ofReal_pow]
  rw [show (β ^ 2 : ℂ) * Complex.I = Complex.I * (β ^ 2 : ℂ) from by ring,
    show 2 * Complex.I * (β ^ 2 : ℂ) = Complex.I * (β ^ 2 : ℂ) * 2 from by ring]
  abel

private lemma tsr_alpha_xHat_add_beta_pHat (α β : ℝ) (hβ : β ≠ 0) (p xHat : Fin 4 → A)
    (μ : Fin 4) :
    (α : ℂ) • xHat μ + (β : ℂ) • tsrMomentum α β p xHat μ = (β : ℂ) • p μ := by
  rw [tsrMomentum_def, smul_sub, smul_smul]
  have hcancel : (β : ℂ) * ((α / β : ℝ) : ℂ) = (α : ℂ) := by
    exact_mod_cast mul_div_cancel₀ α hβ
  rw [hcancel]; abel

private lemma tsrQuadTerm_eq_factor (α β : ℝ) (xHat pHat : Fin 4 → A) (μ ν : Fin 4) :
    tsrQuadTerm α β xHat pHat μ ν =
      ((α : ℂ) • xHat μ + (β : ℂ) • pHat μ) * ((α : ℂ) • xHat ν + (β : ℂ) • pHat ν) := by
  rw [tsrQuadTerm_def]
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul,
    Complex.ofReal_pow, Complex.ofReal_mul]
  rw [show (β : ℂ) * (α : ℂ) = (α : ℂ) * (β : ℂ) from mul_comm _ _,
    show (α : ℂ) * (α : ℂ) = (α : ℂ) ^ 2 from (sq _).symm,
    show (β : ℂ) * (β : ℂ) = (β : ℂ) ^ 2 from (sq _).symm]
  abel

private lemma tsrQuadTerm_tsrMomentum (α β : ℝ) (hβ : β ≠ 0) (p xHat : Fin 4 → A)
    (μ ν : Fin 4) :
    tsrQuadTerm α β xHat (tsrMomentum α β p xHat) μ ν =
      ((β ^ 2 : ℝ) : ℂ) • (p μ * p ν) := by
  rw [tsrQuadTerm_eq_factor, tsr_alpha_xHat_add_beta_pHat α β hβ,
    tsr_alpha_xHat_add_beta_pHat α β hβ, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_smul, Complex.ofReal_pow, sq]

private lemma tsrInvOp_tsrMomentum (α β : ℝ) (hβ : β ≠ 0) (p xHat : Fin 4 → A) :
    tsrInvOp α β xHat (tsrMomentum α β p xHat) = ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p := by
  have hcomb : tsrInvOp α β xHat (tsrMomentum α β p xHat) =
      minkowskiAlgSq (fun μ ↦ (α : ℂ) • xHat μ + (β : ℂ) • tsrMomentum α β p xHat μ) := by
    rw [tsrInvOp_def, minkowskiAlgSq_def, minkowskiAlgSq_def, minkowskiAlgSq_def,
      minkowskiAlgDot_def, minkowskiAlgDot_def, minkowskiAlgDot_def, minkowskiAlgDot_def,
      minkowskiAlgDot_def, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [smul_comm _ (minkowskiSign μ : ℂ), ← smul_add, ← tsrQuadTerm_def,
      tsrQuadTerm_eq_factor]
  rw [hcomb, show (fun μ ↦ (α : ℂ) • xHat μ + (β : ℂ) • tsrMomentum α β p xHat μ) =
      fun μ ↦ (β : ℂ) • p μ from funext (tsr_alpha_xHat_add_beta_pHat α β hβ p xHat),
    minkowskiAlgSq_smul, Complex.ofReal_pow]

end AlgebraHelpers

end SmoothRealizationAlgebra

/-- Smooth functional calculus commutator `[x · p, φ(β² p²)] = 2 i (β² p²) φ'(β² p²)`. -/
theorem lie_minkowskiAlgDot_φOp {U : Set Spacetime} (hU : IsOpen U) (β : ℝ) {I : Set ℝ}
    (hI : IsOpen I) (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ ∞ φ I)
    (hUI : ∀ p ∈ U, β ^ 2 * minkowskiNormSq p ∈ I) :
    let uOp : WaveOp U := ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq (schrodingerP U)
    ⁅minkowskiAlgDot (schrodingerX U hU) (schrodingerP U), φOp U β φ hφ hUI⁆ =
      (2 * Complex.I) •
        (uOp * φOp U β (deriv φ) (ContDiffOn.deriv_of_isOpen hφ hI (by simp)) hUI) := by
  intro uOp
  set Φ := φOp U β φ hφ hUI
  set Φ' := φOp U β (deriv φ) (ContDiffOn.deriv_of_isOpen hφ hI (by simp)) hUI
  rw [minkowskiAlgDot_def]
  have hsum : ∀ s : Finset (Fin 4),
      ⁅∑ μ ∈ s, (minkowskiSign μ : ℂ) • (schrodingerX U hU μ * schrodingerP U μ), Φ⁆ =
        (2 * Complex.I) •
          ((((β ^ 2 : ℝ) : ℂ) •
            ∑ μ ∈ s, (minkowskiSign μ : ℂ) • (schrodingerP U μ * schrodingerP U μ)) * Φ') := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [Ring.lie_def]
    | cons μ s hμ ih =>
      have hpΦ : ⁅schrodingerP U μ, Φ⁆ = 0 := by
        dsimp only [Φ]; rw [schrodingerP_def, φOp_def]; exact lie_mulSmoothOp U _ _ _ _
      have hpΦ' : Φ' * schrodingerP U μ = schrodingerP U μ * Φ' := by
        dsimp only [Φ']; rw [schrodingerP_def, φOp_def]; exact mulSmoothOp_comm U _ _ _ _
      have hxΦ : ⁅schrodingerX U hU μ, Φ⁆ =
          (2 * Complex.I * ((β ^ 2 : ℝ) : ℂ)) • (schrodingerP U μ * Φ') :=
        lie_schrodingerX_φOp hU β hI φ hφ hUI μ
      have hterm : ⁅(minkowskiSign μ : ℂ) • (schrodingerX U hU μ * schrodingerP U μ), Φ⁆ =
          (2 * Complex.I) •
            ((((β ^ 2 : ℝ) : ℂ) •
              ((minkowskiSign μ : ℂ) • (schrodingerP U μ * schrodingerP U μ))) * Φ') := by
        rw [smul_lie_alg, lie_mul_right_ring, hpΦ, mul_zero, zero_add, hxΦ]
        simp only [Algebra.smul_mul_assoc, mul_assoc, hpΦ', smul_smul]
        congr 1; ring
      rw [Finset.sum_cons, Finset.sum_cons, add_lie_ring, hterm, ih, smul_add, add_mul, smul_add]
  simpa only [uOp, minkowskiAlgSq_def, minkowskiAlgDot_def] using hsum Finset.univ

/-! ### General `C^∞` Snyder and Generalized TSR Theorems -/

/-- Commutator `[x̂_μ, p_ν] = i (η_{μν} φ₁ + β² p_μ p_ν φ₂)` for smooth Snyder realizations on
`WaveOp U`. -/
theorem smooth_snyder_lie_p {U : Set Spacetime} (hU : IsOpen U) (β : ℝ) {I : Set ℝ}
    (φ₁ φ₂ : ℝ → ℝ) (hφ₁ : ContDiffOn ℝ ∞ φ₁ I) (hφ₂ : ContDiffOn ℝ ∞ φ₂ I)
    (hUI : ∀ p ∈ U, β ^ 2 * minkowskiNormSq p ∈ I) (μ ν : Fin 4) :
    let φ₁Op := φOp U β φ₁ hφ₁ hUI
    let φ₂Op := φOp U β φ₂ hφ₂ hUI
    ⁅snyderX β (schrodingerX U hU) (schrodingerP U) φ₁Op φ₂Op μ, schrodingerP U ν⁆ =
      Complex.I • ((minkowskiMetric μ ν : ℂ) • φ₁Op +
        ((β ^ 2 : ℝ) : ℂ) • (schrodingerP U μ * schrodingerP U ν) * φ₂Op) := by
  intro φ₁Op φ₂Op
  refine snyderX_lie_p_of_comm (isMinkowskiHeisenberg_schrodinger U hU) β ?_ ?_ μ ν
  · intro ρ; dsimp only [φ₁Op]; rw [schrodingerP_def, φOp_def]; exact lie_mulSmoothOp U _ _ _ _
  · intro ρ; dsimp only [φ₂Op]; rw [schrodingerP_def, φOp_def]; exact lie_mulSmoothOp U _ _ _ _

/-- General smooth (`C^∞`) Snyder realization theorem: if `φ₁, φ₂ : ℝ → ℝ` are `C^∞` on an open
set `I ⊆ ℝ` containing `{β² p² | p ∈ U}` and satisfy `1 + 2 φ₁ φ₁' = (φ₁ - 2 u φ₁') φ₂` on `I`,
then `x̂_μ = x_μ φ₁(u) + β² (x · p) p_μ φ₂(u)` and `M_{μν} = x_μ p_ν - x_ν p_μ` satisfy
`IsSnyderAlgebra` in `WaveOp U`. -/
theorem smooth_snyder_isSnyderAlgebra {U : Set Spacetime} (hU : IsOpen U) (β : ℝ) {I : Set ℝ}
    (hI : IsOpen I) (φ₁ φ₂ : ℝ → ℝ) (hφ₁ : ContDiffOn ℝ ∞ φ₁ I) (hφ₂ : ContDiffOn ℝ ∞ φ₂ I)
    (hUI : ∀ p ∈ U, β ^ 2 * minkowskiNormSq p ∈ I)
    (hJac : ∀ u ∈ I, 1 + 2 * φ₁ u * deriv φ₁ u = (φ₁ u - 2 * u * deriv φ₁ u) * φ₂ u) :
    IsSnyderAlgebra β
      (snyderX β (schrodingerX U hU) (schrodingerP U)
        (φOp U β φ₁ hφ₁ hUI) (φOp U β φ₂ hφ₂ hUI))
      (lorentzAlgGen (schrodingerX U hU) (schrodingerP U)) := by
  have hH := isMinkowskiHeisenberg_schrodinger U hU
  set x := schrodingerX U hU
  set p := schrodingerP U
  set Φ₁ := φOp U β φ₁ hφ₁ hUI
  set Φ₂ := φOp U β φ₂ hφ₂ hUI
  set Φ₁' := φOp U β (deriv φ₁) (ContDiffOn.deriv_of_isOpen hφ₁ hI (by simp)) hUI
  set Φ₂' := φOp U β (deriv φ₂) (ContDiffOn.deriv_of_isOpen hφ₂ hI (by simp)) hUI
  set uOp : WaveOp U := ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p
  have huOp_eq : uOp = mulSmoothOp U (fun q ↦ ((β ^ 2 * minkowskiNormSq q : ℝ) : ℂ))
      (contDiffOn_complexOfReal (contDiff_scaledNormSq β).contDiffOn) := by
    dsimp only [uOp, p]
    rw [minkowskiAlgSq_schrodingerP, mulSmoothOp_smul]
    refine mulSmoothOp_congr _ _ fun q _ ↦ ?_
    push_cast; rfl
  have hp_comm : ∀ (f : Spacetime → ℂ) (hf : ContDiffOn ℝ ∞ f U) (ρ : Fin 4),
      p ρ * mulSmoothOp U f hf = mulSmoothOp U f hf * p ρ := by
    intro f hf ρ; dsimp only [p]; rw [schrodingerP_def]; exact mulSmoothOp_comm U _ _ _ _
  have hM₁ : ∀ μ ν, ⁅lorentzAlgGen x p μ ν, Φ₁⁆ = 0 :=
    lie_lorentzAlgGen_of_deriv hH
      (fun ρ ↦ by
        dsimp only [p, Φ₁]; rw [schrodingerP_def, φOp_def]; exact lie_mulSmoothOp _ _ _ _ _)
      (fun ρ ↦ by
        dsimp only [p, Φ₁']; rw [schrodingerP_def, φOp_def]; exact lie_mulSmoothOp _ _ _ _ _)
      (lie_schrodingerX_φOp hU β hI φ₁ hφ₁ hUI)
  have hM₂ : ∀ μ ν, ⁅lorentzAlgGen x p μ ν, Φ₂⁆ = 0 :=
    lie_lorentzAlgGen_of_deriv hH
      (fun ρ ↦ by
        dsimp only [p, Φ₂]; rw [schrodingerP_def, φOp_def]; exact lie_mulSmoothOp _ _ _ _ _)
      (fun ρ ↦ by
        dsimp only [p, Φ₂']; rw [schrodingerP_def, φOp_def]; exact lie_mulSmoothOp _ _ _ _ _)
      (lie_schrodingerX_φOp hU β hI φ₂ hφ₂ hUI)
  rw [isSnyderAlgebra_def]
  refine ⟨fun μ ν ↦ ?_, snyderX_isLorentzVector_of_comm hH β hM₁ hM₂, hH.isLorentzAlgebra⟩
  have hcomm := snyderX_lie_snyderX_of_deriv hH β
    (u := uOp) (φ₁ := Φ₁) (φ₂ := Φ₂) (φ₁' := Φ₁') (φ₂' := Φ₂')
    (fun ρ ↦ by dsimp only [Φ₁]; rw [φOp_def]; exact hp_comm _ _ ρ)
    (fun ρ ↦ by dsimp only [Φ₂]; rw [φOp_def]; exact hp_comm _ _ ρ)
    (fun ρ ↦ by dsimp only [Φ₁']; rw [φOp_def]; exact hp_comm _ _ ρ)
    (fun ρ ↦ by dsimp only [Φ₂']; rw [φOp_def]; exact hp_comm _ _ ρ)
    (fun ρ ↦ by rw [huOp_eq]; exact hp_comm _ _ ρ)
    (by dsimp only [Φ₁, Φ₂]; rw [φOp_def, φOp_def]; exact mulSmoothOp_comm U _ _ _ _)
    (by dsimp only [Φ₁', Φ₁]; rw [φOp_def, φOp_def]; exact mulSmoothOp_comm U _ _ _ _)
    (by dsimp only [Φ₂', Φ₁]; rw [φOp_def, φOp_def]; exact mulSmoothOp_comm U _ _ _ _)
    (by dsimp only [Φ₂', Φ₂]; rw [φOp_def, φOp_def]; exact mulSmoothOp_comm U _ _ _ _)
    (lie_schrodingerX_φOp hU β hI φ₁ hφ₁ hUI)
    (lie_schrodingerX_φOp hU β hI φ₂ hφ₂ hUI)
    (lie_minkowskiAlgDot_φOp hU β hI φ₁ hφ₁ hUI)
    (lie_minkowskiAlgDot_φOp hU β hI φ₂ hφ₂ hUI)
    μ ν
  rw [hcomm]
  have hone : (Φ₁ - (2 : ℂ) • (uOp * Φ₁')) * Φ₂ - (2 : ℂ) • (Φ₁ * Φ₁') = (1 : WaveOp U) := by
    dsimp only [Φ₁, Φ₂, Φ₁']
    rw [φOp_def, φOp_def, φOp_def, huOp_eq, mulSmoothOp_mul, mulSmoothOp_smul, mulSmoothOp_sub,
      mulSmoothOp_mul, mulSmoothOp_mul, mulSmoothOp_smul, mulSmoothOp_sub, ← mulSmoothOp_one U]
    refine mulSmoothOp_congr _ _ fun q hq ↦ ?_
    set uq : ℝ := β ^ 2 * minkowskiNormSq q
    have hJ : (φ₁ uq - 2 * (uq * deriv φ₁ uq)) * φ₂ uq - 2 * (φ₁ uq * deriv φ₁ uq) = 1 := by
      linear_combination -(hJac uq (hUI q hq))
    exact_mod_cast hJ
  rw [hone, mul_one]

/-- General smooth (`C^∞`) generalized TSR realization theorem: for `β ≠ 0` and smooth functions
`φ₁, φ₂` satisfying the Snyder Jacobi ODE on an open set `I`, `(x̂, p̂, M)` satisfies
`IsGeneralizedTSRRelations` in `WaveOp U` with `tsrInvOp α β x̂ p̂ = β² p²`. -/
theorem smooth_tsr_isGeneralizedTSRRelations {U : Set Spacetime} (hU : IsOpen U) (α β : ℝ)
    (hβ : β ≠ 0) {I : Set ℝ} (hI : IsOpen I) (φ₁ φ₂ : ℝ → ℝ)
    (hφ₁ : ContDiffOn ℝ ∞ φ₁ I) (hφ₂ : ContDiffOn ℝ ∞ φ₂ I)
    (hUI : ∀ p ∈ U, β ^ 2 * minkowskiNormSq p ∈ I)
    (hJac : ∀ u ∈ I, 1 + 2 * φ₁ u * deriv φ₁ u = (φ₁ u - 2 * u * deriv φ₁ u) * φ₂ u) :
    let x := schrodingerX U hU
    let p := schrodingerP U
    let φ₁Op := φOp U β φ₁ hφ₁ hUI
    let φ₂Op := φOp U β φ₂ hφ₂ hUI
    let xHat := snyderX β x p φ₁Op φ₂Op
    let pHat := tsrMomentum α β p xHat
    let M := lorentzAlgGen x p
    IsGeneralizedTSRRelations α β xHat pHat M φ₁Op φ₂Op ∧
      tsrInvOp α β xHat pHat = ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p := by
  intro x p φ₁Op φ₂Op xHat pHat M
  have hH := isMinkowskiHeisenberg_schrodinger U hU
  have hSnyder := smooth_snyder_isSnyderAlgebra hU β hI φ₁ φ₂ hφ₁ hφ₂ hUI hJac
  rw [isSnyderAlgebra_def] at hSnyder
  rcases hSnyder with ⟨hxx, hLxHat, hLM⟩
  refine ⟨?_, tsrInvOp_tsrMomentum α β hβ p xHat⟩
  rw [isGeneralizedTSRRelations_def]
  have hxp : ∀ μ ν, ⁅xHat μ, p ν⁆ =
      Complex.I • ((minkowskiMetric μ ν : ℂ) • φ₁Op +
        ((β ^ 2 : ℝ) : ℂ) • (p μ * p ν) * φ₂Op) :=
    smooth_snyder_lie_p hU β φ₁ φ₂ hφ₁ hφ₂ hUI
  have hxp_symm : ∀ μ ν, ⁅xHat μ, p ν⁆ = ⁅xHat ν, p μ⁆ := by
    intro μ ν
    rw [hxp μ ν, hxp ν μ, minkowskiMetric_symm μ ν, mul_eq_of_lie_zero (hH.comm_p μ ν)]
  refine ⟨hxx, fun μ ν ↦ ?_, hLxHat, ?_, hLM, fun μ ν ↦ ?_⟩
  · dsimp only [pHat]
    rw [tsrMomentum_def, tsrMomentum_def, lie_sub_ring, sub_lie_ring, sub_lie_ring,
      smul_lie_alg, smul_lie_alg, lie_smul_alg, lie_smul_alg, smul_smul, hH.comm_p μ ν,
      zero_sub, lie_skew_ring (p μ) (xHat ν), smul_neg, hxp_symm ν μ]
    have halg : ∀ a b : WaveOp U, -a - (-a - b) = b := fun _ _ ↦ by abel
    rw [halg, hxx μ ν, smul_smul]
    congr 1
    have hcbc :
        ((α / β : ℝ) : ℂ) * ((α / β : ℝ) : ℂ) * ((β ^ 2 : ℝ) : ℂ) = ((α ^ 2 : ℝ) : ℂ) := by
      have hcb : (α / β) * (α / β) * β ^ 2 = α ^ 2 := by field_simp [hβ]
      exact_mod_cast hcb
    rw [show ((α / β : ℝ) : ℂ) * ((α / β : ℝ) : ℂ) * (Complex.I * ((β ^ 2 : ℝ) : ℂ)) =
      Complex.I * (((α / β : ℝ) : ℂ) * ((α / β : ℝ) : ℂ) * ((β ^ 2 : ℝ) : ℂ)) from by ring, hcbc]
  · have hLpHat := hH.isLorentzVector_p.sub (hLxHat.smul ((α / β : ℝ) : ℂ))
    have heq : p - (fun ρ ↦ ((α / β : ℝ) : ℂ) • xHat ρ) = pHat :=
      funext fun ρ ↦ (tsrMomentum_def α β p xHat ρ).symm
    rwa [heq] at hLpHat
  · dsimp only [pHat]
    rw [tsrMomentum_def, lie_sub_ring, lie_smul_alg, hxp μ ν, hxx μ ν,
      tsrQuadTerm_tsrMomentum α β hβ p xHat μ ν, smul_sub, smul_smul, smul_smul]
    congr 1
    have habc : ((α / β : ℝ) : ℂ) * ((β ^ 2 : ℝ) : ℂ) = ((α * β : ℝ) : ℂ) := by
      have hab : (α / β) * β ^ 2 = α * β := by field_simp [hβ]
      exact_mod_cast hab
    rw [show ((α / β : ℝ) : ℂ) * (Complex.I * ((β ^ 2 : ℝ) : ℂ)) =
      Complex.I * (((α / β : ℝ) : ℂ) * ((β ^ 2 : ℝ) : ℂ)) from by ring, habc]

/-! ### Maggiore Square-Root Model and Source Discrepancies Refutations -/

/-- Open momentum-space domain `{p : Spacetime | β² p² < 1}` of the Maggiore realization. -/
def maggioreDomain (β : ℝ) : Set Spacetime :=
  {p : Spacetime | β ^ 2 * minkowskiNormSq p < 1}

/-- Definitional unfolding of `maggioreDomain`. -/
theorem maggioreDomain_def (β : ℝ) :
    maggioreDomain β = {p : Spacetime | β ^ 2 * minkowskiNormSq p < 1} := by rfl

@[simp]
theorem mem_maggioreDomain_iff (β : ℝ) (p : Spacetime) :
    p ∈ maggioreDomain β ↔ β ^ 2 * minkowskiNormSq p < 1 := by rfl

/-- On `maggioreDomain β`, the invariant `β² p²` lies in `(-∞, 1)`. -/
theorem maggioreDomain_mapsTo_Iio (β : ℝ) :
    ∀ p ∈ maggioreDomain β, β ^ 2 * minkowskiNormSq p ∈ Set.Iio (1 : ℝ) :=
  fun p hp ↦ (mem_maggioreDomain_iff β p).mp hp

/-- `maggioreDomain β` is an open subset of `Spacetime`. -/
theorem isOpen_maggioreDomain (β : ℝ) : IsOpen (maggioreDomain β) := by
  rw [maggioreDomain_def]
  exact isOpen_lt (continuous_const.mul contDiff_minkowskiNormSq.continuous) continuous_const

/-- The origin `0 : Spacetime` belongs to `maggioreDomain β` for every `β : ℝ`. -/
theorem zero_mem_maggioreDomain (β : ℝ) : (0 : Spacetime) ∈ maggioreDomain β := by
  simp [minkowskiNormSq_zero]

/-- `maggioreDomain β` is non-empty for every `β : ℝ`. -/
theorem nonempty_maggioreDomain (β : ℝ) : (maggioreDomain β).Nonempty :=
  ⟨0, zero_mem_maggioreDomain β⟩

/-- Maggiore structure function `φ₁(u) = √(1 - u)`. -/
def maggiorePhi1 (u : ℝ) : ℝ := Real.sqrt (1 - u)

/-- Definitional unfolding of `maggiorePhi1`. -/
theorem maggiorePhi1_def (u : ℝ) : maggiorePhi1 u = Real.sqrt (1 - u) := by rfl

@[simp]
theorem maggiorePhi1_zero : maggiorePhi1 0 = 1 := by simp [maggiorePhi1]

/-- Smoothness of `maggiorePhi1` on `(-∞, 1)`. -/
theorem contDiffOn_maggiorePhi1 {n : WithTop ℕ∞} :
    ContDiffOn ℝ n maggiorePhi1 (Set.Iio 1) := by
  intro u hu
  exact ((Real.contDiffAt_sqrt (ne_of_gt (sub_pos.mpr hu))).comp u
    (contDiffAt_const.sub contDiffAt_id)).contDiffWithinAt

/-- Exact derivative of `maggiorePhi1(u) = √(1 - u)` for `u < 1`. -/
theorem hasDerivAt_maggiorePhi1 {u : ℝ} (hu : u < 1) :
    HasDerivAt maggiorePhi1 (-1 / (2 * Real.sqrt (1 - u))) u := by
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) u :=
    (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
  have hcomp : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x))
      (1 / (2 * Real.sqrt (1 - u)) * (0 - 1)) u :=
    (Real.hasDerivAt_sqrt (ne_of_gt (sub_pos.mpr hu))).comp u hsub
  rwa [show 1 / (2 * Real.sqrt (1 - u)) * (0 - 1) = -1 / (2 * Real.sqrt (1 - u)) from by ring]
    at hcomp

/-- Formula `deriv maggiorePhi1 u = -1 / (2 √(1 - u))` on `u < 1`. -/
theorem deriv_maggiorePhi1 {u : ℝ} (hu : u < 1) :
    deriv maggiorePhi1 u = -1 / (2 * Real.sqrt (1 - u)) :=
  (hasDerivAt_maggiorePhi1 hu).deriv

/-- `maggiorePhi1` and `φ₂ = 0` satisfy the Snyder Jacobi ODE on `u < 1`. -/
theorem maggiorePhi1_jacobi_eq {u : ℝ} (hu : u < 1) :
    1 + 2 * maggiorePhi1 u * deriv maggiorePhi1 u =
      (maggiorePhi1 u - 2 * u * deriv maggiorePhi1 u) * 0 := by
  rw [deriv_maggiorePhi1 hu, maggiorePhi1_def, mul_zero]
  have hne : Real.sqrt (1 - u) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr hu))
  field_simp [hne]; ring

/-- Maggiore square-root multiplication operator `h = √(1 - β² p²)` on `maggioreDomain β`. -/
def maggioreH (β : ℝ) : WaveOp (maggioreDomain β) :=
  φOp (maggioreDomain β) β maggiorePhi1 contDiffOn_maggiorePhi1 (maggioreDomain_mapsTo_Iio β)

/-- Definitional unfolding of `maggioreH`. -/
theorem maggioreH_def (β : ℝ) :
    maggioreH β = φOp (maggioreDomain β) β maggiorePhi1 contDiffOn_maggiorePhi1
      (maggioreDomain_mapsTo_Iio β) := by rfl

/-- Maggiore noncommutative coordinate operator `x̂_μ = x_μ √(1 - β² p²)`. -/
def maggioreXHat (β : ℝ) : Fin 4 → WaveOp (maggioreDomain β) :=
  snyderX β
    (schrodingerX (maggioreDomain β) (isOpen_maggioreDomain β))
    (schrodingerP (maggioreDomain β))
    (maggioreH β) 0

/-- Definitional unfolding of `maggioreXHat`. -/
theorem maggioreXHat_def (β : ℝ) :
    maggioreXHat β = snyderX β
      (schrodingerX (maggioreDomain β) (isOpen_maggioreDomain β))
      (schrodingerP (maggioreDomain β))
      (maggioreH β) 0 := by rfl

/-- Simplification `maggioreXHat β μ = x_μ * h` since `φ₂ = 0`. -/
theorem maggioreXHat_eq_mul (β : ℝ) (μ : Fin 4) :
    maggioreXHat β μ =
      schrodingerX (maggioreDomain β) (isOpen_maggioreDomain β) μ * maggioreH β := by
  rw [maggioreXHat_def, snyderX_def, mul_zero, smul_zero, add_zero]

/-- Maggiore deformed TSR momentum `p̂_μ = p_μ - (α / β) x̂_μ`. -/
def maggiorePHat (α β : ℝ) : Fin 4 → WaveOp (maggioreDomain β) :=
  tsrMomentum α β (schrodingerP (maggioreDomain β)) (maggioreXHat β)

/-- Definitional unfolding of `maggiorePHat`. -/
theorem maggiorePHat_def (α β : ℝ) :
    maggiorePHat α β =
      tsrMomentum α β (schrodingerP (maggioreDomain β)) (maggioreXHat β) := by rfl

/-- Orbital Lorentz generator `M_{μν} = x_μ p_ν - x_ν p_μ` on `maggioreDomain β`. -/
def maggioreM (β : ℝ) : Fin 4 → Fin 4 → WaveOp (maggioreDomain β) :=
  lorentzAlgGen
    (schrodingerX (maggioreDomain β) (isOpen_maggioreDomain β))
    (schrodingerP (maggioreDomain β))

/-- Definitional unfolding of `maggioreM`. -/
theorem maggioreM_def (β : ℝ) :
    maggioreM β = lorentzAlgGen
      (schrodingerX (maggioreDomain β) (isOpen_maggioreDomain β))
      (schrodingerP (maggioreDomain β)) := by rfl

private lemma φOp_zero_eq_zero (β : ℝ) :
    φOp (maggioreDomain β) β (fun _ ↦ 0) contDiffOn_const (maggioreDomain_mapsTo_Iio β) = 0 := by
  rw [φOp_def, ← mulSmoothOp_zero (maggioreDomain β)]
  exact mulSmoothOp_congr _ _ fun _ _ ↦ Complex.ofReal_zero

/-- Maggiore square-root realization `(maggioreXHat β, maggioreM β)` satisfies `IsSnyderAlgebra`
on `WaveOp (maggioreDomain β)`. -/
theorem maggiore_isSnyderAlgebra (β : ℝ) :
    IsSnyderAlgebra β (maggioreXHat β) (maggioreM β) := by
  have hS := smooth_snyder_isSnyderAlgebra
    (isOpen_maggioreDomain β) β isOpen_Iio
    maggiorePhi1 (fun _ ↦ 0) contDiffOn_maggiorePhi1 contDiffOn_const
    (maggioreDomain_mapsTo_Iio β) (fun _ hu ↦ maggiorePhi1_jacobi_eq hu)
  rwa [← maggioreH_def, φOp_zero_eq_zero, ← maggioreXHat_def, ← maggioreM_def] at hS

/-- For `β ≠ 0`, the Maggiore operators `(x̂, p̂, M)` satisfy `IsGeneralizedTSRRelations` with
`φ₁ = maggioreH β`, `φ₂ = 0`, and `tsrInvOp α β x̂ p̂ = β² p²`. -/
theorem maggiore_isGeneralizedTSR (α β : ℝ) (hβ : β ≠ 0) :
    IsGeneralizedTSRRelations α β (maggioreXHat β) (maggiorePHat α β)
      (maggioreM β) (maggioreH β) 0 ∧
      tsrInvOp α β (maggioreXHat β) (maggiorePHat α β) =
        ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq (schrodingerP (maggioreDomain β)) := by
  have hT := smooth_tsr_isGeneralizedTSRRelations
    (isOpen_maggioreDomain β) α β hβ isOpen_Iio
    maggiorePhi1 (fun _ ↦ 0) contDiffOn_maggiorePhi1 contDiffOn_const
    (maggioreDomain_mapsTo_Iio β) (fun _ hu ↦ maggiorePhi1_jacobi_eq hu)
  dsimp only at hT
  rwa [← maggioreH_def, φOp_zero_eq_zero, ← maggioreXHat_def, ← maggiorePHat_def,
    ← maggioreM_def] at hT

/-- Repaired Maggiore cross-commutator `[x̂_μ, p̂_ν] = i η_{μν} h - i α β M_{μν}` for `β ≠ 0`. -/
theorem maggiore_lie_xHat_pHat (α β : ℝ) (hβ : β ≠ 0) (μ ν : Fin 4) :
    ⁅maggioreXHat β μ, maggiorePHat α β ν⁆ =
      Complex.I • (minkowskiMetric μ ν : ℂ) • maggioreH β -
        (Complex.I * ((α * β : ℝ) : ℂ)) • maggioreM β μ ν := by
  have hT := (maggiore_isGeneralizedTSR α β hβ).1
  rw [isGeneralizedTSRRelations_def] at hT
  rw [hT.2.2.2.2.2 μ ν, mul_zero, add_zero, smul_sub, smul_smul, smul_smul]

private lemma lie_maggioreH_maggioreXHat_eq_p (β : ℝ) (μ : Fin 4) :
    ⁅maggioreH β, maggioreXHat β μ⁆ =
      (Complex.I * ((β ^ 2 : ℝ) : ℂ)) • schrodingerP (maggioreDomain β) μ := by
  rw [maggioreXHat_eq_mul]
  have hlie : ⁅maggioreH β,
      schrodingerX (maggioreDomain β) (isOpen_maggioreDomain β) μ * maggioreH β⁆ =
      -⁅schrodingerX (maggioreDomain β) (isOpen_maggioreDomain β) μ, maggioreH β⁆ *
        maggioreH β := by
    simp only [Ring.lie_def]; noncomm_ring
  set h' := φOp (maggioreDomain β) β (deriv maggiorePhi1)
    (ContDiffOn.deriv_of_isOpen (contDiffOn_maggiorePhi1 (n := ∞)) isOpen_Iio (by simp))
    (maggioreDomain_mapsTo_Iio β)
  set h := φOp (maggioreDomain β) β maggiorePhi1 contDiffOn_maggiorePhi1
    (maggioreDomain_mapsTo_Iio β)
  rw [hlie, maggioreH_def,
    lie_schrodingerX_φOp (isOpen_maggioreDomain β) β isOpen_Iio maggiorePhi1
      contDiffOn_maggiorePhi1 (maggioreDomain_mapsTo_Iio β) μ,
    ← neg_smul, Algebra.smul_mul_assoc,
    mul_assoc (schrodingerP (maggioreDomain β) μ) h' h]
  have hprod : h' * h = (-1 / 2 : ℂ) • (1 : WaveOp (maggioreDomain β)) := by
    dsimp only [h', h]
    rw [φOp_def, φOp_def, mulSmoothOp_mul, ← mulSmoothOp_one (maggioreDomain β), mulSmoothOp_smul]
    refine mulSmoothOp_congr _ _ fun p hp ↦ ?_
    have hu : β ^ 2 * minkowskiNormSq p < 1 := (mem_maggioreDomain_iff β p).mp hp
    have hne : Real.sqrt (1 - β ^ 2 * minkowskiNormSq p) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr hu))
    have hr : deriv maggiorePhi1 (β ^ 2 * minkowskiNormSq p) *
        maggiorePhi1 (β ^ 2 * minkowskiNormSq p) = -1 / 2 := by
      rw [deriv_maggiorePhi1 hu, maggiorePhi1_def]; field_simp [hne]
    have hrc : Complex.ofReal (deriv maggiorePhi1 (β ^ 2 * minkowskiNormSq p)) *
        Complex.ofReal (maggiorePhi1 (β ^ 2 * minkowskiNormSq p)) = -1 / 2 := by
      exact_mod_cast hr
    rw [hrc, mul_one]
  rw [hprod, Algebra.mul_smul_comm, mul_one, smul_smul]
  congr 1; ring

/-- Repaired Maggiore commutator `[h, x̂_μ] = i β (α x̂_μ + β p̂_μ)` for `β ≠ 0`. -/
theorem maggiore_lie_h_xHat (α β : ℝ) (hβ : β ≠ 0) (μ : Fin 4) :
    ⁅maggioreH β, maggioreXHat β μ⁆ =
      (Complex.I * (β : ℂ)) • ((α : ℂ) • maggioreXHat β μ + (β : ℂ) • maggiorePHat α β μ) := by
  rw [lie_maggioreH_maggioreXHat_eq_p, maggiorePHat_def,
    tsr_alpha_xHat_add_beta_pHat α β hβ, smul_smul, Complex.ofReal_pow]
  congr 1; ring

/-- Repaired Maggiore commutator `[h, p̂_μ] = -i α (α x̂_μ + β p̂_μ)` for `β ≠ 0`. -/
theorem maggiore_lie_h_pHat (α β : ℝ) (hβ : β ≠ 0) (μ : Fin 4) :
    ⁅maggioreH β, maggiorePHat α β μ⁆ =
      -(Complex.I * (α : ℂ)) • ((α : ℂ) • maggioreXHat β μ + (β : ℂ) • maggiorePHat α β μ) := by
  have hhp : ⁅maggioreH β, schrodingerP (maggioreDomain β) μ⁆ = 0 := by
    rw [maggioreH_def, φOp_def, schrodingerP_def]; exact lie_mulSmoothOp _ _ _ _ _
  conv_lhs => rw [maggiorePHat_def, tsrMomentum_def]
  rw [lie_sub_ring, lie_smul_alg, hhp, zero_sub, maggiore_lie_h_xHat α β hβ μ, smul_smul,
    neg_smul]
  congr 1
  have habc : ((α / β : ℝ) : ℂ) * (β : ℂ) = (α : ℂ) := by exact_mod_cast div_mul_cancel₀ α hβ
  rw [show ((α / β : ℝ) : ℂ) * (Complex.I * (β : ℂ)) =
    Complex.I * (((α / β : ℝ) : ℂ) * (β : ℂ)) from by ring, habc]

private lemma mem_maggioreDomain_one_e1_half :
    (![0, (1 / 2 : ℝ), 0, 0] : Spacetime) ∈ maggioreDomain 1 := by
  rw [mem_maggioreDomain_iff, minkowskiNormSq_def, minkowskiDot_def, Fin.sum_univ_four]; norm_num

private lemma mem_maggioreDomain_one_e2_half :
    (![0, 0, (1 / 2 : ℝ), 0] : Spacetime) ∈ maggioreDomain 1 := by
  rw [mem_maggioreDomain_iff, minkowskiNormSq_def, minkowskiDot_def, Fin.sum_univ_four]; norm_num

private lemma schrodingerX_const_one {U : Set Spacetime} (hU : IsOpen U) (μ : Fin 4) :
    schrodingerX U hU μ (SmoothWaveFun.ofContDiffOn (fun _ ↦ 1) contDiffOn_const) = 0 := by
  ext p; rw [SmoothWaveFun.zero_apply]
  by_cases hp : p ∈ U
  · rw [schrodingerX_apply_of_mem hU μ _ hp]
    have heq := indicator_eventuallyEq_nhds_spacetime hU (fun _ ↦ (1 : ℂ)) hp
    rw [SmoothWaveFun.ofContDiffOn_def, heq.fderiv_eq, fderiv_const_apply, zero_apply, mul_zero]
  · exact schrodingerX_apply_of_notMem hU μ _ hp

private lemma end_lie_apply {U : Set Spacetime} (S T : WaveOp U) (ψ : SmoothWaveFun U) :
    S (T ψ) = ⁅S, T⁆ ψ + T (S ψ) := by
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, sub_add_cancel]

private lemma maggiore_comb_one :
    (1 : ℂ) • maggioreXHat 1 1 + (1 : ℂ) • maggiorePHat 1 1 1 =
      schrodingerP (maggioreDomain 1) 1 := by
  have hc := tsr_alpha_xHat_add_beta_pHat 1 1 one_ne_zero
    (schrodingerP (maggioreDomain 1)) (maggioreXHat 1) 1
  rw [← maggiorePHat_def, Complex.ofReal_one] at hc
  simpa only [one_smul] using hc

/-- Concrete refutation on `WaveOp (maggioreDomain 1)` of the omitted-`i` display formula
`[h, x̂_μ] = β (α x̂_μ + β p̂_μ)` at `α = 1, β = 1, μ = 1`. -/
theorem maggiore_paper_lie_h_xHat_false :
    ⁅maggioreH 1, maggioreXHat 1 1⁆ ≠
      (1 : ℂ) • ((1 : ℂ) • maggioreXHat 1 1 + (1 : ℂ) • maggiorePHat 1 1 1) := by
  intro hfalse
  have htrue := maggiore_lie_h_xHat 1 1 one_ne_zero 1
  rw [Complex.ofReal_one, mul_one] at htrue
  rw [htrue, maggiore_comb_one, one_smul] at hfalse
  let ψ₀ : SmoothWaveFun (maggioreDomain 1) :=
    SmoothWaveFun.ofContDiffOn (fun _ ↦ 1) contDiffOn_const
  have hp₀ := mem_maggioreDomain_one_e1_half
  have happ : (Complex.I • schrodingerP (maggioreDomain 1) 1) ψ₀ ![0, (1 / 2 : ℝ), 0, 0] =
      schrodingerP (maggioreDomain 1) 1 ψ₀ ![0, (1 / 2 : ℝ), 0, 0] := by rw [hfalse]
  rw [LinearMap.smul_apply, SmoothWaveFun.smul_apply, schrodingerP_apply_of_mem 1 ψ₀ hp₀,
    SmoothWaveFun.ofContDiffOn_apply_of_mem contDiffOn_const hp₀] at happ
  have him := congr_arg Complex.im happ
  norm_num at him

/-- Concrete refutation on `WaveOp (maggioreDomain 1)` of the omitted-`i` display formula
`[h, p̂_μ] = -α (α x̂_μ + β p̂_μ)` at `α = 1, β = 1, μ = 1`. -/
theorem maggiore_paper_lie_h_pHat_false :
    ⁅maggioreH 1, maggiorePHat 1 1 1⁆ ≠
      -(1 : ℂ) • ((1 : ℂ) • maggioreXHat 1 1 + (1 : ℂ) • maggiorePHat 1 1 1) := by
  intro hfalse
  have htrue := maggiore_lie_h_pHat 1 1 one_ne_zero 1
  rw [Complex.ofReal_one, mul_one] at htrue
  rw [htrue, maggiore_comb_one, neg_smul, neg_one_smul] at hfalse
  let ψ₀ : SmoothWaveFun (maggioreDomain 1) :=
    SmoothWaveFun.ofContDiffOn (fun _ ↦ 1) contDiffOn_const
  have hp₀ := mem_maggioreDomain_one_e1_half
  have happ : (-(Complex.I • schrodingerP (maggioreDomain 1) 1)) ψ₀ ![0, (1 / 2 : ℝ), 0, 0] =
      (-schrodingerP (maggioreDomain 1) 1) ψ₀ ![0, (1 / 2 : ℝ), 0, 0] := by rw [hfalse]
  rw [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.neg_apply, SmoothWaveFun.neg_apply,
    SmoothWaveFun.smul_apply, SmoothWaveFun.neg_apply, schrodingerP_apply_of_mem 1 ψ₀ hp₀,
    SmoothWaveFun.ofContDiffOn_apply_of_mem contDiffOn_const hp₀] at happ
  have him := congr_arg Complex.im happ
  norm_num at him

/-- Concrete refutation on `WaveOp (maggioreDomain 1)` of the omitted-`i` display formula
`[x̂_μ, p̂_ν] = i η_{μν} h - α β M_{μν}` at `α = 1, β = 1, μ = 1, ν = 2`. -/
theorem maggiore_paper_lie_xHat_pHat_false :
    ⁅maggioreXHat 1 1, maggiorePHat 1 1 2⁆ ≠
      Complex.I • (minkowskiMetric 1 2 : ℂ) • maggioreH 1 -
        ((1 : ℝ) : ℂ) • maggioreM 1 1 2 := by
  intro hfalse
  have htrue := maggiore_lie_xHat_pHat 1 1 one_ne_zero 1 2
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  rw [htrue, minkowskiMetric_of_ne h12, Complex.ofReal_zero, zero_smul, smul_zero, zero_sub,
    zero_sub, Complex.ofReal_mul, Complex.ofReal_one, mul_one, mul_one, one_smul] at hfalse
  set U := maggioreDomain 1
  have hU := isOpen_maggioreDomain 1
  have hH := isMinkowskiHeisenberg_schrodinger U hU
  let ψ₀ : SmoothWaveFun U := SmoothWaveFun.ofContDiffOn (fun _ ↦ 1) contDiffOn_const
  have hxψ₀ : ∀ μ, schrodingerX U hU μ ψ₀ = 0 := schrodingerX_const_one hU
  have hMψ₀ : maggioreM 1 1 2 ψ₀ = 0 := by
    rw [maggioreM_def, lorentzAlgGen_def, LinearMap.sub_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, end_lie_apply (schrodingerX U hU 1) (schrodingerP U 2) ψ₀,
      end_lie_apply (schrodingerX U hU 2) (schrodingerP U 1) ψ₀,
      hH.lie_x_p 1 2, hH.lie_x_p 2 1,
      minkowskiMetric_of_ne h12, minkowskiMetric_of_ne h12.symm, hxψ₀ 1, hxψ₀ 2]
    simp
  have hMp₁ : maggioreM 1 1 2 (schrodingerP U 1 ψ₀) = Complex.I • (schrodingerP U 2 ψ₀) := by
    have hLp := hH.isLorentzVector_p
    rw [isLorentzVector_def] at hLp
    rw [end_lie_apply, hMψ₀, map_zero, add_zero, maggioreM_def, hLp 1 2 1,
      minkowskiMetric_self, minkowskiSign_one, minkowskiMetric_of_ne h12.symm]
    simp
  have hp₁ := mem_maggioreDomain_one_e2_half
  have happ : (-(Complex.I • maggioreM 1 1 2)) (schrodingerP U 1 ψ₀) ![0, 0, (1 / 2 : ℝ), 0] =
      (-maggioreM 1 1 2) (schrodingerP U 1 ψ₀) ![0, 0, (1 / 2 : ℝ), 0] := by rw [hfalse]
  rw [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.neg_apply, hMp₁,
    SmoothWaveFun.neg_apply, SmoothWaveFun.smul_apply, SmoothWaveFun.smul_apply,
    SmoothWaveFun.neg_apply, SmoothWaveFun.smul_apply, schrodingerP_apply_of_mem 2 ψ₀ hp₁,
    SmoothWaveFun.ofContDiffOn_apply_of_mem contDiffOn_const hp₁] at happ
  have hre := congr_arg Complex.re happ
  norm_num at hre

end Papers.arxiv_2407_10616

end
