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

public import Papers.arxiv_2407_10616.Minkowski
public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Canonical Phase-Space Poisson Algebra and Invariant Chain Rule

This module develops the smooth classical phase-space Poisson algebra over 4-dimensional Minkowski
spacetime, proves that the canonical Minkowski Poisson bracket satisfies
`LinearMap.IsPoissonBracket` on arbitrary open phase-space domains, establishes the canonical
coordinate and Lorentz algebra Poisson brackets, and proves the chain rule for Lorentz-invariant
phase-space functions `F(u, v, z)` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_10616.SmoothPhaseFun`: smooth (`C^∞`) real-valued functions on a subset
  `Ω` of `PhaseSpace` extended by zero outside `Ω`, forming a commutative `ℝ`-algebra.
- `Papers.arxiv_2407_10616.partialX`, `Papers.arxiv_2407_10616.partialP`,
  `Papers.arxiv_2407_10616.pointwisePoisson`,
  `Papers.arxiv_2407_10616.canonicalPoissonBracket`,
  `Papers.arxiv_2407_10616.isPoissonBracket_canonicalPoissonBracket`: canonical Minkowski
  phase-space Poisson bracket and proof that it satisfies `LinearMap.IsPoissonBracket` on open
  domains.
- `Papers.arxiv_2407_10616.coordX`, `Papers.arxiv_2407_10616.coordP`,
  `Papers.arxiv_2407_10616.lorentzPhaseGen`: canonical position, momentum, and Lorentz
  generator elements of `SmoothPhaseFun Ω` and their Poisson brackets.
- `Papers.arxiv_2407_10616.du`, `Papers.arxiv_2407_10616.dv`, `Papers.arxiv_2407_10616.dz`,
  `Papers.arxiv_2407_10616.invPoissonExpr`, `Papers.arxiv_2407_10616.phaseInvMap`,
  `Papers.arxiv_2407_10616.pointwisePoisson_comp_phaseInvMap`: directional derivatives and
  induced Poisson bracket chain rule on `(u, v, z)`.
- `Papers.arxiv_2407_10616.IsTSRPoissonAlgebra`,
  `Papers.arxiv_2407_10616.ansatzX`, `Papers.arxiv_2407_10616.ansatzP`,
  `Papers.arxiv_2407_10616.tsrPde1`..`Papers.arxiv_2407_10616.tsrPde7`,
  `Papers.arxiv_2407_10616.tsrPde5Paper`: generalized TSR Poisson algebra predicate,
  phase-space ansatz, and master PDE definitions.

## Source correspondence

From `main.tex` (`arXiv:2407.10616v1`):
- Section 4 (`\label{0.1}`--`\label{0.7}`, `\label{e-1}`--`\label{e-7}`): canonical phase-space
  Poisson brackets, Lorentz algebra brackets, differential chain rule in `(u, v, z)`, and master
  PDE definitions.

## Formalization Notes

In `main.tex` (`arXiv:2407.10616v1`), Section 4, equation
`\eqref{e-5}`, the leading term is printed as `-2 f ∂f̃/∂u`, whereas `{x̂_μ, p̂_ν}` gives
`+2 f ∂f̃/∂u` (captured in `tsrPde5` vs. `tsrPde5Paper`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_10616

open scoped ContDiff Topology

private lemma indicator_eventuallyEq_nhds {Ω : Set PhaseSpace}
    (hΩ : IsOpen Ω) (F : PhaseSpace → ℝ) {w : PhaseSpace} (hw : w ∈ Ω) :
    Set.indicator Ω F =ᶠ[𝓝 w] F :=
  Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) fun _ hy ↦ Set.indicator_of_mem hy F

/-! ### Smooth Phase-Space Algebra -/

/-- Smooth (`C^∞`) real-valued functions on a subset `Ω` of classical phase space, canonically
extended by zero outside `Ω`. -/
structure SmoothPhaseFun (Ω : Set PhaseSpace) : Type where
  /-- Underlying function on `PhaseSpace`. -/
  toFun : PhaseSpace → ℝ
  /-- Smoothness (`C^∞`) on `Ω`. -/
  contDiffOn' : ContDiffOn ℝ ⊤ toFun Ω
  /-- Vanishing outside `Ω` so algebra equality matches equality on `Ω`. -/
  eq_zero_of_not_mem' : ∀ w ∉ Ω, toFun w = 0

instance (Ω : Set PhaseSpace) : FunLike (SmoothPhaseFun Ω) PhaseSpace ℝ where
  coe := SmoothPhaseFun.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `SmoothPhaseFun Ω`. -/
@[ext]
theorem SmoothPhaseFun.ext {Ω : Set PhaseSpace} {f g : SmoothPhaseFun Ω}
    (h : ∀ w : PhaseSpace, f w = g w) : f = g :=
  DFunLike.ext f g h

/-- Definitional unfolding of coercion from `SmoothPhaseFun Ω` to `PhaseSpace → ℝ`. -/
theorem SmoothPhaseFun.coe_def {Ω : Set PhaseSpace} (f : SmoothPhaseFun Ω) :
    (f : PhaseSpace → ℝ) = f.toFun :=
  rfl

@[simp]
theorem SmoothPhaseFun.coe_mk {Ω : Set PhaseSpace} (f : PhaseSpace → ℝ)
    (hf : ContDiffOn ℝ ⊤ f Ω) (h0 : ∀ w ∉ Ω, f w = 0) :
    ((⟨f, hf, h0⟩ : SmoothPhaseFun Ω) : PhaseSpace → ℝ) = f :=
  rfl

/-- Every element of `SmoothPhaseFun Ω` is `C^∞` on `Ω`. -/
theorem SmoothPhaseFun.contDiffOn {Ω : Set PhaseSpace} (f : SmoothPhaseFun Ω) :
    ContDiffOn ℝ ⊤ f Ω :=
  f.contDiffOn'

/-- Every element of `SmoothPhaseFun Ω` vanishes outside `Ω`. -/
@[simp]
theorem SmoothPhaseFun.eq_zero_of_not_mem {Ω : Set PhaseSpace} (f : SmoothPhaseFun Ω)
    {w : PhaseSpace} (hw : w ∉ Ω) :
    f w = 0 :=
  f.eq_zero_of_not_mem' w hw

/-- Construct an element of `SmoothPhaseFun Ω` from any function that is `C^∞` on `Ω`. -/
def SmoothPhaseFun.ofContDiffOn {Ω : Set PhaseSpace} (f : PhaseSpace → ℝ)
    (hf : ContDiffOn ℝ ⊤ f Ω) : SmoothPhaseFun Ω where
  toFun := Set.indicator Ω f
  contDiffOn' := hf.congr fun _ hw ↦ Set.indicator_of_mem hw f
  eq_zero_of_not_mem' _ hw := Set.indicator_of_notMem hw f

/-- Definitional unfolding of `SmoothPhaseFun.ofContDiffOn`. -/
theorem SmoothPhaseFun.ofContDiffOn_def {Ω : Set PhaseSpace} (f : PhaseSpace → ℝ)
    (hf : ContDiffOn ℝ ⊤ f Ω) :
    (SmoothPhaseFun.ofContDiffOn f hf : PhaseSpace → ℝ) = Set.indicator Ω f :=
  rfl

/-- Pointwise evaluation of `SmoothPhaseFun.ofContDiffOn`. -/
@[simp]
theorem SmoothPhaseFun.ofContDiffOn_apply {Ω : Set PhaseSpace} (f : PhaseSpace → ℝ)
    (hf : ContDiffOn ℝ ⊤ f Ω) (w : PhaseSpace) :
    SmoothPhaseFun.ofContDiffOn f hf w = Set.indicator Ω f w :=
  rfl

/-- Evaluation of `SmoothPhaseFun.ofContDiffOn` at a point of `Ω`. -/
theorem SmoothPhaseFun.ofContDiffOn_apply_of_mem {Ω : Set PhaseSpace} {f : PhaseSpace → ℝ}
    (hf : ContDiffOn ℝ ⊤ f Ω) {w : PhaseSpace} (hw : w ∈ Ω) :
    SmoothPhaseFun.ofContDiffOn f hf w = f w :=
  Set.indicator_of_mem hw f

/-- Evaluation of `SmoothPhaseFun.ofContDiffOn` at a point outside `Ω`. -/
theorem SmoothPhaseFun.ofContDiffOn_apply_of_notMem {Ω : Set PhaseSpace} {f : PhaseSpace → ℝ}
    (hf : ContDiffOn ℝ ⊤ f Ω) {w : PhaseSpace} (hw : w ∉ Ω) :
    SmoothPhaseFun.ofContDiffOn f hf w = 0 :=
  Set.indicator_of_notMem hw f

instance (Ω : Set PhaseSpace) : CommRing (SmoothPhaseFun Ω) where
  zero := ⟨fun _ ↦ 0, contDiffOn_const, fun _ _ ↦ rfl⟩
  one := SmoothPhaseFun.ofContDiffOn (fun _ ↦ 1) contDiffOn_const
  add f g := ⟨fun w ↦ f w + g w, f.contDiffOn.add g.contDiffOn,
    fun w hw ↦ by simp [f.eq_zero_of_not_mem hw, g.eq_zero_of_not_mem hw]⟩
  neg f := ⟨fun w ↦ -f w, f.contDiffOn.neg, fun w hw ↦ by simp [f.eq_zero_of_not_mem hw]⟩
  sub f g := ⟨fun w ↦ f w - g w, f.contDiffOn.sub g.contDiffOn,
    fun w hw ↦ by simp [f.eq_zero_of_not_mem hw, g.eq_zero_of_not_mem hw]⟩
  mul f g := ⟨fun w ↦ f w * g w, f.contDiffOn.mul g.contDiffOn,
    fun w hw ↦ by simp [f.eq_zero_of_not_mem hw]⟩
  nsmul n f := ⟨fun w ↦ (n : ℝ) * f w, contDiffOn_const.mul f.contDiffOn,
    fun w hw ↦ by simp [f.eq_zero_of_not_mem hw]⟩
  zsmul z f := ⟨fun w ↦ (z : ℝ) * f w, contDiffOn_const.mul f.contDiffOn,
    fun w hw ↦ by simp [f.eq_zero_of_not_mem hw]⟩
  nsmul_zero f := by ext w; change (0 : ℕ) * f w = 0; simp
  nsmul_succ n f := by ext w; change ((n + 1 : ℕ) : ℝ) * f w = (n : ℝ) * f w + f w; push_cast; ring
  zsmul_zero' f := by ext w; change ((0 : ℤ) : ℝ) * f w = 0; simp
  zsmul_succ' n f := by
    ext w
    change ((Int.ofNat n.succ : ℤ) : ℝ) * f w = ((Int.ofNat n : ℤ) : ℝ) * f w + f w
    simp; ring
  zsmul_neg' n f := by
    ext w
    change ((Int.negSucc n : ℤ) : ℝ) * f w = -(((Int.ofNat n.succ : ℤ) : ℝ) * f w)
    simp [Int.negSucc_eq]; ring
  add_assoc a b c := by ext w; exact add_assoc _ _ _
  zero_add a := by ext w; exact zero_add _
  add_zero a := by ext w; exact add_zero _
  neg_add_cancel a := by ext w; exact neg_add_cancel _
  add_comm a b := by ext w; exact add_comm _ _
  left_distrib a b c := by ext w; exact left_distrib _ _ _
  right_distrib a b c := by ext w; exact right_distrib _ _ _
  zero_mul a := by ext w; exact zero_mul _
  mul_zero a := by ext w; exact mul_zero _
  mul_assoc a b c := by ext w; exact mul_assoc _ _ _
  one_mul a := by
    ext w
    change Set.indicator Ω (fun _ ↦ (1 : ℝ)) w * a w = a w
    by_cases hw : w ∈ Ω <;> simp [hw]
  mul_one a := by
    ext w
    change a w * Set.indicator Ω (fun _ ↦ (1 : ℝ)) w = a w
    by_cases hw : w ∈ Ω <;> simp [hw]
  sub_eq_add_neg a b := by ext w; exact sub_eq_add_neg _ _
  mul_comm a b := by ext w; exact mul_comm _ _

instance (Ω : Set PhaseSpace) : Algebra ℝ (SmoothPhaseFun Ω) where
  algebraMap :=
    { toFun := fun r ↦ SmoothPhaseFun.ofContDiffOn (fun _ ↦ r) contDiffOn_const
      map_one' := rfl
      map_mul' := fun x y ↦ by
        ext w
        change Set.indicator Ω (fun _ ↦ x * y) w =
          Set.indicator Ω (fun _ ↦ x) w * Set.indicator Ω (fun _ ↦ y) w
        by_cases hw : w ∈ Ω <;> simp [hw]
      map_zero' := by
        ext w
        change Set.indicator Ω (fun _ ↦ (0 : ℝ)) w = 0
        by_cases hw : w ∈ Ω <;> simp [hw]
      map_add' := fun x y ↦ by
        ext w
        change Set.indicator Ω (fun _ ↦ x + y) w =
          Set.indicator Ω (fun _ ↦ x) w + Set.indicator Ω (fun _ ↦ y) w
        by_cases hw : w ∈ Ω <;> simp [hw] }
  smul r f := ⟨fun w ↦ r * f w, contDiffOn_const.mul f.contDiffOn,
    fun w hw ↦ by simp [f.eq_zero_of_not_mem hw]⟩
  commutes' r f := by ext w; exact mul_comm _ _
  smul_def' r f := by
    ext w
    change r * f w = Set.indicator Ω (fun _ ↦ r) w * f w
    by_cases hw : w ∈ Ω <;> simp [hw]

/-- Evaluation of `0 : SmoothPhaseFun Ω` at a point. -/
@[simp]
theorem SmoothPhaseFun.zero_apply {Ω : Set PhaseSpace} (w : PhaseSpace) :
    (0 : SmoothPhaseFun Ω) w = 0 := rfl

/-- Evaluation of `1 : SmoothPhaseFun Ω` at a point. -/
@[simp]
theorem SmoothPhaseFun.one_apply {Ω : Set PhaseSpace} (w : PhaseSpace) :
    (1 : SmoothPhaseFun Ω) w = Set.indicator Ω (fun _ ↦ (1 : ℝ)) w := rfl

/-- Evaluation of `1 : SmoothPhaseFun Ω` at a point in `Ω`. -/
theorem SmoothPhaseFun.one_apply_of_mem {Ω : Set PhaseSpace} {w : PhaseSpace} (hw : w ∈ Ω) :
    (1 : SmoothPhaseFun Ω) w = 1 :=
  Set.indicator_of_mem hw (fun _ ↦ (1 : ℝ))

/-- Pointwise evaluation of addition in `SmoothPhaseFun Ω`. -/
@[simp]
theorem SmoothPhaseFun.add_apply {Ω : Set PhaseSpace} (f g : SmoothPhaseFun Ω) (w : PhaseSpace) :
    (f + g) w = f w + g w := rfl

/-- Pointwise evaluation of negation in `SmoothPhaseFun Ω`. -/
@[simp]
theorem SmoothPhaseFun.neg_apply {Ω : Set PhaseSpace} (f : SmoothPhaseFun Ω) (w : PhaseSpace) :
    (-f) w = -f w := rfl

/-- Pointwise evaluation of subtraction in `SmoothPhaseFun Ω`. -/
@[simp]
theorem SmoothPhaseFun.sub_apply {Ω : Set PhaseSpace} (f g : SmoothPhaseFun Ω) (w : PhaseSpace) :
    (f - g) w = f w - g w := rfl

/-- Pointwise evaluation of multiplication in `SmoothPhaseFun Ω`. -/
@[simp]
theorem SmoothPhaseFun.mul_apply {Ω : Set PhaseSpace} (f g : SmoothPhaseFun Ω) (w : PhaseSpace) :
    (f * g) w = f w * g w := rfl

/-- Pointwise evaluation of scalar multiplication in `SmoothPhaseFun Ω`. -/
@[simp]
theorem SmoothPhaseFun.smul_apply {Ω : Set PhaseSpace} (r : ℝ) (f : SmoothPhaseFun Ω)
    (w : PhaseSpace) : (r • f) w = r * f w := rfl

/-- Pointwise evaluation of `algebraMap ℝ (SmoothPhaseFun Ω)`. -/
@[simp]
theorem SmoothPhaseFun.algebraMap_apply {Ω : Set PhaseSpace} (r : ℝ) (w : PhaseSpace) :
    algebraMap ℝ (SmoothPhaseFun Ω) r w = Set.indicator Ω (fun _ ↦ r) w := rfl

/-- Pointwise evaluation of `algebraMap ℝ (SmoothPhaseFun Ω)` at a point in `Ω`. -/
theorem SmoothPhaseFun.algebraMap_apply_of_mem {Ω : Set PhaseSpace} (r : ℝ) {w : PhaseSpace}
    (hw : w ∈ Ω) : algebraMap ℝ (SmoothPhaseFun Ω) r w = r :=
  Set.indicator_of_mem hw (fun _ ↦ r)

/-! ### Phase-Space Partial Derivatives and Canonical Poisson Bracket -/

/-- Partial derivative `∂F / ∂x_μ` on phase space. -/
def partialX (μ : Fin 4) (F : PhaseSpace → ℝ) (w : PhaseSpace) : ℝ :=
  fderiv ℝ F w (Pi.single μ 1, 0)

/-- Definitional unfolding of `partialX`. -/
theorem partialX_def (μ : Fin 4) (F : PhaseSpace → ℝ) (w : PhaseSpace) :
    partialX μ F w = fderiv ℝ F w (Pi.single μ 1, 0) := rfl

/-- Partial derivative `∂F / ∂p_μ` on phase space. -/
def partialP (μ : Fin 4) (F : PhaseSpace → ℝ) (w : PhaseSpace) : ℝ :=
  fderiv ℝ F w (0, Pi.single μ 1)

/-- Definitional unfolding of `partialP`. -/
theorem partialP_def (μ : Fin 4) (F : PhaseSpace → ℝ) (w : PhaseSpace) :
    partialP μ F w = fderiv ℝ F w (0, Pi.single μ 1) := rfl

/-- Evaluation of `partialX` from a Fréchet derivative witness. -/
theorem HasFDerivAt.partialX {F : PhaseSpace → ℝ} {L : PhaseSpace →L[ℝ] ℝ} {w : PhaseSpace}
    (hF : HasFDerivAt F L w) (μ : Fin 4) :
    partialX μ F w = L (Pi.single μ 1, 0) := by
  rw [partialX_def, hF.fderiv]

/-- Evaluation of `partialP` from a Fréchet derivative witness. -/
theorem HasFDerivAt.partialP {F : PhaseSpace → ℝ} {L : PhaseSpace →L[ℝ] ℝ} {w : PhaseSpace}
    (hF : HasFDerivAt F L w) (μ : Fin 4) :
    partialP μ F w = L (0, Pi.single μ 1) := by
  rw [partialP_def, hF.fderiv]

private lemma contDiffOn_partialX {Ω : Set PhaseSpace} (hΩ : IsOpen Ω) {F : PhaseSpace → ℝ}
    (hF : ContDiffOn ℝ ⊤ F Ω) (μ : Fin 4) : ContDiffOn ℝ ⊤ (partialX μ F) Ω :=
  (ContinuousLinearMap.apply ℝ ℝ (Pi.single μ 1, 0)).contDiff.comp_contDiffOn
    (hF.fderiv_of_isOpen hΩ le_top)

private lemma contDiffOn_partialP {Ω : Set PhaseSpace} (hΩ : IsOpen Ω) {F : PhaseSpace → ℝ}
    (hF : ContDiffOn ℝ ⊤ F Ω) (μ : Fin 4) : ContDiffOn ℝ ⊤ (partialP μ F) Ω :=
  (ContinuousLinearMap.apply ℝ ℝ (0, Pi.single μ 1)).contDiff.comp_contDiffOn
    (hF.fderiv_of_isOpen hΩ le_top)

private lemma fderiv_dir_comm {F : PhaseSpace → ℝ} {w : PhaseSpace}
    (hF : ContDiffAt ℝ ⊤ F w) (u v : PhaseSpace) :
    fderiv ℝ (fun y ↦ fderiv ℝ F y u) w v = fderiv ℝ (fun y ↦ fderiv ℝ F y v) w u := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ F) w :=
    (hF.fderiv_right (le_top : (1 : ℕ∞ω) + 1 ≤ ⊤)).differentiableAt one_ne_zero
  have h2 : ∀ z, fderiv ℝ (fun y ↦ fderiv ℝ F y z) w =
      (ContinuousLinearMap.apply ℝ ℝ z).comp (fderiv ℝ (fderiv ℝ F) w) := fun z ↦
    ((ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt.comp w h1.hasFDerivAt).fderiv
  rw [h2 u, h2 v]
  exact (hF.isSymmSndFDerivAt (le_top : minSmoothness ℝ 2 ≤ ⊤)).eq v u

/-- Pointwise canonical Minkowski Poisson bracket `{F, G}` on `PhaseSpace → ℝ`. -/
def pointwisePoisson (F G : PhaseSpace → ℝ) (w : PhaseSpace) : ℝ :=
  ∑ μ : Fin 4,
    minkowskiSign μ * (partialX μ F w * partialP μ G w - partialP μ F w * partialX μ G w)

/-- Definitional unfolding of `pointwisePoisson`. -/
theorem pointwisePoisson_def (F G : PhaseSpace → ℝ) (w : PhaseSpace) :
    pointwisePoisson F G w =
      ∑ μ : Fin 4,
        minkowskiSign μ * (partialX μ F w * partialP μ G w - partialP μ F w * partialX μ G w) :=
  rfl

private lemma pointwisePoisson_congr_left {F₁ F₂ : PhaseSpace → ℝ} (G : PhaseSpace → ℝ)
    {w : PhaseSpace} (h : F₁ =ᶠ[𝓝 w] F₂) :
    pointwisePoisson F₁ G w = pointwisePoisson F₂ G w := by
  simp only [pointwisePoisson, partialX_def, partialP_def, h.fderiv_eq]

private lemma pointwisePoisson_congr_right (F : PhaseSpace → ℝ) {G₁ G₂ : PhaseSpace → ℝ}
    {w : PhaseSpace} (h : G₁ =ᶠ[𝓝 w] G₂) :
    pointwisePoisson F G₁ w = pointwisePoisson F G₂ w := by
  simp only [pointwisePoisson, partialX_def, partialP_def, h.fderiv_eq]

/-- Alternating property `{F, F} = 0` of `pointwisePoisson`. -/
theorem pointwisePoisson_self (F : PhaseSpace → ℝ) (w : PhaseSpace) :
    pointwisePoisson F F w = 0 := by
  refine Finset.sum_eq_zero fun μ _ ↦ ?_; ring

/-- Skew-symmetry `{F, G} = -{G, F}` of `pointwisePoisson`. -/
theorem pointwisePoisson_skew (F G : PhaseSpace → ℝ) (w : PhaseSpace) :
    pointwisePoisson F G w = -pointwisePoisson G F w := by
  rw [pointwisePoisson_def, pointwisePoisson_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_; ring

/-- Left additivity of `pointwisePoisson` at a point of differentiability. -/
theorem pointwisePoisson_add_left {F₁ F₂ G : PhaseSpace → ℝ} {w : PhaseSpace}
    (hF₁ : DifferentiableAt ℝ F₁ w) (hF₂ : DifferentiableAt ℝ F₂ w) :
    pointwisePoisson (fun y ↦ F₁ y + F₂ y) G w =
      pointwisePoisson F₁ G w + pointwisePoisson F₂ G w := by
  simp only [pointwisePoisson, partialX_def, partialP_def, fderiv_fun_add hF₁ hF₂, add_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_; ring

/-- Right additivity of `pointwisePoisson` at a point of differentiability. -/
theorem pointwisePoisson_add_right {F G₁ G₂ : PhaseSpace → ℝ} {w : PhaseSpace}
    (hG₁ : DifferentiableAt ℝ G₁ w) (hG₂ : DifferentiableAt ℝ G₂ w) :
    pointwisePoisson F (fun y ↦ G₁ y + G₂ y) w =
      pointwisePoisson F G₁ w + pointwisePoisson F G₂ w := by
  rw [pointwisePoisson_skew, pointwisePoisson_add_left hG₁ hG₂,
    pointwisePoisson_skew G₁ F, pointwisePoisson_skew G₂ F]; ring

/-- Left scalar homogeneity of `pointwisePoisson` at a point of differentiability. -/
theorem pointwisePoisson_smul_left (c : ℝ) {F G : PhaseSpace → ℝ} {w : PhaseSpace}
    (hF : DifferentiableAt ℝ F w) :
    pointwisePoisson (fun y ↦ c * F y) G w = c * pointwisePoisson F G w := by
  simp only [pointwisePoisson, partialX_def, partialP_def, fderiv_const_mul hF, smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_; ring

/-- Right scalar homogeneity of `pointwisePoisson` at a point of differentiability. -/
theorem pointwisePoisson_smul_right (c : ℝ) {F G : PhaseSpace → ℝ} {w : PhaseSpace}
    (hG : DifferentiableAt ℝ G w) :
    pointwisePoisson F (fun y ↦ c * G y) w = c * pointwisePoisson F G w := by
  rw [pointwisePoisson_skew, pointwisePoisson_smul_left c hG, pointwisePoisson_skew G F]; ring

/-- Right Leibniz rule `{F, G * H} = {F, G} * H + G * {F, H}` at a point of differentiability. -/
theorem pointwisePoisson_mul_right {F G H : PhaseSpace → ℝ} {w : PhaseSpace}
    (hG : DifferentiableAt ℝ G w) (hH : DifferentiableAt ℝ H w) :
    pointwisePoisson F (fun y ↦ G y * H y) w =
      pointwisePoisson F G w * H w + G w * pointwisePoisson F H w := by
  simp only [pointwisePoisson, partialX_def, partialP_def, fderiv_fun_mul hG hH, add_apply,
    smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_; ring

/-- Left Leibniz rule `{F * G, H} = F * {G, H} + {F, H} * G` at a point of differentiability. -/
theorem pointwisePoisson_mul_left {F G H : PhaseSpace → ℝ} {w : PhaseSpace}
    (hF : DifferentiableAt ℝ F w) (hG : DifferentiableAt ℝ G w) :
    pointwisePoisson (fun y ↦ F y * G y) H w =
      F w * pointwisePoisson G H w + pointwisePoisson F H w * G w := by
  rw [pointwisePoisson_skew, pointwisePoisson_mul_right hF hG, pointwisePoisson_skew H G,
    pointwisePoisson_skew H F]; ring

/-- Smoothness of `pointwisePoisson F G` on an open phase-space domain `Ω`. -/
theorem contDiffOn_pointwisePoisson {Ω : Set PhaseSpace} (hΩ : IsOpen Ω)
    {F G : PhaseSpace → ℝ} (hF : ContDiffOn ℝ ⊤ F Ω) (hG : ContDiffOn ℝ ⊤ G Ω) :
    ContDiffOn ℝ ⊤ (pointwisePoisson F G) Ω :=
  ContDiffOn.sum fun μ _ ↦ contDiffOn_const.mul
    (((contDiffOn_partialX hΩ hF μ).mul (contDiffOn_partialP hΩ hG μ)).sub
      ((contDiffOn_partialP hΩ hF μ).mul (contDiffOn_partialX hΩ hG μ)))

private def jacobiSecondTerm (F G H : PhaseSpace → ℝ) (w : PhaseSpace) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    minkowskiSign μ * minkowskiSign ν *
      (partialX μ F w * (partialX ν G w * partialP μ (partialP ν H) w -
          partialP ν G w * partialP μ (partialX ν H) w) -
        partialP μ F w * (partialX ν G w * partialX μ (partialP ν H) w -
          partialP ν G w * partialX μ (partialX ν H) w))

private lemma fderiv_pointwisePoisson_dir {Ω : Set PhaseSpace} (hΩ : IsOpen Ω)
    {G H : PhaseSpace → ℝ} (hG : ContDiffOn ℝ ⊤ G Ω) (hH : ContDiffOn ℝ ⊤ H Ω)
    {w : PhaseSpace} (hw : w ∈ Ω) (v : PhaseSpace) :
    fderiv ℝ (pointwisePoisson G H) w v =
      ∑ ν : Fin 4, minkowskiSign ν *
        ((fderiv ℝ (partialX ν G) w v * partialP ν H w +
            partialX ν G w * fderiv ℝ (partialP ν H) w v) -
          (fderiv ℝ (partialP ν G) w v * partialX ν H w +
            partialP ν G w * fderiv ℝ (partialX ν H) w v)) := by
  have hd : ∀ F : PhaseSpace → ℝ, ContDiffOn ℝ ⊤ F Ω → DifferentiableAt ℝ F w := fun F hF ↦
    (hF.differentiableOn (by simp) w hw).differentiableAt (hΩ.mem_nhds hw)
  have h1 := fun ν ↦ hd _ (contDiffOn_partialX hΩ hG ν)
  have h2 := fun ν ↦ hd _ (contDiffOn_partialP hΩ hH ν)
  have h3 := fun ν ↦ hd _ (contDiffOn_partialP hΩ hG ν)
  have h4 := fun ν ↦ hd _ (contDiffOn_partialX hΩ hH ν)
  have hterm : ∀ ν ∈ (Finset.univ : Finset (Fin 4)), DifferentiableAt ℝ
      (fun y ↦ minkowskiSign ν * (partialX ν G y * partialP ν H y -
        partialP ν G y * partialX ν H y)) w :=
    fun ν _ ↦ (((h1 ν).fun_mul (h2 ν)).fun_sub ((h3 ν).fun_mul (h4 ν))).const_mul _
  change fderiv ℝ (fun y ↦ ∑ ν : Fin 4, minkowskiSign ν *
    (partialX ν G y * partialP ν H y - partialP ν G y * partialX ν H y)) w v = _
  rw [fderiv_fun_sum hterm, sum_apply]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [fderiv_const_mul (((h1 ν).fun_mul (h2 ν)).fun_sub ((h3 ν).fun_mul (h4 ν))),
    fderiv_fun_sub ((h1 ν).fun_mul (h2 ν)) ((h3 ν).fun_mul (h4 ν)),
    fderiv_fun_mul (h1 ν) (h2 ν), fderiv_fun_mul (h3 ν) (h4 ν)]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

private lemma pointwisePoisson_nested_eq {Ω : Set PhaseSpace} (hΩ : IsOpen Ω)
    {F G H : PhaseSpace → ℝ} (hG : ContDiffOn ℝ ⊤ G Ω) (hH : ContDiffOn ℝ ⊤ H Ω)
    {w : PhaseSpace} (hw : w ∈ Ω) :
    pointwisePoisson F (pointwisePoisson G H) w =
      jacobiSecondTerm F G H w - jacobiSecondTerm F H G w := by
  simp only [pointwisePoisson_def, partialX_def, partialP_def,
    fderiv_pointwisePoisson_dir hΩ hG hH hw, jacobiSecondTerm, mul_sub, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  ring

private lemma jacobiSecondTerm_symm {F G H : PhaseSpace → ℝ} {w : PhaseSpace}
    (hH : ContDiffAt ℝ ⊤ H w) :
    jacobiSecondTerm F G H w = jacobiSecondTerm G F H w := by
  have dX : ∀ α β : Fin 4,
      partialX α (partialX β H) w = partialX β (partialX α H) w :=
    fun α β ↦ fderiv_dir_comm hH (Pi.single β 1, 0) (Pi.single α 1, 0)
  have dP : ∀ α β : Fin 4,
      partialP α (partialP β H) w = partialP β (partialP α H) w :=
    fun α β ↦ fderiv_dir_comm hH (0, Pi.single β 1) (0, Pi.single α 1)
  have dPX : ∀ α β : Fin 4,
      partialP α (partialX β H) w = partialX β (partialP α H) w :=
    fun α β ↦ fderiv_dir_comm hH (Pi.single β 1, 0) (0, Pi.single α 1)
  rw [jacobiSecondTerm, jacobiSecondTerm,
    Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))) (t := (Finset.univ : Finset (Fin 4)))]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [dP ν μ, dPX ν μ, dPX μ ν, dX ν μ]
  ring

/-- Pointwise Jacobi identity for `pointwisePoisson` on smooth functions over an open set. -/
theorem pointwisePoisson_jacobi {Ω : Set PhaseSpace} (hΩ : IsOpen Ω)
    {F G H : PhaseSpace → ℝ} (hF : ContDiffOn ℝ ⊤ F Ω) (hG : ContDiffOn ℝ ⊤ G Ω)
    (hH : ContDiffOn ℝ ⊤ H Ω) {w : PhaseSpace} (hw : w ∈ Ω) :
    pointwisePoisson F (pointwisePoisson G H) w +
      pointwisePoisson G (pointwisePoisson H F) w +
      pointwisePoisson H (pointwisePoisson F G) w = 0 := by
  rw [pointwisePoisson_nested_eq hΩ hG hH hw, pointwisePoisson_nested_eq hΩ hH hF hw,
    pointwisePoisson_nested_eq hΩ hF hG hw,
    jacobiSecondTerm_symm (hH.contDiffAt (hΩ.mem_nhds hw)),
    jacobiSecondTerm_symm (hF.contDiffAt (hΩ.mem_nhds hw)),
    jacobiSecondTerm_symm (hG.contDiffAt (hΩ.mem_nhds hw))]
  ring

private lemma smoothPhaseFun_differentiableAt {Ω : Set PhaseSpace} (hΩ : IsOpen Ω)
    (f : SmoothPhaseFun Ω) {w : PhaseSpace} (hw : w ∈ Ω) : DifferentiableAt ℝ f w :=
  (f.contDiffOn.differentiableOn (by simp) w hw).differentiableAt (hΩ.mem_nhds hw)

/-- Canonical Minkowski Poisson bracket on `SmoothPhaseFun Ω` for an open set `Ω`. -/
def canonicalPoissonBracket (Ω : Set PhaseSpace) (hΩ : IsOpen Ω) :
    SmoothPhaseFun Ω →ₗ[ℝ] SmoothPhaseFun Ω →ₗ[ℝ] SmoothPhaseFun Ω where
  toFun f :=
    { toFun := fun g ↦ SmoothPhaseFun.ofContDiffOn (pointwisePoisson f g)
        (contDiffOn_pointwisePoisson hΩ f.contDiffOn g.contDiffOn)
      map_add' := fun g₁ g₂ ↦ by
        ext w; rw [SmoothPhaseFun.add_apply]
        by_cases hw : w ∈ Ω
        · simp only [SmoothPhaseFun.ofContDiffOn_apply_of_mem _ hw]
          rw [show (⇑(g₁ + g₂) : PhaseSpace → ℝ) = fun y ↦ g₁ y + g₂ y from
            funext fun y ↦ SmoothPhaseFun.add_apply g₁ g₂ y]
          exact pointwisePoisson_add_right
            (smoothPhaseFun_differentiableAt hΩ g₁ hw) (smoothPhaseFun_differentiableAt hΩ g₂ hw)
        · simp [SmoothPhaseFun.ofContDiffOn_apply_of_notMem _ hw]
      map_smul' := fun r g ↦ by
        ext w; rw [RingHom.id_apply, SmoothPhaseFun.smul_apply]
        by_cases hw : w ∈ Ω
        · simp only [SmoothPhaseFun.ofContDiffOn_apply_of_mem _ hw]
          rw [show (⇑(r • g) : PhaseSpace → ℝ) = fun y ↦ r * g y from
            funext fun y ↦ SmoothPhaseFun.smul_apply r g y]
          exact pointwisePoisson_smul_right r (smoothPhaseFun_differentiableAt hΩ g hw)
        · simp [SmoothPhaseFun.ofContDiffOn_apply_of_notMem _ hw] }
  map_add' f₁ f₂ := by
    ext g w
    rw [LinearMap.add_apply, SmoothPhaseFun.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hw : w ∈ Ω
    · simp only [SmoothPhaseFun.ofContDiffOn_apply_of_mem _ hw]
      rw [show (⇑(f₁ + f₂) : PhaseSpace → ℝ) = fun y ↦ f₁ y + f₂ y from
        funext fun y ↦ SmoothPhaseFun.add_apply f₁ f₂ y]
      exact pointwisePoisson_add_left
        (smoothPhaseFun_differentiableAt hΩ f₁ hw) (smoothPhaseFun_differentiableAt hΩ f₂ hw)
    · simp [SmoothPhaseFun.ofContDiffOn_apply_of_notMem _ hw]
  map_smul' r f := by
    ext g w
    rw [LinearMap.smul_apply, RingHom.id_apply, SmoothPhaseFun.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hw : w ∈ Ω
    · simp only [SmoothPhaseFun.ofContDiffOn_apply_of_mem _ hw]
      rw [show (⇑(r • f) : PhaseSpace → ℝ) = fun y ↦ r * f y from
        funext fun y ↦ SmoothPhaseFun.smul_apply r f y]
      exact pointwisePoisson_smul_left r (smoothPhaseFun_differentiableAt hΩ f hw)
    · simp [SmoothPhaseFun.ofContDiffOn_apply_of_notMem _ hw]

/-- Definitional unfolding of `canonicalPoissonBracket`. -/
theorem canonicalPoissonBracket_def (Ω : Set PhaseSpace) (hΩ : IsOpen Ω)
    (f g : SmoothPhaseFun Ω) :
    canonicalPoissonBracket Ω hΩ f g =
      SmoothPhaseFun.ofContDiffOn (pointwisePoisson f g)
        (contDiffOn_pointwisePoisson hΩ f.contDiffOn g.contDiffOn) := rfl

/-- Pointwise evaluation of `canonicalPoissonBracket`. -/
@[simp]
theorem canonicalPoissonBracket_apply (Ω : Set PhaseSpace) (hΩ : IsOpen Ω)
    (f g : SmoothPhaseFun Ω) (w : PhaseSpace) :
    canonicalPoissonBracket Ω hΩ f g w = Set.indicator Ω (pointwisePoisson f g) w := rfl

/-- Pointwise evaluation of `canonicalPoissonBracket` inside `Ω`. -/
theorem canonicalPoissonBracket_apply_of_mem (Ω : Set PhaseSpace) (hΩ : IsOpen Ω)
    (f g : SmoothPhaseFun Ω) {w : PhaseSpace} (hw : w ∈ Ω) :
    canonicalPoissonBracket Ω hΩ f g w = pointwisePoisson f g w :=
  Set.indicator_of_mem hw _

/-- Pointwise evaluation of `canonicalPoissonBracket` outside `Ω`. -/
theorem canonicalPoissonBracket_apply_of_notMem (Ω : Set PhaseSpace) (hΩ : IsOpen Ω)
    (f g : SmoothPhaseFun Ω) {w : PhaseSpace} (hw : w ∉ Ω) :
    canonicalPoissonBracket Ω hΩ f g w = 0 :=
  Set.indicator_of_notMem hw _

/-- `canonicalPoissonBracket Ω hΩ` satisfies the algebraic Poisson bracket axioms. -/
theorem isPoissonBracket_canonicalPoissonBracket (Ω : Set PhaseSpace) (hΩ : IsOpen Ω) :
    (canonicalPoissonBracket Ω hΩ).IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun f ↦ ?_, fun f g h ↦ ?_, fun f g h ↦ ?_⟩
  · ext w; rw [SmoothPhaseFun.zero_apply]
    by_cases hw : w ∈ Ω
    · rw [canonicalPoissonBracket_apply_of_mem Ω hΩ _ _ hw, pointwisePoisson_self]
    · rw [canonicalPoissonBracket_apply_of_notMem Ω hΩ _ _ hw]
  · ext w; rw [SmoothPhaseFun.add_apply, SmoothPhaseFun.add_apply, SmoothPhaseFun.zero_apply]
    by_cases hw : w ∈ Ω
    · rw [canonicalPoissonBracket_apply_of_mem Ω hΩ _ _ hw,
        canonicalPoissonBracket_apply_of_mem Ω hΩ _ _ hw,
        canonicalPoissonBracket_apply_of_mem Ω hΩ _ _ hw]
      have h1 : pointwisePoisson f (canonicalPoissonBracket Ω hΩ g h) w =
          pointwisePoisson f (pointwisePoisson g h) w :=
        pointwisePoisson_congr_right f (indicator_eventuallyEq_nhds hΩ _ hw)
      have h2 : pointwisePoisson g (canonicalPoissonBracket Ω hΩ h f) w =
          pointwisePoisson g (pointwisePoisson h f) w :=
        pointwisePoisson_congr_right g (indicator_eventuallyEq_nhds hΩ _ hw)
      have h3 : pointwisePoisson h (canonicalPoissonBracket Ω hΩ f g) w =
          pointwisePoisson h (pointwisePoisson f g) w :=
        pointwisePoisson_congr_right h (indicator_eventuallyEq_nhds hΩ _ hw)
      rw [h1, h2, h3]
      exact pointwisePoisson_jacobi hΩ f.contDiffOn g.contDiffOn h.contDiffOn hw
    · simp [canonicalPoissonBracket_apply_of_notMem Ω hΩ _ _ hw]
  · ext w; rw [SmoothPhaseFun.add_apply, SmoothPhaseFun.mul_apply, SmoothPhaseFun.mul_apply]
    by_cases hw : w ∈ Ω
    · rw [canonicalPoissonBracket_apply_of_mem Ω hΩ _ _ hw,
        canonicalPoissonBracket_apply_of_mem Ω hΩ _ _ hw,
        canonicalPoissonBracket_apply_of_mem Ω hΩ _ _ hw]
      rw [show (⇑(g * h) : PhaseSpace → ℝ) = fun y ↦ g y * h y from
        funext fun y ↦ SmoothPhaseFun.mul_apply g h y]
      exact pointwisePoisson_mul_right
        (smoothPhaseFun_differentiableAt hΩ g hw) (smoothPhaseFun_differentiableAt hΩ h hw)
    · simp [canonicalPoissonBracket_apply_of_notMem Ω hΩ _ _ hw]

/-! ### Canonical Coordinates, Lorentz Generators, and Phase-Space Invariants -/

private def coordXCLM (μ : Fin 4) : PhaseSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) μ).comp
    (ContinuousLinearMap.fst ℝ Spacetime Spacetime)

private def coordPCLM (μ : Fin 4) : PhaseSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) μ).comp
    (ContinuousLinearMap.snd ℝ Spacetime Spacetime)

private lemma partialX_fst (ν μ : Fin 4) (w : PhaseSpace) :
    partialX ν (fun y : PhaseSpace ↦ y.1 μ) w = if μ = ν then 1 else 0 := by
  have h : HasFDerivAt (fun y : PhaseSpace ↦ y.1 μ) (coordXCLM μ) w :=
    (coordXCLM μ).hasFDerivAt
  rw [partialX_def, h.fderiv]; exact Pi.single_apply ν (1 : ℝ) μ

private lemma partialP_fst (ν μ : Fin 4) (w : PhaseSpace) :
    partialP ν (fun y : PhaseSpace ↦ y.1 μ) w = 0 := by
  have h : HasFDerivAt (fun y : PhaseSpace ↦ y.1 μ) (coordXCLM μ) w :=
    (coordXCLM μ).hasFDerivAt
  rw [partialP_def, h.fderiv]; rfl

private lemma partialX_snd (ν μ : Fin 4) (w : PhaseSpace) :
    partialX ν (fun y : PhaseSpace ↦ y.2 μ) w = 0 := by
  have h : HasFDerivAt (fun y : PhaseSpace ↦ y.2 μ) (coordPCLM μ) w :=
    (coordPCLM μ).hasFDerivAt
  rw [partialX_def, h.fderiv]; rfl

private lemma partialP_snd (ν μ : Fin 4) (w : PhaseSpace) :
    partialP ν (fun y : PhaseSpace ↦ y.2 μ) w = if μ = ν then 1 else 0 := by
  have h : HasFDerivAt (fun y : PhaseSpace ↦ y.2 μ) (coordPCLM μ) w :=
    (coordPCLM μ).hasFDerivAt
  rw [partialP_def, h.fderiv]; exact Pi.single_apply ν (1 : ℝ) μ

private lemma pointwisePoisson_fst_fst (μ ν : Fin 4) (w : PhaseSpace) :
    pointwisePoisson (fun y : PhaseSpace ↦ y.1 μ) (fun y : PhaseSpace ↦ y.1 ν) w = 0 := by
  simp [pointwisePoisson, partialP_fst]

private lemma pointwisePoisson_snd_snd (μ ν : Fin 4) (w : PhaseSpace) :
    pointwisePoisson (fun y : PhaseSpace ↦ y.2 μ) (fun y : PhaseSpace ↦ y.2 ν) w = 0 := by
  simp [pointwisePoisson, partialX_snd]

private lemma pointwisePoisson_fst_snd (μ ν : Fin 4) (w : PhaseSpace) :
    pointwisePoisson (fun y : PhaseSpace ↦ y.1 μ) (fun y : PhaseSpace ↦ y.2 ν) w =
      minkowskiMetric μ ν := by
  fin_cases μ <;> fin_cases ν <;>
    simp [pointwisePoisson, partialX_fst, partialP_fst, partialX_snd, partialP_snd]

/-- Canonical position coordinate `x_μ` in `SmoothPhaseFun Ω`. -/
def coordX (Ω : Set PhaseSpace) (μ : Fin 4) : SmoothPhaseFun Ω :=
  SmoothPhaseFun.ofContDiffOn (fun w : PhaseSpace ↦ w.1 μ)
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) μ).comp
      (ContinuousLinearMap.fst ℝ Spacetime Spacetime)).contDiff.contDiffOn

/-- Definitional unfolding of `coordX`. -/
theorem coordX_def (Ω : Set PhaseSpace) (μ : Fin 4) :
    coordX Ω μ = SmoothPhaseFun.ofContDiffOn (fun w : PhaseSpace ↦ w.1 μ)
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) μ).comp
        (ContinuousLinearMap.fst ℝ Spacetime Spacetime)).contDiff.contDiffOn := rfl

/-- Pointwise evaluation of `coordX`. -/
@[simp]
theorem coordX_apply (Ω : Set PhaseSpace) (μ : Fin 4) (w : PhaseSpace) :
    coordX Ω μ w = Set.indicator Ω (fun y : PhaseSpace ↦ y.1 μ) w := rfl

/-- Pointwise evaluation of `coordX` inside `Ω`. -/
theorem coordX_apply_of_mem {Ω : Set PhaseSpace} (μ : Fin 4) {w : PhaseSpace} (hw : w ∈ Ω) :
    coordX Ω μ w = w.1 μ := Set.indicator_of_mem hw (fun y : PhaseSpace ↦ y.1 μ)

/-- Canonical momentum coordinate `p_μ` in `SmoothPhaseFun Ω`. -/
def coordP (Ω : Set PhaseSpace) (μ : Fin 4) : SmoothPhaseFun Ω :=
  SmoothPhaseFun.ofContDiffOn (fun w : PhaseSpace ↦ w.2 μ)
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) μ).comp
      (ContinuousLinearMap.snd ℝ Spacetime Spacetime)).contDiff.contDiffOn

/-- Definitional unfolding of `coordP`. -/
theorem coordP_def (Ω : Set PhaseSpace) (μ : Fin 4) :
    coordP Ω μ = SmoothPhaseFun.ofContDiffOn (fun w : PhaseSpace ↦ w.2 μ)
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) μ).comp
        (ContinuousLinearMap.snd ℝ Spacetime Spacetime)).contDiff.contDiffOn := rfl

/-- Pointwise evaluation of `coordP`. -/
@[simp]
theorem coordP_apply (Ω : Set PhaseSpace) (μ : Fin 4) (w : PhaseSpace) :
    coordP Ω μ w = Set.indicator Ω (fun y : PhaseSpace ↦ y.2 μ) w := rfl

/-- Pointwise evaluation of `coordP` inside `Ω`. -/
theorem coordP_apply_of_mem {Ω : Set PhaseSpace} (μ : Fin 4) {w : PhaseSpace} (hw : w ∈ Ω) :
    coordP Ω μ w = w.2 μ := Set.indicator_of_mem hw (fun y : PhaseSpace ↦ y.2 μ)

/-- Classical Lorentz generator `M_{μν} = x_μ p_ν - x_ν p_μ` in `SmoothPhaseFun Ω`. -/
def lorentzPhaseGen (Ω : Set PhaseSpace) (μ ν : Fin 4) : SmoothPhaseFun Ω :=
  coordX Ω μ * coordP Ω ν - coordX Ω ν * coordP Ω μ

/-- Definitional unfolding of `lorentzPhaseGen`. -/
theorem lorentzPhaseGen_def (Ω : Set PhaseSpace) (μ ν : Fin 4) :
    lorentzPhaseGen Ω μ ν = coordX Ω μ * coordP Ω ν - coordX Ω ν * coordP Ω μ := rfl

/-- Pointwise evaluation of `lorentzPhaseGen` inside `Ω`. -/
theorem lorentzPhaseGen_apply_of_mem {Ω : Set PhaseSpace} (μ ν : Fin 4) {w : PhaseSpace}
    (hw : w ∈ Ω) : lorentzPhaseGen Ω μ ν w = lorentzTensor w.1 w.2 μ ν := by
  rw [lorentzPhaseGen_def, SmoothPhaseFun.sub_apply, SmoothPhaseFun.mul_apply,
    SmoothPhaseFun.mul_apply, coordX_apply_of_mem μ hw, coordP_apply_of_mem ν hw,
    coordX_apply_of_mem ν hw, coordP_apply_of_mem μ hw, lorentzTensor_def]

/-- Phase-space invariant `u = β² p²` in `SmoothPhaseFun Ω`. -/
def phaseUFun (Ω : Set PhaseSpace) (β : ℝ) : SmoothPhaseFun Ω :=
  SmoothPhaseFun.ofContDiffOn (phaseU β) (contDiff_phaseU β).contDiffOn

/-- Definitional unfolding of `phaseUFun`. -/
theorem phaseUFun_def (Ω : Set PhaseSpace) (β : ℝ) :
    phaseUFun Ω β = SmoothPhaseFun.ofContDiffOn (phaseU β) (contDiff_phaseU β).contDiffOn := rfl

/-- Pointwise evaluation of `phaseUFun` inside `Ω`. -/
theorem phaseUFun_apply_of_mem {Ω : Set PhaseSpace} (β : ℝ) {w : PhaseSpace} (hw : w ∈ Ω) :
    phaseUFun Ω β w = phaseU β w := Set.indicator_of_mem hw (phaseU β)

/-- Phase-space invariant `v = α² x²` in `SmoothPhaseFun Ω`. -/
def phaseVFun (Ω : Set PhaseSpace) (α : ℝ) : SmoothPhaseFun Ω :=
  SmoothPhaseFun.ofContDiffOn (phaseV α) (contDiff_phaseV α).contDiffOn

/-- Definitional unfolding of `phaseVFun`. -/
theorem phaseVFun_def (Ω : Set PhaseSpace) (α : ℝ) :
    phaseVFun Ω α = SmoothPhaseFun.ofContDiffOn (phaseV α) (contDiff_phaseV α).contDiffOn := rfl

/-- Pointwise evaluation of `phaseVFun` inside `Ω`. -/
theorem phaseVFun_apply_of_mem {Ω : Set PhaseSpace} (α : ℝ) {w : PhaseSpace} (hw : w ∈ Ω) :
    phaseVFun Ω α w = phaseV α w := Set.indicator_of_mem hw (phaseV α)

/-- Phase-space invariant `z = α β (x · p)` in `SmoothPhaseFun Ω`. -/
def phaseZFun (Ω : Set PhaseSpace) (α β : ℝ) : SmoothPhaseFun Ω :=
  SmoothPhaseFun.ofContDiffOn (phaseZ α β) (contDiff_phaseZ α β).contDiffOn

/-- Definitional unfolding of `phaseZFun`. -/
theorem phaseZFun_def (Ω : Set PhaseSpace) (α β : ℝ) :
    phaseZFun Ω α β =
      SmoothPhaseFun.ofContDiffOn (phaseZ α β) (contDiff_phaseZ α β).contDiffOn := rfl

/-- Pointwise evaluation of `phaseZFun` inside `Ω`. -/
theorem phaseZFun_apply_of_mem {Ω : Set PhaseSpace} (α β : ℝ) {w : PhaseSpace} (hw : w ∈ Ω) :
    phaseZFun Ω α β w = phaseZ α β w := Set.indicator_of_mem hw (phaseZ α β)

/-- Canonical Poisson bracket `{x_μ, x_ν} = 0` on `SmoothPhaseFun Ω`. -/
theorem canonicalPoissonBracket_coordX_coordX (Ω : Set PhaseSpace) (hΩ : IsOpen Ω)
    (μ ν : Fin 4) : canonicalPoissonBracket Ω hΩ (coordX Ω μ) (coordX Ω ν) = 0 := by
  ext w; rw [SmoothPhaseFun.zero_apply]
  by_cases hw : w ∈ Ω
  · rw [canonicalPoissonBracket_apply_of_mem Ω hΩ _ _ hw]
    have h1 := pointwisePoisson_congr_left (coordX Ω ν)
      (indicator_eventuallyEq_nhds hΩ (fun y : PhaseSpace ↦ y.1 μ) hw)
    have h2 := pointwisePoisson_congr_right (fun y : PhaseSpace ↦ y.1 μ)
      (indicator_eventuallyEq_nhds hΩ (fun y : PhaseSpace ↦ y.1 ν) hw)
    exact (h1.trans h2).trans (pointwisePoisson_fst_fst μ ν w)
  · rw [canonicalPoissonBracket_apply_of_notMem Ω hΩ _ _ hw]

/-- Canonical Poisson bracket `{p_μ, p_ν} = 0` on `SmoothPhaseFun Ω`. -/
theorem canonicalPoissonBracket_coordP_coordP (Ω : Set PhaseSpace) (hΩ : IsOpen Ω)
    (μ ν : Fin 4) : canonicalPoissonBracket Ω hΩ (coordP Ω μ) (coordP Ω ν) = 0 := by
  ext w; rw [SmoothPhaseFun.zero_apply]
  by_cases hw : w ∈ Ω
  · rw [canonicalPoissonBracket_apply_of_mem Ω hΩ _ _ hw]
    have h1 := pointwisePoisson_congr_left (coordP Ω ν)
      (indicator_eventuallyEq_nhds hΩ (fun y : PhaseSpace ↦ y.2 μ) hw)
    have h2 := pointwisePoisson_congr_right (fun y : PhaseSpace ↦ y.2 μ)
      (indicator_eventuallyEq_nhds hΩ (fun y : PhaseSpace ↦ y.2 ν) hw)
    exact (h1.trans h2).trans (pointwisePoisson_snd_snd μ ν w)
  · rw [canonicalPoissonBracket_apply_of_notMem Ω hΩ _ _ hw]

/-- Canonical Poisson bracket `{x_μ, p_ν} = η_{μν}` on `SmoothPhaseFun Ω`. -/
theorem canonicalPoissonBracket_coordX_coordP (Ω : Set PhaseSpace) (hΩ : IsOpen Ω)
    (μ ν : Fin 4) :
    canonicalPoissonBracket Ω hΩ (coordX Ω μ) (coordP Ω ν) =
      algebraMap ℝ (SmoothPhaseFun Ω) (minkowskiMetric μ ν) := by
  ext w; rw [SmoothPhaseFun.algebraMap_apply]
  by_cases hw : w ∈ Ω
  · rw [canonicalPoissonBracket_apply_of_mem Ω hΩ _ _ hw, Set.indicator_of_mem hw]
    have h1 := pointwisePoisson_congr_left (coordP Ω ν)
      (indicator_eventuallyEq_nhds hΩ (fun y : PhaseSpace ↦ y.1 μ) hw)
    have h2 := pointwisePoisson_congr_right (fun y : PhaseSpace ↦ y.1 μ)
      (indicator_eventuallyEq_nhds hΩ (fun y : PhaseSpace ↦ y.2 ν) hw)
    exact (h1.trans h2).trans (pointwisePoisson_fst_snd μ ν w)
  · rw [canonicalPoissonBracket_apply_of_notMem Ω hΩ _ _ hw, Set.indicator_of_notMem hw]

private lemma canonicalPoissonBracket_coordP_coordX (Ω : Set PhaseSpace) (hΩ : IsOpen Ω)
    (μ ν : Fin 4) :
    canonicalPoissonBracket Ω hΩ (coordP Ω μ) (coordX Ω ν) =
      -algebraMap ℝ (SmoothPhaseFun Ω) (minkowskiMetric μ ν) := by
  rw [(isPoissonBracket_canonicalPoissonBracket Ω hΩ).skew,
    canonicalPoissonBracket_coordX_coordP, minkowskiMetric_symm]

private lemma smul_algebraMap_mul_eq {Ω : Set PhaseSpace} (r : ℝ) (f : SmoothPhaseFun Ω) :
    algebraMap ℝ (SmoothPhaseFun Ω) r * f = r • f := by
  ext w; rw [SmoothPhaseFun.mul_apply, SmoothPhaseFun.algebraMap_apply, SmoothPhaseFun.smul_apply]
  by_cases hw : w ∈ Ω <;> simp [hw]

private lemma mul_smul_algebraMap_eq {Ω : Set PhaseSpace} (f : SmoothPhaseFun Ω) (r : ℝ) :
    f * algebraMap ℝ (SmoothPhaseFun Ω) r = r • f := by
  rw [mul_comm, smul_algebraMap_mul_eq]

/-- Action `{M_{μν}, x_ρ} = η_{μρ} x_ν - η_{νρ} x_μ` of Lorentz generators on positions. -/
theorem canonicalPoissonBracket_lorentzPhaseGen_coordX (Ω : Set PhaseSpace) (hΩ : IsOpen Ω)
    (μ ν ρ : Fin 4) :
    canonicalPoissonBracket Ω hΩ (lorentzPhaseGen Ω μ ν) (coordX Ω ρ) =
      minkowskiMetric μ ρ • coordX Ω ν - minkowskiMetric ν ρ • coordX Ω μ := by
  have hB := isPoissonBracket_canonicalPoissonBracket Ω hΩ
  rw [lorentzPhaseGen_def, map_sub, LinearMap.sub_apply, hB.leibniz_left, hB.leibniz_left,
    canonicalPoissonBracket_coordX_coordX, canonicalPoissonBracket_coordX_coordX,
    canonicalPoissonBracket_coordP_coordX, canonicalPoissonBracket_coordP_coordX]
  simp only [zero_mul, add_zero, mul_neg, mul_smul_algebraMap_eq]
  module

/-- Action `{M_{μν}, p_ρ} = η_{μρ} p_ν - η_{νρ} p_μ` of Lorentz generators on momenta. -/
theorem canonicalPoissonBracket_lorentzPhaseGen_coordP (Ω : Set PhaseSpace) (hΩ : IsOpen Ω)
    (μ ν ρ : Fin 4) :
    canonicalPoissonBracket Ω hΩ (lorentzPhaseGen Ω μ ν) (coordP Ω ρ) =
      minkowskiMetric μ ρ • coordP Ω ν - minkowskiMetric ν ρ • coordP Ω μ := by
  have hB := isPoissonBracket_canonicalPoissonBracket Ω hΩ
  rw [lorentzPhaseGen_def, map_sub, LinearMap.sub_apply, hB.leibniz_left, hB.leibniz_left,
    canonicalPoissonBracket_coordP_coordP, canonicalPoissonBracket_coordP_coordP,
    canonicalPoissonBracket_coordX_coordP, canonicalPoissonBracket_coordX_coordP]
  simp only [mul_zero, zero_add, smul_algebraMap_mul_eq]

/-- Lorentz algebra `{M_{μν}, M_{ρσ}}` in `SmoothPhaseFun Ω`. -/
theorem canonicalPoissonBracket_lorentzPhaseGen (Ω : Set PhaseSpace) (hΩ : IsOpen Ω)
    (μ ν ρ σ : Fin 4) :
    canonicalPoissonBracket Ω hΩ (lorentzPhaseGen Ω μ ν) (lorentzPhaseGen Ω ρ σ) =
      minkowskiMetric μ ρ • lorentzPhaseGen Ω ν σ -
        minkowskiMetric μ σ • lorentzPhaseGen Ω ν ρ -
        minkowskiMetric ν ρ • lorentzPhaseGen Ω μ σ +
        minkowskiMetric ν σ • lorentzPhaseGen Ω μ ρ := by
  have hB := isPoissonBracket_canonicalPoissonBracket Ω hΩ
  rw [lorentzPhaseGen_def Ω ρ σ, map_sub, hB.leibniz_right, hB.leibniz_right,
    canonicalPoissonBracket_lorentzPhaseGen_coordX,
    canonicalPoissonBracket_lorentzPhaseGen_coordP,
    canonicalPoissonBracket_lorentzPhaseGen_coordX,
    canonicalPoissonBracket_lorentzPhaseGen_coordP,
    lorentzPhaseGen_def Ω ν σ, lorentzPhaseGen_def Ω ν ρ,
    lorentzPhaseGen_def Ω μ σ, lorentzPhaseGen_def Ω μ ρ]
  simp only [smul_sub, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]
  module

/-! ### Invariant Chain Rule for `F(u, v, z)` -/

/-- Partial derivative `∂F / ∂u` of a function `F : ℝ × ℝ × ℝ → ℝ` at `q = (u, v, z)`. -/
def du (F : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ F q (1, 0, 0)

/-- Definitional unfolding of `du`. -/
theorem du_def (F : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : du F q = fderiv ℝ F q (1, 0, 0) := rfl

/-- Partial derivative `∂F / ∂v` of a function `F : ℝ × ℝ × ℝ → ℝ` at `q = (u, v, z)`. -/
def dv (F : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ F q (0, 1, 0)

/-- Definitional unfolding of `dv`. -/
theorem dv_def (F : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : dv F q = fderiv ℝ F q (0, 1, 0) := rfl

/-- Partial derivative `∂F / ∂z` of a function `F : ℝ × ℝ × ℝ → ℝ` at `q = (u, v, z)`. -/
def dz (F : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ F q (0, 0, 1)

/-- Definitional unfolding of `dz`. -/
theorem dz_def (F : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : dz F q = fderiv ℝ F q (0, 0, 1) := rfl

private lemma fderiv_prod3_apply (F : ℝ × ℝ × ℝ → ℝ) (q ξ : ℝ × ℝ × ℝ) :
    fderiv ℝ F q ξ = ξ.1 * du F q + ξ.2.1 * dv F q + ξ.2.2 * dz F q := by
  have hξ : ξ = ξ.1 • (1, 0, 0) + ξ.2.1 • (0, 1, 0) + ξ.2.2 • (0, 0, 1) := by ext <;> simp
  conv_lhs => rw [hξ]
  simp only [map_add, map_smul, smul_eq_mul, du_def, dv_def, dz_def]

/-- Phase-space invariant map `w ↦ (u(w), v(w), z(w))`. -/
def phaseInvMap (α β : ℝ) (w : PhaseSpace) : ℝ × ℝ × ℝ :=
  (phaseU β w, phaseV α w, phaseZ α β w)

/-- Definitional unfolding of `phaseInvMap`. -/
theorem phaseInvMap_def (α β : ℝ) (w : PhaseSpace) :
    phaseInvMap α β w = (phaseU β w, phaseV α w, phaseZ α β w) := rfl

private lemma hasFDerivAt_phaseInvMap (α β : ℝ) (w : PhaseSpace) :
    HasFDerivAt (phaseInvMap α β)
      (((2 * β ^ 2) • minkowskiPairCLM 0 w.2).prod
        (((2 * α ^ 2) • minkowskiPairCLM w.1 0).prod
          ((α * β) • minkowskiPairCLM w.2 w.1)))
      w :=
  (hasFDerivAt_phaseU β w.1 w.2).prodMk
    ((hasFDerivAt_phaseV α w.1 w.2).prodMk (hasFDerivAt_phaseZ α β w.1 w.2))

private lemma minkowskiDot_single_right (x : Spacetime) (μ : Fin 4) :
    minkowskiDot x (Pi.single μ (1 : ℝ)) = minkowskiSign μ * x μ := by
  rw [minkowskiDot_def]
  fin_cases μ <;> simp [Fin.sum_univ_four]

/-- Partial derivative `∂/∂x_μ (F ∘ phaseInvMap α β)` via the chain rule. -/
theorem partialX_comp_phaseInvMap (α β : ℝ) {F : ℝ × ℝ × ℝ → ℝ} {w : PhaseSpace}
    (hF : DifferentiableAt ℝ F (phaseInvMap α β w)) (μ : Fin 4) :
    partialX μ (fun y ↦ F (phaseInvMap α β y)) w =
      2 * α ^ 2 * minkowskiSign μ * w.1 μ * dv F (phaseInvMap α β w) +
        α * β * minkowskiSign μ * w.2 μ * dz F (phaseInvMap α β w) := by
  have hc : HasFDerivAt (fun y ↦ F (phaseInvMap α β y)) _ w :=
    hF.hasFDerivAt.comp w (hasFDerivAt_phaseInvMap α β w)
  rw [partialX_def, hc.fderiv, ContinuousLinearMap.comp_apply, fderiv_prod3_apply]
  simp only [ContinuousLinearMap.prod_apply, smul_apply, minkowskiPairCLM_apply,
    minkowskiDot_zero_right, smul_eq_mul, add_zero, minkowskiDot_single_right, Pi.zero_apply]
  ring

/-- Partial derivative `∂/∂p_μ (F ∘ phaseInvMap α β)` via the chain rule. -/
theorem partialP_comp_phaseInvMap (α β : ℝ) {F : ℝ × ℝ × ℝ → ℝ} {w : PhaseSpace}
    (hF : DifferentiableAt ℝ F (phaseInvMap α β w)) (μ : Fin 4) :
    partialP μ (fun y ↦ F (phaseInvMap α β y)) w =
      2 * β ^ 2 * minkowskiSign μ * w.2 μ * du F (phaseInvMap α β w) +
        α * β * minkowskiSign μ * w.1 μ * dz F (phaseInvMap α β w) := by
  have hc : HasFDerivAt (fun y ↦ F (phaseInvMap α β y)) _ w :=
    hF.hasFDerivAt.comp w (hasFDerivAt_phaseInvMap α β w)
  rw [partialP_def, hc.fderiv, ContinuousLinearMap.comp_apply, fderiv_prod3_apply]
  simp only [ContinuousLinearMap.prod_apply, smul_apply, minkowskiPairCLM_apply,
    minkowskiDot_zero_right, smul_eq_mul, zero_add, minkowskiDot_single_right, Pi.zero_apply]
  ring

/-- Pointwise Poisson bracket expression `{F, G}` in terms of `(u, v, z)` partial derivatives at
`q = (u, v, z)`. -/
def invPoissonExpr (α β : ℝ) (F G : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  α * β *
    (4 * q.2.2 * (dv F q * du G q - du F q * dv G q) +
      2 * q.1 * (dz F q * du G q - du F q * dz G q) +
      2 * q.2.1 * (dv F q * dz G q - dz F q * dv G q))

/-- Definitional unfolding of `invPoissonExpr`. -/
theorem invPoissonExpr_def (α β : ℝ) (F G : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    invPoissonExpr α β F G q =
      α * β *
        (4 * q.2.2 * (dv F q * du G q - du F q * dv G q) +
          2 * q.1 * (dz F q * du G q - du F q * dz G q) +
          2 * q.2.1 * (dv F q * dz G q - dz F q * dv G q)) := rfl

/-- Skew-symmetry of `invPoissonExpr`. -/
theorem invPoissonExpr_skew (α β : ℝ) (F G : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    invPoissonExpr α β F G q = -invPoissonExpr α β G F q := by
  simp only [invPoissonExpr]; ring

/-- Invariant chain rule `{F(u, v, z), G(u, v, z)} = invPoissonExpr α β F G (u, v, z)`. -/
theorem pointwisePoisson_comp_phaseInvMap (α β : ℝ) {F G : ℝ × ℝ × ℝ → ℝ} {w : PhaseSpace}
    (hF : DifferentiableAt ℝ F (phaseInvMap α β w))
    (hG : DifferentiableAt ℝ G (phaseInvMap α β w)) :
    pointwisePoisson (fun y ↦ F (phaseInvMap α β y)) (fun y ↦ G (phaseInvMap α β y)) w =
      invPoissonExpr α β F G (phaseInvMap α β w) := by
  simp only [pointwisePoisson, partialX_comp_phaseInvMap α β hF,
    partialP_comp_phaseInvMap α β hG, partialP_comp_phaseInvMap α β hF,
    partialX_comp_phaseInvMap α β hG]
  have hterm : ∀ μ : Fin 4,
      minkowskiSign μ *
        ((2 * α ^ 2 * minkowskiSign μ * w.1 μ * dv F (phaseInvMap α β w) +
            α * β * minkowskiSign μ * w.2 μ * dz F (phaseInvMap α β w)) *
          (2 * β ^ 2 * minkowskiSign μ * w.2 μ * du G (phaseInvMap α β w) +
            α * β * minkowskiSign μ * w.1 μ * dz G (phaseInvMap α β w)) -
          (2 * β ^ 2 * minkowskiSign μ * w.2 μ * du F (phaseInvMap α β w) +
            α * β * minkowskiSign μ * w.1 μ * dz F (phaseInvMap α β w)) *
          (2 * α ^ 2 * minkowskiSign μ * w.1 μ * dv G (phaseInvMap α β w) +
            α * β * minkowskiSign μ * w.2 μ * dz G (phaseInvMap α β w))) =
      4 * α ^ 2 * β ^ 2 *
          (dv F (phaseInvMap α β w) * du G (phaseInvMap α β w) -
            du F (phaseInvMap α β w) * dv G (phaseInvMap α β w)) *
          (minkowskiSign μ * w.1 μ * w.2 μ) +
        2 * α * β ^ 3 *
          (dz F (phaseInvMap α β w) * du G (phaseInvMap α β w) -
            du F (phaseInvMap α β w) * dz G (phaseInvMap α β w)) *
          (minkowskiSign μ * w.2 μ * w.2 μ) +
        2 * α ^ 3 * β *
          (dv F (phaseInvMap α β w) * dz G (phaseInvMap α β w) -
            dz F (phaseInvMap α β w) * dv G (phaseInvMap α β w)) *
          (minkowskiSign μ * w.1 μ * w.1 μ) := by
    intro μ
    have hs3 : minkowskiSign μ ^ 3 = minkowskiSign μ := by
      rw [pow_succ, sq, minkowskiSign_mul_self, one_mul]
    ring_nf
    rw [hs3]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hu : (∑ μ : Fin 4, minkowskiSign μ * w.2 μ * w.2 μ) = minkowskiNormSq w.2 := rfl
  have hv : (∑ μ : Fin 4, minkowskiSign μ * w.1 μ * w.1 μ) = minkowskiNormSq w.1 := rfl
  have hz : (∑ μ : Fin 4, minkowskiSign μ * w.1 μ * w.2 μ) = minkowskiDot w.1 w.2 := rfl
  rw [hu, hv, hz, invPoissonExpr_def, phaseInvMap_def, phaseU_def, phaseV_def, phaseZ_def]
  ring

/-- Mixed Poisson bracket `{F(u, v, z), x_μ} = -(2 β² ∂F/∂u p_μ + α β ∂F/∂z x_μ)`. -/
theorem pointwisePoisson_comp_phaseInvMap_coordX (α β : ℝ) {F : ℝ × ℝ × ℝ → ℝ}
    {w : PhaseSpace} (hF : DifferentiableAt ℝ F (phaseInvMap α β w)) (μ : Fin 4) :
    pointwisePoisson (fun y ↦ F (phaseInvMap α β y)) (fun y : PhaseSpace ↦ y.1 μ) w =
      -(2 * β ^ 2 * du F (phaseInvMap α β w) * w.2 μ +
        α * β * dz F (phaseInvMap α β w) * w.1 μ) := by
  simp only [pointwisePoisson, partialP_fst, mul_zero, zero_sub, partialX_fst,
    partialP_comp_phaseInvMap α β hF]
  fin_cases μ <;> simp <;> ring

/-- Mixed Poisson bracket `{F(u, v, z), p_μ} = 2 α² ∂F/∂v x_μ + α β ∂F/∂z p_μ`. -/
theorem pointwisePoisson_comp_phaseInvMap_coordP (α β : ℝ) {F : ℝ × ℝ × ℝ → ℝ}
    {w : PhaseSpace} (hF : DifferentiableAt ℝ F (phaseInvMap α β w)) (μ : Fin 4) :
    pointwisePoisson (fun y ↦ F (phaseInvMap α β y)) (fun y : PhaseSpace ↦ y.2 μ) w =
      2 * α ^ 2 * dv F (phaseInvMap α β w) * w.1 μ +
        α * β * dz F (phaseInvMap α β w) * w.2 μ := by
  simp only [pointwisePoisson, partialX_snd, mul_zero, sub_zero, partialP_snd,
    partialX_comp_phaseInvMap α β hF]
  fin_cases μ <;> simp <;> ring

private lemma pointwisePoisson_lorentzTensor_comp_phaseInvMap (α β : ℝ) {F : ℝ × ℝ × ℝ → ℝ}
    {w : PhaseSpace} (hF : DifferentiableAt ℝ F (phaseInvMap α β w)) (μ ν : Fin 4) :
    pointwisePoisson (fun y : PhaseSpace ↦ lorentzTensor y.1 y.2 μ ν)
      (fun y ↦ F (phaseInvMap α β y)) w = 0 := by
  have hx : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun y : PhaseSpace ↦ y.1 ρ) w :=
    fun ρ ↦ (coordXCLM ρ).differentiableAt
  have hp : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun y : PhaseSpace ↦ y.2 ρ) w :=
    fun ρ ↦ (coordPCLM ρ).differentiableAt
  have hF' : DifferentiableAt ℝ (fun y ↦ F (phaseInvMap α β y)) w :=
    hF.comp w (hasFDerivAt_phaseInvMap α β w).differentiableAt
  have hsub : (fun y : PhaseSpace ↦ lorentzTensor y.1 y.2 μ ν) =
      fun y : PhaseSpace ↦ y.1 μ * y.2 ν + (-(y.1 ν * y.2 μ)) := by
    ext y; simp [lorentzTensor_def, sub_eq_add_neg]
  have hneg_diff : DifferentiableAt ℝ (fun y : PhaseSpace ↦ -(y.1 ν * y.2 μ)) w :=
    ((hx ν).fun_mul (hp μ)).neg
  rw [hsub, pointwisePoisson_skew, pointwisePoisson_add_right ((hx μ).fun_mul (hp ν)) hneg_diff]
  have hneg : pointwisePoisson (fun y ↦ F (phaseInvMap α β y))
      (fun y : PhaseSpace ↦ -(y.1 ν * y.2 μ)) w =
      -pointwisePoisson (fun y ↦ F (phaseInvMap α β y))
        (fun y : PhaseSpace ↦ y.1 ν * y.2 μ) w := by
    simpa using pointwisePoisson_smul_right (-1 : ℝ) ((hx ν).fun_mul (hp μ))
  rw [hneg, pointwisePoisson_mul_right (hx μ) (hp ν),
    pointwisePoisson_mul_right (hx ν) (hp μ)]
  simp_rw [pointwisePoisson_comp_phaseInvMap_coordX α β hF,
    pointwisePoisson_comp_phaseInvMap_coordP α β hF]
  ring

/-- Lorentz invariance `{M_{μν}, u} = 0` of `phaseUFun`. -/
theorem canonicalPoissonBracket_lorentzPhaseGen_phaseUFun (Ω : Set PhaseSpace) (hΩ : IsOpen Ω)
    (μ ν : Fin 4) (β : ℝ) :
    canonicalPoissonBracket Ω hΩ (lorentzPhaseGen Ω μ ν) (phaseUFun Ω β) = 0 := by
  ext w; rw [SmoothPhaseFun.zero_apply]
  by_cases hw : w ∈ Ω
  · rw [canonicalPoissonBracket_apply_of_mem Ω hΩ _ _ hw]
    have hM : lorentzPhaseGen Ω μ ν =ᶠ[𝓝 w] fun y : PhaseSpace ↦ lorentzTensor y.1 y.2 μ ν :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) fun y hy ↦ lorentzPhaseGen_apply_of_mem μ ν hy
    have hU : phaseUFun Ω β =ᶠ[𝓝 w] fun y ↦ (Prod.fst (phaseInvMap 1 β y)) :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) fun y hy ↦ phaseUFun_apply_of_mem β hy
    rw [pointwisePoisson_congr_left _ hM, pointwisePoisson_congr_right _ hU]
    exact pointwisePoisson_lorentzTensor_comp_phaseInvMap 1 β differentiableAt_fst μ ν
  · rw [canonicalPoissonBracket_apply_of_notMem Ω hΩ _ _ hw]

/-- Lorentz invariance `{M_{μν}, v} = 0` of `phaseVFun`. -/
theorem canonicalPoissonBracket_lorentzPhaseGen_phaseVFun (Ω : Set PhaseSpace) (hΩ : IsOpen Ω)
    (μ ν : Fin 4) (α : ℝ) :
    canonicalPoissonBracket Ω hΩ (lorentzPhaseGen Ω μ ν) (phaseVFun Ω α) = 0 := by
  ext w; rw [SmoothPhaseFun.zero_apply]
  by_cases hw : w ∈ Ω
  · rw [canonicalPoissonBracket_apply_of_mem Ω hΩ _ _ hw]
    have hM : lorentzPhaseGen Ω μ ν =ᶠ[𝓝 w] fun y : PhaseSpace ↦ lorentzTensor y.1 y.2 μ ν :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) fun y hy ↦ lorentzPhaseGen_apply_of_mem μ ν hy
    have hV : phaseVFun Ω α =ᶠ[𝓝 w] fun y ↦ (Prod.fst ∘ Prod.snd) (phaseInvMap α 1 y) :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) fun y hy ↦ phaseVFun_apply_of_mem α hy
    rw [pointwisePoisson_congr_left _ hM, pointwisePoisson_congr_right _ hV]
    exact pointwisePoisson_lorentzTensor_comp_phaseInvMap α 1
      (differentiableAt_fst.comp _ differentiableAt_snd) μ ν
  · rw [canonicalPoissonBracket_apply_of_notMem Ω hΩ _ _ hw]

/-- Lorentz invariance `{M_{μν}, z} = 0` of `phaseZFun`. -/
theorem canonicalPoissonBracket_lorentzPhaseGen_phaseZFun (Ω : Set PhaseSpace) (hΩ : IsOpen Ω)
    (μ ν : Fin 4) (α β : ℝ) :
    canonicalPoissonBracket Ω hΩ (lorentzPhaseGen Ω μ ν) (phaseZFun Ω α β) = 0 := by
  ext w; rw [SmoothPhaseFun.zero_apply]
  by_cases hw : w ∈ Ω
  · rw [canonicalPoissonBracket_apply_of_mem Ω hΩ _ _ hw]
    have hM : lorentzPhaseGen Ω μ ν =ᶠ[𝓝 w] fun y : PhaseSpace ↦ lorentzTensor y.1 y.2 μ ν :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) fun y hy ↦ lorentzPhaseGen_apply_of_mem μ ν hy
    have hZ : phaseZFun Ω α β =ᶠ[𝓝 w] fun y ↦ (Prod.snd ∘ Prod.snd) (phaseInvMap α β y) :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) fun y hy ↦ phaseZFun_apply_of_mem α β hy
    rw [pointwisePoisson_congr_left _ hM, pointwisePoisson_congr_right _ hZ]
    exact pointwisePoisson_lorentzTensor_comp_phaseInvMap α β
      (differentiableAt_snd.comp _ differentiableAt_snd) μ ν
  · rw [canonicalPoissonBracket_apply_of_notMem Ω hΩ _ _ hw]

/-! ### Generalized TSR Poisson Algebra, Phase-Space Ansatz, and Master PDE Definitions -/

/-- Generalized TSR Poisson algebra relations on a commutative `ℝ`-algebra `P` with bracket `B`. -/
def IsTSRPoissonAlgebra {P : Type*} [CommRing P] [Algebra ℝ P] (B : P →ₗ[ℝ] P →ₗ[ℝ] P)
    (α β : ℝ) (xHat pHat : Fin 4 → P) (M : Fin 4 → Fin 4 → P) (φ₁ φ₂ : P) : Prop :=
  (∀ μ ν ρ σ, B (M μ ν) (M ρ σ) =
    minkowskiMetric μ ρ • M ν σ - minkowskiMetric μ σ • M ν ρ -
      minkowskiMetric ν ρ • M μ σ + minkowskiMetric ν σ • M μ ρ) ∧
  (∀ μ ν ρ, B (M μ ν) (xHat ρ) = minkowskiMetric μ ρ • xHat ν - minkowskiMetric ν ρ • xHat μ) ∧
  (∀ μ ν ρ, B (M μ ν) (pHat ρ) = minkowskiMetric μ ρ • pHat ν - minkowskiMetric ν ρ • pHat μ) ∧
  (∀ μ ν, B (xHat μ) (xHat ν) = (β ^ 2) • M μ ν) ∧
  (∀ μ ν, B (pHat μ) (pHat ν) = (α ^ 2) • M μ ν) ∧
  (∀ μ ν, B (xHat μ) (pHat ν) =
    minkowskiMetric μ ν • φ₁ +
      ((α • xHat μ + β • pHat μ) * (α • xHat ν + β • pHat ν)) * φ₂ -
      (α * β) • M μ ν)

/-- Definitional unfolding of `IsTSRPoissonAlgebra`. -/
theorem isTSRPoissonAlgebra_def {P : Type*} [CommRing P] [Algebra ℝ P] (B : P →ₗ[ℝ] P →ₗ[ℝ] P)
    (α β : ℝ) (xHat pHat : Fin 4 → P) (M : Fin 4 → Fin 4 → P) (φ₁ φ₂ : P) :
    IsTSRPoissonAlgebra B α β xHat pHat M φ₁ φ₂ ↔
      (∀ μ ν ρ σ, B (M μ ν) (M ρ σ) =
        minkowskiMetric μ ρ • M ν σ - minkowskiMetric μ σ • M ν ρ -
          minkowskiMetric ν ρ • M μ σ + minkowskiMetric ν σ • M μ ρ) ∧
      (∀ μ ν ρ, B (M μ ν) (xHat ρ) =
        minkowskiMetric μ ρ • xHat ν - minkowskiMetric ν ρ • xHat μ) ∧
      (∀ μ ν ρ, B (M μ ν) (pHat ρ) =
        minkowskiMetric μ ρ • pHat ν - minkowskiMetric ν ρ • pHat μ) ∧
      (∀ μ ν, B (xHat μ) (xHat ν) = (β ^ 2) • M μ ν) ∧
      (∀ μ ν, B (pHat μ) (pHat ν) = (α ^ 2) • M μ ν) ∧
      (∀ μ ν, B (xHat μ) (pHat ν) =
        minkowskiMetric μ ν • φ₁ +
          ((α • xHat μ + β • pHat μ) * (α • xHat ν + β • pHat ν)) * φ₂ -
          (α * β) • M μ ν) :=
  Iff.rfl

/-- Canonical phase-space ansatz `x̂_μ = x_μ f(u, v, z) + (β / α) p_μ g(u, v, z)`. -/
def ansatzX (α β : ℝ) (f g : ℝ × ℝ × ℝ → ℝ) (μ : Fin 4) (w : PhaseSpace) : ℝ :=
  w.1 μ * f (phaseInvMap α β w) + (β / α) * w.2 μ * g (phaseInvMap α β w)

/-- Definitional unfolding of `ansatzX`. -/
theorem ansatzX_def (α β : ℝ) (f g : ℝ × ℝ × ℝ → ℝ) (μ : Fin 4) (w : PhaseSpace) :
    ansatzX α β f g μ w =
      w.1 μ * f (phaseInvMap α β w) + (β / α) * w.2 μ * g (phaseInvMap α β w) :=
  rfl

/-- Canonical phase-space ansatz `p̂_μ = p_μ f̃(u, v, z) + (α / β) x_μ g̃(u, v, z)`. -/
def ansatzP (α β : ℝ) (fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (μ : Fin 4) (w : PhaseSpace) : ℝ :=
  w.2 μ * fTilde (phaseInvMap α β w) + (α / β) * w.1 μ * gTilde (phaseInvMap α β w)

/-- Definitional unfolding of `ansatzP`. -/
theorem ansatzP_def (α β : ℝ) (fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (μ : Fin 4) (w : PhaseSpace) :
    ansatzP α β fTilde gTilde μ w =
      w.2 μ * fTilde (phaseInvMap α β w) + (α / β) * w.1 μ * gTilde (phaseInvMap α β w) :=
  rfl

/-- Unscaled invariant bracket `4z(F_v G_u - F_u G_v) + 2v(F_v G_z - F_z G_v) +
2u(F_z G_u - F_u G_z)`. -/
def invBracket0 (F G : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  4 * q.2.2 * (dv F q * du G q - du F q * dv G q) +
    2 * q.2.1 * (dv F q * dz G q - dz F q * dv G q) +
    2 * q.1 * (dz F q * du G q - du F q * dz G q)

/-- Definitional unfolding of `invBracket0`. -/
theorem invBracket0_def (F G : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    invBracket0 F G q =
      4 * q.2.2 * (dv F q * du G q - du F q * dv G q) +
        2 * q.2.1 * (dv F q * dz G q - dz F q * dv G q) +
        2 * q.1 * (dz F q * du G q - du F q * dz G q) :=
  rfl

/-- Effective invariant `(α x̂ + β p̂)²` expressed in `(u, v, z)` on the ansatz. -/
def tsrAnsatzInv (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  (f q + gTilde q) ^ 2 * q.2.1 +
    2 * (f q + gTilde q) * (fTilde q + g q) * q.2.2 +
    (fTilde q + g q) ^ 2 * q.1

/-- Definitional unfolding of `tsrAnsatzInv`. -/
theorem tsrAnsatzInv_def (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    tsrAnsatzInv f g fTilde gTilde q =
      (f q + gTilde q) ^ 2 * q.2.1 +
        2 * (f q + gTilde q) * (fTilde q + g q) * q.2.2 +
        (fTilde q + g q) ^ 2 * q.1 :=
  rfl

/-- Left-hand side of the first master PDE (`{x̂_μ, x̂_ν} = β² M_{μν}`). -/
def tsrPde1LHS (f g : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  -2 * f q * du f q - 2 * g q * dv g q + invBracket0 f g q + f q * dz g q + g q * dz f q

/-- First master PDE `tsrPde1LHS f g q = 1`. -/
def tsrPde1 (f g : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : Prop :=
  tsrPde1LHS f g q = 1

/-- Left-hand side of the second master PDE (`{p̂_μ, p̂_ν} = α² M_{μν}`). -/
def tsrPde2LHS (fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  -2 * fTilde q * dv fTilde q - 2 * gTilde q * du gTilde q -
    invBracket0 fTilde gTilde q + fTilde q * dz gTilde q + gTilde q * dz fTilde q

/-- Second master PDE `tsrPde2LHS fTilde gTilde q = 1`. -/
def tsrPde2 (fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : Prop :=
  tsrPde2LHS fTilde gTilde q = 1

/-- Left-hand side `f f̃ - g g̃` of the third master PDE (`η_{μν}` component of `{x̂_μ, p̂_ν}`). -/
def tsrPde3LHS (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  f q * fTilde q - g q * gTilde q

/-- Third master PDE `f f̃ - g g̃ = φ₁`. -/
def tsrPde3 (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (φ₁Val : ℝ) (q : ℝ × ℝ × ℝ) : Prop :=
  tsrPde3LHS f g fTilde gTilde q = φ₁Val

/-- Left-hand side of the fourth master PDE (`x_μ x_ν` component of `{x̂_μ, p̂_ν}`). -/
def tsrPde4LHS (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  2 * fTilde q * dv f q - 2 * g q * dv gTilde q +
    invBracket0 f gTilde q + f q * dz gTilde q - gTilde q * dz f q

/-- Fourth master PDE `tsrPde4LHS = (f + g̃)² φ₂`. -/
def tsrPde4 (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (φ₂Val : ℝ) (q : ℝ × ℝ × ℝ) : Prop :=
  tsrPde4LHS f g fTilde gTilde q = (f q + gTilde q) ^ 2 * φ₂Val

/-- True left-hand side of the fifth master PDE (`p_μ p_ν` component of `{x̂_μ, p̂_ν}`), with
leading `+2 f ∂f̃/∂u`. -/
def tsrPde5LHS (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  2 * f q * du fTilde q - 2 * gTilde q * du g q -
    invBracket0 fTilde g q + fTilde q * dz g q - g q * dz fTilde q

/-- Repaired fifth master PDE `tsrPde5LHS = (f̃ + g)² φ₂`. -/
def tsrPde5 (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (φ₂Val : ℝ) (q : ℝ × ℝ × ℝ) : Prop :=
  tsrPde5LHS f g fTilde gTilde q = (fTilde q + g q) ^ 2 * φ₂Val

/-- Printed left-hand side of the fifth master PDE in the source preprint, with `-2 f ∂f̃/∂u`. -/
def tsrPde5PaperLHS (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  -2 * f q * du fTilde q - 2 * gTilde q * du g q -
    invBracket0 fTilde g q + fTilde q * dz g q - g q * dz fTilde q

/-- Printed fifth master PDE `tsrPde5PaperLHS = (f̃ + g)² φ₂` from the source preprint. -/
def tsrPde5Paper (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (φ₂Val : ℝ) (q : ℝ × ℝ × ℝ) : Prop :=
  tsrPde5PaperLHS f g fTilde gTilde q = (fTilde q + g q) ^ 2 * φ₂Val

/-- Left-hand side of the sixth master PDE (`x_μ p_ν` component of `{x̂_μ, p̂_ν}`). -/
def tsrPde6LHS (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  -2 * gTilde q * du f q - 2 * g q * dv fTilde q +
    invBracket0 f fTilde q + f q * dz fTilde q + fTilde q * dz f q

/-- Sixth master PDE `tsrPde6LHS = (f + g̃)(f̃ + g) φ₂ - 1`. -/
def tsrPde6 (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (φ₂Val : ℝ) (q : ℝ × ℝ × ℝ) : Prop :=
  tsrPde6LHS f g fTilde gTilde q = (f q + gTilde q) * (fTilde q + g q) * φ₂Val - 1

/-- Left-hand side of the seventh master PDE (`x_ν p_μ` component of `{x̂_μ, p̂_ν}`). -/
def tsrPde7LHS (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  2 * f q * du gTilde q + 2 * fTilde q * dv g q +
    invBracket0 g gTilde q - g q * dz gTilde q - gTilde q * dz g q

/-- Seventh master PDE `tsrPde7LHS = (f + g̃)(f̃ + g) φ₂ + 1`. -/
def tsrPde7 (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (φ₂Val : ℝ) (q : ℝ × ℝ × ℝ) : Prop :=
  tsrPde7LHS f g fTilde gTilde q = (f q + gTilde q) * (fTilde q + g q) * φ₂Val + 1

/-- Full seven-equation master PDE system at `q = (u, v, z)` with structure values
`φ₁Val, φ₂Val`. -/
def IsTSRPdeAt (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (φ₁Val φ₂Val : ℝ)
    (q : ℝ × ℝ × ℝ) : Prop :=
  tsrPde1 f g q ∧ tsrPde2 fTilde gTilde q ∧
  tsrPde3 f g fTilde gTilde φ₁Val q ∧ tsrPde4 f g fTilde gTilde φ₂Val q ∧
  tsrPde5 f g fTilde gTilde φ₂Val q ∧ tsrPde6 f g fTilde gTilde φ₂Val q ∧
  tsrPde7 f g fTilde gTilde φ₂Val q

/-- Definitional unfolding of `IsTSRPdeAt`. -/
theorem isTSRPdeAt_def (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (φ₁Val φ₂Val : ℝ)
    (q : ℝ × ℝ × ℝ) :
    IsTSRPdeAt f g fTilde gTilde φ₁Val φ₂Val q ↔
      tsrPde1 f g q ∧ tsrPde2 fTilde gTilde q ∧
      tsrPde3 f g fTilde gTilde φ₁Val q ∧ tsrPde4 f g fTilde gTilde φ₂Val q ∧
      tsrPde5 f g fTilde gTilde φ₂Val q ∧ tsrPde6 f g fTilde gTilde φ₂Val q ∧
      tsrPde7 f g fTilde gTilde φ₂Val q :=
  Iff.rfl

end Papers.arxiv_2407_10616

end
