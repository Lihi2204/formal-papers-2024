module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Luner, Benjamin Grimmer, "Performance
   Estimation for Smooth and Strongly Convex Sets", arXiv:2410.14811,
   https://arxiv.org/abs/2410.14811, DOI: https://doi.org/10.1007/s10107-026-02373-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Core Definitions for Smooth and Strongly Convex Set Performance Estimation

Core function classes (`F_{μ, L}`), function interpolability, `δ`-interiors, smooth and strongly
convex sets (`C_{α, β, D}`), set interpolability, the six set-interpolation conditions
`Interp(α, β, D; λ)`, separating hyperplane sets `SH_C(x)`, epigraph ball/quadratic upper bounds,
epigraphical smoothness, and symmetric outer products `u ⊙ v` for `arXiv:2410.14811`.

## Main declarations

- `Papers.arxiv_2410_14811.InFuncClass`, `Papers.arxiv_2410_14811.IsFuncInterpolable`,
  `Papers.arxiv_2410_14811.qHatFunc`, `Papers.arxiv_2410_14811.funcInterpCond`.
- `Papers.arxiv_2410_14811.deltaInterior`, `Papers.arxiv_2410_14811.IsSmoothSet`,
  `Papers.arxiv_2410_14811.IsStronglyConvexSet`, `Papers.arxiv_2410_14811.InSetClass`,
  `Papers.arxiv_2410_14811.IsSetInterpolable`.
- `Papers.arxiv_2410_14811.unitVec`, `Papers.arxiv_2410_14811.interpSlack`,
  `Papers.arxiv_2410_14811.InterpConditionsWith`, `Papers.arxiv_2410_14811.InterpConditions`,
  `Papers.arxiv_2410_14811.qHatSet`.
- `Papers.arxiv_2410_14811.sepHyperplaneSet`, `Papers.arxiv_2410_14811.epiSet`,
  `Papers.arxiv_2410_14811.epiQuadUB`, `Papers.arxiv_2410_14811.epiBallUB`,
  `Papers.arxiv_2410_14811.IsEpiSmooth`, `Papers.arxiv_2410_14811.symOuterProduct`.

## Source correspondence

- `Preliminaries.tex`:
  function and set classes, `\label{Def:SetInterpolability}`.
- `Interpolation.tex`:
  `\label{Eqn:Condition1}`–`\label{Eqn:Condition6}` and `Interp(α, β, D; λ)`.
- `SeparatingHyperplane.tex`, `Appendix.tex`, and `EpiSmooth.tex`:
  `SH_C(x)`, and `⊙`.

## Formalization Notes

None (see `README.md#formalization-notes` for theorem-level discrepancies in later modules).
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2410_14811

section FunctionDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Function class `F_{μ, L}` of proper lower-semicontinuous convex functions `f : E → EReal`
that are `μ`-strongly convex and `L`-smooth for extended parameters `μ, L : ℝ≥0∞` (with `0` and
`⊤` interpreted as limiting cases). -/
def InFuncClass (μ L : ℝ≥0∞) (f : E → EReal) : Prop :=
  VariationalAnalysis.IsProperPotential f ∧ LowerSemicontinuous f ∧
    VariationalAnalysis.IsEpsConvex μ f ∧ VariationalAnalysis.IsEpsSmooth L⁻¹ f

/-- Definitional unfolding of `InFuncClass`. -/
theorem inFuncClass_def (μ L : ℝ≥0∞) (f : E → EReal) :
    InFuncClass μ L f =
      (VariationalAnalysis.IsProperPotential f ∧ LowerSemicontinuous f ∧
        VariationalAnalysis.IsEpsConvex μ f ∧ VariationalAnalysis.IsEpsSmooth L⁻¹ f) := by rfl

/-- Characterization of `InFuncClass`. -/
@[simp, grind =] theorem inFuncClass_iff {μ L : ℝ≥0∞} {f : E → EReal} :
    InFuncClass μ L f ↔
      VariationalAnalysis.IsProperPotential f ∧ LowerSemicontinuous f ∧
        VariationalAnalysis.IsEpsConvex μ f ∧ VariationalAnalysis.IsEpsSmooth L⁻¹ f := by
  exact Iff.rfl

/-- Observation data `{(x_i, g_i, f_i)}_{i ∈ ι}` is `F_{μ, L}`-interpolable if some `φ ∈ F_{μ, L}`
satisfies `φ (x i) = f i` and `g i ∈ ∂φ (x i)` for all `i`. -/
def IsFuncInterpolable {ι : Type*} (μ L : ℝ≥0∞) (x g : ι → E) (f : ι → ℝ) : Prop :=
  ∃ φ : E → EReal, InFuncClass μ L φ ∧
    ∀ i : ι, φ (x i) = (f i : EReal) ∧ g i ∈ Optimization.erealSubdifferential φ (x i)

/-- Definitional unfolding of `IsFuncInterpolable`. -/
theorem isFuncInterpolable_def {ι : Type*} (μ L : ℝ≥0∞) (x g : ι → E) (f : ι → ℝ) :
    IsFuncInterpolable μ L x g f =
      (∃ φ : E → EReal, InFuncClass μ L φ ∧
        ∀ i : ι, φ (x i) = (f i : EReal) ∧ g i ∈ Optimization.erealSubdifferential φ (x i)) := by
  rfl

/-- Characterization of `IsFuncInterpolable`. -/
@[simp, grind =] theorem isFuncInterpolable_iff {ι : Type*} {μ L : ℝ≥0∞}
    {x g : ι → E} {f : ι → ℝ} :
    IsFuncInterpolable μ L x g f ↔
      ∃ φ : E → EReal, InFuncClass μ L φ ∧
        ∀ i : ι, φ (x i) = (f i : EReal) ∧ g i ∈ Optimization.erealSubdifferential φ (x i) := by
  exact Iff.rfl

/-- Quadratic interpolation slack `Q̂^{i,j}_{μ,L}(x, g, f)` (for finite `0 ≤ μ < L`):
nonnegativity for all `(i, j)` characterizes `F_{μ, L}`-interpolability. -/
noncomputable def qHatFunc (μ L : ℝ) (xi gi : E) (fi : ℝ) (xj gj : E) (fj : ℝ) : ℝ :=
  fj - fi - ⟪gi, xj - xi⟫_ℝ -
    (1 / (2 * (1 - μ / L))) *
      ((1 / L) * ‖gi - gj‖ ^ 2 + μ * ‖xi - xj‖ ^ 2 - (2 * μ / L) * ⟪gi - gj, xi - xj⟫_ℝ)

/-- Definitional unfolding of `qHatFunc`. -/
theorem qHatFunc_def (μ L : ℝ) (xi gi : E) (fi : ℝ) (xj gj : E) (fj : ℝ) :
    qHatFunc μ L xi gi fi xj gj fj =
      fj - fi - ⟪gi, xj - xi⟫_ℝ -
        (1 / (2 * (1 - μ / L))) *
          ((1 / L) * ‖gi - gj‖ ^ 2 + μ * ‖xi - xj‖ ^ 2 -
            (2 * μ / L) * ⟪gi - gj, xi - xj⟫_ℝ) := by rfl

/-- Evaluation formula for `qHatFunc` at `μ = 0`. -/
@[simp] theorem qHatFunc_zero (L : ℝ) (xi gi : E) (fi : ℝ) (xj gj : E) (fj : ℝ) :
    qHatFunc 0 L xi gi fi xj gj fj =
      fj - fi - ⟪gi, xj - xi⟫_ℝ - (1 / (2 * L)) * ‖gi - gj‖ ^ 2 := by
  rw [qHatFunc_def]; ring

/-- Unified quadratic interpolation condition for `(μ, L) : ℝ≥0∞ × ℝ≥0∞` covering finite and
extended limiting parameters `{0, ⊤}`. -/
def funcInterpCond (μ L : ℝ≥0∞) (xi gi : E) (fi : ℝ) (xj gj : E) (fj : ℝ) : Prop :=
  if μ > L then False
  else if μ = ⊤ then xi = xj ∧ fi = fj
  else if L = ⊤ then fi - fj + ⟪gi, xj - xi⟫_ℝ + (μ.toReal / 2) * ‖xi - xj‖ ^ 2 ≤ 0
  else if μ = L then
    gi - gj = μ.toReal • (xi - xj) ∧
      fj - fi - ⟪gi, xj - xi⟫_ℝ = (μ.toReal / 2) * ‖xj - xi‖ ^ 2
  else 0 ≤ qHatFunc μ.toReal L.toReal xi gi fi xj gj fj

/-- Definitional unfolding of `funcInterpCond`. -/
theorem funcInterpCond_def (μ L : ℝ≥0∞) (xi gi : E) (fi : ℝ) (xj gj : E) (fj : ℝ) :
    funcInterpCond μ L xi gi fi xj gj fj =
      (if μ > L then False
       else if μ = ⊤ then xi = xj ∧ fi = fj
       else if L = ⊤ then fi - fj + ⟪gi, xj - xi⟫_ℝ + (μ.toReal / 2) * ‖xi - xj‖ ^ 2 ≤ 0
       else if μ = L then
         gi - gj = μ.toReal • (xi - xj) ∧
           fj - fi - ⟪gi, xj - xi⟫_ℝ = (μ.toReal / 2) * ‖xj - xi‖ ^ 2
       else 0 ≤ qHatFunc μ.toReal L.toReal xi gi fi xj gj fj) := by rfl

/-- Specialization of `funcInterpCond` when `μ < L` and `L ≠ ⊤`. -/
@[simp] theorem funcInterpCond_of_lt {μ L : ℝ≥0∞} (hμL : μ < L) (hLt : L ≠ ⊤)
    (xi gi : E) (fi : ℝ) (xj gj : E) (fj : ℝ) :
    funcInterpCond μ L xi gi fi xj gj fj ↔
      0 ≤ qHatFunc μ.toReal L.toReal xi gi fi xj gj fj := by
  have h1 : ¬ (μ > L) := not_lt_of_ge hμL.le
  have h2 : μ ≠ ⊤ := ne_top_of_lt hμL
  have h3 : μ ≠ L := hμL.ne
  simp [funcInterpCond_def, h1, h2, hLt, h3]

/-- Specialization of `funcInterpCond` at `L = ⊤` (`μ < ⊤`). -/
@[simp] theorem funcInterpCond_top {μ : ℝ≥0∞} (hμ : μ ≠ ⊤)
    (xi gi : E) (fi : ℝ) (xj gj : E) (fj : ℝ) :
    funcInterpCond μ ⊤ xi gi fi xj gj fj ↔
      fi - fj + ⟪gi, xj - xi⟫_ℝ + (μ.toReal / 2) * ‖xi - xj‖ ^ 2 ≤ 0 := by
  have h1 : ¬ (μ > (⊤ : ℝ≥0∞)) := not_lt.2 le_top
  simp [funcInterpCond_def, h1, hμ]

end FunctionDefs

section DeltaInteriorDefs

variable {E : Type*} [PseudoMetricSpace E]

/-- The `δ`-interior `int_δ C = {x | closedBall x δ ⊆ C}`. Notice `deltaInterior 0 C = C`. -/
def deltaInterior (δ : ℝ) (C : Set E) : Set E :=
  {x : E | Metric.closedBall x δ ⊆ C}

/-- Definitional unfolding of `deltaInterior`. -/
theorem deltaInterior_def (δ : ℝ) (C : Set E) :
    deltaInterior δ C = {x : E | Metric.closedBall x δ ⊆ C} := by rfl

/-- Membership characterization of `deltaInterior`. -/
@[simp, grind =] theorem mem_deltaInterior_iff {δ : ℝ} {C : Set E} {x : E} :
    x ∈ deltaInterior δ C ↔ Metric.closedBall x δ ⊆ C := by exact Iff.rfl

/-- At `δ = 0`, `deltaInterior 0 C` coincides with `C` in a metric space. -/
@[simp] theorem deltaInterior_zero {M : Type*} [MetricSpace M] (C : Set M) :
    deltaInterior 0 C = C := by
  ext x; simp [deltaInterior_def]

/-- Whenever `0 ≤ δ`, `deltaInterior δ C ⊆ C`. -/
theorem deltaInterior_subset {δ : ℝ} (hδ : 0 ≤ δ) (C : Set E) : deltaInterior δ C ⊆ C :=
  fun _ hx ↦ hx (Metric.mem_closedBall_self hδ)

/-- Antitonicity of `deltaInterior` in `δ`. -/
theorem deltaInterior_anti {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) (C : Set E) :
    deltaInterior δ₂ C ⊆ deltaInterior δ₁ C :=
  fun _ hx _ hy ↦ hx (Metric.closedBall_subset_closedBall h hy)

end DeltaInteriorDefs

section SetDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A closed convex nonempty set `C` is `β`-smooth (`β : ℝ≥0∞`) if for every `0 ≤ r ≤ β⁻¹`,
boundary point `z ∈ frontier C`, and unit normal `n ∈ N_C(z)`, `B(z - r n, r) ⊆ C`. -/
def IsSmoothSet (β : ℝ≥0∞) (C : Set E) : Prop :=
  C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
    ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal r ≤ β⁻¹ →
      ∀ z ∈ frontier C, ∀ n ∈ Optimization.normalCone C z, ‖n‖ = 1 →
        Metric.closedBall (z - r • n) r ⊆ C

/-- Definitional unfolding of `IsSmoothSet`. -/
theorem isSmoothSet_def (β : ℝ≥0∞) (C : Set E) :
    IsSmoothSet β C =
      (C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
        ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal r ≤ β⁻¹ →
          ∀ z ∈ frontier C, ∀ n ∈ Optimization.normalCone C z, ‖n‖ = 1 →
            Metric.closedBall (z - r • n) r ⊆ C) := by rfl

/-- Characterization of `IsSmoothSet` for `β > 0` (including `β = ⊤`). -/
theorem isSmoothSet_iff_of_ne_zero {β : ℝ≥0∞} (hβ₀ : β ≠ 0) {C : Set E} :
    IsSmoothSet β C ↔
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
        ∀ z ∈ frontier C, ∀ n ∈ Optimization.normalCone C z, ‖n‖ = 1 →
          Metric.closedBall (z - β.toReal⁻¹ • n) β.toReal⁻¹ ⊆ C := by
  have hinv_nn : 0 ≤ β.toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have hinv_ofReal : ENNReal.ofReal β.toReal⁻¹ = β⁻¹ := by
    rw [← ENNReal.toReal_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hβ₀)]
  rw [isSmoothSet_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h z hz n hn hn1 ↦ h β.toReal⁻¹ hinv_nn hinv_ofReal.le z hz n hn hn1,
     fun h r hr hrb z hz n hn hn1 ↦ ?_⟩
  have hle : r ≤ β.toReal⁻¹ := by
    rw [← hinv_ofReal] at hrb
    exact (ENNReal.ofReal_le_ofReal_iff hinv_nn).1 hrb
  have hball := h z hz n hn hn1
  intro y hy
  refine hball ?_
  rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
  have htri : ‖y - (z - β.toReal⁻¹ • n)‖ ≤
      ‖y - (z - r • n)‖ + ‖(β.toReal⁻¹ - r) • n‖ := by
    simpa only [show y - (z - β.toReal⁻¹ • n) =
      (y - (z - r • n)) + (β.toReal⁻¹ - r) • n by module] using
      norm_add_le (y - (z - r • n)) ((β.toReal⁻¹ - r) • n)
  have hsm : ‖(β.toReal⁻¹ - r) • n‖ = β.toReal⁻¹ - r := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hle), hn1, mul_one]
  linarith

/-- Every nonempty closed convex set is `⊤`-smooth (`∞`-smooth). -/
theorem isSmoothSet_top_iff {C : Set E} :
    IsSmoothSet ⊤ C ↔ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C := by
  rw [isSmoothSet_def]
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩, fun ⟨hne, hcl, hcv⟩ ↦ ⟨hne, hcl, hcv, fun r hr hle ↦ ?_⟩⟩
  simp only [ENNReal.inv_top, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  have hr0 : r = 0 := le_antisymm hle hr
  subst hr0
  intro z hz n hn _ y hy
  simp only [zero_smul, sub_zero, Metric.mem_closedBall, dist_eq_norm] at hy
  have hyz : y = z := sub_eq_zero.1 (norm_le_zero_iff.1 hy)
  exact hyz ▸ hn.1

/-- A nonempty closed convex set `C` is `α`-strongly convex (`α : ℝ≥0∞`) if `C` is a subsingleton
when `α = ⊤`, unrestricted when `α = 0`, and `C ⊆ B(z - α⁻¹ n, α⁻¹)` at every `z ∈ frontier C`
and unit normal `n ∈ N_C(z)` when `0 < α < ⊤`. -/
def IsStronglyConvexSet (α : ℝ≥0∞) (C : Set E) : Prop :=
  C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
    if α = ⊤ then C.Subsingleton
    else if α = 0 then True
    else ∀ z ∈ frontier C, ∀ n ∈ Optimization.normalCone C z, ‖n‖ = 1 →
      C ⊆ Metric.closedBall (z - α.toReal⁻¹ • n) α.toReal⁻¹

/-- Definitional unfolding of `IsStronglyConvexSet`. -/
theorem isStronglyConvexSet_def (α : ℝ≥0∞) (C : Set E) :
    IsStronglyConvexSet α C =
      (C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
        if α = ⊤ then C.Subsingleton
        else if α = 0 then True
        else ∀ z ∈ frontier C, ∀ n ∈ Optimization.normalCone C z, ‖n‖ = 1 →
          C ⊆ Metric.closedBall (z - α.toReal⁻¹ • n) α.toReal⁻¹) := by rfl

/-- Characterization of `IsStronglyConvexSet` for `0 < α < ⊤`. -/
theorem isStronglyConvexSet_iff_of_pos_ne_top {α : ℝ≥0∞} (hα₀ : α ≠ 0) (hαt : α ≠ ⊤)
    {C : Set E} :
    IsStronglyConvexSet α C ↔
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
        ∀ z ∈ frontier C, ∀ n ∈ Optimization.normalCone C z, ‖n‖ = 1 →
          C ⊆ Metric.closedBall (z - α.toReal⁻¹ • n) α.toReal⁻¹ := by
  simp [isStronglyConvexSet_def, hα₀, hαt]

/-- Every nonempty closed convex set is `0`-strongly convex. -/
@[simp] theorem isStronglyConvexSet_zero_iff {C : Set E} :
    IsStronglyConvexSet 0 C ↔ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C := by
  simp [isStronglyConvexSet_def]

/-- `⊤`-strongly convex sets are singletons. -/
@[simp] theorem isStronglyConvexSet_top_iff {C : Set E} :
    IsStronglyConvexSet ⊤ C ↔ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ C.Subsingleton := by
  simp [isStronglyConvexSet_def]

/-- Set class `C_{α, β, D}` of `α`-strongly convex, `β`-smooth closed convex nonempty sets with
diameter bounded by `D` (`IsBounded` when `D < ⊤`). -/
def InSetClass (α β D : ℝ≥0∞) (C : Set E) : Prop :=
  IsStronglyConvexSet α C ∧ IsSmoothSet β C ∧
    (D = ⊤ ∨ (Bornology.IsBounded C ∧ Metric.diam C ≤ D.toReal))

/-- Definitional unfolding of `InSetClass`. -/
theorem inSetClass_def (α β D : ℝ≥0∞) (C : Set E) :
    InSetClass α β D C =
      (IsStronglyConvexSet α C ∧ IsSmoothSet β C ∧
        (D = ⊤ ∨ (Bornology.IsBounded C ∧ Metric.diam C ≤ D.toReal))) := by rfl

/-- Characterization of `InSetClass`. -/
@[simp, grind =] theorem inSetClass_iff {α β D : ℝ≥0∞} {C : Set E} :
    InSetClass α β D C ↔
      IsStronglyConvexSet α C ∧ IsSmoothSet β C ∧
        (D = ⊤ ∨ (Bornology.IsBounded C ∧ Metric.diam C ≤ D.toReal)) := by exact Iff.rfl

/-- Observation data `({(z_i, v_i)}_{i ∈ ι}, {(x_k, δ_k)}_{k ∈ κ})` is `C_{α, β, D}`-interpolable
if some `C ∈ C_{α, β, D}` has `z_i ∈ C`, `v_i ∈ N_C(z_i)`, and `x_k ∈ int_{δ_k} C`. -/
def IsSetInterpolable {ι κ : Type*} (α β D : ℝ≥0∞) (z v : ι → E)
    (x : κ → E) (δ : κ → ℝ) : Prop :=
  ∃ C : Set E, InSetClass α β D C ∧
    (∀ i : ι, z i ∈ C ∧ v i ∈ Optimization.normalCone C (z i)) ∧
    (∀ k : κ, x k ∈ deltaInterior (δ k) C)

/-- Definitional unfolding of `IsSetInterpolable`. -/
theorem isSetInterpolable_def {ι κ : Type*} (α β D : ℝ≥0∞) (z v : ι → E)
    (x : κ → E) (δ : κ → ℝ) :
    IsSetInterpolable α β D z v x δ =
      (∃ C : Set E, InSetClass α β D C ∧
        (∀ i : ι, z i ∈ C ∧ v i ∈ Optimization.normalCone C (z i)) ∧
        (∀ k : κ, x k ∈ deltaInterior (δ k) C)) := by rfl

/-- Characterization of `IsSetInterpolable`. -/
@[simp, grind =] theorem isSetInterpolable_iff {ι κ : Type*} {α β D : ℝ≥0∞}
    {z v : ι → E} {x : κ → E} {δ : κ → ℝ} :
    IsSetInterpolable α β D z v x δ ↔
      ∃ C : Set E, InSetClass α β D C ∧
        (∀ i : ι, z i ∈ C ∧ v i ∈ Optimization.normalCone C (z i)) ∧
        (∀ k : κ, x k ∈ deltaInterior (δ k) C) := by exact Iff.rfl

end SetDefs

section InterpConditionsDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit vector normalization `‖v‖⁻¹ • v` (totalized to `0` at `v = 0`). -/
noncomputable def unitVec (v : E) : E := ‖v‖⁻¹ • v

/-- Definitional unfolding of `unitVec`. -/
theorem unitVec_def (v : E) : unitVec v = ‖v‖⁻¹ • v := by rfl

/-- Normalization of a nonzero vector has norm `1`. -/
theorem norm_unitVec {v : E} (hv : v ≠ 0) : ‖unitVec v‖ = 1 := by
  rw [unitVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

/-- Auxiliary slack parameter `s_k = max 0 (δ_k - β⁻¹)` for smooth set interpolation (`β > 0`). -/
noncomputable def interpSlack (β : ℝ≥0∞) (δ : ℝ) : ℝ := max 0 (δ - β⁻¹.toReal)

/-- Definitional unfolding of `interpSlack`. -/
theorem interpSlack_def (β : ℝ≥0∞) (δ : ℝ) :
    interpSlack β δ = max 0 (δ - β⁻¹.toReal) := by rfl

/-- At `β = ⊤`, `interpSlack ⊤ δ = max 0 δ`. -/
@[simp] theorem interpSlack_top (δ : ℝ) : interpSlack ⊤ δ = max 0 δ := by
  simp [interpSlack_def]

/-- Effective strong convexity parameter `γ = (α⁻¹ - β⁻¹)⁻¹` on `ℝ≥0∞`. -/
noncomputable def effGamma (α β : ℝ≥0∞) : ℝ≥0∞ := (α⁻¹ - β⁻¹)⁻¹

/-- Definitional unfolding of `effGamma`. -/
theorem effGamma_def (α β : ℝ≥0∞) : effGamma α β = (α⁻¹ - β⁻¹)⁻¹ := by rfl

/-- `effGamma 0 β = 0` for `β > 0`. -/
@[simp] theorem effGamma_zero {β : ℝ≥0∞} (hβ : β ≠ 0) : effGamma 0 β = 0 := by
  have hβi : β⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hβ
  rw [effGamma_def, ENNReal.inv_zero, ENNReal.top_sub hβi, ENNReal.inv_top]

/-- `effGamma α ⊤ = α`. -/
@[simp] theorem effGamma_top (α : ℝ≥0∞) : effGamma α ⊤ = α := by
  simp [effGamma_def]

/-- Witnessed six set-interpolation conditions `(Interp1)–(Interp6)` with slack factor `λ` and
auxiliary centers `w : κ → E` (`β > 0`). Uses the quadratic form of `(Interp1)–(Interp2)` that
simultaneously captures `α = 0`, `0 < α < β`, and `α = β`. -/
def InterpConditionsWith {ι κ : Type*} (α β D : ℝ≥0∞) (z v : ι → E)
    (x : κ → E) (δ : κ → ℝ) (lam : ℝ) (w : κ → E) : Prop :=
  let rSm := β⁻¹.toReal
  let γ := effGamma α β
  (∀ i j : ι,
    if γ = ⊤ then z i - rSm • unitVec (v i) = z j - rSm • unitVec (v j)
    else ⟪unitVec (v i), (z j - rSm • unitVec (v j)) - (z i - rSm • unitVec (v i))⟫_ℝ +
      (γ.toReal / 2) * ‖(z i - rSm • unitVec (v i)) - (z j - rSm • unitVec (v j))‖ ^ 2 ≤ 0) ∧
  (∀ (i : ι) (k : κ),
    let sk := interpSlack β (δ k)
    if γ = ⊤ then sk = 0 ∧ w k = z i - rSm • unitVec (v i)
    else (γ = 0 ∨ sk ≤ γ⁻¹.toReal) ∧
      ⟪unitVec (v i), (w k + sk • unitVec (v i)) - (z i - rSm • unitVec (v i))⟫_ℝ +
        (γ.toReal / 2) * (‖w k - (z i - rSm • unitVec (v i))‖ ^ 2 - sk ^ 2) ≤ 0) ∧
  (∀ k : κ, ‖x k - w k‖ ≤ rSm - δ k + interpSlack β (δ k)) ∧
  (D = ⊤ ∨
    ((∀ i j : ι,
        ‖(z i - rSm • unitVec (v i)) - (z j - rSm • unitVec (v j))‖ ≤
          lam * (D.toReal - 2 * rSm)) ∧
     (∀ (i : ι) (k : κ),
        ‖(z i - rSm • unitVec (v i)) - w k‖ ≤
          lam * (D.toReal - 2 * rSm) - interpSlack β (δ k)) ∧
     (∀ k l : κ,
        ‖w k - w l‖ ≤
          lam * (D.toReal - 2 * rSm) - interpSlack β (δ k) - interpSlack β (δ l))))

/-- Definitional unfolding of `InterpConditionsWith`. -/
theorem interpConditionsWith_def {ι κ : Type*} (α β D : ℝ≥0∞) (z v : ι → E)
    (x : κ → E) (δ : κ → ℝ) (lam : ℝ) (w : κ → E) :
    InterpConditionsWith α β D z v x δ lam w =
      (let rSm := β⁻¹.toReal
       let γ := effGamma α β
       (∀ i j : ι,
         if γ = ⊤ then z i - rSm • unitVec (v i) = z j - rSm • unitVec (v j)
         else ⟪unitVec (v i),
            (z j - rSm • unitVec (v j)) - (z i - rSm • unitVec (v i))⟫_ℝ +
            (γ.toReal / 2) *
              ‖(z i - rSm • unitVec (v i)) - (z j - rSm • unitVec (v j))‖ ^ 2 ≤ 0) ∧
       (∀ (i : ι) (k : κ),
         let sk := interpSlack β (δ k)
         if γ = ⊤ then sk = 0 ∧ w k = z i - rSm • unitVec (v i)
         else (γ = 0 ∨ sk ≤ γ⁻¹.toReal) ∧
           ⟪unitVec (v i), (w k + sk • unitVec (v i)) - (z i - rSm • unitVec (v i))⟫_ℝ +
             (γ.toReal / 2) * (‖w k - (z i - rSm • unitVec (v i))‖ ^ 2 - sk ^ 2) ≤ 0) ∧
       (∀ k : κ, ‖x k - w k‖ ≤ rSm - δ k + interpSlack β (δ k)) ∧
       (D = ⊤ ∨
         ((∀ i j : ι,
             ‖(z i - rSm • unitVec (v i)) - (z j - rSm • unitVec (v j))‖ ≤
               lam * (D.toReal - 2 * rSm)) ∧
          (∀ (i : ι) (k : κ),
             ‖(z i - rSm • unitVec (v i)) - w k‖ ≤
               lam * (D.toReal - 2 * rSm) - interpSlack β (δ k)) ∧
          (∀ k l : κ,
             ‖w k - w l‖ ≤
               lam * (D.toReal - 2 * rSm) - interpSlack β (δ k) - interpSlack β (δ l))))) := by
  rfl

/-- Membership `S ∈ Interp(α, β, D; λ)`: existence of auxiliary points `w : κ → E` satisfying
all six interpolation conditions. -/
def InterpConditions {ι κ : Type*} (α β D : ℝ≥0∞) (z v : ι → E)
    (x : κ → E) (δ : κ → ℝ) (lam : ℝ) : Prop :=
  ∃ w : κ → E, InterpConditionsWith α β D z v x δ lam w

/-- Definitional unfolding of `InterpConditions`. -/
theorem interpConditions_def {ι κ : Type*} (α β D : ℝ≥0∞) (z v : ι → E)
    (x : κ → E) (δ : κ → ℝ) (lam : ℝ) :
    InterpConditions α β D z v x δ lam =
      ∃ w : κ → E, InterpConditionsWith α β D z v x δ lam w := by rfl

/-- Epigraph set-interpolation form `Q^{i,j}_{μ,L}(x, g, f)` for `0 ≤ μ < L` on pairs
`((x_i, f_i), (g_i, -1))` in `WithLp 2 (E × ℝ)`. Matches `App:Interp_SetFuncInterp`. -/
noncomputable def qHatSet (μ L : ℝ) (xi gi : E) (fi : ℝ) (xj gj : E) (fj : ℝ) : ℝ :=
  let si := Real.sqrt (‖gi‖ ^ 2 + 1)
  let sj := Real.sqrt (‖gj‖ ^ 2 + 1)
  let zi : WithLp 2 (E × ℝ) := WithLp.toLp 2 (xi, fi)
  let zj : WithLp 2 (E × ℝ) := WithLp.toLp 2 (xj, fj)
  let ni : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((1 / si) • gi, -1 / si)
  let nj : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((1 / sj) • gj, -1 / sj)
  if μ = 0 then
    ⟪ni, (zi - (1 / L) • ni) - (zj - (1 / L) • nj)⟫_ℝ
  else
    let γ := μ / (1 - μ / L)
    (γ / 2) * ((1 / γ) ^ 2 - ‖(zj - (1 / L) • nj) - (zi - (1 / μ) • ni)‖ ^ 2)

/-- Definitional unfolding of `qHatSet`. -/
theorem qHatSet_def (μ L : ℝ) (xi gi : E) (fi : ℝ) (xj gj : E) (fj : ℝ) :
    qHatSet μ L xi gi fi xj gj fj =
      (let si := Real.sqrt (‖gi‖ ^ 2 + 1)
       let sj := Real.sqrt (‖gj‖ ^ 2 + 1)
       let zi : WithLp 2 (E × ℝ) := WithLp.toLp 2 (xi, fi)
       let zj : WithLp 2 (E × ℝ) := WithLp.toLp 2 (xj, fj)
       let ni : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((1 / si) • gi, -1 / si)
       let nj : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((1 / sj) • gj, -1 / sj)
       if μ = 0 then
         ⟪ni, (zi - (1 / L) • ni) - (zj - (1 / L) • nj)⟫_ℝ
       else
         let γ := μ / (1 - μ / L)
         (γ / 2) * ((1 / γ) ^ 2 - ‖(zj - (1 / L) • nj) - (zi - (1 / μ) • ni)‖ ^ 2)) := by rfl

end InterpConditionsDefs

section ApplicationDefs

/-- Epigraph `epi f = {(x, t) | f x ≤ t}` in `WithLp 2 (E × ℝ)`. -/
def epiSet {E : Type*} (f : E → EReal) : Set (WithLp 2 (E × ℝ)) :=
  {p : WithLp 2 (E × ℝ) | f p.fst ≤ (p.snd : EReal)}

/-- Definitional unfolding of `epiSet`. -/
theorem epiSet_def {E : Type*} (f : E → EReal) :
    epiSet f = {p : WithLp 2 (E × ℝ) | f p.fst ≤ (p.snd : EReal)} := by rfl

/-- Membership characterization for `epiSet`. -/
@[simp, grind =] theorem mem_epiSet_iff {E : Type*} {f : E → EReal} {p : WithLp 2 (E × ℝ)} :
    p ∈ epiSet f ↔ f p.fst ≤ (p.snd : EReal) := by exact Iff.rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit separating hyperplane directions `SH_C(x) = {n | ‖n‖ = 1 ∧ ∀ y ∈ C, ⟪n, y - x⟫ ≤ 0}`. -/
def sepHyperplaneSet (C : Set E) (x : E) : Set E :=
  {n : E | ‖n‖ = 1 ∧ ∀ y ∈ C, ⟪n, y - x⟫_ℝ ≤ 0}

/-- Definitional unfolding of `sepHyperplaneSet`. -/
theorem sepHyperplaneSet_def (C : Set E) (x : E) :
    sepHyperplaneSet C x = {n : E | ‖n‖ = 1 ∧ ∀ y ∈ C, ⟪n, y - x⟫_ℝ ≤ 0} := by rfl

/-- Membership characterization for `sepHyperplaneSet`. -/
@[simp, grind =] theorem mem_sepHyperplaneSet_iff {C : Set E} {x n : E} :
    n ∈ sepHyperplaneSet C x ↔ ‖n‖ = 1 ∧ ∀ y ∈ C, ⟪n, y - x⟫_ℝ ≤ 0 := by exact Iff.rfl

/-- Quadratic upper bound `q_x(y; L) = f x + ⟪g x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2`. -/
noncomputable def epiQuadUB (f : E → ℝ) (g : E → E) (x : E) (L : ℝ) (y : E) : ℝ :=
  f x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2

/-- Definitional unfolding of `epiQuadUB`. -/
theorem epiQuadUB_def (f : E → ℝ) (g : E → E) (x : E) (L : ℝ) (y : E) :
    epiQuadUB f g x L y = f x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by rfl

/-- Epigraphical ball upper bound `b_x(y; L)` centered below `(x, f x)` along `(g x, -1)`. -/
noncomputable def epiBallUB (f : E → ℝ) (g : E → E) (x : E) (L : ℝ) (y : E) : EReal :=
  let s := Real.sqrt (‖g x‖ ^ 2 + 1)
  let r2 := (1 / L) ^ 2 - ‖y - x + (1 / (L * s)) • g x‖ ^ 2
  if 0 ≤ r2 then
    ((f x + 1 / (L * s) - Real.sqrt r2 : ℝ) : EReal)
  else ⊤

/-- Definitional unfolding of `epiBallUB`. -/
theorem epiBallUB_def (f : E → ℝ) (g : E → E) (x : E) (L : ℝ) (y : E) :
    epiBallUB f g x L y =
      (let s := Real.sqrt (‖g x‖ ^ 2 + 1)
       let r2 := (1 / L) ^ 2 - ‖y - x + (1 / (L * s)) • g x‖ ^ 2
       if 0 ≤ r2 then ((f x + 1 / (L * s) - Real.sqrt r2 : ℝ) : EReal) else ⊤) := by rfl

/-- A function `f : E → EReal` is `L`-epigraphically smooth (`L`-epismooth) if `epiSet f` is
`L`-smooth in `WithLp 2 (E × ℝ)`. -/
def IsEpiSmooth (L : ℝ≥0∞) (f : E → EReal) : Prop :=
  IsSmoothSet L (epiSet f)

/-- Definitional unfolding of `IsEpiSmooth`. -/
theorem isEpiSmooth_def (L : ℝ≥0∞) (f : E → EReal) :
    IsEpiSmooth L f = IsSmoothSet L (epiSet f) := by rfl

/-- Characterization of `IsEpiSmooth`. -/
@[simp, grind =] theorem isEpiSmooth_iff {L : ℝ≥0∞} {f : E → EReal} :
    IsEpiSmooth L f ↔ IsSmoothSet L (epiSet f) := by exact Iff.rfl

/-- Symmetric outer product `u ⊙ v = (u vᵀ + v uᵀ) / 2` in `Matrix n n ℝ`. -/
noncomputable def symOuterProduct {n : Type*} (u v : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ (1 / 2 : ℝ) * (u i * v j + v i * u j)

/-- Definitional unfolding of `symOuterProduct`. -/
theorem symOuterProduct_def {n : Type*} (u v : n → ℝ) :
    symOuterProduct u v = Matrix.of fun i j ↦ (1 / 2 : ℝ) * (u i * v j + v i * u j) := by rfl

/-- Entry formula for `symOuterProduct`. -/
@[simp, grind =] theorem symOuterProduct_apply {n : Type*} (u v : n → ℝ) (i j : n) :
    symOuterProduct u v i j = (1 / 2 : ℝ) * (u i * v j + v i * u j) := by rfl

end ApplicationDefs

end Papers.arxiv_2410_14811
