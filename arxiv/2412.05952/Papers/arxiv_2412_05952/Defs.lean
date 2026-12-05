module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Pedro Pérez-Aros,
   Emilio Vilches, "A Newton-Like Dynamical System for Nonsmooth and Nonconvex Optimization",
   arXiv:2412.05952, https://arxiv.org/abs/2412.05952. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
public import PaperLib.Analysis.ODE.SqrtDissipation
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import PaperLib.Optimization.VariationalAnalysis.GraphicalDerivative
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.SecondOrderSubdifferential
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions for `arXiv:2412.05952` (Sections 2, 3, and 4)

Foundational definitions and unfolding API lemmas for *A Newton-Like Dynamical System for
Nonsmooth and Nonconvex Optimization* (`arXiv:2412.05952`):
weak convexity around a point, primal lower regularity (plr), single-valued graphical derivatives,
lower-definiteness, strong metric subregularity and strong local monotonicity, $C^{1,+}$ and
conservative Clarke regularity, the Newton-like dynamical system and energetic solutions, the
standing assumptions $(\mathcal{H}_1)$–$(\mathcal{H}_3)$, stationary points, $\omega$-limit sets,
and the structured Kurdyka–Łojasiewicz property.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2412_05952

section ObjectiveBasic

variable {E : Type*}

/-- Objective function `φ := φ₁ + φ₂` with `φ₁ : E → ℝ ∪ {∞}` and `φ₂ : E → ℝ`. -/
noncomputable def objFun (φ₁ : E → EReal) (φ₂ : E → ℝ) (x : E) : EReal :=
  φ₁ x + (φ₂ x : EReal)

lemma objFun_def (φ₁ : E → EReal) (φ₂ : E → ℝ) (x : E) :
    objFun φ₁ φ₂ x = φ₁ x + (φ₂ x : EReal) := (rfl)

@[simp] lemma objFun_apply (φ₁ : E → EReal) (φ₂ : E → ℝ) (x : E) :
    objFun φ₁ φ₂ x = φ₁ x + (φ₂ x : EReal) := (rfl)

lemma objFun_ne_bot {φ₁ : E → EReal} {φ₂ : E → ℝ} {x : E} (hbot : φ₁ x ≠ ⊥) :
    objFun φ₁ φ₂ x ≠ ⊥ := by
  rw [objFun_apply]
  exact EReal.add_ne_bot_iff.2 ⟨hbot, EReal.coe_ne_bot _⟩

lemma objFun_ne_top_iff {φ₁ : E → EReal} {φ₂ : E → ℝ} {x : E} :
    objFun φ₁ φ₂ x ≠ ⊤ ↔ φ₁ x ≠ ⊤ := by
  rw [objFun_apply]
  exact ⟨fun h htop ↦ h (by rw [htop, EReal.top_add_coe]),
    fun htop ↦ EReal.add_ne_top htop (EReal.coe_ne_top _)⟩

lemma toReal_objFun {φ₁ : E → EReal} {φ₂ : E → ℝ} {x : E}
    (hbot : φ₁ x ≠ ⊥) (htop : φ₁ x ≠ ⊤) :
    (objFun φ₁ φ₂ x).toReal = (φ₁ x).toReal + φ₂ x := by
  rw [objFun_apply, EReal.toReal_add htop hbot (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_coe]

end ObjectiveBasic

section ObjectiveAndGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- Sum of two lower semicontinuous functions (`φ₁ : E → ℝ ∪ {∞}` and `φ₂ : E → ℝ`) is
lower semicontinuous. -/
lemma lowerSemicontinuous_objFun {φ₁ : E → EReal} {φ₂ : E → ℝ}
    (hbot : ∀ z, φ₁ z ≠ ⊥) (h₁ : LowerSemicontinuous φ₁) (h₂ : LowerSemicontinuous φ₂) :
    LowerSemicontinuous (objFun φ₁ φ₂) := by
  intro x a ha
  by_cases ha_bot : a = ⊥
  · subst ha_bot
    exact Eventually.of_forall fun z ↦ bot_lt_iff_ne_bot.2 (objFun_ne_bot (hbot z))
  have ha_top : a ≠ ⊤ := ne_top_of_lt ha
  have ha_coe : a = (a.toReal : EReal) := (EReal.coe_toReal ha_top ha_bot).symm
  have ha' : ((a.toReal - φ₂ x : ℝ) : EReal) < φ₁ x := by
    by_cases hfx_top : φ₁ x = ⊤
    · rw [hfx_top]; exact EReal.coe_lt_top _
    · have hfx_coe : φ₁ x = ((φ₁ x).toReal : EReal) := (EReal.coe_toReal hfx_top (hbot x)).symm
      rw [objFun_apply, hfx_coe, ha_coe, ← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff] at ha
      rw [hfx_coe, EReal.coe_lt_coe_iff]
      linarith
  obtain ⟨b, hb_lt, hb_fx⟩ := EReal.exists_between_coe_real ha'
  rw [EReal.coe_lt_coe_iff] at hb_lt
  set eps : ℝ := (b - (a.toReal - φ₂ x)) / 2
  have heps : 0 < eps := by dsimp [eps]; linarith
  have h1 : ∀ᶠ z in 𝓝 x, (b : EReal) < φ₁ z := h₁ x b hb_fx
  have h2 : ∀ᶠ z in 𝓝 x, φ₂ x - eps < φ₂ z := h₂ x (φ₂ x - eps) (by linarith)
  filter_upwards [h1, h2] with z hz1 hz2
  have hsum : a < ((b : ℝ) : EReal) + ((φ₂ x - eps : ℝ) : EReal) := by
    rw [ha_coe, ← EReal.coe_add, EReal.coe_lt_coe_iff]; dsimp [eps]; linarith
  exact hsum.trans (EReal.add_lt_add_of_lt_of_le hz1 (EReal.coe_le_coe_iff.2 hz2.le)
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _))

/-- `f : E → EReal` is `σ`-weakly convex around `xBar` if there exists a convex neighborhood `U`
of `xBar` on which `f (a • x + (1 - a) • y) ≤ a f x + (1 - a) f y + σ (a(1-a)/2) ‖x - y‖²`. -/
def IsWeaklyConvexAroundWith (σ : ℝ) (f : E → EReal) (xBar : E) : Prop :=
  ∃ U ∈ 𝓝 xBar, Convex ℝ U ∧
    ∀ x ∈ U, ∀ y ∈ U, ∀ a ∈ Icc (0 : ℝ) 1,
      f (a • x + (1 - a) • y) ≤
        ((a : EReal) * f x + ((1 - a : ℝ) : EReal) * f y) +
          ((σ * (a * (1 - a) / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal)

lemma isWeaklyConvexAroundWith_def (σ : ℝ) (f : E → EReal) (xBar : E) :
    IsWeaklyConvexAroundWith σ f xBar =
      (∃ U ∈ 𝓝 xBar, Convex ℝ U ∧
        ∀ x ∈ U, ∀ y ∈ U, ∀ a ∈ Icc (0 : ℝ) 1,
          f (a • x + (1 - a) • y) ≤
            ((a : EReal) * f x + ((1 - a : ℝ) : EReal) * f y) +
              ((σ * (a * (1 - a) / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal)) := (rfl)

@[simp] lemma isWeaklyConvexAroundWith_iff {σ : ℝ} {f : E → EReal} {xBar : E} :
    IsWeaklyConvexAroundWith σ f xBar ↔
      ∃ U ∈ 𝓝 xBar, Convex ℝ U ∧
        ∀ x ∈ U, ∀ y ∈ U, ∀ a ∈ Icc (0 : ℝ) 1,
          f (a • x + (1 - a) • y) ≤
            ((a : EReal) * f x + ((1 - a : ℝ) : EReal) * f y) +
              ((σ * (a * (1 - a) / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal) := (Iff.rfl)

/-- `f : E → EReal` is weakly convex around `xBar` if it is `σ`-weakly convex around `xBar`
for some `σ ≥ 0`. -/
def IsWeaklyConvexAround (f : E → EReal) (xBar : E) : Prop :=
  ∃ σ ≥ (0 : ℝ), IsWeaklyConvexAroundWith σ f xBar

lemma isWeaklyConvexAround_def (f : E → EReal) (xBar : E) :
    IsWeaklyConvexAround f xBar = ∃ σ ≥ (0 : ℝ), IsWeaklyConvexAroundWith σ f xBar := (rfl)

@[simp] lemma isWeaklyConvexAround_iff {f : E → EReal} {xBar : E} :
    IsWeaklyConvexAround f xBar ↔ ∃ σ ≥ (0 : ℝ), IsWeaklyConvexAroundWith σ f xBar := (Iff.rfl)

/-- `f : E → EReal` is `c`-primal lower regular (`c`-plr) at `xBar` (with radius `ε > 0`, local
lower semicontinuity, and `f ≠ ⊥` on `ball xBar ε`). -/
def IsPlrAtWith (c : ℝ) (f : E → EReal) (xBar : E) : Prop :=
  0 ≤ c ∧ ∃ ε > (0 : ℝ),
    (∀ z ∈ ball xBar ε, f z ≠ ⊥) ∧
    (∀ z ∈ ball xBar ε, LowerSemicontinuousAt f z) ∧
    ∀ x ∈ ball xBar ε, ∀ ζ ∈ VariationalAnalysis.innerErealClarkeSubdiff f x,
      ∀ y ∈ ball xBar ε,
        (((f x).toReal + ⟪ζ, y - x⟫_ℝ - c * (1 + ‖ζ‖) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ f y

lemma isPlrAtWith_def (c : ℝ) (f : E → EReal) (xBar : E) :
    IsPlrAtWith c f xBar =
      (0 ≤ c ∧ ∃ ε > (0 : ℝ),
        (∀ z ∈ ball xBar ε, f z ≠ ⊥) ∧
        (∀ z ∈ ball xBar ε, LowerSemicontinuousAt f z) ∧
        ∀ x ∈ ball xBar ε, ∀ ζ ∈ VariationalAnalysis.innerErealClarkeSubdiff f x,
          ∀ y ∈ ball xBar ε,
            (((f x).toReal + ⟪ζ, y - x⟫_ℝ - c * (1 + ‖ζ‖) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ f y) :=
  (rfl)

@[simp] lemma isPlrAtWith_iff {c : ℝ} {f : E → EReal} {xBar : E} :
    IsPlrAtWith c f xBar ↔
      0 ≤ c ∧ ∃ ε > (0 : ℝ),
        (∀ z ∈ ball xBar ε, f z ≠ ⊥) ∧
        (∀ z ∈ ball xBar ε, LowerSemicontinuousAt f z) ∧
        ∀ x ∈ ball xBar ε, ∀ ζ ∈ VariationalAnalysis.innerErealClarkeSubdiff f x,
          ∀ y ∈ ball xBar ε,
            (((f x).toReal + ⟪ζ, y - x⟫_ℝ - c * (1 + ‖ζ‖) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ f y :=
  (Iff.rfl)

/-- `f : E → EReal` is primal lower regular (plr) at `xBar` if it is `c`-plr at `xBar` for some
`c ≥ 0`. -/
def IsPlrAt (f : E → EReal) (xBar : E) : Prop :=
  ∃ c : ℝ, IsPlrAtWith c f xBar

lemma isPlrAt_def (f : E → EReal) (xBar : E) :
    IsPlrAt f xBar = ∃ c : ℝ, IsPlrAtWith c f xBar := (rfl)

@[simp] lemma isPlrAt_iff {f : E → EReal} {xBar : E} :
    IsPlrAt f xBar ↔ ∃ c : ℝ, IsPlrAtWith c f xBar := (Iff.rfl)

/-- `f : E → EReal` is plr on `O` if it is plr at every point of `O`. -/
def IsPlrOn (f : E → EReal) (O : Set E) : Prop :=
  ∀ x ∈ O, IsPlrAt f x

lemma isPlrOn_def (f : E → EReal) (O : Set E) :
    IsPlrOn f O = ∀ x ∈ O, IsPlrAt f x := (rfl)

@[simp] lemma isPlrOn_iff {f : E → EReal} {O : Set E} :
    IsPlrOn f O ↔ ∀ x ∈ O, IsPlrAt f x := (Iff.rfl)

/-- `f : E → EReal` is `c`-plr on `O` if `0 ≤ c`, `f ≠ ⊥` and `f` is lsc on `O`, and the
`c`-plr subgradient inequality holds uniformly for all `x, y ∈ O`. -/
def IsPlrOnWith (c : ℝ) (f : E → EReal) (O : Set E) : Prop :=
  0 ≤ c ∧ (∀ z ∈ O, f z ≠ ⊥) ∧ (∀ z ∈ O, LowerSemicontinuousAt f z) ∧
    ∀ x ∈ O, ∀ ζ ∈ VariationalAnalysis.innerErealClarkeSubdiff f x, ∀ y ∈ O,
      (((f x).toReal + ⟪ζ, y - x⟫_ℝ - c * (1 + ‖ζ‖) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ f y

lemma isPlrOnWith_def (c : ℝ) (f : E → EReal) (O : Set E) :
    IsPlrOnWith c f O =
      (0 ≤ c ∧ (∀ z ∈ O, f z ≠ ⊥) ∧ (∀ z ∈ O, LowerSemicontinuousAt f z) ∧
        ∀ x ∈ O, ∀ ζ ∈ VariationalAnalysis.innerErealClarkeSubdiff f x, ∀ y ∈ O,
          (((f x).toReal + ⟪ζ, y - x⟫_ℝ - c * (1 + ‖ζ‖) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ f y) :=
  (rfl)

@[simp] lemma isPlrOnWith_iff {c : ℝ} {f : E → EReal} {O : Set E} :
    IsPlrOnWith c f O ↔
      0 ≤ c ∧ (∀ z ∈ O, f z ≠ ⊥) ∧ (∀ z ∈ O, LowerSemicontinuousAt f z) ∧
        ∀ x ∈ O, ∀ ζ ∈ VariationalAnalysis.innerErealClarkeSubdiff f x, ∀ y ∈ O,
          (((f x).toReal + ⟪ζ, y - x⟫_ℝ - c * (1 + ‖ζ‖) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ f y :=
  (Iff.rfl)

lemma isPlrOnWith_ball_of_isPlrAtWith {c : ℝ} {f : E → EReal} {xBar : E}
    (h : IsPlrAtWith c f xBar) :
    ∃ ε > (0 : ℝ), IsPlrOnWith c f (ball xBar ε) := by
  rw [isPlrAtWith_iff] at h
  rcases h with ⟨hc, ε, hε, hbot, hlsc, hineq⟩
  exact ⟨ε, hε, isPlrOnWith_iff.2 ⟨hc, hbot, hlsc, hineq⟩⟩

lemma IsPlrOnWith.isPlrOn {c : ℝ} {f : E → EReal} {O : Set E} (hO : IsOpen O)
    (h : IsPlrOnWith c f O) : IsPlrOn f O := by
  intro x hx
  rw [isPlrOnWith_iff] at h
  rcases h with ⟨hc, hbot, hlsc, hineq⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hx)
  exact ⟨c, isPlrAtWith_iff.2 ⟨hc, ε, hε, fun z hz ↦ hbot z (hball hz),
    fun z hz ↦ hlsc z (hball hz),
    fun y₁ hy₁ ζ hζ y₂ hy₂ ↦ hineq y₁ (hball hy₁) ζ hζ y₂ (hball hy₂)⟩⟩

end ObjectiveAndGeometry

section SetValuedAndRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Graphical derivative `DF(x)(v)` of a single-valued mapping `F : E → E`. -/
def graphicalDerivSingle (F : E → E) (x v : E) : Set E :=
  VariationalAnalysis.graphicalDeriv (fun z ↦ {F z}) x (F x) v

lemma graphicalDerivSingle_def (F : E → E) (x v : E) :
    graphicalDerivSingle F x v =
      VariationalAnalysis.graphicalDeriv (fun z ↦ {F z}) x (F x) v := (rfl)

@[simp] lemma mem_graphicalDerivSingle_iff {F : E → E} {x v d : E} :
    d ∈ graphicalDerivSingle F x v ↔
      (v, d) ∈ posTangentConeAt (SetValuedMap.graph fun z ↦ {F z}) (x, F x) := (Iff.rfl)

/-- `DF` is `ρ`-lower-definite on `Ω` if `VariationalAnalysis.IsLowerDefinite (DF x) ρ` holds
for every `x ∈ Ω`. -/
def IsLowerDefiniteOn (F : E → E) (Ω : Set E) (ρ : ℝ) : Prop :=
  ∀ x ∈ Ω, VariationalAnalysis.IsLowerDefinite (graphicalDerivSingle F x) ρ

lemma isLowerDefiniteOn_def (F : E → E) (Ω : Set E) (ρ : ℝ) :
    IsLowerDefiniteOn F Ω ρ =
      ∀ x ∈ Ω, VariationalAnalysis.IsLowerDefinite (graphicalDerivSingle F x) ρ := (rfl)

@[simp] lemma isLowerDefiniteOn_iff {F : E → E} {Ω : Set E} {ρ : ℝ} :
    IsLowerDefiniteOn F Ω ρ ↔
      ∀ x ∈ Ω, VariationalAnalysis.IsLowerDefinite (graphicalDerivSingle F x) ρ := (Iff.rfl)

omit [InnerProductSpace ℝ E] in
/-- Strong metric subregularity of `F : E → Set E` at `(xBar, yBar)` with modulus `κ ≥ 0`. -/
def IsStronglyMetricallySubregularAtWith (F : E → Set E) (xBar yBar : E) (κ : ℝ) : Prop :=
  yBar ∈ F xBar ∧ 0 ≤ κ ∧ ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 yBar,
    ∀ x ∈ U, ∀ y ∈ F x ∩ V, ‖x - xBar‖ ≤ κ * ‖y - yBar‖

omit [InnerProductSpace ℝ E] in
lemma isStronglyMetricallySubregularAtWith_def (F : E → Set E) (xBar yBar : E) (κ : ℝ) :
    IsStronglyMetricallySubregularAtWith F xBar yBar κ =
      (yBar ∈ F xBar ∧ 0 ≤ κ ∧ ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 yBar,
        ∀ x ∈ U, ∀ y ∈ F x ∩ V, ‖x - xBar‖ ≤ κ * ‖y - yBar‖) := (rfl)

omit [InnerProductSpace ℝ E] in
@[simp] lemma isStronglyMetricallySubregularAtWith_iff
    {F : E → Set E} {xBar yBar : E} {κ : ℝ} :
    IsStronglyMetricallySubregularAtWith F xBar yBar κ ↔
      yBar ∈ F xBar ∧ 0 ≤ κ ∧ ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 yBar,
        ∀ x ∈ U, ∀ y ∈ F x ∩ V, ‖x - xBar‖ ≤ κ * ‖y - yBar‖ := (Iff.rfl)

omit [InnerProductSpace ℝ E] in
lemma isStronglyMetricallySubregularAtWith_to_variational
    {F : E → Set E} {xBar yBar : E} {κ : ℝ}
    (h : IsStronglyMetricallySubregularAtWith F xBar yBar κ) :
    VariationalAnalysis.IsStronglyMetricallySubregularAt F xBar yBar := by
  rw [isStronglyMetricallySubregularAtWith_iff] at h
  rcases h with ⟨hy, hκ, U, hU, V, hV, hbound⟩
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r₂, hr₂, hr₂V⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨hy, κ + 1, by positivity, min r₁ r₂, lt_min hr₁ hr₂, fun x y hxy hx hy' ↦ ?_⟩
  have hxU : x ∈ U := hr₁U (Metric.mem_ball.2 <| by
    rw [dist_eq_norm]; exact hx.trans_le (min_le_left _ _))
  have hyV : y ∈ V := hr₂V (Metric.mem_ball.2 <| by
    rw [dist_eq_norm]; exact hy'.trans_le (min_le_right _ _))
  exact (hbound x hxU y ⟨hxy, hyV⟩).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

omit [InnerProductSpace ℝ E] in
/-- Equivalent `U`-neighborhood formulation (`‖x - xBar‖ ≤ κ * ‖y - yBar‖` for all `y ∈ F x`,
when `0 < κ` is positive; cf. Donchev–Rockafellar p. 194 cited in `arXiv:2412.05952` §2.3). -/
lemma isStronglyMetricallySubregularAtWith_implies_forall_mem {F : E → Set E}
    {xBar yBar : E} {κ : ℝ} (hκ : 0 < κ)
    (h : IsStronglyMetricallySubregularAtWith F xBar yBar κ) :
    ∃ δ > (0 : ℝ), ∀ x ∈ ball xBar δ, ∀ y ∈ F x, ‖x - xBar‖ ≤ κ * ‖y - yBar‖ := by
  rw [isStronglyMetricallySubregularAtWith_iff] at h
  rcases h with ⟨_, _, U, hU, V, hV, hbound⟩
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r₂, hr₂, hr₂V⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨min r₁ (κ * r₂), lt_min hr₁ (mul_pos hκ hr₂), fun x hx y hy ↦ ?_⟩
  by_cases hyV : y ∈ V
  · exact hbound x (hr₁U (Metric.ball_subset_ball (min_le_left _ _) hx)) y ⟨hy, hyV⟩
  · have hge : r₂ ≤ ‖y - yBar‖ := by
      by_contra hlt
      push Not at hlt
      exact hyV (hr₂V (Metric.mem_ball.2 (by rwa [dist_eq_norm])))
    have hx_lt : ‖x - xBar‖ < κ * r₂ := by
      simpa [dist_eq_norm] using Metric.ball_subset_ball (min_le_right _ _) hx
    exact hx_lt.le.trans (mul_le_mul_of_nonneg_left hge hκ.le)

/-- Strong local monotonicity of `F : E → Set E` around `(xBar, yBar)` with modulus `ρ > 0`. -/
def IsStronglyLocallyMonotoneAtWith (F : E → Set E) (xBar yBar : E) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 yBar,
    ∀ x₁ y₁, y₁ ∈ F x₁ → x₁ ∈ U → y₁ ∈ V →
      ∀ x₂ y₂, y₂ ∈ F x₂ → x₂ ∈ U → y₂ ∈ V →
        ρ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪y₁ - y₂, x₁ - x₂⟫_ℝ

lemma isStronglyLocallyMonotoneAtWith_def (F : E → Set E) (xBar yBar : E) (ρ : ℝ) :
    IsStronglyLocallyMonotoneAtWith F xBar yBar ρ =
      (0 < ρ ∧ ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 yBar,
        ∀ x₁ y₁, y₁ ∈ F x₁ → x₁ ∈ U → y₁ ∈ V →
          ∀ x₂ y₂, y₂ ∈ F x₂ → x₂ ∈ U → y₂ ∈ V →
            ρ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪y₁ - y₂, x₁ - x₂⟫_ℝ) := (rfl)

@[simp] lemma isStronglyLocallyMonotoneAtWith_iff
    {F : E → Set E} {xBar yBar : E} {ρ : ℝ} :
    IsStronglyLocallyMonotoneAtWith F xBar yBar ρ ↔
      0 < ρ ∧ ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 yBar,
        ∀ x₁ y₁, y₁ ∈ F x₁ → x₁ ∈ U → y₁ ∈ V →
          ∀ x₂ y₂, y₂ ∈ F x₂ → x₂ ∈ U → y₂ ∈ V →
            ρ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪y₁ - y₂, x₁ - x₂⟫_ℝ := (Iff.rfl)

omit [InnerProductSpace ℝ E] in
/-- Local Lipschitz continuity on a set `Ω`. -/
def IsLocallyLipschitzOn {F : Type*} [NormedAddCommGroup F] (f : E → F) (Ω : Set E) : Prop :=
  ∀ x ∈ Ω, ∃ L : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith L f U

omit [InnerProductSpace ℝ E] in
lemma isLocallyLipschitzOn_def {F : Type*} [NormedAddCommGroup F] (f : E → F) (Ω : Set E) :
    IsLocallyLipschitzOn f Ω = ∀ x ∈ Ω, ∃ L : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith L f U := (rfl)

omit [InnerProductSpace ℝ E] in
@[simp] lemma isLocallyLipschitzOn_iff {F : Type*} [NormedAddCommGroup F] {f : E → F} {Ω : Set E} :
    IsLocallyLipschitzOn f Ω ↔ ∀ x ∈ Ω, ∃ L : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith L f U := (Iff.rfl)

omit [InnerProductSpace ℝ E] in
lemma isLocallyLipschitzOn_real_iff_forall {f : E → ℝ} {Ω : Set E} :
    IsLocallyLipschitzOn f Ω ↔ ∀ x ∈ Ω, VariationalAnalysis.IsLocallyLipschitzAt f x := by
  rw [isLocallyLipschitzOn_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨L, U, hU, hLip⟩ := h x hx
    exact ⟨(L : ℝ),
      VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2 ⟨U, hU, hLip⟩⟩
  · obtain ⟨K, hK⟩ := h x hx
    have hcoe : VariationalAnalysis.IsLocallyLipschitzWithAt ((K.toNNReal : ℝ≥0) : ℝ) f x := by
      rwa [Real.coe_toNNReal K hK.nonneg]
    obtain ⟨U, hU, hLip⟩ :=
      VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.1 hcoe
    exact ⟨K.toNNReal, U, hU, hLip⟩

omit [InnerProductSpace ℝ E] in
lemma IsLocallyLipschitzOn.mono {F : Type*} [NormedAddCommGroup F] {f : E → F} {U V : Set E}
    (hf : IsLocallyLipschitzOn f V) (hUV : U ⊆ V) : IsLocallyLipschitzOn f U := by
  rw [isLocallyLipschitzOn_iff] at hf ⊢
  exact fun x hx ↦ hf x (hUV hx)

omit [InnerProductSpace ℝ E] in
lemma IsLocallyLipschitzOn.continuousOn {F : Type*} [NormedAddCommGroup F] {f : E → F} {Ω : Set E}
    (hf : IsLocallyLipschitzOn f Ω) : ContinuousOn f Ω := fun x hx ↦ by
  rw [isLocallyLipschitzOn_iff] at hf
  obtain ⟨_, U, hU, hLip⟩ := hf x hx
  exact (hLip.continuousOn.continuousAt hU).continuousWithinAt

/-- `f : E → ℝ` belongs to `C^{1,+}` at `x` if `f` is differentiable on a neighborhood of `x`
and `gradient f` is locally Lipschitz at `x`. -/
def IsC1PlusAt [CompleteSpace E] (f : E → ℝ) (x : E) : Prop :=
  (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧
    ∃ L : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith L (fun y ↦ gradient f y) U

lemma isC1PlusAt_def [CompleteSpace E] (f : E → ℝ) (x : E) :
    IsC1PlusAt f x =
      ((∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧
        ∃ L : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith L (fun y ↦ gradient f y) U) := (rfl)

@[simp] lemma isC1PlusAt_iff [CompleteSpace E] {f : E → ℝ} {x : E} :
    IsC1PlusAt f x ↔
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧
        ∃ L : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith L (fun y ↦ gradient f y) U := (Iff.rfl)

/-- `f : E → ℝ` belongs to `C^{1,+}` on `O` if `IsC1PlusAt f x` for all `x ∈ O`. -/
def IsC1PlusOn [CompleteSpace E] (f : E → ℝ) (O : Set E) : Prop :=
  ∀ x ∈ O, IsC1PlusAt f x

lemma isC1PlusOn_def [CompleteSpace E] (f : E → ℝ) (O : Set E) :
    IsC1PlusOn f O = ∀ x ∈ O, IsC1PlusAt f x := (rfl)

@[simp] lemma isC1PlusOn_iff [CompleteSpace E] {f : E → ℝ} {O : Set E} :
    IsC1PlusOn f O ↔ ∀ x ∈ O, IsC1PlusAt f x := (Iff.rfl)

/-- Clarke subdifferential `∂f` of `f : E → ℝ` is conservative on an open set `Ω` if for every
closed AC loop `γ : [0, 1] → Ω`, `∫ t in 0..1, (clarkeDirDeriv f (γ t) (deriv γ t)).toReal = 0`. -/
def IsClarkeConservativeOn (f : E → ℝ) (Ω : Set E) : Prop :=
  ∀ γ : ℝ → E, ODE.IsAbsolutelyContinuousOn γ 0 1 → (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω) →
    γ 0 = γ 1 →
      ∫ t in (0 : ℝ)..1,
        (VariationalAnalysis.clarkeDirDeriv f (γ t) (deriv γ t)).toReal = 0

lemma isClarkeConservativeOn_def (f : E → ℝ) (Ω : Set E) :
    IsClarkeConservativeOn f Ω =
      (∀ γ : ℝ → E, ODE.IsAbsolutelyContinuousOn γ 0 1 → (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω) →
        γ 0 = γ 1 →
          ∫ t in (0 : ℝ)..1,
            (VariationalAnalysis.clarkeDirDeriv f (γ t) (deriv γ t)).toReal = 0) := (rfl)

@[simp] lemma isClarkeConservativeOn_iff {f : E → ℝ} {Ω : Set E} :
    IsClarkeConservativeOn f Ω ↔
      ∀ γ : ℝ → E, ODE.IsAbsolutelyContinuousOn γ 0 1 → (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω) →
        γ 0 = γ 1 →
          ∫ t in (0 : ℝ)..1,
            (VariationalAnalysis.clarkeDirDeriv f (γ t) (deriv γ t)).toReal = 0 := (Iff.rfl)

/-- Global conservativity of `∂f` (`IsClarkeConservativeOn f Set.univ`). -/
def IsClarkeConservative (f : E → ℝ) : Prop :=
  IsClarkeConservativeOn f Set.univ

lemma isClarkeConservative_def (f : E → ℝ) :
    IsClarkeConservative f = IsClarkeConservativeOn f Set.univ := (rfl)

@[simp] lemma isClarkeConservative_iff {f : E → ℝ} :
    IsClarkeConservative f ↔ IsClarkeConservativeOn f Set.univ := (Iff.rfl)

end SetValuedAndRegularity

section DynamicalSystemAndAsymptotics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Standing assumptions `x₀ ∈ dom φ`, open set `Ω`, lower semicontinuity / extended-real codomain,
and `(H1)`–`(H3)` (`arXiv:2412.05952`, Section 3). -/
def StandingAssumptions (φ₁ : E → EReal) (φ₂ : E → ℝ) (F : E → E)
    (x₀ : E) (Ω : Set E) : Prop :=
  (∀ z, φ₁ z ≠ ⊥) ∧ LowerSemicontinuous φ₁ ∧ LowerSemicontinuous φ₂ ∧
    objFun φ₁ φ₂ x₀ ≠ ⊤ ∧ IsOpen Ω ∧
    {x : E | objFun φ₁ φ₂ x ≤ objFun φ₁ φ₂ x₀} ⊆ Ω ∧
    IsPlrOn φ₁ Ω ∧ IsLocallyLipschitzOn φ₂ Ω ∧ IsLocallyLipschitzOn F Ω

lemma standingAssumptions_def (φ₁ : E → EReal) (φ₂ : E → ℝ) (F : E → E)
    (x₀ : E) (Ω : Set E) :
    StandingAssumptions φ₁ φ₂ F x₀ Ω =
      ((∀ z, φ₁ z ≠ ⊥) ∧ LowerSemicontinuous φ₁ ∧ LowerSemicontinuous φ₂ ∧
        objFun φ₁ φ₂ x₀ ≠ ⊤ ∧ IsOpen Ω ∧
        {x : E | objFun φ₁ φ₂ x ≤ objFun φ₁ φ₂ x₀} ⊆ Ω ∧
        IsPlrOn φ₁ Ω ∧ IsLocallyLipschitzOn φ₂ Ω ∧ IsLocallyLipschitzOn F Ω) := (rfl)

@[simp] lemma standingAssumptions_iff {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} :
    StandingAssumptions φ₁ φ₂ F x₀ Ω ↔
      (∀ z, φ₁ z ≠ ⊥) ∧ LowerSemicontinuous φ₁ ∧ LowerSemicontinuous φ₂ ∧
        objFun φ₁ φ₂ x₀ ≠ ⊤ ∧ IsOpen Ω ∧
        {x : E | objFun φ₁ φ₂ x ≤ objFun φ₁ φ₂ x₀} ⊆ Ω ∧
        IsPlrOn φ₁ Ω ∧ IsLocallyLipschitzOn φ₂ Ω ∧ IsLocallyLipschitzOn F Ω := (Iff.rfl)

lemma StandingAssumptions.ne_bot {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} (h : StandingAssumptions φ₁ φ₂ F x₀ Ω) : ∀ z, φ₁ z ≠ ⊥ := h.1

lemma StandingAssumptions.lsc₁ {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} (h : StandingAssumptions φ₁ φ₂ F x₀ Ω) : LowerSemicontinuous φ₁ :=
  h.2.1

lemma StandingAssumptions.lsc₂ {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} (h : StandingAssumptions φ₁ φ₂ F x₀ Ω) : LowerSemicontinuous φ₂ :=
  h.2.2.1

lemma StandingAssumptions.lsc_objFun {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} (h : StandingAssumptions φ₁ φ₂ F x₀ Ω) :
    LowerSemicontinuous (objFun φ₁ φ₂) :=
  lowerSemicontinuous_objFun h.ne_bot h.lsc₁ h.lsc₂

lemma StandingAssumptions.dom_x₀ {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} (h : StandingAssumptions φ₁ φ₂ F x₀ Ω) : objFun φ₁ φ₂ x₀ ≠ ⊤ :=
  h.2.2.2.1

lemma StandingAssumptions.isOpen_Ω {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} (h : StandingAssumptions φ₁ φ₂ F x₀ Ω) : IsOpen Ω := h.2.2.2.2.1

lemma StandingAssumptions.h1 {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} (h : StandingAssumptions φ₁ φ₂ F x₀ Ω) :
    {x : E | objFun φ₁ φ₂ x ≤ objFun φ₁ φ₂ x₀} ⊆ Ω := h.2.2.2.2.2.1

lemma StandingAssumptions.x₀_mem {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} (h : StandingAssumptions φ₁ φ₂ F x₀ Ω) : x₀ ∈ Ω :=
  h.h1 (le_refl (objFun φ₁ φ₂ x₀))

lemma StandingAssumptions.plr₁ {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} (h : StandingAssumptions φ₁ φ₂ F x₀ Ω) : IsPlrOn φ₁ Ω :=
  h.2.2.2.2.2.2.1

lemma StandingAssumptions.lip₂ {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} (h : StandingAssumptions φ₁ φ₂ F x₀ Ω) : IsLocallyLipschitzOn φ₂ Ω :=
  h.2.2.2.2.2.2.2.1

lemma StandingAssumptions.lipF {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} (h : StandingAssumptions φ₁ φ₂ F x₀ Ω) : IsLocallyLipschitzOn F Ω :=
  h.2.2.2.2.2.2.2.2

/-- A curve `x : ℝ → E` is a solution of the Newton-like dynamical system `(3.1)` starting at `x₀`
(`arXiv:2412.05952`, Definition in §3). -/
def IsNewtonSolution (φ₁ : E → EReal) (φ₂ : E → ℝ) (F : E → E) (x₀ : E) (x : ℝ → E) : Prop :=
  x 0 = x₀ ∧ (∀ b ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn x 0 b) ∧
    ∃ v w : ℝ → E,
      (∀ b ≥ (0 : ℝ), MemLp v 2 (volume.restrict (Icc 0 b)) ∧
        MemLp w 2 (volume.restrict (Icc 0 b))) ∧
      (∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
        v t ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x t) ∧
        w t ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (x t) ∧
        -(v t + w t) ∈ graphicalDerivSingle F (x t) (deriv x t))

lemma isNewtonSolution_def (φ₁ : E → EReal) (φ₂ : E → ℝ) (F : E → E) (x₀ : E) (x : ℝ → E) :
    IsNewtonSolution φ₁ φ₂ F x₀ x =
      (x 0 = x₀ ∧ (∀ b ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn x 0 b) ∧
        ∃ v w : ℝ → E,
          (∀ b ≥ (0 : ℝ), MemLp v 2 (volume.restrict (Icc 0 b)) ∧
            MemLp w 2 (volume.restrict (Icc 0 b))) ∧
          (∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
            v t ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x t) ∧
            w t ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (x t) ∧
            -(v t + w t) ∈ graphicalDerivSingle F (x t) (deriv x t))) := (rfl)

@[simp] lemma isNewtonSolution_iff {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {x : ℝ → E} :
    IsNewtonSolution φ₁ φ₂ F x₀ x ↔
      x 0 = x₀ ∧ (∀ b ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn x 0 b) ∧
        ∃ v w : ℝ → E,
          (∀ b ≥ (0 : ℝ), MemLp v 2 (volume.restrict (Icc 0 b)) ∧
            MemLp w 2 (volume.restrict (Icc 0 b))) ∧
          (∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
            v t ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x t) ∧
            w t ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (x t) ∧
            -(v t + w t) ∈ graphicalDerivSingle F (x t) (deriv x t)) := (Iff.rfl)

/-- A solution `x` is `ρ`-energetic if `ρ > 0`, `ẋ ∈ L²_loc`, and the energy
`t ↦ ρ ∫₀ᵗ ‖ẋ(τ)‖² dτ + φ(x(t))` is nonincreasing on `[0, ∞)`. -/
def IsEnergeticWith (φ₁ : E → EReal) (φ₂ : E → ℝ) (F : E → E) (x₀ : E) (ρ : ℝ)
    (x : ℝ → E) : Prop :=
  IsNewtonSolution φ₁ φ₂ F x₀ x ∧ 0 < ρ ∧
    (∀ b ≥ (0 : ℝ), MemLp (deriv x) 2 (volume.restrict (Icc 0 b))) ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      ((ρ * ∫ τ in s..t, ‖deriv x τ‖ ^ 2 : ℝ) : EReal) + objFun φ₁ φ₂ (x t) ≤
        objFun φ₁ φ₂ (x s)

lemma isEnergeticWith_def (φ₁ : E → EReal) (φ₂ : E → ℝ) (F : E → E) (x₀ : E) (ρ : ℝ)
    (x : ℝ → E) :
    IsEnergeticWith φ₁ φ₂ F x₀ ρ x =
      (IsNewtonSolution φ₁ φ₂ F x₀ x ∧ 0 < ρ ∧
        (∀ b ≥ (0 : ℝ), MemLp (deriv x) 2 (volume.restrict (Icc 0 b))) ∧
        ∀ s t : ℝ, 0 ≤ s → s ≤ t →
          ((ρ * ∫ τ in s..t, ‖deriv x τ‖ ^ 2 : ℝ) : EReal) + objFun φ₁ φ₂ (x t) ≤
            objFun φ₁ φ₂ (x s)) := (rfl)

@[simp] lemma isEnergeticWith_iff {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {ρ : ℝ} {x : ℝ → E} :
    IsEnergeticWith φ₁ φ₂ F x₀ ρ x ↔
      IsNewtonSolution φ₁ φ₂ F x₀ x ∧ 0 < ρ ∧
        (∀ b ≥ (0 : ℝ), MemLp (deriv x) 2 (volume.restrict (Icc 0 b))) ∧
        ∀ s t : ℝ, 0 ≤ s → s ≤ t →
          ((ρ * ∫ τ in s..t, ‖deriv x τ‖ ^ 2 : ℝ) : EReal) + objFun φ₁ φ₂ (x t) ≤
            objFun φ₁ φ₂ (x s) := (Iff.rfl)

/-- An energetic solution is a `ρ`-energetic solution for some `ρ > 0`. -/
def IsEnergetic (φ₁ : E → EReal) (φ₂ : E → ℝ) (F : E → E) (x₀ : E) (x : ℝ → E) : Prop :=
  ∃ ρ : ℝ, IsEnergeticWith φ₁ φ₂ F x₀ ρ x

lemma isEnergetic_def (φ₁ : E → EReal) (φ₂ : E → ℝ) (F : E → E) (x₀ : E) (x : ℝ → E) :
    IsEnergetic φ₁ φ₂ F x₀ x = ∃ ρ : ℝ, IsEnergeticWith φ₁ φ₂ F x₀ ρ x := (rfl)

@[simp] lemma isEnergetic_iff {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {x : ℝ → E} :
    IsEnergetic φ₁ φ₂ F x₀ x ↔ ∃ ρ : ℝ, IsEnergeticWith φ₁ φ₂ F x₀ ρ x := (Iff.rfl)

lemma IsEnergeticWith.isEnergetic {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {ρ : ℝ} {x : ℝ → E} (h : IsEnergeticWith φ₁ φ₂ F x₀ ρ x) :
    IsEnergetic φ₁ φ₂ F x₀ x := ⟨ρ, h⟩

lemma IsEnergeticWith.intervalIntegrable_norm_deriv_sq
    {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E} {x₀ : E} {ρ : ℝ} {x : ℝ → E}
    (h : IsEnergeticWith φ₁ φ₂ F x₀ ρ x) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun τ ↦ ‖deriv x τ‖ ^ 2) volume s t := by
  have hLp : MemLp (deriv x) 2 (volume.restrict (Icc 0 t)) := h.2.2.1 t (hs.trans hst)
  have hint : Integrable (fun τ ↦ ‖deriv x τ‖ ^ 2) (volume.restrict (Icc 0 t)) :=
    (hLp.integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (Eventually.of_forall fun τ ↦ by simp)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  exact IntegrableOn.mono_set hint (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs))

lemma IsEnergeticWith.objFun_le_init {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {ρ : ℝ} {x : ℝ → E} (h : IsEnergeticWith φ₁ φ₂ F x₀ ρ x)
    {t : ℝ} (ht : 0 ≤ t) :
    objFun φ₁ φ₂ (x t) ≤ objFun φ₁ φ₂ x₀ := by
  have h0 := h.2.2.2 0 t le_rfl ht
  rw [h.1.1] at h0
  have hnn : 0 ≤ ρ * ∫ τ in (0 : ℝ)..t, ‖deriv x τ‖ ^ 2 :=
    mul_nonneg h.2.1.le (intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _)
  have hle : objFun φ₁ φ₂ (x t) ≤
      ((ρ * ∫ τ in (0 : ℝ)..t, ‖deriv x τ‖ ^ 2 : ℝ) : EReal) + objFun φ₁ φ₂ (x t) :=
    le_add_of_nonneg_left (EReal.coe_nonneg.2 hnn)
  exact hle.trans h0

lemma IsEnergeticWith.mem_Ω {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {ρ : ℝ} {x : ℝ → E}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (h : IsEnergeticWith φ₁ φ₂ F x₀ ρ x) {t : ℝ} (ht : 0 ≤ t) : x t ∈ Ω :=
  hstand.h1 (h.objFun_le_init ht)

lemma IsEnergeticWith.objFun_ne_top {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {ρ : ℝ} {x : ℝ → E} (h : IsEnergeticWith φ₁ φ₂ F x₀ ρ x)
    (htop : objFun φ₁ φ₂ x₀ ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) :
    objFun φ₁ φ₂ (x t) ≠ ⊤ :=
  ne_top_of_le_ne_top htop (h.objFun_le_init ht)

lemma IsEnergeticWith.integral_le_sub_toReal {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {ρ : ℝ} {x : ℝ → E} (h : IsEnergeticWith φ₁ φ₂ F x₀ ρ x)
    (hbot : ∀ z, φ₁ z ≠ ⊥) (htop : objFun φ₁ φ₂ x₀ ≠ ⊤)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ρ * ∫ τ in s..t, ‖deriv x τ‖ ^ 2 ≤
      (objFun φ₁ φ₂ (x s)).toReal - (objFun φ₁ φ₂ (x t)).toReal := by
  have hs_top := h.objFun_ne_top htop hs
  have ht_top := h.objFun_ne_top htop (hs.trans hst)
  have hs_bot : objFun φ₁ φ₂ (x s) ≠ ⊥ := objFun_ne_bot (hbot (x s))
  have ht_bot : objFun φ₁ φ₂ (x t) ≠ ⊥ := objFun_ne_bot (hbot (x t))
  have hineq := h.2.2.2 s t hs hst
  conv_lhs at hineq => rw [← EReal.coe_toReal ht_top ht_bot]
  conv_rhs at hineq => rw [← EReal.coe_toReal hs_top hs_bot]
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
  linarith

/-- Set `𝒮` of stationary points of problem `(1.1)`: points `x*` where `0 ∈ ∂φ₁(x*) + ∂φ₂(x*)`. -/
def StationaryPoints (φ₁ : E → EReal) (φ₂ : E → ℝ) : Set E :=
  {xStar : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ xStar,
    ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ xStar, v₁ + v₂ = 0}

lemma stationaryPoints_def (φ₁ : E → EReal) (φ₂ : E → ℝ) :
    StationaryPoints φ₁ φ₂ =
      {xStar : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ xStar,
        ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ xStar, v₁ + v₂ = 0} := (rfl)

@[simp] lemma mem_stationaryPoints_iff {φ₁ : E → EReal} {φ₂ : E → ℝ} {xStar : E} :
    xStar ∈ StationaryPoints φ₁ φ₂ ↔
      ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ xStar,
        ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ xStar, v₁ + v₂ = 0 := (Iff.rfl)

/-- Accumulation point set (`ω`-limit set) `ω(x)` of a trajectory `x : ℝ → E`. -/
def omegaLimitSet (x : ℝ → E) : Set E :=
  {z : E | ∃ t : ℕ → ℝ, (∀ n, 0 ≤ t n) ∧
    Tendsto t atTop atTop ∧ Tendsto (fun n ↦ x (t n)) atTop (𝓝 z)}

omit [InnerProductSpace ℝ E] in
lemma omegaLimitSet_def (x : ℝ → E) :
    omegaLimitSet x =
      {z : E | ∃ t : ℕ → ℝ, (∀ n, 0 ≤ t n) ∧
        Tendsto t atTop atTop ∧ Tendsto (fun n ↦ x (t n)) atTop (𝓝 z)} := (rfl)

omit [InnerProductSpace ℝ E] in
@[simp] lemma mem_omegaLimitSet_iff {x : ℝ → E} {z : E} :
    z ∈ omegaLimitSet x ↔
      ∃ t : ℕ → ℝ, (∀ n, 0 ≤ t n) ∧
        Tendsto t atTop atTop ∧ Tendsto (fun n ↦ x (t n)) atTop (𝓝 z) := (Iff.rfl)

/-- Structured Kurdyka–Łojasiewicz property of `(φ₁, φ₂)` at `xStar` with radius `η > 0` and
desingularizing function `ψ : [0, η] → [0, ∞)` (`arXiv:2412.05952`, §4.2). -/
def IsStructuredKLWith (φ₁ : E → EReal) (φ₂ : E → ℝ) (xStar : E)
    (η : ℝ) (ψ : ℝ → ℝ) : Prop :=
  (∀ z, φ₁ z ≠ ⊥) ∧ objFun φ₁ φ₂ xStar ≠ ⊤ ∧
    0 < η ∧ ψ 0 = 0 ∧ (∀ t ∈ Icc (0 : ℝ) η, 0 ≤ ψ t) ∧
    ContinuousOn ψ (Icc 0 η) ∧ ConcaveOn ℝ (Icc 0 η) ψ ∧
    ContDiffOn ℝ 1 ψ (Ioo 0 η) ∧ (∀ t ∈ Ioo 0 η, 0 < deriv ψ t) ∧
    ∀ x ∈ ball xStar η,
      objFun φ₁ φ₂ x ≠ ⊤ →
      (objFun φ₁ φ₂ xStar).toReal < (objFun φ₁ φ₂ x).toReal →
      (objFun φ₁ φ₂ x).toReal < (objFun φ₁ φ₂ xStar).toReal + η →
        1 ≤ deriv ψ ((objFun φ₁ φ₂ x).toReal - (objFun φ₁ φ₂ xStar).toReal) *
          Metric.infDist (0 : E)
            {v : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ x,
              ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ x, v = v₁ + v₂}

lemma isStructuredKLWith_def (φ₁ : E → EReal) (φ₂ : E → ℝ) (xStar : E)
    (η : ℝ) (ψ : ℝ → ℝ) :
    IsStructuredKLWith φ₁ φ₂ xStar η ψ =
      ((∀ z, φ₁ z ≠ ⊥) ∧ objFun φ₁ φ₂ xStar ≠ ⊤ ∧
        0 < η ∧ ψ 0 = 0 ∧ (∀ t ∈ Icc (0 : ℝ) η, 0 ≤ ψ t) ∧
        ContinuousOn ψ (Icc 0 η) ∧ ConcaveOn ℝ (Icc 0 η) ψ ∧
        ContDiffOn ℝ 1 ψ (Ioo 0 η) ∧ (∀ t ∈ Ioo 0 η, 0 < deriv ψ t) ∧
        ∀ x ∈ ball xStar η,
          objFun φ₁ φ₂ x ≠ ⊤ →
          (objFun φ₁ φ₂ xStar).toReal < (objFun φ₁ φ₂ x).toReal →
          (objFun φ₁ φ₂ x).toReal < (objFun φ₁ φ₂ xStar).toReal + η →
            1 ≤ deriv ψ ((objFun φ₁ φ₂ x).toReal - (objFun φ₁ φ₂ xStar).toReal) *
              Metric.infDist (0 : E)
                {v : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ x,
                  ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ x, v = v₁ + v₂}) := (rfl)

@[simp] lemma isStructuredKLWith_iff {φ₁ : E → EReal} {φ₂ : E → ℝ} {xStar : E}
    {η : ℝ} {ψ : ℝ → ℝ} :
    IsStructuredKLWith φ₁ φ₂ xStar η ψ ↔
      (∀ z, φ₁ z ≠ ⊥) ∧ objFun φ₁ φ₂ xStar ≠ ⊤ ∧
        0 < η ∧ ψ 0 = 0 ∧ (∀ t ∈ Icc (0 : ℝ) η, 0 ≤ ψ t) ∧
        ContinuousOn ψ (Icc 0 η) ∧ ConcaveOn ℝ (Icc 0 η) ψ ∧
        ContDiffOn ℝ 1 ψ (Ioo 0 η) ∧ (∀ t ∈ Ioo 0 η, 0 < deriv ψ t) ∧
        ∀ x ∈ ball xStar η,
          objFun φ₁ φ₂ x ≠ ⊤ →
          (objFun φ₁ φ₂ xStar).toReal < (objFun φ₁ φ₂ x).toReal →
          (objFun φ₁ φ₂ x).toReal < (objFun φ₁ φ₂ xStar).toReal + η →
            1 ≤ deriv ψ ((objFun φ₁ φ₂ x).toReal - (objFun φ₁ φ₂ xStar).toReal) *
              Metric.infDist (0 : E)
                {v : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ x,
                  ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ x, v = v₁ + v₂} := (Iff.rfl)

lemma IsStructuredKLWith.isDesingularizingOn {φ₁ : E → EReal} {φ₂ : E → ℝ} {xStar : E}
    {η : ℝ} {ψ : ℝ → ℝ} (h : IsStructuredKLWith φ₁ φ₂ xStar η ψ) :
    TauCeti.IsDesingularizingOn η ψ := by
  rw [TauCeti.isDesingularizingOn_iff]
  refine ⟨h.2.2.1, h.2.2.2.1, ContinuousOn.mono h.2.2.2.2.2.1 Ico_subset_Icc_self,
    ConcaveOn.subset h.2.2.2.2.2.2.1 Ico_subset_Icc_self (convex_Ico 0 η), fun r hr ↦ ?_⟩
  exact ⟨h.2.2.2.2.2.2.2.1.differentiableOn (by simp) r hr |>.differentiableAt
    (isOpen_Ioo.mem_nhds hr), h.2.2.2.2.2.2.2.2.1 r hr⟩

lemma IsStructuredKLWith.kl_ineq {φ₁ : E → EReal} {φ₂ : E → ℝ} {xStar : E}
    {η : ℝ} {ψ : ℝ → ℝ} (h : IsStructuredKLWith φ₁ φ₂ xStar η ψ)
    {x : E} (hx : x ∈ ball xStar η) (htop : objFun φ₁ φ₂ x ≠ ⊤)
    (hlt : (objFun φ₁ φ₂ xStar).toReal < (objFun φ₁ φ₂ x).toReal)
    (hub : (objFun φ₁ φ₂ x).toReal < (objFun φ₁ φ₂ xStar).toReal + η) :
    1 ≤ deriv ψ ((objFun φ₁ φ₂ x).toReal - (objFun φ₁ φ₂ xStar).toReal) *
      Metric.infDist (0 : E)
        {v : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ x,
          ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ x, v = v₁ + v₂} :=
  h.2.2.2.2.2.2.2.2.2 x hx htop hlt hub

lemma IsStructuredKLWith.one_le_deriv_mul_norm {φ₁ : E → EReal} {φ₂ : E → ℝ} {xStar : E}
    {η : ℝ} {ψ : ℝ → ℝ} (h : IsStructuredKLWith φ₁ φ₂ xStar η ψ)
    {x v₁ v₂ : E} (hx : x ∈ ball xStar η) (htop : objFun φ₁ φ₂ x ≠ ⊤)
    (hlt : (objFun φ₁ φ₂ xStar).toReal < (objFun φ₁ φ₂ x).toReal)
    (hub : (objFun φ₁ φ₂ x).toReal < (objFun φ₁ φ₂ xStar).toReal + η)
    (hv₁ : v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ x)
    (hv₂ : v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ x) :
    1 ≤ deriv ψ ((objFun φ₁ φ₂ x).toReal - (objFun φ₁ φ₂ xStar).toReal) * ‖v₁ + v₂‖ := by
  have hineq := h.kl_ineq hx htop hlt hub
  have hmem : v₁ + v₂ ∈
      {v : E | ∃ a ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ x,
        ∃ b ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ x, v = a + b} :=
    ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  have hdist : Metric.infDist (0 : E)
      {v : E | ∃ a ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ x,
        ∃ b ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ x, v = a + b} ≤ ‖v₁ + v₂‖ :=
    (Metric.infDist_le_dist_of_mem hmem).trans_eq (dist_zero_left _)
  have hderiv_pos : 0 < deriv ψ ((objFun φ₁ φ₂ x).toReal - (objFun φ₁ φ₂ xStar).toReal) :=
    h.2.2.2.2.2.2.2.2.1 _ ⟨by linarith, by linarith⟩
  exact hineq.trans (mul_le_mul_of_nonneg_left hdist hderiv_pos.le)

/-- `(φ₁, φ₂)` satisfies the structured Kurdyka–Łojasiewicz property at `xStar`. -/
def IsStructuredKL (φ₁ : E → EReal) (φ₂ : E → ℝ) (xStar : E) : Prop :=
  ∃ η ψ, IsStructuredKLWith φ₁ φ₂ xStar η ψ

lemma isStructuredKL_def (φ₁ : E → EReal) (φ₂ : E → ℝ) (xStar : E) :
    IsStructuredKL φ₁ φ₂ xStar = ∃ η ψ, IsStructuredKLWith φ₁ φ₂ xStar η ψ := (rfl)

@[simp] lemma isStructuredKL_iff {φ₁ : E → EReal} {φ₂ : E → ℝ} {xStar : E} :
    IsStructuredKL φ₁ φ₂ xStar ↔ ∃ η ψ, IsStructuredKLWith φ₁ φ₂ xStar η ψ := (Iff.rfl)

end DynamicalSystemAndAsymptotics

end Papers.arxiv_2412_05952
