module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim K. Weinstein and Steven M. LaValle, "Equivalent Environments and Covering Spaces for Robots",
arXiv:2402.18323 (v1), https://arxiv.org/abs/2402.18323. Original paper copyright (c) 2024 Vadim K.
Weinstein and Steven M. LaValle, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2402.18323/README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.MetricSpace.Kuratowski
public import PaperLib.SetTheory.Descriptive.ShiftTailEquivalence
public import Papers.arxiv_2402_18323.EnvironmentDefs

import Mathlib.Topology.Covering.AddCircle

/-!
# Local Metric and Topological Uniformity, Polish Metric Codes, and Metric Covering Maps

Formalizes neighborhood functions $\xi : X \to O(X)$, geometry-based invariants (`sec:Revisiting`),
wall-following and graph-exploration uniformity (`ex:WallFollowing`, `ex:GraphExplo`), truncated
metrics, Polish metric codes (`Closeds ℓ^∞(ℕ, ℝ)`), and metric covering maps (`arXiv:2402.18323v1`,
L1911–1921, 1972–2019, 2066–2086) under standard Lean axioms.

## Formalization notes
- `ex:WallFollowing`: unscaled ball isometries force $X$ discrete; $r^{-1}$-scaling holds on
  $\mathbb{R}$ and $S^1$.
- `ex:GraphExplo`: omitting $x \in O_1$ fails on `ThreeStar`; requiring $x \in O_1$ holds.
-/

public section
open Filter Set TopologicalSpace
open scoped lp ENNReal Topology
namespace Papers.arxiv_2402_18323

/-! ### 1. Neighborhood functions and geometry-based invariants -/
section GeometryInvariants
/-- A neighborhood function $\xi : X \to O(X)$ assigning an open neighborhood $\xi(x) \ni x$. -/
@[ext] structure NeighborhoodFn (X : Type*) [TopologicalSpace X] where
  /-- Assigned open neighborhood $\xi(x) \subseteq X$ at $x$. -/
  toFun : X → Set X
  /-- Each $\xi(x)$ is open in $X$. -/
  isOpen_toFun : ∀ x : X, IsOpen (toFun x)
  /-- Each point belongs to its neighborhood: $x \in \xi(x)$. -/
  mem_self : ∀ x : X, x ∈ toFun x
namespace NeighborhoodFn
variable {X : Type*} [TopologicalSpace X]
/-- Coerce a neighborhood function to its underlying map `X → Set X`. -/
instance instCoeFun : CoeFun (NeighborhoodFn X) (fun _ ↦ X → Set X) where coe := toFun
@[simp] theorem isOpen_apply (ξ : NeighborhoodFn X) (x : X) : IsOpen (ξ x) := ξ.isOpen_toFun x
@[simp] theorem mem_apply (ξ : NeighborhoodFn X) (x : X) : x ∈ ξ x := ξ.mem_self x
end NeighborhoodFn

/-- `g : P → Y` is invariant under `iso` if `g a ≠ g b` implies `¬ iso a b`. -/
def IsMetricInvariant {P Y : Type*} (iso : P → P → Prop) (g : P → Y) : Prop :=
  ∀ a b : P, g a ≠ g b → ¬ iso a b
theorem isMetricInvariant_def {P Y : Type*} (iso : P → P → Prop) (g : P → Y) :
    IsMetricInvariant iso g = ∀ a b : P, g a ≠ g b → ¬ iso a b := by rfl
theorem isMetricInvariant_iff {P Y : Type*} {iso : P → P → Prop} {g : P → Y} :
    IsMetricInvariant iso g ↔ ∀ a b : P, iso a b → g a = g b :=
  isMetricInvariant_def iso g ▸
    ⟨fun h _ _ hab ↦ by_contra (h _ _ · hab), fun h _ _ hne hab ↦ hne (h _ _ hab)⟩
/-- Extract `g a = g b` from `IsMetricInvariant iso g` and `iso a b`. -/
theorem IsMetricInvariant.eq_of_iso {P Y : Type*} {iso : P → P → Prop} {g : P → Y}
    (hg : IsMetricInvariant iso g) {a b : P} (hab : iso a b) : g a = g b :=
  (isMetricInvariant_iff.1 hg) a b hab

/-- `h : X → Y` is a topological invariant of `ξ` if `ξ x ≃ₜ ξ x'` implies `h x = h x'`. -/
def IsTopologicalInvariant {X Y : Type*} [TopologicalSpace X] (ξ : NeighborhoodFn X)
    (h : X → Y) : Prop := ∀ x x' : X, Nonempty (ξ x ≃ₜ ξ x') → h x = h x'
theorem isTopologicalInvariant_def {X Y : Type*} [TopologicalSpace X] (ξ : NeighborhoodFn X)
    (h : X → Y) : IsTopologicalInvariant ξ h = ∀ x x' : X, Nonempty (ξ x ≃ₜ ξ x') → h x = h x' :=
  by rfl
/-- Extract `h x = h x'` from `IsTopologicalInvariant ξ h` and `ξ x ≃ₜ ξ x'`. -/
theorem IsTopologicalInvariant.eq_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    {ξ : NeighborhoodFn X} {h : X → Y} (hh : IsTopologicalInvariant ξ h) {x x' : X}
    (e : ξ x ≃ₜ ξ x') : h x = h x' := (isTopologicalInvariant_def ξ h ▸ hh) x x' ⟨e⟩

/-- An environment has a topological-invariant sensor w.r.t. `ξ` if `E.h` is invariant. -/
def Environment.HasTopologicalInvariantSensor {𝒰 Y : Type*} [TopologicalSpace 𝒰]
    [ControlSpace 𝒰] [MeasurableSpace Y] (E : Environment 𝒰 Y) (ξ : NeighborhoodFn E.X) :
    Prop := IsTopologicalInvariant ξ E.h
theorem Environment.hasTopologicalInvariantSensor_iff {𝒰 Y : Type*} [TopologicalSpace 𝒰]
    [ControlSpace 𝒰] [MeasurableSpace Y] (E : Environment 𝒰 Y) (ξ : NeighborhoodFn E.X) :
    E.HasTopologicalInvariantSensor ξ ↔ IsTopologicalInvariant ξ E.h := by rfl
end GeometryInvariants

/-! ### 2. Local metric uniformity: unscaled disproof and scale-normalized repair -/
section LocalMetricUniformity
private lemma mem_real_closedBall {x y r : ℝ} (h : y ∈ Metric.closedBall x r) : |y - x| ≤ r :=
  Real.dist_eq y x ▸ Metric.mem_closedBall.1 h
private lemma addCircle_dist_eq {p : ℝ} (hp : 0 < p) {u v : ℝ} (h : |u - v| ≤ p / 2) :
    dist (u : AddCircle p) (v : AddCircle p) = |u - v| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, (AddCircle.norm_coe_eq_abs_iff p hp.ne').2]
  rwa [abs_of_pos hp]

/-- Literal unscaled local metric uniformity (`ex:WallFollowing`). -/
def IsUnscaledLocalMetricUniform (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : X, ∃ ε > 0, ∀ δ, 0 < δ → δ < ε → Nonempty (Metric.closedBall x ε ≃ᵢ Metric.closedBall x δ)
theorem isUnscaledLocalMetricUniform_def (X : Type*) [MetricSpace X] :
    IsUnscaledLocalMetricUniform X = ∀ x : X, ∃ ε > 0, ∀ δ, 0 < δ → δ < ε →
      Nonempty (Metric.closedBall x ε ≃ᵢ Metric.closedBall x δ) := by rfl

/-- Every metric space satisfying literal unscaled local metric uniformity is discrete. -/
theorem discreteTopology_of_isUnscaledLocalMetricUniform {X : Type*} [MetricSpace X]
    (hX : IsUnscaledLocalMetricUniform X) : DiscreteTopology X := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x ↦ ?_; obtain ⟨ε, hε, h_iso⟩ := hX x
  have hsub : Metric.ball x ε ⊆ ({x} : Set X) := fun y hy ↦ by_contra fun hyx ↦ by
    have hpos : 0 < dist x y := dist_pos.2 (Ne.symm hyx); let δ := min (ε / 2) (dist x y / 4)
    obtain ⟨e⟩ := h_iso δ (lt_min (half_pos hε) (by linarith))
      ((min_le_left _ _).trans_lt (half_lt_self hε))
    let x' : Metric.closedBall x ε := ⟨x, Metric.mem_closedBall_self hε.le⟩
    let y' : Metric.closedBall x ε := ⟨y, Metric.ball_subset_closedBall hy⟩
    have hxy : dist x y = dist (e x').1 (e y').1 := (e.dist_eq x' y').symm
    linarith [Metric.mem_closedBall.1 (e x').2, Metric.mem_closedBall'.1 (e y').2,
      dist_triangle (e x').1 x (e y').1, min_le_right (ε / 2) (dist x y / 4)]
  rw [Subset.antisymm (Set.singleton_subset_iff.2 (Metric.mem_ball_self hε)) hsub]
  exact Metric.isOpen_ball

/-- The real line is not discrete. -/
theorem not_discreteTopology_real : ¬ DiscreteTopology ℝ := fun _ ↦ by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (isOpen_discrete {(0 : ℝ)}) 0 rfl
  have h0 : ε / 2 = 0 := hsub (Metric.mem_ball.2 <| by simp [abs_of_pos hε, hε]); linarith

/-- Any circle `AddCircle p` (`p > 0`) is not discrete. -/
theorem not_discreteTopology_addCircle {p : ℝ} [Fact (0 < p)] :
    ¬ DiscreteTopology (AddCircle p) := fun _ ↦ by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (isOpen_discrete {(0 : AddCircle p)}) 0 rfl
  have hp : 0 < p := Fact.out; let t : ℝ := min (p / 4) (ε / 2)
  have ht : 0 < t := lt_min (by linarith) (half_pos hε); have ht1 : t ≤ p / 4 := min_le_left _ _
  have hmem : (t : AddCircle p) ∈ Metric.ball (0 : AddCircle p) ε := by
    rw [Metric.mem_ball, ← AddCircle.coe_zero, addCircle_dist_eq hp
      (by rw [sub_zero, abs_of_pos ht]; linarith), sub_zero, abs_of_pos ht]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  linarith [(AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨ht.le, by linarith⟩).1 (hsub hmem)]

/-- Counterexample showing `IsUnscaledLocalMetricUniform ℝ` fails. -/
theorem not_isUnscaledLocalMetricUniform_real : ¬ IsUnscaledLocalMetricUniform ℝ :=
  fun h ↦ not_discreteTopology_real (discreteTopology_of_isUnscaledLocalMetricUniform h)
/-- Counterexample showing `IsUnscaledLocalMetricUniform (AddCircle p)` fails. -/
theorem not_isUnscaledLocalMetricUniform_addCircle {p : ℝ} [Fact (0 < p)] :
    ¬ IsUnscaledLocalMetricUniform (AddCircle p) :=
  fun h ↦ not_discreteTopology_addCircle (discreteTopology_of_isUnscaledLocalMetricUniform h)

/-- Closed ball $\bar B_X(x, r)$ with scale-normalized metric $d_r(a, b) = r^{-1} d_X(a, b)$. -/
@[ext] structure ScaledClosedBall {X : Type*} [MetricSpace X] (x : X) (r : {r : ℝ // 0 < r}) where
  /-- Underlying point in $X$. -/
  val : X
  /-- Membership in $\bar B_X(x, r)$. -/
  mem : val ∈ Metric.closedBall x r.1
namespace ScaledClosedBall
section
variable {X : Type*} [MetricSpace X] {x : X} {r : {r : ℝ // 0 < r}}
/-- Scale-normalized metric $d_r(a, b) = r^{-1} d_X(a, b)$ on `ScaledClosedBall x r`. -/
noncomputable instance instMetricSpace : MetricSpace (ScaledClosedBall x r) where
  dist a b := r.1⁻¹ * dist a.val b.val
  dist_self _ := by simp
  dist_comm _ _ := by rw [dist_comm]
  dist_triangle a b c := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (inv_nonneg.2 r.2.le)
  eq_of_dist_eq_zero h := ScaledClosedBall.ext <|
    eq_of_dist_eq_zero ((mul_eq_zero.1 h).resolve_left (inv_ne_zero r.2.ne'))
@[simp] theorem dist_eq (a b : ScaledClosedBall x r) : dist a b = r.1⁻¹ * dist a.val b.val := by rfl
/-- The center point $x$ inside `ScaledClosedBall x r`. -/
def center (x : X) (r : {r : ℝ // 0 < r}) : ScaledClosedBall x r :=
  ⟨x, Metric.mem_closedBall_self r.2.le⟩
@[simp] theorem center_val (x : X) (r : {r : ℝ // 0 < r}) : (center x r).val = x := by rfl
private lemma isUniformEmbedding_val : IsUniformEmbedding (val : ScaledClosedBall x r → X) :=
  (AntilipschitzWith.of_le_mul_dist (K := ⟨r.1⁻¹, inv_nonneg.2 r.2.le⟩)
      fun _ _ ↦ le_rfl).isUniformEmbedding
    (LipschitzWith.of_dist_le_mul (K := ⟨r.1, r.2.le⟩) fun a b ↦ by
      change dist a.val b.val ≤ r.1 * (r.1⁻¹ * dist a.val b.val)
      rw [← mul_assoc, mul_inv_cancel₀ r.2.ne', one_mul]).uniformContinuous
/-- `ScaledClosedBall x r` is complete whenever `X` is complete. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (ScaledClosedBall x r) := by
  rw [completeSpace_iff_isComplete_range isUniformEmbedding_val.isUniformInducing,
    show Set.range (val : ScaledClosedBall x r → X) = Metric.closedBall x r.1 from
      Set.ext fun _ ↦ ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.mem, fun hy ↦ ⟨⟨_, hy⟩, rfl⟩⟩]
  exact Metric.isClosed_closedBall.isComplete
/-- `ScaledClosedBall x r` is separable whenever `X` is separable. -/
instance instSeparableSpace [SeparableSpace X] : SeparableSpace (ScaledClosedBall x r) :=
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  isUniformEmbedding_val.isEmbedding.separableSpace
end
private lemma realRescale_mem {x : ℝ} {r₁ r₂ : {r : ℝ // 0 < r}}
    (a : ScaledClosedBall x r₁) : x + (r₂.1 / r₁.1) * (a.val - x) ∈ Metric.closedBall x r₂.1 := by
  rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_mul,
    abs_of_pos (div_pos r₂.2 r₁.2)]
  exact (mul_le_mul_of_nonneg_left (mem_real_closedBall a.mem)
    (div_pos r₂.2 r₁.2).le).trans_eq (div_mul_cancel₀ _ r₁.2.ne')
/-- Affine rescaling isometry between any two scaled closed balls in $\mathbb{R}$. -/
noncomputable def realRescaleEquiv (x : ℝ) (r₁ r₂ : {r : ℝ // 0 < r}) :
    ScaledClosedBall x r₁ ≃ᵢ ScaledClosedBall x r₂ :=
  ⟨⟨fun a ↦ ⟨x + (r₂.1 / r₁.1) * (a.val - x), realRescale_mem a⟩,
    fun b ↦ ⟨x + (r₁.1 / r₂.1) * (b.val - x), realRescale_mem b⟩,
    fun _ ↦ by ext; dsimp only; field_simp [r₁.2.ne', r₂.2.ne']; ring,
    fun _ ↦ by ext; dsimp only; field_simp [r₁.2.ne', r₂.2.ne']; ring⟩,
   Isometry.of_dist_eq fun a b ↦ by
     simp only [dist_eq, Real.dist_eq]; rw [show (x + (r₂.1 / r₁.1) * (a.val - x)) -
       (x + (r₂.1 / r₁.1) * (b.val - x)) = (r₂.1 / r₁.1) * (a.val - b.val) by ring,
       abs_mul, abs_of_pos (div_pos r₂.2 r₁.2)]; field_simp [r₁.2.ne', r₂.2.ne']⟩
/-- Quotient isometry `ScaledClosedBall x₀ r ≃ᵢ ScaledClosedBall (x₀ : AddCircle p) r`. -/
noncomputable def addCircleEquiv {p : ℝ} [Fact (0 < p)] (x₀ : ℝ) {r : {r : ℝ // 0 < r}}
    (hr : r.1 ≤ p / 4) : ScaledClosedBall x₀ r ≃ᵢ ScaledClosedBall (x₀ : AddCircle p) r :=
  have hp : 0 < p := Fact.out
  ⟨⟨fun a ↦ ⟨(a.val : AddCircle p), by
      have ha := mem_real_closedBall a.mem
      rw [Metric.mem_closedBall, addCircle_dist_eq hp (ha.trans (by linarith))]; exact ha⟩,
    fun b ↦ ⟨(AddCircle.equivIco p (x₀ - p / 2) b.val).1, by
      have hy := (AddCircle.equivIco p (x₀ - p / 2) b.val).2
      have hb : dist ((AddCircle.equivIco p (x₀ - p / 2) b.val).1 : AddCircle p)
          (x₀ : AddCircle p) ≤ r.1 := by simpa [AddCircle.coe_equivIco] using b.mem
      rwa [addCircle_dist_eq hp (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩),
        ← Real.dist_eq, ← Metric.mem_closedBall] at hb⟩,
    fun a ↦ by
      have ha := abs_le.1 (mem_real_closedBall a.mem)
      exact ScaledClosedBall.ext <| congrArg Subtype.val
        (AddCircle.equivIco_coe_eq (⟨by linarith, by linarith⟩ : a.val ∈ Ico _ _)),
    fun b ↦ by ext; exact AddCircle.coe_equivIco⟩,
   Isometry.of_dist_eq fun a b ↦ by
     have ha := mem_real_closedBall a.mem; have hb := mem_real_closedBall b.mem
     simp only [dist_eq, Real.dist_eq]; rw [addCircle_dist_eq hp ((abs_sub_le _ x₀ _).trans
       (by rw [abs_sub_comm x₀]; linarith))]⟩
end ScaledClosedBall

/-- Scale-normalized local metric uniformity. -/
def IsLocalMetricUniform (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : X, ∃ ε : {r : ℝ // 0 < r}, ∀ δ : {r : ℝ // 0 < r}, δ.1 < ε.1 →
    Nonempty (ScaledClosedBall x ε ≃ᵢ ScaledClosedBall x δ)
theorem isLocalMetricUniform_def (X : Type*) [MetricSpace X] :
    IsLocalMetricUniform X = ∀ x : X, ∃ ε : {r : ℝ // 0 < r}, ∀ δ : {r : ℝ // 0 < r},
      δ.1 < ε.1 → Nonempty (ScaledClosedBall x ε ≃ᵢ ScaledClosedBall x δ) := by rfl
/-- $\mathbb{R}$ is scale-normalized locally metrically uniform. -/
theorem isLocalMetricUniform_real : IsLocalMetricUniform ℝ := fun x ↦
  ⟨⟨1, one_pos⟩, fun δ _ ↦ ⟨ScaledClosedBall.realRescaleEquiv x ⟨1, one_pos⟩ δ⟩⟩
/-- Every circle `AddCircle p` (`p > 0`) is scale-normalized locally metrically uniform. -/
theorem isLocalMetricUniform_addCircle {p : ℝ} [Fact (0 < p)] :
    IsLocalMetricUniform (AddCircle p) := by
  intro x; obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective x
  let ε : {r : ℝ // 0 < r} := ⟨p / 4, div_pos Fact.out (by norm_num)⟩
  exact ⟨ε, fun δ hδ ↦ ⟨((ScaledClosedBall.addCircleEquiv x₀ (le_rfl : ε.1 ≤ p / 4)).symm.trans
    (ScaledClosedBall.realRescaleEquiv x₀ ε δ)).trans (ScaledClosedBall.addCircleEquiv x₀ hδ.le)⟩⟩
end LocalMetricUniformity

/-! ### 3. Local topological uniformity, 3-star example, and truncated metric -/
section LocalTopUniformity
/-- Literal unpointed local topological uniformity from the graph-exploration example. -/
def IsLiteralLocalTopUniform (X : Type*) [TopologicalSpace X] (B : Set (Set X)) : Prop :=
  IsTopologicalBasis B ∧ ∀ x : X, ∃ O ∈ B, x ∈ O ∧ ∀ O₁ ∈ B, O₁ ⊆ O → Nonempty (O₁ ≃ₜ O)
theorem isLiteralLocalTopUniform_def (X : Type*) [TopologicalSpace X] (B : Set (Set X)) :
    IsLiteralLocalTopUniform X B = (IsTopologicalBasis B ∧
      ∀ x : X, ∃ O ∈ B, x ∈ O ∧ ∀ O₁ ∈ B, O₁ ⊆ O → Nonempty (O₁ ≃ₜ O)) := by rfl

/-- Pointed local topological uniformity requiring $x \in O_1$. -/
def IsLocalTopUniform (X : Type*) [TopologicalSpace X] (B : Set (Set X)) : Prop :=
  IsTopologicalBasis B ∧ ∀ x : X, ∃ O ∈ B, x ∈ O ∧ ∀ O₁ ∈ B, x ∈ O₁ → O₁ ⊆ O → Nonempty (O₁ ≃ₜ O)
theorem isLocalTopUniform_def (X : Type*) [TopologicalSpace X] (B : Set (Set X)) :
    IsLocalTopUniform X B = (IsTopologicalBasis B ∧ ∀ x : X, ∃ O ∈ B, x ∈ O ∧
      ∀ O₁ ∈ B, x ∈ O₁ → O₁ ⊆ O → Nonempty (O₁ ≃ₜ O)) := by rfl

/-- The basis of positive-radius open metric balls in a metric space `X`. -/
def metricBallBasis (X : Type*) [MetricSpace X] : Set (Set X) :=
  {U | ∃ (x : X) (r : ℝ), 0 < r ∧ U = Metric.ball x r}
theorem mem_metricBallBasis_iff {X : Type*} [MetricSpace X] {U : Set X} :
    U ∈ metricBallBasis X ↔ ∃ (x : X) (r : ℝ), 0 < r ∧ U = Metric.ball x r := by rfl
/-- `metricBallBasis X` forms a topological basis for any metric space `X`. -/
theorem isTopologicalBasis_metricBallBasis (X : Type*) [MetricSpace X] :
    IsTopologicalBasis (metricBallBasis X) := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ ⟨_, _, _, h⟩ ↦ h ▸ Metric.isOpen_ball)
    fun a _ ha hu ↦ ?_
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hu a ha
  exact ⟨Metric.ball a r, ⟨a, r, hr, rfl⟩, Metric.mem_ball_self hr, hsub⟩

/-- The 3-star 1-complex in $\mathbb{R}^2$ consisting of three unit segments meeting at $(0, 0)$. -/
def threeStarSet : Set (ℝ × ℝ) :=
  {p | (p.2 = 0 ∧ p.1 ∈ Icc (-1) 1) ∨ (p.1 = 0 ∧ p.2 ∈ Icc 0 1)}
/-- Subtype of $\mathbb{R}^2$ representing the 3-star 1-complex. -/
abbrev ThreeStar : Type := ↥threeStarSet
/-- The central degree-3 vertex $(0, 0)$ of `ThreeStar`. -/
def threeStarZero : ThreeStar := ⟨(0, 0), Or.inl ⟨rfl, by norm_num, by norm_num⟩⟩
@[simp] theorem threeStarZero_val : threeStarZero.1 = (0, 0) := by rfl

private lemma threeStar_mem_ball_iff {p c : ThreeStar} {r : ℝ} :
    p ∈ Metric.ball c r ↔ |p.1.1 - c.1.1| < r ∧ |p.1.2 - c.1.2| < r := by
  simp [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, max_lt_iff]
private lemma threeStar_smul_mem {u : ℝ × ℝ} (hu : u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t • u ∈ threeStarSet := by
  rcases hu with rfl | rfl | rfl <;> [left; left; right] <;>
    exact ⟨by simp, by simp; constructor <;> linarith⟩
private lemma threeStar_eq_smul {u : ℝ × ℝ} (hu : u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1))
    {p : ThreeStar} (hp : 0 < p.1.1 * u.1 + p.1.2 * u.2) :
    p.1 = (p.1.1 * u.1 + p.1.2 * u.2) • u ∧ p.1.1 * u.1 + p.1.2 * u.2 ≤ 1 := by
  rcases hu with rfl | rfl | rfl <;> rcases p.2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    simp only [mul_one, mul_zero, mul_neg, add_zero, zero_add, Prod.smul_mk, smul_eq_mul] at * <;>
    first | linarith | exact ⟨Prod.ext (by linarith) (by linarith), by linarith⟩
private lemma threeStar_ball_smul_iff {u : ℝ × ℝ} (hu : u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1))
    {c : ThreeStar} {t_c t r : ℝ} (hc : c.1 = t_c • u) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (⟨t • u, threeStar_smul_mem hu ht0 ht1⟩ : ThreeStar) ∈ Metric.ball c r ↔ |t - t_c| < r := by
  rw [threeStar_mem_ball_iff, hc]; rcases hu with rfl | rfl | rfl <;> simp only [Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, mul_neg, sub_zero, abs_zero]
  · exact ⟨And.left, fun h ↦ ⟨h, (abs_nonneg _).trans_lt h⟩⟩
  · rw [show -t - -t_c = -(t - t_c) by ring, abs_neg]
    exact ⟨And.left, fun h ↦ ⟨h, (abs_nonneg _).trans_lt h⟩⟩
  · exact ⟨And.right, fun h ↦ ⟨(abs_nonneg _).trans_lt h, h⟩⟩
private lemma threeStar_ball_dot {u : ℝ × ℝ} (hu : u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1))
    {c p : ThreeStar} {t_c r : ℝ} (hc : c.1 = t_c • u) (hp : p ∈ Metric.ball c r) :
    t_c - r < p.1.1 * u.1 + p.1.2 * u.2 ∧ p.1.1 * u.1 + p.1.2 * u.2 < t_c + r := by
  have h := threeStar_mem_ball_iff.1 hp; rw [hc] at h; rcases hu with rfl | rfl | rfl <;>
    simp [abs_lt] at h ⊢ <;> constructor <;> linarith

private noncomputable def affine (a b c d t : ℝ) : ℝ := c + ((d - c) / (b - a)) * (t - a)
private lemma affine_inv {a b c d t : ℝ} (hab : a ≠ b) (hcd : c ≠ d) :
    affine c d a b (affine a b c d t) = t := by
  dsimp only [affine]; field_simp [sub_ne_zero.2 hab.symm, sub_ne_zero.2 hcd.symm]; ring
private lemma affine_bounds {a b c d t : ℝ} (hab : a < b) (hcd : c < d) (ht : a < t) :
    c < affine a b c d t ∧ (t < b → affine a b c d t < d) ∧
      (t ≤ b → affine a b c d t ≤ d) := by
  have hq : 0 < (d - c) / (b - a) := div_pos (sub_pos.2 hcd) (sub_pos.2 hab); dsimp only [affine]
  refine ⟨by linarith [mul_pos hq (sub_pos.2 ht)], fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    [have := mul_lt_mul_of_pos_left (sub_lt_sub_right h a) hq;
     have := mul_le_mul_of_nonneg_left (sub_le_sub_right h a) hq.le] <;>
    linarith [div_mul_cancel₀ (d - c) (sub_pos.2 hab).ne']
private noncomputable def homeomorphIoo {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    Ioo a b ≃ₜ Ioo c d :=
  ⟨⟨fun t ↦ ⟨affine a b c d t.1, let h := affine_bounds hab hcd t.2.1; ⟨h.1, h.2.1 t.2.2⟩⟩,
    fun u ↦ ⟨affine c d a b u.1, let h := affine_bounds hcd hab u.2.1; ⟨h.1, h.2.1 u.2.2⟩⟩,
    fun _ ↦ Subtype.ext (affine_inv hab.ne hcd.ne),
    fun _ ↦ Subtype.ext (affine_inv hcd.ne hab.ne)⟩,
   by dsimp only [affine]; fun_prop, by dsimp only [affine]; fun_prop⟩
private noncomputable def homeomorphIoc {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    Ioc a b ≃ₜ Ioc c d :=
  ⟨⟨fun t ↦ ⟨affine a b c d t.1, let h := affine_bounds hab hcd t.2.1; ⟨h.1, h.2.2 t.2.2⟩⟩,
    fun u ↦ ⟨affine c d a b u.1, let h := affine_bounds hcd hab u.2.1; ⟨h.1, h.2.2 u.2.2⟩⟩,
    fun _ ↦ Subtype.ext (affine_inv hab.ne hcd.ne),
    fun _ ↦ Subtype.ext (affine_inv hcd.ne hab.ne)⟩,
   by dsimp only [affine]; fun_prop, by dsimp only [affine]; fun_prop⟩

private def armBallIoo {u : ℝ × ℝ} (hu : u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1))
    {c : ThreeStar} {t_c r : ℝ} (hc : c.1 = t_c • u) (h0 : 0 ≤ t_c - r) (h1 : t_c + r ≤ 1) :
    Metric.ball c r ≃ₜ Ioo (t_c - r) (t_c + r) :=
  ⟨⟨fun p ↦ ⟨p.1.1.1 * u.1 + p.1.1.2 * u.2, threeStar_ball_dot hu hc p.2⟩,
    fun t ↦ ⟨⟨t.1 • u, threeStar_smul_mem hu (by linarith [t.2.1]) (by linarith [t.2.2])⟩,
      (threeStar_ball_smul_iff hu hc (by linarith [t.2.1]) (by linarith [t.2.2])).2
        (abs_lt.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)⟩,
    fun p ↦ Subtype.ext (Subtype.ext (threeStar_eq_smul hu
      (by linarith [(threeStar_ball_dot hu hc p.2).1])).1.symm),
    fun t ↦ Subtype.ext (by rcases hu with rfl | rfl | rfl <;> simp)⟩, by fun_prop, by fun_prop⟩
private def armBallIoc {u : ℝ × ℝ} (hu : u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1))
    {c : ThreeStar} {t_c r : ℝ} (hc : c.1 = t_c • u) (h0 : 0 ≤ t_c - r) (h1b : 1 < t_c + r) :
    Metric.ball c r ≃ₜ Ioc (t_c - r) 1 :=
  ⟨⟨fun p ↦ ⟨p.1.1.1 * u.1 + p.1.1.2 * u.2,
      let hd := threeStar_ball_dot hu hc p.2; ⟨hd.1, (threeStar_eq_smul hu (by linarith)).2⟩⟩,
    fun t ↦ ⟨⟨t.1 • u, threeStar_smul_mem hu (by linarith [t.2.1]) t.2.2⟩,
      (threeStar_ball_smul_iff hu hc (by linarith [t.2.1]) t.2.2).2
        (abs_lt.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)⟩,
    fun p ↦ Subtype.ext (Subtype.ext (threeStar_eq_smul hu
      (by linarith [(threeStar_ball_dot hu hc p.2).1])).1.symm),
    fun t ↦ Subtype.ext (by rcases hu with rfl | rfl | rfl <;> simp)⟩, by fun_prop, by fun_prop⟩

private def threeStarChi (i : Fin 3) (p : ThreeStar) : ℝ :=
  if i.1 = 0 then p.1.1 - p.1.2 else if i.1 = 1 then p.1.1 + p.1.2 else p.1.2 - |p.1.1|

private lemma continuous_threeStarChi (i : Fin 3) : Continuous (threeStarChi i) := by
  by_cases h0 : i.1 = 0
  · rw [show threeStarChi i = fun p : ThreeStar ↦ p.1.1 - p.1.2 from
      funext fun p ↦ by simp [threeStarChi, h0]]
    fun_prop
  · by_cases h1 : i.1 = 1
    · rw [show threeStarChi i = fun p : ThreeStar ↦ p.1.1 + p.1.2 from
        funext fun p ↦ by simp [threeStarChi, h1]]
      fun_prop
    · rw [show threeStarChi i = fun p : ThreeStar ↦ p.1.2 - |p.1.1| from
        funext fun p ↦ by simp [threeStarChi, h0, h1]]
      fun_prop

private lemma threeStarChi_eq_zero_iff (i : Fin 3) (p : ThreeStar) :
    threeStarChi i p = 0 ↔ p = threeStarZero := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  refine ⟨fun h ↦ ?_, fun h ↦ by
    subst h; rcases hi with rfl | rfl | rfl <;> simp [threeStarChi, threeStarZero_val]⟩
  rcases p with ⟨⟨x, y⟩, ⟨hy, _⟩ | ⟨hx, _⟩⟩
  · dsimp only at hy
    have hz : threeStarZero.1 = (0, 0) := rfl
    rcases hi with rfl | rfl | rfl <;> simp [threeStarChi, hy] at h <;>
      exact Subtype.ext (by rw [hz]; exact Prod.ext (by linarith) hy)
  · dsimp only at hx
    have hz : threeStarZero.1 = (0, 0) := rfl
    rcases hi with rfl | rfl | rfl <;> simp [threeStarChi, hx] at h <;>
      exact Subtype.ext (by rw [hz]; exact Prod.ext hx (by linarith))

/-- Unpointed `IsLiteralLocalTopUniform` fails for `ThreeStar` with the metric ball basis. -/
theorem not_isLiteralLocalTopUniform_threeStar :
    ¬ IsLiteralLocalTopUniform ThreeStar (metricBallBasis ThreeStar) := by
  intro ⟨_, h⟩; obtain ⟨O, ⟨c, r, _, rfl⟩, h0O, h_iso⟩ := h threeStarZero
  let δ : ℝ := min ((r - dist threeStarZero c) / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos (sub_pos.2 (Metric.mem_ball.1 h0O))) (by norm_num)
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  have hball (p : ThreeStar) (hp : dist p threeStarZero < δ) : p ∈ Metric.ball c r :=
    (dist_triangle p threeStarZero c).trans_lt
      (by linarith [min_le_left ((r - dist threeStarZero c) / 2) (1 / 2)])
  let c₁ : ThreeStar := ⟨(δ / 2) • (1, 0), threeStar_smul_mem (Or.inl rfl)
    (by positivity) (by linarith)⟩
  have hc₁ : dist c₁ threeStarZero = δ / 2 := by
    simp [c₁, Subtype.dist_eq, Prod.dist_eq, threeStarZero_val, abs_of_pos hδ, (half_pos hδ).le]
  obtain ⟨e⟩ := h_iso (Metric.ball c₁ (δ / 4)) ⟨c₁, δ / 4, by positivity, rfl⟩ fun p hp ↦
    hball p ((dist_triangle p c₁ threeStarZero).trans_lt
      (by rw [hc₁]; linarith [Metric.mem_ball.1 hp]))
  let f := (armBallIoo (Or.inl rfl) (c := c₁) (t_c := δ / 2) (r := δ / 4) rfl
    (by linarith) (by linarith)).symm.trans e
  have hball0 {a b : ℝ} (hm : (a, b) ∈ threeStarSet) (ha : |a| < δ) (hb : |b| < δ) :
      (⟨(a, b), hm⟩ : ThreeStar) ∈ Metric.ball c r :=
    hball _ (by simpa [Subtype.dist_eq, Prod.dist_eq, threeStarZero_val, max_lt_iff] using ⟨ha, hb⟩)
  let q : Fin 3 → Metric.ball c r
    | 0 => ⟨c₁, hball _ (hc₁ ▸ by linarith)⟩
    | 1 => ⟨⟨(-(δ / 2), 0), Or.inl ⟨rfl, by linarith, by linarith⟩⟩,
      hball0 _ (by rw [abs_neg, abs_of_pos (half_pos hδ)]; linarith) (by simpa using hδ)⟩
    | 2 => ⟨⟨(0, δ / 2), Or.inr ⟨rfl, by linarith, by linarith⟩⟩,
      hball0 _ (by simpa using hδ) (by rw [abs_of_pos (half_pos hδ)]; linarith)⟩
  let t (k : Fin 3) : ℝ := (f.symm (q k)).1
  let tz : ℝ := (f.symm ⟨threeStarZero, h0O⟩).1
  have hne0 (k : Fin 3) : t k ≠ tz := fun heq ↦ by
    have hq := congrArg (fun p : Metric.ball c r ↦ p.1.1) (f.symm.injective (Subtype.ext heq))
    fin_cases k <;> simp [q, c₁, threeStarZero_val] at hq <;> linarith
  obtain ⟨i, j, hij, hside⟩ : ∃ i j : Fin 3, i ≠ j ∧
      ((t i < tz ∧ t j < tz) ∨ (tz < t i ∧ tz < t j)) := by
    rcases lt_or_gt_of_ne (hne0 0) with h0 | h0 <;> rcases lt_or_gt_of_ne (hne0 1) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (hne0 2) with h2 | h2 <;> first
      | exact ⟨0, 1, by decide, Or.inl ⟨h0, h1⟩⟩ | exact ⟨0, 1, by decide, Or.inr ⟨h0, h1⟩⟩
      | exact ⟨0, 2, by decide, Or.inl ⟨h0, h2⟩⟩ | exact ⟨0, 2, by decide, Or.inr ⟨h0, h2⟩⟩
      | exact ⟨1, 2, by decide, Or.inl ⟨h1, h2⟩⟩ | exact ⟨1, 2, by decide, Or.inr ⟨h1, h2⟩⟩
  let χ : ThreeStar → ℝ := threeStarChi i
  let ι (s : Icc (min (t i) (t j)) (max (t i) (t j))) :
      Ioo (δ / 2 - δ / 4) (δ / 2 + δ / 4) :=
    ⟨s.1, lt_of_lt_of_le (lt_min (f.symm (q i)).2.1 (f.symm (q j)).2.1) s.2.1,
      lt_of_le_of_lt s.2.2 (max_lt (f.symm (q i)).2.2 (f.symm (q j)).2.2)⟩
  let ψ (s : Icc (min (t i) (t j)) (max (t i) (t j))) : ℝ := χ (f (ι s)).1
  have : PreconnectedSpace (Icc (min (t i) (t j)) (max (t i) (t j))) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hpre : (Set.range ψ).OrdConnected := (isPreconnected_range <|
    (continuous_threeStarChi i).comp (continuous_subtype_val.comp (f.continuous.comp
      (continuous_subtype_val.subtype_mk _)))).ordConnected
  have hψ (k) (hk : t k ∈ Icc (min (t i) (t j)) (max (t i) (t j))) : ψ ⟨t k, hk⟩ = χ (q k).1 := by
    dsimp only [ψ, ι]; rw [show (⟨t k, _⟩ : Ioo (δ / 2 - δ / 4) (δ / 2 + δ / 4)) = f.symm (q k) from
      Subtype.ext rfl, f.apply_symm_apply]
  have hsgn : (χ (q i).1 < 0 ∧ 0 < χ (q j).1) ∨ (χ (q j).1 < 0 ∧ 0 < χ (q i).1) := by
    have hq00 : threeStarChi 0 (q 0).1 = δ / 2 := by simp [threeStarChi, q, c₁]
    have hq01 : threeStarChi 0 (q 1).1 = -(δ / 2) := by simp [threeStarChi, q]
    have hq02 : threeStarChi 0 (q 2).1 = -(δ / 2) := by simp [threeStarChi, q]
    have hq10 : threeStarChi 1 (q 0).1 = δ / 2 := by simp [threeStarChi, q, c₁]
    have hq11 : threeStarChi 1 (q 1).1 = -(δ / 2) := by simp [threeStarChi, q]
    have hq12 : threeStarChi 1 (q 2).1 = δ / 2 := by simp [threeStarChi, q]
    have hq20 : threeStarChi 2 (q 0).1 = -(δ / 2) := by
      simp [threeStarChi, q, c₁, abs_of_pos (half_pos hδ)]
    have hq21 : threeStarChi 2 (q 1).1 = -(δ / 2) := by
      simp [threeStarChi, q, abs_of_pos (half_pos hδ)]
    have hq22 : threeStarChi 2 (q 2).1 = δ / 2 := by simp [threeStarChi, q]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact absurd rfl hij
    · exact Or.inr ⟨by dsimp [χ]; rw [hq01]; linarith, by dsimp [χ]; rw [hq00]; linarith⟩
    · exact Or.inr ⟨by dsimp [χ]; rw [hq02]; linarith, by dsimp [χ]; rw [hq00]; linarith⟩
    · exact Or.inl ⟨by dsimp [χ]; rw [hq11]; linarith, by dsimp [χ]; rw [hq10]; linarith⟩
    · exact absurd rfl hij
    · exact Or.inl ⟨by dsimp [χ]; rw [hq11]; linarith, by dsimp [χ]; rw [hq12]; linarith⟩
    · exact Or.inr ⟨by dsimp [χ]; rw [hq20]; linarith, by dsimp [χ]; rw [hq22]; linarith⟩
    · exact Or.inr ⟨by dsimp [χ]; rw [hq21]; linarith, by dsimp [χ]; rw [hq22]; linarith⟩
    · exact absurd rfl hij
  obtain ⟨s, hs⟩ : (0 : ℝ) ∈ Set.range ψ := by
    rcases hsgn with ⟨hi0, hj0⟩ | ⟨hj0, hi0⟩
    · exact hpre.out ⟨⟨t i, min_le_left _ _, le_max_left _ _⟩, hψ i _⟩
        ⟨⟨t j, min_le_right _ _, le_max_right _ _⟩, hψ j _⟩ ⟨hi0.le, hj0.le⟩
    · exact hpre.out ⟨⟨t j, min_le_right _ _, le_max_right _ _⟩, hψ j _⟩
        ⟨⟨t i, min_le_left _ _, le_max_left _ _⟩, hψ i _⟩ ⟨hj0.le, hi0.le⟩
  have hfeq : f (ι s) = ⟨threeStarZero, h0O⟩ :=
    Subtype.ext ((threeStarChi_eq_zero_iff i (f (ι s)).1).1 hs)
  have hstz : s.1 = tz :=
    congrArg Subtype.val ((f.symm_apply_apply (ι s)).symm.trans (congrArg f.symm hfeq))
  rcases hside with ⟨_, _⟩ | ⟨_, _⟩ <;>
    [exact (hstz ▸ s.2.2).not_gt (max_lt ‹_› ‹_›); exact (hstz ▸ s.2.1).not_gt (lt_min ‹_› ‹_›)]

private noncomputable def starScale (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((b₁ / a₁) * max p.1 0 + (b₂ / a₂) * min p.1 0, (b₃ / a₃) * p.2)
private lemma starScale_inv {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (p : ℝ × ℝ) :
    starScale b₁ b₂ b₃ a₁ a₂ a₃ (starScale a₁ a₂ a₃ b₁ b₂ b₃ p) = p := by
  ext <;> dsimp only [starScale]
  · rcases le_total 0 p.1 with hx | hx <;>
      [have h0 : 0 ≤ (b₁ / a₁) * p.1 := mul_nonneg (div_pos hb₁ ha₁).le hx;
       have h0 : (b₂ / a₂) * p.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (div_pos hb₂ ha₂).le hx] <;>
      simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, hx, h0, mul_zero,
        add_zero, zero_add] <;> field_simp [ha₁.ne', hb₁.ne', ha₂.ne', hb₂.ne']
  · field_simp [ha₃.ne', hb₃.ne']
private lemma starScale_maps {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hb1 : b₁ ≤ 1) (hb2 : b₂ ≤ 1) (hb3 : b₃ ≤ 1)
    {p : ThreeStar} (hp1a : -a₂ < p.1.1) (hp1b : p.1.1 < a₁) (hp2 : p.1.2 < a₃) :
    let q := starScale a₁ a₂ a₃ b₁ b₂ b₃ p.1
    q ∈ threeStarSet ∧ -b₂ < q.1 ∧ q.1 < b₁ ∧ q.2 < b₃ := by
  intro q; have hm {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (h : w < u) : (v / u) * w < v :=
    (mul_lt_mul_of_pos_left h (div_pos hv hu)).trans_eq (div_mul_cancel₀ _ hu.ne')
  rcases p.2 with ⟨hy, _⟩ | ⟨hx, hy1, _⟩
  · have hq2 : q.2 = 0 := by simp [q, starScale, hy]
    rcases le_total 0 p.1.1 with hx | hx
    · have hq1 : q.1 = (b₁ / a₁) * p.1.1 := by simp [q, starScale, hx]
      have h0 : 0 ≤ q.1 := hq1 ▸ mul_nonneg (div_pos hb₁ ha₁).le hx
      have hlt : q.1 < b₁ := hq1 ▸ hm ha₁ hb₁ hp1b
      exact ⟨Or.inl ⟨hq2, by linarith, by linarith⟩, by linarith, hlt, hq2 ▸ hb₃⟩
    · have hq1 : q.1 = (b₂ / a₂) * p.1.1 := by simp [q, starScale, hx]
      have h0 : q.1 ≤ 0 := hq1 ▸ mul_nonpos_of_nonneg_of_nonpos (div_pos hb₂ ha₂).le hx
      have hgt : -b₂ < q.1 := by
        linarith [hm ha₂ hb₂ (by linarith : -p.1.1 < a₂),
          show -q.1 = (b₂ / a₂) * (-p.1.1) by linarith]
      exact ⟨Or.inl ⟨hq2, by linarith, by linarith⟩, hgt, by linarith, hq2 ▸ hb₃⟩
  · have hq1 : q.1 = 0 := by simp [q, starScale, hx]
    have h0 : 0 ≤ q.2 := by simpa [q, starScale] using mul_nonneg (div_pos hb₃ ha₃).le hy1
    have hlt : q.2 < b₃ := by simpa [q, starScale] using hm ha₃ hb₃ hp2
    exact ⟨Or.inr ⟨hq1, h0, by linarith⟩, hq1 ▸ neg_lt_zero.2 hb₂, hq1 ▸ hb₁, hlt⟩

private lemma isLocalTopUniform_zero :
    ∃ O ∈ metricBallBasis ThreeStar, threeStarZero ∈ O ∧
      ∀ O₁ ∈ metricBallBasis ThreeStar, threeStarZero ∈ O₁ → O₁ ⊆ O → Nonempty (O₁ ≃ₜ O) := by
  refine ⟨Metric.ball threeStarZero (1 / 2), ⟨threeStarZero, 1 / 2, by norm_num, rfl⟩,
    Metric.mem_ball_self (by norm_num), ?_⟩
  rintro _ ⟨c, r, _, rfl⟩ h0O hsub
  have h0c := threeStar_mem_ball_iff.1 h0O; simp only [threeStarZero_val, zero_sub, abs_neg] at h0c
  rcases abs_lt.1 h0c.1 with ⟨_, _⟩; rcases abs_lt.1 h0c.2 with ⟨_, _⟩
  let a₁ := c.1.1 + r; let a₂ := r - c.1.1; let a₃ := c.1.2 + r
  have ⟨ha₁, ha₂, ha₃⟩ : 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ := ⟨by linarith, by linarith, by linarith⟩
  have hmem (c' : ThreeStar) (r' : ℝ) (hc1 : |c'.1.1| < r') (hc2 : |c'.1.2| < r') (p : ThreeStar) :
      p ∈ Metric.ball c' r' ↔
        -(r' - c'.1.1) < p.1.1 ∧ p.1.1 < c'.1.1 + r' ∧ p.1.2 < c'.1.2 + r' := by
    have hp2 : 0 ≤ p.1.2 := by rcases p.2 with ⟨h2, _⟩ | ⟨_, h2, _⟩ <;> linarith
    rcases abs_lt.1 hc2 with ⟨_, _⟩; simp only [threeStar_mem_ball_iff, abs_lt]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨_, _, _⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩
  have hmem_c := hmem c r h0c.1 h0c.2
  have hmem_0 : ∀ q : ThreeStar, q ∈ Metric.ball threeStarZero (1 / 2) ↔
      -(1 / 2 : ℝ) < q.1.1 ∧ q.1.1 < 1 / 2 ∧ q.1.2 < 1 / 2 := by
    simpa [threeStarZero_val] using hmem threeStarZero (1 / 2) (by norm_num) (by norm_num)
  have hnot (x y : ℝ) (hm : (x, y) ∈ threeStarSet) (h1 : -(r - c.1.1) < x) (h2 : x < a₁)
      (h3 : y < a₃) : -(1 / 2 : ℝ) < x ∧ x < 1 / 2 ∧ y < 1 / 2 :=
    (hmem_0 ⟨(x, y), hm⟩).1 (hsub ((hmem_c ⟨(x, y), hm⟩).2 ⟨h1, h2, h3⟩))
  have ha₁_le : a₁ ≤ 1 / 2 := le_of_not_gt fun h ↦ by
    linarith [(hnot (1 / 2) 0 (Or.inl ⟨rfl, by norm_num, by norm_num⟩)
      (by linarith) h (by linarith)).2.1]
  have ha₂_le : a₂ ≤ 1 / 2 := le_of_not_gt fun h ↦ by
    linarith [(hnot (-(1 / 2)) 0 (Or.inl ⟨rfl, by norm_num, by norm_num⟩)
      (by linarith) (by linarith) (by linarith)).1]
  have ha₃_le : a₃ ≤ 1 / 2 := le_of_not_gt fun h ↦ by
    linarith [(hnot 0 (1 / 2) (Or.inr ⟨rfl, by norm_num, by norm_num⟩)
      (by linarith) (by linarith) h).2.2]
  refine ⟨⟨⟨fun p ↦ have hp := (hmem_c p.1).1 p.2
      have hq := starScale_maps ha₁ ha₂ ha₃ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hp.1 hp.2.1 hp.2.2
      ⟨⟨_, hq.1⟩, (hmem_0 ⟨_, hq.1⟩).2 hq.2⟩,
    fun q ↦ have hq := (hmem_0 q.1).1 q.2
      have hp := starScale_maps (by norm_num) (by norm_num) (by norm_num) ha₁ ha₂ ha₃
        (ha₁_le.trans (by norm_num)) (ha₂_le.trans (by norm_num)) (ha₃_le.trans (by norm_num))
        hq.1 hq.2.1 hq.2.2
      ⟨⟨_, hp.1⟩, (hmem_c ⟨_, hp.1⟩).2 hp.2⟩,
    fun p ↦ Subtype.ext (Subtype.ext
      (starScale_inv ha₁ ha₂ ha₃ (by norm_num) (by norm_num) (by norm_num) p.1.1)),
    fun q ↦ Subtype.ext (Subtype.ext
      (starScale_inv (by norm_num) (by norm_num) (by norm_num) ha₁ ha₂ ha₃ q.1.1))⟩,
   by dsimp only [starScale]; fun_prop, by dsimp only [starScale]; fun_prop⟩⟩

private lemma isLocalTopUniform_arm {u : ℝ × ℝ}
    (hu : u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1)) {t₀ : ℝ} (ht0 : 0 < t₀) (ht1 : t₀ ≤ 1) :
    let x : ThreeStar := ⟨t₀ • u, threeStar_smul_mem hu ht0.le ht1⟩
    ∃ O ∈ metricBallBasis ThreeStar, x ∈ O ∧
      ∀ O₁ ∈ metricBallBasis ThreeStar, x ∈ O₁ → O₁ ⊆ O → Nonempty (O₁ ≃ₜ O) := by
  intro x; let r := if t₀ = 1 then (1 / 2 : ℝ) else min t₀ (1 - t₀)
  have hr : 0 < r := by
    dsimp only [r]; split_ifs with h <;> [norm_num; exact lt_min ht0 (sub_pos.2 (ht1.lt_of_ne h))]
  refine ⟨Metric.ball x r, ⟨x, r, hr, rfl⟩, Metric.mem_ball_self hr, ?_⟩
  rintro _ ⟨c, r₁, hr₁, rfl⟩ hx1 hsub
  have hr_le : r ≤ t₀ := by dsimp only [r]; split_ifs with h <;> [linarith; exact min_le_left _ _]
  have hc_pos : 0 < c.1.1 * u.1 + c.1.2 * u.2 := by
    have hcx := (Metric.mem_ball.1 (hsub (Metric.mem_ball_self hr₁))).trans_le hr_le
    linarith [(threeStar_ball_dot hu (c := x) (p := c) rfl hcx).1]
  obtain ⟨hc_eq, hc_le⟩ := threeStar_eq_smul hu hc_pos; set t_c := c.1.1 * u.1 + c.1.2 * u.2
  have hr1_le : r₁ ≤ t_c := by_contra fun _ ↦ by
    have h0' := (threeStar_ball_smul_iff hu (r := r₁) hc_eq le_rfl zero_le_one).2
      (abs_lt.2 ⟨by linarith, by linarith⟩)
    have h0_eq : threeStarZero = ⟨(0 : ℝ) • u, threeStar_smul_mem hu le_rfl zero_le_one⟩ :=
      Subtype.ext (by simp [threeStarZero_val])
    have hd := (threeStar_ball_dot hu (c := x) (p := threeStarZero) rfl
      ((Metric.mem_ball.1 (hsub (h0_eq ▸ h0'))).trans_le hr_le)).1
    simp only [threeStarZero_val, zero_mul, add_zero, sub_self] at hd; linarith
  rcases abs_lt.1 ((threeStar_ball_smul_iff hu hc_eq ht0.le ht1).1 (by simpa [x] using hx1)) with
    ⟨_, _⟩
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · have hreq : r = 1 / 2 := by dsimp only [r]; simp
    rw [hreq] at hsub ⊢
    exact ⟨((armBallIoc hu hc_eq (by linarith) (by linarith)).trans
      (homeomorphIoc (by linarith) (by norm_num))).trans
      (armBallIoc hu (c := x) (r := 1 / 2) rfl (by norm_num) (by norm_num)).symm⟩
  · have hreq : r = min t₀ (1 - t₀) := by dsimp only [r]; simp [ht_lt.ne]
    rw [hreq] at hsub ⊢
    have hc1 : t_c + r₁ ≤ 1 := by_contra fun _ ↦ by
      have h1d := (threeStar_ball_smul_iff hu (c := x) rfl zero_le_one le_rfl).1 (hsub
        ((threeStar_ball_smul_iff hu hc_eq zero_le_one le_rfl).2
          (abs_lt.2 ⟨by linarith, by linarith⟩)))
      have hrt : min t₀ (1 - t₀) ≤ 1 - t₀ := min_le_right _ _
      rw [abs_of_pos (sub_pos.2 ht_lt)] at h1d; linarith
    exact ⟨((armBallIoo hu hc_eq (by linarith) hc1).trans
        (homeomorphIoo (by linarith) (by linarith))).trans
      (armBallIoo hu (c := x) (r := min t₀ (1 - t₀)) rfl
        (by linarith [min_le_left t₀ (1 - t₀)]) (by linarith [min_le_right t₀ (1 - t₀)])).symm⟩

/-- Pointed `IsLocalTopUniform` holds for `ThreeStar` with the metric open-ball basis. -/
theorem isLocalTopUniform_threeStar : IsLocalTopUniform ThreeStar (metricBallBasis ThreeStar) := by
  refine ⟨isTopologicalBasis_metricBallBasis ThreeStar, fun x ↦ ?_⟩
  rcases x with ⟨⟨a, b⟩, ⟨hb0, ha⟩ | ⟨ha0, hb⟩⟩
  · dsimp only at hb0; subst hb0; rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · simpa [show ((-a : ℝ) • (-1, 0) : ℝ × ℝ) = (a, 0) by simp] using
        isLocalTopUniform_arm (Or.inr (Or.inl rfl)) (t₀ := -a) (by linarith) (by linarith [ha.1])
    · exact isLocalTopUniform_zero
    · simpa using isLocalTopUniform_arm (Or.inl rfl) hgt ha.2
  · dsimp only at ha0; subst ha0; rcases eq_or_lt_of_le hb.1 with rfl | hgt
    · exact isLocalTopUniform_zero
    · simpa using isLocalTopUniform_arm (Or.inr (Or.inr rfl)) hgt hb.2

/-- Metric space wrapper equipping `X` with $d'(x, y) = \min(d(x, y), 1/2)$. -/
@[ext] structure TruncatedMetric (X : Type*) where
  /-- Underlying point in `X`. -/
  val : X
namespace TruncatedMetric
/-- Truncated metric $d'(x, y) = \min(d(x, y), 1/2)$ on `TruncatedMetric X`. -/
noncomputable instance instMetricSpace {X : Type*} [MetricSpace X] :
    MetricSpace (TruncatedMetric X) where
  dist a b := min (dist a.val b.val) (1 / 2)
  dist_self _ := by simp
  dist_comm _ _ := by rw [dist_comm]
  dist_triangle a b c := by
    have hnn (u v : X) : 0 ≤ min (dist u v) (1 / 2) := le_min dist_nonneg (by norm_num)
    rcases le_total (1 / 2) (dist a.val b.val) with h1 | h1
    · rw [min_eq_right h1]; exact (min_le_right _ _).trans (le_add_of_nonneg_right (hnn _ _))
    · rcases le_total (1 / 2) (dist b.val c.val) with h2 | h2
      · rw [min_eq_right h2]; exact (min_le_right _ _).trans (le_add_of_nonneg_left (hnn _ _))
      · rw [min_eq_left h1, min_eq_left h2]; exact (min_le_left _ _).trans (dist_triangle _ _ _)
  eq_of_dist_eq_zero {a b} h := (min_choice (dist a.val b.val) (1 / 2)).elim
    (fun hm ↦ TruncatedMetric.ext (eq_of_dist_eq_zero (hm.symm.trans h)))
    fun hm ↦ by exfalso; linarith
@[simp] theorem dist_eq {X : Type*} [MetricSpace X] (a b : TruncatedMetric X) :
    dist a b = min (dist a.val b.val) (1 / 2) := by rfl
end TruncatedMetric

/-- The identity map induces a homeomorphism `X ≃ₜ TruncatedMetric X`. -/
def truncatedMetricHomeomorph (X : Type*) [MetricSpace X] : X ≃ₜ TruncatedMetric X :=
  ⟨⟨fun x ↦ ⟨x⟩, fun a ↦ a.val, fun _ ↦ rfl, fun _ ↦ rfl⟩,
   Metric.continuous_iff.2 fun _ ε hε ↦ ⟨ε, hε, fun _ hy ↦ (min_le_left _ _).trans_lt hy⟩,
   Metric.continuous_iff.2 fun _ ε hε ↦
     ⟨min ε (1 / 2), lt_min hε (by norm_num), fun _ hb ↦ by
       rw [TruncatedMetric.dist_eq, min_lt_iff] at hb
       rcases hb with h | h <;>
         [exact h.trans_le (min_le_left _ _); linarith [min_le_right ε (1 / 2)]]⟩⟩
@[simp] theorem truncatedMetricHomeomorph_apply {X : Type*} [MetricSpace X] (x : X) :
    (truncatedMetricHomeomorph X x).val = x := by rfl
@[simp] theorem truncatedMetricHomeomorph_symm_apply {X : Type*} [MetricSpace X]
    (a : TruncatedMetric X) : (truncatedMetricHomeomorph X).symm a = a.val := by rfl
end LocalTopUniformity

/-! ### 4. Polish metric codes and metric covering maps -/
section PolishMetricCodes
/-- Effros space of closed subsets of $\ell^\infty(\mathbb{N}, \mathbb{R})$ (`PolishMetricCode`). -/
structure PolishMetricCode where
  /-- Underlying `Closeds ℓ^∞(ℕ, ℝ)` element. -/
  toCloseds : Closeds ℓ^∞(ℕ, ℝ)
namespace PolishMetricCode
/-- Construct a `PolishMetricCode` from a `Closeds ℓ^∞(ℕ, ℝ)`. -/
noncomputable def ofCloseds (F : Closeds ℓ^∞(ℕ, ℝ)) : PolishMetricCode := ⟨F⟩
/-- Underlying closed set in $\ell^\infty(\mathbb{N}, \mathbb{R})$. -/
noncomputable def toSet (c : PolishMetricCode) : Set ℓ^∞(ℕ, ℝ) := (c.toCloseds : Set ℓ^∞(ℕ, ℝ))
@[simp] theorem toCloseds_ofCloseds (F : Closeds ℓ^∞(ℕ, ℝ)) : (ofCloseds F).toCloseds = F := by rfl
@[simp] theorem toSet_ofCloseds (F : Closeds ℓ^∞(ℕ, ℝ)) :
    (ofCloseds F).toSet = (F : Set ℓ^∞(ℕ, ℝ)) := by rfl
@[ext] theorem ext {c₁ c₂ : PolishMetricCode} (h : c₁.toSet = c₂.toSet) : c₁ = c₂ := by
  cases c₁; cases c₂; congr 1; exact Closeds.ext h
private lemma preimage_hit (U : Set ℓ^∞(ℕ, ℝ)) :
    toCloseds ⁻¹' Descriptive.effrosHitSet U = {c | (c.toSet ∩ U).Nonempty} :=
  Set.ext fun c ↦ by simp [Descriptive.mem_effrosHitSet_iff, toSet]
/-- Effros Borel $\sigma$-algebra on `PolishMetricCode`. -/
noncomputable instance instMeasurableSpace : MeasurableSpace PolishMetricCode :=
  MeasurableSpace.comap toCloseds (Descriptive.effrosMeasurableSpace ℓ^∞(ℕ, ℝ))
theorem instMeasurableSpace_def :
    (inferInstance : MeasurableSpace PolishMetricCode) = MeasurableSpace.generateFrom
      {S | ∃ U : Set ℓ^∞(ℕ, ℝ), IsOpen U ∧ S = {c | (c.toSet ∩ U).Nonempty}} := by
  change MeasurableSpace.comap toCloseds (Descriptive.effrosMeasurableSpace ℓ^∞(ℕ, ℝ)) = _
  rw [Descriptive.effrosMeasurableSpace_def, MeasurableSpace.comap_generateFrom]; congr 1; ext S
  exact ⟨fun ⟨_, ⟨U, hU, rfl⟩, hS⟩ ↦ ⟨U, hU, hS ▸ (preimage_hit U).symm⟩,
    fun ⟨U, hU, hS⟩ ↦ ⟨_, ⟨U, hU, rfl⟩, hS ▸ preimage_hit U⟩⟩
/-- Hit sets of open subsets of $\ell^\infty(\mathbb{N}, \mathbb{R})$ are measurable. -/
theorem measurableSet_hit {U : Set ℓ^∞(ℕ, ℝ)} (hU : IsOpen U) :
    MeasurableSet {c : PolishMetricCode | (c.toSet ∩ U).Nonempty} :=
  preimage_hit U ▸ ⟨Descriptive.effrosHitSet U, Descriptive.measurableSet_effrosHitSet hU, rfl⟩
end PolishMetricCode

/-- Isometry equivalence relation on `PolishMetricCode`. -/
def CodeIsometric (c₁ c₂ : PolishMetricCode) : Prop := Nonempty (c₁.toSet ≃ᵢ c₂.toSet)
theorem codeIsometric_def (c₁ c₂ : PolishMetricCode) :
    CodeIsometric c₁ c₂ = Nonempty (c₁.toSet ≃ᵢ c₂.toSet) := by rfl
theorem CodeIsometric.refl (c : PolishMetricCode) : CodeIsometric c c := ⟨IsometryEquiv.refl _⟩
theorem CodeIsometric.symm {c₁ c₂ : PolishMetricCode} (h : CodeIsometric c₁ c₂) :
    CodeIsometric c₂ c₁ := let ⟨e⟩ := h; ⟨e.symm⟩
theorem CodeIsometric.trans {c₁ c₂ c₃ : PolishMetricCode} (h₁ : CodeIsometric c₁ c₂)
    (h₂ : CodeIsometric c₂ c₃) : CodeIsometric c₁ c₃ :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩
/-- `CodeIsometric` is an equivalence relation on `PolishMetricCode`. -/
theorem equivalence_codeIsometric : Equivalence CodeIsometric :=
  ⟨CodeIsometric.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Embed a separable complete metric space `S` into `PolishMetricCode`. -/
noncomputable def toPolishMetricCode (S : Type*) [MetricSpace S] [CompleteSpace S]
    [SeparableSpace S] : PolishMetricCode :=
  PolishMetricCode.ofCloseds ⟨Set.range (kuratowskiEmbedding S),
    (kuratowskiEmbedding.isometry S).isUniformInducing.isComplete_range.isClosed⟩
@[simp] theorem toPolishMetricCode_toSet (S : Type*) [MetricSpace S] [CompleteSpace S]
    [SeparableSpace S] :
    (toPolishMetricCode S).toSet = Set.range (kuratowskiEmbedding S) := by rfl
/-- Canonical isometry between `S` and `(toPolishMetricCode S).toSet`. -/
noncomputable def toPolishMetricCode_equiv (S : Type*) [MetricSpace S] [CompleteSpace S]
    [SeparableSpace S] : S ≃ᵢ (toPolishMetricCode S).toSet :=
  (kuratowskiEmbedding.isometry S).isometryEquivOnRange
/-- Two Polish metric spaces are isometric iff their codes are `CodeIsometric`. -/
theorem codeIsometric_toPolishMetricCode_iff {S₁ S₂ : Type*} [MetricSpace S₁] [CompleteSpace S₁]
    [SeparableSpace S₁] [MetricSpace S₂] [CompleteSpace S₂] [SeparableSpace S₂] :
    Nonempty (S₁ ≃ᵢ S₂) ↔ CodeIsometric (toPolishMetricCode S₁) (toPolishMetricCode S₂) :=
  ⟨fun ⟨e⟩ ↦ ⟨((toPolishMetricCode_equiv S₁).symm.trans e).trans (toPolishMetricCode_equiv S₂)⟩,
    fun ⟨e⟩ ↦ ⟨((toPolishMetricCode_equiv S₁).trans e).trans (toPolishMetricCode_equiv S₂).symm⟩⟩

/-- Code in `PolishMetricCode` for the scale-normalized closed ball `ScaledClosedBall x r`. -/
noncomputable def scaledBallCode {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    (x : X) (r : {r : ℝ // 0 < r}) : PolishMetricCode := toPolishMetricCode (ScaledClosedBall x r)
theorem scaledBallCode_def {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    (x : X) (r : {r : ℝ // 0 < r}) :
    scaledBallCode x r = toPolishMetricCode (ScaledClosedBall x r) := by rfl
theorem codeIsometric_scaledBallCode_iff {X₁ X₂ : Type*} [MetricSpace X₁] [CompleteSpace X₁]
    [SeparableSpace X₁] [MetricSpace X₂] [CompleteSpace X₂] [SeparableSpace X₂] {x₁ : X₁}
    {r₁ : {r : ℝ // 0 < r}} {x₂ : X₂} {r₂ : {r : ℝ // 0 < r}} :
    Nonempty (ScaledClosedBall x₁ r₁ ≃ᵢ ScaledClosedBall x₂ r₂) ↔
      CodeIsometric (scaledBallCode x₁ r₁) (scaledBallCode x₂ r₂) :=
  codeIsometric_toPolishMetricCode_iff

/-- Radius `ε` witnesses scale-normalized local metric uniformity at `x`. -/
def IsLocalMetricUniformWitness {X : Type*} [MetricSpace X]
    (x : X) (ε : {r : ℝ // 0 < r}) : Prop :=
  ∀ δ : {r : ℝ // 0 < r}, δ.1 < ε.1 → Nonempty (ScaledClosedBall x ε ≃ᵢ ScaledClosedBall x δ)
theorem isLocalMetricUniformWitness_def {X : Type*} [MetricSpace X]
    (x : X) (ε : {r : ℝ // 0 < r}) : IsLocalMetricUniformWitness x ε =
      ∀ δ : {r : ℝ // 0 < r}, δ.1 < ε.1 →
        Nonempty (ScaledClosedBall x ε ≃ᵢ ScaledClosedBall x δ) := by rfl

/-- Scale-normalized local metric code map $\xi^X(x) = \mathrm{scaledBallCode}(x, w(x))$. -/
noncomputable def xiMap {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    (w : X → {r : ℝ // 0 < r}) (x : X) : PolishMetricCode := scaledBallCode x (w x)
theorem xiMap_def {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    (w : X → {r : ℝ // 0 < r}) (x : X) : xiMap w x = scaledBallCode x (w x) := by rfl
/-- Every scale-normalized locally metrically uniform space admits a witness choice `w`. -/
theorem IsLocalMetricUniform.exists_witness {X : Type*} [MetricSpace X]
    (hX : IsLocalMetricUniform X) :
    ∃ w : X → {r : ℝ // 0 < r}, ∀ x : X, IsLocalMetricUniformWitness x (w x) :=
  ⟨fun x ↦ Classical.choose (hX x), fun x ↦ Classical.choose_spec (hX x)⟩
/-- Any smaller radius `δ < w x` produces a code isometric to `xiMap w x`. -/
theorem xiMap_codeIsometric_of_lt {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    {w : X → {r : ℝ // 0 < r}} (hw : ∀ x : X, IsLocalMetricUniformWitness x (w x)) {x : X}
    {δ : {r : ℝ // 0 < r}} (hδ : δ.1 < (w x).1) :
    CodeIsometric (xiMap w x) (scaledBallCode x δ) := codeIsometric_scaledBallCode_iff.1 (hw x δ hδ)

/-- Distance preservation of `f : X' → X` restricted to a subset `s : Set X'`. -/
def IsometryOn {X' X : Type*} [PseudoMetricSpace X'] [PseudoMetricSpace X]
    (f : X' → X) (s : Set X') : Prop :=
  ∀ ⦃x y : X'⦄, x ∈ s → y ∈ s → dist (f x) (f y) = dist x y
theorem isometryOn_def {X' X : Type*} [PseudoMetricSpace X'] [PseudoMetricSpace X]
    (f : X' → X) (s : Set X') :
    IsometryOn f s = ∀ ⦃x y : X'⦄, x ∈ s → y ∈ s → dist (f x) (f y) = dist x y := by rfl

/-- A metric covering map: a covering map $f : X' \to X$ that is a local isometry. -/
def IsMetricCoveringMap {X' X : Type*} [MetricSpace X'] [MetricSpace X] (f : X' → X) : Prop :=
  IsCoveringMap f ∧ ∀ x' : X', ∃ r > 0, IsometryOn f (Metric.ball x' r)
theorem isMetricCoveringMap_def {X' X : Type*} [MetricSpace X'] [MetricSpace X] (f : X' → X) :
    IsMetricCoveringMap f =
      (IsCoveringMap f ∧ ∀ x' : X', ∃ r > 0, IsometryOn f (Metric.ball x' r)) := by rfl

/-- A metric covering map restricts to an isometry between small closed balls. -/
theorem isometry_closedBall_of_isMetricCoveringMap {X' X : Type*} [MetricSpace X'] [MetricSpace X]
    {f : X' → X} (hf : IsMetricCoveringMap f) (x' : X') : ∃ ε > 0, ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      Nonempty (Metric.closedBall x' δ ≃ᵢ Metric.closedBall (f x') δ) := by
  obtain ⟨r, hr, hiso⟩ := hf.2 x'; have hloc := hf.1.isLocalHomeomorph
  let e := hloc.localInverseAt x'
  have hfx' : f x' ∈ e.source := hloc.apply_self_mem_localInverseAt_source
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.1 e.open_source (f x') hfx'
  have hc := e.continuousOn.continuousAt (e.open_source.mem_nhds hfx')
  rw [Metric.continuousAt_iff, hloc.localInverseAt_apply_self] at hc
  obtain ⟨r₂, hr₂, hsub₂⟩ := hc r hr
  refine ⟨min r (min r₁ r₂) / 2, half_pos (lt_min hr (lt_min hr₁ hr₂)), fun δ _ hδε ↦ ?_⟩
  have hm : δ < min r (min r₁ r₂) := hδε.trans_lt (half_lt_self (lt_min hr (lt_min hr₁ hr₂)))
  have ha : ∀ {z}, z ∈ Metric.closedBall x' δ → z ∈ Metric.ball x' r := fun hz ↦
    (Metric.mem_closedBall.1 hz).trans_lt (hm.trans_le (min_le_left _ _))
  have he : ∀ {y}, y ∈ Metric.closedBall (f x') δ → f (e y) = y ∧ e y ∈ Metric.ball x' r :=
    fun hy ↦ ⟨hloc.apply_localInverseAt_of_mem (hsub₁ ((Metric.mem_closedBall.1 hy).trans_lt
      (hm.trans_le ((min_le_right _ _).trans (min_le_left _ _))))), hsub₂
      ((Metric.mem_closedBall.1 hy).trans_lt
        (hm.trans_le ((min_le_right _ _).trans (min_le_right _ _))))⟩
  let fwd : Metric.closedBall x' δ → Metric.closedBall (f x') δ := fun a ↦ ⟨f a.1, by
    rw [Metric.mem_closedBall, hiso (ha a.2) (Metric.mem_ball_self hr)]
    exact Metric.mem_closedBall.1 a.2⟩
  refine ⟨⟨⟨fwd, fun b ↦ ⟨e b.1, by
      rw [Metric.mem_closedBall, ← hiso (he b.2).2 (Metric.mem_ball_self hr), (he b.2).1]
      exact Metric.mem_closedBall.1 b.2⟩,
    fun a ↦ Subtype.ext (eq_of_dist_eq_zero <| by
      rw [← hiso (he (fwd a).2).2 (ha a.2), (he (fwd a).2).1, dist_self]),
    fun b ↦ Subtype.ext (he b.2).1⟩, Isometry.of_dist_eq fun a b ↦ hiso (ha a.2) (ha b.2)⟩⟩

/-- A metric covering map induces scale-normalized closed-ball isometries for small `δ`. -/
theorem scaledClosedBall_isometry_of_isMetricCoveringMap {X' X : Type*} [MetricSpace X']
    [MetricSpace X] {f : X' → X} (hf : IsMetricCoveringMap f) (x' : X') : ∃ ε > 0,
      ∀ δ : {r : ℝ // 0 < r}, δ.1 ≤ ε →
        Nonempty (ScaledClosedBall x' δ ≃ᵢ ScaledClosedBall (f x') δ) := by
  obtain ⟨ε, hε, hball⟩ := isometry_closedBall_of_isMetricCoveringMap hf x'
  refine ⟨ε, hε, fun δ hδ ↦ ?_⟩; obtain ⟨e⟩ := hball δ.1 δ.2 hδ
  exact ⟨⟨⟨fun a ↦ ⟨(e ⟨a.val, a.mem⟩).1, (e ⟨a.val, a.mem⟩).2⟩,
      fun b ↦ ⟨(e.symm ⟨b.val, b.mem⟩).1, (e.symm ⟨b.val, b.mem⟩).2⟩,
      fun a ↦ ScaledClosedBall.ext (congrArg Subtype.val (e.left_inv ⟨a.val, a.mem⟩)),
      fun b ↦ ScaledClosedBall.ext (congrArg Subtype.val (e.apply_symm_apply ⟨b.val, b.mem⟩))⟩,
    Isometry.of_dist_eq fun a b ↦ by
      simp only [ScaledClosedBall.dist_eq]
      exact congrArg (δ.1⁻¹ * ·) (e.dist_eq ⟨a.val, a.mem⟩ ⟨b.val, b.mem⟩)⟩⟩

/-- The quotient map $\mathbb{R} \to S^1_p$ is a metric covering map for any $p > 0$. -/
theorem isMetricCoveringMap_addCircle_coe {p : ℝ} [Fact (0 < p)] :
    IsMetricCoveringMap ((↑) : ℝ → AddCircle p) := by
  refine ⟨AddCircle.isCoveringMap_coe (p := p),
    fun x' ↦ ⟨p / 4, div_pos Fact.out (by norm_num), fun a b ha hb ↦ ?_⟩⟩
  have h1 := mem_real_closedBall (Metric.ball_subset_closedBall ha)
  have h2 := mem_real_closedBall (Metric.ball_subset_closedBall hb)
  rw [addCircle_dist_eq Fact.out ((abs_sub_le a x' b).trans
    (by rw [abs_sub_comm x' b]; linarith)), Real.dist_eq]

/-- Unscaled balls $\bar B_{\mathbb{R}}(x', 1/8)$ and $\bar B_{S^1}([x'], 1/4)$ are not
isometric. -/
theorem not_nonempty_closedBall_isometryEquiv_real_addCircle (x' : ℝ) :
    ¬ Nonempty (Metric.closedBall x' (1 / 8 : ℝ) ≃ᵢ
      Metric.closedBall (x' : AddCircle (1 : ℝ)) (1 / 4)) := by
  rintro ⟨e⟩
  have hmem : ∀ s : ℝ, |s| = 1 / 4 →
      ((x' + s : ℝ) : AddCircle (1 : ℝ)) ∈ Metric.closedBall (x' : AddCircle (1 : ℝ)) (1 / 4) :=
    fun s hs ↦ by
      rw [Metric.mem_closedBall, addCircle_dist_eq (p := 1) one_pos
        (by rw [add_sub_cancel_left]; linarith), add_sub_cancel_left]; linarith
  let a : Metric.closedBall (x' : AddCircle (1 : ℝ)) (1 / 4) := ⟨_, hmem (1 / 4) (by norm_num)⟩
  let b : Metric.closedBall (x' : AddCircle (1 : ℝ)) (1 / 4) := ⟨_, hmem (-(1 / 4)) (by norm_num)⟩
  have hab : dist a b = 1 / 2 := by
    change dist ((x' + 1 / 4 : ℝ) : AddCircle (1 : ℝ))
      ((x' + -(1 / 4) : ℝ) : AddCircle (1 : ℝ)) = 1 / 2
    rw [addCircle_dist_eq (p := 1) one_pos (by norm_num)]; norm_num
  have hsymm : dist (e.symm a).1 (e.symm b).1 = 1 / 2 := (e.symm.dist_eq a b).trans hab
  linarith [dist_triangle (e.symm a).1 x' (e.symm b).1,
    Metric.mem_closedBall.1 (e.symm a).2, Metric.mem_closedBall'.1 (e.symm b).2]

/-- Scale-normalized codes at $x' \in \mathbb{R}$ (radius $1/8$) and $[x'] \in S^1$ (radius $1/4$)
are `CodeIsometric`. -/
theorem codeIsometric_scaledBallCode_real_addCircle (x' : ℝ) :
    CodeIsometric (scaledBallCode x' ⟨1 / 8, by norm_num⟩)
      (scaledBallCode (x' : AddCircle (1 : ℝ)) ⟨1 / 4, by norm_num⟩) :=
  codeIsometric_scaledBallCode_iff.1
    ⟨(ScaledClosedBall.realRescaleEquiv x' ⟨1 / 8, by norm_num⟩ ⟨1 / 4, by norm_num⟩).trans
      (ScaledClosedBall.addCircleEquiv (p := 1) x' (by norm_num : (1 / 4 : ℝ) ≤ 1 / 4))⟩
end PolishMetricCodes
end Papers.arxiv_2402_18323
