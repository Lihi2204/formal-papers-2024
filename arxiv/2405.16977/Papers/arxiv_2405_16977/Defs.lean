module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Popławski, "All iterated function
   systems are Lipschitz up to an equivalent metric", arXiv:2405.16977v1,
   https://arxiv.org/abs/2405.16977. Original paper copyright (c) 2024 Michał Popławski, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
# Core Definitions for Metric Remetrization of Iterated Function Systems

This module defines the fundamental objects studied in Michał Popławski's preprint
*All iterated function systems are Lipschitz up to an equivalent metric* (`arXiv:2405.16977`):
the Lipschitz constant of a self-map and of a function family, topological and Lipschitz
equivalence of metrics, iterated function systems and Hutchinson operators, family compositions
and iterates, the standard bounded metric `d / (d + 1)`, and the generalized joint spectral
radius.

## Main declarations

* `Papers.arxiv_2405_16977.lipConst`: the Lipschitz constant $L_d(f) \in [0, \infty]$ of a
  self-map $f : X \to X$.
* `Papers.arxiv_2405_16977.familyLipConst`: the supremum Lipschitz constant $L_d(\mathcal{F})$
  of a family $\mathcal{F}$ of self-maps.
* `Papers.arxiv_2405_16977.AreTopEquivMetrics`: topological equivalence of two metric structures
  on the same carrier type.
* `Papers.arxiv_2405_16977.AreLipEquivMetrics`: Lipschitz equivalence of two metric structures
  on the same carrier type.
* `Papers.arxiv_2405_16977.IsIFS`, `Papers.arxiv_2405_16977.hutchinsonOp`,
  `Papers.arxiv_2405_16977.IsAttractor`: finite continuous iterated function systems, their
  Hutchinson operators, and attractors in the Hausdorff metric.
* `Papers.arxiv_2405_16977.familyComp`, `Papers.arxiv_2405_16977.familyPow`: composition of
  families of self-maps and $n$-fold family iterates $\mathcal{F}^n$.
* `Papers.arxiv_2405_16977.boundedDist`, `Papers.arxiv_2405_16977.boundedMetric`: the
  bounded equivalent metric $\tilde{d}(x, y) = d(x, y) / (d(x, y) + 1)$.
* `Papers.arxiv_2405_16977.genJointSpectralRadius`: the generalized joint spectral radius
  $r_d(\mathcal{F}) = \liminf_{n \to \infty} L_d(\mathcal{F}^{n+1})^{1/(n+1)}$.

## Source correspondence

* Section 1 (`main.tex`, lines 95–108): Lipschitz constants,
  Hausdorff metric, iterated function systems, Hutchinson operator, attractors, and
  Question 2 of Leśniak–Snigireva–Strobin–Vince.
* Section 2 (`main.tex`, lines 155–167): pointwise and uniform
  equicontinuity, family composition $\mathcal{F} \circ \mathcal{G}$, and iterates $\mathcal{F}^n$.
* Section 3 (`main.tex`, line 204): the bounded metric
  substitution $d \mapsto d / (d + 1)$.
* Section 4 (`main.tex`, lines 264–267): generalized joint
  spectral radius and Lipschitz equivalence of metrics.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_16977

section LipschitzConstants

variable {X : Type*} [MetricSpace X]

/-- The Lipschitz constant $L_d(f) = \sup \{ d(f(x), f(y)) / d(x, y) \mid x \neq y \}$ of a
self-map $f : X \to X$, valued in $[0, \infty]$. -/
noncomputable def lipConst (f : X → X) : ℝ≥0∞ :=
  ⨆ (x : X) (y : X) (_ : x ≠ y), ENNReal.ofReal (dist (f x) (f y) / dist x y)

/-- Unfolding lemma for `lipConst`. -/
theorem lipConst_def (f : X → X) :
    lipConst f = ⨆ (x : X) (y : X) (_ : x ≠ y), ENNReal.ofReal (dist (f x) (f y) / dist x y) := by
  unfold lipConst
  rfl

/-- `lipConst f` is bounded by `ENNReal.ofReal C` (for `0 ≤ C`) if and only if
`dist (f x) (f y) ≤ C * dist x y` for all `x, y : X`. -/
theorem lipConst_le_ofReal_iff {f : X → X} {C : ℝ} (hC : 0 ≤ C) :
    lipConst f ≤ ENNReal.ofReal C ↔ ∀ x y : X, dist (f x) (f y) ≤ C * dist x y := by
  rw [lipConst_def]
  simp only [iSup_le_iff]
  constructor
  · intro h x y
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · have h1 := h x y hxy
      have hpos : 0 < dist x y := dist_pos.mpr hxy
      rw [ENNReal.ofReal_le_ofReal_iff hC] at h1
      exact (div_le_iff₀ hpos).mp h1
  · intro h x y hxy
    apply ENNReal.ofReal_le_ofReal
    exact (div_le_iff₀ (dist_pos.mpr hxy)).mpr (h x y)

/-- `lipConst f ≤ K` for `K : ℝ≥0` if and only if `LipschitzWith K f`. -/
theorem lipConst_le_coe_iff {f : X → X} {K : ℝ≥0} :
    lipConst f ≤ K ↔ LipschitzWith K f := by
  rw [← ENNReal.ofReal_coe_nnreal, lipConst_le_ofReal_iff K.coe_nonneg]
  simp [lipschitzWith_iff_dist_le_mul]

/-- The Lipschitz constant of a family $\mathcal{F}$ of self-maps,
$L_d(\mathcal{F}) = \sup_{f \in \mathcal{F}} L_d(f) \in [0, \infty]$. -/
noncomputable def familyLipConst (ℱ : Set (X → X)) : ℝ≥0∞ :=
  ⨆ f ∈ ℱ, lipConst f

/-- Unfolding lemma for `familyLipConst`. -/
theorem familyLipConst_def (ℱ : Set (X → X)) :
    familyLipConst ℱ = ⨆ f ∈ ℱ, lipConst f := by
  unfold familyLipConst
  rfl

/-- `familyLipConst ℱ` is bounded by `ENNReal.ofReal C` (for `0 ≤ C`) if and only if every
`f ∈ ℱ` satisfies `dist (f x) (f y) ≤ C * dist x y` for all `x, y : X`. -/
theorem familyLipConst_le_ofReal_iff {ℱ : Set (X → X)} {C : ℝ} (hC : 0 ≤ C) :
    familyLipConst ℱ ≤ ENNReal.ofReal C ↔
      ∀ f ∈ ℱ, ∀ x y : X, dist (f x) (f y) ≤ C * dist x y := by
  rw [familyLipConst_def]
  simp only [iSup_le_iff, lipConst_le_ofReal_iff hC]

/-- `familyLipConst ℱ ≤ K` for `K : ℝ≥0` if and only if every `f ∈ ℱ` is `K`-Lipschitz. -/
theorem familyLipConst_le_coe_iff {ℱ : Set (X → X)} {K : ℝ≥0} :
    familyLipConst ℱ ≤ K ↔ ∀ f ∈ ℱ, LipschitzWith K f := by
  rw [familyLipConst_def]
  simp only [iSup_le_iff, lipConst_le_coe_iff]

end LipschitzConstants

section MetricEquivalence

variable {X : Type*}

/-- Two metric space structures on the same carrier type `X` are topologically equivalent when
they induce the same topology on `X`. -/
def AreTopEquivMetrics (m₁ m₂ : MetricSpace X) : Prop :=
  m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace

/-- Unfolding lemma for `AreTopEquivMetrics`. -/
theorem areTopEquivMetrics_def (m₁ m₂ : MetricSpace X) :
    AreTopEquivMetrics m₁ m₂ ↔
      m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace := by
  unfold AreTopEquivMetrics
  exact Iff.rfl

/-- Reflexivity of topological equivalence of metrics. -/
theorem AreTopEquivMetrics.refl (m : MetricSpace X) : AreTopEquivMetrics m m := by
  rw [areTopEquivMetrics_def]

/-- Symmetry of topological equivalence of metrics. -/
theorem AreTopEquivMetrics.symm {m₁ m₂ : MetricSpace X} (h : AreTopEquivMetrics m₁ m₂) :
    AreTopEquivMetrics m₂ m₁ := by
  rw [areTopEquivMetrics_def] at h ⊢
  exact h.symm

/-- Transitivity of topological equivalence of metrics. -/
theorem AreTopEquivMetrics.trans {m₁ m₂ m₃ : MetricSpace X}
    (h₁₂ : AreTopEquivMetrics m₁ m₂) (h₂₃ : AreTopEquivMetrics m₂ m₃) :
    AreTopEquivMetrics m₁ m₃ := by
  rw [areTopEquivMetrics_def] at h₁₂ h₂₃ ⊢
  exact h₁₂.trans h₂₃

/-- Two metric space structures on `X` are Lipschitz equivalent when both identity maps
`(X, m₁) → (X, m₂)` and `(X, m₂) → (X, m₁)` are Lipschitz, i.e. there exist `c, C > 0` with
`c * d₁(x, y) ≤ d₂(x, y) ≤ C * d₁(x, y)` for all `x, y : X`. -/
def AreLipEquivMetrics (m₁ m₂ : MetricSpace X) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ x y : X,
      c * @dist X m₁.toDist x y ≤ @dist X m₂.toDist x y ∧
      @dist X m₂.toDist x y ≤ C * @dist X m₁.toDist x y

/-- Unfolding lemma for `AreLipEquivMetrics`. -/
theorem areLipEquivMetrics_def (m₁ m₂ : MetricSpace X) :
    AreLipEquivMetrics m₁ m₂ ↔
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ x y : X,
          c * @dist X m₁.toDist x y ≤ @dist X m₂.toDist x y ∧
          @dist X m₂.toDist x y ≤ C * @dist X m₁.toDist x y := by
  unfold AreLipEquivMetrics
  exact Iff.rfl

/-- Reflexivity of Lipschitz equivalence of metrics. -/
theorem AreLipEquivMetrics.refl (m : MetricSpace X) : AreLipEquivMetrics m m := by
  rw [areLipEquivMetrics_def]
  exact ⟨1, 1, zero_lt_one, zero_lt_one, fun x y ↦ by simp⟩

/-- Symmetry of Lipschitz equivalence of metrics. -/
theorem AreLipEquivMetrics.symm {m₁ m₂ : MetricSpace X} (h : AreLipEquivMetrics m₁ m₂) :
    AreLipEquivMetrics m₂ m₁ := by
  rw [areLipEquivMetrics_def] at h ⊢
  rcases h with ⟨c, C, hc, hC, hbound⟩
  refine ⟨C⁻¹, c⁻¹, inv_pos.mpr hC, inv_pos.mpr hc, fun x y ↦ ?_⟩
  rcases hbound x y with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · rw [inv_mul_le_iff₀ hC]
    linarith
  · rw [le_inv_mul_iff₀ hc]
    linarith

/-- Lipschitz equivalence of metrics implies topological equivalence. -/
theorem AreLipEquivMetrics.toTopEquiv {m₁ m₂ : MetricSpace X} (h : AreLipEquivMetrics m₁ m₂) :
    AreTopEquivMetrics m₁ m₂ := by
  rw [areLipEquivMetrics_def] at h
  rw [areTopEquivMetrics_def]
  rcases h with ⟨c, C, hc, hC, hbound⟩
  have hopen₁ : ∀ s : Set X, @IsOpen X m₁.toUniformSpace.toTopologicalSpace s ↔
      ∀ x ∈ s, ∃ ε > 0, ∀ y, @dist X m₁.toDist y x < ε → y ∈ s := by
    intro s
    let _ : MetricSpace X := m₁
    exact Metric.isOpen_iff
  have hopen₂ : ∀ s : Set X, @IsOpen X m₂.toUniformSpace.toTopologicalSpace s ↔
      ∀ x ∈ s, ∃ ε > 0, ∀ y, @dist X m₂.toDist y x < ε → y ∈ s := by
    intro s
    let _ : MetricSpace X := m₂
    exact Metric.isOpen_iff
  ext s
  rw [hopen₁ s, hopen₂ s]
  constructor
  · intro hs x hx
    rcases hs x hx with ⟨ε, hε, hball⟩
    refine ⟨c * ε, mul_pos hc hε, fun y hy ↦ hball y ?_⟩
    have hmul : c * @dist X m₁.toDist y x < c * ε := lt_of_le_of_lt (hbound y x).1 hy
    exact (mul_lt_mul_iff_right₀ hc).mp hmul
  · intro hs x hx
    rcases hs x hx with ⟨ε, hε, hball⟩
    refine ⟨ε / C, div_pos hε hC, fun y hy ↦ hball y ?_⟩
    calc @dist X m₂.toDist y x
      _ ≤ C * @dist X m₁.toDist y x := (hbound y x).2
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hy hC
      _ = ε := mul_div_cancel₀ ε hC.ne'

end MetricEquivalence

section IFSAndFamilyPowers

variable {X : Type*}

/-- A finite family $\mathcal{F} \subset C(X, X)$ of continuous self-maps on a topological
space $X$ is an iterated function system (IFS). -/
def IsIFS [TopologicalSpace X] (ℱ : Set (X → X)) : Prop :=
  ℱ.Finite ∧ ∀ f ∈ ℱ, Continuous f

/-- Unfolding lemma for `IsIFS`. -/
theorem isIFS_iff [TopologicalSpace X] (ℱ : Set (X → X)) :
    IsIFS ℱ ↔ ℱ.Finite ∧ ∀ f ∈ ℱ, Continuous f := by
  unfold IsIFS
  exact Iff.rfl

/-- The Hutchinson operator $F(A) = \bigcup_{f \in \mathcal{F}} f(A)$ associated to a family
$\mathcal{F}$ of self-maps on $X$. -/
def hutchinsonOp (ℱ : Set (X → X)) (A : Set X) : Set X :=
  ⋃ f ∈ ℱ, f '' A

/-- Evaluation lemma for `hutchinsonOp`. -/
@[simp]
theorem mem_hutchinsonOp {ℱ : Set (X → X)} {A : Set X} {y : X} :
    y ∈ hutchinsonOp ℱ A ↔ ∃ f ∈ ℱ, ∃ x ∈ A, f x = y := by
  unfold hutchinsonOp
  simp

/-- A nonempty compact subset $A \subset X$ is an attractor of an IFS $\mathcal{F}$ if
$F(A) = A$ and $F^{[k]}(K) \to A$ in the Hausdorff metric as $k \to \infty$ for every nonempty
compact set $K \subset X$. -/
def IsAttractor [MetricSpace X] (ℱ : Set (X → X)) (A : Set X) : Prop :=
  IsCompact A ∧ A.Nonempty ∧ hutchinsonOp ℱ A = A ∧
    ∀ K : Set X, IsCompact K → K.Nonempty →
      Tendsto (fun k ↦ Metric.hausdorffDist ((hutchinsonOp ℱ)^[k] K) A) atTop (𝓝 0)

/-- Composition of two families of self-maps:
$\mathcal{F} \circ \mathcal{G} = \{ f \circ g \mid f \in \mathcal{F},\ g \in \mathcal{G} \}$. -/
def familyComp (ℱ 𝒢 : Set (X → X)) : Set (X → X) :=
  {h | ∃ f ∈ ℱ, ∃ g ∈ 𝒢, h = f ∘ g}

/-- Membership characterization for `familyComp`. -/
@[simp]
theorem mem_familyComp {ℱ 𝒢 : Set (X → X)} {h : X → X} :
    h ∈ familyComp ℱ 𝒢 ↔ ∃ f ∈ ℱ, ∃ g ∈ 𝒢, h = f ∘ g := by
  unfold familyComp
  exact Iff.rfl

/-- If `f ∈ ℱ` and `g ∈ 𝒢`, then `f ∘ g ∈ familyComp ℱ 𝒢`. -/
theorem comp_mem_familyComp {ℱ 𝒢 : Set (X → X)} {f g : X → X} (hf : f ∈ ℱ) (hg : g ∈ 𝒢) :
    f ∘ g ∈ familyComp ℱ 𝒢 :=
  mem_familyComp.mpr ⟨f, hf, g, hg, rfl⟩

/-- The $n$-fold iterate $\mathcal{F}^n$ of a family $\mathcal{F}$ of self-maps, defined
recursively by $\mathcal{F}^0 = \{\mathrm{id}\}$ and
$\mathcal{F}^{n+1} = \mathcal{F} \circ \mathcal{F}^n$. -/
def familyPow (ℱ : Set (X → X)) : ℕ → Set (X → X)
  | 0 => {id}
  | n + 1 => familyComp ℱ (familyPow ℱ n)

/-- Zeroth iterate of a family of self-maps. -/
@[simp]
theorem familyPow_zero (ℱ : Set (X → X)) : familyPow ℱ 0 = {id} := by
  unfold familyPow
  rfl

/-- Successor iterate of a family of self-maps. -/
@[simp]
theorem familyPow_succ (ℱ : Set (X → X)) (n : ℕ) :
    familyPow ℱ (n + 1) = familyComp ℱ (familyPow ℱ n) := by
  rw [familyPow]

/-- First iterate $\mathcal{F}^1 = \mathcal{F}$. -/
theorem familyPow_one (ℱ : Set (X → X)) : familyPow ℱ 1 = ℱ := by
  ext h
  simp only [familyPow_succ, familyPow_zero, mem_familyComp, mem_singleton_iff]
  constructor
  · rintro ⟨f, hf, g, rfl, rfl⟩
    exact hf
  · intro hh
    exact ⟨h, hh, id, rfl, rfl⟩

/-- Pre-composing `h ∈ familyPow ℱ n` with `g ∈ ℱ` yields `h ∘ g ∈ familyPow ℱ (n + 1)`. -/
theorem comp_mem_familyPow_succ {ℱ : Set (X → X)} {n : ℕ} {h g : X → X}
    (hh : h ∈ familyPow ℱ n) (hg : g ∈ ℱ) :
    h ∘ g ∈ familyPow ℱ (n + 1) := by
  induction n generalizing h with
  | zero =>
    rw [familyPow_zero, mem_singleton_iff] at hh
    subst hh
    rw [familyPow_one]
    exact hg
  | succ n ih =>
    rw [familyPow_succ, mem_familyComp] at hh
    rcases hh with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    rw [Function.comp_assoc]
    exact comp_mem_familyComp hf₁ (ih hf₂)

/-- The $n$-fold iterate `f^[n]` of a single member `f ∈ ℱ` belongs to `familyPow ℱ n`. -/
theorem iterate_mem_familyPow {ℱ : Set (X → X)} {f : X → X} (hf : f ∈ ℱ) (n : ℕ) :
    f^[n] ∈ familyPow ℱ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ']
    exact comp_mem_familyComp hf ih

/-- Generalized joint spectral radius
$r_d(\mathcal{F}) = \liminf_{n \to \infty} (L_d(\mathcal{F}^{n+1}))^{1/(n+1)} \in [0, \infty]$. -/
noncomputable def genJointSpectralRadius [MetricSpace X] (ℱ : Set (X → X)) : ℝ≥0∞ :=
  Filter.liminf (fun n : ℕ ↦ (familyLipConst (familyPow ℱ (n + 1))) ^ ((1 : ℝ) / (n + 1))) atTop

/-- Unfolding lemma for `genJointSpectralRadius`. -/
theorem genJointSpectralRadius_def [MetricSpace X] (ℱ : Set (X → X)) :
    genJointSpectralRadius ℱ =
      Filter.liminf (fun n : ℕ ↦ (familyLipConst (familyPow ℱ (n + 1))) ^ ((1 : ℝ) / (n + 1)))
        atTop := by
  unfold genJointSpectralRadius
  rfl

end IFSAndFamilyPowers

section BoundedDistance

variable {X : Type*} [MetricSpace X]

/-- The standard bounded distance function $\tilde{d}(x, y) = d(x, y) / (d(x, y) + 1)$. -/
noncomputable def boundedDist (x y : X) : ℝ :=
  dist x y / (dist x y + 1)

/-- Unfolding lemma for `boundedDist`. -/
theorem boundedDist_def (x y : X) :
    boundedDist x y = dist x y / (dist x y + 1) := by
  unfold boundedDist
  rfl

/-- Nonnegativity of `boundedDist`. -/
theorem boundedDist_nonneg (x y : X) : 0 ≤ boundedDist x y := by
  rw [boundedDist_def]
  exact div_nonneg dist_nonneg (by linarith [dist_nonneg (x := x) (y := y)])

/-- Strict upper bound `boundedDist x y < 1`. -/
theorem boundedDist_lt_one (x y : X) : boundedDist x y < 1 := by
  rw [boundedDist_def, div_lt_one (by linarith [dist_nonneg (x := x) (y := y)])]
  linarith

/-- Upper bound `boundedDist x y ≤ 1`. -/
theorem boundedDist_le_one (x y : X) : boundedDist x y ≤ 1 :=
  (boundedDist_lt_one x y).le

/-- Upper bound `boundedDist x y ≤ dist x y`. -/
theorem boundedDist_le_dist (x y : X) : boundedDist x y ≤ dist x y := by
  rw [boundedDist_def, div_le_iff₀ (by linarith [dist_nonneg (x := x) (y := y)])]
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- `boundedDist x x = 0`. -/
@[simp]
theorem boundedDist_self (x : X) : boundedDist x x = 0 := by
  simp [boundedDist_def]

/-- Symmetry of `boundedDist`. -/
theorem boundedDist_comm (x y : X) : boundedDist x y = boundedDist y x := by
  simp [boundedDist_def, dist_comm]

/-- `boundedDist x y = 0` implies `x = y`. -/
theorem eq_of_boundedDist_eq_zero {x y : X} (h : boundedDist x y = 0) : x = y := by
  rw [boundedDist_def, div_eq_zero_iff] at h
  rcases h with h0 | h1
  · exact dist_eq_zero.mp h0
  · linarith [dist_nonneg (x := x) (y := y)]

/-- Monotonicity of `t ↦ t / (t + 1)` on `[0, ∞)`. -/
theorem boundedDist_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (a + 1) ≤ b / (b + 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Triangle inequality for `boundedDist`. -/
theorem boundedDist_triangle (x y z : X) :
    boundedDist x z ≤ boundedDist x y + boundedDist y z := by
  have h1 : boundedDist x z ≤ (dist x y + dist y z) / (dist x y + dist y z + 1) :=
    boundedDist_mono dist_nonneg (dist_triangle x y z)
  have h2 : (dist x y + dist y z) / (dist x y + dist y z + 1) ≤
      boundedDist x y + boundedDist y z := by
    rw [boundedDist_def, boundedDist_def]
    have ha : 0 ≤ dist x y := dist_nonneg
    have hb : 0 ≤ dist y z := dist_nonneg
    have hden1 : 0 < dist x y + dist y z + 1 := by linarith
    have hden2 : 0 < dist x y + 1 := by linarith
    have hden3 : 0 < dist y z + 1 := by linarith
    rw [div_add_div _ _ hden2.ne' hden3.ne', div_le_div_iff₀ hden1 (mul_pos hden2 hden3)]
    have hprod : 0 ≤ dist x y * dist y z * (2 + dist x y + dist y z) := by positivity
    linarith
  exact h1.trans h2

end BoundedDistance

section BoundedMetric

/-- The bounded metric space structure on `X` induced by
$\tilde{d}(x, y) = d(x, y) / (d(x, y) + 1)$. -/
@[instance_reducible]
noncomputable def boundedMetric (X : Type*) [MetricSpace X] : MetricSpace X :=
  MetricSpace.ofDistTopology boundedDist boundedDist_self boundedDist_comm boundedDist_triangle
    (fun s ↦ by
      rw [Metric.isOpen_iff]
      constructor
      · intro hs x hx
        rcases hs x hx with ⟨ε, hε, hball⟩
        let r : ℝ := min (1 / 2) (ε / (ε + 1))
        have hr : 0 < r := lt_min (by norm_num) (div_pos hε (by linarith))
        refine ⟨r, hr, fun y hy ↦ hball (Metric.mem_ball.mpr ?_)⟩
        have hy1 : boundedDist x y < 1 / 2 := lt_of_lt_of_le hy (min_le_left _ _)
        have hy2 : boundedDist x y < ε / (ε + 1) := lt_of_lt_of_le hy (min_le_right _ _)
        rw [boundedDist_def, div_lt_div_iff₀ (by linarith [dist_nonneg (x := x) (y := y)])
          (by linarith)] at hy2
        rw [dist_comm]
        nlinarith
      · intro hs x hx
        rcases hs x hx with ⟨ε, hε, hball⟩
        refine ⟨ε, hε, fun y hy ↦ hball y ?_⟩
        rw [Metric.mem_ball, dist_comm] at hy
        exact lt_of_le_of_lt (boundedDist_le_dist x y) hy)
    (fun {x y} h ↦ eq_of_boundedDist_eq_zero h)

/-- The distance of `boundedMetric X` equals `boundedDist`. -/
@[simp]
theorem dist_boundedMetric {X : Type*} [MetricSpace X] (x y : X) :
    @dist X (boundedMetric X).toDist x y = boundedDist x y := by
  unfold boundedMetric
  rfl

/-- `boundedMetric X` is topologically equivalent to the original metric on `X`. -/
theorem areTopEquivMetrics_boundedMetric {X : Type*} (m : MetricSpace X) :
    @AreTopEquivMetrics X (@boundedMetric X m) m := by
  rw [areTopEquivMetrics_def]
  unfold boundedMetric
  rfl

end BoundedMetric

end Papers.arxiv_2405_16977
