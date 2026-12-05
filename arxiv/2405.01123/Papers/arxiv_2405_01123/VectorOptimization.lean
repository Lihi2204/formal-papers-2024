module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "On some global implicit
   function theorems for set-valued inclusions with applications to parametric vector
   optimization", arXiv:2405.01123, https://arxiv.org/abs/2405.01123v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2405_01123.Constrained

/-!
# Parametric Vector Optimization, Cone Decrease, and Global Ideal Solvability

This module formalizes the foundational framework and global ideal solvability theory of Section 4
of Amos Uderzo, *"On some global implicit function theorems for set-valued inclusions with
applications to parametric vector optimization"* (`arXiv:2405.01123v1`), in Lean 4 under standard
Lean axioms.

Given a parameter space `P`, a feasible-region multifunction `R : P → Set X`, a cone multifunction
`C : P → Set Y`, and a vector objective `f : P → X → Y`, the parameterized vector optimization
problem `(VOP_p)` seeks global ideal efficient points `x ∈ R p` satisfying `f p x ≤_{C p} f p z`
(equivalently `f p z - f p x ∈ C p`) for all `z ∈ R p`.

It develops:
1. **Cone orderings, ideal efficient solution sets, objective-difference multifunctions, and
   single-valued ideal values** (`coneLe`, `vopMap`, `ieSol`, `idealValueSet`, `idealValue`),
   proving the reformulation `csviSol C (vopMap f R) R p = ieSol C f R p`, single-valuedness of
   `idealValueSet` under pointedness of `C p`, and the pointed excess bound
   `Metric.hausdorffESemidist (vopMap f R p x) (C p) ≤ edist (idealValue C f R p) (f p x)`.
2. **Metric `C`-decrease and exact decrease bounds** (`IsConeDecreasingWithAt`,
   `IsConeDecreasingAt`, `IsConeDecreasing`, `exactConeDecreaseBound`, `vopDecreaseConst`),
   establishing the direct geometric characterization `B[g(u); α r] ⊆ B[g(x₀) - C; r]` and
   transferring exact `C`-decrease bounds of `f p` to exact `C`-increase bounds of `vopMap f R p`.
3. **Global ideal solvability and quantitative error bounds** (`global_ideal_solvability_of_le`,
   `nonempty_ieSol`, `global_ideal_solvability`, `infDist_ieSol_le`) on finite-dimensional
   Euclidean spaces under `C(p)`-bounded closed feasible images, `1 < vopDecreaseConst C f R`, and
   uniform Lipschitz continuity of `f p` strictly on `(R p)ᶜ`.
4. **Vector-valued `C`-convexity and `C`-concavity of `vopMap`** (`IsConeConvexOn`,
   `IsConeConvex`, `isConeConvex_nonnegOrthant_iff`, `isConeConcave_vopMap_of_isConeConvex`).

## Main declarations

- `Papers.arxiv_2405_01123.coneLe`,
  `Papers.arxiv_2405_01123.vopMap`,
  `Papers.arxiv_2405_01123.ieSol`,
  `Papers.arxiv_2405_01123.csviSol_vopMap_apply`,
  `Papers.arxiv_2405_01123.idealValueSet`,
  `Papers.arxiv_2405_01123.idealValue`,
  `Papers.arxiv_2405_01123.eq_of_mem_ieSol`,
  `Papers.arxiv_2405_01123.idealValueSet_eq_singleton`,
  `Papers.arxiv_2405_01123.excess_vopMap_le_edist_idealValue`.
- `Papers.arxiv_2405_01123.IsConeDecreasingWithAt`,
  `Papers.arxiv_2405_01123.isConeDecreasingWithAt_iff_sub`,
  `Papers.arxiv_2405_01123.IsConeDecreasingAt`,
  `Papers.arxiv_2405_01123.IsConeDecreasing`,
  `Papers.arxiv_2405_01123.exactConeDecreaseBound`,
  `Papers.arxiv_2405_01123.vopDecreaseConst`,
  `Papers.arxiv_2405_01123.vopDecreaseConst_le_constrainedIncreaseConst_vopMap`.
- `Papers.arxiv_2405_01123.excess_vopMap_lt_top_of_isBounded_diff`,
  `Papers.arxiv_2405_01123.global_ideal_solvability_of_le`,
  `Papers.arxiv_2405_01123.nonempty_ieSol`,
  `Papers.arxiv_2405_01123.global_ideal_solvability`,
  `Papers.arxiv_2405_01123.infDist_ieSol_le`.
- `Papers.arxiv_2405_01123.IsConeConvexOn`,
  `Papers.arxiv_2405_01123.IsConeConvex`,
  `Papers.arxiv_2405_01123.isConeConvex_nonnegOrthant_iff`,
  `Papers.arxiv_2405_01123.isConeConcave_vopMap_of_isConeConvex`.

## Source correspondence

- Problem `(VOP_p)`, standing assumptions `(\mathfrak{A}_4)`–`(\mathfrak{A}_5)`, ideal efficient
  solution mapping `\mathcal{IE}`, ideal value `\mathrm{val}`, and `\mathcal{F}_{f, \mathcal{R}}`
  (Section 4, lines 1547–1626):
  `coneLe`, `vopMap`, `ieSol`, `mem_ieSol_iff_forall_coneLe`, `csviSol_vopMap_apply`,
  `idealValueSet`, `idealValue`, `eq_of_mem_ieSol`, `subsingleton_idealValueSet`,
  `idealValue_eq_of_mem_ieSol`, `idealValueSet_eq_singleton`.
- Metric `C`-decrease property and constant
  `\underline{\alpha}_{f, \mathcal{C}, \mathcal{R}}` (Section 4, lines 1628–1653):
  `IsConeDecreasingWithAt`, `isConeDecreasingWithAt_iff_sub`, `IsConeDecreasingAt`,
  `IsConeDecreasing`, `exactConeDecreaseBound`, `vopDecreaseConst`,
  `exactConeDecreaseBound_le_exactConeIncreaseBound_vopMap`,
  `vopDecreaseConst_le_constrainedIncreaseConst_vopMap`.
- Proposition 4.1 (`\label{pro:gloisolv}`, lines 1655–1729):
  `excess_vopMap_lt_top_of_isBounded_diff`, `lowerHemicontinuous_vopMap_of_continuous`,
  `isSetLipschitzOnWith_vopMap_of_dist_le`, `global_ideal_solvability_of_le`, `nonempty_ieSol`,
  `global_ideal_solvability`, `infDist_ieSol_le`.
- Lemma 4.3 (`\label{lem:fCconvFCconc}`, lines 1791–1815):
  `IsConeConvexOn`, `IsConeConvex`, `isConeConvex_nonnegOrthant_iff`,
  `isConeConcave_vopMap_of_isConeConvex`.

## Formalization Notes

None in the definitions, Proposition 4.1, or Lemma 4.3 covered in this module (see
`SimplexRotation` for the transposed vertex cases in Example 4.2).
-/

public section

namespace Papers.arxiv_2405_01123

open Bornology Filter Function Metric Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Cone Orderings, Ideal Efficiency, Objective Differences, and Ideal Value -/

section ProblemData

/-- Cone-induced binary relation `y₁ ≤_C y₂` defined by `y₂ - y₁ ∈ C`. -/
def coneLe {Y : Type*} [Sub Y] (C : Set Y) (y₁ y₂ : Y) : Prop :=
  y₂ - y₁ ∈ C

/-- Definitional equation for `coneLe`. -/
theorem coneLe_def {Y : Type*} [Sub Y] (C : Set Y) (y₁ y₂ : Y) :
    coneLe C y₁ y₂ = (y₂ - y₁ ∈ C) := by
  rfl

/-- Unfolding equivalence for `coneLe`. -/
@[simp, grind =]
theorem coneLe_iff {Y : Type*} [Sub Y] {C : Set Y} {y₁ y₂ : Y} :
    coneLe C y₁ y₂ ↔ y₂ - y₁ ∈ C := by
  rfl

/-- Reflexivity of `coneLe C` when `(0 : Y) ∈ C`. -/
theorem coneLe_refl {Y : Type*} [AddGroup Y] {C : Set Y} (h0 : (0 : Y) ∈ C) (y : Y) :
    coneLe C y y := by
  simpa [coneLe] using h0

/-- Transitivity of `coneLe C` when `C + C ⊆ C`. -/
theorem coneLe_trans {Y : Type*} [AddCommGroup Y] {C : Set Y} (hadd : C + C ⊆ C)
    {y₁ y₂ y₃ : Y} (h₁₂ : coneLe C y₁ y₂) (h₂₃ : coneLe C y₂ y₃) :
    coneLe C y₁ y₃ := by
  rw [coneLe_iff] at h₁₂ h₂₃ ⊢
  have heq : y₃ - y₁ = (y₃ - y₂) + (y₂ - y₁) := by abel
  rw [heq]
  exact hadd ⟨y₃ - y₂, h₂₃, y₂ - y₁, h₁₂, rfl⟩

/-- Antisymmetry of `coneLe C` when `C` is pointed (`IsPointedCone C`). -/
theorem coneLe_antisymm {Y : Type*} [AddCommGroup Y] {C : Set Y} (hpt : IsPointedCone C)
    {y₁ y₂ : Y} (h₁₂ : coneLe C y₁ y₂) (h₂₁ : coneLe C y₂ y₁) :
    y₁ = y₂ := by
  rw [coneLe_iff] at h₁₂ h₂₁
  have hneg : -(y₂ - y₁) ∈ C := by simpa [neg_sub] using h₂₁
  exact (sub_eq_zero.mp (hpt (y₂ - y₁) h₁₂ hneg)).symm

/-- Associated set-valued mapping `\mathcal{F}_{f, \mathcal{R}}(p, x) = f(p, \mathcal{R}(p)) -
\{f(p, x)\}` putting `(VOP_p)` into the constrained set-valued inclusion format `(CSVI_p)`. -/
def vopMap {P X Y : Type*} [AddGroup Y] (f : P → X → Y) (R : P → Set X) (p : P) (x : X) :
    Set Y :=
  f p '' R p - {f p x}

/-- Definitional equation for `vopMap`. -/
theorem vopMap_def {P X Y : Type*} [AddGroup Y] (f : P → X → Y) (R : P → Set X) (p : P) (x : X) :
    vopMap f R p x = f p '' R p - {f p x} := by
  rfl

/-- Membership characterization for `vopMap f R p x`. -/
@[simp, grind =]
theorem mem_vopMap_iff {P X Y : Type*} [AddGroup Y] {f : P → X → Y} {R : P → Set X}
    {p : P} {x : X} {y : Y} :
    y ∈ vopMap f R p x ↔ ∃ z ∈ R p, f p z - f p x = y := by
  simp [vopMap]

/-- Image representation `vopMap f R p x = (fun z ↦ f p z - f p x) '' R p`. -/
theorem vopMap_eq_image {P X Y : Type*} [AddGroup Y] (f : P → X → Y) (R : P → Set X)
    (p : P) (x : X) :
    vopMap f R p x = (fun z ↦ f p z - f p x) '' R p := by
  ext y
  simp

/-- Additive-shift representation `vopMap f R p x = {-f p x} + f p '' R p` in an additive
commutative group. -/
theorem vopMap_eq_neg_singleton_add {P X Y : Type*} [AddCommGroup Y] (f : P → X → Y)
    (R : P → Set X) (p : P) (x : X) :
    vopMap f R p x = ({-f p x} : Set Y) + f p '' R p := by
  ext y
  simp only [mem_vopMap_iff, Set.mem_add, Set.mem_singleton_iff, Set.mem_image, exists_eq_left]
  refine ⟨fun ⟨z, hz, hy⟩ ↦ ⟨f p z, ⟨z, hz, rfl⟩, by rw [← hy]; abel⟩,
    fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ ⟨z, hz, by rw [← hy]; abel⟩⟩

/-- `vopMap f R p x` is nonempty whenever the feasible set `R p` is nonempty. -/
theorem nonempty_vopMap {P X Y : Type*} [AddGroup Y] {f : P → X → Y} {R : P → Set X}
    {p : P} (hR : (R p).Nonempty) (x : X) :
    (vopMap f R p x).Nonempty := by
  rcases hR with ⟨z, hz⟩
  exact ⟨f p z - f p x, mem_vopMap_iff.mpr ⟨z, hz, rfl⟩⟩

/-- `vopMap f R p x` is closed whenever the feasible image `f p '' R p` is closed in a topological
additive group `Y`. -/
theorem isClosed_vopMap {P X Y : Type*} [TopologicalSpace Y] [AddGroup Y] [IsTopologicalAddGroup Y]
    {f : P → X → Y} {R : P → Set X} {p : P} (himg : IsClosed (f p '' R p)) (x : X) :
    IsClosed (vopMap f R p x) := by
  have heq : vopMap f R p x = Homeomorph.subRight (f p x) '' (f p '' R p) := by
    ext y
    simp [Homeomorph.subRight]
  rw [heq]
  exact (Homeomorph.subRight (f p x)).isClosed_image.mpr himg

/-- Global ideal efficient solution set `\mathcal{IE}(p) = \{x \in \mathcal{R}(p) :
f(p, \mathcal{R}(p)) - \{f(p, x)\} \subseteq \mathcal{C}(p)\}` of `(VOP_p)`. -/
def ieSol {P X Y : Type*} [AddGroup Y] (C : P → Set Y) (f : P → X → Y) (R : P → Set X)
    (p : P) : Set X :=
  {x ∈ R p | f p '' R p - {f p x} ⊆ C p}

/-- Definitional equation for `ieSol`. -/
theorem ieSol_def {P X Y : Type*} [AddGroup Y] (C : P → Set Y) (f : P → X → Y)
    (R : P → Set X) (p : P) :
    ieSol C f R p = {x ∈ R p | f p '' R p - {f p x} ⊆ C p} := by
  rfl

/-- Unfolding membership equivalence for `ieSol`. -/
@[simp, grind =]
theorem mem_ieSol_iff {P X Y : Type*} [AddGroup Y] {C : P → Set Y} {f : P → X → Y}
    {R : P → Set X} {p : P} {x : X} :
    x ∈ ieSol C f R p ↔ x ∈ R p ∧ vopMap f R p x ⊆ C p := by
  rfl

/-- Pointwise cone-inequality characterization of ideal efficiency: `x ∈ ieSol C f R p` if and only
if `x ∈ R p` and `coneLe (C p) (f p x) (f p z)` holds for every feasible point `z ∈ R p`. -/
theorem mem_ieSol_iff_forall_coneLe {P X Y : Type*} [AddGroup Y] {C : P → Set Y}
    {f : P → X → Y} {R : P → Set X} {p : P} {x : X} :
    x ∈ ieSol C f R p ↔ x ∈ R p ∧ ∀ z ∈ R p, coneLe (C p) (f p x) (f p z) := by
  rw [mem_ieSol_iff]
  refine and_congr_right fun _ ↦ ⟨fun h z hz ↦ ?_, fun h y hy ↦ ?_⟩
  · exact h (mem_vopMap_iff.mpr ⟨z, hz, rfl⟩)
  · rcases mem_vopMap_iff.mp hy with ⟨z, hz, rfl⟩
    exact h z hz

/-- Constrained set-valued inclusion reformulation of ideal efficiency at parameter `p`:
`csviSol C (vopMap f R) R p = ieSol C f R p`. -/
@[simp]
theorem csviSol_vopMap_apply {P X Y : Type*} [AddGroup Y] (C : P → Set Y) (f : P → X → Y)
    (R : P → Set X) (p : P) :
    csviSol C (vopMap f R) R p = ieSol C f R p := by
  ext x
  simp [mem_csviSol_iff]

/-- Function-level identity `csviSol C (vopMap f R) R = ieSol C f R`. -/
theorem csviSol_vopMap_eq_ieSol {P X Y : Type*} [AddGroup Y] (C : P → Set Y) (f : P → X → Y)
    (R : P → Set X) :
    csviSol C (vopMap f R) R = ieSol C f R := by
  ext p x
  simp

/-- Set-valued image `f p '' ieSol C f R p` of ideal efficient solutions at parameter `p`. -/
def idealValueSet {P X Y : Type*} [AddGroup Y] (C : P → Set Y) (f : P → X → Y)
    (R : P → Set X) (p : P) : Set Y :=
  f p '' ieSol C f R p

/-- Definitional equation for `idealValueSet`. -/
theorem idealValueSet_def {P X Y : Type*} [AddGroup Y] (C : P → Set Y) (f : P → X → Y)
    (R : P → Set X) (p : P) :
    idealValueSet C f R p = f p '' ieSol C f R p := by
  rfl

/-- Membership characterization for `idealValueSet`. -/
@[simp, grind =]
theorem mem_idealValueSet_iff {P X Y : Type*} [AddGroup Y] {C : P → Set Y} {f : P → X → Y}
    {R : P → Set X} {p : P} {y : Y} :
    y ∈ idealValueSet C f R p ↔ ∃ x ∈ ieSol C f R p, f p x = y := by
  rfl

/-- When `C p` is pointed, all ideal efficient solutions in `ieSol C f R p` attain the exact same
objective vector in `Y`. -/
theorem eq_of_mem_ieSol {P X Y : Type*} [AddCommGroup Y] {C : P → Set Y} {f : P → X → Y}
    {R : P → Set X} {p : P} (hpt : IsPointedCone (C p))
    {x₁ x₂ : X} (hx₁ : x₁ ∈ ieSol C f R p) (hx₂ : x₂ ∈ ieSol C f R p) :
    f p x₁ = f p x₂ := by
  rw [mem_ieSol_iff_forall_coneLe] at hx₁ hx₂
  exact coneLe_antisymm hpt (hx₁.2 x₂ hx₂.1) (hx₂.2 x₁ hx₁.1)

/-- Single-valuedness (`Set.Subsingleton`) of `idealValueSet C f R p` whenever `C p` is pointed. -/
theorem subsingleton_idealValueSet {P X Y : Type*} [AddCommGroup Y] {C : P → Set Y}
    {f : P → X → Y} {R : P → Set X} {p : P} (hpt : IsPointedCone (C p)) :
    (idealValueSet C f R p).Subsingleton := by
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
  exact eq_of_mem_ieSol hpt hx₁ hx₂

/-- Single-valued ideal value function `\mathrm{val}(p)` associated with `(VOP_p)`, equal to the
unique element of `f p '' ieSol C f R p` whenever `(ieSol C f R p).Nonempty` (and `0` outside the
effective domain of `ieSol C f R`). -/
noncomputable def idealValue {P X Y : Type*} [AddCommGroup Y] (C : P → Set Y)
    (f : P → X → Y) (R : P → Set X) (p : P) : Y := by
  classical
  exact if h : (ieSol C f R p).Nonempty then f p h.choose else 0

/-- Whenever `C p` is pointed and `x ∈ ieSol C f R p`, `idealValue C f R p` equals `f p x`
independently of the choice of ideal efficient solution `x`. -/
theorem idealValue_eq_of_mem_ieSol {P X Y : Type*} [AddCommGroup Y] {C : P → Set Y}
    {f : P → X → Y} {R : P → Set X} {p : P} (hpt : IsPointedCone (C p))
    {x : X} (hx : x ∈ ieSol C f R p) :
    idealValue C f R p = f p x := by
  classical
  have hne : (ieSol C f R p).Nonempty := ⟨x, hx⟩
  unfold idealValue
  simp only [hne, ↓reduceDIte]
  exact eq_of_mem_ieSol hpt hne.choose_spec hx

/-- Whenever `(ieSol C f R p).Nonempty`, `idealValue C f R p` belongs to `idealValueSet C f R p`. -/
theorem idealValue_mem_idealValueSet {P X Y : Type*} [AddCommGroup Y] {C : P → Set Y}
    {f : P → X → Y} {R : P → Set X} {p : P} (hne : (ieSol C f R p).Nonempty) :
    idealValue C f R p ∈ idealValueSet C f R p := by
  classical
  unfold idealValue
  simp only [hne, ↓reduceDIte]
  exact ⟨hne.choose, hne.choose_spec, rfl⟩

/-- When `C p` is pointed and `(ieSol C f R p).Nonempty`, the set-valued image `idealValueSet`
collapses to the singleton `{idealValue C f R p}`. -/
theorem idealValueSet_eq_singleton {P X Y : Type*} [AddCommGroup Y] {C : P → Set Y}
    {f : P → X → Y} {R : P → Set X} {p : P} (hpt : IsPointedCone (C p))
    (hne : (ieSol C f R p).Nonempty) :
    idealValueSet C f R p = {idealValue C f R p} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact Set.mem_singleton_iff.mpr (idealValue_eq_of_mem_ieSol hpt hx).symm
  · intro hy
    rw [Set.mem_singleton_iff.mp hy]
    exact idealValue_mem_idealValueSet hne

/-- Upper bound on the excess `Metric.hausdorffESemidist (vopMap f R p x) (C p)` in terms of the
distance between `idealValue C f R p` and `f p x` whenever `C p` is pointed and
`(ieSol C f R p).Nonempty`. -/
theorem excess_vopMap_le_edist_idealValue {P X Y : Type*} [NormedAddCommGroup Y]
    {C : P → Set Y} {f : P → X → Y} {R : P → Set X} {p : P}
    (hpt : IsPointedCone (C p)) (hne : (ieSol C f R p).Nonempty) (x : X) :
    Metric.hausdorffESemidist (vopMap f R p x) (C p) ≤ edist (idealValue C f R p) (f p x) := by
  rcases hne with ⟨x_p, hx_p⟩
  have hval : idealValue C f R p = f p x_p := idealValue_eq_of_mem_ieSol hpt hx_p
  rw [hval, Metric.hausdorffESemidist_le_iff]
  intro y hy
  rcases mem_vopMap_iff.mp hy with ⟨z, hz, rfl⟩
  have hc : f p z - f p x_p ∈ C p := (mem_ieSol_iff_forall_coneLe.mp hx_p).2 z hz
  calc
    Metric.infEDist (f p z - f p x) (C p)
      ≤ edist (f p z - f p x) (f p z - f p x_p) := Metric.infEDist_le_edist_of_mem hc
    _ = edist (f p x_p) (f p x) := by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
      have hsub : (f p z - f p x) - (f p z - f p x_p) = -(f p x - f p x_p) := by abel
      rw [hsub, norm_neg, norm_sub_rev]

end ProblemData

/-! ### 2. Metric Cone-Decrease Property and Uniform Decrease Constant -/

section ConeDecrease

variable {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]

/-- Quantitative `(α, δ)`-witness for the metric `C`-decrease property of a single-valued map
`g : X → Y` at `x₀`: by definition, `x ↦ {-g x}` satisfies `IsConeIncreasingWithAt C · x₀ α δ`. -/
def IsConeDecreasingWithAt (C : Set Y) (g : X → Y) (x₀ : X) (α δ : ℝ) : Prop :=
  IsConeIncreasingWithAt C (fun x ↦ ({-g x} : Set Y)) x₀ α δ

/-- Definitional equation for `IsConeDecreasingWithAt`. -/
theorem isConeDecreasingWithAt_def (C : Set Y) (g : X → Y) (x₀ : X) (α δ : ℝ) :
    IsConeDecreasingWithAt C g x₀ α δ =
      IsConeIncreasingWithAt C (fun x ↦ ({-g x} : Set Y)) x₀ α δ := by
  rfl

/-- Unfolding equivalence for `IsConeDecreasingWithAt`. -/
@[simp, grind =]
theorem isConeDecreasingWithAt_iff {C : Set Y} {g : X → Y} {x₀ : X} {α δ : ℝ} :
    IsConeDecreasingWithAt C g x₀ α δ ↔
      IsConeIncreasingWithAt C (fun x ↦ ({-g x} : Set Y)) x₀ α δ := by
  rfl

/-- Negation commutes with `Metric.cthickening` in any normed additive commutative group. -/
private theorem mem_cthickening_neg_iff {r : ℝ} {S : Set Y} {y : Y} :
    y ∈ Metric.cthickening r (-S) ↔ -y ∈ Metric.cthickening r S := by
  simp only [Metric.mem_cthickening_iff]
  have heq : Metric.infEDist y (-S) = Metric.infEDist (-y) S := by
    apply le_antisymm
    · refine Metric.le_infEDist.mpr fun z hz ↦ ?_
      have hmem : -z ∈ -S := Set.neg_mem_neg.mpr hz
      calc
        Metric.infEDist y (-S) ≤ edist y (-z) := Metric.infEDist_le_edist_of_mem hmem
        _ = edist (-y) z := by
          rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, sub_neg_eq_add,
            ← norm_neg (y + z)]
          have hsub : -(y + z) = -y - z := by abel
          rw [hsub]
    · refine Metric.le_infEDist.mpr fun z hz ↦ ?_
      have hmem : -z ∈ S := by simpa using Set.neg_mem_neg.mpr hz
      calc
        Metric.infEDist (-y) S ≤ edist (-y) (-z) := Metric.infEDist_le_edist_of_mem hmem
        _ = edist y z := by
          rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, neg_sub_neg, norm_sub_rev]
  rw [heq]

/-- Direct subtraction-enlargement characterization of `IsConeDecreasingWithAt`:
`1 < α`, `0 < δ`, and for every `r ∈ (0, δ]` there exists `u ∈ Metric.closedBall x₀ r` with
`Metric.cthickening (α * r) {g u} ⊆ Metric.cthickening r ({g x₀} - C)`. -/
theorem isConeDecreasingWithAt_iff_sub {C : Set Y} {g : X → Y} {x₀ : X} {α δ : ℝ} :
    IsConeDecreasingWithAt C g x₀ α δ ↔
      1 < α ∧ 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
        ∃ u ∈ Metric.closedBall x₀ r,
          Metric.cthickening (α * r) ({g u} : Set Y) ⊆
            Metric.cthickening r (({g x₀} : Set Y) - C) := by
  rw [isConeDecreasingWithAt_iff, isConeIncreasingWithAt_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun r ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  have hneg_set : -(({-g x₀} : Set Y) + C) = ({g x₀} : Set Y) - C := by
    ext y
    simp only [Set.mem_neg, Set.mem_add, Set.mem_singleton_iff, Set.mem_sub, exists_eq_left]
    refine ⟨fun ⟨c, hc, hy⟩ ↦ ⟨c, hc, by rw [← neg_eq_iff_eq_neg.mpr hy]; abel⟩,
      fun ⟨c, hc, hy⟩ ↦ ⟨c, hc, by rw [← hy]; abel⟩⟩
  have hneg_sing : -({-g u} : Set Y) = ({g u} : Set Y) := by
    ext y
    simp
  constructor
  · intro hinc y hy
    rw [← hneg_set, mem_cthickening_neg_iff]
    apply hinc
    rw [← mem_cthickening_neg_iff, hneg_sing]
    exact hy
  · intro hsub y hy
    have hny : -y ∈ Metric.cthickening (α * r) ({g u} : Set Y) := by
      rwa [← hneg_sing, mem_cthickening_neg_iff, neg_neg]
    have hres := hsub hny
    rwa [← hneg_set, mem_cthickening_neg_iff, neg_neg] at hres

/-- Pointwise metric `C`-decrease property of `g : X → Y` at `x₀ : X`. -/
def IsConeDecreasingAt (C : Set Y) (g : X → Y) (x₀ : X) : Prop :=
  IsConeIncreasingAt C (fun x ↦ ({-g x} : Set Y)) x₀

/-- Definitional equation for `IsConeDecreasingAt`. -/
theorem isConeDecreasingAt_def (C : Set Y) (g : X → Y) (x₀ : X) :
    IsConeDecreasingAt C g x₀ = IsConeIncreasingAt C (fun x ↦ ({-g x} : Set Y)) x₀ := by
  rfl

/-- Unfolding equivalence for `IsConeDecreasingAt`. -/
@[simp, grind =]
theorem isConeDecreasingAt_iff {C : Set Y} {g : X → Y} {x₀ : X} :
    IsConeDecreasingAt C g x₀ ↔ ∃ α δ : ℝ, IsConeDecreasingWithAt C g x₀ α δ := by
  simp [IsConeDecreasingAt, IsConeDecreasingWithAt]

/-- Global metric `C`-decrease property of `g : X → Y` on `X`. -/
def IsConeDecreasing (C : Set Y) (g : X → Y) : Prop :=
  ∀ x₀ : X, IsConeDecreasingAt C g x₀

/-- Definitional equation for `IsConeDecreasing`. -/
theorem isConeDecreasing_def (C : Set Y) (g : X → Y) :
    IsConeDecreasing C g = ∀ x₀ : X, IsConeDecreasingAt C g x₀ := by
  rfl

/-- Unfolding equivalence for `IsConeDecreasing`. -/
@[simp, grind =]
theorem isConeDecreasing_iff {C : Set Y} {g : X → Y} :
    IsConeDecreasing C g ↔ ∀ x₀ : X, IsConeDecreasingAt C g x₀ := by
  rfl

/-- Exact bound of `C`-decrease `\mathrm{dec}(g; C; x_0) = \mathrm{inc}(-g; C; x_0)` of `g` at
`x₀`, valued in `[1, ∞]` inside `ℝ≥0∞`. -/
noncomputable def exactConeDecreaseBound (C : Set Y) (g : X → Y) (x₀ : X) : ℝ≥0∞ :=
  exactConeIncreaseBound C (fun x ↦ ({-g x} : Set Y)) x₀

/-- Definitional equation for `exactConeDecreaseBound`. -/
theorem exactConeDecreaseBound_def (C : Set Y) (g : X → Y) (x₀ : X) :
    exactConeDecreaseBound C g x₀ =
      exactConeIncreaseBound C (fun x ↦ ({-g x} : Set Y)) x₀ := by
  rfl

/-- `exactConeDecreaseBound C g x₀` is always at least `1`. -/
@[simp]
theorem one_le_exactConeDecreaseBound {C : Set Y} {g : X → Y} {x₀ : X} :
    1 ≤ exactConeDecreaseBound C g x₀ :=
  one_le_exactConeIncreaseBound

/-- Any quantitative `(α, δ)`-witness of `C`-decrease bounds `exactConeDecreaseBound` from below. -/
theorem le_exactConeDecreaseBound_of_isConeDecreasingWithAt {C : Set Y} {g : X → Y}
    {x₀ : X} {α δ : ℝ} (h : IsConeDecreasingWithAt C g x₀ α δ) :
    ENNReal.ofReal α ≤ exactConeDecreaseBound C g x₀ :=
  le_exactConeIncreaseBound_of_isConeIncreasingWithAt h

/-- If no `(α, δ)`-witness of `C`-decrease exists at `x₀`, `exactConeDecreaseBound` equals `1`. -/
theorem exactConeDecreaseBound_eq_one_of_not_exists {C : Set Y} {g : X → Y} {x₀ : X}
    (h : ¬ ∃ α δ : ℝ, IsConeDecreasingWithAt C g x₀ α δ) :
    exactConeDecreaseBound C g x₀ = 1 :=
  exactConeIncreaseBound_eq_one_of_not_exists h

/-- `IsConeDecreasingAt C g x₀` holds if and only if `1 < exactConeDecreaseBound C g x₀`. -/
theorem isConeDecreasingAt_iff_one_lt_exactConeDecreaseBound {C : Set Y} {g : X → Y} {x₀ : X} :
    IsConeDecreasingAt C g x₀ ↔ 1 < exactConeDecreaseBound C g x₀ :=
  isConeIncreasingAt_iff_one_lt_exactConeIncreaseBound (G := fun x ↦ ({-g x} : Set Y))
    (Set.singleton_nonempty _)

end ConeDecrease

section UniformDecreaseConst

/-- Uniform metric `C`-decrease constant `\underline{\alpha}_{f, \mathcal{C}, \mathcal{R}}` of a
parameterized vector optimization family `(VOP_p)`. -/
noncomputable def vopDecreaseConst {P X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    (C : P → Set Y) (f : P → X → Y) (R : P → Set X) : ℝ≥0∞ :=
  ⨅ (p : P) (x : X) (_ : ¬ vopMap f R p x ⊆ C p) (_ : x ∈ R p),
    exactConeDecreaseBound (C p) (f p) x

/-- Definitional equation for `vopDecreaseConst`. -/
theorem vopDecreaseConst_def {P X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    (C : P → Set Y) (f : P → X → Y) (R : P → Set X) :
    vopDecreaseConst C f R =
      ⨅ (p : P) (x : X) (_ : ¬ vopMap f R p x ⊆ C p) (_ : x ∈ R p),
        exactConeDecreaseBound (C p) (f p) x := by
  rfl

/-- `vopDecreaseConst C f R` is always at least `1`. -/
@[simp]
theorem one_le_vopDecreaseConst {P X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    {C : P → Set Y} {f : P → X → Y} {R : P → Set X} :
    1 ≤ vopDecreaseConst C f R :=
  le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ one_le_exactConeDecreaseBound

/-- Pointwise upper bound on `vopDecreaseConst C f R` at any feasible non-ideal-efficient point
`x ∈ R p` with `¬ vopMap f R p x ⊆ C p`. -/
theorem vopDecreaseConst_le_of_mem {P X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    {C : P → Set Y} {f : P → X → Y} {R : P → Set X} {p : P} {x : X}
    (hnot : ¬ vopMap f R p x ⊆ C p) (hx : x ∈ R p) :
    vopDecreaseConst C f R ≤ exactConeDecreaseBound (C p) (f p) x :=
  iInf_le_of_le p (iInf_le_of_le x (iInf_le_of_le hnot (iInf_le _ hx)))

/-- Translating `z ↦ {-f p z}` by the `0`-Lipschitz constant multifunction `z ↦ f p '' R p`
preserves the exact bound of cone increase whenever `(R p).Nonempty`. -/
theorem exactConeDecreaseBound_le_exactConeIncreaseBound_vopMap {P X Y : Type*}
    [PseudoMetricSpace X] [NormedAddCommGroup Y]
    {C : P → Set Y} {f : P → X → Y} {R : P → Set X} {p : P} (hR : (R p).Nonempty) (x : X) :
    exactConeDecreaseBound (C p) (f p) x ≤
      exactConeIncreaseBound (C p) (vopMap f R p) x := by
  by_cases hdec : IsConeDecreasingAt (C p) (f p) x
  · have h1_lt : 1 < exactConeDecreaseBound (C p) (f p) x :=
      isConeDecreasingAt_iff_one_lt_exactConeDecreaseBound.mp hdec
    have hdiv_lt : 1 / exactConeDecreaseBound (C p) (f p) x < 1 := by
      rw [ENNReal.div_lt_iff (Or.inr one_ne_zero) (Or.inr ENNReal.one_ne_top), one_mul]
      exact h1_lt
    have h0_lt : ENNReal.ofReal 0 < 1 - 1 / exactConeDecreaseBound (C p) (f p) x := by
      rw [ENNReal.ofReal_zero]
      exact tsub_pos_of_lt hdiv_lt
    have hconst_lip : IsSetLipschitzWith 0 (fun _ : X ↦ f p '' R p) := by
      rw [isSetLipschitzWith_iff]
      exact ⟨le_rfl, fun _ _ ↦ by simp⟩
    have hadd := (exactConeIncreaseBound_add_ge_of_isSetLipschitzWith hdec (hR.image (f p))
      hconst_lip h0_lt).2
    have hfun_eq : (fun z : X ↦ ({-f p z} : Set Y) + f p '' R p) = vopMap f R p := by
      ext z y
      rw [vopMap_eq_neg_singleton_add]
    rw [sub_zero, ENNReal.ofReal_one, one_mul, hfun_eq, ← exactConeDecreaseBound_def] at hadd
    exact hadd
  · have heq1 : exactConeDecreaseBound (C p) (f p) x = 1 :=
      exactConeIncreaseBound_eq_one_of_not_isConeIncreasingAt (Set.singleton_nonempty _) hdec
    rw [heq1]
    exact one_le_exactConeIncreaseBound

/-- Uniform transfer inequality `\underline{\alpha}_{f, \mathcal{C}, \mathcal{R}} \le
\widetilde{\alpha}_{\mathcal{F}_{f, \mathcal{R}}, \mathcal{C}, \mathcal{R}}` whenever every
feasible set `R p` is nonempty. -/
theorem vopDecreaseConst_le_constrainedIncreaseConst_vopMap {P X Y : Type*}
    [PseudoMetricSpace X] [NormedAddCommGroup Y]
    {C : P → Set Y} {f : P → X → Y} {R : P → Set X} (hR : ∀ p : P, (R p).Nonempty) :
    vopDecreaseConst C f R ≤ constrainedIncreaseConst C (vopMap f R) R := by
  refine le_iInf fun p ↦ le_iInf fun x ↦ le_iInf fun hnot ↦ le_iInf fun hx ↦ ?_
  exact (vopDecreaseConst_le_of_mem hnot hx).trans
    (exactConeDecreaseBound_le_exactConeIncreaseBound_vopMap (hR p) x)

end UniformDecreaseConst

/-! ### 3. Global Ideal Solvability and Quantitative Error Bounds -/

section GlobalIdealSolvability

/-- If `(C p).Nonempty` and `f p '' R p` is `C p`-bounded (meaning `(f p '' R p) \ C p` is
metrically bounded in `Y`), then `Metric.hausdorffESemidist (vopMap f R p x) (C p) < ⊤` holds for
**every** `x : X`. -/
theorem excess_vopMap_lt_top_of_isBounded_diff {P X Y : Type*} [NormedAddCommGroup Y]
    {C : P → Set Y} {f : P → X → Y} {R : P → Set X} {p : P}
    (hC : (C p).Nonempty) (hbdd : IsBounded ((f p '' R p) \ C p)) (x : X) :
    Metric.hausdorffESemidist (vopMap f R p x) (C p) < ⊤ := by
  have hex_img : Metric.hausdorffESemidist (f p '' R p) (C p) ≠ ⊤ :=
    hausdorffESemidist_ne_top_of_isBounded_diff hC hbdd
  have hex_shift :
      Metric.hausdorffESemidist (vopMap f R p x) (f p '' R p) ≤ ENNReal.ofReal ‖f p x‖ := by
    rw [Metric.hausdorffESemidist_le_iff]
    intro y hy
    rcases mem_vopMap_iff.mp hy with ⟨z, hz, rfl⟩
    calc
      Metric.infEDist (f p z - f p x) (f p '' R p)
        ≤ edist (f p z - f p x) (f p z) := Metric.infEDist_le_edist_of_mem ⟨z, hz, rfl⟩
      _ = ENNReal.ofReal ‖f p x‖ := by
        rw [edist_dist, dist_eq_norm]
        have hsub : f p z - f p x - f p z = -f p x := by abel
        rw [hsub, norm_neg]
  calc
    Metric.hausdorffESemidist (vopMap f R p x) (C p)
      ≤ Metric.hausdorffESemidist (vopMap f R p x) (f p '' R p) +
          Metric.hausdorffESemidist (f p '' R p) (C p) :=
        Metric.hausdorffESemidist_triangle _ _ _
    _ ≤ ENNReal.ofReal ‖f p x‖ + Metric.hausdorffESemidist (f p '' R p) (C p) :=
        add_le_add hex_shift le_rfl
    _ < ⊤ := (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hex_img⟩).lt_top

/-- Continuity of `f p : X → Y` implies lower hemicontinuity of `x ↦ vopMap f R p x`. -/
theorem lowerHemicontinuous_vopMap_of_continuous {P X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [AddGroup Y] [IsTopologicalAddGroup Y]
    {f : P → X → Y} {R : P → Set X} {p : P} (hf : Continuous (f p)) :
    LowerHemicontinuous (vopMap f R p) := by
  intro x₀
  change LowerHemicontinuousAt (vopMap f R p) x₀
  rw [lowerHemicontinuousAt_iff]
  intro U hU ⟨y, hy_vop, hy_U⟩
  rcases mem_vopMap_iff.mp hy_vop with ⟨z, hz, rfl⟩
  have hcont : Continuous (fun x ↦ f p z - f p x) := continuous_const.sub hf
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds hy_U)] with x hx
  exact ⟨f p z - f p x, mem_vopMap_iff.mpr ⟨z, hz, rfl⟩, hx⟩

/-- Lipschitz continuity of `f p : X → Y` on `S ⊆ X` with constant `ℓ_f` implies Hausdorff
`ℓ_f`-Lipschitz continuity of `vopMap f R p` on `S`. -/
theorem isSetLipschitzOnWith_vopMap_of_dist_le {P X Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] {f : P → X → Y} {R : P → Set X} {p : P} {S : Set X} {ℓ_f : ℝ}
    (hℓ_nn : 0 ≤ ℓ_f) (hlip : ∀ x₁ ∈ S, ∀ x₂ ∈ S, dist (f p x₁) (f p x₂) ≤ ℓ_f * dist x₁ x₂) :
    IsSetLipschitzOnWith ℓ_f (vopMap f R p) S := by
  rw [isSetLipschitzOnWith_iff]
  refine ⟨hℓ_nn, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hbound : ∀ a b : X, a ∈ S → b ∈ S →
      Metric.hausdorffESemidist (vopMap f R p a) (vopMap f R p b) ≤
        ENNReal.ofReal (ℓ_f * dist a b) := by
    intro a b ha hb
    rw [Metric.hausdorffESemidist_le_iff]
    intro y hy
    rcases mem_vopMap_iff.mp hy with ⟨z, hz, rfl⟩
    calc
      Metric.infEDist (f p z - f p a) (vopMap f R p b)
        ≤ edist (f p z - f p a) (f p z - f p b) :=
          Metric.infEDist_le_edist_of_mem (mem_vopMap_iff.mpr ⟨z, hz, rfl⟩)
      _ = ENNReal.ofReal (dist (f p a) (f p b)) := by
        rw [edist_dist, dist_eq_norm, dist_eq_norm]
        have hsub : (f p z - f p a) - (f p z - f p b) = -(f p a - f p b) := by abel
        rw [hsub, norm_neg]
      _ ≤ ENNReal.ofReal (ℓ_f * dist a b) := ENNReal.ofReal_le_ofReal (hlip a ha b hb)
  rw [Metric.hausdorffEDist_eq_max_hausdorffESemidist]
  refine max_le (hbound x₁ x₂ hx₁ hx₂) ?_
  rw [dist_comm x₁ x₂]
  exact hbound x₂ x₁ hx₂ hx₁

/-- **Global ideal solvability and error bound for a finite rate lower bound `β`**:
for `(VOP_p)` on `X = EuclideanSpace ℝ (Fin n)` and `Y = EuclideanSpace ℝ (Fin m)`, if each `C p`
is a proper nontrivial closed convex cone, each `R p` is nonempty and closed, each `f p '' R p` is
closed and `C p`-bounded, `0 ≤ ℓ_f`, `ℓ_f < β - 1`, `ENNReal.ofReal β ≤ vopDecreaseConst C f R`,
and each `f p` is continuous on `ℝⁿ` and `ℓ_f`-Lipschitz on `(R p)ᶜ`, then for every
`α ∈ ((β - ℓ_f + 1) / 2, β - ℓ_f)`, `x₀ : EuclideanSpace ℝ (Fin n)`, and `p : P`, `ieSol C f R p`
is nonempty and satisfies the quantitative `infEDist` error bound. -/
theorem global_ideal_solvability_of_le {P : Type*} {n m : ℕ}
    {C : P → Set (EuclideanSpace ℝ (Fin m))}
    {f : P → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {R : P → Set (EuclideanSpace ℝ (Fin n))} {β ℓ_f : ℝ}
    (hC : ∀ p : P, IsProperNontrivialCone (C p))
    (hR : ∀ p : P, (R p).Nonempty ∧ IsClosed (R p))
    (himg : ∀ p : P, IsClosed (f p '' R p) ∧ IsBounded ((f p '' R p) \ C p))
    (hℓ_nn : 0 ≤ ℓ_f) (hℓ_lt : ℓ_f < β - 1)
    (hrate_le : ENNReal.ofReal β ≤ vopDecreaseConst C f R)
    (hf_cont : ∀ p : P, Continuous (f p))
    (hf_lip : ∀ p : P, ∀ x₁ ∈ (R p)ᶜ, ∀ x₂ ∈ (R p)ᶜ,
      dist (f p x₁) (f p x₂) ≤ ℓ_f * dist x₁ x₂)
    {α : ℝ} (hα_lb : (β - ℓ_f + 1) / 2 < α) (hα_ub : α < β - ℓ_f)
    (x₀ : EuclideanSpace ℝ (Fin n)) (p : P) :
    (ieSol C f R p).Nonempty ∧
      Metric.infEDist x₀ (ieSol C f R p) ≤
        (Metric.hausdorffESemidist (f p '' R p - {f p x₀}) (C p) +
          ENNReal.ofReal ((β - α) * Metric.infDist x₀ (R p))) /
          ENNReal.ofReal (β - α - ℓ_f) := by
  have hF_nc : ∀ q x, (vopMap f R q x).Nonempty ∧ IsClosed (vopMap f R q x) :=
    fun q x ↦ ⟨nonempty_vopMap (hR q).1 x, isClosed_vopMap (himg q).1 x⟩
  have hfin : ∀ q : P,
      ∃ x₁ : EuclideanSpace ℝ (Fin n), Metric.hausdorffESemidist (vopMap f R q x₁) (C q) < ⊤ :=
    fun q ↦ ⟨0, excess_vopMap_lt_top_of_isBounded_diff (hC q).nonempty (himg q).2 0⟩
  have hβ_csvi : ENNReal.ofReal β ≤ constrainedIncreaseConst C (vopMap f R) R :=
    hrate_le.trans (vopDecreaseConst_le_constrainedIncreaseConst_vopMap fun q ↦ (hR q).1)
  have hlsc : ∀ q : P, LowerHemicontinuous (vopMap f R q) :=
    fun q ↦ lowerHemicontinuous_vopMap_of_continuous (hf_cont q)
  have hlip : ∀ q : P, IsSetLipschitzOnWith ℓ_f (vopMap f R q) (R q)ᶜ :=
    fun q ↦ isSetLipschitzOnWith_vopMap_of_dist_le hℓ_nn (hf_lip q)
  have hprox : ∀ q : P, NormedSpace.IsProximinal (R q) :=
    fun q ↦ (hR q).2.isProximinal (hR q).1
  simpa [vopMap_def] using
    global_solvability_csvi_of_le hF_nc hC hfin hℓ_nn hℓ_lt hβ_csvi hlsc hlip hprox
      hα_lb hα_ub x₀ p

/-- **Global nonemptiness of ideal efficient solution sets** (`\mathrm{dom}\, \mathcal{IE} = P`),
valid unconditionally even when `vopDecreaseConst C f R = ⊤`. -/
theorem nonempty_ieSol {P : Type*} {n m : ℕ}
    {C : P → Set (EuclideanSpace ℝ (Fin m))}
    {f : P → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {R : P → Set (EuclideanSpace ℝ (Fin n))} {ℓ_f : ℝ}
    (hC : ∀ p : P, IsProperNontrivialCone (C p))
    (hR : ∀ p : P, (R p).Nonempty ∧ IsClosed (R p))
    (himg : ∀ p : P, IsClosed (f p '' R p) ∧ IsBounded ((f p '' R p) \ C p))
    (hdec_gt : 1 < vopDecreaseConst C f R)
    (hf_cont : ∀ p : P, Continuous (f p))
    (hℓ_nn : 0 ≤ ℓ_f)
    (hℓ_lt : ENNReal.ofReal ℓ_f < vopDecreaseConst C f R - 1)
    (hf_lip : ∀ p : P, ∀ x₁ ∈ (R p)ᶜ, ∀ x₂ ∈ (R p)ᶜ,
      dist (f p x₁) (f p x₂) ≤ ℓ_f * dist x₁ x₂) :
    ∀ p : P, (ieSol C f R p).Nonempty := by
  have hF_nc : ∀ q x, (vopMap f R q x).Nonempty ∧ IsClosed (vopMap f R q x) :=
    fun q x ↦ ⟨nonempty_vopMap (hR q).1 x, isClosed_vopMap (himg q).1 x⟩
  have hfin : ∀ q : P,
      ∃ x₁ : EuclideanSpace ℝ (Fin n), Metric.hausdorffESemidist (vopMap f R q x₁) (C q) < ⊤ :=
    fun q ↦ ⟨0, excess_vopMap_lt_top_of_isBounded_diff (hC q).nonempty (himg q).2 0⟩
  have hle_const : vopDecreaseConst C f R ≤ constrainedIncreaseConst C (vopMap f R) R :=
    vopDecreaseConst_le_constrainedIncreaseConst_vopMap fun q ↦ (hR q).1
  have hinc_gt : 1 < constrainedIncreaseConst C (vopMap f R) R := hdec_gt.trans_le hle_const
  have hℓ_lt_csvi : ENNReal.ofReal ℓ_f < constrainedIncreaseConst C (vopMap f R) R - 1 :=
    hℓ_lt.trans_le (tsub_le_tsub_right hle_const 1)
  have hlsc : ∀ q : P, LowerHemicontinuous (vopMap f R q) :=
    fun q ↦ lowerHemicontinuous_vopMap_of_continuous (hf_cont q)
  have hlip : ∀ q : P, IsSetLipschitzOnWith ℓ_f (vopMap f R q) (R q)ᶜ :=
    fun q ↦ isSetLipschitzOnWith_vopMap_of_dist_le hℓ_nn (hf_lip q)
  have hprox : ∀ q : P, NormedSpace.IsProximinal (R q) :=
    fun q ↦ (hR q).2.isProximinal (hR q).1
  simpa using nonempty_csviSol hF_nc hC hfin hinc_gt hlsc hℓ_nn hℓ_lt_csvi hlip hprox

/-- **Global ideal solvability and `.toReal` rate `infEDist` error bound** when
`vopDecreaseConst C f R ≠ ⊤`. -/
theorem global_ideal_solvability {P : Type*} {n m : ℕ}
    {C : P → Set (EuclideanSpace ℝ (Fin m))}
    {f : P → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {R : P → Set (EuclideanSpace ℝ (Fin n))} {ℓ_f : ℝ}
    (hC : ∀ p : P, IsProperNontrivialCone (C p))
    (hR : ∀ p : P, (R p).Nonempty ∧ IsClosed (R p))
    (himg : ∀ p : P, IsClosed (f p '' R p) ∧ IsBounded ((f p '' R p) \ C p))
    (hdec_gt : 1 < vopDecreaseConst C f R)
    (hdec_top : vopDecreaseConst C f R ≠ ⊤)
    (hf_cont : ∀ p : P, Continuous (f p))
    (hℓ_nn : 0 ≤ ℓ_f)
    (hℓ_lt : ENNReal.ofReal ℓ_f < vopDecreaseConst C f R - 1)
    (hf_lip : ∀ p : P, ∀ x₁ ∈ (R p)ᶜ, ∀ x₂ ∈ (R p)ᶜ,
      dist (f p x₁) (f p x₂) ≤ ℓ_f * dist x₁ x₂)
    {α : ℝ}
    (hα_lb : ((vopDecreaseConst C f R).toReal - ℓ_f + 1) / 2 < α)
    (hα_ub : α < (vopDecreaseConst C f R).toReal - ℓ_f)
    (x₀ : EuclideanSpace ℝ (Fin n)) (p : P) :
    (ieSol C f R p).Nonempty ∧
      Metric.infEDist x₀ (ieSol C f R p) ≤
        (Metric.hausdorffESemidist (f p '' R p - {f p x₀}) (C p) +
          ENNReal.ofReal (((vopDecreaseConst C f R).toReal - α) * Metric.infDist x₀ (R p))) /
          ENNReal.ofReal ((vopDecreaseConst C f R).toReal - α - ℓ_f) := by
  set β : ℝ := (vopDecreaseConst C f R).toReal
  have hβ_pos : 0 < β := ENNReal.toReal_pos (zero_lt_one.trans hdec_gt).ne' hdec_top
  have h1_lt_β : 1 < β := by
    have hgt : ENNReal.ofReal 1 < ENNReal.ofReal β := by
      rwa [ENNReal.ofReal_one, ENNReal.ofReal_toReal hdec_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hβ_pos).mp hgt
  have hc_sub : vopDecreaseConst C f R - 1 = ENNReal.ofReal (β - 1) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hdec_top, ← ENNReal.ofReal_one]
    rw [← ENNReal.ofReal_sub β zero_le_one]
  have hℓ_lt_β : ℓ_f < β - 1 := by
    rw [hc_sub] at hℓ_lt
    exact (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr h1_lt_β)).mp hℓ_lt
  have hβ_le : ENNReal.ofReal β ≤ vopDecreaseConst C f R :=
    (ENNReal.ofReal_toReal hdec_top).le
  exact global_ideal_solvability_of_le hC hR himg hℓ_nn hℓ_lt_β hβ_le hf_cont hf_lip
    hα_lb hα_ub x₀ p

/-- **Real-valued `Metric.infDist` global ideal solvability error bound**:
because `f p '' R p` is `C p`-bounded, `Metric.hausdorffESemidist (f p '' R p - {f p x₀}) (C p)`
is automatically finite at **every** point `x₀ : EuclideanSpace ℝ (Fin n)`, yielding the real
distance estimate without any extra finite-excess hypothesis at `x₀`. -/
theorem infDist_ieSol_le {P : Type*} {n m : ℕ}
    {C : P → Set (EuclideanSpace ℝ (Fin m))}
    {f : P → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {R : P → Set (EuclideanSpace ℝ (Fin n))} {ℓ_f : ℝ}
    (hC : ∀ p : P, IsProperNontrivialCone (C p))
    (hR : ∀ p : P, (R p).Nonempty ∧ IsClosed (R p))
    (himg : ∀ p : P, IsClosed (f p '' R p) ∧ IsBounded ((f p '' R p) \ C p))
    (hdec_gt : 1 < vopDecreaseConst C f R)
    (hdec_top : vopDecreaseConst C f R ≠ ⊤)
    (hf_cont : ∀ p : P, Continuous (f p))
    (hℓ_nn : 0 ≤ ℓ_f)
    (hℓ_lt : ENNReal.ofReal ℓ_f < vopDecreaseConst C f R - 1)
    (hf_lip : ∀ p : P, ∀ x₁ ∈ (R p)ᶜ, ∀ x₂ ∈ (R p)ᶜ,
      dist (f p x₁) (f p x₂) ≤ ℓ_f * dist x₁ x₂)
    {α : ℝ}
    (hα_lb : ((vopDecreaseConst C f R).toReal - ℓ_f + 1) / 2 < α)
    (hα_ub : α < (vopDecreaseConst C f R).toReal - ℓ_f)
    (x₀ : EuclideanSpace ℝ (Fin n)) (p : P) :
    (ieSol C f R p).Nonempty ∧
      Metric.infDist x₀ (ieSol C f R p) ≤
        ((Metric.hausdorffESemidist (f p '' R p - {f p x₀}) (C p)).toReal +
          ((vopDecreaseConst C f R).toReal - α) * Metric.infDist x₀ (R p)) /
          ((vopDecreaseConst C f R).toReal - α - ℓ_f) := by
  obtain ⟨hne, hedist⟩ := global_ideal_solvability hC hR himg hdec_gt hdec_top hf_cont hℓ_nn hℓ_lt
    hf_lip hα_lb hα_ub x₀ p
  refine ⟨hne, ?_⟩
  have hex₀ : Metric.hausdorffESemidist (f p '' R p - {f p x₀}) (C p) ≠ ⊤ :=
    (excess_vopMap_lt_top_of_isBounded_diff (hC p).nonempty (himg p).2 x₀).ne
  set β : ℝ := (vopDecreaseConst C f R).toReal
  have hκ_pos : 0 < β - α - ℓ_f := by linarith
  have hγ_pos : 0 < β - α := by linarith
  have hnum_nn : 0 ≤ (Metric.hausdorffESemidist (f p '' R p - {f p x₀}) (C p)).toReal +
      (β - α) * Metric.infDist x₀ (R p) :=
    add_nonneg ENNReal.toReal_nonneg (mul_nonneg hγ_pos.le Metric.infDist_nonneg)
  have hrhs_eq :
      (Metric.hausdorffESemidist (f p '' R p - {f p x₀}) (C p) +
          ENNReal.ofReal ((β - α) * Metric.infDist x₀ (R p))) /
          ENNReal.ofReal (β - α - ℓ_f) =
        ENNReal.ofReal
          (((Metric.hausdorffESemidist (f p '' R p - {f p x₀}) (C p)).toReal +
              (β - α) * Metric.infDist x₀ (R p)) / (β - α - ℓ_f)) := by
    conv_lhs =>
      rw [← ENNReal.ofReal_toReal hex₀,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hγ_pos.le Metric.infDist_nonneg),
        ← ENNReal.ofReal_div_of_pos hκ_pos]
  rw [hrhs_eq] at hedist
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hedist
  rwa [ENNReal.toReal_ofReal (div_nonneg hnum_nn hκ_pos.le), ← Metric.infDist] at htoReal

end GlobalIdealSolvability

/-! ### 4. Vector Cone Convexity and Set-Valued Cone Concavity of `vopMap` -/

section ConeConvexity

/-- Vector-valued `C`-convexity of `g : X → Y` on a subset `S ⊆ X`: for every `x₁, x₂ ∈ S` and
`t ∈ [0, 1]`, `t • g x₁ + (1 - t) • g x₂ - g (t • x₁ + (1 - t) • x₂) ∈ C`. -/
def IsConeConvexOn {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (C : Set Y) (g : X → Y) (S : Set X) : Prop :=
  ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    t • g x₁ + (1 - t) • g x₂ - g (t • x₁ + (1 - t) • x₂) ∈ C

/-- Definitional equation for `IsConeConvexOn`. -/
theorem isConeConvexOn_def {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (C : Set Y) (g : X → Y) (S : Set X) :
    IsConeConvexOn C g S =
      (∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        t • g x₁ + (1 - t) • g x₂ - g (t • x₁ + (1 - t) • x₂) ∈ C) := by
  rfl

/-- Unfolding equivalence for `IsConeConvexOn`. -/
@[simp, grind =]
theorem isConeConvexOn_iff {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {C : Set Y} {g : X → Y} {S : Set X} :
    IsConeConvexOn C g S ↔
      ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        t • g x₁ + (1 - t) • g x₂ - g (t • x₁ + (1 - t) • x₂) ∈ C := by
  rfl

/-- Global vector-valued `C`-convexity of `g : X → Y` on the whole space `X`. -/
def IsConeConvex {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (C : Set Y) (g : X → Y) : Prop :=
  ∀ x₁ x₂ : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    t • g x₁ + (1 - t) • g x₂ - g (t • x₁ + (1 - t) • x₂) ∈ C

/-- Definitional equation for `IsConeConvex`. -/
theorem isConeConvex_def {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (C : Set Y) (g : X → Y) :
    IsConeConvex C g =
      (∀ x₁ x₂ : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        t • g x₁ + (1 - t) • g x₂ - g (t • x₁ + (1 - t) • x₂) ∈ C) := by
  rfl

/-- Unfolding equivalence for `IsConeConvex`. -/
@[simp, grind =]
theorem isConeConvex_iff {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {C : Set Y} {g : X → Y} :
    IsConeConvex C g ↔
      ∀ x₁ x₂ : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        t • g x₁ + (1 - t) • g x₂ - g (t • x₁ + (1 - t) • x₂) ∈ C := by
  rfl

/-- `IsConeConvex (nonnegOrthant m) g` is equivalent to scalar convexity of every coordinate
function `x ↦ g x i` on `Set.univ`. -/
theorem isConeConvex_nonnegOrthant_iff {X : Type*} [AddCommMonoid X] [Module ℝ X] {m : ℕ}
    {g : X → EuclideanSpace ℝ (Fin m)} :
    IsConeConvex (nonnegOrthant m) g ↔ ∀ i : Fin m, ConvexOn ℝ univ (fun x ↦ g x i) := by
  rw [isConeConvex_iff]
  constructor
  · intro hg i
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    have hb_eq : b = 1 - a := by linarith
    have ha_le : a ≤ 1 := by linarith
    rw [hb_eq]
    have hmem := (mem_nonnegOrthant_iff.mp (hg x₁ x₂ a ha ha_le)) i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sub_nonneg] at hmem
    exact hmem
  · intro hcoord x₁ x₂ t ht0 ht1
    rw [mem_nonnegOrthant_iff]
    intro i
    have hineq := (hcoord i).2 (mem_univ x₁) (mem_univ x₂) ht0 (sub_nonneg.mpr ht1)
      (add_sub_cancel t 1)
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sub_nonneg] at hineq ⊢
    exact hineq

/-- **Cone concavity of `vopMap` from cone convexity of the objective**:
if `f p : X → Y` is `(C p)`-convex on `X`, then `vopMap f R p : X → Set Y` is `(C p)`-concave on
`X` (without requiring convexity of `R p`). -/
theorem isConeConcave_vopMap_of_isConeConvex {P X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {C : P → Set Y} {f : P → X → Y} {R : P → Set X} {p : P}
    (hf : IsConeConvex (C p) (f p)) :
    IsConeConcave (C p) (vopMap f R p) := by
  rw [isConeConcave_iff]
  intro x₁ x₂ t ht0 ht1 y hy
  rcases mem_vopMap_iff.mp hy with ⟨z, hz, rfl⟩
  have hc : t • f p x₁ + (1 - t) • f p x₂ - f p (t • x₁ + (1 - t) • x₂) ∈ C p :=
    isConeConvex_iff.mp hf x₁ x₂ t ht0 ht1
  have hy₁ : t • (f p z - f p x₁) ∈ t • vopMap f R p x₁ :=
    Set.smul_mem_smul_set (mem_vopMap_iff.mpr ⟨z, hz, rfl⟩)
  have hy₂ : (1 - t) • (f p z - f p x₂) ∈ (1 - t) • vopMap f R p x₂ :=
    Set.smul_mem_smul_set (mem_vopMap_iff.mpr ⟨z, hz, rfl⟩)
  refine ⟨t • (f p z - f p x₁) + (1 - t) • (f p z - f p x₂), ⟨_, hy₁, _, hy₂, rfl⟩,
    t • f p x₁ + (1 - t) • f p x₂ - f p (t • x₁ + (1 - t) • x₂), hc, ?_⟩
  have h1 : t • f p z + (1 - t) • f p z = f p z := by
    rw [← add_smul, add_sub_cancel, one_smul]
  calc
    t • (f p z - f p x₁) + (1 - t) • (f p z - f p x₂) +
        (t • f p x₁ + (1 - t) • f p x₂ - f p (t • x₁ + (1 - t) • x₂))
      = (t • f p z + (1 - t) • f p z) - f p (t • x₁ + (1 - t) • x₂) := by
        simp only [smul_sub]
        abel
    _ = f p z - f p (t • x₁ + (1 - t) • x₂) := by rw [h1]

end ConeConvexity

end Papers.arxiv_2405_01123
