module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Apurva Dhingra, Ankur A. Kulkarni,
"Revisiting Common Randomness, No-signaling and Information Structure in Decentralized Control",
arXiv:2402.16862 (v1), https://arxiv.org/abs/2402.16862v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2402_16862/README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2402_16862.PassiveCounterexamples

import Mathlib.Analysis.Convex.Combination

/-!
# Geometry of the Binary No-Signaling Polytope

This module formalizes Section 3.1.1 ("Geometry of no-signaling and Counter-example 3.1",
including Figure 1 `polytope.jpeg`) of Dhingra and Kulkarni,
*Revisiting Common Randomness, No-signaling and Information Structure in Decentralized Control*
(`arXiv:2402.16862v1`), proved under standard Lean axioms.

We formalize the complete extreme-point and convex-hull structure of the binary local polytope
$\mathscr{L}$ and binary no-signaling polytope $\mathscr{NS}$ on `Fin 2`:
- **Local vertices** (`localVertex`, `LocalVertices`): the 16 deterministic strategies
  $P_{\alpha,\beta,\gamma,\delta}(x, y \mid a, b) = \mathbf{1}_{x = \alpha a + \beta,\,
  y = \gamma b + \delta}$ (`LocalVertices.ncard = 16`), spanning $\mathscr{L}$ as their convex hull
  (`localStrategies_fin2_eq_convexHull_localVertices`), coinciding with the extreme points of
  $\mathscr{L}$ (`extremePoints_localStrategies_fin2`), and all lying in the extreme points of
  $\mathscr{NS}$ (`localVertex_mem_extremePoints_noSignalingStrategies`), together with the strict
  inclusion $\mathscr{B} \subsetneq \mathscr{L}$
  (`behaviouralStrategies_ssubset_localStrategies_fin2`).
- **Non-local vertices** (`nonLocalVertex`, `NonLocalVertices`): the 8 Popescu–Rohrlich vertices
  $P_{\alpha,\beta,\gamma}(x, y \mid a, b) = \frac{1}{2}\mathbf{1}_{x + y = a b + \alpha a +
  \beta b + \gamma}$ (`NonLocalVertices.ncard = 8`), disjoint from `LocalVertices`, lying in
  $\mathscr{NS} \setminus \mathscr{L}$, and forming the non-local extreme points of $\mathscr{NS}$
  (`noSignalingStrategies_fin2_eq_convexHull`, `extremePoints_noSignalingStrategies_fin2`,
  `extremePoints_noSignalingStrategies_diff_localVertices`).
- **Strict polytope inclusion and counterexample decomposition**:
  $\mathscr{L} \subsetneq \mathscr{NS}$ (`localStrategies_ssubset_noSignalingStrategies_fin2`) and
  the explicit decomposition of `binaryCounterexampleStrategy` as a uniform mixture of two local
  vertices and `nonLocalVertex 0 0 0` (`binaryCounterexampleStrategy_eq_vertex_combination`).

## Main declarations
- `Papers.arxiv_2402_16862.localVertex`, `Papers.arxiv_2402_16862.LocalVertices`,
  `Papers.arxiv_2402_16862.localVertex_injective`,
  `Papers.arxiv_2402_16862.ncard_localVertices`,
  `Papers.arxiv_2402_16862.localStrategies_fin2_eq_convexHull_localVertices`,
  `Papers.arxiv_2402_16862.extremePoints_localStrategies_fin2`,
  `Papers.arxiv_2402_16862.behaviouralStrategies_ssubset_localStrategies_fin2`.
- `Papers.arxiv_2402_16862.nonLocalVertex`, `Papers.arxiv_2402_16862.NonLocalVertices`,
  `Papers.arxiv_2402_16862.nonLocalVertex_injective`,
  `Papers.arxiv_2402_16862.ncard_nonLocalVertices`,
  `Papers.arxiv_2402_16862.isNoSignalingStrategy_nonLocalVertex`,
  `Papers.arxiv_2402_16862.not_isLocalStrategy_nonLocalVertex`,
  `Papers.arxiv_2402_16862.disjoint_localVertices_nonLocalVertices`.
- `Papers.arxiv_2402_16862.noSignalingStrategies_fin2_eq_convexHull`,
  `Papers.arxiv_2402_16862.extremePoints_noSignalingStrategies_fin2`,
  `Papers.arxiv_2402_16862.extremePoints_noSignalingStrategies_diff_localVertices`,
  `Papers.arxiv_2402_16862.localStrategies_ssubset_noSignalingStrategies_fin2`,
  `Papers.arxiv_2402_16862.binaryCounterexampleStrategy_eq_vertex_combination`.

## Source correspondence
In `Section3n4_version2.tex` (Section 3.1.1, lines 124–153, and
Figure 1 `polytope.jpeg`) of `arXiv:2402.16862v1`:
- Local vertices (`\label{eq:local_ver}`, lines 130–136): `localVertex`, `LocalVertices`,
  `localVertex_injective`, `ncard_localVertices`, `isBehaviouralStrategy_localVertex`,
  `isLocalStrategy_localVertex`, `isNoSignalingStrategy_localVertex`,
  `localStrategies_fin2_eq_convexHull_localVertices`,
  `localVertex_mem_extremePoints_localStrategies`,
  `localVertex_mem_extremePoints_noSignalingStrategies`,
  `extremePoints_localStrategies_fin2`, `behaviouralStrategies_ssubset_localStrategies_fin2`.
- Non-local vertices and full extreme-point classification of $\mathscr{NS}$
  (`\label{eq:non-local}`, lines 128–146, Figure 1 `\label{fig}`): `nonLocalVertex`,
  `NonLocalVertices`, `nonLocalVertex_injective`, `ncard_nonLocalVertices`,
  `isNoSignalingStrategy_nonLocalVertex`, `not_isLocalStrategy_nonLocalVertex`,
  `disjoint_localVertices_nonLocalVertices`,
  `nonLocalVertex_mem_extremePoints_noSignalingStrategies`,
  `noSignalingStrategies_fin2_eq_convexHull`, `extremePoints_noSignalingStrategies_fin2`,
  `extremePoints_noSignalingStrategies_diff_localVertices`,
  `localStrategies_ssubset_noSignalingStrategies_fin2`,
  `binaryCounterexampleStrategy_eq_vertex_combination`.

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_16862

open scoped BigOperators
open Set

private lemma fin2_eq_zero_or_one (z : Fin 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> simp

private lemma fin2_add_one_eq_iff (z c : Fin 2) : z + 1 = c ↔ z ≠ c := by
  have h : ∀ z c : Fin 2, z + 1 = c ↔ z ≠ c := by decide
  exact h z c

private lemma fin2_one_add_eq_iff (z c : Fin 2) : 1 + z = c ↔ z ≠ c := by
  have h : ∀ z c : Fin 2, 1 + z = c ↔ z ≠ c := by decide
  exact h z c

/-! ### Deterministic Local Vertices of $\mathscr{L}$ and $\mathscr{NS}$ -/

/-- Deterministic local vertex $P_{\alpha,\beta,\gamma,\delta}(x, y \mid a, b) =
\mathbf{1}_{x = \alpha a + \beta,\, y = \gamma b + \delta}$ (with arithmetic in `Fin 2`). -/
def localVertex (α β γ δ : Fin 2) : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  fun a b x y ↦ if x = α * a + β ∧ y = γ * b + δ then 1 else 0

/-- Definitional unfolding of `localVertex`. -/
lemma localVertex_def (α β γ δ : Fin 2) :
    localVertex α β γ δ =
      fun a b x y ↦ if x = α * a + β ∧ y = γ * b + δ then (1 : ℝ) else 0 := by
  rfl

/-- Pointwise evaluation of `localVertex`. -/
@[simp, grind =]
theorem localVertex_apply (α β γ δ a b x y : Fin 2) :
    localVertex α β γ δ a b x y = if x = α * a + β ∧ y = γ * b + δ then 1 else 0 := by
  rfl

/-- The set of the 16 deterministic local vertices of the binary strategy space. -/
def LocalVertices : Set (BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2)) :=
  {P | ∃ α β γ δ : Fin 2, P = localVertex α β γ δ}

/-- Definitional unfolding of `LocalVertices`. -/
lemma localVertices_def :
    LocalVertices = {P | ∃ α β γ δ : Fin 2, P = localVertex α β γ δ} := by
  rfl

/-- Membership in `LocalVertices`. -/
@[simp, grind =]
theorem mem_localVertices_iff {P : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2)} :
    P ∈ LocalVertices ↔ ∃ α β γ δ : Fin 2, P = localVertex α β γ δ := by
  rfl

/-- Two local vertices `localVertex α₁ β₁ γ₁ δ₁` and `localVertex α₂ β₂ γ₂ δ₂` are equal if and
only if all four parameters agree. -/
theorem localVertex_eq_iff (α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : Fin 2) :
    localVertex α₁ β₁ γ₁ δ₁ = localVertex α₂ β₂ γ₂ δ₂ ↔
      α₁ = α₂ ∧ β₁ = β₂ ∧ γ₁ = γ₂ ∧ δ₁ = δ₂ := by
  constructor
  · intro h
    have h00 : localVertex α₁ β₁ γ₁ δ₁ 0 0 β₁ δ₁ = localVertex α₂ β₂ γ₂ δ₂ 0 0 β₁ δ₁ :=
      congrFun (congrFun (congrFun (congrFun h 0) 0) β₁) δ₁
    have hbd : β₁ = β₂ ∧ δ₁ = δ₂ := by
      simp only [localVertex_apply, mul_zero, zero_add, and_self, ↓reduceIte] at h00
      by_contra hne
      simp [hne] at h00
    rcases hbd with ⟨rfl, rfl⟩
    have h11 : localVertex α₁ β₁ γ₁ δ₁ 1 1 (α₁ + β₁) (γ₁ + δ₁) =
        localVertex α₂ β₁ γ₂ δ₁ 1 1 (α₁ + β₁) (γ₁ + δ₁) :=
      congrFun (congrFun (congrFun (congrFun h 1) 1) (α₁ + β₁)) (γ₁ + δ₁)
    have hac : α₁ = α₂ ∧ γ₁ = γ₂ := by
      simp only [localVertex_apply, mul_one, add_right_cancel_iff, and_self, ↓reduceIte] at h11
      by_contra hne
      simp [hne] at h11
    exact ⟨hac.1, rfl, hac.2, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Parameterization of `LocalVertices` by `Fin 2 × Fin 2 × Fin 2 × Fin 2` is injective. -/
theorem localVertex_injective :
    Function.Injective
      (fun t : Fin 2 × Fin 2 × Fin 2 × Fin 2 ↦ localVertex t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  rintro ⟨α₁, β₁, γ₁, δ₁⟩ ⟨α₂, β₂, γ₂, δ₂⟩ h
  rcases (localVertex_eq_iff α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂).mp h with ⟨rfl, rfl, rfl, rfl⟩
  rfl

/-- There are exactly 16 deterministic local vertices (`LocalVertices.ncard = 16`). -/
theorem ncard_localVertices : LocalVertices.ncard = 16 := by
  have hrng : LocalVertices = Set.range
      (fun t : Fin 2 × Fin 2 × Fin 2 × Fin 2 ↦ localVertex t.1 t.2.1 t.2.2.1 t.2.2.2) := by
    ext P
    simp [Prod.exists, eq_comm]
  rw [hrng, Set.ncard_range_of_injective localVertex_injective]
  simp [Nat.card_eq_fintype_card]

/-- Every `localVertex α β γ δ` is a behavioural strategy. -/
theorem isBehaviouralStrategy_localVertex (α β γ δ : Fin 2) :
    IsBehaviouralStrategy (localVertex α β γ δ) := by
  refine isBehaviouralStrategy_iff.mpr ⟨fun a x ↦ if x = α * a + β then 1 else 0,
    fun b y ↦ if y = γ * b + δ then 1 else 0,
    isLocalActionDist_iff.mpr ⟨fun a x ↦ by split_ifs <;> norm_num, fun a ↦ by simp⟩,
    isLocalActionDist_iff.mpr ⟨fun b y ↦ by split_ifs <;> norm_num, fun b ↦ by simp⟩,
    fun a b x y ↦ ?_⟩
  simp only [localVertex_apply]
  split_ifs <;> simp_all

/-- Every `localVertex α β γ δ` is a local strategy. -/
theorem isLocalStrategy_localVertex (α β γ δ : Fin 2) :
    IsLocalStrategy (localVertex α β γ δ) :=
  (isBehaviouralStrategy_localVertex α β γ δ).isLocalStrategy

/-- Every `localVertex α β γ δ` is a no-signaling strategy. -/
theorem isNoSignalingStrategy_localVertex (α β γ δ : Fin 2) :
    IsNoSignalingStrategy (localVertex α β γ δ) :=
  (isBehaviouralStrategy_localVertex α β γ δ).isNoSignalingStrategy

private lemma binaryAction_sum_weights {p : Fin 2 → Fin 2 → ℝ} (hp : IsLocalActionDist p) :
    (∑ α : Fin 2, ∑ β : Fin 2, p 0 β * p 1 (α + β)) = 1 := by
  have hs0 : p 0 0 + p 0 1 = 1 := by simpa [Fin.sum_univ_two] using hp.sum_eq_one 0
  have hs1 : p 1 0 + p 1 1 = 1 := by simpa [Fin.sum_univ_two] using hp.sum_eq_one 1
  simp only [Fin.sum_univ_two]
  have h10 : (1 : Fin 2) + 0 = 1 := rfl
  have h11 : (1 : Fin 2) + 1 = 0 := rfl
  rw [zero_add, zero_add, h10, h11]
  calc
    p 0 0 * p 1 0 + p 0 1 * p 1 1 + (p 0 0 * p 1 1 + p 0 1 * p 1 0)
        = (p 0 0 + p 0 1) * (p 1 0 + p 1 1) := by ring
    _ = 1 := by rw [hs0, hs1, mul_one]

private lemma binaryAction_eq_convex_local (p : Fin 2 → Fin 2 → ℝ) (hp : IsLocalActionDist p)
    (a x : Fin 2) :
    ∑ α : Fin 2, ∑ β : Fin 2,
      (p 0 β * p 1 (α + β)) * (if x = α * a + β then (1 : ℝ) else 0) = p a x := by
  have hs0 : p 0 0 + p 0 1 = 1 := by simpa [Fin.sum_univ_two] using hp.sum_eq_one 0
  have hs1 : p 1 0 + p 1 1 = 1 := by simpa [Fin.sum_univ_two] using hp.sum_eq_one 1
  have h10 : (1 : Fin 2) + 0 = 1 := rfl
  have h11 : (1 : Fin 2) + 1 = 0 := rfl
  rcases fin2_eq_zero_or_one a with rfl | rfl <;> rcases fin2_eq_zero_or_one x with rfl | rfl
  · simp only [Fin.sum_univ_two, mul_zero, zero_add, ↓reduceIte, mul_one, zero_ne_one, mul_zero,
      add_zero]
    linear_combination p 0 0 * hs1
  · simp only [Fin.sum_univ_two, mul_zero, zero_add, h11, one_ne_zero, ↓reduceIte, mul_zero,
      zero_add, mul_one]
    linear_combination p 0 1 * hs1
  · simp only [Fin.sum_univ_two, mul_one, zero_add, h11, ↓reduceIte, zero_ne_one, mul_one,
      mul_zero, add_zero]
    linear_combination p 1 0 * hs0
  · simp only [Fin.sum_univ_two, mul_one, zero_add, h10, h11, ↓reduceIte, one_ne_zero, mul_zero,
      mul_one, zero_add]
    linear_combination p 1 1 * hs0

private lemma sum4_prod_split (u v : Fin 2 → Fin 2 → ℝ) :
    (∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2, u α β * v γ δ) =
      (∑ α : Fin 2, ∑ β : Fin 2, u α β) * (∑ γ : Fin 2, ∑ δ : Fin 2, v γ δ) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ (Finset.mul_sum _ _ _).symm

/-- The binary local strategy set $\mathscr{L}$ equals the convex hull of the 16 deterministic
local vertices `LocalVertices`. -/
theorem localStrategies_fin2_eq_convexHull_localVertices :
    LocalStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2) = convexHull ℝ LocalVertices := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [localStrategies_eq_convexHull_behaviouralStrategies]
    refine convexHull_min (fun P hP ↦ ?_) (convex_convexHull ℝ LocalVertices)
    rw [mem_behaviouralStrategies_iff, isBehaviouralStrategy_iff] at hP
    rcases hP with ⟨pX, pY, hpX, hpY, hfac⟩
    refine mem_convexHull_iff_exists_fintype.mpr
      ⟨Fin 2 × Fin 2 × Fin 2 × Fin 2, inferInstance,
      fun t ↦ (pX 0 t.2.1 * pX 1 (t.1 + t.2.1)) * (pY 0 t.2.2.2 * pY 1 (t.2.2.1 + t.2.2.2)),
      fun t ↦ localVertex t.1 t.2.1 t.2.2.1 t.2.2.2,
      fun t ↦ mul_nonneg (mul_nonneg (hpX.nonneg _ _) (hpX.nonneg _ _))
        (mul_nonneg (hpY.nonneg _ _) (hpY.nonneg _ _)),
      ?_, fun t ↦ mem_localVertices_iff.mpr ⟨t.1, t.2.1, t.2.2.1, t.2.2.2, rfl⟩, ?_⟩
    · simp only [Fintype.sum_prod_type]
      rw [sum4_prod_split, binaryAction_sum_weights hpX, binaryAction_sum_weights hpY, mul_one]
    · funext a b x y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, hfac,
        localVertex_apply]
      have hsplit : ∀ α β γ δ : Fin 2,
          (pX 0 β * pX 1 (α + β)) * (pY 0 δ * pY 1 (γ + δ)) *
            (if x = α * a + β ∧ y = γ * b + δ then (1 : ℝ) else 0) =
            ((pX 0 β * pX 1 (α + β)) * (if x = α * a + β then (1 : ℝ) else 0)) *
              ((pY 0 δ * pY 1 (γ + δ)) * (if y = γ * b + δ then (1 : ℝ) else 0)) := by
        intro α β γ δ
        by_cases hx : x = α * a + β <;> by_cases hy : y = γ * b + δ <;>
          simp only [hx, hy, and_self, and_true, and_false, ↓reduceIte, mul_one, mul_zero,
            zero_mul]
      simp_rw [hsplit]
      rw [sum4_prod_split, binaryAction_eq_convex_local pX hpX a x,
        binaryAction_eq_convex_local pY hpY b y]
  · refine convexHull_min ?_ (convex_localStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2))
    intro P hP
    rcases mem_localVertices_iff.mp hP with ⟨α, β, γ, δ, rfl⟩
    exact mem_localStrategies_iff.mpr (isLocalStrategy_localVertex α β γ δ)

/-- Every local vertex `localVertex α β γ δ` is an extreme point of `NoSignalingStrategies`. -/
theorem localVertex_mem_extremePoints_noSignalingStrategies (α β γ δ : Fin 2) :
    localVertex α β γ δ ∈
      (NoSignalingStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2)).extremePoints ℝ := by
  refine ⟨mem_noSignalingStrategies_iff.mpr (isNoSignalingStrategy_localVertex α β γ δ), ?_⟩
  rintro P₁ hP₁ P₂ hP₂ ⟨u, v, hu, hv, huv, hcomb⟩
  rw [mem_noSignalingStrategies_iff] at hP₁ hP₂
  funext a b x y
  have heq : u * P₁ a b x y + v * P₂ a b x y = localVertex α β γ δ a b x y :=
    congrFun (congrFun (congrFun (congrFun hcomb a) b) x) y
  have hP₁0 : 0 ≤ P₁ a b x y := hP₁.isBipartiteStrategy.nonneg a b x y
  have hP₂0 : 0 ≤ P₂ a b x y := hP₂.isBipartiteStrategy.nonneg a b x y
  have hP₁1 : P₁ a b x y ≤ 1 := hP₁.isBipartiteStrategy.le_one a b x y
  have hP₂1 : P₂ a b x y ≤ 1 := hP₂.isBipartiteStrategy.le_one a b x y
  simp only [localVertex_apply] at heq ⊢
  by_cases hxy : x = α * a + β ∧ y = γ * b + δ
  · rcases hxy with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte] at heq ⊢
    have hdiff : u * (1 - P₁ a b (α * a + β) (γ * b + δ)) +
        v * (1 - P₂ a b (α * a + β) (γ * b + δ)) = 0 := by linarith
    have hu1 : u * (1 - P₁ a b (α * a + β) (γ * b + δ)) = 0 := by nlinarith
    have h1 : 1 - P₁ a b (α * a + β) (γ * b + δ) = 0 :=
      (mul_eq_zero.mp hu1).resolve_left hu.ne'
    linarith
  · simp only [hxy, ↓reduceIte] at heq ⊢
    have hu0 : u * P₁ a b x y = 0 := by nlinarith
    exact (mul_eq_zero.mp hu0).resolve_left hu.ne'

/-- Every local vertex `localVertex α β γ δ` is an extreme point of `LocalStrategies`. -/
theorem localVertex_mem_extremePoints_localStrategies (α β γ δ : Fin 2) :
    localVertex α β γ δ ∈
      (LocalStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2)).extremePoints ℝ :=
  inter_extremePoints_subset_extremePoints_of_subset
    (localStrategies_subset_noSignalingStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2))
    ⟨mem_localStrategies_iff.mpr (isLocalStrategy_localVertex α β γ δ),
      localVertex_mem_extremePoints_noSignalingStrategies α β γ δ⟩

/-- The extreme points of the binary local strategy polytope are precisely `LocalVertices`. -/
theorem extremePoints_localStrategies_fin2 :
    (LocalStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2)).extremePoints ℝ = LocalVertices := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [localStrategies_fin2_eq_convexHull_localVertices]
    exact extremePoints_convexHull_subset
  · intro P hP
    rcases mem_localVertices_iff.mp hP with ⟨α, β, γ, δ, rfl⟩
    exact localVertex_mem_extremePoints_localStrategies α β γ δ

/-- On `Fin 2`, behavioural strategies are strictly contained in local strategies
($\mathscr{B} \subsetneq \mathscr{L}$), since a shared coin flip correlates $(X, Y)$ without
signaling. -/
theorem behaviouralStrategies_ssubset_localStrategies_fin2 :
    BehaviouralStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2) ⊂
      LocalStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2) := by
  refine ⟨behaviouralStrategies_subset_localStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2), ?_⟩
  intro hsub
  let P : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
    (1 / 2 : ℝ) • localVertex 0 0 0 0 + (1 / 2 : ℝ) • localVertex 0 1 0 1
  have hL : P ∈ LocalStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
    convex_localStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2)
      (mem_localStrategies_iff.mpr (isLocalStrategy_localVertex 0 0 0 0))
      (mem_localStrategies_iff.mpr (isLocalStrategy_localVertex 0 1 0 1))
      (by norm_num) (by norm_num) (by norm_num)
  have hB : IsBehaviouralStrategy P := mem_behaviouralStrategies_iff.mp (hsub hL)
  rcases (isBehaviouralStrategy_iff_condIndep_and_noSignaling.mp hB).2 with ⟨hCI, _, _⟩
  have h00 := hCI 0 0 0 0
  simp [P] at h00

/-! ### Popescu–Rohrlich Non-Local Vertices and Complete Classification of $\mathscr{NS}$ -/

/-- Popescu–Rohrlich non-local vertex $P_{\alpha,\beta,\gamma}(x, y \mid a, b)$ assigning `1 / 2`
when $x + y = a b + \alpha a + \beta b + \gamma$ in `Fin 2` and `0` otherwise. -/
def nonLocalVertex (α β γ : Fin 2) : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  fun a b x y ↦ if x + y = a * b + α * a + β * b + γ then 1 / 2 else 0

/-- Definitional unfolding of `nonLocalVertex`. -/
lemma nonLocalVertex_def (α β γ : Fin 2) :
    nonLocalVertex α β γ =
      fun a b x y ↦ if x + y = a * b + α * a + β * b + γ then (1 / 2 : ℝ) else 0 := by
  rfl

/-- Pointwise evaluation of `nonLocalVertex`. -/
@[simp, grind =]
theorem nonLocalVertex_apply (α β γ a b x y : Fin 2) :
    nonLocalVertex α β γ a b x y =
      if x + y = a * b + α * a + β * b + γ then 1 / 2 else 0 := by
  rfl

/-- The set of the 8 non-local extreme vertices of the binary no-signaling polytope. -/
def NonLocalVertices : Set (BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2)) :=
  {P | ∃ α β γ : Fin 2, P = nonLocalVertex α β γ}

/-- Definitional unfolding of `NonLocalVertices`. -/
lemma nonLocalVertices_def :
    NonLocalVertices = {P | ∃ α β γ : Fin 2, P = nonLocalVertex α β γ} := by
  rfl

/-- Membership in `NonLocalVertices`. -/
@[simp, grind =]
theorem mem_nonLocalVertices_iff {P : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2)} :
    P ∈ NonLocalVertices ↔ ∃ α β γ : Fin 2, P = nonLocalVertex α β γ := by
  rfl

/-- Two non-local vertices `nonLocalVertex α₁ β₁ γ₁` and `nonLocalVertex α₂ β₂ γ₂` are equal if
and only if all three parameters agree. -/
theorem nonLocalVertex_eq_iff (α₁ β₁ γ₁ α₂ β₂ γ₂ : Fin 2) :
    nonLocalVertex α₁ β₁ γ₁ = nonLocalVertex α₂ β₂ γ₂ ↔ α₁ = α₂ ∧ β₁ = β₂ ∧ γ₁ = γ₂ := by
  constructor
  · intro h
    have heval : ∀ a b x y : Fin 2,
        x + y = a * b + α₁ * a + β₁ * b + γ₁ →
          x + y = a * b + α₂ * a + β₂ * b + γ₂ := fun a b x y h1 ↦ by
      have heq := congrFun (congrFun (congrFun (congrFun h a) b) x) y
      simp only [nonLocalVertex_apply] at heq
      have hL : (if x + y = a * b + α₁ * a + β₁ * b + γ₁ then (1 / 2 : ℝ) else 0) = 1 / 2 := by
        simp [h1]
      rw [hL] at heq
      by_contra h2
      have hR : (if x + y = a * b + α₂ * a + β₂ * b + γ₂ then (1 / 2 : ℝ) else 0) = 0 := by
        simp [h2]
      rw [hR] at heq
      norm_num at heq
    have h00 : γ₁ = γ₂ := by
      have h' := heval 0 0 0 γ₁ (by simp)
      simp only [mul_zero, zero_add, add_zero] at h'
      exact h'
    subst h00
    have h10 : α₁ = α₂ := by
      have h' := heval 1 0 0 (α₁ + γ₁) (by simp)
      simp only [mul_zero, mul_one, zero_add, add_zero, add_left_inj] at h'
      exact h'
    have h01 : β₁ = β₂ := by
      have h' := heval 0 1 0 (β₁ + γ₁) (by simp)
      simp only [mul_zero, mul_one, zero_add, add_left_inj] at h'
      exact h'
    exact ⟨h10, h01, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Parameterization of `NonLocalVertices` by `Fin 2 × Fin 2 × Fin 2` is injective. -/
theorem nonLocalVertex_injective :
    Function.Injective (fun t : Fin 2 × Fin 2 × Fin 2 ↦ nonLocalVertex t.1 t.2.1 t.2.2) := by
  rintro ⟨α₁, β₁, γ₁⟩ ⟨α₂, β₂, γ₂⟩ h
  rcases (nonLocalVertex_eq_iff α₁ β₁ γ₁ α₂ β₂ γ₂).mp h with ⟨rfl, rfl, rfl⟩
  rfl

/-- There are exactly 8 Popescu–Rohrlich non-local vertices (`NonLocalVertices.ncard = 8`). -/
theorem ncard_nonLocalVertices : NonLocalVertices.ncard = 8 := by
  have hrng : NonLocalVertices = Set.range
      (fun t : Fin 2 × Fin 2 × Fin 2 ↦ nonLocalVertex t.1 t.2.1 t.2.2) := by
    ext P
    simp [Prod.exists, eq_comm]
  rw [hrng, Set.ncard_range_of_injective nonLocalVertex_injective]
  simp [Nat.card_eq_fintype_card]

private lemma marginalX_nonLocalVertex (α β γ a b x : Fin 2) :
    marginalX (nonLocalVertex α β γ) a b x = 1 / 2 := by
  rw [marginalX_apply, Fin.sum_univ_two]
  simp only [nonLocalVertex_apply, add_zero, fin2_add_one_eq_iff]
  by_cases hx : x = a * b + α * a + β * b + γ <;> simp [hx]

private lemma marginalY_nonLocalVertex (α β γ a b y : Fin 2) :
    marginalY (nonLocalVertex α β γ) a b y = 1 / 2 := by
  rw [marginalY_apply, Fin.sum_univ_two]
  simp only [nonLocalVertex_apply, zero_add, fin2_one_add_eq_iff]
  by_cases hy : y = a * b + α * a + β * b + γ <;> simp [hy]

/-- Every non-local vertex `nonLocalVertex α β γ` is a no-signaling strategy. -/
theorem isNoSignalingStrategy_nonLocalVertex (α β γ : Fin 2) :
    IsNoSignalingStrategy (nonLocalVertex α β γ) := by
  refine isNoSignalingStrategy_iff.mpr ⟨isBipartiteStrategy_iff.mpr ⟨fun a b x y ↦ ?_,
    fun a b ↦ ?_⟩, fun a b b' x ↦ ?_, fun a a' b y ↦ ?_⟩
  · simp only [nonLocalVertex_apply]
    split_ifs <;> norm_num
  · rw [Finset.sum_congr rfl fun x _ ↦ (marginalX_apply _ a b x).symm]
    simp_rw [marginalX_nonLocalVertex]
    rw [Fin.sum_univ_two]
    norm_num
  · rw [marginalX_nonLocalVertex, marginalX_nonLocalVertex]
  · rw [marginalY_nonLocalVertex, marginalY_nonLocalVertex]

private lemma nonLocal_s_zero_rel (β γ : Fin 2) :
    (1 * 1 + 0 * 1 + β * 1 + γ : Fin 2) = 0 * 1 + 0 * 0 + β * 1 + γ + 1 := by
  fin_cases β <;> fin_cases γ <;> decide

private lemma nonLocal_s_one_rel (β γ : Fin 2) :
    (1 * 1 + 1 * 1 + β * 1 + γ : Fin 2) = 0 * 1 + 1 * 0 + β * 1 + γ := by
  fin_cases β <;> fin_cases γ <;> decide

private lemma nonLocal_s_10_one_rel (β γ : Fin 2) :
    (1 * 0 + 1 * 1 + β * 0 + γ : Fin 2) = 0 * 0 + 1 * 0 + β * 0 + γ + 1 := by
  fin_cases β <;> fin_cases γ <;> decide

/-- Any binary no-signaling strategy `P` vanishing outside the parity relation
$x + y = a b + \alpha a + \beta b + \gamma$ coincides with `nonLocalVertex α β γ`. -/
private lemma eq_nonLocalVertex_of_support {P : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2)}
    (hP : IsNoSignalingStrategy P) {α β γ : Fin 2}
    (hzero : ∀ a b x y : Fin 2, x + y ≠ a * b + α * a + β * b + γ → P a b x y = 0) :
    P = nonLocalVertex α β γ := by
  let s : Fin 2 → Fin 2 → Fin 2 := fun a b ↦ a * b + α * a + β * b + γ
  have hxy_mX : ∀ a b x y : Fin 2, x + y = s a b →
      P a b x y = marginalX P a 0 x := fun a b x y heq ↦ by
    rw [← hP.marginalX_eq a b 0 x, marginalX_apply, Fin.sum_univ_two]
    rcases fin2_eq_zero_or_one y with rfl | rfl
    · have hne : x + 1 ≠ s a b := fun h ↦
        (fin2_add_one_eq_iff x x).mp (by rwa [← heq, add_zero] at h) rfl
      rw [hzero a b x 1 hne, add_zero]
    · have hne : x + 0 ≠ s a b := fun h ↦
        (fin2_add_one_eq_iff x x).mp (by rw [← heq, add_zero] at h; exact h.symm) rfl
      rw [hzero a b x 0 hne, zero_add]
  have hxy_mY : ∀ a b x y : Fin 2, x + y = s a b →
      P a b x y = marginalY P 0 b y := fun a b x y heq ↦ by
    rw [← hP.marginalY_eq a 0 b y, marginalY_apply, Fin.sum_univ_two]
    rcases fin2_eq_zero_or_one x with rfl | rfl
    · have hne : 1 + y ≠ s a b := fun h ↦
        (fin2_one_add_eq_iff y y).mp (by rwa [← heq, zero_add] at h) rfl
      rw [hzero a b 1 y hne, add_zero]
    · have hne : 0 + y ≠ s a b := fun h ↦
        (fin2_one_add_eq_iff y y).mp (by rw [← heq, zero_add] at h; exact h.symm) rfl
      rw [hzero a b 0 y hne, zero_add]
  have hm_link : ∀ a b x y : Fin 2, x + y = s a b →
      marginalX P a 0 x = marginalY P 0 b y := fun a b x y heq ↦
    (hxy_mX a b x y heq).symm.trans (hxy_mY a b x y heq)
  have hmY_sum : ∀ b z : Fin 2, marginalY P 0 b z + marginalY P 0 b (z + 1) = 1 := fun b z ↦ by
    have hsum := hP.isBipartiteStrategy.sum_marginalY_eq_one 0 b
    rw [Fin.sum_univ_two] at hsum
    rcases fin2_eq_zero_or_one z with rfl | rfl
    · exact hsum
    · simpa [add_comm] using hsum
  have h00 : marginalX P 0 0 0 = marginalY P 0 0 (s 0 0) := hm_link 0 0 0 (s 0 0) (zero_add _)
  have h01 : marginalX P 0 0 0 = marginalY P 0 1 (s 0 1) := hm_link 0 1 0 (s 0 1) (zero_add _)
  have h10 : marginalX P 1 0 0 = marginalY P 0 0 (s 1 0) := hm_link 1 0 0 (s 1 0) (zero_add _)
  have h11 : marginalX P 1 0 0 = marginalY P 0 1 (s 1 1) := hm_link 1 1 0 (s 1 1) (zero_add _)
  have hmX0 : marginalX P 0 0 0 = 1 / 2 ∧ marginalX P 1 0 0 = 1 / 2 := by
    rcases fin2_eq_zero_or_one α with rfl | rfl
    · have hs10 : s 1 0 = s 0 0 := by simp [s]
      have hs11 : s 1 1 = s 0 1 + 1 := nonLocal_s_zero_rel β γ
      rw [hs10, ← h00] at h10
      rw [hs11] at h11
      have hpair := hmY_sum 1 (s 0 1)
      exact ⟨by linarith, by linarith⟩
    · have hs10 : s 1 0 = s 0 0 + 1 := nonLocal_s_10_one_rel β γ
      have hs11 : s 1 1 = s 0 1 := nonLocal_s_one_rel β γ
      rw [hs10] at h10
      rw [hs11, ← h01] at h11
      have hpair := hmY_sum 0 (s 0 0)
      exact ⟨by linarith, by linarith⟩
  have hmX_half : ∀ a x : Fin 2, marginalX P a 0 x = 1 / 2 := fun a x ↦ by
    have hsum := hP.isBipartiteStrategy.sum_marginalX_eq_one a 0
    rw [Fin.sum_univ_two] at hsum
    rcases fin2_eq_zero_or_one a with rfl | rfl <;>
      rcases fin2_eq_zero_or_one x with rfl | rfl <;> linarith [hmX0.1, hmX0.2]
  funext a b x y
  simp only [nonLocalVertex_apply]
  split_ifs with heq
  · rw [hxy_mX a b x y heq, hmX_half a x]
  · exact hzero a b x y heq

/-- Every non-local vertex `nonLocalVertex α β γ` is an extreme point of
`NoSignalingStrategies`. -/
theorem nonLocalVertex_mem_extremePoints_noSignalingStrategies (α β γ : Fin 2) :
    nonLocalVertex α β γ ∈
      (NoSignalingStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2)).extremePoints ℝ := by
  refine ⟨mem_noSignalingStrategies_iff.mpr (isNoSignalingStrategy_nonLocalVertex α β γ), ?_⟩
  rintro P₁ hP₁ P₂ hP₂ ⟨u, v, hu, hv, _, hcomb⟩
  rw [mem_noSignalingStrategies_iff] at hP₁ hP₂
  refine eq_nonLocalVertex_of_support hP₁ fun a b x y hne ↦ ?_
  have heq := congrFun (congrFun (congrFun (congrFun hcomb a) b) x) y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nonLocalVertex_apply, hne, ↓reduceIte] at heq
  have hP₁0 := hP₁.isBipartiteStrategy.nonneg a b x y
  have hP₂0 := hP₂.isBipartiteStrategy.nonneg a b x y
  exact (mul_eq_zero.mp (by nlinarith : u * P₁ a b x y = 0)).resolve_left hu.ne'

/-- `LocalVertices` and `NonLocalVertices` are disjoint. -/
theorem disjoint_localVertices_nonLocalVertices : Disjoint LocalVertices NonLocalVertices := by
  rw [Set.disjoint_left]
  intro P hL hNL
  rcases mem_localVertices_iff.mp hL with ⟨α', β', γ', δ', rfl⟩
  rcases mem_nonLocalVertices_iff.mp hNL with ⟨α, β, γ, h⟩
  have heq := congrFun (congrFun (congrFun (congrFun h 0) 0) 0) γ
  simp only [localVertex_apply, nonLocalVertex_apply, mul_zero, zero_add, add_zero, ↓reduceIte]
    at heq
  split_ifs at heq <;> norm_num at heq

/-- None of the 8 non-local vertices belongs to `LocalStrategies`. -/
theorem not_isLocalStrategy_nonLocalVertex (α β γ : Fin 2) :
    ¬ IsLocalStrategy (nonLocalVertex α β γ) := by
  intro hloc
  have hext : nonLocalVertex α β γ ∈
      (LocalStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2)).extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset
      (localStrategies_subset_noSignalingStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2))
      ⟨mem_localStrategies_iff.mpr hloc,
        nonLocalVertex_mem_extremePoints_noSignalingStrategies α β γ⟩
  rw [extremePoints_localStrategies_fin2] at hext
  exact disjoint_localVertices_nonLocalVertices.notMem_of_mem_right
    (mem_nonLocalVertices_iff.mpr ⟨α, β, γ, rfl⟩) hext

private lemma fin2_eq_add_one_of_ne {z w : Fin 2} (h : z ≠ w) : z = w + 1 := by
  have hdec : ∀ z w : Fin 2, z ≠ w → z = w + 1 := by decide
  exact hdec z w h

private lemma fin2_eq_or_eq_add_one (z w : Fin 2) : z = w ∨ z = w + 1 := by
  have hdec : ∀ z w : Fin 2, z = w ∨ z = w + 1 := by decide
  exact hdec z w

private lemma fin2_add_one_ne_self (z : Fin 2) : z + 1 ≠ z := by
  have hdec : ∀ z : Fin 2, z + 1 ≠ z := by decide
  exact hdec z

private lemma fin2_affine_eval (f : Fin 2 → Fin 2) (a : Fin 2) :
    (f 1 + f 0) * a + f 0 = f a := by
  rcases fin2_eq_zero_or_one a with rfl | rfl
  · simp
  · have hdec : ∀ u v : Fin 2, (u + v) * 1 + v = u := by decide
    exact hdec (f 1) (f 0)

private lemma fin2_even_sum_rel {u00 u01 u10 u11 : Fin 2}
    (heven : u00 + u01 + u10 + u11 = 0) : u01 = (u10 + u00) + u11 := by
  have hdec : ∀ u00 u01 u10 u11 : Fin 2,
      u00 + u01 + u10 + u11 = 0 → u01 = (u10 + u00) + u11 := by decide
  exact hdec u00 u01 u10 u11 heven

private lemma fin2_odd_sum_bilinear {u00 u01 u10 u11 : Fin 2}
    (hodd : u00 + u01 + u10 + u11 = 1) (a b : Fin 2) :
    (if a = 0 then (if b = 0 then u00 else u01) else (if b = 0 then u10 else u11)) =
      a * b + (u10 + u00) * a + (u01 + u00) * b + u00 := by
  have hdec : ∀ u00 u01 u10 u11 a b : Fin 2, u00 + u01 + u10 + u11 = 1 →
      (if a = 0 then (if b = 0 then u00 else u01) else (if b = 0 then u10 else u11)) =
        a * b + (u10 + u00) * a + (u01 + u00) * b + u00 := by decide
  exact hdec u00 u01 u10 u11 a b hodd

/-- If no `localVertex` has support contained in the positive support of a binary no-signaling
strategy `P`, then `P` coincides with one of the 8 Popescu–Rohrlich vertices `NonLocalVertices`. -/
private lemma mem_nonLocalVertices_of_no_localVertex_support
    {P : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2)} (hP : IsNoSignalingStrategy P)
    (hNoLoc : ∀ α β γ δ : Fin 2, ¬ ∀ a b : Fin 2, 0 < P a b (α * a + β) (γ * b + δ)) :
    P ∈ NonLocalVertices := by
  have hNoQuad : ∀ (fX fY : Fin 2 → Fin 2), ¬ ∀ a b : Fin 2, 0 < P a b (fX a) (fY b) := by
    intro fX fY hquad
    refine hNoLoc (fX 1 + fX 0) (fX 0) (fY 1 + fY 0) (fY 0) fun a b ↦ ?_
    rw [fin2_affine_eval fX a, fin2_affine_eval fY b]
    exact hquad a b
  have hex_pos : ∀ a b : Fin 2, ∃ x y : Fin 2, 0 < P a b x y := fun a b ↦ by
    by_contra! hle
    have h0 : ∀ x y : Fin 2, P a b x y = 0 := fun x y ↦
      le_antisymm (hle x y) (hP.isBipartiteStrategy.nonneg a b x y)
    have hs := hP.isBipartiteStrategy.sum_eq_one a b
    simp [h0] at hs
  have hrow_iff : ∀ a b b' x : Fin 2, (∃ y, 0 < P a b x y) ↔ (∃ y, 0 < P a b' x y) := by
    have hpos : ∀ a b x : Fin 2, (∃ y, 0 < P a b x y) ↔ 0 < marginalX P a b x := fun a b x ↦ by
      rw [marginalX_apply, Fin.sum_univ_two]
      have h0 := hP.isBipartiteStrategy.nonneg a b x 0
      have h1 := hP.isBipartiteStrategy.nonneg a b x 1
      exact ⟨fun ⟨y, hy⟩ ↦ by rcases fin2_eq_zero_or_one y with rfl | rfl <;> linarith,
        fun hm ↦ by by_contra! hh; linarith [hh 0, hh 1]⟩
    intro a b b' x
    rw [hpos, hpos, hP.marginalX_eq a b b' x]
  have hcol_iff : ∀ a a' b y : Fin 2, (∃ x, 0 < P a b x y) ↔ (∃ x, 0 < P a' b x y) := by
    have hpos : ∀ a b y : Fin 2, (∃ x, 0 < P a b x y) ↔ 0 < marginalY P a b y := fun a b y ↦ by
      rw [marginalY_apply, Fin.sum_univ_two]
      have h0 := hP.isBipartiteStrategy.nonneg a b 0 y
      have h1 := hP.isBipartiteStrategy.nonneg a b 1 y
      exact ⟨fun ⟨x, hx⟩ ↦ by rcases fin2_eq_zero_or_one x with rfl | rfl <;> linarith,
        fun hm ↦ by by_contra! hh; linarith [hh 0, hh 1]⟩
    intro a a' b y
    rw [hpos, hpos, hP.marginalY_eq a a' b y]
  have hrow_pos : ∀ a b x : Fin 2, ∃ y : Fin 2, 0 < P a b x y := fun a b x ↦ by
    by_contra hnr
    have hnr_all : ∀ b' y : Fin 2, ¬ 0 < P a b' x y := fun b' y hy ↦
      hnr ((hrow_iff a b' b x).mp ⟨y, hy⟩)
    obtain ⟨x₀, y₀, hy₀⟩ := hex_pos a 0
    have hx₀ : x₀ = x + 1 := fin2_eq_add_one_of_ne fun he ↦ hnr_all 0 y₀ (he ▸ hy₀)
    subst hx₀
    obtain ⟨x₁, hx₁⟩ := (hcol_iff a (a + 1) 0 y₀).mp ⟨x + 1, hy₀⟩
    obtain ⟨y₁, hy₁⟩ := (hrow_iff (a + 1) 0 1 x₁).mp ⟨y₀, hx₁⟩
    obtain ⟨x', hx'⟩ := (hcol_iff (a + 1) a 1 y₁).mp ⟨x₁, hy₁⟩
    have hx'eq : x' = x + 1 := fin2_eq_add_one_of_ne fun he ↦ hnr_all 1 y₁ (he ▸ hx')
    subst hx'eq
    refine hNoQuad (fun a' ↦ if a' = a then x + 1 else x₁)
      (fun b' ↦ if b' = 0 then y₀ else y₁) fun a' b' ↦ ?_
    have ha_ne : a + 1 ≠ a := fin2_add_one_ne_self a
    rcases fin2_eq_or_eq_add_one a' a with rfl | rfl <;>
      rcases fin2_eq_zero_or_one b' with rfl | rfl <;>
      simp only [↓reduceIte, ha_ne, one_ne_zero]
    · exact hy₀
    · exact hx'
    · exact hx₁
    · exact hy₁
  have hcol_pos : ∀ a b y : Fin 2, ∃ x : Fin 2, 0 < P a b x y := fun a b y ↦ by
    by_contra hnc
    have hnc_all : ∀ a' x : Fin 2, ¬ 0 < P a' b x y := fun a' x hx ↦
      hnc ((hcol_iff a' a b y).mp ⟨x, hx⟩)
    obtain ⟨x₀, y₀, hx₀⟩ := hex_pos 0 b
    have hy₀ : y₀ = y + 1 := fin2_eq_add_one_of_ne fun he ↦ hnc_all 0 x₀ (he ▸ hx₀)
    subst hy₀
    obtain ⟨y₁, hy₁⟩ := (hrow_iff 0 b (b + 1) x₀).mp ⟨y + 1, hx₀⟩
    obtain ⟨x₁, hx₁⟩ := (hcol_iff 0 1 (b + 1) y₁).mp ⟨x₀, hy₁⟩
    obtain ⟨y', hy'⟩ := (hrow_iff 1 (b + 1) b x₁).mp ⟨y₁, hx₁⟩
    have hy'eq : y' = y + 1 := fin2_eq_add_one_of_ne fun he ↦ hnc_all 1 x₁ (he ▸ hy')
    subst hy'eq
    refine hNoQuad (fun a' ↦ if a' = 0 then x₀ else x₁)
      (fun b' ↦ if b' = b then y + 1 else y₁) fun a' b' ↦ ?_
    have hb_ne : b + 1 ≠ b := fin2_add_one_ne_self b
    rcases fin2_eq_zero_or_one a' with rfl | rfl <;>
      rcases fin2_eq_or_eq_add_one b' b with rfl | rfl <;>
      simp only [↓reduceIte, hb_ne, one_ne_zero]
    · exact hx₀
    · exact hy₁
    · exact hy'
    · exact hx₁
  have hnot_both : ∀ a b x : Fin 2, ¬ (0 < P a b x 0 ∧ 0 < P a b x 1) := by
    rintro a b x ⟨hp0, hp1⟩
    have hpall : ∀ y : Fin 2, 0 < P a b x y := fun y ↦ by
      rcases fin2_eq_zero_or_one y with rfl | rfl <;> assumption
    obtain ⟨y₁, hy₁⟩ := hrow_pos a (b + 1) x
    obtain ⟨x₁, hx₁⟩ := hcol_pos (a + 1) (b + 1) y₁
    obtain ⟨y₀, hy₀⟩ := hrow_pos (a + 1) b x₁
    refine hNoQuad (fun a' ↦ if a' = a then x else x₁)
      (fun b' ↦ if b' = b then y₀ else y₁) fun a' b' ↦ ?_
    have ha_ne : a + 1 ≠ a := fin2_add_one_ne_self a
    have hb_ne : b + 1 ≠ b := fin2_add_one_ne_self b
    rcases fin2_eq_or_eq_add_one a' a with rfl | rfl <;>
      rcases fin2_eq_or_eq_add_one b' b with rfl | rfl <;>
      simp only [↓reduceIte, ha_ne, hb_ne]
    · exact hpall y₀
    · exact hy₁
    · exact hy₀
    · exact hx₁
  classical
  let s : Fin 2 → Fin 2 → Fin 2 := fun a b ↦ if 0 < P a b 0 0 then 0 else 1
  have hs0 : ∀ a b : Fin 2, 0 < P a b 0 (s a b) := fun a b ↦ by
    dsimp only [s]
    split_ifs with h0
    · exact h0
    · obtain ⟨y, hy⟩ := hrow_pos a b 0
      rcases fin2_eq_zero_or_one y with rfl | rfl
      · exact (h0 hy).elim
      · exact hy
  have hs1 : ∀ a b : Fin 2, 0 < P a b 1 (1 + s a b) := fun a b ↦ by
    obtain ⟨x, hx⟩ := hcol_pos a b (1 + s a b)
    rcases fin2_eq_zero_or_one x with rfl | rfl
    · exfalso
      have h0 := hs0 a b
      rcases fin2_eq_zero_or_one (s a b) with hs | hs
      · rw [hs] at h0 hx; exact hnot_both a b 0 ⟨h0, hx⟩
      · rw [hs] at h0 hx; exact hnot_both a b 0 ⟨hx, h0⟩
    · exact hx
  have hs_pos : ∀ a b x : Fin 2, 0 < P a b x (x + s a b) := fun a b x ↦ by
    rcases fin2_eq_zero_or_one x with rfl | rfl
    · simpa using hs0 a b
    · exact hs1 a b
  have hs_zero : ∀ a b x y : Fin 2, x + y ≠ s a b → P a b x y = 0 := fun a b x y hne ↦ by
    have hy_ne : y ≠ x + s a b := by
      intro hy
      apply hne
      subst hy
      have hdec : ∀ u v : Fin 2, u + (u + v) = v := by decide
      exact hdec x (s a b)
    have hn : ¬ 0 < P a b x y := by
      intro hpy
      have hpx := hs_pos a b x
      rcases fin2_eq_zero_or_one y with rfl | rfl <;>
        rcases fin2_eq_zero_or_one (x + s a b) with hxs | hxs
      · exact hy_ne hxs.symm
      · rw [hxs] at hpx; exact hnot_both a b x ⟨hpy, hpx⟩
      · rw [hxs] at hpx; exact hnot_both a b x ⟨hpx, hpy⟩
      · exact hy_ne hxs.symm
    exact le_antisymm (not_lt.mp hn) (hP.isBipartiteStrategy.nonneg a b x y)
  have hodd : s 0 0 + s 0 1 + s 1 0 + s 1 1 = 1 := by
    rcases fin2_eq_zero_or_one (s 0 0 + s 0 1 + s 1 0 + s 1 1) with heven | hodd
    · exfalso
      refine hNoQuad (fun a ↦ if a = 0 then 0 else s 1 0 + s 0 0)
        (fun b ↦ if b = 0 then s 0 0 else s 0 1) fun a b ↦ ?_
      rcases fin2_eq_zero_or_one a with rfl | rfl <;>
        rcases fin2_eq_zero_or_one b with rfl | rfl <;>
        simp only [↓reduceIte, one_ne_zero]
      · simpa using hs_pos 0 0 0
      · simpa using hs_pos 0 1 0
      · have hrel : s 0 0 = (s 1 0 + s 0 0) + s 1 0 := by
          have hdec : ∀ u v : Fin 2, v = (u + v) + u := by decide
          exact hdec (s 1 0) (s 0 0)
        have h10 := hs_pos 1 0 (s 1 0 + s 0 0)
        rwa [← hrel] at h10
      · rw [fin2_even_sum_rel heven]
        exact hs_pos 1 1 (s 1 0 + s 0 0)
    · exact hodd
  let α : Fin 2 := s 1 0 + s 0 0
  let β : Fin 2 := s 0 1 + s 0 0
  let γ : Fin 2 := s 0 0
  have hs_eq : ∀ a b : Fin 2, s a b = a * b + α * a + β * b + γ := by
    intro a b
    have htab : s a b =
        (if a = 0 then (if b = 0 then s 0 0 else s 0 1)
         else (if b = 0 then s 1 0 else s 1 1)) := by
      rcases fin2_eq_zero_or_one a with rfl | rfl <;>
        rcases fin2_eq_zero_or_one b with rfl | rfl <;> rfl
    rw [htab]
    exact fin2_odd_sum_bilinear hodd a b
  refine mem_nonLocalVertices_iff.mpr
    ⟨α, β, γ, eq_nonLocalVertex_of_support hP fun a b x y hne ↦ ?_⟩
  exact hs_zero a b x y (by rwa [hs_eq a b])

private lemma fin2_two_entries_le_sum (f : Fin 2 → Fin 2 → ℝ) (hf : ∀ x y, 0 ≤ f x y)
    {x₀ y₀ x y : Fin 2} (hne : ¬ (x = x₀ ∧ y = y₀)) :
    f x₀ y₀ + f x y ≤ ∑ x' : Fin 2, ∑ y' : Fin 2, f x' y' := by
  have h00 := hf 0 0
  have h01 := hf 0 1
  have h10 := hf 1 0
  have h11 := hf 1 1
  simp only [Fin.sum_univ_two]
  rcases fin2_eq_zero_or_one x₀ with rfl | rfl <;>
    rcases fin2_eq_zero_or_one y₀ with rfl | rfl <;>
    rcases fin2_eq_zero_or_one x with rfl | rfl <;>
    rcases fin2_eq_zero_or_one y with rfl | rfl
  · exact (hne ⟨rfl, rfl⟩).elim
  · linarith
  · linarith
  · linarith
  · linarith
  · exact (hne ⟨rfl, rfl⟩).elim
  · linarith
  · linarith
  · linarith
  · linarith
  · exact (hne ⟨rfl, rfl⟩).elim
  · linarith
  · linarith
  · linarith
  · linarith
  · exact (hne ⟨rfl, rfl⟩).elim

/-- Peeling step: if a binary no-signaling strategy `P` is strictly positive on the support of
`localVertex α β γ δ`, then either `P = localVertex α β γ δ` or `P` is a strict convex combination
`ε • localVertex α β γ δ + (1 - ε) • Q` with `Q ∈ NoSignalingStrategies` having strictly smaller
support. -/
private lemma peel_localVertex {P : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2)}
    (hP : IsNoSignalingStrategy P) {α β γ δ : Fin 2}
    (hsupp : ∀ a b : Fin 2, 0 < P a b (α * a + β) (γ * b + δ)) :
    P = localVertex α β γ δ ∨
      ∃ (ε : ℝ) (Q : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2)),
        0 < ε ∧ ε < 1 ∧ IsNoSignalingStrategy Q ∧
        P = ε • localVertex α β γ δ + (1 - ε) • Q ∧
        (∀ a b x y : Fin 2, P a b x y = 0 → Q a b x y = 0) ∧
        ∃ a₀ b₀ : Fin 2, Q a₀ b₀ (α * a₀ + β) (γ * b₀ + δ) = 0 := by
  let S : Finset (Fin 2 × Fin 2) := Finset.univ
  obtain ⟨⟨a₀, b₀⟩, _, hmin⟩ :=
    S.exists_min_image (fun ab ↦ P ab.1 ab.2 (α * ab.1 + β) (γ * ab.2 + δ)) Finset.univ_nonempty
  let ε : ℝ := P a₀ b₀ (α * a₀ + β) (γ * b₀ + δ)
  have hε_pos : 0 < ε := hsupp a₀ b₀
  have hε_le : ∀ a b : Fin 2, ε ≤ P a b (α * a + β) (γ * b + δ) := fun a b ↦
    hmin (a, b) (Finset.mem_univ _)
  have hε_le_one : ε ≤ 1 := hP.isBipartiteStrategy.le_one a₀ b₀ _ _
  rcases eq_or_lt_of_le hε_le_one with hε1 | hε_lt
  · left
    funext a b x y
    have hdiag : P a b (α * a + β) (γ * b + δ) = 1 :=
      le_antisymm (hP.isBipartiteStrategy.le_one a b _ _) (hε1 ▸ hε_le a b)
    simp only [localVertex_apply]
    split_ifs with hxy
    · rcases hxy with ⟨rfl, rfl⟩; exact hdiag
    · by_contra hne
      have hpos : 0 < P a b x y :=
        lt_of_le_of_ne (hP.isBipartiteStrategy.nonneg a b x y) (Ne.symm hne)
      have hsum := hP.isBipartiteStrategy.sum_eq_one a b
      have hle_sum := fin2_two_entries_le_sum (P a b) (hP.isBipartiteStrategy.nonneg a b) hxy
      linarith
  · right
    let L := localVertex α β γ δ
    have h1m : 0 < 1 - ε := sub_pos.mpr hε_lt
    let Q : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
      fun a b x y ↦ (P a b x y - ε * L a b x y) / (1 - ε)
    have hQ0 : ∀ a b x y : Fin 2, 0 ≤ Q a b x y := fun a b x y ↦ by
      refine div_nonneg ?_ h1m.le
      simp only [L, localVertex_apply]
      split_ifs with hxy
      · rcases hxy with ⟨rfl, rfl⟩; linarith [hε_le a b]
      · linarith [hP.isBipartiteStrategy.nonneg a b x y]
    have hmX_L : ∀ a b x : Fin 2, marginalX L a b x = if x = α * a + β then 1 else 0 := by
      intro a b x
      rw [marginalX_apply, Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one (γ * b + δ) with hy | hy <;>
        simp [L, localVertex_apply, hy]
    have hmY_L : ∀ a b y : Fin 2, marginalY L a b y = if y = γ * b + δ then 1 else 0 := by
      intro a b y
      rw [marginalY_apply, Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one (α * a + β) with hx | hx <;>
        simp [L, localVertex_apply, hx]
    have hmX_Q : ∀ a b x : Fin 2,
        marginalX Q a b x = (marginalX P a b x - ε * if x = α * a + β then 1 else 0) / (1 - ε) := by
      intro a b x
      rw [marginalX_apply]
      dsimp only [Q]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← marginalX_apply,
        ← marginalX_apply, hmX_L]
    have hmY_Q : ∀ a b y : Fin 2,
        marginalY Q a b y = (marginalY P a b y - ε * if y = γ * b + δ then 1 else 0) / (1 - ε) := by
      intro a b y
      rw [marginalY_apply]
      dsimp only [Q]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← marginalY_apply,
        ← marginalY_apply, hmY_L]
    have hQ_NS : IsNoSignalingStrategy Q := by
      refine isNoSignalingStrategy_iff.mpr ⟨isBipartiteStrategy_iff.mpr ⟨hQ0, fun a b ↦ ?_⟩,
        fun a b b' x ↦ ?_, fun a a' b y ↦ ?_⟩
      · rw [Finset.sum_congr rfl fun x _ ↦ (marginalX_apply _ a b x).symm]
        simp_rw [hmX_Q, ← Finset.sum_div, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hP.isBipartiteStrategy.sum_marginalX_eq_one a b]
        rw [Fin.sum_univ_two]
        rcases fin2_eq_zero_or_one (α * a + β) with hx | hx <;>
          simp [hx, div_self h1m.ne']
      · rw [hmX_Q, hmX_Q, hP.marginalX_eq a b b' x]
      · rw [hmY_Q, hmY_Q, hP.marginalY_eq a a' b y]
    refine ⟨ε, Q, hε_pos, hε_lt, hQ_NS, ?_, ?_, a₀, b₀, ?_⟩
    · funext a b x y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Q, L]
      rw [mul_div_cancel₀ _ h1m.ne']
      ring
    · intro a b x y hp0
      have hL0 : L a b x y = 0 := by
        simp only [L, localVertex_apply]
        split_ifs with hxy
        · rcases hxy with ⟨rfl, rfl⟩
          linarith [hsupp a b]
        · rfl
      simp [Q, hp0, hL0]
    · simp [Q, L, localVertex_apply, ε]

/-- **Convex-hull theorem for the binary no-signaling polytope**:
`NoSignalingStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2)` is the convex hull of the union of the 16
deterministic local vertices `LocalVertices` and the 8 Popescu–Rohrlich vertices
`NonLocalVertices`. -/
theorem noSignalingStrategies_fin2_eq_convexHull :
    NoSignalingStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2) =
      convexHull ℝ (LocalVertices ∪ NonLocalVertices) := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · let suppCard : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2) → ℕ :=
      fun P ↦ (Finset.univ.filter fun t : Fin 2 × Fin 2 × Fin 2 × Fin 2 ↦
        P t.1 t.2.1 t.2.2.1 t.2.2.2 ≠ 0).card
    have hind : ∀ n : ℕ, ∀ P : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2),
        suppCard P = n → IsNoSignalingStrategy P →
          P ∈ convexHull ℝ (LocalVertices ∪ NonLocalVertices) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro P hn hP
        by_cases hExLoc : ∃ α β γ δ : Fin 2, ∀ a b : Fin 2, 0 < P a b (α * a + β) (γ * b + δ)
        · rcases hExLoc with ⟨α, β, γ, δ, hsupp⟩
          rcases peel_localVertex hP hsupp with rfl |
            ⟨ε, Q, hε0, hε1, hQ, hcomb, hQzero, a₀, b₀, hQ0⟩
          · exact subset_convexHull ℝ _ (Or.inl (mem_localVertices_iff.mpr ⟨α, β, γ, δ, rfl⟩))
          · have hlt : suppCard Q < n := by
              rw [← hn]
              refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
              · intro t ht
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
                exact fun hp0 ↦ ht (hQzero t.1 t.2.1 t.2.2.1 t.2.2.2 hp0)
              · refine ⟨(a₀, b₀, α * a₀ + β, γ * b₀ + δ), ?_, ?_⟩
                · simp [(hsupp a₀ b₀).ne']
                · simp [hQ0]
            have hLmem : localVertex α β γ δ ∈ convexHull ℝ (LocalVertices ∪ NonLocalVertices) :=
              subset_convexHull ℝ _ (Or.inl (mem_localVertices_iff.mpr ⟨α, β, γ, δ, rfl⟩))
            have hQmem : Q ∈ convexHull ℝ (LocalVertices ∪ NonLocalVertices) :=
              ih (suppCard Q) hlt Q rfl hQ
            rw [hcomb]
            exact convex_convexHull ℝ _ hLmem hQmem hε0.le (sub_nonneg.mpr hε1.le)
              (add_sub_cancel _ _)
        · exact subset_convexHull ℝ _
            (Or.inr (mem_nonLocalVertices_of_no_localVertex_support hP
              fun α β γ δ h ↦ hExLoc ⟨α, β, γ, δ, h⟩))
    intro P hP
    exact hind (suppCard P) P rfl (mem_noSignalingStrategies_iff.mp hP)
  · refine convexHull_min ?_ (convex_noSignalingStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2))
    rintro P (hL | hNL)
    · rcases mem_localVertices_iff.mp hL with ⟨α, β, γ, δ, rfl⟩
      exact mem_noSignalingStrategies_iff.mpr (isNoSignalingStrategy_localVertex α β γ δ)
    · rcases mem_nonLocalVertices_iff.mp hNL with ⟨α, β, γ, rfl⟩
      exact mem_noSignalingStrategies_iff.mpr (isNoSignalingStrategy_nonLocalVertex α β γ)

/-- **Extreme-point classification of the binary no-signaling polytope**:
the extreme points of `NoSignalingStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2)` are precisely the 16
deterministic local vertices `LocalVertices` together with the 8 Popescu–Rohrlich non-local
vertices `NonLocalVertices`. -/
theorem extremePoints_noSignalingStrategies_fin2 :
    (NoSignalingStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2)).extremePoints ℝ =
      LocalVertices ∪ NonLocalVertices := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [noSignalingStrategies_fin2_eq_convexHull]
    exact extremePoints_convexHull_subset
  · rintro P (hL | hNL)
    · rcases mem_localVertices_iff.mp hL with ⟨α, β, γ, δ, rfl⟩
      exact localVertex_mem_extremePoints_noSignalingStrategies α β γ δ
    · rcases mem_nonLocalVertices_iff.mp hNL with ⟨α, β, γ, rfl⟩
      exact nonLocalVertex_mem_extremePoints_noSignalingStrategies α β γ

/-- Excluding `LocalVertices` from the extreme points of the binary no-signaling polytope yields
precisely `NonLocalVertices`. -/
theorem extremePoints_noSignalingStrategies_diff_localVertices :
    (NoSignalingStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2)).extremePoints ℝ \ LocalVertices =
      NonLocalVertices := by
  rw [extremePoints_noSignalingStrategies_fin2, Set.union_sdiff_left,
    disjoint_localVertices_nonLocalVertices.sdiff_eq_right]

/-- In the binary setting, the local polytope is strictly contained in the no-signaling polytope
($\mathscr{L} \subsetneq \mathscr{NS}$). -/
theorem localStrategies_ssubset_noSignalingStrategies_fin2 :
    LocalStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2) ⊂
      NoSignalingStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  ⟨localStrategies_subset_noSignalingStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2),
    fun hsub ↦ not_isLocalStrategy_nonLocalVertex 0 0 0
      (mem_localStrategies_iff.mp
        (hsub (mem_noSignalingStrategies_iff.mpr (isNoSignalingStrategy_nonLocalVertex 0 0 0))))⟩

/-- Explicit convex decomposition of `binaryCounterexampleStrategy` as a uniform mixture of two
local vertices (`localVertex 1 1 1 0`, `localVertex 1 0 0 0`) and the Popescu–Rohrlich non-local
vertex `nonLocalVertex 0 0 0`. -/
theorem binaryCounterexampleStrategy_eq_vertex_combination :
    binaryCounterexampleStrategy =
      (1 / 3 : ℝ) • localVertex 1 1 1 0 +
        (1 / 3 : ℝ) • localVertex 1 0 0 0 +
        (1 / 3 : ℝ) • nonLocalVertex 0 0 0 := by
  funext a b x y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, binaryCounterexampleStrategy_apply,
    localVertex_apply, nonLocalVertex_apply]
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> norm_num

end Papers.arxiv_2402_16862
