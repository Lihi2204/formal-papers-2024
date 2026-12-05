module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Raja, "Covering $B_X$ by finitely
   many convex sets", arXiv:2406.17373, https://arxiv.org/abs/2406.17373. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matias Raja,
"Covering $B_X$ by finitely many convex sets", arXiv:2406.17373,
https://arxiv.org/abs/2406.17373. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2406_17373/README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Cofinite

/-!
# Subspace Balls and Covering Lemmas in Normed Spaces

Foundational definitions and auxiliary geometric and topological covering lemmas for
Matias Raja, *Covering $B_X$ by finitely many convex sets*, `arXiv:2406.17373`.

Given a real normed space $X$, a subset $A \subseteq X$, and a linear subspace $Y \subseteq X$
with relative closed unit ball $B_Y = B_X \cap Y$, we formalize the predicates expressing that $A$
contains a translate $x + r B_Y$ of an $n$-dimensional, infinite-dimensional, or
finite-codimensional ball of radius $r$, together with perturbation bounds for bounded convex
neighborhoods of the origin and finite closed covering reductions.

## Main declarations

- **Subspace unit balls and ball-containment predicates** (`Papers.arxiv_2406_17373`):
  - `subspaceUnitBall`, `subspaceUnitBall_def`, `mem_subspaceUnitBall_iff`,
    `zero_mem_subspaceUnitBall`, `neg_mem_subspaceUnitBall`, `smul_mem_subspaceUnitBall`,
    `convex_subspaceUnitBall`, `subspaceUnitBall_eq_image_closedBall`.
  - `ContainsDimBall`, `containsDimBall_def`,
    `containsDimBall_iff_singleton_add_smul_subset`, `ContainsDimBall.mono`,
    `ContainsDimBall.of_radius_le`, `ContainsDimBall.of_dim_le`,
    `containsDimBall_smul_iff`, `containsDimBall_neg_iff`, `containsDimBall_vadd_iff`,
    `containsDimBall_closedBall_one`, `le_one_of_containsDimBall_closedBall_one`.
  - `ContainsInfDimBall`, `containsInfDimBall_def`,
    `containsInfDimBall_iff_singleton_add_smul_subset`, `ContainsInfDimBall.containsDimBall`,
    `ContainsInfDimBall.mono`, `ContainsInfDimBall.of_radius_le`,
    `containsInfDimBall_smul_iff`, `containsInfDimBall_neg_iff`, `containsInfDimBall_vadd_iff`.
  - `ContainsFinCodimBall`, `containsFinCodimBall_def`,
    `containsFinCodimBall_iff_singleton_add_smul_subset`,
    `ContainsFinCodimBall.containsInfDimBall`, `ContainsFinCodimBall.mono`,
    `ContainsFinCodimBall.of_radius_le`, `containsFinCodimBall_smul_iff`,
    `containsFinCodimBall_neg_iff`, `containsFinCodimBall_vadd_iff`,
    `isClosed_containsFinCodimBall_iff_exists_isClosed`.
- **Perturbation and finite closed cover lemmas**:
  - `exists_add_ball_subset_smul_and_smul_subset_add_ball`.
  - `subset_biUnion_interior_nonempty_of_subset_closure_interior`,
    `convex_subset_biUnion_interior_nonempty`, `convex_subset_iUnion_interior_nonempty_fin`.
  - `erratumTech2Set`, `erratumTech2Cover`, `erratumTech2_counterexample`.

## Source correspondence

- Section 1 (`main.tex`, lines 62–64):
  `subspaceUnitBall`, `ContainsDimBall`, `ContainsInfDimBall`, `ContainsFinCodimBall`.
- Section 2, Lemma 2.3 (`\label{tech_1}`, lines 125–129):
  `exists_add_ball_subset_smul_and_smul_subset_add_ball`.
- Section 2, Lemma 2.4 (`\label{tech_2}`, lines 131–142):
  `subset_biUnion_interior_nonempty_of_subset_closure_interior`,
  `convex_subset_biUnion_interior_nonempty`, `convex_subset_iUnion_interior_nonempty_fin`.

## Formalization Notes

- In Lemma 2.4 (`\label{tech_2}`, `main.tex`, lines 131–135) of `arXiv:2406.17373`, the literal
  hypotheses state only that $A \subseteq X$ is closed with nonempty interior, without requiring
  $A$ to be regular closed ($A \subseteq \overline{A^{\circ}}$) or convex. If $A$ has an isolated
  point outside $\overline{A^{\circ}}$, that point can be covered by a singleton closed convex
  piece with empty interior, as witnessed in $\ell_2$ by `erratumTech2Set`, `erratumTech2Cover`,
  and `erratumTech2_counterexample`. In all downstream uses in the paper $A$ is convex (such as
  $B_X$), so $A \subseteq \overline{A^{\circ}}$ holds automatically; we formalize both the general
  regular-closed topological criterion
  `subset_biUnion_interior_nonempty_of_subset_closure_interior` and the convex specialization
  `convex_subset_biUnion_interior_nonempty`.
-/

public section

open scoped Pointwise ENNReal

namespace Papers.arxiv_2406_17373

/-! ### Subspace unit balls and ball-containment predicates -/

section Seminormed

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The relative closed unit ball $B_Y = B_X \cap Y$ of a linear subspace $Y \subseteq X$. -/
def subspaceUnitBall (Y : Submodule ℝ X) : Set X :=
  Metric.closedBall (0 : X) 1 ∩ (Y : Set X)

theorem subspaceUnitBall_def (Y : Submodule ℝ X) :
    subspaceUnitBall Y = Metric.closedBall (0 : X) 1 ∩ (Y : Set X) := by
  rfl

@[simp, grind =]
theorem mem_subspaceUnitBall_iff {Y : Submodule ℝ X} {x : X} :
    x ∈ subspaceUnitBall Y ↔ ‖x‖ ≤ 1 ∧ x ∈ Y := by
  simp [subspaceUnitBall]

/-- The origin belongs to the unit ball of every linear subspace. -/
theorem zero_mem_subspaceUnitBall (Y : Submodule ℝ X) : (0 : X) ∈ subspaceUnitBall Y := by
  simp

/-- The unit ball of a linear subspace is symmetric under negation. -/
theorem neg_mem_subspaceUnitBall {Y : Submodule ℝ X} {y : X} (hy : y ∈ subspaceUnitBall Y) :
    -y ∈ subspaceUnitBall Y := by
  rcases mem_subspaceUnitBall_iff.mp hy with ⟨hnorm, hyY⟩
  exact mem_subspaceUnitBall_iff.mpr ⟨by simpa using hnorm, Y.neg_mem hyY⟩

/-- The unit ball of a linear subspace is balanced under real scalars with $|c| \le 1$. -/
theorem smul_mem_subspaceUnitBall {Y : Submodule ℝ X} {c : ℝ} (hc : |c| ≤ 1) {y : X}
    (hy : y ∈ subspaceUnitBall Y) : c • y ∈ subspaceUnitBall Y := by
  rcases mem_subspaceUnitBall_iff.mp hy with ⟨hnorm, hyY⟩
  refine mem_subspaceUnitBall_iff.mpr ⟨?_, Y.smul_mem c hyY⟩
  calc
    ‖c • y‖ = |c| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * 1 := mul_le_mul hc hnorm (norm_nonneg y) zero_le_one
    _ = 1 := one_mul 1

/-- The unit ball of a linear subspace is convex. -/
theorem convex_subspaceUnitBall (Y : Submodule ℝ X) : Convex ℝ (subspaceUnitBall Y) :=
  (convex_closedBall (0 : X) 1).inter Y.convex

/-- The relative unit ball `subspaceUnitBall Y` coincides with the image in `X` of the intrinsic
closed unit ball of `Y`. -/
theorem subspaceUnitBall_eq_image_closedBall (Y : Submodule ℝ X) :
    subspaceUnitBall Y = Subtype.val '' Metric.closedBall (0 : Y) 1 := by
  ext x
  constructor
  · intro hx
    rcases mem_subspaceUnitBall_iff.mp hx with ⟨hnorm, hxY⟩
    refine ⟨⟨x, hxY⟩, ?_, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
  · rintro ⟨⟨y, hyY⟩, hy, rfl⟩
    have hnorm : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    exact mem_subspaceUnitBall_iff.mpr ⟨hnorm, hyY⟩

private lemma forall_subspaceUnitBall_iff_singleton_add_smul_subset {r : ℝ} {A : Set X} {x : X}
    {Y : Submodule ℝ X} :
    (∀ y ∈ subspaceUnitBall Y, x + r • y ∈ A) ↔ ({x} : Set X) + r • subspaceUnitBall Y ⊆ A := by
  constructor
  · rintro h _ ⟨a, ha, b, ⟨y, hy, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff.mp ha]
    exact h y hy
  · intro h y hy
    exact h ⟨x, Set.mem_singleton x, r • y, ⟨y, hy, rfl⟩, rfl⟩

private lemma forall_subspaceUnitBall_of_radius_le {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    {A : Set X} {x : X} (hx : x ∈ A) {Y : Submodule ℝ X}
    (h : ∀ y ∈ subspaceUnitBall Y, x + r₂ • y ∈ A) :
    ∀ y ∈ subspaceUnitBall Y, x + r₁ • y ∈ A := by
  intro y hy
  rcases eq_or_lt_of_le (hr₁.trans hr) with hr₂_zero | hr₂_pos
  · have hr₁_zero : r₁ = 0 := le_antisymm (hr.trans hr₂_zero.symm.le) hr₁
    simpa [hr₁_zero] using hx
  · have hdiv_nonneg : 0 ≤ r₁ / r₂ := div_nonneg hr₁ hr₂_pos.le
    have hdiv_le : |r₁ / r₂| ≤ 1 := by
      rw [abs_of_nonneg hdiv_nonneg]
      exact (div_le_one hr₂_pos).mpr hr
    have hmem := h ((r₁ / r₂) • y) (smul_mem_subspaceUnitBall hdiv_le hy)
    rwa [smul_smul, mul_div_cancel₀ _ hr₂_pos.ne'] at hmem

private lemma forall_subspaceUnitBall_smul {r c : ℝ} {A : Set X} {x : X} {Y : Submodule ℝ X}
    (h : ∀ y ∈ subspaceUnitBall Y, x + r • y ∈ A) :
    ∀ y ∈ subspaceUnitBall Y, c • x + (c * r) • y ∈ c • A := by
  intro y hy
  refine ⟨x + r • y, h y hy, ?_⟩
  dsimp only
  rw [smul_add, smul_smul]

private lemma forall_subspaceUnitBall_of_smul {r c : ℝ} (hc : 0 < c) {A : Set X} {x : X}
    {Y : Submodule ℝ X} (h : ∀ y ∈ subspaceUnitBall Y, c • x + (c * r) • y ∈ c • A) :
    ∀ y ∈ subspaceUnitBall Y, x + r • y ∈ A := by
  intro y hy
  rcases h y hy with ⟨z, hz, hzeq⟩
  dsimp only at hzeq
  have hsmul : c • z = c • (x + r • y) := by
    rw [hzeq, smul_add, smul_smul]
  have hzxy : z = x + r • y := (smul_right_inj hc.ne').mp hsmul
  exact hzxy ▸ hz

private lemma forall_subspaceUnitBall_neg {r : ℝ} {A : Set X} {x : X} {Y : Submodule ℝ X}
    (h : ∀ y ∈ subspaceUnitBall Y, x + r • y ∈ A) :
    ∀ y ∈ subspaceUnitBall Y, -x + r • y ∈ -A := by
  intro y hy
  rw [Set.mem_neg, neg_add, neg_neg, ← smul_neg]
  exact h (-y) (neg_mem_subspaceUnitBall hy)

private lemma forall_subspaceUnitBall_vadd {r : ℝ} (v : X) {A : Set X} {x : X} {Y : Submodule ℝ X}
    (h : ∀ y ∈ subspaceUnitBall Y, x + r • y ∈ A) :
    ∀ y ∈ subspaceUnitBall Y, (v +ᵥ x) + r • y ∈ v +ᵥ A := by
  intro y hy
  refine ⟨x + r • y, h y hy, ?_⟩
  simp [vadd_eq_add, add_assoc]

private lemma exists_submodule_finrank_eq_of_le_rank {M : Type*} [AddCommGroup M] [Module ℝ M]
    {n : ℕ} (hn : (n : Cardinal) ≤ Module.rank ℝ M) :
    ∃ Z : Submodule ℝ M, FiniteDimensional ℝ Z ∧ Module.finrank ℝ Z = n := by
  obtain ⟨f, hf⟩ := Module.le_rank_iff_exists_linearMap.mp hn
  let e : (Fin n → ℝ) ≃ₗ[ℝ] LinearMap.range f := LinearEquiv.ofInjective f hf
  refine ⟨LinearMap.range f, Module.Finite.equiv e, ?_⟩
  simpa using e.symm.finrank_eq

/-- A subset $A \subseteq X$ contains an $n$-dimensional ball of radius $r$ if there exist a center
$x \in A$ and an $n$-dimensional linear subspace $Y \subseteq X$ such that
$x + r B_Y \subseteq A$. The explicit `FiniteDimensional ℝ Y` conjunct guards `Module.finrank`
against its `0` default on infinite-dimensional subspaces when `n = 0`. -/
def ContainsDimBall (n : ℕ) (r : ℝ) (A : Set X) : Prop :=
  ∃ x ∈ A, ∃ Y : Submodule ℝ X,
    FiniteDimensional ℝ Y ∧ Module.finrank ℝ Y = n ∧
      ∀ y ∈ subspaceUnitBall Y, x + r • y ∈ A

theorem containsDimBall_def (n : ℕ) (r : ℝ) (A : Set X) :
    ContainsDimBall n r A =
      (∃ x ∈ A, ∃ Y : Submodule ℝ X,
        FiniteDimensional ℝ Y ∧ Module.finrank ℝ Y = n ∧
          ∀ y ∈ subspaceUnitBall Y, x + r • y ∈ A) := by
  rfl

/-- Pointwise set-inclusion characterization `{x} + r • B_Y ⊆ A` of `ContainsDimBall`. -/
theorem containsDimBall_iff_singleton_add_smul_subset {n : ℕ} {r : ℝ} {A : Set X} :
    ContainsDimBall n r A ↔
      ∃ x ∈ A, ∃ Y : Submodule ℝ X,
        FiniteDimensional ℝ Y ∧ Module.finrank ℝ Y = n ∧
          ({x} : Set X) + r • subspaceUnitBall Y ⊆ A := by
  simp only [containsDimBall_def, forall_subspaceUnitBall_iff_singleton_add_smul_subset]

/-- Monotonicity of `ContainsDimBall` with respect to set inclusion. -/
theorem ContainsDimBall.mono {n : ℕ} {r : ℝ} {A B : Set X} (hAB : A ⊆ B)
    (h : ContainsDimBall n r A) : ContainsDimBall n r B := by
  rcases h with ⟨x, hx, Y, hYfin, hYdim, hsub⟩
  exact ⟨x, hAB hx, Y, hYfin, hYdim, fun y hy ↦ hAB (hsub y hy)⟩

/-- Antitonicity of `ContainsDimBall` with respect to nonnegative radii `0 ≤ r₁ ≤ r₂`. -/
theorem ContainsDimBall.of_radius_le {n : ℕ} {r₁ r₂ : ℝ} {A : Set X} (hr₁ : 0 ≤ r₁)
    (hr : r₁ ≤ r₂) (h : ContainsDimBall n r₂ A) : ContainsDimBall n r₁ A := by
  rcases h with ⟨x, hx, Y, hYfin, hYdim, hsub⟩
  exact ⟨x, hx, Y, hYfin, hYdim, forall_subspaceUnitBall_of_radius_le hr₁ hr hx hsub⟩

/-- Antitonicity of `ContainsDimBall` with respect to the subspace dimension `n₁ ≤ n₂`. -/
theorem ContainsDimBall.of_dim_le {n₁ n₂ : ℕ} {r : ℝ} {A : Set X} (hn : n₁ ≤ n₂)
    (h : ContainsDimBall n₂ r A) : ContainsDimBall n₁ r A := by
  rcases h with ⟨x, hx, Y, hYfin, hYdim, hsub⟩
  have hrank : (n₁ : Cardinal) ≤ Module.rank ℝ Y := by
    have hcast : (n₁ : Cardinal) ≤ (n₂ : Cardinal) := Nat.cast_le.mpr hn
    rwa [← hYdim, Module.finrank_eq_rank] at hcast
  obtain ⟨Z, hZfin, hZdim⟩ := exists_submodule_finrank_eq_of_le_rank hrank
  let e : Z ≃ₗ[ℝ] Z.map Y.subtype := Z.equivMapOfInjective Y.subtype Y.injective_subtype
  refine ⟨x, hx, Z.map Y.subtype, Module.Finite.equiv e, ?_, ?_⟩
  · rw [← e.finrank_eq, hZdim]
  · intro y hy
    rcases mem_subspaceUnitBall_iff.mp hy with ⟨hnorm, hyZ⟩
    exact hsub y (mem_subspaceUnitBall_iff.mpr ⟨hnorm, Submodule.map_subtype_le Y Z hyZ⟩)

/-- Positive homothety covariance of `ContainsDimBall`. -/
theorem containsDimBall_smul_iff {n : ℕ} {r c : ℝ} {A : Set X} (hc : 0 < c) :
    ContainsDimBall n (c * r) (c • A) ↔ ContainsDimBall n r A := by
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, Y, hYfin, hYdim, hsub⟩
    exact ⟨x, hx, Y, hYfin, hYdim, forall_subspaceUnitBall_of_smul hc hsub⟩
  · rintro ⟨x, hx, Y, hYfin, hYdim, hsub⟩
    exact ⟨c • x, Set.smul_mem_smul_set hx, Y, hYfin, hYdim, forall_subspaceUnitBall_smul hsub⟩

@[simp]
theorem containsDimBall_neg_iff {n : ℕ} {r : ℝ} {A : Set X} :
    ContainsDimBall n r (-A) ↔ ContainsDimBall n r A := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, Y, hYfin, hYdim, hsub⟩ ↦
    ⟨-x, Set.neg_mem_neg.mpr hx, Y, hYfin, hYdim, forall_subspaceUnitBall_neg hsub⟩⟩
  rcases h with ⟨x, hx, Y, hYfin, hYdim, hsub⟩
  refine ⟨-x, by simpa using hx, Y, hYfin, hYdim, ?_⟩
  simpa using forall_subspaceUnitBall_neg hsub

@[simp]
theorem containsDimBall_vadd_iff {n : ℕ} {r : ℝ} (v : X) {A : Set X} :
    ContainsDimBall n r (v +ᵥ A) ↔ ContainsDimBall n r A := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, Y, hYfin, hYdim, hsub⟩ ↦
    ⟨v +ᵥ x, Set.vadd_mem_vadd_set hx, Y, hYfin, hYdim, forall_subspaceUnitBall_vadd v hsub⟩⟩
  rcases h with ⟨x, hx, Y, hYfin, hYdim, hsub⟩
  refine ⟨-v +ᵥ x, ?_, Y, hYfin, hYdim, ?_⟩
  · rcases hx with ⟨a, ha, rfl⟩
    simpa using ha
  · intro y hy
    have hmem := forall_subspaceUnitBall_vadd (-v) hsub y hy
    rwa [neg_vadd_vadd] at hmem

/-- Every closed unit ball in a seminormed space of rank at least $n$ contains an $n$-dimensional
ball of radius $r$ for all $0 \le r \le 1$. -/
theorem containsDimBall_closedBall_one {n : ℕ} {r : ℝ} (hn : (n : Cardinal) ≤ Module.rank ℝ X)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) : ContainsDimBall n r (Metric.closedBall (0 : X) 1) := by
  obtain ⟨Y, hYfin, hYdim⟩ := exists_submodule_finrank_eq_of_le_rank hn
  refine ⟨0, Metric.mem_closedBall_self zero_le_one, Y, hYfin, hYdim, fun y hy ↦ ?_⟩
  rcases mem_subspaceUnitBall_iff.mp hy with ⟨hnorm, -⟩
  rw [zero_add, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hr₀]
  exact (mul_le_mul_of_nonneg_left hnorm hr₀).trans (by linarith)

/-- A subset $A \subseteq X$ contains an infinite-dimensional ball of radius $r$ if there exist a
center $x \in A$ and an infinite-dimensional subspace $Y \subseteq X$ such that
$x + r B_Y \subseteq A$. -/
def ContainsInfDimBall (r : ℝ) (A : Set X) : Prop :=
  ∃ x ∈ A, ∃ Y : Submodule ℝ X,
    ¬ FiniteDimensional ℝ Y ∧ ∀ y ∈ subspaceUnitBall Y, x + r • y ∈ A

theorem containsInfDimBall_def (r : ℝ) (A : Set X) :
    ContainsInfDimBall r A =
      (∃ x ∈ A, ∃ Y : Submodule ℝ X,
        ¬ FiniteDimensional ℝ Y ∧ ∀ y ∈ subspaceUnitBall Y, x + r • y ∈ A) := by
  rfl

/-- Pointwise set-inclusion characterization `{x} + r • B_Y ⊆ A` of `ContainsInfDimBall`. -/
theorem containsInfDimBall_iff_singleton_add_smul_subset {r : ℝ} {A : Set X} :
    ContainsInfDimBall r A ↔
      ∃ x ∈ A, ∃ Y : Submodule ℝ X,
        ¬ FiniteDimensional ℝ Y ∧ ({x} : Set X) + r • subspaceUnitBall Y ⊆ A := by
  simp only [containsInfDimBall_def, forall_subspaceUnitBall_iff_singleton_add_smul_subset]

/-- Containing an infinite-dimensional ball of radius `r` implies containing an `n`-dimensional
ball of radius `r` for every `n : ℕ`. -/
theorem ContainsInfDimBall.containsDimBall {r : ℝ} {A : Set X} (h : ContainsInfDimBall r A)
    (n : ℕ) : ContainsDimBall n r A := by
  rcases h with ⟨x, hx, Y, hYinf, hsub⟩
  have hrank : (n : Cardinal) ≤ Module.rank ℝ Y := by
    have haleph : Cardinal.aleph0 ≤ Module.rank ℝ Y := by
      rw [← not_lt]
      intro hlt
      obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt
      exact hYinf (Module.finite_of_rank_eq_nat hm)
    exact (Cardinal.natCast_lt_aleph0 (n := n)).le.trans haleph
  obtain ⟨Z, hZfin, hZdim⟩ := exists_submodule_finrank_eq_of_le_rank hrank
  let e : Z ≃ₗ[ℝ] Z.map Y.subtype := Z.equivMapOfInjective Y.subtype Y.injective_subtype
  refine ⟨x, hx, Z.map Y.subtype, Module.Finite.equiv e, ?_, ?_⟩
  · rw [← e.finrank_eq, hZdim]
  · intro y hy
    rcases mem_subspaceUnitBall_iff.mp hy with ⟨hnorm, hyZ⟩
    exact hsub y (mem_subspaceUnitBall_iff.mpr ⟨hnorm, Submodule.map_subtype_le Y Z hyZ⟩)

/-- Monotonicity of `ContainsInfDimBall` with respect to set inclusion. -/
theorem ContainsInfDimBall.mono {r : ℝ} {A B : Set X} (hAB : A ⊆ B)
    (h : ContainsInfDimBall r A) : ContainsInfDimBall r B := by
  rcases h with ⟨x, hx, Y, hYinf, hsub⟩
  exact ⟨x, hAB hx, Y, hYinf, fun y hy ↦ hAB (hsub y hy)⟩

/-- Antitonicity of `ContainsInfDimBall` with respect to nonnegative radii `0 ≤ r₁ ≤ r₂`. -/
theorem ContainsInfDimBall.of_radius_le {r₁ r₂ : ℝ} {A : Set X} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (h : ContainsInfDimBall r₂ A) : ContainsInfDimBall r₁ A := by
  rcases h with ⟨x, hx, Y, hYinf, hsub⟩
  exact ⟨x, hx, Y, hYinf, forall_subspaceUnitBall_of_radius_le hr₁ hr hx hsub⟩

/-- Positive homothety covariance of `ContainsInfDimBall`. -/
theorem containsInfDimBall_smul_iff {r c : ℝ} {A : Set X} (hc : 0 < c) :
    ContainsInfDimBall (c * r) (c • A) ↔ ContainsInfDimBall r A := by
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, Y, hYinf, hsub⟩
    exact ⟨x, hx, Y, hYinf, forall_subspaceUnitBall_of_smul hc hsub⟩
  · rintro ⟨x, hx, Y, hYinf, hsub⟩
    exact ⟨c • x, Set.smul_mem_smul_set hx, Y, hYinf, forall_subspaceUnitBall_smul hsub⟩

@[simp]
theorem containsInfDimBall_neg_iff {r : ℝ} {A : Set X} :
    ContainsInfDimBall r (-A) ↔ ContainsInfDimBall r A := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, Y, hYinf, hsub⟩ ↦
    ⟨-x, Set.neg_mem_neg.mpr hx, Y, hYinf, forall_subspaceUnitBall_neg hsub⟩⟩
  rcases h with ⟨x, hx, Y, hYinf, hsub⟩
  refine ⟨-x, by simpa using hx, Y, hYinf, ?_⟩
  simpa using forall_subspaceUnitBall_neg hsub

@[simp]
theorem containsInfDimBall_vadd_iff {r : ℝ} (v : X) {A : Set X} :
    ContainsInfDimBall r (v +ᵥ A) ↔ ContainsInfDimBall r A := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, Y, hYinf, hsub⟩ ↦
    ⟨v +ᵥ x, Set.vadd_mem_vadd_set hx, Y, hYinf, forall_subspaceUnitBall_vadd v hsub⟩⟩
  rcases h with ⟨x, hx, Y, hYinf, hsub⟩
  refine ⟨-v +ᵥ x, ?_, Y, hYinf, ?_⟩
  · rcases hx with ⟨a, ha, rfl⟩
    simpa using ha
  · intro y hy
    have hmem := forall_subspaceUnitBall_vadd (-v) hsub y hy
    rwa [neg_vadd_vadd] at hmem

/-- A subset $A \subseteq X$ contains a finite-codimensional ball of radius $r$ if there exist a
center $x \in A$ and a linear subspace $Y \subseteq X$ with finite-dimensional quotient $X / Y$
such that $x + r B_Y \subseteq A$. -/
def ContainsFinCodimBall (r : ℝ) (A : Set X) : Prop :=
  ∃ x ∈ A, ∃ Y : Submodule ℝ X,
    FiniteDimensional ℝ (X ⧸ Y) ∧ ∀ y ∈ subspaceUnitBall Y, x + r • y ∈ A

theorem containsFinCodimBall_def (r : ℝ) (A : Set X) :
    ContainsFinCodimBall r A =
      (∃ x ∈ A, ∃ Y : Submodule ℝ X,
        FiniteDimensional ℝ (X ⧸ Y) ∧ ∀ y ∈ subspaceUnitBall Y, x + r • y ∈ A) := by
  rfl

/-- Pointwise set-inclusion characterization `{x} + r • B_Y ⊆ A` of `ContainsFinCodimBall`. -/
theorem containsFinCodimBall_iff_singleton_add_smul_subset {r : ℝ} {A : Set X} :
    ContainsFinCodimBall r A ↔
      ∃ x ∈ A, ∃ Y : Submodule ℝ X,
        FiniteDimensional ℝ (X ⧸ Y) ∧ ({x} : Set X) + r • subspaceUnitBall Y ⊆ A := by
  simp only [containsFinCodimBall_def, forall_subspaceUnitBall_iff_singleton_add_smul_subset]

/-- In an infinite-dimensional space `X`, every finite-codimensional ball is infinite-dimensional.
-/
theorem ContainsFinCodimBall.containsInfDimBall {r : ℝ} {A : Set X}
    (hX : ¬ FiniteDimensional ℝ X) (h : ContainsFinCodimBall r A) :
    ContainsInfDimBall r A := by
  rcases h with ⟨x, hx, Y, hquot, hsub⟩
  refine ⟨x, hx, Y, fun hY ↦ ?_, hsub⟩
  exact hX (Module.Finite.of_submodule_quotient Y)

/-- Monotonicity of `ContainsFinCodimBall` with respect to set inclusion. -/
theorem ContainsFinCodimBall.mono {r : ℝ} {A B : Set X} (hAB : A ⊆ B)
    (h : ContainsFinCodimBall r A) : ContainsFinCodimBall r B := by
  rcases h with ⟨x, hx, Y, hquot, hsub⟩
  exact ⟨x, hAB hx, Y, hquot, fun y hy ↦ hAB (hsub y hy)⟩

/-- Antitonicity of `ContainsFinCodimBall` with respect to nonnegative radii `0 ≤ r₁ ≤ r₂`. -/
theorem ContainsFinCodimBall.of_radius_le {r₁ r₂ : ℝ} {A : Set X} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (h : ContainsFinCodimBall r₂ A) : ContainsFinCodimBall r₁ A := by
  rcases h with ⟨x, hx, Y, hquot, hsub⟩
  exact ⟨x, hx, Y, hquot, forall_subspaceUnitBall_of_radius_le hr₁ hr hx hsub⟩

/-- Positive homothety covariance of `ContainsFinCodimBall`. -/
theorem containsFinCodimBall_smul_iff {r c : ℝ} {A : Set X} (hc : 0 < c) :
    ContainsFinCodimBall (c * r) (c • A) ↔ ContainsFinCodimBall r A := by
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, Y, hquot, hsub⟩
    exact ⟨x, hx, Y, hquot, forall_subspaceUnitBall_of_smul hc hsub⟩
  · rintro ⟨x, hx, Y, hquot, hsub⟩
    exact ⟨c • x, Set.smul_mem_smul_set hx, Y, hquot, forall_subspaceUnitBall_smul hsub⟩

@[simp]
theorem containsFinCodimBall_neg_iff {r : ℝ} {A : Set X} :
    ContainsFinCodimBall r (-A) ↔ ContainsFinCodimBall r A := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, Y, hquot, hsub⟩ ↦
    ⟨-x, Set.neg_mem_neg.mpr hx, Y, hquot, forall_subspaceUnitBall_neg hsub⟩⟩
  rcases h with ⟨x, hx, Y, hquot, hsub⟩
  refine ⟨-x, by simpa using hx, Y, hquot, ?_⟩
  simpa using forall_subspaceUnitBall_neg hsub

@[simp]
theorem containsFinCodimBall_vadd_iff {r : ℝ} (v : X) {A : Set X} :
    ContainsFinCodimBall r (v +ᵥ A) ↔ ContainsFinCodimBall r A := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, Y, hquot, hsub⟩ ↦
    ⟨v +ᵥ x, Set.vadd_mem_vadd_set hx, Y, hquot, forall_subspaceUnitBall_vadd v hsub⟩⟩
  rcases h with ⟨x, hx, Y, hquot, hsub⟩
  refine ⟨-v +ᵥ x, ?_, Y, hquot, ?_⟩
  · rcases hx with ⟨a, ha, rfl⟩
    simpa using ha
  · intro y hy
    have hmem := forall_subspaceUnitBall_vadd (-v) hsub y hy
    rwa [neg_vadd_vadd] at hmem

private lemma subspaceUnitBall_topologicalClosure_subset_closure (Y : Submodule ℝ X) :
    subspaceUnitBall Y.topologicalClosure ⊆ closure (subspaceUnitBall Y) := by
  intro y hy
  rcases mem_subspaceUnitBall_iff.mp hy with ⟨hy_norm, hy_cl⟩
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hy_cl
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨w, hwY, hdist⟩ := hy_cl (ε / 2) (half_pos hε)
  rcases le_or_gt ‖w‖ 1 with hw_le | hw_gt
  · exact ⟨w, mem_subspaceUnitBall_iff.mpr ⟨hw_le, hwY⟩, hdist.trans (half_lt_self hε)⟩
  · have hw_pos : 0 < ‖w‖ := zero_lt_one.trans hw_gt
    refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
    · refine mem_subspaceUnitBall_iff.mpr ⟨?_, Y.smul_mem ‖w‖⁻¹ hwY⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
    · have hsub_norm : ‖w - ‖w‖⁻¹ • w‖ = ‖w‖ - 1 := by
        have h1 : w - ‖w‖⁻¹ • w = (1 - ‖w‖⁻¹) • w := by rw [sub_smul, one_smul]
        have hnonneg : 0 ≤ 1 - ‖w‖⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hw_gt.le)
        rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg, sub_mul, one_mul,
          inv_mul_cancel₀ hw_pos.ne']
      have hw_bound : ‖w‖ - 1 ≤ dist y w := by
        have htri : ‖w‖ ≤ ‖y‖ + ‖w - y‖ := norm_le_insert' w y
        rw [dist_eq_norm, norm_sub_rev]
        linarith
      calc
        dist y (‖w‖⁻¹ • w) ≤ dist y w + dist w (‖w‖⁻¹ • w) := dist_triangle _ _ _
        _ = dist y w + (‖w‖ - 1) := by rw [dist_eq_norm w, hsub_norm]
        _ ≤ dist y w + dist y w := by linarith
        _ < ε / 2 + ε / 2 := add_lt_add hdist hdist
        _ = ε := add_halves ε

/-- When $A \subseteq X$ is closed, $A$ contains a finite-codimensional ball of radius $r$ if and
only if the witnessing finite-codimensional subspace $Y$ can be chosen to be topologically closed
in $X$ (by replacing $Y$ with its topological closure). -/
theorem isClosed_containsFinCodimBall_iff_exists_isClosed {r : ℝ} {A : Set X}
    (hA : IsClosed A) :
    ContainsFinCodimBall r A ↔
      ∃ x ∈ A, ∃ Y : Submodule ℝ X,
        IsClosed (Y : Set X) ∧ FiniteDimensional ℝ (X ⧸ Y) ∧
          ∀ y ∈ subspaceUnitBall Y, x + r • y ∈ A := by
  refine ⟨fun ⟨x, hx, Y, hquot, hsub⟩ ↦ ?_,
    fun ⟨x, hx, Y, _, hquot, hsub⟩ ↦ ⟨x, hx, Y, hquot, hsub⟩⟩
  have hquot' : FiniteDimensional ℝ (X ⧸ Y.topologicalClosure) :=
    Submodule.CoFG.of_le (Submodule.le_topologicalClosure Y) hquot
  refine ⟨x, hx, Y.topologicalClosure, Submodule.isClosed_topologicalClosure Y, hquot', ?_⟩
  have hclosed_pre : IsClosed {y : X | x + r • y ∈ A} :=
    hA.preimage (continuous_const.add (continuous_const_smul r))
  have hcl_sub : closure (subspaceUnitBall Y) ⊆ {y : X | x + r • y ∈ A} :=
    hclosed_pre.closure_subset_iff.mpr hsub
  intro y hy
  exact hcl_sub (subspaceUnitBall_topologicalClosure_subset_closure Y hy)

/-! ### Perturbation of bounded convex neighborhoods of the origin -/

/-- For every bounded convex subset $A \subseteq X$ containing $0$ in its interior and every
$\varepsilon > 0$, there exists $\delta > 0$ such that
$A + \delta B_X \subseteq (1 + \varepsilon) A$ and $(1 + \delta) A \subseteq A + \varepsilon B_X$.
-/
theorem exists_add_ball_subset_smul_and_smul_subset_add_ball {A : Set X}
    (hA_conv : Convex ℝ A) (hA_bdd : Bornology.IsBounded A) (hA_int : (0 : X) ∈ interior A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      A + δ • Metric.closedBall (0 : X) 1 ⊆ (1 + ε) • A ∧
      (1 + δ) • A ⊆ A + ε • Metric.closedBall (0 : X) 1 := by
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hA_int)
  obtain ⟨R, hR_pos, hA_sub_R⟩ := hA_bdd.subset_closedBall_lt 0 (0 : X)
  let r₀ : ℝ := r / 2
  have hr₀_pos : 0 < r₀ := half_pos hr_pos
  have hcball_sub : Metric.closedBall (0 : X) r₀ ⊆ A :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hball_sub
  let δ : ℝ := min (ε * r₀) (ε / R)
  have hδ_pos : 0 < δ := lt_min (mul_pos hε hr₀_pos) (div_pos hε hR_pos)
  refine ⟨δ, hδ_pos, ?_, ?_⟩
  · rintro _ ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
    have hb_norm : ‖b‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
    have hδ_le₁ : δ ≤ ε * r₀ := min_le_left _ _
    have hdiv_le : δ / ε ≤ r₀ := (div_le_iff₀' hε).mpr hδ_le₁
    have hb_in_A : (δ / ε) • b ∈ A := by
      apply hcball_sub
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hδ_pos hε)]
      calc
        δ / ε * ‖b‖ ≤ δ / ε * 1 := mul_le_mul_of_nonneg_left hb_norm (div_nonneg hδ_pos.le hε.le)
        _ = δ / ε := mul_one _
        _ ≤ r₀ := hdiv_le
    have h1ε_pos : 0 < 1 + ε := by linarith
    have hw_mem : (1 / (1 + ε)) • a + (ε / (1 + ε)) • ((δ / ε) • b) ∈ A := by
      refine hA_conv ha hb_in_A (by positivity) (by positivity) ?_
      rw [← add_div, div_self h1ε_pos.ne']
    refine ⟨(1 / (1 + ε)) • a + (ε / (1 + ε)) • ((δ / ε) • b), hw_mem, ?_⟩
    dsimp only
    rw [smul_add, smul_smul, smul_smul, smul_smul, mul_one_div_cancel h1ε_pos.ne', one_smul,
      mul_div_cancel₀ _ h1ε_pos.ne', mul_div_cancel₀ _ hε.ne']
  · rintro _ ⟨a, ha, rfl⟩
    have ha_norm : ‖a‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hA_sub_R ha
    have hδ_le₂ : δ ≤ ε / R := min_le_right _ _
    have hδR : δ * R ≤ ε := (le_div_iff₀ hR_pos).mp hδ_le₂
    have ha_ball : (δ / ε) • a ∈ Metric.closedBall (0 : X) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hδ_pos hε)]
      calc
        δ / ε * ‖a‖ ≤ δ / ε * R := mul_le_mul_of_nonneg_left ha_norm (div_nonneg hδ_pos.le hε.le)
        _ = δ * R / ε := div_mul_eq_mul_div δ ε R
        _ ≤ ε / ε := div_le_div_of_nonneg_right hδR hε.le
        _ = 1 := div_self hε.ne'
    refine ⟨a, ha, δ • a, ⟨(δ / ε) • a, ha_ball, ?_⟩, ?_⟩
    · dsimp only
      rw [smul_smul, mul_div_cancel₀ _ hε.ne']
    · dsimp only
      rw [add_smul, one_smul]

end Seminormed

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In a normed space, if the closed unit ball contains a positive-dimensional ball of nonnegative
radius `r`, then `r ≤ 1`. -/
theorem le_one_of_containsDimBall_closedBall_one {n : ℕ} {r : ℝ} (hn : 1 ≤ n) (hr : 0 ≤ r)
    (h : ContainsDimBall n r (Metric.closedBall (0 : X) 1)) : r ≤ 1 := by
  rcases h with ⟨x, _, Y, hYfin, hYdim, hsub⟩
  have h1 : 1 ≤ Module.finrank ℝ Y := hYdim ▸ hn
  have hY_ne : Y ≠ ⊥ := (Submodule.one_le_finrank_iff (S := Y)).mp h1
  obtain ⟨v, hvY, hv⟩ := (Submodule.ne_bot_iff Y).mp hY_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : X := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  have hu_mem : u ∈ subspaceUnitBall Y :=
    mem_subspaceUnitBall_iff.mpr ⟨hu_norm.le, Y.smul_mem _ hvY⟩
  have hplus : ‖x + r • u‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub u hu_mem
  have hminus : ‖x + r • (-u)‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub (-u) (neg_mem_subspaceUnitBall hu_mem)
  have hdiff : (x + r • u) - (x + r • (-u)) = (2 * r) • u := by
    calc
      (x + r • u) - (x + r • (-u)) = r • u + r • u := by rw [smul_neg]; abel
      _ = (2 * r) • u := by rw [← add_smul, ← two_mul]
  have h2r : 2 * r = ‖(2 * r) • u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hu_norm, mul_one]
  have hbound : 2 * r ≤ 2 := by
    calc
      2 * r = ‖(x + r • u) - (x + r • (-u))‖ := by rw [hdiff, ← h2r]
      _ ≤ ‖x + r • u‖ + ‖x + r • (-u)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add hplus hminus
      _ = 2 := one_add_one_eq_two
  linarith

end Normed

/-! ### Finite closed coverings and nonempty-interior pieces -/

section TopologicalCover

private lemma interior_biUnion_eq_empty_of_isClosed {ι X : Type*} [TopologicalSpace X]
    (J : Finset ι) (B : ι → Set X) (hB : ∀ j ∈ J, IsClosed (B j))
    (hempty : ∀ j ∈ J, interior (B j) = ∅) :
    interior (⋃ j ∈ J, B j) = ∅ := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [Finset.forall_mem_insert] at hB hempty
    rw [Finset.set_biUnion_insert]
    have hsub_ih : interior (⋃ j ∈ J, B j) = ∅ := ih hB.2 hempty.2
    let V : Set X := interior (B a ∪ ⋃ j ∈ J, B j)
    have hV_diff_open : IsOpen (V \ B a) := isOpen_interior.sdiff hB.1
    have hV_diff_sub : V \ B a ⊆ ⋃ j ∈ J, B j := by
      intro x hx
      rcases interior_subset hx.1 with hxa | hxj
      · exact (hx.2 hxa).elim
      · exact hxj
    have hV_diff_empty : V \ B a = ∅ :=
      Set.eq_empty_of_subset (interior_maximal hV_diff_sub hV_diff_open) hsub_ih
    have hV_sub_a : V ⊆ B a := Set.sdiff_eq_empty.mp hV_diff_empty
    exact Set.eq_empty_of_subset (interior_maximal hV_sub_a isOpen_interior) hempty.1

/-- If a subset $A$ of a topological space satisfies $A \subseteq \overline{A^{\circ}}$ and is
covered by a finite family $(B_j)_{j \in I}$ of closed sets, then $A$ is already covered by those
members $B_j$ whose interior is nonempty. -/
theorem subset_biUnion_interior_nonempty_of_subset_closure_interior {ι X : Type*}
    [TopologicalSpace X] {I : Finset ι} {A : Set X} {B : ι → Set X}
    (hreg : A ⊆ closure (interior A)) (hB : ∀ j ∈ I, IsClosed (B j))
    (hcov : A ⊆ ⋃ j ∈ I, B j) :
    A ⊆ ⋃ (j ∈ I) (_ : (interior (B j)).Nonempty), B j := by
  classical
  let Jpos : Finset ι := I.filter fun j ↦ (interior (B j)).Nonempty
  let Jemp : Finset ι := I.filter fun j ↦ ¬ (interior (B j)).Nonempty
  have hU_eq : (⋃ j ∈ Jpos, B j) = ⋃ (j ∈ I) (_ : (interior (B j)).Nonempty), B j := by
    ext x
    simp only [Jpos, Set.mem_iUnion, Finset.mem_filter, exists_prop]
    tauto
  rw [← hU_eq]
  have hU_closed : IsClosed (⋃ j ∈ Jpos, B j) :=
    isClosed_biUnion_finset fun j hj ↦ hB j (Finset.mem_filter.mp hj).1
  have hN_int : interior (⋃ j ∈ Jemp, B j) = ∅ := by
    refine interior_biUnion_eq_empty_of_isClosed Jemp B
      (fun j hj ↦ hB j (Finset.mem_filter.mp hj).1) (fun j hj ↦ ?_)
    exact Set.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hj).2
  have hint_diff_open : IsOpen (interior A \ ⋃ j ∈ Jpos, B j) :=
    isOpen_interior.sdiff hU_closed
  have hint_diff_sub : interior A \ (⋃ j ∈ Jpos, B j) ⊆ ⋃ j ∈ Jemp, B j := by
    intro x hx
    have hx_cov := hcov (interior_subset hx.1)
    rw [Set.mem_iUnion₂] at hx_cov ⊢
    rcases hx_cov with ⟨j, hjI, hxj⟩
    by_cases hj_ne : (interior (B j)).Nonempty
    · exfalso
      exact hx.2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hjI, hj_ne⟩) hxj)
    · exact ⟨j, Finset.mem_filter.mpr ⟨hjI, hj_ne⟩, hxj⟩
  have hint_diff_empty : interior A \ (⋃ j ∈ Jpos, B j) = ∅ :=
    Set.eq_empty_of_subset (interior_maximal hint_diff_sub hint_diff_open) hN_int
  have hint_sub : interior A ⊆ ⋃ j ∈ Jpos, B j := Set.sdiff_eq_empty.mp hint_diff_empty
  exact hreg.trans (hU_closed.closure_subset_iff.mpr hint_sub)

end TopologicalCover

section ConvexCover

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- If a convex subset $A \subseteq X$ with nonempty interior is covered by a finite family
$(B_j)_{j \in I}$ of closed sets, then $A$ is covered by those $B_j$ with nonempty interior. -/
theorem convex_subset_biUnion_interior_nonempty {ι : Type*} {I : Finset ι} {A : Set X}
    {B : ι → Set X} (hA_conv : Convex ℝ A) (hA_int : (interior A).Nonempty)
    (hB : ∀ j ∈ I, IsClosed (B j)) (hcov : A ⊆ ⋃ j ∈ I, B j) :
    A ⊆ ⋃ (j ∈ I) (_ : (interior (B j)).Nonempty), B j := by
  refine subset_biUnion_interior_nonempty_of_subset_closure_interior ?_ hB hcov
  rw [hA_conv.closure_interior_eq_closure_of_nonempty_interior hA_int]
  exact subset_closure

/-- `Fin k`-indexed specialization of `convex_subset_biUnion_interior_nonempty`. -/
theorem convex_subset_iUnion_interior_nonempty_fin {k : ℕ} {A : Set X} {B : Fin k → Set X}
    (hA_conv : Convex ℝ A) (hA_int : (interior A).Nonempty) (hB : ∀ j : Fin k, IsClosed (B j))
    (hcov : A ⊆ ⋃ j : Fin k, B j) :
    A ⊆ ⋃ (j : Fin k) (_ : (interior (B j)).Nonempty), B j := by
  have h := convex_subset_biUnion_interior_nonempty (I := Finset.univ) hA_conv hA_int
    (fun j _ ↦ hB j) (by simpa using hcov)
  simpa using h

end ConvexCover

/-! ### Counterexample to the unregularized closed-set statement in $\ell_2$ -/

/-- Closed subset $B_{\ell_2} \cup \{2 e_0\}$ of $\ell_2(\mathbb{N})$ having nonempty interior but
an isolated point outside $\overline{A^{\circ}}$, showing that regularity
$A \subseteq \overline{A^{\circ}}$ (or convexity of $A$) cannot be omitted when discarding
empty-interior pieces of a finite closed convex cover. -/
noncomputable def erratumTech2Set : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Metric.closedBall 0 1 ∪ {2 • lp.single 2 0 (1 : ℝ)}

theorem erratumTech2Set_def :
    erratumTech2Set = Metric.closedBall 0 1 ∪ {2 • lp.single 2 0 (1 : ℝ)} := by
  rfl

/-- Two-element closed convex cover of `erratumTech2Set` in $\ell_2(\mathbb{N})$ consisting of the
closed unit ball and the singleton $\{2 e_0\}$. -/
noncomputable def erratumTech2Cover : Fin 2 → Set (lp (fun _ : ℕ ↦ ℝ) 2)
  | 0 => Metric.closedBall 0 1
  | 1 => {2 • lp.single 2 0 (1 : ℝ)}

@[simp, grind =]
theorem erratumTech2Cover_zero :
    erratumTech2Cover 0 = Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
  rfl

@[simp, grind =]
theorem erratumTech2Cover_one :
    erratumTech2Cover 1 = ({2 • lp.single 2 0 (1 : ℝ)} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  rfl

private lemma not_finiteDimensional_lp_two_nat :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single 2 n (1 : ℝ)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hval := congr_arg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (f : ∀ _ : ℕ, ℝ) i) hg
    simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_zero, Pi.zero_apply, Finset.sum_apply,
      Pi.smul_apply, lp.single_apply, smul_eq_mul] at hval
    simpa [Pi.single_apply, hi] using hval
  intro hfin
  have hlt := hli.lt_aleph0_of_finiteDimensional
  simp at hlt

/-- In the infinite-dimensional Hilbert space $\ell_2(\mathbb{N})$, `erratumTech2Set` is closed with
nonempty interior and is covered by the two closed convex sets `erratumTech2Cover 0` and
`erratumTech2Cover 1`, yet it is not covered by the subfamily of pieces with nonempty interior. -/
theorem erratumTech2_counterexample :
    (¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      IsClosed erratumTech2Set ∧
      (interior erratumTech2Set).Nonempty ∧
      (∀ j : Fin 2, Convex ℝ (erratumTech2Cover j) ∧ IsClosed (erratumTech2Cover j)) ∧
      (erratumTech2Set ⊆ ⋃ j : Fin 2, erratumTech2Cover j) ∧
      ¬ (erratumTech2Set ⊆
          ⋃ (j : Fin 2) (_ : (interior (erratumTech2Cover j)).Nonempty), erratumTech2Cover j) := by
  refine ⟨not_finiteDimensional_lp_two_nat, ?_, ?_, ?_, ?_, ?_⟩
  · exact Metric.isClosed_closedBall.union isClosed_singleton
  · refine ⟨0, interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)⟩
    exact Metric.ball_subset_closedBall.trans Set.subset_union_left
  · intro j
    fin_cases j
    · exact ⟨convex_closedBall 0 1, Metric.isClosed_closedBall⟩
    · exact ⟨convex_singleton _, isClosed_singleton⟩
  · intro x hx
    rcases hx with hx0 | hx1
    · exact Set.mem_iUnion.mpr ⟨0, hx0⟩
    · exact Set.mem_iUnion.mpr ⟨1, hx1⟩
  · intro hsub
    let p₀ : lp (fun _ : ℕ ↦ ℝ) 2 := 2 • lp.single 2 0 (1 : ℝ)
    have hp₀ : p₀ ∈ erratumTech2Set := Set.mem_union_right _ (Set.mem_singleton p₀)
    have hmem := hsub hp₀
    rw [Set.mem_iUnion] at hmem
    have he₀_norm : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1 := by
      simp [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 2) two_pos 0 (1 : ℝ)]
    rcases Fin.exists_fin_two.mp hmem with hj0 | hj1
    · rw [Set.mem_iUnion] at hj0
      rcases hj0 with ⟨_, hpj⟩
      rw [erratumTech2Cover_zero, Metric.mem_closedBall, dist_zero_right] at hpj
      have hp₀_norm : ‖p₀‖ = 2 := by
        let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
        have hp₀_eq : p₀ = (2 : ℝ) • e₀ := by
          change 2 • e₀ = (2 : ℝ) • e₀
          rw [two_smul, ← two_smul ℝ]
        rw [hp₀_eq, norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two, he₀_norm, mul_one]
      linarith
    · rw [Set.mem_iUnion] at hj1
      rcases hj1 with ⟨hint, _⟩
      rw [erratumTech2Cover_one] at hint
      rcases hint with ⟨q, hq⟩
      have hqp : q = p₀ := Set.mem_singleton_iff.mp (interior_subset hq)
      rw [hqp, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq
      obtain ⟨r, hr_pos, hball⟩ := hq
      let v : lp (fun _ : ℕ ↦ ℝ) 2 := (r / 2) • lp.single 2 0 (1 : ℝ)
      have hv_norm : ‖v‖ = r / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos), he₀_norm, mul_one]
      have hmem_ball : p₀ + v ∈ Metric.ball p₀ r := by
        rw [Metric.mem_ball, dist_self_add_left, hv_norm]
        exact half_lt_self hr_pos
      have heq : p₀ + v = p₀ := Set.mem_singleton_iff.mp (hball hmem_ball)
      have hv_zero : v = 0 := add_left_cancel (heq.trans (add_zero p₀).symm)
      rw [hv_zero, norm_zero] at hv_norm
      linarith

end Papers.arxiv_2406_17373
end
