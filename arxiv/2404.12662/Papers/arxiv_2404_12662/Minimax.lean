module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinji Tanimoto, "Best Simultaneous
   Approximation of Functions and a Generalized Minimax Theorem", arXiv:2404.12662 (v1),
   https://arxiv.org/abs/2404.12662v1. Original paper copyright (c) 2024 Shinji Tanimoto, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sion

/-!
# Generalized Minimax Theorem and Simplex Weights

This module formalizes under standard Lean axioms the generalized minimax characterization and
simplex-weight infrastructure from Section 1 of Shinji Tanimoto, *Best Simultaneous Approximation
of Functions and a Generalized Minimax Theorem* (`arXiv:2404.12662v1`), together with geometric
lemmas on closed balls and convex minimization in finite-dimensional subspaces used in Sections 2
and 4.

Given a compact convex subset `U` of affine dimension at most `n` (in particular, of dimension `n`)
in a Hausdorff real topological vector space `E`, a nonempty compact space `V`, and a payoff
`J : E → V → ℝ` that is jointly continuous on `U × V` and convex in its first variable on `U`, an
element `uStar ∈ U` minimizes `u ↦ ⨆ v : V, J u v` over `U` if and only if there exist simplex
weights `lam : Fin (n + 1) → ℝ` and points `vStar : Fin (n + 1) → V` satisfying the saddle-point
inequalities against all `u ∈ U`, `v : Fin (n + 1) → V`, and simplex weights
`mu : Fin (n + 1) → ℝ`. Discarding zero weights yields an equivalent characterization with `k`
strictly positive weights where `1 ≤ k ≤ n + 1`.

Nonemptiness of `V` (`[Nonempty V]`) is made explicit as the standard domain condition ensuring
that `max_{v ∈ V} J(u, v)` is well-defined and that `(n + 1)`-tuples in `V` exist. The proofs
combine Helly's theorem for compact convex families in the finite-dimensional direction subspace
`vectorSpan ℝ U`, Sion's minimax theorem on `U` against the finite-dimensional simplex, and
Cantor's intersection theorem in compact product spaces (requiring no metrizability or local
convexity assumptions).

## Main declarations

* `Papers.arxiv_2404_12662.IsSimplexWeight`: nonnegative weights on `Fin m` summing to `1`.
* `Papers.arxiv_2404_12662.IsPosSimplexWeight`: strictly positive weights on `Fin k` summing to
  `1`, with equality-forcing lemma `eq_of_isPosSimplexWeight_of_le_of_sum_eq`.
* `Papers.arxiv_2404_12662.generalized_minimax_iff` and
  `Papers.arxiv_2404_12662.generalized_minimax_eq_dim_iff`: generalized minimax theorem with
  `(n + 1)`-point simplex weights for `finrank ≤ n` and exact `finrank = n`.
* `Papers.arxiv_2404_12662.generalized_minimax_subtype_eq_dim_iff`: subtype formulation for a
  jointly continuous map `J : U × V → ℝ` convex in its first coordinate.
* `Papers.arxiv_2404_12662.generalized_minimax_pos_weights_iff` and
  `Papers.arxiv_2404_12662.generalized_minimax_pos_weights_eq_dim_iff`: reduced positive-weight
  characterization with `1 ≤ k ≤ n + 1`.
* `Papers.arxiv_2404_12662.vectorSpan_sub_norm_le_eq` and
  `Papers.arxiv_2404_12662.le_of_convexOn_submodule_of_norm_sub_le_one`: affine-dimension and
  local-to-global convex minimization lemmas for unit balls in finite-dimensional subspaces.
* `Papers.arxiv_2404_12662.generalized_minimax_counterexample_without_convexity`: counterexample
  showing that the forward implication of the generalized minimax theorem fails without convexity
  in the first argument.

## Source correspondence

* Section 1, Lemma 1 (`main.tex`, lines 74–84): `generalized_minimax_eq_dim_iff`,
  `generalized_minimax_subtype_eq_dim_iff`, and `generalized_minimax_iff` (with reverse direction
  `generalized_minimax_of_weights`).
* Section 1, positive-weight remark (`main.tex`, lines 87–90):
  `generalized_minimax_pos_weights_eq_dim_iff` and `generalized_minimax_pos_weights_iff`.
* Section 2 (`main.tex`, lines 127–128, 142–143, 151–154) and Section 4 (`main.tex`, lines
  308–311, 360–367): `isCompact_sub_norm_le`, `convex_sub_norm_le`,
  `finiteDimensional_vectorSpan_sub_norm_le`, `finrank_vectorSpan_sub_norm_le`,
  `finrank_vectorSpan_sub_norm_le_one`, `le_of_convexOn_submodule_of_norm_sub_le_one`, and
  `eq_of_isPosSimplexWeight_of_le_of_sum_eq`.

## Formalization Notes

* In Section 1 (`arXiv:2404.12662v1`, `main.tex`, lines 74–84), the restatement of Lemma 1 from
  S. Tanimoto, *J. Approx. Theory* 45 (1985), 1–10, Corollary 3.3 omits the hypothesis that
  `u ↦ J(u, v)` is convex on `U` for each `v ∈ V` (whereas `main.tex` explicitly verifies convexity
  in `f` before invoking Lemma 1 on lines 112 and 296–297). Without convexity in the first
  argument, the forward direction fails even on `U = [-1, 1] ⊂ ℝ` (`n = 1`) and a two-point space
  `V = Bool` for a piecewise-linear jointly continuous payoff whose slices `u ↦ J(u, v)` are
  strictly monotone (hence quasiconvex); see
  `generalized_minimax_counterexample_without_convexity`. The sufficiency direction
  (`generalized_minimax_of_weights`) holds without convexity, and the full equivalence holds once
  `∀ v, ConvexOn ℝ U (fun u ↦ J u v)` is included (`generalized_minimax_eq_dim_iff`).
-/

public section

namespace Papers.arxiv_2404_12662

/-! ### Simplex weights and convex combinations -/

/-- Nonnegative weights on `Fin m` whose entries sum to `1`. -/
@[expose]
def IsSimplexWeight {m : ℕ} (w : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

/-- Definitional unfolding of `IsSimplexWeight`. -/
theorem isSimplexWeight_def {m : ℕ} (w : Fin m → ℝ) :
    IsSimplexWeight w = ((∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) :=
  rfl

/-- Characterization of `IsSimplexWeight` by entrywise nonnegativity and unit sum. -/
@[simp, grind =]
theorem isSimplexWeight_iff {m : ℕ} {w : Fin m → ℝ} :
    IsSimplexWeight w ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 :=
  Iff.rfl

/-- Strictly positive weights on `Fin k` whose entries sum to `1`. -/
@[expose]
def IsPosSimplexWeight {k : ℕ} (w : Fin k → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ ∑ i, w i = 1

/-- Definitional unfolding of `IsPosSimplexWeight`. -/
theorem isPosSimplexWeight_def {k : ℕ} (w : Fin k → ℝ) :
    IsPosSimplexWeight w = ((∀ i, 0 < w i) ∧ ∑ i, w i = 1) :=
  rfl

/-- Characterization of `IsPosSimplexWeight` by entrywise positivity and unit sum. -/
@[simp, grind =]
theorem isPosSimplexWeight_iff {k : ℕ} {w : Fin k → ℝ} :
    IsPosSimplexWeight w ↔ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 :=
  Iff.rfl

/-- Each coordinate of a simplex weight is nonnegative. -/
theorem IsSimplexWeight.nonneg {m : ℕ} {w : Fin m → ℝ} (hw : IsSimplexWeight w) (i : Fin m) :
    0 ≤ w i :=
  hw.1 i

/-- The coordinates of a simplex weight sum to `1`. -/
theorem IsSimplexWeight.sum_eq_one {m : ℕ} {w : Fin m → ℝ} (hw : IsSimplexWeight w) :
    ∑ i, w i = 1 :=
  hw.2

/-- Each coordinate of a simplex weight is bounded above by `1`. -/
theorem IsSimplexWeight.le_one {m : ℕ} {w : Fin m → ℝ} (hw : IsSimplexWeight w) (i : Fin m) :
    w i ≤ 1 :=
  hw.2 ▸ Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)

/-- Every simplex weight has at least one strictly positive coordinate. -/
theorem IsSimplexWeight.exists_pos {m : ℕ} {w : Fin m → ℝ} (hw : IsSimplexWeight w) :
    ∃ i : Fin m, 0 < w i := by
  by_contra! hle
  have hzero : ∀ i, w i = 0 := fun i ↦ le_antisymm (hle i) (hw.1 i)
  have hsum : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ ↦ hzero i
  linarith [hw.2]

/-- Each coordinate of a positive simplex weight is strictly positive. -/
theorem IsPosSimplexWeight.pos {k : ℕ} {w : Fin k → ℝ} (hw : IsPosSimplexWeight w) (i : Fin k) :
    0 < w i :=
  hw.1 i

/-- The coordinates of a positive simplex weight sum to `1`. -/
theorem IsPosSimplexWeight.sum_eq_one {k : ℕ} {w : Fin k → ℝ} (hw : IsPosSimplexWeight w) :
    ∑ i, w i = 1 :=
  hw.2

/-- Every positive simplex weight is a simplex weight. -/
theorem IsPosSimplexWeight.isSimplexWeight {k : ℕ} {w : Fin k → ℝ} (hw : IsPosSimplexWeight w) :
    IsSimplexWeight w :=
  ⟨fun i ↦ (hw.1 i).le, hw.2⟩

/-- Any index bound `k` admitting a positive simplex weight satisfies `1 ≤ k`. -/
theorem IsPosSimplexWeight.one_le_card {k : ℕ} {w : Fin k → ℝ} (hw : IsPosSimplexWeight w) :
    1 ≤ k := by
  obtain ⟨i, -⟩ := hw.isSimplexWeight.exists_pos
  exact Nat.one_le_of_lt i.pos

/-- A coordinate basis vector `Pi.single i 1` is a simplex weight. -/
theorem isSimplexWeight_single {m : ℕ} (i : Fin m) :
    IsSimplexWeight (Pi.single i (1 : ℝ)) := by
  refine ⟨fun j ↦ ?_, by simp⟩
  obtain rfl | hne := eq_or_ne j i <;> simp [*]

/-- The standard simplex `{w : Fin m → ℝ | IsSimplexWeight w}` is convex. -/
theorem convex_setOf_isSimplexWeight (m : ℕ) :
    Convex ℝ {w : Fin m → ℝ | IsSimplexWeight w} := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)), ?_⟩
  simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hw₁.2, hw₂.2, mul_one, hab]

/-- The standard simplex `{w : Fin m → ℝ | IsSimplexWeight w}` is closed in `Fin m → ℝ`. -/
theorem isClosed_setOf_isSimplexWeight (m : ℕ) :
    IsClosed {w : Fin m → ℝ | IsSimplexWeight w} := by
  have heq : {w : Fin m → ℝ | IsSimplexWeight w} =
      (⋂ i : Fin m, {w : Fin m → ℝ | 0 ≤ w i}) ∩ {w : Fin m → ℝ | ∑ i, w i = 1} := by
    ext w
    simp [IsSimplexWeight]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
    (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)

/-- The standard simplex `{w : Fin m → ℝ | IsSimplexWeight w}` is compact in `Fin m → ℝ`. -/
theorem isCompact_setOf_isSimplexWeight (m : ℕ) :
    IsCompact {w : Fin m → ℝ | IsSimplexWeight w} := by
  have hcube : IsCompact (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hcube.of_isClosed_subset (isClosed_setOf_isSimplexWeight m) fun w hw i _ ↦ ?_
  exact ⟨hw.nonneg i, hw.le_one i⟩

/-- A convex combination of values bounded above by `M` is bounded above by `M`. -/
theorem IsSimplexWeight.sum_mul_le {m : ℕ} {w a : Fin m → ℝ} {M : ℝ}
    (hw : IsSimplexWeight w) (ha : ∀ i, a i ≤ M) :
    ∑ i, w i * a i ≤ M := by
  calc
    ∑ i, w i * a i ≤ ∑ i, w i * M :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ha i) (hw.1 i)
    _ = (∑ i, w i) * M := (Finset.sum_mul ..).symm
    _ = M := by rw [hw.2, one_mul]

/-- A convex combination of values bounded below by `c` is bounded below by `c`. -/
theorem IsSimplexWeight.le_sum_mul {m : ℕ} {w a : Fin m → ℝ} {c : ℝ}
    (hw : IsSimplexWeight w) (ha : ∀ i, c ≤ a i) :
    c ≤ ∑ i, w i * a i := by
  calc
    c = (∑ i, w i) * c := by rw [hw.2, one_mul]
    _ = ∑ i, w i * c := Finset.sum_mul ..
    _ ≤ ∑ i, w i * a i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ha i) (hw.1 i)

/-- A positive-weight convex combination of values bounded above by `M` is at most `M`. -/
theorem IsPosSimplexWeight.sum_mul_le {k : ℕ} {w a : Fin k → ℝ} {M : ℝ}
    (hw : IsPosSimplexWeight w) (ha : ∀ i, a i ≤ M) :
    ∑ i, w i * a i ≤ M :=
  hw.isSimplexWeight.sum_mul_le ha

/-- A positive-weight convex combination of values bounded below by `c` is at least `c`. -/
theorem IsPosSimplexWeight.le_sum_mul {k : ℕ} {w a : Fin k → ℝ} {c : ℝ}
    (hw : IsPosSimplexWeight w) (ha : ∀ i, c ≤ a i) :
    c ≤ ∑ i, w i * a i :=
  hw.isSimplexWeight.le_sum_mul ha

/-- If strictly positive simplex weights `w` combine values `a i ≤ M` to a sum at least `M`, then
every `a i` equals `M`. -/
theorem IsPosSimplexWeight.eq_of_le_of_le_sum_mul {k : ℕ} {w a : Fin k → ℝ} {M : ℝ}
    (hw : IsPosSimplexWeight w) (hle : ∀ i, a i ≤ M) (hsum : M ≤ ∑ i, w i * a i) (i : Fin k) :
    a i = M := by
  by_contra hne
  have hlt : a i < M := lt_of_le_of_ne (hle i) hne
  have hstrict : ∑ j, w j * a j < ∑ j, w j * M :=
    Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hle j) (hw.1 j).le)
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt (hw.1 i)⟩
  rw [← Finset.sum_mul, hw.2, one_mul] at hstrict
  linarith

/-- Equality-forcing lemma for strictly positive simplex weights: if `a i ≤ M` for all `i` and
`∑ i, w i * a i = M`, then `a i = M` for all `i`. -/
theorem eq_of_isPosSimplexWeight_of_le_of_sum_eq {k : ℕ} {w a : Fin k → ℝ} {M : ℝ}
    (hw : IsPosSimplexWeight w) (hle : ∀ i, a i ≤ M) (hsum : ∑ i, w i * a i = M) (i : Fin k) :
    a i = M :=
  hw.eq_of_le_of_le_sum_mul hle hsum.ge i

/-- Deleting zero coordinates of a simplex weight on `Fin (n + 1)` produces an order-preserving
embedding `Fin k ↪o Fin (n + 1)` with `1 ≤ k ≤ n + 1` and strictly positive simplex weights
preserving all weighted sums. -/
theorem IsSimplexWeight.exists_posSimplexWeight_reindex {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : IsSimplexWeight lam) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ n + 1) (lam' : Fin k → ℝ) (emb : Fin k ↪o Fin (n + 1)),
      IsPosSimplexWeight lam' ∧ (∀ j, lam' j = lam (emb j)) ∧
      ∀ f : Fin (n + 1) → ℝ, ∑ j : Fin k, lam' j * f (emb j) = ∑ i : Fin (n + 1), lam i * f i := by
  classical
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ 0 < lam i
  obtain ⟨i₀, hi₀⟩ := hlam.exists_pos
  have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
  have hk1 : 1 ≤ S.card := Finset.one_le_card.mpr ⟨i₀, hi₀S⟩
  have hkn : S.card ≤ n + 1 := by
    simpa using Finset.card_le_card (Finset.subset_univ S)
  let emb : Fin S.card ↪o Fin (n + 1) := S.orderEmbOfFin rfl
  let lam' : Fin S.card → ℝ := fun j ↦ lam (emb j)
  have hsum_eq : ∀ f : Fin (n + 1) → ℝ,
      ∑ j : Fin S.card, lam' j * f (emb j) = ∑ i : Fin (n + 1), lam i * f i := by
    intro f
    have h1 : ∑ j : Fin S.card, lam' j * f (emb j) = ∑ i ∈ S, lam i * f i := by
      refine Finset.sum_bij (fun j _ ↦ emb j) (fun j _ ↦ S.orderEmbOfFin_mem rfl j)
        (fun _ _ _ _ h ↦ emb.injective h) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
      refine ⟨(S.orderIsoOfFin rfl).symm ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
      change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩)).val = x
      rw [OrderIso.apply_symm_apply]
    rw [h1]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_
    have hnotpos : ¬ 0 < lam i := fun hpos ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
    have hzero : lam i = 0 := le_antisymm (not_lt.mp hnotpos) (hlam.1 i)
    simp [hzero]
  have hpos : ∀ j : Fin S.card, 0 < lam' j := fun j ↦
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl j)).2
  have hsum1 : ∑ j : Fin S.card, lam' j = 1 := by
    have h1 := hsum_eq (fun _ ↦ 1)
    simpa [hlam.2] using h1
  exact ⟨S.card, hk1, hkn, lam', emb, ⟨hpos, hsum1⟩, fun _ ↦ rfl, hsum_eq⟩

/-- Padding a positive simplex weight on `Fin k` (`1 ≤ k ≤ n + 1`) by zeros yields a simplex
weight on `Fin (n + 1)` preserving all weighted evaluations. -/
theorem IsPosSimplexWeight.exists_isSimplexWeight_extend {V : Type*} {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) {lam' : Fin k → ℝ} (hlam' : IsPosSimplexWeight lam')
    (vStar' : Fin k → V) :
    ∃ (lam : Fin (n + 1) → ℝ) (vStar : Fin (n + 1) → V),
      IsSimplexWeight lam ∧
      ∀ g : V → ℝ, ∑ i : Fin (n + 1), lam i * g (vStar i) = ∑ j : Fin k, lam' j * g (vStar' j) := by
  let lam : Fin (n + 1) → ℝ := fun i ↦ if h : i.val < k then lam' ⟨i.val, h⟩ else 0
  let vStar : Fin (n + 1) → V := fun i ↦
    if h : i.val < k then vStar' ⟨i.val, h⟩ else vStar' ⟨0, hk1⟩
  have hsum_eq : ∀ g : V → ℝ,
      ∑ i : Fin (n + 1), lam i * g (vStar i) = ∑ j : Fin k, lam' j * g (vStar' j) := by
    intro g
    let emb : Fin k ↪ Fin (n + 1) := (Fin.castLEOrderEmb hkn).toEmbedding
    have hsub : Finset.univ.map emb ⊆ (Finset.univ : Finset (Fin (n + 1))) := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [lam, vStar, emb]
    · intro i _ hi
      have hnotlt : ¬ i.val < k := by
        intro hlt
        apply hi
        rw [Finset.mem_map]
        exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [lam, hnotlt]
  have hnonneg : ∀ i : Fin (n + 1), 0 ≤ lam i := by
    intro i
    dsimp [lam]
    split_ifs with h
    · exact (hlam'.1 ⟨i.val, h⟩).le
    · exact le_rfl
  have hsum1 : ∑ i : Fin (n + 1), lam i = 1 := by
    have h1 := hsum_eq (fun _ ↦ 1)
    simpa [hlam'.2] using h1
  exact ⟨lam, vStar, ⟨hnonneg, hsum1⟩, hsum_eq⟩

/-! ### Supremum attainment on compact parameter spaces -/

/-- If `J` is jointly continuous on `U × univ` and `V` is compact, then for each `u ∈ U` the slice
`v ↦ J u v` is continuous on `V`. -/
private theorem continuous_slice_right_of_continuousOn {E V : Type*}
    [TopologicalSpace E] [TopologicalSpace V] {U : Set E} {J : E → V → ℝ}
    (hJ : ContinuousOn (Function.uncurry J) (U ×ˢ Set.univ)) {u : E} (hu : u ∈ U) :
    Continuous (J u) :=
  hJ.comp_continuous (continuous_const.prodMk continuous_id) fun v ↦ ⟨hu, Set.mem_univ v⟩

/-- If `J` is jointly continuous on `U × univ`, then for each `v : V` the slice `u ↦ J u v` is
continuous on `U`. -/
private theorem continuousOn_slice_left_of_continuousOn {E V : Type*}
    [TopologicalSpace E] [TopologicalSpace V] {U : Set E} {J : E → V → ℝ}
    (hJ : ContinuousOn (Function.uncurry J) (U ×ˢ Set.univ)) (v : V) :
    ContinuousOn (fun u ↦ J u v) U :=
  hJ.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hu ↦ ⟨hu, Set.mem_univ v⟩

/-- Under joint continuity on `U × univ` and compactness of `V`, the range of `J u` is bounded
above for every `u ∈ U`. -/
theorem bddAbove_range_of_continuousOn {E V : Type*}
    [TopologicalSpace E] [TopologicalSpace V] [CompactSpace V] {U : Set E} {J : E → V → ℝ}
    (hJ : ContinuousOn (Function.uncurry J) (U ×ˢ Set.univ)) {u : E} (hu : u ∈ U) :
    BddAbove (Set.range (J u)) :=
  (isCompact_range (continuous_slice_right_of_continuousOn hJ hu)).bddAbove

/-- Pointwise upper bound `J u v ≤ ⨆ w : V, J u w` for `u ∈ U` when `V` is compact. -/
private theorem le_ciSup_of_continuousOn {E V : Type*}
    [TopologicalSpace E] [TopologicalSpace V] [CompactSpace V] {U : Set E} {J : E → V → ℝ}
    (hJ : ContinuousOn (Function.uncurry J) (U ×ˢ Set.univ)) {u : E} (hu : u ∈ U) (v : V) :
    J u v ≤ ⨆ w : V, J u w :=
  le_ciSup (bddAbove_range_of_continuousOn hJ hu) v

/-- On a nonempty compact space `V`, the supremum `⨆ w : V, J u w` is attained at some `v₀ : V`
and is the least upper bound of `Set.range (J u)`. -/
theorem exists_eq_ciSup_of_continuousOn {E V : Type*}
    [TopologicalSpace E] [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {U : Set E} {J : E → V → ℝ}
    (hJ : ContinuousOn (Function.uncurry J) (U ×ˢ Set.univ)) {u : E} (hu : u ∈ U) :
    (∃ v₀ : V, J u v₀ = ⨆ w : V, J u w) ∧ IsLUB (Set.range (J u)) (⨆ w : V, J u w) := by
  have hcont := continuous_slice_right_of_continuousOn hJ hu
  obtain ⟨v₀, -, hv₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  have hv₀_eq : J u v₀ = ⨆ w : V, J u w :=
    le_antisymm (le_ciSup_of_continuousOn hJ hu v₀) (ciSup_le fun w ↦ hv₀ (Set.mem_univ w))
  exact ⟨⟨v₀, hv₀_eq⟩, isLUB_ciSup (bddAbove_range_of_continuousOn hJ hu)⟩

/-! ### Generalized minimax theorem -/

/-- Sufficiency direction of the generalized minimax characterization: if simplex weights `lam` and
points `vStar` satisfy the two-sided saddle inequalities at `uStar`, then `uStar` minimizes
`u ↦ ⨆ v : V, J u v` over `U` (without requiring convexity of `J` or compactness of `U`). -/
theorem generalized_minimax_of_weights {E V : Type*}
    [TopologicalSpace E] [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {U : Set E} {n : ℕ} {J : E → V → ℝ}
    (hJ_cont : ContinuousOn (Function.uncurry J) (U ×ˢ Set.univ))
    {uStar : E}
    {lam : Fin (n + 1) → ℝ} {vStar : Fin (n + 1) → V}
    (hlam : IsSimplexWeight lam)
    (hineq : ∀ u ∈ U, ∀ (v : Fin (n + 1) → V) (mu : Fin (n + 1) → ℝ),
      IsSimplexWeight mu →
        (∑ i, mu i * J uStar (v i) ≤ ∑ i, lam i * J uStar (vStar i)) ∧
        (∑ i, lam i * J uStar (vStar i) ≤ ∑ i, lam i * J u (vStar i))) :
    ∀ u ∈ U, (⨆ v : V, J uStar v) ≤ ⨆ v : V, J u v := by
  intro u hu
  refine ciSup_le fun w₀ ↦ ?_
  let mu₀ : Fin (n + 1) → ℝ := Pi.single 0 1
  have hsingle : IsSimplexWeight mu₀ := isSimplexWeight_single (0 : Fin (n + 1))
  obtain ⟨hleft, hright⟩ := hineq u hu (fun _ ↦ w₀) mu₀ hsingle
  have heval : ∑ i : Fin (n + 1), mu₀ i * J uStar w₀ = J uStar w₀ := by
    dsimp [mu₀]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have hupper : ∑ i, lam i * J u (vStar i) ≤ ⨆ v : V, J u v :=
    hlam.sum_mul_le fun i ↦ le_ciSup_of_continuousOn hJ_cont hu (vStar i)
  linarith

/-- Finite `ε`-witness step via Helly's theorem in `vectorSpan ℝ U`: if `uStar ∈ U` minimizes
`u ↦ ⨆ v : V, J u v` over a compact convex set `U` of affine dimension at most `n`, then for every
`ε > 0` there exist `n + 1` points `vEps : Fin (n + 1) → V` whose slices prevent `J u` from
dropping uniformly below `(⨆ v, J uStar v) - ε` on `U`. -/
private theorem exists_fin_tuple_gt_sub_eps {E V : Type*}
    [TopologicalSpace E] [T2Space E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E]
    [TopologicalSpace V] [Nonempty V]
    {U : Set E} {n : ℕ} [FiniteDimensional ℝ (vectorSpan ℝ U)]
    (hdim : Module.finrank ℝ (vectorSpan ℝ U) ≤ n)
    (hU_compact : IsCompact U) (hU_convex : Convex ℝ U)
    {J : E → V → ℝ}
    (hJ_cont : ContinuousOn (Function.uncurry J) (U ×ˢ Set.univ))
    (hJ_conv : ∀ v : V, ConvexOn ℝ U (fun u ↦ J u v))
    {uStar : E} (huStar : uStar ∈ U)
    (hmin : ∀ u ∈ U, (⨆ v : V, J uStar v) ≤ ⨆ v : V, J u v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ vEps : Fin (n + 1) → V,
      ∀ u ∈ U, ∃ i : Fin (n + 1), (⨆ v : V, J uStar v) - ε < J u (vEps i) := by
  classical
  let W : Submodule ℝ E := vectorSpan ℝ U
  let MStar : ℝ := ⨆ v : V, J uStar v
  let G : V → Set W := fun v ↦ {w : W | (w : E) + uStar ∈ U ∧ J ((w : E) + uStar) v ≤ MStar - ε}
  have hG_conv : ∀ v : V, Convex ℝ (G v) := by
    intro v w₁ hw₁ w₂ hw₂ a b ha hb hab
    have hcomb : ((a • w₁ + b • w₂ : W) : E) + uStar =
        a • ((w₁ : E) + uStar) + b • ((w₂ : E) + uStar) := by
      calc
        ((a • w₁ + b • w₂ : W) : E) + uStar
          = a • (w₁ : E) + b • (w₂ : E) + (a + b) • uStar := by rw [hab, one_smul]; rfl
        _ = a • ((w₁ : E) + uStar) + b • ((w₂ : E) + uStar) := by
          rw [smul_add, smul_add, add_smul]
          abel
    refine ⟨?_, ?_⟩
    · rw [hcomb]
      exact hU_convex hw₁.1 hw₂.1 ha hb hab
    · rw [hcomb]
      calc
        J (a • ((w₁ : E) + uStar) + b • ((w₂ : E) + uStar)) v
          ≤ a * J ((w₁ : E) + uStar) v + b * J ((w₂ : E) + uStar) v :=
          (hJ_conv v).2 hw₁.1 hw₂.1 ha hb hab
        _ ≤ a * (MStar - ε) + b * (MStar - ε) :=
          add_le_add (mul_le_mul_of_nonneg_left hw₁.2 ha) (mul_le_mul_of_nonneg_left hw₂.2 hb)
        _ = MStar - ε := by
          rw [← add_mul, hab, one_mul]
  have hU_cs : CompactSpace U := isCompact_iff_compactSpace.mp hU_compact
  let ψ : U → W := fun u ↦ ⟨(u : E) - uStar, vsub_mem_vectorSpan ℝ u.2 huStar⟩
  have hψ_cont : Continuous ψ := (continuous_subtype_val.sub continuous_const).subtype_mk _
  have hG_compact : ∀ v : V, IsCompact (G v) := by
    intro v
    have hv_cont : Continuous (fun u : U ↦ J (u : E) v) :=
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_slice_left_of_continuousOn hJ_cont v)
    let Sv : Set U := {u : U | J (u : E) v ≤ MStar - ε}
    have hSv_compact : IsCompact Sv := (isClosed_le hv_cont continuous_const).isCompact
    have hG_eq : G v = ψ '' Sv := by
      ext w
      constructor
      · rintro ⟨hwU, hwJ⟩
        refine ⟨⟨(w : E) + uStar, hwU⟩, hwJ, ?_⟩
        ext
        exact add_sub_cancel_right (w : E) uStar
      · rintro ⟨⟨u, hu⟩, huJ, rfl⟩
        have huJ' : J u v ≤ MStar - ε := huJ
        exact ⟨by simpa [ψ] using hu, by simpa [ψ] using huJ'⟩
    rw [hG_eq]
    exact hSv_compact.image hψ_cont
  have hG_empty : ¬ (⋂ v : V, G v).Nonempty := by
    rintro ⟨w, hw⟩
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hw₀ : (w : E) + uStar ∈ U := (Set.mem_iInter.mp hw v₀).1
    have hle : ⨆ v : V, J ((w : E) + uStar) v ≤ MStar - ε :=
      ciSup_le fun v ↦ (Set.mem_iInter.mp hw v).2
    have hge : MStar ≤ ⨆ v : V, J ((w : E) + uStar) v := hmin ((w : E) + uStar) hw₀
    linarith
  have hnot_helly : ∃ I : Finset V, I.card ≤ Module.finrank ℝ W + 1 ∧
      ¬ (⋂ v ∈ I, G v).Nonempty := by
    by_contra! h
    exact hG_empty (Convex.helly_theorem_compact' hG_conv hG_compact h)
  obtain ⟨I, hI_card, hI_empty⟩ := hnot_helly
  have hI_nonempty : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hI_empty ⟨0, by simp⟩
  have hk_pos : 0 < I.card := Finset.card_pos.mpr hI_nonempty
  have hkn : I.card ≤ n + 1 := hI_card.trans (Nat.add_le_add_right hdim 1)
  let fI : Fin I.card → V := fun j ↦ (I.equivFin.symm j : V)
  let vEps : Fin (n + 1) → V := fun i ↦
    if h : i.val < I.card then fI ⟨i.val, h⟩ else fI ⟨0, hk_pos⟩
  refine ⟨vEps, fun u hu ↦ ?_⟩
  let w : W := ⟨u - uStar, vsub_mem_vectorSpan ℝ hu huStar⟩
  have hw_not_mem : w ∉ ⋂ v ∈ I, G v := fun hw ↦ hI_empty ⟨w, hw⟩
  rw [Set.mem_iInter₂] at hw_not_mem
  push Not at hw_not_mem
  obtain ⟨v, hvI, hwG⟩ := hw_not_mem
  have hw_add : (w : E) + uStar = u := sub_add_cancel u uStar
  have hgt : MStar - ε < J u v := by
    by_contra! hle
    exact hwG ⟨by simpa [hw_add] using hu, by simpa [hw_add] using hle⟩
  let j : Fin I.card := I.equivFin ⟨v, hvI⟩
  let i : Fin (n + 1) := ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩
  have hvEps_eq : vEps i = v := by
    have hj : i.val < I.card := j.isLt
    have hsymm : I.equivFin.symm j = ⟨v, hvI⟩ := I.equivFin.symm_apply_apply ⟨v, hvI⟩
    simp [vEps, i, hj, fI, hsymm]
  exact ⟨i, hvEps_eq.symm ▸ hgt⟩

/-- Approximate saddle-point step via Sion's minimax theorem: for any `ε > 0`, combining the finite
Helly tuple with Sion's minimax theorem on `U` and the `(n + 1)`-simplex yields simplex weights
`lamEps` and points `vEps` achieving `(⨆ v, J uStar v) - ε ≤ ∑ i, lamEps i * J u (vEps i)` for all
`u ∈ U`. -/
private theorem exists_approx_simplex_weights {E V : Type*}
    [TopologicalSpace E] [T2Space E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace V] [Nonempty V]
    {U : Set E} {n : ℕ} [FiniteDimensional ℝ (vectorSpan ℝ U)]
    (hdim : Module.finrank ℝ (vectorSpan ℝ U) ≤ n)
    (hU_compact : IsCompact U) (hU_convex : Convex ℝ U)
    {J : E → V → ℝ}
    (hJ_cont : ContinuousOn (Function.uncurry J) (U ×ˢ Set.univ))
    (hJ_conv : ∀ v : V, ConvexOn ℝ U (fun u ↦ J u v))
    {uStar : E} (huStar : uStar ∈ U)
    (hmin : ∀ u ∈ U, (⨆ v : V, J uStar v) ≤ ⨆ v : V, J u v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (lam : Fin (n + 1) → ℝ) (vEps : Fin (n + 1) → V),
      IsSimplexWeight lam ∧
      ∀ u ∈ U, (⨆ v : V, J uStar v) - ε ≤ ∑ i, lam i * J u (vEps i) := by
  obtain ⟨vEps, hvEps⟩ := exists_fin_tuple_gt_sub_eps hdim hU_compact hU_convex hJ_cont hJ_conv
    huStar hmin hε
  let Y : Set (Fin (n + 1) → ℝ) := {lam | IsSimplexWeight lam}
  let Φ : E → (Fin (n + 1) → ℝ) → ℝ := fun u lam ↦ ∑ i : Fin (n + 1), lam i * J u (vEps i)
  have hY_conv : Convex ℝ Y := convex_setOf_isSimplexWeight (n + 1)
  have hY_ne : Y.Nonempty := ⟨Pi.single 0 1, isSimplexWeight_single 0⟩
  have hY_compact : IsCompact Y := isCompact_setOf_isSimplexWeight (n + 1)
  have hfy : ∀ lam ∈ Y, LowerSemicontinuousOn (fun u : E ↦ Φ u lam) U := by
    intro lam _
    have hcont : ContinuousOn (fun u : E ↦ Φ u lam) U :=
      continuousOn_finsetSum _ fun i _ ↦
        continuousOn_const.mul (continuousOn_slice_left_of_continuousOn hJ_cont (vEps i))
    exact hcont.lowerSemicontinuousOn
  have hfy' : ∀ lam ∈ Y, QuasiconvexOn ℝ U (fun u : E ↦ Φ u lam) := by
    intro lam hlam
    have hconv : ConvexOn ℝ U (fun u : E ↦ Φ u lam) := by
      refine ⟨hU_convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
      change ∑ i : Fin (n + 1), lam i * J (a • x + b • y) (vEps i) ≤
        a * (∑ i : Fin (n + 1), lam i * J x (vEps i)) +
          b * (∑ i : Fin (n + 1), lam i * J y (vEps i))
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : J (a • x + b • y) (vEps i) ≤ a * J x (vEps i) + b * J y (vEps i) := by
        simpa [smul_eq_mul] using (hJ_conv (vEps i)).2 hx hy ha hb hab
      have hmul := mul_le_mul_of_nonneg_left hi (hlam.1 i)
      linarith
    exact hconv.quasiconvexOn
  have hfx : ∀ u ∈ U, UpperSemicontinuousOn (fun lam : Fin (n + 1) → ℝ ↦ Φ u lam) Y := by
    intro u _
    have hcont : Continuous (fun lam : Fin (n + 1) → ℝ ↦ Φ u lam) :=
      continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const
    exact hcont.continuousOn.upperSemicontinuousOn
  have hfx' : ∀ u ∈ U, QuasiconcaveOn ℝ Y (fun lam : Fin (n + 1) → ℝ ↦ Φ u lam) := by
    intro u _
    have hconc : ConcaveOn ℝ Y (fun lam : Fin (n + 1) → ℝ ↦ Φ u lam) := by
      refine ⟨hY_conv, fun w₁ _ w₂ _ a b _ _ _ ↦ ?_⟩
      change a * (∑ i : Fin (n + 1), w₁ i * J u (vEps i)) +
          b * (∑ i : Fin (n + 1), w₂ i * J u (vEps i)) ≤
        ∑ i : Fin (n + 1), (a * w₁ i + b * w₂ i) * J u (vEps i)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      ring
    exact hconc.quasiconcaveOn
  obtain ⟨u₁, hu₁, lamEps, hlamEps, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn ⟨uStar, huStar⟩ hU_convex hU_compact hfy hfy'
      hY_conv hY_ne hY_compact hfx hfx'
  obtain ⟨i₀, hi₀⟩ := hvEps u₁ hu₁
  refine ⟨lamEps, vEps, hlamEps, fun u hu ↦ ?_⟩
  let mu₀ : Fin (n + 1) → ℝ := Pi.single i₀ 1
  have hstep := hsaddle u hu mu₀ (isSimplexWeight_single i₀)
  have heval : Φ u₁ mu₀ = J u₁ (vEps i₀) := by
    dsimp [Φ, mu₀]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  linarith

/-- Generalized minimax theorem for a compact convex subset `U` of affine dimension at most `n` in
a Hausdorff real topological vector space `E` and a nonempty compact space `V`: `uStar ∈ U`
minimizes `u ↦ ⨆ v : V, J u v` over `U` if and only if there exist `(n + 1)`-simplex weights `lam`
and points `vStar : Fin (n + 1) → V` satisfying the two-sided minimax inequalities. -/
theorem generalized_minimax_iff {E V : Type*}
    [TopologicalSpace E] [T2Space E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {U : Set E} {n : ℕ} [FiniteDimensional ℝ (vectorSpan ℝ U)]
    (hdim : Module.finrank ℝ (vectorSpan ℝ U) ≤ n)
    (hU_compact : IsCompact U) (hU_convex : Convex ℝ U)
    {J : E → V → ℝ}
    (hJ_cont : ContinuousOn (Function.uncurry J) (U ×ˢ Set.univ))
    (hJ_conv : ∀ v : V, ConvexOn ℝ U (fun u ↦ J u v))
    {uStar : E} (huStar : uStar ∈ U) :
    (∀ u ∈ U, (⨆ v : V, J uStar v) ≤ ⨆ v : V, J u v) ↔
      ∃ (lam : Fin (n + 1) → ℝ) (vStar : Fin (n + 1) → V),
        IsSimplexWeight lam ∧
        ∀ u ∈ U, ∀ (v : Fin (n + 1) → V) (mu : Fin (n + 1) → ℝ),
          IsSimplexWeight mu →
            (∑ i, mu i * J uStar (v i) ≤ ∑ i, lam i * J uStar (vStar i)) ∧
            (∑ i, lam i * J uStar (vStar i) ≤ ∑ i, lam i * J u (vStar i)) := by
  refine ⟨fun hmin ↦ ?_, fun ⟨lam, vStar, hlam, hineq⟩ ↦
    generalized_minimax_of_weights hJ_cont hlam hineq⟩
  let MStar : ℝ := ⨆ v : V, J uStar v
  let Y : Set (Fin (n + 1) → ℝ) := {lam | IsSimplexWeight lam}
  have hY_cs : CompactSpace Y :=
    isCompact_iff_compactSpace.mp (isCompact_setOf_isSimplexWeight (n + 1))
  let K := Y × (Fin (n + 1) → V)
  let C : ℕ → Set K := fun m ↦
    {p : K | ∀ u ∈ U, MStar - 1 / ((m : ℝ) + 1) ≤ ∑ i : Fin (n + 1), p.1.1 i * J u (p.2 i)}
  have hC_anti : ∀ m : ℕ, C (m + 1) ⊆ C m := by
    intro m p hp u hu
    have hle : 1 / (((m + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    linarith [hp u hu]
  have hC_ne : ∀ m : ℕ, (C m).Nonempty := by
    intro m
    have hε : 0 < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨lam, vEps, hlam, hbound⟩ :=
      exists_approx_simplex_weights hdim hU_compact hU_convex hJ_cont hJ_conv huStar hmin hε
    exact ⟨(⟨lam, hlam⟩, vEps), hbound⟩
  have hC_closed : ∀ m : ℕ, IsClosed (C m) := by
    intro m
    have heq : C m = ⋂ u ∈ U,
        {p : K | MStar - 1 / ((m : ℝ) + 1) ≤ ∑ i : Fin (n + 1), p.1.1 i * J u (p.2 i)} := by
      ext p
      simp [C]
    rw [heq]
    refine isClosed_biInter fun u hu ↦ ?_
    have hcont : Continuous (fun p : K ↦ ∑ i : Fin (n + 1), p.1.1 i * J u (p.2 i)) :=
      continuous_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_slice_right_of_continuousOn hJ_cont hu).comp
            ((continuous_apply i).comp continuous_snd))
    exact isClosed_le continuous_const hcont
  obtain ⟨⟨⟨lam, hlam⟩, vStar⟩, hp⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      hC_anti hC_ne (hC_closed 0).isCompact hC_closed
  have hM_le : ∀ u ∈ U, MStar ≤ ∑ i, lam i * J u (vStar i) := by
    intro u hu
    by_contra! hlt
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have hpm : MStar - 1 / ((m : ℝ) + 1) ≤ ∑ i, lam i * J u (vStar i) :=
      (Set.mem_iInter.mp hp m) u hu
    linarith
  have hM_eq : ∑ i, lam i * J uStar (vStar i) = MStar :=
    le_antisymm (hlam.sum_mul_le fun i ↦ le_ciSup_of_continuousOn hJ_cont huStar (vStar i))
      (hM_le uStar huStar)
  refine ⟨lam, vStar, hlam, fun u hu v mu hmu ↦ ?_⟩
  rw [hM_eq]
  exact ⟨hmu.sum_mul_le fun i ↦ le_ciSup_of_continuousOn hJ_cont huStar (v i), hM_le u hu⟩

/-- Generalized minimax theorem for an `n`-dimensional compact convex subset `U`
(`Module.finrank ℝ (vectorSpan ℝ U) = n`) of a Hausdorff real topological vector space `E` and a
nonempty compact space `V`. -/
theorem generalized_minimax_eq_dim_iff {E V : Type*}
    [TopologicalSpace E] [T2Space E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {U : Set E} {n : ℕ} [FiniteDimensional ℝ (vectorSpan ℝ U)]
    (hdim : Module.finrank ℝ (vectorSpan ℝ U) = n)
    (hU_compact : IsCompact U) (hU_convex : Convex ℝ U)
    {J : E → V → ℝ}
    (hJ_cont : ContinuousOn (Function.uncurry J) (U ×ˢ Set.univ))
    (hJ_conv : ∀ v : V, ConvexOn ℝ U (fun u ↦ J u v))
    {uStar : E} (huStar : uStar ∈ U) :
    (∀ u ∈ U, (⨆ v : V, J uStar v) ≤ ⨆ v : V, J u v) ↔
      ∃ (lam : Fin (n + 1) → ℝ) (vStar : Fin (n + 1) → V),
        IsSimplexWeight lam ∧
        ∀ u ∈ U, ∀ (v : Fin (n + 1) → V) (mu : Fin (n + 1) → ℝ),
          IsSimplexWeight mu →
            (∑ i, mu i * J uStar (v i) ≤ ∑ i, lam i * J uStar (vStar i)) ∧
            (∑ i, lam i * J uStar (vStar i) ≤ ∑ i, lam i * J u (vStar i)) :=
  generalized_minimax_iff hdim.le hU_compact hU_convex hJ_cont hJ_conv huStar

/-- `IsMinOn` formulation of `generalized_minimax_iff`. -/
theorem generalized_minimax_isMinOn_iff {E V : Type*}
    [TopologicalSpace E] [T2Space E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {U : Set E} {n : ℕ} [FiniteDimensional ℝ (vectorSpan ℝ U)]
    (hdim : Module.finrank ℝ (vectorSpan ℝ U) ≤ n)
    (hU_compact : IsCompact U) (hU_convex : Convex ℝ U)
    {J : E → V → ℝ}
    (hJ_cont : ContinuousOn (Function.uncurry J) (U ×ˢ Set.univ))
    (hJ_conv : ∀ v : V, ConvexOn ℝ U (fun u ↦ J u v))
    {uStar : E} (huStar : uStar ∈ U) :
    IsMinOn (fun u ↦ ⨆ v : V, J u v) U uStar ↔
      ∃ (lam : Fin (n + 1) → ℝ) (vStar : Fin (n + 1) → V),
        IsSimplexWeight lam ∧
        ∀ u ∈ U, ∀ (v : Fin (n + 1) → V) (mu : Fin (n + 1) → ℝ),
          IsSimplexWeight mu →
            (∑ i, mu i * J uStar (v i) ≤ ∑ i, lam i * J uStar (vStar i)) ∧
            (∑ i, lam i * J uStar (vStar i) ≤ ∑ i, lam i * J u (vStar i)) := by
  rw [isMinOn_iff]
  exact generalized_minimax_iff hdim hU_compact hU_convex hJ_cont hJ_conv huStar

/-- Subtype-domain formulation of the generalized minimax theorem for a jointly continuous function
`J : U × V → ℝ` that is convex in its first argument on the `n`-dimensional compact convex set
`U`. -/
theorem generalized_minimax_subtype_eq_dim_iff {E V : Type*}
    [TopologicalSpace E] [T2Space E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {U : Set E} {n : ℕ} [FiniteDimensional ℝ (vectorSpan ℝ U)]
    (hdim : Module.finrank ℝ (vectorSpan ℝ U) = n)
    (hU_compact : IsCompact U) (hU_convex : Convex ℝ U)
    {J : U × V → ℝ} (hJ_cont : Continuous J)
    (hJ_conv : ∀ (v : V) (u₁ u₂ : U) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        J (⟨a • (u₁ : E) + b • (u₂ : E), hU_convex u₁.2 u₂.2 ha hb hab⟩, v) ≤
          a * J (u₁, v) + b * J (u₂, v))
    (uStar : U) :
    (∀ u : U, (⨆ v : V, J (uStar, v)) ≤ ⨆ v : V, J (u, v)) ↔
      ∃ (lam : Fin (n + 1) → ℝ) (vStar : Fin (n + 1) → V),
        IsSimplexWeight lam ∧
        ∀ (u : U) (v : Fin (n + 1) → V) (mu : Fin (n + 1) → ℝ),
          IsSimplexWeight mu →
            (∑ i, mu i * J (uStar, v i) ≤ ∑ i, lam i * J (uStar, vStar i)) ∧
            (∑ i, lam i * J (uStar, vStar i) ≤ ∑ i, lam i * J (u, vStar i)) := by
  classical
  let Jext : E → V → ℝ := fun u v ↦ if hu : u ∈ U then J (⟨u, hu⟩, v) else 0
  have hJext_eq : ∀ (u : U) (v : V), Jext u.1 v = J (u, v) := by
    intro u v
    simp [Jext, u.2]
  have hJext_cont : ContinuousOn (Function.uncurry Jext) (U ×ˢ Set.univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let φ : (U ×ˢ (Set.univ : Set V)) → U × V := fun p ↦ (⟨p.1.1, p.2.1⟩, p.1.2)
    have hφ : Continuous φ :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    have heq : (U ×ˢ (Set.univ : Set V)).domRestrict (Function.uncurry Jext) = J ∘ φ := by
      ext p
      change (if hu : p.1.1 ∈ U then J (⟨p.1.1, hu⟩, p.1.2) else 0) =
        J (⟨p.1.1, p.2.1⟩, p.1.2)
      simp [p.2.1]
    rw [heq]
    exact hJ_cont.comp hφ
  have hJext_conv : ∀ v : V, ConvexOn ℝ U (fun u ↦ Jext u v) := by
    refine fun v ↦ ⟨hU_convex, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
    have hmem : a • u₁ + b • u₂ ∈ U := hU_convex hu₁ hu₂ ha hb hab
    simpa [Jext, hu₁, hu₂, hmem] using hJ_conv v ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ a b ha hb hab
  have hmain := generalized_minimax_eq_dim_iff hdim hU_compact hU_convex hJext_cont hJext_conv
    uStar.2
  constructor
  · intro hmin
    have hmin' : ∀ u ∈ U, (⨆ v : V, Jext uStar.1 v) ≤ ⨆ v : V, Jext u v := by
      intro u hu
      have h1 : (fun v ↦ Jext uStar.1 v) = fun v ↦ J (uStar, v) := funext (hJext_eq uStar)
      have h2 : (fun v ↦ Jext u v) = fun v ↦ J (⟨u, hu⟩, v) := funext (hJext_eq ⟨u, hu⟩)
      rw [h1, h2]
      exact hmin ⟨u, hu⟩
    obtain ⟨lam, vStar, hlam, hineq⟩ := hmain.mp hmin'
    refine ⟨lam, vStar, hlam, fun u v mu hmu ↦ ?_⟩
    simpa [hJext_eq] using hineq u.1 u.2 v mu hmu
  · rintro ⟨lam, vStar, hlam, hineq⟩
    have hmin' : ∀ u ∈ U, (⨆ v : V, Jext uStar.1 v) ≤ ⨆ v : V, Jext u v := by
      refine hmain.mpr ⟨lam, vStar, hlam, fun u hu v mu hmu ↦ ?_⟩
      simpa [hJext_eq ⟨u, hu⟩, hJext_eq uStar] using hineq ⟨u, hu⟩ v mu hmu
    intro u
    have h1 : (fun v ↦ Jext uStar.1 v) = fun v ↦ J (uStar, v) := funext (hJext_eq uStar)
    have h2 : (fun v ↦ Jext u.1 v) = fun v ↦ J (u, v) := funext (hJext_eq u)
    simpa [h1, h2] using hmin' u.1 u.2

/-- Positive-weight reduction of the generalized minimax theorem (`finrank ≤ n`): discarding zero
coordinates yields `1 ≤ k ≤ n + 1` strictly positive weights `lam : Fin k → ℝ` summing to `1` and
points `vStar : Fin k → V` satisfying the minimax inequalities. -/
theorem generalized_minimax_pos_weights_iff {E V : Type*}
    [TopologicalSpace E] [T2Space E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {U : Set E} {n : ℕ} [FiniteDimensional ℝ (vectorSpan ℝ U)]
    (hdim : Module.finrank ℝ (vectorSpan ℝ U) ≤ n)
    (hU_compact : IsCompact U) (hU_convex : Convex ℝ U)
    {J : E → V → ℝ}
    (hJ_cont : ContinuousOn (Function.uncurry J) (U ×ˢ Set.univ))
    (hJ_conv : ∀ v : V, ConvexOn ℝ U (fun u ↦ J u v))
    {uStar : E} (huStar : uStar ∈ U) :
    (∀ u ∈ U, (⨆ v : V, J uStar v) ≤ ⨆ v : V, J u v) ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n + 1 ∧
        ∃ (lam : Fin k → ℝ) (vStar : Fin k → V),
          IsPosSimplexWeight lam ∧
          ∀ u ∈ U, ∀ (v : Fin (n + 1) → V) (mu : Fin (n + 1) → ℝ),
            IsSimplexWeight mu →
              (∑ i : Fin (n + 1), mu i * J uStar (v i) ≤ ∑ j : Fin k, lam j * J uStar (vStar j)) ∧
              (∑ j : Fin k, lam j * J uStar (vStar j) ≤ ∑ j : Fin k, lam j * J u (vStar j)) := by
  rw [generalized_minimax_iff hdim hU_compact hU_convex hJ_cont hJ_conv huStar]
  constructor
  · rintro ⟨lam, vStar, hlam, hineq⟩
    obtain ⟨k, hk1, hkn, lam', emb, hlam', -, hsum⟩ := hlam.exists_posSimplexWeight_reindex
    refine ⟨k, hk1, hkn, lam', vStar ∘ emb, hlam', fun u hu v mu hmu ↦ ?_⟩
    rw [Function.comp_def, hsum (fun i ↦ J uStar (vStar i)), hsum (fun i ↦ J u (vStar i))]
    exact hineq u hu v mu hmu
  · rintro ⟨k, hk1, hkn, lam', vStar', hlam', hineq⟩
    obtain ⟨lam, vStar, hlam, hsum⟩ := hlam'.exists_isSimplexWeight_extend hk1 hkn vStar'
    refine ⟨lam, vStar, hlam, fun u hu v mu hmu ↦ ?_⟩
    rw [hsum (J uStar), hsum (J u)]
    exact hineq u hu v mu hmu

/-- Positive-weight generalized minimax theorem for an `n`-dimensional compact convex subset `U`
(`Module.finrank ℝ (vectorSpan ℝ U) = n`). -/
theorem generalized_minimax_pos_weights_eq_dim_iff {E V : Type*}
    [TopologicalSpace E] [T2Space E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {U : Set E} {n : ℕ} [FiniteDimensional ℝ (vectorSpan ℝ U)]
    (hdim : Module.finrank ℝ (vectorSpan ℝ U) = n)
    (hU_compact : IsCompact U) (hU_convex : Convex ℝ U)
    {J : E → V → ℝ}
    (hJ_cont : ContinuousOn (Function.uncurry J) (U ×ˢ Set.univ))
    (hJ_conv : ∀ v : V, ConvexOn ℝ U (fun u ↦ J u v))
    {uStar : E} (huStar : uStar ∈ U) :
    (∀ u ∈ U, (⨆ v : V, J uStar v) ≤ ⨆ v : V, J u v) ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n + 1 ∧
        ∃ (lam : Fin k → ℝ) (vStar : Fin k → V),
          IsPosSimplexWeight lam ∧
          ∀ u ∈ U, ∀ (v : Fin (n + 1) → V) (mu : Fin (n + 1) → ℝ),
            IsSimplexWeight mu →
              (∑ i : Fin (n + 1), mu i * J uStar (v i) ≤ ∑ j : Fin k, lam j * J uStar (vStar j)) ∧
              (∑ j : Fin k, lam j * J uStar (vStar j) ≤ ∑ j : Fin k, lam j * J u (vStar j)) :=
  generalized_minimax_pos_weights_iff hdim.le hU_compact hU_convex hJ_cont hJ_conv huStar

/-! ### Closed balls and local-to-global convex minimization in finite-dimensional subspaces -/

/-- The center `c ∈ H` belongs to `{f ∈ H | ‖f - c‖ ≤ r}` whenever `0 ≤ r`. -/
theorem mem_sub_norm_le_self {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Submodule ℝ F} {c : F} (hc : c ∈ H) {r : ℝ} (hr : 0 ≤ r) :
    c ∈ {f ∈ (H : Set F) | ‖f - c‖ ≤ r} :=
  ⟨hc, by simpa using hr⟩

/-- The closed ball `{f ∈ H | ‖f - c‖ ≤ r}` centered at `c ∈ H` is nonempty whenever `0 ≤ r`. -/
theorem nonempty_sub_norm_le {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Submodule ℝ F} {c : F} (hc : c ∈ H) {r : ℝ} (hr : 0 ≤ r) :
    {f ∈ (H : Set F) | ‖f - c‖ ≤ r}.Nonempty :=
  ⟨c, mem_sub_norm_le_self hc hr⟩

/-- The closed ball `{f ∈ H | ‖f - c‖ ≤ r}` inside any submodule `H` is convex. -/
theorem convex_sub_norm_le {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (H : Submodule ℝ F) (c : F) (r : ℝ) :
    Convex ℝ {f ∈ (H : Set F) | ‖f - c‖ ≤ r} := by
  have heq : {f ∈ (H : Set F) | ‖f - c‖ ≤ r} = (H : Set F) ∩ Metric.closedBall c r := by
    ext f
    simp [Metric.mem_closedBall, dist_eq_norm]
  rw [heq]
  exact H.convex.inter (convex_closedBall c r)

/-- In a finite-dimensional subspace `H` of a real normed space `F`, every closed ball
`{f ∈ H | ‖f - c‖ ≤ r}` centered at `c ∈ H` is compact. -/
theorem isCompact_sub_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : Submodule ℝ F) [FiniteDimensional ℝ H] {c : F} (hc : c ∈ H) (r : ℝ) :
    IsCompact {f ∈ (H : Set F) | ‖f - c‖ ≤ r} := by
  let cH : H := ⟨c, hc⟩
  have hball : IsCompact (Metric.closedBall cH r) := isCompact_closedBall cH r
  have himg : Subtype.val '' Metric.closedBall cH r = {f ∈ (H : Set F) | ‖f - c‖ ≤ r} := by
    ext f
    constructor
    · rintro ⟨⟨x, hx⟩, hdist, rfl⟩
      exact ⟨hx, by simpa [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm, cH] using hdist⟩
    · rintro ⟨hf, hnorm⟩
      exact ⟨⟨f, hf⟩,
        by simpa [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm, cH] using hnorm, rfl⟩
  rw [← himg]
  exact hball.image continuous_subtype_val

/-- For any positive radius `0 < r` and center `c ∈ H`, the `ℝ`-vector span of the closed ball
`{f ∈ H | ‖f - c‖ ≤ r}` equals `H`. -/
theorem vectorSpan_sub_norm_le_eq {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Submodule ℝ F} {c : F} (hc : c ∈ H) {r : ℝ} (hr : 0 < r) :
    vectorSpan ℝ {f ∈ (H : Set F) | ‖f - c‖ ≤ r} = H := by
  refine le_antisymm ?_ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    exact H.sub_mem hf₁.1 hf₂.1
  · intro h hh
    have hc_mem : c ∈ {f ∈ (H : Set F) | ‖f - c‖ ≤ r} := mem_sub_norm_le_self hc hr.le
    by_cases hnorm : ‖h‖ = 0
    · have hg_mem : c + h ∈ {f ∈ (H : Set F) | ‖f - c‖ ≤ r} :=
        ⟨H.add_mem hc hh, by simpa [hnorm] using hr.le⟩
      simpa using vsub_mem_vectorSpan ℝ hg_mem hc_mem
    · have hpos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hnorm)
      let t : ℝ := r / ‖h‖
      have ht_ne : t ≠ 0 := ne_of_gt (div_pos hr hpos)
      have hg_mem : c + t • h ∈ {f ∈ (H : Set F) | ‖f - c‖ ≤ r} := by
        refine ⟨H.add_mem hc (H.smul_mem t hh), ?_⟩
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hpos),
          div_mul_cancel₀ r (ne_of_gt hpos)]
      have hth : t • h ∈ vectorSpan ℝ {f ∈ (H : Set F) | ‖f - c‖ ≤ r} := by
        simpa using vsub_mem_vectorSpan ℝ hg_mem hc_mem
      simpa [inv_smul_smul₀ ht_ne] using
        (vectorSpan ℝ {f ∈ (H : Set F) | ‖f - c‖ ≤ r}).smul_mem t⁻¹ hth

/-- When `H` is finite-dimensional and `0 < r`, the vector span of `{f ∈ H | ‖f - c‖ ≤ r}` is
finite-dimensional. -/
theorem finiteDimensional_vectorSpan_sub_norm_le {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Submodule ℝ F} [FiniteDimensional ℝ H] {c : F} (hc : c ∈ H) {r : ℝ} (hr : 0 < r) :
    FiniteDimensional ℝ (vectorSpan ℝ {f ∈ (H : Set F) | ‖f - c‖ ≤ r}) := by
  rw [vectorSpan_sub_norm_le_eq hc hr]
  infer_instance

/-- For `0 < r` and `c ∈ H`, the affine dimension `finrank ℝ (vectorSpan ℝ {f ∈ H | ‖f - c‖ ≤ r})`
coincides with `finrank ℝ H`. -/
theorem finrank_vectorSpan_sub_norm_le {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Submodule ℝ F} {c : F} (hc : c ∈ H) {r : ℝ} (hr : 0 < r) :
    Module.finrank ℝ (vectorSpan ℝ {f ∈ (H : Set F) | ‖f - c‖ ≤ r}) = Module.finrank ℝ H := by
  rw [vectorSpan_sub_norm_le_eq hc hr]

/-- Specialization to radius `1`: the closed unit ball around `c ∈ H` inside `H` has affine
dimension `finrank ℝ H`. -/
theorem finrank_vectorSpan_sub_norm_le_one {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Submodule ℝ F} {c : F} (hc : c ∈ H) :
    Module.finrank ℝ (vectorSpan ℝ {f ∈ (H : Set F) | ‖f - c‖ ≤ 1}) = Module.finrank ℝ H :=
  finrank_vectorSpan_sub_norm_le hc zero_lt_one

/-- Local-to-global convex minimization on a subspace: if `Φ` is convex on `H`, `fStar ∈ H`, and
`Φ fStar ≤ Φ f` for all `f ∈ H` with `‖f - fStar‖ ≤ r` (`0 < r`), then `Φ fStar ≤ Φ f` for all
`f ∈ H`. -/
theorem le_of_convexOn_submodule_of_norm_sub_le {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Submodule ℝ F} {Φ : F → ℝ} (hΦ : ConvexOn ℝ (H : Set F) Φ)
    {fStar : F} (hfStar : fStar ∈ H) {r : ℝ} (hr : 0 < r)
    (hloc : ∀ f ∈ H, ‖f - fStar‖ ≤ r → Φ fStar ≤ Φ f) :
    ∀ f ∈ H, Φ fStar ≤ Φ f := by
  intro f hf
  by_cases hle : ‖f - fStar‖ ≤ r
  · exact hloc f hf hle
  · have hgt : r < ‖f - fStar‖ := not_le.mp hle
    have hpos : 0 < ‖f - fStar‖ := hr.trans hgt
    let t : ℝ := r / ‖f - fStar‖
    have ht_pos : 0 < t := div_pos hr hpos
    have ht_lt : t < 1 := (div_lt_one hpos).mpr hgt
    let g : F := (1 - t) • fStar + t • f
    have hgH : g ∈ H := H.add_mem (H.smul_mem (1 - t) hfStar) (H.smul_mem t hf)
    have hg_sub : g - fStar = t • (f - fStar) := by
      dsimp [g]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hg_norm : ‖g - fStar‖ ≤ r := by
      rw [hg_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
        div_mul_cancel₀ r (ne_of_gt hpos)]
    have hmin_g : Φ fStar ≤ Φ g := hloc g hgH hg_norm
    have hconv_g : Φ g ≤ (1 - t) * Φ fStar + t * Φ f :=
      hΦ.2 hfStar hf (by linarith) ht_pos.le (by ring)
    have hmul : t * Φ fStar ≤ t * Φ f := by linarith
    exact le_of_mul_le_mul_left hmul ht_pos

/-- Unit-ball specialization of local-to-global convex minimization on a subspace `H`. -/
theorem le_of_convexOn_submodule_of_norm_sub_le_one {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Submodule ℝ F} {Φ : F → ℝ} (hΦ : ConvexOn ℝ (H : Set F) Φ)
    {fStar : F} (hfStar : fStar ∈ H)
    (hloc : ∀ f ∈ H, ‖f - fStar‖ ≤ 1 → Φ fStar ≤ Φ f) :
    ∀ f ∈ H, Φ fStar ≤ Φ f :=
  le_of_convexOn_submodule_of_norm_sub_le hΦ hfStar zero_lt_one hloc

/-! ### Counterexample without convexity and convex benchmark on `[-1, 1]` -/

/-- Piecewise-linear payoff on `ℝ × Bool` whose slices `u ↦ minimaxCounterexampleJ u v` are
strictly monotone (hence quasiconvex) and concave, with `⨆ v, minimaxCounterexampleJ u v = |u|`,
witnessing that the generalized minimax theorem fails without convexity in the first variable. -/
def minimaxCounterexampleJ (u : ℝ) (v : Bool) : ℝ :=
  match v with
  | true => min (-u) (-2 * u)
  | false => min (2 * u) u

/-- Without convexity of `u ↦ J u v` on `U`, the forward implication of the generalized minimax
theorem fails even when `U = [-1, 1] ⊂ ℝ` is `1`-dimensional compact convex, `V = Bool` is a
nonempty finite compact Hausdorff space, `J` is jointly continuous, and every slice `u ↦ J u v` is
quasiconvex on `U`. -/
theorem generalized_minimax_counterexample_without_convexity :
    IsCompact (Set.Icc (-1 : ℝ) 1) ∧
    Convex ℝ (Set.Icc (-1 : ℝ) 1) ∧
    Module.finrank ℝ (vectorSpan ℝ (Set.Icc (-1 : ℝ) 1)) = 1 ∧
    Continuous (Function.uncurry minimaxCounterexampleJ) ∧
    (∀ v : Bool, QuasiconvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun u ↦ minimaxCounterexampleJ u v)) ∧
    (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧
    (∀ u ∈ Set.Icc (-1 : ℝ) 1,
      (⨆ v : Bool, minimaxCounterexampleJ 0 v) ≤ ⨆ v : Bool, minimaxCounterexampleJ u v) ∧
    ¬ ∃ (lam : Fin 2 → ℝ) (vStar : Fin 2 → Bool),
        IsSimplexWeight lam ∧
        ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ (v : Fin 2 → Bool) (mu : Fin 2 → ℝ),
          IsSimplexWeight mu →
            (∑ i, mu i * minimaxCounterexampleJ 0 (v i) ≤
              ∑ i, lam i * minimaxCounterexampleJ 0 (vStar i)) ∧
            (∑ i, lam i * minimaxCounterexampleJ 0 (vStar i) ≤
              ∑ i, lam i * minimaxCounterexampleJ u (vStar i)) := by
  have hspan : vectorSpan ℝ (Set.Icc (-1 : ℝ) 1) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have hone_mem : (1 : ℝ) ∈ vectorSpan ℝ (Set.Icc (-1 : ℝ) 1) := by
      simpa using vsub_mem_vectorSpan ℝ h1 h0
    simpa using (vectorSpan ℝ (Set.Icc (-1 : ℝ) 1)).smul_mem x hone_mem
  have hdim : Module.finrank ℝ (vectorSpan ℝ (Set.Icc (-1 : ℝ) 1)) = 1 := by
    rw [hspan, finrank_top, Module.finrank_self]
  have hcont : Continuous (Function.uncurry minimaxCounterexampleJ) := by
    rw [continuous_prod_of_discrete_right]
    intro v
    cases v with
    | true => exact continuous_neg.min (continuous_const.mul continuous_id)
    | false => exact (continuous_const.mul continuous_id).min continuous_id
  have hqconv :
      ∀ v : Bool, QuasiconvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun u ↦ minimaxCounterexampleJ u v) := by
    intro v
    cases v with
    | true =>
      have hant : AntitoneOn (fun u : ℝ ↦ min (-u) (-2 * u)) (Set.Icc (-1 : ℝ) 1) := by
        intro x _ y _ hxy
        exact min_le_min (by linarith) (by linarith)
      exact hant.quasiconvexOn (convex_Icc (-1) 1)
    | false =>
      have hmono : MonotoneOn (fun u : ℝ ↦ min (2 * u) u) (Set.Icc (-1 : ℝ) 1) := by
        intro x _ y _ hxy
        exact min_le_min (by linarith) hxy
      exact hmono.quasiconvexOn (convex_Icc (-1) 1)
  have hbdd : ∀ f : Bool → ℝ, BddAbove (Set.range f) := fun f ↦ by
    refine ⟨max (f true) (f false), ?_⟩
    rintro _ ⟨v, rfl⟩
    cases v
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hsup0 : (⨆ v : Bool, minimaxCounterexampleJ 0 v) = 0 := by
    refine le_antisymm (ciSup_le fun v ↦ ?_) ?_
    · cases v <;> simp [minimaxCounterexampleJ]
    · exact le_ciSup_of_le (hbdd _) true (by simp [minimaxCounterexampleJ])
  have hmin : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      (⨆ v : Bool, minimaxCounterexampleJ 0 v) ≤ ⨆ v : Bool, minimaxCounterexampleJ u v := by
    intro u _
    rw [hsup0]
    rcases le_total u 0 with hu | hu
    · refine le_ciSup_of_le (hbdd _) true ?_
      have hmin_eq : min (-u) (-2 * u) = -u := min_eq_left (by linarith)
      simp only [minimaxCounterexampleJ, hmin_eq]
      linarith
    · refine le_ciSup_of_le (hbdd _) false ?_
      have hmin_eq : min (2 * u) u = u := min_eq_right (by linarith)
      simp only [minimaxCounterexampleJ, hmin_eq]
      linarith
  have hnoweights : ¬ ∃ (lam : Fin 2 → ℝ) (vStar : Fin 2 → Bool),
      IsSimplexWeight lam ∧
      ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ (v : Fin 2 → Bool) (mu : Fin 2 → ℝ),
        IsSimplexWeight mu →
          (∑ i, mu i * minimaxCounterexampleJ 0 (v i) ≤
            ∑ i, lam i * minimaxCounterexampleJ 0 (vStar i)) ∧
          (∑ i, lam i * minimaxCounterexampleJ 0 (vStar i) ≤
            ∑ i, lam i * minimaxCounterexampleJ u (vStar i)) := by
    rintro ⟨lam, vStar, hlam, hineq⟩
    have h0_val : ∀ b : Bool, minimaxCounterexampleJ 0 b = 0 := by
      intro b; cases b <;> simp [minimaxCounterexampleJ]
    have h1_mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have hm1_mem : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have hp1 := (hineq 1 h1_mem vStar (Pi.single 0 1) (isSimplexWeight_single 0)).2
    have hpm1 := (hineq (-1) hm1_mem vStar (Pi.single 0 1) (isSimplexWeight_single 0)).2
    have hsum1 : lam 0 + lam 1 = 1 := by simpa [Fin.sum_univ_two] using hlam.2
    have hl0 : 0 ≤ lam 0 := hlam.1 0
    have hl1 : 0 ≤ lam 1 := hlam.1 1
    simp only [Fin.sum_univ_two, h0_val, mul_zero, add_zero] at hp1 hpm1
    rcases hv0 : vStar 0 <;> rcases hv1 : vStar 1
    · rw [hv0, hv1] at hp1 hpm1
      norm_num [minimaxCounterexampleJ] at hp1 hpm1
      linarith
    · rw [hv0, hv1] at hp1 hpm1
      norm_num [minimaxCounterexampleJ] at hp1 hpm1
      linarith
    · rw [hv0, hv1] at hp1 hpm1
      norm_num [minimaxCounterexampleJ] at hp1 hpm1
      linarith
    · rw [hv0, hv1] at hp1 hpm1
      norm_num [minimaxCounterexampleJ] at hp1 hpm1
      linarith
  exact ⟨isCompact_Icc, convex_Icc (-1) 1, hdim, hcont, hqconv, by norm_num, hmin, hnoweights⟩

end Papers.arxiv_2404_12662
