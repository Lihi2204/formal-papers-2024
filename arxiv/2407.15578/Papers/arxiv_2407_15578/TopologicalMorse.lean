module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Arnal,
   "The distance function to a finite set is a topological Morse function",
   arXiv:2407.15578 (v1), https://arxiv.org/abs/2407.15578. Original paper
   copyright (c) 2024 Charles Arnal, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.ProdL2

import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# Topological Morse Functions on Euclidean Space

This module formalizes topological regular points, topological critical points, non-degenerate
topological critical points of index `m`, and topological Morse functions on open subsets of
`EuclideanSpace ℝ (Fin n)` and globally on `EuclideanSpace ℝ (Fin n)`, following Marston Morse's
topological normal-form definition as stated in Charles Arnal's paper (arXiv:2407.15578v1).

In addition to the normal-form quadratic form `quadForm`, the isometric coordinate splitting
`euclideanSplitEquiv` between `ℝ^m × ℝ^{n - m}` and `ℝ^n`, inverse-chart constructors, germ
congruence under `f =ᶠ[𝓝 z] g`, and invariance under translations and linear isometries, we prove
the fundamental topological non-degeneracy and index-uniqueness properties via reduced singular
homology of spheres:

* No non-degenerate topological critical point of any index `m` is topologically regular
  (`TopologicalMorse.IsNondegTopCriticalPointOn.not_isTopRegularPointOn`), so
  every non-degenerate topological critical point is genuinely a topological critical point.
* The index `m` of a non-degenerate topological critical point is uniquely determined by the local
  germ of `f` (`Papers.arxiv_2407_15578.TopologicalMorse.IsNondegTopCriticalPointOn.index_unique`).
* Every function admitting a topological regular or non-degenerate critical chart at each point is
  automatically continuous and hence topologically Morse
  (`Papers.arxiv_2407_15578.TopologicalMorse.isTopMorse_of_forall_regular_or_nondeg`).

## Main declarations

* `Papers.arxiv_2407_15578.TopologicalMorse.quadForm`: the index-`m` normal-form quadratic function
  `p ↦ -∑_{i < m} p_i^2 + ∑_{m ≤ i} p_i^2` on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2407_15578.TopologicalMorse.euclideanSplitEquiv`: linear isometric equivalence
  between the `L²` product `WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n - m)))`
  and `EuclideanSpace ℝ (Fin n)` for `m ≤ n`, intertwining `quadForm n m` with
  `(u, v) ↦ -‖u‖^2 + ‖v‖^2` (`TopologicalMorse.quadForm_euclideanSplitEquiv`).
* `Papers.arxiv_2407_15578.TopologicalMorse.IsTopRegularPointOn`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsTopCriticalPointOn`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsNondegTopCriticalPointOn`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsTopMorseOn`: topological regular points, critical
  points, non-degenerate critical points of index `m`, and topological Morse functions on an open
  set `U ⊆ EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2407_15578.TopologicalMorse.IsTopRegularPoint`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsTopCriticalPoint`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsNondegTopCriticalPoint`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsTopMorse`: global `Set.univ` specializations on
  `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2407_15578.TopologicalMorse.isTopRegularPoint_of_inv_homeomorph`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isNondegTopCriticalPoint_of_inv_homeomorph`:
  constructors from inverse charts mapping a neighborhood of `z` onto an open neighborhood of `0`.
* `Papers.arxiv_2407_15578.TopologicalMorse.IsTopRegularPoint.congr_nhds`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsNondegTopCriticalPoint.congr_nhds`: invariance under
  local `EventuallyEq` (`f =ᶠ[𝓝 z] g`).
* `Papers.arxiv_2407_15578.TopologicalMorse.isTopRegularPoint_comp_add_right_iff`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isNondegTopCriticalPoint_comp_add_right_iff`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopRegularPoint_comp_linearIsometryEquiv_iff`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isNondegTopCriticalPoint_comp_linearIsometryEquiv_iff`:
  translation and orthogonal coordinate-change invariance.
* `Papers.arxiv_2407_15578.TopologicalMorse.IsNondegTopCriticalPointOn.not_isTopRegularPointOn`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsNondegTopCriticalPointOn.isTopCriticalPointOn`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsNondegTopCriticalPoint.isTopCriticalPoint`:
  topological non-degeneracy precludes topological regularity.
* `Papers.arxiv_2407_15578.TopologicalMorse.IsNondegTopCriticalPointOn.index_unique`,
  `TopologicalMorse.IsNondegTopCriticalPoint.index_unique`: uniqueness of the
  topological Morse index.
* `Papers.arxiv_2407_15578.TopologicalMorse.IsTopRegularPointOn.continuousAt`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsNondegTopCriticalPointOn.continuousAt`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopMorse_of_forall_regular_or_nondeg`: automatic
  continuity and pointwise criterion for `IsTopMorse`.

## Source correspondence

* Definition 1.1 (`main.tex`, lines 117–131 of `arXiv:2407.15578v1`):
  `Papers.arxiv_2407_15578.TopologicalMorse.quadForm`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsTopRegularPointOn`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsTopCriticalPointOn`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsNondegTopCriticalPointOn`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsTopMorseOn`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsTopRegularPoint`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsTopCriticalPoint`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsNondegTopCriticalPoint`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsTopMorse`.
-/

public section

open Filter Topology Set Metric CategoryTheory

namespace Papers.arxiv_2407_15578.TopologicalMorse

/-! ### 1. Quadratic normal form and isometric coordinate split -/

/-- The standard topological Morse quadratic normal form of index `m` on
`EuclideanSpace ℝ (Fin n)`, sending `p` to `-∑_{i < m} p_i^2 + ∑_{m ≤ i} p_i^2`. -/
def quadForm (n m : ℕ) (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), (p i) ^ 2) +
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.1), (p i) ^ 2

theorem quadForm_def (n m : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    quadForm n m p =
      -(∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), (p i) ^ 2) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.1), (p i) ^ 2 := by
  rfl

@[simp, grind =]
theorem quadForm_zero_right (n m : ℕ) : quadForm n m 0 = 0 := by
  simp [quadForm]

@[simp, grind =]
theorem quadForm_neg (n m : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    quadForm n m (-p) = quadForm n m p := by
  simp [quadForm]

@[simp, grind =]
theorem quadForm_smul (n m : ℕ) (r : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    quadForm n m (r • p) = r ^ 2 * quadForm n m p := by
  simp only [quadForm, PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ring

private lemma sum_coord_sq_eq_norm_sq {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, (p i) ^ 2) = ‖p‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- In index `0`, `quadForm n 0 p` equals the squared Euclidean norm `‖p‖ ^ 2`. -/
@[simp, grind =]
theorem quadForm_zero_index (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    quadForm n 0 p = ‖p‖ ^ 2 := by
  have hlt : Finset.univ.filter (fun i : Fin n ↦ i.1 < 0) = ∅ := by
    ext i
    simp
  have hge : Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.1) = Finset.univ := by
    ext i
    simp
  rw [quadForm, hlt, hge, Finset.sum_empty, neg_zero, zero_add, sum_coord_sq_eq_norm_sq]

/-- Whenever `n ≤ m`, all coordinates have negative sign, so `quadForm n m p = -‖p‖ ^ 2`. -/
theorem quadForm_of_le {n m : ℕ} (hnm : n ≤ m) (p : EuclideanSpace ℝ (Fin n)) :
    quadForm n m p = -‖p‖ ^ 2 := by
  have hlt : Finset.univ.filter (fun i : Fin n ↦ i.1 < m) = Finset.univ := by
    ext i
    simp [Nat.lt_of_lt_of_le i.2 hnm]
  have hge : Finset.univ.filter (fun i : Fin n ↦ m ≤ i.1) = ∅ := by
    ext i
    simp [Nat.lt_of_lt_of_le i.2 hnm]
  rw [quadForm, hlt, hge, Finset.sum_empty, add_zero, sum_coord_sq_eq_norm_sq]

/-- In top index `n`, `quadForm n n p` equals `-‖p‖ ^ 2`. -/
@[simp, grind =]
theorem quadForm_self_index (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    quadForm n n p = -‖p‖ ^ 2 :=
  quadForm_of_le le_rfl p

/-- The normal-form quadratic function `quadForm n m` is continuous on
`EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem continuous_quadForm (n m : ℕ) : Continuous (quadForm n m) := by
  have hsum : ∀ s : Finset (Fin n),
      Continuous fun p : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, (p i) ^ 2 := by
    intro s
    classical
    refine Finset.induction_on s (by simpa using continuous_const) fun i s hi ih ↦ ?_
    have hi_cont : Continuous fun p : EuclideanSpace ℝ (Fin n) ↦ (p i) ^ 2 :=
      (continuous_pow 2).comp (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)
    have hadd : Continuous fun p : EuclideanSpace ℝ (Fin n) ↦
        (p i) ^ 2 + ∑ x ∈ s, (p x) ^ 2 := hi_cont.add ih
    simpa only [Finset.sum_insert hi] using hadd
  unfold quadForm
  exact (hsum _).neg.add (hsum _)

private lemma sum_filter_lt_eq_sum_fin {α : Type*} [AddCommMonoid α] {n m : ℕ} (hm : m ≤ n)
    (g : Fin n → α) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), g i) =
      ∑ i : Fin m, g ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ := by
  symm
  refine Finset.sum_bij (fun (i : Fin m) _ ↦ (⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ : Fin n))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_filter_le_eq_sum_fin_sub {α : Type*} [AddCommMonoid α] {n m : ℕ} (hm : m ≤ n)
    (g : Fin n → α) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.1), g i) =
      ∑ j : Fin (n - m), g ⟨m + j.1, by omega⟩ := by
  symm
  refine Finset.sum_bij (fun (j : Fin (n - m)) _ ↦ (⟨m + j.1, by omega⟩ : Fin n))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right m j.1⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by
      have hv : m + j₁.1 = m + j₂.1 := by simpa using congrArg Fin.val h
      omega))
    (fun k hk ↦ ⟨⟨k.1 - m, by
        have hk_lt : k.1 < n := k.2
        have hmk : m ≤ k.1 := (Finset.mem_filter.mp hk).2
        omega⟩,
      Finset.mem_univ _, Fin.ext (by
        dsimp only
        have hmk : m ≤ k.1 := (Finset.mem_filter.mp hk).2
        omega)⟩)
    (fun _ _ ↦ rfl)

/-- Linear isometric equivalence splitting `EuclideanSpace ℝ (Fin n)` into the `L²` product of its
first `m` coordinates (`EuclideanSpace ℝ (Fin m)`) and its remaining `n - m` coordinates
(`EuclideanSpace ℝ (Fin (n - m))`) when `m ≤ n`. -/
noncomputable def euclideanSplitEquiv {n m : ℕ} (hm : m ≤ n) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n - m))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i : Fin n ↦
    if h : i.1 < m then x.fst ⟨i.1, h⟩ else x.snd ⟨i.1 - m, by omega⟩
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply, WithLp.add_fst, WithLp.add_snd]
    split_ifs <;> rfl
  map_smul' r x := by
    ext i
    simp only [PiLp.smul_apply, WithLp.smul_fst, WithLp.smul_snd, RingHom.id_apply]
    split_ifs <;> rfl
  invFun p := WithLp.toLp 2
    (WithLp.toLp 2 (fun i : Fin m ↦ p ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩),
      WithLp.toLp 2 (fun j : Fin (n - m) ↦ p ⟨m + j.1, by omega⟩))
  left_inv x := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · ext i
      change (if h : i.1 < m then x.fst ⟨i.1, h⟩ else x.snd ⟨i.1 - m, _⟩) = x.fst i
      split_ifs with h
      · rfl
      · exact False.elim (h i.2)
    · ext j
      change (if h : m + j.1 < m then x.fst ⟨m + j.1, h⟩
        else x.snd ⟨m + j.1 - m, _⟩) = x.snd j
      split_ifs with h
      · omega
      · exact congrArg (fun k : Fin (n - m) ↦ x.snd k) (Fin.ext (by dsimp only; omega))
  right_inv p := by
    ext i
    dsimp only [WithLp.toLp_fst, WithLp.toLp_snd]
    split_ifs with h
    · rfl
    · exact congrArg (fun k : Fin n ↦ p k) (Fin.ext (by dsimp only; omega))
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < m)]
    have hnot : Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < m) =
        Finset.univ.filter (fun i : Fin n ↦ m ≤ i.1) := by
      ext i
      simp
    rw [hnot, sum_filter_lt_eq_sum_fin hm, sum_filter_le_eq_sum_fin_sub hm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖if h : i.1 < m then x.fst ⟨i.1, h⟩ else x.snd ⟨i.1 - m, _⟩‖ ^ 2 = ‖x.fst i‖ ^ 2
      split_ifs with h
      · rfl
      · exact False.elim (h i.2)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ‖if h : m + j.1 < m then x.fst ⟨m + j.1, h⟩
        else x.snd ⟨m + j.1 - m, _⟩‖ ^ 2 = ‖x.snd j‖ ^ 2
      split_ifs with h
      · omega
      · exact congrArg (fun k : Fin (n - m) ↦ ‖x.snd k‖ ^ 2) (Fin.ext (by dsimp only; omega))

@[simp]
theorem euclideanSplitEquiv_apply {n m : ℕ} (hm : m ≤ n)
    (x : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n - m)))) (i : Fin n) :
    euclideanSplitEquiv hm x i =
      if h : i.1 < m then x.fst ⟨i.1, h⟩ else x.snd ⟨i.1 - m, by omega⟩ := by
  rfl

theorem euclideanSplitEquiv_toLp_apply {n m : ℕ} (hm : m ≤ n)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin (n - m))) (i : Fin n) :
    euclideanSplitEquiv hm (WithLp.toLp 2 (u, v)) i =
      if h : i.1 < m then u ⟨i.1, h⟩ else v ⟨i.1 - m, by omega⟩ := by
  rfl

theorem euclideanSplitEquiv_apply_of_lt {n m : ℕ} (hm : m ≤ n)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin (n - m)))
    {i : Fin n} (hi : i.1 < m) :
    euclideanSplitEquiv hm (WithLp.toLp 2 (u, v)) i = u ⟨i.1, hi⟩ := by
  simp [hi]

theorem euclideanSplitEquiv_apply_of_le {n m : ℕ} (hm : m ≤ n)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin (n - m)))
    {i : Fin n} (hi : m ≤ i.1) :
    euclideanSplitEquiv hm (WithLp.toLp 2 (u, v)) i = v ⟨i.1 - m, by omega⟩ := by
  have hnot : ¬ i.1 < m := Nat.not_lt.mpr hi
  simp [hnot]

theorem euclideanSplitEquiv_symm_apply {n m : ℕ} (hm : m ≤ n) (p : EuclideanSpace ℝ (Fin n)) :
    (euclideanSplitEquiv hm).symm p =
      WithLp.toLp 2
        (WithLp.toLp 2 (fun i : Fin m ↦ p ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩),
          WithLp.toLp 2 (fun j : Fin (n - m) ↦ p ⟨m + j.1, by omega⟩)) := by
  rfl

@[simp]
theorem euclideanSplitEquiv_symm_fst_apply {n m : ℕ} (hm : m ≤ n)
    (p : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ((euclideanSplitEquiv hm).symm p).fst i = p ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ := by
  rfl

@[simp]
theorem euclideanSplitEquiv_symm_snd_apply {n m : ℕ} (hm : m ≤ n)
    (p : EuclideanSpace ℝ (Fin n)) (j : Fin (n - m)) :
    ((euclideanSplitEquiv hm).symm p).snd j = p ⟨m + j.1, by omega⟩ := by
  rfl

/-- Under `euclideanSplitEquiv hm`, `quadForm n m` evaluates on `(u, v)` to `-‖u‖ ^ 2 + ‖v‖ ^ 2`. -/
@[simp, grind =]
theorem quadForm_euclideanSplitEquiv {n m : ℕ} (hm : m ≤ n)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin (n - m))) :
    quadForm n m (euclideanSplitEquiv hm (WithLp.toLp 2 (u, v))) = -‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [quadForm, sum_filter_lt_eq_sum_fin hm, sum_filter_le_eq_sum_fin_sub hm,
    ← sum_coord_sq_eq_norm_sq u, ← sum_coord_sq_eq_norm_sq v]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [i.2]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [euclideanSplitEquiv_apply_of_le hm u v (Nat.le_add_right m j.1)]
    exact congrArg (fun k : Fin (n - m) ↦ (v k) ^ 2) (Fin.ext (by dsimp only; omega))

/-- Decomposition of `quadForm n m p` into the negative and positive squared norms of the two
components of `(euclideanSplitEquiv hm).symm p`. -/
theorem quadForm_eq_neg_norm_fst_sq_add_norm_snd_sq {n m : ℕ} (hm : m ≤ n)
    (p : EuclideanSpace ℝ (Fin n)) :
    quadForm n m p =
      -‖((euclideanSplitEquiv hm).symm p).fst‖ ^ 2 +
        ‖((euclideanSplitEquiv hm).symm p).snd‖ ^ 2 := by
  let x := (euclideanSplitEquiv hm).symm p
  have hx : p = euclideanSplitEquiv hm (WithLp.toLp 2 (x.fst, x.snd)) :=
    ((euclideanSplitEquiv hm).apply_symm_apply p).symm
  conv_lhs => rw [hx]
  exact quadForm_euclideanSplitEquiv hm x.fst x.snd

/-! ### 2. Topological regular points, critical points, and Morse functions -/

/-- A point `z ∈ U` is a *topological regular point* of `f` on `U` if `n ≥ 1` and there is a
homeomorphism `φ : V₁ ≃ₜ V₂` between an open neighborhood `V₁` of `0` in `ℝ^n` and an open
neighborhood `V₂ ⊆ U` of `z` sending `0` to `z` such that `f (φ p) = f z + p_0` for all `p ∈ V₁`. -/
def IsTopRegularPointOn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (z : EuclideanSpace ℝ (Fin n)) : Prop :=
  z ∈ U ∧ ∃ (hn : 0 < n) (V₁ V₂ : Set (EuclideanSpace ℝ (Fin n)))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ V₁) (φ : ↥V₁ ≃ₜ ↥V₂),
    IsOpen V₁ ∧ IsOpen V₂ ∧ V₂ ⊆ U ∧ z ∈ V₂ ∧
      (φ ⟨0, h0⟩ : EuclideanSpace ℝ (Fin n)) = z ∧
      ∀ p : ↥V₁, f (φ p) = f z + (p : EuclideanSpace ℝ (Fin n)) ⟨0, hn⟩

theorem isTopRegularPointOn_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (z : EuclideanSpace ℝ (Fin n)) :
    IsTopRegularPointOn f U z =
      (z ∈ U ∧ ∃ (hn : 0 < n) (V₁ V₂ : Set (EuclideanSpace ℝ (Fin n)))
        (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ V₁) (φ : ↥V₁ ≃ₜ ↥V₂),
        IsOpen V₁ ∧ IsOpen V₂ ∧ V₂ ⊆ U ∧ z ∈ V₂ ∧
          (φ ⟨0, h0⟩ : EuclideanSpace ℝ (Fin n)) = z ∧
          ∀ p : ↥V₁, f (φ p) = f z + (p : EuclideanSpace ℝ (Fin n)) ⟨0, hn⟩) := by
  rfl

@[grind =]
theorem isTopRegularPointOn_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)} :
    IsTopRegularPointOn f U z ↔
      z ∈ U ∧ ∃ (hn : 0 < n) (V₁ V₂ : Set (EuclideanSpace ℝ (Fin n)))
        (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ V₁) (φ : ↥V₁ ≃ₜ ↥V₂),
        IsOpen V₁ ∧ IsOpen V₂ ∧ V₂ ⊆ U ∧ z ∈ V₂ ∧
          (φ ⟨0, h0⟩ : EuclideanSpace ℝ (Fin n)) = z ∧
          ∀ p : ↥V₁, f (φ p) = f z + (p : EuclideanSpace ℝ (Fin n)) ⟨0, hn⟩ := by
  rfl

/-- A point `z ∈ U` is a *topological critical point* of `f` on `U` if `z ∈ U` and `z` is not a
topological regular point of `f` on `U`. -/
def IsTopCriticalPointOn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (z : EuclideanSpace ℝ (Fin n)) : Prop :=
  z ∈ U ∧ ¬ IsTopRegularPointOn f U z

theorem isTopCriticalPointOn_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (z : EuclideanSpace ℝ (Fin n)) :
    IsTopCriticalPointOn f U z = (z ∈ U ∧ ¬ IsTopRegularPointOn f U z) := by
  rfl

@[grind =]
theorem isTopCriticalPointOn_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)} :
    IsTopCriticalPointOn f U z ↔ z ∈ U ∧ ¬ IsTopRegularPointOn f U z := by
  rfl

/-- A point `z ∈ U` is a *non-degenerate topological critical point* of `f` on `U` of index `m`
(`0 ≤ m ≤ n`) if there is a homeomorphism `φ : V₁ ≃ₜ V₂` between an open neighborhood `V₁` of `0`
in `ℝ^n` and an open neighborhood `V₂ ⊆ U` of `z` sending `0` to `z` such that
`f (φ p) = f z + quadForm n m p` for all `p ∈ V₁`. -/
def IsNondegTopCriticalPointOn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) (z : EuclideanSpace ℝ (Fin n)) : Prop :=
  z ∈ U ∧ m ≤ n ∧ ∃ (V₁ V₂ : Set (EuclideanSpace ℝ (Fin n)))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ V₁) (φ : ↥V₁ ≃ₜ ↥V₂),
    IsOpen V₁ ∧ IsOpen V₂ ∧ V₂ ⊆ U ∧ z ∈ V₂ ∧
      (φ ⟨0, h0⟩ : EuclideanSpace ℝ (Fin n)) = z ∧
      ∀ p : ↥V₁, f (φ p) = f z + quadForm n m p

theorem isNondegTopCriticalPointOn_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    IsNondegTopCriticalPointOn f U m z =
      (z ∈ U ∧ m ≤ n ∧ ∃ (V₁ V₂ : Set (EuclideanSpace ℝ (Fin n)))
        (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ V₁) (φ : ↥V₁ ≃ₜ ↥V₂),
        IsOpen V₁ ∧ IsOpen V₂ ∧ V₂ ⊆ U ∧ z ∈ V₂ ∧
          (φ ⟨0, h0⟩ : EuclideanSpace ℝ (Fin n)) = z ∧
          ∀ p : ↥V₁, f (φ p) = f z + quadForm n m p) := by
  rfl

@[grind =]
theorem isNondegTopCriticalPointOn_iff {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)} :
    IsNondegTopCriticalPointOn f U m z ↔
      z ∈ U ∧ m ≤ n ∧ ∃ (V₁ V₂ : Set (EuclideanSpace ℝ (Fin n)))
        (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ V₁) (φ : ↥V₁ ≃ₜ ↥V₂),
        IsOpen V₁ ∧ IsOpen V₂ ∧ V₂ ⊆ U ∧ z ∈ V₂ ∧
          (φ ⟨0, h0⟩ : EuclideanSpace ℝ (Fin n)) = z ∧
          ∀ p : ↥V₁, f (φ p) = f z + quadForm n m p := by
  rfl

/-- A function `f : EuclideanSpace ℝ (Fin n) → ℝ` is a *topological Morse function* on `U` if `U`
is open, `f` is continuous on `U`, and every topological critical point of `f` in `U` is a
non-degenerate topological critical point of some index `m`. -/
def IsTopMorseOn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen U ∧ ContinuousOn f U ∧
    ∀ z ∈ U, IsTopCriticalPointOn f U z → ∃ m : ℕ, IsNondegTopCriticalPointOn f U m z

theorem isTopMorseOn_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsTopMorseOn f U =
      (IsOpen U ∧ ContinuousOn f U ∧
        ∀ z ∈ U, IsTopCriticalPointOn f U z → ∃ m : ℕ, IsNondegTopCriticalPointOn f U m z) := by
  rfl

@[grind =]
theorem isTopMorseOn_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} :
    IsTopMorseOn f U ↔
      IsOpen U ∧ ContinuousOn f U ∧
        ∀ z ∈ U, IsTopCriticalPointOn f U z → ∃ m : ℕ, IsNondegTopCriticalPointOn f U m z := by
  rfl

/-- Global specialization of `IsTopRegularPointOn` to `Set.univ`: `z` is a topological regular
point of `f : EuclideanSpace ℝ (Fin n) → ℝ`. -/
def IsTopRegularPoint {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsTopRegularPointOn f Set.univ z

theorem isTopRegularPoint_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    IsTopRegularPoint f z = IsTopRegularPointOn f Set.univ z := by
  rfl

@[simp, grind =]
theorem isTopRegularPointOn_univ_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    IsTopRegularPointOn f Set.univ z ↔ IsTopRegularPoint f z := by
  rfl

@[grind =]
theorem isTopRegularPoint_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    IsTopRegularPoint f z ↔
      ∃ (hn : 0 < n) (V₁ V₂ : Set (EuclideanSpace ℝ (Fin n)))
        (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ V₁) (φ : ↥V₁ ≃ₜ ↥V₂),
        IsOpen V₁ ∧ IsOpen V₂ ∧ z ∈ V₂ ∧
          (φ ⟨0, h0⟩ : EuclideanSpace ℝ (Fin n)) = z ∧
          ∀ p : ↥V₁, f (φ p) = f z + (p : EuclideanSpace ℝ (Fin n)) ⟨0, hn⟩ := by
  simp [isTopRegularPoint_def, isTopRegularPointOn_def]

/-- Global specialization of `IsTopCriticalPointOn` to `Set.univ`: `z` is a topological critical
point of `f : EuclideanSpace ℝ (Fin n) → ℝ` (equivalently, `¬ IsTopRegularPoint f z`). -/
def IsTopCriticalPoint {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsTopCriticalPointOn f Set.univ z

theorem isTopCriticalPoint_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    IsTopCriticalPoint f z = IsTopCriticalPointOn f Set.univ z := by
  rfl

@[simp, grind =]
theorem isTopCriticalPointOn_univ_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    IsTopCriticalPointOn f Set.univ z ↔ IsTopCriticalPoint f z := by
  rfl

@[grind =]
theorem isTopCriticalPoint_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    IsTopCriticalPoint f z ↔ ¬ IsTopRegularPoint f z := by
  simp [isTopCriticalPoint_def, isTopCriticalPointOn_def]

/-- Global specialization of `IsNondegTopCriticalPointOn` to `Set.univ`: `z` is a non-degenerate
topological critical point of `f : EuclideanSpace ℝ (Fin n) → ℝ` of index `m`. -/
def IsNondegTopCriticalPoint {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (m : ℕ) (z : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsNondegTopCriticalPointOn f Set.univ m z

theorem isNondegTopCriticalPoint_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (m : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    IsNondegTopCriticalPoint f m z = IsNondegTopCriticalPointOn f Set.univ m z := by
  rfl

@[simp, grind =]
theorem isNondegTopCriticalPointOn_univ_iff {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    IsNondegTopCriticalPointOn f Set.univ m z ↔ IsNondegTopCriticalPoint f m z := by
  rfl

@[grind =]
theorem isNondegTopCriticalPoint_iff {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    IsNondegTopCriticalPoint f m z ↔
      m ≤ n ∧ ∃ (V₁ V₂ : Set (EuclideanSpace ℝ (Fin n)))
        (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ V₁) (φ : ↥V₁ ≃ₜ ↥V₂),
        IsOpen V₁ ∧ IsOpen V₂ ∧ z ∈ V₂ ∧
          (φ ⟨0, h0⟩ : EuclideanSpace ℝ (Fin n)) = z ∧
          ∀ p : ↥V₁, f (φ p) = f z + quadForm n m p := by
  simp [isNondegTopCriticalPoint_def, isNondegTopCriticalPointOn_def]

/-- Global specialization of `IsTopMorseOn` to `Set.univ`: `f : EuclideanSpace ℝ (Fin n) → ℝ` is a
topological Morse function on `ℝ^n`. -/
def IsTopMorse {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsTopMorseOn f Set.univ

theorem isTopMorse_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsTopMorse f = IsTopMorseOn f Set.univ := by
  rfl

@[simp, grind =]
theorem isTopMorseOn_univ_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsTopMorseOn f Set.univ ↔ IsTopMorse f := by
  rfl

@[grind =]
theorem isTopMorse_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsTopMorse f ↔
      Continuous f ∧ ∀ z, IsTopCriticalPoint f z → ∃ m : ℕ, IsNondegTopCriticalPoint f m z := by
  simp [isTopMorse_def, isTopMorseOn_def]

/-! ### 3. Inverse-chart constructors, germ congruence, and isometric invariance -/

/-- Constructs `IsTopRegularPointOn f U z` from an inverse homeomorphism `ψ : ↥W ≃ₜ ↥V` mapping an
open neighborhood `W ⊆ U` of `z` onto an open neighborhood `V` of `0` with `ψ z = 0` and
`(ψ p)_0 = f p - f z`. -/
theorem isTopRegularPointOn_of_inv_homeomorph {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {U W V : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)} (hn : 0 < n)
    (hW : IsOpen W) (hWU : W ⊆ U) (hzW : z ∈ W) (hV : IsOpen V) (ψ : ↥W ≃ₜ ↥V)
    (hψz : (ψ ⟨z, hzW⟩ : EuclideanSpace ℝ (Fin n)) = 0)
    (hval : ∀ p : ↥W, (ψ p : EuclideanSpace ℝ (Fin n)) ⟨0, hn⟩ = f p - f z) :
    IsTopRegularPointOn f U z := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ V := hψz ▸ (ψ ⟨z, hzW⟩).2
  refine ⟨hWU hzW, hn, V, W, h0, ψ.symm, hV, hW, hWU, hzW, ?_, fun p ↦ ?_⟩
  · have hsub : (⟨0, h0⟩ : ↥V) = ψ ⟨z, hzW⟩ := Subtype.ext hψz.symm
    rw [hsub, ψ.symm_apply_apply]
  · have hp := hval (ψ.symm p)
    rw [ψ.apply_symm_apply] at hp
    linarith

/-- Constructs `IsTopRegularPoint f z` from an inverse homeomorphism `ψ : ↥W ≃ₜ ↥V` mapping an open
neighborhood `W` of `z` onto an open neighborhood `V` of `0` with `ψ z = 0` and
`(ψ p)_0 = f p - f z`. -/
theorem isTopRegularPoint_of_inv_homeomorph {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {W V : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)} (hn : 0 < n)
    (hW : IsOpen W) (hzW : z ∈ W) (hV : IsOpen V) (ψ : ↥W ≃ₜ ↥V)
    (hψz : (ψ ⟨z, hzW⟩ : EuclideanSpace ℝ (Fin n)) = 0)
    (hval : ∀ p : ↥W, (ψ p : EuclideanSpace ℝ (Fin n)) ⟨0, hn⟩ = f p - f z) :
    IsTopRegularPoint f z :=
  isTopRegularPointOn_of_inv_homeomorph hn hW (subset_univ W) hzW hV ψ hψz hval

/-- Constructs `IsNondegTopCriticalPointOn f U m z` from an inverse homeomorphism `ψ : ↥W ≃ₜ ↥V`
mapping an open neighborhood `W ⊆ U` of `z` onto an open neighborhood `V` of `0` with `ψ z = 0` and
`quadForm n m (ψ p) = f p - f z`. -/
theorem isNondegTopCriticalPointOn_of_inv_homeomorph {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {U W V : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)} (hm : m ≤ n)
    (hW : IsOpen W) (hWU : W ⊆ U) (hzW : z ∈ W) (hV : IsOpen V) (ψ : ↥W ≃ₜ ↥V)
    (hψz : (ψ ⟨z, hzW⟩ : EuclideanSpace ℝ (Fin n)) = 0)
    (hval : ∀ p : ↥W, quadForm n m (ψ p) = f p - f z) :
    IsNondegTopCriticalPointOn f U m z := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ V := hψz ▸ (ψ ⟨z, hzW⟩).2
  refine ⟨hWU hzW, hm, V, W, h0, ψ.symm, hV, hW, hWU, hzW, ?_, fun p ↦ ?_⟩
  · have hsub : (⟨0, h0⟩ : ↥V) = ψ ⟨z, hzW⟩ := Subtype.ext hψz.symm
    rw [hsub, ψ.symm_apply_apply]
  · have hp := hval (ψ.symm p)
    rw [ψ.apply_symm_apply] at hp
    linarith

/-- Constructs `IsNondegTopCriticalPoint f m z` from an inverse homeomorphism `ψ : ↥W ≃ₜ ↥V`
mapping an open neighborhood `W` of `z` onto an open neighborhood `V` of `0` with `ψ z = 0` and
`quadForm n m (ψ p) = f p - f z`. -/
theorem isNondegTopCriticalPoint_of_inv_homeomorph {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {W V : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)} (hm : m ≤ n)
    (hW : IsOpen W) (hzW : z ∈ W) (hV : IsOpen V) (ψ : ↥W ≃ₜ ↥V)
    (hψz : (ψ ⟨z, hzW⟩ : EuclideanSpace ℝ (Fin n)) = 0)
    (hval : ∀ p : ↥W, quadForm n m (ψ p) = f p - f z) :
    IsNondegTopCriticalPoint f m z :=
  isNondegTopCriticalPointOn_of_inv_homeomorph hm hW (subset_univ W) hzW hV ψ hψz hval

private def restrictHomeomorphOpen {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {V₁ : Set X} {V₂ W : Set Y} (φ : ↥V₁ ≃ₜ ↥V₂) :
    ↥{x : X | ∃ hx : x ∈ V₁, (φ ⟨x, hx⟩ : Y) ∈ W} ≃ₜ ↥(V₂ ∩ W) where
  toFun p := ⟨(φ ⟨p.1, p.2.1⟩ : Y), ⟨(φ ⟨p.1, p.2.1⟩).2, p.2.2⟩⟩
  invFun q := ⟨(φ.symm ⟨q.1, q.2.1⟩ : X), ⟨(φ.symm ⟨q.1, q.2.1⟩).2, by simp [q.2.2]⟩⟩
  left_inv p := by
    ext
    simp
  right_inv q := by
    ext
    simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.comp
      (φ.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.comp
      (φ.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))

private lemma isOpen_restrictHomeomorphDom {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {V₁ : Set X} {V₂ W : Set Y} (hV₁ : IsOpen V₁) (φ : ↥V₁ ≃ₜ ↥V₂) (hW : IsOpen W) :
    IsOpen {x : X | ∃ hx : x ∈ V₁, (φ ⟨x, hx⟩ : Y) ∈ W} := by
  have heq : {x : X | ∃ hx : x ∈ V₁, (φ ⟨x, hx⟩ : Y) ∈ W} =
      Subtype.val '' {p : ↥V₁ | (φ p : Y) ∈ W} := by
    ext x
    refine ⟨fun ⟨hx, hp⟩ ↦ ⟨⟨x, hx⟩, hp, rfl⟩, ?_⟩
    rintro ⟨⟨y, hy⟩, hp, rfl⟩
    exact ⟨hy, hp⟩
  rw [heq]
  exact hV₁.isOpenMap_subtype_val _ (hW.preimage (continuous_subtype_val.comp φ.continuous))

private lemma isTopRegularPointOn_of_eventuallyEq {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}
    (h : IsTopRegularPointOn f U z) (hfg : f =ᶠ[𝓝 z] g) :
    IsTopRegularPointOn g U z := by
  obtain ⟨W, hW_eq, hW_open, hzW⟩ := _root_.mem_nhds_iff.mp hfg
  obtain ⟨hzU, hn, V₁, V₂, h0, φ, hV₁, hV₂, hV₂U, hzV₂, hφ0, hfφ⟩ := h
  have h0' : (0 : EuclideanSpace ℝ (Fin n)) ∈
      {x : EuclideanSpace ℝ (Fin n) | ∃ hx : x ∈ V₁, (φ ⟨x, hx⟩ : EuclideanSpace ℝ (Fin n)) ∈ W} :=
    ⟨h0, hφ0.symm ▸ hzW⟩
  refine ⟨hzU, hn, _, V₂ ∩ W, h0', restrictHomeomorphOpen φ,
    isOpen_restrictHomeomorphDom hV₁ φ hW_open, hV₂.inter hW_open,
    inter_subset_left.trans hV₂U, ⟨hzV₂, hzW⟩, hφ0, fun p ↦ ?_⟩
  have hgp : g (φ ⟨p.1, p.2.1⟩) = f (φ ⟨p.1, p.2.1⟩) := (hW_eq p.2.2).symm
  have hgz : g z = f z := (hW_eq hzW).symm
  change g (φ ⟨p.1, p.2.1⟩) = g z + p.1 ⟨0, hn⟩
  rw [hgp, hgz]
  exact hfφ ⟨p.1, p.2.1⟩

/-- Topological regularity on `U` at `z` depends only on the germ of `f` at `z`. -/
theorem IsTopRegularPointOn.congr_nhds {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)} (hfg : f =ᶠ[𝓝 z] g) :
    IsTopRegularPointOn f U z ↔ IsTopRegularPointOn g U z :=
  ⟨fun h ↦ isTopRegularPointOn_of_eventuallyEq h hfg,
    fun h ↦ isTopRegularPointOn_of_eventuallyEq h hfg.symm⟩

/-- Topological regularity at `z` depends only on the germ of `f` at `z`. -/
theorem IsTopRegularPoint.congr_nhds {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hfg : f =ᶠ[𝓝 z] g) :
    IsTopRegularPoint f z ↔ IsTopRegularPoint g z :=
  IsTopRegularPointOn.congr_nhds hfg

/-- Topological criticality on `U` at `z` depends only on the germ of `f` at `z`. -/
theorem IsTopCriticalPointOn.congr_nhds {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)} (hfg : f =ᶠ[𝓝 z] g) :
    IsTopCriticalPointOn f U z ↔ IsTopCriticalPointOn g U z :=
  and_congr_right fun _ ↦ not_congr (IsTopRegularPointOn.congr_nhds hfg)

/-- Topological criticality at `z` depends only on the germ of `f` at `z`. -/
theorem IsTopCriticalPoint.congr_nhds {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hfg : f =ᶠ[𝓝 z] g) :
    IsTopCriticalPoint f z ↔ IsTopCriticalPoint g z :=
  IsTopCriticalPointOn.congr_nhds hfg

private lemma isNondegTopCriticalPointOn_of_eventuallyEq {n m : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n)} (h : IsNondegTopCriticalPointOn f U m z)
    (hfg : f =ᶠ[𝓝 z] g) :
    IsNondegTopCriticalPointOn g U m z := by
  obtain ⟨W, hW_eq, hW_open, hzW⟩ := _root_.mem_nhds_iff.mp hfg
  obtain ⟨hzU, hm, V₁, V₂, h0, φ, hV₁, hV₂, hV₂U, hzV₂, hφ0, hfφ⟩ := h
  have h0' : (0 : EuclideanSpace ℝ (Fin n)) ∈
      {x : EuclideanSpace ℝ (Fin n) | ∃ hx : x ∈ V₁, (φ ⟨x, hx⟩ : EuclideanSpace ℝ (Fin n)) ∈ W} :=
    ⟨h0, hφ0.symm ▸ hzW⟩
  refine ⟨hzU, hm, _, V₂ ∩ W, h0', restrictHomeomorphOpen φ,
    isOpen_restrictHomeomorphDom hV₁ φ hW_open, hV₂.inter hW_open,
    inter_subset_left.trans hV₂U, ⟨hzV₂, hzW⟩, hφ0, fun p ↦ ?_⟩
  have hgp : g (φ ⟨p.1, p.2.1⟩) = f (φ ⟨p.1, p.2.1⟩) := (hW_eq p.2.2).symm
  have hgz : g z = f z := (hW_eq hzW).symm
  change g (φ ⟨p.1, p.2.1⟩) = g z + quadForm n m p.1
  rw [hgp, hgz]
  exact hfφ ⟨p.1, p.2.1⟩

/-- Being a non-degenerate topological critical point of index `m` on `U` at `z` depends only on
the germ of `f` at `z`. -/
theorem IsNondegTopCriticalPointOn.congr_nhds {n m : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)} (hfg : f =ᶠ[𝓝 z] g) :
    IsNondegTopCriticalPointOn f U m z ↔ IsNondegTopCriticalPointOn g U m z :=
  ⟨fun h ↦ isNondegTopCriticalPointOn_of_eventuallyEq h hfg,
    fun h ↦ isNondegTopCriticalPointOn_of_eventuallyEq h hfg.symm⟩

/-- Being a non-degenerate topological critical point of index `m` at `z` depends only on the germ
of `f` at `z`. -/
theorem IsNondegTopCriticalPoint.congr_nhds {n m : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hfg : f =ᶠ[𝓝 z] g) :
    IsNondegTopCriticalPoint f m z ↔ IsNondegTopCriticalPoint g m z :=
  IsNondegTopCriticalPointOn.congr_nhds hfg

private def preimageHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X ≃ₜ Y) (V : Set Y) : ↥(g ⁻¹' V) ≃ₜ ↥V where
  toFun p := ⟨g p.1, p.2⟩
  invFun q := ⟨g.symm q.1, by simp [q.2]⟩
  left_inv p := by
    ext
    simp
  right_inv q := by
    ext
    simp
  continuous_toFun := Continuous.subtype_mk (g.continuous.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (g.symm.continuous.comp continuous_subtype_val) _

/-- Topological regularity is invariant under precomposition by any ambient homeomorphism of
`EuclideanSpace ℝ (Fin n)`. -/
theorem isTopRegularPoint_comp_homeomorph_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (g : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    IsTopRegularPoint (fun p ↦ f (g p)) z ↔ IsTopRegularPoint f (g z) := by
  have aux : ∀ {f' : EuclideanSpace ℝ (Fin n) → ℝ} (g' : EuclideanSpace ℝ (Fin n) ≃ₜ _)
      (w : EuclideanSpace ℝ (Fin n)),
      IsTopRegularPoint f' (g' w) → IsTopRegularPoint (fun p ↦ f' (g' p)) w := by
    rintro f' g' w ⟨-, hn, V₁, V₂, h0, φ, hV₁, hV₂, -, hgwV₂, hφ0, hfφ⟩
    refine ⟨trivial, hn, V₁, g' ⁻¹' V₂, h0, φ.trans (preimageHomeomorph g' V₂).symm,
      hV₁, hV₂.preimage g'.continuous, subset_univ _, hgwV₂, ?_, fun p ↦ ?_⟩
    · change g'.symm (φ ⟨0, h0⟩) = w
      rw [hφ0, g'.symm_apply_apply]
    · change f' (g' (g'.symm (φ p))) = f' (g' w) + (p : EuclideanSpace ℝ (Fin n)) ⟨0, hn⟩
      rw [g'.apply_symm_apply]
      exact hfφ p
  refine ⟨fun h ↦ ?_, aux g z⟩
  have h1 : IsTopRegularPoint (fun p ↦ f (g p)) (g.symm (g z)) := by
    rwa [g.symm_apply_apply]
  have h2 := aux g.symm (g z) h1
  simpa [Homeomorph.apply_symm_apply] using h2

/-- Being a non-degenerate topological critical point of index `m` is invariant under
precomposition by any ambient homeomorphism of `EuclideanSpace ℝ (Fin n)`. -/
theorem isNondegTopCriticalPoint_comp_homeomorph_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (g : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    IsNondegTopCriticalPoint (fun p ↦ f (g p)) m z ↔ IsNondegTopCriticalPoint f m (g z) := by
  have aux : ∀ {f' : EuclideanSpace ℝ (Fin n) → ℝ} (g' : EuclideanSpace ℝ (Fin n) ≃ₜ _)
      (w : EuclideanSpace ℝ (Fin n)),
      IsNondegTopCriticalPoint f' m (g' w) → IsNondegTopCriticalPoint (fun p ↦ f' (g' p)) m w := by
    rintro f' g' w ⟨-, hm, V₁, V₂, h0, φ, hV₁, hV₂, -, hgwV₂, hφ0, hfφ⟩
    refine ⟨trivial, hm, V₁, g' ⁻¹' V₂, h0, φ.trans (preimageHomeomorph g' V₂).symm,
      hV₁, hV₂.preimage g'.continuous, subset_univ _, hgwV₂, ?_, fun p ↦ ?_⟩
    · change g'.symm (φ ⟨0, h0⟩) = w
      rw [hφ0, g'.symm_apply_apply]
    · change f' (g' (g'.symm (φ p))) = f' (g' w) + quadForm n m p
      rw [g'.apply_symm_apply]
      exact hfφ p
  refine ⟨fun h ↦ ?_, aux g z⟩
  have h1 : IsNondegTopCriticalPoint (fun p ↦ f (g p)) m (g.symm (g z)) := by
    rwa [g.symm_apply_apply]
  have h2 := aux g.symm (g z) h1
  simpa [Homeomorph.apply_symm_apply] using h2

/-- Translation invariance of `IsTopRegularPoint`: `z` is a topological regular point of
`p ↦ f (z₀ + p)` if and only if `z₀ + z` is a topological regular point of `f`. -/
theorem isTopRegularPoint_comp_add_right_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (z₀ z : EuclideanSpace ℝ (Fin n)) :
    IsTopRegularPoint (fun p ↦ f (z₀ + p)) z ↔ IsTopRegularPoint f (z₀ + z) :=
  isTopRegularPoint_comp_homeomorph_iff (Homeomorph.addLeft z₀) z

/-- Translation invariance of `IsNondegTopCriticalPoint`: `z` is a non-degenerate topological
critical point of index `m` of `p ↦ f (z₀ + p)` if and only if `z₀ + z` is one of `f`. -/
theorem isNondegTopCriticalPoint_comp_add_right_iff {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (z₀ z : EuclideanSpace ℝ (Fin n)) :
    IsNondegTopCriticalPoint (fun p ↦ f (z₀ + p)) m z ↔
      IsNondegTopCriticalPoint f m (z₀ + z) :=
  isNondegTopCriticalPoint_comp_homeomorph_iff (Homeomorph.addLeft z₀) z

/-- Linear-isometry invariance of `IsTopRegularPoint`: `z` is a topological regular point of
`p ↦ f (L p)` if and only if `L z` is a topological regular point of `f`. -/
theorem isTopRegularPoint_comp_linearIsometryEquiv_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    IsTopRegularPoint (fun p ↦ f (L p)) z ↔ IsTopRegularPoint f (L z) :=
  isTopRegularPoint_comp_homeomorph_iff L.toHomeomorph z

/-- Linear-isometry invariance of `IsNondegTopCriticalPoint`: `z` is a non-degenerate topological
critical point of index `m` of `p ↦ f (L p)` if and only if `L z` is one of `f`. -/
theorem isNondegTopCriticalPoint_comp_linearIsometryEquiv_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    IsNondegTopCriticalPoint (fun p ↦ f (L p)) m z ↔ IsNondegTopCriticalPoint f m (L z) :=
  isNondegTopCriticalPoint_comp_homeomorph_iff L.toHomeomorph z

/-! ### 4. Topological non-degeneracy, index uniqueness, and continuity -/

private lemma exists_local_retract_pair {n : ℕ} {f g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {V₁ V₂ W₁ W₂ : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (h0V : (0 : EuclideanSpace ℝ (Fin n)) ∈ V₁)
    (φ : ↥V₁ ≃ₜ ↥V₂) (hφ0 : (φ ⟨0, h0V⟩ : EuclideanSpace ℝ (Fin n)) = z)
    (hφf : ∀ p : ↥V₁, f (φ p) = f z + g₁ p)
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (h0W : (0 : EuclideanSpace ℝ (Fin n)) ∈ W₁)
    (ψ : ↥W₁ ≃ₜ ↥W₂) (hψ0 : (ψ ⟨0, h0W⟩ : EuclideanSpace ℝ (Fin n)) = z)
    (hψf : ∀ q : ↥W₁, f (ψ q) = f z + g₂ q) :
    ∃ (r₁ ε : ℝ)
      (α : C(↥(ball (0 : EuclideanSpace ℝ (Fin n)) r₁), EuclideanSpace ℝ (Fin n)))
      (β : C(↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) ε),
        ↥(ball (0 : EuclideanSpace ℝ (Fin n)) r₁))),
      0 < r₁ ∧ 0 < ε ∧
      (∀ x : ↥(ball (0 : EuclideanSpace ℝ (Fin n)) r₁), g₂ (α x) = g₁ x.1) ∧
      (∀ y : ↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) ε), α (β y) = y.1) := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hV₁ 0 h0V
  have hφ_pre_open : IsOpen {p : ↥V₁ | (φ p : EuclideanSpace ℝ (Fin n)) ∈ W₂} :=
    hW₂.preimage (continuous_subtype_val.comp φ.continuous)
  have h0_mem_φ_pre : (⟨0, h0V⟩ : ↥V₁) ∈ {p : ↥V₁ | (φ p : EuclideanSpace ℝ (Fin n)) ∈ W₂} := by
    change (φ ⟨0, h0V⟩ : EuclideanSpace ℝ (Fin n)) ∈ W₂
    rw [hφ0, ← hψ0]
    exact (ψ ⟨0, h0W⟩).2
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.isOpen_iff.mp hφ_pre_open ⟨0, h0V⟩ h0_mem_φ_pre
  let r₁ := min δ₁ δ₂
  have hr₁ : 0 < r₁ := lt_min hδ₁_pos hδ₂_pos
  have hr₁V₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ V₁ :=
    (ball_subset_ball (min_le_left _ _)).trans hδ₁_sub
  have hr₁W₂ : ∀ x : ↥(ball (0 : EuclideanSpace ℝ (Fin n)) r₁),
      (φ ⟨x.1, hr₁V₁ x.2⟩ : EuclideanSpace ℝ (Fin n)) ∈ W₂ := by
    intro x
    have hx_lt : dist x.1 0 < r₁ := mem_ball.mp x.2
    have hdist : dist (⟨x.1, hr₁V₁ x.2⟩ : ↥V₁) ⟨0, h0V⟩ = dist x.1 0 := rfl
    exact hδ₂_sub (mem_ball.mpr (hdist.trans_lt (lt_of_lt_of_le hx_lt (min_le_right _ _))))
  let α_toW₂ : C(↥(ball (0 : EuclideanSpace ℝ (Fin n)) r₁), ↥W₂) :=
    ⟨fun x ↦ ⟨(φ ⟨x.1, hr₁V₁ x.2⟩ : EuclideanSpace ℝ (Fin n)), hr₁W₂ x⟩,
      Continuous.subtype_mk
        (continuous_subtype_val.comp
          (φ.continuous.comp (Continuous.subtype_mk continuous_subtype_val fun x ↦ hr₁V₁ x.2)))
        hr₁W₂⟩
  let α : C(↥(ball (0 : EuclideanSpace ℝ (Fin n)) r₁), EuclideanSpace ℝ (Fin n)) :=
    ⟨fun x ↦ (ψ.symm (α_toW₂ x) : EuclideanSpace ℝ (Fin n)),
      continuous_subtype_val.comp (ψ.symm.continuous.comp α_toW₂.continuous)⟩
  have hα_val : ∀ x : ↥(ball (0 : EuclideanSpace ℝ (Fin n)) r₁), g₂ (α x) = g₁ x.1 := by
    intro x
    have h1 := hψf (ψ.symm (α_toW₂ x))
    have h2 := hφf ⟨x.1, hr₁V₁ x.2⟩
    have hψα : (ψ (ψ.symm (α_toW₂ x)) : EuclideanSpace ℝ (Fin n)) =
        (φ ⟨x.1, hr₁V₁ x.2⟩ : EuclideanSpace ℝ (Fin n)) := by
      rw [ψ.apply_symm_apply]
      rfl
    have hfeq : f (ψ (ψ.symm (α_toW₂ x))) = f (φ ⟨x.1, hr₁V₁ x.2⟩) := congrArg f hψα
    rw [h1, h2] at hfeq
    change g₂ (ψ.symm (α_toW₂ x)) = g₁ x.1
    linarith
  obtain ⟨η₁, hη₁_pos, hη₁_sub⟩ := Metric.isOpen_iff.mp hW₁ 0 h0W
  have hψ_pre_open : IsOpen {q : ↥W₁ | (ψ q : EuclideanSpace ℝ (Fin n)) ∈ V₂} :=
    hV₂.preimage (continuous_subtype_val.comp ψ.continuous)
  have h0_mem_ψ_pre : (⟨0, h0W⟩ : ↥W₁) ∈ {q : ↥W₁ | (ψ q : EuclideanSpace ℝ (Fin n)) ∈ V₂} := by
    change (ψ ⟨0, h0W⟩ : EuclideanSpace ℝ (Fin n)) ∈ V₂
    rw [hψ0, ← hφ0]
    exact (φ ⟨0, h0V⟩).2
  obtain ⟨η₂, hη₂_pos, hη₂_sub⟩ := Metric.isOpen_iff.mp hψ_pre_open ⟨0, h0W⟩ h0_mem_ψ_pre
  let η₁₂ := min η₁ η₂
  have hη₁₂_pos : 0 < η₁₂ := lt_min hη₁_pos hη₂_pos
  have hηW₁ : ball (0 : EuclideanSpace ℝ (Fin n)) η₁₂ ⊆ W₁ :=
    (ball_subset_ball (min_le_left _ _)).trans hη₁_sub
  have hηV₂ : ∀ y : ↥(ball (0 : EuclideanSpace ℝ (Fin n)) η₁₂),
      (ψ ⟨y.1, hηW₁ y.2⟩ : EuclideanSpace ℝ (Fin n)) ∈ V₂ := by
    intro y
    have hy_lt : dist y.1 0 < η₁₂ := mem_ball.mp y.2
    have hdist : dist (⟨y.1, hηW₁ y.2⟩ : ↥W₁) ⟨0, h0W⟩ = dist y.1 0 := rfl
    exact hη₂_sub (mem_ball.mpr (hdist.trans_lt (lt_of_lt_of_le hy_lt (min_le_right _ _))))
  let β_toV₂ : C(↥(ball (0 : EuclideanSpace ℝ (Fin n)) η₁₂), ↥V₂) :=
    ⟨fun y ↦ ⟨(ψ ⟨y.1, hηW₁ y.2⟩ : EuclideanSpace ℝ (Fin n)), hηV₂ y⟩,
      Continuous.subtype_mk
        (continuous_subtype_val.comp
          (ψ.continuous.comp (Continuous.subtype_mk continuous_subtype_val fun y ↦ hηW₁ y.2)))
        hηV₂⟩
  let β_raw : C(↥(ball (0 : EuclideanSpace ℝ (Fin n)) η₁₂), EuclideanSpace ℝ (Fin n)) :=
    ⟨fun y ↦ (φ.symm (β_toV₂ y) : EuclideanSpace ℝ (Fin n)),
      continuous_subtype_val.comp (φ.symm.continuous.comp β_toV₂.continuous)⟩
  have hβ_zero : β_raw ⟨0, mem_ball_self hη₁₂_pos⟩ = 0 := by
    have hsubV : β_toV₂ ⟨0, mem_ball_self hη₁₂_pos⟩ = φ ⟨0, h0V⟩ :=
      Subtype.ext (hψ0.trans hφ0.symm)
    change (φ.symm (β_toV₂ ⟨0, mem_ball_self hη₁₂_pos⟩) : EuclideanSpace ℝ (Fin n)) = 0
    rw [hsubV, φ.symm_apply_apply]
  have hβ_open : IsOpen (β_raw ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) r₁) :=
    isOpen_ball.preimage β_raw.continuous
  obtain ⟨η₃, hη₃_pos, hη₃_sub⟩ :=
    Metric.isOpen_iff.mp hβ_open ⟨0, mem_ball_self hη₁₂_pos⟩
      (by simp [hβ_zero, hr₁])
  let ε := min η₁₂ η₃ / 2
  have hε : 0 < ε := half_pos (lt_min hη₁₂_pos hη₃_pos)
  have hε_lt_η₁₂ : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ε,
      y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) η₁₂ := by
    intro y hy
    refine mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hy) ?_)
    exact lt_of_lt_of_le (half_lt_self (lt_min hη₁₂_pos hη₃_pos)) (min_le_left _ _)
  have hε_in_r₁ : ∀ y : ↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) ε),
      β_raw ⟨y.1, hε_lt_η₁₂ y.1 y.2⟩ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁ := by
    intro y
    have hy_le : dist y.1 0 ≤ ε := mem_closedBall.mp y.2
    have hdist : dist (⟨y.1, hε_lt_η₁₂ y.1 y.2⟩ :
        ↥(ball (0 : EuclideanSpace ℝ (Fin n)) η₁₂)) ⟨0, mem_ball_self hη₁₂_pos⟩ = dist y.1 0 := rfl
    exact hη₃_sub (mem_ball.mpr (hdist.trans_lt (lt_of_le_of_lt hy_le
      (lt_of_lt_of_le (half_lt_self (lt_min hη₁₂_pos hη₃_pos)) (min_le_right _ _)))))
  let β : C(↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) ε),
      ↥(ball (0 : EuclideanSpace ℝ (Fin n)) r₁)) :=
    ⟨fun y ↦ ⟨β_raw ⟨y.1, hε_lt_η₁₂ y.1 y.2⟩, hε_in_r₁ y⟩,
      Continuous.subtype_mk
        (β_raw.continuous.comp
          (Continuous.subtype_mk continuous_subtype_val fun y ↦ hε_lt_η₁₂ y.1 y.2))
        hε_in_r₁⟩
  refine ⟨r₁, ε, α, β, hr₁, hε, hα_val, fun y ↦ ?_⟩
  have hφβ : α_toW₂ (β y) = ψ ⟨y.1, hηW₁ (hε_lt_η₁₂ y.1 y.2)⟩ := by
    apply Subtype.ext
    have hsub : (⟨(β y).1, hr₁V₁ (β y).2⟩ : ↥V₁) = φ.symm (β_toV₂ ⟨y.1, hε_lt_η₁₂ y.1 y.2⟩) :=
      Subtype.ext (show (β y).1 = (φ.symm (β_toV₂ ⟨y.1, hε_lt_η₁₂ y.1 y.2⟩) :
        EuclideanSpace ℝ (Fin n)) from rfl)
    change (φ ⟨(β y).1, hr₁V₁ (β y).2⟩ : EuclideanSpace ℝ (Fin n)) = _
    rw [hsub, φ.apply_symm_apply]
    rfl
  change (ψ.symm (α_toW₂ (β y)) : EuclideanSpace ℝ (Fin n)) = y.1
  rw [hφβ, ψ.symm_apply_apply]

private lemma exists_sphere_retract_sublevel {n m : ℕ} {f g₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    {U V₁ V₂ : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsNondegTopCriticalPointOn f U m z)
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (h0V : (0 : EuclideanSpace ℝ (Fin n)) ∈ V₁)
    (φ : ↥V₁ ≃ₜ ↥V₂) (hφ0 : (φ ⟨0, h0V⟩ : EuclideanSpace ℝ (Fin n)) = z)
    (hφf : ∀ p : ↥V₁, f (φ p) = f z + g₁ p) :
    ∃ r₁ : ℝ, 0 < r₁ ∧
      ∃ (ι : C(sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
          ↥{p : EuclideanSpace ℝ (Fin n) | p ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ∧ g₁ p < 0}))
        (ρ : C(↥{p : EuclideanSpace ℝ (Fin n) |
            p ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ∧ g₁ p < 0},
          sphere (0 : EuclideanSpace ℝ (Fin m)) 1)),
        ∀ u, ρ (ι u) = u := by
  obtain ⟨-, hm, W₁, W₂, h0W, ψ, hW₁, hW₂, -, -, hψ0, hψf⟩ := hcrit
  obtain ⟨r₁, ε, α, β, hr₁, hε, hα_val, hαβ⟩ :=
    exists_local_retract_pair hV₁ hV₂ h0V φ hφ0 hφf hW₁ hW₂ h0W ψ hψ0 hψf
  refine ⟨r₁, hr₁, ?_⟩
  have hemb_mem : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      euclideanSplitEquiv hm (WithLp.toLp 2 (ε • u.1, 0)) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin n)) ε := by
    intro u
    rw [mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
    have hsq : ‖WithLp.toLp 2 (ε • u.1, (0 : EuclideanSpace ℝ (Fin (n - m))))‖ ^ 2 = ε ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul,
        Real.norm_of_nonneg hε.le, norm_eq_of_mem_sphere u, mul_one, norm_zero,
        zero_pow two_ne_zero, add_zero]
    have hnorm : ‖WithLp.toLp 2 (ε • u.1, (0 : EuclideanSpace ℝ (Fin (n - m))))‖ = ε :=
      (sq_eq_sq₀ (norm_nonneg _) hε.le).mp hsq
    exact hnorm.le
  have hprod_cont : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
      (ε • u.1, (0 : EuclideanSpace ℝ (Fin (n - m)))) :=
    ((continuous_const : Continuous fun _ : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦ ε).smul
      continuous_subtype_val).prodMk continuous_const
  have hemb_cont : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
      euclideanSplitEquiv hm (WithLp.toLp 2 (ε • u.1, 0)) :=
    (euclideanSplitEquiv hm).continuous.comp
      ((WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin m))
        (EuclideanSpace ℝ (Fin (n - m)))).comp hprod_cont)
  let emb : C(sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      ↥(closedBall (0 : EuclideanSpace ℝ (Fin n)) ε)) :=
    ⟨fun u ↦ ⟨euclideanSplitEquiv hm (WithLp.toLp 2 (ε • u.1, 0)), hemb_mem u⟩,
      Continuous.subtype_mk hemb_cont hemb_mem⟩
  have hemb_neg : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin m)) 1, g₁ (β (emb u)).1 < 0 := by
    intro u
    rw [← hα_val (β (emb u)), hαβ (emb u)]
    change quadForm n m (euclideanSplitEquiv hm (WithLp.toLp 2 (ε • u.1, 0))) < 0
    rw [quadForm_euclideanSplitEquiv, norm_smul, Real.norm_of_nonneg hε.le,
      norm_eq_of_mem_sphere u, mul_one, norm_zero, zero_pow two_ne_zero, add_zero]
    linarith [sq_pos_of_pos hε]
  let Z := {p : EuclideanSpace ℝ (Fin n) |
    p ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ∧ g₁ p < 0}
  let ι : C(sphere (0 : EuclideanSpace ℝ (Fin m)) 1, ↥Z) :=
    ⟨fun u ↦ ⟨(β (emb u)).1, ⟨(β (emb u)).2, hemb_neg u⟩⟩,
      Continuous.subtype_mk
        (continuous_subtype_val.comp (β.continuous.comp emb.continuous))
        fun u ↦ ⟨(β (emb u)).2, hemb_neg u⟩⟩
  let proj₁ : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin m)) :=
    ⟨fun q ↦ ((euclideanSplitEquiv hm).symm q).fst,
      (WithLp.fstL 2 ℝ _ _).continuous.comp (euclideanSplitEquiv hm).symm.continuous⟩
  let w : C(↥Z, EuclideanSpace ℝ (Fin m)) :=
    proj₁.comp (α.comp ⟨fun x ↦ ⟨x.1, x.2.1⟩,
      Continuous.subtype_mk continuous_subtype_val fun x ↦ x.2.1⟩)
  have hw_ne : ∀ x : ↥Z, w x ≠ 0 := by
    intro x hwx
    have hq : quadForm n m (α ⟨x.1, x.2.1⟩) < 0 := by
      rw [hα_val]
      exact x.2.2
    rw [quadForm_eq_neg_norm_fst_sq_add_norm_snd_sq hm] at hq
    change -‖w x‖ ^ 2 + _ < 0 at hq
    rw [hwx, norm_zero, zero_pow two_ne_zero, neg_zero, zero_add] at hq
    exact (sq_nonneg _).not_gt hq
  let ρ : C(↥Z, sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    TauCeti.normalizeToSphere w w.continuous hw_ne
  refine ⟨ι, ρ, fun u ↦ ?_⟩
  apply Subtype.ext
  have hwι : w (ι u) = ε • u.1 := by
    have hα_eq : α ⟨(ι u).1, (ι u).2.1⟩ = (emb u).1 := hαβ (emb u)
    change ((euclideanSplitEquiv hm).symm (α ⟨(ι u).1, (ι u).2.1⟩)).fst = ε • u.1
    rw [hα_eq]
    change ((euclideanSplitEquiv hm).symm
      (euclideanSplitEquiv hm (WithLp.toLp 2 (ε • u.1, 0)))).fst = ε • u.1
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  change (TauCeti.normalizeToSphere w w.continuous hw_ne (ι u)).1 = u.1
  rw [TauCeti.coe_normalizeToSphere_apply, hwι, NormedSpace.normalize, norm_smul,
    Real.norm_of_nonneg hε.le, norm_eq_of_mem_sphere u, mul_one, smul_smul,
    inv_mul_cancel₀ hε.ne', one_smul]

private lemma not_retract_sphere_of_isZero_reducedHomology {m : ℕ} (hm : 1 ≤ m)
    {X : Type} [TopologicalSpace X]
    (ι : C(sphere (0 : EuclideanSpace ℝ (Fin m)) 1, X))
    (ρ : C(X, sphere (0 : EuclideanSpace ℝ (Fin m)) 1))
    (hιρ : ∀ u, ρ (ι u) = u)
    (hX : Limits.IsZero
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (m - 1)).obj
        (TopCat.of X))) :
    False := by
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let k := m - 1
  have hk : k + 1 = m := by omega
  let F := TauCeti.reducedSingularHomologyFunctor R k
  let S := sphere (0 : EuclideanSpace ℝ (Fin m)) 1
  let i_top : TopCat.of S ⟶ TopCat.of X := TopCat.ofHom ι
  let r_top : TopCat.of X ⟶ TopCat.of S := TopCat.ofHom ρ
  have hid : i_top ≫ r_top = 𝟙 (TopCat.of S) := TopCat.ext hιρ
  have hS0 : Limits.IsZero (F.obj (TopCat.of S)) := by
    rw [Limits.IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← hid,
      CategoryTheory.Functor.map_comp, hX.eq_of_tgt (F.map i_top) 0, Limits.zero_comp]
  let b : OrthonormalBasis (Fin (k + 1)) ℝ (EuclideanSpace ℝ (Fin m)) :=
    (EuclideanSpace.basisFun (Fin m) ℝ).reindex (finCongr hk.symm)
  have hR0 : Limits.IsZero R :=
    hS0.of_iso (TauCeti.reducedSingularHomologySphereIso R b).symm
  have : Subsingleton ℤ := ModuleCat.isZero_iff_subsingleton.mp hR0
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

private lemma exists_nonneg_ball_of_isNondegTopCriticalPointOn_zero {n : ℕ}
    {f g₁ : EuclideanSpace ℝ (Fin n) → ℝ} {U V₁ V₂ : Set (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n)} (hcrit : IsNondegTopCriticalPointOn f U 0 z)
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (h0V : (0 : EuclideanSpace ℝ (Fin n)) ∈ V₁)
    (φ : ↥V₁ ≃ₜ ↥V₂) (hφ0 : (φ ⟨0, h0V⟩ : EuclideanSpace ℝ (Fin n)) = z)
    (hφf : ∀ p : ↥V₁, f (φ p) = f z + g₁ p) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁, 0 ≤ g₁ p := by
  obtain ⟨-, -, W₁, W₂, h0W, ψ, hW₁, hW₂, -, -, hψ0, hψf⟩ := hcrit
  obtain ⟨r₁, -, α, -, hr₁, -, hα_val, -⟩ :=
    exists_local_retract_pair hV₁ hV₂ h0V φ hφ0 hφf hW₁ hW₂ h0W ψ hψ0 hψf
  refine ⟨r₁, hr₁, fun p hp ↦ ?_⟩
  have hq := hα_val ⟨p, hp⟩
  rw [quadForm_zero_index] at hq
  linarith [sq_nonneg ‖α ⟨p, hp⟩‖]

/-- No non-degenerate topological critical point of `f` on `U` of any index `m` can be a
topological regular point of `f` on `U`. -/
theorem IsNondegTopCriticalPointOn.not_isTopRegularPointOn {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n)} (hcrit : IsNondegTopCriticalPointOn f U m z) :
    ¬ IsTopRegularPointOn f U z := by
  rintro ⟨-, hn, V₁, V₂, h0V, φ, hV₁, hV₂, -, -, hφ0, hφf⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · obtain ⟨r₁, hr₁, hnonneg⟩ :=
      exists_nonneg_ball_of_isNondegTopCriticalPointOn_zero
        (g₁ := fun q : EuclideanSpace ℝ (Fin n) ↦ q ⟨0, hn⟩) hcrit hV₁ hV₂ h0V φ hφ0 hφf
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩
    let p : EuclideanSpace ℝ (Fin n) := (-(r₁ / 2)) • e₀
    have hp_ball : p ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁ := by
      have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 ⟨0, hn⟩
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (half_pos hr₁), he₀_norm, mul_one]
      exact half_lt_self hr₁
    have hp0 : p ⟨0, hn⟩ = -(r₁ / 2) := by
      simp [p, e₀, EuclideanSpace.basisFun_apply]
    have hge : 0 ≤ p ⟨0, hn⟩ := hnonneg p hp_ball
    linarith
  · obtain ⟨r₁, hr₁, ι, ρ, hιρ⟩ :=
      exists_sphere_retract_sublevel
        (g₁ := fun q : EuclideanSpace ℝ (Fin n) ↦ q ⟨0, hn⟩) hcrit hV₁ hV₂ h0V φ hφ0 hφf
    let X := {p : EuclideanSpace ℝ (Fin n) |
      p ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ∧ p ⟨0, hn⟩ < 0}
    have hX_conv : Convex ℝ X := by
      change Convex ℝ (ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ∩
        {p : EuclideanSpace ℝ (Fin n) | p ⟨0, hn⟩ < 0})
      refine (convex_ball (0 : EuclideanSpace ℝ (Fin n)) r₁).inter ?_
      intro p hp q hq a b ha hb hab
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        linarith
      · have hap : a * p ⟨0, hn⟩ < 0 := mul_neg_of_pos_of_neg ha_pos hp
        have hbq : b * q ⟨0, hn⟩ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hq.le
        linarith
    have u₀ : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
      ⟨EuclideanSpace.basisFun (Fin m) ℝ ⟨0, hm_pos⟩, by simp⟩
    have hX_ne : X.Nonempty := ⟨(ι u₀).1, (ι u₀).2⟩
    have : ContractibleSpace ↥X := hX_conv.contractibleSpace hX_ne
    exact not_retract_sphere_of_isZero_reducedHomology hm_pos ι ρ hιρ
      (TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace
        (ModuleCat.of ℤ ℤ) (TopCat.of ↥X) (m - 1))

/-- Every non-degenerate topological critical point of `f` on `U` is a topological critical point
of `f` on `U`. -/
theorem IsNondegTopCriticalPointOn.isTopCriticalPointOn {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n)} (hcrit : IsNondegTopCriticalPointOn f U m z) :
    IsTopCriticalPointOn f U z :=
  ⟨hcrit.1, hcrit.not_isTopRegularPointOn⟩

/-- No non-degenerate topological critical point of `f` of any index `m` is topologically
regular. -/
theorem IsNondegTopCriticalPoint.not_isTopRegularPoint {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsNondegTopCriticalPoint f m z) :
    ¬ IsTopRegularPoint f z :=
  IsNondegTopCriticalPointOn.not_isTopRegularPointOn hcrit

/-- Every non-degenerate topological critical point of `f` of index `m` is a topological critical
point of `f`. -/
theorem IsNondegTopCriticalPoint.isTopCriticalPoint {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsNondegTopCriticalPoint f m z) :
    IsTopCriticalPoint f z :=
  IsNondegTopCriticalPointOn.isTopCriticalPointOn hcrit

private abbrev quadFormSublevelSet (n m : ℕ) (r₁ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {p : EuclideanSpace ℝ (Fin n) |
    p ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ∧ quadForm n m p < 0}

private noncomputable def quadFormSublevelFstMap {n m : ℕ} (hm : m ≤ n) (r₁ : ℝ) :
    C(↥(quadFormSublevelSet n m r₁), EuclideanSpace ℝ (Fin m)) where
  toFun y := ((euclideanSplitEquiv hm).symm y.1).fst
  continuous_toFun :=
    ((WithLp.fstL 2 ℝ _ _).continuous.comp (euclideanSplitEquiv hm).symm.continuous).comp
      continuous_subtype_val

private lemma fst_ne_zero_of_mem_quadFormSublevelSet {n m : ℕ} (hm : m ≤ n) {r₁ : ℝ}
    (y : ↥(quadFormSublevelSet n m r₁)) :
    quadFormSublevelFstMap hm r₁ y ≠ 0 := by
  intro hy0
  change ((euclideanSplitEquiv hm).symm y.1).fst = 0 at hy0
  have hq := y.2.2
  rw [quadForm_eq_neg_norm_fst_sq_add_norm_snd_sq hm, hy0, norm_zero,
    zero_pow two_ne_zero, neg_zero, zero_add] at hq
  exact (sq_nonneg _).not_gt hq

private noncomputable def quadFormSublevelToSphere {n m : ℕ} (hm : m ≤ n) (r₁ : ℝ) :
    C(↥(quadFormSublevelSet n m r₁), sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
  TauCeti.normalizeToSphere (quadFormSublevelFstMap hm r₁)
    (quadFormSublevelFstMap hm r₁).continuous
    (fst_ne_zero_of_mem_quadFormSublevelSet hm)

private lemma coe_quadFormSublevelToSphere_apply {n m : ℕ} (hm : m ≤ n) {r₁ : ℝ}
    (y : ↥(quadFormSublevelSet n m r₁)) :
    (quadFormSublevelToSphere hm r₁ y : EuclideanSpace ℝ (Fin m)) =
      ‖((euclideanSplitEquiv hm).symm y.1).fst‖⁻¹ • ((euclideanSplitEquiv hm).symm y.1).fst := by
  rw [quadFormSublevelToSphere, TauCeti.coe_normalizeToSphere_apply, NormedSpace.normalize]
  rfl

private lemma mem_quadFormSublevelSet_fromSphere {n m : ℕ} (hm : m ≤ n) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (s : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    euclideanSplitEquiv hm (WithLp.toLp 2 ((r₁ / 2) • s.1, 0)) ∈ quadFormSublevelSet n m r₁ := by
  have hδ : 0 < r₁ / 2 := half_pos hr₁
  have hnorm_sq : ‖WithLp.toLp 2 ((r₁ / 2) • s.1, (0 : EuclideanSpace ℝ (Fin (n - m))))‖ ^ 2 =
      (r₁ / 2) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul,
      Real.norm_of_nonneg hδ.le, norm_eq_of_mem_sphere s, mul_one, norm_zero,
      zero_pow two_ne_zero, add_zero]
  have hnorm : ‖euclideanSplitEquiv hm (WithLp.toLp 2 ((r₁ / 2) • s.1, 0))‖ = r₁ / 2 := by
    rw [LinearIsometryEquiv.norm_map]
    exact (sq_eq_sq₀ (norm_nonneg _) hδ.le).mp hnorm_sq
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_zero_right, hnorm]
    exact half_lt_self hr₁
  · rw [quadForm_euclideanSplitEquiv, norm_smul, Real.norm_of_nonneg hδ.le,
      norm_eq_of_mem_sphere s, mul_one, norm_zero, zero_pow two_ne_zero, add_zero]
    linarith [sq_pos_of_pos hδ]

private noncomputable def quadFormSublevelFromSphere {n m : ℕ} (hm : m ≤ n) {r₁ : ℝ}
    (hr₁ : 0 < r₁) :
    C(sphere (0 : EuclideanSpace ℝ (Fin m)) 1, ↥(quadFormSublevelSet n m r₁)) where
  toFun s := ⟨euclideanSplitEquiv hm (WithLp.toLp 2 ((r₁ / 2) • s.1, 0)),
    mem_quadFormSublevelSet_fromSphere hm hr₁ s⟩
  continuous_toFun := by
    have hprod : Continuous fun s : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
        ((r₁ / 2) • s.1, (0 : EuclideanSpace ℝ (Fin (n - m)))) :=
      ((continuous_const : Continuous fun _ : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦ r₁ / 2).smul
        continuous_subtype_val).prodMk continuous_const
    exact Continuous.subtype_mk
      ((euclideanSplitEquiv hm).continuous.comp
        ((WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin m))
          (EuclideanSpace ℝ (Fin (n - m)))).comp hprod))
      (mem_quadFormSublevelSet_fromSphere hm hr₁)

private lemma quadFormSublevelToSphere_comp_fromSphere {n m : ℕ} (hm : m ≤ n) {r₁ : ℝ}
    (hr₁ : 0 < r₁) :
    (quadFormSublevelToSphere hm r₁).comp (quadFormSublevelFromSphere hm hr₁) =
      ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro s
  apply Subtype.ext
  have hδ : 0 < r₁ / 2 := half_pos hr₁
  have hfst : ((euclideanSplitEquiv hm).symm ((quadFormSublevelFromSphere hm hr₁ s).1)).fst =
      (r₁ / 2) • s.1 := by
    change ((euclideanSplitEquiv hm).symm
      (euclideanSplitEquiv hm (WithLp.toLp 2 ((r₁ / 2) • s.1, 0)))).fst = (r₁ / 2) • s.1
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  change (quadFormSublevelToSphere hm r₁ (quadFormSublevelFromSphere hm hr₁ s)).1 = s.1
  rw [coe_quadFormSublevelToSphere_apply, hfst, norm_smul,
    Real.norm_of_nonneg hδ.le, norm_eq_of_mem_sphere s, mul_one, smul_smul,
    inv_mul_cancel₀ hδ.ne', one_smul]

private lemma mem_quadFormSublevelSet_segment {n m : ℕ} (hm : m ≤ n) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (p : unitInterval × ↥(quadFormSublevelSet n m r₁)) :
    (1 - (p.1 : ℝ)) • (quadFormSublevelFromSphere hm hr₁ (quadFormSublevelToSphere hm r₁ p.2)).1 +
      (p.1 : ℝ) • p.2.1 ∈ quadFormSublevelSet n m r₁ := by
  let t := p.1
  let y := p.2
  let δ := r₁ / 2
  have hδ : 0 < δ := half_pos hr₁
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have hball : (1 - (t : ℝ)) •
      (quadFormSublevelFromSphere hm hr₁ (quadFormSublevelToSphere hm r₁ y)).1 +
      (t : ℝ) • y.1 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁ :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin n)) r₁)
      (quadFormSublevelFromSphere hm hr₁ (quadFormSublevelToSphere hm r₁ y)).2.1
      y.2.1 ht1 ht0 (by ring)
  refine ⟨hball, ?_⟩
  let u := ((euclideanSplitEquiv hm).symm y.1).fst
  let v := ((euclideanSplitEquiv hm).symm y.1).snd
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (fst_ne_zero_of_mem_quadFormSublevelSet hm y)
  have hvu_sq : ‖v‖ ^ 2 < ‖u‖ ^ 2 := by
    have hq := y.2.2
    rw [quadForm_eq_neg_norm_fst_sq_add_norm_snd_sq hm] at hq
    linarith
  have hvu : ‖v‖ < ‖u‖ := by
    nlinarith [norm_nonneg u, norm_nonneg v]
  have htoSphere_val : (quadFormSublevelToSphere hm r₁ y).1 = ‖u‖⁻¹ • u :=
    coe_quadFormSublevelToSphere_apply hm y
  have hfst_q0 : ((euclideanSplitEquiv hm).symm
      (quadFormSublevelFromSphere hm hr₁ (quadFormSublevelToSphere hm r₁ y)).1).fst =
      (δ * ‖u‖⁻¹) • u := by
    change ((euclideanSplitEquiv hm).symm
      (euclideanSplitEquiv hm
        (WithLp.toLp 2 (δ • (quadFormSublevelToSphere hm r₁ y).1, 0)))).fst = _
    rw [LinearIsometryEquiv.symm_apply_apply, WithLp.toLp_fst, htoSphere_val, smul_smul]
  have hsnd_q0 : ((euclideanSplitEquiv hm).symm
      (quadFormSublevelFromSphere hm hr₁ (quadFormSublevelToSphere hm r₁ y)).1).snd = 0 := by
    change ((euclideanSplitEquiv hm).symm
      (euclideanSplitEquiv hm
        (WithLp.toLp 2 (δ • (quadFormSublevelToSphere hm r₁ y).1, 0)))).snd = 0
    rw [LinearIsometryEquiv.symm_apply_apply, WithLp.toLp_snd]
  let zt := (1 - (t : ℝ)) •
    (quadFormSublevelFromSphere hm hr₁ (quadFormSublevelToSphere hm r₁ y)).1 + (t : ℝ) • y.1
  have hzt_fst : ((euclideanSplitEquiv hm).symm zt).fst =
      ((1 - (t : ℝ)) * (δ * ‖u‖⁻¹) + (t : ℝ)) • u := by
    simp only [zt, map_add, map_smul, WithLp.add_fst, WithLp.smul_fst, hfst_q0, smul_smul]
    rw [← add_smul]
  have hzt_snd : ((euclideanSplitEquiv hm).symm zt).snd = (t : ℝ) • v := by
    simp [zt, hsnd_q0, v]
  have hc_nonneg : 0 ≤ (1 - (t : ℝ)) * (δ * ‖u‖⁻¹) + (t : ℝ) := by positivity
  have hnorm_fst : ‖((euclideanSplitEquiv hm).symm zt).fst‖ =
      (1 - (t : ℝ)) * δ + (t : ℝ) * ‖u‖ := by
    rw [hzt_fst, norm_smul, Real.norm_of_nonneg hc_nonneg, add_mul, mul_assoc (1 - (t : ℝ)),
      mul_assoc δ ‖u‖⁻¹ ‖u‖, inv_mul_cancel₀ hu_pos.ne', mul_one]
  have hnorm_snd : ‖((euclideanSplitEquiv hm).symm zt).snd‖ = (t : ℝ) * ‖v‖ := by
    rw [hzt_snd, norm_smul, Real.norm_of_nonneg ht0]
  have hlt_norm : ‖((euclideanSplitEquiv hm).symm zt).snd‖ <
      ‖((euclideanSplitEquiv hm).symm zt).fst‖ := by
    rw [hnorm_snd, hnorm_fst]
    rcases eq_or_lt_of_le ht0 with htz | htp
    · rw [← htz]
      linarith
    · have hmul : (t : ℝ) * ‖v‖ < (t : ℝ) * ‖u‖ := mul_lt_mul_of_pos_left hvu htp
      have hterm : 0 ≤ (1 - (t : ℝ)) * δ := mul_nonneg ht1 hδ.le
      linarith
  rw [quadForm_eq_neg_norm_fst_sq_add_norm_snd_sq hm]
  nlinarith [norm_nonneg ((euclideanSplitEquiv hm).symm zt).snd,
    norm_nonneg ((euclideanSplitEquiv hm).symm zt).fst]

private noncomputable def quadFormSublevelLeftHomotopy {n m : ℕ} (hm : m ≤ n) {r₁ : ℝ}
    (hr₁ : 0 < r₁) :
    ContinuousMap.Homotopy
      ((quadFormSublevelFromSphere hm hr₁).comp (quadFormSublevelToSphere hm r₁))
      (ContinuousMap.id _) where
  toFun p :=
    ⟨(1 - (p.1 : ℝ)) • (quadFormSublevelFromSphere hm hr₁ (quadFormSublevelToSphere hm r₁ p.2)).1 +
        (p.1 : ℝ) • p.2.1,
      mem_quadFormSublevelSet_segment hm hr₁ p⟩
  continuous_toFun := by
    have h1 : Continuous fun p : unitInterval × ↥(quadFormSublevelSet n m r₁) ↦ 1 - (p.1 : ℝ) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous fun p : unitInterval × ↥(quadFormSublevelSet n m r₁) ↦
        (quadFormSublevelFromSphere hm hr₁ (quadFormSublevelToSphere hm r₁ p.2)).1 :=
      continuous_subtype_val.comp
        ((quadFormSublevelFromSphere hm hr₁).continuous.comp
          ((quadFormSublevelToSphere hm r₁).continuous.comp continuous_snd))
    have h3 : Continuous fun p : unitInterval × ↥(quadFormSublevelSet n m r₁) ↦ (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h4 : Continuous fun p : unitInterval × ↥(quadFormSublevelSet n m r₁) ↦ p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    exact Continuous.subtype_mk ((h1.smul h2).add (h3.smul h4))
      (mem_quadFormSublevelSet_segment hm hr₁)
  map_zero_left y := by
    ext
    simp
  map_one_left y := by
    ext
    simp

private noncomputable def quadFormSublevelHomotopyEquivSphere {n m : ℕ} (hm : m ≤ n)
    {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ContinuousMap.HomotopyEquiv
      ↥(quadFormSublevelSet n m r₁)
      (sphere (0 : EuclideanSpace ℝ (Fin m)) 1) where
  toFun := quadFormSublevelToSphere hm r₁
  invFun := quadFormSublevelFromSphere hm hr₁
  left_inv := ⟨quadFormSublevelLeftHomotopy hm hr₁⟩
  right_inv := by
    rw [quadFormSublevelToSphere_comp_fromSphere]

/-- Uniqueness of the topological Morse index on an open set `U`: if `z` is a non-degenerate
topological critical point of `f` on `U` of indices `m₁` and `m₂`, then `m₁ = m₂`. -/
theorem IsNondegTopCriticalPointOn.index_unique {n m₁ m₂ : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n)} (h₁ : IsNondegTopCriticalPointOn f U m₁ z)
    (h₂ : IsNondegTopCriticalPointOn f U m₂ z) :
    m₁ = m₂ := by
  have aux : ∀ {a b : ℕ}, a < b →
      IsNondegTopCriticalPointOn f U a z → IsNondegTopCriticalPointOn f U b z → False := by
    intro a b hab ha hb
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · obtain ⟨-, hb_le, V₁, V₂, h0V, φ, hV₁, hV₂, -, -, hφ0, hφf⟩ := hb
      obtain ⟨r₁, hr₁, hnonneg⟩ :=
        exists_nonneg_ball_of_isNondegTopCriticalPointOn_zero ha hV₁ hV₂ h0V φ hφ0 hφf
      let δ := r₁ / 2
      have hδ : 0 < δ := half_pos hr₁
      let u₀ : EuclideanSpace ℝ (Fin b) := EuclideanSpace.basisFun (Fin b) ℝ ⟨0, hab⟩
      have hu₀_norm : ‖u₀‖ = 1 := (EuclideanSpace.basisFun (Fin b) ℝ).orthonormal.1 ⟨0, hab⟩
      let p : EuclideanSpace ℝ (Fin n) := euclideanSplitEquiv hb_le (WithLp.toLp 2 (δ • u₀, 0))
      have hp_ball : p ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁ := by
        rw [mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
        have hsq : ‖WithLp.toLp 2 (δ • u₀, (0 : EuclideanSpace ℝ (Fin (n - b))))‖ ^ 2 = δ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul,
            Real.norm_of_nonneg hδ.le, hu₀_norm, mul_one, norm_zero,
            zero_pow two_ne_zero, add_zero]
        have hnorm : ‖WithLp.toLp 2 (δ • u₀, (0 : EuclideanSpace ℝ (Fin (n - b))))‖ = δ :=
          (sq_eq_sq₀ (norm_nonneg _) hδ.le).mp hsq
        rw [hnorm]
        exact half_lt_self hr₁
      have hge := hnonneg p hp_ball
      have hqp : quadForm n b p = -δ ^ 2 := by
        rw [quadForm_euclideanSplitEquiv, norm_smul, Real.norm_of_nonneg hδ.le,
          hu₀_norm, mul_one, norm_zero, zero_pow two_ne_zero, add_zero]
      linarith [sq_pos_of_pos hδ]
    · obtain ⟨-, ha_le, V₁, V₂, h0V, φ, hV₁, hV₂, -, -, hφ0, hφf⟩ := ha
      have hb_pos : 1 ≤ b := by omega
      obtain ⟨r₁, hr₁, ι, ρ, hιρ⟩ :=
        exists_sphere_retract_sublevel hb hV₁ hV₂ h0V φ hφ0 hφf
      let heq := quadFormSublevelHomotopyEquivSphere ha_le hr₁
      let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
      have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin a)) = (a - 1) + 1 := by
        rw [finrank_euclideanSpace_fin]
        omega
      have hS₁0 : Limits.IsZero
          ((TauCeti.reducedSingularHomologyFunctor R (b - 1)).obj
            (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin a)) 1))) :=
        TauCeti.isZero_reducedSingularHomologyFunctor_sphere_of_ne R hfinrank (by omega)
      have hY0 := hS₁0.of_iso (heq.reducedSingularHomologyIso R (b - 1))
      exact not_retract_sphere_of_isZero_reducedHomology hb_pos ι ρ hιρ hY0
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact False.elim (aux hlt h₁ h₂)
  · rfl
  · exact False.elim (aux hgt h₂ h₁)

/-- Uniqueness of the global topological Morse index: if `z` is a non-degenerate topological
critical point of `f` of indices `m₁` and `m₂`, then `m₁ = m₂`. -/
theorem IsNondegTopCriticalPoint.index_unique {n m₁ m₂ : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (h₁ : IsNondegTopCriticalPoint f m₁ z) (h₂ : IsNondegTopCriticalPoint f m₂ z) :
    m₁ = m₂ :=
  IsNondegTopCriticalPointOn.index_unique h₁ h₂

/-- A function `f` is continuous at every topological regular point on `U`. -/
theorem IsTopRegularPointOn.continuousAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}
    (h : IsTopRegularPointOn f U z) :
    ContinuousAt f z := by
  obtain ⟨-, hn, V₁, V₂, -, φ, -, hV₂, -, hzV₂, -, hfφ⟩ := h
  have hcont_sub : Continuous (V₂.domRestrict f) := by
    have heq : V₂.domRestrict f =
        fun q : ↥V₂ ↦ f z + (φ.symm q : EuclideanSpace ℝ (Fin n)) ⟨0, hn⟩ := by
      ext q
      have hq := hfφ (φ.symm q)
      rw [φ.apply_symm_apply] at hq
      exact hq
    rw [heq]
    have hcoord : Continuous fun p : EuclideanSpace ℝ (Fin n) ↦ p ⟨0, hn⟩ :=
      PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨0, hn⟩
    exact continuous_const.add (hcoord.comp (continuous_subtype_val.comp φ.symm.continuous))
  exact (continuousOn_iff_continuous_domRestrict.mpr hcont_sub).continuousAt (hV₂.mem_nhds hzV₂)

/-- A function `f` is continuous at every topological regular point. -/
theorem IsTopRegularPoint.continuousAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (h : IsTopRegularPoint f z) :
    ContinuousAt f z :=
  IsTopRegularPointOn.continuousAt h

/-- A function `f` is continuous at every non-degenerate topological critical point on `U`. -/
theorem IsNondegTopCriticalPointOn.continuousAt {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}
    (h : IsNondegTopCriticalPointOn f U m z) :
    ContinuousAt f z := by
  obtain ⟨-, -, V₁, V₂, -, φ, -, hV₂, -, hzV₂, -, hfφ⟩ := h
  have hcont_sub : Continuous (V₂.domRestrict f) := by
    have heq : V₂.domRestrict f =
        fun q : ↥V₂ ↦ f z + quadForm n m (φ.symm q) := by
      ext q
      have hq := hfφ (φ.symm q)
      rw [φ.apply_symm_apply] at hq
      exact hq
    rw [heq]
    exact continuous_const.add
      ((continuous_quadForm n m).comp (continuous_subtype_val.comp φ.symm.continuous))
  exact (continuousOn_iff_continuous_domRestrict.mpr hcont_sub).continuousAt (hV₂.mem_nhds hzV₂)

/-- A function `f` is continuous at every non-degenerate topological critical point. -/
theorem IsNondegTopCriticalPoint.continuousAt {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (h : IsNondegTopCriticalPoint f m z) :
    ContinuousAt f z :=
  IsNondegTopCriticalPointOn.continuousAt h

/-- Pointwise criterion for `IsTopMorseOn`: if `U` is open and every `z ∈ U` is either a
topological regular point of `f` on `U` or a non-degenerate topological critical point of `f` on `U`
of some index `m`, then `f` is continuous on `U` and `IsTopMorseOn f U` holds. -/
theorem isTopMorseOn_of_forall_regular_or_nondeg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (h : ∀ z ∈ U, IsTopRegularPointOn f U z ∨ ∃ m : ℕ, IsNondegTopCriticalPointOn f U m z) :
    IsTopMorseOn f U := by
  refine ⟨hU, fun z hz ↦ ?_, fun z hz hcrit ↦ (h z hz).resolve_left hcrit.2⟩
  rcases h z hz with hreg | ⟨m, hnd⟩
  · exact hreg.continuousAt.continuousWithinAt
  · exact hnd.continuousAt.continuousWithinAt

/-- Pointwise criterion for `IsTopMorse`: if every point `z ∈ ℝ^n` is either a topological regular
point of `f` or a non-degenerate topological critical point of `f` of some index `m`, then `f` is
automatically continuous and is a topological Morse function on `ℝ^n`. -/
theorem isTopMorse_of_forall_regular_or_nondeg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ z : EuclideanSpace ℝ (Fin n),
      IsTopRegularPoint f z ∨ ∃ m : ℕ, IsNondegTopCriticalPoint f m z) :
    IsTopMorse f :=
  isTopMorseOn_of_forall_regular_or_nondeg isOpen_univ fun z _ ↦ h z

/-- Every topological Morse function on `ℝ^n` is continuous. -/
theorem IsTopMorse.continuous {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsTopMorse f) :
    Continuous f :=
  continuousOn_univ.mp hf.2.1

/-- For a topological Morse function `f` on `ℝ^n`, every point is either topologically regular or a
non-degenerate topological critical point of some index `m`. -/
theorem IsTopMorse.regular_or_nondeg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsTopMorse f) (z : EuclideanSpace ℝ (Fin n)) :
    IsTopRegularPoint f z ∨ ∃ m : ℕ, IsNondegTopCriticalPoint f m z := by
  by_cases hreg : IsTopRegularPoint f z
  · exact Or.inl hreg
  · exact Or.inr (hf.2.2 z trivial ⟨trivial, hreg⟩)

end Papers.arxiv_2407_15578.TopologicalMorse
