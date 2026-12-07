module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cosmas Kravaris, "Lower Bounds for the
   Universal TSP on the Plane", arXiv:2412.16448, https://arxiv.org/abs/2412.16448, DOI:
   https://doi.org/10.1007/s00454-026-00850-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort

/-!
# Universal TSP on the Plane: Core Definitions, Dyadic Squares, and Backtracks

This module formalizes Section 1 and Section 2 of Cosmas Kravaris, *"Lower bounds for the
universal TSP on the plane"* (`main.tex`, `arXiv:2412.16448`):

1. **Metric-space TSP and order ratio (Section 1)**: `pathCost`, `orderCost`, `tsp`, and
   `orderRatio` on an arbitrary `[MetricSpace α]`, together with sublist monotonicity, tour
   upper bounds, positivity for sets of size at least two, and the upper bound
   `orderRatio le n ≤ n`.
2. **Unit square carrier and open-problem / external-theorem predicates (Sections 1–2)**:
   `UnitSquare` (`[0,1]^2 ⊂ EuclideanSpace ℝ (Fin 2)`), `BertsimasGrigniConjecture`, and
   `ErschlerMitrofanovOrderGap` (Erschler–Mitrofanov 2023 order-gap property).
3. **Dyadic squares and backtracks (Section 2)**: `DyadicSquare`, `Backtrack`, and
   `ContainsBacktrack`.

## Main declarations

- `Papers.arxiv_2412_16448.UnitSquare`: the Euclidean unit square `[0,1]^2`.
- `Papers.arxiv_2412_16448.pathCost`: Euclidean path length along a list of points.
- `Papers.arxiv_2412_16448.orderCost`: path cost of visiting a finite set in linear order.
- `Papers.arxiv_2412_16448.tsp`: shortest Hamiltonian path length over all permutations.
- `Papers.arxiv_2412_16448.orderRatio`: competitive ratio `OR_≤(n)`.
- `Papers.arxiv_2412_16448.BertsimasGrigniConjecture`: the `Ω(log n)` lower-bound conjecture.
- `Papers.arxiv_2412_16448.ErschlerMitrofanovOrderGap`: the order-gap dichotomy on `[0,1]^2`.
- `Papers.arxiv_2412_16448.DyadicSquare`: dyadic subsquare of `[0,1]^2` of scale `t`.
- `Papers.arxiv_2412_16448.Backtrack`: backtrack configuration `(p, L, σ, R₁, R₂)`.
- `Papers.arxiv_2412_16448.ContainsBacktrack`: containment of a scaled backtrack in a square.

## Source correspondence

- `main.tex`, Section 1 (lines 70–93, 111–114) and Section 2 (lines 204–275).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2412_16448

/-! ### Unit square carrier -/

/-- The Euclidean unit square `[0, 1]^2` inside `EuclideanSpace ℝ (Fin 2)`. -/
abbrev UnitSquare :=
  {p : EuclideanSpace ℝ (Fin 2) // p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1}

/-- Construct a point in `UnitSquare` from coordinates `x, y ∈ [0, 1]`. -/
@[expose] noncomputable def mkUnitSquare (x y : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) : UnitSquare :=
  ⟨!₂[x, y], by simp [hx, hy]⟩

@[simp]
theorem mkUnitSquare_coe_zero (x y : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (mkUnitSquare x y hx hy).1 0 = x := by
  simp [mkUnitSquare]

@[simp]
theorem mkUnitSquare_coe_one (x y : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (mkUnitSquare x y hx hy).1 1 = y := by
  simp [mkUnitSquare]

theorem unitSquare_zero_mem (p : UnitSquare) : p.1 0 ∈ Set.Icc (0 : ℝ) 1 :=
  p.2.1

theorem unitSquare_one_mem (p : UnitSquare) : p.1 1 ∈ Set.Icc (0 : ℝ) 1 :=
  p.2.2

theorem dist_unitSquare_eq (p q : UnitSquare) :
    dist p q = Real.sqrt ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2) := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

theorem dist_unitSquare_le_sqrt_two (p q : UnitSquare) : dist p q ≤ Real.sqrt 2 := by
  rw [dist_unitSquare_eq]
  apply Real.sqrt_le_sqrt
  have h0 : |p.1 0 - q.1 0| ≤ 1 := abs_sub_le_iff.mpr
    ⟨by linarith [p.2.1.2, q.2.1.1], by linarith [q.2.1.2, p.2.1.1]⟩
  have h1 : |p.1 1 - q.1 1| ≤ 1 := abs_sub_le_iff.mpr
    ⟨by linarith [p.2.2.2, q.2.2.1], by linarith [q.2.2.2, p.2.2.1]⟩
  have h0sq : (p.1 0 - q.1 0) ^ 2 ≤ 1 := by
    have : |p.1 0 - q.1 0| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
    rwa [sq_abs, one_pow] at this
  have h1sq : (p.1 1 - q.1 1) ^ 2 ≤ 1 := by
    have : |p.1 1 - q.1 1| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs, one_pow] at this
  linarith

theorem dist_unitSquare_le_two (p q : UnitSquare) : dist p q ≤ 2 := by
  calc
    dist p q ≤ Real.sqrt 2 := dist_unitSquare_le_sqrt_two p q
    _ ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
    _ = 2 := Real.sqrt_sq (by norm_num)

/-- Given any finite forbidden set `F` and any target point `x₀` in `UnitSquare`, for every
`k : ℕ` and `ε > 0` there exists a `k`-element finset `T` disjoint from `F` whose points all
lie within Euclidean distance `ε` of `x₀`. -/
theorem exists_disjoint_finset_near (F : Finset UnitSquare) (x₀ : UnitSquare)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset UnitSquare, T.card = k ∧ Disjoint T F ∧ ∀ y ∈ T, dist y x₀ ≤ ε := by
  induction k with
  | zero =>
    exact ⟨∅, rfl, Finset.disjoint_empty_left F, by simp⟩
  | succ k ih =>
    rcases ih with ⟨T, hcard, hdisj, hnear⟩
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    let f : ℕ → UnitSquare := fun m ↦
      let t : ℝ := δ / (m + 2 : ℝ)
      let x : ℝ := if x₀.1 0 ≤ 1 / 2 then x₀.1 0 + t else x₀.1 0 - t
      have ht_pos : 0 < t := div_pos hδ (by positivity)
      have ht_le : t ≤ 1 / 2 := by
        calc
          t ≤ δ / 2 := div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith)
          _ ≤ (1 / 2) / 2 := by gcongr; exact min_le_right _ _
          _ ≤ 1 / 2 := by norm_num
      have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp [x]
        split_ifs with hle
        · exact ⟨by linarith [x₀.2.1.1], by linarith⟩
        · exact ⟨by linarith, by linarith [x₀.2.1.2]⟩
      mkUnitSquare x (x₀.1 1) hx x₀.2.2
    have hf_inj : Function.Injective f := by
      intro m₁ m₂ hm
      have hcoord := congrArg (fun p : UnitSquare ↦ p.1 0) hm
      dsimp [f] at hcoord
      simp only [mkUnitSquare_coe_zero] at hcoord
      have ht_eq : δ / (m₁ + 2 : ℝ) = δ / (m₂ + 2 : ℝ) := by
        split_ifs at hcoord <;> linarith
      have hm_eq : (m₁ + 2 : ℝ) = (m₂ + 2 : ℝ) := by
        rw [div_eq_div_iff (by positivity) (by positivity)] at ht_eq
        exact mul_left_cancel₀ hδ.ne' ht_eq.symm
      exact Nat.cast_injective (by linarith : (m₁ : ℝ) = (m₂ : ℝ))
    have hinf : Set.Infinite (Set.range f) := Set.infinite_range_of_injective hf_inj
    rcases (hinf.sdiff (T ∪ F).finite_toSet).nonempty with ⟨y, ⟨m, rfl⟩, hy_not⟩
    rw [Finset.mem_coe, Finset.mem_union, not_or] at hy_not
    refine ⟨insert (f m) T, ?_, Finset.disjoint_insert_left.mpr ⟨hy_not.2, hdisj⟩, ?_⟩
    · rw [Finset.card_insert_of_notMem hy_not.1, hcard]
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzT
      · rw [dist_unitSquare_eq]
        dsimp [f]
        simp only [mkUnitSquare_coe_zero, mkUnitSquare_coe_one, sub_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        have hdiff : ((if x₀.1 0 ≤ 1 / 2 then x₀.1 0 + δ / (m + 2 : ℝ)
            else x₀.1 0 - δ / (m + 2 : ℝ)) - x₀.1 0) ^ 2 = (δ / (m + 2 : ℝ)) ^ 2 := by
          split_ifs <;> ring
        rw [hdiff, Real.sqrt_sq (by positivity)]
        calc
          δ / (m + 2 : ℝ) ≤ δ / 2 := div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith)
          _ ≤ δ := by linarith
          _ ≤ ε / 2 := min_le_left _ _
          _ ≤ ε := by linarith
      · exact hnear z hzT

/-! ### Path cost, order cost, TSP, and order ratio on a metric space -/

section MetricTSP

variable {α : Type*} [MetricSpace α]

/-- Total Euclidean length of the polygonal path visiting a list of points in order. -/
@[expose] def pathCost (L : List α) : ℝ :=
  (L.zipWith dist L.tail).sum

@[simp]
theorem pathCost_nil : pathCost ([] : List α) = 0 := rfl

@[simp]
theorem pathCost_singleton (x : α) : pathCost [x] = 0 := rfl

@[simp]
theorem pathCost_cons_cons (x y : α) (xs : List α) :
    pathCost (x :: y :: xs) = dist x y + pathCost (y :: xs) := rfl

theorem pathCost_nonneg (L : List α) : 0 ≤ pathCost L := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [pathCost_cons_cons]
      exact add_nonneg dist_nonneg ih

theorem pathCost_le_cons (a : α) (L : List α) : pathCost L ≤ pathCost (a :: L) := by
  cases L with
  | nil => simp
  | cons x xs =>
    rw [pathCost_cons_cons]
    exact le_add_of_nonneg_left dist_nonneg

theorem pathCost_cons_le_add (x y : α) (xs : List α) :
    pathCost (x :: xs) ≤ dist x y + pathCost (y :: xs) := by
  cases xs with
  | nil =>
    simp only [pathCost_singleton]
    linarith [dist_nonneg (x := x) (y := y)]
  | cons z zs =>
    rw [pathCost_cons_cons, pathCost_cons_cons]
    linarith [dist_triangle x y z]

/-- Deleting intermediate vertices from a path cannot increase its length. -/
theorem pathCost_sublist_le {L₁ L₂ : List α} (h : L₁.Sublist L₂) :
    pathCost L₁ ≤ pathCost L₂ := by
  induction L₂ generalizing L₁ with
  | nil =>
    cases h
    simp
  | cons y ys ih =>
    cases h with
    | cons _ h' => exact (ih h').trans (pathCost_le_cons y ys)
    | cons_cons _ h' =>
      rename_i l₁
      cases l₁ with
      | nil => simp [pathCost_nonneg]
      | cons x xs =>
        cases ys with
        | nil => simp at h'
        | cons z zs =>
          cases h' with
          | cons _ h'' =>
            calc
              pathCost (y :: x :: xs) ≤ dist y z + pathCost (z :: x :: xs) :=
                pathCost_cons_le_add y z (x :: xs)
              _ ≤ dist y z + pathCost (z :: zs) :=
                add_le_add_right (ih (L₁ := z :: x :: xs) (h''.cons_cons z)) _
              _ = pathCost (y :: z :: zs) := rfl
          | cons_cons _ h'' =>
            rw [pathCost_cons_cons, pathCost_cons_cons]
            exact add_le_add_right (ih (L₁ := x :: xs) (h''.cons_cons x)) _

/-- Cost of visiting the elements of a finite set `S` in increasing order under `≤`. -/
@[expose] def orderCost [LinearOrder α] (S : Finset α) : ℝ :=
  pathCost (S.sort (· ≤ ·))

theorem orderCost_nonneg [LinearOrder α] (S : Finset α) : 0 ≤ orderCost S :=
  pathCost_nonneg _

theorem orderCost_mono_subset [LinearOrder α] {S₀ S : Finset α} (h : S₀ ⊆ S) :
    orderCost S₀ ≤ orderCost S := by
  apply pathCost_sublist_le
  have hsub : ∀ x ∈ S₀.sort (· ≤ ·), x ∈ S.sort (· ≤ ·) := by
    intro x hx
    rw [Finset.mem_sort] at hx ⊢
    exact h hx
  have hnd : (S₀.sort (· ≤ ·)).Nodup := Finset.sort_nodup S₀ (· ≤ ·)
  have hperm : (S₀.sort (· ≤ ·)).Subperm (S.sort (· ≤ ·)) := by
    rw [List.subperm_ext_iff]
    intro x hx
    have hc1 : (S₀.sort (· ≤ ·)).count x ≤ 1 := List.nodup_iff_count_le_one.mp hnd x
    have hc2 : 1 ≤ (S.sort (· ≤ ·)).count x := List.one_le_count_iff.mpr (hsub x hx)
    omega
  exact List.sublist_of_subperm_of_pairwise hperm
    (Finset.pairwise_sort S₀ (· ≤ ·))
    (Finset.pairwise_sort S (· ≤ ·))

/-- Length of the shortest Hamiltonian path visiting all points of `S`. -/
@[expose] noncomputable def tsp (S : Finset α) : ℝ :=
  sInf {x : ℝ | ∃ σ : Fin S.card ≃ S, x = pathCost (List.ofFn fun i ↦ (σ i : α))}

private theorem tsp_set_nonempty (S : Finset α) :
    {x : ℝ | ∃ σ : Fin S.card ≃ S, x = pathCost (List.ofFn fun i ↦ (σ i : α))}.Nonempty := by
  let σ : Fin S.card ≃ S := (S.equivFin).symm
  exact ⟨pathCost (List.ofFn fun i ↦ (σ i : α)), σ, rfl⟩

private theorem tsp_set_bddBelow (S : Finset α) :
    BddBelow {x : ℝ | ∃ σ : Fin S.card ≃ S, x = pathCost (List.ofFn fun i ↦ (σ i : α))} := by
  refine ⟨0, ?_⟩
  rintro x ⟨σ, rfl⟩
  exact pathCost_nonneg _

theorem tsp_nonneg (S : Finset α) : 0 ≤ tsp S :=
  le_csInf (tsp_set_nonempty S) (by rintro x ⟨σ, rfl⟩; exact pathCost_nonneg _)

/-- Any `Nodup` list whose elements cover `S` yields a valid TSP tour upper bound. -/
theorem tsp_le_pathCost_of_nodup {S : Finset α} {L : List α}
    (hnodup : L.Nodup) (hcov : ∀ x ∈ S, x ∈ L) :
    tsp S ≤ pathCost L := by
  classical
  let L' : List α := L.filter (fun x ↦ decide (x ∈ S))
  have hsub : L'.Sublist L := List.filter_sublist
  have hnodup' : L'.Nodup := hnodup.sublist hsub
  have hmem' : ∀ x : α, x ∈ L' ↔ x ∈ S := by
    intro x
    simp only [L', List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcov x h, h⟩⟩
  have htoFinset : L'.toFinset = S := by
    ext x
    rw [List.mem_toFinset]
    exact hmem' x
  have hlen : L'.length = S.card := by
    rw [← htoFinset, List.toFinset_card_of_nodup hnodup']
  let σ : Fin S.card ≃ S :=
    { toFun := fun i ↦
        have hi : i.1 < L'.length := by omega
        ⟨L'[i.1], (hmem' _).mp (List.getElem_mem hi)⟩
      invFun := fun s ↦
        have hs : L'.idxOf s.1 < L'.length := List.idxOf_lt_length_iff.mpr ((hmem' s.1).mpr s.2)
        ⟨L'.idxOf s.1, by omega⟩
      left_inv := fun i ↦ by
        ext
        have hi : i.1 < L'.length := by omega
        exact List.Nodup.idxOf_getElem hnodup' i.1 hi
      right_inv := fun s ↦ by
        ext
        have hs : L'.idxOf s.1 < L'.length := List.idxOf_lt_length_iff.mpr ((hmem' s.1).mpr s.2)
        exact List.getElem_idxOf hs }
  have hofFn : (List.ofFn fun i : Fin S.card ↦ (σ i : α)) = L' := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi₁ hi₂
      simp [σ]
  calc
    tsp S ≤ pathCost (List.ofFn fun i ↦ (σ i : α)) :=
      csInf_le (tsp_set_bddBelow S) ⟨σ, rfl⟩
    _ = pathCost L' := by rw [hofFn]
    _ ≤ pathCost L := pathCost_sublist_le hsub

/-- Any walk `L` visiting every element of `S` (even with repetitions) bounds `tsp S` from above. -/
theorem tsp_le_pathCost {S : Finset α} {L : List α} (hcov : ∀ x ∈ S, x ∈ L) :
    tsp S ≤ pathCost L := by
  classical
  have hex : ∀ M : List α, ∃ M' : List α, M'.Sublist M ∧ M'.Nodup ∧ ∀ x, x ∈ M' ↔ x ∈ M := by
    intro M
    induction M with
    | nil => exact ⟨[], List.Sublist.slnil, List.nodup_nil, by simp⟩
    | cons a ms ih =>
      rcases ih with ⟨ms', hsub, hnd, hmem⟩
      by_cases ha : a ∈ ms'
      · refine ⟨ms', hsub.cons a, hnd, fun x ↦ ?_⟩
        simp only [List.mem_cons]
        constructor
        · intro hx; exact Or.inr ((hmem x).mp hx)
        · rintro (rfl | hx)
          · exact ha
          · exact (hmem x).mpr hx
      · refine ⟨a :: ms', hsub.cons_cons a, List.nodup_cons.mpr ⟨ha, hnd⟩, fun x ↦ ?_⟩
        simp [hmem x]
  rcases hex L with ⟨L', hsub, hnd, hmem⟩
  calc
    tsp S ≤ pathCost L' := tsp_le_pathCost_of_nodup hnd (fun x hx ↦ (hmem x).mpr (hcov x hx))
    _ ≤ pathCost L := pathCost_sublist_le hsub

private theorem dist_getElem_zero_one_le_pathCost (L : List α) (h : 1 < L.length) :
    dist L[0] L[1] ≤ pathCost L := by
  match L with
  | [] => simp at h
  | [_] => simp at h
  | a :: b :: xs =>
    rw [pathCost_cons_cons]
    exact le_add_of_nonneg_right (pathCost_nonneg _)

/-- Any finite subset of size at least `2` in a metric space has strictly positive TSP cost. -/
theorem tsp_pos_of_two_le_card {S : Finset α} (hcard : 2 ≤ S.card) : 0 < tsp S := by
  classical
  let img : Finset ℝ :=
    Finset.univ.image (fun σ : Fin S.card ≃ S ↦ pathCost (List.ofFn fun i ↦ (σ i : α)))
  have himg_ne : img.Nonempty := by
    rcases tsp_set_nonempty S with ⟨_, σ, rfl⟩
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ σ)⟩
  let m : ℝ := img.min' himg_ne
  have hm_le_tsp : m ≤ tsp S := by
    apply le_csInf (tsp_set_nonempty S)
    rintro x ⟨σ, rfl⟩
    exact Finset.min'_le img _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ))
  rcases Finset.mem_image.mp (Finset.min'_mem img himg_ne) with ⟨σ, _, hσ_eq⟩
  have h0 : 0 < S.card := by omega
  have h1 : 1 < S.card := by omega
  let i₀ : Fin S.card := ⟨0, h0⟩
  let i₁ : Fin S.card := ⟨1, h1⟩
  have hne : (σ i₀ : α) ≠ (σ i₁ : α) := by
    intro heq
    have : i₀ = i₁ := σ.injective (Subtype.ext heq)
    simp [i₀, i₁] at this
  let L := List.ofFn fun i : Fin S.card ↦ (σ i : α)
  have hlen : 1 < L.length := by simpa [L] using h1
  calc
    0 < dist (σ i₀ : α) (σ i₁ : α) := dist_pos.mpr hne
    _ = dist L[0] L[1] := by simp [L, i₀, i₁]
    _ ≤ pathCost L := dist_getElem_zero_one_le_pathCost L hlen
    _ = m := hσ_eq
    _ ≤ tsp S := hm_le_tsp

/-- Every pairwise distance inside `S` is bounded by `tsp S`. -/
theorem dist_le_tsp {S : Finset α} {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    dist x y ≤ tsp S := by
  classical
  rcases eq_or_ne x y with rfl | hne
  · simpa using tsp_nonneg S
  · have hsub : {x, y} ⊆ S := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
    have hpair : tsp {x, y} = dist x y := by
      apply le_antisymm
      · calc
          tsp {x, y} ≤ pathCost [x, y] := by
            apply tsp_le_pathCost
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> simp
          _ = dist x y := by simp
      · apply le_csInf (tsp_set_nonempty {x, y})
        rintro r ⟨σ, rfl⟩
        have hcard : ({x, y} : Finset α).card = 2 := Finset.card_pair hne
        have hlen : (List.ofFn fun i : Fin ({x, y} : Finset α).card ↦ (σ i : α)).length = 2 := by
          simpa using hcard
        match L : List.ofFn fun i : Fin ({x, y} : Finset α).card ↦ (σ i : α) with
        | [] => simp [L] at hlen
        | [_] => simp [L] at hlen
        | _ :: _ :: _ :: _ => simp [L] at hlen
        | [a, b] =>
          rw [pathCost_cons_cons, pathCost_singleton, add_zero]
          have ha : a ∈ ({x, y} : Finset α) := by
            have : a ∈ List.ofFn fun i ↦ (σ i : α) := by simp [L]
            rcases List.mem_ofFn.mp this with ⟨i, rfl⟩
            exact (σ i).2
          have hb : b ∈ ({x, y} : Finset α) := by
            have : b ∈ List.ofFn fun i ↦ (σ i : α) := by simp [L]
            rcases List.mem_ofFn.mp this with ⟨i, rfl⟩
            exact (σ i).2
          have hab : a ≠ b := by
            intro hab_eq
            have hnd : (List.ofFn fun i : Fin ({x, y} : Finset α).card ↦ (σ i : α)).Nodup :=
              List.nodup_ofFn.mpr (Subtype.coe_injective.comp σ.injective)
            rw [L, hab_eq] at hnd
            exact (List.nodup_cons.mp hnd).1 (List.mem_singleton.mpr rfl)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact le_rfl
          · exact (dist_comm _ _).le
          · exact absurd rfl hab
    calc
      dist x y = tsp {x, y} := hpair.symm
      _ ≤ tsp S := by
        apply le_csInf (tsp_set_nonempty S)
        rintro r ⟨σ, rfl⟩
        apply tsp_le_pathCost
        intro z hz
        rw [List.mem_ofFn]
        let sz : S := ⟨z, hsub hz⟩
        exact ⟨σ.symm sz, by simp [sz]⟩

/-- Path cost of a list of points in `S` is at most `L.length * tsp S`. -/
theorem pathCost_le_length_mul_tsp {S : Finset α} {L : List α} (hmem : ∀ x ∈ L, x ∈ S) :
    pathCost L ≤ (L.length : ℝ) * tsp S := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [pathCost_singleton, List.length_singleton, Nat.cast_one, one_mul]
      exact tsp_nonneg S
    | cons y ys =>
      rw [pathCost_cons_cons]
      have hx : x ∈ S := hmem x (List.mem_cons_self ..)
      have hy : y ∈ S := hmem y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have ih' := ih (fun z hz ↦ hmem z (List.mem_cons_of_mem _ hz))
      have hd : dist x y ≤ tsp S := dist_le_tsp hx hy
      have ht : 0 ≤ tsp S := tsp_nonneg S
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ih' ⊢
      calc
        dist x y + pathCost (y :: ys) ≤ tsp S + ((ys.length : ℝ) + 1) * tsp S :=
          add_le_add hd ih'
        _ = ((ys.length : ℝ) + 1 + 1) * tsp S := by ring

/-- For any finite set `S`, `orderCost S ≤ S.card * tsp S`. -/
theorem orderCost_le_card_mul_tsp [LinearOrder α] (S : Finset α) :
    orderCost S ≤ (S.card : ℝ) * tsp S := by
  unfold orderCost
  have h := pathCost_le_length_mul_tsp (S := S) (L := S.sort (· ≤ ·))
    (fun x hx ↦ (Finset.mem_sort (· ≤ ·)).mp hx)
  rwa [Finset.length_sort] at h

end MetricTSP

/-- The TSP competitive ratio (order ratio) `OR_≤(n)` of a linear order on `α`. -/
@[expose] noncomputable def orderRatio (α : Type*) [MetricSpace α] [LinearOrder α] (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ S : Finset α, S.card ≤ n ∧ r = orderCost S / tsp S}

theorem orderRatio_set_nonempty (α : Type*) [MetricSpace α] [LinearOrder α] (n : ℕ) :
    {r : ℝ | ∃ S : Finset α, S.card ≤ n ∧ r = orderCost S / tsp S}.Nonempty :=
  ⟨0, ∅, by simp, by simp [orderCost]⟩

theorem orderRatio_set_bddAbove (α : Type*) [MetricSpace α] [LinearOrder α] (n : ℕ) :
    BddAbove {r : ℝ | ∃ S : Finset α, S.card ≤ n ∧ r = orderCost S / tsp S} := by
  refine ⟨(n : ℝ), ?_⟩
  rintro r ⟨S, hcard, rfl⟩
  by_cases htsp : tsp S = 0
  · simp [htsp]
  · have htsp_pos : 0 < tsp S := lt_of_le_of_ne (tsp_nonneg S) (Ne.symm htsp)
    rw [div_le_iff₀ htsp_pos]
    calc
      orderCost S ≤ (S.card : ℝ) * tsp S := orderCost_le_card_mul_tsp S
      _ ≤ (n : ℝ) * tsp S := by gcongr

theorem orderRatio_nonneg (α : Type*) [MetricSpace α] [LinearOrder α] (n : ℕ) :
    0 ≤ orderRatio α n :=
  le_csSup (orderRatio_set_bddAbove α n) ⟨∅, by simp, by simp [orderCost]⟩

theorem div_le_orderRatio {α : Type*} [MetricSpace α] [LinearOrder α]
    {n : ℕ} {S : Finset α} (hcard : S.card ≤ n) :
    orderCost S / tsp S ≤ orderRatio α n :=
  le_csSup (orderRatio_set_bddAbove α n) ⟨S, hcard, rfl⟩

/-! ### Conjecture 1.1 and Erschler–Mitrofanov order-gap property -/

/-- **Conjecture 1.1 (Bertsimas–Grigni, 1989)**: for every linear order `≤` on the unit square
`[0, 1]^2`, `OR_≤(n) ≳ log n`. -/
@[expose] def BertsimasGrigniConjecture : Prop :=
  ∀ le : LinearOrder UnitSquare, ∃ C > (0 : ℝ), ∀ n : ℕ, 2 ≤ n →
    C * Real.log n ≤ @orderRatio UnitSquare inferInstance le n

/-- **Erschler–Mitrofanov order-gap property (2023)**: for a linear order `≤` on the doubling
metric space `[0, 1]^2`, either `OR_≤(n) = O(log n)` or `OR_≤(n) = Ω(n)` for all `n ≥ 2`.
Cited from Erschler and Mitrofanov (*Comment. Math. Helv.* **98** (2023), 217–260). -/
@[expose] def ErschlerMitrofanovOrderGap (le : LinearOrder UnitSquare) : Prop :=
  (∃ C > (0 : ℝ), ∀ n : ℕ, 2 ≤ n →
    @orderRatio UnitSquare inferInstance le n ≤ C * Real.log n) ∨
  (∃ c > (0 : ℝ), ∀ n : ℕ, 2 ≤ n →
    c * (n : ℝ) ≤ @orderRatio UnitSquare inferInstance le n)

/-! ### Dyadic squares and backtracks (Section 2) -/

/-- A dyadic subsquare of `[0, 1]^2` at scale `t`, indexed by grid coordinates
`(a, b) ∈ Fin (2^t) × Fin (2^t)`. -/
structure DyadicSquare (t : ℕ) where
  /-- Horizontal grid index in `{0, ..., 2^t - 1}`. -/
  a : Fin (2 ^ t)
  /-- Vertical grid index in `{0, ..., 2^t - 1}`. -/
  b : Fin (2 ^ t)
deriving DecidableEq

/-- Side length `2^(-t)` of a dyadic square at scale `t`. -/
@[expose] noncomputable def dyadicSide (t : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(t : ℤ))

theorem dyadicSide_pos (t : ℕ) : 0 < dyadicSide t := by
  unfold dyadicSide
  positivity

theorem dyadicSide_eq_inv_pow (t : ℕ) : dyadicSide t = 1 / (2 : ℝ) ^ t := by
  unfold dyadicSide
  rw [zpow_neg, zpow_natCast, one_div]

/-- Membership of a Euclidean point `x ∈ ℝ^2` in the closed dyadic square `Q` at scale `t`. -/
@[expose] def memDyadicSquareR {t : ℕ} (Q : DyadicSquare t) (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (Q.a.1 : ℝ) * dyadicSide t ≤ x 0 ∧ x 0 ≤ ((Q.a.1 : ℝ) + 1) * dyadicSide t ∧
  (Q.b.1 : ℝ) * dyadicSide t ≤ x 1 ∧ x 1 ≤ ((Q.b.1 : ℝ) + 1) * dyadicSide t

/-- Membership of a point `p ∈ [0, 1]^2` in the closed dyadic square `Q` at scale `t`. -/
@[expose] def memDyadicSquare {t : ℕ} (Q : DyadicSquare t) (p : UnitSquare) : Prop :=
  memDyadicSquareR Q p.1

/-- Membership in the `3×` concentric dilation `3Q` of a dyadic square `Q` of side `s = 2^(-t)`. -/
@[expose] def memThreeTimesDyadicSquare {t : ℕ} (Q : DyadicSquare t) (p : UnitSquare) : Prop :=
  ((Q.a.1 : ℝ) - 1) * dyadicSide t ≤ p.1 0 ∧ p.1 0 ≤ ((Q.a.1 : ℝ) + 2) * dyadicSide t ∧
  ((Q.b.1 : ℝ) - 1) * dyadicSide t ≤ p.1 1 ∧ p.1 1 ≤ ((Q.b.1 : ℝ) + 2) * dyadicSide t

theorem memThreeTimesDyadicSquare_of_mem {t : ℕ} {Q : DyadicSquare t} {p : UnitSquare}
    (hp : memDyadicSquare Q p) : memThreeTimesDyadicSquare Q p := by
  have hs : 0 < dyadicSide t := dyadicSide_pos t
  rcases hp with ⟨hx₁, hx₂, hy₁, hy₂⟩
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Angle `2π k / M` associated with index `k : ZMod M`. -/
@[expose] noncomputable def gridAngle (M : ℕ) (k : ZMod M) : ℝ :=
  2 * Real.pi * (k.val : ℝ) / (M : ℝ)

/-- Unit tangent vector `(cos θ, sin θ)` for angle `θ`. -/
@[expose] noncomputable def unitDir (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos θ, Real.sin θ]

/-- Unit normal vector `(-sin θ, cos θ)` for angle `θ`. -/
@[expose] noncomputable def unitNormal (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-Real.sin θ, Real.cos θ]

/-- Signed normal coordinate `⟪x, unitNormal θ⟫` of `x ∈ ℝ^2` relative to angle `θ`. -/
@[expose] noncomputable def normalCoord (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Real.sin θ * x 0 + Real.cos θ * x 1

/-- Signed tangent coordinate `⟪x, unitDir θ⟫` of `x ∈ ℝ^2` relative to angle `θ`. -/
@[expose] noncomputable def tangentCoord (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos θ * x 0 + Real.sin θ * x 1

/-- A **backtrack** `(p, L, σ, R₁, R₂)` of length `l > 0` and half-width `w > 0` with respect to a
linear order `le` on `UnitSquare` and `M` allowed slopes (Definition, `main.tex` lines 253–260).

Here `L` is the line `{x : normalCoord θ x = offset}` with `θ = gridAngle M angleIdx`,
`σ` is its `w`-neighborhood `{x : |normalCoord θ x - offset| ≤ w}`, `p` lies within distance
`< w / 2` of `L`, and `R₁, R₂ ⊂ [0, 1]^2` are full Euclidean rectangles of length `l` spanning the
`w`-strip `σ` on opposite sides of `p` along `L` (`gap₁ > 0` and `gap₂ > 0`) such that `p < q` for
all `q ∈ R₁ ∪ R₂`. -/
structure Backtrack (M : ℕ) (le : LinearOrder UnitSquare) (l w : ℝ) where
  /-- Base point `p ∈ [0, 1]^2` of the backtrack. -/
  p : UnitSquare
  /-- Slope index `k ∈ ZMod M` determining angle `2π k / M`. -/
  angleIdx : ZMod M
  /-- Normal offset `b` defining the line `normalCoord θ x = b`. -/
  offset : ℝ
  /-- `p` lies strictly within `w / 2` of the line `L`. -/
  p_near_line : |normalCoord (gridAngle M angleIdx) p.1 - offset| < w / 2
  /-- Positive tangent gap from `p` to the near edge of `R₁`. -/
  gap₁ : ℝ
  /-- Positive tangent gap from `p` to the near edge of `R₂`. -/
  gap₂ : ℝ
  gap₁_pos : 0 < gap₁
  gap₂_pos : 0 < gap₂
  /-- The full Euclidean rectangle `R₁` lies inside `[0, 1]^2`. -/
  rect₁_sub_unitSquare : ∀ x : EuclideanSpace ℝ (Fin 2),
    let θ := gridAngle M angleIdx
    tangentCoord θ x - tangentCoord θ p.1 ∈ Set.Icc gap₁ (gap₁ + l) ∧
      |normalCoord θ x - offset| ≤ w →
    x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1
  /-- The full Euclidean rectangle `R₂` lies inside `[0, 1]^2`. -/
  rect₂_sub_unitSquare : ∀ x : EuclideanSpace ℝ (Fin 2),
    let θ := gridAngle M angleIdx
    tangentCoord θ x - tangentCoord θ p.1 ∈ Set.Icc (-gap₂ - l) (-gap₂) ∧
      |normalCoord θ x - offset| ≤ w →
    x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1
  /-- Every point in `R₁ ∪ R₂` is strictly greater than `p` in `le`. -/
  backtrack_order : ∀ q : UnitSquare,
    let θ := gridAngle M angleIdx
    ((tangentCoord θ q.1 - tangentCoord θ p.1 ∈ Set.Icc gap₁ (gap₁ + l) ∨
        tangentCoord θ q.1 - tangentCoord θ p.1 ∈ Set.Icc (-gap₂ - l) (-gap₂)) ∧
      |normalCoord θ q.1 - offset| ≤ w) →
    @LT.lt UnitSquare le.toLT p q

/-- First Euclidean rectangular region `R₁ ⊂ ℝ^2` of a backtrack. -/
@[expose] noncomputable def Backtrack.rect₁R {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (bt : Backtrack M le l w) : Set (EuclideanSpace ℝ (Fin 2)) :=
  let θ := gridAngle M bt.angleIdx
  {x : EuclideanSpace ℝ (Fin 2) |
    tangentCoord θ x - tangentCoord θ bt.p.1 ∈ Set.Icc bt.gap₁ (bt.gap₁ + l) ∧
    |normalCoord θ x - bt.offset| ≤ w}

/-- Second Euclidean rectangular region `R₂ ⊂ ℝ^2` of a backtrack. -/
@[expose] noncomputable def Backtrack.rect₂R {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (bt : Backtrack M le l w) : Set (EuclideanSpace ℝ (Fin 2)) :=
  let θ := gridAngle M bt.angleIdx
  {x : EuclideanSpace ℝ (Fin 2) |
    tangentCoord θ x - tangentCoord θ bt.p.1 ∈ Set.Icc (-bt.gap₂ - l) (-bt.gap₂) ∧
    |normalCoord θ x - bt.offset| ≤ w}

/-- First rectangular region `R₁ ⊂ [0, 1]^2` of a backtrack. -/
@[expose] noncomputable def Backtrack.rect₁ {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (bt : Backtrack M le l w) : Set UnitSquare :=
  {q : UnitSquare | q.1 ∈ bt.rect₁R}

/-- Second rectangular region `R₂ ⊂ [0, 1]^2` of a backtrack. -/
@[expose] noncomputable def Backtrack.rect₂ {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (bt : Backtrack M le l w) : Set UnitSquare :=
  {q : UnitSquare | q.1 ∈ bt.rect₂R}

private theorem tangentCoord_linear_comb (θ a b : ℝ) :
    tangentCoord θ (a • unitDir θ + b • unitNormal θ) = a := by
  simp only [tangentCoord, unitDir, unitNormal, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  calc
    Real.cos θ * (a * Real.cos θ + b * -Real.sin θ) +
        Real.sin θ * (a * Real.sin θ + b * Real.cos θ)
      = a * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = a := by rw [Real.sin_sq_add_cos_sq, mul_one]

private theorem normalCoord_linear_comb (θ a b : ℝ) :
    normalCoord θ (a • unitDir θ + b • unitNormal θ) = b := by
  simp only [normalCoord, unitDir, unitNormal, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  calc
    -Real.sin θ * (a * Real.cos θ + b * -Real.sin θ) +
        Real.cos θ * (a * Real.sin θ + b * Real.cos θ)
      = b * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = b := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Every backtrack of nonneg length and width has nonempty first rectangle `R₁ ⊂ [0, 1]^2`. -/
theorem Backtrack.rect₁_nonempty {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (hl : 0 ≤ l) (hw : 0 ≤ w) (bt : Backtrack M le l w) : bt.rect₁.Nonempty := by
  let θ := gridAngle M bt.angleIdx
  let x : EuclideanSpace ℝ (Fin 2) :=
    (tangentCoord θ bt.p.1 + bt.gap₁) • unitDir θ + bt.offset • unitNormal θ
  have hx : x ∈ bt.rect₁R := by
    refine ⟨?_, ?_⟩
    · rw [tangentCoord_linear_comb]; exact ⟨by linarith, by linarith⟩
    · rw [normalCoord_linear_comb, sub_self, abs_zero]; exact hw
  exact ⟨⟨x, bt.rect₁_sub_unitSquare x hx⟩, hx⟩

/-- Every backtrack of nonneg length and width has nonempty second rectangle `R₂ ⊂ [0, 1]^2`. -/
theorem Backtrack.rect₂_nonempty {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (hl : 0 ≤ l) (hw : 0 ≤ w) (bt : Backtrack M le l w) : bt.rect₂.Nonempty := by
  let θ := gridAngle M bt.angleIdx
  let x : EuclideanSpace ℝ (Fin 2) :=
    (tangentCoord θ bt.p.1 - bt.gap₂) • unitDir θ + bt.offset • unitNormal θ
  have hx : x ∈ bt.rect₂R := by
    refine ⟨?_, ?_⟩
    · rw [tangentCoord_linear_comb]; exact ⟨by linarith, by linarith⟩
    · rw [normalCoord_linear_comb, sub_self, abs_zero]; exact hw
  exact ⟨⟨x, bt.rect₂_sub_unitSquare x hx⟩, hx⟩

/-- A dyadic square `Q` at scale `t` **contains a backtrack** of unscaled length `l` and width `w`
when there exists a backtrack of length `2^(-t) l` and width `2^(-t) w` whose base point `p` and
full Euclidean rectangles `R₁, R₂ ⊂ ℝ^2` all lie in `Q`. -/
@[expose] def ContainsBacktrack (M : ℕ) (le : LinearOrder UnitSquare) {t : ℕ}
    (Q : DyadicSquare t) (l w : ℝ) : Prop :=
  ∃ bt : Backtrack M le (dyadicSide t * l) (dyadicSide t * w),
    memDyadicSquare Q bt.p ∧
    (∀ x ∈ bt.rect₁R, memDyadicSquareR Q x) ∧
    (∀ x ∈ bt.rect₂R, memDyadicSquareR Q x)

/-- **Non-vacuity witness for `¬ ContainsBacktrack`**: the lexicographic linear order on
`UnitSquare` contains no backtrack of nonneg length `l` and positive width `w` in any dyadic
square `Q` (since opposite rays from `p` along any line move in opposite lexicographic
directions). -/
theorem exists_not_containsBacktrack (M : ℕ) {t : ℕ} (Q : DyadicSquare t)
    {l w : ℝ} (hl : 0 ≤ l) (hw : 0 < w) :
    ∃ le : LinearOrder UnitSquare, ¬ ContainsBacktrack M le Q l w := by
  let le : LinearOrder UnitSquare :=
    LinearOrder.lift' (fun p : UnitSquare ↦ toLex (p.1 0, p.1 1)) fun p q h ↦ by
      have h0 : p.1 0 = q.1 0 := congrArg (fun z : ℝ ×ₗ ℝ ↦ (ofLex z).1) h
      have h1 : p.1 1 = q.1 1 := congrArg (fun z : ℝ ×ₗ ℝ ↦ (ofLex z).2) h
      ext i; fin_cases i <;> assumption
  refine ⟨le, ?_⟩
  rintro ⟨bt, -, -, -⟩
  let θ := gridAngle M bt.angleIdx
  have hlt_side : 0 ≤ dyadicSide t * l := mul_nonneg (dyadicSide_pos t).le hl
  have hwt_pos : 0 < dyadicSide t * w := mul_pos (dyadicSide_pos t) hw
  have hnorm_p : |normalCoord θ bt.p.1 - bt.offset| ≤ dyadicSide t * w := by
    have := bt.p_near_line; linarith
  let x₁ : EuclideanSpace ℝ (Fin 2) := bt.p.1 + bt.gap₁ • unitDir θ
  let x₂ : EuclideanSpace ℝ (Fin 2) := bt.p.1 - bt.gap₂ • unitDir θ
  have htan_x₁ : tangentCoord θ x₁ - tangentCoord θ bt.p.1 = bt.gap₁ := by
    simp only [x₁, tangentCoord, unitDir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc
      Real.cos θ * (bt.p.1 0 + bt.gap₁ * Real.cos θ) +
          Real.sin θ * (bt.p.1 1 + bt.gap₁ * Real.sin θ) -
          (Real.cos θ * bt.p.1 0 + Real.sin θ * bt.p.1 1)
        = bt.gap₁ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = bt.gap₁ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hnorm_x₁ : normalCoord θ x₁ = normalCoord θ bt.p.1 := by
    simp only [x₁, normalCoord, unitDir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have htan_x₂ : tangentCoord θ x₂ - tangentCoord θ bt.p.1 = -bt.gap₂ := by
    simp only [x₂, tangentCoord, unitDir, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc
      Real.cos θ * (bt.p.1 0 - bt.gap₂ * Real.cos θ) +
          Real.sin θ * (bt.p.1 1 - bt.gap₂ * Real.sin θ) -
          (Real.cos θ * bt.p.1 0 + Real.sin θ * bt.p.1 1)
        = -bt.gap₂ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = -bt.gap₂ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hnorm_x₂ : normalCoord θ x₂ = normalCoord θ bt.p.1 := by
    simp only [x₂, normalCoord, unitDir, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hx₁ : x₁ ∈ bt.rect₁R :=
    ⟨by rw [htan_x₁]; exact ⟨by linarith, by linarith⟩, by rw [hnorm_x₁]; exact hnorm_p⟩
  have hx₂ : x₂ ∈ bt.rect₂R :=
    ⟨by rw [htan_x₂]; exact ⟨by linarith, by linarith⟩, by rw [hnorm_x₂]; exact hnorm_p⟩
  let q₁ : UnitSquare := ⟨x₁, bt.rect₁_sub_unitSquare x₁ hx₁⟩
  let q₂ : UnitSquare := ⟨x₂, bt.rect₂_sub_unitSquare x₂ hx₂⟩
  have hlt₁ : @LT.lt UnitSquare le.toLT bt.p q₁ :=
    bt.backtrack_order q₁ ⟨Or.inl hx₁.1, hx₁.2⟩
  have hlt₂ : @LT.lt UnitSquare le.toLT bt.p q₂ :=
    bt.backtrack_order q₂ ⟨Or.inr hx₂.1, hx₂.2⟩
  have hq₁0 : q₁.1 0 = bt.p.1 0 + bt.gap₁ * Real.cos θ := by
    simp [q₁, x₁, unitDir]
  have hq₁1 : q₁.1 1 = bt.p.1 1 + bt.gap₁ * Real.sin θ := by
    simp [q₁, x₁, unitDir]
  have hq₂0 : q₂.1 0 = bt.p.1 0 - bt.gap₂ * Real.cos θ := by
    simp [q₂, x₂, unitDir]
  have hq₂1 : q₂.1 1 = bt.p.1 1 - bt.gap₂ * Real.sin θ := by
    simp [q₂, x₂, unitDir]
  have hlex₁ : bt.p.1 0 < q₁.1 0 ∨ (bt.p.1 0 = q₁.1 0 ∧ bt.p.1 1 < q₁.1 1) := by
    have h : toLex (bt.p.1 0, bt.p.1 1) < toLex (q₁.1 0, q₁.1 1) := hlt₁
    exact Prod.Lex.lt_iff.mp h
  have hlex₂ : bt.p.1 0 < q₂.1 0 ∨ (bt.p.1 0 = q₂.1 0 ∧ bt.p.1 1 < q₂.1 1) := by
    have h : toLex (bt.p.1 0, bt.p.1 1) < toLex (q₂.1 0, q₂.1 1) := hlt₂
    exact Prod.Lex.lt_iff.mp h
  rcases lt_trichotomy (Real.cos θ) 0 with hcn | hcz | hcp
  · rcases hlex₁ with h | ⟨h, _⟩ <;> nlinarith [bt.gap₁_pos]
  · rw [hcz, mul_zero, add_zero] at hq₁0
    rw [hcz, mul_zero, sub_zero] at hq₂0
    rcases hlex₁ with h | ⟨_, h₁⟩
    · linarith
    · rcases hlex₂ with h | ⟨_, h₂⟩
      · linarith
      · have hsin_ne : Real.sin θ ≠ 0 := by
          intro hs; nlinarith [Real.sin_sq_add_cos_sq θ]
        rcases lt_or_gt_of_ne hsin_ne with hsn | hsp <;> nlinarith [bt.gap₁_pos, bt.gap₂_pos]
  · rcases hlex₂ with h | ⟨h, _⟩ <;> nlinarith [bt.gap₂_pos]

end Papers.arxiv_2412_16448
