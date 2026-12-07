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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_16448.Basic
import Papers.arxiv_2412_16448.CycleWalk
public import Papers.arxiv_2412_16448.SpiralChain

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort

/-!
# Universal TSP on the Plane: Zig-Zag Competitive Ratio and Case B Lower Bound

This module formalizes Section 5 of Cosmas Kravaris, *"Lower bounds for the universal TSP on the
plane"* (`main.tex`, lines 453–491):

1. **First zig-zag scenario (`zigzag_first_scenario`)**: when the radial-ray walk of a spiral
   chain alternates `m` times between a center ray and rays at cyclic distance `s^2 + 1`, the
   resulting `2m`-point set has `orderCost S ≥ m · s^2 / (2M)` and `tsp S ≤ 4`, giving
   competitive ratio `orderCost S / tsp S ≥ (1 / 1000) · s`.
2. **Second zig-zag scenario (`zigzag_second_scenario`)**: when the radial-ray walk visits a
   single ray `val` `m` times (`s ≤ 9m`) within a block of length `s^3`, pairing each visit with
   its immediate successor on `val ± 1` yields a `2m`-point set with
   `orderCost S ≥ m · (0.1 / M)` and `tsp S ≤ 12 / M`, giving competitive ratio
   `orderCost S / tsp S ≥ (1 / 2000) · s`.
3. **Case B lower bound (`caseB_lower_bound`)**: if some dyadic square `Q` of `[0, 1]^2` contains
   no backtrack of length `l` and width `w` (`0 < w < l ≤ 0.01 M^(-4)`, `M > 180^2`, `4 ∣ M`),
   homothety rescaling to `[0, 1]^2` produces a subset `S ⊆ [0, 1]^2` with
   `2 ≤ |S| ≤ 10 M^(2/3)` and competitive ratio `≥ (1 / 20000) max(M^(1/3), √|S|)`.

## Main declarations

- `Papers.arxiv_2412_16448.zigzag_first_scenario`: competitive ratio bound in Case 1.
- `Papers.arxiv_2412_16448.zigzag_second_scenario`: competitive ratio bound in Case 2.
- `Papers.arxiv_2412_16448.caseB_lower_bound`: full Case B lower bound on `[0, 1]^2`.

## Source correspondence

- `main.tex`, Section 5 (lines 453–491).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2412_16448

/-! ### Path-cost, order-cost, and three-ray TSP tour bounds -/

section PathHelpers

variable {α : Type*} [MetricSpace α]

private theorem pathCost_append_le {jump : ℝ} (hjump : 0 ≤ jump) :
    ∀ (L₁ L₂ : List α), (∀ a ∈ L₁, ∀ b ∈ L₂.head?, dist a b ≤ jump) →
      pathCost (L₁ ++ L₂) ≤ pathCost L₁ + jump + pathCost L₂
  | [], L₂, _ => by
    simp only [List.nil_append, pathCost_nil, zero_add]; linarith [pathCost_nonneg L₂]
  | [a], [], _ => by
    simp only [List.singleton_append, pathCost_singleton, pathCost_nil, add_zero]; linarith
  | [a], b :: bs, h => by
    simp only [List.singleton_append, pathCost_cons_cons, pathCost_singleton, zero_add]
    have hab : dist a b ≤ jump := h a (List.mem_singleton_self a) b (Option.mem_def.mpr rfl)
    linarith
  | a :: a' :: as, L₂, h => by
    have ih := pathCost_append_le hjump (a' :: as) L₂
      (fun x hx y hy ↦ h x (List.mem_cons_of_mem _ hx) y hy)
    rw [List.cons_append] at ih
    change pathCost ((a :: a' :: as) ++ L₂) ≤ pathCost (a :: a' :: as) + jump + pathCost L₂
    rw [List.cons_append, List.cons_append, pathCost_cons_cons, pathCost_cons_cons]; linarith

private theorem pathCost_ofFn :
    ∀ (n : ℕ) (f : Fin n → α),
      pathCost (List.ofFn f) =
        ∑ i : Fin (n - 1), dist (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩)
  | 0, _ => by simp
  | 1, _ => by simp
  | k + 2, f => by
    have hcons : List.ofFn f = f ⟨0, by omega⟩ :: f ⟨1, by omega⟩ ::
        List.ofFn (fun i : Fin k ↦ f ⟨i.1 + 2, by omega⟩) := by
      rw [List.ofFn_succ, List.ofFn_succ]; rfl
    have htail : f ⟨1, by omega⟩ :: List.ofFn (fun i : Fin k ↦ f ⟨i.1 + 2, by omega⟩) =
        List.ofFn (fun i : Fin (k + 1) ↦ f ⟨i.1 + 1, by omega⟩) := by
      rw [List.ofFn_succ]; rfl
    rw [hcons, pathCost_cons_cons, htail,
      pathCost_ofFn (k + 1) (fun i : Fin (k + 1) ↦ f ⟨i.1 + 1, by omega⟩)]
    exact (Fin.sum_univ_succ
      (fun i : Fin (k + 1) ↦ dist (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩))).symm

private theorem orderCost_image_of_strictMono [LinearOrder α] {n : ℕ} {g : Fin n → α}
    (hg : StrictMono g) :
    (Finset.univ.image g).card = n ∧
      @orderCost α _ ‹LinearOrder α› (Finset.univ.image g) = pathCost (List.ofFn g) := by
  have hinj : Function.Injective g := hg.injective
  have hcard : (Finset.univ.image g).card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  refine ⟨hcard, ?_⟩
  set S : Finset α := Finset.univ.image g
  set L : List α := List.ofFn g
  have hnd_L : L.Nodup := List.nodup_ofFn.mpr hinj
  have hpair_L : L.Pairwise (· ≤ ·) := List.pairwise_ofFn.mpr (fun _ _ hij ↦ (hg hij).le)
  have hsubperm : L.Subperm (S.sort (· ≤ ·)) := by
    rw [List.subperm_ext_iff]; intro x hx
    have hxS : x ∈ S := by
      rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact Finset.mem_image_of_mem g (Finset.mem_univ i)
    have hc1 : L.count x ≤ 1 := List.nodup_iff_count_le_one.mp hnd_L x
    have hc2 : 1 ≤ (S.sort (· ≤ ·)).count x :=
      List.one_le_count_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr hxS)
    omega
  have hsub : L.Sublist (S.sort (· ≤ ·)) :=
    List.sublist_of_subperm_of_pairwise hsubperm hpair_L (Finset.pairwise_sort S (· ≤ ·))
  have heq : L = S.sort (· ≤ ·) := hsub.eq_of_length (by simp [L, Finset.length_sort, hcard])
  change pathCost (S.sort (· ≤ ·)) = pathCost L; rw [← heq]

end PathHelpers

private theorem pathCost_map_eq {α β : Type*} [MetricSpace α] [MetricSpace β]
    (emb : α → β) (c : ℝ) (hdist : ∀ x y : α, dist (emb x) (emb y) = c * dist x y) :
    ∀ L : List α, pathCost (L.map emb) = c * pathCost L
  | [] => by simp
  | [_] => by simp
  | x :: y :: xs => by
    have ih := pathCost_map_eq emb c hdist (y :: xs)
    simp only [List.map_cons, pathCost_cons_cons, hdist] at ih ⊢
    rw [ih]; ring

private theorem orderCost_image_of_orderIso {α β : Type*} [MetricSpace α] [MetricSpace β]
    [leA : LinearOrder α] [leB : LinearOrder β] (emb : α → β)
    (hemb : ∀ x y : α, x ≤ y ↔ emb x ≤ emb y) (c : ℝ)
    (hdist : ∀ x y : α, dist (emb x) (emb y) = c * dist x y) (S : Finset α) :
    @orderCost β _ leB (S.image emb) = c * @orderCost α _ leA S := by
  have hinj : Function.Injective emb := fun x y h ↦
    le_antisymm ((hemb x y).mpr (by rw [h])) ((hemb y x).mpr (by rw [h]))
  set S' : Finset β := S.image emb
  set L : List α := S.sort (· ≤ ·)
  set L' : List β := L.map emb
  have hnd_L' : L'.Nodup := (Finset.sort_nodup S (· ≤ ·)).map hinj
  have hpair_L' : L'.Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]; exact (Finset.pairwise_sort S (· ≤ ·)).imp (fun h ↦ (hemb _ _).mp h)
  have hsubperm : L'.Subperm (S'.sort (· ≤ ·)) := by
    rw [List.subperm_ext_iff]; intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    have hxS' : emb x ∈ S' := Finset.mem_image_of_mem emb ((Finset.mem_sort (· ≤ ·)).mp hx)
    have hc1 : L'.count (emb x) ≤ 1 := List.nodup_iff_count_le_one.mp hnd_L' _
    have hc2 : 1 ≤ (S'.sort (· ≤ ·)).count (emb x) :=
      List.one_le_count_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr hxS')
    omega
  have hsub : L'.Sublist (S'.sort (· ≤ ·)) :=
    List.sublist_of_subperm_of_pairwise hsubperm hpair_L' (Finset.pairwise_sort S' (· ≤ ·))
  have hlen : L'.length = (S'.sort (· ≤ ·)).length := by
    simp only [L', L, List.length_map, Finset.length_sort]
    exact (Finset.card_image_of_injective S hinj).symm
  have heq : L' = S'.sort (· ≤ ·) := hsub.eq_of_length hlen
  change pathCost (S'.sort (· ≤ ·)) = c * pathCost L
  rw [← heq]; exact pathCost_map_eq emb c hdist L

private theorem tsp_image_of_similitude {α β : Type*} [MetricSpace α] [MetricSpace β]
    [DecidableEq β] (emb : α → β) (hinj : Function.Injective emb) {c : ℝ} (hc : 0 < c)
    (hdist : ∀ x y : α, dist (emb x) (emb y) = c * dist x y) (S : Finset α) :
    tsp (S.image emb) = c * tsp S := by
  set S' : Finset β := S.image emb
  have hcard : S'.card = S.card := Finset.card_image_of_injective S hinj
  let e : S ≃ S' :=
    { toFun := fun x ↦ ⟨emb x.1, Finset.mem_image_of_mem emb x.2⟩
      invFun := fun y ↦ ⟨Classical.choose (Finset.mem_image.mp y.2),
        (Classical.choose_spec (Finset.mem_image.mp y.2)).1⟩
      left_inv := fun x ↦ Subtype.ext (hinj (Classical.choose_spec
        (Finset.mem_image.mp (Finset.mem_image_of_mem emb x.2))).2)
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp y.2)).2 }
  let finEq : Fin S'.card ≃ Fin S.card := finCongr hcard
  apply le_antisymm
  · rw [← div_le_iff₀' hc]
    apply le_csInf
    · let σ₀ : Fin S.card ≃ S := S.equivFin.symm
      exact ⟨pathCost (List.ofFn fun i ↦ (σ₀ i : α)), σ₀, rfl⟩
    · rintro r ⟨σ, rfl⟩
      rw [div_le_iff₀' hc]
      let σ' : Fin S'.card ≃ S' := (finEq.trans σ).trans e
      have hlist : (List.ofFn fun i : Fin S'.card ↦ (σ' i : β)) =
          (List.ofFn fun j : Fin S.card ↦ (σ j : α)).map emb := by
        apply List.ext_getElem
        · simp [hcard]
        · intro i hi₁ hi₂; simp [σ', finEq, e]
      calc
        tsp S' ≤ pathCost (List.ofFn fun i : Fin S'.card ↦ (σ' i : β)) :=
          csInf_le ⟨0, by rintro x ⟨_, rfl⟩; exact pathCost_nonneg _⟩ ⟨σ', rfl⟩
        _ = pathCost ((List.ofFn fun j : Fin S.card ↦ (σ j : α)).map emb) := by rw [hlist]
        _ = c * pathCost (List.ofFn fun j : Fin S.card ↦ (σ j : α)) := pathCost_map_eq emb c hdist _
  · apply le_csInf
    · let σ₀' : Fin S'.card ≃ S' := S'.equivFin.symm
      exact ⟨pathCost (List.ofFn fun i ↦ (σ₀' i : β)), σ₀', rfl⟩
    · rintro r ⟨σ', rfl⟩
      let σ : Fin S.card ≃ S := (finEq.symm.trans σ').trans e.symm
      have hlist : (List.ofFn fun i : Fin S'.card ↦ (σ' i : β)) =
          (List.ofFn fun j : Fin S.card ↦ (σ j : α)).map emb := by
        apply List.ext_getElem
        · simp [hcard]
        · intro i hi₁ hi₂
          simp only [List.length_ofFn, List.length_map] at hi₁ hi₂
          simp only [List.getElem_ofFn, List.getElem_map]
          have h1 : (e (σ ⟨i, hi₂⟩) : β) = emb (σ ⟨i, hi₂⟩ : α) := rfl
          have h2 : e (σ ⟨i, hi₂⟩) = σ' ⟨i, hi₁⟩ := by simp [σ, finEq]
          rw [← h1, h2]
      calc
        c * tsp S ≤ c * pathCost (List.ofFn fun j : Fin S.card ↦ (σ j : α)) := by
          gcongr; exact csInf_le ⟨0, by rintro x ⟨_, rfl⟩; exact pathCost_nonneg _⟩ ⟨σ, rfl⟩
        _ = pathCost ((List.ofFn fun j : Fin S.card ↦ (σ j : α)).map emb) :=
          (pathCost_map_eq emb c hdist _).symm
        _ = pathCost (List.ofFn fun i : Fin S'.card ↦ (σ' i : β)) := by rw [← hlist]

private theorem gridAngle_def (M : ℕ) (k : ZMod M) :
    gridAngle M k = 2 * Real.pi * (k.val : ℝ) / (M : ℝ) := rfl
private theorem unitDir_def (θ : ℝ) : unitDir θ = !₂[Real.cos θ, Real.sin θ] := rfl
private theorem normalCoord_def (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    normalCoord θ x = -Real.sin θ * x 0 + Real.cos θ * x 1 := rfl
private theorem tangentCoord_def (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tangentCoord θ x = Real.cos θ * x 0 + Real.sin θ * x 1 := rfl

private theorem unitDir_norm (θ : ℝ) : ‖unitDir θ‖ = 1 := by
  rw [unitDir_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]

private theorem norm_sq_eq_tangent_add_normal (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (tangentCoord θ v) ^ 2 + (normalCoord θ v) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp only [tangentCoord_def, normalCoord_def, Real.norm_eq_abs, sq_abs]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * (Real.cos_sq_add_sin_sq θ).symm

private theorem dist_ray_points_le {θ : ℝ} {r₁ r₂ ε : ℝ} {x y : UnitSquare}
    (hx : ‖x.1 - (centerPoint + r₁ • unitDir θ)‖ ≤ ε)
    (hy : ‖y.1 - (centerPoint + r₂ • unitDir θ)‖ ≤ ε) :
    dist x y ≤ 2 * ε + |r₁ - r₂| := by
  let q₁ := centerPoint + r₁ • unitDir θ
  let q₂ := centerPoint + r₂ • unitDir θ
  have hq : ‖q₁ - q₂‖ = |r₁ - r₂| := by
    have hsub : q₁ - q₂ = (r₁ - r₂) • unitDir θ := by simp only [q₁, q₂]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, unitDir_norm, mul_one]
  rw [Subtype.dist_eq, dist_eq_norm]
  have ht1 : ‖x.1 - y.1‖ ≤ ‖x.1 - q₁‖ + ‖q₁ - y.1‖ := norm_sub_le_norm_sub_add_norm_sub x.1 q₁ y.1
  have ht2 : ‖q₁ - y.1‖ ≤ ‖q₁ - q₂‖ + ‖q₂ - y.1‖ := norm_sub_le_norm_sub_add_norm_sub q₁ q₂ y.1
  rw [norm_sub_rev q₂ y.1] at ht2; linarith

private theorem pathCost_ray_sorted_aux {r : UnitSquare → ℝ} {θ r_hi ε : ℝ} (hε : 0 ≤ ε)
    (x : UnitSquare) (xs : List UnitSquare)
    (hmem : ∀ z ∈ x :: xs, r z ≤ r_hi ∧ ‖z.1 - (centerPoint + r z • unitDir θ)‖ ≤ ε)
    (hpair : (x :: xs).Pairwise (fun a b ↦ r a ≤ r b)) :
    pathCost (x :: xs) + r x ≤ r_hi + 2 * ((x :: xs).length : ℝ) * ε := by
  induction xs generalizing x with
  | nil =>
    simp only [pathCost_singleton, zero_add, List.length_singleton, Nat.cast_one]
    have hx := hmem x (List.mem_singleton_self x)
    linarith
  | cons y ys ih =>
    rw [pathCost_cons_cons]
    have hx := hmem x (List.mem_cons_self ..)
    have hy := hmem y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hxy : r x ≤ r y := (List.pairwise_cons.mp hpair).1 y (List.mem_cons_self ..)
    have hdist : dist x y ≤ 2 * ε + (r y - r x) := by
      have h1 := dist_ray_points_le hx.2 hy.2
      rwa [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at h1
    have hih := ih y (fun z hz ↦ hmem z (List.mem_cons_of_mem _ hz))
      (List.pairwise_cons.mp hpair).2
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hih ⊢
    linarith

private theorem pathCost_ray_sorted_le {r : UnitSquare → ℝ} {θ r_lo r_hi ε : ℝ}
    (hr : r_lo ≤ r_hi) (hε : 0 ≤ ε) (L : List UnitSquare)
    (hmem : ∀ z ∈ L, r z ∈ Set.Icc r_lo r_hi ∧ ‖z.1 - (centerPoint + r z • unitDir θ)‖ ≤ ε)
    (hpair : L.Pairwise (fun a b ↦ r a ≤ r b)) :
    pathCost L ≤ (r_hi - r_lo) + 2 * (L.length : ℝ) * ε := by
  cases L with
  | nil =>
    simp only [pathCost_nil, List.length_nil, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    linarith
  | cons x xs =>
    have hx_lo : r_lo ≤ r x := (hmem x (List.mem_cons_self ..)).1.1
    have haux := pathCost_ray_sorted_aux hε x xs
      (fun z hz ↦ ⟨(hmem z hz).1.2, (hmem z hz).2⟩) hpair
    linarith

private theorem tsp_three_rays_le (S : Finset UnitSquare) (θ : Fin 3 → ℝ)
    {r_lo r_hi ε jump : ℝ} (hr : r_lo ≤ r_hi) (hε : 0 ≤ ε) (hjump : 0 ≤ jump)
    (hspec : ∀ x ∈ S, ∃ (k : Fin 3) (rad : ℝ),
      rad ∈ Set.Icc r_lo r_hi ∧ ‖x.1 - (centerPoint + rad • unitDir (θ k))‖ ≤ ε)
    (hjump₀₁ : ∀ x ∈ S, ∀ rad_x ∈ Set.Icc r_lo r_hi,
      ‖x.1 - (centerPoint + rad_x • unitDir (θ 0))‖ ≤ ε →
      ∀ y ∈ S, ∀ rad_y ∈ Set.Icc r_lo r_hi,
      ‖y.1 - (centerPoint + rad_y • unitDir (θ 1))‖ ≤ ε → dist x y ≤ jump)
    (hjump₁₂ : ∀ y ∈ S, ∀ rad_y ∈ Set.Icc r_lo r_hi,
      ‖y.1 - (centerPoint + rad_y • unitDir (θ 1))‖ ≤ ε →
      ∀ z ∈ S, ∀ rad_z ∈ Set.Icc r_lo r_hi,
      ‖z.1 - (centerPoint + rad_z • unitDir (θ 2))‖ ≤ ε → dist y z ≤ jump)
    (hjump₀₂ : ∀ x ∈ S, ∀ rad_x ∈ Set.Icc r_lo r_hi,
      ‖x.1 - (centerPoint + rad_x • unitDir (θ 0))‖ ≤ ε →
      ∀ z ∈ S, ∀ rad_z ∈ Set.Icc r_lo r_hi,
      ‖z.1 - (centerPoint + rad_z • unitDir (θ 2))‖ ≤ ε → dist x z ≤ 2 * jump) :
    tsp S ≤ 3 * (r_hi - r_lo) + 2 * (S.card : ℝ) * ε + 2 * jump := by
  classical
  let pickK : UnitSquare → Fin 3 := fun x ↦
    if hx : x ∈ S then Classical.choose (hspec x hx) else 0
  let pickR : UnitSquare → ℝ := fun x ↦
    if hx : x ∈ S then Classical.choose (Classical.choose_spec (hspec x hx)) else r_lo
  have hpick : ∀ x ∈ S, pickR x ∈ Set.Icc r_lo r_hi ∧
      ‖x.1 - (centerPoint + pickR x • unitDir (θ (pickK x)))‖ ≤ ε := by
    intro x hx
    simp only [pickK, pickR, hx, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hspec x hx))
  let sortRay : Fin 3 → List UnitSquare := fun k ↦
    let Sk := S.filter (fun x ↦ pickK x = k)
    let ek : Fin Sk.card ≃ Sk := Sk.equivFin.symm
    let σk := Tuple.sort (fun i : Fin Sk.card ↦ pickR (ek i))
    List.ofFn (fun i : Fin Sk.card ↦ (ek (σk i) : UnitSquare))
  have hsort_mem : ∀ (k : Fin 3) (x : UnitSquare), x ∈ sortRay k ↔ x ∈ S ∧ pickK x = k := by
    intro k x
    dsimp only [sortRay]
    rw [List.mem_ofFn]
    set Sk := S.filter (fun z ↦ pickK z = k)
    let ek : Fin Sk.card ≃ Sk := Sk.equivFin.symm
    let σk := Tuple.sort (fun i : Fin Sk.card ↦ pickR (ek i))
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.mem_filter.mp (ek (σk i)).2
    · intro hx
      let sx : Sk := ⟨x, Finset.mem_filter.mpr hx⟩
      refine ⟨σk.symm (ek.symm sx), ?_⟩
      change ((ek (σk (σk.symm (ek.symm sx))) : UnitSquare)) = x
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hsort_cost : ∀ k : Fin 3,
      pathCost (sortRay k) ≤ (r_hi - r_lo) + 2 * ((sortRay k).length : ℝ) * ε := by
    intro k
    apply pathCost_ray_sorted_le hr hε (sortRay k)
    · intro z hz
      obtain ⟨hzS, hzk⟩ := (hsort_mem k z).mp hz
      have hp := hpick z hzS
      rwa [hzk] at hp
    · dsimp only [sortRay]
      let Sk := {x ∈ S | pickK x = k}
      exact List.pairwise_ofFn.mpr (fun i j hij ↦
        Tuple.monotone_sort (fun r : Fin Sk.card ↦ pickR (Sk.equivFin.symm r)) hij.le)
  let L₀ := sortRay 0
  let L₁ := sortRay 1
  let L₂ := sortRay 2
  have hj₀₁ : ∀ a ∈ L₀, ∀ b ∈ L₁, dist a b ≤ jump := by
    intro a ha b hb
    obtain ⟨haS, ha0⟩ := (hsort_mem 0 a).mp ha
    obtain ⟨hbS, hb1⟩ := (hsort_mem 1 b).mp hb
    have hpa := hpick a haS; rw [ha0] at hpa
    have hpb := hpick b hbS; rw [hb1] at hpb
    exact hjump₀₁ a haS (pickR a) hpa.1 hpa.2 b hbS (pickR b) hpb.1 hpb.2
  have hj₁₂ : ∀ b ∈ L₁, ∀ c ∈ L₂, dist b c ≤ jump := by
    intro b hb c hc
    obtain ⟨hbS, hb1⟩ := (hsort_mem 1 b).mp hb
    obtain ⟨hcS, hc2⟩ := (hsort_mem 2 c).mp hc
    have hpb := hpick b hbS; rw [hb1] at hpb
    have hpc := hpick c hcS; rw [hc2] at hpc
    exact hjump₁₂ b hbS (pickR b) hpb.1 hpb.2 c hcS (pickR c) hpc.1 hpc.2
  have hj₀₂ : ∀ a ∈ L₀, ∀ c ∈ L₂, dist a c ≤ 2 * jump := by
    intro a ha c hc
    obtain ⟨haS, ha0⟩ := (hsort_mem 0 a).mp ha
    obtain ⟨hcS, hc2⟩ := (hsort_mem 2 c).mp hc
    have hpa := hpick a haS; rw [ha0] at hpa
    have hpc := hpick c hcS; rw [hc2] at hpc
    exact hjump₀₂ a haS (pickR a) hpa.1 hpa.2 c hcS (pickR c) hpc.1 hpc.2
  have hcov : ∀ x ∈ S, x ∈ L₀ ++ (L₁ ++ L₂) := by
    intro x hx
    simp only [List.mem_append, L₀, L₁, L₂, hsort_mem]
    match pickK x with
    | 0 => exact Or.inl ⟨hx, rfl⟩
    | 1 => exact Or.inr (Or.inl ⟨hx, rfl⟩)
    | 2 => exact Or.inr (Or.inr ⟨hx, rfl⟩)
  have hlen_sum : L₀.length + L₁.length + L₂.length = S.card := by
    simp only [L₀, L₁, L₂, sortRay, List.length_ofFn]
    set S₀ := S.filter (fun x ↦ pickK x = 0)
    set S₁ := S.filter (fun x ↦ pickK x = 1)
    set S₂ := S.filter (fun x ↦ pickK x = 2)
    have h12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr (fun _ _ h1 h2 ↦ by simp [h1] at h2)
    have h012 : Disjoint S₀ (S₁ ∪ S₂) := Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_filter.mpr (fun _ _ h0 h1 ↦ by simp [h0] at h1),
       Finset.disjoint_filter.mpr (fun _ _ h0 h2 ↦ by simp [h0] at h2)⟩
    have hunion : S₀ ∪ (S₁ ∪ S₂) = S := by
      ext x
      simp only [Finset.mem_union, S₀, S₁, S₂, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        match pickK x with
        | 0 => exact Or.inl ⟨hx, rfl⟩
        | 1 => exact Or.inr (Or.inl ⟨hx, rfl⟩)
        | 2 => exact Or.inr (Or.inr ⟨hx, rfl⟩)
    calc S₀.card + S₁.card + S₂.card = S₀.card + (S₁ ∪ S₂).card := by
          rw [Finset.card_union_of_disjoint h12, add_assoc]
      _ = (S₀ ∪ (S₁ ∪ S₂)).card := (Finset.card_union_of_disjoint h012).symm
      _ = S.card := by rw [hunion]
  have hlen_real : (L₀.length : ℝ) + (L₁.length : ℝ) + (L₂.length : ℝ) = (S.card : ℝ) := by
    exact_mod_cast hlen_sum
  have hc0 := hsort_cost 0
  have hc1 := hsort_cost 1
  have hc2 := hsort_cost 2
  have hε_sum : 2 * (L₀.length : ℝ) * ε + 2 * (L₁.length : ℝ) * ε + 2 * (L₂.length : ℝ) * ε =
      2 * (S.card : ℝ) * ε := by
    calc 2 * (L₀.length : ℝ) * ε + 2 * (L₁.length : ℝ) * ε + 2 * (L₂.length : ℝ) * ε
        = 2 * ((L₀.length : ℝ) + (L₁.length : ℝ) + (L₂.length : ℝ)) * ε := by ring
      _ = 2 * (S.card : ℝ) * ε := by rw [hlen_real]
  have hpath_le : pathCost (L₀ ++ (L₁ ++ L₂)) ≤
      3 * (r_hi - r_lo) + 2 * (S.card : ℝ) * ε + 2 * jump := by
    cases hL₁ : L₁ with
    | nil =>
      rw [List.nil_append]
      have h1 := pathCost_append_le (by linarith : 0 ≤ 2 * jump) L₀ L₂
        (fun a ha c hc ↦ hj₀₂ a ha c (List.mem_of_head? hc))
      have hL₁_0 : (L₁.length : ℝ) = 0 := by rw [hL₁]; simp
      dsimp only [L₀, L₁, L₂] at h1 hε_sum hL₁_0
      have h1_zero : 2 * ((sortRay 1).length : ℝ) * ε = 0 := by rw [hL₁_0]; ring
      linarith
    | cons b bs =>
      have h12_cost : pathCost ((b :: bs) ++ L₂) ≤ pathCost (b :: bs) + jump + pathCost L₂ :=
        pathCost_append_le hjump (b :: bs) L₂
          (fun x hx c hc ↦ hj₁₂ x (hL₁ ▸ hx) c (List.mem_of_head? hc))
      have h012_cost : pathCost (L₀ ++ ((b :: bs) ++ L₂)) ≤
          pathCost L₀ + jump + pathCost ((b :: bs) ++ L₂) :=
        pathCost_append_le hjump L₀ ((b :: bs) ++ L₂) (fun a ha z hz ↦ by
          simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hz
          subst hz
          exact hj₀₁ a ha b (hL₁ ▸ List.mem_cons_self ..))
      have hL₁_eq : (L₁.length : ℝ) = ((b :: bs).length : ℝ) := by rw [hL₁]
      rw [← hL₁] at h12_cost h012_cost ⊢
      dsimp only [L₀, L₁, L₂] at h12_cost h012_cost hε_sum hL₁_eq ⊢
      linarith
  exact le_trans (tsp_le_pathCost hcov) hpath_le

/-! ### Spiral chain geometry and alternating-pair order cost -/

private theorem spiralChainLength_bounds {M : ℕ} (hM : 180 ^ 2 < M) :
    M ^ 2 ≤ 51 * spiralChainLength M ∧
      (spiralChainLength M : ℝ) ≤ (M : ℝ) ^ 2 / 50 := by
  have hM2 : 50 * 50 ≤ M ^ 2 := by nlinarith
  have hdiv50 : 50 ≤ M ^ 2 / 50 := (Nat.le_div_iff_mul_le (by omega)).mpr hM2
  have hmod : M ^ 2 % 50 < 50 := Nat.mod_lt _ (by omega)
  have hdm : 50 * (M ^ 2 / 50) + M ^ 2 % 50 = M ^ 2 := Nat.div_add_mod _ _
  have h1 : M ^ 2 ≤ 51 * spiralChainLength M := by change M ^ 2 ≤ 51 * (M ^ 2 / 50); omega
  have h2 : 50 * spiralChainLength M ≤ M ^ 2 := by change 50 * (M ^ 2 / 50) ≤ M ^ 2; omega
  have h2_real : (50 : ℝ) * (spiralChainLength M : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast h2
  exact ⟨h1, by linarith⟩

private theorem chain_index_err_le {M : ℕ} (hM : 180 ^ 2 < M)
    {l : ℝ} (hl_pos : 0 < l) (hl : l ≤ (1 / 100 : ℝ) / (M : ℝ) ^ 4)
    (k : Fin (spiralChainLength M)) :
    2 * ((k.1 : ℝ) + 1) * l ≤ (1 / 2500 : ℝ) / (M : ℝ) ^ 2 := by
  have hk_le : ((k.1 + 1 : ℕ) : ℝ) ≤ (spiralChainLength M : ℝ) := by exact_mod_cast k.2
  push_cast at hk_le
  have hk_le' : (k.1 : ℝ) + 1 ≤ (M : ℝ) ^ 2 / 50 :=
    le_trans hk_le (spiralChainLength_bounds hM).2
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  calc 2 * ((k.1 : ℝ) + 1) * l ≤ 2 * ((M : ℝ) ^ 2 / 50) * ((1 / 100 : ℝ) / (M : ℝ) ^ 4) := by
        gcongr
    _ = (1 / 2500 : ℝ) / (M : ℝ) ^ 2 := by field_simp [hM_ne]; norm_num

private theorem chain_p_strictAnti {M : ℕ} {le : LinearOrder UnitSquare} {l : ℝ}
    (chain : SpiralChainData M le l) {a b : Fin (spiralChainLength M)} (hab : a < b) :
    @LT.lt UnitSquare le.toLT (chain.p b) (chain.p a) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (Fin.mk_lt_mk.mp hab)
  induction n generalizing b with
  | zero =>
    have hb : b = ⟨a.1 + 1, by omega⟩ := Fin.ext (by omega)
    rw [hb]; exact chain.p_decreasing ⟨a.1, by omega⟩
  | succ n ih =>
    have hb_lt : b.1 < spiralChainLength M := b.2
    let b' : Fin (spiralChainLength M) := ⟨a.1 + n + 1, by omega⟩
    have hb : b = ⟨a.1 + n + 2, by omega⟩ := Fin.ext (by omega)
    have h1 := ih (b := b') (Fin.mk_lt_mk.mpr (by omega)) rfl
    have h2 : @LT.lt UnitSquare le.toLT (chain.p b) (chain.p b') := by
      rw [hb]; exact chain.p_decreasing ⟨a.1 + n + 1, by omega⟩
    exact @lt_trans UnitSquare le.toPreorder _ _ _ h2 h1

private theorem zigzag_alternating_orderCost {M m : ℕ} {le : LinearOrder UnitSquare} {l δ : ℝ}
    (chain : SpiralChainData M le l)
    {p₁ p₂ : Fin m → Fin (spiralChainLength M)}
    (hp_lt : ∀ μ : Fin m, p₁ μ < p₂ μ)
    (hp_inter : ∀ μ : Fin (m - 1), p₂ ⟨μ.1, by omega⟩ < p₁ ⟨μ.1 + 1, by omega⟩)
    (hdist : ∀ μ : Fin m, δ ≤ dist (chain.p (p₁ μ)) (chain.p (p₂ μ))) :
    ∃ (f : Fin (2 * m) → Fin (spiralChainLength M)) (S : Finset UnitSquare),
      StrictAnti f ∧
      S = Finset.image (fun k ↦ chain.p (f k)) Finset.univ ∧
      S.card = 2 * m ∧
      (m : ℝ) * δ ≤ @orderCost UnitSquare _ le S ∧
      (∀ μ : Fin m, f ⟨2 * (m - 1 - μ.1), by omega⟩ = p₂ μ ∧
        f ⟨2 * (m - 1 - μ.1) + 1, by omega⟩ = p₁ μ) ∧
      (∀ k : Fin (2 * m),
        let rev := 2 * m - 1 - k.1
        f k = if rev % 2 = 1 then p₂ ⟨rev / 2, by omega⟩ else p₁ ⟨rev / 2, by omega⟩) := by
  let f : Fin (2 * m) → Fin (spiralChainLength M) := fun k ↦
    let rev := 2 * m - 1 - k.1
    if rev % 2 = 1 then p₂ ⟨rev / 2, by omega⟩ else p₁ ⟨rev / 2, by omega⟩
  have hf_anti : StrictAnti f := by
    intro k₁ k₂ hk
    have hk_lt : k₁.1 < k₂.1 := Fin.mk_lt_mk.mp hk
    set r₁ := 2 * m - 1 - k₁.1
    set r₂ := 2 * m - 1 - k₂.1
    have hr_lt : r₂ < r₁ := by omega
    by_cases hq : r₂ / 2 = r₁ / 2
    · have hμ : (⟨r₁ / 2, by omega⟩ : Fin m) = ⟨r₂ / 2, by omega⟩ := Fin.ext hq.symm
      have hfk₂ : f k₂ = p₁ ⟨r₂ / 2, by omega⟩ := by dsimp only [f]; split_ifs <;> [omega; rfl]
      have hfk₁ : f k₁ = p₂ ⟨r₁ / 2, by omega⟩ := by dsimp only [f]; split_ifs <;> [rfl; omega]
      rw [hfk₂, hfk₁, hμ]
      exact hp_lt ⟨r₂ / 2, by omega⟩
    · have hq_lt : r₂ / 2 < r₁ / 2 := by omega
      have hle_right : f k₂ ≤ p₂ ⟨r₂ / 2, by omega⟩ := by
        dsimp only [f]; split_ifs
        · exact le_rfl
        · exact (hp_lt ⟨r₂ / 2, by omega⟩).le
      have hle_left : p₁ ⟨r₁ / 2, by omega⟩ ≤ f k₁ := by
        dsimp only [f]; split_ifs
        · exact (hp_lt ⟨r₁ / 2, by omega⟩).le
        · exact le_rfl
      have hbridge : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), a < b →
          p₂ ⟨a, ha⟩ < p₁ ⟨b, hb⟩ := by
        intro a b ha hb hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
        induction d with
        | zero => exact hp_inter ⟨a, by omega⟩
        | succ d ih =>
          calc p₂ ⟨a, ha⟩ < p₁ ⟨a + d + 1, by omega⟩ := ih (by omega) (by omega)
            _ < p₂ ⟨a + d + 1, by omega⟩ := hp_lt _
            _ < p₁ ⟨a + d + 1 + 1, hb⟩ := hp_inter ⟨a + d + 1, by omega⟩
      exact lt_of_le_of_lt hle_right
        (lt_of_lt_of_le (hbridge (r₂ / 2) (r₁ / 2) (by omega) (by omega) hq_lt) hle_left)
  let g : Fin (2 * m) → UnitSquare := fun k ↦ chain.p (f k)
  have hg_mono : @StrictMono (Fin (2 * m)) UnitSquare _ le.toPreorder g :=
    fun _ _ hk ↦ chain_p_strictAnti chain (hf_anti hk)
  obtain ⟨hcard, horder_eq⟩ := @orderCost_image_of_strictMono UnitSquare _ le (2 * m) g hg_mono
  let S : Finset UnitSquare := @Finset.image _ _ le.toDecidableEq g Finset.univ
  have hf_pair : ∀ μ : Fin m, f ⟨2 * (m - 1 - μ.1), by omega⟩ = p₂ μ ∧
      f ⟨2 * (m - 1 - μ.1) + 1, by omega⟩ = p₁ μ := by
    intro μ
    refine ⟨?_, ?_⟩
    · dsimp only [f]
      have hm1 : (2 * m - 1 - 2 * (m - 1 - μ.1)) % 2 = 1 := by omega
      have hd1 : (⟨(2 * m - 1 - 2 * (m - 1 - μ.1)) / 2, by omega⟩ : Fin m) = μ :=
        Fin.ext (by dsimp only; omega)
      simp [hm1, hd1]
    · dsimp only [f]
      have hm2 : (2 * m - 1 - (2 * (m - 1 - μ.1) + 1)) % 2 = 0 := by omega
      have hd2 : (⟨(2 * m - 1 - (2 * (m - 1 - μ.1) + 1)) / 2, by omega⟩ : Fin m) = μ :=
        Fin.ext (by dsimp only; omega)
      simp [hm2, hd2]
  have horder_ge : (m : ℝ) * δ ≤ @orderCost UnitSquare _ le S := by
    dsimp only [S]
    rw [horder_eq, pathCost_ofFn]
    let emb : Fin m ↪ Fin (2 * m - 1) :=
      { toFun := fun μ ↦ ⟨2 * (m - 1 - μ.1), by omega⟩
        inj' := fun μ₁ μ₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega) }
    have hsum_ge : ∑ μ : Fin m, δ ≤
        ∑ i ∈ (Finset.univ : Finset (Fin (2 * m - 1))),
          dist (g ⟨i.1, by omega⟩) (g ⟨i.1 + 1, by omega⟩) := by
      calc
        ∑ μ : Fin m, δ ≤
            ∑ μ : Fin m, dist (g ⟨(emb μ).1, by omega⟩) (g ⟨(emb μ).1 + 1, by omega⟩) := by
          refine Finset.sum_le_sum (fun μ _ ↦ ?_)
          change δ ≤ dist (chain.p (f ⟨2 * (m - 1 - μ.1), by omega⟩))
            (chain.p (f ⟨2 * (m - 1 - μ.1) + 1, by omega⟩))
          rw [(hf_pair μ).1, (hf_pair μ).2, dist_comm]
          exact hdist μ
        _ = ∑ i ∈ Finset.univ.map emb, dist (g ⟨i.1, by omega⟩) (g ⟨i.1 + 1, by omega⟩) :=
          (Finset.sum_map Finset.univ emb
            (fun i : Fin (2 * m - 1) ↦ dist (g ⟨i.1, by omega⟩) (g ⟨i.1 + 1, by omega⟩))).symm
        _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin (2 * m - 1))),
              dist (g ⟨i.1, by omega⟩) (g ⟨i.1 + 1, by omega⟩) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ dist_nonneg)
    simpa using hsum_ge
  exact ⟨f, S, hf_anti, by dsimp only [S]; rw [Subsingleton.elim le.toDecidableEq _],
    hcard, horder_ge, hf_pair, fun _ ↦ rfl⟩

private theorem gridAngle_add_trig {M : ℕ} (hM : 0 < M) (a b : ZMod M) :
    Real.cos (gridAngle M (a + b)) = Real.cos (gridAngle M a + gridAngle M b) ∧
    Real.sin (gridAngle M (a + b)) = Real.sin (gridAngle M a + gridAngle M b) := by
  have : NeZero M := ⟨Nat.ne_of_gt hM⟩
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hval : (a + b).val = a.val + b.val ∨ (a + b).val + M = a.val + b.val := by
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    by_cases hlt : a.val + b.val < M
    · left; rw [ZMod.val_add, Nat.mod_eq_of_lt hlt]
    · right; rw [ZMod.val_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rcases hval with h1 | h2
  · have hang : gridAngle M (a + b) = gridAngle M a + gridAngle M b := by
      simp only [gridAngle_def, h1, Nat.cast_add]; field_simp [hM_ne]
    rw [hang]; exact ⟨rfl, rfl⟩
  · have hcast : ((a + b).val : ℝ) + (M : ℝ) = (a.val : ℝ) + (b.val : ℝ) := by exact_mod_cast h2
    have hang : gridAngle M (a + b) = gridAngle M a + gridAngle M b - 2 * Real.pi := by
      simp only [gridAngle_def]
      have hsub : ((a + b).val : ℝ) = (a.val : ℝ) + (b.val : ℝ) - (M : ℝ) := by linarith
      rw [hsub]; field_simp [hM_ne]
    rw [hang, Real.cos_sub_two_pi, Real.sin_sub_two_pi]; exact ⟨rfl, rfl⟩

private theorem normalCoord_unitDir_add_or_sub {M : ℕ} (hM : 0 < M) (c d : ZMod M) :
    |normalCoord (gridAngle M c) (unitDir (gridAngle M (c + d)))| =
      |Real.sin (gridAngle M d)| ∧
    |normalCoord (gridAngle M c) (unitDir (gridAngle M (c - d)))| =
      |Real.sin (gridAngle M d)| := by
  have hcs := Real.sin_sq_add_cos_sq (gridAngle M c)
  have hcs' := Real.sin_sq_add_cos_sq (gridAngle M (c - d))
  obtain ⟨hc1, hs1⟩ := gridAngle_add_trig hM c d
  have hadd : normalCoord (gridAngle M c) (unitDir (gridAngle M (c + d))) =
      Real.sin (gridAngle M d) := by
    simp only [normalCoord_def, unitDir_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      hc1, hs1, Real.cos_add, Real.sin_add]
    linear_combination Real.sin (gridAngle M d) * hcs
  obtain ⟨hc2, hs2⟩ := gridAngle_add_trig hM (c - d) d
  rw [sub_add_cancel] at hc2 hs2
  have hsub : normalCoord (gridAngle M c) (unitDir (gridAngle M (c - d))) =
      -Real.sin (gridAngle M d) := by
    simp only [normalCoord_def, unitDir_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      hc2, hs2, Real.cos_add, Real.sin_add]
    linear_combination -Real.sin (gridAngle M d) * hcs'
  exact ⟨by rw [hadd], by rw [hsub, abs_neg]⟩

private theorem sin_gridAngle_ge {M d : ℕ} (hM : 180 ^ 2 < M) (hd1 : 1 ≤ d) (hdM : d ≤ M / 49) :
    (3 : ℝ) * (d : ℝ) / (M : ℝ) ≤ Real.sin (gridAngle M d) := by
  have : NeZero M := ⟨by omega⟩
  have hval : ((d : ℕ) : ZMod M).val = d := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  set x : ℝ := gridAngle M d
  have hx_eq : x = 2 * Real.pi * (d : ℝ) / (M : ℝ) := by simp only [x, gridAngle_def, hval]
  have hd_real : (49 : ℝ) * (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 49 * d ≤ M)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hx_pos : 0 < x := by
    rw [hx_eq]; have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have := Real.pi_pos; positivity
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hx_le : x ≤ 1 / 7 := by rw [hx_eq, div_le_div_iff₀ hM_pos (by norm_num)]; nlinarith
  have hsin_gt : x - x ^ 3 / 6 < Real.sin x := Real.sin_gt_sub_cube hx_pos
  have hx_cube : x ^ 3 ≤ x := by nlinarith [show x ^ 2 ≤ 1 by nlinarith]
  have hpi_ge : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hlin : (3 : ℝ) * (d : ℝ) / (M : ℝ) ≤ (3 / 4 : ℝ) * x := by
    rw [hx_eq, div_le_iff₀ hM_pos, mul_assoc, div_mul_cancel₀ _ hM_pos.ne']; nlinarith
  linarith

private theorem dist_ray_sep_ge {M s : ℕ} (hM : 180 ^ 2 < M) (hs1 : 1 ≤ s) (hs3 : s ^ 3 ≤ M / 50)
    {le : LinearOrder UnitSquare} {l : ℝ} (hl_pos : 0 < l)
    (hl : l ≤ (1 / 100 : ℝ) / (M : ℝ) ^ 4)
    (chain : SpiralChainData M le l)
    {i j : Fin (spiralChainLength M)} {center : ZMod M}
    (hi : chain.rayIdx i = center)
    (hj : chain.rayIdx j = center + ((s ^ 2 + 1 : ℕ) : ZMod M) ∨
          chain.rayIdx j = center - ((s ^ 2 + 1 : ℕ) : ZMod M)) :
    (s ^ 2 : ℝ) / (2 * (M : ℝ)) ≤ dist (chain.p i) (chain.p j) := by
  obtain ⟨r₁, _, _, hclose₁⟩ := chain.ray_close i
  obtain ⟨r₂, hr₂_lo, _, hclose₂⟩ := chain.ray_close j
  rw [hi] at hclose₁
  let θ₁ := gridAngle M center
  let θ₂ := gridAngle M (chain.rayIdx j)
  let q₁ := centerPoint + r₁ • unitDir θ₁
  let q₂ := centerPoint + r₂ • unitDir θ₂
  have hnorm_coord : normalCoord θ₁ (q₁ - q₂) = -r₂ * normalCoord θ₁ (unitDir θ₂) := by
    simp only [q₁, q₂, normalCoord_def, unitDir_def, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hsin_abs :
      |normalCoord θ₁ (unitDir θ₂)| = |Real.sin (gridAngle M ((s ^ 2 + 1 : ℕ) : ZMod M))| := by
    obtain ⟨hadd, hsub⟩ :=
      normalCoord_unitDir_add_or_sub (by omega : 0 < M) center ((s ^ 2 + 1 : ℕ) : ZMod M)
    rcases hj with hj1 | hj2
    · dsimp only [θ₁, θ₂]; rw [hj1]; exact hadd
    · dsimp only [θ₁, θ₂]; rw [hj2]; exact hsub
  have hd_le : s ^ 2 + 1 ≤ M / 49 := by
    have : s ^ 2 ≤ s ^ 3 := Nat.pow_le_pow_right hs1 (by omega)
    omega
  have hsin_ge := sin_gridAngle_ge hM (by omega : 1 ≤ s ^ 2 + 1) hd_le
  have hsin_nonneg : 0 ≤ Real.sin (gridAngle M ((s ^ 2 + 1 : ℕ) : ZMod M)) :=
    le_trans (by positivity) hsin_ge
  have hq_norm_ge : (3 / 4 : ℝ) * (((s ^ 2 + 1 : ℕ) : ℝ) / (M : ℝ)) ≤ ‖q₁ - q₂‖ := by
    have hsq : (normalCoord θ₁ (q₁ - q₂)) ^ 2 ≤ ‖q₁ - q₂‖ ^ 2 := by
      rw [norm_sq_eq_tangent_add_normal θ₁]
      linarith [sq_nonneg (tangentCoord θ₁ (q₁ - q₂))]
    have habs_le : |normalCoord θ₁ (q₁ - q₂)| ≤ ‖q₁ - q₂‖ := by
      nlinarith [norm_nonneg (q₁ - q₂), abs_nonneg (normalCoord θ₁ (q₁ - q₂)),
        sq_abs (normalCoord θ₁ (q₁ - q₂))]
    rw [hnorm_coord, abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ r₂), hsin_abs,
      abs_of_nonneg hsin_nonneg] at habs_le
    have hprod := mul_le_mul hr₂_lo hsin_ge (by positivity) (by linarith)
    have hrew : (1 / 4 : ℝ) * (3 * ((s ^ 2 + 1 : ℕ) : ℝ) / (M : ℝ)) =
        (3 / 4 : ℝ) * (((s ^ 2 + 1 : ℕ) : ℝ) / (M : ℝ)) := by ring
    linarith
  have herr_i : ‖(chain.p i).1 - q₁‖ ≤ (1 / 2500 : ℝ) / (M : ℝ) ^ 2 :=
    le_trans hclose₁ (chain_index_err_le hM hl_pos hl i)
  have herr_j : ‖(chain.p j).1 - q₂‖ ≤ (1 / 2500 : ℝ) / (M : ℝ) ^ 2 :=
    le_trans hclose₂ (chain_index_err_le hM hl_pos hl j)
  have herr_small : (2 / 2500 : ℝ) / (M : ℝ) ^ 2 ≤ (1 / 4 : ℝ) / (M : ℝ) := by
    have hM_gt : (32400 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have htri : ‖q₁ - q₂‖ ≤ ‖(chain.p i).1 - q₁‖ + dist (chain.p i) (chain.p j) +
      ‖(chain.p j).1 - q₂‖ := by
    rw [Subtype.dist_eq, dist_eq_norm]
    calc ‖q₁ - q₂‖ ≤ ‖q₁ - (chain.p i).1‖ + ‖(chain.p i).1 - q₂‖ :=
          norm_sub_le_norm_sub_add_norm_sub q₁ (chain.p i).1 q₂
      _ ≤ ‖q₁ - (chain.p i).1‖ + (‖(chain.p i).1 - (chain.p j).1‖ + ‖(chain.p j).1 - q₂‖) := by
        gcongr; exact norm_sub_le_norm_sub_add_norm_sub (chain.p i).1 (chain.p j).1 q₂
      _ = ‖(chain.p i).1 - q₁‖ + ‖(chain.p i).1 - (chain.p j).1‖ + ‖(chain.p j).1 - q₂‖ := by
        rw [norm_sub_rev q₁]; ring
  have hnum : (s ^ 2 : ℝ) / (2 * (M : ℝ)) ≤
      (3 / 4 : ℝ) * (((s ^ 2 + 1 : ℕ) : ℝ) / (M : ℝ)) - (1 / 4 : ℝ) / (M : ℝ) := by
    push_cast
    have hM_ne : (M : ℝ) ≠ 0 := by positivity
    have hdiff : (3 / 4 : ℝ) * (((s : ℝ) ^ 2 + 1) / (M : ℝ)) - (1 / 4 : ℝ) / (M : ℝ) -
        (s : ℝ) ^ 2 / (2 * (M : ℝ)) = ((s : ℝ) ^ 2 + 2) / (4 * (M : ℝ)) := by
      field_simp [hM_ne]; ring
    have hpos : 0 ≤ ((s : ℝ) ^ 2 + 2) / (4 * (M : ℝ)) := by positivity
    linarith
  have herr_two : (1 / 2500 : ℝ) / (M : ℝ) ^ 2 + (1 / 2500 : ℝ) / (M : ℝ) ^ 2 =
      (2 / 2500 : ℝ) / (M : ℝ) ^ 2 := by ring
  linarith

private theorem unitDir_adj_dist_le {M : ℕ} (hM : 180 ^ 2 < M) (j : ZMod M) :
    ‖unitDir (gridAngle M (j + 1)) - unitDir (gridAngle M j)‖ ≤ 10 / (M : ℝ) ∧
    ‖unitDir (gridAngle M (j - 1)) - unitDir (gridAngle M j)‖ ≤ 10 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_gt : (32400 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  let δ := 2 * Real.pi / (M : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by rw [div_le_one hM_pos]; linarith
  have hcos_bd := Real.cos_bound (x := δ) (by rw [abs_le]; exact ⟨by linarith, hδ_le1⟩)
  rw [abs_le] at hcos_bd
  have hδ_sq : δ ^ 2 ≤ 1 := by nlinarith
  have h1_sub_cos : 1 - Real.cos δ ≤ δ ^ 2 := by
    have h4_le : |δ| ^ 4 ≤ δ ^ 2 := by
      rw [abs_of_nonneg hδ_pos.le]; have h4 : δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
      nlinarith [sq_nonneg δ]
    linarith [hcos_bd.1]
  have hbound : ∀ k : ZMod M, k = j + 1 ∨ k = j - 1 →
      ‖unitDir (gridAngle M k) - unitDir (gridAngle M j)‖ ≤ 10 / (M : ℝ) := by
    intro k hk
    have hcos_eq : Real.cos (gridAngle M k - gridAngle M j) = Real.cos δ := by
      have : Fact (1 < M) := ⟨by omega⟩
      have hang1 : gridAngle M 1 = δ := by simp [gridAngle_def, ZMod.val_one M, δ]
      rcases hk with rfl | rfl
      · obtain ⟨hc, hs⟩ := gridAngle_add_trig (by omega : 0 < M) j 1
        rw [hang1] at hc hs; rw [Real.cos_sub, hc, hs, ← Real.cos_sub, add_sub_cancel_left]
      · obtain ⟨hc, hs⟩ := gridAngle_add_trig (by omega : 0 < M) (j - 1) 1
        rw [sub_add_cancel, hang1] at hc hs
        rw [Real.cos_sub, hc, hs, ← Real.cos_sub, sub_add_cancel_left, Real.cos_neg]
    have hnorm_sq :
        ‖unitDir (gridAngle M k) - unitDir (gridAngle M j)‖ ^ 2 ≤ (10 / (M : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
      simp only [unitDir_def, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      have hcs_k := Real.cos_sq_add_sin_sq (gridAngle M k)
      have hcs_j := Real.cos_sq_add_sin_sq (gridAngle M j)
      have hsub := Real.cos_sub (gridAngle M k) (gridAngle M j)
      have hsq_eq : (Real.cos (gridAngle M k) - Real.cos (gridAngle M j)) ^ 2 +
          (Real.sin (gridAngle M k) - Real.sin (gridAngle M j)) ^ 2 = 2 - 2 * Real.cos δ := by
        linear_combination hcs_k + hcs_j + 2 * hsub - 2 * hcos_eq
      have hδ_le7 : δ ≤ 7 / (M : ℝ) := by rw [div_le_div_iff₀ hM_pos hM_pos]; nlinarith
      have hsq_le : 2 * δ ^ 2 ≤ (10 / (M : ℝ)) ^ 2 := by
        have : δ ^ 2 ≤ (7 / (M : ℝ)) ^ 2 := by nlinarith
        have h7_10 : 2 * (7 / (M : ℝ)) ^ 2 ≤ (10 / (M : ℝ)) ^ 2 := by
          calc 2 * (7 / (M : ℝ)) ^ 2 = 98 / (M : ℝ) ^ 2 := by ring
            _ ≤ 100 / (M : ℝ) ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
            _ = (10 / (M : ℝ)) ^ 2 := by ring
        linarith
      linarith
    have hnonneg : (0 : ℝ) ≤ 10 / (M : ℝ) := by positivity
    nlinarith [norm_nonneg (unitDir (gridAngle M k) - unitDir (gridAngle M j))]
  exact ⟨hbound (j + 1) (Or.inl rfl), hbound (j - 1) (Or.inr rfl)⟩

private theorem spiralRadius_interval_bound {M s start : ℕ} (hM : 180 ^ 2 < M)
    (hs3 : s ^ 3 ≤ M / 50) (hstart : start + s ^ 3 ≤ spiralChainLength M) :
    (1 / 4 : ℝ) * (Real.cos (2 * Real.pi / (M : ℝ))) ^ (-((start + s ^ 3 : ℕ) : ℤ)) ≤ 9 / 20 ∧
    (1 / 4 : ℝ) * (Real.cos (2 * Real.pi / (M : ℝ))) ^ (-((start + s ^ 3 : ℕ) : ℤ)) -
      (1 / 4 : ℝ) * (Real.cos (2 * Real.pi / (M : ℝ))) ^ (-(start : ℤ)) ≤
      (1 / 5 : ℝ) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_gt : (32400 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  let δ := 2 * Real.pi / (M : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by rw [div_le_one hM_pos]; linarith
  have hcos_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by
    rw [div_lt_div_iff₀ hM_pos (by norm_num)]; nlinarith [Real.pi_pos]⟩
  have hcos_le1 : Real.cos δ ≤ 1 := Real.cos_le_one δ
  have hcos_bd := Real.cos_bound (x := δ) (by rw [abs_le]; exact ⟨by linarith, hδ_le1⟩)
  rw [abs_le] at hcos_bd
  have hδ_sq : δ ^ 2 ≤ 1 := by nlinarith
  have h4_le : |δ| ^ 4 ≤ δ ^ 2 := by
    rw [abs_of_nonneg hδ_pos.le]
    have h4 : δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
    nlinarith [sq_nonneg δ]
  have hcos_lo : 1 + (-22 / (M : ℝ) ^ 2) ≤ Real.cos δ := by
    have h1 : δ ^ 2 / 2 + |δ| ^ 4 * (5 / 96) ≤ 22 / (M : ℝ) ^ 2 := by
      have h1' : δ ^ 2 / 2 + |δ| ^ 4 * (5 / 96) ≤ (53 / 96 : ℝ) * δ ^ 2 := by linarith
      have h1'' : (53 / 96 : ℝ) * δ ^ 2 = ((53 / 24 : ℝ) * Real.pi ^ 2) / (M : ℝ) ^ 2 := by
        simp only [δ]; ring
      have hnum : (53 / 24 : ℝ) * Real.pi ^ 2 ≤ 22 := by nlinarith [Real.pi_pos]
      have h2 := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 2)
      linarith
    rw [neg_div]; linarith [hcos_bd.1]
  have hbase_nonneg : 0 ≤ 1 + (-22 / (M : ℝ) ^ 2) := by
    rw [neg_div]; have : 22 / (M : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hstep_ge : (-2 : ℝ) ≤ -22 / (M : ℝ) ^ 2 := by
    rw [neg_div]; have : 22 / (M : ℝ) ^ 2 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hbern_end : (14 / 25 : ℝ) ≤ Real.cos δ ^ (start + s ^ 3) := by
    have h1 := one_add_mul_le_pow hstep_ge (start + s ^ 3)
    have h2 := pow_le_pow_left₀ hbase_nonneg hcos_lo (start + s ^ 3)
    have hend_nat : 50 * (start + s ^ 3) ≤ M ^ 2 := by
      have : start + s ^ 3 ≤ M ^ 2 / 50 := hstart; omega
    have hend_real : (50 : ℝ) * ((start + s ^ 3 : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
      exact_mod_cast hend_nat
    have hterm : ((start + s ^ 3 : ℕ) : ℝ) * (22 / (M : ℝ) ^ 2) ≤ 11 / 25 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
    have : ((start + s ^ 3 : ℕ) : ℝ) * (-22 / (M : ℝ) ^ 2) =
        -(((start + s ^ 3 : ℕ) : ℝ) * (22 / (M : ℝ) ^ 2)) := by ring
    linarith
  have hR_end_le : (1 / 4 : ℝ) * (Real.cos δ) ^ (-((start + s ^ 3 : ℕ) : ℤ)) ≤ 9 / 20 := by
    rw [zpow_neg, zpow_natCast]
    have hinv : (Real.cos δ ^ (start + s ^ 3))⁻¹ ≤ 25 / 14 := by
      rw [inv_le_comm₀ (pow_pos hcos_pos _) (by norm_num)]; linarith
    linarith
  have hbern_s3 : 1 - (s ^ 3 : ℝ) * (22 / (M : ℝ) ^ 2) ≤ Real.cos δ ^ (s ^ 3) := by
    have h1 := one_add_mul_le_pow hstep_ge (s ^ 3)
    have h2 := pow_le_pow_left₀ hbase_nonneg hcos_lo (s ^ 3)
    push_cast at h1
    have : (s : ℝ) ^ 3 * (-22 / (M : ℝ) ^ 2) = -((s ^ 3 : ℝ) * (22 / (M : ℝ) ^ 2)) := by ring
    linarith
  have hrel : (1 / 4 : ℝ) * (Real.cos δ) ^ (-(start : ℤ)) =
      ((1 / 4 : ℝ) * (Real.cos δ) ^ (-((start + s ^ 3 : ℕ) : ℤ))) * (Real.cos δ ^ (s ^ 3)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_add, mul_inv]
    have hcancel : (Real.cos δ ^ (s ^ 3))⁻¹ * Real.cos δ ^ (s ^ 3) = 1 :=
      inv_mul_cancel₀ (pow_ne_zero _ hcos_pos.ne')
    calc
      (1 / 4 : ℝ) * (Real.cos δ ^ start)⁻¹ =
          ((1 / 4 : ℝ) * (Real.cos δ ^ start)⁻¹) *
            ((Real.cos δ ^ (s ^ 3))⁻¹ * Real.cos δ ^ (s ^ 3)) := by rw [hcancel, mul_one]
      _ = ((1 / 4 : ℝ) * ((Real.cos δ ^ start)⁻¹ * (Real.cos δ ^ (s ^ 3))⁻¹)) *
            Real.cos δ ^ (s ^ 3) := by ring
  have hs3_real : (50 : ℝ) * (s ^ 3 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (by omega : 50 * s ^ 3 ≤ M)
  have hdiff_le :
      (1 / 4 : ℝ) * (Real.cos δ) ^ (-((start + s ^ 3 : ℕ) : ℤ)) * (1 - Real.cos δ ^ (s ^ 3)) ≤
        (1 / 5 : ℝ) / (M : ℝ) := by
    have h1 : 1 - Real.cos δ ^ (s ^ 3) ≤ (s ^ 3 : ℝ) * (22 / (M : ℝ) ^ 2) := by linarith
    have h2 : (1 / 4 : ℝ) * (Real.cos δ) ^ (-((start + s ^ 3 : ℕ) : ℤ)) *
        (1 - Real.cos δ ^ (s ^ 3)) ≤ (9 / 20 : ℝ) * ((s ^ 3 : ℝ) * (22 / (M : ℝ) ^ 2)) :=
      mul_le_mul hR_end_le h1 (sub_nonneg.mpr (pow_le_one₀ hcos_pos.le hcos_le1)) (by norm_num)
    have h3 : (9 / 20 : ℝ) * ((s ^ 3 : ℝ) * (22 / (M : ℝ) ^ 2)) ≤ (1 / 5 : ℝ) / (M : ℝ) := by
      have hM_ne : (M : ℝ) ≠ 0 := by positivity
      calc
        (9 / 20 : ℝ) * ((s ^ 3 : ℝ) * (22 / (M : ℝ) ^ 2)) =
            (99 / 500 : ℝ) * ((50 : ℝ) * (s ^ 3 : ℝ)) / (M : ℝ) ^ 2 := by
          field_simp [hM_ne]; ring
        _ ≤ (99 / 500 : ℝ) * (M : ℝ) / (M : ℝ) ^ 2 := by gcongr
        _ = (99 / 500 : ℝ) / (M : ℝ) := by field_simp [hM_ne]
        _ ≤ (1 / 5 : ℝ) / (M : ℝ) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact le_trans h2 h3
  dsimp only [δ] at hR_end_le hrel hdiff_le
  exact ⟨hR_end_le, by linarith [hrel, hdiff_le]⟩

/-! ### First and second zig-zag scenarios (Section 5, lines 480–491) -/

/-- **First zig-zag scenario** (`main.tex` lines 480–484): when `chain.rayIdx` alternates `m` times
between `center` and `center ± (s^2 + 1)`, the `2m`-point set `S` satisfies `S.card = 2 * m`,
`orderCost S ≥ m · s^2 / (2M)`, `tsp S ≤ 4`, and `orderCost S / tsp S ≥ (1 / 1000) · s`. -/
theorem zigzag_first_scenario {M : ℕ} (hM : 180 ^ 2 < M)
    {le : LinearOrder UnitSquare} {l : ℝ} (hl_pos : 0 < l)
    (hl : l ≤ (1 / 100 : ℝ) / (M : ℝ) ^ 4)
    (chain : SpiralChainData M le l)
    {s : ℕ} (hs1 : 1 ≤ s) (hs3 : s ^ 3 ≤ M / 50)
    {m : ℕ} {center : ZMod M} {idx₁ idx₂ : Fin m → Fin (spiralChainLength M)}
    (hm_bound : spiralChainLength M ≤ M * s * m)
    (hidx_lt : ∀ μ : Fin m, idx₁ μ < idx₂ μ)
    (hidx_inter : ∀ μ : Fin (m - 1), idx₂ ⟨μ.1, by omega⟩ < idx₁ ⟨μ.1 + 1, by omega⟩)
    (hray₁ : ∀ μ : Fin m, chain.rayIdx (idx₁ μ) = center)
    (hray₂ : ∀ μ : Fin m,
      chain.rayIdx (idx₂ μ) = center + ((s ^ 2 + 1 : ℕ) : ZMod M) ∨
      chain.rayIdx (idx₂ μ) = center - ((s ^ 2 + 1 : ℕ) : ZMod M)) :
    ∃ S : Finset UnitSquare,
      S.card = 2 * m ∧
      (m : ℝ) * ((s ^ 2 : ℝ) / (2 * (M : ℝ))) ≤ @orderCost UnitSquare _ le S ∧
      tsp S ≤ 4 ∧
      (1 / 1000 : ℝ) * (s : ℝ) ≤ @orderCost UnitSquare _ le S / tsp S := by
  obtain ⟨f, S, hf_anti, hS_def, hcard, horder_ge, _, hf_def⟩ :=
    zigzag_alternating_orderCost chain hidx_lt hidx_inter
      (fun μ ↦ dist_ray_sep_ge hM hs1 hs3 hl_pos hl chain (hray₁ μ) (hray₂ μ))
  have htsp_le : tsp S ≤ 4 := by
    obtain ⟨_, hK_le⟩ := spiralChainLength_bounds hM
    let ε : ℝ := (1 / 2500 : ℝ) / (M : ℝ) ^ 2
    have hε_pos : 0 ≤ ε := by positivity
    let θ : Fin 3 → ℝ := ![gridAngle M center,
      gridAngle M (center + ((s ^ 2 + 1 : ℕ) : ZMod M)),
      gridAngle M (center - ((s ^ 2 + 1 : ℕ) : ZMod M))]
    have hdist_all : ∀ x y : UnitSquare, dist x y ≤ 3 / 2 + 2 * ε := by
      intro x y
      rw [dist_unitSquare_eq]
      have h0 : (x.1 0 - y.1 0) ^ 2 ≤ 1 := by nlinarith [x.2.1.1, x.2.1.2, y.2.1.1, y.2.1.2]
      have h1 : (x.1 1 - y.1 1) ^ 2 ≤ 1 := by nlinarith [x.2.2.1, x.2.2.2, y.2.2.1, y.2.2.2]
      have hsq : Real.sqrt ((x.1 0 - y.1 0) ^ 2 + (x.1 1 - y.1 1) ^ 2) ≤ 3 / 2 := by
        calc Real.sqrt ((x.1 0 - y.1 0) ^ 2 + (x.1 1 - y.1 1) ^ 2)
            ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = 3 / 2 := Real.sqrt_sq (by norm_num)
      linarith
    have htsp := tsp_three_rays_le S θ (r_lo := 1 / 4) (r_hi := 1 / 2) (ε := ε)
      (jump := 3 / 2 + 2 * ε) (by norm_num) hε_pos (by linarith)
      (fun x hx ↦ by
        rw [hS_def] at hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        obtain ⟨rad, hr1, hr2, hcl⟩ := chain.ray_close (f k)
        have hcl' := le_trans hcl (chain_index_err_le hM hl_pos hl (f k))
        have hfk := hf_def k; dsimp only at hfk; rw [hfk] at hcl' ⊢
        split_ifs at hcl' ⊢
        · rcases hray₂ _ with hr | hr
          · rw [hr] at hcl'; exact ⟨1, rad, ⟨hr1, hr2⟩, by simpa [ε, θ] using hcl'⟩
          · rw [hr] at hcl'; exact ⟨2, rad, ⟨hr1, hr2⟩, by simpa [ε, θ] using hcl'⟩
        · exact ⟨0, rad, ⟨hr1, hr2⟩, by simpa [ε, θ, hray₁ _] using hcl'⟩)
      (fun x _ _ _ _ y _ _ _ _ ↦ hdist_all x y) (fun y _ _ _ _ z _ _ _ _ ↦ hdist_all y z)
      (fun x _ _ _ _ z _ _ _ _ ↦ by linarith [hdist_all x z])
    have hS_le : (S.card : ℝ) ≤ (M : ℝ) ^ 2 := by
      have h2m : 2 * m ≤ spiralChainLength M := by
        simpa using Fintype.card_le_of_injective f hf_anti.injective
      have h1 : (S.card : ℝ) ≤ (spiralChainLength M : ℝ) := by rw [hcard]; exact_mod_cast h2m
      linarith
    have hM_gt : (32400 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hM_ne : (M : ℝ) ≠ 0 := by positivity
    have hrem : 2 * (S.card : ℝ) * ε + 4 * ε ≤ 1 / 4 := by
      calc 2 * (S.card : ℝ) * ε + 4 * ε ≤ 2 * (M : ℝ) ^ 2 * ε + 4 * ε := by gcongr
        _ = (2 : ℝ) / 2500 + (4 / 2500 : ℝ) / (M : ℝ) ^ 2 := by dsimp [ε]; field_simp [hM_ne]
        _ ≤ 1 / 4 := by
          have : (4 / 2500 : ℝ) / (M : ℝ) ^ 2 ≤ 1 / 10 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          linarith
    linarith
  refine ⟨S, hcard, horder_ge, htsp_le, ?_⟩
  obtain ⟨h51, _⟩ := spiralChainLength_bounds hM
  have hM_le : M ≤ 51 * s * m := by
    have hM2 : M * M ≤ M * (51 * s * m) := by
      calc M * M = M ^ 2 := (sq M).symm
        _ ≤ 51 * (M * s * m) := le_trans h51 (Nat.mul_le_mul_left 51 hm_bound)
        _ = M * (51 * s * m) := by ring
    exact Nat.le_of_mul_le_mul_left hM2 (by omega)
  have hM_real : (M : ℝ) ≤ 51 * (s : ℝ) * (m : ℝ) := by exact_mod_cast hM_le
  have hm1 : 1 ≤ m := by
    by_contra hm0; simp only [not_le, Nat.lt_one_iff] at hm0; subst hm0; simp at hM_le; omega
  have htsp_pos : 0 < tsp S := tsp_pos_of_two_le_card (by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hcost_ge : (s : ℝ) / 102 ≤ @orderCost UnitSquare _ le S := by
    have h1 : (s : ℝ) ≤ 102 * ((m : ℝ) * ((s ^ 2 : ℝ) / (2 * (M : ℝ)))) := by
      rw [← mul_assoc, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc (s : ℝ) * (2 * (M : ℝ)) ≤ (s : ℝ) * (2 * (51 * (s : ℝ) * (m : ℝ))) := by gcongr
        _ = 102 * (m : ℝ) * (s : ℝ) ^ 2 := by ring
    linarith
  rw [le_div_iff₀ htsp_pos]
  calc (1 / 1000 : ℝ) * (s : ℝ) * tsp S ≤ (1 / 1000 : ℝ) * (s : ℝ) * 4 := by gcongr
    _ ≤ (s : ℝ) / 102 := by linarith
    _ ≤ @orderCost UnitSquare _ le S := hcost_ge

/-- **Second zig-zag scenario** (`main.tex` lines 485–490): when `chain.rayIdx` visits a single
ray `val` `m` times (`s ≤ 9 * m`) inside `[start, start + s^3)`, pairing each visit with its
immediate successor on `val ± 1` yields a `2m`-point set `S` with `S.card = 2 * m`,
`orderCost S ≥ m · (0.1 / M)`, `tsp S ≤ 12 / M`, and `orderCost S / tsp S ≥ (1 / 2000) · s`. -/
theorem zigzag_second_scenario {M : ℕ} (hM : 180 ^ 2 < M)
    {le : LinearOrder UnitSquare} {l : ℝ} (hl_pos : 0 < l)
    (hl : l ≤ (1 / 100 : ℝ) / (M : ℝ) ^ 4)
    (chain : SpiralChainData M le l)
    {s start m : ℕ} (hs1 : 1 ≤ s) (hs3 : s ^ 3 ≤ M / 50)
    {val : ZMod M} {idx : Fin m → Fin (spiralChainLength M)}
    (hstart : start + s ^ 3 ≤ spiralChainLength M)
    (hsm : s ≤ 9 * m)
    (hmono : StrictMono idx)
    (hmem_blk : ∀ μ : Fin m, start ≤ (idx μ).1 ∧ (idx μ).1 < start + s ^ 3)
    (hlast : ∀ μ : Fin m, (idx μ).1 + 1 < spiralChainLength M)
    (hval : ∀ μ : Fin m, chain.rayIdx (idx μ) = val) :
    ∃ S : Finset UnitSquare,
      S.card = 2 * m ∧
      (m : ℝ) * ((1 / 10 : ℝ) / (M : ℝ)) ≤ @orderCost UnitSquare _ le S ∧
      tsp S ≤ 12 / (M : ℝ) ∧
      (1 / 2000 : ℝ) * (s : ℝ) ≤ @orderCost UnitSquare _ le S / tsp S := by
  have : NeZero M := ⟨by omega⟩
  have h1val : (1 : ZMod M).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hsucc_lt : ∀ μ : Fin (m - 1),
      (idx ⟨μ.1, by omega⟩).1 + 1 < (idx ⟨μ.1 + 1, by omega⟩).1 := by
    intro μ
    have hlt : (idx ⟨μ.1, by omega⟩).1 < (idx ⟨μ.1 + 1, by omega⟩).1 :=
      Fin.mk_lt_mk.mp (hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self μ.1)))
    by_contra hnot
    have heq : (idx ⟨μ.1, by omega⟩).1 + 1 = (idx ⟨μ.1 + 1, by omega⟩).1 := by omega
    have hstep := chain.rayIdx_step ⟨(idx ⟨μ.1, by omega⟩).1, by omega⟩
    have hidx_eq : (⟨(idx ⟨μ.1, by omega⟩).1 + 1, by omega⟩ : Fin (spiralChainLength M)) =
        idx ⟨μ.1 + 1, by omega⟩ := Fin.ext heq
    rw [hidx_eq, hval ⟨μ.1 + 1, by omega⟩, hval ⟨μ.1, by omega⟩, sub_self] at hstep
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hstep
    rcases hstep with h01 | h0m1
    · have := congrArg ZMod.val h01.symm; rw [ZMod.val_zero, h1val] at this; omega
    · have := congrArg ZMod.val (congrArg Neg.neg h0m1.symm)
      simp only [neg_zero, neg_neg] at this; rw [ZMod.val_zero, h1val] at this; omega
  let idx₂ : Fin m → Fin (spiralChainLength M) := fun μ ↦ ⟨(idx μ).1 + 1, hlast μ⟩
  obtain ⟨f, S, _, hS_def, hcard, horder_ge, _, hf_def⟩ :=
    zigzag_alternating_orderCost chain
      (fun μ ↦ Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
      (fun μ ↦ Fin.mk_lt_mk.mpr (hsucc_lt μ))
      (fun μ ↦ chain.step_dist_ge ⟨(idx μ).1, by have hlt := hlast μ; omega⟩)
  have htsp_le : tsp S ≤ 12 / (M : ℝ) := by
    let ε : ℝ := (1 / 2500 : ℝ) / (M : ℝ) ^ 2
    have hε_pos : 0 ≤ ε := by positivity
    let R : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) * (Real.cos (2 * Real.pi / (M : ℝ))) ^ (-(k : ℤ))
    have hcos_pos : 0 < Real.cos (2 * Real.pi / (M : ℝ)) := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hM_gt : (32400 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have h2pi_pos : 0 < 2 * Real.pi / (M : ℝ) := by positivity
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
        by rw [div_lt_div_iff₀ hM_pos (by norm_num)]; nlinarith [Real.pi_pos]⟩
    have hcos_le1 : Real.cos (2 * Real.pi / (M : ℝ)) ≤ 1 := Real.cos_le_one _
    have hR_mono : Monotone R := fun a b hab ↦ by
      dsimp only [R]; rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have hpow := pow_le_pow_of_le_one hcos_pos.le hcos_le1 hab
      have := (inv_le_inv₀ (pow_pos hcos_pos a) (pow_pos hcos_pos b)).mpr hpow
      linarith
    let r_lo : ℝ := R start - 2 * ε
    let r_hi : ℝ := R (start + s ^ 3) + 2 * ε
    have hr_lo_le_hi : r_lo ≤ r_hi := by
      have := hR_mono (Nat.le_add_right start (s ^ 3)); dsimp only [r_lo, r_hi]; linarith
    obtain ⟨hR_end, hR_gap⟩ := spiralRadius_interval_bound hM hs3 hstart
    have hM_gt : (32400 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hM_ne : (M : ℝ) ≠ 0 := by positivity
    have hε_le_M : 4 * ε ≤ (1 / 10 : ℝ) / (M : ℝ) := by
      dsimp [ε]; rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hr_gap : r_hi - r_lo ≤ (3 / 10 : ℝ) / (M : ℝ) := by
      have h1 : r_hi - r_lo = (R (start + s ^ 3) - R start) + 4 * ε := by
        dsimp only [r_lo, r_hi]; ring
      have h2 : R (start + s ^ 3) - R start ≤ (1 / 5 : ℝ) / (M : ℝ) := hR_gap
      have h3 : (1 / 5 : ℝ) / (M : ℝ) + (1 / 10 : ℝ) / (M : ℝ) = (3 / 10 : ℝ) / (M : ℝ) := by ring
      linarith
    let θ : Fin 3 → ℝ := ![gridAngle M (val + 1), gridAngle M val, gridAngle M (val - 1)]
    obtain ⟨hadj_add, hadj_sub⟩ := unitDir_adj_dist_le hM val
    let jump : ℝ := (r_hi - r_lo) + 5 / (M : ℝ) + 2 * ε
    have hjump_nn : 0 ≤ jump := by
      have h5M : (0 : ℝ) ≤ 5 / (M : ℝ) := by positivity
      dsimp [jump]; linarith
    have hjump_rad : ∀ (C : ℝ) (k₁ k₂ : Fin 3),
        ‖unitDir (θ k₁) - unitDir (θ k₂)‖ ≤ C / (M : ℝ) →
        ∀ x : UnitSquare, ∀ rx ∈ Set.Icc r_lo r_hi,
          ‖x.1 - (centerPoint + rx • unitDir (θ k₁))‖ ≤ ε →
        ∀ y : UnitSquare, ∀ ry ∈ Set.Icc r_lo r_hi,
          ‖y.1 - (centerPoint + ry • unitDir (θ k₂))‖ ≤ ε →
        dist x y ≤ (r_hi - r_lo) + (C / 2) / (M : ℝ) + 2 * ε := by
      intro C k₁ k₂ hdir x rx hrx hx y ry hry hy
      have h2ε_small : 2 * ε ≤ 1 / 20 := by
        dsimp [ε]; rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have hry_nonneg : 0 ≤ ry := by
        have hR0 : 1 / 4 ≤ R start := by
          have h0 := hR_mono (Nat.zero_le start); dsimp [R] at h0 ⊢
          simp only [zpow_zero, mul_one] at h0; linarith
        have : 0 ≤ r_lo := by dsimp [r_lo]; linarith
        linarith [hry.1]
      have hry_le_half : ry ≤ 1 / 2 := by
        have : r_hi ≤ 1 / 2 := by dsimp [r_hi, R] at hR_end ⊢; linarith
        linarith [hry.2]
      let q₁ := centerPoint + rx • unitDir (θ k₁)
      let q₂ := centerPoint + ry • unitDir (θ k₂)
      have hq_diff : q₁ - q₂ =
          (rx - ry) • unitDir (θ k₁) + ry • (unitDir (θ k₁) - unitDir (θ k₂)) := by
        simp only [q₁, q₂]; module
      have hq_le : ‖q₁ - q₂‖ ≤ (r_hi - r_lo) + (C / 2) / (M : ℝ) := by
        have habs : |rx - ry| ≤ r_hi - r_lo :=
          abs_sub_le_iff.mpr ⟨by linarith [hrx.2, hry.1], by linarith [hry.2, hrx.1]⟩
        calc ‖q₁ - q₂‖ ≤ ‖(rx - ry) • unitDir (θ k₁)‖ +
              ‖ry • (unitDir (θ k₁) - unitDir (θ k₂))‖ := by rw [hq_diff]; exact norm_add_le _ _
          _ = |rx - ry| + ry * ‖unitDir (θ k₁) - unitDir (θ k₂)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg hry_nonneg, unitDir_norm, mul_one]
          _ ≤ (r_hi - r_lo) + (1 / 2 : ℝ) * (C / (M : ℝ)) := by gcongr
          _ = (r_hi - r_lo) + (C / 2) / (M : ℝ) := by ring
      rw [Subtype.dist_eq, dist_eq_norm]
      calc ‖x.1 - y.1‖ ≤ ‖x.1 - q₁‖ + ‖q₁ - y.1‖ := norm_sub_le_norm_sub_add_norm_sub x.1 q₁ y.1
        _ ≤ ‖x.1 - q₁‖ + (‖q₁ - q₂‖ + ‖q₂ - y.1‖) := by
          gcongr; exact norm_sub_le_norm_sub_add_norm_sub q₁ q₂ y.1
        _ = ‖x.1 - q₁‖ + ‖q₁ - q₂‖ + ‖y.1 - q₂‖ := by rw [norm_sub_rev q₂ y.1]; ring
        _ ≤ ε + ((r_hi - r_lo) + (C / 2) / (M : ℝ)) + ε := by linarith
        _ = (r_hi - r_lo) + (C / 2) / (M : ℝ) + 2 * ε := by ring
    have htsp := tsp_three_rays_le S θ (r_lo := r_lo) (r_hi := r_hi) (ε := ε) (jump := jump)
      hr_lo_le_hi hε_pos hjump_nn
      (fun x hx ↦ by
        rw [hS_def] at hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        let i := f k
        obtain ⟨rad, hrad_lo, _, hcl⟩ := chain.ray_close i
        obtain ⟨hn_lo, hn_hi⟩ := chain.norm_bounds i
        have herr_i : 2 * ((i.1 : ℝ) + 1) * l ≤ ε := chain_index_err_le hM hl_pos hl i
        have hq_norm : ‖(centerPoint + rad • unitDir (gridAngle M (chain.rayIdx i))) -
            centerPoint‖ = rad := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (by linarith), unitDir_norm, mul_one]
        have hrad_near_R : |rad - R i.1| ≤ 2 * ε := by
          have ht1 := norm_sub_le_norm_sub_add_norm_sub
            (centerPoint + rad • unitDir (gridAngle M (chain.rayIdx i))) (chain.p i).1 centerPoint
          have ht2 := norm_sub_le_norm_sub_add_norm_sub
            (chain.p i).1 (centerPoint + rad • unitDir (gridAngle M (chain.rayIdx i))) centerPoint
          rw [norm_sub_rev (centerPoint + _) (chain.p i).1] at ht1
          rw [abs_le]; dsimp [R]; exact ⟨by linarith, by linarith⟩
        have hfk := hf_def k; dsimp only at hfk
        set μk : Fin m := ⟨(2 * m - 1 - k.1) / 2, by omega⟩
        obtain ⟨hm1, hm2⟩ := hmem_blk μk
        have hl_μ := hlast μk
        have hi_range : start ≤ i.1 ∧ i.1 ≤ start + s ^ 3 := by
          dsimp only [i]; rw [hfk]; split_ifs
          · change start ≤ (idx₂ μk).1 ∧ (idx₂ μk).1 ≤ start + s ^ 3
            simp only [idx₂]; exact ⟨by omega, by omega⟩
          · change start ≤ (idx μk).1 ∧ (idx μk).1 ≤ start + s ^ 3; exact ⟨hm1, by omega⟩
        have hrad_mem : rad ∈ Set.Icc r_lo r_hi := by
          rw [abs_le] at hrad_near_R
          have hR1 := hR_mono hi_range.1; have hR2 := hR_mono hi_range.2
          dsimp only [r_lo, r_hi]; exact ⟨by linarith, by linarith⟩
        have hcl' := le_trans hcl herr_i
        have hray_cases : chain.rayIdx i = val + 1 ∨ chain.rayIdx i = val ∨
            chain.rayIdx i = val - 1 := by
          dsimp only [i]; rw [hfk]; split_ifs
          · have hst := chain.rayIdx_step ⟨(idx μk).1, by omega⟩
            have hidx_eq :
                (⟨(idx μk).1 + 1, by omega⟩ : Fin (spiralChainLength M)) = idx₂ μk := Fin.ext rfl
            rw [hidx_eq, hval μk] at hst
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hst
            rcases hst with h1 | hm1'
            · left; calc chain.rayIdx (idx₂ μk) = val + (chain.rayIdx (idx₂ μk) - val) := by ring
                _ = val + 1 := by rw [h1]
            · right; right; calc
                chain.rayIdx (idx₂ μk) = val + (chain.rayIdx (idx₂ μk) - val) := by ring
                _ = val - 1 := by rw [hm1']; ring
          · right; left; exact hval _
        rcases hray_cases with hr | hr | hr
        · exact ⟨0, rad, hrad_mem, by simpa [θ, hr] using hcl'⟩
        · exact ⟨1, rad, hrad_mem, by simpa [θ, hr] using hcl'⟩
        · exact ⟨2, rad, hrad_mem, by simpa [θ, hr] using hcl'⟩)
      (fun x _ rx hrx hx y _ ry hry hy ↦ by
        have h := hjump_rad 10 0 1 hadj_add x rx hrx hx y ry hry hy; dsimp only [jump]; linarith)
      (fun y _ ry hry hy z _ rz hrz hz ↦ by
        have h := hjump_rad 10 1 2 (by rw [norm_sub_rev]; exact hadj_sub) y ry hry hy z rz hrz hz
        dsimp only [jump]; linarith)
      (fun x _ rx hrx hx z _ rz hrz hz ↦ by
        have h02 : ‖unitDir (θ 0) - unitDir (θ 2)‖ ≤ 20 / (M : ℝ) := by
          have htri := norm_sub_le_norm_sub_add_norm_sub (unitDir (θ 0)) (unitDir (θ 1))
            (unitDir (θ 2))
          rw [norm_sub_rev (unitDir (θ 1))] at htri
          simp [θ] at htri ⊢
          have h20 : (10 : ℝ) / (M : ℝ) + 10 / (M : ℝ) = 20 / (M : ℝ) := by ring
          linarith [hadj_add, hadj_sub]
        have hMinv : (0 : ℝ) ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg M)
        have h := hjump_rad 20 0 2 h02 x rx hrx hx z rz hrz hz
        dsimp only [jump] at h ⊢; simp only [div_eq_mul_inv] at h ⊢; linarith)
    have hS_le : (S.card : ℝ) ≤ (M : ℝ) := by
      have hm_le_s3 : m ≤ s ^ 3 := by
        have hcard_le := Finset.card_le_card_of_injOn
          (s := (Finset.univ : Finset (Fin m))) (t := Finset.Ico start (start + s ^ 3))
          (f := fun μ ↦ (idx μ).1) (fun μ _ ↦ Finset.mem_Ico.mpr (hmem_blk μ))
        simpa [Nat.card_Ico] using hcard_le (fun _ _ _ _ h ↦ hmono.injective (Fin.ext h))
      have h2m : 2 * m ≤ M := by
        have hm50 : m ≤ M / 50 := le_trans hm_le_s3 hs3
        have h50 : 50 * (M / 50) ≤ M := Nat.mul_div_le M 50
        omega
      have hS_eq : S.card = 2 * m := hcard
      rw [hS_eq]; exact_mod_cast h2m
    have hS_eps : 2 * (S.card : ℝ) * ε + 4 * ε ≤ (1 / 10 : ℝ) / (M : ℝ) := by
      calc 2 * (S.card : ℝ) * ε + 4 * ε ≤ 2 * (M : ℝ) * ε + 4 * ε := by gcongr
        _ = ((2 / 2500 : ℝ) * (M : ℝ) + 4 / 2500) / (M : ℝ) ^ 2 := by dsimp [ε]; field_simp [hM_ne]
        _ ≤ (1 / 10 : ℝ) / (M : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hMinv : (0 : ℝ) ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg M)
    have h12 : 3 * (r_hi - r_lo) + 2 * (S.card : ℝ) * ε + 2 * jump ≤ 12 / (M : ℝ) := by
      simp only [jump, div_eq_mul_inv] at hr_gap hS_eps ⊢; linarith
    linarith
  have hS_eq : S.card = 2 * m := hcard
  refine ⟨S, hS_eq, horder_ge, htsp_le, ?_⟩
  have hm1 : 1 ≤ m := by omega
  have htsp_pos : 0 < tsp S := tsp_pos_of_two_le_card (by rw [hS_eq]; omega)
  have hs_real : (s : ℝ) ≤ 9 * (m : ℝ) := by exact_mod_cast hsm
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hcost_ge : (s : ℝ) / (90 * (M : ℝ)) ≤ @orderCost UnitSquare _ le S := by
    have h1 : (s : ℝ) / (90 * (M : ℝ)) ≤ (m : ℝ) * ((1 / 10 : ℝ) / (M : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      calc (s : ℝ) ≤ 9 * (m : ℝ) := hs_real
        _ = (m : ℝ) * (1 / 10 : ℝ) * 90 := by ring
        _ = (m : ℝ) * ((1 / 10 : ℝ) / (M : ℝ)) * (90 * (M : ℝ)) := by field_simp [hM_pos.ne']
    linarith
  rw [le_div_iff₀ htsp_pos]
  calc (1 / 2000 : ℝ) * (s : ℝ) * tsp S ≤ (1 / 2000 : ℝ) * (s : ℝ) * (12 / (M : ℝ)) := by gcongr
    _ = (12 * (s : ℝ)) / (2000 * (M : ℝ)) := by ring
    _ ≤ (s : ℝ) / (90 * (M : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    _ ≤ @orderCost UnitSquare _ le S := hcost_ge

/-! ### Dyadic homothety rescaling and Case B lower bound (Section 5, line 380) -/

private theorem embedDyadic_hx {t : ℕ} (Q : DyadicSquare t) (u : UnitSquare) :
    ((Q.a.1 : ℝ) + u.1 0) * dyadicSide t ∈ Set.Icc (0 : ℝ) 1 := by
  have ha_le : (Q.a.1 : ℝ) + 1 ≤ (2 : ℝ) ^ t := by exact_mod_cast Q.a.2
  refine ⟨mul_nonneg (by linarith [u.2.1.1]) (dyadicSide_pos t).le, ?_⟩
  rw [dyadicSide_eq_inv_pow, mul_one_div, div_le_one (by positivity)]; linarith [u.2.1.2]

private theorem embedDyadic_hy {t : ℕ} (Q : DyadicSquare t) (u : UnitSquare) :
    ((Q.b.1 : ℝ) + u.1 1) * dyadicSide t ∈ Set.Icc (0 : ℝ) 1 := by
  have hb_le : (Q.b.1 : ℝ) + 1 ≤ (2 : ℝ) ^ t := by exact_mod_cast Q.b.2
  refine ⟨mul_nonneg (by linarith [u.2.2.1]) (dyadicSide_pos t).le, ?_⟩
  rw [dyadicSide_eq_inv_pow, mul_one_div, div_le_one (by positivity)]; linarith [u.2.2.2]

private noncomputable def embedDyadic {t : ℕ} (Q : DyadicSquare t) (u : UnitSquare) : UnitSquare :=
  mkUnitSquare (((Q.a.1 : ℝ) + u.1 0) * dyadicSide t)
    (((Q.b.1 : ℝ) + u.1 1) * dyadicSide t) (embedDyadic_hx Q u) (embedDyadic_hy Q u)

private theorem embedDyadic_zero {t : ℕ} (Q : DyadicSquare t) (u : UnitSquare) :
    (embedDyadic Q u).1 0 = ((Q.a.1 : ℝ) + u.1 0) * dyadicSide t :=
  mkUnitSquare_coe_zero _ _ (embedDyadic_hx Q u) (embedDyadic_hy Q u)

private theorem embedDyadic_one {t : ℕ} (Q : DyadicSquare t) (u : UnitSquare) :
    (embedDyadic Q u).1 1 = ((Q.b.1 : ℝ) + u.1 1) * dyadicSide t :=
  mkUnitSquare_coe_one _ _ (embedDyadic_hx Q u) (embedDyadic_hy Q u)

private theorem embedDyadic_injective {t : ℕ} (Q : DyadicSquare t) :
    Function.Injective (embedDyadic Q) := by
  intro u v huv; have hs := (dyadicSide_pos t).ne'
  have h0 := congrArg (fun p : UnitSquare ↦ p.1 0) huv
  have h1 := congrArg (fun p : UnitSquare ↦ p.1 1) huv
  rw [embedDyadic_zero, embedDyadic_zero] at h0; rw [embedDyadic_one, embedDyadic_one] at h1
  ext i; fin_cases i
  · dsimp; linarith [mul_right_cancel₀ hs h0]
  · dsimp; linarith [mul_right_cancel₀ hs h1]

private theorem dist_embedDyadic {t : ℕ} (Q : DyadicSquare t) (u v : UnitSquare) :
    dist (embedDyadic Q u) (embedDyadic Q v) = dyadicSide t * dist u v := by
  rw [dist_unitSquare_eq, dist_unitSquare_eq,
    embedDyadic_zero, embedDyadic_zero, embedDyadic_one, embedDyadic_one]
  have hsq : (((Q.a.1 : ℝ) + u.1 0) * dyadicSide t - ((Q.a.1 : ℝ) + v.1 0) * dyadicSide t) ^ 2 +
      (((Q.b.1 : ℝ) + u.1 1) * dyadicSide t - ((Q.b.1 : ℝ) + v.1 1) * dyadicSide t) ^ 2 =
      dyadicSide t ^ 2 * ((u.1 0 - v.1 0) ^ 2 + (u.1 1 - v.1 1) ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (dyadicSide_pos t).le]

private theorem embedDyadic_ratio {t : ℕ} (Q : DyadicSquare t) (le : LinearOrder UnitSquare)
    (S₀ : Finset UnitSquare) :
    let leQ := LinearOrder.lift' (embedDyadic Q) (embedDyadic_injective Q)
    @orderCost UnitSquare _ le (S₀.image (embedDyadic Q)) / tsp (S₀.image (embedDyadic Q)) =
      @orderCost UnitSquare _ leQ S₀ / tsp S₀ := by
  intro leQ
  have hord := @orderCost_image_of_orderIso UnitSquare UnitSquare _ _ leQ le
    (embedDyadic Q) (fun _ _ ↦ Iff.rfl) (dyadicSide t) (dist_embedDyadic Q) S₀
  have htsp := @tsp_image_of_similitude UnitSquare UnitSquare _ _ _
    (embedDyadic Q) (embedDyadic_injective Q) (dyadicSide t) (dyadicSide_pos t)
    (dist_embedDyadic Q) S₀
  have himg : @Finset.image UnitSquare UnitSquare le.toDecidableEq (embedDyadic Q) S₀ =
      S₀.image (embedDyadic Q) := by congr 3; exact Subsingleton.elim _ _
  rw [himg] at hord; rw [hord, htsp, mul_div_mul_left _ _ (dyadicSide_pos t).ne']

private theorem no_containsBacktrack_zero_of_no_containsBacktrack {M : ℕ}
    (le : LinearOrder UnitSquare) {t : ℕ} (Q : DyadicSquare t) {l w : ℝ}
    (hno_bt : ¬ ContainsBacktrack M le Q l w) :
    let leQ := LinearOrder.lift' (embedDyadic Q) (embedDyadic_injective Q)
    ¬ ContainsBacktrack M leQ (⟨⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩⟩ : DyadicSquare 0) l w := by
  rintro leQ ⟨bt₀, -, -, -⟩; apply hno_bt
  set s := dyadicSide t; have hs : 0 < s := dyadicSide_pos t
  have hl0 : dyadicSide 0 * l = l := by rw [dyadicSide_eq_inv_pow, pow_zero, div_one, one_mul]
  have hw0 : dyadicSide 0 * w = w := by rw [dyadicSide_eq_inv_pow, pow_zero, div_one, one_mul]
  set θ := gridAngle M bt₀.angleIdx
  let offQ := s * bt₀.offset + (-Real.sin θ * ((Q.a.1 : ℝ) * s) + Real.cos θ * ((Q.b.1 : ℝ) * s))
  let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ !₂[x 0 / s - (Q.a.1 : ℝ), x 1 / s - (Q.b.1 : ℝ)]
  have htan : ∀ x, tangentCoord θ x - tangentCoord θ (embedDyadic Q bt₀.p).1 =
      s * (tangentCoord θ (u x) - tangentCoord θ bt₀.p.1) := fun x ↦ by
    simp only [tangentCoord_def, u, embedDyadic_zero, embedDyadic_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; field_simp [hs.ne']; ring
  have hnorm : ∀ x, normalCoord θ x - offQ = s * (normalCoord θ (u x) - bt₀.offset) := fun x ↦ by
    simp only [normalCoord_def, u, offQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; field_simp [hs.ne']; ring
  have hu₁ : ∀ x, tangentCoord θ x - tangentCoord θ (embedDyadic Q bt₀.p).1 ∈
      Set.Icc (s * bt₀.gap₁) (s * bt₀.gap₁ + s * l) ∧ |normalCoord θ x - offQ| ≤ s * w →
      u x ∈ bt₀.rect₁R := fun x ⟨⟨h1, h2⟩, hn⟩ ↦ by
    rw [htan x] at h1 h2; rw [hnorm x, abs_mul, abs_of_pos hs] at hn; dsimp only [θ] at *
    exact ⟨⟨by nlinarith, by nlinarith [hl0]⟩, by nlinarith [hw0]⟩
  have hu₂ : ∀ x, tangentCoord θ x - tangentCoord θ (embedDyadic Q bt₀.p).1 ∈
      Set.Icc (-(s * bt₀.gap₂) - s * l) (-(s * bt₀.gap₂)) ∧ |normalCoord θ x - offQ| ≤ s * w →
      u x ∈ bt₀.rect₂R := fun x ⟨⟨h1, h2⟩, hn⟩ ↦ by
    rw [htan x] at h1 h2; rw [hnorm x, abs_mul, abs_of_pos hs] at hn; dsimp only [θ] at *
    exact ⟨⟨by nlinarith [hl0], by nlinarith⟩, by nlinarith [hw0]⟩
  have hmemQ : ∀ x, u x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ u x 1 ∈ Set.Icc (0 : ℝ) 1 →
      memDyadicSquareR Q x ∧ (x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1) := fun x hu ↦ by
    have hx0 : x 0 = ((Q.a.1 : ℝ) + u x 0) * s := by simp [u]; field_simp [hs.ne']
    have hx1 : x 1 = ((Q.b.1 : ℝ) + u x 1) * s := by simp [u]; field_simp [hs.ne']
    exact ⟨⟨by nlinarith [hu.1.1], by nlinarith [hu.1.2], by nlinarith [hu.2.1],
      by nlinarith [hu.2.2]⟩, hx0 ▸ embedDyadic_hx Q ⟨u x, hu⟩, hx1 ▸ embedDyadic_hy Q ⟨u x, hu⟩⟩
  refine ⟨⟨embedDyadic Q bt₀.p, bt₀.angleIdx, offQ, ?_, s * bt₀.gap₁, s * bt₀.gap₂,
      mul_pos hs bt₀.gap₁_pos, mul_pos hs bt₀.gap₂_pos,
      fun x hx ↦ (hmemQ x (bt₀.rect₁_sub_unitSquare _ (hu₁ x hx))).2,
      fun x hx ↦ (hmemQ x (bt₀.rect₂_sub_unitSquare _ (hu₂ x hx))).2, ?_⟩, ?_,
    fun x hx ↦ (hmemQ x (bt₀.rect₁_sub_unitSquare _ (hu₁ x hx))).1,
    fun x hx ↦ (hmemQ x (bt₀.rect₂_sub_unitSquare _ (hu₂ x hx))).1⟩
  · have hnp : normalCoord θ (embedDyadic Q bt₀.p).1 - offQ =
        s * (normalCoord θ bt₀.p.1 - bt₀.offset) := by
      simp only [normalCoord_def, offQ, embedDyadic_zero, embedDyadic_one]; ring
    rw [hnp, abs_mul, abs_of_pos hs]; dsimp only [s, θ] at *; nlinarith [bt₀.p_near_line, hw0]
  · intro q; dsimp only; rintro ⟨ht, hn⟩
    have hmu : u q.1 ∈ bt₀.rect₁R ∨ u q.1 ∈ bt₀.rect₂R :=
      ht.imp (fun h ↦ hu₁ q.1 ⟨h, hn⟩) (fun h ↦ hu₂ q.1 ⟨h, hn⟩)
    let q' : UnitSquare :=
      ⟨u q.1, hmu.elim (bt₀.rect₁_sub_unitSquare _) (bt₀.rect₂_sub_unitSquare _)⟩
    have hq_eq : embedDyadic Q q' = q := by
      ext i; fin_cases i <;>
        simp [q', u, s, embedDyadic_zero, embedDyadic_one] <;> field_simp [(dyadicSide_pos t).ne']
    rw [← hq_eq]
    exact bt₀.backtrack_order q' ⟨hmu.imp And.left And.left, hmu.elim And.right And.right⟩
  · have h0 := embedDyadic_zero Q bt₀.p; have h1 := embedDyadic_one Q bt₀.p
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [bt₀.p.2.1.1, bt₀.p.2.1.2, bt₀.p.2.2.1, bt₀.p.2.2.2]

private theorem exists_cube_root_nat {M : ℕ} (hM : 180 ^ 2 < M) :
    ∃ s : ℕ, 8 ≤ s ∧ s ^ 3 ≤ M / 50 ∧ (1 / 5 : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / 3)) ≤ (s : ℝ) := by
  classical
  let N := M / 50
  have hex : ∃ k : ℕ, N < (k + 1) ^ 3 :=
    ⟨N, lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_self_pow (by omega) (N + 1))⟩
  let s := Nat.find hex
  have hs_spec : N < (s + 1) ^ 3 := Nat.find_spec hex
  have hs3 : s ^ 3 ≤ N := by
    cases hs0 : s with
    | zero => simp
    | succ k => have := Nat.find_min hex (m := k) (by omega); omega
  have hs8 : 8 ≤ s := by
    by_contra hlt; have := Nat.pow_le_pow_left (show s + 1 ≤ 8 by omega) 3; dsimp [N] at *; omega
  have hM_real : (M : ℝ) ≤ (5 * (s : ℝ)) ^ 3 := by
    have h1 : (M : ℝ) ≤ 50 * ((s : ℝ) + 1) ^ 3 := by
      exact_mod_cast (show M ≤ 50 * (s + 1) ^ 3 by have : M / 50 < (s + 1) ^ 3 := hs_spec; omega)
    have hs_real : (8 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs8
    nlinarith
  have hrpow : (M : ℝ) ^ ((1 : ℝ) / 3) ≤ 5 * (s : ℝ) := by
    calc (M : ℝ) ^ ((1 : ℝ) / 3) ≤ ((5 * (s : ℝ)) ^ 3) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) hM_real (by norm_num)
      _ = ((5 * (s : ℝ)) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by norm_cast
      _ = 5 * (s : ℝ) := by rw [← Real.rpow_mul (by positivity)]; norm_num
  exact ⟨s, hs8, hs3, by linarith⟩

private theorem ratio_bound_of_cube_root {M s : ℕ} {c₁ c₂ : ℝ} (r : ℝ)
    (hs_rpow : (1 / 5 : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / 3)) ≤ (s : ℝ))
    (hsqrt : Real.sqrt c₁ ≤ c₂ * (s : ℝ))
    (hr₁ : (1 / 2000 : ℝ) * (s : ℝ) ≤ r) (hr₂ : (1 / 20000 : ℝ) * (c₂ * (s : ℝ)) ≤ r) :
    (1 / 20000 : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / 3)) ≤ r ∧ (1 / 20000 : ℝ) * Real.sqrt c₁ ≤ r :=
  ⟨by linarith, le_trans (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hr₂⟩

/-- **Case B lower bound** (`main.tex`, Proposition 2.1, lines 224–225 & Section 5, lines
480–491): if some dyadic square `Q` at scale `t` contains no backtrack of length `l` and width `w`
(`0 < w < l ≤ 0.01 M^(-4)`, `M > 180^2`, `4 ∣ M`), then there exists `S ⊆ [0, 1]^2` with
`2 ≤ S.card`, `(S.card : ℝ) ≤ 10 * M^(2/3)`, and competitive ratio
`@orderCost UnitSquare _ le S / tsp S ≥ (1 / 20000) · max(M^(1/3), √|S|)`. -/
theorem caseB_lower_bound {M : ℕ} (hM : 180 ^ 2 < M) (hM4 : 4 ∣ M)
    {l w : ℝ} (hw_pos : 0 < w) (hwl : w < l) (hl : l ≤ (1 / 100 : ℝ) / (M : ℝ) ^ 4)
    (le : LinearOrder UnitSquare)
    (hcaseB : ∃ (t : ℕ) (Q : DyadicSquare t), ¬ ContainsBacktrack M le Q l w) :
    ∃ S : Finset UnitSquare,
      2 ≤ S.card ∧ (S.card : ℝ) ≤ 10 * (M : ℝ) ^ ((2 : ℝ) / 3) ∧
      (1 / 20000 : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / 3)) ≤ @orderCost UnitSquare _ le S / tsp S ∧
      (1 / 20000 : ℝ) * Real.sqrt (S.card : ℝ) ≤ @orderCost UnitSquare _ le S / tsp S := by
  rcases hcaseB with ⟨t, Q, hno_btQ⟩
  let leQ := LinearOrder.lift' (embedDyadic Q) (embedDyadic_injective Q)
  have hno_bt0 := no_containsBacktrack_zero_of_no_containsBacktrack le Q hno_btQ
  obtain ⟨chain⟩ := spiral_chain_exists hM hM4 leQ hw_pos hwl hl hno_bt0
  obtain ⟨s, hs8, hs3, hs_rpow⟩ := exists_cube_root_nat hM
  have hl_pos : 0 < l := lt_trans hw_pos hwl
  let K := spiralChainLength M
  let K' := K - 1
  have hK_ge : 648 * M ≤ K := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hK_eq : K' = M ^ 2 / 50 - 1 := rfl
  have hsK' : 2 * s ^ 3 ≤ K' := by
    have hdiv_le : M / 50 ≤ M ^ 2 / 50 := Nat.div_le_div_right (by nlinarith); omega
  have hMK' : M * s ≤ K' := by
    have h50s : 50 * s ^ 3 ≤ M := le_trans (Nat.mul_le_mul_left 50 hs3) (Nat.mul_div_le M 50)
    have hs64 : 64 * s ≤ s ^ 3 :=
      le_trans (by norm_num) (Nat.mul_le_mul_right s (Nat.pow_le_pow_left hs8 2))
    have hdiv : M * s + 1 ≤ M ^ 2 / 50 := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    omega
  let a' : Fin K' → ZMod M := fun i ↦ chain.rayIdx ⟨i.1, by omega⟩
  have hstep' : ∀ j : Fin (K' - 1),
      a' ⟨j.1 + 1, by omega⟩ - a' ⟨j.1, by omega⟩ ∈ ({1, -1} : Set (ZMod M)) :=
    fun j ↦ chain.rayIdx_step ⟨j.1, by omega⟩
  have hdich := cycle_walk_dichotomy hM (by omega : 1 ≤ s) hsK' hMK' hstep'
  rcases hdich with
    ⟨m, center, idx₁', idx₂', hm_bound', hidx_lt', hidx_inter', hray₁', hray₂'⟩ |
    ⟨start, m, val, idx', hstart', hsm, hmono', hmem_blk', hval'⟩
  · let m₀ := min m (M / s)
    have hs_le : s ≤ M / 50 := le_trans (Nat.le_self_pow (by omega) s) hs3
    have h50 : 50 * (M / 50) ≤ M := Nat.mul_div_le M 50
    have hMs_ge : 1 ≤ M / s := by
      have h50_le : 50 ≤ M / s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega); omega
    have hm_ge1 : 1 ≤ m := by
      by_contra hm0; simp only [not_le, Nat.lt_one_iff] at hm0; subst hm0; simp at hm_bound'
    have hm₀_ge1 : 1 ≤ m₀ := le_min hm_ge1 hMs_ge
    have hm₀_bound : K ≤ M * s * m₀ := by
      by_cases hle : m ≤ M / s
      · dsimp only [m₀]; rw [Nat.min_eq_left hle]; omega
      · dsimp only [m₀]; rw [Nat.min_eq_right (Nat.le_of_not_le hle)]
        have h50s : 50 * s ≤ M := by omega
        have hlt : M < s * (M / s + 1) := Nat.lt_mul_div_succ M (by omega : 0 < s)
        have hmul : s * (M / s + 1) = s * (M / s) + s := by ring
        have h1 : M - s ≤ s * (M / s) := by omega
        have hsub_add : M - s + s = M := Nat.sub_add_cancel (by omega : s ≤ M)
        have hMs_le : M * s ≤ M * (M - s) := Nat.mul_le_mul_left M (by omega : s ≤ M - s)
        have h3 : M ^ 2 / 50 ≤ M * (M - s) := by
          refine (Nat.div_le_iff_le_mul (by norm_num)).mpr ?_
          calc M ^ 2 = M * (M - s) + M * s := by rw [sq M, ← Nat.mul_add, hsub_add]
            _ ≤ M * (M - s) + M * (M - s) := Nat.add_le_add_left hMs_le _
            _ ≤ M * (M - s) * 50 := by
              rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by norm_num)
            _ ≤ M * (M - s) * 50 + 50 - 1 := Nat.le_add_right _ 49
        calc K = M ^ 2 / 50 := rfl
          _ ≤ M * (M - s) := h3
          _ ≤ M * (s * (M / s)) := Nat.mul_le_mul_left M h1
          _ = M * s * (M / s) := by ring
    let idx₁ : Fin m₀ → Fin K := fun μ ↦ ⟨(idx₁' ⟨μ.1, by omega⟩).1, by omega⟩
    let idx₂ : Fin m₀ → Fin K := fun μ ↦ ⟨(idx₂' ⟨μ.1, by omega⟩).1, by omega⟩
    obtain ⟨S₀, hS₀_card, _, _, hS₀_ratio⟩ := zigzag_first_scenario hM hl_pos hl chain
      (by omega : 1 ≤ s) hs3 hm₀_bound
      (fun μ ↦ Fin.mk_lt_mk.mpr (Fin.mk_lt_mk.mp (hidx_lt' ⟨μ.1, by omega⟩)))
      (fun μ ↦ Fin.mk_lt_mk.mpr (Fin.mk_lt_mk.mp (hidx_inter' ⟨μ.1, by omega⟩)))
      (fun μ ↦ hray₁' ⟨μ.1, by omega⟩) (fun μ ↦ hray₂' ⟨μ.1, by omega⟩)
    let S := S₀.image (embedDyadic Q)
    have hS_card : S.card = 2 * m₀ := by
      rw [Finset.card_image_of_injective _ (embedDyadic_injective Q), hS₀_card]
    have hcard_real : (S.card : ℝ) ≤ 2 * ((M / s : ℕ) : ℝ) := by
      exact_mod_cast (by omega : S.card ≤ 2 * (M / s))
    have hMs_real : ((M / s : ℕ) : ℝ) * (s : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (by have := Nat.mul_div_le M s; nlinarith : (M / s) * s ≤ M)
    have hS_le_M23 : (S.card : ℝ) ≤ 10 * (M : ℝ) ^ ((2 : ℝ) / 3) := by
      have hsplit : (M : ℝ) = (M : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < M)]; norm_num
      have hdiv : ((M / s : ℕ) : ℝ) ≤ 5 * (M : ℝ) ^ ((2 : ℝ) / 3) := by
        refine le_of_mul_le_mul_right ?_
          (by positivity : (0 : ℝ) < (1 / 5 : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 3))
        have hmul := mul_le_mul_of_nonneg_left hs_rpow (Nat.cast_nonneg (M / s))
        nlinarith [hMs_real, hsplit]
      linarith
    have hS_sqrt : Real.sqrt (S.card : ℝ) ≤ 16 * (s : ℝ) := by
      have hM_le_s3 : (M : ℝ) ≤ 125 * (s : ℝ) ^ 3 := by
        have h5s : (M : ℝ) ^ ((1 : ℝ) / 3) ≤ 5 * (s : ℝ) := by linarith
        have h := Real.rpow_le_rpow (by positivity) h5s (by norm_num : (0 : ℝ) ≤ 3)
        rw [← Real.rpow_mul (by positivity)] at h; norm_num at h
        nlinarith [show ((5 : ℝ) * s) ^ (3 : ℝ) = 125 * (s : ℝ) ^ 3 by norm_cast; ring]
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have hdiv : ((M / s : ℕ) : ℝ) ≤ 125 * (s : ℝ) ^ 2 := by nlinarith
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hratio_eq := embedDyadic_ratio Q le S₀
    obtain ⟨hb1, hb2⟩ := ratio_bound_of_cube_root (@orderCost UnitSquare _ le S / tsp S)
      hs_rpow hS_sqrt (by rw [hratio_eq]; linarith) (by rw [hratio_eq]; linarith)
    exact ⟨S, by omega, hS_le_M23, hb1, hb2⟩
  · let m₀ := min m s
    have hm₀_ge1 : 1 ≤ m₀ := le_min (by omega) (by omega)
    have hsm₀ : s ≤ 9 * m₀ := by
      by_cases hle : m ≤ s
      · dsimp only [m₀]; rw [Nat.min_eq_left hle]; exact hsm
      · dsimp only [m₀]; rw [Nat.min_eq_right (Nat.le_of_not_le hle)]; omega
    let idx : Fin m₀ → Fin K := fun μ ↦ ⟨(idx' ⟨μ.1, by omega⟩).1, by omega⟩
    obtain ⟨S₀, hS₀_card, _, _, hS₀_ratio⟩ := zigzag_second_scenario hM hl_pos hl chain
      (by omega : 1 ≤ s) hs3 (by omega : start + s ^ 3 ≤ K) hsm₀
      (fun μ₁ μ₂ hlt ↦ Fin.mk_lt_mk.mpr (Fin.mk_lt_mk.mp (hmono' (Fin.mk_lt_mk.mpr hlt))))
      (fun μ ↦ hmem_blk' ⟨μ.1, by omega⟩)
      (fun μ ↦ by have := (hmem_blk' ⟨μ.1, by omega⟩).2; dsimp only [idx]; omega)
      (fun μ ↦ hval' ⟨μ.1, by omega⟩)
    let S := S₀.image (embedDyadic Q)
    have hS_card : S.card = 2 * m₀ := by
      rw [Finset.card_image_of_injective _ (embedDyadic_injective Q), hS₀_card]
    have hm₀_le : m₀ ≤ s := Nat.min_le_right m s
    have hcard_real : (S.card : ℝ) ≤ 2 * (s : ℝ) := by
      rw [hS_card]; exact_mod_cast (by omega : 2 * m₀ ≤ 2 * s)
    have hS_le_M23 : (S.card : ℝ) ≤ 10 * (M : ℝ) ^ ((2 : ℝ) / 3) := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      have hs3_M : (s : ℝ) ^ 3 ≤ (M : ℝ) := by exact_mod_cast le_trans hs3 (Nat.div_le_self M 50)
      have hs_r : (s : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 3) := by
        have h := Real.rpow_le_rpow (by positivity) hs3_M (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast (s : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg s)] at h
        norm_num at h; exact h
      have hle23 := Real.rpow_le_rpow_of_exponent_le hM1 (show (1 : ℝ) / 3 ≤ 2 / 3 by norm_num)
      linarith [show (0 : ℝ) ≤ (M : ℝ) ^ ((2 : ℝ) / 3) by positivity]
    have hS_sqrt : Real.sqrt (S.card : ℝ) ≤ 2 * (s : ℝ) := by
      have hs_real : (8 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs8
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hratio_eq := embedDyadic_ratio Q le S₀
    obtain ⟨hb1, hb2⟩ := ratio_bound_of_cube_root (@orderCost UnitSquare _ le S / tsp S)
      hs_rpow hS_sqrt (by rw [hratio_eq]; linarith) (by rw [hratio_eq]; linarith)
    exact ⟨S, by omega, hS_le_M23, hb1, hb2⟩
end Papers.arxiv_2412_16448
