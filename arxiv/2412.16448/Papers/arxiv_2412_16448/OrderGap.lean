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

public import Papers.arxiv_2412_16448.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erschler–Mitrofanov Order-Gap Theorem on the Unit Square

This module proves unconditionally, under standard Lean axioms, the Erschler–Mitrofanov (2023)
order-gap dichotomy `ErschlerMitrofanovOrderGap` on `UnitSquare = [0, 1]^2`: for every linear
order `le` on `UnitSquare`, either `OR_≤(n) = O(log n)` for all `n ≥ 2` or `OR_≤(n) = Ω(n)` for
all `n ≥ 2`.

## Proof overview

We split on a bounded-alternation property `HasBoundedAlternation le`:
1. If `¬ HasBoundedAlternation le`, then for every `n ≥ 2` there exist well-separated balls of
   radius `r` around points `x, y ∈ [0, 1]^2` (`dist x y ≥ 10 n r`) containing an alternating
   sequence of length `n`, giving `orderCost S / tsp S ≥ n / 4`.
2. If `HasBoundedAlternation le` holds with parameters `(C, K)`, then at each dyadic scale
   `d = T / 2^j` (`T = tsp S`), a greedy grid-cell counting argument bounds the number of occupied
   grid cells of side `δ = d / (8 C)` by `O(T / δ)` and bounded alternation limits each ordered
   pair of nearby cells to at most `K` edges of length in `(d / 2, d]`. Summing over
   `O(log n)` dyadic scales yields `orderCost S ≤ C_tot * Real.log n * tsp S`.

## Main declarations

- `Papers.arxiv_2412_16448.erschler_mitrofanov_order_gap`: unconditional proof of the
  Erschler–Mitrofanov order-gap theorem on `UnitSquare`.
-/

public section

namespace Papers.arxiv_2412_16448

/-! ### Path-cost splitting and summation helpers -/

private noncomputable def sortWith (le : LinearOrder UnitSquare) (S : Finset UnitSquare) :
    List UnitSquare :=
  @Finset.sort UnitSquare S le.le le.toDecidableLE
    ⟨fun {a} {b} {c} ↦ le.le_trans a b c⟩ ⟨fun {a} {b} ↦ le.le_antisymm a b⟩ ⟨le.le_total⟩

private theorem orderCost_eq (le : LinearOrder UnitSquare) (S : Finset UnitSquare) :
    @orderCost UnitSquare _ le S = pathCost (sortWith le S) := rfl

private theorem mem_sortWith (le : LinearOrder UnitSquare) (S : Finset UnitSquare)
    (x : UnitSquare) : x ∈ sortWith le S ↔ x ∈ S :=
  @Finset.mem_sort UnitSquare S le.le le.toDecidableLE _ _ _ x

private theorem pairwise_sortWith (le : LinearOrder UnitSquare) (S : Finset UnitSquare) :
    (sortWith le S).Pairwise le.le :=
  @Finset.pairwise_sort UnitSquare S le.le le.toDecidableLE _ _ _

private theorem nodup_sortWith (le : LinearOrder UnitSquare) (S : Finset UnitSquare) :
    (sortWith le S).Nodup :=
  @Finset.sort_nodup UnitSquare S le.le le.toDecidableLE _ _ _

private theorem length_sortWith (le : LinearOrder UnitSquare) (S : Finset UnitSquare) :
    (sortWith le S).length = S.card :=
  @Finset.length_sort UnitSquare S le.le le.toDecidableLE _ _ _

private theorem pathCost_append {α : Type*} [MetricSpace α] (L₁ L₂ : List α)
    (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) :
    pathCost (L₁ ++ L₂) = pathCost L₁ + dist (L₁.getLast h₁) (L₂.head h₂) + pathCost L₂ := by
  induction L₁ with
  | nil => exact absurd rfl h₁
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases L₂ with
      | nil => exact absurd rfl h₂
      | cons b bs =>
        simp [pathCost_cons_cons, pathCost_singleton]
    | cons b ys =>
      have hne : b :: ys ≠ [] := List.cons_ne_nil _ _
      simp only [List.cons_append, pathCost_cons_cons, List.getLast_cons hne]
      have hih := ih hne
      simp only [List.cons_append] at hih
      rw [hih]
      ring

private theorem pathCost_take_add_drop {α : Type*} [MetricSpace α] :
    ∀ (k : ℕ) (L : List α), k < L.length →
      pathCost L = pathCost (L.take (k + 1)) + pathCost (L.drop k)
  | 0, [], h => by simp at h
  | 0, x :: xs, _ => by simp
  | k + 1, [], h => by simp at h
  | k + 1, [_], h => by simp at h
  | k + 1, x :: y :: xs, h => by
    have hk : k < (y :: xs).length := by simpa using h
    have htake : (x :: y :: xs).take (k + 2) = x :: y :: xs.take k := rfl
    have hdrop : (x :: y :: xs).drop (k + 1) = (y :: xs).drop k := rfl
    rw [htake, hdrop, pathCost_cons_cons, pathCost_cons_cons]
    have ih := pathCost_take_add_drop k (y :: xs) hk
    change pathCost (y :: xs) = pathCost (y :: xs.take k) + pathCost ((y :: xs).drop k) at ih
    linarith

private theorem dist_head_getLast_le_pathCost {α : Type*} [MetricSpace α] :
    ∀ (L : List α) (h : L ≠ []), dist (L.head h) (L.getLast h) ≤ pathCost L
  | [], h => absurd rfl h
  | [x], _ => by simp
  | x :: y :: xs, _ => by
    have hne : y :: xs ≠ [] := List.cons_ne_nil _ _
    simp only [List.head_cons, List.getLast_cons hne, pathCost_cons_cons]
    have ih := dist_head_getLast_le_pathCost (y :: xs) hne
    simp only [List.head_cons] at ih
    exact (dist_triangle x y _).trans (add_le_add_right ih _)

private theorem pathCost_le_of_forall_dist_le {α : Type*} [MetricSpace α]
    (L : List α) {c : ℝ} (hdist : ∀ x ∈ L, ∀ y ∈ L, dist x y ≤ c) :
    pathCost L ≤ ((L.length - 1 : ℕ) : ℝ) * c := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [pathCost_cons_cons]
      have hxy : dist x y ≤ c :=
        hdist x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have ih' := ih (fun a ha b hb ↦
        hdist a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      simp only [List.length_cons, Nat.add_sub_cancel] at ih' ⊢
      have hlen : ((ys.length + 1 : ℕ) : ℝ) = (ys.length : ℝ) + 1 := by push_cast; ring
      rw [hlen]
      linarith

private theorem pathCost_eq_sum_fin {α : Type*} [MetricSpace α] :
    ∀ (L : List α),
      pathCost L = ∑ i : Fin (L.length - 1), dist (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega))
  | [] => by simp
  | [_] => by simp
  | x :: y :: xs => by
    rw [pathCost_cons_cons, pathCost_eq_sum_fin (y :: xs)]
    simp only [List.length_cons, Nat.add_one_sub_one]
    rw [Fin.sum_univ_succ]
    simp

private theorem exists_tsp_tour (S : Finset UnitSquare) :
    ∃ L : List UnitSquare, pathCost L = tsp S ∧ ∀ z ∈ S, z ∈ L := by
  classical
  let f : (Fin S.card ≃ S) → ℝ :=
    fun σ ↦ pathCost (List.ofFn fun i ↦ (σ i : UnitSquare))
  let img : Finset ℝ := Finset.univ.image f
  have hne_equiv : Nonempty (Fin S.card ≃ S) := ⟨(S.equivFin).symm⟩
  have himg_ne : img.Nonempty := by
    rcases hne_equiv with ⟨σ⟩
    exact ⟨f σ, Finset.mem_image_of_mem f (Finset.mem_univ σ)⟩
  let m : ℝ := img.min' himg_ne
  rcases Finset.mem_image.mp (Finset.min'_mem img himg_ne) with ⟨σ, _, hσ⟩
  have hm_eq : m = tsp S := by
    apply le_antisymm
    · apply le_csInf
      · rcases hne_equiv with ⟨τ⟩
        exact ⟨f τ, τ, rfl⟩
      · rintro r ⟨τ, rfl⟩
        exact Finset.min'_le img (f τ) (Finset.mem_image_of_mem f (Finset.mem_univ τ))
    · apply csInf_le
      · refine ⟨0, ?_⟩
        rintro r ⟨τ, rfl⟩
        exact pathCost_nonneg _
      · exact ⟨σ, hσ.symm⟩
  refine ⟨List.ofFn fun i : Fin S.card ↦ (σ i : UnitSquare), hσ.trans hm_eq, ?_⟩
  intro z hz
  rw [List.mem_ofFn]
  exact ⟨σ.symm ⟨z, hz⟩, by simp⟩

/-! ### Bounded-alternation dichotomy predicate -/

private def HasBoundedAlternation (le : LinearOrder UnitSquare) : Prop :=
  ∃ (C : ℝ) (K : ℕ), 4 ≤ C ∧ 1 ≤ K ∧
    ∀ (r : ℝ), 0 < r → ∀ (x y : UnitSquare), C * r ≤ dist x y →
      ¬ ∃ (a b : Fin K → UnitSquare),
        (∀ i, dist (a i) x ≤ r) ∧
        (∀ i, dist (b i) y ≤ r) ∧
        (∀ i, @LT.lt UnitSquare le.toLT (a i) (b i)) ∧
        (∀ (i : Fin K) (hi : i.1 + 1 < K),
          @LT.lt UnitSquare le.toLT (b i) (a ⟨i.1 + 1, hi⟩))

/-! ### Branch 2: Unbounded alternation implies linear order ratio -/

private theorem length_filter_even_add_odd {n : ℕ} (l : List (Fin n)) :
    (l.filter (fun k ↦ k.1 % 2 == 0)).length + (l.filter (fun k ↦ k.1 % 2 == 1)).length =
      l.length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.filter_cons, List.length_cons]
    have hmod : a.1 % 2 = 0 ∨ a.1 % 2 = 1 := Nat.mod_two_eq_zero_or_one a.1
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

private theorem linear_lower_bound_of_not_hasBoundedAlternation
    (le : LinearOrder UnitSquare) (hba : ¬ HasBoundedAlternation le) :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 2 ≤ n →
      c * (n : ℝ) ≤ @orderRatio UnitSquare inferInstance le n := by
  refine ⟨1 / 4, by norm_num, fun n hn ↦ ?_⟩
  unfold HasBoundedAlternation at hba
  push Not at hba
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases hba (10 * (n : ℝ)) n (by linarith) (by omega) with
    ⟨r, hr, x, y, hsep, a, b, ha, hb, hab, hba_step⟩
  let f : Fin n → UnitSquare := fun k ↦
    if k.1 % 2 = 0 then a ⟨k.1 / 2, by omega⟩ else b ⟨k.1 / 2, by omega⟩
  have hf_step : ∀ (k : ℕ) (hk : k + 1 < n),
      le.lt (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩) := by
    intro k hk
    dsimp [f]
    by_cases hmod : k % 2 = 0
    · have hmod1 : ¬ ((k + 1) % 2 = 0) := by omega
      simp only [hmod, ↓reduceIte, hmod1]
      have hidx : (⟨(k + 1) / 2, by omega⟩ : Fin n) = ⟨k / 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
      exact hab ⟨k / 2, by omega⟩
    · have hmod1 : (k + 1) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte, hmod1]
      have hk2 : k / 2 + 1 < n := by omega
      have hidx : (⟨(k + 1) / 2, by omega⟩ : Fin n) = ⟨k / 2 + 1, hk2⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
      exact hba_step ⟨k / 2, by omega⟩ hk2
  have hf_strict : ∀ i j : Fin n, i < j → le.lt (f i) (f j) := by
    intro i j hij
    have haux : ∀ d : ℕ, ∀ (k : ℕ) (hk : k + d + 1 < n),
        le.lt (f ⟨k, by omega⟩) (f ⟨k + d + 1, hk⟩) := by
      intro d
      induction d with
      | zero => intro k hk; exact hf_step k hk
      | succ d ih =>
        intro k hk
        exact @lt_trans UnitSquare le.toPreorder _ _ _ (ih k (by omega)) (hf_step (k + d + 1) hk)
    have hlt_ij : i.1 < j.1 := hij
    have hi_eq : (⟨i.1, by omega⟩ : Fin n) = i := Fin.ext rfl
    have hj_eq : (⟨i.1 + (j.1 - i.1 - 1) + 1, by omega⟩ : Fin n) = j :=
      Fin.ext (by dsimp; omega)
    have hres := haux (j.1 - i.1 - 1) i.1 (by omega)
    rwa [hi_eq, hj_eq] at hres
  have hf_inj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd (hij ▸ hf_strict i j hlt) (@lt_irrefl UnitSquare le.toPreorder _)
    · rfl
    · exact absurd (hij ▸ hf_strict j i hgt) (@lt_irrefl UnitSquare le.toPreorder _)
  let S : Finset UnitSquare := Finset.univ.image f
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hsort : sortWith le S = List.ofFn f := by
    have hnd1 : (sortWith le S).Nodup := nodup_sortWith le S
    have hnd2 : (List.ofFn f).Nodup := List.nodup_ofFn.mpr hf_inj
    have hperm : (sortWith le S).Perm (List.ofFn f) := by
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
      intro z
      rw [mem_sortWith, List.mem_ofFn]
      simp [S, eq_comm]
    have hpw1 : (sortWith le S).Pairwise le.le := pairwise_sortWith le S
    have hpw2 : (List.ofFn f).Pairwise le.le :=
      List.pairwise_ofFn.mpr fun i j hij ↦
        @le_of_lt UnitSquare le.toPreorder _ _ (hf_strict i j hij)
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le.le_antisymm _ _ h1 h2) hpw1 hpw2
  have hdist_pos : 0 < dist x y := lt_of_lt_of_le (by positivity) hsep
  have hord_lb : ((n : ℝ) - 1) * ((9 / 10) * dist x y) ≤ @orderCost UnitSquare _ le S := by
    rw [orderCost_eq, hsort, pathCost_eq_sum_fin]
    have hstep_lb : ∀ i : Fin ((List.ofFn f).length - 1),
        (9 / 10) * dist x y ≤
          dist ((List.ofFn f)[i.1]'(by omega)) ((List.ofFn f)[i.1 + 1]'(by omega)) := by
      intro i
      have hlen_ofFn : (List.ofFn f).length = n := List.length_ofFn
      have hi1 : i.1 < n := by have := i.2; omega
      have hi2 : i.1 + 1 < n := by have := i.2; omega
      rw [List.getElem_ofFn, List.getElem_ofFn]
      have htri : dist x y - 2 * r ≤ dist (f ⟨i.1, hi1⟩) (f ⟨i.1 + 1, hi2⟩) := by
        dsimp [f]
        by_cases hmod : i.1 % 2 = 0
        · have hmod1 : ¬ ((i.1 + 1) % 2 = 0) := by omega
          simp only [hmod, ↓reduceIte, hmod1]
          have h1 := ha ⟨i.1 / 2, by omega⟩
          have h2 := hb ⟨(i.1 + 1) / 2, by omega⟩
          have h3 := dist_triangle x (a ⟨i.1 / 2, by omega⟩) (b ⟨(i.1 + 1) / 2, by omega⟩)
          have h4 := dist_triangle x (b ⟨(i.1 + 1) / 2, by omega⟩) y
          rw [dist_comm x (a _)] at h3
          linarith
        · have hmod1 : (i.1 + 1) % 2 = 0 := by omega
          simp only [hmod, ↓reduceIte, hmod1]
          have h1 := hb ⟨i.1 / 2, by omega⟩
          have h2 := ha ⟨(i.1 + 1) / 2, by omega⟩
          have h3 := dist_triangle y (b ⟨i.1 / 2, by omega⟩) (a ⟨(i.1 + 1) / 2, by omega⟩)
          have h4 := dist_triangle y (a ⟨(i.1 + 1) / 2, by omega⟩) x
          rw [dist_comm y (b _)] at h3
          rw [dist_comm y x] at h4
          linarith
      have h2r : 2 * r ≤ (1 / 10) * dist x y := by nlinarith
      linarith
    calc
      ((n : ℝ) - 1) * ((9 / 10) * dist x y)
          = ∑ _i : Fin ((List.ofFn f).length - 1), (9 / 10) * dist x y := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, List.length_ofFn, nsmul_eq_mul]
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hsub]
      _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ hstep_lb i)
  let L_even : List UnitSquare :=
    ((List.finRange n).filter (fun k ↦ k.1 % 2 == 0)).map f
  let L_odd : List UnitSquare :=
    ((List.finRange n).filter (fun k ↦ k.1 % 2 == 1)).map f
  let L : List UnitSquare := L_even ++ L_odd
  have hcov : ∀ z ∈ S, z ∈ L := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    rw [List.mem_append]
    rcases Nat.mod_two_eq_zero_or_one k.1 with h0 | h1
    · left
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange k, by simp [h0]⟩)
    · right
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange k, by simp [h1]⟩)
  have heven_ne : L_even ≠ [] := by
    intro hemp
    have h0 : f ⟨0, by omega⟩ ∈ L_even :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange _, by simp⟩)
    rw [hemp] at h0
    simp at h0
  have hodd_ne : L_odd ≠ [] := by
    intro hemp
    have h1 : f ⟨1, by omega⟩ ∈ L_odd :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange _, by simp⟩)
    rw [hemp] at h1
    simp at h1
  have heven_near : ∀ p ∈ L_even, dist p x ≤ r := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
    have hmod : k.1 % 2 = 0 := by simpa using (List.mem_filter.mp hk).2
    simpa [f, hmod] using ha ⟨k.1 / 2, by omega⟩
  have hodd_near : ∀ p ∈ L_odd, dist p y ≤ r := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
    have hmod : k.1 % 2 = 1 := by simpa using (List.mem_filter.mp hk).2
    have hne0 : ¬ (k.1 % 2 = 0) := by omega
    simpa [f, hne0] using hb ⟨k.1 / 2, by omega⟩
  have heven_cost : pathCost L_even ≤ ((L_even.length - 1 : ℕ) : ℝ) * (2 * r) :=
    pathCost_le_of_forall_dist_le L_even (fun p hp q hq ↦ by
      have := dist_triangle p x q
      rw [dist_comm x q] at this
      linarith [heven_near p hp, heven_near q hq])
  have hodd_cost : pathCost L_odd ≤ ((L_odd.length - 1 : ℕ) : ℝ) * (2 * r) :=
    pathCost_le_of_forall_dist_le L_odd (fun p hp q hq ↦ by
      have := dist_triangle p y q
      rw [dist_comm y q] at this
      linarith [hodd_near p hp, hodd_near q hq])
  have hbridge : dist (L_even.getLast heven_ne) (L_odd.head hodd_ne) ≤ dist x y + 2 * r := by
    have h1 := heven_near _ (List.getLast_mem heven_ne)
    have h2 := hodd_near _ (List.head_mem hodd_ne)
    have h3 := dist_triangle (L_even.getLast heven_ne) x (L_odd.head hodd_ne)
    have h4 := dist_triangle x y (L_odd.head hodd_ne)
    rw [dist_comm y _] at h4
    linarith
  have hlen_sum : L_even.length + L_odd.length = n := by
    simp only [L_even, L_odd, List.length_map]
    simpa [List.length_finRange] using length_filter_even_add_odd (List.finRange n)
  have hlen_even : 1 ≤ L_even.length := List.length_pos_of_ne_nil heven_ne
  have hlen_odd : 1 ≤ L_odd.length := List.length_pos_of_ne_nil hodd_ne
  have htsp_ub : tsp S ≤ (12 / 10) * dist x y := by
    have hlen_real :
        ((L_even.length - 1 : ℕ) : ℝ) + ((L_odd.length - 1 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub hlen_even, Nat.cast_sub hlen_odd, Nat.cast_one]
      have hcast : (L_even.length : ℝ) + (L_odd.length : ℝ) = (n : ℝ) := by exact_mod_cast hlen_sum
      linarith
    have hcost : pathCost L ≤ (12 / 10) * dist x y := by
      rw [show L = L_even ++ L_odd from rfl, pathCost_append L_even L_odd heven_ne hodd_ne]
      have hsum_cost : pathCost L_even + pathCost L_odd ≤ ((n : ℝ) - 2) * (2 * r) := by
        nlinarith
      nlinarith
    exact (tsp_le_pathCost hcov).trans hcost
  have htsp_pos : 0 < tsp S := tsp_pos_of_two_le_card (by omega)
  have hratio : (1 / 4) * (n : ℝ) ≤ @orderCost UnitSquare _ le S / tsp S := by
    rw [le_div_iff₀ htsp_pos]
    have hcoeff : (1 / 4) * (n : ℝ) * ((12 / 10) * dist x y) ≤
        ((n : ℝ) - 1) * ((9 / 10) * dist x y) := by
      nlinarith
    calc
      (1 / 4) * (n : ℝ) * tsp S
          ≤ (1 / 4) * (n : ℝ) * ((12 / 10) * dist x y) := by gcongr
      _ ≤ ((n : ℝ) - 1) * ((9 / 10) * dist x y) := hcoeff
      _ ≤ @orderCost UnitSquare _ le S := hord_lb
  exact hratio.trans (@div_le_orderRatio UnitSquare inferInstance le n S (by omega))

/-! ### Branch 1: Bounded alternation implies logarithmic order ratio -/

private noncomputable def gridCell (δ : ℝ) (p : UnitSquare) : ℤ × ℤ :=
  (⌊p.1 0 / δ⌋, ⌊p.1 1 / δ⌋)

private theorem abs_sub_coord_zero_le_dist (p q : UnitSquare) :
    |p.1 0 - q.1 0| ≤ dist p q := by
  rw [dist_unitSquare_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private theorem abs_sub_coord_one_le_dist (p q : UnitSquare) :
    |p.1 1 - q.1 1| ≤ dist p q := by
  rw [dist_unitSquare_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private theorem abs_sub_le_of_floor_div_eq {a b δ : ℝ} (hδ : 0 < δ)
    (h : ⌊a / δ⌋ = ⌊b / δ⌋) : |a - b| ≤ δ := by
  have ha1 : (⌊a / δ⌋ : ℝ) ≤ a / δ := Int.floor_le _
  have ha2 : a / δ < (⌊a / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hb1 : (⌊a / δ⌋ : ℝ) ≤ b / δ := by rw [h]; exact Int.floor_le _
  have hb2 : b / δ < (⌊a / δ⌋ : ℝ) + 1 := by rw [h]; exact Int.lt_floor_add_one _
  have hab : |a / δ - b / δ| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  rw [← sub_div, abs_div, abs_of_pos hδ, div_le_one hδ] at hab
  exact hab

private theorem dist_le_two_mul_of_gridCell_eq {δ : ℝ} (hδ : 0 < δ) {p q : UnitSquare}
    (h : gridCell δ p = gridCell δ q) : dist p q ≤ 2 * δ := by
  have h0 : |p.1 0 - q.1 0| ≤ δ :=
    abs_sub_le_of_floor_div_eq hδ (congrArg Prod.fst h)
  have h1 : |p.1 1 - q.1 1| ≤ δ :=
    abs_sub_le_of_floor_div_eq hδ (congrArg Prod.snd h)
  have h0sq : (p.1 0 - q.1 0) ^ 2 ≤ δ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h0 2
    rwa [sq_abs] at this
  have h1sq : (p.1 1 - q.1 1) ^ 2 ≤ δ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs] at this
  rw [dist_unitSquare_eq]
  calc
    Real.sqrt ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2)
        ≤ Real.sqrt ((2 * δ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = 2 * δ := Real.sqrt_sq (by positivity)

private theorem floor_div_mem_Icc_of_abs_sub_lt {a b δ : ℝ} (hδ : 0 < δ)
    (h : |a - b| < δ) : ⌊b / δ⌋ ∈ Finset.Icc (⌊a / δ⌋ - 1) (⌊a / δ⌋ + 1) := by
  rw [Finset.mem_Icc]
  have hab := abs_sub_lt_iff.mp h
  have hdiv1 : a / δ - 1 < b / δ := by
    have : (a - b) / δ < 1 := (div_lt_one hδ).mpr hab.1
    rw [sub_div] at this
    linarith
  have hdiv2 : b / δ < a / δ + 1 := by
    have : (b - a) / δ < 1 := (div_lt_one hδ).mpr hab.2
    rw [sub_div] at this
    linarith
  have ha1 : (⌊a / δ⌋ : ℝ) ≤ a / δ := Int.floor_le _
  have ha2 : a / δ < (⌊a / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · exact Int.le_floor.mpr (by push_cast; linarith)
  · have hlt : ⌊b / δ⌋ < ⌊a / δ⌋ + 2 := Int.floor_lt.mpr (by push_cast; linarith)
    omega

private theorem gridCell_ball_card_le_nine {δ : ℝ} (hδ : 0 < δ) (x : UnitSquare)
    (L : List UnitSquare) (hball : ∀ y ∈ L, dist x y < δ) :
    (L.map (gridCell δ)).toFinset.card ≤ 9 := by
  let a : ℤ := ⌊x.1 0 / δ⌋
  let b : ℤ := ⌊x.1 1 / δ⌋
  let box : Finset (ℤ × ℤ) := Finset.Icc (a - 1) (a + 1) ×ˢ Finset.Icc (b - 1) (b + 1)
  have hsub : (L.map (gridCell δ)).toFinset ⊆ box := by
    intro u hu
    rw [List.mem_toFinset, List.mem_map] at hu
    rcases hu with ⟨y, hy, rfl⟩
    have hd : dist x y < δ := hball y hy
    have h0 : |x.1 0 - y.1 0| < δ := (abs_sub_coord_zero_le_dist x y).trans_lt hd
    have h1 : |x.1 1 - y.1 1| < δ := (abs_sub_coord_one_le_dist x y).trans_lt hd
    exact Finset.mem_product.mpr
      ⟨floor_div_mem_Icc_of_abs_sub_lt hδ h0, floor_div_mem_Icc_of_abs_sub_lt hδ h1⟩
  have hcard : box.card = 9 := by
    simp only [box, Finset.card_product, Int.card_Icc]
    have h1 : (a + 1 + 1 - (a - 1)).toNat = 3 := by omega
    have h2 : (b + 1 + 1 - (b - 1)).toNat = 3 := by omega
    rw [h1, h2]
  exact (Finset.card_le_card hsub).trans hcard.le

private theorem gridCell_path_card_le {δ : ℝ} (hδ : 0 < δ) (L : List UnitSquare) :
    ((L.map (gridCell δ)).toFinset.card : ℝ) ≤ 9 * (pathCost L / δ + 1) := by
  classical
  suffices ∀ n : ℕ, ∀ M : List UnitSquare, M.length = n →
      ((M.map (gridCell δ)).toFinset.card : ℝ) ≤ 9 * (pathCost M / δ + 1) from
    this L.length L rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hMlen
    match M with
    | [] =>
      simp only [List.map_nil, List.toFinset_nil, Finset.card_empty, Nat.cast_zero,
        pathCost_nil, zero_div, zero_add, mul_one]
      norm_num
    | x :: xs =>
      let L' : List UnitSquare := x :: xs
      by_cases hall : ∀ y ∈ L', dist x y < δ
      · have h9 : ((L'.map (gridCell δ)).toFinset.card : ℝ) ≤ 9 := by
          exact_mod_cast gridCell_ball_card_le_nine hδ x L' hall
        have hnn : 0 ≤ pathCost L' / δ := div_nonneg (pathCost_nonneg L') hδ.le
        linarith
      · push Not at hall
        rcases hall with ⟨y, hy, hxy⟩
        rcases List.getElem_of_mem hy with ⟨j, hj, rfl⟩
        have hex : ∃ k : ℕ, ∃ hk : k < L'.length, δ ≤ dist x L'[k] := ⟨j, hj, hxy⟩
        let k : ℕ := Nat.find hex
        have hk_spec : ∃ hk : k < L'.length, δ ≤ dist x L'[k] := Nat.find_spec hex
        rcases hk_spec with ⟨hk_lt, hk_dist⟩
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          have hkeq : k = 0 := by omega
          simp only [hkeq, L', List.getElem_cons_zero, dist_self] at hk_dist
          linarith
        have htake_ball : ∀ z ∈ L'.take k, dist x z < δ := by
          intro z hz
          rcases List.getElem_of_mem hz with ⟨m, hm, rfl⟩
          have hmlen : m < k := by
            rw [List.length_take] at hm
            omega
          have hmlt : m < L'.length := lt_trans hmlen hk_lt
          rw [List.getElem_take]
          by_contra hge
          push Not at hge
          exact Nat.find_min hex hmlen ⟨hmlt, hge⟩
        have hcard_take : ((L'.take k).map (gridCell δ)).toFinset.card ≤ 9 :=
          gridCell_ball_card_le_nine hδ x (L'.take k) htake_ball
        have hdrop_lt : (L'.drop k).length < n := by
          rw [List.length_drop]
          have hL'len : L'.length = n := hMlen
          omega
        have hcard_drop :
            (((L'.drop k).map (gridCell δ)).toFinset.card : ℝ) ≤
              9 * (pathCost (L'.drop k) / δ + 1) :=
          ih (L'.drop k).length hdrop_lt (L'.drop k) rfl
        have hsub_union :
            (L'.map (gridCell δ)).toFinset ⊆
              ((L'.take k).map (gridCell δ)).toFinset ∪
                ((L'.drop k).map (gridCell δ)).toFinset := by
          intro u hu
          rw [List.mem_toFinset, ← List.take_append_drop k L', List.map_append,
            List.mem_append] at hu
          rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
          exact hu
        have hcard_add :
            ((L'.map (gridCell δ)).toFinset.card : ℝ) ≤
              (((L'.take k).map (gridCell δ)).toFinset.card : ℝ) +
              (((L'.drop k).map (gridCell δ)).toFinset.card : ℝ) := by
          have hnat :
              (L'.map (gridCell δ)).toFinset.card ≤
                ((L'.take k).map (gridCell δ)).toFinset.card +
                ((L'.drop k).map (gridCell δ)).toFinset.card :=
            (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
          exact_mod_cast hnat
        have htake1_ne : L'.take (k + 1) ≠ [] := by
          intro hemp
          have := congrArg List.length hemp
          rw [List.length_take] at this
          simp only [List.length_nil] at this
          omega
        have hhead : (L'.take (k + 1)).head htake1_ne = x := by
          simp [L']
        have hlast : (L'.take (k + 1)).getLast htake1_ne = L'[k]'hk_lt := by
          rw [List.getLast_eq_getElem]
          have hlen1 : (L'.take (k + 1)).length = k + 1 := by
            rw [List.length_take]
            omega
          simp [hlen1]
        have htake_cost : δ ≤ pathCost (L'.take (k + 1)) := by
          have h := dist_head_getLast_le_pathCost (L'.take (k + 1)) htake1_ne
          rw [hhead, hlast] at h
          exact hk_dist.trans h
        have hsplit : pathCost L' = pathCost (L'.take (k + 1)) + pathCost (L'.drop k) :=
          pathCost_take_add_drop k L' hk_lt
        have hdiv_step : pathCost (L'.drop k) / δ + 1 ≤ pathCost L' / δ := by
          have h1 : (pathCost (L'.drop k) + δ) / δ ≤ pathCost L' / δ :=
            div_le_div_of_nonneg_right (by linarith) hδ.le
          rw [add_div, div_self hδ.ne'] at h1
          exact h1
        have hcard_take_real : (((L'.take k).map (gridCell δ)).toFinset.card : ℝ) ≤ 9 := by
          exact_mod_cast hcard_take
        linarith

private theorem floor_div_mem_Icc_of_abs_sub_le {a b δ C : ℝ} {B : ℤ} (hδ : 0 < δ)
    (hBC : 8 * C + 1 ≤ (B : ℝ)) (h : |a - b| ≤ 8 * C * δ) :
    ⌊b / δ⌋ ∈ Finset.Icc (⌊a / δ⌋ - B) (⌊a / δ⌋ + B) := by
  rw [Finset.mem_Icc]
  have hab := abs_sub_le_iff.mp h
  have hdiv1 : a / δ - 8 * C ≤ b / δ := by
    have : (a - b) / δ ≤ 8 * C := (div_le_iff₀ hδ).mpr hab.1
    rw [sub_div] at this
    linarith
  have hdiv2 : b / δ ≤ a / δ + 8 * C := by
    have : (b - a) / δ ≤ 8 * C := (div_le_iff₀ hδ).mpr hab.2
    rw [sub_div] at this
    linarith
  have ha1 : (⌊a / δ⌋ : ℝ) ≤ a / δ := Int.floor_le _
  have ha2 : a / δ < (⌊a / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hb1 : (⌊b / δ⌋ : ℝ) ≤ b / δ := Int.floor_le _
  have hb2 : b / δ < (⌊b / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · have hlt : (⌊a / δ⌋ - B : ℤ) < ⌊b / δ⌋ + 1 := by
      have : ((⌊a / δ⌋ - B : ℤ) : ℝ) < ((⌊b / δ⌋ + 1 : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    omega
  · have hlt : (⌊b / δ⌋ : ℤ) < ⌊a / δ⌋ + B := by
      have : ((⌊b / δ⌋ : ℤ) : ℝ) < ((⌊a / δ⌋ + B : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    omega

private theorem single_scale_edge_card_le
    (le : LinearOrder UnitSquare) {C : ℝ} {K : ℕ} (hC4 : 4 ≤ C) (hK1 : 1 ≤ K)
    (hnoalt : ∀ (r : ℝ), 0 < r → ∀ (x y : UnitSquare), C * r ≤ dist x y →
      ¬ ∃ (a b : Fin K → UnitSquare),
        (∀ i, dist (a i) x ≤ r) ∧
        (∀ i, dist (b i) y ≤ r) ∧
        (∀ i, @LT.lt UnitSquare le.toLT (a i) (b i)) ∧
        (∀ (i : Fin K) (hi : i.1 + 1 < K),
          @LT.lt UnitSquare le.toLT (b i) (a ⟨i.1 + 1, hi⟩)))
    {S : Finset UnitSquare} {L_tsp : List UnitSquare}
    (hL_cost : pathCost L_tsp = tsp S) (hL_cov : ∀ z ∈ S, z ∈ L_tsp)
    (s : Fin S.card → UnitSquare) (hs_strict : ∀ i j : Fin S.card, i < j →
      @LT.lt UnitSquare le.toLT (s i) (s j))
    (hs_mem : ∀ i : Fin S.card, s i ∈ S)
    {d : ℝ} (hd_pos : 0 < d) (hdT : d ≤ tsp S) :
    let B : ℤ := Int.ceil (8 * C) + 1
    let E_d : Finset (Fin (S.card - 1)) := Finset.univ.filter fun i ↦
      d / 2 < dist (s ⟨i.1, by omega⟩) (s ⟨i.1 + 1, by omega⟩) ∧
      dist (s ⟨i.1, by omega⟩) (s ⟨i.1 + 1, by omega⟩) ≤ d
    (E_d.card : ℝ) ≤ 144 * C * ((2 * B.toNat + 1 : ℕ) : ℝ) ^ 2 * (K : ℝ) * (tsp S / d) := by
  classical
  intro B E_d
  let r : ℝ := d / (4 * C)
  let δ : ℝ := d / (8 * C)
  have hr_pos : 0 < r := by positivity
  have hδ_pos : 0 < δ := by positivity
  have h2δ : 2 * δ = r := by dsimp [r, δ]; field_simp; ring
  have h8Cδ : 8 * C * δ = d := by dsimp [δ]; field_simp
  have hCr : C * r = d / 4 := by dsimp [r]; field_simp
  have hBC : 8 * C + 1 ≤ (B : ℝ) := by
    dsimp [B]
    push_cast
    linarith [Int.le_ceil (8 * C)]
  have hB_nonneg : 0 ≤ B := by
    have : (0 : ℝ) ≤ (B : ℝ) := by linarith
    exact_mod_cast this
  let G : Finset (ℤ × ℤ) := S.image (gridCell δ)
  have hG_sub : G ⊆ (L_tsp.map (gridCell δ)).toFinset := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨z, hL_cov z hz, rfl⟩
  have hG_card : (G.card : ℝ) ≤ 144 * C * (tsp S / d) := by
    have h1 : (G.card : ℝ) ≤ ((L_tsp.map (gridCell δ)).toFinset.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hG_sub
    have h2 : ((L_tsp.map (gridCell δ)).toFinset.card : ℝ) ≤ 9 * (tsp S / δ + 1) := by
      rw [← hL_cost]
      exact gridCell_path_card_le hδ_pos L_tsp
    have hTδ : 1 ≤ tsp S / δ := by
      rw [one_le_div hδ_pos]
      have hδd : δ ≤ d := by
        dsimp [δ]
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have hTδ_eq : tsp S / δ = 8 * C * (tsp S / d) := by
      dsimp [δ]
      field_simp
    calc
      (G.card : ℝ) ≤ 9 * (tsp S / δ + 1) := h1.trans h2
      _ ≤ 18 * (tsp S / δ) := by linarith
      _ = 144 * C * (tsp S / d) := by rw [hTδ_eq]; ring
  let N : ℤ × ℤ → Finset (ℤ × ℤ) := fun u ↦
    Finset.Icc (u.1 - B) (u.1 + B) ×ˢ Finset.Icc (u.2 - B) (u.2 + B)
  have hN_card : ∀ u : ℤ × ℤ, (N u).card = (2 * B.toNat + 1) ^ 2 := by
    intro u
    simp only [N, Finset.card_product, Int.card_Icc, sq]
    have h1 : (u.1 + B + 1 - (u.1 - B)).toNat = 2 * B.toNat + 1 := by omega
    have h2 : (u.2 + B + 1 - (u.2 - B)).toNat = 2 * B.toNat + 1 := by omega
    rw [h1, h2]
  let F : ℤ × ℤ → ℤ × ℤ → Finset (Fin (S.card - 1)) := fun u v ↦
    E_d.filter fun i ↦
      gridCell δ (s ⟨i.1, by omega⟩) = u ∧ gridCell δ (s ⟨i.1 + 1, by omega⟩) = v
  have hF_card : ∀ u v : ℤ × ℤ, (F u v).card ≤ K := by
    intro u v
    by_contra hgt
    push Not at hgt
    have hK_le : K ≤ (F u v).card := by omega
    let emb : Fin (F u v).card ↪o Fin (S.card - 1) := (F u v).orderEmbOfFin rfl
    let idx : Fin K → Fin (S.card - 1) := fun m ↦ emb ⟨m.1, by omega⟩
    have hidx_mem : ∀ m : Fin K, idx m ∈ F u v := fun m ↦
      (F u v).orderEmbOfFin_mem rfl ⟨m.1, by omega⟩
    have hidx_lt : ∀ {m₁ m₂ : Fin K}, m₁ < m₂ → (idx m₁).1 < (idx m₂).1 := by
      intro m₁ m₂ hm
      exact emb.strictMono (show (⟨m₁.1, by omega⟩ : Fin (F u v).card) < ⟨m₂.1, by omega⟩ from hm)
    let m₀ : Fin K := ⟨0, by omega⟩
    let x : UnitSquare := s ⟨(idx m₀).1, by omega⟩
    let y : UnitSquare := s ⟨(idx m₀).1 + 1, by omega⟩
    let a : Fin K → UnitSquare := fun m ↦ s ⟨(idx m).1, by omega⟩
    let b : Fin K → UnitSquare := fun m ↦ s ⟨(idx m).1 + 1, by omega⟩
    have hmem0 : idx m₀ ∈ E_d ∧ gridCell δ x = u ∧ gridCell δ y = v := by
      simpa [F, x, y] using Finset.mem_filter.mp (hidx_mem m₀)
    have hxy_lb : d / 2 < dist x y := (Finset.mem_filter.mp hmem0.1).2.1
    have hsep : C * r ≤ dist x y := by linarith
    have huv_ne : u ≠ v := by
      intro huv
      have hxy_same : gridCell δ x = gridCell δ y := by rw [hmem0.2.1, hmem0.2.2, huv]
      have hxy_ub : dist x y ≤ r := by
        rw [← h2δ]
        exact dist_le_two_mul_of_gridCell_eq hδ_pos hxy_same
      have hr_lt : r < d / 2 := by
        dsimp [r]
        have : d / (4 * C) ≤ d / 16 := by
          apply div_le_div_of_nonneg_left hd_pos.le (by positivity) (by linarith)
        linarith
      linarith
    have ha_near : ∀ m : Fin K, dist (a m) x ≤ r := by
      intro m
      have hm := Finset.mem_filter.mp (hidx_mem m)
      have hcell : gridCell δ (a m) = gridCell δ x := by rw [hm.2.1, hmem0.2.1]
      rw [← h2δ]
      exact dist_le_two_mul_of_gridCell_eq hδ_pos hcell
    have hb_near : ∀ m : Fin K, dist (b m) y ≤ r := by
      intro m
      have hm := Finset.mem_filter.mp (hidx_mem m)
      have hcell : gridCell δ (b m) = gridCell δ y := by rw [hm.2.2, hmem0.2.2]
      rw [← h2δ]
      exact dist_le_two_mul_of_gridCell_eq hδ_pos hcell
    have hab : ∀ m : Fin K, @LT.lt UnitSquare le.toLT (a m) (b m) := fun m ↦
      hs_strict ⟨(idx m).1, by omega⟩ ⟨(idx m).1 + 1, by omega⟩ (by simp [Fin.lt_def])
    have hba_step : ∀ (m : Fin K) (hm : m.1 + 1 < K),
        @LT.lt UnitSquare le.toLT (b m) (a ⟨m.1 + 1, hm⟩) := by
      intro m hm
      have hlt_idx : (idx m).1 < (idx ⟨m.1 + 1, hm⟩).1 :=
        hidx_lt (show m < ⟨m.1 + 1, hm⟩ by simp [Fin.lt_def])
      have hne_eq : (idx m).1 + 1 ≠ (idx ⟨m.1 + 1, hm⟩).1 := by
        intro heq
        have hm1 := Finset.mem_filter.mp (hidx_mem m)
        have hm2 := Finset.mem_filter.mp (hidx_mem ⟨m.1 + 1, hm⟩)
        have hs_eq : b m = a ⟨m.1 + 1, hm⟩ := by
          dsimp [a, b]
          congr 1
          ext
          exact heq
        have hv_eq_u : v = u := by
          rw [← hm1.2.2, ← hm2.2.1]
          exact congrArg (gridCell δ) hs_eq
        exact huv_ne hv_eq_u.symm
      exact hs_strict ⟨(idx m).1 + 1, by omega⟩ ⟨(idx ⟨m.1 + 1, hm⟩).1, by omega⟩
        (by simp [Fin.lt_def]; omega)
    exact hnoalt r hr_pos x y hsep ⟨a, b, ha_near, hb_near, hab, hba_step⟩
  have hE_sub : E_d ⊆ G.biUnion (fun u ↦ (N u).biUnion (fun v ↦ F u v)) := by
    intro i hi
    let p : UnitSquare := s ⟨i.1, by omega⟩
    let q : UnitSquare := s ⟨i.1 + 1, by omega⟩
    let u : ℤ × ℤ := gridCell δ p
    let v : ℤ × ℤ := gridCell δ q
    have hu : u ∈ G := Finset.mem_image_of_mem (gridCell δ) (hs_mem ⟨i.1, by omega⟩)
    have hdist : dist p q ≤ 8 * C * δ := by
      rw [h8Cδ]
      exact (Finset.mem_filter.mp hi).2.2
    have h0 : |p.1 0 - q.1 0| ≤ 8 * C * δ := (abs_sub_coord_zero_le_dist p q).trans hdist
    have h1 : |p.1 1 - q.1 1| ≤ 8 * C * δ := (abs_sub_coord_one_le_dist p q).trans hdist
    have hv : v ∈ N u := Finset.mem_product.mpr
      ⟨floor_div_mem_Icc_of_abs_sub_le hδ_pos hBC h0,
       floor_div_mem_Icc_of_abs_sub_le hδ_pos hBC h1⟩
    rw [Finset.mem_biUnion]
    refine ⟨u, hu, ?_⟩
    rw [Finset.mem_biUnion]
    exact ⟨v, hv, Finset.mem_filter.mpr ⟨hi, rfl, rfl⟩⟩
  have hE_nat : E_d.card ≤ G.card * (2 * B.toNat + 1) ^ 2 * K := by
    calc
      E_d.card ≤ (G.biUnion (fun u ↦ (N u).biUnion (fun v ↦ F u v))).card :=
        Finset.card_le_card hE_sub
      _ ≤ ∑ u ∈ G, ((N u).biUnion (fun v ↦ F u v)).card := Finset.card_biUnion_le
      _ ≤ ∑ u ∈ G, ∑ v ∈ N u, (F u v).card :=
        Finset.sum_le_sum (fun u _ ↦ Finset.card_biUnion_le)
      _ ≤ ∑ u ∈ G, ∑ _v ∈ N u, K :=
        Finset.sum_le_sum (fun u _ ↦ Finset.sum_le_sum (fun v _ ↦ hF_card u v))
      _ = ∑ u ∈ G, (N u).card * K := by simp [Finset.sum_const]
      _ = ∑ _u ∈ G, (2 * B.toNat + 1) ^ 2 * K :=
        Finset.sum_congr rfl (fun u _ ↦ by rw [hN_card u])
      _ = G.card * (2 * B.toNat + 1) ^ 2 * K := by simp [Finset.sum_const, mul_assoc]
  have hE_real : (E_d.card : ℝ) ≤ (G.card : ℝ) * ((2 * B.toNat + 1 : ℕ) : ℝ) ^ 2 * (K : ℝ) := by
    exact_mod_cast hE_nat
  have hNK_nonneg : 0 ≤ ((2 * B.toNat + 1 : ℕ) : ℝ) ^ 2 * (K : ℝ) := by positivity
  calc
    (E_d.card : ℝ) ≤ (G.card : ℝ) * (((2 * B.toNat + 1 : ℕ) : ℝ) ^ 2 * (K : ℝ)) := by
      linarith [mul_assoc (G.card : ℝ) (((2 * B.toNat + 1 : ℕ) : ℝ) ^ 2) (K : ℝ)]
    _ ≤ (144 * C * (tsp S / d)) * (((2 * B.toNat + 1 : ℕ) : ℝ) ^ 2 * (K : ℝ)) :=
      mul_le_mul_of_nonneg_right hG_card hNK_nonneg
    _ = 144 * C * ((2 * B.toNat + 1 : ℕ) : ℝ) ^ 2 * (K : ℝ) * (tsp S / d) := by ring

private theorem log_upper_bound_of_hasBoundedAlternation
    (le : LinearOrder UnitSquare) (hba : HasBoundedAlternation le) :
    ∃ C_tot > (0 : ℝ), ∀ n : ℕ, 2 ≤ n →
      @orderRatio UnitSquare inferInstance le n ≤ C_tot * Real.log n := by
  classical
  rcases hba with ⟨C, K, hC4, hK1, hnoalt⟩
  let B : ℤ := Int.ceil (8 * C) + 1
  let M : ℝ := 144 * C * ((2 * B.toNat + 1 : ℕ) : ℝ) ^ 2 * (K : ℝ)
  have hM_nonneg : 0 ≤ M := by positivity
  let C_tot : ℝ := 2 + 4 * M
  refine ⟨C_tot, by positivity, fun n hn ↦ ?_⟩
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log n := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact hlog2.trans (Real.log_le_log (by norm_num) h2n)
  have hlog_pos : 0 < Real.log n := by linarith
  apply csSup_le (@orderRatio_set_nonempty UnitSquare inferInstance le n)
  rintro r ⟨S, hScard, rfl⟩
  by_cases hsmall : S.card ≤ 1
  · have hord0 : @orderCost UnitSquare _ le S = 0 := by
      rw [orderCost_eq]
      have hlen : (sortWith le S).length ≤ 1 := by
        rw [length_sortWith]
        exact hsmall
      match hL : sortWith le S with
      | [] => rfl
      | [_] => rfl
      | _ :: _ :: _ =>
        rw [hL] at hlen
        simp at hlen
    rw [hord0, zero_div]
    positivity
  · have hS2 : 2 ≤ S.card := by omega
    let T : ℝ := tsp S
    have hT_pos : 0 < T := tsp_pos_of_two_le_card hS2
    rcases exists_tsp_tour S with ⟨L_tsp, hL_cost, hL_cov⟩
    let L_ord : List UnitSquare := sortWith le S
    have hLord_len : L_ord.length = S.card := length_sortWith le S
    have hLord_nd : L_ord.Nodup := nodup_sortWith le S
    have hLord_pw : L_ord.Pairwise le.le := pairwise_sortWith le S
    let s : Fin S.card → UnitSquare := fun i ↦ L_ord[i.1]'(by omega)
    have hs_strict : ∀ i j : Fin S.card, i < j → @LT.lt UnitSquare le.toLT (s i) (s j) := by
      intro i j hij
      have hle_ij : le.le (s i) (s j) :=
        List.pairwise_iff_getElem.mp hLord_pw i.1 j.1 (by omega) (by omega) hij
      have hne_ij : s i ≠ s j := by
        intro heq
        have := (List.Nodup.getElem_inj_iff hLord_nd).mp heq
        omega
      exact (le.lt_iff_le_not_ge (s i) (s j)).mpr
        ⟨hle_ij, fun hge ↦ hne_ij (le.le_antisymm _ _ hle_ij hge)⟩
    have hs_mem : ∀ i : Fin S.card, s i ∈ S := fun i ↦
      (mem_sortWith le S _).mp (List.getElem_mem _)
    let w : Fin (S.card - 1) → ℝ := fun i ↦
      dist (s ⟨i.1, by omega⟩) (s ⟨i.1 + 1, by omega⟩)
    have hord_sum : @orderCost UnitSquare _ le S = ∑ i : Fin (S.card - 1), w i := by
      rw [orderCost_eq, show sortWith le S = L_ord from rfl, pathCost_eq_sum_fin]
      refine Finset.sum_equiv (finCongr (by omega)) (fun _ ↦ by simp) ?_
      intro i _
      simp [w, s]
    let J : ℕ := Nat.log 2 n + 1
    have h2J_gt : (n : ℝ) < (2 : ℝ) ^ J := by
      have hnat : n < 2 ^ J := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
      exact_mod_cast hnat
    have hTJ_lt : T / (2 : ℝ) ^ J < T / (n : ℝ) :=
      div_lt_div_of_pos_left hT_pos (by positivity) h2J_gt
    let I_short : Finset (Fin (S.card - 1)) :=
      Finset.univ.filter (fun i ↦ w i ≤ T / (n : ℝ))
    let I_long : Finset (Fin (S.card - 1)) :=
      Finset.univ.filter (fun i ↦ ¬ (w i ≤ T / (n : ℝ)))
    have hsplit_sum :
        @orderCost UnitSquare _ le S = (∑ i ∈ I_short, w i) + ∑ i ∈ I_long, w i := by
      rw [hord_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ w i ≤ T / (n : ℝ))]
    have hshort_le : ∑ i ∈ I_short, w i ≤ T := by
      have hcard_le : (I_short.card : ℝ) ≤ (n : ℝ) := by
        have h1 : I_short.card ≤ S.card - 1 := by
          calc
            I_short.card ≤ (Finset.univ : Finset (Fin (S.card - 1))).card :=
              Finset.card_filter_le _ _
            _ = S.card - 1 := by simp
        have h2 : I_short.card ≤ n := by omega
        exact_mod_cast h2
      calc
        ∑ i ∈ I_short, w i ≤ ∑ _i ∈ I_short, (T / (n : ℝ)) :=
          Finset.sum_le_sum (fun i hi ↦ (Finset.mem_filter.mp hi).2)
        _ = (I_short.card : ℝ) * (T / (n : ℝ)) := by simp [Finset.sum_const]
        _ ≤ (n : ℝ) * (T / (n : ℝ)) := by
          exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = T := mul_div_cancel₀ T (by positivity)
    let E : ℕ → Finset (Fin (S.card - 1)) := fun j ↦
      let d := T / (2 : ℝ) ^ j
      Finset.univ.filter (fun i ↦ d / 2 < w i ∧ w i ≤ d)
    have hlong_sub : I_long ⊆ (Finset.range J).biUnion E := by
      intro i hi
      have hwi_gt : T / (n : ℝ) < w i := lt_of_not_ge (Finset.mem_filter.mp hi).2
      have hwi_le : w i ≤ T := dist_le_tsp (hs_mem _) (hs_mem _)
      have hex : ∃ j : ℕ, j < J ∧ T / (2 : ℝ) ^ (j + 1) < w i := by
        refine ⟨J - 1, by omega, ?_⟩
        have hsub : J - 1 + 1 = J := by omega
        rw [hsub]
        exact hTJ_lt.trans hwi_gt
      let j : ℕ := Nat.find hex
      have hj_spec : j < J ∧ T / (2 : ℝ) ^ (j + 1) < w i := Nat.find_spec hex
      have hdiv2 : (T / (2 : ℝ) ^ j) / 2 = T / (2 : ℝ) ^ (j + 1) := by
        rw [pow_succ, div_div]
      have hwi_ub : w i ≤ T / (2 : ℝ) ^ j := by
        cases hj_eq : j with
        | zero => simpa using hwi_le
        | succ j' =>
          by_contra hgt
          push Not at hgt
          have hlt_j : j' < Nat.find hex := by
            change j' < j
            omega
          have hj'_lt : j' < J := by
            have := hj_spec.1
            omega
          exact Nat.find_min hex hlt_j ⟨hj'_lt, hgt⟩
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_range.mpr hj_spec.1, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩⟩
      · rw [hdiv2]
        exact hj_spec.2
      · exact hwi_ub
    have hscale_sum : ∀ j ∈ Finset.range J, ∑ i ∈ E j, w i ≤ M * T := by
      intro j _
      let d : ℝ := T / (2 : ℝ) ^ j
      have hd_pos : 0 < d := by positivity
      have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hd_le : d ≤ T := div_le_self hT_pos.le hpow_ge
      have hcard_E : ((E j).card : ℝ) ≤ M * (T / d) :=
        single_scale_edge_card_le le hC4 hK1 hnoalt hL_cost hL_cov s hs_strict hs_mem hd_pos hd_le
      calc
        ∑ i ∈ E j, w i ≤ ∑ _i ∈ E j, d :=
          Finset.sum_le_sum (fun i hi ↦ (Finset.mem_filter.mp hi).2.2)
        _ = ((E j).card : ℝ) * d := by simp [Finset.sum_const]
        _ ≤ (M * (T / d)) * d := mul_le_mul_of_nonneg_right hcard_E hd_pos.le
        _ = M * T := by field_simp
    have hbiUnion_sum_le : ∀ F : Finset ℕ,
        ∑ i ∈ F.biUnion E, w i ≤ ∑ j ∈ F, ∑ i ∈ E j, w i := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have huni := Finset.sum_union_inter (s₁ := E a) (s₂ := s.biUnion E) (f := w)
        have hinter : 0 ≤ ∑ i ∈ E a ∩ s.biUnion E, w i :=
          Finset.sum_nonneg (fun _ _ ↦ dist_nonneg)
        linarith
    have hlong_le : ∑ i ∈ I_long, w i ≤ (J : ℝ) * (M * T) := by
      calc
        ∑ i ∈ I_long, w i ≤ ∑ i ∈ (Finset.range J).biUnion E, w i :=
          Finset.sum_le_sum_of_subset_of_nonneg hlong_sub (fun i _ _ ↦ dist_nonneg)
        _ ≤ ∑ j ∈ Finset.range J, ∑ i ∈ E j, w i := hbiUnion_sum_le (Finset.range J)
        _ ≤ ∑ _j ∈ Finset.range J, (M * T) := Finset.sum_le_sum hscale_sum
        _ = (J : ℝ) * (M * T) := by simp [Finset.sum_const]
    have hJ_le : (J : ℝ) ≤ 4 * Real.log n := by
      have hpow_le : ((2 : ℝ) ^ (Nat.log 2 n)) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      have hlog_pow : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hpow_le
      have hnatlog : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
        have h1 : (Nat.log 2 n : ℝ) * (1 / 2) ≤ (Nat.log 2 n : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
        linarith
      have hJ_eq : (J : ℝ) = (Nat.log 2 n : ℝ) + 1 := by
        dsimp [J]
        push_cast
        ring
      linarith
    have hord_le : @orderCost UnitSquare _ le S ≤ C_tot * Real.log n * T := by
      have h1 : @orderCost UnitSquare _ le S ≤ (1 + (J : ℝ) * M) * T := by
        linarith
      have h2 : 1 + (J : ℝ) * M ≤ C_tot * Real.log n := by
        dsimp [C_tot]
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hT_pos.le)
    rw [div_le_iff₀ hT_pos]
    exact hord_le

/-! ### Main theorem -/

/-- **Erschler–Mitrofanov Order-Gap Theorem on the Unit Square**: for every linear order `le` on
`UnitSquare = [0, 1]^2`, either `OR_≤(n) = O(log n)` for all `n ≥ 2` or `OR_≤(n) = Ω(n)` for all
`n ≥ 2`, proved unconditionally under standard Lean axioms. -/
theorem erschler_mitrofanov_order_gap (le : LinearOrder UnitSquare) :
    ErschlerMitrofanovOrderGap le := by
  by_cases hba : HasBoundedAlternation le
  · exact Or.inl (log_upper_bound_of_hasBoundedAlternation le hba)
  · exact Or.inr (linear_lower_bound_of_not_hasBoundedAlternation le hba)

end Papers.arxiv_2412_16448
