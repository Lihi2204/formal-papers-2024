module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Wouter Meulemans,
   Bettina Speckmann, "Greedy Monochromatic Island Partitions", arXiv:2402.13340,
   https://arxiv.org/abs/2402.13340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13340.GreedyIntersections

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired Island Arrangement and Bold Augmentation (Section 3.1)

Formalizes the repaired open-convex-face island arrangement (`IsIslandArrangement`) and
**Lemma `lemma:bold:augmentation`** (`main.tex:584-586`) of *Greedy Monochromatic Island
Partitions* (`arXiv:2402.13340`), together with its base case and iterated bound over an
overlap-greedy run.

## Main definitions

* `Papers.arxiv_2402_13340.IsIslandArrangement`: repaired open-convex-face island arrangement.

## Main results

* `Papers.arxiv_2402_13340.bold_augmentation_base`: base step (`k = 0 → 1`).
* `Papers.arxiv_2402_13340.bold_augmentation`: **Lemma `lemma:bold:augmentation`**
  (`main.tex:584-586`) for `i ≥ 2` (0-indexed `k ≥ 1`).
* `Papers.arxiv_2402_13340.exists_islandArrangement_all`: iterated bold augmentation bound.
-/

public section

namespace Papers.arxiv_2402_13340

/-! ### Section 2: Repaired Island Arrangement and Bold Augmentation (`lemma:bold:augmentation`) -/

/-- A repaired convex island arrangement of the `≥ 3`-point islands among the first `k` islands
of `L`: a finite family `ℱ` of pairwise-disjoint nonempty bounded open convex sets in `ℝ²` such
that each face lies in `interior (CH(L[j]))` for some `j < k` (`|L[j]| ≥ 3`), the union of their
closures equals the union of the `≥ 3`-point island convex hulls, and every face frontier lies in
the union of those island frontiers. -/
def IsIslandArrangement (L : List (Finset Point)) (k : ℕ) (ℱ : Finset (Set Point)) : Prop :=
  (∀ F ∈ ℱ, IsOpen F ∧ F.Nonempty ∧ Convex ℝ F ∧ Bornology.IsBounded F) ∧
  (ℱ : Set (Set Point)).Pairwise Disjoint ∧
  (∀ F ∈ ℱ, ∃ (j : ℕ) (_ : j < min k L.length),
    3 ≤ L[j].card ∧ F ⊆ interior (convexHull ℝ (L[j] : Set Point))) ∧
  (⋃ F ∈ ℱ, closure F) =
    ⋃ (j : ℕ) (_ : j < min k L.length) (_ : 3 ≤ L[j].card),
      convexHull ℝ (L[j] : Set Point) ∧
  (∀ F ∈ ℱ, frontier F ⊆
    ⋃ (j : ℕ) (_ : j < min k L.length) (_ : 3 ≤ L[j].card),
      frontier (convexHull ℝ (L[j] : Set Point)))

theorem isIslandArrangement_iff {L : List (Finset Point)} {k : ℕ} {ℱ : Finset (Set Point)} :
    IsIslandArrangement L k ℱ ↔
      (∀ F ∈ ℱ, IsOpen F ∧ F.Nonempty ∧ Convex ℝ F ∧ Bornology.IsBounded F) ∧
      (ℱ : Set (Set Point)).Pairwise Disjoint ∧
      (∀ F ∈ ℱ, ∃ (j : ℕ) (_ : j < min k L.length),
        3 ≤ L[j].card ∧ F ⊆ interior (convexHull ℝ (L[j] : Set Point))) ∧
      (⋃ F ∈ ℱ, closure F) =
        ⋃ (j : ℕ) (_ : j < min k L.length) (_ : 3 ≤ L[j].card),
          convexHull ℝ (L[j] : Set Point) ∧
      (∀ F ∈ ℱ, frontier F ⊆
        ⋃ (j : ℕ) (_ : j < min k L.length) (_ : 3 ≤ L[j].card),
          frontier (convexHull ℝ (L[j] : Set Point))) :=
  Iff.rfl

/-- Empty arrangement for `k = 0` islands. -/
theorem isIslandArrangement_zero (L : List (Finset Point)) :
    IsIslandArrangement L 0 ∅ := by
  refine ⟨by simp, by simp, by simp, ?_, by simp⟩
  ext x; simp

/-- For any cyclic convex polygon (`a ≥ 3`), `closure (interior (CH(range p))) = CH(range p)`. -/
private lemma closure_interior_convexHull_eq {a : ℕ} (ha : 3 ≤ a) {p : Fin a → Point}
    (hp : IsCyclicConvexOrder p) :
    closure (interior (convexHull ℝ (Set.range p))) = convexHull ℝ (Set.range p) := by
  have hcl : IsClosed (convexHull ℝ (Set.range p)) :=
    ((Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)).isClosed
  apply Set.Subset.antisymm (closure_minimal interior_subset hcl)
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let O := (1 / (a : ℝ)) • ∑ s : Fin a, p s
  have hO : O ∈ interior (convexHull ℝ (Set.range p)) := hp.centroid_mem_interior ha
  let d := ‖x - O‖ + 1
  let t := min (1 / 2 : ℝ) (ε / (2 * d))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let y := (1 - t) • x + t • O
  refine ⟨y, ?_, ?_⟩
  · rw [hp.mem_interior_convexHull_iff ha]
    intro r
    have hx_r := (hp.mem_convexHull_iff ha).mp hx r
    have hO_r := (hp.mem_interior_convexHull_iff ha).mp hO r
    have haff : det2 (p (finNext r) - p r) (y - p r) =
        (1 - t) * det2 (p (finNext r) - p r) (x - p r) +
        t * det2 (p (finNext r) - p r) (O - p r) := by
      simp only [y, det2_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [haff]; nlinarith
  · rw [dist_eq_norm]
    have hsub : x - y = t • (x - O) := by
      ext c; fin_cases c <;> (simp [y]; ring)
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    have hle1 : t ≤ ε / (2 * d) := min_le_right _ _
    have hle2 : ‖x - O‖ < d := by dsimp only [d]; linarith
    have hmul : t * d ≤ ε / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * d)).mp hle1; linarith
    nlinarith [norm_nonneg (x - O)]

/-- Open half-plane outside edge `r` of a cyclic convex polygon `p`. -/
private def outerHalfPlane {a : ℕ} (p : Fin a → Point) (r : Fin a) : Set Point :=
  {x : Point | det2 (p (finNext r) - p r) (x - p r) < 0}

private lemma isOpen_outerHalfPlane {a : ℕ} (p : Fin a → Point) (r : Fin a) :
    IsOpen (outerHalfPlane p r) := by
  have hcont : Continuous fun x : Point ↦ det2 (p (finNext r) - p r) (x - p r) := by
    simp only [det2_apply]
    have h0 : Continuous fun x : Point ↦ (x - p r) 0 :=
      (PiLp.continuous_apply 2 _ 0).comp (continuous_id.sub continuous_const)
    have h1 : Continuous fun x : Point ↦ (x - p r) 1 :=
      (PiLp.continuous_apply 2 _ 1).comp (continuous_id.sub continuous_const)
    exact (continuous_const.mul h1).sub (continuous_const.mul h0)
  exact isOpen_lt hcont continuous_const

private lemma convex_outerHalfPlane {a : ℕ} (p : Fin a → Point) (r : Fin a) :
    Convex ℝ (outerHalfPlane p r) := by
  intro x hx y hy u v hu hv huv
  change det2 (p (finNext r) - p r) (u • x + v • y - p r) < 0
  have haff : det2 (p (finNext r) - p r) (u • x + v • y - p r) =
      u * det2 (p (finNext r) - p r) (x - p r) +
      v * det2 (p (finNext r) - p r) (y - p r) := by
    simp only [det2_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination
      ((p (finNext r) 0 - p r 0) * p r 1 - (p (finNext r) 1 - p r 1) * p r 0) * huv
  rw [haff]
  have hx' : det2 (p (finNext r) - p r) (x - p r) < 0 := hx
  have hy' : det2 (p (finNext r) - p r) (y - p r) < 0 := hy
  rcases eq_or_lt_of_le hu with rfl | hup
  · have hv1 : v = 1 := by linarith
    rw [hv1]; linarith
  · nlinarith

/-- If a convex set `F` contains a point `w` on edge `r` of a cyclic convex polygon `p` (`a ≥ 3`)
and contains NO vertex `p s` of `p`, then every point `z ∈ F` lying on the extended line of edge
`r` must lie in `convexHull ℝ (Set.range p)` (and in fact on edge `r`). -/
private lemma mem_poly_of_mem_edge_line {a : ℕ} (ha : 3 ≤ a) {p : Fin a → Point}
    (hp : IsCyclicConvexOrder p) {F : Set Point} (hF : Convex ℝ F)
    (hno_vtx : ∀ s : Fin a, p s ∉ F) {r : Fin a}
    {w z : Point} (hwF : w ∈ F) (hw_seg : w ∈ segment ℝ (p r) (p (finNext r)))
    (hzF : z ∈ F) (hz0 : det2 (p (finNext r) - p r) (z - p r) = 0) :
    z ∈ convexHull ℝ (Set.range p) := by
  have hne : p (finNext r) ≠ p r := fun h ↦ by
    have h1 := hp.injective ha h
    have hv := congr_arg Fin.val h1; simp only [finNext_eq] at hv
    have hrlt := r.isLt
    by_cases hl : r.val + 1 < a
    · rw [Nat.mod_eq_of_lt hl] at hv; omega
    · have : r.val + 1 = a := by omega
      rw [this, Nat.mod_self] at hv; omega
  obtain ⟨t, ht⟩ := exists_smul_of_det2_eq_zero (sub_ne_zero.mpr hne) hz0
  obtain ⟨u, s, hu, hs, hus, hws⟩ := hw_seg
  have hs_eq : w - p r = s • (p (finNext r) - p r) := by
    rw [← hws]; ext c; fin_cases c
    · change u * p r 0 + s * p (finNext r) 0 - p r 0 = s * (p (finNext r) 0 - p r 0)
      linear_combination (p r 0) * hus
    · change u * p r 1 + s * p (finNext r) 1 - p r 1 = s * (p (finNext r) 1 - p r 1)
      linear_combination (p r 1) * hus
  have hs_pos : 0 < s := lt_of_le_of_ne hs fun h0 ↦ by
    have : w = p r := sub_eq_zero.mp (by rw [hs_eq, ← h0, zero_smul])
    exact hno_vtx r (this ▸ hwF)
  have hs_lt1 : s < 1 := lt_of_le_of_ne (by linarith) fun h1 ↦ by
    have : w = p (finNext r) := by
      have : w - p r = p (finNext r) - p r := by rw [hs_eq, h1, one_smul]
      exact sub_left_injective this
    exact hno_vtx (finNext r) (this ▸ hwF)
  have ht_ge0 : 0 ≤ t := by
    by_contra hlt; push Not at hlt
    let α := s / (s - t)
    have hden : 0 < s - t := by linarith
    have hα0 : 0 ≤ α := div_nonneg hs_pos.le hden.le
    have hα1 : α ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hpr_eq : p r = (1 - α) • w + α • z := by
      rw [← sub_eq_zero]
      have h1 : (1 - α) • w + α • z - p r = (1 - α) • (w - p r) + α • (z - p r) := by
        ext c; fin_cases c <;> (simp; ring)
      have h2 : (1 - α) • w + α • z - p r = 0 := by
        rw [h1, hs_eq, ht, smul_smul, smul_smul, ← add_smul]
        have hcoef : (1 - α) * s + α * t = 0 := by dsimp only [α]; field_simp [hden.ne']; ring
        rw [hcoef, zero_smul]
      rw [← neg_eq_zero, neg_sub]; exact h2
    exact hno_vtx r (hpr_eq ▸ hF hwF hzF (by linarith) hα0 (by ring))
  have ht_le1 : t ≤ 1 := by
    by_contra hgt; push Not at hgt
    let α := (1 - s) / (t - s)
    have hden : 0 < t - s := by linarith
    have hα0 : 0 ≤ α := div_nonneg (by linarith) hden.le
    have hα1 : α ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hpn_eq : p (finNext r) = (1 - α) • w + α • z := by
      rw [← sub_eq_zero]
      have h1 : (1 - α) • w + α • z - p r = (1 - α) • (w - p r) + α • (z - p r) := by
        ext c; fin_cases c <;> (simp; ring)
      have h2 : (1 - α) • w + α • z - p r = p (finNext r) - p r := by
        rw [h1, hs_eq, ht, smul_smul, smul_smul, ← add_smul]
        have hcoef : (1 - α) * s + α * t = 1 := by dsimp only [α]; field_simp [hden.ne']; ring
        rw [hcoef, one_smul]
      exact sub_eq_zero.mpr (sub_left_injective h2).symm
    exact hno_vtx (finNext r) (hpn_eq ▸ hF hwF hzF (by linarith) hα0 (by ring))
  have hz_seg : z ∈ segment ℝ (p r) (p (finNext r)) := by
    refine ⟨1 - t, t, by linarith, ht_ge0, by ring, ?_⟩
    rw [← sub_eq_zero]
    have h1 : (1 - t) • p r + t • p (finNext r) - p r = t • (p (finNext r) - p r) := by
      ext c; fin_cases c <;> (simp; ring)
    have h2 : (1 - t) • p r + t • p (finNext r) - p r = z - p r := by rw [h1, ← ht]
    exact sub_eq_zero.mpr (sub_left_injective h2)
  exact segment_subset_convexHull (Set.mem_range_self r) (Set.mem_range_self (finNext r)) hz_seg

/-- Two distinct edges `r₁, r₂` of a cyclic convex polygon `p` (`a ≥ 3`) cannot intersect at an
interior point of both edges. -/
private lemma edge_open_disjoint {a : ℕ} (ha : 3 ≤ a) {p : Fin a → Point}
    (hp : IsCyclicConvexOrder p) {r₁ r₂ : Fin a} (hne : r₁ ≠ r₂)
    {t₁ t₂ : ℝ} (_ht1 : t₁ ∈ Set.Ioo (0 : ℝ) 1) (ht2 : t₂ ∈ Set.Ioo (0 : ℝ) 1)
    (heq : (1 - t₁) • p r₁ + t₁ • p (finNext r₁) =
           (1 - t₂) • p r₂ + t₂ • p (finNext r₂)) : False := by
  have h0 : det2 (p (finNext r₁) - p r₁)
      ((1 - t₁) • p r₁ + t₁ • p (finNext r₁) - p r₁) = 0 := by
    have hrew : (1 - t₁) • p r₁ + t₁ • p (finNext r₁) - p r₁ =
        t₁ • (p (finNext r₁) - p r₁) := by ext c; fin_cases c <;> (simp; ring)
    rw [hrew]; simp only [det2_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [heq] at h0
  have hlin : det2 (p (finNext r₁) - p r₁) ((1 - t₂) • p r₂ + t₂ • p (finNext r₂) - p r₁) =
      (1 - t₂) * det2 (p (finNext r₁) - p r₁) (p r₂ - p r₁) +
      t₂ * det2 (p (finNext r₁) - p r₁) (p (finNext r₂) - p r₁) := by
    simp only [det2_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hlin] at h0
  have hd1 := hp.edge_det2_nonneg r₁ r₂
  have hd2 := hp.edge_det2_nonneg r₁ (finNext r₂)
  have hd10 : det2 (p (finNext r₁) - p r₁) (p r₂ - p r₁) = 0 := by nlinarith [ht2.1, ht2.2]
  have hd20 : det2 (p (finNext r₁) - p r₁) (p (finNext r₂) - p r₁) = 0 := by
    nlinarith [ht2.1, ht2.2]
  have hr2 : r₂ = finNext r₁ := by
    by_contra h
    have := hp.edge_det2_pos r₁ r₂ hne.symm h; linarith
  have hnr2 : finNext r₂ = r₁ ∨ finNext r₂ = finNext r₁ := by
    by_contra h; push Not at h
    have := hp.edge_det2_pos r₁ (finNext r₂) h.1 h.2; linarith
  have hv2 : r₂.val = (r₁.val + 1) % a := congr_arg Fin.val hr2
  rcases hnr2 with h1 | h2
  · have hv := congr_arg Fin.val h1; simp only [finNext_eq, hv2] at hv
    have hmod : ((r₁.val + 1) % a + 1) % a = (r₁.val + 2) % a := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod] at hv
    have hr1lt := r₁.isLt
    by_cases hlt2 : r₁.val + 2 < a
    · rw [Nat.mod_eq_of_lt hlt2] at hv; omega
    · have : r₁.val + 2 = a ∨ r₁.val + 2 = a + 1 := by omega
      rcases this with h | h
      · rw [h, Nat.mod_self] at hv; omega
      · rw [h, show a + 1 = 1 + a by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hv; omega
  · have hv := congr_arg Fin.val h2; simp only [finNext_eq] at hv
    have hr2lt := r₂.isLt
    by_cases hl : r₂.val + 1 < a
    · rw [Nat.mod_eq_of_lt hl] at hv; omega
    · have : r₂.val + 1 = a := by omega
      rw [this, Nat.mod_self] at hv; omega

/-- Base step (`k = 0 → 1`): adding a single `≥ 3`-point island produces an island arrangement
with `1` face (`interior (CH(L[0]))`). -/
theorem bold_augmentation_base {α : Type*}
    {S : Finset Point} {col : Point → α} (hgp : InGeneralPosition S)
    {L : List (Finset Point)} (hL : IsOverlapGreedyRun S col L)
    (h0 : 0 < L.length) (h3 : 3 ≤ L[0].card) :
    let P := convexHull ℝ (L[0] : Set Point)
    IsIslandArrangement L 1 {interior P} ∧
    closure (interior P) = P := by
  set P := convexHull ℝ (L[0] : Set Point)
  have hI0 : IsMonochromaticIsland S col L[0] :=
    (isOverlapGreedyRun_iff.mp hL).1 L[0] (List.getElem_mem h0)
  have hgp0 : InGeneralPosition L[0] :=
    inGeneralPosition_iff.mpr fun a ha b hb c hc ↦
      inGeneralPosition_iff.mp hgp a (hI0.subset ha) b (hI0.subset hb) c (hI0.subset hc)
  obtain ⟨a, ha3, p, hp_cyc, _, _, hP_eq⟩ := exists_cyclicConvexOrder_of_generalPosition h3 hgp0
  change P = convexHull ℝ (Set.range p) at hP_eq
  have hcl_int : closure (interior P) = P := by
    rw [hP_eq]; exact closure_interior_convexHull_eq ha3 hp_cyc
  have hbdd : Bornology.IsBounded P := by
    rw [hP_eq]; exact ((Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)).isBounded
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hcl_int⟩
  · intro F hF; rw [Finset.mem_singleton.mp hF]
    refine ⟨isOpen_interior, ?_, (convex_convexHull ℝ _).interior, hbdd.subset interior_subset⟩
    rw [hP_eq]; exact ⟨_, hp_cyc.centroid_mem_interior ha3⟩
  · simp
  · intro F hF; rw [Finset.mem_singleton.mp hF]
    exact ⟨0, lt_min Nat.zero_lt_one h0, h3, Set.Subset.rfl⟩
  · ext x
    simp only [Set.mem_iUnion, Finset.mem_singleton, exists_prop, exists_eq_left, hcl_int]
    constructor
    · intro hx; exact ⟨0, lt_min Nat.zero_lt_one h0, h3, hx⟩
    · rintro ⟨j, hj, _, hx⟩
      have hj0 : j = 0 := by omega
      subst hj0; exact hx
  · intro F hF; rw [Finset.mem_singleton.mp hF]
    intro x hx
    simp only [Set.mem_iUnion]
    refine ⟨0, lt_min Nat.zero_lt_one h0, h3, ?_⟩
    rw [frontier, hcl_int, interior_interior] at hx
    have hclP : IsClosed P := by
      rw [hP_eq]; exact ((Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)).isClosed
    rw [frontier, hclP.closure_eq]; exact hx

private lemma face_sdiff_poly_covered {a : ℕ} (ha3 : 3 ≤ a) {p : Fin a → Point}
    (hp_cyc : IsCyclicConvexOrder p) {F : Set Point} (hF_conv : Convex ℝ F)
    {y x : Point} (hyF : y ∈ F) (hyP : y ∈ interior (convexHull ℝ (Set.range p)))
    (hxF : x ∈ F) (hxP : x ∉ convexHull ℝ (Set.range p)) :
    ∃ r : Fin a, (F ∩ segment ℝ (p r) (p (finNext r))).Nonempty ∧ x ∈ outerHalfPlane p r := by
  let P : Set Point := convexHull ℝ (Set.range p)
  have hclP : IsClosed P := ((Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)).isClosed
  let γ (t : ℝ) : Point := (1 - t) • y + t • x
  let T : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ γ t ∈ P}
  have hT_ne : T.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [γ] using interior_subset hyP⟩
  have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hT_cl : IsClosed T :=
    isClosed_Icc.inter (hclP.preimage (by unfold γ; fun_prop))
  let t0 := sSup T
  have ht0_mem : t0 ∈ T := hT_cl.csSup_mem hT_ne hT_bdd
  have ht0_lt1 : t0 < 1 := lt_of_le_of_ne ht0_mem.1.2 fun h1 ↦
    hxP (by simpa [γ, h1] using ht0_mem.2)
  have ht0_pos : 0 < t0 := by
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hyP
    let d := ‖x - y‖ + 1
    let δ := min (1 / 2 : ℝ) (η / (2 * d))
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_mem : δ ∈ T := by
      refine ⟨⟨hδ0.le, (min_le_left _ _).trans (by norm_num)⟩, interior_subset (hball ?_)⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : γ δ - y = δ • (x - y) := by ext c; fin_cases c <;> (simp [γ]; ring)
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ0]
      have hle1 : δ ≤ η / (2 * d) := min_le_right _ _
      have hle2 : ‖x - y‖ < d := by dsimp only [d]; linarith
      have hmul : δ * d ≤ η / 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * d)).mp hle1; linarith
      nlinarith [norm_nonneg (x - y)]
    exact lt_of_lt_of_le hδ0 (le_csSup hT_bdd hδ_mem)
  have hz_F : γ t0 ∈ F := hF_conv hyF hxF (by linarith [ht0_mem.1.2]) ht0_mem.1.1 (by ring)
  have hz_front : γ t0 ∈ frontier P := by
    rw [frontier, hclP.closure_eq]
    refine ⟨ht0_mem.2, fun hint ↦ ?_⟩
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (γ t0) hint
    let d := ‖x - y‖ + 1
    let δ := min ((1 - t0) / 2) (η / (2 * d))
    have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
    have hmem : t0 + δ ∈ T := by
      refine ⟨⟨by linarith, by linarith [min_le_left ((1 - t0) / 2) (η / (2 * d))]⟩,
        interior_subset (hball ?_)⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : γ (t0 + δ) - γ t0 = δ • (x - y) := by
        ext c; fin_cases c <;> (simp [γ]; ring)
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ0]
      have hle1 : δ ≤ η / (2 * d) := min_le_right _ _
      have hle2 : ‖x - y‖ < d := by dsimp only [d]; linarith
      have hmul : δ * d ≤ η / 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * d)).mp hle1; linarith
      nlinarith [norm_nonneg (x - y)]
    linarith [le_csSup hT_bdd hmem]
  rw [hp_cyc.frontier_convexHull_eq ha3, Set.mem_iUnion] at hz_front
  obtain ⟨r, hr_seg⟩ := hz_front
  have hr_act : (F ∩ segment ℝ (p r) (p (finNext r))).Nonempty := ⟨γ t0, hz_F, hr_seg⟩
  have hfr_z : det2 (p (finNext r) - p r) (γ t0 - p r) = 0 := by
    rcases hr_seg with ⟨u, v, _, _, huv, hEq⟩
    rw [← hEq]
    have hrew : u • p r + v • p (finNext r) - p r = v • (p (finNext r) - p r) := by
      ext c; fin_cases c
      · change u * p r 0 + v * p (finNext r) 0 - p r 0 = v * (p (finNext r) 0 - p r 0)
        linear_combination (p r 0) * huv
      · change u * p r 1 + v * p (finNext r) 1 - p r 1 = v * (p (finNext r) 1 - p r 1)
        linear_combination (p r 1) * huv
    rw [hrew]; simp only [det2_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hfr_y : 0 < det2 (p (finNext r) - p r) (y - p r) :=
    (hp_cyc.mem_interior_convexHull_iff ha3).mp hyP r
  have haff : det2 (p (finNext r) - p r) (γ t0 - p r) =
      (1 - t0) * det2 (p (finNext r) - p r) (y - p r) +
      t0 * det2 (p (finNext r) - p r) (x - p r) := by
    simp only [γ, det2_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨r, hr_act, ?_⟩
  change det2 (p (finNext r) - p r) (x - p r) < 0
  nlinarith

private lemma face_outerHalfPlanes_disjoint {a : ℕ} (ha3 : 3 ≤ a) {p : Fin a → Point}
    (hp_cyc : IsCyclicConvexOrder p) {F : Set Point} (hF_conv : Convex ℝ F)
    (hno_vtx : ∀ s : Fin a, p s ∉ F) {y : Point} (hyF : y ∈ F)
    (hyP : y ∈ interior (convexHull ℝ (Set.range p)))
    {r₁ r₂ : Fin a} (hne : r₁ ≠ r₂)
    {w₁ w₂ : Point} (hw1F : w₁ ∈ F) (hw1_seg : w₁ ∈ segment ℝ (p r₁) (p (finNext r₁)))
    (hw2F : w₂ ∈ F) (hw2_seg : w₂ ∈ segment ℝ (p r₂) (p (finNext r₂))) :
    Disjoint (F ∩ outerHalfPlane p r₁) (F ∩ outerHalfPlane p r₂) := by
  rw [Set.disjoint_left]
  intro z ⟨hzF, hz1⟩ ⟨_, hz2⟩
  have hz1' : det2 (p (finNext r₁) - p r₁) (z - p r₁) < 0 := hz1
  have hz2' : det2 (p (finNext r₂) - p r₂) (z - p r₂) < 0 := hz2
  have hy1 : 0 < det2 (p (finNext r₁) - p r₁) (y - p r₁) :=
    (hp_cyc.mem_interior_convexHull_iff ha3).mp hyP r₁
  have hy2 : 0 < det2 (p (finNext r₂) - p r₂) (y - p r₂) :=
    (hp_cyc.mem_interior_convexHull_iff ha3).mp hyP r₂
  let t₁ := det2 (p (finNext r₁) - p r₁) (y - p r₁) /
    (det2 (p (finNext r₁) - p r₁) (y - p r₁) - det2 (p (finNext r₁) - p r₁) (z - p r₁))
  let t₂ := det2 (p (finNext r₂) - p r₂) (y - p r₂) /
    (det2 (p (finNext r₂) - p r₂) (y - p r₂) - det2 (p (finNext r₂) - p r₂) (z - p r₂))
  have ht1_0 : 0 < t₁ := div_pos hy1 (by linarith)
  have ht1_1 : t₁ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have ht2_0 : 0 < t₂ := div_pos hy2 (by linarith)
  have ht2_1 : t₂ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let u₁ := (1 - t₁) • y + t₁ • z
  let u₂ := (1 - t₂) • y + t₂ • z
  have hu1_F : u₁ ∈ F := hF_conv hyF hzF (by linarith) ht1_0.le (by ring)
  have hu2_F : u₂ ∈ F := hF_conv hyF hzF (by linarith) ht2_0.le (by ring)
  have hu1_0 : det2 (p (finNext r₁) - p r₁) (u₁ - p r₁) = 0 := by
    have haff : det2 (p (finNext r₁) - p r₁) (u₁ - p r₁) =
        (1 - t₁) * det2 (p (finNext r₁) - p r₁) (y - p r₁) +
        t₁ * det2 (p (finNext r₁) - p r₁) (z - p r₁) := by
      simp only [u₁, det2_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [haff]; dsimp only [t₁]
    field_simp [(show det2 (p (finNext r₁) - p r₁) (y - p r₁) -
      det2 (p (finNext r₁) - p r₁) (z - p r₁) ≠ 0 by linarith)]; ring
  have hu2_0 : det2 (p (finNext r₂) - p r₂) (u₂ - p r₂) = 0 := by
    have haff : det2 (p (finNext r₂) - p r₂) (u₂ - p r₂) =
        (1 - t₂) * det2 (p (finNext r₂) - p r₂) (y - p r₂) +
        t₂ * det2 (p (finNext r₂) - p r₂) (z - p r₂) := by
      simp only [u₂, det2_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [haff]; dsimp only [t₂]
    field_simp [(show det2 (p (finNext r₂) - p r₂) (y - p r₂) -
      det2 (p (finNext r₂) - p r₂) (z - p r₂) ≠ 0 by linarith)]; ring
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · -- `t₁ < t₂`, so `u₂` has `f_{r₁}(u₂) < 0` while `u₂ ∈ P`, contradiction!
    have hu2_P := mem_poly_of_mem_edge_line ha3 hp_cyc hF_conv hno_vtx hw2F hw2_seg hu2_F hu2_0
    have hge := (hp_cyc.mem_convexHull_iff ha3).mp hu2_P r₁
    have haff : det2 (p (finNext r₁) - p r₁) (u₂ - p r₁) =
        (1 - t₂) * det2 (p (finNext r₁) - p r₁) (y - p r₁) +
        t₂ * det2 (p (finNext r₁) - p r₁) (z - p r₁) := by
      simp only [u₂, det2_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h1 : (1 - t₁) * det2 (p (finNext r₁) - p r₁) (y - p r₁) +
        t₁ * det2 (p (finNext r₁) - p r₁) (z - p r₁) = 0 := by
      have haff1 : det2 (p (finNext r₁) - p r₁) (u₁ - p r₁) =
          (1 - t₁) * det2 (p (finNext r₁) - p r₁) (y - p r₁) +
          t₁ * det2 (p (finNext r₁) - p r₁) (z - p r₁) := by
        simp only [u₁, det2_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]; ring
      linarith
    nlinarith
  · -- `t₁ = t₂`, so `u₁ = u₂` lies on both edge `r₁` and edge `r₂`, forcing `u₁` to be a
    -- vertex of `P` inside `F`, contradiction!
    have hu1_P := mem_poly_of_mem_edge_line ha3 hp_cyc hF_conv hno_vtx hw1F hw1_seg hu1_F hu1_0
    have hu1_eq2 : u₁ = u₂ := by simp only [u₁, u₂, heq]
    exfalso
    have hfront : u₁ ∈ frontier (convexHull ℝ (Set.range p)) := by
      rw [frontier, (((Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)).isClosed).closure_eq]
      exact ⟨hu1_P, fun hint ↦ by linarith [(hp_cyc.mem_interior_convexHull_iff ha3).mp hint r₁]⟩
    rw [hp_cyc.frontier_convexHull_eq ha3, Set.mem_iUnion] at hfront
    obtain ⟨s, u, v, hu, hv, huv, hseg⟩ := hfront
    have hu_pos : 0 < u := lt_of_le_of_ne hu fun h0 ↦ by
      have hv1 : v = 1 := by linarith
      have : u₁ = p (finNext s) := by rw [← hseg, ← h0, hv1]; simp
      exact hno_vtx (finNext s) (this ▸ hu1_F)
    have hv_pos : 0 < v := lt_of_le_of_ne hv fun h0 ↦ by
      have hu1 : u = 1 := by linarith
      have : u₁ = p s := by rw [← hseg, hu1, ← h0]; simp
      exact hno_vtx s (this ▸ hu1_F)
    have hmatch : ∀ r : Fin a, det2 (p (finNext r) - p r) (u₁ - p r) = 0 → s = r := by
      intro r h0
      by_contra hsr
      have hlin : det2 (p (finNext r) - p r) (u₁ - p r) =
          u * det2 (p (finNext r) - p r) (p s - p r) +
          v * det2 (p (finNext r) - p r) (p (finNext s) - p r) := by
        rw [← hseg]
        have hrew : u • p s + v • p (finNext s) - p r =
            u • (p s - p r) + v • (p (finNext s) - p r) := by
          ext c; fin_cases c
          · change u * p s 0 + v * p (finNext s) 0 - p r 0 =
                u * (p s 0 - p r 0) + v * (p (finNext s) 0 - p r 0)
            linear_combination (p r 0) * huv
          · change u * p s 1 + v * p (finNext s) 1 - p r 1 =
                u * (p s 1 - p r 1) + v * (p (finNext s) 1 - p r 1)
            linear_combination (p r 1) * huv
        rw [hrew]; simp only [det2_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h0] at hlin
      have hd1 := hp_cyc.edge_det2_nonneg r s
      have hd2 := hp_cyc.edge_det2_nonneg r (finNext s)
      have hd10 : det2 (p (finNext r) - p r) (p s - p r) = 0 := by nlinarith
      have hd20 : det2 (p (finNext r) - p r) (p (finNext s) - p r) = 0 := by nlinarith
      have hs_fn : s = finNext r := by
        by_contra h; have := hp_cyc.edge_det2_pos r s hsr h; linarith
      have hns : finNext s = r ∨ finNext s = finNext r := by
        by_contra h; push Not at h
        have := hp_cyc.edge_det2_pos r (finNext s) h.1 h.2; linarith
      have hvs : s.val = (r.val + 1) % a := congr_arg Fin.val hs_fn
      rcases hns with h1 | h2
      · have hv' := congr_arg Fin.val h1; simp only [finNext_eq, hvs] at hv'
        have hmod : ((r.val + 1) % a + 1) % a = (r.val + 2) % a := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hmod] at hv'
        have hrlt := r.isLt
        by_cases hlt2 : r.val + 2 < a
        · rw [Nat.mod_eq_of_lt hlt2] at hv'; omega
        · have : r.val + 2 = a ∨ r.val + 2 = a + 1 := by omega
          rcases this with h | h
          · rw [h, Nat.mod_self] at hv'; omega
          · rw [h, show a + 1 = 1 + a by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hv'; omega
      · have hv' := congr_arg Fin.val h2; simp only [finNext_eq] at hv'
        have hslt := s.isLt
        by_cases hl : s.val + 1 < a
        · rw [Nat.mod_eq_of_lt hl] at hv'; omega
        · have : s.val + 1 = a := by omega
          rw [this, Nat.mod_self] at hv'; omega
    exact hne ((hmatch r₁ hu1_0).symm.trans (hmatch r₂ (hu1_eq2 ▸ hu2_0)))
  · -- `t₂ < t₁`, symmetric!
    have hu1_P := mem_poly_of_mem_edge_line ha3 hp_cyc hF_conv hno_vtx hw1F hw1_seg hu1_F hu1_0
    have hge := (hp_cyc.mem_convexHull_iff ha3).mp hu1_P r₂
    have haff : det2 (p (finNext r₂) - p r₂) (u₁ - p r₂) =
        (1 - t₁) * det2 (p (finNext r₂) - p r₂) (y - p r₂) +
        t₁ * det2 (p (finNext r₂) - p r₂) (z - p r₂) := by
      simp only [u₁, det2_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h2 : (1 - t₂) * det2 (p (finNext r₂) - p r₂) (y - p r₂) +
        t₂ * det2 (p (finNext r₂) - p r₂) (z - p r₂) = 0 := by
      have haff2 : det2 (p (finNext r₂) - p r₂) (u₂ - p r₂) =
          (1 - t₂) * det2 (p (finNext r₂) - p r₂) (y - p r₂) +
          t₂ * det2 (p (finNext r₂) - p r₂) (z - p r₂) := by
        simp only [u₂, det2_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]; ring
      linarith
    nlinarith

/-- Counting bound on active `(face, polygon-edge)` pairs: if each face `F ∈ ℱ` is open and
convex, pairwise disjoint, avoids all polygon vertices `p r` in its closure, and has frontier in
`prevFront`, then the number of pairs `(F, r)` with `F ∈ ℱ_hit ⊆ ℱ` meeting edge `r` is bounded by
`(frontier (convexHull ℝ (Set.range p)) ∩ prevFront).ncard`. -/
private lemma card_active_edge_pairs_le {a B : ℕ} (ha3 : 3 ≤ a) {p : Fin a → Point}
    (hp_cyc : IsCyclicConvexOrder p) {ℱ ℱ_hit : Finset (Set Point)} {prevFront : Set Point}
    (activeEdges : Set Point → Finset (Fin a))
    (hact : ∀ F ∈ ℱ_hit, ∀ r ∈ activeEdges F, (F ∩ segment ℝ (p r) (p (finNext r))).Nonempty)
    (hsub_hit : ℱ_hit ⊆ ℱ)
    (hℱ_props : ∀ F ∈ ℱ, IsOpen F ∧ Convex ℝ F ∧ frontier F ⊆ prevFront)
    (hℱ_disj : (ℱ : Set (Set Point)).PairwiseDisjoint id)
    (hp_not_clF : ∀ F ∈ ℱ, ∀ r : Fin a, p r ∉ closure F)
    (hinter_fin : (frontier (convexHull ℝ (Set.range p)) ∩ prevFront).Finite)
    (hinter_ncard : (frontier (convexHull ℝ (Set.range p)) ∩ prevFront).ncard ≤ B) :
    (∑ F ∈ ℱ_hit, (activeEdges F).card) ≤ B := by
  classical
  let P : Set Point := convexHull ℝ (Set.range p)
  let pairs : Finset (Set Point × Fin a) :=
    ℱ_hit.biUnion fun F ↦ (activeEdges F).image fun r ↦ (F, r)
  have hpairs_card : pairs.card = ∑ F ∈ ℱ_hit, (activeEdges F).card := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro F _
      exact Finset.card_image_of_injective _ fun r₁ r₂ h ↦ by cases h; rfl
    · intro F₁ _ F₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨r₂, _, hEq⟩
      cases hEq; exact hne rfl
  let leftT (F : Set Point) (r : Fin a) : ℝ :=
    sInf {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - t) • p r + t • p (finNext r) ∈ F}
  let rightT (F : Set Point) (r : Fin a) : ℝ :=
    sSup {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - t) • p r + t • p (finNext r) ∈ F}
  let leftPt (pr : Set Point × Fin a) : Point :=
    (1 - leftT pr.1 pr.2) • p pr.2 + leftT pr.1 pr.2 • p (finNext pr.2)
  have hpair_props : ∀ pr ∈ pairs,
      0 < leftT pr.1 pr.2 ∧ leftT pr.1 pr.2 < rightT pr.1 pr.2 ∧ rightT pr.1 pr.2 < 1 ∧
      (∀ t ∈ Set.Ioo (leftT pr.1 pr.2) (rightT pr.1 pr.2),
        (1 - t) • p pr.2 + t • p (finNext pr.2) ∈ pr.1) ∧
      leftPt pr ∈ frontier P ∩ prevFront := by
    intro pr hpr
    rcases Finset.mem_biUnion.mp hpr with ⟨F, hF_hit, hpr_img⟩
    rcases Finset.mem_image.mp hpr_img with ⟨r, hr, rfl⟩
    dsimp only
    have hF : F ∈ ℱ := hsub_hit hF_hit
    have hF_open : IsOpen F := (hℱ_props F hF).1
    have hF_conv : Convex ℝ F := (hℱ_props F hF).2.1
    let γ (t : ℝ) : Point := (1 - t) • p r + t • p (finNext r)
    let T : Set ℝ := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ γ t ∈ F}
    have hγ_cont : Continuous γ := by unfold γ; fun_prop
    obtain ⟨w, hwF, u, t₀, hu, ht0, hut, hweq⟩ := hact F hF_hit r hr
    have ht0_mem : t₀ ∈ T := ⟨⟨ht0, by linarith⟩, by
      have : γ t₀ = w := by rw [← hweq]; simp [γ, show u = 1 - t₀ by linarith]
      rwa [this]⟩
    have hT_ne : T.Nonempty := ⟨t₀, ht0_mem⟩
    have hT_bl : BddBelow T := ⟨0, fun _ ht ↦ ht.1.1⟩
    have hT_ba : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
    have hopen_T : ∀ t ∈ T, ∃ δ > 0, Set.Ioo (t - δ) (t + δ) ⊆ T := by
      intro t ht
      have htp : 0 < t := lt_of_le_of_ne ht.1.1 fun h0 ↦
        hp_not_clF F hF r (subset_closure (by simpa [γ, ← h0] using ht.2))
      have htl : t < 1 := lt_of_le_of_ne ht.1.2 fun h1 ↦
        hp_not_clF F hF (finNext r) (subset_closure (by simpa [γ, h1] using ht.2))
      have hpre : IsOpen (γ ⁻¹' F) := hF_open.preimage hγ_cont
      obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hpre t ht.2
      let δ := min η (min (t / 2) ((1 - t) / 2))
      refine ⟨δ, lt_min hη (lt_min (by linarith) (by linarith)), fun s hs ↦ ?_⟩
      have hδ1 : δ ≤ η := min_le_left _ _
      have hδ2 : δ ≤ t / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ3 : δ ≤ (1 - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hlt_lr : leftT F r < rightT F r := by
      obtain ⟨δ, hδ, hsub⟩ := hopen_T t₀ ht0_mem
      have h1 : leftT F r ≤ t₀ - δ / 2 :=
        csInf_le hT_bl (hsub ⟨by linarith, by linarith⟩)
      have h2 : t₀ + δ / 2 ≤ rightT F r :=
        le_csSup hT_ba (hsub ⟨by linarith, by linarith⟩)
      linarith
    have hcl_l : γ (leftT F r) ∈ closure F := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let d := ‖p (finNext r) - p r‖ + 1
      obtain ⟨t, htT, ht_lt⟩ := Real.lt_sInf_add_pos hT_ne (show 0 < ε / d by positivity)
      have hle : leftT F r ≤ t := csInf_le hT_bl htT
      refine ⟨γ t, htT.2, ?_⟩
      rw [dist_eq_norm]
      have hsub : γ (leftT F r) - γ t = (leftT F r - t) • (p (finNext r) - p r) := by
        ext c; fin_cases c <;> (simp [γ]; ring)
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      have hlt : ‖p (finNext r) - p r‖ < d := by dsimp only [d]; linarith
      have hmul : (t - leftT F r) * d < ε := by
        have := (lt_div_iff₀ (by positivity : 0 < d)).mp (by linarith : t - leftT F r < ε / d)
        linarith
      nlinarith [norm_nonneg (p (finNext r) - p r)]
    have hcl_r : γ (rightT F r) ∈ closure F := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let d := ‖p (finNext r) - p r‖ + 1
      obtain ⟨t, htT, ht_gt⟩ :=
        exists_lt_of_lt_csSup hT_ne
          (show rightT F r - ε / d < rightT F r by linarith [show 0 < ε / d by positivity])
      have hle : t ≤ rightT F r := le_csSup hT_ba htT
      refine ⟨γ t, htT.2, ?_⟩
      rw [dist_eq_norm]
      have hsub : γ (rightT F r) - γ t = (rightT F r - t) • (p (finNext r) - p r) := by
        ext c; fin_cases c <;> (simp [γ]; ring)
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have hlt : ‖p (finNext r) - p r‖ < d := by dsimp only [d]; linarith
      have hmul : (rightT F r - t) * d < ε := by
        have := (lt_div_iff₀ (by positivity : 0 < d)).mp (by linarith : rightT F r - t < ε / d)
        linarith
      nlinarith [norm_nonneg (p (finNext r) - p r)]
    have hl_ge0 : 0 ≤ leftT F r := le_csInf hT_ne fun _ ht ↦ ht.1.1
    have hr_le1 : rightT F r ≤ 1 := csSup_le hT_ne fun _ ht ↦ ht.1.2
    have hl_pos : 0 < leftT F r := lt_of_le_of_ne hl_ge0 fun h0 ↦
      hp_not_clF F hF r (by simpa [γ, ← h0] using hcl_l)
    have hr_lt1 : rightT F r < 1 := lt_of_le_of_ne hr_le1 fun h1 ↦
      hp_not_clF F hF (finNext r) (by simpa [γ, h1] using hcl_r)
    have hl_notT : leftT F r ∉ T := fun hmem ↦ by
      obtain ⟨δ, hδ, hsub⟩ := hopen_T _ hmem
      have h1 : leftT F r ≤ leftT F r - δ / 2 :=
        csInf_le hT_bl (hsub ⟨by linarith, by linarith⟩)
      linarith
    have hl_notF : γ (leftT F r) ∉ F := fun hFmem ↦
      hl_notT ⟨⟨hl_ge0, by linarith⟩, hFmem⟩
    have hl_frontF : γ (leftT F r) ∈ frontier F :=
      ⟨hcl_l, fun hint ↦ hl_notF (interior_subset hint)⟩
    have hl_frontP : γ (leftT F r) ∈ frontier P := by
      rw [hp_cyc.frontier_convexHull_eq ha3, Set.mem_iUnion]
      exact ⟨r, 1 - leftT F r, leftT F r, by linarith, hl_ge0, by ring, rfl⟩
    refine ⟨hl_pos, hlt_lr, hr_lt1, fun t ⟨htl, htr⟩ ↦ ?_, hl_frontP,
      (hℱ_props F hF).2.2 hl_frontF⟩
    obtain ⟨a₁, ha₁T, ha₁_lt⟩ := Real.lt_sInf_add_pos hT_ne (show 0 < t - leftT F r by linarith)
    obtain ⟨a₂, ha₂T, ha₂_gt⟩ := exists_lt_of_lt_csSup hT_ne (show t < rightT F r from htr)
    have ha1_lt_t : a₁ < t := by linarith
    let lam := (t - a₁) / (a₂ - a₁)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
    have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hcomb : γ t = (1 - lam) • γ a₁ + lam • γ a₂ := by
      have ht_eq : t = (1 - lam) * a₁ + lam * a₂ := by
        dsimp only [lam]; field_simp [(show a₂ - a₁ ≠ 0 by linarith)]; ring
      ext c; fin_cases c
      · change ((1 - t) • p r + t • p (finNext r)) 0 =
            ((1 - lam) • γ a₁ + lam • γ a₂) 0
        simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [ht_eq]; ring
      · change ((1 - t) • p r + t • p (finNext r)) 1 =
            ((1 - lam) • γ a₁ + lam • γ a₂) 1
        simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [ht_eq]; ring
    change γ t ∈ F; rw [hcomb]; exact hF_conv ha₁T.2 ha₂T.2 (by linarith) hlam0 (by ring)
  have hleftPt_inj : Set.InjOn leftPt (pairs : Set (Set Point × Fin a)) := by
    intro pr₁ hpr₁ pr₂ hpr₂ heq
    have hp1 := hpair_props pr₁ hpr₁
    have hp2 := hpair_props pr₂ hpr₂
    have hr_eq : pr₁.2 = pr₂.2 := by
      by_contra hne
      exact edge_open_disjoint ha3 hp_cyc hne ⟨hp1.1, by linarith⟩ ⟨hp2.1, by linarith⟩ heq
    have ht_eq : leftT pr₁.1 pr₁.2 = leftT pr₂.1 pr₂.2 := by
      dsimp only [leftPt] at heq
      rw [← hr_eq] at heq
      have hne_p : p (finNext pr₁.2) ≠ p pr₁.2 := fun h ↦ by
        have h1 := hp_cyc.injective ha3 h
        have hv := congr_arg Fin.val h1; simp only [finNext_eq] at hv
        have hrlt := pr₁.2.isLt
        by_cases hl : pr₁.2.val + 1 < a
        · rw [Nat.mod_eq_of_lt hl] at hv; omega
        · have : pr₁.2.val + 1 = a := by omega
          rw [this, Nat.mod_self] at hv; omega
      have hdiff : (leftT pr₁.1 pr₁.2 - leftT pr₂.1 pr₁.2) • (p (finNext pr₁.2) - p pr₁.2) = 0 := by
        have h1 : leftPt pr₁ - leftPt (pr₂.1, pr₁.2) =
            (leftT pr₁.1 pr₁.2 - leftT pr₂.1 pr₁.2) • (p (finNext pr₁.2) - p pr₁.2) := by
          ext c; fin_cases c <;> (simp [leftPt]; ring)
        rw [← h1]; dsimp only [leftPt]; rw [heq, sub_self]
      rcases smul_eq_zero.mp hdiff with h1 | h2
      · rw [← hr_eq]; linarith
      · exact absurd (sub_eq_zero.mp h2) hne_p
    have hF_eq : pr₁.1 = pr₂.1 := by
      have hF1 : pr₁.1 ∈ ℱ := hsub_hit (by
        rcases Finset.mem_biUnion.mp hpr₁ with ⟨F, hFh, hImg⟩
        rcases Finset.mem_image.mp hImg with ⟨_, _, hEq⟩
        cases hEq; exact hFh)
      have hF2 : pr₂.1 ∈ ℱ := hsub_hit (by
        rcases Finset.mem_biUnion.mp hpr₂ with ⟨F, hFh, hImg⟩
        rcases Finset.mem_image.mp hImg with ⟨_, _, hEq⟩
        cases hEq; exact hFh)
      by_contra hFne
      let t_mid := (leftT pr₁.1 pr₁.2 + min (rightT pr₁.1 pr₁.2) (rightT pr₂.1 pr₂.2)) / 2
      have hmin_gt : leftT pr₁.1 pr₁.2 < min (rightT pr₁.1 pr₁.2) (rightT pr₂.1 pr₂.2) :=
        lt_min hp1.2.1 (ht_eq.symm ▸ hp2.2.1)
      have h1_in : (1 - t_mid) • p pr₁.2 + t_mid • p (finNext pr₁.2) ∈ pr₁.1 :=
        hp1.2.2.2.1 t_mid ⟨by dsimp only [t_mid]; linarith,
          by dsimp only [t_mid]; linarith [min_le_left (rightT pr₁.1 pr₁.2) (rightT pr₂.1 pr₂.2)]⟩
      have h2_in : (1 - t_mid) • p pr₂.2 + t_mid • p (finNext pr₂.2) ∈ pr₂.1 :=
        hp2.2.2.2.1 t_mid ⟨by dsimp only [t_mid]; linarith,
          by dsimp only [t_mid]; linarith [min_le_right (rightT pr₁.1 pr₁.2) (rightT pr₂.1 pr₂.2)]⟩
      rw [← hr_eq] at h2_in
      exact Set.disjoint_left.mp (hℱ_disj hF1 hF2 hFne) h1_in h2_in
    exact Prod.ext hF_eq hr_eq
  have himg_sub : (pairs.image leftPt : Set Point) ⊆ frontier P ∩ prevFront := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨pr, hpr, rfl⟩
    exact (hpair_props pr hpr).2.2.2.2
  calc (∑ F ∈ ℱ_hit, (activeEdges F).card) = pairs.card := hpairs_card.symm
    _ = (pairs.image leftPt).card := (Finset.card_image_of_injOn hleftPt_inj).symm
    _ = (pairs.image leftPt : Set Point).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ (frontier P ∩ prevFront).ncard := Set.ncard_le_ncard himg_sub hinter_fin
    _ ≤ B := hinter_ncard

/-- **Lemma `lemma:bold:augmentation`** (`main.tex:584-586`):
Given an island arrangement `ℱ` of the first `k` islands of an overlap-greedy run `L` (`k ≥ 1`,
corresponding to 1-based `i = k + 1 ≥ 2`) on a general-position colored point set `(S, col)`,
when `L[k]` has cardinality `≥ 3`, there exists an island arrangement `ℱ'` of the first `k + 1`
islands with at most `ℱ.card + 2 * optPartition S col * k` faces such that `interior (CH(L[k]))`
is the unique face in `ℱ'` whose closure equals `CH(L[k])`. -/
theorem bold_augmentation {α : Type*}
    {S : Finset Point} {col : Point → α} (hgp : InGeneralPosition S)
    {L : List (Finset Point)} (hL : IsOverlapGreedyRun S col L)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < L.length) (h3k : 3 ≤ L[k].card)
    {ℱ : Finset (Set Point)} (hℱ : IsIslandArrangement L k ℱ) :
    ∃ ℱ' : Finset (Set Point),
      IsIslandArrangement L (k + 1) ℱ' ∧
      ℱ'.card ≤ ℱ.card + 2 * optPartition S col * k ∧
      (∃! F ∈ ℱ', closure F = convexHull ℝ (L[k] : Set Point)) := by
  classical
  set I := L[k]
  set P : Set Point := convexHull ℝ (I : Set Point)
  have hIk : IsMonochromaticIsland S col I :=
    (isOverlapGreedyRun_iff.mp hL).1 I (List.getElem_mem hk)
  have hS_ne : S.Nonempty := hIk.nonempty.mono hIk.subset
  have hOpt_pos : 1 ≤ optPartition S col := optPartition_pos_of_nonempty hS_ne
  have hgpk : InGeneralPosition I :=
    inGeneralPosition_iff.mpr fun a ha b hb c hc ↦
      inGeneralPosition_iff.mp hgp a (hIk.subset ha) b (hIk.subset hb) c (hIk.subset hc)
  obtain ⟨a, ha3, p, hp_cyc, hp_in, hp_ext, hP_eq⟩ :=
    exists_cyclicConvexOrder_of_generalPosition h3k hgpk
  change P = convexHull ℝ (Set.range p) at hP_eq
  have hclP : IsClosed P := by
    rw [hP_eq]; exact ((Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hbddP : Bornology.IsBounded P := by
    rw [hP_eq]; exact ((Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)).isBounded
  have hcl_intP : closure (interior P) = P := by
    rw [hP_eq]; exact closure_interior_convexHull_eq ha3 hp_cyc
  have hintP_ne : (interior P).Nonempty := by
    rw [hP_eq]; exact ⟨_, hp_cyc.centroid_mem_interior ha3⟩
  -- Extreme vertices `p r` of `I` do not lie in `closure F` for any `F ∈ ℱ`.
  have hp_not_clF : ∀ F ∈ ℱ, ∀ r : Fin a, p r ∉ closure F := by
    intro F hF r hmem
    obtain ⟨j, hj, _, hF_sub⟩ := hℱ.2.2.1 F hF
    have hjk : j < k := lt_of_lt_of_le hj (min_le_left _ _)
    have hjl : j < L.length := lt_of_lt_of_le hj (min_le_right _ _)
    have hIj : IsMonochromaticIsland S col L[j] :=
      (isOverlapGreedyRun_iff.mp hL).1 L[j] (List.getElem_mem hjl)
    have hcl_j : IsClosed (convexHull ℝ (L[j] : Set Point)) :=
      (L[j].finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    have hpr_j : p r ∈ convexHull ℝ (L[j] : Set Point) :=
      closure_minimal (hF_sub.trans interior_subset) hcl_j hmem
    have hpr_mem : p r ∈ L[j] := hIj.mem_of_mem_convexHull (hIk.subset (hp_in r)) hpr_j
    exact hL.extreme_notMem_coveredBefore hk (hp_in r) (hp_ext r)
      (mem_coveredBefore_iff.mpr ⟨j, lt_min hjk hjl, hpr_mem⟩)
  -- Partition `ℱ` into faces disjoint from `interior P` (`ℱ_out`) and faces hitting `interior P`
  -- (`ℱ_hit`).
  let ℱ_hit : Finset (Set Point) := ℱ.filter fun F ↦ (F ∩ interior P).Nonempty
  let ℱ_out : Finset (Set Point) := ℱ.filter fun F ↦ ¬ (F ∩ interior P).Nonempty
  -- For each `F ∈ ℱ_hit`, `activeEdges F` are the edges of `P` whose segment meets `F`.
  let activeEdges (F : Set Point) : Finset (Fin a) :=
    Finset.univ.filter fun r ↦ (F ∩ segment ℝ (p r) (p (finNext r))).Nonempty
  have hcover_sdiff : ∀ F ∈ ℱ_hit, ∀ x ∈ F, x ∉ P →
      ∃ r ∈ activeEdges F, x ∈ outerHalfPlane p r := by
    intro F hF_hit x hxF hxP
    have hF : F ∈ ℱ := (Finset.mem_filter.mp hF_hit).1
    obtain ⟨y, hyF, hyP⟩ := (Finset.mem_filter.mp hF_hit).2
    obtain ⟨r, hr_ne, hxO⟩ := face_sdiff_poly_covered ha3 hp_cyc (hℱ.1 F hF).2.2.1
      hyF (hP_eq ▸ hyP) hxF (hP_eq ▸ hxP)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_ne⟩, hxO⟩
  have houter_disj : ∀ F ∈ ℱ_hit, ∀ r₁ ∈ activeEdges F, ∀ r₂ ∈ activeEdges F, r₁ ≠ r₂ →
      Disjoint (F ∩ outerHalfPlane p r₁) (F ∩ outerHalfPlane p r₂) := by
    intro F hF_hit r₁ hr₁ r₂ hr₂ hne
    have hF : F ∈ ℱ := (Finset.mem_filter.mp hF_hit).1
    obtain ⟨w₁, hw1F, hw1_seg⟩ := (Finset.mem_filter.mp hr₁).2
    obtain ⟨w₂, hw2F, hw2_seg⟩ := (Finset.mem_filter.mp hr₂).2
    obtain ⟨y, hyF, hyP⟩ := (Finset.mem_filter.mp hF_hit).2
    exact face_outerHalfPlanes_disjoint ha3 hp_cyc (hℱ.1 F hF).2.2.1
      (fun s hs ↦ hp_not_clF F hF s (subset_closure hs)) hyF (hP_eq ▸ hyP) hne
      hw1F hw1_seg hw2F hw2_seg
  -- Define the new family `ℱ'`: `interior P`, plus `ℱ_out`, plus `F ∩ outerHalfPlane p r` for
  -- `F ∈ ℱ_hit` and `r ∈ activeEdges F`.
  let pieces : Finset (Set Point) :=
    ℱ_hit.biUnion fun F ↦ (activeEdges F).image fun r ↦ F ∩ outerHalfPlane p r
  let ℱ' : Finset (Set Point) := insert (interior P) (ℱ_out ∪ pieces)
  -- Helper: each piece `F ∩ outerHalfPlane p r` (`F ∈ ℱ_hit, r ∈ activeEdges F`) is nonempty.
  have hpiece_ne : ∀ F ∈ ℱ_hit, ∀ r ∈ activeEdges F, (F ∩ outerHalfPlane p r).Nonempty := by
    intro F hF_hit r hr
    have hF : F ∈ ℱ := (Finset.mem_filter.mp hF_hit).1
    have hF_open : IsOpen F := (hℱ.1 F hF).1
    obtain ⟨w, hwF, hw_seg⟩ := (Finset.mem_filter.mp hr).2
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hF_open w hwF
    let v := p (finNext r) - p r
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have h1 := hp_cyc.injective ha3 h
      have hv' := congr_arg Fin.val h1; simp only [finNext_eq] at hv'
      have hrlt := r.isLt
      by_cases hl : r.val + 1 < a
      · rw [Nat.mod_eq_of_lt hl] at hv'; omega
      · have : r.val + 1 = a := by omega
        rw [this, Nat.mod_self] at hv'; omega
    let n : Point := pt (v 1) (-(v 0))
    have hdet_vn : det2 v n < 0 := by
      simp only [det2_apply, n, pt_zero, pt_one]
      have hvsq : 0 < (v 0) ^ 2 + (v 1) ^ 2 := by
        by_contra hle; push Not at hle
        apply hv_ne; ext c; fin_cases c
        · change v 0 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        · change v 1 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      nlinarith
    let δ := ε / (2 * (‖n‖ + 1))
    have hδ_pos : 0 < δ := by positivity
    let z := w + δ • n
    refine ⟨z, hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hδ_pos]
      have hlt : ‖n‖ < ‖n‖ + 1 := by linarith
      have hmul : δ * (‖n‖ + 1) = ε / 2 := by
        dsimp only [δ]; field_simp [(by positivity : ‖n‖ + 1 ≠ 0)]
      nlinarith [norm_nonneg n]
    · change det2 v (z - p r) < 0
      have hfw : det2 v (w - p r) = 0 := by
        rcases hw_seg with ⟨u, t, _, _, hut, hEq⟩
        rw [← hEq]
        have hrew : u • p r + t • p (finNext r) - p r = t • v := by
          ext c; fin_cases c
          · change u * p r 0 + t * p (finNext r) 0 - p r 0 = t * (p (finNext r) 0 - p r 0)
            linear_combination (p r 0) * hut
          · change u * p r 1 + t * p (finNext r) 1 - p r 1 = t * (p (finNext r) 1 - p r 1)
            linear_combination (p r 1) * hut
        rw [hrew]; simp only [det2_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hfz : det2 v (z - p r) = det2 v (w - p r) + δ * det2 v n := by
        simp only [z, det2_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]; ring
      rw [hfz, hfw, zero_add]
      exact mul_neg_of_pos_of_neg hδ_pos hdet_vn
  -- Step 1: Bound `∑ F ∈ ℱ_hit, (activeEdges F).card ≤ 2 * optPartition S col * k` via an
  -- injection into `frontier P ∩ ⋃_{j < k, |L[j]| ≥ 3} frontier (CH(L[j]))`!
  let prevFront : Set Point :=
    ⋃ (j : ℕ) (_ : j < min k L.length) (_ : 3 ≤ L[j].card),
      frontier (convexHull ℝ (L[j] : Set Point))
  have hinter_fin : (frontier P ∩ prevFront).Finite := by
    have hsub : frontier P ∩ prevFront ⊆
        ⋃ (j : Fin k), if h3j : 3 ≤ L[j.val].card then
          frontier P ∩ frontier (convexHull ℝ (L[j.val] : Set Point)) else ∅ := by
      intro x ⟨hxP, hxPrev⟩
      simp only [prevFront, Set.mem_iUnion] at hxPrev
      obtain ⟨j, hj, h3j, hxj⟩ := hxPrev
      have hjk : j < k := lt_of_lt_of_le hj (min_le_left _ _)
      refine Set.mem_iUnion.mpr ⟨⟨j, hjk⟩, ?_⟩
      simp only [h3j, ↓reduceDIte]
      exact ⟨hxP, hxj⟩
    refine (Set.finite_iUnion fun j : Fin k ↦ ?_).subset hsub
    by_cases h3j : 3 ≤ L[j.val].card
    · simp only [h3j, ↓reduceDIte]
      have h := (greedy_island_boundary_intersections_le hgp hL j.isLt hk h3j h3k).1
      rwa [Set.inter_comm] at h
    · simp [h3j]
  have hinter_ncard : (frontier P ∩ prevFront).ncard ≤ 2 * optPartition S col * k := by
    let idx := (Finset.univ : Finset (Fin k)).filter fun j ↦ 3 ≤ L[j.val].card
    have hsub : frontier P ∩ prevFront ⊆
        ⋃ j ∈ idx, (frontier (convexHull ℝ (L[j.val] : Set Point)) ∩ frontier P) := by
      intro x ⟨hxP, hxPrev⟩
      simp only [prevFront, Set.mem_iUnion] at hxPrev
      obtain ⟨j, hj, h3j, hxj⟩ := hxPrev
      have hjk : j < k := lt_of_lt_of_le hj (min_le_left _ _)
      exact Set.mem_iUnion.mpr ⟨⟨j, hjk⟩, Set.mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3j⟩, hxj, hxP⟩⟩
    have hfin_j : ∀ j ∈ idx,
        (frontier (convexHull ℝ (L[j.val] : Set Point)) ∩ frontier P).Finite := fun j hj ↦
      (greedy_island_boundary_intersections_le hgp hL j.isLt hk
        (Finset.mem_filter.mp hj).2 h3k).1
    have hfin_u : (⋃ j ∈ idx,
      (frontier (convexHull ℝ (L[j.val] : Set Point)) ∩ frontier P)).Finite :=
      idx.finite_toSet.biUnion fun j hj ↦ hfin_j j hj
    have hsum_le_gen : ∀ s : Finset (Fin k),
        (∀ j ∈ s, (frontier (convexHull ℝ (L[j.val] : Set Point)) ∩ frontier P).Finite) →
        (⋃ j ∈ s, (frontier (convexHull ℝ (L[j.val] : Set Point)) ∩ frontier P)).ncard ≤
          ∑ j ∈ s, (frontier (convexHull ℝ (L[j.val] : Set Point)) ∩ frontier P).ncard := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert j s hjs ih =>
        intro hfs_all
        rw [Finset.set_biUnion_insert, Finset.sum_insert hjs]
        calc ((frontier (convexHull ℝ (L[j.val] : Set Point)) ∩ frontier P) ∪
                ⋃ j' ∈ s, (frontier (convexHull ℝ (L[j'.val] : Set Point)) ∩ frontier P)).ncard
            ≤ (frontier (convexHull ℝ (L[j.val] : Set Point)) ∩ frontier P).ncard +
              (⋃ j' ∈ s, (frontier (convexHull ℝ (L[j'.val] : Set Point)) ∩ frontier P)).ncard :=
                Set.ncard_union_le _ _
          _ ≤ _ := Nat.add_le_add_left
            (ih fun j' hj' ↦ hfs_all j' (Finset.mem_insert_of_mem hj')) _
    have hsum_le := hsum_le_gen idx hfin_j
    calc (frontier P ∩ prevFront).ncard
        ≤ (⋃ j ∈ idx, (frontier (convexHull ℝ (L[j.val] : Set Point)) ∩ frontier P)).ncard :=
            Set.ncard_le_ncard hsub hfin_u
      _ ≤ ∑ j ∈ idx, (frontier (convexHull ℝ (L[j.val] : Set Point)) ∩ frontier P).ncard := hsum_le
      _ ≤ ∑ _j ∈ idx, (2 * optPartition S col) := Finset.sum_le_sum fun j hj ↦
            (greedy_island_boundary_intersections_le hgp hL j.isLt hk
              (Finset.mem_filter.mp hj).2 h3k).2
      _ = idx.card * (2 * optPartition S col) := by simp
      _ ≤ k * (2 * optPartition S col) := by
            have hle : idx.card ≤ k := by
              calc idx.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
                _ = k := Fintype.card_fin k
            exact Nat.mul_le_mul_right _ hle
      _ = 2 * optPartition S col * k := by ring
  have hsum_active_le : (∑ F ∈ ℱ_hit, (activeEdges F).card) ≤ 2 * optPartition S col * k :=
    card_active_edge_pairs_le ha3 hp_cyc activeEdges
      (fun F _ r hr ↦ (Finset.mem_filter.mp hr).2) (Finset.filter_subset _ _)
      (fun F hF ↦ ⟨(hℱ.1 F hF).1, (hℱ.1 F hF).2.2.1, hℱ.2.2.2.2 F hF⟩)
      hℱ.2.1 hp_not_clF (hP_eq ▸ hinter_fin) (hP_eq ▸ hinter_ncard)
  have hpieces_le : pieces.card ≤ 2 * optPartition S col * k := by
    calc pieces.card ≤ ∑ F ∈ ℱ_hit, ((activeEdges F).image fun r ↦ F ∩ outerHalfPlane p r).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ F ∈ ℱ_hit, (activeEdges F).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ 2 * optPartition S col * k := hsum_active_le
  -- Cardinality bound on `ℱ'`!
  have hcard_ℱ' : ℱ'.card ≤ ℱ.card + 2 * optPartition S col * k := by
    have hsplit : ℱ_out.card + ℱ_hit.card = ℱ.card := by
      rw [add_comm]; exact Finset.card_filter_add_card_filter_not _
    by_cases hhit : ℱ_hit.card = 0
    · have hp0 : pieces.card = 0 := by
        have hhe : ℱ_hit = ∅ := Finset.card_eq_zero.mp hhit
        simp [pieces, hhe]
      have h1le : 1 ≤ 2 * optPartition S col * k := by nlinarith
      calc ℱ'.card ≤ 1 + (ℱ_out ∪ pieces).card := by
              dsimp only [ℱ']
              have := Finset.card_insert_le (interior P) (ℱ_out ∪ pieces); omega
        _ ≤ 1 + (ℱ_out.card + pieces.card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) 1
        _ ≤ ℱ.card + 2 * optPartition S col * k := by omega
    · calc ℱ'.card ≤ 1 + (ℱ_out ∪ pieces).card := by
              dsimp only [ℱ']
              have := Finset.card_insert_le (interior P) (ℱ_out ∪ pieces); omega
        _ ≤ 1 + (ℱ_out.card + pieces.card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) 1
        _ ≤ ℱ.card + pieces.card := by omega
        _ ≤ ℱ.card + 2 * optPartition S col * k := Nat.add_le_add_left hpieces_le _
  -- Step 2: Verify `IsIslandArrangement L (k + 1) ℱ'`!
  have hpiece_src : ∀ G ∈ pieces, ∃ F ∈ ℱ_hit, ∃ r ∈ activeEdges F, G = F ∩ outerHalfPlane p r := by
    intro G hG
    rcases Finset.mem_biUnion.mp hG with ⟨F, hFh, hImg⟩
    rcases Finset.mem_image.mp hImg with ⟨r, hr, hEq⟩
    exact ⟨F, hFh, r, hr, hEq.symm⟩
  have hℱ'_arr : IsIslandArrangement L (k + 1) ℱ' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- 1. Open, nonempty, convex, bounded.
      intro G hG
      rcases Finset.mem_insert.mp hG with rfl | hG
      · exact ⟨isOpen_interior, hintP_ne, (convex_convexHull ℝ _).interior,
          hbddP.subset interior_subset⟩
      · rcases Finset.mem_union.mp hG with hGo | hGp
        · exact hℱ.1 G (Finset.mem_filter.mp hGo).1
        · obtain ⟨F, hFh, r, hr, rfl⟩ := hpiece_src G hGp
          have hFp := hℱ.1 F (Finset.mem_filter.mp hFh).1
          exact ⟨hFp.1.inter (isOpen_outerHalfPlane p r), hpiece_ne F hFh r hr,
            hFp.2.2.1.inter (convex_outerHalfPlane p r), hFp.2.2.2.subset Set.inter_subset_left⟩
    · -- 2. Pairwise disjoint.
      intro G₁ hG₁ G₂ hG₂ hne
      have hdisj_intP : ∀ G ∈ ℱ_out ∪ pieces, Disjoint (interior P) G := by
        intro G hG
        rcases Finset.mem_union.mp hG with hGo | hGp
        · rw [disjoint_comm, Set.disjoint_iff_inter_eq_empty]
          exact Set.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hGo).2
        · obtain ⟨F, _, r, _, rfl⟩ := hpiece_src G hGp
          rw [Set.disjoint_left]
          intro x hxP ⟨_, hxO⟩
          have hpos := (hp_cyc.mem_interior_convexHull_iff ha3).mp (hP_eq ▸ hxP) r
          have hneg : det2 (p (finNext r) - p r) (x - p r) < 0 := hxO
          linarith
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hG₁) with rfl | h1
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hG₂) with rfl | h2
        · exact absurd rfl hne
        · exact hdisj_intP G₂ h2
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hG₂) with rfl | h2
        · exact (hdisj_intP G₁ h1).symm
        · rcases Finset.mem_union.mp h1 with h1o | h1p <;>
          rcases Finset.mem_union.mp h2 with h2o | h2p
          · exact hℱ.2.1 (Finset.mem_filter.mp h1o).1 (Finset.mem_filter.mp h2o).1 hne
          · obtain ⟨F₂, hF2h, _, _, rfl⟩ := hpiece_src G₂ h2p
            have hF1F2 : G₁ ≠ F₂ := fun heq ↦
              (Finset.mem_filter.mp h1o).2 (heq ▸ (Finset.mem_filter.mp hF2h).2)
            exact (hℱ.2.1 (Finset.mem_filter.mp h1o).1
              (Finset.mem_filter.mp hF2h).1 hF1F2).mono_right
              Set.inter_subset_left
          · obtain ⟨F₁, hF1h, _, _, rfl⟩ := hpiece_src G₁ h1p
            have hF1F2 : F₁ ≠ G₂ := fun heq ↦
              (Finset.mem_filter.mp h2o).2 (heq ▸ (Finset.mem_filter.mp hF1h).2)
            exact (hℱ.2.1 (Finset.mem_filter.mp hF1h).1
              (Finset.mem_filter.mp h2o).1 hF1F2).mono_left
              Set.inter_subset_left
          · obtain ⟨F₁, hF1h, r₁, hr₁, rfl⟩ := hpiece_src G₁ h1p
            obtain ⟨F₂, hF2h, r₂, hr₂, rfl⟩ := hpiece_src G₂ h2p
            by_cases hFeq : F₁ = F₂
            · subst hFeq
              have hrne : r₁ ≠ r₂ := fun h ↦ hne (by rw [h])
              exact houter_disj F₁ hF1h r₁ hr₁ r₂ hr₂ hrne
            · exact (hℱ.2.1 (Finset.mem_filter.mp hF1h).1 (Finset.mem_filter.mp hF2h).1 hFeq).mono
                Set.inter_subset_left Set.inter_subset_left
    · -- 3. Each face lies in `interior (CH(L[j]))` for some `j < min (k + 1) L.length` (`≥ 3`).
      intro G hG
      rcases Finset.mem_insert.mp hG with rfl | hG
      · exact ⟨k, lt_min (Nat.lt_succ_self k) hk, h3k, Set.Subset.rfl⟩
      · rcases Finset.mem_union.mp hG with hGo | hGp
        · obtain ⟨j, hj, h3j, hsub⟩ := hℱ.2.2.1 G (Finset.mem_filter.mp hGo).1
          exact ⟨j, lt_min (lt_of_lt_of_le hj (min_le_left _ _) |>.trans (Nat.lt_succ_self k))
            (lt_of_lt_of_le hj (min_le_right _ _)), h3j, hsub⟩
        · obtain ⟨F, hFh, _, _, rfl⟩ := hpiece_src G hGp
          obtain ⟨j, hj, h3j, hsub⟩ := hℱ.2.2.1 F (Finset.mem_filter.mp hFh).1
          exact ⟨j, lt_min (lt_of_lt_of_le hj (min_le_left _ _) |>.trans (Nat.lt_succ_self k))
            (lt_of_lt_of_le hj (min_le_right _ _)), h3j, Set.inter_subset_left.trans hsub⟩
    · -- 4. Union of closures equals union of `≥ 3`-point island convex hulls for `j ≤ k`.
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨G, hG, hx⟩
        rcases Finset.mem_insert.mp hG with rfl | hG
        · have hxP : x ∈ P := hcl_intP ▸ hx
          exact ⟨k, lt_min (Nat.lt_succ_self k) hk, h3k, hxP⟩
        · have hsub_prev : G ⊆ ⋃ (j : ℕ) (_ : j < min k L.length) (_ : 3 ≤ L[j].card),
              convexHull ℝ (L[j] : Set Point) := by
            rcases Finset.mem_union.mp hG with hGo | hGp
            · rw [← hℱ.2.2.2.1]
              exact fun y hy ↦ Set.mem_iUnion.mpr ⟨G, Set.mem_iUnion.mpr
                ⟨(Finset.mem_filter.mp hGo).1, subset_closure hy⟩⟩
            · obtain ⟨F, hFh, _, _, rfl⟩ := hpiece_src G hGp
              rw [← hℱ.2.2.2.1]
              exact fun y hy ↦ Set.mem_iUnion.mpr ⟨F, Set.mem_iUnion.mpr
                ⟨(Finset.mem_filter.mp hFh).1, subset_closure hy.1⟩⟩
          have hcl_prev : IsClosed (⋃ F ∈ ℱ, closure F) :=
            ℱ.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
          rw [hℱ.2.2.2.1] at hcl_prev
          have hx_prev := closure_minimal hsub_prev hcl_prev hx
          simp only [Set.mem_iUnion] at hx_prev
          obtain ⟨j, hj, h3j, hxj⟩ := hx_prev
          exact ⟨j, lt_min ((lt_of_lt_of_le hj (min_le_left _ _)).trans (Nat.lt_succ_self k))
            (lt_of_lt_of_le hj (min_le_right _ _)), h3j, hxj⟩
      · rintro ⟨j, hj, h3j, hxj⟩
        have hjk_le : j ≤ k := by
          have := lt_of_lt_of_le hj (min_le_left _ _); omega
        rcases eq_or_lt_of_le hjk_le with rfl | hjk
        · exact ⟨interior P, Finset.mem_insert_self _ _, hcl_intP.symm ▸ hxj⟩
        · have hx_old : x ∈ ⋃ F ∈ ℱ, closure F := by
            rw [hℱ.2.2.2.1]
            exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
              ⟨lt_min hjk (lt_of_lt_of_le hj (min_le_right _ _)),
               Set.mem_iUnion.mpr ⟨h3j, hxj⟩⟩⟩
          simp only [Set.mem_iUnion] at hx_old
          obtain ⟨F, hF, hxF⟩ := hx_old
          by_cases hFh : F ∈ ℱ_hit
          · have hsub_cl : F ⊆ P ∪ ⋃ r ∈ activeEdges F, (F ∩ outerHalfPlane p r) := by
              intro y hyF
              by_cases hyP : y ∈ P
              · exact Or.inl hyP
              · right
                obtain ⟨r, hr, hyO⟩ := hcover_sdiff F hFh y hyF hyP
                exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨hr, hyF, hyO⟩⟩
            have hcl_rhs : IsClosed (closure (interior P) ∪
                ⋃ r ∈ activeEdges F, closure (F ∩ outerHalfPlane p r)) :=
              isClosed_closure.union ((activeEdges F).finite_toSet.isClosed_biUnion fun _ _ ↦
                isClosed_closure)
            have hsub_cl' : F ⊆ closure (interior P) ∪
                ⋃ r ∈ activeEdges F, closure (F ∩ outerHalfPlane p r) := by
              intro y hy
              rcases hsub_cl hy with hyP | hyU
              · exact Or.inl (hcl_intP.symm ▸ hyP)
              · right
                simp only [Set.mem_iUnion] at hyU ⊢
                rcases hyU with ⟨r, hr, hyO⟩
                exact ⟨r, hr, subset_closure hyO⟩
            rcases closure_minimal hsub_cl' hcl_rhs hxF with hxP | hxU
            · exact ⟨interior P, Finset.mem_insert_self _ _, hxP⟩
            · simp only [Set.mem_iUnion] at hxU
              obtain ⟨r, hr, hxr⟩ := hxU
              exact ⟨F ∩ outerHalfPlane p r, Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨F, hFh, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩)), hxr⟩
          · have hFo : F ∈ ℱ_out := Finset.mem_filter.mpr
              ⟨hF, fun hne ↦ hFh (Finset.mem_filter.mpr ⟨hF, hne⟩)⟩
            exact ⟨F, Finset.mem_insert_of_mem (Finset.mem_union_left _ hFo), hxF⟩
    · -- 5. Frontier of every `G ∈ ℱ'` lies in `⋃_{j ≤ k} frontier (CH(L[j]))`.
      intro G hG x hx
      have hlift_prev : ∀ y ∈ prevFront,
          y ∈ ⋃ (j : ℕ) (_ : j < min (k + 1) L.length) (_ : 3 ≤ L[j].card),
            frontier (convexHull ℝ (L[j] : Set Point)) := by
        intro y hy
        simp only [prevFront, Set.mem_iUnion] at hy ⊢
        obtain ⟨j, hj, h3j, hyj⟩ := hy
        exact ⟨j, lt_min ((lt_of_lt_of_le hj (min_le_left _ _)).trans (Nat.lt_succ_self k))
          (lt_of_lt_of_le hj (min_le_right _ _)), h3j, hyj⟩
      have hlift_P : ∀ y ∈ frontier P,
          y ∈ ⋃ (j : ℕ) (_ : j < min (k + 1) L.length) (_ : 3 ≤ L[j].card),
            frontier (convexHull ℝ (L[j] : Set Point)) := fun y hy ↦
        Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr
          ⟨lt_min (Nat.lt_succ_self k) hk, Set.mem_iUnion.mpr ⟨h3k, hy⟩⟩⟩
      rcases Finset.mem_insert.mp hG with rfl | hG
      · rw [frontier, hcl_intP, interior_interior] at hx
        exact hlift_P x (by rw [frontier, hclP.closure_eq]; exact hx)
      · rcases Finset.mem_union.mp hG with hGo | hGp
        · exact hlift_prev x (hℱ.2.2.2.2 G (Finset.mem_filter.mp hGo).1 hx)
        · obtain ⟨F, hFh, r, hr, rfl⟩ := hpiece_src G hGp
          have hF : F ∈ ℱ := (Finset.mem_filter.mp hFh).1
          have hF_open : IsOpen F := (hℱ.1 F hF).1
          have hF_conv : Convex ℝ F := (hℱ.1 F hF).2.2.1
          have hcl_sub : closure (F ∩ outerHalfPlane p r) ⊆ closure F :=
            closure_mono Set.inter_subset_left
          have hx_clF : x ∈ closure F := hcl_sub hx.1
          by_cases hxF : x ∈ F
          · -- `x ∈ F`, so `x ∉ outerHalfPlane p r` (since `F ∩ outerHalfPlane p r` is open) and
            -- `x ∈ closure (outerHalfPlane p r)`, hence `det2 (p (finNext r) - p r) (x - p r) = 0`.
            have hnot_out : x ∉ outerHalfPlane p r := fun hxO ↦
              hx.2 ((hF_open.inter (isOpen_outerHalfPlane p r)).interior_eq.symm ▸ ⟨hxF, hxO⟩)
            have hge0 : 0 ≤ det2 (p (finNext r) - p r) (x - p r) := not_lt.mp hnot_out
            have hle0 : det2 (p (finNext r) - p r) (x - p r) ≤ 0 := by
              have hcl_le : IsClosed {y : Point | det2 (p (finNext r) - p r) (y - p r) ≤ 0} := by
                have hcont : Continuous fun y : Point ↦ det2 (p (finNext r) - p r) (y - p r) := by
                  simp only [det2_apply]
                  exact (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp
                    (continuous_id.sub continuous_const))).sub
                    (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp
                    (continuous_id.sub continuous_const)))
                exact isClosed_le hcont continuous_const
              exact closure_minimal
                (fun y (hy : y ∈ F ∩ outerHalfPlane p r) ↦
                  show det2 (p (finNext r) - p r) (y - p r) ≤ 0 from le_of_lt hy.2) hcl_le hx.1
            have hdet0 : det2 (p (finNext r) - p r) (x - p r) = 0 := le_antisymm hle0 hge0
            obtain ⟨w, hwF, hw_seg⟩ := (Finset.mem_filter.mp hr).2
            have hxP : x ∈ P := by
              rw [hP_eq]
              exact mem_poly_of_mem_edge_line ha3 hp_cyc hF_conv
                (fun s hs ↦ hp_not_clF F hF s (subset_closure hs)) hwF hw_seg hxF hdet0
            have hx_not_int : x ∉ interior P := fun hint ↦ by
              have := (hp_cyc.mem_interior_convexHull_iff ha3).mp (hP_eq ▸ hint) r
              linarith
            exact hlift_P x (by rw [frontier, hclP.closure_eq]; exact ⟨hxP, hx_not_int⟩)
          · have hx_frontF : x ∈ frontier F := ⟨hx_clF, fun hint ↦ hxF (interior_subset hint)⟩
            exact hlift_prev x (hℱ.2.2.2.2 F hF hx_frontF)
  -- Step 3: Uniqueness of `interior P` as the face whose closure equals `P`.
  refine ⟨ℱ', hℱ'_arr, hcard_ℱ', interior P, ⟨Finset.mem_insert_self _ _, hcl_intP⟩, ?_⟩
  intro G ⟨hG, hclG⟩
  by_contra hne
  have hdisj := hℱ'_arr.2.1 (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    (Finset.mem_coe.mpr hG) (Ne.symm hne)
  obtain ⟨y, hy⟩ := hintP_ne
  have hy_clG : y ∈ closure G := hclG.symm ▸ interior_subset hy
  obtain ⟨z, hzP, hzG⟩ := mem_closure_iff.mp hy_clG (interior P) isOpen_interior hy
  exact Set.disjoint_left.mp hdisj hzP hzG

/-- Iterated bold augmentation over the entire overlap-greedy run `L`: yields an island
arrangement `ℱ` of all `≥ 3`-point islands in `L` with
`ℱ.card ≤ 1 + optPartition S col * L.length * (L.length - 1)`. -/
theorem exists_islandArrangement_all {α : Type*}
    {S : Finset Point} {col : Point → α} (hgp : InGeneralPosition S)
    {L : List (Finset Point)} (hL : IsOverlapGreedyRun S col L) :
    ∀ k ≤ L.length, ∃ ℱ : Finset (Set Point),
      IsIslandArrangement L k ℱ ∧
      ℱ.card ≤ (if k = 0 then 0 else 1) + optPartition S col * k * (k - 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨∅, isIslandArrangement_zero L, by simp⟩
  | succ k ih =>
    intro hkle
    have hk : k < L.length := Nat.lt_of_succ_le hkle
    obtain ⟨ℱ, hℱ, hcard⟩ := ih (Nat.le_of_succ_le hkle)
    by_cases hk0 : k = 0
    · subst hk0
      by_cases h3 : 3 ≤ L[0].card
      · obtain ⟨harr, _⟩ := bold_augmentation_base hgp hL hk h3
        exact ⟨{interior (convexHull ℝ (L[0] : Set Point))}, harr, by simp⟩
      · refine ⟨∅, ⟨by simp, by simp, by simp, ?_, by simp⟩, by simp⟩
        ext x; simp only [Set.mem_iUnion, Finset.notMem_empty, exists_prop, false_and,
          exists_false, false_iff, not_exists]
        intro j hj ⟨h3j, _⟩
        have hj0 : j = 0 := by omega
        subst hj0; exact h3 h3j
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      by_cases h3 : 3 ≤ L[k].card
      · obtain ⟨ℱ', hℱ', hcard', _⟩ := bold_augmentation hgp hL hk1 hk h3 hℱ
        refine ⟨ℱ', hℱ', ?_⟩
        simp only [hk0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hcard ⊢
        have hmul : optPartition S col * k * (k - 1) + 2 * optPartition S col * k =
            optPartition S col * (k + 1) * k := by
          cases k with
          | zero => omega
          | succ m => simp only [Nat.add_sub_cancel]; ring
        have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
        rw [hsub]
        omega
      · -- `L[k].card < 3`, so `ℱ` is already an island arrangement for `k + 1`!
        have hsame : IsIslandArrangement L (k + 1) ℱ := by
          refine ⟨hℱ.1, hℱ.2.1, ?_, ?_, ?_⟩
          · intro F hF
            obtain ⟨j, hj, h3j, hsub⟩ := hℱ.2.2.1 F hF
            exact ⟨j, lt_min ((lt_of_lt_of_le hj (min_le_left _ _)).trans (Nat.lt_succ_self k))
              (lt_of_lt_of_le hj (min_le_right _ _)), h3j, hsub⟩
          · rw [hℱ.2.2.2.1]
            ext x; simp only [Set.mem_iUnion]
            constructor
            · rintro ⟨j, hj, h3j, hx⟩
              exact ⟨j, lt_min ((lt_of_lt_of_le hj (min_le_left _ _)).trans (Nat.lt_succ_self k))
                (lt_of_lt_of_le hj (min_le_right _ _)), h3j, hx⟩
            · rintro ⟨j, hj, h3j, hx⟩
              have hjlt : j < k + 1 := lt_of_lt_of_le hj (min_le_left _ _)
              have hjk : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp hjlt) fun heq ↦
                h3 (heq ▸ h3j)
              exact ⟨j, lt_min hjk (lt_of_lt_of_le hj (min_le_right _ _)), h3j, hx⟩
          · intro F hF x hx
            have hx' := hℱ.2.2.2.2 F hF hx
            simp only [Set.mem_iUnion] at hx' ⊢
            obtain ⟨j, hj, h3j, hxj⟩ := hx'
            exact ⟨j, lt_min ((lt_of_lt_of_le hj (min_le_left _ _)).trans (Nat.lt_succ_self k))
              (lt_of_lt_of_le hj (min_le_right _ _)), h3j, hxj⟩
        refine ⟨ℱ, hsame, ?_⟩
        simp only [hk0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hcard ⊢
        have hmono : optPartition S col * k * (k - 1) ≤
          optPartition S col * (k + 1) * (k + 1 - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ k)) (by omega)
        omega


end Papers.arxiv_2402_13340
