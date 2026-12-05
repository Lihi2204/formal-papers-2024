module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhilesh Badra, Hemant Kumar Singh, "Center
   and radius of a subset of metric space", arXiv:2406.15772 (v1, 2024-06-22),
   https://arxiv.org/abs/2406.15772. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2406_15772.Defs
import Papers.arxiv_2406_15772.Union

/-!
# Two-Rectangle Subspace Discrepancy and Detached-Strut Wireframe Repair

Formalizes the Section 5 two-rectangle subspace example of Badra and Singh (`arXiv:2406.15772v1`)
under standard Lean axioms: `TwoRectanglesSolid` / `erratum_line716_solid`,
`TwoRectanglesWireframe` / `erratum_line716_wireframe`, and
`RepairedRectanglesWireframe` / `repaired_line716_wireframe`.

## Source correspondence

- `arXiv:2406.15772v1`, Section 5, Example at lines 716–727 (`(i)`–`(iv)`).

## Formalization Notes

In `arXiv:2406.15772v1`, lines 716–727 define `X ⊆ ℝ²` as `[0, 1] × [0, 2] ∪ [1, 2] × [0, 2]` and
assign positive radii to 1D segments in `X`. In `TwoRectanglesSolid`, every 1D segment has empty
interior and radius `0`; in `TwoRectanglesWireframe`, `(i)`–`(ii)` hold while `(1, 0)` lies in
`frontier ([0, 2] × {0})`, giving radius `1 / 2` in `(iii)`–`(iv)`. Detaching the middle strut to
`{1} × [1 / 10, 2]` in `RepairedRectanglesWireframe` satisfies all four parts `(i)`–`(iv)`.
-/

public section

namespace Papers.arxiv_2406_15772

open Metric Set Topology
open scoped ENNReal

private lemma vec2_zero (x y : ℝ) : (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) 0 = x := by simp
private lemma vec2_one (x y : ℝ) : (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) 1 = y := by simp
private lemma vec2_mem {P : EuclideanSpace ℝ (Fin 2) → Prop} {x₁ y₁ x₂ y₂ : ℝ}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (h : P !₂[x₂, y₂]) : P !₂[x₁, y₁] := by subst hx hy; exact h
private lemma infEDist_pair {X : Type*} [PseudoEMetricSpace X] (x a b : X) :
    infEDist x {a, b} = min (edist x a) (edist x b) := by
  rw [Set.insert_eq, infEDist_union, infEDist_singleton, infEDist_singleton]
private lemma euclidean_dist_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]
private lemma coord0_le_dist (p q : EuclideanSpace ℝ (Fin 2)) : |p 0 - q 0| ≤ dist p q := by
  rw [euclidean_dist_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (p 1 - q 1)])
private lemma coord1_le_dist (p q : EuclideanSpace ℝ (Fin 2)) : |p 1 - q 1| ≤ dist p q := by
  rw [euclidean_dist_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (p 0 - q 0)])

private lemma two_point_frontier_center_radius {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {pa pb pmid : X} {r : ℝ} (hr : 0 < r) (hfr : frontier S = {pa, pb})
    (hmid : pmid ∈ S) (hd_a : dist pmid pa = r) (hd_b : dist pmid pb = r)
    (hub : ∀ p ∈ S, min (dist p pa) (dist p pb) ≤ r)
    (hlt : ∀ p ∈ S, p ≠ pmid → min (dist p pa) (dist p pb) < r) :
    subsetCenter S = {pmid} ∧ subsetRadius S = ENNReal.ofReal r := by
  have hdist : ∀ p : X, infEDist p (frontier S) = ENNReal.ofReal (min (dist p pa) (dist p pb)) :=
    fun p ↦ by rw [hfr, infEDist_pair, edist_dist, edist_dist, ENNReal.ofReal_min]
  have hmid_d : infEDist pmid (frontier S) = ENNReal.ofReal r := by rw [hdist, hd_a, hd_b, min_self]
  have hcent : subsetCenter S = {pmid} := by
    ext p; simp only [mem_subsetCenter_iff, mem_singleton_iff]
    refine ⟨fun ⟨hp1, hp2⟩ ↦ ?_, fun h ↦ h ▸ ⟨hmid, fun q hq ↦ ?_⟩⟩
    · by_contra hne
      exact ((hdist p ▸ (ENNReal.ofReal_lt_ofReal_iff hr).mpr (hlt p hp1 hne))).not_ge
        (hmid_d ▸ hp2 pmid hmid)
    · rw [hmid_d, hdist]; exact ENNReal.ofReal_le_ofReal (hub q hq)
  have hm : pmid ∈ subsetCenter S := by rw [hcent]; rfl
  exact ⟨hcent, by rw [subsetRadius_eq_infEDist_of_mem hm, hmid_d]⟩

private lemma subtype_isClosed_vert (P : EuclideanSpace ℝ (Fin 2) → Prop) (x₀ a b : ℝ) :
    IsClosed {p : Subtype P | p.1 0 = x₀ ∧ p.1 1 ∈ Icc a b} :=
  (isClosed_eq ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val)
    continuous_const).inter
    (isClosed_Icc.preimage ((EuclideanSpace.proj 1).continuous.comp continuous_subtype_val))
private lemma subtype_isClosed_horiz (P : EuclideanSpace ℝ (Fin 2) → Prop) (y₀ a b : ℝ) :
    IsClosed {p : Subtype P | p.1 1 = y₀ ∧ p.1 0 ∈ Icc a b} :=
  (isClosed_eq ((EuclideanSpace.proj 1).continuous.comp continuous_subtype_val)
    continuous_const).inter
    (isClosed_Icc.preimage ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val))

private lemma notMem_interior_step {P : EuclideanSpace ℝ (Fin 2) → Prop} {S : Set (Subtype P)}
    {x₀ y₀ dx dy δ₀ : ℝ} (hp : P !₂[x₀, y₀]) (hδ₀ : 0 < δ₀) (hunit : dx ^ 2 + dy ^ 2 = 1)
    (hesc : ∀ t, 0 < t → t ≤ δ₀ → ∃ hq : P !₂[x₀ + dx * t, y₀ + dy * t],
      (⟨!₂[x₀ + dx * t, y₀ + dy * t], hq⟩ : Subtype P) ∉ S) :
    (⟨!₂[x₀, y₀], hp⟩ : Subtype P) ∉ interior S := fun hint ↦ by
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
  have ht_pos : 0 < min (r / 2) δ₀ := lt_min (half_pos hr_pos) hδ₀
  obtain ⟨hqP, hqS⟩ := hesc _ ht_pos (min_le_right _ _)
  refine hqS (interior_subset (hball ?_))
  rw [Metric.mem_ball, Subtype.dist_eq, euclidean_dist_eq, vec2_zero, vec2_zero, vec2_one, vec2_one,
    show (x₀ + dx * min (r / 2) δ₀ - x₀) ^ 2 + (y₀ + dy * min (r / 2) δ₀ - y₀) ^ 2 =
      (dx ^ 2 + dy ^ 2) * (min (r / 2) δ₀) ^ 2 by ring, hunit, one_mul, Real.sqrt_sq ht_pos.le]
  exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)

private lemma vert_seg_int {P : EuclideanSpace ℝ (Fin 2) → Prop}
    (hmid : ∀ p : EuclideanSpace ℝ (Fin 2), P p → p 1 ≠ 0 → p 1 ≠ 2 →
      p 0 = 0 ∨ p 0 = 1 ∨ p 0 = 2)
    {x₀ a b : ℝ} (hx₀ : x₀ = 0 ∨ x₀ = 1 ∨ x₀ = 2) (ha : 0 ≤ a) (hb : b ≤ 2) :
    ∀ y, a < y → y < b → ∃ δ > 0, ∀ q : Subtype P,
      dist q.1 !₂[x₀, y] < δ → q.1 0 = x₀ ∧ q.1 1 ∈ Icc a b := fun y hya hyb ↦
  ⟨min (1 / 2) (min (y - a) (b - y)),
    lt_min (by norm_num) (lt_min (by linarith) (by linarith)), fun q hq ↦ by
      have h0 := (coord0_le_dist q.1 !₂[x₀, y]).trans_lt (hq.trans_le (min_le_left _ _))
      have h1a := (coord1_le_dist q.1 !₂[x₀, y]).trans_lt
        (hq.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have h1b := (coord1_le_dist q.1 !₂[x₀, y]).trans_lt
        (hq.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      rw [vec2_zero, abs_lt] at h0; rw [vec2_one, abs_lt] at h1a h1b
      have hq0 := hmid q.1 q.2 (by linarith) (by linarith)
      exact ⟨by rcases hx₀ with rfl | rfl | rfl <;> rcases hq0 with hq0 | hq0 | hq0 <;> linarith,
        ⟨by linarith, by linarith⟩⟩⟩

private lemma subtype_vert_center_radius {P : EuclideanSpace ℝ (Fin 2) → Prop} {x₀ a b : ℝ}
    (hab : a < b) (hmem : ∀ y ∈ Icc a b, P !₂[x₀, y])
    (hint : ∀ y, a < y → y < b → ∃ δ > 0, ∀ q : Subtype P,
      dist q.1 !₂[x₀, y] < δ → q.1 0 = x₀ ∧ q.1 1 ∈ Icc a b)
    (hna : ⟨!₂[x₀, a], hmem a (left_mem_Icc.mpr hab.le)⟩ ∉
      interior {p : Subtype P | p.1 0 = x₀ ∧ p.1 1 ∈ Icc a b})
    (hnb : ⟨!₂[x₀, b], hmem b (right_mem_Icc.mpr hab.le)⟩ ∉
      interior {p : Subtype P | p.1 0 = x₀ ∧ p.1 1 ∈ Icc a b}) :
    let S : Set (Subtype P) := {p | p.1 0 = x₀ ∧ p.1 1 ∈ Icc a b}
    let pa : Subtype P := ⟨!₂[x₀, a], hmem a (left_mem_Icc.mpr hab.le)⟩
    let pb : Subtype P := ⟨!₂[x₀, b], hmem b (right_mem_Icc.mpr hab.le)⟩
    let pmid : Subtype P := ⟨!₂[x₀, (a + b) / 2], hmem _ ⟨by linarith, by linarith⟩⟩
    frontier S = {pa, pb} ∧ subsetCenter S = {pmid} ∧
      subsetRadius S = ENNReal.ofReal ((b - a) / 2) := by
  intro S pa pb pmid
  have hcl : IsClosed S := subtype_isClosed_vert P x₀ a b
  have hfr : frontier S = {pa, pb} := by
    refine subset_antisymm ?_ ?_
    · intro p ⟨hp_cl, hp_nint⟩
      have hpS := hcl.closure_subset_iff.mpr subset_rfl hp_cl
      by_cases hpa : p.1 1 = a
      · exact Or.inl (Subtype.ext (by ext i; fin_cases i <;> simp [pa, hpS.1, hpa]))
      · by_cases hpb : p.1 1 = b
        · exact Or.inr (Subtype.ext (by ext i; fin_cases i <;> simp [pb, hpS.1, hpb]))
        · obtain ⟨δ, hδ, hball⟩ := hint (p.1 1)
            (lt_of_le_of_ne hpS.2.1 (Ne.symm hpa)) (lt_of_le_of_ne hpS.2.2 hpb)
          refine False.elim (hp_nint (mem_interior.mpr ⟨Metric.ball p δ, fun q hq ↦ hball q ?_,
            Metric.isOpen_ball, Metric.mem_ball_self hδ⟩))
          exact (show dist q.1 !₂[x₀, p.1 1] = dist q p by
            rw [Subtype.dist_eq]; congr 1; ext i; fin_cases i <;> simp [hpS.1]).trans_lt
            (Metric.mem_ball.mp hq)
    · rintro p (rfl | rfl)
      · exact ⟨subset_closure ⟨vec2_zero x₀ a, (vec2_one x₀ a).symm ▸ left_mem_Icc.mpr hab.le⟩, hna⟩
      · exact ⟨subset_closure ⟨vec2_zero x₀ b, (vec2_one x₀ b).symm ▸ right_mem_Icc.mpr hab.le⟩,
          hnb⟩
  have hd_ab : ∀ p ∈ S, dist p pa = p.1 1 - a ∧ dist p pb = b - p.1 1 := fun p hp ↦
    ⟨by change dist p.1 !₂[x₀, a] = p.1 1 - a; rw [euclidean_dist_eq, hp.1, vec2_zero, vec2_one]
        simp [Real.sqrt_sq (sub_nonneg.mpr hp.2.1)],
     by change dist p.1 !₂[x₀, b] = b - p.1 1; rw [euclidean_dist_eq, hp.1, vec2_zero, vec2_one]
        simp [Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.mpr hp.2.2)]⟩
  have hmidS : pmid ∈ S := ⟨vec2_zero x₀ _, by rw [vec2_one]; exact ⟨by linarith, by linarith⟩⟩
  have hmid1 : pmid.1 1 = (a + b) / 2 := vec2_one x₀ _
  obtain ⟨hc, hr⟩ := two_point_frontier_center_radius (by linarith : 0 < (b - a) / 2) hfr hmidS
    (by rw [(hd_ab pmid hmidS).1, hmid1]; ring) (by rw [(hd_ab pmid hmidS).2, hmid1]; ring)
    (fun p hp ↦ by
      rw [(hd_ab p hp).1, (hd_ab p hp).2]; by_contra! h; simp only [lt_min_iff] at h; linarith)
    (fun p hp hne ↦ by
      rw [(hd_ab p hp).1, (hd_ab p hp).2]
      have hp1 : p.1 1 ≠ (a + b) / 2 := fun heq ↦ hne (Subtype.ext (by
        ext i; fin_cases i <;> simp [pmid, hp.1, heq]))
      by_contra! h; simp only [le_min_iff] at h; exact hp1 (by linarith))
  exact ⟨hfr, hc, hr⟩

private lemma outer_edges_parts_i_ii {P : EuclideanSpace ℝ (Fin 2) → Prop}
    (hh0 : ∀ x ∈ Icc 0 2, P !₂[x, 0]) (hh2 : ∀ x ∈ Icc 0 2, P !₂[x, 2])
    (hv0 : ∀ y ∈ Icc 0 2, P !₂[0, y]) (hv2 : ∀ y ∈ Icc 0 2, P !₂[2, y])
    (hmid : ∀ p : EuclideanSpace ℝ (Fin 2), P p → p 1 ≠ 0 → p 1 ≠ 2 →
      p 0 = 0 ∨ p 0 = 1 ∨ p 0 = 2) :
    let L : Set (Subtype P) := {p | p.1 0 = 0 ∧ p.1 1 ∈ Icc 0 2}
    let R₁ : Set (Subtype P) := {p | p.1 0 = 2 ∧ p.1 1 ∈ Icc 1 2}
    let R₂ : Set (Subtype P) := {p | p.1 0 = 2 ∧ p.1 1 ∈ Icc 0 2}
    let qL : Subtype P := ⟨!₂[0, 1], hv0 1 ⟨by norm_num, by norm_num⟩⟩
    let qR : Subtype P := ⟨!₂[2, 1], hv2 1 ⟨by norm_num, by norm_num⟩⟩
    (subsetRadius L = ENNReal.ofReal 1 ∧ subsetRadius R₁ = ENNReal.ofReal (1 / 2) ∧
      subsetCenter L = {qL} ∧ centerTrim L R₁ = ∅ ∧
      subsetCenter (L ∪ R₁) = {qL} ∧ subsetRadius (L ∪ R₁) = ENNReal.ofReal 1) ∧
    (subsetRadius R₂ = ENNReal.ofReal 1 ∧ subsetCenter R₂ = {qR} ∧
      centerTrim L R₂ = ∅ ∧ centerTrim R₂ L = ∅ ∧
      subsetCenter (L ∪ R₂) = {qL, qR} ∧ subsetRadius (L ∪ R₂) = ENNReal.ofReal 1) := by
  intro L R₁ R₂ qL qR
  have hesc_h : ∀ {x₀ y₀ a b dx : ℝ} (hp : P !₂[x₀, y₀]) (hdx : dx = 1 ∨ dx = -1)
      (hh : ∀ x ∈ Icc 0 2, P !₂[x, y₀]) (hx₀ : x₀ = 0 ∧ dx = 1 ∨ x₀ = 2 ∧ dx = -1),
      (⟨!₂[x₀, y₀], hp⟩ : Subtype P) ∉ interior {p : Subtype P | p.1 0 = x₀ ∧ p.1 1 ∈ Icc a b} :=
    fun {x₀ y₀ a b dx} hp hdx hh hx₀ ↦
      notMem_interior_step hp (by norm_num : (0 : ℝ) < 1 / 2) (dx := dx) (dy := 0)
        (by rcases hdx with rfl | rfl <;> norm_num) fun t ht ht_le ↦
          ⟨vec2_mem rfl (by ring) (hh (x₀ + dx * t)
            (by rcases hx₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by linarith, by linarith⟩)),
            fun h ↦ by have h0 := h.1; rw [vec2_zero] at h0; rcases hdx with rfl | rfl <;> linarith⟩
  have hA₁_cr := subtype_vert_center_radius (by norm_num : (0 : ℝ) < 2) hv0
    (vert_seg_int hmid (Or.inl rfl) le_rfl le_rfl)
    (hesc_h _ (Or.inl rfl) hh0 (Or.inl ⟨rfl, rfl⟩)) (hesc_h _ (Or.inl rfl) hh2 (Or.inl ⟨rfl, rfl⟩))
  have hA₁_cent : subsetCenter L = {qL} := by
    convert hA₁_cr.2.1 using 2; ext i; fin_cases i <;> norm_num [qL]
  have hA₁_rad : subsetRadius L = ENNReal.ofReal 1 := by convert hA₁_cr.2.2 using 2; norm_num
  have hB₁_cr := subtype_vert_center_radius (by norm_num : (1 : ℝ) < 2)
    (fun y hy ↦ hv2 y ⟨by linarith [hy.1], hy.2⟩)
    (vert_seg_int hmid (Or.inr (Or.inr rfl)) zero_le_one le_rfl)
    (notMem_interior_step _ (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : 0 ^ 2 + (-1) ^ 2 = (1 : ℝ)) fun t ht ht_le ↦
        ⟨vec2_mem (by ring) (by ring) (hv2 (1 - t) ⟨by linarith, by linarith⟩),
          fun h ↦ by have h1 := h.2.1; rw [vec2_one] at h1; linarith⟩)
    (hesc_h _ (Or.inr rfl) hh2 (Or.inr ⟨rfl, rfl⟩))
  have hB₁_rad : subsetRadius R₁ = ENNReal.ofReal (1 / 2) := by convert hB₁_cr.2.2 using 2; norm_num
  have hB₂_cr := subtype_vert_center_radius (by norm_num : (0 : ℝ) < 2) hv2
    (vert_seg_int hmid (Or.inr (Or.inr rfl)) le_rfl le_rfl)
    (hesc_h _ (Or.inr rfl) hh0 (Or.inr ⟨rfl, rfl⟩)) (hesc_h _ (Or.inr rfl) hh2 (Or.inr ⟨rfl, rfl⟩))
  have hB₂_cent : subsetCenter R₂ = {qR} := by
    convert hB₂_cr.2.1 using 2; ext i; fin_cases i <;> norm_num [qR]
  have hB₂_rad : subsetRadius R₂ = ENNReal.ofReal 1 := by convert hB₂_cr.2.2 using 2; norm_num
  have hsep_v : ∀ a : ℝ,
      Disjoint (closure L) {p : Subtype P | p.1 0 = 2 ∧ p.1 1 ∈ Icc a 2} ∧
        Disjoint L (closure {p : Subtype P | p.1 0 = 2 ∧ p.1 1 ∈ Icc a 2}) := fun a ↦ by
    rw [(subtype_isClosed_vert P 0 0 2).closure_eq, (subtype_isClosed_vert P 2 a 2).closure_eq]
    exact ⟨disjoint_left.mpr fun p h1 h2 ↦ by linarith [h1.1, h2.1],
      disjoint_left.mpr fun p h1 h2 ↦ by linarith [h1.1, h2.1]⟩
  have htrim_aux : ∀ {S : Set (Subtype P)} (hclS : IsClosed S) {xS : ℝ}
      (hxS : ∀ q ∈ S, q.1 0 = xS) {c : Subtype P} {xC : ℝ} (hxC : c.1 0 = xC)
      (hgap : 1 ≤ |xC - xS|) {T : Set (Subtype P)} (hcT : subsetCenter T = {c})
      (hrT : subsetRadius T = ENNReal.ofReal 1), centerTrim T S = ∅ := by
    intro S hclS xS hxS c xC hxC hgap T hcT hrT
    refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
    obtain ⟨hp_c, hp_lt⟩ := mem_centerTrim_iff.mp hp
    rw [hcT] at hp_c; subst hp_c; rw [hrT] at hp_lt
    refine hp_lt.not_ge (le_infEDist.mpr fun q hq ↦ ?_)
    rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
    have h := coord0_le_dist p.1 q.1
    rw [hxC, hxS q (hclS.closure_subset_iff.mpr subset_rfl hq.1)] at h; exact hgap.trans h
  have htrim₁ := htrim_aux (subtype_isClosed_vert P 2 1 2) (fun _ h ↦ h.1) (vec2_zero 0 1)
    (by norm_num) hA₁_cent hA₁_rad
  have htrim₂A := htrim_aux (subtype_isClosed_vert P 2 0 2) (fun _ h ↦ h.1) (vec2_zero 0 1)
    (by norm_num) hA₁_cent hA₁_rad
  have htrim₂B := htrim_aux (subtype_isClosed_vert P 0 0 2) (fun _ h ↦ h.1) (vec2_zero 2 1)
    (by norm_num) hB₂_cent hB₂_rad
  have hgt₁ : subsetRadius R₁ < subsetRadius L := by
    rw [hB₁_rad, hA₁_rad]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  have hne₁ : (subsetCenter L \ centerTrim L R₁).Nonempty := by
    rw [hA₁_cent, htrim₁, sdiff_empty]; exact ⟨qL, rfl⟩
  have heq₂ : subsetRadius L = subsetRadius R₂ := hA₁_rad.trans hB₂_rad.symm
  have hne₂ : ((subsetCenter L \ centerTrim L R₂) ∪ (subsetCenter R₂ \ centerTrim R₂ L)).Nonempty :=
    by rw [hA₁_cent, htrim₂A, sdiff_empty]; exact ⟨qL, Or.inl rfl⟩
  exact ⟨⟨hA₁_rad, hB₁_rad, hA₁_cent, htrim₁,
      by rw [subsetCenter_union_of_subsetRadius_gt (hsep_v 1) hgt₁ hne₁, hA₁_cent, htrim₁,
          sdiff_empty],
      by rw [subsetRadius_union_of_subsetRadius_gt (hsep_v 1) hgt₁ hne₁, hA₁_rad]⟩,
    ⟨hB₂_rad, hB₂_cent, htrim₂A, htrim₂B,
      by rw [subsetCenter_union_of_subsetRadius_eq (hsep_v 0) heq₂ hne₂, hA₁_cent, hB₂_cent,
          htrim₂A, htrim₂B, sdiff_empty, sdiff_empty]; rfl,
      by rw [subsetRadius_union_of_subsetRadius_eq (hsep_v 0) heq₂ hne₂, hA₁_rad]⟩⟩

/-- The filled planar union of the two adjacent rectangles `[0, 1] × [0, 2]` and
`[1, 2] × [0, 2]`, equal to `[0, 2] × [0, 2]` in `EuclideanSpace ℝ (Fin 2)`. -/
abbrev TwoRectanglesSolid : Type :=
  {p : EuclideanSpace ℝ (Fin 2) // p 0 ∈ Icc 0 2 ∧ p 1 ∈ Icc 0 2}

/-- In `TwoRectanglesSolid`, the union of `[0, 1] × [0, 2]` and `[1, 2] × [0, 2]` equals
`[0, 2] × [0, 2]`, and every nonempty horizontal or vertical line segment has empty interior,
equals its own center, and has radius `0 ≠ ENNReal.ofReal 1`. -/
theorem erratum_line716_solid :
    (∀ p : EuclideanSpace ℝ (Fin 2),
      ((p 0 ∈ Icc 0 1 ∧ p 1 ∈ Icc 0 2) ∨ (p 0 ∈ Icc 1 2 ∧ p 1 ∈ Icc 0 2)) ↔
        (p 0 ∈ Icc 0 2 ∧ p 1 ∈ Icc 0 2)) ∧
      (∀ y₀ a b : ℝ, y₀ ∈ Icc 0 2 → 0 ≤ a → a ≤ b → b ≤ 2 →
        let S : Set TwoRectanglesSolid := {p | p.1 1 = y₀ ∧ p.1 0 ∈ Icc a b}
        interior S = ∅ ∧ subsetCenter S = S ∧ subsetRadius S = 0 ∧
          subsetRadius S ≠ ENNReal.ofReal 1) ∧
      (∀ x₀ a b : ℝ, x₀ ∈ Icc 0 2 → 0 ≤ a → a ≤ b → b ≤ 2 →
        let S : Set TwoRectanglesSolid := {p | p.1 0 = x₀ ∧ p.1 1 ∈ Icc a b}
        interior S = ∅ ∧ subsetCenter S = S ∧ subsetRadius S = 0 ∧
          subsetRadius S ≠ ENNReal.ofReal 1) := by
  refine ⟨fun p ↦ ⟨?_, fun ⟨⟨hx0, hx2⟩, hy⟩ ↦
    (le_total (p 0) 1).imp (fun h ↦ ⟨⟨hx0, h⟩, hy⟩) (fun h ↦ ⟨⟨h, hx2⟩, hy⟩)⟩, ?_, ?_⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact ⟨⟨hx.1, hx.2.trans (by norm_num)⟩, hy⟩
    · exact ⟨⟨(by norm_num : (0 : ℝ) ≤ 1).trans hx.1, hx.2⟩, hy⟩
  · intro y₀ a b hy₀ ha hab hb S
    have hint : interior S = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      have hp_eq : p = ⟨!₂[p.1 0, y₀], ⟨by rw [vec2_zero]; exact p.2.1,
          by rw [vec2_one]; exact hy₀⟩⟩ := by ext i; fin_cases i <;> simp [(interior_subset hp).1]
      refine notMem_interior_step _ (by norm_num : (0 : ℝ) < 1 / 2)
        (dx := 0) (dy := if y₀ ≤ 1 then 1 else -1) (by split_ifs <;> norm_num)
        (fun t ht ht_le ↦ ⟨⟨by rw [vec2_zero, zero_mul, add_zero]; exact p.2.1,
          by rw [vec2_one]; split_ifs <;> exact ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩⟩,
          fun h ↦ ?_⟩) (hp_eq ▸ hp)
      have h1 := h.1; rw [vec2_one] at h1; split_ifs at h1 <;> linarith
    have hrad : subsetRadius S = 0 := subsetRadius_of_interior_eq_empty
      ⟨⟨!₂[a, y₀], ⟨by rw [vec2_zero]; exact ⟨ha, hab.trans hb⟩, by rw [vec2_one]; exact hy₀⟩⟩,
        ⟨vec2_one a y₀, by rw [vec2_zero]; exact ⟨le_rfl, hab⟩⟩⟩ hint
    exact ⟨hint, subsetCenter_of_interior_eq_empty hint, hrad, by simp [hrad]⟩
  · intro x₀ a b hx₀ ha hab hb S
    have hint : interior S = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      have hp_eq : p = ⟨!₂[x₀, p.1 1], ⟨by rw [vec2_zero]; exact hx₀,
          by rw [vec2_one]; exact p.2.2⟩⟩ := by ext i; fin_cases i <;> simp [(interior_subset hp).1]
      refine notMem_interior_step _ (by norm_num : (0 : ℝ) < 1 / 2)
        (dx := if x₀ ≤ 1 then 1 else -1) (dy := 0) (by split_ifs <;> norm_num)
        (fun t ht ht_le ↦ ⟨⟨by rw [vec2_zero]; split_ifs <;>
            exact ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩,
          by rw [vec2_one, zero_mul, add_zero]; exact p.2.2⟩, fun h ↦ ?_⟩) (hp_eq ▸ hp)
      have h0 := h.1; rw [vec2_zero] at h0; split_ifs at h0 <;> linarith
    have hrad : subsetRadius S = 0 := subsetRadius_of_interior_eq_empty
      ⟨⟨!₂[x₀, a], ⟨by rw [vec2_zero]; exact hx₀, by rw [vec2_one]; exact ⟨ha, hab.trans hb⟩⟩⟩,
        ⟨vec2_zero x₀ a, by rw [vec2_one]; exact ⟨le_rfl, hab⟩⟩⟩ hint
    exact ⟨hint, subsetCenter_of_interior_eq_empty hint, hrad, by simp [hrad]⟩

/-- The 1D boundary wireframe of the two adjacent rectangles `[0, 1] × [0, 2]` and
`[1, 2] × [0, 2]` in `EuclideanSpace ℝ (Fin 2)`. -/
abbrev TwoRectanglesWireframe : Type :=
  {p : EuclideanSpace ℝ (Fin 2) //
    (p 1 ∈ ({0, 2} : Set ℝ) ∧ p 0 ∈ Icc 0 2) ∨ (p 0 ∈ ({0, 1, 2} : Set ℝ) ∧ p 1 ∈ Icc 0 2)}

/-- In `TwoRectanglesWireframe`, the outer vertical-edge unions have radius `1`, whereas for the
bottom segment `A₃ = [0, 2] × {0}`, the shared vertex `(1, 0)` belongs to `frontier A₃`, giving
`subsetCenter A₃ = {(0.5, 0), (1.5, 0)}` and `subsetRadius A₃ = 1 / 2 ≠ 1`. -/
theorem erratum_line716_wireframe :
    let A₁ : Set TwoRectanglesWireframe := {p | p.1 0 = 0 ∧ p.1 1 ∈ Icc 0 2}
    let B₁ : Set TwoRectanglesWireframe := {p | p.1 0 = 2 ∧ p.1 1 ∈ Icc 1 2}
    let B₂ : Set TwoRectanglesWireframe := {p | p.1 0 = 2 ∧ p.1 1 ∈ Icc 0 2}
    let A₃ : Set TwoRectanglesWireframe := {p | p.1 1 = 0 ∧ p.1 0 ∈ Icc 0 2}
    let p01 : TwoRectanglesWireframe := ⟨!₂[0, 1], Or.inr ⟨by simp, by norm_num⟩⟩
    let p21 : TwoRectanglesWireframe := ⟨!₂[2, 1], Or.inr ⟨by simp, by norm_num⟩⟩
    let p00 : TwoRectanglesWireframe := ⟨!₂[0, 0], Or.inl ⟨by simp, by norm_num⟩⟩
    let p10 : TwoRectanglesWireframe := ⟨!₂[1, 0], Or.inl ⟨by simp, by norm_num⟩⟩
    let p20 : TwoRectanglesWireframe := ⟨!₂[2, 0], Or.inl ⟨by simp, by norm_num⟩⟩
    let p05_0 : TwoRectanglesWireframe := ⟨!₂[1 / 2, 0], Or.inl ⟨by simp, by norm_num⟩⟩
    let p15_0 : TwoRectanglesWireframe := ⟨!₂[3 / 2, 0], Or.inl ⟨by simp, by norm_num⟩⟩
    (subsetRadius A₁ = ENNReal.ofReal 1 ∧ subsetRadius B₁ = ENNReal.ofReal (1 / 2) ∧
      subsetCenter A₁ = {p01} ∧ centerTrim A₁ B₁ = ∅ ∧
      subsetCenter (A₁ ∪ B₁) = {p01} ∧ subsetRadius (A₁ ∪ B₁) = ENNReal.ofReal 1) ∧
    (subsetRadius B₂ = ENNReal.ofReal 1 ∧ subsetCenter B₂ = {p21} ∧
      centerTrim A₁ B₂ = ∅ ∧ centerTrim B₂ A₁ = ∅ ∧
      subsetCenter (A₁ ∪ B₂) = {p01, p21} ∧ subsetRadius (A₁ ∪ B₂) = ENNReal.ofReal 1) ∧
    (frontier A₃ = {p00, p10, p20} ∧ p10 ∈ frontier A₃ ∧
      subsetCenter A₃ = {p05_0, p15_0} ∧ subsetRadius A₃ = ENNReal.ofReal (1 / 2) ∧
      subsetRadius A₃ ≠ ENNReal.ofReal 1) := by
  intro A₁ B₁ B₂ A₃ p01 p21 p00 p10 p20 p05_0 p15_0
  let PW : EuclideanSpace ℝ (Fin 2) → Prop := fun p ↦
    (p 1 ∈ ({0, 2} : Set ℝ) ∧ p 0 ∈ Icc 0 2) ∨ (p 0 ∈ ({0, 1, 2} : Set ℝ) ∧ p 1 ∈ Icc 0 2)
  obtain ⟨h_part1, h_part2⟩ := outer_edges_parts_i_ii (P := PW)
    (fun _ h ↦ Or.inl ⟨by simp, by simpa using h⟩) (fun _ h ↦ Or.inl ⟨by simp, by simpa using h⟩)
    (fun _ h ↦ Or.inr ⟨by simp, by simpa using h⟩) (fun _ h ↦ Or.inr ⟨by simp, by simpa using h⟩)
    fun p hp hy0 hy2 ↦ by
      rcases hp with ⟨h, _⟩ | ⟨h0, _⟩
      · simp only [mem_insert_iff, mem_singleton_iff] at h; rcases h with h | h <;> contradiction
      · simpa only [mem_insert_iff, mem_singleton_iff] using h0
  have hclA₃ : IsClosed A₃ := subtype_isClosed_horiz PW 0 0 2
  have hvert_fr : ∀ {x₀ : ℝ} (hp : PW !₂[x₀, 0]), x₀ ∈ ({0, 1, 2} : Set ℝ) → x₀ ∈ Icc 0 2 →
      (⟨!₂[x₀, 0], hp⟩ : TwoRectanglesWireframe) ∈ frontier A₃ := fun {x₀} hp hx₀ _ ↦
    ⟨subset_closure ⟨vec2_one x₀ 0, by rwa [vec2_zero]⟩,
      notMem_interior_step hp zero_lt_one (by norm_num : 0 ^ 2 + 1 ^ 2 = (1 : ℝ)) fun t ht ht_le ↦
        ⟨Or.inr ⟨by simpa using hx₀, by rw [vec2_one]; exact ⟨by linarith, by linarith⟩⟩,
          fun h ↦ by have h1 := h.1; rw [vec2_one] at h1; linarith⟩⟩
  have hfrA₃ : frontier A₃ = {p00, p10, p20} := by
    refine subset_antisymm ?_ ?_
    · intro p ⟨hp_cl, hp_nint⟩
      have hpA : p ∈ A₃ := hclA₃.closure_subset_iff.mpr subset_rfl hp_cl
      by_cases hx : p.1 0 = 0 ∨ p.1 0 = 1 ∨ p.1 0 = 2
      · rcases hx with hx | hx | hx
        · exact Or.inl (Subtype.ext (by ext i; fin_cases i <;> simp [p00, hpA.1, hx]))
        · exact Or.inr (Or.inl (Subtype.ext (by ext i; fin_cases i <;> simp [p10, hpA.1, hx])))
        · exact Or.inr (Or.inr (Subtype.ext (by ext i; fin_cases i <;> simp [p20, hpA.1, hx])))
      · push Not at hx
        let δ := min (1 / 2) (min |p.1 0| (min |p.1 0 - 1| |p.1 0 - 2|))
        have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (abs_pos.mpr hx.1)
          (lt_min (abs_pos.mpr (sub_ne_zero.mpr hx.2.1)) (abs_pos.mpr (sub_ne_zero.mpr hx.2.2))))
        refine False.elim (hp_nint (mem_interior.mpr ⟨Metric.ball p δ, fun q hq ↦ ?_,
          Metric.isOpen_ball, Metric.mem_ball_self hδ_pos⟩))
        have hd : dist q.1 p.1 < δ := Metric.mem_ball.mp hq
        have h0 := (coord0_le_dist q.1 p.1).trans_lt hd
        have hq1_lt : |q.1 1| < 1 / 2 := by
          have h1 := (coord1_le_dist q.1 p.1).trans_lt (hd.trans_le (min_le_left _ _))
          rwa [hpA.1, sub_zero] at h1
        rcases q.2 with ⟨hqy, hqx⟩ | ⟨hqx, _⟩
        · simp only [mem_insert_iff, mem_singleton_iff] at hqy
          exact hqy.elim (fun h ↦ ⟨h, hqx⟩) fun h ↦ by
            rw [h, abs_of_pos (by norm_num)] at hq1_lt; linarith
        · simp only [mem_insert_iff, mem_singleton_iff] at hqx
          dsimp only [δ] at h0; simp only [lt_min_iff] at h0
          rcases hqx with hqx | hqx | hqx
          · rw [hqx, zero_sub, abs_neg] at h0; exact False.elim h0.2.1.false
          · rw [hqx, abs_sub_comm] at h0; exact False.elim h0.2.2.1.false
          · rw [hqx, abs_sub_comm] at h0; exact False.elim h0.2.2.2.false
    · rintro p (rfl | rfl | rfl)
      exacts [hvert_fr _ (by simp) (by norm_num), hvert_fr _ (by simp) (by norm_num),
        hvert_fr _ (by simp) (by norm_num)]
  have hdist_A₃ : ∀ p ∈ A₃, infEDist p (frontier A₃) =
      ENNReal.ofReal (min (p.1 0) (min |p.1 0 - 1| (2 - p.1 0))) := fun p hp ↦ by
    have hd_pt : ∀ (q : TwoRectanglesWireframe) (x₀ : ℝ), q.1 = !₂[x₀, 0] →
        dist p q = |p.1 0 - x₀| := fun q x₀ hq ↦ by
      rw [Subtype.dist_eq, hq, euclidean_dist_eq, hp.1, vec2_zero, vec2_one]
      simp [Real.sqrt_sq_eq_abs]
    rw [hfrA₃, Set.insert_eq p00, infEDist_union, infEDist_singleton, infEDist_pair,
      edist_dist, edist_dist, edist_dist, hd_pt p00 0 rfl, hd_pt p10 1 rfl, hd_pt p20 2 rfl,
      sub_zero, abs_of_nonneg hp.2.1, abs_of_nonpos (sub_nonpos.mpr hp.2.2), neg_sub,
      ENNReal.ofReal_min, ENNReal.ofReal_min]
  have hm1 : p05_0 ∈ A₃ := ⟨vec2_one _ 0, by rw [vec2_zero]; norm_num⟩
  have hm2 : p15_0 ∈ A₃ := ⟨vec2_one _ 0, by rw [vec2_zero]; norm_num⟩
  have hv1 : infEDist p05_0 (frontier A₃) = ENNReal.ofReal (1 / 2) := by
    rw [hdist_A₃ p05_0 hm1, show p05_0.1 0 = 1 / 2 from vec2_zero _ 0]; norm_num
  have hv2 : infEDist p15_0 (frontier A₃) = ENNReal.ofReal (1 / 2) := by
    rw [hdist_A₃ p15_0 hm2, show p15_0.1 0 = 3 / 2 from vec2_zero _ 0]; norm_num
  have hA₃_ub : ∀ p ∈ A₃, min (p.1 0) (min |p.1 0 - 1| (2 - p.1 0)) ≤ 1 / 2 := fun p _ ↦ by
    by_contra! h; simp only [lt_min_iff, lt_abs] at h; rcases h.2.1 with h1 | h1 <;> linarith
  have hA₃_cent : subsetCenter A₃ = {p05_0, p15_0} := by
    ext p; simp only [mem_subsetCenter_iff, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hpA, hpmax⟩ ↦ ?_, ?_⟩
    · by_contra hne; push Not at hne
      have hx05 : p.1 0 ≠ 1 / 2 := fun h ↦
        hne.1 (Subtype.ext (by ext i; fin_cases i <;> simp [p05_0, hpA.1, h]))
      have hx15 : p.1 0 ≠ 3 / 2 := fun h ↦
        hne.2 (Subtype.ext (by ext i; fin_cases i <;> simp [p15_0, hpA.1, h]))
      have hlt : min (p.1 0) (min |p.1 0 - 1| (2 - p.1 0)) < 1 / 2 := by
        by_contra! h; simp only [le_min_iff, le_abs] at h
        exact h.2.1.elim (fun _ ↦ hx15 (by linarith)) (fun _ ↦ hx05 (by linarith))
      exact ((hdist_A₃ p hpA ▸ (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hlt)).not_ge
        (hv1 ▸ hpmax p05_0 hm1)
    · rintro (rfl | rfl)
      exacts [⟨hm1, fun q hq ↦ hv1 ▸ hdist_A₃ q hq ▸ ENNReal.ofReal_le_ofReal (hA₃_ub q hq)⟩,
        ⟨hm2, fun q hq ↦ hv2 ▸ hdist_A₃ q hq ▸ ENNReal.ofReal_le_ofReal (hA₃_ub q hq)⟩]
  have hA₃_rad : subsetRadius A₃ = ENNReal.ofReal (1 / 2) := by
    rw [subsetRadius_eq_infEDist_of_mem (by rw [hA₃_cent]; exact Or.inl rfl : p05_0 ∈ _), hv1]
  refine ⟨h_part1, h_part2, ⟨hfrA₃, by rw [hfrA₃]; simp, hA₃_cent, hA₃_rad, fun h ↦ ?_⟩⟩
  have h' := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp (hA₃_rad.symm.trans h)
  norm_num at h'

/-- Repaired planar wireframe obtained by detaching the middle vertical strut from `y = 0`:
the outer boundary of `[0, 2] × [0, 2]` together with `{1} × [1 / 10, 2]`. -/
abbrev RepairedRectanglesWireframe : Type :=
  {p : EuclideanSpace ℝ (Fin 2) //
    (p 1 ∈ ({0, 2} : Set ℝ) ∧ p 0 ∈ Icc 0 2) ∨
      (p 0 ∈ ({0, 2} : Set ℝ) ∧ p 1 ∈ Icc 0 2) ∨ (p 0 = 1 ∧ p 1 ∈ Icc (1 / 10) 2)}

/-- On `RepairedRectanglesWireframe`, all four separated-union configurations hold simultaneously:
the outer vertical-edge unions have radius `1`, `A₃ = [0, 2] × {0}` has center `{(1, 0)}` and
radius `1`, `B₃ = {1} × [1 / 5, 1]` yields `(0.5, 0) ∈ excessSet A₃ B₃` with
`2 / 5 < subsetSemiRadius (A₃ ∪ B₃) < 1`, and `B₄ = {1} × [1 / 5, 2]` yields `excessSet A₃ B₄ = ∅`
with `subsetSemiRadius (A₃ ∪ B₄) ≤ 9 / 10 < 1`. -/
theorem repaired_line716_wireframe :
    let A₁ : Set RepairedRectanglesWireframe := {p | p.1 0 = 0 ∧ p.1 1 ∈ Icc 0 2}
    let B₁ : Set RepairedRectanglesWireframe := {p | p.1 0 = 2 ∧ p.1 1 ∈ Icc 1 2}
    let B₂ : Set RepairedRectanglesWireframe := {p | p.1 0 = 2 ∧ p.1 1 ∈ Icc 0 2}
    let A₃ : Set RepairedRectanglesWireframe := {p | p.1 1 = 0 ∧ p.1 0 ∈ Icc 0 2}
    let B₃ : Set RepairedRectanglesWireframe := {p | p.1 0 = 1 ∧ p.1 1 ∈ Icc (1 / 5) 1}
    let B₄ : Set RepairedRectanglesWireframe := {p | p.1 0 = 1 ∧ p.1 1 ∈ Icc (1 / 5) 2}
    let p01 : RepairedRectanglesWireframe := ⟨!₂[0, 1], Or.inr (Or.inl ⟨by simp, by norm_num⟩)⟩
    let p21 : RepairedRectanglesWireframe := ⟨!₂[2, 1], Or.inr (Or.inl ⟨by simp, by norm_num⟩)⟩
    let p10 : RepairedRectanglesWireframe := ⟨!₂[1, 0], Or.inl ⟨by simp, by norm_num⟩⟩
    let p05_0 : RepairedRectanglesWireframe := ⟨!₂[1 / 2, 0], Or.inl ⟨by simp, by norm_num⟩⟩
    (subsetRadius A₁ = ENNReal.ofReal 1 ∧ subsetRadius B₁ = ENNReal.ofReal (1 / 2) ∧
      subsetCenter A₁ = {p01} ∧ centerTrim A₁ B₁ = ∅ ∧
      subsetCenter (A₁ ∪ B₁) = {p01} ∧ subsetRadius (A₁ ∪ B₁) = ENNReal.ofReal 1) ∧
    (subsetRadius B₂ = ENNReal.ofReal 1 ∧ subsetCenter B₂ = {p21} ∧
      centerTrim A₁ B₂ = ∅ ∧ centerTrim B₂ A₁ = ∅ ∧
      subsetCenter (A₁ ∪ B₂) = {p01, p21} ∧ subsetRadius (A₁ ∪ B₂) = ENNReal.ofReal 1) ∧
    (subsetRadius A₃ = ENNReal.ofReal 1 ∧ subsetRadius B₃ = ENNReal.ofReal (2 / 5) ∧
      subsetCenter A₃ = {p10} ∧ centerTrim A₃ B₃ = {p10} ∧
      p05_0 ∈ excessSet A₃ B₃ ∧ (excessSet A₃ B₃).Nonempty ∧
      ENNReal.ofReal (2 / 5) < subsetSemiRadius (A₃ ∪ B₃) ∧
      subsetSemiRadius (A₃ ∪ B₃) < ENNReal.ofReal 1) ∧
    (subsetRadius B₄ = ENNReal.ofReal (9 / 10) ∧ centerTrim A₃ B₄ = {p10} ∧
      excessSet A₃ B₄ = ∅ ∧ subsetSemiRadius (A₃ ∪ B₄) ≤ ENNReal.ofReal (9 / 10) ∧
      subsetSemiRadius (A₃ ∪ B₄) < ENNReal.ofReal 1) := by
  intro A₁ B₁ B₂ A₃ B₃ B₄ p01 p21 p10 p05_0
  let PR : EuclideanSpace ℝ (Fin 2) → Prop := fun p ↦
    (p 1 ∈ ({0, 2} : Set ℝ) ∧ p 0 ∈ Icc 0 2) ∨
      (p 0 ∈ ({0, 2} : Set ℝ) ∧ p 1 ∈ Icc 0 2) ∨ (p 0 = 1 ∧ p 1 ∈ Icc (1 / 10) 2)
  have hPR_cmp : IsCompact {p : EuclideanSpace ℝ (Fin 2) | PR p} := by
    refine Metric.isCompact_of_isClosed_isBounded ?_
      ((isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 3)).subset fun p hp ↦ ?_)
    · have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
      have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
      have hpair : IsClosed ({0, 2} : Set ℝ) := isClosed_singleton.union isClosed_singleton
      exact ((hpair.preimage hc1).inter (isClosed_Icc.preimage hc0)).union
        (((hpair.preimage hc0).inter (isClosed_Icc.preimage hc1)).union
          ((isClosed_eq hc0 continuous_const).inter (isClosed_Icc.preimage hc1)))
    · rw [mem_closedBall_zero_iff]
      have hsq : ‖p‖ ^ 2 ≤ 3 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [PR, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, mem_Icc] at hp
        rcases hp with ⟨h1 | h1, h0⟩ | ⟨h0 | h0, h1⟩ | ⟨h0, h1⟩ <;> nlinarith
      nlinarith [norm_nonneg p]
  have : CompactSpace RepairedRectanglesWireframe := isCompact_iff_compactSpace.mp hPR_cmp
  have hPR_mid : ∀ p : EuclideanSpace ℝ (Fin 2), PR p → p 1 ≠ 0 → p 1 ≠ 2 →
      p 0 = 0 ∨ p 0 = 1 ∨ p 0 = 2 := fun p hp hy0 hy2 ↦ by
    rcases hp with ⟨h, _⟩ | ⟨h0, _⟩ | ⟨h1, _⟩
    · simp only [mem_insert_iff, mem_singleton_iff] at h; rcases h with h | h <;> contradiction
    · simp only [mem_insert_iff, mem_singleton_iff] at h0; exact h0.imp id Or.inr
    · exact Or.inr (Or.inl h1)
  obtain ⟨h_part1, h_part2⟩ := outer_edges_parts_i_ii (P := PR)
    (fun _ h ↦ Or.inl ⟨by simp, by simpa using h⟩) (fun _ h ↦ Or.inl ⟨by simp, by simpa using h⟩)
    (fun _ hy ↦ Or.inr (Or.inl ⟨by simp, by rwa [vec2_one]⟩))
    (fun _ hy ↦ Or.inr (Or.inl ⟨by simp, by rwa [vec2_one]⟩)) hPR_mid
  let p00 : RepairedRectanglesWireframe := ⟨!₂[0, 0], Or.inl ⟨by simp, by norm_num⟩⟩
  let p20 : RepairedRectanglesWireframe := ⟨!₂[2, 0], Or.inl ⟨by simp, by norm_num⟩⟩
  have hclA₃ : IsClosed A₃ := subtype_isClosed_horiz PR 0 0 2
  have hesc_A₃ : ∀ {x₀ : ℝ} (hp : PR !₂[x₀, 0]), x₀ ∈ ({0, 2} : Set ℝ) → x₀ ∈ Icc 0 2 →
      (⟨!₂[x₀, 0], hp⟩ : RepairedRectanglesWireframe) ∈ frontier A₃ := fun {x₀} hp hx₀ _ ↦
    ⟨subset_closure ⟨vec2_one x₀ 0, by rwa [vec2_zero]⟩,
      notMem_interior_step hp zero_lt_one (by norm_num : 0 ^ 2 + 1 ^ 2 = (1 : ℝ)) fun t ht ht_le ↦
        ⟨Or.inr (Or.inl ⟨by simpa using hx₀, by rw [vec2_one]; exact ⟨by linarith, by linarith⟩⟩),
          fun h ↦ by have h1 := h.1; rw [vec2_one] at h1; linarith⟩⟩
  have hA₃_fr : frontier A₃ = {p00, p20} := by
    refine subset_antisymm ?_ ?_
    · intro p ⟨hp_cl, hp_nint⟩
      have hpS := hclA₃.closure_subset_iff.mpr subset_rfl hp_cl
      by_cases hp0 : p.1 0 = 0
      · exact Or.inl (Subtype.ext (by ext i; fin_cases i <;> simp [p00, hpS.1, hp0]))
      · by_cases hp2 : p.1 0 = 2
        · exact Or.inr (Subtype.ext (by ext i; fin_cases i <;> simp [p20, hpS.1, hp2]))
        · let δ := min (1 / 20) (min (p.1 0) (2 - p.1 0))
          have hδ : 0 < δ := lt_min (by norm_num)
            (lt_min (lt_of_le_of_ne hpS.2.1 (Ne.symm hp0))
              (by linarith [lt_of_le_of_ne hpS.2.2 hp2]))
          refine False.elim (hp_nint (mem_interior.mpr ⟨Metric.ball p δ, fun q hq ↦ ?_,
            Metric.isOpen_ball, Metric.mem_ball_self hδ⟩))
          have hd : dist q.1 p.1 < δ := Metric.mem_ball.mp hq
          have h1 : |q.1 1| < 1 / 20 := by
            have h := (coord1_le_dist q.1 p.1).trans_lt (hd.trans_le (min_le_left _ _))
            rwa [hpS.1, sub_zero] at h
          have h0 := (coord0_le_dist q.1 p.1).trans_lt hd
          dsimp only [δ] at h0; simp only [lt_min_iff, abs_lt] at h0; rw [abs_lt] at h1
          rcases q.2 with ⟨hq1, hq0⟩ | ⟨hq0, _⟩ | ⟨_, hq1⟩
          · simp only [mem_insert_iff, mem_singleton_iff] at hq1
            exact hq1.elim (fun h ↦ ⟨h, hq0⟩) (fun h ↦ by linarith)
          · simp only [mem_insert_iff, mem_singleton_iff] at hq0
            rcases hq0 with hq0 | hq0 <;> linarith
          · linarith [hq1.1]
    · rintro p (rfl | rfl)
      exacts [hesc_A₃ _ (by simp) (by norm_num), hesc_A₃ _ (by simp) (by norm_num)]
  have hd_A₃ : ∀ p ∈ A₃, dist p p00 = p.1 0 ∧ dist p p20 = 2 - p.1 0 := fun p hp ↦
    ⟨by rw [Subtype.dist_eq, show p00.1 = !₂[0, 0] from rfl, euclidean_dist_eq, hp.1,
          vec2_zero, vec2_one]; simp [Real.sqrt_sq hp.2.1],
     by rw [Subtype.dist_eq, show p20.1 = !₂[2, 0] from rfl, euclidean_dist_eq, hp.1,
          vec2_zero, vec2_one]; simp [Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.mpr hp.2.2)]⟩
  have hp10_A₃ : p10 ∈ A₃ := ⟨vec2_one 1 0, by rw [vec2_zero]; norm_num⟩
  obtain ⟨hA₃_cent, hA₃_rad⟩ := two_point_frontier_center_radius zero_lt_one hA₃_fr hp10_A₃
    (by rw [(hd_A₃ p10 hp10_A₃).1]; exact vec2_zero 1 0)
    (by rw [(hd_A₃ p10 hp10_A₃).2, show p10.1 0 = 1 from vec2_zero 1 0]; norm_num)
    (fun p hp ↦ by
      rw [(hd_A₃ p hp).1, (hd_A₃ p hp).2]; by_contra! h; simp only [lt_min_iff] at h; linarith)
    (fun p hp hne ↦ by
      rw [(hd_A₃ p hp).1, (hd_A₃ p hp).2]
      have hx1 : p.1 0 ≠ 1 := fun h ↦ hne (Subtype.ext (by
        ext i; fin_cases i <;> simp [p10, hp.1, h]))
      by_contra! h; simp only [le_min_iff] at h; exact hx1 (by linarith))
  let p1_02 : RepairedRectanglesWireframe := ⟨!₂[1, 1 / 5], Or.inr (Or.inr ⟨by simp, by norm_num⟩)⟩
  have hB_low : ∀ {b : ℝ} (hp : PR !₂[1, 1 / 5]),
      (⟨!₂[1, 1 / 5], hp⟩ : RepairedRectanglesWireframe) ∉
        interior {p : RepairedRectanglesWireframe | p.1 0 = 1 ∧ p.1 1 ∈ Icc (1 / 5) b} := fun hp ↦
    notMem_interior_step hp (by norm_num : (0 : ℝ) < 1 / 20)
      (by norm_num : 0 ^ 2 + (-1) ^ 2 = (1 : ℝ)) fun t ht ht_le ↦
        ⟨Or.inr (Or.inr ⟨by simp, by rw [vec2_one]; exact ⟨by linarith, by linarith⟩⟩),
          fun h ↦ by have h1 := h.2.1; rw [vec2_one] at h1; linarith⟩
  have hB_mem : ∀ {b : ℝ}, b ≤ 2 → ∀ y ∈ Icc (1 / 5) b, PR !₂[1, y] := fun hb y hy ↦
    Or.inr (Or.inr ⟨vec2_zero 1 y, by rw [vec2_one]; exact ⟨by linarith [hy.1], hy.2.trans hb⟩⟩)
  have hB₃_cr := subtype_vert_center_radius (by norm_num : (1 / 5 : ℝ) < 1) (hB_mem (by norm_num))
    (vert_seg_int hPR_mid (Or.inr (Or.inl rfl)) (by norm_num) (by norm_num)) (hB_low _)
    (notMem_interior_step _ (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : 0 ^ 2 + 1 ^ 2 = (1 : ℝ)) fun t ht ht_le ↦
        ⟨Or.inr (Or.inr ⟨by simp, by rw [vec2_one]; exact ⟨by linarith, by linarith⟩⟩),
          fun h ↦ by have h1 := h.2.2; rw [vec2_one] at h1; linarith⟩)
  have hB₃_rad : subsetRadius B₃ = ENNReal.ofReal (2 / 5) := by convert hB₃_cr.2.2 using 2; norm_num
  have hB₄_cr := subtype_vert_center_radius (by norm_num : (1 / 5 : ℝ) < 2) (hB_mem le_rfl)
    (vert_seg_int hPR_mid (Or.inr (Or.inl rfl)) (by norm_num) le_rfl) (hB_low _)
    (notMem_interior_step _ (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : 1 ^ 2 + 0 ^ 2 = (1 : ℝ)) fun t ht ht_le ↦
        ⟨Or.inl ⟨by simp, by rw [vec2_zero]; exact ⟨by linarith, by linarith⟩⟩,
          fun h ↦ by have h0 := h.1; rw [vec2_zero] at h0; linarith⟩)
  have hB₄_rad : subsetRadius B₄ = ENNReal.ofReal (9 / 10) := by
    convert hB₄_cr.2.2 using 2; norm_num
  have hclB₃ : IsClosed B₃ := subtype_isClosed_vert PR 1 (1 / 5) 1
  have hclB₄ : IsClosed B₄ := subtype_isClosed_vert PR 1 (1 / 5) 2
  have hsep_B : ∀ {B : Set RepairedRectanglesWireframe}, IsClosed B → (∀ p ∈ B, 1 / 5 ≤ p.1 1) →
      Disjoint (closure A₃) B ∧ Disjoint A₃ (closure B) := fun hclB hyB ↦ by
    rw [hclA₃.closure_eq, hclB.closure_eq]
    exact ⟨disjoint_left.mpr fun p hpA hpB ↦ by linarith [hpA.1, hyB p hpB],
      disjoint_left.mpr fun p hpA hpB ↦ by linarith [hpA.1, hyB p hpB]⟩
  have hsep₃ := hsep_B hclB₃ fun _ h ↦ h.2.1
  have hsep₄ := hsep_B hclB₄ fun _ h ↦ h.2.1
  have hd_p10_02 : dist p10 p1_02 = 1 / 5 := by
    rw [Subtype.dist_eq, show p10.1 = !₂[1, 0] from rfl, show p1_02.1 = !₂[1, 1 / 5] from rfl,
      euclidean_dist_eq, vec2_zero, vec2_zero, vec2_one, vec2_one,
      show (1 - 1 : ℝ) ^ 2 + (0 - 1 / 5) ^ 2 = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have htrim_p10 : ∀ {B : Set RepairedRectanglesWireframe}, p1_02 ∈ frontier B →
      centerTrim A₃ B = {p10} := fun hmem ↦ by
    refine subset_antisymm (hA₃_cent ▸ centerTrim_subset A₃ _) ?_
    rw [singleton_subset_iff, mem_centerTrim_iff, hA₃_cent, hA₃_rad]
    refine ⟨rfl, (infEDist_le_edist_of_mem hmem).trans_lt ?_⟩
    rw [edist_dist, hd_p10_02]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  have htrim₃ : centerTrim A₃ B₃ = {p10} := htrim_p10 (by rw [hB₃_cr.1]; exact Or.inl rfl)
  have htrim₄ : centerTrim A₃ B₄ = {p10} := htrim_p10 (by rw [hB₄_cr.1]; exact Or.inl rfl)
  have hsrad_lt1 : ∀ {B : Set RepairedRectanglesWireframe}, IsClosed B →
      (Disjoint (closure A₃) B ∧ Disjoint A₃ (closure B)) → centerTrim A₃ B = {p10} →
      subsetRadius B < subsetRadius A₃ → subsetSemiRadius (A₃ ∪ B) < ENNReal.ofReal 1 :=
    fun hclB hsep htr hlt ↦ hA₃_rad ▸ subsetSemiRadius_union_lt_of_subsetRadius_gt hsep hlt
      (by rw [hA₃_cent, htr, Set.sdiff_self]) (Or.inl (hclA₃.isCompact.union hclB.isCompact))
  have hsrad₃_lt1 := hsrad_lt1 hclB₃ hsep₃ htrim₃
    (by rw [hB₃_rad, hA₃_rad]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num))
  have hsrad₄_lt1 := hsrad_lt1 hclB₄ hsep₄ htrim₄
    (by rw [hB₄_rad, hA₃_rad]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num))
  have hp05_exc : p05_0 ∈ excessSet A₃ B₃ := mem_excessSet_iff.mpr
    ⟨⟨vec2_one _ 0, by rw [vec2_zero]; norm_num⟩, by
      rw [hB₃_rad, Topology.frontier_union_eq_of_disjoint_closure hsep₃.1 hsep₃.2]
      refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
        (by norm_num : (2 / 5 : ℝ) < 1 / 2)) (le_infEDist.mpr fun q hq ↦ ?_)
      rw [edist_dist, Subtype.dist_eq]; refine ENNReal.ofReal_le_ofReal ?_
      have h0 := coord0_le_dist p05_0.1 q.1
      rw [show p05_0.1 0 = 1 / 2 from vec2_zero _ 0] at h0
      rcases hq with hqA | hqB
      · rw [hA₃_fr] at hqA; rcases hqA with rfl | rfl
        · rw [show p00.1 0 = 0 from vec2_zero 0 0] at h0; norm_num at h0; linarith
        · rw [show p20.1 0 = 2 from vec2_zero 2 0] at h0; norm_num at h0; linarith
      · rw [(hclB₃.closure_subset_iff.mpr subset_rfl hqB.1).1] at h0; norm_num at h0; linarith⟩
  have hexc₄_emp : excessSet A₃ B₄ = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
    obtain ⟨hpA, hp_gt⟩ := mem_excessSet_iff.mp hp
    rw [hB₄_rad, Topology.frontier_union_eq_of_disjoint_closure hsep₄.1 hsep₄.2] at hp_gt
    refine hp_gt.not_ge ?_
    rcases le_total (p.1 0) (9 / 10) with hx_left | hx_mid
    · refine (infEDist_le_edist_of_mem (Or.inl (by rw [hA₃_fr]; exact Or.inl rfl))).trans ?_
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal ((hd_A₃ p hpA).1 ▸ hx_left)
    · rcases le_total (11 / 10) (p.1 0) with hx_right | hx_mid2
      · refine (infEDist_le_edist_of_mem (Or.inl (by rw [hA₃_fr]; exact Or.inr rfl))).trans ?_
        rw [edist_dist]; exact ENNReal.ofReal_le_ofReal ((hd_A₃ p hpA).2 ▸ by linarith)
      · refine (infEDist_le_edist_of_mem (Or.inr (by rw [hB₄_cr.1]; exact Or.inl rfl))).trans ?_
        rw [edist_dist, Subtype.dist_eq]; refine ENNReal.ofReal_le_ofReal ?_
        rw [show p1_02.1 = !₂[1, 1 / 5] from rfl, euclidean_dist_eq, hpA.1, vec2_zero, vec2_one,
          show (9 / 10 : ℝ) = Real.sqrt ((9 / 10) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith)
  exact ⟨h_part1, h_part2, ⟨hA₃_rad, hB₃_rad, hA₃_cent, htrim₃, hp05_exc, ⟨p05_0, hp05_exc⟩,
      hB₃_rad ▸ subsetRadius_lt_subsetSemiRadius_union_of_excessSet_nonempty ⟨p05_0, hp05_exc⟩,
      hsrad₃_lt1⟩,
    ⟨hB₄_rad, htrim₄, hexc₄_emp,
      hB₄_rad ▸ subsetSemiRadius_union_le_of_excessSet_eq_empty hsep₄ hexc₄_emp, hsrad₄_lt1⟩⟩

end Papers.arxiv_2406_15772
