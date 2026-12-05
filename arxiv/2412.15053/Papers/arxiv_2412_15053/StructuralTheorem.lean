module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Joseph S. B.
   Mitchell, Saeed Odak, Valentin Polishchuk, Thomas Shermer, "Contiguous Boundary Guarding",
   arXiv:2412.15053, https://arxiv.org/abs/2412.15053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15053.GuardSliding

import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Theorem (Lemma 6), Starting Set `S`, and Cardinality Bounds

This module completes the proof of **Lemma 6** (`structural_thr`, `main.tex:423-426`)
unconditionally (without any general-position assumption) and derives the exact starting-point
theorem and polynomial cardinality bounds `|Q| = O(n⁴)` and `|S| = O(n⁵)`:

* `segment_subset_of_closed_segment_cut`: geodesic convexity of every chord pocket `K`.
* `deform_guarding_to_point_overlaps`: deforms an `(angle, span)`-maximal optimal guarding `Γ*`
  into a cyclically ordered optimal guarding `Γ` with exact point overlaps `g_{i+1}.startParam =
  g_i.endParam` for all `0 ≤ i < m - 1`, preserving `GuardInvariants` and canonical line data.
* `structural_thr`: **Lemma 6 (`main.tex:423-426`)** — every non-star-shaped simple CCW polygon
  has an optimal contiguous guarding placing at least one guard in `candidateSetQ poly`.
* `exists_startingSetS_optimal_greedy`: combining Lemma 6, Lemma 4, Observation 2, and Theorem 2
  yields a starting parameter `t₀` with `poly.boundaryParam t₀ ∈ startingSetS poly` for which the
  greedy algorithm achieves `optGuardNumber poly`.
* `candidateSetQ_finite_card_bound` and `startingSetS_finite_card_bound`: finiteness and explicit
  `O(n⁴)` / `O(n⁵)` cardinality bounds for `candidateSetQ poly` and `startingSetS poly`.
-/

public section

namespace Papers.arxiv_2412_15053

open Set Filter Topology

/-! ### Geodesic Convexity of Chord Pockets -/

/-- If `C₁, C₂` are closed sets with `C₁ ∪ C₂ = polyRegion poly` and `C₁ ∩ C₂ = segment ℝ c₁ c₂`,
then any straight segment inside `polyRegion poly` with both endpoints in `C₁` lies wholly in
`C₁`. -/
theorem segment_subset_of_closed_segment_cut {n : ℕ} {poly : Polygon ℂ n}
    {C₁ C₂ : Set ℂ} {c₁ c₂ : ℂ}
    (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) (hun : C₁ ∪ C₂ = polyRegion poly)
    (hint : C₁ ∩ C₂ = segment ℝ c₁ c₂)
    {p q : ℂ} (hsees : Sees poly p q) (hp : p ∈ C₁) (hq : q ∈ C₁) :
    segment ℝ p q ⊆ C₁ := by
  intro z hz
  by_contra hz1
  have hz2 : z ∈ C₂ := (hun ▸ (sees_iff.mp hsees hz)).resolve_left hz1
  have hsees_pz : Sees poly p z :=
    sees_iff.mpr (((convex_segment p q).segment_subset (left_mem_segment ℝ _ _) hz).trans
      (sees_iff.mp hsees))
  have hsees_zq : Sees poly z q :=
    sees_iff.mpr (((convex_segment p q).segment_subset hz (right_mem_segment ℝ _ _)).trans
      (sees_iff.mp hsees))
  obtain ⟨w₁, hw₁_seg, hw₁_cut⟩ := exists_mem_cut_of_sees hC₁ hC₂ hun hint hsees_pz hp hz2
  obtain ⟨w₂, hw₂_seg, hw₂_cut⟩ := exists_mem_cut_of_sees hC₂ hC₁
    ((union_comm C₂ C₁).trans hun) ((inter_comm C₂ C₁).trans hint) hsees_zq hz2 hq
  -- Express `w₁`, `z`, `w₂` along `segment ℝ p q` to show `z ∈ segment ℝ w₁ w₂`.
  rw [segment_eq_image'] at hz hw₁_seg hw₂_seg
  obtain ⟨sz, hsz, rfl⟩ := hz
  obtain ⟨s₁, hs₁, rfl⟩ := hw₁_seg
  obtain ⟨s₂, hs₂, rfl⟩ := hw₂_seg
  have hw₁_ne : p + s₁ • (p + sz • (q - p) - p) ≠ p + sz • (q - p) := fun h => by
    dsimp only at hw₁_cut; rw [h] at hw₁_cut; exact hz1 (hint.symm ▸ hw₁_cut).1
  have hw₂_ne : p + sz • (q - p) + s₂ • (q - (p + sz • (q - p))) ≠ p + sz • (q - p) := fun h => by
    dsimp only at hw₂_cut; rw [h] at hw₂_cut; exact hz1 (hint.symm ▸ hw₂_cut).1
  have ht₁_lt : s₁ * sz < sz := by
    have hle : s₁ * sz ≤ sz := mul_le_of_le_one_left hsz.1 hs₁.2
    refine lt_of_le_of_ne hle fun heq => hw₁_ne ?_
    have : p + s₁ • (p + sz • (q - p) - p) = p + (s₁ * sz) • (q - p) := by module
    rw [this, heq]
  have ht₂_gt : sz < sz + s₂ * (1 - sz) := by
    have hge : 0 ≤ s₂ * (1 - sz) := mul_nonneg hs₂.1 (by linarith [hsz.2])
    refine lt_of_le_of_ne (by linarith) fun heq => hw₂_ne ?_
    have : p + sz • (q - p) + s₂ • (q - (p + sz • (q - p))) =
        p + (sz + s₂ * (1 - sz)) • (q - p) := by module
    rw [this, ← heq]
  set t₁ := s₁ * sz
  set t₂ := sz + s₂ * (1 - sz)
  have hdt : 0 < t₂ - t₁ := by linarith
  set lam := (sz - t₁) / (t₂ - t₁)
  have hz_mid : p + sz • (q - p) ∈
      segment ℝ (p + s₁ • (p + sz • (q - p) - p))
        (p + sz • (q - p) + s₂ • (q - (p + sz • (q - p)))) := by
    refine ⟨1 - lam, lam, by dsimp only [lam]; rw [sub_nonneg, div_le_one hdt]; linarith,
      div_nonneg (by linarith) hdt.le, by ring, ?_⟩
    have hw1' : p + s₁ • (p + sz • (q - p) - p) = p + t₁ • (q - p) := by dsimp only [t₁]; module
    have hw2' : p + sz • (q - p) + s₂ • (q - (p + sz • (q - p))) = p + t₂ • (q - p) := by
      dsimp only [t₂]; module
    rw [hw1', hw2']
    have hsc : (1 - lam) * t₁ + lam * t₂ = sz := by dsimp only [lam]; field_simp [hdt.ne']; ring
    have h1 : (1 - lam) • (p + t₁ • (q - p)) + lam • (p + t₂ • (q - p)) =
        p + ((1 - lam) * t₁ + lam * t₂) • (q - p) := by module
    rw [h1, hsc]
  have hz_cut : p + sz • (q - p) ∈ segment ℝ c₁ c₂ :=
    ((convex_segment c₁ c₂).segment_subset hw₁_cut hw₂_cut) hz_mid
  exact hz1 (hint.symm ▸ hz_cut).1

/-! ### Iterated Sliding Deformation `Γ* → Γ` -/

/-- Shifting a guard's `(startParam, endParam)` by an integer multiple `c * n` yields an
equivalent contiguous guard with the same position, arc, endpoints, and maximality. -/
private def shiftGuard {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) (c : ℤ) : ContiguousGuard poly where
  pos := g.pos
  pos_mem := g.pos_mem
  startParam := g.startParam + (c : ℝ) * (n : ℝ)
  endParam := g.endParam + (c : ℝ) * (n : ℝ)
  param_le := by linarith [g.param_le]
  span_le := by linarith [g.span_le]
  covers := fun t ht => by
    have ht' : t - (c : ℝ) * (n : ℝ) ∈ Icc g.startParam g.endParam :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hbp := boundaryParam_add_int_period poly (t - (c : ℝ) * (n : ℝ)) c
    rw [sub_add_cancel] at hbp
    rw [hbp]; exact g.covers _ ht'

private theorem shiftGuard_arc {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) (c : ℤ) : (shiftGuard g c).arc = g.arc := by
  ext x; simp only [ContiguousGuard.arc_eq, mem_boundaryArc_iff, shiftGuard]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t - (c : ℝ) * (n : ℝ), ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    have hbp := boundaryParam_add_int_period poly (t - (c : ℝ) * (n : ℝ)) c
    rw [sub_add_cancel] at hbp; exact hbp.symm
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t + (c : ℝ) * (n : ℝ), ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      boundaryParam_add_int_period poly t c⟩

private theorem shiftGuard_firstEndpoint {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) (c : ℤ) : (shiftGuard g c).firstEndpoint = g.firstEndpoint := by
  rw [ContiguousGuard.firstEndpoint_eq, ContiguousGuard.firstEndpoint_eq]
  exact boundaryParam_add_int_period poly g.startParam c

private theorem shiftGuard_lastEndpoint {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) (c : ℤ) : (shiftGuard g c).lastEndpoint = g.lastEndpoint := by
  rw [ContiguousGuard.lastEndpoint_eq, ContiguousGuard.lastEndpoint_eq]
  exact boundaryParam_add_int_period poly g.endParam c

private theorem shiftGuard_coveringAngle {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) (c : ℤ) : (shiftGuard g c).coveringAngle = g.coveringAngle := by
  rw [ContiguousGuard.coveringAngle_eq, ContiguousGuard.coveringAngle_eq,
    shiftGuard_firstEndpoint, shiftGuard_lastEndpoint]; rfl

private theorem shiftGuard_isMaximal {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    {g : ContiguousGuard poly} (hmax : g.IsMaximal) (c : ℤ) : (shiftGuard g c).IsMaximal := by
  rw [ContiguousGuard.isMaximal_iff] at hmax ⊢
  refine ⟨fun a' ha' hsp hcov => hmax.1 (a' -
    (c : ℝ) * (n : ℝ)) (by simp [shiftGuard] at ha'; linarith)
      (by simp [shiftGuard] at hsp; linarith) (fun t ht => ?_),
    fun b' hb' hsp hcov => hmax.2 (b' - (c : ℝ) * (n : ℝ)) (by simp [shiftGuard] at hb'; linarith)
      (by simp [shiftGuard] at hsp; linarith) (fun t ht => ?_)⟩
  · have h := hcov (t +
    (c : ℝ) * (n : ℝ)) ⟨by linarith [ht.1], by simp [shiftGuard]; linarith [ht.2]⟩
    rwa [boundaryParam_add_int_period] at h
  · have h := hcov (t +
    (c : ℝ) * (n : ℝ)) ⟨by simp [shiftGuard]; linarith [ht.1], by linarith [ht.2]⟩
    rwa [boundaryParam_add_int_period] at h

/-- **Iterated deformation `Γ* → Γ`**: given an `(angle, span)`-maximal optimal guarding `Γ*` with
`m ≥ 2` guards under `hnoQ`, produces a cyclically ordered optimal guarding `Γ` whose consecutive
guards touch at exact points `(Γ.guards (i + 1)).startParam = (Γ.guards i).endParam` for all
`i + 1 < m`, while preserving `GuardInvariants` and canonical sliding directions for every guard. -/
theorem deform_guarding_to_point_overlaps {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly)
    {m : ℕ} (hm : 2 ≤ m) {Γstar : ContiguousGuarding poly m}
    (hmax : IsMaxAngleSpanGuarding Γstar)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly) :
    ∃ Γ : ContiguousGuarding poly m,
      Γ.IsOptimal ∧
      (∀ i : Fin m, (Γ.guards i).IsMaximal ∧ GuardInvariants poly (Γ.guards i) ∧
        ∃ w : ℂ, w ≠ 0 ∧ OnEdgeOrExtLine poly (Γ.guards i).pos w ∧
          cross ((Γ.guards i).firstEndpoint - (Γ.guards i).pos) w < 0 ∧
          cross ((Γ.guards i).lastEndpoint - (Γ.guards i).pos) w < 0) ∧
      (∀ (i : Fin m) (hi : i.val + 1 < m),
        (Γ.guards ⟨i.val + 1, hi⟩).startParam = (Γ.guards i).endParam) ∧
      (Γ.guards ⟨0, by omega⟩).startParam + (n : ℝ) ≤ (Γ.guards ⟨m - 1, by omega⟩).endParam := by
  -- Step 1: Cyclically order `Γstar` and shift each guard interval into `[a i, b i]`.
  have hmin := isMinimal_of_isOptimal hmax.isOptimal
  obtain ⟨σ, u, a, b, hu_strict, hu_Ico, hu_uniq, hab_shift, hab_u, ha_next, hb_next, hprev_a⟩ :=
    exists_cyclic_ordering_of_isMinimal hs hm Γstar hmin
  choose c hc_a hc_b using hab_shift
  let Γ₀ : ContiguousGuarding poly m :=
    { guards := fun i => shiftGuard (Γstar.guards (σ i)) (c i)
      covers_boundary := fun x hx => by
        obtain ⟨j, hj⟩ := Γstar.covers_boundary x hx
        refine ⟨σ.symm j, ?_⟩
        rw [shiftGuard_arc, Equiv.apply_symm_apply]; exact hj }
  have hΓ₀_opt : Γ₀.IsOptimal := by
    rw [ContiguousGuarding.isOptimal_iff]; exact ContiguousGuarding.isOptimal_iff.mp hmax.isOptimal
  have hΓ₀_a : ∀ i : Fin m, (Γ₀.guards i).startParam = a i := fun i => (hc_a i).symm
  have hΓ₀_b : ∀ i : Fin m, (Γ₀.guards i).endParam = b i := fun i => (hc_b i).symm
  -- Verify per-guard properties on `Γ₀`.
  have hΓ₀_prop : ∀ i : Fin m, (Γ₀.guards i).IsMaximal ∧ GuardInvariants poly (Γ₀.guards i) ∧
      ∃ w : ℂ, w ≠ 0 ∧ OnEdgeOrExtLine poly (Γ₀.guards i).pos w ∧
        cross ((Γ₀.guards i).firstEndpoint - (Γ₀.guards i).pos) w < 0 ∧
        cross ((Γ₀.guards i).lastEndpoint - (Γ₀.guards i).pos) w < 0 := by
    intro i
    have hinv_s := guardInvariants_of_maxAngleSpan hs hccw hnotStar hmax hnoQ (σ i)
    obtain ⟨e, hline_e, hedge_e⟩ := guard_canonical_edge hs hccw hnotStar hmax hnoQ (σ i)
    obtain ⟨hmul_pos, _, _⟩ := edge_out_lemma hs hccw hnotStar hmax hnoQ (σ i) hline_e
      (hedge_e.imp_right fun ⟨hint, r, dir, href, hgr, heq, _⟩ => ⟨hint, r, dir, href, hgr, heq⟩)
    set de := poly (nextVertex e) - poly e
    have hde_ne : de ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
    have hw_ex : ∃ w : ℂ, w ≠ 0 ∧ OnEdgeOrExtLine poly (Γstar.guards (σ i)).pos w ∧
        cross ((Γstar.guards (σ i)).firstEndpoint - (Γstar.guards (σ i)).pos) w < 0 ∧
        cross ((Γstar.guards (σ i)).lastEndpoint - (Γstar.guards (σ i)).pos) w < 0 := by
      rcases mul_pos_iff.mp hmul_pos with ⟨hu_p, hv_p⟩ | ⟨hu_n, hv_n⟩
      · exact ⟨de, hde_ne, hline_e, by rw [cross_antisymm]; linarith,
        by rw [cross_antisymm]; linarith⟩
      · refine ⟨-de, neg_ne_zero.mpr hde_ne,
          hline_e.elim (fun ⟨k, hgk, hcr⟩ => Or.inl ⟨k, hgk, by rw [cross_neg_left, hcr, neg_zero]⟩)
            (fun ⟨S, hS, hgS, hlS⟩ =>
              Or.inr ⟨S, hS, hgS, fun z hz => by rw [cross_neg_left, hlS z hz, neg_zero]⟩),
          by rw [cross_neg_right, cross_antisymm]; linarith,
          by rw [cross_neg_right, cross_antisymm]; linarith⟩
    have hinv_0 : GuardInvariants poly (Γ₀.guards i) :=
      { not_mem_Q := hinv_s.not_mem_Q
        not_vertex := hinv_s.not_vertex
        param_lt := by dsimp only [Γ₀, shiftGuard]; linarith [hinv_s.param_lt]
        span_lt := by dsimp only [Γ₀, shiftGuard]; linarith [hinv_s.span_lt]
        first_ne := by rw [show (Γ₀.guards i).firstEndpoint =
          (Γstar.guards (σ i)).firstEndpoint from
          shiftGuard_firstEndpoint _ _]; exact hinv_s.first_ne
        last_ne := by rw [show (Γ₀.guards i).lastEndpoint = (Γstar.guards (σ i)).lastEndpoint from
          shiftGuard_lastEndpoint _ _]; exact hinv_s.last_ne
        pi_lt_angle := by rw [show (Γ₀.guards i).coveringAngle =
          (Γstar.guards (σ i)).coveringAngle from
          shiftGuard_coveringAngle _ _]; exact hinv_s.pi_lt_angle
        angle_lt_two_pi := by
          rw [show (Γ₀.guards i).coveringAngle =
            (Γstar.guards (σ i)).coveringAngle from shiftGuard_coveringAngle _ _]
          exact hinv_s.angle_lt_two_pi
        pos_mem_arc_of_boundary := fun hbd => by
          rw [show (Γ₀.guards i).arc = (Γstar.guards (σ i)).arc from shiftGuard_arc _ _]
          exact hinv_s.pos_mem_arc_of_boundary hbd
        exists_unique_reflex_last := by
          rw [show (Γ₀.guards i).lastEndpoint = (Γstar.guards (σ i)).lastEndpoint from
            shiftGuard_lastEndpoint _ _]
          exact hinv_s.exists_unique_reflex_last
        reflex_last_outside := by
          rw [show (Γ₀.guards i).lastEndpoint = (Γstar.guards (σ i)).lastEndpoint from
            shiftGuard_lastEndpoint _ _]
          exact hinv_s.reflex_last_outside
        not_onEdgeOrExtLine_last := by
          rw [show (Γ₀.guards i).lastEndpoint = (Γstar.guards (σ i)).lastEndpoint from
            shiftGuard_lastEndpoint _ _]
          exact hinv_s.not_onEdgeOrExtLine_last }
    obtain ⟨w, hw_ne, hw_line, hw_u, hw_v⟩ := hw_ex
    refine ⟨shiftGuard_isMaximal (hmax.isMaximal (σ i)) (c i), hinv_0, w, hw_ne, hw_line, ?_, ?_⟩
    · rwa [show (Γ₀.guards i).firstEndpoint = (Γstar.guards (σ i)).firstEndpoint from
        shiftGuard_firstEndpoint _ _]
    · rwa [show (Γ₀.guards i).lastEndpoint = (Γstar.guards (σ i)).lastEndpoint from
        shiftGuard_lastEndpoint _ _]
  -- Initial chain inequalities for `Γ₀`.
  have hΓ₀_chain : ∀ (i : Fin m) (hi : i.val + 1 < m),
      (Γ₀.guards i).startParam < (Γ₀.guards ⟨i.val + 1, hi⟩).startParam ∧
      (Γ₀.guards ⟨i.val + 1, hi⟩).startParam ≤ (Γ₀.guards i).endParam ∧
      (Γ₀.guards i).endParam < (Γ₀.guards ⟨i.val + 1, hi⟩).endParam := by
    intro i hi
    rw [hΓ₀_a i, hΓ₀_a ⟨i.val + 1, hi⟩, hΓ₀_b i, hΓ₀_b ⟨i.val + 1, hi⟩]
    have h1 : a ⟨i.val + 1, hi⟩ ≤ b i := by simpa [hi] using ha_next i
    have h2 : b i < u ⟨i.val + 1, hi⟩ := by simpa [hi] using hb_next i
    have h3 : u i < a ⟨i.val + 1, hi⟩ := by
      have := hprev_a ⟨i.val + 1, hi⟩
      have hpos : 0 < i.val + 1 := Nat.succ_pos i.val
      simp only [hpos, ↓reduceIte, Nat.add_sub_cancel] at this
      exact this
    exact ⟨lt_of_le_of_lt (hab_u i).1 h3, h1, lt_of_lt_of_le h2 (hab_u ⟨i.val + 1, hi⟩).2.1⟩
  have hΓ₀_wrap : (Γ₀.guards ⟨0, by omega⟩).startParam + (n : ℝ) ≤
      (Γ₀.guards ⟨m - 1, by omega⟩).endParam := by
    rw [hΓ₀_a ⟨0, by omega⟩, hΓ₀_b ⟨m - 1, by omega⟩]
    have hnot : ¬ ((m - 1) + 1 < m) := by omega
    simpa [hnot] using ha_next ⟨m - 1, by omega⟩
  -- Step 2: Induct on `k` (`1 ≤ k ≤ m`) to slide guards `1, ..., k - 1` into point-touch position.
  have hind : ∀ (k : ℕ), 1 ≤ k → (hkm : k ≤ m) →
      ∃ Γ : ContiguousGuarding poly m,
        Γ.IsOptimal ∧
        (∀ i : Fin m, (Γ.guards i).IsMaximal ∧ GuardInvariants poly (Γ.guards i) ∧
          ∃ w : ℂ, w ≠ 0 ∧ OnEdgeOrExtLine poly (Γ.guards i).pos w ∧
            cross ((Γ.guards i).firstEndpoint - (Γ.guards i).pos) w < 0 ∧
            cross ((Γ.guards i).lastEndpoint - (Γ.guards i).pos) w < 0) ∧
        (∀ (i : Fin m) (hi : i.val + 1 < k),
          (Γ.guards ⟨i.val + 1, by omega⟩).startParam = (Γ.guards i).endParam) ∧
        (∀ (i : Fin m) (hi : i.val + 1 < m),
          (Γ.guards i).startParam < (Γ.guards ⟨i.val + 1, hi⟩).startParam ∧
          (Γ.guards ⟨i.val + 1, hi⟩).startParam ≤ (Γ.guards i).endParam ∧
          (Γ.guards i).endParam < (Γ.guards ⟨i.val + 1, hi⟩).endParam) ∧
        (Γ.guards ⟨0, by omega⟩).startParam + (n : ℝ) ≤ (Γ.guards ⟨m - 1, by omega⟩).endParam := by
    intro k hk1
    induction k with
    | zero => omega
    | succ k ih =>
      intro hkm
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨Γ₀, hΓ₀_opt, hΓ₀_prop, fun i hi => by omega, hΓ₀_chain, hΓ₀_wrap⟩
      · obtain ⟨Γ, hΓ_opt, hΓ_prop, hΓ_touch, hΓ_chain, hΓ_wrap⟩ := ih (by omega) (by omega)
        set idx_prev : Fin m := ⟨k - 1, by omega⟩
        set idx_cur : Fin m := ⟨k, by omega⟩
        have hprev_succ : idx_prev.val + 1 < m := by dsimp only [idx_prev]; omega
        have hch := hΓ_chain idx_prev hprev_succ
        have hidx_eq : (⟨idx_prev.val + 1, hprev_succ⟩ : Fin m) = idx_cur :=
          Fin.ext (by dsimp only [idx_prev, idx_cur]; omega)
        rw [hidx_eq] at hch
        set b_cut := (Γ.guards idx_prev).endParam
        rcases eq_or_lt_of_le hch.2.1 with htouch_eq | hstrict_ov
        · -- Already touches at a point!
          refine ⟨Γ, hΓ_opt, hΓ_prop, fun i hi => ?_, hΓ_chain, hΓ_wrap⟩
          by_cases hik : i.val + 1 < k
          · exact hΓ_touch i hik
          · have hi_eq : i = idx_prev := Fin.ext (by dsimp only [idx_prev]; omega)
            have hi1_eq : (⟨i.val + 1, by omega⟩ : Fin m) = idx_cur :=
              Fin.ext (by dsimp only [idx_cur]; omega)
            rw [hi1_eq, hi_eq]; exact htouch_eq
        · -- Strictly overlapping: slide `Γ.guards idx_cur` until its `startParam` hits `b_cut`.
          obtain ⟨hcur_max, hcur_inv, w_cur, hw_ne, hw_line, hw_u, hw_v⟩ := hΓ_prop idx_cur
          have hcov_pref : ∀ x ∈ boundaryArc poly (Γ.guards idx_cur).startParam b_cut,
              ∃ j : Fin m, j ≠ idx_cur ∧ x ∈ (Γ.guards j).arc := by
            intro x hx
            rw [mem_boundaryArc_iff] at hx; obtain ⟨t, htI, rfl⟩ := hx
            refine ⟨idx_prev, fun h => by
              have := congrArg Fin.val h; dsimp only [idx_prev, idx_cur] at this; omega, ?_⟩
            rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]
            exact ⟨t, ⟨le_trans hch.1.le htI.1, htI.2⟩, rfl⟩
          obtain ⟨g', Γ', hΓ'_opt, hΓ'_cur, hΓ'_other, hg'_max, hg'_start, hg'_end_ge, _,
              hg'_line, hg'_uw, hg'_vw, _, _, _, hg'_inv⟩ :=
            slide_guard_to_touch hs hccw hnotStar hΓ_opt hnoQ idx_cur hstrict_ov hch.2.2
              hcov_pref hw_ne hw_line hw_u hw_v hcur_inv.pi_lt_angle
              hcur_inv.pos_mem_arc_of_boundary hcur_max
          refine ⟨Γ', hΓ'_opt, fun j => ?_, fun i hi => ?_, fun i hi => ?_, ?_⟩
          · by_cases hji : j = idx_cur
            · subst hji; rw [hΓ'_cur]
              exact ⟨hg'_max, hg'_inv, w_cur, hw_ne, hg'_line, hg'_uw, hg'_vw⟩
            · rw [hΓ'_other j hji]; exact hΓ_prop j
          · by_cases hik : i.val + 1 < k
            · have hi_ne : i ≠ idx_cur := by
                intro h; have := congrArg Fin.val h; dsimp only [idx_cur] at this; omega
              have hi1_ne : (⟨i.val + 1, by omega⟩ : Fin m) ≠ idx_cur := by
                intro h; have := congrArg Fin.val h; dsimp only [idx_cur] at this; omega
              rw [hΓ'_other _ hi1_ne, hΓ'_other _ hi_ne]; exact hΓ_touch i hik
            · have hi_eq : i = idx_prev := Fin.ext (by dsimp only [idx_prev]; omega)
              have hi1_eq : (⟨i.val + 1, by omega⟩ : Fin m) = idx_cur :=
                Fin.ext (by dsimp only [idx_cur]; omega)
              have hp_ne : idx_prev ≠ idx_cur := by
                intro h; have := congrArg Fin.val h; dsimp only [idx_prev, idx_cur] at this; omega
              rw [hi1_eq, hi_eq, hΓ'_cur, hΓ'_other idx_prev hp_ne]; exact hg'_start
          · -- Verify chain inequalities for `Γ'` at every `i` with `i.val + 1 < m`.
            by_cases h1 : i = idx_prev
            · subst h1
              have hi1_eq : (⟨idx_prev.val + 1, hi⟩ : Fin m) = idx_cur :=
                Fin.ext (by dsimp only [idx_prev, idx_cur]; omega)
              have hp_ne : idx_prev ≠ idx_cur := by
                intro h; have := congrArg Fin.val h; dsimp only [idx_prev, idx_cur] at this; omega
              rw [hi1_eq, hΓ'_cur, hΓ'_other idx_prev hp_ne, hg'_start]
              exact ⟨(hΓ_prop idx_prev).2.1.param_lt, le_rfl, lt_of_lt_of_le hch.2.2 hg'_end_ge⟩
            · by_cases h2 : i = idx_cur
              · subst h2
                set idx_next : Fin m := ⟨idx_cur.val + 1, hi⟩
                have hnext_ne : idx_next ≠ idx_cur := by
                  intro h; have := congrArg Fin.val h; dsimp only [idx_next, idx_cur] at this; omega
                have hch_next := hΓ_chain idx_cur hi
                rw [hΓ'_cur, hΓ'_other idx_next hnext_ne, hg'_start]
                -- (a) `b_cut < (Γ.guards idx_next).startParam` (else `idx_prev` + `idx_next` cover
                -- `idx_cur`!).
                have hbcut_lt : b_cut < (Γ.guards idx_next).startParam := by
                  by_contra hle; push Not at hle
                  apply not_arc_subset_other_guards_of_isOptimal hΓ_opt idx_cur
                  intro x hx
                  rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff] at hx
                  obtain ⟨t, htI, rfl⟩ := hx
                  rcases le_or_gt t b_cut with ht_le | ht_gt
                  · refine ⟨idx_prev, by
                      intro h; have :=
                        congrArg Fin.val h; dsimp only [idx_prev, idx_cur] at this; omega, ?_⟩
                    rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]
                    exact ⟨t, ⟨le_trans hch.1.le htI.1, ht_le⟩, rfl⟩
                  · refine ⟨idx_next, hnext_ne, ?_⟩
                    rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]
                    exact ⟨t, ⟨by linarith, le_trans htI.2 hch_next.2.2.le⟩, rfl⟩
                -- (b) `g'.endParam < (Γ.guards idx_next).endParam` (else `g'` covers all of
                -- `idx_next`!).
                have hg'_lt_next : g'.endParam < (Γ.guards idx_next).endParam := by
                  by_contra hle; push Not at hle
                  apply not_arc_subset_other_guards_of_isOptimal hΓ'_opt idx_next
                  intro x hx
                  rw [hΓ'_other idx_next hnext_ne, ContiguousGuard.arc_eq,
                    mem_boundaryArc_iff] at hx
                  obtain ⟨t, htI, rfl⟩ := hx
                  refine ⟨idx_cur, hnext_ne.symm, ?_⟩
                  rw [hΓ'_cur, ContiguousGuard.arc_eq, mem_boundaryArc_iff]
                  exact ⟨t, ⟨by linarith [hg'_start, htI.1], le_trans htI.2 hle⟩, rfl⟩
                exact ⟨hbcut_lt, le_trans hch_next.2.1 hg'_end_ge, hg'_lt_next⟩
              · have hi1_ne : (⟨i.val + 1, hi⟩ : Fin m) ≠ idx_cur := by
                  intro h; apply h1; apply Fin.ext
                  have := congrArg Fin.val h; dsimp only [idx_prev, idx_cur] at this ⊢; omega
                rw [hΓ'_other i h2, hΓ'_other ⟨i.val + 1, hi⟩ hi1_ne]
                exact hΓ_chain i hi
          · -- Wrap-around bound: `startParam 0 + n ≤ endParam (m - 1)`.
            have h0_ne : (⟨0, by omega⟩ : Fin m) ≠ idx_cur := by
              intro h; have := congrArg Fin.val h; dsimp only [idx_cur] at this; omega
            rw [hΓ'_other ⟨0, by omega⟩ h0_ne]
            by_cases hlast : (⟨m - 1, by omega⟩ : Fin m) = idx_cur
            · rw [hlast, hΓ'_cur]; exact le_trans (hlast ▸ hΓ_wrap) hg'_end_ge
            · rw [hΓ'_other ⟨m - 1, by omega⟩ hlast]; exact hΓ_wrap
  exact hind m (by omega) le_rfl |> fun ⟨Γ, h1, h2, h3, _, h5⟩ => ⟨Γ, h1, h2, h3, h5⟩

/-! ### Lemma 6 (`structural_thr`): Unconditional Proof via `OPT = 2` and `OPT ≥ 3` -/

/-- **Lemma 6 (`structural-thr`, `main.tex:423-426`)**: for every non-star-shaped simple CCW
polygon `poly`, there exists an optimal contiguous guarding placing at least one guard at a point
of the finite candidate set `candidateSetQ poly`. No general-position assumption is required. -/
theorem structural_thr {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly) :
    ∃ (m : ℕ) (Γ : ContiguousGuarding poly m),
      Γ.IsOptimal ∧ ∃ i : Fin m, (Γ.guards i).pos ∈ candidateSetQ poly := by
  by_contra hnoQ
  push Not at hnoQ
  -- Step 1: Obtain an `(angle, span)`-maximal optimal guarding `Γ*` with `m ≥ 2` guards.
  set m := optGuardNumber poly
  obtain ⟨Γstar, hmax⟩ := exists_max_angle_span_guarding hs hccw hnotStar hnoQ
  have hm : 2 ≤ m := by
    by_contra hlt; push Not at hlt
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with hm0 | hpos
      · have h0 : optGuardNumber poly = 0 := hm0
        let Γ0 : ContiguousGuarding poly 0 := h0 ▸ Γstar
        obtain ⟨i, _⟩ := Γ0.covers_boundary (poly 0)
          (mem_iUnion.mpr ⟨0, poly.apply_mem_edgeSet_self ℝ 0⟩)
        exact Fin.elim0 i
      · exact hpos
    have hm1 : m = 1 := by omega
    apply hnotStar
    rw [isStarShaped_iff_sees_boundary hs]
    let i0 : Fin m := ⟨0, by omega⟩
    refine ⟨(Γstar.guards i0).pos, (Γstar.guards i0).pos_mem, fun x hx => ?_⟩
    obtain ⟨j, hj⟩ := Γstar.covers_boundary x hx
    have hj0 : j = i0 := Fin.ext (by omega)
    subst hj0
    rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff] at hj
    obtain ⟨t, ht, rfl⟩ := hj; exact (Γstar.guards i0).covers t ht
  -- Step 2: Deform `Γ*` into `Γ` with point overlaps `g_{i+1}.startParam = g_i.endParam`.
  obtain ⟨Γ, hΓ_opt, hΓ_prop, hΓ_touch, hΓ_wrap⟩ :=
    deform_guarding_to_point_overlaps hs hccw hnotStar hm hmax hnoQ
  -- Build a `GuardPocket` for every guard `i : Fin m`.
  have hex_P : ∀ i : Fin m, Nonempty (GuardPocket poly (Γ.guards i)) := fun i =>
    exists_guardPocket hs hccw (hΓ_prop i).2.1
  let P : ∀ i : Fin m, GuardPocket poly (Γ.guards i) := fun i => (hex_P i).some
  -- Case split on `m = 2` (`OPT = 2`) vs `3 ≤ m` (`OPT ≥ 3`).
  by_cases hm2 : m = 2
  · -- **Case 1 (`OPT = 2`)**: `g₁` must sit in `P₀.A`, so covers `[b₀, t_{y₀} + n]`, letting us
    -- shrink `g₀` to `[t_{y₀}, b₀]` and slide `g₀` to a contradiction!
    set i₀ : Fin m := ⟨0, by omega⟩
    set i₁ : Fin m := ⟨1, by omega⟩
    have hi₁_eq : (⟨i₀.val + 1, by dsimp only [i₀]; omega⟩ : Fin m) = i₁ := rfl
    have htouch01 : (Γ.guards i₁).startParam = (Γ.guards i₀).endParam := by
      simpa [hi₁_eq] using hΓ_touch i₀ (by dsimp only [i₀]; omega)
    have hwrap01 : (Γ.guards i₀).startParam + (n : ℝ) ≤ (Γ.guards i₁).endParam := by
      have : (⟨m - 1, by omega⟩ : Fin m) = i₁ := Fin.ext (by dsimp only [i₁]; omega)
      rwa [← this]
    set P₀ := P i₀
    have hinv0 := (hΓ_prop i₀).2.1
    have hinv1 := (hΓ_prop i₁).2.1
    obtain ⟨δK, hδK_pos, hδK⟩ := P₀.exists_small_step_K hs hccw hinv0
    obtain ⟨δB, hδB_pos, hδB⟩ := P₀.exists_small_step_B hs hinv0
    set δ₁ := min (δK / 2) (((Γ.guards i₁).endParam - (Γ.guards i₁).startParam) / 2)
    have hδ₁_pos : 0 < δ₁ := lt_min (by linarith) (by linarith [hinv1.param_lt])
    have hx'_props := hδK δ₁ ⟨hδ₁_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    have hx'_sees : Sees poly (Γ.guards i₁).pos (poly.boundaryParam ((Γ.guards i₀).endParam +
      δ₁)) :=
      (Γ.guards i₁).covers ((Γ.guards i₀).endParam + δ₁)
        ⟨by linarith [htouch01], by
          linarith [htouch01, min_le_right (δK / 2)
            (((Γ.guards i₁).endParam - (Γ.guards i₁).startParam) / 2)]⟩
    set δ₂ := min (δB / 2) (((Γ.guards i₀).startParam + (n : ℝ) - (Γ.guards i₀).endParam) / 2)
    have hδ₂_pos : 0 < δ₂ := lt_min (by linarith) (by linarith [hinv0.span_lt])
    have hz'_props := hδB δ₂ ⟨hδ₂_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    have hz'_sees : Sees poly (Γ.guards i₁).pos
        (poly.boundaryParam ((Γ.guards i₀).startParam + (n : ℝ) - δ₂)) :=
      (Γ.guards i₁).covers ((Γ.guards i₀).startParam + (n : ℝ) - δ₂)
        ⟨by linarith [htouch01, min_le_right (δB / 2)
              (((Γ.guards i₀).startParam + (n : ℝ) - (Γ.guards i₀).endParam) / 2)],
         by linarith [hwrap01]⟩
    have hg1_notK : (Γ.guards i₁).pos ∉ P₀.K := fun hK =>
      P₀.not_sees_of_mem_K_of_mem_B hK hz'_props.1 (hinv1.not_vertex P₀.r₂) hz'_props.2.1
        (Or.inr hz'_props.2.2.ne') hz'_sees
    have hg1_notB : (Γ.guards i₁).pos ∉ P₀.B := fun hB =>
      P₀.not_sees_of_mem_K_of_mem_B hx'_props.1 hB hx'_props.2.1 (hinv1.not_vertex P₀.r₂)
        (Or.inl hx'_props.2.2.ne') hx'_sees.symm
    have hg1_A : (Γ.guards i₁).pos ∈ P₀.A :=
      ((P₀.mem_union_tripartition (Γ.guards i₁).pos_mem).resolve_left hg1_notK).resolve_left
        hg1_notB
    have hty_le_end1 : P₀.t_y + (n : ℝ) ≤ (Γ.guards i₁).endParam :=
      P₀.endParam_ge_of_mem_A hs hccw hg1_A hg1_notK hg1_notB htouch01
        hinv1.span_lt hinv1.pi_lt_angle hinv1.angle_lt_two_pi hinv1.pos_mem_arc_of_boundary
        hx'_props.1 hx'_props.2.2 hx'_sees
    -- Shrink `g₀` to `[P₀.t_y, b₀]`, preserving optimality!
    let g₀' : ContiguousGuard poly :=
      { pos := (Γ.guards i₀).pos
        pos_mem := (Γ.guards i₀).pos_mem
        startParam := P₀.t_y
        endParam := (Γ.guards i₀).endParam
        param_le := P₀.ht_y_Ioo.2.le
        span_le := by linarith [P₀.ht_y_Ioo.1, hinv0.span_lt]
        covers := fun t ht => (Γ.guards i₀).covers t ⟨le_trans P₀.ht_y_Ioo.1.le ht.1, ht.2⟩ }
    obtain ⟨Γ', hΓ'_opt, hΓ'_i0, _⟩ :=
      guarding_replace_guard_isOptimal hΓ_opt i₀ g₀' (fun x hx => by
      rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff] at hx
      obtain ⟨t, htI, rfl⟩ := hx
      rcases le_or_gt P₀.t_y t with hge | hlt
      · left; rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]
        exact ⟨t, ⟨hge, htI.2⟩, rfl⟩
      · right
        refine ⟨i₁, by intro h; have := congrArg Fin.val h; dsimp only [i₀, i₁] at this; omega, ?_⟩
        rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]
        exact ⟨t + (n : ℝ), ⟨by linarith [htouch01, hinv0.span_lt, htI.1], by linarith⟩,
          boundaryParam_add_nat_period poly t⟩)
    obtain ⟨_, _, w₀, hw₀_ne, hw₀_line, _, hw₀_v⟩ := hΓ_prop i₀
    obtain ⟨c_y, hc_y, hy_col⟩ := P₀.hy_col
    have hfe' : (Γ'.guards i₀).firstEndpoint - (Γ'.guards i₀).pos =
        (-c_y) • ((Γ.guards i₀).lastEndpoint - (Γ.guards i₀).pos) := by
      rw [hΓ'_i0, ContiguousGuard.firstEndpoint_eq]; exact hy_col
    have hle' : (Γ'.guards i₀).lastEndpoint - (Γ'.guards i₀).pos =
        (Γ.guards i₀).lastEndpoint - (Γ.guards i₀).pos := by
      rw [hΓ'_i0, ContiguousGuard.lastEndpoint_eq, ContiguousGuard.lastEndpoint_eq]
    exact slide_contradiction_of_unblocked_endpoints hs hccw hΓ'_opt hnoQ i₀
      (by rw [hΓ'_i0]; exact P₀.ht_y_Ioo.2) hw₀_ne (by rw [hΓ'_i0]; exact hw₀_line)
      (Or.inl (by rw [hfe', cross_smul_left]; nlinarith))
      (Or.inl (by rw [hle']; exact hw₀_v.le))
  · -- **Case 2 (`OPT ≥ 3`)**: induction yields `g_{i+1}.pos ∈ (P i).K` and `(P (i+1)).K ⊆ (P i).K`,
    -- placing `g_{m-1}.pos ∈ (P 0).K` while `g_{m-1}` must see `z'_0 ∈ (P 0).B`, contradiction!
    have hm3 : 3 ≤ m := by omega
    have hstep : ∀ (i : Fin m) (hi : i.val + 1 < m),
        let j : Fin m := ⟨i.val + 1, hi⟩
        (Γ.guards j).pos ∈ (P i).K ∧ (Γ.guards j).endParam < (P i).t_r ∧
        (P j).t_r ≤ (P i).t_r ∧ (P j).K ⊆ (P i).K := by
      intro i hi
      set j : Fin m := ⟨i.val + 1, hi⟩
      have htouch_ij : (Γ.guards j).startParam = (Γ.guards i).endParam := hΓ_touch i hi
      have hinv_i := (hΓ_prop i).2.1
      have hinv_j := (hΓ_prop j).2.1
      obtain ⟨δK, hδK_pos, hδK⟩ := (P i).exists_small_step_K hs hccw hinv_i
      set δ := min (δK / 2) (((Γ.guards j).endParam - (Γ.guards j).startParam) / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith [hinv_j.param_lt])
      have hx'_props := hδK δ ⟨hδ_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
      have hx'_sees : Sees poly (Γ.guards j).pos
          (poly.boundaryParam ((Γ.guards i).endParam + δ)) :=
        (Γ.guards j).covers ((Γ.guards i).endParam + δ)
          ⟨by linarith [htouch_ij], by
            linarith [htouch_ij, min_le_right (δK / 2)
              (((Γ.guards j).endParam - (Γ.guards j).startParam) / 2)]⟩
      -- (1) `(Γ.guards j).pos ∉ (P i).B` by Golden Lemma (G4).
      have hgj_notB : (Γ.guards j).pos ∉ (P i).B := fun hB =>
        (P i).not_sees_of_mem_K_of_mem_B hx'_props.1 hB hx'_props.2.1 (hinv_j.not_vertex (P i).r₂)
          (Or.inl hx'_props.2.2.ne') hx'_sees.symm
      -- (2) `(Γ.guards j).pos ∈ (P i).K` (else `∈ (P i).A \ (K ∪ B)` → 2 guards cover `∂P`, contra
      -- `3 ≤ m`!).
      have hgj_K : (Γ.guards j).pos ∈ (P i).K := by
        by_contra hnotK
        have hgj_A : (Γ.guards j).pos ∈ (P i).A :=
          (((P i).mem_union_tripartition (Γ.guards j).pos_mem).resolve_left hnotK).resolve_left
            hgj_notB
        have hty_le : (P i).t_y + (n : ℝ) ≤ (Γ.guards j).endParam :=
          (P i).endParam_ge_of_mem_A hs hccw hgj_A hnotK hgj_notB htouch_ij
            hinv_j.span_lt hinv_j.pi_lt_angle hinv_j.angle_lt_two_pi hinv_j.pos_mem_arc_of_boundary
            hx'_props.1 hx'_props.2.2 hx'_sees
        let Γ₂ : ContiguousGuarding poly 2 :=
          { guards := ![Γ.guards i, Γ.guards j]
            covers_boundary := fun x hx => by
              rw [← boundaryArc_full_eq_boundary poly (P i).t_y, mem_boundaryArc_iff] at hx
              obtain ⟨t, htI, rfl⟩ := hx
              rcases le_or_gt t (Γ.guards i).endParam with hle | hgt
              · refine ⟨0, ?_⟩
                simp only [Matrix.cons_val_zero, ContiguousGuard.arc_eq, mem_boundaryArc_iff]
                exact ⟨t, ⟨le_trans (P i).ht_y_Ioo.1.le htI.1, hle⟩, rfl⟩
              · refine ⟨1, ?_⟩
                simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ContiguousGuard.arc_eq,
                  mem_boundaryArc_iff]
                exact ⟨t, ⟨htouch_ij ▸ hgt.le, le_trans htI.2 hty_le⟩, rfl⟩ }
        have hle_opt : optGuardNumber poly ≤ 2 := by rw [optGuardNumber_eq]; exact Nat.sInf_le ⟨Γ₂⟩
        have hm_eq : m = optGuardNumber poly := ContiguousGuarding.isOptimal_iff.mp hΓ_opt
        omega
      -- (3) `(Γ.guards j).endParam < (P i).t_r`.
      have hgj_end_lt : (Γ.guards j).endParam < (P i).t_r := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · -- `g_j.lastEndpoint = poly (P i).r₂` (reflex), contradicting `reflex_last_outside`!
          have hle_eq : (Γ.guards j).lastEndpoint = poly (P i).r₂ := by
            rw [ContiguousGuard.lastEndpoint_eq, ← heq, (P i).ht_r_eq]
          obtain ⟨hopen, _, _⟩ := hinv_j.reflex_last_outside (P i).r₂ (P i).hr₂_ref
            (hle_eq ▸ right_mem_segment ℝ _ _)
          obtain ⟨a', b', ha', _, hab', hcomb⟩ := hopen
          have h0 : a' • ((Γ.guards j).pos - poly (P i).r₂) = 0 := by
            have : a' • (Γ.guards j).pos + b' • (Γ.guards j).lastEndpoint - (a' +
              b') • poly (P i).r₂ =
                a' • ((Γ.guards j).pos - poly (P i).r₂) := by rw [hle_eq]; module
            rw [← this, hab', one_smul, hcomb, sub_self]
          rcases smul_eq_zero.mp h0 with ha0 | hpr
          · linarith
          · exact hinv_j.not_vertex (P i).r₂ (sub_eq_zero.mp hpr)
        · -- `(P i).t_r < g_j.endParam`: `g_j` sees `bp ((P i).t_r + ε) ∈ (P i).B`, contra (G4)!
          set ε := min (1 / 2 : ℝ)
            (min (((Γ.guards j).endParam - (P i).t_r) / 2) (((P i).t_y + (n : ℝ) - (P i).t_r) / 2))
          have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (by linarith)
            (by linarith [(P i).ht_r_Ioo.2, (P i).ht_y_Ioo.1]))
          have hε_le1 : ε ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
          have hε_end : (P i).t_r + ε ≤ (Γ.guards j).endParam := by
            have hle1 : ε ≤ ((Γ.guards j).endParam - (P i).t_r) / 2 :=
              le_trans (min_le_right _ _) (min_le_left _ _)
            linarith
          have hε_yn : (P i).t_r + ε < (P i).t_y + (n : ℝ) := by
            have hle2 : ε ≤ ((P i).t_y + (n : ℝ) - (P i).t_r) / 2 :=
              le_trans (min_le_right _ _) (min_le_right _ _)
            linarith [(P i).ht_r_Ioo.2, (P i).ht_y_Ioo.1]
          have hq_sees : Sees poly (Γ.guards j).pos (poly.boundaryParam ((P i).t_r + ε)) :=
            (Γ.guards j).covers ((P i).t_r + ε) ⟨by linarith [htouch_ij, (P i).ht_r_Ioo.1], hε_end⟩
          have hq_B : poly.boundaryParam ((P i).t_r + ε) ∈ (P i).B := by
            have : poly.boundaryParam ((P i).t_r + ε) ∈ (P i).B ∩ poly.boundary ℝ := by
              rw [(P i).hB_bd, mem_boundaryArc_iff]
              exact ⟨(P i).t_r + ε, ⟨by linarith, hε_yn.le⟩, rfl⟩
            exact this.1
          have hq_eq := (boundaryParam_add_of_vertex hs (P i).ht_r_eq hε_pos.le hε_le1).2
          have hq_cr : 0 < cross ((Γ.guards i).lastEndpoint - (Γ.guards i).pos)
              (poly.boundaryParam ((P i).t_r + ε) - (Γ.guards i).pos) := by
            obtain ⟨α₀, α, _, _, hαs, hαc⟩ := (P i).hr₂_open
            have hr₂_vec : poly (P i).r₂ - (Γ.guards i).pos =
                α • ((Γ.guards i).lastEndpoint - (Γ.guards i).pos) := by
              rw [← hαc, show α₀ = 1 - α by linarith]; module
            have hsub : poly.boundaryParam ((P i).t_r + ε) - (Γ.guards i).pos =
                α • ((Γ.guards i).lastEndpoint - (Γ.guards i).pos) +
                ε • (poly (nextVertex (P i).r₂) - poly (P i).r₂) := by
              rw [hq_eq]; rw [← hr₂_vec]; abel
            rw [hsub, cross_add_right, cross_smul_right, cross_self, mul_zero, zero_add,
              cross_smul_right]
            exact mul_pos hε_pos (P i).hr₂_next
          have hq_ne : poly.boundaryParam ((P i).t_r + ε) ≠ poly (P i).r₂ := fun heq => by
            have hsub : ε • (poly (nextVertex (P i).r₂) - poly (P i).r₂) = 0 := by
              have : poly.boundaryParam ((P i).t_r + ε) - poly (P i).r₂ =
                  ε • (poly (nextVertex (P i).r₂) - poly (P i).r₂) := by rw [hq_eq]; abel
              rw [← this, heq, sub_self]
            rcases smul_eq_zero.mp hsub with hε0 | hde0
            · linarith
            · exact hs.hasNondegenerateEdges (P i).r₂ (sub_eq_zero.mp hde0).symm
          exact (P i).not_sees_of_mem_K_of_mem_B hgj_K hq_B (hinv_j.not_vertex (P i).r₂) hq_ne
            (Or.inr hq_cr.ne') hq_sees
      -- (4) Geodesic convexity of `(P i).K` yields `(P j).K ⊆ (P i).K`!
      have hle_j_K : (Γ.guards j).lastEndpoint ∈ (P i).K := by
        have : (Γ.guards j).lastEndpoint ∈ (P i).K ∩ poly.boundary ℝ := by
          rw [(P i).hK_bd, mem_boundaryArc_iff]
          exact ⟨(Γ.guards j).endParam,
            ⟨by linarith [htouch_ij, hinv_j.param_lt], hgj_end_lt.le⟩,
            (ContiguousGuard.lastEndpoint_eq _).symm⟩
        exact this.1
      have hseg_j_K : segment ℝ (Γ.guards j).pos (Γ.guards j).lastEndpoint ⊆ (P i).K :=
        segment_subset_of_closed_segment_cut (P i).hK_closed (P i).hMK_closed (P i).hK_union_MK
          (P i).hK_inter_MK
          (by
            rw [ContiguousGuard.lastEndpoint_eq]
            exact (Γ.guards j).covers _ ⟨(Γ.guards j).param_le, le_rfl⟩)
          hgj_K hle_j_K
      have hr'_K : poly (P j).r₂ ∈ (P i).K :=
        hseg_j_K (openSegment_subset_segment ℝ _ _ (P j).hr₂_open)
      have htr'_le : (P j).t_r ≤ (P i).t_r := by
        have hmem : poly (P j).r₂ ∈ (P i).K ∩ poly.boundary ℝ :=
          ⟨hr'_K, mem_iUnion.mpr ⟨(P j).r₂, poly.apply_mem_edgeSet_self ℝ (P j).r₂⟩⟩
        rw [(P i).hK_bd, mem_boundaryArc_iff] at hmem
        obtain ⟨t, htI, hteq⟩ := hmem
        have h1 : (P j).t_r ∈ Ico (Γ.guards i).endParam ((Γ.guards i).endParam + (n : ℝ)) :=
          ⟨by linarith [(P j).ht_r_Ioo.1, htouch_ij, hinv_j.param_lt],
           by linarith [(P j).ht_r_Ioo.2, htouch_ij]⟩
        have h2 : t ∈ Ico (Γ.guards i).endParam ((Γ.guards i).endParam + (n : ℝ)) :=
          ⟨htI.1, by linarith [htI.2, (P i).ht_r_Ioo.2, hinv_i.param_lt]⟩
        have heq := boundaryParam_injOn_Ico hs (Γ.guards i).endParam h1 h2
          ((P j).ht_r_eq.trans hteq.symm)
        linarith [htI.2]
      have hseg_cut_K : segment ℝ (poly (P j).r₂) (Γ.guards j).lastEndpoint ⊆ (P i).K :=
        ((convex_segment (Γ.guards j).pos (Γ.guards j).lastEndpoint).segment_subset
          (openSegment_subset_segment ℝ _ _ (P j).hr₂_open)
            (right_mem_segment ℝ _ _)).trans hseg_j_K
      have harc_j_K : boundaryArc poly (Γ.guards j).endParam (P j).t_r ⊆ (P i).K := by
        intro z hz; rw [mem_boundaryArc_iff] at hz; obtain ⟨t, htI, rfl⟩ := hz
        have : poly.boundaryParam t ∈ (P i).K ∩ poly.boundary ℝ := by
          rw [(P i).hK_bd, mem_boundaryArc_iff]
          exact ⟨t, ⟨by linarith [htouch_ij, hinv_j.param_lt, htI.1], le_trans htI.2 htr'_le⟩, rfl⟩
        exact this.1
      -- Show `(P j).K ⊆ (P i).K` via connectedness of `(P j).K \ (cut ∪ arc)` vs `K ∪ M_K`?
      -- Even simpler: `(P j).K` is closed and its frontier is `segment ∪ boundaryArc ⊆ (P i).K`,
      -- wait: `TauCeti.subset_filledHull_of_frontier_subset`! Or just show `(P j).K ⊆ filledHull (P
      -- i).K = (P i).K`!
      have hPj_sub_Pi : (P j).K ⊆ (P i).K := by
        have hPj_bdd : Bornology.IsBounded (P j).K :=
          (isCompact_polyRegion hs).isBounded.subset (fun z hz => by
            rw [← (P j).hK_union_MK]; exact Or.inl hz)
        have hfr_sub : frontier (P j).K ⊆ (P i).K := by
          intro z hz
          have hz_in : z ∈ (P j).K := (P j).hK_closed.closure_eq ▸ hz.1
          by_contra hz_not
          -- `z ∈ (P j).K \ (segment ∪ boundaryArc) ⊆ polyInterior`, and `z` is in the open set
          -- `((P j).M_K)ᶜ ∩ polyInterior ⊆ (P j).K`, contradicting `z ∈ frontier (P j).K`!
          have hz_not_seg : z ∉ segment ℝ (poly (P j).r₂) (Γ.guards j).lastEndpoint :=
            fun h => hz_not (hseg_cut_K h)
          have hz_not_arc : z ∉ boundaryArc poly (Γ.guards j).endParam (P j).t_r :=
            fun h => hz_not (harc_j_K h)
          have hz_not_MK : z ∉ (P j).M_K := fun hMK =>
            hz_not_seg ((P j).hK_inter_MK ▸ ⟨hz_in, hMK⟩)
          have hz_int : z ∈ polyInterior poly := by
            rw [polyInterior_eq_sdiff hs]
            refine ⟨by rw [← (P j).hK_union_MK]; exact Or.inl hz_in, fun hbd => ?_⟩
            exact hz_not_arc ((P j).hK_bd ▸ ⟨hz_in, hbd⟩)
          have hU_open : IsOpen (polyInterior poly ∩ ((P j).M_K)ᶜ) :=
            (isOpen_polyInterior poly).inter (P j).hMK_closed.isOpen_compl
          have hU_sub : polyInterior poly ∩ ((P j).M_K)ᶜ ⊆ (P j).K := fun w hw => by
            have hwP : w ∈ polyRegion poly := polyInterior_subset_polyRegion poly hw.1
            rw [← (P j).hK_union_MK] at hwP; exact hwP.resolve_right hw.2
          exact hz.2 (mem_interior.mpr ⟨_, hU_sub, hU_open, ⟨hz_int, hz_not_MK⟩⟩)
        exact (TauCeti.subset_filledHull_of_frontier_subset hPj_bdd hfr_sub).trans_eq
          (P i).hK_filled
      exact ⟨hgj_K, hgj_end_lt, htr'_le, hPj_sub_Pi⟩
    -- Induct to get `g_{m-1}.pos ∈ (P 0).K` and `g_{m-1}.startParam < (P 0).t_r`.
    have hnest : ∀ k : ℕ, 1 ≤ k → (hk : k < m) →
        (Γ.guards ⟨k, hk⟩).pos ∈ (P ⟨0, by omega⟩).K ∧
        (P ⟨k, hk⟩).K ⊆ (P ⟨0, by omega⟩).K ∧
        (P ⟨k, hk⟩).t_r ≤ (P ⟨0, by omega⟩).t_r ∧
        (Γ.guards ⟨k - 1, by omega⟩).endParam < (P ⟨0, by omega⟩).t_r := by
      intro k hk1
      induction k with
      | zero => omega
      | succ k ih =>
        intro hkm
        by_cases hk0 : k = 0
        · subst hk0
          obtain ⟨h1, _, htr, h3⟩ := hstep ⟨0, by omega⟩ (by omega)
          exact ⟨h1, h3, htr, (P ⟨0, by omega⟩).ht_r_Ioo.1⟩
        · obtain ⟨_, hK_sub, htr_sub, _⟩ := ih (by omega) (by omega)
          obtain ⟨hpos_k, hend_k, htr_step, hK_step⟩ := hstep ⟨k, by omega⟩ hkm
          exact ⟨hK_sub hpos_k, hK_step.trans hK_sub, le_trans htr_step htr_sub,
            lt_of_lt_of_le (P ⟨k, by omega⟩).ht_r_Ioo.1 htr_sub⟩
    obtain ⟨hlast_K, _, _, hprev_end_lt⟩ := hnest (m - 1) (by omega) (by omega)
    set i₀ : Fin m := ⟨0, by omega⟩
    set im : Fin m := ⟨m - 1, by omega⟩
    have hm_start_lt : (Γ.guards im).startParam < (P i₀).t_r := by
      have htouch_m := hΓ_touch ⟨m - 2, by omega⟩ (by dsimp only; omega)
      have heq1 : (⟨(m - 2) + 1, by omega⟩ : Fin m) = im := Fin.ext (by dsimp only [im]; omega)
      have heq2 : (⟨(m - 1) - 1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq1] at htouch_m; rw [heq2] at hprev_end_lt
      linarith
    obtain ⟨δB, hδB_pos, hδB⟩ := (P i₀).exists_small_step_B hs (hΓ_prop i₀).2.1
    set δ := min (δB / 2) (((Γ.guards i₀).startParam + (n : ℝ) - (P i₀).t_r) / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith [(P i₀).ht_r_Ioo.2])
    have hz'_props := hδB δ ⟨hδ_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    have hz'_sees : Sees poly (Γ.guards im).pos
        (poly.boundaryParam ((Γ.guards i₀).startParam + (n : ℝ) - δ)) :=
      (Γ.guards im).covers ((Γ.guards i₀).startParam + (n : ℝ) - δ)
        ⟨by linarith [hm_start_lt, min_le_right (δB / 2)
              (((Γ.guards i₀).startParam + (n : ℝ) - (P i₀).t_r) / 2)],
         by linarith [hΓ_wrap]⟩
    exact (P i₀).not_sees_of_mem_K_of_mem_B hlast_K hz'_props.1
      ((hΓ_prop im).2.1.not_vertex (P i₀).r₂) hz'_props.2.1 (Or.inr hz'_props.2.2.ne') hz'_sees

end Papers.arxiv_2412_15053
