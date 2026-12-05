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

public import Papers.arxiv_2412_15053.BoundaryRays

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: The Greedy Algorithm (`Theorem 2` and `Corollary 1`)

Formalizes the greedy contiguous boundary guarding algorithm of Biniaz et al. (`main.tex`,
Section 4) starting from an arbitrary boundary parameter `p₁ : ℝ`:
* `p₂ = farthestCCWParam poly p₁`,
* `p'₁ = farthestCWParam poly p₂`,
* `p_{i+1} = farthestCCWParam poly p_i` for `i ≥ 2`, stopping at the least `k ≥ 1` such that
  `p'₁ + n ≤ greedySeq poly p₁ k`.

Proves **Theorem 2 (`greedy_thr`, `main.tex:343-356`)** — the greedy algorithm produces a valid
contiguous guarding of size at most `OPT + 1`, and of size exactly `OPT` whenever `p₁` is covered
by two distinct guards in some optimal solution — and **Corollary 1 (`optimal_cor`,
`main.tex:358-361`)**. The polynomial-time computability companion statements are established in
`Papers.arxiv_2412_15053.PolyTimeAlgorithm`.

## Main definitions

* `Papers.arxiv_2412_15053.greedySeq`
* `Papers.arxiv_2412_15053.greedyGuardCount`
* `Papers.arxiv_2412_15053.greedyGuarding`

## Main results

* `Papers.arxiv_2412_15053.boundaryParam_eq_iff_exists_int_period`
* `Papers.arxiv_2412_15053.greedy_thr`
* `Papers.arxiv_2412_15053.optimal_cor`
-/

public section

namespace Papers.arxiv_2412_15053

open Set Topology

/-! ### Periodicity helpers for `boundaryParam` and `boundaryArc` -/

/-- For a simple polygon `poly`, two boundary parameters map to the same point if and only if they
differ by an integer multiple of `n`. -/
theorem boundaryParam_eq_iff_exists_int_period {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {s t : ℝ} :
    poly.boundaryParam s = poly.boundaryParam t ↔ ∃ c : ℤ, t = s + (c : ℝ) * (n : ℝ) := by
  rw [hs.boundaryParam_eq_boundaryParam_iff, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨c, hc⟩
    rw [zsmul_eq_mul] at hc
    exact ⟨c, by linarith⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [zsmul_eq_mul]; ring⟩

theorem boundaryParam_add_int_period {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (s : ℝ) (c : ℤ) :
    poly.boundaryParam (s + (c : ℝ) * (n : ℝ)) = poly.boundaryParam s := by
  induction c using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : s + (((k : ℤ) + 1 : ℤ) : ℝ) * (n : ℝ) = (s + ((k : ℤ) : ℝ) * (n : ℝ)) + (n : ℝ) := by
      push_cast; ring
    rw [h1, poly.periodic_boundaryParam (s + ((k : ℤ) : ℝ) * (n : ℝ)), ih]
  | pred k ih =>
    have h1 : s + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (n : ℝ) + (n : ℝ) =
        s + ((-(k : ℤ) : ℤ) : ℝ) * (n : ℝ) := by
      push_cast; ring
    have hper := poly.periodic_boundaryParam (s + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (n : ℝ))
    rw [h1] at hper
    exact hper.symm.trans ih

theorem boundaryArc_add_int_period {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (a b : ℝ) (c : ℤ) :
    boundaryArc poly (a + (c : ℝ) * (n : ℝ)) (b + (c : ℝ) * (n : ℝ)) = boundaryArc poly a b := by
  ext x; simp only [mem_boundaryArc_iff]; constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t - (c : ℝ) * (n : ℝ), ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    have := boundaryParam_add_int_period poly (t - (c : ℝ) * (n : ℝ)) c
    rw [sub_add_cancel] at this; exact this.symm
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t + (c : ℝ) * (n : ℝ), ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      boundaryParam_add_int_period poly t c⟩

/-- Shifting a guard's parameter window by an integer multiple of `n` preserves coverage. -/
theorem mem_guard_arc_iff_exists_int {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (g : ContiguousGuard poly) (u : ℝ) :
    poly.boundaryParam u ∈ g.arc ↔
      ∃ c : ℤ, g.startParam + (c : ℝ) * (n : ℝ) ≤ u ∧ u ≤ g.endParam + (c : ℝ) * (n : ℝ) := by
  rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]
  constructor
  · rintro ⟨t, ht, hteq⟩
    obtain ⟨c, rfl⟩ := (boundaryParam_eq_iff_exists_int_period hs).mp hteq
    exact ⟨c, by linarith [ht.1], by linarith [ht.2]⟩
  · rintro ⟨c, hlo, hhi⟩
    refine ⟨u - (c : ℝ) * (n : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
    have := boundaryParam_add_int_period poly (u - (c : ℝ) * (n : ℝ)) c
    rw [sub_add_cancel] at this; exact this.symm

/-! ### Greedy sequence and termination -/

/-- The sequence of boundary parameters computed by the greedy algorithm starting from `p₁`:
`greedySeq poly p₁ 0 = p'₁ = farthestCWParam poly p₂`,
`greedySeq poly p₁ 1 = p₂ = farthestCCWParam poly p₁`, and
`greedySeq poly p₁ (k + 2) = farthestCCWParam poly (greedySeq poly p₁ (k + 1))`. -/
noncomputable def greedySeq {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (p₁ : ℝ) : ℕ → ℝ
  | 0 => farthestCWParam poly (farthestCCWParam poly p₁)
  | 1 => farthestCCWParam poly p₁
  | k + 2 => farthestCCWParam poly (greedySeq poly p₁ (k + 1))

theorem greedySeq_zero {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (p₁ : ℝ) :
    greedySeq poly p₁ 0 = farthestCWParam poly (farthestCCWParam poly p₁) := by rfl

theorem greedySeq_one {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (p₁ : ℝ) :
    greedySeq poly p₁ 1 = farthestCCWParam poly p₁ := by rfl

theorem greedySeq_add_two {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (p₁ : ℝ) (k : ℕ) :
    greedySeq poly p₁ (k + 2) = farthestCCWParam poly (greedySeq poly p₁ (k + 1)) := by rfl

theorem greedySeq_succ_eq_iterate {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (p₁ : ℝ) (k : ℕ) :
    greedySeq poly p₁ (k + 1) = (farthestCCWParam poly)^[k + 1] p₁ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [greedySeq_add_two, ih]
    exact (Function.iterate_succ_apply' (farthestCCWParam poly) (k + 1) p₁).symm

/-- Every CCW greedy step advances at least to the next integer vertex parameter `⌊p⌋ + 1`. -/
theorem floor_add_one_le_farthestCCWParam {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (p : ℝ) :
    (⌊p⌋ : ℝ) + 1 ≤ farthestCCWParam poly p := by
  set k : ℤ := ⌊p⌋
  have hlt : p < (k : ℝ) + 1 := Int.lt_floor_add_one p
  have hle : (k : ℝ) ≤ p := Int.floor_le p
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hspan : (k : ℝ) + 1 ≤ p + (n : ℝ) := by linarith
  refine farthestCCWParam_ge_of_nonempty hlt.le hspan ⟨poly.boundaryParam p, ?_⟩
  set e : Fin n := (ZMod.finEquiv n).symm k
  have hseg : ∀ u ∈ Icc (k : ℝ) ((k : ℝ) + 1),
      poly.boundaryParam u ∈ segment ℝ (poly e) (poly (nextVertex e)) := fun u hu => by
    rw [poly.boundaryParam_eq_edgePath k hu]
    have hl : poly.edgePath ℝ e (u - (k : ℝ)) =
        (1 - (u - (k : ℝ))) • poly e + (u - (k : ℝ)) • poly (nextVertex e) :=
      AffineMap.lineMap_apply_module _ _ _
    rw [hl]
    exact ⟨1 - (u - (k : ℝ)), u - (k : ℝ), by linarith [hu.2], by linarith [hu.1], by ring, rfl⟩
  have hsub_edge : segment ℝ (poly e) (poly (nextVertex e)) ⊆ polyRegion poly := by
    refine Subset.trans ?_ (edgeSet_subset_polyRegion poly e)
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    rw [Polygon.edgeSet_eq_image_edgePath]
    refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
    have hl : poly.edgePath ℝ e b = (1 - b) • poly e + b • poly (nextVertex e) :=
      AffineMap.lineMap_apply_module _ _ _
    rw [hl]
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
  refine mem_coveringRegion_iff.mpr
    ⟨boundary_subset_polyRegion poly (poly.boundaryParam_mem_boundary p), ?_⟩
  intro x hx
  obtain ⟨t, ht, rfl⟩ := mem_boundaryArc_iff.mp hx
  exact sees_iff.mpr (((convex_segment (poly e) (poly (nextVertex e))).segment_subset
    (hseg p ⟨hle, hlt.le⟩) (hseg t ⟨le_trans hle ht.1, ht.2⟩)).trans hsub_edge)

theorem floor_add_nat_le_iter_farthestCCW {n : ℕ} [NeZero n] (poly : Polygon ℂ n)
    (k : ℕ) (p : ℝ) :
    (⌊p⌋ : ℝ) + (k : ℝ) ≤ (farthestCCWParam poly)^[k] p := by
  induction k with
  | zero => simpa using Int.floor_le p
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hfl_le : (⌊p⌋ + (k : ℤ) : ℤ) ≤ ⌊(farthestCCWParam poly)^[k] p⌋ := by
      rw [Int.le_floor]; push_cast; exact ih
    have h1 := floor_add_one_le_farthestCCWParam poly ((farthestCCWParam poly)^[k] p)
    have h2 : ((⌊p⌋ : ℝ) + (k : ℝ)) ≤ (⌊(farthestCCWParam poly)^[k] p⌋ : ℝ) := by
      exact_mod_cast hfl_le
    push_cast; linarith

theorem greedySeq_strictMono {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (p₁ : ℝ) :
    StrictMono (greedySeq poly p₁) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  cases k with
  | zero =>
    rw [greedySeq_zero, greedySeq_one]
    exact farthestCWParam_lt (farthestCCWParam poly p₁)
  | succ k =>
    rw [greedySeq_add_two]
    exact farthestCCWParam_gt (greedySeq poly p₁ (k + 1))

theorem greedySeq_zero_le {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (p₁ : ℝ) :
    greedySeq poly p₁ 0 ≤ p₁ := by
  rw [greedySeq_zero]
  have hm := farthestCCWParam_mem hs p₁
  exact farthestCWParam_le_of_nonempty (by linarith [hm.2.1]) hm.1 hm.2.2

theorem exists_greedy_terminates {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ)
    (p₁ : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ greedySeq poly p₁ 0 + (n : ℝ) ≤ greedySeq poly p₁ k := by
  refine ⟨n + 1, by omega, ?_⟩
  rw [greedySeq_succ_eq_iterate]
  have h1 := greedySeq_zero_le hs p₁
  have h2 := floor_add_nat_le_iter_farthestCCW poly (n + 1) p₁
  have h3 : p₁ < (⌊p₁⌋ : ℝ) + 1 := Int.lt_floor_add_one p₁
  push_cast at h2; linarith

/-- The number of guards returned by the greedy algorithm starting from `p₁` (`m - 1` in the
paper's notation, equal to `1` when `poly` is star-shaped). -/
noncomputable def greedyGuardCount {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (p₁ : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 1 ≤ k ∧ greedySeq poly p₁ 0 + (n : ℝ) ≤ greedySeq poly p₁ k then
    Nat.find h
  else 0

theorem greedyGuardCount_pos {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ)
    (p₁ : ℝ) : 1 ≤ greedyGuardCount poly p₁ := by
  classical
  dsimp only [greedyGuardCount]
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact False.elim (h (exists_greedy_terminates hs p₁))

theorem greedyGuardCount_spec {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ)
    (p₁ : ℝ) :
    greedySeq poly p₁ 0 + (n : ℝ) ≤ greedySeq poly p₁ (greedyGuardCount poly p₁) := by
  classical
  dsimp only [greedyGuardCount]
  split_ifs with h
  · exact (Nat.find_spec h).2
  · exact False.elim (h (exists_greedy_terminates hs p₁))

theorem greedyGuardCount_le {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ)
    {p₁ : ℝ} {k : ℕ} (hk : 1 ≤ k) (h : greedySeq poly p₁ 0 + (n : ℝ) ≤ greedySeq poly p₁ k) :
    greedyGuardCount poly p₁ ≤ k := by
  classical
  dsimp only [greedyGuardCount]
  split_ifs with h'
  · exact Nat.find_min' h' ⟨hk, h⟩
  · exact False.elim (h' (exists_greedy_terminates hs p₁))

theorem greedyGuardCount_le_n_add_one {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (p₁ : ℝ) :
    greedyGuardCount poly p₁ ≤ n + 1 := by
  refine greedyGuardCount_le hs (by omega) ?_
  rw [greedySeq_succ_eq_iterate]
  have h1 := greedySeq_zero_le hs p₁
  have h2 := floor_add_nat_le_iter_farthestCCW poly (n + 1) p₁
  have h3 : p₁ < (⌊p₁⌋ : ℝ) + 1 := Int.lt_floor_add_one p₁
  push_cast at h2; linarith

theorem greedyGuardCount_eq_one_iff_isStarShaped {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (p₁ : ℝ) :
    greedyGuardCount poly p₁ = 1 ↔ IsStarShaped poly := by
  constructor
  · intro h1
    have hsp := greedyGuardCount_spec hs p₁
    rw [h1, greedySeq_zero, greedySeq_one] at hsp
    have hm := farthestCWParam_mem hs (farthestCCWParam poly p₁)
    have heq : farthestCWParam poly (farthestCCWParam poly p₁) =
        farthestCCWParam poly p₁ - (n : ℝ) := by linarith [hm.1]
    exact (farthestCWParam_eq_sub_iff_isStarShaped hs _).mp heq
  · intro hstar
    have hle : greedyGuardCount poly p₁ ≤ 1 := by
      refine greedyGuardCount_le hs le_rfl ?_
      rw [greedySeq_zero, greedySeq_one,
        (farthestCWParam_eq_sub_iff_isStarShaped hs _).mpr hstar]
      linarith
    have hge := greedyGuardCount_pos hs p₁
    omega

/-- The explicit contiguous guarding of size `greedyGuardCount poly p₁` produced by the greedy
algorithm starting from `p₁`. -/
noncomputable def greedyGuarding {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (p₁ : ℝ) : ContiguousGuarding poly (greedyGuardCount poly p₁) :=
  let guardAt : ∀ j : ℕ, ContiguousGuard poly := fun j =>
    match j with
    | 0 =>
      let hm := farthestCWParam_mem hs (farthestCCWParam poly p₁)
      { pos := hm.2.2.choose
        startParam := greedySeq poly p₁ 0
        endParam := greedySeq poly p₁ 1
        param_le := hm.2.1
        span_le := by rw [greedySeq_zero, greedySeq_one]; linarith [hm.1]
        pos_mem := (mem_coveringRegion_iff.mp hm.2.2.choose_spec).1
        covers := fun t ht =>
          (mem_coveringRegion_iff.mp hm.2.2.choose_spec).2 _
            (mem_boundaryArc_iff.mpr ⟨t, ht, rfl⟩) }
    | j' + 1 =>
      let q := greedySeq poly p₁ (j' + 1)
      let hm := farthestCCWParam_mem hs q
      { pos := hm.2.2.choose
        startParam := q
        endParam := greedySeq poly p₁ (j' + 2)
        param_le := hm.1
        span_le := by rw [greedySeq_add_two]; linarith [hm.2.1]
        pos_mem := (mem_coveringRegion_iff.mp hm.2.2.choose_spec).1
        covers := fun t ht =>
          (mem_coveringRegion_iff.mp hm.2.2.choose_spec).2 _
            (mem_boundaryArc_iff.mpr ⟨t, ht, rfl⟩) }
  { guards := fun j => guardAt j.val
    covers_boundary := by
      intro x hx
      rw [← boundaryArc_full_eq_boundary poly (greedySeq poly p₁ 0)] at hx
      obtain ⟨t, ht, rfl⟩ := mem_boundaryArc_iff.mp hx
      have ht_hi : t ≤ greedySeq poly p₁ (greedyGuardCount poly p₁) :=
        le_trans ht.2 (greedyGuardCount_spec hs p₁)
      have hex_j : ∀ k : ℕ, greedySeq poly p₁ 0 ≤ t → t ≤ greedySeq poly p₁ k →
          1 ≤ k → ∃ j : Fin k, t ∈ Icc (greedySeq poly p₁ j.val) (greedySeq poly p₁ (j.val +
            1)) := by
        intro k hlo hhi hk
        induction k with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => exact ⟨⟨0, by omega⟩, hlo, hhi⟩
          | succ k' =>
            rcases le_total t (greedySeq poly p₁ (k' + 1)) with hle | hge
            · obtain ⟨j, hj⟩ := ih hle (by omega)
              exact ⟨⟨j.val, by omega⟩, hj⟩
            · exact ⟨⟨k' + 1, by omega⟩, hge, hhi⟩
      obtain ⟨j, hj⟩ := hex_j (greedyGuardCount poly p₁) ht.1 ht_hi (greedyGuardCount_pos hs p₁)
      refine ⟨j, ?_⟩
      rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]
      refine ⟨t, ?_, rfl⟩
      cases hjv : j.val with
      | zero => simpa [guardAt, hjv] using hj
      | succ j' => simpa [guardAt, hjv] using hj }

theorem optGuardNumber_le_greedyGuardCount {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (p₁ : ℝ) :
    optGuardNumber poly ≤ greedyGuardCount poly p₁ := by
  rw [optGuardNumber_eq]
  exact Nat.sInf_le ⟨greedyGuarding hs p₁⟩

theorem exists_optimal_guarding {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) :
    ∃ Γ : ContiguousGuarding poly (optGuardNumber poly), Γ.IsOptimal := by
  have hne : {m : ℕ | Nonempty (ContiguousGuarding poly m)}.Nonempty :=
    ⟨greedyGuardCount poly 0, ⟨greedyGuarding hs 0⟩⟩
  have hmem : optGuardNumber poly ∈ {m : ℕ | Nonempty (ContiguousGuarding poly m)} := by
    rw [optGuardNumber_eq]; exact Nat.sInf_mem hne
  obtain ⟨Γ⟩ := hmem
  exact ⟨Γ, ContiguousGuarding.isOptimal_iff.mpr rfl⟩

/-! ### Anchored greedy-dominance induction and Theorem 2 (`greedy_thr`) -/

private theorem iter_farthestCCW_mono {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (k : ℕ) {a b : ℝ} (h : a ≤ b) :
    (farthestCCWParam poly)^[k] a ≤ (farthestCCWParam poly)^[k] b := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact farthestCCWParam_mono hs ih

private theorem le_iter_farthestCCW {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (k : ℕ) (a : ℝ) :
    a ≤ (farthestCCWParam poly)^[k] a := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ih (farthestCCWParam_gt _).le

/-- **Anchored circular-arc greedy dominance**: if a subcollection `S` of guards in `Γ` misses the
anchor point `poly.boundaryParam a₀` and covers every boundary point with parameter in `(a, b)`
(where `a₀ ≤ a` and `b ≤ a₀ + n`), then `|S|` iterations of `farthestCCWParam` from `a` reach at
least `b`. -/
private theorem cover_Ioo_le_iter_farthestCCW {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {r : ℕ} (Γ : ContiguousGuarding poly r) (a₀ : ℝ) :
    ∀ (k : ℕ) (S : Finset (Fin r)), S.card = k →
      (∀ i ∈ S, poly.boundaryParam a₀ ∉ (Γ.guards i).arc) →
      ∀ a b : ℝ, a₀ ≤ a → b ≤ a₀ + (n : ℝ) →
        (∀ u ∈ Ioo a b, ∃ i ∈ S, poly.boundaryParam u ∈ (Γ.guards i).arc) →
        b ≤ (farthestCCWParam poly)^[k] a := by
  intro k
  induction k with
  | zero =>
    intro S hcard _ a b _ _ hcov
    have hSe : S = ∅ := Finset.card_eq_zero.mp hcard
    by_contra hlt; push Not at hlt
    simp only [Function.iterate_zero, id_eq] at hlt
    obtain ⟨i, hi, _⟩ := hcov ((a + b) / 2) ⟨by linarith, by linarith⟩
    rw [hSe] at hi; exact Finset.notMem_empty i hi
  | succ k ih =>
    intro S hcard hno_a₀ a b ha₀ hb hcov
    rcases le_or_gt b a with hba | hab
    · exact le_trans hba (le_iter_farthestCCW poly (k + 1) a)
    -- Some guard `i ∈ S` must cover `poly.boundaryParam a` (by closedness of each guard's arc).
    have hex_a : ∃ i ∈ S, poly.boundaryParam a ∈ (Γ.guards i).arc := by
      by_contra hnone; push Not at hnone
      let U : Set ℝ := ⋂ i ∈ S, {u : ℝ | poly.boundaryParam u ∉ (Γ.guards i).arc}
      have hU_open : IsOpen U := by
        refine S.finite_toSet.isOpen_biInter fun i _ => ?_
        have harc_eq : (Γ.guards i).arc =
            poly.boundaryParam '' Icc (Γ.guards i).startParam (Γ.guards i).endParam :=
          Set.ext fun _ => by rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]; rfl
        have harc_cl : IsClosed (Γ.guards i).arc := by
          rw [harc_eq]
          exact (isCompact_Icc.image poly.continuous_boundaryParam).isClosed
        exact harc_cl.isOpen_compl.preimage poly.continuous_boundaryParam
      have haU : a ∈ U := by
        simp only [U, mem_iInter]; exact fun i hi => hnone i hi
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open a haU
      set u := a + min (δ / 2) ((b - a) / 2)
      have hu_Ioo : u ∈ Ioo a b := by
        have hpos : 0 < min (δ / 2) ((b - a) / 2) := lt_min (by positivity) (by linarith)
        have hle : min (δ / 2) ((b - a) / 2) ≤ (b - a) / 2 := min_le_right _ _
        exact ⟨by linarith, by linarith⟩
      have hu_ball : u ∈ Metric.ball a δ := by
        rw [Metric.mem_ball, Real.dist_eq, show u - a = min (δ / 2) ((b - a) / 2) by
          dsimp only [u]; ring,
          abs_of_pos (lt_min (by positivity) (by linarith))]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      obtain ⟨i, hi, hiu⟩ := hcov u hu_Ioo
      have hnot := mem_iInter.mp (mem_iInter.mp (hball hu_ball) i) hi
      exact hnot hiu
    obtain ⟨i, hiS, hia⟩ := hex_a
    obtain ⟨c, hsc, hec⟩ := (mem_guard_arc_iff_exists_int hs (Γ.guards i) a).mp hia
    have ha₀_lt : a₀ < (Γ.guards i).startParam + (c : ℝ) * (n : ℝ) := by
      by_contra hle; push Not at hle
      exact hno_a₀ i hiS ((mem_guard_arc_iff_exists_int hs (Γ.guards i) a₀).mpr
        ⟨c, hle, le_trans ha₀ hec⟩)
    -- `e_i + c * n ≤ farthestCCWParam poly a`.
    have hec_le : (Γ.guards i).endParam + (c : ℝ) * (n : ℝ) ≤ farthestCCWParam poly a := by
      refine farthestCCWParam_ge_of_nonempty hec (by linarith [(Γ.guards i).span_le])
        ⟨(Γ.guards i).pos, mem_coveringRegion_iff.mpr ⟨(Γ.guards i).pos_mem, ?_⟩⟩
      intro x hx
      obtain ⟨t, ht, rfl⟩ := mem_boundaryArc_iff.mp hx
      have ht' : t - (c : ℝ) * (n : ℝ) ∈ Icc (Γ.guards i).startParam (Γ.guards i).endParam :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hbp := boundaryParam_add_int_period poly (t - (c : ℝ) * (n : ℝ)) c
      rw [sub_add_cancel] at hbp
      rw [hbp]
      exact (Γ.guards i).covers _ ht'
    -- Guard `i` covers NO point of `Ioo (e_i + c * n) b`.
    have hi_miss : ∀ u ∈ Ioo ((Γ.guards i).endParam + (c : ℝ) * (n : ℝ)) b,
        poly.boundaryParam u ∉ (Γ.guards i).arc := by
      intro u hu hiu
      obtain ⟨d, hsd, hed⟩ := (mem_guard_arc_iff_exists_int hs (Γ.guards i) u).mp hiu
      rcases le_or_gt d c with hdc | hcd
      · have hle_c : (d : ℝ) * (n : ℝ) ≤ (c : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hdc) (Nat.cast_nonneg n)
        linarith [hu.1]
      · have hge_c1 : (c : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hcd)
        have hmul : ((c : ℝ) + 1) * (n : ℝ) ≤ (d : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hge_c1 (Nat.cast_nonneg n)
        linarith [hu.2, hb, ha₀_lt]
    -- Apply IH to `S.erase i` on `(e_i + c * n, b)`.
    have hcard' : (S.erase i).card = k := by
      rw [Finset.card_erase_of_mem hiS, hcard]; omega
    have hno' : ∀ j ∈ S.erase i, poly.boundaryParam a₀ ∉ (Γ.guards j).arc :=
      fun j hj => hno_a₀ j (Finset.mem_of_mem_erase hj)
    have hcov' : ∀ u ∈ Ioo ((Γ.guards i).endParam + (c : ℝ) * (n : ℝ)) b,
        ∃ j ∈ S.erase i, poly.boundaryParam u ∈ (Γ.guards j).arc := by
      intro u hu
      obtain ⟨j, hjS, hju⟩ := hcov u ⟨lt_of_le_of_lt hec hu.1, hu.2⟩
      have hji : j ≠ i := fun h => hi_miss u hu (h ▸ hju)
      exact ⟨j, Finset.mem_erase.mpr ⟨hji, hjS⟩, hju⟩
    have hrec := ih (S.erase i) hcard' hno' ((Γ.guards i).endParam + (c : ℝ) * (n : ℝ)) b
      (le_trans ha₀ hec) hb hcov'
    rw [Function.iterate_succ_apply]
    exact le_trans hrec (iter_farthestCCW_mono hs k hec_le)

/-- **Theorem 2 (`greedy-thr`, `main.tex:343-356`, approximation & optimality guarantee)**:
for any simple polygon `poly` and any starting boundary parameter `p₁ : ℝ`:
1. The greedy algorithm produces a valid contiguous guarding of size `greedyGuardCount poly p₁`, so
   `OPT ≤ greedyGuardCount poly p₁ ≤ OPT + 1`.
2. Moreover, if `poly.boundaryParam p₁` is covered by two distinct guards in some optimal solution,
   then `greedyGuardCount poly p₁ = OPT`. -/
theorem greedy_thr {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (p₁ : ℝ) :
    optGuardNumber poly ≤ greedyGuardCount poly p₁ ∧
      greedyGuardCount poly p₁ ≤ optGuardNumber poly + 1 ∧
      ((∃ (m : ℕ) (Γ : ContiguousGuarding poly m), Γ.IsOptimal ∧
          ∃ i j : Fin m, i ≠ j ∧
            poly.boundaryParam p₁ ∈ (Γ.guards i).arc ∧
            poly.boundaryParam p₁ ∈ (Γ.guards j).arc) →
        greedyGuardCount poly p₁ = optGuardNumber poly) := by
  have hge := optGuardNumber_le_greedyGuardCount hs p₁
  -- Unified bound for any guarding `Γ` of size `r`: if `T` guards in `Γ` cover `p₁`,
  -- then `greedyGuardCount poly p₁ ≤ r - T.card + 2` (when `¬ IsStarShaped poly`).
  have hbound_of_guarding : ∀ {r : ℕ} (Γ : ContiguousGuarding poly r) (T : Finset (Fin r)),
      (∀ i : Fin r, i ∈ T ↔ poly.boundaryParam p₁ ∈ (Γ.guards i).arc) →
      1 ≤ T.card → greedyGuardCount poly p₁ ≤ r - T.card + 2 := by
    intro r Γ T hTiff hTpos
    classical
    by_cases hstar : IsStarShaped poly
    · rw [(greedyGuardCount_eq_one_iff_isStarShaped hs p₁).mpr hstar]
      have hTr : T.card ≤ r := by
        simpa using Finset.card_le_univ T
      omega
    have hTne : T.Nonempty := Finset.card_pos.mp hTpos
    -- For each `i ∈ T`, choose `c i : ℤ` with `s_i + c_i * n ≤ p₁ ≤ e_i + c_i * n`.
    have hex_c : ∀ i : Fin r, i ∈ T →
        ∃ c : ℤ, (Γ.guards i).startParam + (c : ℝ) * (n : ℝ) ≤ p₁ ∧
          p₁ ≤ (Γ.guards i).endParam + (c : ℝ) * (n : ℝ) :=
      fun i hi => (mem_guard_arc_iff_exists_int hs (Γ.guards i) p₁).mp ((hTiff i).mp hi)
    let cOf : Fin r → ℤ := fun i =>
      if hi : i ∈ T then (hex_c i hi).choose else 0
    have hc_spec : ∀ i ∈ T,
        (Γ.guards i).startParam + (cOf i : ℝ) * (n : ℝ) ≤ p₁ ∧
        p₁ ≤ (Γ.guards i).endParam + (cOf i : ℝ) * (n : ℝ) := fun i hi => by
      simp only [cOf, hi, ↓reduceDIte]
      exact (hex_c i hi).choose_spec
    have he_le_p₂ : ∀ i ∈ T,
        (Γ.guards i).endParam + (cOf i : ℝ) * (n : ℝ) ≤ farthestCCWParam poly p₁ := by
      intro i hi
      obtain ⟨hs_le, hp_le⟩ := hc_spec i hi
      refine farthestCCWParam_ge_of_nonempty hp_le (by linarith [(Γ.guards i).span_le])
        ⟨(Γ.guards i).pos, mem_coveringRegion_iff.mpr ⟨(Γ.guards i).pos_mem, ?_⟩⟩
      intro x hx
      obtain ⟨t, ht, rfl⟩ := mem_boundaryArc_iff.mp hx
      have ht' : t - (cOf i : ℝ) * (n : ℝ) ∈ Icc (Γ.guards i).startParam (Γ.guards i).endParam :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hbp := boundaryParam_add_int_period poly (t - (cOf i : ℝ) * (n : ℝ)) (cOf i)
      rw [sub_add_cancel] at hbp
      rw [hbp]
      exact (Γ.guards i).covers _ ht'
    obtain ⟨i₀, hi₀T, hi₀_min⟩ :=
      T.exists_min_image (fun i => (Γ.guards i).startParam + (cOf i : ℝ) * (n : ℝ)) hTne
    set sMin : ℝ := (Γ.guards i₀).startParam + (cOf i₀ : ℝ) * (n : ℝ)
    have hsMin_le : sMin ≤ p₁ := (hc_spec i₀ hi₀T).1
    set p₂ : ℝ := farthestCCWParam poly p₁
    -- No guard `i ∈ T` covers any parameter `u ∈ Ioo p₂ (sMin + n)`.
    have hT_miss : ∀ i ∈ T, ∀ u ∈ Ioo p₂ (sMin + (n : ℝ)),
        poly.boundaryParam u ∉ (Γ.guards i).arc := by
      intro i hi u hu hiu
      obtain ⟨d, hsd, hed⟩ := (mem_guard_arc_iff_exists_int hs (Γ.guards i) u).mp hiu
      have hi_le := he_le_p₂ i hi
      have hsMin_le_i : sMin ≤ (Γ.guards i).startParam + (cOf i : ℝ) * (n : ℝ) := hi₀_min i hi
      rcases le_or_gt d (cOf i) with hdc | hcd
      · have hmul : (d : ℝ) * (n : ℝ) ≤ (cOf i : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hdc) (Nat.cast_nonneg n)
        linarith [hu.1]
      · have hge_c1 : (cOf i : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hcd)
        have hmul : ((cOf i : ℝ) + 1) * (n : ℝ) ≤ (d : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hge_c1 (Nat.cast_nonneg n)
        linarith [hu.2]
    -- Apply anchored greedy dominance to `S = Finset.univ \ T` on `(p₂, sMin + n)`.
    set S : Finset (Fin r) := Finset.univ \ T
    have hS_card : S.card = r - T.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hS_no_p₁ : ∀ i ∈ S, poly.boundaryParam p₁ ∉ (Γ.guards i).arc := by
      intro i hi
      have hnotT : i ∉ T := (Finset.mem_sdiff.mp hi).2
      exact fun hmem => hnotT ((hTiff i).mpr hmem)
    have hS_cov : ∀ u ∈ Ioo p₂ (sMin + (n : ℝ)),
        ∃ i ∈ S, poly.boundaryParam u ∈ (Γ.guards i).arc := by
      intro u hu
      obtain ⟨i, hi⟩ := Γ.covers_boundary _ (poly.boundaryParam_mem_boundary u)
      have hnotT : i ∉ T := fun hiT => hT_miss i hiT u hu hi
      exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnotT⟩, hi⟩
    have hdom : sMin + (n : ℝ) ≤ (farthestCCWParam poly)^[S.card] p₂ :=
      cover_Ioo_le_iter_farthestCCW hs Γ p₁ S.card S rfl hS_no_p₁ p₂ (sMin + (n : ℝ))
        (farthestCCWParam_gt p₁).le (by linarith) hS_cov
    -- Guard `i₀` covers `[sMin + n, p₁ + n]`, so one more greedy step reaches `p₁ + n ≥ p'₁ + n`.
    have hstep_last : p₁ + (n : ℝ) ≤ farthestCCWParam poly (sMin + (n : ℝ)) := by
      refine farthestCCWParam_ge_of_nonempty (by linarith)
        (by linarith [(hc_spec i₀ hi₀T).2, (Γ.guards i₀).span_le])
        ⟨(Γ.guards i₀).pos, mem_coveringRegion_iff.mpr ⟨(Γ.guards i₀).pos_mem, ?_⟩⟩
      intro x hx
      obtain ⟨t, ht, rfl⟩ := mem_boundaryArc_iff.mp hx
      have ht' : t - ((cOf i₀ + 1 : ℤ) : ℝ) * (n : ℝ) ∈
          Icc (Γ.guards i₀).startParam (Γ.guards i₀).endParam := by
        push_cast; exact ⟨by linarith [ht.1], by linarith [ht.2, (hc_spec i₀ hi₀T).2]⟩
      have hbp := boundaryParam_add_int_period poly
        (t - ((cOf i₀ + 1 : ℤ) : ℝ) * (n : ℝ)) (cOf i₀ + 1)
      rw [sub_add_cancel] at hbp
      rw [hbp]
      exact (Γ.guards i₀).covers _ ht'
    have hreach : greedySeq poly p₁ 0 + (n : ℝ) ≤ greedySeq poly p₁ (S.card + 2) := by
      have hp'₁_le : greedySeq poly p₁ 0 ≤ p₁ := greedySeq_zero_le hs p₁
      have hiter : greedySeq poly p₁ (S.card + 2) =
          farthestCCWParam poly ((farthestCCWParam poly)^[S.card] p₂) := by
        rw [greedySeq_succ_eq_iterate, Function.iterate_succ_apply', Function.iterate_succ_apply]
      rw [hiter]
      exact le_trans (by linarith) (le_trans hstep_last (farthestCCWParam_mono hs hdom))
    have hle := greedyGuardCount_le hs (by omega) hreach
    omega
  refine ⟨hge, ?_, ?_⟩
  · obtain ⟨Γ, hΓ⟩ := exists_optimal_guarding hs
    classical
    let T : Finset (Fin (optGuardNumber poly)) :=
      Finset.univ.filter fun i => poly.boundaryParam p₁ ∈ (Γ.guards i).arc
    have hTiff : ∀ i, i ∈ T ↔ poly.boundaryParam p₁ ∈ (Γ.guards i).arc := fun i => by
      simp [T]
    obtain ⟨i, hi⟩ := Γ.covers_boundary _ (poly.boundaryParam_mem_boundary p₁)
    have hTpos : 1 ≤ T.card :=
      Finset.one_le_card.mpr ⟨i, (hTiff i).mpr hi⟩
    have hTle : T.card ≤ optGuardNumber poly := by simpa using Finset.card_le_univ T
    have hle := hbound_of_guarding Γ T hTiff hTpos
    omega
  · rintro ⟨m, Γ, hopt, i, j, hij, hi, hj⟩
    rw [ContiguousGuarding.isOptimal_iff] at hopt
    classical
    let T : Finset (Fin m) :=
      Finset.univ.filter fun idx => poly.boundaryParam p₁ ∈ (Γ.guards idx).arc
    have hTiff : ∀ idx, idx ∈ T ↔ poly.boundaryParam p₁ ∈ (Γ.guards idx).arc := fun idx => by
      simp [T]
    have hiT : i ∈ T := (hTiff i).mpr hi
    have hjT : j ∈ T := (hTiff j).mpr hj
    have hTge2 : 2 ≤ T.card := by
      have hsub : ({i, j} : Finset (Fin m)) ⊆ T := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcard2 : ({i, j} : Finset (Fin m)).card = 2 := Finset.card_pair hij
      linarith [Finset.card_le_card hsub]
    have hTm : T.card ≤ m := by simpa using Finset.card_le_univ T
    have hle := hbound_of_guarding Γ T hTiff (by omega)
    omega

/-- **Corollary 1 (`optimal-cor`, `main.tex:358-361`, exactness guarantee)**:
if `p₁` is a boundary parameter whose point `poly.boundaryParam p₁` is covered by two distinct
guards in some optimal contiguous guarding, then the greedy algorithm starting from `p₁` returns an
optimal contiguous guarding. -/
theorem optimal_cor {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {p₁ : ℝ}
    (hcov2 : ∃ (m : ℕ) (Γ : ContiguousGuarding poly m), Γ.IsOptimal ∧
      ∃ i j : Fin m, i ≠ j ∧
        poly.boundaryParam p₁ ∈ (Γ.guards i).arc ∧
        poly.boundaryParam p₁ ∈ (Γ.guards j).arc) :
    (greedyGuarding hs p₁).IsOptimal :=
  ContiguousGuarding.isOptimal_iff.mpr ((greedy_thr hs p₁).2.2 hcov2)

end Papers.arxiv_2412_15053
