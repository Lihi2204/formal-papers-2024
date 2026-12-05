module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús F. Espinoza, Cynthia G. Esquer-Pérez,
   "Intersection properties of finite disk collections", arXiv:2401.05661,
   https://arxiv.org/abs/2401.05661. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05661.Defs
public import Papers.arxiv_2401_05661.SphereSystems
public import Papers.arxiv_2401_05661.RipsCech

import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimal Axis-Aligned Bounding Box (AABB), Helly Theorem, and Algorithm 3 (Section 4)

Formalization of the general theory in Section 4 (`main.tex:599-864`)
of "Intersection properties of finite disk collections" (`arXiv:2401.05661`):

- **Definition 12 characterizations** (`main.tex:603-613`, `DiskSystem.aabb_eq_empty_of_not_isCech`,
  `DiskSystem.aabb_eq_prod_inf_sup`, `DiskSystem.aabb_eq_prod_frontier_inf_sup`):
  `AABB(M) = ∏_{k=1}^d [inf π_k(∂D), sup π_k(∂D)]` when `D = ⋂ D_i` is nonempty, and `∅` otherwise.
- **Subsection 4.1** (`main.tex:619-652`): Equation (6) and its `sup` companion
  (`twoDisk_inf_coord_eq`, `twoDisk_sup_coord_eq`).
- **Subsection 4.2** (`main.tex:710-791`):
  - **Theorem 15** (`Helly`, `main.tex:717-747`, `DiskSystem.aabb_helly_eq`): Helly's theorem for
    minimal AABBs, `AABB(M) = ⋂_{j=1}^{d+1} AABB(M(j))` (generalized to arbitrary `(d + 1)`-disk
    systems in `ℝ^d`).
  - **Lemma 16** (`main.tex:749-760`, `DiskSystem.aabb_omitDisk_inverted`): when `D = ∅` and every
    `AABB(M(j)) ≠ ∅`, every coordinate interval of `⋂ AABB(M(j))` is strictly inverted.
  - Singleton AABB characterization of `D = {p}` and the Čech scale (`main.tex:790`).
- **Subsection 4.3** (`Section:algorithm.AABB`, `main.tex:792-864`):
  - **Algorithm 3 (`AABB.minimal`)** (`DiskSystem.aabbMinimalAlgo`) and correctness theorem
    `DiskSystem.aabbMinimalAlgo_eq_aabb`.

Concrete Examples 13 and 14, the 3-disk formula counterexample, and intended-domain joint
non-vacuity witnesses live in `Examples.lean`.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_05661

namespace DiskSystem

variable {d m : ℕ}

/-! ### Definition 12 characterizations (`main.tex:603-613`) -/

/-- If `M` is not a Čech system (`⋂ D_i = ∅`), then `AABB(M) = ∅`. -/
theorem aabb_eq_empty_of_not_isCech (M : DiskSystem d m) (h : ¬ M.IsCechSystem) :
    M.aabb = ∅ := by
  rw [isCechSystem_iff, Set.not_nonempty_iff_eq_empty] at h
  by_cases hd : d = 0
  · subst hd
    exfalso
    have hne : M.intersection.Nonempty := by
      refine ⟨0, ?_⟩
      rw [mem_intersection_iff]
      intro i
      have hc : (0 : Euc 0) = M.center i := Subsingleton.elim _ _
      rw [hc, dist_self]
      exact (M.radius_pos i).le
    exact hne.ne_empty h
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    let B : Set (Euc d) := boxOfBounds (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ))
    have hB_empty : B = ∅ := by
      ext x
      simp only [B, mem_boxOfBounds_iff, Set.mem_empty_iff_false, iff_false, not_forall]
      refine ⟨⟨0, hd_pos⟩, ?_⟩
      intro hle
      linarith
    have hsub : M.aabb ⊆ B := M.aabb_subset_of_isAABB (isAABB_boxOfBounds _ _) (by simp [h])
    rw [hB_empty, Set.subset_empty_iff] at hsub
    exact hsub

/-- `AABB(M)` is nonempty iff `M` is a Čech system. -/
theorem aabb_nonempty_iff_isCech (M : DiskSystem d m) :
    M.aabb.Nonempty ↔ M.IsCechSystem := by
  constructor
  · intro hne
    by_contra hnot
    exact hne.ne_empty (M.aabb_eq_empty_of_not_isCech hnot)
  · intro hcech
    exact ((M.isCechSystem_iff).mp hcech).mono M.intersection_subset_aabb

/-- Lower boundedness of coordinate projections on `M.intersection`. -/
theorem bddBelow_coord_image (M : DiskSystem d m) (hm : 0 < m) (k : Fin d) :
    BddBelow ((fun y : Euc d ↦ y k) '' M.intersection) := by
  have hcomp : IsCompact ((fun y : Euc d ↦ y k) '' M.intersection) :=
    (M.isCompact_intersection hm).image (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k)
  exact hcomp.bddBelow

/-- Upper boundedness of coordinate projections on `M.intersection`. -/
theorem bddAbove_coord_image (M : DiskSystem d m) (hm : 0 < m) (k : Fin d) :
    BddAbove ((fun y : Euc d ↦ y k) '' M.intersection) := by
  have hcomp : IsCompact ((fun y : Euc d ↦ y k) '' M.intersection) :=
    (M.isCompact_intersection hm).image (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k)
  exact hcomp.bddAbove

/-- When `M` is a Čech system (`0 < m`), `AABB(M)` equals the Cartesian product of
`[inf π_k(D), sup π_k(D)]`. -/
theorem aabb_eq_prod_inf_sup (M : DiskSystem d m) (hm : 0 < m) (hcech : M.IsCechSystem) :
    M.aabb =
      boxOfBounds
        (fun k : Fin d ↦ sInf ((fun y : Euc d ↦ y k) '' M.intersection))
        (fun k : Fin d ↦ sSup ((fun y : Euc d ↦ y k) '' M.intersection)) := by
  have hne : M.intersection.Nonempty := (M.isCechSystem_iff).mp hcech
  ext x
  constructor
  · intro hx
    have hsub : M.intersection ⊆
        boxOfBounds
          (fun k : Fin d ↦ sInf ((fun y : Euc d ↦ y k) '' M.intersection))
          (fun k : Fin d ↦ sSup ((fun y : Euc d ↦ y k) '' M.intersection)) := by
      intro y hy
      rw [mem_boxOfBounds_iff]
      intro k
      exact ⟨csInf_le (M.bddBelow_coord_image hm k) ⟨y, hy, rfl⟩,
        le_csSup (M.bddAbove_coord_image hm k) ⟨y, hy, rfl⟩⟩
    exact M.aabb_subset_of_isAABB (isAABB_boxOfBounds _ _) hsub hx
  · intro hx
    rw [mem_boxOfBounds_iff] at hx
    have hx_aabb : ∀ B : Set (Euc d), IsAABB B → M.intersection ⊆ B → x ∈ B := by
      intro B hB hsub
      obtain ⟨a, b, rfl⟩ := (isAABB_iff B).mp hB
      intro k
      have himg_ne : ((fun y : Euc d ↦ y k) '' M.intersection).Nonempty := hne.image _
      have ha : a k ≤ sInf ((fun y : Euc d ↦ y k) '' M.intersection) := by
        refine le_csInf himg_ne ?_
        rintro _ ⟨y, hy, rfl⟩
        exact (hsub hy k).1
      have hb : sSup ((fun y : Euc d ↦ y k) '' M.intersection) ≤ b k := by
        refine csSup_le himg_ne ?_
        rintro _ ⟨y, hy, rfl⟩
        exact (hsub hy k).2
      exact ⟨ha.trans (hx k).1, (hx k).2.trans hb⟩
    exact (M.mem_aabb_iff x).mpr hx_aabb

/-- Membership in `AABB(M)` verified from per-coordinate lower and upper witness points in
`M.intersection`. -/
theorem mem_aabb_of_coord_witnesses (M : DiskSystem d m) (hm : 0 < m)
    {x : Euc d} (hlow : ∀ k : Fin d, ∃ y ∈ M.intersection, y k ≤ x k)
    (hhigh : ∀ k : Fin d, ∃ z ∈ M.intersection, x k ≤ z k) :
    x ∈ M.aabb := by
  by_cases hd : d = 0
  · subst hd
    have hx_mem : x ∈ M.intersection := by
      rw [DiskSystem.mem_intersection_iff]
      intro i
      have hc : x = M.center i := Subsingleton.elim _ _
      rw [hc, dist_self]
      exact (M.radius_pos i).le
    exact M.intersection_subset_aabb hx_mem
  · obtain ⟨y₀, hy₀, _⟩ := hlow ⟨0, Nat.pos_of_ne_zero hd⟩
    have hcech : M.IsCechSystem := (M.isCechSystem_iff).mpr ⟨y₀, hy₀⟩
    rw [M.aabb_eq_prod_inf_sup hm hcech, mem_boxOfBounds_iff]
    intro k
    obtain ⟨y, hy, hyx⟩ := hlow k
    obtain ⟨z, hz, hxz⟩ := hhigh k
    exact ⟨(csInf_le (M.bddBelow_coord_image hm k) ⟨y, hy, rfl⟩).trans hyx,
      hxz.trans (le_csSup (M.bddAbove_coord_image hm k) ⟨z, hz, rfl⟩)⟩

/-- Every coordinate minimum on `D = ⋂ D_i` is attained on `∂D`, so
`inf π_k(∂D) = inf π_k(D)` (`main.tex:612`). -/
theorem sInf_coord_frontier_eq (M : DiskSystem d m) (hm : 0 < m)
    (hcech : M.IsCechSystem) (k : Fin d) :
    sInf ((fun y : Euc d ↦ y k) '' frontier M.intersection) =
      sInf ((fun y : Euc d ↦ y k) '' M.intersection) := by
  have hne : M.intersection.Nonempty := (M.isCechSystem_iff).mp hcech
  have hcomp : IsCompact M.intersection := M.isCompact_intersection hm
  have hcont : ContinuousOn (fun y : Euc d ↦ y k) M.intersection :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).continuousOn
  obtain ⟨p, hp_mem, hp_min⟩ := hcomp.exists_isMinOn hne hcont
  have hp_front : p ∈ frontier M.intersection := by
    rw [M.isClosed_intersection.frontier_eq]
    refine ⟨hp_mem, fun hp_int ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
    let p' : Euc d := p - (ε / 2) • stdBasis d k
    have hp'_ball : p' ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : p' - p = -(ε / 2) • stdBasis d k := by dsimp [p']; module
      rw [this, norm_smul, norm_stdBasis, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (half_pos hε)]
      linarith
    have hp'_mem : p' ∈ M.intersection := interior_subset (hball hp'_ball)
    have hle : p k ≤ p' k := hp_min hp'_mem
    have hcoord : p' k = p k - ε / 2 := by simp [p']
    linarith
  have hfront_sub : frontier M.intersection ⊆ M.intersection :=
    M.isClosed_intersection.frontier_subset
  refine le_antisymm ?_ ?_
  · have hp_eq : p k = sInf ((fun y : Euc d ↦ y k) '' M.intersection) := by
      refine le_antisymm ?_ (csInf_le (M.bddBelow_coord_image hm k) ⟨p, hp_mem, rfl⟩)
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hp_min hy
    rw [← hp_eq]
    exact csInf_le ((M.bddBelow_coord_image hm k).mono (Set.image_mono hfront_sub))
      ⟨p, hp_front, rfl⟩
  · exact csInf_le_csInf (M.bddBelow_coord_image hm k) ⟨p k, p, hp_front, rfl⟩
      (Set.image_mono hfront_sub)

/-- Every coordinate maximum on `D = ⋂ D_i` is attained on `∂D`, so
`sup π_k(∂D) = sup π_k(D)` (`main.tex:612`). -/
theorem sSup_coord_frontier_eq (M : DiskSystem d m) (hm : 0 < m)
    (hcech : M.IsCechSystem) (k : Fin d) :
    sSup ((fun y : Euc d ↦ y k) '' frontier M.intersection) =
      sSup ((fun y : Euc d ↦ y k) '' M.intersection) := by
  have hne : M.intersection.Nonempty := (M.isCechSystem_iff).mp hcech
  have hcomp : IsCompact M.intersection := M.isCompact_intersection hm
  have hcont : ContinuousOn (fun y : Euc d ↦ y k) M.intersection :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).continuousOn
  obtain ⟨p, hp_mem, hp_max⟩ := hcomp.exists_isMaxOn hne hcont
  have hp_front : p ∈ frontier M.intersection := by
    rw [M.isClosed_intersection.frontier_eq]
    refine ⟨hp_mem, fun hp_int ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
    let p' : Euc d := p + (ε / 2) • stdBasis d k
    have hp'_ball : p' ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : p' - p = (ε / 2) • stdBasis d k := by dsimp [p']; module
      rw [this, norm_smul, norm_stdBasis, mul_one, Real.norm_of_nonneg (half_pos hε).le]
      linarith
    have hp'_mem : p' ∈ M.intersection := interior_subset (hball hp'_ball)
    have hle : p' k ≤ p k := hp_max hp'_mem
    have hcoord : p' k = p k + ε / 2 := by simp [p']
    linarith
  have hfront_sub : frontier M.intersection ⊆ M.intersection :=
    M.isClosed_intersection.frontier_subset
  refine le_antisymm ?_ ?_
  · exact csSup_le_csSup (M.bddAbove_coord_image hm k) ⟨p k, p, hp_front, rfl⟩
      (Set.image_mono hfront_sub)
  · have hp_eq : p k = sSup ((fun y : Euc d ↦ y k) '' M.intersection) := by
      refine le_antisymm (le_csSup (M.bddAbove_coord_image hm k) ⟨p, hp_mem, rfl⟩) ?_
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hp_max hy
    rw [← hp_eq]
    exact le_csSup ((M.bddAbove_coord_image hm k).mono (Set.image_mono hfront_sub))
      ⟨p, hp_front, rfl⟩

/-- **Boundary-projection formula for `AABB(M)`** (`main.tex:612`):
`AABB(M) = ∏_{k=1}^d [inf π_k(∂D), sup π_k(∂D)]` whenever `M` is a Čech system (`0 < m`). -/
theorem aabb_eq_prod_frontier_inf_sup (M : DiskSystem d m) (hm : 0 < m)
    (hcech : M.IsCechSystem) :
    M.aabb =
      boxOfBounds
        (fun k : Fin d ↦ sInf ((fun y : Euc d ↦ y k) '' frontier M.intersection))
        (fun k : Fin d ↦ sSup ((fun y : Euc d ↦ y k) '' frontier M.intersection)) := by
  rw [M.aabb_eq_prod_inf_sup hm hcech]
  congr 1 <;> ext k
  · exact (M.sInf_coord_frontier_eq hm hcech k).symm
  · exact (M.sSup_coord_frontier_eq hm hcech k).symm

/-- `AABB(M) = {p}` iff `⋂ D_i = {p}` (`main.tex:790`). -/
theorem aabb_eq_singleton_iff_intersection_eq_singleton (M : DiskSystem d m) (p : Euc d) :
    M.aabb = {p} ↔ M.intersection = {p} := by
  constructor
  · intro haabb
    have hne : M.intersection.Nonempty :=
      (M.isCechSystem_iff).mp ((M.aabb_nonempty_iff_isCech).mp (by rw [haabb]; simp))
    have hsub : M.intersection ⊆ {p} := haabb ▸ M.intersection_subset_aabb
    ext x
    constructor
    · exact fun hx ↦ hsub hx
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      obtain ⟨y, hy⟩ := hne
      have hyp : y = p := Set.mem_singleton_iff.mp (hsub hy)
      rwa [hx, ← hyp]
  · intro hinter
    have hbox_eq : boxOfBounds (fun k ↦ p k) (fun k ↦ p k) = {p} := by
      ext x
      simp only [mem_boxOfBounds_iff, Set.mem_singleton_iff]
      constructor
      · intro h
        ext k
        exact le_antisymm (h k).2 (h k).1
      · rintro rfl k
        exact ⟨le_rfl, le_rfl⟩
    have hsub1 : M.aabb ⊆ {p} := by
      rw [← hbox_eq]
      exact M.aabb_subset_of_isAABB (isAABB_boxOfBounds _ _) (by rw [hinter, hbox_eq])
    have hsub2 : {p} ⊆ M.aabb := by
      rw [← hinter]
      exact M.intersection_subset_aabb
    exact Set.Subset.antisymm hsub1 hsub2

/-- At the Čech scale `μ_M > 0`, the minimal AABB of `M_{μ_M}` is a unique singleton
(`main.tex:790`). -/
theorem aabb_cechScale_singleton (M : DiskSystem d m) (hm : 0 < m) (hpos : 0 < M.cechScale) :
    ∃! p : Euc d, (M.rescale M.cechScale hpos).aabb = {p} := by
  obtain ⟨p, hp_mem, hp_uniq⟩ := M.cechScale_intersection_unique hm
  have hinter : (M.rescale M.cechScale hpos).intersection = {p} := by
    rw [M.rescale_intersection hpos]
    ext x
    exact ⟨fun hx ↦ hp_uniq x hx, fun hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hp_mem⟩
  refine ⟨p, ((M.rescale M.cechScale hpos).aabb_eq_singleton_iff_intersection_eq_singleton p).mpr
    hinter, ?_⟩
  intro q hq
  have hq' := ((M.rescale M.cechScale hpos).aabb_eq_singleton_iff_intersection_eq_singleton q).mp hq
  rw [hinter] at hq'
  exact Set.singleton_eq_singleton_iff.mp hq'.symm

end DiskSystem

/-! ### Subsection 4.1: Two-disk AABB formula (6) (`main.tex:619-652`) -/

private lemma sphere_south_pole_unique {d : ℕ} (c : Euc d) {r : ℝ} (hr : 0 < r) (q : Fin d)
    {p : Euc d} (hp : IsSouthPole q (Metric.sphere c r) p) :
    p = c - r • stdBasis d q := by
  obtain ⟨hp_mem, hp_min⟩ := (isSouthPole_iff _ _ _).mp hp
  have hsp : c - r • stdBasis d q ∈ Metric.sphere c r := by
    rw [Metric.mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hr.le, norm_stdBasis, mul_one]
  have hle : p q ≤ c q - r := by
    have := hp_min _ hsp
    simpa using this
  have hdist : ‖p - c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hp_mem
  have hsum : ∑ i : Fin d, (p i - c i) ^ 2 = r ^ 2 := by
    have hsq := EuclideanSpace.norm_sq_eq (p - c)
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at hsq
    rw [← hsq, hdist]
  have hq_ge : r ^ 2 ≤ (p q - c q) ^ 2 := by nlinarith
  have hq_le : (p q - c q) ^ 2 ≤ ∑ i : Fin d, (p i - c i) ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (p i - c i)) (Finset.mem_univ q)
  have hq_sq : (p q - c q) ^ 2 = r ^ 2 := le_antisymm (hq_le.trans hsum.le) hq_ge
  have hq_eq : p q = c q - r := by nlinarith
  have hother : ∀ i : Fin d, i ≠ q → p i = c i := by
    intro i hi
    have hpair : (p i - c i) ^ 2 + (p q - c q) ^ 2 ≤ ∑ j : Fin d, (p j - c j) ^ 2 := by
      have hsub : ({i, q} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ ↦ sq_nonneg (p j - c j))
      rwa [Finset.sum_pair hi] at h2
    have h0 : (p i - c i) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    linarith [sq_eq_zero_iff.mp h0]
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, stdBasis_apply, smul_eq_mul]
  split_ifs with hi
  · subst hi; linarith
  · rw [mul_zero, sub_zero]; exact hother i hi

private lemma sphere_north_pole_unique {d : ℕ} (c : Euc d) {r : ℝ} (hr : 0 < r) (q : Fin d)
    {p : Euc d} (hp : IsNorthPole q (Metric.sphere c r) p) :
    p = c + r • stdBasis d q := by
  obtain ⟨hp_mem, hp_max⟩ := (isNorthPole_iff _ _ _).mp hp
  have hsp : c + r • stdBasis d q ∈ Metric.sphere c r := by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le, norm_stdBasis, mul_one]
  have hge : c q + r ≤ p q := by
    have := hp_max _ hsp
    simpa using this
  have hdist : ‖p - c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hp_mem
  have hsum : ∑ i : Fin d, (p i - c i) ^ 2 = r ^ 2 := by
    have hsq := EuclideanSpace.norm_sq_eq (p - c)
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at hsq
    rw [← hsq, hdist]
  have hq_ge : r ^ 2 ≤ (p q - c q) ^ 2 := by nlinarith
  have hq_le : (p q - c q) ^ 2 ≤ ∑ i : Fin d, (p i - c i) ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (p i - c i)) (Finset.mem_univ q)
  have hq_sq : (p q - c q) ^ 2 = r ^ 2 := le_antisymm (hq_le.trans hsum.le) hq_ge
  have hq_eq : p q = c q + r := by nlinarith
  have hother : ∀ i : Fin d, i ≠ q → p i = c i := by
    intro i hi
    have hpair : (p i - c i) ^ 2 + (p q - c q) ^ 2 ≤ ∑ j : Fin d, (p j - c j) ^ 2 := by
      have hsub : ({i, q} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ ↦ sq_nonneg (p j - c j))
      rwa [Finset.sum_pair hi] at h2
    have h0 : (p i - c i) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    linarith [sq_eq_zero_iff.mp h0]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, stdBasis_apply, smul_eq_mul]
  split_ifs with hi
  · subst hi; linarith
  · rw [mul_zero, add_zero]; exact hother i hi

/-- **Equation (6) (`two_disks_intersection`, `main.tex:624-629`)**: exact coordinate lower bound
`inf π_q(∂(D₁ ∩ D₂))` of the minimal AABB of two intersecting disks. -/
theorem twoDisk_inf_coord_eq {d : ℕ} (c₁ c₂ : Euc d) (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hne : (Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂).Nonempty) (q : Fin d) :
    sInf ((fun y : Euc d ↦ y q) '' frontier (Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂)) =
      by
        classical
        exact if c₁ - r₁ • stdBasis d q ∈ Metric.closedBall c₂ r₂ then
          (c₁ - r₁ • stdBasis d q) q
        else if c₂ - r₂ • stdBasis d q ∈ Metric.closedBall c₁ r₁ then
          (c₂ - r₂ • stdBasis d q) q
        else
          sInf ((fun y : Euc d ↦ y q) '' (Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂)) := by
  classical
  let M := DiskSystem.ofTwo c₁ c₂ r₁ r₂ hr₁ hr₂
  have hinter : M.intersection = Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂ :=
    DiskSystem.ofTwo_intersection c₁ c₂ r₁ r₂ hr₁ hr₂
  have hcech : M.IsCechSystem := (M.isCechSystem_iff).mpr (hinter ▸ hne)
  rw [← hinter, M.sInf_coord_frontier_eq (by decide) hcech q]
  have hcoord_ge : ∀ (c : Euc d) (r : ℝ) (y : Euc d),
      y ∈ Metric.closedBall c r → (c - r • stdBasis d q) q ≤ y q := by
    intro c r y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hle : |y q - c q| ≤ ‖y - c‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y - c) q
    have h1 := (abs_le.mp (hle.trans hy)).1
    simp only [PiLp.sub_apply, PiLp.smul_apply, stdBasis_apply, ↓reduceIte, smul_eq_mul, mul_one]
    linarith
  split_ifs with h1 h2
  · have hmem : c₁ - r₁ • stdBasis d q ∈ M.intersection := by
      rw [hinter]
      refine ⟨?_, h1⟩
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hr₁.le, norm_stdBasis, mul_one]
    refine le_antisymm (csInf_le (M.bddBelow_coord_image (by decide) q) ⟨_, hmem, rfl⟩) ?_
    refine le_csInf ((hinter ▸ hne).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hcoord_ge c₁ r₁ y ((hinter ▸ hy).1)
  · have hmem : c₂ - r₂ • stdBasis d q ∈ M.intersection := by
      rw [hinter]
      refine ⟨h2, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hr₂.le, norm_stdBasis, mul_one]
    refine le_antisymm (csInf_le (M.bddBelow_coord_image (by decide) q) ⟨_, hmem, rfl⟩) ?_
    refine le_csInf ((hinter ▸ hne).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hcoord_ge c₂ r₂ y ((hinter ▸ hy).2)
  · have hcomp : IsCompact M.intersection := M.isCompact_intersection (by decide)
    have hcont : ContinuousOn (fun y : Euc d ↦ y q) M.intersection :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) q).continuousOn
    obtain ⟨p, hp_mem, hp_min⟩ := hcomp.exists_isMinOn (hinter ▸ hne) hcont
    obtain ⟨J, _, hJ_ne, _, _, hsp⟩ := M.extreme_min_isSouthPole q hp_mem fun y hy ↦ hp_min hy
    have hJ_univ : J = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true]
      by_contra hnot
      have hsingle : ∀ a b : Fin 2, a ≠ b → J = {a} → False := by
        intro a b _ hJa
        have hS_eq : M.subSphereIntersection J = Metric.sphere (M.center a) (M.radius a) := by
          rw [hJa]
          ext y
          simp [DiskSystem.mem_subSphereIntersection_iff, M.sphere_eq_metricSphere]
        rw [hS_eq] at hsp
        have hp_eq := sphere_south_pole_unique (M.center a) (M.radius_pos a) q hsp
        fin_cases a
        · have hmem2 : c₁ - r₁ • stdBasis d q ∈ Metric.closedBall c₂ r₂ := by
            have := (hinter ▸ hp_mem).2
            simpa [M, hp_eq] using this
          exact h1 hmem2
        · have hmem1 : c₂ - r₂ • stdBasis d q ∈ Metric.closedBall c₁ r₁ := by
            have := (hinter ▸ hp_mem).1
            simpa [M, hp_eq] using this
          exact h2 hmem1
      fin_cases i
      · have h1J : (1 : Fin 2) ∈ J := by
          obtain ⟨j, hj⟩ := hJ_ne
          fin_cases j
          · exact absurd hj hnot
          · exact hj
        have hJ_eq : J = {1} := by
          ext j
          fin_cases j
          · simpa using hnot
          · simp [h1J]
        exact hsingle 1 0 (by decide) hJ_eq
      · have h0J : (0 : Fin 2) ∈ J := by
          obtain ⟨j, hj⟩ := hJ_ne
          fin_cases j
          · exact hj
          · exact absurd hj hnot
        have hJ_eq : J = {0} := by
          ext j
          fin_cases j
          · simp [h0J]
          · simpa using hnot
        exact hsingle 0 1 (by decide) hJ_eq
    have hS_eq : M.subSphereIntersection J = Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂ := by
      rw [hJ_univ]
      have : M.subSphereIntersection Finset.univ = M.sphereIntersection := by
        ext y
        simp [DiskSystem.mem_subSphereIntersection_iff, DiskSystem.mem_sphereIntersection_iff]
      rw [this]
      exact DiskSystem.ofTwo_sphereIntersection c₁ c₂ r₁ r₂ hr₁ hr₂
    rw [hS_eq] at hsp
    obtain ⟨hp_sp, hp_sp_min⟩ := (isSouthPole_iff _ _ _).mp hsp
    have hp_val1 : sInf ((fun y : Euc d ↦ y q) '' M.intersection) = p q := by
      refine le_antisymm (csInf_le (M.bddBelow_coord_image (by decide) q) ⟨p, hp_mem, rfl⟩) ?_
      refine le_csInf ((hinter ▸ hne).image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hp_min hy
    have hsp_sub : Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂ ⊆ M.intersection := by
      rw [hinter]
      exact Set.inter_subset_inter Metric.sphere_subset_closedBall Metric.sphere_subset_closedBall
    have hp_val2 : sInf ((fun y : Euc d ↦ y q) '' (Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂)) =
        p q := by
      refine le_antisymm
        (csInf_le ((M.bddBelow_coord_image (by decide) q).mono (Set.image_mono hsp_sub))
          ⟨p, hp_sp, rfl⟩) ?_
      refine le_csInf ⟨p q, p, hp_sp, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hp_sp_min y hy
    rw [hp_val1, hp_val2]

/-- **Upper-bound companion to Equation (6)** (`main.tex:631-637`): exact coordinate upper bound
`sup π_q(∂(D₁ ∩ D₂))` of the minimal AABB of two intersecting disks. -/
theorem twoDisk_sup_coord_eq {d : ℕ} (c₁ c₂ : Euc d) (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hne : (Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂).Nonempty) (q : Fin d) :
    sSup ((fun y : Euc d ↦ y q) '' frontier (Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂)) =
      by
        classical
        exact if c₁ + r₁ • stdBasis d q ∈ Metric.closedBall c₂ r₂ then
          (c₁ + r₁ • stdBasis d q) q
        else if c₂ + r₂ • stdBasis d q ∈ Metric.closedBall c₁ r₁ then
          (c₂ + r₂ • stdBasis d q) q
        else
          sSup ((fun y : Euc d ↦ y q) '' (Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂)) := by
  classical
  let M := DiskSystem.ofTwo c₁ c₂ r₁ r₂ hr₁ hr₂
  have hinter : M.intersection = Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂ :=
    DiskSystem.ofTwo_intersection c₁ c₂ r₁ r₂ hr₁ hr₂
  have hcech : M.IsCechSystem := (M.isCechSystem_iff).mpr (hinter ▸ hne)
  rw [← hinter, M.sSup_coord_frontier_eq (by decide) hcech q]
  have hcoord_le : ∀ (c : Euc d) (r : ℝ) (y : Euc d),
      y ∈ Metric.closedBall c r → y q ≤ (c + r • stdBasis d q) q := by
    intro c r y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hle : |y q - c q| ≤ ‖y - c‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y - c) q
    have h2 := (abs_le.mp (hle.trans hy)).2
    simp only [PiLp.add_apply, PiLp.smul_apply, stdBasis_apply, ↓reduceIte, smul_eq_mul, mul_one]
    linarith
  split_ifs with h1 h2
  · have hmem : c₁ + r₁ • stdBasis d q ∈ M.intersection := by
      rw [hinter]
      refine ⟨?_, h1⟩
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr₁.le, norm_stdBasis, mul_one]
    refine le_antisymm ?_ (le_csSup (M.bddAbove_coord_image (by decide) q) ⟨_, hmem, rfl⟩)
    refine csSup_le ((hinter ▸ hne).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hcoord_le c₁ r₁ y ((hinter ▸ hy).1)
  · have hmem : c₂ + r₂ • stdBasis d q ∈ M.intersection := by
      rw [hinter]
      refine ⟨h2, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr₂.le, norm_stdBasis, mul_one]
    refine le_antisymm ?_ (le_csSup (M.bddAbove_coord_image (by decide) q) ⟨_, hmem, rfl⟩)
    refine csSup_le ((hinter ▸ hne).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hcoord_le c₂ r₂ y ((hinter ▸ hy).2)
  · have hcomp : IsCompact M.intersection := M.isCompact_intersection (by decide)
    have hcont : ContinuousOn (fun y : Euc d ↦ y q) M.intersection :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) q).continuousOn
    obtain ⟨p, hp_mem, hp_max⟩ := hcomp.exists_isMaxOn (hinter ▸ hne) hcont
    obtain ⟨J, _, hJ_ne, _, _, hnp⟩ := M.extreme_max_isNorthPole q hp_mem fun y hy ↦ hp_max hy
    have hJ_univ : J = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true]
      by_contra hnot
      have hsingle : ∀ a b : Fin 2, a ≠ b → J = {a} → False := by
        intro a b _ hJa
        have hS_eq : M.subSphereIntersection J = Metric.sphere (M.center a) (M.radius a) := by
          rw [hJa]
          ext y
          simp [DiskSystem.mem_subSphereIntersection_iff, M.sphere_eq_metricSphere]
        rw [hS_eq] at hnp
        have hp_eq := sphere_north_pole_unique (M.center a) (M.radius_pos a) q hnp
        fin_cases a
        · have hmem2 : c₁ + r₁ • stdBasis d q ∈ Metric.closedBall c₂ r₂ := by
            have := (hinter ▸ hp_mem).2
            simpa [M, hp_eq] using this
          exact h1 hmem2
        · have hmem1 : c₂ + r₂ • stdBasis d q ∈ Metric.closedBall c₁ r₁ := by
            have := (hinter ▸ hp_mem).1
            simpa [M, hp_eq] using this
          exact h2 hmem1
      fin_cases i
      · have h1J : (1 : Fin 2) ∈ J := by
          obtain ⟨j, hj⟩ := hJ_ne
          fin_cases j
          · exact absurd hj hnot
          · exact hj
        have hJ_eq : J = {1} := by
          ext j
          fin_cases j
          · simpa using hnot
          · simp [h1J]
        exact hsingle 1 0 (by decide) hJ_eq
      · have h0J : (0 : Fin 2) ∈ J := by
          obtain ⟨j, hj⟩ := hJ_ne
          fin_cases j
          · exact hj
          · exact absurd hj hnot
        have hJ_eq : J = {0} := by
          ext j
          fin_cases j
          · simp [h0J]
          · simpa using hnot
        exact hsingle 0 1 (by decide) hJ_eq
    have hS_eq : M.subSphereIntersection J = Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂ := by
      rw [hJ_univ]
      have : M.subSphereIntersection Finset.univ = M.sphereIntersection := by
        ext y
        simp [DiskSystem.mem_subSphereIntersection_iff, DiskSystem.mem_sphereIntersection_iff]
      rw [this]
      exact DiskSystem.ofTwo_sphereIntersection c₁ c₂ r₁ r₂ hr₁ hr₂
    rw [hS_eq] at hnp
    obtain ⟨hp_sp, hp_sp_max⟩ := (isNorthPole_iff _ _ _).mp hnp
    have hp_val1 : sSup ((fun y : Euc d ↦ y q) '' M.intersection) = p q := by
      refine le_antisymm ?_ (le_csSup (M.bddAbove_coord_image (by decide) q) ⟨p, hp_mem, rfl⟩)
      refine csSup_le ((hinter ▸ hne).image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hp_max hy
    have hsp_sub : Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂ ⊆ M.intersection := by
      rw [hinter]
      exact Set.inter_subset_inter Metric.sphere_subset_closedBall Metric.sphere_subset_closedBall
    have hp_val2 : sSup ((fun y : Euc d ↦ y q) '' (Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂)) =
        p q := by
      refine le_antisymm ?_
        (le_csSup ((M.bddAbove_coord_image (by decide) q).mono (Set.image_mono hsp_sub))
          ⟨p, hp_sp, rfl⟩)
      refine csSup_le ⟨p q, p, hp_sp, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hp_sp_max y hy
    rw [hp_val1, hp_val2]

/-! ### Subsection 4.2: Helly's theorem for minimal AABBs (Theorem 15 & Lemma 16) -/

namespace DiskSystem

private lemma helly_hyperplane {d : ℕ} (M : DiskSystem d (d + 1)) (q : Fin d) (val : ℝ)
    (hsub : ∀ j : Fin (d + 1), ∃ y ∈ (M.omitDisk j).intersection, y q = val) :
    ∃ x ∈ M.intersection, x q = val := by
  let H₀ : Submodule ℝ (Euc d) := (ℝ ∙ stdBasis d q)ᗮ
  have hmem_H₀ : ∀ v : Euc d, v ∈ H₀ ↔ v q = 0 := by
    intro v
    simp only [H₀, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_stdBasis_left]
  have hd_pos : 0 < d := Fin.pos q
  have hdim_H₀ : Module.finrank ℝ H₀ = d - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ stdBasis d q)
    have h1 : Module.finrank ℝ (ℝ ∙ stdBasis d q) = 1 := by
      refine finrank_span_singleton ?_
      intro h0
      have := congrArg (fun v : Euc d ↦ v q) h0
      simp at this
    rw [h1, finrank_euclideanSpace_fin] at hsum
    change 1 + Module.finrank ℝ H₀ = d at hsum
    omega
  let F : Fin (d + 1) → Set H₀ :=
    fun i ↦ {v : H₀ | val • stdBasis d q + (v : Euc d) ∈ M.disk i}
  have hconv : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))), Convex ℝ (F i) := by
    intro i _ v₁ hv₁ v₂ hv₂ a b ha hb hab
    have h1 : val • stdBasis d q + ((a • v₁ + b • v₂ : H₀) : Euc d) =
        a • (val • stdBasis d q + (v₁ : Euc d)) + b • (val • stdBasis d q + (v₂ : Euc d)) := by
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
      have hval : val • stdBasis d q = (a + b) • (val • stdBasis d q) := by rw [hab, one_smul]
      conv_lhs => rw [hval]
      module
    change val • stdBasis d q + ((a • v₁ + b • v₂ : H₀) : Euc d) ∈ M.disk i
    rw [h1]
    exact M.convex_disk i hv₁ hv₂ ha hb hab
  have hcard : Module.finrank ℝ H₀ + 1 ≤ (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [hdim_H₀, Finset.card_univ, Fintype.card_fin]
    omega
  have hinter : ∀ I : Finset (Fin (d + 1)), I ⊆ Finset.univ →
      I.card = Module.finrank ℝ H₀ + 1 → (⋂ i ∈ I, F i).Nonempty := by
    intro I _ hIcard
    have hlt : I.card < (Finset.univ : Finset (Fin (d + 1))).card := by
      rw [hIcard, hdim_H₀, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨j, _, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨y, hy_mem, hy_q⟩ := hsub j
    let v : Euc d := y - val • stdBasis d q
    have hv_H₀ : v ∈ H₀ := by
      rw [hmem_H₀]
      simp [v, hy_q]
    refine ⟨⟨v, hv_H₀⟩, ?_⟩
    simp only [Set.mem_iInter]
    intro i hi
    have hij : i ≠ j := fun h ↦ hj_not (h ▸ hi)
    rw [M.omitDisk_intersection j] at hy_mem
    simp only [Set.mem_iInter, Finset.mem_erase, Finset.mem_univ, and_true] at hy_mem
    have hyi : y ∈ M.disk i := hy_mem i hij
    change val • stdBasis d q + v ∈ M.disk i
    have hadd : val • stdBasis d q + v = y := by dsimp [v]; abel
    rwa [hadd]
  obtain ⟨⟨v, hv⟩, hv_mem⟩ := Convex.helly_theorem (𝕜 := ℝ) (E := H₀) (F := F)
    (s := Finset.univ) hcard hconv hinter
  refine ⟨val • stdBasis d q + v, ?_, ?_⟩
  · rw [mem_intersection_iff]
    intro i
    have hi : ⟨v, hv⟩ ∈ F i := by
      simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left] at hv_mem
      exact hv_mem i
    exact (M.mem_disk_iff i _).mp hi
  · simp [(hmem_H₀ v).mp hv]

private lemma exists_mem_with_coord_of_between {d m : ℕ} (M : DiskSystem d m) (hm : 0 < m)
    (hcech : M.IsCechSystem) (q : Fin d) {val : ℝ}
    (hlow : sInf ((fun y : Euc d ↦ y q) '' M.intersection) ≤ val)
    (hhigh : val ≤ sSup ((fun y : Euc d ↦ y q) '' M.intersection)) :
    ∃ y ∈ M.intersection, y q = val := by
  have hne : M.intersection.Nonempty := (M.isCechSystem_iff).mp hcech
  have hcomp : IsCompact M.intersection := M.isCompact_intersection hm
  have hcont : ContinuousOn (fun y : Euc d ↦ y q) M.intersection :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) q).continuousOn
  obtain ⟨y₁, hy₁_mem, hy₁_min⟩ := hcomp.exists_isMinOn hne hcont
  obtain ⟨y₂, hy₂_mem, hy₂_max⟩ := hcomp.exists_isMaxOn hne hcont
  have hy₁_le : y₁ q ≤ val := by
    have heq : y₁ q = sInf ((fun y : Euc d ↦ y q) '' M.intersection) := by
      refine le_antisymm ?_ (csInf_le (M.bddBelow_coord_image hm q) ⟨y₁, hy₁_mem, rfl⟩)
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hy₁_min hy
    linarith
  have hy₂_ge : val ≤ y₂ q := by
    have heq : y₂ q = sSup ((fun y : Euc d ↦ y q) '' M.intersection) := by
      refine le_antisymm (le_csSup (M.bddAbove_coord_image hm q) ⟨y₂, hy₂_mem, rfl⟩) ?_
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hy₂_max hy
    linarith
  by_cases heq : y₁ q = y₂ q
  · exact ⟨y₁, hy₁_mem, by linarith⟩
  · have hlt : y₁ q < y₂ q := lt_of_le_of_ne (hy₁_le.trans hy₂_ge) heq
    let t : ℝ := (val - y₁ q) / (y₂ q - y₁ q)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    refine ⟨(1 - t) • y₁ + t • y₂,
      M.convex_intersection hy₁_mem hy₂_mem (by linarith) ht0 (by ring), ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
    have hne0 : y₂ q - y₁ q ≠ 0 := by linarith
    field_simp [hne0]
    ring

/-- **Lemma 16** (`main.tex:749-760`, generalized beyond Vietoris-Rips systems):
For any `(d + 1)`-disk system `M` in `ℝ^d` with empty full intersection `⋂ D_i = ∅` such that
every `d`-disk subsystem `M(j)` has nonempty `AABB(M(j))`, every coordinate interval of
`⋂_{j=1}^{d+1} AABB(M(j))` is strictly inverted:
`max_j inf π_q(∂D(j)) > min_j sup π_q(∂D(j))`. -/
theorem aabb_omitDisk_inverted {d : ℕ} (M : DiskSystem d (d + 1))
    (hempty : M.intersection = ∅)
    (hsub : ∀ j : Fin (d + 1), (M.omitDisk j).aabb.Nonempty) (q : Fin d) :
    Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩
      (fun j : Fin (d + 1) ↦
        sSup ((fun y : Euc d ↦ y q) '' frontier (M.omitDisk j).intersection)) <
    Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩
      (fun j : Fin (d + 1) ↦
        sInf ((fun y : Euc d ↦ y q) '' frontier (M.omitDisk j).intersection)) := by
  have hd : 0 < d := Fin.pos q
  have hcech_sub : ∀ j : Fin (d + 1), (M.omitDisk j).IsCechSystem :=
    fun j ↦ ((M.omitDisk j).aabb_nonempty_iff_isCech).mp (hsub j)
  by_contra hle
  push Not at hle
  let val : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩
    (fun j : Fin (d + 1) ↦ sInf ((fun y : Euc d ↦ y q) '' frontier (M.omitDisk j).intersection))
  have hex : ∀ j : Fin (d + 1), ∃ y ∈ (M.omitDisk j).intersection, y q = val := by
    intro j
    have hlow_front : sInf ((fun y : Euc d ↦ y q) '' frontier (M.omitDisk j).intersection) ≤ val :=
      Finset.le_sup' (fun k : Fin (d + 1) ↦
        sInf ((fun y : Euc d ↦ y q) '' frontier (M.omitDisk k).intersection)) (Finset.mem_univ j)
    have hhigh_front :
        val ≤ sSup ((fun y : Euc d ↦ y q) '' frontier (M.omitDisk j).intersection) :=
      hle.trans (Finset.inf'_le (fun k : Fin (d + 1) ↦
        sSup ((fun y : Euc d ↦ y q) '' frontier (M.omitDisk k).intersection)) (Finset.mem_univ j))
    rw [(M.omitDisk j).sInf_coord_frontier_eq hd (hcech_sub j) q] at hlow_front
    rw [(M.omitDisk j).sSup_coord_frontier_eq hd (hcech_sub j) q] at hhigh_front
    exact exists_mem_with_coord_of_between (M.omitDisk j) hd (hcech_sub j) q hlow_front hhigh_front
  obtain ⟨x, hx_mem, _⟩ := helly_hyperplane M q val hex
  rw [hempty] at hx_mem
  exact hx_mem

/-- **Theorem 15 (Helly's theorem for minimal axis-aligned boxes)** (`Helly`, `main.tex:717-747`,
generalized beyond Vietoris-Rips systems):
For any `(d + 1)`-disk system `M` in `ℝ^d`,
`AABB(M) = ⋂_{j=1}^{d+1} AABB(M(j))`. -/
theorem aabb_helly_eq {d : ℕ} (M : DiskSystem d (d + 1)) :
    M.aabb = ⋂ j : Fin (d + 1), (M.omitDisk j).aabb := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [Set.subset_iInter_iff]
    intro j
    exact DiskSystem.aabb_mono (M.intersection_subset_omitDisk j)
  · by_cases hcech : M.IsCechSystem
    · by_cases hd : d = 0
      · subst hd
        intro x _
        have hx_mem : x ∈ M.intersection := by
          rw [mem_intersection_iff]
          intro i
          have hc : x = M.center i := Subsingleton.elim _ _
          rw [hc, dist_self]
          exact (M.radius_pos i).le
        exact M.intersection_subset_aabb hx_mem
      · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
        intro x hx
        rw [Set.mem_iInter] at hx
        rw [M.aabb_eq_prod_inf_sup (Nat.succ_pos d) hcech, mem_boxOfBounds_iff]
        intro q
        have hcech_sub : ∀ j : Fin (d + 1), (M.omitDisk j).IsCechSystem := fun j ↦
          ((M.omitDisk j).isCechSystem_iff).mpr
            (((M.isCechSystem_iff).mp hcech).mono (M.intersection_subset_omitDisk j))
        have hx_bounds : ∀ j : Fin (d + 1),
            sInf ((fun y : Euc d ↦ y q) '' (M.omitDisk j).intersection) ≤ x q ∧
            x q ≤ sSup ((fun y : Euc d ↦ y q) '' (M.omitDisk j).intersection) := by
          intro j
          have hxj := hx j
          rw [(M.omitDisk j).aabb_eq_prod_inf_sup hd_pos (hcech_sub j), mem_boxOfBounds_iff] at hxj
          exact hxj q
        have hex : ∀ j : Fin (d + 1), ∃ y ∈ (M.omitDisk j).intersection, y q = x q := fun j ↦
          exists_mem_with_coord_of_between (M.omitDisk j) hd_pos (hcech_sub j) q
            (hx_bounds j).1 (hx_bounds j).2
        obtain ⟨z, hz_mem, hz_q⟩ := helly_hyperplane M q (x q) hex
        rw [← hz_q]
        exact ⟨csInf_le (M.bddBelow_coord_image (Nat.succ_pos d) q) ⟨z, hz_mem, rfl⟩,
          le_csSup (M.bddAbove_coord_image (Nat.succ_pos d) q) ⟨z, hz_mem, rfl⟩⟩
    · rw [M.aabb_eq_empty_of_not_isCech hcech, Set.subset_empty_iff]
      by_cases hall : ∀ j : Fin (d + 1), (M.omitDisk j).aabb.Nonempty
      · have hd_pos : 0 < d := by
          by_contra hd0
          have h0 : d = 0 := by omega
          subst h0
          apply hcech
          rw [isCechSystem_iff]
          refine ⟨0, ?_⟩
          rw [mem_intersection_iff]
          intro i
          have hc : (0 : Euc 0) = M.center i := Subsingleton.elim _ _
          rw [hc, dist_self]
          exact (M.radius_pos i).le
        let q₀ : Fin d := ⟨0, hd_pos⟩
        have hempty : M.intersection = ∅ :=
          Set.not_nonempty_iff_eq_empty.mp (fun h ↦ hcech ((M.isCechSystem_iff).mpr h))
        have hinv := M.aabb_omitDisk_inverted hempty hall q₀
        ext x
        simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
        intro hx
        have hle_sup : Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩
            (fun j : Fin (d + 1) ↦
              sInf ((fun y : Euc d ↦ y q₀) '' frontier (M.omitDisk j).intersection)) ≤ x q₀ := by
          refine Finset.sup'_le _ _ fun j _ ↦ ?_
          have hxj := hx j
          have hcj := ((M.omitDisk j).aabb_nonempty_iff_isCech).mp (hall j)
          rw [(M.omitDisk j).aabb_eq_prod_frontier_inf_sup hd_pos hcj, mem_boxOfBounds_iff] at hxj
          exact (hxj q₀).1
        have hge_inf : x q₀ ≤ Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩
            (fun j : Fin (d + 1) ↦
              sSup ((fun y : Euc d ↦ y q₀) '' frontier (M.omitDisk j).intersection)) := by
          refine Finset.le_inf' _ _ fun j _ ↦ ?_
          have hxj := hx j
          have hcj := ((M.omitDisk j).aabb_nonempty_iff_isCech).mp (hall j)
          rw [(M.omitDisk j).aabb_eq_prod_frontier_inf_sup hd_pos hcj, mem_boxOfBounds_iff] at hxj
          exact (hxj q₀).2
        linarith
      · push Not at hall
        obtain ⟨j, hj⟩ := hall
        exact Set.subset_empty_iff.mp (hj ▸ Set.iInter_subset _ j)

/-! ### Subsection 4.3: Algorithm 3 (`AABB.minimal`) (`main.tex:830-864`) -/

variable {d m : ℕ}

/-- The set `P` of all `e_q`-poles of nonempty sub-sphere intersections lying in `⋂ D_j`
collected by Algorithm 3 (`main.tex:837-850`). -/
public def poleSet (M : DiskSystem d m) : Set (Euc d) :=
  {s : Euc d | s ∈ M.intersection ∧
    ∃ (J : Finset (Fin m)), J.Nonempty ∧
      ∃ q : Fin d, IsPole q (M.subSphereIntersection J) s}

/-- The subset of `P` consisting of `e_q`-south poles (`main.tex:853`). -/
public def southPoleSet (M : DiskSystem d m) (q : Fin d) : Set (Euc d) :=
  {s : Euc d | s ∈ M.intersection ∧
    ∃ (J : Finset (Fin m)), J.Nonempty ∧ IsSouthPole q (M.subSphereIntersection J) s}

/-- The subset of `P` consisting of `e_q`-north poles (`main.tex:854`). -/
public def northPoleSet (M : DiskSystem d m) (q : Fin d) : Set (Euc d) :=
  {s : Euc d | s ∈ M.intersection ∧
    ∃ (J : Finset (Fin m)), J.Nonempty ∧ IsNorthPole q (M.subSphereIntersection J) s}

/-- **Algorithm 3 (`AABB.minimal`)** (`main.tex:830-860`): collects all poles in `P ⊆ ⋂ D_j`,
returns `∅` if `P = ∅`, and otherwise returns `∏_{q=1}^d [inf π_q(P_q⁻), sup π_q(P_q⁺)]`. -/
public noncomputable def aabbMinimalAlgo (M : DiskSystem d m) : Set (Euc d) := by
  classical
  exact if (M.poleSet).Nonempty then
    boxOfBounds
      (fun q : Fin d ↦ sInf ((fun s : Euc d ↦ s q) '' M.southPoleSet q))
      (fun q : Fin d ↦ sSup ((fun s : Euc d ↦ s q) '' M.northPoleSet q))
  else
    ∅

/-- **Correctness of Algorithm 3 (`AABB.minimal`)** (`main.tex:830-863`):
For any `d`-disk system `M` (`0 < d`, `0 < m`), Algorithm 3 computes `AABB(M)` exactly. -/
theorem aabbMinimalAlgo_eq_aabb (M : DiskSystem d m) (hd : 0 < d) (hm : 0 < m) :
    M.aabbMinimalAlgo = M.aabb := by
  classical
  by_cases hcech : M.IsCechSystem
  · have hne : M.intersection.Nonempty := (M.isCechSystem_iff).mp hcech
    have hcomp : IsCompact M.intersection := M.isCompact_intersection hm
    have hsouth_eq : ∀ q : Fin d,
        sInf ((fun s : Euc d ↦ s q) '' M.southPoleSet q) =
          sInf ((fun y : Euc d ↦ y q) '' M.intersection) := by
      intro q
      have hcont : ContinuousOn (fun y : Euc d ↦ y q) M.intersection :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) q).continuousOn
      obtain ⟨p, hp_mem, hp_min⟩ := hcomp.exists_isMinOn hne hcont
      obtain ⟨J, _, hJ_ne, _, _, hsp⟩ := M.extreme_min_isSouthPole q hp_mem fun y hy ↦ hp_min hy
      have hp_south : p ∈ M.southPoleSet q := ⟨hp_mem, J, hJ_ne, hsp⟩
      have hsub : M.southPoleSet q ⊆ M.intersection := fun _ h ↦ h.1
      have hp_val : p q = sInf ((fun y : Euc d ↦ y q) '' M.intersection) := by
        refine le_antisymm ?_ (csInf_le (M.bddBelow_coord_image hm q) ⟨p, hp_mem, rfl⟩)
        refine le_csInf (hne.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        exact hp_min hy
      refine le_antisymm ?_ ?_
      · rw [← hp_val]
        exact csInf_le ((M.bddBelow_coord_image hm q).mono (Set.image_mono hsub))
          ⟨p, hp_south, rfl⟩
      · exact csInf_le_csInf (M.bddBelow_coord_image hm q) ⟨p q, p, hp_south, rfl⟩
          (Set.image_mono hsub)
    have hnorth_eq : ∀ q : Fin d,
        sSup ((fun s : Euc d ↦ s q) '' M.northPoleSet q) =
          sSup ((fun y : Euc d ↦ y q) '' M.intersection) := by
      intro q
      have hcont : ContinuousOn (fun y : Euc d ↦ y q) M.intersection :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) q).continuousOn
      obtain ⟨p, hp_mem, hp_max⟩ := hcomp.exists_isMaxOn hne hcont
      obtain ⟨J, _, hJ_ne, _, _, hnp⟩ := M.extreme_max_isNorthPole q hp_mem fun y hy ↦ hp_max hy
      have hp_north : p ∈ M.northPoleSet q := ⟨hp_mem, J, hJ_ne, hnp⟩
      have hsub : M.northPoleSet q ⊆ M.intersection := fun _ h ↦ h.1
      have hp_val : p q = sSup ((fun y : Euc d ↦ y q) '' M.intersection) := by
        refine le_antisymm (le_csSup (M.bddAbove_coord_image hm q) ⟨p, hp_mem, rfl⟩) ?_
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        exact hp_max hy
      refine le_antisymm ?_ ?_
      · exact csSup_le_csSup (M.bddAbove_coord_image hm q) ⟨p q, p, hp_north, rfl⟩
          (Set.image_mono hsub)
      · rw [← hp_val]
        exact le_csSup ((M.bddAbove_coord_image hm q).mono (Set.image_mono hsub))
          ⟨p, hp_north, rfl⟩
    have hP_ne : M.poleSet.Nonempty := by
      let q₀ : Fin d := ⟨0, hd⟩
      have hcont : ContinuousOn (fun y : Euc d ↦ y q₀) M.intersection :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) q₀).continuousOn
      obtain ⟨p, hp_mem, hp_min⟩ := hcomp.exists_isMinOn hne hcont
      obtain ⟨J, _, hJ_ne, _, _, hsp⟩ := M.extreme_min_isSouthPole q₀ hp_mem fun y hy ↦ hp_min hy
      exact ⟨p, hp_mem, J, hJ_ne, q₀, (isPole_iff _ _ _).mpr (Or.inr hsp)⟩
    rw [M.aabb_eq_prod_inf_sup hm hcech]
    have hdef : M.aabbMinimalAlgo =
        boxOfBounds
          (fun q : Fin d ↦ sInf ((fun s : Euc d ↦ s q) '' M.southPoleSet q))
          (fun q : Fin d ↦ sSup ((fun s : Euc d ↦ s q) '' M.northPoleSet q)) := by
      simp [aabbMinimalAlgo, hP_ne]
    rw [hdef]
    congr 1 <;> ext q
    · exact hsouth_eq q
    · exact hnorth_eq q
  · have hP_empty : ¬ M.poleSet.Nonempty := by
      rintro ⟨s, hs, _⟩
      exact hcech ((M.isCechSystem_iff).mpr ⟨s, hs⟩)
    rw [M.aabb_eq_empty_of_not_isCech hcech]
    simp [aabbMinimalAlgo, hP_empty]

end DiskSystem

end Papers.arxiv_2401_05661
