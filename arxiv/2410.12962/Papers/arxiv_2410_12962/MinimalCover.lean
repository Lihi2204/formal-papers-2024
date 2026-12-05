module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Gustavo Moreira, Jinghua Xi and
   Yiwei Zhang, "Graphs of continuous but non-affine functions are never self-similar",
   arXiv:2410.12962 (v1), https://arxiv.org/abs/2410.12962v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import TauCeti.Geometry.Sphere.Circle

/-!
# Minimal Interval Covers, Irrational Circle Rotations, and Planar Orthogonal Classification

Standalone geometric and dynamical prerequisites for self-similar planar graph rigidity:

1. **Minimal finite closed-interval subcovers and oscillation telescoping**
   (`prop:Vitalicovering` geometric core): extraction of an ordered minimal finite closed-interval
   subcover of a compact interval `[x, y]`, overlap/disjointness bounds, total-length bound
   `2 * (y - x) + 2 * δ` (and `4 * δ` when `y - x ≤ δ`), and oscillation telescoping across
   overlapping interval chains.
2. **Irrational planar rotation circle covering** (`cor:fullcircle`): forward `ℕ`-orbit density
   on `AddCircle p` via compactness and `ℤ`-orbit density, transported to full-circle covering of
   `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` under `EuclideanGeometry.planarRot (-θ)` for
   nonempty relatively open sets when `θ / (2 * π)` is irrational.
3. **Classification of `O(2)`** (`prop:rigidrotation` orthogonal group preliminaries):
   determinant squared equals `1` for any linear isometry equivalence of
   `EuclideanSpace ℝ (Fin 2)`, orientation-preserving linear isometries are planar rotations
   `EuclideanGeometry.planarRot (-θ)`, and the composition of two determinant `-1` linear
   isometries has determinant `1`.

## Main declarations

* `Papers.arxiv_2410_12962.exists_minimal_subcover_Icc`: minimal ordered closed-interval subcover
  of `Set.Icc x y` with endpoint, adjacency overlap, two-step separation, interiority, and total
  length `≤ 2 * (y - x) + 2 * δ`.
* `Papers.arxiv_2410_12962.sum_sub_le_four_mul_of_le`: specialization of the total-length bound
  to `4 * δ` when `y - x ≤ δ`.
* `Papers.arxiv_2410_12962.abs_sub_le_sum_osc_of_chain`: telescoping oscillation bound
  `|f x - f y| ≤ ∑ j, ω j` across a chain of overlapping closed intervals.
* `Papers.arxiv_2410_12962.irrational_planarRot_iUnion_eq_sphere`: forward iterates of any
  nonempty relatively open subset of the planar unit circle under an irrational rotation cover the
  entire unit circle.
* `Papers.arxiv_2410_12962.det_sq_eq_one_of_linearIsometryEquiv`:
  `(LinearMap.det O.toLinearMap) ^ 2 = 1`.
* `Papers.arxiv_2410_12962.linearIsometryEquiv_det_eq_one_or_neg_one`:
  `LinearMap.det O.toLinearMap = 1 ∨ LinearMap.det O.toLinearMap = -1`.
* `Papers.arxiv_2410_12962.exists_planarRot_of_det_eq_one`: every determinant-`1` linear
  isometry equivalence of `EuclideanSpace ℝ (Fin 2)` equals `EuclideanGeometry.planarRot (-θ)`.
* `Papers.arxiv_2410_12962.det_trans_eq_one_of_det_eq_neg_one`: composition of two
  determinant-`-1` linear isometry equivalences has determinant `1`.

## Source correspondence

* `main.tex`:
  - `\label{cor:fullcircle}`: `Papers.arxiv_2410_12962.irrational_planarRot_iUnion_eq_sphere`.
  - `\label{prop:rigidrotation}` (orthogonal group preliminaries):
    `Papers.arxiv_2410_12962.det_sq_eq_one_of_linearIsometryEquiv`,
    `Papers.arxiv_2410_12962.linearIsometryEquiv_det_eq_one_or_neg_one`,
    `Papers.arxiv_2410_12962.exists_planarRot_of_det_eq_one`,
    `Papers.arxiv_2410_12962.det_trans_eq_one_of_det_eq_neg_one`.
  - `\label{prop:Vitalicovering}` (minimal covering and oscillation telescoping core):
    `Papers.arxiv_2410_12962.exists_minimal_subcover_Icc`,
    `Papers.arxiv_2410_12962.sum_sub_le_four_mul_of_le`,
    `Papers.arxiv_2410_12962.abs_sub_le_sum_osc_of_chain`.
-/

public section

open scoped Real InnerProductSpace EuclideanSpace

namespace Papers.arxiv_2410_12962

/-! ### Section 1: Minimal Finite Closed-Interval Cover and Oscillation Telescoping -/

section MinimalCover

private lemma sum_filter_lt_sub_le {m : ℕ} (s : Finset (Fin m)) (u v : Fin m → ℝ) {x y : ℝ}
    (hxy : x ≤ y)
    (hx : ∀ j ∈ s, x ≤ u j)
    (hy : ∀ j ∈ s, v j ≤ y)
    (hsep : ∀ j₁ ∈ s, ∀ j₂ ∈ s, j₁ < j₂ → v j₁ ≤ u j₂) :
    ∑ j ∈ s, (v j - u j) ≤ y - x := by
  classical
  have hstep : ∀ n : ℕ,
      let sn := s.filter (fun j : Fin m ↦ j.1 < n)
      sn = ∅ ∨ ∃ jmax ∈ sn, (∀ j ∈ sn, j ≤ jmax) ∧ ∑ j ∈ sn, (v j - u j) ≤ v jmax - x := by
    intro n
    induction n with
    | zero =>
      left
      ext j
      simp
    | succ n ih =>
      dsimp only at ih ⊢
      by_cases hnm : n < m
      · set jn : Fin m := ⟨n, hnm⟩
        by_cases hmem : jn ∈ s
        · have hsub : s.filter (fun j : Fin m ↦ j.1 < n + 1) =
              insert jn (s.filter (fun j : Fin m ↦ j.1 < n)) := by
            ext j
            simp only [Finset.mem_insert, Finset.mem_filter, Fin.ext_iff]
            constructor
            · rintro ⟨hjs, hjn⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hjn with hlt | heq
              · right; exact ⟨hjs, hlt⟩
              · left; exact heq
            · rintro (hj_eq | ⟨hjs, hjn⟩)
              · have hj_eq' : j = jn := Fin.ext hj_eq
                subst hj_eq'
                exact ⟨hmem, Nat.lt_succ_self _⟩
              · exact ⟨hjs, Nat.lt_succ_of_lt hjn⟩
          have hnotmem : jn ∉ s.filter (fun j : Fin m ↦ j.1 < n) := by
            simp [jn]
          right
          refine ⟨jn, ?_, ?_, ?_⟩
          · rw [hsub]; exact Finset.mem_insert_self _ _
          · intro j hj
            rw [hsub, Finset.mem_insert] at hj
            rcases hj with rfl | hj
            · exact le_rfl
            · exact Nat.le_of_lt (Finset.mem_filter.mp hj).2
          · rw [hsub, Finset.sum_insert hnotmem]
            rcases ih with hemp | ⟨jmax, hjmax_mem, _, hjmax_sum⟩
            · rw [hemp, Finset.sum_empty, add_zero]
              linarith [hx jn hmem]
            · have hjmax_s : jmax ∈ s := (Finset.mem_filter.mp hjmax_mem).1
              have hjmax_lt : jmax < jn := (Finset.mem_filter.mp hjmax_mem).2
              have hsep_jn : v jmax ≤ u jn := hsep jmax hjmax_s jn hmem hjmax_lt
              linarith
        · have hsub : s.filter (fun j : Fin m ↦ j.1 < n + 1) =
              s.filter (fun j : Fin m ↦ j.1 < n) := by
            ext j
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hjs, hjn⟩
              refine ⟨hjs, ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hjn with hlt | heq
              · exact hlt
              · exfalso
                apply hmem
                convert hjs using 1
                exact Fin.ext heq.symm
            · rintro ⟨hjs, hjn⟩
              exact ⟨hjs, Nat.lt_succ_of_lt hjn⟩
          rw [hsub]
          exact ih
      · have hsub : s.filter (fun j : Fin m ↦ j.1 < n + 1) =
            s.filter (fun j : Fin m ↦ j.1 < n) := by
          ext j
          simp only [Finset.mem_filter]
          have hjm : j.1 < m := j.2
          constructor
          · rintro ⟨hjs, _⟩
            exact ⟨hjs, lt_of_lt_of_le hjm (not_lt.mp hnm)⟩
          · rintro ⟨hjs, hjn⟩
            exact ⟨hjs, Nat.lt_succ_of_lt hjn⟩
        rw [hsub]
        exact ih
  have hm_eq : s.filter (fun j : Fin m ↦ j.1 < m) = s := by
    ext j
    simp
  rcases hstep m with hemp | ⟨jmax, hjmax_mem, _, hjmax_sum⟩
  · rw [hm_eq] at hemp
    rw [hemp, Finset.sum_empty]
    linarith
  · rw [hm_eq] at hjmax_mem hjmax_sum
    linarith [hy jmax hjmax_mem]

private lemma exists_minimal_subcover_finset {ι : Type*} {s : Finset ι}
    {a b : ι → ℝ} {x y : ℝ} (hcov : Set.Icc x y ⊆ ⋃ i ∈ s, Set.Icc (a i) (b i)) :
    ∃ t : Finset ι, t ⊆ s ∧ Set.Icc x y ⊆ ⋃ i ∈ t, Set.Icc (a i) (b i) ∧
      ∀ i ∈ t, ∃ z ∈ Set.Icc x y,
        z ∈ Set.Icc (a i) (b i) ∧ ∀ k ∈ t, k ≠ i → z ∉ Set.Icc (a k) (b k) := by
  classical
  let P : Finset ι → Prop := fun u ↦ u ⊆ s ∧ Set.Icc x y ⊆ ⋃ i ∈ u, Set.Icc (a i) (b i)
  let cands : Finset (Finset ι) := s.powerset.filter P
  have hs_mem : s ∈ cands :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset_self s, Set.Subset.rfl, hcov⟩
  obtain ⟨t, ht_mem, ht_min⟩ := Finset.exists_min_image cands Finset.card ⟨s, hs_mem⟩
  obtain ⟨_, ht_sub, ht_cov⟩ := Finset.mem_filter.mp ht_mem
  refine ⟨t, ht_sub, ht_cov, fun i hi ↦ ?_⟩
  have hnot : ¬ (Set.Icc x y ⊆ ⋃ k ∈ t.erase i, Set.Icc (a k) (b k)) := by
    intro herase
    have herase_mem : t.erase i ∈ cands := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨(Finset.erase_subset i t).trans ht_sub,
        (Finset.erase_subset i t).trans ht_sub, herase⟩
    have hcard_le := ht_min (t.erase i) herase_mem
    have hcard_lt : (t.erase i).card < t.card := Finset.card_erase_lt_of_mem hi
    omega
  obtain ⟨z, hz_xy, hz_not⟩ := Set.not_subset.mp hnot
  have hz_cov : z ∈ ⋃ k ∈ t, Set.Icc (a k) (b k) := ht_cov hz_xy
  simp only [Set.mem_iUnion, exists_prop] at hz_cov hz_not
  obtain ⟨k, hkt, hzk⟩ := hz_cov
  have hki : k = i := by
    by_contra hne
    exact hz_not ⟨k, Finset.mem_erase.mpr ⟨hne, hkt⟩, hzk⟩
  subst hki
  refine ⟨z, hz_xy, hzk, fun j hjt hji hjz ↦ hz_not ⟨j, Finset.mem_erase.mpr ⟨hji, hjt⟩, hjz⟩⟩

/-- Every finite closed-interval cover of a nondegenerate compact interval `[x, y]` with interval
lengths at most `δ` admits a minimal ordered subcover `g : Fin m → ι` (`0 < m`) whose left and
right endpoints are strictly increasing, consecutive intervals overlap, intervals two steps apart
are strictly separated, interior intervals lie strictly inside `(x, y)`, and the total length is at
most `2 * (y - x) + 2 * δ`. -/
theorem exists_minimal_subcover_Icc {ι : Type*} {s : Finset ι} {a b : ι → ℝ}
    {x y δ : ℝ} (hxy : x < y) (hnonempty : ∀ i ∈ s, a i ≤ b i)
    (hle : ∀ i ∈ s, b i - a i ≤ δ) (hcov : Set.Icc x y ⊆ ⋃ i ∈ s, Set.Icc (a i) (b i)) :
    ∃ (m : ℕ) (g : Fin m → ι), 0 < m ∧ (∀ j, g j ∈ s) ∧ (∀ j, a (g j) ≤ b (g j)) ∧
      StrictMono (fun j ↦ a (g j)) ∧ StrictMono (fun j ↦ b (g j)) ∧
      (∀ j (hm : 0 < m), j = ⟨0, hm⟩ → x ∈ Set.Icc (a (g j)) (b (g j))) ∧
      (∀ hm : 0 < m,
        y ∈ Set.Icc (a (g ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩))
          (b (g ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩))) ∧
      (∀ j (hj : j + 1 < m),
        a (g ⟨j + 1, hj⟩) ≤ b (g ⟨j, Nat.lt_of_succ_lt hj⟩)) ∧
      (∀ j (hj : j + 2 < m),
        b (g ⟨j, lt_trans (Nat.lt_add_of_pos_right Nat.zero_lt_two) hj⟩) < a (g ⟨j + 2, hj⟩)) ∧
      (∀ j, 0 < j → ∀ (hj2 : j + 1 < m),
        x < a (g ⟨j, Nat.lt_of_succ_lt hj2⟩) ∧ b (g ⟨j, Nat.lt_of_succ_lt hj2⟩) < y) ∧
      ∑ j : Fin m, (b (g j) - a (g j)) ≤ 2 * (y - x) + 2 * δ := by
  classical
  obtain ⟨t, ht_sub, ht_cov, ht_priv⟩ := exists_minimal_subcover_finset hcov
  have hno_sub : ∀ i ∈ t, ∀ k ∈ t, k ≠ i → ¬ (Set.Icc (a i) (b i) ⊆ Set.Icc (a k) (b k)) := by
    intro i hi k hk hki hsub
    obtain ⟨z, _, hzi, hzk⟩ := ht_priv i hi
    exact hzk k hk hki (hsub hzi)
  have ha_inj : Set.InjOn a t := by
    intro i hi k hk ha_eq
    by_contra hne
    rcases le_total (b i) (b k) with hbi | hbk
    · exact hno_sub i hi k hk (Ne.symm hne) (Set.Icc_subset_Icc (le_of_eq ha_eq.symm) hbi)
    · exact hno_sub k hk i hi hne (Set.Icc_subset_Icc (le_of_eq ha_eq) hbk)
  have hb_lt_of_a_lt : ∀ i ∈ t, ∀ k ∈ t, a i < a k → b i < b k := by
    intro i hi k hk ha_lt
    by_contra hnot
    have hbk : b k ≤ b i := not_lt.mp hnot
    have hki : k ≠ i := fun h ↦ by rw [h] at ha_lt; exact lt_irrefl _ ha_lt
    exact hno_sub k hk i hi hki.symm (Set.Icc_subset_Icc ha_lt.le hbk)
  let m : ℕ := t.card
  have hm_pos : 0 < m := by
    have hx_mem : x ∈ Set.Icc x y := ⟨le_rfl, hxy.le⟩
    have hx_cov := ht_cov hx_mem
    simp only [Set.mem_iUnion, exists_prop] at hx_cov
    obtain ⟨i, hit, _⟩ := hx_cov
    exact Finset.card_pos.mpr ⟨i, hit⟩
  have hcard_img : (t.image a).card = m := Finset.card_image_of_injOn ha_inj
  let e : Fin m ↪o ℝ := (t.image a).orderEmbOfFin hcard_img
  have hg_exists : ∀ j : Fin m, ∃ i ∈ t, a i = e j := fun j ↦ by
    have hmem : e j ∈ t.image a := Finset.orderEmbOfFin_mem (t.image a) hcard_img j
    simpa only [Finset.mem_image] using hmem
  let g : Fin m → ι := fun j ↦ Classical.choose (hg_exists j)
  have hg_mem : ∀ j : Fin m, g j ∈ t := fun j ↦ (Classical.choose_spec (hg_exists j)).1
  have ha_eq : ∀ j : Fin m, a (g j) = e j := fun j ↦ (Classical.choose_spec (hg_exists j)).2
  have hg_s : ∀ j : Fin m, g j ∈ s := fun j ↦ ht_sub (hg_mem j)
  have hnonempty_g : ∀ j : Fin m, a (g j) ≤ b (g j) := fun j ↦ hnonempty (g j) (hg_s j)
  have hle_g : ∀ j : Fin m, b (g j) - a (g j) ≤ δ := fun j ↦ hle (g j) (hg_s j)
  have ha_mono : StrictMono (fun j ↦ a (g j)) := by
    intro j₁ j₂ hj
    dsimp only
    rw [ha_eq j₁, ha_eq j₂]
    exact e.strictMono hj
  have hb_mono : StrictMono (fun j ↦ b (g j)) := fun j₁ j₂ hj ↦
    hb_lt_of_a_lt (g j₁) (hg_mem j₁) (g j₂) (hg_mem j₂) (ha_mono hj)
  have hg_inj : Function.Injective g := fun j₁ j₂ h ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hlt_a := ha_mono hlt
      dsimp only at hlt_a
      rw [h] at hlt_a
      exact lt_irrefl _ hlt_a
    · have hlt_a := ha_mono hlt
      dsimp only at hlt_a
      rw [h] at hlt_a
      exact lt_irrefl _ hlt_a
  have hcov_g : ∀ z ∈ Set.Icc x y, ∃ j : Fin m, z ∈ Set.Icc (a (g j)) (b (g j)) := by
    intro z hz
    have hz_cov := ht_cov hz
    simp only [Set.mem_iUnion, exists_prop] at hz_cov
    obtain ⟨i, hit, hzi⟩ := hz_cov
    have hai : a i ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem a hit)
    obtain ⟨j, hj⟩ := hai
    have hgi : g j = i := ha_inj (hg_mem j) hit (by rw [ha_eq j, hj])
    exact ⟨j, hgi ▸ hzi⟩
  have hpriv_g : ∀ j : Fin m, ∃ z ∈ Set.Icc x y,
      z ∈ Set.Icc (a (g j)) (b (g j)) ∧ ∀ k : Fin m, k ≠ j → z ∉ Set.Icc (a (g k)) (b (g k)) := by
    intro j
    obtain ⟨z, hz_xy, hzj, hzk⟩ := ht_priv (g j) (hg_mem j)
    exact ⟨z, hz_xy, hzj, fun k hkj ↦ hzk (g k) (hg_mem k) (fun heq ↦ hkj (hg_inj heq))⟩
  have hx_cov : ∀ j (hm : 0 < m), j = ⟨0, hm⟩ → x ∈ Set.Icc (a (g j)) (b (g j)) := by
    intro j hm hj
    subst hj
    obtain ⟨k, hkx⟩ := hcov_g x ⟨le_rfl, hxy.le⟩
    obtain ⟨z₀, hz₀_xy, hz₀_g, _⟩ := hpriv_g ⟨0, hm⟩
    have ha_le : a (g ⟨0, hm⟩) ≤ x :=
      (ha_mono.monotone (Nat.zero_le k.1)).trans hkx.1
    have hxb : x ≤ b (g ⟨0, hm⟩) := hz₀_xy.1.trans hz₀_g.2
    exact ⟨ha_le, hxb⟩
  have hy_cov : ∀ hm : 0 < m,
      y ∈ Set.Icc (a (g ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩))
        (b (g ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)) := by
    intro hm
    let last : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    obtain ⟨k, hky⟩ := hcov_g y ⟨hxy.le, le_rfl⟩
    obtain ⟨z_last, hz_xy, hz_g, _⟩ := hpriv_g last
    have hay : a (g last) ≤ y := hz_g.1.trans hz_xy.2
    have hyb : y ≤ b (g last) :=
      hky.2.trans (hb_mono.monotone (Nat.le_sub_one_of_lt k.2))
    exact ⟨hay, hyb⟩
  have hadj : ∀ j (hj : j + 1 < m),
      a (g ⟨j + 1, hj⟩) ≤ b (g ⟨j, Nat.lt_of_succ_lt hj⟩) := by
    intro j hj
    by_contra hlt
    have hgap : b (g ⟨j, Nat.lt_of_succ_lt hj⟩) < a (g ⟨j + 1, hj⟩) := not_le.mp hlt
    let c : ℝ := (b (g ⟨j, Nat.lt_of_succ_lt hj⟩) + a (g ⟨j + 1, hj⟩)) / 2
    have hc_def : c = (b (g ⟨j, Nat.lt_of_succ_lt hj⟩) + a (g ⟨j + 1, hj⟩)) / 2 := rfl
    have hx_b0 := (hx_cov ⟨0, hm_pos⟩ hm_pos rfl).2
    have hy_alast := (hy_cov hm_pos).1
    have hxc : x < c := by
      have hb0j : b (g ⟨0, hm_pos⟩) ≤ b (g ⟨j, Nat.lt_of_succ_lt hj⟩) :=
        hb_mono.monotone (Nat.zero_le j)
      linarith
    have hcy : c < y := by
      have hajlast : a (g ⟨j + 1, hj⟩) ≤ a (g ⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩) :=
        ha_mono.monotone (Nat.le_sub_one_of_lt hj)
      linarith
    obtain ⟨k, hkc⟩ := hcov_g c ⟨hxc.le, hcy.le⟩
    rcases le_or_gt k.1 j with hk_le | hk_gt
    · have hbk : b (g k) ≤ b (g ⟨j, Nat.lt_of_succ_lt hj⟩) := hb_mono.monotone hk_le
      linarith [hkc.2]
    · have hak : a (g ⟨j + 1, hj⟩) ≤ a (g k) := ha_mono.monotone hk_gt
      linarith [hkc.1]
  have hsep2 : ∀ j (hj : j + 2 < m),
      b (g ⟨j, lt_trans (Nat.lt_add_of_pos_right Nat.zero_lt_two) hj⟩) < a (g ⟨j + 2, hj⟩) := by
    intro j hj
    let j0 : Fin m := ⟨j, lt_trans (Nat.lt_add_of_pos_right Nat.zero_lt_two) hj⟩
    let j1 : Fin m := ⟨j + 1, lt_trans (Nat.lt_succ_self (j + 1)) hj⟩
    let j2 : Fin m := ⟨j + 2, hj⟩
    obtain ⟨z, _, hz1, hz_excl⟩ := hpriv_g j1
    have hne0 : j0 ≠ j1 := Fin.ne_of_val_ne (by simp [j0, j1])
    have hne2 : j2 ≠ j1 := Fin.ne_of_val_ne (by simp [j2, j1])
    have hz_not0 : z ∉ Set.Icc (a (g j0)) (b (g j0)) := hz_excl j0 hne0
    have hz_not2 : z ∉ Set.Icc (a (g j2)) (b (g j2)) := hz_excl j2 hne2
    have ha01 : a (g j0) < a (g j1) := ha_mono (by simp [j0, j1])
    have hb12 : b (g j1) < b (g j2) := hb_mono (by simp [j1, j2])
    have hbj0_lt : b (g j0) < z := by
      by_contra hnot
      exact hz_not0 ⟨ha01.le.trans hz1.1, not_lt.mp hnot⟩
    have hlt_aj2 : z < a (g j2) := by
      by_contra hnot
      exact hz_not2 ⟨not_lt.mp hnot, hz1.2.trans hb12.le⟩
    exact hbj0_lt.trans hlt_aj2
  have hint : ∀ j (hj1 : 0 < j) (hj2 : j + 1 < m),
      x < a (g ⟨j, Nat.lt_of_succ_lt hj2⟩) ∧ b (g ⟨j, Nat.lt_of_succ_lt hj2⟩) < y := by
    intro j hj1 hj2
    let jj : Fin m := ⟨j, Nat.lt_of_succ_lt hj2⟩
    let j0 : Fin m := ⟨0, hm_pos⟩
    let jlast : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩
    obtain ⟨z0, hz0_xy, hz0_mem, hz0_excl⟩ := hpriv_g j0
    obtain ⟨zlast, hzlast_xy, hzlast_mem, hzlast_excl⟩ := hpriv_g jlast
    have hne0 : jj ≠ j0 := Fin.ne_of_val_ne (by simp [jj, j0]; omega)
    have hnelast : jj ≠ jlast := Fin.ne_of_val_ne (by simp [jj, jlast]; omega)
    have hlt0 : j0 < jj := by simp [j0, jj, hj1]
    have hltlast : jj < jlast := by simp [jj, jlast]; omega
    have hz0_lt : z0 < a (g jj) := by
      by_contra hnot
      exact hz0_excl jj hne0 ⟨not_lt.mp hnot, hz0_mem.2.trans (hb_mono hlt0).le⟩
    have hzlast_gt : b (g jj) < zlast := by
      by_contra hnot
      exact hzlast_excl jj hnelast ⟨(ha_mono hltlast).le.trans hzlast_mem.1, not_lt.mp hnot⟩
    exact ⟨hz0_xy.1.trans_lt hz0_lt, hzlast_gt.trans_le hzlast_xy.2⟩
  have hδ_nonneg : 0 ≤ δ := by
    have h0 := hnonempty_g ⟨0, hm_pos⟩
    have h1 := hle_g ⟨0, hm_pos⟩
    linarith
  have hsum : ∑ j : Fin m, (b (g j) - a (g j)) ≤ 2 * (y - x) + 2 * δ := by
    rcases Nat.lt_trichotomy m 2 with hm1 | hm2_eq | hm2
    · have hm_eq1 : m = 1 := by omega
      have huniv1 : (Finset.univ : Finset (Fin m)) = {⟨0, hm_pos⟩} := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_singleton, Fin.ext_iff, true_iff]
        omega
      rw [huniv1, Finset.sum_singleton]
      linarith [hle_g ⟨0, hm_pos⟩]
    · have hm1_lt : 1 < m := by omega
      have huniv2 : (Finset.univ : Finset (Fin m)) = {⟨0, hm_pos⟩, ⟨1, hm1_lt⟩} := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, true_iff]
        omega
      have hne01 : (⟨0, hm_pos⟩ : Fin m) ≠ ⟨1, hm1_lt⟩ := Fin.ne_of_val_ne (by simp)
      rw [huniv2, Finset.sum_pair hne01]
      linarith [hle_g ⟨0, hm_pos⟩, hle_g ⟨1, hm1_lt⟩]
    · let j0 : Fin m := ⟨0, hm_pos⟩
      let jlast : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩
      let evenMid : Finset (Fin m) :=
        Finset.univ.filter (fun j : Fin m ↦ 0 < j.1 ∧ j.1 + 1 < m ∧ j.1 % 2 = 0)
      let oddMid : Finset (Fin m) :=
        Finset.univ.filter (fun j : Fin m ↦ 0 < j.1 ∧ j.1 + 1 < m ∧ j.1 % 2 = 1)
      let mid : Finset (Fin m) :=
        Finset.univ.filter (fun j : Fin m ↦ 0 < j.1 ∧ j.1 + 1 < m)
      have hmid_split : mid = evenMid ∪ oddMid := by
        ext j
        simp only [mid, evenMid, oddMid, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        omega
      have hdisj_parity : Disjoint evenMid oddMid := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [evenMid, oddMid, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        omega
      have huniv_eq : (Finset.univ : Finset (Fin m)) = insert j0 (insert jlast mid) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
          Fin.ext_iff, j0, jlast, mid]
        omega
      have hj0_not : j0 ∉ insert jlast mid := by
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
          j0, jlast, mid]
        omega
      have hjlast_not : jlast ∉ mid := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, jlast, mid]
        omega
      have hmid_bound : ∀ parity : ℕ,
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 0 < j.1 ∧ j.1 + 1 < m ∧ j.1 % 2 = parity),
            (b (g j) - a (g j)) ≤ y - x := fun parity ↦ by
        refine sum_filter_lt_sub_le _ (fun j ↦ a (g j)) (fun j ↦ b (g j)) hxy.le ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact (hint j.1 hj.1 hj.2.1).1.le
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact (hint j.1 hj.1 hj.2.1).2.le
        · intro j₁ hj₁ j₂ hj₂ hlt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          have hj12 : j₁.1 + 2 ≤ j₂.1 := by change j₁.1 < j₂.1 at hlt; omega
          have hj12m : j₁.1 + 2 < m := lt_of_le_of_lt hj12 j₂.2
          have hlt2 : b (g ⟨j₁.1, lt_trans (Nat.lt_add_of_pos_right Nat.zero_lt_two) hj12m⟩) <
              a (g ⟨j₁.1 + 2, hj12m⟩) := hsep2 j₁.1 hj12m
          have ha_le : a (g ⟨j₁.1 + 2, hj12m⟩) ≤ a (g j₂) := ha_mono.monotone hj12
          exact (hlt2.trans_le ha_le).le
      have heven_bound : ∑ j ∈ evenMid, (b (g j) - a (g j)) ≤ y - x := hmid_bound 0
      have hodd_bound : ∑ j ∈ oddMid, (b (g j) - a (g j)) ≤ y - x := hmid_bound 1
      calc ∑ j : Fin m, (b (g j) - a (g j))
          = (b (g j0) - a (g j0)) + ((b (g jlast) - a (g jlast)) +
              (∑ j ∈ evenMid, (b (g j) - a (g j)) + ∑ j ∈ oddMid, (b (g j) - a (g j)))) := by
            rw [huniv_eq, Finset.sum_insert hj0_not, Finset.sum_insert hjlast_not, hmid_split,
              Finset.sum_union hdisj_parity]
        _ ≤ δ + (δ + ((y - x) + (y - x))) := by
            linarith [hle_g j0, hle_g jlast, heven_bound, hodd_bound]
        _ = 2 * (y - x) + 2 * δ := by ring
  exact ⟨m, g, hm_pos, hg_s, hnonempty_g, ha_mono, hb_mono, hx_cov, hy_cov, hadj, hsep2,
    hint, hsum⟩

/-- Specialization of the minimal-cover length estimate: when `y - x ≤ δ`, a total length bound
`2 * (y - x) + 2 * δ` yields `4 * δ`. -/
theorem sum_sub_le_four_mul_of_le {m : ℕ} {a b : Fin m → ℝ} {x y δ : ℝ}
    (hsum : ∑ j : Fin m, (b j - a j) ≤ 2 * (y - x) + 2 * δ) (hyx : y - x ≤ δ) :
    ∑ j : Fin m, (b j - a j) ≤ 4 * δ := by
  linarith

private lemma sum_fin_nat_sub_eq {m : ℕ} (q : ℕ → ℝ) :
    ∑ j : Fin m, (q j.1 - q (j.1 + 1)) = q 0 - q m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-- Telescoping oscillation bound across a chain of overlapping closed intervals `[a j, b j]`
covering `x` at index `0` and `y` at index `m - 1`. -/
theorem abs_sub_le_sum_osc_of_chain {m : ℕ} (hm : 0 < m) {a b ω : Fin m → ℝ} {f : ℝ → ℝ}
    {x y : ℝ} (hx : x ∈ Set.Icc (a ⟨0, hm⟩) (b ⟨0, hm⟩))
    (hy : y ∈ Set.Icc (a ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
      (b ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩))
    (hmono : StrictMono a)
    (hchain : ∀ j (hj : j + 1 < m), a ⟨j + 1, hj⟩ ≤ b ⟨j, Nat.lt_of_succ_lt hj⟩)
    (hab : ∀ j, a j ≤ b j)
    (hosc : ∀ j, ∀ u ∈ Set.Icc (a j) (b j), ∀ v ∈ Set.Icc (a j) (b j), |f u - f v| ≤ ω j) :
    |f x - f y| ≤ ∑ j : Fin m, ω j := by
  let q : ℕ → ℝ := fun k ↦
    if hk0 : k = 0 then x
    else if hkm : k < m then a ⟨k, hkm⟩
    else y
  have hq0 : q 0 = x := by simp [q]
  have hqm : q m = y := by
    have hm_ne : m ≠ 0 := hm.ne'
    simp [q, hm_ne]
  have hcast_mem : ∀ j : Fin m, q j.1 ∈ Set.Icc (a j) (b j) := by
    intro j
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, hm⟩ := Fin.ext hj0
      subst hj_eq
      simpa [q] using hx
    · have hcast_eq : q j.1 = a j := by
        simp [q, hj0, j.2]
      rw [hcast_eq]
      exact ⟨le_rfl, hab j⟩
  have hsucc_mem : ∀ j : Fin m, q (j.1 + 1) ∈ Set.Icc (a j) (b j) := by
    intro j
    by_cases hjm : j.1 + 1 < m
    · have hsucc_eq : q (j.1 + 1) = a ⟨j.1 + 1, hjm⟩ := by
        simp [q, hjm]
      rw [hsucc_eq]
      refine ⟨hmono.monotone (Nat.le_succ j.1), ?_⟩
      simpa using hchain j.1 hjm
    · have hj_val : j.1 = m - 1 := by omega
      have hj_eq : j = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := Fin.ext hj_val
      have hsucc_eq : q (j.1 + 1) = y := by
        simp [q, hjm]
      rw [hsucc_eq, hj_eq]
      exact hy
  have htele : f x - f y = ∑ j : Fin m, (f (q j.1) - f (q (j.1 + 1))) := by
    rw [sum_fin_nat_sub_eq (fun k ↦ f (q k)), hq0, hqm]
  calc |f x - f y|
      = |∑ j : Fin m, (f (q j.1) - f (q (j.1 + 1)))| := by rw [htele]
    _ ≤ ∑ j : Fin m, |f (q j.1) - f (q (j.1 + 1))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin m, ω j :=
        Finset.sum_le_sum fun j _ ↦ hosc j (q j.1) (hcast_mem j) (q (j.1 + 1)) (hsucc_mem j)

end MinimalCover

/-! ### Section 2: Irrational Rotation Full-Circle Covering -/

section IrrationalRotation

private lemma exists_nat_lt_dist_lt_of_compact {X : Type*} [MetricSpace X] [CompactSpace X]
    (u : ℕ → X) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧ dist (u k₂) (u k₁) < ε := by
  obtain ⟨_, _, φ, hφ_mono, hφ_tendsto⟩ :=
    isCompact_univ.tendsto_subseq (fun k ↦ Set.mem_univ (u k))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_tendsto.cauchySeq ε hε
  exact ⟨φ N, φ (N + 1), hφ_mono (Nat.lt_succ_self N), hN (N + 1) (Nat.le_succ N) N le_rfl⟩

private lemma dist_mul_right_circle (a b c : Circle) : dist (a * c) (b * c) = dist a b := by
  change dist ((a * c : Circle) : ℂ) ((b * c : Circle) : ℂ) = dist (a : ℂ) (b : ℂ)
  rw [Circle.coe_mul, Circle.coe_mul, dist_eq_norm, dist_eq_norm, ← sub_mul, norm_mul,
    Circle.norm_coe, mul_one]

private lemma denseRange_npow_circle_exp {α : ℝ} (hα : Irrational (α / (2 * π))) :
    DenseRange (fun n : ℕ ↦ (Circle.exp α) ^ n) := by
  have hzdense_add : DenseRange (fun z : ℤ ↦ z • (α : AddCircle (2 * π))) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr hα
  let he := AddCircle.homeomorphCircle Real.two_pi_pos.ne'
  have hzdense : DenseRange (fun z : ℤ ↦ (Circle.exp α) ^ z) := by
    have hcomp : DenseRange (he ∘ fun z : ℤ ↦ z • (α : AddCircle (2 * π))) := by
      rw [DenseRange, Set.range_comp, dense_iff_closure_eq, ← he.image_closure,
        hzdense_add.closure_eq, Set.image_univ, he.surjective.range_eq]
    convert hcomp using 1
    ext z
    simp [he, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul,
      AddCircle.toCircle_apply_mk]
  rw [Metric.denseRange_iff]
  intro y ε hε
  obtain ⟨z, hz⟩ := Metric.denseRange_iff.mp hzdense y (ε / 2) (half_pos hε)
  obtain ⟨k₁, k₂, hk_lt, hdist_u⟩ := exists_nat_lt_dist_lt_of_compact
    (fun k : ℕ ↦ (Circle.exp α) ^ ((z.natAbs + 1) * k)) (half_pos hε)
  have hM_ge : z.natAbs + 1 ≤ (z.natAbs + 1) * (k₂ - k₁) :=
    Nat.le_mul_of_pos_right (z.natAbs + 1) (Nat.sub_pos_of_lt hk_lt)
  have hM_add_nonneg : 0 ≤ (((z.natAbs + 1) * (k₂ - k₁) : ℕ) : ℤ) + z := by omega
  have hu_pow : (Circle.exp α) ^ ((z.natAbs + 1) * k₂) =
      (Circle.exp α) ^ ((z.natAbs + 1) * (k₂ - k₁)) * (Circle.exp α) ^ ((z.natAbs + 1) * k₁) := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hk_lt.le]
  have hM_dist : dist ((Circle.exp α) ^ ((z.natAbs + 1) * (k₂ - k₁))) 1 < ε / 2 := by
    rw [← dist_mul_right_circle _ 1 ((Circle.exp α) ^ ((z.natAbs + 1) * k₁)),
      one_mul, ← hu_pow]
    exact hdist_u
  let n : ℕ := ((((z.natAbs + 1) * (k₂ - k₁) : ℕ) : ℤ) + z).toNat
  have hn_cast : (n : ℤ) = (((z.natAbs + 1) * (k₂ - k₁) : ℕ) : ℤ) + z :=
    Int.toNat_of_nonneg hM_add_nonneg
  have hnpow : (Circle.exp α) ^ n =
      (Circle.exp α) ^ ((z.natAbs + 1) * (k₂ - k₁)) * (Circle.exp α) ^ z := by
    rw [← zpow_natCast, hn_cast, zpow_add, zpow_natCast]
  have hdist_nz : dist ((Circle.exp α) ^ z) ((Circle.exp α) ^ n) < ε / 2 := by
    rw [dist_comm, hnpow]
    nth_rw 2 [← one_mul ((Circle.exp α) ^ z)]
    rw [dist_mul_right_circle]
    exact hM_dist
  exact ⟨n, (dist_triangle y ((Circle.exp α) ^ z) ((Circle.exp α) ^ n)).trans_lt
    ((add_lt_add hz hdist_nz).trans_eq (add_halves ε))⟩

private lemma sphereHomeomorphCircle_planarRot (φ : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    TauCeti.EuclideanSpace.sphereHomeomorphCircle
        ((EuclideanGeometry.planarRot φ).unitSphereEquiv x) =
      Circle.exp φ * TauCeti.EuclideanSpace.sphereHomeomorphCircle x := by
  let z : Circle := TauCeti.EuclideanSpace.sphereHomeomorphCircle x
  have hx :
      x = TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm (Circle.exp (Complex.arg z)) := by
    rw [Circle.exp_arg]
    exact (TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm_apply_apply x).symm
  rw [hx, Homeomorph.apply_symm_apply]
  apply TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm.injective
  rw [Homeomorph.symm_apply_apply, mul_comm, ← Circle.exp_add]
  ext i
  rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
    TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_symm_exp,
    TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_symm_exp]
  fin_cases i
  · simp [EuclideanGeometry.planarRot_apply_zero, Real.cos_add]; ring
  · simp [EuclideanGeometry.planarRot_apply_one, Real.sin_add]; ring

private lemma iterate_planarRot_eq_sphereHomeomorphCircle (φ : ℝ) (i : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (EuclideanGeometry.planarRot φ)^[i] (x : EuclideanSpace ℝ (Fin 2)) =
      ((TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm
        ((Circle.exp φ) ^ i * TauCeti.EuclideanSpace.sphereHomeomorphCircle x) :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin 2)) := by
  induction i generalizing x with
  | zero =>
    simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih x,
      ← LinearIsometryEquiv.coe_unitSphereEquiv_apply (EuclideanGeometry.planarRot φ),
      ← Homeomorph.symm_apply_apply TauCeti.EuclideanSpace.sphereHomeomorphCircle
        ((EuclideanGeometry.planarRot φ).unitSphereEquiv _),
      sphereHomeomorphCircle_planarRot, Homeomorph.apply_symm_apply, pow_succ', mul_assoc]

/-- Forward iterates of any nonempty relatively open subset `J` of the planar unit circle
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` under an irrational rotation
`EuclideanGeometry.planarRot (-θ)` cover the entire unit circle. -/
theorem irrational_planarRot_iUnion_eq_sphere {θ : ℝ} (hθ : Irrational (θ / (2 * π)))
    {J : Set (EuclideanSpace ℝ (Fin 2))}
    (hJsub : J ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hJopen : IsOpen ((Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      EuclideanSpace ℝ (Fin 2)) ⁻¹' J))
    (hJne : J.Nonempty) :
    (⋃ i : ℕ, (EuclideanGeometry.planarRot (-θ))^[i] '' J) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.iUnion_subset fun i y hy ↦ ?_
    obtain ⟨x, hxJ, rfl⟩ := hy
    have hinv : ∀ n : ℕ, ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (EuclideanGeometry.planarRot (-θ))^[n] z ∈
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      intro n
      induction n with
      | zero => intro z hz; exact hz
      | succ n ihn =>
        intro z hz
        rw [Function.iterate_succ_apply']
        simpa [Metric.mem_sphere, dist_zero_right] using ihn z hz
    exact hinv i x (hJsub hxJ)
  · intro y hy
    obtain ⟨x₀, hx₀J⟩ := hJne
    let yS : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨y, hy⟩
    let x₀S : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨x₀, hJsub hx₀J⟩
    let U : Set Circle :=
      TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm ⁻¹' (Subtype.val ⁻¹' J)
    have hU_open : IsOpen U :=
      hJopen.preimage TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm.continuous
    let V : Set Circle :=
      (fun z : Circle ↦ TauCeti.EuclideanSpace.sphereHomeomorphCircle yS / z) ⁻¹' U
    have hV_open : IsOpen V := hU_open.preimage (continuous_const.div' continuous_id)
    have hV_ne : V.Nonempty := by
      refine ⟨TauCeti.EuclideanSpace.sphereHomeomorphCircle yS /
        TauCeti.EuclideanSpace.sphereHomeomorphCircle x₀S, ?_⟩
      change TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm
          (TauCeti.EuclideanSpace.sphereHomeomorphCircle yS /
            (TauCeti.EuclideanSpace.sphereHomeomorphCircle yS /
              TauCeti.EuclideanSpace.sphereHomeomorphCircle x₀S)) ∈
        Subtype.val ⁻¹' J
      rw [div_eq_mul_inv, inv_div, div_eq_mul_inv, mul_left_comm, mul_inv_cancel, mul_one,
        TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm_apply_apply]
      exact hx₀J
    have hirr_neg : Irrational ((-θ) / (2 * π)) := by
      rw [neg_div]
      exact hθ.neg
    have hdense := denseRange_npow_circle_exp hirr_neg
    obtain ⟨i, hiV⟩ := hdense.exists_mem_open hV_open hV_ne
    let a : Circle := TauCeti.EuclideanSpace.sphereHomeomorphCircle yS / (Circle.exp (-θ)) ^ i
    let xS : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm a
    have hxS_mem : xS.1 ∈ J := hiV
    have hiter : (EuclideanGeometry.planarRot (-θ))^[i] xS.1 = y := by
      rw [iterate_planarRot_eq_sphereHomeomorphCircle]
      change ((TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm
        ((Circle.exp (-θ)) ^ i * TauCeti.EuclideanSpace.sphereHomeomorphCircle
          (TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm a)) :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin 2)) = y
      rw [TauCeti.EuclideanSpace.sphereHomeomorphCircle.apply_symm_apply]
      dsimp only [a]
      rw [mul_comm, div_mul_cancel, TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm_apply_apply]
    exact Set.mem_iUnion.mpr ⟨i, xS.1, hxS_mem, hiter⟩

end IrrationalRotation

/-! ### Section 3: Classification of Planar Linear Isometry Equivalences `O(2)` -/

section OrthogonalClassification

/-- Every linear isometry equivalence of `EuclideanSpace ℝ (Fin 2)` has determinant `±1`, expressed
as `(LinearMap.det O.toLinearMap) ^ 2 = 1`. -/
theorem det_sq_eq_one_of_linearIsometryEquiv
    (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (LinearMap.det O.toLinearMap) ^ 2 = 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hdet : LinearMap.det O.toLinearMap =
      EuclideanGeometry.planarCross (O (b 0)) (O (b 1)) := by
    rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two,
      EuclideanGeometry.planarCross_def]
    simp only [LinearMap.toMatrix_apply]
    change O (b 0) 0 * O (b 1) 1 - O (b 1) 0 * O (b 0) 1 =
      O (b 0) 0 * O (b 1) 1 - O (b 0) 1 * O (b 1) 0
    ring
  have hnorm0 : ‖O (b 0)‖ = 1 := by
    rw [O.norm_map, b.orthonormal.1 0]
  have hnorm1 : ‖O (b 1)‖ = 1 := by
    rw [O.norm_map, b.orthonormal.1 1]
  have hinner : inner ℝ (O (b 0)) (O (b 1)) = 0 := by
    rw [O.inner_map_map, b.orthonormal.2 (by decide)]
  have hlag := EuclideanGeometry.planarCross_sq_add_inner_sq (O (b 0)) (O (b 1))
  rw [hinner, hnorm0, hnorm1] at hlag
  rw [hdet]
  linarith

/-- Every linear isometry equivalence of `EuclideanSpace ℝ (Fin 2)` has determinant `1` or `-1`. -/
theorem linearIsometryEquiv_det_eq_one_or_neg_one
    (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det O.toLinearMap = 1 ∨ LinearMap.det O.toLinearMap = -1 :=
  sq_eq_one_iff.mp (det_sq_eq_one_of_linearIsometryEquiv O)

/-- Every orientation-preserving linear isometry equivalence of `EuclideanSpace ℝ (Fin 2)` is a
planar rotation `EuclideanGeometry.planarRot (-θ)` for some `θ : ℝ`. -/
theorem exists_planarRot_of_det_eq_one
    (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hdet : LinearMap.det O.toLinearMap = 1) :
    ∃ θ : ℝ, O = EuclideanGeometry.planarRot (-θ) := by
  have hd_pos : 0 < LinearMap.det (O.toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)) := by
    rw [show (O.toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      O.toLinearMap from rfl, hdet]
    exact one_pos
  obtain ⟨α, hα⟩ :=
    EuclideanGeometry.stdPlanarOrientation.exists_linearIsometryEquiv_eq_of_det_pos hd_pos
  induction α using Real.Angle.induction_on with
  | _ φ =>
    refine ⟨-φ, ?_⟩
    rw [neg_neg, EuclideanGeometry.planarRot_def]
    exact hα

/-- The composition of two orientation-reversing linear isometry equivalences of
`EuclideanSpace ℝ (Fin 2)` is orientation-preserving (determinant `1`). -/
theorem det_trans_eq_one_of_det_eq_neg_one
    {O₁ O₂ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h₁ : LinearMap.det O₁.toLinearMap = -1)
    (h₂ : LinearMap.det O₂.toLinearMap = -1) :
    LinearMap.det (O₁.trans O₂).toLinearMap = 1 := by
  have hcomp : (O₁.trans O₂).toLinearMap = O₂.toLinearMap.comp O₁.toLinearMap := by
    ext v
    rfl
  rw [hcomp, LinearMap.det_comp, h₂, h₁]
  norm_num

end OrthogonalClassification

end Papers.arxiv_2410_12962
