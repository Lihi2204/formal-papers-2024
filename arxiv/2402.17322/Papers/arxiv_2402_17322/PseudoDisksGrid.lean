module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17322.Defs
public import Papers.arxiv_2402_17322.PolygonalWinding

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Grid Partition and Four-Wedge Lemma for Similarly-Sized Fat Pseudo-Disks

This module formalizes the grid partition, the four-wedge pseudo-disk crossing lemma, and the
extreme-pair (`obs-twopairs`) sparsification construction from Appendix A of Chan, He, and Xue,
*Enclosing Points with Geometric Objects* (`arXiv:2402.17322`, `main.tex:479-525`), unconditionally
under standard Lean axioms:

1. **Valid obstacles (`validObstacles`)**: restricting to obstacles disjoint from `X` preserves
   `enclosingOpt`.
2. **Grid partition (`gridCell`, `cellCenter`, `cellSpan`, `relevantNeighbors`)**: every obstacle
   assigned to grid cell `□` contains `cellCenter rMinus □` in its interior, a single grid cell
   alone never encloses any point (`single_cell_not_isEnclosed`), and intersecting obstacles lie
   within `ℓ∞`-distance `cellSpan rMinus rPlus` (`relevant_pair_bound`).
3. **Four-wedge pseudo-disk contradiction (`four_wedge_pseudoDisk_contradiction`)**: using
   continuous radial boundary distances `radialDist` and `intermediate_value_Ioo`, two convex
   bounded closed sets whose boundaries intersect at most twice cannot alternate across four rays
   from a common interior point `v`.
4. **Total order on cell-pair polylines (`exists_min_max_edge`, `sparseCellExpansion`)**: for
   every relevant pair of distinct grid cells `(□, □')`, the left-sets of 2-segment polylines
   `[z(□), o, z(□')]` are totally ordered by inclusion on `X`, so at most `4` obstacles per
   relevant pair (two extreme edges `eMin, eMax`) suffice to preserve winding numbers around every
   point of `X`.
-/

public section

namespace Papers.arxiv_2402_17322

open Bornology Complex Filter Metric Set Topology

/-! ### Filtering to obstacles disjoint from `X` -/

section ValidObstacles

/-- Subset of obstacles in `𝒪` that avoid every point in `X`. -/
noncomputable def validObstacles {ι : Type*} (X : Finset ℂ) (obj : ι → Set ℂ)
    (𝒪 : Finset ι) : Finset ι := by
  classical
  exact 𝒪.filter fun i ↦ ∀ x ∈ X, x ∉ obj i

theorem validObstacles_subset {ι : Type*} (X : Finset ℂ) (obj : ι → Set ℂ) (𝒪 : Finset ι) :
    validObstacles X obj 𝒪 ⊆ 𝒪 := by
  classical
  exact Finset.filter_subset _ _

theorem notMem_of_mem_validObstacles {ι : Type*} {X : Finset ℂ} {obj : ι → Set ℂ} {𝒪 : Finset ι}
    {i : ι} (hi : i ∈ validObstacles X obj 𝒪) {x : ℂ} (hx : x ∈ X) : x ∉ obj i := by
  classical
  exact (Finset.mem_filter.mp hi).2 x hx

theorem subset_validObstacles_of_enclosesAll {ι : Type*} {X : Finset ℂ} {obj : ι → Set ℂ}
    {𝒪 S : Finset ι} (hsub : S ⊆ 𝒪) (hencl : EnclosesAll X obj S) :
    S ⊆ validObstacles X obj 𝒪 := by
  classical
  intro i hi
  refine Finset.mem_filter.mpr ⟨hsub hi, fun x hx hxi ↦ ?_⟩
  exact ((enclosesAll_iff.mp hencl) x hx).notMem (mem_unionObjects_iff.mpr ⟨i, hi, hxi⟩)

/-- Restricting to obstacles avoiding `X` leaves `enclosingOpt` unchanged. -/
theorem enclosingOpt_validObstacles {ι : Type*} (X : Finset ℂ) (obj : ι → Set ℂ) (𝒪 : Finset ι) :
    enclosingOpt X obj (validObstacles X obj 𝒪) = enclosingOpt X obj 𝒪 := by
  rw [enclosingOpt_eq_sInf, enclosingOpt_eq_sInf]
  congr 1
  ext k
  constructor
  · rintro ⟨S, hS, hencl, rfl⟩
    exact ⟨S, hS.trans (validObstacles_subset X obj 𝒪), hencl, rfl⟩
  · rintro ⟨S, hS, hencl, rfl⟩
    exact ⟨S, subset_validObstacles_of_enclosesAll hS hencl, hencl, rfl⟩

end ValidObstacles

/-! ### Grid partition, cell centers, and bounded neighborhood size -/

section GridPartition

/-- Grid cell index of a center `c ∈ ℂ` at mesh width `rMinus / 2`. -/
noncomputable def gridCell (rMinus : ℝ) (c : ℂ) : ℤ × ℤ :=
  (⌊c.re / (rMinus / 2)⌋, ⌊c.im / (rMinus / 2)⌋)

/-- Center point of grid cell `box : ℤ × ℤ` at mesh width `rMinus / 2`. -/
noncomputable def cellCenter (rMinus : ℝ) (box : ℤ × ℤ) : ℂ :=
  ⟨((box.1 : ℝ) + 1 / 2) * (rMinus / 2), ((box.2 : ℝ) + 1 / 2) * (rMinus / 2)⟩

/-- Distinct grid cells have distinct centers whenever `0 < rMinus`. -/
theorem cellCenter_injective {rMinus : ℝ} (hr : 0 < rMinus) :
    Function.Injective (cellCenter rMinus) := by
  intro b₁ b₂ h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [cellCenter] at hre him
  have hg : rMinus / 2 ≠ 0 := by positivity
  have h1 : (b₁.1 : ℝ) = (b₂.1 : ℝ) := by
    have := mul_right_cancel₀ hg hre; linarith
  have h2 : (b₁.2 : ℝ) = (b₂.2 : ℝ) := by
    have := mul_right_cancel₀ hg him; linarith
  exact Prod.ext (Int.cast_injective h1) (Int.cast_injective h2)

/-- Every point `c` lies within distance `< rMinus / 2` of the center of `gridCell rMinus c`. -/
theorem dist_cellCenter_lt {rMinus : ℝ} (hr : 0 < rMinus) (c : ℂ) :
    dist (cellCenter rMinus (gridCell rMinus c)) c < rMinus / 2 := by
  set g : ℝ := rMinus / 2
  have hg : 0 < g := by positivity
  have hre_lo : (⌊c.re / g⌋ : ℝ) ≤ c.re / g := Int.floor_le _
  have hre_hi : c.re / g < (⌊c.re / g⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have him_lo : (⌊c.im / g⌋ : ℝ) ≤ c.im / g := Int.floor_le _
  have him_hi : c.im / g < (⌊c.im / g⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hdre : |((⌊c.re / g⌋ : ℝ) + 1 / 2) * g - c.re| ≤ g / 2 := by
    rw [abs_le]
    have h1 : (⌊c.re / g⌋ : ℝ) * g ≤ c.re := (le_div_iff₀ hg).mp hre_lo
    have h2 : c.re < ((⌊c.re / g⌋ : ℝ) + 1) * g := (div_lt_iff₀ hg).mp hre_hi
    constructor <;> linarith
  have hdim : |((⌊c.im / g⌋ : ℝ) + 1 / 2) * g - c.im| ≤ g / 2 := by
    rw [abs_le]
    have h1 : (⌊c.im / g⌋ : ℝ) * g ≤ c.im := (le_div_iff₀ hg).mp him_lo
    have h2 : c.im < ((⌊c.im / g⌋ : ℝ) + 1) * g := (div_lt_iff₀ hg).mp him_hi
    constructor <;> linarith
  rw [Complex.dist_eq]
  have hsq : ‖cellCenter rMinus (gridCell rMinus c) - c‖ ^ 2 < g ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, cellCenter, gridCell]
    have h1 : (((⌊c.re / g⌋ : ℝ) + 1 / 2) * g - c.re) ^ 2 ≤ (g / 2) ^ 2 := by
      have h' := abs_le.mp hdre
      nlinarith
    have h2 : (((⌊c.im / g⌋ : ℝ) + 1 / 2) * g - c.im) ^ 2 ≤ (g / 2) ^ 2 := by
      have h' := abs_le.mp hdim
      nlinarith
    change (((⌊c.re / g⌋ : ℝ) + 1 / 2) * g - c.re) * (((⌊c.re / g⌋ : ℝ) + 1 / 2) * g - c.re) +
      (((⌊c.im / g⌋ : ℝ) + 1 / 2) * g - c.im) * (((⌊c.im / g⌋ : ℝ) + 1 / 2) * g - c.im) < g ^ 2
    nlinarith
  nlinarith [norm_nonneg (cellCenter rMinus (gridCell rMinus c) - c)]

/-- Any obstacle containing `closedBall c rMinus` contains `cellCenter rMinus (gridCell rMinus c)`
in its interior. -/
theorem cellCenter_mem_interior {rMinus : ℝ} (hr : 0 < rMinus) {c : ℂ} {O : Set ℂ}
    (hsub : Metric.closedBall c rMinus ⊆ O) :
    cellCenter rMinus (gridCell rMinus c) ∈ interior O := by
  have hd : dist (cellCenter rMinus (gridCell rMinus c)) c < rMinus / 2 :=
    dist_cellCenter_lt hr c
  have hball : Metric.ball (cellCenter rMinus (gridCell rMinus c)) (rMinus / 2) ⊆ O := by
    intro w hw
    apply hsub
    rw [Metric.mem_closedBall]
    exact (calc dist w c ≤ dist w (cellCenter rMinus (gridCell rMinus c)) +
            dist (cellCenter rMinus (gridCell rMinus c)) c := dist_triangle _ _ _
      _ < rMinus / 2 + rMinus / 2 := add_lt_add (Metric.mem_ball.mp hw) hd
      _ = rMinus := by ring).le
  exact mem_interior.mpr
    ⟨Metric.ball (cellCenter rMinus (gridCell rMinus c)) (rMinus / 2), hball, Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity)⟩

/-- Any union of convex obstacles sharing a common point `z₀` is star-shaped around `z₀`, so its
complement has no bounded connected components: no point is enclosed. -/
theorem single_cell_not_isEnclosed {ι : Type*} {obj : ι → Set ℂ} {S : Finset ι} {z₀ : ℂ}
    (hconv : ∀ i ∈ S, Convex ℝ (obj i)) (hmem : ∀ i ∈ S, z₀ ∈ obj i) (x : ℂ) :
    ¬ IsEnclosed (unionObjects obj S) x := by
  intro hencl
  have hxnot : x ∉ unionObjects obj S := hencl.notMem
  have hbd : IsBounded (connectedComponentIn (unionObjects obj S)ᶜ x) :=
    (isEnclosed_iff_isBounded_connectedComponentIn _ _).mp hencl |>.1
  by_cases hxz : x = z₀
  · subst hxz
    obtain ⟨i, hi⟩ : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have : unionObjects obj S = ∅ := by rw [hempty, unionObjects_empty]
      rw [this] at hencl
      exact not_isEnclosed_empty x hencl
    exact hxnot (mem_unionObjects_iff.mpr ⟨i, hi, hmem i hi⟩)
  · -- Outward ray `R(t) = z₀ + t • (x - z₀)` for `t ≥ 1` stays in `(unionObjects obj S)ᶜ`.
    let ray : Set ℂ := (fun t : ℝ ↦ z₀ + t • (x - z₀)) '' Set.Ici (1 : ℝ)
    have hray_sub : ray ⊆ (unionObjects obj S)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hhit
      obtain ⟨i, hi, hit⟩ := mem_unionObjects_iff.mp hhit
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have hx_in : x ∈ obj i := by
        have hcomb : (1 - t⁻¹) • z₀ + t⁻¹ • (z₀ + t • (x - z₀)) = x := by
          rw [smul_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul, sub_smul, one_smul]
          abel
        rw [← hcomb]
        exact hconv i hi (hmem i hi) hit (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht))
          (inv_nonneg.mpr ht_pos.le) (by ring)
      exact hxnot (mem_unionObjects_iff.mpr ⟨i, hi, hx_in⟩)
    have hray_conn : IsConnected ray :=
      isConnected_Ici.image _ (by fun_prop : Continuous fun t : ℝ ↦ z₀ + t • (x - z₀)).continuousOn
    have hx_ray : x ∈ ray := ⟨1, le_refl 1, by simp⟩
    have hsub_comp : ray ⊆ connectedComponentIn (unionObjects obj S)ᶜ x :=
      hray_conn.isPreconnected.subset_connectedComponentIn hx_ray hray_sub
    obtain ⟨R, hR⟩ := (hbd.subset hsub_comp).subset_closedBall z₀
    have hne : 0 < ‖x - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
    let t : ℝ := max 1 ((max R 0 + 1) / ‖x - z₀‖)
    have ht1 : 1 ≤ t := le_max_left _ _
    have hmem_ball := hR ⟨t, ht1, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem_ball
    have hnorm : ‖z₀ + t • (x - z₀) - z₀‖ = t * ‖x - z₀‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_trans zero_le_one ht1)]
    rw [hnorm] at hmem_ball
    have hgt : max R 0 + 1 ≤ t * ‖x - z₀‖ := by
      have := mul_le_mul_of_nonneg_right (le_max_right 1 ((max R 0 + 1) / ‖x - z₀‖)) hne.le
      rwa [div_mul_cancel₀ _ hne.ne'] at this
    linarith [le_max_left R 0]

/-- Maximum `ℓ∞` grid-cell offset between two intersecting obstacles of aspect ratio
`rPlus / rMinus`. -/
noncomputable def cellSpan (rMinus rPlus : ℝ) : ℕ :=
  Nat.ceil (4 * (rPlus / rMinus) + 2)

/-- Finite set of grid cells within `ℓ∞`-distance `K` of `box`. -/
def relevantNeighbors (K : ℕ) (box : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (box.1 - K) (box.1 + K) ×ˢ Finset.Icc (box.2 - K) (box.2 + K)

theorem mem_relevantNeighbors_iff {K : ℕ} {b₁ b₂ : ℤ × ℤ} :
    b₂ ∈ relevantNeighbors K b₁ ↔ |b₁.1 - b₂.1| ≤ (K : ℤ) ∧ |b₁.2 - b₂.2| ≤ (K : ℤ) := by
  simp only [relevantNeighbors, Finset.mem_product, Finset.mem_Icc, abs_le]
  omega

/-- Each grid cell has at most `(2 * K + 1)^2` relevant neighbors. -/
theorem card_relevantNeighbors (K : ℕ) (box : ℤ × ℤ) :
    (relevantNeighbors K box).card = (2 * K + 1) ^ 2 := by
  simp only [relevantNeighbors, Finset.card_product, Int.card_Icc]
  have h : (box.1 + K + 1 - (box.1 - K)).toNat = 2 * K + 1 := by omega
  have h2 : (box.2 + K + 1 - (box.2 - K)).toNat = 2 * K + 1 := by omega
  rw [h, h2, sq]

/-- Two intersecting obstacles contained in `closedBall c₁ rPlus` and `closedBall c₂ rPlus` lie in
grid cells within `ℓ∞`-distance `cellSpan rMinus rPlus`. -/
theorem mem_relevantNeighbors_of_inter_nonempty {rMinus rPlus : ℝ} (hr : 0 < rMinus)
    {c₁ c₂ : ℂ} {O₁ O₂ : Set ℂ}
    (h1 : O₁ ⊆ Metric.closedBall c₁ rPlus) (h2 : O₂ ⊆ Metric.closedBall c₂ rPlus)
    (hne : (O₁ ∩ O₂).Nonempty) :
    gridCell rMinus c₂ ∈ relevantNeighbors (cellSpan rMinus rPlus) (gridCell rMinus c₁) := by
  obtain ⟨w, hw1, hw2⟩ := hne
  have hc12 : dist c₁ c₂ ≤ 2 * rPlus := by
    calc dist c₁ c₂ ≤ dist c₁ w + dist w c₂ := dist_triangle _ _ _
      _ = dist w c₁ + dist w c₂ := by rw [dist_comm c₁ w]
      _ ≤ rPlus + rPlus := add_le_add (Metric.mem_closedBall.mp (h1 hw1))
            (Metric.mem_closedBall.mp (h2 hw2))
      _ = 2 * rPlus := by ring
  set g : ℝ := rMinus / 2
  have hg : 0 < g := by positivity
  have hcc : dist (cellCenter rMinus (gridCell rMinus c₁))
      (cellCenter rMinus (gridCell rMinus c₂)) ≤ 2 * rPlus + rMinus := by
    calc dist (cellCenter rMinus (gridCell rMinus c₁))
          (cellCenter rMinus (gridCell rMinus c₂))
        ≤ dist (cellCenter rMinus (gridCell rMinus c₁)) c₁ + dist c₁ c₂ +
            dist c₂ (cellCenter rMinus (gridCell rMinus c₂)) := by
          linarith [dist_triangle (cellCenter rMinus (gridCell rMinus c₁)) c₁
            (cellCenter rMinus (gridCell rMinus c₂)),
            dist_triangle c₁ c₂ (cellCenter rMinus (gridCell rMinus c₂))]
      _ ≤ g + 2 * rPlus + g := by
          rw [dist_comm c₂]
          have hd1 : dist (cellCenter rMinus (gridCell rMinus c₁)) c₁ < g :=
            dist_cellCenter_lt hr c₁
          have hd2 : dist (cellCenter rMinus (gridCell rMinus c₂)) c₂ < g :=
            dist_cellCenter_lt hr c₂
          linarith
      _ = 2 * rPlus + rMinus := by simp only [g]; ring
  rw [mem_relevantNeighbors_iff]
  have hre_dist : |((gridCell rMinus c₁).1 : ℝ) - ((gridCell rMinus c₂).1 : ℝ)| * g ≤
      2 * rPlus + rMinus := by
    have h1 : |((cellCenter rMinus (gridCell rMinus c₁) -
        cellCenter rMinus (gridCell rMinus c₂)).re)| ≤
        dist (cellCenter rMinus (gridCell rMinus c₁))
          (cellCenter rMinus (gridCell rMinus c₂)) := by
      rw [Complex.dist_eq]
      exact Complex.abs_re_le_norm _
    have h2 : (cellCenter rMinus (gridCell rMinus c₁) -
        cellCenter rMinus (gridCell rMinus c₂)).re =
        (((gridCell rMinus c₁).1 : ℝ) - ((gridCell rMinus c₂).1 : ℝ)) * g := by
      simp only [Complex.sub_re, cellCenter, g]; ring
    rw [h2, abs_mul, abs_of_pos hg] at h1
    exact h1.trans hcc
  have him_dist : |((gridCell rMinus c₁).2 : ℝ) - ((gridCell rMinus c₂).2 : ℝ)| * g ≤
      2 * rPlus + rMinus := by
    have h1 : |((cellCenter rMinus (gridCell rMinus c₁) -
        cellCenter rMinus (gridCell rMinus c₂)).im)| ≤
        dist (cellCenter rMinus (gridCell rMinus c₁))
          (cellCenter rMinus (gridCell rMinus c₂)) := by
      rw [Complex.dist_eq]
      exact Complex.abs_im_le_norm _
    have h2 : (cellCenter rMinus (gridCell rMinus c₁) -
        cellCenter rMinus (gridCell rMinus c₂)).im =
        (((gridCell rMinus c₁).2 : ℝ) - ((gridCell rMinus c₂).2 : ℝ)) * g := by
      simp only [Complex.sub_im, cellCenter, g]; ring
    rw [h2, abs_mul, abs_of_pos hg] at h1
    exact h1.trans hcc
  have hratio : (2 * rPlus + rMinus) / g = 4 * (rPlus / rMinus) + 2 := by
    simp only [g]; field_simp [hr.ne']; ring
  constructor
  · have h1 : |((gridCell rMinus c₁).1 : ℝ) - ((gridCell rMinus c₂).1 : ℝ)| ≤
        (cellSpan rMinus rPlus : ℝ) := by
      calc |((gridCell rMinus c₁).1 : ℝ) - ((gridCell rMinus c₂).1 : ℝ)|
          ≤ (2 * rPlus + rMinus) / g := (le_div_iff₀ hg).mpr hre_dist
        _ = 4 * (rPlus / rMinus) + 2 := hratio
        _ ≤ (cellSpan rMinus rPlus : ℝ) := Nat.le_ceil _
    exact_mod_cast h1
  · have h2 : |((gridCell rMinus c₁).2 : ℝ) - ((gridCell rMinus c₂).2 : ℝ)| ≤
        (cellSpan rMinus rPlus : ℝ) := by
      calc |((gridCell rMinus c₁).2 : ℝ) - ((gridCell rMinus c₂).2 : ℝ)|
          ≤ (2 * rPlus + rMinus) / g := (le_div_iff₀ hg).mpr him_dist
        _ = 4 * (rPlus / rMinus) + 2 := hratio
        _ ≤ (cellSpan rMinus rPlus : ℝ) := Nat.le_ceil _
    exact_mod_cast h2

end GridPartition

/-! ### Radial boundary distance and four-wedge pseudo-disk contradiction -/

section FourWedge

private noncomputable def unitDir (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

private theorem norm_unitDir (θ : ℝ) : ‖unitDir θ‖ = 1 := by
  simp [unitDir]

private theorem continuous_unitDir : Continuous unitDir := by
  unfold unitDir
  fun_prop

/-- Radial distance from an interior point `v` of a convex bounded closed set `O` to `frontier O`
in direction `θ`. -/
noncomputable def radialDist (O : Set ℂ) (v : ℂ) (θ : ℝ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ v + (t : ℂ) * unitDir θ ∈ O}

private theorem radialDist_bddAbove {O : Set ℂ} {v : ℂ} {R : ℝ}
    (hR : O ⊆ Metric.closedBall v R) (θ : ℝ) :
    BddAbove {t : ℝ | 0 ≤ t ∧ v + (t : ℂ) * unitDir θ ∈ O} := by
  refine ⟨max R 0, fun t ⟨ht0, htO⟩ ↦ ?_⟩
  have hd := Metric.mem_closedBall.mp (hR htO)
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0,
    norm_unitDir, mul_one] at hd
  exact hd.trans (le_max_left R 0)

private theorem radialDist_ge_of_mem {O : Set ℂ} {v : ℂ} {R : ℝ}
    (hR : O ⊆ Metric.closedBall v R) {θ t : ℝ} (ht0 : 0 ≤ t)
    (htO : v + (t : ℂ) * unitDir θ ∈ O) :
    t ≤ radialDist O v θ :=
  le_csSup (radialDist_bddAbove hR θ) ⟨ht0, htO⟩

private theorem radialDist_bounds {O : Set ℂ} {v : ℂ} {ε R : ℝ} (hε : 0 < ε)
    (hball : Metric.closedBall v ε ⊆ O) (hR : O ⊆ Metric.closedBall v R) (θ : ℝ) :
    ε ≤ radialDist O v θ ∧ radialDist O v θ ≤ R := by
  have hε_mem : v + (ε : ℂ) * unitDir θ ∈ O := by
    apply hball
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hε.le, norm_unitDir, mul_one]
  refine ⟨radialDist_ge_of_mem hR hε.le hε_mem, ?_⟩
  refine csSup_le ⟨ε, hε.le, hε_mem⟩ fun t ⟨ht0, htO⟩ ↦ ?_
  have hd := Metric.mem_closedBall.mp (hR htO)
  rwa [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0,
    norm_unitDir, mul_one] at hd

private theorem radialDist_mem {O : Set ℂ} {v : ℂ} {ε R : ℝ} (hε : 0 < ε)
    (hclosed : IsClosed O) (hball : Metric.closedBall v ε ⊆ O) (hR : O ⊆ Metric.closedBall v R)
    (θ : ℝ) :
    v + (radialDist O v θ : ℂ) * unitDir θ ∈ O := by
  have hne : {t : ℝ | 0 ≤ t ∧ v + (t : ℂ) * unitDir θ ∈ O}.Nonempty := by
    refine ⟨ε, hε.le, hball ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hε.le, norm_unitDir, mul_one]
  have hcl : IsClosed {t : ℝ | 0 ≤ t ∧ v + (t : ℂ) * unitDir θ ∈ O} := by
    have h1 : IsClosed {t : ℝ | (0 : ℝ) ≤ t} := isClosed_Ici
    have h2 : IsClosed {t : ℝ | v + (t : ℂ) * unitDir θ ∈ O} :=
      hclosed.preimage (by fun_prop : Continuous fun t : ℝ ↦ v + (t : ℂ) * unitDir θ)
    exact h1.inter h2
  exact (hcl.csSup_mem hne (radialDist_bddAbove hR θ)).2

private theorem radialDist_mem_frontier {O : Set ℂ} {v : ℂ} {ε R : ℝ} (hε : 0 < ε)
    (hclosed : IsClosed O) (hball : Metric.closedBall v ε ⊆ O) (hR : O ⊆ Metric.closedBall v R)
    (θ : ℝ) :
    v + (radialDist O v θ : ℂ) * unitDir θ ∈ frontier O := by
  have hmem := radialDist_mem hε hclosed hball hR θ
  rw [frontier, hclosed.closure_eq]
  refine ⟨hmem, fun hint ↦ ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
  have hr_pos : 0 < radialDist O v θ := lt_of_lt_of_le hε (radialDist_bounds hε hball hR θ).1
  have hbig : v + ((radialDist O v θ + δ / 2 : ℝ) : ℂ) * unitDir θ ∈ O := by
    apply interior_subset
    apply hsub
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : v + ((radialDist O v θ + δ / 2 : ℝ) : ℂ) * unitDir θ -
        (v + (radialDist O v θ : ℂ) * unitDir θ) = ((δ / 2 : ℝ) : ℂ) * unitDir θ := by
      push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_unitDir,
      mul_one]
    linarith
  have hle := radialDist_ge_of_mem hR (by linarith) hbig
  linarith

private theorem mem_iff_le_radialDist {O : Set ℂ} {v : ℂ} {ε R : ℝ} (hε : 0 < ε)
    (hconv : Convex ℝ O) (hclosed : IsClosed O)
    (hball : Metric.closedBall v ε ⊆ O) (hR : O ⊆ Metric.closedBall v R)
    {θ t : ℝ} (ht0 : 0 ≤ t) :
    v + (t : ℂ) * unitDir θ ∈ O ↔ t ≤ radialDist O v θ := by
  constructor
  · exact radialDist_ge_of_mem hR ht0
  · intro hle
    set r := radialDist O v θ
    have hr_pos : 0 < r := lt_of_lt_of_le hε (radialDist_bounds hε hball hR θ).1
    have hv : v ∈ O := hball (Metric.mem_closedBall_self hε.le)
    have hr_mem : v + (r : ℂ) * unitDir θ ∈ O := radialDist_mem hε hclosed hball hR θ
    have hcomb : (1 - t / r) • v + (t / r) • (v + (r : ℂ) * unitDir θ) =
        v + (t : ℂ) * unitDir θ := by
      simp only [Complex.real_smul]
      have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      push_cast
      field_simp [hne]
      ring
    rw [← hcomb]
    exact hconv hv hr_mem (sub_nonneg.mpr ((div_le_one hr_pos).mpr hle))
      (div_nonneg ht0 hr_pos.le) (by ring)

private theorem continuous_radialDist {O : Set ℂ} {v : ℂ} {ε R : ℝ} (hε : 0 < ε)
    (hconv : Convex ℝ O) (hclosed : IsClosed O)
    (hball : Metric.closedBall v ε ⊆ O) (hR : O ⊆ Metric.closedBall v R) :
    Continuous (radialDist O v) := by
  -- Prove the quantitative Lipschitz bound in `unitDir θ`:
  -- `|r(θ₁) - r(θ₂)| ≤ (R^2 / ε) * ‖unitDir θ₁ - unitDir θ₂‖`.
  have hstep : ∀ θ₁ θ₂ : ℝ,
      radialDist O v θ₁ - radialDist O v θ₂ ≤
        (R ^ 2 / ε) * ‖unitDir θ₁ - unitDir θ₂‖ := by
    intro θ₁ θ₂
    set r₁ := radialDist O v θ₁
    set r₂ := radialDist O v θ₂
    have ⟨hr1_lo, hr1_hi⟩ := radialDist_bounds hε hball hR θ₁
    have hr1_pos : 0 < r₁ := lt_of_lt_of_le hε hr1_lo
    have hR_nonneg : 0 ≤ R := le_trans hr1_pos.le hr1_hi
    by_cases heq : unitDir θ₁ = unitDir θ₂
    · have hreq : r₁ = r₂ := by simp only [r₁, r₂, radialDist, heq]
      rw [hreq, sub_self, heq, sub_self, norm_zero, mul_zero]
    · set d : ℝ := ‖unitDir θ₂ - unitDir θ₁‖
      have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm heq))
      set δ : ℝ := r₁ * d / ε
      have hδ_pos : 0 < δ := by positivity
      have hp : v + (r₁ : ℂ) * unitDir θ₁ ∈ O := radialDist_mem hε hclosed hball hR θ₁
      set w : ℂ := v + ((ε / d : ℝ) : ℂ) * (unitDir θ₂ - unitDir θ₁)
      have hw : w ∈ O := by
        apply hball
        rw [Metric.mem_closedBall, dist_eq_norm, show w - v =
          ((ε / d : ℝ) : ℂ) * (unitDir θ₂ - unitDir θ₁) by simp [w], norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        change (ε / d) * d ≤ ε
        rw [div_mul_cancel₀ _ hd_pos.ne']
      have hq_mem : v + ((r₁ / (1 + δ) : ℝ) : ℂ) * unitDir θ₂ ∈ O := by
        have hcomb : (1 / (1 + δ)) • (v + (r₁ : ℂ) * unitDir θ₁) +
            (δ / (1 + δ)) • w = v + ((r₁ / (1 + δ) : ℝ) : ℂ) * unitDir θ₂ := by
          simp only [w, Complex.real_smul]
          have h1d : (1 + δ : ℂ) ≠ 0 := by
            exact_mod_cast (by linarith : (1 : ℝ) + δ ≠ 0)
          have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
          have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
          have hδeq : (δ : ℂ) = (r₁ : ℂ) * (d : ℂ) / (ε : ℂ) := by
            simp only [δ]; push_cast; rfl
          have hεrd : (ε : ℂ) + (r₁ : ℂ) * (d : ℂ) ≠ 0 := by
            exact_mod_cast (by positivity : (0 : ℝ) < ε + r₁ * d).ne'
          push_cast
          rw [hδeq]
          field_simp [hεrd, hεc, hdc]
          ring
        rw [← hcomb]
        refine hconv hp hw (by positivity) (by positivity) ?_
        field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]
      have hle_r2 : r₁ / (1 + δ) ≤ r₂ :=
        radialDist_ge_of_mem hR (by positivity) hq_mem
      have hdiff : r₁ - r₂ ≤ r₁ * δ := by
        have h1 : r₁ - r₁ / (1 + δ) = r₁ * δ / (1 + δ) := by
          field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]; ring
        have h2 : r₁ * δ / (1 + δ) ≤ r₁ * δ :=
          div_le_self (by positivity) (by linarith)
        linarith
      have hbd : r₁ * δ ≤ (R ^ 2 / ε) * d := by
        have hsq : r₁ ^ 2 ≤ R ^ 2 := by nlinarith
        have : r₁ * δ = (r₁ ^ 2 / ε) * d := by simp only [δ]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq hε.le) hd_pos.le
      have hdsym : d = ‖unitDir θ₁ - unitDir θ₂‖ := norm_sub_rev _ _
      rw [← hdsym]
      linarith
  rw [Metric.continuous_iff]
  intro θ η hη
  have hK_pos : 0 < R ^ 2 / ε + 1 := by positivity
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp continuous_unitDir θ (η / (R ^ 2 / ε + 1))
    (by positivity)
  refine ⟨δ, hδ, fun θ' hθ' ↦ ?_⟩
  have hu := hcont θ' hθ'
  rw [Real.dist_eq, abs_lt]
  rw [Complex.dist_eq] at hu
  have h1 := hstep θ' θ
  have h2 := hstep θ θ'
  rw [norm_sub_rev (unitDir θ) (unitDir θ')] at h2
  have hmul : (R ^ 2 / ε) * ‖unitDir θ' - unitDir θ‖ < η := by
    have hlt1 : (R ^ 2 / ε) * ‖unitDir θ' - unitDir θ‖ ≤
        (R ^ 2 / ε + 1) * ‖unitDir θ' - unitDir θ‖ := by
      nlinarith [norm_nonneg (unitDir θ' - unitDir θ)]
    have hlt2 : (R ^ 2 / ε + 1) * ‖unitDir θ' - unitDir θ‖ < η := by
      have := mul_lt_mul_of_pos_left hu hK_pos
      rwa [mul_div_cancel₀ _ hK_pos.ne'] at this
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Signed 2D cross product `u.re * v.im - u.im * v.re` (twice the signed area of `△(0, u, v)`). -/
def det2 (u v : ℂ) : ℝ :=
  u.re * v.im - u.im * v.re

/-- Coordinate expansion of `det2`. -/
theorem det2_apply (u v : ℂ) : det2 u v = u.re * v.im - u.im * v.re := by
  rfl

/-- **Four-wedge pseudo-disk contradiction (`main.tex:518-524`)**: if two bounded closed convex sets
`O` and `P'` share an interior point `v ∈ interior O ∩ interior P'`, and two non-collinear segments
`[z, o] ⊆ O` and `[z', p] ⊆ P'` cross at `v` with `z, o ∉ P'` and `z', p ∉ O`, then
`frontier O ∩ frontier P'` contains at least 4 distinct points, contradicting `ncard ≤ 2`. -/
theorem four_wedge_pseudoDisk_contradiction {O P' : Set ℂ} {v z o z' p : ℂ}
    (hO_conv : Convex ℝ O) (hO_closed : IsClosed O) (hO_bd : IsBounded O)
    (hP_conv : Convex ℝ P') (hP_closed : IsClosed P') (hP_bd : IsBounded P')
    (hfin : (frontier O ∩ frontier P').Finite)
    (hcard : (frontier O ∩ frontier P').ncard ≤ 2)
    (hvO : v ∈ interior O) (hvP : v ∈ interior P')
    (hzO : z ∈ O) (hoO : o ∈ O) (hz'P : z' ∈ P') (hpP : p ∈ P')
    (hzP : z ∉ P') (hoP : o ∉ P') (hz'O : z' ∉ O) (hpO : p ∉ O)
    (hvo : v ∈ openSegment ℝ z o) (hvp : v ∈ openSegment ℝ z' p)
    (hnoncol : det2 (o - z) (p - z') ≠ 0) : False := by
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp isOpen_interior v hvO
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp isOpen_interior v hvP
  set ε : ℝ := min ε₁ ε₂ / 2
  have hε : 0 < ε := by positivity
  have hcbO : Metric.closedBall v ε ⊆ O := fun w hw ↦
    interior_subset (hball₁ (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hw)
      (by simp only [ε]; linarith [min_le_left ε₁ ε₂]))))
  have hcbP : Metric.closedBall v ε ⊆ P' := fun w hw ↦
    interior_subset (hball₂ (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hw)
      (by simp only [ε]; linarith [min_le_right ε₁ ε₂]))))
  obtain ⟨R₁, hR₁⟩ := hO_bd.subset_closedBall v
  obtain ⟨R₂, hR₂⟩ := hP_bd.subset_closedBall v
  set R : ℝ := max R₁ R₂
  have hRO : O ⊆ Metric.closedBall v R :=
    hR₁.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hRP : P' ⊆ Metric.closedBall v R :=
    hR₂.trans (Metric.closedBall_subset_closedBall (le_max_right _ _))
  -- Helper: a ray `v + t • unitDir θ` with `t > 0` hitting `O \ P'` makes `r_O θ > r_P' θ`.
  let f : ℝ → ℝ := fun θ ↦ radialDist O v θ - radialDist P' v θ
  have hf_cont : Continuous f :=
    (continuous_radialDist hε hO_conv hO_closed hcbO hRO).sub
      (continuous_radialDist hε hP_conv hP_closed hcbP hRP)
  have hf_pos : ∀ {θ t : ℝ}, 0 < t → v + (t : ℂ) * unitDir θ ∈ O →
      v + (t : ℂ) * unitDir θ ∉ P' → 0 < f θ := by
    intro θ t ht hO hnotP
    have h1 : t ≤ radialDist O v θ :=
      (mem_iff_le_radialDist hε hO_conv hO_closed hcbO hRO ht.le).mp hO
    have h2 : radialDist P' v θ < t := by
      by_contra hge; push Not at hge
      exact hnotP ((mem_iff_le_radialDist hε hP_conv hP_closed hcbP hRP ht.le).mpr hge)
    dsimp only [f]; linarith
  have hf_neg : ∀ {θ t : ℝ}, 0 < t → v + (t : ℂ) * unitDir θ ∈ P' →
      v + (t : ℂ) * unitDir θ ∉ O → f θ < 0 := by
    intro θ t ht hP hnotO
    have h1 : t ≤ radialDist P' v θ :=
      (mem_iff_le_radialDist hε hP_conv hP_closed hcbP hRP ht.le).mp hP
    have h2 : radialDist O v θ < t := by
      by_contra hge; push Not at hge
      exact hnotO ((mem_iff_le_radialDist hε hO_conv hO_closed hcbO hRO ht.le).mpr hge)
    dsimp only [f]; linarith
  -- Extract opposite rays from `v ∈ openSegment ℝ z o` and `v ∈ openSegment ℝ z' p`.
  have hzv : z - v ≠ 0 := by
    intro h0; exact hzP (by rw [sub_eq_zero.mp h0]; exact interior_subset hvP)
  have hov : o - v ≠ 0 := by
    intro h0; exact hoP (by rw [sub_eq_zero.mp h0]; exact interior_subset hvP)
  have hz'v : z' - v ≠ 0 := by
    intro h0; exact hz'O (by rw [sub_eq_zero.mp h0]; exact interior_subset hvO)
  have hpv : p - v ≠ 0 := by
    intro h0; exact hpO (by rw [sub_eq_zero.mp h0]; exact interior_subset hvO)
  -- Express `o - v = -c₁ * (z - v)` and `p - v = -c₂ * (z' - v)` with `c₁, c₂ > 0`.
  have hopp_o : ∃ c : ℝ, 0 < c ∧ o - v = -(c : ℂ) * (z - v) := by
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hvo
    refine ⟨a / b, div_pos ha hb, ?_⟩
    have hv1 : (a : ℂ) * z + (b : ℂ) * o = v := by
      simpa [Complex.real_smul] using hcomb
    have habc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    push_cast
    field_simp [hbc]
    linear_combination hv1 - v * habc
  have hopp_p : ∃ c : ℝ, 0 < c ∧ p - v = -(c : ℂ) * (z' - v) := by
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hvp
    refine ⟨a / b, div_pos ha hb, ?_⟩
    have hv1 : (a : ℂ) * z' + (b : ℂ) * p = v := by
      simpa [Complex.real_smul] using hcomb
    have habc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    push_cast
    field_simp [hbc]
    linear_combination hv1 - v * habc
  obtain ⟨c₁, hc₁, ho_eq⟩ := hopp_o
  obtain ⟨c₂, hc₂, hp_eq⟩ := hopp_p
  -- Set angles `θ₁ = arg (z - v)` and `θ₂ = arg (z' - v)`.
  set θ₁ : ℝ := Complex.arg (z - v)
  have hz_ray : v + (‖z - v‖ : ℂ) * unitDir θ₁ = z := by
    simp only [unitDir, θ₁, Complex.norm_mul_exp_arg_mul_I]; ring
  have ho_ray : v + (c₁ * ‖z - v‖ : ℂ) * unitDir (θ₁ + Real.pi) = o := by
    have hpi : unitDir (θ₁ + Real.pi) = -unitDir θ₁ := by
      simp only [unitDir, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [hpi]
    have hnorm := Complex.norm_mul_exp_arg_mul_I (z - v)
    change (‖z - v‖ : ℂ) * unitDir θ₁ = z - v at hnorm
    linear_combination -ho_eq - (c₁ : ℂ) * hnorm
  have hf_θ1 : 0 < f θ₁ := hf_pos (norm_pos_iff.mpr hzv) (hz_ray.symm ▸ hzO) (hz_ray.symm ▸ hzP)
  have hf_θ1pi : 0 < f (θ₁ + Real.pi) :=
    hf_pos (mul_pos hc₁ (norm_pos_iff.mpr hzv))
      (by rw [Complex.ofReal_mul, ho_ray]; exact hoO)
      (by rw [Complex.ofReal_mul, ho_ray]; exact hoP)
  -- Express `z' - v` relative to `unitDir θ₁`.
  set δ : ℝ := Complex.arg ((z' - v) / unitDir θ₁)
  have hu1_ne : unitDir θ₁ ≠ 0 := Complex.exp_ne_zero _
  have hdiv_ne : (z' - v) / unitDir θ₁ ≠ 0 := div_ne_zero hz'v hu1_ne
  have hδ_ne0 : δ ≠ 0 ∧ δ ≠ Real.pi := by
    have hdet_ne : det2 (z - v) (z' - v) ≠ 0 := by
      intro h0
      apply hnoncol
      have hoz : o - z = -((c₁ + 1 : ℝ) : ℂ) * (z - v) := by push_cast; linear_combination ho_eq
      have hpz : p - z' = -((c₂ + 1 : ℝ) : ℂ) * (z' - v) := by push_cast; linear_combination hp_eq
      rw [hoz, hpz]
      simp only [det2, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im]
      dsimp only [det2] at h0
      linear_combination (c₁ + 1) * (c₂ + 1) * h0
    have h_ratio_im : ((z' - v) / unitDir θ₁).im ≠ 0 := by
      have hmul : (z' - v) / unitDir θ₁ =
          ((‖z - v‖ : ℝ) : ℂ) * ((z' - v) / (z - v)) := by
        have hnorm : (‖z - v‖ : ℂ) * unitDir θ₁ = z - v :=
          Complex.norm_mul_exp_arg_mul_I (z - v)
        have hnv : ((‖z - v‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hzv).ne'
        calc (z' - v) / unitDir θ₁
            = (((‖z - v‖ : ℝ) : ℂ) * (z' - v)) /
                (((‖z - v‖ : ℝ) : ℂ) * unitDir θ₁) := (mul_div_mul_left _ _ hnv).symm
          _ = ((‖z - v‖ : ℝ) : ℂ) * ((z' - v) / (z - v)) := by rw [hnorm, mul_div_assoc]
      intro him0
      have hdiv_im : ((z' - v) / (z - v)).im = 0 := by
        rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him0
        exact (mul_eq_zero.mp him0).resolve_left (norm_pos_iff.mpr hzv).ne'
      apply hdet_ne
      rw [Complex.div_im] at hdiv_im
      have hnsq : Complex.normSq (z - v) ≠ 0 := (Complex.normSq_pos.mpr hzv).ne'
      have hnum : (z' - v).im * (z - v).re - (z' - v).re * (z - v).im = 0 := by
        rw [← sub_div] at hdiv_im
        exact (div_eq_zero_iff.mp hdiv_im).resolve_right hnsq
      dsimp only [det2]; linarith
    refine ⟨fun h0 ↦ h_ratio_im ?_, fun hpi ↦ h_ratio_im ?_⟩
    · have := Complex.norm_mul_exp_arg_mul_I ((z' - v) / unitDir θ₁)
      rw [show Complex.arg ((z' - v) / unitDir θ₁) = 0 from h0] at this
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at this
      rw [← this, Complex.ofReal_im]
    · have := Complex.norm_mul_exp_arg_mul_I ((z' - v) / unitDir θ₁)
      rw [show Complex.arg ((z' - v) / unitDir θ₁) = Real.pi from hpi] at this
      simp only [Complex.exp_pi_mul_I, mul_neg, mul_one] at this
      rw [← this, Complex.neg_im, Complex.ofReal_im, neg_zero]
  have hz'_ray : v + (‖z' - v‖ : ℂ) * unitDir (θ₁ + δ) = z' := by
    have h1 := Complex.norm_mul_exp_arg_mul_I ((z' - v) / unitDir θ₁)
    rw [norm_div, norm_unitDir, div_one] at h1
    have hexp : unitDir (θ₁ + δ) = unitDir θ₁ * Complex.exp ((δ : ℂ) * Complex.I) := by
      simp only [unitDir, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [hexp]
    have h2 : (‖z' - v‖ : ℂ) * (unitDir θ₁ * Complex.exp ((δ : ℂ) * Complex.I)) = z' - v := by
      calc (‖z' - v‖ : ℂ) * (unitDir θ₁ * Complex.exp ((δ : ℂ) * Complex.I))
          = unitDir θ₁ * ((‖z' - v‖ : ℂ) * Complex.exp ((δ : ℂ) * Complex.I)) := by ring
        _ = unitDir θ₁ * ((z' - v) / unitDir θ₁) := by rw [h1]
        _ = z' - v := mul_div_cancel₀ _ hu1_ne
    linear_combination h2
  have hp_ray : v + (c₂ * ‖z' - v‖ : ℂ) * unitDir (θ₁ + δ + Real.pi) = p := by
    have hpi : unitDir (θ₁ + δ + Real.pi) = -unitDir (θ₁ + δ) := by
      simp only [unitDir, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [hpi]
    linear_combination -hp_eq - (c₂ : ℂ) * (by linear_combination hz'_ray :
      (‖z' - v‖ : ℂ) * unitDir (θ₁ + δ) = z' - v)
  have hf_z' : f (θ₁ + δ) < 0 :=
    hf_neg (norm_pos_iff.mpr hz'v) (hz'_ray.symm ▸ hz'P) (hz'_ray.symm ▸ hz'O)
  have hf_p : f (θ₁ + δ + Real.pi) < 0 :=
    hf_neg (mul_pos hc₂ (norm_pos_iff.mpr hz'v))
      (by rw [Complex.ofReal_mul, hp_ray]; exact hpP)
      (by rw [Complex.ofReal_mul, hp_ray]; exact hpO)
  -- Pick `γ ∈ (0, π)` so that `f (θ₁ + γ) < 0` and `f (θ₁ + γ + π) < 0`.
  have hδ_range : -Real.pi < δ ∧ δ ≤ Real.pi :=
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hper : ∀ θ : ℝ, f (θ + 2 * Real.pi) = f θ := by
    intro θ
    have hu : unitDir (θ + 2 * Real.pi) = unitDir θ := by
      simp only [unitDir, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul,
        Complex.exp_add]
      rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I = 2 * Real.pi * Complex.I by ring,
        Complex.exp_two_pi_mul_I, mul_one]
    simp only [f, radialDist, hu]
  obtain ⟨γ, hγ_pos, hγ_lt, hf_g1, hf_g2⟩ :
      ∃ γ : ℝ, 0 < γ ∧ γ < Real.pi ∧ f (θ₁ + γ) < 0 ∧ f (θ₁ + γ + Real.pi) < 0 := by
    rcases lt_or_gt_of_ne hδ_ne0.1 with hneg | hpos
    · refine ⟨δ + Real.pi, by linarith, by linarith, ?_, ?_⟩
      · simpa [add_assoc] using hf_p
      · have heq : θ₁ + (δ + Real.pi) + Real.pi = (θ₁ + δ) + 2 * Real.pi := by ring
        rw [heq, hper]; exact hf_z'
    · exact ⟨δ, hpos, lt_of_le_of_ne hδ_range.2 hδ_ne0.2, hf_z', hf_p⟩
  -- Four strictly ordered angles with alternating signs of `f`.
  let α₁ := θ₁
  let α₂ := θ₁ + γ
  let α₃ := θ₁ + Real.pi
  let α₄ := θ₁ + γ + Real.pi
  let α₅ := θ₁ + 2 * Real.pi
  have hf_5 : 0 < f α₅ := by simpa [α₅, hper] using hf_θ1
  obtain ⟨φ₁, hφ₁, h0₁⟩ :=
    intermediate_value_Ioo' (by linarith : α₁ ≤ α₂) hf_cont.continuousOn ⟨hf_g1, hf_θ1⟩
  obtain ⟨φ₂, hφ₂, h0₂⟩ :=
    intermediate_value_Ioo (by linarith : α₂ ≤ α₃) hf_cont.continuousOn ⟨hf_g1, hf_θ1pi⟩
  obtain ⟨φ₃, hφ₃, h0₃⟩ :=
    intermediate_value_Ioo' (by linarith : α₃ ≤ α₄) hf_cont.continuousOn ⟨hf_g2, hf_θ1pi⟩
  obtain ⟨φ₄, hφ₄, h0₄⟩ :=
    intermediate_value_Ioo (by linarith : α₄ ≤ α₅) hf_cont.continuousOn ⟨hf_g2, hf_5⟩
  -- Map each `φ_k` to `w_k = v + r_O(φ_k) * unitDir φ_k ∈ frontier O ∩ frontier P'`.
  let pt : ℝ → ℂ := fun φ ↦ v + (radialDist O v φ : ℂ) * unitDir φ
  have hpt_mem : ∀ {φ : ℝ}, f φ = 0 → pt φ ∈ frontier O ∩ frontier P' := by
    intro φ h0
    have heq : radialDist O v φ = radialDist P' v φ := sub_eq_zero.mp h0
    refine ⟨radialDist_mem_frontier hε hO_closed hcbO hRO φ, ?_⟩
    simpa [pt, heq] using radialDist_mem_frontier hε hP_closed hcbP hRP φ
  have hpt_ne : ∀ {a b : ℝ}, a < b → b < a + 2 * Real.pi → pt a ≠ pt b := by
    intro a b hab hlt heq
    have hsub : (radialDist O v a : ℂ) * unitDir a = (radialDist O v b : ℂ) * unitDir b :=
      add_left_cancel heq
    have hna : 0 < radialDist O v a := lt_of_lt_of_le hε (radialDist_bounds hε hcbO hRO a).1
    have hnb : 0 < radialDist O v b := lt_of_lt_of_le hε (radialDist_bounds hε hcbO hRO b).1
    have hnorm_eq : radialDist O v a = radialDist O v b := by
      have h := congrArg norm hsub
      simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hna.le,
        Real.norm_of_nonneg hnb.le, norm_unitDir] using h
    rw [hnorm_eq] at hsub
    have hu_eq : unitDir a = unitDir b :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hnb.ne') hsub
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hu_eq
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
      Complex.im_ofNat, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at him
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have h1 : (n : ℝ) * (2 * Real.pi) < 0 := by linarith
    have h2 : -(2 * Real.pi) < (n : ℝ) * (2 * Real.pi) := by linarith
    have hn_lt : (n : ℝ) < 0 := by nlinarith
    have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith
    have hni1 : n < 0 := by exact_mod_cast hn_lt
    have hni2 : (-1 : ℤ) < n := by exact_mod_cast hn_gt
    omega
  have h12 : pt φ₁ ≠ pt φ₂ := hpt_ne (lt_trans hφ₁.2 hφ₂.1) (by linarith [hφ₁.1, hφ₂.2])
  have h13 : pt φ₁ ≠ pt φ₃ := hpt_ne (by linarith [hφ₁.2, hφ₃.1]) (by linarith [hφ₁.1, hφ₃.2])
  have h14 : pt φ₁ ≠ pt φ₄ := hpt_ne (by linarith [hφ₁.2, hφ₄.1]) (by linarith [hφ₁.1, hφ₄.2])
  have h23 : pt φ₂ ≠ pt φ₃ := hpt_ne (lt_trans hφ₂.2 hφ₃.1) (by linarith [hφ₂.1, hφ₃.2])
  have h24 : pt φ₂ ≠ pt φ₄ := hpt_ne (by linarith [hφ₂.2, hφ₄.1]) (by linarith [hφ₂.1, hφ₄.2])
  have h34 : pt φ₃ ≠ pt φ₄ := hpt_ne (lt_trans hφ₃.2 hφ₄.1) (by linarith [hφ₃.1, hφ₄.2])
  let S4 : Finset ℂ := {pt φ₁, pt φ₂, pt φ₃, pt φ₄}
  have hS4_card : S4.card = 4 := by
    simp [S4, h12, h13, h14, h23, h24, h34]
  have hS4_sub : (S4 : Set ℂ) ⊆ frontier O ∩ frontier P' := by
    intro w hw
    simp only [S4, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hpt_mem h0₁
    · exact hpt_mem h0₂
    · exact hpt_mem h0₃
    · exact hpt_mem h0₄
  have hge4 : 4 ≤ (frontier O ∩ frontier P').ncard := by
    rw [← hS4_card, ← Set.ncard_coe_finset S4]
    exact Set.ncard_le_ncard hS4_sub hfin
  omega

end FourWedge


end Papers.arxiv_2402_17322
