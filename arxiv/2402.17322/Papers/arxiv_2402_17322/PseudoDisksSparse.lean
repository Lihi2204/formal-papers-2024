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

public import Papers.arxiv_2402_17322.FlowRounding
public import Papers.arxiv_2402_17322.PseudoDisksTwoPairs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Straight-Line Reduction for Similarly-Sized Fat Pseudo-Disks

This module proves the sparsification reduction (`exists_sparse_segments_for_fatPseudoDisks`)
underlying Appendix A of Chan, He, and Xue, *Enclosing Points with Geometric Objects*
(`arXiv:2402.17322`, `main.tex:479-528`), unconditionally under standard Lean axioms:

1. **Compactness near-intersection lemma**: two compact sets `A, B ⊆ ℂ` at distance `< δ(ε)`
   contain a common intersection point within distance `< ε`.
2. **Fine-grid square boundary circulation**: for any `x` enclosed by `K = unionObjects obj S`,
   the boundary of the fine `h`-grid squares inside `connectedComponentIn Kᶜ x` forms an integral
   circulation of winding number `1` around `x` whose every vertex lies within `2 * h` of `K`.
3. **Sparse cell-center replacement**: deforming each grid boundary edge to the 2-segment polyline
   `[z(□), mid e, z(□')]` and replacing every relevant cell-pair transition by one of its two
   extreme pairs `eMin, eMax` from `exists_min_max_edge` yields a sparse straight-line family
   `L` of size `≤ 4 * D * |𝒪|` and maximum intersection degree `≤ 8 * D ^ 2` preserving enclosure
   with factor `≤ 4 * D`.
-/

public section

namespace Papers.arxiv_2402_17322

open Bornology Complex Filter Metric Set Topology

/-! ### Compactness near-intersection and triangle deformation -/

section CompactAndTriangle

private theorem exists_near_inter_of_isCompact {A B : Set ℂ} (hA : IsCompact A)
    (hB : IsCompact B) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ A, ∀ b ∈ B, dist a b < δ → ∃ m ∈ A ∩ B, dist a m < ε := by
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ a ∈ A, ∃ b ∈ B,
      dist a b < 1 / ((n : ℝ) + 1) ∧ ∀ m ∈ A ∩ B, ε ≤ dist a m := fun n ↦
    hno (1 / ((n : ℝ) + 1)) (by positivity)
  choose a ha b hb hdist hfar using hseq
  obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, φ, hφ_mono, hφ_lim⟩ :=
    (hA.prod hB).tendsto_subseq (x := fun n ↦ (a n, b n)) (fun n ↦ ⟨ha n, hb n⟩)
  have ha_lim : Tendsto (fun k ↦ a (φ k)) atTop (𝓝 a₀) :=
    (continuous_fst.tendsto (a₀, b₀)).comp hφ_lim
  have hb_lim : Tendsto (fun k ↦ b (φ k)) atTop (𝓝 b₀) :=
    (continuous_snd.tendsto (a₀, b₀)).comp hφ_lim
  have hd_lim : Tendsto (fun k ↦ dist (a (φ k)) (b (φ k))) atTop (𝓝 (dist a₀ b₀)) :=
    ha_lim.dist hb_lim
  have hinv_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hd_zero : Tendsto (fun k ↦ dist (a (φ k)) (b (φ k))) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ dist_nonneg) (fun k ↦ (hdist (φ k)).le) hinv_lim
  have hab_eq : a₀ = b₀ := dist_eq_zero.mp (tendsto_nhds_unique hd_lim hd_zero)
  have hm_mem : a₀ ∈ A ∩ B := ⟨ha₀, hab_eq ▸ hb₀⟩
  have hdist_a0 : Tendsto (fun k ↦ dist (a (φ k)) a₀) atTop (𝓝 0) := by
    simpa [dist_self] using ha_lim.dist (tendsto_const_nhds (x := a₀))
  obtain ⟨k, hk⟩ := (tendsto_order.mp hdist_a0).2 ε hε |>.exists
  linarith [hfar (φ k) a₀ hm_mem]

private theorem signedRayCross_eq_add_of_convex_avoid {U : Set ℂ} (hU : Convex ℝ U)
    {a b c x : ℂ} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hx : x ∉ U) :
    signedRayCross a b x = signedRayCross a c x + signedRayCross c b x := by
  have hch_sub : convexHull ℝ ({a, b, c} : Set ℂ) ⊆ U := by
    refine convexHull_min ?_ hU
    intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hx_not_ch : x ∉ convexHull ℝ ({a, b, c} : Set ℂ) := fun h ↦ hx (hch_sub h)
  have hx_not_tr : x ∉ polyTrace [a, b, c] := fun hm ↦ by
    apply hx
    rw [polyTrace_eq_biUnion_polyEdges] at hm
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hm
    simp only [polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact hU.segment_subset ha hb hxe
    · exact hU.segment_subset hb hc hxe
    · exact hU.segment_subset hc ha hxe
  have hwind : polySignedWind [a, b, c] x = 0 := by
    rw [polySignedWind_triangle a b c x hx_not_tr]; simp [hx_not_ch]
  rw [polySignedWind_eq_sum_map, polyEdges_cons] at hwind
  simp only [List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hwind
  rw [signedRayCross_reverse a c x, signedRayCross_reverse c b x] at hwind
  omega

end CompactAndTriangle

/-! ### Fine-grid square boundary circulation -/

section GridCirculation

private noncomputable def gridPt (x : ℂ) (h : ℝ) (u : ℤ × ℤ) : ℂ :=
  x + ⟨((u.1 : ℝ) - 1 / 2) * h, ((u.2 : ℝ) - 1 / 2) * h⟩

private def gridSq (x : ℂ) (h : ℝ) (sq : ℤ × ℤ) : Set ℂ :=
  {w : ℂ |
    x.re + ((sq.1 : ℝ) - 1 / 2) * h ≤ w.re ∧ w.re ≤ x.re + ((sq.1 : ℝ) + 1 / 2) * h ∧
    x.im + ((sq.2 : ℝ) - 1 / 2) * h ≤ w.im ∧ w.im ≤ x.im + ((sq.2 : ℝ) + 1 / 2) * h}

private theorem convex_gridSq (x : ℂ) (h : ℝ) (sq : ℤ × ℤ) : Convex ℝ (gridSq x h sq) := by
  intro u hu v hv a b ha hb hab
  simp only [gridSq, Set.mem_ofPred_eq] at hu hv ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have hlo : ∀ {c p q : ℝ}, c ≤ p → c ≤ q → c ≤ a * p + b * q := fun {c p q} hp hq ↦ by
    calc c = (a + b) * c := by rw [hab, one_mul]
      _ = a * c + b * c := by ring
      _ ≤ a * p + b * q := add_le_add (mul_le_mul_of_nonneg_left hp ha)
          (mul_le_mul_of_nonneg_left hq hb)
  have hhi : ∀ {c p q : ℝ}, p ≤ c → q ≤ c → a * p + b * q ≤ c := fun {c p q} hp hq ↦ by
    calc a * p + b * q ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left hp ha)
          (mul_le_mul_of_nonneg_left hq hb)
      _ = (a + b) * c := by ring
      _ = c := by rw [hab, one_mul]
  exact ⟨hlo hu.1 hv.1, hhi hu.2.1 hv.2.1, hlo hu.2.2.1 hv.2.2.1, hhi hu.2.2.2 hv.2.2.2⟩

private theorem isClosed_gridSq (x : ℂ) (h : ℝ) (sq : ℤ × ℤ) : IsClosed (gridSq x h sq) := by
  have heq : gridSq x h sq =
      {w : ℂ | x.re + ((sq.1 : ℝ) - 1 / 2) * h ≤ w.re} ∩
      {w : ℂ | w.re ≤ x.re + ((sq.1 : ℝ) + 1 / 2) * h} ∩
      {w : ℂ | x.im + ((sq.2 : ℝ) - 1 / 2) * h ≤ w.im} ∩
      {w : ℂ | w.im ≤ x.im + ((sq.2 : ℝ) + 1 / 2) * h} := by
    ext w; simp only [gridSq, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [heq]
  exact (((isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le Complex.continuous_re continuous_const)).inter
    (isClosed_le continuous_const Complex.continuous_im)).inter
    (isClosed_le Complex.continuous_im continuous_const)

private theorem dist_le_two_mul_of_mem_gridSq {x : ℂ} {h : ℝ} (hh : 0 < h) {sq : ℤ × ℤ}
    {u v : ℂ} (hu : u ∈ gridSq x h sq) (hv : v ∈ gridSq x h sq) :
    dist u v < 2 * h := by
  simp only [gridSq, Set.mem_ofPred_eq] at hu hv
  rw [Complex.dist_eq]
  have hsq : ‖u - v‖ ^ 2 < (2 * h) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    have hre : (u.re - v.re) ^ 2 ≤ h ^ 2 := by nlinarith
    have him : (u.im - v.im) ^ 2 ≤ h ^ 2 := by nlinarith
    nlinarith [sq_nonneg (u.re - v.re), sq_nonneg (u.im - v.im)]
  nlinarith [norm_nonneg (u - v)]

private theorem polySignedWind_gridSq_zero (x : ℂ) {h : ℝ} (hh : 0 < h) :
    polySignedWind
      [gridPt x h (0, 0), gridPt x h (1, 0), gridPt x h (1, 1), gridPt x h (0, 1)] x = 1 := by
  rw [polySignedWind_eq_sum_map, polyEdges_cons]
  simp only [List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hbot : signedRayCross (gridPt x h (0, 0)) (gridPt x h (1, 0)) x = 0 :=
    signedRayCross_of_im_eq (by simp [gridPt]) x
  have htop : signedRayCross (gridPt x h (1, 1)) (gridPt x h (0, 1)) x = 0 :=
    signedRayCross_of_im_eq (by simp [gridPt]) x
  have hleft : signedRayCross (gridPt x h (0, 1)) (gridPt x h (0, 0)) x = 0 :=
    signedRayCross_eq_zero_of_max_re_le (by simp [gridPt]; linarith)
  have hright : signedRayCross (gridPt x h (1, 0)) (gridPt x h (1, 1)) x = 1 := by
    have him_lt : (gridPt x h (1, 0)).im < (gridPt x h (1, 1)).im := by simp [gridPt]; linarith
    refine signedRayCross_of_rayCrosses_of_lt ?_ him_lt
    refine ⟨?_, ?_, ?_⟩
    · rw [min_eq_left him_lt.le]; simp [gridPt]; linarith
    · rw [max_eq_right him_lt.le]; simp [gridPt]; linarith
    · simp only [Cslib.Polygonal.horizontalIntercept, gridPt, Complex.add_re, Complex.add_im,
        Int.cast_one, Int.cast_zero]
      have hsub0 : (x.re + (1 - 1 / 2) * h) - (x.re + (1 - 1 / 2) * h) = 0 := sub_self _
      rw [hsub0, mul_zero, add_zero]
      linarith
  rw [hbot, hright, htop, hleft]
  omega

private theorem polySignedWind_gridSq_ne_zero (x : ℂ) {h : ℝ} (hh : 0 < h)
    {sq : ℤ × ℤ} (hne : sq ≠ (0, 0)) :
    polySignedWind
      [gridPt x h sq, gridPt x h (sq.1 + 1, sq.2),
       gridPt x h (sq.1 + 1, sq.2 + 1), gridPt x h (sq.1, sq.2 + 1)] x = 0 := by
  by_contra hwind
  have hfh := mem_filledHull_of_polySignedWind_ne_zero _ hwind
  have hcorners :
      gridPt x h sq ∈ gridSq x h sq ∧
      gridPt x h (sq.1 + 1, sq.2) ∈ gridSq x h sq ∧
      gridPt x h (sq.1 + 1, sq.2 + 1) ∈ gridSq x h sq ∧
      gridPt x h (sq.1, sq.2 + 1) ∈ gridSq x h sq := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [gridSq, gridPt, Set.mem_ofPred_eq, Complex.add_re,
      Complex.add_im, Int.cast_add, Int.cast_one] <;>
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hsub : polyTrace
      [gridPt x h sq, gridPt x h (sq.1 + 1, sq.2),
       gridPt x h (sq.1 + 1, sq.2 + 1), gridPt x h (sq.1, sq.2 + 1)] ⊆ gridSq x h sq := by
    intro w hw
    rw [polyTrace_eq_biUnion_polyEdges] at hw
    obtain ⟨e, he, hwe⟩ := Set.mem_iUnion₂.mp hw
    simp only [polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
    have hconv := convex_gridSq x h sq
    rcases he with rfl | rfl | rfl | rfl
    · exact hconv.segment_subset hcorners.1 hcorners.2.1 hwe
    · exact hconv.segment_subset hcorners.2.1 hcorners.2.2.1 hwe
    · exact hconv.segment_subset hcorners.2.2.1 hcorners.2.2.2 hwe
    · exact hconv.segment_subset hcorners.2.2.2 hcorners.1 hwe
  have hne_tr : (polyTrace
      [gridPt x h sq, gridPt x h (sq.1 + 1, sq.2),
       gridPt x h (sq.1 + 1, sq.2 + 1), gridPt x h (sq.1, sq.2 + 1)]).Nonempty :=
    ⟨gridPt x h sq, by
      rw [polyTrace_eq_biUnion_polyEdges]
      exact Set.mem_iUnion₂.mpr ⟨(gridPt x h sq, gridPt x h (sq.1 + 1, sq.2)),
        by simp [polyEdges_cons], left_mem_segment ℝ _ _⟩⟩
  have hx_in : x ∈ gridSq x h sq :=
    (closedConvexHull_min hsub (convex_gridSq x h sq) (isClosed_gridSq x h sq))
      (TauCeti.filledHull_subset_closedConvexHull hne_tr hfh)
  simp only [gridSq, Set.mem_ofPred_eq] at hx_in
  have h1 : (sq.1 : ℝ) - 1 / 2 ≤ 0 ∧ 0 ≤ (sq.1 : ℝ) + 1 / 2 :=
    ⟨by nlinarith, by nlinarith⟩
  have h2 : (sq.2 : ℝ) - 1 / 2 ≤ 0 ∧ 0 ≤ (sq.2 : ℝ) + 1 / 2 :=
    ⟨by nlinarith, by nlinarith⟩
  have hp0 : sq.1 = 0 := by
    have hlt1 : sq.1 < 1 := by exact_mod_cast (show (sq.1 : ℝ) < 1 by linarith)
    have hgt1 : (-1 : ℤ) < sq.1 := by exact_mod_cast (show (-1 : ℝ) < (sq.1 : ℝ) by linarith)
    omega
  have hq0 : sq.2 = 0 := by
    have hlt1 : sq.2 < 1 := by exact_mod_cast (show (sq.2 : ℝ) < 1 by linarith)
    have hgt1 : (-1 : ℤ) < sq.2 := by exact_mod_cast (show (-1 : ℝ) < (sq.2 : ℝ) by linarith)
    omega
  exact hne (Prod.ext hp0 hq0)

private theorem exists_gridBoundary_circulation {K : Set ℂ} {x : ℂ} (hencl : IsEnclosed K x)
    {h : ℝ} (hh : 0 < h) (hball : Metric.ball x (2 * h) ⊆ Kᶜ) :
    ∃ E_bd : Finset ((ℤ × ℤ) × (ℤ × ℤ)),
      (∀ e ∈ E_bd, dist (gridPt x h e.1) (gridPt x h e.2) = h) ∧
      (∀ u : ℤ × ℤ, (E_bd.filter fun e ↦ e.1 = u).card = (E_bd.filter fun e ↦ e.2 = u).card) ∧
      (∑ e ∈ E_bd, signedRayCross (gridPt x h e.1) (gridPt x h e.2) x = 1) ∧
      (∀ e ∈ E_bd,
        (∃ w ∈ K, dist (gridPt x h e.1) w < 2 * h) ∧
        (∃ w ∈ K, dist (gridPt x h e.2) w < 2 * h)) := by
  classical
  let C : Set ℂ := connectedComponentIn Kᶜ x
  have hxC : x ∈ C := mem_connectedComponentIn hencl.notMem
  have hC_bd : IsBounded C := (isEnclosed_iff_isBounded_connectedComponentIn K x).mp hencl |>.1
  obtain ⟨R, hR⟩ := hC_bd.subset_closedBall x
  let N : ℕ := Nat.ceil ((max R 0 + 3 * h) / h) + 2
  have hNh : max R 0 + 2 * h < ((N : ℝ) - 1) * h := by
    have h1 : (max R 0 + 3 * h) / h ≤ (Nat.ceil ((max R 0 + 3 * h) / h) : ℝ) := Nat.le_ceil _
    have h2 : max R 0 + 3 * h ≤ (Nat.ceil ((max R 0 + 3 * h) / h) : ℝ) * h :=
      (div_le_iff₀ hh).mp h1
    have hNcast : (N : ℝ) = (Nat.ceil ((max R 0 + 3 * h) / h) : ℝ) + 2 := by
      simp only [N, Nat.cast_add, Nat.cast_ofNat]
    nlinarith
  let box : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N
  let I_sq : Finset (ℤ × ℤ) := box.filter fun sq ↦ gridSq x h sq ⊆ C
  have h00_in : (0, 0) ∈ I_sq := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
    have hx0 : x ∈ gridSq x h (0, 0) := by
      simp only [gridSq, Set.mem_ofPred_eq, Int.cast_zero]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    have hsub_ball : gridSq x h (0, 0) ⊆ Metric.ball x (2 * h) := fun w hw ↦
      Metric.mem_ball.mpr (dist_le_two_mul_of_mem_gridSq hh hw hx0)
    exact (convex_gridSq x h (0, 0)).isPreconnected.subset_connectedComponentIn hx0
      (hsub_ball.trans hball)
  have hI_interior : ∀ sq ∈ I_sq, -(N : ℤ) < sq.1 ∧ sq.1 < (N : ℤ) ∧
      -(N : ℤ) < sq.2 ∧ sq.2 < (N : ℤ) := by
    intro sq hsq
    have hsubC : gridSq x h sq ⊆ C := (Finset.mem_filter.mp hsq).2
    have hcen : x + ⟨(sq.1 : ℝ) * h, (sq.2 : ℝ) * h⟩ ∈ gridSq x h sq := by
      simp only [gridSq, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im]
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hmemR := hR (hsubC hcen)
    rw [Metric.mem_closedBall, Complex.dist_eq, add_sub_cancel_left] at hmemR
    have hre_le : |(sq.1 : ℝ) * h| ≤ R := (Complex.abs_re_le_norm _).trans hmemR
    have him_le : |(sq.2 : ℝ) * h| ≤ R := (Complex.abs_im_le_norm _).trans hmemR
    rw [abs_mul, abs_of_pos hh] at hre_le him_le
    have hRle : R ≤ max R 0 := le_max_left _ _
    have hre_lt : |(sq.1 : ℝ)| < (N : ℝ) := by
      have : |(sq.1 : ℝ)| * h < (N : ℝ) * h := by nlinarith
      exact lt_of_mul_lt_mul_right this hh.le
    have him_lt : |(sq.2 : ℝ)| < (N : ℝ) := by
      have : |(sq.2 : ℝ)| * h < (N : ℝ) * h := by nlinarith
      exact lt_of_mul_lt_mul_right this hh.le
    rw [abs_lt] at hre_lt him_lt
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact_mod_cast hre_lt.1
    · exact_mod_cast hre_lt.2
    · exact_mod_cast him_lt.1
    · exact_mod_cast him_lt.2
  -- Build the 4 directed boundary edge families around `I_sq`.
  let E_east : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    (I_sq.filter fun sq ↦ (sq.1, sq.2 - 1) ∉ I_sq).image fun sq ↦ (sq, (sq.1 + 1, sq.2))
  let E_north : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    (I_sq.filter fun sq ↦ (sq.1 + 1, sq.2) ∉ I_sq).image
      fun sq ↦ ((sq.1 + 1, sq.2), (sq.1 + 1, sq.2 + 1))
  let E_west : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    (I_sq.filter fun sq ↦ (sq.1, sq.2 + 1) ∉ I_sq).image
      fun sq ↦ ((sq.1 + 1, sq.2 + 1), (sq.1, sq.2 + 1))
  let E_south : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    (I_sq.filter fun sq ↦ (sq.1 - 1, sq.2) ∉ I_sq).image
      fun sq ↦ ((sq.1, sq.2 + 1), sq)
  let E_bd : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := E_east ∪ E_north ∪ E_west ∪ E_south
  -- Membership characterization of each of the 4 disjoint direction families.
  have hmem_E : ∀ e : (ℤ × ℤ) × (ℤ × ℤ),
      e ∈ E_east ↔ e.2 = (e.1.1 + 1, e.1.2) ∧ e.1 ∈ I_sq ∧ (e.1.1, e.1.2 - 1) ∉ I_sq := by
    rintro ⟨⟨p, q⟩, ⟨p', q'⟩⟩
    simp only [E_east, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hab, hnot⟩, ⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, hab, hnot⟩
    · rintro ⟨⟨hp', hq'⟩, h1, h2⟩; exact ⟨(p, q), ⟨h1, h2⟩, rfl, hp'.symm, hq'.symm⟩
  have hmem_N : ∀ e : (ℤ × ℤ) × (ℤ × ℤ),
      e ∈ E_north ↔ e.2 = (e.1.1, e.1.2 + 1) ∧
        (e.1.1 - 1, e.1.2) ∈ I_sq ∧ e.1 ∉ I_sq := by
    rintro ⟨⟨p, q⟩, ⟨p', q'⟩⟩
    simp only [E_north, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hab, hnot⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
      refine ⟨⟨rfl, rfl⟩, by simpa using hab, hnot⟩
    · rintro ⟨⟨hp', hq'⟩, h1, h2⟩
      exact ⟨(p - 1, q), ⟨h1, by simpa using h2⟩, ⟨by omega, rfl⟩, by omega, hq'.symm⟩
  have hmem_W : ∀ e : (ℤ × ℤ) × (ℤ × ℤ),
      e ∈ E_west ↔ e.2 = (e.1.1 - 1, e.1.2) ∧
        (e.1.1 - 1, e.1.2 - 1) ∈ I_sq ∧ (e.1.1 - 1, e.1.2) ∉ I_sq := by
    rintro ⟨⟨p, q⟩, ⟨p', q'⟩⟩
    simp only [E_west, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hab, hnot⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
      refine ⟨⟨by omega, rfl⟩, by simpa using hab, by simpa using hnot⟩
    · rintro ⟨⟨hp', hq'⟩, h1, h2⟩
      exact ⟨(p - 1, q - 1), ⟨h1, by simpa using h2⟩, ⟨by omega, by omega⟩, by omega, by omega⟩
  have hmem_S : ∀ e : (ℤ × ℤ) × (ℤ × ℤ),
      e ∈ E_south ↔ e.2 = (e.1.1, e.1.2 - 1) ∧
        (e.1.1, e.1.2 - 1) ∈ I_sq ∧ (e.1.1 - 1, e.1.2 - 1) ∉ I_sq := by
    rintro ⟨⟨p, q⟩, ⟨p', q'⟩⟩
    simp only [E_south, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hab, hnot⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
      refine ⟨⟨rfl, by omega⟩, by simpa using hab, by simpa using hnot⟩
    · rintro ⟨⟨hp', hq'⟩, h1, h2⟩
      exact ⟨(p, q - 1), ⟨h1, h2⟩, ⟨rfl, by omega⟩, Prod.ext hp'.symm hq'.symm⟩
  have hdisj_EN : Disjoint E_east E_north := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    have := ((hmem_E e).mp h1).1.symm.trans ((hmem_N e).mp h2).1; simp at this
  have hdisj_EN_W : Disjoint (E_east ∪ E_north) E_west := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    have h2' := ((hmem_W e).mp h2).1
    rcases Finset.mem_union.mp h1 with hE | hN
    · have := ((hmem_E e).mp hE).1.symm.trans h2'; simp at this; omega
    · have := ((hmem_N e).mp hN).1.symm.trans h2'; simp at this
  have hdisj_ENW_S : Disjoint (E_east ∪ E_north ∪ E_west) E_south :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      have h2' := ((hmem_S e).mp h2).1
      rcases Finset.mem_union.mp h1 with hEN | hW
      · rcases Finset.mem_union.mp hEN with hE | hN
        · have := ((hmem_E e).mp hE).1.symm.trans h2'; simp at this
        · have := ((hmem_N e).mp hN).1.symm.trans h2'; simp at this; omega
      · have := ((hmem_W e).mp hW).1.symm.trans h2'; simp at this
  refine ⟨E_bd, ?_, ?_, ?_, ?_⟩
  · -- Property 1: every edge has Euclidean length `h`.
    intro e he
    have hdist_step : ∀ u v : ℤ × ℤ,
        ((v.1 - u.1 = 1 ∨ v.1 - u.1 = -1) ∧ v.2 = u.2) ∨
        (v.1 = u.1 ∧ (v.2 - u.2 = 1 ∨ v.2 - u.2 = -1)) →
        dist (gridPt x h u) (gridPt x h v) = h := by
      intro u v hstep
      rw [Complex.dist_eq]
      have hsq : ‖gridPt x h u - gridPt x h v‖ ^ 2 = h ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [gridPt, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
        rcases hstep with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
        · have h1' : (v.1 : ℝ) = (u.1 : ℝ) + 1 := by exact_mod_cast (show v.1 = u.1 + 1 by omega)
          have h2' : (v.2 : ℝ) = (u.2 : ℝ) := by exact_mod_cast h2
          rw [h1', h2']; ring
        · have h1' : (v.1 : ℝ) = (u.1 : ℝ) - 1 := by exact_mod_cast (show v.1 = u.1 - 1 by omega)
          have h2' : (v.2 : ℝ) = (u.2 : ℝ) := by exact_mod_cast h2
          rw [h1', h2']; ring
        · have h1' : (v.1 : ℝ) = (u.1 : ℝ) := by exact_mod_cast h1
          have h2' : (v.2 : ℝ) = (u.2 : ℝ) + 1 := by exact_mod_cast (show v.2 = u.2 + 1 by omega)
          rw [h1', h2']; ring
        · have h1' : (v.1 : ℝ) = (u.1 : ℝ) := by exact_mod_cast h1
          have h2' : (v.2 : ℝ) = (u.2 : ℝ) - 1 := by exact_mod_cast (show v.2 = u.2 - 1 by omega)
          rw [h1', h2']; ring
      nlinarith [norm_nonneg (gridPt x h u - gridPt x h v)]
    simp only [E_bd, Finset.mem_union] at he
    rcases he with ((hE | hN) | hW) | hS
    · have h1 := ((hmem_E e).mp hE).1
      exact hdist_step e.1 e.2 (Or.inl ⟨Or.inl (by simp [h1]), by simp [h1]⟩)
    · have h1 := ((hmem_N e).mp hN).1
      exact hdist_step e.1 e.2 (Or.inr ⟨by simp [h1], Or.inl (by simp [h1])⟩)
    · have h1 := ((hmem_W e).mp hW).1
      exact hdist_step e.1 e.2 (Or.inl ⟨Or.inr (by simp [h1]), by simp [h1]⟩)
    · have h1 := ((hmem_S e).mp hS).1
      exact hdist_step e.1 e.2 (Or.inr ⟨by simp [h1], Or.inr (by simp [h1])⟩)
  · -- Property 2: outdegree equals indegree at every grid vertex `u = (p, q)`.
    rintro ⟨p, q⟩
    have hcard4 : ∀ P : (ℤ × ℤ) × (ℤ × ℤ) → Prop, [DecidablePred P] →
        (E_bd.filter P).card =
          (E_east.filter P).card + (E_north.filter P).card +
          (E_west.filter P).card + (E_south.filter P).card := fun P _ ↦ by
      simp only [E_bd]
      rw [Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_ENW_S),
        Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_EN_W),
        Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_EN)]
    rw [hcard4 (fun e ↦ e.1 = (p, q)), hcard4 (fun e ↦ e.2 = (p, q))]
    have hcard_one : ∀ (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (e₀ : (ℤ × ℤ) × (ℤ × ℤ)) (P : Prop)
        [Decidable P], (∀ e, e ∈ S ↔ e = e₀ ∧ P) → S.card = if P then 1 else 0 := by
      intro S e₀ P _ hiff
      by_cases hP : P
      · have hS : S = {e₀} := by ext e; simp [hiff, hP]
        simp [hS, hP]
      · have hS : S = ∅ := by ext e; simp [hiff, hP]
        simp [hS, hP]
    let a : Prop := (p - 1, q - 1) ∈ I_sq
    let b : Prop := (p, q - 1) ∈ I_sq
    let c : Prop := (p, q) ∈ I_sq
    let d : Prop := (p - 1, q) ∈ I_sq
    have hEo : (E_east.filter fun e ↦ e.1 = (p, q)).card = if c ∧ ¬b then 1 else 0 :=
      hcard_one (E_east.filter fun e ↦ e.1 = (p, q)) ((p, q), (p + 1, q)) (c ∧ ¬b) fun e ↦ by
        rw [Finset.mem_filter, hmem_E]; constructor
        · rintro ⟨⟨h2, hc, hb⟩, h1⟩
          exact ⟨Prod.ext h1 (by rw [h2, h1]), by simpa [c, h1] using hc, by simpa [b, h1] using hb⟩
        · rintro ⟨rfl, hc, hb⟩; exact ⟨⟨rfl, hc, hb⟩, rfl⟩
    have hNo : (E_north.filter fun e ↦ e.1 = (p, q)).card = if d ∧ ¬c then 1 else 0 :=
      hcard_one (E_north.filter fun e ↦ e.1 = (p, q)) ((p, q), (p, q + 1)) (d ∧ ¬c) fun e ↦ by
        rw [Finset.mem_filter, hmem_N]; constructor
        · rintro ⟨⟨h2, hd, hc⟩, h1⟩
          exact ⟨Prod.ext h1 (by rw [h2, h1]), by simpa [d, h1] using hd, by simpa [c, h1] using hc⟩
        · rintro ⟨rfl, hd, hc⟩; exact ⟨⟨rfl, hd, hc⟩, rfl⟩
    have hWo : (E_west.filter fun e ↦ e.1 = (p, q)).card = if a ∧ ¬d then 1 else 0 :=
      hcard_one (E_west.filter fun e ↦ e.1 = (p, q)) ((p, q), (p - 1, q)) (a ∧ ¬d) fun e ↦ by
        rw [Finset.mem_filter, hmem_W]; constructor
        · rintro ⟨⟨h2, ha, hd⟩, h1⟩
          exact ⟨Prod.ext h1 (by rw [h2, h1]), by simpa [a, h1] using ha, by simpa [d, h1] using hd⟩
        · rintro ⟨rfl, ha, hd⟩; exact ⟨⟨rfl, ha, hd⟩, rfl⟩
    have hSo : (E_south.filter fun e ↦ e.1 = (p, q)).card = if b ∧ ¬a then 1 else 0 :=
      hcard_one (E_south.filter fun e ↦ e.1 = (p, q)) ((p, q), (p, q - 1)) (b ∧ ¬a) fun e ↦ by
        rw [Finset.mem_filter, hmem_S]; constructor
        · rintro ⟨⟨h2, hb, ha⟩, h1⟩
          exact ⟨Prod.ext h1 (by rw [h2, h1]), by simpa [b, h1] using hb, by simpa [a, h1] using ha⟩
        · rintro ⟨rfl, hb, ha⟩; exact ⟨⟨rfl, hb, ha⟩, rfl⟩
    have hEi : (E_east.filter fun e ↦ e.2 = (p, q)).card = if d ∧ ¬a then 1 else 0 :=
      hcard_one (E_east.filter fun e ↦ e.2 = (p, q)) ((p - 1, q), (p, q)) (d ∧ ¬a) fun e ↦ by
        rw [Finset.mem_filter, hmem_E]; constructor
        · rintro ⟨⟨h2, hc, hb⟩, h1⟩
          have he1 : e.1 = (p - 1, q) := by
            have := h2.symm.trans h1; simp only [Prod.mk.injEq] at this
            exact Prod.ext (by omega) this.2
          exact ⟨Prod.ext he1 h1, by simpa [d, he1] using hc, by simpa [a, he1] using hb⟩
        · rintro ⟨rfl, hd, ha⟩; exact ⟨⟨by simp, hd, ha⟩, rfl⟩
    have hNi : (E_north.filter fun e ↦ e.2 = (p, q)).card = if a ∧ ¬b then 1 else 0 :=
      hcard_one (E_north.filter fun e ↦ e.2 = (p, q)) ((p, q - 1), (p, q)) (a ∧ ¬b) fun e ↦ by
        rw [Finset.mem_filter, hmem_N]; constructor
        · rintro ⟨⟨h2, hd, hc⟩, h1⟩
          have he1 : e.1 = (p, q - 1) := by
            have := h2.symm.trans h1; simp only [Prod.mk.injEq] at this
            exact Prod.ext this.1 (by omega)
          exact ⟨Prod.ext he1 h1, by simpa [a, he1] using hd, by simpa [b, he1] using hc⟩
        · rintro ⟨rfl, ha, hb⟩; exact ⟨⟨by simp, ha, hb⟩, rfl⟩
    have hWi : (E_west.filter fun e ↦ e.2 = (p, q)).card = if b ∧ ¬c then 1 else 0 :=
      hcard_one (E_west.filter fun e ↦ e.2 = (p, q)) ((p + 1, q), (p, q)) (b ∧ ¬c) fun e ↦ by
        rw [Finset.mem_filter, hmem_W]; constructor
        · rintro ⟨⟨h2, ha, hd⟩, h1⟩
          have he1 : e.1 = (p + 1, q) := by
            have := h2.symm.trans h1; simp only [Prod.mk.injEq] at this
            exact Prod.ext (by omega) this.2
          exact ⟨Prod.ext he1 h1, by simpa [b, he1] using ha, by simpa [c, he1] using hd⟩
        · rintro ⟨rfl, hb, hc⟩; exact ⟨⟨by simp, by simpa [b] using hb, by simpa [c] using hc⟩, rfl⟩
    have hSi : (E_south.filter fun e ↦ e.2 = (p, q)).card = if c ∧ ¬d then 1 else 0 :=
      hcard_one (E_south.filter fun e ↦ e.2 = (p, q)) ((p, q + 1), (p, q)) (c ∧ ¬d) fun e ↦ by
        rw [Finset.mem_filter, hmem_S]; constructor
        · rintro ⟨⟨h2, hb, ha⟩, h1⟩
          have he1 : e.1 = (p, q + 1) := by
            have := h2.symm.trans h1; simp only [Prod.mk.injEq] at this
            exact Prod.ext this.1 (by omega)
          exact ⟨Prod.ext he1 h1, by simpa [c, he1] using hb, by simpa [d, he1] using ha⟩
        · rintro ⟨rfl, hc, hd⟩; exact ⟨⟨by simp, by simpa [c] using hc, by simpa [d] using hd⟩, rfl⟩
    rw [hEo, hNo, hWo, hSo, hEi, hNi, hWi, hSi]
    by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
      simp [ha, hb, hc, hd]
  · -- Property 3: total signed ray crossing around `E_bd` equals `1`.
    have hsum_sq : ∑ sq ∈ I_sq,
        polySignedWind
          [gridPt x h sq, gridPt x h (sq.1 + 1, sq.2),
           gridPt x h (sq.1 + 1, sq.2 + 1), gridPt x h (sq.1, sq.2 + 1)] x = 1 := by
      rw [Finset.sum_eq_single (0, 0)]
      · simpa using polySignedWind_gridSq_zero x hh
      · intro sq _ hne; exact polySignedWind_gridSq_ne_zero x hh hne
      · intro hnot; exact absurd h00_in hnot
    -- Expand each square's 4 edges and cancel interior shared edges.
    let f : ((ℤ × ℤ) × (ℤ × ℤ)) → ℤ := fun e ↦ signedRayCross (gridPt x h e.1) (gridPt x h e.2) x
    have hsq_exp : ∑ sq ∈ I_sq,
        polySignedWind
          [gridPt x h sq, gridPt x h (sq.1 + 1, sq.2),
           gridPt x h (sq.1 + 1, sq.2 + 1), gridPt x h (sq.1, sq.2 + 1)] x =
        (∑ sq ∈ I_sq, f (sq, (sq.1 + 1, sq.2))) +
        (∑ sq ∈ I_sq, f ((sq.1 + 1, sq.2), (sq.1 + 1, sq.2 + 1))) +
        (∑ sq ∈ I_sq, f ((sq.1 + 1, sq.2 + 1), (sq.1, sq.2 + 1))) +
        (∑ sq ∈ I_sq, f ((sq.1, sq.2 + 1), sq)) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun sq _ ↦ ?_
      rw [polySignedWind_eq_sum_map, polyEdges_cons]
      simp only [f, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      ring
    -- Split each of the 4 sums into interior (canceling!) + boundary!
    have hcancel_EW :
        (∑ sq ∈ I_sq with (sq.1, sq.2 - 1) ∈ I_sq, f (sq, (sq.1 + 1, sq.2))) +
        (∑ sq ∈ I_sq with (sq.1, sq.2 + 1) ∈ I_sq, f ((sq.1 + 1, sq.2 + 1), (sq.1, sq.2 + 1))) =
        0 := by
      have hbij : ∑ sq ∈ I_sq with (sq.1, sq.2 - 1) ∈ I_sq, f (sq, (sq.1 + 1, sq.2)) =
          ∑ sq ∈ I_sq with (sq.1, sq.2 + 1) ∈ I_sq,
            -f ((sq.1 + 1, sq.2 + 1), (sq.1, sq.2 + 1)) := by
        refine Finset.sum_bij (fun sq _ ↦ (sq.1, sq.2 - 1)) ?_ ?_ ?_ ?_
        · intro sq hsq
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hsq
          exact Finset.mem_filter.mpr ⟨h2, by simpa using h1⟩
        · intro s₁ _ s₂ _ heq
          simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.1 (by omega)
        · intro sq hsq
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hsq
          exact ⟨(sq.1, sq.2 + 1), Finset.mem_filter.mpr ⟨h2, by simpa using h1⟩, by simp⟩
        · intro sq _
          simp only [f]
          have heq : ((sq.1, sq.2 - 1).1, (sq.1, sq.2 - 1).2 + 1) = sq := by simp
          have heq2 : ((sq.1, sq.2 - 1).1 + 1, (sq.1, sq.2 - 1).2 + 1) = (sq.1 + 1, sq.2) := by simp
          rw [heq, heq2, signedRayCross_reverse]
      rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]
    have hcancel_NS :
        (∑ sq ∈ I_sq with (sq.1 + 1, sq.2) ∈ I_sq, f ((sq.1 + 1, sq.2), (sq.1 + 1, sq.2 + 1))) +
        (∑ sq ∈ I_sq with (sq.1 - 1, sq.2) ∈ I_sq, f ((sq.1, sq.2 + 1), sq)) = 0 := by
      have hbij : ∑ sq ∈ I_sq with (sq.1 + 1, sq.2) ∈ I_sq,
            f ((sq.1 + 1, sq.2), (sq.1 + 1, sq.2 + 1)) =
          ∑ sq ∈ I_sq with (sq.1 - 1, sq.2) ∈ I_sq, -f ((sq.1, sq.2 + 1), sq) := by
        refine Finset.sum_bij (fun sq _ ↦ (sq.1 + 1, sq.2)) ?_ ?_ ?_ ?_
        · intro sq hsq
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hsq
          exact Finset.mem_filter.mpr ⟨h2, by simpa using h1⟩
        · intro s₁ _ s₂ _ heq
          simp only [Prod.mk.injEq] at heq; exact Prod.ext (by omega) heq.2
        · intro sq hsq
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hsq
          exact ⟨(sq.1 - 1, sq.2), Finset.mem_filter.mpr ⟨h2, by simpa using h1⟩, by simp⟩
        · intro sq _
          simp only [f]
          rw [signedRayCross_reverse]
      rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]
    have hsum_bd : ∑ e ∈ E_bd, f e =
        (∑ e ∈ E_east, f e) + (∑ e ∈ E_north, f e) +
        (∑ e ∈ E_west, f e) + (∑ e ∈ E_south, f e) := by
      simp only [E_bd]
      rw [Finset.sum_union hdisj_ENW_S, Finset.sum_union hdisj_EN_W, Finset.sum_union hdisj_EN]
    have hE_img : ∑ e ∈ E_east, f e =
        ∑ sq ∈ I_sq with (sq.1, sq.2 - 1) ∉ I_sq, f (sq, (sq.1 + 1, sq.2)) :=
      Finset.sum_image fun s₁ _ s₂ _ h ↦ (Prod.mk.inj h).1
    have hN_img : ∑ e ∈ E_north, f e =
        ∑ sq ∈ I_sq with (sq.1 + 1, sq.2) ∉ I_sq, f ((sq.1 + 1, sq.2), (sq.1 + 1, sq.2 + 1)) :=
      Finset.sum_image fun s₁ _ s₂ _ h ↦ by
        have h1 := Prod.mk.inj (Prod.mk.inj h).1; exact Prod.ext (by omega) h1.2
    have hW_img : ∑ e ∈ E_west, f e =
        ∑ sq ∈ I_sq with (sq.1, sq.2 + 1) ∉ I_sq, f ((sq.1 + 1, sq.2 + 1), (sq.1, sq.2 + 1)) :=
      Finset.sum_image fun s₁ _ s₂ _ h ↦ by
        have h1 := Prod.mk.inj (Prod.mk.inj h).2; exact Prod.ext h1.1 (by omega)
    have hS_img : ∑ e ∈ E_south, f e =
        ∑ sq ∈ I_sq with (sq.1 - 1, sq.2) ∉ I_sq, f ((sq.1, sq.2 + 1), sq) :=
      Finset.sum_image fun s₁ _ s₂ _ h ↦ (Prod.mk.inj h).2
    have hsplit_E := (Finset.sum_filter_add_sum_filter_not I_sq
      (fun sq ↦ (sq.1, sq.2 - 1) ∈ I_sq) (fun sq ↦ f (sq, (sq.1 + 1, sq.2)))).symm
    have hsplit_N := (Finset.sum_filter_add_sum_filter_not I_sq
      (fun sq ↦ (sq.1 + 1, sq.2) ∈ I_sq) (fun sq ↦ f ((sq.1 + 1, sq.2), (sq.1 + 1, sq.2 + 1)))).symm
    have hsplit_W := (Finset.sum_filter_add_sum_filter_not I_sq
      (fun sq ↦ (sq.1, sq.2 + 1) ∈ I_sq) (fun sq ↦ f ((sq.1 + 1, sq.2 + 1), (sq.1, sq.2 + 1)))).symm
    have hsplit_S := (Finset.sum_filter_add_sum_filter_not I_sq
      (fun sq ↦ (sq.1 - 1, sq.2) ∈ I_sq) (fun sq ↦ f ((sq.1, sq.2 + 1), sq))).symm
    change ∑ e ∈ E_bd, f e = 1
    rw [hsum_bd, hE_img, hN_img, hW_img, hS_img]
    have h1 := hsq_exp.symm.trans hsum_sq
    rw [hsplit_E, hsplit_N, hsplit_W, hsplit_S] at h1
    linear_combination h1 - hcancel_EW - hcancel_NS
  · -- Property 4: every endpoint of an edge in `E_bd` lies within `< 2 * h` of `K`.
    have hnear_sq : ∀ {sqL sqR : ℤ × ℤ}, sqL ∈ I_sq → sqR ∉ I_sq →
        sqR ∈ box → ∀ u v : ℤ × ℤ,
        gridPt x h u ∈ gridSq x h sqL → gridPt x h u ∈ gridSq x h sqR →
        gridPt x h v ∈ gridSq x h sqR →
        (∃ w ∈ K, dist (gridPt x h u) w < 2 * h) ∧
        (∃ w ∈ K, dist (gridPt x h v) w < 2 * h) := by
      intro sqL sqR hL hR_not hR_box u v huL huR hvR
      have hnot_sub : ¬ gridSq x h sqR ⊆ C := fun hsub ↦
        hR_not (Finset.mem_filter.mpr ⟨hR_box, hsub⟩)
      have hmeets_K : (gridSq x h sqR ∩ K).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hcompl : gridSq x h sqR ⊆ Kᶜ := fun w hw hwK ↦ by
          have : w ∈ (∅ : Set ℂ) := hempty ▸ ⟨hw, hwK⟩; exact this
        have huC : gridPt x h u ∈ C := (Finset.mem_filter.mp hL).2 huL
        have hsubC : gridSq x h sqR ⊆ C := by
          have hcc_eq : C = connectedComponentIn Kᶜ (gridPt x h u) :=
            connectedComponentIn_eq huC
          rw [hcc_eq]
          exact (convex_gridSq x h sqR).isPreconnected.subset_connectedComponentIn huR hcompl
        exact hnot_sub hsubC
      obtain ⟨w, hwR, hwK⟩ := hmeets_K
      exact ⟨⟨w, hwK, dist_le_two_mul_of_mem_gridSq hh huR hwR⟩,
        ⟨w, hwK, dist_le_two_mul_of_mem_gridSq hh hvR hwR⟩⟩
    have hcorner : ∀ (u sq : ℤ × ℤ), (u.1 = sq.1 ∨ u.1 = sq.1 + 1) →
        (u.2 = sq.2 ∨ u.2 = sq.2 + 1) → gridPt x h u ∈ gridSq x h sq := by
      intro u sq h1 h2
      have hx1 : (sq.1 : ℝ) ≤ (u.1 : ℝ) ∧ (u.1 : ℝ) ≤ (sq.1 : ℝ) + 1 := by
        rcases h1 with h1 | h1 <;> rw [h1] <;> push_cast <;> constructor <;> linarith
      have hx2 : (sq.2 : ℝ) ≤ (u.2 : ℝ) ∧ (u.2 : ℝ) ≤ (sq.2 : ℝ) + 1 := by
        rcases h2 with h2 | h2 <;> rw [h2] <;> push_cast <;> constructor <;> linarith
      simp only [gridSq, gridPt, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im]
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    intro e he
    simp only [E_bd, Finset.mem_union] at he
    rcases he with ((hE | hN) | hW) | hS
    · obtain ⟨h2, hL, hR_not⟩ := (hmem_E e).mp hE
      have hi := hI_interior e.1 hL
      have hbox : (e.1.1, e.1.2 - 1) ∈ box := Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      exact hnear_sq hL hR_not hbox e.1 e.2
        (hcorner _ _ (Or.inl rfl) (Or.inl rfl))
        (hcorner _ _ (Or.inl rfl) (Or.inr (by omega)))
        (hcorner _ _ (Or.inr (by simp [h2])) (Or.inr (by simp [h2])))
    · obtain ⟨h2, hL, hR_not⟩ := (hmem_N e).mp hN
      have hi := hI_interior _ hL
      have hbox : e.1 ∈ box := Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      exact hnear_sq hL hR_not hbox e.1 e.2
        (hcorner _ _ (Or.inr (by omega)) (Or.inl rfl))
        (hcorner _ _ (Or.inl rfl) (Or.inl rfl))
        (hcorner _ _ (Or.inl (by simp [h2])) (Or.inr (by simp [h2])))
    · obtain ⟨h2, hL, hR_not⟩ := (hmem_W e).mp hW
      have hi := hI_interior _ hL
      have hbox : (e.1.1 - 1, e.1.2) ∈ box := Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      exact hnear_sq hL hR_not hbox e.1 e.2
        (hcorner _ _ (Or.inr (by omega)) (Or.inr (by omega)))
        (hcorner _ _ (Or.inr (by omega)) (Or.inl rfl))
        (hcorner _ _ (Or.inl (by simp [h2])) (Or.inl (by simp [h2])))
    · obtain ⟨h2, hL, hR_not⟩ := (hmem_S e).mp hS
      have hi := hI_interior _ hL
      have hbox : (e.1.1 - 1, e.1.2 - 1) ∈ box := Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      exact hnear_sq hL hR_not hbox e.1 e.2
        (hcorner _ _ (Or.inl rfl) (Or.inr (by omega)))
        (hcorner _ _ (Or.inr (by omega)) (Or.inr (by omega)))
        (hcorner _ _ (Or.inr (by simp [h2])) (Or.inl (by simp [h2])))

end GridCirculation

/-! ### Sparse straight-line family and enclosure preservation -/

section SparseReduction

private def lexCellLt (b₁ b₂ : ℤ × ℤ) : Prop :=
  b₁.1 < b₂.1 ∨ (b₁.1 = b₂.1 ∧ b₁.2 < b₂.2)

private theorem lexCellLt_asymm {b₁ b₂ : ℤ × ℤ} (h : lexCellLt b₁ b₂) : ¬ lexCellLt b₂ b₁ := by
  rcases h with h1 | ⟨h1, h2⟩ <;> rintro (h3 | ⟨h3, h4⟩) <;> omega

private theorem lexCellLt_trichotomy (b₁ b₂ : ℤ × ℤ) :
    lexCellLt b₁ b₂ ∨ b₁ = b₂ ∨ lexCellLt b₂ b₁ := by
  rcases lt_trichotomy b₁.1 b₂.1 with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy b₁.2 b₂.2 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl (Prod.ext h1 h2))
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl h1))

/-- Helper building a `PairedDigraph` on the endpoints of a finite segment set `L_S`, and deducing
enclosure of `x` from any balanced indexed edge multiset whose signed ray-crossing sum is
nonzero. -/
private theorem isEnclosed_of_segment_circulation {α : Type*} {L_S : Finset ClosedSegment} {x : ℂ}
    (hx_not : x ∉ unionObjects ClosedSegment.toSet L_S)
    {I : Finset α} {srcF dstF : α → ℂ}
    (hbal : ∀ u : ℂ, (@Finset.filter _ (fun a ↦ srcF a = u) (Classical.decPred _) I).card =
      (@Finset.filter _ (fun a ↦ dstF a = u) (Classical.decPred _) I).card)
    (hedge : ∀ a ∈ I,
      srcF a = dstF a ∨ ∃ s ∈ L_S, (s.p = srcF a ∧ s.q = dstF a) ∨ (s.p = dstF a ∧ s.q = srcF a))
    (hwind_ne : ∑ a ∈ I, signedRayCross (srcF a) (dstF a) x ≠ 0) :
    IsEnclosed (unionObjects ClosedSegment.toSet L_S) x := by
  classical
  -- Build a `PairedDigraph` with vertices `V_pts` and directed edges `E = ↥L_S × Bool`.
  let V_pts : Finset ℂ := L_S.biUnion fun s ↦ {s.p, s.q}
  let V := {z : ℂ // z ∈ V_pts}
  let E := {s : ClosedSegment // s ∈ L_S} × Bool
  have hp_mem : ∀ s : {s : ClosedSegment // s ∈ L_S}, s.1.p ∈ V_pts := fun s ↦
    Finset.mem_biUnion.mpr ⟨s.1, s.2, by simp⟩
  have hq_mem : ∀ s : {s : ClosedSegment // s ∈ L_S}, s.1.q ∈ V_pts := fun s ↦
    Finset.mem_biUnion.mpr ⟨s.1, s.2, by simp⟩
  let G : PairedDigraph V E :=
    { src := fun e ↦ if e.2 then ⟨e.1.1.q, hq_mem e.1⟩ else ⟨e.1.1.p, hp_mem e.1⟩
      dst := fun e ↦ if e.2 then ⟨e.1.1.p, hp_mem e.1⟩ else ⟨e.1.1.q, hq_mem e.1⟩
      rev :=
        { toFun := fun e ↦ (e.1, !e.2)
          invFun := fun e ↦ (e.1, !e.2)
          left_inv := fun ⟨s, b⟩ ↦ by cases b <;> rfl
          right_inv := fun ⟨s, b⟩ ↦ by cases b <;> rfl }
      rev_rev := fun ⟨s, b⟩ ↦ by cases b <;> rfl
      rev_ne := fun ⟨s, b⟩ h ↦ by cases b <;> cases h
      src_rev := fun ⟨s, b⟩ ↦ by cases b <;> rfl
      dst_rev := fun ⟨s, b⟩ ↦ by cases b <;> rfl }
  -- Map each non-loop `a ∈ I` to a directed edge of `G`.
  have hex_E : ∀ a : α, a ∈ I → srcF a ≠ dstF a →
      ∃ e : E, (G.src e).1 = srcF a ∧ (G.dst e).1 = dstF a := by
    intro a ha hne
    rcases hedge a ha with heq | ⟨s, hs, ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩⟩
    · exact absurd heq hne
    · exact ⟨(⟨s, hs⟩, false), by simp [G, hp1], by simp [G, hq1]⟩
    · exact ⟨(⟨s, hs⟩, true), by simp [G, hq1], by simp [G, hp1]⟩
  let stepFlow : (a : α) → (a ∈ I) → E → ℝ := fun a ha ↦
    if hne : srcF a ≠ dstF a then walkFlow [(hex_E a ha hne).choose] 1 else 0
  have hstep_nn : ∀ a (ha : a ∈ I) (e : E), 0 ≤ stepFlow a ha e := by
    intro a ha e
    dsimp only [stepFlow]
    split_ifs with hne
    · rw [walkFlow_apply]; positivity
    · exact le_refl 0
  have hstep_div : ∀ a (ha : a ∈ I) (u : V),
      G.div (stepFlow a ha) u =
        (if u.1 = srcF a then 1 else 0) - (if u.1 = dstF a then 1 else 0) := by
    intro a ha u
    by_cases hne : srcF a ≠ dstF a
    · have hsf : stepFlow a ha = walkFlow [(hex_E a ha hne).choose] 1 := dite_eq_left hne
      rw [hsf]
      set e₀ := (hex_E a ha hne).choose
      have hs0 : (G.src e₀).1 = srcF a := (hex_E a ha hne).choose_spec.1
      have hd0 : (G.dst e₀).1 = dstF a := (hex_E a ha hne).choose_spec.2
      have hw1 : G.IsDirectedWalk (G.src e₀) (G.dst e₀) [e₀] :=
        PairedDigraph.IsDirectedWalk.cons rfl (PairedDigraph.IsDirectedWalk.nil _)
      rw [G.div_walkFlow hw1 1 u]
      have h1 : (G.src e₀ = u) ↔ (u.1 = srcF a) := by
        rw [Subtype.ext_iff, hs0, eq_comm]
      have h2 : (G.dst e₀ = u) ↔ (u.1 = dstF a) := by
        rw [Subtype.ext_iff, hd0, eq_comm]
      simp [h1, h2]
    · have hsf : stepFlow a ha = 0 := dite_eq_right hne
      push Not at hne
      rw [hsf, G.div_zero, hne, sub_self]
  let wFun : E → ℝ := fun e ↦ (signedRayCross (G.src e).1 (G.dst e).1 x : ℝ)
  have hstep_wind : ∀ a (ha : a ∈ I),
      ∑ e : E, wFun e * stepFlow a ha e = (signedRayCross (srcF a) (dstF a) x : ℝ) := by
    intro a ha
    by_cases hne : srcF a ≠ dstF a
    · have hsf : stepFlow a ha = walkFlow [(hex_E a ha hne).choose] 1 := dite_eq_left hne
      rw [hsf]
      set e₀ := (hex_E a ha hne).choose
      have hs0 : (G.src e₀).1 = srcF a := (hex_E a ha hne).choose_spec.1
      have hd0 : (G.dst e₀).1 = dstF a := (hex_E a ha hne).choose_spec.2
      have hrew : ∀ e : E, wFun e * walkFlow [e₀] 1 e =
          if e = e₀ then wFun e₀ else 0 := fun e ↦ by
        rw [walkFlow_apply]
        simp only [List.count_cons, List.count_nil, zero_add, beq_iff_eq]
        by_cases h : e = e₀
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [hrew]
      simp [wFun, hs0, hd0]
    · have hsf : stepFlow a ha = 0 := dite_eq_right hne
      push Not at hne
      rw [hsf, hne, signedRayCross_self]; simp
  let xFlow : E → ℝ := ∑ a ∈ I.attach, stepFlow a.1 a.2
  have hx_circ : G.IsCirculation xFlow := by
    rw [PairedDigraph.isCirculation_iff]
    refine ⟨fun e ↦ ?_, fun u ↦ ?_⟩
    · simp only [xFlow, Finset.sum_apply]
      exact Finset.sum_nonneg fun a _ ↦ hstep_nn a.1 a.2 e
    · rw [show G.div xFlow u = ∑ a ∈ I.attach, G.div (stepFlow a.1 a.2) u from
        G.div_sum I.attach (fun a ↦ stepFlow a.1 a.2) u]
      have hrew : ∑ a ∈ I.attach, G.div (stepFlow a.1 a.2) u =
          ∑ a ∈ I, ((if u.1 = srcF a then (1 : ℝ) else 0) - (if u.1 = dstF a then 1 else 0)) := by
        rw [← Finset.sum_attach I]
        exact Finset.sum_congr rfl fun a _ ↦ hstep_div a.1 a.2 u
      rw [hrew, Finset.sum_sub_distrib]
      have h1 : (∑ a ∈ I, if u.1 = srcF a then (1 : ℝ) else 0) =
          ((I.filter fun a ↦ srcF a = u.1).card : ℝ) := by
        rw [Finset.sum_boole]; congr 2; ext a; simp [eq_comm]
      have h2 : (∑ a ∈ I, if u.1 = dstF a then (1 : ℝ) else 0) =
          ((I.filter fun a ↦ dstF a = u.1).card : ℝ) := by
        rw [Finset.sum_boole]; congr 2; ext a; simp [eq_comm]
      rw [h1, h2, hbal u.1, sub_self]
  have hx_wind :
      ∑ e : E, wFun e * xFlow e = ((∑ a ∈ I, signedRayCross (srcF a) (dstF a) x : ℤ) : ℝ) := by
    simp only [xFlow, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrew : ∑ a ∈ I.attach, ∑ e : E, wFun e * stepFlow a.1 a.2 e =
        ∑ a ∈ I.attach, (signedRayCross (srcF a.1) (dstF a.1) x : ℝ) :=
      Finset.sum_congr rfl fun a _ ↦ hstep_wind a.1 a.2
    rw [hrew, ← Int.cast_sum]
    simpa using Finset.sum_attach I (fun a ↦ (signedRayCross (srcF a) (dstF a) x : ℝ))
  -- Decompose `xFlow` into vertex-simple directed cycles!
  obtain ⟨decomp, -, hpos, -, -, hlin⟩ := G.exists_flowDecompose hx_circ
  have hsum_ne : (decomp.map fun p ↦ p.2 * (p.1.edges.map wFun).sum).sum ≠ 0 := by
    rw [hlin wFun, hx_wind]
    exact Int.cast_ne_zero.mpr hwind_ne
  have hex_C : ∃ p ∈ decomp, (p.1.edges.map wFun).sum ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hsum_ne
    refine List.sum_eq_zero fun r hr ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    rw [hall p hp, mul_zero]
  obtain ⟨⟨C, wC⟩, -, hC_ne⟩ := hex_C
  -- Convert `C` to a closed polygon `vs` with `polyTrace vs ⊆ unionObjects ClosedSegment.toSet L_S`
  -- and `polySignedWind vs x ≠ 0`.
  let vs : List ℂ := C.edges.map fun e ↦ (G.src e).1
  have hwalk_edges : ∀ {u v : V} {es : List E},
      G.IsDirectedWalk u v es → es ≠ [] →
      (es.map fun e ↦ (G.src e).1).zip ((es.map fun e ↦ (G.src e).1).tail ++ [v.1]) =
        es.map fun e ↦ ((G.src e).1, (G.dst e).1) := by
    intro u v es hw hne
    induction hw with
    | nil _ => exact absurd rfl hne
    | @cons a c e rest hsrc hrest ih =>
      cases hrest with
      | nil => simp
      | cons hsrc' hrest' =>
        have hrec := ih (List.cons_ne_nil _ _)
        simp only [List.map_cons, List.tail_cons, List.cons_append, List.zip_cons_cons] at hrec ⊢
        rw [hrec, hsrc']
  have hpe_eq : polyEdges vs = C.edges.map fun e ↦ ((G.src e).1, (G.dst e).1) := by
    cases hCe : C.edges with
    | nil => exact absurd hCe C.nonempty
    | cons e₀ rest =>
      have hstart : (G.src e₀).1 = C.start.1 := by
        have hw := C.isWalk; rw [hCe] at hw; cases hw with | cons hs _ => rw [hs]
      have h1 := hwalk_edges C.isWalk C.nonempty
      rw [hCe] at h1
      simp only [List.map_cons, List.tail_cons] at h1
      have hvs_eq : vs = (G.src e₀).1 :: rest.map (fun e ↦ (G.src e).1) := by simp [vs, hCe]
      rw [hvs_eq, polyEdges_cons]
      simpa only [← hstart, List.map_cons] using h1
  have hwind_C : (polySignedWind vs x : ℝ) = (C.edges.map wFun).sum := by
    rw [polySignedWind_eq_sum_map, hpe_eq, List.map_map, Int.cast_list_sum, List.map_map]
    rfl
  have hwind_int_ne : polySignedWind vs x ≠ 0 := fun h0 ↦ hC_ne (by rw [← hwind_C, h0]; simp)
  have htrace_sub : polyTrace vs ⊆ unionObjects ClosedSegment.toSet L_S := by
    intro z hz
    rw [polyTrace_eq_biUnion_polyEdges] at hz
    obtain ⟨ed, hed, hze⟩ := Set.mem_iUnion₂.mp hz
    rw [hpe_eq, List.mem_map] at hed
    obtain ⟨⟨⟨s, hs⟩, b⟩, -, rfl⟩ := hed
    refine mem_unionObjects_iff.mpr ⟨s, hs, ?_⟩
    rw [s.toSet_eq]
    cases b
    · simpa [G] using hze
    · simpa [G, segment_symm] using hze
  have hnot_tr : x ∉ polyTrace vs := fun h ↦ hx_not (htrace_sub h)
  exact (isEnclosed_of_polySignedWind_ne_zero vs hnot_tr hwind_int_ne).mono htrace_sub hx_not

/-- **Sparse straight-line reduction for similarly-sized fat pseudo-disks (`main.tex:485-525`)**:
given a family `𝒪` of similarly-sized fat pseudo-disks with radii `(rMinus, rPlus)` and a finite
point set `X`, there exists a sparse family `L : Finset ClosedSegment` such that, setting
`D = (2 * cellSpan rMinus rPlus + 1) ^ 2`:
1. Every segment `s ∈ L` lies inside some obstacle `obj i` (`i ∈ 𝒪`) that avoids every `x ∈ X`.
2. `L.card ≤ 4 * D * 𝒪.card`.
3. Every segment `s ∈ L` intersects at most `8 * D ^ 2` other segments of `L`.
4. For every enclosing subfamily `S ⊆ 𝒪` (`EnclosesAll X obj S`), there exists a sub-arrangement
   `L_S ⊆ L` with `L_S.card ≤ 4 * D * S.card` that encloses every point `x ∈ X`. -/
theorem exists_sparse_segments_for_fatPseudoDisks {ι : Type*} {rMinus rPlus : ℝ}
    {𝒪 : Finset ι} {obj : ι → Set ℂ}
    (hfat : FatPseudoDiskFamily rMinus rPlus 𝒪 obj) (X : Finset ℂ) :
    let D := (2 * cellSpan rMinus rPlus + 1) ^ 2
    ∃ L : Finset ClosedSegment,
      (∀ s ∈ L, ∃ i ∈ 𝒪, s.toSet ⊆ obj i ∧ ∀ x ∈ X, x ∉ obj i) ∧
      L.card ≤ 4 * D * 𝒪.card ∧
      (∀ s ∈ L, (@Finset.filter _ (fun s' ↦ s' ≠ s ∧ (s.toSet ∩ s'.toSet).Nonempty)
        (Classical.decPred _) L).card ≤ 8 * D ^ 2) ∧
      (∀ S ⊆ 𝒪, EnclosesAll X obj S →
        ∃ L_S ⊆ L, L_S.card ≤ 4 * D * S.card ∧
          ∀ x ∈ X, IsEnclosed (unionObjects ClosedSegment.toSet L_S) x) := by
  classical
  let D : ℕ := (2 * cellSpan rMinus rPlus + 1) ^ 2
  let 𝒪' : Finset ι := validObstacles X obj 𝒪
  have h𝒪'_sub : 𝒪' ⊆ 𝒪 := validObstacles_subset X obj 𝒪
  have hfat' : FatPseudoDiskFamily rMinus rPlus 𝒪' obj :=
    { rMinus_pos := hfat.rMinus_pos
      rMinus_le_rPlus := hfat.rMinus_le_rPlus
      convex := fun i hi ↦ hfat.convex i (h𝒪'_sub hi)
      isClosed := fun i hi ↦ hfat.isClosed i (h𝒪'_sub hi)
      concentric := fun i hi ↦ hfat.concentric i (h𝒪'_sub hi)
      pseudoDisk := fun i hi j hj hne ↦ hfat.pseudoDisk i (h𝒪'_sub hi) j (h𝒪'_sub hj) hne }
  let centerOf : ι → ℂ := fun i ↦ if h : i ∈ 𝒪 then (hfat.concentric i h).choose else 0
  have hball_sub : ∀ i ∈ 𝒪, Metric.closedBall (centerOf i) rMinus ⊆ obj i := fun i hi ↦ by
    simp only [centerOf, hi, ↓reduceDIte]; exact (hfat.concentric i hi).choose_spec.1
  have hsub_ball : ∀ i ∈ 𝒪, obj i ⊆ Metric.closedBall (centerOf i) rPlus := fun i hi ↦ by
    simp only [centerOf, hi, ↓reduceDIte]; exact (hfat.concentric i hi).choose_spec.2
  have havoid' : ∀ i ∈ 𝒪', ∀ x ∈ X, x ∉ obj i := fun i hi x hx ↦
    notMem_of_mem_validObstacles hi hx
  let cellOf : ι → ℤ × ℤ := fun i ↦ gridCell rMinus (centerOf i)
  let zOf : ℤ × ℤ → ℂ := cellCenter rMinus
  have hzOf_int : ∀ i ∈ 𝒪', zOf (cellOf i) ∈ interior (obj i) := fun i hi ↦
    cellCenter_mem_interior hfat.rMinus_pos (hball_sub i (h𝒪'_sub hi))
  -- For each pair `(i, j)` of intersecting obstacles, choose a canonical midpoint `mid (i, j)`.
  let mid : ι × ι → ℂ := fun p ↦
    if h : (obj p.1 ∩ obj p.2).Nonempty then h.choose else 0
  have hmid_spec : ∀ p : ι × ι, (obj p.1 ∩ obj p.2).Nonempty → mid p ∈ obj p.1 ∩ obj p.2 := by
    intro p h; simp only [mid, h, ↓reduceDIte]; exact h.choose_spec
  -- Intersecting pairs of `𝒪'` between cells `(b₁, b₂)`.
  let pairSet : (ℤ × ℤ) → (ℤ × ℤ) → Finset (ι × ι) := fun b₁ b₂ ↦
    (𝒪' ×ˢ 𝒪').filter fun p ↦
      cellOf p.1 = b₁ ∧ cellOf p.2 = b₂ ∧ (obj p.1 ∩ obj p.2).Nonempty
  -- Choose the two extreme pairs `eMin, eMax` for every pair `(b₁, b₂)` with `b₁ ≠ b₂` and nonempty
  -- `pairSet b₁ b₂` via `exists_min_max_edge`.
  have hex_minmax : ∀ b₁ b₂ : ℤ × ℤ, b₁ ≠ b₂ → (pairSet b₁ b₂).Nonempty →
      ∃ eMin ∈ pairSet b₁ b₂, ∃ eMax ∈ pairSet b₁ b₂, ∀ e ∈ pairSet b₁ b₂, ∀ x ∈ X,
        polySignedWind [zOf b₁, mid e, zOf b₂, mid eMin] x = 0 ∨
        polySignedWind [zOf b₁, mid e, zOf b₂, mid eMax] x = 0 := by
    intro b₁ b₂ hne hne_ps
    exact exists_min_max_edge hfat' havoid' (cellCenter_injective hfat.rMinus_pos |>.ne hne)
      hne_ps
      (fun e he ↦ Finset.mem_product.mp (Finset.mem_filter.mp he).1)
      (fun e he ↦ by
        have h1 := Finset.mem_product.mp (Finset.mem_filter.mp he).1
        have h2 := (Finset.mem_filter.mp he).2
        exact ⟨h2.1 ▸ hzOf_int e.1 h1.1, h2.2.1 ▸ hzOf_int e.2 h1.2⟩)
      mid (fun e he ↦ hmid_spec e (Finset.mem_filter.mp he).2.2.2)
  let segOfPair : (ℤ × ℤ) → (ℤ × ℤ) → (ι × ι) → Finset ClosedSegment := fun b₁ b₂ e ↦
    (if h1 : zOf b₁ ≠ mid e then {⟨zOf b₁, mid e, h1⟩} else ∅) ∪
    (if h2 : mid e ≠ zOf b₂ then {⟨mid e, zOf b₂, h2⟩} else ∅)
  have hcard_segOfPair : ∀ b₁ b₂ e, (segOfPair b₁ b₂ e).card ≤ 2 := by
    intro b₁ b₂ e
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (if h1 : zOf b₁ ≠ mid e then ({⟨zOf b₁, mid e, h1⟩} : Finset ClosedSegment)
        else ∅).card ≤ 1 := by split_ifs <;> simp
    have h2 : (if h2 : mid e ≠ zOf b₂ then ({⟨mid e, zOf b₂, h2⟩} : Finset ClosedSegment)
        else ∅).card ≤ 1 := by split_ifs <;> simp
    omega
  let pairSegs : (ℤ × ℤ) × (ℤ × ℤ) → Finset ClosedSegment := fun bp ↦
    if h : bp.1 ≠ bp.2 ∧ (pairSet bp.1 bp.2).Nonempty then
      let eMin := (hex_minmax bp.1 bp.2 h.1 h.2).choose
      let eMax := (hex_minmax bp.1 bp.2 h.1 h.2).choose_spec.2.choose
      segOfPair bp.1 bp.2 eMin ∪ segOfPair bp.1 bp.2 eMax
    else ∅
  have hcard_pairSegs : ∀ bp, (pairSegs bp).card ≤ 4 := by
    intro bp
    dsimp only [pairSegs]
    split_ifs with h
    · exact (Finset.card_union_le _ _).trans
        (by
          have h1 := hcard_segOfPair bp.1 bp.2 (hex_minmax bp.1 bp.2 h.1 h.2).choose
          have h2 := hcard_segOfPair bp.1 bp.2
            (hex_minmax bp.1 bp.2 h.1 h.2).choose_spec.2.choose
          omega)
    · simp
  let cellsOf : Finset ι → Finset (ℤ × ℤ) := fun T ↦ T.image cellOf
  let relPairsOf : Finset ι → Finset ((ℤ × ℤ) × (ℤ × ℤ)) := fun T ↦
    ((cellsOf T).biUnion fun b₁ ↦
      (relevantNeighbors (cellSpan rMinus rPlus) b₁).image fun b₂ ↦ (b₁, b₂)).filter
      fun bp ↦ lexCellLt bp.1 bp.2 ∧ bp.2 ∈ cellsOf T
  have hcard_relPairsOf : ∀ T : Finset ι, (relPairsOf T).card ≤ D * T.card := by
    intro T
    refine (Finset.card_filter_le _ _).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ b₁ ∈ cellsOf T, ((relevantNeighbors (cellSpan rMinus rPlus) b₁).image
              fun b₂ ↦ (b₁, b₂)).card
        ≤ ∑ _b₁ ∈ cellsOf T, D := Finset.sum_le_sum fun b₁ _ ↦
          Finset.card_image_le.trans (by rw [card_relevantNeighbors])
      _ = (cellsOf T).card * D := by simp
      _ ≤ T.card * D := Nat.mul_le_mul_right D Finset.card_image_le
      _ = D * T.card := Nat.mul_comm _ _
  let L_of : Finset ι → Finset ClosedSegment := fun T ↦ (relPairsOf T).biUnion pairSegs
  have hcard_L_of : ∀ T : Finset ι, (L_of T).card ≤ 4 * D * T.card := by
    intro T
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ bp ∈ relPairsOf T, (pairSegs bp).card
        ≤ ∑ _bp ∈ relPairsOf T, 4 := Finset.sum_le_sum fun bp _ ↦ hcard_pairSegs bp
      _ = (relPairsOf T).card * 4 := by simp
      _ ≤ (D * T.card) * 4 := Nat.mul_le_mul_right 4 (hcard_relPairsOf T)
      _ = 4 * D * T.card := by ring
  let L : Finset ClosedSegment := L_of 𝒪'
  -- Every segment `s ∈ pairSegs bp` has an owner `i ∈ 𝒪'` with `s.toSet ⊆ obj i` and
  -- `cellOf i = bp.1 ∨ cellOf i = bp.2`.
  have hpairSegs_own : ∀ bp s, s ∈ pairSegs bp →
      ∃ i ∈ 𝒪', s.toSet ⊆ obj i ∧ (cellOf i = bp.1 ∨ cellOf i = bp.2) := by
    intro bp s hs_bp
    dsimp only [pairSegs] at hs_bp
    split_ifs at hs_bp with h
    · have hseg_own : ∀ e ∈ pairSet bp.1 bp.2, s ∈ segOfPair bp.1 bp.2 e →
          ∃ i ∈ 𝒪', s.toSet ⊆ obj i ∧ (cellOf i = bp.1 ∨ cellOf i = bp.2) := by
        intro e he hse
        have hmem := Finset.mem_product.mp (Finset.mem_filter.mp he).1
        have hcells := (Finset.mem_filter.mp he).2
        have hmid_e := hmid_spec e hcells.2.2
        rcases Finset.mem_union.mp hse with h1 | h2
        · split_ifs at h1 with hne1
          · rw [Finset.mem_singleton.mp h1]
            refine ⟨e.1, hmem.1, ?_, Or.inl hcells.1⟩
            rw [ClosedSegment.toSet_eq]
            have hz1 := hzOf_int e.1 hmem.1
            rw [hcells.1] at hz1
            exact (hfat'.convex e.1 hmem.1).segment_subset (interior_subset hz1) hmid_e.1
          · exact absurd h1 (Finset.notMem_empty _)
        · split_ifs at h2 with hne2
          · rw [Finset.mem_singleton.mp h2]
            refine ⟨e.2, hmem.2, ?_, Or.inr hcells.2.1⟩
            rw [ClosedSegment.toSet_eq]
            have hz2 := hzOf_int e.2 hmem.2
            rw [hcells.2.1] at hz2
            exact (hfat'.convex e.2 hmem.2).segment_subset hmid_e.2 (interior_subset hz2)
          · exact absurd h2 (Finset.notMem_empty _)
      have hspec := (hex_minmax bp.1 bp.2 h.1 h.2).choose_spec
      rcases Finset.mem_union.mp hs_bp with h1 | h2
      · exact hseg_own _ hspec.1 h1
      · exact hseg_own _ hspec.2.choose_spec.1 h2
    · exact absurd hs_bp (Finset.notMem_empty _)
  have hrel_symm : ∀ b₁ b₂ : ℤ × ℤ,
      b₂ ∈ relevantNeighbors (cellSpan rMinus rPlus) b₁ →
      b₁ ∈ relevantNeighbors (cellSpan rMinus rPlus) b₂ := by
    intro b₁ b₂ h
    rw [mem_relevantNeighbors_iff] at h ⊢
    exact ⟨by rw [abs_sub_comm]; exact h.1, by rw [abs_sub_comm]; exact h.2⟩
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · -- Property 1: owner in `𝒪`, subset of `obj i`, avoiding `X`.
    intro s hs
    obtain ⟨bp, -, hs_bp⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨i, hi, hsub, -⟩ := hpairSegs_own bp s hs_bp
    exact ⟨i, h𝒪'_sub hi, hsub, fun x hx ↦ havoid' i hi x hx⟩
  · -- Property 2: `L.card ≤ 4 * D * 𝒪.card`.
    exact (hcard_L_of 𝒪').trans (Nat.mul_le_mul_left _ (Finset.card_le_card h𝒪'_sub))
  · -- Property 3: every `s ∈ L` intersects at most `8 * D ^ 2` other segments of `L`.
    intro s hs
    obtain ⟨bp, -, hs_bp⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨i_s, hi_s, hsub_s, -⟩ := hpairSegs_own bp s hs_bp
    let Ksp : ℕ := cellSpan rMinus rPlus
    let b_s : ℤ × ℤ := cellOf i_s
    let nearPairs1 : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
      (relevantNeighbors Ksp b_s).biUnion fun b₁ ↦
        (relevantNeighbors Ksp b₁).image fun b₂ ↦ (b₁, b₂)
    let nearPairs2 : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
      (relevantNeighbors Ksp b_s).biUnion fun b₂ ↦
        (relevantNeighbors Ksp b₂).image fun b₁ ↦ (b₁, b₂)
    have hsub_nbr : (L.filter fun s' ↦ s' ≠ s ∧ (s.toSet ∩ s'.toSet).Nonempty) ⊆
        (nearPairs1 ∪ nearPairs2).biUnion pairSegs := by
      intro s' hs'
      obtain ⟨hs'L, -, hinter⟩ := Finset.mem_filter.mp hs'
      obtain ⟨bp', hbp', hs'_bp'⟩ := Finset.mem_biUnion.mp hs'L
      obtain ⟨i', hi', hsub', hcell'⟩ := hpairSegs_own bp' s' hs'_bp'
      have hinter_obj : (obj i_s ∩ obj i').Nonempty := by
        obtain ⟨w, hw1, hw2⟩ := hinter; exact ⟨w, hsub_s hw1, hsub' hw2⟩
      have hnear_i' : cellOf i' ∈ relevantNeighbors Ksp b_s :=
        mem_relevantNeighbors_of_inter_nonempty hfat.rMinus_pos
          (hsub_ball i_s (h𝒪'_sub hi_s)) (hsub_ball i' (h𝒪'_sub hi')) hinter_obj
      have hbp'_rel : bp'.2 ∈ relevantNeighbors Ksp bp'.1 := by
        have hmem := (Finset.mem_filter.mp hbp').1
        obtain ⟨b₁, -, hb2⟩ := Finset.mem_biUnion.mp hmem
        obtain ⟨b₂, hb₂, heq⟩ := Finset.mem_image.mp hb2
        rcases bp' with ⟨a, b⟩
        simp only [Prod.mk.injEq] at heq
        rw [← heq.1, ← heq.2]; exact hb₂
      refine Finset.mem_biUnion.mpr ⟨bp', ?_, hs'_bp'⟩
      rcases hcell' with hc1 | hc2
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨bp'.1, hc1 ▸ hnear_i', ?_⟩)
        exact Finset.mem_image.mpr ⟨bp'.2, hbp'_rel, rfl⟩
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨bp'.2, hc2 ▸ hnear_i', ?_⟩)
        exact Finset.mem_image.mpr ⟨bp'.1, hrel_symm _ _ hbp'_rel, rfl⟩
    have hcard_np1 : nearPairs1.card ≤ D ^ 2 := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ b₁ ∈ relevantNeighbors Ksp b_s,
              ((relevantNeighbors Ksp b₁).image fun b₂ ↦ (b₁, b₂)).card
          ≤ ∑ _b₁ ∈ relevantNeighbors Ksp b_s, D := Finset.sum_le_sum fun b₁ _ ↦
            Finset.card_image_le.trans (by rw [card_relevantNeighbors])
        _ = D ^ 2 := by
          dsimp only [Ksp, D]; rw [Finset.sum_const, smul_eq_mul, card_relevantNeighbors]; ring
    have hcard_np2 : nearPairs2.card ≤ D ^ 2 := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ b₂ ∈ relevantNeighbors Ksp b_s,
              ((relevantNeighbors Ksp b₂).image fun b₁ ↦ (b₁, b₂)).card
          ≤ ∑ _b₂ ∈ relevantNeighbors Ksp b_s, D := Finset.sum_le_sum fun b₂ _ ↦
            Finset.card_image_le.trans (by rw [card_relevantNeighbors])
        _ = D ^ 2 := by
          dsimp only [Ksp, D]; rw [Finset.sum_const, smul_eq_mul, card_relevantNeighbors]; ring
    rw [Finset.filter_congr_decidable]
    refine (Finset.card_le_card hsub_nbr).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ bp' ∈ nearPairs1 ∪ nearPairs2, (pairSegs bp').card
        ≤ ∑ _bp' ∈ nearPairs1 ∪ nearPairs2, 4 := Finset.sum_le_sum fun bp' _ ↦ hcard_pairSegs bp'
      _ = (nearPairs1 ∪ nearPairs2).card * 4 := by simp
      _ ≤ (nearPairs1.card + nearPairs2.card) * 4 :=
        Nat.mul_le_mul_right 4 (Finset.card_union_le _ _)
      _ ≤ (D ^ 2 + D ^ 2) * 4 := Nat.mul_le_mul_right 4 (Nat.add_le_add hcard_np1 hcard_np2)
      _ = 8 * D ^ 2 := by ring
  · -- Property 4: every enclosing `S ⊆ 𝒪` yields `L_S ⊆ L` (`|L_S| ≤ 4 * D * |S|`) enclosing `X`.
    intro S hS_sub hencl_S
    have hS' : S ⊆ 𝒪' := subset_validObstacles_of_enclosesAll hS_sub hencl_S
    let L_S : Finset ClosedSegment := L_of S
    have hLS_sub : L_S ⊆ L := by
      refine Finset.biUnion_subset_biUnion_of_subset_left pairSegs ?_
      intro bp hbp
      obtain ⟨h1, hlt, hb2⟩ := Finset.mem_filter.mp hbp
      obtain ⟨b₁, hb₁, hb2_img⟩ := Finset.mem_biUnion.mp h1
      have hcells_sub : cellsOf S ⊆ cellsOf 𝒪' := Finset.image_subset_image hS'
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨b₁, hcells_sub hb₁, hb2_img⟩,
        hlt, hcells_sub hb2⟩
    refine ⟨L_S, hLS_sub, hcard_L_of S, fun x hx ↦ ?_⟩
    have hx_not_LS : x ∉ unionObjects ClosedSegment.toSet L_S := by
      intro hm
      obtain ⟨s, hs, hxs⟩ := mem_unionObjects_iff.mp hm
      obtain ⟨bp, -, hs_bp⟩ := Finset.mem_biUnion.mp (hLS_sub hs)
      obtain ⟨i, hi, hsub, -⟩ := hpairSegs_own bp s hs_bp
      exact havoid' i hi x hx (hsub hxs)
    have hencl_x : IsEnclosed (unionObjects obj S) x := (enclosesAll_iff.mp hencl_S) x hx
    let K_S : Set ℂ := unionObjects obj S
    have hKS_comp : IsCompact K_S := isCompact_unionObjects fun i hi ↦ hfat'.isCompact (hS' hi)
    have hKS_closed : IsClosed K_S := hKS_comp.isClosed
    obtain ⟨r_x, hr_x, hball_x⟩ := Metric.isOpen_iff.mp hKS_closed.isOpen_compl x hencl_x.notMem
    set ε : ℝ := r_x / 4 with hε_eq
    have hε_pos : 0 < ε := by positivity
    have hnear_pair : ∀ p : ι × ι, p ∈ S ×ˢ S →
        ∃ δ > 0, ∀ a ∈ obj p.1, ∀ b ∈ obj p.2, dist a b < δ →
          ∃ m ∈ obj p.1 ∩ obj p.2, dist a m < ε := by
      intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      exact exists_near_inter_of_isCompact (hfat'.isCompact (hS' h1))
        (hfat'.isCompact (hS' h2)) hε_pos
    choose δ_p hδ_p_pos hδ_p_spec using hnear_pair
    let δSet : Finset ℝ := insert (r_x / 4) ((S ×ˢ S).attach.image fun p ↦ δ_p p.1 p.2)
    have hδSet_ne : δSet.Nonempty := ⟨r_x / 4, Finset.mem_insert_self _ _⟩
    let δ_min : ℝ := δSet.min' hδSet_ne
    have hδ_min_pos : 0 < δ_min := by
      have hm := Finset.min'_mem δSet hδSet_ne
      rcases Finset.mem_insert.mp hm with heq | hmem
      · change 0 < δSet.min' hδSet_ne; rw [heq]; positivity
      · obtain ⟨p, -, heq⟩ := Finset.mem_image.mp hmem
        change 0 < δSet.min' hδSet_ne; rw [← heq]; exact hδ_p_pos p.1 p.2
    have hδ_le_rx : δ_min ≤ r_x / 4 := Finset.min'_le δSet _ (Finset.mem_insert_self _ _)
    have hδ_le_p : ∀ {i j : ι} (hi : i ∈ S) (hj : j ∈ S),
        δ_min ≤ δ_p (i, j) (Finset.mem_product.mpr ⟨hi, hj⟩) := by
      intro i j hi hj
      refine Finset.min'_le δSet _ (Finset.mem_insert_of_mem ?_)
      exact Finset.mem_image.mpr ⟨⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩⟩,
        Finset.mem_attach _ _, rfl⟩
    set h : ℝ := δ_min / 6 with hh_eq
    have hh_pos : 0 < h := by positivity
    have hball_2h : Metric.ball x (2 * h) ⊆ K_Sᶜ :=
      (Metric.ball_subset_ball (by linarith [hh_eq, hδ_le_rx, hr_x] : 2 * h ≤ r_x)).trans hball_x
    obtain ⟨E_bd, hE_len, hE_bal, hE_wind, hE_near⟩ :=
      exists_gridBoundary_circulation hencl_x hh_pos hball_2h
    -- Pick an obstacle `obsOf u ∈ S` and witness `witOf u ∈ obj (obsOf u)` within `< 2 * h` of
    -- every boundary vertex `u` of `E_bd`.
    let V_bd : Finset (ℤ × ℤ) := E_bd.image Prod.fst ∪ E_bd.image Prod.snd
    have hex_v : ∀ u ∈ V_bd, ∃ i ∈ S, ∃ w ∈ obj i, dist (gridPt x h u) w < 2 * h := by
      intro u hu
      have hnear_u : ∃ w ∈ K_S, dist (gridPt x h u) w < 2 * h := by
        rcases Finset.mem_union.mp hu with h1 | h2
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1; exact (hE_near e he).1
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2; exact (hE_near e he).2
      obtain ⟨w, hwK, hdw⟩ := hnear_u
      obtain ⟨i, hi, hwi⟩ := mem_unionObjects_iff.mp hwK
      exact ⟨i, hi, w, hwi, hdw⟩
    let obsOf : (u : ℤ × ℤ) → (u ∈ V_bd) → ι := fun u hu ↦ (hex_v u hu).choose
    let witOf : (u : ℤ × ℤ) → (u ∈ V_bd) → ℂ := fun u hu ↦ (hex_v u hu).choose_spec.2.choose
    have hobs_mem : ∀ u (hu : u ∈ V_bd), obsOf u hu ∈ S := fun u hu ↦ (hex_v u hu).choose_spec.1
    have hwit_mem : ∀ u (hu : u ∈ V_bd), witOf u hu ∈ obj (obsOf u hu) := fun u hu ↦
      (hex_v u hu).choose_spec.2.choose_spec.1
    have hwit_dist : ∀ u (hu : u ∈ V_bd), dist (gridPt x h u) (witOf u hu) < 2 * h := fun u hu ↦
      (hex_v u hu).choose_spec.2.choose_spec.2
    -- Helper: for every `e = (u, v) ∈ E_bd`, get a replacement midpoint `repMid e` preserving the
    -- 2-segment winding around `x` and lying in `L_S`!
    have hmem_fst : ∀ {e : (ℤ × ℤ) × (ℤ × ℤ)}, e ∈ E_bd → e.1 ∈ V_bd := fun {e} he ↦
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)
    have hmem_snd : ∀ {e : (ℤ × ℤ) × (ℤ × ℤ)}, e ∈ E_bd → e.2 ∈ V_bd := fun {e} he ↦
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)
    let φ : (u : ℤ × ℤ) → (u ∈ V_bd) → ℤ := fun u hu ↦
      signedRayCross (gridPt x h u) (witOf u hu) x +
      signedRayCross (witOf u hu) (zOf (cellOf (obsOf u hu))) x
    have hstep_rep : ∀ e (he : e ∈ E_bd),
        let iu := obsOf e.1 (hmem_fst he)
        let iv := obsOf e.2 (hmem_snd he)
        let bu := cellOf iu
        let bv := cellOf iv
        ∃ m' : ℂ,
          signedRayCross (gridPt x h e.1) (gridPt x h e.2) x =
            (signedRayCross (zOf bu) m' x + signedRayCross m' (zOf bv) x) +
            (φ e.1 (hmem_fst he) - φ e.2 (hmem_snd he)) ∧
          (zOf bu = m' ∨ ∃ s ∈ L_S,
            (s.p = zOf bu ∧ s.q = m') ∨ (s.p = m' ∧ s.q = zOf bu)) ∧
          (m' = zOf bv ∨ ∃ s ∈ L_S,
            (s.p = m' ∧ s.q = zOf bv) ∨ (s.p = zOf bv ∧ s.q = m')) := by
      intro e he iu iv bu bv
      have hiu : iu ∈ S := hobs_mem e.1 (hmem_fst he)
      have hiv : iv ∈ S := hobs_mem e.2 (hmem_snd he)
      set wu := witOf e.1 (hmem_fst he)
      set wv := witOf e.2 (hmem_snd he)
      have hwu : wu ∈ obj iu := hwit_mem e.1 (hmem_fst he)
      have hwv : wv ∈ obj iv := hwit_mem e.2 (hmem_snd he)
      have hd_uv : dist wu wv < δ_p (iu, iv) (Finset.mem_product.mpr ⟨hiu, hiv⟩) := by
        have h1 : dist wu (gridPt x h e.1) < 2 * h := by
          rw [dist_comm]; exact hwit_dist e.1 (hmem_fst he)
        have h2 : dist (gridPt x h e.1) (gridPt x h e.2) = h := hE_len e he
        have h3 : dist (gridPt x h e.2) wv < 2 * h := hwit_dist e.2 (hmem_snd he)
        have htri : dist wu wv ≤ dist wu (gridPt x h e.1) +
            dist (gridPt x h e.1) (gridPt x h e.2) + dist (gridPt x h e.2) wv := by
          linarith [dist_triangle wu (gridPt x h e.1) wv,
            dist_triangle (gridPt x h e.1) (gridPt x h e.2) wv]
        have hle := hδ_le_p hiu hiv
        linarith [hh_eq, hδ_min_pos]
      obtain ⟨m, ⟨hm_u, hm_v⟩, hdm⟩ := hδ_p_spec (iu, iv) (Finset.mem_product.mpr ⟨hiu, hiv⟩)
        wu hwu wv hwv hd_uv
      -- All 5 points `pt e.1, pt e.2, wu, wv, m` lie in `ball wu (r_x / 2)`, which avoids `x`!
      have hx_not_B : x ∉ Metric.ball wu (r_x / 2) := by
        intro hxB
        have hwuK : wu ∈ K_S := mem_unionObjects_iff.mpr ⟨iu, hiu, hwu⟩
        have hge : r_x ≤ dist x wu := by
          by_contra hlt; push Not at hlt
          exact hball_x (Metric.mem_ball.mpr (by rwa [dist_comm])) hwuK
        linarith [Metric.mem_ball.mp hxB]
      have hpt1_B : gridPt x h e.1 ∈ Metric.ball wu (r_x / 2) := by
        rw [Metric.mem_ball]; linarith [hwit_dist e.1 (hmem_fst he), hh_eq, hδ_le_rx]
      have hpt2_B : gridPt x h e.2 ∈ Metric.ball wu (r_x / 2) := by
        rw [Metric.mem_ball]
        have h1 : dist (gridPt x h e.2) wu ≤
            dist (gridPt x h e.2) (gridPt x h e.1) + dist (gridPt x h e.1) wu :=
          dist_triangle _ _ _
        rw [dist_comm (gridPt x h e.2) (gridPt x h e.1), hE_len e he] at h1
        linarith [hwit_dist e.1 (hmem_fst he), hh_eq, hδ_le_rx]
      have hwu_B : wu ∈ Metric.ball wu (r_x / 2) := Metric.mem_ball_self (by positivity)
      have hwv_B : wv ∈ Metric.ball wu (r_x / 2) := by
        rw [Metric.mem_ball, dist_comm]
        have htri : dist wu wv ≤ dist wu (gridPt x h e.1) +
            dist (gridPt x h e.1) (gridPt x h e.2) + dist (gridPt x h e.2) wv := by
          linarith [dist_triangle wu (gridPt x h e.1) wv,
            dist_triangle (gridPt x h e.1) (gridPt x h e.2) wv]
        rw [dist_comm wu (gridPt x h e.1), hE_len e he] at htri
        linarith [hwit_dist e.1 (hmem_fst he), hwit_dist e.2 (hmem_snd he), hh_eq, hδ_le_rx]
      have hm_B : m ∈ Metric.ball wu (r_x / 2) := by
        rw [Metric.mem_ball, dist_comm]; linarith [hε_eq]
      have hconvB := convex_ball wu (r_x / 2)
      -- Deform `pt e.1 → pt e.2` to `zOf bu → m → zOf bv` plus `φ e.1 - φ e.2`!
      have hdef1 : signedRayCross (gridPt x h e.1) (gridPt x h e.2) x =
          signedRayCross (gridPt x h e.1) wv x + signedRayCross wv (gridPt x h e.2) x :=
        signedRayCross_eq_add_of_convex_avoid hconvB hpt1_B hpt2_B hwv_B hx_not_B
      have hdef2 : signedRayCross (gridPt x h e.1) wv x =
          signedRayCross (gridPt x h e.1) wu x + signedRayCross wu wv x :=
        signedRayCross_eq_add_of_convex_avoid hconvB hpt1_B hwv_B hwu_B hx_not_B
      have hdef3 : signedRayCross wu wv x = signedRayCross wu m x + signedRayCross m wv x :=
        signedRayCross_eq_add_of_convex_avoid hconvB hwu_B hwv_B hm_B hx_not_B
      have hzu_mem : zOf bu ∈ obj iu := interior_subset (hzOf_int iu (hS' hiu))
      have hzv_mem : zOf bv ∈ obj iv := interior_subset (hzOf_int iv (hS' hiv))
      have hdef4 : signedRayCross wu m x =
          signedRayCross wu (zOf bu) x + signedRayCross (zOf bu) m x :=
        signedRayCross_eq_add_of_convex_avoid (hfat'.convex iu (hS' hiu)) hwu hm_u hzu_mem
          (havoid' iu (hS' hiu) x hx)
      have hdef5 : signedRayCross m wv x =
          signedRayCross m (zOf bv) x + signedRayCross (zOf bv) wv x :=
        signedRayCross_eq_add_of_convex_avoid (hfat'.convex iv (hS' hiv)) hm_v hwv hzv_mem
          (havoid' iv (hS' hiv) x hx)
      have hbase_eq : signedRayCross (gridPt x h e.1) (gridPt x h e.2) x =
          (signedRayCross (zOf bu) m x + signedRayCross m (zOf bv) x) +
          (φ e.1 (hmem_fst he) - φ e.2 (hmem_snd he)) := by
        dsimp only [φ, bu, bv, iu, iv]
        dsimp only [wu, wv, bu, bv, iu, iv] at hdef1 hdef2 hdef3 hdef4 hdef5
        rw [signedRayCross_reverse (gridPt x h e.2) (witOf e.2 (hmem_snd he)) x] at hdef1
        rw [signedRayCross_reverse (witOf e.2 (hmem_snd he))
          (zOf (cellOf (obsOf e.2 (hmem_snd he)))) x] at hdef5
        omega
      -- Helper: any other point `m₀ ∈ obj iu ∩ obj iv` yields the exact same 2-segment sum!
      have hswap_m : ∀ m₀ ∈ obj iu ∩ obj iv,
          signedRayCross (zOf bu) m x + signedRayCross m (zOf bv) x =
          signedRayCross (zOf bu) m₀ x + signedRayCross m₀ (zOf bv) x := by
        intro m₀ ⟨hm0u, hm0v⟩
        have h1 := signedRayCross_eq_add_of_convex_avoid (hfat'.convex iu (hS' hiu)) hzu_mem hm_u
          hm0u (havoid' iu (hS' hiu) x hx)
        have h2 := signedRayCross_eq_add_of_convex_avoid (hfat'.convex iv (hS' hiv)) hm_v hzv_mem
          hm0v (havoid' iv (hS' hiv) x hx)
        rw [signedRayCross_reverse m₀ m x] at h2
        omega
      -- Unified helper for any ordered pair `b₁ < b₂` of intersecting obstacles `(i₁, i₂)` in `S`.
      have hrep_ord : ∀ (b₁ b₂ : ℤ × ℤ) (i₁ i₂ : ι),
          i₁ ∈ S → i₂ ∈ S → cellOf i₁ = b₁ → cellOf i₂ = b₂ → lexCellLt b₁ b₂ →
          (obj i₁ ∩ obj i₂).Nonempty →
          ∃ m' : ℂ,
            signedRayCross (zOf b₁) (mid (i₁, i₂)) x + signedRayCross (mid (i₁, i₂)) (zOf b₂) x =
            signedRayCross (zOf b₁) m' x + signedRayCross m' (zOf b₂) x ∧
            (zOf b₁ = m' ∨ ∃ s ∈ L_S,
              (s.p = zOf b₁ ∧ s.q = m') ∨ (s.p = m' ∧ s.q = zOf b₁)) ∧
            (m' = zOf b₂ ∨ ∃ s ∈ L_S,
              (s.p = m' ∧ s.q = zOf b₂) ∨ (s.p = zOf b₂ ∧ s.q = m')) := by
        intro b₁ b₂ i₁ i₂ hi₁ hi₂ hc₁ hc₂ hlt hne_int
        have hne_b : b₁ ≠ b₂ := fun h ↦ lexCellLt_asymm hlt (h ▸ hlt)
        have hrel : b₂ ∈ relevantNeighbors (cellSpan rMinus rPlus) b₁ := by
          rw [← hc₁, ← hc₂]
          exact mem_relevantNeighbors_of_inter_nonempty hfat.rMinus_pos
            (hsub_ball i₁ (h𝒪'_sub (hS' hi₁))) (hsub_ball i₂ (h𝒪'_sub (hS' hi₂))) hne_int
        have hbp_in : (b₁, b₂) ∈ relPairsOf S := Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨b₁, Finset.mem_image.mpr ⟨i₁, hi₁, hc₁⟩,
            Finset.mem_image.mpr ⟨b₂, hrel, rfl⟩⟩, hlt, Finset.mem_image.mpr ⟨i₂, hi₂, hc₂⟩⟩
        have he_ps : (i₁, i₂) ∈ pairSet b₁ b₂ := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hS' hi₁, hS' hi₂⟩, hc₁, hc₂, hne_int⟩
        have hps_ne : (pairSet b₁ b₂).Nonempty := ⟨(i₁, i₂), he_ps⟩
        set eMin := (hex_minmax b₁ b₂ hne_b hps_ne).choose
        set eMax := (hex_minmax b₁ b₂ hne_b hps_ne).choose_spec.2.choose
        have hspec :=
          (hex_minmax b₁ b₂ hne_b hps_ne).choose_spec.2.choose_spec.2 (i₁, i₂) he_ps x hx
        have hquad_eq : ∀ e' : ι × ι,
            polySignedWind [zOf b₁, mid (i₁, i₂), zOf b₂, mid e'] x = 0 →
            signedRayCross (zOf b₁) (mid (i₁, i₂)) x + signedRayCross (mid (i₁, i₂)) (zOf b₂) x =
            signedRayCross (zOf b₁) (mid e') x + signedRayCross (mid e') (zOf b₂) x := by
          intro e' h0
          rw [polySignedWind_eq_sum_map, polyEdges_cons] at h0
          simp only [List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h0
          rw [signedRayCross_reverse (mid e') (zOf b₂) x,
            signedRayCross_reverse (zOf b₁) (mid e') x] at h0
          omega
        have hseg_in_LS : ∀ e' : ι × ι, segOfPair b₁ b₂ e' ⊆ pairSegs (b₁, b₂) →
            (zOf b₁ = mid e' ∨ ∃ s ∈ L_S,
              (s.p = zOf b₁ ∧ s.q = mid e') ∨ (s.p = mid e' ∧ s.q = zOf b₁)) ∧
            (mid e' = zOf b₂ ∨ ∃ s ∈ L_S,
              (s.p = mid e' ∧ s.q = zOf b₂) ∨ (s.p = zOf b₂ ∧ s.q = mid e')) := by
          intro e' hsub_ps
          constructor
          · by_cases h1 : zOf b₁ = mid e'
            · exact Or.inl h1
            · refine Or.inr ⟨⟨zOf b₁, mid e', h1⟩,
                Finset.mem_biUnion.mpr ⟨(b₁, b₂), hbp_in, hsub_ps ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
              refine Finset.mem_union_left _ ?_; simp [h1]
          · by_cases h2 : mid e' = zOf b₂
            · exact Or.inl h2
            · refine Or.inr ⟨⟨mid e', zOf b₂, h2⟩,
                Finset.mem_biUnion.mpr ⟨(b₁, b₂), hbp_in, hsub_ps ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
              refine Finset.mem_union_right _ ?_; simp [h2]
        have hps_unfold : pairSegs (b₁, b₂) = segOfPair b₁ b₂ eMin ∪ segOfPair b₁ b₂ eMax := by
          dsimp only [pairSegs, eMin, eMax]; simp [hne_b, hps_ne]
        rcases hspec with h0 | h0
        · exact ⟨mid eMin, hquad_eq eMin h0,
            hseg_in_LS eMin (hps_unfold ▸ Finset.subset_union_left)⟩
        · exact ⟨mid eMax, hquad_eq eMax h0,
            hseg_in_LS eMax (hps_unfold ▸ Finset.subset_union_right)⟩
      -- Now split by lexicographic comparison of `bu` and `bv`.
      rcases lexCellLt_trichotomy bu bv with hlt | heq_b | hgt
      · obtain ⟨m', hw', h1', h2'⟩ := hrep_ord bu bv iu iv hiu hiv rfl rfl hlt ⟨m, hm_u, hm_v⟩
        refine ⟨m', ?_, h1', h2'⟩
        rw [hbase_eq, hswap_m (mid (iu, iv)) (hmid_spec (iu, iv) ⟨m, hm_u, hm_v⟩), hw']
      · refine ⟨zOf bu, ?_, Or.inl rfl, Or.inl (congrArg zOf heq_b)⟩
        rw [hbase_eq, heq_b, signedRayCross_reverse (zOf bv) m x, signedRayCross_self]
        omega
      · obtain ⟨m', hw', h1', h2'⟩ := hrep_ord bv bu iv iu hiv hiu rfl rfl hgt ⟨m, hm_v, hm_u⟩
        have hmid_vu := hmid_spec (iv, iu) ⟨m, hm_v, hm_u⟩
        refine ⟨m', ?_, ?_, ?_⟩
        · have h1 := hswap_m (mid (iv, iu)) ⟨hmid_vu.2, hmid_vu.1⟩
          rw [signedRayCross_reverse (zOf bu) (mid (iv, iu)) x,
            signedRayCross_reverse (mid (iv, iu)) (zOf bv) x,
            signedRayCross_reverse (zOf bu) m' x, signedRayCross_reverse m' (zOf bv) x] at hw'
          omega
        · rcases h2' with h | ⟨s, hs, h⟩
          · exact Or.inl h.symm
          · exact Or.inr ⟨s, hs, h.symm⟩
        · rcases h1' with h | ⟨s, hs, h⟩
          · exact Or.inl h.symm
          · exact Or.inr ⟨s, hs, h.symm⟩
    -- Assemble the balanced 2-step circulation on `I = E_bd.attach ×ˢ {false, true}`!
    let repMid : {e // e ∈ E_bd} → ℂ := fun e ↦ (hstep_rep e.1 e.2).choose
    let I : Finset ({e // e ∈ E_bd} × Bool) := E_bd.attach ×ˢ ({false, true} : Finset Bool)
    let srcF : {e // e ∈ E_bd} × Bool → ℂ := fun p ↦
      if p.2 then repMid p.1 else zOf (cellOf (obsOf p.1.1.1 (hmem_fst p.1.2)))
    let dstF : {e // e ∈ E_bd} × Bool → ℂ := fun p ↦
      if p.2 then zOf (cellOf (obsOf p.1.1.2 (hmem_snd p.1.2))) else repMid p.1
    -- Vertex balance of `(I, srcF, dstF)`.
    have hI_bal : ∀ w : ℂ, (I.filter fun p ↦ srcF p = w).card =
        (I.filter fun p ↦ dstF p = w).card := by
      intro w
      have hsplit : ∀ f : {e // e ∈ E_bd} × Bool → ℂ,
          (I.filter fun p ↦ f p = w).card =
          (E_bd.attach.filter fun e ↦ f (e, false) = w).card +
          (E_bd.attach.filter fun e ↦ f (e, true) = w).card := by
        intro f
        have hdisj : Disjoint
            ((E_bd.attach.filter fun e ↦ f (e, false) = w).image fun e ↦ (e, false))
            ((E_bd.attach.filter fun e ↦ f (e, true) = w).image fun e ↦ (e, true)) :=
          Finset.disjoint_left.mpr fun p h1 h2 ↦ by
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
            simp at h
        have heq : I.filter (fun p ↦ f p = w) =
            ((E_bd.attach.filter fun e ↦ f (e, false) = w).image fun e ↦ (e, false)) ∪
            ((E_bd.attach.filter fun e ↦ f (e, true) = w).image fun e ↦ (e, true)) := by
          ext ⟨e, b⟩
          cases b <;> simp [I]
        rw [heq, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
          Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
      rw [hsplit srcF, hsplit dstF]
      -- The `repMid` counts cancel identically; it suffices to equate the cell-center counts!
      suffices hcell_bal :
          (E_bd.attach.filter fun e ↦ zOf (cellOf (obsOf e.1.1 (hmem_fst e.2))) = w).card =
          (E_bd.attach.filter fun e ↦ zOf (cellOf (obsOf e.1.2 (hmem_snd e.2))) = w).card by
        simp only [srcF, dstF, Bool.false_eq_true, ↓reduceIte]
        omega
      -- Group by grid vertex `u ∈ V_bd` with `zOf (cellOf (obsOf u _)) = w`.
      let U_w : Finset (ℤ × ℤ) := V_bd.attach.filter
        (fun u ↦ zOf (cellOf (obsOf u.1 u.2)) = w) |>.image Subtype.val
      have hcnt_proj : ∀ (proj : (ℤ × ℤ) × (ℤ × ℤ) → ℤ × ℤ)
          (hmem_p : ∀ {e}, e ∈ E_bd → proj e ∈ V_bd),
          (E_bd.attach.filter fun e ↦ zOf (cellOf (obsOf (proj e.1) (hmem_p e.2))) = w).card =
          ∑ u ∈ U_w, (E_bd.filter fun e ↦ proj e = u).card := by
        intro proj hmem_p
        rw [← Finset.card_biUnion]
        · refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
          · intro e he
            have hw := (Finset.mem_filter.mp he).2
            refine Finset.mem_biUnion.mpr ⟨proj e.1, Finset.mem_image.mpr
              ⟨⟨proj e.1, hmem_p e.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hw⟩, rfl⟩,
              Finset.mem_filter.mpr ⟨e.2, rfl⟩⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro e he
            obtain ⟨u, hu, heu⟩ := Finset.mem_biUnion.mp he
            obtain ⟨he_bd, hpu⟩ := Finset.mem_filter.mp heu
            obtain ⟨⟨u', hu'⟩, huf, rfl⟩ := Finset.mem_image.mp hu
            have hw' := (Finset.mem_filter.mp huf).2
            exact ⟨⟨e, he_bd⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
              by simpa [hpu] using hw'⟩, rfl⟩
        · intro u₁ _ u₂ _ hne
          exact Finset.disjoint_left.mpr fun e h1 h2 ↦
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hcnt_proj Prod.fst hmem_fst, hcnt_proj Prod.snd hmem_snd]
      exact Finset.sum_congr rfl fun u _ ↦ hE_bal u
    -- Every edge of `(I, srcF, dstF)` is either a loop or in `L_S`.
    have hI_edge : ∀ p ∈ I, srcF p = dstF p ∨
        ∃ s ∈ L_S, (s.p = srcF p ∧ s.q = dstF p) ∨ (s.p = dstF p ∧ s.q = srcF p) := by
      rintro ⟨e, b⟩ _
      have hsp := (hstep_rep e.1 e.2).choose_spec
      cases b
      · simpa [srcF, dstF, repMid] using hsp.2.1
      · simpa [srcF, dstF, repMid] using hsp.2.2
    -- Total signed winding of `(I, srcF, dstF)` around `x` equals `1 ≠ 0`!
    have hI_wind : ∑ p ∈ I, signedRayCross (srcF p) (dstF p) x = 1 := by
      have hsum_I : ∑ p ∈ I, signedRayCross (srcF p) (dstF p) x =
          ∑ e ∈ E_bd.attach,
            (signedRayCross (zOf (cellOf (obsOf e.1.1 (hmem_fst e.2)))) (repMid e) x +
             signedRayCross (repMid e) (zOf (cellOf (obsOf e.1.2 (hmem_snd e.2)))) x) := by
        simp only [I, Finset.sum_product]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp [srcF, dstF]
      rw [hsum_I]
      have hφ_cancel :
          ∑ e ∈ E_bd.attach, (φ e.1.1 (hmem_fst e.2) - φ e.1.2 (hmem_snd e.2)) = 0 := by
        rw [Finset.sum_sub_distrib]
        have hsum_proj : ∀ (proj : (ℤ × ℤ) × (ℤ × ℤ) → ℤ × ℤ)
            (hmem_p : ∀ {e}, e ∈ E_bd → proj e ∈ V_bd),
            ∑ e ∈ E_bd.attach, φ (proj e.1) (hmem_p e.2) =
            ∑ u ∈ V_bd.attach, ((E_bd.filter fun e ↦ proj e = u.1).card : ℤ) * φ u.1 u.2 := by
          intro proj hmem_p
          have hfiber : ∑ e ∈ E_bd.attach, φ (proj e.1) (hmem_p e.2) =
              ∑ u ∈ V_bd.attach, ∑ e ∈ E_bd.attach with proj e.1 = u.1,
                φ (proj e.1) (hmem_p e.2) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : {e // e ∈ E_bd} ↦
              (⟨proj e.1, hmem_p e.2⟩ : {u // u ∈ V_bd})) (fun _ _ ↦ Finset.mem_attach _ _)]
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext e; simp [Subtype.ext_iff]
          rw [hfiber]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hcongr : ∑ e ∈ E_bd.attach with proj e.1 = u.1, φ (proj e.1) (hmem_p e.2) =
              ∑ _e ∈ E_bd.attach with proj _e.1 = u.1, φ u.1 u.2 :=
            Finset.sum_congr rfl fun e he ↦
              (by rintro a _ ha hb rfl; rfl : ∀ {a b} (ha : a ∈ V_bd) (hb : b ∈ V_bd),
                a = b → φ a ha = φ b hb) (hmem_p e.2) u.2 (Finset.mem_filter.mp he).2
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]; congr 2
          exact Finset.card_bij (fun e _ ↦ e.1)
            (fun e he ↦ Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun e he ↦ by
              obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
              exact ⟨⟨e, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h2⟩, rfl⟩)
        rw [hsum_proj Prod.fst hmem_fst, hsum_proj Prod.snd hmem_snd, sub_eq_zero]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [hE_bal u.1]
      have hsum_eq : ∑ e ∈ E_bd.attach, signedRayCross (gridPt x h e.1.1) (gridPt x h e.1.2) x =
          (∑ e ∈ E_bd.attach,
            (signedRayCross (zOf (cellOf (obsOf e.1.1 (hmem_fst e.2)))) (repMid e) x +
             signedRayCross (repMid e) (zOf (cellOf (obsOf e.1.2 (hmem_snd e.2)))) x)) +
          ∑ e ∈ E_bd.attach, (φ e.1.1 (hmem_fst e.2) - φ e.1.2 (hmem_snd e.2)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ (hstep_rep e.1 e.2).choose_spec.1
      have hbd_att : ∑ e ∈ E_bd.attach, signedRayCross (gridPt x h e.1.1) (gridPt x h e.1.2) x =
          1 := by
        rw [← hE_wind]
        exact Finset.sum_attach E_bd (fun e ↦ signedRayCross (gridPt x h e.1) (gridPt x h e.2) x)
      linarith
    exact isEnclosed_of_segment_circulation hx_not_LS hI_bal hI_edge (by rw [hI_wind]; decide)

end SparseReduction

end Papers.arxiv_2402_17322
