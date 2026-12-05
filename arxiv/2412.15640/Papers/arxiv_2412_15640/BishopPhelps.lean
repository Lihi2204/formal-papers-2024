module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail Hamamdjiev, Milen Ivanov, Nadia
   Zlateva, "A primal approach to the Clarke-Ledyaev inequality", arXiv:2412.15640,
   https://arxiv.org/abs/2412.15640. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15640.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Primal Proof of the Bishop–Phelps Lemma

This module formalizes the primal proof of the Bishop–Phelps Lemma (`lem:bp`, `lem:app`, and
`prop:app`) from Section 2 (`sec:primal`) and the Appendix (`sec:appendix`) of Hamamdjiev,
Ivanov, and Zlateva (`arXiv:2412.15640`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_15640.cone_sum_norm_ge`: quantitative non-cancellation bound for finite
  sums of vectors in `C(0; A)` when `A` is closed, bounded, convex, and `0 ∉ A` (`lem:app`).
* `Papers.arxiv_2412_15640.exists_maximal_in_cone`: existence of a cone-maximal element in a
  closed subset `V ⊆ [0, B]` disjoint from `B` (`prop:app`).
* `Papers.arxiv_2412_15640.bishop_phelps_lemma`: primal Bishop–Phelps Lemma (`lem:bp`).

## Source correspondence

* Lemma `lem:bp` (equation `eq:bp-concl`) in Section 2 (`sec:primal`), and Lemma `lem:app`
  (equation `eq:estimate`), Lemma `prop:app`, and the proof of Lemma `lem:bp` in the Appendix
  (`sec:appendix`) of `main.tex` (`arXiv:2412.15640`).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_15640

open Set Filter Topology

/-! ### Quantitative non-cancellation in cones (`lem:app`) -/

section ConeEstimate

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
/-- If `A` is closed and `0 ∉ A`, there exists `δ > 0` such that `δ ≤ ‖a‖` for all `a ∈ A`. -/
private lemma exists_pos_le_norm_of_isClosed {A : Set X}
    (hA_cl : IsClosed A) (h0A : (0 : X) ∉ A) :
    ∃ δ > (0 : ℝ), ∀ a ∈ A, δ ≤ ‖a‖ := by
  rcases Metric.isOpen_iff.mp hA_cl.isOpen_compl (0 : X) h0A with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun a ha ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have ha_ball : a ∈ Metric.ball (0 : X) δ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hlt
  exact hball ha_ball ha

/-- Quantitative non-cancellation estimate for finite sums of elements in `C(0; A)`
(`lem:app`, equation `eq:estimate`). -/
theorem cone_sum_norm_ge {A : Set X}
    (hA_ne : A.Nonempty) (hA_cl : IsClosed A) (hA_bdd : Bornology.IsBounded A)
    (hA_conv : Convex ℝ A) (h0A : (0 : X) ∉ A) :
    ∃ c > (0 : ℝ), ∀ (n : ℕ) (x : ℕ → X),
      (∀ k < n, x k ∈ apexCone 0 A) →
      c * ∑ k ∈ Finset.range n, ‖x k‖ ≤ ‖∑ k ∈ Finset.range n, x k‖ := by
  rcases exists_pos_le_norm_of_isClosed hA_cl h0A with ⟨δ, hδ, hδ_le⟩
  rcases isBounded_iff_forall_norm_le.mp hA_bdd with ⟨R, hR⟩
  rcases hA_ne with ⟨a0, ha0⟩
  set L : ℝ := max R δ
  have hL_pos : 0 < L := lt_of_lt_of_le hδ (le_max_right R δ)
  have hL_ge : ∀ a ∈ A, ‖a‖ ≤ L := fun a ha ↦ (hR a ha).trans (le_max_left R δ)
  refine ⟨δ / L, div_pos hδ hL_pos, fun n x hx ↦ ?_⟩
  have hx' : ∀ k, ∃ t : ℝ, 0 ≤ t ∧ ∃ a ∈ A, (k < n → x k = t • a) := by
    intro k
    by_cases hk : k < n
    · rcases mem_apexCone_zero_iff.mp (hx k hk) with ⟨t, ht, a, ha, hxeq⟩
      exact ⟨t, ht, a, ha, fun _ ↦ hxeq⟩
    · exact ⟨0, le_rfl, a0, ha0, fun h ↦ absurd h hk⟩
  choose t ht a ha hx_eq using hx'
  set T : ℝ := ∑ k ∈ Finset.range n, t k
  have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun k _ ↦ ht k
  let abar : X := if hT : T = 0 then a0 else ∑ k ∈ Finset.range n, (t k / T) • a k
  have habar_mem : abar ∈ A := by
    dsimp only [abar]
    split_ifs with hT
    · exact ha0
    · refine hA_conv.sum_mem (fun k _ ↦ div_nonneg (ht k) hT_nonneg) ?_ (fun k _ ↦ ha k)
      rw [← Finset.sum_div, div_self hT]
  have hsum_eq : ∑ k ∈ Finset.range n, x k = T • abar := by
    dsimp only [abar]
    split_ifs with hT
    · have htk_zero : ∀ k ∈ Finset.range n, t k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ ht k).mp hT
      have hxk_zero : ∀ k ∈ Finset.range n, x k = 0 := by
        intro k hk
        rw [hx_eq k (Finset.mem_range.mp hk), htk_zero k hk, zero_smul]
      rw [Finset.sum_eq_zero hxk_zero, hT, zero_smul]
    · have hsum_xk : ∑ k ∈ Finset.range n, x k = ∑ k ∈ Finset.range n, t k • a k :=
        Finset.sum_congr rfl fun k hk ↦ hx_eq k (Finset.mem_range.mp hk)
      rw [hsum_xk, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ hT]
  have hsum_norm : ∑ k ∈ Finset.range n, ‖x k‖ ≤ T * L := by
    calc
      ∑ k ∈ Finset.range n, ‖x k‖
          = ∑ k ∈ Finset.range n, t k * ‖a k‖ := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [hx_eq k (Finset.mem_range.mp hk), norm_smul, Real.norm_of_nonneg (ht k)]
      _ ≤ ∑ k ∈ Finset.range n, t k * L :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hL_ge (a k) (ha k)) (ht k)
      _ = T * L := (Finset.sum_mul _ _ _).symm
  calc
    (δ / L) * ∑ k ∈ Finset.range n, ‖x k‖
        ≤ (δ / L) * (T * L) := mul_le_mul_of_nonneg_left hsum_norm (div_nonneg hδ.le hL_pos.le)
    _ = T * δ := by
          field_simp [hL_pos.ne']
    _ ≤ T * ‖abar‖ := mul_le_mul_of_nonneg_left (hδ_le abar habar_mem) hT_nonneg
    _ = ‖T • abar‖ := by rw [norm_smul, Real.norm_of_nonneg hT_nonneg]
    _ = ‖∑ k ∈ Finset.range n, x k‖ := by rw [hsum_eq]

end ConeEstimate

/-! ### Maximal elements in cones (`prop:app`) -/

section MaximalInCone

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- If `0 ∉ B` and `B` is closed, then `0 ∉ closure (enlargement B ε)` for sufficiently small
`ε > 0`. -/
private lemma zero_not_mem_closure_enlargement {B : Set X}
    (hB_cl : IsClosed B) (h0B : (0 : X) ∉ B) :
    ∃ ε > (0 : ℝ), (0 : X) ∉ closure (enlargement B ε) := by
  rcases Metric.isOpen_iff.mp hB_cl.isOpen_compl (0 : X) h0B with ⟨r, hr, hball⟩
  refine ⟨r / 3, by positivity, fun h0_cl ↦ ?_⟩
  have h0_enl : (0 : X) ∈ enlargement B (2 * (r / 3)) :=
    closure_enlargement_subset_enlargement (by positivity) (by linarith) h0_cl
  rcases mem_enlargement_iff.mp h0_enl with ⟨b, hb, u, hu, hb_eq⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  have hb_norm : ‖b‖ < r := by
    have hb_neg : b = -((2 * (r / 3)) • u) := eq_neg_of_add_eq_zero_left hb_eq.symm
    rw [hb_neg, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      2 * (r / 3) * ‖u‖ ≤ 2 * (r / 3) * 1 :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ < r := by linarith
  have hb_ball : b ∈ Metric.ball (0 : X) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hb_norm
  exact hball hb_ball hb

/-- Existence of a cone-maximal point in a closed subset of `[0, B]` disjoint from `B`
(`prop:app`). -/
theorem exists_maximal_in_cone {B V : Set X}
    (hB_ne : B.Nonempty) (hB_cl : IsClosed B) (hB_bdd : Bornology.IsBounded B)
    (hB_conv : Convex ℝ B)
    (hV_cl : IsClosed V) (hV_sub : V ⊆ multidirInterval 0 B) (h0V : (0 : X) ∈ V)
    (hVB : Disjoint V B) :
    ∃ x0 ∈ V, ∀ y ∈ (x0 + ·) '' apexCone 0 B, y ≠ x0 → y ∉ V := by
  by_contra hcontra
  push Not at hcontra
  have h0B : (0 : X) ∉ B := Set.disjoint_left.mp hVB h0V
  rcases zero_not_mem_closure_enlargement hB_cl h0B with ⟨ε, hε, h0_cl⟩
  set B_eps : Set X := enlargement B ε
  set K : Set X := closure B_eps
  have hK_ne : K.Nonempty := hB_ne.mono ((subset_enlargement B ε).trans subset_closure)
  have hK_cl : IsClosed K := isClosed_closure
  have hK_bdd : Bornology.IsBounded K := (isBounded_enlargement hB_bdd ε).closure
  have hK_conv : Convex ℝ K := (convex_enlargement hB_conv ε).closure
  rcases cone_sum_norm_ge hK_ne hK_cl hK_bdd hK_conv h0_cl with ⟨c, hc_pos, hc_est⟩
  have hV_bdd : Bornology.IsBounded V := (isBounded_multidirInterval 0 hB_bdd).subset hV_sub
  rcases isBounded_iff_forall_norm_le.mp hV_bdd with ⟨MV, hMV⟩
  let S : X → Set ℝ := fun z ↦ (fun y ↦ ‖y - z‖) '' (V ∩ ((z + ·) '' apexCone 0 B_eps))
  let nu : X → ℝ := fun z ↦ sSup (S z)
  have hS_bdd : ∀ z : X, BddAbove (S z) := by
    intro z
    refine ⟨MV + ‖z‖, ?_⟩
    rintro _ ⟨y, ⟨hyV, _⟩, rfl⟩
    calc
      ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
      _ ≤ MV + ‖z‖ := by linarith [hMV y hyV]
  have h_step_ex : ∀ z ∈ V, ∃ y ∈ V ∩ ((z + ·) '' apexCone 0 B_eps), nu z / 2 < ‖y - z‖ := by
    intro z hzV
    rcases hcontra z hzV with ⟨y0, hy0_coneB, hy0_ne, hy0_V⟩
    have hy0_cone_eps : y0 ∈ (z + ·) '' apexCone 0 B_eps := by
      rcases hy0_coneB with ⟨u, hu, rfl⟩
      exact ⟨u, apexCone_mono 0 (subset_enlargement B ε) hu, rfl⟩
    have hy0_mem : ‖y0 - z‖ ∈ S z := ⟨y0, ⟨hy0_V, hy0_cone_eps⟩, rfl⟩
    have hnu_pos : 0 < nu z :=
      lt_of_lt_of_le (norm_sub_pos_iff.mpr hy0_ne) (le_csSup (hS_bdd z) hy0_mem)
    rcases exists_lt_of_lt_csSup ⟨‖y0 - z‖, hy0_mem⟩ (half_lt_self hnu_pos) with
      ⟨r', ⟨y, hy_mem, rfl⟩, hr'⟩
    exact ⟨y, hy_mem, hr'⟩
  let step : {z : X // z ∈ V} → {z : X // z ∈ V} := fun z ↦
    ⟨Classical.choose (h_step_ex z.1 z.2), (Classical.choose_spec (h_step_ex z.1 z.2)).1.1⟩
  let xSub : ℕ → {z : X // z ∈ V} := Nat.rec ⟨0, h0V⟩ (fun _ prev ↦ step prev)
  let x : ℕ → X := fun n ↦ (xSub n).1
  have hxV : ∀ n : ℕ, x n ∈ V := fun n ↦ (xSub n).2
  have hx_step : ∀ n : ℕ,
      x (n + 1) ∈ (x n + ·) '' apexCone 0 B_eps ∧
        nu (x n) / 2 < ‖x (n + 1) - x n‖ := by
    intro n
    have hspec := Classical.choose_spec (h_step_ex (xSub n).1 (xSub n).2)
    exact ⟨hspec.1.2, hspec.2⟩
  have hx_diff_K : ∀ k : ℕ, x (k + 1) - x k ∈ apexCone 0 K := by
    intro k
    rcases (hx_step k).1 with ⟨u, hu, hu_eq⟩
    have hdiff : x (k + 1) - x k = u := by
      rw [← hu_eq, add_sub_cancel_left]
    rw [hdiff]
    exact apexCone_mono 0 subset_closure hu
  have hsum_bound : ∀ n : ℕ, ∑ k ∈ Finset.range n, ‖x (k + 1) - x k‖ ≤ MV / c := by
    intro n
    have h1 := hc_est n (fun k ↦ x (k + 1) - x k) (fun k _ ↦ hx_diff_K k)
    have htel : ∑ k ∈ Finset.range n, (x (k + 1) - x k) = x n := by
      rw [Finset.sum_range_sub x n]
      simp [x, xSub]
    rw [htel] at h1
    rw [le_div_iff₀' hc_pos]
    exact h1.trans (hMV (x n) (hxV n))
  have h_summable : Summable (fun k ↦ ‖x (k + 1) - x k‖) :=
    summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hsum_bound
  have h_cauchy : CauchySeq x := by
    refine cauchySeq_of_summable_dist ?_
    simpa only [dist_eq_norm_sub'] using h_summable
  rcases cauchySeq_tendsto_of_complete h_cauchy with ⟨xBar, hx_lim⟩
  have hxBar_V : xBar ∈ V := hV_cl.mem_of_tendsto hx_lim (Eventually.of_forall hxV)
  have hnu_lim : Tendsto (fun k ↦ nu (x k)) atTop (𝓝 0) := by
    have hstep_lim : Tendsto (fun k ↦ 2 * ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul h_summable.tendsto_atTop_zero)
    refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) hstep_lim
    · exact Real.sSup_nonneg (by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _)
    · linarith [(hx_step k).2]
  rcases hcontra xBar hxBar_V with ⟨yBar, hyBar_coneB, hyBar_ne, hyBar_V⟩
  rcases hyBar_coneB with ⟨uBar, huBar_cone, hyBar_eq⟩
  dsimp only at hyBar_eq
  rcases mem_apexCone_zero_iff.mp huBar_cone with ⟨tBar, htBar_nonneg, bBar, hbBar, rfl⟩
  have htBar_pos : 0 < tBar := by
    refine lt_of_le_of_ne htBar_nonneg (fun ht0 ↦ hyBar_ne ?_)
    rw [← hyBar_eq, ← ht0, zero_smul, add_zero]
  have hyx_pos : 0 < ‖yBar - xBar‖ := norm_sub_pos_iff.mpr hyBar_ne
  set delta : ℝ := min (ε * tBar) (‖yBar - xBar‖ / 2)
  have hdelta_pos : 0 < delta := lt_min (mul_pos hε htBar_pos) (half_pos hyx_pos)
  rcases Metric.tendsto_atTop.mp hx_lim delta hdelta_pos with ⟨N, hN⟩
  have h_lower : ∀ n ≥ N, ‖yBar - xBar‖ / 2 ≤ nu (x n) := by
    intro n hn
    have hxn_dist : ‖x n - xBar‖ < delta := by
      simpa only [dist_eq_norm] using hN n hn
    have hxn_eps : ‖x n - xBar‖ < ε * tBar := lt_of_lt_of_le hxn_dist (min_le_left _ _)
    have hxn_half : ‖x n - xBar‖ < ‖yBar - xBar‖ / 2 :=
      lt_of_lt_of_le hxn_dist (min_le_right _ _)
    let b_n : X := bBar + tBar⁻¹ • (xBar - x n)
    have hb_n_mem : b_n ∈ B_eps := by
      rw [mem_enlargement_iff]
      refine ⟨bBar, hbBar, (ε * tBar)⁻¹ • (xBar - x n), ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos hε htBar_pos).le)]
        calc
          (ε * tBar)⁻¹ * ‖xBar - x n‖ = (ε * tBar)⁻¹ * ‖x n - xBar‖ := by rw [norm_sub_rev]
          _ ≤ (ε * tBar)⁻¹ * (ε * tBar) :=
            mul_le_mul_of_nonneg_left hxn_eps.le (inv_nonneg.mpr (mul_pos hε htBar_pos).le)
          _ = 1 := inv_mul_cancel₀ (mul_pos hε htBar_pos).ne'
      · simp only [b_n, smul_smul]
        congr 1
        field_simp [hε.ne', htBar_pos.ne']
    have hyBar_cone_n : yBar ∈ (x n + ·) '' apexCone 0 B_eps := by
      refine ⟨tBar • b_n, mem_apexCone_zero_iff.mpr ⟨tBar, htBar_pos.le, b_n, hb_n_mem, rfl⟩, ?_⟩
      simp only [b_n, smul_add, smul_smul, mul_inv_cancel₀ htBar_pos.ne', one_smul]
      rw [← hyBar_eq]
      abel_nf
    have hyBar_in_S : ‖yBar - x n‖ ∈ S (x n) := ⟨yBar, ⟨hyBar_V, hyBar_cone_n⟩, rfl⟩
    have hnu_ge : ‖yBar - x n‖ ≤ nu (x n) := le_csSup (hS_bdd (x n)) hyBar_in_S
    have htri : ‖yBar - xBar‖ ≤ ‖yBar - x n‖ + ‖x n - xBar‖ := by
      have h_id : yBar - xBar = (yBar - x n) + (x n - xBar) := by abel
      rw [h_id]
      exact norm_add_le _ _
    linarith
  have hle_zero : ‖yBar - xBar‖ / 2 ≤ 0 :=
    ge_of_tendsto hnu_lim (Filter.eventually_atTop.mpr ⟨N, h_lower⟩)
  linarith

end MaximalInCone

/-! ### Primal Bishop–Phelps Lemma (`lem:bp`) -/

section BishopPhelps

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Translating a convex set by `-a` preserves convexity. -/
private lemma convex_sub_right {S : Set X} (hS : Convex ℝ S) (a : X) :
    Convex ℝ ((· - a) '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ α β hα hβ hαβ
  refine ⟨α • x + β • y, hS hx hy hα hβ hαβ, ?_⟩
  have h1 : (α + β) • a = a := by rw [hαβ, one_smul]
  calc
    (α • x + β • y) - a = (α • x + β • y) - (α + β) • a := by rw [h1]
    _ = α • (x - a) + β • (y - a) := by
          simp only [add_smul, smul_sub]
          abel

omit [NormedSpace ℝ X] in
/-- Translating a set by `-a` preserves closedness. -/
private lemma isClosed_sub_right {S : Set X} (hS : IsClosed S) (a : X) :
    IsClosed ((· - a) '' S) := by
  have h_eq : (· - a) '' S = (· + (-a)) '' S := by
    ext z
    simp [sub_eq_add_neg]
  rw [h_eq]
  exact (Homeomorph.addRight (-a)).isClosed_image.mpr hS

/-- Primal proof of the Bishop–Phelps Lemma (`lem:bp`, equation `eq:bp-concl`). -/
theorem bishop_phelps_lemma [CompleteSpace X] {A M : Set X} {a : X}
    (hA_ne : A.Nonempty) (hA_cl : IsClosed A) (hA_conv : Convex ℝ A)
    (hA_bdd : Bornology.IsBounded A) (haA : a ∉ A)
    (hM_cl : IsClosed M) (haM : a ∈ M) (h_bdd : Bornology.IsBounded (apexCone a A ∩ M)) :
    ∃ xBar ∈ M ∩ apexCone a A, M ∩ ((xBar + ·) '' apexCone 0 ((· - a) '' A)) = {xBar} := by
  set M' : Set X := (· - a) '' M
  set B' : Set X := (· - a) '' A
  set V : Set X := M' ∩ apexCone 0 B'
  have hM'_cl : IsClosed M' := isClosed_sub_right hM_cl a
  have hB'_ne : B'.Nonempty := hA_ne.image _
  have hB'_cl : IsClosed B' := isClosed_sub_right hA_cl a
  have hB'_conv : Convex ℝ B' := convex_sub_right hA_conv a
  have h0B' : (0 : X) ∉ B' := by
    rintro ⟨x, hx, hxa⟩
    exact haA (sub_eq_zero.mp hxa ▸ hx)
  have h0M' : (0 : X) ∈ M' := ⟨a, haM, sub_self a⟩
  have h0_cone : (0 : X) ∈ apexCone 0 B' := by
    rcases hB'_ne with ⟨b0, hb0⟩
    exact mem_apexCone_zero_iff.mpr ⟨0, le_rfl, b0, hb0, (zero_smul ℝ b0).symm⟩
  have h0V : (0 : X) ∈ V := ⟨h0M', h0_cone⟩
  have hV_bdd : Bornology.IsBounded V := by
    have hV_shift : (· + a) '' V ⊆ apexCone a A ∩ M := by
      rintro _ ⟨v, ⟨⟨m, hm, rfl⟩, hv_cone⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [apexCone_eq_add_image]
        exact ⟨m - a, hv_cone, rfl⟩
      · simpa only [sub_add_cancel] using hm
    rcases isBounded_iff_forall_norm_le.mp (h_bdd.subset hV_shift) with ⟨R0, hR0⟩
    refine isBounded_iff_forall_norm_le.mpr ⟨R0 + ‖a‖, fun v hv ↦ ?_⟩
    have h1 : ‖v + a‖ ≤ R0 := hR0 (v + a) ⟨v, hv, rfl⟩
    calc
      ‖v‖ = ‖(v + a) - a‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖v + a‖ + ‖a‖ := norm_sub_le (v + a) a
      _ ≤ R0 + ‖a‖ := by linarith
  rcases exists_pos_le_norm_of_isClosed hB'_cl h0B' with ⟨δ, hδ, hδ_le⟩
  rcases isBounded_iff_forall_norm_le.mp hV_bdd with ⟨RV0, hRV0⟩
  set R : ℝ := max RV0 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right RV0 1)
  have hR_le : ∀ v ∈ V, ‖v‖ ≤ R := fun v hv ↦ (hRV0 v hv).trans (le_max_left RV0 1)
  set t : ℝ := (R + 1) / δ
  have ht_pos : 0 < t := by positivity
  set B : Set X := (t • ·) '' B'
  have hB_ne : B.Nonempty := hB'_ne.image _
  have hB_cl : IsClosed B := (Homeomorph.smulOfNeZero t ht_pos.ne').isClosed_image.mpr hB'_cl
  have hB_conv : Convex ℝ B := hB'_conv.smul t
  have hB_bdd : Bornology.IsBounded B := by
    rcases isBounded_iff_forall_norm_le.mp hA_bdd with ⟨RA, hRA⟩
    refine isBounded_iff_forall_norm_le.mpr ⟨t * (RA + ‖a‖), ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
    have hxa : ‖x‖ ≤ RA := hRA x hx
    calc
      ‖x - a‖ ≤ ‖x‖ + ‖a‖ := norm_sub_le x a
      _ ≤ RA + ‖a‖ := by linarith
  have hVB : Disjoint V B := by
    rw [Set.disjoint_left]
    rintro v hvV ⟨b', hb', rfl⟩
    have hv_norm : ‖t • b'‖ ≤ R := hR_le (t • b') hvV
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at hv_norm
    have hlb : R + 1 ≤ t * ‖b'‖ := by
      calc
        R + 1 = t * δ := by
          dsimp only [t]
          field_simp [hδ.ne']
        _ ≤ t * ‖b'‖ := mul_le_mul_of_nonneg_left (hδ_le b' hb') ht_pos.le
    linarith
  have hV_sub : V ⊆ multidirInterval 0 B := by
    rintro v hvV
    rcases mem_apexCone_zero_iff.mp hvV.2 with ⟨s, hs, b', hb', rfl⟩
    have hs_norm : s * δ ≤ R := by
      calc
        s * δ ≤ s * ‖b'‖ := mul_le_mul_of_nonneg_left (hδ_le b' hb') hs
        _ = ‖s • b'‖ := by rw [norm_smul, Real.norm_of_nonneg hs]
        _ ≤ R := hR_le (s • b') hvV
    have hs_le_t : s ≤ t := by
      have hst : s * δ ≤ t * δ := by
        calc
          s * δ ≤ R := hs_norm
          _ ≤ R + 1 := by linarith
          _ = t * δ := by
            dsimp only [t]
            field_simp [hδ.ne']
      exact le_of_mul_le_mul_right hst hδ
    rw [mem_multidirInterval_iff]
    refine ⟨s / t, ⟨div_nonneg hs ht_pos.le, (div_le_one ht_pos).mpr hs_le_t⟩,
      t • b', ⟨b', hb', rfl⟩, ?_⟩
    simp only [sub_zero, zero_add, smul_smul, div_mul_cancel₀ _ ht_pos.ne']
  have hV_eq : V = M' ∩ multidirInterval 0 B := by
    ext v
    constructor
    · intro hv
      exact ⟨hv.1, hV_sub hv⟩
    · rintro ⟨hvM', hvI⟩
      refine ⟨hvM', ?_⟩
      rw [← apexCone_zero_smul ht_pos B']
      exact multidirInterval_subset_apexCone 0 B hvI
  have hV_cl : IsClosed V := by
    rw [hV_eq]
    exact hM'_cl.inter (isClosed_multidirInterval 0 hB_ne hB_cl hB_bdd)
  rcases exists_maximal_in_cone hB_ne hB_cl hB_bdd hB_conv hV_cl hV_sub h0V hVB with
    ⟨x0, hx0V, hx0_max⟩
  refine ⟨x0 + a, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rcases hx0V.1 with ⟨m, hm, hxm⟩
      have hm_eq : x0 + a = m := by
        rw [← hxm, sub_add_cancel]
      rwa [hm_eq]
    · rw [apexCone_eq_add_image]
      exact ⟨x0, hx0V.2, rfl⟩
  · ext z
    simp only [mem_inter_iff, mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨hzM, u, hu_cone, rfl⟩
      have hu_coneB : u ∈ apexCone 0 B := by
        rwa [apexCone_zero_smul ht_pos B']
      have hzM' : x0 + u + a ∈ M := by
        have h_eq : x0 + u + a = x0 + a + u := by abel_nf
        rwa [h_eq]
      have hyV : x0 + u ∈ V := by
        refine ⟨⟨x0 + u + a, hzM', by abel_nf⟩, ?_⟩
        exact add_apexCone_zero_subset hB'_conv hx0V.2 ⟨u, hu_cone, rfl⟩
      have hy_eq : x0 + u = x0 := by
        by_contra hne
        exact hx0_max (x0 + u) ⟨u, hu_coneB, rfl⟩ hne hyV
      have hu0 : u = 0 := by simpa using hy_eq
      rw [hu0, add_zero]
    · rintro rfl
      refine ⟨?_, 0, h0_cone, add_zero _⟩
      rcases hx0V.1 with ⟨m, hm, hxm⟩
      have hm_eq : x0 + a = m := by
        rw [← hxm, sub_add_cancel]
      rwa [hm_eq]

end BishopPhelps

end Papers.arxiv_2412_15640
