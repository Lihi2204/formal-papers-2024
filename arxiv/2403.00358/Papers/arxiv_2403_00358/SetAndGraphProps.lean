module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00358.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Set Thickenings, Convex Hulls, Inball Condition, and Graph Paths

Set-theoretic, topological, and graph-theoretic results from Appendices B and C (plus condition
`\eqref{cond:inball}`) of Kuniyasu Misu, *"A game-theoretic approach to the asymptotic behavior
of solutions to an obstacle problem for the mean curvature flow equation"* (`arXiv:2403.00358`).

## Main declarations

* `exists_thickening_subset_of_isCompact_isOpen`: compact-in-open metric thickening inclusion
  `Metric.thickening δ K ⊆ A` (`lem:topolo`).
* `mem_convexHull_open_preconnected_fin2_iff`, `mem_convexHull_open_connected_fin2_iff`:
  segment characterization of the convex hull of an open connected planar set (`lem:convCara`).
* `isOpen_convexHull`: openness of the convex hull of an open Euclidean set (`prop:conv`).
* `SatisfiesInballCondition`, `strictConvex_closure_of_inball`, `convex_of_inball`,
  `interior_closure_eq_of_inball`, `combo_mem_of_mem_closure_of_inball`: uniform inball condition
  `\eqref{cond:inball}` and strict convexity of `closure OMinus` (`prop:0707`).
* `exists_walk_between_edges`, `exists_path_containing_edges`,
  `exists_subgraph_path_containing_edges`: walks, simple paths, and subgraphs containing two
  prescribed edges in a connected graph (`prop:graph`).

## Source correspondence

* `0_main.tex`:
  - Section 3 (`\eqref{cond:inball}`): `SatisfiesInballCondition`.
  - Appendix B:
    `exists_thickening_subset_of_isCompact_isOpen`, `mem_convexHull_open_connected_fin2_iff`,
    `isOpen_convexHull`, `strictConvex_closure_of_inball`.
  - Appendix C:
    `exists_walk_between_edges`, `exists_path_containing_edges`,
    `exists_subgraph_path_containing_edges`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Filter Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Appendix B: Set Thickenings, Convex Hulls, and the Inball Condition -/

/-- Any compact subset `K` of an open set `A` in a pseudo-metric space admits a positive radius `δ`
whose open `δ`-thickening `Metric.thickening δ K` is contained in `A` (`lem:topolo`). -/
theorem exists_thickening_subset_of_isCompact_isOpen {X : Type*} [PseudoMetricSpace X]
    {K A : Set X} (hK : IsCompact K) (hA : IsOpen A) (hKA : K ⊆ A) :
    ∃ δ > 0, Metric.thickening δ K ⊆ A :=
  hK.exists_thickening_subset_open hA hKA

private lemma eq_smul_of_inner_perp2_eq_zero {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (hperp : ⟪perp2 u, v⟫ = 0) : v = (⟪u, v⟫ / ‖u‖ ^ 2) • u := by
  have hnorm2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hdot : -u 1 * v 0 + u 0 * v 1 = 0 := by
    have h := hperp
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      perp2_apply_zero, perp2_apply_one] at h; linarith
  have hsq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two]; ring
  have hin : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    ring
  ext i; fin_cases i
  · change v 0 = (⟪u, v⟫ / ‖u‖ ^ 2) * u 0
    rw [hin]; field_simp [hnorm2]; rw [← hsq]; linear_combination -u 1 * hdot
  · change v 1 = (⟪u, v⟫ / ‖u‖ ^ 2) * u 1
    rw [hin]; field_simp [hnorm2]; rw [← hsq]; linear_combination u 0 * hdot

private lemma affineIndependent_fin3_coeff_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : Fin 3 → E} (hz : AffineIndependent ℝ z) {c : Fin 3 → ℝ}
    (hsum : c 0 + c 1 + c 2 = 0) (hlin : c 0 • z 0 + c 1 • z 1 + c 2 • z 2 = 0) :
    c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ z (0 : Fin 3)).mp hz
  have hc0 : c 0 = -(c 1 + c 2) := by linarith
  have hv : ∑ i : {j : Fin 3 // j ≠ 0}, c i.1 • (z i.1 -ᵥ z 0) = 0 := by
    have hpair : (Finset.univ : Finset {j : Fin 3 // j ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} :=
      Finset.ext fun ⟨j, hj⟩ ↦ by fin_cases j <;> simp at hj ⊢
    rw [hpair, Finset.sum_pair (by decide)]
    simp only [vsub_eq_sub, smul_sub]
    rw [← hlin, hc0]; module
  have hzero := (Fintype.linearIndependent_iff.mp hli) (fun i ↦ c i.1) hv
  have hc1 : c 1 = 0 := hzero ⟨1, by decide⟩
  have hc2 : c 2 = 0 := hzero ⟨2, by decide⟩
  exact ⟨by linarith, hc1, hc2⟩

private lemma sum_sub_eq_zero_of_fin3_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : Fin 3 → E} {w : Fin 3 → ℝ} {x : E} (hw : w 0 + w 1 + w 2 = 1)
    (hzx : w 0 • z 0 + w 1 • z 1 + w 2 • z 2 = x) :
    w 0 • (z 0 - x) + w 1 • (z 1 - x) + w 2 • (z 2 - x) = 0 := by
  calc w 0 • (z 0 - x) + w 1 • (z 1 - x) + w 2 • (z 2 - x)
      = (w 0 • z 0 + w 1 • z 1 + w 2 • z 2) - (w 0 + w 1 + w 2) • x := by module
    _ = 0 := by rw [hzx, hw, one_smul, sub_self]

private lemma fin3_zero_ne_of_pos_combo {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : Fin 3 → E} (hz : AffineIndependent ℝ z) {w : Fin 3 → ℝ} (hw1 : 0 < w 1)
    (hw_sum : w 0 + w 1 + w 2 = 1) {x : E} (hzx : w 0 • z 0 + w 1 • z 1 + w 2 • z 2 = x) :
    z 0 ≠ x := by
  rintro rfl
  have hcomb := sum_sub_eq_zero_of_fin3_eq hw_sum hzx
  rw [sub_self, smul_zero, zero_add] at hcomb
  have hcoeff := affineIndependent_fin3_coeff_zero hz (c := ![-(w 1 + w 2), w 1, w 2])
    (by simp) (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      calc -(w 1 + w 2) • z 0 + w 1 • z 1 + w 2 • z 2
          = w 1 • (z 1 - z 0) + w 2 • (z 2 - z 0) := by module
        _ = 0 := hcomb)
  linarith [show w 1 = 0 by simpa using hcoeff.2.1]

private lemma not_all_inner_perp2_zero_fin3 {z : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hz : AffineIndependent ℝ z) {x u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (h0 : ⟪perp2 u, z 0 - x⟫ = 0) (h1 : ⟪perp2 u, z 1 - x⟫ = 0)
    (h2 : ⟪perp2 u, z 2 - x⟫ = 0) : False := by
  let a : Fin 3 → ℝ := fun i ↦ ⟪u, z i - x⟫ / ‖u‖ ^ 2
  have e0 := eq_smul_of_inner_perp2_eq_zero hu h0
  have e1 := eq_smul_of_inner_perp2_eq_zero hu h1
  have e2 := eq_smul_of_inner_perp2_eq_zero hu h2
  let c : Fin 3 → ℝ := ![a 1 - a 2, a 2 - a 0, a 0 - a 1]
  have hc_sum : c 0 + c 1 + c 2 = 0 := by simp [c]
  have hc_lin : c 0 • z 0 + c 1 • z 1 + c 2 • z 2 = 0 := by
    have hc0 : c 0 * a 0 + c 1 * a 1 + c 2 * a 2 = 0 := by simp [c]; ring
    calc c 0 • z 0 + c 1 • z 1 + c 2 • z 2
        = c 0 • (z 0 - x) + c 1 • (z 1 - x) + c 2 • (z 2 - x) +
            (c 0 + c 1 + c 2) • x := by module
      _ = (c 0 * a 0 + c 1 * a 1 + c 2 * a 2) • u := by
          rw [hc_sum, zero_smul, add_zero, e0, e1, e2]; module
      _ = 0 := by rw [hc0, zero_smul]
  have ha12 : a 1 = a 2 := by
    have hcz := (affineIndependent_fin3_coeff_zero hz hc_sum hc_lin).1
    simp only [c, Matrix.cons_val_zero] at hcz; linarith
  exact (hz.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    (sub_left_inj.mp (by rw [e1, e2]; change a 1 • u = a 2 • u; rw [ha12]))

private lemma segment_mem_of_opposite_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x a b u : E} {ca cb : ℝ} (hca : ca < 0) (hcb : 0 < cb)
    (ha : a - x = ca • u) (hb : b - x = cb • u) : x ∈ segment ℝ a b := by
  have hden : 0 < cb - ca := sub_pos.mpr (hca.trans hcb)
  refine ⟨cb / (cb - ca), -ca / (cb - ca), div_nonneg hcb.le hden.le,
    div_nonneg (neg_nonneg.mpr hca.le) hden.le, by field_simp [hden.ne']; ring, ?_⟩
  rw [show a = x + ca • u by rw [← ha]; abel, show b = x + cb • u by rw [← hb]; abel]
  have hc : cb / (cb - ca) + -ca / (cb - ca) = 1 := by field_simp [hden.ne']; ring
  have hu : cb / (cb - ca) * ca + -ca / (cb - ca) * cb = 0 := by field_simp [hden.ne']; ring
  calc (cb / (cb - ca)) • (x + ca • u) + (-ca / (cb - ca)) • (x + cb • u)
      = (cb / (cb - ca) + -ca / (cb - ca)) • x +
          (cb / (cb - ca) * ca + -ca / (cb - ca) * cb) • u := by module
    _ = x := by rw [hc, hu, one_smul, zero_smul, add_zero]

private lemma mem_segment_three_points_aux {A : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hxA : x ∉ A)
    {z : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hzA : ∀ i, z i ∈ A) (hz_ind : AffineIndependent ℝ z)
    {w : Fin 3 → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_sum : w 0 + w 1 + w 2 = 1)
    (hzx : w 0 • z 0 + w 1 • z 1 + w 2 • z 2 = x)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf_def : ∀ y, f y = ⟪perp2 (z 0 - x), y - x⟫)
    (hf1 : f (z 1) < 0) (hf2 : 0 < f (z 2)) (γ : Path (z 1) (z 2)) (hγ : ∀ t, γ t ∈ A) :
    ∃ a ∈ A, ∃ b ∈ A, x ∈ segment ℝ a b := by
  have hz0_ne : z 0 ≠ x := fin3_zero_ne_of_pos_combo hz_ind (hw_pos 1) hw_sum hzx
  have hz12_ne : z 2 - z 1 ≠ 0 := sub_ne_zero.mpr (hz_ind.injective.ne (by decide))
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ⟪perp2 (z 2 - z 1), y - x⟫
  have hg_eq : g (z 2) = g (z 1) := by
    have hdiff : g (z 2) - g (z 1) = ⟪perp2 (z 2 - z 1), z 2 - z 1⟫ := by
      simp only [g, ← inner_sub_right]; congr 1; abel
    rw [inner_perp2_self] at hdiff; linarith
  have hg_comb : w 0 * g (z 0) + (w 1 + w 2) * g (z 1) = 0 := by
    have h0 := congrArg (fun v ↦ ⟪perp2 (z 2 - z 1), v⟫) (sum_sub_eq_zero_of_fin3_eq hw_sum hzx)
    simp only [inner_add_right, inner_smul_right, inner_zero_right] at h0
    change w 0 * g (z 0) + w 1 * g (z 1) + w 2 * g (z 2) = 0 at h0
    rw [hg_eq] at h0; linarith
  have hg0_ne : g (z 0) ≠ 0 := by
    intro hg0
    have hg1 : g (z 1) = 0 := by
      rw [hg0, mul_zero, zero_add] at hg_comb
      exact (mul_eq_zero.mp hg_comb).resolve_left (add_pos (hw_pos 1) (hw_pos 2)).ne'
    exact not_all_inner_perp2_zero_fin3 hz_ind hz12_ne hg0 hg1 (hg_eq.trans hg1)
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ g (z 0) * g y
  have hh1 : h (z 1) < 0 := by
    have hmul : (w 1 + w 2) * h (z 1) = -w 0 * (g (z 0) * g (z 0)) := by
      dsimp only [h]; linear_combination g (z 0) * hg_comb
    exact neg_of_mul_neg_right (by rw [hmul]; nlinarith [hw_pos 0, mul_self_pos.mpr hg0_ne])
      (add_pos (hw_pos 1) (hw_pos 2)).le
  have hh2 : h (z 2) < 0 := by dsimp only [h]; rw [hg_eq]; exact hh1
  let γ' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ γ (Set.projIcc 0 1 zero_le_one t)
  have hγ'0 : γ' 0 = z 1 := by simp [γ']
  have hγ'1 : γ' 1 = z 2 := by simp [γ']
  have hγ'_cont : Continuous γ' := γ.continuous.comp continuous_projIcc
  by_cases hneg_hit : ∃ t ∈ Set.Icc (0 : ℝ) 1, f (γ' t) = 0 ∧ h (γ' t) ≤ 0
  · obtain ⟨t, _, hft, hht⟩ := hneg_hit
    have hγt_ne : γ' t ≠ x := fun heq ↦ hxA (heq ▸ hγ _)
    have hcol := eq_smul_of_inner_perp2_eq_zero (sub_ne_zero.mpr hz0_ne)
      ((hf_def (γ' t)).symm.trans hft)
    set c := ⟪z 0 - x, γ' t - x⟫ / ‖z 0 - x‖ ^ 2
    have hc_ne : c ≠ 0 := fun hc0 ↦
      hγt_ne (sub_eq_zero.mp (by rwa [hc0, zero_smul] at hcol))
    have hh_eq : h (γ' t) = c * (g (z 0) * g (z 0)) := by
      have hg_col : g (γ' t) = c * g (z 0) := by
        dsimp only [g]; rw [hcol, inner_smul_right]
      dsimp only [h]; rw [hg_col]; ring
    exact ⟨γ' t, hγ _, z 0, hzA 0, segment_mem_of_opposite_smul
      ((nonpos_of_mul_nonpos_left (hh_eq ▸ hht) (mul_self_pos.mpr hg0_ne)).lt_of_ne hc_ne)
      zero_lt_one hcol (one_smul ℝ (z 0 - x)).symm⟩
  · push Not at hneg_hit
    have hf_cont : Continuous (fun t ↦ f (γ' t)) := by
      have hlin : f = fun y ↦ ⟪perp2 (z 0 - x), y - x⟫ := funext hf_def
      rw [hlin]; exact (continuous_const.inner (continuous_id.sub continuous_const)).comp hγ'_cont
    have hg_cont : Continuous (fun t ↦ h (γ' t)) :=
      (continuous_const.mul
        (continuous_const.inner (continuous_id.sub continuous_const))).comp hγ'_cont
    let Z : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | f (γ' t) = 0}
    have hZ_closed : IsClosed Z := isClosed_Icc.inter (isClosed_eq hf_cont continuous_const)
    have hZ_ne : Z.Nonempty := by
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf_cont.continuousOn
        ⟨hγ'0 ▸ hf1.le, hγ'1 ▸ hf2.le⟩
      exact ⟨t, ht, hft⟩
    have hZ_bddB : BddBelow Z := ⟨0, fun _ ht ↦ ht.1.1⟩
    have hZ_bddA : BddAbove Z := ⟨1, fun _ ht ↦ ht.1.2⟩
    let tmin := sInf Z; let tmax := sSup Z
    have htmin := hZ_closed.csInf_mem hZ_ne hZ_bddB
    have htmax := hZ_closed.csSup_mem hZ_ne hZ_bddA
    obtain ⟨s1, hs1_mem, hs1_eq⟩ := intermediate_value_Icc htmin.1.1 hg_cont.continuousOn
      ⟨hγ'0 ▸ hh1.le, (hneg_hit tmin htmin.1 htmin.2).le⟩
    have hs1_lt : s1 < tmin := lt_of_le_of_ne hs1_mem.2 fun e ↦
      (hneg_hit tmin htmin.1 htmin.2).ne' (e ▸ hs1_eq)
    have hf_s1_neg : f (γ' s1) < 0 := by
      by_contra hge; push Not at hge
      obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hs1_mem.1 hf_cont.continuousOn
        ⟨hγ'0 ▸ hf1.le, hge⟩
      have hu_mem_Z : u ∈ Z :=
        ⟨⟨hu_mem.1, hu_mem.2.trans (hs1_lt.le.trans htmin.1.2)⟩, hu_eq⟩
      linarith [csInf_le hZ_bddB hu_mem_Z, hu_mem.2]
    obtain ⟨s2, hs2_mem, hs2_eq⟩ := intermediate_value_Icc' htmax.1.2 hg_cont.continuousOn
      ⟨hγ'1 ▸ hh2.le, (hneg_hit tmax htmax.1 htmax.2).le⟩
    have hs2_gt : tmax < s2 := lt_of_le_of_ne hs2_mem.1 fun e ↦
      (hneg_hit tmax htmax.1 htmax.2).ne' (e ▸ hs2_eq)
    have hf_s2_pos : 0 < f (γ' s2) := by
      by_contra hle; push Not at hle
      obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hs2_mem.2 hf_cont.continuousOn
        ⟨hle, hγ'1 ▸ hf2.le⟩
      have hu_mem_Z : u ∈ Z :=
        ⟨⟨(htmax.1.1.trans hs2_gt.le).trans hu_mem.1, hu_mem.2⟩, hu_eq⟩
      linarith [le_csSup hZ_bddA hu_mem_Z, hu_mem.1]
    have hcol1 := eq_smul_of_inner_perp2_eq_zero hz12_ne
      ((mul_eq_zero.mp hs1_eq).resolve_left hg0_ne)
    have hcol2 := eq_smul_of_inner_perp2_eq_zero hz12_ne
      ((mul_eq_zero.mp hs2_eq).resolve_left hg0_ne)
    set c1 := ⟪z 2 - z 1, γ' s1 - x⟫ / ‖z 2 - z 1‖ ^ 2
    set c2 := ⟪z 2 - z 1, γ' s2 - x⟫ / ‖z 2 - z 1‖ ^ 2
    have hf_diff : 0 < ⟪perp2 (z 0 - x), z 2 - z 1⟫ := by
      have : ⟪perp2 (z 0 - x), z 2 - z 1⟫ = f (z 2) - f (z 1) := by
        rw [hf_def (z 2), hf_def (z 1), ← inner_sub_right]; congr 1; abel
      linarith
    have hfs1 : f (γ' s1) = c1 * ⟪perp2 (z 0 - x), z 2 - z 1⟫ := by
      rw [hf_def (γ' s1), hcol1, inner_smul_right]
    have hfs2 : f (γ' s2) = c2 * ⟪perp2 (z 0 - x), z 2 - z 1⟫ := by
      rw [hf_def (γ' s2), hcol2, inner_smul_right]
    exact ⟨γ' s1, hγ _, γ' s2, hγ _,
      segment_mem_of_opposite_smul (by nlinarith) (by nlinarith) hcol1 hcol2⟩

/-- In `ℝ²`, the convex hull of an open preconnected set `A` equals the union of all closed line
segments between pairs of points in `A` (`lem:convCara`). -/
theorem mem_convexHull_open_preconnected_fin2_iff {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsOpen A) (hA_conn : IsPreconnected A) :
    convexHull ℝ A = {x | ∃ a ∈ A, ∃ b ∈ A, x ∈ segment ℝ a b} := by
  refine Subset.antisymm ?_ (fun x ⟨a, ha, b, hb, hx⟩ ↦
    (convex_convexHull ℝ A).segment_subset
      (subset_convexHull ℝ A ha) (subset_convexHull ℝ A hb) hx)
  intro x hx
  by_cases hxA : x ∈ A
  · exact ⟨x, hxA, x, hxA, left_mem_segment ℝ x x⟩
  obtain ⟨ι, hfin, z, w, hz_sub, hz_ind, hw_pos, hw_sum, hzx⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx
  have hcard_le : Fintype.card ι ≤ 3 := by
    have h1 := AffineIndependent.card_le_finrank_succ hz_ind
    have h2 : Module.finrank ℝ (vectorSpan ℝ (range z)) ≤ 2 :=
      (Submodule.finrank_le _).trans_eq (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
    omega
  have hcard_pos : 0 < Fintype.card ι := by
    by_contra hle; push Not at hle
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)
    simp at hw_sum
  have hcard_cases : Fintype.card ι = 1 ∨ Fintype.card ι = 2 ∨ Fintype.card ι = 3 := by omega
  rcases hcard_cases with h1 | h2 | h3
  · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp h1
    have hw0 : w i₀ = 1 := by
      rw [← hw_sum, Finset.sum_eq_single i₀ (fun j _ hj ↦ (hj (hi₀ j)).elim) (by simp)]
    have hxeq : x = z i₀ := by
      rw [← hzx, Finset.sum_eq_single i₀ (fun j _ hj ↦ (hj (hi₀ j)).elim) (by simp),
        hw0, one_smul]
    exact (hxA (hxeq ▸ hz_sub (mem_range_self i₀))).elim
  · let e := Fintype.equivFinOfCardEq h2
    exact ⟨z (e.symm 0), hz_sub (mem_range_self _), z (e.symm 1), hz_sub (mem_range_self _),
      w (e.symm 0), w (e.symm 1), (hw_pos _).le, (hw_pos _).le,
      by simpa [Fin.sum_univ_two] using (Equiv.sum_comp e.symm w).trans hw_sum,
      by simpa [Fin.sum_univ_two] using
        (Equiv.sum_comp e.symm (fun i ↦ w i • z i)).trans hzx⟩
  · let e := Fintype.equivFinOfCardEq h3
    let z' : Fin 3 → EuclideanSpace ℝ (Fin 2) := z ∘ e.symm
    let w' : Fin 3 → ℝ := w ∘ e.symm
    have hz'A : ∀ i, z' i ∈ A := fun i ↦ hz_sub (mem_range_self _)
    have hz'_ind : AffineIndependent ℝ z' := hz_ind.comp_embedding e.symm.toEmbedding
    have hw'_pos : ∀ i, 0 < w' i := fun i ↦ hw_pos _
    have hw'_sum : w' 0 + w' 1 + w' 2 = 1 := by
      simpa [Fin.sum_univ_three, w'] using (Equiv.sum_comp e.symm w).trans hw_sum
    have hz'x : w' 0 • z' 0 + w' 1 • z' 1 + w' 2 • z' 2 = x := by
      simpa [Fin.sum_univ_three, w', z'] using
        (Equiv.sum_comp e.symm (fun i ↦ w i • z i)).trans hzx
    have hz0_ne : z' 0 ≠ x := fin3_zero_ne_of_pos_combo hz'_ind (hw'_pos 1) hw'_sum hz'x
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ⟪perp2 (z' 0 - x), y - x⟫
    have hf0 : f (z' 0) = 0 := by simp [f]
    have hf_comb : w' 1 * f (z' 1) + w' 2 * f (z' 2) = 0 := by
      have h0 := congrArg (fun v ↦ ⟪perp2 (z' 0 - x), v⟫)
        (sum_sub_eq_zero_of_fin3_eq hw'_sum hz'x)
      simp only [inner_add_right, inner_smul_right, inner_zero_right] at h0
      change w' 0 * f (z' 0) + w' 1 * f (z' 1) + w' 2 * f (z' 2) = 0 at h0
      rwa [hf0, mul_zero, zero_add] at h0
    have hf1_ne : f (z' 1) ≠ 0 := fun hf1 ↦ by
      have hf2 : f (z' 2) = 0 := by
        rw [hf1, mul_zero, zero_add] at hf_comb
        exact (mul_eq_zero.mp hf_comb).resolve_left (hw'_pos 2).ne'
      exact not_all_inner_perp2_zero_fin3 hz'_ind (sub_ne_zero.mpr hz0_ne) hf0 hf1 hf2
    obtain ⟨γ, hγ⟩ :=
      (hA.isConnected_iff_isPathConnected.mp ⟨⟨z' 0, hz'A 0⟩, hA_conn⟩).joinedIn
        (z' 1) (hz'A 1) (z' 2) (hz'A 2)
    rcases lt_or_gt_of_ne hf1_ne with hf1_lt | hf1_gt
    · exact mem_segment_three_points_aux hxA hz'A hz'_ind hw'_pos hw'_sum hz'x f
        (fun _ ↦ rfl) hf1_lt
        (pos_of_mul_pos_right (by nlinarith [hw'_pos 1, hf_comb]) (hw'_pos 2).le) γ hγ
    · let z'' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![z' 0, z' 2, z' 1]
      let w'' : Fin 3 → ℝ := ![w' 0, w' 2, w' 1]
      have hz''_eq : z'' = z' ∘ Equiv.swap (1 : Fin 3) 2 := by
        ext i; fin_cases i <;> rfl
      have hz''_ind : AffineIndependent ℝ z'' := by
        rw [hz''_eq]
        exact hz'_ind.comp_embedding (Equiv.swap (1 : Fin 3) 2).toEmbedding
      exact mem_segment_three_points_aux hxA (z := z'')
        (fun i ↦ by fin_cases i <;> exact hz'A _) hz''_ind (w := w'')
        (fun i ↦ by fin_cases i <;> exact hw'_pos _)
        (by suffices w' 0 + w' 2 + w' 1 = 1 from this; linarith [hw'_sum])
        (by suffices w' 0 • z' 0 + w' 2 • z' 2 + w' 1 • z' 1 = x from this
            rw [← hz'x]; module) f (fun _ ↦ rfl)
        (neg_of_mul_neg_right
          (by have hfz : z'' 1 = z' 2 := rfl; rw [hfz]; nlinarith [hw'_pos 1, hf_comb])
          (hw'_pos 2).le)
        hf1_gt γ.symm (fun t ↦ hγ _)

/-- In `ℝ²`, the convex hull of an open connected set `A` equals the union of all closed line
segments between pairs of points in `A` (`lem:convCara`). -/
theorem mem_convexHull_open_connected_fin2_iff {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsOpen A) (hA_conn : IsConnected A) :
    convexHull ℝ A = {x | ∃ a ∈ A, ∃ b ∈ A, x ∈ segment ℝ a b} :=
  mem_convexHull_open_preconnected_fin2_iff hA hA_conn.isPreconnected

/-- The convex hull of an open subset of `ℝ^d` is open (`prop:conv`). -/
theorem isOpen_convexHull {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsOpen A) :
    IsOpen (convexHull ℝ A) :=
  hA.convexHull

/-- Uniform interior osculating-ball condition `\eqref{cond:inball}` on `O₋ ⊆ ℝ^d`:
there exists `r > 0` such that at every frontier point `w ∈ ∂O₋`, some point `z ∈ B_r(w)`
satisfies `O₋ ⊆ B_{|z - w|}(z)`. -/
def SatisfiesInballCondition {d : ℕ} (OMinus : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ r > 0, ∀ w ∈ frontier OMinus, ∃ z ∈ Metric.ball w r, OMinus ⊆ Metric.ball z ‖z - w‖

/-- Unfolding lemma for `SatisfiesInballCondition`. -/
theorem satisfiesInballCondition_def {d : ℕ} (OMinus : Set (EuclideanSpace ℝ (Fin d))) :
    SatisfiesInballCondition OMinus ↔
      ∃ r > 0, ∀ w ∈ frontier OMinus, ∃ z ∈ Metric.ball w r, OMinus ⊆ Metric.ball z ‖z - w‖ := by
  rw [SatisfiesInballCondition]

/-- Characterization lemma for `SatisfiesInballCondition`. -/
@[simp]
theorem satisfiesInballCondition_iff {d : ℕ} (OMinus : Set (EuclideanSpace ℝ (Fin d))) :
    SatisfiesInballCondition OMinus ↔
      ∃ r > 0, ∀ w ∈ frontier OMinus, ∃ z ∈ Metric.ball w r, OMinus ⊆ Metric.ball z ‖z - w‖ :=
  Iff.rfl

private lemma combo_mem_ball_of_ne_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y z : E} {r a b : ℝ}
    (hx : x ∈ Metric.closedBall z r) (hy : y ∈ Metric.closedBall z r)
    (hxy : x ≠ y) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a • x + b • y ∈ Metric.ball z r := by
  have hx' : ‖x - z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hy' : ‖y - z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hsub : a • x + b • y - z = a • (x - z) + b • (y - z) := by
    calc a • x + b • y - z = a • x + b • y - (a + b) • z := by rw [hab, one_smul]
      _ = a • (x - z) + b • (y - z) := by module
  have hdiff_sq : 0 < ‖(x - z) - (y - z)‖ ^ 2 := by
    rw [show (x - z) - (y - z) = x - y by abel]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have hid : ‖a • (x - z) + b • (y - z)‖ ^ 2 + a * b * ‖(x - z) - (y - z)‖ ^ 2 =
      a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2 := by
    have h1 := norm_add_sq_real (a • (x - z)) (b • (y - z))
    have h2 := norm_sub_sq_real (x - z) (y - z)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le,
      real_inner_smul_left, real_inner_smul_right] at h1
    have ha' : a ^ 2 + a * b = a := by nlinarith
    have hb' : b ^ 2 + a * b = b := by nlinarith
    nlinarith
  have hx2 : ‖x - z‖ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [norm_nonneg (x - z)]) hx'
  have hy2 : ‖y - z‖ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [norm_nonneg (y - z)]) hy'
  rw [Metric.mem_ball, dist_eq_norm, hsub]
  exact lt_of_pow_lt_pow_left₀ 2 ((norm_nonneg _).trans hx') (by nlinarith [mul_pos ha hb])

/-- Any set satisfying `SatisfiesInballCondition` is open. -/
theorem isOpen_of_inball {d : ℕ} {OMinus : Set (EuclideanSpace ℝ (Fin d))}
    (h : SatisfiesInballCondition OMinus) : IsOpen OMinus := by
  rw [← interior_eq_iff_isOpen]
  refine Subset.antisymm interior_subset fun x hx ↦ by_contra fun hx_not ↦ ?_
  obtain ⟨_, _, hball⟩ := (satisfiesInballCondition_iff OMinus).mp h
  obtain ⟨z, _, hsub⟩ := hball x ⟨subset_closure hx, hx_not⟩
  have hmem := hsub hx
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hmem
  exact lt_irrefl _ hmem

private lemma not_mem_frontier_of_combo_mem_closure {d : ℕ}
    {OMinus : Set (EuclideanSpace ℝ (Fin d))} (h : SatisfiesInballCondition OMinus)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure OMinus) (hy : y ∈ closure OMinus)
    (hxy : x ≠ y) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a • x + b • y ∉ frontier OMinus := by
  intro hw
  obtain ⟨_, _, hball⟩ := (satisfiesInballCondition_iff OMinus).mp h
  obtain ⟨z, _, hsub⟩ := hball (a • x + b • y) hw
  have hmem := combo_mem_ball_of_ne_inner
    (closure_minimal (hsub.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall hx)
    (closure_minimal (hsub.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall hy)
    hxy ha hb hab
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hmem
  exact lt_irrefl _ hmem

/-- Every open set satisfying `SatisfiesInballCondition` is regular open:
`interior (closure OMinus) = OMinus`. -/
theorem interior_closure_eq_of_inball {d : ℕ} {OMinus : Set (EuclideanSpace ℝ (Fin d))}
    (h : SatisfiesInballCondition OMinus) : interior (closure OMinus) = OMinus := by
  refine Subset.antisymm (fun p hp ↦ by_contra fun hp_not ↦ ?_)
    (interior_maximal subset_closure (isOpen_of_inball h))
  obtain ⟨_, _, hball⟩ := (satisfiesInballCondition_iff OMinus).mp h
  obtain ⟨z, _, hsub⟩ := hball p ⟨interior_subset hp, by rwa [(isOpen_of_inball h).interior_eq]⟩
  by_cases hzp : z = p
  · subst hzp
    have hempty : OMinus = ∅ := eq_empty_of_forall_notMem fun u hu ↦ by simpa using hsub hu
    rw [hempty, closure_empty, interior_empty] at hp; exact hp
  · obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hcl := closure_minimal
      (hsub.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
    have hpz_pos : 0 < ‖p - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzp))
    let u := p + (ε / (2 * ‖p - z‖)) • (p - z)
    have hu_ball : u ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, dist_eq_norm, show u - p = (ε / (2 * ‖p - z‖)) • (p - z) by
        dsimp only [u]; abel, norm_smul, Real.norm_of_nonneg (by positivity),
        show ε / (2 * ‖p - z‖) * ‖p - z‖ = ε / 2 by field_simp [hpz_pos.ne']]
      linarith
    have hu_cl := hcl (interior_subset (hε_sub hu_ball))
    rw [Metric.mem_closedBall, dist_eq_norm,
      show u - z = (1 + ε / (2 * ‖p - z‖)) • (p - z) by dsimp only [u]; module, norm_smul,
      Real.norm_of_nonneg (by positivity), add_mul, one_mul,
      show ε / (2 * ‖p - z‖) * ‖p - z‖ = ε / 2 by field_simp [hpz_pos.ne'], norm_sub_rev z p]
      at hu_cl
    linarith

/-- Every strict convex combination of distinct points in `closure OMinus` lies in `OMinus` when
`OMinus` satisfies `SatisfiesInballCondition` (`prop:0707`). -/
theorem combo_mem_of_mem_closure_of_inball {d : ℕ} {OMinus : Set (EuclideanSpace ℝ (Fin d))}
    (h : SatisfiesInballCondition OMinus) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure OMinus) (hy : y ∈ closure OMinus) (hxy : x ≠ y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a • x + b • y ∈ OMinus := by
  have hOpen := isOpen_of_inball h
  have hReg := interior_closure_eq_of_inball h
  have hdisj_fr : Disjoint (openSegment ℝ x y) (frontier (closure OMinus)) := by
    rw [disjoint_left]; rintro z ⟨α, β, hα, hβ, hαβ, rfl⟩ hz_fr
    exact not_mem_frontier_of_combo_mem_closure h hx hy hxy hα hβ hαβ
      (frontier_closure_subset hz_fr)
  have hcov : openSegment ℝ x y ⊆ interior (closure OMinus) ∪ (closure OMinus)ᶜ := fun z hz ↦ by
    by_cases hz_cl : z ∈ closure OMinus
    · exact Or.inl (by_contra fun hz_int ↦
        hdisj_fr.notMem_of_mem_left hz ⟨subset_closure hz_cl, hz_int⟩)
    · exact Or.inr hz_cl
  rcases (convex_openSegment x y).isPreconnected.subset_or_subset isOpen_interior
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hcov
    with h_in | h_out
  · exact hReg ▸ h_in ⟨a, b, ha, hb, hab, rfl⟩
  · exfalso
    let z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z
      (h_out ⟨1 / 2, 1 / 2, by positivity, by positivity, by norm_num, rfl⟩)
    obtain ⟨w, hw_mem, hw_dist⟩ := Metric.mem_closure_iff.mp hx (2 * δ) (by linarith)
    let m := (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • y
    have hm_compl : m ∈ (closure OMinus)ᶜ := hδ_ball (by
      rw [Metric.mem_ball, dist_eq_norm,
        show m - z = (1 / 2 : ℝ) • (w - x) by dsimp only [m, z]; module,
        norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm]
      linarith)
    have hwy : w ≠ y := fun heq ↦ hm_compl (by
      have hmy : m = y := by dsimp only [m]; rw [heq]; module
      exact hmy ▸ hy)
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • w + t • m
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    let K : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ t ∉ OMinus}
    have hK_closed : IsClosed K := isClosed_Icc.inter (hOpen.isClosed_compl.preimage hγ_cont)
    have hK_ne : K.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, fun hm ↦
      hm_compl (subset_closure (by simpa [γ] using hm))⟩
    have hK_bdd : BddBelow K := ⟨0, fun _ ht ↦ ht.1.1⟩
    let t₀ := sInf K
    have ht₀_mem := hK_closed.csInf_mem hK_ne hK_bdd
    have ht₀_pos : 0 < t₀ := by
      have hγ0 : γ 0 = w := by simp [γ]
      obtain ⟨η, hη, hη_mem⟩ := Metric.eventually_nhds_iff.mp
        ((hγ_cont.continuousAt (x := 0)).eventually (hγ0 ▸ hOpen.mem_nhds hw_mem))
      refine (lt_min (half_pos hη) zero_lt_one).trans_le
        (le_csInf hK_ne fun t ht ↦ by_contra fun hlt ↦ ?_)
      push Not at hlt
      exact ht.2 (hη_mem (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.1]
        linarith [min_le_left (η / 2) 1]))
    have hγt₀_cl : γ t₀ ∈ closure OMinus := Metric.mem_closure_iff.mpr fun ε hε ↦ by
      obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt ε hε
      let t' := max (0 : ℝ) (t₀ - min (η / 2) (t₀ / 2))
      have ht'_lt : t' < t₀ :=
        max_lt ht₀_pos (by linarith [lt_min (half_pos hη) (half_pos ht₀_pos)])
      have ht'_in : γ t' ∈ OMinus := by_contra fun hn ↦
        absurd (csInf_le hK_bdd ⟨⟨le_max_left _ _, ht'_lt.le.trans ht₀_mem.1.2⟩, hn⟩)
          (not_le.mpr ht'_lt)
      exact ⟨γ t', ht'_in, by
        rw [dist_comm]; refine hη_ball ?_
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht'_lt.le)]
        linarith [le_max_right (0 : ℝ) (t₀ - min (η / 2) (t₀ / 2)),
          min_le_left (η / 2) (t₀ / 2)]⟩
    have ht₀_lt : t₀ < 1 := by
      have hγ1 : γ 1 = m := by simp [γ]
      obtain ⟨η, hη, hη_mem⟩ := Metric.eventually_nhds_iff.mp
        ((hγ_cont.continuousAt (x := 1)).eventually
          (hγ1 ▸ isClosed_closure.isOpen_compl.mem_nhds hm_compl))
      let t₁ := max (0 : ℝ) (1 - η / 2)
      have ht₁_le : t₁ ≤ 1 := max_le zero_le_one (by linarith)
      have ht₁_dist : dist t₁ 1 < η := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht₁_le)]
        linarith [le_max_right (0 : ℝ) (1 - η / 2)]
      have ht₁_mem : t₁ ∈ K := ⟨⟨le_max_left _ _, ht₁_le⟩, fun hin ↦
        hη_mem ht₁_dist (subset_closure hin)⟩
      exact (csInf_le hK_bdd ht₁_mem).trans_lt (max_lt zero_lt_one (by linarith))
    have hγeq : γ t₀ = (1 - t₀ / 2) • w + (t₀ / 2) • y := by dsimp only [γ, m]; module
    exact not_mem_frontier_of_combo_mem_closure h (subset_closure hw_mem) hy hwy
      (a := 1 - t₀ / 2) (b := t₀ / 2) (by linarith) (half_pos ht₀_pos) (by ring)
      (hγeq ▸ ⟨hγt₀_cl, by rw [hOpen.interior_eq]; exact ht₀_mem.2⟩)

/-- Under `SatisfiesInballCondition OMinus`, `closure OMinus` is strictly convex (`prop:0707`). -/
theorem strictConvex_closure_of_inball {d : ℕ} {OMinus : Set (EuclideanSpace ℝ (Fin d))}
    (h : SatisfiesInballCondition OMinus) : StrictConvex ℝ (closure OMinus) :=
  fun _ hx _ hy hxy _ _ ha hb hab ↦ by
    rw [interior_closure_eq_of_inball h]
    exact combo_mem_of_mem_closure_of_inball h hx hy hxy ha hb hab

/-- Under `SatisfiesInballCondition OMinus`, `OMinus` is convex (`prop:0707`). -/
theorem convex_of_inball {d : ℕ} {OMinus : Set (EuclideanSpace ℝ (Fin d))}
    (h : SatisfiesInballCondition OMinus) : Convex ℝ OMinus :=
  interior_closure_eq_of_inball h ▸ (strictConvex_closure_of_inball h).convex.interior

/-! ### Appendix C: Graph Paths Containing Two Prescribed Edges -/

private lemma mem_takeUntil_support_ne {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {a c d : V} {p : G.Walk a c} (hp : p.IsPath) (hd : d ∈ p.support) (hdc : d ≠ c) :
    c ∉ (p.takeUntil d hd).support := by
  have hp_app : ((p.takeUntil d hd).append (p.dropUntil d hd)).IsPath :=
    (p.take_spec hd).symm ▸ hp
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append] at hp_app
  exact List.disjoint_right.mp (List.disjoint_of_nodup_append hp_app)
    (SimpleGraph.Walk.end_mem_tail_support_of_ne hdc (p.dropUntil d hd))

private lemma mem_dropUntil_support_ne {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {a b c : V} {p : G.Walk a c} (hp : p.IsPath) (hb : b ∈ p.support) (hab : a ≠ b) :
    a ∉ (p.dropUntil b hb).support := by
  let q := p.takeUntil b hb
  have hp_app : (q.append (p.dropUntil b hb)).IsPath := (p.take_spec hb).symm ▸ hp
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append_eq_support_dropLast_append]
    at hp_app
  have ha_q : a ∈ q.support.dropLast := by
    have hpos : 0 < q.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp fun hnil ↦
      hab ((SimpleGraph.Walk.nil_takeUntil p hb).mp hnil)
    have hlen := q.length_support
    have h0 : 0 < q.support.dropLast.length := by rw [List.length_dropLast]; omega
    have hhead : q.support.dropLast[0] = a := by
      rw [List.getElem_dropLast]; exact q.support_getElem_zero
    have hmem := List.getElem_mem h0
    rwa [hhead] at hmem
  exact List.disjoint_left.mp (List.disjoint_of_nodup_append hp_app) ha_q

private lemma mem_dropUntil_support_of_idxOf_le {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {u v w z : V} (p : G.Walk u v) (hw : w ∈ p.support) (hz : z ∈ p.support)
    (hle : p.support.idxOf w ≤ p.support.idxOf z) : z ∈ (p.dropUntil w hw).support := by
  have hle' : p.support.idxOf w ≤ p.length := by
    have := List.idxOf_lt_length_of_mem hw; have := p.length_support; omega
  rw [SimpleGraph.Walk.dropUntil_eq_drop, SimpleGraph.Walk.support_copy,
    SimpleGraph.Walk.drop_support_eq_support_drop_min, min_eq_left hle']
  have hmem : p.support[p.support.idxOf z]'(List.idxOf_lt_length_of_mem hz) ∈
      p.support.drop (p.support.idxOf w) :=
    List.mem_drop_iff_getElem.mpr ⟨p.support.idxOf z - p.support.idxOf w,
      by have := List.idxOf_lt_length_of_mem hz; omega, by congr 1; omega⟩
  simpa using List.getElem_idxOf (List.idxOf_lt_length_of_mem hz) ▸ hmem

private lemma walk_cons_concat_isPath {V : Type*} {G : SimpleGraph V} {x' x y y' : V}
    (q : G.Walk x y) (hq : q.IsPath) (hx'x : G.Adj x' x) (hyy' : G.Adj y y')
    (hx'_q : x' ∉ q.support) (hy'_q : y' ∉ q.support) (hxy : x' ≠ y') :
    let w : G.Walk x' y' := (q.cons hx'x).concat hyy'
    w.IsPath ∧ x' ∈ w.support ∧ x ∈ w.support ∧ y ∈ w.support ∧ y' ∈ w.support ∧
      s(x', x) ∈ w.edges ∧ s(y, y') ∈ w.edges := by
  let w : G.Walk x' y' := (q.cons hx'x).concat hyy'
  refine ⟨(SimpleGraph.Walk.isPath_concat hyy').mpr
      ⟨(SimpleGraph.Walk.cons_isPath_iff hx'x q).mpr ⟨hq, hx'_q⟩,
        by simp [hy'_q, hxy.symm]⟩,
    w.start_mem_support, ?_, ?_, w.end_mem_support,
    by simp [SimpleGraph.Walk.edges_concat], by simp [SimpleGraph.Walk.edges_concat]⟩
  · simp [SimpleGraph.Walk.support_concat, q.start_mem_support]
  · simp [SimpleGraph.Walk.support_concat, q.end_mem_support]

private lemma walk_two_edges_isPath {V : Type*} {G : SimpleGraph V} {u v w : V}
    (h1 : G.Adj u v) (h2 : G.Adj v w) (huw : u ≠ w) :
    let p : G.Walk u w := .cons h1 (.cons h2 .nil)
    p.IsPath ∧ u ∈ p.support ∧ v ∈ p.support ∧ w ∈ p.support ∧
      s(u, v) ∈ p.edges ∧ s(v, w) ∈ p.edges := by
  let p : G.Walk u w := .cons h1 (.cons h2 .nil)
  exact ⟨by simp [SimpleGraph.Walk.isPath_def, h1.ne, h2.ne, huw],
    by simp, by simp, by simp, by simp, by simp⟩

private lemma exists_path_containing_edges_aux {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ∃ (u v : V) (w : G.Walk u v), w.IsPath ∧
      a ∈ w.support ∧ b ∈ w.support ∧ c ∈ w.support ∧ d ∈ w.support ∧
      s(a, b) ∈ w.edges ∧ s(c, d) ∈ w.edges := by
  classical
  obtain ⟨p, hp⟩ := hconn.exists_isPath a c
  by_cases hb : b ∈ p.support
  · by_cases hd : d ∈ p.support
    · rcases lt_or_gt_of_ne (a := p.support.idxOf b) (b := p.support.idxOf d) (fun heq ↦
          hbd (by rw [← p.getVert_support_idxOf hb, ← p.getVert_support_idxOf hd, heq]))
        with hidx | hidx
      · let r := p.dropUntil b hb
        have hd_r := mem_dropUntil_support_of_idxOf_le p hb hd hidx.le
        obtain ⟨hw, ha, hb', hd', hc, he1, he2⟩ :=
          walk_cons_concat_isPath (r.takeUntil d hd_r) ((hp.dropUntil hb).takeUntil hd_r)
            hab hcd.symm
            (fun h ↦ mem_dropUntil_support_ne hp hb hab.ne
              (r.support_takeUntil_subset_support hd_r h))
            (mem_takeUntil_support_ne (hp.dropUntil hb) hd_r hcd.ne.symm) hac
        exact ⟨a, c, _, hw, ha, hb', hc, hd', he1, by simp [Sym2.eq_swap]⟩
      · let r := p.dropUntil d hd
        have hb_r := mem_dropUntil_support_of_idxOf_le p hd hb hidx.le
        obtain ⟨hw, hc, hd', hb', ha, he2, he1⟩ :=
          walk_cons_concat_isPath (r.takeUntil b hb_r) ((hp.dropUntil hd).takeUntil hb_r)
            hcd hab.symm
            (mem_takeUntil_support_ne (hp.dropUntil hd) hb_r hbc)
            (fun h ↦ mem_dropUntil_support_ne hp hd had
              (r.support_takeUntil_subset_support hb_r h)) hac.symm
        exact ⟨c, a, _, hw, ha, hb', hc, hd', by simp [Sym2.eq_swap], he2⟩
    · obtain ⟨hw, ha, hb', hc, hd', he1, he2⟩ :=
        walk_cons_concat_isPath (p.dropUntil b hb) (hp.dropUntil hb) hab hcd
          (mem_dropUntil_support_ne hp hb hab.ne)
          (fun h ↦ hd (p.support_dropUntil_subset_support hb h)) had
      exact ⟨a, d, _, hw, ha, hb', hc, hd', he1, he2⟩
  · by_cases hd : d ∈ p.support
    · obtain ⟨hw, hb', ha, hd', hc, he1, he2⟩ :=
        walk_cons_concat_isPath (p.takeUntil d hd) (hp.takeUntil hd) hab.symm hcd.symm
          (fun h ↦ hb (p.support_takeUntil_subset_support hd h))
          (mem_takeUntil_support_ne hp hd hcd.ne.symm) hbc
      exact ⟨b, c, _, hw, ha, hb', hc, hd', by simp [Sym2.eq_swap], by simp [Sym2.eq_swap]⟩
    · obtain ⟨hw, hb', ha, hc, hd', he1, he2⟩ :=
        walk_cons_concat_isPath p hp hab.symm hcd hb hd hbd
      exact ⟨b, d, _, hw, ha, hb', hc, hd', by simp [Sym2.eq_swap], he2⟩

/-- In any preconnected simple graph, any two edges `s(a, b)` and `s(c, d)` are contained in a
single walk from `a` to `c` visiting `a, b, c, d` (`prop:graph`, walk version). -/
theorem exists_walk_between_edges {V : Type*} {G : SimpleGraph V} (hconn : G.Preconnected)
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d) :
    ∃ w : G.Walk a c, a ∈ w.support ∧ b ∈ w.support ∧ c ∈ w.support ∧ d ∈ w.support ∧
      s(a, b) ∈ w.edges ∧ s(c, d) ∈ w.edges := by
  obtain ⟨p⟩ := hconn a c
  let w : G.Walk a c :=
    (hab.toWalk.append hab.symm.toWalk).append (p.append (hcd.toWalk.append hcd.symm.toWalk))
  exact ⟨w, w.start_mem_support, by simp [w, SimpleGraph.Walk.mem_support_append_iff],
    w.end_mem_support, by simp [w, SimpleGraph.Walk.mem_support_append_iff],
    by simp [w, SimpleGraph.Walk.edges_append], by simp [w, SimpleGraph.Walk.edges_append]⟩

/-- In any connected simple graph, any two edges `s(a, b)` and `s(c, d)` lie on a single simple
path (`SimpleGraph.Walk.IsPath`) whose support contains `a, b, c, d` (`prop:graph`). -/
theorem exists_path_containing_edges {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d) :
    ∃ (u v : V) (w : G.Walk u v), w.IsPath ∧
      a ∈ w.support ∧ b ∈ w.support ∧ c ∈ w.support ∧ d ∈ w.support ∧
      s(a, b) ∈ w.edges ∧ s(c, d) ∈ w.edges := by
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b = d
    · subst hbd
      exact ⟨a, b, hab.toWalk, by simp [SimpleGraph.Walk.isPath_def, hab.ne],
        by simp, by simp, by simp, by simp, by simp, by simp⟩
    · obtain ⟨hp, hb, ha, hd, he1, he2⟩ := walk_two_edges_isPath hab.symm hcd hbd
      exact ⟨b, d, _, hp, ha, hb, ha, hd, by simp [Sym2.eq_swap], he2⟩
  · by_cases hbd : b = d
    · subst hbd
      obtain ⟨hp, ha, hb, hc, he1, he2⟩ := walk_two_edges_isPath hab hcd.symm hac
      exact ⟨a, c, _, hp, ha, hb, hc, hb, he1, by simp [Sym2.eq_swap]⟩
    · by_cases had : a = d
      · subst had
        by_cases hbc : b = c
        · subst hbc
          exact ⟨a, b, hab.toWalk, by simp [SimpleGraph.Walk.isPath_def, hab.ne],
            by simp, by simp, by simp, by simp, by simp, by simp [Sym2.eq_swap]⟩
        · obtain ⟨hp, hb, ha, hc, he1, he2⟩ := walk_two_edges_isPath hab.symm hcd.symm hbc
          exact ⟨b, c, _, hp, ha, hb, hc, ha, by simp [Sym2.eq_swap], by simp [Sym2.eq_swap]⟩
      · by_cases hbc : b = c
        · subst hbc
          obtain ⟨hp, ha, hb, hd, he1, he2⟩ := walk_two_edges_isPath hab hcd had
          exact ⟨a, d, _, hp, ha, hb, hb, hd, he1, he2⟩
        · exact exists_path_containing_edges_aux hconn hab hcd hac had hbc hbd

/-- Subgraph formulation of `exists_path_containing_edges` (`prop:graph`): produces the induced
path subgraph `H = w.toSubgraph` containing vertices `a, b, c, d` and edges `s(a, b)`, `s(c, d)`. -/
theorem exists_subgraph_path_containing_edges {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d) :
    ∃ (H : G.Subgraph) (u v : V) (w : G.Walk u v), w.IsPath ∧ H = w.toSubgraph ∧
      a ∈ H.verts ∧ b ∈ H.verts ∧ c ∈ H.verts ∧ d ∈ H.verts ∧
      s(a, b) ∈ H.edgeSet ∧ s(c, d) ∈ H.edgeSet := by
  obtain ⟨u, v, w, hp, ha, hb, hc, hd, he1, he2⟩ := exists_path_containing_edges hconn hab hcd
  exact ⟨w.toSubgraph, u, v, w, hp, rfl, w.mem_verts_toSubgraph.mpr ha,
    w.mem_verts_toSubgraph.mpr hb, w.mem_verts_toSubgraph.mpr hc,
    w.mem_verts_toSubgraph.mpr hd, w.mem_edges_toSubgraph.mpr he1,
    w.mem_edges_toSubgraph.mpr he2⟩

end Papers.arxiv_2403_00358
