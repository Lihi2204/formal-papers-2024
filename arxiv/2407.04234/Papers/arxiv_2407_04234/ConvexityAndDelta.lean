module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando W. Gutiérrez, Olavi Nevanlinna,
   "Subinvariant metric functionals for nonexpansive mappings", arXiv:2407.04234 (v1),
   https://arxiv.org/abs/2407.04234, DOI: https://doi.org/10.1080/01630563.2025.2528908.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.KohlbergNeyman
public import PaperLib.Analysis.FixedPoint.UniformConvex
public import PaperLib.Analysis.NormedSpace.KadecKlee
public import PaperLib.Analysis.NormedSpace.Opial
public import PaperLib.Analysis.NormedSpace.UniformSmoothness
public import PaperLib.Geometry.Horofunction.Pointwise
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Topology.Algebra.Module.WeakSpace

import PaperLib.Analysis.NormedSpace.LpMetricFunctionals
import PaperLib.Analysis.NormedSpace.WeakAlphaFour
import PaperLib.Analysis.NormedSpace.WeakTopology
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Radon–Riesz, Opial, and $\Delta$-Convergence Properties for Metric Functionals

This module formalizes Section 4.3 (Definitions 4.18, 4.20, 4.22, Propositions 4.19, 4.21, 4.24,
and Theorem 4.23) of Gutiérrez and Nevanlinna, *"Subinvariant metric functionals for nonexpansive
mappings"* (`arXiv:2407.04234v1`).

## Main declarations

- `Papers.«arxiv-2407.04234».HasRadonRieszProperty`,
  `Papers.«arxiv-2407.04234».hasRadonRieszProperty_def`,
  `Papers.«arxiv-2407.04234».hasRadonRieszProperty_iff`,
  `Papers.«arxiv-2407.04234».hasRadonRieszProperty_iff_tendsto_norm_sub`,
  `Papers.«arxiv-2407.04234».hasRadonRieszProperty_of_uniformConvexSpace`: the Radon–Riesz
  (Kadec–Klee) property and its implication from uniform convexity.
- `Papers.«arxiv-2407.04234».radonRiesz_weaklyCompact_closedBall_hasZeroFreeProperty`: if a
  nontrivial real Banach space `E` has the Radon–Riesz property and a weakly compact closed unit
  ball, then `Metric.closedBall (0 : E) 1` has the zero-free property.
- `Papers.«arxiv-2407.04234».punit_closedBall_not_hasZeroFreeProperty`: one-point boundary
  witness on `PUnit` showing nontriviality of `E` is required in Proposition 4.19.
- `Papers.«arxiv-2407.04234».HasOpialProperty`,
  `Papers.«arxiv-2407.04234».hasOpialProperty_def`,
  `Papers.«arxiv-2407.04234».hasOpialProperty_iff`,
  `Papers.«arxiv-2407.04234».hasOpialProperty_iff_hasOpial`,
  `Papers.«arxiv-2407.04234».hasOpialProperty_iff_liminf`: Opial's property and its shifted
  `liminf` characterization.
- `Papers.«arxiv-2407.04234».weaklyCompact_hasUniqueMinimizerProperty`: every nonempty weakly
  compact subset of a Banach space with Opial's property has the unique minimizer property.
- `Papers.«arxiv-2407.04234».DeltaConvergesTo`,
  `Papers.«arxiv-2407.04234».deltaConvergesTo_def`,
  `Papers.«arxiv-2407.04234».deltaConvergesTo_iff`,
  `Papers.«arxiv-2407.04234».deltaConvergesTo_of_tendsto_weak`, and
  `deltaConvergesTo_iff_tendsto_weak_of_opial_uniformlySmooth_uniformlyConvex`:
  $\Delta$-convergence and its coincidence with weak convergence on bounded sequences in uniformly
  convex, uniformly smooth Banach spaces with Opial's property (plus the unbounded sequence witness
  `Papers.«arxiv-2407.04234».not_tendsto_weak_of_deltaConvergesTo_unbounded` in `ℓ²(ℕ; ℝ)`).
- `Papers.«arxiv-2407.04234».uniformlyConvex_exists_subseq_deltaConvergesTo`: Lim's 1977
  compactness theorem for $\Delta$-convergence of bounded sequences in uniformly convex Banach
  spaces.
- `Papers.«arxiv-2407.04234».uniformlyConvex_existsUnique_minimizer_of_seq_tendsto`: every
  pointwise limit of internal metric functionals from a bounded subset of a uniformly convex
  Banach space attains a unique global minimum on `E`.
- `Papers.«arxiv-2407.04234».lp_two_joint_intended_witness` and
  `Papers.«arxiv-2407.04234».lp_one_hasZeroFreeProperty_witness`: joint intended-domain
  non-vacuity witnesses on the infinite-dimensional sequence spaces `lp (fun _ : ℕ ↦ ℝ) 2` and
  `lp (fun _ : ℕ ↦ ℝ) 1`.

## Source correspondence

In `main.tex` (Section 4.3):
- Definition 4.18: `HasRadonRieszProperty`, `hasRadonRieszProperty_def`,
  `hasRadonRieszProperty_iff`, `hasRadonRieszProperty_iff_tendsto_norm_sub`,
  `hasRadonRieszProperty_of_uniformConvexSpace`.
- Proposition 4.19: `radonRiesz_weaklyCompact_closedBall_hasZeroFreeProperty`,
  `punit_closedBall_not_hasZeroFreeProperty`.
- Definition 4.20 (`\label{Opial}`): `HasOpialProperty`, `hasOpialProperty_def`,
  `hasOpialProperty_iff`, `hasOpialProperty_iff_hasOpial`, `hasOpialProperty_iff_liminf`.
- Proposition 4.21 (`\label{prop:WeakCompUMP}`): `weaklyCompact_hasUniqueMinimizerProperty`.
- Definition 4.22 and Remark: `DeltaConvergesTo`, `deltaConvergesTo_def`, `deltaConvergesTo_iff`,
  `deltaConvergesTo_of_tendsto_weak`,
  `deltaConvergesTo_iff_tendsto_weak_of_opial_uniformlySmooth_uniformlyConvex`,
  `not_tendsto_weak_of_deltaConvergesTo_unbounded`.
- Theorem 4.23 (`\label{BADelta}`): `uniformlyConvex_exists_subseq_deltaConvergesTo`.
- Proposition 4.24: `uniformlyConvex_existsUnique_minimizer_of_seq_tendsto`.
-/

@[expose] public section

open Bornology Filter Function Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2407_04234

/-! ### Weakly compact subset extraction helpers -/

section Helpers

private lemma exists_weak_clusterPt_seq_of_mem_subsetMetricFunctionalSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hX_comp : IsCompact (toWeakSpace ℝ E '' X))
    (o₀ : E) {h : E → ℝ} (hh : h ∈ Metric.subsetMetricFunctionalSpace o₀ X) :
    ∃ a ∈ X, ∀ (C : ℕ → E), ∃ (u : ℕ → E) (r : ℝ),
      (∀ n, u n ∈ X) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E a)) ∧
      Tendsto (fun n ↦ ‖u n - o₀‖) atTop (𝓝 r) ∧
      ∀ k, Tendsto (fun n ↦ Metric.metricFunctional o₀ (u n) (C k)) atTop (𝓝 (h (C k))) := by
  let l : Filter E := Filter.comap (Metric.metricFunctional o₀) (𝓝 h) ⊓ Filter.principal X
  have hl_ne : l.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hmem : Xᶜ ∈ Filter.comap (Metric.metricFunctional o₀) (𝓝 h) := by
      rw [← Filter.inf_principal_eq_bot]
      exact hbot
    obtain ⟨U, hU, hUX⟩ := Filter.mem_comap.mp hmem
    obtain ⟨V, hVU, hV, hhV⟩ := _root_.mem_nhds_iff.mp hU
    obtain ⟨_, hwV, ⟨w, hwX, rfl⟩⟩ :=
      _root_.mem_closure_iff.mp (Metric.mem_subsetMetricFunctionalSpace_iff.mp hh) V hV hhV
    exact hUX (hVU hwV) hwX
  have hmap : Filter.map (toWeakSpace ℝ E) l ≤ Filter.principal (toWeakSpace ℝ E '' X) := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact mem_inf_of_right (mem_of_superset (mem_principal_self X) (Set.subset_preimage_image _ _))
  obtain ⟨w₀, hw₀_mem, hw₀_cl⟩ := hX_comp.exists_clusterPt hmap
  obtain ⟨a, haX, rfl⟩ := hw₀_mem
  refine ⟨a, haX, fun C ↦ ?_⟩
  let S : ℕ → Set E := fun n ↦
    X ∩ {w : E | ∀ k ≤ n, |Metric.metricFunctional o₀ w (C k) - h (C k)| < 1 / (n + 1 : ℝ)}
  have hS_anti : Antitone S := by
    intro m n hmn w hw
    refine ⟨hw.1, fun k hk ↦ (hw.2 k (hk.trans hmn)).trans_le ?_⟩
    have hm_pos : (0 : ℝ) < m + 1 := by positivity
    exact one_div_le_one_div_of_le hm_pos (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hSX : ∀ n, S n ⊆ X := fun _ ↦ inter_subset_left
  have ha_cl : ∀ n, toWeakSpace ℝ E a ∈ closure (toWeakSpace ℝ E '' S n) := by
    intro n
    rw [mem_closure_iff_nhds]
    intro V hV
    let U : Set (E → ℝ) :=
      ⋂ k ∈ Finset.range (n + 1),
        (fun f : E → ℝ ↦ |f (C k) - h (C k)|) ⁻¹' Set.Iio (1 / (n + 1 : ℝ))
    have hU_open : IsOpen U :=
      (Finset.finite_toSet (Finset.range (n + 1))).isOpen_biInter fun k _ ↦
        isOpen_Iio.preimage ((continuous_apply (C k)).sub continuous_const).abs
    have hhU : h ∈ U := by
      simp only [U, Set.mem_iInter, Set.mem_preimage, Set.mem_Iio, sub_self, abs_zero]
      intro k _
      positivity
    let M : Set E := (Metric.metricFunctional o₀ ⁻¹' U) ∩ X
    have hM_mem : M ∈ l :=
      inter_mem (mem_inf_of_left (Filter.preimage_mem_comap (hU_open.mem_nhds hhU)))
        (mem_inf_of_right (mem_principal_self X))
    rw [clusterPt_iff_nonempty] at hw₀_cl
    obtain ⟨v, hvV, w, hwM, rfl⟩ := hw₀_cl hV (Filter.image_mem_map hM_mem)
    refine ⟨toWeakSpace ℝ E w, hvV, w, ⟨hwM.2, fun k hk ↦ ?_⟩, rfl⟩
    have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    simp only [M, Set.mem_inter_iff, Set.mem_preimage, U, Set.mem_iInter, Set.mem_Iio] at hwM
    exact hwM.1 k hk_mem
  obtain ⟨u, r, hu_mem, hu_weak, hu_norm⟩ :=
    NormedSpace.exists_seq_tendsto_toWeakSpace_and_norm hX_comp hS_anti hSX o₀ ha_cl
  refine ⟨u, r, fun n ↦ (hu_mem n).1, hu_weak, hu_norm, fun k ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨max k N, fun n hn ↦ ?_⟩
  have h1 : |Metric.metricFunctional o₀ (u n) (C k) - h (C k)| < 1 / (n + 1 : ℝ) :=
    (hu_mem n).2 k ((le_max_left k N).trans hn)
  have h2 : 1 / (n + 1 : ℝ) < ε := by
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have hlt : 1 / ε < n + 1 := by
      have hN_le : (N : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right k N).trans hn)
      linarith
    rw [div_lt_iff₀ hε] at hlt
    rw [div_lt_iff₀ hn_pos]
    linarith
  exact h1.trans h2

private lemma tendsto_metricFunctional_of_rat_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {h : E → ℝ} (hh : h ∈ Metric.MetricFunctionalSpace (0 : E))
    (e : E) (hq : ∀ q : ℚ,
      Tendsto (fun n ↦ Metric.metricFunctional 0 (u n) ((q : ℝ) • e)) atTop
        (𝓝 (h ((q : ℝ) • e))))
    (t : ℝ) :
    Tendsto (fun n ↦ Metric.metricFunctional 0 (u n) (t • e)) atTop (𝓝 (h (t • e))) := by
  have hLip_h : LipschitzWith 1 h := Metric.lipschitzWith_one_of_mem_metricFunctionalSpace hh
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq_dist⟩ := exists_rat_near t (by positivity : (0 : ℝ) < ε / (3 * (‖e‖ + 1)))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hq q) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 :
      |Metric.metricFunctional 0 (u n) (t • e) - Metric.metricFunctional 0 (u n) ((q : ℝ) • e)| ≤
        |t - (q : ℝ)| * ‖e‖ := by
    have hle := (Metric.lipschitzWith_one_metricFunctional (0 : E) (u n)).dist_le_mul
      (t • e) ((q : ℝ) • e)
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, ← sub_smul, norm_smul,
      Real.norm_eq_abs] at hle
    exact hle
  have h2 : |Metric.metricFunctional 0 (u n) ((q : ℝ) • e) - h ((q : ℝ) • e)| < ε / 3 := by
    simpa only [Real.dist_eq] using hN n hn
  have h3 : |h ((q : ℝ) • e) - h (t • e)| ≤ |t - (q : ℝ)| * ‖e‖ := by
    have hle := hLip_h.dist_le_mul ((q : ℝ) • e) (t • e)
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, ← sub_smul, norm_smul,
      Real.norm_eq_abs, abs_sub_comm (q : ℝ) t] at hle
    exact hle
  have hsmall : |t - (q : ℝ)| * ‖e‖ < ε / 3 := by
    have hden : 0 < 3 * (‖e‖ + 1) := by positivity
    rw [lt_div_iff₀ hden] at hq_dist
    calc |t - (q : ℝ)| * ‖e‖ ≤ |t - (q : ℝ)| * (‖e‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < ε / 3 := by linarith
  rw [Real.dist_eq, ← sub_add_sub_cancel (Metric.metricFunctional 0 (u n) (t • e))
    (Metric.metricFunctional 0 (u n) ((q : ℝ) • e)) (h (t • e))]
  calc |Metric.metricFunctional 0 (u n) (t • e) - Metric.metricFunctional 0 (u n) ((q : ℝ) • e) +
        (Metric.metricFunctional 0 (u n) ((q : ℝ) • e) - h (t • e))|
      ≤ |Metric.metricFunctional 0 (u n) (t • e) - Metric.metricFunctional 0 (u n) ((q : ℝ) • e)| +
        (|Metric.metricFunctional 0 (u n) ((q : ℝ) • e) - h ((q : ℝ) • e)| +
          |h ((q : ℝ) • e) - h (t • e)|) := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          rw [← sub_add_sub_cancel (Metric.metricFunctional 0 (u n) ((q : ℝ) • e))
            (h ((q : ℝ) • e)) (h (t • e))]
          exact abs_add_le _ _
    _ < ε / 3 + (ε / 3 + ε / 3) :=
        add_lt_add (h1.trans_lt hsmall) (add_lt_add h2 (h3.trans_lt hsmall))
    _ = ε := by ring

end Helpers

/-! ### Definition 4.18 & Proposition 4.19 (Radon–Riesz property and weakly compact unit balls) -/

section RadonRiesz

/-- A real normed space `E` has the *Radon–Riesz property* (also called the Kadec–Klee
property) if weak convergence `a n → x` together with convergence of norms `‖a n‖ → ‖x‖` implies
strong convergence `‖a n - x‖ → 0`. -/
def HasRadonRieszProperty (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  NormedSpace.HasKadecKlee ℝ E

/-- Definitional unfolding of `HasRadonRieszProperty`. -/
theorem hasRadonRieszProperty_def (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    HasRadonRieszProperty E = NormedSpace.HasKadecKlee ℝ E := rfl

/-- Characterization of `HasRadonRieszProperty` in terms of `NormedSpace.HasKadecKlee ℝ E`. -/
@[simp, grind =]
theorem hasRadonRieszProperty_iff (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    HasRadonRieszProperty E ↔ NormedSpace.HasKadecKlee ℝ E := Iff.rfl

/-- Sequential `‖a n - x‖ → 0` characterization of `HasRadonRieszProperty`. -/
theorem hasRadonRieszProperty_iff_tendsto_norm_sub
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    HasRadonRieszProperty E ↔
      ∀ ⦃a : ℕ → E⦄ ⦃x : E⦄,
        Tendsto (fun n ↦ toWeakSpace ℝ E (a n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
        Tendsto (fun n ↦ ‖a n‖) atTop (𝓝 ‖x‖) →
        Tendsto (fun n ↦ ‖a n - x‖) atTop (𝓝 0) := by
  rw [hasRadonRieszProperty_iff, NormedSpace.hasKadecKlee_iff]
  refine forall₂_congr fun a x ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  exact tendsto_iff_norm_sub_tendsto_zero

/-- Every uniformly convex real normed space has the Radon–Riesz property. -/
theorem hasRadonRieszProperty_of_uniformConvexSpace
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E] :
    HasRadonRieszProperty E :=
  inferInstanceAs (NormedSpace.HasKadecKlee ℝ E)

/-- If `E` is a nontrivial real normed space with the Radon–Riesz property
(`NormedSpace.HasKadecKlee ℝ E`) whose closed unit ball `Metric.closedBall (0 : E) 1` is weakly
compact, then `Metric.closedBall (0 : E) 1` has the zero-free property. -/
theorem radonRiesz_weaklyCompact_closedBall_hasZeroFreeProperty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [NormedSpace.HasKadecKlee ℝ E]
    (hcomp : IsCompact (toWeakSpace ℝ E '' Metric.closedBall (0 : E) 1)) :
    Metric.HasZeroFreeProperty (Metric.closedBall (0 : E) 1) := by
  let B : Set E := Metric.closedBall (0 : E) 1
  have h0B : (0 : E) ∈ B := mem_closedBall_self zero_le_one
  let o : B := ⟨0, h0B⟩
  rw [Metric.hasZeroFreeProperty_iff_exists_basepoint]
  refine ⟨o, fun h₀ hh₀ ↦ ?_⟩
  obtain ⟨h, hhB, hres⟩ := Metric.exists_mem_subsetMetricFunctionalSpace_restrict_eq h0B hh₀
  have hhE : h ∈ Metric.MetricFunctionalSpace (0 : E) :=
    Metric.subsetMetricFunctionalSpace_subset (0 : E) B hhB
  obtain ⟨a, haB, hseq⟩ :=
    exists_weak_clusterPt_seq_of_mem_subsetMetricFunctionalSpace hcomp (0 : E) hhB
  rcases eq_or_ne a 0 with rfl | ha_ne
  · obtain ⟨e, he_norm⟩ := exists_norm_eq E zero_le_one
    let q : ℕ → ℚ := fun n ↦ (Encodable.decode (α := ℚ) n).getD 0
    obtain ⟨u, r, huB, hu_weak, hu_norm, hq_lim⟩ := hseq fun n ↦ (q n : ℝ) • e
    have hu_norm' : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 r) := by
      simpa only [sub_zero] using hu_norm
    have hr_nonneg : 0 ≤ r :=
      ge_of_tendsto hu_norm' (Eventually.of_forall fun n ↦ norm_nonneg (u n))
    have hr_le_one : r ≤ 1 :=
      le_of_tendsto hu_norm' (Eventually.of_forall fun n ↦ mem_closedBall_zero_iff.mp (huB n))
    have ht_lim : ∀ t : ℝ,
        Tendsto (fun n ↦ Metric.metricFunctional 0 (u n) (t • e)) atTop (𝓝 (h (t • e))) := by
      refine tendsto_metricFunctional_of_rat_smul hhE e fun q₀ ↦ ?_
      have hq_eq : q (Encodable.encode q₀) = q₀ := by
        simp [q, Encodable.encodek]
      simpa only [hq_eq] using hq_lim (Encodable.encode q₀)
    rcases hr_nonneg.eq_or_lt with rfl | hr_pos
    · have heB : e ∈ B := mem_closedBall_zero_iff.mpr he_norm.le
      refine ⟨⟨e, heB⟩, ?_⟩
      rw [← hres ⟨e, heB⟩]
      have hu0 : Tendsto u atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hu_norm'
      have hmf_lim : Tendsto (fun n ↦ Metric.metricFunctional 0 (u n) e) atTop (𝓝 1) := by
        have hsub : Tendsto (fun n ↦ ‖e - u n‖ - ‖(0 : E) - u n‖) atTop
            (𝓝 (‖e - (0 : E)‖ - ‖(0 : E) - (0 : E)‖)) :=
          ((tendsto_const_nhds.sub hu0).norm).sub ((tendsto_const_nhds.sub hu0).norm)
        simpa only [sub_zero, norm_zero, he_norm, Metric.metricFunctional_apply,
          dist_eq_norm] using hsub
      have h1_lim : Tendsto (fun n ↦ Metric.metricFunctional 0 (u n) e) atTop (𝓝 (h e)) := by
        simpa only [one_smul] using ht_lim 1
      have he_eq : h e = 1 := tendsto_nhds_unique h1_lim hmf_lim
      rw [he_eq]
      exact one_ne_zero
    · let z : E := r • e
      have hz_norm : ‖z‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, he_norm, mul_one]
      have hzB : z ∈ B := mem_closedBall_zero_iff.mpr (hz_norm.trans_le hr_le_one)
      refine ⟨⟨z, hzB⟩, ?_⟩
      rw [← hres ⟨z, hzB⟩]
      intro hz0
      have hz_lim : Tendsto (fun n ↦ Metric.metricFunctional 0 (u n) z) atTop (𝓝 0) := by
        simpa only [z, hz0] using ht_lim r
      have hz_lim' : Tendsto (fun n ↦ ‖z - u n‖ - ‖u n‖) atTop (𝓝 0) := by
        simpa only [Metric.metricFunctional_apply, dist_eq_norm, zero_sub, norm_neg] using hz_lim
      have hzu_norm : Tendsto (fun n ↦ ‖z - u n‖) atTop (𝓝 ‖z‖) := by
        have hadd := hz_lim'.add hu_norm'
        simpa only [sub_add_cancel, zero_add, hz_norm] using hadd
      have hzu_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (z - u n)) atTop
          (𝓝 (toWeakSpace ℝ E z)) := by
        simpa only [map_sub, map_zero, sub_zero] using
          tendsto_const_nhds.sub hu_weak
      have hzu_strong : Tendsto (fun n ↦ z - u n) atTop (𝓝 z) :=
        NormedSpace.HasKadecKlee.tendsto_of_tendsto_weak_of_tendsto_norm hzu_weak hzu_norm
      have hu_strong : Tendsto u atTop (𝓝 0) := by
        simpa only [sub_sub_cancel, sub_self] using (tendsto_const_nhds (x := z)).sub hzu_strong
      have hr0 : r = 0 := tendsto_nhds_unique hu_norm' (by simpa using hu_strong.norm)
      linarith
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
    let y : E := -‖a‖⁻¹ • a
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr ha_pos.le),
        inv_mul_cancel₀ ha_pos.ne']
    have hyB : y ∈ B := mem_closedBall_zero_iff.mpr hy_norm.le
    refine ⟨⟨y, hyB⟩, ?_⟩
    rw [← hres ⟨y, hyB⟩]
    obtain ⟨u, r, huB, hu_weak, hu_norm, hy_lim⟩ := hseq fun _ ↦ y
    have hu_norm' : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 r) := by
      simpa only [sub_zero] using hu_norm
    have ha_le_r : ‖a‖ ≤ r := by
      have hliminf := NormedSpace.norm_le_liminf_of_tendsto_weak hu_weak
      rwa [hu_norm'.liminf_eq] at hliminf
    have hr_le_one : r ≤ 1 :=
      le_of_tendsto hu_norm' (Eventually.of_forall fun n ↦ mem_closedBall_zero_iff.mp (huB n))
    have hya_eq : y - a = (-‖a‖⁻¹ - 1) • a := by
      rw [sub_smul, one_smul]
    have hya_norm : ‖y - a‖ = 1 + ‖a‖ := by
      have hneg_le : -‖a‖⁻¹ - 1 ≤ 0 := by
        have := inv_nonneg.mpr ha_pos.le
        linarith
      rw [hya_eq, norm_smul, Real.norm_eq_abs, abs_of_nonpos hneg_le]
      field_simp [ha_pos.ne']
      ring
    have hya_ne : ‖y - a‖ ≠ 0 := by linarith
    obtain ⟨f, hf_norm, hfa⟩ := exists_dual_vector ℝ (y - a) hya_ne
    rw [hya_norm] at hfa
    have hlow : ∀ n : ℕ, f (y - u n) - ‖u n‖ ≤ Metric.metricFunctional 0 (u n) y := by
      intro n
      simp only [Metric.metricFunctional_apply, dist_eq_norm, zero_sub, norm_neg]
      have h1 : f (y - u n) ≤ ‖y - u n‖ :=
        (le_abs_self _).trans ((f.le_opNorm _).trans (by rw [hf_norm, one_mul]))
      linarith
    have hf_lim : Tendsto (fun n ↦ f (y - u n) - ‖u n‖) atTop (𝓝 (1 + ‖a‖ - r)) := by
      have hfu : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f a)) :=
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak f
      have hfyu : Tendsto (fun n ↦ f (y - u n)) atTop (𝓝 (f y - f a)) := by
        simpa only [map_sub] using tendsto_const_nhds.sub hfu
      have hsub : Tendsto (fun n ↦ f (y - u n) - ‖u n‖) atTop (𝓝 ((f y - f a) - r)) :=
        hfyu.sub hu_norm'
      have heq : (f y - f a) - r = 1 + ‖a‖ - r := by
        rw [← map_sub]
        exact congrArg (· - r) hfa
      rwa [heq] at hsub
    have hge : 1 + ‖a‖ - r ≤ h y :=
      le_of_tendsto_of_tendsto hf_lim (hy_lim 0) (Eventually.of_forall hlow)
    linarith

/-- One-point boundary witness for closed unit balls: on `PUnit`, the closed unit ball
`Metric.closedBall (0 : PUnit) 1` is weakly compact and `PUnit` has the Radon–Riesz property,
yet `Metric.closedBall (0 : PUnit) 1` fails the zero-free property. -/
theorem punit_closedBall_not_hasZeroFreeProperty :
    NormedSpace.HasKadecKlee ℝ PUnit ∧
      IsCompact (toWeakSpace ℝ PUnit '' Metric.closedBall (0 : PUnit) 1) ∧
      ¬ Metric.HasZeroFreeProperty (Metric.closedBall (0 : PUnit) 1) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · have himg : (toWeakSpace ℝ PUnit '' Metric.closedBall (0 : PUnit) 1) =
        {toWeakSpace ℝ PUnit PUnit.unit} := by
      ext w
      simp only [Set.mem_image, mem_closedBall_zero_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, _, rfl⟩
        rfl
      · rintro rfl
        exact ⟨PUnit.unit, by simp, rfl⟩
    rw [himg]
    exact isCompact_singleton
  · intro hzfp
    let o : Metric.closedBall (0 : PUnit) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    have h0_mem :
        (0 : Metric.closedBall (0 : PUnit) 1 → ℝ) ∈ Metric.MetricFunctionalSpace o := by
      have heq :
          (0 : Metric.closedBall (0 : PUnit) 1 → ℝ) = Metric.metricFunctional o o := by
        ext x
        have hxo : x = o := Subsingleton.elim x o
        simp [hxo]
      rw [heq]
      exact Metric.metricFunctional_mem_metricFunctionalSpace o o
    obtain ⟨x, hx⟩ := hzfp o (0 : Metric.closedBall (0 : PUnit) 1 → ℝ) h0_mem
    exact hx rfl

end RadonRiesz

/-! ### Definition 4.20 & Proposition 4.21 (Opial's property and unique minimizer property) -/

section OpialAndUMP

/-- A real normed space `E` has *Opial's property* if for every sequence `(a_n)` converging weakly
to `a` and every `x ≠ a`, `liminf (fun n ↦ ‖a n - a‖) atTop < liminf (fun n ↦ ‖a n - x‖) atTop`.
-/
def HasOpialProperty (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  NormedSpace.HasOpialShifted ℝ E

/-- Definitional unfolding of `HasOpialProperty`. -/
theorem hasOpialProperty_def (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    HasOpialProperty E = NormedSpace.HasOpialShifted ℝ E := rfl

/-- Characterization of `HasOpialProperty` via `NormedSpace.HasOpialShifted ℝ E`. -/
@[simp, grind =]
theorem hasOpialProperty_iff (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    HasOpialProperty E ↔ NormedSpace.HasOpialShifted ℝ E := Iff.rfl

/-- Equivalence between `HasOpialProperty E` and `NormedSpace.HasOpial ℝ E`. -/
theorem hasOpialProperty_iff_hasOpial
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    HasOpialProperty E ↔ NormedSpace.HasOpial ℝ E :=
  NormedSpace.hasOpial_iff_hasOpialShifted.symm

/-- Direct `liminf` characterization of `HasOpialProperty E`. -/
theorem hasOpialProperty_iff_liminf
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    HasOpialProperty E ↔
      ∀ ⦃a : ℕ → E⦄ ⦃x₀ x : E⦄,
        Tendsto (fun n ↦ toWeakSpace ℝ E (a n)) atTop (𝓝 (toWeakSpace ℝ E x₀)) →
        x ≠ x₀ →
        liminf (fun n ↦ ‖a n - x₀‖) atTop < liminf (fun n ↦ ‖a n - x‖) atTop :=
  NormedSpace.hasOpialShifted_iff

/-- If `E` is a real normed space with Opial's property (`NormedSpace.HasOpial ℝ E`) and
`X : Set E` is nonempty and weakly compact, then `X` has the unique minimizer property
(`Metric.HasUniqueMinimizerProperty X`). -/
theorem weaklyCompact_hasUniqueMinimizerProperty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace.HasOpial ℝ E] {X : Set E} (hne : X.Nonempty)
    (hcomp : IsCompact (toWeakSpace ℝ E '' X)) :
    Metric.HasUniqueMinimizerProperty X := by
  have : NormedSpace.HasOpialShifted ℝ E := NormedSpace.HasOpial.toHasOpialShifted
  obtain ⟨o₀, ho₀⟩ := hne
  let o : X := ⟨o₀, ho₀⟩
  have : Nonempty X := ⟨o⟩
  rw [Metric.hasUniqueMinimizerProperty_iff_exists_basepoint]
  refine ⟨o, fun h₀ hh₀ ↦ ?_⟩
  obtain ⟨h, hhX, hres⟩ := Metric.exists_mem_subsetMetricFunctionalSpace_restrict_eq ho₀ hh₀
  obtain ⟨a, haX, hseq⟩ :=
    exists_weak_clusterPt_seq_of_mem_subsetMetricFunctionalSpace hcomp o₀ hhX
  refine ⟨⟨a, haX⟩, fun x hx_ne ↦ ?_⟩
  have hx_val_ne : x.1 ≠ a := fun heq ↦ hx_ne (Subtype.ext heq)
  let C : ℕ → E := fun n ↦ if n % 2 = 0 then a else x.1
  obtain ⟨u, r, _, hu_weak, hu_norm, hC_lim⟩ := hseq C
  have ha_lim : Tendsto (fun n ↦ ‖u n - a‖) atTop (𝓝 (h a + r)) := by
    have h0 : Tendsto (fun n ↦ Metric.metricFunctional o₀ (u n) a) atTop (𝓝 (h a)) := by
      simpa [C] using hC_lim 0
    have hadd := h0.add hu_norm
    have hrew : (fun n ↦ Metric.metricFunctional o₀ (u n) a + ‖u n - o₀‖) =
        fun n ↦ ‖u n - a‖ := by
      ext n
      simp only [Metric.metricFunctional_apply, dist_eq_norm, norm_sub_rev]
      ring
    rwa [hrew] at hadd
  have hx_lim : Tendsto (fun n ↦ ‖u n - x.1‖) atTop (𝓝 (h x.1 + r)) := by
    have h1 : Tendsto (fun n ↦ Metric.metricFunctional o₀ (u n) x.1) atTop (𝓝 (h x.1)) := by
      simpa [C] using hC_lim 1
    have hadd := h1.add hu_norm
    have hrew : (fun n ↦ Metric.metricFunctional o₀ (u n) x.1 + ‖u n - o₀‖) =
        fun n ↦ ‖u n - x.1‖ := by
      ext n
      simp only [Metric.metricFunctional_apply, dist_eq_norm, norm_sub_rev]
      ring
    rwa [hrew] at hadd
  have hlt := NormedSpace.HasOpialShifted.liminf_sub_lt_liminf_sub hu_weak hx_val_ne
  rw [ha_lim.liminf_eq, hx_lim.liminf_eq] at hlt
  rw [← hres ⟨a, haX⟩, ← hres x]
  linarith

end OpialAndUMP

/-! ### Definition 4.22, Theorem 4.23, and Proposition 4.24 ($\Delta$-convergence) -/

section DeltaConvergence

/-- A sequence `a : ℕ → E` is *$\Delta$-convergent* to `xbar : E` if for every `x : E`,
`limsup (fun n ↦ ‖a n - xbar‖ - ‖a n - x‖) atTop ≤ 0`. -/
def DeltaConvergesTo {E : Type*} [SeminormedAddCommGroup E] (a : ℕ → E) (xbar : E) : Prop :=
  NormedSpace.DeltaConvergesToLimsup a xbar

/-- Definitional unfolding of `DeltaConvergesTo`. -/
theorem deltaConvergesTo_def {E : Type*} [SeminormedAddCommGroup E] (a : ℕ → E) (xbar : E) :
    DeltaConvergesTo a xbar = NormedSpace.DeltaConvergesToLimsup a xbar := rfl

/-- Characterization of `DeltaConvergesTo` via `NormedSpace.DeltaConvergesToLimsup`. -/
@[simp, grind =]
theorem deltaConvergesTo_iff {E : Type*} [SeminormedAddCommGroup E] (a : ℕ → E) (xbar : E) :
    DeltaConvergesTo a xbar ↔ NormedSpace.DeltaConvergesToLimsup a xbar := Iff.rfl

/-- In any real normed space with Opial's property, weak convergence implies $\Delta$-convergence
to the same limit. -/
theorem deltaConvergesTo_of_tendsto_weak
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.HasOpial ℝ E]
    {a : ℕ → E} {xbar : E}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ E (a n)) atTop (𝓝 (toWeakSpace ℝ E xbar))) :
    DeltaConvergesTo a xbar := by
  have : NormedSpace.HasOpialShifted ℝ E := NormedSpace.HasOpial.toHasOpialShifted
  rw [deltaConvergesTo_iff, NormedSpace.deltaConvergesToLimsup_iff]
  intro x
  rcases eq_or_ne x xbar with rfl | hx_ne
  · simp [limsup_const]
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hweak.isBounded_range_of_toWeakSpace
    have hbu_diff : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ ‖a n - xbar‖ - ‖a n - x‖) := by
      refine ⟨‖xbar - x‖, eventually_map.2 (Eventually.of_forall fun n ↦ ?_)⟩
      calc ‖a n - xbar‖ - ‖a n - x‖
          ≤ ‖(a n - xbar) - (a n - x)‖ := norm_sub_norm_le _ _
        _ = ‖x - xbar‖ := by rw [sub_sub_sub_cancel_left]
        _ = ‖xbar - x‖ := norm_sub_rev _ _
    have hcu_diff : atTop.IsCoboundedUnder (· ≤ ·) (fun n ↦ ‖a n - xbar‖ - ‖a n - x‖) := by
      refine ⟨-‖xbar - x‖, fun b hb ↦ ?_⟩
      rw [eventually_map] at hb
      obtain ⟨n, hn⟩ := hb.exists
      have h1 : ‖a n - x‖ - ‖a n - xbar‖ ≤ ‖xbar - x‖ := by
        calc ‖a n - x‖ - ‖a n - xbar‖
            ≤ ‖(a n - x) - (a n - xbar)‖ := norm_sub_norm_le _ _
          _ = ‖xbar - x‖ := by rw [sub_sub_sub_cancel_left]
      linarith
    set L : ℝ := limsup (fun n ↦ ‖a n - xbar‖ - ‖a n - x‖) atTop
    obtain ⟨u, hu_lim, hu_top⟩ := exists_seq_tendsto_limsup hcu_diff hbu_diff
    obtain ⟨φ, hφ_mono, hφ_comp⟩ := strictMono_subseq_of_tendsto_atTop hu_top
    have hL_lim : Tendsto (fun k ↦ ‖a (u (φ k)) - xbar‖ - ‖a (u (φ k)) - x‖) atTop (𝓝 L) :=
      hu_lim.comp hφ_mono.tendsto_atTop
    have hmem₁ : ∀ k : ℕ, ‖a (u (φ k)) - xbar‖ ∈ Icc (0 : ℝ) (max M 0 + ‖xbar‖) := fun k ↦
      ⟨norm_nonneg _, (norm_sub_le _ _).trans
        (add_le_add ((hM _ (mem_range_self _)).trans (le_max_left M 0)) le_rfl)⟩
    obtain ⟨L₁, -, ψ₁, hψ₁, hL₁⟩ := isCompact_Icc.isSeqCompact hmem₁
    have hmem₂ : ∀ j : ℕ, ‖a (u (φ (ψ₁ j))) - x‖ ∈ Icc (0 : ℝ) (max M 0 + ‖x‖) := fun j ↦
      ⟨norm_nonneg _, (norm_sub_le _ _).trans
        (add_le_add ((hM _ (mem_range_self _)).trans (le_max_left M 0)) le_rfl)⟩
    obtain ⟨L₂, -, ψ₂, hψ₂, hL₂⟩ := isCompact_Icc.isSeqCompact hmem₂
    let σ : ℕ → ℕ := fun j ↦ u (φ (ψ₁ (ψ₂ j)))
    have hσ_mono : StrictMono σ := (hφ_comp.comp hψ₁).comp hψ₂
    have hL₁' : Tendsto (fun j ↦ ‖a (σ j) - xbar‖) atTop (𝓝 L₁) :=
      hL₁.comp hψ₂.tendsto_atTop
    have hL₂' : Tendsto (fun j ↦ ‖a (σ j) - x‖) atTop (𝓝 L₂) := hL₂
    have hL_eq : L = L₁ - L₂ :=
      tendsto_nhds_unique (hL_lim.comp (StrictMono.comp hψ₁ hψ₂).tendsto_atTop) (hL₁'.sub hL₂')
    have hweak_σ : Tendsto (fun j ↦ toWeakSpace ℝ E (a (σ j))) atTop
        (𝓝 (toWeakSpace ℝ E xbar)) := hweak.comp hσ_mono.tendsto_atTop
    have hlt := NormedSpace.HasOpialShifted.liminf_sub_lt_liminf_sub hweak_σ hx_ne
    rw [hL₁'.liminf_eq, hL₂'.liminf_eq] at hlt
    linarith

/-- On a real Banach space `E` that has Opial's property and is both uniformly smooth and
uniformly convex, $\Delta$-convergence and weak convergence coincide for every bounded sequence
`a : ℕ → E`. -/
theorem deltaConvergesTo_iff_tendsto_weak_of_opial_uniformlySmooth_uniformlyConvex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedSpace.HasOpial ℝ E] [NormedSpace.IsUniformlySmooth E] [UniformConvexSpace E]
    {a : ℕ → E} (hbdd : Bornology.IsBounded (Set.range a)) (xbar : E) :
    DeltaConvergesTo a xbar ↔
      Tendsto (fun n ↦ toWeakSpace ℝ E (a n)) atTop (𝓝 (toWeakSpace ℝ E xbar)) := by
  refine ⟨fun hdelta ↦ ?_, deltaConvergesTo_of_tendsto_weak⟩
  have href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
    NormedSpace.surjective_inclusionInDoubleDual_of_isUniformlySmooth
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hbdd
  let K : Set E := Metric.closedBall (0 : E) (max C 0)
  have hK_comp : IsCompact (toWeakSpace ℝ E '' K) :=
    TauCeti.isCompact_toWeakSpace_closedBall href 0 (max C 0)
  have hK_seq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hK_comp
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ks, hks, hns_mono⟩ := strictMono_subseq_of_tendsto_atTop hns
  let φ : ℕ → ℕ := ns ∘ ks
  have hφ : StrictMono φ := hns_mono
  have hmem : ∀ k : ℕ, toWeakSpace ℝ E (a (φ k)) ∈ toWeakSpace ℝ E '' K := fun k ↦
    mem_image_of_mem _ (mem_closedBall_zero_iff.mpr ((hC _ (mem_range_self _)).trans
      (le_max_left C 0)))
  obtain ⟨_, ⟨y, -, rfl⟩, ms, hms, hlim⟩ := hK_seq hmem
  let ψ : ℕ → ℕ := φ ∘ ms
  have hψ : StrictMono ψ := hφ.comp hms
  have hbdd_ψ : Bornology.IsBounded (Set.range (a ∘ ψ)) :=
    hbdd.subset (range_comp_subset_range ψ a)
  have hy_delta : NormedSpace.DeltaConvergesToLimsup (a ∘ ψ) y :=
    (deltaConvergesTo_iff (a ∘ ψ) y).mp (deltaConvergesTo_of_tendsto_weak hlim)
  have hxbar_delta : NormedSpace.DeltaConvergesToLimsup (a ∘ ψ) xbar :=
    ((deltaConvergesTo_iff a xbar).mp hdelta).subseq hψ
  have hy_metric : Metric.DeltaConvergesTo Set.univ (a ∘ ψ) y :=
    (NormedSpace.deltaConvergesToLimsup_iff_metricDeltaConvergesTo hbdd_ψ y).mp hy_delta
  have hxbar_metric : Metric.DeltaConvergesTo Set.univ (a ∘ ψ) xbar :=
    (NormedSpace.deltaConvergesToLimsup_iff_metricDeltaConvergesTo hbdd_ψ xbar).mp hxbar_delta
  have heq : y = xbar := hy_metric.unique hxbar_metric
  subst heq
  exact ⟨ks ∘ ms, hlim⟩

private lemma tendsto_metricFunctional_lp_two_single_zero
    (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Tendsto (fun n : ℕ ↦
      Metric.metricFunctional (0 : lp (fun _ : ℕ ↦ ℝ) 2)
        ((n : ℝ) • lp.single 2 n (1 : ℝ)) x) atTop (𝓝 0) := by
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  let a : ℕ → E := fun n ↦ (n : ℝ) • lp.single 2 n (1 : ℝ)
  change Tendsto (fun n : ℕ ↦ Metric.metricFunctional (0 : E) (a n) x) atTop (𝓝 0)
  have ha_norm : ∀ n : ℕ, ‖a n‖ = (n : ℝ) := fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n),
      lp.norm_single (p := 2) (by norm_num), norm_one, mul_one]
  have hinner_summ :
      Summable (fun n : ℕ ↦ ‖⟪x, lp.single 2 n (1 : ℝ)⟫_ℝ‖ ^ (2 : ℝ)) := by
    let g : StrongDual ℝ E := innerSL ℝ x
    refine summable_of_sum_le (c := ‖g‖ ^ (2 : ℝ)) (fun _ ↦ by positivity) (fun s ↦ ?_)
    simpa [g] using g.sum_norm_lp_single_rpow_le (p := 2) (q := 2) (by simp) s
  have hinner0 : Tendsto (fun n : ℕ ↦ ⟪x, lp.single 2 n (1 : ℝ)⟫_ℝ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hinner_summ.tendsto_atTop_zero
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n ↦ ?_
    rw [Function.comp_apply, Real.rpow_two, Real.sqrt_sq (norm_nonneg _)]
  refine squeeze_zero_norm'
    (a := fun n : ℕ ↦ ‖x‖ ^ 2 / (n : ℝ) + 2 * ‖⟪x, lp.single 2 n (1 : ℝ)⟫_ℝ‖) ?_ ?_
  · obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
      ((le_max_right N 1).trans hn))
    have hnx : ‖x‖ < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hn))
    have htri : (n : ℝ) - ‖x‖ ≤ ‖x - a n‖ := by
      have h1 := norm_sub_norm_le (a n) x
      rw [ha_norm n, norm_sub_rev] at h1
      exact h1
    have hden_pos : 0 < ‖x - a n‖ + (n : ℝ) := by linarith
    have hsq : ‖x - a n‖ ^ 2 - (n : ℝ) ^ 2 =
        ‖x‖ ^ 2 - 2 * (n : ℝ) * ⟪x, lp.single 2 n (1 : ℝ)⟫_ℝ := by
      rw [@norm_sub_sq ℝ E _ _ _ x (a n), ha_norm n, RCLike.re_to_real]
      have hin : ⟪x, a n⟫_ℝ = (n : ℝ) * ⟪x, lp.single 2 n (1 : ℝ)⟫_ℝ := by
        simp [a, inner_smul_right]
      linarith
    have hdiff_eq : ‖x - a n‖ - (n : ℝ) =
        (‖x‖ ^ 2 - 2 * (n : ℝ) * ⟪x, lp.single 2 n (1 : ℝ)⟫_ℝ) /
          (‖x - a n‖ + (n : ℝ)) := by
      rw [eq_div_iff hden_pos.ne']
      nlinarith [sq_nonneg ‖x - a n‖, sq_nonneg (n : ℝ)]
    simp only [Metric.metricFunctional_apply, dist_eq_norm, zero_sub, norm_neg, ha_norm n,
      Real.norm_eq_abs, hdiff_eq, abs_div, abs_of_pos hden_pos]
    have hnum : |‖x‖ ^ 2 - 2 * (n : ℝ) * ⟪x, lp.single 2 n (1 : ℝ)⟫_ℝ| ≤
        ‖x‖ ^ 2 + 2 * (n : ℝ) * |⟪x, lp.single 2 n (1 : ℝ)⟫_ℝ| := by
      have h1 := abs_sub (‖x‖ ^ 2) (2 * (n : ℝ) * ⟪x, lp.single 2 n (1 : ℝ)⟫_ℝ)
      rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hn_pos,
        abs_of_nonneg (sq_nonneg ‖x‖)] at h1
      linarith
    have hdiv_le :
        (‖x‖ ^ 2 + 2 * (n : ℝ) * |⟪x, lp.single 2 n (1 : ℝ)⟫_ℝ|) / (‖x - a n‖ + (n : ℝ)) ≤
          (‖x‖ ^ 2 + 2 * (n : ℝ) * |⟪x, lp.single 2 n (1 : ℝ)⟫_ℝ|) / (n : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hn_pos (by linarith [norm_nonneg (x - a n)])
    have hsplit :
        (‖x‖ ^ 2 + 2 * (n : ℝ) * |⟪x, lp.single 2 n (1 : ℝ)⟫_ℝ|) / (n : ℝ) =
          ‖x‖ ^ 2 / (n : ℝ) + 2 * ‖⟪x, lp.single 2 n (1 : ℝ)⟫_ℝ‖ := by
      rw [Real.norm_eq_abs]
      field_simp [hn_pos.ne']
    exact (div_le_div_of_nonneg_right hnum hden_pos.le).trans (hdiv_le.trans_eq hsplit)
  · have h1 : Tendsto (fun n : ℕ ↦ ‖x‖ ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ 2 * ‖⟪x, lp.single 2 n (1 : ℝ)⟫_ℝ‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hinner0.norm
    simpa using h1.add h2

/-- Witness showing that boundedness of the sequence is necessary for the limsup formulation
`DeltaConvergesTo` to imply weak convergence: in `lp (fun _ : ℕ ↦ ℝ) 2`, the unbounded sequence
`a n = (n : ℝ) • lp.single 2 n 1` satisfies `DeltaConvergesTo a 0` yet is not bounded. -/
theorem not_tendsto_weak_of_deltaConvergesTo_unbounded :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let a : ℕ → E := fun n ↦ (n : ℝ) • lp.single 2 n (1 : ℝ)
    DeltaConvergesTo a 0 ∧
      ¬ Bornology.IsBounded (Set.range a) ∧
      ¬ Tendsto (fun n ↦ toWeakSpace ℝ E (a n)) atTop (𝓝 (toWeakSpace ℝ E 0)) := by
  intro E a
  have ha_norm : ∀ n : ℕ, ‖a n‖ = (n : ℝ) := fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n),
      lp.norm_single (p := 2) (by norm_num), norm_one, mul_one]
  have hdelta : DeltaConvergesTo a 0 := by
    rw [deltaConvergesTo_iff, NormedSpace.deltaConvergesToLimsup_iff]
    intro x
    have hlim0 : Tendsto (fun n : ℕ ↦ ‖a n - 0‖ - ‖a n - x‖) atTop (𝓝 0) := by
      have h0 := (tendsto_metricFunctional_lp_two_single_zero x).neg
      rw [neg_zero] at h0
      refine h0.congr fun n ↦ ?_
      simp only [Metric.metricFunctional_apply, dist_eq_norm, zero_sub, norm_neg, norm_sub_rev]
      ring
    rw [hlim0.limsup_eq]
  have hunbdd : ¬ Bornology.IsBounded (Set.range a) := by
    intro hbdd
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hbdd
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have hle := hC (a n) (mem_range_self n)
    rw [ha_norm n] at hle
    linarith
  exact ⟨hdelta, hunbdd, fun hweak ↦ hunbdd hweak.isBounded_range_of_toWeakSpace⟩

/-- Lim's compactness theorem for $\Delta$-convergence: in a uniformly convex real Banach space
`E`, every bounded sequence `a : ℕ → E` admits a strictly increasing subsequence `φ : ℕ → ℕ` and
a vector `xbar : E` such that `DeltaConvergesTo (a ∘ φ) xbar`. -/
theorem uniformlyConvex_exists_subseq_deltaConvergesTo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] [CompleteSpace E]
    {a : ℕ → E} (hbdd : Bornology.IsBounded (Set.range a)) :
    ∃ (φ : ℕ → ℕ) (xbar : E), StrictMono φ ∧ DeltaConvergesTo (a ∘ φ) xbar :=
  NormedSpace.exists_subseq_deltaConvergesToLimsup_of_isBounded hbdd

/-- Let `X` be a bounded subset of a uniformly convex real Banach space `E`. If `a : ℕ → E` is a
sequence in `X` such that `Metric.metricFunctional 0 (a n) → h` pointwise, then there exists a
unique `z : E` such that `∀ x : E, h z ≤ h x`. -/
theorem uniformlyConvex_existsUnique_minimizer_of_seq_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] [CompleteSpace E]
    {X : Set E} (hX : Bornology.IsBounded X)
    {a : ℕ → E} (ha : ∀ n, a n ∈ X)
    {h : E → ℝ} (hlim : Tendsto (fun n ↦ Metric.metricFunctional 0 (a n)) atTop (𝓝 h)) :
    ∃! z : E, ∀ x : E, h z ≤ h x := by
  have hbdd_a : Bornology.IsBounded (Set.range a) :=
    hX.subset (Set.range_subset_iff.mpr ha)
  obtain ⟨φ, z, hφ, hdelta⟩ := uniformlyConvex_exists_subseq_deltaConvergesTo hbdd_a
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hX
  have hmem : ∀ k : ℕ, ‖a (φ k)‖ ∈ Icc (0 : ℝ) (max M 0) := fun k ↦
    ⟨norm_nonneg _, (hM _ (ha (φ k))).trans (le_max_left M 0)⟩
  obtain ⟨r, -, ψ, hψ, hr_lim⟩ := isCompact_Icc.isSeqCompact hmem
  let σ : ℕ → ℕ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  have hdelta_σ : NormedSpace.DeltaConvergesToLimsup (a ∘ σ) z :=
    ((deltaConvergesTo_iff (a ∘ φ) z).mp hdelta).subseq hψ
  have hnorm_diff_lim : ∀ x : E, Tendsto (fun j ↦ ‖x - a (σ j)‖) atTop (𝓝 (h x + r)) := fun x ↦ by
    have hx_lim : Tendsto (fun j ↦ Metric.metricFunctional 0 (a (σ j)) x) atTop (𝓝 (h x)) :=
      ((continuous_apply x).continuousAt.tendsto.comp hlim).comp hσ.tendsto_atTop
    have hadd : Tendsto (fun j ↦ Metric.metricFunctional 0 (a (σ j)) x + ‖a (σ j)‖) atTop
        (𝓝 (h x + r)) := hx_lim.add hr_lim
    have hrew : (fun j ↦ Metric.metricFunctional 0 (a (σ j)) x + ‖a (σ j)‖) =
        fun j ↦ ‖x - a (σ j)‖ := by
      ext j
      simp only [Metric.metricFunctional_apply, dist_eq_norm, zero_sub, norm_neg]
      ring
    rwa [hrew] at hadd
  have hz_min : ∀ x : E, h z ≤ h x := by
    intro x
    have hdiff_lim : Tendsto (fun j ↦ ‖(a ∘ σ) j - z‖ - ‖(a ∘ σ) j - x‖) atTop
        (𝓝 ((h z + r) - (h x + r))) := by
      have h1 : Tendsto (fun j ↦ ‖(a ∘ σ) j - z‖) atTop (𝓝 (h z + r)) := by
        simpa only [Function.comp_apply, norm_sub_rev] using hnorm_diff_lim z
      have h2 : Tendsto (fun j ↦ ‖(a ∘ σ) j - x‖) atTop (𝓝 (h x + r)) := by
        simpa only [Function.comp_apply, norm_sub_rev] using hnorm_diff_lim x
      exact h1.sub h2
    have hle := (NormedSpace.deltaConvergesToLimsup_iff.mp hdelta_σ) x
    rw [hdiff_lim.limsup_eq] at hle
    linarith
  refine ⟨z, hz_min, fun w hw_min ↦ ?_⟩
  have hwz_eq : h w = h z := le_antisymm (hw_min z) (hz_min w)
  let m : E := (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • w
  have hm_le : h m ≤ h z := by
    have hpw : ∀ j : ℕ, ‖m - a (σ j)‖ ≤ (1 / 2 : ℝ) * ‖z - a (σ j)‖ +
        (1 / 2 : ℝ) * ‖w - a (σ j)‖ := fun j ↦ by
      have hrew : m - a (σ j) =
          (1 / 2 : ℝ) • (z - a (σ j)) + (1 / 2 : ℝ) • (w - a (σ j)) := by
        dsimp [m]
        rw [smul_sub, smul_sub, ← add_sub_add_comm]
        congr 1
        rw [← add_smul]
        norm_num
      rw [hrew]
      exact (norm_add_le _ _).trans (add_le_add
        (by rw [norm_smul_of_nonneg (by positivity)])
        (by rw [norm_smul_of_nonneg (by positivity)]))
    have hrhs_lim :
        Tendsto (fun j ↦ (1 / 2 : ℝ) * ‖z - a (σ j)‖ + (1 / 2 : ℝ) * ‖w - a (σ j)‖) atTop
          (𝓝 ((1 / 2 : ℝ) * (h z + r) + (1 / 2 : ℝ) * (h w + r))) :=
      ((tendsto_const_nhds.mul (hnorm_diff_lim z)).add
        (tendsto_const_nhds.mul (hnorm_diff_lim w)))
    have hle_sum := le_of_tendsto_of_tendsto (hnorm_diff_lim m) hrhs_lim
      (Eventually.of_forall hpw)
    linarith
  have hm_eq : h m = h z := le_antisymm hm_le (hz_min m)
  let g : ℝ := h z + r
  have hg_nonneg : 0 ≤ g :=
    ge_of_tendsto (hnorm_diff_lim z) (Eventually.of_forall fun j ↦ norm_nonneg _)
  let s : ℕ → E := fun j ↦ z - a (σ j)
  let t : ℕ → E := fun j ↦ w - a (σ j)
  have hs_lim : Tendsto (fun j ↦ ‖s j‖) atTop (𝓝 g) := hnorm_diff_lim z
  have ht_lim : Tendsto (fun j ↦ ‖t j‖) atTop (𝓝 g) := by
    simpa only [hwz_eq] using hnorm_diff_lim w
  have hmid_lim : Tendsto (fun j ↦ ‖(1 / 2 : ℝ) • s j + (1 - 1 / 2 : ℝ) • t j‖) atTop
      (𝓝 g) := by
    have hrew : (fun j ↦ ‖(1 / 2 : ℝ) • s j + (1 - 1 / 2 : ℝ) • t j‖) =
        fun j ↦ ‖m - a (σ j)‖ := by
      ext j
      congr 1
      dsimp [s, t, m]
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, smul_sub, smul_sub, ← add_sub_add_comm]
      congr 1
      rw [← add_smul]
      norm_num
    rw [hrew]
    simpa only [hm_eq] using hnorm_diff_lim m
  have hsub0 := tendsto_norm_sub_zero_of_uniformConvexSpace
    (q := fun _ ↦ (1 / 2 : ℝ)) (p := 1 / 2) (r := 1 / 2)
    (by norm_num) (by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    hs_lim.isBoundedUnder_le ht_lim.isBoundedUnder_le hg_nonneg
    hs_lim.limsup_eq.le ht_lim.limsup_eq.le hmid_lim
  have hconst : (fun j : ℕ ↦ ‖s j - t j‖) = fun _ ↦ ‖z - w‖ := by
    ext j
    simp [s, t]
  rw [hconst] at hsub0
  have hzw0 : ‖z - w‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hsub0
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzw0)).symm

end DeltaConvergence

/-! ### Joint intended-domain non-vacuity witnesses -/

section Witnesses

private lemma lp_two_not_hasZeroFreeProperty :
    ¬ Metric.HasZeroFreeProperty (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hzfp
  let a : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ (n : ℝ) • lp.single 2 n (1 : ℝ)
  have hlim : Tendsto (fun n : ℕ ↦ Metric.metricFunctional (0 : lp (fun _ : ℕ ↦ ℝ) 2) (a n))
      atTop (𝓝 (0 : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ)) := by
    rw [tendsto_pi_nhds]
    intro x
    simpa only [a, Pi.zero_apply] using tendsto_metricFunctional_lp_two_single_zero x
  have h0_mem : (0 : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) ∈
      Metric.MetricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) 2) :=
    (Metric.isClosed_metricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) 2)).mem_of_tendsto hlim
      (Eventually.of_forall fun n ↦
        Metric.metricFunctional_mem_metricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) 2) (a n))
  obtain ⟨x, hx⟩ := hzfp (0 : lp (fun _ : ℕ ↦ ℝ) 2) (0 : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) h0_mem
  exact hx rfl

/-- **Joint intended-domain witness on `ℓ²(ℕ; ℝ)`**: on the infinite-dimensional separable real
Hilbert space `E = lp (fun _ : ℕ ↦ ℝ) 2` and its closed unit ball `X = Metric.closedBall (0 : E) 1`,
`E` satisfies Opial's property, the Radon–Riesz property, uniform smoothness, uniform convexity,
completeness, nontriviality, and infinite dimensionality; the ambient space `E` itself fails the
zero-free property (`¬ Metric.HasZeroFreeProperty E`), while the closed unit ball `X` is nonempty,
convex, bounded, weakly compact, and satisfies both `Metric.HasUniqueMinimizerProperty X` and
`Metric.HasZeroFreeProperty X`. -/
theorem lp_two_joint_intended_witness :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let X : Set E := Metric.closedBall (0 : E) 1
    NormedSpace.HasOpial ℝ E ∧
      HasRadonRieszProperty E ∧
      NormedSpace.IsUniformlySmooth E ∧
      UniformConvexSpace E ∧
      CompleteSpace E ∧
      Nontrivial E ∧
      ¬ FiniteDimensional ℝ E ∧
      ¬ Metric.HasZeroFreeProperty E ∧
      X.Nonempty ∧
      Convex ℝ X ∧
      Bornology.IsBounded X ∧
      IsCompact (toWeakSpace ℝ E '' X) ∧
      Metric.HasUniqueMinimizerProperty X ∧
      Metric.HasZeroFreeProperty X := by
  have hopial : NormedSpace.HasOpial ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := inferInstance
  have hkk : NormedSpace.HasKadecKlee ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := inferInstance
  have hus : NormedSpace.IsUniformlySmooth (lp (fun _ : ℕ ↦ ℝ) 2) := inferInstance
  have huc : UniformConvexSpace (lp (fun _ : ℕ ↦ ℝ) 2) := inferInstance
  have hcompE : CompleteSpace (lp (fun _ : ℕ ↦ ℝ) 2) := inferInstance
  have href :
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    NormedSpace.surjective_inclusionInDoubleDual_of_isUniformlySmooth
  have hcomp : IsCompact
      (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) '' Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :=
    TauCeti.isCompact_toWeakSpace_closedBall href 0 1
  have hne : (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1).Nonempty :=
    ⟨0, mem_closedBall_self zero_le_one⟩
  have hnontriv : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) :=
    ⟨⟨0, lp.single 2 0 (1 : ℝ), fun h ↦ by
      have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) h
      simp at h0⟩⟩
  exact ⟨hopial, hkk, hus, huc, hcompE, hnontriv, NormedSpace.not_finiteDimensional_lp_two_nat,
    lp_two_not_hasZeroFreeProperty, hne, convex_closedBall 0 1, Metric.isBounded_closedBall, hcomp,
    weaklyCompact_hasUniqueMinimizerProperty hne hcomp,
    radonRiesz_weaklyCompact_closedBall_hasZeroFreeProperty hcomp⟩

/-- **Infinite-dimensional ambient zero-free witness on `ℓ¹(ℕ; ℝ)`**: the infinite-dimensional
Banach space `E₁ = lp (fun _ : ℕ ↦ ℝ) 1` satisfies Opial's property, the Radon–Riesz property,
and the global zero-free property `Metric.HasZeroFreeProperty E₁`. -/
theorem lp_one_hasZeroFreeProperty_witness :
    let E₁ := lp (fun _ : ℕ ↦ ℝ) 1
    ¬ FiniteDimensional ℝ E₁ ∧
      NormedSpace.HasOpial ℝ E₁ ∧
      HasRadonRieszProperty E₁ ∧
      Metric.HasZeroFreeProperty E₁ := by
  have hkk : NormedSpace.HasKadecKlee ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := inferInstance
  have hlin : LinearIndependent ℝ (fun n : ℕ ↦ lp.single 1 n (1 : ℝ)) := by
    rw [linearIndependent_iff]
    intro l hl
    ext n
    have hval := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 1 ↦ f n) hl
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, lp.coeFn_sum, Finset.sum_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, lp.coeFn_zero,
      Pi.zero_apply] at hval
    rw [Finset.sum_eq_single n] at hval
    · by_cases hn : n ∈ l.support
      · simpa using hval
      · exact Finsupp.notMem_support_iff.mp hn
    · intro c _ hcn
      simp [Pi.single_eq_of_ne hcn.symm]
    · intro hn
      simp [Finsupp.notMem_support_iff.mp hn]
  have hnot_fin : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := fun _ ↦
    Module.Finite.not_linearIndependent_of_infinite _ hlin
  have hopial : NormedSpace.HasOpial ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := by
    rw [NormedSpace.hasOpial_iff]
    intro u y hu hy
    have hu_norm : Tendsto u atTop (𝓝 0) := lp.tendsto_of_tendsto_toWeakSpace_one hu
    have h0 : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) := by
      simpa using hu_norm.norm
    have hy_lim : Tendsto (fun n ↦ ‖u n + y‖) atTop (𝓝 ‖y‖) := by
      simpa using (hu_norm.add tendsto_const_nhds).norm
    rw [h0.liminf_eq, hy_lim.liminf_eq]
    exact norm_pos_iff.mpr hy
  exact ⟨hnot_fin, hopial, hkk, lp.hasZeroFreeProperty_one⟩

end Witnesses

end Papers.arxiv_2407_04234
