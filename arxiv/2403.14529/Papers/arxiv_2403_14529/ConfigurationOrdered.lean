module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Slapar, "Polynomial convexity with
   degree bounds", arXiv:2403.14529, https://arxiv.org/abs/2403.14529. Original paper copyright
   (c) 2024 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Papers.arxiv_2403_14529.ConfigurationMap
public import Papers.arxiv_2403_14529.PointsTriangles

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Section 3 (Part 6B): Continuity of the Extra Hull Point and Submanifold Structure of
  $S_{\mathrm{ord}}$

Formalization of the ordered non-$n$-convex locus $S_{\mathrm{ord}} \subseteq \mathbb{C}^{n+1}$
in Section 3 of Marko Slapar, *"Polynomial convexity with degree bounds"* (`arXiv:2403.14529v1`,
lines 496–513):
* **Unique extra hull point (`main.tex:498`)**: `nonConvexOrderedSet n`, `extraHullPt n Z`,
  and `continuousOn_extraHullPt`, showing $Z \mapsto w_Z$ is continuous on $S_{\mathrm{ord}}$ for
  $n > 1$ by ruling out accumulation onto vertices $Z_i$.
* **Embedded submanifold $S_{\mathrm{ord}}$ (`main.tex:498–513`)**:
  `isEmbeddedSubmanifold_nonConvexOrderedSet`, constructing local slice charts from
  `normalizedRatMap` to show that $S_{\mathrm{ord}}$ is a $C^\infty$ embedded submanifold of
  $\mathbb{C}^{n+1}$ of real dimension $n + 4$.

## Source correspondence

In `main.tex` (Section 3, `arXiv:2403.14529v1`):
* Continuity of $w_Z$ (`main.tex:498`):
  `Papers.arxiv_2403_14529.nonConvexOrderedSet`,
  `Papers.arxiv_2403_14529.extraHullPt`,
  `Papers.arxiv_2403_14529.continuousOn_extraHullPt`.
* Embedded submanifold structure on $S_{\mathrm{ord}}$ (`main.tex:496–513`, repaired):
  `Papers.arxiv_2403_14529.isEmbeddedSubmanifold_nonConvexOrderedSet`.

## Formalization Notes

None beyond the openness/closedness errors at `main.tex:496–497` (refuted in
`Papers/arxiv_2403_14529/ConfigurationCounterexamples.lean`) and the rational-map typos isolated in
`Papers/arxiv_2403_14529/ConfigurationMap.lean`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_14529

open Complex Manifold Set Topology
open scoped Manifold Real

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Section 3.10C: Continuity of the Extra Hull Point and Slice Charts for $S_{\mathrm{ord}}$ -/

/-- The ordered non-$n$-convex locus $S_{\mathrm{ord}} \subseteq \mathbb{C}^{n+1}$ of
injective $(n + 1)$-tuples failing $n$-polynomial convexity (`main.tex:498`). -/
@[expose] def nonConvexOrderedSet (n : ℕ) : Set (Fin (n + 1) → ℂ) :=
  {Z : Fin (n + 1) → ℂ |
    Function.Injective Z ∧ ¬ IsPolynomiallyConvexDeg₁ (n : ℕ∞) (Set.range Z)}

theorem nonConvexOrderedSet_def (n : ℕ) :
    nonConvexOrderedSet n =
      {Z : Fin (n + 1) → ℂ |
        Function.Injective Z ∧ ¬ IsPolynomiallyConvexDeg₁ (n : ℕ∞) (Set.range Z)} :=
  rfl

@[simp]
theorem mem_nonConvexOrderedSet_iff {n : ℕ} {Z : Fin (n + 1) → ℂ} :
    Z ∈ nonConvexOrderedSet n ↔
      Function.Injective Z ∧ ¬ IsPolynomiallyConvexDeg₁ (n : ℕ∞) (Set.range Z) :=
  Iff.rfl

/-- For `Z ∈ nonConvexOrderedSet n` ($n > 1$), `extraHullPt n Z` is the unique point $w_Z \in
\mathcal{P}_n(\mathrm{range}\,Z) \setminus \mathrm{range}\,Z$ (`main.tex:498`). -/
noncomputable def extraHullPt (n : ℕ) (Z : Fin (n + 1) → ℂ) : ℂ := by
  classical
  exact if h : Z ∈ nonConvexOrderedSet n then Classical.choose (Set.not_subset.mp h.2) else 0

theorem extraHullPt_mem {n : ℕ} {Z : Fin (n + 1) → ℂ} (hZ : Z ∈ nonConvexOrderedSet n) :
    extraHullPt n Z ∈ polyHullDeg₁ (n : ℕ∞) (Set.range Z) := by
  rw [extraHullPt]; split_ifs
  exact (Classical.choose_spec (Set.not_subset.mp hZ.2)).1

theorem extraHullPt_notMem {n : ℕ} {Z : Fin (n + 1) → ℂ} (hZ : Z ∈ nonConvexOrderedSet n) :
    extraHullPt n Z ∉ Set.range Z := by
  rw [extraHullPt]; split_ifs
  exact (Classical.choose_spec (Set.not_subset.mp hZ.2)).2

theorem extraHullPt_eq_of_mem {n : ℕ} (hn : 1 < n) {Z : Fin (n + 1) → ℂ}
    (hZ : Z ∈ nonConvexOrderedSet n) {w : ℂ}
    (hw_hull : w ∈ polyHullDeg₁ (n : ℕ∞) (Set.range Z)) (hw_not : w ∉ Set.range Z) :
    extraHullPt n Z = w :=
  subsingleton_polyHullDeg₁_sdiff_range hn hZ.1 ⟨extraHullPt_mem hZ, extraHullPt_notMem hZ⟩
    ⟨hw_hull, hw_not⟩

theorem not_collinear_of_mem_nonConvexOrderedSet {n : ℕ} (hn : 1 < n) {Z : Fin (n + 1) → ℂ}
    (hZ : Z ∈ nonConvexOrderedSet n) : ¬ Collinear ℝ (Set.range Z) := fun hcol ↦
  hZ.2 (isPolynomiallyConvexDeg₁_of_collinear (by omega : 2 ≤ n) (Set.finite_range Z) hcol)

private lemma mem_convexHull_of_mem_polyHullDeg₁ {n : ℕ} (hn : 1 ≤ n) {K : Set ℂ}
    (hK : IsCompact K) {w : ℂ} (hw : w ∈ polyHullDeg₁ (n : ℕ∞) K) : w ∈ convexHull ℝ K := by
  rw [← polyHullDeg₁_one_eq_convexHull hK]
  exact polyHullDeg₁_anti (Nat.cast_le.mpr hn) K hw

private lemma no_boundary_accumulation_of_mem_nonConvexOrderedSet {n : ℕ} (hn : 1 < n)
    {Z : Fin (n + 1) → ℂ} (hZ : Z ∈ nonConvexOrderedSet n) (i₀ k₀ : Fin (n + 1))
    (hk₀ : k₀ ≠ i₀) :
    ¬ ∀ j : Fin (n + 1), j ≠ i₀ →
      (nodalProd Z (Z i₀) j / nodalProd Z (Z i₀) k₀).im = 0 ∧
      0 < (nodalProd Z (Z i₀) j / nodalProd Z (Z i₀) k₀).re := by
  intro hpos
  let w₀ := extraHullPt n Z
  have hw_hull : w₀ ∈ polyHullDeg₁ (n : ℕ∞) (Set.range Z) := extraHullPt_mem hZ
  have hw_not : w₀ ∉ Set.range Z := extraHullPt_notMem hZ
  have hray₀ := (mem_polyHullDeg₁_range_iff_sameRay hZ.1 hw_not).mp hw_hull
  let u : ℂ := (Z k₀ - Z i₀) / (Z k₀ - w₀)
  have hzw_ne : ∀ j : Fin (n + 1), Z j - w₀ ≠ 0 := fun j h ↦ hw_not ⟨j, sub_eq_zero.mp h⟩
  have hratio_pos : ∀ j : Fin (n + 1), j ≠ i₀ →
      ∃ t > (0 : ℝ), (Z j - Z i₀) / (Z j - w₀) = (t : ℂ) * u := fun j hj ↦ by
    have hprod_ne : ∀ m : Fin (n + 1), ∏ l ∈ Finset.univ.erase m, (Z m - Z l) ≠ 0 := fun m ↦
      Finset.prod_ne_zero_iff.mpr fun l hl ↦
        sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hl).1 (hZ.1 h).symm
    have hpos_j := hpos j hj
    have hw_j := (sameRay_iff_div_pos_real (nodalProd_ne_zero hZ.1 hw_not j)
      (nodalProd_ne_zero hZ.1 hw_not k₀)).mp (hray₀ j k₀)
    let r₁ := (nodalProd Z (Z i₀) j / nodalProd Z (Z i₀) k₀).re
    let r₂ := (nodalProd Z w₀ j / nodalProd Z w₀ k₀).re
    have h1 : nodalProd Z (Z i₀) j / nodalProd Z (Z i₀) k₀ = (r₁ : ℂ) := by
      apply Complex.ext
      · rfl
      · simp only [Complex.ofReal_im]; exact hpos_j.1
    have h2 : nodalProd Z w₀ j / nodalProd Z w₀ k₀ = (r₂ : ℂ) := by
      apply Complex.ext
      · rfl
      · simp only [Complex.ofReal_im]; exact hw_j.1
    have hquot : ((Z j - Z i₀) / (Z j - w₀)) / u =
        (nodalProd Z (Z i₀) j / nodalProd Z (Z i₀) k₀) /
          (nodalProd Z w₀ j / nodalProd Z w₀ k₀) := by
      simp only [u, nodalProd_apply]
      field_simp [hzw_ne j, hzw_ne k₀, hprod_ne j, hprod_ne k₀, sub_ne_zero.mpr (hZ.1.ne hk₀)]
    have hu_ne : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr (hZ.1.ne hk₀)) (hzw_ne k₀)
    refine ⟨r₁ / r₂, div_pos hpos_j.2 hw_j.2, (div_eq_iff hu_ne).mp ?_⟩
    rw [hquot, h1, h2, Complex.ofReal_div]
  choose t ht_pos ht_eq using hratio_pos
  by_cases hu_im : u.im = 0
  · apply not_collinear_of_mem_nonConvexOrderedSet hn hZ
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨w₀, Z i₀ - w₀, ?_⟩
    rintro _ ⟨j, rfl⟩
    by_cases hji : j = i₀
    · subst hji; exact ⟨1, by simp [vadd_eq_add]⟩
    · let s_j : ℝ := t j hji * u.re
      have hu_eq : u = (u.re : ℂ) := by apply Complex.ext <;> simp [hu_im]
      have hsj_eq : (Z j - Z i₀) / (Z j - w₀) = (s_j : ℂ) := by
        rw [ht_eq j hji, hu_eq]; push_cast [s_j]; rfl
      have hsub_ne : (1 : ℂ) - (s_j : ℂ) ≠ 0 := fun h0 ↦ by
        have hs1 : (s_j : ℂ) = 1 := (sub_eq_zero.mp h0).symm
        exact hw_not ⟨i₀, by
          have := (div_eq_one_iff_eq (hzw_ne j)).mp (hsj_eq.trans hs1)
          linear_combination -this⟩
      have hlin : Z j - Z i₀ = (s_j : ℂ) * (Z j - w₀) := (div_eq_iff (hzw_ne j)).mp hsj_eq
      refine ⟨(1 - s_j)⁻¹, ?_⟩
      change Z j = (1 - s_j)⁻¹ • (Z i₀ - w₀) + w₀
      rw [Complex.real_smul]; push_cast
      apply mul_left_cancel₀ hsub_ne
      calc (1 - (s_j : ℂ)) * Z j
          = (Z j - Z i₀) - (s_j : ℂ) * (Z j - w₀) + (Z i₀ - w₀) + (1 - (s_j : ℂ)) * w₀ := by
              ring
        _ = (1 - (s_j : ℂ)) * ((1 - (s_j : ℂ))⁻¹ * (Z i₀ - w₀) + w₀) := by
            rw [hlin, sub_self, zero_add, mul_add, ← mul_assoc, mul_inv_cancel₀ hsub_ne, one_mul]
  · have hw₀_conv : w₀ ∈ convexHull ℝ (Set.range Z) :=
      mem_convexHull_of_mem_polyHullDeg₁ (by omega : 1 ≤ n) (Set.finite_range Z).isCompact hw_hull
    have hdiff_ne : Z i₀ - w₀ ≠ 0 := hzw_ne i₀
    let ψ : ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun ζ ↦ u.im * (ζ / (Z i₀ - w₀)).im
        map_add' := fun x y ↦ by rw [add_div, Complex.add_im, mul_add]
        map_smul' := fun r x ↦ by simp [Complex.real_smul, mul_div_assoc]; ring }
    have hψ_w₀ : ψ (w₀ - Z i₀) = 0 := by
      have hneg : (w₀ - Z i₀) / (Z i₀ - w₀) = -1 := by field_simp [hdiff_ne]; ring
      simp [ψ, hneg]
    have hψ_pos : ∀ j : Fin (n + 1), j ≠ i₀ → 0 < ψ (Z j - Z i₀) := fun j hj ↦ by
      have h1 := ht_eq j hj
      have h1_ne : (1 : ℂ) - (t j hj : ℂ) * u ≠ 0 := fun h0 ↦ hw_not ⟨i₀, by
        have heq := (div_eq_one_iff_eq (hzw_ne j)).mp (h1.trans (sub_eq_zero.mp h0).symm)
        linear_combination -heq⟩
      have hquot_eq : (Z j - Z i₀) / (Z i₀ - w₀) =
          ((t j hj : ℂ) * u) / (1 - (t j hj : ℂ) * u) := by
        have hlin : Z j - Z i₀ = ((t j hj : ℂ) * u) * (Z j - w₀) := (div_eq_iff (hzw_ne j)).mp h1
        exact (div_eq_div_iff hdiff_ne h1_ne).mpr (by linear_combination hlin)
      have him_calc : (((t j hj : ℂ) * u) / (1 - (t j hj : ℂ) * u)).im =
          t j hj * u.im / Complex.normSq (1 - (t j hj : ℂ) * u) := by
        rw [Complex.div_im, ← sub_div]
        congr 1; simp; ring
      change 0 < u.im * ((Z j - Z i₀) / (Z i₀ - w₀)).im
      rw [hquot_eq, him_calc, mul_div_assoc',
        show u.im * (t j hj * u.im) = t j hj * u.im ^ 2 by ring]
      exact div_pos (mul_pos (ht_pos j hj) (sq_pos_of_ne_zero hu_im))
        (Complex.normSq_pos.mpr h1_ne)
    rw [convexHull_range_eq_exists_affineCombination] at hw₀_conv
    obtain ⟨s, c, hc_nn, hc_sum, hcomb⟩ := hw₀_conv
    rw [Finset.affineCombination_eq_linear_combination s Z c hc_sum] at hcomb
    have hψ_sum : ∑ j ∈ s, c j * ψ (Z j - Z i₀) = 0 := by
      have hvec : ∑ j ∈ s, c j • (Z j - Z i₀) = w₀ - Z i₀ := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc_sum, one_smul, hcomb]
      calc ∑ j ∈ s, c j * ψ (Z j - Z i₀)
          = ψ (∑ j ∈ s, c j • (Z j - Z i₀)) := by
              rw [map_sum]
              simp_rw [map_smul, smul_eq_mul]
        _ = 0 := by rw [hvec, hψ_w₀]
    have hnonneg : ∀ j ∈ s, 0 ≤ c j * ψ (Z j - Z i₀) := fun j hj ↦ by
      by_cases hji : j = i₀
      · simp [hji]
      · exact mul_nonneg (hc_nn j hj) (hψ_pos j hji).le
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hψ_sum
    have hcj_zero : ∀ j ∈ s, j ≠ i₀ → c j = 0 := fun j hj hji ↦
      (mul_eq_zero.mp (hzero j hj)).resolve_right (hψ_pos j hji).ne'
    have hi₀_mem : i₀ ∈ s := by
      by_contra hnot
      have hsum0 : ∑ j ∈ s, c j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ hcj_zero j hj fun h ↦ hnot (h ▸ hj)
      linarith
    have hci₀ : c i₀ = 1 := by
      rw [← hc_sum, ← Finset.add_sum_erase s c hi₀_mem]
      have hrest : ∑ j ∈ s.erase i₀, c j = 0 := Finset.sum_eq_zero fun j hj ↦
        hcj_zero j (Finset.mem_of_mem_erase hj) (Finset.mem_erase.mp hj).1
      linarith
    have hw_eq : w₀ = Z i₀ := by
      rw [← hcomb, ← Finset.add_sum_erase s _ hi₀_mem, hci₀, one_smul]
      have hrest : ∑ j ∈ s.erase i₀, c j • Z j = 0 := Finset.sum_eq_zero fun j hj ↦ by
        rw [hcj_zero j (Finset.mem_of_mem_erase hj) (Finset.mem_erase.mp hj).1, zero_smul]
      rw [hrest, add_zero]
    exact hw_not ⟨i₀, hw_eq.symm⟩

/-- Continuity of the unique extra hull point $Z \mapsto w_Z$ on $S_{\mathrm{ord}}$ for $n > 1$
(`main.tex:498`). -/
theorem continuousOn_extraHullPt {n : ℕ} (hn : 1 < n) :
    ContinuousOn (extraHullPt n) (nonConvexOrderedSet n) := by
  intro Z₀ hZ₀
  by_contra hnot
  rw [Metric.continuousWithinAt_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hstep⟩ := hnot
  choose Zseq hZseq_mem hZseq_dist hZseq_eps using fun m : ℕ ↦
    hstep (1 / ((m : ℝ) + 1)) (by positivity)
  let wseq : ℕ → ℂ := fun m ↦ extraHullPt n (Zseq m)
  have hZ_tendsto : Filter.Tendsto Zseq Filter.atTop (𝓝 Z₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    exact ⟨N, fun m hm ↦ (hZseq_dist m).trans_le (le_trans (by gcongr) hN.le)⟩
  have hw_ball : ∀ m : ℕ, wseq m ∈ Metric.closedBall (0 : ℂ) (‖Z₀‖ + 1) := fun m ↦ by
    have hsub : Set.range (Zseq m) ⊆ Metric.closedBall (0 : ℂ) (‖Z₀‖ + 1) := by
      rintro _ ⟨i, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hlt1 : dist (Zseq m) Z₀ < 1 :=
        (hZseq_dist m).trans_le
          (div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1) (by positivity))
      rw [dist_eq_norm] at hlt1
      have htri : ‖Zseq m‖ ≤ ‖Z₀‖ + ‖Zseq m - Z₀‖ := by
        calc ‖Zseq m‖ = ‖Z₀ + (Zseq m - Z₀)‖ := by simp
          _ ≤ ‖Z₀‖ + ‖Zseq m - Z₀‖ := norm_add_le _ _
      linarith [norm_le_pi_norm (Zseq m) i]
    exact convexHull_min hsub (convex_closedBall (0 : ℂ) (‖Z₀‖ + 1))
      (mem_convexHull_of_mem_polyHullDeg₁ (by omega : 1 ≤ n)
        (Set.finite_range _).isCompact (extraHullPt_mem (hZseq_mem m)))
  obtain ⟨w', -, φ, hφ_mono, hwφ_tendsto⟩ :=
    (isCompact_closedBall (0 : ℂ) (‖Z₀‖ + 1)).tendsto_subseq hw_ball
  have hZφ_tendsto : Filter.Tendsto (Zseq ∘ φ) Filter.atTop (𝓝 Z₀) :=
    hZ_tendsto.comp hφ_mono.tendsto_atTop
  have hdist_le : ε ≤ dist w' (extraHullPt n Z₀) :=
    ge_of_tendsto (hwφ_tendsto.dist tendsto_const_nhds)
      (Filter.Eventually.of_forall fun m ↦ hZseq_eps (φ m))
  have hw'_ne : w' ≠ extraHullPt n Z₀ := fun h ↦ by rw [h, dist_self] at hdist_le; linarith
  by_cases hw'_mem : w' ∈ Set.range Z₀
  · obtain ⟨i₀, hi₀⟩ := hw'_mem
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (n + 1), k₀ ≠ i₀ := by
      by_cases h0 : i₀ = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by have h1 := congrArg Fin.val h; simp [h0] at h1⟩
      · exact ⟨0, Ne.symm h0⟩
    refine no_boundary_accumulation_of_mem_nonConvexOrderedSet hn hZ₀ i₀ k₀ hk₀ fun j hj ↦ ?_
    have hnodal_lim : ∀ l : Fin (n + 1),
        Filter.Tendsto (fun m ↦ nodalProd (Zseq (φ m)) (wseq (φ m)) l) Filter.atTop
          (𝓝 (nodalProd Z₀ (Z₀ i₀) l)) := fun l ↦ by
      simp only [nodalProd_apply]
      have htl := (continuous_apply l).continuousAt.tendsto.comp hZφ_tendsto
      refine (htl.sub (hi₀ ▸ hwφ_tendsto)).mul (tendsto_finsetProd _ fun r _ ↦ ?_)
      exact htl.sub ((continuous_apply r).continuousAt.tendsto.comp hZφ_tendsto)
    have hne : ∀ m, m ≠ i₀ → nodalProd Z₀ (Z₀ i₀) m ≠ 0 := fun m hm ↦ by
      rw [nodalProd_apply]
      exact mul_ne_zero (sub_ne_zero.mpr (hZ₀.1.ne hm))
        (Finset.prod_ne_zero_iff.mpr fun r hr ↦
          sub_ne_zero.mpr (hZ₀.1.ne (Finset.mem_erase.mp hr).1.symm))
    have hdiv_tendsto := (hnodal_lim j).div (hnodal_lim k₀) (hne k₀ hk₀)
    have hpos_m : ∀ m, (nodalProd (Zseq (φ m)) (wseq (φ m)) j /
        nodalProd (Zseq (φ m)) (wseq (φ m)) k₀).im = 0 ∧
        0 < (nodalProd (Zseq (φ m)) (wseq (φ m)) j /
          nodalProd (Zseq (φ m)) (wseq (φ m)) k₀).re := fun m ↦ by
      have hm := hZseq_mem (φ m)
      exact (sameRay_iff_div_pos_real
        (nodalProd_ne_zero hm.1 (extraHullPt_notMem hm) j)
        (nodalProd_ne_zero hm.1 (extraHullPt_notMem hm) k₀)).mp
          ((mem_polyHullDeg₁_range_iff_sameRay hm.1 (extraHullPt_notMem hm)).mp
            (extraHullPt_mem hm) j k₀)
    have him0 : (nodalProd Z₀ (Z₀ i₀) j / nodalProd Z₀ (Z₀ i₀) k₀).im = 0 :=
      tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hdiv_tendsto)
        (Filter.Tendsto.congr (fun m ↦ (hpos_m m).1.symm) tendsto_const_nhds)
    have hre_nn : 0 ≤ (nodalProd Z₀ (Z₀ i₀) j / nodalProd Z₀ (Z₀ i₀) k₀).re :=
      ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hdiv_tendsto)
        (Filter.Eventually.of_forall fun m ↦ (hpos_m m).2.le)
    refine ⟨him0, lt_of_le_of_ne hre_nn fun h0 ↦ ?_⟩
    exact div_ne_zero (hne j hj) (hne k₀ hk₀) (Complex.ext h0.symm him0)
  · have hw'_hull : w' ∈ polyHullDeg₁ (n : ℕ∞) (Set.range Z₀) := by
      rw [mem_polyHullDeg₁_iff]
      intro P hP c hc
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      have hP_ev : ∀ᶠ m in Filter.atTop, ∀ i : Fin (n + 1), ‖P.eval (Zseq (φ m) i)‖ ≤ c + η := by
        rw [Filter.eventually_all]
        intro i
        have hti := P.continuous.norm.continuousAt.tendsto.comp
          ((continuous_apply i).continuousAt.tendsto.comp hZφ_tendsto)
        exact (hti.eventually (gt_mem_nhds
          (lt_of_le_of_lt (hc (Z₀ i) ⟨i, rfl⟩) (by linarith)))).mono fun _ h ↦ h.le
      have hPw : ∀ᶠ m in Filter.atTop, ‖P.eval (wseq (φ m))‖ ≤ c + η :=
        hP_ev.mono fun m hm ↦ (mem_polyHullDeg₁_iff.mp (extraHullPt_mem (hZseq_mem (φ m))))
          P hP (c + η) fun z hz ↦ by obtain ⟨i, rfl⟩ := hz; exact hm i
      exact le_of_tendsto (P.continuous.norm.continuousAt.tendsto.comp hwφ_tendsto) hPw
    exact hw'_ne (extraHullPt_eq_of_mem hn hZ₀ hw'_hull hw'_mem).symm

private lemma jacNormalizedRatMap_mulVec_sub_one {n : ℕ} {z : Fin n → ℂ}
    (hz : z ∈ nonConvexDomain n) (k : Fin n) :
    Matrix.mulVec (jacNormalizedRatMap n z) (fun j ↦ z j - 1) k =
      (normalizedRatMap n z k / z k) * (z k - 1) := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  have hrest : ∑ j ∈ Finset.univ.erase k, jacNormalizedRatMap n z k j * (z j - 1) =
      (normalizedRatMap n z k / z k) * (z k - 1) *
        (-(∑ j ∈ Finset.univ.erase k, z k / (z k - z j))) := by
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    have h1j : 1 - z j ≠ 0 := sub_ne_zero.mpr (hz.1 j).2.symm
    rw [jacNormalizedRatMap_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
    field_simp [h1j]; ring
  rw [jacNormalizedRatMap_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hrest]; ring

private lemma not_all_one_sub_inv_mem_real_line {n : ℕ} (hn : 1 < n) {u : Fin n → ℂ}
    (hu : u ∈ nonConvexNormalizedSet n) {ξ : ℂ} (hξ : ξ.im ≠ 0)
    (hr : ∀ k : Fin n, ∃ r : ℝ, 1 - (u k)⁻¹ = (r : ℂ) * ξ) : False := by
  let b : ℝ := ξ.re / (2 * ξ.im)
  let c : ℂ := ((1 / 2 : ℝ) : ℂ) + (b : ℂ) * Complex.I
  have hre_ξc : (ξ * c).re = 0 := by
    simp only [Complex.mul_re, c, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, b]
    field_simp [hξ]; ring
  have hdot_u : ∀ k : Fin n, 0 < (u k).re * c.re + (u k).im * c.im := fun k ↦ by
    obtain ⟨r, hrk⟩ := hr k
    have huk : u k ≠ 0 := (hu.1.1 k).1
    have hre_uc : ((u k)⁻¹ * c).re = 1 / 2 := by
      have hinv : (u k)⁻¹ = 1 - (r : ℂ) * ξ := by linear_combination -hrk
      rw [hinv, sub_mul, one_mul, mul_assoc (r : ℂ) ξ c, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_ξc, mul_zero, sub_zero]
      simp [c]
    have hnsq_pos : 0 < Complex.normSq (u k) := Complex.normSq_pos.mpr huk
    have hinv_eq : (u k)⁻¹ = starRingEnd ℂ (u k) / (Complex.normSq (u k) : ℂ) := by
      rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hnsq_pos.ne'), ← Complex.mul_conj,
        ← mul_assoc, inv_mul_cancel₀ huk, one_mul]
    have hformula : ((u k)⁻¹ * c).re =
        ((u k).re * c.re + (u k).im * c.im) / Complex.normSq (u k) := by
      rw [hinv_eq, div_mul_eq_mul_div, Complex.div_ofReal_re, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [hformula] at hre_uc
    have hmul := (div_eq_iff hnsq_pos.ne').mp hre_uc
    nlinarith
  let φ : ℂ →ᵃ[ℝ] ℝ :=
    { toFun := fun ζ ↦ -(ζ.re * c.re + ζ.im * c.im)
      linear :=
        { toFun := fun ζ ↦ -(ζ.re * c.re + ζ.im * c.im)
          map_add' := fun x y ↦ by simp; ring
          map_smul' := fun r x ↦ by simp [Complex.real_smul]; ring }
      map_vadd' := fun v x ↦ by simp; ring }
  have hneg : ∀ ζ ∈ Set.range (Fin.cons (1 : ℂ) u), ζ ∈ {ζ : ℂ | φ ζ < 0} := by
    rintro _ ⟨i, rfl⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · simp [φ, c]
    · simp only [Fin.cons_succ, Set.mem_ofPred_eq, AffineMap.coe_mk, φ]; linarith [hdot_u k]
  have h0_conv : (0 : ℂ) ∈ convexHull ℝ (Set.range (Fin.cons (1 : ℂ) u)) :=
    mem_convexHull_of_mem_polyHullDeg₁ (by omega : 1 ≤ n) (Set.finite_range _).isCompact hu.2
  have h0_lt := convexHull_min hneg ((convex_Iio (0 : ℝ)).affine_preimage φ) h0_conv
  simp [φ] at h0_lt

private lemma normPt_mem_nonConvexNormalizedSet_iff {n : ℕ} {Z : Fin (n + 1) → ℂ}
    (hZ : Function.Injective Z) {w : ℂ} (hw : w ∉ Set.range Z) :
    (fun k : Fin n ↦ (Z k.succ - w) / (Z 0 - w)) ∈ nonConvexNormalizedSet n ↔
      w ∈ polyHullDeg₁ (n : ℕ∞) (Set.range Z) := by
  let u : Fin n → ℂ := fun k ↦ (Z k.succ - w) / (Z 0 - w)
  have hzw0 : Z 0 - w ≠ 0 := sub_ne_zero.mpr fun h ↦ hw ⟨0, h⟩
  have hu_dom : u ∈ nonConvexDomain n := ⟨fun k ↦ ⟨
    div_ne_zero (sub_ne_zero.mpr fun h ↦ hw ⟨k.succ, h⟩) hzw0,
    fun hk1 ↦ Fin.succ_ne_zero k (hZ (by linear_combination (div_eq_one_iff_eq hzw0).mp hk1))⟩,
    fun k l hkl ↦ Fin.succ_injective _ (hZ (by linear_combination (div_left_inj₀ hzw0).mp hkl))⟩
  let a : ℂ := (Z 0 - w)⁻¹
  have ha : a ≠ 0 := inv_ne_zero hzw0
  let b : ℂ := -(w / (Z 0 - w))
  have haff : (fun ζ ↦ a * ζ + b) '' Set.range Z = Set.range (Fin.cons (1 : ℂ) u) := by
    ext ζ
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · exact ⟨0, by simp [a, b]; field_simp [hzw0]; ring⟩
      · exact ⟨k.succ, by simp [a, b, u]; field_simp [hzw0]; ring⟩
    · rintro ⟨i, rfl⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · exact ⟨Z 0, ⟨0, rfl⟩, by simp [a, b]; field_simp [hzw0]; ring⟩
      · exact ⟨Z k.succ, ⟨k.succ, rfl⟩, by simp [a, b, u]; field_simp [hzw0]; ring⟩
  have h0_eq : a * w + b = 0 := by simp [a, b]; field_simp [hzw0]; ring
  rw [mem_nonConvexNormalizedSet_iff, and_iff_right hu_dom]
  change (0 : ℂ) ∈ polyHullDeg₁ (n : ℕ∞) (Set.range (Fin.cons (1 : ℂ) u)) ↔ _
  rw [← h0_eq, ← haff, mem_polyHullDeg₁_image_affine ha]

private lemma exists_sliceChart_nonConvexOrderedSet {n : ℕ} (hn : 1 < n)
    {Z₀ : Fin (n + 1) → ℂ} (hZ₀ : Z₀ ∈ nonConvexOrderedSet n) :
    ∃ e : OpenPartialHomeomorph (Fin (n + 1) → ℂ)
        ((ℂ × ℂ × (Fin n → ℝ)) ×
          (Fin (Module.finrank ℝ (Fin (n + 1) → ℂ) - (n + 4)) → ℝ)),
      Z₀ ∈ e.source ∧
      TauCeti.IsSliceChart e
        (Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ (Fin (n + 1) → ℂ) - (n + 4)) → ℝ)))
        (nonConvexOrderedSet n) ∧
      ContMDiffOn 𝓘(ℝ, Fin (n + 1) → ℂ)
        𝓘(ℝ, (ℂ × ℂ × (Fin n → ℝ)) ×
          (Fin (Module.finrank ℝ (Fin (n + 1) → ℂ) - (n + 4)) → ℝ)) ⊤ e e.source ∧
      ContMDiffOn
        𝓘(ℝ, (ℂ × ℂ × (Fin n → ℝ)) ×
          (Fin (Module.finrank ℝ (Fin (n + 1) → ℂ) - (n + 4)) → ℝ))
        𝓘(ℝ, Fin (n + 1) → ℂ) ⊤ e.symm e.target := by
  let E := Fin (n + 1) → ℂ
  let F := ℂ × ℂ × (Fin n → ℝ)
  let w₀ := extraHullPt n Z₀
  let z₀ := Z₀ 0
  have hzw₀_ne : z₀ - w₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ extraHullPt_notMem hZ₀ ⟨0, h⟩
  let u₀ : Fin n → ℂ := fun k ↦ (Z₀ k.succ - w₀) / (z₀ - w₀)
  have hu₀_S' : u₀ ∈ nonConvexNormalizedSet n :=
    (normPt_mem_nonConvexNormalizedSet_iff hZ₀.1 (extraHullPt_notMem hZ₀)).mpr (extraHullPt_mem hZ₀)
  have hu₀_dom : u₀ ∈ nonConvexDomain n := hu₀_S'.1
  have hu₀_pos := (mem_nonConvexNormalizedSet_iff_im_zero_re_pos hu₀_dom).mp hu₀_S'
  obtain ⟨e_F, he_F⟩ := isInvertible_fderiv_normalizedRatMap hu₀_dom
  obtain ⟨Θ, hΘ_fun, hu₀_src, hΘ_sub, hΘ_symm_cd⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph (contDiffOn_normalizedRatMap n)
      (isOpen_nonConvexDomain n) hu₀_dom (by simp) he_F
  have hΘ_symm_cdR : ContDiffOn ℝ ⊤ Θ.symm Θ.target := hΘ_symm_cd.restrict_scalars ℝ
  let realEmbedL : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  let s : F → E := fun p ↦
    Fin.cons p.1 (fun k ↦ p.2.1 + (p.1 - p.2.1) * Θ.symm (realEmbedL p.2.2) k)
  let V_dom : Set F :=
    {p : F | p.1 ≠ p.2.1 ∧ realEmbedL p.2.2 ∈ Θ.target ∧ ∀ k : Fin n, 0 < p.2.2 k}
  have hV_open : IsOpen V_dom := by
    have heq_V : V_dom =
        {p : F | p.1 ≠ p.2.1} ∩
          ({p : F | realEmbedL p.2.2 ∈ Θ.target} ∩ {p : F | ∀ k : Fin n, 0 < p.2.2 k}) := by
      ext p; rfl
    rw [heq_V]
    refine IsOpen.inter (isOpen_ne_fun (f := fun p : F ↦ p.1)
      continuous_fst (continuous_fst.comp continuous_snd)) ?_
    refine IsOpen.inter (Θ.open_target.preimage
      (realEmbedL.continuous.comp (continuous_snd.comp continuous_snd))) ?_
    have heq : {p : F | ∀ k : Fin n, 0 < p.2.2 k} =
        ⋂ k : Fin n, (fun p : F ↦ p.2.2 k) ⁻¹' Set.Ioi 0 := by ext p; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun k ↦
      isOpen_Ioi.preimage ((continuous_apply k).comp (continuous_snd.comp continuous_snd))
  let t₀ : Fin n → ℝ := fun k ↦ (normalizedRatMap n u₀ k).re
  let p₀ : F := (z₀, w₀, t₀)
  have ht₀_embed : realEmbedL t₀ = Θ u₀ := by
    ext k; rw [hΘ_fun]; apply Complex.ext
    · simp [realEmbedL, t₀]
    · simp only [realEmbedL, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, ContinuousLinearMap.proj_apply, Complex.ofReal_im]
      exact (hu₀_pos k).1.symm
  have hp₀_V : p₀ ∈ V_dom :=
    ⟨sub_ne_zero.mp hzw₀_ne, ht₀_embed ▸ Θ.map_source hu₀_src, fun k ↦ (hu₀_pos k).2⟩
  let proj_dz : F →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ (ℂ × (Fin n → ℝ))
  let proj_dw : F →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ (Fin n → ℝ)).comp (ContinuousLinearMap.snd ℝ ℂ _)
  let proj_dt : F →L[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.snd ℝ ℂ (Fin n → ℝ)).comp (ContinuousLinearMap.snd ℝ ℂ _)
  have hs_cd : ContDiffOn ℝ ⊤ s V_dom := by
    rw [contDiffOn_pi]
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · exact proj_dz.contDiff.contDiffOn
    · have hΘk : ContDiffOn ℝ ⊤ (fun p : F ↦ Θ.symm (realEmbedL p.2.2) k) V_dom :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k).contDiff.contDiffOn.comp
          (hΘ_symm_cdR.comp (realEmbedL.comp proj_dt).contDiff.contDiffOn fun _ hp ↦ hp.2.1)
          fun _ _ ↦ Set.mem_univ _
      exact proj_dw.contDiff.contDiffOn.add
        ((proj_dz - proj_dw).contDiff.contDiffOn.mul hΘk)
  have hΘsymm_diff : HasFDerivAt Θ.symm
      ((e_F.symm : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)).restrictScalars ℝ) (Θ u₀) := by
    have hnhds : Θ.source ∈ 𝓝 u₀ := Θ.open_source.mem_nhds hu₀_src
    have hcomp_eq : Θ.symm ∘ Θ =ᶠ[𝓝 u₀] id :=
      Filter.Eventually.mono hnhds fun x hx ↦ Θ.left_inv hx
    have h1 := hasFDerivAt_normalizedRatMap hu₀_dom
    rw [← h1.fderiv, ← he_F] at h1
    have hF_diff : HasFDerivAt Θ (e_F : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) u₀ :=
      h1.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun hΘ_fun))
    have hsymm_cdAt : DifferentiableAt ℝ Θ.symm (Θ u₀) :=
      (hΘ_symm_cdR.contDiffAt (Θ.open_target.mem_nhds (Θ.map_source hu₀_src))).differentiableAt
        (by simp)
    have hid := (hasFDerivAt_id (𝕜 := ℝ) u₀).unique
      ((hsymm_cdAt.hasFDerivAt.comp u₀ (hF_diff.restrictScalars ℝ)).congr_of_eventuallyEq
        hcomp_eq.symm)
    have heq_fd : fderiv ℝ Θ.symm (Θ u₀) =
        (e_F.symm : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)).restrictScalars ℝ := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simpa using congrArg (fun T : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) ↦ T (e_F.symm v)) hid.symm
    exact heq_fd ▸ hsymm_cdAt.hasFDerivAt
  let eF_symmR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    (e_F.symm : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)).restrictScalars ℝ
  let Ds : F →L[ℝ] E := ContinuousLinearMap.pi fun i ↦ Fin.cases proj_dz (fun k ↦
    proj_dw + (u₀ k • (proj_dz - proj_dw) +
      (z₀ - w₀) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k).comp
        (eF_symmR.comp (realEmbedL.comp proj_dt))))) i
  have hDs : HasFDerivAt s Ds p₀ := by
    rw [hasFDerivAt_pi]
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · exact proj_dz.hasFDerivAt
    · have hΘsymm_diff' : HasFDerivAt Θ.symm eF_symmR (realEmbedL t₀) := by
        rw [ht₀_embed]; exact hΘsymm_diff
      have hΘ_comp : HasFDerivAt (fun p : F ↦ Θ.symm (realEmbedL p.2.2) k)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k).comp
            (eF_symmR.comp (realEmbedL.comp proj_dt))) p₀ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k).hasFDerivAt.comp p₀
          (hΘsymm_diff'.comp p₀ (realEmbedL.comp proj_dt).hasFDerivAt)
      have hval_Θ : Θ.symm (realEmbedL p₀.2.2) k = u₀ k := by
        change Θ.symm (realEmbedL t₀) k = u₀ k; rw [ht₀_embed, Θ.left_inv hu₀_src]
      refine (proj_dw.hasFDerivAt.add ((proj_dz - proj_dw).hasFDerivAt.mul hΘ_comp)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨dz, dw, dt⟩ ↦ ?_
      have hdz0 : proj_dz p₀ = z₀ := rfl
      have hdw0 : proj_dw p₀ = w₀ := rfl
      have hdz : proj_dz (dz, dw, dt) = dz := rfl
      have hdw : proj_dw (dz, dw, dt) = dw := rfl
      dsimp only [Ds, ContinuousLinearMap.pi_apply, Fin.cases_succ]
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        FunLike.coe_sub, Pi.sub_apply, hval_Θ, hdz0, hdw0, hdz, hdw]
      ring
  have hDs_inj : Function.Injective Ds := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨dz, dw, dt⟩ h0
    have hdz : dz = 0 := congrFun h0 0
    subst hdz
    have he_eq : e_F.symm (realEmbedL dt) = (dw / (z₀ - w₀)) • (fun k ↦ u₀ k - 1) := by
      ext k
      have hk := congrFun h0 k.succ
      change (Ds (0, dw, dt)) k.succ = 0 at hk
      change dw + (u₀ k * (0 - dw) + (z₀ - w₀) * e_F.symm (realEmbedL dt) k) = 0 at hk
      simp only [Pi.smul_apply, smul_eq_mul]
      apply mul_left_cancel₀ hzw₀_ne
      rw [← mul_assoc, mul_div_cancel₀ _ hzw₀_ne]
      linear_combination hk
    have hreal_dt : realEmbedL dt = (dw / (z₀ - w₀)) • e_F (fun k ↦ u₀ k - 1) := by
      have h := congrArg e_F he_eq
      rwa [e_F.apply_symm_apply, map_smul] at h
    by_cases hdw : dw = 0
    · subst hdw
      simp only [zero_div, zero_smul] at hreal_dt
      have hdt : dt = 0 := funext fun k ↦ by
        simpa [realEmbedL] using congrArg Complex.re (congrFun hreal_dt k)
      subst hdt; rfl
    · exfalso
      let ζ : ℂ := dw / (z₀ - w₀)
      have hζ_ne : ζ ≠ 0 := div_ne_zero hdw hzw₀_ne
      have he_val : ∀ k : Fin n, e_F (fun j ↦ u₀ j - 1) k =
          (normalizedRatMap n u₀ k / u₀ k) * (u₀ k - 1) := fun k ↦ by
        have hL : (e_F : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) =
            (Matrix.toLin' (jacNormalizedRatMap n u₀)).toContinuousLinearMap := by
          rw [he_F, (hasFDerivAt_normalizedRatMap hu₀_dom).fderiv]
        change (e_F : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (fun j ↦ u₀ j - 1) k = _
        rw [hL]; exact jacNormalizedRatMap_mulVec_sub_one hu₀_dom k
      have him_zero : ∀ k : Fin n, (ζ * ((u₀ k - 1) / u₀ k)).im = 0 := fun k ↦ by
        have hk := congrArg Complex.im (congrFun hreal_dt k)
        have him_re : (realEmbedL dt k).im = 0 := by simp [realEmbedL]
        rw [him_re, Pi.smul_apply, smul_eq_mul, he_val k] at hk
        have hF_re : normalizedRatMap n u₀ k = ((normalizedRatMap n u₀ k).re : ℂ) := by
          apply Complex.ext
          · rfl
          · simp only [Complex.ofReal_im]; exact (hu₀_pos k).1
        have hmul_eq : ζ * ((normalizedRatMap n u₀ k / u₀ k) * (u₀ k - 1)) =
            ((normalizedRatMap n u₀ k).re : ℂ) * (ζ * ((u₀ k - 1) / u₀ k)) := by
          nth_rw 1 [hF_re]; ring
        rw [hmul_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hk
        exact (mul_eq_zero.mp hk.symm).resolve_left (hu₀_pos k).2.ne'
      by_cases hξ_im : ζ⁻¹.im = 0
      · have hζ_im : ζ.im = 0 := by
          have hinv : ζ⁻¹ = (ζ⁻¹.re : ℂ) := by
            apply Complex.ext
            · rfl
            · simp only [Complex.ofReal_im]; exact hξ_im
          have h1 := congrArg (·⁻¹) hinv
          rw [inv_inv, ← Complex.ofReal_inv] at h1
          rw [h1, Complex.ofReal_im]
        have hζ_re : ζ = (ζ.re : ℂ) := by
          apply Complex.ext
          · rfl
          · simp only [Complex.ofReal_im]; exact hζ_im
        have hζ_re_ne : ζ.re ≠ 0 := fun h0 ↦ hζ_ne (by rw [hζ_re, h0, Complex.ofReal_zero])
        have hcol : Collinear ℝ (Set.range (Fin.cons (1 : ℂ) u₀)) := by
          rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨0, 1, ?_⟩
          rintro _ ⟨i, rfl⟩
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
          · exact ⟨1, by simp⟩
          · have hk := him_zero k
            rw [hζ_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, add_zero] at hk
            have him_div : ((u₀ k - 1) / u₀ k).im = 0 := (mul_eq_zero.mp hk).resolve_left hζ_re_ne
            have hinv_im : ((u₀ k)⁻¹).im = 0 := by
              have h1 : 1 - (u₀ k)⁻¹ = (u₀ k - 1) / u₀ k := by field_simp [(hu₀_dom.1 k).1]
              simpa [← h1] using him_div
            have hu_im : (u₀ k).im = 0 := by
              have h2 := (Complex.inv_im (u₀ k)).symm
              rw [hinv_im, neg_div, neg_eq_zero, div_eq_zero_iff] at h2
              exact h2.resolve_right (Complex.normSq_pos.mpr (hu₀_dom.1 k).1).ne'
            exact ⟨(u₀ k).re, by apply Complex.ext <;> simp [hu_im]⟩
        exact zero_notMem_range_cons_one hu₀_dom
          (isPolynomiallyConvexDeg₁_of_collinear (by omega : 2 ≤ n)
            (Set.finite_range _) hcol hu₀_S'.2)
      · refine not_all_one_sub_inv_mem_real_line hn hu₀_S' hξ_im fun k ↦ ?_
        have h1 : 1 - (u₀ k)⁻¹ = (u₀ k - 1) / u₀ k := by field_simp [(hu₀_dom.1 k).1]
        have him_prod : (ζ * (1 - (u₀ k)⁻¹)).im = 0 := by rw [h1]; exact him_zero k
        have hprod : ζ * (1 - (u₀ k)⁻¹) = ((ζ * (1 - (u₀ k)⁻¹)).re : ℂ) := by
          apply Complex.ext <;> simp [him_prod]
        refine ⟨(ζ * (1 - (u₀ k)⁻¹)).re, ?_⟩
        calc 1 - (u₀ k)⁻¹ = ζ⁻¹ * (ζ * (1 - (u₀ k)⁻¹)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hζ_ne, one_mul]
          _ = ζ⁻¹ * ((ζ * (1 - (u₀ k)⁻¹)).re : ℂ) := by nth_rw 1 [hprod]
          _ = ((ζ * (1 - (u₀ k)⁻¹)).re : ℂ) * ζ⁻¹ := mul_comm _ _
  let R : Submodule ℝ E := LinearMap.range Ds.toLinearMap
  obtain ⟨C, hRC⟩ := R.exists_isCompl
  let Ψ : F × C → E := fun q ↦ s q.1 + q.2.1
  let DΨ : (F × C) →L[ℝ] E :=
    Ds.comp (ContinuousLinearMap.fst ℝ F C) + C.subtypeL.comp (ContinuousLinearMap.snd ℝ F C)
  have hΨ_cd : ContDiffOn ℝ ⊤ Ψ (V_dom ×ˢ (Set.univ : Set C)) :=
    (hs_cd.comp (ContinuousLinearMap.fst ℝ F C).contDiff.contDiffOn
      fun _ (hq : _ ∈ V_dom ×ˢ (Set.univ : Set C)) ↦ hq.1).add
      (C.subtypeL.comp (ContinuousLinearMap.snd ℝ F C)).contDiff.contDiffOn
  have hDΨ_fderiv : HasFDerivAt Ψ DΨ (p₀, 0) :=
    ((hDs.comp (p₀, 0) (ContinuousLinearMap.fst ℝ F C).hasFDerivAt).add
      (C.subtypeL.comp (ContinuousLinearMap.snd ℝ F C)).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hDΨ_bij : Function.Bijective DΨ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨dp, dc⟩ h0
      have heq : Ds dp = -(dc : E) := eq_neg_of_add_eq_zero_left h0
      have hbot : -(dc : E) = 0 :=
        Submodule.disjoint_def.mp hRC.disjoint (-(dc : E)) ⟨dp, heq⟩ (C.neg_mem dc.2)
      have hdp : dp = 0 := hDs_inj (by rw [heq, hbot, map_zero])
      exact Prod.ext hdp (Subtype.ext (neg_eq_zero.mp hbot))
    · intro v
      obtain ⟨r, ⟨dp, rfl⟩, c, hcC, hrc⟩ :=
        Submodule.mem_sup.mp (hRC.sup_eq_top.symm ▸ Submodule.mem_top : v ∈ R ⊔ C)
      exact ⟨(dp, ⟨c, hcC⟩), hrc⟩
  let e_Ψ : (F × C) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective DΨ.toLinearMap hDΨ_bij).toContinuousLinearEquiv
  have he_Ψ : (e_Ψ : (F × C) →L[ℝ] E) = fderiv ℝ Ψ (p₀, 0) := by
    rw [hDΨ_fderiv.fderiv]; exact ContinuousLinearMap.ext fun _ ↦ rfl
  obtain ⟨φ, hφ_fun, hp₀_φsrc, hφ_sub, hφ_symm_cd⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΨ_cd (hV_open.prod isOpen_univ)
      ⟨hp₀_V, Set.mem_univ 0⟩ (by simp) he_Ψ
  let q : E → (Fin n → ℂ) := fun Z k ↦ (Z k.succ - extraHullPt n Z) / (Z 0 - extraHullPt n Z)
  let q_pt : E → F × C := fun Z ↦
    ((Z 0, extraHullPt n Z, fun k ↦ (normalizedRatMap n (q Z) k).re), 0)
  have hq_cont : ContinuousWithinAt q (nonConvexOrderedSet n) Z₀ := by
    rw [continuousWithinAt_pi]
    intro k
    exact (((continuous_apply k.succ).continuousWithinAt).sub
      (continuousOn_extraHullPt hn Z₀ hZ₀)).div
      (((continuous_apply 0).continuousWithinAt).sub (continuousOn_extraHullPt hn Z₀ hZ₀))
      hzw₀_ne
  have hq_pt_cont : ContinuousWithinAt q_pt (nonConvexOrderedSet n) Z₀ := by
    refine ((continuous_apply 0).continuousWithinAt.prodMk
      ((continuousOn_extraHullPt hn Z₀ hZ₀).prodMk ?_)).prodMk continuousWithinAt_const
    rw [continuousWithinAt_pi]
    intro k
    have hF_at : ContinuousAt (normalizedRatMap n) (q Z₀) :=
      (contDiffOn_normalizedRatMap n).continuousOn.continuousAt
        ((isOpen_nonConvexDomain n).mem_nhds hu₀_dom)
    exact Complex.continuous_re.continuousAt.comp_continuousWithinAt
      ((continuous_apply k).continuousAt.comp_continuousWithinAt
        (hF_at.comp_continuousWithinAt hq_cont))
  have hqptZ₀_src : q_pt Z₀ ∈ φ.source := by
    have h1 : q_pt Z₀ = (p₀, 0) := by ext <;> simp [q_pt, p₀, z₀, w₀, t₀, q, u₀]
    rwa [h1]
  have hev_src : ∀ᶠ Z in 𝓝[nonConvexOrderedSet n] Z₀,
      Z 0 - extraHullPt n Z ≠ 0 ∧ q Z ∈ Θ.source ∧ q_pt Z ∈ φ.source :=
    (((continuous_apply 0).continuousWithinAt.sub
      (continuousOn_extraHullPt hn Z₀ hZ₀)).eventually (isOpen_ne.mem_nhds hzw₀_ne)).and
      ((hq_cont.eventually (Θ.open_source.mem_nhds hu₀_src)).and
        (hq_pt_cont.eventually (φ.open_source.mem_nhds hqptZ₀_src)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_src
  obtain ⟨δ, hδ, hball⟩ := hev_src
  let U₁ : Set E := Metric.ball Z₀ δ
  let e₀ : OpenPartialHomeomorph E (F × C) := φ.symm.restrOpen U₁ Metric.isOpen_ball
  have hZ₀_e₀ : Z₀ ∈ e₀.source := by
    refine ⟨?_, Metric.mem_ball_self hδ⟩
    change Z₀ ∈ φ.target
    have hZ₀_eq : Z₀ = φ (p₀, 0) := by
      rw [hφ_fun]; ext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · simp [Ψ, s, p₀, z₀]
      · simp only [Ψ, ZeroMemClass.coe_zero, add_zero]
        dsimp only [s, p₀]
        rw [Fin.cons_succ, ht₀_embed, Θ.left_inv hu₀_src]
        have hne0 : Z₀ 0 - w₀ ≠ 0 := hzw₀_ne
        dsimp only [u₀, z₀]
        rw [mul_div_cancel₀ _ hne0]; ring
    exact hZ₀_eq ▸ φ.map_source hp₀_φsrc
  have he₀_slice : TauCeti.IsSliceChart e₀ (Set.univ ×ˢ ({0} : Set C)) (nonConvexOrderedSet n) := by
    refine TauCeti.isSliceChart_iff.2 fun Z hZ ↦ ?_
    constructor
    · intro hZS
      obtain ⟨hne, hq_src, hqpt_src⟩ := hball hZ.2 hZS
      have hq_S' := (normPt_mem_nonConvexNormalizedSet_iff hZS.1 (extraHullPt_notMem hZS)).mpr
        (extraHullPt_mem hZS)
      have hq_pos := (mem_nonConvexNormalizedSet_iff_im_zero_re_pos (hΘ_sub hq_src)).mp hq_S'
      have hre_eq : realEmbedL (fun k ↦ (normalizedRatMap n (q Z) k).re) = Θ (q Z) := by
        ext k; rw [hΘ_fun]; apply Complex.ext
        · simp [realEmbedL]
        · simp only [realEmbedL, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
            Complex.ofRealCLM_apply, ContinuousLinearMap.proj_apply, Complex.ofReal_im]
          exact (hq_pos k).1.symm
      have hφ_eq : φ (q_pt Z) = Z := by
        rw [hφ_fun]; ext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
        · simp [Ψ, s, q_pt]
        · simp only [Ψ, q_pt, ZeroMemClass.coe_zero, add_zero]
          dsimp only [s]
          rw [Fin.cons_succ, hre_eq, Θ.left_inv hq_src]
          dsimp only [q]
          rw [mul_div_cancel₀ _ hne]; ring
      change φ.symm Z ∈ Set.univ ×ˢ ({0} : Set C)
      rw [← hφ_eq, φ.left_inv hqpt_src]; simp [q_pt]
    · rintro ⟨_, h0⟩
      rcases hφ : φ.symm Z with ⟨p, c⟩
      change (e₀ Z).2 = 0 at h0
      have hcoe : e₀ Z = φ.symm Z := rfl
      rw [hcoe, hφ] at h0
      dsimp only at h0
      subst h0
      have hp_V : p ∈ V_dom := (hφ_sub (hφ ▸ φ.map_target hZ.1)).1
      have hZ_eq : Z = s p := by
        have h1 : φ (p, 0) = Z := by rw [← hφ]; exact φ.right_inv hZ.1
        rw [← h1, hφ_fun]; simp [Ψ]
      let u : Fin n → ℂ := Θ.symm (realEmbedL p.2.2)
      have hu_dom : u ∈ nonConvexDomain n := hΘ_sub (Θ.map_target hp_V.2.1)
      have hu_F : normalizedRatMap n u = realEmbedL p.2.2 := by
        rw [← hΘ_fun]; exact Θ.right_inv hp_V.2.1
      have hu_S' : u ∈ nonConvexNormalizedSet n :=
        (mem_nonConvexNormalizedSet_iff_im_zero_re_pos hu_dom).mpr fun k ↦ by
          rw [hu_F]; simp [realEmbedL, hp_V.2.2 k]
      have hp_ne : p.1 - p.2.1 ≠ 0 := sub_ne_zero.mpr hp_V.1
      have hZ_aff :
          Z = fun i ↦ (p.1 - p.2.1) * ((Fin.cons (1 : ℂ) u : Fin (n + 1) → ℂ) i) + p.2.1 := by
        rw [hZ_eq]; ext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
        · simp [s]
        · simp [s, u]; ring
      refine ⟨fun i j hij ↦ injective_cons_one_of_mem_domain hu_dom (mul_left_cancel₀ hp_ne (by
          linear_combination (congrFun hZ_aff i).symm.trans (hij.trans (congrFun hZ_aff j)))),
        fun hconv ↦ ?_⟩
      have haff_img : (fun w ↦ (p.1 - p.2.1) * w + p.2.1) '' Set.range (Fin.cons (1 : ℂ) u) =
          Set.range Z := by
        rw [← Set.range_comp]
        congr 1; ext i; exact (congrFun hZ_aff i).symm
      have hw_mem : p.2.1 ∈ polyHullDeg₁ (n : ℕ∞) (Set.range Z) := by
        have h0_eq : (p.1 - p.2.1) * (0 : ℂ) + p.2.1 = p.2.1 := by ring
        have him : (p.1 - p.2.1) * (0 : ℂ) + p.2.1 ∈
            polyHullDeg₁ (n : ℕ∞)
              ((fun w ↦ (p.1 - p.2.1) * w + p.2.1) '' Set.range (Fin.cons (1 : ℂ) u)) :=
          (mem_polyHullDeg₁_image_affine hp_ne).mpr hu_S'.2
        rwa [h0_eq, haff_img] at him
      obtain ⟨i, hi⟩ := hconv hw_mem
      exact zero_notMem_range_cons_one hu_dom ⟨i, mul_left_cancel₀ hp_ne
        (by linear_combination (congrFun hZ_aff i).symm.trans hi)⟩
  have hfin_F : Module.finrank ℝ F = n + 4 := by
    simp [F, Module.finrank_prod, Complex.finrank_real_complex]; omega
  have hfin_C : Module.finrank ℝ C = Module.finrank ℝ E - (n + 4) := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hRC
    rw [LinearMap.finrank_range_of_inj hDs_inj, hfin_F] at h1; omega
  let G := Fin (Module.finrank ℝ E - (n + 4)) → ℝ
  let ΨC : C ≃L[ℝ] G :=
    (LinearEquiv.ofFinrankEq C G (by rw [hfin_C, Module.finrank_fin_fun])).toContinuousLinearEquiv
  let L_trans : (F × C) ≃L[ℝ] (F × G) := (ContinuousLinearEquiv.refl ℝ F).prodCongr ΨC
  let e : OpenPartialHomeomorph E (F × G) := e₀.transHomeomorph L_trans.toHomeomorph
  refine ⟨e, by simpa [e] using hZ₀_e₀, ?_, ?_, ?_⟩
  · refine TauCeti.isSliceChart_iff.2 fun Z hZ ↦ ?_
    rw [OpenPartialHomeomorph.transHomeomorph_source] at hZ
    rw [he₀_slice.mem_iff hZ]
    simp [e, L_trans, map_eq_zero_iff ΨC ΨC.injective]
  · rw [contMDiffOn_iff_contDiffOn]
    exact L_trans.contDiff.contDiffOn.comp (hφ_symm_cd.mono Set.inter_subset_left)
      fun _ _ ↦ Set.mem_univ _
  · rw [contMDiffOn_iff_contDiffOn]
    have he₀_tar : e₀.target ⊆ φ.source := by
      rw [show e₀.target = (φ.symm.toPartialEquiv.restr U₁).target from
          congrArg PartialEquiv.target (φ.symm.restrOpen_toPartialEquiv U₁ Metric.isOpen_ball),
        PartialEquiv.restr_target]
      exact Set.inter_subset_left.trans φ.symm_target.subset
    have he₀_symm : ContDiffOn ℝ ⊤ e₀.symm e₀.target :=
      (hφ_fun ▸ hΨ_cd.mono hφ_sub).mono he₀_tar
    exact he₀_symm.comp L_trans.symm.contDiff.contDiffOn fun _ hx ↦ by
      simpa [e, OpenPartialHomeomorph.transHomeomorph_target] using hx

/-- **Embedded submanifold structure on $S_{\mathrm{ord}}$ (`main.tex:498`)**: for every $n > 1$,
the ordered non-$n$-convex locus `nonConvexOrderedSet n` is a $C^\infty$ embedded submanifold of
$\mathbb{C}^{n+1}$ of real dimension $n + 4$. -/
theorem isEmbeddedSubmanifold_nonConvexOrderedSet {n : ℕ} (hn : 1 < n) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Fin (n + 1) → ℂ) ⊤ (n + 4) (nonConvexOrderedSet n) := by
  let E := Fin (n + 1) → ℂ
  let F := ℂ × ℂ × (Fin n → ℝ)
  let G := Fin (Module.finrank ℝ E - (n + 4)) → ℝ
  have hfin_E : Module.finrank ℝ E = 2 * (n + 1) := by
    rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex, mul_comm]
  have hfin_F : Module.finrank ℝ F = n + 4 := by
    simp [F, Module.finrank_prod, Complex.finrank_real_complex]; omega
  have hdim_sum : Module.finrank ℝ F + Module.finrank ℝ G = Module.finrank ℝ E := by
    simp only [G, Module.finrank_fin_fun, hfin_F]; omega
  exact Manifold.isEmbeddedSubmanifold_of_sliceCharts (F := F) (G := G) hfin_F hdim_sum
    fun Z₀ hZ₀ ↦ exists_sliceChart_nonConvexOrderedSet hn hZ₀

end Papers.arxiv_2403_14529
