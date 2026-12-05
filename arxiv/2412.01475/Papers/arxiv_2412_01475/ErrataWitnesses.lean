module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Haddad, "Planar radial mean bodies are
   convex", arXiv:2412.01475, https://arxiv.org/abs/2412.01475, DOI:
   https://doi.org/10.1090/proc/17444. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01475.PolygonXRay

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Verified Counterexamples for Source Discrepancies

This module formalizes explicit counterexamples on genuine planar convex polygons for three
verified errata in J. Haddad, *Planar radial mean bodies are convex* (`arXiv:2412.01475`),
complementing `Papers.arxiv_2412_01475.erratum_prop_GZXray_counterexample` in `XRay.lean`.

## Main declarations

- `Papers.arxiv_2412_01475.erratum_eq_norm_psum_counterexample`: on `stdTriangle2` with
  $z = ((0, 1), (1, -1))$, $p = -1/2$, and $x = (0, 1) \in C_Z$, the true radial mean functional
  equals $64 / 9$, whereas the printed formula in `\label{eq_norm_psum}` / `\label{eq_def_fZ}`
  gives $1 / 36$.
- `Papers.arxiv_2412_01475.erratum_eq_decomposition_X_counterexample`: on `stdTriangle2` with
  $z = ((0, 1), (1, -1))$, $p = -1/2$, and $x = (-1, 2) \in C_Z'$, the boundary integral without
  reciprocals in `\label{eq_decomposition_X}` equals $\frac{4}{3}\sqrt{2}$, disagreeing with the
  true piecewise-linear integral $\frac{2}{3}\sqrt{2}$ and with the printed left-hand side.
- `Papers.arxiv_2412_01475.erratum_prop_cone_union_vertex_pentagon`: the convex pentagon with
  vertices $(0, 0), (2, 0), (4, 1), (1, 3), (-1, 1)$ satisfies `IsPolygonBoundary` and
  `HasNoOppositeParallelSides`, yet its diagonal $q_2 - q_4 = (5, 0)$ is parallel to its side
  $q_1 - q_0 = (2, 0)$, witnessing the gap in the line-517 proof step of Proposition
  `\label{prop_cone_union_vertex}`.

## Source correspondence

Corresponds to `README.md#formalization-notes` and `paper.tex`
(`arXiv:2412.01475`):
- Eqs. `\label{eq_norm_psum}` and `\label{eq_def_fZ}` (lines 246, 251).
- Eq. `\label{eq_decomposition_X}` (lines 308–313).
- Proposition `\label{prop_cone_union_vertex}`, proof step at line 517.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2412_01475

open Convex

section ErrataCounterexamples

/-- Two-dimensional Lebesgue area of the standard right triangle `stdTriangle2` equals $1 / 2$. -/
private lemma volumeReal_stdTriangle2 : volume.real stdTriangle2 = 1 / 2 := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hS_eq : S = c +ᵥ ((1 / 2 : ℝ) • symmUnitCube 2) := by
    ext x
    simp only [S, mem_ofPred_eq, Set.mem_Icc, mem_vadd_set, mem_smul_set, mem_symmUnitCube_iff]
    constructor
    · rintro ⟨⟨hx0, hx0'⟩, ⟨hx1, hx1'⟩⟩
      refine ⟨WithLp.toLp 2 ![x 0 - 1 / 2, x 1 - 1 / 2],
        ⟨WithLp.toLp 2 ![2 * x 0 - 1, 2 * x 1 - 1], ?_, ?_⟩, ?_⟩
      · intro i; fin_cases i <;> simp [abs_le] <;> constructor <;> linarith
      · ext i; fin_cases i <;> simp <;> ring
      · ext i; fin_cases i <;> simp [vadd_eq_add, c]
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have h0 : |y 0| ≤ 1 := hy 0
      have h1 : |y 1| ≤ 1 := hy 1
      rw [abs_le] at h0 h1
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hvol_S : volume.real S = 1 := by
    rw [hS_eq, measureReal_def, measure_vadd, Measure.addHaar_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
      show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 from finrank_euclideanSpace_fin,
      volumeReal_symmUnitCube]
    norm_num
  let T' : Set (EuclideanSpace ℝ (Fin 2)) := a +ᵥ ((-1 : ℝ) • stdTriangle2)
  have hT'_pre : T' = (fun x : EuclideanSpace ℝ (Fin 2) ↦ a - x) ⁻¹' stdTriangle2 := by
    ext x
    simp only [T', mem_vadd_set, mem_smul_set, mem_preimage, vadd_eq_add, neg_one_smul]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa [sub_eq_add_neg] using hy
    · intro hx
      exact ⟨-(a - x), ⟨a - x, hx, rfl⟩, by abel⟩
  have hT'_mem : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ T' ↔ x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0 + x 1 := fun x ↦ by
    rw [hT'_pre, mem_preimage, mem_stdTriangle2]
    simp only [PiLp.sub_apply, a, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
  have hunion : stdTriangle2 ∪ T' = S := by
    ext x
    simp only [mem_union, mem_stdTriangle2, hT'_mem, S, mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro (⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩) <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩⟩
      rcases le_total (x 0 + x 1) 1 with hle | hge
      · exact Or.inl ⟨h0, h1, hle⟩
      · exact Or.inr ⟨h0', h1', hge⟩
  have hinter_sub : stdTriangle2 ∩ T' ⊆ frontier stdTriangle2 := by
    intro x ⟨hxT, hxT'⟩
    refine ⟨subset_closure hxT, fun hx_int ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
    set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0 + ε / 4, x 1 + ε / 4]
    have hy_ball : y ∈ ball x ε := by
      rw [mem_ball, dist_eq_norm]
      have hsq : ‖y - x‖ ^ 2 < ε ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [y, Real.norm_eq_abs, abs_of_pos hε]; nlinarith
      nlinarith [norm_nonneg (y - x)]
    have hyT := mem_stdTriangle2.mp (interior_subset (hball hy_ball))
    have hxs1 := (hT'_mem x).mp hxT'
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one] at hyT
    linarith [hyT.2.2, hxs1.2.2]
  have hvol_inter : volume.real (stdTriangle2 ∩ T') = 0 := by
    rw [measureReal_def,
      measure_mono_null hinter_sub (isConvexBody_stdTriangle2.convex.addHaar_frontier volume)]
    simp
  have hvol_T'_eq : volume T' = volume stdTriangle2 := by
    rw [measure_vadd, Measure.addHaar_smul]; simp
  have hvol_T' : volume.real T' = volume.real stdTriangle2 := by
    rw [measureReal_def, hvol_T'_eq, ← measureReal_def]
  have hT'_meas : MeasurableSet T' := by
    rw [hT'_pre]
    exact (isConvexBody_stdTriangle2.isClosed.preimage
      (continuous_const.sub continuous_id)).measurableSet
  have hT'_fin : volume T' ≠ ⊤ := hvol_T'_eq ▸ isConvexBody_stdTriangle2.volume_ne_top
  have hadd := measureReal_union_add_inter (μ := volume) hT'_meas
    isConvexBody_stdTriangle2.volume_ne_top hT'_fin
  rw [hunion, hvol_S, hvol_inter, hvol_T'] at hadd
  linarith

/-- Explicit alternating generating family $z_1 = (0, 1)$, $z_2 = (1, -1)$ for `stdTriangle2`. -/
private def stdTriGen : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, -1]]

/-- `stdTriangle2` is generated by `stdTriGen` in the direction $(-1, 2)$. -/
private lemma stdTriGen_isGeneratedByInDir :
    IsGeneratedByInDir stdTriangle2 stdTriGen (WithLp.toLp 2 ![-1, 2]) := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 2]
  have hz_alt : IsAlternating stdTriGen := by
    refine ⟨fun j h0 ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases j
      · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0; simp [stdTriGen] at this
      · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [stdTriGen] at this
    · obtain rfl : j = 0 := by omega
      rw [pow_zero, one_mul, inner_rotLeft_eq_det]; simp [stdTriGen]
  have hz_or : IsOrientedWith stdTriGen x := fun i ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp [stdTriGen, x, rotRight_apply_zero, rotRight_apply_one]
  let P : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  have hP_eq : altPolygonCycle stdTriGen = P := by
    funext k
    have hv0 : altVertex stdTriGen ⟨0, by omega⟩ = WithLp.toLp 2 ![0, 0] := by
      ext i; fin_cases i <;> simp [altVertex_zero]
    have hv1 : altVertex stdTriGen ⟨1, by omega⟩ = WithLp.toLp 2 ![0, 1] := by
      rw [altVertex_succ stdTriGen (j := 0) (by omega), hv0]
      ext i; fin_cases i <;> simp [stdTriGen]
    have hv2 : altVertex stdTriGen ⟨2, by omega⟩ = WithLp.toLp 2 ![1, 0] := by
      rw [altVertex_succ stdTriGen (j := 1) (by omega), hv1]
      ext i; fin_cases i <;> simp [stdTriGen]
    fin_cases k
    · change altVertex stdTriGen (altCycleIdx 2 ⟨0, by omega⟩) = P 0
      rw [show altCycleIdx 2 ⟨0, by omega⟩ = ⟨0, by omega⟩ by simp [altCycleIdx_def], hv0]; rfl
    · change altVertex stdTriGen (altCycleIdx 2 ⟨1, by omega⟩) = P 1
      rw [show altCycleIdx 2 ⟨1, by omega⟩ = ⟨2, by omega⟩ by simp [altCycleIdx_def], hv2]; rfl
    · change altVertex stdTriGen (altCycleIdx 2 ⟨2, by omega⟩) = P 2
      rw [show altCycleIdx 2 ⟨2, by omega⟩ = ⟨1, by omega⟩ by simp [altCycleIdx_def], hv1]; rfl
  have hpoly : IsPolygonBoundary stdTriangle2 (altPolygonCycle stdTriGen) := by
    rw [hP_eq]
    refine ⟨le_rfl, isConvexBody_stdTriangle2, ?_, ?_, ?_, ?_⟩
    · refine Subset.antisymm ?_ (convexHull_min (by
        rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [P, mem_stdTriangle2])
        isConvexBody_stdTriangle2.convex)
      intro v hv; rw [mem_stdTriangle2] at hv
      have hp0 : P 0 ∈ convexHull ℝ (range P) := subset_convexHull ℝ _ ⟨0, rfl⟩
      have hp1 : P 1 ∈ convexHull ℝ (range P) := subset_convexHull ℝ _ ⟨1, rfl⟩
      have hp2 : P 2 ∈ convexHull ℝ (range P) := subset_convexHull ℝ _ ⟨2, rfl⟩
      rcases eq_or_lt_of_le (add_nonneg hv.1 hv.2.1) with hs0 | hs_pos
      · have hveq : v = P 0 := by
          ext i; fin_cases i <;> simp [P, show v 0 = 0 by linarith, show v 1 = 0 by linarith]
        rwa [hveq]
      · set s : ℝ := v 0 + v 1
        have hm := convex_convexHull ℝ (range P) hp1 hp2 (div_nonneg hv.1 hs_pos.le)
          (div_nonneg hv.2.1 hs_pos.le) (by rw [← add_div, div_self hs_pos.ne'])
        have hcomb := convex_convexHull ℝ (range P) hp0 hm (sub_nonneg.mpr hv.2.2) hs_pos.le
          (sub_add_cancel 1 s)
        have hveq : (1 - s) • P 0 + s • ((v 0 / s) • P 1 + (v 1 / s) • P 2) = v := by
          ext i; fin_cases i
          · simp [P, mul_div_cancel₀ (v 0) hs_pos.ne']
          · simp [P, mul_div_cancel₀ (v 1) hs_pos.ne']
        rwa [hveq] at hcomb
    · intro i h; fin_cases i
      · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
        simp [P, nextFin_def] at this
      · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
        simp [P, nextFin_def] at this
      · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
        simp [P, nextFin_def] at this
    · have hint : interior stdTriangle2 =
          {v : EuclideanSpace ℝ (Fin 2) | 0 < v 0 ∧ 0 < v 1 ∧ v 0 + v 1 < 1} := by
        refine Subset.antisymm ?_ (interior_maximal (fun v hv ↦ ⟨hv.1.le, hv.2.1.le, hv.2.2.le⟩) ?_)
        · intro v hv
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior v hv
          have hsub : ball v ε ⊆ stdTriangle2 := hball.trans interior_subset
          have hmem_sq : ∀ w : EuclideanSpace ℝ (Fin 2),
              (w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2 < ε ^ 2 → w ∈ stdTriangle2 := fun w hsq ↦
            hsub <| by
              rw [mem_ball, dist_eq_norm]
              have hns : ‖w - v‖ ^ 2 < ε ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
                simpa [Real.norm_eq_abs, sq_abs] using hsq
              nlinarith [norm_nonneg (w - v)]
          have h0 := (hmem_sq (WithLp.toLp 2 ![v 0 - ε / 2, v 1]) (by simp; nlinarith)).1
          have h1 := (hmem_sq (WithLp.toLp 2 ![v 0, v 1 - ε / 2]) (by simp; nlinarith)).2.1
          have h2 := (hmem_sq (WithLp.toLp 2 ![v 0 + ε / 4, v 1 + ε / 4]) (by simp; nlinarith)).2.2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
          exact ⟨by linarith, by linarith, by linarith⟩
        · have hc0 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) :=
            (EuclideanSpace.proj (0 : Fin 2)).continuous
          have hc1 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
            (EuclideanSpace.proj (1 : Fin 2)).continuous
          rw [show {v : EuclideanSpace ℝ (Fin 2) | 0 < v 0 ∧ 0 < v 1 ∧ v 0 + v 1 < 1} =
              {v | 0 < v 0} ∩ ({v | 0 < v 1} ∩ {v | v 0 + v 1 < 1}) by ext v; simp]
          exact (isOpen_lt continuous_const hc0).inter
            ((isOpen_lt continuous_const hc1).inter (isOpen_lt (hc0.add hc1) continuous_const))
      rw [frontier, isConvexBody_stdTriangle2.isClosed.closure_eq, hint]
      ext v; simp only [Set.mem_sdiff, mem_stdTriangle2, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨⟨hv0, hv1, hsum⟩, hnot⟩
        have hbd : v 0 = 0 ∨ v 1 = 0 ∨ v 0 + v 1 = 1 := by
          by_contra h; push Not at h
          exact hnot ⟨lt_of_le_of_ne hv0 (Ne.symm h.1),
            lt_of_le_of_ne hv1 (Ne.symm h.2.1), lt_of_le_of_ne hsum h.2.2⟩
        rcases hbd with h0 | h1 | h12
        · refine ⟨2, v 1, 1 - v 1, hv1, by linarith, by ring, ?_⟩
          ext i; fin_cases i <;> simp [P, nextFin_def, h0]
        · refine ⟨0, 1 - v 0, v 0, by linarith, hv0, by ring, ?_⟩
          ext i; fin_cases i <;> simp [P, nextFin_def, h1]
        · refine ⟨1, v 0, v 1, hv0, hv1, h12, ?_⟩
          ext i; fin_cases i <;> simp [P, nextFin_def]
      · rintro ⟨i, a, b, ha, hb, hab, rfl⟩; fin_cases i
        · exact ⟨⟨by simp [P, nextFin_def, hb], by simp [P, nextFin_def],
            by simp [P, nextFin_def]; linarith⟩, fun h ↦ by simp [P, nextFin_def] at h⟩
        · exact ⟨⟨by simp [P, nextFin_def, ha], by simp [P, nextFin_def, hb],
            by simp [P, nextFin_def]; linarith⟩, fun h ↦ by simp [P, nextFin_def] at h; linarith⟩
        · exact ⟨⟨by simp [P, nextFin_def], by simp [P, nextFin_def, ha],
            by simp [P, nextFin_def]; linarith⟩, fun h ↦ by simp [P, nextFin_def] at h⟩
    · intro i j hij; rw [Set.disjoint_left]
      rintro v ⟨a, b, ha, hb, -, rfl⟩ ⟨c, d, hc, hd, -, hEq⟩
      have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hEq
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hEq
      fin_cases i <;> fin_cases j <;>
        first | exact hij rfl | (simp [P, nextFin_def] at h0 h1; linarith)
  exact ⟨le_rfl, hz_alt, hz_or, hpoly⟩

private lemma stdTriGen_normal_zero :
    altNormal stdTriGen 0 (by omega) = WithLp.toLp 2 ![0, 1] := by
  have hw0 : altSide stdTriGen 0 (by omega) = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> simp [altSide_def, stdTriGen]
  have hLw0 : rotLeft (altSide stdTriGen 0 (by omega)) = WithLp.toLp 2 ![0, 1] := by
    rw [hw0]; ext i; fin_cases i <;> simp [rotLeft_apply_zero, rotLeft_apply_one]
  have hdet : ⟪rotLeft (stdTriGen ⟨0 + 1, by omega⟩), stdTriGen ⟨0, by omega⟩⟫ = 1 := by
    rw [inner_rotLeft_eq_det]; simp [stdTriGen]
  rw [altNormal_def, hdet, hLw0]; simp

private lemma stdTriGen_alpha_zero : altAlpha stdTriGen 0 (by omega) = 1 := by
  rw [altAlpha_def]
  have ha0 : altCoeffAExt stdTriGen 0 = 0 := by simp [altCoeffAExt_def]
  have ha1 : altCoeffAExt stdTriGen 1 = 0 := by simp [altCoeffAExt_def]
  rw [ha0, ha1, inner_rotLeft_eq_det]
  simp [stdTriGen]

/-- **Verified counterexample to the literal prefactor in source Eqs. `\label{eq_norm_psum}` and
`\label{eq_def_fZ}`**: on the standard right triangle `stdTriangle2` generated by
$z = ((0, 1), (1, -1))$ with $p = -1/2 \in (-1, 0)$ and $x = (0, 1) \in C_Z$, the true radial mean
functional value is $\|x\|_{R_{-1/2} K} = 64 / 9$, whereas the printed formula
$\left(\frac{p + 1}{p + 2} |K|_2 \sum_j \alpha_j \langle n_j, x \rangle^{-p}\right)^{-1/p}$
evaluates to $1 / 36 \ne 64 / 9$. -/
theorem erratum_eq_norm_psum_counterexample :
    let K := stdTriangle2
    let z : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, -1]]
    let p : ℝ := -1 / 2
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    IsGeneratedBy K z ∧ HasNoOppositeParallelSides K ∧ -1 < p ∧ p < 0 ∧ x ∈ altCone z ∧
      radialMeanNorm K p x = 64 / 9 ∧
      (((p + 1) / (p + 2)) * volume.real K *
        ∑ j : Fin 1, altAlpha z j.1 (by omega) *
          ⟪altNormal z j.1 (by omega), x⟫ ^ (-p)) ^ (-p⁻¹) = 1 / 36 ∧
      radialMeanNorm K p x ≠
        (((p + 1) / (p + 2)) * volume.real K *
          ∑ j : Fin 1, altAlpha z j.1 (by omega) *
            ⟪altNormal z j.1 (by omega), x⟫ ^ (-p)) ^ (-p⁻¹) := by
  intro K z p x
  have hgen : IsGeneratedBy K z := ⟨WithLp.toLp 2 ![-1, 2], stdTriGen_isGeneratedByInDir⟩
  have hnop : HasNoOppositeParallelSides K := hasNoOppositeParallelSides_stdTriangle2
  have hp1 : -1 < p := by norm_num [p]
  have hp0 : p < 0 := by norm_num [p]
  have hx_cone : x ∈ altCone z := by
    refine ⟨fun h0 ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0; simp [x] at this, fun i ↦ ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp [z, x, rotLeft_apply_zero, rotLeft_apply_one]
  have hinner : ⟪altNormal stdTriGen 0 (by omega), x⟫ = 1 := by
    rw [stdTriGen_normal_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    simp [x]
  have hsum : ∑ j : Fin 1, altAlpha z j.1 (by omega) *
      ⟪altNormal z j.1 (by omega), x⟫ ^ (-p) = 1 := by
    rw [Fin.sum_univ_one]
    change altAlpha stdTriGen 0 (by omega) * ⟪altNormal stdTriGen 0 (by omega), x⟫ ^ (-p) = 1
    rw [stdTriGen_alpha_zero, hinner, Real.one_rpow, mul_one]
  have htrue : radialMeanNorm K p x = 64 / 9 := by
    rw [radialMeanNorm_eq_altFunF hgen hnop hp1 (by norm_num [p]) hx_cone, altFunF_def,
      volumeReal_stdTriangle2, hsum, mul_one]
    norm_num [p]
  have hprinted : (((p + 1) / (p + 2)) * volume.real K *
      ∑ j : Fin 1, altAlpha z j.1 (by omega) *
        ⟪altNormal z j.1 (by omega), x⟫ ^ (-p)) ^ (-p⁻¹) = 1 / 36 := by
    rw [volumeReal_stdTriangle2, hsum, mul_one]
    norm_num [p]
  exact ⟨hgen, hnop, hp1, hp0, hx_cone, htrue, hprinted, by rw [htrue, hprinted]; norm_num⟩

/-- **Verified counterexample to the missing reciprocals in Eq. `\label{eq_decomposition_X}`**:
on `stdTriangle2` with $z = ((0, 1), (1, -1))$, $p = -1/2$, and $x = (-1, 2) \in C_Z'$, we have
$\langle x, n_0 \rangle = 2$. The boundary integral without reciprocals
$\langle L z_0, x \rangle \int_0^1 (s \langle x, n_0 \rangle)^{1+p}\,ds +
\langle L z_1, x \rangle \int_0^1 (s \langle x, n_0 \rangle)^{1+p}\,ds$ equals
$\frac{4}{3} \sqrt{2}$, which disagrees with the true piecewise-linear integral
$(p + 1)|K|_2 f_Z(x) = \frac{2}{3} \sqrt{2}$, with the printed left-hand side evaluated on $f_Z$
($16 \sqrt{2}$), and with $\frac{p+2}{(p+1)|K|_2} f_Z^{\text{printed}}(x) = \sqrt{2}$. -/
theorem erratum_eq_decomposition_X_counterexample :
    let K := stdTriangle2
    let z : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, -1]]
    let p : ℝ := -1 / 2
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 2]
    let printedBoundary : ℝ :=
      ⟪rotLeft (z 0), x⟫ * (∫ s in (0 : ℝ)..1, (s * ⟪x, altNormal z 0 (by omega)⟫) ^ (1 + p)) +
      ⟪rotLeft (z 1), x⟫ * (∫ s in (0 : ℝ)..1, (s * ⟪x, altNormal z 0 (by omega)⟫) ^ (1 + p))
    IsGeneratedByInDir K z x ∧ HasNoOppositeParallelSides K ∧ -1 < p ∧ p < 0 ∧
      x ∈ altOpenCone z ∧
      printedBoundary = (4 / 3) * Real.sqrt 2 ∧
      (p + 1) * volume.real K * altFunF K z p x = (2 / 3) * Real.sqrt 2 ∧
      printedBoundary ≠ (p + 1) * volume.real K * altFunF K z p x ∧
      printedBoundary ≠ ((p + 2) / ((p + 1) * volume.real K)) * altFunF K z p x ∧
      printedBoundary ≠
        ((p + 2) / ((p + 1) * volume.real K)) *
          (((p + 1) / (p + 2)) * volume.real K *
            (altAlpha z 0 (by omega) * ⟪altNormal z 0 (by omega), x⟫ ^ (-p))) := by
  intro K z p x printedBoundary
  have hgenDir : IsGeneratedByInDir K z x := stdTriGen_isGeneratedByInDir
  have hnop : HasNoOppositeParallelSides K := hasNoOppositeParallelSides_stdTriangle2
  have hp1 : -1 < p := by norm_num [p]
  have hp0 : p < 0 := by norm_num [p]
  have hnx : ⟪x, altNormal stdTriGen 0 (by omega)⟫ = 2 := by
    rw [stdTriGen_normal_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    simp [x]
  have hx_open : x ∈ altOpenCone z := by
    refine ⟨fun h0 ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0; simp [x] at this, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    change 0 < ⟪x, altNormal stdTriGen 0 (by omega)⟫
    rw [hnx]; norm_num
  have hLz0 : ⟪rotLeft (z 0), x⟫ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [z, x, rotLeft_apply_zero, rotLeft_apply_one]
  have hLz1 : ⟪rotLeft (z 1), x⟫ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [z, x, rotLeft_apply_zero, rotLeft_apply_one]; norm_num
  have hint : ∫ s in (0 : ℝ)..1, (s * (2 : ℝ)) ^ (1 + p) = (2 / 3) * Real.sqrt 2 := by
    have hcongr : Set.EqOn (fun s : ℝ ↦ (s * (2 : ℝ)) ^ (1 + p))
        (fun s : ℝ ↦ s ^ (1 / 2 : ℝ) * Real.sqrt 2) (Set.uIcc 0 1) := by
      intro s hs; rw [Set.uIcc_of_le zero_le_one] at hs
      dsimp only
      rw [show (1 : ℝ) + p = 1 / 2 by norm_num [p], Real.mul_rpow hs.1 (by norm_num),
        Real.sqrt_eq_rpow]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2))]
    norm_num
  have hpb : printedBoundary = (4 / 3) * Real.sqrt 2 := by
    change ⟪rotLeft (z 0), x⟫ *
        (∫ s in (0 : ℝ)..1, (s * ⟪x, altNormal stdTriGen 0 (by omega)⟫) ^ (1 + p)) +
      ⟪rotLeft (z 1), x⟫ *
        (∫ s in (0 : ℝ)..1, (s * ⟪x, altNormal stdTriGen 0 (by omega)⟫) ^ (1 + p)) = _
    rw [hLz0, hLz1, hnx, hint]; ring
  have htrue_f : altFunF K z p x = (8 / 3) * Real.sqrt 2 := by
    rw [altFunF_def, volumeReal_stdTriangle2, Fin.sum_univ_one]
    change ((p + 1) * (p + 2) * (1 / 2))⁻¹ *
      (altAlpha stdTriGen 0 (by omega) * ⟪altNormal stdTriGen 0 (by omega), x⟫ ^ (-p)) = _
    rw [stdTriGen_alpha_zero, real_inner_comm, hnx, show -p = (1 / 2 : ℝ) by norm_num [p],
      ← Real.sqrt_eq_rpow]
    norm_num [p]
  have htrue_lhs : (p + 1) * volume.real K * altFunF K z p x = (2 / 3) * Real.sqrt 2 := by
    rw [volumeReal_stdTriangle2, htrue_f]; norm_num [p]; ring
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨hgenDir, hnop, hp1, hp0, hx_open, hpb, htrue_lhs, ?_, ?_, ?_⟩
  · rw [hpb, htrue_lhs]; linarith
  · rw [hpb, volumeReal_stdTriangle2, htrue_f]; norm_num [p]; linarith
  · rw [hpb, volumeReal_stdTriangle2]
    change (4 / 3) * Real.sqrt 2 ≠
      ((p + 2) / ((p + 1) * (1 / 2))) *
        (((p + 1) / (p + 2)) * (1 / 2) *
          (altAlpha stdTriGen 0 (by omega) * ⟪altNormal stdTriGen 0 (by omega), x⟫ ^ (-p)))
    rw [stdTriGen_alpha_zero, real_inner_comm, hnx, show -p = (1 / 2 : ℝ) by norm_num [p],
      ← Real.sqrt_eq_rpow]
    norm_num [p]; linarith

/-- Explicit convex pentagon witness with vertices
$(0, 0), (2, 0), (4, 1), (1, 3), (-1, 1)$. -/
private def pentagon5 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 1 ∧ x 0 - 2 * x 1 ≤ 2 ∧ 2 * x 0 + 3 * x 1 ≤ 11 ∧
    -x 0 + x 1 ≤ 2 ∧ 0 ≤ x 0 + x 1}

private def pentagon5Verts : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => WithLp.toLp 2 ![0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![2, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![4, 1]
  | ⟨3, _⟩ => WithLp.toLp 2 ![1, 3]
  | ⟨4, _⟩ => WithLp.toLp 2 ![-1, 1]

private lemma isClosed_pentagon5 : IsClosed pentagon5 := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  rw [show pentagon5 =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1} ∩
      ({x | x 0 - 2 * x 1 ≤ 2} ∩
      ({x | 2 * x 0 + 3 * x 1 ≤ 11} ∩
      ({x | -x 0 + x 1 ≤ 2} ∩ {x | 0 ≤ x 0 + x 1}))) by ext x; simp [pentagon5]]
  refine (isClosed_le continuous_const hc1).inter ?_
  refine (isClosed_le (hc0.sub (continuous_const.mul hc1)) continuous_const).inter ?_
  refine (isClosed_le ((continuous_const.mul hc0).add (continuous_const.mul hc1))
    continuous_const).inter ?_
  exact (isClosed_le (hc0.neg.add hc1) continuous_const).inter
    (isClosed_le continuous_const (hc0.add hc1))

private lemma interior_pentagon5 :
    interior pentagon5 =
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1 ∧ x 0 - 2 * x 1 < 2 ∧
        2 * x 0 + 3 * x 1 < 11 ∧ -x 0 + x 1 < 2 ∧ 0 < x 0 + x 1} := by
  refine Subset.antisymm ?_ (interior_maximal
    (fun x hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.1.le, hx.2.2.2.2.le⟩) ?_)
  · intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hsub : ball x ε ⊆ pentagon5 := hball.trans interior_subset
    have hmem : ∀ a b : ℝ, a ^ 2 + b ^ 2 < ε ^ 2 →
        WithLp.toLp 2 ![x 0 + a, x 1 + b] ∈ pentagon5 := fun a b hsq ↦ hsub <| by
      rw [mem_ball, dist_eq_norm]
      have hns : ‖WithLp.toLp 2 ![x 0 + a, x 1 + b] - x‖ ^ 2 < ε ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simpa [Real.norm_eq_abs, sq_abs] using hsq
      nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0 + a, x 1 + b] - x)]
    have h1 := (hmem 0 (-ε / 2) (by nlinarith)).1
    have h2 := (hmem (ε / 2) 0 (by nlinarith)).2.1
    have h3 := (hmem (ε / 4) (ε / 4) (by nlinarith)).2.2.1
    have h4 := (hmem (-ε / 4) (ε / 4) (by nlinarith)).2.2.2.1
    have h5 := (hmem (-ε / 4) (-ε / 4) (by nlinarith)).2.2.2.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3 h4 h5
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    rw [show {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1 ∧ x 0 - 2 * x 1 < 2 ∧
        2 * x 0 + 3 * x 1 < 11 ∧ -x 0 + x 1 < 2 ∧ 0 < x 0 + x 1} =
        {x | 0 < x 1} ∩ ({x | x 0 - 2 * x 1 < 2} ∩ ({x | 2 * x 0 + 3 * x 1 < 11} ∩
        ({x | -x 0 + x 1 < 2} ∩ {x | 0 < x 0 + x 1}))) by ext x; simp]
    refine (isOpen_lt continuous_const hc1).inter ?_
    refine (isOpen_lt (hc0.sub (continuous_const.mul hc1)) continuous_const).inter ?_
    refine (isOpen_lt ((continuous_const.mul hc0).add (continuous_const.mul hc1))
      continuous_const).inter ?_
    exact (isOpen_lt (hc0.neg.add hc1) continuous_const).inter
      (isOpen_lt continuous_const (hc0.add hc1))

private lemma isConvexBody_pentagon5 : IsConvexBody pentagon5 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    exact ⟨by change 0 ≤ a * x 1 + b * y 1; nlinarith [hx.1, hy.1],
      by change (a * x 0 + b * y 0) - 2 * (a * x 1 + b * y 1) ≤ 2; nlinarith [hx.2.1, hy.2.1],
      by change 2 * (a * x 0 + b * y 0) + 3 * (a * x 1 + b * y 1) ≤ 11
         nlinarith [hx.2.2.1, hy.2.2.1],
      by change -(a * x 0 + b * y 0) + (a * x 1 + b * y 1) ≤ 2
         nlinarith [hx.2.2.2.1, hy.2.2.2.1],
      by change 0 ≤ (a * x 0 + b * y 0) + (a * x 1 + b * y 1)
         nlinarith [hx.2.2.2.2, hy.2.2.2.2]⟩
  · refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 6).of_isClosed_subset
      isClosed_pentagon5 fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff]
    have hx0_lo : -1 ≤ x 0 := by linarith [hx.2.2.2.1, hx.2.2.2.2]
    have hx0_hi : x 0 ≤ 4 := by linarith [hx.2.1, hx.2.2.1]
    have hx1_lo : 0 ≤ x 1 := hx.1
    have hx1_hi : x 1 ≤ 3 := by linarith [hx.2.2.1, hx.2.2.2.1]
    have hns : ‖x‖ ^ 2 ≤ 6 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg x]
  · refine ⟨WithLp.toLp 2 ![1, 1], ?_⟩
    rw [interior_pentagon5]; norm_num

private lemma mem_convexHull_three {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {u v w : E} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1) :
    a • u + b • v + c • w ∈ convexHull ℝ S := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hc1 : c = 1 := by linarith
    simpa [ha0, hb0, hc1] using subset_convexHull ℝ S hw
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have hm := convex_convexHull ℝ S (subset_convexHull ℝ S hu) (subset_convexHull ℝ S hv)
      (div_nonneg ha hab_pos.le) (div_nonneg hb hab_pos.le) (by rw [← add_div, div_self hab])
    have hcomb := convex_convexHull ℝ S hm (subset_convexHull ℝ S hw) hab_pos.le hc hsum
    have heq : (a + b) • ((a / (a + b)) • u + (b / (a + b)) • v) + c • w =
        a • u + b • v + c • w := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ a hab, mul_div_cancel₀ b hab]
    rwa [heq] at hcomb

private lemma isPolygonBoundary_pentagon5 : IsPolygonBoundary pentagon5 pentagon5Verts := by
  refine ⟨by omega, isConvexBody_pentagon5, ?_, ?_, ?_, ?_⟩
  · refine Subset.antisymm ?_ (convexHull_min (by
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [pentagon5Verts])
      isConvexBody_pentagon5.convex)
    intro x hx
    have hv : ∀ i : Fin 5, pentagon5Verts i ∈ range pentagon5Verts := fun i ↦ ⟨i, rfl⟩
    by_cases h1 : 4 * x 1 ≤ x 0
    · have hmem := mem_convexHull_three (hv 0) (hv 1) (hv 2)
        (a := (2 - (x 0 - 2 * x 1)) / 2) (b := (x 0 - 4 * x 1) / 2) (c := x 1)
        (by linarith [hx.2.1]) (by linarith) hx.1 (by ring)
      convert hmem using 1; ext i; fin_cases i <;> simp [pentagon5Verts]; ring
    · by_cases h2 : x 1 ≤ 3 * x 0
      · have hmem := mem_convexHull_three (hv 0) (hv 2) (hv 3)
          (a := (11 - (2 * x 0 + 3 * x 1)) / 11) (b := (3 * x 0 - x 1) / 11)
          (c := (4 * x 1 - x 0) / 11)
          (by linarith [hx.2.2.1]) (by linarith) (by linarith) (by ring)
        convert hmem using 1; ext i; fin_cases i <;> simp [pentagon5Verts] <;> ring
      · have hmem := mem_convexHull_three (hv 0) (hv 3) (hv 4)
          (a := (2 - (-x 0 + x 1)) / 2) (b := (x 0 + x 1) / 4) (c := (x 1 - 3 * x 0) / 4)
          (by linarith [hx.2.2.2.1]) (by linarith [hx.2.2.2.2]) (by linarith) (by ring)
        convert hmem using 1; ext i; fin_cases i <;> simp [pentagon5Verts] <;> ring
  · intro i h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    fin_cases i <;> simp [pentagon5Verts, nextFin_def] at h0
    norm_num at h0
  · rw [frontier, isClosed_pentagon5.closure_eq, interior_pentagon5]
    ext x; simp only [Set.mem_sdiff, pentagon5, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, hnot⟩
      have hbd : x 1 = 0 ∨ x 0 - 2 * x 1 = 2 ∨ 2 * x 0 + 3 * x 1 = 11 ∨
          -x 0 + x 1 = 2 ∨ x 0 + x 1 = 0 := by
        by_contra h; push Not at h
        exact hnot ⟨lt_of_le_of_ne h1 (Ne.symm h.1), lt_of_le_of_ne h2 h.2.1,
          lt_of_le_of_ne h3 h.2.2.1, lt_of_le_of_ne h4 h.2.2.2.1,
          lt_of_le_of_ne h5 (Ne.symm h.2.2.2.2)⟩
      rcases hbd with heq | heq | heq | heq | heq
      · refine ⟨0, 1 - x 0 / 2, x 0 / 2, by linarith, by linarith, by ring, ?_⟩
        ext i; fin_cases i <;> simp [pentagon5Verts, nextFin_def, heq]
      · refine ⟨1, 1 - x 1, x 1, by linarith, by linarith, by ring, ?_⟩
        ext i; fin_cases i <;> simp [pentagon5Verts, nextFin_def]; linarith
      · refine ⟨2, (3 - x 1) / 2, (x 1 - 1) / 2, by linarith, by linarith, by ring, ?_⟩
        ext i; fin_cases i <;> simp [pentagon5Verts, nextFin_def] <;> linarith
      · refine ⟨3, (x 0 + 1) / 2, (1 - x 0) / 2, by linarith, by linarith, by ring, ?_⟩
        ext i; fin_cases i <;> simp [pentagon5Verts, nextFin_def] <;> linarith
      · refine ⟨4, x 1, 1 - x 1, by linarith, by linarith, by ring, ?_⟩
        ext i; fin_cases i <;> simp [pentagon5Verts, nextFin_def]; linarith
    · rintro ⟨i, a, b, ha, hb, hab, rfl⟩
      fin_cases i
      · exact ⟨⟨by simp [pentagon5Verts, nextFin_def],
          by simp [pentagon5Verts, nextFin_def]; linarith,
          by simp [pentagon5Verts, nextFin_def]; linarith,
          by simp [pentagon5Verts, nextFin_def]; linarith,
          by simp [pentagon5Verts, nextFin_def]; linarith⟩,
          fun h ↦ by simp [pentagon5Verts, nextFin_def] at h⟩
      · exact ⟨⟨by simp [pentagon5Verts, nextFin_def]; linarith,
          by simp [pentagon5Verts, nextFin_def]; linarith,
          by simp [pentagon5Verts, nextFin_def]; linarith,
          by simp [pentagon5Verts, nextFin_def]; linarith,
          by simp [pentagon5Verts, nextFin_def]; linarith⟩,
          fun h ↦ by simp [pentagon5Verts, nextFin_def] at h; linarith⟩
      · exact ⟨⟨by simp [pentagon5Verts, nextFin_def]; linarith,
          by simp [pentagon5Verts, nextFin_def]; linarith,
          by simp [pentagon5Verts, nextFin_def]; linarith,
          by simp [pentagon5Verts, nextFin_def]; linarith,
          by simp [pentagon5Verts, nextFin_def]; linarith⟩,
          fun h ↦ by simp [pentagon5Verts, nextFin_def] at h; linarith⟩
      · exact ⟨⟨by simp [pentagon5Verts, nextFin_def]; linarith,
          by simp [pentagon5Verts, nextFin_def]; linarith,
          by simp [pentagon5Verts, nextFin_def]; linarith,
          by simp [pentagon5Verts, nextFin_def]; linarith,
          by simp [pentagon5Verts, nextFin_def]; linarith⟩,
          fun h ↦ by simp [pentagon5Verts, nextFin_def] at h; linarith⟩
      · exact ⟨⟨by simp [pentagon5Verts, nextFin_def]; linarith,
          by simp [pentagon5Verts, nextFin_def]; linarith,
          by simp [pentagon5Verts, nextFin_def]; linarith,
          by simp [pentagon5Verts, nextFin_def]; linarith,
          by simp [pentagon5Verts, nextFin_def]⟩,
          fun h ↦ by simp [pentagon5Verts, nextFin_def] at h⟩
  · intro i j hij; rw [Set.disjoint_left]
    rintro x ⟨a, b, ha, hb, hab, rfl⟩ ⟨c, d, hc, hd, hcd, hEq⟩
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hEq
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hEq
    fin_cases i <;> fin_cases j <;>
      first | exact hij rfl | (simp [pentagon5Verts, nextFin_def] at h0 h1; linarith)

private lemma hasNoOppositeParallelSides_pentagon5 : HasNoOppositeParallelSides pentagon5 := by
  have hface_sub : ∀ {v : EuclideanSpace ℝ (Fin 2)} {q : EuclideanSpace ℝ (Fin 2)},
      q ∈ pentagon5 → (∀ x ∈ pentagon5, ⟪x, v⟫ ≤ ⟪q, v⟫) →
      (∀ x ∈ pentagon5, ⟪x, v⟫ = ⟪q, v⟫ → x = q) →
      ({x ∈ pentagon5 | ∀ y ∈ pentagon5, ⟪y, v⟫ ≤ ⟪x, v⟫}).Subsingleton := by
    intro v q hq hle huniq x₁ ⟨hx₁, hm₁⟩ x₂ ⟨hx₂, hm₂⟩
    rw [huniq x₁ hx₁ (le_antisymm (hle x₁ hx₁) (hm₁ q hq)),
      huniq x₂ hx₂ (le_antisymm (hle x₂ hx₂) (hm₂ q hq))]
  have hinner : ∀ x v : EuclideanSpace ℝ (Fin 2), ⟪x, v⟫ = x 0 * v 0 + x 1 * v 1 := fun x v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
  have hC0 : ∀ v : EuclideanSpace ℝ (Fin 2), v 0 < 0 → v 1 < v 0 →
      ({x ∈ pentagon5 | ∀ y ∈ pentagon5, ⟪y, v⟫ ≤ ⟪x, v⟫}).Subsingleton := fun v hv0 hv1 ↦ by
    refine hface_sub (q := pentagon5Verts 0)
      (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [pentagon5Verts])
      (fun x hx ↦ ?_) (fun x hx heq ↦ ?_)
    · rw [hinner, hinner]; simp only [pentagon5Verts, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hx.1, hx.2.2.2.2]
    · rw [hinner, hinner] at heq
      simp only [pentagon5Verts, Matrix.cons_val_zero, Matrix.cons_val_one] at heq
      have h1 : x 1 = 0 := by nlinarith [hx.1, hx.2.2.2.2]
      have h0 : x 0 = 0 := by nlinarith [hx.1, hx.2.2.2.2]
      ext i; fin_cases i <;> simp [pentagon5Verts, h0, h1]
  have hC2 : ∀ v : EuclideanSpace ℝ (Fin 2), 0 < 2 * v 0 + v 1 → -3 * v 0 + 2 * v 1 < 0 →
      ({x ∈ pentagon5 | ∀ y ∈ pentagon5, ⟪y, v⟫ ≤ ⟪x, v⟫}).Subsingleton := fun v ha hb ↦ by
    refine hface_sub (q := pentagon5Verts 2)
      (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [pentagon5Verts])
      (fun x hx ↦ ?_) (fun x hx heq ↦ ?_)
    · rw [hinner, hinner]; simp only [pentagon5Verts, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hid : 7 * (x 0 * v 0 + x 1 * v 1 - (4 * v 0 + 1 * v 1)) =
          (3 * v 0 - 2 * v 1) * (x 0 - 2 * x 1 - 2) +
          (2 * v 0 + v 1) * (2 * x 0 + 3 * x 1 - 11) := by ring
      nlinarith [hx.2.1, hx.2.2.1]
    · rw [hinner, hinner] at heq
      simp only [pentagon5Verts, Matrix.cons_val_zero, Matrix.cons_val_one] at heq
      have hid : 7 * (x 0 * v 0 + x 1 * v 1 - (4 * v 0 + 1 * v 1)) =
          (3 * v 0 - 2 * v 1) * (x 0 - 2 * x 1 - 2) +
          (2 * v 0 + v 1) * (2 * x 0 + 3 * x 1 - 11) := by ring
      have he1 : x 0 - 2 * x 1 = 2 := by nlinarith [hx.2.1, hx.2.2.1]
      have he2 : 2 * x 0 + 3 * x 1 = 11 := by nlinarith [hx.2.1, hx.2.2.1]
      ext i; fin_cases i <;> simp [pentagon5Verts] <;> linarith
  have hC3 : ∀ v : EuclideanSpace ℝ (Fin 2), 0 < v 0 + v 1 → 3 * v 0 < 2 * v 1 →
      ({x ∈ pentagon5 | ∀ y ∈ pentagon5, ⟪y, v⟫ ≤ ⟪x, v⟫}).Subsingleton := fun v ha hb ↦ by
    refine hface_sub (q := pentagon5Verts 3)
      (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [pentagon5Verts])
      (fun x hx ↦ ?_) (fun x hx heq ↦ ?_)
    · rw [hinner, hinner]; simp only [pentagon5Verts, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hid : 5 * (x 0 * v 0 + x 1 * v 1 - (1 * v 0 + 3 * v 1)) =
          (v 0 + v 1) * (2 * x 0 + 3 * x 1 - 11) +
          (2 * v 1 - 3 * v 0) * (-x 0 + x 1 - 2) := by ring
      nlinarith [hx.2.2.1, hx.2.2.2.1]
    · rw [hinner, hinner] at heq
      simp only [pentagon5Verts, Matrix.cons_val_zero, Matrix.cons_val_one] at heq
      have hid : 5 * (x 0 * v 0 + x 1 * v 1 - (1 * v 0 + 3 * v 1)) =
          (v 0 + v 1) * (2 * x 0 + 3 * x 1 - 11) +
          (2 * v 1 - 3 * v 0) * (-x 0 + x 1 - 2) := by ring
      have he1 : 2 * x 0 + 3 * x 1 = 11 := by nlinarith [hx.2.2.1, hx.2.2.2.1]
      have he2 : -x 0 + x 1 = 2 := by nlinarith [hx.2.2.1, hx.2.2.2.1]
      ext i; fin_cases i <;> simp [pentagon5Verts] <;> linarith
  have hC4 : ∀ v : EuclideanSpace ℝ (Fin 2), v 0 + v 1 < 0 → v 0 < v 1 →
      ({x ∈ pentagon5 | ∀ y ∈ pentagon5, ⟪y, v⟫ ≤ ⟪x, v⟫}).Subsingleton := fun v ha hb ↦ by
    refine hface_sub (q := pentagon5Verts 4)
      (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [pentagon5Verts])
      (fun x hx ↦ ?_) (fun x hx heq ↦ ?_)
    · rw [hinner, hinner]; simp only [pentagon5Verts, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hid : 2 * (x 0 * v 0 + x 1 * v 1 - (-1 * v 0 + 1 * v 1)) =
          (v 1 - v 0) * (-x 0 + x 1 - 2) + (v 0 + v 1) * (x 0 + x 1) := by ring
      nlinarith [hx.2.2.2.1, hx.2.2.2.2]
    · rw [hinner, hinner] at heq
      simp only [pentagon5Verts, Matrix.cons_val_zero, Matrix.cons_val_one] at heq
      have hid : 2 * (x 0 * v 0 + x 1 * v 1 - (-1 * v 0 + 1 * v 1)) =
          (v 1 - v 0) * (-x 0 + x 1 - 2) + (v 0 + v 1) * (x 0 + x 1) := by ring
      have he1 : -x 0 + x 1 = 2 := by nlinarith [hx.2.2.2.1, hx.2.2.2.2]
      have he2 : x 0 + x 1 = 0 := by nlinarith [hx.2.2.2.1, hx.2.2.2.2]
      ext i; fin_cases i <;> simp [pentagon5Verts] <;> linarith
  have hneg_case : ∀ v : EuclideanSpace ℝ (Fin 2), v 0 < 0 →
      ({x ∈ pentagon5 | ∀ y ∈ pentagon5, ⟪y, v⟫ ≤ ⟪x, v⟫}).Subsingleton ∨
      ({x ∈ pentagon5 | ∀ y ∈ pentagon5, ⟪y, -v⟫ ≤ ⟪x, -v⟫}).Subsingleton := fun v hv0 ↦ by
    rcases lt_trichotomy (v 1) (v 0) with hlt | heq | hgt
    · exact Or.inl (hC0 v hv0 hlt)
    · exact Or.inr (hC2 (-v) (by simp; linarith) (by simp; linarith))
    · rcases lt_trichotomy (v 0 + v 1) 0 with hlt' | heq' | hgt'
      · exact Or.inl (hC4 v hlt' hgt)
      · exact Or.inr (hC2 (-v) (by simp; linarith) (by simp; linarith))
      · exact Or.inl (hC3 v hgt' (by linarith))
  intro u hu
  rcases lt_trichotomy (u 0) 0 with h0_neg | h0_zero | h0_pos
  · exact hneg_case u h0_neg
  · have h1_ne : u 1 ≠ 0 := fun h1 ↦ hu (by ext i; fin_cases i <;> simp [h0_zero, h1])
    rcases lt_or_gt_of_ne h1_ne with h1_neg | h1_pos
    · exact Or.inr (hC3 (-u) (by simp; linarith) (by simp; linarith))
    · exact Or.inl (hC3 u (by linarith) (by linarith))
  · exact (hneg_case (-u) (by simp; linarith)).elim (fun h ↦ Or.inr h)
      (fun h ↦ Or.inl (by simpa [neg_neg] using h))

/-- **Verified counterexample to the proof step in Proposition `\label{prop_cone_union_vertex}`
(line 517 of `paper.tex`)**: the convex pentagon with vertices
$(0, 0), (2, 0), (4, 1), (1, 3), (-1, 1)$ satisfies `IsPolygonBoundary` and
`HasNoOppositeParallelSides`, yet its diagonal $q_2 - q_4 = (5, 0)$ is parallel to its side
$q_1 - q_0 = (2, 0)$, so `HasNoOppositeParallelSides` alone does not prevent another chord
$q_i - q_j$ from being parallel to a side. -/
theorem erratum_prop_cone_union_vertex_pentagon :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2))) (q : Fin 5 → EuclideanSpace ℝ (Fin 2)),
      IsPolygonBoundary K q ∧
      HasNoOppositeParallelSides K ∧
      ¬ HasPairwiseNonParallelChords q ∧
      ⟪rotLeft (q 1 - q 0), q 2 - q 4⟫ = 0 := by
  refine ⟨pentagon5, pentagon5Verts, isPolygonBoundary_pentagon5,
    hasNoOppositeParallelSides_pentagon5, ?_, ?_⟩
  · intro hch
    have hpar : ⟪rotLeft (pentagon5Verts 1 - pentagon5Verts 0),
        pentagon5Verts 2 - pentagon5Verts 4⟫ = 0 := by
      rw [inner_rotLeft_eq_det]; simp [pentagon5Verts]
    exact hch (by decide : (1 : Fin 5) ≠ 0) (by decide : (2 : Fin 5) ≠ 4)
      (by decide : ({1, 0} : Finset (Fin 5)) ≠ {2, 4}) hpar
  · rw [inner_rotLeft_eq_det]; simp [pentagon5Verts]

end ErrataCounterexamples

end Papers.arxiv_2412_01475
