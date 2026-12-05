module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovico Bruni Bruno, Wolfgang Erb, "The
   Fekete problem in segmental polynomial interpolation", arXiv:2403.09378,
   https://arxiv.org/abs/2403.09378, DOI: https://doi.org/10.1007/s10543-024-01047-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2403_09378.Interpolators

import Mathlib.Topology.TietzeExtension

/-!
# Nodal, Segmental, and Combined Nodal-Segmental Lebesgue Constants

Formalizes Lebesgue's quasi-optimality lemma, the unified nodal-segmental Lebesgue function and
Lebesgue constant, nodal and segmental specializations, the operator-norm equivalence theorem via
Tietze extension, and the segmental interpolation operator on `L^\infty([-1, 1])` from Ludovico
Bruni Bruno and Wolfgang Erb, *The Fekete problem in segmental polynomial interpolation*
(`arXiv:2403.09378`).

## Main declarations

* `Papers.arxiv_2403_09378.norm_sub_supportProjector_le_bestUniformError`,
  `Papers.arxiv_2403_09378.lebesgue_lemma_typo_counterexample`: Lebesgue's quasi-optimality bound
  for `supportProjector` and a genuine-carrier counterexample to the literal display formula in the
  source text.
* `Papers.arxiv_2403_09378.supportLebesgueFunction`,
  `Papers.arxiv_2403_09378.supportLebesgueConstant`: the unified nodal-segmental Lebesgue
  function `\sum_{i=1}^r |\ell_{a_i}(x)|` and its uniform norm `\Lambda_r(\mathcal{A})`, together
  with point-supremum (`supportLebesgueConstant_eq_sSup`), segment-average supremum
  (`supportLebesgueConstant_eq_sSup_segment`), nodal (`supportLebesgueConstant_nodeSupports`), and
  pure-segmental (`supportLebesgueConstant_of_isPureSegmental_eq_sSup_segment`) representations.
* `Papers.arxiv_2403_09378.norm_supportProjector_le_supportLebesgueConstant`,
  `Papers.arxiv_2403_09378.norm_supportProjector_eq_supportLebesgueConstant`: operator-norm
  bound `\Vert \Pi_r(\mathcal{A}) \Vert_{\mathrm{op}} \le \Lambda_r(\mathcal{A})` for general
  support families and exact equality for regular support families.
* `Papers.arxiv_2403_09378.norm_supportProjector_of_isPureNodal`,
  `Papers.arxiv_2403_09378.norm_supportProjector_of_isPureSegmental`,
  `Papers.arxiv_2403_09378.segmentProjectorLp`,
  `Papers.arxiv_2403_09378.norm_segmentProjectorLp_eq_supportLebesgueConstant`: pure-nodal and
  pure-segmental operator-norm specializations on `C([-1, 1], \mathbb{R})` and
  `L^\infty([-1, 1])`.

## Source correspondence

`main.tex` (`arXiv:2403.09378`):
* Lebesgue quasi-optimality inequality (`\label{sect:lebconst}`, `main.tex:315-317`):
  `norm_sub_supportProjector_le_bestUniformError`, `lebesgue_lemma_typo_counterexample`.
* Equations `\eqref{eq:nodalLeb}`, `\eqref{eq:segmentalLeb}`, `\eqref{eq:averagedLeb}`
  (`main.tex:321-358`): `supportLebesgueFunction`, `supportLebesgueConstant`,
  `one_le_supportLebesgueConstant`, `supportLebesgueConstant_eq_sSup`,
  `supportLebesgueConstant_eq_sSup_segment`, `supportLebesgueFunction_nodeSupports`,
  `supportLebesgueConstant_nodeSupports`, `supportLebesgueFunction_of_isPureSegmental`,
  `supportLebesgueConstant_of_isPureSegmental_eq_sSup`,
  `supportLebesgueConstant_of_isPureSegmental_eq_sSup_segment`.
* Operator-norm equivalence (`\label{thm:equaivalenceLebesgue}`, `main.tex:362-442`):
  `norm_supportProjector_le_supportLebesgueConstant`,
  `norm_supportProjector_eq_supportLebesgueConstant`.
* Equations `\eqref{eq:nodalnorm}`, `\eqref{eq:segmentalnorm}` and `L^\infty` remark
  (`main.tex:326-342, 444-445`): `norm_supportProjector_of_isPureNodal`,
  `norm_supportProjector_of_isPureSegmental_le`, `norm_supportProjector_of_isPureSegmental`,
  `continuousToLpIcc`, `segmentProjectorLp`, `segmentProjectorLp_continuousToLpIcc`,
  `norm_segmentProjectorLp_le_supportLebesgueConstant`,
  `norm_segmentProjectorLp_eq_supportLebesgueConstant`.

## Formalization Notes

In `main.tex:316` (`arXiv:2403.09378`), the unnumbered display inequality for Lebesgue's lemma
writes `\inf_{p \in \mathbb{P}_{r-1}} \Vert p - \Pi_r f \Vert_V` on the right-hand side in place of
the best approximation error `\inf_{p \in \mathbb{P}_{r-1}} \Vert f - p \Vert_V`. Since
`\Pi_r f \in \mathbb{P}_{r-1}`, taking `p = \Pi_r f` makes `\inf_{p \in \mathbb{P}_{r-1}} \Vert p -
\Pi_r f \Vert_V = 0`, which fails whenever `f \notin \mathbb{P}_{r-1}`. We formalize the intended
quasi-optimality estimate in `norm_sub_supportProjector_le_bestUniformError` and record a concrete
`r = 2` nodal counterexample to the literal display formula in
`lebesgue_lemma_typo_counterexample`.
-/

public section

noncomputable section

open scoped Polynomial Topology ENNReal

namespace Papers.arxiv_2403_09378

/-! ### 1. Lebesgue's Quasi-Optimality Bound and Display Discrepancy Counterexample -/

/-- Lebesgue's quasi-optimality bound for combined nodal-segmental polynomial interpolation: for
`1 \le r` and any unisolvent family `A : Fin r → Support`, the uniform interpolation error of
`f \in C([-1, 1], \mathbb{R})` is bounded by `(1 + \Vert \Pi_r(\mathcal{A}) \Vert) E_{r-1}(f)`. -/
theorem norm_sub_supportProjector_le_bestUniformError {r : ℕ} (hr : 1 ≤ r)
    {A : Fin r → Support} (hA : IsUnisolvent A) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    ‖f - supportProjector A f‖ ≤
      (1 + ‖supportProjector A‖) * Polynomial.bestUniformError (-1) 1 (r - 1) f := by
  obtain ⟨p, hp, hp_err⟩ := Polynomial.exists_bestUniformApproximant (-1) 1 (r - 1) f
  set q : C(Set.Icc (-1 : ℝ) 1, ℝ) := p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
  set P := supportProjector A
  calc ‖f - P f‖
      = ‖(f - q) - P (f - q)‖ := by
          rw [map_sub, supportProjector_toContinuousMapOn hr hA hp, sub_sub_sub_cancel_right]
    _ ≤ ‖f - q‖ + ‖P (f - q)‖ := norm_sub_le _ _
    _ ≤ ‖f - q‖ + ‖P‖ * ‖f - q‖ := by
          gcongr
          exact P.le_opNorm (f - q)
    _ = (1 + ‖P‖) * ‖f - q‖ := by ring
    _ = (1 + ‖P‖) * Polynomial.bestUniformError (-1) 1 (r - 1) f := by rw [hp_err]

/-- Concrete `r = 2` endpoint-node counterexample showing that replacing `\Vert f - p \Vert` by
`\Vert p - \Pi_r(\mathcal{A}) f \Vert` inside the infimum over `\mathbb{P}_{r-1}` makes the
right-hand side vanish while `\Vert f - \Pi_r(\mathcal{A}) f \Vert > 0` for `f(x) = x^2`. -/
theorem lebesgue_lemma_typo_counterexample :
    ∃ (A : Fin 2 → Support) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)),
      IsRegular A ∧ IsUnisolvent A ∧
      ¬ (‖f - supportProjector A f‖ ≤
        (1 + ‖supportProjector A‖) *
          sInf (Set.range fun p : Polynomial.degreeLE ℝ 1 ↦
            ‖p.1.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) - supportProjector A f‖)) := by
  let ξ : Fin 2 → ℝ := ![(-1 : ℝ), 1]
  have hξ : ∀ i : Fin 2, ξ i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> norm_num [ξ]
  have hinj : Function.Injective ξ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [ξ] at hij ⊢ <;> norm_num at hij
  let A : Fin 2 → Support := nodeSupports ξ hξ
  have hreg : IsRegular A := (isRegular_nodeSupports_iff hξ).mpr hinj
  have hunis : IsUnisolvent A := hreg.isUnisolvent (by decide)
  let f : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    (Polynomial.X ^ 2 : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
  refine ⟨A, f, hreg, hunis, ?_⟩
  have hsInf : sInf (Set.range fun p : Polynomial.degreeLE ℝ 1 ↦
      ‖p.1.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) - supportProjector A f‖) = 0 := by
    refine le_antisymm ?_ (le_csInf (Set.range_nonempty _)
      (by rintro _ ⟨p, rfl⟩; exact norm_nonneg _))
    refine csInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact norm_nonneg _⟩
      ⟨⟨supportProjectorPoly A f, supportProjectorPoly_mem_degreeLE A f⟩, ?_⟩
    simp [supportProjector_def]
  let c1 : C(Set.Icc (-1 : ℝ) 1, ℝ) := (1 : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
  have hproj_eq : supportProjector A f = c1 := by
    have hzero : supportProjector A (f - c1) = 0 := by
      ext x
      rw [supportProjector_apply, ContinuousMap.zero_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have havg0 : (A i).avg (f - c1) = 0 := by
        fin_cases i <;> simp [A, ξ, f, c1]
      rw [havg0, zero_mul]
    have hc1_mem : (1 : ℝ[X]) ∈ Polynomial.degreeLE ℝ 1 := by
      rw [Polynomial.mem_degreeLE]
      exact Polynomial.degree_one_le.trans (by norm_num)
    have hsub := map_sub (supportProjector A) f c1
    rw [hzero, supportProjector_toContinuousMapOn (by decide) hunis hc1_mem] at hsub
    exact sub_eq_zero.mp hsub.symm
  have hpos : 1 ≤ ‖f - supportProjector A f‖ := by
    have hle := ContinuousMap.norm_coe_le_norm (f - supportProjector A f) ⟨0, by norm_num⟩
    have hval : ‖(f - supportProjector A f) ⟨0, by norm_num⟩‖ = 1 := by
      rw [hproj_eq]
      simp [f, c1]
    linarith
  rw [hsInf, mul_zero]
  linarith

/-! ### 2. Unified Lebesgue Function and Lebesgue Constant -/

/-- Unified nodal-segmental Lebesgue function `x \mapsto \sum_{i=1}^r |\ell_{a_i}(x)|` in
`C([-1, 1], \mathbb{R})` associated with supports `A : Fin r → Support`. -/
def supportLebesgueFunction {r : ℕ} (A : Fin r → Support) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ ∑ i : Fin r, |(lagrangeSupport A i).eval x.1|, by fun_prop⟩

theorem supportLebesgueFunction_def {r : ℕ} (A : Fin r → Support) :
    supportLebesgueFunction A =
      ⟨fun x ↦ ∑ i : Fin r, |(lagrangeSupport A i).eval x.1|, by fun_prop⟩ := by rfl

@[simp]
theorem supportLebesgueFunction_apply {r : ℕ} (A : Fin r → Support)
    (x : Set.Icc (-1 : ℝ) 1) :
    supportLebesgueFunction A x = ∑ i : Fin r, |(lagrangeSupport A i).eval x.1| := by rfl

/-- Pointwise nonnegativity of `supportLebesgueFunction A`. -/
theorem supportLebesgueFunction_nonneg {r : ℕ} (A : Fin r → Support)
    (x : Set.Icc (-1 : ℝ) 1) :
    0 ≤ supportLebesgueFunction A x := by
  rw [supportLebesgueFunction_apply]
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Unified nodal-segmental Lebesgue constant `\Lambda_r(\mathcal{A})`, defined as the uniform norm
of `supportLebesgueFunction A` on `[-1, 1]`. -/
def supportLebesgueConstant {r : ℕ} (A : Fin r → Support) : ℝ :=
  ‖supportLebesgueFunction A‖

theorem supportLebesgueConstant_def {r : ℕ} (A : Fin r → Support) :
    supportLebesgueConstant A = ‖supportLebesgueFunction A‖ := by rfl

/-- The unified Lebesgue constant `\Lambda_r(\mathcal{A})` is nonnegative. -/
theorem supportLebesgueConstant_nonneg {r : ℕ} (A : Fin r → Support) :
    0 ≤ supportLebesgueConstant A :=
  norm_nonneg _

private lemma supportLebesgueFunction_le_constant {r : ℕ} (A : Fin r → Support)
    (x : Set.Icc (-1 : ℝ) 1) :
    supportLebesgueFunction A x ≤ supportLebesgueConstant A := by
  calc supportLebesgueFunction A x
      ≤ |supportLebesgueFunction A x| := le_abs_self _
    _ ≤ supportLebesgueConstant A := by
        simpa [Real.norm_eq_abs, supportLebesgueConstant_def] using
          ContinuousMap.norm_coe_le_norm (supportLebesgueFunction A) x

private lemma exists_eq_supportLebesgueConstant {r : ℕ} (A : Fin r → Support) :
    ∃ x₀ : Set.Icc (-1 : ℝ) 1, supportLebesgueFunction A x₀ = supportLebesgueConstant A := by
  have hne : (Set.univ : Set (Set.Icc (-1 : ℝ) 1)).Nonempty := ⟨⟨0, by norm_num⟩, trivial⟩
  obtain ⟨x₀, -, hx₀_max⟩ :=
    isCompact_univ.exists_isMaxOn hne (supportLebesgueFunction A).continuous.continuousOn
  refine ⟨x₀, le_antisymm (supportLebesgueFunction_le_constant A x₀) ?_⟩
  rw [supportLebesgueConstant_def]
  refine (ContinuousMap.norm_le _ (supportLebesgueFunction_nonneg A x₀)).mpr fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (supportLebesgueFunction_nonneg A x)]
  exact hx₀_max trivial

/-- For `1 \le r` and any unisolvent support family `A : Fin r → Support`, partition of unity for
constant polynomials yields `1 \le \Lambda_r(\mathcal{A})`. -/
theorem one_le_supportLebesgueConstant {r : ℕ} (hr : 1 ≤ r) {A : Fin r → Support}
    (hA : IsUnisolvent A) :
    1 ≤ supportLebesgueConstant A := by
  let x₀ : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have hmem1 : (1 : ℝ[X]) ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ) := by
    rw [Polynomial.mem_degreeLE]
    exact Polynomial.degree_one_le.trans (by exact_mod_cast Nat.zero_le (r - 1))
  have hproj1 := congrArg (fun g ↦ g x₀) (supportProjector_toContinuousMapOn hr hA hmem1)
  have hconst1 : (1 : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) = 1 := by
    ext x; simp
  rw [hconst1, supportProjector_apply, ContinuousMap.one_apply] at hproj1
  simp only [Support.avg_one, one_mul] at hproj1
  calc (1 : ℝ)
      = |∑ i : Fin r, (lagrangeSupport A i).eval x₀.1| := by rw [hproj1, abs_one]
    _ ≤ ∑ i : Fin r, |(lagrangeSupport A i).eval x₀.1| := Finset.abs_sum_le_sum_abs _ _
    _ = supportLebesgueFunction A x₀ := (supportLebesgueFunction_apply A x₀).symm
    _ ≤ supportLebesgueConstant A := supportLebesgueFunction_le_constant A x₀

/-- Pointwise supremum characterization
`\Lambda_r(\mathcal{A}) = \sup_{x \in [-1, 1]} \sum_{i=1}^r |\ell_{a_i}(x)|`. -/
theorem supportLebesgueConstant_eq_sSup {r : ℕ} (A : Fin r → Support) :
    supportLebesgueConstant A =
      sSup (Set.range fun x : Set.Icc (-1 : ℝ) 1 ↦
        ∑ i : Fin r, |(lagrangeSupport A i).eval x.1|) := by
  obtain ⟨x₀, hx₀⟩ := exists_eq_supportLebesgueConstant A
  have hbdd : BddAbove (Set.range fun x : Set.Icc (-1 : ℝ) 1 ↦
      ∑ i : Fin r, |(lagrangeSupport A i).eval x.1|) :=
    ⟨supportLebesgueConstant A, by
      rintro _ ⟨x, rfl⟩
      exact supportLebesgueFunction_le_constant A x⟩
  refine le_antisymm ?_ ?_
  · rw [← hx₀, supportLebesgueFunction_apply]
    exact le_csSup hbdd ⟨x₀, rfl⟩
  · refine csSup_le ⟨_, ⟨x₀, rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact supportLebesgueFunction_le_constant A x

/-- Segment-average supremum characterization
`\Lambda_r(\mathcal{A}) = \sup_{s \subseteq [-1, 1]} \frac{1}{|s|} \sum_{i=1}^r |\int_s \ell_{a_i}|`
over all non-degenerate segments `s \subseteq [-1, 1]`. -/
theorem supportLebesgueConstant_eq_sSup_segment {r : ℕ} (A : Fin r → Support) :
    supportLebesgueConstant A =
      sSup {v : ℝ | ∃ s : Support, s.IsSegment ∧
        v = s.length⁻¹ * ∑ i : Fin r, |∫ x in s.left..s.right, (lagrangeSupport A i).eval x|} := by
  set S_set : Set ℝ := {v : ℝ | ∃ s : Support, s.IsSegment ∧
    v = s.length⁻¹ * ∑ i : Fin r, |∫ x in s.left..s.right, (lagrangeSupport A i).eval x|}
  have hupper : ∀ v ∈ S_set, v ≤ supportLebesgueConstant A := by
    rintro _ ⟨s, hs, rfl⟩
    have hlen_pos : 0 < s.length := (s.isSegment_iff_length_pos).mp hs
    have hsum_int : ∑ i : Fin r, |∫ x in s.left..s.right, (lagrangeSupport A i).eval x| ≤
        s.length * supportLebesgueConstant A := by
      have habs : ∀ i : Fin r,
          |∫ x in s.left..s.right, (lagrangeSupport A i).eval x| ≤
            ∫ x in s.left..s.right, |(lagrangeSupport A i).eval x| := fun i ↦
        intervalIntegral.abs_integral_le_integral_abs s.left_le_right
      have hint : ∀ i : Fin r,
          IntervalIntegrable (fun x ↦ |(lagrangeSupport A i).eval x|)
            MeasureTheory.volume s.left s.right := fun i ↦
        ((lagrangeSupport A i).continuous.abs).intervalIntegrable _ _
      calc ∑ i : Fin r, |∫ x in s.left..s.right, (lagrangeSupport A i).eval x|
          ≤ ∑ i : Fin r, ∫ x in s.left..s.right, |(lagrangeSupport A i).eval x| :=
            Finset.sum_le_sum fun i _ ↦ habs i
        _ = ∫ x in s.left..s.right, ∑ i : Fin r, |(lagrangeSupport A i).eval x| :=
            (intervalIntegral.integral_finsetSum fun i _ ↦ hint i).symm
        _ ≤ ∫ _x in s.left..s.right, supportLebesgueConstant A := by
            refine intervalIntegral.integral_mono_on s.left_le_right ?_
              (intervalIntegrable_const (μ := MeasureTheory.volume)) fun x hx ↦ ?_
            · exact (by fun_prop : Continuous fun x : ℝ ↦
                ∑ i : Fin r, |(lagrangeSupport A i).eval x|).intervalIntegrable _ _
            · exact supportLebesgueFunction_le_constant A
                ⟨x, s.toSet_subset_Icc ((s.mem_toSet_iff).mpr hx)⟩
        _ = s.length * supportLebesgueConstant A := by
            simp [Support.length_def, smul_eq_mul]
    calc s.length⁻¹ * ∑ i : Fin r, |∫ x in s.left..s.right, (lagrangeSupport A i).eval x|
        ≤ s.length⁻¹ * (s.length * supportLebesgueConstant A) :=
          mul_le_mul_of_nonneg_left hsum_int (inv_nonneg.mpr hlen_pos.le)
      _ = supportLebesgueConstant A := inv_mul_cancel_left₀ hlen_pos.ne' _
  have hbdd : BddAbove S_set := ⟨supportLebesgueConstant A, hupper⟩
  have hs0_seg : (Support.seg (-1) 1 (le_refl _) (by norm_num) (le_refl _)).IsSegment := by
    rw [Support.isSegment_iff, Support.seg_left, Support.seg_right]
    norm_num
  have hne : S_set.Nonempty := ⟨_, ⟨_, hs0_seg, rfl⟩⟩
  refine le_antisymm ?_ (csSup_le hne hupper)
  obtain ⟨x₀, hx₀⟩ := exists_eq_supportLebesgueConstant A
  have hex_seq : ∃ sn : ℕ → Support, (∀ n, (sn n).IsSegment) ∧
      Filter.Tendsto (fun n ↦ (sn n).left) Filter.atTop (nhds x₀.1) ∧
      Filter.Tendsto (fun n ↦ (sn n).right) Filter.atTop (nhds x₀.1) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    by_cases hx1 : x₀.1 < 1
    · let rn : ℕ → ℝ := fun n ↦ min 1 (x₀.1 + 1 / ((n : ℝ) + 1))
      have hrn_gt : ∀ n, x₀.1 < rn n := fun n ↦
        lt_min hx1 (lt_add_of_pos_right x₀.1 (by positivity))
      refine ⟨fun n ↦ Support.seg x₀.1 (rn n) x₀.2.1 (hrn_gt n).le (min_le_left _ _), ?_, ?_, ?_⟩
      · intro n
        rw [Support.isSegment_iff, Support.seg_left, Support.seg_right]
        exact hrn_gt n
      · simp_rw [Support.seg_left]
        exact tendsto_const_nhds
      · simp_rw [Support.seg_right]
        have hlim : Filter.Tendsto rn Filter.atTop (nhds (min 1 (x₀.1 + 0))) :=
          tendsto_const_nhds.min (tendsto_const_nhds.add hinv)
        rwa [add_zero, min_eq_right hx1.le] at hlim
    · have hx_eq1 : x₀.1 = 1 := le_antisymm x₀.2.2 (not_lt.mp hx1)
      let ln : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 1)
      have hln_ge : ∀ n, -1 ≤ ln n := fun n ↦ by
        have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        dsimp [ln]; linarith
      have hln_lt : ∀ n, ln n < 1 := fun n ↦ sub_lt_self 1 (by positivity)
      refine ⟨fun n ↦ Support.seg (ln n) 1 (hln_ge n) (hln_lt n).le (le_refl _), ?_, ?_, ?_⟩
      · intro n
        rw [Support.isSegment_iff, Support.seg_left, Support.seg_right]
        exact hln_lt n
      · simp_rw [Support.seg_left]
        rw [hx_eq1]
        simpa [ln] using tendsto_const_nhds.sub hinv
      · simp_rw [Support.seg_right]
        rw [hx_eq1]
        exact tendsto_const_nhds
  obtain ⟨sn, hsn_seg, hsn_left, hsn_right⟩ := hex_seq
  let a₀ : Support := Support.node x₀.1 x₀.2
  have hconv : Filter.Tendsto
      (fun n ↦ (sn n).length⁻¹ *
        ∑ i : Fin r, |∫ x in (sn n).left..(sn n).right, (lagrangeSupport A i).eval x|)
      Filter.atTop (nhds (supportLebesgueConstant A)) := by
    have hfun_eq : (fun n ↦ (sn n).length⁻¹ *
        ∑ i : Fin r, |∫ x in (sn n).left..(sn n).right, (lagrangeSupport A i).eval x|) =
        fun n ↦ ∑ i : Fin r,
          |(sn n).avg ((lagrangeSupport A i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))| := by
      funext n
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlen_pos : 0 < (sn n).length := ((sn n).isSegment_iff_length_pos).mp (hsn_seg n)
      rw [(sn n).avg_poly_of_isSegment (hsn_seg n), abs_mul, abs_of_pos (inv_pos.mpr hlen_pos)]
    rw [hfun_eq, ← hx₀, supportLebesgueFunction_apply]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hsn_left' : Filter.Tendsto (fun n ↦ (sn n).left) Filter.atTop (nhds a₀.left) := by
      simpa [a₀] using hsn_left
    have hsn_right' : Filter.Tendsto (fun n ↦ (sn n).right) Filter.atTop (nhds a₀.right) := by
      simpa [a₀] using hsn_right
    have havg := Support.tendsto_avg (a := a₀) hsn_left' hsn_right'
      ((lagrangeSupport A i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
    have ha₀ : a₀.avg ((lagrangeSupport A i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
        (lagrangeSupport A i).eval x₀.1 := by
      simp [a₀]
    rw [ha₀] at havg
    exact havg.abs
  refine le_of_tendsto hconv (Filter.Eventually.of_forall fun n ↦ ?_)
  exact le_csSup hbdd (⟨sn n, hsn_seg n, rfl⟩ : _ ∈ S_set)

private lemma lagrange_basis_comp_equiv {r n : ℕ} (e : Fin r ≃ Fin n) {ξ : Fin r → ℝ}
    (hinj : Function.Injective ξ) (j : Fin n) :
    Lagrange.basis Finset.univ ξ (e.symm j) =
      Lagrange.basis Finset.univ (ξ ∘ e.symm) j := by
  have hr : 1 ≤ r := Nat.one_le_of_lt (e.symm j).2
  have hinj' : Function.Injective (ξ ∘ e.symm) := hinj.comp e.symm.injective
  apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (Finset.image ξ Finset.univ)
  · have hcard : (Finset.image ξ Finset.univ).card = r := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hd1 : (Lagrange.basis Finset.univ ξ (e.symm j)).degree < r := by
      refine (Lagrange.degree_basis hinj.injOn (Finset.mem_univ _)).trans_lt ?_
      rw [Finset.card_fin]
      exact_mod_cast Nat.sub_lt hr zero_lt_one
    have hd2 : (Lagrange.basis Finset.univ (ξ ∘ e.symm) j).degree < r := by
      refine (Lagrange.degree_basis hinj'.injOn (Finset.mem_univ _)).trans_lt ?_
      rw [Finset.card_fin, ← Fintype.card_fin r, Fintype.card_congr e, Fintype.card_fin]
      have hn : 1 ≤ n := Nat.one_le_of_lt j.2
      exact_mod_cast Nat.sub_lt hn zero_lt_one
    rw [hcard]
    exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hd1 hd2)
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    by_cases hij : i = e.symm j
    · subst hij
      rw [Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ _)]
      simpa using (Lagrange.eval_basis_self hinj'.injOn (Finset.mem_univ j)).symm
    · have hij' : e i ≠ j := fun h ↦ hij (by rw [← h, e.symm_apply_apply])
      rw [Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ _)]
      have heq_y : ξ i = (ξ ∘ e.symm) (e i) := by simp
      rw [heq_y, Lagrange.eval_basis_of_ne (Ne.symm hij') (Finset.mem_univ (e i))]

/-- On pure pairwise-distinct nodes `\xi`, `supportLebesgueFunction` coincides with
`Lagrange.lebesgueFunction (-1) 1`. -/
theorem supportLebesgueFunction_nodeSupports {r : ℕ} (hr : 1 ≤ r) {ξ : Fin r → ℝ}
    (hξ : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1) (hinj : Function.Injective ξ) :
    let e : Fin r ≃ Fin ((r - 1) + 1) := finCongr (by omega)
    supportLebesgueFunction (nodeSupports ξ hξ) =
      Lagrange.lebesgueFunction (-1) 1 (ξ ∘ e.symm) := by
  intro e
  ext x
  rw [supportLebesgueFunction_apply, Lagrange.lebesgueFunction_apply, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lagrangeSupport_nodeSupports hξ hinj (e.symm j), lagrange_basis_comp_equiv e hinj j]

/-- On pure pairwise-distinct nodes `\xi`, `supportLebesgueConstant` coincides with the classical
nodal Lebesgue constant `Lagrange.lebesgueConstant (-1) 1`. -/
theorem supportLebesgueConstant_nodeSupports {r : ℕ} (hr : 1 ≤ r) {ξ : Fin r → ℝ}
    (hξ : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1) (hinj : Function.Injective ξ) :
    let e : Fin r ≃ Fin ((r - 1) + 1) := finCongr (by omega)
    supportLebesgueConstant (nodeSupports ξ hξ) =
      Lagrange.lebesgueConstant (-1) 1 (ξ ∘ e.symm) := by
  intro e
  rw [supportLebesgueConstant_def, Lagrange.lebesgueConstant_def,
    supportLebesgueFunction_nodeSupports hr hξ hinj]

/-- For a pure-segmental unisolvent family `S`, the unified Lebesgue function equals
`\sum_{i=1}^r |s_i|\, |\widehat{\ell}_{s_i}(x)|`. -/
theorem supportLebesgueFunction_of_isPureSegmental {r : ℕ} {S : Fin r → Support}
    (hS : IsPureSegmental S) (hunis : IsUnisolvent S) (x : Set.Icc (-1 : ℝ) 1) :
    supportLebesgueFunction S x =
      ∑ i : Fin r, (S i).length * |(lagrangeSegment S i).eval x.1| := by
  rw [supportLebesgueFunction_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lagrangeSupport_eq_length_mul_lagrangeSegment hS hunis i, Polynomial.eval_mul,
    Polynomial.eval_C, abs_mul, abs_of_nonneg (S i).length_nonneg]

/-- Pointwise supremum form `\Lambda_r(\mathcal{S}) = \sup_{x \in [-1, 1]} \sum_{i=1}^r |s_i|
|\widehat{\ell}_{s_i}(x)|` for pure-segmental unisolvent support families. -/
theorem supportLebesgueConstant_of_isPureSegmental_eq_sSup {r : ℕ} {S : Fin r → Support}
    (hS : IsPureSegmental S) (hunis : IsUnisolvent S) :
    supportLebesgueConstant S =
      sSup (Set.range fun x : Set.Icc (-1 : ℝ) 1 ↦
        ∑ i : Fin r, (S i).length * |(lagrangeSegment S i).eval x.1|) := by
  rw [supportLebesgueConstant_eq_sSup]
  congr 1
  ext v
  simp only [Set.mem_range]
  refine exists_congr fun x ↦ ?_
  rw [← supportLebesgueFunction_apply, supportLebesgueFunction_of_isPureSegmental hS hunis x]

/-- Segment-average supremum form `\Lambda_r(\mathcal{S}) = \sup_{s \subseteq [-1, 1]}
\frac{1}{|s|} \sum_{i=1}^r |s_i| |\int_s \widehat{\ell}_{s_i}|` for pure-segmental unisolvent
support families. -/
theorem supportLebesgueConstant_of_isPureSegmental_eq_sSup_segment {r : ℕ} {S : Fin r → Support}
    (hS : IsPureSegmental S) (hunis : IsUnisolvent S) :
    supportLebesgueConstant S =
      sSup {v : ℝ | ∃ s : Support, s.IsSegment ∧
        v = s.length⁻¹ *
          ∑ i : Fin r, (S i).length * |∫ x in s.left..s.right, (lagrangeSegment S i).eval x|} := by
  rw [supportLebesgueConstant_eq_sSup_segment]
  congr 1
  ext v
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  have hsum : (∑ i : Fin r, |∫ x in s.left..s.right, (lagrangeSupport S i).eval x|) =
      ∑ i : Fin r, (S i).length * |∫ x in s.left..s.right, (lagrangeSegment S i).eval x| := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lagrangeSupport_eq_length_mul_lagrangeSegment hS hunis i]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, intervalIntegral.integral_const_mul,
      abs_mul, abs_of_nonneg (S i).length_nonneg]
  rw [hsum]

/-! ### 3. Operator-Norm Equivalence for Regular Nodal-Segmental Support Families -/

/-- Upper bound `\Vert \Pi_r(\mathcal{A}) \Vert_{\mathrm{op}} \le \Lambda_r(\mathcal{A})` on
`C([-1, 1], \mathbb{R})`, holding for every support family `A : Fin r → Support` (including all
unisolvent and overlapping support families). -/
theorem norm_supportProjector_le_supportLebesgueConstant {r : ℕ} (A : Fin r → Support) :
    ‖supportProjector A‖ ≤ supportLebesgueConstant A := by
  refine ContinuousLinearMap.opNorm_le_bound _ (supportLebesgueConstant_nonneg A) fun f ↦ ?_
  refine (ContinuousMap.norm_le _
    (mul_nonneg (supportLebesgueConstant_nonneg A) (norm_nonneg f))).mpr fun x ↦ ?_
  calc ‖supportProjector A f x‖
      = |∑ i : Fin r, (A i).avg f * (lagrangeSupport A i).eval x.1| := by
          rw [supportProjector_apply, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin r, |(A i).avg f * (lagrangeSupport A i).eval x.1| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin r, |(A i).avg f| * |(lagrangeSupport A i).eval x.1| := by
        simp_rw [abs_mul]
    _ ≤ ∑ i : Fin r, ‖f‖ * |(lagrangeSupport A i).eval x.1| := by
        gcongr with i
        exact (A i).abs_avg_le_norm f
    _ = ‖f‖ * supportLebesgueFunction A x := by
        rw [← Finset.mul_sum, supportLebesgueFunction_apply]
    _ ≤ ‖f‖ * supportLebesgueConstant A := by
        gcongr
        exact supportLebesgueFunction_le_constant A x
    _ = supportLebesgueConstant A * ‖f‖ := mul_comm _ _

/-- Operator-norm identity `\Vert \Pi_r(\mathcal{A}) \Vert_{\mathrm{op}} = \Lambda_r(\mathcal{A})`
on `C([-1, 1], \mathbb{R})` for every regular support family `A : Fin r → Support`. -/
theorem norm_supportProjector_eq_supportLebesgueConstant {r : ℕ} {A : Fin r → Support}
    (hA : IsRegular A) :
    ‖supportProjector A‖ = supportLebesgueConstant A := by
  classical
  refine le_antisymm (norm_supportProjector_le_supportLebesgueConstant A) ?_
  obtain ⟨x₀, hx₀⟩ := exists_eq_supportLebesgueConstant A
  let σ : Fin r → ℝ := fun i ↦ if 0 ≤ (lagrangeSupport A i).eval x₀.1 then 1 else -1
  have hσ_mem : ∀ i, σ i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
    dsimp [σ]; split_ifs <;> constructor <;> norm_num
  have hσ_abs : ∀ i, |σ i| = 1 := fun i ↦ by
    dsimp [σ]; split_ifs <;> norm_num
  have hσ_mul : ∀ i, σ i * (lagrangeSupport A i).eval x₀.1 =
      |(lagrangeSupport A i).eval x₀.1| := fun i ↦ by
    dsimp [σ]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hmain : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 - 2 * ε) * supportLebesgueConstant A ≤ ‖supportProjector A‖ := by
    intro ε hε0 hε1
    let K : Fin r → Set (Set.Icc (-1 : ℝ) 1) := fun i ↦
      {x | (A i).left + (ε / 2) * (A i).length ≤ x.1 ∧
           x.1 ≤ (A i).right - (ε / 2) * (A i).length}
    have hK_closed : ∀ i, IsClosed (K i) := fun i ↦
      (isClosed_le continuous_const continuous_subtype_val).inter
        (isClosed_le continuous_subtype_val continuous_const)
    have hK_node : ∀ {i : Fin r} {x : Set.Icc (-1 : ℝ) 1},
        (A i).IsNode → x ∈ K i → x.1 = (A i).left := by
      intro i x hni hx
      have hlen0 : (A i).length = 0 := ((A i).isNode_iff_length_eq_zero).mp hni
      have hrl : (A i).right = (A i).left := (((A i).isNode_iff).mp hni).symm
      rcases hx with ⟨hx1, hx2⟩
      rw [hlen0] at hx1 hx2
      rw [hrl] at hx2
      linarith
    have hK_seg : ∀ {i : Fin r} {x : Set.Icc (-1 : ℝ) 1},
        (A i).IsSegment → x ∈ K i → x.1 ∈ (A i).interiorSet := by
      intro i x hsi hx
      have hlen_pos : 0 < (A i).length := ((A i).isSegment_iff_length_pos).mp hsi
      have hpos : 0 < (ε / 2) * (A i).length := by positivity
      rcases hx with ⟨hx1, hx2⟩
      exact ((A i).mem_interiorSet_iff).mpr ⟨by linarith, by linarith⟩
    obtain ⟨hNN, hSS, hNS⟩ := (isRegular_iff A).mp hA
    have hK_disj : ∀ ⦃i j : Fin r⦄, i ≠ j → Disjoint (K i) (K j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      rcases (A i).isNode_or_isSegment with hni | hsi <;>
        rcases (A j).isNode_or_isSegment with hnj | hsj
      · exact hNN hni hnj hij ((hK_node hni hxi).symm.trans (hK_node hnj hxj))
      · exact hNS hni hsj (hK_node hni hxi ▸ hK_seg hsj hxj)
      · exact hNS hnj hsi (hK_node hnj hxj ▸ hK_seg hsi hxi)
      · exact Set.disjoint_left.mp (hSS hsi hsj hij) (hK_seg hsi hxi) (hK_seg hsj hxj)
    let U : Set (Set.Icc (-1 : ℝ) 1) := ⋃ i : Fin r, K i
    have hU_closed : IsClosed U := isClosed_iUnion_of_finite hK_closed
    let idx : U → Fin r := fun u ↦ Classical.choose (Set.mem_iUnion.mp u.2)
    have hidx_mem : ∀ u : U, u.1 ∈ K (idx u) := fun u ↦
      Classical.choose_spec (Set.mem_iUnion.mp u.2)
    have hidx_eq : ∀ {u : U} {i : Fin r}, u.1 ∈ K i ↔ idx u = i := by
      intro u i
      constructor
      · intro hui
        by_contra hne
        exact Set.disjoint_left.mp (hK_disj hne) (hidx_mem u) hui
      · rintro rfl
        exact hidx_mem u
    have hcont_idx : Continuous idx := by
      rw [continuous_iff_isClosed]
      intro S _
      have hpre : idx ⁻¹' S = ⋃ i ∈ S, {u : U | u.1 ∈ K i} := by
        ext u
        simp [hidx_eq]
      rw [hpre]
      exact (Set.toFinite S).isClosed_biUnion fun i _ ↦
        (hK_closed i).preimage continuous_subtype_val
    let f₀ : C(U, ℝ) :=
      ⟨fun u ↦ σ (idx u), (continuous_of_discreteTopology (f := σ)).comp hcont_idx⟩
    have hf₀_mem : ∀ u : U, f₀ u ∈ Set.Icc (-1 : ℝ) 1 := fun u ↦ hσ_mem (idx u)
    obtain ⟨g, hg_mem, hg_ext⟩ :=
      f₀.exists_extension_forall_mem_of_isClosedEmbedding hf₀_mem ⟨0, by norm_num⟩
        hU_closed.isClosedEmbedding_subtypeVal
    have hg_norm : ‖g‖ ≤ 1 := by
      refine (ContinuousMap.norm_le g zero_le_one).mpr fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_le]
      exact hg_mem y
    have hg_on_K : ∀ (i : Fin r) (x : Set.Icc (-1 : ℝ) 1), x ∈ K i → g x = σ i := by
      intro i x hx
      let u : U := ⟨x, Set.mem_iUnion.mpr ⟨i, hx⟩⟩
      have hgu : g x = f₀ u := congr_fun hg_ext u
      rw [hgu]
      change σ (idx u) = σ i
      rw [(hidx_eq (u := u) (i := i)).mp hx]
    have havg_diff : ∀ i : Fin r, |(A i).avg g - σ i| ≤ 2 * ε := by
      intro i
      let ψ : ℝ → Set.Icc (-1 : ℝ) 1 := fun t ↦
        Set.projIcc (-1) 1 (by norm_num) ((1 - t) * (A i).left + t * (A i).right)
      let φ : ℝ → ℝ := fun t ↦ g (ψ t) - σ i
      have hφ_cont : Continuous φ :=
        (g.continuous.comp (continuous_projIcc.comp
          (((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const)))).sub continuous_const
      have hφ_bound : ∀ t : ℝ, ‖φ t‖ ≤ 2 := fun t ↦ by
        rw [Real.norm_eq_abs]
        have hg_le : |g (ψ t)| ≤ 1 := abs_le.mpr (hg_mem (ψ t))
        calc |g (ψ t) - σ i|
            ≤ |g (ψ t)| + |σ i| := abs_sub _ _
          _ ≤ 1 + 1 := by linarith [hσ_abs i]
          _ = 2 := by norm_num
      have hdiff_eq : (A i).avg g - σ i = ∫ t in (0 : ℝ)..1, φ t := by
        have hψ_cont : Continuous ψ :=
          continuous_projIcc.comp
            (((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_id.mul continuous_const))
        have hsub := intervalIntegral.integral_sub
          ((g.continuous.comp hψ_cont).intervalIntegrable 0 1)
          (intervalIntegrable_const (c := σ i) (μ := MeasureTheory.volume))
        have hconst : ∫ _t in (0 : ℝ)..1, σ i = σ i := by simp
        rw [Support.avg_def, ← hconst]
        exact hsub.symm
      have hmid_zero : ∫ t in (ε / 2)..(1 - ε / 2), φ t = 0 := by
        have hcongr : ∫ t in (ε / 2)..(1 - ε / 2), φ t =
            ∫ _t in (ε / 2)..(1 - ε / 2), (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le (by linarith)] at ht
          rcases ht with ⟨ht1, ht2⟩
          have ht0 : 0 ≤ t := by linarith
          have ht_le1 : t ≤ 1 := by linarith
          have hmem_Icc : (1 - t) * (A i).left + t * (A i).right ∈ Set.Icc (-1 : ℝ) 1 := by
            have h1 := (A i).neg_one_le_left
            have h2 := (A i).left_le_right
            have h3 := (A i).right_le_one
            exact ⟨by nlinarith, by nlinarith⟩
          have hψ_val : (ψ t).1 = (1 - t) * (A i).left + t * (A i).right :=
            congrArg Subtype.val (Set.projIcc_of_mem _ hmem_Icc)
          have hψ_K : ψ t ∈ K i := by
            have hlen_def : (A i).length = (A i).right - (A i).left := (A i).length_def
            have hlen_nn : 0 ≤ (A i).length := (A i).length_nonneg
            refine ⟨?_, ?_⟩ <;> rw [hψ_val] <;> nlinarith
          dsimp [φ]
          rw [hg_on_K i (ψ t) hψ_K, sub_self]
        rw [hcongr, intervalIntegral.integral_zero]
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hφ_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (ε / 2))
        (hφ_cont.intervalIntegrable (μ := MeasureTheory.volume) (ε / 2) (1 - ε / 2))
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hφ_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 - ε / 2))
        (hφ_cont.intervalIntegrable (μ := MeasureTheory.volume) (1 - ε / 2) 1)
      have hb1 : |∫ t in (0 : ℝ)..(ε / 2), φ t| ≤ ε := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := φ)
          (a := 0) (b := ε / 2) (C := 2) (fun t _ ↦ hφ_bound t)
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos (half_pos hε0)] at h
        linarith
      have hb3 : |∫ t in (1 - ε / 2)..1, φ t| ≤ ε := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := φ)
          (a := 1 - ε / 2) (b := 1) (C := 2) (fun t _ ↦ hφ_bound t)
        have hsub_eq : (1 : ℝ) - (1 - ε / 2) = ε / 2 := by ring
        rw [Real.norm_eq_abs, hsub_eq, abs_of_pos (half_pos hε0)] at h
        linarith
      have hsum_int : ∫ t in (0 : ℝ)..1, φ t =
          (∫ t in (0 : ℝ)..(ε / 2), φ t) + (∫ t in (1 - ε / 2)..1, φ t) := by
        linarith [hsplit1, hsplit2, hmid_zero]
      rw [hdiff_eq, hsum_int]
      exact (abs_add_le _ _).trans (by linarith)
    have hpt_err : |supportProjector A g x₀ - supportLebesgueConstant A| ≤
        2 * ε * supportLebesgueConstant A := by
      have hconst_sum : supportLebesgueConstant A =
          ∑ i : Fin r, σ i * (lagrangeSupport A i).eval x₀.1 := by
        rw [← hx₀, supportLebesgueFunction_apply]
        exact Finset.sum_congr rfl fun i _ ↦ (hσ_mul i).symm
      have hsub_sum : supportProjector A g x₀ - supportLebesgueConstant A =
          ∑ i : Fin r, ((A i).avg g - σ i) * (lagrangeSupport A i).eval x₀.1 := by
        rw [supportProjector_apply, hconst_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsub_sum]
      calc |∑ i : Fin r, ((A i).avg g - σ i) * (lagrangeSupport A i).eval x₀.1|
          ≤ ∑ i : Fin r, |((A i).avg g - σ i) * (lagrangeSupport A i).eval x₀.1| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin r, |(A i).avg g - σ i| * |(lagrangeSupport A i).eval x₀.1| := by
            simp_rw [abs_mul]
        _ ≤ ∑ i : Fin r, (2 * ε) * |(lagrangeSupport A i).eval x₀.1| := by
            gcongr with i
            exact havg_diff i
        _ = 2 * ε * supportLebesgueConstant A := by
            rw [← Finset.mul_sum, ← supportLebesgueFunction_apply, hx₀]
    have hlow : (1 - 2 * ε) * supportLebesgueConstant A ≤ supportProjector A g x₀ := by
      have h1 := neg_le_of_abs_le hpt_err
      linarith
    calc (1 - 2 * ε) * supportLebesgueConstant A
        ≤ supportProjector A g x₀ := hlow
      _ ≤ |supportProjector A g x₀| := le_abs_self _
      _ ≤ ‖supportProjector A g‖ := by
          simpa [Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm (supportProjector A g) x₀
      _ ≤ ‖supportProjector A‖ * ‖g‖ := (supportProjector A).le_opNorm g
      _ ≤ ‖supportProjector A‖ * 1 := by gcongr
      _ = ‖supportProjector A‖ := mul_one _
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set L := supportLebesgueConstant A
  have hL_nn : 0 ≤ L := supportLebesgueConstant_nonneg A
  let ε : ℝ := min (1 / 2) (δ / (2 * (L + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1 := hmain ε hε0 hε1
  have hε_le : ε ≤ δ / (2 * (L + 1)) := min_le_right _ _
  have h2εL : 2 * ε * L ≤ δ := by
    calc 2 * ε * L
        ≤ 2 * (δ / (2 * (L + 1))) * L := by nlinarith
      _ ≤ 2 * (δ / (2 * (L + 1))) * (L + 1) := by
        nlinarith [div_nonneg hδ.le (by positivity : 0 ≤ 2 * (L + 1))]
      _ = δ := by
          have hne : 2 * (L + 1) ≠ 0 := by positivity
          field_simp [hne]
  linarith

/-! ### 4. Nodal and Segmental Corollaries and `L^\infty([-1, 1])` Segmental Projector -/

/-- For `1 \le r` and any pure-nodal regular support family `A`, the operator norm of
`supportProjector A` equals the classical nodal Lebesgue constant of the nodes `(A i).left`. -/
theorem norm_supportProjector_of_isPureNodal {r : ℕ} (hr : 1 ≤ r) {A : Fin r → Support}
    (hN : IsPureNodal A) (hA : IsRegular A) :
    let e : Fin r ≃ Fin ((r - 1) + 1) := finCongr (by omega)
    ‖supportProjector A‖ =
      Lagrange.lebesgueConstant (-1) 1 ((fun i ↦ (A i).left) ∘ e.symm) := by
  intro e
  have hN' : ∀ i, (A i).IsNode := (isPureNodal_iff A).mp hN
  have hA_eq : A = nodeSupports (fun i ↦ (A i).left) (fun i ↦ (A i).left_mem_Icc) := by
    funext i
    ext
    · rw [nodeSupports_apply, Support.node_left]
    · rw [nodeSupports_apply, Support.node_right]
      exact (((A i).isNode_iff).mp (hN' i)).symm
  have hinj : Function.Injective (fun i ↦ (A i).left) := by
    intro i j hij
    by_contra hne
    exact ((isRegular_iff A).mp hA).1 (hN' i) (hN' j) hne hij
  rw [norm_supportProjector_eq_supportLebesgueConstant hA]
  conv_lhs => rw [hA_eq]
  exact supportLebesgueConstant_nodeSupports hr (fun i ↦ (A i).left_mem_Icc) hinj

/-- For any pure-segmental unisolvent support family `S` (including overlapping segments), the
segmental Lebesgue supremum bounds `‖supportProjector S‖` above. -/
theorem norm_supportProjector_of_isPureSegmental_le {r : ℕ} {S : Fin r → Support}
    (hS : IsPureSegmental S) (hunis : IsUnisolvent S) :
    ‖supportProjector S‖ ≤
      sSup (Set.range fun x : Set.Icc (-1 : ℝ) 1 ↦
        ∑ i : Fin r, (S i).length * |(lagrangeSegment S i).eval x.1|) := by
  rw [← supportLebesgueConstant_of_isPureSegmental_eq_sSup hS hunis]
  exact norm_supportProjector_le_supportLebesgueConstant S

/-- For any pure-segmental regular support family `S` (proper segments overlapping at most in their
endpoints), `‖supportProjector S‖` on `C([-1, 1], \mathbb{R})` equals the segmental Lebesgue
constant `\sup_{x \in [-1, 1]} \sum_{i=1}^r |s_i|\, |\widehat{\ell}_{s_i}(x)|`. -/
theorem norm_supportProjector_of_isPureSegmental {r : ℕ} {S : Fin r → Support}
    (hS : IsPureSegmental S) (hreg : IsRegular S) :
    ‖supportProjector S‖ =
      sSup (Set.range fun x : Set.Icc (-1 : ℝ) 1 ↦
        ∑ i : Fin r, (S i).length * |(lagrangeSegment S i).eval x.1|) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hproj0 : supportProjector S = 0 := by
      ext f x
      simp
    have hrange0 : (Set.range fun _x : Set.Icc (-1 : ℝ) 1 ↦
        ∑ i : Fin 0, (S i).length * |(lagrangeSegment S i).eval _x.1|) = {0} := by
      ext v
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Set.mem_range, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨_, rfl⟩; rfl, fun hv ↦ ⟨⟨0, by norm_num⟩, hv.symm⟩⟩
    rw [hproj0, norm_zero, hrange0, csSup_singleton]
  · rw [norm_supportProjector_eq_supportLebesgueConstant hreg,
      supportLebesgueConstant_of_isPureSegmental_eq_sSup hS (hreg.isUnisolvent hr)]

private instance instIsFiniteMeasureRestrictIcc :
    MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
  ⟨by
    rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num⟩

private lemma memLp_comp_projIcc (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    MeasureTheory.MemLp (fun x : ℝ ↦ f (Set.projIcc (-1) 1 (by norm_num) x)) ⊤
      (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  refine MeasureTheory.MemLp.of_bound
    (f.continuous.comp continuous_projIcc).aestronglyMeasurable ‖f‖ ?_
  exact Filter.Eventually.of_forall fun x ↦
    ContinuousMap.norm_coe_le_norm f (Set.projIcc (-1) 1 (by norm_num) x)

/-- Isometric continuous linear embedding of `C([-1, 1], \mathbb{R})` into
`L^\infty([-1, 1]) = \mathrm{Lp}\, \mathbb{R}\, \top\, (\mathrm{volume.restrict}\, [-1, 1])`. -/
def continuousToLpIcc :
    C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ]
      MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_comp_projIcc f).toLp _
      map_add' := fun f g ↦ by
        rw [← MeasureTheory.MemLp.toLp_add (memLp_comp_projIcc f) (memLp_comp_projIcc g)]
        rfl
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MeasureTheory.MemLp.toLp_const_smul c (memLp_comp_projIcc f)]
        rfl }
    1
    fun f ↦ by
      rw [one_mul]
      refine (MeasureTheory.Lp.norm_le_of_ae_bound (norm_nonneg f) ?_).trans_eq ?_
      · filter_upwards [(memLp_comp_projIcc f).coeFn_toLp] with x hx
        change ‖((memLp_comp_projIcc f).toLp _ : ℝ → ℝ) x‖ ≤ ‖f‖
        rw [hx]
        exact ContinuousMap.norm_coe_le_norm f (Set.projIcc (-1) 1 (by norm_num) x)
      · simp

theorem continuousToLpIcc_ae_eq (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    (continuousToLpIcc f : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)]
      fun x : ℝ ↦ f (Set.projIcc (-1) 1 (by norm_num) x) :=
  (memLp_comp_projIcc f).coeFn_toLp

private lemma ae_norm_le_norm_lp_top {μ : MeasureTheory.Measure ℝ}
    (f : MeasureTheory.Lp ℝ ⊤ μ) :
    ∀ᵐ x ∂μ, ‖(f : ℝ → ℝ) x‖ ≤ ‖f‖ := by
  have htop : MeasureTheory.eLpNormEssSup f μ ≠ ∞ := by
    simpa only [MeasureTheory.eLpNorm_exponent_top (MeasureTheory.Lp.aestronglyMeasurable f)]
      using MeasureTheory.Lp.eLpNorm_ne_top f
  filter_upwards [MeasureTheory.ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [MeasureTheory.Lp.norm_def,
    MeasureTheory.eLpNorm_exponent_top (MeasureTheory.Lp.aestronglyMeasurable f),
    ← toReal_eNorm]
  exact (ENNReal.toReal_le_toReal eNorm_ne_top htop).2 hx

/-- `continuousToLpIcc` preserves the uniform / essential-supremum norm:
`‖continuousToLpIcc f‖ = ‖f‖` for every `f \in C([-1, 1], \mathbb{R})`. -/
theorem norm_continuousToLpIcc (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    ‖continuousToLpIcc f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · have hop : ‖continuousToLpIcc‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    exact (continuousToLpIcc.le_opNorm f).trans
      (by simpa [one_mul] using mul_le_mul_of_nonneg_right hop (norm_nonneg f))
  · by_contra! hlt
    have hne : (Set.univ : Set (Set.Icc (-1 : ℝ) 1)).Nonempty := ⟨⟨0, by norm_num⟩, trivial⟩
    obtain ⟨x₀, -, hx₀_max⟩ :=
      isCompact_univ.exists_isMaxOn hne f.continuous.norm.continuousOn
    have hx₀_norm : ‖f‖ = ‖f x₀‖ := by
      refine le_antisymm ?_ (ContinuousMap.norm_coe_le_norm f x₀)
      refine (ContinuousMap.norm_le f (norm_nonneg (f x₀))).mpr fun x ↦ hx₀_max trivial
    rw [hx₀_norm] at hlt
    let M := ‖continuousToLpIcc f‖
    have hcont : Continuous (fun x : ℝ ↦ ‖f (Set.projIcc (-1) 1 (by norm_num) x)‖) :=
      (f.continuous.comp continuous_projIcc).norm
    have hx₀_gt : (M + ‖f x₀‖) / 2 <
        ‖f (Set.projIcc (-1) 1 (by norm_num) x₀.1)‖ := by
      rw [Set.projIcc_of_mem _ x₀.2]
      linarith
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
      ((‖f x₀‖ - M) / 2) (by linarith)
    let a : ℝ := max (-1) (x₀.1 - δ / 2)
    let b : ℝ := min 1 (x₀.1 + δ / 2)
    have hab : a < b := by
      dsimp [a, b]
      have h1 := x₀.2.1
      have h2 := x₀.2.2
      exact max_lt (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith))
    have hsub_Icc : Set.Icc a b ⊆ Set.Icc (-1 : ℝ) 1 := fun x hx ↦
      ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
    have hae := (ae_norm_le_norm_lp_top (continuousToLpIcc f)).and (continuousToLpIcc_ae_eq f)
    have hnull : MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1) (Set.Icc a b) = 0 := by
      refine MeasureTheory.measure_mono_null (fun x hx ↦ ?_) hae
      rintro ⟨hle, heq⟩
      rw [heq] at hle
      have hdist : dist x x₀.1 < δ := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        have hxa : x₀.1 - δ / 2 ≤ x := (le_max_right _ _).trans hx.1
        have hxb : x ≤ x₀.1 + δ / 2 := hx.2.trans (min_le_right _ _)
        exact ⟨by linarith, by linarith⟩
      have hclose := hδ_ball hdist
      rw [Real.dist_eq, Set.projIcc_of_mem _ x₀.2] at hclose
      linarith [(abs_lt.mp hclose).1]
    rw [MeasureTheory.Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr hsub_Icc, Real.volume_Icc] at hnull
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (b - a) :=
      ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact hpos.ne' hnull

private lemma uIoc_subset_Icc (s : Support) :
    Set.uIoc s.left s.right ⊆ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.uIoc_of_le s.left_le_right]
  intro x hx
  have hx' : x ∈ Set.Icc s.left s.right := Set.Ioc_subset_Icc_self hx
  rw [← s.toSet_def] at hx'
  exact s.toSet_subset_Icc hx'

private lemma restrict_uIoc_eq (s : Support) :
    (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)).restrict (Set.uIoc s.left s.right) =
      MeasureTheory.volume.restrict (Set.uIoc s.left s.right) := by
  rw [MeasureTheory.Measure.restrict_restrict measurableSet_uIoc,
    Set.inter_eq_left.mpr (uIoc_subset_Icc s)]

private lemma intervalIntegrable_lp_top (s : Support)
    (f : MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    IntervalIntegrable (f : ℝ → ℝ) MeasureTheory.volume s.left s.right := by
  have hint : MeasureTheory.Integrable (f : ℝ → ℝ)
      (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    (MeasureTheory.Lp.memLp f).integrable le_top
  have hon : MeasureTheory.Integrable (f : ℝ → ℝ)
      ((MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)).restrict
        (Set.uIoc s.left s.right)) := hint.integrableOn
  rw [restrict_uIoc_eq s] at hon
  rw [intervalIntegrable_iff]
  exact hon

private lemma ae_uIoc_of_ae_restrictIcc {P : ℝ → Prop} (s : Support)
    (h : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)), P x) :
    ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc s.left s.right → P x := by
  rw [← MeasureTheory.ae_restrict_iff' measurableSet_uIoc, ← restrict_uIoc_eq s]
  exact MeasureTheory.ae_restrict_of_ae h

private lemma abs_integral_lp_top_le (s : Support)
    (f : MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    |∫ t in s.left..s.right, (f : ℝ → ℝ) t| ≤ s.length * ‖f‖ := by
  have hae : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Set.uIoc s.left s.right → ‖(f : ℝ → ℝ) t‖ ≤ ‖f‖ :=
    ae_uIoc_of_ae_restrictIcc s (ae_norm_le_norm_lp_top f)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
  rw [Real.norm_eq_abs, ← s.length_def, abs_of_nonneg s.length_nonneg, mul_comm] at h
  exact h

/-- Segmental interpolating polynomial `\sum_{i=1}^r (\int_{s_i} f) \widehat{\ell}_{s_i}` for
`f \in L^\infty([-1, 1])`. -/
def segmentProjectorLpPoly {r : ℕ} (S : Fin r → Support)
    (f : MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))) : ℝ[X] :=
  ∑ i : Fin r,
    Polynomial.C (∫ t in (S i).left..(S i).right, (f : ℝ → ℝ) t) * lagrangeSegment S i

theorem segmentProjectorLpPoly_def {r : ℕ} (S : Fin r → Support)
    (f : MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    segmentProjectorLpPoly S f =
      ∑ i : Fin r,
        Polynomial.C (∫ t in (S i).left..(S i).right, (f : ℝ → ℝ) t) * lagrangeSegment S i := by
  rfl

/-- Every polynomial produced by `segmentProjectorLpPoly S` has degree at most `r - 1`. -/
theorem segmentProjectorLpPoly_mem_degreeLE {r : ℕ} (S : Fin r → Support)
    (f : MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    segmentProjectorLpPoly S f ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ) := by
  rw [segmentProjectorLpPoly_def]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (lagrangeSegment_mem_degreeLE S i)

/-- Pure-segmental polynomial interpolation operator `\Pi_r(\mathcal{S}) : L^\infty([-1, 1]) \to
C([-1, 1], \mathbb{R})` mapping `f` to `x \mapsto \sum_{i=1}^r (\int_{s_i} f)
\widehat{\ell}_{s_i}(x)`. -/
def segmentProjectorLp {r : ℕ} (S : Fin r → Support) :
    MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)) →L[ℝ]
      C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (segmentProjectorLpPoly S f).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
      map_add' := fun f g ↦ by
        ext x
        simp only [segmentProjectorLpPoly_def, Polynomial.toContinuousMapOn_apply,
          Polynomial.toContinuousMap_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, ContinuousMap.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcongr : ∫ t in (S i).left..(S i).right, ((f + g : _) : ℝ → ℝ) t =
            ∫ t in (S i).left..(S i).right, ((f : ℝ → ℝ) t + (g : ℝ → ℝ) t) :=
          intervalIntegral.integral_congr_ae
            (ae_uIoc_of_ae_restrictIcc (S i) (MeasureTheory.Lp.coeFn_add f g))
        rw [hcongr, intervalIntegral.integral_add (intervalIntegrable_lp_top (S i) f)
          (intervalIntegrable_lp_top (S i) g), add_mul]
      map_smul' := fun c f ↦ by
        ext x
        simp only [segmentProjectorLpPoly_def, Polynomial.toContinuousMapOn_apply,
          Polynomial.toContinuousMap_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcongr : ∫ t in (S i).left..(S i).right, ((c • f : _) : ℝ → ℝ) t =
            ∫ t in (S i).left..(S i).right, c * (f : ℝ → ℝ) t :=
          intervalIntegral.integral_congr_ae
            (ae_uIoc_of_ae_restrictIcc (S i) (MeasureTheory.Lp.coeFn_smul c f))
        rw [hcongr, intervalIntegral.integral_const_mul, mul_assoc] }
    (∑ i : Fin r,
      (S i).length * ‖(lagrangeSegment S i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖)
    fun f ↦ by
      refine (ContinuousMap.norm_le _ (mul_nonneg
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (S i).length_nonneg (norm_nonneg _))
        (norm_nonneg f))).mpr fun x ↦ ?_
      rw [Real.norm_eq_abs]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, segmentProjectorLpPoly_def,
        Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      calc |∑ i : Fin r,
            (∫ t in (S i).left..(S i).right, (f : ℝ → ℝ) t) * (lagrangeSegment S i).eval x.1|
          ≤ ∑ i : Fin r,
              |∫ t in (S i).left..(S i).right, (f : ℝ → ℝ) t| *
                |(lagrangeSegment S i).eval x.1| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            exact Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
        _ ≤ ∑ i : Fin r, ((S i).length * ‖f‖) *
              ‖(lagrangeSegment S i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul (abs_integral_lp_top_le (S i) f) ?_
              (abs_nonneg _) (mul_nonneg (S i).length_nonneg (norm_nonneg f))
            exact ContinuousMap.norm_coe_le_norm
              ((lagrangeSegment S i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) x
        _ = (∑ i : Fin r,
              (S i).length * ‖(lagrangeSegment S i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖) *
              ‖f‖ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem segmentProjectorLp_def {r : ℕ} (S : Fin r → Support)
    (f : MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    segmentProjectorLp S f =
      (segmentProjectorLpPoly S f).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by rfl

@[simp]
theorem segmentProjectorLp_apply {r : ℕ} (S : Fin r → Support)
    (f : MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)))
    (x : Set.Icc (-1 : ℝ) 1) :
    segmentProjectorLp S f x =
      ∑ i : Fin r,
        (∫ t in (S i).left..(S i).right, (f : ℝ → ℝ) t) * (lagrangeSegment S i).eval x.1 := by
  simp [segmentProjectorLp_def, segmentProjectorLpPoly_def, Polynomial.eval_finsetSum]

/-- Compatibility of `segmentProjectorLp S` with `supportProjector S` on any `L^\infty`
extension `g : ℝ → ℝ` agreeing on `[-1, 1]` with `f \in C([-1, 1], \mathbb{R})`. -/
theorem segmentProjectorLp_toLp_of_eqOn {r : ℕ} {S : Fin r → Support}
    (hS : IsPureSegmental S) (hunis : IsUnisolvent S) {g : ℝ → ℝ}
    (hg : MeasureTheory.MemLp g ⊤ (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)))
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) (heq : ∀ x : Set.Icc (-1 : ℝ) 1, g x.1 = f x) :
    segmentProjectorLp S (hg.toLp g) = supportProjector S f := by
  ext x
  rw [segmentProjectorLp_apply, supportProjector_apply_of_isPureSegmental hS hunis f x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [(S i).rawIntegral_def]
  have hae : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Set.uIoc (S i).left (S i).right →
        (hg.toLp g : ℝ → ℝ) t = f (Set.projIcc (-1) 1 (by norm_num) t) := by
    filter_upwards [ae_uIoc_of_ae_restrictIcc (S i) hg.coeFn_toLp] with t ht hmem
    have ht_Icc : t ∈ Set.Icc (-1 : ℝ) 1 := uIoc_subset_Icc (S i) hmem
    rw [ht hmem, Set.projIcc_of_mem _ ht_Icc, heq ⟨t, ht_Icc⟩]
  exact intervalIntegral.integral_congr_ae hae

/-- Compatibility `(segmentProjectorLp S) \circ continuousToLpIcc = supportProjector S` for every
pure-segmental unisolvent support family `S`. -/
theorem segmentProjectorLp_continuousToLpIcc {r : ℕ} {S : Fin r → Support}
    (hS : IsPureSegmental S) (hunis : IsUnisolvent S) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    segmentProjectorLp S (continuousToLpIcc f) = supportProjector S f :=
  segmentProjectorLp_toLp_of_eqOn hS hunis (memLp_comp_projIcc f) f fun x ↦ by
    rw [Set.projIcc_of_mem _ x.2]

/-- For any pure-segmental unisolvent support family `S` (including overlapping segments), the
operator norm of `segmentProjectorLp S` on `L^\infty([-1, 1])` is bounded above by
`supportLebesgueConstant S`. -/
theorem norm_segmentProjectorLp_le_supportLebesgueConstant {r : ℕ} {S : Fin r → Support}
    (hS : IsPureSegmental S) (hunis : IsUnisolvent S) :
    ‖segmentProjectorLp S‖ ≤ supportLebesgueConstant S := by
  refine ContinuousLinearMap.opNorm_le_bound _ (supportLebesgueConstant_nonneg S) fun f ↦ ?_
  refine (ContinuousMap.norm_le _
    (mul_nonneg (supportLebesgueConstant_nonneg S) (norm_nonneg f))).mpr fun x ↦ ?_
  calc ‖segmentProjectorLp S f x‖
      = |∑ i : Fin r,
          (∫ t in (S i).left..(S i).right, (f : ℝ → ℝ) t) * (lagrangeSegment S i).eval x.1| := by
          rw [segmentProjectorLp_apply, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin r,
          |∫ t in (S i).left..(S i).right, (f : ℝ → ℝ) t| *
            |(lagrangeSegment S i).eval x.1| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin r, ((S i).length * ‖f‖) * |(lagrangeSegment S i).eval x.1| := by
          gcongr with i
          exact abs_integral_lp_top_le (S i) f
    _ = ‖f‖ * ∑ i : Fin r, (S i).length * |(lagrangeSegment S i).eval x.1| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ‖f‖ * supportLebesgueFunction S x := by
          rw [supportLebesgueFunction_of_isPureSegmental hS hunis x]
    _ ≤ ‖f‖ * supportLebesgueConstant S := by
          gcongr
          exact supportLebesgueFunction_le_constant S x
    _ = supportLebesgueConstant S * ‖f‖ := mul_comm _ _

/-- Operator-norm identity `\Vert \Pi_r(\mathcal{S}) \Vert_{L^\infty([-1, 1]) \to C([-1, 1])} =
\Lambda_r(\mathcal{S})` for every pure-segmental regular support family `S`. -/
theorem norm_segmentProjectorLp_eq_supportLebesgueConstant {r : ℕ} {S : Fin r → Support}
    (hS : IsPureSegmental S) (hreg : IsRegular S) :
    ‖segmentProjectorLp S‖ = supportLebesgueConstant S := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hproj0 : segmentProjectorLp S = 0 := by
      ext f x
      simp
    have hfn0 : supportLebesgueFunction S = 0 := by
      ext x
      simp
    rw [hproj0, norm_zero, supportLebesgueConstant_def, hfn0, norm_zero]
  · have hunis : IsUnisolvent S := hreg.isUnisolvent hr
    refine le_antisymm (norm_segmentProjectorLp_le_supportLebesgueConstant hS hunis) ?_
    rw [← norm_supportProjector_eq_supportLebesgueConstant hreg]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    calc ‖supportProjector S f‖
        = ‖segmentProjectorLp S (continuousToLpIcc f)‖ := by
            rw [segmentProjectorLp_continuousToLpIcc hS hunis f]
      _ ≤ ‖segmentProjectorLp S‖ * ‖continuousToLpIcc f‖ :=
            (segmentProjectorLp S).le_opNorm (continuousToLpIcc f)
      _ = ‖segmentProjectorLp S‖ * ‖f‖ := by
            rw [norm_continuousToLpIcc]

end Papers.arxiv_2403_09378
