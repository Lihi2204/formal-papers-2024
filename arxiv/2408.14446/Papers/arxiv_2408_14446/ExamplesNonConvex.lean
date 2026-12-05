module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14446.ExamplesNonConvexBase

/-!
# Section 5.2 (Part 2): Non-Convex `3 × 2` Height Function, Smooth EL Solution, and Maximization

This module completes Section 5.2 (`6v_perm4.tex:1257-1290`) of Gorin–Kenyon (`arXiv:2408.14446`)
in Lean with standard axioms:

1. **Restricted height function and cell continuous density (`nonConvex32HeightFun`)**:
   constructing `nonConvex32HeightFun r hr : HeightFun` from the uniform-marginal density
   `nonConvex32Density r` (`eq_x51`), proving membership in `restrictedHeightSet` and
   `IsCellContinuousDensity`.
2. **Closed-form additive potential, `IsSmoothELSolution`, and small-`|r|` strict maximization**:
   proving the exact closed-cell potential identity `nonConvex32Cell_log_potential`, deriving both
   `IsSmoothELSolution` and `HasAdditiveELPotential` for every `r ≠ 0`, and concluding strict
   unique maximization of `permutonEnergy r` on `restrictedHeightSet` when
   `|r| < smallRThreshold c C`.
-/

@[expose] public section

noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2408_14446

/-! ### 4. Compactness Bounds, Permuton Construction, and `IsCellContinuousDensity` -/

/-- Continuity of `nonConvex32Cell r u v` on `cellIcc nonConvexXGrid nonConvexYGrid u v`. -/
theorem continuousOn_nonConvex32Cell {r : ℝ} (hr : r ≠ 0) (u : Fin 3) (v : Fin 2) :
    ContinuousOn (Function.uncurry (nonConvex32Cell r u v))
      (cellIcc nonConvexXGrid nonConvexYGrid u v) := by
  by_cases hI : nonConvex32Array u v = true
  · have heq : Function.uncurry (nonConvex32Cell r u v) = fun p : ℝ × ℝ ↦
        let (a, b, c, d) := nonConvex32Coeffs r u v
        bilinearGForm r a b c d p.1 p.2 := by
      ext ⟨s, t⟩; exact nonConvex32Cell_of_true r hI s t
    rw [heq]
    exact continuousOn_bilinearGForm r _ _ _ _ fun p hp ↦
      (nonConvex32Den_and_cell_pos hr hI hp).2.1
  · have hIf : nonConvex32Array u v = false := Bool.eq_false_iff.mpr hI
    have heq : Function.uncurry (nonConvex32Cell r u v) = fun _ : ℝ × ℝ ↦ 0 := by
      ext ⟨s, t⟩; exact nonConvex32Cell_of_false r hIf s t
    rw [heq]; exact continuousOn_const

/-- Compactness bounds `0 < c < C` for `nonConvex32Cell r` on the five active closed cells. -/
theorem exists_bounds_nonConvex32Cell {r : ℝ} (hr : r ≠ 0) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      (∀ u v, ContinuousOn (Function.uncurry (nonConvex32Cell r u v))
        (cellIcc nonConvexXGrid nonConvexYGrid u v)) ∧
      (∀ u v, nonConvex32Array u v = true →
        ∀ p ∈ cellIcc nonConvexXGrid nonConvexYGrid u v,
          c ≤ nonConvex32Cell r u v p.1 p.2 ∧ nonConvex32Cell r u v p.1 p.2 ≤ C) := by
  have hcont := fun u v ↦ continuousOn_nonConvex32Cell hr u v
  have hex_cell : ∀ (u : Fin 3) (v : Fin 2), nonConvex32Array u v = true →
      ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ ∀ p ∈ cellIcc nonConvexXGrid nonConvexYGrid u v,
        c₀ ≤ nonConvex32Cell r u v p.1 p.2 ∧ nonConvex32Cell r u v p.1 p.2 ≤ C₀ := by
    intro u v hI
    have hcomp : IsCompact (cellIcc nonConvexXGrid nonConvexYGrid u v) :=
      isCompact_Icc.prod isCompact_Icc
    have hne : (cellIcc nonConvexXGrid nonConvexYGrid u v).Nonempty :=
      ⟨(nonConvexXGrid u.castSucc, nonConvexYGrid v.castSucc),
        ⟨le_rfl, (nonConvexXGrid.strictMono u.castSucc_lt_succ).le⟩,
        ⟨le_rfl, (nonConvexYGrid.strictMono v.castSucc_lt_succ).le⟩⟩
    obtain ⟨p_min, hp_min, hmin⟩ := hcomp.exists_isMinOn hne (hcont u v)
    obtain ⟨p_max, hp_max, hmax⟩ := hcomp.exists_isMaxOn hne (hcont u v)
    exact ⟨nonConvex32Cell r u v p_min.1 p_min.2, nonConvex32Cell r u v p_max.1 p_max.2,
      (nonConvex32Den_and_cell_pos hr hI hp_min).2.2,
      fun p hp ↦ ⟨hmin hp, hmax hp⟩⟩
  obtain ⟨c00, C00, hc00, hb00⟩ := hex_cell 0 0 rfl
  obtain ⟨c01, C01, hc01, hb01⟩ := hex_cell 0 1 rfl
  obtain ⟨c10, C10, hc10, hb10⟩ := hex_cell 1 0 rfl
  obtain ⟨c20, C20, hc20, hb20⟩ := hex_cell 2 0 rfl
  obtain ⟨c21, C21, hc21, hb21⟩ := hex_cell 2 1 rfl
  let c := min (min c00 c01) (min c10 (min c20 c21))
  let C := max (max C00 C01) (max C10 (max C20 C21)) + 1
  have hc_pos : 0 < c := lt_min (lt_min hc00 hc01) (lt_min hc10 (lt_min hc20 hc21))
  have hp00 : ((0 : ℝ), (0 : ℝ)) ∈ cellIcc nonConvexXGrid nonConvexYGrid 0 0 :=
    ⟨⟨le_rfl, (nonConvexXGrid.mem_Icc_zero_one 1).1⟩,
     ⟨le_rfl, (nonConvexYGrid.mem_Icc_zero_one 1).1⟩⟩
  have hc_le_C00 : c ≤ C00 :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans ((hb00 (0, 0) hp00).1.trans
      (hb00 (0, 0) hp00).2)
  have hC00_lt : C00 < C := lt_of_le_of_lt
    ((le_max_left _ _).trans (le_max_left _ _)) (lt_add_one _)
  have hM_le_C : max (max C00 C01) (max C10 (max C20 C21)) ≤ C :=
    le_add_of_nonneg_right zero_le_one
  have hC00 : C00 ≤ C := ((le_max_left C00 C01).trans (le_max_left _ _)).trans hM_le_C
  have hC01 : C01 ≤ C := ((le_max_right C00 C01).trans (le_max_left _ _)).trans hM_le_C
  have hC10 : C10 ≤ C := ((le_max_left C10 _).trans (le_max_right _ _)).trans hM_le_C
  have hC20 : C20 ≤ C :=
    ((le_max_left C20 C21).trans ((le_max_right C10 _).trans (le_max_right _ _))).trans hM_le_C
  have hC21 : C21 ≤ C :=
    ((le_max_right C20 C21).trans ((le_max_right C10 _).trans (le_max_right _ _))).trans hM_le_C
  refine ⟨c, C, hc_pos, hc_le_C00.trans_lt hC00_lt, hcont, fun u v hI p hp ↦ ?_⟩
  fin_cases u <;> fin_cases v
  · exact ⟨((min_le_left _ _).trans (min_le_left _ _)).trans (hb00 p hp).1,
      (hb00 p hp).2.trans hC00⟩
  · exact ⟨((min_le_left _ _).trans (min_le_right _ _)).trans (hb01 p hp).1,
      (hb01 p hp).2.trans hC01⟩
  · exact ⟨((min_le_right _ _).trans (min_le_left _ _)).trans (hb10 p hp).1,
      (hb10 p hp).2.trans hC10⟩
  · exact absurd hI Bool.false_ne_true
  · exact ⟨((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans
        (hb20 p hp).1,
      (hb20 p hp).2.trans hC20⟩
  · exact ⟨((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans
        (hb21 p hp).1,
      (hb21 p hp).2.trans hC21⟩

/-- Measurability, nonnegativity, boundedness, and `IsPermuton` property of `nonConvex32Density r`
for `r ≠ 0`. -/
theorem isPermuton_withDensity_nonConvex32 {r : ℝ} (hr : r ≠ 0) :
    (∀ p, 0 ≤ nonConvex32Density r p) ∧
      Measurable (nonConvex32Density r) ∧
      Integrable (nonConvex32Density r) Permuton.indep.toMeasure ∧
      IsPermuton (Permuton.indep.toMeasure.withDensity
        fun p ↦ ENNReal.ofReal (nonConvex32Density r p)) := by
  obtain ⟨c, C, hc, hcC, _, hbnd⟩ := exists_bounds_nonConvex32Cell hr
  have hC_pos : 0 < C := hc.trans hcC
  have hg0 : ∀ p, 0 ≤ nonConvex32Density r p := fun p ↦ by
    rw [nonConvex32Density_def]
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
    by_cases hp : p ∈ cellIoo nonConvexXGrid nonConvexYGrid u v
    · rw [Set.indicator_of_mem hp]
      by_cases hI : nonConvex32Array u v = true
      · exact hc.le.trans (hbnd u v hI p
          (cellIoo_subset_cellIcc nonConvexXGrid nonConvexYGrid u v hp)).1
      · rw [nonConvex32Cell_of_false r (Bool.eq_false_iff.mpr hI)]
    · simp [hp]
  have hg_le : ∀ p, nonConvex32Density r p ≤ C := fun p ↦ by
    by_cases hex : ∃ u v, p ∈ cellIoo nonConvexXGrid nonConvexYGrid u v
    · obtain ⟨u, v, hp⟩ := hex
      rw [nonConvex32Density_apply_of_mem_cellIoo r u v hp]
      by_cases hI : nonConvex32Array u v = true
      · exact (hbnd u v hI p
          (cellIoo_subset_cellIcc nonConvexXGrid nonConvexYGrid u v hp)).2
      · rw [nonConvex32Cell_of_false r (Bool.eq_false_iff.mpr hI)]
        exact hC_pos.le
    · push Not at hex
      rw [nonConvex32Density_def, Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦
        Set.indicator_of_notMem (hex u v) _]
      exact hC_pos.le
  have hg_meas : Measurable (nonConvex32Density r) := by
    have hfun : nonConvex32Density r = fun p ↦ ∑ u : Fin 3, ∑ v : Fin 2,
        (cellIoo nonConvexXGrid nonConvexYGrid u v).indicator
          (fun q ↦ nonConvex32Cell r u v q.1 q.2) p :=
      funext (nonConvex32Density_def r)
    rw [hfun]
    refine Finset.measurable_sum _ fun u _ ↦ Finset.measurable_sum _ fun v _ ↦ ?_
    by_cases hI : nonConvex32Array u v = true
    · rcases hcoeff : nonConvex32Coeffs r u v with ⟨ca, cb, cc, cd⟩
      have hfn : (fun q : ℝ × ℝ ↦ nonConvex32Cell r u v q.1 q.2) =
          fun q ↦ bilinearGForm r ca cb cc cd q.1 q.2 := by
        ext q
        rw [nonConvex32Cell_of_true r hI q.1 q.2, hcoeff]
      rw [hfn]
      have hm_g : Measurable (fun p : ℝ × ℝ ↦ bilinearGForm r ca cb cc cd p.1 p.2) := by
        have hbf : (fun p : ℝ × ℝ ↦ bilinearGForm r ca cb cc cd p.1 p.2) = fun p ↦
            -((ca * cd - cb * cc) * r * Real.exp (r * (p.1 + p.2))) /
              (bilinearDen r ca cb cc cd p.1 p.2) ^ 2 :=
          funext fun p ↦ bilinearGForm_def r ca cb cc cd p.1 p.2
        rw [hbf]
        exact ((measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_fst.add measurable_snd)))).neg).div
          (((continuous_bilinearDen r ca cb cc cd).measurable).pow_const 2)
      exact hm_g.indicator (isOpen_cellIoo nonConvexXGrid nonConvexYGrid u v).measurableSet
    · have hfn : (fun q : ℝ × ℝ ↦ nonConvex32Cell r u v q.1 q.2) = fun _ ↦ 0 := by
        ext q; exact nonConvex32Cell_of_false r (Bool.eq_false_iff.mpr hI) q.1 q.2
      rw [hfn]
      exact measurable_const.indicator
        (isOpen_cellIoo nonConvexXGrid nonConvexYGrid u v).measurableSet
  let lam2 := Permuton.indep.toMeasure
  have hg_int : Integrable (nonConvex32Density r) lam2 :=
    Integrable.of_bound hg_meas.aestronglyMeasurable C (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 p)]; exact hg_le p)
  let ν := lam2.withDensity (fun p ↦ ENNReal.ofReal (nonConvex32Density r p))
  have hν_real : ∀ {S : Set (ℝ × ℝ)}, MeasurableSet S →
      ν.real S = ∫ p in S, nonConvex32Density r p ∂lam2 := fun {S} hS ↦ by
    rw [measureReal_def, withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ hg0),
      ENNReal.toReal_ofReal (setIntegral_nonneg hS fun p _ ↦ hg0 p)]
  obtain ⟨hrow_marg, hcol_marg⟩ := nonConvex32Density_uniform_marginals hr
  have hstrip_fst : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      ν.real (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) = b - a := by
    intro a b ha hab hb
    rw [hν_real (measurableSet_Icc.prod measurableSet_Icc)]
    have hres : lam2.restrict (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) =
        (volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc 0 1)) := by
      dsimp only [lam2]
      rw [Permuton.indep_def, ← Measure.prod_restrict, unitUniformMeasure_def,
        Measure.restrict_restrict measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_left.mpr (Set.Icc_subset_Icc ha hb), Set.inter_self]
    have hg_prod : Integrable (nonConvex32Density r)
        ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc 0 1))) :=
      hres ▸ hg_int.integrableOn
    rw [hres, integral_prod _ hg_prod, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab]
    have hae_s : (fun s ↦ ∫ t in Set.Icc (0 : ℝ) 1, nonConvex32Density r (s, t)) =ᵐ[volume.restrict
        (Set.uIoc a b)] fun _ ↦ (1 : ℝ) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hab]
      have hfin : ({0, 1 / 3, 2 / 3, 1} : Set ℝ)ᶜ ∈ ae volume :=
        compl_mem_ae_iff.mpr ((Set.toFinite ({0, 1 / 3, 2 / 3, 1} : Set ℝ)).measure_zero volume)
      filter_upwards [hfin] with s hs_not hs_ab
      have hs0 : 0 < s := lt_of_le_of_ne (ha.trans hs_ab.1.le)
        (fun h ↦ hs_not (by simp [h.symm]))
      have hs1 : s < 1 := lt_of_le_of_ne (hs_ab.2.trans hb) (fun h ↦ hs_not (by simp [h]))
      have hs13 : s ≠ 1 / 3 := fun h ↦ hs_not (by simp [h])
      have hs23 : s ≠ 2 / 3 := fun h ↦ hs_not (by simp [h])
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      refine hcol_marg s ?_
      rcases lt_or_gt_of_ne hs13 with h1 | h1
      · exact Or.inl ⟨hs0, h1⟩
      · rcases lt_or_gt_of_ne hs23 with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr ⟨h2, hs1⟩)
    rw [intervalIntegral.integral_congr_ae_restrict hae_s,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hstrip_snd : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      ν.real (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b) = b - a := by
    intro a b ha hab hb
    rw [hν_real (measurableSet_Icc.prod measurableSet_Icc),
      setIntegral_rect_indep hg_int le_rfl zero_le_one le_rfl ha hab hb]
    have hae_t : (fun t ↦ ∫ s in (0 : ℝ)..1, nonConvex32Density r (s, t)) =ᵐ[volume.restrict
        (Set.uIoc a b)] fun _ ↦ (1 : ℝ) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hab]
      have hfin : ({0, 2 / 3, 1} : Set ℝ)ᶜ ∈ ae volume :=
        compl_mem_ae_iff.mpr ((Set.toFinite ({0, 2 / 3, 1} : Set ℝ)).measure_zero volume)
      filter_upwards [hfin] with t ht_not ht_ab
      have ht0 : 0 < t := lt_of_le_of_ne (ha.trans ht_ab.1.le)
        (fun h ↦ ht_not (by simp [h.symm]))
      have ht1 : t < 1 := lt_of_le_of_ne (ht_ab.2.trans hb) (fun h ↦ ht_not (by simp [h]))
      have ht23 : t ≠ 2 / 3 := fun h ↦ ht_not (by simp [h])
      refine hrow_marg t ?_
      rcases lt_or_gt_of_ne ht23 with h1 | h1
      · exact Or.inl ⟨ht0, h1⟩
      · exact Or.inr ⟨h1, ht1⟩
    rw [intervalIntegral.integral_congr_ae_restrict hae_t,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hν_compl : ν (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    withDensity_absolutelyContinuous lam2 _ Permuton.indep.isPermuton.measure_compl_Icc_prod_Icc
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have hunion : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∪
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = Set.univ := Set.union_compl_self _
    have hfin : ν (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
      rw [withDensity_apply _ (measurableSet_Icc.prod measurableSet_Icc),
        ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ hg0)]
      exact ENNReal.ofReal_ne_top
    have hsq1 : ν (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
      rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def,
        hstrip_fst 0 1 le_rfl zero_le_one le_rfl, sub_zero, ENNReal.ofReal_one]
    rw [← hunion, measure_union disjoint_compl_right
      (measurableSet_Icc.prod measurableSet_Icc).compl, hsq1, hν_compl, add_zero]
  have hν_perm : IsPermuton ν :=
    (isPermuton_iff_strip hν_compl).mpr ⟨hstrip_fst, hstrip_snd⟩
  exact ⟨hg0, hg_meas, hg_int, hν_perm⟩

/-- Height function associated to the non-convex `3 × 2` density `eq_x51` (`r ≠ 0`). -/
def nonConvex32HeightFun (r : ℝ) (hr : r ≠ 0) : HeightFun :=
  HeightFun.equivPermuton.symm
    ⟨Permuton.indep.toMeasure.withDensity fun p ↦ ENNReal.ofReal (nonConvex32Density r p),
      (isPermuton_withDensity_nonConvex32 hr).2.2.2⟩

/-- `nonConvex32HeightFun r hr` belongs to `restrictedHeightSet` and admits an explicit
`IsCellContinuousDensity` with `0 < c < C`. -/
theorem exists_isCellContinuousDensity_nonConvex32 {r : ℝ} (hr : r ≠ 0) :
    nonConvex32HeightFun r hr ∈
        restrictedHeightSet nonConvexXGrid nonConvexYGrid nonConvex32Array ∧
      ∃ c C : ℝ, 0 < c ∧ c < C ∧
        IsCellContinuousDensity nonConvexXGrid nonConvexYGrid nonConvex32Array
          c C (nonConvex32HeightFun r hr) (nonConvex32Density r) (nonConvex32Cell r) := by
  obtain ⟨hg0, hg_meas, hg_int, _⟩ := isPermuton_withDensity_nonConvex32 hr
  obtain ⟨c, C, hc, hcC, hcont, hbnd⟩ := exists_bounds_nonConvex32Cell hr
  have hmu : (nonConvex32HeightFun r hr).toPermuton.toMeasure =
      Permuton.indep.toMeasure.withDensity fun p ↦ ENNReal.ofReal (nonConvex32Density r p) :=
    congrArg Permuton.toMeasure (HeightFun.toPermuton_equivPermuton_symm _)
  have hmem : nonConvex32HeightFun r hr ∈
      restrictedHeightSet nonConvexXGrid nonConvexYGrid nonConvex32Array := by
    rw [mem_restrictedHeightSet_iff_measure_cellIcc_eq_zero]
    intro u v hIf
    rw [hmu, withDensity_apply _ (measurableSet_cellIcc nonConvexXGrid nonConvexYGrid u v)]
    have hae0 : ∀ᵐ p ∂(Permuton.indep.toMeasure.restrict
        (cellIcc nonConvexXGrid nonConvexYGrid u v)),
        ENNReal.ofReal (nonConvex32Density r p) = 0 := by
      rw [ae_restrict_iff' (measurableSet_cellIcc nonConvexXGrid nonConvexYGrid u v)]
      filter_upwards [IsCellContinuousDensity.ae_mem_iUnion_cellIoo nonConvexXGrid nonConvexYGrid]
        with p ⟨u', v', hp_oo⟩ hp_cc
      have hu : u' = u := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · linarith [hp_oo.1.2, hp_cc.1.1,
            nonConvexXGrid.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
        · linarith [hp_cc.1.2, hp_oo.1.1,
            nonConvexXGrid.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
      have hv : v' = v := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · linarith [hp_oo.2.2, hp_cc.2.1,
            nonConvexYGrid.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
        · linarith [hp_cc.2.2, hp_oo.2.1,
            nonConvexYGrid.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
      subst hu; subst hv
      rw [nonConvex32Density_apply_of_mem_cellIoo r u' v' hp_oo,
        nonConvex32Cell_of_false r hIf, ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hae0, lintegral_zero]
  refine ⟨hmem, c, C, hc, hcC, hg0, hg_meas, fun x₀ hx₀ y₀ hy₀ ↦ ?_, hcont,
    fun u v p hp ↦ nonConvex32Density_apply_of_mem_cellIoo r u v hp,
    fun u v hIf p _ ↦ nonConvex32Cell_of_false r hIf p.1 p.2, hbnd⟩
  rw [← (nonConvex32HeightFun r hr).measureReal_Icc_one_prod_zero_toPermuton hx₀ hy₀,
    hmu, measureReal_def, withDensity_apply _ (measurableSet_Icc.prod measurableSet_Icc),
    ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ hg0),
    ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc)
      fun p _ ↦ hg0 p),
    setIntegral_rect_indep hg_int hx₀.1 hx₀.2 le_rfl le_rfl hy₀.1 hy₀.2]

/-! ### 5. Additive Potential, `IsSmoothELSolution`, and Small-`|r|` Strict Maximization -/

/-- Positive 1D cell factor `exp(f₁^{u}(s))` for `nonConvex32Cell` (`r ≠ 0`). -/
def nonConvex32ExpF1 (r : ℝ) (u : Fin 3) (s : ℝ) : ℝ :=
  nonConvex32Cell r u 0 s 0 * (nonConvex32Den r 0 0 0 0) ^ 2

theorem nonConvex32ExpF1_def (r : ℝ) (u : Fin 3) (s : ℝ) :
    nonConvex32ExpF1 r u s = nonConvex32Cell r u 0 s 0 * (nonConvex32Den r 0 0 0 0) ^ 2 := rfl

/-- Positive 1D cell factor `exp(f₂^{v}(t))` for `nonConvex32Cell` (`r ≠ 0`). -/
def nonConvex32ExpF2 (r : ℝ) (v : Fin 2) (t : ℝ) : ℝ :=
  if v = 0 then
    Real.exp (r * t) / (nonConvex32Den r 0 0 0 t) ^ 2
  else
    nonConvex32Cell r 0 1 0 t / (nonConvex32Cell r 0 0 0 0 * (nonConvex32Den r 0 0 0 0) ^ 2)

theorem nonConvex32ExpF2_zero (r t : ℝ) :
    nonConvex32ExpF2 r 0 t = Real.exp (r * t) / (nonConvex32Den r 0 0 0 t) ^ 2 := rfl

theorem nonConvex32ExpF2_one (r t : ℝ) :
    nonConvex32ExpF2 r 1 t =
      nonConvex32Cell r 0 1 0 t / (nonConvex32Cell r 0 0 0 0 * (nonConvex32Den r 0 0 0 0) ^ 2) :=
  rfl

/-- **Closed-cell logarithmic potential identity for `nonConvex32Cell`**: on all five closed active
cells `(u, v)` and all `(s, t) ∈ cellIcc nonConvexXGrid nonConvexYGrid u v`,
`Real.log (nonConvex32Cell r u v s t)` decomposes into
`log (nonConvex32ExpF1 r u s) + log (nonConvex32ExpF2 r v t) + 2 r (t - h s t)`. -/
theorem nonConvex32Cell_log_potential {r : ℝ} (hr : r ≠ 0) {u : Fin 3} {v : Fin 2}
    (hI : nonConvex32Array u v = true) {s t : ℝ}
    (hst : (s, t) ∈ cellIcc nonConvexXGrid nonConvexYGrid u v) :
    0 < nonConvex32ExpF1 r u s ∧
      0 < nonConvex32ExpF2 r v t ∧
      Real.log (nonConvex32Cell r u v s t) =
        Real.log (nonConvex32ExpF1 r u s) + Real.log (nonConvex32ExpF2 r v t) +
          2 * r * (t - nonConvex32HeightFun r hr s t) := by
  obtain ⟨_, c, C, _, _, hg⟩ := exists_isCellContinuousDensity_nonConvex32 hr
  let h := nonConvex32HeightFun r hr
  have hs_cc : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(nonConvexXGrid.mem_Icc_zero_one u.castSucc).1.trans hst.1.1,
     hst.1.2.trans (nonConvexXGrid.mem_Icc_zero_one u.succ).2⟩
  have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(nonConvexYGrid.mem_Icc_zero_one v.castSucc).1.trans hst.2.1,
     hst.2.2.trans (nonConvexYGrid.mem_Icc_zero_one v.succ).2⟩
  have ht_sub_h : t - h s t =
      ∫ b in (0 : ℝ)..t, ∫ a in (0 : ℝ)..s, nonConvex32Density r (a, b) := by
    have h0 : h 0 t = t := h.zero_left t ht_cc
    have hm := h.measureReal_rect_toPermuton le_rfl hs_cc.1 hs_cc.2 le_rfl ht_cc.1 ht_cc.2
    rw [h.apply_zero_right, h.apply_zero_right, h0] at hm
    have hwd : h.toPermuton.toMeasure.real (Set.Icc 0 s ×ˢ Set.Icc 0 t) =
        ∫ b in (0 : ℝ)..t, ∫ a in (0 : ℝ)..s, nonConvex32Density r (a, b) := by
      rw [hg.toMeasure_eq_withDensity, measureReal_def,
        withDensity_apply _ (measurableSet_Icc.prod measurableSet_Icc),
        ← ofReal_integral_eq_lintegral_ofReal hg.integrable.integrableOn (ae_of_all _ hg.1),
        ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc)
          fun p _ ↦ hg.1 p),
        setIntegral_rect_indep hg.integrable le_rfl hs_cc.1 hs_cc.2 le_rfl ht_cc.1 ht_cc.2]
    linarith
  have nx1 : nonConvexXGrid.toRealGrid.pts 1 = 1 / 3 := rfl
  have nx2 : nonConvexXGrid.toRealGrid.pts 2 = 2 / 3 := rfl
  have ny1 : nonConvexYGrid.toRealGrid.pts 1 = 2 / 3 := rfl
  have hrect_D : ∀ (u' : Fin 3) (v' : Fin 2), nonConvex32Array u' v' = true →
      ∀ (a₀ a₁ b₀ b₁ : ℝ),
      nonConvexXGrid u'.castSucc ≤ a₀ → a₀ ≤ a₁ → a₁ ≤ nonConvexXGrid u'.succ →
      nonConvexYGrid v'.castSucc ≤ b₀ → b₀ ≤ b₁ → b₁ ≤ nonConvexYGrid v'.succ →
      Real.exp (2 * r * ∫ b in b₀..b₁, ∫ a in a₀..a₁, nonConvex32Density r (a, b)) =
        (nonConvex32Den r u' v' a₀ b₁ ^ 2 * nonConvex32Den r u' v' a₁ b₀ ^ 2) /
          (nonConvex32Den r u' v' a₀ b₀ ^ 2 * nonConvex32Den r u' v' a₁ b₁ ^ 2) := by
    intro u' v' hI' a₀ a₁ b₀ b₁ ha0 ha01 ha1 hb0 hb01 hb1
    rw [hg.integral_rect_eq_gCell u' v' ha0 ha01 ha1 hb0 hb01 hb1]
    rcases hcoeff : nonConvex32Coeffs r u' v' with ⟨ca, cb, cc, cd⟩
    have hcell_eq : ∀ a b, nonConvex32Cell r u' v' a b = bilinearGForm r ca cb cc cd a b :=
      fun a b ↦ by rw [nonConvex32Cell_of_true r hI' a b, hcoeff]
    have hden_eq : ∀ a b, nonConvex32Den r u' v' a b = bilinearDen r ca cb cc cd a b :=
      fun a b ↦ by rw [nonConvex32Den_def, hcoeff]
    simp_rw [hcell_eq]
    have hden_sub : ∀ a ∈ Set.Icc a₀ a₁, ∀ b ∈ Set.Icc b₀ b₁,
        bilinearDen r ca cb cc cd a b ≠ 0 :=
      fun a ha b hb ↦ hden_eq a b ▸ (nonConvex32Den_and_cell_pos hr hI'
        ⟨⟨ha0.trans ha.1, ha.2.trans ha1⟩, ⟨hb0.trans hb.1, hb.2.trans hb1⟩⟩).2.1
    rw [two_mul_integral_rect_bilinearGForm hr ha01 hb01 hden_sub]
    simp_rw [← hden_eq]
    have p01 : 0 < nonConvex32Den r u' v' a₀ b₁ ^ 2 :=
      sq_pos_of_ne_zero (hden_eq a₀ b₁ ▸ hden_sub a₀ ⟨le_rfl, ha01⟩ b₁ ⟨hb01, le_rfl⟩)
    have p10 : 0 < nonConvex32Den r u' v' a₁ b₀ ^ 2 :=
      sq_pos_of_ne_zero (hden_eq a₁ b₀ ▸ hden_sub a₁ ⟨ha01, le_rfl⟩ b₀ ⟨le_rfl, hb01⟩)
    have p00 : 0 < nonConvex32Den r u' v' a₀ b₀ ^ 2 :=
      sq_pos_of_ne_zero (hden_eq a₀ b₀ ▸ hden_sub a₀ ⟨le_rfl, ha01⟩ b₀ ⟨le_rfl, hb01⟩)
    have p11 : 0 < nonConvex32Den r u' v' a₁ b₁ ^ 2 :=
      sq_pos_of_ne_zero (hden_eq a₁ b₁ ▸ hden_sub a₁ ⟨ha01, le_rfl⟩ b₁ ⟨hb01, le_rfl⟩)
    rw [sub_sub, ← Real.log_mul p01.ne' p10.ne', ← Real.log_mul p00.ne' p11.ne',
      ← Real.log_div (mul_pos p01 p10).ne' (mul_pos p00 p11).ne',
      Real.exp_log (div_pos (mul_pos p01 p10) (mul_pos p00 p11))]
  have h0_x0 : (0 : ℝ) ∈ Set.Icc (nonConvexXGrid (0 : Fin 3).castSucc)
      (nonConvexXGrid (0 : Fin 3).succ) := ⟨le_rfl, by norm_num [nx1]⟩
  have h0_y0 : (0 : ℝ) ∈ Set.Icc (nonConvexYGrid (0 : Fin 2).castSucc)
      (nonConvexYGrid (0 : Fin 2).succ) := ⟨le_rfl, by norm_num [ny1]⟩
  have hIu0 : nonConvex32Array u 0 = true := by fin_cases u <;> rfl
  have hs0_mem : (s, (0 : ℝ)) ∈ cellIcc nonConvexXGrid nonConvexYGrid u 0 := ⟨hst.1, h0_y0⟩
  have h00_mem : ((0 : ℝ), (0 : ℝ)) ∈ cellIcc nonConvexXGrid nonConvexYGrid 0 0 := ⟨h0_x0, h0_y0⟩
  have hF1_pos : 0 < nonConvex32ExpF1 r u s := mul_pos
    (nonConvex32Den_and_cell_pos hr hIu0 hs0_mem).2.2
    (sq_pos_of_ne_zero (nonConvex32Den_and_cell_pos hr (u := 0) (v := 0) rfl h00_mem).2.1)
  have hv_cases : v = 0 ∨ v = 1 := by fin_cases v <;> simp
  have hF2_pos : 0 < nonConvex32ExpF2 r v t := by
    rcases hv_cases with rfl | rfl
    · rw [nonConvex32ExpF2_zero]
      exact div_pos (Real.exp_pos _) (sq_pos_of_ne_zero
        (nonConvex32Den_and_cell_pos hr (u := 0) (v := 0) rfl ⟨h0_x0, hst.2⟩).2.1)
    · rw [nonConvex32ExpF2_one]
      exact div_pos
        (nonConvex32Den_and_cell_pos hr (u := 0) (v := 1) rfl ⟨h0_x0, hst.2⟩).2.2
        (mul_pos (nonConvex32Den_and_cell_pos hr (u := 0) (v := 0) rfl h00_mem).2.2
          (sq_pos_of_ne_zero (nonConvex32Den_and_cell_pos hr (u := 0) (v := 0) rfl h00_mem).2.1))
  refine ⟨hF1_pos, hF2_pos, ?_⟩
  -- Prove the multiplicative identity `nonConvex32Cell = ExpF1 * ExpF2 * exp(2 r (t - h s t))`.
  suffices hmul : nonConvex32Cell r u v s t =
      nonConvex32ExpF1 r u s * nonConvex32ExpF2 r v t * Real.exp (2 * r * (t - h s t)) by
    have hlog := congrArg Real.log hmul
    rwa [Real.log_mul (mul_pos hF1_pos hF2_pos).ne' (Real.exp_pos _).ne',
      Real.log_mul hF1_pos.ne' hF2_pos.ne', Real.log_exp] at hlog
  have hsplit_x : ∀ {a₀ a₁ a₂ b₀ b₁ : ℝ}, 0 ≤ a₀ → a₀ ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ 1 →
      0 ≤ b₀ → b₀ ≤ b₁ → b₁ ≤ 1 →
      (∫ b in b₀..b₁, ∫ a in a₀..a₂, nonConvex32Density r (a, b)) =
        (∫ b in b₀..b₁, ∫ a in a₀..a₁, nonConvex32Density r (a, b)) +
          ∫ b in b₀..b₁, ∫ a in a₁..a₂, nonConvex32Density r (a, b) := by
    intro a₀ a₁ a₂ b₀ b₁ ha0 ha01 ha12 ha2 hb0 hb01 hb1
    rw [← setIntegral_rect_indep hg.integrable ha0 (ha01.trans ha12) ha2 hb0 hb01 hb1,
      ← setIntegral_rect_indep hg.integrable ha0 ha01 (ha12.trans ha2) hb0 hb01 hb1,
      ← setIntegral_rect_indep hg.integrable (ha0.trans ha01) ha12 ha2 hb0 hb01 hb1]
    have hunion : Set.Icc a₀ a₂ ×ˢ Set.Icc b₀ b₁ =
        (Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁) ∪ (Set.Icc a₁ a₂ ×ˢ Set.Icc b₀ b₁) := by
      rw [← Set.union_prod, Set.Icc_union_Icc_eq_Icc ha01 ha12]
    have hdisj : AEDisjoint Permuton.indep.toMeasure
        (Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁) (Set.Icc a₁ a₂ ×ˢ Set.Icc b₀ b₁) := by
      change Permuton.indep.toMeasure
        ((Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁) ∩ (Set.Icc a₁ a₂ ×ˢ Set.Icc b₀ b₁)) = 0
      rw [Set.prod_inter_prod, Set.Icc_inter_Icc, max_eq_right ha01, min_eq_left ha12,
        Set.inter_self, Permuton.indep_def, Measure.prod_prod, unitUniformMeasure_def]
      have h0 : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc a₁ a₁) = 0 := by
        rw [Measure.restrict_apply measurableSet_Icc]
        exact measure_mono_null Set.inter_subset_left (by simp)
      rw [h0, zero_mul]
    rw [hunion, setIntegral_union₀ hdisj
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
      hg.integrable.integrableOn hg.integrable.integrableOn]
  have hsplit_y : ∀ {a₀ a₁ b₀ b₁ b₂ : ℝ}, 0 ≤ a₀ → a₀ ≤ a₁ → a₁ ≤ 1 →
      0 ≤ b₀ → b₀ ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 1 →
      (∫ b in b₀..b₂, ∫ a in a₀..a₁, nonConvex32Density r (a, b)) =
        (∫ b in b₀..b₁, ∫ a in a₀..a₁, nonConvex32Density r (a, b)) +
          ∫ b in b₁..b₂, ∫ a in a₀..a₁, nonConvex32Density r (a, b) := by
    intro a₀ a₁ b₀ b₁ b₂ ha0 ha01 ha1 hb0 hb01 hb12 hb2
    rw [← setIntegral_rect_indep hg.integrable ha0 ha01 ha1 hb0 (hb01.trans hb12) hb2,
      ← setIntegral_rect_indep hg.integrable ha0 ha01 ha1 hb0 hb01 (hb12.trans hb2),
      ← setIntegral_rect_indep hg.integrable ha0 ha01 ha1 (hb0.trans hb01) hb12 hb2]
    have hunion : Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₂ =
        (Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁) ∪ (Set.Icc a₀ a₁ ×ˢ Set.Icc b₁ b₂) := by
      rw [← Set.prod_union, Set.Icc_union_Icc_eq_Icc hb01 hb12]
    have hdisj : AEDisjoint Permuton.indep.toMeasure
        (Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁) (Set.Icc a₀ a₁ ×ˢ Set.Icc b₁ b₂) := by
      change Permuton.indep.toMeasure
        ((Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁) ∩ (Set.Icc a₀ a₁ ×ˢ Set.Icc b₁ b₂)) = 0
      rw [Set.prod_inter_prod, Set.inter_self, Set.Icc_inter_Icc, max_eq_right hb01,
        min_eq_left hb12, Permuton.indep_def, Measure.prod_prod, unitUniformMeasure_def]
      have h0 : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc b₁ b₁) = 0 := by
        rw [Measure.restrict_apply measurableSet_Icc]
        exact measure_mono_null Set.inter_subset_left (by simp)
      rw [h0, mul_zero]
    rw [hunion, setIntegral_union₀ hdisj
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
      hg.integrable.integrableOn hg.integrable.integrableOn]
  let q := Real.exp (-r / 6)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have h1q : 1 + q ≠ 0 := by positivity
  have h1q2 : 1 + q ^ 2 ≠ 0 := by positivity
  have hexp_sum : ∀ a b : ℝ, Real.exp (r * (a + b)) = Real.exp (r * a) * Real.exp (r * b) :=
    fun a b ↦ by rw [mul_add, Real.exp_add]
  have hd_ne : ∀ (u' : Fin 3) (v' : Fin 2), nonConvex32Array u' v' = true →
      ∀ (a b : ℝ), (a, b) ∈ cellIcc nonConvexXGrid nonConvexYGrid u' v' →
        nonConvex32Den r u' v' a b ≠ 0 :=
    fun u' v' hI' _ _ hab ↦ (nonConvex32Den_and_cell_pos hr hI' hab).2.1
  have hc_cell : ∀ (u' : Fin 3) (v' : Fin 2), nonConvex32Array u' v' = true →
      ∀ a b, nonConvex32Cell r u' v' a b =
        -(((nonConvex32Coeffs r u' v').1 * (nonConvex32Coeffs r u' v').2.2.2 -
            (nonConvex32Coeffs r u' v').2.1 * (nonConvex32Coeffs r u' v').2.2.1) *
          r * Real.exp (r * (a + b))) / nonConvex32Den r u' v' a b ^ 2 := by
    intro u' v' hI' a b
    rw [nonConvex32Cell_of_true r hI' a b, nonConvex32Den_def]
    rcases nonConvex32Coeffs r u' v' with ⟨ca, cb, cc, cd⟩
    exact bilinearGForm_def r ca cb cc cd a b
  rw [ht_sub_h]
  have hu_cases : u = 0 ∨ u = 1 ∨ u = 2 := by fin_cases u <;> simp
  rcases hu_cases with rfl | rfl | rfl <;> rcases hv_cases with rfl | rfl
  · -- Cell `(0, 0)`: `s ∈ [0, 1/3]`, `t ∈ [0, 2/3]`
    change s ∈ Set.Icc 0 (1 / 3) ∧ t ∈ Set.Icc 0 (2 / 3) at hst
    rw [hrect_D 0 0 rfl 0 s 0 t le_rfl hst.1.1 hst.1.2 le_rfl hst.2.1 hst.2.2]
    have d_st := hd_ne 0 0 rfl s t hst
    have d_s0 := hd_ne 0 0 rfl s 0 ⟨hst.1, h0_y0⟩
    have d_0t := hd_ne 0 0 rfl 0 t ⟨h0_x0, hst.2⟩
    have d_00 := hd_ne 0 0 rfl 0 0 h00_mem
    rw [nonConvex32ExpF1_def, nonConvex32ExpF2_zero,
      hc_cell 0 0 rfl s t, hc_cell 0 0 rfl s 0, nonConvex32Coeffs_00]
    dsimp only
    rw [hexp_sum s t, add_zero]
    generalize Real.exp (-r / 6) = qv
    field_simp [d_st, d_s0, d_0t, d_00]
  · -- Cell `(0, 1)`: `s ∈ [0, 1/3]`, `t ∈ [2/3, 1]`
    change s ∈ Set.Icc 0 (1 / 3) ∧ t ∈ Set.Icc (2 / 3) 1 at hst
    rw [hsplit_y le_rfl hst.1.1 hs_cc.2 le_rfl (by norm_num : (0 : ℝ) ≤ 2 / 3) hst.2.1 hst.2.2,
      mul_add, Real.exp_add,
      hrect_D 0 0 rfl 0 s 0 (2 / 3) le_rfl hst.1.1 hst.1.2 le_rfl (by norm_num) le_rfl,
      hrect_D 0 1 rfl 0 s (2 / 3) t le_rfl hst.1.1 hst.1.2 le_rfl hst.2.1 hst.2.2]
    have d01_st := hd_ne 0 1 rfl s t hst
    have d01_0t := hd_ne 0 1 rfl 0 t ⟨h0_x0, hst.2⟩
    have d00_s0 := hd_ne 0 0 rfl s 0 ⟨hst.1, h0_y0⟩
    have d00_00 := hd_ne 0 0 rfl 0 0 h00_mem
    have d00_s1 := hd_ne 0 0 rfl s (2 / 3) ⟨hst.1, ⟨by norm_num, le_rfl⟩⟩
    have d00_01 := hd_ne 0 0 rfl 0 (2 / 3) ⟨h0_x0, ⟨by norm_num, le_rfl⟩⟩
    have br_s : nonConvex32Den r 0 1 s (2 / 3) =
        q / (1 + q ^ 2) * nonConvex32Den r 0 0 s (2 / 3) := by
      have h1 := (nonConvex32Den_boundary_ratios r s (2 / 3)).2.2.1
      field_simp [h1q2]; linarith
    have br_0 : nonConvex32Den r 0 1 0 (2 / 3) =
        q / (1 + q ^ 2) * nonConvex32Den r 0 0 0 (2 / 3) := by
      have h1 := (nonConvex32Den_boundary_ratios r 0 (2 / 3)).2.2.1
      field_simp [h1q2]; linarith
    have hg00_00_ne : nonConvex32Cell r 0 0 0 0 ≠ 0 :=
      (nonConvex32Den_and_cell_pos hr (u := 0) (v := 0) rfl h00_mem).2.2.ne'
    rw [nonConvex32ExpF1_def, nonConvex32ExpF2_one, br_s, br_0]
    rw [hc_cell 0 0 rfl 0 0, nonConvex32Coeffs_00] at hg00_00_ne
    dsimp only at hg00_00_ne
    have hnum00_ne : -(((1 : ℝ) * (-q ^ 3 + q ^ 4 + q ^ 7) - -1 * -1) * r *
        Real.exp (r * (0 + 0))) ≠ 0 := fun h0 ↦ hg00_00_ne (by
          change -(((1 : ℝ) * (-q ^ 3 + q ^ 4 + q ^ 7) - -1 * -1) * r *
            Real.exp (r * (0 + 0))) / nonConvex32Den r 0 0 0 0 ^ 2 = 0
          rw [h0, zero_div])
    rw [hc_cell 0 1 rfl s t, hc_cell 0 0 rfl s 0, hc_cell 0 1 rfl 0 t, hc_cell 0 0 rfl 0 0,
      nonConvex32Coeffs_01, nonConvex32Coeffs_00]
    dsimp only
    simp only [hexp_sum, add_zero, zero_add, mul_zero, Real.exp_zero, mul_one] at hnum00_ne ⊢
    dsimp only [q] at hnum00_ne hq_ne h1q2 ⊢
    generalize Real.exp (-r / 6) = qv at hnum00_ne hq_ne h1q2 ⊢
    have hp00_ne : qv ^ 3 * (-1 + qv + qv ^ 4) - 1 ≠ 0 :=
      fun h0 ↦ hnum00_ne (by linear_combination -r * h0)
    field_simp [d01_st, d01_0t, d00_s0, d00_00, d00_s1, d00_01, hp00_ne, hq_ne, h1q2]
  · -- Cell `(1, 0)`: `s ∈ [1/3, 2/3]`, `t ∈ [0, 2/3]`
    change s ∈ Set.Icc (1 / 3) (2 / 3) ∧ t ∈ Set.Icc 0 (2 / 3) at hst
    rw [hsplit_x le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 3) hst.1.1 hs_cc.2 le_rfl hst.2.1 ht_cc.2,
      mul_add, Real.exp_add,
      hrect_D 0 0 rfl 0 (1 / 3) 0 t le_rfl (by norm_num) le_rfl le_rfl hst.2.1 hst.2.2,
      hrect_D 1 0 rfl (1 / 3) s 0 t le_rfl hst.1.1 hst.1.2 le_rfl hst.2.1 hst.2.2]
    have d10_st := hd_ne 1 0 rfl s t hst
    have d10_s0 := hd_ne 1 0 rfl s 0 ⟨hst.1, h0_y0⟩
    have d10_1t := hd_ne 1 0 rfl (1 / 3) t ⟨⟨le_rfl, by norm_num [nx2]⟩, hst.2⟩
    have d10_10 := hd_ne 1 0 rfl (1 / 3) 0 ⟨⟨le_rfl, by norm_num [nx2]⟩, h0_y0⟩
    have d00_0t := hd_ne 0 0 rfl 0 t ⟨h0_x0, hst.2⟩
    have d00_00 := hd_ne 0 0 rfl 0 0 h00_mem
    rw [nonConvex32ExpF1_def, nonConvex32ExpF2_zero,
      (nonConvex32Den_boundary_ratios r (1 / 3) t).1,
      (nonConvex32Den_boundary_ratios r (1 / 3) 0).1,
      hc_cell 1 0 rfl s t, hc_cell 1 0 rfl s 0, nonConvex32Coeffs_10]
    dsimp only
    rw [hexp_sum s t, add_zero]
    dsimp only [q] at h1q ⊢
    generalize Real.exp (-r / 6) = qv at h1q ⊢
    field_simp [d10_st, d10_s0, d10_1t, d10_10, d00_0t, d00_00, h1q]
  · exact absurd hI Bool.false_ne_true
  · -- Cell `(2, 0)`: `s ∈ [2/3, 1]`, `t ∈ [0, 2/3]`
    change s ∈ Set.Icc (2 / 3) 1 ∧ t ∈ Set.Icc 0 (2 / 3) at hst
    rw [hsplit_x le_rfl (by norm_num : (0 : ℝ) ≤ 2 / 3) hst.1.1 hs_cc.2 le_rfl hst.2.1 ht_cc.2,
      hsplit_x le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num) (by norm_num)
        le_rfl hst.2.1 ht_cc.2,
      mul_add, mul_add, Real.exp_add, Real.exp_add,
      hrect_D 0 0 rfl 0 (1 / 3) 0 t le_rfl (by norm_num) le_rfl le_rfl hst.2.1 hst.2.2,
      hrect_D 1 0 rfl (1 / 3) (2 / 3) 0 t le_rfl (by norm_num) le_rfl le_rfl hst.2.1 hst.2.2,
      hrect_D 2 0 rfl (2 / 3) s 0 t le_rfl hst.1.1 hst.1.2 le_rfl hst.2.1 hst.2.2]
    have d20_st := hd_ne 2 0 rfl s t hst
    have d20_s0 := hd_ne 2 0 rfl s 0 ⟨hst.1, h0_y0⟩
    have d10_1t := hd_ne 1 0 rfl (1 / 3) t ⟨⟨le_rfl, by norm_num [nx2]⟩, hst.2⟩
    have d10_10 := hd_ne 1 0 rfl (1 / 3) 0 ⟨⟨le_rfl, by norm_num [nx2]⟩, h0_y0⟩
    have d10_2t := hd_ne 1 0 rfl (2 / 3) t ⟨⟨by norm_num [nx1], le_rfl⟩, hst.2⟩
    have d10_20 := hd_ne 1 0 rfl (2 / 3) 0 ⟨⟨by norm_num [nx1], le_rfl⟩, h0_y0⟩
    have d00_0t := hd_ne 0 0 rfl 0 t ⟨h0_x0, hst.2⟩
    have d00_00 := hd_ne 0 0 rfl 0 0 h00_mem
    rw [nonConvex32ExpF1_def, nonConvex32ExpF2_zero,
      (nonConvex32Den_boundary_ratios r (1 / 3) t).1,
      (nonConvex32Den_boundary_ratios r (1 / 3) 0).1,
      (nonConvex32Den_boundary_ratios r (2 / 3) t).2.1,
      (nonConvex32Den_boundary_ratios r (2 / 3) 0).2.1,
      hc_cell 2 0 rfl s t, hc_cell 2 0 rfl s 0, nonConvex32Coeffs_20]
    dsimp only
    rw [hexp_sum s t, add_zero]
    dsimp only [q] at h1q ⊢
    generalize Real.exp (-r / 6) = qv at h1q ⊢
    field_simp [d20_st, d20_s0, d10_1t, d10_10, d10_2t, d10_20, d00_0t, d00_00, h1q]
  · -- Cell `(2, 1)`: `s ∈ [2/3, 1]`, `t ∈ [2/3, 1]`
    change s ∈ Set.Icc (2 / 3) 1 ∧ t ∈ Set.Icc (2 / 3) 1 at hst
    have hzero_hole : (∫ b in (2 / 3 : ℝ)..t,
        ∫ a in (1 / 3 : ℝ)..(2 / 3), nonConvex32Density r (a, b)) = 0 := by
      rw [hg.integral_rect_eq_gCell 1 1 (a₁ := 1 / 3) (a₂ := 2 / 3) (b₁ := 2 / 3) (b₂ := t)
        le_rfl (by norm_num) le_rfl le_rfl hst.2.1 hst.2.2]
      have h11 : nonConvex32Cell r 1 1 = fun _ _ ↦ 0 :=
        funext fun a ↦ funext fun b ↦ nonConvex32Cell_of_false r rfl a b
      simp [h11]
    rw [hsplit_y le_rfl hs_cc.1 hs_cc.2 le_rfl (by norm_num : (0 : ℝ) ≤ 2 / 3) hst.2.1 hst.2.2,
      hsplit_x le_rfl (by norm_num : (0 : ℝ) ≤ 2 / 3) hst.1.1 hs_cc.2 le_rfl (by norm_num)
        (by norm_num),
      hsplit_x le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num) (by norm_num)
        le_rfl (by norm_num) (by norm_num),
      hsplit_x le_rfl (by norm_num : (0 : ℝ) ≤ 2 / 3) hst.1.1 hs_cc.2
        (by norm_num) hst.2.1 hst.2.2,
      hsplit_x le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num) (by norm_num)
        (by norm_num) hst.2.1 hst.2.2,
      hzero_hole, add_zero]
    simp only [mul_add, Real.exp_add]
    rw [hrect_D 0 0 rfl 0 (1 / 3) 0 (2 / 3) le_rfl (by norm_num) le_rfl le_rfl (by norm_num) le_rfl,
      hrect_D 1 0 rfl (1 / 3) (2 / 3) 0 (2 / 3) le_rfl (by norm_num) le_rfl le_rfl
        (by norm_num) le_rfl,
      hrect_D 2 0 rfl (2 / 3) s 0 (2 / 3) le_rfl hst.1.1 hst.1.2 le_rfl (by norm_num) le_rfl,
      hrect_D 0 1 rfl 0 (1 / 3) (2 / 3) t le_rfl (by norm_num) le_rfl le_rfl hst.2.1 hst.2.2,
      hrect_D 2 1 rfl (2 / 3) s (2 / 3) t le_rfl hst.1.1 hst.1.2 le_rfl hst.2.1 hst.2.2]
    have d21_st := hd_ne 2 1 rfl s t hst
    have d20_s0 := hd_ne 2 0 rfl s 0 ⟨hst.1, h0_y0⟩
    have d01_0t := hd_ne 0 1 rfl 0 t ⟨h0_x0, hst.2⟩
    have d00_00 := hd_ne 0 0 rfl 0 0 h00_mem
    have d00_01 := hd_ne 0 0 rfl 0 (2 / 3) ⟨h0_x0, ⟨by norm_num, le_rfl⟩⟩
    have d10_10 := hd_ne 1 0 rfl (1 / 3) 0 ⟨⟨le_rfl, by norm_num [nx2]⟩, h0_y0⟩
    have d10_11 := hd_ne 1 0 rfl (1 / 3) (2 / 3)
      ⟨⟨le_rfl, by norm_num [nx2]⟩, ⟨by norm_num, le_rfl⟩⟩
    have d10_20 := hd_ne 1 0 rfl (2 / 3) 0 ⟨⟨by norm_num [nx1], le_rfl⟩, h0_y0⟩
    have d20_s1 := hd_ne 2 0 rfl s (2 / 3) ⟨hst.1, ⟨by norm_num, le_rfl⟩⟩
    have d01_1t := hd_ne 0 1 rfl (1 / 3) t ⟨⟨by norm_num, le_rfl⟩, hst.2⟩
    have br_10_eq : nonConvex32Den r 1 0 (2 / 3) (2 / 3) =
        nonConvex32Den r 1 0 (1 / 3) (2 / 3) := by
      have he13 : Real.exp (r * (1 / 3 : ℝ)) = 1 / q ^ 2 := by
        rw [show r * (1 / 3 : ℝ) = -((2 : ℕ) * (-r / 6)) by push_cast; ring,
          Real.exp_neg, Real.exp_nat_mul, one_div]
      have he23 : Real.exp (r * (2 / 3 : ℝ)) = 1 / q ^ 4 := by
        rw [show r * (2 / 3 : ℝ) = -((4 : ℕ) * (-r / 6)) by push_cast; ring,
          Real.exp_neg, Real.exp_nat_mul, one_div]
      rw [nonConvex32Den_def, nonConvex32Den_def, nonConvex32Coeffs_10]
      dsimp only
      rw [bilinearDen_def, bilinearDen_def,
        hexp_sum (2 / 3) (2 / 3), hexp_sum (1 / 3) (2 / 3), he13, he23]
      dsimp only [q] at hq_ne ⊢
      generalize Real.exp (-r / 6) = qv at hq_ne ⊢
      field_simp [hq_ne]; ring
    have br_01_0 : nonConvex32Den r 0 1 0 (2 / 3) =
        q / (1 + q ^ 2) * nonConvex32Den r 0 0 0 (2 / 3) := by
      have h1 := (nonConvex32Den_boundary_ratios r 0 (2 / 3)).2.2.1
      field_simp [h1q2]; linarith
    have br_01_1 : nonConvex32Den r 0 1 (1 / 3) (2 / 3) =
        q / (1 + q ^ 2) * ((1 + q) * nonConvex32Den r 1 0 (1 / 3) (2 / 3)) := by
      have h1 := (nonConvex32Den_boundary_ratios r (1 / 3) (2 / 3)).2.2.1
      rw [(nonConvex32Den_boundary_ratios r (1 / 3) (2 / 3)).1] at h1
      field_simp [h1q2]; linarith
    have br_21_s : nonConvex32Den r 2 1 s (2 / 3) =
        q ^ 4 / (1 + q ^ 2) * nonConvex32Den r 2 0 s (2 / 3) := by
      have h1 := (nonConvex32Den_boundary_ratios r s (2 / 3)).2.2.2.1
      field_simp [h1q2]; linarith
    have br_21_2t : nonConvex32Den r 2 1 (2 / 3) t = q ^ 3 * nonConvex32Den r 0 1 (1 / 3) t :=
      (nonConvex32Den_boundary_ratios r 0 t).2.2.2.2
    have br_21_22 : nonConvex32Den r 2 1 (2 / 3) (2 / 3) =
        q ^ 4 / (1 + q ^ 2) * ((1 + q) * nonConvex32Den r 1 0 (2 / 3) (2 / 3)) := by
      have h1 := (nonConvex32Den_boundary_ratios r (2 / 3) (2 / 3)).2.2.2.1
      rw [(nonConvex32Den_boundary_ratios r (2 / 3) (2 / 3)).2.1] at h1
      field_simp [h1q2]; linarith
    rw [br_21_22, br_21_2t, br_21_s, br_01_1, br_01_0,
      (nonConvex32Den_boundary_ratios r (1 / 3) (2 / 3)).1,
      (nonConvex32Den_boundary_ratios r (1 / 3) 0).1,
      (nonConvex32Den_boundary_ratios r (2 / 3) (2 / 3)).2.1,
      (nonConvex32Den_boundary_ratios r (2 / 3) 0).2.1, br_10_eq]
    have hg00_00_ne : nonConvex32Cell r 0 0 0 0 ≠ 0 :=
      (nonConvex32Den_and_cell_pos hr (u := 0) (v := 0) rfl h00_mem).2.2.ne'
    rw [nonConvex32ExpF1_def, nonConvex32ExpF2_one]
    rw [hc_cell 0 0 rfl 0 0, nonConvex32Coeffs_00] at hg00_00_ne
    dsimp only at hg00_00_ne
    have hnum00_ne : -(((1 : ℝ) * (-q ^ 3 + q ^ 4 + q ^ 7) - -1 * -1) * r *
        Real.exp (r * (0 + 0))) ≠ 0 := fun h0 ↦ hg00_00_ne (by
          change -(((1 : ℝ) * (-q ^ 3 + q ^ 4 + q ^ 7) - -1 * -1) * r *
            Real.exp (r * (0 + 0))) / nonConvex32Den r 0 0 0 0 ^ 2 = 0
          rw [h0, zero_div])
    rw [hc_cell 2 1 rfl s t, hc_cell 2 0 rfl s 0, hc_cell 0 1 rfl 0 t, hc_cell 0 0 rfl 0 0,
      nonConvex32Coeffs_21, nonConvex32Coeffs_20, nonConvex32Coeffs_01, nonConvex32Coeffs_00]
    dsimp only
    simp only [hexp_sum, add_zero, zero_add, mul_zero, Real.exp_zero, mul_one] at hnum00_ne ⊢
    dsimp only [q] at hnum00_ne hq_ne h1q h1q2 ⊢
    generalize Real.exp (-r / 6) = qv at hnum00_ne hq_ne h1q h1q2 ⊢
    have hp00_ne : -1 - qv ^ 3 + qv ^ 4 + qv ^ 7 ≠ 0 :=
      fun h0 ↦ hnum00_ne (by linear_combination -r * h0)
    have hp00_ne' : qv ^ 3 * (-1 + qv + qv ^ 4) - 1 ≠ 0 :=
      fun h0 ↦ hnum00_ne (by linear_combination -r * h0)
    field_simp [d21_st, d20_s0, d01_0t, d00_00, d00_01, d10_10, d10_11, d10_20,
      d20_s1, d01_1t, hp00_ne, hp00_ne', hq_ne, h1q, h1q2]
    ring

/-- **Full Section 5.2 main theorem (`eq_x51`, `6v_perm4.tex:1257-1290`)**: for every `r ≠ 0`,
`nonConvex32HeightFun r hr` solves `IsSmoothELSolution` on `(nonConvexXGrid, nonConvexYGrid,
nonConvex32Array)` with `0 < c < C`, `nonConvex32Density r` satisfies `HasAdditiveELPotential`, and
whenever `|r| < smallRThreshold c C`, `nonConvex32HeightFun r hr` is the strict unique maximizer of
`permutonEnergy r` on `restrictedHeightSet`! -/
theorem nonConvex32_smoothELSolution_and_maximizer {r : ℝ} (hr : r ≠ 0) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      IsCellContinuousDensity nonConvexXGrid nonConvexYGrid nonConvex32Array
        c C (nonConvex32HeightFun r hr) (nonConvex32Density r) (nonConvex32Cell r) ∧
      IsSmoothELSolution nonConvexXGrid nonConvexYGrid nonConvex32Array
        r c C (nonConvex32HeightFun r hr) ∧
      HasAdditiveELPotential nonConvexXGrid nonConvexYGrid nonConvex32Array
        r (nonConvex32Density r) ∧
      (|r| < smallRThreshold c C →
        ∀ h ∈ restrictedHeightSet nonConvexXGrid nonConvexYGrid nonConvex32Array,
          h ≠ nonConvex32HeightFun r hr →
          permutonEnergy r h < permutonEnergy r (nonConvex32HeightFun r hr)) := by
  obtain ⟨hmem, c, C, hc, hcC, hg⟩ := exists_isCellContinuousDensity_nonConvex32 hr
  let h₀ := nonConvex32HeightFun r hr
  have hel : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 < x₁ → x₁ ≤ x₂ → x₂ < 1 → 0 < y₁ → y₁ ≤ y₂ → y₂ < 1 →
      0 < quadLimLL (nonConvex32Density r) x₁ y₁ →
      0 < quadLimRR (nonConvex32Density r) x₂ y₂ →
      0 < quadLimLR (nonConvex32Density r) x₁ y₂ →
      0 < quadLimRL (nonConvex32Density r) x₂ y₁ →
      Real.log ((quadLimLL (nonConvex32Density r) x₁ y₁ *
          quadLimRR (nonConvex32Density r) x₂ y₂) /
        (quadLimLR (nonConvex32Density r) x₁ y₂ *
          quadLimRL (nonConvex32Density r) x₂ y₁)) -
        2 * r * ∫ t in y₁..y₂, ∫ s in x₁..x₂, nonConvex32Density r (s, t) = 0 := by
    intro x₁ x₂ y₁ y₂ hx1 hx12 hx2 hy1 hy12 hy2 hLL hRR hLR hRL
    have hx1_oo : x₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx1, hx12.trans_lt hx2⟩
    have hx2_oo : x₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx1.trans_le hx12, hx2⟩
    have hy1_oo : y₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy1, hy12.trans_lt hy2⟩
    have hy2_oo : y₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy1.trans_le hy12, hy2⟩
    rw [hg.quadLimLL_eq hx1_oo hy1_oo] at hLL ⊢
    rw [hg.quadLimRR_eq hx2_oo hy2_oo] at hRR ⊢
    rw [hg.quadLimLR_eq hx1_oo hy2_oo] at hLR ⊢
    rw [hg.quadLimRL_eq hx2_oo hy1_oo] at hRL ⊢
    let u₁ := nonConvexXGrid.leftCellIdx x₁ hx1_oo.1 hx1_oo.2.le
    let u₂ := nonConvexXGrid.rightCellIdx x₂ hx2_oo.1.le hx2_oo.2
    let v₁ := nonConvexYGrid.leftCellIdx y₁ hy1_oo.1 hy1_oo.2.le
    let v₂ := nonConvexYGrid.rightCellIdx y₂ hy2_oo.1.le hy2_oo.2
    have hm11 : (x₁, y₁) ∈ cellIcc nonConvexXGrid nonConvexYGrid u₁ v₁ := by
      obtain ⟨a, b⟩ := nonConvexXGrid.mem_leftCellIdx hx1_oo.1 hx1_oo.2.le
      obtain ⟨c', d⟩ := nonConvexYGrid.mem_leftCellIdx hy1_oo.1 hy1_oo.2.le
      exact ⟨⟨a.le, b⟩, ⟨c'.le, d⟩⟩
    have hm22 : (x₂, y₂) ∈ cellIcc nonConvexXGrid nonConvexYGrid u₂ v₂ := by
      obtain ⟨a, b⟩ := nonConvexXGrid.mem_rightCellIdx hx2_oo.1.le hx2_oo.2
      obtain ⟨c', d⟩ := nonConvexYGrid.mem_rightCellIdx hy2_oo.1.le hy2_oo.2
      exact ⟨⟨a, b.le⟩, ⟨c', d.le⟩⟩
    have hm12 : (x₁, y₂) ∈ cellIcc nonConvexXGrid nonConvexYGrid u₁ v₂ := ⟨hm11.1, hm22.2⟩
    have hm21 : (x₂, y₁) ∈ cellIcc nonConvexXGrid nonConvexYGrid u₂ v₁ := ⟨hm22.1, hm11.2⟩
    have hI_of_pos : ∀ {u' v'} {p : ℝ × ℝ}, p ∈ cellIcc nonConvexXGrid nonConvexYGrid u' v' →
        0 < nonConvex32Cell r u' v' p.1 p.2 → nonConvex32Array u' v' = true := by
      intro u' v' p hp hpos
      by_contra hf
      have hfalse : nonConvex32Array u' v' = false := Bool.eq_false_iff.mpr hf
      rw [hg.2.2.2.2.2.1 u' v' hfalse p hp] at hpos
      exact lt_irrefl 0 hpos
    have l11 := (nonConvex32Cell_log_potential hr (hI_of_pos hm11 hLL) hm11).2.2
    have l22 := (nonConvex32Cell_log_potential hr (hI_of_pos hm22 hRR) hm22).2.2
    have l12 := (nonConvex32Cell_log_potential hr (hI_of_pos hm12 hLR) hm12).2.2
    have l21 := (nonConvex32Cell_log_potential hr (hI_of_pos hm21 hRL) hm21).2.2
    rw [Real.log_div (mul_pos hLL hRR).ne' (mul_pos hLR hRL).ne',
      Real.log_mul hLL.ne' hRR.ne', Real.log_mul hLR.ne' hRL.ne',
      l11, l22, l12, l21]
    have hrect_int : (∫ t in y₁..y₂, ∫ s in x₁..x₂, nonConvex32Density r (s, t)) =
        -(h₀ x₁ y₁ + h₀ x₂ y₂ - h₀ x₁ y₂ - h₀ x₂ y₁) := by
      rw [← setIntegral_rect_indep hg.integrable hx1.le hx12 hx2.le hy1.le hy12 hy2.le,
        ← h₀.measureReal_rect_toPermuton hx1.le hx12 hx2.le hy1.le hy12 hy2.le,
        hg.toMeasure_eq_withDensity, measureReal_def,
        withDensity_apply _ (measurableSet_Icc.prod measurableSet_Icc),
        ← ofReal_integral_eq_lintegral_ofReal hg.integrable.integrableOn (ae_of_all _ hg.1),
        ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc)
          fun p _ ↦ hg.1 p)]
    rw [hrect_int]; ring
  let f₁ : ℝ → ℝ := fun s ↦ ∑ u : Fin 3,
    (Set.Ioo (nonConvexXGrid u.castSucc) (nonConvexXGrid u.succ)).indicator
      (fun a ↦ Real.log (nonConvex32ExpF1 r u a)) s
  let f₂ : ℝ → ℝ := fun t ↦ ∑ v : Fin 2,
    (Set.Ioo (nonConvexYGrid v.castSucc) (nonConvexYGrid v.succ)).indicator
      (fun b ↦ Real.log (nonConvex32ExpF2 r v b)) t
  have h0_x0 : (0 : ℝ) ∈ Set.Icc (nonConvexXGrid (0 : Fin 3).castSucc)
      (nonConvexXGrid (0 : Fin 3).succ) :=
    ⟨le_rfl, (nonConvexXGrid.mem_Icc_zero_one 1).1⟩
  have h0_y0 : (0 : ℝ) ∈ Set.Icc (nonConvexYGrid (0 : Fin 2).castSucc)
      (nonConvexYGrid (0 : Fin 2).succ) :=
    ⟨le_rfl, (nonConvexYGrid.mem_Icc_zero_one 1).1⟩
  have hf₁_int : IntegrableOn f₁ (Set.Icc 0 1) := by
    refine Integrable.integrableOn (integrable_finsetSum _ fun u _ ↦ ?_)
    rw [← integrableOn_iff_integrable_of_support_subset Set.support_indicator_subset]
    have hIu0 : nonConvex32Array u 0 = true := by fin_cases u <;> rfl
    have hc_on : ContinuousOn (fun a ↦ Real.log (nonConvex32ExpF1 r u a))
        (Set.Icc (nonConvexXGrid u.castSucc) (nonConvexXGrid u.succ)) := by
      have hc_cell : ContinuousOn (fun a ↦ nonConvex32Cell r u 0 a 0)
          (Set.Icc (nonConvexXGrid u.castSucc) (nonConvexXGrid u.succ)) :=
        (hg.2.2.2.1 u 0).comp (continuousOn_id.prodMk continuousOn_const)
          fun a ha ↦ ⟨ha, h0_y0⟩
      exact (hc_cell.mul continuousOn_const).log fun a ha ↦
        (nonConvex32Cell_log_potential hr hIu0 ⟨ha, h0_y0⟩).1.ne'
    exact (hc_on.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun a ha ↦ by simp [ha]) measurableSet_Ioo
  have hf₂_int : IntegrableOn f₂ (Set.Icc 0 1) := by
    refine Integrable.integrableOn (integrable_finsetSum _ fun v _ ↦ ?_)
    rw [← integrableOn_iff_integrable_of_support_subset Set.support_indicator_subset]
    have hc_on : ContinuousOn (fun b ↦ Real.log (nonConvex32ExpF2 r v b))
        (Set.Icc (nonConvexYGrid v.castSucc) (nonConvexYGrid v.succ)) := by
      have hc_f2 : ContinuousOn (fun b ↦ nonConvex32ExpF2 r v b)
          (Set.Icc (nonConvexYGrid v.castSucc) (nonConvexYGrid v.succ)) := by
        have hv_c : v = 0 ∨ v = 1 := by fin_cases v <;> simp
        rcases hv_c with rfl | rfl
        · change ContinuousOn (fun b ↦ Real.exp (r * b) / nonConvex32Den r 0 0 0 b ^ 2) _
          rcases hcoeff00 : nonConvex32Coeffs r 0 0 with ⟨ca, cb, cc, cd⟩
          have hd_eq : ∀ b, nonConvex32Den r 0 0 0 b = bilinearDen r ca cb cc cd 0 b :=
            fun b ↦ by rw [nonConvex32Den_def, hcoeff00]
          simp_rw [hd_eq]
          exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
            ((((continuous_bilinearDen r ca cb cc cd).comp
              (continuous_const.prodMk continuous_id)).pow 2).continuousOn)
            fun b hb ↦ pow_ne_zero 2 (by
              rw [← hd_eq b]
              exact (nonConvex32Den_and_cell_pos hr (u := 0) (v := 0) rfl ⟨h0_x0, hb⟩).2.1)
        · change ContinuousOn (fun b ↦ nonConvex32Cell r 0 1 0 b /
              (nonConvex32Cell r 0 0 0 0 * nonConvex32Den r 0 0 0 0 ^ 2)) _
          exact ((hg.2.2.2.1 0 1).comp (continuousOn_const.prodMk continuousOn_id)
            fun b hb ↦ ⟨h0_x0, hb⟩).div continuousOn_const
            fun _ _ ↦ (mul_pos (nonConvex32Den_and_cell_pos hr (u := 0) (v := 0) rfl
              ⟨h0_x0, h0_y0⟩).2.2
              (sq_pos_of_ne_zero (nonConvex32Den_and_cell_pos hr (u := 0) (v := 0) rfl
                ⟨h0_x0, h0_y0⟩).2.1)).ne'
      exact hc_f2.log fun b hb ↦
        (nonConvex32Cell_log_potential hr (u := 0) (v := v) (by fin_cases v <;> rfl)
          ⟨h0_x0, hb⟩).2.1.ne'
    exact (hc_on.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun b hb ↦ by simp [hb]) measurableSet_Ioo
  have hpot : HasAdditiveELPotential nonConvexXGrid nonConvexYGrid nonConvex32Array
      r (nonConvex32Density r) := by
    refine ⟨f₁, f₂, fun s t hst ↦ ?_, hf₁_int, hf₂_int⟩
    rw [mem_openCellDomain] at hst
    obtain ⟨u, v, hIuv, hs_u, ht_v⟩ := hst
    have hf₁_eq : f₁ s = Real.log (nonConvex32ExpF1 r u s) := by
      dsimp only [f₁]
      rw [Finset.sum_eq_single u]
      · exact Set.indicator_of_mem hs_u _
      · intro u' _ hu'
        refine Set.indicator_of_notMem (fun hm ↦ ?_) _
        rcases lt_or_gt_of_ne hu' with hlt | hlt
        · linarith [hm.2, hs_u.1, nonConvexXGrid.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
        · linarith [hs_u.2, hm.1, nonConvexXGrid.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
      · intro hno; exact absurd (Finset.mem_univ u) hno
    have hf₂_eq : f₂ t = Real.log (nonConvex32ExpF2 r v t) := by
      dsimp only [f₂]
      rw [Finset.sum_eq_single v]
      · exact Set.indicator_of_mem ht_v _
      · intro v' _ hv'
        refine Set.indicator_of_notMem (fun hm ↦ ?_) _
        rcases lt_or_gt_of_ne hv' with hlt | hlt
        · linarith [hm.2, ht_v.1, nonConvexYGrid.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
        · linarith [ht_v.2, hm.1, nonConvexYGrid.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
      · intro hno; exact absurd (Finset.mem_univ v) hno
    have hs_cc : s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(nonConvexXGrid.mem_Icc_zero_one u.castSucc).1.trans hs_u.1.le,
       hs_u.2.le.trans (nonConvexXGrid.mem_Icc_zero_one u.succ).2⟩
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(nonConvexYGrid.mem_Icc_zero_one v.castSucc).1.trans ht_v.1.le,
       ht_v.2.le.trans (nonConvexYGrid.mem_Icc_zero_one v.succ).2⟩
    have hq_eq : s * t - (∫ b in (0 : ℝ)..t, ∫ a in (0 : ℝ)..s, (1 - nonConvex32Density r (a, b))) =
        t - h₀ s t := by
      have h1mg : Integrable (fun p : ℝ × ℝ ↦ 1 - nonConvex32Density r p)
          Permuton.indep.toMeasure := (integrable_const 1).sub hg.integrable
      rw [← setIntegral_rect_indep h1mg le_rfl hs_cc.1 hs_cc.2 le_rfl ht_cc.1 ht_cc.2,
        integral_sub (integrableOn_const (hs := measure_ne_top _ _)) hg.integrable.integrableOn,
        setIntegral_const, smul_eq_mul, mul_one]
      have hvol : Permuton.indep.toMeasure.real (Set.Icc 0 s ×ˢ Set.Icc 0 t) = s * t := by
        rw [measureReal_def, Permuton.indep_def, Measure.prod_prod, unitUniformMeasure_def,
          Measure.restrict_apply measurableSet_Icc, Measure.restrict_apply measurableSet_Icc,
          Set.inter_eq_left.mpr (Set.Icc_subset_Icc le_rfl hs_cc.2),
          Set.inter_eq_left.mpr (Set.Icc_subset_Icc le_rfl ht_cc.2),
          Real.volume_Icc, Real.volume_Icc, sub_zero, sub_zero, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hs_cc.1, ENNReal.toReal_ofReal ht_cc.1]
      have hwd : ∫ p in Set.Icc 0 s ×ˢ Set.Icc 0 t, nonConvex32Density r p
          ∂Permuton.indep.toMeasure = t - h₀ s t := by
        have hm := h₀.measureReal_rect_toPermuton le_rfl hs_cc.1 hs_cc.2 le_rfl ht_cc.1 ht_cc.2
        rw [h₀.apply_zero_right, h₀.apply_zero_right, h₀.zero_left t ht_cc,
          hg.toMeasure_eq_withDensity, measureReal_def,
          withDensity_apply _ (measurableSet_Icc.prod measurableSet_Icc),
          ← ofReal_integral_eq_lintegral_ofReal hg.integrable.integrableOn (ae_of_all _ hg.1),
          ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc)
            fun p _ ↦ hg.1 p)] at hm
        linarith
      rw [hvol, hwd]; ring
    rw [hg.2.2.2.2.1 u v (s, t) ⟨hs_u, ht_v⟩, hf₁_eq, hf₂_eq, hq_eq]
    have hst_cc : (s, t) ∈ cellIcc nonConvexXGrid nonConvexYGrid u v :=
      ⟨⟨hs_u.1.le, hs_u.2.le⟩, ⟨ht_v.1.le, ht_v.2.le⟩⟩
    exact (nonConvex32Cell_log_potential hr hIuv hst_cc).2.2
  exact ⟨c, C, hc, hcC, hg, ⟨hmem, _, _, hg, hel⟩, hpot, fun hr_sm h hh hne ↦
    theorem_maximizer_small_r_of_hasAdditiveELPotential
      nonConvexXGrid nonConvexYGrid nonConvex32Array hc hcC hr_sm hmem hg hpot hh hne⟩

end Papers.arxiv_2408_14446
end
