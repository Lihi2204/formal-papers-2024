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

public import Papers.arxiv_2408_14446.BlockApprox

/-!
# Four-Point Euler–Lagrange Equation and Positivity Conjecture

This module formalizes in Lean with standard axioms Section 3.3 (`Proposition_EL`,
`eq_rectangle_condition`, and `Conjecture_positivity`) of Gorin–Kenyon (`arXiv:2408.14446`):

1. **Density-to-measure identification**: `toMeasure_eq_withDensity_of_integral_rep` and
   `IsCellContinuousDensity.toMeasure_eq_withDensity`, identifying `h.toPermuton.toMeasure` with
   `Permuton.indep.toMeasure.withDensity (ENNReal.ofReal ∘ g)` from
   `h(x, y) = ∫₀ʸ ∫ₓ¹ g(s, t) ds dt`.
2. **Proposition 3.11 (`proposition_EL`, `eq_rectangle_condition`)**: any maximizer `h` of
   `permutonEnergy r` on `restrictedHeightSet x y I` with density `g` satisfies the logarithmic
   four-point relation at every rectangle whose four corners lie inside `openCellDomain x y I`
   and are continuity points of `g` with `g > 0`.
3. **Conjecture 3.12 (`PositivityConjecture`)**: standalone open-problem statement, strictly
   unreferenced by any theorem binder.

## Main declarations

* `Papers.arxiv_2408_14446.setIntegral_rect_indep`,
  `Papers.arxiv_2408_14446.toMeasure_eq_withDensity_of_integral_rep`,
  `Papers.arxiv_2408_14446.IsCellContinuousDensity.toMeasure_eq_withDensity`: density bridge for
  height functions represented by `∫₀ʸ ∫ₓ¹ g(s, t) ds dt`.
* `Papers.arxiv_2408_14446.proposition_EL`: Proposition 3.11 (`Proposition_EL`,
  `eq_rectangle_condition`).
* `Papers.arxiv_2408_14446.PositivityConjecture`: Conjecture 3.12 (`Conjecture_positivity`).

## Source correspondence

Corresponds to `6v_perm4.tex` (`arXiv:2408.14446v1`):
* `\label{Proposition_EL}`, `\label{eq_rectangle_condition}`: `proposition_EL`.
* `\label{Conjecture_positivity}`: `PositivityConjecture`.

## Formalization Notes

None in Section 3.3.
-/

@[expose] public section

noncomputable section

open Filter Function InformationTheory Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2408_14446

/-! ### 1. Density-to-Measure Identification and Cell-Continuous Density Properties -/

/-- Set integral of an integrable function `g` on `[a₁, a₂] × [b₁, b₂] ⊆ [0, 1]²` with respect to
`Permuton.indep.toMeasure` equals `∫ t in b₁..b₂, ∫ s in a₁..a₂, g (s, t)`. -/
theorem setIntegral_rect_indep {g : ℝ × ℝ → ℝ}
    (hg_int : Integrable g Permuton.indep.toMeasure)
    {a₁ a₂ b₁ b₂ : ℝ} (ha1 : 0 ≤ a₁) (ha12 : a₁ ≤ a₂) (ha2 : a₂ ≤ 1)
    (hb1 : 0 ≤ b₁) (hb12 : b₁ ≤ b₂) (hb2 : b₂ ≤ 1) :
    (∫ p in Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂, g p ∂Permuton.indep.toMeasure) =
      ∫ t in b₁..b₂, ∫ s in a₁..a₂, g (s, t) := by
  have hres : Permuton.indep.toMeasure.restrict (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂) =
      (volume.restrict (Set.Icc a₁ a₂)).prod (volume.restrict (Set.Icc b₁ b₂)) := by
    rw [Permuton.indep_def, ← Measure.prod_restrict, unitUniformMeasure_def,
      Measure.restrict_restrict measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc ha1 ha2),
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc hb1 hb2)]
  have hg_prod : Integrable g
      ((volume.restrict (Set.Icc a₁ a₂)).prod (volume.restrict (Set.Icc b₁ b₂))) :=
    hres ▸ hg_int.integrableOn
  rw [hres, integral_prod_symm g hg_prod, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hb12]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha12]

/-- If `h : HeightFun` satisfies `h x₀ y₀ = ∫ t in 0..y₀, ∫ s in x₀..1, g (s, t)` on `[0, 1]²` for
a nonnegative measurable `Permuton.indep.toMeasure`-integrable function `g`, then
`h.toPermuton.toMeasure = Permuton.indep.toMeasure.withDensity (ENNReal.ofReal ∘ g)`. -/
theorem toMeasure_eq_withDensity_of_integral_rep (h : HeightFun) {g : ℝ × ℝ → ℝ}
    (hg0 : ∀ p, 0 ≤ g p) (_hg_meas : Measurable g)
    (hg_int : Integrable g Permuton.indep.toMeasure)
    (hrep : ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, ∀ y₀ ∈ Set.Icc (0 : ℝ) 1,
      h x₀ y₀ = ∫ t in (0 : ℝ)..y₀, ∫ s in x₀..1, g (s, t)) :
    h.toPermuton.toMeasure =
      Permuton.indep.toMeasure.withDensity (fun p ↦ ENNReal.ofReal (g p)) := by
  let lam2 := Permuton.indep.toMeasure
  let ν := lam2.withDensity (fun p ↦ ENNReal.ofReal (g p))
  have hν_real : ∀ {S : Set (ℝ × ℝ)}, MeasurableSet S → ν.real S = ∫ p in S, g p ∂lam2 := by
    intro S hS
    rw [measureReal_def, withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ hg0),
      ENNReal.toReal_ofReal (setIntegral_nonneg hS fun p _ ↦ hg0 p)]
  have hν_compl : ν (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    withDensity_absolutelyContinuous lam2 _ Permuton.indep.isPermuton.measure_compl_Icc_prod_Icc
  have hν_sq : ν (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
    rw [withDensity_apply _ (measurableSet_Icc.prod measurableSet_Icc),
      ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ hg0),
      setIntegral_rect_indep hg_int le_rfl zero_le_one le_rfl le_rfl zero_le_one le_rfl,
      ← hrep 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩,
      h.zero_left 1 ⟨zero_le_one, le_rfl⟩, ENNReal.ofReal_one]
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have hunion : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∪
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = Set.univ := Set.union_compl_self _
    rw [← hunion, measure_union disjoint_compl_right
      (measurableSet_Icc.prod measurableSet_Icc).compl, hν_sq, hν_compl, add_zero]
  have hν_perm : IsPermuton ν := by
    rw [isPermuton_iff_strip hν_compl]
    refine ⟨fun a b ha hab hb ↦ ?_, fun a b ha hab hb ↦ ?_⟩
    · have hunion : (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) ∪ (Set.Icc b 1 ×ˢ Set.Icc (0 : ℝ) 1) =
          Set.Icc a 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
        rw [← Set.union_prod, Set.Icc_union_Icc_eq_Icc hab hb]
      have hdisj : AEDisjoint ν (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)
          (Set.Icc b 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        change ν ((Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) ∩ (Set.Icc b 1 ×ˢ Set.Icc (0 : ℝ) 1)) = 0
        refine withDensity_absolutelyContinuous lam2 _ ?_
        dsimp only [lam2]
        rw [Set.prod_inter_prod, Set.inter_self, Set.Icc_inter_Icc, max_eq_right hab,
          min_eq_left hb, Permuton.indep_def, Measure.prod_prod, unitUniformMeasure_def]
        have h0 : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc b b) = 0 := by
          rw [Measure.restrict_apply measurableSet_Icc]
          exact measure_mono_null Set.inter_subset_left (by simp)
        rw [h0, zero_mul]
      have hm : ν.real ((Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) ∪ (Set.Icc b 1 ×ˢ Set.Icc (0 : ℝ) 1)) =
          ν.real (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) +
            ν.real (Set.Icc b 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        rw [measureReal_def, measureReal_def, measureReal_def,
          measure_union₀ (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet hdisj,
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      rw [hunion, hν_real (measurableSet_Icc.prod measurableSet_Icc),
        hν_real (measurableSet_Icc.prod measurableSet_Icc),
        hν_real (measurableSet_Icc.prod measurableSet_Icc)] at hm
      dsimp only [lam2] at hm
      rw [setIntegral_rect_indep hg_int ha (hab.trans hb) le_rfl le_rfl zero_le_one le_rfl,
        setIntegral_rect_indep hg_int ha hab hb le_rfl zero_le_one le_rfl,
        setIntegral_rect_indep hg_int (ha.trans hab) hb le_rfl le_rfl zero_le_one le_rfl,
        ← hrep a ⟨ha, hab.trans hb⟩ 1 ⟨zero_le_one, le_rfl⟩,
        ← hrep b ⟨ha.trans hab, hb⟩ 1 ⟨zero_le_one, le_rfl⟩,
        h.one_right a ⟨ha, hab.trans hb⟩, h.one_right b ⟨ha.trans hab, hb⟩] at hm
      rw [hν_real (measurableSet_Icc.prod measurableSet_Icc)]
      dsimp only [lam2]
      rw [setIntegral_rect_indep hg_int ha hab hb le_rfl zero_le_one le_rfl]
      linarith
    · have hunion : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 a) ∪ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b) =
          Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 b := by
        rw [← Set.prod_union, Set.Icc_union_Icc_eq_Icc ha hab]
      have hdisj : AEDisjoint ν (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 a)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b) := by
        change ν ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 a) ∩ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b)) = 0
        refine withDensity_absolutelyContinuous lam2 _ ?_
        dsimp only [lam2]
        rw [Set.prod_inter_prod, Set.inter_self, Set.Icc_inter_Icc, max_eq_right ha,
          min_eq_left hab, Permuton.indep_def, Measure.prod_prod, unitUniformMeasure_def]
        have h0 : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc a a) = 0 := by
          rw [Measure.restrict_apply measurableSet_Icc]
          exact measure_mono_null Set.inter_subset_left (by simp)
        rw [h0, mul_zero]
      have hm : ν.real ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 a) ∪ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b)) =
          ν.real (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 a) +
            ν.real (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b) := by
        rw [measureReal_def, measureReal_def, measureReal_def,
          measure_union₀ (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet hdisj,
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      rw [hunion, hν_real (measurableSet_Icc.prod measurableSet_Icc),
        hν_real (measurableSet_Icc.prod measurableSet_Icc),
        hν_real (measurableSet_Icc.prod measurableSet_Icc)] at hm
      dsimp only [lam2] at hm
      rw [setIntegral_rect_indep hg_int le_rfl zero_le_one le_rfl le_rfl (ha.trans hab) hb,
        setIntegral_rect_indep hg_int le_rfl zero_le_one le_rfl le_rfl ha (hab.trans hb),
        setIntegral_rect_indep hg_int le_rfl zero_le_one le_rfl ha hab hb,
        ← hrep 0 ⟨le_rfl, zero_le_one⟩ b ⟨ha.trans hab, hb⟩,
        ← hrep 0 ⟨le_rfl, zero_le_one⟩ a ⟨ha, hab.trans hb⟩,
        h.zero_left b ⟨ha.trans hab, hb⟩, h.zero_left a ⟨ha, hab.trans hb⟩] at hm
      rw [hν_real (measurableSet_Icc.prod measurableSet_Icc)]
      dsimp only [lam2]
      rw [setIntegral_rect_indep hg_int le_rfl zero_le_one le_rfl ha hab hb]
      linarith
  let h_ν := HeightFun.equivPermuton.symm ⟨ν, hν_perm⟩
  have hh_eq : h_ν = h := by
    refine HeightFun.ext_on_Icc fun x₀ hx₀ y₀ hy₀ ↦ ?_
    rw [← h_ν.measureReal_Icc_one_prod_zero_toPermuton hx₀ hy₀,
      congrArg Permuton.toMeasure (HeightFun.toPermuton_equivPermuton_symm _),
      hν_real (measurableSet_Icc.prod measurableSet_Icc)]
    dsimp only [lam2]
    rw [setIntegral_rect_indep hg_int hx₀.1 hx₀.2 le_rfl le_rfl hy₀.1 hy₀.2,
      ← hrep x₀ hx₀ y₀ hy₀]
  rw [← hh_eq, congrArg Permuton.toMeasure (HeightFun.toPermuton_equivPermuton_symm _)]

namespace IsCellContinuousDensity

/-- Under `IsCellContinuousDensity x y I c C h g gCell`, the union of open grid cells `cellIoo x y`
covers `[0, 1]²` up to `Permuton.indep.toMeasure`-null sets. -/
theorem ae_mem_iUnion_cellIoo {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l) :
    ∀ᵐ p ∂Permuton.indep.toMeasure, ∃ (u : Fin k) (v : Fin l), p ∈ cellIoo x y u v := by
  have hnull : Permuton.indep.toMeasure
      ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) \
        ⋃ p : Fin k × Fin l, cellIoo x y p.1 p.2) = 0 := by
    have hm_diff : MeasurableSet ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) \
        ⋃ p : Fin k × Fin l, cellIoo x y p.1 p.2) :=
      (measurableSet_Icc.prod measurableSet_Icc).diff
        (MeasurableSet.iUnion fun p : Fin k × Fin l ↦ (isOpen_cellIoo x y p.1 p.2).measurableSet)
    rw [Permuton.indep_def, unitUniformMeasure_def, Measure.prod_restrict, ← Measure.volume_eq_prod,
      Measure.restrict_apply hm_diff]
    refine measure_mono_null Set.inter_subset_left ?_
    have hunion_cc : (⋃ p : Fin k × Fin l, cellIcc x y p.1 p.2) =
        Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      ext ⟨s, t⟩
      simp only [Set.mem_iUnion, Prod.exists, cellIcc_def, Set.mem_prod, Set.mem_Icc]
      refine ⟨fun ⟨u, v, hu, hv⟩ ↦ ⟨⟨(x.mem_Icc_zero_one u.castSucc).1.trans hu.1,
        hu.2.trans (x.mem_Icc_zero_one u.succ).2⟩,
        ⟨(y.mem_Icc_zero_one v.castSucc).1.trans hv.1,
         hv.2.trans (y.mem_Icc_zero_one v.succ).2⟩⟩, fun ⟨hs, ht⟩ ↦ ?_⟩
      have hx_ex : ∃ u : Fin k, x u.castSucc ≤ s ∧ s ≤ x u.succ := by
        by_cases hs1 : s = 1
        · let u : Fin k := ⟨k - 1, Nat.sub_lt x.pos_len zero_lt_one⟩
          have hs_u : u.succ = Fin.last k := Fin.ext (Nat.sub_add_cancel x.pos_len)
          exact ⟨u, hs1 ▸ (x.mem_Icc_zero_one u.castSucc).2, by rw [hs1, hs_u, x.apply_last]⟩
        · obtain ⟨h1, h2⟩ := x.mem_rightCellIdx hs.1 (lt_of_le_of_ne hs.2 hs1)
          exact ⟨_, h1, h2.le⟩
      have hy_ex : ∃ v : Fin l, y v.castSucc ≤ t ∧ t ≤ y v.succ := by
        by_cases ht1 : t = 1
        · let v : Fin l := ⟨l - 1, Nat.sub_lt y.pos_len zero_lt_one⟩
          have hs_v : v.succ = Fin.last l := Fin.ext (Nat.sub_add_cancel y.pos_len)
          exact ⟨v, ht1 ▸ (y.mem_Icc_zero_one v.castSucc).2, by rw [ht1, hs_v, y.apply_last]⟩
        · obtain ⟨h1, h2⟩ := y.mem_rightCellIdx ht.1 (lt_of_le_of_ne ht.2 ht1)
          exact ⟨_, h1, h2.le⟩
      obtain ⟨u, hu⟩ := hx_ex; obtain ⟨v, hv⟩ := hy_ex
      exact ⟨u, v, hu, hv⟩
    rw [← hunion_cc]
    have hnull_union : volume
        (⋃ p : Fin k × Fin l, cellIcc x y p.1 p.2 \ cellIoo x y p.1 p.2) = 0 :=
      measure_iUnion_null fun p : Fin k × Fin l ↦ by
        have hsub := cellIoo_subset_cellIcc x y p.1 p.2
        have hfin : volume (cellIoo x y p.1 p.2) ≠ ⊤ := by
          rw [cellIoo_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
            Real.volume_Ioo]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        rw [measure_sdiff hsub (isOpen_cellIoo x y p.1 p.2).measurableSet.nullMeasurableSet hfin,
          cellIcc_def, cellIoo_def, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
          Real.volume_Icc, Real.volume_Icc, Real.volume_Ioo, Real.volume_Ioo, tsub_self]
    refine measure_mono_null (fun z hz ↦ ?_) hnull_union
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hz.1
    exact Set.mem_iUnion.mpr ⟨p, hp, fun hoo ↦ hz.2 (Set.mem_iUnion.mpr ⟨p, hoo⟩)⟩
  filter_upwards [Permuton.indep.isPermuton.ae_mem_Icc, compl_mem_ae_iff.mpr hnull] with p hp hnot
  have hmem : p ∈ ⋃ q : Fin k × Fin l, cellIoo x y q.1 q.2 := by
    by_contra hn; exact hnot ⟨hp, hn⟩
  obtain ⟨⟨u, v⟩, huv⟩ := Set.mem_iUnion.mp hmem
  exact ⟨u, v, huv⟩

/-- Any `IsCellContinuousDensity x y I c C h g gCell` satisfies `g p ≤ max C 0` a.e. under
`Permuton.indep.toMeasure`. -/
theorem ae_le_max_upper {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {c C : ℝ} {h : HeightFun} {g : ℝ × ℝ → ℝ}
    {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell) :
    ∀ᵐ p ∂Permuton.indep.toMeasure, g p ≤ max C 0 := by
  filter_upwards [ae_mem_iUnion_cellIoo x y] with p ⟨u, v, hp⟩
  rw [hg.2.2.2.2.1 u v p hp]
  cases hI : I u v
  · rw [hg.2.2.2.2.2.1 u v hI p (cellIoo_subset_cellIcc x y u v hp)]
    exact le_max_right C 0
  · exact ((hg.2.2.2.2.2.2 u v hI p (cellIoo_subset_cellIcc x y u v hp)).2).trans (le_max_left C 0)

/-- Any `IsCellContinuousDensity` is integrable with respect to `Permuton.indep.toMeasure`. -/
theorem integrable {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {c C : ℝ} {h : HeightFun} {g : ℝ × ℝ → ℝ}
    {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell) :
    Integrable g Permuton.indep.toMeasure := by
  refine Integrable.of_bound hg.2.1.aestronglyMeasurable (max C 0) ?_
  filter_upwards [hg.ae_le_max_upper] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (hg.1 p)]
  exact hp

/-- Under `IsCellContinuousDensity x y I c C h g gCell`, `h.toPermuton.toMeasure` has density `g`
with respect to `Permuton.indep.toMeasure`. -/
theorem toMeasure_eq_withDensity {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {c C : ℝ} {h : HeightFun} {g : ℝ × ℝ → ℝ}
    {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell) :
    h.toPermuton.toMeasure =
      Permuton.indep.toMeasure.withDensity (fun p ↦ ENNReal.ofReal (g p)) :=
  toMeasure_eq_withDensity_of_integral_rep h hg.1 hg.2.1 hg.integrable hg.2.2.1

/-- Under `IsCellContinuousDensity`, `g * log g` is integrable with respect to
`Permuton.indep.toMeasure`. -/
theorem integrable_mul_log {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {c C : ℝ} {h : HeightFun} {g : ℝ × ℝ → ℝ}
    {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell) :
    Integrable (fun p ↦ g p * Real.log (g p)) Permuton.indep.toMeasure := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (max C 0)) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.bddAbove_image Real.continuous_mul_log.norm.continuousOn
  refine Integrable.of_bound
    (hg.2.1.mul (Real.measurable_log.comp hg.2.1)).aestronglyMeasurable M ?_
  filter_upwards [hg.ae_le_max_upper] with p hp
  exact hM ⟨g p, ⟨hg.1 p, hp⟩, rfl⟩

end IsCellContinuousDensity

/-! ### 2. Proposition 3.11 (`Proposition_EL`, Four-Point Relation) and Conjecture 3.12 -/

private lemma mul_log_sub_linear_le_sq_div {a t : ℝ} (ha : 0 < a) (hat : 0 < a + t) :
    (a + t) * Real.log (a + t) - a * Real.log a - t * (Real.log a + 1) ≤ t ^ 2 / a := by
  have hpos : 0 < (a + t) / a := div_pos hat ha
  have hlog := Real.log_le_sub_one_of_pos hpos
  have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
  rw [Real.log_div hat.ne' ha.ne'] at hmul
  have heq1 : ((a + t) / a) * (Real.log (a + t) - Real.log a) =
      ((a + t) * Real.log (a + t) - a * Real.log a - t * (Real.log a + 1)) / a + t / a := by
    field_simp [ha.ne']; ring
  have heq2 : ((a + t) / a) * ((a + t) / a - 1) = (t ^ 2 / a) / a + t / a := by
    field_simp [ha.ne']; ring
  rw [heq1, heq2] at hmul
  have hle : ((a + t) * Real.log (a + t) - a * Real.log a - t * (Real.log a + 1)) / a ≤
      (t ^ 2 / a) / a := by linarith
  exact (div_le_div_iff_of_pos_right ha).mp hle

private lemma tendsto_setAverage_square_of_continuousAt {F : ℝ × ℝ → ℝ} {x₀ y₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) (hy₀ : y₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hF_meas : AEStronglyMeasurable F Permuton.indep.toMeasure)
    (hcont : ContinuousAt F (x₀, y₀)) :
    Tendsto (fun δ : ℝ ↦ (1 / (4 * δ ^ 2)) *
      ∫ p in Set.Icc (x₀ - δ) (x₀ + δ) ×ˢ Set.Icc (y₀ - δ) (y₀ + δ), F p
        ∂Permuton.indep.toMeasure) (𝓝[>] 0) (𝓝 (F (x₀, y₀))) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨r₁, hr₁_pos, hr₁_spec⟩ := Metric.continuousAt_iff.mp hcont (η / 2) (half_pos hη)
  let δ₀ := min (min (r₁ / 2) (min x₀ (1 - x₀))) (min y₀ (1 - y₀))
  have hδ₀_pos : 0 < δ₀ := lt_min
    (lt_min (half_pos hr₁_pos) (lt_min hx₀.1 (sub_pos.mpr hx₀.2)))
    (lt_min hy₀.1 (sub_pos.mpr hy₀.2))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hδ₀_pos)] with δ hδ_pos hδ_lt
  change 0 < δ at hδ_pos
  change δ < δ₀ at hδ_lt
  have hδ_r : δ < r₁ / 2 := hδ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hx_sub : Set.Icc (x₀ - δ) (x₀ + δ) ⊆ Set.Icc 0 1 := by
    have h1 : δ < x₀ := hδ_lt.trans_le
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : δ < 1 - x₀ := hδ_lt.trans_le
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  have hy_sub : Set.Icc (y₀ - δ) (y₀ + δ) ⊆ Set.Icc 0 1 := by
    have h1 : δ < y₀ := hδ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : δ < 1 - y₀ := hδ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  set Q := Set.Icc (x₀ - δ) (x₀ + δ) ×ˢ Set.Icc (y₀ - δ) (y₀ + δ)
  have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hQ_mass : Permuton.indep.toMeasure.real Q = 4 * δ ^ 2 := by
    rw [measureReal_def, Permuton.indep_def, Measure.prod_prod, unitUniformMeasure_def,
      Measure.restrict_apply measurableSet_Icc, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr hx_sub, Set.inter_eq_left.mpr hy_sub, Real.volume_Icc, Real.volume_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    ring
  have hpt : ∀ p ∈ Q, ‖F p - F (x₀, y₀)‖ ≤ η / 2 := fun p hp ↦ by
    obtain ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩ := hp
    have hdx : |p.1 - x₀| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
    have hdy : |p.2 - y₀| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
    have hd : dist p (x₀, y₀) < r₁ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨hdx.trans_lt (by linarith), hdy.trans_lt (by linarith)⟩
    exact (Real.dist_eq _ _ ▸ hr₁_spec hd).le
  have hc_int : IntegrableOn (fun _ : ℝ × ℝ ↦ F (x₀, y₀)) Q Permuton.indep.toMeasure :=
    integrableOn_const (hs := measure_ne_top _ Q)
  have hF_int_Q : IntegrableOn F Q Permuton.indep.toMeasure := by
    have hsub_int : IntegrableOn (fun p ↦ F p - F (x₀, y₀)) Q Permuton.indep.toMeasure :=
      Integrable.of_bound (hF_meas.restrict.sub aestronglyMeasurable_const) (η / 2)
        ((ae_restrict_mem hQ_meas).mono hpt)
    exact (hsub_int.add hc_int).congr_fun (fun p _ ↦ sub_add_cancel (F p) _) hQ_meas
  have h4δ_pos : 0 < 4 * δ ^ 2 := by positivity
  have hrew : (1 / (4 * δ ^ 2)) * (∫ p in Q, F p ∂Permuton.indep.toMeasure) - F (x₀, y₀) =
      (1 / (4 * δ ^ 2)) * ∫ p in Q, (F p - F (x₀, y₀)) ∂Permuton.indep.toMeasure := by
    rw [integral_sub hF_int_Q hc_int, setIntegral_const, smul_eq_mul, hQ_mass]
    field_simp [h4δ_pos.ne']
  rw [Real.dist_eq, hrew, abs_mul, abs_of_pos (one_div_pos.mpr h4δ_pos), ← Real.norm_eq_abs]
  calc (1 / (4 * δ ^ 2)) * ‖∫ p in Q, (F p - F (x₀, y₀)) ∂Permuton.indep.toMeasure‖
      ≤ (1 / (4 * δ ^ 2)) * ((η / 2) * Permuton.indep.toMeasure.real Q) := by
        gcongr
        exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ Q) hpt
    _ = η / 2 := by rw [hQ_mass]; field_simp [h4δ_pos.ne']
    _ < η := half_lt_self hη

/-- First-variation optimality lemma for a maximizer `h` of `permutonEnergy r` on
`restrictedHeightSet x y I` against any admissible zero-strip-mean perturbation `ψ` supported where
`0 < c₀ ≤ g`. -/
private lemma first_variation_zero_of_maximizer {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) (r : ℝ)
    {h : HeightFun} (hh_mem : h ∈ restrictedHeightSet x y I)
    (hh_max : ∀ h' ∈ restrictedHeightSet x y I, permutonEnergy r h' ≤ permutonEnergy r h)
    {g : ℝ × ℝ → ℝ} (hg0 : ∀ p, 0 ≤ g p) (hg_meas : Measurable g)
    (hdens : h.toPermuton.toMeasure =
      Permuton.indep.toMeasure.withDensity (fun p ↦ ENNReal.ofReal (g p)))
    (hg_int : Integrable g Permuton.indep.toMeasure)
    (hglog_int : Integrable (fun p ↦ g p * Real.log (g p)) Permuton.indep.toMeasure)
    {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    {ψ : ℝ × ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_vals : ∀ p, ψ p = 0 ∨ (p ∈ openCellDomain x y I ∧ c₀ ≤ g p ∧ |ψ p| = 1))
    (hψ_strip_fst : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1, ψ p ∂Permuton.indep.toMeasure = 0)
    (hψ_strip_snd : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b, ψ p ∂Permuton.indep.toMeasure = 0)
    (hlin_zero : ∫ q, ψ q * (q.1 - q.2) ∂Permuton.indep.toMeasure = 0) :
    -(∫ p, ψ p * Real.log (g p) ∂Permuton.indep.toMeasure) -
      2 * r * (∫ p, ψ p * h p.1 p.2 ∂Permuton.indep.toMeasure) = 0 := by
  classical
  let lam2 := Permuton.indep.toMeasure
  let μ := h.toPermuton.toMeasure
  have hdens' : μ = lam2.withDensity (fun p ↦ ENNReal.ofReal (g p)) := hdens
  have hψ_abs_le : ∀ p, |ψ p| ≤ 1 := fun p ↦ by
    rcases hψ_vals p with h0 | ⟨_, _, h1⟩
    · rw [h0, abs_zero]; exact zero_le_one
    · rw [h1]
  have hψ_int : Integrable ψ lam2 :=
    Integrable.of_bound hψ_meas.aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).trans_le (hψ_abs_le p))
  have hψ_total : ∫ p, ψ p ∂lam2 = 0 := by
    have hae : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[lam2] Set.univ := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun _ ⟨_, hn⟩ ↦ absurd (Set.mem_univ _) hn) measure_empty, ?_⟩
      rw [← Set.compl_eq_univ_sdiff]
      exact Permuton.indep.isPermuton.measure_compl_Icc_prod_Icc
    rw [← Measure.restrict_univ (μ := lam2), ← Measure.restrict_congr_set hae]
    exact hψ_strip_fst 0 1 le_rfl zero_le_one le_rfl
  let φ : ℝ × ℝ → ℝ := fun p ↦ ∫ q in Set.Icc p.1 1 ×ˢ Set.Icc 0 p.2, ψ q ∂lam2
  have hφ_meas : Measurable φ := by
    have hprod_meas : Measurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
        if pq.1.1 ≤ pq.2.1 ∧ pq.2.1 ≤ 1 ∧ 0 ≤ pq.2.2 ∧ pq.2.2 ≤ pq.1.2 then ψ pq.2 else 0) :=
      Measurable.ite
        ((measurableSet_le (measurable_fst.comp measurable_fst)
            (measurable_fst.comp measurable_snd)).inter
          ((measurableSet_le (measurable_fst.comp measurable_snd) measurable_const).inter
            ((measurableSet_le measurable_const (measurable_snd.comp measurable_snd)).inter
              (measurableSet_le (measurable_snd.comp measurable_snd)
                (measurable_snd.comp measurable_fst)))))
        (hψ_meas.comp measurable_snd) measurable_const
    have heq_φ : φ = fun p ↦ ∫ q,
        (if p.1 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ p.2 then ψ q else 0) ∂lam2 := by
      ext p; dsimp only [φ]
      rw [← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
      congr 1; ext q
      by_cases hq : q ∈ Set.Icc p.1 1 ×ˢ Set.Icc 0 p.2
      · have hc : p.1 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ p.2 :=
          ⟨hq.1.1, hq.1.2, hq.2.1, hq.2.2⟩
        rw [Set.indicator_of_mem hq, ite_eq_left hc]
      · have hnot : ¬ (p.1 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ p.2) :=
          fun ⟨h1, h2, h3, h4⟩ ↦ hq ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        rw [Set.indicator_of_notMem hq, ite_eq_right hnot]
    rw [heq_φ]
    exact hprod_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hφ_abs_le : ∀ p, |φ p| ≤ 1 := fun p ↦ by
    dsimp only [φ, lam2]
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := 1)
      (measure_lt_top Permuton.indep.toMeasure _) fun q _ ↦ ?_).trans ?_
    · rw [Real.norm_eq_abs]; exact hψ_abs_le q
    · rw [one_mul]; exact measureReal_le_one
  have hquad_lin : ∫ p, φ p * g p ∂lam2 + ∫ q, h q.1 q.2 * ψ q ∂lam2 =
      2 * ∫ q, ψ q * h q.1 q.2 ∂lam2 := by
    let K : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pq ↦
      if pq.1.1 ≤ pq.2.1 ∧ pq.2.1 ≤ 1 ∧ 0 ≤ pq.2.2 ∧ pq.2.2 ≤ pq.1.2 then
        ψ pq.2 * g pq.1 else 0
    have hK_meas : Measurable K :=
      Measurable.ite
        ((measurableSet_le (measurable_fst.comp measurable_fst)
            (measurable_fst.comp measurable_snd)).inter
          ((measurableSet_le (measurable_fst.comp measurable_snd) measurable_const).inter
            ((measurableSet_le measurable_const (measurable_snd.comp measurable_snd)).inter
              (measurableSet_le (measurable_snd.comp measurable_snd)
                (measurable_snd.comp measurable_fst)))))
        ((hψ_meas.comp measurable_snd).mul (hg_meas.comp measurable_fst)) measurable_const
    have hK_int : Integrable K (lam2.prod lam2) := by
      have hg1 : Integrable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ g pq.1) (lam2.prod lam2) :=
        hg_int.comp_fst lam2
      refine hg1.mono' hK_meas.aestronglyMeasurable (ae_of_all _ fun pq ↦ ?_)
      dsimp only [K]; split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 pq.1)]
        exact mul_le_of_le_one_left (hg0 pq.1) (hψ_abs_le pq.2)
      · rw [norm_zero]; exact hg0 pq.1
    have hlhs : ∫ p, φ p * g p ∂lam2 = ∫ p, (∫ q, K (p, q) ∂lam2) ∂lam2 := by
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only
      have hcongr : (fun q ↦ K (p, q)) =
          fun q ↦ ((Set.Icc p.1 1 ×ˢ Set.Icc 0 p.2).indicator ψ q) * g p := by
        ext q; dsimp only [K]
        by_cases hq : q ∈ Set.Icc p.1 1 ×ˢ Set.Icc 0 p.2
        · have hc : p.1 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ p.2 :=
            ⟨hq.1.1, hq.1.2, hq.2.1, hq.2.2⟩
          rw [Set.indicator_of_mem hq, ite_eq_left hc]
        · have hnot : ¬ (p.1 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ p.2) :=
            fun ⟨h1, h2, h3, h4⟩ ↦ hq ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
          rw [Set.indicator_of_notMem hq, ite_eq_right hnot, zero_mul]
      rw [hcongr, integral_mul_const,
        integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
    have hrhs : ∫ q, (∫ p, K (p, q) ∂lam2) ∂lam2 =
        ∫ q, ψ q * (q.1 - q.2 + h q.1 q.2) ∂lam2 := by
      refine integral_congr_ae ?_
      filter_upwards [Permuton.indep.isPermuton.ae_mem_Icc] with q ⟨hq1, hq2⟩
      have hcongr : ∀ᵐ p ∂lam2, K (p, q) =
          ψ q * (Set.Icc 0 q.1 ×ˢ Set.Icc q.2 1).indicator g p := by
        filter_upwards [Permuton.indep.isPermuton.ae_mem_Icc] with p ⟨hp1, hp2⟩
        dsimp only [K]
        by_cases hc : p.1 ≤ q.1 ∧ q.2 ≤ p.2
        · have hm1 : p.1 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ p.2 :=
            ⟨hc.1, hq1.2, hq2.1, hc.2⟩
          have hm2 : p ∈ Set.Icc 0 q.1 ×ˢ Set.Icc q.2 1 := ⟨⟨hp1.1, hc.1⟩, ⟨hc.2, hp2.2⟩⟩
          rw [ite_eq_left hm1, Set.indicator_of_mem hm2, mul_comm]
        · have hnm1 : ¬ (p.1 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ p.2) :=
            fun h ↦ hc ⟨h.1, h.2.2.2⟩
          have hnm2 : p ∉ Set.Icc 0 q.1 ×ˢ Set.Icc q.2 1 :=
            fun h ↦ hc ⟨h.1.2, h.2.1⟩
          rw [ite_eq_right hnm1, Set.indicator_of_notMem hnm2, mul_zero]
      rw [integral_congr_ae hcongr, integral_const_mul,
        integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
      congr 1
      have hm_eq : ∫ p in Set.Icc 0 q.1 ×ˢ Set.Icc q.2 1, g p ∂lam2 =
          μ.real (Set.Icc 0 q.1 ×ˢ Set.Icc q.2 1) := by
        rw [hdens', measureReal_def,
          withDensity_apply _ (measurableSet_Icc.prod measurableSet_Icc),
          ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ hg0),
          ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc)
            fun p _ ↦ hg0 p)]
      rw [hm_eq]
      dsimp only [μ]
      rw [h.measureReal_rect_toPermuton le_rfl hq1.1 hq1.2 hq2.1 hq2.2 le_rfl,
        h.zero_left q.2 hq2, h.one_right q.1 hq1, h.zero_left 1 ⟨zero_le_one, le_rfl⟩]
      ring
    have hψh_int : Integrable (fun q : ℝ × ℝ ↦ ψ q * h q.1 q.2) lam2 := by
      refine Integrable.of_bound
        (hψ_meas.mul h.continuous_uncurry.measurable).aestronglyMeasurable
        1 (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.mem_Icc_zero_one q.1 q.2).1]
      exact (mul_le_of_le_one_left (h.mem_Icc_zero_one q.1 q.2).1 (hψ_abs_le q)).trans
        (h.mem_Icc_zero_one q.1 q.2).2
    have hψlin_int : Integrable (fun q : ℝ × ℝ ↦ ψ q * (q.1 - q.2)) lam2 := by
      refine Integrable.of_bound
        (hψ_meas.mul (measurable_fst.sub measurable_snd)).aestronglyMeasurable
        2 ?_
      filter_upwards [Permuton.indep.isPermuton.ae_mem_Icc] with q ⟨hq1, hq2⟩
      rw [Real.norm_eq_abs, abs_mul]
      have hsub_le : |q.1 - q.2| ≤ 2 :=
        abs_le.mpr ⟨by linarith [hq1.1, hq2.2], by linarith [hq1.2, hq2.1]⟩
      nlinarith [hψ_abs_le q, abs_nonneg (q.1 - q.2)]
    have hswap := (integral_prod K hK_int).symm.trans (integral_prod_symm K hK_int)
    rw [hlhs, hswap, hrhs]
    have hadd_eq : (fun q : ℝ × ℝ ↦ ψ q * (q.1 - q.2 + h q.1 q.2)) =
        fun q ↦ ψ q * (q.1 - q.2) + ψ q * h q.1 q.2 := by ext q; ring
    have hcomm : (fun q : ℝ × ℝ ↦ h q.1 q.2 * ψ q) = fun q ↦ ψ q * h q.1 q.2 := by ext q; ring
    rw [hadd_eq, integral_add hψlin_int hψh_int, hlin_zero, zero_add, hcomm, two_mul]
  set A := -(∫ p, ψ p * Real.log (g p) ∂lam2) - 2 * r * (∫ p, ψ p * h p.1 p.2 ∂lam2)
  let K_err := 4 / c₀ + |r|
  have hψlog_int : Integrable (fun p ↦ ψ p * Real.log (g p)) lam2 := by
    have hmaj : Integrable (fun p ↦ |Real.log c₀| + (1 / c₀) * ‖g p * Real.log (g p)‖) lam2 :=
      (integrable_const _).add (hglog_int.norm.const_mul _)
    refine hmaj.mono' (hψ_meas.mul (Real.measurable_log.comp hg_meas)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rcases hψ_vals p with h0 | ⟨_, hgp, h1⟩
    · rw [h0, zero_mul, norm_zero]
      positivity
    · have hgp0 : 0 ≤ g p := hg0 p
      rw [Real.norm_eq_abs, abs_mul, h1, one_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (hc₀_pos.trans_le hgp)]
      by_cases hg1 : g p ≤ 1
      · have hlog_le : |Real.log (g p)| ≤ |Real.log c₀| := by
          rw [abs_of_nonpos (Real.log_nonpos (hc₀_pos.trans_le hgp).le hg1)]
          have hle := Real.log_le_log hc₀_pos hgp
          linarith [neg_le_abs (Real.log c₀)]
        exact hlog_le.trans (le_add_of_nonneg_right (by positivity))
      · push Not at hg1
        have h1_le : 1 ≤ g p / c₀ := (one_le_div hc₀_pos).mpr hgp
        have hmul : |Real.log (g p)| ≤ (1 / c₀) * (g p * |Real.log (g p)|) := by
          have heq : (1 / c₀) * (g p * |Real.log (g p)|) = (g p / c₀) * |Real.log (g p)| := by
            ring
          rw [heq]; exact le_mul_of_one_le_left (abs_nonneg _) h1_le
        exact hmul.trans (le_add_of_nonneg_left (abs_nonneg _))
  have hineq_eps : ∀ ε : ℝ, |ε| ≤ c₀ / 2 → ε * A - K_err * ε ^ 2 ≤ 0 := by
    intro ε hε
    let gε : ℝ × ℝ → ℝ := fun p ↦ g p + ε * ψ p
    have hgε0 : ∀ p, 0 ≤ gε p := fun p ↦ by
      rcases hψ_vals p with h0 | ⟨_, hgp, h1⟩
      · dsimp [gε]; rw [h0, mul_zero, add_zero]; exact hg0 p
      · dsimp [gε]
        have habs : |ε * ψ p| ≤ c₀ / 2 := by rw [abs_mul, h1, mul_one]; exact hε
        linarith [(abs_le.mp habs).1]
    have hgε_meas : Measurable gε := hg_meas.add (hψ_meas.const_mul ε)
    have hgε_int : Integrable gε lam2 := hg_int.add (hψ_int.const_mul ε)
    let νε := lam2.withDensity (fun p ↦ ENNReal.ofReal (gε p))
    have hνε_real : ∀ {S : Set (ℝ × ℝ)}, MeasurableSet S → νε.real S = ∫ p in S, gε p ∂lam2 := by
      intro S hS
      rw [measureReal_def, withDensity_apply _ hS,
        ← ofReal_integral_eq_lintegral_ofReal hgε_int.integrableOn (ae_of_all _ hgε0),
        ENNReal.toReal_ofReal (setIntegral_nonneg hS fun p _ ↦ hgε0 p)]
    have hμ_real : ∀ {S : Set (ℝ × ℝ)}, MeasurableSet S → μ.real S = ∫ p in S, g p ∂lam2 := by
      intro S hS
      rw [hdens', measureReal_def, withDensity_apply _ hS,
        ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ hg0),
        ENNReal.toReal_ofReal (setIntegral_nonneg hS fun p _ ↦ hg0 p)]
    have hνε_compl : νε (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
      withDensity_absolutelyContinuous lam2 _ Permuton.indep.isPermuton.measure_compl_Icc_prod_Icc
    have hνε_prob : IsProbabilityMeasure νε := by
      refine ⟨?_⟩
      have hunion : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∪
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = Set.univ := Set.union_compl_self _
      have hsq_real : νε.real (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
        rw [hνε_real (measurableSet_Icc.prod measurableSet_Icc)]
        dsimp only [gε]
        rw [integral_add hg_int.integrableOn (hψ_int.const_mul ε).integrableOn,
          integral_const_mul, hψ_strip_fst 0 1 le_rfl zero_le_one le_rfl, mul_zero, add_zero,
          ← hμ_real (measurableSet_Icc.prod measurableSet_Icc),
          h.measureReal_Icc_one_prod_zero_toPermuton ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩,
          h.zero_left 1 ⟨zero_le_one, le_rfl⟩]
      have hfin : νε (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
        rw [withDensity_apply _ (measurableSet_Icc.prod measurableSet_Icc),
          ← ofReal_integral_eq_lintegral_ofReal hgε_int.integrableOn (ae_of_all _ hgε0)]
        exact ENNReal.ofReal_ne_top
      have hsq1 : νε (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
        rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def, hsq_real, ENNReal.ofReal_one]
      rw [← hunion, measure_union disjoint_compl_right
        (measurableSet_Icc.prod measurableSet_Icc).compl, hsq1, hνε_compl, add_zero]
    have hνε_perm : IsPermuton νε := by
      rw [isPermuton_iff_strip hνε_compl]
      refine ⟨fun a b ha hab hb ↦ ?_, fun a b ha hab hb ↦ ?_⟩
      · rw [hνε_real (measurableSet_Icc.prod measurableSet_Icc)]
        dsimp only [gε]
        rw [integral_add hg_int.integrableOn (hψ_int.const_mul ε).integrableOn,
          integral_const_mul, hψ_strip_fst a b ha hab hb, mul_zero, add_zero,
          ← hμ_real (measurableSet_Icc.prod measurableSet_Icc)]
        exact h.toPermuton.isPermuton.measureReal_Icc_prod_Icc_fst ha hab hb
      · rw [hνε_real (measurableSet_Icc.prod measurableSet_Icc)]
        dsimp only [gε]
        rw [integral_add hg_int.integrableOn (hψ_int.const_mul ε).integrableOn,
          integral_const_mul, hψ_strip_snd a b ha hab hb, mul_zero, add_zero,
          ← hμ_real (measurableSet_Icc.prod measurableSet_Icc)]
        exact h.toPermuton.isPermuton.measureReal_Icc_prod_Icc_snd ha hab hb
    let hε_fn := HeightFun.equivPermuton.symm ⟨νε, hνε_perm⟩
    have hhε_dens : hε_fn.toPermuton.toMeasure = νε :=
      congrArg Permuton.toMeasure (HeightFun.toPermuton_equivPermuton_symm _)
    have hhε_mem : hε_fn ∈ restrictedHeightSet x y I := by
      rw [mem_restrictedHeightSet_iff_measure_cellIcc_eq_zero]
      intro u v hIfalse
      rw [hhε_dens, withDensity_apply _ (measurableSet_cellIcc x y u v)]
      have hψ0_on : ∀ p ∈ cellIcc x y u v, ψ p = 0 := fun p hp ↦ by
        rcases hψ_vals p with h0 | ⟨hdom, _, _⟩
        · exact h0
        · exfalso
          rw [mem_openCellDomain] at hdom
          obtain ⟨u', v', hIu', hcond⟩ := hdom
          have hu_eq : u' = u := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hlt
            · linarith [hcond.1.2, hp.1.1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
            · linarith [hp.1.2, hcond.1.1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
          have hv_eq : v' = v := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hlt
            · linarith [hcond.2.2, hp.2.1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
            · linarith [hp.2.2, hcond.2.1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
          subst hu_eq; subst hv_eq
          exact Bool.false_ne_true (hIfalse.symm.trans hIu')
      have hgε_eq_on : ∀ p ∈ cellIcc x y u v,
          ENNReal.ofReal (gε p) = ENNReal.ofReal (g p) := fun p hp ↦ by
        dsimp [gε]; rw [hψ0_on p hp, mul_zero, add_zero]
      rw [setLIntegral_congr_fun (measurableSet_cellIcc x y u v) hgε_eq_on,
        ← withDensity_apply _ (measurableSet_cellIcc x y u v), ← hdens]
      exact (mem_restrictedHeightSet_iff_measure_cellIcc_eq_zero x y I h).mp hh_mem u v hIfalse
    have hpt_ent : ∀ p, gε p * Real.log (gε p) - g p * Real.log (g p) ≤
        ε * (ψ p * Real.log (g p) + ψ p) + (ε ^ 2 / c₀) * |ψ p| := fun p ↦ by
      rcases hψ_vals p with h0 | ⟨_, hgp, h1⟩
      · dsimp [gε]; rw [h0]; simp
      · dsimp [gε]
        have hgp_pos : 0 < g p := hc₀_pos.trans_le hgp
        have hgε_pos : 0 < g p + ε * ψ p := by
          have habs : |ε * ψ p| ≤ c₀ / 2 := by rw [abs_mul, h1, mul_one]; exact hε
          linarith [(abs_le.mp habs).1]
        have hle := mul_log_sub_linear_le_sq_div hgp_pos hgε_pos
        have hsq : (ε * ψ p) ^ 2 / g p ≤ (ε ^ 2 / c₀) * |ψ p| := by
          have hpsq : (ε * ψ p) ^ 2 = ε ^ 2 := by
            rw [mul_pow, ← sq_abs (ψ p), h1, one_pow, mul_one]
          rw [hpsq, h1, mul_one]
          exact div_le_div_of_nonneg_left (sq_nonneg ε) hc₀_pos hgp
        linarith
    have hdiff_ent_int : Integrable (fun p ↦ gε p * Real.log (gε p) - g p * Real.log (g p))
        lam2 := by
      have hmaj : Integrable (fun p ↦ |ε| * (‖ψ p * Real.log (g p)‖ + 1) +
          (ε ^ 2 / c₀) + 2 * ‖g p * Real.log (g p)‖ + 2 * c₀) lam2 :=
        ((((hψlog_int.norm.add (integrable_const 1)).const_mul |ε|).add
          (integrable_const _)).add (hglog_int.norm.const_mul 2)).add (integrable_const _)
      refine hmaj.mono'
        (((hgε_meas.mul (Real.measurable_log.comp hgε_meas)).sub
          (hg_meas.mul (Real.measurable_log.comp hg_meas)))).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rcases hψ_vals p with h0 | ⟨_, hgp, h1⟩
      · have hgp0 : 0 ≤ g p := hg0 p
        dsimp [gε]
        simp only [h0, mul_zero, add_zero, sub_self, abs_zero]
        positivity
      · have hgp_pos : 0 < g p := hc₀_pos.trans_le hgp
        have hgε_pos : 0 < gε p := by
          dsimp [gε]
          have habs : |ε * ψ p| ≤ c₀ / 2 := by rw [abs_mul, h1, mul_one]; exact hε
          linarith [(abs_le.mp habs).1]
        have hub := hpt_ent p
        have hlb : ε * (ψ p * Real.log (g p) + ψ p) ≤
            gε p * Real.log (gε p) - g p * Real.log (g p) := by
          have hpos_div : 0 < gε p / g p := div_pos hgε_pos hgp_pos
          have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos_div)
          rw [Real.log_inv, inv_div] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hgε_pos.le
          rw [Real.log_div hgε_pos.ne' hgp_pos.ne'] at hmul
          have heq1 : gε p * -(Real.log (gε p) - Real.log (g p)) =
              -(gε p * Real.log (gε p) - g p * Real.log (g p)) + (gε p - g p) * Real.log (g p) :=
            by ring
          have heq2 : gε p * (g p / gε p - 1) = -(gε p - g p) := by
            field_simp [hgε_pos.ne']; ring
          have hdiff_g : gε p - g p = ε * ψ p := by dsimp [gε]; ring
          rw [heq1, heq2, hdiff_g] at hmul
          linarith
        rw [Real.norm_eq_abs, abs_le]
        have habs_lin : |ε * (ψ p * Real.log (g p) + ψ p)| ≤
            |ε| * (‖ψ p * Real.log (g p)‖ + 1) := by
          rw [abs_mul, Real.norm_eq_abs]
          have htri : |ψ p * Real.log (g p) + ψ p| ≤ |ψ p * Real.log (g p)| + 1 := by
            linarith [abs_add_le (ψ p * Real.log (g p)) (ψ p), h1]
          exact mul_le_mul_of_nonneg_left htri (abs_nonneg ε)
        have hsq_le : (ε ^ 2 / c₀) * |ψ p| ≤ ε ^ 2 / c₀ := by rw [h1, mul_one]
        have hnn : 0 ≤ 2 * ‖g p * Real.log (g p)‖ + 2 * c₀ := by positivity
        exact ⟨by linarith [(abs_le.mp habs_lin).1, div_nonneg (sq_nonneg ε) hc₀_pos.le],
               by linarith [(abs_le.mp habs_lin).2]⟩
    have hgεlog_int : Integrable (fun p ↦ gε p * Real.log (gε p)) lam2 :=
      (hdiff_ent_int.add hglog_int).congr (ae_of_all _ fun p ↦ sub_add_cancel _ _)
    have hent_ub : (∫ p, gε p * Real.log (gε p) ∂lam2) - (∫ p, g p * Real.log (g p) ∂lam2) ≤
        ε * (∫ p, ψ p * Real.log (g p) ∂lam2) + (4 / c₀) * ε ^ 2 := by
      rw [← integral_sub hgεlog_int hglog_int]
      have hi1 : Integrable (fun p ↦ ε * (ψ p * Real.log (g p) + ψ p)) lam2 :=
        (hψlog_int.add hψ_int).const_mul ε
      have hi2 : Integrable (fun p ↦ (ε ^ 2 / c₀) * |ψ p|) lam2 :=
        hψ_int.abs.const_mul (ε ^ 2 / c₀)
      have hmono : ∫ p, (gε p * Real.log (gε p) - g p * Real.log (g p)) ∂lam2 ≤
          ∫ p, (ε * (ψ p * Real.log (g p) + ψ p) + (ε ^ 2 / c₀) * |ψ p|) ∂lam2 :=
        integral_mono (f := fun p ↦ gε p * Real.log (gε p) - g p * Real.log (g p))
          (g := fun p ↦ ε * (ψ p * Real.log (g p) + ψ p) + (ε ^ 2 / c₀) * |ψ p|)
          (hgεlog_int.sub hglog_int) (hi1.add hi2) hpt_ent
      have heq_r : ∫ p, (ε * (ψ p * Real.log (g p) + ψ p) + (ε ^ 2 / c₀) * |ψ p|) ∂lam2 =
          ε * ∫ p, ψ p * Real.log (g p) ∂lam2 + (ε ^ 2 / c₀) * ∫ p, |ψ p| ∂lam2 := by
        rw [integral_add hi1 hi2, integral_const_mul,
          integral_add (f := fun p ↦ ψ p * Real.log (g p)) (g := ψ) hψlog_int hψ_int,
          hψ_total, add_zero, integral_const_mul]
      rw [heq_r] at hmono
      have habs_int : ∫ p, |ψ p| ∂lam2 ≤ 4 := by
        have h1 : ∀ p, |ψ p| ≤ (4 : ℝ) := fun p ↦ (hψ_abs_le p).trans (by norm_num)
        calc ∫ p, |ψ p| ∂lam2 ≤ ∫ _, (4 : ℝ) ∂lam2 :=
              integral_mono hψ_int.abs (integrable_const 4) h1
          _ = 4 := by simp [lam2]
      have h2 : (ε ^ 2 / c₀) * ∫ p, |ψ p| ∂lam2 ≤ (4 / c₀) * ε ^ 2 := by
        have hnn : 0 ≤ ε ^ 2 / c₀ := div_nonneg (sq_nonneg ε) hc₀_pos.le
        calc (ε ^ 2 / c₀) * ∫ p, |ψ p| ∂lam2 ≤ (ε ^ 2 / c₀) * 4 :=
              mul_le_mul_of_nonneg_left habs_int hnn
          _ = (4 / c₀) * ε ^ 2 := by ring
      linarith
    have hhε_ae : ∀ᵐ p ∂lam2, hε_fn p.1 p.2 = h p.1 p.2 + ε * φ p := by
      filter_upwards [Permuton.indep.isPermuton.ae_mem_Icc] with p ⟨hp1, hp2⟩
      rw [← hε_fn.measureReal_Icc_one_prod_zero_toPermuton hp1 hp2, hhε_dens,
        hνε_real (measurableSet_Icc.prod measurableSet_Icc)]
      dsimp only [gε]
      rw [integral_add hg_int.integrableOn (hψ_int.const_mul ε).integrableOn,
        integral_const_mul, ← hμ_real (measurableSet_Icc.prod measurableSet_Icc),
        h.measureReal_Icc_one_prod_zero_toPermuton hp1 hp2]
    have hquad_eq : heightQuadTerm hε_fn - heightQuadTerm h =
        -ε * (2 * ∫ p, ψ p * h p.1 p.2 ∂lam2) - ε ^ 2 * ∫ p, φ p * ψ p ∂lam2 := by
      have hwd_int : ∀ (u : HeightFun) (d : ℝ × ℝ → ℝ),
          Measurable d → (∀ p, 0 ≤ d p) → Integrable d lam2 →
          u.toPermuton.toMeasure = lam2.withDensity (fun p ↦ ENNReal.ofReal (d p)) →
          ∫ p, u p.1 p.2 ∂u.toPermuton.toMeasure = ∫ p, u p.1 p.2 * d p ∂lam2 := by
        intro u d hd_m hd0 _ hdu
        change u.toPermuton.toMeasure = lam2.withDensity (ENNReal.ofReal ∘ d) at hdu
        rw [hdu, integral_withDensity_eq_integral_toReal_smul
          (ENNReal.measurable_ofReal.comp hd_m) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [ENNReal.toReal_ofReal (hd0 p), smul_eq_mul, mul_comm]
      rw [heightQuadTerm_eq_half_sub_integral hε_fn, heightQuadTerm_eq_half_sub_integral h,
        hwd_int hε_fn gε hgε_meas hgε0 hgε_int hhε_dens,
        hwd_int h g hg_meas hg0 hg_int hdens]
      have hcongr : ∀ᵐ p ∂lam2, hε_fn p.1 p.2 * gε p =
          (h p.1 p.2 * g p + ε * (φ p * g p + h p.1 p.2 * ψ p)) + ε ^ 2 * (φ p * ψ p) := by
        filter_upwards [hhε_ae] with p hp
        rw [hp]; dsimp only [gε]; ring
      have hhg_int : Integrable (fun p ↦ h p.1 p.2 * g p) lam2 :=
        hg_int.mono' (h.continuous_uncurry.measurable.mul hg_meas).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (h.mem_Icc_zero_one p.1 p.2).1, abs_of_nonneg (hg0 p)]
            exact mul_le_of_le_one_left (hg0 p) (h.mem_Icc_zero_one p.1 p.2).2)
      have hφg_int : Integrable (fun p ↦ φ p * g p) lam2 :=
        hg_int.mono' (hφ_meas.mul hg_meas).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 p)]
            exact mul_le_of_le_one_left (hg0 p) (hφ_abs_le p))
      have hhψ_int : Integrable (fun p ↦ h p.1 p.2 * ψ p) lam2 :=
        hψ_int.abs.mono' (h.continuous_uncurry.measurable.mul hψ_meas).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (h.mem_Icc_zero_one p.1 p.2).1]
            exact mul_le_of_le_one_left (abs_nonneg _) (h.mem_Icc_zero_one p.1 p.2).2)
      have hφψ_int : Integrable (fun p ↦ φ p * ψ p) lam2 :=
        hψ_int.abs.mono' (hφ_meas.mul hψ_meas).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (hφ_abs_le p))
      have hi_lin : Integrable (fun p ↦ ε * (φ p * g p + h p.1 p.2 * ψ p)) lam2 :=
        (hφg_int.add hhψ_int).const_mul ε
      have hi_quad : Integrable (fun p ↦ ε ^ 2 * (φ p * ψ p)) lam2 :=
        hφψ_int.const_mul (ε ^ 2)
      rw [integral_congr_ae hcongr,
        integral_add (f := fun p ↦ h p.1 p.2 * g p + ε * (φ p * g p + h p.1 p.2 * ψ p))
          (g := fun p ↦ ε ^ 2 * (φ p * ψ p)) (hhg_int.add hi_lin) hi_quad,
        integral_add (f := fun p ↦ h p.1 p.2 * g p)
          (g := fun p ↦ ε * (φ p * g p + h p.1 p.2 * ψ p)) hhg_int hi_lin,
        integral_const_mul,
        integral_add (f := fun p ↦ φ p * g p) (g := fun p ↦ h p.1 p.2 * ψ p) hφg_int hhψ_int,
        integral_const_mul, hquad_lin]
      ring
    have hφψ_bdd : |∫ p, φ p * ψ p ∂lam2| ≤ 1 := by
      have hpt_le : ∀ p, ‖φ p * ψ p‖ ≤ 1 := fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hφ_abs_le p)).trans (hψ_abs_le p)
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ p, ‖φ p * ψ p‖ ∂lam2 ≤ ∫ _, (1 : ℝ) ∂lam2 :=
            integral_mono
              (Integrable.of_bound (hφ_meas.mul hψ_meas).aestronglyMeasurable 1
                (ae_of_all _ hpt_le)).norm
              (integrable_const 1) hpt_le
        _ = 1 := by simp [lam2]
    have hmax_le := hh_max hε_fn hhε_mem
    have he_h := permutonEnergy_eq_of_withDensity r h hg_meas hg0 hdens hglog_int
    have he_ε := permutonEnergy_eq_of_withDensity r hε_fn hgε_meas hgε0 hhε_dens hgεlog_int
    rw [he_ε, he_h, EReal.coe_le_coe_iff] at hmax_le
    have hit_eq : ∀ f : ℝ × ℝ → ℝ, Integrable f lam2 →
        (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, f (s, t)) = ∫ p, f p ∂lam2 := fun f hf ↦ by
      rw [← setIntegral_rect_indep hf le_rfl zero_le_one le_rfl le_rfl zero_le_one le_rfl]
      have hae : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[lam2] Set.univ := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun _ ⟨_, hn⟩ ↦ absurd (Set.mem_univ _) hn) measure_empty, ?_⟩
        rw [← Set.compl_eq_univ_sdiff]
        exact Permuton.indep.isPermuton.measure_compl_Icc_prod_Icc
      rw [Measure.restrict_congr_set hae, Measure.restrict_univ]
    rw [hit_eq _ hgεlog_int, hit_eq _ hglog_int] at hmax_le
    have hr_err : -|r| * ε ^ 2 ≤ r * (-ε ^ 2 * ∫ p, φ p * ψ p ∂lam2) := by
      have h1 : |r * (ε ^ 2 * ∫ p, φ p * ψ p ∂lam2)| ≤ |r| * ε ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε), ← mul_assoc]
        exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg r) (sq_nonneg ε)) hφψ_bdd
      linarith [(abs_le.mp h1).2]
    have hq_diff : r * heightQuadTerm hε_fn - r * heightQuadTerm h =
        r * (-ε * (2 * ∫ p, ψ p * h p.1 p.2 ∂lam2)) +
          r * (-ε ^ 2 * ∫ p, φ p * ψ p ∂lam2) := by
      linear_combination r * hquad_eq
    dsimp only [A, K_err]
    linarith [hent_ub, hr_err, hq_diff, hmax_le]
  by_contra hA_ne
  have hK_pos : 0 < K_err + 1 := by dsimp [K_err]; positivity
  let t := min (c₀ / 2) (|A| / (2 * (K_err + 1)))
  have ht_pos : 0 < t := lt_min (half_pos hc₀_pos) (div_pos (abs_pos.mpr hA_ne) (by positivity))
  have ht_c : t ≤ c₀ / 2 := min_le_left _ _
  have ht_K : (K_err + 1) * t ≤ |A| / 2 := by
    have hle : t ≤ |A| / (2 * (K_err + 1)) := min_le_right _ _
    have hm := mul_le_mul_of_nonneg_left hle hK_pos.le
    have heq : (K_err + 1) * (|A| / (2 * (K_err + 1))) = |A| / 2 := by
      field_simp [hK_pos.ne']
    rwa [heq] at hm
  have ht_sq : K_err * t ^ 2 < (|A| / 2) * t := calc
    K_err * t ^ 2 < (K_err + 1) * t ^ 2 :=
      mul_lt_mul_of_pos_right (lt_add_one K_err) (sq_pos_of_pos ht_pos)
    _ = ((K_err + 1) * t) * t := by ring
    _ ≤ (|A| / 2) * t := mul_le_mul_of_nonneg_right ht_K ht_pos.le
  rcases lt_or_gt_of_ne hA_ne with hlt | hgt
  · have hle := hineq_eps (-t) (by rw [abs_neg, abs_of_pos ht_pos]; exact ht_c)
    have habs : (-t) * A = 2 * ((|A| / 2) * t) := by rw [abs_of_neg hlt]; ring
    have hsq : K_err * (-t) ^ 2 = K_err * t ^ 2 := by ring
    have hpos : 0 < (|A| / 2) * t := mul_pos (half_pos (abs_pos.mpr hA_ne)) ht_pos
    linarith
  · have hle := hineq_eps t (by rw [abs_of_pos ht_pos]; exact ht_c)
    have habs : t * A = 2 * ((|A| / 2) * t) := by rw [abs_of_pos hgt]; ring
    have hpos : 0 < (|A| / 2) * t := mul_pos (half_pos (abs_pos.mpr hA_ne)) ht_pos
    linarith

/-- **Proposition 3.11 (`Proposition_EL`, `eq_rectangle_condition`, `6v_perm4.tex:476-508`)**:
let `h ∈ restrictedHeightSet x y I` maximize `permutonEnergy r` on `restrictedHeightSet x y I` with
`⊥ < permutonEnergy r h` and Lebesgue density `g` (`h.toPermuton.toMeasure =
Permuton.indep.toMeasure.withDensity (ENNReal.ofReal ∘ g)`). For any `0 < x₁ < x₂ < 1` and
`0 < y₁ < y₂ < 1` whose four corners `(x₁, y₁), (x₁, y₂), (x₂, y₂), (x₂, y₁)` lie strictly inside
`openCellDomain x y I` and are continuity points of `g` with strictly positive values, we have
`log((g(x₁, y₁) * g(x₂, y₂)) / (g(x₁, y₂) * g(x₂, y₁))) - 2 * r * ∫_{y₁}^{y₂} ∫_{x₁}^{x₂} g = 0`. -/
theorem proposition_EL {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) (r : ℝ)
    {h : HeightFun} (hh_mem : h ∈ restrictedHeightSet x y I)
    (hh_max : ∀ h' ∈ restrictedHeightSet x y I, permutonEnergy r h' ≤ permutonEnergy r h)
    (hh_fin : ⊥ < permutonEnergy r h)
    {g : ℝ × ℝ → ℝ} (hg0 : ∀ p, 0 ≤ g p) (hg_meas : Measurable g)
    (hdens : h.toPermuton.toMeasure =
      Permuton.indep.toMeasure.withDensity (fun p ↦ ENNReal.ofReal (g p)))
    {x₁ x₂ y₁ y₂ : ℝ} (hx1 : 0 < x₁) (hx12 : x₁ < x₂) (hx2 : x₂ < 1)
    (hy1 : 0 < y₁) (hy12 : y₁ < y₂) (hy2 : y₂ < 1)
    (hm11 : (x₁, y₁) ∈ openCellDomain x y I) (hm12 : (x₁, y₂) ∈ openCellDomain x y I)
    (hm22 : (x₂, y₂) ∈ openCellDomain x y I) (hm21 : (x₂, y₁) ∈ openCellDomain x y I)
    (hc11 : ContinuousAt g (x₁, y₁)) (hc12 : ContinuousAt g (x₁, y₂))
    (hc22 : ContinuousAt g (x₂, y₂)) (hc21 : ContinuousAt g (x₂, y₁))
    (hp11 : 0 < g (x₁, y₁)) (hp12 : 0 < g (x₁, y₂))
    (hp22 : 0 < g (x₂, y₂)) (hp21 : 0 < g (x₂, y₁)) :
    Real.log ((g (x₁, y₁) * g (x₂, y₂)) / (g (x₁, y₂) * g (x₂, y₁))) -
      2 * r * (∫ t in y₁..y₂, ∫ s in x₁..x₂, g (s, t)) = 0 := by
  classical
  let lam2 := Permuton.indep.toMeasure
  let μ := h.toPermuton.toMeasure
  have hdens' : μ = lam2.withDensity (fun p ↦ ENNReal.ofReal (g p)) := hdens
  have hac : μ ≪ lam2 := by rw [hdens']; exact withDensity_absolutelyContinuous lam2 _
  have hrn : ∀ᵐ p ∂lam2, (μ.rnDeriv lam2 p).toReal = g p := by
    have h1 : μ.rnDeriv lam2 =ᵐ[lam2] (ENNReal.ofReal ∘ g) := by
      rw [hdens']
      exact Measure.rnDeriv_withDensity lam2 (ENNReal.measurable_ofReal.comp hg_meas)
    filter_upwards [h1] with p hp
    rw [hp, Function.comp_apply, ENNReal.toReal_ofReal (hg0 p)]
  have hg_int : Integrable g lam2 :=
    (Measure.integrable_toReal_rnDeriv (μ := μ) (ν := lam2)).congr hrn
  have hglog_int : Integrable (fun p ↦ g p * Real.log (g p)) lam2 := by
    have hkl_ne_top : klDiv μ lam2 ≠ ⊤ := fun htop ↦ hh_fin.ne' (by
      rw [permutonEnergy_def]
      change -((klDiv μ lam2 : EReal)) + _ = ⊥
      rw [htop, EReal.coe_ennreal_top, EReal.neg_top, EReal.bot_add])
    have hkl_int : Integrable (klFun ∘ fun p ↦ (μ.rnDeriv lam2 p).toReal) lam2 := by
      by_contra hnint
      have hllr : ¬ Integrable (llr μ lam2) μ := fun hl ↦
        hnint ((integrable_klFun_rnDeriv_iff hac).mpr hl)
      exact hkl_ne_top (klDiv_of_not_integrable hllr)
    have hcongr : (fun p ↦ g p * Real.log (g p)) =ᵐ[lam2]
        fun p ↦ klFun ((μ.rnDeriv lam2 p).toReal) - 1 + g p := by
      filter_upwards [hrn] with p hp
      rw [hp, klFun_apply]; ring
    exact ((hkl_int.sub (integrable_const 1)).add hg_int).congr hcongr.symm
  let c₀ := min (min (g (x₁, y₁)) (g (x₁, y₂))) (min (g (x₂, y₂)) (g (x₂, y₁))) / 2
  have hc₀_pos : 0 < c₀ := half_pos (lt_min (lt_min hp11 hp12) (lt_min hp22 hp21))
  have hex_nbhd : ∀ (p₀ : ℝ × ℝ), p₀ ∈ openCellDomain x y I → ContinuousAt g p₀ → 2 * c₀ ≤ g p₀ →
      ∃ η > 0, ∀ p, |p.1 - p₀.1| ≤ η → |p.2 - p₀.2| ≤ η →
        p ∈ openCellDomain x y I ∧ c₀ ≤ g p := fun p₀ hp₀ hcp hgp ↦ by
    obtain ⟨r_o, hr_o, hsub_o⟩ := Metric.isOpen_iff.mp (isOpen_openCellDomain x y I) p₀ hp₀
    obtain ⟨r_c, hr_c, hsub_c⟩ := Metric.continuousAt_iff.mp hcp c₀ hc₀_pos
    refine ⟨min (r_o / 2) (r_c / 2), lt_min (half_pos hr_o) (half_pos hr_c), fun p hx hy ↦ ?_⟩
    have hd_o : dist p p₀ < r_o := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨hx.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_o)),
        hy.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_o))⟩
    have hd_c : dist p p₀ < r_c := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨hx.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_c)),
        hy.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_c))⟩
    have hgc := hsub_c hd_c; rw [Real.dist_eq] at hgc
    exact ⟨hsub_o hd_o, by linarith [(abs_lt.mp hgc).1]⟩
  obtain ⟨η11, hη11_pos, hη11⟩ := hex_nbhd (x₁, y₁) hm11 hc11 (by
    dsimp [c₀]; linarith [min_le_left (min (g (x₁, y₁)) (g (x₁, y₂)))
      (min (g (x₂, y₂)) (g (x₂, y₁))), min_le_left (g (x₁, y₁)) (g (x₁, y₂))])
  obtain ⟨η12, hη12_pos, hη12⟩ := hex_nbhd (x₁, y₂) hm12 hc12 (by
    dsimp [c₀]; linarith [min_le_left (min (g (x₁, y₁)) (g (x₁, y₂)))
      (min (g (x₂, y₂)) (g (x₂, y₁))), min_le_right (g (x₁, y₁)) (g (x₁, y₂))])
  obtain ⟨η22, hη22_pos, hη22⟩ := hex_nbhd (x₂, y₂) hm22 hc22 (by
    dsimp [c₀]; linarith [min_le_right (min (g (x₁, y₁)) (g (x₁, y₂)))
      (min (g (x₂, y₂)) (g (x₂, y₁))), min_le_left (g (x₂, y₂)) (g (x₂, y₁))])
  obtain ⟨η21, hη21_pos, hη21⟩ := hex_nbhd (x₂, y₁) hm21 hc21 (by
    dsimp [c₀]; linarith [min_le_right (min (g (x₁, y₁)) (g (x₁, y₂)))
      (min (g (x₂, y₂)) (g (x₂, y₁))), min_le_right (g (x₂, y₂)) (g (x₂, y₁))])
  let δ_geom := min (min (min x₁ (1 - x₂)) (min y₁ (1 - y₂)))
    (min ((x₂ - x₁) / 3) ((y₂ - y₁) / 3))
  have hδ_geom_pos : 0 < δ_geom := lt_min
    (lt_min (lt_min hx1 (sub_pos.mpr hx2)) (lt_min hy1 (sub_pos.mpr hy2)))
    (lt_min (by linarith) (by linarith))
  let δ₀ := min δ_geom (min (min η11 η12) (min η22 η21))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min hδ_geom_pos (lt_min (lt_min hη11_pos hη12_pos) (lt_min hη22_pos hη21_pos))
  have hlog_meas : AEStronglyMeasurable (fun p ↦ Real.log (g p)) lam2 :=
    (Real.measurable_log.comp hg_meas).aestronglyMeasurable
  have hh_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ h p.1 p.2) lam2 :=
    h.continuous_uncurry.aestronglyMeasurable
  have ht_log11 := tendsto_setAverage_square_of_continuousAt ⟨hx1, hx12.trans hx2⟩
    ⟨hy1, hy12.trans hy2⟩ hlog_meas ((Real.continuousAt_log hp11.ne').comp hc11)
  have ht_log22 := tendsto_setAverage_square_of_continuousAt ⟨hx1.trans hx12, hx2⟩
    ⟨hy1.trans hy12, hy2⟩ hlog_meas ((Real.continuousAt_log hp22.ne').comp hc22)
  have ht_log12 := tendsto_setAverage_square_of_continuousAt ⟨hx1, hx12.trans hx2⟩
    ⟨hy1.trans hy12, hy2⟩ hlog_meas ((Real.continuousAt_log hp12.ne').comp hc12)
  have ht_log21 := tendsto_setAverage_square_of_continuousAt ⟨hx1.trans hx12, hx2⟩
    ⟨hy1, hy12.trans hy2⟩ hlog_meas ((Real.continuousAt_log hp21.ne').comp hc21)
  have ht_h11 := tendsto_setAverage_square_of_continuousAt ⟨hx1, hx12.trans hx2⟩
    ⟨hy1, hy12.trans hy2⟩ hh_meas h.continuous_uncurry.continuousAt
  have ht_h22 := tendsto_setAverage_square_of_continuousAt ⟨hx1.trans hx12, hx2⟩
    ⟨hy1.trans hy12, hy2⟩ hh_meas h.continuous_uncurry.continuousAt
  have ht_h12 := tendsto_setAverage_square_of_continuousAt ⟨hx1, hx12.trans hx2⟩
    ⟨hy1.trans hy12, hy2⟩ hh_meas h.continuous_uncurry.continuousAt
  have ht_h21 := tendsto_setAverage_square_of_continuousAt ⟨hx1.trans hx12, hx2⟩
    ⟨hy1, hy12.trans hy2⟩ hh_meas h.continuous_uncurry.continuousAt
  let F_avg : ℝ → ℝ := fun δ ↦
    -((1 / (4 * δ ^ 2)) * ∫ p in Set.Icc (x₁ - δ) (x₁ + δ) ×ˢ Set.Icc (y₁ - δ) (y₁ + δ),
        Real.log (g p) ∂lam2 +
      (1 / (4 * δ ^ 2)) * ∫ p in Set.Icc (x₂ - δ) (x₂ + δ) ×ˢ Set.Icc (y₂ - δ) (y₂ + δ),
        Real.log (g p) ∂lam2 -
      (1 / (4 * δ ^ 2)) * ∫ p in Set.Icc (x₁ - δ) (x₁ + δ) ×ˢ Set.Icc (y₂ - δ) (y₂ + δ),
        Real.log (g p) ∂lam2 -
      (1 / (4 * δ ^ 2)) * ∫ p in Set.Icc (x₂ - δ) (x₂ + δ) ×ˢ Set.Icc (y₁ - δ) (y₁ + δ),
        Real.log (g p) ∂lam2) -
    2 * r *
     ((1 / (4 * δ ^ 2)) * ∫ p in Set.Icc (x₁ - δ) (x₁ + δ) ×ˢ Set.Icc (y₁ - δ) (y₁ + δ),
        h p.1 p.2 ∂lam2 +
      (1 / (4 * δ ^ 2)) * ∫ p in Set.Icc (x₂ - δ) (x₂ + δ) ×ˢ Set.Icc (y₂ - δ) (y₂ + δ),
        h p.1 p.2 ∂lam2 -
      (1 / (4 * δ ^ 2)) * ∫ p in Set.Icc (x₁ - δ) (x₁ + δ) ×ˢ Set.Icc (y₂ - δ) (y₂ + δ),
        h p.1 p.2 ∂lam2 -
      (1 / (4 * δ ^ 2)) * ∫ p in Set.Icc (x₂ - δ) (x₂ + δ) ×ˢ Set.Icc (y₁ - δ) (y₁ + δ),
        h p.1 p.2 ∂lam2)
  have htend_F : Tendsto F_avg (𝓝[>] 0)
      (𝓝 (-(Real.log (g (x₁, y₁)) + Real.log (g (x₂, y₂)) -
            Real.log (g (x₁, y₂)) - Real.log (g (x₂, y₁))) -
          2 * r * (h x₁ y₁ + h x₂ y₂ - h x₁ y₂ - h x₂ y₁))) :=
    ((((ht_log11.add ht_log22).sub ht_log12).sub ht_log21).neg).sub
      ((((ht_h11.add ht_h22).sub ht_h12).sub ht_h21).const_mul (2 * r))
  have hF_ev0 : F_avg =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hδ₀_pos)] with δ hδ_pos hδ_lt
    change 0 < δ at hδ_pos
    change δ < δ₀ at hδ_lt
    have hδ_g : δ < δ_geom := hδ_lt.trans_le (min_le_left _ _)
    have hx1_lo : 0 < x₁ - δ := by
      have : δ < x₁ :=
        hδ_g.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
      linarith
    have hx2_hi : x₂ + δ < 1 := by
      have : δ < 1 - x₂ :=
        hδ_g.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      linarith
    have hy1_lo : 0 < y₁ - δ := by
      have : δ < y₁ :=
        hδ_g.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      linarith
    have hy2_hi : y₂ + δ < 1 := by
      have : δ < 1 - y₂ :=
        hδ_g.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      linarith
    have hx_sep : x₁ + δ < x₂ - δ := by
      have : δ < (x₂ - x₁) / 3 := hδ_g.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hy_sep : y₁ + δ < y₂ - δ := by
      have : δ < (y₂ - y₁) / 3 := hδ_g.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    set Q11 := Set.Icc (x₁ - δ) (x₁ + δ) ×ˢ Set.Icc (y₁ - δ) (y₁ + δ)
    set Q22 := Set.Icc (x₂ - δ) (x₂ + δ) ×ˢ Set.Icc (y₂ - δ) (y₂ + δ)
    set Q12 := Set.Icc (x₁ - δ) (x₁ + δ) ×ˢ Set.Icc (y₂ - δ) (y₂ + δ)
    set Q21 := Set.Icc (x₂ - δ) (x₂ + δ) ×ˢ Set.Icc (y₁ - δ) (y₁ + δ)
    let ψ : ℝ × ℝ → ℝ := fun p ↦
      Q11.indicator (fun _ ↦ (1 : ℝ)) p + Q22.indicator (fun _ ↦ (1 : ℝ)) p -
      Q12.indicator (fun _ ↦ (1 : ℝ)) p - Q21.indicator (fun _ ↦ (1 : ℝ)) p
    have hQ11_ok : ∀ p ∈ Q11, p ∈ openCellDomain x y I ∧ c₀ ≤ g p := fun p hp ↦ by
      obtain ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩ := hp
      exact hη11 p ((abs_le.mpr ⟨by linarith, by linarith⟩).trans
        ((hδ_lt.trans_le
            ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))).le))
        ((abs_le.mpr ⟨by linarith, by linarith⟩).trans
          ((hδ_lt.trans_le
            ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))).le))
    have hQ12_ok : ∀ p ∈ Q12, p ∈ openCellDomain x y I ∧ c₀ ≤ g p := fun p hp ↦ by
      obtain ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩ := hp
      exact hη12 p ((abs_le.mpr ⟨by linarith, by linarith⟩).trans
        ((hδ_lt.trans_le
            ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))).le))
        ((abs_le.mpr ⟨by linarith, by linarith⟩).trans
          ((hδ_lt.trans_le
            ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))).le))
    have hQ22_ok : ∀ p ∈ Q22, p ∈ openCellDomain x y I ∧ c₀ ≤ g p := fun p hp ↦ by
      obtain ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩ := hp
      exact hη22 p ((abs_le.mpr ⟨by linarith, by linarith⟩).trans
        ((hδ_lt.trans_le
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).le))
        ((abs_le.mpr ⟨by linarith, by linarith⟩).trans
          ((hδ_lt.trans_le
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).le))
    have hQ21_ok : ∀ p ∈ Q21, p ∈ openCellDomain x y I ∧ c₀ ≤ g p := fun p hp ↦ by
      obtain ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩ := hp
      exact hη21 p ((abs_le.mpr ⟨by linarith, by linarith⟩).trans
        ((hδ_lt.trans_le
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).le))
        ((abs_le.mpr ⟨by linarith, by linarith⟩).trans
          ((hδ_lt.trans_le
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).le))
    have hψ_vals : ∀ p, (ψ p = 0) ∨ (p ∈ openCellDomain x y I ∧ c₀ ≤ g p ∧ |ψ p| = 1) := by
      intro p
      by_cases h11 : p ∈ Q11
      · have hn22 : p ∉ Q22 := fun h ↦ by linarith [h11.1.2, h.1.1, hx_sep]
        have hn12 : p ∉ Q12 := fun h ↦ by linarith [h11.2.2, h.2.1, hy_sep]
        have hn21 : p ∉ Q21 := fun h ↦ by linarith [h11.1.2, h.1.1, hx_sep]
        exact Or.inr ⟨(hQ11_ok p h11).1, (hQ11_ok p h11).2,
          by simp [ψ, h11, hn22, hn12, hn21]⟩
      · by_cases h22 : p ∈ Q22
        · have hn12 : p ∉ Q12 := fun h ↦ by linarith [h.1.2, h22.1.1, hx_sep]
          have hn21 : p ∉ Q21 := fun h ↦ by linarith [h.2.2, h22.2.1, hy_sep]
          exact Or.inr ⟨(hQ22_ok p h22).1, (hQ22_ok p h22).2,
            by simp [ψ, h11, h22, hn12, hn21]⟩
        · by_cases h12 : p ∈ Q12
          · have hn21 : p ∉ Q21 := fun h ↦ by linarith [h12.1.2, h.1.1, hx_sep]
            exact Or.inr ⟨(hQ12_ok p h12).1, (hQ12_ok p h12).2,
              by simp [ψ, h11, h22, h12, hn21]⟩
          · by_cases h21 : p ∈ Q21
            · exact Or.inr ⟨(hQ21_ok p h21).1, (hQ21_ok p h21).2,
                by simp [ψ, h11, h22, h12, h21]⟩
            · exact Or.inl (by simp [ψ, h11, h22, h12, h21])
    have hψ_meas : Measurable ψ :=
      (((measurable_const.indicator (measurableSet_Icc.prod measurableSet_Icc)).add
        (measurable_const.indicator (measurableSet_Icc.prod measurableSet_Icc))).sub
        (measurable_const.indicator (measurableSet_Icc.prod measurableSet_Icc))).sub
        (measurable_const.indicator (measurableSet_Icc.prod measurableSet_Icc))
    have hrect_ind : ∀ {a₁ a₂ b₁ b₂ : ℝ} (S : Set (ℝ × ℝ)),
        a₁ ≤ a₂ → b₁ ≤ b₂ →
        Set.Icc a₁ a₂ ⊆ Set.Icc 0 1 → Set.Icc b₁ b₂ ⊆ Set.Icc 0 1 →
        MeasurableSet S →
        (∫ p in S, (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂).indicator (fun _ ↦ (1 : ℝ)) p ∂lam2) =
          volume.real (S ∩ (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂)) := by
      intro a₁ a₂ b₁ b₂ S _ _ hxa hyb hS
      have hQ_m : MeasurableSet (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂) :=
        measurableSet_Icc.prod measurableSet_Icc
      have hQ_sub : Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂ ⊆ Set.Icc 0 1 ×ˢ Set.Icc 0 1 :=
        Set.prod_mono hxa hyb
      have hind_inter : S.indicator (fun p ↦
          (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂).indicator (fun _ ↦ (1 : ℝ)) p) =
          (S ∩ (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂)).indicator (fun _ ↦ (1 : ℝ)) :=
        Set.indicator_indicator S (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂) (fun _ ↦ (1 : ℝ))
      dsimp only [lam2]
      rw [← integral_indicator hS, hind_inter,
        integral_indicator (hS.inter hQ_m), setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, measureReal_def, Permuton.indep_def, unitUniformMeasure_def,
        Measure.prod_restrict, ← Measure.volume_eq_prod,
        Measure.restrict_apply (hS.inter hQ_m),
        Set.inter_eq_left.mpr (Set.inter_subset_right.trans hQ_sub)]
    have hx1_sub : Set.Icc (x₁ - δ) (x₁ + δ) ⊆ Set.Icc 0 1 :=
      Set.Icc_subset_Icc hx1_lo.le (by linarith [hx12, hx2_hi])
    have hx2_sub : Set.Icc (x₂ - δ) (x₂ + δ) ⊆ Set.Icc 0 1 :=
      Set.Icc_subset_Icc (by linarith [hx1_lo, hx12]) hx2_hi.le
    have hy1_sub : Set.Icc (y₁ - δ) (y₁ + δ) ⊆ Set.Icc 0 1 :=
      Set.Icc_subset_Icc hy1_lo.le (by linarith [hy12, hy2_hi])
    have hy2_sub : Set.Icc (y₂ - δ) (y₂ + δ) ⊆ Set.Icc 0 1 :=
      Set.Icc_subset_Icc (by linarith [hy1_lo, hy12]) hy2_hi.le
    have hψ_strip_fst : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1, ψ p ∂lam2 = 0 := by
      intro a b _ _ _
      have hS : MeasurableSet (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
        measurableSet_Icc.prod measurableSet_Icc
      have hi_ind : ∀ Q : Set (ℝ × ℝ), MeasurableSet Q →
          Integrable (Q.indicator fun _ ↦ (1 : ℝ))
            (lam2.restrict (Set.Icc a b ×ˢ Set.Icc 0 1)) :=
        fun _ hQ ↦ ((integrable_const (1 : ℝ)).indicator hQ).integrableOn
      have hi11 := hi_ind Q11 (measurableSet_Icc.prod measurableSet_Icc)
      have hi22 := hi_ind Q22 (measurableSet_Icc.prod measurableSet_Icc)
      have hi12 := hi_ind Q12 (measurableSet_Icc.prod measurableSet_Icc)
      have hi21 := hi_ind Q21 (measurableSet_Icc.prod measurableSet_Icc)
      have h1 := integral_sub ((hi11.add hi22).sub hi12) hi21
      have h2 := integral_sub (hi11.add hi22) hi12
      have h3 := integral_add hi11 hi22
      dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
      dsimp only [ψ]
      rw [h1, h2, h3,
        hrect_ind _ (by linarith) (by linarith) hx1_sub hy1_sub hS,
        hrect_ind _ (by linarith) (by linarith) hx2_sub hy2_sub hS,
        hrect_ind _ (by linarith) (by linarith) hx1_sub hy2_sub hS,
        hrect_ind _ (by linarith) (by linarith) hx2_sub hy1_sub hS]
      have hvol_prod : ∀ A B : Set ℝ, volume.real (A ×ˢ B) = volume.real A * volume.real B :=
        fun A B ↦ by rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
          ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
      simp only [Set.prod_inter_prod, hvol_prod, Set.inter_eq_right.mpr hy1_sub,
        Set.inter_eq_right.mpr hy2_sub, measureReal_def, Real.volume_Icc]
      have hv1 : ENNReal.ofReal (y₁ + δ - (y₁ - δ)) = ENNReal.ofReal (2 * δ) := by congr 1; ring
      have hv2 : ENNReal.ofReal (y₂ + δ - (y₂ - δ)) = ENNReal.ofReal (2 * δ) := by congr 1; ring
      rw [hv1, hv2]; ring
    have hψ_strip_snd : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b, ψ p ∂lam2 = 0 := by
      intro a b _ _ _
      have hS : MeasurableSet (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b) :=
        measurableSet_Icc.prod measurableSet_Icc
      have hi_ind : ∀ Q : Set (ℝ × ℝ), MeasurableSet Q →
          Integrable (Q.indicator fun _ ↦ (1 : ℝ))
            (lam2.restrict (Set.Icc 0 1 ×ˢ Set.Icc a b)) :=
        fun _ hQ ↦ ((integrable_const (1 : ℝ)).indicator hQ).integrableOn
      have hi11 := hi_ind Q11 (measurableSet_Icc.prod measurableSet_Icc)
      have hi22 := hi_ind Q22 (measurableSet_Icc.prod measurableSet_Icc)
      have hi12 := hi_ind Q12 (measurableSet_Icc.prod measurableSet_Icc)
      have hi21 := hi_ind Q21 (measurableSet_Icc.prod measurableSet_Icc)
      have h1 := integral_sub ((hi11.add hi22).sub hi12) hi21
      have h2 := integral_sub (hi11.add hi22) hi12
      have h3 := integral_add hi11 hi22
      dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
      dsimp only [ψ]
      rw [h1, h2, h3,
        hrect_ind _ (by linarith) (by linarith) hx1_sub hy1_sub hS,
        hrect_ind _ (by linarith) (by linarith) hx2_sub hy2_sub hS,
        hrect_ind _ (by linarith) (by linarith) hx1_sub hy2_sub hS,
        hrect_ind _ (by linarith) (by linarith) hx2_sub hy1_sub hS]
      have hvol_prod : ∀ A B : Set ℝ, volume.real (A ×ˢ B) = volume.real A * volume.real B :=
        fun A B ↦ by rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
          ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
      simp only [Set.prod_inter_prod, hvol_prod, Set.inter_eq_right.mpr hx1_sub,
        Set.inter_eq_right.mpr hx2_sub, measureReal_def, Real.volume_Icc]
      have hv1 : ENNReal.ofReal (x₁ + δ - (x₁ - δ)) = ENNReal.ofReal (2 * δ) := by congr 1; ring
      have hv2 : ENNReal.ofReal (x₂ + δ - (x₂ - δ)) = ENNReal.ofReal (2 * δ) := by congr 1; ring
      rw [hv1, hv2]; ring
    have hlin_zero : ∫ q, ψ q * (q.1 - q.2) ∂lam2 = 0 := by
      have hrect_lin : ∀ {a₁ a₂ b₁ b₂ : ℝ},
          Set.Icc a₁ a₂ ⊆ Set.Icc 0 1 → Set.Icc b₁ b₂ ⊆ Set.Icc 0 1 →
          a₁ ≤ a₂ → b₁ ≤ b₂ →
          ∫ q, (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂).indicator (fun _ ↦ (1 : ℝ)) q *
              (q.1 - q.2) ∂lam2 =
            ((a₂ - a₁) * (b₂ - b₁)) * ((a₁ + a₂) / 2 - (b₁ + b₂) / 2) := by
        intro a₁ a₂ b₁ b₂ hxa hyb ha hb
        have hS : MeasurableSet (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂) :=
          measurableSet_Icc.prod measurableSet_Icc
        have hind : (fun q : ℝ × ℝ ↦ (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂).indicator
            (fun _ ↦ (1 : ℝ)) q * (q.1 - q.2)) =
            (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂).indicator (fun q : ℝ × ℝ ↦ q.1 - q.2) := by
          ext q
          by_cases hq : q ∈ Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂
          · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, one_mul]
          · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, zero_mul]
        have hlin_int : Integrable (fun q : ℝ × ℝ ↦ q.1 - q.2) lam2 := by
          refine Integrable.of_bound (measurable_fst.sub measurable_snd).aestronglyMeasurable 2 ?_
          filter_upwards [Permuton.indep.isPermuton.ae_mem_Icc] with q ⟨hq1, hq2⟩
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hq1.1, hq2.2], by linarith [hq1.2, hq2.1]⟩
        rw [hind, integral_indicator hS,
          setIntegral_rect_indep hlin_int (hxa ⟨le_rfl, ha⟩).1 ha (hxa ⟨ha, le_rfl⟩).2
            (hyb ⟨le_rfl, hb⟩).1 hb (hyb ⟨hb, le_rfl⟩).2]
        have hinner : ∀ t : ℝ, (∫ s in a₁..a₂, (s - t)) =
            (a₂ ^ 2 - a₁ ^ 2) / 2 - (a₂ - a₁) * t := fun t ↦ by
          rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
            intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]
        simp_rw [hinner]
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((continuous_id'.const_mul _).intervalIntegrable _ _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
          smul_eq_mul]
        ring
      have hi_q : ∀ A : Set (ℝ × ℝ), MeasurableSet A →
          Integrable (fun q : ℝ × ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ)) q * (q.1 - q.2)) lam2 :=
        fun A hA ↦ by
          refine Integrable.of_bound
            ((measurable_const.indicator hA).mul
              (measurable_fst.sub measurable_snd)).aestronglyMeasurable 2 ?_
          filter_upwards [Permuton.indep.isPermuton.ae_mem_Icc] with q ⟨hq1, hq2⟩
          rw [Real.norm_eq_abs]
          by_cases hq : q ∈ A
          · simp only [hq, Set.indicator_of_mem, one_mul, abs_le]
            exact ⟨by linarith [hq1.1, hq2.2], by linarith [hq1.2, hq2.1]⟩
          · simp [hq]
      have h11 := hi_q Q11 (measurableSet_Icc.prod measurableSet_Icc)
      have h22 := hi_q Q22 (measurableSet_Icc.prod measurableSet_Icc)
      have h12 := hi_q Q12 (measurableSet_Icc.prod measurableSet_Icc)
      have h21 := hi_q Q21 (measurableSet_Icc.prod measurableSet_Icc)
      have hdecomp : (fun q : ℝ × ℝ ↦ ψ q * (q.1 - q.2)) =
          fun q ↦ (Q11.indicator (fun _ ↦ (1 : ℝ)) q * (q.1 - q.2) +
                   Q22.indicator (fun _ ↦ (1 : ℝ)) q * (q.1 - q.2) -
                   Q12.indicator (fun _ ↦ (1 : ℝ)) q * (q.1 - q.2)) -
                  Q21.indicator (fun _ ↦ (1 : ℝ)) q * (q.1 - q.2) := by
        ext q; dsimp only [ψ]; ring
      have s1 := integral_sub ((h11.add h22).sub h12) h21
      have s2 := integral_sub (h11.add h22) h12
      have s3 := integral_add h11 h22
      dsimp only [Pi.add_apply, Pi.sub_apply] at s1 s2 s3
      rw [hdecomp, s1, s2, s3,
        hrect_lin hx1_sub hy1_sub (by linarith) (by linarith),
        hrect_lin hx2_sub hy2_sub (by linarith) (by linarith),
        hrect_lin hx1_sub hy2_sub (by linarith) (by linarith),
        hrect_lin hx2_sub hy1_sub (by linarith) (by linarith)]
      ring
    have h0 := first_variation_zero_of_maximizer x y I r hh_mem hh_max hg0 hg_meas hdens
      hg_int hglog_int hc₀_pos hψ_meas hψ_vals hψ_strip_fst hψ_strip_snd hlin_zero
    have hind_int : ∀ (Q : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ), MeasurableSet Q →
        (∀ p ∈ Q, p ∈ openCellDomain x y I ∧ c₀ ≤ g p) →
        (f = (fun p ↦ Real.log (g p)) ∨ f = fun p ↦ h p.1 p.2) →
        Integrable (fun p ↦ Q.indicator (fun _ ↦ (1 : ℝ)) p * f p) lam2 ∧
        ∫ p, Q.indicator (fun _ ↦ (1 : ℝ)) p * f p ∂lam2 = ∫ p in Q, f p ∂lam2 := by
      intro Q f hQ hQ_ok hf_or
      have heq : (fun p ↦ Q.indicator (fun _ ↦ (1 : ℝ)) p * f p) = Q.indicator f := by
        ext p
        by_cases hp : p ∈ Q
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, one_mul]
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, zero_mul]
      rcases hf_or with rfl | rfl
      · have hint_f : Integrable (Q.indicator fun p ↦ Real.log (g p)) lam2 := by
          have hmaj : Integrable
              (fun p ↦ |Real.log c₀| + (1 / c₀) * ‖g p * Real.log (g p)‖) lam2 :=
            (integrable_const _).add (hglog_int.norm.const_mul _)
          refine hmaj.mono'
            ((Real.measurable_log.comp hg_meas).indicator hQ).aestronglyMeasurable
            (ae_of_all _ fun p ↦ ?_)
          by_cases hp : p ∈ Q
          · have hgp := (hQ_ok p hp).2
            have hnn_term : 0 ≤ (1 / c₀) * ‖g p * Real.log (g p)‖ := by positivity
            rw [Set.indicator_of_mem hp]
            by_cases hg1 : g p ≤ 1
            · rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (hc₀_pos.trans_le hgp).le hg1)]
              have hle := Real.log_le_log hc₀_pos hgp
              have hlog_le : -Real.log (g p) ≤ |Real.log c₀| := by
                linarith [neg_le_abs (Real.log c₀)]
              exact le_add_of_le_of_nonneg hlog_le hnn_term
            · push Not at hg1
              rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (hc₀_pos.trans_le hgp)]
              have h1_le : 1 ≤ g p / c₀ := (one_le_div hc₀_pos).mpr hgp
              have hmul : |Real.log (g p)| ≤ (1 / c₀) * (g p * |Real.log (g p)|) := by
                have heq' : (1 / c₀) * (g p * |Real.log (g p)|) =
                    (g p / c₀) * |Real.log (g p)| := by ring
                rw [heq']; exact le_mul_of_one_le_left (abs_nonneg _) h1_le
              exact hmul.trans (le_add_of_nonneg_left (abs_nonneg _))
          · rw [Set.indicator_of_notMem hp, norm_zero]; positivity
        rw [heq]; exact ⟨hint_f, integral_indicator hQ⟩
      · have hint_f : Integrable (Q.indicator fun p : ℝ × ℝ ↦ h p.1 p.2) lam2 :=
          Integrable.of_bound (h.continuous_uncurry.measurable.indicator hQ).aestronglyMeasurable 1
            (ae_of_all _ fun p ↦ by
              by_cases hp : p ∈ Q
              · rw [Set.indicator_of_mem hp, Real.norm_eq_abs,
                  abs_of_nonneg (h.mem_Icc_zero_one p.1 p.2).1]
                exact (h.mem_Icc_zero_one p.1 p.2).2
              · rw [Set.indicator_of_notMem hp, norm_zero]; exact zero_le_one)
        rw [heq]; exact ⟨hint_f, integral_indicator hQ⟩
    obtain ⟨il11, el11⟩ := hind_int Q11 _ (measurableSet_Icc.prod measurableSet_Icc)
      hQ11_ok (Or.inl rfl)
    obtain ⟨il22, el22⟩ := hind_int Q22 _ (measurableSet_Icc.prod measurableSet_Icc)
      hQ22_ok (Or.inl rfl)
    obtain ⟨il12, el12⟩ := hind_int Q12 _ (measurableSet_Icc.prod measurableSet_Icc)
      hQ12_ok (Or.inl rfl)
    obtain ⟨il21, el21⟩ := hind_int Q21 _ (measurableSet_Icc.prod measurableSet_Icc)
      hQ21_ok (Or.inl rfl)
    obtain ⟨ih11, eh11⟩ := hind_int Q11 _ (measurableSet_Icc.prod measurableSet_Icc)
      hQ11_ok (Or.inr rfl)
    obtain ⟨ih22, eh22⟩ := hind_int Q22 _ (measurableSet_Icc.prod measurableSet_Icc)
      hQ22_ok (Or.inr rfl)
    obtain ⟨ih12, eh12⟩ := hind_int Q12 _ (measurableSet_Icc.prod measurableSet_Icc)
      hQ12_ok (Or.inr rfl)
    obtain ⟨ih21, eh21⟩ := hind_int Q21 _ (measurableSet_Icc.prod measurableSet_Icc)
      hQ21_ok (Or.inr rfl)
    have hsplit_l : (∫ p, ψ p * Real.log (g p) ∂lam2) =
        (∫ p in Q11, Real.log (g p) ∂lam2) + (∫ p in Q22, Real.log (g p) ∂lam2) -
        (∫ p in Q12, Real.log (g p) ∂lam2) - (∫ p in Q21, Real.log (g p) ∂lam2) := by
      have hd : (fun p ↦ ψ p * Real.log (g p)) =
          fun p ↦ ((Q11.indicator (fun _ ↦ (1 : ℝ)) p * Real.log (g p) +
                    Q22.indicator (fun _ ↦ (1 : ℝ)) p * Real.log (g p)) -
                   Q12.indicator (fun _ ↦ (1 : ℝ)) p * Real.log (g p)) -
                  Q21.indicator (fun _ ↦ (1 : ℝ)) p * Real.log (g p) := by
        ext p; dsimp only [ψ]; ring
      have s1 := integral_sub ((il11.add il22).sub il12) il21
      have s2 := integral_sub (il11.add il22) il12
      have s3 := integral_add il11 il22
      dsimp only [Pi.add_apply, Pi.sub_apply] at s1 s2 s3
      rw [hd, s1, s2, s3, el11, el22, el12, el21]
    have hsplit_h : (∫ p, ψ p * h p.1 p.2 ∂lam2) =
        (∫ p in Q11, h p.1 p.2 ∂lam2) + (∫ p in Q22, h p.1 p.2 ∂lam2) -
        (∫ p in Q12, h p.1 p.2 ∂lam2) - (∫ p in Q21, h p.1 p.2 ∂lam2) := by
      have hd : (fun p ↦ ψ p * h p.1 p.2) =
          fun p ↦ ((Q11.indicator (fun _ ↦ (1 : ℝ)) p * h p.1 p.2 +
                    Q22.indicator (fun _ ↦ (1 : ℝ)) p * h p.1 p.2) -
                   Q12.indicator (fun _ ↦ (1 : ℝ)) p * h p.1 p.2) -
                  Q21.indicator (fun _ ↦ (1 : ℝ)) p * h p.1 p.2 := by
        ext p; dsimp only [ψ]; ring
      have s1 := integral_sub ((ih11.add ih22).sub ih12) ih21
      have s2 := integral_sub (ih11.add ih22) ih12
      have s3 := integral_add ih11 ih22
      dsimp only [Pi.add_apply, Pi.sub_apply] at s1 s2 s3
      rw [hd, s1, s2, s3, eh11, eh22, eh12, eh21]
    rw [hsplit_l, hsplit_h] at h0
    dsimp only [F_avg]
    linear_combination (1 / (4 * δ ^ 2)) * h0
  have hneBot : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  have hlim0 := tendsto_nhds_unique (htend_F.congr' hF_ev0) tendsto_const_nhds
  have hlog_eq : Real.log ((g (x₁, y₁) * g (x₂, y₂)) / (g (x₁, y₂) * g (x₂, y₁))) =
      Real.log (g (x₁, y₁)) + Real.log (g (x₂, y₂)) -
        Real.log (g (x₁, y₂)) - Real.log (g (x₂, y₁)) := by
    rw [Real.log_div (mul_pos hp11 hp22).ne' (mul_pos hp12 hp21).ne',
      Real.log_mul hp11.ne' hp22.ne', Real.log_mul hp12.ne' hp21.ne']
    ring
  have hrect_eq : -(h x₁ y₁ + h x₂ y₂ - h x₁ y₂ - h x₂ y₁) =
      ∫ t in y₁..y₂, ∫ s in x₁..x₂, g (s, t) := by
    rw [← h.measureReal_rect_toPermuton hx1.le hx12.le hx2.le hy1.le hy12.le hy2.le,
      hdens, measureReal_def, withDensity_apply _ (measurableSet_Icc.prod measurableSet_Icc),
      ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ hg0),
      ENNReal.toReal_ofReal
        (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ hg0 p),
      setIntegral_rect_indep hg_int hx1.le hx12.le hx2.le hy1.le hy12.le hy2.le]
  rw [hlog_eq, ← hrect_eq]
  linarith

/-- **Conjecture 3.12 (`Conjecture_positivity`, `6v_perm4.tex:512-514`)**: for any non-degenerate
grid-array datum `(x, y, I)` and parameter `r ∈ ℝ`, any maximizer `h` of `permutonEnergy r` on
`restrictedHeightSet x y I` corresponds to an absolutely continuous permuton whose density `g` is
almost everywhere bounded strictly away from `0` and `∞` on `openCellDomain x y I`. -/
def PositivityConjecture : Prop :=
  ∀ {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l) (I : Matrix (Fin k) (Fin l) Bool),
    IsNonDegenerate x.toRealGrid y.toRealGrid I →
    ∀ (r : ℝ) (h : HeightFun),
      h ∈ restrictedHeightSet x y I →
      (∀ h' ∈ restrictedHeightSet x y I, permutonEnergy r h' ≤ permutonEnergy r h) →
      ∃ (g : ℝ × ℝ → ℝ) (c C : ℝ), 0 < c ∧ c < C ∧ (∀ p, 0 ≤ g p) ∧ Measurable g ∧
        h.toPermuton.toMeasure =
          Permuton.indep.toMeasure.withDensity (fun p ↦ ENNReal.ofReal (g p)) ∧
        ∀ᵐ p ∂Permuton.indep.toMeasure, p ∈ openCellDomain x y I → c < g p ∧ g p < C

end Papers.arxiv_2408_14446
end
