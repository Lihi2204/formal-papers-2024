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

public import Papers.arxiv_2408_14446.CellAnsatz

/-!
# Smooth Solutions to Euler–Lagrange Equations: Jumps, Vertex Relation, and Möbius Structure

This module formalizes in Lean with standard axioms Propositions 4.4, 4.5, and 4.6
(`6v_perm4.tex:748-796`) of Gorin–Kenyon (`arXiv:2408.14446`):

1. **Proposition 4.4 (`proposition_jumps`, `eq_vertical_jump`, `eq_horizontal_jump`)**:
   multiplicative jump constants across grid lines and across contiguous blocks of inactive cells.
2. **Proposition 4.5 (`proposition_vertex_relation`)**: multiplicative corner cross-ratio identity
   around four active cells separated by inactive strips.
3. **Proposition 4.6 (`propositions_all_functions_moebius`, `eq_x25`)**: global continuous
   functions `φ, ψ : [0, 1] → ℝ` related to all active cell functions `(φ^{uv}, ψ^{uv})` by
   cell-wise `PGL(2, ℝ)` Möbius transformations.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped OnePoint

namespace Papers.arxiv_2408_14446

/-! ### 4. Propositions 4.4, 4.5, and 4.6: Jumps, Vertex Relation, and Möbius Equivalence -/

/-- Helper: if `g` vanishes on every inactive open cell and `I u v = false` for all `(u, v)` whose
open cell intersects `(a₁, a₂) × (b₁, b₂)` (`a₁ ≤ a₂`, `b₁ ≤ b₂` aligned with or inside grid
intervals), then `∫_{b₁}^{b₂} ∫_{a₁}^{a₂} g (s, t) = 0`. -/
private lemma integral_rect_zero_of_inactive {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {c C : ℝ} {h : HeightFun} {g : ℝ × ℝ → ℝ}
    {gCell : Fin k → Fin l → ℝ → ℝ → ℝ} (hg : IsCellContinuousDensity x y I c C h g gCell)
    {a₁ a₂ b₁ b₂ : ℝ} (ha0 : 0 ≤ a₁) (ha12 : a₁ ≤ a₂) (ha1 : a₂ ≤ 1)
    (hb0 : 0 ≤ b₁) (hb12 : b₁ ≤ b₂) (hb1 : b₂ ≤ 1)
    (hinact : ∀ u v, (Set.Ioo a₁ a₂ ×ˢ Set.Ioo b₁ b₂ ∩ cellIoo x y u v).Nonempty →
      I u v = false) :
    (∫ t in b₁..b₂, ∫ s in a₁..a₂, g (s, t)) = 0 := by
  rw [← setIntegral_rect_indep hg.integrable ha0 ha12 ha1 hb0 hb12 hb1]
  have hbd_null : Permuton.indep.toMeasure
      ((Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂) \ (Set.Ioo a₁ a₂ ×ˢ Set.Ioo b₁ b₂)) = 0 := by
    have hm : MeasurableSet
        ((Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂) \ (Set.Ioo a₁ a₂ ×ˢ Set.Ioo b₁ b₂)) :=
      (measurableSet_Icc.prod measurableSet_Icc).diff (measurableSet_Ioo.prod measurableSet_Ioo)
    rw [Permuton.indep_def, unitUniformMeasure_def, Measure.prod_restrict, ← Measure.volume_eq_prod,
      Measure.restrict_apply hm]
    refine measure_mono_null Set.inter_subset_left ?_
    have hfin : volume (Set.Ioo a₁ a₂ ×ˢ Set.Ioo b₁ b₂) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    rw [measure_sdiff (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
      (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet hfin,
      Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc, Real.volume_Ioo, Real.volume_Ioo, tsub_self]
  have hae0 : ∀ᵐ p ∂Permuton.indep.toMeasure,
      p ∈ Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂ → g p = 0 := by
    filter_upwards [compl_mem_ae_iff.mpr hbd_null,
      IsCellContinuousDensity.ae_mem_iUnion_cellIoo x y] with p hp_bd ⟨u, v, hp_uv⟩ hmem
    have hp_oo : p ∈ Set.Ioo a₁ a₂ ×ˢ Set.Ioo b₁ b₂ := by
      by_contra hno; exact hp_bd ⟨hmem, hno⟩
    have hIf := hinact u v ⟨p, hp_oo, hp_uv⟩
    rw [hg.2.2.2.2.1 u v p hp_uv,
      hg.2.2.2.2.2.1 u v hIf p (cellIoo_subset_cellIcc x y u v hp_uv)]
  rw [setIntegral_congr_ae (measurableSet_Icc.prod measurableSet_Icc)
    (hae0.mono fun _ hp hm ↦ hp hm), integral_zero]

/-- Helper extending equality of two `ContinuousOn` functions from `Set.Ioo a b` (`a < b`) to
`Set.Icc a b` via midpoint shrinking sequences. -/
private lemma continuousOn_eq_of_eqOn_Ioo {a b : ℝ} (hab : a < b) {f₁ f₂ : ℝ → ℝ}
    (h₁ : ContinuousOn f₁ (Set.Icc a b)) (h₂ : ContinuousOn f₂ (Set.Icc a b))
    (hoo : ∀ s ∈ Set.Ioo a b, f₁ s = f₂ s) :
    ∀ s ∈ Set.Icc a b, f₁ s = f₂ s := by
  intro s hs
  let seq : ℕ → ℝ := fun n ↦ s + ((a + b) / 2 - s) / ((n : ℝ) + 2)
  have hseq_oo : ∀ n : ℕ, seq n ∈ Set.Ioo a b := fun n ↦ by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
    have hrew : seq n = (s * ((n : ℝ) + 1) + (a + b) / 2) / ((n : ℝ) + 2) := by
      dsimp only [seq]; field_simp [hpos.ne']; ring
    rw [hrew]
    exact ⟨(lt_div_iff₀ hpos).mpr (by nlinarith [hs.1, hs.2, hab]),
      (div_lt_iff₀ hpos).mpr (by nlinarith [hs.1, hs.2, hab])⟩
  have htend : Tendsto seq atTop (𝓝 s) := by
    change Tendsto (fun n : ℕ ↦ s + ((a + b) / 2 - s) / ((n : ℝ) + 2)) atTop (𝓝 s)
    simpa only [add_zero] using (tendsto_const_nhds (x := s)).add
      ((tendsto_const_nhds (x := (a + b) / 2 - s)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  have htend_w : Tendsto seq atTop (𝓝[Set.Icc a b] s) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq htend
      (Eventually.of_forall fun n ↦ ⟨(hseq_oo n).1.le, (hseq_oo n).2.le⟩)
  have ht₁ : Tendsto (f₁ ∘ seq) atTop (𝓝 (f₁ s)) := (h₁ s hs).tendsto.comp htend_w
  have ht₂ : Tendsto (f₂ ∘ seq) atTop (𝓝 (f₂ s)) := (h₂ s hs).tendsto.comp htend_w
  have hfeq : f₁ ∘ seq = f₂ ∘ seq := funext fun n ↦ hoo (seq n) (hseq_oo n)
  exact tendsto_nhds_unique ht₁ (hfeq ▸ ht₂)

/-- **Proposition 4.4 (`Proposition_jumps`, `eq_vertical_jump`, `eq_horizontal_jump`,
`6v_perm4.tex:750-761`)**: multiplicative constant jumps across grid lines or inactive holes in a
column (`C_{u, v₁ → v₂} > 0`) or row (`C_{u₁ → u₂, v} > 0`). -/
theorem proposition_jumps {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {r c C : ℝ} (hc : 0 < c)
    {h : HeightFun} {g : ℝ × ℝ → ℝ} {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell)
    (hel : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 < x₁ → x₁ ≤ x₂ → x₂ < 1 → 0 < y₁ → y₁ ≤ y₂ → y₂ < 1 →
      0 < quadLimLL g x₁ y₁ → 0 < quadLimRR g x₂ y₂ →
      0 < quadLimLR g x₁ y₂ → 0 < quadLimRL g x₂ y₁ →
      Real.log ((quadLimLL g x₁ y₁ * quadLimRR g x₂ y₂) /
        (quadLimLR g x₁ y₂ * quadLimRL g x₂ y₁)) -
          2 * r * ∫ t in y₁..y₂, ∫ s in x₁..x₂, g (s, t) = 0) :
    (∀ (u : Fin k) {v₁ v₂ : Fin l}, v₁ < v₂ →
      I u v₁ = true → I u v₂ = true →
      (∀ v : Fin l, v₁ < v → v < v₂ → I u v = false) →
      ∃ C_v : ℝ, 0 < C_v ∧ ∀ s ∈ Set.Icc (x u.castSucc) (x u.succ),
        gCell u v₂ s (y v₂.castSucc) = C_v * gCell u v₁ s (y v₁.succ)) ∧
    (∀ {u₁ u₂ : Fin k} (v : Fin l), u₁ < u₂ →
      I u₁ v = true → I u₂ v = true →
      (∀ u : Fin k, u₁ < u → u < u₂ → I u v = false) →
      ∃ C_h : ℝ, 0 < C_h ∧ ∀ t ∈ Set.Icc (y v.castSucc) (y v.succ),
        gCell u₂ v (x u₂.castSucc) t = C_h * gCell u₁ v (x u₁.succ) t) := by
  refine ⟨fun u {v₁ v₂} hv12 hIv₁ hIv₂ hgap ↦ ?_, fun {u₁ u₂} v hu12 hIu₁ hIu₂ hgap ↦ ?_⟩
  · -- Vertical jump along column `u` from `y v₁.succ` to `y v₂.castSucc`.
    let s_mid := (x u.castSucc + x u.succ) / 2
    have hs_mid_oo : s_mid ∈ Set.Ioo (x u.castSucc) (x u.succ) := by
      have hlt := x.strictMono u.castSucc_lt_succ; dsimp [s_mid]; exact ⟨by linarith, by linarith⟩
    have hs_mid_cc : s_mid ∈ Set.Icc (x u.castSucc) (x u.succ) := ⟨hs_mid_oo.1.le, hs_mid_oo.2.le⟩
    have hy1_oo : y v₁.succ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt (y.mem_Icc_zero_one v₁.castSucc).1 (y.strictMono v₁.castSucc_lt_succ),
       (y.strictMono (Fin.lt_def.mpr (by
          have := Fin.lt_def.mp hv12; have := v₂.isLt; simp; omega) :
          v₁.succ < Fin.last l)).trans_eq y.apply_last⟩
    have hy2_oo : y v₂.castSucc ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨y.apply_zero ▸ y.strictMono (Fin.lt_def.mpr (by
          have := Fin.lt_def.mp hv12; simp; omega) : (0 : Fin (l + 1)) < v₂.castSucc),
       lt_of_lt_of_le (y.strictMono v₂.castSucc_lt_succ) (y.mem_Icc_zero_one v₂.succ).2⟩
    have hy12 : y v₁.succ ≤ y v₂.castSucc := y.monotone (Fin.succ_le_castSucc_iff.mpr hv12)
    have hly1 : y.leftCellIdx (y v₁.succ) hy1_oo.1 hy1_oo.2.le = v₁ := by
      obtain ⟨h1, h2⟩ := y.mem_leftCellIdx hy1_oo.1 hy1_oo.2.le
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
      · linarith [h2, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt),
          y.strictMono v₁.castSucc_lt_succ]
      · linarith [h1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
    have hry2 : y.rightCellIdx (y v₂.castSucc) hy2_oo.1.le hy2_oo.2 = v₂ := by
      obtain ⟨h1, h2⟩ := y.mem_rightCellIdx hy2_oo.1.le hy2_oo.2
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
      · linarith [h2, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
      · linarith [h1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt),
          y.strictMono v₂.castSucc_lt_succ]
    let C_v := gCell u v₂ s_mid (y v₂.castSucc) / gCell u v₁ s_mid (y v₁.succ)
    have hg1_mid_pos : 0 < gCell u v₁ s_mid (y v₁.succ) := hc.trans_le
      (hg.2.2.2.2.2.2 u v₁ hIv₁ (s_mid, y v₁.succ)
        ⟨hs_mid_cc, ⟨(y.strictMono v₁.castSucc_lt_succ).le, le_rfl⟩⟩).1
    have hg2_mid_pos : 0 < gCell u v₂ s_mid (y v₂.castSucc) := hc.trans_le
      (hg.2.2.2.2.2.2 u v₂ hIv₂ (s_mid, y v₂.castSucc)
        ⟨hs_mid_cc, ⟨le_rfl, (y.strictMono v₂.castSucc_lt_succ).le⟩⟩).1
    refine ⟨C_v, div_pos hg2_mid_pos hg1_mid_pos, ?_⟩
    -- Prove equality on `s ∈ Ioo (x u.castSucc) (x u.succ)`, then extend to `Icc` by continuity.
    have hoo_eq : ∀ s ∈ Set.Ioo (x u.castSucc) (x u.succ),
        gCell u v₂ s (y v₂.castSucc) = C_v * gCell u v₁ s (y v₁.succ) := by
      have hpair : ∀ {a₁ a₂ : ℝ},
          a₁ ∈ Set.Ioo (x u.castSucc) (x u.succ) → a₂ ∈ Set.Ioo (x u.castSucc) (x u.succ) →
          a₁ ≤ a₂ →
          gCell u v₁ a₁ (y v₁.succ) * gCell u v₂ a₂ (y v₂.castSucc) =
            gCell u v₂ a₁ (y v₂.castSucc) * gCell u v₁ a₂ (y v₁.succ) := by
        intro a₁ a₂ ha₁ ha₂ ha12
        have ha₁_oo : a₁ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_lt (x.mem_Icc_zero_one u.castSucc).1 ha₁.1,
           lt_of_lt_of_le ha₁.2 (x.mem_Icc_zero_one u.succ).2⟩
        have ha₂_oo : a₂ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_lt (x.mem_Icc_zero_one u.castSucc).1 ha₂.1,
           lt_of_lt_of_le ha₂.2 (x.mem_Icc_zero_one u.succ).2⟩
        have hlx1 : x.leftCellIdx a₁ ha₁_oo.1 ha₁_oo.2.le = u := by
          obtain ⟨h1, h2⟩ := x.mem_leftCellIdx ha₁_oo.1 ha₁_oo.2.le
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
          · linarith [h2, ha₁.1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
          · linarith [ha₁.2, h1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
        have hrx2 : x.rightCellIdx a₂ ha₂_oo.1.le ha₂_oo.2 = u := by
          obtain ⟨h1, h2⟩ := x.mem_rightCellIdx ha₂_oo.1.le ha₂_oo.2
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
          · linarith [h2, ha₂.1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
          · linarith [ha₂.2, h1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
        have hLL : quadLimLL g a₁ (y v₁.succ) = gCell u v₁ a₁ (y v₁.succ) := by
          rw [hg.quadLimLL_eq ha₁_oo hy1_oo, hlx1, hly1]
        have hRR : quadLimRR g a₂ (y v₂.castSucc) = gCell u v₂ a₂ (y v₂.castSucc) := by
          rw [hg.quadLimRR_eq ha₂_oo hy2_oo, hrx2, hry2]
        have hLR : quadLimLR g a₁ (y v₂.castSucc) = gCell u v₂ a₁ (y v₂.castSucc) := by
          rw [hg.quadLimLR_eq ha₁_oo hy2_oo, hlx1, hry2]
        have hRL : quadLimRL g a₂ (y v₁.succ) = gCell u v₁ a₂ (y v₁.succ) := by
          rw [hg.quadLimRL_eq ha₂_oo hy1_oo, hrx2, hly1]
        have hp11 := hc.trans_le (hg.2.2.2.2.2.2 u v₁ hIv₁ (a₁, y v₁.succ)
          ⟨⟨ha₁.1.le, ha₁.2.le⟩, ⟨(y.strictMono v₁.castSucc_lt_succ).le, le_rfl⟩⟩).1
        have hp22 := hc.trans_le (hg.2.2.2.2.2.2 u v₂ hIv₂ (a₂, y v₂.castSucc)
          ⟨⟨ha₂.1.le, ha₂.2.le⟩, ⟨le_rfl, (y.strictMono v₂.castSucc_lt_succ).le⟩⟩).1
        have hp12 := hc.trans_le (hg.2.2.2.2.2.2 u v₂ hIv₂ (a₁, y v₂.castSucc)
          ⟨⟨ha₁.1.le, ha₁.2.le⟩, ⟨le_rfl, (y.strictMono v₂.castSucc_lt_succ).le⟩⟩).1
        have hp21 := hc.trans_le (hg.2.2.2.2.2.2 u v₁ hIv₁ (a₂, y v₁.succ)
          ⟨⟨ha₂.1.le, ha₂.2.le⟩, ⟨(y.strictMono v₁.castSucc_lt_succ).le, le_rfl⟩⟩).1
        have hint0 : (∫ t in y v₁.succ..y v₂.castSucc, ∫ s in a₁..a₂, g (s, t)) = 0 := by
          refine integral_rect_zero_of_inactive hg ha₁_oo.1.le ha12 ha₂_oo.2.le
            hy1_oo.1.le hy12 hy2_oo.2.le fun u' v' ⟨p, ⟨hp_x, hp_y⟩, ⟨hu'_x, hv'_y⟩⟩ ↦ ?_
          have hu_eq : u' = u := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
            · linarith [hu'_x.2, ha₁.1, hp_x.1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
            · linarith [hp_x.2, ha₂.2, hu'_x.1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
          subst hu_eq
          have hv_gt : v₁ < v' := by
            by_contra hle
            linarith [hp_y.1, hv'_y.2, y.monotone (Fin.succ_le_succ_iff.mpr (le_of_not_gt hle))]
          have hv_lt : v' < v₂ := by
            by_contra hge
            linarith [hv'_y.1, hp_y.2,
              y.monotone (Fin.castSucc_le_castSucc_iff.mpr (le_of_not_gt hge))]
          exact hgap v' hv_gt hv_lt
        have heq := hel ha₁_oo.1 ha12 ha₂_oo.2 hy1_oo.1 hy12 hy2_oo.2
          (hLL ▸ hp11) (hRR ▸ hp22) (hLR ▸ hp12) (hRL ▸ hp21)
        rw [hLL, hRR, hLR, hRL, hint0, mul_zero, sub_zero] at heq
        have hexp := congrArg Real.exp heq
        rw [Real.exp_zero, Real.exp_log (div_pos (mul_pos hp11 hp22) (mul_pos hp12 hp21)),
          div_eq_one_iff_eq (mul_pos hp12 hp21).ne'] at hexp
        exact hexp
      intro s hs
      rcases le_total s s_mid with hle | hle
      · have hp := hpair hs hs_mid_oo hle
        dsimp only [C_v]; field_simp [hg1_mid_pos.ne']; linarith
      · have hp := hpair hs_mid_oo hs hle
        dsimp only [C_v]; field_simp [hg1_mid_pos.ne']; linarith
    have hcont_lhs : ContinuousOn (fun s ↦ gCell u v₂ s (y v₂.castSucc))
        (Set.Icc (x u.castSucc) (x u.succ)) :=
      (hg.2.2.2.1 u v₂).comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hs, ⟨le_rfl, (y.strictMono v₂.castSucc_lt_succ).le⟩⟩
    have hcont_rhs : ContinuousOn (fun s ↦ C_v * gCell u v₁ s (y v₁.succ))
        (Set.Icc (x u.castSucc) (x u.succ)) :=
      continuousOn_const.mul ((hg.2.2.2.1 u v₁).comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hs, ⟨(y.strictMono v₁.castSucc_lt_succ).le, le_rfl⟩⟩)
    exact continuousOn_eq_of_eqOn_Ioo (x.strictMono u.castSucc_lt_succ) hcont_lhs hcont_rhs hoo_eq
  · -- Horizontal jump along row `v` from `x u₁.succ` to `x u₂.castSucc`.
    let t_mid := (y v.castSucc + y v.succ) / 2
    have ht_mid_oo : t_mid ∈ Set.Ioo (y v.castSucc) (y v.succ) := by
      have hlt := y.strictMono v.castSucc_lt_succ; dsimp [t_mid]; exact ⟨by linarith, by linarith⟩
    have ht_mid_cc : t_mid ∈ Set.Icc (y v.castSucc) (y v.succ) := ⟨ht_mid_oo.1.le, ht_mid_oo.2.le⟩
    have hx1_oo : x u₁.succ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt (x.mem_Icc_zero_one u₁.castSucc).1 (x.strictMono u₁.castSucc_lt_succ),
       (x.strictMono (Fin.lt_def.mpr (by
          have := Fin.lt_def.mp hu12; have := u₂.isLt; simp; omega) :
          u₁.succ < Fin.last k)).trans_eq x.apply_last⟩
    have hx2_oo : x u₂.castSucc ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨x.apply_zero ▸ x.strictMono (Fin.lt_def.mpr (by
          have := Fin.lt_def.mp hu12; simp; omega) : (0 : Fin (k + 1)) < u₂.castSucc),
       lt_of_lt_of_le (x.strictMono u₂.castSucc_lt_succ) (x.mem_Icc_zero_one u₂.succ).2⟩
    have hx12 : x u₁.succ ≤ x u₂.castSucc := x.monotone (Fin.succ_le_castSucc_iff.mpr hu12)
    have hlx1 : x.leftCellIdx (x u₁.succ) hx1_oo.1 hx1_oo.2.le = u₁ := by
      obtain ⟨h1, h2⟩ := x.mem_leftCellIdx hx1_oo.1 hx1_oo.2.le
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
      · linarith [h2, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt),
          x.strictMono u₁.castSucc_lt_succ]
      · linarith [h1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
    have hrx2 : x.rightCellIdx (x u₂.castSucc) hx2_oo.1.le hx2_oo.2 = u₂ := by
      obtain ⟨h1, h2⟩ := x.mem_rightCellIdx hx2_oo.1.le hx2_oo.2
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
      · linarith [h2, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
      · linarith [h1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt),
          x.strictMono u₂.castSucc_lt_succ]
    let C_h := gCell u₂ v (x u₂.castSucc) t_mid / gCell u₁ v (x u₁.succ) t_mid
    have hg1_mid_pos : 0 < gCell u₁ v (x u₁.succ) t_mid := hc.trans_le
      (hg.2.2.2.2.2.2 u₁ v hIu₁ (x u₁.succ, t_mid)
        ⟨⟨(x.strictMono u₁.castSucc_lt_succ).le, le_rfl⟩, ht_mid_cc⟩).1
    have hg2_mid_pos : 0 < gCell u₂ v (x u₂.castSucc) t_mid := hc.trans_le
      (hg.2.2.2.2.2.2 u₂ v hIu₂ (x u₂.castSucc, t_mid)
        ⟨⟨le_rfl, (x.strictMono u₂.castSucc_lt_succ).le⟩, ht_mid_cc⟩).1
    refine ⟨C_h, div_pos hg2_mid_pos hg1_mid_pos, ?_⟩
    have hoo_eq : ∀ t ∈ Set.Ioo (y v.castSucc) (y v.succ),
        gCell u₂ v (x u₂.castSucc) t = C_h * gCell u₁ v (x u₁.succ) t := by
      have hpair : ∀ {b₁ b₂ : ℝ},
          b₁ ∈ Set.Ioo (y v.castSucc) (y v.succ) → b₂ ∈ Set.Ioo (y v.castSucc) (y v.succ) →
          b₁ ≤ b₂ →
          gCell u₁ v (x u₁.succ) b₁ * gCell u₂ v (x u₂.castSucc) b₂ =
            gCell u₁ v (x u₁.succ) b₂ * gCell u₂ v (x u₂.castSucc) b₁ := by
        intro b₁ b₂ hb₁ hb₂ hb12
        have hb₁_oo : b₁ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_lt (y.mem_Icc_zero_one v.castSucc).1 hb₁.1,
           lt_of_lt_of_le hb₁.2 (y.mem_Icc_zero_one v.succ).2⟩
        have hb₂_oo : b₂ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_lt (y.mem_Icc_zero_one v.castSucc).1 hb₂.1,
           lt_of_lt_of_le hb₂.2 (y.mem_Icc_zero_one v.succ).2⟩
        have hly1 : y.leftCellIdx b₁ hb₁_oo.1 hb₁_oo.2.le = v := by
          obtain ⟨h1, h2⟩ := y.mem_leftCellIdx hb₁_oo.1 hb₁_oo.2.le
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
          · linarith [h2, hb₁.1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
          · linarith [hb₁.2, h1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
        have hry2 : y.rightCellIdx b₂ hb₂_oo.1.le hb₂_oo.2 = v := by
          obtain ⟨h1, h2⟩ := y.mem_rightCellIdx hb₂_oo.1.le hb₂_oo.2
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
          · linarith [h2, hb₂.1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
          · linarith [hb₂.2, h1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
        have hLL : quadLimLL g (x u₁.succ) b₁ = gCell u₁ v (x u₁.succ) b₁ := by
          rw [hg.quadLimLL_eq hx1_oo hb₁_oo, hlx1, hly1]
        have hRR : quadLimRR g (x u₂.castSucc) b₂ = gCell u₂ v (x u₂.castSucc) b₂ := by
          rw [hg.quadLimRR_eq hx2_oo hb₂_oo, hrx2, hry2]
        have hLR : quadLimLR g (x u₁.succ) b₂ = gCell u₁ v (x u₁.succ) b₂ := by
          rw [hg.quadLimLR_eq hx1_oo hb₂_oo, hlx1, hry2]
        have hRL : quadLimRL g (x u₂.castSucc) b₁ = gCell u₂ v (x u₂.castSucc) b₁ := by
          rw [hg.quadLimRL_eq hx2_oo hb₁_oo, hrx2, hly1]
        have hp11 := hc.trans_le (hg.2.2.2.2.2.2 u₁ v hIu₁ (x u₁.succ, b₁)
          ⟨⟨(x.strictMono u₁.castSucc_lt_succ).le, le_rfl⟩, ⟨hb₁.1.le, hb₁.2.le⟩⟩).1
        have hp22 := hc.trans_le (hg.2.2.2.2.2.2 u₂ v hIu₂ (x u₂.castSucc, b₂)
          ⟨⟨le_rfl, (x.strictMono u₂.castSucc_lt_succ).le⟩, ⟨hb₂.1.le, hb₂.2.le⟩⟩).1
        have hp12 := hc.trans_le (hg.2.2.2.2.2.2 u₁ v hIu₁ (x u₁.succ, b₂)
          ⟨⟨(x.strictMono u₁.castSucc_lt_succ).le, le_rfl⟩, ⟨hb₂.1.le, hb₂.2.le⟩⟩).1
        have hp21 := hc.trans_le (hg.2.2.2.2.2.2 u₂ v hIu₂ (x u₂.castSucc, b₁)
          ⟨⟨le_rfl, (x.strictMono u₂.castSucc_lt_succ).le⟩, ⟨hb₁.1.le, hb₁.2.le⟩⟩).1
        have hint0 : (∫ t in b₁..b₂, ∫ s in x u₁.succ..x u₂.castSucc, g (s, t)) = 0 := by
          refine integral_rect_zero_of_inactive hg hx1_oo.1.le hx12 hx2_oo.2.le
            hb₁_oo.1.le hb12 hb₂_oo.2.le fun u' v' ⟨p, ⟨hp_x, hp_y⟩, ⟨hu'_x, hv'_y⟩⟩ ↦ ?_
          have hv_eq : v' = v := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
            · linarith [hv'_y.2, hb₁.1, hp_y.1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
            · linarith [hp_y.2, hb₂.2, hv'_y.1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
          subst hv_eq
          have hu_gt : u₁ < u' := by
            by_contra hle
            linarith [hp_x.1, hu'_x.2, x.monotone (Fin.succ_le_succ_iff.mpr (le_of_not_gt hle))]
          have hu_lt : u' < u₂ := by
            by_contra hge
            linarith [hu'_x.1, hp_x.2,
              x.monotone (Fin.castSucc_le_castSucc_iff.mpr (le_of_not_gt hge))]
          exact hgap u' hu_gt hu_lt
        have heq := hel hx1_oo.1 hx12 hx2_oo.2 hb₁_oo.1 hb12 hb₂_oo.2
          (hLL ▸ hp11) (hRR ▸ hp22) (hLR ▸ hp12) (hRL ▸ hp21)
        rw [hLL, hRR, hLR, hRL, hint0, mul_zero, sub_zero] at heq
        have hexp := congrArg Real.exp heq
        rw [Real.exp_zero, Real.exp_log (div_pos (mul_pos hp11 hp22) (mul_pos hp12 hp21)),
          div_eq_one_iff_eq (mul_pos hp12 hp21).ne'] at hexp
        exact hexp
      intro t ht
      rcases le_total t t_mid with hle | hle
      · have hp := hpair ht ht_mid_oo hle
        dsimp only [C_h]; field_simp [hg1_mid_pos.ne']; linarith
      · have hp := hpair ht_mid_oo ht hle
        dsimp only [C_h]; field_simp [hg1_mid_pos.ne']; linarith
    have hcont_lhs : ContinuousOn (fun t ↦ gCell u₂ v (x u₂.castSucc) t)
        (Set.Icc (y v.castSucc) (y v.succ)) :=
      (hg.2.2.2.1 u₂ v).comp (continuousOn_const.prodMk continuousOn_id)
        fun t ht ↦ ⟨⟨le_rfl, (x.strictMono u₂.castSucc_lt_succ).le⟩, ht⟩
    have hcont_rhs : ContinuousOn (fun t ↦ C_h * gCell u₁ v (x u₁.succ) t)
        (Set.Icc (y v.castSucc) (y v.succ)) :=
      continuousOn_const.mul ((hg.2.2.2.1 u₁ v).comp (continuousOn_const.prodMk continuousOn_id)
        fun t ht ↦ ⟨⟨(x.strictMono u₁.castSucc_lt_succ).le, le_rfl⟩, ht⟩)
    exact continuousOn_eq_of_eqOn_Ioo (y.strictMono v.castSucc_lt_succ) hcont_lhs hcont_rhs hoo_eq

/-- **Proposition 4.5 (`Proposition_vertex_relation`, `6v_perm4.tex:769-774`)**: if `u₁ < u₂` and
`v₁ < v₂` have `I u₁ v₁ = I u₁ v₂ = I u₂ v₁ = I u₂ v₂ = true` while `I u v = false` for all
`u₁ < u < u₂` and `v₁ < v < v₂`, then the corner cross-ratio equals `1`. -/
theorem proposition_vertex_relation {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {r c C : ℝ} (hc : 0 < c)
    {h : HeightFun} {g : ℝ × ℝ → ℝ} {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell)
    (hel : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 < x₁ → x₁ ≤ x₂ → x₂ < 1 → 0 < y₁ → y₁ ≤ y₂ → y₂ < 1 →
      0 < quadLimLL g x₁ y₁ → 0 < quadLimRR g x₂ y₂ →
      0 < quadLimLR g x₁ y₂ → 0 < quadLimRL g x₂ y₁ →
      Real.log ((quadLimLL g x₁ y₁ * quadLimRR g x₂ y₂) /
        (quadLimLR g x₁ y₂ * quadLimRL g x₂ y₁)) -
          2 * r * ∫ t in y₁..y₂, ∫ s in x₁..x₂, g (s, t) = 0)
    {u₁ u₂ : Fin k} {v₁ v₂ : Fin l} (hu : u₁ < u₂) (hv : v₁ < v₂)
    (h11 : I u₁ v₁ = true) (h12 : I u₁ v₂ = true)
    (h21 : I u₂ v₁ = true) (h22 : I u₂ v₂ = true)
    (hint_false : ∀ u v, u₁ < u → u < u₂ → v₁ < v → v < v₂ → I u v = false) :
    (gCell u₁ v₁ (x u₁.succ) (y v₁.succ) * gCell u₂ v₂ (x u₂.castSucc) (y v₂.castSucc)) /
      (gCell u₁ v₂ (x u₁.succ) (y v₂.castSucc) * gCell u₂ v₁ (x u₂.castSucc) (y v₁.succ)) = 1 := by
  have hx1_oo : x u₁.succ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_lt (x.mem_Icc_zero_one u₁.castSucc).1 (x.strictMono u₁.castSucc_lt_succ),
     (x.strictMono (Fin.lt_def.mpr (by
        have := Fin.lt_def.mp hu; have := u₂.isLt; simp; omega) :
        u₁.succ < Fin.last k)).trans_eq x.apply_last⟩
  have hx2_oo : x u₂.castSucc ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨x.apply_zero ▸ x.strictMono (Fin.lt_def.mpr (by
        have := Fin.lt_def.mp hu; simp; omega) : (0 : Fin (k + 1)) < u₂.castSucc),
     lt_of_lt_of_le (x.strictMono u₂.castSucc_lt_succ) (x.mem_Icc_zero_one u₂.succ).2⟩
  have hy1_oo : y v₁.succ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_lt (y.mem_Icc_zero_one v₁.castSucc).1 (y.strictMono v₁.castSucc_lt_succ),
     (y.strictMono (Fin.lt_def.mpr (by
        have := Fin.lt_def.mp hv; have := v₂.isLt; simp; omega) :
        v₁.succ < Fin.last l)).trans_eq y.apply_last⟩
  have hy2_oo : y v₂.castSucc ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨y.apply_zero ▸ y.strictMono (Fin.lt_def.mpr (by
        have := Fin.lt_def.mp hv; simp; omega) : (0 : Fin (l + 1)) < v₂.castSucc),
     lt_of_lt_of_le (y.strictMono v₂.castSucc_lt_succ) (y.mem_Icc_zero_one v₂.succ).2⟩
  have hx12 : x u₁.succ ≤ x u₂.castSucc := x.monotone (Fin.succ_le_castSucc_iff.mpr hu)
  have hy12 : y v₁.succ ≤ y v₂.castSucc := y.monotone (Fin.succ_le_castSucc_iff.mpr hv)
  have hlx1 : x.leftCellIdx (x u₁.succ) hx1_oo.1 hx1_oo.2.le = u₁ := by
    obtain ⟨h1, h2⟩ := x.mem_leftCellIdx hx1_oo.1 hx1_oo.2.le
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
    · linarith [h2, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt),
        x.strictMono u₁.castSucc_lt_succ]
    · linarith [h1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
  have hrx2 : x.rightCellIdx (x u₂.castSucc) hx2_oo.1.le hx2_oo.2 = u₂ := by
    obtain ⟨h1, h2⟩ := x.mem_rightCellIdx hx2_oo.1.le hx2_oo.2
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
    · linarith [h2, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
    · linarith [h1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt),
        x.strictMono u₂.castSucc_lt_succ]
  have hly1 : y.leftCellIdx (y v₁.succ) hy1_oo.1 hy1_oo.2.le = v₁ := by
    obtain ⟨h1, h2⟩ := y.mem_leftCellIdx hy1_oo.1 hy1_oo.2.le
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
    · linarith [h2, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt),
        y.strictMono v₁.castSucc_lt_succ]
    · linarith [h1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
  have hry2 : y.rightCellIdx (y v₂.castSucc) hy2_oo.1.le hy2_oo.2 = v₂ := by
    obtain ⟨h1, h2⟩ := y.mem_rightCellIdx hy2_oo.1.le hy2_oo.2
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
    · linarith [h2, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
    · linarith [h1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt),
        y.strictMono v₂.castSucc_lt_succ]
  have hLL : quadLimLL g (x u₁.succ) (y v₁.succ) = gCell u₁ v₁ (x u₁.succ) (y v₁.succ) := by
    rw [hg.quadLimLL_eq hx1_oo hy1_oo, hlx1, hly1]
  have hRR : quadLimRR g (x u₂.castSucc) (y v₂.castSucc) =
      gCell u₂ v₂ (x u₂.castSucc) (y v₂.castSucc) := by
    rw [hg.quadLimRR_eq hx2_oo hy2_oo, hrx2, hry2]
  have hLR : quadLimLR g (x u₁.succ) (y v₂.castSucc) =
      gCell u₁ v₂ (x u₁.succ) (y v₂.castSucc) := by
    rw [hg.quadLimLR_eq hx1_oo hy2_oo, hlx1, hry2]
  have hRL : quadLimRL g (x u₂.castSucc) (y v₁.succ) =
      gCell u₂ v₁ (x u₂.castSucc) (y v₁.succ) := by
    rw [hg.quadLimRL_eq hx2_oo hy1_oo, hrx2, hly1]
  have hp11 := hc.trans_le (hg.2.2.2.2.2.2 u₁ v₁ h11 (x u₁.succ, y v₁.succ)
    ⟨⟨(x.strictMono u₁.castSucc_lt_succ).le, le_rfl⟩,
     ⟨(y.strictMono v₁.castSucc_lt_succ).le, le_rfl⟩⟩).1
  have hp22 := hc.trans_le (hg.2.2.2.2.2.2 u₂ v₂ h22 (x u₂.castSucc, y v₂.castSucc)
    ⟨⟨le_rfl, (x.strictMono u₂.castSucc_lt_succ).le⟩,
     ⟨le_rfl, (y.strictMono v₂.castSucc_lt_succ).le⟩⟩).1
  have hp12 := hc.trans_le (hg.2.2.2.2.2.2 u₁ v₂ h12 (x u₁.succ, y v₂.castSucc)
    ⟨⟨(x.strictMono u₁.castSucc_lt_succ).le, le_rfl⟩,
     ⟨le_rfl, (y.strictMono v₂.castSucc_lt_succ).le⟩⟩).1
  have hp21 := hc.trans_le (hg.2.2.2.2.2.2 u₂ v₁ h21 (x u₂.castSucc, y v₁.succ)
    ⟨⟨le_rfl, (x.strictMono u₂.castSucc_lt_succ).le⟩,
     ⟨(y.strictMono v₁.castSucc_lt_succ).le, le_rfl⟩⟩).1
  have hint0 :
      (∫ t in y v₁.succ..y v₂.castSucc, ∫ s in x u₁.succ..x u₂.castSucc, g (s, t)) = 0 := by
    refine integral_rect_zero_of_inactive hg hx1_oo.1.le hx12 hx2_oo.2.le
      hy1_oo.1.le hy12 hy2_oo.2.le fun u' v' ⟨p, ⟨hp_x, hp_y⟩, ⟨hu'_x, hv'_y⟩⟩ ↦ ?_
    have hu_gt : u₁ < u' := by
      by_contra hle
      linarith [hp_x.1, hu'_x.2, x.monotone (Fin.succ_le_succ_iff.mpr (le_of_not_gt hle))]
    have hu_lt : u' < u₂ := by
      by_contra hge
      linarith [hu'_x.1, hp_x.2, x.monotone (Fin.castSucc_le_castSucc_iff.mpr (le_of_not_gt hge))]
    have hv_gt : v₁ < v' := by
      by_contra hle
      linarith [hp_y.1, hv'_y.2, y.monotone (Fin.succ_le_succ_iff.mpr (le_of_not_gt hle))]
    have hv_lt : v' < v₂ := by
      by_contra hge
      linarith [hv'_y.1, hp_y.2, y.monotone (Fin.castSucc_le_castSucc_iff.mpr (le_of_not_gt hge))]
    exact hint_false u' v' hu_gt hu_lt hv_gt hv_lt
  have heq := hel hx1_oo.1 hx12 hx2_oo.2 hy1_oo.1 hy12 hy2_oo.2
    (hLL ▸ hp11) (hRR ▸ hp22) (hLR ▸ hp12) (hRL ▸ hp21)
  rw [hLL, hRR, hLR, hRL, hint0, mul_zero, sub_zero] at heq
  have hexp := congrArg Real.exp heq
  rwa [Real.exp_zero, Real.exp_log (div_pos (mul_pos hp11 hp22) (mul_pos hp12 hp21))] at hexp

/-- Helper: if two `C¹` functions `φ₁, φ₂` on `[a₀, a₁]` (`a₀ ≤ a₁`) satisfy
`d₂ * deriv φ₂ s / (φ₂ s - q₂) ^ 2 = d₁ * deriv φ₁ s / (φ₁ s - q₁) ^ 2` with `d₁ ≠ 0`, `d₂ ≠ 0`,
`φ₁ s ≠ q₁`, `φ₂ s ≠ q₂` on `[a₀, a₁]`, then `φ₂` is a real `MoebiusCoeff` transform of `φ₁` on
`[a₀, a₁]` (`eq_x25`–`6v_perm4.tex:794`). -/
theorem exists_moebius_of_ansatz_jump {a₀ a₁ d₁ d₂ q₁ q₂ : ℝ} (_ha : a₀ ≤ a₁)
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : Differentiable ℝ φ₁) (hφ₂ : Differentiable ℝ φ₂)
    (hne₁ : ∀ s ∈ Set.Icc a₀ a₁, φ₁ s ≠ q₁) (hne₂ : ∀ s ∈ Set.Icc a₀ a₁, φ₂ s ≠ q₂)
    (heq : ∀ s ∈ Set.Icc a₀ a₁,
      d₂ * deriv φ₂ s / (φ₂ s - q₂) ^ 2 = d₁ * deriv φ₁ s / (φ₁ s - q₁) ^ 2) :
    ∃ M : MoebiusCoeff, ∀ s ∈ Set.Icc a₀ a₁,
      M.c * φ₁ s + M.d ≠ 0 ∧ φ₂ s = (M.a * φ₁ s + M.b) / (M.c * φ₁ s + M.d) := by
  let F₁ : ℝ → ℝ := fun s ↦ d₁ / (φ₁ s - q₁)
  let F₂ : ℝ → ℝ := fun s ↦ d₂ / (φ₂ s - q₂)
  let D : ℝ → ℝ := fun s ↦ F₂ s - F₁ s
  have hD_cont : ContinuousOn D (Set.Icc a₀ a₁) :=
    (continuousOn_const.div (hφ₂.continuous.continuousOn.sub continuousOn_const)
      fun s hs ↦ sub_ne_zero.mpr (hne₂ s hs)).sub
    (continuousOn_const.div (hφ₁.continuous.continuousOn.sub continuousOn_const)
      fun s hs ↦ sub_ne_zero.mpr (hne₁ s hs))
  have hD_deriv0 : ∀ s ∈ Set.Ico a₀ a₁, HasDerivWithinAt D 0 (Set.Ici s) s := by
    intro s hs
    have hs_cc : s ∈ Set.Icc a₀ a₁ := ⟨hs.1, hs.2.le⟩
    have hsub1 : φ₁ s - q₁ ≠ 0 := sub_ne_zero.mpr (hne₁ s hs_cc)
    have hsub2 : φ₂ s - q₂ ≠ 0 := sub_ne_zero.mpr (hne₂ s hs_cc)
    have hdF₁ : HasDerivAt F₁ (-(d₁ * deriv φ₁ s) / (φ₁ s - q₁) ^ 2) s := by
      have h1 : HasDerivAt (fun x ↦ φ₁ x - q₁) (deriv φ₁ s) s :=
        hφ₁.differentiableAt.hasDerivAt.sub_const q₁
      convert (hasDerivAt_const s d₁).div h1 hsub1 using 1; ring
    have hdF₂ : HasDerivAt F₂ (-(d₂ * deriv φ₂ s) / (φ₂ s - q₂) ^ 2) s := by
      have h1 : HasDerivAt (fun x ↦ φ₂ x - q₂) (deriv φ₂ s) s :=
        hφ₂.differentiableAt.hasDerivAt.sub_const q₂
      convert (hasDerivAt_const s d₂).div h1 hsub2 using 1; ring
    have hdD := hdF₂.sub hdF₁
    have h0 : -(d₂ * deriv φ₂ s) / (φ₂ s - q₂) ^ 2 - -(d₁ * deriv φ₁ s) / (φ₁ s - q₁) ^ 2 = 0 := by
      have h := heq s hs_cc; linarith [show -(d₂ * deriv φ₂ s) / (φ₂ s - q₂) ^ 2 =
        -(d₂ * deriv φ₂ s / (φ₂ s - q₂) ^ 2) by ring,
        show -(d₁ * deriv φ₁ s) / (φ₁ s - q₁) ^ 2 = -(d₁ * deriv φ₁ s / (φ₁ s - q₁) ^ 2) by ring]
    rw [h0] at hdD
    exact hdD.hasDerivWithinAt
  let E : ℝ → ℝ := fun s ↦ F₁ s - F₂ s
  have hE_cont : ContinuousOn E (Set.Icc a₀ a₁) :=
    (continuousOn_const.div (hφ₁.continuous.continuousOn.sub continuousOn_const)
      fun s hs ↦ sub_ne_zero.mpr (hne₁ s hs)).sub
    (continuousOn_const.div (hφ₂.continuous.continuousOn.sub continuousOn_const)
      fun s hs ↦ sub_ne_zero.mpr (hne₂ s hs))
  have hE_deriv0 : ∀ s ∈ Set.Ico a₀ a₁, HasDerivWithinAt E 0 (Set.Ici s) s := by
    intro s hs
    have hs_cc : s ∈ Set.Icc a₀ a₁ := ⟨hs.1, hs.2.le⟩
    have hsub1 : φ₁ s - q₁ ≠ 0 := sub_ne_zero.mpr (hne₁ s hs_cc)
    have hsub2 : φ₂ s - q₂ ≠ 0 := sub_ne_zero.mpr (hne₂ s hs_cc)
    have hdF₁ : HasDerivAt F₁ (-(d₁ * deriv φ₁ s) / (φ₁ s - q₁) ^ 2) s := by
      have h1 : HasDerivAt (fun x ↦ φ₁ x - q₁) (deriv φ₁ s) s :=
        hφ₁.differentiableAt.hasDerivAt.sub_const q₁
      convert (hasDerivAt_const s d₁).div h1 hsub1 using 1; ring
    have hdF₂ : HasDerivAt F₂ (-(d₂ * deriv φ₂ s) / (φ₂ s - q₂) ^ 2) s := by
      have h1 : HasDerivAt (fun x ↦ φ₂ x - q₂) (deriv φ₂ s) s :=
        hφ₂.differentiableAt.hasDerivAt.sub_const q₂
      convert (hasDerivAt_const s d₂).div h1 hsub2 using 1; ring
    have hdE := hdF₁.sub hdF₂
    have h0 : -(d₁ * deriv φ₁ s) / (φ₁ s - q₁) ^ 2 - -(d₂ * deriv φ₂ s) / (φ₂ s - q₂) ^ 2 = 0 := by
      have h := heq s hs_cc; linarith [show -(d₂ * deriv φ₂ s) / (φ₂ s - q₂) ^ 2 =
        -(d₂ * deriv φ₂ s / (φ₂ s - q₂) ^ 2) by ring,
        show -(d₁ * deriv φ₁ s) / (φ₁ s - q₁) ^ 2 = -(d₁ * deriv φ₁ s / (φ₁ s - q₁) ^ 2) by ring]
    rw [h0] at hdE
    exact hdE.hasDerivWithinAt
  have hD_const : ∀ s ∈ Set.Icc a₀ a₁, D s = D a₀ := by
    intro s hs
    have hle1 : D s ≤ D a₀ := image_le_of_deriv_right_le_deriv_boundary
      (f := D) (f' := fun _ ↦ 0) (B := fun _ ↦ D a₀) (B' := fun _ ↦ 0)
      hD_cont hD_deriv0 le_rfl continuousOn_const
      (fun t _ ↦ (hasDerivAt_const t (D a₀)).hasDerivWithinAt) (fun _ _ ↦ le_rfl) hs
    have hle2 : E s ≤ E a₀ := image_le_of_deriv_right_le_deriv_boundary
      (f := E) (f' := fun _ ↦ 0) (B := fun _ ↦ E a₀) (B' := fun _ ↦ 0)
      hE_cont hE_deriv0 le_rfl continuousOn_const
      (fun t _ ↦ (hasDerivAt_const t (E a₀)).hasDerivWithinAt) (fun _ _ ↦ le_rfl) hs
    dsimp only [D, E] at hle1 hle2 ⊢
    linarith
  let C₅ := D a₀
  let M : MoebiusCoeff :=
    { a := q₂ * C₅ + d₂
      b := q₂ * d₁ - q₁ * q₂ * C₅ - d₂ * q₁
      c := C₅
      d := d₁ - C₅ * q₁
      det_ne_zero := by
        have h : (q₂ * C₅ + d₂) * (d₁ - C₅ * q₁) - (q₂ * d₁ - q₁ * q₂ * C₅ - d₂ * q₁) * C₅ =
            d₁ * d₂ := by ring
        rw [h]; exact mul_ne_zero hd₁ hd₂ }
  refine ⟨M, fun s hs ↦ ?_⟩
  have hrel : d₂ / (φ₂ s - q₂) = d₁ / (φ₁ s - q₁) + C₅ := by
    have h := hD_const s hs; dsimp [D, F₁, F₂, C₅] at h ⊢; linarith
  have hsub1 : φ₁ s - q₁ ≠ 0 := sub_ne_zero.mpr (hne₁ s hs)
  have hsub2 : φ₂ s - q₂ ≠ 0 := sub_ne_zero.mpr (hne₂ s hs)
  have hrhs_ne : d₁ / (φ₁ s - q₁) + C₅ ≠ 0 := by
    rw [← hrel]; exact div_ne_zero hd₂ hsub2
  have hden_eq : M.c * φ₁ s + M.d = (φ₁ s - q₁) * (d₁ / (φ₁ s - q₁) + C₅) := by
    dsimp [M]; field_simp [hsub1]; ring
  have hden_ne : M.c * φ₁ s + M.d ≠ 0 := by
    rw [hden_eq]; exact mul_ne_zero hsub1 hrhs_ne
  refine ⟨hden_ne, ?_⟩
  have hcross : d₂ * (φ₁ s - q₁) = (M.c * φ₁ s + M.d) * (φ₂ s - q₂) := by
    have h1 := (div_eq_iff hsub2).mp hrel
    rw [hden_eq]
    linear_combination (φ₁ s - q₁) * h1
  rw [eq_div_iff hden_ne]
  dsimp only [M] at hcross ⊢
  linear_combination -hcross

/-- **Proposition 4.6 (`Propositions_all_functions_Moebius`, `6v_perm4.tex:778-795`)**:
for any `r ≠ 0`, `0 < c`, and any smooth EL solution `(h, g, gCell)` with cell functions
`(φCell, ψCell)` from `proposition_two_functions`, there exist continuous functions
`φ, ψ : ℝ → ℝ` and Möbius matrices `M₁, M₂ : Fin k → Fin l → MoebiusCoeff` such that on every
active cell `I u v = true`, `φCell u v` is `M₁ u v` applied to `φ` on `[x_{u-1}, x_u]` and
`ψCell u v` is `M₂ u v` applied to `ψ` on `[y_{v-1}, y_v]`. -/
theorem propositions_all_functions_moebius {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {r c C : ℝ} (hr : r ≠ 0) (hc : 0 < c)
    {h : HeightFun} {g : ℝ × ℝ → ℝ} {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell)
    (hel : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 < x₁ → x₁ ≤ x₂ → x₂ < 1 → 0 < y₁ → y₁ ≤ y₂ → y₂ < 1 →
      0 < quadLimLL g x₁ y₁ → 0 < quadLimRR g x₂ y₂ →
      0 < quadLimLR g x₁ y₂ → 0 < quadLimRL g x₂ y₁ →
      Real.log ((quadLimLL g x₁ y₁ * quadLimRR g x₂ y₂) /
        (quadLimLR g x₁ y₂ * quadLimRL g x₂ y₁)) -
          2 * r * ∫ t in y₁..y₂, ∫ s in x₁..x₂, g (s, t) = 0) :
    ∃ (φCell ψCell : Fin k → Fin l → ℝ → ℝ) (φ ψ : ℝ → ℝ)
      (M₁ M₂ : Fin k → Fin l → MoebiusCoeff),
      ContinuousOn φ (Set.Icc 0 1) ∧ ContinuousOn ψ (Set.Icc 0 1) ∧
      (∀ u v, ∀ s ∈ Set.Icc (x u.castSucc) (x u.succ), ∀ t ∈ Set.Icc (y v.castSucc) (y v.succ),
        φCell u v s ≠ ψCell u v t ∧
          gCell u v s t = -(1 / r) * (deriv (φCell u v) s * deriv (ψCell u v) t) /
            (φCell u v s - ψCell u v t) ^ 2) ∧
      (∀ u v, I u v = true →
        (∀ s ∈ Set.Icc (x u.castSucc) (x u.succ),
          (M₁ u v).c * φ s + (M₁ u v).d ≠ 0 ∧
            φCell u v s = ((M₁ u v).a * φ s + (M₁ u v).b) / ((M₁ u v).c * φ s + (M₁ u v).d)) ∧
        (∀ t ∈ Set.Icc (y v.castSucc) (y v.succ),
          (M₂ u v).c * ψ t + (M₂ u v).d ≠ 0 ∧
            ψCell u v t = ((M₂ u v).a * ψ t + (M₂ u v).b) / ((M₂ u v).c * ψ t + (M₂ u v).d))) := by
  classical
  obtain ⟨φCell, ψCell, hdiff, hderiv_ne, hans⟩ := proposition_two_functions hr hc hg hel
  obtain ⟨hjmp_v, hjmp_h⟩ := proposition_jumps hc hg hel
  -- Step 1: Within each column `u`, relate any active `φCell u v` to `φCell u v₀`
  -- by strong induction on `v.val` using `hjmp_v` and `exists_moebius_of_ansatz_jump`.
  have hcol_rel : ∀ (u : Fin k) (v₀ v : Fin l), v₀ ≤ v → I u v₀ = true → I u v = true →
      ∃ M : MoebiusCoeff, ∀ s ∈ Set.Icc (x u.castSucc) (x u.succ),
        M.c * φCell u v₀ s + M.d ≠ 0 ∧
          φCell u v s = (M.a * φCell u v₀ s + M.b) / (M.c * φCell u v₀ s + M.d) := by
    intro u v₀ v
    generalize hn : v.val = n
    induction n using Nat.strong_induction_on generalizing v with
    | _ n ihn =>
      intro hv₀ hIv₀ hIv
      by_cases heq : v₀ = v
      · subst heq
        exact ⟨MoebiusCoeff.id, fun s _ ↦ ⟨by simp, by simp⟩⟩
      · have hlt : v₀ < v := lt_of_le_of_ne hv₀ heq
        let S_prev := Finset.univ.filter fun w : Fin l ↦ w < v ∧ I u w = true
        have hS_ne : S_prev.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hIv₀⟩⟩
        let v₁ := S_prev.max' hS_ne
        obtain ⟨hv₁_lt, hIv₁⟩ := (Finset.mem_filter.mp (Finset.max'_mem S_prev hS_ne)).2
        have hv₀_v₁ : v₀ ≤ v₁ :=
          Finset.le_max' S_prev v₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hIv₀⟩)
        have hgap : ∀ w : Fin l, v₁ < w → w < v → I u w = false := by
          intro w hw1 hw2
          by_contra hIw
          have ht : I u w = true := Bool.eq_true_of_not_eq_false hIw
          have hm : w ≤ v₁ := Finset.le_max' S_prev w
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2, ht⟩)
          exact not_lt_of_ge hm hw1
        obtain ⟨M₁₀, hM₁₀⟩ := ihn v₁.val (hn ▸ hv₁_lt) v₁ rfl hv₀_v₁ hIv₀ hIv₁
        obtain ⟨C_v, hCv_pos, hjmp⟩ := hjmp_v u hv₁_lt hIv₁ hIv hgap
        have hdψ₁ := (hderiv_ne u v₁ hIv₁).2 (y v₁.succ)
          ⟨(y.strictMono v₁.castSucc_lt_succ).le, le_rfl⟩
        have hdψ₂ := (hderiv_ne u v hIv).2 (y v.castSucc)
          ⟨le_rfl, (y.strictMono v.castSucc_lt_succ).le⟩
        obtain ⟨M₂₁, hM₂₁⟩ := exists_moebius_of_ansatz_jump
          (x.strictMono u.castSucc_lt_succ).le (mul_ne_zero hCv_pos.ne' hdψ₁) hdψ₂
          (hdiff u v₁).1 (hdiff u v).1
          (fun s hs ↦ (hans u v₁ s hs (y v₁.succ)
            ⟨(y.strictMono v₁.castSucc_lt_succ).le, le_rfl⟩).1)
          (fun s hs ↦ (hans u v s hs (y v.castSucc)
            ⟨le_rfl, (y.strictMono v.castSucc_lt_succ).le⟩).1)
          (fun s hs ↦ by
            have ha1 := (hans u v₁ s hs (y v₁.succ)
              ⟨(y.strictMono v₁.castSucc_lt_succ).le, le_rfl⟩).2
            have ha2 := (hans u v s hs (y v.castSucc)
              ⟨le_rfl, (y.strictMono v.castSucc_lt_succ).le⟩).2
            have hj := hjmp s hs
            have h1 : -(1 / r) * (deriv (φCell u v) s * deriv (ψCell u v) (y v.castSucc)) /
                (φCell u v s - ψCell u v (y v.castSucc)) ^ 2 =
                C_v * (-(1 / r) * (deriv (φCell u v₁) s * deriv (ψCell u v₁) (y v₁.succ)) /
                (φCell u v₁ s - ψCell u v₁ (y v₁.succ)) ^ 2) := by
              rw [← ha1, ← ha2, hj]
            have hmr := congrArg (fun z ↦ -r * z) h1
            field_simp [hr] at hmr ⊢
            linarith)
        refine ⟨M₂₁.mul M₁₀, fun s hs ↦ ?_⟩
        obtain ⟨hden1, heq1⟩ := hM₁₀ s hs
        obtain ⟨hden2, heq2⟩ := hM₂₁ s hs
        have hden_comp : (M₂₁.mul M₁₀).c * φCell u v₀ s + (M₂₁.mul M₁₀).d =
            (M₁₀.c * φCell u v₀ s + M₁₀.d) * (M₂₁.c * φCell u v₁ s + M₂₁.d) := by
          rw [heq1]
          simp only [MoebiusCoeff.mul_c, MoebiusCoeff.mul_d]
          field_simp [hden1]; ring
        have hc_ne : (M₂₁.mul M₁₀).c * φCell u v₀ s + (M₂₁.mul M₁₀).d ≠ 0 :=
          hden_comp ▸ mul_ne_zero hden1 hden2
        refine ⟨hc_ne, ?_⟩
        have hact : (M₂₁.mul M₁₀).act (φCell u v₀ s) = (φCell u v s : OnePoint ℝ) := by
          rw [MoebiusCoeff.act_mul, M₁₀.act_coe_of_ne_zero hden1, ← heq1,
            M₂₁.act_coe_of_ne_zero hden2, ← heq2]
        rw [(M₂₁.mul M₁₀).act_coe_of_ne_zero hc_ne] at hact
        exact (OnePoint.coe_eq_coe.mp hact).symm
  -- Step 2: Within each row `v`, relate any active `ψCell u v` to `ψCell u₀ v`.
  have hrow_rel : ∀ (v : Fin l) (u₀ u : Fin k), u₀ ≤ u → I u₀ v = true → I u v = true →
      ∃ M : MoebiusCoeff, ∀ t ∈ Set.Icc (y v.castSucc) (y v.succ),
        M.c * ψCell u₀ v t + M.d ≠ 0 ∧
          ψCell u v t = (M.a * ψCell u₀ v t + M.b) / (M.c * ψCell u₀ v t + M.d) := by
    intro v u₀ u
    generalize hn : u.val = n
    induction n using Nat.strong_induction_on generalizing u with
    | _ n ihn =>
      intro hu₀ hIu₀ hIu
      by_cases heq : u₀ = u
      · subst heq
        exact ⟨MoebiusCoeff.id, fun t _ ↦ ⟨by simp, by simp⟩⟩
      · have hlt : u₀ < u := lt_of_le_of_ne hu₀ heq
        let S_prev := Finset.univ.filter fun w : Fin k ↦ w < u ∧ I w v = true
        have hS_ne : S_prev.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hIu₀⟩⟩
        let u₁ := S_prev.max' hS_ne
        obtain ⟨hu₁_lt, hIu₁⟩ := (Finset.mem_filter.mp (Finset.max'_mem S_prev hS_ne)).2
        have hu₀_u₁ : u₀ ≤ u₁ :=
          Finset.le_max' S_prev u₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hIu₀⟩)
        have hgap : ∀ w : Fin k, u₁ < w → w < u → I w v = false := by
          intro w hw1 hw2
          by_contra hIw
          have ht : I w v = true := Bool.eq_true_of_not_eq_false hIw
          exact not_lt_of_ge (Finset.le_max' S_prev w
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2, ht⟩)) hw1
        obtain ⟨M₁₀, hM₁₀⟩ := ihn u₁.val (hn ▸ hu₁_lt) u₁ rfl hu₀_u₁ hIu₀ hIu₁
        obtain ⟨C_h, hCh_pos, hjmp⟩ := hjmp_h v hu₁_lt hIu₁ hIu hgap
        have hdφ₁ := (hderiv_ne u₁ v hIu₁).1 (x u₁.succ)
          ⟨(x.strictMono u₁.castSucc_lt_succ).le, le_rfl⟩
        have hdφ₂ := (hderiv_ne u v hIu).1 (x u.castSucc)
          ⟨le_rfl, (x.strictMono u.castSucc_lt_succ).le⟩
        obtain ⟨M₂₁, hM₂₁⟩ := exists_moebius_of_ansatz_jump
          (y.strictMono v.castSucc_lt_succ).le (mul_ne_zero hCh_pos.ne' hdφ₁) hdφ₂
          (hdiff u₁ v).2.2.1 (hdiff u v).2.2.1
          (fun t ht ↦ (hans u₁ v (x u₁.succ)
            ⟨(x.strictMono u₁.castSucc_lt_succ).le, le_rfl⟩ t ht).1.symm)
          (fun t ht ↦ (hans u v (x u.castSucc)
            ⟨le_rfl, (x.strictMono u.castSucc_lt_succ).le⟩ t ht).1.symm)
          (fun t ht ↦ by
            have ha1 := (hans u₁ v (x u₁.succ)
              ⟨(x.strictMono u₁.castSucc_lt_succ).le, le_rfl⟩ t ht).2
            have ha2 := (hans u v (x u.castSucc)
              ⟨le_rfl, (x.strictMono u.castSucc_lt_succ).le⟩ t ht).2
            have hj := hjmp t ht
            have h1 : -(1 / r) * (deriv (φCell u v) (x u.castSucc) * deriv (ψCell u v) t) /
                (φCell u v (x u.castSucc) - ψCell u v t) ^ 2 =
                C_h * (-(1 / r) * (deriv (φCell u₁ v) (x u₁.succ) * deriv (ψCell u₁ v) t) /
                (φCell u₁ v (x u₁.succ) - ψCell u₁ v t) ^ 2) := by
              rw [← ha1, ← ha2, hj]
            have hmr := congrArg (fun z ↦ -r * z) h1
            have hsq1 : (ψCell u₁ v t - φCell u₁ v (x u₁.succ)) ^ 2 =
                (φCell u₁ v (x u₁.succ) - ψCell u₁ v t) ^ 2 := by ring
            have hsq2 : (ψCell u v t - φCell u v (x u.castSucc)) ^ 2 =
                (φCell u v (x u.castSucc) - ψCell u v t) ^ 2 := by ring
            rw [hsq1, hsq2]
            field_simp [hr] at hmr ⊢
            linarith)
        refine ⟨M₂₁.mul M₁₀, fun t ht ↦ ?_⟩
        obtain ⟨hden1, heq1⟩ := hM₁₀ t ht
        obtain ⟨hden2, heq2⟩ := hM₂₁ t ht
        have hden_comp : (M₂₁.mul M₁₀).c * ψCell u₀ v t + (M₂₁.mul M₁₀).d =
            (M₁₀.c * ψCell u₀ v t + M₁₀.d) * (M₂₁.c * ψCell u₁ v t + M₂₁.d) := by
          rw [heq1]
          simp only [MoebiusCoeff.mul_c, MoebiusCoeff.mul_d]
          field_simp [hden1]; ring
        have hc_ne : (M₂₁.mul M₁₀).c * ψCell u₀ v t + (M₂₁.mul M₁₀).d ≠ 0 :=
          hden_comp ▸ mul_ne_zero hden1 hden2
        refine ⟨hc_ne, ?_⟩
        have hact : (M₂₁.mul M₁₀).act (ψCell u₀ v t) = (ψCell u v t : OnePoint ℝ) := by
          rw [MoebiusCoeff.act_mul, M₁₀.act_coe_of_ne_zero hden1, ← heq1,
            M₂₁.act_coe_of_ne_zero hden2, ← heq2]
        rw [(M₂₁.mul M₁₀).act_coe_of_ne_zero hc_ne] at hact
        exact (OnePoint.coe_eq_coe.mp hact).symm
  -- Step 2: Stitch the reference functions `f_col u` (`u : Fin k`) and `f_row v` (`v : Fin l`)
  -- continuously across `[0, 1]` by cumulative endpoint shifts!
  let f_col : Fin k → ℝ → ℝ := fun u s ↦
    if hex : ∃ v : Fin l, I u v = true then
      let v_min := (Finset.univ.filter fun v : Fin l ↦ I u v = true).min'
        ⟨Classical.choose hex, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec hex⟩⟩
      φCell u v_min s
    else s
  let f_row : Fin l → ℝ → ℝ := fun v t ↦
    if hex : ∃ u : Fin k, I u v = true then
      let u_min := (Finset.univ.filter fun u : Fin k ↦ I u v = true).min'
        ⟨Classical.choose hex, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec hex⟩⟩
      ψCell u_min v t
    else t
  have hf_col_cont : ∀ u : Fin k, Continuous (f_col u) := fun u ↦ by
    dsimp only [f_col]
    split_ifs with hex
    · exact (hdiff u _).1.continuous
    · exact continuous_id
  have hf_row_cont : ∀ v : Fin l, Continuous (f_row v) := fun v ↦ by
    dsimp only [f_row]
    split_ifs with hex
    · exact (hdiff _ v).2.2.1.continuous
    · exact continuous_id
  -- Stitch column representatives into a globally continuous `φ : ℝ → ℝ` via shifts.
  let shift_col : Fin k → ℝ := fun u ↦
    (∑ w ∈ Finset.univ.filter (· < u), (f_col w (x w.succ) - f_col w (x w.castSucc))) -
      f_col u (x u.castSucc)
  let shift_row : Fin l → ℝ := fun v ↦
    (∑ w ∈ Finset.univ.filter (· < v), (f_row w (y w.succ) - f_row w (y w.castSucc))) -
      f_row v (y v.castSucc)
  -- Clamped-sum construction: on `[x u₀.castSucc, x u₀.succ]`, terms `w < u₀` contribute
  -- constant increments, `w = u₀` gives `f_col u₀ s - f_col u₀ (x u₀.castSucc)`, `w > u₀` give `0`.
  let φ : ℝ → ℝ := fun s ↦
    ∑ w : Fin k, (f_col w (max (x w.castSucc) (min (x w.succ) s)) - f_col w (x w.castSucc))
  let ψ : ℝ → ℝ := fun t ↦
    ∑ w : Fin l, (f_row w (max (y w.castSucc) (min (y w.succ) t)) - f_row w (y w.castSucc))
  have hcont_sum : ∀ {ι : Type} (S : Finset ι) (F : ι → ℝ → ℝ),
      (∀ i ∈ S, Continuous (F i)) → Continuous (fun z ↦ ∑ i ∈ S, F i z) := by
    classical
    intro ι S F
    induction S using Finset.induction with
    | empty => intro _; simpa using continuous_const
    | insert a S haS ih =>
      intro hF
      have h1 := hF a (Finset.mem_insert_self a S)
      have h2 := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      have hadd : Continuous (fun z ↦ F a z + ∑ i ∈ S, F i z) := h1.add h2
      simpa only [Finset.sum_insert haS] using hadd
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
    dsimp only [φ]
    exact (hcont_sum (Finset.univ : Finset (Fin k))
      (fun (w : Fin k) s ↦
        f_col w (max (x w.castSucc) (min (x w.succ) s)) - f_col w (x w.castSucc))
      fun w _ ↦ by
        have hc1 : Continuous (fun s : ℝ ↦ max (x w.castSucc) (min (x w.succ) s)) :=
          continuous_const.max (continuous_const.min continuous_id)
        have hc2 : Continuous (fun s : ℝ ↦ f_col w (max (x w.castSucc) (min (x w.succ) s))) :=
          (hf_col_cont w).comp hc1
        have hc3 : Continuous (fun s : ℝ ↦
            f_col w (max (x w.castSucc) (min (x w.succ) s)) + (-f_col w (x w.castSucc))) :=
          hc2.add continuous_const
        simpa only [sub_eq_add_neg] using hc3).continuousOn
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) := by
    dsimp only [ψ]
    exact (hcont_sum (Finset.univ : Finset (Fin l))
      (fun (w : Fin l) t ↦
        f_row w (max (y w.castSucc) (min (y w.succ) t)) - f_row w (y w.castSucc))
      fun w _ ↦ by
        have hc1 : Continuous (fun t : ℝ ↦ max (y w.castSucc) (min (y w.succ) t)) :=
          continuous_const.max (continuous_const.min continuous_id)
        have hc2 : Continuous (fun t : ℝ ↦ f_row w (max (y w.castSucc) (min (y w.succ) t))) :=
          (hf_row_cont w).comp hc1
        have hc3 : Continuous (fun t : ℝ ↦
            f_row w (max (y w.castSucc) (min (y w.succ) t)) + (-f_row w (y w.castSucc))) :=
          hc2.add continuous_const
        simpa only [sub_eq_add_neg] using hc3).continuousOn
  have hφ_on_cell : ∀ (u : Fin k), ∀ s ∈ Set.Icc (x u.castSucc) (x u.succ),
      f_col u s = φ s - shift_col u := by
    intro u s hs
    dsimp only [φ, shift_col]
    have hsplit : (∑ w : Fin k,
        (f_col w (max (x w.castSucc) (min (x w.succ) s)) - f_col w (x w.castSucc))) =
        (∑ w ∈ Finset.univ.filter (· < u), (f_col w (x w.succ) - f_col w (x w.castSucc))) +
          (f_col u s - f_col u (x u.castSucc)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < u)]
      congr 1
      · refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hlt : w < u := (Finset.mem_filter.mp hw).2
        have hw_le : x w.succ ≤ s := (x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)).trans hs.1
        have hw_01 : x w.castSucc ≤ x w.succ := (x.strictMono w.castSucc_lt_succ).le
        rw [min_eq_left hw_le, max_eq_right hw_01]
      · rw [Finset.sum_eq_single u]
        · rw [min_eq_right hs.2, max_eq_right hs.1]
        · intro w hw hwu
          have hgt : u < w := lt_of_le_of_ne (le_of_not_gt (Finset.mem_filter.mp hw).2) hwu.symm
          have hs_le : s ≤ x w.castSucc :=
            hs.2.trans (x.monotone (Fin.succ_le_castSucc_iff.mpr hgt))
          have hw_01 : x w.castSucc ≤ x w.succ := (x.strictMono w.castSucc_lt_succ).le
          rw [min_eq_right (hs_le.trans hw_01), max_eq_left hs_le, sub_self]
        · intro hno
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, lt_irrefl u⟩) hno
    rw [hsplit]; ring
  have hψ_on_cell : ∀ (v : Fin l), ∀ t ∈ Set.Icc (y v.castSucc) (y v.succ),
      f_row v t = ψ t - shift_row v := by
    intro v t ht
    dsimp only [ψ, shift_row]
    have hsplit : (∑ w : Fin l,
        (f_row w (max (y w.castSucc) (min (y w.succ) t)) - f_row w (y w.castSucc))) =
        (∑ w ∈ Finset.univ.filter (· < v), (f_row w (y w.succ) - f_row w (y w.castSucc))) +
          (f_row v t - f_row v (y v.castSucc)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < v)]
      congr 1
      · refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hlt : w < v := (Finset.mem_filter.mp hw).2
        have hw_le : y w.succ ≤ t := (y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)).trans ht.1
        have hw_01 : y w.castSucc ≤ y w.succ := (y.strictMono w.castSucc_lt_succ).le
        rw [min_eq_left hw_le, max_eq_right hw_01]
      · rw [Finset.sum_eq_single v]
        · rw [min_eq_right ht.2, max_eq_right ht.1]
        · intro w hw hwv
          have hgt : v < w := lt_of_le_of_ne (le_of_not_gt (Finset.mem_filter.mp hw).2) hwv.symm
          have ht_le : t ≤ y w.castSucc :=
            ht.2.trans (y.monotone (Fin.succ_le_castSucc_iff.mpr hgt))
          have hw_01 : y w.castSucc ≤ y w.succ := (y.strictMono w.castSucc_lt_succ).le
          rw [min_eq_right (ht_le.trans hw_01), max_eq_left ht_le, sub_self]
        · intro hno
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, lt_irrefl v⟩) hno
    rw [hsplit]; ring
  -- Step 3: Compose `hcol_rel` / `hrow_rel` with the translation `z ↦ z - shift`!
  have hM_ex : ∀ (u : Fin k) (v : Fin l),
      ∃ (M₁ M₂ : MoebiusCoeff),
        (I u v = true →
          (∀ s ∈ Set.Icc (x u.castSucc) (x u.succ),
            M₁.c * φ s + M₁.d ≠ 0 ∧ φCell u v s = (M₁.a * φ s + M₁.b) / (M₁.c * φ s + M₁.d)) ∧
          (∀ t ∈ Set.Icc (y v.castSucc) (y v.succ),
            M₂.c * ψ t + M₂.d ≠ 0 ∧ ψCell u v t = (M₂.a * ψ t + M₂.b) / (M₂.c * ψ t + M₂.d))) := by
    intro u v
    by_cases hIuv : I u v = true
    · have hex_v : ∃ w : Fin l, I u w = true := ⟨v, hIuv⟩
      have hex_u : ∃ w : Fin k, I w v = true := ⟨u, hIuv⟩
      let S_v := Finset.univ.filter fun w : Fin l ↦ I u w = true
      let S_u := Finset.univ.filter fun w : Fin k ↦ I w v = true
      have hSv_ne : S_v.Nonempty := ⟨Classical.choose hex_v,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec hex_v⟩⟩
      have hSu_ne : S_u.Nonempty := ⟨Classical.choose hex_u,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec hex_u⟩⟩
      let v_min := S_v.min' hSv_ne
      let u_min := S_u.min' hSu_ne
      have hIv_min : I u v_min = true := (Finset.mem_filter.mp (Finset.min'_mem S_v hSv_ne)).2
      have hIu_min : I u_min v = true := (Finset.mem_filter.mp (Finset.min'_mem S_u hSu_ne)).2
      have hv_le : v_min ≤ v :=
        Finset.min'_le S_v v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hIuv⟩)
      have hu_le : u_min ≤ u :=
        Finset.min'_le S_u u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hIuv⟩)
      obtain ⟨M₁₀, hM₁₀⟩ := hcol_rel u v_min v hv_le hIv_min hIuv
      obtain ⟨M₂₀, hM₂₀⟩ := hrow_rel v u_min u hu_le hIu_min hIuv
      let T₁ : MoebiusCoeff := ⟨1, -shift_col u, 0, 1, by norm_num⟩
      let T₂ : MoebiusCoeff := ⟨1, -shift_row v, 0, 1, by norm_num⟩
      refine ⟨M₁₀.mul T₁, M₂₀.mul T₂, fun _ ↦ ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩⟩
      · have hf_eq : φCell u v_min s = φ s - shift_col u := by
          have h := hφ_on_cell u s hs
          dsimp only [f_col] at h
          simp only [hex_v, ↓reduceDIte] at h
          exact h
        obtain ⟨hden, heq⟩ := hM₁₀ s hs
        rw [hf_eq] at hden heq
        have hden' :
            (M₁₀.mul T₁).c * φ s + (M₁₀.mul T₁).d = M₁₀.c * (φ s - shift_col u) + M₁₀.d := by
          dsimp only [T₁]; simp only [MoebiusCoeff.mul_c, MoebiusCoeff.mul_d]; ring
        refine ⟨hden' ▸ hden, ?_⟩
        rw [heq]
        dsimp only [T₁]
        simp only [MoebiusCoeff.mul_a, MoebiusCoeff.mul_b, MoebiusCoeff.mul_c, MoebiusCoeff.mul_d]
        congr 1 <;> ring
      · have hf_eq : ψCell u_min v t = ψ t - shift_row v := by
          have h := hψ_on_cell v t ht
          dsimp only [f_row] at h
          simp only [hex_u, ↓reduceDIte] at h
          exact h
        obtain ⟨hden, heq⟩ := hM₂₀ t ht
        rw [hf_eq] at hden heq
        have hden' :
            (M₂₀.mul T₂).c * ψ t + (M₂₀.mul T₂).d = M₂₀.c * (ψ t - shift_row v) + M₂₀.d := by
          dsimp only [T₂]; simp only [MoebiusCoeff.mul_c, MoebiusCoeff.mul_d]; ring
        refine ⟨hden' ▸ hden, ?_⟩
        rw [heq]
        dsimp only [T₂]
        simp only [MoebiusCoeff.mul_a, MoebiusCoeff.mul_b, MoebiusCoeff.mul_c, MoebiusCoeff.mul_d]
        congr 1 <;> ring
    · exact ⟨MoebiusCoeff.id, MoebiusCoeff.id, fun ht ↦ absurd ht hIuv⟩
  choose M₁ M₂ hM_spec using hM_ex
  exact ⟨φCell, ψCell, φ, ψ, M₁, M₂, hφ_cont, hψ_cont, hans,
    fun u v hIuv ↦ hM_spec u v hIuv⟩

end Papers.arxiv_2408_14446
end
