module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02897.WedgeSingle

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Dual Simplex-Pivot and Endpoint-Adjustment Lemmas for Double Wedges

This module completes Section 3 of *Robust Bichromatic Classification using Two Lines*
(`arXiv:2401.02897`):

## Main results

- `claim_lines_on_points_double` (Claim 3.4, `main.tex:436-443`): every double wedge with at
  least one correctly classified point of each color can be adjusted to a double wedge whose two
  bounding lines each pass through a red and a blue point without increasing the outlier set.
- `lem_redBlueOptimum_counterexample_kR` and `lem_redBlueOptimum_counterexample_total`:
  explicit general-position counterexamples showing that unconditioned Lemma 3.2
  (`main.tex:411-414`) fails for single-wedge `kR` and `kTotal` when every optimum misclassifies
  all red points.
- `lem_redBlueOptimum_single` and `lem_redBlueOptimum_double`: repaired Lemma 3.2 under the
  condition that an optimum correctly classifies at least one point of each color.
- `lem_redBlueOptimum_single_kB`, `lem_redBlueOptimum_double_kR`,
  `lem_redBlueOptimum_double_kB`, and `lem_redBlueOptimum_double_kTotal`: unconditional
  corollaries of Lemma 3.2 for nonempty `B` and `R`.
-/

public section

namespace Papers.arxiv_2401_02897

/-! ### Section 1: Dual Affine Algebra and Simplex-Pivot Cell-Vertex Lemma -/

/-- Signed dual linear functional `c * (q.2 - dualEval p q.1)`. -/
@[expose]
def affDual (c : ℝ) (p q : ℝ × ℝ) : ℝ :=
  c * (q.2 - dualEval p q.1)

/-- Product formula for `affDual`. -/
theorem affDual_eq_mul (c : ℝ) (p q : ℝ × ℝ) :
    affDual c p q = c * (q.2 - dualEval p q.1) := rfl

/-- Directional derivative `c * (u.2 - p.1 * u.1)` of `affDual c p`. -/
private def linDual (c : ℝ) (p u : ℝ × ℝ) : ℝ :=
  c * (u.2 - p.1 * u.1)

private lemma affDual_add_smul (c : ℝ) (p q u : ℝ × ℝ) (t : ℝ) :
    affDual c p (q.1 + t * u.1, q.2 + t * u.2) = affDual c p q + t * linDual c p u := by
  simp only [affDual, linDual, dualEval_eq_mul_sub]; ring

private lemma affDual_eq_zero_iff {c : ℝ} (hc : c ≠ 0) (p q : ℝ × ℝ) :
    affDual c p q = 0 ↔ dualEval p q.1 = q.2 := by
  unfold affDual
  rw [mul_eq_zero, or_iff_right hc, sub_eq_zero, eq_comm]

private lemma dualIntersect_unique {p q v : ℝ × ℝ} (hx : p.1 ≠ q.1)
    (hp : dualEval p v.1 = v.2) (hq : dualEval q v.1 = v.2) :
    v = dualIntersect p q := by
  have hne : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr hx
  simp only [dualEval_eq_mul_sub] at hp hq
  have hv1 : v.1 = (p.2 - q.2) / (p.1 - q.1) := by
    rw [eq_div_iff hne]; linarith
  ext
  · rw [dualIntersect_fst]; exact hv1
  · rw [dualIntersect_snd, dualIntersect_fst, ← hv1]; linarith

theorem dualIntersect_hasRedAndBlue {B R : Finset (ℝ × ℝ)}
    (hgp : GeneralPosition B R) {b r : ℝ × ℝ} (hb : b ∈ B) (hr : r ∈ R) :
    (primalLine (dualIntersect b r)).hasRedAndBlue B R := by
  have hne : b ≠ r := fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb (h ▸ hr)
  have hbx : b.1 ≠ r.1 :=
    hgp.distinctX b (Finset.mem_union_left R hb) r (Finset.mem_union_right B hr) hne
  refine ⟨⟨b, hb, (mem_primal_locus_iff_dual b _).mpr (dualEval_dualIntersect_left b r)⟩,
          ⟨r, hr, (mem_primal_locus_iff_dual r _).mpr (dualEval_dualIntersect_right hbx)⟩⟩

/-- Simplex-pivot cell-vertex lemma: in a general-position dual arrangement, if the closed
convex polygon `P = { q | ∀ b ∈ B₁, affDual (cB b) b q ≥ 0 ∧ ∀ r ∈ R₁, affDual (cR r) r q ≥ 0 }`
contains a point `p₀` on a blue line `b₀*` and a point `w₀` on a red line `r₀*`, then `P`
contains a red-blue intersection `dualIntersect bStar rStar` with `bStar ∈ B₁, rStar ∈ R₁`. -/
theorem simplex_pivot_rb_vertex {B R B₁ R₁ : Finset (ℝ × ℝ)}
    (hgp : GeneralPosition B R) (hB₁ : B₁ ⊆ B) (hR₁ : R₁ ⊆ R)
    (cB cR : ℝ × ℝ → ℝ)
    (hcB : ∀ b ∈ B₁, cB b = 1 ∨ cB b = -1) (hcR : ∀ r ∈ R₁, cR r = 1 ∨ cR r = -1)
    {p₀ w₀ b₀ r₀ : ℝ × ℝ}
    (hb₀ : b₀ ∈ B₁) (hr₀ : r₀ ∈ R₁)
    (hp₀B : ∀ b ∈ B₁, 0 ≤ affDual (cB b) b p₀) (hp₀R : ∀ r ∈ R₁, 0 ≤ affDual (cR r) r p₀)
    (hp₀_eq : affDual (cB b₀) b₀ p₀ = 0)
    (hw₀B : ∀ b ∈ B₁, 0 ≤ affDual (cB b) b w₀)
    (hw₀_eq : affDual (cR r₀) r₀ w₀ = 0) :
    ∃ bStar ∈ B₁, ∃ rStar ∈ R₁,
      (∀ b ∈ B₁, 0 ≤ affDual (cB b) b (dualIntersect bStar rStar)) ∧
      (∀ r ∈ R₁, 0 ≤ affDual (cR r) r (dualIntersect bStar rStar)) := by
  have hcB_ne : ∀ b ∈ B₁, cB b ≠ 0 := fun b hb ↦ by
    rcases hcB b hb with h | h <;> simp [h]
  have hcR_ne : ∀ r ∈ R₁, cR r ≠ 0 := fun r hr ↦ by
    rcases hcR r hr with h | h <;> simp [h]
  have hdisj1 : Disjoint B₁ R₁ := hgp.disjoint.mono hB₁ hR₁
  let U := B₁ ∪ R₁
  let val (p q : ℝ × ℝ) : ℝ :=
    if decProp (p ∈ B₁) then affDual (cB p) p q else affDual (cR p) p q
  let dval (p u : ℝ × ℝ) : ℝ :=
    if decProp (p ∈ B₁) then linDual (cB p) p u else linDual (cR p) p u
  have hvalB : ∀ b ∈ B₁, ∀ q, val b q = affDual (cB b) b q := fun b hb q ↦ by
    simp [val, hb]
  have hvalR : ∀ r ∈ R₁, ∀ q, val r q = affDual (cR r) r q := fun r hr q ↦ by
    have hnot : r ∉ B₁ := Finset.disjoint_right.mp hdisj1 hr
    simp [val, hnot]
  have hdvalB : ∀ b ∈ B₁, ∀ u, dval b u = linDual (cB b) b u := fun b hb u ↦ by
    simp [dval, hb]
  have hdvalR : ∀ r ∈ R₁, ∀ u, dval r u = linDual (cR r) r u := fun r hr u ↦ by
    have hnot : r ∉ B₁ := Finset.disjoint_right.mp hdisj1 hr
    simp [dval, hnot]
  have hval_step : ∀ p q u t, val p (q.1 + t * u.1, q.2 + t * u.2) = val p q + t * dval p u := by
    intro p q u t
    by_cases hp : p ∈ B₁
    · simp only [val, dval, hp, decProp_eq_true, ↓reduceIte, affDual_add_smul]
    · have hp' : decProp (p ∈ B₁) = false := (decProp_eq_false _).mpr hp
      simp only [val, dval, hp', Bool.false_eq_true, ↓reduceIte, affDual_add_smul]
  have hval_zero_iff : ∀ p ∈ U, ∀ q, val p q = 0 ↔ dualEval p q.1 = q.2 := by
    intro p hp q
    rcases Finset.mem_union.mp hp with hpB | hpR
    · rw [hvalB p hpB q, affDual_eq_zero_iff (hcB_ne p hpB)]
    · rw [hvalR p hpR q, affDual_eq_zero_iff (hcR_ne p hpR)]
  -- Ray-walk helper: starting from `q ∈ P` on `b*` (`b ∈ B₁`) along tangent `u = (s, s * b.1)`
  -- (`s ≠ 0`) with `dval r₀ u < 0`, walk to the first hit `v = dualIntersect b pStar ∈ P`.
  have ray_walk : ∀ (q : ℝ × ℝ) (b : ℝ × ℝ) (s : ℝ),
      b ∈ B₁ → s ≠ 0 →
      (∀ p ∈ U, 0 ≤ val p q) →
      val b q = 0 →
      dval r₀ (s, s * b.1) < 0 →
      ∃ pStar ∈ U, pStar ≠ b ∧
        let v := dualIntersect b pStar
        (∀ p ∈ U, 0 ≤ val p v) ∧
        val r₀ v ≤ val r₀ q ∧
        ((∀ p ∈ U, p ≠ b → dval p (s, s * b.1) < 0 → 0 < val p q) → val r₀ v < val r₀ q) := by
    intro q b s hb hs hqP hqb hu_neg
    let u : ℝ × ℝ := (s, s * b.1)
    let hitSet := U.filter (fun p ↦ decProp (p ≠ b ∧ dval p u < 0))
    have hr0_hit : r₀ ∈ hitSet := by
      have hr0_ne : r₀ ≠ b := fun h ↦ Finset.disjoint_right.mp hdisj1 hr₀ (h ▸ hb)
      simp only [hitSet, Finset.mem_filter, decProp_eq_true]
      exact ⟨Finset.mem_union_right B₁ hr₀, hr0_ne, hu_neg⟩
    let ratios := hitSet.image (fun p ↦ val p q / (-dval p u))
    have hr_ne : ratios.Nonempty := ⟨_, Finset.mem_image.mpr ⟨r₀, hr0_hit, rfl⟩⟩
    let t := ratios.min' hr_ne
    obtain ⟨pStar, hpStar_mem, hpStar_eq⟩ := Finset.mem_image.mp (Finset.min'_mem ratios hr_ne)
    have hpStar_filt := Finset.mem_filter.mp hpStar_mem
    have hpStar_U : pStar ∈ U := hpStar_filt.1
    have hpStar_ne : pStar ≠ b := ((decProp_eq_true _).mp hpStar_filt.2).1
    have hpStar_neg : dval pStar u < 0 := ((decProp_eq_true _).mp hpStar_filt.2).2
    have ht_eq : t = val pStar q / (-dval pStar u) := hpStar_eq.symm
    have ht_nonneg : 0 ≤ t := by
      rw [ht_eq]; exact div_nonneg (hqP pStar hpStar_U) (by linarith)
    let v : ℝ × ℝ := (q.1 + t * u.1, q.2 + t * u.2)
    have hv_b : val b v = 0 := by
      rw [hval_step, hqb, hdvalB b hb]
      simp only [linDual, u]; ring
    have hv_p : val pStar v = 0 := by
      rw [hval_step, ht_eq]
      have hne0 : dval pStar u ≠ 0 := ne_of_lt hpStar_neg
      field_simp [hne0]; ring
    have hbx : b.1 ≠ pStar.1 :=
      hgp.distinctX b (Finset.mem_union_left R (hB₁ hb))
        pStar (by rcases Finset.mem_union.mp hpStar_U with h | h
                  · exact Finset.mem_union_left R (hB₁ h)
                  · exact Finset.mem_union_right B (hR₁ h))
        hpStar_ne.symm
    have hv_eq : v = dualIntersect b pStar :=
      dualIntersect_unique hbx
        ((hval_zero_iff b (Finset.mem_union_left R₁ hb) v).mp hv_b)
        ((hval_zero_iff pStar hpStar_U v).mp hv_p)
    refine ⟨pStar, hpStar_U, hpStar_ne, ?_, ?_, ?_⟩
    · rw [← hv_eq]
      intro p hp
      rw [hval_step]
      by_cases hpb : p = b
      · rw [hpb]; exact le_of_eq (by rw [← hval_step]; exact hv_b.symm)
      · by_cases hdn : dval p u < 0
        · have hmem : p ∈ hitSet := by
            simp only [hitSet, Finset.mem_filter, decProp_eq_true]
            exact ⟨hp, hpb, hdn⟩
          have htle : t ≤ val p q / (-dval p u) :=
            Finset.min'_le ratios _ (Finset.mem_image.mpr ⟨p, hmem, rfl⟩)
          have hmul := (le_div_iff₀ (show 0 < -dval p u by linarith)).mp htle
          linarith
        · have hdp : 0 ≤ dval p u := not_lt.mp hdn
          nlinarith [hqP p hp, ht_nonneg]
    · rw [← hv_eq, hval_step]
      nlinarith [ht_nonneg, hu_neg]
    · intro hstrict
      rw [← hv_eq, hval_step]
      have hpos_p : 0 < val pStar q := hstrict pStar hpStar_U hpStar_ne hpStar_neg
      have ht_pos : 0 < t := by rw [ht_eq]; exact div_pos hpos_p (by linarith)
      nlinarith
  -- Construct the finite set `V_B` of pairs `(b, p)` in `B₁ ×ˢ U` with `b ≠ p` and
  -- `dualIntersect b p ∈ P`.
  let VB := (B₁ ×ˢ U).filter (fun bp ↦
    decProp (bp.1 ≠ bp.2 ∧ ∀ p ∈ U, 0 ≤ val p (dualIntersect bp.1 bp.2)))
  have hP_q : ∀ q, ((∀ b ∈ B₁, 0 ≤ affDual (cB b) b q) ∧ (∀ r ∈ R₁, 0 ≤ affDual (cR r) r q)) ↔
      (∀ p ∈ U, 0 ≤ val p q) := by
    intro q
    constructor
    · intro ⟨hB, hR⟩ p hp
      rcases Finset.mem_union.mp hp with hpB | hpR
      · rw [hvalB p hpB]; exact hB p hpB
      · rw [hvalR p hpR]; exact hR p hpR
    · intro hU
      exact ⟨fun b hb ↦ by rw [← hvalB b hb]; exact hU b (Finset.mem_union_left R₁ hb),
             fun r hr ↦ by rw [← hvalR r hr]; exact hU r (Finset.mem_union_right B₁ hr)⟩
  -- Prove `VB` is nonempty using `p₀` on `b₀*`.
  have hVB_ne : VB.Nonempty := by
    have hp₀U : ∀ p ∈ U, 0 ≤ val p p₀ := (hP_q p₀).mp ⟨hp₀B, hp₀R⟩
    have hbr0_ne : b₀ ≠ r₀ := fun h ↦ Finset.disjoint_left.mp hdisj1 hb₀ (h ▸ hr₀)
    have hbr0_x : b₀.1 ≠ r₀.1 :=
      hgp.distinctX b₀ (Finset.mem_union_left R (hB₁ hb₀))
        r₀ (Finset.mem_union_right B (hR₁ hr₀)) hbr0_ne
    have hlin_ne : dval r₀ (1, b₀.1) ≠ 0 := by
      rw [hdvalR r₀ hr₀]; simp only [linDual, mul_one]
      exact mul_ne_zero (hcR_ne r₀ hr₀) (sub_ne_zero.mpr hbr0_x)
    let s₀ : ℝ := if dval r₀ (1, b₀.1) < 0 then 1 else -1
    have hs₀_ne : s₀ ≠ 0 := by dsimp only [s₀]; split_ifs <;> norm_num
    have hs₀_neg : dval r₀ (s₀, s₀ * b₀.1) < 0 := by
      rw [hdvalR r₀ hr₀] at hlin_ne ⊢
      have heq : linDual (cR r₀) r₀ (s₀, s₀ * b₀.1) = s₀ * linDual (cR r₀) r₀ (1, b₀.1) := by
        simp only [linDual]; ring
      rw [heq]; dsimp only [s₀]; split_ifs with hlt
      · rw [hdvalR r₀ hr₀] at hlt; linarith
      · rw [hdvalR r₀ hr₀] at hlt
        have hpos : 0 < linDual (cR r₀) r₀ (1, b₀.1) :=
          lt_of_le_of_ne (not_lt.mp hlt) hlin_ne.symm
        linarith
    obtain ⟨pStar, hpStar_U, hpStar_ne, hvP, _, _⟩ :=
      ray_walk p₀ b₀ s₀ hb₀ hs₀_ne hp₀U (by rw [hvalB b₀ hb₀]; exact hp₀_eq) hs₀_neg
    refine ⟨(b₀, pStar), ?_⟩
    simp only [VB, Finset.mem_filter, Finset.mem_product, decProp_eq_true]
    exact ⟨⟨hb₀, hpStar_U⟩, hpStar_ne.symm, hvP⟩
  -- Minimize `val r₀ (dualIntersect bp.1 bp.2)` over `VB`.
  let vals := VB.image (fun bp ↦ val r₀ (dualIntersect bp.1 bp.2))
  have hvals_ne : vals.Nonempty := hVB_ne.image _
  obtain ⟨bpMin, hbpMin_mem, hbpMin_eq⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals_ne)
  have hbpMin_filt := Finset.mem_filter.mp hbpMin_mem
  have hb₁ : bpMin.1 ∈ B₁ := (Finset.mem_product.mp hbpMin_filt.1).1
  have hp₂U : bpMin.2 ∈ U := (Finset.mem_product.mp hbpMin_filt.1).2
  have hne12 : bpMin.1 ≠ bpMin.2 := ((decProp_eq_true _).mp hbpMin_filt.2).1
  have hvMinP : ∀ p ∈ U, 0 ≤ val p (dualIntersect bpMin.1 bpMin.2) :=
    ((decProp_eq_true _).mp hbpMin_filt.2).2
  set vMin := dualIntersect bpMin.1 bpMin.2
  -- If `bpMin.2 ∈ R₁`, we are already done!
  rcases Finset.mem_union.mp hp₂U with hb₂ | hr₂
  · -- Suppose for contradiction `bpMin.2 ∈ B₁`.
    -- If `val r₀ vMin = 0`, then `vMin = dualIntersect bpMin.1 r₀`.
    by_cases hr0z : val r₀ vMin = 0
    · have hbr0 : bpMin.1 ≠ r₀ := fun h ↦ Finset.disjoint_left.mp hdisj1 hb₁ (h ▸ hr₀)
      have hbr0_x : bpMin.1.1 ≠ r₀.1 :=
        hgp.distinctX bpMin.1 (Finset.mem_union_left R (hB₁ hb₁))
          r₀ (Finset.mem_union_right B (hR₁ hr₀)) hbr0
      have heq_v : vMin = dualIntersect bpMin.1 r₀ :=
        dualIntersect_unique hbr0_x
          (dualEval_dualIntersect_left bpMin.1 bpMin.2)
          ((hval_zero_iff r₀ (Finset.mem_union_right B₁ hr₀) vMin).mp hr0z)
      rw [heq_v] at hvMinP
      exact ⟨bpMin.1, hb₁, r₀, hr₀, (hP_q _).mpr hvMinP⟩
    · -- `val r₀ vMin > 0`. Express `w₀ - vMin` in the cone basis `(u₁, u₂)` along `b₁*` and `b₂*`.
      exfalso
      have hr0_pos : 0 < val r₀ vMin :=
        lt_of_le_of_ne (hvMinP r₀ (Finset.mem_union_right B₁ hr₀)) (Ne.symm hr0z)
      have hbx12 : bpMin.1.1 ≠ bpMin.2.1 :=
        hgp.distinctX bpMin.1 (Finset.mem_union_left R (hB₁ hb₁))
          bpMin.2 (Finset.mem_union_left R (hB₁ hb₂)) hne12
      -- Strict positivity at `vMin` for every `p ∈ U \ {bpMin.1, bpMin.2}` by
      -- `not_three_dual_concurrent`.
      have hstrict_other : ∀ p ∈ U, p ≠ bpMin.1 → p ≠ bpMin.2 → 0 < val p vMin := by
        intro p hp hp1 hp2
        apply lt_of_le_of_ne (hvMinP p hp)
        intro hz
        have hp_BR : p ∈ B ∪ R := by
          rcases Finset.mem_union.mp hp with h | h
          · exact Finset.mem_union_left R (hB₁ h)
          · exact Finset.mem_union_right B (hR₁ h)
        exact hgp.not_three_dual_concurrent
          (Finset.mem_union_left R (hB₁ hb₁)) (Finset.mem_union_left R (hB₁ hb₂)) hp_BR
          hne12 hp1.symm hp2.symm vMin
          ⟨dualEval_dualIntersect_left bpMin.1 bpMin.2,
           dualEval_dualIntersect_right hbx12,
           (hval_zero_iff p hp vMin).mp hz.symm⟩
      -- Choose `s₁, s₂ ∈ {1, -1}` so `dval bpMin.2 (s₁, s₁ * bpMin.1.1) > 0` and
      -- `dval bpMin.1 (s₂, s₂ * bpMin.2.1) > 0`.
      have hd12_ne : dval bpMin.2 (1, bpMin.1.1) ≠ 0 := by
        rw [hdvalB bpMin.2 hb₂]; simp only [linDual, mul_one]
        exact mul_ne_zero (hcB_ne bpMin.2 hb₂) (sub_ne_zero.mpr hbx12)
      have hd21_ne : dval bpMin.1 (1, bpMin.2.1) ≠ 0 := by
        rw [hdvalB bpMin.1 hb₁]; simp only [linDual, mul_one]
        exact mul_ne_zero (hcB_ne bpMin.1 hb₁) (sub_ne_zero.mpr hbx12.symm)
      let s₁ : ℝ := if 0 < dval bpMin.2 (1, bpMin.1.1) then 1 else -1
      let s₂ : ℝ := if 0 < dval bpMin.1 (1, bpMin.2.1) then 1 else -1
      have hs₁_ne : s₁ ≠ 0 := by dsimp only [s₁]; split_ifs <;> norm_num
      have hs₂_ne : s₂ ≠ 0 := by dsimp only [s₂]; split_ifs <;> norm_num
      let u₁ : ℝ × ℝ := (s₁, s₁ * bpMin.1.1)
      let u₂ : ℝ × ℝ := (s₂, s₂ * bpMin.2.1)
      have hu₁_pos : 0 < dval bpMin.2 u₁ := by
        rw [hdvalB bpMin.2 hb₂] at hd12_ne ⊢
        have heq : linDual (cB bpMin.2) bpMin.2 u₁ =
          s₁ * linDual (cB bpMin.2) bpMin.2 (1, bpMin.1.1) := by
          simp only [linDual, u₁]; ring
        rw [heq]; dsimp only [s₁]; rw [hdvalB bpMin.2 hb₂]
        split_ifs with hlt
        · linarith
        · have hneg : linDual (cB bpMin.2) bpMin.2 (1, bpMin.1.1) < 0 :=
            lt_of_le_of_ne (not_lt.mp hlt) hd12_ne
          linarith
      have hu₂_pos : 0 < dval bpMin.1 u₂ := by
        rw [hdvalB bpMin.1 hb₁] at hd21_ne ⊢
        have heq : linDual (cB bpMin.1) bpMin.1 u₂ =
          s₂ * linDual (cB bpMin.1) bpMin.1 (1, bpMin.2.1) := by
          simp only [linDual, u₂]; ring
        rw [heq]; dsimp only [s₂]; rw [hdvalB bpMin.1 hb₁]
        split_ifs with hlt
        · linarith
        · have hneg : linDual (cB bpMin.1) bpMin.1 (1, bpMin.2.1) < 0 :=
            lt_of_le_of_ne (not_lt.mp hlt) hd21_ne
          linarith
      -- Express `w₀ = vMin + α • u₁ + β • u₂` with `α ≥ 0, β ≥ 0`!
      let α : ℝ := val bpMin.2 w₀ / dval bpMin.2 u₁
      let β : ℝ := val bpMin.1 w₀ / dval bpMin.1 u₂
      have hα : 0 ≤ α :=
        div_nonneg (by rw [hvalB bpMin.2 hb₂]; exact hw₀B bpMin.2 hb₂) (le_of_lt hu₁_pos)
      have hβ : 0 ≤ β :=
        div_nonneg (by rw [hvalB bpMin.1 hb₁]; exact hw₀B bpMin.1 hb₁) (le_of_lt hu₂_pos)
      have hw₀_comb : w₀ = (vMin.1 + α * u₁.1 + β * u₂.1, vMin.2 + α * u₁.2 + β * u₂.2) := by
        -- Compare both coordinates by matching `val bpMin.1` and `val bpMin.2`!
        let rhs : ℝ × ℝ := (vMin.1 + α * u₁.1 + β * u₂.1, vMin.2 + α * u₁.2 + β * u₂.2)
        have hv1z : dualEval bpMin.1 vMin.1 = vMin.2 := dualEval_dualIntersect_left bpMin.1 bpMin.2
        have hv2z : dualEval bpMin.2 vMin.1 = vMin.2 := dualEval_dualIntersect_right hbx12
        have heq1 : rhs.2 - bpMin.1.1 * rhs.1 = w₀.2 - bpMin.1.1 * w₀.1 := by
          have h1 : val bpMin.1 rhs = val bpMin.1 w₀ := by
            rw [hvalB bpMin.1 hb₁, hvalB bpMin.1 hb₁]
            simp only [affDual, dualEval_eq_mul_sub, rhs, β, hvalB bpMin.1 hb₁, hdvalB bpMin.1 hb₁,
              linDual, u₁, u₂]
            have hne0 : cB bpMin.1 * (s₂ * bpMin.2.1 - bpMin.1.1 * s₂) ≠ 0 := by
              have h := ne_of_gt hu₂_pos
              rw [hdvalB bpMin.1 hb₁] at h; simpa [linDual, u₂] using h
            simp only [dualEval_eq_mul_sub] at hv1z
            field_simp [hcB_ne bpMin.1 hb₁, hne0]
            rw [← hv1z]; ring
          rw [hvalB bpMin.1 hb₁, hvalB bpMin.1 hb₁] at h1
          simp only [affDual, dualEval_eq_mul_sub] at h1
          have hsub : cB bpMin.1 * ((rhs.2 - (bpMin.1.1 * rhs.1 - bpMin.1.2)) -
              (w₀.2 - (bpMin.1.1 * w₀.1 - bpMin.1.2))) = 0 := by linarith
          have hz := (mul_eq_zero.mp hsub).resolve_left (hcB_ne bpMin.1 hb₁)
          linarith
        have heq2 : rhs.2 - bpMin.2.1 * rhs.1 = w₀.2 - bpMin.2.1 * w₀.1 := by
          have h2 : val bpMin.2 rhs = val bpMin.2 w₀ := by
            rw [hvalB bpMin.2 hb₂, hvalB bpMin.2 hb₂]
            simp only [affDual, dualEval_eq_mul_sub, rhs, α, hvalB bpMin.2 hb₂, hdvalB bpMin.2 hb₂,
              linDual, u₁, u₂]
            have hne0 : cB bpMin.2 * (s₁ * bpMin.1.1 - bpMin.2.1 * s₁) ≠ 0 := by
              have h := ne_of_gt hu₁_pos
              rw [hdvalB bpMin.2 hb₂] at h; simpa [linDual, u₁] using h
            simp only [dualEval_eq_mul_sub] at hv2z
            field_simp [hcB_ne bpMin.2 hb₂, hne0]
            rw [← hv2z]; ring
          rw [hvalB bpMin.2 hb₂, hvalB bpMin.2 hb₂] at h2
          simp only [affDual, dualEval_eq_mul_sub] at h2
          have hsub : cB bpMin.2 * ((rhs.2 - (bpMin.2.1 * rhs.1 - bpMin.2.2)) -
              (w₀.2 - (bpMin.2.1 * w₀.1 - bpMin.2.2))) = 0 := by linarith
          have hz := (mul_eq_zero.mp hsub).resolve_left (hcB_ne bpMin.2 hb₂)
          linarith
        have hx_eq : w₀.1 = rhs.1 := by
          have hmul : (bpMin.1.1 - bpMin.2.1) * (w₀.1 - rhs.1) = 0 := by linarith
          linarith [(mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hbx12)]
        ext
        · exact hx_eq
        · have := congrArg (bpMin.1.1 * ·) hx_eq; linarith
      have hr0_exp : val r₀ w₀ = val r₀ vMin + α * dval r₀ u₁ + β * dval r₀ u₂ := by
        rw [hw₀_comb, hvalR r₀ hr₀, hvalR r₀ hr₀, hdvalR r₀ hr₀, hdvalR r₀ hr₀]
        simp only [affDual, linDual, dualEval_eq_mul_sub]; ring
      have hw0_z : val r₀ w₀ = 0 := by rw [hvalR r₀ hr₀]; exact hw₀_eq
      rw [hw0_z] at hr0_exp
      have hor : dval r₀ u₁ < 0 ∨ dval r₀ u₂ < 0 := by
        by_contra hnot; push Not at hnot
        nlinarith [hα, hβ, hr0_pos, hnot.1, hnot.2]
      rcases hor with hneg1 | hneg2
      · obtain ⟨pStar, hpStar_U, hpStar_ne, hvP, _, hlt_step⟩ :=
          ray_walk vMin bpMin.1 s₁ hb₁ hs₁_ne hvMinP
            ((hval_zero_iff bpMin.1 (Finset.mem_union_left R₁ hb₁) vMin).mpr
              (dualEval_dualIntersect_left bpMin.1 bpMin.2)) hneg1
        have hlt : val r₀ (dualIntersect bpMin.1 pStar) < val r₀ vMin := by
          apply hlt_step
          intro p hp hp1 hdn
          by_cases hp2 : p = bpMin.2
          · rw [hp2] at hdn; linarith [hu₁_pos]
          · exact hstrict_other p hp hp1 hp2
        have hmem_VB : (bpMin.1, pStar) ∈ VB := by
          simp only [VB, Finset.mem_filter, Finset.mem_product, decProp_eq_true]
          exact ⟨⟨hb₁, hpStar_U⟩, hpStar_ne.symm, hvP⟩
        have hle := Finset.min'_le vals _ (Finset.mem_image.mpr ⟨(bpMin.1, pStar), hmem_VB, rfl⟩)
        rw [← hbpMin_eq] at hle
        linarith
      · obtain ⟨pStar, hpStar_U, hpStar_ne, hvP, _, hlt_step⟩ :=
          ray_walk vMin bpMin.2 s₂ hb₂ hs₂_ne hvMinP
            ((hval_zero_iff bpMin.2 (Finset.mem_union_left R₁ hb₂) vMin).mpr
              (dualEval_dualIntersect_right hbx12)) hneg2
        have hlt : val r₀ (dualIntersect bpMin.2 pStar) < val r₀ vMin := by
          apply hlt_step
          intro p hp hp2 hdn
          by_cases hp1 : p = bpMin.1
          · rw [hp1] at hdn; linarith [hu₂_pos]
          · exact hstrict_other p hp hp1 hp2
        have hmem_VB : (bpMin.2, pStar) ∈ VB := by
          simp only [VB, Finset.mem_filter, Finset.mem_product, decProp_eq_true]
          exact ⟨⟨hb₂, hpStar_U⟩, hpStar_ne.symm, hvP⟩
        have hle := Finset.min'_le vals _ (Finset.mem_image.mpr ⟨(bpMin.2, pStar), hmem_VB, rfl⟩)
        rw [← hbpMin_eq] at hle
        linarith
  · exact ⟨bpMin.1, hb₁, bpMin.2, hr₂, (hP_q vMin).mpr hvMinP⟩

/-- Recession-cone impossibility: for nonempty `B₁ ⊆ B` and `R₁ ⊆ R` in general position,
it is impossible for `B_plus := {q | ∀ b ∈ B₁, g_b(q) ≥ 0}` to lie strictly inside
`{q | ∀ r ∈ R₁, h_r(q) > 0}` while simultaneously `R_minus := {q | ∀ r ∈ R₁, h_r(q) ≤ 0}`
lies strictly inside `{q | ∀ b ∈ B₁, g_b(q) < 0}`, because the two recession cones would be
equal despite distinct slopes (`b.1 ≠ r.1`). -/
private lemma recession_cone_contradiction {B R B₁ R₁ : Finset (ℝ × ℝ)}
    (hgp : GeneralPosition B R) (hB₁ : B₁ ⊆ B) (hR₁ : R₁ ⊆ R)
    (hB₁_ne : B₁.Nonempty) (hR₁_ne : R₁.Nonempty)
    (cB cR : ℝ × ℝ → ℝ)
    (hcB : ∀ b ∈ B₁, cB b = 1 ∨ cB b = -1) (hcR : ∀ r ∈ R₁, cR r = 1 ∨ cR r = -1)
    {q_in q₂ q_opp : ℝ × ℝ}
    (hB_in : ∀ b ∈ B₁, 0 < affDual (cB b) b q_in)
    (hB_q2 : ∀ b ∈ B₁, affDual (cB b) b q₂ < 0)
    (hR_opp : ∀ r ∈ R₁, affDual (cR r) r q_opp ≤ 0)
    (h1 : ∀ q, (∀ b ∈ B₁, 0 ≤ affDual (cB b) b q) → ∀ r ∈ R₁, 0 < affDual (cR r) r q)
    (h2 : ∀ q, (∀ r ∈ R₁, affDual (cR r) r q ≤ 0) → ∀ b ∈ B₁, affDual (cB b) b q < 0) :
    False := by
  have hcB_ne : ∀ b ∈ B₁, cB b ≠ 0 := fun b hb ↦ by rcases hcB b hb with h | h <;> simp [h]
  have hcR_ne : ∀ r ∈ R₁, cR r ≠ 0 := fun r hr ↦ by rcases hcR r hr with h | h <;> simp [h]
  have hCB_sub_CR : ∀ v : ℝ × ℝ, (∀ b ∈ B₁, 0 ≤ linDual (cB b) b v) →
      ∀ r ∈ R₁, 0 ≤ linDual (cR r) r v := by
    intro v hv r hr
    by_contra hneg; push Not at hneg
    let t : ℝ := max 0 (affDual (cR r) r q_in / (-linDual (cR r) r v)) + 1
    have ht : 0 ≤ t := by positivity
    let q : ℝ × ℝ := (q_in.1 + t * v.1, q_in.2 + t * v.2)
    have hqB : ∀ b ∈ B₁, 0 ≤ affDual (cB b) b q := fun b hb ↦ by
      rw [affDual_add_smul]; nlinarith [hB_in b hb, hv b hb, ht]
    have hqR := h1 q hqB r hr
    rw [affDual_add_smul] at hqR
    have hge : affDual (cR r) r q_in / (-linDual (cR r) r v) < t :=
      lt_of_le_of_lt (le_max_right _ _) (by linarith)
    have hmul := (div_lt_iff₀ (show 0 < -linDual (cR r) r v by linarith)).mp hge
    linarith
  have hCR_sub_CB : ∀ v : ℝ × ℝ, (∀ r ∈ R₁, 0 ≤ linDual (cR r) r v) →
      ∀ b ∈ B₁, 0 ≤ linDual (cB b) b v := by
    intro v hv b hb
    by_contra hneg; push Not at hneg
    let t : ℝ := max 0 (affDual (cB b) b q_opp / linDual (cB b) b v) + 1
    have ht : 0 ≤ t := by positivity
    let mv : ℝ × ℝ := (-v.1, -v.2)
    let q : ℝ × ℝ := (q_opp.1 + t * mv.1, q_opp.2 + t * mv.2)
    have hqR : ∀ r ∈ R₁, affDual (cR r) r q ≤ 0 := fun r hr ↦ by
      dsimp only [q]
      rw [affDual_add_smul]
      have hlin : linDual (cR r) r mv = -linDual (cR r) r v := by
        simp only [linDual, mv]; ring
      rw [hlin]; nlinarith [hR_opp r hr, hv r hr, ht]
    have hqB := h2 q hqR b hb
    dsimp only [q] at hqB
    rw [affDual_add_smul] at hqB
    have hlin : linDual (cB b) b mv = -linDual (cB b) b v := by
      simp only [linDual, mv]; ring
    rw [hlin] at hqB
    have hge : affDual (cB b) b q_opp / linDual (cB b) b v < t :=
      lt_of_le_of_lt (le_max_right _ _) (by linarith)
    have hmul : t * linDual (cB b) b v < affDual (cB b) b q_opp :=
      (div_lt_iff_of_neg hneg).mp hge
    linarith
  let v₀ : ℝ × ℝ := (q_in.1 - q₂.1, q_in.2 - q₂.2)
  have hv₀_pos : ∀ b ∈ B₁, 0 < linDual (cB b) b v₀ := fun b hb ↦ by
    have hdiff : linDual (cB b) b v₀ = affDual (cB b) b q_in - affDual (cB b) b q₂ := by
      simp only [linDual, affDual, dualEval_eq_mul_sub, v₀]; ring
    linarith [hB_in b hb, hB_q2 b hb]
  obtain ⟨b₀, hb₀⟩ := hB₁_ne
  have hv₀_ne : v₀ ≠ 0 := by
    intro hz
    have h0 : linDual (cB b₀) b₀ v₀ = 0 := by rw [hz]; simp [linDual]
    linarith [hv₀_pos b₀ hb₀]
  -- Pick `w` not parallel to `v₀` with `linDual (cB b₀) b₀ w = -1 < 0`.
  let wA : ℝ × ℝ := (0, -cB b₀)
  let wB : ℝ × ℝ := (1, b₀.1 - cB b₀)
  let w : ℝ × ℝ := if v₀.1 * wA.2 - v₀.2 * wA.1 ≠ 0 then wA else wB
  have hw_neg0 : linDual (cB b₀) b₀ w = -1 := by
    dsimp only [w]
    split_ifs <;> rcases hcB b₀ hb₀ with h | h <;> simp [wA, wB, linDual, h]
  have hw_det : v₀.1 * w.2 - v₀.2 * w.1 ≠ 0 := by
    dsimp only [w]
    split_ifs with hA
    · exact hA
    · push Not at hA
      have hc0 := hcB_ne b₀ hb₀
      have hv1 : v₀.1 = 0 := by
        simp only [wA, mul_zero, sub_zero, mul_neg, neg_eq_zero] at hA
        exact (mul_eq_zero.mp hA).resolve_right hc0
      have hv2 : v₀.2 ≠ 0 := fun h ↦ hv₀_ne (by ext <;> assumption)
      simp only [wB, hv1, zero_mul, mul_one, zero_sub, neg_ne_zero]
      exact hv2
  -- Walk along `v₀ + t • w` (`t > 0`) to the boundary of `C_B`.
  let negB := B₁.filter (fun b ↦ decProp (linDual (cB b) b w < 0))
  have hb0_neg : b₀ ∈ negB := by
    simp only [negB, Finset.mem_filter, decProp_eq_true]; exact ⟨hb₀, by linarith⟩
  let ratios := negB.image (fun b ↦ linDual (cB b) b v₀ / (-linDual (cB b) b w))
  have hr_ne : ratios.Nonempty := ⟨_, Finset.mem_image.mpr ⟨b₀, hb0_neg, rfl⟩⟩
  let t := ratios.min' hr_ne
  obtain ⟨bStar, hbStar_mem, hbStar_eq⟩ := Finset.mem_image.mp (Finset.min'_mem ratios hr_ne)
  have hbStar_B : bStar ∈ B₁ := (Finset.mem_filter.mp hbStar_mem).1
  have hbStar_neg : linDual (cB bStar) bStar w < 0 :=
    (decProp_eq_true _).mp (Finset.mem_filter.mp hbStar_mem).2
  have ht_eq : t = linDual (cB bStar) bStar v₀ / (-linDual (cB bStar) bStar w) := hbStar_eq.symm
  have ht_pos : 0 < t := by rw [ht_eq]; exact div_pos (hv₀_pos bStar hbStar_B) (by linarith)
  let vStar : ℝ × ℝ := (v₀.1 + t * w.1, v₀.2 + t * w.2)
  have hvStar_ne : vStar ≠ 0 := by
    intro hz
    have h1 : v₀.1 + t * w.1 = 0 := congrArg Prod.fst hz
    have h2 : v₀.2 + t * w.2 = 0 := congrArg Prod.snd hz
    apply hw_det
    have hm1 := congrArg (w.2 * ·) h1
    have hm2 := congrArg (w.1 * ·) h2
    linarith
  have hvStar_CB : ∀ b ∈ B₁, 0 ≤ linDual (cB b) b vStar := by
    intro b hb
    have hlin : linDual (cB b) b vStar = linDual (cB b) b v₀ + t * linDual (cB b) b w := by
      simp only [linDual, vStar]; ring
    rw [hlin]
    by_cases hwn : linDual (cB b) b w < 0
    · have hmem : b ∈ negB := by
        simp only [negB, Finset.mem_filter, decProp_eq_true]; exact ⟨hb, hwn⟩
      have htle : t ≤ linDual (cB b) b v₀ / (-linDual (cB b) b w) :=
        Finset.min'_le ratios _ (Finset.mem_image.mpr ⟨b, hmem, rfl⟩)
      have hmul := (le_div_iff₀ (show 0 < -linDual (cB b) b w by linarith)).mp htle
      linarith
    · nlinarith [hv₀_pos b hb, ht_pos, not_lt.mp hwn]
  have hvStar_z : linDual (cB bStar) bStar vStar = 0 := by
    have hlin : linDual (cB bStar) bStar vStar =
        linDual (cB bStar) bStar v₀ + t * linDual (cB bStar) bStar w := by
      simp only [linDual, vStar]; ring
    rw [hlin, ht_eq]
    have hne0 : linDual (cB bStar) bStar w ≠ 0 := ne_of_lt hbStar_neg
    field_simp [hne0]; ring
  have hvStar_R_pos : ∀ r ∈ R₁, 0 < linDual (cR r) r vStar := by
    intro r hr
    apply lt_of_le_of_ne (hCB_sub_CR vStar hvStar_CB r hr)
    intro hz
    have hbz : vStar.2 - bStar.1 * vStar.1 = 0 :=
      (mul_eq_zero.mp hvStar_z).resolve_left (hcB_ne bStar hbStar_B)
    have hrz : vStar.2 - r.1 * vStar.1 = 0 :=
      (mul_eq_zero.mp hz.symm).resolve_left (hcR_ne r hr)
    have hbr_ne : bStar ≠ r :=
      fun h ↦ Finset.disjoint_left.mp hgp.disjoint (hB₁ hbStar_B) (h ▸ hR₁ hr)
    have hbr_x : bStar.1 ≠ r.1 :=
      hgp.distinctX bStar (Finset.mem_union_left R (hB₁ hbStar_B))
        r (Finset.mem_union_right B (hR₁ hr)) hbr_ne
    have hv1 : vStar.1 = 0 := by
      have hmul : (r.1 - bStar.1) * vStar.1 = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hbr_x.symm)
    apply hvStar_ne; ext
    · exact hv1
    · rw [hv1, mul_zero, sub_zero] at hbz; exact hbz
  -- Perturb `vStar` slightly in direction `w` to stay in `C_R` while leaving `C_B`!
  let M : ℝ := (R₁.image (fun r ↦ |linDual (cR r) r w| / linDual (cR r) r vStar)).sup'
    (hR₁_ne.image _) id
  let ε : ℝ := 1 / (M + 2)
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨r₀, hr₀⟩ := hR₁_ne
    have hmem : |linDual (cR r₀) r₀ w| / linDual (cR r₀) r₀ vStar ∈
        R₁.image (fun r ↦ |linDual (cR r) r w| / linDual (cR r) r vStar) :=
      Finset.mem_image.mpr ⟨r₀, hr₀, rfl⟩
    have hle := Finset.le_sup' id hmem
    exact le_trans (div_nonneg (abs_nonneg _) (le_of_lt (hvStar_R_pos r₀ hr₀))) hle
  have hε_pos : 0 < ε := by positivity
  let vPert : ℝ × ℝ := (vStar.1 + ε * w.1, vStar.2 + ε * w.2)
  have hvPert_CR : ∀ r ∈ R₁, 0 ≤ linDual (cR r) r vPert := by
    intro r hr
    have hlin : linDual (cR r) r vPert = linDual (cR r) r vStar + ε * linDual (cR r) r w := by
      simp only [linDual, vPert]; ring
    rw [hlin]
    have hleM : |linDual (cR r) r w| / linDual (cR r) r vStar ≤ M := by
      have hmem : |linDual (cR r) r w| / linDual (cR r) r vStar ∈
          R₁.image (fun r ↦ |linDual (cR r) r w| / linDual (cR r) r vStar) :=
        Finset.mem_image.mpr ⟨r, hr, rfl⟩
      exact Finset.le_sup' id hmem
    have hpos := hvStar_R_pos r hr
    have habs : |linDual (cR r) r w| ≤ M * linDual (cR r) r vStar :=
      (div_le_iff₀ hpos).mp hleM
    have hneg_le : -linDual (cR r) r w ≤ |linDual (cR r) r w| := neg_le_abs _
    have hεM : ε * M < 1 := by
      dsimp only [ε]; rw [one_div_mul_eq_div, div_lt_one (by linarith)]; linarith
    nlinarith
  have hvPert_CB := hCR_sub_CB vPert hvPert_CR bStar hbStar_B
  have hlinB : linDual (cB bStar) bStar vPert =
      linDual (cB bStar) bStar vStar + ε * linDual (cB bStar) bStar w := by
    simp only [linDual, vPert]; ring
  rw [hlinB, hvStar_z, zero_add] at hvPert_CB
  nlinarith

/-- Replaces one dual endpoint `q₁` (keeping `q₂` fixed) by a red-blue intersection
`v = dualIntersect bStar rStar ≠ q₂`, possibly flipping bowtie ↔ hourglass (`σ ∈ {1, -1}`),
while preserving all classifications on `B'` and `R'`. -/
theorem replace_one_endpoint_double {B R B' R' : Finset (ℝ × ℝ)}
    (hgp : GeneralPosition B R) (hB' : B' ⊆ B) (hR' : R' ⊆ R)
    (hB'_ne : B'.Nonempty) (hR'_ne : R'.Nonempty)
    (q₁ q₂ : ℝ × ℝ)
    (hB_ok : ∀ b ∈ B', dualProd q₁ q₂ b ≤ 0)
    (hR_ok : ∀ r ∈ R', 0 ≤ dualProd q₁ q₂ r) :
    ∃ bStar ∈ B, ∃ rStar ∈ R, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      dualIntersect bStar rStar ≠ q₂ ∧
      (∀ b ∈ B', σ * dualProd (dualIntersect bStar rStar) q₂ b ≤ 0) ∧
      (∀ r ∈ R', 0 ≤ σ * dualProd (dualIntersect bStar rStar) q₂ r) := by
  let B₁ := B'.filter (fun b ↦ decProp (q₂.2 - dualEval b q₂.1 ≠ 0))
  let R₁ := R'.filter (fun r ↦ decProp (q₂.2 - dualEval r q₂.1 ≠ 0))
  have hB₁_sub : B₁ ⊆ B := Finset.Subset.trans (Finset.filter_subset _ _) hB'
  have hR₁_sub : R₁ ⊆ R := Finset.Subset.trans (Finset.filter_subset _ _) hR'
  by_cases hB1 : B₁.Nonempty
  · by_cases hR1 : R₁.Nonempty
    · -- Main case: both `B₁` and `R₁` are nonempty!
      let cB (b : ℝ × ℝ) : ℝ := if 0 < q₂.2 - dualEval b q₂.1 then -1 else 1
      let cR (r : ℝ × ℝ) : ℝ := if 0 < q₂.2 - dualEval r q₂.1 then 1 else -1
      have hcB : ∀ b ∈ B₁, cB b = 1 ∨ cB b = -1 := fun b _ ↦ by
        dsimp only [cB]; split_ifs <;> simp
      have hcR : ∀ r ∈ R₁, cR r = 1 ∨ cR r = -1 := fun r _ ↦ by
        dsimp only [cR]; split_ifs <;> simp
      have hB_q2 : ∀ b ∈ B₁, affDual (cB b) b q₂ < 0 := fun b hb ↦ by
        have hnz : q₂.2 - dualEval b q₂.1 ≠ 0 := (decProp_eq_true _).mp (Finset.mem_filter.mp hb).2
        simp only [affDual, cB]; split_ifs with hlt
        · linarith
        · have : q₂.2 - dualEval b q₂.1 < 0 := lt_of_le_of_ne (not_lt.mp hlt) hnz
          linarith
      have hR_q2 : ∀ r ∈ R₁, 0 < affDual (cR r) r q₂ := fun r hr ↦ by
        have hnz : q₂.2 - dualEval r q₂.1 ≠ 0 := (decProp_eq_true _).mp (Finset.mem_filter.mp hr).2
        simp only [affDual, cR]; split_ifs with hlt
        · linarith
        · have : q₂.2 - dualEval r q₂.1 < 0 := lt_of_le_of_ne (not_lt.mp hlt) hnz
          linarith
      have hB_iff : ∀ q, ∀ b ∈ B₁, dualProd q q₂ b ≤ 0 ↔ 0 ≤ affDual (cB b) b q := fun q b hb ↦ by
        have hnz : q₂.2 - dualEval b q₂.1 ≠ 0 := (decProp_eq_true _).mp (Finset.mem_filter.mp hb).2
        simp only [dualProd_eq_mul, affDual, cB]
        split_ifs with hlt
        · constructor <;> intro h <;> nlinarith
        · have : q₂.2 - dualEval b q₂.1 < 0 := lt_of_le_of_ne (not_lt.mp hlt) hnz
          constructor <;> intro h <;> nlinarith
      have hR_iff : ∀ q, ∀ r ∈ R₁, 0 ≤ dualProd q q₂ r ↔ 0 ≤ affDual (cR r) r q := fun q r hr ↦ by
        have hnz : q₂.2 - dualEval r q₂.1 ≠ 0 := (decProp_eq_true _).mp (Finset.mem_filter.mp hr).2
        simp only [dualProd_eq_mul, affDual, cR]
        split_ifs with hlt
        · constructor <;> intro h <;> nlinarith
        · have : q₂.2 - dualEval r q₂.1 < 0 := lt_of_le_of_ne (not_lt.mp hlt) hnz
          constructor <;> intro h <;> nlinarith
      have hB_opp_iff : ∀ q, ∀ b ∈ B₁, (-1) * dualProd q q₂ b ≤ 0 ↔ affDual (cB b) b q ≤ 0 :=
        fun q b hb ↦ by
        have hnz : q₂.2 - dualEval b q₂.1 ≠ 0 := (decProp_eq_true _).mp (Finset.mem_filter.mp hb).2
        simp only [dualProd_eq_mul, affDual, cB]
        split_ifs with hlt
        · constructor <;> intro h <;> nlinarith
        · have : q₂.2 - dualEval b q₂.1 < 0 := lt_of_le_of_ne (not_lt.mp hlt) hnz
          constructor <;> intro h <;> nlinarith
      have hR_opp_iff : ∀ q, ∀ r ∈ R₁, 0 ≤ (-1) * dualProd q q₂ r ↔ affDual (cR r) r q ≤ 0 :=
        fun q r hr ↦ by
        have hnz : q₂.2 - dualEval r q₂.1 ≠ 0 := (decProp_eq_true _).mp (Finset.mem_filter.mp hr).2
        simp only [dualProd_eq_mul, affDual, cR]
        split_ifs with hlt
        · constructor <;> intro h <;> nlinarith
        · have : q₂.2 - dualEval r q₂.1 < 0 := lt_of_le_of_ne (not_lt.mp hlt) hnz
          constructor <;> intro h <;> nlinarith
      have hq₁B : ∀ b ∈ B₁, 0 ≤ affDual (cB b) b q₁ := fun b hb ↦
        (hB_iff q₁ b hb).mp (hB_ok b (Finset.mem_filter.mp hb).1)
      have hq₁R : ∀ r ∈ R₁, 0 ≤ affDual (cR r) r q₁ := fun r hr ↦
        (hR_iff q₁ r hr).mp (hR_ok r (Finset.mem_filter.mp hr).1)
      -- First find `p₀ ∈ P` on some `b₀*` (`b₀ ∈ B₁`) along segment `q₂ -- q₁`.
      let d := (q₁.1 - q₂.1, q₁.2 - q₂.2)
      let tB_set := B₁.image (fun b ↦ (-affDual (cB b) b q₂) / (affDual (cB b) b q₁ -
        affDual (cB b) b q₂))
      have htB_ne : tB_set.Nonempty := hB1.image _
      let t₀ := tB_set.max' htB_ne
      obtain ⟨b₀, hb₀, hb₀_eq⟩ := Finset.mem_image.mp (Finset.max'_mem tB_set htB_ne)
      have ht₀_eq : t₀ =
        (-affDual (cB b₀) b₀ q₂) / (affDual (cB b₀) b₀ q₁ - affDual (cB b₀) b₀ q₂) :=
        hb₀_eq.symm
      have ht₀_pos : 0 < t₀ := by
        rw [ht₀_eq]
        exact div_pos (by linarith [hB_q2 b₀ hb₀]) (by linarith [hB_q2 b₀ hb₀, hq₁B b₀ hb₀])
      have ht₀_le1 : t₀ ≤ 1 := by
        rw [ht₀_eq, div_le_one (by linarith [hB_q2 b₀ hb₀, hq₁B b₀ hb₀])]
        linarith [hq₁B b₀ hb₀]
      let p₀ : ℝ × ℝ := (q₂.1 + t₀ * d.1, q₂.2 + t₀ * d.2)
      have hlin_seg : ∀ (c : ℝ) (p : ℝ × ℝ) (t : ℝ),
          affDual c p (q₂.1 + t * d.1, q₂.2 + t * d.2) =
            affDual c p q₂ + t * (affDual c p q₁ - affDual c p q₂) := fun c p t ↦ by
        simp only [affDual, dualEval_eq_mul_sub, d]; ring
      have hp₀B : ∀ b ∈ B₁, 0 ≤ affDual (cB b) b p₀ := fun b hb ↦ by
        rw [hlin_seg]
        have hle : (-affDual (cB b) b q₂) / (affDual (cB b) b q₁ - affDual (cB b) b q₂) ≤ t₀ :=
          Finset.le_max' tB_set _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
        have hpos : 0 < affDual (cB b) b q₁ - affDual (cB b) b q₂ :=
          by linarith [hB_q2 b hb, hq₁B b hb]
        have hmul := (div_le_iff₀ hpos).mp hle
        linarith
      have hp₀R : ∀ r ∈ R₁, 0 ≤ affDual (cR r) r p₀ := fun r hr ↦ by
        rw [hlin_seg]
        have h1 : 0 ≤ (1 - t₀) * affDual (cR r) r q₂ :=
          mul_nonneg (by linarith) (le_of_lt (hR_q2 r hr))
        have h2 : 0 ≤ t₀ * affDual (cR r) r q₁ := mul_nonneg (le_of_lt ht₀_pos) (hq₁R r hr)
        linarith
      have hp₀_eq : affDual (cB b₀) b₀ p₀ = 0 := by
        rw [hlin_seg, ht₀_eq]
        have hne0 : affDual (cB b₀) b₀ q₁ - affDual (cB b₀) b₀ q₂ ≠ 0 :=
          by linarith [hB_q2 b₀ hb₀, hq₁B b₀ hb₀]
        field_simp [hne0]; ring
      -- Split on whether `B_plus` lies strictly inside `int(R_plus)`.
      by_cases hsub : ∀ q, (∀ b ∈ B₁, 0 ≤ affDual (cB b) b q) → ∀ r ∈ R₁, 0 < affDual (cR r) r q
      · -- `B_plus ⊆ int(R_plus)`: build `q_in` strictly inside `P` with
        -- `linDual (cR r) r (q_in - q₂) > 0`.
        -- for all `r ∈ R₁`, then walk negatively to `q_opp ∈ P_opp`!
        let q_far : ℝ × ℝ := (q₂.1 + 2 * d.1, q₂.2 + 2 * d.2)
        have hqfB : ∀ b ∈ B₁, 0 < affDual (cB b) b q_far := fun b hb ↦ by
          rw [hlin_seg]; linarith [hB_q2 b hb, hq₁B b hb]
        have hqfR : ∀ r ∈ R₁, 0 < affDual (cR r) r q_far := fun r hr ↦
          hsub q_far (fun b hb ↦ le_of_lt (hqfB b hb)) r hr
        -- Pick tiny `δ > 0` so `q_in := (q_far.1, q_far.2 + δ)` avoids `affDual (cR r) r q_in =
        -- affDual (cR r) r q₂`
        -- Wait: `affDual (cR r) r (q_far + (0, δ)) - affDual (cR r) r q₂ = (affDual q_far - affDual
        -- q₂) + cR r * δ`!
        -- Even simpler: pick `T ≥ 2` large enough? No, `affDual q_far ≥ affDual q₂` already holds!
        -- Wait: WHY does `affDual (cR r) r q_far ≥ affDual (cR r) r q₂` hold?
        -- Because for ALL `t ≥ 1`, `q₂ + t • d ∈ B_plus ⊆ int(R_plus)`!
        have hR_mono : ∀ r ∈ R₁, affDual (cR r) r q₂ ≤ affDual (cR r) r q₁ := by
          intro r hr
          by_contra hlt; push Not at hlt
          let t_hit : ℝ :=
            max 1 (affDual (cR r) r q₂ / (affDual (cR r) r q₂ - affDual (cR r) r q₁)) + 1
          let qt : ℝ × ℝ := (q₂.1 + t_hit * d.1, q₂.2 + t_hit * d.2)
          have hqtB : ∀ b ∈ B₁, 0 ≤ affDual (cB b) b qt := fun b hb ↦ by
            rw [hlin_seg]
            have h1 : 1 ≤ t_hit := le_trans (le_max_left _ _) (by linarith)
            nlinarith [hB_q2 b hb, hq₁B b hb]
          have hqtR := hsub qt hqtB r hr
          rw [hlin_seg] at hqtR
          have hgt : affDual (cR r) r q₂ / (affDual (cR r) r q₂ - affDual (cR r) r q₁) < t_hit :=
            lt_of_le_of_lt (le_max_right _ _) (by linarith)
          have hmul := (div_lt_iff₀ (show 0 < affDual (cR r) r q₂ -
            affDual (cR r) r q₁ by linarith)).mp hgt
          linarith
        -- Notice `q_in := q_far + (0, δ)` with tiny `δ > 0` might decrease `affDual (cR r)` if `cR
        -- r = -1`!
        -- Instead, find a single direction `v_up` with `linDual (cB b) b v_up ≥ 0` and `linDual (cR
        -- r) r v_up > 0`?
        -- Even easier! Look at `d`: `affDual (cR r) r q₁ - affDual (cR r) r q₂ = linDual (cR r) r d
        -- ≥ 0` for all `r ∈ R₁`,
        -- AND `linDual (cB b) b d > 0` for all `b ∈ B₁`!
        -- Pick tiny `δ > 0` so `d' := (d.1, d.2 + δ)` (or `d' := d + δ • (0, 1)`? No: `cR r` can be
        -- ±1!):
        -- Wait: if `linDual (cR r) r d = 0`, then `d ∥ (1, r.1)`, which can hold for AT MOST ONE
        -- `r₁ ∈ R₁`!
        -- Simply set `s_tilt : ℝ := if h : ∃ r ∈ R₁, linDual (cR r) r d = 0 then cR
        -- (Classical.choose h) else 1`!
        -- Then for that UNIQUE `r₁`, `linDual (cR r₁) r₁ (0, s_tilt) = (cR r₁)^2 = 1 > 0`!!
        -- And for all other `r ∈ R₁ \ {r₁}`, `linDual (cR r) r d > 0`, so for tiny `δ > 0`,
        -- `linDual (cR r) r (d + δ • (0, s_tilt)) > 0` for EVERY `r ∈ R₁` AND `linDual (cB b) b (d
        -- + δ • (0, s_tilt)) > 0` for EVERY `b ∈ B₁`!!
        let s_tilt : ℝ :=
          if h : ∃ r ∈ R₁, linDual (cR r) r d = 0 then cR (Classical.choose h) else 1
        have hst_sq : s_tilt * s_tilt = 1 := by
          dsimp only [s_tilt]; split_ifs with h
          · rcases hcR _ (Classical.choose_spec h).1 with hc | hc <;> simp [hc]
          · norm_num
        have hlin_dB : ∀ b ∈ B₁, 0 < linDual (cB b) b d := fun b hb ↦ by
          have : linDual (cB b) b d = affDual (cB b) b q₁ - affDual (cB b) b q₂ := by
            simp only [linDual, affDual, dualEval_eq_mul_sub, d]; ring
          linarith [hB_q2 b hb, hq₁B b hb]
        have hlin_dR : ∀ r ∈ R₁, 0 ≤ linDual (cR r) r d := fun r hr ↦ by
          have : linDual (cR r) r d = affDual (cR r) r q₁ - affDual (cR r) r q₂ := by
            simp only [linDual, affDual, dualEval_eq_mul_sub, d]; ring
          linarith [hR_mono r hr]
        have hd_ne : d ≠ 0 := by
          obtain ⟨b_any, hb_any⟩ := hB1
          intro hz; have h0 : linDual (cB b_any) b_any d = 0 := by rw [hz]; simp [linDual]
          linarith [hlin_dB b_any hb_any]
        have huniq_r : ∀ r ∈ R₁, linDual (cR r) r d = 0 → cR r = s_tilt := by
          intro r hr hzr
          have hex : ∃ r' ∈ R₁, linDual (cR r') r' d = 0 := ⟨r, hr, hzr⟩
          dsimp only [s_tilt]; simp only [hex, ↓reduceDIte]
          have hspec := Classical.choose_spec hex
          suffices heq : r = Classical.choose hex by rw [heq]
          by_contra hne
          have hrx : r.1 ≠ (Classical.choose hex).1 :=
            hgp.distinctX r (Finset.mem_union_right B (hR₁_sub hr))
              (Classical.choose hex) (Finset.mem_union_right B (hR₁_sub hspec.1)) hne
          have h1 : d.2 - r.1 * d.1 = 0 :=
            (mul_eq_zero.mp hzr).resolve_left (by rcases hcR r hr with h | h <;> simp [h])
          have h2 : d.2 - (Classical.choose hex).1 * d.1 = 0 :=
            (mul_eq_zero.mp hspec.2).resolve_left (by rcases hcR _ hspec.1 with h | h <;> simp [h])
          have hd1 : d.1 = 0 := by
            have hmul : (r.1 - (Classical.choose hex).1) * d.1 = 0 := by linarith
            exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hrx)
          apply hd_ne; ext
          · exact hd1
          · rw [hd1, mul_zero, sub_zero] at h1; exact h1
        -- Pick tiny `δ > 0` smaller than half of `min` over positive `linDual d`!
        let posVals := (B₁.image (fun b ↦ linDual (cB b) b d)) ∪
          ((R₁.filter (fun r ↦ decProp (0 < linDual (cR r) r d))).image
            (fun r ↦ linDual (cR r) r d))
        have hpos_ne : posVals.Nonempty := by
          obtain ⟨b_any, hb_any⟩ := hB1
          exact ⟨_, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b_any, hb_any, rfl⟩)⟩
        let m_pos := posVals.min' hpos_ne
        have hm_pos : 0 < m_pos := by
          have hmem := Finset.min'_mem posVals hpos_ne
          rcases Finset.mem_union.mp hmem with hBmem | hRmem
          · obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp hBmem
            dsimp only [m_pos]; rw [← hbeq]; exact hlin_dB b hb
          · obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hRmem
            dsimp only [m_pos]; rw [← hreq]
            exact (decProp_eq_true _).mp (Finset.mem_filter.mp hr).2
        let δ : ℝ := m_pos / 2
        have hδ_eq : δ = m_pos / 2 := rfl
        have hδ_pos : 0 < δ := half_pos hm_pos
        let d' : ℝ × ℝ := (d.1, d.2 + δ * s_tilt)
        have hd'_B : ∀ b ∈ B₁, 0 < linDual (cB b) b d' := fun b hb ↦ by
          have hlin : linDual (cB b) b d' = linDual (cB b) b d + δ * (cB b * s_tilt) := by
            simp only [linDual, d']; ring
          have hle : m_pos ≤ linDual (cB b) b d :=
            Finset.min'_le posVals _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))
          have hprod : -1 ≤ cB b * s_tilt := by
            rcases hcB b hb with h1 | h1 <;>
              (have hst : s_tilt = 1 ∨ s_tilt = -1 := by
                have := hst_sq
                rcases eq_or_eq_neg_of_sq_eq_sq s_tilt 1 (by linarith) with h | h <;> simp [h]
               rcases hst with h2 | h2 <;> simp [h1, h2])
          rw [hlin]; nlinarith [hδ_pos, hδ_eq, hle, hprod]
        have hd'_R : ∀ r ∈ R₁, 0 < linDual (cR r) r d' := fun r hr ↦ by
          have hlin : linDual (cR r) r d' = linDual (cR r) r d + δ * (cR r * s_tilt) := by
            simp only [linDual, d']; ring
          rw [hlin]
          by_cases hzr : linDual (cR r) r d = 0
          · rw [hzr, zero_add, huniq_r r hr hzr, hst_sq, mul_one]; exact hδ_pos
          · have hpos : 0 < linDual (cR r) r d := lt_of_le_of_ne (hlin_dR r hr) (Ne.symm hzr)
            have hmem : r ∈ R₁.filter (fun r ↦ decProp (0 < linDual (cR r) r d)) := by
              simp [hr, hpos]
            have hle : m_pos ≤ linDual (cR r) r d :=
              Finset.min'_le posVals _
                (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hmem, rfl⟩))
            have hprod : -1 ≤ cR r * s_tilt := by
              rcases hcR r hr with h1 | h1 <;>
                (have hst : s_tilt = 1 ∨ s_tilt = -1 := by
                  rcases eq_or_eq_neg_of_sq_eq_sq s_tilt 1 (by linarith) with h | h <;> simp [h]
                 rcases hst with h2 | h2 <;> simp [h1, h2])
            nlinarith [hδ_pos, hδ_eq, hle, hprod]
        -- Build `q_in := q₂ + T_pos • d'` (strictly in `P`) and `q_opp := q₂ + t_neg • d'` (in
        -- `P_opp` on `r_opp*`)!
        let T_pos : ℝ := (B₁.image (fun b ↦ (-affDual (cB b) b q₂) / linDual (cB b) b d')).sup'
          (hB1.image _) id + 1
        let q_in : ℝ × ℝ := (q₂.1 + T_pos * d'.1, q₂.2 + T_pos * d'.2)
        have hqin_B : ∀ b ∈ B₁, 0 < affDual (cB b) b q_in := fun b hb ↦ by
          rw [affDual_add_smul]
          have hle : (-affDual (cB b) b q₂) / linDual (cB b) b d' < T_pos := by
            have hmem : (-affDual (cB b) b q₂) / linDual (cB b) b d' ∈
                B₁.image (fun b ↦ (-affDual (cB b) b q₂) / linDual (cB b) b d') :=
              Finset.mem_image.mpr ⟨b, hb, rfl⟩
            exact lt_of_le_of_lt (Finset.le_sup' id hmem) (by linarith)
          have hmul := (div_lt_iff₀ (hd'_B b hb)).mp hle
          linarith
        let tR_set := R₁.image (fun r ↦ affDual (cR r) r q₂ / linDual (cR r) r d')
        have htR_ne : tR_set.Nonempty := hR1.image _
        let t_neg := tR_set.max' htR_ne
        obtain ⟨r_opp, hr_opp, hr_opp_eq⟩ := Finset.mem_image.mp (Finset.max'_mem tR_set htR_ne)
        have ht_neg_eq : t_neg = affDual (cR r_opp) r_opp q₂ / linDual (cR r_opp) r_opp d' :=
          hr_opp_eq.symm
        have ht_neg_pos : 0 < t_neg := by
          rw [ht_neg_eq]; exact div_pos (hR_q2 r_opp hr_opp) (hd'_R r_opp hr_opp)
        let q_opp : ℝ × ℝ := (q₂.1 + (-t_neg) * d'.1, q₂.2 + (-t_neg) * d'.2)
        have hqopp_B : ∀ b ∈ B₁, affDual (cB b) b q_opp < 0 := fun b hb ↦ by
          rw [affDual_add_smul]; nlinarith [hB_q2 b hb, hd'_B b hb, ht_neg_pos]
        have hqopp_R : ∀ r ∈ R₁, affDual (cR r) r q_opp ≤ 0 := fun r hr ↦ by
          rw [affDual_add_smul]
          have hle : affDual (cR r) r q₂ / linDual (cR r) r d' ≤ t_neg :=
            Finset.le_max' tR_set _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
          have hmul := (div_le_iff₀ (hd'_R r hr)).mp hle
          linarith
        have hqopp_eq : affDual (cR r_opp) r_opp q_opp = 0 := by
          rw [affDual_add_smul, ht_neg_eq]
          have hne0 : linDual (cR r_opp) r_opp d' ≠ 0 := ne_of_gt (hd'_R r_opp hr_opp)
          field_simp [hne0]; ring
        -- By `recession_cone_contradiction`, `R_minus` is NOT strictly inside `B_minus`!
        have hnot2 : ¬ (∀ q, (∀ r ∈ R₁, affDual (cR r) r q ≤ 0) →
            ∀ b ∈ B₁, affDual (cB b) b q < 0) := fun h2 ↦
          recession_cone_contradiction hgp hB₁_sub hR₁_sub hB1 hR1 cB cR hcB hcR
            hqin_B hB_q2 hqopp_R hsub h2
        push Not at hnot2
        obtain ⟨u, huR, b_hit, hb_hit, hub_ge⟩ := hnot2
        -- Connect `q_opp` (`affDual cB < 0`) to `u` (`affDual cB b_hit ≥ 0`, `affDual cR ≤ 0`)!
        let hitB := B₁.filter (fun b ↦ decProp (0 ≤ affDual (cB b) b u))
        have hbhit_mem : b_hit ∈ hitB := by simp [hitB, hb_hit, hub_ge]
        let sB_set := hitB.image (fun b ↦
          (-affDual (cB b) b q_opp) / (affDual (cB b) b u - affDual (cB b) b q_opp))
        have hsB_ne : sB_set.Nonempty := ⟨_, Finset.mem_image.mpr ⟨b_hit, hbhit_mem, rfl⟩⟩
        let s_opp := sB_set.min' hsB_ne
        obtain ⟨b_opp, hb_opp_mem, hb_opp_eq⟩ := Finset.mem_image.mp (Finset.min'_mem sB_set hsB_ne)
        have hb_opp : b_opp ∈ B₁ := (Finset.mem_filter.mp hb_opp_mem).1
        have hb_opp_ge : 0 ≤ affDual (cB b_opp) b_opp u :=
          (decProp_eq_true _).mp (Finset.mem_filter.mp hb_opp_mem).2
        have hs_opp_eq : s_opp =
            (-affDual (cB b_opp) b_opp q_opp) / (affDual (cB b_opp) b_opp u -
              affDual (cB b_opp) b_opp q_opp) :=
          hb_opp_eq.symm
        have hs_opp_pos : 0 < s_opp := by
          rw [hs_opp_eq]
          exact div_pos (by linarith [hqopp_B b_opp hb_opp])
            (by linarith [hqopp_B b_opp hb_opp, hb_opp_ge])
        have hs_opp_le1 : s_opp ≤ 1 := by
          rw [hs_opp_eq, div_le_one (by linarith [hqopp_B b_opp hb_opp, hb_opp_ge])]
          linarith [hb_opp_ge]
        let w_opp : ℝ × ℝ :=
          (q_opp.1 + s_opp * (u.1 - q_opp.1), q_opp.2 + s_opp * (u.2 - q_opp.2))
        have hlin_opp : ∀ (c : ℝ) (p : ℝ × ℝ),
            affDual c p w_opp = affDual c p q_opp + s_opp * (affDual c p u - affDual c p q_opp) :=
          fun c p ↦ by simp only [affDual, dualEval_eq_mul_sub, w_opp]; ring
        have hwopp_B : ∀ b ∈ B₁, affDual (cB b) b w_opp ≤ 0 := fun b hb ↦ by
          rw [hlin_opp]
          by_cases hbu : 0 ≤ affDual (cB b) b u
          · have hmem : b ∈ hitB := by simp [hitB, hb, hbu]
            have hle : s_opp ≤
              (-affDual (cB b) b q_opp) / (affDual (cB b) b u - affDual (cB b) b q_opp) :=
              Finset.min'_le sB_set _ (Finset.mem_image.mpr ⟨b, hmem, rfl⟩)
            have hmul := (le_div_iff₀ (show 0 < affDual (cB b) b u - affDual (cB b) b q_opp
              by linarith [hqopp_B b hb])).mp hle
            linarith
          · push Not at hbu
            nlinarith [hqopp_B b hb, hs_opp_pos, hs_opp_le1]
        have hwopp_R : ∀ r ∈ R₁, affDual (cR r) r w_opp ≤ 0 := fun r hr ↦ by
          rw [hlin_opp]
          nlinarith [hqopp_R r hr, huR r hr, hs_opp_pos, hs_opp_le1]
        have hwopp_eq : affDual (cB b_opp) b_opp w_opp = 0 := by
          rw [hlin_opp, hs_opp_eq]
          have hne0 : affDual (cB b_opp) b_opp u - affDual (cB b_opp) b_opp q_opp ≠ 0 :=
            by linarith [hqopp_B b_opp hb_opp, hb_opp_ge]
          field_simp [hne0]; ring
        -- Apply `simplex_pivot_rb_vertex` to `P_opp` (`cB ↦ -cB`, `cR ↦ -cR`)!
        have hcB' : ∀ b ∈ B₁, -cB b = 1 ∨ -cB b = -1 := fun b hb ↦ by
          rcases hcB b hb with h | h <;> simp [h]
        have hcR' : ∀ r ∈ R₁, -cR r = 1 ∨ -cR r = -1 := fun r hr ↦ by
          rcases hcR r hr with h | h <;> simp [h]
        have hneg_aff : ∀ c p q, affDual (-c) p q = -affDual c p q := fun c p q ↦ by
          simp only [affDual]; ring
        obtain ⟨bStar, hbStar, rStar, hrStar, hvB, hvR⟩ :=
          simplex_pivot_rb_vertex hgp hB₁_sub hR₁_sub (fun b ↦ -cB b) (fun r ↦ -cR r)
            hcB' hcR' hb_opp hr_opp
            (fun b hb ↦ by rw [hneg_aff]; linarith [hwopp_B b hb])
            (fun r hr ↦ by rw [hneg_aff]; linarith [hwopp_R r hr])
            (by rw [hneg_aff, hwopp_eq, neg_zero])
            (fun b hb ↦ by rw [hneg_aff]; linarith [hqopp_B b hb])
            (by rw [hneg_aff, hqopp_eq, neg_zero])
        refine ⟨bStar, hB₁_sub hbStar, rStar, hR₁_sub hrStar, -1, Or.inr rfl, ?_, ?_, ?_⟩
        · intro heq
          have h0 : affDual (cR rStar) rStar q₂ = 0 := by
            rw [← heq, affDual_eq_zero_iff (by rcases hcR rStar hrStar with h | h <;> simp [h])]
            exact dualEval_dualIntersect_right
              (hgp.distinctX bStar (Finset.mem_union_left R (hB₁_sub hbStar))
                rStar (Finset.mem_union_right B (hR₁_sub hrStar))
                (fun h ↦ Finset.disjoint_left.mp hgp.disjoint (hB₁_sub hbStar)
                  (h ▸ hR₁_sub hrStar)))
          linarith [hR_q2 rStar hrStar]
        · intro b hb
          by_cases hnz : q₂.2 - dualEval b q₂.1 = 0
          · simp [dualProd_eq_mul, hnz]
          · have hb1 : b ∈ B₁ := by simp [B₁, hb, hnz]
            rw [hB_opp_iff _ b hb1]
            have := hvB b hb1; rw [hneg_aff] at this; linarith
        · intro r hr
          by_cases hnz : q₂.2 - dualEval r q₂.1 = 0
          · simp [dualProd_eq_mul, hnz]
          · have hr1 : r ∈ R₁ := by simp [R₁, hr, hnz]
            rw [hR_opp_iff _ r hr1]
            have := hvR r hr1; rw [hneg_aff] at this; linarith
      · -- `¬ (B_plus ⊆ int(R_plus))`: find `w₀ ∈ P` on some `r₀*` (`r₀ ∈ R₁`)!
        push Not at hsub
        obtain ⟨u, huB, r_bad, hr_bad, hur_le⟩ := hsub
        have hw₀_ex : ∃ w₀ : ℝ × ℝ, ∃ r₀ ∈ R₁,
            (∀ b ∈ B₁, 0 ≤ affDual (cB b) b w₀) ∧ (∀ r ∈ R₁, 0 ≤ affDual (cR r) r w₀) ∧
            affDual (cR r₀) r₀ w₀ = 0 := by
          by_cases hq1_hit : ∃ r ∈ R₁, affDual (cR r) r q₁ = 0
          · obtain ⟨r₀, hr₀, hr₀z⟩ := hq1_hit
            exact ⟨q₁, r₀, hr₀, hq₁B, hq₁R, hr₀z⟩
          · push Not at hq1_hit
            have hq1_R_pos : ∀ r ∈ R₁, 0 < affDual (cR r) r q₁ := fun r hr ↦
              lt_of_le_of_ne (hq₁R r hr) (Ne.symm (hq1_hit r hr))
            let hitR := R₁.filter (fun r ↦ decProp (affDual (cR r) r u ≤ 0))
            have hrbad_mem : r_bad ∈ hitR := by simp [hitR, hr_bad, hur_le]
            let sR_set := hitR.image (fun r ↦
              affDual (cR r) r q₁ / (affDual (cR r) r q₁ - affDual (cR r) r u))
            have hsR_ne : sR_set.Nonempty := ⟨_, Finset.mem_image.mpr ⟨r_bad, hrbad_mem, rfl⟩⟩
            let s₀ := sR_set.min' hsR_ne
            obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem sR_set hsR_ne)
            have hr₀ : r₀ ∈ R₁ := (Finset.mem_filter.mp hr₀_mem).1
            have hr₀_le : affDual (cR r₀) r₀ u ≤ 0 :=
              (decProp_eq_true _).mp (Finset.mem_filter.mp hr₀_mem).2
            have hs₀_eq : s₀ =
                affDual (cR r₀) r₀ q₁ / (affDual (cR r₀) r₀ q₁ - affDual (cR r₀) r₀ u) :=
              hr₀_eq.symm
            have hs₀_pos : 0 < s₀ := by
              rw [hs₀_eq]
              exact div_pos (hq1_R_pos r₀ hr₀) (by linarith [hq1_R_pos r₀ hr₀, hr₀_le])
            have hs₀_le1 : s₀ ≤ 1 := by
              rw [hs₀_eq, div_le_one (by linarith [hq1_R_pos r₀ hr₀, hr₀_le])]
              linarith [hr₀_le]
            let w₀ : ℝ × ℝ := (q₁.1 + s₀ * (u.1 - q₁.1), q₁.2 + s₀ * (u.2 - q₁.2))
            have hlin_w : ∀ (c : ℝ) (p : ℝ × ℝ),
                affDual c p w₀ = affDual c p q₁ + s₀ * (affDual c p u - affDual c p q₁) :=
              fun c p ↦ by simp only [affDual, dualEval_eq_mul_sub, w₀]; ring
            refine ⟨w₀, r₀, hr₀, fun b hb ↦ ?_, fun r hr ↦ ?_, ?_⟩
            · rw [hlin_w]; nlinarith [hq₁B b hb, huB b hb, hs₀_pos, hs₀_le1]
            · rw [hlin_w]
              by_cases hru : affDual (cR r) r u ≤ 0
              · have hmem : r ∈ hitR := by simp [hitR, hr, hru]
                have hle : s₀ ≤ affDual (cR r) r q₁ / (affDual (cR r) r q₁ - affDual (cR r) r u) :=
                  Finset.min'_le sR_set _ (Finset.mem_image.mpr ⟨r, hmem, rfl⟩)
                have hmul := (le_div_iff₀ (show 0 < affDual (cR r) r q₁ - affDual (cR r) r u
                  by linarith [hq1_R_pos r hr])).mp hle
                linarith
              · push Not at hru
                nlinarith [hq1_R_pos r hr, hs₀_pos, hs₀_le1]
            · rw [hlin_w, hs₀_eq]
              have hne0 : affDual (cR r₀) r₀ q₁ - affDual (cR r₀) r₀ u ≠ 0 :=
                by linarith [hq1_R_pos r₀ hr₀, hr₀_le]
              field_simp [hne0]; ring
        obtain ⟨w₀, r₀, hr₀, hw₀B, _, hw₀_eq⟩ := hw₀_ex
        obtain ⟨bStar, hbStar, rStar, hrStar, hvB, hvR⟩ :=
          simplex_pivot_rb_vertex hgp hB₁_sub hR₁_sub cB cR hcB hcR hb₀ hr₀
            hp₀B hp₀R hp₀_eq hw₀B hw₀_eq
        refine ⟨bStar, hB₁_sub hbStar, rStar, hR₁_sub hrStar, 1, Or.inl rfl, ?_, ?_, ?_⟩
        · intro heq
          have h0 : affDual (cB bStar) bStar q₂ = 0 := by
            rw [← heq, affDual_eq_zero_iff (by rcases hcB bStar hbStar with h | h <;> simp [h])]
            exact dualEval_dualIntersect_left bStar rStar
          linarith [hB_q2 bStar hbStar]
        · intro b hb
          rw [one_mul]
          by_cases hnz : q₂.2 - dualEval b q₂.1 = 0
          · simp [dualProd_eq_mul, hnz]
          · have hb1 : b ∈ B₁ := by simp [B₁, hb, hnz]
            exact (hB_iff _ b hb1).mpr (hvB b hb1)
        · intro r hr
          rw [one_mul]
          by_cases hnz : q₂.2 - dualEval r q₂.1 = 0
          · simp [dualProd_eq_mul, hnz]
          · have hr1 : r ∈ R₁ := by simp [R₁, hr, hnz]
            exact (hR_iff _ r hr1).mpr (hvR r hr1)
    · -- `B₁` nonempty, `R₁ = ∅`: every `r ∈ R'` vanishes at `q₂`! Pick `r₀ ∈ R'` and walk along
      -- `r₀*` from `q₂` to the closest `bStar ∈ B₁` (giving `σ = -1`, hourglass!).
      obtain ⟨r₀, hr₀⟩ := hR'_ne
      have hr₀_z : q₂.2 - dualEval r₀ q₂.1 = 0 := by
        by_contra hnz; exact hR1 ⟨r₀, by simp [R₁, hr₀, hnz]⟩
      let dists := B₁.image (fun b ↦ |(dualIntersect b r₀).1 - q₂.1|)
      obtain ⟨bStar, hbStar_mem, hbStar_eq⟩ :=
        Finset.mem_image.mp (Finset.min'_mem dists (hB1.image _))
      have hbStar_B' : bStar ∈ B' := (Finset.mem_filter.mp hbStar_mem).1
      have hbStar_nz : q₂.2 - dualEval bStar q₂.1 ≠ 0 :=
        (decProp_eq_true _).mp (Finset.mem_filter.mp hbStar_mem).2
      have hbr_ne : bStar ≠ r₀ :=
        fun h ↦ Finset.disjoint_left.mp hgp.disjoint (hB' hbStar_B') (h ▸ hR' hr₀)
      have hbr_x : bStar.1 ≠ r₀.1 :=
        hgp.distinctX bStar (Finset.mem_union_left R (hB' hbStar_B'))
          r₀ (Finset.mem_union_right B (hR' hr₀)) hbr_ne
      set v := dualIntersect bStar r₀
      have hv_ne : v ≠ q₂ := fun h ↦ hbStar_nz (by
        have hv_on : dualEval bStar v.1 = v.2 := dualEval_dualIntersect_left bStar r₀
        rw [h] at hv_on; linarith)
      refine ⟨bStar, hB' hbStar_B', r₀, hR' hr₀, -1, Or.inr rfl, hv_ne, ?_, ?_⟩
      · intro b hb
        by_cases hnz : q₂.2 - dualEval b q₂.1 = 0
        · simp [dualProd_eq_mul, hnz]
        · have hb1 : b ∈ B₁ := by simp [B₁, hb, hnz]
          have hbr_ne' : b ≠ r₀ :=
            fun h ↦ Finset.disjoint_left.mp hgp.disjoint (hB' hb) (h ▸ hR' hr₀)
          have hbr_x' : b.1 ≠ r₀.1 :=
            hgp.distinctX b (Finset.mem_union_left R (hB' hb))
              r₀ (Finset.mem_union_right B (hR' hr₀)) hbr_ne'
          -- Along `r₀*`, `r₀*(x) - b*(x) = (r₀.1 - b.1) * (x - (dualIntersect b r₀).1)`!
          have hline_f : ∀ x : ℝ, dualEval r₀ x - dualEval b x =
              (r₀.1 - b.1) * (x - (dualIntersect b r₀).1) := fun x ↦ by
            rw [dualIntersect_fst]; simp only [dualEval_eq_mul_sub]
            have hne0 : b.1 - r₀.1 ≠ 0 := sub_ne_zero.mpr hbr_x'
            field_simp [hne0]; ring
          have hv_r0 : v.2 = dualEval r₀ v.1 := (dualEval_dualIntersect_right hbr_x).symm
          have hq2_r0 : q₂.2 = dualEval r₀ q₂.1 := by linarith
          have hf_v : v.2 - dualEval b v.1 = (r₀.1 - b.1) * (v.1 - (dualIntersect b r₀).1) := by
            rw [hv_r0]; exact hline_f v.1
          have hf_q2 : q₂.2 - dualEval b q₂.1 = (r₀.1 - b.1) * (q₂.1 - (dualIntersect b r₀).1) := by
            rw [hq2_r0]; exact hline_f q₂.1
          have hle_dist : |v.1 - q₂.1| ≤ |(dualIntersect b r₀).1 - q₂.1| := by
            have := Finset.min'_le dists _ (Finset.mem_image.mpr ⟨b, hb1, rfl⟩)
            rw [← hbStar_eq] at this; exact this
          -- `|v.1 - q₂.1| ≤ |x_b - q₂.1|` implies `(v.1 - x_b) * (q₂.1 - x_b) ≥ 0`!
          have hprod_ge : 0 ≤ (v.1 - (dualIntersect b r₀).1) * (q₂.1 - (dualIntersect b r₀).1) := by
            have h1 : (v.1 - q₂.1) ^ 2 ≤ ((dualIntersect b r₀).1 - q₂.1) ^ 2 :=
              sq_le_sq.mpr hle_dist
            -- Wait: `(v - x)(q - x) = (q - x)^2 + (v - q)(q - x)`, and `|(v - q)(q - x)| ≤ (q -
            -- x)^2`!
            have h2 : -(v.1 - q₂.1) * (q₂.1 - (dualIntersect b r₀).1) ≤
                ((dualIntersect b r₀).1 - q₂.1) ^ 2 := by
              have habs : |(v.1 - q₂.1) * (q₂.1 - (dualIntersect b r₀).1)| ≤
                  ((dualIntersect b r₀).1 - q₂.1) ^ 2 := by
                rw [abs_mul, abs_sub_comm q₂.1, ← sq_abs, sq]
                exact mul_le_mul_of_nonneg_right hle_dist (abs_nonneg _)
              have hneg := neg_le_abs ((v.1 - q₂.1) * (q₂.1 - (dualIntersect b r₀).1))
              linarith
            nlinarith
          change (-1) * dualProd v q₂ b ≤ 0
          rw [dualProd_eq_mul, hf_v, hf_q2]
          nlinarith [sq_nonneg (r₀.1 - b.1)]
      · intro r hr
        have hrz : q₂.2 - dualEval r q₂.1 = 0 := by
          by_contra hnz; exact hR1 ⟨r, by simp [R₁, hr, hnz]⟩
        simp [dualProd_eq_mul, hrz]
  · by_cases hR1 : R₁.Nonempty
    · -- `B₁ = ∅`, `R₁` nonempty: walk along `b₀*` (`b₀ ∈ B'`) to closest `rStar ∈ R₁` (`σ = 1`).
      obtain ⟨b₀, hb₀⟩ := hB'_ne
      have hb₀_z : q₂.2 - dualEval b₀ q₂.1 = 0 := by
        by_contra hnz; exact hB1 ⟨b₀, by simp [B₁, hb₀, hnz]⟩
      let dists := R₁.image (fun r ↦ |(dualIntersect b₀ r).1 - q₂.1|)
      obtain ⟨rStar, hrStar_mem, hrStar_eq⟩ :=
        Finset.mem_image.mp (Finset.min'_mem dists (hR1.image _))
      have hrStar_R' : rStar ∈ R' := (Finset.mem_filter.mp hrStar_mem).1
      have hrStar_nz : q₂.2 - dualEval rStar q₂.1 ≠ 0 :=
        (decProp_eq_true _).mp (Finset.mem_filter.mp hrStar_mem).2
      have hbr_ne : b₀ ≠ rStar :=
        fun h ↦ Finset.disjoint_left.mp hgp.disjoint (hB' hb₀) (h ▸ hR' hrStar_R')
      have hbr_x : b₀.1 ≠ rStar.1 :=
        hgp.distinctX b₀ (Finset.mem_union_left R (hB' hb₀))
          rStar (Finset.mem_union_right B (hR' hrStar_R')) hbr_ne
      set v := dualIntersect b₀ rStar
      have hv_ne : v ≠ q₂ := fun h ↦ hrStar_nz (by
        have hv_on : dualEval rStar v.1 = v.2 := dualEval_dualIntersect_right hbr_x
        rw [h] at hv_on; linarith)
      refine ⟨b₀, hB' hb₀, rStar, hR' hrStar_R', 1, Or.inl rfl, hv_ne, ?_, ?_⟩
      · intro b hb
        have hbz : q₂.2 - dualEval b q₂.1 = 0 := by
          by_contra hnz; exact hB1 ⟨b, by simp [B₁, hb, hnz]⟩
        simp [dualProd_eq_mul, hbz]
      · intro r hr
        rw [one_mul]
        by_cases hnz : q₂.2 - dualEval r q₂.1 = 0
        · simp [dualProd_eq_mul, hnz]
        · have hr1 : r ∈ R₁ := by simp [R₁, hr, hnz]
          have hbr_ne' : b₀ ≠ r :=
            fun h ↦ Finset.disjoint_left.mp hgp.disjoint (hB' hb₀) (h ▸ hR' hr)
          have hbr_x' : b₀.1 ≠ r.1 :=
            hgp.distinctX b₀ (Finset.mem_union_left R (hB' hb₀))
              r (Finset.mem_union_right B (hR' hr)) hbr_ne'
          have hline_f : ∀ x : ℝ, dualEval b₀ x - dualEval r x =
              (b₀.1 - r.1) * (x - (dualIntersect b₀ r).1) := fun x ↦ by
            rw [dualIntersect_fst]; simp only [dualEval_eq_mul_sub]
            have hne0 : b₀.1 - r.1 ≠ 0 := sub_ne_zero.mpr hbr_x'
            field_simp [hne0]; ring
          have hv_b0 : v.2 = dualEval b₀ v.1 := (dualEval_dualIntersect_left b₀ rStar).symm
          have hq2_b0 : q₂.2 = dualEval b₀ q₂.1 := by linarith
          have hf_v : v.2 - dualEval r v.1 = (b₀.1 - r.1) * (v.1 - (dualIntersect b₀ r).1) := by
            rw [hv_b0]; exact hline_f v.1
          have hf_q2 : q₂.2 - dualEval r q₂.1 = (b₀.1 - r.1) * (q₂.1 - (dualIntersect b₀ r).1) := by
            rw [hq2_b0]; exact hline_f q₂.1
          have hle_dist : |v.1 - q₂.1| ≤ |(dualIntersect b₀ r).1 - q₂.1| := by
            have := Finset.min'_le dists _ (Finset.mem_image.mpr ⟨r, hr1, rfl⟩)
            rw [← hrStar_eq] at this; exact this
          have hprod_ge : 0 ≤ (v.1 - (dualIntersect b₀ r).1) * (q₂.1 - (dualIntersect b₀ r).1) := by
            have habs : |(v.1 - q₂.1) * (q₂.1 - (dualIntersect b₀ r).1)| ≤
                ((dualIntersect b₀ r).1 - q₂.1) ^ 2 := by
              rw [abs_mul, abs_sub_comm q₂.1, ← sq_abs, sq]
              exact mul_le_mul_of_nonneg_right hle_dist (abs_nonneg _)
            have hneg := neg_le_abs ((v.1 - q₂.1) * (q₂.1 - (dualIntersect b₀ r).1))
            nlinarith
          change 0 ≤ dualProd v q₂ r
          rw [dualProd_eq_mul, hf_v, hf_q2]
          nlinarith [sq_nonneg (b₀.1 - r.1)]
    · -- Both `B₁ = ∅` and `R₁ = ∅`: every `b ∈ B'` and `r ∈ R'` vanishes at `q₂`!
      -- Use a 3rd point `q ∈ (B ∪ R) \ {b₀, r₀}` (from `three_le_card`)!
      obtain ⟨b₀, hb₀⟩ := hB'_ne
      obtain ⟨r₀, hr₀⟩ := hR'_ne
      have hb₀_B : b₀ ∈ B := hB' hb₀
      have hr₀_R : r₀ ∈ R := hR' hr₀
      have hbr_ne : b₀ ≠ r₀ := fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb₀_B (h ▸ hr₀_R)
      have hb₀_z : dualEval b₀ q₂.1 = q₂.2 := by
        by_contra hne; exact hB1 ⟨b₀, by simp [B₁, hb₀, sub_ne_zero.mpr (Ne.symm hne)]⟩
      have hr₀_z : dualEval r₀ q₂.1 = q₂.2 := by
        by_contra hne; exact hR1 ⟨r₀, by simp [R₁, hr₀, sub_ne_zero.mpr (Ne.symm hne)]⟩
      have hcard : 2 < (B ∪ R).card := by have := hgp.three_le_card; omega
      have hsub : ({b₀, r₀} : Finset (ℝ × ℝ)).card ≤ 2 := Finset.card_le_two
      have hex : ∃ q ∈ B ∪ R, q ∉ ({b₀, r₀} : Finset (ℝ × ℝ)) := by
        by_contra hall; push Not at hall
        have hle := Finset.card_le_card (show B ∪ R ⊆ {b₀, r₀} from hall)
        omega
      obtain ⟨q, hq_mem, hq_not⟩ := hex
      have hqb : q ≠ b₀ := fun h ↦ hq_not (by simp [h])
      have hqr : q ≠ r₀ := fun h ↦ hq_not (by simp [h])
      have hq_nz : dualEval q q₂.1 ≠ q₂.2 := fun hz ↦
        hgp.not_three_dual_concurrent (Finset.mem_union_left R hb₀_B)
          (Finset.mem_union_right B hr₀_R) hq_mem hbr_ne hqb.symm hqr.symm q₂ ⟨hb₀_z, hr₀_z, hz⟩
      rcases Finset.mem_union.mp hq_mem with hqB | hqR
      · refine ⟨q, hqB, r₀, hr₀_R, 1, Or.inl rfl, ?_, ?_, ?_⟩
        · intro heq; apply hq_nz; rw [← heq]; exact dualEval_dualIntersect_left q r₀
        · intro b hb
          have hbz : q₂.2 - dualEval b q₂.1 = 0 := by
            by_contra hnz; exact hB1 ⟨b, by simp [B₁, hb, hnz]⟩
          simp [dualProd_eq_mul, hbz]
        · intro r hr
          have hrz : q₂.2 - dualEval r q₂.1 = 0 := by
            by_contra hnz; exact hR1 ⟨r, by simp [R₁, hr, hnz]⟩
          simp [dualProd_eq_mul, hrz]
      · refine ⟨b₀, hb₀_B, q, hqR, 1, Or.inl rfl, ?_, ?_, ?_⟩
        · intro heq; apply hq_nz; rw [← heq]
          exact dualEval_dualIntersect_right
            (hgp.distinctX b₀ (Finset.mem_union_left R hb₀_B)
              q (Finset.mem_union_right B hqR) hqb.symm)
        · intro b hb
          have hbz : q₂.2 - dualEval b q₂.1 = 0 := by
            by_contra hnz; exact hB1 ⟨b, by simp [B₁, hb, hnz]⟩
          simp [dualProd_eq_mul, hbz]
        · intro r hr
          have hrz : q₂.2 - dualEval r q₂.1 = 0 := by
            by_contra hnz; exact hR1 ⟨r, by simp [R₁, hr, hnz]⟩
          simp [dualProd_eq_mul, hrz]


end Papers.arxiv_2401_02897
