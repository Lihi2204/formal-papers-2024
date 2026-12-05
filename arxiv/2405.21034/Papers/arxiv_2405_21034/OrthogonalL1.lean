module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. B. Mitchell, Linh Nguyen,
   "Multirobot Watchman Routes in a Simple Polygon", arXiv:2405.21034,
   https://arxiv.org/abs/2405.21034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_21034.OrthogonalCrosscut

/-!
# Orthogonal L1 Additivity, Closest Points, and Hanan-Grid Integrality (Section 3)

This module finishes the orthogonal L1 geodesic additivity theorem on horizontal and arbitrary
axis-aligned segments and proves Hanan-grid integrality of closest points
(`main.tex:90-100`):

## Main results
* `exists_unique_l1_closest_on_axisAligned_segment`: unique L1 closest point and orthogonal
  additivity `l1GeodesicEDist P p p' + ofReal (l1Dist p' q) = l1GeodesicEDist P p q`.
* `l1_greedy_replacement_le`: greedy replacement onto the unique closest point never increases
  two-leg L1 detour length (`main.tex:99`).
* `l1_closest_mem_hananGridPoints`: when `p, u, v ∈ hananGridPoints P s`, the unique closest point
  `p'` also belongs to `hananGridPoints P s`.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology TauCeti
open scoped ENNReal unitInterval

public section

private lemma foldl_l1Dist_shift (L : List (ℂ × ℂ)) (init : ℝ) :
    L.foldl (fun acc e ↦ acc + l1Dist e.1 e.2) init =
      init + L.foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
  induction L generalizing init with
  | nil => simp
  | cons e es ihL =>
    simp only [List.foldl_cons, zero_add]
    rw [ihL (init + l1Dist e.1 e.2), ihL (l1Dist e.1 e.2), add_assoc]

private lemma exists_unique_l1_closest_horizontal {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {p : ℂ} (hp : p ∈ polygonRegion P)
    {y₀ x₁ x₂ : ℝ} (hx12 : x₁ ≤ x₂)
    (hseg : ∀ x ∈ Icc x₁ x₂, (⟨x, y₀⟩ : ℂ) ∈ polygonRegion P) :
    ∃! xstar ∈ Icc x₁ x₂, ∀ x ∈ Icc x₁ x₂,
      l1GeodesicEDist P p ⟨xstar, y₀⟩ + ENNReal.ofReal |xstar - x| =
        l1GeodesicEDist P p ⟨x, y₀⟩ := by
  let f : ℝ → ℝ := fun x ↦ (l1GeodesicEDist P p ⟨x, y₀⟩).toReal
  have hf_eq : ∀ x ∈ Icc x₁ x₂, ENNReal.ofReal (f x) = l1GeodesicEDist P p ⟨x, y₀⟩ := fun x hx ↦
    ENNReal.ofReal_toReal (l1GeodesicEDist_ne_top hP hp (hseg x hx))
  have hf_tri : ∀ a ∈ Icc x₁ x₂, ∀ b ∈ Icc x₁ x₂, f b ≤ f a + |a - b| := by
    intro a ha b hb
    let seg : RectilinearPath (polygonRegion P) ⟨a, y₀⟩ ⟨b, y₀⟩ :=
      { pts := [⟨a, y₀⟩, ⟨b, y₀⟩]
        nonempty := List.cons_ne_nil _ _
        head_eq := rfl
        last_eq := rfl
        chain_valid := by
          rw [List.isChain_cons_cons]
          refine ⟨⟨isAxisAligned_iff.mpr (Or.inr rfl), ?_⟩, List.isChain_singleton _⟩
          rintro z ⟨u, v, hu, hv, huv, rfl⟩
          have hzeq : u • (⟨a, y₀⟩ : ℂ) + v • (⟨b, y₀⟩ : ℂ) = ⟨u * a + v * b, y₀⟩ := by
            apply Complex.ext <;>
              simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
                Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
            linear_combination y₀ * huv
          rw [hzeq]
          have hv_eq : v = 1 - u := by linarith
          subst hv_eq
          exact hseg _ ⟨by nlinarith [ha.1, hb.1], by nlinarith [ha.2, hb.2]⟩ }
    have hseg_len : seg.length = |a - b| := by
      rw [RectilinearPath.length_eq_foldl]; simp [seg, l1Dist_eq]
    have hle : l1GeodesicEDist P p ⟨b, y₀⟩ ≤
        l1GeodesicEDist P p ⟨a, y₀⟩ + ENNReal.ofReal |a - b| := by
      refine (l1GeodesicEDist_triangle P p ⟨a, y₀⟩ ⟨b, y₀⟩).trans ?_
      exact add_le_add le_rfl (hseg_len ▸ l1GeodesicEDist_le seg)
    rw [← hf_eq a ha, ← hf_eq b hb,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg (abs_nonneg _))).mp hle
  have hf_cont : ContinuousOn f (Icc x₁ x₂) := by
    have hlip : LipschitzOnWith 1 f (Icc x₁ x₂) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro a ha b hb
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      rw [abs_le]
      have h1 := hf_tri a ha b hb
      have h2 := hf_tri b hb a ha
      rw [abs_sub_comm] at h2
      exact ⟨by linarith, by linarith⟩
    exact hlip.continuousOn
  have hdich : ∀ a b x : ℝ, a ∈ Icc x₁ x₂ → b ∈ Icc x₁ x₂ → a < x → x < b →
      x ∉ hananX P p → f a = f x + (x - a) ∨ f b = f x + (b - x) := by
    intro a b x ha hb hax hxb hx_notX
    have hx_mem : x ∈ Icc x₁ x₂ := ⟨ha.1.trans hax.le, hxb.le.trans hb.2⟩
    obtain ⟨yB, yT, hyBT, hyB_le, hy0_le, hyB_bd, hyT_bd, hopen, hV_sub⟩ :=
      exists_vertical_crosscut_of_notMem_hananX hP p (hseg x hx_mem) hx_notX
    have hne : (⟨x, yB⟩ : ℂ) ≠ ⟨x, yT⟩ := fun h ↦ hyBT.ne (congrArg Complex.im h)
    obtain ⟨R₁, R₂, hR₁, hR₂, hunion, hinter, hfr₁, hfr₂, _⟩ :=
      crosscut_split_polygonRegion hne hyB_bd hyT_bd hopen
    have hV_re : ∀ z ∈ segment ℝ (⟨x, yB⟩ : ℂ) ⟨x, yT⟩, z.re = x := by
      rintro z ⟨u, v, _, _, huv, rfl⟩
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      linear_combination x * huv
    let mid : ℂ := ⟨x, (yB + yT) / 2⟩
    have hmid_open : mid ∈ openSegment ℝ (⟨x, yB⟩ : ℂ) ⟨x, yT⟩ := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      apply Complex.ext <;>
        simp only [mid, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;>
        ring
    obtain ⟨δ, hδ, hball_int⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_polygonInterior P).mem_nhds (hopen hmid_open))
    let Blft : Set ℂ := { z ∈ ball mid δ | z.re < x }
    let Brgt : Set ℂ := { z ∈ ball mid δ | x < z.re }
    have hBlft_conn : IsConnected Blft := by
      have hBlft_eq : Blft = ball mid δ ∩ { z : ℂ | z.re < x } := rfl
      rw [hBlft_eq]
      refine Convex.isConnected ((convex_ball mid δ).inter ?_) ⟨⟨x - δ / 2, (yB + yT) / 2⟩, ?_, ?_⟩
      · intro z hz w hw u v hu hv huv
        simp only [mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hz hw ⊢
        have hv_eq : v = 1 - u := by linarith
        subst hv_eq; rcases eq_or_lt_of_le hu with rfl | hu' <;> nlinarith
      · rw [Metric.mem_ball, dist_eq_norm,
          show (⟨x - δ / 2, (yB + yT) / 2⟩ : ℂ) - mid = ((-(δ / 2) : ℝ) : ℂ) by
            apply Complex.ext <;> simp [mid],
          Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ
      · change x - δ / 2 < x; linarith
    have hBrgt_conn : IsConnected Brgt := by
      have hBrgt_eq : Brgt = ball mid δ ∩ { z : ℂ | x < z.re } := rfl
      rw [hBrgt_eq]
      refine Convex.isConnected ((convex_ball mid δ).inter ?_) ⟨⟨x + δ / 2, (yB + yT) / 2⟩, ?_, ?_⟩
      · intro z hz w hw u v hu hv huv
        simp only [mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hz hw ⊢
        have hv_eq : v = 1 - u := by linarith
        subst hv_eq; rcases eq_or_lt_of_le hu with rfl | hu' <;> nlinarith
      · rw [Metric.mem_ball, dist_eq_norm,
          show (⟨x + δ / 2, (yB + yT) / 2⟩ : ℂ) - mid = ((δ / 2 : ℝ) : ℂ) by
            apply Complex.ext <;> simp [mid],
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ
      · change x < x + δ / 2; linarith
    have hBlft_sub : Blft ⊆ R₁ ∪ R₂ := fun z hz ↦
      hunion.symm ▸ polygonInterior_subset_polygonRegion P (hball_int hz.1)
    have hBrgt_sub : Brgt ⊆ R₁ ∪ R₂ := fun z hz ↦
      hunion.symm ▸ polygonInterior_subset_polygonRegion P (hball_int hz.1)
    have hBlft_disj : Disjoint Blft (R₁ ∩ R₂) := Set.disjoint_left.mpr fun z hz hI ↦
      hz.2.ne (hV_re z (hinter ▸ hI))
    have hBrgt_disj : Disjoint Brgt (R₁ ∩ R₂) := Set.disjoint_left.mpr fun z hz hI ↦
      hz.2.ne' (hV_re z (hinter ▸ hI))
    have hball_seg : ∀ z ∈ ball mid δ, z.re = x → z ∈ segment ℝ (⟨x, yB⟩ : ℂ) ⟨x, yT⟩ := by
      intro z hz hre
      have hzim_le : |z.im - (yB + yT) / 2| < δ := by
        have h1 := Metric.mem_ball.mp hz
        rw [dist_eq_norm, show z - mid = ((z.im - (yB + yT) / 2 : ℝ) : ℂ) * Complex.I by
          apply Complex.ext <;> simp [mid, hre], norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs] at h1
        exact h1
      have hzB : yB ≤ z.im := by
        by_contra hlt'; push Not at hlt'
        have hnotbd : (⟨x, yB⟩ : ℂ) ∈ polygonInterior P := by
          apply hball_int; rw [Metric.mem_ball, dist_eq_norm,
            show (⟨x, yB⟩ : ℂ) - mid = ((yB - (yB + yT) / 2 : ℝ) : ℂ) * Complex.I by
              apply Complex.ext <;> simp [mid], norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
          rw [abs_of_nonpos (by linarith)] at hzim_le; linarith
        exact (polygonInterior_eq_sdiff P ▸ hnotbd).2 hyB_bd
      have hzT : z.im ≤ yT := by
        by_contra hgt'; push Not at hgt'
        have hnotbd : (⟨x, yT⟩ : ℂ) ∈ polygonInterior P := by
          apply hball_int; rw [Metric.mem_ball, dist_eq_norm,
            show (⟨x, yT⟩ : ℂ) - mid = ((yT - (yB + yT) / 2 : ℝ) : ℂ) * Complex.I by
              apply Complex.ext <;> simp [mid], norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          rw [abs_of_nonneg (by linarith)] at hzim_le; linarith
        exact (polygonInterior_eq_sdiff P ▸ hnotbd).2 hyT_bd
      refine ⟨(yT - z.im) / (yT - yB), (z.im - yB) / (yT - yB),
        div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith),
        by field_simp [show yT - yB ≠ 0 by linarith]; ring, ?_⟩
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          add_zero, hre] <;>
        field_simp [show yT - yB ≠ 0 by linarith] <;> ring
    have hnot_both_R₁ : ¬ (Blft ⊆ R₁ ∧ Brgt ⊆ R₁) := by
      rintro ⟨hl1, hr1⟩
      have hball_R₁ : ball mid δ ⊆ R₁ := fun z hz ↦ by
        rcases lt_trichotomy z.re x with hlt | heq | hgt
        · exact hl1 ⟨hz, hlt⟩
        · exact (hinter ▸ hball_seg z hz heq).1
        · exact hr1 ⟨hz, hgt⟩
      exact (hfr₁ (openSegment_subset_segment ℝ _ _ hmid_open)).2
        (mem_interior.mpr ⟨ball mid δ, hball_R₁, isOpen_ball, Metric.mem_ball_self hδ⟩)
    have hnot_both_R₂ : ¬ (Blft ⊆ R₂ ∧ Brgt ⊆ R₂) := by
      rintro ⟨hl2, hr2⟩
      have hball_R₂ : ball mid δ ⊆ R₂ := fun z hz ↦ by
        rcases lt_trichotomy z.re x with hlt | heq | hgt
        · exact hl2 ⟨hz, hlt⟩
        · exact (hinter ▸ hball_seg z hz heq).2
        · exact hr2 ⟨hz, hgt⟩
      exact (hfr₂ (openSegment_subset_segment ℝ _ _ hmid_open)).2
        (mem_interior.mpr ⟨ball mid δ, hball_R₂, isOpen_ball, Metric.mem_ball_self hδ⟩)
    obtain ⟨a0, ha0_gt, ha0_lt⟩ : ∃ a0 : Fin ((hananX P p).card - 1),
        hananXEmb P p ⟨a0.val, by omega⟩ < x ∧ x < hananXEmb P p ⟨a0.val + 1, by omega⟩ := by
      obtain ⟨a0, _, _, hqc⟩ := exists_closedHananCell_mem hP p (hseg x hx_mem)
      rw [mem_closedHananCell_iff] at hqc
      exact ⟨a0, lt_of_le_of_ne hqc.1 fun h ↦ hx_notX (h ▸ hananXEmb_mem P p _),
        lt_of_le_of_ne hqc.2.1 fun h ↦ hx_notX (h ▸ hananXEmb_mem P p _)⟩
    let η : ℝ := min (min (x - a) (b - x)) (min (min (x - hananXEmb P p ⟨a0.val, by omega⟩)
      (hananXEmb P p ⟨a0.val + 1, by omega⟩ - x)) (δ / 2))
    have hη_pos : 0 < η := lt_min (lt_min (by linarith) (by linarith))
      (lt_min (lt_min (by linarith) (by linarith)) (half_pos hδ))
    have hstrip_mem : ∀ y ∈ Icc yB yT, ∀ t ∈ Icc (x - η / 2) (x + η / 2),
        (⟨t, y⟩ : ℂ) ∈ polygonRegion P := by
      intro y hy t ht
      have hyP : (⟨x, y⟩ : ℂ) ∈ polygonRegion P := by
        apply hV_sub
        refine ⟨(yT - y) / (yT - yB), (y - yB) / (yT - yB),
          div_nonneg (by linarith [hy.2]) (by linarith),
          div_nonneg (by linarith [hy.1]) (by linarith),
          by field_simp [show yT - yB ≠ 0 by linarith]; ring, ?_⟩
        apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;>
          field_simp [show yT - yB ≠ 0 by linarith] <;> ring
      have hη1 : η ≤ x - hananXEmb P p ⟨a0.val, by omega⟩ :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      have hη2 : η ≤ hananXEmb P p ⟨a0.val + 1, by omega⟩ - x :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
      exact strip_invariance_x hP p a0 hyP ha0_gt ha0_lt t (by linarith [ht.1]) (by linarith [ht.2])
    let Llft : Set ℂ := { z | yB ≤ z.im ∧ z.im ≤ yT ∧ z.re = x - η / 2 } ∪
      { z | z.im = y₀ ∧ a ≤ z.re ∧ z.re < x }
    let Lrgt : Set ℂ := { z | yB ≤ z.im ∧ z.im ≤ yT ∧ z.re = x + η / 2 } ∪
      { z | z.im = y₀ ∧ x < z.re ∧ z.re ≤ b }
    have hη_a : η ≤ x - a := (min_le_left _ _).trans (min_le_left _ _)
    have hη_b : η ≤ b - x := (min_le_left _ _).trans (min_le_right _ _)
    have hη_δ : η ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hLlft_sub : Llft ⊆ R₁ ∪ R₂ := by
      rintro z (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · rw [hunion, show z = ⟨x - η / 2, z.im⟩ from Complex.ext h3 rfl]
        exact hstrip_mem z.im ⟨h1, h2⟩ (x - η / 2) ⟨le_rfl, by linarith⟩
      · rw [hunion, show z = ⟨z.re, y₀⟩ from Complex.ext rfl h1]
        exact hseg z.re ⟨ha.1.trans h2, h3.le.trans hx_mem.2⟩
    have hLrgt_sub : Lrgt ⊆ R₁ ∪ R₂ := by
      rintro z (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · rw [hunion, show z = ⟨x + η / 2, z.im⟩ from Complex.ext h3 rfl]
        exact hstrip_mem z.im ⟨h1, h2⟩ (x + η / 2) ⟨by linarith, le_rfl⟩
      · rw [hunion, show z = ⟨z.re, y₀⟩ from Complex.ext rfl h1]
        exact hseg z.re ⟨hx_mem.1.trans h2.le, h3.trans hb.2⟩
    have hLlft_disj : Disjoint Llft (R₁ ∩ R₂) := Set.disjoint_left.mpr fun z hz hI ↦ by
      have hre := hV_re z (hinter ▸ hI)
      rcases hz with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> linarith
    have hLrgt_disj : Disjoint Lrgt (R₁ ∩ R₂) := Set.disjoint_left.mpr fun z hz hI ↦ by
      have hre := hV_re z (hinter ▸ hI)
      rcases hz with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> linarith
    have hLlft_conn : IsConnected Llft := by
      have hc1 : IsConnected { z : ℂ | yB ≤ z.im ∧ z.im ≤ yT ∧ z.re = x - η / 2 } := by
        refine Convex.isConnected (fun z₁ h₁ z₂ h₂ u v hu hv huv ↦ ?_)
          ⟨⟨x - η / 2, y₀⟩, hyB_le, hy0_le, rfl⟩
        rcases h₁ with ⟨h1a, h1b, h1c⟩; rcases h₂ with ⟨h2a, h2b, h2c⟩
        simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, add_zero, h1c, h2c]
        have hv_eq : v = 1 - u := by linarith
        subst hv_eq
        exact ⟨by nlinarith, by nlinarith, by ring⟩
      have hc2 : IsConnected { z : ℂ | z.im = y₀ ∧ a ≤ z.re ∧ z.re < x } := by
        refine Convex.isConnected (fun z₁ h₁ z₂ h₂ u v hu hv huv ↦ ?_)
          ⟨⟨x - η / 2, y₀⟩, rfl, by linarith, by linarith⟩
        rcases h₁ with ⟨h1a, h1b, h1c⟩; rcases h₂ with ⟨h2a, h2b, h2c⟩
        simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, add_zero, h1a, h2a]
        have hv_eq : v = 1 - u := by linarith
        subst hv_eq
        exact ⟨by ring, by nlinarith, by rcases eq_or_lt_of_le hu with rfl | hu' <;> nlinarith⟩
      exact ⟨hc1.nonempty.mono subset_union_left,
        hc1.isPreconnected.union' ⟨⟨x - η / 2, y₀⟩, ⟨hyB_le, hy0_le, rfl⟩,
          ⟨rfl, by linarith, by linarith⟩⟩ hc2.isPreconnected⟩
    have hLrgt_conn : IsConnected Lrgt := by
      have hc1 : IsConnected { z : ℂ | yB ≤ z.im ∧ z.im ≤ yT ∧ z.re = x + η / 2 } := by
        refine Convex.isConnected (fun z₁ h₁ z₂ h₂ u v hu hv huv ↦ ?_)
          ⟨⟨x + η / 2, y₀⟩, hyB_le, hy0_le, rfl⟩
        rcases h₁ with ⟨h1a, h1b, h1c⟩; rcases h₂ with ⟨h2a, h2b, h2c⟩
        simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, add_zero, h1c, h2c]
        have hv_eq : v = 1 - u := by linarith
        subst hv_eq
        exact ⟨by nlinarith, by nlinarith, by ring⟩
      have hc2 : IsConnected { z : ℂ | z.im = y₀ ∧ x < z.re ∧ z.re ≤ b } := by
        refine Convex.isConnected (fun z₁ h₁ z₂ h₂ u v hu hv huv ↦ ?_)
          ⟨⟨x + η / 2, y₀⟩, rfl, by linarith, by linarith⟩
        rcases h₁ with ⟨h1a, h1b, h1c⟩; rcases h₂ with ⟨h2a, h2b, h2c⟩
        simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, add_zero, h1a, h2a]
        have hv_eq : v = 1 - u := by linarith
        subst hv_eq
        exact ⟨by ring, by rcases eq_or_lt_of_le hu with rfl | hu' <;> nlinarith, by nlinarith⟩
      exact ⟨hc1.nonempty.mono subset_union_left,
        hc1.isPreconnected.union' ⟨⟨x + η / 2, y₀⟩, ⟨hyB_le, hy0_le, rfl⟩,
          ⟨rfl, by linarith, by linarith⟩⟩ hc2.isPreconnected⟩
    have hm_lft_B : (⟨x - η / 2, (yB + yT) / 2⟩ : ℂ) ∈ Blft := by
      refine ⟨?_, by change x - η / 2 < x; linarith⟩
      rw [Metric.mem_ball, dist_eq_norm,
        show (⟨x - η / 2, (yB + yT) / 2⟩ : ℂ) - mid = ((-(η / 2) : ℝ) : ℂ) by
          apply Complex.ext <;> simp [mid],
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hη_pos)]
      linarith
    have hm_rgt_B : (⟨x + η / 2, (yB + yT) / 2⟩ : ℂ) ∈ Brgt := by
      refine ⟨?_, by change x < x + η / 2; linarith⟩
      rw [Metric.mem_ball, dist_eq_norm,
        show (⟨x + η / 2, (yB + yT) / 2⟩ : ℂ) - mid = ((η / 2 : ℝ) : ℂ) by
          apply Complex.ext <;> simp [mid],
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hη_pos)]
      linarith
    have hlft_sides :=
      connected_subset_left_or_right_of_disjoint_inter hR₁ hR₂ hBlft_conn hBlft_sub hBlft_disj
    have hrgt_sides :=
      connected_subset_left_or_right_of_disjoint_inter hR₁ hR₂ hBrgt_conn hBrgt_sub hBrgt_disj
    have hLlft_sides :=
      connected_subset_left_or_right_of_disjoint_inter hR₁ hR₂ hLlft_conn hLlft_sub hLlft_disj
    have hLrgt_sides :=
      connected_subset_left_or_right_of_disjoint_inter hR₁ hR₂ hLrgt_conn hLrgt_sub hLrgt_disj
    have ha_Llft : (⟨a, y₀⟩ : ℂ) ∈ Llft := Or.inr ⟨rfl, le_rfl, hax⟩
    have hb_Lrgt : (⟨b, y₀⟩ : ℂ) ∈ Lrgt := Or.inr ⟨rfl, hxb, le_rfl⟩
    have hm_lft_L : (⟨x - η / 2, (yB + yT) / 2⟩ : ℂ) ∈ Llft :=
      Or.inl ⟨by linarith, by linarith, rfl⟩
    have hm_rgt_L : (⟨x + η / 2, (yB + yT) / 2⟩ : ℂ) ∈ Lrgt :=
      Or.inl ⟨by linarith, by linarith, rfl⟩
    have hopp : ((⟨a, y₀⟩ : ℂ) ∈ R₁ ∧ (⟨b, y₀⟩ : ℂ) ∈ R₂) ∨
        ((⟨a, y₀⟩ : ℂ) ∈ R₂ ∧ (⟨b, y₀⟩ : ℂ) ∈ R₁) := by
      rcases hlft_sides with hlR1 | hlR2 <;> rcases hrgt_sides with hrR1 | hrR2
      · exact False.elim (hnot_both_R₁ ⟨hlR1, hrR1⟩)
      · left
        have hL1 : Llft ⊆ R₁ := hLlft_sides.resolve_right fun hL2 ↦
          Set.disjoint_left.mp hBlft_disj hm_lft_B ⟨hlR1 hm_lft_B, hL2 hm_lft_L⟩
        have hL2 : Lrgt ⊆ R₂ := hLrgt_sides.resolve_left fun hL1' ↦
          Set.disjoint_left.mp hBrgt_disj hm_rgt_B ⟨hL1' hm_rgt_L, hrR2 hm_rgt_B⟩
        exact ⟨hL1 ha_Llft, hL2 hb_Lrgt⟩
      · right
        have hL2 : Llft ⊆ R₂ := hLlft_sides.resolve_left fun hL1 ↦
          Set.disjoint_left.mp hBlft_disj hm_lft_B ⟨hL1 hm_lft_L, hlR2 hm_lft_B⟩
        have hL1 : Lrgt ⊆ R₁ := hLrgt_sides.resolve_right fun hL2' ↦
          Set.disjoint_left.mp hBrgt_disj hm_rgt_B ⟨hrR1 hm_rgt_B, hL2' hm_rgt_L⟩
        exact ⟨hL2 ha_Llft, hL1 hb_Lrgt⟩
      · exact False.elim (hnot_both_R₂ ⟨hlR2, hrR2⟩)
    have hsep_add : ∀ c ∈ Icc x₁ x₂,
        ((p ∈ R₁ ∧ (⟨c, y₀⟩ : ℂ) ∈ R₂) ∨ (p ∈ R₂ ∧ (⟨c, y₀⟩ : ℂ) ∈ R₁)) →
        f x + |x - c| ≤ f c := by
      intro c hc hside
      have hle_enn : l1GeodesicEDist P p ⟨x, y₀⟩ + ENNReal.ofReal |x - c| ≤
          l1GeodesicEDist P p ⟨c, y₀⟩ := by
        refine le_l1GeodesicEDist fun π ↦ ?_
        obtain ⟨γ, hγ_img, _⟩ := rectilinearPath_to_path hp (hseg c hc) π
        let γC : Path p ⟨c, y₀⟩ :=
          { toFun := fun t ↦ (γ t : ℂ)
            continuous_toFun := continuous_subtype_val.comp γ.continuous
            source' := congrArg Subtype.val γ.source
            target' := congrArg Subtype.val γ.target }
        have hhit : ∃ t : I, γC t ∈ segment ℝ (⟨x, yB⟩ : ℂ) ⟨x, yT⟩ := by
          rcases hside with ⟨hp1, hc2⟩ | ⟨hp2, hc1⟩
          · rw [← hinter]
            exact path_hits_inter_of_closed_cover hR₁ hR₂ hp1 hc2 γC fun t ↦ hunion.symm ▸ (γ t).2
          · rw [← hinter, inter_comm]
            exact path_hits_inter_of_closed_cover hR₂ hR₁ hp2 hc1 γC fun t ↦
              (union_comm R₁ R₂ ▸ hunion).symm ▸ (γ t).2
        obtain ⟨t, ht⟩ := hhit
        have hw_img : γC t ∈ π.image := by rw [← hγ_img]; exact ⟨t, rfl⟩
        obtain ⟨π₁, π₂, hlen_eq⟩ := rectilinearPath_split_of_mem_image π hw_img
        let w := γC t
        have hw_re : w.re = x := hV_re w ht
        have hseg_wq : segment ℝ w ⟨x, y₀⟩ ⊆ polygonRegion P := by
          have hq_V : (⟨x, y₀⟩ : ℂ) ∈ segment ℝ (⟨x, yB⟩ : ℂ) ⟨x, yT⟩ := by
            refine ⟨(yT - y₀) / (yT - yB), (y₀ - yB) / (yT - yB),
              div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith),
              by field_simp [show yT - yB ≠ 0 by linarith]; ring, ?_⟩
            apply Complex.ext <;>
              simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
                Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                add_zero] <;>
              field_simp [show yT - yB ≠ 0 by linarith] <;> ring
          exact ((convex_segment _ _).segment_subset ht hq_V).trans hV_sub
        let segWQ : RectilinearPath (polygonRegion P) w ⟨x, y₀⟩ :=
          { pts := [w, ⟨x, y₀⟩]
            nonempty := List.cons_ne_nil _ _
            head_eq := rfl
            last_eq := rfl
            chain_valid := by
              rw [List.isChain_cons_cons]
              exact ⟨⟨isAxisAligned_iff.mpr (Or.inl hw_re), hseg_wq⟩, List.isChain_singleton _⟩ }
        have hsegWQ_len : segWQ.length = |w.im - y₀| := by
          rw [RectilinearPath.length_eq_foldl]; simp [segWQ, l1Dist_eq, hw_re]
        have hπ₂_ge : |x - c| + |w.im - y₀| ≤ π₂.length := by
          have hlow : ∀ (l : List ℂ) (hne : l ≠ []),
              l1Dist (l.head hne) (l.getLast hne) ≤
                (l.zip l.tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
            intro l; induction l with
            | nil => intro hne; exact absurd rfl hne
            | cons x' xs ih =>
              intro hne
              cases xs with
              | nil => simp [l1Dist_self]
              | cons y' ys =>
                have hne2 : y' :: ys ≠ [] := List.cons_ne_nil y' ys
                have h1 := ih hne2
                simp only [List.head_cons, List.getLast_cons hne2, List.tail_cons,
                  List.zip_cons_cons, List.foldl_cons, zero_add] at h1 ⊢
                have hsh := foldl_l1Dist_shift
                rw [hsh]
                exact (l1Dist_triangle x' y' _).trans (add_le_add le_rfl h1)
          have h := hlow π₂.pts π₂.nonempty
          rw [π₂.head_eq, π₂.last_eq, ← RectilinearPath.length_eq_foldl] at h
          rw [l1Dist_eq, hw_re] at h
          exact h
        let hpath := π₁.trans segWQ
        have hlen_le : hpath.length + |x - c| ≤ π.length := by
          dsimp only [hpath]
          rw [RectilinearPath.length_trans, hsegWQ_len, ← hlen_eq]; linarith
        calc l1GeodesicEDist P p ⟨x, y₀⟩ + ENNReal.ofReal |x - c|
            ≤ ENNReal.ofReal hpath.length + ENNReal.ofReal |x - c| :=
              add_le_add (l1GeodesicEDist_le hpath) le_rfl
          _ = ENNReal.ofReal (hpath.length + |x - c|) :=
              (ENNReal.ofReal_add hpath.length_nonneg (abs_nonneg _)).symm
          _ ≤ ENNReal.ofReal π.length := ENNReal.ofReal_le_ofReal hlen_le
      rw [← hf_eq x hx_mem, ← hf_eq c hc,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _)] at hle_enn
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle_enn
    rcases (hunion.symm ▸ hp : p ∈ R₁ ∪ R₂) with hp1 | hp2
    · rcases hopp with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
      · right
        have hge := hsep_add b hb (Or.inl ⟨hp1, hb2⟩)
        have hle := hf_tri x hx_mem b hb
        rw [abs_of_nonpos (by linarith), neg_sub] at hge hle; linarith
      · left
        have hge := hsep_add a ha (Or.inl ⟨hp1, ha2⟩)
        have hle := hf_tri x hx_mem a ha
        rw [abs_of_nonneg (by linarith)] at hge hle; linarith
    · rcases hopp with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
      · left
        have hge := hsep_add a ha (Or.inr ⟨hp2, ha1⟩)
        have hle := hf_tri x hx_mem a ha
        rw [abs_of_nonneg (by linarith)] at hge hle; linarith
      · right
        have hge := hsep_add b hb (Or.inr ⟨hp2, hb1⟩)
        have hle := hf_tri x hx_mem b hb
        rw [abs_of_nonpos (by linarith), neg_sub] at hge hle; linarith
  obtain ⟨xstar, hxstar_mem, hxstar_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨x₁, left_mem_Icc.mpr hx12⟩ hf_cont
  have hf_exact : ∀ x ∈ Icc x₁ x₂, f x = f xstar + |xstar - x| := by
    intro x hx
    rcases lt_trichotomy xstar x with hlt | rfl | hgt
    · rw [abs_of_nonpos (by linarith), neg_sub]
      apply le_antisymm
      · simpa [abs_of_nonpos (sub_nonpos.mpr hlt.le), neg_sub] using hf_tri xstar hxstar_mem x hx
      · by_contra hlt'; push Not at hlt'
        let ε := (f xstar + (x - xstar) - f x) / 4
        have hε : 0 < ε := by dsimp only [ε]; linarith
        have hinf : (Ioo xstar (min x (xstar + ε))).Infinite :=
          Set.Ioo_infinite (lt_min hlt (by linarith))
        obtain ⟨t, ht_Ioo, ht_notX⟩ := (hinf.sdiff (hananX P p).finite_toSet).nonempty
        have ht_lt_x : t < x := lt_of_lt_of_le ht_Ioo.2 (min_le_left _ _)
        have ht_lt_eps : t < xstar + ε := lt_of_lt_of_le ht_Ioo.2 (min_le_right _ _)
        have ht_mem : t ∈ Icc x₁ x₂ := ⟨hxstar_mem.1.trans ht_Ioo.1.le, ht_lt_x.le.trans hx.2⟩
        rcases hdich xstar x t hxstar_mem hx ht_Ioo.1 ht_lt_x ht_notX with h1 | h2
        · have hmin : f xstar ≤ f t := hxstar_min ht_mem; linarith [ht_Ioo.1]
        · have hmin : f xstar ≤ f t := hxstar_min ht_mem; dsimp only [ε] at ht_lt_eps; linarith
    · simp
    · rw [abs_of_nonneg (by linarith)]
      apply le_antisymm
      · simpa [abs_of_nonneg (sub_nonneg.mpr hgt.le)] using hf_tri xstar hxstar_mem x hx
      · by_contra hlt'; push Not at hlt'
        let ε := (f xstar + (xstar - x) - f x) / 4
        have hε : 0 < ε := by dsimp only [ε]; linarith
        have hinf : (Ioo (max x (xstar - ε)) xstar).Infinite :=
          Set.Ioo_infinite (max_lt hgt (by linarith))
        obtain ⟨t, ht_Ioo, ht_notX⟩ := (hinf.sdiff (hananX P p).finite_toSet).nonempty
        have hx_lt_t : x < t := lt_of_le_of_lt (le_max_left _ _) ht_Ioo.1
        have heps_lt_t : xstar - ε < t := lt_of_le_of_lt (le_max_right _ _) ht_Ioo.1
        have ht_mem : t ∈ Icc x₁ x₂ := ⟨hx.1.trans hx_lt_t.le, ht_Ioo.2.le.trans hxstar_mem.2⟩
        rcases hdich x xstar t hx hxstar_mem hx_lt_t ht_Ioo.2 ht_notX with h1 | h2
        · have hmin : f xstar ≤ f t := hxstar_min ht_mem; dsimp only [ε] at heps_lt_t; linarith
        · have hmin : f xstar ≤ f t := hxstar_min ht_mem; linarith [ht_Ioo.2]
  refine ⟨xstar, ⟨hxstar_mem, fun x hx ↦ ?_⟩, fun x' ⟨hx'_mem, hx'_eq⟩ ↦ ?_⟩
  · rw [← hf_eq xstar hxstar_mem, ← hf_eq x hx,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _), hf_exact x hx]
  · have h1 := hx'_eq xstar hxstar_mem
    have h2 : f x' + |x' - xstar| = f xstar := by
      rw [← hf_eq x' hx'_mem, ← hf_eq xstar hxstar_mem,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _)] at h1
      exact (ENNReal.ofReal_eq_ofReal_iff (add_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
        ENNReal.toReal_nonneg).mp h1
    have h3 : f xstar ≤ f x' := hxstar_min hx'_mem
    exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (x' - xstar)]))

/-- **Orthogonal L1 Additivity & Unique Closest Point (`main.tex:99`)**:
For any simple orthogonal polygon `P`, any point `p ∈ polygonRegion P`, and any axis-aligned
segment `segment ℝ u v ⊆ polygonRegion P`, there exists a unique point `p' ∈ segment ℝ u v` such
that for every `q ∈ segment ℝ u v`,
`l1GeodesicEDist P p p' + ENNReal.ofReal (l1Dist p' q) = l1GeodesicEDist P p q`. -/
theorem exists_unique_l1_closest_on_axisAligned_segment {P : SimplePolygon ℝ ℂ}
    [NeZero P.numVertices] (hP : IsOrthogonalPolygon P) {p u v : ℂ}
    (hp : p ∈ polygonRegion P) (hax : IsAxisAligned u v) (hseg : segment ℝ u v ⊆ polygonRegion P) :
    ∃! p' : ℂ, p' ∈ segment ℝ u v ∧
      ∀ q ∈ segment ℝ u v,
        l1GeodesicEDist P p p' + ENNReal.ofReal (l1Dist p' q) = l1GeodesicEDist P p q := by
  rw [isAxisAligned_iff] at hax
  rcases hax with hre | him
  · let x₀ := u.re
    let y₁ := min u.im v.im
    let y₂ := max u.im v.im
    have hseg_iff : ∀ q : ℂ, q ∈ segment ℝ u v ↔ q.re = x₀ ∧ q.im ∈ Icc y₁ y₂ := by
      intro q; constructor
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        have hqre : (a • u + b • v).re = x₀ := by
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, ← hre]
          linear_combination x₀ * hab
        have hqim : (a • u + b • v).im = a * u.im + b * v.im := by
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
        refine ⟨hqre, ?_, ?_⟩
        · have hb_eq : b = 1 - a := by linarith
          subst hb_eq; rw [hqim]; nlinarith [min_le_left u.im v.im, min_le_right u.im v.im]
        · have hb_eq : b = 1 - a := by linarith
          subst hb_eq; rw [hqim]; nlinarith [le_max_left u.im v.im, le_max_right u.im v.im]
      · rintro ⟨hqre, hq1, hq2⟩
        by_cases huv_im : u.im = v.im
        · have hqim : q.im = u.im := by
            have : y₁ = u.im := by dsimp only [y₁]; rw [huv_im, min_self]
            have : y₂ = u.im := by dsimp only [y₂]; rw [huv_im, max_self]
            linarith
          have hqu : q = u := Complex.ext hqre hqim
          rw [hqu]; exact left_mem_segment ℝ u v
        · let b := (q.im - u.im) / (v.im - u.im)
          have hb0 : 0 ≤ b := by
            rcases lt_or_gt_of_ne huv_im with hlt | hgt
            · have hy1 : y₁ = u.im := min_eq_left hlt.le
              exact div_nonneg (by linarith) (by linarith)
            · have hy2 : y₂ = u.im := max_eq_left hgt.le
              exact div_nonneg_of_nonpos (by linarith) (by linarith)
          have hb1 : b ≤ 1 := by
            rcases lt_or_gt_of_ne huv_im with hlt | hgt
            · have hy2 : y₂ = v.im := max_eq_right hlt.le
              exact (div_le_one (by linarith)).mpr (by linarith)
            · have hy1 : y₁ = v.im := min_eq_right hgt.le
              rw [div_le_iff_of_neg (by linarith)]; linarith
          refine ⟨1 - b, b, by linarith, hb0, by ring, ?_⟩
          apply Complex.ext
          · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, ← hre, hqre]
            dsimp only [x₀]; ring
          · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero, b]
            field_simp [sub_ne_zero.mpr (Ne.symm huv_im)]; ring
    have hseg_Icc : ∀ y ∈ Icc y₁ y₂, (⟨x₀, y⟩ : ℂ) ∈ polygonRegion P := fun y hy ↦
      hseg ((hseg_iff ⟨x₀, y⟩).mpr ⟨rfl, hy⟩)
    obtain ⟨ystar, ⟨hystar_mem, hystar_add⟩, hystar_uniq⟩ :=
      exists_unique_l1_closest_vertical hP hp min_le_max hseg_Icc
    refine ⟨⟨x₀, ystar⟩, ⟨(hseg_iff ⟨x₀, ystar⟩).mpr ⟨rfl, hystar_mem⟩, fun q hq ↦ ?_⟩,
      fun q' ⟨hq'_seg, hq'_add⟩ ↦ ?_⟩
    · obtain ⟨hqre, hqim⟩ := (hseg_iff q).mp hq
      have hqeq : q = ⟨x₀, q.im⟩ := Complex.ext hqre rfl
      rw [hqeq, l1Dist_eq]; simp only [sub_self, abs_zero, zero_add]
      exact hystar_add q.im hqim
    · obtain ⟨hq're, hq'im⟩ := (hseg_iff q').mp hq'_seg
      have hq'eq : q' = ⟨x₀, q'.im⟩ := Complex.ext hq're rfl
      have hyeq : q'.im = ystar := hystar_uniq q'.im ⟨hq'im, fun y hy ↦ by
        have h := hq'_add ⟨x₀, y⟩ ((hseg_iff ⟨x₀, y⟩).mpr ⟨rfl, hy⟩)
        rw [hq'eq, l1Dist_eq] at h
        simpa only [sub_self, abs_zero, zero_add] using h⟩
      exact Complex.ext hq're hyeq
  · let y₀ := u.im
    let x₁ := min u.re v.re
    let x₂ := max u.re v.re
    have hseg_iff : ∀ q : ℂ, q ∈ segment ℝ u v ↔ q.im = y₀ ∧ q.re ∈ Icc x₁ x₂ := by
      intro q; constructor
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        have hqim : (a • u + b • v).im = y₀ := by
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, ← him]
          linear_combination y₀ * hab
        have hqre : (a • u + b • v).re = a * u.re + b * v.re := by
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
        refine ⟨hqim, ?_, ?_⟩
        · have hb_eq : b = 1 - a := by linarith
          subst hb_eq; rw [hqre]; nlinarith [min_le_left u.re v.re, min_le_right u.re v.re]
        · have hb_eq : b = 1 - a := by linarith
          subst hb_eq; rw [hqre]; nlinarith [le_max_left u.re v.re, le_max_right u.re v.re]
      · rintro ⟨hqim, hq1, hq2⟩
        by_cases huv_re : u.re = v.re
        · have hqre : q.re = u.re := by
            have : x₁ = u.re := by dsimp only [x₁]; rw [huv_re, min_self]
            have : x₂ = u.re := by dsimp only [x₂]; rw [huv_re, max_self]
            linarith
          have hqu : q = u := Complex.ext hqre hqim
          rw [hqu]; exact left_mem_segment ℝ u v
        · let b := (q.re - u.re) / (v.re - u.re)
          have hb0 : 0 ≤ b := by
            rcases lt_or_gt_of_ne huv_re with hlt | hgt
            · have hx1 : x₁ = u.re := min_eq_left hlt.le
              exact div_nonneg (by linarith) (by linarith)
            · have hx2 : x₂ = u.re := max_eq_left hgt.le
              exact div_nonneg_of_nonpos (by linarith) (by linarith)
          have hb1 : b ≤ 1 := by
            rcases lt_or_gt_of_ne huv_re with hlt | hgt
            · have hx2 : x₂ = v.re := max_eq_right hlt.le
              exact (div_le_one (by linarith)).mpr (by linarith)
            · have hx1 : x₁ = v.re := min_eq_right hgt.le
              rw [div_le_iff_of_neg (by linarith)]; linarith
          refine ⟨1 - b, b, by linarith, hb0, by ring, ?_⟩
          apply Complex.ext
          · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, b]
            field_simp [sub_ne_zero.mpr (Ne.symm huv_re)]; ring
          · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero, ← him, hqim]
            dsimp only [y₀]; ring
    have hseg_Icc : ∀ x ∈ Icc x₁ x₂, (⟨x, y₀⟩ : ℂ) ∈ polygonRegion P := fun x hx ↦
      hseg ((hseg_iff ⟨x, y₀⟩).mpr ⟨rfl, hx⟩)
    obtain ⟨xstar, ⟨hxstar_mem, hxstar_add⟩, hxstar_uniq⟩ :=
      exists_unique_l1_closest_horizontal hP hp min_le_max hseg_Icc
    refine ⟨⟨xstar, y₀⟩, ⟨(hseg_iff ⟨xstar, y₀⟩).mpr ⟨rfl, hxstar_mem⟩, fun q hq ↦ ?_⟩,
      fun q' ⟨hq'_seg, hq'_add⟩ ↦ ?_⟩
    · obtain ⟨hqim, hqre⟩ := (hseg_iff q).mp hq
      have hqeq : q = ⟨q.re, y₀⟩ := Complex.ext rfl hqim
      rw [hqeq, l1Dist_eq]; simp only [sub_self, abs_zero, add_zero]
      exact hxstar_add q.re hqre
    · obtain ⟨hq'im, hq're⟩ := (hseg_iff q').mp hq'_seg
      have hq'eq : q' = ⟨q'.re, y₀⟩ := Complex.ext rfl hq'im
      have hxeq : q'.re = xstar := hxstar_uniq q'.re ⟨hq're, fun x hx ↦ by
        have h := hq'_add ⟨x, y₀⟩ ((hseg_iff ⟨x, y₀⟩).mpr ⟨rfl, hx⟩)
        rw [hq'eq, l1Dist_eq] at h
        simpa only [sub_self, abs_zero, add_zero] using h⟩
      exact Complex.ext hxeq hq'im

/-- **Greedy Detour Replacement (`main.tex:99`)**: if `p'` is the unique L1 closest point on an
axis-aligned segment `segment ℝ u v ⊆ polygonRegion P` from `p`, then for any `q ∈ segment ℝ u v`
and any target `r ∈ polygonRegion P`,
`l1GeodesicEDist P p p' + l1GeodesicEDist P p' r ≤
  l1GeodesicEDist P p q + l1GeodesicEDist P q r`. -/
theorem l1_greedy_replacement_le {P : SimplePolygon ℝ ℂ} {p p' q r u v : ℂ}
    (hax : IsAxisAligned u v) (hseg : segment ℝ u v ⊆ polygonRegion P)
    (hp' : p' ∈ segment ℝ u v) (hq : q ∈ segment ℝ u v)
    (hadd : l1GeodesicEDist P p p' + ENNReal.ofReal (l1Dist p' q) = l1GeodesicEDist P p q) :
    l1GeodesicEDist P p p' + l1GeodesicEDist P p' r ≤
      l1GeodesicEDist P p q + l1GeodesicEDist P q r := by
  have hseg_pq : segment ℝ p' q ⊆ polygonRegion P :=
    ((convex_segment u v).segment_subset hp' hq).trans hseg
  have hax_pq : IsAxisAligned p' q := by
    have h1 := (isAxisAligned_of_mem_segment hax hp').1
    have h2 := (isAxisAligned_of_mem_segment hax hq).1
    rw [isAxisAligned_iff] at hax h1 h2 ⊢
    rcases hax with hre | him
    · rcases hp' with ⟨a1, b1, _, _, hab1, rfl⟩
      rcases hq with ⟨a2, b2, _, _, hab2, rfl⟩
      left
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, ← hre]
      linear_combination u.re * (hab1 - hab2)
    · rcases hp' with ⟨a1, b1, _, _, hab1, rfl⟩
      rcases hq with ⟨a2, b2, _, _, hab2, rfl⟩
      right
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, ← him]
      linear_combination u.im * (hab1 - hab2)
  let seg : RectilinearPath (polygonRegion P) p' q :=
    { pts := [p', q]
      nonempty := List.cons_ne_nil _ _
      head_eq := rfl
      last_eq := rfl
      chain_valid := by
        rw [List.isChain_cons_cons]; exact ⟨⟨hax_pq, hseg_pq⟩, List.isChain_singleton q⟩ }
  have hseg_len : seg.length = l1Dist p' q := by
    rw [RectilinearPath.length_eq_foldl]; simp [seg]
  have hp'q : l1GeodesicEDist P p' q ≤ ENNReal.ofReal (l1Dist p' q) :=
    hseg_len ▸ l1GeodesicEDist_le seg
  calc l1GeodesicEDist P p p' + l1GeodesicEDist P p' r
      ≤ l1GeodesicEDist P p p' + (l1GeodesicEDist P p' q + l1GeodesicEDist P q r) :=
        add_le_add le_rfl (l1GeodesicEDist_triangle P p' q r)
    _ ≤ l1GeodesicEDist P p p' + (ENNReal.ofReal (l1Dist p' q) + l1GeodesicEDist P q r) :=
        add_le_add le_rfl (add_le_add hp'q le_rfl)
    _ = (l1GeodesicEDist P p p' + ENNReal.ofReal (l1Dist p' q)) + l1GeodesicEDist P q r := by
        rw [add_assoc]
    _ = l1GeodesicEDist P p q + l1GeodesicEDist P q r := by rw [hadd]

/-! ### Part 4: Hanan-Grid Integrality of Closest Points (`main.tex:99-100`) -/

/-- Projection of a rectilinear path staying in a horizontal Hanan strip `[y_b, y_{b+1}]` onto
either boundary line `t₀ ∈ {y_b, y_{b+1}}` saves at least `|a.im - b.im|` in L1 length. -/
private lemma project_strip_y_rectilinearPath {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) (s : ℂ) (b0 : Fin ((hananY P s).card - 1))
    {t₀ : ℝ} (ht₀ : hananYEmb P s ⟨b0.val, by omega⟩ ≤ t₀ ∧
      t₀ ≤ hananYEmb P s ⟨b0.val + 1, by omega⟩)
    {a c : ℂ} (π : RectilinearPath (polygonRegion P) a c)
    (ha_im : a.im = t₀)
    (hstrip : ∀ z ∈ π.pts,
      z.im = t₀ ∨ (hananYEmb P s ⟨b0.val, by omega⟩ < z.im ∧
        z.im < hananYEmb P s ⟨b0.val + 1, by omega⟩)) :
    ∃ π' : RectilinearPath (polygonRegion P) a ⟨c.re, t₀⟩,
      π'.length + |t₀ - c.im| ≤ π.length := by
  let proj : ℂ → ℂ := fun z ↦ ⟨z.re, t₀⟩
  have hproj_mem : ∀ z ∈ polygonRegion P,
      (z.im = t₀ ∨ (hananYEmb P s ⟨b0.val, by omega⟩ < z.im ∧
        z.im < hananYEmb P s ⟨b0.val + 1, by omega⟩)) →
      proj z ∈ polygonRegion P := by
    intro z hz hcond
    rcases hcond with heq | ⟨hlo, hhi⟩
    · have : proj z = z := Complex.ext rfl heq.symm
      rwa [this]
    · exact strip_invariance_y hP s b0 hz hlo hhi t₀ ht₀.1 ht₀.2
  have hmain : ∀ (l : List ℂ) (hne : l ≠ [])
      (hch : l.IsChain (fun u v ↦ IsAxisAligned u v ∧ segment ℝ u v ⊆ polygonRegion P))
      (hl : ∀ z ∈ l, z.im = t₀ ∨ (hananYEmb P s ⟨b0.val, by omega⟩ < z.im ∧
        z.im < hananYEmb P s ⟨b0.val + 1, by omega⟩)),
      (l.map proj).IsChain (fun u v ↦ IsAxisAligned u v ∧ segment ℝ u v ⊆ polygonRegion P) ∧
      ((l.map proj).zip (l.map proj).tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 +
          |(l.head hne).im - (l.getLast hne).im| ≤
        (l.zip l.tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons x xs ih =>
      intro hne hch hl
      cases xs with
      | nil =>
        refine ⟨List.isChain_singleton _, by simp⟩
      | cons y ys =>
        rw [List.isChain_cons_cons] at hch
        have hne2 : y :: ys ≠ [] := List.cons_ne_nil y ys
        obtain ⟨hch2, hlen2⟩ := ih hne2 hch.2 (fun z hz ↦ hl z (List.mem_cons_of_mem x hz))
        have hx_cond := hl x (List.mem_cons_self)
        have hy_cond := hl y (List.mem_cons_of_mem x (List.mem_cons_self))
        have hseg_proj : IsAxisAligned (proj x) (proj y) ∧
            segment ℝ (proj x) (proj y) ⊆ polygonRegion P := by
          refine ⟨isAxisAligned_iff.mpr (Or.inr rfl), ?_⟩
          rcases isAxisAligned_iff.mp hch.1.1 with hre | him
          · have hpeq : proj x = proj y := Complex.ext hre rfl
            rw [hpeq, segment_same, singleton_subset_iff]
            exact hproj_mem y (hch.1.2 (right_mem_segment ℝ x y)) hy_cond
          · rintro z ⟨u, v, hu, hv, huv, rfl⟩
            let w := u • x + v • y
            have hw_seg : w ∈ segment ℝ x y := ⟨u, v, hu, hv, huv, rfl⟩
            have hw_im : w.im = x.im := by
              simp only [w, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, add_zero, ← him]
              linear_combination x.im * huv
            have hzeq : u • proj x + v • proj y = proj w := by
              apply Complex.ext <;>
                simp only [proj, w, Complex.add_re, Complex.add_im, Complex.real_smul,
                  Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
                  sub_zero, add_zero]
              linear_combination t₀ * huv
            rw [hzeq]
            exact hproj_mem w (hch.1.2 hw_seg) (hw_im.symm ▸ hx_cond)
        refine ⟨by simp only [List.map_cons, List.isChain_cons_cons]; exact ⟨hseg_proj, hch2⟩, ?_⟩
        have hsh := foldl_l1Dist_shift
        simp only [List.map_cons, List.tail_cons, List.zip_cons_cons, List.foldl_cons, zero_add,
          List.head_cons, List.getLast_cons hne2] at hlen2 ⊢
        rw [hsh _ (l1Dist (proj x) (proj y)), hsh _ (l1Dist x y)]
        have hdist_proj : l1Dist (proj x) (proj y) + |x.im - y.im| = l1Dist x y := by
          simp [proj, l1Dist_eq]
        have htri_im : |x.im - ((y :: ys).getLast hne2).im| ≤
            |x.im - y.im| + |y.im - ((y :: ys).getLast hne2).im| := by
          have := abs_add_le (x.im - y.im) (y.im - ((y :: ys).getLast hne2).im)
          simpa [sub_add_sub_cancel] using this
        linarith
  obtain ⟨hch_m, hlen_m⟩ := hmain π.pts π.nonempty π.chain_valid hstrip
  have hne_m : π.pts.map proj ≠ [] := by simp [π.nonempty]
  have hhead_m : (π.pts.map proj).head hne_m = a := by
    rw [List.head_map, π.head_eq]; exact Complex.ext rfl ha_im.symm
  have hlast_m : (π.pts.map proj).getLast hne_m = ⟨c.re, t₀⟩ := by
    rw [List.getLast_map, π.last_eq]
  let π' : RectilinearPath (polygonRegion P) a ⟨c.re, t₀⟩ :=
    { pts := π.pts.map proj, nonempty := hne_m, head_eq := hhead_m, last_eq := hlast_m,
      chain_valid := hch_m }
  refine ⟨π', ?_⟩
  rw [RectilinearPath.length_eq_foldl, RectilinearPath.length_eq_foldl]
  rw [π.head_eq, π.last_eq, ha_im] at hlen_m
  exact hlen_m

/-- Symmetric projection of a rectilinear path staying in a vertical Hanan strip `[x_a, x_{a+1}]`
onto either boundary line `t₀ ∈ {x_a, x_{a+1}}`. -/
private lemma project_strip_x_rectilinearPath {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) (s : ℂ) (a0 : Fin ((hananX P s).card - 1))
    {t₀ : ℝ} (ht₀ : hananXEmb P s ⟨a0.val, by omega⟩ ≤ t₀ ∧
      t₀ ≤ hananXEmb P s ⟨a0.val + 1, by omega⟩)
    {a c : ℂ} (π : RectilinearPath (polygonRegion P) a c)
    (ha_re : a.re = t₀)
    (hstrip : ∀ z ∈ π.pts,
      z.re = t₀ ∨ (hananXEmb P s ⟨a0.val, by omega⟩ < z.re ∧
        z.re < hananXEmb P s ⟨a0.val + 1, by omega⟩)) :
    ∃ π' : RectilinearPath (polygonRegion P) a ⟨t₀, c.im⟩,
      π'.length + |t₀ - c.re| ≤ π.length := by
  let proj : ℂ → ℂ := fun z ↦ ⟨t₀, z.im⟩
  have hproj_mem : ∀ z ∈ polygonRegion P,
      (z.re = t₀ ∨ (hananXEmb P s ⟨a0.val, by omega⟩ < z.re ∧
        z.re < hananXEmb P s ⟨a0.val + 1, by omega⟩)) →
      proj z ∈ polygonRegion P := by
    intro z hz hcond
    rcases hcond with heq | ⟨hlo, hhi⟩
    · have : proj z = z := Complex.ext heq.symm rfl; rwa [this]
    · exact strip_invariance_x hP s a0 hz hlo hhi t₀ ht₀.1 ht₀.2
  have hmain : ∀ (l : List ℂ) (hne : l ≠ [])
      (hch : l.IsChain (fun u v ↦ IsAxisAligned u v ∧ segment ℝ u v ⊆ polygonRegion P))
      (hl : ∀ z ∈ l, z.re = t₀ ∨ (hananXEmb P s ⟨a0.val, by omega⟩ < z.re ∧
        z.re < hananXEmb P s ⟨a0.val + 1, by omega⟩)),
      (l.map proj).IsChain (fun u v ↦ IsAxisAligned u v ∧ segment ℝ u v ⊆ polygonRegion P) ∧
      ((l.map proj).zip (l.map proj).tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 +
          |(l.head hne).re - (l.getLast hne).re| ≤
        (l.zip l.tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons x xs ih =>
      intro hne hch hl
      cases xs with
      | nil => refine ⟨List.isChain_singleton _, by simp⟩
      | cons y ys =>
        rw [List.isChain_cons_cons] at hch
        have hne2 : y :: ys ≠ [] := List.cons_ne_nil y ys
        obtain ⟨hch2, hlen2⟩ := ih hne2 hch.2 (fun z hz ↦ hl z (List.mem_cons_of_mem x hz))
        have hx_cond := hl x (List.mem_cons_self)
        have hy_cond := hl y (List.mem_cons_of_mem x (List.mem_cons_self))
        have hseg_proj : IsAxisAligned (proj x) (proj y) ∧
            segment ℝ (proj x) (proj y) ⊆ polygonRegion P := by
          refine ⟨isAxisAligned_iff.mpr (Or.inl rfl), ?_⟩
          rcases isAxisAligned_iff.mp hch.1.1 with hre | him
          · rintro z ⟨u, v, hu, hv, huv, rfl⟩
            let w := u • x + v • y
            have hw_seg : w ∈ segment ℝ x y := ⟨u, v, hu, hv, huv, rfl⟩
            have hw_re : w.re = x.re := by
              simp only [w, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, ← hre]
              linear_combination x.re * huv
            have hzeq : u • proj x + v • proj y = proj w := by
              apply Complex.ext <;>
                simp only [proj, w, Complex.add_re, Complex.add_im, Complex.real_smul,
                  Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
                  sub_zero, add_zero]
              linear_combination t₀ * huv
            rw [hzeq]
            exact hproj_mem w (hch.1.2 hw_seg) (hw_re.symm ▸ hx_cond)
          · have hpeq : proj x = proj y := Complex.ext rfl him
            rw [hpeq, segment_same, singleton_subset_iff]
            exact hproj_mem y (hch.1.2 (right_mem_segment ℝ x y)) hy_cond
        refine ⟨by simp only [List.map_cons, List.isChain_cons_cons]; exact ⟨hseg_proj, hch2⟩, ?_⟩
        have hsh := foldl_l1Dist_shift
        simp only [List.map_cons, List.tail_cons, List.zip_cons_cons, List.foldl_cons, zero_add,
          List.head_cons, List.getLast_cons hne2] at hlen2 ⊢
        rw [hsh _ (l1Dist (proj x) (proj y)), hsh _ (l1Dist x y)]
        have hdist_proj : l1Dist (proj x) (proj y) + |x.re - y.re| = l1Dist x y := by
          simp [proj, l1Dist_eq]; ring
        have htri_re : |x.re - ((y :: ys).getLast hne2).re| ≤
            |x.re - y.re| + |y.re - ((y :: ys).getLast hne2).re| := by
          have := abs_add_le (x.re - y.re) (y.re - ((y :: ys).getLast hne2).re)
          simpa [sub_add_sub_cancel] using this
        linarith
  obtain ⟨hch_m, hlen_m⟩ := hmain π.pts π.nonempty π.chain_valid hstrip
  have hne_m : π.pts.map proj ≠ [] := by simp [π.nonempty]
  have hhead_m : (π.pts.map proj).head hne_m = a := by
    rw [List.head_map, π.head_eq]; exact Complex.ext ha_re.symm rfl
  have hlast_m : (π.pts.map proj).getLast hne_m = ⟨t₀, c.im⟩ := by
    rw [List.getLast_map, π.last_eq]
  let π' : RectilinearPath (polygonRegion P) a ⟨t₀, c.im⟩ :=
    { pts := π.pts.map proj, nonempty := hne_m, head_eq := hhead_m, last_eq := hlast_m,
      chain_valid := hch_m }
  refine ⟨π', ?_⟩
  rw [RectilinearPath.length_eq_foldl, RectilinearPath.length_eq_foldl]
  rw [π.head_eq, π.last_eq, ha_re] at hlen_m
  exact hlen_m

/-- Suffix extraction at the last boundary crossing of an open horizontal strip `(lo, hi)`: if `p`
is outside `(lo, hi)` and `c` is inside `(lo, hi)`, any rectilinear path `π : p → c` splits at a
point `w` with `w.im ∈ {lo, hi}` such that the entire suffix `w →
  c` stays in `{w.im} ∪ (lo, hi)`. -/
private lemma split_last_strip_entry_y {R : Set ℂ} {p c : ℂ} {lo hi : ℝ} (_hlohi : lo < hi)
    (hp : p.im ≤ lo ∨ hi ≤ p.im) (hc : lo < c.im ∧ c.im < hi)
    (π : RectilinearPath R p c) :
    ∃ (t₀ : ℝ) (_ : t₀ = lo ∨ t₀ = hi) (w : ℂ)
      (π₁ : RectilinearPath R p w) (π₂ : RectilinearPath R w c),
      w.im = t₀ ∧
      (∀ z ∈ π₂.pts, z.im = t₀ ∨ (lo < z.im ∧ z.im < hi)) ∧
      π₁.length + π₂.length = π.length := by
  have hsh := foldl_l1Dist_shift
  have hmain : ∀ (l : List ℂ) (hne : l ≠ []) (a' b' : ℂ),
      l.head hne = a' → l.getLast hne = b' →
      l.IsChain (fun u v ↦ IsAxisAligned u v ∧ segment ℝ u v ⊆ R) →
      (∃ z ∈ l, z.im ≤ lo ∨ hi ≤ z.im) →
      (lo < b'.im ∧ b'.im < hi) →
      ∃ (t₀ : ℝ) (_ : t₀ = lo ∨ t₀ = hi) (w : ℂ)
        (π₁ : RectilinearPath R a' w) (π₂ : RectilinearPath R w b'),
        w.im = t₀ ∧
        (∀ z ∈ π₂.pts, z.im = t₀ ∨ (lo < z.im ∧ z.im < hi)) ∧
        π₁.length + π₂.length = (l.zip l.tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons x xs ih =>
      intro hne a' b' ha' hb' hch hex_out hlast_in
      have hxa : x = a' := by simpa using ha'
      subst hxa
      cases xs with
      | nil =>
        have hxb : x = b' := by simpa using hb'
        subst hxb
        obtain ⟨z, hz, hz_out⟩ := hex_out
        rw [List.mem_singleton] at hz; subst hz
        rcases hz_out with h | h <;> linarith
      | cons y ys =>
        rw [List.isChain_cons_cons] at hch
        have hne2 : y :: ys ≠ [] := List.cons_ne_nil y ys
        have hb2 : (y :: ys).getLast hne2 = b' := by simpa using hb'
        by_cases htail_out : ∃ z ∈ y :: ys, z.im ≤ lo ∨ hi ≤ z.im
        · obtain ⟨t₀, ht₀, w, π₁', π₂', hw_im, hstr, hlen'⟩ :=
          ih hne2 y b' rfl hb2 hch.2 htail_out hlast_in
          let seg : RectilinearPath R x y :=
            { pts := [x, y], nonempty := List.cons_ne_nil _ _, head_eq := rfl, last_eq := rfl,
              chain_valid := by
                rw [List.isChain_cons_cons]; exact ⟨hch.1, List.isChain_singleton y⟩ }
          have hseg_len : seg.length = l1Dist x y := by
            rw [RectilinearPath.length_eq_foldl]; simp [seg]
          refine ⟨t₀, ht₀, w, seg.trans π₁', π₂', hw_im, hstr, ?_⟩
          rw [RectilinearPath.length_trans, hseg_len, add_assoc, hlen']
          simp only [List.tail_cons, List.zip_cons_cons, List.foldl_cons, zero_add]
          rw [hsh _ (l1Dist x y)]
        · have hall : ∀ z ∈ y :: ys, lo < z.im ∧ z.im < hi := fun z hz ↦ by
            have hnot : ¬ (z.im ≤ lo ∨ hi ≤ z.im) := fun h ↦ htail_out ⟨z, hz, h⟩
            push Not at hnot; exact hnot
          have hx_out : x.im ≤ lo ∨ hi ≤ x.im := by
            obtain ⟨z, hz, hz_out⟩ := hex_out
            rw [List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact hz_out
            · exact False.elim (htail_out ⟨z, hz', hz_out⟩)
          have hy_in := hall y (List.mem_cons_self)
          have hre_xy : x.re = y.re := by
            rcases isAxisAligned_iff.mp hch.1.1 with hre | him
            · exact hre
            · rcases hx_out with h | h <;> linarith
          rcases hx_out with hx_lo | hx_hi
          · let w : ℂ := ⟨x.re, lo⟩
            have hw_seg : w ∈ segment ℝ x y := by
              let b := (lo - x.im) / (y.im - x.im)
              refine ⟨1 - b, b, by
                dsimp only [b]; rw [sub_nonneg, div_le_one (by linarith)]; linarith,
                div_nonneg (by linarith) (by linarith), by ring, ?_⟩
              apply Complex.ext
              · simp only [w, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, sub_zero, ← hre_xy]; ring
              · simp only [w, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, add_zero, b]
                field_simp [show y.im - x.im ≠ 0 by linarith]; ring
            obtain ⟨hax1, hax2⟩ := isAxisAligned_of_mem_segment hch.1.1 hw_seg
            have hsub1 : segment ℝ x w ⊆ R :=
              ((convex_segment x y).segment_subset (left_mem_segment ℝ x y) hw_seg).trans hch.1.2
            have hsub2 : segment ℝ w y ⊆ R :=
              ((convex_segment x y).segment_subset hw_seg (right_mem_segment ℝ x y)).trans hch.1.2
            let π₁ : RectilinearPath R x w :=
              { pts := [x, w], nonempty := List.cons_ne_nil _ _, head_eq := rfl, last_eq := rfl,
                chain_valid := by
                  rw [List.isChain_cons_cons]
                  exact ⟨⟨hax1, hsub1⟩, List.isChain_singleton w⟩ }
            let π₂ : RectilinearPath R w b' :=
              { pts := w :: y :: ys, nonempty := List.cons_ne_nil _ _, head_eq := rfl,
                last_eq := by simpa using hb2,
                chain_valid := by rw [List.isChain_cons_cons]; exact ⟨⟨hax2, hsub2⟩, hch.2⟩ }
            refine ⟨lo, Or.inl rfl, w, π₁, π₂, rfl, ?_, ?_⟩
            · intro z hz; rw [List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact Or.inl rfl
              · exact Or.inr (hall z hz')
            · rw [RectilinearPath.length_eq_foldl, RectilinearPath.length_eq_foldl]
              simp only [π₁, π₂, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
                List.foldl_cons, List.foldl_nil, zero_add]
              rw [hsh _ (l1Dist w y), hsh _ (l1Dist x y), ← add_assoc,
                l1Dist_add_of_mem_segment hw_seg]
          · let w : ℂ := ⟨x.re, hi⟩
            have hw_seg : w ∈ segment ℝ x y := by
              let b := (x.im - hi) / (x.im - y.im)
              refine ⟨1 - b, b, by
                dsimp only [b]; rw [sub_nonneg, div_le_one (by linarith)]; linarith,
                div_nonneg (by linarith) (by linarith), by ring, ?_⟩
              apply Complex.ext
              · simp only [w, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, sub_zero, ← hre_xy]; ring
              · simp only [w, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, add_zero, b]
                field_simp [show x.im - y.im ≠ 0 by linarith]; ring
            obtain ⟨hax1, hax2⟩ := isAxisAligned_of_mem_segment hch.1.1 hw_seg
            have hsub1 : segment ℝ x w ⊆ R :=
              ((convex_segment x y).segment_subset (left_mem_segment ℝ x y) hw_seg).trans hch.1.2
            have hsub2 : segment ℝ w y ⊆ R :=
              ((convex_segment x y).segment_subset hw_seg (right_mem_segment ℝ x y)).trans hch.1.2
            let π₁ : RectilinearPath R x w :=
              { pts := [x, w], nonempty := List.cons_ne_nil _ _, head_eq := rfl, last_eq := rfl,
                chain_valid := by
                  rw [List.isChain_cons_cons]
                  exact ⟨⟨hax1, hsub1⟩, List.isChain_singleton w⟩ }
            let π₂ : RectilinearPath R w b' :=
              { pts := w :: y :: ys, nonempty := List.cons_ne_nil _ _, head_eq := rfl,
                last_eq := by simpa using hb2,
                chain_valid := by rw [List.isChain_cons_cons]; exact ⟨⟨hax2, hsub2⟩, hch.2⟩ }
            refine ⟨hi, Or.inr rfl, w, π₁, π₂, rfl, ?_, ?_⟩
            · intro z hz; rw [List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact Or.inl rfl
              · exact Or.inr (hall z hz')
            · rw [RectilinearPath.length_eq_foldl, RectilinearPath.length_eq_foldl]
              simp only [π₁, π₂, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
                List.foldl_cons, List.foldl_nil, zero_add]
              rw [hsh _ (l1Dist w y), hsh _ (l1Dist x y), ← add_assoc,
                l1Dist_add_of_mem_segment hw_seg]
  obtain ⟨t₀, ht₀, w, π₁, π₂, hw_im, hstr, hlen⟩ := hmain π.pts π.nonempty p c π.head_eq π.last_eq
    π.chain_valid ⟨p, by have h := List.head_mem π.nonempty; rwa [π.head_eq] at h, hp⟩ hc
  exact ⟨t₀, ht₀, w, π₁, π₂, hw_im, hstr, hlen.trans (RectilinearPath.length_eq_foldl π).symm⟩

/-- Symmetric suffix extraction at the last boundary crossing of an open vertical strip `(lo, hi)`.
-/
private lemma split_last_strip_entry_x {R : Set ℂ} {p c : ℂ} {lo hi : ℝ} (_hlohi : lo < hi)
    (hp : p.re ≤ lo ∨ hi ≤ p.re) (hc : lo < c.re ∧ c.re < hi)
    (π : RectilinearPath R p c) :
    ∃ (t₀ : ℝ) (_ : t₀ = lo ∨ t₀ = hi) (w : ℂ)
      (π₁ : RectilinearPath R p w) (π₂ : RectilinearPath R w c),
      w.re = t₀ ∧
      (∀ z ∈ π₂.pts, z.re = t₀ ∨ (lo < z.re ∧ z.re < hi)) ∧
      π₁.length + π₂.length = π.length := by
  have hsh := foldl_l1Dist_shift
  have hmain : ∀ (l : List ℂ) (hne : l ≠ []) (a' b' : ℂ),
      l.head hne = a' → l.getLast hne = b' →
      l.IsChain (fun u v ↦ IsAxisAligned u v ∧ segment ℝ u v ⊆ R) →
      (∃ z ∈ l, z.re ≤ lo ∨ hi ≤ z.re) →
      (lo < b'.re ∧ b'.re < hi) →
      ∃ (t₀ : ℝ) (_ : t₀ = lo ∨ t₀ = hi) (w : ℂ)
        (π₁ : RectilinearPath R a' w) (π₂ : RectilinearPath R w b'),
        w.re = t₀ ∧
        (∀ z ∈ π₂.pts, z.re = t₀ ∨ (lo < z.re ∧ z.re < hi)) ∧
        π₁.length + π₂.length = (l.zip l.tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons x xs ih =>
      intro hne a' b' ha' hb' hch hex_out hlast_in
      have hxa : x = a' := by simpa using ha'
      subst hxa
      cases xs with
      | nil =>
        have hxb : x = b' := by simpa using hb'
        subst hxb
        obtain ⟨z, hz, hz_out⟩ := hex_out
        rw [List.mem_singleton] at hz; subst hz
        rcases hz_out with h | h <;> linarith
      | cons y ys =>
        rw [List.isChain_cons_cons] at hch
        have hne2 : y :: ys ≠ [] := List.cons_ne_nil y ys
        have hb2 : (y :: ys).getLast hne2 = b' := by simpa using hb'
        by_cases htail_out : ∃ z ∈ y :: ys, z.re ≤ lo ∨ hi ≤ z.re
        · obtain ⟨t₀, ht₀, w, π₁', π₂', hw_re, hstr, hlen'⟩ :=
          ih hne2 y b' rfl hb2 hch.2 htail_out hlast_in
          let seg : RectilinearPath R x y :=
            { pts := [x, y], nonempty := List.cons_ne_nil _ _, head_eq := rfl, last_eq := rfl,
              chain_valid := by
                rw [List.isChain_cons_cons]; exact ⟨hch.1, List.isChain_singleton y⟩ }
          have hseg_len : seg.length = l1Dist x y := by
            rw [RectilinearPath.length_eq_foldl]; simp [seg]
          refine ⟨t₀, ht₀, w, seg.trans π₁', π₂', hw_re, hstr, ?_⟩
          rw [RectilinearPath.length_trans, hseg_len, add_assoc, hlen']
          simp only [List.tail_cons, List.zip_cons_cons, List.foldl_cons, zero_add]
          rw [hsh _ (l1Dist x y)]
        · have hall : ∀ z ∈ y :: ys, lo < z.re ∧ z.re < hi := fun z hz ↦ by
            have hnot : ¬ (z.re ≤ lo ∨ hi ≤ z.re) := fun h ↦ htail_out ⟨z, hz, h⟩
            push Not at hnot; exact hnot
          have hx_out : x.re ≤ lo ∨ hi ≤ x.re := by
            obtain ⟨z, hz, hz_out⟩ := hex_out
            rw [List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact hz_out
            · exact False.elim (htail_out ⟨z, hz', hz_out⟩)
          have hy_in := hall y (List.mem_cons_self)
          have him_xy : x.im = y.im := by
            rcases isAxisAligned_iff.mp hch.1.1 with hre | him
            · rcases hx_out with h | h <;> linarith
            · exact him
          rcases hx_out with hx_lo | hx_hi
          · let w : ℂ := ⟨lo, x.im⟩
            have hw_seg : w ∈ segment ℝ x y := by
              let b := (lo - x.re) / (y.re - x.re)
              refine ⟨1 - b, b, by
                dsimp only [b]; rw [sub_nonneg, div_le_one (by linarith)]; linarith,
                div_nonneg (by linarith) (by linarith), by ring, ?_⟩
              apply Complex.ext
              · simp only [w, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, sub_zero, b]
                field_simp [show y.re - x.re ≠ 0 by linarith]; ring
              · simp only [w, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, add_zero, ← him_xy]; ring
            obtain ⟨hax1, hax2⟩ := isAxisAligned_of_mem_segment hch.1.1 hw_seg
            have hsub1 : segment ℝ x w ⊆ R :=
              ((convex_segment x y).segment_subset (left_mem_segment ℝ x y) hw_seg).trans hch.1.2
            have hsub2 : segment ℝ w y ⊆ R :=
              ((convex_segment x y).segment_subset hw_seg (right_mem_segment ℝ x y)).trans hch.1.2
            let π₁ : RectilinearPath R x w :=
              { pts := [x, w], nonempty := List.cons_ne_nil _ _, head_eq := rfl, last_eq := rfl,
                chain_valid := by
                  rw [List.isChain_cons_cons]
                  exact ⟨⟨hax1, hsub1⟩, List.isChain_singleton w⟩ }
            let π₂ : RectilinearPath R w b' :=
              { pts := w :: y :: ys, nonempty := List.cons_ne_nil _ _, head_eq := rfl,
                last_eq := by simpa using hb2,
                chain_valid := by rw [List.isChain_cons_cons]; exact ⟨⟨hax2, hsub2⟩, hch.2⟩ }
            refine ⟨lo, Or.inl rfl, w, π₁, π₂, rfl, ?_, ?_⟩
            · intro z hz; rw [List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact Or.inl rfl
              · exact Or.inr (hall z hz')
            · rw [RectilinearPath.length_eq_foldl, RectilinearPath.length_eq_foldl]
              simp only [π₁, π₂, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
                List.foldl_cons, List.foldl_nil, zero_add]
              rw [hsh _ (l1Dist w y), hsh _ (l1Dist x y), ← add_assoc,
                l1Dist_add_of_mem_segment hw_seg]
          · let w : ℂ := ⟨hi, x.im⟩
            have hw_seg : w ∈ segment ℝ x y := by
              let b := (x.re - hi) / (x.re - y.re)
              refine ⟨1 - b, b, by
                dsimp only [b]; rw [sub_nonneg, div_le_one (by linarith)]; linarith,
                div_nonneg (by linarith) (by linarith), by ring, ?_⟩
              apply Complex.ext
              · simp only [w, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, sub_zero, b]
                field_simp [show x.re - y.re ≠ 0 by linarith]; ring
              · simp only [w, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, add_zero, ← him_xy]; ring
            obtain ⟨hax1, hax2⟩ := isAxisAligned_of_mem_segment hch.1.1 hw_seg
            have hsub1 : segment ℝ x w ⊆ R :=
              ((convex_segment x y).segment_subset (left_mem_segment ℝ x y) hw_seg).trans hch.1.2
            have hsub2 : segment ℝ w y ⊆ R :=
              ((convex_segment x y).segment_subset hw_seg (right_mem_segment ℝ x y)).trans hch.1.2
            let π₁ : RectilinearPath R x w :=
              { pts := [x, w], nonempty := List.cons_ne_nil _ _, head_eq := rfl, last_eq := rfl,
                chain_valid := by
                  rw [List.isChain_cons_cons]
                  exact ⟨⟨hax1, hsub1⟩, List.isChain_singleton w⟩ }
            let π₂ : RectilinearPath R w b' :=
              { pts := w :: y :: ys, nonempty := List.cons_ne_nil _ _, head_eq := rfl,
                last_eq := by simpa using hb2,
                chain_valid := by rw [List.isChain_cons_cons]; exact ⟨⟨hax2, hsub2⟩, hch.2⟩ }
            refine ⟨hi, Or.inr rfl, w, π₁, π₂, rfl, ?_, ?_⟩
            · intro z hz; rw [List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact Or.inl rfl
              · exact Or.inr (hall z hz')
            · rw [RectilinearPath.length_eq_foldl, RectilinearPath.length_eq_foldl]
              simp only [π₁, π₂, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
                List.foldl_cons, List.foldl_nil, zero_add]
              rw [hsh _ (l1Dist w y), hsh _ (l1Dist x y), ← add_assoc,
                l1Dist_add_of_mem_segment hw_seg]
  obtain ⟨t₀, ht₀, w, π₁, π₂, hw_re, hstr, hlen⟩ := hmain π.pts π.nonempty p c π.head_eq π.last_eq
    π.chain_valid ⟨p, by have h := List.head_mem π.nonempty; rwa [π.head_eq] at h, hp⟩ hc
  exact ⟨t₀, ht₀, w, π₁, π₂, hw_re, hstr, hlen.trans (RectilinearPath.length_eq_foldl π).symm⟩

/-- **Hanan-Grid Integrality of Closest Points (`main.tex:99-100`)**:
If `p`, `u`, and `v` belong to `hananGridPoints P s` with `IsAxisAligned u v` and
`segment ℝ u v ⊆ polygonRegion P`, then the unique L1 closest point `p' ∈ segment ℝ u v` from `p`
also belongs to `hananGridPoints P s`. -/
theorem l1_closest_mem_hananGridPoints {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s p u v p' : ℂ}
    (hpP : p ∈ polygonRegion P) (hpG : p ∈ hananGridPoints P s)
    (huG : u ∈ hananGridPoints P s) (hvG : v ∈ hananGridPoints P s)
    (hax : IsAxisAligned u v) (hseg : segment ℝ u v ⊆ polygonRegion P)
    (hp'_seg : p' ∈ segment ℝ u v)
    (hp'_min : ∀ q ∈ segment ℝ u v, l1GeodesicEDist P p p' ≤ l1GeodesicEDist P p q) :
    p' ∈ hananGridPoints P s := by
  rw [mem_hananGridPoints_iff] at hpG huG hvG ⊢
  rw [isAxisAligned_iff] at hax
  rcases hax with hre | him
  · -- Vertical segment: `p'.re = u.re ∈ hananX P s`; prove `p'.im ∈ hananY P s` by contradiction!
    have hp're : p'.re = u.re := by
      rcases hp'_seg with ⟨a, b, _, _, hab, rfl⟩
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, ← hre]
      linear_combination u.re * hab
    refine ⟨hp're.symm ▸ huG.1, ?_⟩
    by_contra hp'notY
    obtain ⟨_, b0, _, hp'cell⟩ := exists_closedHananCell_mem hP s (hseg hp'_seg)
    rw [mem_closedHananCell_iff] at hp'cell
    let ylo := hananYEmb P s ⟨b0.val, by omega⟩
    let yhi := hananYEmb P s ⟨b0.val + 1, by omega⟩
    have hy_gt : ylo < p'.im :=
      lt_of_le_of_ne hp'cell.2.2.1 fun h ↦ hp'notY (h ▸ hananYEmb_mem P s _)
    have hy_lt : p'.im < yhi :=
      lt_of_le_of_ne hp'cell.2.2.2 fun h ↦ hp'notY (h ▸ hananYEmb_mem P s _)
    have hp_out : p.im ≤ ylo ∨ yhi ≤ p.im := by
      by_contra hnot; push Not at hnot
      exact notMem_hananY_between b0 hnot.1 hnot.2 hpG.2
    -- Both `⟨p'.re, ylo⟩` and `⟨p'.re, yhi⟩` lie on `segment ℝ u v`!
    have hq_mem : ∀ t : ℝ, min u.im v.im ≤ t → t ≤ max u.im v.im →
        (⟨p'.re, t⟩ : ℂ) ∈ segment ℝ u v := by
      intro t ht1 ht2
      have huv_ne : u.im ≠ v.im := by
        intro heq
        rcases hp'_seg with ⟨a, b, _, _, hab, hpeq⟩
        have : p'.im = u.im := by
          have := congrArg Complex.im hpeq
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, ← heq] at this
          rw [← this]; linear_combination u.im * hab
        exact hp'notY (this ▸ huG.2)
      let b := (t - u.im) / (v.im - u.im)
      have hb0 : 0 ≤ b := by
        rcases lt_or_gt_of_ne huv_ne with hlt | hgt
        · rw [min_eq_left hlt.le] at ht1; exact div_nonneg (by linarith) (by linarith)
        · rw [max_eq_left hgt.le] at ht2; exact div_nonneg_of_nonpos (by linarith) (by linarith)
      have hb1 : b ≤ 1 := by
        rcases lt_or_gt_of_ne huv_ne with hlt | hgt
        · rw [max_eq_right hlt.le] at ht2; exact (div_le_one (by linarith)).mpr (by linarith)
        · rw [min_eq_right hgt.le] at ht1; rw [div_le_iff_of_neg (by linarith)]; linarith
      refine ⟨1 - b, b, by linarith, hb0, by ring, ?_⟩
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, ← hre, hp're]; ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, b]
        field_simp [sub_ne_zero.mpr (Ne.symm huv_ne)]; ring
    have hp'_Icc : min u.im v.im ≤ p'.im ∧ p'.im ≤ max u.im v.im := by
      rcases hp'_seg with ⟨a, b, ha, hb, hab, rfl⟩
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      exact ⟨by nlinarith [min_le_left u.im v.im, min_le_right u.im v.im],
        by nlinarith [le_max_left u.im v.im, le_max_right u.im v.im]⟩
    have hylo_ge : min u.im v.im ≤ ylo := by
      by_contra hlt; push Not at hlt
      rcases min_choice u.im v.im with hm | hm
      · rw [hm] at hlt hp'_Icc
        exact notMem_hananY_between b0 hlt (lt_of_le_of_lt hp'_Icc.1 hy_lt) huG.2
      · rw [hm] at hlt hp'_Icc
        exact notMem_hananY_between b0 hlt (lt_of_le_of_lt hp'_Icc.1 hy_lt) hvG.2
    have hyhi_le : yhi ≤ max u.im v.im := by
      by_contra hgt; push Not at hgt
      rcases max_choice u.im v.im with hm | hm
      · rw [hm] at hgt hp'_Icc
        exact notMem_hananY_between b0 (lt_of_lt_of_le hy_gt hp'_Icc.2) hgt huG.2
      · rw [hm] at hgt hp'_Icc
        exact notMem_hananY_between b0 (lt_of_lt_of_le hy_gt hp'_Icc.2) hgt hvG.2
    let δ : ℝ := min (p'.im - ylo) (yhi - p'.im)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hle_drop : l1GeodesicEDist P p p' + ENNReal.ofReal δ ≤ l1GeodesicEDist P p p' := by
      refine le_l1GeodesicEDist fun π ↦ ?_
      obtain ⟨t₀, ht₀, w, π₁, π₂, hw_im, hstr, hlen⟩ :=
        split_last_strip_entry_y (hy_gt.trans hy_lt) hp_out ⟨hy_gt, hy_lt⟩ π
      have ht₀_Icc : ylo ≤ t₀ ∧ t₀ ≤ yhi := by
        rcases ht₀ with rfl | rfl
        · exact ⟨le_rfl, (hy_gt.trans hy_lt).le⟩
        · exact ⟨(hy_gt.trans hy_lt).le, le_rfl⟩
      obtain ⟨π₂', hπ₂'⟩ := project_strip_y_rectilinearPath hP s b0 ht₀_Icc π₂ hw_im hstr
      have hqt₀ : (⟨p'.re, t₀⟩ : ℂ) ∈ segment ℝ u v :=
        hq_mem t₀ (hylo_ge.trans ht₀_Icc.1) (ht₀_Icc.2.trans hyhi_le)
      have hδ_le : δ ≤ |t₀ - p'.im| := by
        rcases ht₀ with rfl | rfl
        · rw [abs_of_nonpos (by linarith), neg_sub]; exact min_le_left _ _
        · rw [abs_of_nonneg (by linarith)]; exact min_le_right _ _
      let hpath := π₁.trans π₂'
      have hlen_le : hpath.length + δ ≤ π.length := by
        dsimp only [hpath]; rw [RectilinearPath.length_trans]; linarith
      calc l1GeodesicEDist P p p' + ENNReal.ofReal δ
          ≤ l1GeodesicEDist P p ⟨p'.re, t₀⟩ + ENNReal.ofReal δ :=
            add_le_add (hp'_min _ hqt₀) le_rfl
        _ ≤ ENNReal.ofReal hpath.length + ENNReal.ofReal δ :=
            add_le_add (l1GeodesicEDist_le hpath) le_rfl
        _ = ENNReal.ofReal (hpath.length + δ) := (ENNReal.ofReal_add hpath.length_nonneg hδ.le).symm
        _ ≤ ENNReal.ofReal π.length := ENNReal.ofReal_le_ofReal hlen_le
    have hfin := l1GeodesicEDist_ne_top hP hpP (hseg hp'_seg)
    have hlt_add : l1GeodesicEDist P p p' < l1GeodesicEDist P p p' + ENNReal.ofReal δ :=
      ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr hδ).ne'
    exact not_lt.mpr hle_drop hlt_add
  · -- Horizontal segment: symmetric!
    have hp'im : p'.im = u.im := by
      rcases hp'_seg with ⟨a, b, _, _, hab, rfl⟩
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, ← him]
      linear_combination u.im * hab
    refine ⟨?_, hp'im.symm ▸ huG.2⟩
    by_contra hp'notX
    obtain ⟨a0, _, _, hp'cell⟩ := exists_closedHananCell_mem hP s (hseg hp'_seg)
    rw [mem_closedHananCell_iff] at hp'cell
    let xlo := hananXEmb P s ⟨a0.val, by omega⟩
    let xhi := hananXEmb P s ⟨a0.val + 1, by omega⟩
    have hx_gt : xlo < p'.re :=
      lt_of_le_of_ne hp'cell.1 fun h ↦ hp'notX (h ▸ hananXEmb_mem P s _)
    have hx_lt : p'.re < xhi :=
      lt_of_le_of_ne hp'cell.2.1 fun h ↦ hp'notX (h ▸ hananXEmb_mem P s _)
    have hp_out : p.re ≤ xlo ∨ xhi ≤ p.re := by
      by_contra hnot; push Not at hnot
      exact notMem_hananX_between a0 hnot.1 hnot.2 hpG.1
    have hq_mem : ∀ t : ℝ, min u.re v.re ≤ t → t ≤ max u.re v.re →
        (⟨t, p'.im⟩ : ℂ) ∈ segment ℝ u v := by
      intro t ht1 ht2
      have huv_ne : u.re ≠ v.re := by
        intro heq
        rcases hp'_seg with ⟨a, b, _, _, hab, hpeq⟩
        have : p'.re = u.re := by
          have := congrArg Complex.re hpeq
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, ← heq] at this
          rw [← this]; linear_combination u.re * hab
        exact hp'notX (this ▸ huG.1)
      let b := (t - u.re) / (v.re - u.re)
      have hb0 : 0 ≤ b := by
        rcases lt_or_gt_of_ne huv_ne with hlt | hgt
        · rw [min_eq_left hlt.le] at ht1; exact div_nonneg (by linarith) (by linarith)
        · rw [max_eq_left hgt.le] at ht2; exact div_nonneg_of_nonpos (by linarith) (by linarith)
      have hb1 : b ≤ 1 := by
        rcases lt_or_gt_of_ne huv_ne with hlt | hgt
        · rw [max_eq_right hlt.le] at ht2; exact (div_le_one (by linarith)).mpr (by linarith)
        · rw [min_eq_right hgt.le] at ht1; rw [div_le_iff_of_neg (by linarith)]; linarith
      refine ⟨1 - b, b, by linarith, hb0, by ring, ?_⟩
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, b]
        field_simp [sub_ne_zero.mpr (Ne.symm huv_ne)]; ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, ← him, hp'im]; ring
    have hp'_Icc : min u.re v.re ≤ p'.re ∧ p'.re ≤ max u.re v.re := by
      rcases hp'_seg with ⟨a, b, ha, hb, hab, rfl⟩
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact ⟨by nlinarith [min_le_left u.re v.re, min_le_right u.re v.re],
        by nlinarith [le_max_left u.re v.re, le_max_right u.re v.re]⟩
    have hxlo_ge : min u.re v.re ≤ xlo := by
      by_contra hlt; push Not at hlt
      rcases min_choice u.re v.re with hm | hm
      · rw [hm] at hlt hp'_Icc
        exact notMem_hananX_between a0 hlt (lt_of_le_of_lt hp'_Icc.1 hx_lt) huG.1
      · rw [hm] at hlt hp'_Icc
        exact notMem_hananX_between a0 hlt (lt_of_le_of_lt hp'_Icc.1 hx_lt) hvG.1
    have hxhi_le : xhi ≤ max u.re v.re := by
      by_contra hgt; push Not at hgt
      rcases max_choice u.re v.re with hm | hm
      · rw [hm] at hgt hp'_Icc
        exact notMem_hananX_between a0 (lt_of_lt_of_le hx_gt hp'_Icc.2) hgt huG.1
      · rw [hm] at hgt hp'_Icc
        exact notMem_hananX_between a0 (lt_of_lt_of_le hx_gt hp'_Icc.2) hgt hvG.1
    let δ : ℝ := min (p'.re - xlo) (xhi - p'.re)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hle_drop : l1GeodesicEDist P p p' + ENNReal.ofReal δ ≤ l1GeodesicEDist P p p' := by
      refine le_l1GeodesicEDist fun π ↦ ?_
      obtain ⟨t₀, ht₀, w, π₁, π₂, hw_re, hstr, hlen⟩ :=
        split_last_strip_entry_x (hx_gt.trans hx_lt) hp_out ⟨hx_gt, hx_lt⟩ π
      have ht₀_Icc : xlo ≤ t₀ ∧ t₀ ≤ xhi := by
        rcases ht₀ with rfl | rfl
        · exact ⟨le_rfl, (hx_gt.trans hx_lt).le⟩
        · exact ⟨(hx_gt.trans hx_lt).le, le_rfl⟩
      obtain ⟨π₂', hπ₂'⟩ := project_strip_x_rectilinearPath hP s a0 ht₀_Icc π₂ hw_re hstr
      have hqt₀ : (⟨t₀, p'.im⟩ : ℂ) ∈ segment ℝ u v :=
        hq_mem t₀ (hxlo_ge.trans ht₀_Icc.1) (ht₀_Icc.2.trans hxhi_le)
      have hδ_le : δ ≤ |t₀ - p'.re| := by
        rcases ht₀ with rfl | rfl
        · rw [abs_of_nonpos (by linarith), neg_sub]; exact min_le_left _ _
        · rw [abs_of_nonneg (by linarith)]; exact min_le_right _ _
      let hpath := π₁.trans π₂'
      have hlen_le : hpath.length + δ ≤ π.length := by
        dsimp only [hpath]; rw [RectilinearPath.length_trans]; linarith
      calc l1GeodesicEDist P p p' + ENNReal.ofReal δ
          ≤ l1GeodesicEDist P p ⟨t₀, p'.im⟩ + ENNReal.ofReal δ :=
            add_le_add (hp'_min _ hqt₀) le_rfl
        _ ≤ ENNReal.ofReal hpath.length + ENNReal.ofReal δ :=
            add_le_add (l1GeodesicEDist_le hpath) le_rfl
        _ = ENNReal.ofReal (hpath.length + δ) := (ENNReal.ofReal_add hpath.length_nonneg hδ.le).symm
        _ ≤ ENNReal.ofReal π.length := ENNReal.ofReal_le_ofReal hlen_le
    have hfin := l1GeodesicEDist_ne_top hP hpP (hseg hp'_seg)
    have hlt_add : l1GeodesicEDist P p p' < l1GeodesicEDist P p p' + ENNReal.ofReal δ :=
      ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr hδ).ne'
    exact not_lt.mpr hle_drop hlt_add

end

end Papers.arxiv_2405_21034
