module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Convex hull lattices point
   generated", arXiv:2407.17210, https://arxiv.org/abs/2407.17210. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17210.DiamondSubconfigs

/-!
# Classification of Planar Point Configurations with Finite Convex Hull Lattices

Formalization of Theorem 4.9 and Corollary 4.10 of
Carles Cardó, *Convex hull lattices point generated* (`arXiv:2407.17210v1`):

* Complete structural classification of complete planar configurations with finite convex hull
  lattices (`complete_planar_classification`).
* Characterization of arbitrary planar configurations with finite convex hull lattices as
  subconfigurations of $D_{p,q}$ or configurations equivalent to $S_6$
  (`finite_chLattice_planar_iff`), equivalently (for nonempty configurations) the five planar
  families $L_n$, $T_n$, $D_{p,q}$, $I_{p,q}$, and $S_6$ (`finite_chLattice_planar_nonempty_iff`).
-/

public section

namespace Papers.arxiv_2407_17210

open Set

/-! ### Complete planar classification -/

section MainClassification

private lemma mul_pos_of_mul_same_sign {a b c : ℝ} (h1 : 0 < a * b) (h2 : 0 < a * c) :
    0 < b * c := by
  rcases mul_pos_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases mul_pos_iff.mp h2 with ⟨ha', hc⟩ | ⟨ha', hc⟩
  exacts [mul_pos hb hc, absurd (ha.trans ha') (lt_irrefl _),
    absurd (ha'.trans ha) (lt_irrefl _), mul_pos_of_neg_of_neg hb hc]

private lemma mul_pos_of_mul_neg_same {a b c : ℝ} (h1 : a * b < 0) (h2 : a * c < 0) :
    0 < b * c := by
  rcases mul_neg_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases mul_neg_iff.mp h2 with ⟨ha', hc⟩ | ⟨ha', hc⟩
  exacts [mul_pos_of_neg_of_neg hb hc, absurd (ha'.trans ha) (lt_irrefl _),
    absurd (ha.trans ha') (lt_irrefl _), mul_pos hb hc]

private lemma mul_neg_of_mul_opp_sign {a b c : ℝ} (h1 : a * b < 0) (h2 : 0 < a * c) :
    b * c < 0 := by
  rcases mul_neg_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases mul_pos_iff.mp h2 with ⟨ha', hc⟩ | ⟨ha', hc⟩
  exacts [mul_neg_of_neg_of_pos hb hc, absurd (ha.trans ha') (lt_irrefl _),
    absurd (ha'.trans ha) (lt_irrefl _), mul_neg_of_pos_of_neg hb hc]

private lemma sporadic_coords_of_sbtw' {a b c a' b' c' : EuclideanPlane}
    (hnc : ¬ Collinear ℝ ({a', b', c'} : Set EuclideanPlane))
    (hs1 : Sbtw ℝ a a' c') (hs2 : Sbtw ℝ b b' a') (hs3 : Sbtw ℝ c c' b') :
    perpLin (b' - a') (c' - a') ≠ 0 ∧
      (∃ u > (0 : ℝ), a - a' = (-u) • (c' - a')) ∧
      (∃ v > (0 : ℝ), b - a' = (1 + v) • (b' - a')) ∧
      (∃ w > (0 : ℝ), c - a' = (-w) • (b' - a') + (1 + w) • (c' - a')) := by
  have hab' : a' ≠ b' := hs2.ne_right.symm
  have hΔ : perpLin (b' - a') (c' - a') ≠ 0 := mt (collinear_insert_pair_iff hab').mpr hnc
  refine ⟨hΔ, ?_, ?_, ?_⟩
  · obtain ⟨t, ht0, ht1, hta⟩ := exists_Ioo_of_sbtw hs1
    have h1 : 0 < 1 - t := sub_pos.mpr ht1
    have hsub : (1 - t) • (a - a') = (-t) • (c' - a') := by rw [hta]; module
    refine ⟨t / (1 - t), div_pos ht0 h1, ?_⟩
    rw [← inv_smul_smul₀ h1.ne' (a - a'), hsub, smul_smul,
      show (1 - t)⁻¹ * -t = -(t / (1 - t)) by field_simp [h1.ne']]
  · obtain ⟨t, ht0, ht1, htb⟩ := exists_Ioo_of_sbtw hs2
    have h1 : 0 < 1 - t := sub_pos.mpr ht1
    have hsub : (1 - t) • (b - a') = b' - a' := by rw [htb]; module
    refine ⟨t / (1 - t), div_pos ht0 h1, ?_⟩
    rw [← inv_smul_smul₀ h1.ne' (b - a'), hsub,
      show (1 - t)⁻¹ = 1 + t / (1 - t) by field_simp [h1.ne']; ring]
  · obtain ⟨t, ht0, ht1, htc⟩ := exists_Ioo_of_sbtw hs3
    have h1 : 0 < 1 - t := sub_pos.mpr ht1
    have hsub : (1 - t) • (c - a') = (-t) • (b' - a') + (c' - a') := by rw [htc]; module
    refine ⟨t / (1 - t), div_pos ht0 h1, ?_⟩
    rw [← inv_smul_smul₀ h1.ne' (c - a'), hsub, smul_add, smul_smul,
      show (1 - t)⁻¹ * -t = -(t / (1 - t)) by field_simp [h1.ne'],
      show (1 - t)⁻¹ = 1 + t / (1 - t) by field_simp [h1.ne']; ring]

private lemma sporadic_det_eq_zero_iff {u v w : ℝ} (hu : u > 0) (hv : v > 0) (hw : w > 0)
    {i j k : Fin 6} (hij : i < j) (hjk : j < k)
    (hdet0 :
      let cx : Fin 6 → ℝ := fun r ↦
        if r.1 = 0 then 0 else if r.1 = 1 then 1 + v else if r.1 = 2 then -w
        else if r.1 = 3 then 0 else if r.1 = 4 then 1 else 0
      let cy : Fin 6 → ℝ := fun r ↦
        if r.1 = 0 then -u else if r.1 = 1 then 0 else if r.1 = 2 then 1 + w
        else if r.1 = 3 then 0 else if r.1 = 4 then 0 else 1
      (cx j - cx i) * (cy k - cy i) - (cy j - cy i) * (cx k - cx i) = 0) :
    (i = 0 ∧ j = 3 ∧ k = 5) ∨ (i = 1 ∧ j = 3 ∧ k = 4) ∨ (i = 2 ∧ j = 4 ∧ k = 5) := by
  dsimp only at hdet0
  have huv := mul_pos hu hv; have hvw := mul_pos hv hw; have huw := mul_pos hu hw
  fin_cases i <;> fin_cases j
  all_goals try exact absurd hij (by decide)
  all_goals fin_cases k
  all_goals try exact absurd hjk (by decide)
  all_goals
    simp only [Nat.reduceEqDiff, ↓reduceIte] at hdet0
    first
      | exact Or.inl ⟨rfl, rfl, rfl⟩
      | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      | exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
      | (exfalso; nlinarith only [hdet0, hu, hv, hw, huv, hvw, huw])

private lemma isSporadicConfig_of_sbtw {a b c a' b' c' : EuclideanPlane}
    (hnc : ¬ Collinear ℝ ({a', b', c'} : Set EuclideanPlane))
    (hs1 : Sbtw ℝ a a' c') (hs2 : Sbtw ℝ b b' a') (hs3 : Sbtw ℝ c c' b') :
    IsSporadicConfig {a, b, c, a', b', c'} := by
  obtain ⟨hΔ, ⟨u, hu, ha⟩, ⟨v, hv, hb⟩, ⟨w, hw, hc⟩⟩ :=
    sporadic_coords_of_sbtw' hnc hs1 hs2 hs3
  let cx : Fin 6 → ℝ := fun i ↦
    if i.1 = 0 then 0 else if i.1 = 1 then 1 + v else if i.1 = 2 then -w
    else if i.1 = 3 then 0 else if i.1 = 4 then 1 else 0
  let cy : Fin 6 → ℝ := fun i ↦
    if i.1 = 0 then -u else if i.1 = 1 then 0 else if i.1 = 2 then 1 + w
    else if i.1 = 3 then 0 else if i.1 = 4 then 0 else 1
  let pt : Fin 6 → EuclideanPlane := fun i ↦
    if i.1 = 0 then a else if i.1 = 1 then b else if i.1 = 2 then c
    else if i.1 = 3 then a' else if i.1 = 4 then b' else c'
  have hpt_decomp (i : Fin 6) : pt i - a' = cx i • (b' - a') + cy i • (c' - a') := by
    fin_cases i <;> dsimp only [pt, cx, cy] <;> simp only [Nat.reduceEqDiff, ↓reduceIte]
    exacts [by rw [ha, zero_smul, zero_add], by rw [hb, zero_smul, add_zero], hc,
      by simp, by simp, by simp]
  have hperp_ij (i j k : Fin 6) :
      perpLin (pt j - pt i) (pt k - pt i) =
        ((cx j - cx i) * (cy k - cy i) - (cy j - cy i) * (cx k - cx i)) *
          perpLin (b' - a') (c' - a') := by
    have hj : pt j - pt i = (cx j - cx i) • (b' - a') + (cy j - cy i) • (c' - a') := by
      calc pt j - pt i = (pt j - a') - (pt i - a') := by abel
        _ = _ := by rw [hpt_decomp j, hpt_decomp i]; module
    have hk : pt k - pt i = (cx k - cx i) • (b' - a') + (cy k - cy i) • (c' - a') := by
      calc pt k - pt i = (pt k - a') - (pt i - a') := by abel
        _ = _ := by rw [hpt_decomp k, hpt_decomp i]; module
    rw [hj, hk]
    simp only [perpLin_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hpt_inj : Function.Injective pt := by
    intro i j hij
    have hdiff : (cx i - cx j) • (b' - a') + (cy i - cy j) • (c' - a') = 0 := by
      calc (cx i - cx j) • (b' - a') + (cy i - cy j) • (c' - a')
          = (pt i - a') - (pt j - a') := by rw [hpt_decomp i, hpt_decomp j]; module
        _ = 0 := by rw [hij, sub_self]
    have h0 := basis2_coords_unique hΔ
      (show (cx i - cx j) • (b' - a') + (cy i - cy j) • (c' - a') =
        (0 : ℝ) • (b' - a') + (0 : ℝ) • (c' - a') by rw [hdiff]; simp)
    have hcx : cx i = cx j := sub_eq_zero.mp h0.1
    have hcy : cy i = cy j := sub_eq_zero.mp h0.2
    fin_cases i <;> fin_cases j
    all_goals
      dsimp only [cx, cy] at hcx hcy
      simp only [Nat.reduceEqDiff, ↓reduceIte] at hcx hcy
      first | rfl | linarith only [hcx, hcy, hu, hv, hw]
  have hne (i j : Fin 6) (h : i ≠ j) : pt i ≠ pt j := hpt_inj.ne h
  have hnod0 : [pt 0, pt 1, pt 2, pt 3, pt 4, pt 5].Nodup := by
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, and_true]
    exact ⟨⟨hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide),
      hne 0 4 (by decide), hne 0 5 (by decide)⟩,
      ⟨hne 1 2 (by decide), hne 1 3 (by decide), hne 1 4 (by decide), hne 1 5 (by decide)⟩,
      ⟨hne 2 3 (by decide), hne 2 4 (by decide), hne 2 5 (by decide)⟩,
      ⟨hne 3 4 (by decide), hne 3 5 (by decide)⟩, hne 4 5 (by decide)⟩
  have hnod : [a, b, c, a', b', c'].Nodup := by simpa [pt] using hnod0
  have htri_col {i j k : Fin 6} (hij : i < j) (hjk : j < k)
      (hc_ijk : Collinear ℝ ({pt i, pt j, pt k} : Set EuclideanPlane)) :
      (i = 0 ∧ j = 3 ∧ k = 5) ∨ (i = 1 ∧ j = 3 ∧ k = 4) ∨ (i = 2 ∧ j = 4 ∧ k = 5) := by
    have h0 := (collinear_insert_pair_iff (hpt_inj.ne hij.ne)).mp hc_ijk
    rw [hperp_ij i j k] at h0
    exact sporadic_det_eq_zero_iff hu hv hw hij hjk ((mul_eq_zero.mp h0).resolve_right hΔ)
  rw [isSporadicConfig_iff]
  refine ⟨a, b, c, a', b', c', hnod, rfl, hs1, hs2, hs3, fun S hS hcard hcolS ↦ ?_⟩
  classical
  let T : Finset (Fin 6) := Finset.univ.filter fun i ↦ pt i ∈ S
  have hS_img : S = pt '' (T : Set (Fin 6)) := by
    ext q; simp only [T, mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hq ↦ ?_, fun ⟨i, hi, hiq⟩ ↦ hiq ▸ hi⟩
    rcases hS hq with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, hq, rfl⟩, ⟨1, hq, rfl⟩, ⟨2, hq, rfl⟩, ⟨3, hq, rfl⟩, ⟨4, hq, rfl⟩, ⟨5, hq, rfl⟩]
  have hT_card : 3 ≤ T.card := by
    rw [hS_img, hpt_inj.injOn.encard_image, Set.encard_coe_eq_coe_finsetCard] at hcard
    exact_mod_cast hcard
  -- Every 3-element subset of `T` must be `{0,3,5}`, `{1,3,4}`, or `{2,4,5}`, so `T.card = 3`
  have hT_le3 : T.card ≤ 3 := by
    by_contra hgt3
    obtain ⟨U, hUT, hU4⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ T.card)
    let eU := U.orderEmbOfFin hU4
    have heU_mem (r : Fin 4) : pt (eU r) ∈ S :=
      (Finset.mem_filter.mp (hUT (Finset.orderEmbOfFin_mem U hU4 r))).2
    have hc1 := htri_col (eU.strictMono (by decide : (0 : Fin 4) < 1))
      (eU.strictMono (by decide : (1 : Fin 4) < 2))
      (hcolS.subset (by rintro _ (rfl | rfl | rfl); exacts [heU_mem 0, heU_mem 1, heU_mem 2]))
    have hc2 := htri_col (eU.strictMono (by decide : (0 : Fin 4) < 1))
      (eU.strictMono (by decide : (1 : Fin 4) < 3))
      (hcolS.subset (by rintro _ (rfl | rfl | rfl); exacts [heU_mem 0, heU_mem 1, heU_mem 3]))
    have hne23 : eU 2 ≠ eU 3 := eU.injective.ne (by decide)
    rcases hc1 with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;>
      rcases hc2 with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;>
      first | exact hne23 (h2.trans h3.symm) | omega
  have hT3 : T.card = 3 := le_antisymm hT_le3 hT_card
  let eT := T.orderEmbOfFin hT3
  have heT_mem (r : Fin 3) : pt (eT r) ∈ S :=
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem T hT3 r)).2
  have hT_range : (T : Set (Fin 6)) = {eT 0, eT 1, eT 2} := by
    rw [← Finset.range_orderEmbOfFin T hT3]
    ext i; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨r, hr⟩ ↦ by fin_cases r <;> simp [eT, ← hr],
      by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  rcases htri_col (eT.strictMono (by decide : (0 : Fin 3) < 1))
    (eT.strictMono (by decide : (1 : Fin 3) < 2))
    (hcolS.subset (by rintro _ (rfl | rfl | rfl); exacts [heT_mem 0, heT_mem 1, heT_mem 2])) with
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · left; rw [hS_img, hT_range, h0, h1, h2]; ext q; simp [pt]
  · right; left; rw [hS_img, hT_range, h0, h1, h2]; ext q; simp [pt]; tauto
  · right; right; rw [hS_img, hT_range, h0, h1, h2]; ext q; simp [pt]; tauto

/-- Two star points on opposite sides of a maximal collinear chain `L = range z` (`m ≥ 3`) in a
complete planar configuration `K` yield either $D_{p,q}$ or $I_{0,m}$. -/
private lemma two_stars_across_chain_classification {m : ℕ} (hm3 : 3 ≤ m)
    {K : Set EuclideanPlane} (hK : IsCompleteConfig K)
    {z : Fin m → EuclideanPlane} (hz : IsStrictCollinearChain z)
    {s s' : EuclideanPlane}
    (hs_opp : s' ∈ oppOpenHalfPlane (z ⟨0, by omega⟩) (z ⟨m - 1, by omega⟩) s)
    (hK_eq : K = insert s (insert s' (range z)))
    (hmax_line : ∀ w ∈ K, w ∈ affineSpan ℝ ({z ⟨0, by omega⟩, z ⟨m - 1, by omega⟩} : Set _) →
      w ∈ range z) :
    (∃ q, IsSubdiamondConfig 0 q K) ∨ (∃ p q, IsDiamondConfig p q K) := by
  obtain ⟨p₀, v, t, hv, ht, hz_eq⟩ := (isStrictCollinearChain_iff z).mp hz
  let a₀ := z ⟨0, by omega⟩
  let b₀ := z ⟨m - 1, by omega⟩
  have hlt0m : t ⟨0, by omega⟩ < t ⟨m - 1, by omega⟩ := ht (Fin.mk_lt_mk.mpr (by omega))
  have ha₀b₀ : a₀ ≠ b₀ := fun h ↦ by
    have := congrArg Fin.val (hz.injective h); dsimp at this; omega
  have hb₀_sub : b₀ - a₀ = (t ⟨m - 1, by omega⟩ - t ⟨0, by omega⟩) • v := by
    dsimp [a₀, b₀]; rw [hz_eq, hz_eq]; module
  let φ : EuclideanPlane →ₗ[ℝ] ℝ := perpLin v
  have hperp_rel (x : EuclideanPlane) :
      perpLin (b₀ - a₀) (x - a₀) =
        (t ⟨m - 1, by omega⟩ - t ⟨0, by omega⟩) * φ (x - p₀) := by
    have hx_sub : x - a₀ = (x - p₀) - t ⟨0, by omega⟩ • v := by
      dsimp [a₀]; rw [hz_eq]; abel
    rw [hb₀_sub, hx_sub]
    simp only [φ, perpLin_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hprod_neg : perpLin (b₀ - a₀) (s - a₀) * perpLin (b₀ - a₀) (s' - a₀) < 0 :=
    (mem_oppOpenHalfPlane_iff_perpLin ha₀b₀).mp hs_opp
  have hφ_neg : φ (s - p₀) * φ (s' - p₀) < 0 := by
    rw [hperp_rel s, hperp_rel s'] at hprod_neg
    have hpos_sq : 0 < (t ⟨m - 1, by omega⟩ - t ⟨0, by omega⟩) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr hlt0m)
    nlinarith
  have hden_nz : φ (s - p₀) - φ (s' - p₀) ≠ 0 := fun h ↦ by
    rw [sub_eq_zero.mp h] at hφ_neg; nlinarith [mul_self_nonneg (φ (s' - p₀))]
  let μ : ℝ := φ (s - p₀) / (φ (s - p₀) - φ (s' - p₀))
  have hμ0 : 0 < μ := by
    dsimp [μ]
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hφ_neg.ne) with hsn | hsp
    · exact div_pos_of_neg_of_neg hsn (by nlinarith)
    · exact div_pos hsp (by nlinarith)
  have hμ1 : μ < 1 := by
    dsimp [μ]
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hφ_neg.ne) with hsn | hsp
    · rw [← neg_div_neg_eq]
      exact (div_lt_one (by nlinarith)).mpr (by nlinarith)
    · exact (div_lt_one (by nlinarith)).mpr (by nlinarith)
  let c₀ : EuclideanPlane := (1 - μ) • s + μ • s'
  have hc₀_open : c₀ ∈ openSegment ℝ s s' :=
    ⟨1 - μ, μ, sub_pos.mpr hμ1, hμ0, sub_add_cancel 1 μ, rfl⟩
  have hφ_c₀ : φ (c₀ - p₀) = 0 := by
    have hsub : c₀ - p₀ = (1 - μ) • (s - p₀) + μ • (s' - p₀) := by dsimp [c₀]; module
    rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp [μ]; field_simp [hden_nz]; ring
  obtain ⟨r₀, hr₀⟩ := (perpLin_eq_zero_iff hv).mp hφ_c₀
  have hc₀_eq : c₀ = p₀ + r₀ • v := by rw [← hr₀]; abel
  have hc₀_span : c₀ ∈ affineSpan ℝ ({a₀, b₀} : Set EuclideanPlane) := by
    rw [mem_affineSpan_pair_iff_perpLin ha₀b₀, hperp_rel c₀, hc₀_eq, add_sub_cancel_left,
      map_smul, perpLin_self, smul_zero, mul_zero]
  have hinter_line : ∀ w ∈ segment ℝ s s',
      w ∈ affineSpan ℝ ({a₀, b₀} : Set EuclideanPlane) → w = c₀ := by
    intro w hw_seg hw_sp
    obtain ⟨α, β, _, _, hαβ, rfl⟩ := hw_seg
    have hβ_eq : α = 1 - β := by linarith
    rw [hβ_eq] at hw_sp ⊢
    rw [mem_affineSpan_pair_iff_perpLin ha₀b₀, hperp_rel] at hw_sp
    have hφw : φ (((1 - β) • s + β • s') - p₀) = 0 :=
      (mul_eq_zero.mp hw_sp).resolve_left (sub_pos.mpr hlt0m).ne'
    have hsub : ((1 - β) • s + β • s') - p₀ = (1 - β) • (s - p₀) + β • (s' - p₀) := by module
    rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hφw
    have hβμ : β = μ := by
      dsimp [μ]; field_simp [hden_nz]; linarith
    rw [hβμ]
  have hnc_s : ¬ Collinear ℝ (insert s (range z)) := fun hcol ↦ by
    have hs_sp : s ∈ affineSpan ℝ ({a₀, b₀} : Set EuclideanPlane) :=
      hcol.mem_affineSpan_of_mem_of_ne (Or.inr ⟨⟨0, by omega⟩, rfl⟩)
        (Or.inr ⟨⟨m - 1, by omega⟩, rfl⟩) (Or.inl rfl) ha₀b₀
    rw [mem_affineSpan_pair_iff_perpLin ha₀b₀] at hs_sp
    rw [hs_sp, zero_mul] at hprod_neg
    exact lt_irrefl 0 hprod_neg
  have hnc_s' : ¬ Collinear ℝ (insert s' (range z)) := fun hcol ↦ by
    have hs'_sp : s' ∈ affineSpan ℝ ({a₀, b₀} : Set EuclideanPlane) :=
      hcol.mem_affineSpan_of_mem_of_ne (Or.inr ⟨⟨0, by omega⟩, rfl⟩)
        (Or.inr ⟨⟨m - 1, by omega⟩, rfl⟩) (Or.inl rfl) ha₀b₀
    rw [mem_affineSpan_pair_iff_perpLin ha₀b₀] at hs'_sp
    rw [hs'_sp, mul_zero] at hprod_neg
    exact lt_irrefl 0 hprod_neg
  -- Three position cases for `r₀` relative to `[t 0, t (m - 1)]`
  rcases lt_or_ge r₀ (t ⟨0, by omega⟩) with hr_lt | hr_ge0
  · -- `r₀ < t 0`: `K` is `IsSubdiamondConfig 0 m`
    left; refine ⟨m, ?_⟩
    have hc₀_notK : c₀ ∉ K := fun hcK ↦ by
      obtain ⟨i, hi⟩ := hmax_line c₀ hcK hc₀_span
      have hri : t i = r₀ := line_coord_unique hv ((hz_eq i).symm.trans (hi.trans hc₀_eq))
      have h0i : (⟨0, by omega⟩ : Fin m) ≤ i := Fin.mk_le_mk.mpr (Nat.zero_le i.1)
      linarith [ht.monotone h0i]
    have hcast : 0 + m + 1 = m + 1 := by omega
    let z_m : Fin (m + 1) → EuclideanPlane := Fin.cons c₀ z
    let t_m : Fin (m + 1) → ℝ := Fin.cons r₀ t
    let z' : Fin (0 + m + 1) → EuclideanPlane := fun i ↦ z_m (Fin.cast hcast i)
    have hz'_st : IsStrictCollinearChain z' := by
      rw [isStrictCollinearChain_iff]
      refine ⟨p₀, v, fun i ↦ t_m (Fin.cast hcast i), hv, fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · let i0 : Fin (m + 1) := Fin.cast hcast i
        let j0 : Fin (m + 1) := Fin.cast hcast j
        have hij0 : i0 < j0 := Fin.lt_def.mpr hij
        change t_m i0 < t_m j0
        by_cases hi_zero : i0.1 = 0
        · have hi_eq : i0 = 0 := Fin.ext hi_zero
          let j' : Fin m := ⟨j0.1 - 1, by omega⟩
          have hj_eq : j0 = Fin.succ j' := Fin.ext (by simp [j']; omega)
          have h0j : (⟨0, by omega⟩ : Fin m) ≤ j' := Fin.mk_le_mk.mpr (Nat.zero_le _)
          rw [hi_eq, hj_eq]; dsimp [t_m]
          exact hr_lt.trans_le (ht.monotone h0j)
        · let i' : Fin m := ⟨i0.1 - 1, by omega⟩
          let j' : Fin m := ⟨j0.1 - 1, by omega⟩
          have hi_eq : i0 = Fin.succ i' := Fin.ext (by simp [i']; omega)
          have hj_eq : j0 = Fin.succ j' := Fin.ext (by simp [j']; omega)
          rw [hi_eq, hj_eq]; dsimp [t_m]
          exact ht (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hij0; omega))
      · let i0 : Fin (m + 1) := Fin.cast hcast i
        change z_m i0 = p₀ + t_m i0 • v
        by_cases hi_zero : i0.1 = 0
        · rw [show i0 = 0 from Fin.ext hi_zero]; exact hc₀_eq
        · rw [show i0 = Fin.succ ⟨i0.1 - 1, by omega⟩ from Fin.ext (by simp; omega)]
          exact hz_eq _
    have hrg_z' : range z' = insert c₀ (range z) := by
      rw [← Fin.range_cons c₀ z]
      ext w; exact ⟨fun ⟨i, hiw⟩ ↦ ⟨Fin.cast hcast i, hiw⟩,
        fun ⟨j, hjw⟩ ↦ ⟨Fin.cast hcast.symm j, by simp [z', z_m, hjw]⟩⟩
    let D' : Set EuclideanPlane := insert s (insert s' (range z'))
    have hD'_center : IsDiamondConfigWithCenter 0 m D' c₀ := by
      rw [isDiamondConfigWithCenter_iff]
      have hz'0 : z' ⟨0, by omega⟩ = c₀ := rfl
      refine ⟨by simp; omega, z', s, s', hz'_st, hz'0.symm, ?_, ?_, ?_, rfl⟩
      · intro hcol; exact hnc_s (hcol.subset (by rw [hrg_z']; intro w hw; simp at hw ⊢; tauto))
      · intro hcol; exact hnc_s' (hcol.subset (by rw [hrg_z']; intro w hw; simp at hw ⊢; tauto))
      · ext w; simp only [mem_inter_iff, mem_singleton_iff]
        refine ⟨fun ⟨hw1, hw2⟩ ↦ hinter_line w hw1 ?_, fun h ↦ ?_⟩
        · have hb' : z' ⟨0 + m, by omega⟩ = b₀ := by
            change z_m ⟨0 + m, by omega⟩ = z ⟨m - 1, by omega⟩
            have hsucc : (⟨0 + m, by omega⟩ : Fin (m + 1)) = Fin.succ ⟨m - 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hsucc]; rfl
          have hseg_sub : segment ℝ (z' ⟨0, by omega⟩) (z' ⟨0 + m, by omega⟩) ⊆
              (affineSpan ℝ ({a₀, b₀} : Set EuclideanPlane) : Set EuclideanPlane) := by
            rw [hz'0, hb']
            exact (AffineSubspace.convex _).segment_subset hc₀_span
              (subset_affineSpan ℝ _ (by simp))
          exact hseg_sub hw2
        · subst h
          exact ⟨openSegment_subset_segment ℝ s s' hc₀_open, hz'0 ▸ left_mem_segment ℝ _ _⟩
    have hK_diff : K = D' \ {c₀} := by
      have hD'_eq : D' = insert c₀ K := by
        dsimp [D']; rw [hrg_z', hK_eq]; ext w
        simp only [mem_insert_iff]; tauto
      rw [hD'_eq, insert_sdiff_self_of_notMem hc₀_notK]
    exact isSubdiamondConfig_iff.mpr ⟨D', c₀, hD'_center, hK_diff⟩
  · rcases lt_or_ge (t ⟨m - 1, by omega⟩) r₀ with hr_gt | hr_le
    · -- `t (m - 1) < r₀`: symmetric `IsSubdiamondConfig m 0`, hence `IsSubdiamondConfig 0 m`
      left; refine ⟨m, IsSubdiamondConfig.symm ?_⟩
      have hc₀_notK : c₀ ∉ K := fun hcK ↦ by
        obtain ⟨i, hi⟩ := hmax_line c₀ hcK hc₀_span
        have hri : t i = r₀ := line_coord_unique hv ((hz_eq i).symm.trans (hi.trans hc₀_eq))
        have him : i ≤ (⟨m - 1, by omega⟩ : Fin m) := Fin.mk_le_mk.mpr (by omega)
        linarith [ht.monotone him]
      let z' : Fin (m + 1) → EuclideanPlane := Fin.snoc z c₀
      have hz'_st : IsStrictCollinearChain z' := by
        rw [isStrictCollinearChain_iff]
        refine ⟨p₀, v, Fin.snoc t r₀, hv, fun i j hij ↦ ?_, fun i ↦ ?_⟩
        · by_cases hj_last : j.1 = m
          · have hi_lt : i.1 < m := by omega
            have hj_eq : j = Fin.last m := Fin.ext hj_last
            have hi_eq : i = Fin.castSucc ⟨i.1, hi_lt⟩ := Fin.ext rfl
            have him : (⟨i.1, hi_lt⟩ : Fin m) ≤ ⟨m - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
            rw [hj_eq, hi_eq, Fin.snoc_last, Fin.snoc_castSucc]
            exact (ht.monotone him).trans_lt hr_gt
          · have hj_lt : j.1 < m := by omega
            have hi_lt : i.1 < m := by omega
            have hi_eq : i = Fin.castSucc ⟨i.1, hi_lt⟩ := Fin.ext rfl
            have hj_eq : j = Fin.castSucc ⟨j.1, hj_lt⟩ := Fin.ext rfl
            rw [hi_eq, hj_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact ht (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hij))
        · by_cases hi_last : i.1 = m
          · rw [show i = Fin.last m from Fin.ext hi_last]; simp [z', hc₀_eq]
          · have hi_lt : i.1 < m := by omega
            rw [show i = Fin.castSucc ⟨i.1, hi_lt⟩ from Fin.ext rfl]
            simp only [z', Fin.snoc_castSucc]; exact hz_eq _
      have hrg_z' : range z' = insert c₀ (range z) := Fin.range_snoc z c₀
      let D' : Set EuclideanPlane := insert s (insert s' (range z'))
      have hD'_center : IsDiamondConfigWithCenter m 0 D' c₀ := by
        rw [isDiamondConfigWithCenter_iff]
        have hb' : z' (Fin.last m) = c₀ := by simp [z']
        refine ⟨by simp; omega, z', s, s', hz'_st, hb'.symm, ?_, ?_, ?_, rfl⟩
        · intro hcol; exact hnc_s (hcol.subset (by rw [hrg_z']; intro w hw; simp at hw ⊢; tauto))
        · intro hcol; exact hnc_s' (hcol.subset (by rw [hrg_z']; intro w hw; simp at hw ⊢; tauto))
        · ext w; simp only [mem_inter_iff, mem_singleton_iff]
          let i0_m : Fin m := ⟨0, by omega⟩
          have ha' : z' i0_m.castSucc = a₀ := by simp only [z', Fin.snoc_castSucc]; rfl
          change (w ∈ segment ℝ s s' ∧ w ∈ segment ℝ (z' i0_m.castSucc) (z' (Fin.last m))) ↔ w = c₀
          rw [ha', hb']
          refine ⟨fun ⟨hw1, hw2⟩ ↦ hinter_line w hw1 ?_, fun h ↦ ?_⟩
          · exact ((AffineSubspace.convex _).segment_subset
              (subset_affineSpan ℝ _ (by simp)) hc₀_span) hw2
          · subst h
            exact ⟨openSegment_subset_segment ℝ s s' hc₀_open, right_mem_segment ℝ _ _⟩
      have hK_diff : K = D' \ {c₀} := by
        have hD'_eq : D' = insert c₀ K := by
          dsimp [D']; rw [hrg_z', hK_eq]; ext w; simp only [mem_insert_iff]; tauto
        rw [hD'_eq, insert_sdiff_self_of_notMem hc₀_notK]
      exact isSubdiamondConfig_iff.mpr ⟨D', c₀, hD'_center, hK_diff⟩
    · -- `t 0 ≤ r₀ ≤ t (m - 1)`: completeness forces `c₀ ∈ range z`, giving `D_{p,q}`
      right
      have hc₀_seg : c₀ ∈ segment ℝ a₀ b₀ := by
        have hden : 0 < t ⟨m - 1, by omega⟩ - t ⟨0, by omega⟩ := sub_pos.mpr hlt0m
        let α := (t ⟨m - 1, by omega⟩ - r₀) / (t ⟨m - 1, by omega⟩ - t ⟨0, by omega⟩)
        let β := (r₀ - t ⟨0, by omega⟩) / (t ⟨m - 1, by omega⟩ - t ⟨0, by omega⟩)
        refine ⟨α, β, div_nonneg (sub_nonneg.mpr hr_le) hden.le,
          div_nonneg (sub_nonneg.mpr hr_ge0) hden.le,
          by dsimp [α, β]; field_simp [hden.ne']; ring, ?_⟩
        dsimp [a₀, b₀]; rw [hz_eq, hz_eq, hc₀_eq]
        have hcomb : α * t ⟨0, by omega⟩ + β * t ⟨m - 1, by omega⟩ = r₀ := by
          dsimp [α, β]; field_simp [hden.ne']; ring
        have hsum : α + β = 1 := by dsimp [α, β]; field_simp [hden.ne']; ring
        calc α • (p₀ + t ⟨0, by omega⟩ • v) + β • (p₀ + t ⟨m - 1, by omega⟩ • v)
            = (α + β) • p₀ + (α * t ⟨0, by omega⟩ + β * t ⟨m - 1, by omega⟩) • v := by module
          _ = p₀ + r₀ • v := by rw [hsum, hcomb, one_smul]
      have hinter_seg : segment ℝ s s' ∩ segment ℝ a₀ b₀ = {c₀} := by
        ext w; simp only [mem_inter_iff, mem_singleton_iff]
        refine ⟨fun ⟨hw1, hw2⟩ ↦ hinter_line w hw1 ?_, fun h ↦ ?_⟩
        · exact ((AffineSubspace.convex _).segment_subset
            (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))) hw2
        · subst h; exact ⟨openSegment_subset_segment ℝ s s' hc₀_open, hc₀_seg⟩
      have hc₀K : c₀ ∈ K := by
        rw [← isCompleteConfig_iff.mp hK]
        exact mem_configCompletion_of_segment_inter_eq_singleton
          (subset_configCompletion K (hK_eq ▸ by simp))
          (subset_configCompletion K (hK_eq ▸ by simp))
          (subset_configCompletion K (hK_eq ▸ Or.inr (Or.inr ⟨⟨0, by omega⟩, rfl⟩)))
          (subset_configCompletion K (hK_eq ▸ Or.inr (Or.inr ⟨⟨m - 1, by omega⟩, rfl⟩)))
          hinter_seg
      obtain ⟨idx, hidx⟩ := hmax_line c₀ hc₀K hc₀_span
      let p := idx.1
      let q := m - 1 - p
      have hpq_sum : p + q + 1 = m := by omega
      refine ⟨p, q, isDiamondConfig_iff.mpr ⟨c₀, ?_⟩⟩
      rw [isDiamondConfigWithCenter_iff]
      let z_cast : Fin (p + q + 1) → EuclideanPlane := fun i ↦ z (Fin.cast hpq_sum i)
      have hz_cast_st : IsStrictCollinearChain z_cast := by
        rw [isStrictCollinearChain_iff]
        exact ⟨p₀, v, fun i ↦ t (Fin.cast hpq_sum i), hv,
          fun i j hij ↦ ht (Fin.lt_def.mpr hij), fun i ↦ hz_eq _⟩
      have hrg_cast : range z_cast = range z := by
        ext w; exact ⟨fun ⟨i, hiw⟩ ↦ ⟨Fin.cast hpq_sum i, hiw⟩,
          fun ⟨j, hjw⟩ ↦ ⟨Fin.cast hpq_sum.symm j, by simp [z_cast, hjw]⟩⟩
      refine ⟨by simp; omega, z_cast, s, s', hz_cast_st, hidx.symm,
        by rwa [hrg_cast], by rwa [hrg_cast], ?_, by rw [hrg_cast, ← hK_eq]⟩
      have h0 : z_cast ⟨0, by omega⟩ = a₀ := rfl
      have hm' : z_cast ⟨p + q, by omega⟩ = b₀ :=
        congrArg z (Fin.ext (by dsimp [p, q]; omega))
      rw [h0, hm']; exact hinter_seg

private lemma sporadic_of_chain_three_kneg {K : Set EuclideanPlane}
    (hnoB : ¬ IsBPosition K) (hmax_col : ∀ S ⊆ K, Collinear ℝ S → S.ncard ≤ 3)
    {z : Fin 3 → EuclideanPlane} (hz_mem_K : ∀ i, z i ∈ K)
    (hs_z012 : Sbtw ℝ (z 0) (z 1) (z 2)) {s u v : EuclideanPlane}
    (huK : u ∈ K) (hvK : v ∈ K) (hs_z1uv : Sbtw ℝ (z 1) u v)
    (hpu_s : 0 < perpLin (z 2 - z 0) (s - z 0) * perpLin (z 2 - z 0) (u - z 0))
    (hpv_s : 0 < perpLin (z 2 - z 0) (s - z 0) * perpLin (z 2 - z 0) (v - z 0))
    (hKneg_emp : (K ∩ oppOpenHalfPlane (z 0) (z 2) s) ≠ ∅)
    (hK_eq : K = {z 0, z 1, z 2} ∪ {u, v} ∪ (K ∩ oppOpenHalfPlane (z 0) (z 2) s)) :
    IsSporadicConfig K := by
  let a₀ := z 0
  let b₀ := z 2
  have ha₀b₀ : a₀ ≠ b₀ := hs_z012.left_ne_right
  let ℓ : AffineSubspace ℝ EuclideanPlane := affineSpan ℝ ({a₀, b₀} : Set EuclideanPlane)
  have hz_mem_ℓ (i : Fin 3) : z i ∈ ℓ := by
    fin_cases i
    exacts [subset_affineSpan ℝ _ (by simp [a₀]),
      hs_z012.wbtw.collinear.mem_affineSpan_of_mem_of_ne
        (by simp [a₀]) (by simp [b₀]) (by simp) ha₀b₀,
      subset_affineSpan ℝ _ (by simp [b₀])]
  let Kneg := K ∩ oppOpenHalfPlane a₀ b₀ s
  have hz1v : z 1 ≠ v := hs_z1uv.left_ne_right
  have hp_z0_nz : perpLin (v - z 1) (z 0 - z 1) ≠ 0 := by
    intro h0
    have hc : Collinear ℝ ({z 1, v, z 0} : Set EuclideanPlane) :=
      (collinear_insert_pair_iff hz1v).mpr h0
    have hv_ℓ : v ∈ ℓ := (affineSpan_le.mpr (by
      rintro x (rfl | rfl); exacts [hz_mem_ℓ 1, hz_mem_ℓ 0]))
      (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hs_z012.left_ne.symm)
    have hp := hpv_s
    rw [(mem_affineSpan_pair_iff_perpLin ha₀b₀).mp hv_ℓ, mul_zero] at hp
    exact lt_irrefl 0 hp
  have hopp_z02 : perpLin (v - z 1) (z 0 - z 1) * perpLin (v - z 1) (z 2 - z 1) < 0 := by
    obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_Ioo_of_sbtw hs_z012
    have hsub : (1 - θ) • (z 0 - z 1) + θ • (z 2 - z 1) = 0 := by rw [hθ]; module
    have hlin : (1 - θ) * perpLin (v - z 1) (z 0 - z 1) +
        θ * perpLin (v - z 1) (z 2 - z 1) = 0 := by
      simpa only [map_add, map_smul, smul_eq_mul, map_zero] using congrArg (perpLin (v - z 1)) hsub
    have hz2_eq : perpLin (v - z 1) (z 2 - z 1) =
        -((1 - θ) / θ) * perpLin (v - z 1) (z 0 - z 1) := by
      field_simp [hθ0.ne']; linarith only [hlin]
    rw [hz2_eq]
    have hdiv_pos := div_pos (sub_pos.mpr hθ1) hθ0
    have hsq_pos := sq_pos_of_ne_zero hp_z0_nz
    nlinarith only [hdiv_pos, hsq_pos]
  have hw_sbtw (w : EuclideanPlane) (hw : w ∈ Kneg) :
      (0 < perpLin (v - z 1) (z 0 - z 1) * perpLin (v - z 1) (w - z 1) ∧ Sbtw ℝ w (z 0) u) ∨
      (0 < perpLin (v - z 1) (z 2 - z 1) * perpLin (v - z 1) (w - z 1) ∧ Sbtw ℝ w (z 2) u) := by
    have hw_not_z1v : perpLin (v - z 1) (w - z 1) ≠ 0 := by
      intro h0
      have hcol4 : Collinear ℝ ({w, z 1, u, v} : Set EuclideanPlane) :=
        (collinear_affineSpan_pair (z 1) v).subset (by
          rintro q (rfl | rfl | rfl | rfl)
          exacts [(mem_affineSpan_pair_iff_perpLin hz1v).mpr h0, subset_affineSpan ℝ _ (by simp),
            hs_z1uv.wbtw.collinear.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hz1v,
            subset_affineSpan ℝ _ (by simp)])
      have hw_ne_u : w ≠ u := fun e ↦
        absurd (((mem_oppOpenHalfPlane_iff_perpLin ha₀b₀).mp (e ▸ hw.2)).trans hpu_s) (lt_irrefl _)
      have hw_ne_v : w ≠ v := fun e ↦
        absurd (((mem_oppOpenHalfPlane_iff_perpLin ha₀b₀).mp (e ▸ hw.2)).trans hpv_s) (lt_irrefl _)
      have hw_ne_z1 : w ≠ z 1 := fun e ↦ by
        have h2 := (mem_oppOpenHalfPlane_iff_perpLin ha₀b₀).mp (e ▸ hw.2)
        rw [(mem_affineSpan_pair_iff_perpLin ha₀b₀).mp (hz_mem_ℓ 1), mul_zero] at h2
        exact lt_irrefl 0 h2
      have hcard4 : ({w, z 1, u, v} : Set EuclideanPlane).ncard = 4 := by
        rw [ncard_insert_of_notMem (by simp [hw_ne_z1, hw_ne_u, hw_ne_v]),
          ncard_insert_of_notMem (by simp [hs_z1uv.left_ne, hz1v]), ncard_pair hs_z1uv.ne_right]
      have hle := hmax_col {w, z 1, u, v} (by
        rintro q (rfl | rfl | rfl | rfl); exacts [hw.1, hz_mem_K 1, huK, hvK]) hcol4
      omega
    have hex_sbtw_end {e_pt : EuclideanPlane} (heK : e_pt ∈ K) (he_ℓ : e_pt ∈ ℓ)
        (hside : 0 < perpLin (v - z 1) (e_pt - z 1) * perpLin (v - z 1) (w - z 1)) :
        Sbtw ℝ w e_pt u := by
      have hcol_ewu : Collinear ℝ ({e_pt, w, u} : Set EuclideanPlane) := by
        by_contra hnc
        exact hnoB (isBPosition_iff_verbatim.mpr ⟨z 1, hz_mem_K 1, u, huK, v, hvK, e_pt, heK,
          w, hw.1, hs_z1uv, (mem_openHalfPlane_iff_perpLin hz1v).mpr hside, hnc⟩)
      have heu : e_pt ≠ u := fun h ↦ by
        have hu_ℓ : u ∈ ℓ := h ▸ he_ℓ
        have hp := hpu_s
        rw [(mem_affineSpan_pair_iff_perpLin ha₀b₀).mp hu_ℓ, mul_zero] at hp
        exact lt_irrefl 0 hp
      obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
        (hcol_ewu.mem_affineSpan_of_mem_of_ne
          (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) heu)
      have hwu : w = e_pt + r • (u - e_pt) := by
        rw [← hr, AffineMap.lineMap_apply_module]; module
      have hr_neg : r < 0 := by
        have hpw := (mem_oppOpenHalfPlane_iff_perpLin ha₀b₀).mp hw.2
        have he0 : perpLin (b₀ - a₀) (e_pt - a₀) = 0 :=
          (mem_affineSpan_pair_iff_perpLin ha₀b₀).mp he_ℓ
        have hsub_w : w - a₀ = (e_pt - a₀) + r • ((u - a₀) - (e_pt - a₀)) := by rw [hwu]; module
        have hlin : perpLin (b₀ - a₀) (w - a₀) = r * perpLin (b₀ - a₀) (u - a₀) := by
          rw [hsub_w, map_add, map_smul, (perpLin (b₀ - a₀)).map_sub (u - a₀) (e_pt - a₀),
            he0, smul_eq_mul]; ring
        rw [hlin] at hpw
        by_contra hr0; push Not at hr0
        have hnn : 0 ≤ perpLin (b₀ - a₀) (s - a₀) * (r * perpLin (b₀ - a₀) (u - a₀)) := by
          rw [show perpLin (b₀ - a₀) (s - a₀) * (r * perpLin (b₀ - a₀) (u - a₀)) =
            r * (perpLin (b₀ - a₀) (s - a₀) * perpLin (b₀ - a₀) (u - a₀)) by ring]
          exact mul_nonneg hr0 hpu_s.le
        exact not_lt_of_ge hnn hpw
      have h1mr_pos : 0 < 1 - r := by linarith only [hr_neg]
      refine sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨-r / (1 - r),
        ⟨div_pos (neg_pos.mpr hr_neg) h1mr_pos,
          (div_lt_one h1mr_pos).mpr (by linarith only [hr_neg])⟩, ?_⟩, ?_⟩
      · rw [AffineMap.lineMap_apply_module, hwu]
        have hc2 : (1 - -r / (1 - r)) * r + -r / (1 - r) = 0 := by field_simp [h1mr_pos.ne']; ring
        calc (1 - -r / (1 - r)) • (e_pt + r • (u - e_pt)) + (-r / (1 - r)) • u
            = e_pt + ((1 - -r / (1 - r)) * r + -r / (1 - r)) • (u - e_pt) := by module
          _ = e_pt := by rw [hc2, zero_smul, add_zero]
      · exact fun hwu_eq ↦ absurd
          (((mem_oppOpenHalfPlane_iff_perpLin ha₀b₀).mp (hwu_eq ▸ hw.2)).trans hpu_s) (lt_irrefl _)
    by_cases hz0_pos : 0 < perpLin (v - z 1) (z 0 - z 1) * perpLin (v - z 1) (w - z 1)
    · exact Or.inl ⟨hz0_pos, hex_sbtw_end (hz_mem_K 0) (hz_mem_ℓ 0) hz0_pos⟩
    · have hz0_neg : perpLin (v - z 1) (z 0 - z 1) * perpLin (v - z 1) (w - z 1) < 0 :=
        lt_of_le_of_ne (not_lt.mp hz0_pos) (mul_ne_zero hp_z0_nz hw_not_z1v)
      have hz2_pos : 0 < perpLin (v - z 1) (z 2 - z 1) * perpLin (v - z 1) (w - z 1) :=
        mul_pos_of_mul_neg_same hopp_z02 hz0_neg
      exact Or.inr ⟨hz2_pos, hex_sbtw_end (hz_mem_K 2) (hz_mem_ℓ 2) hz2_pos⟩
  have hKneg_sub1 : Kneg.Subsingleton := by
    intro w₁ hw₁ w₂ hw₂
    by_contra hw12
    have hcol_w : Collinear ℝ ({w₁, w₂, z 1} : Set EuclideanPlane) := by
      by_contra hnc
      have hw2_hp : w₂ ∈ openHalfPlane (z 0) (z 2) w₁ :=
        (mem_openHalfPlane_iff_perpLin ha₀b₀).mpr
          (mul_pos_of_mul_neg_same ((mem_oppOpenHalfPlane_iff_perpLin ha₀b₀).mp hw₁.2)
            ((mem_oppOpenHalfPlane_iff_perpLin ha₀b₀).mp hw₂.2))
      exact hnoB (isBPosition_iff_verbatim.mpr
        ⟨z 0, hz_mem_K 0, z 1, hz_mem_K 1, z 2, hz_mem_K 2,
         w₁, hw₁.1, w₂, hw₂.1, hs_z012, hw2_hp, hnc⟩)
    have hw1_z1 : z 1 ≠ w₁ := fun h ↦ by
      have hp := (mem_oppOpenHalfPlane_iff_perpLin ha₀b₀).mp (h ▸ hw₁.2)
      rw [(mem_affineSpan_pair_iff_perpLin ha₀b₀).mp (hz_mem_ℓ 1), mul_zero] at hp
      exact lt_irrefl 0 hp
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
      ((hcol_w.subset (by rintro q (rfl | rfl | rfl) <;> simp :
        ({z 1, w₁, w₂} : Set _) ⊆ _)).mem_affineSpan_of_mem_of_ne
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hw1_z1)
    have hw2_eq : w₂ - z 1 = r • (w₁ - z 1) := by rw [← hr, AffineMap.lineMap_apply_module]; module
    have hr_pos : 0 < r := by
      have hp1 := (mem_oppOpenHalfPlane_iff_perpLin ha₀b₀).mp hw₁.2
      have hp2 := (mem_oppOpenHalfPlane_iff_perpLin ha₀b₀).mp hw₂.2
      have hz1_0 : perpLin (b₀ - a₀) (z 1 - a₀) = 0 :=
        (mem_affineSpan_pair_iff_perpLin ha₀b₀).mp (hz_mem_ℓ 1)
      have hsub2 : w₂ - a₀ = (z 1 - a₀) + r • ((w₁ - a₀) - (z 1 - a₀)) := by
        have : w₂ = z 1 + r • (w₁ - z 1) := by rw [← hw2_eq]; abel
        rw [this]; module
      have hlin : perpLin (b₀ - a₀) (w₂ - a₀) = r * perpLin (b₀ - a₀) (w₁ - a₀) := by
        rw [hsub2, map_add, map_smul, (perpLin (b₀ - a₀)).map_sub (w₁ - a₀) (z 1 - a₀),
          hz1_0, smul_eq_mul]; ring
      rw [hlin] at hp2
      by_contra hr0; push Not at hr0
      have hnn : 0 ≤ perpLin (b₀ - a₀) (s - a₀) * (r * perpLin (b₀ - a₀) (w₁ - a₀)) := by
        rw [show perpLin (b₀ - a₀) (s - a₀) * (r * perpLin (b₀ - a₀) (w₁ - a₀)) =
          r * (perpLin (b₀ - a₀) (s - a₀) * perpLin (b₀ - a₀) (w₁ - a₀)) by ring]
        exact mul_nonneg_of_nonpos_of_nonpos hr0 hp1.le
      exact not_lt_of_ge hnn hp2
    have hsame_v : 0 < perpLin (v - z 1) (w₁ - z 1) * perpLin (v - z 1) (w₂ - z 1) := by
      rw [hw2_eq, map_smul, smul_eq_mul]
      have hnz : perpLin (v - z 1) (w₁ - z 1) ≠ 0 := by
        rcases hw_sbtw w₁ hw₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> exact right_ne_zero_of_mul h.ne'
      have hsq := sq_pos_of_ne_zero hnz
      nlinarith only [hr_pos, hsq]
    have hfour_contra {e_pt : EuclideanPlane} (heK : e_pt ∈ K)
        (hs1 : Sbtw ℝ w₁ e_pt u) (hs2 : Sbtw ℝ w₂ e_pt u) : False := by
      have hcol4 : Collinear ℝ ({w₁, w₂, e_pt, u} : Set EuclideanPlane) :=
        (collinear_affineSpan_pair e_pt u).subset (by
          rintro q (rfl | rfl | rfl | rfl)
          exacts [hs1.wbtw.collinear.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp)
            hs1.ne_right,
            hs2.wbtw.collinear.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp)
              hs2.ne_right,
            subset_affineSpan ℝ _ (by simp), subset_affineSpan ℝ _ (by simp)])
      have hcard4 : ({w₁, w₂, e_pt, u} : Set EuclideanPlane).ncard = 4 := by
        rw [ncard_insert_of_notMem (by simp [hw12, hs1.left_ne, hs1.left_ne_right]),
          ncard_insert_of_notMem (by simp [hs2.left_ne, hs2.left_ne_right]),
          ncard_pair hs1.ne_right]
      have hle := hmax_col {w₁, w₂, e_pt, u} (by
        rintro q (rfl | rfl | rfl | rfl); exacts [hw₁.1, hw₂.1, heK, huK]) hcol4
      omega
    rcases hw_sbtw w₁ hw₁ with ⟨h1, hs1⟩ | ⟨h1, hs1⟩ <;>
      rcases hw_sbtw w₂ hw₂ with ⟨h2, hs2⟩ | ⟨h2, hs2⟩
    · exact hfour_contra (hz_mem_K 0) hs1 hs2
    · have h0w2 := mul_pos_of_mul_same_sign (by rwa [mul_comm] at h1) hsame_v
      exact absurd (hopp_z02.trans (mul_pos_of_mul_same_sign
        (by rwa [mul_comm] at h0w2) (by rwa [mul_comm] at h2))) (lt_irrefl _)
    · have h2w2 := mul_pos_of_mul_same_sign (by rwa [mul_comm] at h1) hsame_v
      exact absurd (hopp_z02.trans (mul_pos_of_mul_same_sign
        (by rwa [mul_comm] at h2) (by rwa [mul_comm] at h2w2))) (lt_irrefl _)
    · exact hfour_contra (hz_mem_K 2) hs1 hs2
  obtain ⟨w, hwKneg⟩ := Set.nonempty_iff_ne_empty.mpr hKneg_emp
  have hKneg_eq : Kneg = {w} := hKneg_sub1.eq_singleton_of_mem hwKneg
  have hnc_end {i : Fin 3} (hne : z i ≠ z 1) : ¬ Collinear ℝ ({z i, z 1, u} : Set _) := fun hc ↦ by
    have hu_ℓ : u ∈ ℓ := (affineSpan_le.mpr (by
      rintro x (rfl | rfl); exacts [hz_mem_ℓ i, hz_mem_ℓ 1]))
      (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne)
    have hp := hpu_s
    rw [(mem_affineSpan_pair_iff_perpLin ha₀b₀).mp hu_ℓ, mul_zero] at hp
    exact lt_irrefl 0 hp
  rcases hw_sbtw w hwKneg with ⟨_, hs_wz0u⟩ | ⟨_, hs_wz2u⟩
  · have hK_eq6 : K = {w, z 2, v, z 0, z 1, u} := by
      rw [hK_eq, show K ∩ oppOpenHalfPlane (z 0) (z 2) s = {w} from hKneg_eq]; ext q
      simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto
    rw [hK_eq6]
    exact isSporadicConfig_of_sbtw (hnc_end hs_z012.left_ne) hs_wz0u hs_z012.symm hs_z1uv.symm
  · have hK_eq6 : K = {w, z 0, v, z 2, z 1, u} := by
      rw [hK_eq, show K ∩ oppOpenHalfPlane (z 0) (z 2) s = {w} from hKneg_eq]; ext q
      simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto
    rw [hK_eq6]
    exact isSporadicConfig_of_sbtw (hnc_end hs_z012.ne_right.symm) hs_wz2u hs_z012 hs_z1uv.symm

/-- Complete structural classification of complete planar configurations with finite convex hull
lattices. -/
theorem complete_planar_classification {K : Set EuclideanPlane}
    (hK : IsCompleteConfig K)
    (hfin_lat : (chLattice K : Set (ConvexLattice EuclideanPlane)).Finite) :
    K = ∅ ∨ (∃ n, IsLinearConfig n K) ∨ (∃ n, IsTriangularConfig n K) ∨
      (∃ q, IsSubdiamondConfig 0 q K) ∨ (∃ p q, IsDiamondConfig p q K) ∨
      IsSporadicConfig K := by
  classical
  have hKfin : K.Finite := by
    have himg : (singletonConvex '' K).Finite :=
      hfin_lat.subset (by rintro _ ⟨x, hx, rfl⟩; exact singleton_mem_chLattice hx)
    exact himg.of_finite_image (fun _ _ _ _ h ↦ singletonConvex_injective h)
  have hnoB : ¬ IsBPosition K := fun hB ↦
    (Set.infinite_coe_iff.mp (infinite_chLattice_of_isBPosition hB)) hfin_lat
  by_cases hle4 : K.ncard ≤ 4
  · rcases (by omega : K.ncard = 0 ∨ K.ncard = 1 ∨ K.ncard = 2 ∨ K.ncard = 3 ∨ K.ncard = 4) with
      hc0 | hc1 | hc2 | hc3 | hc4
    · exact Or.inl ((Set.ncard_eq_zero hKfin).mp hc0)
    · obtain ⟨u, rfl⟩ := ncard_eq_one.mp hc1
      exact Or.inr (Or.inl ⟨1, isLinearConfig_iff.mpr ⟨by norm_num, by simp, hc1,
        collinear_singleton ℝ u⟩⟩)
    · obtain ⟨u, v, _, rfl⟩ := ncard_eq_two.mp hc2
      exact Or.inr (Or.inl ⟨2, isLinearConfig_iff.mpr ⟨by norm_num, by simp, hc2,
        collinear_pair ℝ u v⟩⟩)
    · rcases classification_ncard_eq_three hc3 with h | h
      · exact Or.inr (Or.inl ⟨3, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨2, h⟩))
    · rcases classification_ncard_eq_four hc4 with h | h | h | h
      · exact Or.inr (Or.inl ⟨4, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨3, h⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2, h⟩)))
      · exact absurd hK (h.not_isCompleteConfig_of_pos zero_lt_one zero_lt_one)
  · -- `5 ≤ K.ncard`: choose a maximum-cardinality collinear subset `L ⊆ K`
    have hge5 : 5 ≤ K.ncard := by omega
    let Kf := hKfin.toFinset
    have hKf_card : 5 ≤ Kf.card := by
      rwa [← Set.ncard_eq_toFinset_card K hKfin]
    obtain ⟨U5, hU5, hU5_card⟩ := Finset.exists_subset_card_eq hKf_card
    have hU5_sub : (U5 : Set EuclideanPlane) ⊆ K := fun x hx ↦ hKfin.mem_toFinset.mp (hU5 hx)
    obtain ⟨a_tr, ha_tr, b_tr, hb_tr, c_tr, hc_tr, hs_tr⟩ :=
      exists_sbtw_of_complete_ncard_ge_five hK hU5_sub U5.finite_toSet
        (by rw [Set.ncard_coe_finset, hU5_card])
    let colSets : Finset (Finset EuclideanPlane) :=
      Kf.powerset.filter fun F ↦ Collinear ℝ (F : Set EuclideanPlane)
    have htr_mem : ({a_tr, b_tr, c_tr} : Finset EuclideanPlane) ∈ colSets := by
      simp only [colSets, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun x hx ↦ hKfin.mem_toFinset.mpr ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · simpa using hs_tr.wbtw.collinear
    obtain ⟨Lf, hLf_mem, hLf_max⟩ := colSets.exists_max_image Finset.card ⟨_, htr_mem⟩
    let L : Set EuclideanPlane := (Lf : Set EuclideanPlane)
    obtain ⟨m, hm_def⟩ : ∃ m : ℕ, Lf.card = m := ⟨Lf.card, rfl⟩
    have hLK : L ⊆ K := fun x hx ↦
      hKfin.mem_toFinset.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hLf_mem).1) hx)
    have hLcol : Collinear ℝ L := (Finset.mem_filter.mp hLf_mem).2
    have hLcard : L.ncard = m := (Set.ncard_coe_finset Lf).trans hm_def
    have hm3 : 3 ≤ m := by
      have h3 : ({a_tr, b_tr, c_tr} : Finset EuclideanPlane).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hs_tr.left_ne, hs_tr.left_ne_right]),
          Finset.card_pair hs_tr.ne_right]
      linarith [hLf_max _ htr_mem, hm_def]
    have hmax_col : ∀ S ⊆ K, Collinear ℝ S → S.ncard ≤ m := by
      intro S hSK hSc
      have hSf : S.Finite := hKfin.subset hSK
      have hmem : hSf.toFinset ∈ colSets := by
        simp only [colSets, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun x hx ↦ hKfin.mem_toFinset.mpr (hSK (hSf.mem_toFinset.mp hx)),
          by simpa using hSc⟩
      rw [Set.ncard_eq_toFinset_card S hSf]
      exact (hLf_max _ hmem).trans_eq hm_def
    have hLlin : IsLinearConfig m L :=
      isLinearConfig_iff.mpr ⟨by omega, Lf.finite_toSet, hLcard, hLcol⟩
    obtain ⟨z, hz, hLz⟩ := exists_strictCollinearChain_of_isLinearConfig hLlin
    let a₀ := z ⟨0, by omega⟩
    let b₀ := z ⟨m - 1, by omega⟩
    have ha₀b₀ : a₀ ≠ b₀ := fun h ↦ by
      have := congrArg Fin.val (hz.injective h); dsimp at this; omega
    let ℓ : AffineSubspace ℝ EuclideanPlane := affineSpan ℝ ({a₀, b₀} : Set EuclideanPlane)
    have hL_sub_ℓ : L ⊆ (ℓ : Set EuclideanPlane) := by
      rw [hLz]; rintro _ ⟨i, rfl⟩
      exact hz.collinear_range.mem_affineSpan_of_mem_of_ne
        ⟨⟨0, by omega⟩, rfl⟩ ⟨⟨m - 1, by omega⟩, rfl⟩ ⟨i, rfl⟩ ha₀b₀
    have hz_mem_L (i : Fin m) : z i ∈ L := hLz.symm ▸ mem_range_self i
    have hz_mem_K (i : Fin m) : z i ∈ K := hLK (hz_mem_L i)
    have hz_mem_ℓ (i : Fin m) : z i ∈ ℓ := hL_sub_ℓ (hz_mem_L i)
    have hmax_line : ∀ w ∈ K, w ∈ ℓ → w ∈ range z := by
      intro w hwK hwℓ
      rw [← hLz]
      by_contra hwnL
      have hcol_ins : Collinear ℝ (insert w L) :=
        (collinear_affineSpan_pair a₀ b₀).subset (by
          rintro q (rfl | hqL)
          exacts [hwℓ, hL_sub_ℓ hqL])
      have hcard_ins : (insert w L).ncard = m + 1 := by
        rw [ncard_insert_of_notMem hwnL Lf.finite_toSet, hLcard]
      have hle := hmax_col (insert w L) (insert_subset hwK hLK) hcol_ins
      omega
    by_cases hdiff_emp : (K \ L) = ∅
    · -- `K = L`, so `IsLinearConfig m K`
      have hKL : K = L := Subset.antisymm
        (fun x hx ↦ by by_contra hxn; exact (eq_empty_iff_forall_notMem.mp hdiff_emp) x ⟨hx, hxn⟩)
        hLK
      exact Or.inr (Or.inl ⟨m, hKL ▸ hLlin⟩)
    · -- Pick a point `s₀ ∈ K \ L` and partition `K \ L` into `Kpos` and `Kneg`
      obtain ⟨s₀, hs₀K, hs₀_notL⟩ := Set.nonempty_iff_ne_empty.mpr hdiff_emp
      have hs₀_notℓ : s₀ ∉ ℓ := fun hm ↦ hs₀_notL (hLz ▸ hmax_line s₀ hs₀K hm)
      have hp_s₀ : perpLin (b₀ - a₀) (s₀ - a₀) ≠ 0 :=
        mt (mem_affineSpan_pair_iff_perpLin ha₀b₀).mpr hs₀_notℓ
      -- Choose reference side `s_ref ∈ K \ ℓ` so that `Kpos` has size `≥ Kneg`
      let Hpos0 := K ∩ openHalfPlane a₀ b₀ s₀
      let Hneg0 := K ∩ oppOpenHalfPlane a₀ b₀ s₀
      have hex_ref : ∃ s_ref ∈ K, s_ref ∉ ℓ ∧
          (K ∩ oppOpenHalfPlane a₀ b₀ s_ref).ncard ≤
            (K ∩ openHalfPlane a₀ b₀ s_ref).ncard := by
        by_cases hle_pn : Hneg0.ncard ≤ Hpos0.ncard
        · exact ⟨s₀, hs₀K, hs₀_notℓ, hle_pn⟩
        · have hne_neg : Hneg0.Nonempty :=
            Set.nonempty_of_ncard_ne_zero (by omega)
          obtain ⟨s₁, hs₁K, hs₁_opp⟩ := hne_neg
          have hp_s₁_neg : perpLin (b₀ - a₀) (s₀ - a₀) * perpLin (b₀ - a₀) (s₁ - a₀) < 0 :=
            (mem_oppOpenHalfPlane_iff_perpLin ha₀b₀).mp hs₁_opp
          have hs₁_notℓ : s₁ ∉ ℓ := fun hm ↦ by
            rw [(mem_affineSpan_pair_iff_perpLin ha₀b₀).mp hm, mul_zero] at hp_s₁_neg
            exact lt_irrefl 0 hp_s₁_neg
          have hpos_eq : K ∩ openHalfPlane a₀ b₀ s₁ = Hneg0 := by
            ext x; simp only [Hneg0, mem_inter_iff, mem_openHalfPlane_iff_perpLin ha₀b₀,
              mem_oppOpenHalfPlane_iff_perpLin ha₀b₀]
            exact and_congr_right fun _ ↦
              ⟨fun h ↦ mul_neg_of_mul_opp_sign (by rwa [mul_comm] at hp_s₁_neg) h,
               fun h ↦ mul_pos_of_mul_neg_same hp_s₁_neg h⟩
          have hneg_eq : K ∩ oppOpenHalfPlane a₀ b₀ s₁ = Hpos0 := by
            ext x; simp only [Hpos0, mem_inter_iff, mem_openHalfPlane_iff_perpLin ha₀b₀,
              mem_oppOpenHalfPlane_iff_perpLin ha₀b₀]
            exact and_congr_right fun _ ↦
              ⟨fun h ↦ mul_pos_of_mul_neg_same (by rwa [mul_comm] at hp_s₁_neg) h,
               fun h ↦ mul_neg_of_mul_opp_sign hp_s₁_neg h⟩
          refine ⟨s₁, hs₁K, hs₁_notℓ, ?_⟩
          rw [hpos_eq, hneg_eq]; omega
      obtain ⟨s, hsK, hs_notℓ, hneg_le_pos⟩ := hex_ref
      let Kpos := K ∩ openHalfPlane a₀ b₀ s
      let Kneg := K ∩ oppOpenHalfPlane a₀ b₀ s
      have hneg_le_pos' : Kneg.ncard ≤ Kpos.ncard := hneg_le_pos
      have hp_s : perpLin (b₀ - a₀) (s - a₀) ≠ 0 :=
        mt (mem_affineSpan_pair_iff_perpLin ha₀b₀).mpr hs_notℓ
      have hs_Kpos : s ∈ Kpos :=
        ⟨hsK, (mem_openHalfPlane_iff_perpLin ha₀b₀).mpr (mul_self_pos.mpr hp_s)⟩
      have hKpos_fin : Kpos.Finite := hKfin.subset inter_subset_left
      have hKneg_fin : Kneg.Finite := hKfin.subset inter_subset_left
      have hK_decomp : K = range z ∪ Kpos ∪ Kneg := by
        ext x; constructor
        · intro hxK
          by_cases hxℓ : x ∈ ℓ
          · exact Or.inl (Or.inl (hmax_line x hxK hxℓ))
          · have hpx : perpLin (b₀ - a₀) (x - a₀) ≠ 0 :=
              mt (mem_affineSpan_pair_iff_perpLin ha₀b₀).mpr hxℓ
            rcases lt_or_gt_of_ne (mul_ne_zero hp_s hpx) with hneg | hpos
            · exact Or.inr ⟨hxK, (mem_oppOpenHalfPlane_iff_perpLin ha₀b₀).mpr hneg⟩
            · exact Or.inl (Or.inr ⟨hxK, (mem_openHalfPlane_iff_perpLin ha₀b₀).mpr hpos⟩)
        · rintro ((hxz | hxpos) | hxneg)
          exacts [hLK (hLz.symm ▸ hxz), hxpos.1, hxneg.1]
      -- Subcase `m ≥ 4`: `Kpos.ncard = 1`
      by_cases hm4 : 4 ≤ m
      · have hKpos_sub1 : Kpos.Subsingleton := by
          intro u hu v hv
          by_contra huv
          have hu_notℓ : u ∉ ℓ := fun hm ↦ by
            have h0 := (mem_affineSpan_pair_iff_perpLin ha₀b₀).mp hm
            have hp := (mem_openHalfPlane_iff_perpLin ha₀b₀).mp hu.2
            rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
          -- At most 1 of `z 0, z 1, z 2, z 3` can be collinear with `{u, v}`
          have hnot_all : ¬ (Collinear ℝ ({u, v, z ⟨1, by omega⟩} : Set EuclideanPlane) ∧
              Collinear ℝ ({u, v, z ⟨2, by omega⟩} : Set EuclideanPlane)) := by
            rintro ⟨hc1, hc2⟩
            have hz12 : z ⟨1, by omega⟩ ≠ z ⟨2, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val (hz.injective h); dsimp at this; omega
            have hsub : ({z ⟨1, by omega⟩, z ⟨2, by omega⟩} : Set EuclideanPlane) ⊆
                affineSpan ℝ ({u, v} : Set EuclideanPlane) := by
              rintro w (rfl | rfl)
              · exact hc1.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) huv
              · exact hc2.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) huv
            have hu_sp : u ∈ affineSpan ℝ ({z ⟨1, by omega⟩, z ⟨2, by omega⟩} : Set _) := by
              have hcol4 : Collinear ℝ ({z ⟨1, by omega⟩, z ⟨2, by omega⟩, u} : Set _) :=
                (collinear_affineSpan_pair u v).subset (by
                  rintro w (rfl | rfl | rfl)
                  exacts [hsub (by simp), hsub (by simp), subset_affineSpan ℝ _ (by simp)])
              exact hcol4.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hz12
            have h12_sub_ℓ : ({z ⟨1, by omega⟩, z ⟨2, by omega⟩} : Set EuclideanPlane) ⊆ ℓ := by
              rintro w (rfl | rfl) <;> exact hz_mem_ℓ _
            exact hu_notℓ ((affineSpan_le.mpr h12_sub_ℓ) hu_sp)
          obtain ⟨p₀', v', t', hv', ht', hz_eq'⟩ := (isStrictCollinearChain_iff z).mp hz
          have hs_013 : Sbtw ℝ a₀ (z ⟨1, by omega⟩) b₀ := by
            dsimp [a₀, b₀]; rw [hz_eq', hz_eq', hz_eq']
            exact sbtw_of_strictMono_line hv' ht' (Fin.mk_lt_mk.mpr (by omega))
              (Fin.mk_lt_mk.mpr (by omega))
          have hs_023 : Sbtw ℝ a₀ (z ⟨2, by omega⟩) b₀ := by
            dsimp [a₀, b₀]; rw [hz_eq', hz_eq', hz_eq']
            exact sbtw_of_strictMono_line hv' ht' (Fin.mk_lt_mk.mpr (by omega))
              (Fin.mk_lt_mk.mpr (by omega))
          have hv_hp_u : v ∈ openHalfPlane a₀ b₀ u :=
            (mem_openHalfPlane_iff_perpLin ha₀b₀).mpr
              (mul_pos_of_mul_same_sign ((mem_openHalfPlane_iff_perpLin ha₀b₀).mp hu.2)
                ((mem_openHalfPlane_iff_perpLin ha₀b₀).mp hv.2))
          by_cases hc1 : Collinear ℝ ({u, v, z ⟨1, by omega⟩} : Set EuclideanPlane)
          · have hc2 : ¬ Collinear ℝ ({u, v, z ⟨2, by omega⟩} : Set EuclideanPlane) :=
              fun h2 ↦ hnot_all ⟨hc1, h2⟩
            exact hnoB (isBPosition_iff_verbatim.mpr
              ⟨a₀, hz_mem_K ⟨0, by omega⟩,
               z ⟨2, by omega⟩, hz_mem_K ⟨2, by omega⟩,
               b₀, hz_mem_K ⟨m - 1, by omega⟩,
               u, hu.1, v, hv.1, hs_023, hv_hp_u, hc2⟩)
          · exact hnoB (isBPosition_iff_verbatim.mpr
              ⟨a₀, hz_mem_K ⟨0, by omega⟩,
               z ⟨1, by omega⟩, hz_mem_K ⟨1, by omega⟩,
               b₀, hz_mem_K ⟨m - 1, by omega⟩,
               u, hu.1, v, hv.1, hs_013, hv_hp_u, hc1⟩)
        have hKpos_eq : Kpos = {s} := hKpos_sub1.eq_singleton_of_mem hs_Kpos
        have hKneg_le1 : Kneg.ncard ≤ 1 := by
          have h1 : Kpos.ncard = 1 := by rw [hKpos_eq, ncard_singleton]
          exact hneg_le_pos'.trans_eq h1
        rcases (by omega : Kneg.ncard = 0 ∨ Kneg.ncard = 1) with hn0 | hn1
        · have hKneg_emp : Kneg = ∅ := (Set.ncard_eq_zero hKneg_fin).mp hn0
          have hK_tri_eq : K = insert s (range z) := by
            rw [hK_decomp, hKpos_eq, hKneg_emp]; ext w
            simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false]; tauto
          have hnc : ¬ Collinear ℝ (insert s (range z)) := fun hcol ↦
            hs_notℓ (hcol.mem_affineSpan_of_mem_of_ne (Or.inr ⟨⟨0, by omega⟩, rfl⟩)
              (Or.inr ⟨⟨m - 1, by omega⟩, rfl⟩) (Or.inl rfl) ha₀b₀)
          exact Or.inr (Or.inr (Or.inl ⟨m, isTriangularConfig_iff.mpr
            ⟨by omega, z, s, hz, hnc, hK_tri_eq⟩⟩))
        · obtain ⟨s', hs'_eq⟩ := ncard_eq_one.mp hn1
          have hs'Kneg : s' ∈ Kneg := hs'_eq ▸ mem_singleton s'
          have hK_two : K = insert s (insert s' (range z)) := by
            rw [hK_decomp, hKpos_eq, hs'_eq]; ext w
            simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto
          rcases two_stars_across_chain_classification hm3 hK hz hs'Kneg.2 hK_two hmax_line with
            hsubD | hD
          · exact Or.inr (Or.inr (Or.inr (Or.inl hsubD)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hD))))
      · -- `m = 3`: `L = {z 0, z 1, z 2}` with `Sbtw ℝ (z 0) (z 1) (z 2)`
        have hm_eq3 : m = 3 := by omega
        subst hm_eq3
        obtain ⟨p₀', v', t', hv', ht', hz_eq'⟩ := (isStrictCollinearChain_iff z).mp hz
        have hs_z012 : Sbtw ℝ (z 0) (z 1) (z 2) := by
          rw [hz_eq' 0, hz_eq' 1, hz_eq' 2]
          exact sbtw_of_strictMono_line hv' ht' (by decide) (by decide)
        -- Any two points in `Kpos` must be collinear with `z 1`
        have hcol_z1_pos {u v : EuclideanPlane} (hu : u ∈ Kpos) (hv : v ∈ Kpos) :
            Collinear ℝ ({u, v, z 1} : Set EuclideanPlane) := by
          by_contra hnc
          have hv_hp : v ∈ openHalfPlane (z 0) (z 2) u :=
            (mem_openHalfPlane_iff_perpLin ha₀b₀).mpr
              (mul_pos_of_mul_same_sign ((mem_openHalfPlane_iff_perpLin ha₀b₀).mp hu.2)
                ((mem_openHalfPlane_iff_perpLin ha₀b₀).mp hv.2))
          exact hnoB (isBPosition_iff_verbatim.mpr
            ⟨z 0, hz_mem_K 0, z 1, hz_mem_K 1, z 2, hz_mem_K 2,
             u, hu.1, v, hv.1, hs_z012, hv_hp, hnc⟩)
        have hKpos_le2 : Kpos.ncard ≤ 2 := by
          by_contra hgt2
          have hu_notℓ (u : EuclideanPlane) (hu : u ∈ Kpos) : u ≠ z 1 := fun h ↦ by
            have hm : u ∈ ℓ := h ▸ hz_mem_ℓ 1
            have hp := (mem_openHalfPlane_iff_perpLin ha₀b₀).mp hu.2
            rw [(mem_affineSpan_pair_iff_perpLin ha₀b₀).mp hm, mul_zero] at hp
            exact lt_irrefl 0 hp
          have hsub_line : insert (z 1) Kpos ⊆ affineSpan ℝ ({z 1, s} : Set EuclideanPlane) := by
            rintro w (rfl | hw)
            · exact subset_affineSpan ℝ _ (by simp)
            · have hc := hcol_z1_pos hs_Kpos hw
              have hc' : Collinear ℝ ({z 1, s, w} : Set EuclideanPlane) :=
                hc.subset (by rintro q (rfl | rfl | rfl) <;> simp)
              exact hc'.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp)
                (hu_notℓ s hs_Kpos).symm
          have hcol_ins : Collinear ℝ (insert (z 1) Kpos) :=
            (collinear_affineSpan_pair (z 1) s).subset hsub_line
          have hz1_not : z 1 ∉ Kpos := fun hm ↦ hu_notℓ (z 1) hm rfl
          have hcard_ins : (insert (z 1) Kpos).ncard = Kpos.ncard + 1 :=
            ncard_insert_of_notMem hz1_not hKpos_fin
          have hle := hmax_col (insert (z 1) Kpos)
            (insert_subset (hz_mem_K 1) inter_subset_left) hcol_ins
          omega
        have hKpos_ge1 : 1 ≤ Kpos.ncard := (Set.ncard_pos hKpos_fin).mpr ⟨s, hs_Kpos⟩
        rcases (by omega : Kpos.ncard = 1 ∨ Kpos.ncard = 2) with hpos1 | hpos2
        · -- `Kpos.ncard = 1`, so `Kneg.ncard ≤ 1`
          have hKpos_eq : Kpos = {s} := by
            obtain ⟨u, hu⟩ := ncard_eq_one.mp hpos1
            have : s = u := mem_singleton_iff.mp (hu ▸ hs_Kpos)
            exact this ▸ hu
          have hKneg_le1 : Kneg.ncard ≤ 1 := hneg_le_pos'.trans_eq hpos1
          rcases (by omega : Kneg.ncard = 0 ∨ Kneg.ncard = 1) with hn0 | hn1
          · have hKneg_emp : Kneg = ∅ := (Set.ncard_eq_zero hKneg_fin).mp hn0
            have hK_tri_eq : K = insert s (range z) := by
              rw [hK_decomp, hKpos_eq, hKneg_emp]; ext w
              simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false]; tauto
            have hnc : ¬ Collinear ℝ (insert s (range z)) := fun hcol ↦
              hs_notℓ (hcol.mem_affineSpan_of_mem_of_ne (Or.inr ⟨0, rfl⟩)
                (Or.inr ⟨2, rfl⟩) (Or.inl rfl) ha₀b₀)
            exact Or.inr (Or.inr (Or.inl ⟨3, isTriangularConfig_iff.mpr
              ⟨by omega, z, s, hz, hnc, hK_tri_eq⟩⟩))
          · obtain ⟨s', hs'_eq⟩ := ncard_eq_one.mp hn1
            have hs'Kneg : s' ∈ Kneg := hs'_eq ▸ mem_singleton s'
            have hK_two : K = insert s (insert s' (range z)) := by
              rw [hK_decomp, hKpos_eq, hs'_eq]; ext w
              simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto
            rcases two_stars_across_chain_classification (by omega) hK hz hs'Kneg.2 hK_two
              hmax_line with hsubD | hD
            · exact Or.inr (Or.inr (Or.inr (Or.inl hsubD)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hD))))
        · -- `Kpos.ncard = 2`: `Kpos = {u, v}` with `Sbtw ℝ (z 1) u v` (up to swap of `u, v`)
          obtain ⟨u₀, v₀, huv₀, hKpos_pair⟩ := ncard_eq_two.mp hpos2
          have hu₀ : u₀ ∈ Kpos := hKpos_pair ▸ by simp
          have hv₀ : v₀ ∈ Kpos := hKpos_pair ▸ by simp
          have hz1_not_pos : z 1 ∉ Kpos := fun hm ↦ by
            have hp := (mem_openHalfPlane_iff_perpLin ha₀b₀).mp hm.2
            have h0 := (mem_affineSpan_pair_iff_perpLin ha₀b₀).mp (hz_mem_ℓ 1)
            rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
          -- Order `{z 1, u₀, v₀}` into `Sbtw ℝ (z 1) u v`
          obtain ⟨u, v, hKpos_uv, hs_z1uv⟩ :
              ∃ u v, Kpos = {u, v} ∧ Sbtw ℝ (z 1) u v := by
            have h3_card : ({z 1, u₀, v₀} : Set EuclideanPlane).ncard = 3 := by
              rw [ncard_insert_of_notMem (by
                rintro (h | h) <;> exact hz1_not_pos (h ▸ ‹_›)), ncard_pair huv₀]
            have h3_col : Collinear ℝ ({z 1, u₀, v₀} : Set EuclideanPlane) :=
              (hcol_z1_pos hu₀ hv₀).subset (by rintro q (rfl | rfl | rfl) <;> simp)
            obtain ⟨c3, hc3, hc3_eq⟩ := exists_strictCollinearChain_of_isLinearConfig
              (isLinearConfig_iff.mpr ⟨by norm_num, by simp, h3_card, h3_col⟩)
            obtain ⟨q₀, w_dir, τ, hw_dir, hτ, hc3_form⟩ := (isStrictCollinearChain_iff c3).mp hc3
            have hs_c3 : Sbtw ℝ (c3 0) (c3 1) (c3 2) := by
              rw [hc3_form 0, hc3_form 1, hc3_form 2]
              exact sbtw_of_strictMono_line hw_dir hτ (by decide) (by decide)
            -- `z 1 ≠ c3 1` since `perpLin (b₀ - a₀) (· - a₀)` has the same sign on `u₀, v₀`
            have hz1_not_mid : c3 1 ≠ z 1 := by
              intro hmid
              have hc0_mem : c3 0 ∈ ({u₀, v₀} : Set EuclideanPlane) := by
                have hm : c3 0 ∈ ({z 1, u₀, v₀} : Set EuclideanPlane) := hc3_eq ▸ mem_range_self 0
                rcases hm with h | h | h
                · exact absurd (h.trans hmid.symm) hs_c3.left_ne
                · exact Or.inl h
                · exact Or.inr h
              have hc2_mem : c3 2 ∈ ({u₀, v₀} : Set EuclideanPlane) := by
                have hm : c3 2 ∈ ({z 1, u₀, v₀} : Set EuclideanPlane) := hc3_eq ▸ mem_range_self 2
                rcases hm with h | h | h
                · exact absurd (hmid.trans h.symm) hs_c3.ne_right
                · exact Or.inl h
                · exact Or.inr h
              have hp0 : 0 < perpLin (b₀ - a₀) (s - a₀) * perpLin (b₀ - a₀) (c3 0 - a₀) := by
                rcases hc0_mem with rfl | rfl <;>
                  exact (mem_openHalfPlane_iff_perpLin ha₀b₀).mp ‹c3 0 ∈ Kpos›.2
              have hp2 : 0 < perpLin (b₀ - a₀) (s - a₀) * perpLin (b₀ - a₀) (c3 2 - a₀) := by
                rcases hc2_mem with rfl | rfl <;>
                  exact (mem_openHalfPlane_iff_perpLin ha₀b₀).mp ‹c3 2 ∈ Kpos›.2
              obtain ⟨θ, hθ0, hθ1, hθ_eq⟩ := exists_Ioo_of_sbtw hs_c3
              have hsub : c3 1 - a₀ = (1 - θ) • (c3 0 - a₀) + θ • (c3 2 - a₀) := by
                rw [hθ_eq]; module
              have hp1 : perpLin (b₀ - a₀) (c3 1 - a₀) = 0 := by
                rw [hmid]; exact (mem_affineSpan_pair_iff_perpLin ha₀b₀).mp (hz_mem_ℓ 1)
              have hlin := congrArg (perpLin (b₀ - a₀)) hsub
              rw [hp1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hlin
              have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ1
              rcases mul_pos_iff.mp hp0 with ⟨hs1, hc0⟩ | ⟨hs1, hc0⟩ <;>
                rcases mul_pos_iff.mp hp2 with ⟨hs2, hc2⟩ | ⟨hs2, hc2⟩ <;>
                nlinarith only [hθ0, h1mθ, hlin, hs1, hc0, hs2, hc2]
            have hz1_end : c3 0 = z 1 ∨ c3 2 = z 1 := by
              obtain ⟨idx, hidx⟩ : z 1 ∈ range c3 := hc3_eq ▸ by simp
              fin_cases idx
              · exact Or.inl hidx
              · exact absurd hidx hz1_not_mid
              · exact Or.inr hidx
            rcases hz1_end with h0 | h2
            · refine ⟨c3 1, c3 2, ?_, h0 ▸ hs_c3⟩
              have hpair_eq : ({z 1, c3 1, c3 2} : Set EuclideanPlane) = {z 1, u₀, v₀} := by
                rw [hc3_eq, ← h0]; ext q; simp only [mem_insert_iff, mem_singleton_iff, mem_range]
                exact ⟨by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩],
                  fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi]⟩
              rw [hKpos_pair]
              ext q
              have hq1 : q ≠ z 1 → (q ∈ ({c3 1, c3 2} : Set _) ↔ q ∈ ({u₀, v₀} : Set _)) := by
                intro hne
                have := Set.ext_iff.mp hpair_eq q
                simp only [mem_insert_iff, mem_singleton_iff, hne, false_or] at this
                exact this
              by_cases hqz1 : q = z 1
              · subst hqz1
                have h1n : c3 1 ≠ c3 0 := hs_c3.left_ne.symm
                have h2n : c3 2 ≠ c3 0 := hs_c3.left_ne_right.symm
                rw [h0] at h1n h2n
                have hu0n : z 1 ≠ u₀ := fun h ↦ hz1_not_pos (h ▸ hu₀)
                have hv0n : z 1 ≠ v₀ := fun h ↦ hz1_not_pos (h ▸ hv₀)
                simp [h1n.symm, h2n.symm, hu0n, hv0n]
              · simp only [mem_insert_iff, mem_singleton_iff]
                simpa only [mem_insert_iff, mem_singleton_iff] using (hq1 hqz1).symm
            · refine ⟨c3 1, c3 0, ?_, h2 ▸ hs_c3.symm⟩
              have hpair_eq : ({z 1, c3 1, c3 0} : Set EuclideanPlane) = {z 1, u₀, v₀} := by
                rw [hc3_eq, ← h2]; ext q; simp only [mem_insert_iff, mem_singleton_iff, mem_range]
                exact ⟨by rintro (rfl | rfl | rfl); exacts [⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩],
                  fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi]⟩
              rw [hKpos_pair]
              ext q
              by_cases hqz1 : q = z 1
              · subst hqz1
                have h1n : c3 1 ≠ c3 2 := hs_c3.ne_right
                have h0n : c3 0 ≠ c3 2 := hs_c3.left_ne_right
                rw [h2] at h1n h0n
                have hu0n : z 1 ≠ u₀ := fun h ↦ hz1_not_pos (h ▸ hu₀)
                have hv0n : z 1 ≠ v₀ := fun h ↦ hz1_not_pos (h ▸ hv₀)
                simp [h1n.symm, h0n.symm, hu0n, hv0n]
              · have := Set.ext_iff.mp hpair_eq q
                simp only [mem_insert_iff, mem_singleton_iff, hqz1, false_or] at this ⊢
                exact this.symm
          have huKpos : u ∈ Kpos := hKpos_uv ▸ by simp
          have hvKpos : v ∈ Kpos := hKpos_uv ▸ by simp
          have hrg_z3 : range z = {z 0, z 1, z 2} := by
            ext q; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
            exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
              by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
          by_cases hKneg_emp : Kneg = ∅
          · -- `K = {z 0, z 1, z 2, u, v}` is `IsDiamondConfig 0 2 K` (axis `z 1 - u - v`)
            right; right; right; right; left
            refine ⟨0, 2, isDiamondConfig_iff.mpr ⟨z 1, ?_⟩⟩
            rw [isDiamondConfigWithCenter_iff]
            obtain ⟨t_uv, ht_uv0, ht_uv1, htu⟩ := exists_Ioo_of_sbtw hs_z1uv
            have hz1v : z 1 ≠ v := hs_z1uv.left_ne_right
            have hchain_uv : IsStrictCollinearChain ![z 1, u, v] := by
              rw [isStrictCollinearChain_iff]
              refine ⟨z 1, v - z 1, ![0, t_uv, 1], sub_ne_zero.mpr hz1v.symm,
                fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith,
                fun i ↦ ?_⟩
              fin_cases i
              · simp
              · dsimp; exact htu
              · simp
            have hnc_z0 : ¬ Collinear ℝ (insert (z 0) (range ![z 1, u, v])) := by
              intro hc
              have hu_sp : u ∈ ℓ := by
                have hz01 : z 0 ≠ z 1 := hs_z012.left_ne
                have hc3 : Collinear ℝ ({z 0, z 1, u} : Set EuclideanPlane) :=
                  hc.subset (by
                    rintro q (rfl | rfl | rfl)
                    exacts [Or.inl rfl, Or.inr ⟨0, rfl⟩, Or.inr ⟨1, rfl⟩])
                have h01_sub : ({z 0, z 1} : Set EuclideanPlane) ⊆ ℓ := by
                  rintro q (rfl | rfl); exacts [hz_mem_ℓ 0, hz_mem_ℓ 1]
                exact (affineSpan_le.mpr h01_sub)
                  (hc3.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hz01)
              have hp := (mem_openHalfPlane_iff_perpLin ha₀b₀).mp huKpos.2
              rw [(mem_affineSpan_pair_iff_perpLin ha₀b₀).mp hu_sp, mul_zero] at hp
              exact lt_irrefl 0 hp
            have hnc_z2 : ¬ Collinear ℝ (insert (z 2) (range ![z 1, u, v])) := by
              intro hc
              have hu_sp : u ∈ ℓ := by
                have hz21 : z 2 ≠ z 1 := hs_z012.ne_right.symm
                have hc3 : Collinear ℝ ({z 2, z 1, u} : Set EuclideanPlane) :=
                  hc.subset (by
                    rintro q (rfl | rfl | rfl)
                    exacts [Or.inl rfl, Or.inr ⟨0, rfl⟩, Or.inr ⟨1, rfl⟩])
                have h21_sub : ({z 2, z 1} : Set EuclideanPlane) ⊆ ℓ := by
                  rintro q (rfl | rfl); exacts [hz_mem_ℓ 2, hz_mem_ℓ 1]
                exact (affineSpan_le.mpr h21_sub)
                  (hc3.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hz21)
              have hp := (mem_openHalfPlane_iff_perpLin ha₀b₀).mp huKpos.2
              rw [(mem_affineSpan_pair_iff_perpLin ha₀b₀).mp hu_sp, mul_zero] at hp
              exact lt_irrefl 0 hp
            refine ⟨by simp, ![z 1, u, v], z 0, z 2, hchain_uv, rfl, hnc_z0, hnc_z2, ?_, ?_⟩
            · ext q; simp only [mem_inter_iff, mem_singleton_iff]
              refine ⟨fun ⟨hq1, hq2⟩ ↦ ?_, fun h ↦ ?_⟩
              · by_contra hqz1
                have hqℓ : q ∈ ℓ := ((AffineSubspace.convex _).segment_subset
                  (subset_affineSpan ℝ _ (by simp [a₀]))
                  (subset_affineSpan ℝ _ (by simp [b₀]))) hq1
                have hv_sp : v ∈ affineSpan ℝ ({z 1, q} : Set EuclideanPlane) := by
                  have hc_qv : Collinear ℝ ({z 1, q, v} : Set EuclideanPlane) :=
                    (collinear_affineSpan_pair (z 1) v).subset (by
                      rintro x (rfl | rfl | rfl)
                      exacts [subset_affineSpan ℝ _ (by simp),
                        ((AffineSubspace.convex _).segment_subset
                          (subset_affineSpan ℝ _ (by simp))
                          (subset_affineSpan ℝ _ (by simp))) hq2,
                        subset_affineSpan ℝ _ (by simp)])
                  exact hc_qv.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp)
                    (Ne.symm hqz1)
                have hvℓ : v ∈ ℓ := (affineSpan_le.mpr (by
                  rintro x (rfl | rfl); exacts [hz_mem_ℓ 1, hqℓ])) hv_sp
                have hp := (mem_openHalfPlane_iff_perpLin ha₀b₀).mp hvKpos.2
                rw [(mem_affineSpan_pair_iff_perpLin ha₀b₀).mp hvℓ, mul_zero] at hp
                exact lt_irrefl 0 hp
              · subst h
                exact ⟨hs_z012.wbtw.mem_segment, left_mem_segment ℝ (z 1) v⟩
            · rw [hK_decomp, hrg_z3, hKpos_uv, hKneg_emp]
              ext q; simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false,
                or_false, mem_range]
              constructor
              · rintro ((rfl | rfl | rfl) | (rfl | rfl))
                exacts [Or.inl rfl, Or.inr (Or.inr ⟨0, rfl⟩), Or.inr (Or.inl rfl),
                  Or.inr (Or.inr ⟨1, rfl⟩), Or.inr (Or.inr ⟨2, rfl⟩)]
              · rintro (rfl | rfl | ⟨i, rfl⟩)
                · exact Or.inl (Or.inl rfl)
                · exact Or.inl (Or.inr (Or.inr rfl))
                · fin_cases i
                  exacts [Or.inl (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
          · right; right; right; right; right
            exact sporadic_of_chain_three_kneg hnoB hmax_col hz_mem_K hs_z012
              huKpos.1 hvKpos.1 hs_z1uv
              ((mem_openHalfPlane_iff_perpLin ha₀b₀).mp huKpos.2)
              ((mem_openHalfPlane_iff_perpLin ha₀b₀).mp hvKpos.2) hKneg_emp
              (hK_decomp.trans (congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) hrg_z3 hKpos_uv) rfl))

/-- Every proper subset of `stdSporadic` is a subconfiguration of a diamond configuration. -/
private lemma isSubconfig_stdDiamond_of_ssubset_stdSporadic {S : Set EuclideanPlane}
    (hS : S ⊆ stdSporadic) (hne_sp : S ≠ stdSporadic) :
    ∃ p q : ℕ, (p, q) ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ)) ∧
      IsSubconfig S (stdDiamond p q) := by
  have hex_miss : ∃ x ∈ stdSporadic, x ∉ S := by
    by_contra hall; push Not at hall
    exact hne_sp (Subset.antisymm hS hall)
  obtain ⟨x, hx_sp, hx_notS⟩ := hex_miss
  have hS_sub : S ⊆ stdSporadic \ {x} := fun w hw ↦ ⟨hS hw, fun e ↦ hx_notS (e ▸ hw)⟩
  -- Use `ConfigAut stdSporadic ≃* Multiplicative (ZMod 3)` to reduce `x` to `(0,0)` or `(1,2)`
  have hmem_sdiff_equiv (g : ConfigAut stdSporadic) (y : stdSporadic) :
      ConfigEquiv (stdSporadic \ {y.1}) (stdSporadic \ {(g y).1}) :=
    ConfigEquiv.remove_point g y
  -- Check the two orbit representatives `(0, 0)` and `(1, 2)`
  have h_outer : IsDiamondConfig 0 2 (stdSporadic \ {planePt 0 0}) := by
    rw [isDiamondConfig_iff]; refine ⟨planePt 4 1, ?_⟩
    rw [isDiamondConfigWithCenter_iff]
    let z3 : Fin 3 → EuclideanPlane := ![planePt 4 1, planePt 2 4, planePt 0 7]
    have hz3 : IsStrictCollinearChain z3 := by
      rw [isStrictCollinearChain_iff]
      refine ⟨planePt 4 1, planePt (-2) 3, (![0, 1, 2] : Fin 3 → ℝ),
        fun h ↦ by have := congrArg (· 1) h; simp at this,
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
        fun i ↦ by
          fin_cases i
          exacts [by simp [z3],
            PiLp.ext fun k ↦ by fin_cases k <;> simp [z3] <;> norm_num,
            PiLp.ext fun k ↦ by fin_cases k <;> simp [z3] <;> norm_num]⟩
    have hnc70 : ¬ Collinear ℝ (insert (planePt 7 0) (range z3)) :=
      fun hc ↦ not_collinear_of_det_ne_zero (a := planePt 4 1) (b := planePt 0 7)
        (c := planePt 7 0) (by simp; norm_num)
        (hc.subset (by
          rintro q (rfl | rfl | rfl); exacts [Or.inr ⟨0, rfl⟩, Or.inr ⟨2, rfl⟩, Or.inl rfl]))
    have hnc12 : ¬ Collinear ℝ (insert (planePt 1 2) (range z3)) :=
      fun hc ↦ not_collinear_of_det_ne_zero (a := planePt 4 1) (b := planePt 0 7)
        (c := planePt 1 2) (by simp; norm_num)
        (hc.subset (by
          rintro q (rfl | rfl | rfl); exacts [Or.inr ⟨0, rfl⟩, Or.inr ⟨2, rfl⟩, Or.inl rfl]))
    refine ⟨by simp, z3, planePt 7 0, planePt 1 2, hz3, rfl, hnc70, hnc12, ?_, ?_⟩
    · ext w; simp only [mem_inter_iff, segment_eq_image, mem_image, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨⟨t, _, rfl⟩, ⟨s, _, hws⟩⟩
        have hz3_0 : z3 ⟨0, by omega⟩ = planePt 4 1 := rfl
        have hz3_2 : z3 ⟨0 + 2, by omega⟩ = planePt 0 7 := rfl
        rw [hz3_0, hz3_2] at hws
        have h0 := congrArg (· 0) hws; have h1 := congrArg (· 1) hws
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          planePt_apply_zero, planePt_apply_one] at h0 h1
        have ht : t = 1 / 2 := by linarith
        exact PiLp.ext fun k ↦ by fin_cases k <;> simp [ht]; norm_num
      · rintro rfl
        exact ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩,
          PiLp.ext fun k ↦ by fin_cases k <;> simp; norm_num⟩,
          ⟨0, ⟨by norm_num, by norm_num⟩, by simp [z3]⟩⟩
    · rw [stdSporadic_def]
      ext w; simp only [z3, mem_sdiff, mem_insert_iff, mem_singleton_iff, mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hne0⟩
        exacts [absurd rfl hne0, Or.inl rfl, Or.inr (Or.inr ⟨2, rfl⟩),
          Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨0, rfl⟩), Or.inr (Or.inr ⟨1, rfl⟩)]
      · rintro (rfl | rfl | ⟨i, rfl⟩)
        exacts [⟨by simp, by simp [planePt_ext_iff]⟩, ⟨by simp, by simp [planePt_ext_iff]⟩,
          by fin_cases i <;> exact ⟨by simp, by simp [planePt_ext_iff]⟩]
  have h_inner : IsSubdiamondConfig 0 3 (stdSporadic \ {planePt 1 2}) := by
    rw [isSubdiamondConfig_iff]
    let c₀ := planePt (14 / 3) 0
    let z4 : Fin 4 → EuclideanPlane := ![c₀, planePt 4 1, planePt 2 4, planePt 0 7]
    let D4 : Set EuclideanPlane := insert (planePt 0 0) (insert (planePt 7 0) (range z4))
    refine ⟨D4, c₀, ?_, ?_⟩
    · rw [isDiamondConfigWithCenter_iff]
      have hz4 : IsStrictCollinearChain z4 := by
        rw [isStrictCollinearChain_iff]
        refine ⟨c₀, planePt (-2 / 3) 1, (![0, 1, 4, 7] : Fin 4 → ℝ),
          fun h ↦ by have := congrArg (· 1) h; simp at this,
          fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num,
          fun i ↦ by
            fin_cases i
            exacts [by simp [z4, c₀],
              PiLp.ext fun k ↦ by fin_cases k <;> simp [z4, c₀]; norm_num,
              PiLp.ext fun k ↦ by fin_cases k <;> simp [z4, c₀]; norm_num,
              PiLp.ext fun k ↦ by fin_cases k <;> simp [z4, c₀]; norm_num]⟩
      have hnc00 : ¬ Collinear ℝ (insert (planePt 0 0) (range z4)) :=
        fun hc ↦ not_collinear_of_det_ne_zero (a := c₀) (b := planePt 0 7)
          (c := planePt 0 0) (by simp [c₀])
          (hc.subset (by
            rintro q (rfl | rfl | rfl); exacts [Or.inr ⟨0, rfl⟩, Or.inr ⟨3, rfl⟩, Or.inl rfl]))
      have hnc70 : ¬ Collinear ℝ (insert (planePt 7 0) (range z4)) :=
        fun hc ↦ not_collinear_of_det_ne_zero (a := c₀) (b := planePt 0 7)
          (c := planePt 7 0) (by simp [c₀]; norm_num)
          (hc.subset (by
            rintro q (rfl | rfl | rfl); exacts [Or.inr ⟨0, rfl⟩, Or.inr ⟨3, rfl⟩, Or.inl rfl]))
      refine ⟨by simp, z4, planePt 0 0, planePt 7 0, hz4, rfl, hnc00, hnc70, ?_, rfl⟩
      ext w; simp only [mem_inter_iff, segment_eq_image, mem_image, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨⟨t, _, rfl⟩, ⟨s, _, hws⟩⟩
        have hz4_0 : z4 ⟨0, by omega⟩ = c₀ := rfl
        have hz4_3 : z4 ⟨0 + 3, by omega⟩ = planePt 0 7 := rfl
        rw [hz4_0, hz4_3] at hws
        have h1 := congrArg (· 1) hws
        simp only [c₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_apply_one] at h1
        have hs0 : s = 0 := by linarith
        rw [← hws, hs0]; simp
      · rintro rfl
        exact ⟨⟨2 / 3, ⟨by norm_num, by norm_num⟩,
          PiLp.ext fun k ↦ by fin_cases k <;> simp [c₀]; norm_num⟩,
          ⟨0, ⟨by norm_num, by norm_num⟩, by simp [z4]⟩⟩
    · rw [stdSporadic_def]
      ext w; simp only [D4, z4, mem_sdiff, mem_insert_iff, mem_singleton_iff, mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hne12⟩
        exacts [⟨Or.inl rfl, by simp [c₀, planePt_ext_iff]; norm_num⟩,
          ⟨Or.inr (Or.inl rfl), by simp [c₀, planePt_ext_iff]; norm_num⟩,
          ⟨Or.inr (Or.inr ⟨3, rfl⟩), by simp [c₀, planePt_ext_iff]⟩,
          absurd rfl hne12,
          ⟨Or.inr (Or.inr ⟨1, rfl⟩), by simp [c₀, planePt_ext_iff]⟩,
          ⟨Or.inr (Or.inr ⟨2, rfl⟩), by simp [c₀, planePt_ext_iff]⟩]
      · rintro ⟨rfl | rfl | ⟨i, rfl⟩, hnec₀⟩
        · exact ⟨by simp, by simp [planePt_ext_iff]⟩
        · exact ⟨by simp, by simp [planePt_ext_iff]⟩
        · fin_cases i
          exacts [absurd rfl hnec₀, ⟨by simp, by simp [planePt_ext_iff]⟩,
            ⟨by simp, by simp [planePt_ext_iff]⟩, ⟨by simp, by simp [planePt_ext_iff]⟩]
  -- Dispatch the 6 cases of `x ∈ stdSporadic` via `stdSporadic_aut_equiv`
  have hsub_S : IsSubconfig S (stdSporadic \ {x}) :=
    isSubconfig_iff.mpr ⟨S, hS_sub, ConfigEquiv.refl S⟩
  -- Build the rotation `rot : ConfigAut stdSporadic` via `(x, y) ↦ (7 - x - y, x)`
  let rotLin : EuclideanPlane ≃ₗ[ℝ] EuclideanPlane :=
    { toFun := fun p ↦ planePt (-p 0 - p 1) (p 0)
      map_add' := fun p q ↦ PiLp.ext fun k ↦ by fin_cases k <;> simp; ring
      map_smul' := fun r p ↦ PiLp.ext fun k ↦ by fin_cases k <;> simp; ring
      invFun := fun q ↦ planePt (q 1) (-q 0 - q 1)
      left_inv := fun p ↦ PiLp.ext fun k ↦ by fin_cases k <;> simp
      right_inv := fun q ↦ PiLp.ext fun k ↦ by fin_cases k <;> simp; ring }
  let rotAff : EuclideanPlane ≃ᵃ[ℝ] EuclideanPlane :=
    rotLin.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (planePt 7 0))
  have hrot_p (x y x' y' : ℝ) (hx : -x - y + 7 = x') (hy : x = y') :
      rotAff (planePt x y) = planePt x' y' :=
    PiLp.ext fun k ↦ by fin_cases k <;> simp [rotAff, rotLin] <;> linarith
  have hrot_img : rotAff '' stdSporadic = stdSporadic := by
    rw [stdSporadic_def]; ext p
    simp only [mem_image, mem_insert_iff, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
      exacts [Or.inr (Or.inl (hrot_p 0 0 7 0 (by norm_num) rfl)),
        Or.inr (Or.inr (Or.inl (hrot_p 7 0 0 7 (by norm_num) rfl))),
        Or.inl (hrot_p 0 7 0 0 (by norm_num) rfl),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hrot_p 1 2 4 1 (by norm_num) rfl))))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hrot_p 4 1 2 4 (by norm_num) rfl))))),
        Or.inr (Or.inr (Or.inr (Or.inl (hrot_p 2 4 1 2 (by norm_num) rfl))))]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨planePt 0 7, by simp, hrot_p 0 7 0 0 (by norm_num) rfl⟩,
        ⟨planePt 0 0, by simp, hrot_p 0 0 7 0 (by norm_num) rfl⟩,
        ⟨planePt 7 0, by simp, hrot_p 7 0 0 7 (by norm_num) rfl⟩,
        ⟨planePt 2 4, by simp, hrot_p 2 4 1 2 (by norm_num) rfl⟩,
        ⟨planePt 1 2, by simp, hrot_p 1 2 4 1 (by norm_num) rfl⟩,
        ⟨planePt 4 1, by simp, hrot_p 4 1 2 4 (by norm_num) rfl⟩]
  let rot : ConfigAut stdSporadic := affineEquivConfigIso rotAff hrot_img
  have hx_cases : x = planePt 0 0 ∨ x = planePt 7 0 ∨ x = planePt 0 7 ∨
      x = planePt 1 2 ∨ x = planePt 4 1 ∨ x = planePt 2 4 := by
    rw [stdSporadic_def] at hx_sp; simpa using hx_sp
  have hsub_03 : stdSubdiamond 0 3 ⊆ stdDiamond 0 3 := fun _ h ↦ (mem_stdSubdiamond_iff.mp h).1
  rcases hx_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 2, by simp, hsub_S.trans (isSubconfig_iff.mpr
      ⟨stdDiamond 0 2, Subset.rfl, h_outer.configEquiv_stdDiamond⟩)⟩
  · have hg : (rot * rot) ⟨planePt 7 0, hx_sp⟩ = ⟨planePt 0 0, by rw [stdSporadic_def]; simp⟩ :=
      Subtype.ext (PiLp.ext fun k ↦ by fin_cases k <;> simp [rot, rotAff, rotLin])
    have heq := hmem_sdiff_equiv (rot * rot) ⟨planePt 7 0, hx_sp⟩; rw [hg] at heq
    exact ⟨0, 2, by simp, hsub_S.trans (isSubconfig_iff.mpr
      ⟨stdDiamond 0 2, Subset.rfl, heq.trans h_outer.configEquiv_stdDiamond⟩)⟩
  · have hg : rot ⟨planePt 0 7, hx_sp⟩ = ⟨planePt 0 0, by rw [stdSporadic_def]; simp⟩ :=
      Subtype.ext (PiLp.ext fun k ↦ by fin_cases k <;> simp [rot, rotAff, rotLin])
    have heq := hmem_sdiff_equiv rot ⟨planePt 0 7, hx_sp⟩; rw [hg] at heq
    exact ⟨0, 2, by simp, hsub_S.trans (isSubconfig_iff.mpr
      ⟨stdDiamond 0 2, Subset.rfl, heq.trans h_outer.configEquiv_stdDiamond⟩)⟩
  · exact ⟨0, 3, by simp, hsub_S.trans (isSubconfig_iff.mpr
      ⟨stdSubdiamond 0 3, hsub_03, h_inner.configEquiv_stdSubdiamond⟩)⟩
  · have hg : (rot * rot) ⟨planePt 4 1, hx_sp⟩ = ⟨planePt 1 2, by rw [stdSporadic_def]; simp⟩ :=
      Subtype.ext (PiLp.ext fun k ↦ by fin_cases k <;> simp [rot, rotAff, rotLin] <;> norm_num)
    have heq := hmem_sdiff_equiv (rot * rot) ⟨planePt 4 1, hx_sp⟩; rw [hg] at heq
    exact ⟨0, 3, by simp, hsub_S.trans (isSubconfig_iff.mpr
      ⟨stdSubdiamond 0 3, hsub_03, heq.trans h_inner.configEquiv_stdSubdiamond⟩)⟩
  · have hg : rot ⟨planePt 2 4, hx_sp⟩ = ⟨planePt 1 2, by rw [stdSporadic_def]; simp⟩ :=
      Subtype.ext (PiLp.ext fun k ↦ by fin_cases k <;> simp [rot, rotAff, rotLin]; norm_num)
    have heq := hmem_sdiff_equiv rot ⟨planePt 2 4, hx_sp⟩; rw [hg] at heq
    exact ⟨0, 3, by simp, hsub_S.trans (isSubconfig_iff.mpr
      ⟨stdSubdiamond 0 3, hsub_03, heq.trans h_inner.configEquiv_stdSubdiamond⟩)⟩

/-- Main planar classification theorem: for any planar set $X \subseteq \mathbb{R}^2$, the convex
hull lattice $\mathscr{K}^2(X)$ is finite if and only if $X$ is a subconfiguration of a diamond
configuration $D_{p,q}$ or $X$ is a sporadic configuration $S_6$. -/
theorem finite_chLattice_planar_iff {X : Set EuclideanPlane} :
    (chLattice X : Set (ConvexLattice EuclideanPlane)).Finite ↔
      (∃ p q : ℕ, (p, q) ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ)) ∧
        IsSubconfig X (stdDiamond p q)) ∨
      IsSporadicConfig X := by
  constructor
  · intro hfin
    let K := configCompletion X
    have hK_comp : IsCompleteConfig K := isCompleteConfig_configCompletion X
    have hK_fin : (chLattice K : Set (ConvexLattice EuclideanPlane)).Finite := by
      rwa [chLattice_configCompletion]
    have hsub_XK : IsSubconfig X K :=
      isSubconfig_iff.mpr ⟨X, subset_configCompletion X, ConfigEquiv.refl X⟩
    rcases complete_planar_classification hK_comp hK_fin with
      hK_emp | ⟨n, hn⟩ | ⟨n, hn⟩ | ⟨q, hq⟩ | ⟨p, q, hpq⟩ | hsp
    · refine Or.inl ⟨1, 1, by simp, ?_⟩
      have hX_emp : X = ∅ := eq_empty_of_subset (hK_emp ▸ subset_configCompletion X) rfl
      rw [hX_emp]
      exact isSubconfig_iff.mpr ⟨∅, empty_subset _, ConfigEquiv.refl ∅⟩
    · obtain ⟨p, q, hpq_v, hsubD⟩ := exists_diamond_of_isLinearConfig hn
      exact Or.inl ⟨p, q, hpq_v, hsub_XK.trans hsubD⟩
    · obtain ⟨p, q, hpq_v, hsubD⟩ := exists_diamond_of_isTriangularConfig hn
      exact Or.inl ⟨p, q, hpq_v, hsub_XK.trans hsubD⟩
    · obtain ⟨p', q', hpq_v, hsubD⟩ := exists_diamond_of_isSubdiamondConfig hq
      exact Or.inl ⟨p', q', hpq_v, hsub_XK.trans hsubD⟩
    · have hpq_v : (p, q) ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ)) := by
        rw [isDiamondConfig_iff] at hpq
        exact (isDiamondConfigWithCenter_iff.mp hpq.choose_spec).1
      exact Or.inl ⟨p, q, hpq_v, hsub_XK.trans (isSubconfig_iff.mpr
        ⟨stdDiamond p q, Subset.rfl, hpq.configEquiv_stdDiamond⟩)⟩
    · obtain ⟨φ⟩ := configEquiv_def.mp hsp.configEquiv_stdSporadic
      let U : Set K := Subtype.val ⁻¹' X
      let S : Set EuclideanPlane := Subtype.val '' (φ '' U)
      have hS_sub : S ⊆ stdSporadic := Subtype.coe_image_subset _ _
      have hXS : ConfigEquiv X S := by
        rw [configEquiv_def]
        refine ⟨φ.restrict (subset_configCompletion X) hS_sub fun z ↦ ?_⟩
        simp only [S, U, mem_image, mem_preimage]
        exact ⟨fun hz ↦ ⟨φ z, ⟨z, hz, rfl⟩, rfl⟩,
          fun ⟨_, ⟨z', hz', hy⟩, hval⟩ ↦
            EquivLike.injective φ (hy.trans (Subtype.ext hval)) ▸ hz'⟩
      by_cases hS_eq : S = stdSporadic
      · exact Or.inr (hXS.symm.isSporadicConfig (hS_eq.symm ▸ isSporadicConfig_stdSporadic))
      · obtain ⟨p, q, hpq_v, hsubD⟩ := isSubconfig_stdDiamond_of_ssubset_stdSporadic hS_sub hS_eq
        exact Or.inl ⟨p, q, hpq_v, (isSubconfig_iff.mpr ⟨S, Subset.rfl, hXS⟩).trans hsubD⟩
  · rintro (⟨p, q, _, hsub⟩ | hsp)
    exacts [isSubconfig_stdDiamond_finite_chLattice hsub, hsp.finite_chLattice]

/-- Five-family planar classification for nonempty point configurations: $\mathscr{K}^2(X)$ is
finite if and only if $X$ belongs to $L_n$, $T_n$, $D_{p,q}$, $I_{p,q}$, or $S_6$. -/
theorem finite_chLattice_planar_nonempty_iff {X : Set EuclideanPlane} (hX : X.Nonempty) :
    (chLattice X : Set (ConvexLattice EuclideanPlane)).Finite ↔
      (∃ n, IsLinearConfig n X) ∨ (∃ n, IsTriangularConfig n X) ∨
        (∃ p q, IsDiamondConfig p q X) ∨ (∃ p q, IsSubdiamondConfig p q X) ∨
        IsSporadicConfig X := by
  rw [finite_chLattice_planar_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨p, q, hpq_v, hsub⟩ | hsp)
    · rcases subconfig_of_diamond_classification (isDiamondConfig_stdDiamond hpq_v) hX hsub with
        ⟨n, hn⟩ | ⟨n, hn⟩ | ⟨p', q', hpq'⟩ | ⟨p', q', hpq'⟩
      exacts [Or.inl ⟨n, hn⟩, Or.inr (Or.inl ⟨n, hn⟩),
        Or.inr (Or.inr (Or.inr (Or.inl ⟨p', q', hpq'⟩))),
        Or.inr (Or.inr (Or.inl ⟨p', q', hpq'⟩))]
    · exact Or.inr (Or.inr (Or.inr (Or.inr hsp)))
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩ | ⟨p, q, hpq⟩ | ⟨p, q, hpq⟩ | hsp)
    exacts [Or.inl (exists_diamond_of_isLinearConfig hn),
      Or.inl (exists_diamond_of_isTriangularConfig hn),
      Or.inl ⟨p, q, (isDiamondConfigWithCenter_iff.mp (isDiamondConfig_iff.mp hpq).choose_spec).1,
        isSubconfig_iff.mpr ⟨stdDiamond p q, Subset.rfl, hpq.configEquiv_stdDiamond⟩⟩,
      Or.inl (exists_diamond_of_isSubdiamondConfig hpq), Or.inr hsp]

/-- Unconditional five-family planar classification (including `X = ∅`). -/
theorem finite_chLattice_planar_classes_iff {X : Set EuclideanPlane} :
    (chLattice X : Set (ConvexLattice EuclideanPlane)).Finite ↔
      X = ∅ ∨ (∃ n, IsLinearConfig n X) ∨ (∃ n, IsTriangularConfig n X) ∨
        (∃ p q, IsDiamondConfig p q X) ∨ (∃ p q, IsSubdiamondConfig p q X) ∨
        IsSporadicConfig X := by
  by_cases hX : X.Nonempty
  · rw [finite_chLattice_planar_nonempty_iff hX]
    exact ⟨Or.inr, fun h ↦ h.resolve_left (Set.nonempty_iff_ne_empty.mp hX)⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hX]
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ finite_chLattice_planar_iff.mpr
      (Or.inl ⟨1, 1, by simp, isSubconfig_iff.mpr ⟨∅, empty_subset _, ConfigEquiv.refl ∅⟩⟩)⟩

end MainClassification

end Papers.arxiv_2407_17210
