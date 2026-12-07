module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan M. Fraser, "On variants of the
   Furstenberg set problem", arXiv:2409.03678v2, https://arxiv.org/abs/2409.03678v2, DOI:
   https://doi.org/10.1090/proc/17521. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03678.Defs

/-!
# Packing-Dimension Lower Bounds for Furstenberg Sets (`arXiv:2409.03678v2`, Section 4)

Formalizes Lemma 4.1 and Theorem 1.3
of Jonathan M. Fraser, *On variants of the Furstenberg set problem* (`arXiv:2409.03678v2`),
establishing the sharp packing-dimension lower bound $\dim_{\mathrm{P}}(X) \ge \max\{s, t / 2\}$
for sets $X \subseteq \mathbb{R}^d$ meeting a nonempty line collection $\mathcal{L}$ of packing
dimension $t$ in intersections of packing dimension at least $s > 0$.

## Main declarations

- `Papers.arxiv_2409_03678.upperBoxDim_ge_half_of_packingDim_lines_ge_two_pts`:
  Lemma 4.1, lower bounding $\overline{\dim}_{\mathrm{B}}(X)$
  by $t / 2$ when $X$ is bounded and every line in $\mathcal{L}$ meets $X$ in at least two points.
- `Papers.arxiv_2409_03678.packingDim_ge_max_of_line_cover`:
  Theorem 1.3, lower bounding $\dim_{\mathrm{P}}(X)$ by
  $\max\{s, t / 2\}$ for arbitrary subsets $X \subseteq \mathbb{R}^d$.

## Source correspondence

- `main.tex`: Section 4, Lemma 4.1
  and Theorem 1.3. Strictly generalizes Lemma 4.1 and Theorem 1.3 by
  dropping redundant `d ≥ 2`, `s ≤ 1`, and `0 ≤ t ≤ 2(d - 1)` hypotheses while making the tacit
  nonemptiness of `Lset` explicit in Theorem 1.3.

## Formalization notes

None.
-/

public section

open Bornology Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_03678

open EuclideanGeometry

noncomputable section

section Helpers

private lemma exists_radius_nonneg_subset_closedBall {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_bdd : Bornology.IsBounded X) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ X, ‖x‖ ≤ R := by
  obtain ⟨R₀, hR₀⟩ := hX_bdd.subset_closedBall 0
  refine ⟨max R₀ 0, le_max_right R₀ 0, fun x hx ↦ ?_⟩
  have hmem := Metric.mem_closedBall.mp (hR₀ hx)
  rw [dist_zero_right] at hmem
  exact hmem.trans (le_max_left R₀ 0)

private lemma totallyBounded_lineSet_of_isBounded_inter {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_bdd : Bornology.IsBounded X)
    {Lset : Set (AffineGrassmannian d 1)}
    (hinter : ∀ L ∈ Lset, ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ X).Nonempty) :
    TotallyBounded Lset := by
  obtain ⟨R, _, hR⟩ := exists_radius_nonneg_subset_closedBall hX_bdd
  have hL_bdd : Bornology.IsBounded Lset := by
    refine Metric.isBounded_iff.mpr ⟨2 + 2 * R, fun L₁ hL₁ L₂ hL₂ ↦ ?_⟩
    obtain ⟨x₁, hx₁L, hx₁X⟩ := hinter L₁ hL₁
    obtain ⟨x₂, hx₂L, hx₂X⟩ := hinter L₂ hL₂
    have hb₁ : ‖L₁.basePoint‖ ≤ R := by
      rw [AffineGrassmannian.basePoint_eq_starProjection_of_mem hx₁L]
      exact (L₁.directionᗮ.norm_starProjection_apply_le x₁).trans (hR x₁ hx₁X)
    have hb₂ : ‖L₂.basePoint‖ ≤ R := by
      rw [AffineGrassmannian.basePoint_eq_starProjection_of_mem hx₂L]
      exact (L₂.directionᗮ.norm_starProjection_apply_le x₂).trans (hR x₂ hx₂X)
    rw [AffineGrassmannian.dist_eq]
    have hdir : ‖L₁.directionProj - L₂.directionProj‖ ≤ 2 := by
      have h1 : ‖L₁.directionProj‖ ≤ 1 := by
        rw [AffineGrassmannian.directionProj_def]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          rw [one_mul]; exact L₁.direction.norm_starProjection_apply_le v
      have h2 : ‖L₂.directionProj‖ ≤ 1 := by
        rw [AffineGrassmannian.directionProj_def]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          rw [one_mul]; exact L₂.direction.norm_starProjection_apply_le v
      exact (norm_sub_le _ _).trans (by linarith)
    have hbase : ‖L₁.basePoint - L₂.basePoint‖ ≤ 2 * R :=
      (norm_sub_le _ _).trans (by linarith)
    linarith
  rcases Lset.eq_empty_or_nonempty with rfl | ⟨L₀, _⟩
  · exact totallyBounded_empty
  · obtain ⟨C, hC⟩ := hL_bdd.subset_closedBall L₀
    exact (isCompact_closedBall L₀ C).totallyBounded.subset hC

private lemma exists_separated_points_of_pair_separated_lines {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {R r : ℝ} (hR0 : 0 ≤ R)
    (hXR : ∀ x ∈ X, ‖x‖ ≤ R) (hr0 : 0 < r)
    {L_sub : Set (AffineGrassmannian d 1)}
    (hpair : ∀ L ∈ L_sub, ∃ x ∈ (L : Set (EuclideanSpace ℝ (Fin d))) ∩ X,
      ∃ y ∈ (L : Set (EuclideanSpace ℝ (Fin d))) ∩ X, r ≤ dist x y)
    {e : ℝ} {δ : ℝ≥0} (hδ0 : 0 < δ)
    {S : Finset (AffineGrassmannian d 1)} (hSL : (S : Set (AffineGrassmannian d 1)) ⊆ L_sub)
    (hS_sep : Metric.IsSeparated (δ : ℝ≥0∞) (S : Set (AffineGrassmannian d 1)))
    (hS_ne : S.Nonempty) :
    let C₀ : ℝ := 1 + 4 * (1 + R) / r
    let δ' : ℝ≥0 := δ / Real.toNNReal (8 * C₀)
    ∃ T : Finset (EuclideanSpace ℝ (Fin d)),
      (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ X ∧
      Metric.IsSeparated ((2 * δ' : ℝ≥0) : ℝ≥0∞) (T : Set (EuclideanSpace ℝ (Fin d))) ∧
      min ((δ : ℝ) ^ (-e)) ((S.card : ℝ) * (δ : ℝ) ^ e) ≤ (T.card : ℝ) := by
  classical
  intro C₀ δ'
  have hC₀_ge1 : 1 ≤ C₀ := by
    have h4 : 0 ≤ 4 * (1 + R) / r := by positivity
    dsimp [C₀]; linarith
  have h8C₀_pos : 0 < 8 * C₀ := by linarith
  let r₁ : ℝ≥0 := 2 * δ'
  have hr₁_coe : (r₁ : ℝ) = (δ : ℝ) / (4 * C₀) := by
    have h8 : (Real.toNNReal (8 * C₀) : ℝ) = 8 * C₀ := Real.coe_toNNReal _ h8C₀_pos.le
    have hδ' : (δ' : ℝ) = (δ : ℝ) / (8 * C₀) := by
      dsimp only [δ']; rw [NNReal.coe_div, h8]
    rw [show (r₁ : ℝ) = 2 * (δ' : ℝ) by simp [r₁], hδ']; ring
  choose x hx_mem y hy_mem hxy_dist using fun L : {L : AffineGrassmannian d 1 // L ∈ S} ↦
    hpair L.1 (hSL L.2)
  let xMap : AffineGrassmannian d 1 → EuclideanSpace ℝ (Fin d) := fun L ↦
    if hL : L ∈ S then x ⟨L, hL⟩ else 0
  let yMap : AffineGrassmannian d 1 → EuclideanSpace ℝ (Fin d) := fun L ↦
    if hL : L ∈ S then y ⟨L, hL⟩ else 0
  have hxMap_L : ∀ L ∈ S, xMap L ∈ L := fun L hL ↦ by
    simpa [xMap, hL] using (hx_mem ⟨L, hL⟩).1
  have hxMap_X : ∀ L ∈ S, xMap L ∈ X := fun L hL ↦ by
    simpa [xMap, hL] using (hx_mem ⟨L, hL⟩).2
  have hyMap_L : ∀ L ∈ S, yMap L ∈ L := fun L hL ↦ by
    simpa [yMap, hL] using (hy_mem ⟨L, hL⟩).1
  have hyMap_X : ∀ L ∈ S, yMap L ∈ X := fun L hL ↦ by
    simpa [yMap, hL] using (hy_mem ⟨L, hL⟩).2
  have hxy_sep : ∀ L ∈ S, r ≤ ‖yMap L - xMap L‖ := fun L hL ↦ by
    rw [← dist_eq_norm, dist_comm]
    simpa [xMap, yMap, hL] using hxy_dist ⟨L, hL⟩
  let Xpts : Finset (EuclideanSpace ℝ (Fin d)) := S.image xMap
  have hXpts_sub : (Xpts : Set (EuclideanSpace ℝ (Fin d))) ⊆ X := by
    rintro _ hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    rcases hx with ⟨L, hL, rfl⟩
    exact hxMap_X L hL
  have hpack_ne : Metric.packingNumber r₁ (Xpts : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
    have hle : Metric.packingNumber r₁ (Xpts : Set (EuclideanSpace ℝ (Fin d))) ≤
        (Xpts.card : ℕ∞) := by
      refine iSup₂_le fun P hP ↦ iSup_le fun _ ↦ ?_
      exact (Set.encard_le_encard hP).trans_eq (Set.encard_coe_eq_coe_finsetCard Xpts)
    exact (hle.trans_lt (ENat.natCast_lt_top _)).ne
  have hcov_ne : Metric.coveringNumber r₁ (Xpts : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ :=
    ne_top_of_le_ne_top hpack_ne (Metric.coveringNumber_le_packingNumber r₁ _)
  let covN : ℕ := (Metric.coveringNumber r₁ (Xpts : Set (EuclideanSpace ℝ (Fin d)))).toNat
  have hcovN_eq :
      (covN : ℕ∞) = Metric.coveringNumber r₁ (Xpts : Set (EuclideanSpace ℝ (Fin d))) :=
    ENat.natCast_toNat hcov_ne
  rcases le_or_gt ((δ : ℝ) ^ (-e)) (covN : ℝ) with hcov_ge | hcov_lt
  · obtain ⟨P, hPX, hP_fin, hP_sep, hP_card⟩ := Metric.exists_set_encard_eq_packingNumber hpack_ne
    let T : Finset (EuclideanSpace ℝ (Fin d)) := hP_fin.toFinset
    have hT_coe : (T : Set (EuclideanSpace ℝ (Fin d))) = P := hP_fin.coe_toFinset
    have hcov_le_T : covN ≤ T.card := by
      rw [← Nat.cast_le (α := ℕ∞), hcovN_eq, ← Set.encard_coe_eq_coe_finsetCard T, hT_coe, hP_card]
      exact Metric.coveringNumber_le_packingNumber r₁ _
    have hcard_ge : (δ : ℝ) ^ (-e) ≤ (T.card : ℝ) :=
      hcov_ge.trans (by exact_mod_cast hcov_le_T)
    exact ⟨T, hT_coe ▸ hPX.trans hXpts_sub, hT_coe ▸ hP_sep, (min_le_left _ _).trans hcard_ge⟩
  · obtain ⟨D, _, hD_fin, hD_cov, hD_card⟩ := Metric.exists_set_encard_eq_coveringNumber hcov_ne
    let G : Finset (EuclideanSpace ℝ (Fin d)) := hD_fin.toFinset
    have hG_coe : (G : Set (EuclideanSpace ℝ (Fin d))) = D := hD_fin.coe_toFinset
    have hG_card_eq : G.card = covN := by
      rw [← Nat.cast_inj (R := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard G, hG_coe, hD_card, hcovN_eq]
    have hG_cov : ∀ L ∈ S, ∃ d₀ ∈ G, xMap L ∈ Metric.closedBall d₀ (r₁ : ℝ) := by
      intro L hL
      rw [Metric.isCover_iff_subset_iUnion_closedBall] at hD_cov
      have hmem := hD_cov (Finset.mem_coe.mpr (Finset.mem_image_of_mem xMap hL))
      simpa only [Set.mem_iUnion₂, exists_prop, ← hG_coe, Finset.mem_coe] using hmem
    obtain ⟨d₀, _, S₀, hS₀S, hS₀_cov, hS₀_card⟩ :=
      exists_mem_cover_subset_card_ge hS_ne (G := G)
        (cov := fun d₀ ↦ Metric.closedBall d₀ (r₁ : ℝ)) (φ := xMap) hG_cov
    have hsep_y : ∀ L₁ ∈ S₀, ∀ L₂ ∈ S₀, L₁ ≠ L₂ →
        (δ : ℝ) / (2 * C₀) < dist (yMap L₁) (yMap L₂) := by
      intro L₁ hL₁ L₂ hL₂ hne
      have hx₁₂ : dist (xMap L₁) (xMap L₂) ≤ (δ : ℝ) / (2 * C₀) := by
        have hd₁ : dist (xMap L₁) d₀ ≤ r₁ := Metric.mem_closedBall.mp (hS₀_cov L₁ hL₁)
        have hd₂ : dist d₀ (xMap L₂) ≤ r₁ := by
          rw [dist_comm]; exact Metric.mem_closedBall.mp (hS₀_cov L₂ hL₂)
        exact ((dist_triangle _ d₀ _).trans (add_le_add hd₁ hd₂)).trans_eq
          (by rw [hr₁_coe]; ring)
      have hdist_L : (δ : ℝ) < dist L₁ L₂ := by
        have hsep := hS_sep (hS₀S hL₁) (hS₀S hL₂) hne
        change (δ : ℝ≥0∞) < edist L₁ L₂ at hsep
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hsep
        by_contra! hle
        exact hsep.not_ge (ENNReal.ofReal_le_ofReal hle)
      have hL_le := AffineGrassmannian.dist_le_of_mem_mem_of_sep
        (hxMap_L L₁ (hS₀S hL₁)) (hyMap_L L₁ (hS₀S hL₁))
        (hxMap_L L₂ (hS₀S hL₂)) (hyMap_L L₂ (hS₀S hL₂))
        hr0 (hxy_sep L₁ (hS₀S hL₁)) (hxy_sep L₂ (hS₀S hL₂))
      have hcoef_le : 1 + 4 * (1 + ‖xMap L₂‖) / r ≤ C₀ := by
        have hx₂R : ‖xMap L₂‖ ≤ R := hXR _ (hxMap_X L₂ (hS₀S hL₂))
        dsimp [C₀]; gcongr
      have hcomb : (δ : ℝ) < C₀ * (dist (xMap L₁) (xMap L₂) + dist (yMap L₁) (yMap L₂)) := by
        have h1 := hdist_L.trans_le hL_le
        have h2 : (1 + 4 * (1 + ‖xMap L₂‖) / r) * (‖xMap L₁ - xMap L₂‖ + ‖yMap L₁ - yMap L₂‖) ≤
            C₀ * (‖xMap L₁ - xMap L₂‖ + ‖yMap L₁ - yMap L₂‖) :=
          mul_le_mul_of_nonneg_right hcoef_le (by positivity)
        rw [← dist_eq_norm, ← dist_eq_norm] at h2
        exact h1.trans_le h2
      have hdiv : (δ : ℝ) / C₀ < dist (xMap L₁) (xMap L₂) + dist (yMap L₁) (yMap L₂) :=
        (div_lt_iff₀' (by linarith)).mpr hcomb
      have hhalf : (δ : ℝ) / (2 * C₀) = (δ : ℝ) / C₀ - (δ : ℝ) / (2 * C₀) := by ring
      linarith
    have hy_inj : Set.InjOn yMap (S₀ : Set (AffineGrassmannian d 1)) := by
      intro L₁ hL₁ L₂ hL₂ heq
      by_contra hne
      have hgt := hsep_y L₁ hL₁ L₂ hL₂ hne
      rw [heq, dist_self] at hgt
      have hpos : 0 < (δ : ℝ) / (2 * C₀) := div_pos (NNReal.coe_pos.mpr hδ0) (by linarith)
      linarith
    let T : Finset (EuclideanSpace ℝ (Fin d)) := S₀.image yMap
    have hT_sub : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ X := by
      rintro _ hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨L, hL, rfl⟩
      exact hyMap_X L (hS₀S hL)
    have hT_sep : Metric.IsSeparated ((2 * δ' : ℝ≥0) : ℝ≥0∞)
        (T : Set (EuclideanSpace ℝ (Fin d))) := by
      rintro _ hx₁ _ hx₂ hne
      rw [Finset.mem_coe, Finset.mem_image] at hx₁ hx₂
      rcases hx₁ with ⟨L₁, hL₁, rfl⟩
      rcases hx₂ with ⟨L₂, hL₂, rfl⟩
      have hgt := hsep_y L₁ hL₁ L₂ hL₂ (fun h ↦ hne (congrArg yMap h))
      have hr₁_lt : ((2 * δ' : ℝ≥0) : ℝ) < dist (yMap L₁) (yMap L₂) := by
        have hlt : (δ : ℝ) / (4 * C₀) < (δ : ℝ) / (2 * C₀) := by
          have hδ_pos : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ0
          have h4_gt : 2 * C₀ < 4 * C₀ := by linarith
          exact div_lt_div_of_pos_left hδ_pos (by linarith) h4_gt
        have h2δ'_eq : ((2 * δ' : ℝ≥0) : ℝ) = (δ : ℝ) / (4 * C₀) := by
          simpa [r₁] using hr₁_coe
        exact h2δ'_eq ▸ hlt.trans hgt
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hr₁_lt)).mpr hr₁_lt
    have hT_card : T.card = S₀.card := Finset.card_image_of_injOn hy_inj
    have hδ_pos : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ0
    have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
    have hG_lt : (G.card : ℝ) < (δ : ℝ) ^ (-e) := by rwa [hG_card_eq]
    have hcard_prod : (S.card : ℝ) ≤ (δ : ℝ) ^ (-e) * (T.card : ℝ) := by
      rw [hT_card]
      exact hS₀_card.trans (mul_le_mul_of_nonneg_right hG_lt.le (Nat.cast_nonneg _))
    have hcard_ge : (S.card : ℝ) * (δ : ℝ) ^ e ≤ (T.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hcard_prod (Real.rpow_nonneg hδ_pos.le e)
      rwa [mul_assoc, mul_comm (T.card : ℝ), ← mul_assoc, ← Real.rpow_add hδ_pos,
        neg_add_cancel, Real.rpow_zero, one_mul] at hmul
    exact ⟨T, hT_sub, hT_sep, (min_le_right _ _).trans hcard_ge⟩

end Helpers

/-- Upper box-dimension lower bound for Furstenberg-type line families meeting a bounded set in
at least two points per line: if `X ⊆ ℝ^d` is bounded and meets
every line of `Lset` (of packing dimension `t`) in at least two distinct points, then
`t / 2 ≤ upperBoxDim X`. -/
theorem upperBoxDim_ge_half_of_packingDim_lines_ge_two_pts {d : ℕ} {t : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_bdd : Bornology.IsBounded X)
    {Lset : Set (AffineGrassmannian d 1)} (hL_dim : Metric.packingDim Lset = ENNReal.ofReal t)
    (hinter : ∀ L ∈ Lset, ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ X).Nontrivial) :
    ENNReal.ofReal (t / 2) ≤ Metric.upperBoxDim X := by
  rcases le_or_gt t 0 with ht0 | ht0
  · have ht2 : t / 2 ≤ 0 := by linarith
    rw [ENNReal.ofReal_of_nonpos ht2]; exact zero_le
  · refine Metric.le_upperBoxDim_of_frequently_separated fun ε hε ↦ ?_
    let ε₀ : ℝ := min ε (t / 2)
    have hε₀ : 0 < ε₀ := lt_min hε (by linarith)
    let Lₙ : ℕ → Set (AffineGrassmannian d 1) := fun n ↦
      {L ∈ Lset | ∃ x ∈ (L : Set (EuclideanSpace ℝ (Fin d))) ∩ X,
        ∃ y ∈ (L : Set (EuclideanSpace ℝ (Fin d))) ∩ X, (1 : ℝ) / ((n : ℝ) + 1) ≤ dist x y}
    have hL_cov : Lset = ⋃ n : ℕ, Lₙ n := by
      ext L; constructor
      · intro hL
        obtain ⟨x, hx, y, hy, hxy⟩ := hinter L hL
        have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa only [Nat.cast_add, Nat.cast_one] using
            tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (dist_pos.mpr hxy))).exists
        exact Set.mem_iUnion.mpr ⟨n, hL, x, hx, y, hy, hn.le⟩
      · intro hmem
        rcases Set.mem_iUnion.mp hmem with ⟨n, hn⟩
        exact hn.1
    have hsup : ENNReal.ofReal (t - ε₀) < ⨆ n : ℕ, Metric.packingDim (Lₙ n) := by
      rw [← Metric.packingDim_iUnion, ← hL_cov, hL_dim]
      exact (ENNReal.ofReal_lt_ofReal_iff ht0).mpr (by linarith)
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hsup
    have hn_ub : ENNReal.ofReal (t - ε₀) < Metric.upperBoxDim (Lₙ n) :=
      hn.trans_le (Metric.packingDim_le_upperBoxDim _)
    have htb : TotallyBounded (Lₙ n) :=
      totallyBounded_lineSet_of_isBounded_inter hX_bdd fun L hL ↦ (hinter L hL.1).nonempty
    obtain ⟨R, hR0, hXR⟩ := exists_radius_nonneg_subset_closedBall hX_bdd
    let r : ℝ := 1 / ((n : ℝ) + 1)
    have hr0 : 0 < r := by positivity
    let C₀ : ℝ := 1 + 4 * (1 + R) / r
    have hC₀_ge1 : 1 ≤ C₀ := by
      have h4 : 0 ≤ 4 * (1 + R) / r := by positivity
      dsimp [C₀]; linarith
    let M : ℝ := 8 * C₀
    have hM_pos : 0 < M := by linarith
    let M_nn : ℝ≥0 := Real.toNNReal M
    have hM_coe : (M_nn : ℝ) = M := Real.coe_toNNReal M hM_pos.le
    have hM_nn_pos : 0 < M_nn := Real.toNNReal_pos.mpr hM_pos
    have hstep : ∀ k : ℕ, ∃ δ' : ℝ≥0, 0 < δ' ∧ (δ' : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ ∧
        ∃ T : Finset (EuclideanSpace ℝ (Fin d)),
          (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ X ∧
          Metric.IsSeparated ((2 * δ' : ℝ≥0) : ℝ≥0∞) (T : Set (EuclideanSpace ℝ (Fin d))) ∧
          M ^ (-(t / 2 - ε₀)) * (δ' : ℝ) ^ (-(t / 2 - ε)) ≤ (T.card : ℝ) := by
      intro k
      let δ₀ : ℝ := min (M * ((k + 1 : ℕ) : ℝ)⁻¹) 1
      have hδ₀ : 0 < δ₀ :=
        lt_min (mul_pos hM_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k)))) zero_lt_one
      obtain ⟨δ, hδ0, hδ_lt, S, hSL, hS_sep, hS_card⟩ :=
        exists_finset_isSeparated_lt_upperBoxDim htb hn_ub hδ₀
      have hδ1 : (δ : ℝ) ≤ 1 := (hδ_lt.trans_le (min_le_right _ _)).le
      have hS_ne : S.Nonempty := by
        rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
        exact lt_of_lt_of_le (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hδ0) _) hS_card
      obtain ⟨T, hTX, hT_sep, hT_min⟩ :=
        exists_separated_points_of_pair_separated_lines hR0 hXR hr0 (L_sub := Lₙ n)
          (fun L hL ↦ hL.2) (e := t / 2) hδ0 hSL hS_sep hS_ne
      let δ' : ℝ≥0 := δ / M_nn
      have hδ'0 : 0 < δ' := div_pos hδ0 hM_nn_pos
      have hδ'_coe : (δ' : ℝ) = (δ : ℝ) / M := by
        dsimp only [δ']; rw [NNReal.coe_div, hM_coe]
      have hδ'lt : (δ' : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := by
        rw [hδ'_coe, div_lt_iff₀' hM_pos]
        exact hδ_lt.trans_le (min_le_left _ _)
      have hδ_pos_real : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ0
      have hδ'_pos_real : (0 : ℝ) < δ' := NNReal.coe_pos.mpr hδ'0
      have hδ'1 : (δ' : ℝ) ≤ 1 := by
        rw [hδ'_coe]
        exact div_le_one_of_le₀ (hδ1.trans (by linarith)) hM_pos.le
      have hmin_ge : (δ : ℝ) ^ (-(t / 2 - ε₀)) ≤
          min ((δ : ℝ) ^ (-(t / 2))) ((S.card : ℝ) * (δ : ℝ) ^ (t / 2)) := by
        refine le_min ?_ ?_
        · exact Real.rpow_le_rpow_of_exponent_ge hδ_pos_real hδ1 (by linarith)
        · have hmul := mul_le_mul_of_nonneg_right hS_card (Real.rpow_nonneg hδ_pos_real.le (t / 2))
          rwa [← Real.rpow_add hδ_pos_real, show -(t - ε₀) + t / 2 = -(t / 2 - ε₀) by ring] at hmul
      have hscale : (δ : ℝ) ^ (-(t / 2 - ε₀)) =
          M ^ (-(t / 2 - ε₀)) * (δ' : ℝ) ^ (-(t / 2 - ε₀)) := by
        rw [show (δ : ℝ) = M * (δ' : ℝ) by rw [hδ'_coe]; field_simp [hM_pos.ne'],
          Real.mul_rpow hM_pos.le hδ'_pos_real.le]
      have hexp : M ^ (-(t / 2 - ε₀)) * (δ' : ℝ) ^ (-(t / 2 - ε)) ≤ (T.card : ℝ) := by
        have hrpow : (δ' : ℝ) ^ (-(t / 2 - ε)) ≤ (δ' : ℝ) ^ (-(t / 2 - ε₀)) :=
          Real.rpow_le_rpow_of_exponent_ge hδ'_pos_real hδ'1
            (by dsimp [ε₀]; linarith [min_le_left ε (t / 2)])
        have hmul := mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hM_pos.le (-(t / 2 - ε₀)))
        exact hmul.trans (hscale ▸ hmin_ge.trans hT_min)
      exact ⟨δ', hδ'0, hδ'lt, T, hTX, hT_sep, hexp⟩
    choose δ' hδ'0 hδ'lt T hTX hT_sep hT_card using hstep
    refine ⟨M ^ (-(t / 2 - ε₀)), Real.rpow_pos_of_pos hM_pos _, δ', T, hδ'0, ?_, hTX, hT_sep,
      hT_card⟩
    exact squeeze_zero (fun k ↦ (hδ'0 k).le) (fun k ↦ (hδ'lt k).le)
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Packing-dimension lower bound for Furstenberg-type line collections: if `X ⊆ ℝ^d` meets
every line of a nonempty collection `Lset` of
packing dimension `t` in a set of packing dimension at least `s > 0`, then
`max s (t / 2) ≤ packingDim X`. -/
theorem packingDim_ge_max_of_line_cover {d : ℕ} {s t : ℝ} (hs0 : 0 < s)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {Lset : Set (AffineGrassmannian d 1)} (hL_ne : Lset.Nonempty)
    (hL_dim : Metric.packingDim Lset = ENNReal.ofReal t)
    (hinter : ∀ L ∈ Lset,
      ENNReal.ofReal s ≤ Metric.packingDim ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ X)) :
    ENNReal.ofReal (max s (t / 2)) ≤ Metric.packingDim X := by
  have hs_le : ENNReal.ofReal s ≤ Metric.packingDim X := by
    obtain ⟨L₀, hL₀⟩ := hL_ne
    exact (hinter L₀ hL₀).trans (Metric.packingDim_mono inter_subset_right)
  have ht_le : ENNReal.ofReal (t / 2) ≤ Metric.packingDim X := by
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact zero_le
    · by_cases htop : Metric.packingDim X = ⊤
      · rw [htop]; exact le_top
      · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
        let ε : ℝ := min ((2 * (δ : ℝ)) / 3) (t / 2)
        have hδ_pos : (0 : ℝ) < δ := hδ
        have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
        obtain ⟨A, hXA, hA_bdd, hA_dim⟩ :=
          Metric.exists_iUnion_isBounded_upperBoxDim_le_add_of_packingDim_lt_top htop hε_pos
        let L_cov : ℕ → Set (AffineGrassmannian d 1) := fun i ↦
          {L ∈ Lset | 0 < Metric.packingDim ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ A i)}
        have hL_sub : Lset ⊆ ⋃ i : ℕ, L_cov i := by
          intro L hL
          have hs_cov : ENNReal.ofReal s ≤
              ⨆ i : ℕ, Metric.packingDim ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ A i) := by
            calc ENNReal.ofReal s
              _ ≤ Metric.packingDim ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ X) := hinter L hL
              _ ≤ Metric.packingDim (⋃ i : ℕ, (L : Set (EuclideanSpace ℝ (Fin d))) ∩ A i) :=
                  Metric.packingDim_mono (by
                    rw [← Set.inter_iUnion]
                    exact Set.inter_subset_inter_right _ hXA)
              _ = ⨆ i : ℕ, Metric.packingDim ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ A i) :=
                  Metric.packingDim_iUnion _
          obtain ⟨i, hi⟩ := lt_iSup_iff.mp ((ENNReal.ofReal_pos.mpr hs0).trans_le hs_cov)
          exact Set.mem_iUnion.mpr ⟨i, hL, hi⟩
        have hsup : ENNReal.ofReal (t - ε) < ⨆ i : ℕ, Metric.packingDim (L_cov i) := by
          have h1 : ENNReal.ofReal (t - ε) < ENNReal.ofReal t :=
            (ENNReal.ofReal_lt_ofReal_iff ht0).mpr (by linarith)
          rw [← hL_dim] at h1
          exact h1.trans_le ((Metric.packingDim_mono hL_sub).trans_eq (Metric.packingDim_iUnion _))
        obtain ⟨i, hi⟩ := lt_iSup_iff.mp hsup
        have hL_i_ne_top : Metric.packingDim (L_cov i) ≠ ⊤ := by
          have hle : Metric.packingDim (L_cov i) ≤ ENNReal.ofReal t :=
            (Metric.packingDim_mono (Set.sep_subset Lset _)).trans_eq hL_dim
          exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
        let t_i : ℝ := (Metric.packingDim (L_cov i)).toReal
        have ht_i_eq : Metric.packingDim (L_cov i) = ENNReal.ofReal t_i :=
          (ENNReal.ofReal_toReal hL_i_ne_top).symm
        have hnt : ∀ L ∈ L_cov i, ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ A i).Nontrivial := by
          intro L hL
          by_contra hnot
          have hsub : ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ A i).Subsingleton :=
            Set.not_nontrivial_iff.mp hnot
          have hzero : Metric.packingDim ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ A i) = 0 :=
            hsub.packingDim_eq_zero
          exact hL.2.ne' hzero
        have hub_i : ENNReal.ofReal (t_i / 2) ≤ Metric.upperBoxDim (A i) :=
          upperBoxDim_ge_half_of_packingDim_lines_ge_two_pts (hA_bdd i) ht_i_eq hnt
        have ht_i_gt : t - ε < t_i := by
          rw [ht_i_eq] at hi
          by_contra! hle
          exact hi.not_ge (ENNReal.ofReal_le_ofReal hle)
        have hcomb : ENNReal.ofReal ((t - ε) / 2) ≤ Metric.packingDim X + ENNReal.ofReal ε :=
          (ENNReal.ofReal_le_ofReal (by linarith)).trans (hub_i.trans (hA_dim i))
        have hhalf_eq : t / 2 = (t - ε) / 2 + ε / 2 := by ring
        have hε2 : 0 ≤ ε / 2 := by linarith
        have hle_sum : ENNReal.ofReal (t / 2) ≤
            (Metric.packingDim X + ENNReal.ofReal ε) + ENNReal.ofReal (ε / 2) := by
          rw [hhalf_eq, ENNReal.ofReal_add (by
            dsimp [ε]; linarith [min_le_right ((2 * (δ : ℝ)) / 3) (t / 2)]) hε2]
          exact add_le_add hcomb le_rfl
        have hadd_ε : ENNReal.ofReal ε + ENNReal.ofReal (ε / 2) ≤ (δ : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_add hε_pos.le hε2, ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          have hε_le := min_le_left ((2 * (δ : ℝ)) / 3) (t / 2)
          dsimp [ε]; linarith
        calc ENNReal.ofReal (t / 2)
          _ ≤ (Metric.packingDim X + ENNReal.ofReal ε) + ENNReal.ofReal (ε / 2) := hle_sum
          _ = Metric.packingDim X + (ENNReal.ofReal ε + ENNReal.ofReal (ε / 2)) := add_assoc _ _ _
          _ ≤ Metric.packingDim X + (δ : ℝ≥0∞) := add_le_add le_rfl hadd_ε
  rcases le_total s (t / 2) with hle | hle
  · rwa [max_eq_right hle]
  · rwa [max_eq_left hle]

end

end Papers.arxiv_2409_03678
