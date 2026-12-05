module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan M. Fraser, "On variants of the
   Furstenberg set problem", arXiv:2409.03678v1, https://arxiv.org/abs/2409.03678v1, DOI:
   https://doi.org/10.1090/proc/17521. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03678.Defs

/-!
# Box-Dimension Lower Bounds for Furstenberg Sets (`arXiv:2409.03678v1`, Section 2)

Formalizes Theorem 1.1 of Jonathan M. Fraser, *On variants of the
Furstenberg set problem* (`arXiv:2409.03678v1`), establishing the sharp general lower bounds
$\overline{\dim}_{\mathrm{B}}(X) \ge \max\{s, t + 1 - d\}$ and
$\underline{\dim}_{\mathrm{B}}(X) \ge \max\{s, t + 1 - d\}$ for bounded sets
$X \subseteq \mathbb{R}^d$ ($d \ge 2$) meeting a nonempty collection of lines $\mathcal{L}$ of
upper (resp. lower) box dimension $t$ in intersections of upper (resp. lower) box dimension at
least $s$.

## Main declarations

- `Papers.arxiv_2409_03678.upperBoxDim_ge_max_of_line_cover`: Theorem 1.1
  for upper box dimension.
- `Papers.arxiv_2409_03678.lowerBoxDim_ge_max_of_line_cover`: Theorem 1.1
  for lower box dimension.

## Source correspondence

- `main.tex`: Theorem 1.1, Section 2. Strictly generalizes the compiled statement by dropping
  redundant bounds
  on `s` and `t` while making the tacit nonemptiness of `Lset` explicit.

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

private lemma norm_directionProj_le_one {d k : ℕ} (L : AffineGrassmannian d k) :
    ‖L.directionProj‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul, AffineGrassmannian.directionProj_def]
    exact L.direction.norm_starProjection_apply_le v

private lemma exists_radius_subset_closedBall {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_bdd : Bornology.IsBounded X) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x ∈ X, ‖x‖ ≤ R := by
  obtain ⟨R₀, hR₀⟩ := hX_bdd.subset_closedBall 0
  refine ⟨max R₀ 1, le_max_right R₀ 1, fun x hx ↦ ?_⟩
  have hmem := Metric.mem_closedBall.mp (hR₀ hx)
  rw [dist_zero_right] at hmem
  exact hmem.trans (le_max_left R₀ 1)

private lemma totallyBounded_lineSet_of_isBounded {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_bdd : Bornology.IsBounded X)
    {Lset : Set (AffineGrassmannian d 1)}
    (hinter : ∀ L ∈ Lset, ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ X).Nonempty) :
    TotallyBounded Lset := by
  obtain ⟨R, _, hR⟩ := exists_radius_subset_closedBall hX_bdd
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
    have hdir : ‖L₁.directionProj - L₂.directionProj‖ ≤ 2 :=
      (norm_sub_le _ _).trans
        (by linarith [norm_directionProj_le_one L₁, norm_directionProj_le_one L₂])
    have hbase : ‖L₁.basePoint - L₂.basePoint‖ ≤ 2 * R :=
      (norm_sub_le _ _).trans (by linarith)
    linarith
  rcases Lset.eq_empty_or_nonempty with rfl | ⟨L₀, _⟩
  · exact totallyBounded_empty
  · obtain ⟨C, hC⟩ := hL_bdd.subset_closedBall L₀
    exact (isCompact_closedBall L₀ C).totallyBounded.subset hC

private lemma exists_separated_points_of_separated_lines {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hR1 : 1 ≤ R) (hXR : ∀ x ∈ X, ‖x‖ ≤ R)
    {C : ℝ≥0}
    (hcov_dir : ∀ δ : ℝ≥0, 0 < δ → δ ≤ 1 →
      ∃ G : Finset (TauCeti.finiteGrassmannian.WithGap ℝ 1 d),
        (Set.univ : Set (TauCeti.finiteGrassmannian.WithGap ℝ 1 d)) ⊆
          ⋃ g ∈ G, Metric.closedBall g (δ : ℝ) ∧
        (G.card : ℝ) ≤ (C : ℝ) * (δ : ℝ) ^ (-((d - 1 : ℕ) : ℝ)))
    {Lset : Set (AffineGrassmannian d 1)}
    (hinter : ∀ L ∈ Lset, ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ X).Nonempty)
    {δ : ℝ≥0} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {S : Finset (AffineGrassmannian d 1)} (hSL : (S : Set (AffineGrassmannian d 1)) ⊆ Lset)
    (hS_sep : Metric.IsSeparated (δ : ℝ≥0∞) (S : Set (AffineGrassmannian d 1)))
    (hS_ne : S.Nonempty) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin d)),
      (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ X ∧
      Metric.IsSeparated ((2 * (δ / 4) : ℝ≥0) : ℝ≥0∞) (T : Set (EuclideanSpace ℝ (Fin d))) ∧
      (S.card : ℝ) ≤ ((C : ℝ) * (8 * R) ^ ((d - 1 : ℕ) : ℝ)) *
        (δ : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) * (T.card : ℝ) := by
  classical
  have h8R_pos : (0 : ℝ) < 8 * R := by linarith
  let rDir : ℝ≥0 := δ / Real.toNNReal (8 * R)
  have hrDir0 : 0 < rDir := div_pos hδ0 (Real.toNNReal_pos.mpr h8R_pos)
  have hrDir_coe : (rDir : ℝ) = (δ : ℝ) / (8 * R) := by
    dsimp only [rDir]
    rw [NNReal.coe_div, Real.coe_toNNReal _ h8R_pos.le]
  have hrDir1 : rDir ≤ 1 := by
    rw [← NNReal.coe_le_coe, hrDir_coe, NNReal.coe_one]
    have hδ1' : (δ : ℝ) ≤ 1 := by simpa using NNReal.coe_le_coe.mpr hδ1
    exact div_le_one_of_le₀ (hδ1'.trans (by linarith)) h8R_pos.le
  obtain ⟨G, hG_cov, hG_card⟩ := hcov_dir rDir hrDir0 hrDir1
  obtain ⟨g₀, _, S₀, hS₀S, hS₀_cov, hS₀_card⟩ :=
    exists_mem_cover_subset_card_ge hS_ne (G := G)
      (cov := fun g ↦ Metric.closedBall g (rDir : ℝ))
      (φ := AffineGrassmannian.directionGrassmannian)
      (fun L _ ↦ by
        simpa only [Set.mem_iUnion₂, exists_prop] using
          hG_cov (Set.mem_univ L.directionGrassmannian))
  choose x hxL hxX using fun L : {L : AffineGrassmannian d 1 // L ∈ S₀} ↦
    hinter L.1 (hSL (hS₀S L.2))
  let xMap : AffineGrassmannian d 1 → EuclideanSpace ℝ (Fin d) := fun L ↦
    if hL : L ∈ S₀ then x ⟨L, hL⟩ else 0
  have hxMap_L : ∀ L ∈ S₀, xMap L ∈ L := fun L hL ↦ by
    simpa [xMap, hL] using hxL ⟨L, hL⟩
  have hxMap_X : ∀ L ∈ S₀, xMap L ∈ X := fun L hL ↦ by
    simpa [xMap, hL] using hxX ⟨L, hL⟩
  have hsep_pts : ∀ L₁ ∈ S₀, ∀ L₂ ∈ S₀, L₁ ≠ L₂ →
      (δ : ℝ) / 2 < dist (xMap L₁) (xMap L₂) := by
    intro L₁ hL₁ L₂ hL₂ hne
    have hdir_le : ‖L₁.directionProj - L₂.directionProj‖ ≤ (δ : ℝ) / (4 * R) := by
      have hd₁ : dist L₁.directionGrassmannian g₀ ≤ rDir :=
        Metric.mem_closedBall.mp (hS₀_cov L₁ hL₁)
      have hd₂ : dist g₀ L₂.directionGrassmannian ≤ rDir := by
        rw [dist_comm]; exact Metric.mem_closedBall.mp (hS₀_cov L₂ hL₂)
      have htri := (dist_triangle L₁.directionGrassmannian g₀ L₂.directionGrassmannian).trans
        (add_le_add hd₁ hd₂)
      rw [TauCeti.finiteGrassmannian.dist_withGap, TauCeti.finiteGrassmannian.gapDist_eq_norm_sub,
        AffineGrassmannian.starProjectionMap_ofWithGap_directionGrassmannian,
        AffineGrassmannian.starProjectionMap_ofWithGap_directionGrassmannian, hrDir_coe] at htri
      exact htri.trans_eq (by ring)
    have hdir_lt : ‖L₁.directionProj - L₂.directionProj‖ ≤ (δ : ℝ) / 4 :=
      hdir_le.trans (div_le_div_of_nonneg_left δ.coe_nonneg zero_lt_four (by linarith))
    have hdist_gt : (δ : ℝ) < dist L₁ L₂ := by
      have hsep := hS_sep (hS₀S hL₁) (hS₀S hL₂) hne
      change (δ : ℝ≥0∞) < edist L₁ L₂ at hsep
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hsep
      by_contra! hle
      exact hsep.not_ge (ENNReal.ofReal_le_ofReal hle)
    rw [AffineGrassmannian.dist_eq] at hdist_gt
    have hbase_gt : 3 * (δ : ℝ) / 4 < ‖L₁.basePoint - L₂.basePoint‖ := by linarith
    have hnb := AffineGrassmannian.norm_basePoint_sub_le (hxMap_L L₁ hL₁) (hxMap_L L₂ hL₂)
    have hmul : ‖L₁.directionProj - L₂.directionProj‖ * ‖xMap L₂‖ ≤ (δ : ℝ) / 4 := by
      have hx₂R : ‖xMap L₂‖ ≤ R := hXR _ (hxMap_X L₂ hL₂)
      calc ‖L₁.directionProj - L₂.directionProj‖ * ‖xMap L₂‖
        _ ≤ ((δ : ℝ) / (4 * R)) * R :=
            mul_le_mul hdir_le hx₂R (norm_nonneg _) (by positivity)
        _ = (δ : ℝ) / 4 := by field_simp [show R ≠ 0 by linarith]
    rw [dist_eq_norm]
    linarith
  have hx_inj : Set.InjOn xMap (S₀ : Set (AffineGrassmannian d 1)) := by
    intro L₁ hL₁ L₂ hL₂ heq
    by_contra hne
    have hgt := hsep_pts L₁ hL₁ L₂ hL₂ hne
    rw [heq, dist_self] at hgt
    linarith [NNReal.coe_pos.mpr hδ0]
  let T : Finset (EuclideanSpace ℝ (Fin d)) := S₀.image xMap
  have hT_sub : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ X := by
    rintro _ hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    rcases hx with ⟨L, hL, rfl⟩
    exact hxMap_X L hL
  have hT_sep : Metric.IsSeparated ((2 * (δ / 4) : ℝ≥0) : ℝ≥0∞)
      (T : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro _ hx₁ _ hx₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨L₁, hL₁, rfl⟩
    rcases hx₂ with ⟨L₂, hL₂, rfl⟩
    have hLne : L₁ ≠ L₂ := fun h ↦ hne (congrArg xMap h)
    have hgt := hsep_pts L₁ hL₁ L₂ hL₂ hLne
    have h2eq : ((2 * (δ / 4) : ℝ≥0) : ℝ) = (δ : ℝ) / 2 := by
      push_cast; ring
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, h2eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hgt)).mpr hgt
  have hT_card : T.card = S₀.card := Finset.card_image_of_injOn hx_inj
  have hG_bound : (G.card : ℝ) ≤
      ((C : ℝ) * (8 * R) ^ ((d - 1 : ℕ) : ℝ)) * (δ : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) := by
    refine hG_card.trans_eq ?_
    rw [hrDir_coe, div_eq_mul_inv,
      Real.mul_rpow δ.coe_nonneg (inv_nonneg.mpr h8R_pos.le), Real.inv_rpow h8R_pos.le,
      ← Real.rpow_neg h8R_pos.le, neg_neg]
    ring
  have hG_mul : (G.card : ℝ) * (T.card : ℝ) ≤
      ((C : ℝ) * (8 * R) ^ ((d - 1 : ℕ) : ℝ)) * (δ : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) * (T.card : ℝ) :=
    mul_le_mul_of_nonneg_right hG_bound (Nat.cast_nonneg _)
  exact ⟨T, hT_sub, hT_sep, by rw [← hT_card] at hS₀_card; exact hS₀_card.trans hG_mul⟩

end Helpers

/-- General upper box-dimension lower bound for Furstenberg line sets:
for `d ≥ 2`, if a bounded set `X ⊆ ℝ^d` meets every line of a nonempty collection `Lset` of upper
box dimension `t` in a nonempty set of upper box dimension at least `s`, then
`max s (t + 1 - d) ≤ upperBoxDim X`. -/
theorem upperBoxDim_ge_max_of_line_cover {d : ℕ} (hd : 2 ≤ d) {s t : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_bdd : Bornology.IsBounded X)
    {Lset : Set (AffineGrassmannian d 1)} (hL_ne : Lset.Nonempty)
    (hL_dim : Metric.upperBoxDim Lset = ENNReal.ofReal t)
    (hinter : ∀ L ∈ Lset, ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ X).Nonempty ∧
      ENNReal.ofReal s ≤ Metric.upperBoxDim ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ X)) :
    ENNReal.ofReal (max s (t + 1 - (d : ℝ))) ≤ Metric.upperBoxDim X := by
  have hs_le : ENNReal.ofReal s ≤ Metric.upperBoxDim X := by
    obtain ⟨L₀, hL₀⟩ := hL_ne
    exact (hinter L₀ hL₀).2.trans (Metric.upperBoxDim_mono inter_subset_right)
  have ht_le : ENNReal.ofReal (t + 1 - (d : ℝ)) ≤ Metric.upperBoxDim X := by
    rcases le_or_gt (t + 1 - (d : ℝ)) 0 with hnonpos | hpos
    · rw [ENNReal.ofReal_of_nonpos hnonpos]; exact zero_le
    · have htb : TotallyBounded Lset :=
        totallyBounded_lineSet_of_isBounded hX_bdd fun L hL ↦ (hinter L hL).1
      obtain ⟨R, hR1, hXR⟩ := exists_radius_subset_closedBall hX_bdd
      obtain ⟨C, hC0, hcov_dir⟩ := exists_finset_cover_withGap_one d (by omega)
      refine Metric.le_upperBoxDim_of_frequently_separated fun ε hε ↦ ?_
      let K : ℝ := (C : ℝ) * (8 * R) ^ ((d - 1 : ℕ) : ℝ)
      have hK_pos : 0 < K := by positivity
      let q : ℝ := t - ε
      have hq_lt : ENNReal.ofReal q < Metric.upperBoxDim Lset := by
        rw [hL_dim]
        exact (ENNReal.ofReal_lt_ofReal_iff (by
          have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith)).mpr (by linarith)
      have hstep : ∀ k : ℕ, ∃ δ' : ℝ≥0, 0 < δ' ∧ (δ' : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ ∧
          ∃ T : Finset (EuclideanSpace ℝ (Fin d)),
            (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ X ∧
            Metric.IsSeparated ((2 * δ' : ℝ≥0) : ℝ≥0∞)
              (T : Set (EuclideanSpace ℝ (Fin d))) ∧
            K⁻¹ * (4 : ℝ) ^ (-(t + 1 - (d : ℝ) - ε)) *
              (δ' : ℝ) ^ (-(t + 1 - (d : ℝ) - ε)) ≤ (T.card : ℝ) := by
        intro k
        let δ₀ : ℝ := min (((k + 1 : ℕ) : ℝ)⁻¹) 1
        have hδ₀ : 0 < δ₀ := lt_min (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))) zero_lt_one
        obtain ⟨δ, hδ0, hδ_lt, S, hSL, hS_sep, hS_card⟩ :=
          exists_finset_isSeparated_lt_upperBoxDim htb hq_lt hδ₀
        have hδ1 : δ ≤ 1 := by
          rw [← NNReal.coe_le_coe, NNReal.coe_one]
          exact (hδ_lt.trans_le (min_le_right _ _)).le
        have hS_ne : S.Nonempty := by
          rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
          exact lt_of_lt_of_le (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hδ0) _) hS_card
        obtain ⟨T, hTX, hT_sep, hT_card⟩ :=
          exists_separated_points_of_separated_lines hR1 hXR hcov_dir
            (fun L hL ↦ (hinter L hL).1) hδ0 hδ1 hSL hS_sep hS_ne
        let δ' : ℝ≥0 := δ / 4
        have hδ'0 : 0 < δ' := div_pos hδ0 (by norm_num)
        have hδ'lt : (δ' : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := by
          have h1 : (δ : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := hδ_lt.trans_le (min_le_left _ _)
          have h2 : (δ' : ℝ) = (δ : ℝ) / 4 := by simp [δ']
          linarith [δ.coe_nonneg]
        have hδ_pos_real : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ0
        have hcard_lb : K⁻¹ * (δ : ℝ) ^ (-(t + 1 - (d : ℝ) - ε)) ≤ (T.card : ℝ) := by
          have h1 : (δ : ℝ) ^ (-q) ≤ K * (δ : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) * (T.card : ℝ) :=
            hS_card.trans hT_card
          have hKδ_pos : 0 < K * (δ : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) :=
            mul_pos hK_pos (Real.rpow_pos_of_pos hδ_pos_real _)
          have hdiv := (div_le_iff₀' hKδ_pos).mpr h1
          have hpow : (δ : ℝ) ^ (-q) / (K * (δ : ℝ) ^ (-((d - 1 : ℕ) : ℝ))) =
              K⁻¹ * (δ : ℝ) ^ (-(t + 1 - (d : ℝ) - ε)) := by
            have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
            rw [hcast, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hδ_pos_real.le, neg_neg,
              ← mul_assoc, mul_comm ((δ : ℝ) ^ (-q)) K⁻¹, mul_assoc,
              ← Real.rpow_add hδ_pos_real]
            congr 2; dsimp [q]; ring
          exact hpow ▸ hdiv
        have hδ_eq : (δ : ℝ) = 4 * (δ' : ℝ) := by dsimp [δ']; ring
        have h4eq : (δ : ℝ) ^ (-(t + 1 - (d : ℝ) - ε)) =
            (4 : ℝ) ^ (-(t + 1 - (d : ℝ) - ε)) * (δ' : ℝ) ^ (-(t + 1 - (d : ℝ) - ε)) := by
          rw [hδ_eq, Real.mul_rpow zero_le_four (NNReal.coe_nonneg δ')]
        rw [h4eq, ← mul_assoc] at hcard_lb
        exact ⟨δ', hδ'0, hδ'lt, T, hTX, hT_sep, hcard_lb⟩
      choose δ' hδ'0 hδ'lt T hTX hT_sep hT_card using hstep
      refine ⟨K⁻¹ * (4 : ℝ) ^ (-(t + 1 - (d : ℝ) - ε)),
        mul_pos (inv_pos.mpr hK_pos) (Real.rpow_pos_of_pos zero_lt_four _),
        δ', T, hδ'0, ?_, hTX, hT_sep, hT_card⟩
      exact squeeze_zero (fun k ↦ (hδ'0 k).le) (fun k ↦ (hδ'lt k).le)
        (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rcases le_total s (t + 1 - (d : ℝ)) with hle | hle
  · rwa [max_eq_right hle]
  · rwa [max_eq_left hle]

/-- General lower box-dimension lower bound for Furstenberg line sets:
for `d ≥ 2`, if a bounded set `X ⊆ ℝ^d` meets every line of a nonempty collection `Lset` of lower
box dimension `t` in a nonempty set of lower box dimension at least `s`, then
`max s (t + 1 - d) ≤ lowerBoxDim X`. -/
theorem lowerBoxDim_ge_max_of_line_cover {d : ℕ} (hd : 2 ≤ d) {s t : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_bdd : Bornology.IsBounded X)
    {Lset : Set (AffineGrassmannian d 1)} (hL_ne : Lset.Nonempty)
    (hL_dim : Metric.lowerBoxDim Lset = ENNReal.ofReal t)
    (hinter : ∀ L ∈ Lset, ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ X).Nonempty ∧
      ENNReal.ofReal s ≤ Metric.lowerBoxDim ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ X)) :
    ENNReal.ofReal (max s (t + 1 - (d : ℝ))) ≤ Metric.lowerBoxDim X := by
  have hs_le : ENNReal.ofReal s ≤ Metric.lowerBoxDim X := by
    obtain ⟨L₀, hL₀⟩ := hL_ne
    exact (hinter L₀ hL₀).2.trans (Metric.lowerBoxDim_mono inter_subset_right)
  have ht_le : ENNReal.ofReal (t + 1 - (d : ℝ)) ≤ Metric.lowerBoxDim X := by
    rcases le_or_gt (t + 1 - (d : ℝ)) 0 with hnonpos | hpos
    · rw [ENNReal.ofReal_of_nonpos hnonpos]; exact zero_le
    · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have htb : TotallyBounded Lset :=
        totallyBounded_lineSet_of_isBounded hX_bdd fun L hL ↦ (hinter L hL).1
      obtain ⟨R, hR1, hXR⟩ := exists_radius_subset_closedBall hX_bdd
      obtain ⟨C, hC0, hcov_dir⟩ := exists_finset_cover_withGap_one d (by omega)
      refine Metric.le_lowerBoxDim_of_eventually_separated fun ε hε ↦ ?_
      let K : ℝ := (C : ℝ) * (8 * R) ^ ((d - 1 : ℕ) : ℝ)
      have hK_pos : 0 < K := by positivity
      let ε' : ℝ := min ε (t / 2)
      have hε'0 : 0 < ε' := lt_min hε (by linarith)
      let q : ℝ := t - ε'
      have hq0 : 0 ≤ q := by dsimp [q, ε']; linarith [min_le_right ε (t / 2)]
      have hq_lt : ENNReal.ofReal q < Metric.lowerBoxDim Lset := by
        rw [hL_dim]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      obtain ⟨δ₀, hδ₀_pos, hsep_L⟩ := exists_finset_isSeparated_lt_lowerBoxDim htb hq0 hq_lt
      let δ₁ : ℝ := min (δ₀ / 4) (1 / 4)
      have hδ₁_pos : 0 < δ₁ := lt_min (by linarith) (by norm_num)
      refine ⟨K⁻¹ * (4 : ℝ) ^ (-(t + 1 - (d : ℝ) - ε)),
        mul_pos (inv_pos.mpr hK_pos) (Real.rpow_pos_of_pos zero_lt_four _),
        δ₁, hδ₁_pos, fun δ' hδ'0 hδ'_lt ↦ ?_⟩
      let δ : ℝ≥0 := 4 * δ'
      have hδ0 : 0 < δ := mul_pos (by norm_num) hδ'0
      have hδ_lt : (δ : ℝ) < δ₀ := by
        have h1 : (δ' : ℝ) < δ₀ / 4 := hδ'_lt.trans_le (min_le_left _ _)
        dsimp [δ]; linarith
      have hδ1 : δ ≤ 1 := by
        rw [← NNReal.coe_le_coe, NNReal.coe_one]
        have h1 : (δ' : ℝ) < 1 / 4 := hδ'_lt.trans_le (min_le_right _ _)
        dsimp [δ]; linarith
      obtain ⟨S, hSL, hS_sep, hS_card⟩ := hsep_L δ hδ0 hδ_lt
      have hS_ne : S.Nonempty := by
        rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
        exact lt_of_lt_of_le (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hδ0) _) hS_card
      obtain ⟨T, hTX, hT_sep, hT_card⟩ :=
        exists_separated_points_of_separated_lines hR1 hXR hcov_dir
          (fun L hL ↦ (hinter L hL).1) hδ0 hδ1 hSL hS_sep hS_ne
      have hδ'_eq : δ / 4 = δ' := by ext; dsimp [δ]; ring
      rw [hδ'_eq] at hT_sep
      have hδ_pos_real : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ0
      have hδ_le_one_real : (δ : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hδ1
      have hq_le_ε : t - ε ≤ q := by dsimp [q, ε']; linarith [min_le_left ε (t / 2)]
      have hrpow_mono : (δ : ℝ) ^ (-(t - ε)) ≤ (δ : ℝ) ^ (-q) :=
        Real.rpow_le_rpow_of_exponent_ge hδ_pos_real hδ_le_one_real (by linarith)
      have hcard_lb : K⁻¹ * (δ : ℝ) ^ (-(t + 1 - (d : ℝ) - ε)) ≤ (T.card : ℝ) := by
        have h1 : (δ : ℝ) ^ (-(t - ε)) ≤ K * (δ : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) * (T.card : ℝ) :=
          hrpow_mono.trans (hS_card.trans hT_card)
        have hKδ_pos : 0 < K * (δ : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) :=
          mul_pos hK_pos (Real.rpow_pos_of_pos hδ_pos_real _)
        have hdiv := (div_le_iff₀' hKδ_pos).mpr h1
        have hpow : (δ : ℝ) ^ (-(t - ε)) / (K * (δ : ℝ) ^ (-((d - 1 : ℕ) : ℝ))) =
            K⁻¹ * (δ : ℝ) ^ (-(t + 1 - (d : ℝ) - ε)) := by
          have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          rw [hcast, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hδ_pos_real.le, neg_neg,
            ← mul_assoc, mul_comm ((δ : ℝ) ^ (-(t - ε))) K⁻¹, mul_assoc,
            ← Real.rpow_add hδ_pos_real]
          congr 2; ring
        exact hpow ▸ hdiv
      have hδ_eq : (δ : ℝ) = 4 * (δ' : ℝ) := by simp [δ]
      have h4eq : (δ : ℝ) ^ (-(t + 1 - (d : ℝ) - ε)) =
          (4 : ℝ) ^ (-(t + 1 - (d : ℝ) - ε)) * (δ' : ℝ) ^ (-(t + 1 - (d : ℝ) - ε)) := by
        rw [hδ_eq, Real.mul_rpow zero_le_four (NNReal.coe_nonneg δ')]
      rw [h4eq, ← mul_assoc] at hcard_lb
      exact ⟨T, hTX, hT_sep, hcard_lb⟩
  rcases le_total s (t + 1 - (d : ℝ)) with hle | hle
  · rwa [max_eq_right hle]
  · rwa [max_eq_left hle]

end

end Papers.arxiv_2409_03678
