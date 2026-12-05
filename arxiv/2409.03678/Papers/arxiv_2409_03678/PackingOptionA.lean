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

public import Papers.arxiv_2409_03678.PackingGrid

/-!
# One-Step Option (A) Construction (`arXiv:2409.03678v1`, Section 5)

Formalizes the single-stage Option (A) line-multiplication step (with aligned
orthogonal-hyperplane marks and rational-coordinate collapse estimates) from Section 5 of
Jonathan M. Fraser, *On variants of the Furstenberg set problem* (`arXiv:2409.03678v1`).

## Main declarations

- `Papers.arxiv_2409_03678.optionARadius`, `optionALines`, `optionAPoint`,
  `optionALineCoords`, `optionAMarks`: Option (A) line and mark construction.
- `Papers.arxiv_2409_03678.optionALines_spec`: separation, proximity, cardinality, and
  intermediate-scale covering bounds for `optionALines`.
- `Papers.arxiv_2409_03678.optionAMarks_spec`,
  `Papers.arxiv_2409_03678.optionAMarks_biUnion_spec`: separation, covering, and
  rational-alignment collapse bounds for Option (A) marks.

## Source correspondence

- `main.tex`: Section 5, Option (A) one-step construction in the
  proof of Theorem 1.4.

## Formalization notes

None.
-/

public section

open Bornology Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2409_03678

open EuclideanGeometry

noncomputable section

private lemma isometry_add_linearIsometry_coordTailEmb {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Isometry (fun z : EuclideanSpace ℝ (Fin (d - 1)) ↦ x + U (coordTailEmb d hd z)) :=
  Isometry.of_dist_eq fun z₁ z₂ ↦ by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, U.norm_map, ← map_sub,
      (coordTailEmb d hd).norm_map, dist_eq_norm]

/-- Option (A) scale radius `rA = η' ^ (1 - t / (2 * (d - 1))) * η`. -/
def optionARadius (d : ℕ) (t η η' : ℝ) : ℝ :=
  η' ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) * η

/-- Definitional unfolding of `optionARadius`. -/
theorem optionARadius_eq (d : ℕ) (t η η' : ℝ) :
    optionARadius d t η η' = η' ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) * η := by
  unfold optionARadius; rfl

private def optionAGrid (d : ℕ) (t η η' : ℝ) : Finset (EuclideanSpace ℝ (Fin (d - 1))) :=
  gridFinset (d - 1) (9 * η') (optionARadius d t η η' / 64)

/-- Child lines generated from `L'` in one Option (A) step. -/
def optionALines {d : ℕ} (hd : 2 ≤ d) (t η η' : ℝ)
    (L' : AffineGrassmannian d 1) : Finset (AffineGrassmannian d 1) := by
  classical
  exact ((optionAGrid d t η η') ×ˢ (optionAGrid d t η η')).image fun p ↦
    centeredGraphChart d (by omega) L' (lineFrame (by omega) L') p.1 p.2

/-- Intersection point on the graph chart line `p` aligned with the hyperplane orthogonal to `L'`
at `x`. -/
def optionAPoint {d : ℕ} (hd : 1 ≤ d) (L' : AffineGrassmannian d 1)
    (x : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1))) :
    EuclideanSpace ℝ (Fin d) :=
  let τ : ℝ := ⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ
  L'.basePoint + lineFrame hd L' (τ • coordHeadVec d hd + coordTailEmb d hd (p.2 + τ • p.1))

private lemma optionAPoint_mem_chart {d : ℕ} (hd : 1 ≤ d) (L' : AffineGrassmannian d 1)
    (x : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1))) :
    optionAPoint hd L' x p ∈ centeredGraphChart d hd L' (lineFrame hd L') p.1 p.2 := by
  let U := lineFrame hd L'
  let τ : ℝ := ⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ
  rw [centeredGraphChart_def, AffineGrassmannian.mem_translate_iff,
    AffineGrassmannian.mem_mapLinearIsometryEquiv_iff]
  dsimp [optionAPoint]
  rw [add_sub_cancel_left, U.symm_apply_apply, graphAffineLine_def,
    AffineGrassmannian.mem_mkOfDirectionPoint_iff, graphDirSubmodule_def, map_add, map_smul,
    show (τ • coordHeadVec d hd + (coordTailEmb d hd p.2 + τ • coordTailEmb d hd p.1)) -
      coordTailEmb d hd p.2 =
      (τ * Real.sqrt (1 + ‖p.1‖ ^ 2)) • graphUnitVec d hd p.1 by
      rw [graphUnitVec_def, smul_smul, mul_assoc,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', mul_one, smul_add]
      abel]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Chart coordinates `(v, w)` representing a line `L'' ∈ optionALines hd t η η' L'`. -/
def optionALineCoords {d : ℕ} (hd : 2 ≤ d) (t η η' : ℝ)
    (L' L'' : AffineGrassmannian d 1) :
    EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) := by
  classical
  let S₁ := optionAGrid d t η η'
  let chart := fun p : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) ↦
    centeredGraphChart d (by omega) L' (lineFrame (by omega) L') p.1 p.2
  exact if h : ∃ p ∈ S₁ ×ˢ S₁, chart p = L'' then h.choose else (0, 0)

private lemma optionALineCoords_spec {d : ℕ} (hd : 2 ≤ d) (t η η' : ℝ)
    {L' L'' : AffineGrassmannian d 1} (hL'' : L'' ∈ optionALines hd t η η' L') :
    let p := optionALineCoords hd t η η' L' L''
    p.1 ∈ optionAGrid d t η η' ∧ p.2 ∈ optionAGrid d t η η' ∧
      centeredGraphChart d (by omega) L' (lineFrame (by omega) L') p.1 p.2 = L'' := by
  classical
  have hex : ∃ p ∈ optionAGrid d t η η' ×ˢ optionAGrid d t η η',
      centeredGraphChart d (by omega) L' (lineFrame (by omega) L') p.1 p.2 = L'' := by
    dsimp [optionALines] at hL''
    rwa [Finset.mem_image] at hL''
  dsimp [optionALineCoords]
  split_ifs with h'
  · exact ⟨(Finset.mem_product.mp h'.choose_spec.1).1,
      (Finset.mem_product.mp h'.choose_spec.1).2, h'.choose_spec.2⟩
  · exact absurd hex h'

/-- Transported marks on a child line `L'' ∈ optionALines hd t η η' L'` in Option (A). -/
def optionAMarks {d : ℕ} (hd : 2 ≤ d) (t η η' : ℝ)
    (L' L'' : AffineGrassmannian d 1) (M' : Finset (EuclideanSpace ℝ (Fin d))) :
    Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact M'.image fun x ↦ optionAPoint (by omega) L' x (optionALineCoords hd t η η' L' L'')

/-- Quantitative specification for Option (A) child lines `optionALines hd t η η' L'`: nonemptiness,
proximity to `L'`, `η'`-separation, cardinality bounds, and intermediate-scale covering bounds. -/
theorem optionALines_spec {d : ℕ} (hd : 2 ≤ d) {t η η' : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hη'0 : 0 < η')
    (hη'_small : 576 * η' ^ (t / (2 * ((d - 1 : ℕ) : ℝ))) ≤ η)
    {L' : AffineGrassmannian d 1} (hL'base : ‖L'.basePoint‖ ≤ 2) :
    let rA : ℝ := optionARadius d t η η'
    let C := optionALines hd t η η' L'
    C.Nonempty ∧
      (∀ L'' ∈ C, dist L'' L' ≤ rA / 8) ∧
      Metric.IsSeparated (Real.toNNReal η' : ℝ≥0∞) (C : Set (AffineGrassmannian d 1)) ∧
      ((1 / (576 * Real.sqrt (max ((d - 1 : ℕ) : ℝ) 1)) ^ (2 * (d - 1))) *
          η' ^ (-t) * η ^ (2 * (d - 1)) ≤ (C.card : ℝ)) ∧
      (C.card : ℝ) ≤ η' ^ (-t) * η ^ (2 * (d - 1)) ∧
      (∀ {δ : ℝ}, 0 < δ →
        Metric.coveringNumber (Real.toNNReal (δ / 4)) (C : Set (AffineGrassmannian d 1)) ≠ ⊤ ∧
          ((Metric.coveringNumber (Real.toNNReal (δ / 4))
              (C : Set (AffineGrassmannian d 1))).toNat : ℝ) ≤
            euclidBallCovConst (d - 1) ^ 2 * max ((rA / δ) ^ (2 * (d - 1))) 1) := by
  classical
  intro rA C
  have hd1 : 1 ≤ d := by omega
  have hd_sub1 : 1 ≤ d - 1 := by omega
  have hd_sub1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hd_sub1
  have hη'1 : η' ≤ 1 := by
    have h1 : η' ^ (t / (2 * ((d - 1 : ℕ) : ℝ))) ≤ 1 / 576 := by linarith
    by_contra! hgt
    have hpow := Real.one_le_rpow hgt.le (by positivity : 0 ≤ t / (2 * ((d - 1 : ℕ) : ℝ)))
    linarith
  have hrA_le_η : rA ≤ η := by
    have hexp_nn : 0 ≤ 1 - t / (2 * ((d - 1 : ℕ) : ℝ)) := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact ht_le
    have hpow_le1 : η' ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) ≤ 1 :=
      Real.rpow_le_one hη'0.le hη'1 hexp_nn
    simpa [rA, optionARadius_eq] using mul_le_of_le_one_left hη0.le hpow_le1
  have hrA_pos : 0 < rA := mul_pos (Real.rpow_pos_of_pos hη'0 _) hη0
  let ρ : ℝ := rA / 64
  have hρ_pos : 0 < ρ := by positivity
  have hρ_le_half : ρ ≤ 1 / 2 := by dsimp [ρ]; linarith
  have h9η_le_ρ : 9 * η' ≤ ρ := by
    have hmul :
        576 * (η' ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) * η' ^ (t / (2 * ((d - 1 : ℕ) : ℝ)))) ≤
          η' ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) * η := by
      have hmul' := mul_le_mul_of_nonneg_left hη'_small
        (Real.rpow_nonneg hη'0.le (1 - t / (2 * ((d - 1 : ℕ) : ℝ))))
      linarith
    have hpow :
        η' ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) * η' ^ (t / (2 * ((d - 1 : ℕ) : ℝ))) = η' := by
      rw [← Real.rpow_add hη'0, sub_add_cancel, Real.rpow_one]
    rw [hpow] at hmul
    have hrA_mul : η' ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) * η = rA := (optionARadius_eq ..).symm
    rw [hrA_mul] at hmul
    dsimp [ρ]; linarith
  let S₁ := optionAGrid d t η η'
  obtain ⟨hS₁_sub, hS₁_sep, hS₁_lb, hS₁_ub⟩ :=
    gridFinset_spec (d - 1) hd_sub1 (by positivity : 0 < 9 * η') h9η_le_ρ
  change (S₁ : Set (EuclideanSpace ℝ (Fin (d - 1)))) ⊆ Metric.closedBall 0 ρ at hS₁_sub
  change Metric.IsSeparated (Real.toNNReal (9 * η') : ℝ≥0∞)
    (S₁ : Set (EuclideanSpace ℝ (Fin (d - 1)))) at hS₁_sep
  have hS₁_ne : S₁.Nonempty := by
    rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
    exact lt_of_lt_of_le (by positivity) hS₁_lb
  let U := lineFrame hd1 L'
  let chart : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) →
      AffineGrassmannian d 1 := fun p ↦ centeredGraphChart d hd1 L' U p.1 p.2
  have hC_mem : ∀ L'', L'' ∈ C ↔ ∃ p ∈ S₁ ×ˢ S₁, chart p = L'' := fun L'' ↦ by
    dsimp [C, optionALines, S₁, chart, U]
    exact Finset.mem_image
  have hC_coe : (C : Set (AffineGrassmannian d 1)) =
      chart '' ((S₁ ×ˢ S₁ : Finset _) : Set _) := by
    dsimp [C, optionALines, S₁, chart, U]
    rw [Finset.coe_image]
  have hbi := (biLipschitzOnWith_centeredGraphChart d hd1 L' U (1 / 2)).mono
    (Set.prod_mono (Metric.closedBall_subset_closedBall hρ_le_half)
      (Metric.closedBall_subset_closedBall hρ_le_half))
  have hK1_le : ((2 * (1 + Real.toNNReal (1 / 2)) * (1 + ‖L'.basePoint‖₊) : ℝ≥0) : ℝ) ≤ 9 := by
    push_cast; rw [Real.coe_toNNReal (1 / 2 : ℝ) (by norm_num)]; linarith
  have hK2_le : (((1 + ‖L'.basePoint‖₊) * (2 + Real.toNNReal (1 / 2)) : ℝ≥0) : ℝ) ≤ 8 := by
    push_cast; rw [Real.coe_toNNReal (1 / 2 : ℝ) (by norm_num)]; linarith
  have hchart_zero : chart (0, 0) = L' :=
    centeredGraphChart_zero d hd1 L' U (lineFrame_coordHeadVec_mem hd1 L')
  have hzero_mem : (0, 0) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ :=
    ⟨Metric.mem_closedBall_self hρ_pos.le, Metric.mem_closedBall_self hρ_pos.le⟩
  have hS₁_prod_sub : ((S₁ ×ˢ S₁ : Finset _) : Set _) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ := by
    rintro ⟨a, b⟩ hab
    rw [Finset.coe_product] at hab
    exact ⟨hS₁_sub hab.1, hS₁_sub hab.2⟩
  have hchart_inj : Set.InjOn chart ((S₁ ×ˢ S₁ : Finset _) : Set _) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    have hdist_le := (biLipschitzOnWith_iff_dist.mp hbi) p₁ (hS₁_prod_sub hp₁)
      p₂ (hS₁_prod_sub hp₂)
    dsimp [chart] at heq
    rw [heq, dist_self, mul_zero] at hdist_le
    exact dist_le_zero.mp hdist_le.1
  have hdist_L' : ∀ L'' ∈ C, dist L'' L' ≤ rA / 8 := by
    intro L'' hL''
    rcases (hC_mem L'').mp hL'' with ⟨p, hp, rfl⟩
    have hp_mem := hS₁_prod_sub (Finset.mem_coe.mpr hp)
    have hbi_p := (biLipschitzOnWith_iff_dist.mp hbi) p hp_mem (0, 0) hzero_mem
    have hdist_p0 : dist p (0, 0) ≤ ρ := by
      rw [Prod.dist_eq]
      exact max_le (Metric.mem_closedBall.mp hp_mem.1) (Metric.mem_closedBall.mp hp_mem.2)
    dsimp [chart] at hchart_zero
    rw [hchart_zero] at hbi_p
    calc dist (chart p) L'
      _ ≤ (((1 + ‖L'.basePoint‖₊) * (2 + Real.toNNReal (1 / 2)) : ℝ≥0) : ℝ) * dist p (0, 0) :=
          hbi_p.2
      _ ≤ 8 * ρ := mul_le_mul hK2_le hdist_p0 dist_nonneg (by norm_num)
      _ = rA / 8 := by dsimp [ρ]; ring
  have hcard_eq : (C.card : ℝ) = (S₁.card : ℝ) ^ 2 := by
    have hcard_nat : C.card = (S₁ ×ˢ S₁).card := by
      dsimp [C, optionALines, S₁, chart, U]
      exact Finset.card_image_of_injOn hchart_inj
    rw [hcard_nat, Finset.card_product]
    push_cast; ring
  have hpow_eq : (rA / η') ^ (2 * (d - 1)) = η' ^ (-t) * η ^ (2 * (d - 1)) := by
    have hdiv : rA / η' = η' ^ (-t / (2 * ((d - 1 : ℕ) : ℝ))) * η := by
      rw [show rA = η' ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) * η from optionARadius_eq ..]
      rw [mul_div_right_comm, ← Real.rpow_sub_one hη'0.ne']
      congr 2; ring
    rw [hdiv, mul_pow, ← Real.rpow_natCast (η' ^ _), ← Real.rpow_mul hη'0.le]
    congr 1; rw [Nat.cast_mul, Nat.cast_ofNat]; field_simp [hd_sub1_pos.ne']
  refine ⟨?_, hdist_L', ?_, ?_, ?_, ?_⟩
  · dsimp [C, optionALines]; exact (hS₁_ne.product hS₁_ne).image _
  · rw [hC_coe]
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hne
    have hp₁₂ : p₁ ≠ p₂ := fun h ↦ hne (congrArg chart h)
    have hsep_p : 9 * η' < dist p₁ p₂ := by
      rw [Prod.dist_eq]
      have hne_pair : p₁.1 ≠ p₂.1 ∨ p₁.2 ≠ p₂.2 := by
        by_contra! h; exact hp₁₂ (Prod.ext h.1 h.2)
      have checkCoord : ∀ a b : EuclideanSpace ℝ (Fin (d - 1)),
          a ∈ S₁ → b ∈ S₁ → a ≠ b → 9 * η' < dist a b := fun a b ha hb hab ↦ by
        have hs := hS₁_sep ha hb hab
        change (Real.toNNReal (9 * η') : ℝ≥0∞) < edist a b at hs
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)] at hs
        exact (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hab)).mp hs
      rw [Finset.coe_product] at hp₁ hp₂
      rcases hne_pair with h1 | h2
      · exact (checkCoord p₁.1 p₂.1 hp₁.1 hp₂.1 h1).trans_le (le_max_left _ _)
      · exact (checkCoord p₁.2 p₂.2 hp₁.2 hp₂.2 h2).trans_le (le_max_right _ _)
    have hbi_12 := (biLipschitzOnWith_iff_dist.mp hbi) p₁ (hS₁_prod_sub hp₁)
      p₂ (hS₁_prod_sub hp₂)
    have hgt_chart : η' < dist (chart p₁) (chart p₂) := by
      have hmul : 9 * η' < 9 * dist (chart p₁) (chart p₂) :=
        hsep_p.trans_le (hbi_12.1.trans (mul_le_mul_of_nonneg_right hK1_le dist_nonneg))
      linarith
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hη'0.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (hη'0.trans hgt_chart)).mpr hgt_chart
  · have hmax_d : max ((d - 1 : ℕ) : ℝ) 1 = ((d - 1 : ℕ) : ℝ) :=
      max_eq_left (by exact_mod_cast hd_sub1)
    have hsq : ((1 / (Real.sqrt (d - 1 : ℕ)) ^ (d - 1)) * (ρ / (9 * η')) ^ (d - 1)) ^ 2 ≤
        (S₁.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hS₁_lb 2
    have hrhs_eq : (1 / (576 * Real.sqrt (max ((d - 1 : ℕ) : ℝ) 1)) ^ (2 * (d - 1))) *
        η' ^ (-t) * η ^ (2 * (d - 1)) =
        ((1 / (Real.sqrt (d - 1 : ℕ)) ^ (d - 1)) * (ρ / (9 * η')) ^ (d - 1)) ^ 2 := by
      have h576 : (576 : ℝ) ^ (2 * (d - 1)) = 9 ^ (2 * (d - 1)) * 64 ^ (2 * (d - 1)) := by
        rw [← mul_pow]; norm_num
      rw [hmax_d, mul_assoc, ← hpow_eq]
      simp only [one_div, inv_pow, mul_pow, div_pow, ← pow_mul, mul_comm (d - 1) 2]
      dsimp [ρ]; rw [div_pow, h576]
      simp only [mul_inv, div_eq_mul_inv]; ring
    rw [hcard_eq, hrhs_eq]
    exact hsq
  · have hS₁_ub' : (S₁.card : ℝ) ≤ (rA / η') ^ (d - 1) := by
      refine hS₁_ub.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      have hle : 2 * (ρ / (9 * η')) = (1 / 288 : ℝ) * (rA / η') := by dsimp [ρ]; ring
      linarith [div_nonneg hrA_pos.le hη'0.le]
    have hsq : (S₁.card : ℝ) ^ 2 ≤ ((rA / η') ^ (d - 1)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hS₁_ub' 2
    rw [hcard_eq, ← hpow_eq, show 2 * (d - 1) = (d - 1) * 2 from mul_comm _ _, pow_mul]
    exact hsq
  · intro δ hδ_pos
    have hcov_one_le :
        (1 : ℝ) ≤ euclidBallCovConst (d - 1) ^ 2 * max ((rA / δ) ^ (2 * (d - 1))) 1 := by
      have h1 : (1 : ℝ) ≤ euclidBallCovConst (d - 1) ^ 2 :=
        one_le_pow₀ (one_le_euclidBallCovConst _)
      have h2 : (1 : ℝ) ≤ max ((rA / δ) ^ (2 * (d - 1))) 1 := le_max_right _ _
      nlinarith
    rcases le_or_gt rA δ with hrA_le | hδ_lt
    · have hed : Metric.ediam (C : Set (AffineGrassmannian d 1)) ≤ Real.toNNReal (δ / 4) := by
        refine Metric.ediam_le fun L₁ hL₁ L₂ hL₂ ↦ ?_
        have hd₁ := hdist_L' L₁ (Finset.mem_coe.mp hL₁)
        have hd₂ := hdist_L' L₂ (Finset.mem_coe.mp hL₂)
        have htri : dist L₁ L₂ ≤ δ / 4 :=
          (dist_triangle L₁ L' L₂).trans (by rw [dist_comm L' L₂]; linarith)
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
        exact ENNReal.ofReal_le_ofReal htri
      obtain ⟨hne, hle⟩ := coveringNumber_le_one_of_ediam_le_toReal (Real.toNNReal (δ / 4)) hed
      exact ⟨hne, hle.trans hcov_one_le⟩
    · let r : ℝ := min (δ / 64) ρ
      have hr_pos : 0 < r := lt_min (by positivity) hρ_pos
      have hr_le_ρ : r ≤ ρ := min_le_right _ _
      obtain ⟨hρ_ne, hρ_cov⟩ :=
        coveringNumber_closedBall_euclideanSpace_real_ne_top (d - 1) 0 hr_pos hr_le_ρ
      obtain ⟨hprod_ne, hprod_cov⟩ := coveringNumber_prod_le (Real.toNNReal r)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ) hρ_ne hρ_ne
      have hlip : LipschitzOnWith 8 chart
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ) :=
        (hbi.lipschitzOnWith).weaken (by rw [← NNReal.coe_le_coe, NNReal.coe_ofNat]; exact hK2_le)
      have hcov_chart : Metric.coveringNumber (8 * Real.toNNReal (δ / 64))
          (chart '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ)) ≤
          Metric.coveringNumber (Real.toNNReal (δ / 64))
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ ×ˢ
              Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ) :=
        Metric.coveringNumber_image_le_of_lipschitzOnWith hlip
      have h8eq : 8 * Real.toNNReal (δ / 64) = Real.toNNReal (δ / 8) := by
        ext; push_cast
        rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]; ring
      rw [h8eq] at hcov_chart
      have hC_sub_img : (C : Set (AffineGrassmannian d 1)) ⊆
          chart '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ) := by
        rw [hC_coe]; exact Set.image_mono hS₁_prod_sub
      have hhalf_eq : Real.toNNReal (δ / 4) / 2 = Real.toNNReal (δ / 8) := by
        ext; push_cast
        rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]; ring
      have hcov_tot : Metric.coveringNumber (Real.toNNReal (δ / 4))
          (C : Set (AffineGrassmannian d 1)) ≤
          Metric.coveringNumber (Real.toNNReal r)
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ ×ˢ
              Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ) := by
        calc Metric.coveringNumber (Real.toNNReal (δ / 4)) (C : Set _)
          _ ≤ Metric.coveringNumber (Real.toNNReal (δ / 4) / 2)
                (chart '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ ×ˢ
                  Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ)) :=
              Metric.coveringNumber_subset_le hC_sub_img
          _ = Metric.coveringNumber (Real.toNNReal (δ / 8))
                (chart '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ ×ˢ
                  Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ)) := by rw [hhalf_eq]
          _ ≤ Metric.coveringNumber (Real.toNNReal (δ / 64))
                (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ ×ˢ
                  Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ) := hcov_chart
          _ ≤ Metric.coveringNumber (Real.toNNReal r)
                (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ ×ˢ
                  Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ) :=
              Metric.coveringNumber_anti (Real.toNNReal_le_toNNReal (min_le_left _ _))
      have hC_ne : Metric.coveringNumber (Real.toNNReal (δ / 4))
          (C : Set (AffineGrassmannian d 1)) ≠ ⊤ := (lt_of_le_of_lt hcov_tot hprod_ne.lt_top).ne
      obtain ⟨nC, hnC⟩ := ENat.ne_top_iff_exists.mp hC_ne
      obtain ⟨nP, hnP⟩ := ENat.ne_top_iff_exists.mp hprod_ne
      rw [← hnC, ← hnP] at hcov_tot
      have hle_nat : (nC : ℝ) ≤ (nP : ℝ) := by exact_mod_cast Nat.cast_le.mp hcov_tot
      have hdiv_le : ρ / r ≤ rA / δ := by
        rcases le_total (δ / 64) ρ with h1 | h2
        · have hr_eq : r = δ / 64 := min_eq_left h1
          rw [hr_eq]; dsimp [ρ]; ring_nf; exact le_rfl
        · have hr_eq : r = ρ := min_eq_right h2
          rw [hr_eq, div_self hρ_pos.ne']
          exact (one_le_div hδ_pos).mpr hδ_lt.le
      have hsq_bound : (euclidBallCovConst (d - 1) * (ρ / r) ^ (d - 1)) ^ 2 ≤
          euclidBallCovConst (d - 1) ^ 2 * max ((rA / δ) ^ (2 * (d - 1))) 1 := by
        rw [mul_pow, ← pow_mul, mul_comm (d - 1) 2]
        exact mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (by positivity) hdiv_le _).trans (le_max_left _ _)) (sq_nonneg _)
      refine ⟨hC_ne, ?_⟩
      rw [← hnC, ENat.toNat_natCast]
      calc (nC : ℝ)
        _ ≤ (nP : ℝ) := hle_nat
        _ = ((Metric.coveringNumber (Real.toNNReal r)
              (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ ×ˢ
                Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ)).toNat : ℝ) := by
            rw [← hnP, ENat.toNat_natCast]
        _ ≤ ((Metric.coveringNumber (Real.toNNReal r)
                (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ)).toNat : ℝ) ^ 2 := by
            rw [sq]; exact hprod_cov
        _ ≤ (euclidBallCovConst (d - 1) * (ρ / r) ^ (d - 1)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hρ_cov 2
        _ ≤ euclidBallCovConst (d - 1) ^ 2 * max ((rA / δ) ^ (2 * (d - 1))) 1 := hsq_bound

/-- Quantitative specification for Option (A) marks on each child line and point-wise clusters
across all child lines `optionALines hd t η η' L'`. -/
theorem optionAMarks_spec {d : ℕ} (hd : 2 ≤ d) {t η η' : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hη'0 : 0 < η')
    (hη'_small : 576 * η' ^ (t / (2 * ((d - 1 : ℕ) : ℝ))) ≤ η)
    (h64 : 64 * η' ≤ η)
    {L' : AffineGrassmannian d 1} {M' : Finset (EuclideanSpace ℝ (Fin d))}
    (hM'_ne : M'.Nonempty)
    (hM'_sub : ∀ x ∈ M', x ∈ L')
    (hM'_sep :
      Metric.IsSeparated (Real.toNNReal (12 * η) : ℝ≥0∞) (M' : Set (EuclideanSpace ℝ (Fin d))))
    (hM'_norm : ∀ x ∈ M', ‖x‖ ≤ 2 - 2 * η) :
    let rA : ℝ := optionARadius d t η η'
    let C := optionALines hd t η η' L'
    (∀ L'' ∈ C,
      (optionAMarks hd t η η' L' L'' M').Nonempty ∧
      (optionAMarks hd t η η' L' L'' M').card ≤ M'.card ∧
      (∀ y ∈ optionAMarks hd t η η' L' L'' M', y ∈ L'') ∧
      Metric.IsSeparated (Real.toNNReal (12 * η') : ℝ≥0∞)
        (optionAMarks hd t η η' L' L'' M' : Set (EuclideanSpace ℝ (Fin d))) ∧
      (∀ y ∈ optionAMarks hd t η η' L' L'' M', ‖y‖ ≤ 2 - 2 * η') ∧
      (∀ y ∈ optionAMarks hd t η η' L' L'' M', ∃ x ∈ M', dist y x ≤ (3 / 64) * rA) ∧
      (∀ x ∈ M', ∃ y ∈ optionAMarks hd t η η' L' L'' M', dist y x ≤ (3 / 64) * rA)) ∧
    (∀ x ∈ M', ∀ {δ : ℝ}, 0 < δ →
      let cluster := C.image fun L'' ↦
        optionAPoint (by omega) L' x (optionALineCoords hd t η η' L' L'')
      Metric.coveringNumber (Real.toNNReal (δ / 2))
          (cluster : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ ∧
        ((Metric.coveringNumber (Real.toNNReal (δ / 2))
            (cluster : Set (EuclideanSpace ℝ (Fin d)))).toNat : ℝ) ≤
          euclidBallCovConst (d - 1) * max ((rA / δ) ^ (d - 1)) 1) ∧
    (∀ {Q : ℕ}, 1 ≤ Q →
      (∀ x ∈ M', ∃ mInt : ℤ, |mInt| ≤ 2 * (Q : ℤ) ∧
        ⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ = (mInt : ℝ) / (Q : ℝ)) →
      ∀ x ∈ M',
        let cluster := C.image fun L'' ↦
          optionAPoint (by omega) L' x (optionALineCoords hd t η η' L' L'')
        (cluster.card : ℝ) ≤ (10 * (Q : ℝ) + 1) ^ (d - 1) * η' ^ (-t / 2)) := by
  classical
  intro rA C
  have hd1 : 1 ≤ d := by omega
  have hd_sub1 : 1 ≤ d - 1 := by omega
  have hd_sub1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hd_sub1
  have hη'1 : η' ≤ 1 := by linarith
  have hrA_le_η : rA ≤ η := by
    have hexp_nn : 0 ≤ 1 - t / (2 * ((d - 1 : ℕ) : ℝ)) := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact ht_le
    have hpow_le1 : η' ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) ≤ 1 :=
      Real.rpow_le_one hη'0.le hη'1 hexp_nn
    simpa [rA, optionARadius_eq] using mul_le_of_le_one_left hη0.le hpow_le1
  have hrA_pos : 0 < rA := mul_pos (Real.rpow_pos_of_pos hη'0 _) hη0
  let ρ : ℝ := rA / 64
  have hρ_pos : 0 < ρ := by positivity
  have h9η_le_ρ : 9 * η' ≤ ρ := by
    have hmul :
        576 * (η' ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) * η' ^ (t / (2 * ((d - 1 : ℕ) : ℝ)))) ≤
          η' ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) * η := by
      have hmul' := mul_le_mul_of_nonneg_left hη'_small
        (Real.rpow_nonneg hη'0.le (1 - t / (2 * ((d - 1 : ℕ) : ℝ))))
      linarith
    have hpow :
        η' ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) * η' ^ (t / (2 * ((d - 1 : ℕ) : ℝ))) = η' := by
      rw [← Real.rpow_add hη'0, sub_add_cancel, Real.rpow_one]
    rw [hpow] at hmul
    have hrA_mul : η' ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) * η = rA := (optionARadius_eq ..).symm
    rw [hrA_mul] at hmul
    dsimp [ρ]; linarith
  let S₁ := optionAGrid d t η η'
  obtain ⟨hS₁_sub, _, _, _⟩ := gridFinset_spec (d - 1) hd_sub1 (by positivity : 0 < 9 * η') h9η_le_ρ
  change (S₁ : Set (EuclideanSpace ℝ (Fin (d - 1)))) ⊆ Metric.closedBall 0 ρ at hS₁_sub
  let U := lineFrame hd1 L'
  have hdiff_pt : ∀ x ∈ M', ∀ p : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)),
      optionAPoint hd1 L' x p - x =
        U (coordTailEmb d hd1 (p.2 + ⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ • p.1)) := by
    intro x hx p
    have hx_eq : x = L'.basePoint + ⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ • lineUnitDir L' :=
      (mem_line_iff_exists_smul_lineUnitDir L').mp (hM'_sub x hx)
    have hlu : ⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ • lineUnitDir L' =
        U (⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ • coordHeadVec d hd1) := by
      change ⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ • lineUnitDir L' =
        lineFrame hd1 L' (⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ • coordHeadVec d hd1)
      rw [map_smul, lineFrame_coordHeadVec]
    rw [hlu] at hx_eq
    dsimp [optionAPoint, U]
    rw [map_add, ← add_assoc, ← hx_eq, add_sub_cancel_left]
  have hdist_pt : ∀ x ∈ M', ∀ {p : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1))},
      p.1 ∈ S₁ → p.2 ∈ S₁ → dist (optionAPoint hd1 L' x p) x ≤ 3 * ρ := by
    intro x hx p hp₁ hp₂
    have hτ : |⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ| ≤ 2 :=
      (abs_inner_lineUnitDir_le_norm (hM'_sub x hx)).trans (by linarith [hM'_norm x hx])
    have hp1n : ‖p.1‖ ≤ ρ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hS₁_sub (Finset.mem_coe.mpr hp₁)
    have hp2n : ‖p.2‖ ≤ ρ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hS₁_sub (Finset.mem_coe.mpr hp₂)
    rw [dist_eq_norm, hdiff_pt x hx p, U.norm_map, (coordTailEmb d hd1).norm_map]
    calc ‖p.2 + ⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ • p.1‖
      _ ≤ ‖p.2‖ + ‖⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ • p.1‖ := norm_add_le _ _
      _ = ‖p.2‖ + |⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ| * ‖p.1‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ρ + 2 * ρ := add_le_add hp2n (mul_le_mul hτ hp1n (norm_nonneg _) zero_le_two)
      _ = 3 * ρ := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro L'' hL''
    obtain ⟨hp₁, hp₂, hchart⟩ := optionALineCoords_spec hd t η η' hL''
    let p := optionALineCoords hd t η η' L' L''
    have hM_mem : ∀ y ∈ optionAMarks hd t η η' L' L'' M',
        ∃ x ∈ M', y = optionAPoint hd1 L' x p := by
      intro y hy
      dsimp [optionAMarks] at hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    have hsep_pair : ∀ x₁ ∈ M', ∀ x₂ ∈ M',
        dist x₁ x₂ ≤ dist (optionAPoint hd1 L' x₁ p) (optionAPoint hd1 L' x₂ p) := by
      intro x₁ hx₁ x₂ hx₂
      let τ₁ := ⟪x₁ - L'.basePoint, lineUnitDir L'⟫_ℝ
      let τ₂ := ⟪x₂ - L'.basePoint, lineUnitDir L'⟫_ℝ
      have hx₁_eq : x₁ = L'.basePoint + τ₁ • lineUnitDir L' :=
        (mem_line_iff_exists_smul_lineUnitDir L').mp (hM'_sub x₁ hx₁)
      have hx₂_eq : x₂ = L'.basePoint + τ₂ • lineUnitDir L' :=
        (mem_line_iff_exists_smul_lineUnitDir L').mp (hM'_sub x₂ hx₂)
      have hx₁₂ : dist x₁ x₂ = |τ₁ - τ₂| := by
        rw [dist_eq_norm, hx₁_eq, hx₂_eq, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
          Real.norm_eq_abs, norm_lineUnitDir, mul_one]
      have hy_diff : optionAPoint hd1 L' x₁ p - optionAPoint hd1 L' x₂ p =
          U ((τ₁ - τ₂) • coordHeadVec d hd1 + coordTailEmb d hd1 ((τ₁ - τ₂) • p.1)) := by
        dsimp [optionAPoint, U, τ₁, τ₂]
        rw [add_sub_add_left_eq_sub, ← map_sub]
        congr 1
        rw [add_sub_add_comm, ← sub_smul, ← map_sub, add_sub_add_left_eq_sub, ← sub_smul]
      have horth :
          ⟪(τ₁ - τ₂) • coordHeadVec d hd1, coordTailEmb d hd1 ((τ₁ - τ₂) • p.1)⟫_ℝ = 0 := by
        rw [inner_smul_left, inner_coordHeadVec_coordTailEmb, mul_zero]
      have hsq : dist x₁ x₂ ^ 2 ≤
          dist (optionAPoint hd1 L' x₁ p) (optionAPoint hd1 L' x₂ p) ^ 2 := by
        have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
        simp only [← sq] at hpyth
        rw [hx₁₂, dist_eq_norm, hy_diff, U.norm_map, hpyth]
        have hhead : ‖(τ₁ - τ₂) • coordHeadVec d hd1‖ ^ 2 = |τ₁ - τ₂| ^ 2 := by
          rw [norm_smul, norm_coordHeadVec, mul_one, Real.norm_eq_abs]
        linarith [sq_nonneg ‖coordTailEmb d hd1 ((τ₁ - τ₂) • p.1)‖]
      exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [optionAMarks]; exact hM'_ne.image _
    · dsimp [optionAMarks]; exact Finset.card_image_le
    · intro y hy
      rcases hM_mem y hy with ⟨x, _, rfl⟩
      rw [← hchart]
      exact optionAPoint_mem_chart hd1 L' x p
    · intro y₁ hy₁ y₂ hy₂ hne
      rcases hM_mem y₁ (Finset.mem_coe.mp hy₁) with ⟨x₁, hx₁, rfl⟩
      rcases hM_mem y₂ (Finset.mem_coe.mp hy₂) with ⟨x₂, hx₂, rfl⟩
      have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (congrArg (fun x ↦ optionAPoint hd1 L' x p) h)
      have hs := hM'_sep hx₁ hx₂ hx_ne
      change (Real.toNNReal (12 * η) : ℝ≥0∞) < edist x₁ x₂ at hs
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)] at hs
      have h12η : 12 * η < dist x₁ x₂ := (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hx_ne)).mp hs
      have h12η' : 12 * η' < dist (optionAPoint hd1 L' x₁ p) (optionAPoint hd1 L' x₂ p) := by
        have h12le : 12 * η' ≤ 12 * η := by linarith
        exact h12le.trans_lt (h12η.trans_le (hsep_pair x₁ hx₁ x₂ hx₂))
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) h12η')).mpr h12η'
    · intro y hy
      rcases hM_mem y hy with ⟨x, hx, rfl⟩
      have hd_pt := hdist_pt x hx hp₁ hp₂
      have hrA3 : 3 * ρ = (3 / 64) * rA := by dsimp [ρ]; ring
      calc ‖optionAPoint hd1 L' x p‖
        _ = ‖x + (optionAPoint hd1 L' x p - x)‖ := by rw [add_sub_cancel]
        _ ≤ ‖x‖ + ‖optionAPoint hd1 L' x p - x‖ := norm_add_le _ _
        _ = ‖x‖ + dist (optionAPoint hd1 L' x p) x := by rw [dist_eq_norm]
        _ ≤ (2 - 2 * η) + (3 / 64) * rA := add_le_add (hM'_norm x hx) (hrA3 ▸ hd_pt)
        _ ≤ (2 - 2 * η) + (3 / 64) * η := by linarith
        _ ≤ 2 - 2 * η' := by linarith
    · intro y hy
      rcases hM_mem y hy with ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hdist_pt x hx hp₁ hp₂).trans_eq (by dsimp [ρ]; ring)⟩
    · intro x hx
      refine ⟨optionAPoint hd1 L' x p, ?_, (hdist_pt x hx hp₁ hp₂).trans_eq (by dsimp [ρ]; ring)⟩
      dsimp [optionAMarks]
      exact Finset.mem_image_of_mem _ hx
  · intro x hx δ hδ_pos cluster
    have hcov_one_le : (1 : ℝ) ≤ euclidBallCovConst (d - 1) * max ((rA / δ) ^ (d - 1)) 1 := by
      have h1 : (1 : ℝ) ≤ euclidBallCovConst (d - 1) := one_le_euclidBallCovConst (d - 1)
      have h2 : (1 : ℝ) ≤ max ((rA / δ) ^ (d - 1)) 1 := le_max_right _ _
      nlinarith
    have hcl_ball : ∀ y ∈ cluster, dist y x ≤ 3 * ρ := by
      intro y hy
      dsimp [cluster] at hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨L'', hL'', rfl⟩
      obtain ⟨hp₁, hp₂, _⟩ := optionALineCoords_spec hd t η η' hL''
      exact hdist_pt x hx hp₁ hp₂
    rcases le_or_gt (12 * ρ) δ with h12_le | hδ_lt
    · have hed : Metric.ediam (cluster : Set (EuclideanSpace ℝ (Fin d))) ≤
          Real.toNNReal (δ / 2) := by
        refine Metric.ediam_le fun y₁ hy₁ y₂ hy₂ ↦ ?_
        have hd₁ := hcl_ball y₁ (Finset.mem_coe.mp hy₁)
        have hd₂ := hcl_ball y₂ (Finset.mem_coe.mp hy₂)
        have htri : dist y₁ y₂ ≤ δ / 2 :=
          (dist_triangle y₁ x y₂).trans (by rw [dist_comm x y₂]; linarith)
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
        exact ENNReal.ofReal_le_ofReal htri
      obtain ⟨hne, hle⟩ := coveringNumber_le_one_of_ediam_le_toReal (Real.toNNReal (δ / 2)) hed
      exact ⟨hne, hle.trans hcov_one_le⟩
    · have hδ4_lt : δ / 4 < 3 * ρ := by linarith
      let ψ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) :=
        fun q ↦ x + U (coordTailEmb d hd1 q)
      have hψ_iso : Isometry ψ := isometry_add_linearIsometry_coordTailEmb hd1 x U
      have hcl_sub : (cluster : Set (EuclideanSpace ℝ (Fin d))) ⊆
          ψ '' Metric.closedBall 0 (3 * ρ) := by
        intro y hy
        rw [Finset.mem_coe] at hy
        dsimp [cluster] at hy
        rw [Finset.mem_image] at hy
        rcases hy with ⟨L'', hL'', rfl⟩
        obtain ⟨hp₁, hp₂, _⟩ := optionALineCoords_spec hd t η η' hL''
        let p := optionALineCoords hd t η η' L' L''
        let q := p.2 + ⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ • p.1
        have hqy : ψ q = optionAPoint hd1 L' x p := by
          dsimp [ψ, q]
          rw [← hdiff_pt x hx p, add_sub_cancel]
        have hqn : ‖q‖ ≤ 3 * ρ := by
          have hd_pt := hdist_pt x hx hp₁ hp₂
          rw [← hqy] at hd_pt
          dsimp [ψ] at hd_pt
          rwa [dist_eq_norm, add_sub_cancel_left, U.norm_map,
            (coordTailEmb d hd1).norm_map] at hd_pt
        exact ⟨q, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hqn), hqy⟩
      have hhalf_eq : Real.toNNReal (δ / 2) / 2 = Real.toNNReal (δ / 4) := by
        ext; push_cast
        rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]; ring
      have hcov_le :
          Metric.coveringNumber (Real.toNNReal (δ / 2))
              (cluster : Set (EuclideanSpace ℝ (Fin d))) ≤
            Metric.coveringNumber (Real.toNNReal (δ / 4))
              (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) (3 * ρ)) := by
        calc Metric.coveringNumber (Real.toNNReal (δ / 2))
              (cluster : Set (EuclideanSpace ℝ (Fin d)))
          _ ≤ Metric.coveringNumber (Real.toNNReal (δ / 2) / 2)
                (ψ '' Metric.closedBall 0 (3 * ρ)) := Metric.coveringNumber_subset_le hcl_sub
          _ = Metric.coveringNumber (Real.toNNReal (δ / 4))
                (ψ '' Metric.closedBall 0 (3 * ρ)) := by rw [hhalf_eq]
          _ = Metric.coveringNumber (Real.toNNReal (δ / 4)) (Metric.closedBall 0 (3 * ρ)) :=
              hψ_iso.coveringNumber_image
      obtain ⟨hball_ne, hball_cov⟩ :=
        coveringNumber_closedBall_euclideanSpace_real_ne_top (d - 1) 0 (by positivity) hδ4_lt.le
      have hcl_ne :
          Metric.coveringNumber (Real.toNNReal (δ / 2))
            (cluster : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ :=
        (lt_of_le_of_lt hcov_le hball_ne.lt_top).ne
      obtain ⟨nC, hnC⟩ := ENat.ne_top_iff_exists.mp hcl_ne
      obtain ⟨nB, hnB⟩ := ENat.ne_top_iff_exists.mp hball_ne
      rw [← hnC, ← hnB] at hcov_le
      have hle_nat : (nC : ℝ) ≤ (nB : ℝ) := by exact_mod_cast Nat.cast_le.mp hcov_le
      have hrat_le : (3 * ρ) / (δ / 4) ≤ rA / δ := by
        have h34 : (3 * ρ) / (δ / 4) = (3 / 16 : ℝ) * (rA / δ) := by dsimp [ρ]; ring
        linarith [div_nonneg hrA_pos.le hδ_pos.le]
      refine ⟨hcl_ne, ?_⟩
      rw [← hnC, ENat.toNat_natCast]
      calc (nC : ℝ)
        _ ≤ (nB : ℝ) := hle_nat
        _ = ((Metric.coveringNumber (Real.toNNReal (δ / 4))
              (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) (3 * ρ))).toNat : ℝ) := by
            rw [← hnB, ENat.toNat_natCast]
        _ ≤ euclidBallCovConst (d - 1) * ((3 * ρ) / (δ / 4)) ^ (d - 1) := hball_cov
        _ ≤ euclidBallCovConst (d - 1) * max ((rA / δ) ^ (d - 1)) 1 :=
            mul_le_mul_of_nonneg_left
              ((pow_le_pow_left₀ (by positivity) hrat_le _).trans (le_max_left _ _))
              (by linarith [one_le_euclidBallCovConst (d - 1)])
  · intro Q hQ hrat x hx cluster
    obtain ⟨mInt, hmInt, hτ_eq⟩ := hrat x hx
    let ψ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) :=
      fun q ↦ x + U (coordTailEmb d hd1 q)
    let τ : ℝ := (mInt : ℝ) / (Q : ℝ)
    let collapsed := ((S₁ ×ˢ S₁).image fun p :
        EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) ↦ p.2 + τ • p.1).image ψ
    have hcl_sub : cluster ⊆ collapsed := by
      intro y hy
      dsimp [cluster] at hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨L'', hL'', rfl⟩
      obtain ⟨hp₁, hp₂, _⟩ := optionALineCoords_spec hd t η η' hL''
      let p := optionALineCoords hd t η η' L' L''
      have hψ_eq : ψ (p.2 + τ • p.1) = optionAPoint hd1 L' x p := by
        dsimp [ψ, τ]; rw [← hτ_eq, ← hdiff_pt x hx p, add_sub_cancel]
      refine Finset.mem_image.mpr ⟨p.2 + τ • p.1, Finset.mem_image.mpr ⟨p, ?_, rfl⟩, hψ_eq⟩
      exact Finset.mem_product.mpr ⟨hp₁, hp₂⟩
    have hcard_le : (cluster.card : ℝ) ≤
        (((S₁ ×ˢ S₁).image fun p :
          EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) ↦
            p.2 + τ • p.1).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcl_sub).trans Finset.card_image_le
    have hgrid_bd := gridFinset_add_rat_smul_card_le (d - 1) hd_sub1 (by positivity : 0 < 9 * η')
      h9η_le_ρ hQ hmInt
    have hbase_le : 10 * (Q : ℝ) * (ρ / (9 * η')) ≤ (10 * (Q : ℝ) + 1) * (rA / η') := by
      have h1 : 10 * (Q : ℝ) * (ρ / (9 * η')) = (10 / 576 : ℝ) * (Q : ℝ) * (rA / η') := by
        dsimp [ρ]; ring
      rw [h1]
      have hq0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
      have hr0 : 0 ≤ rA / η' := div_nonneg hrA_pos.le hη'0.le
      nlinarith
    have hpow_le : (rA / η') ^ (d - 1) ≤ η' ^ (-t / 2) := by
      have hrA_div : rA / η' ≤ η' ^ (-t / (2 * ((d - 1 : ℕ) : ℝ))) := by
        rw [show rA = η' ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) * η from optionARadius_eq ..]
        rw [mul_div_right_comm, ← Real.rpow_sub_one hη'0.ne']
        have heq : 1 - t / (2 * ((d - 1 : ℕ) : ℝ)) - 1 = -t / (2 * ((d - 1 : ℕ) : ℝ)) := by ring
        rw [heq]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hη'0.le _) hη1
      calc (rA / η') ^ (d - 1)
        _ ≤ (η' ^ (-t / (2 * ((d - 1 : ℕ) : ℝ)))) ^ (d - 1) :=
            pow_le_pow_left₀ (div_nonneg hrA_pos.le hη'0.le) hrA_div _
        _ = η' ^ (-t / 2) := by
            rw [← Real.rpow_natCast (η' ^ _), ← Real.rpow_mul hη'0.le]
            congr 1; field_simp [hd_sub1_pos.ne']
    calc (cluster.card : ℝ)
      _ ≤ (10 * (Q : ℝ) * (ρ / (9 * η'))) ^ (d - 1) := hcard_le.trans hgrid_bd
      _ ≤ ((10 * (Q : ℝ) + 1) * (rA / η')) ^ (d - 1) :=
          pow_le_pow_left₀ (by positivity) hbase_le _
      _ = (10 * (Q : ℝ) + 1) ^ (d - 1) * (rA / η') ^ (d - 1) := mul_pow _ _ _
      _ ≤ (10 * (Q : ℝ) + 1) ^ (d - 1) * η' ^ (-t / 2) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)

/-- Covering and collapsed-cardinality bounds for the union of all Option (A) child marks across
`C := optionALines hd t η η' L'`. -/
theorem optionAMarks_biUnion_spec {d : ℕ} (hd : 2 ≤ d) {t η η' : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hη'0 : 0 < η')
    (hη'_small : 576 * η' ^ (t / (2 * ((d - 1 : ℕ) : ℝ))) ≤ η)
    (h64 : 64 * η' ≤ η)
    {L' : AffineGrassmannian d 1} {M' : Finset (EuclideanSpace ℝ (Fin d))}
    (hM'_ne : M'.Nonempty) (hM'_sub : ∀ x ∈ M', x ∈ L')
    (hM'_sep :
      Metric.IsSeparated (Real.toNNReal (12 * η) : ℝ≥0∞) (M' : Set (EuclideanSpace ℝ (Fin d))))
    (hM'_norm : ∀ x ∈ M', ‖x‖ ≤ 2 - 2 * η) :
    let rA : ℝ := optionARadius d t η η'
    let C := optionALines hd t η η' L'
    let U := C.biUnion fun L'' ↦ optionAMarks hd t η η' L' L'' M'
    (∀ {δ : ℝ}, 0 < δ →
      Metric.coveringNumber (Real.toNNReal (δ / 2))
          (U : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ ∧
        ((Metric.coveringNumber (Real.toNNReal (δ / 2))
            (U : Set (EuclideanSpace ℝ (Fin d)))).toNat : ℝ) ≤
          (M'.card : ℝ) * (euclidBallCovConst (d - 1) * max ((rA / δ) ^ (d - 1)) 1)) ∧
    (∀ {Q : ℕ}, 1 ≤ Q →
      (∀ x ∈ M', ∃ mInt : ℤ, |mInt| ≤ 2 * (Q : ℤ) ∧
        ⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ = (mInt : ℝ) / (Q : ℝ)) →
      (U.card : ℝ) ≤ (M'.card : ℝ) * ((10 * (Q : ℝ) + 1) ^ (d - 1) * η' ^ (-t / 2))) := by
  classical
  intro rA C U
  let cluster : EuclideanSpace ℝ (Fin d) → Finset (EuclideanSpace ℝ (Fin d)) := fun x ↦
    C.image fun L'' ↦ optionAPoint (by omega) L' x (optionALineCoords hd t η η' L' L'')
  have hU_eq : U = M'.biUnion cluster := by
    ext y
    simp only [U, cluster, optionAMarks, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨L'', hL'', x, hx, rfl⟩
      exact ⟨x, hx, L'', hL'', rfl⟩
    · rintro ⟨x, hx, L'', hL'', rfl⟩
      exact ⟨L'', hL'', x, hx, rfl⟩
  have hU_coe : (U : Set (EuclideanSpace ℝ (Fin d))) =
      ⋃ x ∈ M', (cluster x : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hU_eq, Finset.coe_biUnion]
    simp only [Finset.mem_coe]
  have hspec := optionAMarks_spec hd ht0 ht_le hη0 hη1 hη'0 hη'_small h64
    hM'_ne hM'_sub hM'_sep hM'_norm
  refine ⟨?_, ?_⟩
  · intro δ hδ
    rw [hU_coe]
    obtain ⟨hU_ne, hU_sum⟩ := coveringNumber_biUnion_finset_toReal_le (Real.toNNReal (δ / 2)) M'
      (fun x ↦ (cluster x : Set (EuclideanSpace ℝ (Fin d))))
      fun x hx ↦ (hspec.2.1 x hx hδ).1
    refine ⟨hU_ne, hU_sum.trans ?_⟩
    calc ∑ x ∈ M', ((Metric.coveringNumber (Real.toNNReal (δ / 2))
            (cluster x : Set (EuclideanSpace ℝ (Fin d)))).toNat : ℝ)
      _ ≤ ∑ _x ∈ M', (euclidBallCovConst (d - 1) * max ((rA / δ) ^ (d - 1)) 1) :=
          Finset.sum_le_sum fun x hx ↦ (hspec.2.1 x hx hδ).2
      _ = (M'.card : ℝ) * (euclidBallCovConst (d - 1) * max ((rA / δ) ^ (d - 1)) 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  · intro Q hQ hrat
    have hcard : (U.card : ℝ) ≤ ∑ x ∈ M', ((cluster x).card : ℝ) := by
      rw [hU_eq]
      exact_mod_cast
        (Finset.card_biUnion_le : (M'.biUnion cluster).card ≤ ∑ x ∈ M', (cluster x).card)
    refine hcard.trans ?_
    calc ∑ x ∈ M', ((cluster x).card : ℝ)
      _ ≤ ∑ _x ∈ M', ((10 * (Q : ℝ) + 1) ^ (d - 1) * η' ^ (-t / 2)) :=
          Finset.sum_le_sum fun x hx ↦ hspec.2.2 hQ hrat x hx
      _ = (M'.card : ℝ) * ((10 * (Q : ℝ) + 1) ^ (d - 1) * η' ^ (-t / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]

/-- Any grid pair `(p₁, p₂)` generates a child line in `optionALines hd t η η' L'`. -/
theorem mem_optionALines_of_mem_grid {d : ℕ} (hd : 2 ≤ d) (t η η' : ℝ)
    (L' : AffineGrassmannian d 1) {p₁ p₂ : EuclideanSpace ℝ (Fin (d - 1))}
    (hp₁ : p₁ ∈ gridFinset (d - 1) (9 * η') (optionARadius d t η η' / 64))
    (hp₂ : p₂ ∈ gridFinset (d - 1) (9 * η') (optionARadius d t η η' / 64)) :
    centeredGraphChart d (by omega) L' (lineFrame (by omega) L') p₁ p₂ ∈
      optionALines hd t η η' L' := by
  classical
  dsimp [optionALines, optionAGrid]
  exact Finset.mem_image.mpr ⟨(p₁, p₂), Finset.mem_product.mpr ⟨hp₁, hp₂⟩, rfl⟩

/-- Every `L'' ∈ optionALines hd t η η' L'` has valid grid coordinates in `optionALineCoords`. -/
theorem optionALineCoords_mem_grid {d : ℕ} (hd : 2 ≤ d) (t η η' : ℝ)
    {L' L'' : AffineGrassmannian d 1} (hL'' : L'' ∈ optionALines hd t η η' L') :
    let p := optionALineCoords hd t η η' L' L''
    p.1 ∈ gridFinset (d - 1) (9 * η') (optionARadius d t η η' / 64) ∧
      p.2 ∈ gridFinset (d - 1) (9 * η') (optionARadius d t η η' / 64) ∧
      centeredGraphChart d (by omega) L' (lineFrame (by omega) L') p.1 p.2 = L'' :=
  optionALineCoords_spec hd t η η' hL''

/-- For `optionARadius d t η η' ≤ 32`, `optionALineCoords` inverts `centeredGraphChart` on the
Option (A) grid. -/
theorem optionALineCoords_centeredGraphChart {d : ℕ} (hd : 2 ≤ d) (t η η' : ℝ)
    (hrA : optionARadius d t η η' ≤ 32) (hg : 0 < 9 * η')
    (h9η : 9 * η' ≤ optionARadius d t η η' / 64)
    (L' : AffineGrassmannian d 1) {p₁ p₂ : EuclideanSpace ℝ (Fin (d - 1))}
    (hp₁ : p₁ ∈ gridFinset (d - 1) (9 * η') (optionARadius d t η η' / 64))
    (hp₂ : p₂ ∈ gridFinset (d - 1) (9 * η') (optionARadius d t η η' / 64)) :
    optionALineCoords hd t η η' L'
        (centeredGraphChart d (by omega) L' (lineFrame (by omega) L') p₁ p₂) = (p₁, p₂) := by
  have hd_sub1 : 1 ≤ d - 1 := by omega
  let ρ : ℝ := optionARadius d t η η' / 64
  have hρ_le : ρ ≤ 1 / 2 := by dsimp [ρ]; linarith
  have hL'' := mem_optionALines_of_mem_grid hd t η η' L' hp₁ hp₂
  obtain ⟨hq₁, hq₂, hq_eq⟩ := optionALineCoords_spec hd t η η' hL''
  have hsub := (gridFinset_spec (d - 1) hd_sub1 hg h9η).1
  have hmem_p : (p₁, p₂) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) (1 / 2) ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) (1 / 2) :=
    ⟨Metric.closedBall_subset_closedBall hρ_le (hsub hp₁),
      Metric.closedBall_subset_closedBall hρ_le (hsub hp₂)⟩
  have hmem_q : optionALineCoords hd t η η' L'
        (centeredGraphChart d (by omega) L' (lineFrame (by omega) L') p₁ p₂) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) (1 / 2) ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) (1 / 2) :=
    ⟨Metric.closedBall_subset_closedBall hρ_le (hsub hq₁),
      Metric.closedBall_subset_closedBall hρ_le (hsub hq₂)⟩
  have hbi := biLipschitzOnWith_centeredGraphChart d (by omega) L' (lineFrame (by omega) L') (1 / 2)
  have hdist := (biLipschitzOnWith_iff_dist.mp hbi) _ hmem_q _ hmem_p
  rw [hq_eq, dist_self, mul_zero] at hdist
  exact dist_le_zero.mp hdist.1

/-- Membership in `centeredGraphChart d hd L' (lineFrame hd L') p₁ p₂` in chart coordinates. -/
theorem mem_centeredGraphChart_iff {d : ℕ} (hd : 1 ≤ d) (L' : AffineGrassmannian d 1)
    (p₁ p₂ : EuclideanSpace ℝ (Fin (d - 1))) (z : EuclideanSpace ℝ (Fin d)) :
    z ∈ centeredGraphChart d hd L' (lineFrame hd L') p₁ p₂ ↔
      let w := (lineFrame hd L').symm (z - L'.basePoint)
      coordTailProj d hd w = p₂ + w ⟨0, hd⟩ • p₁ := by
  let U := lineFrame hd L'
  rw [centeredGraphChart_def, AffineGrassmannian.mem_translate_iff,
    AffineGrassmannian.mem_mapLinearIsometryEquiv_iff, graphAffineLine_def,
    AffineGrassmannian.mem_mkOfDirectionPoint_iff, graphDirSubmodule_def,
    Submodule.mem_span_singleton]
  set w := U.symm (z - L'.basePoint)
  constructor
  · rintro ⟨c, hc⟩
    have hc_eq : w - coordTailEmb d hd p₂ = c • graphUnitVec d hd p₁ := by
      simpa [w, U] using hc.symm
    have h0 : w ⟨0, hd⟩ = c * (Real.sqrt (1 + ‖p₁‖ ^ 2))⁻¹ := by
      have h := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, coordHeadVec d hd⟫_ℝ) hc_eq
      have hlhs : ⟪w - coordTailEmb d hd p₂, coordHeadVec d hd⟫_ℝ = w ⟨0, hd⟩ := by
        rw [inner_coordHeadVec_right, PiLp.sub_apply, coordTailEmb_apply_zero, sub_zero]
      have hch : (coordHeadVec d hd) ⟨0, hd⟩ = 1 := by
        rw [← inner_coordHeadVec_right d hd, real_inner_self_eq_norm_sq, norm_coordHeadVec, one_pow]
      have hrhs : ⟪c • graphUnitVec d hd p₁, coordHeadVec d hd⟫_ℝ =
          c * (Real.sqrt (1 + ‖p₁‖ ^ 2))⁻¹ := by
        rw [inner_coordHeadVec_right, PiLp.smul_apply, smul_eq_mul, graphUnitVec_def,
          PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, coordTailEmb_apply_zero, add_zero, hch,
          mul_one]
      exact hlhs.symm.trans (h.trans hrhs)
    have htail := congrArg (coordTailProj d hd) hc_eq
    simp only [map_sub, coordTailProj_coordTailEmb, map_smul, graphUnitVec_def, map_add,
      coordTailProj_coordHeadVec, zero_add] at htail
    rw [smul_smul, ← h0] at htail
    exact eq_add_of_sub_eq' htail
  · intro htail
    refine ⟨w ⟨0, hd⟩ * Real.sqrt (1 + ‖p₁‖ ^ 2), ?_⟩
    rw [graphUnitVec_def, smul_smul, mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', mul_one, smul_add]
    have hw : w = w ⟨0, hd⟩ • coordHeadVec d hd + coordTailEmb d hd (p₂ + w ⟨0, hd⟩ • p₁) := by
      conv_lhs => rw [eq_coordHeadVec_add_coordTailEmb d hd w, htail]
    conv_rhs => rw [hw, map_add, map_smul]
    abel

/-- Transported point `optionAPoint` belongs to `optionAMarks` whenever `x ∈ M'`. -/
theorem optionAMarks_mem_of_mem {d : ℕ} (hd : 2 ≤ d) (t η η' : ℝ)
    {L' L'' : AffineGrassmannian d 1} {M' : Finset (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M') :
    optionAPoint (by omega) L' x (optionALineCoords hd t η η' L' L'') ∈
      optionAMarks hd t η η' L' L'' M' := by
  classical
  dsimp [optionAMarks]
  exact Finset.mem_image_of_mem _ hx

/-- Existence of a `(9 * η')`-separated Option (A) mark subset near a single parent mark `x ∈ M'`
realizing the `η' ^ (-t / 2)` branching lower bound along orthogonal directions. -/
theorem optionAMarks_exists_separated_near_point {d : ℕ} (hd : 2 ≤ d) {t η η' : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hη'0 : 0 < η')
    (hη'_small : 576 * η' ^ (t / (2 * ((d - 1 : ℕ) : ℝ))) ≤ η)
    {L' : AffineGrassmannian d 1} {M' : Finset (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M') (hxL' : x ∈ L') (hxnorm : ‖x‖ ≤ 2 - 2 * η) :
    let rA : ℝ := optionARadius d t η η'
    let C := optionALines hd t η η' L'
    ∃ T : Finset (EuclideanSpace ℝ (Fin d)),
      (∀ y ∈ T, ∃ L'' ∈ C, y ∈ optionAMarks hd t η η' L' L'' M' ∧ dist y x ≤ (3 / 64) * rA) ∧
      Metric.IsSeparated (Real.toNNReal (9 * η') : ℝ≥0∞) (T : Set (EuclideanSpace ℝ (Fin d))) ∧
      (1 / (576 * Real.sqrt (max ((d - 1 : ℕ) : ℝ) 1)) ^ (d - 1)) *
        η' ^ (-t / 2) * η ^ (d - 1) ≤ (T.card : ℝ) := by
  classical
  intro rA C
  have hd1 : 1 ≤ d := by omega
  have hd_sub1 : 1 ≤ d - 1 := by omega
  have hd_sub1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hd_sub1
  have hη'1 : η' ≤ 1 := by
    have h1 : η' ^ (t / (2 * ((d - 1 : ℕ) : ℝ))) ≤ 1 / 576 := by linarith
    by_contra! hgt
    have hpow := Real.one_le_rpow hgt.le (by positivity : 0 ≤ t / (2 * ((d - 1 : ℕ) : ℝ)))
    linarith
  have hrA_le_η : rA ≤ η := by
    have hexp_nn : 0 ≤ 1 - t / (2 * ((d - 1 : ℕ) : ℝ)) := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact ht_le
    simpa [rA, optionARadius_eq] using
      mul_le_of_le_one_left hη0.le (Real.rpow_le_one hη'0.le hη'1 hexp_nn)
  have hrA_le_32 : rA ≤ 32 := by linarith
  let ρ : ℝ := rA / 64
  have h9η_le_ρ : 9 * η' ≤ ρ := by
    have hmul := mul_le_mul_of_nonneg_left hη'_small
      (Real.rpow_nonneg hη'0.le (1 - t / (2 * ((d - 1 : ℕ) : ℝ))))
    have hpow : η' ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) *
        η' ^ (t / (2 * ((d - 1 : ℕ) : ℝ))) = η' := by
      rw [← Real.rpow_add hη'0, sub_add_cancel, Real.rpow_one]
    have hrA_mul : η' ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) * η = rA := (optionARadius_eq ..).symm
    dsimp [ρ]; nlinarith
  have hρ_pos : 0 < ρ := by linarith
  let S₁ := optionAGrid d t η η'
  obtain ⟨hS₁_sub, hS₁_sep, hS₁_lb, _⟩ :=
    gridFinset_spec (d - 1) hd_sub1 (by positivity : 0 < 9 * η') h9η_le_ρ
  have hS₁_ne : S₁.Nonempty := by
    rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
    have hlb_pos : 0 < 1 / Real.sqrt (d - 1 : ℕ) ^ (d - 1) * (ρ / (9 * η')) ^ (d - 1) := by
      have hsqrt : 0 < Real.sqrt (d - 1 : ℕ) := Real.sqrt_pos.mpr hd_sub1_pos
      positivity
    exact lt_of_lt_of_le hlb_pos hS₁_lb
  obtain ⟨p₁, hp₁⟩ := hS₁_ne
  let U := lineFrame hd1 L'
  let τ : ℝ := ⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ
  let f : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) := fun p₂ ↦
    optionAPoint hd1 L' x (p₁, p₂)
  let T : Finset (EuclideanSpace ℝ (Fin d)) := S₁.image f
  have hf_iso : Isometry f := Isometry.of_dist_eq fun a b ↦ by
    dsimp [f, optionAPoint]
    rw [dist_add_left, dist_eq_norm, ← map_sub, U.norm_map, add_sub_add_left_eq_sub,
      ← map_sub, add_sub_add_right_eq_sub, (coordTailEmb d hd1).norm_map, dist_eq_norm]
  have hdiff_f : ∀ p₂ : EuclideanSpace ℝ (Fin (d - 1)),
      f p₂ - x = U (coordTailEmb d hd1 (p₂ + τ • p₁)) := fun p₂ ↦ by
    have hx_eq : x = L'.basePoint + τ • lineUnitDir L' :=
      (mem_line_iff_exists_smul_lineUnitDir L').mp hxL'
    have hlu : τ • lineUnitDir L' = U (τ • coordHeadVec d hd1) := by
      change τ • lineUnitDir L' = lineFrame hd1 L' (τ • coordHeadVec d hd1)
      rw [map_smul, lineFrame_coordHeadVec]
    rw [hlu] at hx_eq
    dsimp [f, optionAPoint, U]
    rw [map_add, ← add_assoc, ← hx_eq, add_sub_cancel_left]
  refine ⟨T, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨p₂, hp₂, rfl⟩
    let L'' := centeredGraphChart d hd1 L' U p₁ p₂
    have hL''_mem : L'' ∈ C := mem_optionALines_of_mem_grid hd t η η' L' hp₁ hp₂
    have hcoords := optionALineCoords_centeredGraphChart hd t η η' hrA_le_32
      (by positivity : 0 < 9 * η') h9η_le_ρ L' hp₁ hp₂
    have hy_mem : f p₂ ∈ optionAMarks hd t η η' L' L'' M' := by
      dsimp [f]; rw [← hcoords]
      exact optionAMarks_mem_of_mem hd t η η' hx
    have hτ : |τ| ≤ 2 := (abs_inner_lineUnitDir_le_norm hxL').trans (by linarith)
    have hp1n : ‖p₁‖ ≤ ρ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hS₁_sub (Finset.mem_coe.mpr hp₁)
    have hp2n : ‖p₂‖ ≤ ρ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hS₁_sub (Finset.mem_coe.mpr hp₂)
    have hdist : dist (f p₂) x ≤ (3 / 64) * rA := by
      rw [dist_eq_norm, hdiff_f p₂, U.norm_map, (coordTailEmb d hd1).norm_map]
      calc ‖p₂ + τ • p₁‖
        _ ≤ ‖p₂‖ + ‖τ • p₁‖ := norm_add_le _ _
        _ = ‖p₂‖ + |τ| * ‖p₁‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ρ + 2 * ρ := add_le_add hp2n (mul_le_mul hτ hp1n (norm_nonneg _) zero_le_two)
        _ = (3 / 64) * rA := by dsimp [ρ]; ring
    exact ⟨L'', hL''_mem, hy_mem, hdist⟩
  · rintro _ hy₁ _ hy₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₁) with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₂) with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h ↦ hne (congrArg f h)
    have hs := hS₁_sep (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab
    simpa [hf_iso.edist_eq] using hs
  · have hT_card : (T.card : ℝ) = (S₁.card : ℝ) := by
      dsimp [T]; rw [Finset.card_image_of_injective _ hf_iso.injective]
    have hrA_pos : 0 < rA := mul_pos (Real.rpow_pos_of_pos hη'0 _) hη0
    have hpow_eq : (rA / η') ^ (d - 1) = η' ^ (-t / 2) * η ^ (d - 1) := by
      have hdiv : rA / η' = η' ^ (-t / (2 * ((d - 1 : ℕ) : ℝ))) * η := by
        rw [show rA = η' ^ (1 - t / (2 * ((d - 1 : ℕ) : ℝ))) * η from optionARadius_eq ..]
        rw [mul_div_right_comm, ← Real.rpow_sub_one hη'0.ne']
        congr 2; ring
      rw [hdiv, mul_pow, ← Real.rpow_natCast (η' ^ _), ← Real.rpow_mul hη'0.le]
      congr 1; field_simp [hd_sub1_pos.ne']
    have hmax_d : max ((d - 1 : ℕ) : ℝ) 1 = ((d - 1 : ℕ) : ℝ) :=
      max_eq_left (by exact_mod_cast hd_sub1)
    have hrhs_eq : (1 / (576 * Real.sqrt (max ((d - 1 : ℕ) : ℝ) 1)) ^ (d - 1)) *
        η' ^ (-t / 2) * η ^ (d - 1) =
        (1 / Real.sqrt (d - 1 : ℕ) ^ (d - 1)) * (ρ / (9 * η')) ^ (d - 1) := by
      have h576 : (576 : ℝ) ^ (d - 1) = 9 ^ (d - 1) * 64 ^ (d - 1) := by
        rw [← mul_pow]; norm_num
      rw [hmax_d, mul_assoc, ← hpow_eq]
      simp only [one_div, mul_pow, div_pow]
      dsimp [ρ]; rw [div_pow, h576]
      simp only [mul_inv, div_eq_mul_inv]; ring
    rw [hT_card, hrhs_eq]
    exact hS₁_lb

end

end Papers.arxiv_2409_03678
