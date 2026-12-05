module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat-Minh Le-Phan, Phuoc Doan Nguyen,
   Hyo-Sung Ahn, Minh Hoang Trinh, "Bearing-Only Solution for Fermat-Weber Location Problem:
   Generalized Algorithms", arXiv:2410.18470 (v1), https://arxiv.org/abs/2410.18470v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18470.FiniteTimeControl

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Moving Beacons Translation Equivariance and Shared Trajectory Bounds

This module formalizes the moving-beacons translation analysis of Section 3.2 of Le-Phan,
Nguyen, Ahn, and Trinh (`arXiv:2410.18470v1`, `lines 533-546`) together with shared Lipschitz,
absolute-continuity, and bearing-sum convergence lemmas used across Theorems 4–9 and Lemma 6:

1. **Moving beacons translation equivariance (`lines 538-546`)**:
   - `BeaconConfig.translate`: translating all beacons by `shift ∈ ℝ^d` preserves `3 ≤ n`,
     distinctness, positive weights, and non-collinearity.
   - `BeaconConfig.translate_fermatWeberPoint`: the unique Fermat–Weber point of
     `cfg.translate shift` equals `cfg.fermatWeberPoint hsub + shift`.
   - `BeaconConfig.hasDerivAt_movingFermatWeberPoint`: when beacons translate along `c(t)` with
     velocity `c'(t) = v*(t)`, the moving Fermat–Weber point satisfies `p*'(t) = v*(t)`.
2. **Shared Lipschitz, L¹, and convergence lemmas**:
   - `norm_le_sum_abs_ofLp`, `inner_le_sum_abs_mul_of_coord_le`.
   - `BeaconConfig.norm_bearing_sub_bearing_le_of_dist_ge`,
     `BeaconConfig.norm_gradControl_sub_le_of_dist_ge`.
   - `BeaconConfig.abs_bearingLyap_sub_le`,
     `BeaconConfig.isAbsolutelyContinuousOn_bearingLyap_of_lipschitzOn`.
   - `BeaconConfig.tendsto_sub_eq_zero_of_gradControl_tendsto_zero`.

## Main declarations

- `Papers.arxiv_2410_18470.BeaconConfig.translate`
- `Papers.arxiv_2410_18470.BeaconConfig.translate_subgradientCondition_iff`
- `Papers.arxiv_2410_18470.BeaconConfig.translate_fermatWeberPoint`
- `Papers.arxiv_2410_18470.BeaconConfig.hasDerivAt_movingFermatWeberPoint`
- `Papers.arxiv_2410_18470.BeaconConfig.norm_gradControl_sub_le_of_dist_ge`
- `Papers.arxiv_2410_18470.BeaconConfig.abs_bearingLyap_sub_le`
- `Papers.arxiv_2410_18470.BeaconConfig.isAbsolutelyContinuousOn_bearingLyap_of_lipschitzOn`
- `Papers.arxiv_2410_18470.BeaconConfig.tendsto_sub_eq_zero_of_gradControl_tendsto_zero`

## Source correspondence

- `autosam.tex`:
  - Section 3.2 (`lines 533-546`, Eqs. `(21)`–`(22)`): `BeaconConfig.translate`,
    `BeaconConfig.translate_cost`, `BeaconConfig.translate_bearing`,
    `BeaconConfig.translate_gradControl`, `BeaconConfig.translate_fermatWeberPoint`,
    `BeaconConfig.hasDerivAt_movingFermatWeberPoint`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2410_18470

section NormHelpers

/-- Euclidean norm is bounded above by the coordinatewise `ℓ¹` norm. -/
theorem norm_le_sum_abs_ofLp {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ‖z‖ ≤ ∑ j : Fin d, |z.ofLp j| := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  calc
    ∑ j : Fin d, ‖z.ofLp j‖ ^ 2
        = ∑ j : Fin d, |z.ofLp j| ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs]
    _ ≤ (∑ j : Fin d, |z.ofLp j|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

/-- Hölder `ℓ¹`–`ℓ^∞` pairing bound `⟪z, v⟫ ≤ (∑ j, |z_j|) * η` when `‖v‖_∞ ≤ η`. -/
theorem inner_le_sum_abs_mul_of_coord_le {d : ℕ} (z v : EuclideanSpace ℝ (Fin d)) {η : ℝ}
    (hv : ∀ j : Fin d, |v.ofLp j| ≤ η) :
    ⟪z, v⟫_ℝ ≤ (∑ j : Fin d, |z.ofLp j|) * η := by
  rw [PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  have h1 : v.ofLp j * z.ofLp j ≤ |v.ofLp j| * |z.ofLp j| := by
    rw [← abs_mul]; exact le_abs_self _
  have h2 : |v.ofLp j| * |z.ofLp j| ≤ η * |z.ofLp j| :=
    mul_le_mul_of_nonneg_right (hv j) (abs_nonneg _)
  linarith [show η * |z.ofLp j| = |z.ofLp j| * η by ring]

end NormHelpers

namespace BeaconConfig

variable {d n : ℕ} (cfg : BeaconConfig d n)

/-! ### Moving Beacons Translation Equivariance (`autosam.tex`, lines 533–546) -/

/-- Translating all beacon positions by a common displacement `shift ∈ ℝ^d` preserves beacon
distinctness, positive weights, and non-collinearity (`autosam.tex`, lines 538–546). -/
@[expose] def translate (shift : EuclideanSpace ℝ (Fin d)) : BeaconConfig d n where
  three_le_n := cfg.three_le_n
  pos i := cfg.pos i + shift
  pos_injective _ _ h := cfg.pos_injective (add_right_cancel h)
  weight := cfg.weight
  weight_pos := cfg.weight_pos
  not_collinear hcol := by
    apply cfg.not_collinear
    let i₀ : Fin n := ⟨0, by have := cfg.three_le_n; omega⟩
    rw [collinear_iff_of_mem (p₀ := cfg.pos i₀ + shift) (Set.mem_range_self i₀)] at hcol
    rw [collinear_iff_of_mem (p₀ := cfg.pos i₀) (Set.mem_range_self i₀)]
    obtain ⟨v, hv⟩ := hcol
    refine ⟨v, ?_⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨r, hr⟩ := hv (cfg.pos i + shift) ⟨i, rfl⟩
    refine ⟨r, ?_⟩
    simp only [vadd_eq_add] at hr ⊢
    rw [← add_assoc] at hr
    exact add_right_cancel hr

@[simp]
theorem translate_pos (shift : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (cfg.translate shift).pos i = cfg.pos i + shift := rfl

@[simp]
theorem translate_weight (shift : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (cfg.translate shift).weight i = cfg.weight i := rfl

/-- Translation equivariance of the Fermat–Weber cost: `f_{p + shift}(p) = f(p - shift)`. -/
@[simp]
theorem translate_cost (shift p : EuclideanSpace ℝ (Fin d)) :
    (cfg.translate shift).cost p = cfg.cost (p - shift) := by
  simp only [cost_def, translate_pos, translate_weight]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; exact show ‖p - (cfg.pos i + shift)‖ = ‖p - shift - cfg.pos i‖ by congr 1; abel

/-- Translation equivariance of relative displacement: `z_i^{shift}(p) = z_i(p - shift)`. -/
@[simp]
theorem translate_disp (shift p : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (cfg.translate shift).disp p i = cfg.disp (p - shift) i := by
  simp only [disp_def, translate_pos]; abel

/-- Translation equivariance of beacon distances: `d_i^{shift}(p) = d_i(p - shift)`. -/
@[simp]
theorem translate_distTo (shift p : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (cfg.translate shift).distTo p i = cfg.distTo (p - shift) i := by
  simp only [distTo_def, translate_pos]; congr 1; abel

/-- Translation equivariance of bearing vectors: `g_i^{shift}(p) = g_i(p - shift)`. -/
@[simp]
theorem translate_bearing (shift p : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (cfg.translate shift).bearing p i = cfg.bearing (p - shift) i := by
  simp only [bearing_def, translate_distTo, translate_disp]

/-- Translation equivariance of the weighted bearing sum:
`gradControl_{p + shift}(p) = gradControl(p - shift)`. -/
@[simp]
theorem translate_gradControl (shift p : EuclideanSpace ℝ (Fin d)) :
    (cfg.translate shift).gradControl p = cfg.gradControl (p - shift) := by
  simp only [gradControl_def, translate_weight, translate_bearing]

/-- The non-dominance subgradient condition is invariant under common translation of beacons. -/
theorem translate_subgradientCondition_iff (shift : EuclideanSpace ℝ (Fin d)) :
    (cfg.translate shift).SubgradientCondition ↔ cfg.SubgradientCondition := by
  simp only [subgradientCondition_def, translate_weight, translate_pos, translate_bearing,
    add_sub_cancel_right]

/-- The unique Fermat–Weber point of `cfg.translate shift` is `p* + shift`
(`autosam.tex`, lines 538–546). -/
theorem translate_fermatWeberPoint (hsub : cfg.SubgradientCondition)
    (shift : EuclideanSpace ℝ (Fin d)) :
    (cfg.translate shift).fermatWeberPoint
        ((cfg.translate_subgradientCondition_iff shift).mpr hsub) =
      cfg.fermatWeberPoint hsub + shift := by
  symm
  refine (cfg.translate shift).eq_fermatWeberPoint_of_isMinOn
    ((cfg.translate_subgradientCondition_iff shift).mpr hsub) fun q _ ↦ ?_
  rw [Set.mem_ofPred_eq, translate_cost, translate_cost, add_sub_cancel_right]
  exact cfg.fermatWeberPoint_isMinOn hsub (Set.mem_univ (q - shift))

/-- When beacons translate along `c(t)` with velocity `c'(t) = v*(t)`, the moving Fermat–Weber
point `p*(t) = p*(0) + c(t)` satisfies `p*'(t) = v*(t)` (`autosam.tex`, line 546). -/
theorem hasDerivAt_movingFermatWeberPoint (hsub : cfg.SubgradientCondition)
    {c : ℝ → EuclideanSpace ℝ (Fin d)} {vStar : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hc : HasDerivAt c vStar t) :
    HasDerivAt
      (fun s ↦ (cfg.translate (c s)).fermatWeberPoint
        ((cfg.translate_subgradientCondition_iff (c s)).mpr hsub))
      vStar t := by
  have hfn :
      (fun s ↦ (cfg.translate (c s)).fermatWeberPoint
        ((cfg.translate_subgradientCondition_iff (c s)).mpr hsub)) =
      (fun s ↦ cfg.fermatWeberPoint hsub + c s) :=
    funext fun s ↦ cfg.translate_fermatWeberPoint hsub (c s)
  rw [hfn]; exact hc.const_add (cfg.fermatWeberPoint hsub)

/-! ### Shared Lipschitz, Absolute Continuity, and Coercivity Helpers -/

/-- Uniform Lipschitz bound on `cfg.bearing · i` at distance `≥ ε` from beacon `i`. -/
theorem norm_bearing_sub_bearing_le_of_dist_ge {ε : ℝ} (hε : 0 < ε)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ε ≤ cfg.distTo x i)
    (hy : ∀ i, ε ≤ cfg.distTo y i) (i : Fin n) :
    ‖cfg.bearing x i - cfg.bearing y i‖ ≤ (2 / ε) * ‖x - y‖ := by
  have hdx_pos : 0 < cfg.distTo x i := lt_of_lt_of_le hε (hx i)
  have hdy_pos : 0 < cfg.distTo y i := lt_of_lt_of_le hε (hy i)
  have hsplit : cfg.bearing x i - cfg.bearing y i =
      ((cfg.distTo x i)⁻¹ - (cfg.distTo y i)⁻¹) • cfg.disp x i +
        (cfg.distTo y i)⁻¹ • (cfg.disp x i - cfg.disp y i) := by
    rw [bearing_def, bearing_def, sub_smul, smul_sub]; abel
  have hdiff_inv : |(cfg.distTo x i)⁻¹ - (cfg.distTo y i)⁻¹| * cfg.distTo x i =
      |cfg.distTo y i - cfg.distTo x i| / cfg.distTo y i := by
    have heq : (cfg.distTo x i)⁻¹ - (cfg.distTo y i)⁻¹ =
        (cfg.distTo y i - cfg.distTo x i) / (cfg.distTo x i * cfg.distTo y i) := by
      field_simp [hdx_pos.ne', hdy_pos.ne']
    rw [heq, abs_div, abs_of_pos (mul_pos hdx_pos hdy_pos)]
    field_simp [hdx_pos.ne', hdy_pos.ne']
  have hdist_diff : |cfg.distTo y i - cfg.distTo x i| ≤ ‖x - y‖ := by
    rw [distTo_def, distTo_def]
    have h1 := abs_norm_sub_norm_le (cfg.pos i - y) (cfg.pos i - x)
    have hsub : (cfg.pos i - y) - (cfg.pos i - x) = x - y := by abel
    rwa [hsub] at h1
  have hdisp_diff : ‖(cfg.pos i - x) - cfg.disp y i‖ = ‖x - y‖ := by
    rw [disp_def]
    have hsub : (cfg.pos i - x) - (cfg.pos i - y) = y - x := by abel
    rw [hsub, norm_sub_rev]
  calc
    ‖cfg.bearing x i - cfg.bearing y i‖
        ≤ ‖((cfg.distTo x i)⁻¹ - (cfg.distTo y i)⁻¹) • cfg.disp x i‖ +
            ‖(cfg.distTo y i)⁻¹ • (cfg.disp x i - cfg.disp y i)‖ := by
          rw [hsplit]; exact norm_add_le _ _
    _ = |cfg.distTo y i - cfg.distTo x i| / cfg.distTo y i +
          (cfg.distTo y i)⁻¹ * ‖x - y‖ := by
          rw [norm_smul, Real.norm_eq_abs, disp_def, ← distTo_def, hdiff_inv,
            norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hdy_pos, hdisp_diff]
    _ ≤ ‖x - y‖ / ε + ε⁻¹ * ‖x - y‖ := by gcongr <;> exact hy i
    _ = (2 / ε) * ‖x - y‖ := by ring

/-- Uniform Lipschitz bound on `cfg.gradControl` at distance `≥ ε` from all beacons. -/
theorem norm_gradControl_sub_le_of_dist_ge {ε : ℝ} (hε : 0 < ε)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ε ≤ cfg.distTo x i)
    (hy : ∀ i, ε ≤ cfg.distTo y i) :
    ‖cfg.gradControl x - cfg.gradControl y‖ ≤
      ((∑ i : Fin n, cfg.weight i) * (2 / ε)) * ‖x - y‖ := by
  rw [gradControl_def, gradControl_def, ← Finset.sum_sub_distrib]
  calc
    ‖∑ i : Fin n, (cfg.weight i • cfg.bearing x i - cfg.weight i • cfg.bearing y i)‖
        ≤ ∑ i : Fin n, ‖cfg.weight i • (cfg.bearing x i - cfg.bearing y i)‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by rw [smul_sub])
    _ = ∑ i : Fin n, cfg.weight i * ‖cfg.bearing x i - cfg.bearing y i‖ :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (cfg.weight_pos i).le]
    _ ≤ ∑ i : Fin n, cfg.weight i * ((2 / ε) * ‖x - y‖) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (cfg.norm_bearing_sub_bearing_le_of_dist_ge hε hx hy i)
              (cfg.weight_pos i).le
    _ = ((∑ i : Fin n, cfg.weight i) * (2 / ε)) * ‖x - y‖ := by rw [← Finset.sum_mul]; ring

/-- Global Lipschitz bound on `cfg.bearingLyap pStar`, valid everywhere on `ℝ^d`. -/
theorem abs_bearingLyap_sub_le (pStar x y : EuclideanSpace ℝ (Fin d)) :
    |cfg.bearingLyap pStar x - cfg.bearingLyap pStar y| ≤
      (2 * ∑ i : Fin n, cfg.weight i) * ‖x - y‖ := by
  rw [cfg.bearingLyap_eq_sum_norm_sub_inner pStar x,
    cfg.bearingLyap_eq_sum_norm_sub_inner pStar y, ← Finset.sum_sub_distrib]
  calc
    |∑ i : Fin n,
        (cfg.weight i * (‖cfg.pos i - x‖ - ⟪cfg.pos i - x, cfg.bearing pStar i⟫_ℝ) -
          cfg.weight i * (‖cfg.pos i - y‖ - ⟪cfg.pos i - y, cfg.bearing pStar i⟫_ℝ))|
        ≤ ∑ i : Fin n,
            |cfg.weight i * ((‖cfg.pos i - x‖ - ‖cfg.pos i - y‖) -
              ⟪y - x, cfg.bearing pStar i⟫_ℝ)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
          have hsub_in : ⟪cfg.pos i - x, cfg.bearing pStar i⟫_ℝ -
              ⟪cfg.pos i - y, cfg.bearing pStar i⟫_ℝ = ⟪y - x, cfg.bearing pStar i⟫_ℝ := by
            rw [← inner_sub_left]; congr 1; abel
          congr 1; linear_combination -cfg.weight i * hsub_in
    _ ≤ ∑ i : Fin n, cfg.weight i * (2 * ‖x - y‖) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_of_pos (cfg.weight_pos i)]
          refine mul_le_mul_of_nonneg_left ?_ (cfg.weight_pos i).le
          have h1 : |‖cfg.pos i - x‖ - ‖cfg.pos i - y‖| ≤ ‖x - y‖ := by
            have h := abs_norm_sub_norm_le (cfg.pos i - x) (cfg.pos i - y)
            have hsub : (cfg.pos i - x) - (cfg.pos i - y) = y - x := by abel
            rw [hsub] at h; exact h.trans_eq (norm_sub_rev y x)
          have h2 : |⟪y - x, cfg.bearing pStar i⟫_ℝ| ≤ ‖x - y‖ := by
            have h := abs_real_inner_le_norm (y - x) (cfg.bearing pStar i)
            rw [norm_sub_rev] at h
            exact h.trans (mul_le_of_le_one_right (norm_nonneg _) (cfg.norm_bearing_le_one pStar i))
          exact (abs_sub _ _).trans (by linarith)
    _ = (2 * ∑ i : Fin n, cfg.weight i) * ‖x - y‖ := by rw [← Finset.sum_mul]; ring

/-- Continuity of `t ↦ cfg.bearingLyap pStar (δ t)` on `S` from continuity of `δ` on `S`. -/
theorem continuousOn_bearingLyap_comp {S : Set ℝ} (pStar : EuclideanSpace ℝ (Fin d))
    {δ : ℝ → EuclideanSpace ℝ (Fin d)} (hδ : ContinuousOn δ S) :
    ContinuousOn (fun t ↦ cfg.bearingLyap pStar (δ t)) S := by
  rw [Metric.continuousOn_iff] at hδ ⊢
  intro t ht ε hε
  let L := 2 * ∑ i : Fin n, cfg.weight i
  have hL_pos : 0 < L + 1 := by
    have : 0 ≤ L := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ (cfg.weight_pos i).le)
    linarith
  obtain ⟨r, hr_pos, hr⟩ := hδ t ht (ε / (L + 1)) (div_pos hε hL_pos)
  refine ⟨r, hr_pos, fun u hu hut ↦ ?_⟩
  have hdu := hr u hu hut
  rw [dist_eq_norm] at hdu
  rw [Real.dist_eq]
  calc
    |cfg.bearingLyap pStar (δ u) - cfg.bearingLyap pStar (δ t)|
        ≤ L * ‖δ u - δ t‖ := cfg.abs_bearingLyap_sub_le pStar (δ u) (δ t)
    _ ≤ (L + 1) * ‖δ u - δ t‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdu hL_pos
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

/-- Absolute continuity of `t ↦ cfg.bearingLyap pStar (δ t)` on `[0, T]` along a Lipschitz path. -/
theorem isAbsolutelyContinuousOn_bearingLyap_of_lipschitzOn
    (pStar : EuclideanSpace ℝ (Fin d)) {δ : ℝ → EuclideanSpace ℝ (Fin d)}
    {M T : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (hlip : LipschitzOnWith ⟨M, hM⟩ δ (Set.Icc 0 T)) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ cfg.bearingLyap pStar (δ t)) 0 T := by
  let L_V := 2 * ∑ i : Fin n, cfg.weight i
  have hL_V_nn : 0 ≤ L_V :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ (cfg.weight_pos i).le)
  let K_V : ℝ≥0 := ⟨L_V * M, mul_nonneg hL_V_nn hM⟩
  have hlip_V : LipschitzOnWith K_V (fun t ↦ cfg.bearingLyap pStar (δ t)) (Set.Icc 0 T) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t₁ ht₁ t₂ ht₂
    rw [Real.dist_eq]
    have h2 := (lipschitzOnWith_iff_dist_le_mul.mp hlip) t₁ ht₁ t₂ ht₂
    rw [dist_eq_norm, Real.dist_eq] at h2
    calc
      |cfg.bearingLyap pStar (δ t₁) - cfg.bearingLyap pStar (δ t₂)|
          ≤ L_V * ‖δ t₁ - δ t₂‖ := cfg.abs_bearingLyap_sub_le pStar (δ t₁) (δ t₂)
      _ ≤ L_V * (M * |t₁ - t₂|) := mul_le_mul_of_nonneg_left h2 hL_V_nn
      _ = (K_V : ℝ) * |t₁ - t₂| := by
          change L_V * (M * |t₁ - t₂|) = (L_V * M) * |t₁ - t₂|; ring
  obtain ⟨v, hv, hrep, _⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn hT.le hlip_V
  exact ⟨v, hv, hrep⟩

/-- Convergence `δ(t) - p* → 0` deduced from uniform boundedness of `‖δ(t) - p*‖` and
`cfg.gradControl (δ(t)) → 0`. -/
theorem tendsto_sub_eq_zero_of_gradControl_tendsto_zero [NeZero d]
    {pStar : EuclideanSpace ℝ (Fin d)} (hne₀ : ∀ i, pStar ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {δ : ℝ → EuclideanSpace ℝ (Fin d)} {M_rad : ℝ}
    (hδ_bound : ∀ t ≥ 0, ‖δ t - pStar‖ ≤ M_rad)
    (hs_tendsto : Tendsto (fun t ↦ cfg.gradControl (δ t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ δ t - pStar) atTop (𝓝 0) := by
  let lMin := (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue
  let dMax := cfg.maxEqDist pStar
  have hlMin_pos : 0 < lMin := (cfg.posDef_eqProjMatrix hne₀).minEigenvalue_pos
  have hdMax_pos : 0 < dMax :=
    lt_of_lt_of_le (cfg.minEqDist_pos hne₀) (cfg.minEqDist_le_maxEqDist pStar)
  have hM_rad_nn : 0 ≤ M_rad := le_trans (norm_nonneg _) (hδ_bound 0 le_rfl)
  have hV₀_tendsto : Tendsto (fun t ↦ cfg.bearingLyap pStar (δ t)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun t ↦ M_rad * ‖cfg.gradControl (δ t)‖)
      (Eventually.of_forall fun t ↦ cfg.bearingLyap_nonneg pStar (δ t))
      (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩) ?_
    · have hdiff := cfg.bearingLyap_sub_eqBearingLyap heq (δ t)
      rw [← gradControl_def] at hdiff
      have heq_nonpos := cfg.eqBearingLyap_nonpos pStar (δ t)
      have hcs : -⟪δ t - pStar, cfg.gradControl (δ t)⟫_ℝ ≤
          ‖δ t - pStar‖ * ‖cfg.gradControl (δ t)‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have hmul : ‖δ t - pStar‖ * ‖cfg.gradControl (δ t)‖ ≤
          M_rad * ‖cfg.gradControl (δ t)‖ :=
        mul_le_mul_of_nonneg_right (hδ_bound t ht) (norm_nonneg _)
      linarith
    · simpa [mul_zero] using (tendsto_const_nhds (x := M_rad)).mul hs_tendsto.norm
  have hsq_tendsto : Tendsto (fun t ↦ ‖δ t - pStar‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun t ↦ (2 * (M_rad + dMax) / lMin) * cfg.bearingLyap pStar (δ t))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩) ?_
    · have hcor := cfg.cor1a_bearingLyap_ge hne₀ (δ t)
      have hden : 2 * (‖δ t - pStar‖ + dMax) ≤ 2 * (M_rad + dMax) := by linarith [hδ_bound t ht]
      have h1 : (lMin * ‖δ t - pStar‖ ^ 2) / (2 * (M_rad + dMax)) ≤
          cfg.bearingLyap pStar (δ t) :=
        (div_le_div_of_nonneg_left (mul_nonneg hlMin_pos.le (sq_nonneg _))
          (by positivity) hden).trans hcor
      rw [div_le_iff₀ (by positivity)] at h1
      rw [div_mul_eq_mul_div, le_div_iff₀' hlMin_pos]
      linarith
    · simpa [mul_zero] using
        (tendsto_const_nhds (x := 2 * (M_rad + dMax) / lMin)).mul hV₀_tendsto
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_tendsto.sqrt

end BeaconConfig

end Papers.arxiv_2410_18470
