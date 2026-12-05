module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Phuoc Hai, Felipe Lara, Boris S.
   Mordukhovich, "Regular Subgradients of Marginal Functions with Applications to Calculus and
   Bilevel Programming", arXiv:2405.20737, https://arxiv.org/abs/2405.20737. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.20737/README.md.
-/

public import Papers.arxiv_2405_20737.EpigraphBridges

import PaperLib.Optimization.VariationalAnalysis.FabianSeparableReduction
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Asplund Space Normal-Cone Intersection Calculus

This module establishes the general Asplund-space Mordukhovich normal-cone intersection rule
for locally closed sets under sequential normal compactness (`IsSNCAt`) and singular qualification,
supporting Section 6 of Le Phuoc Hai, Felipe Lara, and Boris S. Mordukhovich, *Regular
Subgradients of Marginal Functions with Applications to Calculus and Bilevel Programming*
(`arXiv:2405.20737`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2405.20737».mordukhovichNormalCone_inter_subset`

## Source correspondence

- Section 6, Lemma 6.5 (normal-cone intersection step for inequality constraints):
  `mordukhovichNormalCone_inter_subset`.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal Pointwise

namespace Papers.arxiv_2405_20737


section AsplundIntersection

private noncomputable def pairDual {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : StrongDual ℝ E) (c : ℝ) : StrongDual ℝ (E × ℝ) :=
  ξ.comp (ContinuousLinearMap.fst ℝ E ℝ) + c • ContinuousLinearMap.snd ℝ E ℝ

private lemma pairDual_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : StrongDual ℝ E) (c : ℝ) (p : E × ℝ) : pairDual ξ c p = ξ p.1 + c * p.2 := rfl

private lemma pairDual_eq_self {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ζ : StrongDual ℝ (E × ℝ)) :
    pairDual (ζ.comp (ContinuousLinearMap.inl ℝ E ℝ)) (ζ (0, 1)) = ζ := by
  refine ContinuousLinearMap.ext fun ⟨x, t⟩ ↦ ?_
  conv_rhs => rw [show (x, t) = (x, (0 : ℝ)) + t • ((0 : E), (1 : ℝ)) by ext <;> simp]
  simp only [pairDual_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    map_add, map_smul, smul_eq_mul, mul_comm]

private lemma norm_pairDual_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : StrongDual ℝ E) (c : ℝ) : ‖pairDual ξ c‖ ≤ ‖ξ‖ + |c| :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ by
    rw [pairDual_apply]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, Real.norm_eq_abs c]
    linarith [(ξ.le_opNorm p.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg ξ)),
      mul_le_mul_of_nonneg_left (norm_snd_le p) (abs_nonneg c)]

private lemma norm_fst_le_pairDual {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : StrongDual ℝ E) (c : ℝ) : ‖ξ‖ ≤ ‖pairDual ξ c‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
    simpa [pairDual_apply, Prod.norm_def] using (pairDual ξ c).le_opNorm (x, (0 : ℝ))

private lemma abs_snd_le_pairDual {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : StrongDual ℝ E) (c : ℝ) : |c| ≤ ‖pairDual ξ c‖ := by
  simpa [pairDual_apply, Prod.norm_def, Real.norm_eq_abs] using
    (pairDual ξ c).le_opNorm ((0 : E), (1 : ℝ))

private lemma opNorm_le_of_le_mul_norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ : StrongDual ℝ E} {C : ℝ} (hC : 0 ≤ C) (h : ∀ v : E, ξ v ≤ C * ‖v‖) : ‖ξ‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by have h' := h (-v); rw [ξ.map_neg, norm_neg] at h'; linarith, h v⟩

private lemma max_sq_le_add_sq (a b : ℝ) : max a b ^ 2 ≤ a ^ 2 + b ^ 2 := by
  rcases max_choice a b with h | h <;> rw [h] <;> nlinarith [sq_nonneg a, sq_nonneg b]

private lemma lsc_closedBall_ereal_inter {α : Type*} [TopologicalSpace α] {s : Set α}
    (hs : IsClosed s) {h : α → ℝ} (hh : Continuous h)
    {Φ : α → EReal} (hΦ_in : ∀ u ∈ s, Φ u = (h u : EReal))
    (hΦ_out : ∀ u ∉ s, Φ u = ⊤) : LowerSemicontinuous Φ := fun u a ha ↦ by
  change a < Φ u at ha
  by_cases hu : u ∈ s
  · rw [hΦ_in u hu] at ha
    obtain ⟨b, hab, hb⟩ : ∃ b : ℝ, a < (b : EReal) ∧ b < h u := by
      cases a using EReal.rec with
      | bot => exact ⟨h u - 1, EReal.bot_lt_coe _, by linarith⟩
      | top => exact False.elim (not_top_lt ha)
      | coe a₀ =>
        rw [EReal.coe_lt_coe_iff] at ha
        exact ⟨(a₀ + h u) / 2, EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
    filter_upwards [hh.continuousAt.eventually (Ioi_mem_nhds hb)] with y hy
    change a < Φ y
    by_cases hy_mem : y ∈ s
    · rw [hΦ_in y hy_mem]; exact hab.trans (EReal.coe_lt_coe_iff.2 hy)
    · rw [hΦ_out y hy_mem]; exact hab.trans (EReal.coe_lt_top b)
  · filter_upwards [hs.isOpen_compl.mem_nhds hu] with y hy
    change a < Φ y; rw [hΦ_out y hy]; rwa [hΦ_out u hu] at ha

private lemma continuous_of_norm_equiv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {N : Y → ℝ} {c₂ : ℝ} (hc₂ : 0 < c₂) (hN_ub : ∀ y : Y, N y ≤ c₂ * ‖y‖)
    (hN_smul : ∀ c : ℝ, ∀ y : Y, N (c • y) = |c| * N y)
    (hN_add : ∀ y₁ y₂ : Y, N (y₁ + y₂) ≤ N y₁ + N y₂) : Continuous N :=
  (LipschitzWith.of_dist_le_mul (K := ⟨c₂, hc₂.le⟩) fun x y ↦ by
    change dist (N x) (N y) ≤ c₂ * dist x y; rw [Real.dist_eq, dist_eq_norm, abs_le]
    have h1 : N x ≤ N y + N (x - y) := by simpa [add_sub_cancel] using hN_add y (x - y)
    have h2 : N y ≤ N x + N (y - x) := by simpa [add_sub_cancel] using hN_add x (y - x)
    have hneg : N (y - x) = N (x - y) := by
      rw [show y - x = (-1 : ℝ) • (x - y) by simp, hN_smul]; simp
    rw [hneg] at h2
    exact ⟨by linarith [hN_ub (x - y)], by linarith [hN_ub (x - y)]⟩).continuous

private lemma norm_fderiv_sq_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {N : Y → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hN_equiv : ∀ y : Y, c₁ * ‖y‖ ≤ N y ∧ N y ≤ c₂ * ‖y‖)
    (hN_smul : ∀ c : ℝ, ∀ y : Y, N (c • y) = |c| * N y)
    (hN_add : ∀ y₁ y₂ : Y, N (y₁ + y₂) ≤ N y₁ + N y₂)
    (hN_diff : ∀ y : Y, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) y) (y : Y) :
    ‖fderiv ℝ (fun z ↦ (N z) ^ 2) y‖ ≤ 2 * c₂ * N y := by
  have hN_nn : ∀ z, 0 ≤ N z := fun z ↦
    (mul_nonneg hc₁.le (norm_nonneg z)).trans (hN_equiv z).1
  refine opNorm_le_of_le_mul_norm (by nlinarith [hN_nn y]) fun v ↦ ?_
  let L := fderiv ℝ (fun z ↦ (N z) ^ 2) y
  have h1 : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have h2 : HasFDerivAt (fun z ↦ (N z) ^ 2) L (y + (0 : ℝ) • v) := by
    simpa [L] using (hN_diff y).hasFDerivAt
  have hderiv : HasDerivAt (fun t : ℝ ↦ (N (y + t • v)) ^ 2) (L v) 0 := by
    have h := h2.comp_hasDerivAt (0 : ℝ) h1
    exact h
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * ((N (y + t • v)) ^ 2 - (N y) ^ 2)) (𝓝[>] 0)
      (𝓝 (L v)) := by simpa [smul_eq_mul] using hderiv.tendsto_slope_zero_right
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ * ((N (y + t • v)) ^ 2 - (N y) ^ 2) ≤ 2 * N y * N v + t * (N v) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have htri := (hN_add y (t • v)).trans_eq (by rw [hN_smul, abs_of_pos ht])
    have hsq := pow_le_pow_left₀ (hN_nn _) htri 2
    have hsub : (N (y + t • v)) ^ 2 - (N y) ^ 2 ≤ t * (2 * N y * N v + t * (N v) ^ 2) := by
      nlinarith
    simpa [inv_mul_cancel_left₀ ht.ne'] using mul_le_mul_of_nonneg_left hsub (inv_nonneg.2 ht.le)
  have hlim : Tendsto (fun t : ℝ ↦ 2 * N y * N v + t * (N v) ^ 2) (𝓝[>] 0)
      (𝓝 (2 * N y * N v)) := by
    have h0 : Tendsto (fun t : ℝ ↦ t * (N v) ^ 2) (𝓝[>] 0) (𝓝 (0 * (N v) ^ 2)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const ((N v) ^ 2)
    simpa using (tendsto_const_nhds (x := 2 * N y * N v)).add h0
  nlinarith [le_of_tendsto_of_tendsto hslope hlim hbound, hN_nn y, (hN_equiv v).2]

private lemma fderiv_sq_apply_self {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {N : Y → ℝ} (hN_smul : ∀ c : ℝ, ∀ y : Y, N (c • y) = |c| * N y)
    (hN_diff : ∀ y : Y, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) y) (y : Y) :
    fderiv ℝ (fun z ↦ (N z) ^ 2) y y = 2 * (N y) ^ 2 := by
  let L := fderiv ℝ (fun z ↦ (N z) ^ 2) y
  have hs : HasDerivAt (fun t : ℝ ↦ t • y) y (1 : ℝ) := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
  have hd : HasFDerivAt (fun z ↦ (N z) ^ 2) L ((1 : ℝ) • y) := by
    simpa [L, one_smul] using (hN_diff y).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ ↦ (N (t • y)) ^ 2) (L y) 1 := by
    have h := hd.comp_hasDerivAt (1 : ℝ) hs
    exact h
  rw [show (fun t : ℝ ↦ (N (t • y)) ^ 2) = fun t : ℝ ↦ t ^ 2 * (N y) ^ 2 from
    funext fun t ↦ by rw [hN_smul, mul_pow, sq_abs]] at h1
  exact h1.unique (by simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const ((N y) ^ 2))

private noncomputable def prodFourNorm {Y : Type*}
    (N : Y → ℝ) (z : (Y × ℝ) × (Y × ℝ)) : ℝ :=
  Real.sqrt ((N z.1.1) ^ 2 + z.1.2 ^ 2 + (N z.2.1) ^ 2 + z.2.2 ^ 2)

private lemma prodFourNorm_props {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {N : Y → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hN_equiv : ∀ y : Y, c₁ * ‖y‖ ≤ N y ∧ N y ≤ c₂ * ‖y‖) (hN_zero : N 0 = 0)
    (hN_smul : ∀ c : ℝ, ∀ y : Y, N (c • y) = |c| * N y)
    (hN_add : ∀ y₁ y₂ : Y, N (y₁ + y₂) ≤ N y₁ + N y₂)
    (hN_diff : ∀ y : Y, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) y) :
    (∀ z, min c₁ 1 * ‖z‖ ≤ prodFourNorm N z ∧
      prodFourNorm N z ≤ 2 * (c₂ + 1) * ‖z‖) ∧
    prodFourNorm N 0 = 0 ∧ (∀ z, prodFourNorm N (-z) = prodFourNorm N z) ∧
    (∀ z w, prodFourNorm N (z + w) ≤ prodFourNorm N z + prodFourNorm N w) ∧
    (∀ z, DifferentiableAt ℝ (fun w ↦ (prodFourNorm N w) ^ 2) z) := by
  have hN_nn : ∀ y, 0 ≤ N y := fun y ↦
    (mul_nonneg hc₁.le (norm_nonneg y)).trans (hN_equiv y).1
  have hN_neg : ∀ y, N (-y) = N y := fun y ↦ by simpa [neg_one_smul] using hN_smul (-1) y
  let NPsq : (Y × ℝ) × (Y × ℝ) → ℝ :=
    fun z ↦ (N z.1.1) ^ 2 + z.1.2 ^ 2 + (N z.2.1) ^ 2 + z.2.2 ^ 2
  have hNPsq_nn : ∀ z, 0 ≤ NPsq z := fun z ↦ by dsimp [NPsq]; positivity
  refine ⟨fun z ↦ ⟨?_, ?_⟩, by simp [prodFourNorm, hN_zero], fun z ↦ ?_, fun z w ↦ ?_,
    fun z ↦ ?_⟩
  · have hm1 : min c₁ 1 ≤ c₁ := min_le_left _ _
    have hmax : ‖z‖ = max (max ‖z.1.1‖ |z.1.2|) (max ‖z.2.1‖ |z.2.2|) := by
      change max (max ‖z.1.1‖ ‖z.1.2‖) (max ‖z.2.1‖ ‖z.2.2‖) = _
      simp only [Real.norm_eq_abs]
    have hsq_z : ‖z‖ ^ 2 ≤ ‖z.1.1‖ ^ 2 + z.1.2 ^ 2 + ‖z.2.1‖ ^ 2 + z.2.2 ^ 2 := by
      rw [hmax]
      have h0 := max_sq_le_add_sq (max ‖z.1.1‖ |z.1.2|) (max ‖z.2.1‖ |z.2.2|)
      have hL := max_sq_le_add_sq ‖z.1.1‖ |z.1.2|
      have hR := max_sq_le_add_sq ‖z.2.1‖ |z.2.2|
      rw [sq_abs] at hL hR; linarith
    have hc_sq : ∀ x : Y, (min c₁ 1) ^ 2 * ‖x‖ ^ 2 ≤ (N x) ^ 2 := fun x ↦ by
      have hle := (mul_le_mul_of_nonneg_right hm1 (norm_nonneg x)).trans (hN_equiv x).1
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hle 2
    have hr_sq : ∀ t : ℝ, (min c₁ 1) ^ 2 * t ^ 2 ≤ t ^ 2 := fun t ↦
      mul_le_of_le_one_left (sq_nonneg t)
        (by nlinarith [min_le_right c₁ 1, le_min hc₁.le zero_le_one])
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_left hsq_z (sq_nonneg (min c₁ 1)),
      hc_sq z.1.1, hr_sq z.1.2, hc_sq z.2.1, hr_sq z.2.2]
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hn12 : |z.1.2| ≤ ‖z‖ := by
      simpa [Real.norm_eq_abs] using (norm_snd_le z.1).trans (norm_fst_le z)
    have hn22 : |z.2.2| ≤ ‖z‖ := by
      simpa [Real.norm_eq_abs] using (norm_snd_le z.2).trans (norm_snd_le z)
    have h1 : N z.1.1 ≤ (c₂ + 1) * ‖z‖ :=
      (hN_equiv z.1.1).2.trans (by
        nlinarith [(norm_fst_le z.1).trans (norm_fst_le z), norm_nonneg z.1.1, norm_nonneg z])
    have h2 : |z.1.2| ≤ (c₂ + 1) * ‖z‖ := hn12.trans (by nlinarith [norm_nonneg z])
    have h3 : N z.2.1 ≤ (c₂ + 1) * ‖z‖ :=
      (hN_equiv z.2.1).2.trans (by
        nlinarith [(norm_fst_le z.2).trans (norm_snd_le z), norm_nonneg z.2.1, norm_nonneg z])
    have h4 : |z.2.2| ≤ (c₂ + 1) * ‖z‖ := hn22.trans (by nlinarith [norm_nonneg z])
    nlinarith [pow_le_pow_left₀ (hN_nn z.1.1) h1 2, pow_le_pow_left₀ (abs_nonneg _) h2 2,
      pow_le_pow_left₀ (hN_nn z.2.1) h3 2, pow_le_pow_left₀ (abs_nonneg _) h4 2,
      sq_abs z.1.2, sq_abs z.2.2]
  · change Real.sqrt ((N (-z.1.1)) ^ 2 + (-z.1.2) ^ 2 + (N (-z.2.1)) ^ 2 + (-z.2.2) ^ 2) = _
    rw [hN_neg, hN_neg, neg_sq, neg_sq]; rfl
  · refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    set a₁ := N z.1.1; set a₂ := |z.1.2|; set a₃ := N z.2.1; set a₄ := |z.2.2|
    set b₁ := N w.1.1; set b₂ := |w.1.2|; set b₃ := N w.2.1; set b₄ := |w.2.2|
    have hz_eq : NPsq z = a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 := by
      dsimp [NPsq, a₁, a₂, a₃, a₄]; rw [sq_abs, sq_abs]
    have hw_eq : NPsq w = b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 + b₄ ^ 2 := by
      dsimp [NPsq, b₁, b₂, b₃, b₄]; rw [sq_abs, sq_abs]
    have hcs : (a₁ * b₁ + a₂ * b₂ + a₃ * b₃ + a₄ * b₄) ^ 2 ≤ NPsq z * NPsq w := by
      rw [hz_eq, hw_eq]
      nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁), sq_nonneg (a₁ * b₃ - a₃ * b₁),
        sq_nonneg (a₁ * b₄ - a₄ * b₁), sq_nonneg (a₂ * b₃ - a₃ * b₂),
        sq_nonneg (a₂ * b₄ - a₄ * b₂), sq_nonneg (a₃ * b₄ - a₄ * b₃)]
    have hprod : a₁ * b₁ + a₂ * b₂ + a₃ * b₃ + a₄ * b₄ ≤
        prodFourNorm N z * prodFourNorm N w := by
      change _ ≤ Real.sqrt (NPsq z) * Real.sqrt (NPsq w)
      rw [← Real.sqrt_mul (hNPsq_nn z)]; exact Real.le_sqrt_of_sq_le hcs
    have h1 : (N (z.1.1 + w.1.1)) ^ 2 ≤ (a₁ + b₁) ^ 2 :=
      pow_le_pow_left₀ (hN_nn _) (hN_add z.1.1 w.1.1) 2
    have h2 : (z.1.2 + w.1.2) ^ 2 ≤ (a₂ + b₂) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_add_le z.1.2 w.1.2) 2
    have h3 : (N (z.2.1 + w.2.1)) ^ 2 ≤ (a₃ + b₃) ^ 2 :=
      pow_le_pow_left₀ (hN_nn _) (hN_add z.2.1 w.2.1) 2
    have h4 : (z.2.2 + w.2.2) ^ 2 ≤ (a₄ + b₄) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_add_le z.2.2 w.2.2) 2
    have hsq1 : (prodFourNorm N z) ^ 2 = NPsq z := Real.sq_sqrt (hNPsq_nn z)
    have hsq2 : (prodFourNorm N w) ^ 2 = NPsq w := Real.sq_sqrt (hNPsq_nn w)
    have hsq_sum : (prodFourNorm N z + prodFourNorm N w) ^ 2 =
        NPsq z + NPsq w + 2 * (prodFourNorm N z * prodFourNorm N w) := by
      rw [add_sq, hsq1, hsq2]; ring
    change (N (z.1.1 + w.1.1)) ^ 2 + (z.1.2 + w.1.2) ^ 2 +
      (N (z.2.1 + w.2.1)) ^ 2 + (z.2.2 + w.2.2) ^ 2 ≤ _
    linarith
  · rw [show (fun w ↦ (prodFourNorm N w) ^ 2) = NPsq from
      funext fun w ↦ Real.sq_sqrt (hNPsq_nn w)]
    exact ((((hN_diff z.1.1).comp z (differentiableAt_fst.comp z differentiableAt_fst)).add
      ((differentiableAt_snd.comp z differentiableAt_fst).pow 2)).add
      ((hN_diff z.2.1).comp z (differentiableAt_fst.comp z differentiableAt_snd))).add
      ((differentiableAt_snd.comp z differentiableAt_snd).pow 2)

private lemma exists_smooth_extremal_step_param
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {N : Y → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hN_equiv : ∀ y : Y, c₁ * ‖y‖ ≤ N y ∧ N y ≤ c₂ * ‖y‖) (hN_zero : N 0 = 0)
    (hN_smul : ∀ c : ℝ, ∀ y : Y, N (c • y) = |c| * N y)
    (hN_add : ∀ y₁ y₂ : Y, N (y₁ + y₂) ≤ N y₁ + N y₂)
    (hN_diff : ∀ y : Y, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) y)
    {S₁Y S₂Y : Set (Y × ℝ)} (hS₁_cl : IsClosed S₁Y) (hS₂_cl : IsClosed S₂Y)
    {pBar : Y × ℝ} (hp₁ : pBar ∈ S₁Y) (hp₂ : pBar ∈ S₂Y)
    (hord : ∀ (y : Y) (α₁ α₂ : ℝ), (y, α₁) ∈ S₁Y → (y, α₂) ∈ S₂Y → α₂ ≤ α₁)
    {γ lamBP : ℝ} (hγ : 0 < γ) (hlamBP : 0 < lamBP) :
    ∃ (p₁ p₂ : Y × ℝ) (wStar : StrongDual ℝ (Y × ℝ)),
      ‖p₁ - pBar‖ ≤ (1 / min c₁ 1) * lamBP ∧
      ‖p₂ - pBar‖ ≤ (1 / min c₁ 1) * lamBP ∧
      wStar ∈ VariationalAnalysis.frechetNormalCone S₁Y p₁ ∧
      -wStar ∈ VariationalAnalysis.epsNormalSet
        ((128 * (c₂ + 1) * γ) / (3 * lamBP)) S₂Y p₂ ∧
      min c₁ 1 / 2 - (64 * (c₂ + 1) * γ) / (3 * lamBP) ≤ ‖wStar‖ := by
  classical
  have hN_nn : ∀ y, 0 ≤ N y := fun y ↦
    (mul_nonneg hc₁.le (norm_nonneg y)).trans (hN_equiv y).1
  have hN_cont := continuous_of_norm_equiv hc₂ (fun y ↦ (hN_equiv y).2) hN_smul hN_add
  obtain ⟨hNP_equiv, hNP_zero, hNP_neg, hNP_add, hNP_diff⟩ :=
    prodFourNorm_props hc₁ hc₂ hN_equiv hN_zero hN_smul hN_add hN_diff
  have hc₁' : 0 < min c₁ 1 := lt_min hc₁ zero_lt_one
  let dγ : (Y × ℝ) × (Y × ℝ) → ℝ := fun z ↦
    Real.sqrt ((N (z.1.1 - z.2.1)) ^ 2 + (z.1.2 + γ - z.2.2) ^ 2)
  let Φ : (Y × ℝ) × (Y × ℝ) → EReal :=
    fun z ↦ if z ∈ S₁Y ×ˢ S₂Y then (dγ z : EReal) else ⊤
  have hdγ_cont : Continuous dγ := Real.continuous_sqrt.comp <|
    ((hN_cont.comp ((continuous_fst.comp continuous_fst).sub
      (continuous_fst.comp continuous_snd))).pow 2).add
      ((((continuous_snd.comp continuous_fst).add continuous_const).sub
        (continuous_snd.comp continuous_snd)).pow 2)
  have hΦ_lsc : LowerSemicontinuous Φ := lsc_closedBall_ereal_inter (hS₁_cl.prod hS₂_cl) hdγ_cont
    (fun z hz ↦ by simp only [Φ, hz, ↓reduceIte])
    (fun z hz ↦ by simp only [Φ, hz, ↓reduceIte])
  have hΦ_lb : ∀ z, ((0 : ℝ) : EReal) ≤ Φ z := fun z ↦ by
    by_cases hz : z ∈ S₁Y ×ˢ S₂Y
    · simp only [Φ, hz, ↓reduceIte]; exact EReal.coe_le_coe_iff.2 (Real.sqrt_nonneg _)
    · simp only [Φ, hz, ↓reduceIte]; exact le_top
  let z₀ : (Y × ℝ) × (Y × ℝ) := (pBar, pBar)
  have hΦ_z₀ : Φ z₀ = (γ : EReal) := by
    have hz₀ : z₀ ∈ S₁Y ×ˢ S₂Y := ⟨hp₁, hp₂⟩
    simp only [Φ, hz₀, ↓reduceIte, EReal.coe_eq_coe_iff, dγ, z₀, sub_self, hN_zero]
    rw [show pBar.2 + γ - pBar.2 = γ by ring, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq hγ.le]
  obtain ⟨zHat, ψ, gBP, hNP_zHat, _, hΦ_zHat, hmin_zHat, hψ_deriv, hgBP_norm⟩ :=
    VariationalAnalysis.exists_borwein_preiss_min hc₁' (by positivity) hNP_equiv hNP_zero
      hNP_neg hNP_add hNP_diff hΦ_lsc ⟨0, hΦ_lb⟩ hγ hlamBP
      (by rw [hΦ_z₀]; exact EReal.coe_ne_top _)
      (fun z ↦ by rw [hΦ_z₀]; simpa using add_le_add (hΦ_lb z) (le_refl (γ : EReal)))
  have hzHat_mem : zHat ∈ S₁Y ×ˢ S₂Y := by
    by_contra hnot
    have h1 := hΦ_zHat; simp only [Φ, hnot, ↓reduceIte, EReal.top_add_coe, hΦ_z₀] at h1
    exact absurd h1 (not_le_of_gt (EReal.coe_lt_top γ))
  let p₁ := zHat.1; let p₂ := zHat.2
  have hzHat_norm : ‖zHat - z₀‖ ≤ (1 / min c₁ 1) * lamBP :=
    ((le_div_iff₀' hc₁').2 ((hNP_equiv (zHat - z₀)).1.trans hNP_zHat)).trans_eq (by ring)
  have hgBP_le : ‖gBP‖ ≤ (64 * (c₂ + 1) * γ) / (3 * lamBP) :=
    hgBP_norm.trans_eq (by ring)
  set v : Y := p₁.1 - p₂.1; set s : ℝ := p₁.2 + γ - p₂.2
  set Dsq : ℝ := (N v) ^ 2 + s ^ 2; set D : ℝ := Real.sqrt Dsq
  have hDsq_pos : 0 < Dsq := by
    by_contra hle; push Not at hle
    have hNv0 : N v = 0 := by nlinarith [sq_nonneg (N v), sq_nonneg s, hN_nn v]
    have hs0 : s = 0 := by nlinarith [sq_nonneg (N v), sq_nonneg s]
    have hv0 : v = 0 := norm_eq_zero.1 (le_antisymm
      (by have := (hN_equiv v).1; rw [hNv0] at this; nlinarith [norm_nonneg v]) (norm_nonneg v))
    have hle_ord := hord p₁.1 p₁.2 p₂.2 hzHat_mem.1
      (by rw [sub_eq_zero.1 hv0]; exact hzHat_mem.2)
    dsimp [s] at hs0; linarith
  have hD_pos : 0 < D := Real.sqrt_pos.2 hDsq_pos
  let LN : StrongDual ℝ Y := fderiv ℝ (fun y ↦ (N y) ^ 2) v
  let ν : StrongDual ℝ (Y × ℝ) := pairDual ((1 / (2 * D)) • LN) (s / D)
  have hdγ_p₁ : HasFDerivAt (fun q : Y × ℝ ↦ dγ (q, p₂)) ν p₁ := by
    have h1 : HasFDerivAt (fun q : Y × ℝ ↦ (N (q.1 - p₂.1)) ^ 2)
        (LN.comp (ContinuousLinearMap.fst ℝ Y ℝ)) p₁ := by
      have h := (hN_diff v).hasFDerivAt.comp p₁
        ((ContinuousLinearMap.fst ℝ Y ℝ).hasFDerivAt.sub_const p₂.1)
      exact h
    have hsnd : HasFDerivAt (fun q : Y × ℝ ↦ q.2 + γ - p₂.2)
        (ContinuousLinearMap.snd ℝ Y ℝ) p₁ :=
      ((ContinuousLinearMap.snd ℝ Y ℝ).hasFDerivAt (x := p₁)).add_const γ |>.sub_const p₂.2
    have h2 : HasFDerivAt (fun q : Y × ℝ ↦ (q.2 + γ - p₂.2) ^ 2)
        ((2 * s) • ContinuousLinearMap.snd ℝ Y ℝ) p₁ := by
      have hm := hsnd.fun_mul hsnd
      have heq : (p₁.2 + γ - p₂.2) • ContinuousLinearMap.snd ℝ Y ℝ +
          (p₁.2 + γ - p₂.2) • ContinuousLinearMap.snd ℝ Y ℝ =
          (2 * s) • ContinuousLinearMap.snd ℝ Y ℝ := by
        rw [← add_smul]; congr 1; dsimp [s]; ring
      simpa only [sq, heq] using hm
    have hsum := h1.add h2
    have hsq := hsum.sqrt (show (N (p₁.1 - p₂.1)) ^ 2 + (p₁.2 + γ - p₂.2) ^ 2 ≠ 0 from hDsq_pos.ne')
    have hder : (1 / (2 * Real.sqrt ((N (p₁.1 - p₂.1)) ^ 2 + (p₁.2 + γ - p₂.2) ^ 2))) •
        (LN.comp (ContinuousLinearMap.fst ℝ Y ℝ) + (2 * s) • ContinuousLinearMap.snd ℝ Y ℝ) = ν :=
      ContinuousLinearMap.ext fun ⟨y, t⟩ ↦ by
        change (1 / (2 * D)) * (LN y + 2 * s * t) = (1 / (2 * D)) * LN y + (s / D) * t
        field_simp [hD_pos.ne']
    exact hder ▸ hsq
  have hdγ_p₂ : HasFDerivAt (fun q : Y × ℝ ↦ dγ (p₁, q)) (-ν) p₂ := by
    have hsub : HasFDerivAt (fun q : Y × ℝ ↦ p₁.1 - q.1)
        (-(ContinuousLinearMap.fst ℝ Y ℝ)) p₂ := by
      have h0 := ((-(ContinuousLinearMap.fst ℝ Y ℝ)).hasFDerivAt (x := p₂)).const_add p₁.1
      simpa only [neg_apply, ContinuousLinearMap.coe_fst', ← sub_eq_add_neg] using h0
    have h1 : HasFDerivAt (fun q : Y × ℝ ↦ (N (p₁.1 - q.1)) ^ 2)
        (-(LN.comp (ContinuousLinearMap.fst ℝ Y ℝ))) p₂ := by
      have h := (hN_diff v).hasFDerivAt.comp p₂ hsub
      rwa [ContinuousLinearMap.comp_neg] at h
    have hsnd : HasFDerivAt (fun q : Y × ℝ ↦ p₁.2 + γ - q.2)
        (-(ContinuousLinearMap.snd ℝ Y ℝ)) p₂ := by
      have h0 := ((-(ContinuousLinearMap.snd ℝ Y ℝ)).hasFDerivAt (x := p₂)).const_add (p₁.2 + γ)
      simpa only [neg_apply, ContinuousLinearMap.coe_snd', ← sub_eq_add_neg] using h0
    have h2 : HasFDerivAt (fun q : Y × ℝ ↦ (p₁.2 + γ - q.2) ^ 2)
        (-(2 * s) • ContinuousLinearMap.snd ℝ Y ℝ) p₂ := by
      have hm := hsnd.fun_mul hsnd
      have heq : (p₁.2 + γ - p₂.2) • (-ContinuousLinearMap.snd ℝ Y ℝ) +
          (p₁.2 + γ - p₂.2) • (-ContinuousLinearMap.snd ℝ Y ℝ) =
          (-(2 * s)) • ContinuousLinearMap.snd ℝ Y ℝ := by
        rw [smul_neg, ← neg_add, ← add_smul, ← neg_smul]; congr 2; dsimp [s]; ring
      simpa only [sq, heq] using hm
    have hsum := h1.add h2
    have hsq := hsum.sqrt (show (N (p₁.1 - p₂.1)) ^ 2 + (p₁.2 + γ - p₂.2) ^ 2 ≠ 0 from hDsq_pos.ne')
    have hder : (1 / (2 * Real.sqrt ((N (p₁.1 - p₂.1)) ^ 2 + (p₁.2 + γ - p₂.2) ^ 2))) •
        (-(LN.comp (ContinuousLinearMap.fst ℝ Y ℝ)) +
          (-(2 * s)) • ContinuousLinearMap.snd ℝ Y ℝ) = -ν :=
      ContinuousLinearMap.ext fun ⟨y, t⟩ ↦ by
        change (1 / (2 * D)) * (-LN y + -(2 * s) * t) = -((1 / (2 * D)) * LN y + (s / D) * t)
        field_simp [hD_pos.ne']; ring
    exact hder ▸ hsq
  let gBP₁ := gBP.comp (ContinuousLinearMap.inl ℝ (Y × ℝ) (Y × ℝ))
  let gBP₂ := gBP.comp (ContinuousLinearMap.inr ℝ (Y × ℝ) (Y × ℝ))
  have hgBP₁_norm : ‖gBP₁‖ ≤ ‖gBP‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg gBP)
      fun q ↦ by simpa [gBP₁, Prod.norm_def] using gBP.le_opNorm (q, (0 : Y × ℝ))
  have hgBP₂_norm : ‖gBP₂‖ ≤ ‖gBP‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg gBP)
      fun q ↦ by simpa [gBP₂, Prod.norm_def] using gBP.le_opNorm ((0 : Y × ℝ), q)
  have hψ_p₁ : HasFDerivAt (fun q : Y × ℝ ↦ ψ (q, p₂)) gBP₁ p₁ := by
    have hinl : HasFDerivAt (fun q : Y × ℝ ↦ (q, p₂))
        (ContinuousLinearMap.inl ℝ (Y × ℝ) (Y × ℝ)) p₁ := by
      have h0 := ((ContinuousLinearMap.inl ℝ (Y × ℝ) (Y × ℝ)).hasFDerivAt (x := p₁)).add_const
        ((0 : Y × ℝ), p₂)
      simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using h0
    exact hψ_deriv.comp p₁ hinl
  have hψ_p₂ : HasFDerivAt (fun q : Y × ℝ ↦ ψ (p₁, q)) gBP₂ p₂ := by
    have hinr : HasFDerivAt (fun q : Y × ℝ ↦ (p₁, q))
        (ContinuousLinearMap.inr ℝ (Y × ℝ) (Y × ℝ)) p₂ := by
      have h0 := ((ContinuousLinearMap.inr ℝ (Y × ℝ) (Y × ℝ)).hasFDerivAt (x := p₂)).const_add
        (p₁, (0 : Y × ℝ))
      simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using h0
    exact hψ_deriv.comp p₂ hinr
  have hmin₁ : IsLocalMinOn (fun q : Y × ℝ ↦ dγ (q, p₂) + ψ (q, p₂)) S₁Y p₁ :=
    eventually_nhdsWithin_iff.2 <| Eventually.of_forall fun q hq ↦ by
      have hm := hmin_zHat (q, p₂)
      have hmem2 : (q, p₂) ∈ S₁Y ×ˢ S₂Y := ⟨hq, hzHat_mem.2⟩
      simp only [Φ, hzHat_mem, hmem2, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff] at hm
      exact hm
  have hmin₂ : IsLocalMinOn (fun q : Y × ℝ ↦ dγ (p₁, q) + ψ (p₁, q)) S₂Y p₂ :=
    eventually_nhdsWithin_iff.2 <| Eventually.of_forall fun q hq ↦ by
      have hm := hmin_zHat (p₁, q)
      have hmem2 : (p₁, q) ∈ S₁Y ×ˢ S₂Y := ⟨hzHat_mem.1, hq⟩
      simp only [Φ, hzHat_mem, hmem2, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff] at hm
      exact hm
  let wStar : StrongDual ℝ (Y × ℝ) := -(ν + gBP₁)
  have hw₁ : wStar ∈ VariationalAnalysis.frechetNormalCone S₁Y p₁ :=
    VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
      hzHat_mem.1 hmin₁ (hdγ_p₁.add hψ_p₁)
  have hw₂_0 : -(-ν + gBP₂) ∈ VariationalAnalysis.epsNormalSet 0 S₂Y p₂ := by
    rw [VariationalAnalysis.epsNormalSet_zero_eq_frechetNormalCone]
    exact VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
      hzHat_mem.2 hmin₂ (hdγ_p₂.add hψ_p₂)
  have hw₂ : -wStar ∈
      VariationalAnalysis.epsNormalSet ((128 * (c₂ + 1) * γ) / (3 * lamBP)) S₂Y p₂ := by
    have hdiff_norm : ‖-wStar - (-(-ν + gBP₂))‖ ≤ (128 * (c₂ + 1) * γ) / (3 * lamBP) := by
      rw [show -wStar - (-(-ν + gBP₂)) = gBP₁ + gBP₂ by dsimp [wStar]; abel]
      refine (norm_add_le gBP₁ gBP₂).trans ?_
      linarith [show 2 * ((64 * (c₂ + 1) * γ) / (3 * lamBP)) =
        (128 * (c₂ + 1) * γ) / (3 * lamBP) by ring]
    simpa only [zero_add] using VariationalAnalysis.mem_epsNormalSet_of_norm_sub_le hw₂_0 hdiff_norm
  have hν_lower : min c₁ 1 / 2 ≤ ‖ν‖ := by
    have hsq_sum : (N v / D) ^ 2 + (|s| / D) ^ 2 = 1 := by
      rw [div_pow, div_pow, sq_abs, ← add_div, show (N v) ^ 2 + s ^ 2 = D ^ 2 from
        (Real.sq_sqrt hDsq_pos.le).symm, div_self (pow_ne_zero 2 hD_pos.ne')]
    by_cases hs_half : 1 / 2 ≤ |s| / D
    · have h1 : |s| / D ≤ ‖ν‖ := by
        have h0 := abs_snd_le_pairDual ((1 / (2 * D)) • LN) (s / D)
        rwa [abs_div, abs_of_pos hD_pos] at h0
      linarith [min_le_right c₁ 1]
    · push Not at hs_half
      have hNv_half : 1 / 2 ≤ N v / D := by
        nlinarith [div_nonneg (hN_nn v) hD_pos.le, div_nonneg (abs_nonneg s) hD_pos.le]
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 fun hv0 ↦ by
        rw [hv0, hN_zero, zero_div] at hNv_half; linarith
      have heval : ((1 / (2 * D)) • LN) v = (N v) ^ 2 / D := by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, LN,
          fderiv_sq_apply_self hN_smul hN_diff v]
        field_simp [hD_pos.ne']
      have hop := ((1 / (2 * D)) • LN).le_opNorm v
      rw [heval, Real.norm_of_nonneg (by positivity)] at hop
      have hlb1 : c₁ * (N v / D) * ‖v‖ ≤ (N v) ^ 2 / D := by
        have h1 := mul_le_mul_of_nonneg_right (hN_equiv v).1 (div_nonneg (hN_nn v) hD_pos.le)
        ring_nf at h1 ⊢; exact h1
      have hlb2 : c₁ / 2 ≤ ‖(1 / (2 * D)) • LN‖ :=
        (mul_le_mul_iff_left₀ hv_pos).1
          (by nlinarith [mul_le_mul_of_nonneg_left hNv_half hc₁.le])
      exact (by linarith [min_le_left c₁ 1] : min c₁ 1 / 2 ≤ c₁ / 2).trans
        (hlb2.trans (norm_fst_le_pairDual _ _))
  have htri1 := norm_add_le wStar gBP₁
  rw [show wStar + gBP₁ = -ν by dsimp [wStar]; abel, norm_neg] at htri1
  exact ⟨p₁, p₂, wStar, (norm_fst_le (zHat - z₀)).trans hzHat_norm,
    (norm_snd_le (zHat - z₀)).trans hzHat_norm, hw₁, hw₂, by linarith⟩

private lemma epsNormalSet_iso_transfer {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {ε : ℝ} {S : Set F} {x : E} {ξ : StrongDual ℝ E}
    (hξ : ξ ∈ VariationalAnalysis.epsNormalSet ε (e ⁻¹' S) x) :
    ξ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap ∈
      VariationalAnalysis.epsNormalSet ε S (e x) := by
  rw [VariationalAnalysis.mem_epsNormalSet_iff_exists_pos] at hξ ⊢
  refine ⟨hξ.1, hξ.2.1, fun η hη ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := hξ.2.2 η hη
  refine ⟨δ, hδ, fun y hy hd ↦ ?_⟩
  have h1 := hball (e.symm y) (by simpa using hy) (by
    rw [show e.symm y - x = e.symm (y - e x) by simp, LinearIsometryEquiv.norm_map]; exact hd)
  rw [show e.symm y - x = e.symm (y - e x) by simp, LinearIsometryEquiv.norm_map] at h1
  simpa using h1

/-- Asplund-space normal-cone intersection rule: for two locally closed sets `C` and `D` in a
real Banach Asplund space `Z` with `zBar ∈ C ∩ D`, if `C` or `D` is sequentially normally
compact (`IsSNCAt`) at `zBar` and the singular qualification condition
`mordukhovichNormalCone C zBar ∩ (-mordukhovichNormalCone D zBar) ⊆ {0}` holds, then
`mordukhovichNormalCone (C ∩ D) zBar` is contained in
`mordukhovichNormalCone C zBar + mordukhovichNormalCone D zBar`. -/
theorem mordukhovichNormalCone_inter_subset
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (hZ : VariationalAnalysis.IsAsplundSpace Z)
    {C D : Set Z} {zBar : Z} (hzC : zBar ∈ C) (hzD : zBar ∈ D)
    (hC_cl : ∃ r > (0 : ℝ), IsClosed (C ∩ Metric.closedBall zBar r))
    (hD_cl : ∃ r > (0 : ℝ), IsClosed (D ∩ Metric.closedBall zBar r))
    (hcomp : VariationalAnalysis.IsSNCAt C zBar ∨ VariationalAnalysis.IsSNCAt D zBar)
    (hqual : ∀ ξ : StrongDual ℝ Z,
      ξ ∈ VariationalAnalysis.mordukhovichNormalCone C zBar →
      -ξ ∈ VariationalAnalysis.mordukhovichNormalCone D zBar → ξ = 0) :
    VariationalAnalysis.mordukhovichNormalCone (C ∩ D) zBar ⊆
      VariationalAnalysis.mordukhovichNormalCone C zBar +
        VariationalAnalysis.mordukhovichNormalCone D zBar := by
  classical
  intro ζ hζ
  rcases VariationalAnalysis.mem_mordukhovichNormalCone_iff.1 hζ with
    ⟨_, u, ε, η, hε0, hε, huCD, hu, hmem, hweak⟩
  obtain ⟨M, hM⟩ := exists_opNorm_le_of_tendsto_weakDual hweak
  have hM_nn : 0 ≤ M := (norm_nonneg (η 0)).trans (hM 0)
  obtain ⟨r₁, hr₁, hC₁_cl⟩ := hC_cl
  obtain ⟨r₂, hr₂, hD₂_cl⟩ := hD_cl
  let r₀ : ℝ := min r₁ r₂
  have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  let C₀ : Set Z := C ∩ Metric.closedBall zBar r₀
  let D₀ : Set Z := D ∩ Metric.closedBall zBar r₀
  have hC₀_cl : IsClosed C₀ := by
    rw [show C₀ = (C ∩ Metric.closedBall zBar r₁) ∩ Metric.closedBall zBar r₀ from
      Set.ext fun z ↦ ⟨fun ⟨hz1, hz2⟩ ↦
        ⟨⟨hz1, Metric.closedBall_subset_closedBall (min_le_left _ _) hz2⟩, hz2⟩,
        fun ⟨⟨hz1, _⟩, hz2⟩ ↦ ⟨hz1, hz2⟩⟩]
    exact hC₁_cl.inter Metric.isClosed_closedBall
  have hD₀_cl : IsClosed D₀ := by
    rw [show D₀ = (D ∩ Metric.closedBall zBar r₂) ∩ Metric.closedBall zBar r₀ from
      Set.ext fun z ↦ ⟨fun ⟨hz1, hz2⟩ ↦
        ⟨⟨hz1, Metric.closedBall_subset_closedBall (min_le_right _ _) hz2⟩, hz2⟩,
        fun ⟨⟨hz1, _⟩, hz2⟩ ↦ ⟨hz1, hz2⟩⟩]
    exact hD₂_cl.inter Metric.isClosed_closedBall
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.1 (hu.eventually (Metric.ball_mem_nhds zBar (by positivity : 0 < r₀ / 4)))
  let step : ∀ m : ℕ, ∃ (y₁ y₂ : Z) (xHat : StrongDual ℝ Z) (lamHat : ℝ),
      y₁ ∈ C₀ ∧ y₂ ∈ D₀ ∧
      dist y₁ (u (m + N₀)) ≤ 1 / ((m : ℝ) + 1) ∧
      dist y₂ (u (m + N₀)) ≤ 1 / ((m : ℝ) + 1) ∧
      0 ≤ lamHat ∧ ‖xHat‖ ≤ 1 ∧ lamHat ≤ 1 ∧ 1 ≤ ‖xHat‖ + lamHat ∧
      xHat + lamHat • η (m + N₀) ∈ VariationalAnalysis.epsNormalSet
        (lamHat * (ε (m + N₀) + 1 / ((m : ℝ) + 1)) + 1 / ((m : ℝ) + 1)) C₀ y₁ ∧
      -xHat ∈ VariationalAnalysis.epsNormalSet (1 / ((m : ℝ) + 1)) D₀ y₂ := fun m ↦ by
    let n := m + N₀
    let τ : ℝ := 1 / ((m : ℝ) + 1)
    have hτ : 0 < τ := by positivity
    obtain ⟨ρ₀, hρ₀, hball₀⟩ :=
      (VariationalAnalysis.mem_epsNormalSet_iff_exists_pos.1 (hmem n)).2.2 τ hτ
    let ρ : ℝ := min ρ₀ (r₀ / 4)
    have hρ : 0 < ρ := lt_min hρ₀ (by positivity)
    let h : Z → ℝ := fun z ↦ -η n (z - u n) + (ε n + τ) * ‖z - u n‖
    let L : ℝ := M + ε n + 1
    have hL_pos : 0 < L := by dsimp [L]; have := hε0 n; positivity
    have h_lip : ∀ z w : Z, |h z - h w| ≤ L * ‖z - w‖ := fun z w ↦ by
      have heta : -η n (z - u n) - -η n (w - u n) = -η n (z - w) := by
        rw [sub_neg_eq_add, neg_add_eq_sub, ← map_sub, sub_sub_sub_cancel_right, ← map_neg, neg_sub]
      have heq : h z - h w = -η n (z - w) + (ε n + τ) * (‖z - u n‖ - ‖w - u n‖) := by
        dsimp [h]; linarith
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      have h1 : |-η n (z - w)| ≤ M * ‖z - w‖ := by
        rw [abs_neg]; exact (Real.norm_eq_abs _ ▸ (η n).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _))
      have h2 : |(ε n + τ) * (‖z - u n‖ - ‖w - u n‖)| ≤ (ε n + 1) * ‖z - w‖ := by
        rw [abs_mul, abs_of_nonneg (by have := hε0 n; positivity)]
        have hτ1 : τ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        exact mul_le_mul (by linarith) (abs_norm_sub_norm_le (z - u n) (w - u n) |>.trans_eq
          (by rw [sub_sub_sub_cancel_right])) (abs_nonneg _) (by have := hε0 n; positivity)
      dsimp [L]; linarith
    have hh_cont : Continuous h :=
      ((η n).continuous.comp (continuous_id.sub continuous_const)).neg.add
        (continuous_const.mul (continuous_id.sub continuous_const).norm)
    let S₁ : Set (Z × ℝ) := {q | q.1 ∈ C₀ ∩ Metric.closedBall (u n) (ρ / 2) ∧ h q.1 ≤ q.2}
    let S₂ : Set (Z × ℝ) := (D₀ ∩ Metric.closedBall (u n) (ρ / 2)) ×ˢ Set.Iic (0 : ℝ)
    have hu_B : u n ∈ Metric.closedBall zBar r₀ :=
      Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith) (hN₀ n (Nat.le_add_left N₀ m)))
    have hp₁_mem : (u n, (0 : ℝ)) ∈ S₁ :=
      ⟨⟨⟨(huCD n).1, hu_B⟩, Metric.mem_closedBall_self (by positivity)⟩, by simp [h]⟩
    have hp₂_mem : (u n, (0 : ℝ)) ∈ S₂ :=
      ⟨⟨⟨(huCD n).2, hu_B⟩, Metric.mem_closedBall_self (by positivity)⟩, le_rfl⟩
    have hS₁_cl : IsClosed S₁ :=
      ((hC₀_cl.inter Metric.isClosed_closedBall).preimage continuous_fst).inter
        (isClosed_le (hh_cont.comp continuous_fst) continuous_snd)
    have hS₂_cl : IsClosed S₂ :=
      (hD₀_cl.inter Metric.isClosed_closedBall).prod isClosed_Iic
    let W₀ : Submodule ℝ (Z × ℝ) :=
      Submodule.span ℝ ({(u n, (0 : ℝ)), ((0 : Z), (1 : ℝ))} : Set (Z × ℝ))
    have : FiniteDimensional ℝ W₀ :=
      FiniteDimensional.span_of_finite ℝ ((Set.finite_singleton _).insert _)
    obtain ⟨W, hW₀_le, hW_closed, hW_sep, hP_inv, hext⟩ :=
      VariationalAnalysis.exists_separable_two_set_extension_invariant
        (VariationalAnalysis.isAsplundSpace_prod_real hZ) ⟨_, hp₁_mem⟩ ⟨_, hp₂_mem⟩ W₀
        ((ContinuousLinearMap.inl ℝ Z ℝ).comp (ContinuousLinearMap.fst ℝ Z ℝ))
    have he2_W : ((0 : Z), (1 : ℝ)) ∈ W :=
      hW₀_le (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hun_Y : u n ∈ W.comap (LinearMap.inl ℝ Z ℝ) :=
      hW₀_le (Submodule.subset_span (Set.mem_insert _ _))
    let Y : Submodule ℝ Z := W.comap (LinearMap.inl ℝ Z ℝ)
    have hmem_W_iff : ∀ (z : Z) (t : ℝ), (z, t) ∈ W ↔ z ∈ Y := fun z t ↦
      ⟨fun hW ↦ hP_inv (z, t) hW, fun hz ↦ by
        rw [show (z, t) = (z, (0 : ℝ)) + t • ((0 : Z), (1 : ℝ)) by ext <;> simp]
        exact W.add_mem hz (W.smul_mem t he2_W)⟩
    have : CompleteSpace Y :=
      (hW_closed.preimage (ContinuousLinearMap.inl ℝ Z ℝ).continuous).completeSpace_coe
    have hY_sep : TopologicalSpace.SeparableSpace Y :=
      (show Function.Surjective
          (fun w : W ↦ (⟨w.1.1, (hmem_W_iff w.1.1 w.1.2).1 w.2⟩ : Y)) from
        fun y ↦ ⟨⟨(y.1, 0), (hmem_W_iff y.1 0).2 y.2⟩, rfl⟩).denseRange.separableSpace
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
    have : TopologicalSpace.SeparableSpace (StrongDual ℝ Y) := hZ Y hY_sep
    let eWY : (Y × ℝ) ≃ₗᵢ[ℝ] W :=
      { toLinearEquiv :=
          { toFun := fun p ↦ ⟨(p.1.1, p.2), (hmem_W_iff p.1.1 p.2).2 p.1.2⟩
            invFun := fun w ↦ (⟨w.1.1, (hmem_W_iff w.1.1 w.1.2).1 w.2⟩, w.1.2)
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        norm_map' := fun _ ↦ rfl }
    let S₁Y : Set (Y × ℝ) := eWY ⁻¹' (Subtype.val ⁻¹' S₁)
    let S₂Y : Set (Y × ℝ) := eWY ⁻¹' (Subtype.val ⁻¹' S₂)
    have hS₁Y_cl : IsClosed S₁Y :=
      (hS₁_cl.preimage continuous_subtype_val).preimage eWY.continuous
    have hS₂Y_cl : IsClosed S₂Y :=
      (hS₂_cl.preimage continuous_subtype_val).preimage eWY.continuous
    obtain ⟨N, c₁, c₂, hc₁, hc₂, hN_equiv, hN_zero, hN_smul, hN_add, _, hN_diff⟩ :=
      VariationalAnalysis.exists_frechetSmooth_equiv_norm_of_separableSpace_strongDual (Y := Y)
    let δ_rad : ℝ := min τ (ρ / 4)
    let δ_norm : ℝ := min ((min c₁ 1 / 4) / (((m : ℝ) + 1) * 4)) (min c₁ 1 / 16)
    have hc₁_pos : 0 < min c₁ 1 := lt_min hc₁ zero_lt_one
    have hδ_rad : 0 < δ_rad := lt_min hτ (by positivity)
    have hδ_norm : 0 < δ_norm := lt_min (by positivity) (by positivity)
    let lamBP : ℝ := min c₁ 1 * δ_rad
    let γ : ℝ := (3 * lamBP / (128 * (c₂ + 1))) * δ_norm
    have hlamBP : 0 < lamBP := mul_pos hc₁_pos hδ_rad
    have hγ : 0 < γ := by positivity
    let y₀ : Y := ⟨u n, hun_Y⟩
    have hord : ∀ (y : Y) (α₁ α₂ : ℝ), (y, α₁) ∈ S₁Y → (y, α₂) ∈ S₂Y → α₂ ≤ α₁ :=
      fun y α₁ α₂ h1 h2 ↦ by
        have hy_ball : dist y.1 (u n) < ρ₀ :=
          (h1.1.2 : dist y.1 (u n) ≤ ρ / 2).trans_lt ((half_lt_self hρ).trans_le (min_le_left _ _))
        have htest := hball₀ y.1 ⟨h1.1.1.1, h2.1.1.1⟩ (by rwa [← dist_eq_norm])
        have hh_nn : 0 ≤ h y.1 := by dsimp [h]; linarith
        exact (h2.2 : α₂ ≤ 0).trans (hh_nn.trans h1.2)
    obtain ⟨p₁, p₂, wStar, hp₁_dist, hp₂_dist, hw₁, hw₂, hw_lo⟩ :=
      exists_smooth_extremal_step_param hc₁ hc₂ hN_equiv hN_zero hN_smul hN_add hN_diff
        hS₁Y_cl hS₂Y_cl (pBar := (y₀, 0)) hp₁_mem hp₂_mem hord hγ hlamBP
    have hp₁_rad : ‖p₁ - (y₀, 0)‖ ≤ δ_rad :=
      hp₁_dist.trans_eq (by dsimp [lamBP]; field_simp [hc₁_pos.ne'])
    have hp₂_rad : ‖p₂ - (y₀, 0)‖ ≤ δ_rad :=
      hp₂_dist.trans_eq (by dsimp [lamBP]; field_simp [hc₁_pos.ne'])
    have hw₂_dn : -wStar ∈ VariationalAnalysis.epsNormalSet δ_norm S₂Y p₂ := by
      have h_eq : (128 * (c₂ + 1) * γ) / (3 * lamBP) = δ_norm := by
        dsimp [γ]; field_simp [hlamBP.ne']
      rwa [h_eq] at hw₂
    have hw_lo' : min c₁ 1 / 4 ≤ ‖wStar‖ := by
      have h_eq : (64 * (c₂ + 1) * γ) / (3 * lamBP) = δ_norm / 2 := by
        dsimp [γ]; field_simp [hlamBP.ne']; ring
      rw [h_eq] at hw_lo
      have hdn : δ_norm ≤ min c₁ 1 / 16 := min_le_right _ _
      linarith
    let eCLM := eWY.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let wW : StrongDual ℝ W := wStar.comp eCLM
    have hwW_norm : ‖wW‖ = ‖wStar‖ := le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg wStar) fun w ↦ by
        simpa [wW, eCLM] using wStar.le_opNorm (eWY.symm w))
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg wW) fun p ↦ by
        have h0 := wW.le_opNorm (eWY p)
        have hev : wW (eWY p) = wStar p := by
          change wStar (eWY.symm (eWY p)) = _; simp
        rwa [hev, LinearIsometryEquiv.norm_map] at h0)
    let ε₁ : ℝ := (min c₁ 1 / 4) / (((m : ℝ) + 1) * max 1 L)
    let ε₂ : ℝ := 4 * δ_norm
    have hε₁ : 0 < ε₁ := by positivity
    have hε₂ : 0 < ε₂ := by positivity
    have hwW₁ : wW ∈ VariationalAnalysis.epsNormalSet (ε₁ / 4) (Subtype.val ⁻¹' S₁)
        (eWY p₁) := by
      refine VariationalAnalysis.epsNormalSet_mono (div_nonneg hε₁.le (by norm_num)) _ _ ?_
      rw [← VariationalAnalysis.epsNormalSet_zero_eq_frechetNormalCone] at hw₁
      exact epsNormalSet_iso_transfer eWY hw₁
    have hwW₂ : -wW ∈ VariationalAnalysis.epsNormalSet (ε₂ / 4) (Subtype.val ⁻¹' S₂)
        (eWY p₂) := by
      rw [show -wW = (-wStar).comp eCLM from by ext; rfl,
        show ε₂ / 4 = δ_norm from by dsimp [ε₂]; ring]
      exact epsNormalSet_iso_transfer eWY hw₂_dn
    obtain ⟨zStar, hz_ext, _, hz₁, hz₂⟩ :=
      hext (eWY p₁) (eWY p₂) wW ε₁ ε₂ hε₁ hε₂ hwW₁ hwW₂
    have hz_lo : min c₁ 1 / 4 ≤ ‖zStar‖ := by
      have hle : ‖wW‖ ≤ ‖zStar‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
          rw [← hz_ext w]; exact zStar.le_opNorm w.1
      linarith [hwW_norm]
    have hz_pos : 0 < ‖zStar‖ := lt_of_lt_of_le (by positivity) hz_lo
    have hwStar_snd : wStar (0, 1) ≤ 0 := by
      by_contra hpos; push Not at hpos
      obtain ⟨δ, hδ, hball⟩ := (VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos.1 hw₁).2
        (wStar (0, 1) / 2) (half_pos hpos)
      let t := δ / 2; have ht : 0 < t := half_pos hδ
      have hp₁_S₁ : (p₁.1.1, p₁.2) ∈ S₁ := (VariationalAnalysis.mem_frechetNormalCone_iff.1 hw₁).1
      have hmem_t : (p₁.1, p₁.2 + t) ∈ S₁Y :=
        ⟨hp₁_S₁.1, show h p₁.1.1 ≤ p₁.2 + t from hp₁_S₁.2.trans (by linarith)⟩
      have htest := hball (p₁.1, p₁.2 + t) hmem_t (by
        change max ‖p₁.1 - p₁.1‖ ‖p₁.2 + t - p₁.2‖ < δ
        rw [sub_self, norm_zero, add_sub_cancel_left, Real.norm_of_nonneg ht.le,
          max_eq_right ht.le]
        exact half_lt_self hδ)
      have hd : (p₁.1, p₁.2 + t) - p₁ = t • ((0 : Y), (1 : ℝ)) := by ext <;> simp
      have hnrm : ‖t • ((0 : Y), (1 : ℝ))‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg ht.le]
        have h01 : ‖((0 : Y), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        rw [h01, mul_one]
      rw [hd, map_smul, smul_eq_mul, hnrm] at htest; nlinarith
    have hz_snd_eq : zStar (0, 1) = wStar (0, 1) := by
      have h0 := hz_ext ⟨(0, 1), he2_W⟩
      have he0 : eWY.symm ⟨(0, 1), he2_W⟩ = (0, 1) := by ext <;> rfl
      change zStar (0, 1) = wStar (eWY.symm ⟨(0, 1), he2_W⟩) at h0
      rwa [he0] at h0
    let xStar : StrongDual ℝ Z := zStar.comp (ContinuousLinearMap.inl ℝ Z ℝ)
    let lam : ℝ := -zStar (0, 1)
    have hlam_nn : 0 ≤ lam := by dsimp [lam]; linarith
    have hz_pair : zStar = pairDual xStar (-lam) := by
      have h0 := (pairDual_eq_self zStar).symm; rwa [show zStar (0, 1) = -lam by simp [lam]] at h0
    let r : ℝ := ‖zStar‖
    let xHat : StrongDual ℝ Z := r⁻¹ • xStar
    let lamHat : ℝ := r⁻¹ * lam
    have hlamHat_nn : 0 ≤ lamHat := mul_nonneg (inv_nonneg.2 hz_pos.le) hlam_nn
    have hxHat_le : ‖xHat‖ ≤ 1 := by
      have h1 : ‖r⁻¹ • zStar‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
      have h0 := (r⁻¹ • zStar).le_opNorm (z, (0 : ℝ))
      have hev : (r⁻¹ • zStar) (z, 0) = xHat z := by
        change r⁻¹ * zStar (z, 0) = r⁻¹ * xStar z; rw [hz_pair, pairDual_apply]; ring
      simpa [hev, h1, Prod.norm_def] using h0
    have hlamHat_le : lamHat ≤ 1 := by
      have h1 : ‖r⁻¹ • zStar‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
      have h0 := (r⁻¹ • zStar).le_opNorm ((0 : Z), (1 : ℝ))
      have hev : (r⁻¹ • zStar) ((0 : Z), (1 : ℝ)) = -lamHat := by
        change r⁻¹ * zStar (0, 1) = -(r⁻¹ * lam); rw [hz_pair, pairDual_apply]; simp
      simpa [hev, h1, Prod.norm_def, abs_neg, abs_of_nonneg hlamHat_nn] using h0
    have hsum_hat : 1 ≤ ‖xHat‖ + lamHat := by
      have h1 : ‖r⁻¹ • zStar‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
      have heq : r⁻¹ • zStar = pairDual xHat (-lamHat) :=
        ContinuousLinearMap.ext fun ⟨z, t⟩ ↦ by
          change r⁻¹ * zStar (z, t) = r⁻¹ * xStar z + -(r⁻¹ * lam) * t
          rw [hz_pair, pairDual_apply]; ring
      have hle := norm_pairDual_le xHat (-lamHat)
      rw [← heq, h1, abs_neg, abs_of_nonneg hlamHat_nn] at hle
      exact hle
    have hy₁_mem : p₁.1.1 ∈ C₀ := (VariationalAnalysis.mem_epsNormalSet_iff.1 hz₁).2.1.1.1
    have hy₂_mem : p₂.1.1 ∈ D₀ := (VariationalAnalysis.mem_epsNormalSet_iff.1 hz₂).2.1.1.1
    have hy₁_rad : dist p₁.1.1 (u n) ≤ ρ / 4 := by
      rw [dist_eq_norm]
      exact (norm_fst_le (p₁ - (y₀, 0))).trans (hp₁_rad.trans (min_le_right _ _))
    have hy₂_rad : dist p₂.1.1 (u n) ≤ ρ / 4 := by
      rw [dist_eq_norm]
      exact (norm_fst_le (p₂ - (y₀, 0))).trans (hp₂_rad.trans (min_le_right _ _))
    have hy₁_tau : dist p₁.1.1 (u n) ≤ τ := by
      rw [dist_eq_norm]
      exact (norm_fst_le (p₁ - (y₀, 0))).trans (hp₁_rad.trans (min_le_left _ _))
    have hy₂_tau : dist p₂.1.1 (u n) ≤ τ := by
      rw [dist_eq_norm]
      exact (norm_fst_le (p₂ - (y₀, 0))).trans (hp₂_rad.trans (min_le_left _ _))
    have hx₁_cone : xHat + lamHat • η n ∈ VariationalAnalysis.epsNormalSet
        (lamHat * (ε n + τ) + τ) C₀ p₁.1.1 := by
      have hz₁' : zStar ∈ VariationalAnalysis.epsNormalSet ε₁ S₁ (p₁.1.1, p₁.2) := hz₁
      have hmax1L_pos : 0 < max 1 L := lt_of_lt_of_le zero_lt_one (le_max_left 1 L)
      rw [VariationalAnalysis.mem_epsNormalSet_iff_exists_pos]
      refine ⟨by have := hε0 n; positivity, hy₁_mem, fun σ hσ ↦ ?_⟩
      obtain ⟨δ, hδ, hball⟩ :=
        (VariationalAnalysis.mem_epsNormalSet_iff_exists_pos.1 hz₁').2.2
          (r * σ / (2 * max 1 L)) (by positivity)
      refine ⟨min (δ / max 1 L) (ρ / 4), lt_min (div_pos hδ hmax1L_pos) (by positivity),
        fun z hzC hznorm ↦ ?_⟩
      have hz_ball : z ∈ Metric.closedBall (u n) (ρ / 2) := by
        rw [Metric.mem_closedBall]
        have htri := dist_triangle z p₁.1.1 (u n)
        have hzp₁ : dist z p₁.1.1 < ρ / 4 := by
          rw [dist_eq_norm]; exact hznorm.trans_le (min_le_right _ _)
        linarith
      let t_z : ℝ := p₁.2 + (h z - h p₁.1.1)
      have hp₁_S₁ : (p₁.1.1, p₁.2) ∈ S₁ := (VariationalAnalysis.mem_epsNormalSet_iff.1 hz₁').2.1
      have htz_mem : (z, t_z) ∈ S₁ := ⟨⟨hzC, hz_ball⟩, by dsimp [t_z]; linarith [hp₁_S₁.2]⟩
      have hq_norm : ‖(z, t_z) - (p₁.1.1, p₁.2)‖ ≤ max 1 L * ‖z - p₁.1.1‖ := by
        change max ‖z - p₁.1.1‖ ‖t_z - p₁.2‖ ≤ max 1 L * ‖z - p₁.1.1‖
        refine max_le (le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 L)) ?_
        rw [show t_z - p₁.2 = h z - h p₁.1.1 by dsimp [t_z]; ring, Real.norm_eq_abs]
        exact (h_lip z p₁.1.1).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 L) (norm_nonneg _))
      have htest := hball (z, t_z) htz_mem <| hq_norm.trans_lt <| by
        calc max 1 L * ‖z - p₁.1.1‖ < max 1 L * (δ / max 1 L) :=
              mul_lt_mul_of_pos_left (hznorm.trans_le (min_le_left _ _)) hmax1L_pos
          _ = δ := mul_div_cancel₀ δ hmax1L_pos.ne'
      have hz_ev : zStar ((z, t_z) - (p₁.1.1, p₁.2)) =
          xStar (z - p₁.1.1) + lam * η n (z - p₁.1.1) -
            lam * (ε n + τ) * (‖z - u n‖ - ‖p₁.1.1 - u n‖) := by
        have hsub : (z, t_z) - (p₁.1.1, p₁.2) = (z - p₁.1.1, h z - h p₁.1.1) := by
          ext <;> simp [t_z]
        rw [hsub, hz_pair, pairDual_apply]
        have heta : -η n (z - u n) - -η n (p₁.1.1 - u n) = -η n (z - p₁.1.1) := by
          rw [sub_neg_eq_add, neg_add_eq_sub, ← map_sub, sub_sub_sub_cancel_right,
            ← map_neg, neg_sub]
        have hh_diff : h z - h p₁.1.1 =
            -η n (z - p₁.1.1) + (ε n + τ) * (‖z - u n‖ - ‖p₁.1.1 - u n‖) := by
          dsimp [h]; linarith
        rw [hh_diff]; ring
      have htri_norm : ‖z - u n‖ - ‖p₁.1.1 - u n‖ ≤ ‖z - p₁.1.1‖ := by
        have h1 := norm_add_le (z - p₁.1.1) (p₁.1.1 - u n)
        rw [sub_add_sub_cancel] at h1; linarith
      have hmul_div : r⁻¹ * zStar ((z, t_z) - (p₁.1.1, p₁.2)) ≤
          r⁻¹ * ((ε₁ + r * σ / (2 * max 1 L)) * (max 1 L * ‖z - p₁.1.1‖)) :=
        mul_le_mul_of_nonneg_left
          (htest.trans (mul_le_mul_of_nonneg_left hq_norm (by positivity))) (inv_nonneg.2 hz_pos.le)
      have hlhs : r⁻¹ * zStar ((z, t_z) - (p₁.1.1, p₁.2)) =
          (xHat + lamHat • η n) (z - p₁.1.1) -
            lamHat * (ε n + τ) * (‖z - u n‖ - ‖p₁.1.1 - u n‖) := by
        rw [hz_ev]; dsimp [xHat, lamHat]
        simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have hrhs : r⁻¹ * ((ε₁ + r * σ / (2 * max 1 L)) * (max 1 L * ‖z - p₁.1.1‖)) ≤
          (τ + σ) * ‖z - p₁.1.1‖ := by
        have he1 : r⁻¹ * (ε₁ * max 1 L) ≤ τ := by
          have hε₁_le : ε₁ * max 1 L = (min c₁ 1 / 4) / ((m : ℝ) + 1) := by
            dsimp [ε₁]; field_simp [hmax1L_pos.ne']
          rw [hε₁_le, ← div_eq_inv_mul, div_le_iff₀ hz_pos]
          have h1 : (min c₁ 1 / 4) / ((m : ℝ) + 1) = τ * (min c₁ 1 / 4) := by
            dsimp [τ]; ring
          rw [h1]
          exact mul_le_mul_of_nonneg_left hz_lo hτ.le
        have hsig : r⁻¹ * (r * σ / (2 * max 1 L) * max 1 L) = σ / 2 := by
          calc r⁻¹ * (r * σ / (2 * max 1 L) * max 1 L)
              = (r⁻¹ * r) * (σ / 2) * (max 1 L / max 1 L) := by ring
            _ = 1 * (σ / 2) * 1 := by rw [inv_mul_cancel₀ hz_pos.ne', div_self hmax1L_pos.ne']
            _ = σ / 2 := by ring
        have h_eq : r⁻¹ * ((ε₁ + r * σ / (2 * max 1 L)) * (max 1 L * ‖z - p₁.1.1‖)) =
            (r⁻¹ * (ε₁ * max 1 L) + r⁻¹ * (r * σ / (2 * max 1 L) * max 1 L)) * ‖z - p₁.1.1‖ := by
          ring
        rw [h_eq, hsig]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have hlam_bound : lamHat * (ε n + τ) * (‖z - u n‖ - ‖p₁.1.1 - u n‖) ≤
          lamHat * (ε n + τ) * ‖z - p₁.1.1‖ :=
        mul_le_mul_of_nonneg_left htri_norm (by have := hε0 n; positivity)
      rw [hlhs] at hmul_div
      have hfin := hmul_div.trans hrhs
      calc (xHat + lamHat • η n) (z - p₁.1.1)
          = ((xHat + lamHat • η n) (z - p₁.1.1) -
              lamHat * (ε n + τ) * (‖z - u n‖ - ‖p₁.1.1 - u n‖)) +
            lamHat * (ε n + τ) * (‖z - u n‖ - ‖p₁.1.1 - u n‖) := by ring
        _ ≤ (τ + σ) * ‖z - p₁.1.1‖ + lamHat * (ε n + τ) * ‖z - p₁.1.1‖ :=
            add_le_add hfin hlam_bound
        _ = (lamHat * (ε n + τ) + τ + σ) * ‖z - p₁.1.1‖ := by ring
    have hx₂_cone : -xHat ∈ VariationalAnalysis.epsNormalSet τ D₀ p₂.1.1 := by
      have hz₂' : -zStar ∈ VariationalAnalysis.epsNormalSet ε₂ S₂ (p₂.1.1, p₂.2) := hz₂
      rw [VariationalAnalysis.mem_epsNormalSet_iff_exists_pos]
      refine ⟨hτ.le, hy₂_mem, fun σ hσ ↦ ?_⟩
      obtain ⟨δ, hδ, hball⟩ :=
        (VariationalAnalysis.mem_epsNormalSet_iff_exists_pos.1 hz₂').2.2 (r * σ) (by positivity)
      refine ⟨min δ (ρ / 4), lt_min hδ (by positivity), fun z hzD hznorm ↦ ?_⟩
      have hz_ball : z ∈ Metric.closedBall (u n) (ρ / 2) := by
        rw [Metric.mem_closedBall]
        have htri := dist_triangle z p₂.1.1 (u n)
        have hzp₂ : dist z p₂.1.1 < ρ / 4 := by
          rw [dist_eq_norm]; exact hznorm.trans_le (min_le_right _ _)
        linarith
      have hp₂_S₂ : (p₂.1.1, p₂.2) ∈ S₂ := (VariationalAnalysis.mem_epsNormalSet_iff.1 hz₂').2.1
      have hnorm_pt : ‖(z, p₂.2) - (p₂.1.1, p₂.2)‖ < δ := by
        change max ‖z - p₂.1.1‖ ‖p₂.2 - p₂.2‖ < δ
        rw [sub_self, norm_zero, max_eq_left (norm_nonneg _)]
        exact hznorm.trans_le (min_le_left _ _)
      have htest := hball (z, p₂.2) ⟨⟨hzD, hz_ball⟩, hp₂_S₂.2⟩ hnorm_pt
      have hev : (-zStar) ((z, p₂.2) - (p₂.1.1, p₂.2)) = -xStar (z - p₂.1.1) := by
        rw [hz_pair]; simp only [FunLike.coe_neg, Pi.neg_apply, pairDual_apply, Prod.fst_sub,
          Prod.snd_sub, sub_self, mul_zero, add_zero]
      have hnrm : ‖(z, p₂.2) - (p₂.1.1, p₂.2)‖ = ‖z - p₂.1.1‖ := by
        change max ‖z - p₂.1.1‖ ‖p₂.2 - p₂.2‖ = ‖z - p₂.1.1‖
        rw [sub_self, norm_zero, max_eq_left (norm_nonneg _)]
      rw [hev, hnrm] at htest
      have hmul := mul_le_mul_of_nonneg_left htest (inv_nonneg.2 hz_pos.le)
      have hlhs : r⁻¹ * (-xStar (z - p₂.1.1)) = (-xHat) (z - p₂.1.1) := by
        change r⁻¹ * (-xStar (z - p₂.1.1)) = -(r⁻¹ * xStar (z - p₂.1.1)); ring
      have he2_le : r⁻¹ * ε₂ ≤ τ := by
        rw [← div_eq_inv_mul, div_le_iff₀ hz_pos]
        have hε₂_le : ε₂ ≤ τ * (min c₁ 1 / 4) := by
          calc ε₂ = 4 * δ_norm := rfl
            _ ≤ 4 * ((min c₁ 1 / 4) / (((m : ℝ) + 1) * 4)) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
            _ = τ * (min c₁ 1 / 4) := by dsimp [τ]; field_simp
        exact hε₂_le.trans (mul_le_mul_of_nonneg_left hz_lo hτ.le)
      have hrhs : r⁻¹ * ((ε₂ + r * σ) * ‖z - p₂.1.1‖) ≤ (τ + σ) * ‖z - p₂.1.1‖ := by
        have h_eq : r⁻¹ * ((ε₂ + r * σ) * ‖z - p₂.1.1‖) = (r⁻¹ * ε₂ + σ) * ‖z - p₂.1.1‖ := by
          calc r⁻¹ * ((ε₂ + r * σ) * ‖z - p₂.1.1‖)
              = (r⁻¹ * ε₂ + (r⁻¹ * r) * σ) * ‖z - p₂.1.1‖ := by ring
            _ = (r⁻¹ * ε₂ + σ) * ‖z - p₂.1.1‖ := by rw [inv_mul_cancel₀ hz_pos.ne', one_mul]
        rw [h_eq]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      rw [hlhs] at hmul
      exact hmul.trans hrhs
    exact ⟨p₁.1.1, p₂.1.1, xHat, lamHat, hy₁_mem, hy₂_mem, hy₁_tau, hy₂_tau, hlamHat_nn,
      hxHat_le, hlamHat_le, hsum_hat, hx₁_cone, hx₂_cone⟩
  choose y₁ y₂ xHat lamHat hy₁_C₀ hy₂_D₀ hy₁_dist hy₂_dist hlam_nn hxHat_le hlamHat_le
    hsum_hat hx₁_cone hx₂_cone using step
  have hlam_Icc : ∀ m, lamHat m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ ⟨hlam_nn m, hlamHat_le m⟩
  obtain ⟨lamLim, hlamLim_Icc, ψ, hψ_strict, hlam_sub⟩ :=
    isCompact_Icc.tendsto_subseq hlam_Icc
  have hx_bd : ∃ C : ℝ, ∀ m, ‖xHat (ψ m)‖ ≤ C := ⟨1, fun m ↦ hxHat_le (ψ m)⟩
  obtain ⟨φ, xLim, hφ_strict, hx_sub⟩ :=
    VariationalAnalysis.exists_subseq_tendsto_weakDual_of_isAsplundSpace hZ hx_bd
  let idx : ℕ → ℕ := fun m ↦ ψ (φ m)
  have hidx_atTop : Tendsto idx atTop atTop :=
    hψ_strict.tendsto_atTop.comp hφ_strict.tendsto_atTop
  have hlam_tend : Tendsto (fun m ↦ lamHat (idx m)) atTop (𝓝 lamLim) :=
    hlam_sub.comp hφ_strict.tendsto_atTop
  have hu_shift : Tendsto (fun m ↦ u (idx m + N₀)) atTop (𝓝 zBar) :=
    hu.comp ((tendsto_add_atTop_nat N₀).comp hidx_atTop)
  have hinv_idx : Tendsto (fun m ↦ 1 / ((idx m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hidx_atTop
  have hy₁_tend : Tendsto (fun m ↦ y₁ (idx m)) atTop (𝓝 zBar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦
      (dist_triangle (y₁ (idx m)) (u (idx m + N₀)) zBar).trans
        (add_le_add (hy₁_dist (idx m)) le_rfl)) ?_
    simpa using hinv_idx.add (tendsto_iff_dist_tendsto_zero.1 hu_shift)
  have hy₂_tend : Tendsto (fun m ↦ y₂ (idx m)) atTop (𝓝 zBar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦
      (dist_triangle (y₂ (idx m)) (u (idx m + N₀)) zBar).trans
        (add_le_add (hy₂_dist (idx m)) le_rfl)) ?_
    simpa using hinv_idx.add (tendsto_iff_dist_tendsto_zero.1 hu_shift)
  have hC_eq_C₀ : C =ᶠ[𝓝 zBar] C₀ := by
    filter_upwards [Metric.ball_mem_nhds zBar hr₀] with z hz
    exact ⟨fun hzC' ↦ ⟨hzC', Metric.ball_subset_closedBall hz⟩, fun hz₀ ↦ hz₀.1⟩
  have hD_eq_D₀ : D =ᶠ[𝓝 zBar] D₀ := by
    filter_upwards [Metric.ball_mem_nhds zBar hr₀] with z hz
    exact ⟨fun hzD' ↦ ⟨hzD', Metric.ball_subset_closedBall hz⟩, fun hz₀ ↦ hz₀.1⟩
  rcases eq_or_lt_of_le hlamLim_Icc.1 with hlam0 | hlam_pos
  · exfalso
    rw [← hlam0] at hlam_tend
    let δ₁ : ℕ → ℝ := fun m ↦
      lamHat (idx m) * (ε (idx m + N₀) + 1 / ((idx m : ℝ) + 1)) +
        1 / ((idx m : ℝ) + 1) + lamHat (idx m) * M
    have hx₁_C₀ : ∀ m, xHat (idx m) ∈ VariationalAnalysis.epsNormalSet (δ₁ m) C₀ (y₁ (idx m)) :=
      fun m ↦ by
        have h0 := VariationalAnalysis.mem_epsNormalSet_of_norm_sub_le (hx₁_cone (idx m))
          (show ‖xHat (idx m) - (xHat (idx m) + lamHat (idx m) • η (idx m + N₀))‖ ≤
              lamHat (idx m) * M by
            rw [show xHat (idx m) - (xHat (idx m) + lamHat (idx m) • η (idx m + N₀)) =
                -(lamHat (idx m) • η (idx m + N₀)) by abel,
              norm_neg, norm_smul, Real.norm_of_nonneg (hlam_nn (idx m))]
            exact mul_le_mul_of_nonneg_left (hM _) (hlam_nn (idx m)))
        simpa [δ₁, add_assoc] using h0
    have hδ₁_tend : Tendsto δ₁ atTop (𝓝 0) := by
      have hε_idx : Tendsto (fun m ↦ ε (idx m + N₀)) atTop (𝓝 0) :=
        hε.comp ((tendsto_add_atTop_nat N₀).comp hidx_atTop)
      have h1 := (hlam_tend.mul (hε_idx.add hinv_idx)).add hinv_idx |>.add
        (hlam_tend.mul_const M)
      simpa [δ₁] using h1
    have hxLim_C : xLim ∈ VariationalAnalysis.mordukhovichNormalCone C zBar := by
      rw [VariationalAnalysis.mordukhovichNormalCone_eq_of_eventuallyEq_nhds hC_eq_C₀]
      exact VariationalAnalysis.mem_mordukhovichNormalCone_iff.2
        ⟨⟨hzC, Metric.mem_closedBall_self hr₀.le⟩, fun m ↦ y₁ (idx m), δ₁,
          fun m ↦ xHat (idx m),
          fun m ↦ by have := hε0 (idx m + N₀); have := hlam_nn (idx m); positivity,
          hδ₁_tend, fun m ↦ hy₁_C₀ (idx m), hy₁_tend, hx₁_C₀, hx_sub⟩
    have hxLim_D : -xLim ∈ VariationalAnalysis.mordukhovichNormalCone D zBar := by
      rw [VariationalAnalysis.mordukhovichNormalCone_eq_of_eventuallyEq_nhds hD_eq_D₀]
      refine VariationalAnalysis.mem_mordukhovichNormalCone_iff.2
        ⟨⟨hzD, Metric.mem_closedBall_self hr₀.le⟩, fun m ↦ y₂ (idx m),
          fun m ↦ 1 / ((idx m : ℝ) + 1), fun m ↦ -xHat (idx m), fun _ ↦ by positivity,
          hinv_idx, fun m ↦ hy₂_D₀ (idx m), hy₂_tend, fun m ↦ hx₂_cone (idx m), ?_⟩
      simpa only [map_neg] using hx_sub.neg
    have hxLim_zero : xLim = 0 := hqual xLim hxLim_C hxLim_D
    have hx_weak0 : Tendsto (fun m ↦ WeakDual.toStrongDual.symm (xHat (idx m))) atTop (𝓝 0) := by
      simpa [hxLim_zero] using hx_sub
    have hnorm0 : Tendsto (fun m ↦ ‖xHat (idx m)‖) atTop (𝓝 0) := by
      rcases hcomp with hSNEC | hSNED
      · have hSNC_C₀ : VariationalAnalysis.IsSNCAt C₀ zBar := by
          rw [VariationalAnalysis.isSNCAt_iff]
          refine ⟨⟨hzC, Metric.mem_closedBall_self hr₀.le⟩,
            fun v α ξ hα0 hα hvC₀ hv hξ_mem hξ_weak ↦ ?_⟩
          obtain ⟨K, hK⟩ := eventually_atTop.1 (hv.eventually (Metric.ball_mem_nhds zBar hr₀))
          have hξ_C : ∀ k ≥ K, ξ k ∈ VariationalAnalysis.epsNormalSet (α k) C (v k) :=
            fun k hk ↦ by
              rw [VariationalAnalysis.mem_epsNormalSet_iff]
              refine ⟨hα0 k, (hvC₀ k).1, fun σ hσ ↦ ?_⟩
              rw [eventually_nhdsWithin_iff]
              filter_upwards [eventually_nhdsWithin_iff.1
                ((VariationalAnalysis.mem_epsNormalSet_iff.1 (hξ_mem k)).2.2 σ hσ),
                Metric.isOpen_ball.mem_nhds (hK k hk)] with w hw hwB hwC
              exact hw ⟨hwC, Metric.ball_subset_closedBall hwB⟩
          have h_ev := (VariationalAnalysis.isSNCAt_iff.1 hSNEC).2 (fun k ↦ v (k + K))
            (fun k ↦ α (k + K)) (fun k ↦ ξ (k + K))
            (fun k ↦ hα0 (k + K)) (hα.comp (tendsto_add_atTop_nat K))
            (fun k ↦ (hvC₀ (k + K)).1) (hv.comp (tendsto_add_atTop_nat K))
            (fun k ↦ hξ_C (k + K) (Nat.le_add_left K k))
            (hξ_weak.comp (tendsto_add_atTop_nat K))
          exact (tendsto_add_atTop_iff_nat K).1 h_ev
        exact (VariationalAnalysis.isSNCAt_iff.1 hSNC_C₀).2 (fun m ↦ y₁ (idx m)) δ₁
          (fun m ↦ xHat (idx m))
          (fun m ↦ by have := hε0 (idx m + N₀); have := hlam_nn (idx m); positivity)
          hδ₁_tend (fun m ↦ hy₁_C₀ (idx m)) hy₁_tend hx₁_C₀ hx_weak0
      · have hSNC_D₀ : VariationalAnalysis.IsSNCAt D₀ zBar := by
          rw [VariationalAnalysis.isSNCAt_iff]
          refine ⟨⟨hzD, Metric.mem_closedBall_self hr₀.le⟩,
            fun v α ξ hα0 hα hvD₀ hv hξ_mem hξ_weak ↦ ?_⟩
          obtain ⟨K, hK⟩ := eventually_atTop.1 (hv.eventually (Metric.ball_mem_nhds zBar hr₀))
          have hξ_D : ∀ k ≥ K, ξ k ∈ VariationalAnalysis.epsNormalSet (α k) D (v k) :=
            fun k hk ↦ by
              rw [VariationalAnalysis.mem_epsNormalSet_iff]
              refine ⟨hα0 k, (hvD₀ k).1, fun σ hσ ↦ ?_⟩
              rw [eventually_nhdsWithin_iff]
              filter_upwards [eventually_nhdsWithin_iff.1
                ((VariationalAnalysis.mem_epsNormalSet_iff.1 (hξ_mem k)).2.2 σ hσ),
                Metric.isOpen_ball.mem_nhds (hK k hk)] with w hw hwB hwD
              exact hw ⟨hwD, Metric.ball_subset_closedBall hwB⟩
          have h_ev := (VariationalAnalysis.isSNCAt_iff.1 hSNED).2 (fun k ↦ v (k + K))
            (fun k ↦ α (k + K)) (fun k ↦ ξ (k + K))
            (fun k ↦ hα0 (k + K)) (hα.comp (tendsto_add_atTop_nat K))
            (fun k ↦ (hvD₀ (k + K)).1) (hv.comp (tendsto_add_atTop_nat K))
            (fun k ↦ hξ_D (k + K) (Nat.le_add_left K k))
            (hξ_weak.comp (tendsto_add_atTop_nat K))
          exact (tendsto_add_atTop_iff_nat K).1 h_ev
        have hneg := (VariationalAnalysis.isSNCAt_iff.1 hSNC_D₀).2 (fun m ↦ y₂ (idx m))
          (fun m ↦ 1 / ((idx m : ℝ) + 1)) (fun m ↦ -xHat (idx m)) (fun _ ↦ by positivity)
          hinv_idx (fun m ↦ hy₂_D₀ (idx m)) hy₂_tend (fun m ↦ hx₂_cone (idx m))
          (by simpa only [map_neg, neg_zero] using hx_weak0.neg)
        simpa only [norm_neg] using hneg
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 hnorm0 (1 / 2) (by norm_num)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.1 hlam_tend (1 / 2) (by norm_num)
    let m₀ := max K₁ K₂
    have h1 : ‖xHat (idx m₀)‖ < 1 / 2 := by
      simpa [Real.dist_eq] using hK₁ m₀ (le_max_left _ _)
    have h2 : lamHat (idx m₀) < 1 / 2 := by
      have := hK₂ m₀ (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hlam_nn (idx m₀))] at this; exact this
    linarith [hsum_hat (idx m₀)]
  · let ξC : StrongDual ℝ Z := lamLim⁻¹ • xLim + ζ
    let ξD : StrongDual ℝ Z := -(lamLim⁻¹ • xLim)
    have hξC_mem : ξC ∈ VariationalAnalysis.mordukhovichNormalCone C zBar := by
      rw [VariationalAnalysis.mordukhovichNormalCone_eq_of_eventuallyEq_nhds hC_eq_C₀]
      let δ₁ : ℕ → ℝ := fun m ↦
        lamLim⁻¹ * (lamHat (idx m) * (ε (idx m + N₀) + 1 / ((idx m : ℝ) + 1)) +
          1 / ((idx m : ℝ) + 1))
      have hδ₁_tend : Tendsto δ₁ atTop (𝓝 0) := by
        have hε_idx : Tendsto (fun m ↦ ε (idx m + N₀)) atTop (𝓝 0) :=
          hε.comp ((tendsto_add_atTop_nat N₀).comp hidx_atTop)
        simpa [δ₁] using ((hlam_tend.mul (hε_idx.add hinv_idx)).add hinv_idx).const_mul lamLim⁻¹
      have hξ_weak : Tendsto (fun m ↦ WeakDual.toStrongDual.symm
          (lamLim⁻¹ • (xHat (idx m) + lamHat (idx m) • η (idx m + N₀)))) atTop
          (𝓝 (WeakDual.toStrongDual.symm ξC)) := by
        rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
        intro z
        have hx_z : Tendsto (fun m ↦ xHat (idx m) z) atTop (𝓝 (xLim z)) :=
          ((WeakDual.eval_continuous z).tendsto (WeakDual.toStrongDual.symm xLim)).comp hx_sub
        have hη_z : Tendsto (fun m ↦ η (idx m + N₀) z) atTop (𝓝 (ζ z)) :=
          (((WeakDual.eval_continuous z).tendsto (WeakDual.toStrongDual.symm ζ)).comp
            hweak).comp ((tendsto_add_atTop_nat N₀).comp hidx_atTop)
        have hcomb := (hx_z.add (hlam_tend.mul hη_z)).const_mul lamLim⁻¹
        have hlim_eq : lamLim⁻¹ * (xLim z + lamLim * ζ z) = ξC z := by
          dsimp [ξC]
          simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          field_simp [hlam_pos.ne']
        rw [hlim_eq] at hcomb
        exact hcomb.congr fun m ↦ by
          change lamLim⁻¹ * (xHat (idx m) z + lamHat (idx m) * η (idx m + N₀) z) =
            (lamLim⁻¹ • (xHat (idx m) + lamHat (idx m) • η (idx m + N₀))) z
          simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, Pi.add_apply, smul_eq_mul]
      exact VariationalAnalysis.mem_mordukhovichNormalCone_iff.2
        ⟨⟨hzC, Metric.mem_closedBall_self hr₀.le⟩, fun m ↦ y₁ (idx m), δ₁,
          fun m ↦ lamLim⁻¹ • (xHat (idx m) + lamHat (idx m) • η (idx m + N₀)),
          fun m ↦ by have := hε0 (idx m + N₀); have := hlam_nn (idx m); positivity,
          hδ₁_tend, fun m ↦ hy₁_C₀ (idx m), hy₁_tend,
          fun m ↦ VariationalAnalysis.smul_mem_epsNormalSet (inv_nonneg.2 hlam_pos.le)
            (hx₁_cone (idx m)),
          hξ_weak⟩
    have hξD_mem : ξD ∈ VariationalAnalysis.mordukhovichNormalCone D zBar := by
      rw [VariationalAnalysis.mordukhovichNormalCone_eq_of_eventuallyEq_nhds hD_eq_D₀]
      have hξ_weak : Tendsto (fun m ↦ WeakDual.toStrongDual.symm (lamLim⁻¹ • (-xHat (idx m))))
          atTop (𝓝 (WeakDual.toStrongDual.symm ξD)) := by
        rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
        intro z
        have hx_z : Tendsto (fun m ↦ xHat (idx m) z) atTop (𝓝 (xLim z)) :=
          ((WeakDual.eval_continuous z).tendsto (WeakDual.toStrongDual.symm xLim)).comp hx_sub
        have hcomb := hx_z.neg.const_mul lamLim⁻¹
        have hlim_eq : lamLim⁻¹ * (-xLim z) = (WeakDual.toStrongDual.symm ξD) z := by
          change lamLim⁻¹ * (-xLim z) = (-(lamLim⁻¹ • xLim)) z
          simp only [FunLike.coe_neg, Pi.neg_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hlim_eq] at hcomb
        exact hcomb.congr fun m ↦ by
          change lamLim⁻¹ * (-xHat (idx m) z) =
            (WeakDual.toStrongDual.symm (lamLim⁻¹ • (-xHat (idx m)))) z
          change lamLim⁻¹ * (-xHat (idx m) z) = (lamLim⁻¹ • (-xHat (idx m))) z
          simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_neg, Pi.neg_apply, smul_eq_mul]
      exact VariationalAnalysis.mem_mordukhovichNormalCone_iff.2
        ⟨⟨hzD, Metric.mem_closedBall_self hr₀.le⟩, fun m ↦ y₂ (idx m),
          fun m ↦ lamLim⁻¹ * (1 / ((idx m : ℝ) + 1)), fun m ↦ lamLim⁻¹ • (-xHat (idx m)),
          fun _ ↦ by positivity, by simpa using hinv_idx.const_mul lamLim⁻¹,
          fun m ↦ hy₂_D₀ (idx m), hy₂_tend,
          fun m ↦ VariationalAnalysis.smul_mem_epsNormalSet (inv_nonneg.2 hlam_pos.le)
            (hx₂_cone (idx m)),
          hξ_weak⟩
    exact Set.mem_add.2 ⟨ξC, hξC_mem, ξD, hξD_mem, by dsimp [ξC, ξD]; abel⟩

end AsplundIntersection


end Papers.arxiv_2405_20737
